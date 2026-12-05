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

public import Papers.arxiv_2102_07667.ExtensionSpecBase

/-!
# Local Extension Specification for Near-Leaf Pruning (`Figure 6`)

This module proves the main validity theorem `treelikeSnark_hasKBisection_of_spec` showing that
any local colouring package `ExtensionSpec` satisfying the adjacency and local `#1`-count balance
conditions of Figure 6 (`biggersmaller.pdf`, `Manuscript.tex` lines 131–171) induces a
$2$-bisection of `H.treelikeSnark` from a $2$-bisection of
`(H.pruneNearLeaves hInt x hux huy).treelikeSnark` under standard Lean axioms.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2102_07667

open SimpleGraph

universe u v

section InductionHelpers

variable {V : Type u} {D : Type v}
  [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D]

private lemma eq_of_at_most_one_three {α : Type*} {a b₁ b₂ b₃ : VertexColor}
    {t₁ t₂ u₁ u₂ u₃ : α} {f : α → VertexColor}
    (h3 : (a = b₁ ∧ a ≠ b₂ ∧ a ≠ b₃) ∨
      (a ≠ b₁ ∧ ((a = b₂ ∧ a ≠ b₃) ∨ (a ≠ b₂ ∧ a = b₃))) ∨
      (a ≠ b₁ ∧ a ≠ b₂ ∧ a ≠ b₃))
    (h1 : (t₁ = u₁ ∧ f t₁ = b₁) ∨ (t₁ = u₂ ∧ f t₁ = b₂) ∨ (t₁ = u₃ ∧ f t₁ = b₃))
    (h2 : (t₂ = u₁ ∧ f t₂ = b₁) ∨ (t₂ = u₂ ∧ f t₂ = b₂) ∨ (t₂ = u₃ ∧ f t₂ = b₃))
    (hc1 : a = f t₁) (hc2 : a = f t₂) : t₁ = t₂ := by
  rcases h1 with ⟨rfl, e1⟩ | ⟨rfl, e1⟩ | ⟨rfl, e1⟩ <;>
    rcases h2 with ⟨rfl, e2⟩ | ⟨rfl, e2⟩ | ⟨rfl, e2⟩ <;>
    try rfl
  all_goals
    rw [e1] at hc1
    rw [e2] at hc2
    rcases h3 with ⟨p, q, r⟩ | ⟨p, ⟨q, r⟩ | ⟨q, r⟩⟩ | ⟨p, q, r⟩ <;>
      first
      | exact (p hc1).elim | exact (q hc1).elim | exact (r hc1).elim
      | exact (p hc2).elim | exact (q hc2).elim | exact (r hc2).elim

private lemma extendColor_mono_treeVert_x {H : CubicHalinGraph V D}
    {hInt : 2 ≤ Fintype.card H.InternalVert} {x : H.Leaf} {u : V}
    {hux : H.tree.Adj u x.1} {huy : H.tree.Adj u (H.succLeaf x).1}
    {c' : TreelikeVert (H.pruneNearLeaves hInt x hux huy) → VertexColor}
    (S : ExtensionSpec H hInt x hux huy c') {w₁ w₂ : TreelikeVert H}
    (h1c : extendColor S (.treeVert x.1) = extendColor S w₁)
    (h2c : extendColor S (.treeVert x.1) = extendColor S w₂)
    (ha1 : H.treelikeSnark.Adj (.treeVert x.1) w₁)
    (ha2 : H.treelikeSnark.Adj (.treeVert x.1) w₂) : w₁ = w₂ := by
  have honly : ∀ t : TreelikeVert H, H.treelikeSnark.Adj (.treeVert x.1) t →
      (t = .treeVert u ∧ extendColor S t = S.cu) ∨
      (t = .leafSplit x false ∧ extendColor S t = S.cx₁) ∨
      (t = .leafSplit x true ∧ extendColor S t = S.cx₂) := fun t ht ↦ by
    cases t with
    | treeVert z =>
      simp only [treelikeSnark_adj_treeVert_treeVert] at ht
      rw [(H.tree_adj_leaf_iff x z).mp ht, ← (H.tree_adj_leaf_iff x u).mp hux.symm]
      exact Or.inl ⟨rfl, extendColor_treeVert_u S⟩
    | leafSplit z b =>
      simp only [treelikeSnark_adj_treeVert_leafSplit] at ht
      obtain rfl : z = x := Subtype.ext ht.symm
      cases b
      · exact Or.inr (Or.inl ⟨rfl, extendColor_leafSplit_x_false S⟩)
      · exact Or.inr (Or.inr ⟨rfl, extendColor_leafSplit_x_true S⟩)
    | poleVert z p => simp only [treelikeSnark_adj_treeVert_poleVert] at ht
  rw [extendColor_treeVert_x S] at h1c h2c
  exact eq_of_at_most_one_three S.hx_at_most_one (honly w₁ ha1) (honly w₂ ha2) h1c h2c

private lemma extendColor_mono_treeVert_y {H : CubicHalinGraph V D}
    {hInt : 2 ≤ Fintype.card H.InternalVert} {x : H.Leaf} {u : V}
    {hux : H.tree.Adj u x.1} {huy : H.tree.Adj u (H.succLeaf x).1}
    {c' : TreelikeVert (H.pruneNearLeaves hInt x hux huy) → VertexColor}
    (S : ExtensionSpec H hInt x hux huy c') {w₁ w₂ : TreelikeVert H}
    (h1c : extendColor S (.treeVert (H.succLeaf x).1) = extendColor S w₁)
    (h2c : extendColor S (.treeVert (H.succLeaf x).1) = extendColor S w₂)
    (ha1 : H.treelikeSnark.Adj (.treeVert (H.succLeaf x).1) w₁)
    (ha2 : H.treelikeSnark.Adj (.treeVert (H.succLeaf x).1) w₂) : w₁ = w₂ := by
  have honly : ∀ t : TreelikeVert H, H.treelikeSnark.Adj (.treeVert (H.succLeaf x).1) t →
      (t = .treeVert u ∧ extendColor S t = S.cu) ∨
      (t = .leafSplit (H.succLeaf x) false ∧ extendColor S t = S.cy₁) ∨
      (t = .leafSplit (H.succLeaf x) true ∧ extendColor S t = S.cy₂) := fun t ht ↦ by
    cases t with
    | treeVert z =>
      simp only [treelikeSnark_adj_treeVert_treeVert] at ht
      rw [(H.tree_adj_leaf_iff (H.succLeaf x) z).mp ht,
        ← (H.tree_adj_leaf_iff (H.succLeaf x) u).mp huy.symm]
      exact Or.inl ⟨rfl, extendColor_treeVert_u S⟩
    | leafSplit z b =>
      simp only [treelikeSnark_adj_treeVert_leafSplit] at ht
      obtain rfl : z = H.succLeaf x := Subtype.ext ht.symm
      cases b
      · exact Or.inr (Or.inl ⟨rfl, extendColor_leafSplit_y_false S⟩)
      · exact Or.inr (Or.inr ⟨rfl, extendColor_leafSplit_y_true S⟩)
    | poleVert z p => simp only [treelikeSnark_adj_treeVert_poleVert] at ht
  rw [extendColor_treeVert_y S] at h1c h2c
  exact eq_of_at_most_one_three S.hy_at_most_one (honly w₁ ha1) (honly w₂ ha2) h1c h2c

private lemma extendColor_mono_treeVert_u {H : CubicHalinGraph V D}
    {hInt : 2 ≤ Fintype.card H.InternalVert} {x : H.Leaf} {u : V}
    {hux : H.tree.Adj u x.1} {huy : H.tree.Adj u (H.succLeaf x).1}
    {c' : TreelikeVert (H.pruneNearLeaves hInt x hux huy) → VertexColor}
    (S : ExtensionSpec H hInt x hux huy c') {w₁ w₂ : TreelikeVert H}
    (h1c : extendColor S (.treeVert u) = extendColor S w₁)
    (h2c : extendColor S (.treeVert u) = extendColor S w₂)
    (ha1 : H.treelikeSnark.Adj (.treeVert u) w₁)
    (ha2 : H.treelikeSnark.Adj (.treeVert u) w₂) : w₁ = w₂ := by
  have hzu_leaf : ∀ w : H.Leaf, w.1 ≠ u := fun w h ↦ by
    have h1 := H.degree_near_parent hux
    have h2 := w.2
    rw [h] at h2
    omega
  have htree_adj_u : ∀ z : V, H.tree.Adj u z →
      z = x.1 ∨ z = (H.succLeaf x).1 ∨ z = H.pruneThirdNeighbor x hux huy := fun z hz ↦ by
    by_cases hzx : z = x.1
    · exact Or.inl hzx
    · by_cases hzy : z = (H.succLeaf x).1
      · exact Or.inr (Or.inl hzy)
      · right; right
        have hm : z ∈ H.tree.neighborFinset u \ {x.1, (H.succLeaf x).1} :=
          Finset.mem_sdiff.mpr ⟨(H.tree.mem_neighborFinset u z).mpr hz,
            fun h ↦ (Finset.mem_insert.mp h).elim hzx (hzy ∘ Finset.mem_singleton.mp)⟩
        rwa [H.mem_sdiff_pruneThirdNeighbor x hux huy, Finset.mem_singleton] at hm
  have hnb : ∀ t : TreelikeVert H, H.treelikeSnark.Adj (.treeVert u) t →
      extendColor S (.treeVert u) = extendColor S t →
      t = .treeVert x.1 ∨ t = .treeVert (H.succLeaf x).1 := fun t ht hct ↦ by
    cases t with
    | treeVert z =>
      simp only [treelikeSnark_adj_treeVert_treeVert] at ht
      rcases htree_adj_u z ht with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exfalso
        have hne_x : H.pruneThirdNeighbor x hux huy ≠ x.1 :=
          H.pruneThirdNeighbor_ne_leaf x hux huy
        have hne_y : H.pruneThirdNeighbor x hux huy ≠ (H.succLeaf x).1 :=
          H.pruneThirdNeighbor_ne_succLeaf x hux huy
        have hvu : H.pruneThirdNeighbor x hux huy ≠ u :=
          (H.tree_adj_pruneThirdNeighbor x hux huy).ne.symm
        have hcu : extendColor S (.treeVert u) = S.cu := extendColor_treeVert_u S
        have hcv : extendColor S (.treeVert (H.pruneThirdNeighbor x hux huy)) =
            c' (.treeVert ⟨_, hne_x, hne_y⟩) :=
          extendColor_treeVert_other S hne_x hne_y hvu
        exact S.hu_ne_v (hcu.symm.trans (hct.trans hcv))
    | leafSplit z b =>
      simp only [treelikeSnark_adj_treeVert_leafSplit] at ht
      exact (hzu_leaf z ht.symm).elim
    | poleVert z p => simp only [treelikeSnark_adj_treeVert_poleVert] at ht
  rcases hnb w₁ ha1 h1c with rfl | rfl <;> rcases hnb w₂ ha2 h2c with rfl | rfl
  · rfl
  · exfalso
    rw [extendColor_treeVert_u S, extendColor_treeVert_x S] at h1c
    rw [extendColor_treeVert_u S, extendColor_treeVert_y S] at h2c
    rcases S.hu_at_most_one with ⟨_, b⟩ | ⟨a, _⟩ | ⟨a, _⟩
    exacts [b h2c, a h1c, a h1c]
  · exfalso
    rw [extendColor_treeVert_u S, extendColor_treeVert_y S] at h1c
    rw [extendColor_treeVert_u S, extendColor_treeVert_x S] at h2c
    rcases S.hu_at_most_one with ⟨_, b⟩ | ⟨a, _⟩ | ⟨a, _⟩
    exacts [b h1c, a h2c, a h2c]
  · rfl

private lemma extendColor_mono_treeVert_other {H : CubicHalinGraph V D}
    {hInt : 2 ≤ Fintype.card H.InternalVert} {x : H.Leaf} {u : V}
    {hux : H.tree.Adj u x.1} {huy : H.tree.Adj u (H.succLeaf x).1}
    {c' : TreelikeVert (H.pruneNearLeaves hInt x hux huy) → VertexColor}
    (S : ExtensionSpec H hInt x hux huy c')
    (hc'_tree : ∀ (w' : H.PrunedVert x)
      (t₁' t₂' : TreelikeVert (H.pruneNearLeaves hInt x hux huy)),
      c' (.treeVert w') = c' t₁' → c' (.treeVert w') = c' t₂' →
      (H.pruneNearLeaves hInt x hux huy).treelikeSnark.Adj (.treeVert w') t₁' →
      (H.pruneNearLeaves hInt x hux huy).treelikeSnark.Adj (.treeVert w') t₂' →
      t₁' = t₂')
    {w : V} (hwx : w ≠ x.1) (hwy : w ≠ (H.succLeaf x).1) (hwu : w ≠ u)
    {w₁ w₂ : TreelikeVert H}
    (h1c : extendColor S (.treeVert w) = extendColor S w₁)
    (h2c : extendColor S (.treeVert w) = extendColor S w₂)
    (ha1 : H.treelikeSnark.Adj (.treeVert w) w₁)
    (ha2 : H.treelikeSnark.Adj (.treeVert w) w₂) : w₁ = w₂ := by
  let w' : H.PrunedVert x := ⟨w, hwx, hwy⟩
  have hcw : extendColor S (.treeVert w) = c' (.treeVert w') :=
    extendColor_treeVert_other S hwx hwy hwu
  have hnot_nb_xy : ¬ H.tree.Adj w x.1 ∧ ¬ H.tree.Adj w (H.succLeaf x).1 := by
    refine ⟨fun hx ↦ ?_, fun hy ↦ ?_⟩
    · exact hwu (((H.tree_adj_leaf_iff x w).mp hx.symm).trans
        ((H.tree_adj_leaf_iff x u).mp hux.symm).symm)
    · exact hwu (((H.tree_adj_leaf_iff (H.succLeaf x) w).mp hy.symm).trans
        ((H.tree_adj_leaf_iff (H.succLeaf x) u).mp huy.symm).symm)
  have hlift : ∀ t : TreelikeVert H, H.treelikeSnark.Adj (.treeVert w) t →
      extendColor S (.treeVert w) = extendColor S t →
      ∃ t' : TreelikeVert (H.pruneNearLeaves hInt x hux huy),
        (H.pruneNearLeaves hInt x hux huy).treelikeSnark.Adj (.treeVert w') t' ∧
        c' (.treeVert w') = c' t' ∧
        ((∃ q : H.PrunedVert x, t = .treeVert q.1 ∧ t' = .treeVert q) ∨
         (∃ (z : H.Leaf) (hzx : z ≠ x) (hzy : z ≠ H.succLeaf x) (b : Bool),
           t = .leafSplit z b ∧
           t' = .leafSplit (H.pruneLiftLeaf hInt x hux huy z hzx hzy) b)) := by
    intro t ht hct
    cases t with
    | treeVert q =>
      simp only [treelikeSnark_adj_treeVert_treeVert] at ht
      have hqx : q ≠ x.1 := fun h ↦ hnot_nb_xy.1 (h ▸ ht)
      have hqy : q ≠ (H.succLeaf x).1 := fun h ↦ hnot_nb_xy.2 (h ▸ ht)
      by_cases hqu : q = u
      · exfalso
        have hwu_third : w = H.pruneThirdNeighbor x hux huy := by
          have hm : w ∈ H.tree.neighborFinset u \ {x.1, (H.succLeaf x).1} :=
            Finset.mem_sdiff.mpr ⟨(H.tree.mem_neighborFinset u w).mpr (hqu ▸ ht.symm),
              fun h ↦ (Finset.mem_insert.mp h).elim hwx (hwy ∘ Finset.mem_singleton.mp)⟩
          rwa [H.mem_sdiff_pruneThirdNeighbor x hux huy, Finset.mem_singleton] at hm
        have hcu : extendColor S (.treeVert q) = S.cu := hqu ▸ extendColor_treeVert_u S
        have hw'_eq : w' = ⟨H.pruneThirdNeighbor x hux huy,
            H.pruneThirdNeighbor_ne_leaf x hux huy,
            H.pruneThirdNeighbor_ne_succLeaf x hux huy⟩ := Subtype.ext hwu_third
        have hcw' : extendColor S (.treeVert w) = c' (.treeVert ⟨H.pruneThirdNeighbor x hux huy,
            H.pruneThirdNeighbor_ne_leaf x hux huy,
            H.pruneThirdNeighbor_ne_succLeaf x hux huy⟩) :=
          hcw.trans (congrArg (fun v ↦ c' (.treeVert v)) hw'_eq)
        exact S.hu_ne_v (hcu.symm.trans (hct.symm.trans hcw'))
      · refine ⟨.treeVert ⟨q, hqx, hqy⟩,
          (treelikeSnark_adj_treeVert_treeVert _ _ _).mpr
            ((H.tree_pruneNearLeaves_adj_iff hInt x hux huy w' ⟨q, hqx, hqy⟩).mpr ht),
          ?_, Or.inl ⟨⟨q, hqx, hqy⟩, rfl, rfl⟩⟩
        rw [← hcw, hct]
        exact extendColor_treeVert_other S hqx hqy hqu
    | leafSplit z b =>
      simp only [treelikeSnark_adj_treeVert_leafSplit] at ht
      have hzx : z ≠ x := fun h ↦ hwx (ht.trans (congrArg Subtype.val h))
      have hzy : z ≠ H.succLeaf x := fun h ↦ hwy (ht.trans (congrArg Subtype.val h))
      refine ⟨.leafSplit (H.pruneLiftLeaf hInt x hux huy z hzx hzy) b,
        (treelikeSnark_adj_treeVert_leafSplit _ w' _ _).mpr
          (Subtype.ext (ht.trans (H.coe_pruneLiftLeaf hInt x hux huy z hzx hzy).symm)),
        ?_, Or.inr ⟨z, hzx, hzy, b, rfl, rfl⟩⟩
      rw [← hcw, hct]
      exact extendColor_leafSplit_other S hzx hzy b
    | poleVert z p => simp only [treelikeSnark_adj_treeVert_poleVert] at ht
  obtain ⟨t₁', ha1', h1c', hs1⟩ := hlift w₁ ha1 h1c
  obtain ⟨t₂', ha2', h2c', hs2⟩ := hlift w₂ ha2 h2c
  have heq' : t₁' = t₂' := hc'_tree w' t₁' t₂' h1c' h2c' ha1' ha2'
  rcases hs1 with ⟨q₁, rfl, rfl⟩ | ⟨z₁, hz1x, hz1y, b₁, rfl, rfl⟩ <;>
    rcases hs2 with ⟨q₂, rfl, rfl⟩ | ⟨z₂, hz2x, hz2y, b₂, rfl, rfl⟩
  · simp only [TreelikeVert.treeVert.injEq] at heq'
    rw [heq']
  · cases heq'
  · cases heq'
  · simp only [TreelikeVert.leafSplit.injEq] at heq'
    have hval1 : ((H.pruneLiftLeaf hInt x hux huy z₁ hz1x hz1y).1 : V) = z₁.1 :=
      H.coe_pruneLiftLeaf hInt x hux huy z₁ hz1x hz1y
    have hval2 : ((H.pruneLiftLeaf hInt x hux huy z₂ hz2x hz2y).1 : V) = z₂.1 :=
      H.coe_pruneLiftLeaf hInt x hux huy z₂ hz2x hz2y
    have hzeq : z₁ = z₂ := Subtype.ext <|
      hval1.symm.trans ((congrArg (fun l : (H.pruneNearLeaves hInt x hux huy).Leaf ↦ l.1.1)
        heq'.1).trans hval2)
    subst hzeq
    rw [heq'.2]

private lemma extendColor_mono_leafSplit_x {H : CubicHalinGraph V D}
    {hInt : 2 ≤ Fintype.card H.InternalVert} {x : H.Leaf} {u : V}
    {hux : H.tree.Adj u x.1} {huy : H.tree.Adj u (H.succLeaf x).1}
    {c' : TreelikeVert (H.pruneNearLeaves hInt x hux huy) → VertexColor}
    (S : ExtensionSpec H hInt x hux huy c') (b : Bool) {w₁ w₂ : TreelikeVert H}
    (h1c : extendColor S (.leafSplit x b) = extendColor S w₁)
    (h2c : extendColor S (.leafSplit x b) = extendColor S w₂)
    (ha1 : H.treelikeSnark.Adj (.leafSplit x b) w₁)
    (ha2 : H.treelikeSnark.Adj (.leafSplit x b) w₂) : w₁ = w₂ := by
  have honly : ∀ t : TreelikeVert H, H.treelikeSnark.Adj (.leafSplit x b) t →
      (t = .treeVert x.1 ∧ extendColor S t = S.cx) ∨
      (t = .poleVert (H.succLeaf.symm x) (if b then .r₂ else .r₁) ∧
        extendColor S t = S.cA (if b then .r₂ else .r₁)) ∨
      (t = .poleVert x (if b then .l₂ else .l₁) ∧
        extendColor S t = S.cB (if b then .l₂ else .l₁)) := fun t ht ↦ by
    cases t with
    | treeVert v =>
      simp only [treelikeSnark_adj_leafSplit_treeVert] at ht
      subst ht
      exact Or.inl ⟨rfl, extendColor_treeVert_x S⟩
    | leafSplit q b' =>
      exact ((treelikeSnark_adj_leafSplit_leafSplit H _ _ _ _).mp ht).elim
    | poleVert q p =>
      cases b
      · simp only [treelikeSnark_adj_leafSplit_false_poleVert] at ht
        rcases ht with ⟨rfl, rfl⟩ | ⟨hq, rfl⟩
        · exact Or.inr (Or.inr ⟨rfl, extendColor_poleVert_x S .l₁⟩)
        · obtain rfl : q = H.succLeaf.symm x := by
            rw [← hq, Equiv.symm_apply_apply]
          exact Or.inr (Or.inl ⟨rfl, extendColor_poleVert_A S .r₁⟩)
      · simp only [treelikeSnark_adj_leafSplit_true_poleVert] at ht
        rcases ht with ⟨rfl, rfl⟩ | ⟨hq, rfl⟩
        · exact Or.inr (Or.inr ⟨rfl, extendColor_poleVert_x S .l₂⟩)
        · obtain rfl : q = H.succLeaf.symm x := by
            rw [← hq, Equiv.symm_apply_apply]
          exact Or.inr (Or.inl ⟨rfl, extendColor_poleVert_A S .r₂⟩)
  cases b
  · rw [extendColor_leafSplit_x_false S] at h1c h2c
    exact eq_of_at_most_one_three S.hx₁_at_most_one (honly w₁ ha1) (honly w₂ ha2) h1c h2c
  · rw [extendColor_leafSplit_x_true S] at h1c h2c
    exact eq_of_at_most_one_three S.hx₂_at_most_one (honly w₁ ha1) (honly w₂ ha2) h1c h2c

private lemma extendColor_mono_leafSplit_y {H : CubicHalinGraph V D}
    {hInt : 2 ≤ Fintype.card H.InternalVert} {x : H.Leaf} {u : V}
    {hux : H.tree.Adj u x.1} {huy : H.tree.Adj u (H.succLeaf x).1}
    {c' : TreelikeVert (H.pruneNearLeaves hInt x hux huy) → VertexColor}
    (S : ExtensionSpec H hInt x hux huy c') (b : Bool) {w₁ w₂ : TreelikeVert H}
    (h1c : extendColor S (.leafSplit (H.succLeaf x) b) = extendColor S w₁)
    (h2c : extendColor S (.leafSplit (H.succLeaf x) b) = extendColor S w₂)
    (ha1 : H.treelikeSnark.Adj (.leafSplit (H.succLeaf x) b) w₁)
    (ha2 : H.treelikeSnark.Adj (.leafSplit (H.succLeaf x) b) w₂) : w₁ = w₂ := by
  have honly : ∀ t : TreelikeVert H, H.treelikeSnark.Adj (.leafSplit (H.succLeaf x) b) t →
      (t = .treeVert (H.succLeaf x).1 ∧ extendColor S t = S.cy) ∨
      (t = .poleVert x (if b then .r₂ else .r₁) ∧
        extendColor S t = S.cB (if b then .r₂ else .r₁)) ∨
      (t = .poleVert (H.succLeaf x) (if b then .l₂ else .l₁) ∧
        extendColor S t = c' (.poleVert (H.pruneNewLeaf hInt x hux huy)
          (if b then .l₂ else .l₁))) := fun t ht ↦ by
    cases t with
    | treeVert v =>
      simp only [treelikeSnark_adj_leafSplit_treeVert] at ht
      subst ht
      exact Or.inl ⟨rfl, extendColor_treeVert_y S⟩
    | leafSplit q b' =>
      exact ((treelikeSnark_adj_leafSplit_leafSplit H _ _ _ _).mp ht).elim
    | poleVert q p =>
      cases b
      · simp only [treelikeSnark_adj_leafSplit_false_poleVert] at ht
        rcases ht with ⟨rfl, rfl⟩ | ⟨hq, rfl⟩
        · exact Or.inr (Or.inr ⟨rfl, extendColor_poleVert_y S .l₁⟩)
        · obtain rfl : q = x := H.succLeaf.injective hq
          exact Or.inr (Or.inl ⟨rfl, extendColor_poleVert_x S .r₁⟩)
      · simp only [treelikeSnark_adj_leafSplit_true_poleVert] at ht
        rcases ht with ⟨rfl, rfl⟩ | ⟨hq, rfl⟩
        · exact Or.inr (Or.inr ⟨rfl, extendColor_poleVert_y S .l₂⟩)
        · obtain rfl : q = x := H.succLeaf.injective hq
          exact Or.inr (Or.inl ⟨rfl, extendColor_poleVert_x S .r₂⟩)
  cases b
  · rw [extendColor_leafSplit_y_false S] at h1c h2c
    exact eq_of_at_most_one_three S.hy₁_at_most_one (honly w₁ ha1) (honly w₂ ha2) h1c h2c
  · rw [extendColor_leafSplit_y_true S] at h1c h2c
    exact eq_of_at_most_one_three S.hy₂_at_most_one (honly w₁ ha1) (honly w₂ ha2) h1c h2c

private lemma extendColor_mono_leafSplit_other {H : CubicHalinGraph V D}
    {hInt : 2 ≤ Fintype.card H.InternalVert} {x : H.Leaf} {u : V}
    {hux : H.tree.Adj u x.1} {huy : H.tree.Adj u (H.succLeaf x).1}
    {c' : TreelikeVert (H.pruneNearLeaves hInt x hux huy) → VertexColor}
    (S : ExtensionSpec H hInt x hux huy c')
    (hc'_ls : ∀ (z' : (H.pruneNearLeaves hInt x hux huy).Leaf) (b : Bool)
      (t₁' t₂' : TreelikeVert (H.pruneNearLeaves hInt x hux huy)),
      c' (.leafSplit z' b) = c' t₁' → c' (.leafSplit z' b) = c' t₂' →
      (H.pruneNearLeaves hInt x hux huy).treelikeSnark.Adj (.leafSplit z' b) t₁' →
      (H.pruneNearLeaves hInt x hux huy).treelikeSnark.Adj (.leafSplit z' b) t₂' →
      t₁' = t₂')
    {z : H.Leaf} (hzx : z ≠ x) (hzy : z ≠ H.succLeaf x) (b : Bool)
    {w₁ w₂ : TreelikeVert H}
    (h1c : extendColor S (.leafSplit z b) = extendColor S w₁)
    (h2c : extendColor S (.leafSplit z b) = extendColor S w₂)
    (ha1 : H.treelikeSnark.Adj (.leafSplit z b) w₁)
    (ha2 : H.treelikeSnark.Adj (.leafSplit z b) w₂) : w₁ = w₂ := by
  let z_lift := H.pruneLiftLeaf hInt x hux huy z hzx hzy
  have hz_lift_val : (z_lift.1 : V) = z.1 := H.coe_pruneLiftLeaf hInt x hux huy z hzx hzy
  have hcz : extendColor S (.leafSplit z b) = c' (.leafSplit z_lift b) :=
    extendColor_leafSplit_other S hzx hzy b
  have hzu : z.1 ≠ u := fun h ↦ by
    have h1 := H.degree_near_parent hux
    have h2 := z.2
    rw [h] at h2
    omega
  have hzx_val : z.1 ≠ x.1 := fun h ↦ hzx (Subtype.ext h)
  have hzy_val : z.1 ≠ (H.succLeaf x).1 := fun h ↦ hzy (Subtype.ext h)
  have hlift : ∀ t : TreelikeVert H, H.treelikeSnark.Adj (.leafSplit z b) t →
      ∃ t' : TreelikeVert (H.pruneNearLeaves hInt x hux huy),
        (H.pruneNearLeaves hInt x hux huy).treelikeSnark.Adj (.leafSplit z_lift b) t' ∧
        extendColor S t = c' t' ∧
        (t = .treeVert z.1 ∧ t' = .treeVert z_lift.1 ∨
         t = .poleVert z (if b then .l₂ else .l₁) ∧
           t' = .poleVert z_lift (if b then .l₂ else .l₁) ∨
         t = .poleVert (H.succLeaf.symm z) (if b then .r₂ else .r₁) ∧
           ∃ q' : (H.pruneNearLeaves hInt x hux huy).Leaf,
             t' = .poleVert q' (if b then .r₂ else .r₁) ∧ q' ≠ z_lift) := by
    intro t ht
    cases t with
    | treeVert v =>
      simp only [treelikeSnark_adj_leafSplit_treeVert] at ht
      subst ht
      refine ⟨.treeVert z_lift.1,
        (treelikeSnark_adj_leafSplit_treeVert _ _ _ _).mpr rfl, ?_, Or.inl ⟨rfl, rfl⟩⟩
      rw [show z_lift.1 = ⟨z.1, hzx_val, hzy_val⟩ from Subtype.ext hz_lift_val]
      exact extendColor_treeVert_other S hzx_val hzy_val hzu
    | leafSplit q b' =>
      exact ((treelikeSnark_adj_leafSplit_leafSplit H _ _ _ _).mp ht).elim
    | poleVert q p =>
      have hq_sub : q = z ∧ p = (if b then .l₂ else .l₁) ∨
          q = H.succLeaf.symm z ∧ p = (if b then .r₂ else .r₁) := by
        cases b
        · simp only [treelikeSnark_adj_leafSplit_false_poleVert] at ht
          rcases ht with ⟨rfl, rfl⟩ | ⟨hq, rfl⟩
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr ⟨by rw [← hq, Equiv.symm_apply_apply], rfl⟩
        · simp only [treelikeSnark_adj_leafSplit_true_poleVert] at ht
          rcases ht with ⟨rfl, rfl⟩ | ⟨hq, rfl⟩
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr ⟨by rw [← hq, Equiv.symm_apply_apply], rfl⟩
      rcases hq_sub with ⟨hq, hp⟩ | ⟨hq, hp⟩
      · rw [hq, hp]
        refine ⟨.poleVert z_lift (if b then .l₂ else .l₁), ?_, ?_, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
        · cases b
          · exact (treelikeSnark_adj_leafSplit_false_poleVert _ _ _ _).mpr (Or.inl ⟨rfl, rfl⟩)
          · exact (treelikeSnark_adj_leafSplit_true_poleVert _ _ _ _).mpr (Or.inl ⟨rfl, rfl⟩)
        · by_cases hzA : z = H.succLeaf.symm x
          · have hz_eq_A' : z_lift = H.pruneLiftLeaf hInt x hux huy (H.succLeaf.symm x)
                (H.succLeaf_symm_ne_self x) (H.succLeaf_ne_succLeaf_symm x).symm := by
              apply Subtype.ext; apply Subtype.ext
              calc (z_lift.1 : V) = z.1 := hz_lift_val
                _ = (H.succLeaf.symm x).1 := congrArg Subtype.val hzA
                _ = ((H.pruneLiftLeaf hInt x hux huy (H.succLeaf.symm x)
                    (H.succLeaf_symm_ne_self x) (H.succLeaf_ne_succLeaf_symm x).symm).1 : V) :=
                  (H.coe_pruneLiftLeaf hInt x hux huy (H.succLeaf.symm x)
                    (H.succLeaf_symm_ne_self x) (H.succLeaf_ne_succLeaf_symm x).symm).symm
            rw [hzA, hz_eq_A']
            exact (extendColor_poleVert_A S _).trans
              (S.hcA_eq _ (by cases b <;> decide) (by cases b <;> decide))
          · exact extendColor_poleVert_other S hzx hzy hzA _
      · rw [hq, hp]
        have hqz_ne : H.succLeaf.symm z ≠ z := H.succLeaf_symm_ne_self z
        by_cases hqy : H.succLeaf.symm z = H.succLeaf x
        · have hz_eq : z = H.succLeaf (H.succLeaf x) := by
            rw [← hqy, Equiv.apply_symm_apply]
          have hz_succ : (H.pruneNearLeaves hInt x hux huy).succLeaf
              (H.pruneNewLeaf hInt x hux huy) = z_lift := by
            have h1 := H.succLeaf_pruneNearLeaves_newLeaf hInt x hux huy
            refine h1.trans (Subtype.ext (Subtype.ext ?_))
            rw [H.coe_pruneLiftLeaf, hz_lift_val, hz_eq]
          refine ⟨.poleVert (H.pruneNewLeaf hInt x hux huy) (if b then .r₂ else .r₁), ?_, ?_,
            Or.inr (Or.inr ⟨rfl, H.pruneNewLeaf hInt x hux huy, rfl,
              (H.pruneLiftLeaf_ne_newLeaf hInt x hux huy z hzx hzy).symm⟩)⟩
          · cases b
            · exact (treelikeSnark_adj_leafSplit_false_poleVert _ _ _ _).mpr
                (Or.inr ⟨hz_succ, rfl⟩)
            · exact (treelikeSnark_adj_leafSplit_true_poleVert _ _ _ _).mpr
                (Or.inr ⟨hz_succ, rfl⟩)
          · rw [hqy]
            exact extendColor_poleVert_y S _
        · have hqx : H.succLeaf.symm z ≠ x := fun h ↦ hzy (by
            have h1 := congrArg H.succLeaf h
            rwa [Equiv.apply_symm_apply] at h1)
          have hqA : H.succLeaf.symm z ≠ H.succLeaf.symm x :=
            fun h ↦ hzx (H.succLeaf.symm.injective h)
          let q_lift := H.pruneLiftLeaf hInt x hux huy (H.succLeaf.symm z) hqx hqy
          have hq_succ : (H.pruneNearLeaves hInt x hux huy).succLeaf q_lift = z_lift := by
            have hq_eq := H.succLeaf_pruneNearLeaves_other hInt x hux huy
              (H.succLeaf.symm z) hqA hqx hqy
            refine hq_eq.trans (Subtype.ext (Subtype.ext ?_))
            rw [H.coe_pruneLiftLeaf, hz_lift_val, Equiv.apply_symm_apply]
          refine ⟨.poleVert q_lift (if b then .r₂ else .r₁), ?_, ?_,
            Or.inr (Or.inr ⟨rfl, q_lift, rfl, ?_⟩)⟩
          · cases b
            · exact (treelikeSnark_adj_leafSplit_false_poleVert _ _ _ _).mpr
                (Or.inr ⟨hq_succ, rfl⟩)
            · exact (treelikeSnark_adj_leafSplit_true_poleVert _ _ _ _).mpr
                (Or.inr ⟨hq_succ, rfl⟩)
          · exact extendColor_poleVert_other S hqx hqy hqA _
          · intro heq
            have hval1 : (q_lift.1 : V) = (H.succLeaf.symm z).1 :=
              H.coe_pruneLiftLeaf hInt x hux huy (H.succLeaf.symm z) hqx hqy
            exact hqz_ne (Subtype.ext <|
              hval1.symm.trans ((congrArg (fun l : (H.pruneNearLeaves hInt x hux huy).Leaf ↦ l.1.1)
                heq).trans hz_lift_val))
  obtain ⟨t₁', ha1', hc1', hs1⟩ := hlift w₁ ha1
  obtain ⟨t₂', ha2', hc2', hs2⟩ := hlift w₂ ha2
  have h1c' : c' (.leafSplit z_lift b) = c' t₁' := hcz.symm.trans (h1c.trans hc1')
  have h2c' : c' (.leafSplit z_lift b) = c' t₂' := hcz.symm.trans (h2c.trans hc2')
  have heq' : t₁' = t₂' := hc'_ls z_lift b t₁' t₂' h1c' h2c' ha1' ha2'
  rcases hs1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, q₁', rfl, hq1_ne⟩ <;>
    rcases hs2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, q₂', rfl, hq2_ne⟩
  · rfl
  · cases heq'
  · cases heq'
  · cases heq'
  · rfl
  · simp only [TreelikeVert.poleVert.injEq] at heq'
    exact absurd heq'.1.symm hq2_ne
  · cases heq'
  · simp only [TreelikeVert.poleVert.injEq] at heq'
    exact absurd heq'.1 hq1_ne
  · rfl

private lemma extendColor_mono_pole {H : CubicHalinGraph V D}
    {hInt : 2 ≤ Fintype.card H.InternalVert} {x : H.Leaf} {u : V}
    {hux : H.tree.Adj u x.1} {huy : H.tree.Adj u (H.succLeaf x).1}
    {c' : TreelikeVert (H.pruneNearLeaves hInt x hux huy) → VertexColor}
    (S : ExtensionSpec H hInt x hux huy c')
    (hc'_pole : ∀ z' : (H.pruneNearLeaves hInt x hux huy).Leaf,
      HasPoleMonochromaticProp fun p ↦ c' (.poleVert z' p))
    (z : H.Leaf) :
    HasPoleMonochromaticProp fun p ↦ extendColor S (.poleVert z p) := by
  by_cases hzx : z = x
  · subst z
    have hfun : (fun p ↦ extendColor S (.poleVert x p)) = S.cB :=
      funext fun p ↦ extendColor_poleVert_x S p
    rw [hfun]; exact S.hcB_mono
  · by_cases hzy : z = H.succLeaf x
    · have hfun : (fun p ↦ extendColor S (.poleVert z p)) =
          fun p ↦ c' (.poleVert (H.pruneNewLeaf hInt x hux huy) p) :=
        funext fun p ↦ hzy ▸ extendColor_poleVert_y S p
      rw [hfun]; exact hc'_pole (H.pruneNewLeaf hInt x hux huy)
    · by_cases hzA : z = H.succLeaf.symm x
      · have hfun : (fun p ↦ extendColor S (.poleVert z p)) = S.cA :=
          funext fun p ↦ hzA ▸ extendColor_poleVert_A S p
        rw [hfun]; exact S.hcA_mono
      · let z_lift := H.pruneLiftLeaf hInt x hux huy z hzx hzy
        have hfun : (fun p ↦ extendColor S (.poleVert z p)) = fun p ↦ c' (.poleVert z_lift p) :=
          funext fun p ↦ extendColor_poleVert_other S hzx hzy hzA p
        rw [hfun]; exact hc'_pole z_lift

private lemma extendColor_mono_boundary {H : CubicHalinGraph V D}
    {hInt : 2 ≤ Fintype.card H.InternalVert} {x : H.Leaf} {u : V}
    {hux : H.tree.Adj u x.1} {huy : H.tree.Adj u (H.succLeaf x).1}
    {c' : TreelikeVert (H.pruneNearLeaves hInt x hux huy) → VertexColor}
    (S : ExtensionSpec H hInt x hux huy c')
    (hc'_bnd : ∀ z' : (H.pruneNearLeaves hInt x hux huy).Leaf,
      (c' (.poleVert z' .l₁) = c' (.leafSplit z' false) →
        ¬ HasInternalSameNeighbor (fun p ↦ c' (.poleVert z' p)) .l₁) ∧
      (c' (.poleVert z' .l₂) = c' (.leafSplit z' true) →
        ¬ HasInternalSameNeighbor (fun p ↦ c' (.poleVert z' p)) .l₂) ∧
      (c' (.poleVert z' .r₁) =
          c' (.leafSplit ((H.pruneNearLeaves hInt x hux huy).succLeaf z') false) →
        ¬ HasInternalSameNeighbor (fun p ↦ c' (.poleVert z' p)) .r₁) ∧
      (c' (.poleVert z' .r₂) =
          c' (.leafSplit ((H.pruneNearLeaves hInt x hux huy).succLeaf z') true) →
        ¬ HasInternalSameNeighbor (fun p ↦ c' (.poleVert z' p)) .r₂))
    (z : H.Leaf) :
    (extendColor S (.poleVert z .l₁) = extendColor S (.leafSplit z false) →
      ¬ HasInternalSameNeighbor (fun p ↦ extendColor S (.poleVert z p)) .l₁) ∧
    (extendColor S (.poleVert z .l₂) = extendColor S (.leafSplit z true) →
      ¬ HasInternalSameNeighbor (fun p ↦ extendColor S (.poleVert z p)) .l₂) ∧
    (extendColor S (.poleVert z .r₁) = extendColor S (.leafSplit (H.succLeaf z) false) →
      ¬ HasInternalSameNeighbor (fun p ↦ extendColor S (.poleVert z p)) .r₁) ∧
    (extendColor S (.poleVert z .r₂) = extendColor S (.leafSplit (H.succLeaf z) true) →
      ¬ HasInternalSameNeighbor (fun p ↦ extendColor S (.poleVert z p)) .r₂) := by
  by_cases hzx : z = x
  · subst z
    have hfun : (fun p ↦ extendColor S (.poleVert x p)) = S.cB :=
      funext fun p ↦ extendColor_poleVert_x S p
    have hp (p : PetersenPoleVert) : extendColor S (.poleVert x p) = S.cB p :=
      extendColor_poleVert_x S p
    have hl1 : extendColor S (.leafSplit x false) = S.cx₁ := extendColor_leafSplit_x_false S
    have hl2 : extendColor S (.leafSplit x true) = S.cx₂ := extendColor_leafSplit_x_true S
    have hr1 : extendColor S (.leafSplit (H.succLeaf x) false) = S.cy₁ :=
      extendColor_leafSplit_y_false S
    have hr2 : extendColor S (.leafSplit (H.succLeaf x) true) = S.cy₂ :=
      extendColor_leafSplit_y_true S
    rw [hfun, hp .l₁, hp .l₂, hp .r₁, hp .r₂, hl1, hl2, hr1, hr2]
    exact ⟨S.hcB_l1, S.hcB_l2, S.hcB_r1, S.hcB_r2⟩
  · by_cases hzy : z = H.succLeaf x
    · let z' := H.pruneNewLeaf hInt x hux huy
      have hfun : (fun p ↦ extendColor S (.poleVert z p)) = fun p ↦ c' (.poleVert z' p) :=
        funext fun p ↦ hzy ▸ extendColor_poleVert_y S p
      have hp (p : PetersenPoleVert) : extendColor S (.poleVert z p) = c' (.poleVert z' p) :=
        hzy ▸ extendColor_poleVert_y S p
      have hl1 : extendColor S (.leafSplit z false) = S.cy₁ :=
        hzy ▸ extendColor_leafSplit_y_false S
      have hl2 : extendColor S (.leafSplit z true) = S.cy₂ :=
        hzy ▸ extendColor_leafSplit_y_true S
      let w := H.succLeaf z
      have hw_eq : w = H.succLeaf (H.succLeaf x) := congrArg H.succLeaf hzy
      have hwx : w ≠ x := fun h ↦
        H.succLeaf_ne_succLeaf_symm x (by
          have h1 := congrArg H.succLeaf.symm h
          rw [hw_eq, Equiv.symm_apply_apply] at h1
          exact h1)
      have hwy : w ≠ H.succLeaf x := by rw [hw_eq]; exact H.succLeaf_ne_self (H.succLeaf x)
      let w' := H.pruneLiftLeaf hInt x hux huy w hwx hwy
      have hw_succ : (H.pruneNearLeaves hInt x hux huy).succLeaf z' = w' := by
        have h1 := H.succLeaf_pruneNearLeaves_newLeaf hInt x hux huy
        refine h1.trans (Subtype.ext (Subtype.ext ?_))
        rw [H.coe_pruneLiftLeaf, H.coe_pruneLiftLeaf, hw_eq]
      have hr1 : extendColor S (.leafSplit w false) =
          c' (.leafSplit ((H.pruneNearLeaves hInt x hux huy).succLeaf z') false) := by
        rw [hw_succ]; exact extendColor_leafSplit_other S hwx hwy false
      have hr2 : extendColor S (.leafSplit w true) =
          c' (.leafSplit ((H.pruneNearLeaves hInt x hux huy).succLeaf z') true) := by
        rw [hw_succ]; exact extendColor_leafSplit_other S hwx hwy true
      rw [hfun, hp .l₁, hp .l₂, hp .r₁, hp .r₂, hl1, hl2, hr1, hr2]
      exact ⟨fun h ↦ S.hcC_r1 h.symm, fun h ↦ S.hcC_r2 h.symm,
        (hc'_bnd z').2.2.1, (hc'_bnd z').2.2.2⟩
    · by_cases hzA : z = H.succLeaf.symm x
      · have hfun : (fun p ↦ extendColor S (.poleVert z p)) = S.cA :=
          funext fun p ↦ hzA ▸ extendColor_poleVert_A S p
        have hp (p : PetersenPoleVert) : extendColor S (.poleVert z p) = S.cA p :=
          hzA ▸ extendColor_poleVert_A S p
        have hAs : H.succLeaf z = x := by rw [hzA]; exact Equiv.apply_symm_apply H.succLeaf x
        have hl1 : extendColor S (.leafSplit z false) =
            c' (.leafSplit (H.pruneLiftLeaf hInt x hux huy (H.succLeaf.symm x)
              (H.succLeaf_symm_ne_self x) (H.succLeaf_ne_succLeaf_symm x).symm) false) :=
          hzA ▸ extendColor_leafSplit_other S (H.succLeaf_symm_ne_self x)
            (H.succLeaf_ne_succLeaf_symm x).symm false
        have hl2 : extendColor S (.leafSplit z true) =
            c' (.leafSplit (H.pruneLiftLeaf hInt x hux huy (H.succLeaf.symm x)
              (H.succLeaf_symm_ne_self x) (H.succLeaf_ne_succLeaf_symm x).symm) true) :=
          hzA ▸ extendColor_leafSplit_other S (H.succLeaf_symm_ne_self x)
            (H.succLeaf_ne_succLeaf_symm x).symm true
        have hr1 : extendColor S (.leafSplit (H.succLeaf z) false) = S.cx₁ := by
          rw [hAs]; exact extendColor_leafSplit_x_false S
        have hr2 : extendColor S (.leafSplit (H.succLeaf z) true) = S.cx₂ := by
          rw [hAs]; exact extendColor_leafSplit_x_true S
        rw [hfun, hp .l₁, hp .l₂, hp .r₁, hp .r₂, hl1, hl2, hr1, hr2]
        exact ⟨S.hcA_l1, S.hcA_l2, S.hcA_r1, S.hcA_r2⟩
      · let z_lift := H.pruneLiftLeaf hInt x hux huy z hzx hzy
        have hfun : (fun p ↦ extendColor S (.poleVert z p)) = fun p ↦ c' (.poleVert z_lift p) :=
          funext fun p ↦ extendColor_poleVert_other S hzx hzy hzA p
        have hp (p : PetersenPoleVert) : extendColor S (.poleVert z p) = c' (.poleVert z_lift p) :=
          extendColor_poleVert_other S hzx hzy hzA p
        have hsz_x : H.succLeaf z ≠ x := fun h ↦ hzA (by
          have h1 := congrArg H.succLeaf.symm h
          rwa [Equiv.symm_apply_apply] at h1)
        have hsz_y : H.succLeaf z ≠ H.succLeaf x := fun h ↦ hzx (H.succLeaf.injective h)
        have hsz_lift : (H.pruneNearLeaves hInt x hux huy).succLeaf z_lift =
            H.pruneLiftLeaf hInt x hux huy (H.succLeaf z) hsz_x hsz_y :=
          H.succLeaf_pruneNearLeaves_other hInt x hux huy z hzA hzx hzy
        have hl1 : extendColor S (.leafSplit z false) = c' (.leafSplit z_lift false) :=
          extendColor_leafSplit_other S hzx hzy false
        have hl2 : extendColor S (.leafSplit z true) = c' (.leafSplit z_lift true) :=
          extendColor_leafSplit_other S hzx hzy true
        have hr1 : extendColor S (.leafSplit (H.succLeaf z) false) =
            c' (.leafSplit ((H.pruneNearLeaves hInt x hux huy).succLeaf z_lift) false) := by
          rw [hsz_lift]; exact extendColor_leafSplit_other S hsz_x hsz_y false
        have hr2 : extendColor S (.leafSplit (H.succLeaf z) true) =
            c' (.leafSplit ((H.pruneNearLeaves hInt x hux huy).succLeaf z_lift) true) := by
          rw [hsz_lift]; exact extendColor_leafSplit_other S hsz_x hsz_y true
        rw [hfun, hp .l₁, hp .l₂, hp .r₁, hp .r₂, hl1, hl2, hr1, hr2]
        exact hc'_bnd z_lift

/-- Extending a $2$-bisection `c'` of `(H.pruneNearLeaves hInt x hux huy).treelikeSnark` along any
valid `ExtensionSpec` produces a $2$-bisection of `H.treelikeSnark`. -/
theorem treelikeSnark_hasKBisection_of_spec {H : CubicHalinGraph V D}
    {hInt : 2 ≤ Fintype.card H.InternalVert} {x : H.Leaf} {u : V}
    {hux : H.tree.Adj u x.1} {huy : H.tree.Adj u (H.succLeaf x).1}
    {c' : TreelikeVert (H.pruneNearLeaves hInt x hux huy) → VertexColor}
    (S : ExtensionSpec H hInt x hux huy c') : H.treelikeSnark.HasKBisection 2 := by
  have hc'_mono : IsVertexColorMonoBounded (H.pruneNearLeaves hInt x hux huy).treelikeSnark 2 c' :=
    (hasVertexColorBisection_iff.mp S.hc').2
  have hc'_loc := (isVertexColorMonoBounded_two_treelikeSnark_iff _ c').mp hc'_mono
  rw [hasKBisection_iff_exists_vertexColor]
  refine ⟨extendColor S, hasVertexColorBisection_iff.mpr ⟨extendColor_isBalanced S, ?_⟩⟩
  rw [isVertexColorMonoBounded_two_treelikeSnark_iff]
  refine ⟨?_, ?_, extendColor_mono_pole S hc'_loc.2.2.1,
    extendColor_mono_boundary S hc'_loc.2.2.2⟩
  · intro w w₁ w₂ h1c h2c ha1 ha2
    by_cases hwx : w = x.1
    · subst w; exact extendColor_mono_treeVert_x S h1c h2c ha1 ha2
    · by_cases hwy : w = (H.succLeaf x).1
      · subst w; exact extendColor_mono_treeVert_y S h1c h2c ha1 ha2
      · by_cases hwu : w = u
        · subst w; exact extendColor_mono_treeVert_u S h1c h2c ha1 ha2
        · exact extendColor_mono_treeVert_other S hc'_loc.1 hwx hwy hwu h1c h2c ha1 ha2
  · intro z b w₁ w₂ h1c h2c ha1 ha2
    by_cases hzx : z = x
    · subst z; exact extendColor_mono_leafSplit_x S b h1c h2c ha1 ha2
    · by_cases hzy : z = H.succLeaf x
      · subst z; exact extendColor_mono_leafSplit_y S b h1c h2c ha1 ha2
      · exact extendColor_mono_leafSplit_other S hc'_loc.2.1 hzx hzy b h1c h2c ha1 ha2

end InductionHelpers

end Papers.arxiv_2102_07667
