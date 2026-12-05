module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alain Hertz, Hadrien Mélot, Sébastien
   Bonte, Gauvain Devillez, Pierre Hauweele, "Upper bounds on the average number of colors in
   the non-equivalent colorings of a graph", arXiv:2105.01120v1,
   https://arxiv.org/abs/2105.01120, DOI: https://doi.org/10.1007/s00373-023-02637-9. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_01120.Basic

import PaperLib.Combinatorics.SimpleGraph.GallaiTree
import PaperLib.Combinatorics.SimpleGraph.GraphicalBell.Operations
import TauCeti.Combinatorics.SimpleGraph.PathGraph
import TauCeti.Combinatorics.SimpleGraph.Sum

/-!
# Connected Component Classification, Component Splitting, and Path Merging (`arXiv:2105.01120v1`)

Structural classification of finite connected simple graphs of maximum degree at most `2` into
cycles and paths, component-splitting and replicated-assembly graph isomorphisms, and the strict
path-merging dominance inequality $A(G \cup P_k \cup P_{k'}) < A(G \cup P_{k + k'})$ from Alain
Hertz, Hadrien Mélot, Sébastien Bonte, Gauvain Devillez, and Pierre Hauweele, *Upper bounds on the
average number of colors in the non-equivalent colorings of a graph* (`arXiv:2105.01120v1`).

All results in this module are proved under the standard Lean axioms.

## Main declarations

- **Connected component classification for degree at most `2`**:
  `isTree_of_connected_of_degree_le_two_of_not_isRegularOfDegree`,
  `nonempty_iso_pathGraph_of_connected_of_degree_le_two`,
  `connected_degree_le_two_iso_cycleGraph_or_pathGraph`.
- **Component-isolation and replicated-assembly isomorphisms**:
  `splitOneComponentIso`, `splitOneComponentIso_symm_inl`, `splitOneComponentIso_symm_inr`,
  `splitTwoComponentsIso`, `splitTwoComponentsIso_symm_inl`, `splitTwoComponentsIso_symm_inr_inl`,
  `splitTwoComponentsIso_symm_inr_inr`,
  `nonempty_iso_replicateGraph_of_forall_component_iso`,
  `nonempty_iso_replicateGraph_sum_of_forall_ne_component_iso`.
- **Path-merging dominance**:
  `avgColorCount_sum_pathGraph_sum_pathGraph_lt` and `componentSplit_witness`.

## Source correspondence

Corresponds to `avcolUB.tex` (`arXiv:2105.01120v1`, Section 4):

- Connected component decomposition for maximum degree `1` and `2` (lines 553–555 and 936):
  `isTree_of_connected_of_degree_le_two_of_not_isRegularOfDegree`,
  `nonempty_iso_pathGraph_of_connected_of_degree_le_two`,
  `connected_degree_le_two_iso_cycleGraph_or_pathGraph`,
  `splitOneComponentIso`, `splitTwoComponentsIso`,
  `nonempty_iso_replicateGraph_of_forall_component_iso`,
  `nonempty_iso_replicateGraph_sum_of_forall_ne_component_iso`.
- Path-merging strict inequality $\mathcal{A}(G' \cup P_k \cup P_{k'}) < \mathcal{A}(G' \cup
  P_{k + k'})$ (lines 936–937): `avgColorCount_sum_pathGraph_sum_pathGraph_lt`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2105_01120

open SimpleGraph

section ComponentClassification

variable {W : Type*}

/-- Every finite connected simple graph of maximum degree at most `2` that is not `2`-regular is a
tree. -/
theorem isTree_of_connected_of_degree_le_two_of_not_isRegularOfDegree [Fintype W]
    {H : SimpleGraph W} [DecidableRel H.Adj] (hconn : H.Connected) (hdeg : ∀ x, H.degree x ≤ 2)
    (hnreg : ¬ H.IsRegularOfDegree 2) : H.IsTree := by
  refine ⟨hconn, isAcyclic_iff_forall_not_isCycle.2 fun v₀ c hc ↦ hnreg fun x ↦ ?_⟩
  have hclosed : ∀ a ∈ c.support, ∀ b, H.Adj a b → b ∈ c.support := fun a ha b hab ↦ by
    have hsub := c.toSubgraph.neighborSet_subset a
    have heq := Set.eq_of_subset_of_ncard_le hsub
      (by rw [ncard_neighborSet, hc.ncard_neighborSet_toSubgraph_eq_two ha]; exact hdeg a)
      (Set.toFinite _)
    have hb : b ∈ c.toSubgraph.neighborSet a := heq.symm ▸ hab
    exact c.mem_verts_toSubgraph.mp (c.toSubgraph.neighborSet_subset_verts a hb)
  have hx : x ∈ c.support := by
    by_contra hnx
    obtain ⟨d, -, ha, hb⟩ := ((hconn.preconnected v₀ x).some).exists_boundary_dart
      {y | y ∈ c.support} (Walk.start_mem_support c) hnx
    exact hb (hclosed d.toProd.1 ha d.toProd.2 d.adj)
  have hle : 2 ≤ H.degree x := by
    rw [← ncard_neighborSet, ← hc.ncard_neighborSet_toSubgraph_eq_two hx]
    exact Set.ncard_le_ncard (c.toSubgraph.neighborSet_subset x) (Set.toFinite _)
  exact le_antisymm (hdeg x) hle

/-- Every finite connected simple graph of maximum degree at most `2` that is not `2`-regular has
at least `1` vertex and is isomorphic to `pathGraph (Fintype.card W)`. -/
theorem nonempty_iso_pathGraph_of_connected_of_degree_le_two [Fintype W] {H : SimpleGraph W}
    [DecidableRel H.Adj] (hconn : H.Connected) (hdeg : ∀ x, H.degree x ≤ 2)
    (hnreg : ¬ H.IsRegularOfDegree 2) :
    1 ≤ Fintype.card W ∧ Nonempty (H ≃g pathGraph (Fintype.card W)) := by
  have htree := isTree_of_connected_of_degree_le_two_of_not_isRegularOfDegree hconn hdeg hnreg
  exact ⟨Fintype.card_pos_iff.mpr hconn.nonempty,
    htree.nonempty_iso_pathGraph_of_degree_le_two hdeg⟩

/-- Every finite connected simple graph of maximum degree at most `2` is either `2`-regular (hence
isomorphic to `cycleGraph (Fintype.card W)` with `3 ≤ Fintype.card W`) or a tree (hence isomorphic
to `pathGraph (Fintype.card W)` with `1 ≤ Fintype.card W`). -/
theorem connected_degree_le_two_iso_cycleGraph_or_pathGraph [Fintype W] {H : SimpleGraph W}
    [DecidableRel H.Adj] (hconn : H.Connected) (hdeg : ∀ x, H.degree x ≤ 2) :
    (3 ≤ Fintype.card W ∧ H.IsRegularOfDegree 2 ∧ Nonempty (H ≃g cycleGraph (Fintype.card W))) ∨
      (1 ≤ Fintype.card W ∧ ¬ H.IsRegularOfDegree 2 ∧ H.IsTree ∧
        Nonempty (H ≃g pathGraph (Fintype.card W))) := by
  by_cases hreg : H.IsRegularOfDegree 2
  · obtain ⟨hcard, hiso⟩ :=
      nonempty_iso_cycleGraph_of_connected_of_isRegularOfDegree_two hconn hreg
    exact Or.inl ⟨hcard, hreg, hiso⟩
  · have htree := isTree_of_connected_of_degree_le_two_of_not_isRegularOfDegree hconn hdeg hreg
    obtain ⟨hcard, hiso⟩ := nonempty_iso_pathGraph_of_connected_of_degree_le_two hconn hdeg hreg
    exact Or.inr ⟨hcard, hreg, htree, hiso⟩

end ComponentClassification

section ComponentIsolation

/-- Splitting a single connected component `C₀` off a simple graph `G` as a right disjoint summand:
`G ≃g G.induce {x | G.connectedComponentMk x ≠ C₀} ⊕g G.induce C₀.supp`. -/
noncomputable def splitOneComponentIso {V : Type*} (G : SimpleGraph V)
    (C₀ : G.ConnectedComponent) :
    G ≃g G.induce {x : V | G.connectedComponentMk x ≠ C₀} ⊕g G.induce C₀.supp := by
  classical
  refine
    { toEquiv :=
        { toFun := fun x ↦ if h : G.connectedComponentMk x = C₀ then
              Sum.inr ⟨x, (ConnectedComponent.mem_supp_iff C₀ x).2 h⟩
            else Sum.inl ⟨x, h⟩
          invFun := Sum.elim Subtype.val Subtype.val
          left_inv := fun x ↦ by by_cases h : G.connectedComponentMk x = C₀ <;> simp [h]
          right_inv := by
            rintro (⟨x, hx⟩ | ⟨x, hx⟩)
            · have hx' : G.connectedComponentMk x ≠ C₀ := hx
              simp [hx']
            · have hx' : G.connectedComponentMk x = C₀ :=
                (ConnectedComponent.mem_supp_iff C₀ x).1 hx
              simp [hx'] }
      map_rel_iff' := by
        intro x y
        simp only [Equiv.coe_fn_mk]
        by_cases hx : G.connectedComponentMk x = C₀ <;>
          by_cases hy : G.connectedComponentMk y = C₀
        · simp [hx, hy]
        · simp only [hx, ↓reduceDIte, hy, sum_adj, false_iff]
          exact fun hadj ↦ hy (hx ▸ (ConnectedComponent.connectedComponentMk_eq_of_adj hadj).symm)
        · simp only [hx, ↓reduceDIte, hy, sum_adj, false_iff]
          exact fun hadj ↦ hx (hy ▸ ConnectedComponent.connectedComponentMk_eq_of_adj hadj)
        · simp [hx, hy] }

@[simp]
theorem splitOneComponentIso_symm_inl {V : Type*} (G : SimpleGraph V)
    (C₀ : G.ConnectedComponent) (x : {x : V | G.connectedComponentMk x ≠ C₀}) :
    (splitOneComponentIso G C₀).symm (Sum.inl x) = x.1 := by rfl

@[simp]
theorem splitOneComponentIso_symm_inr {V : Type*} (G : SimpleGraph V)
    (C₀ : G.ConnectedComponent) (x : C₀.supp) :
    (splitOneComponentIso G C₀).symm (Sum.inr x) = x.1 := by rfl

/-- Splitting two distinct connected components `C₁ ≠ C₂` off a simple graph `G`:
`G ≃g G.induce {x | mk x ≠ C₁ ∧ mk x ≠ C₂} ⊕g (G.induce C₁.supp ⊕g G.induce C₂.supp)`. -/
noncomputable def splitTwoComponentsIso {V : Type*} (G : SimpleGraph V)
    {C₁ C₂ : G.ConnectedComponent} (h12 : C₁ ≠ C₂) :
    G ≃g G.induce {x : V | G.connectedComponentMk x ≠ C₁ ∧ G.connectedComponentMk x ≠ C₂} ⊕g
      (G.induce C₁.supp ⊕g G.induce C₂.supp) := by
  classical
  let f : V → {x : V | G.connectedComponentMk x ≠ C₁ ∧ G.connectedComponentMk x ≠ C₂} ⊕
      (C₁.supp ⊕ C₂.supp) := fun x ↦
    if h1 : G.connectedComponentMk x = C₁ then
      Sum.inr (Sum.inl ⟨x, (ConnectedComponent.mem_supp_iff C₁ x).2 h1⟩)
    else if h2 : G.connectedComponentMk x = C₂ then
      Sum.inr (Sum.inr ⟨x, (ConnectedComponent.mem_supp_iff C₂ x).2 h2⟩)
    else Sum.inl ⟨x, h1, h2⟩
  refine
    { toEquiv :=
        { toFun := f
          invFun := Sum.elim Subtype.val (Sum.elim Subtype.val Subtype.val)
          left_inv := fun x ↦ by
            dsimp only [f]
            by_cases h1 : G.connectedComponentMk x = C₁
            · rw [dite_eq_left h1]; rfl
            · rw [dite_eq_right h1]
              by_cases h2 : G.connectedComponentMk x = C₂ <;>
                [rw [dite_eq_left h2]; rw [dite_eq_right h2]] <;> rfl
          right_inv := by
            rintro (⟨x, hx1, hx2⟩ | ⟨x, hx1⟩ | ⟨x, hx2⟩)
            · dsimp only [Sum.elim_inl, f]; rw [dite_eq_right hx1, dite_eq_right hx2]
            · dsimp only [Sum.elim_inr, Sum.elim_inl, f]
              rw [dite_eq_left ((ConnectedComponent.mem_supp_iff C₁ x).1 hx1)]
            · dsimp only [Sum.elim_inr, f]
              have hx2' := (ConnectedComponent.mem_supp_iff C₂ x).1 hx2
              rw [dite_eq_right (fun h ↦ h12 (h.symm.trans hx2')), dite_eq_left hx2'] }
      map_rel_iff' := fun {x y} ↦ by
        dsimp only [Equiv.coe_fn_mk, f]
        by_cases hx1 : G.connectedComponentMk x = C₁ <;>
          by_cases hy1 : G.connectedComponentMk y = C₁
        · rw [dite_eq_left hx1, dite_eq_left hy1]; simp
        · rw [dite_eq_left hx1, dite_eq_right hy1]
          by_cases hy2 : G.connectedComponentMk y = C₂ <;>
            [rw [dite_eq_left hy2]; rw [dite_eq_right hy2]] <;>
            exact ⟨Bool.noConfusion, fun hadj ↦ False.elim
              (hy1 (hx1 ▸ (ConnectedComponent.connectedComponentMk_eq_of_adj hadj).symm))⟩
        · rw [dite_eq_right hx1, dite_eq_left hy1]
          by_cases hx2 : G.connectedComponentMk x = C₂ <;>
            [rw [dite_eq_left hx2]; rw [dite_eq_right hx2]] <;>
            exact ⟨Bool.noConfusion, fun hadj ↦
              False.elim (hx1 (hy1 ▸ ConnectedComponent.connectedComponentMk_eq_of_adj hadj))⟩
        · rw [dite_eq_right hx1, dite_eq_right hy1]
          by_cases hx2 : G.connectedComponentMk x = C₂ <;>
            by_cases hy2 : G.connectedComponentMk y = C₂
          · rw [dite_eq_left hx2, dite_eq_left hy2]; simp
          · rw [dite_eq_left hx2, dite_eq_right hy2]
            exact ⟨Bool.noConfusion, fun hadj ↦ False.elim
              (hy2 (hx2 ▸ (ConnectedComponent.connectedComponentMk_eq_of_adj hadj).symm))⟩
          · rw [dite_eq_right hx2, dite_eq_left hy2]
            exact ⟨Bool.noConfusion, fun hadj ↦
              False.elim (hx2 (hy2 ▸ ConnectedComponent.connectedComponentMk_eq_of_adj hadj))⟩
          · rw [dite_eq_right hx2, dite_eq_right hy2]; simp }

@[simp]
theorem splitTwoComponentsIso_symm_inl {V : Type*} (G : SimpleGraph V)
    {C₁ C₂ : G.ConnectedComponent} (h12 : C₁ ≠ C₂)
    (x : {x : V | G.connectedComponentMk x ≠ C₁ ∧ G.connectedComponentMk x ≠ C₂}) :
    (splitTwoComponentsIso G h12).symm (Sum.inl x) = x.1 := by rfl

@[simp]
theorem splitTwoComponentsIso_symm_inr_inl {V : Type*} (G : SimpleGraph V)
    {C₁ C₂ : G.ConnectedComponent} (h12 : C₁ ≠ C₂) (x : C₁.supp) :
    (splitTwoComponentsIso G h12).symm (Sum.inr (Sum.inl x)) = x.1 := by rfl

@[simp]
theorem splitTwoComponentsIso_symm_inr_inr {V : Type*} (G : SimpleGraph V)
    {C₁ C₂ : G.ConnectedComponent} (h12 : C₁ ≠ C₂) (x : C₂.supp) :
    (splitTwoComponentsIso G h12).symm (Sum.inr (Sum.inr x)) = x.1 := by rfl

/-- If every connected component of a finite graph `G` is isomorphic to `H`, then `G` is isomorphic
to `replicateGraph (Nat.card G.ConnectedComponent) H`. -/
theorem nonempty_iso_replicateGraph_of_forall_component_iso {V W : Type*} [Finite V]
    (G : SimpleGraph V) (H : SimpleGraph W)
    (hC : ∀ C : G.ConnectedComponent, Nonempty (G.induce C.supp ≃g H)) :
    Nonempty (G ≃g replicateGraph (Nat.card G.ConnectedComponent) H) := by
  classical
  let eC : G.ConnectedComponent ≃ Fin (Nat.card G.ConnectedComponent) :=
    Finite.equivFin G.ConnectedComponent
  let φ : ∀ C : G.ConnectedComponent, G.induce C.supp ≃g H := fun C ↦ (hC C).some
  have hback : ∀ (C₁ C₂ : G.ConnectedComponent) (_ : C₁ = C₂) (z : C₁.supp),
      ((φ C₂).symm (φ C₁ z)).1 = z.1 := by rintro C _ rfl z; simp
  have hfwd : ∀ (C₁ C₂ : G.ConnectedComponent) (_ : C₁ = C₂) (u₁ : C₁.supp) (u₂ : C₂.supp),
      u₁.1 = u₂.1 → (eC C₂, φ C₂ u₂) = (eC C₁, φ C₁ u₁) := by
    rintro C _ rfl ⟨_, _⟩ ⟨_, _⟩ (rfl : _ = _); rfl
  have hadj : ∀ (C D : G.ConnectedComponent) (u : C.supp) (v : D.supp),
      (eC C = eC D ∧ H.Adj (φ C u) (φ D v)) ↔ G.Adj u.1 v.1 := fun C D u v ↦
    ⟨fun ⟨heq, h⟩ ↦ by obtain rfl := eC.injective heq; exact (φ C).map_adj_iff.1 h, fun h ↦ by
      have hu := (ConnectedComponent.mem_supp_iff C u.1).1 u.2
      have hv := (ConnectedComponent.mem_supp_iff D v.1).1 v.2
      have hCD : C = D :=
        hu.symm.trans ((ConnectedComponent.connectedComponentMk_eq_of_adj h).trans hv)
      subst hCD; exact ⟨rfl, (φ C).map_adj_iff.2 h⟩⟩
  refine ⟨{ toEquiv :=
      { toFun := fun x ↦ (eC (G.connectedComponentMk x),
          φ (G.connectedComponentMk x) ⟨x, ConnectedComponent.connectedComponentMk_mem⟩)
        invFun := fun q ↦ ((φ (eC.symm q.1)).symm q.2).1
        left_inv := fun x ↦ hback _ _ (eC.left_inv _).symm
          ⟨x, ConnectedComponent.connectedComponentMk_mem⟩
        right_inv := fun ⟨i, w⟩ ↦ by
          let z := (φ (eC.symm i)).symm w
          have hz := (ConnectedComponent.mem_supp_iff _ z.1).1 z.2
          exact (hfwd _ _ hz.symm z ⟨z.1, ConnectedComponent.connectedComponentMk_mem⟩ rfl).trans
            (Prod.ext (eC.apply_symm_apply i) ((φ (eC.symm i)).apply_symm_apply w)) }
            map_rel_iff' := fun {x y} ↦ (replicateGraph_adj _ _ _ _).trans
              (hadj _ _ ⟨x, ConnectedComponent.connectedComponentMk_mem⟩
                ⟨y, ConnectedComponent.connectedComponentMk_mem⟩) }⟩

/-- If a connected component `C₀` of a finite graph `G` is isomorphic to `R` and every other
connected component `C ≠ C₀` is isomorphic to `H`, then `G` is isomorphic to
`replicateGraph (Nat.card {C : G.ConnectedComponent // C ≠ C₀}) H ⊕g R`. -/
theorem nonempty_iso_replicateGraph_sum_of_forall_ne_component_iso {V W U : Type*} [Finite V]
    (G : SimpleGraph V) (H : SimpleGraph W) (R : SimpleGraph U) (C₀ : G.ConnectedComponent)
    (hC₀ : Nonempty (G.induce C₀.supp ≃g R))
    (hC : ∀ C : G.ConnectedComponent, C ≠ C₀ → Nonempty (G.induce C.supp ≃g H)) :
    Nonempty (G ≃g replicateGraph (Nat.card {C : G.ConnectedComponent // C ≠ C₀}) H ⊕g R) := by
  classical
  let S := {C : G.ConnectedComponent // C ≠ C₀}
  let eC : S ≃ Fin (Nat.card S) := Finite.equivFin S
  let φ : ∀ c : S, G.induce c.1.supp ≃g H := fun c ↦ (hC c.1 c.2).some
  let ψ : G.induce C₀.supp ≃g R := hC₀.some
  have hback : ∀ (c₁ c₂ : S) (_ : c₁ = c₂) (z : c₁.1.supp),
      ((φ c₂).symm (φ c₁ z)).1 = z.1 := by rintro c _ rfl z; simp
  have hfwd : ∀ (c₁ c₂ : S) (_ : c₁ = c₂) (u₁ : c₁.1.supp) (u₂ : c₂.1.supp),
      u₁.1 = u₂.1 → (eC c₂, φ c₂ u₂) = (eC c₁, φ c₁ u₁) := by
    rintro c _ rfl ⟨_, _⟩ ⟨_, _⟩ (rfl : _ = _); rfl
  have hadj : ∀ (c d : S) (u : c.1.supp) (v : d.1.supp),
      (eC c = eC d ∧ H.Adj (φ c u) (φ d v)) ↔ G.Adj u.1 v.1 := fun c d u v ↦
    ⟨fun ⟨heq, h⟩ ↦ by obtain rfl := eC.injective heq; exact (φ c).map_adj_iff.1 h, fun h ↦ by
      have hu := (ConnectedComponent.mem_supp_iff c.1 u.1).1 u.2
      have hv := (ConnectedComponent.mem_supp_iff d.1 v.1).1 v.2
      have hcd : c = d := Subtype.ext
        (hu.symm.trans ((ConnectedComponent.connectedComponentMk_eq_of_adj h).trans hv))
      subst hcd; exact ⟨rfl, (φ c).map_adj_iff.2 h⟩⟩
  let f : V → (Fin (Nat.card S) × W) ⊕ U := fun x ↦
    if hx : G.connectedComponentMk x = C₀ then
      Sum.inr (ψ ⟨x, (ConnectedComponent.mem_supp_iff C₀ x).2 hx⟩)
    else Sum.inl (eC ⟨G.connectedComponentMk x, hx⟩,
      φ ⟨G.connectedComponentMk x, hx⟩ ⟨x, ConnectedComponent.connectedComponentMk_mem⟩)
  refine ⟨{ toEquiv :=
      { toFun := f
        invFun := Sum.elim (fun q ↦ ((φ (eC.symm q.1)).symm q.2).1) (fun u ↦ (ψ.symm u).1)
        left_inv := fun x ↦ by
          dsimp only [f]
          by_cases hx : G.connectedComponentMk x = C₀
          · rw [dite_eq_left hx]; dsimp only [Sum.elim_inr]
            exact congrArg Subtype.val
              (ψ.left_inv ⟨x, (ConnectedComponent.mem_supp_iff C₀ x).2 hx⟩)
          · rw [dite_eq_right hx]; dsimp only [Sum.elim_inl]
            exact hback _ _ (eC.left_inv _).symm ⟨x, ConnectedComponent.connectedComponentMk_mem⟩
        right_inv := by
          rintro (⟨i, w⟩ | u)
          · let c := eC.symm i; let z := (φ c).symm w
            have hz := (ConnectedComponent.mem_supp_iff c.1 z.1).1 z.2
            have hne : G.connectedComponentMk z.1 ≠ C₀ := hz.trans_ne c.2
            dsimp only [Sum.elim_inl, f]; rw [dite_eq_right hne]
            exact congrArg Sum.inl ((hfwd c ⟨G.connectedComponentMk z.1, hne⟩
              (Subtype.ext hz.symm) z ⟨z.1, ConnectedComponent.connectedComponentMk_mem⟩ rfl).trans
              (Prod.ext (eC.apply_symm_apply i) ((φ c).apply_symm_apply w)))
          · let z := ψ.symm u
            have hz := (ConnectedComponent.mem_supp_iff C₀ z.1).1 z.2
            dsimp only [Sum.elim_inr, f]; rw [dite_eq_left hz]
            exact congrArg Sum.inr (ψ.apply_symm_apply u) }
            map_rel_iff' := fun {x y} ↦ by
              dsimp only [Equiv.coe_fn_mk, f]
              by_cases hx : G.connectedComponentMk x = C₀ <;>
                by_cases hy : G.connectedComponentMk y = C₀
              · rw [dite_eq_left hx, dite_eq_left hy]
                simp only [sum_adj_inr, ψ.map_adj_iff, induce_adj]
              · rw [dite_eq_left hx, dite_eq_right hy]
                exact ⟨Bool.noConfusion, fun h ↦ False.elim
                  (hy (hx ▸ (ConnectedComponent.connectedComponentMk_eq_of_adj h).symm))⟩
              · rw [dite_eq_right hx, dite_eq_left hy]
                exact ⟨Bool.noConfusion, fun h ↦
                  False.elim (hx (hy ▸ ConnectedComponent.connectedComponentMk_eq_of_adj h))⟩
              · rw [dite_eq_right hx, dite_eq_right hy]
                exact (replicateGraph_adj _ _ _ _).trans
                  (hadj _ _ ⟨x, ConnectedComponent.connectedComponentMk_mem⟩
                    ⟨y, ConnectedComponent.connectedComponentMk_mem⟩) }⟩

end ComponentIsolation

section PathMerging

private def sumPathDeleteEdgeIso {V : Type*} (G : SimpleGraph V) {k k' : ℕ}
    (hk : 1 ≤ k) (hk' : 1 ≤ k') :
    (G ⊕g pathGraph (k + k')).deleteEdges
        {s(Sum.inr ⟨k - 1, by omega⟩, Sum.inr ⟨k, by omega⟩)} ≃g
      G ⊕g (pathGraph k ⊕g pathGraph k') where
  toEquiv :=
    { toFun := fun
        | Sum.inl x => Sum.inl x
        | Sum.inr i =>
          if hi : i.val < k then Sum.inr (Sum.inl ⟨i.val, hi⟩)
          else Sum.inr (Sum.inr ⟨i.val - k, by omega⟩)
      invFun := fun
        | Sum.inl x => Sum.inl x
        | Sum.inr (Sum.inl a) => Sum.inr ⟨a.val, by omega⟩
        | Sum.inr (Sum.inr b) => Sum.inr ⟨k + b.val, by omega⟩
      left_inv := by
        rintro (x | i); · rfl
        by_cases hi : i.val < k
        · simp [hi]
        · simp [hi, Fin.ext_iff]; omega
      right_inv := by
        rintro (x | a | b); · rfl
        · simp [a.isLt]
        · have hb : ¬ (k + b.val < k) := by omega
          simp [hb] }
  map_rel_iff' := by
    rintro (a | i) (b | j)
    · simp [deleteEdges_adj]
    · by_cases hj : j.val < k <;> simp [hj, deleteEdges_adj]
    · by_cases hi : i.val < k <;> simp [hi, deleteEdges_adj]
    · have := i.isLt; have := j.isLt
      simp only [Equiv.coe_fn_mk, deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff,
        sum_adj_inr, Sum.inr.injEq, Fin.ext_iff, pathGraph_adj]
      by_cases hi : i.val < k <;> by_cases hj : j.val < k
      · simp only [hi, hj, ↓reduceDIte, sum_adj_inr, sum_adj_inl, pathGraph_adj]; omega
      · rw [dite_eq_left hi, dite_eq_right hj, sum_adj_inr]
        exact iff_of_false (not_adj_sum_inl_inr _ _) (by omega)
      · rw [dite_eq_right hi, dite_eq_left hj, sum_adj_inr]
        exact iff_of_false (fun h ↦ Bool.noConfusion h) (by omega)
      · simp only [hi, hj, ↓reduceDIte, sum_adj_inr, pathGraph_adj]; omega

private def sumPathMergeIso {V : Type*} (G : SimpleGraph V) {k k' : ℕ}
    (hk : 1 ≤ k) (hk' : 1 ≤ k') :
    (G ⊕g pathGraph (k + k')).mergeVertices
        (Sum.inr ⟨k - 1, by omega⟩) (Sum.inr ⟨k, by omega⟩) ≃g
      G ⊕g pathGraph (k + k' - 1) where
  toEquiv :=
    { toFun := fun
        | ⟨Sum.inl a, _⟩ => Sum.inl a
        | ⟨Sum.inr i, hi⟩ =>
          if hik : i.val < k then Sum.inr ⟨i.val, by omega⟩
          else Sum.inr ⟨i.val - 1, by
            have : i.val ≠ k := fun h ↦ hi (congrArg Sum.inr (Fin.ext h)); omega⟩
      invFun := fun
        | Sum.inl a => ⟨Sum.inl a, by simp⟩
        | Sum.inr j =>
          if hjk : j.val < k then ⟨Sum.inr ⟨j.val, by omega⟩, by simp [Fin.ext_iff]; omega⟩
          else ⟨Sum.inr ⟨j.val + 1, by omega⟩, by simp [Fin.ext_iff]; omega⟩
      left_inv := by
        rintro ⟨a | i, hi⟩; · rfl
        have : i.val ≠ k := fun h ↦ hi (congrArg Sum.inr (Fin.ext h))
        by_cases hik : i.val < k
        · simp [hik]
        · have hik' : ¬ (i.val - 1 < k) := by omega
          simp [hik, hik', Fin.ext_iff]; omega
      right_inv := by
        rintro (a | j); · rfl
        by_cases hjk : j.val < k
        · simp [hjk]
        · have hjk' : ¬ (j.val + 1 < k) := by omega
          simp [hjk, hjk'] }
  map_rel_iff' := by
    rintro ⟨a | i, ha⟩ ⟨b | j, hb⟩
    · rw [mergeVertices_adj_of_ne (by simp) (by simp)]
      simp
    · by_cases hjk : j.val < k <;> simp [hjk, mergeVertices_adj]
    · by_cases hik : i.val < k <;> simp [hik, mergeVertices_adj]
    · have hi : i.val ≠ k := fun h ↦ ha (congrArg Sum.inr (Fin.ext h))
      have hj : j.val ≠ k := fun h ↦ hb (congrArg Sum.inr (Fin.ext h))
      have := i.isLt; have := j.isLt
      have hne_sub : (⟨Sum.inr i, ha⟩ : {x : V ⊕ Fin (k + k') // x ≠ _}) ≠ ⟨Sum.inr j, hb⟩ ↔
          i.val ≠ j.val :=
        ⟨fun h heq ↦ h (Subtype.ext (congrArg Sum.inr (Fin.ext heq))),
          fun h heq ↦ h (Fin.ext_iff.1 (Sum.inr.inj (Subtype.mk.inj heq)))⟩
      rw [mergeVertices_adj, hne_sub]
      simp only [Equiv.coe_fn_mk, sum_adj_inr, ne_eq, Sum.inr.injEq, Fin.ext_iff, pathGraph_adj]
      by_cases hik : i.val < k <;> by_cases hjk : j.val < k <;>
        simp only [hik, hjk, ↓reduceDIte, sum_adj_inr, pathGraph_adj] <;> omega

private def sumPathInduceLastIso {V : Type*} (G : SimpleGraph V) {m : ℕ} (hm : 1 ≤ m) :
    (G ⊕g pathGraph m).induce ({Sum.inr ⟨m - 1, by omega⟩}ᶜ : Set (V ⊕ Fin m)) ≃g
      G ⊕g pathGraph (m - 1) where
  toEquiv :=
    { toFun := fun
        | ⟨Sum.inl a, _⟩ => Sum.inl a
        | ⟨Sum.inr i, hi⟩ => Sum.inr ⟨i.val, by
            have : i.val ≠ m - 1 := fun h ↦ hi (congrArg Sum.inr (Fin.ext h)); omega⟩
      invFun := fun
        | Sum.inl a => ⟨Sum.inl a, by simp⟩
        | Sum.inr j => ⟨Sum.inr ⟨j.val, by omega⟩, by simp [Fin.ext_iff]; omega⟩
      left_inv := by rintro ⟨a | i, _⟩ <;> rfl
      right_inv := by rintro (a | j) <;> rfl }
  map_rel_iff' := by rintro ⟨a | i, _⟩ ⟨b | j, _⟩ <;> simp [pathGraph_adj]

/-- Merging two disjoint path components `pathGraph k` and `pathGraph k'` (`1 ≤ k`, `1 ≤ k'`) into
`pathGraph (k + k')` inside any finite disjoint sum `G ⊕g ·` strictly increases `avgColorCount`:
`A(G ⊕g (P_k ⊕g P_{k'})) < A(G ⊕g P_{k + k'})`. -/
theorem avgColorCount_sum_pathGraph_sum_pathGraph_lt {V : Type*} [Finite V] (G : SimpleGraph V)
    {k k' : ℕ} (hk : 1 ≤ k) (hk' : 1 ≤ k') :
    (G ⊕g (pathGraph k ⊕g pathGraph k')).avgColorCount <
      (G ⊕g pathGraph (k + k')).avgColorCount := by
  let M := G ⊕g pathGraph (k + k')
  let u : V ⊕ Fin (k + k') := Sum.inr ⟨k - 1, by omega⟩
  let v : V ⊕ Fin (k + k') := Sum.inr ⟨k, by omega⟩
  have hadj : M.Adj u v := by simp only [M, u, v, sum_adj_inr, pathGraph_adj]; omega
  let w : V ⊕ Fin (k + k') := Sum.inr ⟨k + k' - 1, by omega⟩
  have hw_simp : M.IsSimplicial w := by
    rw [isSimplicial_iff]; rintro (a | i) hxi (b | j) hyj hne
    exacts [by simp [M, w] at hxi, by simp [M, w] at hxi, by simp [M, w] at hyj, by
      simp only [mem_neighborSet, M, w, sum_adj_inr, pathGraph_adj] at hxi hyj
      exact (hne (congrArg Sum.inr (Fin.ext (by omega)))).elim]
  have hlt_merge : (M.mergeVertices u v).avgColorCount < M.avgColorCount := by
    rw [(sumPathMergeIso G hk hk').avgColorCount_eq,
      ← (sumPathInduceLastIso G (by omega : 1 ≤ k + k')).avgColorCount_eq]
    exact SimpleGraph.avgColorCount_induce_compl_lt_of_isSimplicial M w hw_simp
  have hB : ((M.deleteEdges {s(u, v)}).graphicalBell : ℝ) =
      (M.graphicalBell : ℝ) + ∑ _ : Fin 1, (1 : ℝ) * ((M.mergeVertices u v).graphicalBell : ℝ) := by
    simp [← SimpleGraph.graphicalBell_add_mergeVertices_eq_deleteEdges M hadj]
  have hT : ((M.deleteEdges {s(u, v)}).graphicalTwoBell : ℝ) =
      (M.graphicalTwoBell : ℝ) +
        ∑ _ : Fin 1, (1 : ℝ) * ((M.mergeVertices u v).graphicalTwoBell : ℝ) := by
    simp [← SimpleGraph.graphicalTwoBell_add_mergeVertices_eq_deleteEdges M hadj]
  have hlt_del : (M.deleteEdges {s(u, v)}).avgColorCount < M.avgColorCount :=
    avgColorCount_lt_of_linear_comb (by decide) (M.deleteEdges {s(u, v)}) M
      (fun _ ↦ M.mergeVertices u v) (fun _ ↦ 1) (fun _ ↦ zero_lt_one) hB hT (fun _ ↦ hlt_merge)
  rwa [(sumPathDeleteEdgeIso G hk hk').avgColorCount_eq] at hlt_del

end PathMerging

section Witness

/-- Concrete non-vacuity witness for component classification and path-merging dominance:
`pathGraph 3` is a connected tree of maximum degree at most `2` that is not `2`-regular, and
merging `P₂ ⊕g P₂` into `P₄` alongside `K₁` strictly increases `avgColorCount`. -/
theorem componentSplit_witness :
    (pathGraph 3).IsTree ∧
      ((⊤ : SimpleGraph (Fin 1)) ⊕g (pathGraph 2 ⊕g pathGraph 2)).avgColorCount <
        ((⊤ : SimpleGraph (Fin 1)) ⊕g pathGraph 4).avgColorCount := by
  have h01 : (pathGraph 3).Reachable 0 1 := Adj.reachable (by decide)
  have h12 : (pathGraph 3).Reachable 1 2 := Adj.reachable (by decide)
  have hconn : (pathGraph 3).Connected := by
    refine Connected.mk fun u v ↦ ?_
    fin_cases u <;> fin_cases v
    exacts [Reachable.refl _, h01, h01.trans h12, h01.symm, Reachable.refl _, h12,
      (h01.trans h12).symm, h12.symm, Reachable.refl _]
  have hdeg : ∀ x : Fin 3, (pathGraph 3).degree x ≤ 2 := fun x ↦ by fin_cases x <;> decide
  have hnreg : ¬ (pathGraph 3).IsRegularOfDegree 2 := fun h ↦ by
    have h0 := h (0 : Fin 3)
    revert h0; decide
  exact ⟨isTree_of_connected_of_degree_le_two_of_not_isRegularOfDegree hconn hdeg hnreg,
    avgColorCount_sum_pathGraph_sum_pathGraph_lt (⊤ : SimpleGraph (Fin 1)) (k := 2) (k' := 2)
      (by decide) (by decide)⟩

end Witness

end Papers.arxiv_2105_01120
