module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kenneth Levasseur, ""Pass the Buck" on a
   Rooted Tree", arXiv:2101.02572, https://arxiv.org/abs/2101.02572. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_02572.DirectFormula
public import Papers.arxiv_2101_02572.TreeArray

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Soundness of Section 4 Implementation and Verified Paper Examples

This module bridges the executable Section 4 algorithms in `TreeArray.lean` (`toOrderedTree`,
`treeRootRestDirect`, `treePeriodDirect`, `treeRestorationDirect`, `directRestorationList`) to the
canonical stochastic-abacus quantities (`restorationFun`, `restorationNumber`, `treePeriod`,
`SimpleGraph.restorationTotal`, `SimpleGraph.passTheBuckWinProb`) proved via Theorems 1 and 2:

1. **Parent-array / rooted-tree equivalence**: `arrayChildren T k` coincides with the rooted-tree
   children `hG.children r k` of `G = SimpleGraph.graphOfParentMap (toParentMap T r)`, and
   `(toOrderedTree T k).preOrderLabels` has the same vertex set as `hG.sector r k`.
2. **Algorithmic soundness**: `treeRootRestDirect`, `treePeriodDirect`, `treeRestorationDirect`,
   and `directRestorationList` compute exact `restorationNumber`, `treePeriod`, and
   `restorationFun` values on any valid parent array or spanning edge list.
3. **Verified examples from Sections 1–4**: the complete binary tree of level `3`
   (`completeBinaryTree3Edges`, Figure 1), the `8`-vertex tree `test1` (Figures 2–3), and the
   `26`-vertex tree `test2` (Figure 4, with `64,663,283 > 64,000,000` chips deposited into the
   root and root winning probability `27,783,522 / 64,663,283`).

## Source correspondence

Formalizes the correctness of Sections 1–4 computations (Introduction line 483, Section 2 lines
521–529, Section 4 lines 593–681) in
`PassTheBuckRootedTree_source.tex`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2101_02572

open Finset SimpleGraph

/-! ### 1. Parent-Array Children and Sectors in `graphOfParentMap` -/

section ParentTreeBridge

private lemma validArrayRec {n : ℕ} {T : Fin n → ℕ} {r : Fin n} (hT : IsValidParentArray T r)
    {P : Fin n → Prop} (hstep : ∀ k, (∀ c ∈ arrayChildren T k, P c) → P k) (k : Fin n) :
    P k := by
  let G := SimpleGraph.graphOfParentMap (toParentMap T r)
  have hG : G.IsTree := hT.isTree_graphOfParentMap
  have hroot : hG.rootParent r = toParentMap T r := by
    have h := (SimpleGraph.rootedTreeEquivParentMap r).apply_symm_apply
      ⟨toParentMap T r, hT.toParentMap_root, hT.exists_iterate_eq_root⟩
    exact congrArg Subtype.val h
  have hdist_lt : ∀ v : Fin n, G.dist r v < n := fun v ↦ by
    have hlen := (hG.uniquePath_isPath r v).support_nodup.length_le_card
    rw [Walk.length_support, hG.uniquePath_length_eq_dist, Fintype.card_fin] at hlen
    omega
  have hchild_dist : ∀ {u c : Fin n}, c ∈ arrayChildren T u → G.dist r c = G.dist r u + 1 := by
    intro u c hc
    obtain ⟨hc_ne, hpc⟩ := (mem_arrayChildren_iff_toParentMap hT u c).mp hc
    have hd := hG.dist_rootParent_add_one hc_ne
    rw [hroot, hpc, G.dist_comm (u := c) (v := r), G.dist_comm (u := u) (v := r)] at hd
    exact hd.symm
  have haux : ∀ m (j : Fin n), n - 1 - G.dist r j = m → P j := fun m ↦ by
    induction m with
    | zero =>
      intro j hj
      have hj_lt := hdist_lt j
      refine hstep j fun c hc ↦ ?_
      have hc_lt := hdist_lt c
      have hc_d := hchild_dist hc
      omega
    | succ m ih =>
      intro j hj
      refine hstep j fun c hc ↦ ?_
      have hc_lt := hdist_lt c
      have hc_d := hchild_dist hc
      exact ih c (by omega)
  exact haux (n - 1 - G.dist r k) k rfl

/-- On a valid parent array `T` with root `r`, the `rootParent` of
`G = SimpleGraph.graphOfParentMap (toParentMap T r)` equals `toParentMap T r`. -/
theorem rootParent_graphOfParentMap {n : ℕ} {T : Fin n → ℕ} {r : Fin n}
    (hT : IsValidParentArray T r) :
    hT.isTree_graphOfParentMap.rootParent r = toParentMap T r := by
  have h := (SimpleGraph.rootedTreeEquivParentMap r).apply_symm_apply
    ⟨toParentMap T r, hT.toParentMap_root, hT.exists_iterate_eq_root⟩
  exact congrArg Subtype.val h

/-- `c ∈ arrayChildren T k` iff `c` is a rooted-tree child of `k` in
`G = SimpleGraph.graphOfParentMap (toParentMap T r)`. -/
theorem mem_arrayChildren_iff_isChild {n : ℕ} {T : Fin n → ℕ} {r : Fin n}
    (hT : IsValidParentArray T r) (k c : Fin n) :
    c ∈ arrayChildren T k ↔ hT.isTree_graphOfParentMap.IsChild r k c := by
  let G := SimpleGraph.graphOfParentMap (toParentMap T r)
  have hG : G.IsTree := hT.isTree_graphOfParentMap
  have hroot : hG.rootParent r = toParentMap T r := rootParent_graphOfParentMap hT
  constructor
  · intro hc
    obtain ⟨hc_ne, hpc⟩ := (mem_arrayChildren_iff_toParentMap hT k c).mp hc
    have hadj : G.Adj k c := by
      have h := hG.adj_rootParent_of_ne hc_ne
      rw [hroot, hpc] at h
      exact h.symm
    have hdist : G.dist r c = G.dist r k + 1 := by
      have hd := hG.dist_rootParent_add_one hc_ne
      rw [hroot, hpc, G.dist_comm (u := c) (v := r), G.dist_comm (u := k) (v := r)] at hd
      exact hd.symm
    exact (hG.isChild_iff_adj_and_dist_eq).mpr ⟨hadj, hdist⟩
  · intro hc
    have hc_ne : c ≠ r := hc.ne_root
    obtain ⟨hadj, hdist⟩ := (hG.isChild_iff_adj_and_dist_eq).mp hc
    rw [SimpleGraph.graphOfParentMap_adj] at hadj
    rcases hadj.2 with hkc | hck
    · exfalso
      by_cases hkr : k = r
      · subst hkr
        rw [hT.toParentMap_root] at hkc
        exact hc_ne hkc.symm
      · have hd := hG.dist_rootParent_add_one hkr
        rw [hroot, hkc, G.dist_comm (u := c) (v := r), G.dist_comm (u := k) (v := r)] at hd
        omega
    · exact (mem_arrayChildren_iff_toParentMap hT k c).mpr ⟨hc_ne, hck⟩

/-- For every `k : Fin n`, the vertex labels in `(toOrderedTree T k).preOrderLabels` coincide with
the rooted-tree sector `hT.isTree_graphOfParentMap.sector r k`. -/
theorem mem_preOrderLabels_toOrderedTree_iff_mem_sector {n : ℕ} {T : Fin n → ℕ} {r : Fin n}
    (hT : IsValidParentArray T r) (k x : Fin n) :
    x ∈ (toOrderedTree T k).preOrderLabels ↔ x ∈ hT.isTree_graphOfParentMap.sector r k := by
  let G := SimpleGraph.graphOfParentMap (toParentMap T r)
  have hG : G.IsTree := hT.isTree_graphOfParentMap
  refine validArrayRec hT
    (P := fun j ↦ x ∈ (toOrderedTree T j).preOrderLabels ↔ x ∈ hG.sector r j)
    (fun j ih ↦ ?_) k
  rw [toOrderedTree_eq hT j, OrderedTree.mem_preOrderLabels_node_iff,
    hG.sector_eq_insert_biUnion_children r j, Set.mem_insert_iff, Set.mem_iUnion₂]
  constructor
  · rintro (rfl | ⟨t, ht, hxt⟩)
    · exact Or.inl rfl
    · rw [List.mem_map] at ht
      obtain ⟨c, hc, rfl⟩ := ht
      refine Or.inr ⟨c, (hG.mem_children_iff).mpr ((mem_arrayChildren_iff_isChild hT j c).mp hc),
        (ih c hc).mp hxt⟩
  · rintro (rfl | ⟨c, hc, hxc⟩)
    · exact Or.inl rfl
    · have hc_arr : c ∈ arrayChildren T j :=
        (mem_arrayChildren_iff_isChild hT j c).mpr ((hG.mem_children_iff).mp hc)
      exact Or.inr ⟨toOrderedTree T c, List.mem_map.mpr ⟨c, hc_arr, rfl⟩, (ih c hc_arr).mpr hxc⟩

end ParentTreeBridge

/-! ### 2. Sector Subtree Isomorphism and Direct-Formula Soundness -/

section DirectSoundness

private lemma restorationNumber_eq_of_eq {V : Type*} {G₁ G₂ : SimpleGraph V} (h : G₁ = G₂)
    (hf1 hf2 : Fintype V) (hd1 hd2 : DecidableEq V)
    (ha1 : DecidableRel G₁.Adj) (ha2 : DecidableRel G₂.Adj) (r : V) :
    @restorationNumber V hf1 hd1 G₁ ha1 r = @restorationNumber V hf2 hd2 G₂ ha2 r := by
  subst h
  have h1 : hf1 = hf2 := Subsingleton.elim _ _
  have h2 : hd1 = hd2 := Subsingleton.elim _ _
  have h3 : ha1 = ha2 := funext fun _ ↦ funext fun _ ↦ Subsingleton.elim _ _
  subst h1 h2 h3; rfl

private lemma restorationFun_eq_of_eq {V : Type*} {G₁ G₂ : SimpleGraph V} (h : G₁ = G₂)
    (hf1 hf2 : Fintype V) (hd1 hd2 : DecidableEq V)
    (ha1 : DecidableRel G₁.Adj) (ha2 : DecidableRel G₂.Adj) (r w : V) :
    @restorationFun V hf1 hd1 G₁ ha1 r w = @restorationFun V hf2 hd2 G₂ ha2 r w := by
  subst h
  have h1 : hf1 = hf2 := Subsingleton.elim _ _
  have h2 : hd1 = hd2 := Subsingleton.elim _ _
  have h3 : ha1 = ha2 := funext fun _ ↦ funext fun _ ↦ Subsingleton.elim _ _
  subst h1 h2 h3; rfl

private lemma treePeriod_eq_of_eq {V : Type*} {G₁ G₂ : SimpleGraph V} (h : G₁ = G₂)
    (hf1 hf2 : Fintype V) (hd1 hd2 : DecidableEq V)
    (ha1 : DecidableRel G₁.Adj) (ha2 : DecidableRel G₂.Adj) (r : V) :
    @treePeriod V hf1 hd1 G₁ ha1 r = @treePeriod V hf2 hd2 G₂ ha2 r := by
  subst h
  have h1 : hf1 = hf2 := Subsingleton.elim _ _
  have h2 : hd1 = hd2 := Subsingleton.elim _ _
  have h3 : ha1 = ha2 := funext fun _ ↦ funext fun _ ↦ Subsingleton.elim _ _
  subst h1 h2 h3; rfl

private lemma adj_and_mem_sector_iff_isChild {V : Type*} {G : SimpleGraph V} (hG : G.IsTree)
    (r k u : V) : u ∈ hG.sector r k ∧ G.Adj k u ↔ hG.IsChild r k u := by
  constructor
  · rintro ⟨hu, hadj⟩
    rcases (hG.adj_iff_isChild_or_isChild (o := r)).mp hadj with hc | hp
    · exact hc
    · exact absurd hu (hG.notMem_sector_of_isChild hp)
  · intro hc
    exact ⟨hc.isAncestor, hc.adj⟩

private lemma sector_induce_uniquePath_support {V : Type*} {G : SimpleGraph V} (hG : G.IsTree)
    (r k x : V) (hx : x ∈ hG.sector r k) :
    ∀ w ∈ (hG.uniquePath k x).support, w ∈ hG.sector r k := by
  intro w hw
  have hrx : G.dist r k + G.dist k x = G.dist r x :=
    hG.isAncestor_iff_dist_add_dist_eq.mp hx
  have hkx : G.dist k w + G.dist w x = G.dist k x :=
    hG.dist_add_dist_eq_of_mem_uniquePath_support hw
  have h1 : G.dist r w ≤ G.dist r k + G.dist k w := hG.connected.dist_triangle
  have h2 : G.dist r x ≤ G.dist r w + G.dist w x := hG.connected.dist_triangle
  exact hG.isAncestor_iff_dist_add_dist_eq.mpr (by omega)

private lemma mem_support_tail_of_ne {V : Type*} {G : SimpleGraph V} {a b c : V}
    (q : G.Walk a b) (hc : c ≠ a) (hmem : c ∈ q.support) : c ∈ q.support.tail := by
  cases q with
  | nil => simp only [Walk.support_nil, List.mem_singleton] at hmem; exact absurd hmem hc
  | cons _ p =>
    simp only [Walk.support_cons, List.tail_cons, List.mem_cons] at hmem ⊢
    exact hmem.elim (fun h ↦ absurd h hc) id

private lemma treeRestorationDirect_toOrderedTree_self {n : ℕ} (T : Fin n → ℕ) (k : Fin n) :
    treeRestorationDirect (toOrderedTree T k) k = treeRootRestDirect (toOrderedTree T k) := by
  simpa only [toOrderedTree_label] using treeRestorationDirect_self (toOrderedTree T k)

private lemma mem_sector_induce_iff {V : Type*} {G : SimpleGraph V} (hG : G.IsTree)
    (r k : V) (hGk : (G.induce (hG.sector r k)).IsTree)
    (c : V) (hc : hG.IsChild r k c) (x : hG.sector r k) :
    x ∈ hGk.sector ⟨k, hG.self_mem_sector r k⟩ ⟨c, hc.isAncestor⟩ ↔ x.1 ∈ hG.sector r c := by
  let rk : hG.sector r k := ⟨k, hG.self_mem_sector r k⟩
  let hsupp := sector_induce_uniquePath_support hG r k x.1 x.2
  let p : (G.induce (hG.sector r k)).Walk rk x :=
    (hG.uniquePath k x.1).induce (hG.sector r k) hsupp
  have hp_nd : p.support.Nodup := by
    refine List.Nodup.of_map Subtype.val ?_
    have hmap : p.support.map Subtype.val = (hG.uniquePath k x.1).support := by
      dsimp only [p]
      rw [Walk.support_induce]
      simp
    rw [hmap]
    exact (hG.uniquePath_isPath k x.1).support_nodup
  have hp_path : p.IsPath := (Walk.isPath_def p).mpr hp_nd
  have hu : hGk.uniquePath rk x = p := (hGk.uniquePath_eq_of_isPath hp_path).symm
  have hmem_ind : (⟨c, hc.isAncestor⟩ : hG.sector r k) ∈ (hGk.uniquePath rk x).support ↔
      c ∈ (hG.uniquePath k x.1).support := by
    rw [hu]
    dsimp only [p]
    rw [Walk.support_induce, List.mem_attachWith]
  have hmem_orig : c ∈ (hG.uniquePath k x.1).support ↔ c ∈ (hG.uniquePath r x.1).support := by
    have happ := hG.uniquePath_append_of_mem_support ((hG.mem_sector_iff).mp x.2)
    have hnot : c ∉ (hG.uniquePath r k).support := fun hmem ↦
      hG.notMem_sector_of_isChild hc ((hG.mem_sector_iff).mpr ((hG.isAncestor_def r c k).mpr hmem))
    have hsupp_app : (hG.uniquePath r x.1).support =
        (hG.uniquePath r k).support ++ (hG.uniquePath k x.1).support.tail := by
      rw [← happ, Walk.support_append]
    have hck_ne : c ≠ k := hc.ne.symm
    constructor
    · intro hck
      rw [hsupp_app, List.mem_append]
      exact Or.inr (mem_support_tail_of_ne (hG.uniquePath k x.1) hck_ne hck)
    · intro hcr
      rw [hsupp_app, List.mem_append] at hcr
      rcases hcr with h1 | h2
      · exact absurd h1 hnot
      · exact List.mem_of_mem_tail h2
  rw [hGk.mem_sector_iff, hGk.isAncestor_def, hmem_ind, hmem_orig, ← hG.isAncestor_def,
    ← hG.mem_sector_iff]

private def sectorSubtreeIso {V : Type*} {G : SimpleGraph V} (hG : G.IsTree) (r k : V)
    (hGk : (G.induce (hG.sector r k)).IsTree) (c : V) (hc : hG.IsChild r k c) :
    ((G.induce (hG.sector r k)).induce
        (hGk.sector ⟨k, hG.self_mem_sector r k⟩ ⟨c, hc.isAncestor⟩)) ≃g
      G.induce (hG.sector r c) where
  toFun u := ⟨u.1.1, (mem_sector_induce_iff hG r k hGk c hc u.1).mp u.2⟩
  invFun v := ⟨⟨v.1, hG.isAncestor_trans hc.isAncestor v.2⟩,
    (mem_sector_induce_iff hG r k hGk c hc ⟨v.1, hG.isAncestor_trans hc.isAncestor v.2⟩).mpr v.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

private lemma foldr_lcm_eq_finset_lcm {α : Type*} [DecidableEq α] (xs : List α) (f : α → ℕ) :
    xs.foldr (fun x acc ↦ Nat.lcm (f x) acc) 1 = xs.toFinset.lcm f := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldr_cons, List.toFinset_cons, Finset.lcm_insert, ih]
    rfl

private def sectorRootIso {V : Type*} {G : SimpleGraph V} (hG : G.IsTree) (r : V) :
    G.induce (hG.sector r r) ≃g G where
  toFun u := u.1
  invFun v := ⟨v, hG.sector_root r ▸ Set.mem_univ v⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

private lemma direct_induction_aux {n : ℕ} {T : Fin n → ℕ} {r : Fin n}
    (hT : IsValidParentArray T r) (k : Fin n)
    [Fintype (hT.isTree_graphOfParentMap.sector r k)]
    [DecidableEq (hT.isTree_graphOfParentMap.sector r k)]
    [DecidableRel ((SimpleGraph.graphOfParentMap (toParentMap T r)).induce
      (hT.isTree_graphOfParentMap.sector r k)).Adj] :
    let G := SimpleGraph.graphOfParentMap (toParentMap T r)
    let hG := hT.isTree_graphOfParentMap
    let Gk := G.induce (hG.sector r k)
    let rk : hG.sector r k := ⟨k, hG.self_mem_sector r k⟩
    treeRootRestDirect (toOrderedTree T k) = restorationNumber Gk rk ∧
      treePeriodDirect (toOrderedTree T k) = treePeriod Gk rk ∧
      ∀ (w : Fin n) (hw : w ∈ hG.sector r k),
        treeRestorationDirect (toOrderedTree T k) w = restorationFun Gk rk ⟨w, hw⟩ := by
  classical
  refine validArrayRec hT (P := fun k ↦
    ∀ [Fintype (hT.isTree_graphOfParentMap.sector r k)]
      [DecidableEq (hT.isTree_graphOfParentMap.sector r k)]
      [DecidableRel ((SimpleGraph.graphOfParentMap (toParentMap T r)).induce
        (hT.isTree_graphOfParentMap.sector r k)).Adj],
      let G := SimpleGraph.graphOfParentMap (toParentMap T r)
      let hG := hT.isTree_graphOfParentMap
      let Gk := G.induce (hG.sector r k)
      let rk : hG.sector r k := ⟨k, hG.self_mem_sector r k⟩
      treeRootRestDirect (toOrderedTree T k) = restorationNumber Gk rk ∧
        treePeriodDirect (toOrderedTree T k) = treePeriod Gk rk ∧
        ∀ (w : Fin n) (hw : w ∈ hG.sector r k),
          treeRestorationDirect (toOrderedTree T k) w = restorationFun Gk rk ⟨w, hw⟩)
    (fun j ih _ _ _ ↦ ?_) k
  dsimp only
  let G := SimpleGraph.graphOfParentMap (toParentMap T r)
  have hG : G.IsTree := hT.isTree_graphOfParentMap
  let cs := arrayChildren T j
  let Gj := G.induce (hG.sector r j)
  let rj : hG.sector r j := ⟨j, hG.self_mem_sector r j⟩
  have hGj : Gj.IsTree := hG.isTree_induce_sector r j
  have hchild_G : ∀ {c : Fin n}, c ∈ cs → hG.IsChild r j c := fun {c} hc ↦
    (mem_arrayChildren_iff_isChild hT j c).mp hc
  have hnb_eq : (Gj.neighborFinset rj).image Subtype.val = cs.toFinset := by
    ext x
    simp only [Finset.mem_image, mem_neighborFinset, Subtype.exists, List.mem_toFinset]
    constructor
    · rintro ⟨w, hw, hadj, rfl⟩
      exact (mem_arrayChildren_iff_isChild hT j w).mpr
        ((adj_and_mem_sector_iff_isChild hG r j w).mp ⟨hw, hadj⟩)
    · intro hx
      have hc := hchild_G hx
      exact ⟨x, hc.isAncestor, hc.adj, rfl⟩
  have hdeg_eq : Gj.degree rj = cs.length := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree,
      ← Finset.card_image_of_injective (Gj.neighborFinset rj) Subtype.coe_injective, hnb_eq,
      List.toFinset_card_of_nodup (nodup_arrayChildren T j)]
  have hsecP : ∀ (c : Fin n) (hc : c ∈ cs),
      sectorTreePeriod Gj hGj rj ⟨c, (hchild_G hc).isAncestor⟩ =
        treePeriodDirect (toOrderedTree T c) := fun c hc ↦ by
    let hcG := hchild_G hc
    let e := sectorSubtreeIso hG r j hGj c hcG
    have hiso := treePeriod_comp_iso e ⟨⟨c, hcG.isAncestor⟩, hGj.self_mem_sector rj _⟩
    have he_eq : e ⟨⟨c, hcG.isAncestor⟩, hGj.self_mem_sector rj ⟨c, hcG.isAncestor⟩⟩ =
        ⟨c, hG.self_mem_sector r c⟩ := rfl
    rw [he_eq] at hiso
    rw [sectorTreePeriod_eq, ← hiso, treePeriod_eq_of_eq rfl _ _ _ _ _ _ _, (ih c hc).2.1]
  have hsecR : ∀ (c : Fin n) (hc : c ∈ cs) (w : Fin n) (hw : w ∈ hG.sector r c),
      sectorRestorationFun Gj hGj rj ⟨c, (hchild_G hc).isAncestor⟩
        ⟨⟨w, hG.isAncestor_trans (hchild_G hc).isAncestor hw⟩,
          (mem_sector_induce_iff hG r j hGj c (hchild_G hc) _).mpr hw⟩ =
        treeRestorationDirect (toOrderedTree T c) w := fun c hc w hw ↦ by
    let hcG := hchild_G hc
    let e := sectorSubtreeIso hG r j hGj c hcG
    have hiso := restorationFun_comp_iso e ⟨⟨c, hcG.isAncestor⟩, hGj.self_mem_sector rj _⟩
      ⟨⟨w, hG.isAncestor_trans hcG.isAncestor hw⟩,
        (mem_sector_induce_iff hG r j hGj c hcG _).mpr hw⟩
    have he_c : e ⟨⟨c, hcG.isAncestor⟩, hGj.self_mem_sector rj ⟨c, hcG.isAncestor⟩⟩ =
        ⟨c, hG.self_mem_sector r c⟩ := rfl
    have he_w : e ⟨⟨w, hG.isAncestor_trans hcG.isAncestor hw⟩,
        (mem_sector_induce_iff hG r j hGj c hcG _).mpr hw⟩ = ⟨w, hw⟩ := rfl
    rw [he_c, he_w] at hiso
    rw [sectorRestorationFun_eq, ← hiso, restorationFun_eq_of_eq rfl _ _ _ _ _ _ _ _,
      (ih c hc).2.2 w hw]
  have hroot : treeRootRestDirect (toOrderedTree T j) = restorationNumber Gj rj := by
    rw [toOrderedTree_eq hT j, treeRootRestDirect_node, theorem_two_tree_root Gj hGj rj]
    have hfold : (cs.map (toOrderedTree T)).foldr (fun c acc ↦ Nat.lcm (treePeriodDirect c) acc) 1 =
        cs.foldr (fun c acc ↦ Nat.lcm (treePeriodDirect (toOrderedTree T c)) acc) 1 := by
      induction cs with
      | nil => rfl
      | cons _ _ ihc => simp [ihc]
    rw [hfold, foldr_lcm_eq_finset_lcm, ← hnb_eq, Finset.lcm_image]
    refine Finset.lcm_congr rfl fun u hu ↦ ?_
    rw [mem_neighborFinset] at hu
    have hu_arr : u.1 ∈ cs := (mem_arrayChildren_iff_isChild hT j u.1).mpr
      ((adj_and_mem_sector_iff_isChild hG r j u.1).mp ⟨u.2, hu⟩)
    exact (hsecP u.1 hu_arr).symm
  have hrest : ∀ (w : Fin n) (hw : w ∈ hG.sector r j),
      treeRestorationDirect (toOrderedTree T j) w = restorationFun Gj rj ⟨w, hw⟩ := by
    intro w hw
    by_cases hwj : w = j
    · subst hwj
      rw [treeRestorationDirect_toOrderedTree_self, hroot, restorationNumber_eq_restorationFun]
    · obtain ⟨c, ⟨hcG, hwc⟩, _⟩ :=
        (hG.mem_sector_ne_iff_existsUnique_child (o := r) (u := j) (v := w)).mp ⟨hw, hwj⟩
      have hc_arr : c ∈ cs := (mem_arrayChildren_iff_isChild hT j c).mpr hcG
      have hc_mem : toOrderedTree T c ∈ cs.map (toOrderedTree T) :=
        List.mem_map.mpr ⟨c, hc_arr, rfl⟩
      have hw_pre : w ∈ (toOrderedTree T c).preOrderLabels :=
        (mem_preOrderLabels_toOrderedTree_iff_mem_sector hT c w).mpr hwc
      have hnd : (OrderedTree.node j (cs.map (toOrderedTree T))).preOrderLabels.Nodup := by
        rw [← toOrderedTree_eq hT j]
        exact preOrderLabels_toOrderedTree_nodup hT j
      have hdir : treeRestorationDirect (toOrderedTree T j) w =
          (treeRootRestDirect (toOrderedTree T j) / treePeriodDirect (toOrderedTree T c)) *
            treeRestorationDirect (toOrderedTree T c) w := by
        conv_lhs => rw [toOrderedTree_eq hT j]
        rw [treeRestorationDirect_child_of_nodup hnd hc_mem hw_pre, ← toOrderedTree_eq hT j]
      have hcGj : hGj.IsChild rj rj ⟨c, hcG.isAncestor⟩ :=
        ⟨hcG.adj, hGj.isAncestor_root rj ⟨c, hcG.isAncestor⟩⟩
      have hwcj : (⟨w, hw⟩ : hG.sector r j) ∈ hGj.sector rj ⟨c, hcG.isAncestor⟩ :=
        (mem_sector_induce_iff hG r j hGj c hcG ⟨w, hw⟩).mpr hwc
      have htree := theorem_two_tree_sector Gj hGj rj ⟨c, hcG.isAncestor⟩ hcGj ⟨w, hw⟩ hwcj
      rw [hdir, htree, hroot, hsecP c hc_arr, ← hsecR c hc_arr w hwc]
  have hper : treePeriodDirect (toOrderedTree T j) = treePeriod Gj rj := by
    rw [toOrderedTree_eq hT j, treePeriodDirect_node, ← toOrderedTree_eq hT j,
      theorem_one_period Gj rj, List.length_map, hdeg_eq, hroot]
    congr 1
    rw [List.map_map]
    have hmap_eq : (cs.map ((fun c ↦
        (restorationNumber Gj rj / treePeriodDirect c) * treeRootRestDirect c) ∘
          toOrderedTree T)) =
        cs.map (fun c ↦ treeRestorationDirect (toOrderedTree T j) c) := by
      refine List.map_congr_left fun c hc ↦ ?_
      dsimp only [Function.comp_def]
      have hc_mem : toOrderedTree T c ∈ cs.map (toOrderedTree T) :=
        List.mem_map.mpr ⟨c, hc, rfl⟩
      have hc_pre : c ∈ (toOrderedTree T c).preOrderLabels := by
        simpa only [toOrderedTree_label] using
          OrderedTree.label_mem_preOrderLabels (toOrderedTree T c)
      have hnd : (OrderedTree.node j (cs.map (toOrderedTree T))).preOrderLabels.Nodup := by
        rw [← toOrderedTree_eq hT j]
        exact preOrderLabels_toOrderedTree_nodup hT j
      have hdir : treeRestorationDirect (toOrderedTree T j) c =
          (treeRootRestDirect (toOrderedTree T j) / treePeriodDirect (toOrderedTree T c)) *
            treeRestorationDirect (toOrderedTree T c) c := by
        conv_lhs => rw [toOrderedTree_eq hT j]
        rw [treeRestorationDirect_child_of_nodup hnd hc_mem hc_pre, ← toOrderedTree_eq hT j]
      have hc_self : treeRestorationDirect (toOrderedTree T c) c =
          treeRootRestDirect (toOrderedTree T c) :=
        treeRestorationDirect_toOrderedTree_self T c
      rw [hdir, hroot, hc_self]
    rw [hmap_eq, ← List.sum_toFinset _ (nodup_arrayChildren T j), ← hnb_eq,
      Finset.sum_image (fun _ _ _ _ h ↦ Subtype.ext h)]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    exact hrest u.1 u.2
  exact ⟨hroot, hper, hrest⟩

/-- For any valid parent array `T` with root `r`, `treeRootRestDirect (toOrderedTree T r)` equals
the exact restoration number of `SimpleGraph.graphOfParentMap (toParentMap T r)` at `r`. -/
theorem treeRootRestDirect_eq_restorationNumber {n : ℕ} {T : Fin n → ℕ} {r : Fin n}
    (hT : IsValidParentArray T r)
    [DecidableRel (SimpleGraph.graphOfParentMap (toParentMap T r)).Adj] :
    treeRootRestDirect (toOrderedTree T r) =
      restorationNumber (SimpleGraph.graphOfParentMap (toParentMap T r)) r := by
  classical
  have h := (direct_induction_aux hT r).1
  let e := sectorRootIso hT.isTree_graphOfParentMap r
  have hiso := restorationNumber_comp_iso e ⟨r, hT.isTree_graphOfParentMap.self_mem_sector r r⟩
  have her : e ⟨r, hT.isTree_graphOfParentMap.self_mem_sector r r⟩ = r := rfl
  rw [her] at hiso
  exact h.trans ((restorationNumber_eq_of_eq rfl _ _ _ _ _ _ _).trans hiso.symm)

/-- For any valid parent array `T` with root `r`, `treePeriodDirect (toOrderedTree T r)` equals
the exact tree period of `SimpleGraph.graphOfParentMap (toParentMap T r)` at `r`. -/
theorem treePeriodDirect_eq_treePeriod {n : ℕ} {T : Fin n → ℕ} {r : Fin n}
    (hT : IsValidParentArray T r)
    [DecidableRel (SimpleGraph.graphOfParentMap (toParentMap T r)).Adj] :
    treePeriodDirect (toOrderedTree T r) =
      treePeriod (SimpleGraph.graphOfParentMap (toParentMap T r)) r := by
  classical
  have h := (direct_induction_aux hT r).2.1
  let e := sectorRootIso hT.isTree_graphOfParentMap r
  have hiso := treePeriod_comp_iso e ⟨r, hT.isTree_graphOfParentMap.self_mem_sector r r⟩
  have her : e ⟨r, hT.isTree_graphOfParentMap.self_mem_sector r r⟩ = r := rfl
  rw [her] at hiso
  exact h.trans ((treePeriod_eq_of_eq rfl _ _ _ _ _ _ _).trans hiso.symm)

/-- For any valid parent array `T` with root `r` and every vertex `w : Fin n`,
`treeRestorationDirect (toOrderedTree T r) w` equals
`restorationFun (SimpleGraph.graphOfParentMap (toParentMap T r)) r w`. -/
theorem treeRestorationDirect_eq_restorationFun {n : ℕ} {T : Fin n → ℕ} {r : Fin n}
    (hT : IsValidParentArray T r)
    [DecidableRel (SimpleGraph.graphOfParentMap (toParentMap T r)).Adj] (w : Fin n) :
    treeRestorationDirect (toOrderedTree T r) w =
      restorationFun (SimpleGraph.graphOfParentMap (toParentMap T r)) r w := by
  classical
  have hw : w ∈ hT.isTree_graphOfParentMap.sector r r := by
    rw [hT.isTree_graphOfParentMap.sector_root r]; trivial
  have h := (direct_induction_aux hT r).2.2 w hw
  let e := sectorRootIso hT.isTree_graphOfParentMap r
  have hiso := restorationFun_comp_iso e ⟨r, hT.isTree_graphOfParentMap.self_mem_sector r r⟩ ⟨w, hw⟩
  have her : e ⟨r, hT.isTree_graphOfParentMap.self_mem_sector r r⟩ = r := rfl
  have hew : e ⟨w, hw⟩ = w := rfl
  rw [her, hew] at hiso
  exact h.trans ((restorationFun_eq_of_eq rfl _ _ _ _ _ _ _ _).trans hiso.symm)

/-- Soundness of `directRestorationList`: whenever `directRestorationList n edges root = some L`,
`simpleGraphOfEdges n edges` is a tree, `L` lists `(k.1 + 1, restorationFun ... r k)` for all
`k : Fin n`, `(L.map Prod.snd).sum` equals `restorationTotal`, and winning probabilities equal
`restorationFun / (L.map Prod.snd).sum`. -/
theorem directRestorationList_sound {n : ℕ} {edges : List (ℕ × ℕ)} {root : ℕ}
    {L : List (ℕ × ℕ)} (h : directRestorationList n edges root = some L) :
    ∃ hroot : 0 < root ∧ root ≤ n,
      let r : Fin n := ⟨root - 1, by omega⟩
      let G := simpleGraphOfEdges n edges
      G.IsTree ∧
        L = ((List.finRange n).map fun k ↦ (k.1 + 1, restorationFun G r k)) ∧
        (L.map Prod.snd).sum = G.restorationTotal r ∧
        ∀ k : Fin n, G.passTheBuckWinProb r k =
          (restorationFun G r k : ℝ) / ((L.map Prod.snd).sum : ℝ) := by
  classical
  rw [directRestorationList_def] at h
  split_ifs at h with hroot
  obtain ⟨T, hT_some, hL⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨hvalid, hgraph, htree⟩ := treeArrayOfEdges_sound hT_some
  let r : Fin n := ⟨root - 1, by omega⟩
  have hmap : L = (List.finRange n).map fun k ↦
      (k.1 + 1, restorationFun (simpleGraphOfEdges n edges) r k) := by
    subst hL
    refine List.map_congr_left fun k _ ↦ congrArg (k.1 + 1, ·) ?_
    exact (treeRestorationDirect_eq_restorationFun hvalid k).trans
      (restorationFun_eq_of_eq hgraph _ _ _ _ _ _ r k)
  have htot : (L.map Prod.snd).sum = (simpleGraphOfEdges n edges).restorationTotal r := by
    rw [hmap, List.map_map]
    simp only [Function.comp_def]
    rw [← Fin.sum_univ_def, sum_restorationFun_eq_restorationTotal]
  refine ⟨hroot, htree, hmap, htot, fun k ↦ ?_⟩
  rw [htot, (simpleGraphOfEdges n edges).passTheBuckWinProb_eq_abacusRestoration,
    restorationFun_apply]

end DirectSoundness

/-! ### 3. Exact Probabilities on Section 1–4 Trees (`test1`, `test2`, `completeBinaryTree3`) -/

section VerifiedExamples

/-- Exact restoration vector, total `212`, and Pass-the-Buck winning probabilities on the `8`-vertex
Section 2/3/4 tree `test1` (`Figure 2` / `Figure 3`, root `7` = vertex `8`). -/
theorem test1_passTheBuck_exact :
    let G := simpleGraphOfEdges 8 test1Edges
    restorationNumber G 7 = 91 ∧
      G.restorationTotal 7 = 212 ∧
      G.passTheBuckWinProb 7 7 = 91 / 212 ∧
      (∀ k : Fin 8,
        restorationFun G 7 k = (![13, 13, 13, 26, 7, 14, 35, 91] : Fin 8 → ℕ) k ∧
        G.passTheBuckWinProb 7 k =
          ((![13, 13, 13, 26, 7, 14, 35, 91] : Fin 8 → ℕ) k : ℝ) / 212) := by
  obtain ⟨_, _, hL, htot, hprob⟩ := directRestorationList_sound directRestorationList_test1
  have hr : (⟨8 - 1, by omega⟩ : Fin 8) = 7 := rfl
  rw [hr] at hL htot hprob
  have hval : ∀ k : Fin 8,
      restorationFun (simpleGraphOfEdges 8 test1Edges) 7 k =
        (![13, 13, 13, 26, 7, 14, 35, 91] : Fin 8 → ℕ) k := fun k ↦ by
    have hL' : [(1, 13), (2, 13), (3, 13), (4, 26), (5, 7), (6, 14), (7, 35), (8, 91)] =
        (List.finRange 8).map fun j ↦
          (j.1 + 1, restorationFun (simpleGraphOfEdges 8 test1Edges) 7 j) := hL
    have hmem : (k.1 + 1, restorationFun (simpleGraphOfEdges 8 test1Edges) 7 k) ∈
        [(1, 13), (2, 13), (3, 13), (4, 26), (5, 7), (6, 14), (7, 35), (8, 91)] := by
      rw [hL']; exact List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩
    fin_cases k <;> simp at hmem ⊢ <;> omega
  have htot' : (simpleGraphOfEdges 8 test1Edges).restorationTotal 7 = 212 := by
    rw [← htot, totalChips_test1]
  refine ⟨?_, htot', ?_, fun k ↦ ⟨hval k, ?_⟩⟩
  · rw [restorationNumber_eq_restorationFun, hval 7]; rfl
  · have hp := hprob 7
    rw [hval 7, totalChips_test1] at hp
    exact hp
  · have hp := hprob k
    rw [hval k, totalChips_test1] at hp
    exact hp

/-- Exact root restoration number (`27,783,522`), total chips deposited (`64,663,283 > 64,000,000`),
and root winning probability on the `26`-vertex Section 2/4 tree `test2` (`Figure 4`, root `0` =
vertex `1`). -/
theorem test2_passTheBuck_exact :
    let G := simpleGraphOfEdges 26 test2Edges
    restorationNumber G 0 = 27783522 ∧
      G.restorationTotal 0 = 64663283 ∧
      64000000 < G.restorationTotal 0 ∧
      G.passTheBuckWinProb 0 0 = 27783522 / 64663283 ∧
      ∀ k : Fin 26, (k.1 + 1, restorationFun G 0 k) ∈ test2RestorationExpected := by
  obtain ⟨_, _, hL, htot, hprob⟩ := directRestorationList_sound directRestorationList_test2
  have hr : (⟨1 - 1, by omega⟩ : Fin 26) = 0 := rfl
  rw [hr] at hL htot hprob
  have hmem : ∀ k : Fin 26,
      (k.1 + 1, restorationFun (simpleGraphOfEdges 26 test2Edges) 0 k) ∈
        test2RestorationExpected := fun k ↦ by
    rw [hL]
    exact List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩
  have hroot : restorationFun (simpleGraphOfEdges 26 test2Edges) 0 0 = 27783522 := by
    have hhd : test2RestorationExpected.head? = some (1, 27783522) := rfl
    have hcon := hhd.symm.trans (congrArg List.head? hL)
    have hhead : (List.map (fun k : Fin 26 ↦
        (k.1 + 1, restorationFun (simpleGraphOfEdges 26 test2Edges) 0 k))
        (List.finRange 26)).head? =
        some (1, restorationFun (simpleGraphOfEdges 26 test2Edges) 0 0) := rfl
    rw [hhead] at hcon
    have hp := Option.some.inj hcon
    exact (Prod.mk.inj hp).2.symm
  have htot' : (simpleGraphOfEdges 26 test2Edges).restorationTotal 0 = 64663283 := by
    rw [← htot]
    exact totalChips_test2.1
  have hp0 := hprob 0
  rw [hroot, totalChips_test2.1] at hp0
  refine ⟨?_, htot', by rw [htot']; norm_num, hp0, hmem⟩
  rw [restorationNumber_eq_restorationFun, hroot]

/-- Edge list for the level-`3` complete binary tree (`15` vertices, Figure 1). -/
@[expose] def completeBinaryTree3Edges : List (ℕ × ℕ) :=
  [(1, 2), (1, 3), (2, 4), (2, 5), (3, 6), (3, 7),
   (4, 8), (4, 9), (5, 10), (5, 11), (6, 12), (6, 13), (7, 14), (7, 15)]

/-- Expected restoration values `[(1, 20), (2, 6), ..., (15, 1)]` for Figure 1. -/
@[expose] def completeBinaryTree3Expected : List (ℕ × ℕ) :=
  [(1, 20), (2, 6), (3, 6), (4, 2), (5, 2), (6, 2), (7, 2),
   (8, 1), (9, 1), (10, 1), (11, 1), (12, 1), (13, 1), (14, 1), (15, 1)]

/-- Direct restoration calculation on `completeBinaryTree3Edges` yields
`completeBinaryTree3Expected`. -/
theorem directRestorationList_completeBinaryTree3 :
    directRestorationList 15 completeBinaryTree3Edges 1 = some completeBinaryTree3Expected := rfl

/-- Exact Pass-the-Buck values for the level-`3` complete binary tree (Figure 1, `15` vertices):
`simpleGraphOfEdges 15 completeBinaryTree3Edges` is a tree with `R = 20`, total `48`, and root
win probability `20 / 48 = 5 / 12`. -/
theorem completeBinaryTree3_passTheBuck_exact :
    let G := simpleGraphOfEdges 15 completeBinaryTree3Edges
    G.IsTree ∧
      restorationNumber G 0 = 20 ∧
      G.restorationTotal 0 = 48 ∧
      G.passTheBuckWinProb 0 0 = 5 / 12 := by
  obtain ⟨_, htree, hL, htot, hprob⟩ :=
    directRestorationList_sound directRestorationList_completeBinaryTree3
  have hr : (⟨1 - 1, by omega⟩ : Fin 15) = 0 := rfl
  rw [hr] at hL htot hprob
  have hroot : restorationFun (simpleGraphOfEdges 15 completeBinaryTree3Edges) 0 0 = 20 := by
    have hcon := congrArg List.head? hL
    have hhead : (List.map (fun k : Fin 15 ↦
        (k.1 + 1, restorationFun (simpleGraphOfEdges 15 completeBinaryTree3Edges) 0 k))
        (List.finRange 15)).head? =
        some (1, restorationFun (simpleGraphOfEdges 15 completeBinaryTree3Edges) 0 0) := by rfl
    rw [hhead, completeBinaryTree3Expected] at hcon
    have hp := Option.some.inj hcon
    exact (Prod.mk.inj hp).2.symm
  have hsum : (completeBinaryTree3Expected.map Prod.snd).sum = 48 := by decide
  have htot' : (simpleGraphOfEdges 15 completeBinaryTree3Edges).restorationTotal 0 = 48 := by
    rw [← htot, hsum]
  have hp := hprob 0
  rw [hroot, hsum, show ((20 : ℕ) : ℝ) / ((48 : ℕ) : ℝ) = 5 / 12 by norm_num] at hp
  refine ⟨htree, ?_, htot', hp⟩
  rw [restorationNumber_eq_restorationFun, hroot]

end VerifiedExamples

end Papers.arxiv_2101_02572
