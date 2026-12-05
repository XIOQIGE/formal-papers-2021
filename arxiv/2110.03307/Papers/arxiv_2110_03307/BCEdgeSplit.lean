module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu Yang, Xiao-xiao Li, Meng-yuan Jin, Long
   Li, Hua Wang, Xiao-Dong Zhang, "Subtrees and BC-subtrees of maximum degree no more than k in
   trees", arXiv:2110.03307 (v1), https://arxiv.org/abs/2110.03307. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2110_03307.Defs
public import Papers.arxiv_2110_03307.EdgeSplit

import Mathlib.Data.Finset.Card


/-!
# Edge-Splitting Formulas for BC-Subtrees

Edge-splitting recurrences for BC-subtree generating functions of trees with maximum degree at most
`k` (Theorems 5.3 and 5.4 of `ESandBCsdegk.tex`,
`arXiv:2110.03307v1`).

## Main declarations

- `bcGenFun_edge_split`, `bcGenFunLit_edge_split_init` (Theorem 5.3,
  `theorem:bcnumcomputingtheor`, L839–846).
- `bcGenFunVert_edge_split`, `bcGenFunLitVert_edge_split_init` (Theorem 5.4,
  `theorem:bcnumcontainvertextheor`, L848–854).
-/

public section

namespace Papers.arxiv_2110_03307

open SimpleGraph

/-! ### 2. Edge-Splitting Formulas (Theorems 5.3 and 5.4) -/

section EdgeSplitTheorems

variable {V : Type*} {T : SimpleGraph V} {R : Type*} [CommSemiring R]

private noncomputable def bcHalfTerm [Finite V] {T : SimpleGraph V} (k : ℕ)
    (fo fe : V → Fin (k + 1) → R) (g : Sym2 V → R) (H : T.Subgraph) (isEven : V → Prop) : R :=
  bcHalfWeight k fo fe H isEven * ∏ e ∈ edgeFinset H, g e

private lemma bcWeight_eq_add_bcHalfTerm [Finite V] (hT : T.IsTree) (k : ℕ)
    (fo fe : V → Fin (k + 1) → R) (g : Sym2 V → R) {H : T.Subgraph} (hH : H.verts.Nonempty)
    (r : V) :
    bcWeight k fo fe g H =
      bcHalfTerm k fo fe g H (fun w ↦ Even (T.dist r w)) +
        bcHalfTerm k fo fe g H (fun w ↦ ¬ Even (T.dist r w)) := by
  rw [bcWeight_eq_of_base hT k fo fe g hH r, add_mul]
  rfl


private lemma two_le_ncard_of_subset [Finite V] {s t : Set V} (hs : s.Nontrivial) (hst : s ⊆ t) :
    2 ≤ t.ncard := by
  have h1 : 1 < s.ncard := Set.one_lt_ncard_iff_nontrivial.mpr hs
  have h2 : s.ncard ≤ t.ncard := Set.ncard_le_ncard hst (Set.toFinite t)
  omega

private lemma card_vertFinset_eq_ncard [Finite V] (H : T.Subgraph) :
    (vertFinset H).card = H.verts.ncard := by
  classical
  have _ : Fintype H.verts := Fintype.ofFinite H.verts
  rw [Set.ncard_eq_toFinset_card' H.verts]
  congr 1
  ext x
  simp [mem_vertFinset]



private lemma subtree_sector_trichotomy (hT : T.IsTree) {u v : V} (huv : T.Adj u v)
    {H : T.Subgraph} (hH : H.IsSubtree) :
    (u ∈ H.verts ∧ v ∈ H.verts) ∨ H.verts ⊆ hT.sector u v ∨ H.verts ⊆ hT.sector v u := by
  by_cases hv : v ∈ H.verts
  · by_cases hu : u ∈ H.verts
    · exact Or.inl ⟨hu, hv⟩
    · right; left
      intro w hw
      by_contra hw_not
      have hw_vu : w ∈ hT.sector v u := by
        rw [← compl_sector_eq_sector hT huv.symm]
        exact hw_not
      have hu_sup : u ∈ (hT.uniquePath v w).support :=
        (hT.isAncestor_def v u w).mp (hT.mem_sector_iff.mp hw_vu)
      exact hu ((hT.pathSubgraph_le_of_isSubtree hH hv hw).1
        ((hT.mem_verts_pathSubgraph_iff).mpr hu_sup))
  · by_cases hu : u ∈ H.verts
    · right; right
      intro w hw
      by_contra hw_not
      have hw_uv : w ∈ hT.sector u v := by
        rw [← compl_sector_eq_sector hT huv]
        exact hw_not
      have hv_sup : v ∈ (hT.uniquePath u w).support :=
        (hT.isAncestor_def u v w).mp (hT.mem_sector_iff.mp hw_uv)
      exact hv ((hT.pathSubgraph_le_of_isSubtree hH hu hw).1
        ((hT.mem_verts_pathSubgraph_iff).mpr hv_sup))
    · obtain ⟨x, hx⟩ := hH.nonempty_verts
      have hx_or : x ∈ hT.sector v u ∨ x ∈ hT.sector u v := by
        have := Set.ext_iff.mp (sector_union_sector_eq_univ hT huv) x
        simpa using this
      rcases hx_or with hx_vu | hx_uv
      · right; right
        intro w hw
        obtain ⟨p, _⟩ := hH.isTree.connected.exists_isPath ⟨x, hx⟩ ⟨w, hw⟩
        have hwalk : ∀ {a b : H.verts} (q : H.coe.Walk a b),
            a.1 ∈ hT.sector v u → b.1 ∈ hT.sector v u := by
          intro a b q
          induction q with
          | nil => exact id
          | @cons a c b hac q ih =>
            intro ha
            have hc : c.1 ∈ hT.sector v u := by
              by_contra hc_not
              have hc_uv : c.1 ∈ hT.sector u v := by
                rw [← compl_sector_eq_sector hT huv]
                exact hc_not
              have heq := eq_edge_of_adj_sector_sector hT huv ha hc_uv (H.adj_sub hac)
              exact hu (heq.1 ▸ a.2)
            exact ih hc
        exact hwalk p hx_vu
      · right; left
        intro w hw
        obtain ⟨p, _⟩ := hH.isTree.connected.exists_isPath ⟨x, hx⟩ ⟨w, hw⟩
        have hwalk : ∀ {a b : H.verts} (q : H.coe.Walk a b),
            a.1 ∈ hT.sector u v → b.1 ∈ hT.sector u v := by
          intro a b q
          induction q with
          | nil => exact id
          | @cons a c b hac q ih =>
            intro ha
            have hc : c.1 ∈ hT.sector u v := by
              by_contra hc_not
              have hc_vu : c.1 ∈ hT.sector v u := by
                rw [← compl_sector_eq_sector hT huv.symm]
                exact hc_not
              have heq := eq_edge_of_adj_sector_sector hT huv hc_vu ha (H.adj_sub hac).symm
              exact hu (heq.1 ▸ c.2)
            exact ih hc
        exact hwalk p hx_uv

private lemma bcVertFactor_comp {W : Type*} {k : ℕ} (fo fe : V → Fin (k + 1) → R)
    (ι : W → V) (w : W) (d : ℕ) (p : Prop) :
    bcVertFactor fo fe (ι w) d p =
      bcVertFactor (fun x ↦ fo (ι x)) (fun x ↦ fe (ι x)) w d p := by
  by_cases hp : p
  · rw [bcVertFactor_pos _ _ _ _ hp, bcVertFactor_pos _ _ _ _ hp]
  · by_cases hd : d = 1
    · subst hd
      rw [bcVertFactor_neg_leaf _ _ _ hp, bcVertFactor_neg_leaf _ _ _ hp]
    · rw [bcVertFactor_neg_nonleaf _ _ _ hp hd, bcVertFactor_neg_nonleaf _ _ _ hp hd]

private lemma bcWeight_glueAcrossEdge [Finite V] (hT : T.IsTree) {u v : V} (huv : T.Adj u v)
    (k : ℕ) (fo fe : V → Fin (k + 1) → R) (g : Sym2 V → R)
    (Hv : (T.induce (hT.sector u v)).Subgraph)
    (Hu : (T.induce (hT.sector v u)).Subgraph)
    (hv : ⟨v, hT.self_mem_sector u v⟩ ∈ Hv.verts)
    (hu : ⟨u, hT.self_mem_sector v u⟩ ∈ Hu.verts) :
    let u' : hT.sector v u := ⟨u, hT.self_mem_sector v u⟩
    let v' : hT.sector u v := ⟨v, hT.self_mem_sector u v⟩
    let fou : hT.sector v u → Fin (k + 1) → R := fun x ↦ fo x.1
    let feu : hT.sector v u → Fin (k + 1) → R := fun x ↦ fe x.1
    let gu : Sym2 (hT.sector v u) → R := fun e ↦ g (e.map Subtype.val)
    let fov : hT.sector u v → Fin (k + 1) → R := fun x ↦ fo x.1
    let fev : hT.sector u v → Fin (k + 1) → R := fun x ↦ fe x.1
    let gv : Sym2 (hT.sector u v) → R := fun e ↦ g (e.map Subtype.val)
    bcWeight k fo fe g (glueAcrossEdge T hT huv Hv Hu) =
      ((∑ i : Fin (k + 1), if 1 ≤ i.1 ∧ i.1 + 1 ≤ k then
          oddRootWeight k fov fev gv v' i Hv else 0) *
        (∑ i : Fin (k + 1), if i.1 + 1 ≤ k then
          evenRootWeight k fou feu gu u' i Hu else 0) +
       (∑ i : Fin (k + 1), if i.1 + 1 ≤ k then
          evenRootWeight k fov fev gv v' i Hv else 0) *
        (∑ i : Fin (k + 1), if 1 ≤ i.1 ∧ i.1 + 1 ≤ k then
          oddRootWeight k fou feu gu u' i Hu else 0)) * g s(u, v) := by
  classical
  dsimp only
  let Tu := T.induce (hT.sector v u)
  let Tv := T.induce (hT.sector u v)
  let u' : hT.sector v u := ⟨u, hT.self_mem_sector v u⟩
  let v' : hT.sector u v := ⟨v, hT.self_mem_sector u v⟩
  let fou : hT.sector v u → Fin (k + 1) → R := fun x ↦ fo x.1
  let feu : hT.sector v u → Fin (k + 1) → R := fun x ↦ fe x.1
  let gu : Sym2 (hT.sector v u) → R := fun e ↦ g (e.map Subtype.val)
  let fov : hT.sector u v → Fin (k + 1) → R := fun x ↦ fo x.1
  let fev : hT.sector u v → Fin (k + 1) → R := fun x ↦ fe x.1
  let gv : Sym2 (hT.sector u v) → R := fun e ↦ g (e.map Subtype.val)
  let H := glueAcrossEdge T hT huv Hv Hu
  have hTu : Tu.IsTree := isTree_induce_sector hT u v
  have hTv : Tv.IsTree := isTree_induce_sector hT v u
  have hdisj : Disjoint (hT.sector v u) (hT.sector u v) := disjoint_sector_sector hT huv
  have hverts_union : vertFinset H =
      (vertFinset Hv).map ⟨Subtype.val, Subtype.val_injective⟩ ∪
        (vertFinset Hu).map ⟨Subtype.val, Subtype.val_injective⟩ := by
    ext x
    simp only [H, mem_vertFinset, glueAcrossEdge_verts hT huv hv hu, Set.mem_union,
      mem_verts_liftInduceSubgraph, Finset.mem_union, Finset.mem_map,
      Function.Embedding.coeFn_mk]
    constructor
    · rintro (⟨hx, hxH⟩ | ⟨hx, hxH⟩)
      · exact Or.inl ⟨⟨x, hx⟩, hxH, rfl⟩
      · exact Or.inr ⟨⟨x, hx⟩, hxH, rfl⟩
    · rintro (⟨⟨y, hy⟩, hyH, rfl⟩ | ⟨⟨y, hy⟩, hyH, rfl⟩)
      · exact Or.inl ⟨hy, hyH⟩
      · exact Or.inr ⟨hy, hyH⟩
  have hverts_disj : Disjoint
      ((vertFinset Hv).map ⟨Subtype.val, Subtype.val_injective⟩)
      ((vertFinset Hu).map ⟨Subtype.val, Subtype.val_injective⟩) := by
    rw [Finset.disjoint_left]
    rintro _ h1 h2
    obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp h1
    obtain ⟨y, _, hyx⟩ := Finset.mem_map.mp h2
    have hmem : x.1 ∈ hT.sector v u := by
      have : y.1 = x.1 := hyx
      rw [← this]
      exact y.2
    exact Set.disjoint_left.mp hdisj hmem x.2
  have hedges_eq : edgeFinset H = insert s(u, v)
      ((edgeFinset Hv).map ⟨Sym2.map Subtype.val, Sym2.map.injective Subtype.val_injective⟩ ∪
        (edgeFinset Hu).map ⟨Sym2.map Subtype.val, Sym2.map.injective Subtype.val_injective⟩) := by
    ext e
    induction e using Sym2.ind with | _ a b =>
      simp only [H, mem_edgeFinset, glueAcrossEdge_edgeSet hT huv Hv Hu, Set.mem_insert_iff,
        Set.mem_union, Subgraph.mem_edgeSet, liftInduceSubgraph_def, Subgraph.map_adj,
        Finset.mem_insert, Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk]
      constructor
      · rintro (h | ⟨x, y, hxy, rfl, rfl⟩ | ⟨x, y, hxy, rfl, rfl⟩)
        · exact Or.inl h
        · exact Or.inr (Or.inl ⟨s(x, y), hxy, rfl⟩)
        · exact Or.inr (Or.inr ⟨s(x, y), hxy, rfl⟩)
      · rintro (h | ⟨e', he', hmap⟩ | ⟨e', he', hmap⟩)
        · exact Or.inl h
        · induction e' using Sym2.ind with | _ x y =>
            change s(x.1, y.1) = s(a, b) at hmap
            rw [Sym2.eq_iff] at hmap
            rcases hmap with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact Or.inr (Or.inl ⟨x, y, he', rfl, rfl⟩)
            · exact Or.inr (Or.inl ⟨y, x, he'.symm, rfl, rfl⟩)
        · induction e' using Sym2.ind with | _ x y =>
            change s(x.1, y.1) = s(a, b) at hmap
            rw [Sym2.eq_iff] at hmap
            rcases hmap with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact Or.inr (Or.inr ⟨x, y, he', rfl, rfl⟩)
            · exact Or.inr (Or.inr ⟨y, x, he'.symm, rfl, rfl⟩)
  have hedge_not_v : s(u, v) ∉
      (edgeFinset Hv).map ⟨Sym2.map Subtype.val, Sym2.map.injective Subtype.val_injective⟩ := by
    rw [Finset.mem_map]
    rintro ⟨e', _, hmap⟩
    induction e' using Sym2.ind with | _ x y =>
      change s(x.1, y.1) = s(u, v) at hmap
      rw [Sym2.eq_iff] at hmap
      rcases hmap with ⟨hx, _⟩ | ⟨_, hy⟩
      · exact Set.disjoint_left.mp hdisj (by rw [hx]; exact hT.self_mem_sector v u) x.2
      · exact Set.disjoint_left.mp hdisj (by rw [hy]; exact hT.self_mem_sector v u) y.2
  have hedge_not_u : s(u, v) ∉
      (edgeFinset Hu).map ⟨Sym2.map Subtype.val, Sym2.map.injective Subtype.val_injective⟩ := by
    rw [Finset.mem_map]
    rintro ⟨e', _, hmap⟩
    induction e' using Sym2.ind with | _ x y =>
      change s(x.1, y.1) = s(u, v) at hmap
      rw [Sym2.eq_iff] at hmap
      rcases hmap with ⟨_, hy⟩ | ⟨hx, _⟩
      · exact Set.disjoint_left.mp hdisj y.2 (by rw [hy]; exact hT.self_mem_sector u v)
      · exact Set.disjoint_left.mp hdisj x.2 (by rw [hx]; exact hT.self_mem_sector u v)
  have hedges_disj : Disjoint
      ((edgeFinset Hv).map ⟨Sym2.map Subtype.val, Sym2.map.injective Subtype.val_injective⟩)
      ((edgeFinset Hu).map ⟨Sym2.map Subtype.val, Sym2.map.injective Subtype.val_injective⟩) := by
    rw [Finset.disjoint_left]
    rintro _ h1 h2
    obtain ⟨e₁, _, rfl⟩ := Finset.mem_map.mp h1
    obtain ⟨e₂, _, heq⟩ := Finset.mem_map.mp h2
    induction e₁ using Sym2.ind with | _ x₁ y₁ =>
      induction e₂ using Sym2.ind with | _ x₂ y₂ =>
        change s(x₂.1, y₂.1) = s(x₁.1, y₁.1) at heq
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨hx, _⟩ | ⟨hx, _⟩
        · exact Set.disjoint_left.mp hdisj x₂.2 (hx ▸ x₁.2)
        · exact Set.disjoint_left.mp hdisj x₂.2 (hx ▸ y₁.2)
  have hedge_prod : (∏ e ∈ edgeFinset H, g e) =
      g s(u, v) * (∏ e ∈ edgeFinset Hv, gv e) * (∏ e ∈ edgeFinset Hu, gu e) := by
    rw [hedges_eq, Finset.prod_insert (by simp [hedge_not_v, hedge_not_u]),
      Finset.prod_union hedges_disj, Finset.prod_map, Finset.prod_map, mul_assoc]
    rfl
  have hv'_mem : v' ∈ vertFinset Hv := mem_vertFinset.mpr hv
  have hu'_mem : u' ∈ vertFinset Hu := mem_vertFinset.mpr hu
  have hdist_u : ¬ Even (T.dist v u) := by
    rw [dist_eq_one_iff_adj.mpr huv.symm]
    simp
  have hdist_hu : ∀ w : hT.sector v u, Even (T.dist v w.1) ↔ ¬ Even (Tu.dist u' w) := by
    intro w
    have hanc : hT.IsAncestor v u w.1 := hT.mem_sector_iff.mp w.2
    have hsum : T.dist v u + T.dist u w.1 = T.dist v w.1 :=
      (hT.isAncestor_iff_dist_add_dist_eq).mp hanc
    have hd_u : T.dist u w.1 = Tu.dist u' w :=
      (dist_induce_eq_of_isTree hT hTu u' w).symm
    rw [dist_eq_one_iff_adj.mpr huv.symm, hd_u] at hsum
    rw [← hsum, add_comm, Nat.even_add_one]
  have hdist_hv : ∀ w : hT.sector u v, Even (T.dist v w.1) ↔ Even (Tv.dist v' w) := by
    intro w
    have hd_v : T.dist v w.1 = Tv.dist v' w :=
      (dist_induce_eq_of_isTree hT hTv v' w).symm
    rw [hd_v]
  have hsum_even_v :
      bcVertFactor fo fe v (subgraphDegree H v) (Even (T.dist v v)) =
        ∑ i : Fin (k + 1), if i.1 + 1 ≤ k then
          evalShift (fev v') i (subgraphDegree Hv v') else 0 := by
    have hev : Even (T.dist v v) := by simp
    rw [bcVertFactor_pos _ _ _ _ hev, glueAcrossEdge_subgraphDegree_v hT huv Hv Hu,
      sum_evalShift_eq_sumLe]
  have hsum_odd_v :
      bcVertFactor fo fe v (subgraphDegree H v) (¬ Even (T.dist v v)) =
        ∑ i : Fin (k + 1), if 1 ≤ i.1 ∧ i.1 + 1 ≤ k then
          evalShift (fov v') i (subgraphDegree Hv v') else 0 := by
    have hnev : ¬ (¬ Even (T.dist v v)) := by simp
    rw [glueAcrossEdge_subgraphDegree_v hT huv Hv Hu]
    by_cases hdv : subgraphDegree Hv v' = 0
    · change bcVertFactor fo fe v (subgraphDegree Hv v' + 1) (¬ Even (T.dist v v)) = _
      rw [hdv, zero_add, bcVertFactor_neg_leaf _ _ _ hnev, sum_pos_evalShift_zero]
    · have hne1 : subgraphDegree Hv v' + 1 ≠ 1 := by omega
      change bcVertFactor fo fe v (subgraphDegree Hv v' + 1) (¬ Even (T.dist v v)) = _
      rw [bcVertFactor_neg_nonleaf _ _ _ hnev hne1,
        sum_pos_evalShift_eq_sumLe_of_pos _ (by omega)]
  have hsum_odd_u :
      bcVertFactor fo fe u (subgraphDegree H u) (Even (T.dist v u)) =
        ∑ i : Fin (k + 1), if 1 ≤ i.1 ∧ i.1 + 1 ≤ k then
          evalShift (fou u') i (subgraphDegree Hu u') else 0 := by
    rw [glueAcrossEdge_subgraphDegree_u hT huv Hv Hu]
    by_cases hdu : subgraphDegree Hu u' = 0
    · change bcVertFactor fo fe u (subgraphDegree Hu u' + 1) (Even (T.dist v u)) = _
      rw [hdu, zero_add, bcVertFactor_neg_leaf _ _ _ hdist_u, sum_pos_evalShift_zero]
    · have hne1 : subgraphDegree Hu u' + 1 ≠ 1 := by omega
      change bcVertFactor fo fe u (subgraphDegree Hu u' + 1) (Even (T.dist v u)) = _
      rw [bcVertFactor_neg_nonleaf _ _ _ hdist_u hne1,
        sum_pos_evalShift_eq_sumLe_of_pos _ (by omega)]
  have hsum_even_u :
      bcVertFactor fo fe u (subgraphDegree H u) (¬ Even (T.dist v u)) =
        ∑ i : Fin (k + 1), if i.1 + 1 ≤ k then
          evalShift (feu u') i (subgraphDegree Hu u') else 0 := by
    have heu : ¬ Even (T.dist v u) := hdist_u
    rw [bcVertFactor_pos _ _ _ _ heu, glueAcrossEdge_subgraphDegree_u hT huv Hv Hu,
      sum_evalShift_eq_sumLe]
  have hrest_even_v :
      (∏ w ∈ (vertFinset Hv).erase v',
        bcVertFactor fo fe w.1 (subgraphDegree H w.1) (Even (T.dist v w.1))) =
      ∏ w ∈ (vertFinset Hv).erase v',
        bcVertFactor fov fev w (subgraphDegree Hv w) (Even (Tv.dist v' w)) := by
    refine Finset.prod_congr rfl fun w hw ↦ ?_
    have hwv : w.1 ≠ v := fun h ↦ (Finset.mem_erase.mp hw).1 (Subtype.ext h)
    rw [glueAcrossEdge_subgraphDegree_other_v hT huv Hv Hu hwv,
      bcVertFactor_congr _ _ _ _ (hdist_hv w)]
    exact bcVertFactor_comp fo fe Subtype.val w _ _
  have hrest_odd_v :
      (∏ w ∈ (vertFinset Hv).erase v',
        bcVertFactor fo fe w.1 (subgraphDegree H w.1) (¬ Even (T.dist v w.1))) =
      ∏ w ∈ (vertFinset Hv).erase v',
        bcVertFactor fov fev w (subgraphDegree Hv w) (¬ Even (Tv.dist v' w)) := by
    refine Finset.prod_congr rfl fun w hw ↦ ?_
    have hwv : w.1 ≠ v := fun h ↦ (Finset.mem_erase.mp hw).1 (Subtype.ext h)
    rw [glueAcrossEdge_subgraphDegree_other_v hT huv Hv Hu hwv,
      bcVertFactor_congr _ _ _ _ (not_congr (hdist_hv w))]
    exact bcVertFactor_comp fo fe Subtype.val w _ _
  have hrest_odd_u :
      (∏ w ∈ (vertFinset Hu).erase u',
        bcVertFactor fo fe w.1 (subgraphDegree H w.1) (Even (T.dist v w.1))) =
      ∏ w ∈ (vertFinset Hu).erase u',
        bcVertFactor fou feu w (subgraphDegree Hu w) (¬ Even (Tu.dist u' w)) := by
    refine Finset.prod_congr rfl fun w hw ↦ ?_
    have hwu : w.1 ≠ u := fun h ↦ (Finset.mem_erase.mp hw).1 (Subtype.ext h)
    rw [glueAcrossEdge_subgraphDegree_other_u hT huv Hv Hu hwu,
      bcVertFactor_congr _ _ _ _ (hdist_hu w)]
    exact bcVertFactor_comp fo fe Subtype.val w _ _
  have hrest_even_u :
      (∏ w ∈ (vertFinset Hu).erase u',
        bcVertFactor fo fe w.1 (subgraphDegree H w.1) (¬ Even (T.dist v w.1))) =
      ∏ w ∈ (vertFinset Hu).erase u',
        bcVertFactor fou feu w (subgraphDegree Hu w) (Even (Tu.dist u' w)) := by
    refine Finset.prod_congr rfl fun w hw ↦ ?_
    have hwu : w.1 ≠ u := fun h ↦ (Finset.mem_erase.mp hw).1 (Subtype.ext h)
    have hcongr : (¬ Even (T.dist v w.1)) ↔ Even (Tu.dist u' w) := by
      rw [hdist_hu w, not_not]
    rw [glueAcrossEdge_subgraphDegree_other_u hT huv Hv Hu hwu,
      bcVertFactor_congr _ _ _ _ hcongr]
    exact bcVertFactor_comp fo fe Subtype.val w _ _
  have hterm1 : bcHalfTerm k fo fe g H (fun w ↦ Even (T.dist v w)) =
      (∑ i : Fin (k + 1), if i.1 + 1 ≤ k then
          evenRootWeight k fov fev gv v' i Hv else 0) *
        (∑ i : Fin (k + 1), if 1 ≤ i.1 ∧ i.1 + 1 ≤ k then
          oddRootWeight k fou feu gu u' i Hu else 0) * g s(u, v) := by
    rw [bcHalfTerm, bcHalfWeight_def, hverts_union, Finset.prod_union hverts_disj,
      Finset.prod_map, Finset.prod_map, ← Finset.insert_erase hv'_mem,
      ← Finset.insert_erase hu'_mem, Finset.prod_insert (Finset.notMem_erase v' _),
      Finset.prod_insert (Finset.notMem_erase u' _)]
    dsimp only [Function.Embedding.coeFn_mk]
    rw [hsum_even_v, hsum_odd_u, hrest_even_v, hrest_odd_u, hedge_prod]
    have hv_sum :
        (∑ i : Fin (k + 1), if i.1 + 1 ≤ k then
            evalShift (fev v') i (subgraphDegree Hv v') else 0) *
          (∏ w ∈ (vertFinset Hv).erase v',
            bcVertFactor fov fev w (subgraphDegree Hv w) (Even (Tv.dist v' w))) *
          (∏ e ∈ edgeFinset Hv, gv e) =
        ∑ i : Fin (k + 1), if i.1 + 1 ≤ k then
          evenRootWeight k fov fev gv v' i Hv else 0 := by
      simp only [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs
      · exact (evenRootWeight_def k fov fev gv v' i Hv).symm
      · simp
    have hu_sum :
        (∑ i : Fin (k + 1), if 1 ≤ i.1 ∧ i.1 + 1 ≤ k then
            evalShift (fou u') i (subgraphDegree Hu u') else 0) *
          (∏ w ∈ (vertFinset Hu).erase u',
            bcVertFactor fou feu w (subgraphDegree Hu w) (¬ Even (Tu.dist u' w))) *
          (∏ e ∈ edgeFinset Hu, gu e) =
        ∑ i : Fin (k + 1), if 1 ≤ i.1 ∧ i.1 + 1 ≤ k then
          oddRootWeight k fou feu gu u' i Hu else 0 := by
      simp only [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs
      · exact (oddRootWeight_def k fou feu gu u' i Hu).symm
      · simp
    rw [← hv_sum, ← hu_sum]
    ring
  have hterm2 : bcHalfTerm k fo fe g H (fun w ↦ ¬ Even (T.dist v w)) =
      (∑ i : Fin (k + 1), if 1 ≤ i.1 ∧ i.1 + 1 ≤ k then
          oddRootWeight k fov fev gv v' i Hv else 0) *
        (∑ i : Fin (k + 1), if i.1 + 1 ≤ k then
          evenRootWeight k fou feu gu u' i Hu else 0) * g s(u, v) := by
    rw [bcHalfTerm, bcHalfWeight_def, hverts_union, Finset.prod_union hverts_disj,
      Finset.prod_map, Finset.prod_map, ← Finset.insert_erase hv'_mem,
      ← Finset.insert_erase hu'_mem, Finset.prod_insert (Finset.notMem_erase v' _),
      Finset.prod_insert (Finset.notMem_erase u' _)]
    dsimp only [Function.Embedding.coeFn_mk]
    rw [hsum_odd_v, hsum_even_u, hrest_odd_v, hrest_even_u, hedge_prod]
    have hv_sum :
        (∑ i : Fin (k + 1), if 1 ≤ i.1 ∧ i.1 + 1 ≤ k then
            evalShift (fov v') i (subgraphDegree Hv v') else 0) *
          (∏ w ∈ (vertFinset Hv).erase v',
            bcVertFactor fov fev w (subgraphDegree Hv w) (¬ Even (Tv.dist v' w))) *
          (∏ e ∈ edgeFinset Hv, gv e) =
        ∑ i : Fin (k + 1), if 1 ≤ i.1 ∧ i.1 + 1 ≤ k then
          oddRootWeight k fov fev gv v' i Hv else 0 := by
      simp only [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs
      · exact (oddRootWeight_def k fov fev gv v' i Hv).symm
      · simp
    have hu_sum :
        (∑ i : Fin (k + 1), if i.1 + 1 ≤ k then
            evalShift (feu u') i (subgraphDegree Hu u') else 0) *
          (∏ w ∈ (vertFinset Hu).erase u',
            bcVertFactor fou feu w (subgraphDegree Hu w) (Even (Tu.dist u' w))) *
          (∏ e ∈ edgeFinset Hu, gu e) =
        ∑ i : Fin (k + 1), if i.1 + 1 ≤ k then
          evenRootWeight k fou feu gu u' i Hu else 0 := by
      simp only [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs
      · exact (evenRootWeight_def k fou feu gu u' i Hu).symm
      · simp
    rw [← hv_sum, ← hu_sum]
    ring
  have hH_ne : H.verts.Nonempty := by
    refine ⟨v, ?_⟩
    change v ∈ (glueAcrossEdge T hT huv Hv Hu).verts
    rw [glueAcrossEdge_verts hT huv hv hu]
    exact Or.inl (mem_verts_liftInduceSubgraph.mpr ⟨hT.self_mem_sector u v, hv⟩)
  rw [bcWeight_eq_add_bcHalfTerm hT k fo fe g hH_ne v, hterm1, hterm2, add_comm, ← add_mul]

private lemma sum_cross_subtrees [Finite V] (hT : T.IsTree) {u v : V} (huv : T.Adj u v)
    (k : ℕ) (fo fe : V → Fin (k + 1) → R) (g : Sym2 V → R) :
    let Tu := T.induce (hT.sector v u)
    let Tv := T.induce (hT.sector u v)
    let u' : hT.sector v u := ⟨u, hT.self_mem_sector v u⟩
    let v' : hT.sector u v := ⟨v, hT.self_mem_sector u v⟩
    let fou : hT.sector v u → Fin (k + 1) → R := fun x ↦ fo x.1
    let feu : hT.sector v u → Fin (k + 1) → R := fun x ↦ fe x.1
    let gu : Sym2 (hT.sector v u) → R := fun e ↦ g (e.map Subtype.val)
    let fov : hT.sector u v → Fin (k + 1) → R := fun x ↦ fo x.1
    let fev : hT.sector u v → Fin (k + 1) → R := fun x ↦ fe x.1
    let gv : Sym2 (hT.sector u v) → R := fun e ↦ g (e.map Subtype.val)
    (∑ H ∈ subgraphFinset {H : T.Subgraph | IsSubtreeMaxDeg T k H ∧ u ∈ H.verts ∧ v ∈ H.verts},
        bcWeight k fo fe g H) =
      ((∑ i : Fin (k + 1), if 1 ≤ i.1 ∧ i.1 + 1 ≤ k then
          oddRootGenFun Tv k fov fev gv v' i else 0) *
        (∑ i : Fin (k + 1), if i.1 + 1 ≤ k then
          evenRootGenFun Tu k fou feu gu u' i else 0) +
       (∑ i : Fin (k + 1), if i.1 + 1 ≤ k then
          evenRootGenFun Tv k fov fev gv v' i else 0) *
        (∑ i : Fin (k + 1), if 1 ≤ i.1 ∧ i.1 + 1 ≤ k then
          oddRootGenFun Tu k fou feu gu u' i else 0)) * g s(u, v) := by
  classical
  dsimp only
  set Tu := T.induce (hT.sector v u)
  set Tv := T.induce (hT.sector u v)
  set u' : hT.sector v u := ⟨u, hT.self_mem_sector v u⟩
  set v' : hT.sector u v := ⟨v, hT.self_mem_sector u v⟩
  set fou : hT.sector v u → Fin (k + 1) → R := fun x ↦ fo x.1
  set feu : hT.sector v u → Fin (k + 1) → R := fun x ↦ fe x.1
  set gu : Sym2 (hT.sector v u) → R := fun e ↦ g (e.map Subtype.val)
  set fov : hT.sector u v → Fin (k + 1) → R := fun x ↦ fo x.1
  set fev : hT.sector u v → Fin (k + 1) → R := fun x ↦ fe x.1
  set gv : Sym2 (hT.sector u v) → R := fun e ↦ g (e.map Subtype.val)
  set F_cross := subgraphFinset {H : T.Subgraph |
    IsSubtreeMaxDeg T k H ∧ u ∈ H.verts ∧ v ∈ H.verts}
  set S_Tv := subgraphFinset {Hv : Tv.Subgraph | IsSubtreeMaxDegContaining Tv k {v'} Hv}
  set S_Tu := subgraphFinset {Hu : Tu.Subgraph | IsSubtreeMaxDegContaining Tu k {u'} Hu}
  set S_pairs := (S_Tv ×ˢ S_Tu).filter
    (fun p ↦ subgraphDegree p.1 v' < k ∧ subgraphDegree p.2 u' < k)
  let crossTerm : Tv.Subgraph → Tu.Subgraph → R := fun Hv Hu ↦
    ((∑ i : Fin (k + 1), if 1 ≤ i.1 ∧ i.1 + 1 ≤ k then
        oddRootWeight k fov fev gv v' i Hv else 0) *
      (∑ i : Fin (k + 1), if i.1 + 1 ≤ k then
        evenRootWeight k fou feu gu u' i Hu else 0) +
     (∑ i : Fin (k + 1), if i.1 + 1 ≤ k then
        evenRootWeight k fov fev gv v' i Hv else 0) *
      (∑ i : Fin (k + 1), if 1 ≤ i.1 ∧ i.1 + 1 ≤ k then
        oddRootWeight k fou feu gu u' i Hu else 0)) * g s(u, v)
  have hbij : ∑ H ∈ F_cross, bcWeight k fo fe g H =
      ∑ p ∈ S_pairs, crossTerm p.1 p.2 := by
    symm
    refine Finset.sum_nbij' (fun p ↦ glueAcrossEdge T hT huv p.1 p.2)
      (fun H ↦
        if h : H.IsSubtree ∧ u ∈ H.verts ∧ v ∈ H.verts then
          ((exists_glueAcrossEdge_eq hT huv h.1 h.2.1 h.2.2).choose,
           (exists_glueAcrossEdge_eq hT huv h.1 h.2.1 h.2.2).choose_spec.choose)
        else (⊤, ⊤))
      ?_ ?_ ?_ ?_ ?_
    · intro p hp
      have hdeg := (Finset.mem_filter.mp hp).2
      have hmem := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
      have hHv := (isSubtreeMaxDegContaining_def _ _ _ _).mp (mem_subgraphFinset.mp hmem.1)
      have hHu := (isSubtreeMaxDegContaining_def _ _ _ _).mp (mem_subgraphFinset.mp hmem.2)
      have hHv_tree : p.1.IsSubtree := ((isSubtreeMaxDeg_def _ _ _).mp hHv.1).1
      have hHv_deg := (maxDegLe_def _ _).mp ((isSubtreeMaxDeg_def _ _ _).mp hHv.1).2
      have hHu_tree : p.2.IsSubtree := ((isSubtreeMaxDeg_def _ _ _).mp hHu.1).1
      have hHu_deg := (maxDegLe_def _ _).mp ((isSubtreeMaxDeg_def _ _ _).mp hHu.1).2
      have hv_in : v' ∈ p.1.verts := hHv.2 (Set.mem_singleton v')
      have hu_in : u' ∈ p.2.verts := hHu.2 (Set.mem_singleton u')
      rw [mem_subgraphFinset]
      refine ⟨?_, ?_, ?_⟩
      · rw [isSubtreeMaxDeg_def, maxDegLe_def]
        refine ⟨glueAcrossEdge_isSubtree hT huv hHv_tree hHu_tree hv_in hu_in, ?_⟩
        intro w hw
        rw [glueAcrossEdge_verts hT huv hv_in hu_in, Set.mem_union] at hw
        rcases hw with hwv | hwu
        · obtain ⟨hws, hwHv⟩ := mem_verts_liftInduceSubgraph.mp hwv
          by_cases hw_eq : w = v
          · subst hw_eq
            rw [glueAcrossEdge_subgraphDegree_v hT huv p.1 p.2]
            exact hdeg.1
          · rw [glueAcrossEdge_subgraphDegree_other_v hT huv p.1 p.2 (w := ⟨w, hws⟩) hw_eq]
            exact hHv_deg ⟨w, hws⟩ hwHv
        · obtain ⟨hws, hwHu⟩ := mem_verts_liftInduceSubgraph.mp hwu
          by_cases hw_eq : w = u
          · subst hw_eq
            rw [glueAcrossEdge_subgraphDegree_u hT huv p.1 p.2]
            exact hdeg.2
          · rw [glueAcrossEdge_subgraphDegree_other_u hT huv p.1 p.2 (w := ⟨w, hws⟩) hw_eq]
            exact hHu_deg ⟨w, hws⟩ hwHu
      · rw [glueAcrossEdge_verts hT huv hv_in hu_in]
        exact Or.inr (mem_verts_liftInduceSubgraph.mpr ⟨hT.self_mem_sector v u, hu_in⟩)
      · rw [glueAcrossEdge_verts hT huv hv_in hu_in]
        exact Or.inl (mem_verts_liftInduceSubgraph.mpr ⟨hT.self_mem_sector u v, hv_in⟩)
    · intro H hH
      have hmem := mem_subgraphFinset.mp hH
      have hH_tree : H.IsSubtree := ((isSubtreeMaxDeg_def _ _ _).mp hmem.1).1
      have hH_deg := (maxDegLe_def _ _).mp ((isSubtreeMaxDeg_def _ _ _).mp hmem.1).2
      have hcond : H.IsSubtree ∧ u ∈ H.verts ∧ v ∈ H.verts := ⟨hH_tree, hmem.2⟩
      split_ifs
      have hex := exists_glueAcrossEdge_eq hT huv hH_tree hmem.2.1 hmem.2.2
      set Hv := hex.choose
      set Hu := hex.choose_spec.choose
      have hspec := hex.choose_spec.choose_spec
      rw [Finset.mem_filter, Finset.mem_product, mem_subgraphFinset, mem_subgraphFinset]
      simp only [Set.mem_ofPred_eq, isSubtreeMaxDegContaining_def, isSubtreeMaxDeg_def,
        maxDegLe_def]
      refine ⟨⟨⟨⟨hspec.1, ?_⟩, Set.singleton_subset_iff.mpr hspec.2.2.1⟩,
        ⟨hspec.2.1, ?_⟩, Set.singleton_subset_iff.mpr hspec.2.2.2.1⟩, ?_, ?_⟩
      · intro w hw
        have hwH : w.1 ∈ H.verts := by
          rw [← hspec.2.2.2.2, glueAcrossEdge_verts hT huv hspec.2.2.1 hspec.2.2.2.1]
          exact Or.inl (mem_verts_liftInduceSubgraph.mpr ⟨w.2, hw⟩)
        by_cases hwv : w.1 = v
        · have hw_eq : w = v' := Subtype.ext hwv
          subst hw_eq
          have hdeg := hH_deg v hwH
          rw [← hspec.2.2.2.2, glueAcrossEdge_subgraphDegree_v hT huv Hv Hu] at hdeg
          exact Nat.le_of_succ_le hdeg
        · have hdeg := hH_deg w.1 hwH
          rw [← hspec.2.2.2.2, glueAcrossEdge_subgraphDegree_other_v hT huv Hv Hu hwv] at hdeg
          exact hdeg
      · intro w hw
        have hwH : w.1 ∈ H.verts := by
          rw [← hspec.2.2.2.2, glueAcrossEdge_verts hT huv hspec.2.2.1 hspec.2.2.2.1]
          exact Or.inr (mem_verts_liftInduceSubgraph.mpr ⟨w.2, hw⟩)
        by_cases hwu : w.1 = u
        · have hw_eq : w = u' := Subtype.ext hwu
          subst hw_eq
          have hdeg := hH_deg u hwH
          rw [← hspec.2.2.2.2, glueAcrossEdge_subgraphDegree_u hT huv Hv Hu] at hdeg
          exact Nat.le_of_succ_le hdeg
        · have hdeg := hH_deg w.1 hwH
          rw [← hspec.2.2.2.2, glueAcrossEdge_subgraphDegree_other_u hT huv Hv Hu hwu] at hdeg
          exact hdeg
      · have hdeg := hH_deg v hmem.2.2
        rw [← hspec.2.2.2.2, glueAcrossEdge_subgraphDegree_v hT huv Hv Hu] at hdeg
        exact hdeg
      · have hdeg := hH_deg u hmem.2.1
        rw [← hspec.2.2.2.2, glueAcrossEdge_subgraphDegree_u hT huv Hv Hu] at hdeg
        exact hdeg
    · intro p hp
      have hmem := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
      have hHv := (isSubtreeMaxDegContaining_def _ _ _ _).mp (mem_subgraphFinset.mp hmem.1)
      have hHu := (isSubtreeMaxDegContaining_def _ _ _ _).mp (mem_subgraphFinset.mp hmem.2)
      have hHv_tree : p.1.IsSubtree := ((isSubtreeMaxDeg_def _ _ _).mp hHv.1).1
      have hHu_tree : p.2.IsSubtree := ((isSubtreeMaxDeg_def _ _ _).mp hHu.1).1
      have hv_in : v' ∈ p.1.verts := hHv.2 (Set.mem_singleton v')
      have hu_in : u' ∈ p.2.verts := hHu.2 (Set.mem_singleton u')
      set H := glueAcrossEdge T hT huv p.1 p.2
      have hcond : H.IsSubtree ∧ u ∈ H.verts ∧ v ∈ H.verts := by
        refine ⟨glueAcrossEdge_isSubtree hT huv hHv_tree hHu_tree hv_in hu_in, ?_, ?_⟩
        · rw [glueAcrossEdge_verts hT huv hv_in hu_in]
          exact Or.inr (mem_verts_liftInduceSubgraph.mpr ⟨hT.self_mem_sector v u, hu_in⟩)
        · rw [glueAcrossEdge_verts hT huv hv_in hu_in]
          exact Or.inl (mem_verts_liftInduceSubgraph.mpr ⟨hT.self_mem_sector u v, hv_in⟩)
      split_ifs
      have hex := exists_glueAcrossEdge_eq hT huv hcond.1 hcond.2.1 hcond.2.2
      have hspec := hex.choose_spec.choose_spec
      have hinj := glueAcrossEdge_inj hT huv hspec.1 hHv_tree hspec.2.1 hHu_tree
        hspec.2.2.1 hv_in hspec.2.2.2.1 hu_in hspec.2.2.2.2
      exact Prod.ext hinj.1 hinj.2
    · intro H hH
      have hmem := mem_subgraphFinset.mp hH
      have hH_tree : H.IsSubtree := ((isSubtreeMaxDeg_def _ _ _).mp hmem.1).1
      have hcond : H.IsSubtree ∧ u ∈ H.verts ∧ v ∈ H.verts := ⟨hH_tree, hmem.2⟩
      split_ifs
      exact (exists_glueAcrossEdge_eq hT huv hH_tree
        hmem.2.1 hmem.2.2).choose_spec.choose_spec.2.2.2.2
    · intro p hp
      have hmem := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
      have hHv := (isSubtreeMaxDegContaining_def _ _ _ _).mp (mem_subgraphFinset.mp hmem.1)
      have hHu := (isSubtreeMaxDegContaining_def _ _ _ _).mp (mem_subgraphFinset.mp hmem.2)
      exact (bcWeight_glueAcrossEdge hT huv k fo fe g p.1 p.2
        (hHv.2 (Set.mem_singleton v')) (hHu.2 (Set.mem_singleton u'))).symm
  have hsum_all : ∑ p ∈ S_pairs, crossTerm p.1 p.2 = ∑ p ∈ S_Tv ×ˢ S_Tu, crossTerm p.1 p.2 := by
    refine Finset.sum_subset (Finset.filter_subset _ _) fun p hp hnot ↦ ?_
    have hmem := Finset.mem_product.mp hp
    have hHv := (isSubtreeMaxDegContaining_def _ _ _ _).mp (mem_subgraphFinset.mp hmem.1)
    have hHu := (isSubtreeMaxDegContaining_def _ _ _ _).mp (mem_subgraphFinset.mp hmem.2)
    have hdv_le : subgraphDegree p.1 v' ≤ k :=
      ((maxDegLe_def _ _).mp ((isSubtreeMaxDeg_def _ _ _).mp hHv.1).2) v'
        (hHv.2 (Set.mem_singleton v'))
    have hdu_le : subgraphDegree p.2 u' ≤ k :=
      ((maxDegLe_def _ _).mp ((isSubtreeMaxDeg_def _ _ _).mp hHu.1).2) u'
        (hHu.2 (Set.mem_singleton u'))
    have hnot_lt : ¬ (subgraphDegree p.1 v' < k ∧ subgraphDegree p.2 u' < k) :=
      fun h ↦ hnot (Finset.mem_filter.mpr ⟨hp, h⟩)
    by_cases hdv : subgraphDegree p.1 v' < k
    · have hdu_eq : subgraphDegree p.2 u' = k := by omega
      have h0_even : (∑ i : Fin (k + 1), if i.1 + 1 ≤ k then
          evenRootWeight k fou feu gu u' i p.2 else 0) = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        split_ifs with hi
        · have hlt : i.1 < k := by omega
          simp [evenRootWeight_def, hdu_eq, evalShift_of_gt _ i hlt]
        · rfl
      have h0_odd : (∑ i : Fin (k + 1), if 1 ≤ i.1 ∧ i.1 + 1 ≤ k then
          oddRootWeight k fou feu gu u' i p.2 else 0) = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        split_ifs with hi
        · have hlt : i.1 < k := by omega
          simp [oddRootWeight_def, hdu_eq, evalShift_of_gt _ i hlt]
        · rfl
      dsimp only [crossTerm]
      rw [h0_even, h0_odd]
      simp
    · have hdv_eq : subgraphDegree p.1 v' = k := by omega
      have h0_odd : (∑ i : Fin (k + 1), if 1 ≤ i.1 ∧ i.1 + 1 ≤ k then
          oddRootWeight k fov fev gv v' i p.1 else 0) = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        split_ifs with hi
        · have hlt : i.1 < k := by omega
          simp [oddRootWeight_def, hdv_eq, evalShift_of_gt _ i hlt]
        · rfl
      have h0_even : (∑ i : Fin (k + 1), if i.1 + 1 ≤ k then
          evenRootWeight k fov fev gv v' i p.1 else 0) = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        split_ifs with hi
        · have hlt : i.1 < k := by omega
          simp [evenRootWeight_def, hdv_eq, evalShift_of_gt _ i hlt]
        · rfl
      dsimp only [crossTerm]
      rw [h0_odd, h0_even]
      simp
  rw [hbij, hsum_all, Finset.sum_product]
  have hfactor : ∀ (f1 : Tv.Subgraph → R) (f2 : Tu.Subgraph → R)
      (g1 : Tv.Subgraph → R) (g2 : Tu.Subgraph → R),
      (∑ Hv ∈ S_Tv, ∑ Hu ∈ S_Tu, (f1 Hv * f2 Hu + g1 Hv * g2 Hu) * g s(u, v)) =
        ((∑ Hv ∈ S_Tv, f1 Hv) * (∑ Hu ∈ S_Tu, f2 Hu) +
          (∑ Hv ∈ S_Tv, g1 Hv) * (∑ Hu ∈ S_Tu, g2 Hu)) * g s(u, v) := by
    intro f1 f2 g1 g2
    calc
      (∑ Hv ∈ S_Tv, ∑ Hu ∈ S_Tu, (f1 Hv * f2 Hu + g1 Hv * g2 Hu) * g s(u, v))
          = (∑ Hv ∈ S_Tv, ∑ Hu ∈ S_Tu, (f1 Hv * f2 Hu + g1 Hv * g2 Hu)) * g s(u, v) := by
            simp only [Finset.sum_mul]
      _ = ((∑ Hv ∈ S_Tv, ∑ Hu ∈ S_Tu, f1 Hv * f2 Hu) +
            (∑ Hv ∈ S_Tv, ∑ Hu ∈ S_Tu, g1 Hv * g2 Hu)) * g s(u, v) := by
            simp only [Finset.sum_add_distrib]
      _ = ((∑ Hv ∈ S_Tv, f1 Hv) * (∑ Hu ∈ S_Tu, f2 Hu) +
            (∑ Hv ∈ S_Tv, g1 Hv) * (∑ Hu ∈ S_Tu, g2 Hu)) * g s(u, v) := by
            congr 1
            congr 1
            · symm
              rw [Finset.sum_mul]
              simp_rw [Finset.mul_sum]
            · symm
              rw [Finset.sum_mul]
              simp_rw [Finset.mul_sum]
  dsimp only [crossTerm]
  rw [hfactor]
  congr 3
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> simp [oddRootGenFun_def, S_Tv]
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> simp [evenRootGenFun_def, S_Tu]
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> simp [evenRootGenFun_def, S_Tv]
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> simp [oddRootGenFun_def, S_Tu]

/-- Theorem 5.3 (`\label{theorem:bcnumcomputingtheor}`): deleting an edge `s(u, v)` from a tree
`T` decomposes `F_{BC_{≤ k}}(T; f, g)` into the sector BC-subtree generating functions plus the
crossing odd/even rooted generating function product. -/
theorem bcGenFun_edge_split {V : Type*} {T : SimpleGraph V} [Finite V]
    (hT : T.IsTree) {u v : V} (huv : T.Adj u v) (k : ℕ)
    (fo fe : V → Fin (k + 1) → R) (g : Sym2 V → R) :
    bcGenFun T k fo fe g =
      bcGenFun (T.induce (hT.sector v u)) k
        (fun x ↦ fo x.1) (fun x ↦ fe x.1) (fun e ↦ g (e.map Subtype.val)) +
      bcGenFun (T.induce (hT.sector u v)) k
        (fun x ↦ fo x.1) (fun x ↦ fe x.1) (fun e ↦ g (e.map Subtype.val)) +
      ((∑ i : Fin (k + 1), if 1 ≤ i.1 ∧ i.1 + 1 ≤ k then
          oddRootGenFun (T.induce (hT.sector u v)) k
            (fun x ↦ fo x.1) (fun x ↦ fe x.1) (fun e ↦ g (e.map Subtype.val))
            ⟨v, hT.self_mem_sector u v⟩ i else 0) *
        (∑ i : Fin (k + 1), if i.1 + 1 ≤ k then
          evenRootGenFun (T.induce (hT.sector v u)) k
            (fun x ↦ fo x.1) (fun x ↦ fe x.1) (fun e ↦ g (e.map Subtype.val))
            ⟨u, hT.self_mem_sector v u⟩ i else 0) +
       (∑ i : Fin (k + 1), if i.1 + 1 ≤ k then
          evenRootGenFun (T.induce (hT.sector u v)) k
            (fun x ↦ fo x.1) (fun x ↦ fe x.1) (fun e ↦ g (e.map Subtype.val))
            ⟨v, hT.self_mem_sector u v⟩ i else 0) *
        (∑ i : Fin (k + 1), if 1 ≤ i.1 ∧ i.1 + 1 ≤ k then
          oddRootGenFun (T.induce (hT.sector v u)) k
            (fun x ↦ fo x.1) (fun x ↦ fe x.1) (fun e ↦ g (e.map Subtype.val))
            ⟨u, hT.self_mem_sector v u⟩ i else 0)) * g s(u, v) := by
  classical
  set Tu := T.induce (hT.sector v u)
  set Tv := T.induce (hT.sector u v)
  have hTu : Tu.IsTree := isTree_induce_sector hT u v
  have hTv : Tv.IsTree := isTree_induce_sector hT v u
  have hdisj : Disjoint (hT.sector v u) (hT.sector u v) := disjoint_sector_sector hT huv
  set F := subgraphFinset {H : T.Subgraph | IsSubtreeMaxDeg T k H ∧ 2 ≤ H.verts.ncard}
  set F_cross := F.filter (fun H ↦ u ∈ H.verts ∧ v ∈ H.verts)
  set F_nc := F.filter (fun H ↦ ¬ (u ∈ H.verts ∧ v ∈ H.verts))
  set F_v := F_nc.filter (fun H ↦ H.verts ⊆ hT.sector u v)
  set F_u := F_nc.filter (fun H ↦ ¬ (H.verts ⊆ hT.sector u v))
  rw [bcGenFun_def]
  have hsplit : ∑ H ∈ F, bcWeight k fo fe g H =
      (∑ H ∈ F_u, bcWeight k fo fe g H) + (∑ H ∈ F_v, bcWeight k fo fe g H) +
        (∑ H ∈ F_cross, bcWeight k fo fe g H) := by
    rw [← Finset.sum_filter_add_sum_filter_not F (fun H ↦ u ∈ H.verts ∧ v ∈ H.verts),
      ← Finset.sum_filter_add_sum_filter_not F_nc (fun H ↦ H.verts ⊆ hT.sector u v)]
    ring
  have h_u : ∑ H ∈ F_u, bcWeight k fo fe g H =
      bcGenFun Tu k (fun x ↦ fo x.1) (fun x ↦ fe x.1) (fun e ↦ g (e.map Subtype.val)) := by
    rw [bcGenFun_def]
    refine Finset.sum_nbij'
      (fun H ↦ if h : H.verts ⊆ hT.sector v u then
        (exists_liftInduceSubgraph_eq h).choose else ⊤)
      (liftInduceSubgraph T (hT.sector v u)) ?_ ?_ ?_ ?_ ?_
    · intro H hH
      have hnot_v : ¬ (H.verts ⊆ hT.sector u v) := (Finset.mem_filter.mp hH).2
      have h1 := (Finset.mem_filter.mp hH).1
      have hnot_c : ¬ (u ∈ H.verts ∧ v ∈ H.verts) := (Finset.mem_filter.mp h1).2
      have hmem := mem_subgraphFinset.mp (Finset.mem_filter.mp h1).1
      have hsub : H.verts ⊆ hT.sector v u := by
        rcases subtree_sector_trichotomy hT huv ((isSubtreeMaxDeg_def _ _ _).mp hmem.1).1 with
          hc | hv | hu
        · exact absurd hc hnot_c
        · exact absurd hv hnot_v
        · exact hu
      split_ifs
      set Hu := (exists_liftInduceSubgraph_eq hsub).choose
      have hHu_eq : liftInduceSubgraph T (hT.sector v u) Hu = H :=
        (exists_liftInduceSubgraph_eq hsub).choose_spec
      rw [mem_subgraphFinset]
      refine ⟨isSubtreeMaxDeg_liftInduceSubgraph_iff.mp (hHu_eq.symm ▸ hmem.1), ?_⟩
      have hcard := hmem.2
      rw [← hHu_eq, ← card_vertFinset_eq_ncard, vertFinset_liftInduceSubgraph, Finset.card_map,
        card_vertFinset_eq_ncard] at hcard
      exact hcard
    · intro Hu hHu
      have hmem := mem_subgraphFinset.mp hHu
      set H := liftInduceSubgraph T (hT.sector v u) Hu
      have hsub : H.verts ⊆ hT.sector v u := verts_liftInduceSubgraph_subset Hu
      have hv_not : v ∉ H.verts := fun hv ↦
        Set.disjoint_left.mp hdisj (hsub hv) (hT.self_mem_sector u v)
      have hH_ne : H.verts.Nonempty :=
        ((isSubtreeMaxDeg_def _ _ _).mp
          (isSubtreeMaxDeg_liftInduceSubgraph_iff.mpr hmem.1)).1.nonempty_verts
      rw [Finset.mem_filter, Finset.mem_filter, mem_subgraphFinset]
      refine ⟨⟨⟨isSubtreeMaxDeg_liftInduceSubgraph_iff.mpr hmem.1, ?_⟩, fun h ↦ hv_not h.2⟩, ?_⟩
      · rw [← card_vertFinset_eq_ncard, vertFinset_liftInduceSubgraph, Finset.card_map,
          card_vertFinset_eq_ncard]
        exact hmem.2
      · intro hsub_uv
        obtain ⟨x, hx⟩ := hH_ne
        exact Set.disjoint_left.mp hdisj (hsub hx) (hsub_uv hx)
    · intro H hH
      have hnot_v : ¬ (H.verts ⊆ hT.sector u v) := (Finset.mem_filter.mp hH).2
      have h1 := (Finset.mem_filter.mp hH).1
      have hnot_c : ¬ (u ∈ H.verts ∧ v ∈ H.verts) := (Finset.mem_filter.mp h1).2
      have hmem := mem_subgraphFinset.mp (Finset.mem_filter.mp h1).1
      have hsub : H.verts ⊆ hT.sector v u := by
        rcases subtree_sector_trichotomy hT huv ((isSubtreeMaxDeg_def _ _ _).mp hmem.1).1 with
          hc | hv | hu
        · exact absurd hc hnot_c
        · exact absurd hv hnot_v
        · exact hu
      split_ifs
      exact (exists_liftInduceSubgraph_eq hsub).choose_spec
    · intro Hu _
      have hsub := verts_liftInduceSubgraph_subset Hu
      split_ifs
      exact liftInduceSubgraph_injective (exists_liftInduceSubgraph_eq hsub).choose_spec
    · intro H hH
      have hnot_v : ¬ (H.verts ⊆ hT.sector u v) := (Finset.mem_filter.mp hH).2
      have h1 := (Finset.mem_filter.mp hH).1
      have hnot_c : ¬ (u ∈ H.verts ∧ v ∈ H.verts) := (Finset.mem_filter.mp h1).2
      have hmem := mem_subgraphFinset.mp (Finset.mem_filter.mp h1).1
      have hsub : H.verts ⊆ hT.sector v u := by
        rcases subtree_sector_trichotomy hT huv ((isSubtreeMaxDeg_def _ _ _).mp hmem.1).1 with
          hc | hv | hu
        · exact absurd hc hnot_c
        · exact absurd hv hnot_v
        · exact hu
      split_ifs
      set Hu := (exists_liftInduceSubgraph_eq hsub).choose
      have hHu_eq : liftInduceSubgraph T (hT.sector v u) Hu = H :=
        (exists_liftInduceSubgraph_eq hsub).choose_spec
      have hHu_ne : Hu.verts.Nonempty :=
        ((isSubtreeMaxDeg_def _ _ _).mp
          (isSubtreeMaxDeg_liftInduceSubgraph_iff.mp (hHu_eq.symm ▸ hmem.1))).1.nonempty_verts
      conv_lhs => rw [← hHu_eq]
      exact bcWeight_liftInduceSubgraph hT hTu k fo fe g hHu_ne
  have h_v : ∑ H ∈ F_v, bcWeight k fo fe g H =
      bcGenFun Tv k (fun x ↦ fo x.1) (fun x ↦ fe x.1) (fun e ↦ g (e.map Subtype.val)) := by
    rw [bcGenFun_def]
    refine Finset.sum_nbij'
      (fun H ↦ if h : H.verts ⊆ hT.sector u v then
        (exists_liftInduceSubgraph_eq h).choose else ⊤)
      (liftInduceSubgraph T (hT.sector u v)) ?_ ?_ ?_ ?_ ?_
    · intro H hH
      have hsub : H.verts ⊆ hT.sector u v := (Finset.mem_filter.mp hH).2
      have hmem := mem_subgraphFinset.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hH).1).1
      split_ifs
      set Hv := (exists_liftInduceSubgraph_eq hsub).choose
      have hHv_eq : liftInduceSubgraph T (hT.sector u v) Hv = H :=
        (exists_liftInduceSubgraph_eq hsub).choose_spec
      rw [mem_subgraphFinset]
      refine ⟨isSubtreeMaxDeg_liftInduceSubgraph_iff.mp (hHv_eq.symm ▸ hmem.1), ?_⟩
      have hcard := hmem.2
      rw [← hHv_eq, ← card_vertFinset_eq_ncard, vertFinset_liftInduceSubgraph, Finset.card_map,
        card_vertFinset_eq_ncard] at hcard
      exact hcard
    · intro Hv hHv
      have hmem := mem_subgraphFinset.mp hHv
      set H := liftInduceSubgraph T (hT.sector u v) Hv
      have hsub : H.verts ⊆ hT.sector u v := verts_liftInduceSubgraph_subset Hv
      have hu_not : u ∉ H.verts := fun hu ↦
        Set.disjoint_left.mp hdisj (hT.self_mem_sector v u) (hsub hu)
      rw [Finset.mem_filter, Finset.mem_filter, mem_subgraphFinset]
      refine ⟨⟨⟨isSubtreeMaxDeg_liftInduceSubgraph_iff.mpr hmem.1, ?_⟩, fun h ↦ hu_not h.1⟩, hsub⟩
      rw [← card_vertFinset_eq_ncard, vertFinset_liftInduceSubgraph, Finset.card_map,
        card_vertFinset_eq_ncard]
      exact hmem.2
    · intro H hH
      have hsub : H.verts ⊆ hT.sector u v := (Finset.mem_filter.mp hH).2
      split_ifs
      exact (exists_liftInduceSubgraph_eq hsub).choose_spec
    · intro Hv _
      have hsub := verts_liftInduceSubgraph_subset Hv
      split_ifs
      exact liftInduceSubgraph_injective (exists_liftInduceSubgraph_eq hsub).choose_spec
    · intro H hH
      have hsub : H.verts ⊆ hT.sector u v := (Finset.mem_filter.mp hH).2
      have hmem := mem_subgraphFinset.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hH).1).1
      split_ifs
      set Hv := (exists_liftInduceSubgraph_eq hsub).choose
      have hHv_eq : liftInduceSubgraph T (hT.sector u v) Hv = H :=
        (exists_liftInduceSubgraph_eq hsub).choose_spec
      have hHv_ne : Hv.verts.Nonempty :=
        ((isSubtreeMaxDeg_def _ _ _).mp
          (isSubtreeMaxDeg_liftInduceSubgraph_iff.mp (hHv_eq.symm ▸ hmem.1))).1.nonempty_verts
      conv_lhs => rw [← hHv_eq]
      exact bcWeight_liftInduceSubgraph hT hTv k fo fe g hHv_ne
  have hF_cross_eq : F_cross =
      subgraphFinset {H : T.Subgraph | IsSubtreeMaxDeg T k H ∧ u ∈ H.verts ∧ v ∈ H.verts} := by
    ext H
    simp only [F_cross, F, Finset.mem_filter, mem_subgraphFinset, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, hu, hv⟩
      have hnt : ({u, v} : Set V).Nontrivial := ⟨u, by simp, v, by simp, T.ne_of_adj huv⟩
      have hsub : ({u, v} : Set V) ⊆ H.verts := by
        rintro x (rfl | rfl)
        · exact hu
        · exact hv
      exact ⟨⟨h1, two_le_ncard_of_subset hnt hsub⟩, hu, hv⟩
  rw [hsplit, h_u, h_v, hF_cross_eq, sum_cross_subtrees hT huv k fo fe g]

/-- Initial-weight specialization of Theorem 5.3 (`\label{theorem:bcnumcomputingtheor}`):
on `(1, 0, ..., 0; y, 0, ..., 0)`, `bcGenFunLit` satisfies the same edge-splitting identity. -/
theorem bcGenFunLit_edge_split_init {V : Type*} {T : SimpleGraph V} [Finite V]
    (hT : T.IsTree) {u v : V} (huv : T.Adj u v) (k : ℕ)
    (y : R) (g : Sym2 V → R) :
    bcGenFunLit T k (fun _ ↦ initVec k 1) (fun _ ↦ initVec k y) g =
      bcGenFunLit (T.induce (hT.sector v u)) k
        (fun _ ↦ initVec k 1) (fun _ ↦ initVec k y) (fun e ↦ g (e.map Subtype.val)) +
      bcGenFunLit (T.induce (hT.sector u v)) k
        (fun _ ↦ initVec k 1) (fun _ ↦ initVec k y) (fun e ↦ g (e.map Subtype.val)) +
      ((∑ i : Fin (k + 1), if 1 ≤ i.1 ∧ i.1 + 1 ≤ k then
          oddRootGenFun (T.induce (hT.sector u v)) k
            (fun _ ↦ initVec k 1) (fun _ ↦ initVec k y) (fun e ↦ g (e.map Subtype.val))
            ⟨v, hT.self_mem_sector u v⟩ i else 0) *
        (∑ i : Fin (k + 1), if i.1 + 1 ≤ k then
          evenRootGenFun (T.induce (hT.sector v u)) k
            (fun _ ↦ initVec k 1) (fun _ ↦ initVec k y) (fun e ↦ g (e.map Subtype.val))
            ⟨u, hT.self_mem_sector v u⟩ i else 0) +
       (∑ i : Fin (k + 1), if i.1 + 1 ≤ k then
          evenRootGenFun (T.induce (hT.sector u v)) k
            (fun _ ↦ initVec k 1) (fun _ ↦ initVec k y) (fun e ↦ g (e.map Subtype.val))
            ⟨v, hT.self_mem_sector u v⟩ i else 0) *
        (∑ i : Fin (k + 1), if 1 ≤ i.1 ∧ i.1 + 1 ≤ k then
          oddRootGenFun (T.induce (hT.sector v u)) k
            (fun _ ↦ initVec k 1) (fun _ ↦ initVec k y) (fun e ↦ g (e.map Subtype.val))
            ⟨u, hT.self_mem_sector v u⟩ i else 0)) * g s(u, v) := by
  have hTu : (T.induce (hT.sector v u)).IsTree := isTree_induce_sector hT u v
  have hTv : (T.induce (hT.sector u v)).IsTree := isTree_induce_sector hT v u
  rw [← bcGenFun_init_eq_lit hT, ← bcGenFun_init_eq_lit hTu, ← bcGenFun_init_eq_lit hTv]
  exact bcGenFun_edge_split hT huv k (fun _ ↦ initVec k 1) (fun _ ↦ initVec k y) g

/-- Theorem 5.4 (`\label{theorem:bcnumcontainvertextheor}`): deleting an edge `s(u, v)` from a tree
`T` decomposes `F_{BC_{≤ k}}(T; f, g; v)` into the `v`-sector generating function plus the
crossing odd/even rooted generating function product. -/
theorem bcGenFunVert_edge_split {V : Type*} {T : SimpleGraph V} [Finite V]
    (hT : T.IsTree) {u v : V} (huv : T.Adj u v) (k : ℕ)
    (fo fe : V → Fin (k + 1) → R) (g : Sym2 V → R) :
    bcGenFunVert T k fo fe g v =
      bcGenFunVert (T.induce (hT.sector u v)) k
        (fun x ↦ fo x.1) (fun x ↦ fe x.1) (fun e ↦ g (e.map Subtype.val))
        ⟨v, hT.self_mem_sector u v⟩ +
      ((∑ i : Fin (k + 1), if 1 ≤ i.1 ∧ i.1 + 1 ≤ k then
          oddRootGenFun (T.induce (hT.sector u v)) k
            (fun x ↦ fo x.1) (fun x ↦ fe x.1) (fun e ↦ g (e.map Subtype.val))
            ⟨v, hT.self_mem_sector u v⟩ i else 0) *
        (∑ i : Fin (k + 1), if i.1 + 1 ≤ k then
          evenRootGenFun (T.induce (hT.sector v u)) k
            (fun x ↦ fo x.1) (fun x ↦ fe x.1) (fun e ↦ g (e.map Subtype.val))
            ⟨u, hT.self_mem_sector v u⟩ i else 0) +
       (∑ i : Fin (k + 1), if i.1 + 1 ≤ k then
          evenRootGenFun (T.induce (hT.sector u v)) k
            (fun x ↦ fo x.1) (fun x ↦ fe x.1) (fun e ↦ g (e.map Subtype.val))
            ⟨v, hT.self_mem_sector u v⟩ i else 0) *
        (∑ i : Fin (k + 1), if 1 ≤ i.1 ∧ i.1 + 1 ≤ k then
          oddRootGenFun (T.induce (hT.sector v u)) k
            (fun x ↦ fo x.1) (fun x ↦ fe x.1) (fun e ↦ g (e.map Subtype.val))
            ⟨u, hT.self_mem_sector v u⟩ i else 0)) * g s(u, v) := by
  classical
  set Tv := T.induce (hT.sector u v)
  set v' : hT.sector u v := ⟨v, hT.self_mem_sector u v⟩
  have hTv : Tv.IsTree := isTree_induce_sector hT v u
  have hdisj : Disjoint (hT.sector v u) (hT.sector u v) := disjoint_sector_sector hT huv
  set Fv := subgraphFinset {H : T.Subgraph |
    IsSubtreeMaxDegContaining T k {v} H ∧ 2 ≤ H.verts.ncard}
  set Fv_u := Fv.filter (fun H ↦ u ∈ H.verts)
  set Fv_nu := Fv.filter (fun H ↦ u ∉ H.verts)
  rw [bcGenFunVert_def, bcGenFunContaining_def]
  have hsplit : ∑ H ∈ Fv, bcWeight k fo fe g H =
      (∑ H ∈ Fv_nu, bcWeight k fo fe g H) + (∑ H ∈ Fv_u, bcWeight k fo fe g H) := by
    rw [← Finset.sum_filter_add_sum_filter_not Fv (fun H ↦ u ∈ H.verts), add_comm]
  have h_nu : ∑ H ∈ Fv_nu, bcWeight k fo fe g H =
      bcGenFunVert Tv k (fun x ↦ fo x.1) (fun x ↦ fe x.1) (fun e ↦ g (e.map Subtype.val)) v' := by
    rw [bcGenFunVert_def, bcGenFunContaining_def]
    refine Finset.sum_nbij'
      (fun H ↦ if h : H.verts ⊆ hT.sector u v then
        (exists_liftInduceSubgraph_eq h).choose else ⊤)
      (liftInduceSubgraph T (hT.sector u v)) ?_ ?_ ?_ ?_ ?_
    · intro H hH
      have hu_not : u ∉ H.verts := (Finset.mem_filter.mp hH).2
      have hmem := mem_subgraphFinset.mp (Finset.mem_filter.mp hH).1
      have hmem1 := (isSubtreeMaxDegContaining_def _ _ _ _).mp hmem.1
      have hH_tree : H.IsSubtree := ((isSubtreeMaxDeg_def _ _ _).mp hmem1.1).1
      have hsub : H.verts ⊆ hT.sector u v := by
        rcases subtree_sector_trichotomy hT huv hH_tree with hc | hv | hu
        · exact absurd hc.1 hu_not
        · exact hv
        · exact absurd (hu (hmem1.2 (Set.mem_singleton v)))
            (fun hv_vu ↦ Set.disjoint_left.mp hdisj hv_vu (hT.self_mem_sector u v))
      split_ifs
      set Hv := (exists_liftInduceSubgraph_eq hsub).choose
      have hHv_eq : liftInduceSubgraph T (hT.sector u v) Hv = H :=
        (exists_liftInduceSubgraph_eq hsub).choose_spec
      rw [mem_subgraphFinset]
      simp only [Set.mem_ofPred_eq, isSubtreeMaxDegContaining_def]
      refine ⟨⟨isSubtreeMaxDeg_liftInduceSubgraph_iff.mp (hHv_eq.symm ▸ hmem1.1), ?_⟩, ?_⟩
      · rw [Set.singleton_subset_iff]
        have hvH : v ∈ (liftInduceSubgraph T (hT.sector u v) Hv).verts :=
          hHv_eq.symm ▸ hmem1.2 (Set.mem_singleton v)
        exact (mem_verts_liftInduceSubgraph.mp hvH).2
      · have hcard := hmem.2
        rw [← hHv_eq, ← card_vertFinset_eq_ncard, vertFinset_liftInduceSubgraph, Finset.card_map,
          card_vertFinset_eq_ncard] at hcard
        exact hcard
    · intro Hv hHv
      have hmem := mem_subgraphFinset.mp hHv
      have hmem1 := (isSubtreeMaxDegContaining_def _ _ _ _).mp hmem.1
      set H := liftInduceSubgraph T (hT.sector u v) Hv
      have hsub : H.verts ⊆ hT.sector u v := verts_liftInduceSubgraph_subset Hv
      have hu_not : u ∉ H.verts := fun hu ↦
        Set.disjoint_left.mp hdisj (hT.self_mem_sector v u) (hsub hu)
      rw [Finset.mem_filter, mem_subgraphFinset]
      simp only [Set.mem_ofPred_eq, isSubtreeMaxDegContaining_def]
      refine ⟨⟨⟨isSubtreeMaxDeg_liftInduceSubgraph_iff.mpr hmem1.1, ?_⟩, ?_⟩, hu_not⟩
      · rw [Set.singleton_subset_iff]
        exact mem_verts_liftInduceSubgraph.mpr
          ⟨hT.self_mem_sector u v, hmem1.2 (Set.mem_singleton v')⟩
      · rw [← card_vertFinset_eq_ncard, vertFinset_liftInduceSubgraph, Finset.card_map,
          card_vertFinset_eq_ncard]
        exact hmem.2
    · intro H hH
      have hu_not : u ∉ H.verts := (Finset.mem_filter.mp hH).2
      have hmem := mem_subgraphFinset.mp (Finset.mem_filter.mp hH).1
      have hmem1 := (isSubtreeMaxDegContaining_def _ _ _ _).mp hmem.1
      have hH_tree : H.IsSubtree := ((isSubtreeMaxDeg_def _ _ _).mp hmem1.1).1
      have hsub : H.verts ⊆ hT.sector u v := by
        rcases subtree_sector_trichotomy hT huv hH_tree with hc | hv | hu
        · exact absurd hc.1 hu_not
        · exact hv
        · exact absurd (hu (hmem1.2 (Set.mem_singleton v)))
            (fun hv_vu ↦ Set.disjoint_left.mp hdisj hv_vu (hT.self_mem_sector u v))
      split_ifs
      exact (exists_liftInduceSubgraph_eq hsub).choose_spec
    · intro Hv _
      have hsub := verts_liftInduceSubgraph_subset Hv
      split_ifs
      exact liftInduceSubgraph_injective (exists_liftInduceSubgraph_eq hsub).choose_spec
    · intro H hH
      have hu_not : u ∉ H.verts := (Finset.mem_filter.mp hH).2
      have hmem := mem_subgraphFinset.mp (Finset.mem_filter.mp hH).1
      have hmem1 := (isSubtreeMaxDegContaining_def _ _ _ _).mp hmem.1
      have hH_tree : H.IsSubtree := ((isSubtreeMaxDeg_def _ _ _).mp hmem1.1).1
      have hsub : H.verts ⊆ hT.sector u v := by
        rcases subtree_sector_trichotomy hT huv hH_tree with hc | hv | hu
        · exact absurd hc.1 hu_not
        · exact hv
        · exact absurd (hu (hmem1.2 (Set.mem_singleton v)))
            (fun hv_vu ↦ Set.disjoint_left.mp hdisj hv_vu (hT.self_mem_sector u v))
      split_ifs
      set Hv := (exists_liftInduceSubgraph_eq hsub).choose
      have hHv_eq : liftInduceSubgraph T (hT.sector u v) Hv = H :=
        (exists_liftInduceSubgraph_eq hsub).choose_spec
      have hHv_ne : Hv.verts.Nonempty :=
        ((isSubtreeMaxDeg_def _ _ _).mp
          (isSubtreeMaxDeg_liftInduceSubgraph_iff.mp (hHv_eq.symm ▸ hmem1.1))).1.nonempty_verts
      conv_lhs => rw [← hHv_eq]
      exact bcWeight_liftInduceSubgraph hT hTv k fo fe g hHv_ne
  have hFv_u_eq : Fv_u =
      subgraphFinset {H : T.Subgraph | IsSubtreeMaxDeg T k H ∧ u ∈ H.verts ∧ v ∈ H.verts} := by
    ext H
    simp only [Fv_u, Fv, Finset.mem_filter, mem_subgraphFinset, Set.mem_ofPred_eq,
      isSubtreeMaxDegContaining_def, Set.singleton_subset_iff]
    constructor
    · rintro ⟨⟨⟨h1, hv⟩, _⟩, hu⟩; exact ⟨h1, hu, hv⟩
    · rintro ⟨h1, hu, hv⟩
      have hnt : ({u, v} : Set V).Nontrivial := ⟨u, by simp, v, by simp, T.ne_of_adj huv⟩
      have hsub : ({u, v} : Set V) ⊆ H.verts := by
        rintro x (rfl | rfl)
        · exact hu
        · exact hv
      exact ⟨⟨⟨h1, hv⟩, two_le_ncard_of_subset hnt hsub⟩, hu⟩
  rw [hsplit, h_nu, hFv_u_eq, sum_cross_subtrees hT huv k fo fe g]

/-- Initial-weight specialization of Theorem 5.4 (`\label{theorem:bcnumcontainvertextheor}`):
on `(1, 0, ..., 0; y, 0, ..., 0)`, `bcGenFunLitVert` satisfies the same edge-splitting identity.
-/
theorem bcGenFunLitVert_edge_split_init {V : Type*} {T : SimpleGraph V} [Finite V]
    (hT : T.IsTree) {u v : V} (huv : T.Adj u v) (k : ℕ)
    (y : R) (g : Sym2 V → R) :
    bcGenFunLitVert T k (fun _ ↦ initVec k 1) (fun _ ↦ initVec k y) g v =
      bcGenFunLitVert (T.induce (hT.sector u v)) k
        (fun _ ↦ initVec k 1) (fun _ ↦ initVec k y) (fun e ↦ g (e.map Subtype.val))
        ⟨v, hT.self_mem_sector u v⟩ +
      ((∑ i : Fin (k + 1), if 1 ≤ i.1 ∧ i.1 + 1 ≤ k then
          oddRootGenFun (T.induce (hT.sector u v)) k
            (fun _ ↦ initVec k 1) (fun _ ↦ initVec k y) (fun e ↦ g (e.map Subtype.val))
            ⟨v, hT.self_mem_sector u v⟩ i else 0) *
        (∑ i : Fin (k + 1), if i.1 + 1 ≤ k then
          evenRootGenFun (T.induce (hT.sector v u)) k
            (fun _ ↦ initVec k 1) (fun _ ↦ initVec k y) (fun e ↦ g (e.map Subtype.val))
            ⟨u, hT.self_mem_sector v u⟩ i else 0) +
       (∑ i : Fin (k + 1), if i.1 + 1 ≤ k then
          evenRootGenFun (T.induce (hT.sector u v)) k
            (fun _ ↦ initVec k 1) (fun _ ↦ initVec k y) (fun e ↦ g (e.map Subtype.val))
            ⟨v, hT.self_mem_sector u v⟩ i else 0) *
        (∑ i : Fin (k + 1), if 1 ≤ i.1 ∧ i.1 + 1 ≤ k then
          oddRootGenFun (T.induce (hT.sector v u)) k
            (fun _ ↦ initVec k 1) (fun _ ↦ initVec k y) (fun e ↦ g (e.map Subtype.val))
            ⟨u, hT.self_mem_sector v u⟩ i else 0)) * g s(u, v) := by
  have hTv : (T.induce (hT.sector u v)).IsTree := isTree_induce_sector hT v u
  rw [bcGenFunLitVert_def, bcGenFunLitVert_def,
    ← bcGenFunContaining_init_eq_lit hT, ← bcGenFunContaining_init_eq_lit hTv,
    ← bcGenFunVert_def, ← bcGenFunVert_def]
  exact bcGenFunVert_edge_split hT huv k (fun _ ↦ initVec k 1) (fun _ ↦ initVec k y) g

end EdgeSplitTheorems


end Papers.arxiv_2110_03307
