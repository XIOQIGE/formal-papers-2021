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

import Mathlib.Data.Finset.Card

/-!
# Leaf Contraction for BC-Subtree Generating Functions

Leaf-contraction invariance for BC-subtree generating functions of trees with maximum degree at
most `k`, covering BC-subtrees containing any nontrivial vertex subset `V_S` not containing the
contracted leaf `u`, and specializing to two fixed vertices `v_i, v_j ≠ u`.

## Main declarations

- `bcGenFunContaining_leaf_contraction`: leaf contraction preserves `bcGenFunContaining` for any
  nontrivial vertex subset `V_S` avoiding the contracted leaf `u`.
- `bcGenFunTwoVerts_leaf_contraction`: specialization to two distinct vertices `v_i, v_j ≠ u`.

## Source correspondence

Formalizes Theorem 5.2 (`theorem:bcnumcontainfixedtwovertextheor`, L830–835) of
`ESandBCsdegk.tex` (`arXiv:2110.03307v1`).

## Formalization notes

See `Papers/arxiv-2110.03307/README.md` (`## Formalization Notes`) regarding `bcGenFunContaining`
vs `bcGenFunLitContaining` (L269, L274, L830–835).
-/

public section

namespace Papers.arxiv_2110_03307

open SimpleGraph

/-! ### Leaf Contraction for BC-Subtrees Containing `V_S` (Theorem 5.2) -/

section LeafContraction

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

private lemma bcWeight_congr_weights [Finite V] (hT : T.IsTree) (k : ℕ)
    {fo₁ fe₁ fo₂ fe₂ : V → Fin (k + 1) → R} (g : Sym2 V → R) {H : T.Subgraph}
    (hH : H.verts.Nonempty) (hfo : ∀ w ∈ H.verts, fo₁ w = fo₂ w)
    (hfe : ∀ w ∈ H.verts, fe₁ w = fe₂ w) :
    bcWeight k fo₁ fe₁ g H = bcWeight k fo₂ fe₂ g H := by
  have ⟨r, _⟩ := hH
  rw [bcWeight_eq_add_bcHalfTerm hT k fo₁ fe₁ g hH r,
    bcWeight_eq_add_bcHalfTerm hT k fo₂ fe₂ g hH r]
  have hhalf : ∀ p : V → Prop, bcHalfWeight k fo₁ fe₁ H p = bcHalfWeight k fo₂ fe₂ H p := by
    intro p
    rw [bcHalfWeight_def, bcHalfWeight_def]
    refine Finset.prod_congr rfl fun w hw ↦ ?_
    have hwH : w ∈ H.verts := mem_vertFinset.mp hw
    classical
    by_cases hp : p w
    · rw [bcVertFactor_pos _ _ _ _ hp, bcVertFactor_pos _ _ _ _ hp,
        sumLe_def, sumLe_def]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs
      · rw [hfe w hwH]
      · rfl
    · by_cases hd : subgraphDegree H w = 1
      · rw [hd, bcVertFactor_neg_leaf _ _ _ hp, bcVertFactor_neg_leaf _ _ _ hp,
          sumPosLe_def, sumPosLe_def]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        split_ifs
        · rw [hfo w hwH]
        · rfl
      · rw [bcVertFactor_neg_nonleaf _ _ _ hp hd, bcVertFactor_neg_nonleaf _ _ _ hp hd,
          sumLe_def, sumLe_def]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        split_ifs
        · rw [hfo w hwH]
        · rfl
  simp only [bcHalfTerm, hhalf]

private lemma one_le_subgraphDegree_of_two_le_ncard [Finite V] {H : T.Subgraph}
    (hH : H.IsSubtree) (hcard : 2 ≤ H.verts.ncard) {v : V} (hv : v ∈ H.verts) :
    1 ≤ subgraphDegree H v := by
  have hnt : H.verts.Nontrivial := Set.one_lt_ncard_iff_nontrivial.mp (by omega)
  obtain ⟨w, hw, hwv⟩ := hnt.exists_ne v
  obtain ⟨p, _⟩ := hH.isTree.connected.exists_isPath ⟨v, hv⟩ ⟨w, hw⟩
  cases p with
  | nil => exact absurd rfl hwv
  | @cons _ x _ hadj _ =>
    have hne : (H.neighborSet v).Nonempty := ⟨x.1, hadj⟩
    have hpos : 0 < (H.neighborSet v).ncard := (Set.ncard_pos (Set.toFinite _)).mpr hne
    rw [subgraphDegree_def]
    omega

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

private lemma bcVertFactor_contract_step {k : ℕ} (fo fe : V → Fin (k + 1) → R)
    (g : Sym2 V → R) (u v : V) {d : ℕ} (hd1 : 1 ≤ d) {ev : Prop} :
    bcVertFactor fo fe v d ev +
      bcVertFactor fo fe v (d + 1) ev *
        (g s(u, v) * (let _ := Classical.propDecidable ev;
          if ev then sumPosLe (fo u) 1 else sumLe (fe u) 1)) =
    let _ := Classical.propDecidable ev
    if ev then sumLe (contractStep (fe v) (g s(u, v) * sumPosLe (fo u) 1)) d
    else if d = 1 then sumPosLe (contractStep (fo v) (g s(u, v) * sumLe (fe u) 1)) 1
    else sumLe (contractStep (fo v) (g s(u, v) * sumLe (fe u) 1)) d := by
  classical
  by_cases hev : ev
  · rw [bcVertFactor_pos _ _ _ _ hev, bcVertFactor_pos _ _ _ _ hev]
    simp only [hev, ↓reduceIte]
    rw [← sumLe_contractStep]
  · have hd_succ : d + 1 ≠ 1 := by omega
    rw [bcVertFactor_neg_nonleaf _ _ _ hev hd_succ]
    by_cases hd : d = 1
    · subst hd
      rw [bcVertFactor_neg_leaf _ _ _ hev]
      simp only [hev, ↓reduceIte]
      rw [← sumPosLe_contractStep]
    · rw [bcVertFactor_neg_nonleaf _ _ _ hev hd]
      simp only [hev, hd, ↓reduceIte]
      rw [← sumLe_contractStep]

private lemma bcVertFactor_succ_eq_zero_of_le {k : ℕ} (fo fe : V → Fin (k + 1) → R)
    (v : V) (hk : 1 ≤ k) (ev : Prop) :
    bcVertFactor fo fe v (k + 1) ev = 0 := by
  classical
  by_cases hev : ev
  · rw [bcVertFactor_pos _ _ _ _ hev, sumLe_of_lt _ (Nat.lt_succ_self k)]
  · have hne : k + 1 ≠ 1 := by omega
    rw [bcVertFactor_neg_nonleaf _ _ _ hev hne, sumLe_of_lt _ (Nat.lt_succ_self k)]

private lemma bcVertFactor_congr_fun {V₁ V₂ : Type*} {k : ℕ}
    {fo₁ fe₁ : V₁ → Fin (k + 1) → R} {fo₂ fe₂ : V₂ → Fin (k + 1) → R}
    {u₁ : V₁} {u₂ : V₂} {d₁ d₂ : ℕ} {p₁ p₂ : Prop}
    (hfo : fo₁ u₁ = fo₂ u₂) (hfe : fe₁ u₁ = fe₂ u₂) (hd : d₁ = d₂) (hp : p₁ ↔ p₂) :
    bcVertFactor fo₁ fe₁ u₁ d₁ p₁ = bcVertFactor fo₂ fe₂ u₂ d₂ p₂ := by
  subst hd
  rw [bcVertFactor_congr _ _ _ _ hp]
  by_cases h : p₂
  · rw [bcVertFactor_pos _ _ _ _ h, bcVertFactor_pos _ _ _ _ h, hfe]
  · by_cases hd1 : d₁ = 1
    · subst hd1
      rw [bcVertFactor_neg_leaf _ _ _ h, bcVertFactor_neg_leaf _ _ _ h, hfo]
    · rw [bcVertFactor_neg_nonleaf _ _ _ h hd1, bcVertFactor_neg_nonleaf _ _ _ h hd1, hfo]

private lemma bcHalfTerm_attachLeaf_add [Finite V] {u v : V}
    (huv : T.Adj u v) (k : ℕ) (fo fe : V → Fin (k + 1) → R) (g : Sym2 V → R)
    [DecidableEq V] (H' : (T.induce ({u}ᶜ : Set V)).Subgraph) (hH' : H'.IsSubtree)
    (hv' : ⟨v, (T.ne_of_adj huv).symm⟩ ∈ H'.verts) (hcard' : 2 ≤ H'.verts.ncard)
    {isEven : V → Prop} {isEven' : ({u}ᶜ : Set V) → Prop}
    (hflip : isEven u ↔ ¬ isEven v) (hagree : ∀ w : ({u}ᶜ : Set V), isEven w.1 ↔ isEven' w) :
    let H := liftInduceSubgraph T ({u}ᶜ : Set V) H'
    bcHalfTerm k fo fe g H isEven +
      bcHalfTerm k fo fe g (attachLeaf T u v huv H) isEven =
      bcHalfTerm k (bcContractOdd fo fe g u v) (bcContractEven fo fe g u v)
        (fun e ↦ g (e.map Subtype.val)) H' isEven' := by
  classical
  dsimp only
  set hvu : v ≠ u := (T.ne_of_adj huv).symm
  set v' : ({u}ᶜ : Set V) := ⟨v, hvu⟩
  set H := liftInduceSubgraph T ({u}ᶜ : Set V) H'
  set Ha := attachLeaf T u v huv H
  have hH_tree : H.IsSubtree := liftInduceSubgraph_isSubtree_iff.mpr hH'
  have hv : v ∈ H.verts := mem_verts_liftInduceSubgraph.mpr ⟨hvu, hv'⟩
  have huH : u ∉ H.verts := fun h ↦ (verts_liftInduceSubgraph_subset H' h) rfl
  have hcard : 2 ≤ H.verts.ncard := by
    rw [← card_vertFinset_eq_ncard, vertFinset_liftInduceSubgraph, Finset.card_map,
      card_vertFinset_eq_ncard]
    exact hcard'
  have hd1 : 1 ≤ subgraphDegree H v := one_le_subgraphDegree_of_two_le_ncard hH_tree hcard hv
  have hv_mem : v ∈ vertFinset H := mem_vertFinset.mpr hv
  have hu_not_mem : u ∉ vertFinset H := fun h ↦ huH (mem_vertFinset.mp h)
  have hu_not_erase : u ∉ (vertFinset H).erase v := fun h ↦
    hu_not_mem (Finset.mem_of_mem_erase h)
  have hedge_not : s(u, v) ∉ edgeFinset H := by
    rw [mem_edgeFinset]
    exact attachLeaf_edge_notMem huH
  have herase_map :
      (vertFinset H).erase v =
        ((vertFinset H').erase v').map ⟨Subtype.val, Subtype.val_injective⟩ := by
    ext x
    dsimp only [H]
    simp only [Finset.mem_erase, mem_vertFinset, mem_verts_liftInduceSubgraph, Finset.mem_map,
      Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨hxv, hxu, hxH'⟩
      exact ⟨⟨x, hxu⟩, ⟨fun h ↦ hxv (congrArg Subtype.val h), hxH'⟩, rfl⟩
    · rintro ⟨⟨y, hyu⟩, ⟨hyv, hyH'⟩, rfl⟩
      exact ⟨fun h ↦ hyv (Subtype.ext h), hyu, hyH'⟩
  set restVert : R := ∏ w ∈ (vertFinset H).erase v,
    bcVertFactor fo fe w (subgraphDegree H w) (isEven w)
  set restEdge : R := ∏ e ∈ edgeFinset H, g e
  have hH_term : bcHalfTerm k fo fe g H isEven =
      bcVertFactor fo fe v (subgraphDegree H v) (isEven v) * (restVert * restEdge) := by
    rw [bcHalfTerm, bcHalfWeight_def, ← Finset.insert_erase hv_mem,
      Finset.prod_insert (Finset.notMem_erase v _), mul_assoc]
  have hHa_vert : bcHalfWeight k fo fe Ha isEven =
      bcVertFactor fo fe u 1 (isEven u) *
        (bcVertFactor fo fe v (subgraphDegree H v + 1) (isEven v) * restVert) := by
    rw [bcHalfWeight_def, vertFinset_attachLeaf huv hv, ← Finset.insert_erase hv_mem,
      Finset.prod_insert (by simp [hvu.symm, huH]),
      Finset.prod_insert (Finset.notMem_erase v _),
      attachLeaf_subgraphDegree_leaf huv huH, attachLeaf_subgraphDegree_base huv huH]
    congr 2
    refine Finset.prod_congr rfl fun w hw ↦ ?_
    have hwv : w ≠ v := (Finset.mem_erase.mp hw).1
    have hwu : w ≠ u := fun h ↦ hu_not_erase (h ▸ hw)
    rw [attachLeaf_subgraphDegree_other huv hwu hwv]
  have hHa_term : bcHalfTerm k fo fe g Ha isEven =
      (bcVertFactor fo fe v (subgraphDegree H v + 1) (isEven v) *
        (g s(u, v) * (if isEven v then sumPosLe (fo u) 1 else sumLe (fe u) 1))) *
        (restVert * restEdge) := by
    rw [bcHalfTerm, hHa_vert, edgeFinset_attachLeaf huv H, Finset.prod_insert hedge_not]
    have hu_fac : bcVertFactor fo fe u 1 (isEven u) =
        if isEven v then sumPosLe (fo u) 1 else sumLe (fe u) 1 := by
      by_cases hev : isEven v
      · have hnu : ¬ isEven u := fun h ↦ (hflip.mp h) hev
        simp [hev, bcVertFactor_neg_leaf _ _ _ hnu]
      · have hu_ev : isEven u := hflip.mpr hev
        simp [hev, bcVertFactor_pos _ _ _ _ hu_ev]
    rw [hu_fac]
    ring
  have hv'_mem : v' ∈ vertFinset H' := mem_vertFinset.mpr hv'
  have hH'_term : bcHalfTerm k (bcContractOdd fo fe g u v) (bcContractEven fo fe g u v)
      (fun e ↦ g (e.map Subtype.val)) H' isEven' =
      (if isEven v then sumLe (contractStep (fe v) (g s(u, v) * sumPosLe (fo u) 1))
          (subgraphDegree H v)
        else if subgraphDegree H v = 1 then
          sumPosLe (contractStep (fo v) (g s(u, v) * sumLe (fe u) 1)) 1
        else sumLe (contractStep (fo v) (g s(u, v) * sumLe (fe u) 1)) (subgraphDegree H v)) *
        (restVert * restEdge) := by
    rw [bcHalfTerm, bcHalfWeight_def, ← Finset.insert_erase hv'_mem,
      Finset.prod_insert (Finset.notMem_erase v' _), mul_assoc]
    congr 1
    · have hdeg : subgraphDegree H' v' = subgraphDegree H v :=
        (liftInduceSubgraph_subgraphDegree H' v').symm
      rw [hdeg, bcVertFactor_congr _ _ _ _ (hagree v').symm]
      dsimp only [v']
      by_cases hev : isEven v
      · rw [bcVertFactor_pos _ _ _ _ hev, bcContractEven_self _ _ _ hvu]
        simp only [hev, ↓reduceIte]
      · by_cases hd : subgraphDegree H v = 1
        · rw [hd, bcVertFactor_neg_leaf _ _ _ hev, bcContractOdd_self _ _ _ hvu]
          simp only [hev, ↓reduceIte]
        · rw [bcVertFactor_neg_nonleaf _ _ _ hev hd, bcContractOdd_self _ _ _ hvu]
          simp only [hev, hd, ↓reduceIte]
    · congr 1
      · change (∏ w ∈ (vertFinset H').erase v', bcVertFactor (bcContractOdd fo fe g u v)
            (bcContractEven fo fe g u v) w (subgraphDegree H' w) (isEven' w)) = restVert
        have hrest_eq : restVert = ∏ w ∈ (vertFinset H').erase v',
            bcVertFactor fo fe w.1 (subgraphDegree H w.1) (isEven w.1) := by
          dsimp only [restVert]
          rw [herase_map, Finset.prod_map]
          rfl
        rw [hrest_eq]
        refine Finset.prod_congr rfl fun w hw ↦ ?_
        have hwv : w.1 ≠ v := fun h ↦ (Finset.mem_erase.mp hw).1 (Subtype.ext h)
        exact bcVertFactor_congr_fun (bcContractOdd_ne _ _ _ w hwv)
          (bcContractEven_ne _ _ _ w hwv) (liftInduceSubgraph_subgraphDegree H' w).symm
          (hagree w).symm
      · dsimp only [restEdge]
        rw [edgeFinset_liftInduceSubgraph, Finset.prod_map]
        rfl
  rw [hH_term, hHa_term, hH'_term, ← add_mul]
  congr 1
  exact bcVertFactor_contract_step fo fe g u v hd1

private lemma bcWeight_attachLeaf_add [Finite V] (hT : T.IsTree) {u v : V}
    (hu : T.IsLeaf u) (huv : T.Adj u v) (k : ℕ) (fo fe : V → Fin (k + 1) → R)
    (g : Sym2 V → R) [DecidableEq V] (H' : (T.induce ({u}ᶜ : Set V)).Subgraph)
    (hH' : IsSubtreeMaxDeg (T.induce ({u}ᶜ : Set V)) k H')
    (hv' : ⟨v, (T.ne_of_adj huv).symm⟩ ∈ H'.verts) (hcard' : 2 ≤ H'.verts.ncard)
    (r' : ({u}ᶜ : Set V)) :
    let H := liftInduceSubgraph T ({u}ᶜ : Set V) H'
    bcWeight k fo fe g H +
      (if subgraphDegree H v < k then bcWeight k fo fe g (attachLeaf T u v huv H) else 0) =
      bcWeight k (bcContractOdd fo fe g u v) (bcContractEven fo fe g u v)
        (fun e ↦ g (e.map Subtype.val)) H' := by
  dsimp only
  set hvu : v ≠ u := (T.ne_of_adj huv).symm
  set H := liftInduceSubgraph T ({u}ᶜ : Set V) H'
  set Ha := attachLeaf T u v huv H
  have hT' : (T.induce ({u}ᶜ : Set V)).IsTree := isTree_induce_compl_singleton hT hu
  have hH : IsSubtreeMaxDeg T k H := isSubtreeMaxDeg_liftInduceSubgraph_iff.mpr hH'
  have ⟨hH_sub, hH_deg⟩ := (isSubtreeMaxDeg_def T k H).mp hH
  have hH'_sub : H'.IsSubtree := ((isSubtreeMaxDeg_def _ _ _).mp hH').1
  have hv : v ∈ H.verts := mem_verts_liftInduceSubgraph.mpr ⟨hvu, hv'⟩
  have hcard : 2 ≤ H.verts.ncard := by
    rw [← card_vertFinset_eq_ncard, vertFinset_liftInduceSubgraph, Finset.card_map,
      card_vertFinset_eq_ncard]
    exact hcard'
  have hd1 : 1 ≤ subgraphDegree H v := one_le_subgraphDegree_of_two_le_ncard hH_sub hcard hv
  have hdk : subgraphDegree H v ≤ k := (maxDegLe_def k H).mp hH_deg v hv
  have hk1 : 1 ≤ k := by omega
  have hHa_eq :
      (if subgraphDegree H v < k then bcWeight k fo fe g Ha else 0) = bcWeight k fo fe g Ha := by
    by_cases hlt : subgraphDegree H v < k
    · simp [hlt]
    · simp only [hlt, ↓reduceIte]
      have hdeq : subgraphDegree H v = k := by omega
      have hHa_ne : Ha.verts.Nonempty :=
        ⟨v, by rw [attachLeaf_verts huv hv]; exact Set.mem_insert_of_mem u hv⟩
      have huH : u ∉ H.verts := fun h ↦ (verts_liftInduceSubgraph_subset H' h) rfl
      have hdeg_Ha : subgraphDegree Ha v = k + 1 := by
        rw [attachLeaf_subgraphDegree_base huv huH, hdeq]
      have hzero : ∀ p : V → Prop, bcHalfTerm k fo fe g Ha p = 0 := by
        intro p
        rw [bcHalfTerm, bcHalfWeight_def]
        have hv_Ha : v ∈ vertFinset Ha := mem_vertFinset.mpr
          (by rw [attachLeaf_verts huv hv]; exact Set.mem_insert_of_mem u hv)
        have hfac : bcVertFactor fo fe v (subgraphDegree Ha v) (p v) = 0 := by
          rw [hdeg_Ha, bcVertFactor_succ_eq_zero_of_le fo fe v hk1 (p v)]
        rw [Finset.prod_eq_zero hv_Ha hfac, zero_mul]
      rw [bcWeight_eq_add_bcHalfTerm hT k fo fe g hHa_ne r'.1, hzero, hzero, add_zero]
  rw [hHa_eq]
  have hflip1 : Even (T.dist r'.1 u) ↔ ¬ Even (T.dist r'.1 v) := by
    rw [even_dist_iff_of_tree hT r'.1 v u, dist_eq_one_iff_adj.mpr huv.symm]
    simp
  have hflip2 : (¬ Even (T.dist r'.1 u)) ↔ ¬ ¬ Even (T.dist r'.1 v) := not_congr hflip1
  have hagree1 : ∀ w : ({u}ᶜ : Set V),
      Even (T.dist r'.1 w.1) ↔ Even ((T.induce ({u}ᶜ : Set V)).dist r' w) := by
    intro w
    rw [dist_induce_eq_of_isTree hT hT' r' w]
  have hagree2 : ∀ w : ({u}ᶜ : Set V),
      (¬ Even (T.dist r'.1 w.1)) ↔ ¬ Even ((T.induce ({u}ᶜ : Set V)).dist r' w) :=
    fun w ↦ not_congr (hagree1 w)
  have h1 := bcHalfTerm_attachLeaf_add huv k fo fe g H' hH'_sub hv' hcard'
    (isEven := fun w ↦ Even (T.dist r'.1 w))
    (isEven' := fun w ↦ Even ((T.induce ({u}ᶜ : Set V)).dist r' w)) hflip1 hagree1
  have h2 := bcHalfTerm_attachLeaf_add huv k fo fe g H' hH'_sub hv' hcard'
    (isEven := fun w ↦ ¬ Even (T.dist r'.1 w))
    (isEven' := fun w ↦ ¬ Even ((T.induce ({u}ᶜ : Set V)).dist r' w)) hflip2 hagree2
  have hH_ne : H.verts.Nonempty := ⟨v, hv⟩
  have hHa_ne : Ha.verts.Nonempty :=
    ⟨v, by rw [attachLeaf_verts huv hv]; exact Set.mem_insert_of_mem u hv⟩
  have hH'_ne : H'.verts.Nonempty := ⟨⟨v, hvu⟩, hv'⟩
  rw [bcWeight_eq_add_bcHalfTerm hT k fo fe g hH_ne r'.1,
    bcWeight_eq_add_bcHalfTerm hT k fo fe g hHa_ne r'.1,
    bcWeight_eq_add_bcHalfTerm hT' k _ _ _ hH'_ne r']
  calc
    bcHalfTerm k fo fe g H (fun w ↦ Even (T.dist r'.1 w)) +
        bcHalfTerm k fo fe g H (fun w ↦ ¬ Even (T.dist r'.1 w)) +
        (bcHalfTerm k fo fe g Ha (fun w ↦ Even (T.dist r'.1 w)) +
          bcHalfTerm k fo fe g Ha (fun w ↦ ¬ Even (T.dist r'.1 w)))
        = (bcHalfTerm k fo fe g H (fun w ↦ Even (T.dist r'.1 w)) +
            bcHalfTerm k fo fe g Ha (fun w ↦ Even (T.dist r'.1 w))) +
          (bcHalfTerm k fo fe g H (fun w ↦ ¬ Even (T.dist r'.1 w)) +
            bcHalfTerm k fo fe g Ha (fun w ↦ ¬ Even (T.dist r'.1 w))) := by ring
    _ = _ := by rw [h1, h2]

/-- Leaf contraction preserves the BC-subtree generating function containing any nontrivial vertex
subset `V_S` not containing the contracted leaf `u`. -/
theorem bcGenFunContaining_leaf_contraction {V : Type*} {T : SimpleGraph V} [Finite V]
    (hT : T.IsTree) {u v : V} (hu : T.IsLeaf u)
    (huv : T.Adj u v) {V_S : Set V} (hVS_nt : V_S.Nontrivial) (huS : u ∉ V_S) (k : ℕ)
    (fo fe : V → Fin (k + 1) → R) (g : Sym2 V → R) [DecidableEq V] :
    bcGenFunContaining T k fo fe g V_S =
      bcGenFunContaining (T.induce ({u}ᶜ : Set V)) k
        (bcContractOdd fo fe g u v) (bcContractEven fo fe g u v)
        (fun e ↦ g (e.map Subtype.val)) {w : ({u}ᶜ : Set V) | w.1 ∈ V_S} := by
  classical
  set T' := T.induce ({u}ᶜ : Set V)
  set fo' := bcContractOdd fo fe g u v
  set fe' := bcContractEven fo fe g u v
  set g' : Sym2 ({u}ᶜ : Set V) → R := fun e ↦ g (e.map Subtype.val)
  set V_S' : Set ({u}ᶜ : Set V) := {w : ({u}ᶜ : Set V) | w.1 ∈ V_S}
  have hT' : T'.IsTree := isTree_induce_compl_singleton hT hu
  have hvu : v ≠ u := (T.ne_of_adj huv).symm
  set v' : ({u}ᶜ : Set V) := ⟨v, hvu⟩
  obtain ⟨r, hr⟩ := hVS_nt.nonempty
  have hru : r ≠ u := fun h ↦ huS (h ▸ hr)
  set r' : ({u}ᶜ : Set V) := ⟨r, hru⟩
  have hVS'_nt : V_S'.Nontrivial := by
    obtain ⟨x, hx, y, hy, hxy⟩ := hVS_nt
    refine ⟨⟨x, fun h ↦ huS (h ▸ hx)⟩, hx, ⟨y, fun h ↦ huS (h ▸ hy)⟩, hy, ?_⟩
    exact fun h ↦ hxy (congrArg Subtype.val h)
  set F := subgraphFinset {H : T.Subgraph | IsSubtreeMaxDegContaining T k V_S H ∧ 2 ≤ H.verts.ncard}
  set F' := subgraphFinset {H' : T'.Subgraph |
    IsSubtreeMaxDegContaining T' k V_S' H' ∧ 2 ≤ H'.verts.ncard}
  rw [bcGenFunContaining_def, bcGenFunContaining_def]
  change ∑ H ∈ F, bcWeight k fo fe g H = ∑ H' ∈ F', bcWeight k fo' fe' g' H'
  set F_v := F.filter (fun H ↦ v ∈ H.verts)
  set F_nv := F.filter (fun H ↦ v ∉ H.verts)
  set F_vu := F_v.filter (fun H ↦ u ∈ H.verts)
  set F_vnu := F_v.filter (fun H ↦ u ∉ H.verts)
  set F_vnu_lt := F_vnu.filter (fun H ↦ subgraphDegree H v < k)
  set F'_v := F'.filter (fun H' ↦ v' ∈ H'.verts)
  set F'_nv := F'.filter (fun H' ↦ v' ∉ H'.verts)
  have hsplit_F : ∑ H ∈ F, bcWeight k fo fe g H =
      (∑ H ∈ F_vnu, bcWeight k fo fe g H) + (∑ H ∈ F_vu, bcWeight k fo fe g H) +
        (∑ H ∈ F_nv, bcWeight k fo fe g H) := by
    rw [← Finset.sum_filter_add_sum_filter_not F (fun H ↦ v ∈ H.verts),
      ← Finset.sum_filter_add_sum_filter_not F_v (fun H ↦ u ∈ H.verts), add_comm (∑ H ∈ F_vu, _)]
  have hsplit_F' : ∑ H' ∈ F', bcWeight k fo' fe' g' H' =
      (∑ H' ∈ F'_v, bcWeight k fo' fe' g' H') + (∑ H' ∈ F'_nv, bcWeight k fo' fe' g' H') := by
    rw [← Finset.sum_filter_add_sum_filter_not F' (fun H' ↦ v' ∈ H'.verts)]
  have h_nv : ∑ H ∈ F_nv, bcWeight k fo fe g H = ∑ H' ∈ F'_nv, bcWeight k fo' fe' g' H' := by
    symm
    have hsub_nv : ∀ H ∈ F_nv, H.verts ⊆ ({u}ᶜ : Set V) := by
      intro H hH
      rw [Finset.mem_filter, mem_subgraphFinset, Set.mem_ofPred_eq] at hH
      rcases hH with ⟨⟨hH_sub, hH_card⟩, hv_not⟩
      have hH_tree : H.IsSubtree :=
        ((isSubtreeMaxDeg_def T k H).mp ((isSubtreeMaxDegContaining_def T k V_S H).mp hH_sub).1).1
      intro x hx hxu
      have hx_eq : x = u := hxu
      subst hx_eq
      have hsing := eq_singletonSubgraph_of_leaf_not_neighbor hT hu huv hH_tree hx hv_not
      rw [hsing, singletonSubgraph_verts, Set.ncard_singleton] at hH_card
      omega
    refine Finset.sum_nbij' (liftInduceSubgraph T ({u}ᶜ : Set V))
      (fun H ↦ if h : H ∈ F_nv then (exists_liftInduceSubgraph_eq (hsub_nv H h)).choose else ⊥)
      ?_ ?_ ?_ ?_ ?_
    · intro H' hH'
      rw [Finset.mem_filter, mem_subgraphFinset, Set.mem_ofPred_eq] at hH'
      rcases hH' with ⟨⟨hH'_sub, hH'_card⟩, hv'_not⟩
      obtain ⟨hH'_deg, hH'_VS⟩ := (isSubtreeMaxDegContaining_def T' k V_S' H').mp hH'_sub
      set H := liftInduceSubgraph T ({u}ᶜ : Set V) H'
      rw [Finset.mem_filter, mem_subgraphFinset, Set.mem_ofPred_eq]
      refine ⟨⟨(isSubtreeMaxDegContaining_def T k V_S H).mpr
        ⟨isSubtreeMaxDeg_liftInduceSubgraph_iff.mpr hH'_deg, ?_⟩, ?_⟩, ?_⟩
      · intro x hx
        have hxu : x ≠ u := fun h ↦ huS (h ▸ hx)
        exact mem_verts_liftInduceSubgraph.mpr ⟨hxu, hH'_VS hx⟩
      · rw [← card_vertFinset_eq_ncard, vertFinset_liftInduceSubgraph, Finset.card_map,
          card_vertFinset_eq_ncard]
        exact hH'_card
      · intro hv
        obtain ⟨_, hvH'⟩ := mem_verts_liftInduceSubgraph.mp hv
        exact hv'_not hvH'
    · intro H hH
      have hH_orig := hH
      rw [Finset.mem_filter, mem_subgraphFinset, Set.mem_ofPred_eq] at hH
      rcases hH with ⟨⟨hH_sub, hH_card⟩, hv_not⟩
      obtain ⟨hH_deg, hH_VS⟩ := (isSubtreeMaxDegContaining_def T k V_S H).mp hH_sub
      simp only [hH_orig, ↓reduceDIte]
      set H' := (exists_liftInduceSubgraph_eq (hsub_nv H hH_orig)).choose
      have hH'_eq : liftInduceSubgraph T ({u}ᶜ : Set V) H' = H :=
        (exists_liftInduceSubgraph_eq (hsub_nv H hH_orig)).choose_spec
      rw [Finset.mem_filter, mem_subgraphFinset, Set.mem_ofPred_eq]
      refine ⟨⟨(isSubtreeMaxDegContaining_def T' k V_S' H').mpr
        ⟨isSubtreeMaxDeg_liftInduceSubgraph_iff.mp (hH'_eq.symm ▸ hH_deg), ?_⟩, ?_⟩, ?_⟩
      · intro x hx
        have hxH : x.1 ∈ (liftInduceSubgraph T ({u}ᶜ : Set V) H').verts :=
          hH'_eq.symm ▸ hH_VS hx
        exact (mem_verts_liftInduceSubgraph.mp hxH).2
      · rw [← hH'_eq, ← card_vertFinset_eq_ncard, vertFinset_liftInduceSubgraph, Finset.card_map,
          card_vertFinset_eq_ncard] at hH_card
        exact hH_card
      · intro hv'
        apply hv_not
        rw [← hH'_eq]
        exact mem_verts_liftInduceSubgraph.mpr ⟨hvu, hv'⟩
    · intro H' _
      have hlift_mem : liftInduceSubgraph T ({u}ᶜ : Set V) H' ∈ F_nv := by
        rename_i hH'
        rw [Finset.mem_filter, mem_subgraphFinset, Set.mem_ofPred_eq] at hH' ⊢
        rcases hH' with ⟨⟨hH'_sub, hH'_card⟩, hv'_not⟩
        obtain ⟨hH'_deg, hH'_VS⟩ := (isSubtreeMaxDegContaining_def T' k V_S' H').mp hH'_sub
        refine ⟨⟨(isSubtreeMaxDegContaining_def T k V_S _).mpr
          ⟨isSubtreeMaxDeg_liftInduceSubgraph_iff.mpr hH'_deg, fun x hx ↦
            mem_verts_liftInduceSubgraph.mpr ⟨fun h ↦ huS (h ▸ hx), hH'_VS hx⟩⟩, ?_⟩, ?_⟩
        · rw [← card_vertFinset_eq_ncard, vertFinset_liftInduceSubgraph, Finset.card_map,
            card_vertFinset_eq_ncard]
          exact hH'_card
        · intro hv
          exact hv'_not (mem_verts_liftInduceSubgraph.mp hv).2
      simp only [hlift_mem, ↓reduceDIte]
      exact liftInduceSubgraph_injective
        (exists_liftInduceSubgraph_eq (hsub_nv _ hlift_mem)).choose_spec
    · intro H hH
      simp only [hH, ↓reduceDIte]
      exact (exists_liftInduceSubgraph_eq (hsub_nv H hH)).choose_spec
    · intro H' hH'
      rw [Finset.mem_filter, mem_subgraphFinset, Set.mem_ofPred_eq] at hH'
      rcases hH' with ⟨⟨hH'_sub, _⟩, hv'_not⟩
      have hH'_VS := ((isSubtreeMaxDegContaining_def T' k V_S' H').mp hH'_sub).2
      have hH'_ne : H'.verts.Nonempty := ⟨⟨r, hru⟩, hH'_VS hr⟩
      dsimp only [fo', fe']
      rw [bcWeight_liftInduceSubgraph hT hT' k fo fe g hH'_ne]
      refine bcWeight_congr_weights hT' k g' hH'_ne ?_ ?_
      · intro w hw
        have hwv : w.1 ≠ v := fun h ↦ hv'_not (by convert hw using 1; exact Subtype.ext h.symm)
        exact bcContractOdd_ne fo fe g w hwv
      · intro w hw
        have hwv : w.1 ≠ v := fun h ↦ hv'_not (by convert hw using 1; exact Subtype.ext h.symm)
        exact bcContractEven_ne fo fe g w hwv
  have h_vu : ∑ H ∈ F_vu, bcWeight k fo fe g H =
      ∑ H ∈ F_vnu_lt, bcWeight k fo fe g (attachLeaf T u v huv H) := by
    symm
    refine Finset.sum_nbij' (attachLeaf T u v huv) (fun H ↦ H.deleteVerts {u}) ?_ ?_ ?_ ?_ ?_
    · intro H hH
      rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_filter, mem_subgraphFinset,
        Set.mem_ofPred_eq] at hH
      rcases hH with ⟨⟨⟨⟨hH_sub, hH_card⟩, hv_in⟩, hu_not⟩, hlt⟩
      obtain ⟨hH_deg, hH_VS⟩ := (isSubtreeMaxDegContaining_def T k V_S H).mp hH_sub
      obtain ⟨hH_tree, hH_max⟩ := (isSubtreeMaxDeg_def T k H).mp hH_deg
      have hd1 : 1 ≤ subgraphDegree H v :=
        one_le_subgraphDegree_of_two_le_ncard hH_tree hH_card hv_in
      rw [Finset.mem_filter, Finset.mem_filter, mem_subgraphFinset, Set.mem_ofPred_eq]
      refine ⟨⟨⟨(isSubtreeMaxDegContaining_def T k V_S _).mpr
        ⟨(isSubtreeMaxDeg_def T k _).mpr ⟨attachLeaf_isSubtree hT huv hH_tree hv_in, ?_⟩, ?_⟩,
        ?_⟩, ?_⟩, ?_⟩
      · rw [maxDegLe_def]
        intro w hw
        rw [attachLeaf_verts huv hv_in, Set.mem_insert_iff] at hw
        rcases hw with rfl | hw
        · rw [attachLeaf_subgraphDegree_leaf huv hu_not]
          omega
        · by_cases hwv : w = v
          · subst hwv
            rw [attachLeaf_subgraphDegree_base huv hu_not]
            omega
          · have hwu : w ≠ u := fun h ↦ hu_not (h ▸ hw)
            rw [attachLeaf_subgraphDegree_other huv hwu hwv]
            exact (maxDegLe_def k H).mp hH_max w hw
      · rw [attachLeaf_verts huv hv_in]
        exact Set.Subset.trans hH_VS (Set.subset_insert u H.verts)
      · rw [attachLeaf_verts huv hv_in]
        exact two_le_ncard_of_subset hVS_nt (Set.Subset.trans hH_VS (Set.subset_insert u H.verts))
      · rw [attachLeaf_verts huv hv_in]
        exact Set.mem_insert_of_mem u hv_in
      · rw [attachLeaf_verts huv hv_in]
        exact Set.mem_insert u H.verts
    · intro H hH
      rw [Finset.mem_filter, Finset.mem_filter, mem_subgraphFinset, Set.mem_ofPred_eq] at hH
      rcases hH with ⟨⟨⟨hH_sub, _⟩, hv_in⟩, hu_in⟩
      obtain ⟨hH_deg, hH_VS⟩ := (isSubtreeMaxDegContaining_def T k V_S H).mp hH_sub
      obtain ⟨hH_tree, hH_max⟩ := (isSubtreeMaxDeg_def T k H).mp hH_deg
      have hdel := attachLeaf_deleteVerts_eq hT hu huv hH_tree hu_in hv_in
      set Hd := H.deleteVerts {u}
      have hu_not_d : u ∉ Hd.verts := fun h ↦ h.2 rfl
      have hv_in_d : v ∈ Hd.verts := ⟨hv_in, hvu⟩
      have hsub_d : V_S ⊆ Hd.verts := fun x hx ↦ ⟨hH_VS hx, fun h ↦ huS (h ▸ hx)⟩
      have hdeg_v : subgraphDegree Hd v + 1 = subgraphDegree H v := by
        rw [← attachLeaf_subgraphDegree_base huv hu_not_d, hdel.2]
      have hv_max : subgraphDegree H v ≤ k := (maxDegLe_def k H).mp hH_max v hv_in
      rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_filter, mem_subgraphFinset,
        Set.mem_ofPred_eq]
      refine ⟨⟨⟨⟨(isSubtreeMaxDegContaining_def T k V_S Hd).mpr
        ⟨(isSubtreeMaxDeg_def T k Hd).mpr ⟨hdel.1, ?_⟩, hsub_d⟩,
        two_le_ncard_of_subset hVS_nt hsub_d⟩, hv_in_d⟩, hu_not_d⟩, ?_⟩
      · rw [maxDegLe_def]
        intro w hw
        by_cases hwv : w = v
        · subst hwv
          omega
        · have hwu : w ≠ u := fun h ↦ hu_not_d (h ▸ hw)
          have hdeg_w : subgraphDegree Hd w = subgraphDegree H w := by
            rw [← attachLeaf_subgraphDegree_other huv hwu hwv, hdel.2]
          rw [hdeg_w]
          exact (maxDegLe_def k H).mp hH_max w hw.1
      · omega
    · intro H hH
      rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_filter, mem_subgraphFinset,
        Set.mem_ofPred_eq] at hH
      rcases hH with ⟨⟨⟨_, hv_in⟩, hu_not⟩, _⟩
      ext x y
      · simp only [Subgraph.deleteVerts_verts, attachLeaf_verts huv hv_in, Set.mem_sdiff,
          Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · rintro ⟨rfl | hx, hxu⟩
          · exact absurd rfl hxu
          · exact hx
        · intro hx
          exact ⟨Or.inr hx, fun h ↦ hu_not (h ▸ hx)⟩
      · simp only [Subgraph.deleteVerts_adj, Set.mem_singleton_iff, attachLeaf_def,
          Subgraph.sup_adj, subgraphOfAdj_adj, Subgraph.verts_sup, subgraphOfAdj_verts,
          Set.mem_union, Set.mem_insert_iff, Sym2.eq_iff]
        constructor
        · rintro ⟨_, hxu, _, hyu, hxy | ⟨⟨rfl, _⟩, _⟩ | ⟨⟨_, rfl⟩, _⟩⟩
          · exact hxy
          · exact absurd rfl hxu
          · exact absurd rfl hyu
        · intro hxy
          have hxH : x ∈ H.verts := H.edge_vert hxy
          have hyH : y ∈ H.verts := H.edge_vert hxy.symm
          exact ⟨Or.inl hxH, fun h ↦ hu_not (h ▸ hxH), Or.inl hyH, fun h ↦ hu_not (h ▸ hyH),
            Or.inl hxy⟩
    · intro H hH
      rw [Finset.mem_filter, Finset.mem_filter, mem_subgraphFinset, Set.mem_ofPred_eq] at hH
      rcases hH with ⟨⟨⟨hH_sub, _⟩, hv_in⟩, hu_in⟩
      have hH_tree : H.IsSubtree :=
        ((isSubtreeMaxDeg_def T k H).mp ((isSubtreeMaxDegContaining_def T k V_S H).mp hH_sub).1).1
      exact (attachLeaf_deleteVerts_eq hT hu huv hH_tree hu_in hv_in).2
    · intro _ _
      rfl
  have h_vnu : ∑ H' ∈ F'_v, bcWeight k fo' fe' g' H' =
      (∑ H ∈ F_vnu, bcWeight k fo fe g H) +
        (∑ H ∈ F_vnu_lt, bcWeight k fo fe g (attachLeaf T u v huv H)) := by
    have hbij : ∑ H' ∈ F'_v, bcWeight k fo' fe' g' H' =
        ∑ H ∈ F_vnu, (bcWeight k fo fe g H +
          if subgraphDegree H v < k then bcWeight k fo fe g (attachLeaf T u v huv H) else 0) := by
      have hsub_vnu : ∀ H ∈ F_vnu, H.verts ⊆ ({u}ᶜ : Set V) := by
        intro H hH
        rw [Finset.mem_filter] at hH
        have hu_not : u ∉ H.verts := hH.2
        intro x hx hxu
        exact hu_not (hxu ▸ hx)
      refine Finset.sum_nbij' (liftInduceSubgraph T ({u}ᶜ : Set V))
        (fun H ↦ if h : H ∈ F_vnu then (exists_liftInduceSubgraph_eq (hsub_vnu H h)).choose else ⊥)
        ?_ ?_ ?_ ?_ ?_
      · intro H' hH'
        rw [Finset.mem_filter, mem_subgraphFinset, Set.mem_ofPred_eq] at hH'
        rcases hH' with ⟨⟨hH'_sub, hH'_card⟩, hv'_in⟩
        obtain ⟨hH'_deg, hH'_VS⟩ := (isSubtreeMaxDegContaining_def T' k V_S' H').mp hH'_sub
        set H := liftInduceSubgraph T ({u}ᶜ : Set V) H'
        rw [Finset.mem_filter, Finset.mem_filter, mem_subgraphFinset, Set.mem_ofPred_eq]
        refine ⟨⟨⟨(isSubtreeMaxDegContaining_def T k V_S H).mpr
          ⟨isSubtreeMaxDeg_liftInduceSubgraph_iff.mpr hH'_deg, ?_⟩, ?_⟩, ?_⟩, ?_⟩
        · intro x hx
          exact mem_verts_liftInduceSubgraph.mpr ⟨fun h ↦ huS (h ▸ hx), hH'_VS hx⟩
        · rw [← card_vertFinset_eq_ncard, vertFinset_liftInduceSubgraph, Finset.card_map,
            card_vertFinset_eq_ncard]
          exact hH'_card
        · exact mem_verts_liftInduceSubgraph.mpr ⟨hvu, hv'_in⟩
        · intro hu_in
          exact (verts_liftInduceSubgraph_subset H' hu_in) rfl
      · intro H hH
        have hH_orig := hH
        rw [Finset.mem_filter, Finset.mem_filter, mem_subgraphFinset, Set.mem_ofPred_eq] at hH
        rcases hH with ⟨⟨⟨hH_sub, hH_card⟩, hv_in⟩, hu_not⟩
        obtain ⟨hH_deg, hH_VS⟩ := (isSubtreeMaxDegContaining_def T k V_S H).mp hH_sub
        simp only [hH_orig, ↓reduceDIte]
        set H' := (exists_liftInduceSubgraph_eq (hsub_vnu H hH_orig)).choose
        have hH'_eq : liftInduceSubgraph T ({u}ᶜ : Set V) H' = H :=
          (exists_liftInduceSubgraph_eq (hsub_vnu H hH_orig)).choose_spec
        rw [Finset.mem_filter, mem_subgraphFinset, Set.mem_ofPred_eq]
        refine ⟨⟨(isSubtreeMaxDegContaining_def T' k V_S' H').mpr
          ⟨isSubtreeMaxDeg_liftInduceSubgraph_iff.mp (hH'_eq.symm ▸ hH_deg), ?_⟩, ?_⟩, ?_⟩
        · intro x hx
          have hxH : x.1 ∈ (liftInduceSubgraph T ({u}ᶜ : Set V) H').verts :=
            hH'_eq.symm ▸ hH_VS hx
          exact (mem_verts_liftInduceSubgraph.mp hxH).2
        · rw [← hH'_eq, ← card_vertFinset_eq_ncard, vertFinset_liftInduceSubgraph, Finset.card_map,
            card_vertFinset_eq_ncard] at hH_card
          exact hH_card
        · have hvH : v ∈ (liftInduceSubgraph T ({u}ᶜ : Set V) H').verts := hH'_eq.symm ▸ hv_in
          exact (mem_verts_liftInduceSubgraph.mp hvH).2
      · intro H' _
        have hlift_mem : liftInduceSubgraph T ({u}ᶜ : Set V) H' ∈ F_vnu := by
          rename_i hH'
          rw [Finset.mem_filter, mem_subgraphFinset, Set.mem_ofPred_eq] at hH'
          rcases hH' with ⟨⟨hH'_sub, hH'_card⟩, hv'_in⟩
          obtain ⟨hH'_deg, hH'_VS⟩ := (isSubtreeMaxDegContaining_def T' k V_S' H').mp hH'_sub
          rw [Finset.mem_filter, Finset.mem_filter, mem_subgraphFinset, Set.mem_ofPred_eq]
          refine ⟨⟨⟨(isSubtreeMaxDegContaining_def T k V_S _).mpr
            ⟨isSubtreeMaxDeg_liftInduceSubgraph_iff.mpr hH'_deg, fun x hx ↦
              mem_verts_liftInduceSubgraph.mpr ⟨fun h ↦ huS (h ▸ hx), hH'_VS hx⟩⟩, ?_⟩,
            mem_verts_liftInduceSubgraph.mpr ⟨hvu, hv'_in⟩⟩, fun hu_in ↦
              (verts_liftInduceSubgraph_subset H' hu_in) rfl⟩
          rw [← card_vertFinset_eq_ncard, vertFinset_liftInduceSubgraph, Finset.card_map,
            card_vertFinset_eq_ncard]
          exact hH'_card
        simp only [hlift_mem, ↓reduceDIte]
        exact liftInduceSubgraph_injective
          (exists_liftInduceSubgraph_eq (hsub_vnu _ hlift_mem)).choose_spec
      · intro H hH
        simp only [hH, ↓reduceDIte]
        exact (exists_liftInduceSubgraph_eq (hsub_vnu H hH)).choose_spec
      · intro H' hH'
        rw [Finset.mem_filter, mem_subgraphFinset, Set.mem_ofPred_eq] at hH'
        rcases hH' with ⟨⟨hH'_sub, hH'_card⟩, hv'_in⟩
        have hH'_deg := ((isSubtreeMaxDegContaining_def T' k V_S' H').mp hH'_sub).1
        exact (bcWeight_attachLeaf_add hT hu huv k fo fe g H' hH'_deg hv'_in hH'_card r').symm
    rw [hbij, Finset.sum_add_distrib]
    congr 1
    exact (Finset.sum_filter _ _).symm
  rw [hsplit_F, hsplit_F', h_nv, h_vu, h_vnu]

/-- Leaf contraction preserves the BC-subtree generating function containing two distinct vertices
`v_i, v_j ≠ u`. -/
theorem bcGenFunTwoVerts_leaf_contraction {V : Type*} {T : SimpleGraph V} [Finite V]
    (hT : T.IsTree) {u v v_i v_j : V} (hu : T.IsLeaf u)
    (huv : T.Adj u v) (hvi : v_i ≠ u) (hvj : v_j ≠ u) (hvij : v_i ≠ v_j) (k : ℕ)
    (fo fe : V → Fin (k + 1) → R) (g : Sym2 V → R) [DecidableEq V] :
    bcGenFunTwoVerts T k fo fe g v_i v_j =
      bcGenFunTwoVerts (T.induce ({u}ᶜ : Set V)) k
        (bcContractOdd fo fe g u v) (bcContractEven fo fe g u v)
        (fun e ↦ g (e.map Subtype.val)) ⟨v_i, hvi⟩ ⟨v_j, hvj⟩ := by
  have hnt : ({v_i, v_j} : Set V).Nontrivial := ⟨v_i, by simp, v_j, by simp, hvij⟩
  have huS : u ∉ ({v_i, v_j} : Set V) := by simp [hvi.symm, hvj.symm]
  have hset : {w : ({u}ᶜ : Set V) | w.1 ∈ ({v_i, v_j} : Set V)} =
      ({⟨v_i, hvi⟩, ⟨v_j, hvj⟩} : Set ({u}ᶜ : Set V)) := by
    ext w
    simp [Subtype.ext_iff]
  rw [bcGenFunTwoVerts_def, bcGenFunTwoVerts_def,
    bcGenFunContaining_leaf_contraction hT hu huv hnt huS k fo fe g, hset]

end LeafContraction

end Papers.arxiv_2110_03307
