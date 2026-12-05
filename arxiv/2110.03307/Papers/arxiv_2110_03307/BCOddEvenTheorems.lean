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
import Mathlib.Tactic.Ring

/-!
# Leaf-Contraction Recurrence and Algorithm for Odd and Even Rooted Subtrees

Proof of the leaf-contraction invariance for odd and even rooted max-`k`-degree subtree generating
functions `F_{≤ k, o_j}(T; f, g; v_i)` and `F_{≤ k, e_j}(T; f, g; v_i)` in trees, single-vertex
base simplifications, graph-isomorphism congruence, and the resulting recursive leaf-contraction
algorithm.

## Main declarations

- **Leaf-contraction recurrence**: `oddRootGenFun_leaf_contraction`,
  `evenRootGenFun_leaf_contraction`.
- **Base cases & isomorphism congruence**: `oddRootGenFun_of_subsingleton`,
  `evenRootGenFun_of_subsingleton`, `oddRootGenFun_congr_iso`, `evenRootGenFun_congr_iso`.
- **Recursive contraction algorithm**: `algOddRootGenFun`, `algEvenRootGenFun`,
  `algOddRootGenFun_of_subsingleton`, `algEvenRootGenFun_of_subsingleton`,
  `algOddRootGenFun_of_nontrivial`, `algEvenRootGenFun_of_nontrivial`,
  `algOddRootGenFun_leaf_contraction`, `algEvenRootGenFun_leaf_contraction`,
  `algOddRootGenFun_eq`, `algEvenRootGenFun_eq`, `algOddRootGenFun_init_eq_restricted`,
  `algEvenRootGenFun_init_eq_restricted`, `algOddRootGenFun_init_eq_card`,
  `algEvenRootGenFun_init_eq_card`.

## Source correspondence

Formalizes Section 5 (`\label{sec:algoforbcsubtree}`): Theorem 5.1
(`\label{theorem:oddeventransbcmaxk}`, L563–572) and Algorithm 4
(`\label{Algorithm:degreecontibcsubtreecontfixedu}`, L787–825) of
`ESandBCsdegk.tex` (`arXiv:2110.03307v1`).

## Formalization notes

Uses the repaired `IsOddRootedSubtree` definition from `Defs.lean` for the initial-weight
counting specialization; see `Papers/arxiv-2110.03307/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2110_03307

open SimpleGraph

/-! ### 1. Unified Rooted Weight Helpers and Leaf-Contraction Proof -/

section LeafContraction

variable {V : Type*} {T : SimpleGraph V} {R : Type*} [CommSemiring R]

private lemma isSubtreeMaxDegContaining_vert_iff {T : SimpleGraph V} {k : ℕ} {v : V}
    {H : T.Subgraph} :
    IsSubtreeMaxDegContaining T k {v} H ↔ H.IsSubtree ∧ maxDegLe k H ∧ v ∈ H.verts := by
  rw [isSubtreeMaxDegContaining_def, isSubtreeMaxDeg_def, and_assoc, Set.singleton_subset_iff]

private lemma maxDegLe_liftInduceSubgraph_iff {s : Set V} {k : ℕ}
    {H : (T.induce s).Subgraph} :
    maxDegLe k (liftInduceSubgraph T s H) ↔ maxDegLe k H := by
  rw [maxDegLe_def, maxDegLe_def]
  constructor
  · intro h w hw
    rw [← liftInduceSubgraph_subgraphDegree H w]
    exact h w.1 (mem_verts_liftInduceSubgraph.mpr ⟨w.2, hw⟩)
  · intro h z hz
    obtain ⟨hzs, hzH⟩ := mem_verts_liftInduceSubgraph.mp hz
    rw [liftInduceSubgraph_subgraphDegree H ⟨z, hzs⟩]
    exact h ⟨z, hzs⟩ hzH

private noncomputable def rootWeightAux [Finite V] {T : SimpleGraph V} (k : ℕ)
    (froot : V → Fin (k + 1) → R) (fo fe : V → Fin (k + 1) → R)
    (g : Sym2 V → R) (p : V → Prop) (v : V) (j : Fin (k + 1)) (H : T.Subgraph) : R :=
  let _ := Classical.decEq V
  evalShift (froot v) j (subgraphDegree H v) *
    (∏ u ∈ (vertFinset H).erase v,
      bcVertFactor fo fe u (subgraphDegree H u) (p u)) *
    ∏ e ∈ edgeFinset H, g e

private lemma rootWeightAux_def [Finite V] {T : SimpleGraph V} (k : ℕ)
    (froot : V → Fin (k + 1) → R) (fo fe : V → Fin (k + 1) → R)
    (g : Sym2 V → R) (p : V → Prop) (v : V) (j : Fin (k + 1)) (H : T.Subgraph)
    [DecidableEq V] :
    rootWeightAux k froot fo fe g p v j H =
      evalShift (froot v) j (subgraphDegree H v) *
        (∏ u ∈ (vertFinset H).erase v,
          bcVertFactor fo fe u (subgraphDegree H u) (p u)) *
        ∏ e ∈ edgeFinset H, g e := by
  classical
  simp only [rootWeightAux]
  congr 2
  refine Finset.prod_congr ?_ fun _ _ ↦ rfl
  ext x; simp

private lemma oddRootWeight_eq_rootWeightAux [Finite V] (k : ℕ)
    (fo fe : V → Fin (k + 1) → R) (g : Sym2 V → R) (v : V) (j : Fin (k + 1)) (H : T.Subgraph) :
    oddRootWeight k fo fe g v j H =
      rootWeightAux k fo fo fe g (fun w ↦ ¬ Even (T.dist v w)) v j H := by
  classical
  rw [oddRootWeight_def, rootWeightAux_def]

private lemma evenRootWeight_eq_rootWeightAux [Finite V] (k : ℕ)
    (fo fe : V → Fin (k + 1) → R) (g : Sym2 V → R) (v : V) (j : Fin (k + 1)) (H : T.Subgraph) :
    evenRootWeight k fo fe g v j H =
      rootWeightAux k fe fo fe g (fun w ↦ Even (T.dist v w)) v j H := by
  classical
  rw [evenRootWeight_def, rootWeightAux_def]

private lemma bcVertFactor_contract_ne {k : ℕ} (fo fe : V → Fin (k + 1) → R) (g : Sym2 V → R)
    {u v : V} (w : ({u}ᶜ : Set V)) (hw : w.1 ≠ v) [DecidableEq V] (d : ℕ) (pw : Prop) :
    bcVertFactor (bcContractOdd fo fe g u v) (bcContractEven fo fe g u v) w d pw =
      bcVertFactor fo fe w.1 d pw := by
  by_cases hpw : pw
  · rw [bcVertFactor_pos _ _ _ _ hpw, bcContractEven_ne fo fe g w hw,
      bcVertFactor_pos _ _ _ _ hpw]
  · by_cases hd1 : d = 1
    · subst hd1
      rw [bcVertFactor_neg_leaf _ _ _ hpw, bcContractOdd_ne fo fe g w hw,
        bcVertFactor_neg_leaf _ _ _ hpw]
    · rw [bcVertFactor_neg_nonleaf _ _ _ hpw hd1, bcContractOdd_ne fo fe g w hw,
        bcVertFactor_neg_nonleaf _ _ _ hpw hd1]

private lemma bcVertFactor_contractStep {k : ℕ} (fo fe : V → Fin (k + 1) → R) (g : Sym2 V → R)
    {u v : V} (hvu : v ≠ u) [DecidableEq V] {d : ℕ} (hd : 1 ≤ d) {pu pv : Prop}
    (hpuv : pu ↔ ¬ pv) :
    bcVertFactor (bcContractOdd fo fe g u v) (bcContractEven fo fe g u v) ⟨v, hvu⟩ d pv =
      bcVertFactor fo fe v d pv +
        bcVertFactor fo fe v (d + 1) pv * (g s(u, v) * bcVertFactor fo fe u 1 pu) := by
  by_cases hpv : pv
  · have hnpu : ¬ pu := fun h ↦ hpuv.mp h hpv
    rw [bcVertFactor_pos _ _ _ _ hpv, bcContractEven_self fo fe g hvu, sumLe_contractStep,
      bcVertFactor_pos _ _ _ _ hpv, bcVertFactor_pos _ _ _ _ hpv,
      bcVertFactor_neg_leaf _ _ _ hnpu]
  · have hpu : pu := hpuv.mpr hpv
    have hd_succ : d + 1 ≠ 1 := by omega
    rw [bcVertFactor_neg_nonleaf _ _ _ hpv hd_succ, bcVertFactor_pos _ _ _ _ hpu]
    by_cases hd1 : d = 1
    · subst hd1
      rw [bcVertFactor_neg_leaf _ _ _ hpv, bcContractOdd_self fo fe g hvu,
        sumPosLe_contractStep, bcVertFactor_neg_leaf _ _ _ hpv]
    · rw [bcVertFactor_neg_nonleaf _ _ _ hpv hd1, bcContractOdd_self fo fe g hvu,
        sumLe_contractStep, bcVertFactor_neg_nonleaf _ _ _ hpv hd1]

private lemma bcVertFactor_succ_eq_zero_of_not_le {k : ℕ} (fo fe : V → Fin (k + 1) → R)
    (v : V) {d : ℕ} (hd : 1 ≤ d) (hnot : ¬ d + 1 ≤ k) (pv : Prop) :
    bcVertFactor fo fe v (d + 1) pv = 0 := by
  have hlt : k < d + 1 := by omega
  by_cases hpv : pv
  · rw [bcVertFactor_pos _ _ _ _ hpv, sumLe_of_lt _ hlt]
  · rw [bcVertFactor_neg_nonleaf _ _ _ hpv (by omega), sumLe_of_lt _ hlt]

private lemma one_le_subgraphDegree_of_ne [Finite V] {H : T.Subgraph} (hH : H.IsSubtree)
    {x y : V} (hx : x ∈ H.verts) (hy : y ∈ H.verts) (hxy : x ≠ y) :
    1 ≤ subgraphDegree H x := by
  obtain ⟨p, _⟩ := hH.isTree.connected.exists_isPath ⟨x, hx⟩ ⟨y, hy⟩
  cases p with
  | nil => exact absurd rfl hxy
  | @cons _ z _ hxz _ =>
    have hne : (H.neighborSet x).Nonempty := ⟨z.1, hxz⟩
    rw [subgraphDegree_def]
    exact Nat.succ_le_of_lt ((Set.ncard_pos (Set.toFinite _)).mpr hne)

private lemma attachLeaf_maxDegLe [Finite V] {u v : V} (huv : T.Adj u v) {k : ℕ}
    {H : T.Subgraph} (hdeg : maxDegLe k H) (hv : v ∈ H.verts) (hu : u ∉ H.verts)
    (hdv : subgraphDegree H v + 1 ≤ k) :
    maxDegLe k (attachLeaf T u v huv H) := by
  rw [maxDegLe_def] at hdeg ⊢
  intro w hw
  rw [attachLeaf_verts huv hv, Set.mem_insert_iff] at hw
  rcases hw with rfl | hw
  · rw [attachLeaf_subgraphDegree_leaf huv hu]
    omega
  · by_cases hwv : w = v
    · subst hwv
      rw [attachLeaf_subgraphDegree_base huv hu]
      exact hdv
    · have hwu : w ≠ u := fun h ↦ hu (h ▸ hw)
      rw [attachLeaf_subgraphDegree_other huv hwu hwv]
      exact hdeg w hw

private lemma map_erase_vertFinset [Finite V] {s : Set V} (H : (T.induce s).Subgraph)
    (x : s) [DecidableEq V] [DecidableEq s] :
    ((vertFinset H).erase x).map ⟨Subtype.val, Subtype.val_injective⟩ =
      (vertFinset (liftInduceSubgraph T s H)).erase x.1 := by
  ext z
  simp only [Finset.mem_map, Finset.mem_erase, Function.Embedding.coeFn_mk,
    vertFinset_liftInduceSubgraph]
  constructor
  · rintro ⟨w, ⟨hwx, hwH⟩, rfl⟩
    exact ⟨fun h ↦ hwx (Subtype.ext h), w, hwH, rfl⟩
  · rintro ⟨hzx, w, hwH, rfl⟩
    exact ⟨w, ⟨fun h ↦ hzx (congrArg Subtype.val h), hwH⟩, rfl⟩

private lemma map_erase_erase_vertFinset [Finite V] {s : Set V} (H : (T.induce s).Subgraph)
    (x y : s) [DecidableEq V] [DecidableEq s] :
    (((vertFinset H).erase x).erase y).map ⟨Subtype.val, Subtype.val_injective⟩ =
      ((vertFinset (liftInduceSubgraph T s H)).erase x.1).erase y.1 := by
  ext z
  simp only [Finset.mem_map, Finset.mem_erase, Function.Embedding.coeFn_mk,
    vertFinset_liftInduceSubgraph]
  constructor
  · rintro ⟨w, ⟨hwy, hwx, hwH⟩, rfl⟩
    exact ⟨fun h ↦ hwy (Subtype.ext h), fun h ↦ hwx (Subtype.ext h), w, hwH, rfl⟩
  · rintro ⟨hzy, hzx, w, hwH, rfl⟩
    exact ⟨w, ⟨fun h ↦ hzy (congrArg Subtype.val h), fun h ↦ hzx (congrArg Subtype.val h), hwH⟩,
      rfl⟩

private lemma rootWeightAux_liftInduce_of_not_mem_v [Finite V] {u v v_i : V} (huv : T.Adj u v)
    (hvi : v_i ≠ u) (k : ℕ) (fo fe : V → Fin (k + 1) → R) (g : Sym2 V → R)
    (j : Fin (k + 1)) [DecidableEq V]
    (froot : V → Fin (k + 1) → R) (froot' : ({u}ᶜ : Set V) → Fin (k + 1) → R)
    (p : V → Prop) (p' : ({u}ᶜ : Set V) → Prop)
    (hfroot_ne : ∀ w : ({u}ᶜ : Set V), w.1 ≠ v → froot' w = froot w.1)
    (hp_ind : ∀ w : ({u}ᶜ : Set V), p' w ↔ p w.1)
    {H' : (T.induce ({u}ᶜ : Set V)).Subgraph}
    (hvi_mem : ⟨v_i, hvi⟩ ∈ H'.verts) (hv_not : ⟨v, (T.ne_of_adj huv).symm⟩ ∉ H'.verts) :
    rootWeightAux k froot' (bcContractOdd fo fe g u v) (bcContractEven fo fe g u v)
        (fun e ↦ g (e.map Subtype.val)) p' ⟨v_i, hvi⟩ j H' =
      rootWeightAux k froot fo fe g p v_i j (liftInduceSubgraph T ({u}ᶜ : Set V) H') := by
  let v_i' : ({u}ᶜ : Set V) := ⟨v_i, hvi⟩
  have hvi_ne : v_i ≠ v := fun h ↦ hv_not ((Subtype.ext h : v_i' =
    ⟨v, (T.ne_of_adj huv).symm⟩) ▸ hvi_mem)
  have hdeg_vi : subgraphDegree H' v_i' =
      subgraphDegree (liftInduceSubgraph T ({u}ᶜ : Set V) H') v_i :=
    (liftInduceSubgraph_subgraphDegree H' v_i').symm
  rw [rootWeightAux_def, rootWeightAux_def, hfroot_ne v_i' hvi_ne,
    ← map_erase_vertFinset H' v_i', Finset.prod_map,
    edgeFinset_liftInduceSubgraph, Finset.prod_map]
  congr 2
  · exact congrArg (evalShift (froot v_i) j) hdeg_vi
  · refine Finset.prod_congr rfl fun w hw ↦ ?_
    have hw_ne : w.1 ≠ v := fun h ↦ hv_not ((Subtype.ext h : w = ⟨v, (T.ne_of_adj huv).symm⟩) ▸
      mem_vertFinset.mp (Finset.mem_erase.mp hw).2)
    dsimp only [Function.Embedding.coeFn_mk]
    rw [bcVertFactor_contract_ne fo fe g w hw_ne, liftInduceSubgraph_subgraphDegree H' w]
    exact bcVertFactor_congr _ _ _ _ (hp_ind w)

private lemma rootWeightAux_attachLeaf_of_eq [Finite V] {u v : V} (huv : T.Adj u v)
    (k : ℕ) (froot fo fe : V → Fin (k + 1) → R) (g : Sym2 V → R) (p : V → Prop)
    (j : Fin (k + 1)) [DecidableEq V] {H₁ : T.Subgraph}
    (hv₁ : v ∈ H₁.verts) (hu_not : u ∉ H₁.verts) :
    rootWeightAux k froot fo fe g p v j (attachLeaf T u v huv H₁) =
      evalShift (froot v) j (subgraphDegree H₁ v + 1) *
        (g s(u, v) * bcVertFactor fo fe u 1 (p u)) *
        (∏ w ∈ (vertFinset H₁).erase v, bcVertFactor fo fe w (subgraphDegree H₁ w) (p w)) *
        ∏ e ∈ edgeFinset H₁, g e := by
  let H₂ := attachLeaf T u v huv H₁
  have hvu : v ≠ u := (T.ne_of_adj huv).symm
  have herase : (vertFinset H₂).erase v = insert u ((vertFinset H₁).erase v) := by
    rw [vertFinset_attachLeaf huv hv₁, Finset.erase_insert_of_ne (Ne.symm hvu)]
  have hu_erase : u ∉ (vertFinset H₁).erase v :=
    fun h ↦ hu_not (mem_vertFinset.mp (Finset.mem_erase.mp h).2)
  have hedge_not : s(u, v) ∉ edgeFinset H₁ :=
    fun h ↦ attachLeaf_edge_notMem hu_not (mem_edgeFinset.mp h)
  have hprod_v :
      (∏ w ∈ (vertFinset H₂).erase v, bcVertFactor fo fe w (subgraphDegree H₂ w) (p w)) =
        bcVertFactor fo fe u 1 (p u) *
          ∏ w ∈ (vertFinset H₁).erase v, bcVertFactor fo fe w (subgraphDegree H₁ w) (p w) := by
    rw [herase, Finset.prod_insert hu_erase, attachLeaf_subgraphDegree_leaf huv hu_not]
    congr 1
    refine Finset.prod_congr rfl fun w hw ↦ ?_
    have hwv : w ≠ v := (Finset.mem_erase.mp hw).1
    have hwu : w ≠ u := fun h ↦ hu_erase (h ▸ hw)
    rw [attachLeaf_subgraphDegree_other huv hwu hwv]
  rw [rootWeightAux_def, attachLeaf_subgraphDegree_base huv hu_not, hprod_v,
    edgeFinset_attachLeaf huv H₁, Finset.prod_insert hedge_not]
  ring

private lemma rootWeightAux_attachLeaf_of_ne [Finite V] {u v v_i : V} (huv : T.Adj u v)
    (hvi : v_i ≠ u) (hvv : v ≠ v_i) (k : ℕ) (froot fo fe : V → Fin (k + 1) → R)
    (g : Sym2 V → R) (p : V → Prop) (j : Fin (k + 1)) [DecidableEq V] {H₁ : T.Subgraph}
    (hv₁ : v ∈ H₁.verts) (hu_not : u ∉ H₁.verts) :
    rootWeightAux k froot fo fe g p v_i j (attachLeaf T u v huv H₁) =
      evalShift (froot v_i) j (subgraphDegree H₁ v_i) *
        (bcVertFactor fo fe v (subgraphDegree H₁ v + 1) (p v) *
          (g s(u, v) * bcVertFactor fo fe u 1 (p u)) *
          ∏ w ∈ ((vertFinset H₁).erase v_i).erase v,
            bcVertFactor fo fe w (subgraphDegree H₁ w) (p w)) *
        ∏ e ∈ edgeFinset H₁, g e := by
  let H₂ := attachLeaf T u v huv H₁
  have herase_vi : (vertFinset H₂).erase v_i = insert u ((vertFinset H₁).erase v_i) := by
    rw [vertFinset_attachLeaf huv hv₁, Finset.erase_insert_of_ne hvi.symm]
  have hu_erase : u ∉ (vertFinset H₁).erase v_i :=
    fun h ↦ hu_not (mem_vertFinset.mp (Finset.mem_erase.mp h).2)
  have hv_erase : v ∈ (vertFinset H₁).erase v_i :=
    Finset.mem_erase.mpr ⟨hvv, mem_vertFinset.mpr hv₁⟩
  have hedge_not : s(u, v) ∉ edgeFinset H₁ :=
    fun h ↦ attachLeaf_edge_notMem hu_not (mem_edgeFinset.mp h)
  have hprod_vi :
      (∏ w ∈ (vertFinset H₂).erase v_i, bcVertFactor fo fe w (subgraphDegree H₂ w) (p w)) =
        bcVertFactor fo fe u 1 (p u) *
          (bcVertFactor fo fe v (subgraphDegree H₁ v + 1) (p v) *
            ∏ w ∈ ((vertFinset H₁).erase v_i).erase v,
              bcVertFactor fo fe w (subgraphDegree H₁ w) (p w)) := by
    rw [herase_vi, Finset.prod_insert hu_erase, attachLeaf_subgraphDegree_leaf huv hu_not]
    congr 1
    rw [← Finset.mul_prod_erase _ _ hv_erase, attachLeaf_subgraphDegree_base huv hu_not]
    congr 1
    refine Finset.prod_congr rfl fun w hw ↦ ?_
    have hwv : w ≠ v := (Finset.mem_erase.mp hw).1
    have hwu : w ≠ u := fun h ↦ hu_erase (h ▸ Finset.mem_of_mem_erase hw)
    rw [attachLeaf_subgraphDegree_other huv hwu hwv]
  have hdeg_vi : subgraphDegree H₂ v_i = subgraphDegree H₁ v_i :=
    attachLeaf_subgraphDegree_other huv hvi hvv.symm
  rw [rootWeightAux_def, hdeg_vi, hprod_vi, edgeFinset_attachLeaf huv H₁,
    Finset.prod_insert hedge_not]
  ring

private lemma rootWeightAux_liftInduce_step [Finite V] {u v v_i : V} (huv : T.Adj u v)
    (hvi : v_i ≠ u) (k : ℕ) (fo fe : V → Fin (k + 1) → R) (g : Sym2 V → R)
    (j : Fin (k + 1)) [DecidableEq V]
    (froot : V → Fin (k + 1) → R) (froot' : ({u}ᶜ : Set V) → Fin (k + 1) → R)
    (p : V → Prop) (p' : ({u}ᶜ : Set V) → Prop)
    (hfroot_ne : ∀ w : ({u}ᶜ : Set V), w.1 ≠ v → froot' w = froot w.1)
    (hfroot_eq : v = v_i → froot' ⟨v, (T.ne_of_adj huv).symm⟩ =
      contractStep (froot v) (g s(u, v) * bcVertFactor fo fe u 1 (p u)))
    (hp_ind : ∀ w : ({u}ᶜ : Set V), p' w ↔ p w.1)
    (hp_uv : v ≠ v_i → (p u ↔ ¬ p v))
    {H' : (T.induce ({u}ᶜ : Set V)).Subgraph} (hH' : H'.IsSubtree)
    (hvi_mem : ⟨v_i, hvi⟩ ∈ H'.verts) (hv_mem : ⟨v, (T.ne_of_adj huv).symm⟩ ∈ H'.verts) :
    rootWeightAux k froot' (bcContractOdd fo fe g u v) (bcContractEven fo fe g u v)
        (fun e ↦ g (e.map Subtype.val)) p' ⟨v_i, hvi⟩ j H' =
      rootWeightAux k froot fo fe g p v_i j (liftInduceSubgraph T ({u}ᶜ : Set V) H') +
        if subgraphDegree (liftInduceSubgraph T ({u}ᶜ : Set V) H') v + 1 ≤ k then
          rootWeightAux k froot fo fe g p v_i j
            (attachLeaf T u v huv (liftInduceSubgraph T ({u}ᶜ : Set V) H'))
        else 0 := by
  let H₁ := liftInduceSubgraph T ({u}ᶜ : Set V) H'
  let v' : ({u}ᶜ : Set V) := ⟨v, (T.ne_of_adj huv).symm⟩
  let v_i' : ({u}ᶜ : Set V) := ⟨v_i, hvi⟩
  have hu_not : u ∉ H₁.verts := fun h ↦ (verts_liftInduceSubgraph_subset H' h) rfl
  have hv₁ : v ∈ H₁.verts := mem_verts_liftInduceSubgraph.mpr ⟨(T.ne_of_adj huv).symm, hv_mem⟩
  have hvi₁ : v_i ∈ H₁.verts := mem_verts_liftInduceSubgraph.mpr ⟨hvi, hvi_mem⟩
  have hd_eq : subgraphDegree H' v' = subgraphDegree H₁ v :=
    (liftInduceSubgraph_subgraphDegree H' v').symm
  by_cases hvv : v = v_i
  · subst hvv
    have hprod_H' :
        (∏ w ∈ (vertFinset H').erase v',
          bcVertFactor (bcContractOdd fo fe g u v) (bcContractEven fo fe g u v) w
            (subgraphDegree H' w) (p' w)) =
          ∏ w ∈ (vertFinset H₁).erase v, bcVertFactor fo fe w (subgraphDegree H₁ w) (p w) := by
      rw [← map_erase_vertFinset H' v', Finset.prod_map]
      refine Finset.prod_congr rfl fun w hw ↦ ?_
      have hw_ne : w.1 ≠ v := fun h ↦ (Finset.mem_erase.mp hw).1 (Subtype.ext h)
      dsimp only [Function.Embedding.coeFn_mk]
      rw [bcVertFactor_contract_ne fo fe g w hw_ne, liftInduceSubgraph_subgraphDegree]
      exact bcVertFactor_congr _ _ _ _ (hp_ind w)
    have hLHS :
        rootWeightAux k froot' (bcContractOdd fo fe g u v) (bcContractEven fo fe g u v)
          (fun e ↦ g (e.map Subtype.val)) p' ⟨v, hvi⟩ j H' =
        evalShift (froot v) j (subgraphDegree H₁ v) *
          (∏ w ∈ (vertFinset H₁).erase v, bcVertFactor fo fe w (subgraphDegree H₁ w) (p w)) *
          (∏ e ∈ edgeFinset H₁, g e) +
          evalShift (froot v) j (subgraphDegree H₁ v + 1) *
            (g s(u, v) * bcVertFactor fo fe u 1 (p u)) *
            (∏ w ∈ (vertFinset H₁).erase v, bcVertFactor fo fe w (subgraphDegree H₁ w) (p w)) *
            (∏ e ∈ edgeFinset H₁, g e) := by
      have hv'_eq : (⟨v, hvi⟩ : ({u}ᶜ : Set V)) = v' := Subtype.ext rfl
      rw [rootWeightAux_def, hv'_eq, hfroot_eq rfl, hd_eq, evalShift_contractStep,
        hprod_H', edgeFinset_liftInduceSubgraph, Finset.prod_map]
      dsimp only [Function.Embedding.coeFn_mk]
      ring
    have hH1 : rootWeightAux k froot fo fe g p v j H₁ =
        evalShift (froot v) j (subgraphDegree H₁ v) *
          (∏ w ∈ (vertFinset H₁).erase v, bcVertFactor fo fe w (subgraphDegree H₁ w) (p w)) *
          (∏ e ∈ edgeFinset H₁, g e) := by
      rw [rootWeightAux_def]
    by_cases hle : subgraphDegree H₁ v + 1 ≤ k
    · have hif : (if subgraphDegree H₁ v + 1 ≤ k then
          rootWeightAux k froot fo fe g p v j (attachLeaf T u v huv H₁) else 0) =
          rootWeightAux k froot fo fe g p v j (attachLeaf T u v huv H₁) :=
        ite_eq_left_iff.mpr (fun h ↦ absurd hle h)
      rw [hLHS, hH1, hif, rootWeightAux_attachLeaf_of_eq huv k froot fo fe g p j hv₁ hu_not]
    · have hlt : j.1 < subgraphDegree H₁ v + 1 := by have := j.2; omega
      have hif : (if subgraphDegree H₁ v + 1 ≤ k then
          rootWeightAux k froot fo fe g p v j (attachLeaf T u v huv H₁) else 0) = 0 :=
        ite_eq_right_iff.mpr (fun h ↦ absurd h hle)
      rw [hLHS, hH1, hif, evalShift_of_gt _ _ hlt]
      ring
  · have hd_pos : 1 ≤ subgraphDegree H₁ v :=
      one_le_subgraphDegree_of_ne (liftInduceSubgraph_isSubtree_iff.mpr hH') hv₁ hvi₁ hvv
    have hv'_erase : v' ∈ (vertFinset H').erase v_i' :=
      Finset.mem_erase.mpr ⟨fun h ↦ hvv (congrArg Subtype.val h), mem_vertFinset.mpr hv_mem⟩
    have hv_erase : v ∈ (vertFinset H₁).erase v_i :=
      Finset.mem_erase.mpr ⟨hvv, mem_vertFinset.mpr hv₁⟩
    have hprod_rest :
        (∏ w ∈ ((vertFinset H').erase v_i').erase v',
          bcVertFactor (bcContractOdd fo fe g u v) (bcContractEven fo fe g u v) w
            (subgraphDegree H' w) (p' w)) =
          ∏ w ∈ ((vertFinset H₁).erase v_i).erase v,
            bcVertFactor fo fe w (subgraphDegree H₁ w) (p w) := by
      rw [← map_erase_erase_vertFinset H' v_i' v', Finset.prod_map]
      refine Finset.prod_congr rfl fun w hw ↦ ?_
      have hw_ne : w.1 ≠ v := fun h ↦ (Finset.mem_erase.mp hw).1 (Subtype.ext h)
      dsimp only [Function.Embedding.coeFn_mk]
      rw [bcVertFactor_contract_ne fo fe g w hw_ne, liftInduceSubgraph_subgraphDegree]
      exact bcVertFactor_congr _ _ _ _ (hp_ind w)
    have hprod_H' :
        (∏ w ∈ (vertFinset H').erase v_i',
          bcVertFactor (bcContractOdd fo fe g u v) (bcContractEven fo fe g u v) w
            (subgraphDegree H' w) (p' w)) =
          (bcVertFactor fo fe v (subgraphDegree H₁ v) (p v) +
            bcVertFactor fo fe v (subgraphDegree H₁ v + 1) (p v) *
              (g s(u, v) * bcVertFactor fo fe u 1 (p u))) *
            ∏ w ∈ ((vertFinset H₁).erase v_i).erase v,
              bcVertFactor fo fe w (subgraphDegree H₁ w) (p w) := by
      rw [← Finset.mul_prod_erase _ _ hv'_erase, hd_eq,
        bcVertFactor_congr _ _ _ _ (hp_ind v'),
        bcVertFactor_contractStep fo fe g (T.ne_of_adj huv).symm hd_pos (hp_uv hvv), hprod_rest]
    have hfroot_vi : froot' ⟨v_i, hvi⟩ = froot v_i := hfroot_ne v_i' (Ne.symm hvv)
    have hdeg_vi : subgraphDegree H' ⟨v_i, hvi⟩ = subgraphDegree H₁ v_i :=
      (liftInduceSubgraph_subgraphDegree H' ⟨v_i, hvi⟩).symm
    have hLHS :
        rootWeightAux k froot' (bcContractOdd fo fe g u v) (bcContractEven fo fe g u v)
          (fun e ↦ g (e.map Subtype.val)) p' ⟨v_i, hvi⟩ j H' =
        evalShift (froot v_i) j (subgraphDegree H₁ v_i) *
          (bcVertFactor fo fe v (subgraphDegree H₁ v) (p v) *
            ∏ w ∈ ((vertFinset H₁).erase v_i).erase v,
              bcVertFactor fo fe w (subgraphDegree H₁ w) (p w)) *
          (∏ e ∈ edgeFinset H₁, g e) +
          evalShift (froot v_i) j (subgraphDegree H₁ v_i) *
            (bcVertFactor fo fe v (subgraphDegree H₁ v + 1) (p v) *
              (g s(u, v) * bcVertFactor fo fe u 1 (p u)) *
              ∏ w ∈ ((vertFinset H₁).erase v_i).erase v,
                bcVertFactor fo fe w (subgraphDegree H₁ w) (p w)) *
            (∏ e ∈ edgeFinset H₁, g e) := by
      rw [rootWeightAux_def, hfroot_vi, hdeg_vi, hprod_H',
        edgeFinset_liftInduceSubgraph, Finset.prod_map]
      dsimp only [Function.Embedding.coeFn_mk]
      ring
    have hH1 : rootWeightAux k froot fo fe g p v_i j H₁ =
        evalShift (froot v_i) j (subgraphDegree H₁ v_i) *
          (bcVertFactor fo fe v (subgraphDegree H₁ v) (p v) *
            ∏ w ∈ ((vertFinset H₁).erase v_i).erase v,
              bcVertFactor fo fe w (subgraphDegree H₁ w) (p w)) *
          (∏ e ∈ edgeFinset H₁, g e) := by
      rw [rootWeightAux_def, ← Finset.mul_prod_erase _ _ hv_erase]
    by_cases hle : subgraphDegree H₁ v + 1 ≤ k
    · have hif : (if subgraphDegree H₁ v + 1 ≤ k then
          rootWeightAux k froot fo fe g p v_i j (attachLeaf T u v huv H₁) else 0) =
          rootWeightAux k froot fo fe g p v_i j (attachLeaf T u v huv H₁) :=
        ite_eq_left_iff.mpr (fun h ↦ absurd hle h)
      rw [hLHS, hH1, hif,
        rootWeightAux_attachLeaf_of_ne huv hvi hvv k froot fo fe g p j hv₁ hu_not]
    · have hzero := bcVertFactor_succ_eq_zero_of_not_le fo fe v hd_pos hle (p v)
      have hif : (if subgraphDegree H₁ v + 1 ≤ k then
          rootWeightAux k froot fo fe g p v_i j (attachLeaf T u v huv H₁) else 0) = 0 :=
        ite_eq_right_iff.mpr (fun h ↦ absurd h hle)
      rw [hLHS, hH1, hif, hzero]
      ring

private theorem rootWeightAux_leaf_contraction [Finite V] (hT : T.IsTree) {u v v_i : V}
    (hu : T.IsLeaf u) (huv : T.Adj u v) (hvi : v_i ≠ u) (k : ℕ)
    (fo fe : V → Fin (k + 1) → R) (g : Sym2 V → R) (j : Fin (k + 1)) [DecidableEq V]
    (froot : V → Fin (k + 1) → R) (froot' : ({u}ᶜ : Set V) → Fin (k + 1) → R)
    (p : V → Prop) (p' : ({u}ᶜ : Set V) → Prop)
    (hfroot_ne : ∀ w : ({u}ᶜ : Set V), w.1 ≠ v → froot' w = froot w.1)
    (hfroot_eq : v = v_i → froot' ⟨v, (T.ne_of_adj huv).symm⟩ =
      contractStep (froot v) (g s(u, v) * bcVertFactor fo fe u 1 (p u)))
    (hp_ind : ∀ w : ({u}ᶜ : Set V), p' w ↔ p w.1)
    (hp_uv : v ≠ v_i → (p u ↔ ¬ p v)) :
    (∑ H ∈ subgraphFinset {H : T.Subgraph | IsSubtreeMaxDegContaining T k {v_i} H},
        rootWeightAux k froot fo fe g p v_i j H) =
      ∑ H' ∈ subgraphFinset {H' : (T.induce ({u}ᶜ : Set V)).Subgraph |
          IsSubtreeMaxDegContaining (T.induce ({u}ᶜ : Set V)) k {⟨v_i, hvi⟩} H'},
        rootWeightAux k froot' (bcContractOdd fo fe g u v) (bcContractEven fo fe g u v)
          (fun e ↦ g (e.map Subtype.val)) p' ⟨v_i, hvi⟩ j H' := by
  classical
  let s : Set V := ({u}ᶜ : Set V)
  let T' := T.induce s
  let v' : s := ⟨v, (T.ne_of_adj huv).symm⟩
  let v_i' : s := ⟨v_i, hvi⟩
  let S := subgraphFinset {H : T.Subgraph | IsSubtreeMaxDegContaining T k {v_i} H}
  let S' := subgraphFinset {H' : T'.Subgraph | IsSubtreeMaxDegContaining T' k {v_i'} H'}
  let T1 := (S.filter (fun H ↦ v ∈ H.verts)).filter (fun H ↦ u ∉ H.verts)
  let T1ext := (S.filter (fun H ↦ v ∈ H.verts)).filter (fun H ↦ u ∈ H.verts)
  let T2 := S.filter (fun H ↦ v ∉ H.verts)
  let T1' := S'.filter (fun H' ↦ v' ∈ H'.verts)
  let T2' := S'.filter (fun H' ↦ v' ∉ H'.verts)
  have hsplit_S :
      (∑ H ∈ S, rootWeightAux k froot fo fe g p v_i j H) =
        (∑ H ∈ T1, rootWeightAux k froot fo fe g p v_i j H) +
          (∑ H ∈ T1ext, rootWeightAux k froot fo fe g p v_i j H) +
          (∑ H ∈ T2, rootWeightAux k froot fo fe g p v_i j H) := by
    rw [← Finset.sum_filter_add_sum_filter_not S (fun H ↦ v ∈ H.verts)]
    congr 1
    rw [← Finset.sum_filter_add_sum_filter_not (S.filter (fun H ↦ v ∈ H.verts))
      (fun H ↦ u ∉ H.verts)]
    simp only [not_not, T1, T1ext]
  have hsplit_S' :
      (∑ H' ∈ S', rootWeightAux k froot' (bcContractOdd fo fe g u v) (bcContractEven fo fe g u v)
          (fun e ↦ g (e.map Subtype.val)) p' v_i' j H') =
        (∑ H' ∈ T1', rootWeightAux k froot' (bcContractOdd fo fe g u v)
            (bcContractEven fo fe g u v)
          (fun e ↦ g (e.map Subtype.val)) p' v_i' j H') +
          (∑ H' ∈ T2', rootWeightAux k froot' (bcContractOdd fo fe g u v)
              (bcContractEven fo fe g u v)
            (fun e ↦ g (e.map Subtype.val)) p' v_i' j H') :=
    (Finset.sum_filter_add_sum_filter_not S' (fun H' ↦ v' ∈ H'.verts) _).symm
  have hbij_T2 :
      (∑ H' ∈ T2', rootWeightAux k froot' (bcContractOdd fo fe g u v) (bcContractEven fo fe g u v)
          (fun e ↦ g (e.map Subtype.val)) p' v_i' j H') =
        ∑ H ∈ T2, rootWeightAux k froot fo fe g p v_i j H := by
    refine Finset.sum_nbij (liftInduceSubgraph T s) ?_ ?_ ?_ ?_
    · intro H' hH'
      obtain ⟨hH'_mem, hv'_not⟩ := Finset.mem_filter.mp hH'
      obtain ⟨hsub', hdeg', hvi'⟩ := isSubtreeMaxDegContaining_vert_iff.mp
        (mem_subgraphFinset.mp hH'_mem)
      refine Finset.mem_filter.mpr ⟨mem_subgraphFinset.mpr
        (isSubtreeMaxDegContaining_vert_iff.mpr ⟨liftInduceSubgraph_isSubtree_iff.mpr hsub',
          maxDegLe_liftInduceSubgraph_iff.mpr hdeg',
          mem_verts_liftInduceSubgraph.mpr ⟨hvi, hvi'⟩⟩), ?_⟩
      intro hv_mem
      exact hv'_not (mem_verts_liftInduceSubgraph.mp hv_mem).2
    · intro _ _ _ _ h
      exact liftInduceSubgraph_injective h
    · intro H hH
      obtain ⟨hH_mem, hv_not⟩ := Finset.mem_filter.mp hH
      obtain ⟨hsub, hdeg, hvi_mem⟩ := isSubtreeMaxDegContaining_vert_iff.mp
        (mem_subgraphFinset.mp hH_mem)
      have hu_not : u ∉ H.verts := by
        intro hu_mem
        have hsing := eq_singletonSubgraph_of_leaf_not_neighbor hT hu huv hsub hu_mem hv_not
        have hvi_in : v_i ∈ (T.singletonSubgraph u).verts := hsing ▸ hvi_mem
        rw [singletonSubgraph_verts, Set.mem_singleton_iff] at hvi_in
        exact hvi hvi_in
      have hsub_s : H.verts ⊆ s := fun x hx hxu ↦ hu_not (Set.mem_singleton_iff.mp hxu ▸ hx)
      obtain ⟨H', rfl⟩ := exists_liftInduceSubgraph_eq hsub_s
      refine ⟨H', Finset.mem_filter.mpr ⟨mem_subgraphFinset.mpr
        (isSubtreeMaxDegContaining_vert_iff.mpr ⟨liftInduceSubgraph_isSubtree_iff.mp hsub,
          maxDegLe_liftInduceSubgraph_iff.mp hdeg,
          (mem_verts_liftInduceSubgraph.mp hvi_mem).2⟩), ?_⟩, rfl⟩
      intro hv'_mem
      exact hv_not (mem_verts_liftInduceSubgraph.mpr ⟨(T.ne_of_adj huv).symm, hv'_mem⟩)
    · intro H' hH'
      obtain ⟨hH'_mem, hv'_not⟩ := Finset.mem_filter.mp hH'
      have hvi' := (isSubtreeMaxDegContaining_vert_iff.mp (mem_subgraphFinset.mp hH'_mem)).2.2
      exact rootWeightAux_liftInduce_of_not_mem_v huv hvi k fo fe g j froot froot' p p'
        hfroot_ne hp_ind hvi' hv'_not
  have hbij_T1 :
      (∑ H ∈ T1, rootWeightAux k froot fo fe g p v_i j H) =
        ∑ H' ∈ T1', rootWeightAux k froot fo fe g p v_i j (liftInduceSubgraph T s H') := by
    symm
    refine Finset.sum_nbij (liftInduceSubgraph T s) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro H' hH'
      obtain ⟨hH'_mem, hv'_mem⟩ := Finset.mem_filter.mp hH'
      obtain ⟨hsub', hdeg', hvi'⟩ := isSubtreeMaxDegContaining_vert_iff.mp
        (mem_subgraphFinset.mp hH'_mem)
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨mem_subgraphFinset.mpr
        (isSubtreeMaxDegContaining_vert_iff.mpr ⟨liftInduceSubgraph_isSubtree_iff.mpr hsub',
          maxDegLe_liftInduceSubgraph_iff.mpr hdeg',
          mem_verts_liftInduceSubgraph.mpr ⟨hvi, hvi'⟩⟩),
        mem_verts_liftInduceSubgraph.mpr ⟨(T.ne_of_adj huv).symm, hv'_mem⟩⟩, ?_⟩
      intro hu_mem
      exact (verts_liftInduceSubgraph_subset H' hu_mem) rfl
    · intro _ _ _ _ h
      exact liftInduceSubgraph_injective h
    · intro H hH
      obtain ⟨hH_v, hu_not⟩ := Finset.mem_filter.mp hH
      obtain ⟨hH_mem, hv_mem⟩ := Finset.mem_filter.mp hH_v
      obtain ⟨hsub, hdeg, hvi_mem⟩ := isSubtreeMaxDegContaining_vert_iff.mp
        (mem_subgraphFinset.mp hH_mem)
      have hsub_s : H.verts ⊆ s := fun x hx hxu ↦ hu_not (Set.mem_singleton_iff.mp hxu ▸ hx)
      obtain ⟨H', rfl⟩ := exists_liftInduceSubgraph_eq hsub_s
      refine ⟨H', Finset.mem_filter.mpr ⟨mem_subgraphFinset.mpr
        (isSubtreeMaxDegContaining_vert_iff.mpr ⟨liftInduceSubgraph_isSubtree_iff.mp hsub,
          maxDegLe_liftInduceSubgraph_iff.mp hdeg,
          (mem_verts_liftInduceSubgraph.mp hvi_mem).2⟩),
        (mem_verts_liftInduceSubgraph.mp hv_mem).2⟩, rfl⟩
  have hbij_T1ext_T1 :
      (∑ H₂ ∈ T1ext, rootWeightAux k froot fo fe g p v_i j H₂) =
        ∑ H₁ ∈ T1.filter (fun H₁ ↦ subgraphDegree H₁ v + 1 ≤ k),
          rootWeightAux k froot fo fe g p v_i j (attachLeaf T u v huv H₁) := by
    symm
    refine Finset.sum_nbij (attachLeaf T u v huv) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro H₁ hH₁
      obtain ⟨hH₁_T1, hdv⟩ := Finset.mem_filter.mp hH₁
      obtain ⟨hH₁_v, hu_not⟩ := Finset.mem_filter.mp hH₁_T1
      obtain ⟨hH₁_mem, hv_mem⟩ := Finset.mem_filter.mp hH₁_v
      obtain ⟨hsub₁, hdeg₁, hvi₁⟩ := isSubtreeMaxDegContaining_vert_iff.mp
        (mem_subgraphFinset.mp hH₁_mem)
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨mem_subgraphFinset.mpr
        (isSubtreeMaxDegContaining_vert_iff.mpr
          ⟨attachLeaf_isSubtree hT huv hsub₁ hv_mem,
            attachLeaf_maxDegLe huv hdeg₁ hv_mem hu_not hdv,
            by rw [attachLeaf_verts huv hv_mem]; exact Set.mem_insert_of_mem u hvi₁⟩),
        by rw [attachLeaf_verts huv hv_mem]; exact Set.mem_insert_of_mem u hv_mem⟩,
        by rw [attachLeaf_verts huv hv_mem]; exact Set.mem_insert u H₁.verts⟩
    · intro H₁ hH₁ H₂ hH₂ heq
      obtain ⟨hH₁_T1, _⟩ := Finset.mem_filter.mp hH₁
      obtain ⟨hH₁_v, hu₁⟩ := Finset.mem_filter.mp hH₁_T1
      obtain ⟨hH₁_mem, hv₁⟩ := Finset.mem_filter.mp hH₁_v
      obtain ⟨hH₂_T1, _⟩ := Finset.mem_filter.mp hH₂
      obtain ⟨hH₂_v, hu₂⟩ := Finset.mem_filter.mp hH₂_T1
      obtain ⟨hH₂_mem, hv₂⟩ := Finset.mem_filter.mp hH₂_v
      have hsub₁ := (isSubtreeMaxDegContaining_vert_iff.mp (mem_subgraphFinset.mp hH₁_mem)).1
      have hsub₂ := (isSubtreeMaxDegContaining_vert_iff.mp (mem_subgraphFinset.mp hH₂_mem)).1
      have hverts := congrArg Subgraph.verts heq
      rw [attachLeaf_verts huv hv₁, attachLeaf_verts huv hv₂] at hverts
      refine eq_of_isSubtree_verts_eq hT hsub₁ hsub₂ ?_
      ext x
      have hx := Set.ext_iff.mp hverts x
      simp only [Set.mem_insert_iff] at hx
      constructor
      · intro hx1
        rcases hx.mp (Or.inr hx1) with rfl | hx2
        · exact absurd hx1 hu₁
        · exact hx2
      · intro hx2
        rcases hx.mpr (Or.inr hx2) with rfl | hx1
        · exact absurd hx2 hu₂
        · exact hx1
    · intro H₂ hH₂
      obtain ⟨hH₂_v, hu₂⟩ := Finset.mem_filter.mp hH₂
      obtain ⟨hH₂_mem, hv₂⟩ := Finset.mem_filter.mp hH₂_v
      obtain ⟨hsub₂, hdeg₂, hvi₂⟩ := isSubtreeMaxDegContaining_vert_iff.mp
        (mem_subgraphFinset.mp hH₂_mem)
      rw [maxDegLe_def] at hdeg₂
      obtain ⟨hH₁_tree, heq⟩ := attachLeaf_deleteVerts_eq hT hu huv hsub₂ hu₂ hv₂
      let H₁ := H₂.deleteVerts {u}
      have hu₁ : u ∉ H₁.verts := fun h ↦ h.2 rfl
      have hv₁ : v ∈ H₁.verts := ⟨hv₂, (T.ne_of_adj huv).symm⟩
      have hvi₁ : v_i ∈ H₁.verts := ⟨hvi₂, hvi⟩
      have hdv : subgraphDegree H₁ v + 1 ≤ k := by
        rw [← attachLeaf_subgraphDegree_base huv hu₁, heq]
        exact hdeg₂ v hv₂
      have hdeg₁ : maxDegLe k H₁ := by
        rw [maxDegLe_def]
        intro w hw
        by_cases hwv : w = v
        · subst hwv; omega
        · have hwu : w ≠ u := fun h ↦ hu₁ (h ▸ hw)
          rw [← attachLeaf_subgraphDegree_other huv hwu hwv, heq]
          exact hdeg₂ w hw.1
      refine ⟨H₁, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨mem_subgraphFinset.mpr
          (isSubtreeMaxDegContaining_vert_iff.mpr ⟨hH₁_tree, hdeg₁, hvi₁⟩), hv₁⟩,
        hu₁⟩, hdv⟩, heq⟩
  have hbij_T1ext_T1' :
      (∑ H₂ ∈ T1ext, rootWeightAux k froot fo fe g p v_i j H₂) =
        ∑ H' ∈ T1', if subgraphDegree (liftInduceSubgraph T s H') v + 1 ≤ k then
          rootWeightAux k froot fo fe g p v_i j
            (attachLeaf T u v huv (liftInduceSubgraph T s H'))
        else 0 := by
    rw [hbij_T1ext_T1, Finset.sum_filter]
    symm
    refine Finset.sum_nbij (liftInduceSubgraph T s) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro H' hH'
      obtain ⟨hH'_mem, hv'_mem⟩ := Finset.mem_filter.mp hH'
      obtain ⟨hsub', hdeg', hvi'⟩ := isSubtreeMaxDegContaining_vert_iff.mp
        (mem_subgraphFinset.mp hH'_mem)
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨mem_subgraphFinset.mpr
        (isSubtreeMaxDegContaining_vert_iff.mpr ⟨liftInduceSubgraph_isSubtree_iff.mpr hsub',
          maxDegLe_liftInduceSubgraph_iff.mpr hdeg',
          mem_verts_liftInduceSubgraph.mpr ⟨hvi, hvi'⟩⟩),
        mem_verts_liftInduceSubgraph.mpr ⟨(T.ne_of_adj huv).symm, hv'_mem⟩⟩, ?_⟩
      intro hu_mem
      exact (verts_liftInduceSubgraph_subset H' hu_mem) rfl
    · intro _ _ _ _ h
      exact liftInduceSubgraph_injective h
    · intro H hH
      obtain ⟨hH_v, hu_not⟩ := Finset.mem_filter.mp hH
      obtain ⟨hH_mem, hv_mem⟩ := Finset.mem_filter.mp hH_v
      obtain ⟨hsub, hdeg, hvi_mem⟩ := isSubtreeMaxDegContaining_vert_iff.mp
        (mem_subgraphFinset.mp hH_mem)
      have hsub_s : H.verts ⊆ s := fun x hx hxu ↦ hu_not (Set.mem_singleton_iff.mp hxu ▸ hx)
      obtain ⟨H', rfl⟩ := exists_liftInduceSubgraph_eq hsub_s
      refine ⟨H', Finset.mem_filter.mpr ⟨mem_subgraphFinset.mpr
        (isSubtreeMaxDegContaining_vert_iff.mpr ⟨liftInduceSubgraph_isSubtree_iff.mp hsub,
          maxDegLe_liftInduceSubgraph_iff.mp hdeg,
          (mem_verts_liftInduceSubgraph.mp hvi_mem).2⟩),
        (mem_verts_liftInduceSubgraph.mp hv_mem).2⟩, rfl⟩
  have hsum_T1 :
      (∑ H ∈ T1, rootWeightAux k froot fo fe g p v_i j H) +
          (∑ H ∈ T1ext, rootWeightAux k froot fo fe g p v_i j H) =
        ∑ H' ∈ T1', rootWeightAux k froot' (bcContractOdd fo fe g u v) (bcContractEven fo fe g u v)
          (fun e ↦ g (e.map Subtype.val)) p' v_i' j H' := by
    rw [hbij_T1, hbij_T1ext_T1', ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun H' hH' ↦ ?_
    obtain ⟨hH'_mem, hv'_mem⟩ := Finset.mem_filter.mp hH'
    obtain ⟨hsub', _, hvi'⟩ := isSubtreeMaxDegContaining_vert_iff.mp
      (mem_subgraphFinset.mp hH'_mem)
    exact (rootWeightAux_liftInduce_step huv hvi k fo fe g j froot froot' p p'
      hfroot_ne hfroot_eq hp_ind hp_uv hsub' hvi' hv'_mem).symm
  rw [hsplit_S, hsplit_S', hsum_T1, hbij_T2]

end LeafContraction

/-! ### 2. Leaf-Contraction Recurrence for Odd and Even Rooted Generating Functions -/

section MainRecurrence

variable {V : Type*} {T : SimpleGraph V} {R : Type*} [CommSemiring R]

/-- Leaf-contraction invariance for the odd rooted max-`k`-degree subtree generating function
`F_{≤ k, o_j}(T; f, g; v_i)` when contracting a leaf `u ≠ v_i` onto its neighbor `v`. -/
theorem oddRootGenFun_leaf_contraction [Finite V] (hT : T.IsTree) {u v v_i : V}
    (hu : T.IsLeaf u) (huv : T.Adj u v) (hvi : v_i ≠ u) (k : ℕ)
    (fo fe : V → Fin (k + 1) → R) (g : Sym2 V → R) (j : Fin (k + 1)) [DecidableEq V] :
    oddRootGenFun T k fo fe g v_i j =
      oddRootGenFun (T.induce ({u}ᶜ : Set V)) k
        (bcContractOdd fo fe g u v) (bcContractEven fo fe g u v)
        (fun e ↦ g (e.map Subtype.val)) ⟨v_i, hvi⟩ j := by
  have hs : (T.induce ({u}ᶜ : Set V)).IsTree := isTree_induce_compl_singleton hT hu
  rw [oddRootGenFun_def, oddRootGenFun_def]
  simp_rw [oddRootWeight_eq_rootWeightAux]
  refine rootWeightAux_leaf_contraction hT hu huv hvi k fo fe g j fo
    (bcContractOdd fo fe g u v) (fun w ↦ ¬ Even (T.dist v_i w))
    (fun w ↦ ¬ Even ((T.induce ({u}ᶜ : Set V)).dist ⟨v_i, hvi⟩ w))
    (fun w hw ↦ bcContractOdd_ne fo fe g w hw) ?_
    (fun w ↦ not_congr (dist_induce_eq_of_isTree hT hs ⟨v_i, hvi⟩ w ▸ Iff.rfl)) ?_
  · rintro rfl
    have hvu : v ≠ u := (T.ne_of_adj huv).symm
    have hdist : T.dist v u = 1 := dist_eq_one_iff_adj.mpr huv.symm
    have hodd : ¬ Even (T.dist v u) := by rw [hdist]; exact Nat.not_even_one
    rw [bcContractOdd_self fo fe g hvu, bcVertFactor_pos _ _ _ _ hodd]
  · intro _
    have hdist : T.dist v u = 1 := dist_eq_one_iff_adj.mpr huv.symm
    have hnot : ¬ Even (T.dist v u) := by rw [hdist]; exact Nat.not_even_one
    have hev := even_dist_iff_of_tree hT v_i v u
    tauto

/-- Leaf-contraction invariance for the even rooted max-`k`-degree subtree generating function
`F_{≤ k, e_j}(T; f, g; v_i)` when contracting a leaf `u ≠ v_i` onto its neighbor `v`. -/
theorem evenRootGenFun_leaf_contraction [Finite V] (hT : T.IsTree) {u v v_i : V}
    (hu : T.IsLeaf u) (huv : T.Adj u v) (hvi : v_i ≠ u) (k : ℕ)
    (fo fe : V → Fin (k + 1) → R) (g : Sym2 V → R) (j : Fin (k + 1)) [DecidableEq V] :
    evenRootGenFun T k fo fe g v_i j =
      evenRootGenFun (T.induce ({u}ᶜ : Set V)) k
        (bcContractOdd fo fe g u v) (bcContractEven fo fe g u v)
        (fun e ↦ g (e.map Subtype.val)) ⟨v_i, hvi⟩ j := by
  have hs : (T.induce ({u}ᶜ : Set V)).IsTree := isTree_induce_compl_singleton hT hu
  rw [evenRootGenFun_def, evenRootGenFun_def]
  simp_rw [evenRootWeight_eq_rootWeightAux]
  refine rootWeightAux_leaf_contraction hT hu huv hvi k fo fe g j fe
    (bcContractEven fo fe g u v) (fun w ↦ Even (T.dist v_i w))
    (fun w ↦ Even ((T.induce ({u}ᶜ : Set V)).dist ⟨v_i, hvi⟩ w))
    (fun w hw ↦ bcContractEven_ne fo fe g w hw) ?_
    (fun w ↦ dist_induce_eq_of_isTree hT hs ⟨v_i, hvi⟩ w ▸ Iff.rfl) ?_
  · rintro rfl
    have hvu : v ≠ u := (T.ne_of_adj huv).symm
    have hdist : T.dist v u = 1 := dist_eq_one_iff_adj.mpr huv.symm
    have hnot : ¬ Even (T.dist v u) := by rw [hdist]; exact Nat.not_even_one
    rw [bcContractEven_self fo fe g hvu, bcVertFactor_neg_leaf _ _ _ hnot]
  · intro _
    have hdist : T.dist v u = 1 := dist_eq_one_iff_adj.mpr huv.symm
    have hnot : ¬ Even (T.dist v u) := by rw [hdist]; exact Nat.not_even_one
    have hev := even_dist_iff_of_tree hT v_i v u
    tauto

end MainRecurrence

/-! ### 3. Single-Vertex Base Cases and Graph-Isomorphism Congruence -/

section BaseAndIso

variable {V : Type*} {R : Type*} [CommSemiring R]

private lemma subgraphFinset_eq_singleton_of_subsingleton (T : SimpleGraph V) [Finite V]
    [Subsingleton V] (k : ℕ) (v_i : V) :
    subgraphFinset {H : T.Subgraph | IsSubtreeMaxDegContaining T k {v_i} H} =
      {T.singletonSubgraph v_i} := by
  ext H
  simp only [mem_subgraphFinset, Finset.mem_singleton]
  constructor
  · intro hH
    have hvi := (isSubtreeMaxDegContaining_vert_iff.mp hH).2.2
    ext x y
    · simp only [singletonSubgraph_verts, Set.mem_singleton_iff]
      exact ⟨fun _ ↦ Subsingleton.elim x v_i, fun h ↦ h ▸ hvi⟩
    · simp only [singletonSubgraph_adj]
      constructor
      · intro hadj
        have hxy : x = y := Subsingleton.elim x y
        subst hxy
        exact T.ne_of_adj (H.adj_sub hadj.symm) rfl
      · intro hbot
        exact False.elim hbot
  · rintro rfl
    exact isSubtreeMaxDegContaining_vert_iff.mpr
      ⟨Subgraph.isSubtree_singletonSubgraph T v_i,
        (isSubtreeMaxDeg_def T k _).mp (isSubtreeMaxDeg_singleton T k v_i) |>.2, by simp⟩

/-- On a single-vertex graph, the odd rooted generating function equals `fo v_i j`. -/
theorem oddRootGenFun_of_subsingleton (T : SimpleGraph V) [Finite V] [Subsingleton V]
    (k : ℕ) (fo fe : V → Fin (k + 1) → R) (g : Sym2 V → R) (v_i : V) (j : Fin (k + 1)) :
    oddRootGenFun T k fo fe g v_i j = fo v_i j := by
  rw [oddRootGenFun_def, subgraphFinset_eq_singleton_of_subsingleton, Finset.sum_singleton,
    oddRootWeight_singleton]

/-- On a single-vertex graph, the even rooted generating function equals `fe v_i j`. -/
theorem evenRootGenFun_of_subsingleton (T : SimpleGraph V) [Finite V] [Subsingleton V]
    (k : ℕ) (fo fe : V → Fin (k + 1) → R) (g : Sym2 V → R) (v_i : V) (j : Fin (k + 1)) :
    evenRootGenFun T k fo fe g v_i j = fe v_i j := by
  rw [evenRootGenFun_def, subgraphFinset_eq_singleton_of_subsingleton, Finset.sum_singleton,
    evenRootWeight_singleton]

private lemma rootWeightAux_map_iso {V' : Type*} {T : SimpleGraph V} {T' : SimpleGraph V'}
    [Finite V] [Finite V'] (e : T ≃g T') (k : ℕ)
    (froot' fo' fe' : V' → Fin (k + 1) → R) (g' : Sym2 V' → R)
    (p : V → Prop) (p' : V' → Prop) (hp : ∀ x : V, p' (e x) ↔ p x)
    (v_i : V) (j : Fin (k + 1)) (H : T.Subgraph) :
    rootWeightAux k (fun x ↦ froot' (e x)) (fun x ↦ fo' (e x)) (fun x ↦ fe' (e x))
        (fun ed ↦ g' (ed.map e)) p v_i j H =
      rootWeightAux k froot' fo' fe' g' p' (e v_i) j (H.map e.toHom) := by
  classical
  have hvert : vertFinset (H.map e.toHom) = (vertFinset H).map e.toEquiv.toEmbedding := by
    ext y
    simp only [mem_vertFinset, Subgraph.map_verts, Set.mem_image, Finset.mem_map,
      RelIso.coe_fn_toEquiv, Equiv.coe_toEmbedding]
    exact ⟨fun ⟨x, hx, h⟩ ↦ ⟨x, hx, h⟩, fun ⟨x, hx, h⟩ ↦ ⟨x, hx, h⟩⟩
  have herase : (vertFinset (H.map e.toHom)).erase (e v_i) =
      ((vertFinset H).erase v_i).map e.toEquiv.toEmbedding := by
    rw [hvert]
    ext y
    simp only [Finset.mem_erase, Finset.mem_map, RelIso.coe_fn_toEquiv, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨hy, x, hx, rfl⟩
      exact ⟨x, ⟨fun h ↦ hy (congrArg e h), hx⟩, rfl⟩
    · rintro ⟨x, ⟨hx_ne, hx⟩, rfl⟩
      exact ⟨fun h ↦ hx_ne (e.injective h), x, hx, rfl⟩
  have hedge : edgeFinset (H.map e.toHom) =
      (edgeFinset H).map ⟨Sym2.map e, Sym2.map.injective e.injective⟩ := by
    ext ed
    induction ed using Sym2.ind with | _ a' b' =>
      simp only [mem_edgeFinset, Subgraph.mem_edgeSet, Subgraph.map_adj, Finset.mem_map,
        Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨a, b, hab, rfl, rfl⟩
        exact ⟨s(a, b), hab, rfl⟩
      · rintro ⟨ed', hed', hmap⟩
        induction ed' using Sym2.ind with | _ a b =>
          change s(e a, e b) = s(a', b') at hmap
          rw [Sym2.eq_iff] at hmap
          rcases hmap with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨a, b, hed', rfl, rfl⟩
          · exact ⟨b, a, hed'.symm, rfl, rfl⟩
  have hdeg (x : V) : subgraphDegree (H.map e.toHom) (e x) = subgraphDegree H x :=
    subgraphDegree_map_embedding e.toEmbedding H x
  rw [rootWeightAux_def, rootWeightAux_def, hdeg v_i,
    herase, Finset.prod_map, hedge, Finset.prod_map]
  congr 2
  refine Finset.prod_congr rfl fun x _ ↦ ?_
  dsimp only [RelIso.coe_fn_toEquiv, Equiv.coe_toEmbedding]
  rw [hdeg x]
  have hbc : bcVertFactor (fun z ↦ fo' (e z)) (fun z ↦ fe' (e z)) x (subgraphDegree H x) (p x) =
      bcVertFactor fo' fe' (e x) (subgraphDegree H x) (p x) := by
    by_cases hpx : p x
    · rw [bcVertFactor_pos _ _ _ _ hpx, bcVertFactor_pos _ _ _ _ hpx]
    · by_cases hd1 : subgraphDegree H x = 1
      · rw [hd1, bcVertFactor_neg_leaf _ _ _ hpx, bcVertFactor_neg_leaf _ _ _ hpx]
      · rw [bcVertFactor_neg_nonleaf _ _ _ hpx hd1, bcVertFactor_neg_nonleaf _ _ _ hpx hd1]
  rw [hbc]
  exact (bcVertFactor_congr fo' fe' (e x) (subgraphDegree H x) (hp x)).symm

private lemma rootWeightAux_genFun_congr_iso {V' : Type*} {T : SimpleGraph V} {T' : SimpleGraph V'}
    [Finite V] [Finite V'] (e : T ≃g T') (k : ℕ)
    (froot' fo' fe' : V' → Fin (k + 1) → R) (g' : Sym2 V' → R)
    (p : V → Prop) (p' : V' → Prop) (hp : ∀ x : V, p' (e x) ↔ p x)
    (v_i : V) (j : Fin (k + 1)) :
    (∑ H ∈ subgraphFinset {H : T.Subgraph | IsSubtreeMaxDegContaining T k {v_i} H},
        rootWeightAux k (fun x ↦ froot' (e x)) (fun x ↦ fo' (e x)) (fun x ↦ fe' (e x))
          (fun ed ↦ g' (ed.map e)) p v_i j H) =
      ∑ H' ∈ subgraphFinset {H' : T'.Subgraph | IsSubtreeMaxDegContaining T' k {e v_i} H'},
        rootWeightAux k froot' fo' fe' g' p' (e v_i) j H' := by
  refine Finset.sum_nbij (fun H ↦ H.map e.toHom) ?_ ?_ ?_ ?_
  · intro H hH
    obtain ⟨hsub, hdeg, hvi⟩ := isSubtreeMaxDegContaining_vert_iff.mp (mem_subgraphFinset.mp hH)
    rw [maxDegLe_def] at hdeg
    refine mem_subgraphFinset.mpr (isSubtreeMaxDegContaining_vert_iff.mpr
      ⟨(isSubtree_map_embedding e.toEmbedding).mpr hsub, ?_, ⟨v_i, hvi, rfl⟩⟩)
    rw [maxDegLe_def]
    rintro y ⟨x, hx, rfl⟩
    exact (subgraphDegree_map_embedding e.toEmbedding H x).trans_le (hdeg x hx)
  · intro H₁ _ H₂ _ heq
    ext x y
    · have hv := Set.ext_iff.mp (congrArg Subgraph.verts heq) (e x)
      simp only [Subgraph.map_verts, Set.mem_image] at hv
      exact ⟨fun hx ↦ let ⟨a, ha, h⟩ := hv.mp ⟨x, hx, rfl⟩; e.injective h ▸ ha,
        fun hx ↦ let ⟨a, ha, h⟩ := hv.mpr ⟨x, hx, rfl⟩; e.injective h ▸ ha⟩
    · have ha := congrFun (congrFun (congrArg Subgraph.Adj heq) (e x)) (e y)
      have hiff : (H₁.map e.toHom).Adj (e x) (e y) ↔ (H₂.map e.toHom).Adj (e x) (e y) := by
        rw [ha]
      simp only [Subgraph.map_adj] at hiff
      exact ⟨fun hxy ↦ let ⟨a, b, hab, ha', hb'⟩ := hiff.mp ⟨x, y, hxy, rfl, rfl⟩;
          e.injective ha' ▸ e.injective hb' ▸ hab,
        fun hxy ↦ let ⟨a, b, hab, ha', hb'⟩ := hiff.mpr ⟨x, y, hxy, rfl, rfl⟩;
          e.injective ha' ▸ e.injective hb' ▸ hab⟩
  · intro H' hH'
    rw [Finset.mem_coe, mem_subgraphFinset] at hH'
    obtain ⟨hsub', hdeg', hvi'⟩ := isSubtreeMaxDegContaining_vert_iff.mp hH'
    rw [maxDegLe_def] at hdeg'
    refine ⟨H'.map e.symm.toHom, ?_, ?_⟩
    · rw [Finset.mem_coe, mem_subgraphFinset]
      refine isSubtreeMaxDegContaining_vert_iff.mpr
        ⟨(isSubtree_map_embedding e.symm.toEmbedding).mpr hsub', ?_,
          ⟨e v_i, hvi', e.symm_apply_apply v_i⟩⟩
      rw [maxDegLe_def]
      rintro x ⟨y, hy, rfl⟩
      exact (subgraphDegree_map_embedding e.symm.toEmbedding H' y).trans_le (hdeg' y hy)
    · ext a' b'
      · simp only [Subgraph.map_verts, Set.mem_image]
        exact ⟨by rintro ⟨x, ⟨y, hy, rfl⟩, rfl⟩; simpa using hy,
          fun ha' ↦ ⟨e.symm a', ⟨a', ha', rfl⟩, e.apply_symm_apply a'⟩⟩
      · simp only [Subgraph.map_adj]
        constructor
        · rintro ⟨x, y, ⟨a, b, hab, rfl, rfl⟩, rfl, rfl⟩
          simpa using hab
        · intro hab
          exact ⟨e.symm a', e.symm b', ⟨a', b', hab, rfl, rfl⟩,
            e.apply_symm_apply a', e.apply_symm_apply b'⟩
  · intro H _
    exact rootWeightAux_map_iso e k froot' fo' fe' g' p p' hp v_i j H

/-- Graph-isomorphism congruence for `oddRootGenFun` along `e : T ≃g T'`. -/
theorem oddRootGenFun_congr_iso {V' : Type*} {T : SimpleGraph V} {T' : SimpleGraph V'}
    [Finite V] [Finite V'] (e : T ≃g T') (k : ℕ)
    (fo' fe' : V' → Fin (k + 1) → R) (g' : Sym2 V' → R) (v_i : V) (j : Fin (k + 1)) :
    oddRootGenFun T k (fun x ↦ fo' (e x)) (fun x ↦ fe' (e x))
        (fun ed ↦ g' (ed.map e)) v_i j =
      oddRootGenFun T' k fo' fe' g' (e v_i) j := by
  rw [oddRootGenFun_def, oddRootGenFun_def]
  simp_rw [oddRootWeight_eq_rootWeightAux]
  exact rootWeightAux_genFun_congr_iso e k fo' fo' fe' g'
    (fun w ↦ ¬ Even (T.dist v_i w)) (fun w' ↦ ¬ Even (T'.dist (e v_i) w'))
    (fun w ↦ not_congr (e.dist_eq v_i w ▸ Iff.rfl)) v_i j

/-- Graph-isomorphism congruence for `evenRootGenFun` along `e : T ≃g T'`. -/
theorem evenRootGenFun_congr_iso {V' : Type*} {T : SimpleGraph V} {T' : SimpleGraph V'}
    [Finite V] [Finite V'] (e : T ≃g T') (k : ℕ)
    (fo' fe' : V' → Fin (k + 1) → R) (g' : Sym2 V' → R) (v_i : V) (j : Fin (k + 1)) :
    evenRootGenFun T k (fun x ↦ fo' (e x)) (fun x ↦ fe' (e x))
        (fun ed ↦ g' (ed.map e)) v_i j =
      evenRootGenFun T' k fo' fe' g' (e v_i) j := by
  rw [evenRootGenFun_def, evenRootGenFun_def]
  simp_rw [evenRootWeight_eq_rootWeightAux]
  exact rootWeightAux_genFun_congr_iso e k fe' fo' fe' g'
    (fun w ↦ Even (T.dist v_i w)) (fun w' ↦ Even (T'.dist (e v_i) w'))
    (fun w ↦ e.dist_eq v_i w ▸ Iff.rfl) v_i j

end BaseAndIso

/-! ### 4. Recursive Contraction Algorithm for Odd and Even Rooted Subtrees -/

section Algorithm4

variable {V : Type*} {T : SimpleGraph V} {R : Type*} [CommSemiring R]

private lemma card_compl_singleton_lt [Finite V] (u : V) :
    Nat.card ({u}ᶜ : Set V) < Nat.card V := by
  have h1 : ({u} : Set V).ncard + ({u}ᶜ : Set V).ncard = Nat.card V :=
    Set.ncard_add_ncard_compl {u}
  rw [Set.ncard_singleton, ← Nat.card_coe_set_eq] at h1
  omega

private noncomputable def algLeaf [Finite V] [Nontrivial V] (hT : T.IsTree) (v_i : V) : V :=
  Classical.choose (exists_isLeaf_ne hT v_i)

private lemma algLeaf_isLeaf [Finite V] [Nontrivial V] (hT : T.IsTree) (v_i : V) :
    T.IsLeaf (algLeaf hT v_i) :=
  (Classical.choose_spec (exists_isLeaf_ne hT v_i)).1

private lemma algLeaf_ne [Finite V] [Nontrivial V] (hT : T.IsTree) (v_i : V) :
    v_i ≠ algLeaf hT v_i :=
  (Classical.choose_spec (exists_isLeaf_ne hT v_i)).2.symm

private noncomputable def algNeighbor [Finite V] [Nontrivial V] (hT : T.IsTree) (v_i : V) : V :=
  Classical.choose (algLeaf_isLeaf hT v_i).exists

private lemma algNeighbor_adj [Finite V] [Nontrivial V] (hT : T.IsTree) (v_i : V) :
    T.Adj (algLeaf hT v_i) (algNeighbor hT v_i) :=
  Classical.choose_spec (algLeaf_isLeaf hT v_i).exists

/-- Recursive leaf-contraction algorithm computing `F_{≤ k, o_j}(T; f, g; v_i)` by repeatedly
eliminating a pendant vertex `u ≠ v_i` until a single vertex remains. -/
noncomputable def algOddRootGenFun {V : Type*} (T : SimpleGraph V) [Finite V] (hT : T.IsTree)
    (k : ℕ) (fo fe : V → Fin (k + 1) → R) (g : Sym2 V → R) (v_i : V) (j : Fin (k + 1)) : R :=
  let _ := Classical.propDecidable (Nontrivial V)
  if hnt : Nontrivial V then
    let _ := Classical.decEq V
    algOddRootGenFun (T.induce ({algLeaf hT v_i}ᶜ : Set V))
      (isTree_induce_compl_singleton hT (algLeaf_isLeaf hT v_i)) k
      (bcContractOdd fo fe g (algLeaf hT v_i) (algNeighbor hT v_i))
      (bcContractEven fo fe g (algLeaf hT v_i) (algNeighbor hT v_i))
      (fun e ↦ g (e.map Subtype.val)) ⟨v_i, algLeaf_ne hT v_i⟩ j
  else fo v_i j
termination_by Nat.card V
decreasing_by
  exact card_compl_singleton_lt (algLeaf hT v_i)

/-- Recursive leaf-contraction algorithm computing `F_{≤ k, e_j}(T; f, g; v_i)` by repeatedly
eliminating a pendant vertex `u ≠ v_i` until a single vertex remains. -/
noncomputable def algEvenRootGenFun {V : Type*} (T : SimpleGraph V) [Finite V] (hT : T.IsTree)
    (k : ℕ) (fo fe : V → Fin (k + 1) → R) (g : Sym2 V → R) (v_i : V) (j : Fin (k + 1)) : R :=
  let _ := Classical.propDecidable (Nontrivial V)
  if hnt : Nontrivial V then
    let _ := Classical.decEq V
    algEvenRootGenFun (T.induce ({algLeaf hT v_i}ᶜ : Set V))
      (isTree_induce_compl_singleton hT (algLeaf_isLeaf hT v_i)) k
      (bcContractOdd fo fe g (algLeaf hT v_i) (algNeighbor hT v_i))
      (bcContractEven fo fe g (algLeaf hT v_i) (algNeighbor hT v_i))
      (fun e ↦ g (e.map Subtype.val)) ⟨v_i, algLeaf_ne hT v_i⟩ j
  else fe v_i j
termination_by Nat.card V
decreasing_by
  exact card_compl_singleton_lt (algLeaf hT v_i)

/-- Single-vertex base unfolding for `algOddRootGenFun`. -/
theorem algOddRootGenFun_of_subsingleton (T : SimpleGraph V) [Finite V] [Subsingleton V]
    (hT : T.IsTree) (k : ℕ) (fo fe : V → Fin (k + 1) → R) (g : Sym2 V → R)
    (v_i : V) (j : Fin (k + 1)) :
    algOddRootGenFun T hT k fo fe g v_i j = fo v_i j := by
  classical
  rw [algOddRootGenFun, dite_eq_right_iff.mpr (fun h ↦ absurd h (not_nontrivial V))]

/-- Single-vertex base unfolding for `algEvenRootGenFun`. -/
theorem algEvenRootGenFun_of_subsingleton (T : SimpleGraph V) [Finite V] [Subsingleton V]
    (hT : T.IsTree) (k : ℕ) (fo fe : V → Fin (k + 1) → R) (g : Sym2 V → R)
    (v_i : V) (j : Fin (k + 1)) :
    algEvenRootGenFun T hT k fo fe g v_i j = fe v_i j := by
  classical
  rw [algEvenRootGenFun, dite_eq_right_iff.mpr (fun h ↦ absurd h (not_nontrivial V))]

/-- Inductive step unfolding for `algOddRootGenFun` on a nontrivial tree. -/
theorem algOddRootGenFun_of_nontrivial (T : SimpleGraph V) [Finite V] [hnt : Nontrivial V]
    (hT : T.IsTree) (k : ℕ) (fo fe : V → Fin (k + 1) → R) (g : Sym2 V → R)
    (v_i : V) (j : Fin (k + 1)) :
    ∃ (u v : V) (hu : T.IsLeaf u) (_ : T.Adj u v) (hvi : v_i ≠ u),
      let _ := Classical.decEq V
      algOddRootGenFun T hT k fo fe g v_i j =
        algOddRootGenFun (T.induce ({u}ᶜ : Set V)) (isTree_induce_compl_singleton hT hu) k
          (bcContractOdd fo fe g u v) (bcContractEven fo fe g u v)
          (fun e ↦ g (e.map Subtype.val)) ⟨v_i, hvi⟩ j := by
  classical
  refine ⟨algLeaf hT v_i, algNeighbor hT v_i, algLeaf_isLeaf hT v_i,
    algNeighbor_adj hT v_i, algLeaf_ne hT v_i, ?_⟩
  rw [algOddRootGenFun]
  split_ifs
  rfl

/-- Inductive step unfolding for `algEvenRootGenFun` on a nontrivial tree. -/
theorem algEvenRootGenFun_of_nontrivial (T : SimpleGraph V) [Finite V] [hnt : Nontrivial V]
    (hT : T.IsTree) (k : ℕ) (fo fe : V → Fin (k + 1) → R) (g : Sym2 V → R)
    (v_i : V) (j : Fin (k + 1)) :
    ∃ (u v : V) (hu : T.IsLeaf u) (_ : T.Adj u v) (hvi : v_i ≠ u),
      let _ := Classical.decEq V
      algEvenRootGenFun T hT k fo fe g v_i j =
        algEvenRootGenFun (T.induce ({u}ᶜ : Set V)) (isTree_induce_compl_singleton hT hu) k
          (bcContractOdd fo fe g u v) (bcContractEven fo fe g u v)
          (fun e ↦ g (e.map Subtype.val)) ⟨v_i, hvi⟩ j := by
  classical
  refine ⟨algLeaf hT v_i, algNeighbor hT v_i, algLeaf_isLeaf hT v_i,
    algNeighbor_adj hT v_i, algLeaf_ne hT v_i, ?_⟩
  rw [algEvenRootGenFun]
  split_ifs
  rfl

/-- Correctness of `algOddRootGenFun`: it equals `oddRootGenFun T k fo fe g v_i j` on every finite
tree. -/
theorem algOddRootGenFun_eq {V : Type*} (T : SimpleGraph V) [Finite V] (hT : T.IsTree) (k : ℕ)
    (fo fe : V → Fin (k + 1) → R) (g : Sym2 V → R) (v_i : V) (j : Fin (k + 1)) :
    algOddRootGenFun T hT k fo fe g v_i j = oddRootGenFun T k fo fe g v_i j := by
  classical
  by_cases hnt : Nontrivial V
  · obtain ⟨u, v, hu, huv, hvi, hunf⟩ := algOddRootGenFun_of_nontrivial T hT k fo fe g v_i j
    have ih := algOddRootGenFun_eq (T.induce ({u}ᶜ : Set V))
      (isTree_induce_compl_singleton hT hu) k
      (bcContractOdd fo fe g u v) (bcContractEven fo fe g u v)
      (fun e ↦ g (e.map Subtype.val)) ⟨v_i, hvi⟩ j
    rw [hunf, ih, oddRootGenFun_leaf_contraction hT hu huv hvi]
  · have _ : Subsingleton V := not_nontrivial_iff_subsingleton.mp hnt
    rw [algOddRootGenFun_of_subsingleton, oddRootGenFun_of_subsingleton]
termination_by Nat.card V
decreasing_by
  exact card_compl_singleton_lt u

/-- Correctness of `algEvenRootGenFun`: it equals `evenRootGenFun T k fo fe g v_i j` on every
finite tree. -/
theorem algEvenRootGenFun_eq {V : Type*} (T : SimpleGraph V) [Finite V] (hT : T.IsTree) (k : ℕ)
    (fo fe : V → Fin (k + 1) → R) (g : Sym2 V → R) (v_i : V) (j : Fin (k + 1)) :
    algEvenRootGenFun T hT k fo fe g v_i j = evenRootGenFun T k fo fe g v_i j := by
  classical
  by_cases hnt : Nontrivial V
  · obtain ⟨u, v, hu, huv, hvi, hunf⟩ := algEvenRootGenFun_of_nontrivial T hT k fo fe g v_i j
    have ih := algEvenRootGenFun_eq (T.induce ({u}ᶜ : Set V))
      (isTree_induce_compl_singleton hT hu) k
      (bcContractOdd fo fe g u v) (bcContractEven fo fe g u v)
      (fun e ↦ g (e.map Subtype.val)) ⟨v_i, hvi⟩ j
    rw [hunf, ih, evenRootGenFun_leaf_contraction hT hu huv hvi]
  · have _ : Subsingleton V := not_nontrivial_iff_subsingleton.mp hnt
    rw [algEvenRootGenFun_of_subsingleton, evenRootGenFun_of_subsingleton]
termination_by Nat.card V
decreasing_by
  exact card_compl_singleton_lt u

/-- Leaf-contraction invariance of `algOddRootGenFun` along any leaf `u ≠ v_i`. -/
theorem algOddRootGenFun_leaf_contraction [Finite V] (hT : T.IsTree) {u v v_i : V}
    (hu : T.IsLeaf u) (huv : T.Adj u v) (hvi : v_i ≠ u) (k : ℕ)
    (fo fe : V → Fin (k + 1) → R) (g : Sym2 V → R) (j : Fin (k + 1)) [DecidableEq V] :
    algOddRootGenFun T hT k fo fe g v_i j =
      algOddRootGenFun (T.induce ({u}ᶜ : Set V)) (isTree_induce_compl_singleton hT hu) k
        (bcContractOdd fo fe g u v) (bcContractEven fo fe g u v)
        (fun e ↦ g (e.map Subtype.val)) ⟨v_i, hvi⟩ j := by
  rw [algOddRootGenFun_eq, algOddRootGenFun_eq]
  exact oddRootGenFun_leaf_contraction hT hu huv hvi k fo fe g j

/-- Leaf-contraction invariance of `algEvenRootGenFun` along any leaf `u ≠ v_i`. -/
theorem algEvenRootGenFun_leaf_contraction [Finite V] (hT : T.IsTree) {u v v_i : V}
    (hu : T.IsLeaf u) (huv : T.Adj u v) (hvi : v_i ≠ u) (k : ℕ)
    (fo fe : V → Fin (k + 1) → R) (g : Sym2 V → R) (j : Fin (k + 1)) [DecidableEq V] :
    algEvenRootGenFun T hT k fo fe g v_i j =
      algEvenRootGenFun (T.induce ({u}ᶜ : Set V)) (isTree_induce_compl_singleton hT hu) k
        (bcContractOdd fo fe g u v) (bcContractEven fo fe g u v)
        (fun e ↦ g (e.map Subtype.val)) ⟨v_i, hvi⟩ j := by
  rw [algEvenRootGenFun_eq, algEvenRootGenFun_eq]
  exact evenRootGenFun_leaf_contraction hT hu huv hvi k fo fe g j

/-- On initial weights `(1, 0, ..., 0; y, 0, ..., 0)`, `algOddRootGenFun` computes the restricted
odd rooted generating function over `S_{≤ k, o_j}(T; v_i)`. -/
theorem algOddRootGenFun_init_eq_restricted (T : SimpleGraph V) [Finite V] (hT : T.IsTree)
    (k : ℕ) (v_i : V) (j : Fin (k + 1)) (y : R) (g : Sym2 V → R) :
    algOddRootGenFun T hT k (fun _ ↦ initVec k 1) (fun _ ↦ initVec k y) g v_i j =
      oddRootGenFunRestricted T k (fun _ ↦ initVec k 1) (fun _ ↦ initVec k y) g v_i j := by
  rw [algOddRootGenFun_eq, oddRootGenFun_init_eq_restricted]

/-- On initial weights `(1, 0, ..., 0; y, 0, ..., 0)`, `algEvenRootGenFun` computes the restricted
even rooted generating function over `S_{≤ k, e_j}(T; v_i)`. -/
theorem algEvenRootGenFun_init_eq_restricted (T : SimpleGraph V) [Finite V] (hT : T.IsTree)
    (k : ℕ) (v_i : V) (j : Fin (k + 1)) (y : R) (g : Sym2 V → R) :
    algEvenRootGenFun T hT k (fun _ ↦ initVec k 1) (fun _ ↦ initVec k y) g v_i j =
      evenRootGenFunRestricted T k (fun _ ↦ initVec k 1) (fun _ ↦ initVec k y) g v_i j := by
  rw [algEvenRootGenFun_eq, evenRootGenFun_init_eq_restricted]

/-- On initial weights `(1, 0, ..., 0; 1, 0, ..., 0)` and `g = 1`, `algOddRootGenFun` counts
`|S_{≤ k, o_j}(T; v_i)|`. -/
theorem algOddRootGenFun_init_eq_card (T : SimpleGraph V) [Finite V] (hT : T.IsTree)
    (k : ℕ) (v_i : V) (j : Fin (k + 1)) :
    algOddRootGenFun (R := R) T hT k (fun _ ↦ initVec k 1) (fun _ ↦ initVec k 1)
        (fun _ ↦ 1) v_i j =
      ((subgraphFinset {H : T.Subgraph | IsOddRootedSubtree T k v_i j.1 H}).card : R) := by
  rw [algOddRootGenFun_eq, oddRootGenFun_init_eq_card]

/-- On initial weights `(1, 0, ..., 0; 1, 0, ..., 0)` and `g = 1`, `algEvenRootGenFun` counts
`|S_{≤ k, e_j}(T; v_i)|`. -/
theorem algEvenRootGenFun_init_eq_card (T : SimpleGraph V) [Finite V] (hT : T.IsTree)
    (k : ℕ) (v_i : V) (j : Fin (k + 1)) :
    algEvenRootGenFun (R := R) T hT k (fun _ ↦ initVec k 1) (fun _ ↦ initVec k 1)
        (fun _ ↦ 1) v_i j =
      ((subgraphFinset {H : T.Subgraph | IsEvenRootedSubtree T k v_i j.1 H}).card : R) := by
  rw [algEvenRootGenFun_eq, evenRootGenFun_init_eq_card]

end Algorithm4

end Papers.arxiv_2110_03307
