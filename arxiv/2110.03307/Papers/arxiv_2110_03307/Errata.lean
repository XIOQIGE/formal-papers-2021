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

public import Papers.arxiv_2110_03307.SubtreeTheorems
public import Papers.arxiv_2110_03307.BCOddEvenTheorems
public import Papers.arxiv_2110_03307.BCContraction
public import Papers.arxiv_2110_03307.BCEdgeSplit
public import Papers.arxiv_2110_03307.BCAlgorithms
public import Mathlib.Combinatorics.SimpleGraph.Hasse

import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Finset.Card

/-!
# Concrete Counterexamples for Source Discrepancies and Non-Vacuity Witness

Formalizes concrete, standard-Lean-axioms counterexamples on path trees `SimpleGraph.pathGraph n`
for Errata 1, 2, and 3 of `ESandBCsdegk.tex` (`arXiv:2110.03307v1`),
together with a constructive non-vacuity witness showing that all hypotheses of Theorems 3.1–3.3
and 4.1–4.4 are simultaneously inhabited on the 4-vertex path tree `pathGraph 4`.

## Main declarations

- **Erratum 1a (Sec. 2, L186–190)**: `erratum1a_isOddRootedSubtreeLit_deg_one_false`,
  `erratum1a_isOddRootedSubtree_repaired_inhabited`.
- **Erratum 1b (Sec. 2, L244–246)**: `erratum1b_oddRootGenFun_ne_restricted`,
  `erratum1b_evenRootGenFun_ne_restricted`.
- **Erratum 2 (Sec. 2, L269, L274 & Sec. 5, Thms 5.2–5.4, L830–854)**:
  `erratum2_bcGenFunLitTwoVerts_leaf_contraction_false`, `erratum2_bcGenFunLit_edge_split_false`,
  `erratum2_bcGenFunLitVert_edge_split_false`.
- **Erratum 3 (Sec. 4, Alg. 3 Step 4, L509)**: `erratum3_alg3_step4_literal_false`.
- **Non-vacuity witnesses**: `nonvacuity_tree_contraction_and_edge_split`,
  `nonvacuity_eq_path_even`.
-/

public section

namespace Papers.arxiv_2110_03307

open SimpleGraph

/-! ### Private Path Helpers -/

section PathHelpers

private lemma fin2_cases (x : Fin 2) : x = 0 ∨ x = 1 := by
  rcases x with ⟨_ | _ | k, hk⟩
  · exact Or.inl rfl
  · exact Or.inr rfl
  · omega

private lemma fin3_cases (x : Fin 3) : x = 0 ∨ x = 1 ∨ x = 2 := by
  rcases x with ⟨_ | _ | _ | k, hk⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)
  · omega

private lemma fin4_cases (x : Fin 4) : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by
  rcases x with ⟨_ | _ | _ | _ | k, hk⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr rfl))
  · omega

private lemma isTree_pathGraph2 : (pathGraph 2).IsTree := isTree_pathGraph.mpr (by decide)
private lemma isTree_pathGraph3 : (pathGraph 3).IsTree := isTree_pathGraph.mpr (by decide)
private lemma isTree_pathGraph4 : (pathGraph 4).IsTree := isTree_pathGraph.mpr (by decide)

private lemma isSubtree_top_of_isTree {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) :
    (⊤ : T.Subgraph).IsSubtree := Subgraph.isSubtree_top_iff.mpr hT

private lemma adj_pathGraph2_01 : (pathGraph 2).Adj 0 1 := pathGraph_adj.mpr (Or.inl rfl)
private lemma adj_pathGraph3_01 : (pathGraph 3).Adj 0 1 := pathGraph_adj.mpr (Or.inl rfl)
private lemma adj_pathGraph3_12 : (pathGraph 3).Adj 1 2 := pathGraph_adj.mpr (Or.inl rfl)
private lemma adj_pathGraph4_01 : (pathGraph 4).Adj 0 1 := pathGraph_adj.mpr (Or.inl rfl)
private lemma adj_pathGraph4_12 : (pathGraph 4).Adj 1 2 := pathGraph_adj.mpr (Or.inl rfl)
private lemma adj_pathGraph4_23 : (pathGraph 4).Adj 2 3 := pathGraph_adj.mpr (Or.inl rfl)

private lemma dist_pathGraph2_01 : (pathGraph 2).dist 0 1 = 1 :=
  dist_eq_one_iff_adj.mpr adj_pathGraph2_01

private lemma subgraphDegree_top_pathGraph2_zero :
    subgraphDegree (⊤ : (pathGraph 2).Subgraph) 0 = 1 := by
  have hnb : (⊤ : (pathGraph 2).Subgraph).neighborSet 0 = {1} := by
    ext x; rcases fin2_cases x with rfl | rfl <;> simp [pathGraph_adj]
  rw [subgraphDegree_def, hnb, Set.ncard_singleton]

private lemma subgraphDegree_top_pathGraph2_one :
    subgraphDegree (⊤ : (pathGraph 2).Subgraph) 1 = 1 := by
  have hnb : (⊤ : (pathGraph 2).Subgraph).neighborSet 1 = {0} := by
    ext x; rcases fin2_cases x with rfl | rfl <;> simp [pathGraph_adj]
  rw [subgraphDegree_def, hnb, Set.ncard_singleton]

private lemma isSubtreeMaxDeg_top_pathGraph2 : IsSubtreeMaxDeg (pathGraph 2) 2 ⊤ := by
  rw [isSubtreeMaxDeg_def, maxDegLe_def]
  refine ⟨isSubtree_top_of_isTree isTree_pathGraph2, fun v _ ↦ ?_⟩
  rcases fin2_cases v with rfl | rfl
  · rw [subgraphDegree_top_pathGraph2_zero]; omega
  · rw [subgraphDegree_top_pathGraph2_one]; omega

private lemma subgraphFinset_pathGraph2_containing_zero :
    @subgraphFinset _ (pathGraph 2) _
      {H : (pathGraph 2).Subgraph | IsSubtreeMaxDegContaining (pathGraph 2) 2 {0} H} =
      let _ := Classical.decEq (pathGraph 2).Subgraph
      {(pathGraph 2).singletonSubgraph 0, ⊤} := by
  classical
  ext H
  simp only [mem_subgraphFinset, Set.mem_ofPred_eq, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hH
    obtain ⟨hsub, h0⟩ := (isSubtreeMaxDegContaining_def _ _ _ _).mp hH
    have htree : H.IsSubtree := ((isSubtreeMaxDeg_def _ _ _).mp hsub).1
    have h0' : (0 : Fin 2) ∈ H.verts := h0 (Set.mem_singleton 0)
    by_cases h1 : (1 : Fin 2) ∈ H.verts
    · right
      refine eq_of_isSubtree_verts_eq isTree_pathGraph2 htree
        (isSubtree_top_of_isTree isTree_pathGraph2) ?_
      ext x; rcases fin2_cases x with rfl | rfl <;> simp [h0', h1]
    · left
      refine eq_of_isSubtree_verts_eq isTree_pathGraph2 htree
        (Subgraph.isSubtree_singletonSubgraph _ 0) ?_
      ext x; rcases fin2_cases x with rfl | rfl <;> simp [h0', h1]
  · rintro (rfl | rfl)
    · exact (isSubtreeMaxDegContaining_def _ _ _ _).mpr
        ⟨isSubtreeMaxDeg_singleton (pathGraph 2) 2 0, by simp⟩
    · exact (isSubtreeMaxDegContaining_def _ _ _ _).mpr ⟨isSubtreeMaxDeg_top_pathGraph2, by simp⟩

private lemma singletonSubgraph_pathGraph2_ne_top :
    (pathGraph 2).singletonSubgraph 0 ≠ (⊤ : (pathGraph 2).Subgraph) := by
  intro h
  have h1 : (1 : Fin 2) ∈ ((pathGraph 2).singletonSubgraph 0).verts := by rw [h]; trivial
  simp at h1

private lemma edgeFinset_top_pathGraph2 :
    edgeFinset (⊤ : (pathGraph 2).Subgraph) = {s(0, 1)} := by
  ext e
  induction e using Sym2.ind with | _ a b =>
    rcases fin2_cases a with rfl | rfl <;> rcases fin2_cases b with rfl | rfl <;>
      simp [mem_edgeFinset, pathGraph_adj]

private lemma oddRootWeight_top_pathGraph2 (fo fe : Fin 2 → Fin 3 → ℕ)
    (g : Sym2 (Fin 2) → ℕ) :
    oddRootWeight (T := pathGraph 2) 2 fo fe g 0 ⟨1, by omega⟩
      (⊤ : (pathGraph 2).Subgraph) = fo 0 0 * (fe 1 0 + fe 1 1) * g s(0, 1) := by
  classical
  rw [oddRootWeight_def, subgraphDegree_top_pathGraph2_zero]
  have heval : evalShift (fo 0) ⟨1, by omega⟩ 1 = fo 0 0 := by rw [evalShift_def]; simp
  have hv : (vertFinset (⊤ : (pathGraph 2).Subgraph)).erase 0 = {1} := by
    ext x; rcases fin2_cases x with rfl | rfl <;> simp [mem_vertFinset]
  have hodd : ¬ Even ((pathGraph 2).dist 0 1) := by rw [dist_pathGraph2_01]; decide
  have hsum : sumLe (fe 1) 1 = fe 1 0 + fe 1 1 := by rw [sumLe_def, Fin.sum_univ_three]; simp
  rw [heval, hv, Finset.prod_singleton, subgraphDegree_top_pathGraph2_one,
    bcVertFactor_pos _ _ _ _ hodd, hsum, edgeFinset_top_pathGraph2, Finset.prod_singleton]

private lemma evenRootWeight_top_pathGraph2 (fo fe : Fin 2 → Fin 3 → ℕ)
    (g : Sym2 (Fin 2) → ℕ) :
    evenRootWeight (T := pathGraph 2) 2 fo fe g 0 ⟨1, by omega⟩
      (⊤ : (pathGraph 2).Subgraph) = fe 0 0 * fo 1 1 * g s(0, 1) := by
  classical
  rw [evenRootWeight_def, subgraphDegree_top_pathGraph2_zero]
  have heval : evalShift (fe 0) ⟨1, by omega⟩ 1 = fe 0 0 := by rw [evalShift_def]; simp
  have hv : (vertFinset (⊤ : (pathGraph 2).Subgraph)).erase 0 = {1} := by
    ext x; rcases fin2_cases x with rfl | rfl <;> simp [mem_vertFinset]
  have hnoteven : ¬ Even ((pathGraph 2).dist 0 1) := by rw [dist_pathGraph2_01]; decide
  have hsum : sumPosLe (fo 1) 1 = fo 1 1 := by
    rw [sumPosLe_def, Fin.sum_univ_three]
    simp
  rw [heval, hv, Finset.prod_singleton, subgraphDegree_top_pathGraph2_one,
    bcVertFactor_neg_leaf _ _ _ hnoteven, hsum, edgeFinset_top_pathGraph2, Finset.prod_singleton]

private lemma not_isBCSubtree_pathGraph2 (H : (pathGraph 2).Subgraph) :
    ¬ IsBCSubtree (pathGraph 2) H := by
  rw [isBCSubtree_def]
  rintro ⟨htree, hcard, heven⟩
  have hv_eq : H.verts = Set.univ := by
    ext x
    simp only [Set.mem_univ, iff_true]
    by_contra hx
    have hlt : H.verts.ncard ≤ 1 := by
      rcases fin2_cases x with rfl | rfl
      · have hsub1 : H.verts ⊆ ({1} : Set (Fin 2)) := fun y hy ↦ by
          rcases fin2_cases y with rfl | rfl
          · exact absurd hy hx
          · rfl
        exact (Set.ncard_le_ncard hsub1).trans (by simp)
      · have hsub0 : H.verts ⊆ ({0} : Set (Fin 2)) := fun y hy ↦ by
          rcases fin2_cases y with rfl | rfl
          · rfl
          · exact absurd hy hx
        exact (Set.ncard_le_ncard hsub0).trans (by simp)
    omega
  have hH_top : H = ⊤ :=
    eq_of_isSubtree_verts_eq isTree_pathGraph2 htree
      (isSubtree_top_of_isTree isTree_pathGraph2) hv_eq
  subst hH_top
  have hev := heven 0 trivial 1 trivial
    subgraphDegree_top_pathGraph2_zero subgraphDegree_top_pathGraph2_one
  rw [dist_pathGraph2_01] at hev
  exact absurd hev (by decide)

private lemma ncard_le_one_of_subsingleton {V : Type*} [Subsingleton V] (s : Set V) :
    s.ncard ≤ 1 := by
  by_cases hs : s.Nonempty
  · obtain ⟨x, hx⟩ := hs
    have heq : s = {x} := Set.ext fun y ↦ ⟨fun _ ↦ Subsingleton.elim y x, fun h ↦ h ▸ hx⟩
    rw [heq, Set.ncard_singleton]
  · rw [Set.not_nonempty_iff_eq_empty.mp hs, Set.ncard_empty]
    exact Nat.zero_le 1

private lemma bcGenFunLit_subsingleton_eq_zero {V : Type*} [Finite V] [Subsingleton V]
    (T : SimpleGraph V) (k : ℕ) (fo fe : V → Fin (k + 1) → ℕ) (g : Sym2 V → ℕ) :
    bcGenFunLit T k fo fe g = 0 := by
  have hset : subgraphFinset {H : T.Subgraph | IsBCSubtreeMaxDeg T k H} = ∅ := by
    ext H
    simp only [mem_subgraphFinset, Set.mem_ofPred_eq, Finset.notMem_empty, iff_false]
    intro hH
    have hbc := ((isBCSubtreeMaxDeg_def T k H).mp hH).1
    have hcard : 2 ≤ H.verts.ncard := ((isBCSubtree_def T H).mp hbc).2.1
    have hle : H.verts.ncard ≤ 1 := ncard_le_one_of_subsingleton H.verts
    omega
  rw [bcGenFunLit_def, hset, Finset.sum_empty]

private lemma bcGenFunLitVert_subsingleton_eq_zero {V : Type*} [Finite V] [Subsingleton V]
    (T : SimpleGraph V) (k : ℕ) (fo fe : V → Fin (k + 1) → ℕ) (g : Sym2 V → ℕ) (v : V) :
    bcGenFunLitVert T k fo fe g v = 0 := by
  have hset : subgraphFinset {H : T.Subgraph | IsBCSubtreeMaxDegContaining T k {v} H} = ∅ := by
    ext H
    simp only [mem_subgraphFinset, Set.mem_ofPred_eq, Finset.notMem_empty, iff_false]
    intro hH
    have hbc_deg := ((isBCSubtreeMaxDegContaining_def T k {v} H).mp hH).1
    have hbc := ((isBCSubtreeMaxDeg_def T k H).mp hbc_deg).1
    have hcard : 2 ≤ H.verts.ncard := ((isBCSubtree_def T H).mp hbc).2.1
    have hle : H.verts.ncard ≤ 1 := ncard_le_one_of_subsingleton H.verts
    omega
  rw [bcGenFunLitVert_def, bcGenFunLitContaining_def, hset, Finset.sum_empty]

private lemma bcGenFun_subsingleton_eq_zero {V : Type*} [Finite V] [Subsingleton V]
    (T : SimpleGraph V) (k : ℕ) (fo fe : V → Fin (k + 1) → ℕ) (g : Sym2 V → ℕ) :
    bcGenFun T k fo fe g = 0 := by
  have hset : subgraphFinset {H : T.Subgraph | IsSubtreeMaxDeg T k H ∧ 2 ≤ H.verts.ncard} = ∅ := by
    ext H
    simp only [mem_subgraphFinset, Set.mem_ofPred_eq, Finset.notMem_empty, iff_false]
    intro hH
    have hle : H.verts.ncard ≤ 1 := ncard_le_one_of_subsingleton H.verts
    omega
  rw [bcGenFun_def, hset, Finset.sum_empty]

private lemma bcGenFunVert_subsingleton_eq_zero {V : Type*} [Finite V] [Subsingleton V]
    (T : SimpleGraph V) (k : ℕ) (fo fe : V → Fin (k + 1) → ℕ) (g : Sym2 V → ℕ) (v : V) :
    bcGenFunVert T k fo fe g v = 0 := by
  have hset : subgraphFinset {H : T.Subgraph |
      IsSubtreeMaxDegContaining T k {v} H ∧ 2 ≤ H.verts.ncard} = ∅ := by
    ext H
    simp only [mem_subgraphFinset, Set.mem_ofPred_eq, Finset.notMem_empty, iff_false]
    intro hH
    have hle : H.verts.ncard ≤ 1 := ncard_le_one_of_subsingleton H.verts
    omega
  rw [bcGenFunVert_def, bcGenFunContaining_def, hset, Finset.sum_empty]

private lemma subsingleton_sector_pathGraph2_10 : Subsingleton (isTree_pathGraph2.sector 1 0) := by
  refine ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ ?_⟩
  have hdisj := disjoint_sector_sector isTree_pathGraph2 adj_pathGraph2_01
  have h1 : (1 : Fin 2) ∉ isTree_pathGraph2.sector 1 0 := fun h1 ↦
    Set.disjoint_left.mp hdisj h1 (isTree_pathGraph2.self_mem_sector 0 1)
  rcases fin2_cases x with rfl | rfl <;> rcases fin2_cases y with rfl | rfl
  · rfl
  · exact absurd hy h1
  · exact absurd hx h1
  · exact absurd hx h1

private lemma subsingleton_sector_pathGraph2_01 : Subsingleton (isTree_pathGraph2.sector 0 1) := by
  refine ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ ?_⟩
  have hdisj := disjoint_sector_sector isTree_pathGraph2 adj_pathGraph2_01
  have h0 : (0 : Fin 2) ∉ isTree_pathGraph2.sector 0 1 := fun h0 ↦
    Set.disjoint_left.mp hdisj (isTree_pathGraph2.self_mem_sector 1 0) h0
  rcases fin2_cases x with rfl | rfl <;> rcases fin2_cases y with rfl | rfl
  · exact absurd hx h0
  · exact absurd hx h0
  · exact absurd hy h0
  · rfl

private lemma bcGenFun_pathGraph2_contracted_eq_one :
    let fo : Fin 2 → Fin 3 → ℕ :=
      fun v ↦ if v = 0 then fun i ↦ if i.1 ≤ 1 then 1 else 0 else initVec 2 1
    let fe : Fin 2 → Fin 3 → ℕ := fun _ ↦ initVec 2 1
    let g : Sym2 (Fin 2) → ℕ := fun _ ↦ 1
    bcGenFun (pathGraph 2) 2 fo fe g = 1 := by
  intro fo fe g
  have hset : subgraphFinset {H : (pathGraph 2).Subgraph |
      IsSubtreeMaxDeg (pathGraph 2) 2 H ∧ 2 ≤ H.verts.ncard} = {⊤} := by
    ext H
    simp only [mem_subgraphFinset, Set.mem_ofPred_eq, Finset.mem_singleton]
    constructor
    · rintro ⟨hsub, hcard⟩
      have htree : H.IsSubtree := ((isSubtreeMaxDeg_def _ 2 H).mp hsub).1
      have hv0 : (0 : Fin 2) ∈ H.verts := by
        by_contra h0
        have hsub1 : H.verts ⊆ ({1} : Set (Fin 2)) := fun x hx ↦ by
          rcases fin2_cases x with rfl | rfl
          · exact absurd hx h0
          · rfl
        have hle : H.verts.ncard ≤ 1 := (Set.ncard_le_ncard hsub1).trans (by simp)
        omega
      have hv1 : (1 : Fin 2) ∈ H.verts := by
        by_contra h1
        have hsub0 : H.verts ⊆ ({0} : Set (Fin 2)) := fun x hx ↦ by
          rcases fin2_cases x with rfl | rfl
          · rfl
          · exact absurd hx h1
        have hle : H.verts.ncard ≤ 1 := (Set.ncard_le_ncard hsub0).trans (by simp)
        omega
      refine eq_of_isSubtree_verts_eq isTree_pathGraph2 htree
        (isSubtree_top_of_isTree isTree_pathGraph2) ?_
      ext x; rcases fin2_cases x with rfl | rfl <;> simp [hv0, hv1]
    · rintro rfl
      refine ⟨isSubtreeMaxDeg_top_pathGraph2, ?_⟩
      have hnt : ({0, 1} : Set (Fin 2)).Nontrivial := ⟨0, by simp, 1, by simp, by decide⟩
      have h1 : 1 < ({0, 1} : Set (Fin 2)).ncard := Set.one_lt_ncard_iff_nontrivial.mpr hnt
      have h2 : ({0, 1} : Set (Fin 2)).ncard ≤ (⊤ : (pathGraph 2).Subgraph).verts.ncard :=
        Set.ncard_le_ncard (fun x _ ↦ trivial)
      omega
  rw [bcGenFun_def, hset, Finset.sum_singleton,
    bcWeight_eq_of_base isTree_pathGraph2 2 fo fe g ⟨0, trivial⟩ 0]
  have hv : vertFinset (⊤ : (pathGraph 2).Subgraph) = {0, 1} := by
    ext x; rcases fin2_cases x with rfl | rfl <;> simp [mem_vertFinset]
  have hnotev : ¬ Even ((pathGraph 2).dist 0 1) := by rw [dist_pathGraph2_01]; decide
  rw [bcHalfWeight_def, bcHalfWeight_def, hv,
    Finset.prod_pair (by decide : (0 : Fin 2) ≠ 1),
    Finset.prod_pair (by decide : (0 : Fin 2) ≠ 1),
    subgraphDegree_top_pathGraph2_zero, subgraphDegree_top_pathGraph2_one,
    bcVertFactor_pos _ _ _ _ (by simp : Even ((pathGraph 2).dist 0 0)),
    bcVertFactor_neg_leaf _ _ _ hnotev,
    bcVertFactor_neg_leaf _ _ _ (not_not.mpr (by simp : Even ((pathGraph 2).dist 0 0))),
    bcVertFactor_pos _ _ _ _ hnotev, edgeFinset_top_pathGraph2, Finset.prod_singleton]
  simp only [sumLe_def, sumPosLe_def, fo, fe, g, initVec_def]
  decide

end PathHelpers

/-! ### 1. Erratum 1a: Root Leaf Exclusion in `S_{≤ k, o_1}(T; v)` (Sec. 2, L186–190) -/

section Erratum1a

/-- Erratum 1a (Sec. 2, L186): quantifying over all leaves `l ∈ L(H)` including the root `v`
forces `Odd (T.dist v v)` whenever `deg_H(v) = 1`, making the literal predicate
`IsOddRootedSubtreeLit T k v 1 H` identically false on every graph (in particular every tree). -/
theorem erratum1a_isOddRootedSubtreeLit_deg_one_false {V : Type*} (T : SimpleGraph V)
    (k : ℕ) (v : V) (H : T.Subgraph) :
    ¬ IsOddRootedSubtreeLit T k v 1 H := by
  rw [isOddRootedSubtreeLit_def]
  intro ⟨_, hv, hdeg, hall⟩
  have hodd := hall v hv hdeg
  simp at hodd

/-- Erratum 1a repair witness: on the 2-vertex path tree `pathGraph 2` with `k = 2`, the full
graph `⊤` belongs to the repaired set `IsOddRootedSubtree (pathGraph 2) 2 0 1 ⊤` (restricting leaf
parity to `L(H) \ {v}`), whereas `IsOddRootedSubtreeLit (pathGraph 2) 2 0 1 ⊤` is false. -/
theorem erratum1a_isOddRootedSubtree_repaired_inhabited :
    (pathGraph 2).IsTree ∧
      IsOddRootedSubtree (pathGraph 2) 2 0 1 ⊤ ∧
      ¬ IsOddRootedSubtreeLit (pathGraph 2) 2 0 1 ⊤ := by
  refine ⟨isTree_pathGraph2, ?_, erratum1a_isOddRootedSubtreeLit_deg_one_false _ 2 0 ⊤⟩
  rw [isOddRootedSubtree_def]
  refine ⟨isSubtreeMaxDeg_top_pathGraph2, trivial, subgraphDegree_top_pathGraph2_zero, ?_⟩
  intro l _ hl0 _
  rcases fin2_cases l with rfl | rfl
  · exact absurd rfl hl0
  · rw [dist_pathGraph2_01]; decide

end Erratum1a

/-! ### 2. Erratum 1b: Full vs. Restricted Odd/Even Generating Functions (Sec. 2, L244–246) -/

section Erratum1b

/-- Erratum 1b, odd case (Sec. 2, L244): on `pathGraph 2` (`k = 2`) with contracted weights
`fo 0 = (1, 1, 0)`, `fo 1 = (1, 0, 0)`, `fe _ = (1, 0, 0)`, `g _ = 1`, the singleton `{0}` has
degree `0 ≠ 1` (hence is omitted from `oddRootGenFunRestricted`) yet contributes `fo 0 1 = 1` to
`oddRootGenFun`, giving `oddRootGenFun = 2 ≠ 1 = oddRootGenFunRestricted`. -/
theorem erratum1b_oddRootGenFun_ne_restricted :
    let fo : Fin 2 → Fin 3 → ℕ :=
      fun v ↦ if v = 0 then fun i ↦ if i.1 ≤ 1 then 1 else 0 else initVec 2 1
    let fe : Fin 2 → Fin 3 → ℕ := fun _ ↦ initVec 2 1
    let g : Sym2 (Fin 2) → ℕ := fun _ ↦ 1
    oddRootGenFun (pathGraph 2) 2 fo fe g 0 ⟨1, by omega⟩ ≠
      oddRootGenFunRestricted (pathGraph 2) 2 fo fe g 0 ⟨1, by omega⟩ := by
  classical
  intro fo fe g
  have hfull : oddRootGenFun (pathGraph 2) 2 fo fe g 0 ⟨1, by omega⟩ = 2 := by
    rw [oddRootGenFun_def, subgraphFinset_pathGraph2_containing_zero,
      Finset.sum_pair singletonSubgraph_pathGraph2_ne_top, oddRootWeight_singleton,
      oddRootWeight_top_pathGraph2]
    simp only [fo, fe, g, initVec_def]; decide
  have hrest_set : subgraphFinset {H : (pathGraph 2).Subgraph |
      IsOddRootedSubtree (pathGraph 2) 2 0 1 H} = {⊤} := by
    ext H
    simp only [mem_subgraphFinset, Set.mem_ofPred_eq, Finset.mem_singleton]
    constructor
    · intro hH
      rw [isOddRootedSubtree_def] at hH
      have hmem : H ∈ subgraphFinset {H : (pathGraph 2).Subgraph |
          IsSubtreeMaxDegContaining (pathGraph 2) 2 {0} H} :=
        mem_subgraphFinset.mpr ((isSubtreeMaxDegContaining_def _ _ _ _).mpr
          ⟨hH.1, Set.singleton_subset_iff.mpr hH.2.1⟩)
      rw [subgraphFinset_pathGraph2_containing_zero, Finset.mem_insert,
        Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl
      · have hdeg := hH.2.2.1; rw [subgraphDegree_singleton] at hdeg; omega
      · rfl
    · rintro rfl; exact erratum1a_isOddRootedSubtree_repaired_inhabited.2.1
  have hrest : oddRootGenFunRestricted (pathGraph 2) 2 fo fe g 0 ⟨1, by omega⟩ = 1 := by
    rw [oddRootGenFunRestricted_def, hrest_set, Finset.sum_singleton, oddRootWeight_top_pathGraph2]
    simp only [fo, fe, g, initVec_def]; decide
  rw [hfull, hrest]; decide

/-- Erratum 1b, even case (Sec. 2, L246): on `pathGraph 2` (`k = 2`) with weights
`fo _ = (1, 0, 0)`, `fe 0 = (1, 1, 0)`, `fe 1 = (1, 0, 0)`, `g _ = 1`, `evenRootGenFun = 1`
whereas `evenRootGenFunRestricted = 0`. -/
theorem erratum1b_evenRootGenFun_ne_restricted :
    let fo : Fin 2 → Fin 3 → ℕ := fun _ ↦ initVec 2 1
    let fe : Fin 2 → Fin 3 → ℕ :=
      fun v ↦ if v = 0 then fun i ↦ if i.1 ≤ 1 then 1 else 0 else initVec 2 1
    let g : Sym2 (Fin 2) → ℕ := fun _ ↦ 1
    evenRootGenFun (pathGraph 2) 2 fo fe g 0 ⟨1, by omega⟩ ≠
      evenRootGenFunRestricted (pathGraph 2) 2 fo fe g 0 ⟨1, by omega⟩ := by
  classical
  intro fo fe g
  have hfull : evenRootGenFun (pathGraph 2) 2 fo fe g 0 ⟨1, by omega⟩ = 1 := by
    rw [evenRootGenFun_def, subgraphFinset_pathGraph2_containing_zero,
      Finset.sum_pair singletonSubgraph_pathGraph2_ne_top, evenRootWeight_singleton,
      evenRootWeight_top_pathGraph2]
    simp only [fo, fe, g, initVec_def]; decide
  have hrest_set : subgraphFinset {H : (pathGraph 2).Subgraph |
      IsEvenRootedSubtree (pathGraph 2) 2 0 1 H} = ∅ := by
    ext H
    simp only [mem_subgraphFinset, Set.mem_ofPred_eq, Finset.notMem_empty, iff_false]
    intro hH
    rw [isEvenRootedSubtree_def] at hH
    have hmem : H ∈ subgraphFinset {H : (pathGraph 2).Subgraph |
        IsSubtreeMaxDegContaining (pathGraph 2) 2 {0} H} :=
      mem_subgraphFinset.mpr ((isSubtreeMaxDegContaining_def _ _ _ _).mpr
        ⟨hH.1, Set.singleton_subset_iff.mpr hH.2.1⟩)
    rw [subgraphFinset_pathGraph2_containing_zero, Finset.mem_insert,
      Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl
    · have hdeg := hH.2.2.1; rw [subgraphDegree_singleton] at hdeg; omega
    · have hev := hH.2.2.2 1 trivial subgraphDegree_top_pathGraph2_one
      rw [dist_pathGraph2_01] at hev; exact absurd hev (by decide)
  have hrest : evenRootGenFunRestricted (pathGraph 2) 2 fo fe g 0 ⟨1, by omega⟩ = 0 := by
    rw [evenRootGenFunRestricted_def, hrest_set, Finset.sum_empty]
  rw [hfull, hrest]; decide

end Erratum1b

/-! ### 3. Erratum 2: Literal `S_{BC_{≤ k}}` Summation Domain in Theorems 5.2–5.4 -/

section Erratum2

/-- Erratum 2, Theorem 5.2 (Sec. 2, L274 & Sec. 5, L830–835): even starting from initial weights
`(1, 0, 0; 1, 0, 0)` and `g = 1` on the 3-vertex path tree `pathGraph 3` (`0 - 1 - 2`),
contracting leaf `2` into `1` while fixing `v_i = 0, v_j = 1` fails for the literal sum
`bcGenFunLitTwoVerts` (`1 ≠ 0`), because `pathGraph 3` itself is a BC-subtree containing `{0, 1}`
whereas `pathGraph 3 \ {2}` has no BC-subtree containing `{0, 1}`. -/
theorem erratum2_bcGenFunLitTwoVerts_leaf_contraction_false :
    let fo : Fin 3 → Fin 3 → ℕ := fun _ ↦ initVec 2 1
    let fe : Fin 3 → Fin 3 → ℕ := fun _ ↦ initVec 2 1
    let g : Sym2 (Fin 3) → ℕ := fun _ ↦ 1
    bcGenFunLitTwoVerts (pathGraph 3) 2 fo fe g 0 1 ≠
      bcGenFunLitTwoVerts ((pathGraph 3).induce ({(2 : Fin 3)}ᶜ : Set (Fin 3))) 2
        (bcContractOdd fo fe g 2 1) (bcContractEven fo fe g 2 1)
        (fun e ↦ g (e.map Subtype.val)) ⟨0, by decide⟩ ⟨1, by decide⟩ := by
  intro fo fe g
  have htop_bc_deg : IsBCSubtreeMaxDeg (pathGraph 3) 2 ⊤ := by
    have hd0 : subgraphDegree (⊤ : (pathGraph 3).Subgraph) 0 = 1 := by
      have hnb : (⊤ : (pathGraph 3).Subgraph).neighborSet 0 = {1} := by
        ext x; rcases fin3_cases x with rfl | rfl | rfl <;> simp [pathGraph_adj]
      rw [subgraphDegree_def, hnb, Set.ncard_singleton]
    have hd1 : subgraphDegree (⊤ : (pathGraph 3).Subgraph) 1 = 2 := by
      have hnb : (⊤ : (pathGraph 3).Subgraph).neighborSet 1 = {0, 2} := by
        ext x; rcases fin3_cases x with rfl | rfl | rfl <;> simp [pathGraph_adj]
      rw [subgraphDegree_def, hnb, Set.ncard_pair (by decide)]
    have hd2 : subgraphDegree (⊤ : (pathGraph 3).Subgraph) 2 = 1 := by
      have hnb : (⊤ : (pathGraph 3).Subgraph).neighborSet 2 = {1} := by
        ext x; rcases fin3_cases x with rfl | rfl | rfl <;> simp [pathGraph_adj]
      rw [subgraphDegree_def, hnb, Set.ncard_singleton]
    have hdist02 : (pathGraph 3).dist 0 2 = 2 := by
      let hw : (pathGraph 3).Walk 0 2 :=
        Walk.cons adj_pathGraph3_01 (Walk.cons adj_pathGraph3_12 Walk.nil)
      have hle : (pathGraph 3).dist 0 2 ≤ 2 := (dist_le hw).trans (by simp [hw])
      have hne0 : (pathGraph 3).dist 0 2 ≠ 0 := fun h0 ↦
        absurd (isTree_pathGraph3.connected.dist_eq_zero_iff.mp h0) (by decide)
      have hne1 : (pathGraph 3).dist 0 2 ≠ 1 := fun h1 ↦ by
        have hadj := dist_eq_one_iff_adj.mp h1; simp [pathGraph_adj] at hadj
      omega
    rw [isBCSubtreeMaxDeg_def, isBCSubtree_def, maxDegLe_def]
    refine ⟨⟨isSubtree_top_of_isTree isTree_pathGraph3, ?_, ?_⟩, ?_⟩
    · have hnt : ({0, 1} : Set (Fin 3)).Nontrivial := ⟨0, by simp, 1, by simp, by decide⟩
      have h1 : 1 < ({0, 1} : Set (Fin 3)).ncard := Set.one_lt_ncard_iff_nontrivial.mpr hnt
      have h2 : ({0, 1} : Set (Fin 3)).ncard ≤ (⊤ : (pathGraph 3).Subgraph).verts.ncard :=
        Set.ncard_le_ncard (fun x _ ↦ trivial)
      omega
    · intro l₁ _ l₂ _ hl₁ hl₂
      rcases fin3_cases l₁ with rfl | rfl | rfl <;>
        rcases fin3_cases l₂ with rfl | rfl | rfl <;>
        simp_all [SimpleGraph.dist_comm]
    · intro v _
      rcases fin3_cases v with rfl | rfl | rfl
      · rw [hd0]; omega
      · rw [hd1]
      · rw [hd2]; omega
  have htop_bc : IsBCSubtreeMaxDegContaining (pathGraph 3) 2 {0, 1} ⊤ :=
    (isBCSubtreeMaxDegContaining_def _ _ _ _).mpr ⟨htop_bc_deg, fun _ _ ↦ trivial⟩
  have hlhs_pos : 1 ≤ bcGenFunLitTwoVerts (pathGraph 3) 2 fo fe g 0 1 := by
    rw [bcGenFunLitTwoVerts_def, bcGenFunLitContaining_def]
    have hmem : (⊤ : (pathGraph 3).Subgraph) ∈
        subgraphFinset {H : (pathGraph 3).Subgraph |
          IsBCSubtreeMaxDegContaining (pathGraph 3) 2 {0, 1} H} :=
      mem_subgraphFinset.mpr htop_bc
    have h1 : bcWeight 2 fo fe g (⊤ : (pathGraph 3).Subgraph) = 1 :=
      bcWeight_init_one isTree_pathGraph3 htop_bc_deg
    calc 1 = bcWeight 2 fo fe g (⊤ : (pathGraph 3).Subgraph) := h1.symm
      _ ≤ ∑ H ∈ subgraphFinset {H : (pathGraph 3).Subgraph |
            IsBCSubtreeMaxDegContaining (pathGraph 3) 2 {0, 1} H},
          bcWeight 2 fo fe g H := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hmem
  set T' := (pathGraph 3).induce ({(2 : Fin 3)}ᶜ : Set (Fin 3))
  have hrhs_set : subgraphFinset {H : T'.Subgraph |
      IsBCSubtreeMaxDegContaining T' 2 {⟨0, by decide⟩, ⟨1, by decide⟩} H} = ∅ := by
    ext H
    simp only [mem_subgraphFinset, Set.mem_ofPred_eq, Finset.notMem_empty, iff_false]
    intro hH
    obtain ⟨hbc_deg, hsub⟩ :=
      (isBCSubtreeMaxDegContaining_def T' 2 {⟨0, by decide⟩, ⟨1, by decide⟩} H).mp hH
    have hbc := ((isBCSubtreeMaxDeg_def T' 2 H).mp hbc_deg).1
    obtain ⟨htree, _, heven⟩ := (isBCSubtree_def T' H).mp hbc
    have hleaf3 : (pathGraph 3).IsLeaf 2 := by
      rw [isLeaf_iff_degree_eq_one]
      have hnb : (pathGraph 3).neighborFinset 2 = {1} := by
        ext x; rcases fin3_cases x with rfl | rfl | rfl <;> decide
      rw [← card_neighborFinset_eq_degree, hnb, Finset.card_singleton]
    have hT' : T'.IsTree := isTree_induce_compl_singleton isTree_pathGraph3 hleaf3
    have hv_eq : H.verts = Set.univ := by
      ext ⟨x, hx⟩
      simp only [Set.mem_univ, iff_true]
      rcases fin3_cases x with rfl | rfl | rfl
      · exact hsub (by simp)
      · exact hsub (by simp)
      · exact absurd rfl hx
    have hH_top : H = ⊤ :=
      eq_of_isSubtree_verts_eq hT' htree (isSubtree_top_of_isTree hT') hv_eq
    subst hH_top
    have hd0 : subgraphDegree (⊤ : T'.Subgraph) ⟨0, by decide⟩ = 1 := by
      have hnb : (⊤ : T'.Subgraph).neighborSet ⟨0, by decide⟩ = {⟨1, by decide⟩} := by
        ext ⟨x, hx⟩; rcases fin3_cases x with rfl | rfl | rfl <;> simp [T', pathGraph_adj] at hx ⊢
      rw [subgraphDegree_def, hnb, Set.ncard_singleton]
    have hd1 : subgraphDegree (⊤ : T'.Subgraph) ⟨1, by decide⟩ = 1 := by
      have hnb : (⊤ : T'.Subgraph).neighborSet ⟨1, by decide⟩ = {⟨0, by decide⟩} := by
        ext ⟨x, hx⟩; rcases fin3_cases x with rfl | rfl | rfl <;> simp [T', pathGraph_adj] at hx ⊢
      rw [subgraphDegree_def, hnb, Set.ncard_singleton]
    have hadj' : T'.Adj ⟨0, by decide⟩ ⟨1, by decide⟩ := adj_pathGraph3_01
    have hev := heven ⟨0, by decide⟩ trivial ⟨1, by decide⟩ trivial hd0 hd1
    rw [dist_eq_one_iff_adj.mpr hadj'] at hev
    exact absurd hev (by decide)
  have hrhs : bcGenFunLitTwoVerts T' 2
      (bcContractOdd fo fe g 2 1) (bcContractEven fo fe g 2 1)
      (fun e ↦ g (e.map Subtype.val)) ⟨0, by decide⟩ ⟨1, by decide⟩ = 0 := by
    rw [bcGenFunLitTwoVerts_def, bcGenFunLitContaining_def, hrhs_set, Finset.sum_empty]
  intro h
  have hhl := hlhs_pos
  rw [h] at hhl
  simp [hrhs] at hhl

/-- Erratum 2, Theorem 5.3 (Sec. 2, L269 & Sec. 5, L839–846): on `pathGraph 2` (`k = 2`) with
contracted weights `fo 0 = (1, 1, 0)`, `fo 1 = (1, 0, 0)`, `fe _ = (1, 0, 0)`, `g _ = 1`, the
literal generating function `bcGenFunLit` vanishes (`0`) whereas the Theorem 5.3 edge-splitting
right-hand side equals `1` (matching the repaired `bcGenFun`). -/
theorem erratum2_bcGenFunLit_edge_split_false :
    let hT : (pathGraph 2).IsTree := isTree_pathGraph.mpr (by decide)
    let fo : Fin 2 → Fin 3 → ℕ :=
      fun v ↦ if v = 0 then fun i ↦ if i.1 ≤ 1 then 1 else 0 else initVec 2 1
    let fe : Fin 2 → Fin 3 → ℕ := fun _ ↦ initVec 2 1
    let g : Sym2 (Fin 2) → ℕ := fun _ ↦ 1
    bcGenFunLit (pathGraph 2) 2 fo fe g ≠
      bcGenFunLit ((pathGraph 2).induce (hT.sector 1 0)) 2
        (fun x ↦ fo x.1) (fun x ↦ fe x.1) (fun e ↦ g (e.map Subtype.val)) +
      bcGenFunLit ((pathGraph 2).induce (hT.sector 0 1)) 2
        (fun x ↦ fo x.1) (fun x ↦ fe x.1) (fun e ↦ g (e.map Subtype.val)) +
      ((∑ i : Fin 3, if 1 ≤ i.1 ∧ i.1 + 1 ≤ 2 then
          oddRootGenFun ((pathGraph 2).induce (hT.sector 0 1)) 2
            (fun x ↦ fo x.1) (fun x ↦ fe x.1) (fun e ↦ g (e.map Subtype.val))
            ⟨1, hT.self_mem_sector 0 1⟩ i else 0) *
        (∑ i : Fin 3, if i.1 + 1 ≤ 2 then
          evenRootGenFun ((pathGraph 2).induce (hT.sector 1 0)) 2
            (fun x ↦ fo x.1) (fun x ↦ fe x.1) (fun e ↦ g (e.map Subtype.val))
            ⟨0, hT.self_mem_sector 1 0⟩ i else 0) +
       (∑ i : Fin 3, if i.1 + 1 ≤ 2 then
          evenRootGenFun ((pathGraph 2).induce (hT.sector 0 1)) 2
            (fun x ↦ fo x.1) (fun x ↦ fe x.1) (fun e ↦ g (e.map Subtype.val))
            ⟨1, hT.self_mem_sector 0 1⟩ i else 0) *
        (∑ i : Fin 3, if 1 ≤ i.1 ∧ i.1 + 1 ≤ 2 then
          oddRootGenFun ((pathGraph 2).induce (hT.sector 1 0)) 2
            (fun x ↦ fo x.1) (fun x ↦ fe x.1) (fun e ↦ g (e.map Subtype.val))
            ⟨0, hT.self_mem_sector 1 0⟩ i else 0)) * g s(0, 1) := by
  intro hT fo fe g
  have hlhs_set : subgraphFinset {H : (pathGraph 2).Subgraph |
      IsBCSubtreeMaxDeg (pathGraph 2) 2 H} = ∅ := by
    ext H
    simp only [mem_subgraphFinset, Set.mem_ofPred_eq, Finset.notMem_empty, iff_false]
    intro hH
    exact not_isBCSubtree_pathGraph2 H ((isBCSubtreeMaxDeg_def _ 2 H).mp hH).1
  have hlhs : bcGenFunLit (pathGraph 2) 2 fo fe g = 0 := by
    rw [bcGenFunLit_def, hlhs_set, Finset.sum_empty]
  have _ : Subsingleton (hT.sector 1 0) := subsingleton_sector_pathGraph2_10
  have _ : Subsingleton (hT.sector 0 1) := subsingleton_sector_pathGraph2_01
  have hrhs_eq :
      bcGenFunLit ((pathGraph 2).induce (hT.sector 1 0)) 2
        (fun x ↦ fo x.1) (fun x ↦ fe x.1) (fun e ↦ g (e.map Subtype.val)) +
      bcGenFunLit ((pathGraph 2).induce (hT.sector 0 1)) 2
        (fun x ↦ fo x.1) (fun x ↦ fe x.1) (fun e ↦ g (e.map Subtype.val)) +
      ((∑ i : Fin 3, if 1 ≤ i.1 ∧ i.1 + 1 ≤ 2 then
          oddRootGenFun ((pathGraph 2).induce (hT.sector 0 1)) 2
            (fun x ↦ fo x.1) (fun x ↦ fe x.1) (fun e ↦ g (e.map Subtype.val))
            ⟨1, hT.self_mem_sector 0 1⟩ i else 0) *
        (∑ i : Fin 3, if i.1 + 1 ≤ 2 then
          evenRootGenFun ((pathGraph 2).induce (hT.sector 1 0)) 2
            (fun x ↦ fo x.1) (fun x ↦ fe x.1) (fun e ↦ g (e.map Subtype.val))
            ⟨0, hT.self_mem_sector 1 0⟩ i else 0) +
       (∑ i : Fin 3, if i.1 + 1 ≤ 2 then
          evenRootGenFun ((pathGraph 2).induce (hT.sector 0 1)) 2
            (fun x ↦ fo x.1) (fun x ↦ fe x.1) (fun e ↦ g (e.map Subtype.val))
            ⟨1, hT.self_mem_sector 0 1⟩ i else 0) *
        (∑ i : Fin 3, if 1 ≤ i.1 ∧ i.1 + 1 ≤ 2 then
          oddRootGenFun ((pathGraph 2).induce (hT.sector 1 0)) 2
            (fun x ↦ fo x.1) (fun x ↦ fe x.1) (fun e ↦ g (e.map Subtype.val))
            ⟨0, hT.self_mem_sector 1 0⟩ i else 0)) * g s(0, 1) =
      bcGenFun (pathGraph 2) 2 fo fe g := by
    rw [bcGenFunLit_subsingleton_eq_zero, bcGenFunLit_subsingleton_eq_zero,
      bcGenFun_edge_split hT adj_pathGraph2_01 2 fo fe g,
      bcGenFun_subsingleton_eq_zero, bcGenFun_subsingleton_eq_zero]
  rw [hlhs, hrhs_eq, bcGenFun_pathGraph2_contracted_eq_one]; decide

/-- Erratum 2, Theorem 5.4 (Sec. 2, L274 & Sec. 5, L848–854): on `pathGraph 2` (`k = 2`) with the
same contracted weights at `v = 0` across edge `s(1, 0)`, `bcGenFunLitVert` vanishes (`0`) whereas
the Theorem 5.4 edge-splitting right-hand side equals `1` (matching `bcGenFunVert`). -/
theorem erratum2_bcGenFunLitVert_edge_split_false :
    let hT : (pathGraph 2).IsTree := isTree_pathGraph.mpr (by decide)
    let fo : Fin 2 → Fin 3 → ℕ :=
      fun v ↦ if v = 0 then fun i ↦ if i.1 ≤ 1 then 1 else 0 else initVec 2 1
    let fe : Fin 2 → Fin 3 → ℕ := fun _ ↦ initVec 2 1
    let g : Sym2 (Fin 2) → ℕ := fun _ ↦ 1
    bcGenFunLitVert (pathGraph 2) 2 fo fe g 0 ≠
      bcGenFunLitVert ((pathGraph 2).induce (hT.sector 1 0)) 2
        (fun x ↦ fo x.1) (fun x ↦ fe x.1) (fun e ↦ g (e.map Subtype.val))
        ⟨0, hT.self_mem_sector 1 0⟩ +
      ((∑ i : Fin 3, if 1 ≤ i.1 ∧ i.1 + 1 ≤ 2 then
          oddRootGenFun ((pathGraph 2).induce (hT.sector 1 0)) 2
            (fun x ↦ fo x.1) (fun x ↦ fe x.1) (fun e ↦ g (e.map Subtype.val))
            ⟨0, hT.self_mem_sector 1 0⟩ i else 0) *
        (∑ i : Fin 3, if i.1 + 1 ≤ 2 then
          evenRootGenFun ((pathGraph 2).induce (hT.sector 0 1)) 2
            (fun x ↦ fo x.1) (fun x ↦ fe x.1) (fun e ↦ g (e.map Subtype.val))
            ⟨1, hT.self_mem_sector 0 1⟩ i else 0) +
       (∑ i : Fin 3, if i.1 + 1 ≤ 2 then
          evenRootGenFun ((pathGraph 2).induce (hT.sector 1 0)) 2
            (fun x ↦ fo x.1) (fun x ↦ fe x.1) (fun e ↦ g (e.map Subtype.val))
            ⟨0, hT.self_mem_sector 1 0⟩ i else 0) *
        (∑ i : Fin 3, if 1 ≤ i.1 ∧ i.1 + 1 ≤ 2 then
          oddRootGenFun ((pathGraph 2).induce (hT.sector 0 1)) 2
            (fun x ↦ fo x.1) (fun x ↦ fe x.1) (fun e ↦ g (e.map Subtype.val))
            ⟨1, hT.self_mem_sector 0 1⟩ i else 0)) * g s(1, 0) := by
  intro hT fo fe g
  have hlhs_set : subgraphFinset {H : (pathGraph 2).Subgraph |
      IsBCSubtreeMaxDegContaining (pathGraph 2) 2 {0} H} = ∅ := by
    ext H
    simp only [mem_subgraphFinset, Set.mem_ofPred_eq, Finset.notMem_empty, iff_false]
    intro hH
    have hbc_deg := ((isBCSubtreeMaxDegContaining_def (pathGraph 2) 2 {0} H).mp hH).1
    exact not_isBCSubtree_pathGraph2 H ((isBCSubtreeMaxDeg_def _ 2 H).mp hbc_deg).1
  have hlhs : bcGenFunLitVert (pathGraph 2) 2 fo fe g 0 = 0 := by
    rw [bcGenFunLitVert_def, bcGenFunLitContaining_def, hlhs_set, Finset.sum_empty]
  have _ : Subsingleton (hT.sector 1 0) := subsingleton_sector_pathGraph2_10
  have hadj10 : (pathGraph 2).Adj 1 0 := adj_pathGraph2_01.symm
  have hrhs_eq :
      bcGenFunLitVert ((pathGraph 2).induce (hT.sector 1 0)) 2
        (fun x ↦ fo x.1) (fun x ↦ fe x.1) (fun e ↦ g (e.map Subtype.val))
        ⟨0, hT.self_mem_sector 1 0⟩ +
      ((∑ i : Fin 3, if 1 ≤ i.1 ∧ i.1 + 1 ≤ 2 then
          oddRootGenFun ((pathGraph 2).induce (hT.sector 1 0)) 2
            (fun x ↦ fo x.1) (fun x ↦ fe x.1) (fun e ↦ g (e.map Subtype.val))
            ⟨0, hT.self_mem_sector 1 0⟩ i else 0) *
        (∑ i : Fin 3, if i.1 + 1 ≤ 2 then
          evenRootGenFun ((pathGraph 2).induce (hT.sector 0 1)) 2
            (fun x ↦ fo x.1) (fun x ↦ fe x.1) (fun e ↦ g (e.map Subtype.val))
            ⟨1, hT.self_mem_sector 0 1⟩ i else 0) +
       (∑ i : Fin 3, if i.1 + 1 ≤ 2 then
          evenRootGenFun ((pathGraph 2).induce (hT.sector 1 0)) 2
            (fun x ↦ fo x.1) (fun x ↦ fe x.1) (fun e ↦ g (e.map Subtype.val))
            ⟨0, hT.self_mem_sector 1 0⟩ i else 0) *
        (∑ i : Fin 3, if 1 ≤ i.1 ∧ i.1 + 1 ≤ 2 then
          oddRootGenFun ((pathGraph 2).induce (hT.sector 0 1)) 2
            (fun x ↦ fo x.1) (fun x ↦ fe x.1) (fun e ↦ g (e.map Subtype.val))
            ⟨1, hT.self_mem_sector 0 1⟩ i else 0)) * g s(1, 0) =
      bcGenFunVert (pathGraph 2) 2 fo fe g 0 := by
    rw [bcGenFunLitVert_subsingleton_eq_zero,
      bcGenFunVert_edge_split hT hadj10 2 fo fe g,
      bcGenFunVert_subsingleton_eq_zero]
  have hvert_eq : bcGenFunVert (pathGraph 2) 2 fo fe g 0 = bcGenFun (pathGraph 2) 2 fo fe g := by
    rw [bcGenFunVert_def, bcGenFunContaining_def, bcGenFun_def]
    congr 1
    ext H
    simp only [mem_subgraphFinset, Set.mem_ofPred_eq, isSubtreeMaxDegContaining_def,
      Set.singleton_subset_iff]
    refine ⟨fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨h1, ?_⟩, h2⟩⟩
    by_contra h0
    have hsub1 : H.verts ⊆ ({1} : Set (Fin 2)) := fun x hx ↦ by
      rcases fin2_cases x with rfl | rfl
      · exact absurd hx h0
      · rfl
    have hle : H.verts.ncard ≤ 1 := (Set.ncard_le_ncard hsub1).trans (by simp)
    omega
  rw [hlhs, hrhs_eq, hvert_eq, bcGenFun_pathGraph2_contracted_eq_one]; decide

end Erratum2

/-! ### 4. Erratum 3: Missing Second Summation in Algorithm 3 Step 4 (Sec. 4, L509) -/

section Erratum3

/-- Erratum 3 (Sec. 4, Alg. 3 Step 4, L509): on `pathGraph 2` (`k = 2`) with contracted weights
`f 0 = (1, 1, 0)`, `f 1 = (1, 0, 0)`, `g _ = 1`, the literal single-index diagonal sum
`(∑ m : Fin 2, f 0 m.castSucc * f 1 m.castSucc) * g s(0, 1)` evaluates to `1`, whereas the true
generating function `subtreeGenFunTwoVerts (pathGraph 2) 2 f g 0 1` equals `2`. -/
theorem erratum3_alg3_step4_literal_false :
    let f : Fin 2 → Fin 3 → ℕ :=
      fun v ↦ if v = 0 then fun i ↦ if i.1 ≤ 1 then 1 else 0 else initVec 2 1
    let g : Sym2 (Fin 2) → ℕ := fun _ ↦ 1
    (∑ m : Fin 2, f 0 m.castSucc * f 1 m.castSucc) * g s(0, 1) ≠
      subtreeGenFunTwoVerts (pathGraph 2) 2 f g 0 1 := by
  intro f g
  have hlhs : (∑ m : Fin 2, f 0 m.castSucc * f 1 m.castSucc) * g s(0, 1) = 1 := by
    rw [Fin.sum_univ_two]; simp only [f, g, initVec_def]; decide
  have hpath : ∀ w : Fin 2, w ∈ (isTree_pathGraph2.uniquePath 0 1).support := by
    intro w; rcases fin2_cases w with rfl | rfl
    · exact Walk.start_mem_support _
    · exact Walk.end_mem_support _
  have hlen : (isTree_pathGraph2.uniquePath 0 1).length = 1 := by
    rw [isTree_pathGraph2.uniquePath_length_eq_dist 0 1, dist_pathGraph2_01]
  have hrhs : subtreeGenFunTwoVerts (pathGraph 2) 2 f g 0 1 = 2 := by
    rw [subtreeGenFunTwoVerts_of_eq_path isTree_pathGraph2 (by decide) hpath 2 f g, hlen]
    simp only [Finset.Ico_self, Finset.prod_empty, mul_one, Finset.range_one,
      Finset.prod_singleton, sumLe_def, f, g, initVec_def]
    decide
  rw [hlhs, hrhs]; decide

end Erratum3

/-! ### 5. Non-Vacuity Witnesses for Theorems 3.1–3.3, 5.1–5.4, and
`equ:bctwoverticeslongformule` -/

section NonVacuity

/-- Constructive non-vacuity witness: on the 4-vertex path tree `pathGraph 4` (`0 - 1 - 2 - 3`)
with `k = 2`, contracted leaf `u = 3`, neighbor `v = 2`, and distinct fixed vertices
`v_i = 0, v_j = 1`, all hypotheses of Theorems 3.1–3.3 and 5.1–5.4 are simultaneously inhabited,
together with a nontrivial BC-subtree on `{0, 1, 2}` of maximum degree `≤ 2`. -/
theorem nonvacuity_tree_contraction_and_edge_split :
    ∃ (T : SimpleGraph (Fin 4)) (u v v_i v_j : Fin 4) (k : ℕ) (H : T.Subgraph),
      T.IsTree ∧
      T.IsLeaf u ∧
      T.Adj u v ∧
      v_i ≠ u ∧
      v_j ≠ u ∧
      v_i ≠ v_j ∧
      2 ≤ k ∧
      IsBCSubtreeMaxDeg T k H ∧
      3 ≤ H.verts.ncard := by
  let hp_walk : (pathGraph 4).Walk 0 2 :=
    Walk.cons adj_pathGraph4_01 (Walk.cons adj_pathGraph4_12 Walk.nil)
  have hp_path : hp_walk.IsPath := by
    dsimp [hp_walk]
    refine Walk.IsPath.cons ?_ (by simp)
    exact Walk.IsPath.cons Walk.IsPath.nil (by simp)
  have hsupp : hp_walk.support = [0, 1, 2] := rfl
  have hverts : hp_walk.toSubgraph.verts = {0, 1, 2} := by
    ext x; rw [Walk.verts_toSubgraph]
    simp only [hsupp, List.mem_cons, List.not_mem_nil, or_false,
      Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  have hcard : hp_walk.toSubgraph.verts.ncard = 3 := by
    rw [hverts]
    have h0 : (0 : Fin 4) ∉ ({1, 2} : Set (Fin 4)) := by decide
    have h1 : (1 : Fin 4) ∉ ({2} : Set (Fin 4)) := by decide
    rw [Set.ncard_insert_of_notMem h0, Set.ncard_insert_of_notMem h1, Set.ncard_singleton]
  refine ⟨pathGraph 4, 3, 2, 0, 1, 2, hp_walk.toSubgraph,
    isTree_pathGraph4, ?_, adj_pathGraph4_23.symm, by decide, by decide, by decide, le_rfl, ?_,
    by omega⟩
  · rw [isLeaf_iff_degree_eq_one]
    have hnb : (pathGraph 4).neighborFinset 3 = {2} := by
      ext x; rcases fin4_cases x with rfl | rfl | rfl | rfl <;> decide
    rw [← card_neighborFinset_eq_degree, hnb, Finset.card_singleton]
  · have hP_tree : hp_walk.toSubgraph.IsSubtree := by
      rw [isTree_pathGraph4.toSubgraph_eq_pathSubgraph hp_path]
      exact isTree_pathGraph4.isSubtree_pathSubgraph 0 2
    have hP_ind : hp_walk.toSubgraph.IsInduced := isInduced_of_isSubtree isTree_pathGraph4 hP_tree
    have hadj_iff : ∀ a ∈ hp_walk.toSubgraph.verts, ∀ x : Fin 4,
        x ∈ hp_walk.toSubgraph.neighborSet a ↔
          x ∈ hp_walk.toSubgraph.verts ∧ (pathGraph 4).Adj a x := by
      intro a ha x; rw [Subgraph.mem_neighborSet]
      exact ⟨fun hax ↦ ⟨hp_walk.toSubgraph.edge_vert hax.symm, hp_walk.toSubgraph.adj_sub hax⟩,
        fun ⟨hx, hax⟩ ↦ hP_ind ha hx hax⟩
    have hd0 : subgraphDegree hp_walk.toSubgraph 0 = 1 := by
      have hnb : hp_walk.toSubgraph.neighborSet 0 = {1} := by
        ext x; rw [hadj_iff 0 (by rw [hverts]; simp), hverts]
        rcases fin4_cases x with rfl | rfl | rfl | rfl <;> simp [pathGraph_adj]
      rw [subgraphDegree_def, hnb, Set.ncard_singleton]
    have hd1 : subgraphDegree hp_walk.toSubgraph 1 = 2 := by
      have hnb : hp_walk.toSubgraph.neighborSet 1 = {0, 2} := by
        ext x; rw [hadj_iff 1 (by rw [hverts]; simp), hverts]
        rcases fin4_cases x with rfl | rfl | rfl | rfl <;> simp [pathGraph_adj]
      rw [subgraphDegree_def, hnb, Set.ncard_pair (by decide)]
    have hd2 : subgraphDegree hp_walk.toSubgraph 2 = 1 := by
      have hnb : hp_walk.toSubgraph.neighborSet 2 = {1} := by
        ext x; rw [hadj_iff 2 (by rw [hverts]; simp), hverts]
        rcases fin4_cases x with rfl | rfl | rfl | rfl <;> simp [pathGraph_adj]
      rw [subgraphDegree_def, hnb, Set.ncard_singleton]
    have hdist02 : (pathGraph 4).dist 0 2 = 2 := by
      have hlen_walk : hp_walk.length = 2 := rfl
      have hle : (pathGraph 4).dist 0 2 ≤ 2 := (dist_le hp_walk).trans (by simp [hlen_walk])
      have hne0 : (pathGraph 4).dist 0 2 ≠ 0 := fun h0 ↦
        absurd (isTree_pathGraph4.connected.dist_eq_zero_iff.mp h0) (by decide)
      have hne1 : (pathGraph 4).dist 0 2 ≠ 1 := fun h1 ↦ by
        have hadj := dist_eq_one_iff_adj.mp h1; simp [pathGraph_adj] at hadj
      omega
    rw [isBCSubtreeMaxDeg_def, isBCSubtree_def, maxDegLe_def]
    refine ⟨⟨hP_tree, by omega, ?_⟩, ?_⟩
    · intro l₁ hl₁ l₂ hl₂ hdl₁ hdl₂
      rw [hverts] at hl₁ hl₂
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hl₁ hl₂
      rcases hl₁ with rfl | rfl | rfl <;> rcases hl₂ with rfl | rfl | rfl <;>
        simp_all [SimpleGraph.dist_comm]
    · intro w hw
      rw [hverts] at hw
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
      rcases hw with rfl | rfl | rfl <;> omega

/-- Constructive non-vacuity witness for `bcGenFunTwoVerts_of_eq_path_even` and
`algBCGenFunTwoVerts_of_eq_path_even`: on `pathGraph 3` (`0 - 1 - 2`), the unique `0`–`2` path
spans all vertices and has even length `2 ≥ 2`, with both `bcGenFunTwoVerts` and
`algBCGenFunTwoVerts` equal to `1` at initial unit weights. -/
theorem nonvacuity_eq_path_even :
    ∃ (T : SimpleGraph (Fin 3)) (hT : T.IsTree) (v_i v_j : Fin 3) (hvij : v_i ≠ v_j),
      (∀ w : Fin 3, w ∈ (hT.uniquePath v_i v_j).support) ∧
      Even (hT.uniquePath v_i v_j).length ∧
      2 ≤ (hT.uniquePath v_i v_j).length ∧
      bcGenFunTwoVerts T 2 (fun _ ↦ initVec 2 1) (fun _ ↦ initVec 2 1) (fun _ ↦ 1) v_i v_j =
        (1 : ℕ) ∧
      algBCGenFunTwoVerts T hT 2 (fun _ ↦ initVec 2 1) (fun _ ↦ initVec 2 1)
        (fun _ ↦ 1) v_i v_j hvij = (1 : ℕ) := by
  let hp_walk : (pathGraph 3).Walk 0 2 :=
    Walk.cons adj_pathGraph3_01 (Walk.cons adj_pathGraph3_12 Walk.nil)
  have hp_path : hp_walk.IsPath :=
    Walk.IsPath.cons (Walk.IsPath.cons Walk.IsPath.nil (by simp)) (by simp)
  have hsub := isAcyclic_iff_subsingleton_path.mp isTree_pathGraph3.isAcyclic 0 2
  have hpeq : isTree_pathGraph3.uniquePath 0 2 = hp_walk :=
    congrArg Subtype.val (Subsingleton.elim
      ⟨isTree_pathGraph3.uniquePath 0 2, isTree_pathGraph3.uniquePath_isPath 0 2⟩
      (⟨hp_walk, hp_path⟩ : (pathGraph 3).Path 0 2))
  have hpath : ∀ w : Fin 3, w ∈ (isTree_pathGraph3.uniquePath 0 2).support := by
    rw [hpeq]
    intro w
    rcases fin3_cases w with rfl | rfl | rfl <;> simp [hp_walk]
  have hlen : (isTree_pathGraph3.uniquePath 0 2).length = 2 := by rw [hpeq]; rfl
  have heven : Even (isTree_pathGraph3.uniquePath 0 2).length := by rw [hlen]; decide
  have hval : bcGenFunTwoVerts (pathGraph 3) 2 (fun _ ↦ initVec 2 1) (fun _ ↦ initVec 2 1)
      (fun _ ↦ 1) 0 2 = (1 : ℕ) := by
    rw [bcGenFunTwoVerts_of_eq_path_even isTree_pathGraph3 (by decide) hpath heven, hlen]
    have hico : Finset.Ico 1 2 = {1} := by decide
    rw [hico, Finset.prod_singleton]
    have h1 : ¬ Even 1 := by decide
    simp only [h1, ↓reduceIte, Finset.prod_const_one, one_mul,
      sumPosLe_def, sumLe_def, initVec_def]
    decide
  refine ⟨pathGraph 3, isTree_pathGraph3, 0, 2, by decide, hpath, heven, by omega, hval, ?_⟩
  rw [algBCGenFunTwoVerts_eq, hval]

end NonVacuity

end Papers.arxiv_2110_03307
