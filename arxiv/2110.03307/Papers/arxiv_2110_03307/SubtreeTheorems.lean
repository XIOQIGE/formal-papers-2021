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
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Leaf-Contraction Recurrences and Algorithms for Maximum-Degree Subtrees

Main theorems and recursive algorithms for the generating functions `F_{≤ k}(T; f, g)`,
`F_{≤ k}(T; f, g; v_i)`, and `F_{≤ k}(T; f, g; v_i, v_j)` of subtrees with maximum degree at
most `k` in a finite tree `T`, proved under standard Lean axioms.

## Main declarations

- **Leaf-contraction recurrences (Theorems 3.1–3.3)**: `subtreeGenFun_leaf_contraction`,
  `subtreeGenFunContaining_leaf_contraction`, `subtreeGenFunVert_leaf_contraction`,
  `subtreeGenFunTwoVerts_leaf_contraction`.
- **Single-vertex & path base cases**: `subtreeGenFun_of_subsingleton`,
  `subtreeGenFun_of_subsingleton_eq_sumLe`, `subtreeGenFunVert_of_subsingleton`,
  `subtreeGenFunTwoVerts_of_eq_path`.
- **Recursive algorithms (Algorithms 1–3)**: `algSubtreeGenFun`, `algSubtreeGenFunVert`,
  `algSubtreeGenFunTwoVerts`, their base/contraction unfolding lemmas, correctness theorems
  `algSubtreeGenFun_eq`, `algSubtreeGenFunVert_eq`, `algSubtreeGenFunTwoVerts_eq`, and
  initial-weight specializations `algSubtreeGenFun_init`, `algSubtreeGenFunVert_init`,
  `algSubtreeGenFunTwoVerts_init`.
- **Isomorphism invariance & exact-degree counts**: `subtreeGenFunContaining_congr_iso`,
  `subtreeGenFun_congr_iso`, `subtreeGenFunVert_congr_iso`, `subtreeGenFunTwoVerts_congr_iso`,
  `subtreeCount_congr_iso`, `subtreeCountContaining_congr_iso`, `isSubtreeMaxDeg_succ_and_not_iff`,
  `subtreeCount_succ_sub`, `subtreeCountContaining_succ_sub`, `subtreeGenFun_init_succ_sub`,
  `subtreeGenFunContaining_init_succ_sub`, `algSubtreeGenFun_init_succ_sub`.

## Source correspondence

Formalizes Theorems 3.1–3.3 (`theo:subtreecondes`, `theo:subtreekcontainon`,
`theo:subtreekcontainontwo`, L304–417), Algorithms 1–3 (`Algorithm:subtreenumaxfixedk`,
`Algorithm:subtreenumaxfixedkcontavertex`, `Algorithm:subtreenumaxfixedkconttwovertex`, L427–536),
and the exact-degree count difference `F_{≤ k}(·) - F_{≤ k - 1}(·)` (L1017) of
`ESandBCsdegk.tex` (`arXiv:2110.03307v1`).

## Formalization notes

See `Papers/arxiv-2110.03307/README.md` (`## Formalization Notes`) regarding the missing outer
summation `\sum_{m = 0}^{k - 1}` in Algorithm 3 Step 4 (L509).
-/

public section

namespace Papers.arxiv_2110_03307

open SimpleGraph

/-! ### 1. Leaf-Contraction Recurrences (Theorems 3.1, 3.2, 3.3) -/

section LeafContraction

variable {V : Type*} {T : SimpleGraph V} {R : Type*} [CommSemiring R]

private lemma deleteVerts_attachLeaf_eq {u v : V} (huv : T.Adj u v) {H : T.Subgraph}
    (hv : v ∈ H.verts) (hu : u ∉ H.verts) :
    (attachLeaf T u v huv H).deleteVerts {u} = H := by
  ext x y
  · simp only [Subgraph.deleteVerts_verts, attachLeaf_verts huv hv, Set.mem_sdiff,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨rfl | hx, hne⟩
      · exact absurd rfl hne
      · exact hx
    · intro hx
      exact ⟨Or.inr hx, fun h ↦ hu (h ▸ hx)⟩
  · simp only [Subgraph.deleteVerts_adj, attachLeaf_def, Subgraph.sup_adj, subgraphOfAdj_adj,
      Sym2.eq_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨_, hxu, _, hyu, h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact h
      · exact absurd rfl hxu
      · exact absurd rfl hyu
    · intro h
      have hxH : x ∈ H.verts := H.edge_vert h
      have hyH : y ∈ H.verts := H.edge_vert h.symm
      exact ⟨Or.inl hxH, fun hxu ↦ hu (hxu ▸ hxH), Or.inl hyH, fun hyu ↦ hu (hyu ▸ hyH),
        Or.inl h⟩

private lemma isSubtreeMaxDeg_attachLeaf_iff [Finite V] (hT : T.IsTree) {u v : V}
    (hu : T.IsLeaf u) (huv : T.Adj u v) {k : ℕ} {H : T.Subgraph}
    (hv : v ∈ H.verts) (huH : u ∉ H.verts) :
    IsSubtreeMaxDeg T k (attachLeaf T u v huv H) ↔
      IsSubtreeMaxDeg T k H ∧ subgraphDegree H v + 1 ≤ k := by
  rw [isSubtreeMaxDeg_def, isSubtreeMaxDeg_def, maxDegLe_def, maxDegLe_def]
  constructor
  · rintro ⟨hsub, hdeg⟩
    have hdel := attachLeaf_deleteVerts_eq hT hu huv hsub
      (by rw [attachLeaf_verts huv hv]; exact Set.mem_insert u H.verts)
      (by rw [attachLeaf_verts huv hv]; exact Set.mem_insert_of_mem u hv)
    rw [deleteVerts_attachLeaf_eq huv hv huH] at hdel
    have hdeg_v : subgraphDegree H v + 1 ≤ k := by
      rw [← attachLeaf_subgraphDegree_base huv huH]
      exact hdeg v (by rw [attachLeaf_verts huv hv]; exact Set.mem_insert_of_mem u hv)
    refine ⟨⟨hdel.1, fun w hw ↦ ?_⟩, hdeg_v⟩
    by_cases hwv : w = v
    · subst hwv; omega
    · have hwu : w ≠ u := fun hwu ↦ huH (hwu ▸ hw)
      rw [← attachLeaf_subgraphDegree_other huv hwu hwv]
      exact hdeg w (by rw [attachLeaf_verts huv hv]; exact Set.mem_insert_of_mem u hw)
  · rintro ⟨⟨hsub, hdeg⟩, hdeg_v⟩
    refine ⟨attachLeaf_isSubtree hT huv hsub hv, fun w hw ↦ ?_⟩
    rw [attachLeaf_verts huv hv, Set.mem_insert_iff] at hw
    rcases hw with rfl | hw
    · rw [attachLeaf_subgraphDegree_leaf huv huH]
      omega
    · by_cases hwv : w = v
      · subst hwv
        rw [attachLeaf_subgraphDegree_base huv huH]
        exact hdeg_v
      · have hwu : w ≠ u := fun hwu ↦ huH (hwu ▸ hw)
        rw [attachLeaf_subgraphDegree_other huv hwu hwv]
        exact hdeg w hw

private lemma subtreeWeight_attachLeaf [Finite V] [DecidableEq V] {u v : V} (huv : T.Adj u v)
    (k : ℕ) (f : V → Fin (k + 1) → R) (g : Sym2 V → R) {H : T.Subgraph}
    (hv : v ∈ H.verts) (hu : u ∉ H.verts) :
    subtreeWeight k f g (attachLeaf T u v huv H) =
      (sumLe (f v) (subgraphDegree H v + 1) * (g s(u, v) * sumLe (f u) 1)) *
        ((∏ w ∈ (vertFinset H).erase v, sumLe (f w) (subgraphDegree H w)) *
          ∏ e ∈ edgeFinset H, g e) := by
  have hu_not_fin : u ∉ vertFinset H := by simpa [mem_vertFinset] using hu
  have he_not_fin : s(u, v) ∉ edgeFinset H := by
    simpa [mem_edgeFinset] using attachLeaf_edge_notMem hu
  have hv_fin : v ∈ vertFinset H := mem_vertFinset.mpr hv
  rw [subtreeWeight_def, vertFinset_attachLeaf huv hv, edgeFinset_attachLeaf huv H,
    Finset.prod_insert hu_not_fin, Finset.prod_insert he_not_fin,
    attachLeaf_subgraphDegree_leaf huv hu]
  rw [← Finset.mul_prod_erase (vertFinset H) _ hv_fin, attachLeaf_subgraphDegree_base huv hu]
  have herase :
      (∏ w ∈ (vertFinset H).erase v,
        sumLe (f w) (subgraphDegree (attachLeaf T u v huv H) w)) =
      ∏ w ∈ (vertFinset H).erase v, sumLe (f w) (subgraphDegree H w) := by
    refine Finset.prod_congr rfl fun w hw ↦ ?_
    have hwv : w ≠ v := (Finset.mem_erase.mp hw).1
    have hwu : w ≠ u := fun h ↦ hu_not_fin (h ▸ (Finset.mem_erase.mp hw).2)
    rw [attachLeaf_subgraphDegree_other huv hwu hwv]
  rw [herase]
  ring

private lemma subtreeWeight_liftInduce_contract [Finite V] [DecidableEq V] {u v : V}
    (huv : T.Adj u v) (k : ℕ) (f : V → Fin (k + 1) → R) (g : Sym2 V → R)
    (H₁ : (T.induce ({u}ᶜ : Set V)).Subgraph)
    (hv₁ : (⟨v, (T.ne_of_adj huv).symm⟩ : ({u}ᶜ : Set V)) ∈ H₁.verts) :
    subtreeWeight k (subtreeContractWeight f g u v)
      (fun e : Sym2 ({u}ᶜ : Set V) ↦ g (e.map Subtype.val)) H₁ =
      subtreeWeight k f g (liftInduceSubgraph T ({u}ᶜ : Set V) H₁) +
        subtreeWeight k f g (attachLeaf T u v huv (liftInduceSubgraph T ({u}ᶜ : Set V) H₁)) := by
  let v' : ({u}ᶜ : Set V) := ⟨v, (T.ne_of_adj huv).symm⟩
  let H := liftInduceSubgraph T ({u}ᶜ : Set V) H₁
  have hv : v ∈ H.verts := mem_verts_liftInduceSubgraph.mpr ⟨v'.2, hv₁⟩
  have hu : u ∉ H.verts := fun h ↦ verts_liftInduceSubgraph_subset H₁ h rfl
  have hv_fin : v ∈ vertFinset H := mem_vertFinset.mpr hv
  have hv₁_fin : v' ∈ vertFinset H₁ := mem_vertFinset.mpr hv₁
  have h1 :
      subtreeWeight k (subtreeContractWeight f g u v)
        (fun e : Sym2 ({u}ᶜ : Set V) ↦ g (e.map Subtype.val)) H₁ =
      sumLe (contractStep (f v) (g s(u, v) * sumLe (f u) 1)) (subgraphDegree H v) *
        ((∏ w ∈ (vertFinset H).erase v, sumLe (f w) (subgraphDegree H w)) *
          ∏ e ∈ edgeFinset H, g e) := by
    rw [subtreeWeight_def, ← Finset.mul_prod_erase (vertFinset H₁) _ hv₁_fin,
      subtreeContractWeight_self f g v'.2, liftInduceSubgraph_subgraphDegree H₁ v']
    have herase :
        (∏ w ∈ (vertFinset H₁).erase v',
          sumLe (subtreeContractWeight f g u v w) (subgraphDegree H₁ w)) =
        ∏ x ∈ (vertFinset H).erase v, sumLe (f x) (subgraphDegree H x) := by
      refine Finset.prod_bij (fun w _ ↦ w.1) ?_ ?_ ?_ ?_
      · intro w hw
        obtain ⟨hwv, hwH⟩ := Finset.mem_erase.mp hw
        refine Finset.mem_erase.mpr ⟨fun h ↦ hwv (Subtype.ext h), ?_⟩
        exact mem_vertFinset.mpr (mem_verts_liftInduceSubgraph.mpr ⟨w.2, mem_vertFinset.mp hwH⟩)
      · intro w₁ _ w₂ _ h
        exact Subtype.ext h
      · intro x hx
        obtain ⟨hxv, hxH⟩ := Finset.mem_erase.mp hx
        obtain ⟨hxu, hxH₁⟩ := mem_verts_liftInduceSubgraph.mp (mem_vertFinset.mp hxH)
        exact ⟨⟨x, hxu⟩, Finset.mem_erase.mpr ⟨fun h ↦ hxv (congrArg Subtype.val h),
          mem_vertFinset.mpr hxH₁⟩, rfl⟩
      · intro w hw
        have hwv : w.1 ≠ v := fun h ↦ (Finset.mem_erase.mp hw).1 (Subtype.ext h)
        rw [subtreeContractWeight_ne f g w hwv, liftInduceSubgraph_subgraphDegree H₁ w]
    have hedge :
        (∏ e ∈ edgeFinset H₁, g (e.map Subtype.val)) = ∏ e ∈ edgeFinset H, g e := by
      rw [edgeFinset_liftInduceSubgraph, Finset.prod_map]
      rfl
    rw [herase, hedge, mul_assoc]
  have h2 :
      subtreeWeight k f g H =
      sumLe (f v) (subgraphDegree H v) *
        ((∏ w ∈ (vertFinset H).erase v, sumLe (f w) (subgraphDegree H w)) *
          ∏ e ∈ edgeFinset H, g e) := by
    rw [subtreeWeight_def, ← Finset.mul_prod_erase (vertFinset H) _ hv_fin, mul_assoc]
  rw [h1, h2, subtreeWeight_attachLeaf huv k f g hv hu, ← add_mul, sumLe_contractStep]

private theorem subtreeGenFunContaining_leaf_contraction_aux [Finite V] (hT : T.IsTree)
    {u v : V} (hu : T.IsLeaf u) (huv : T.Adj u v) (k : ℕ) (f : V → Fin (k + 1) → R)
    (g : Sym2 V → R) (V_S : Set V) (huS : u ∉ V_S) [DecidableEq V] :
    subtreeGenFunContaining T k f g V_S =
      subtreeGenFunContaining (T.induce ({u}ᶜ : Set V)) k
        (subtreeContractWeight f g u v) (fun e ↦ g (e.map Subtype.val))
        (Subtype.val ⁻¹' V_S) +
        if V_S = ∅ then ∑ j : Fin (k + 1), f u j else 0 := by
  classical
  let T' := T.induce ({u}ᶜ : Set V)
  let f' := subtreeContractWeight f g u v
  let g' : Sym2 ({u}ᶜ : Set V) → R := fun e ↦ g (e.map Subtype.val)
  let v' : ({u}ᶜ : Set V) := ⟨v, (T.ne_of_adj huv).symm⟩
  let S := subgraphFinset {H : T.Subgraph | IsSubtreeMaxDegContaining T k V_S H}
  let S' :=
    subgraphFinset {H₁ : T'.Subgraph | IsSubtreeMaxDegContaining T' k (Subtype.val ⁻¹' V_S) H₁}
  let Sv := S.filter (fun H ↦ v ∈ H.verts)
  let Snv := S.filter (fun H ↦ v ∉ H.verts)
  let T1 := Sv.filter (fun H ↦ u ∉ H.verts)
  let T1' := Sv.filter (fun H ↦ u ∈ H.verts)
  let T2 := Snv.filter (fun H ↦ u ∉ H.verts)
  let T3 := Snv.filter (fun H ↦ u ∈ H.verts)
  let T1p := S'.filter (fun H₁ ↦ v' ∈ H₁.verts)
  let T2p := S'.filter (fun H₁ ↦ v' ∉ H₁.verts)
  have hS_split :
      ∑ H ∈ S, subtreeWeight k f g H =
        (∑ H ∈ T1, subtreeWeight k f g H + ∑ H ∈ T1', subtreeWeight k f g H) +
          (∑ H ∈ T2, subtreeWeight k f g H + ∑ H ∈ T3, subtreeWeight k f g H) := by
    have h1 : ∑ H ∈ T1', subtreeWeight k f g H + ∑ H ∈ T1, subtreeWeight k f g H =
        ∑ H ∈ Sv, subtreeWeight k f g H :=
      Finset.sum_filter_add_sum_filter_not Sv (fun H ↦ u ∈ H.verts) _
    have h2 : ∑ H ∈ T3, subtreeWeight k f g H + ∑ H ∈ T2, subtreeWeight k f g H =
        ∑ H ∈ Snv, subtreeWeight k f g H :=
      Finset.sum_filter_add_sum_filter_not Snv (fun H ↦ u ∈ H.verts) _
    rw [add_comm (∑ H ∈ T1, _), h1, add_comm (∑ H ∈ T2, _), h2,
      Finset.sum_filter_add_sum_filter_not S (fun H ↦ v ∈ H.verts)]
  have hSp_split :
      ∑ H₁ ∈ S', subtreeWeight k f' g' H₁ =
        ∑ H₁ ∈ T1p, subtreeWeight k f' g' H₁ + ∑ H₁ ∈ T2p, subtreeWeight k f' g' H₁ :=
    (Finset.sum_filter_add_sum_filter_not S' (fun H₁ ↦ v' ∈ H₁.verts) _).symm
  have hVS_lift : ∀ H₁ : T'.Subgraph,
      V_S ⊆ (liftInduceSubgraph T ({u}ᶜ : Set V) H₁).verts ↔ Subtype.val ⁻¹' V_S ⊆ H₁.verts := by
    intro H₁
    constructor
    · intro hsub w hw
      exact (mem_verts_liftInduceSubgraph.mp (hsub hw)).2
    · intro hsub x hx
      have hxu : x ≠ u := fun h ↦ huS (h ▸ hx)
      exact mem_verts_liftInduceSubgraph.mpr ⟨hxu, hsub hx⟩
  -- Part 1: T1' matches attachLeaf on T1
  let T1le := T1.filter (fun H ↦ subgraphDegree H v + 1 ≤ k)
  have hT1'_eq : ∑ H ∈ T1', subtreeWeight k f g H =
      ∑ H ∈ T1, subtreeWeight k f g (attachLeaf T u v huv H) := by
    have hsub_sum : ∑ H ∈ T1le, subtreeWeight k f g (attachLeaf T u v huv H) =
        ∑ H ∈ T1, subtreeWeight k f g (attachLeaf T u v huv H) := by
      refine Finset.sum_subset (Finset.filter_subset _ _) fun H hH hnot ↦ ?_
      have hvH : v ∈ H.verts := (Finset.mem_filter.mp (Finset.mem_filter.mp hH).1).2
      have huH : u ∉ H.verts := (Finset.mem_filter.mp hH).2
      have hdeg : k < subgraphDegree H v + 1 := by
        have : ¬ subgraphDegree H v + 1 ≤ k := fun hle ↦
          hnot (Finset.mem_filter.mpr ⟨hH, hle⟩)
        omega
      rw [subtreeWeight_attachLeaf huv k f g hvH huH, sumLe_of_lt (f v) hdeg, zero_mul, zero_mul]
    rw [← hsub_sum]
    symm
    refine Finset.sum_bij (fun H _ ↦ attachLeaf T u v huv H) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro H hH
      obtain ⟨hHT1, hdeg⟩ := Finset.mem_filter.mp hH
      obtain ⟨hHSv, huH⟩ := Finset.mem_filter.mp hHT1
      obtain ⟨hHS, hvH⟩ := Finset.mem_filter.mp hHSv
      have hdeg_ok := isSubtreeMaxDegContaining_def T k V_S H |>.mp (mem_subgraphFinset.mp hHS)
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨mem_subgraphFinset.mpr ?_, ?_⟩, ?_⟩
      · refine isSubtreeMaxDegContaining_def T k V_S _ |>.mpr
          ⟨(isSubtreeMaxDeg_attachLeaf_iff hT hu huv hvH huH).mpr ⟨hdeg_ok.1, hdeg⟩, ?_⟩
        rw [attachLeaf_verts huv hvH]
        exact Set.Subset.trans hdeg_ok.2 (Set.subset_insert u H.verts)
      · rw [attachLeaf_verts huv hvH]; exact Set.mem_insert_of_mem u hvH
      · rw [attachLeaf_verts huv hvH]; exact Set.mem_insert u H.verts
    · intro H₁ h₁ H₂ h₂ heq
      have hv₁ : v ∈ H₁.verts := (Finset.mem_filter.mp (Finset.mem_filter.mp
        (Finset.mem_filter.mp h₁).1).1).2
      have hu₁ : u ∉ H₁.verts := (Finset.mem_filter.mp (Finset.mem_filter.mp h₁).1).2
      have hv₂ : v ∈ H₂.verts := (Finset.mem_filter.mp (Finset.mem_filter.mp
        (Finset.mem_filter.mp h₂).1).1).2
      have hu₂ : u ∉ H₂.verts := (Finset.mem_filter.mp (Finset.mem_filter.mp h₂).1).2
      have hdel := congrArg (fun G : T.Subgraph ↦ G.deleteVerts {u}) heq
      rwa [deleteVerts_attachLeaf_eq huv hv₁ hu₁, deleteVerts_attachLeaf_eq huv hv₂ hu₂] at hdel
    · intro H' hH'
      obtain ⟨hH'Sv, huH'⟩ := Finset.mem_filter.mp hH'
      obtain ⟨hH'S, hvH'⟩ := Finset.mem_filter.mp hH'Sv
      have hH'_ok := isSubtreeMaxDegContaining_def T k V_S H' |>.mp (mem_subgraphFinset.mp hH'S)
      obtain ⟨_, hdel_eq⟩ := attachLeaf_deleteVerts_eq hT hu huv
        (isSubtreeMaxDeg_def T k H' |>.mp hH'_ok.1).1 huH' hvH'
      let H := H'.deleteVerts {u}
      have hvH : v ∈ H.verts := ⟨hvH', v'.2⟩
      have huH : u ∉ H.verts := fun h ↦ h.2 rfl
      have hH_ok : IsSubtreeMaxDeg T k H ∧ subgraphDegree H v + 1 ≤ k :=
        (isSubtreeMaxDeg_attachLeaf_iff hT hu huv hvH huH).mp (hdel_eq.symm ▸ hH'_ok.1)
      have hVS_H : V_S ⊆ H.verts := by
        intro x hx
        exact ⟨hH'_ok.2 hx, fun hxu ↦ huS (hxu ▸ hx)⟩
      have hmemH : H ∈ T1le := Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨mem_subgraphFinset.mpr
          (isSubtreeMaxDegContaining_def T k V_S H |>.mpr ⟨hH_ok.1, hVS_H⟩), hvH⟩, huH⟩, hH_ok.2⟩
      exact ⟨H, hmemH, hdel_eq⟩
  -- Part 2: T1p matches T1 + attachLeaf T1
  have hT1p_eq : ∑ H₁ ∈ T1p, subtreeWeight k f' g' H₁ =
      ∑ H ∈ T1, subtreeWeight k f g H + ∑ H ∈ T1, subtreeWeight k f g (attachLeaf T u v huv H) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_bij (fun H₁ _ ↦ liftInduceSubgraph T ({u}ᶜ : Set V) H₁) ?_ ?_ ?_ ?_
    · intro H₁ hH₁
      obtain ⟨hH₁S', hv₁⟩ := Finset.mem_filter.mp hH₁
      have hH₁_ok := isSubtreeMaxDegContaining_def T' k (Subtype.val ⁻¹' V_S) H₁ |>.mp
        (mem_subgraphFinset.mp hH₁S')
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨mem_subgraphFinset.mpr ?_, ?_⟩, ?_⟩
      · exact isSubtreeMaxDegContaining_def T k V_S _ |>.mpr
          ⟨isSubtreeMaxDeg_liftInduceSubgraph_iff.mpr hH₁_ok.1, (hVS_lift H₁).mpr hH₁_ok.2⟩
      · exact mem_verts_liftInduceSubgraph.mpr ⟨v'.2, hv₁⟩
      · exact fun h ↦ verts_liftInduceSubgraph_subset H₁ h rfl
    · intro _ _ _ _ heq
      exact liftInduceSubgraph_injective heq
    · intro H hH
      obtain ⟨hHSv, huH⟩ := Finset.mem_filter.mp hH
      obtain ⟨hHS, hvH⟩ := Finset.mem_filter.mp hHSv
      have hH_ok := isSubtreeMaxDegContaining_def T k V_S H |>.mp (mem_subgraphFinset.mp hHS)
      have hsub : H.verts ⊆ ({u}ᶜ : Set V) := fun x hx hxu ↦ huH (hxu ▸ hx)
      obtain ⟨H₁, hH₁_eq⟩ := exists_liftInduceSubgraph_eq hsub
      have hv₁ : v' ∈ H₁.verts := by
        have : v ∈ (liftInduceSubgraph T ({u}ᶜ : Set V) H₁).verts := hH₁_eq.symm ▸ hvH
        exact (mem_verts_liftInduceSubgraph.mp this).2
      have hH₁_deg : IsSubtreeMaxDeg T' k H₁ :=
        isSubtreeMaxDeg_liftInduceSubgraph_iff.mp (hH₁_eq.symm ▸ hH_ok.1)
      have hH₁_VS : Subtype.val ⁻¹' V_S ⊆ H₁.verts :=
        (hVS_lift H₁).mp (hH₁_eq.symm ▸ hH_ok.2)
      exact ⟨H₁, Finset.mem_filter.mpr ⟨mem_subgraphFinset.mpr
        (isSubtreeMaxDegContaining_def T' k (Subtype.val ⁻¹' V_S) H₁ |>.mpr ⟨hH₁_deg, hH₁_VS⟩),
        hv₁⟩, hH₁_eq⟩
    · intro H₁ hH₁
      exact subtreeWeight_liftInduce_contract huv k f g H₁ (Finset.mem_filter.mp hH₁).2
  -- Part 3: T2p matches T2
  have hT2p_eq : ∑ H₁ ∈ T2p, subtreeWeight k f' g' H₁ = ∑ H ∈ T2, subtreeWeight k f g H := by
    refine Finset.sum_bij (fun H₁ _ ↦ liftInduceSubgraph T ({u}ᶜ : Set V) H₁) ?_ ?_ ?_ ?_
    · intro H₁ hH₁
      obtain ⟨hH₁S', hv₁⟩ := Finset.mem_filter.mp hH₁
      have hH₁_ok := isSubtreeMaxDegContaining_def T' k (Subtype.val ⁻¹' V_S) H₁ |>.mp
        (mem_subgraphFinset.mp hH₁S')
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨mem_subgraphFinset.mpr ?_, ?_⟩, ?_⟩
      · exact isSubtreeMaxDegContaining_def T k V_S _ |>.mpr
          ⟨isSubtreeMaxDeg_liftInduceSubgraph_iff.mpr hH₁_ok.1, (hVS_lift H₁).mpr hH₁_ok.2⟩
      · exact fun hvH ↦ hv₁ (mem_verts_liftInduceSubgraph.mp hvH).2
      · exact fun h ↦ verts_liftInduceSubgraph_subset H₁ h rfl
    · intro _ _ _ _ heq
      exact liftInduceSubgraph_injective heq
    · intro H hH
      obtain ⟨hHSnv, huH⟩ := Finset.mem_filter.mp hH
      obtain ⟨hHS, hvH⟩ := Finset.mem_filter.mp hHSnv
      have hH_ok := isSubtreeMaxDegContaining_def T k V_S H |>.mp (mem_subgraphFinset.mp hHS)
      have hsub : H.verts ⊆ ({u}ᶜ : Set V) := fun x hx hxu ↦ huH (hxu ▸ hx)
      obtain ⟨H₁, hH₁_eq⟩ := exists_liftInduceSubgraph_eq hsub
      have hv₁ : v' ∉ H₁.verts := fun hv₁ ↦
        hvH (hH₁_eq ▸ mem_verts_liftInduceSubgraph.mpr ⟨v'.2, hv₁⟩)
      have hH₁_deg : IsSubtreeMaxDeg T' k H₁ :=
        isSubtreeMaxDeg_liftInduceSubgraph_iff.mp (hH₁_eq.symm ▸ hH_ok.1)
      have hH₁_VS : Subtype.val ⁻¹' V_S ⊆ H₁.verts :=
        (hVS_lift H₁).mp (hH₁_eq.symm ▸ hH_ok.2)
      exact ⟨H₁, Finset.mem_filter.mpr ⟨mem_subgraphFinset.mpr
        (isSubtreeMaxDegContaining_def T' k (Subtype.val ⁻¹' V_S) H₁ |>.mpr ⟨hH₁_deg, hH₁_VS⟩),
        hv₁⟩, hH₁_eq⟩
    · intro H₁ hH₁
      have hv₁ : v' ∉ H₁.verts := (Finset.mem_filter.mp hH₁).2
      rw [subtreeWeight_liftInduceSubgraph, subtreeWeight_def, subtreeWeight_def]
      congr 1
      refine Finset.prod_congr rfl fun w hw ↦ ?_
      have hwv : w.1 ≠ v := fun h ↦ by
        have hw_eq : w = v' := Subtype.ext h
        exact hv₁ (hw_eq ▸ mem_vertFinset.mp hw)
      change sumLe (subtreeContractWeight f g u v w) (subgraphDegree H₁ w) =
        sumLe (f w.1) (subgraphDegree H₁ w)
      rw [subtreeContractWeight_ne f g w hwv]
  -- Part 4: T3 is {singletonSubgraph u} when V_S = ∅, else ∅
  have hT3_eq : ∑ H ∈ T3, subtreeWeight k f g H =
      if V_S = ∅ then ∑ j : Fin (k + 1), f u j else 0 := by
    by_cases hVS_empty : V_S = ∅
    · subst hVS_empty
      have hT3_single : T3 = {T.singletonSubgraph u} := by
        ext H
        simp only [T3, Snv, S, Finset.mem_filter, mem_subgraphFinset, Set.mem_ofPred_eq,
          Finset.mem_singleton]
        constructor
        · rintro ⟨⟨hH, hvH⟩, huH⟩
          have htree := (isSubtreeMaxDeg_def T k H |>.mp
            (isSubtreeMaxDegContaining_def T k ∅ H |>.mp hH).1).1
          exact eq_singletonSubgraph_of_leaf_not_neighbor hT hu huv htree huH hvH
        · rintro rfl
          refine ⟨⟨isSubtreeMaxDegContaining_def T k ∅ _ |>.mpr
            ⟨isSubtreeMaxDeg_singleton T k u, Set.empty_subset _⟩, ?_⟩, ?_⟩
          · simp only [singletonSubgraph_verts, Set.mem_singleton_iff]
            exact v'.2
          · simp
      rw [hT3_single, Finset.sum_singleton, subtreeWeight_singleton, sumLe_zero,
        ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
    · have hT3_empty : T3 = ∅ := by
        ext H
        simp only [T3, Snv, S, Finset.mem_filter, mem_subgraphFinset, Set.mem_ofPred_eq,
          Finset.notMem_empty, iff_false]
        rintro ⟨⟨hH, hvH⟩, huH⟩
        have hH' := isSubtreeMaxDegContaining_def T k V_S H |>.mp hH
        have htree := (isSubtreeMaxDeg_def T k H |>.mp hH'.1).1
        have heq := eq_singletonSubgraph_of_leaf_not_neighbor hT hu huv htree huH hvH
        obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr hVS_empty
        have hxu : x = u := by
          have : x ∈ (T.singletonSubgraph u).verts := heq ▸ hH'.2 hx
          simpa using this
        exact huS (hxu ▸ hx)
      rw [hT3_empty, Finset.sum_empty, ite_eq_right_iff.mpr (fun h ↦ absurd h hVS_empty)]
  rw [subtreeGenFunContaining_def, subtreeGenFunContaining_def]
  change ∑ H ∈ S, subtreeWeight k f g H = ∑ H₁ ∈ S', subtreeWeight k f' g' H₁ + _
  rw [hS_split, hSp_split, hT1'_eq, ← hT1p_eq, hT2p_eq, hT3_eq]
  ring

/-- Theorem 3.1 (`\label{theo:subtreecondes}`, L304–310): leaf-contraction recurrence for the
maximum-degree subtree generating function `F_{≤ k}(T; f, g)`. -/
theorem subtreeGenFun_leaf_contraction [Finite V] (hT : T.IsTree) {u v : V} (hu : T.IsLeaf u)
    (huv : T.Adj u v) (k : ℕ) (f : V → Fin (k + 1) → R) (g : Sym2 V → R) [DecidableEq V] :
    subtreeGenFun T k f g =
      subtreeGenFun (T.induce ({u}ᶜ : Set V)) k (subtreeContractWeight f g u v)
        (fun e ↦ g (e.map Subtype.val)) + ∑ j : Fin (k + 1), f u j := by
  have h1 : subtreeGenFun T k f g = subtreeGenFunContaining T k f g ∅ := by
    rw [subtreeGenFun_def, subtreeGenFunContaining_def]
    congr 1; ext H; simp [isSubtreeMaxDegContaining_def]
  have h2 :
      subtreeGenFun (T.induce ({u}ᶜ : Set V)) k (subtreeContractWeight f g u v)
        (fun e ↦ g (e.map Subtype.val)) =
      subtreeGenFunContaining (T.induce ({u}ᶜ : Set V)) k (subtreeContractWeight f g u v)
        (fun e ↦ g (e.map Subtype.val)) (Subtype.val ⁻¹' ∅) := by
    rw [subtreeGenFun_def, subtreeGenFunContaining_def]
    congr 1; ext H; simp [isSubtreeMaxDegContaining_def]
  rw [h1, h2, subtreeGenFunContaining_leaf_contraction_aux hT hu huv k f g ∅ (Set.notMem_empty u),
    ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]

/-- Leaf-contraction recurrence for `F_{≤ k}(T; f, g; V_S)` when `V_S` is nonempty and excludes
the contracted leaf `u`. -/
theorem subtreeGenFunContaining_leaf_contraction [Finite V] (hT : T.IsTree) {u v : V}
    (hu : T.IsLeaf u) (huv : T.Adj u v) (k : ℕ) (f : V → Fin (k + 1) → R) (g : Sym2 V → R)
    (V_S : Set V) (hVS_ne : V_S.Nonempty) (huS : u ∉ V_S) [DecidableEq V] :
    subtreeGenFunContaining T k f g V_S =
      subtreeGenFunContaining (T.induce ({u}ᶜ : Set V)) k (subtreeContractWeight f g u v)
        (fun e ↦ g (e.map Subtype.val)) (Subtype.val ⁻¹' V_S) := by
  rw [subtreeGenFunContaining_leaf_contraction_aux hT hu huv k f g V_S huS,
    ite_eq_right_iff.mpr (fun h ↦ absurd h hVS_ne.ne_empty), add_zero]

/-- Theorem 3.2 (`\label{theo:subtreekcontainon}`, L409–412): leaf-contraction invariance for
subtrees containing a prescribed vertex `v_i ≠ u`. -/
theorem subtreeGenFunVert_leaf_contraction [Finite V] (hT : T.IsTree) {u v : V} (hu : T.IsLeaf u)
    (huv : T.Adj u v) (k : ℕ) (f : V → Fin (k + 1) → R) (g : Sym2 V → R)
    {v_i : V} (hvi : v_i ≠ u) [DecidableEq V] :
    subtreeGenFunVert T k f g v_i =
      subtreeGenFunVert (T.induce ({u}ᶜ : Set V)) k (subtreeContractWeight f g u v)
        (fun e ↦ g (e.map Subtype.val)) ⟨v_i, hvi⟩ := by
  have hpre : (Subtype.val ⁻¹' ({v_i} : Set V) : Set ({u}ᶜ : Set V)) = {⟨v_i, hvi⟩} := by
    ext ⟨x, hx⟩; simp [Subtype.ext_iff]
  rw [subtreeGenFunVert_def, subtreeGenFunVert_def,
    subtreeGenFunContaining_leaf_contraction hT hu huv k f g {v_i}
      (Set.singleton_nonempty v_i) (by simp [hvi.symm]), hpre]

/-- Theorem 3.3 (`\label{theo:subtreekcontainontwo}`, L414–417): leaf-contraction invariance for
subtrees containing two distinct vertices `v_i ≠ u` and `v_j ≠ u`. -/
theorem subtreeGenFunTwoVerts_leaf_contraction [Finite V] (hT : T.IsTree) {u v : V}
    (hu : T.IsLeaf u) (huv : T.Adj u v) (k : ℕ) (f : V → Fin (k + 1) → R) (g : Sym2 V → R)
    {v_i v_j : V} (hvi : v_i ≠ u) (hvj : v_j ≠ u) (_hvij : v_i ≠ v_j) [DecidableEq V] :
    subtreeGenFunTwoVerts T k f g v_i v_j =
      subtreeGenFunTwoVerts (T.induce ({u}ᶜ : Set V)) k (subtreeContractWeight f g u v)
        (fun e ↦ g (e.map Subtype.val)) ⟨v_i, hvi⟩ ⟨v_j, hvj⟩ := by
  have hpre :
      (Subtype.val ⁻¹' ({v_i, v_j} : Set V) : Set ({u}ᶜ : Set V)) = {⟨v_i, hvi⟩, ⟨v_j, hvj⟩} := by
    ext ⟨x, hx⟩; simp [Subtype.ext_iff]
  rw [subtreeGenFunTwoVerts_def, subtreeGenFunTwoVerts_def,
    subtreeGenFunContaining_leaf_contraction hT hu huv k f g {v_i, v_j}
      (Set.insert_nonempty v_i {v_j}) (by simp [hvi.symm, hvj.symm]), hpre]

end LeafContraction

/-! ### 2. Single-Vertex and Path Base Cases -/

section BaseCases

variable {V : Type*} {T : SimpleGraph V} {R : Type*} [CommSemiring R]

/-- Single-vertex base case for `F_{≤ k}(T; f, g)` (Algorithm 1, Step 4). -/
theorem subtreeGenFun_of_subsingleton [Subsingleton V] (T : SimpleGraph V) (k : ℕ)
    (f : V → Fin (k + 1) → R) (g : Sym2 V → R) (p : V) :
    subtreeGenFun T k f g = ∑ j : Fin (k + 1), f p j := by
  have hset : subgraphFinset {H : T.Subgraph | IsSubtreeMaxDeg T k H} =
      {T.singletonSubgraph p} := by
    ext H
    simp only [mem_subgraphFinset, Set.mem_ofPred_eq, Finset.mem_singleton]
    constructor
    · intro hH
      have htree := (isSubtreeMaxDeg_def T k H |>.mp hH).1
      ext x y
      · simp only [singletonSubgraph_verts, Set.mem_singleton_iff]
        refine ⟨fun _ ↦ Subsingleton.elim x p, fun h ↦ ?_⟩
        obtain ⟨z, hz⟩ := htree.nonempty_verts
        rwa [h, Subsingleton.elim p z]
      · simp only [singletonSubgraph_adj]
        exact ⟨fun hadj ↦ T.ne_of_adj (H.adj_sub hadj) (Subsingleton.elim x y), False.elim⟩
    · rintro rfl
      exact isSubtreeMaxDeg_singleton T k p
  rw [subtreeGenFun_def, hset, Finset.sum_singleton, subtreeWeight_singleton, sumLe_zero]

/-- Single-vertex base case expressed via `sumLe (f p) 0`. -/
theorem subtreeGenFun_of_subsingleton_eq_sumLe [Subsingleton V] (T : SimpleGraph V) (k : ℕ)
    (f : V → Fin (k + 1) → R) (g : Sym2 V → R) (p : V) :
    subtreeGenFun T k f g = sumLe (f p) 0 := by
  rw [subtreeGenFun_of_subsingleton T k f g p, sumLe_zero]

/-- Single-vertex base case for `F_{≤ k}(T; f, g; v_i)` (Algorithm 2, Step 4). -/
theorem subtreeGenFunVert_of_subsingleton [Subsingleton V] (T : SimpleGraph V) (k : ℕ)
    (f : V → Fin (k + 1) → R) (g : Sym2 V → R) (v_i : V) :
    subtreeGenFunVert T k f g v_i = ∑ j : Fin (k + 1), f v_i j := by
  have hset : subgraphFinset {H : T.Subgraph | IsSubtreeMaxDegContaining T k {v_i} H} =
      {T.singletonSubgraph v_i} := by
    ext H
    simp only [mem_subgraphFinset, Set.mem_ofPred_eq, Finset.mem_singleton]
    constructor
    · intro hH
      have hsub := (isSubtreeMaxDegContaining_def T k {v_i} H |>.mp hH).2
      ext x y
      · simp only [singletonSubgraph_verts, Set.mem_singleton_iff]
        exact ⟨fun _ ↦ Subsingleton.elim x v_i, fun h ↦ h ▸ hsub (Set.mem_singleton v_i)⟩
      · simp only [singletonSubgraph_adj]
        exact ⟨fun hadj ↦ T.ne_of_adj (H.adj_sub hadj) (Subsingleton.elim x y), False.elim⟩
    · rintro rfl
      exact isSubtreeMaxDegContaining_def T k {v_i} _ |>.mpr
        ⟨isSubtreeMaxDeg_singleton T k v_i, by simp⟩
  rw [subtreeGenFunVert_def, subtreeGenFunContaining_def, hset, Finset.sum_singleton,
    subtreeWeight_singleton, sumLe_zero]

private lemma eq_pathSubgraph_of_forall_mem_support (hT : T.IsTree) {v_i v_j : V}
    (hpath : ∀ w : V, w ∈ (hT.uniquePath v_i v_j).support) {H : T.Subgraph}
    (hH : H.IsSubtree) (hsub : ({v_i, v_j} : Set V) ⊆ H.verts) :
    H = hT.pathSubgraph v_i v_j := by
  have hle : hT.pathSubgraph v_i v_j ≤ H :=
    hT.pathSubgraph_le_of_isSubtree hH (hsub (by simp)) (hsub (by simp))
  refine eq_of_isSubtree_verts_eq hT hH (hT.isSubtree_pathSubgraph v_i v_j) ?_
  ext w
  exact ⟨fun _ ↦ hT.mem_verts_pathSubgraph_iff.mpr (hpath w), fun hw ↦ hle.1 hw⟩

private lemma neighborSet_pathSubgraph_getVert (hT : T.IsTree) (v_i v_j : V) {r : ℕ}
    (hr : r ≤ (hT.uniquePath v_i v_j).length) :
    (hT.pathSubgraph v_i v_j).neighborSet ((hT.uniquePath v_i v_j).getVert r) =
      {x : V | (r < (hT.uniquePath v_i v_j).length ∧
          x = (hT.uniquePath v_i v_j).getVert (r + 1)) ∨
        (1 ≤ r ∧ x = (hT.uniquePath v_i v_j).getVert (r - 1))} := by
  let p := hT.uniquePath v_i v_j
  have hp : p.IsPath := hT.uniquePath_isPath v_i v_j
  have hrp : r ≤ p.length := hr
  ext x
  simp only [Subgraph.mem_neighborSet, IsTree.pathSubgraph_def, Walk.toSubgraph_adj_iff,
    Sym2.eq_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨i, (⟨h1, h2⟩ | ⟨h1, h2⟩), hi⟩
    · have hir : i = r := hp.getVert_injOn (le_of_lt hi) hrp h1
      subst hir
      exact Or.inl ⟨hi, h2.symm⟩
    · have hir : i + 1 = r := hp.getVert_injOn hi hrp h2
      have hr1 : 1 ≤ r := by omega
      have hidx : i = r - 1 := by omega
      exact Or.inr ⟨hr1, by rw [← hidx, h1]⟩
  · rintro (⟨hlt, rfl⟩ | ⟨hr1, rfl⟩)
    · exact ⟨r, Or.inl ⟨rfl, rfl⟩, hlt⟩
    · have hlt : r - 1 < p.length := by omega
      have hsucc : r - 1 + 1 = r := by omega
      exact ⟨r - 1, Or.inr ⟨rfl, by rw [hsucc]⟩, hlt⟩

private lemma subtreeWeight_pathSubgraph [Finite V] (hT : T.IsTree) {v_i v_j : V}
    (hvij : v_i ≠ v_j) (k : ℕ) (f : V → Fin (k + 1) → R) (g : Sym2 V → R) :
    subtreeWeight k f g (hT.pathSubgraph v_i v_j) =
      sumLe (f v_i) 1 * sumLe (f v_j) 1 *
        (∏ r ∈ Finset.Ico 1 (hT.uniquePath v_i v_j).length,
          sumLe (f ((hT.uniquePath v_i v_j).getVert r)) 2) *
        (∏ r ∈ Finset.range (hT.uniquePath v_i v_j).length,
          g s((hT.uniquePath v_i v_j).getVert r, (hT.uniquePath v_i v_j).getVert (r + 1))) := by
  classical
  let p := hT.uniquePath v_i v_j
  let l := p.length
  let P := hT.pathSubgraph v_i v_j
  have hp : p.IsPath := hT.uniquePath_isPath v_i v_j
  have hl : 0 < l := by
    by_contra hlt
    have hl0 : l = 0 := by omega
    exact hvij (Walk.eq_of_length_eq_zero hl0)
  have hdeg0 : subgraphDegree P (p.getVert 0) = 1 := by
    rw [subgraphDegree_def, neighborSet_pathSubgraph_getVert hT v_i v_j (Nat.zero_le l)]
    have hset :
        {x : V | (0 < l ∧ x = p.getVert 1) ∨ (1 ≤ 0 ∧ x = p.getVert (0 - 1))} = {p.getVert 1} := by
      ext x; simp [hl]
    rw [hset, Set.ncard_singleton]
  have hdegl : subgraphDegree P (p.getVert l) = 1 := by
    rw [subgraphDegree_def, neighborSet_pathSubgraph_getVert hT v_i v_j le_rfl]
    have h1l : 1 ≤ l := hl
    have hset :
        {x : V | (l < l ∧ x = p.getVert (l + 1)) ∨ (1 ≤ l ∧ x = p.getVert (l - 1))} =
          {p.getVert (l - 1)} := by
      ext x; simp [h1l]
    rw [hset, Set.ncard_singleton]
  have hdeg_mid : ∀ r ∈ Finset.Ico 1 l, subgraphDegree P (p.getVert r) = 2 := by
    intro r hr
    obtain ⟨hr1, hrl⟩ := Finset.mem_Ico.mp hr
    rw [subgraphDegree_def, neighborSet_pathSubgraph_getVert hT v_i v_j (le_of_lt hrl)]
    have hset :
        {x : V | (r < l ∧ x = p.getVert (r + 1)) ∨ (1 ≤ r ∧ x = p.getVert (r - 1))} =
          {p.getVert (r + 1), p.getVert (r - 1)} := by
      ext x; simp [hrl, hr1]
    have hne : p.getVert (r + 1) ≠ p.getVert (r - 1) := by
      intro heq
      have hidx := hp.getVert_injOn hrl (by omega : r - 1 ≤ l) heq
      omega
    rw [hset, Set.ncard_pair hne]
  have hv_prod :
      (∏ w ∈ vertFinset P, sumLe (f w) (subgraphDegree P w)) =
        sumLe (f v_i) 1 * sumLe (f v_j) 1 *
          ∏ r ∈ Finset.Ico 1 l, sumLe (f (p.getVert r)) 2 := by
    have hbij :
        (∏ r ∈ Finset.range (l + 1), sumLe (f (p.getVert r)) (subgraphDegree P (p.getVert r))) =
          ∏ w ∈ vertFinset P, sumLe (f w) (subgraphDegree P w) := by
      refine Finset.prod_bij (fun r _ ↦ p.getVert r) ?_ ?_ ?_ (fun _ _ ↦ rfl)
      · intro r _
        exact mem_vertFinset.mpr (hT.mem_verts_pathSubgraph_iff.mpr (p.getVert_mem_support r))
      · intro r₁ hr₁ r₂ hr₂ heq
        exact hp.getVert_injOn (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr₁))
          (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr₂)) heq
      · intro w hw
        obtain ⟨r, hwr, hrl⟩ := Walk.mem_support_iff_exists_getVert.mp
          (hT.mem_verts_pathSubgraph_iff.mp (mem_vertFinset.mp hw))
        exact ⟨r, Finset.mem_range.mpr (Nat.lt_succ_of_le hrl), hwr⟩
    have hrange : Finset.range (l + 1) = insert 0 (insert l (Finset.Ico 1 l)) := by
      ext r
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
      omega
    have h0_not : (0 : ℕ) ∉ insert l (Finset.Ico 1 l) := by
      simp only [Finset.mem_insert, Finset.mem_Ico]; omega
    have hl_not : l ∉ Finset.Ico 1 l := by simp
    rw [← hbij, hrange, Finset.prod_insert h0_not, Finset.prod_insert hl_not,
      hdeg0, hdegl, Walk.getVert_zero, Walk.getVert_length, ← mul_assoc]
    congr 1
    exact Finset.prod_congr rfl fun r hr ↦ by rw [hdeg_mid r hr]
  have he_prod :
      (∏ e ∈ edgeFinset P, g e) =
        ∏ r ∈ Finset.range l, g s(p.getVert r, p.getVert (r + 1)) := by
    symm
    refine Finset.prod_bij (fun r _ ↦ s(p.getVert r, p.getVert (r + 1))) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro r hr
      exact mem_edgeFinset.mpr (p.toSubgraph_adj_getVert (Finset.mem_range.mp hr))
    · intro r₁ hr₁ r₂ hr₂ heq
      have h1 : r₁ < l := Finset.mem_range.mp hr₁
      have h2 : r₂ < l := Finset.mem_range.mp hr₂
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨ha, _⟩ | ⟨ha, hb⟩
      · exact hp.getVert_injOn (le_of_lt h1) (le_of_lt h2) ha
      · have e1 := hp.getVert_injOn (le_of_lt h1) h2 ha
        have e2 := hp.getVert_injOn h1 (le_of_lt h2) hb
        omega
    · intro e he
      induction e using Sym2.ind with | _ a b =>
        have hadj : p.toSubgraph.Adj a b := mem_edgeFinset.mp he
        obtain ⟨r, hr_eq, hrl⟩ := (Walk.toSubgraph_adj_iff p).mp hadj
        exact ⟨r, Finset.mem_range.mpr hrl, hr_eq⟩
  rw [subtreeWeight_def, hv_prod, he_prod]

/-- Path base case for `F_{≤ k}(T; f, g; v_i, v_j)` (Algorithm 3, Step 4, repaired per Erratum 3):
when every vertex of `T` lies on the unique path `p` between `v_i` and `v_j`, the generating
function equals the single-path weight product for all `k : ℕ`. -/
theorem subtreeGenFunTwoVerts_of_eq_path [Finite V] (hT : T.IsTree) {v_i v_j : V}
    (hvij : v_i ≠ v_j) (hpath : ∀ w : V, w ∈ (hT.uniquePath v_i v_j).support)
    (k : ℕ) (f : V → Fin (k + 1) → R) (g : Sym2 V → R) :
    subtreeGenFunTwoVerts T k f g v_i v_j =
      sumLe (f v_i) 1 * sumLe (f v_j) 1 *
        (∏ r ∈ Finset.Ico 1 (hT.uniquePath v_i v_j).length,
          sumLe (f ((hT.uniquePath v_i v_j).getVert r)) 2) *
        (∏ r ∈ Finset.range (hT.uniquePath v_i v_j).length,
          g s((hT.uniquePath v_i v_j).getVert r, (hT.uniquePath v_i v_j).getVert (r + 1))) := by
  let p := hT.uniquePath v_i v_j
  let l := p.length
  let P := hT.pathSubgraph v_i v_j
  have hp : p.IsPath := hT.uniquePath_isPath v_i v_j
  have hl : 0 < l := by
    by_contra hlt
    have hl0 : l = 0 := by omega
    exact hvij (Walk.eq_of_length_eq_zero hl0)
  by_cases hdeg : maxDegLe k P
  · have hset : subgraphFinset {H : T.Subgraph | IsSubtreeMaxDegContaining T k {v_i, v_j} H} =
        {P} := by
      ext H
      simp only [mem_subgraphFinset, Set.mem_ofPred_eq, Finset.mem_singleton]
      constructor
      · intro hH
        have hH' := isSubtreeMaxDegContaining_def T k {v_i, v_j} H |>.mp hH
        exact eq_pathSubgraph_of_forall_mem_support hT hpath
          (isSubtreeMaxDeg_def T k H |>.mp hH'.1).1 hH'.2
      · rintro rfl
        exact isSubtreeMaxDegContaining_def T k {v_i, v_j} P |>.mpr
          ⟨isSubtreeMaxDeg_def T k P |>.mpr ⟨hT.isSubtree_pathSubgraph v_i v_j, hdeg⟩,
            Set.pair_subset (hT.left_mem_verts_pathSubgraph v_i v_j)
              (hT.right_mem_verts_pathSubgraph v_i v_j)⟩
    rw [subtreeGenFunTwoVerts_def, subtreeGenFunContaining_def, hset, Finset.sum_singleton,
      subtreeWeight_pathSubgraph hT hvij k f g]
  · have hset : subgraphFinset {H : T.Subgraph | IsSubtreeMaxDegContaining T k {v_i, v_j} H} =
        ∅ := by
      ext H
      simp only [mem_subgraphFinset, Set.mem_ofPred_eq, Finset.notMem_empty, iff_false]
      intro hH
      have hH' := isSubtreeMaxDegContaining_def T k {v_i, v_j} H |>.mp hH
      have hH_sub := isSubtreeMaxDeg_def T k H |>.mp hH'.1
      have heq := eq_pathSubgraph_of_forall_mem_support hT hpath hH_sub.1 hH'.2
      rw [heq] at hH_sub
      exact hdeg hH_sub.2
    rw [subtreeGenFunTwoVerts_def, subtreeGenFunContaining_def, hset, Finset.sum_empty]
    have hbad : ∃ w ∈ P.verts, k < subgraphDegree P w := by
      by_contra hall
      push Not at hall
      exact hdeg (maxDegLe_def k P |>.mpr hall)
    obtain ⟨w, hwP, hkw⟩ := hbad
    obtain ⟨r, hwr, hrl⟩ := Walk.mem_support_iff_exists_getVert.mp
      (hT.mem_verts_pathSubgraph_iff.mp hwP)
    subst hwr
    have hrl' : r ≤ l := hrl
    by_cases hr0 : r = 0
    · subst hr0
      have h1 : subgraphDegree P (p.getVert 0) = 1 := by
        rw [subgraphDegree_def, neighborSet_pathSubgraph_getVert hT v_i v_j (Nat.zero_le l)]
        have hset1 :
            {x : V | (0 < l ∧ x = p.getVert 1) ∨ (1 ≤ 0 ∧ x = p.getVert (0 - 1))} =
              {p.getVert 1} := by
          ext x; simp [hl]
        rw [hset1, Set.ncard_singleton]
      rw [h1] at hkw
      rw [sumLe_of_lt (f v_i) hkw, zero_mul, zero_mul, zero_mul]
    · by_cases hrend : r = l
      · subst hrend
        have h1 : subgraphDegree P (p.getVert l) = 1 := by
          rw [subgraphDegree_def, neighborSet_pathSubgraph_getVert hT v_i v_j le_rfl]
          have h1l : 1 ≤ l := hl
          have hset1 :
              {x : V | (l < l ∧ x = p.getVert (l + 1)) ∨ (1 ≤ l ∧ x = p.getVert (l - 1))} =
                {p.getVert (l - 1)} := by
            ext x; simp [h1l]
          rw [hset1, Set.ncard_singleton]
        rw [h1] at hkw
        rw [sumLe_of_lt (f v_j) hkw, mul_zero, zero_mul, zero_mul]
      · have hr_ico : r ∈ Finset.Ico 1 l := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
        have h2 : subgraphDegree P (p.getVert r) = 2 := by
          rw [subgraphDegree_def, neighborSet_pathSubgraph_getVert hT v_i v_j hrl']
          have hset2 :
              {x : V | (r < l ∧ x = p.getVert (r + 1)) ∨ (1 ≤ r ∧ x = p.getVert (r - 1))} =
                {p.getVert (r + 1), p.getVert (r - 1)} := by
            ext x; simp [Finset.mem_Ico.mp hr_ico]
          have hne : p.getVert (r + 1) ≠ p.getVert (r - 1) := by
            intro heq
            have hidx := hp.getVert_injOn (Finset.mem_Ico.mp hr_ico).2 (by omega : r - 1 ≤ l) heq
            omega
          rw [hset2, Set.ncard_pair hne]
        rw [h2] at hkw
        have hprod0 : (∏ s ∈ Finset.Ico 1 l, sumLe (f (p.getVert s)) 2) = 0 :=
          Finset.prod_eq_zero hr_ico (sumLe_of_lt (f (p.getVert r)) hkw)
        rw [hprod0, mul_zero, zero_mul]

end BaseCases

/-! ### 3. Recursive Algorithms 1, 2, and 3 -/

section Algorithms

variable {R : Type*} [CommSemiring R]

private lemma natCard_compl_singleton_lt {V : Type*} [Finite V] (u : V) :
    Nat.card ({u}ᶜ : Set V) < Nat.card V := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  have hcard := Fintype.card_congr (Equiv.Set.sumCompl ({u} : Set V))
  rw [Fintype.card_sum, Fintype.card_unique] at hcard
  omega

/-- Algorithm 1 (`\label{Algorithm:subtreenumaxfixedk}`, L427–459): recursive leaf-contraction
algorithm computing `F_{≤ k}(T; f, g)`. -/
noncomputable def algSubtreeGenFun {V : Type*} (T : SimpleGraph V) [Finite V]
    (hT : T.IsTree) (k : ℕ) (f : V → Fin (k + 1) → R) (g : Sym2 V → R) : R :=
  let _ := Classical.propDecidable (Subsingleton V)
  let _ := Classical.decEq V
  if hsub : Subsingleton V then
    ∑ j : Fin (k + 1), f hT.nonempty.some j
  else
    have hnt : Nontrivial V := not_subsingleton_iff_nontrivial.mp hsub
    have hex : ∃ u : V, T.IsLeaf u :=
      Exists.elim (exists_isLeaf_ne hT hT.nonempty.some) fun u hu ↦ ⟨u, hu.1⟩
    let u := Classical.choose hex
    have hu : T.IsLeaf u := Classical.choose_spec hex
    let v := Classical.choose hu.nonempty_neighborSet
    algSubtreeGenFun (T.induce ({u}ᶜ : Set V)) (isTree_induce_compl_singleton hT hu) k
      (subtreeContractWeight f g u v) (fun e ↦ g (e.map Subtype.val)) +
      ∑ j : Fin (k + 1), f u j
termination_by Nat.card V
decreasing_by exact natCard_compl_singleton_lt _

/-- Algorithm 2 (`\label{Algorithm:subtreenumaxfixedkcontavertex}`, L462–492): recursive
leaf-contraction algorithm computing `F_{≤ k}(T; f, g; v_i)`. -/
noncomputable def algSubtreeGenFunVert {V : Type*} (T : SimpleGraph V) [Finite V]
    (hT : T.IsTree) (k : ℕ) (f : V → Fin (k + 1) → R) (g : Sym2 V → R) (v_i : V) : R :=
  let _ := Classical.propDecidable (Subsingleton V)
  let _ := Classical.decEq V
  if hsub : Subsingleton V then
    ∑ j : Fin (k + 1), f v_i j
  else
    have hnt : Nontrivial V := not_subsingleton_iff_nontrivial.mp hsub
    have hex : ∃ u : V, T.IsLeaf u ∧ u ≠ v_i := exists_isLeaf_ne hT v_i
    let u := Classical.choose hex
    have hu : T.IsLeaf u := (Classical.choose_spec hex).1
    have hui : u ≠ v_i := (Classical.choose_spec hex).2
    let v := Classical.choose hu.nonempty_neighborSet
    algSubtreeGenFunVert (T.induce ({u}ᶜ : Set V)) (isTree_induce_compl_singleton hT hu) k
      (subtreeContractWeight f g u v) (fun e ↦ g (e.map Subtype.val)) ⟨v_i, hui.symm⟩
termination_by Nat.card V
decreasing_by exact natCard_compl_singleton_lt _

/-- Algorithm 3 (`\label{Algorithm:subtreenumaxfixedkconttwovertex}`, L495–536, repaired per
Erratum 3): recursive leaf-contraction algorithm computing `F_{≤ k}(T; f, g; v_i, v_j)`. -/
noncomputable def algSubtreeGenFunTwoVerts {V : Type*} (T : SimpleGraph V) [Finite V]
    (hT : T.IsTree) (k : ℕ) (f : V → Fin (k + 1) → R) (g : Sym2 V → R)
    (v_i v_j : V) (hvij : v_i ≠ v_j) : R :=
  let _ := Classical.propDecidable (∃ u : V, T.IsLeaf u ∧ u ≠ v_i ∧ u ≠ v_j)
  let _ := Classical.decEq V
  if hex : ∃ u : V, T.IsLeaf u ∧ u ≠ v_i ∧ u ≠ v_j then
    let u := Classical.choose hex
    have hu : T.IsLeaf u := (Classical.choose_spec hex).1
    have hui : u ≠ v_i := (Classical.choose_spec hex).2.1
    have huj : u ≠ v_j := (Classical.choose_spec hex).2.2
    let v := Classical.choose hu.nonempty_neighborSet
    algSubtreeGenFunTwoVerts (T.induce ({u}ᶜ : Set V)) (isTree_induce_compl_singleton hT hu) k
      (subtreeContractWeight f g u v) (fun e ↦ g (e.map Subtype.val))
      ⟨v_i, hui.symm⟩ ⟨v_j, huj.symm⟩ (fun h ↦ hvij (congrArg Subtype.val h))
  else
    let p := hT.uniquePath v_i v_j
    let l := p.length
    sumLe (f v_i) 1 * sumLe (f v_j) 1 *
      (∏ r ∈ Finset.Ico 1 l, sumLe (f (p.getVert r)) 2) *
      (∏ r ∈ Finset.range l, g s(p.getVert r, p.getVert (r + 1)))
termination_by Nat.card V
decreasing_by exact natCard_compl_singleton_lt _

/-- Base-case unfolding of `algSubtreeGenFun` on a single-vertex tree. -/
theorem algSubtreeGenFun_of_subsingleton {V : Type*} (T : SimpleGraph V) [Finite V]
    [Subsingleton V] (hT : T.IsTree) (k : ℕ) (f : V → Fin (k + 1) → R) (g : Sym2 V → R)
    (p : V) :
    algSubtreeGenFun T hT k f g = ∑ j : Fin (k + 1), f p j := by
  rw [algSubtreeGenFun]
  split_ifs
  congr 1
  ext j
  rw [Subsingleton.elim hT.nonempty.some p]

/-- Correctness of Algorithm 1: `algSubtreeGenFun T hT k f g = subtreeGenFun T k f g`. -/
theorem algSubtreeGenFun_eq {V : Type*} (T : SimpleGraph V) [Finite V]
    (hT : T.IsTree) (k : ℕ) (f : V → Fin (k + 1) → R) (g : Sym2 V → R) :
    algSubtreeGenFun T hT k f g = subtreeGenFun T k f g := by
  let _ := Classical.propDecidable (Subsingleton V)
  let _ := Classical.decEq V
  rw [algSubtreeGenFun]
  split_ifs with hsub
  · exact (subtreeGenFun_of_subsingleton T k f g hT.nonempty.some).symm
  · dsimp only
    have hnt : Nontrivial V := not_subsingleton_iff_nontrivial.mp hsub
    have hex : ∃ u : V, T.IsLeaf u :=
      Exists.elim (exists_isLeaf_ne hT hT.nonempty.some) fun u hu ↦ ⟨u, hu.1⟩
    let u := Classical.choose hex
    have hu : T.IsLeaf u := Classical.choose_spec hex
    let v := Classical.choose hu.nonempty_neighborSet
    have huv : T.Adj u v := Classical.choose_spec hu.nonempty_neighborSet
    rw [algSubtreeGenFun_eq (T.induce ({u}ᶜ : Set V)) (isTree_induce_compl_singleton hT hu) k
      (subtreeContractWeight f g u v) (fun e ↦ g (e.map Subtype.val)),
      ← subtreeGenFun_leaf_contraction hT hu huv k f g]
termination_by Nat.card V
decreasing_by exact natCard_compl_singleton_lt _

/-- Leaf-contraction unfolding of `algSubtreeGenFun` along any leaf `u` and neighbor `v`. -/
theorem algSubtreeGenFun_leaf_contraction {V : Type*} {T : SimpleGraph V} [Finite V]
    (hT : T.IsTree) {u v : V} (hu : T.IsLeaf u) (huv : T.Adj u v) (k : ℕ)
    (f : V → Fin (k + 1) → R) (g : Sym2 V → R) [DecidableEq V] :
    algSubtreeGenFun T hT k f g =
      algSubtreeGenFun (T.induce ({u}ᶜ : Set V)) (isTree_induce_compl_singleton hT hu) k
        (subtreeContractWeight f g u v) (fun e ↦ g (e.map Subtype.val)) +
        ∑ j : Fin (k + 1), f u j := by
  rw [algSubtreeGenFun_eq, algSubtreeGenFun_eq, subtreeGenFun_leaf_contraction hT hu huv k f g]

/-- Base-case unfolding of `algSubtreeGenFunVert` on a single-vertex tree. -/
theorem algSubtreeGenFunVert_of_subsingleton {V : Type*} (T : SimpleGraph V) [Finite V]
    [Subsingleton V] (hT : T.IsTree) (k : ℕ) (f : V → Fin (k + 1) → R) (g : Sym2 V → R)
    (v_i : V) :
    algSubtreeGenFunVert T hT k f g v_i = ∑ j : Fin (k + 1), f v_i j := by
  rw [algSubtreeGenFunVert]
  split_ifs
  rfl

/-- Correctness of Algorithm 2:
`algSubtreeGenFunVert T hT k f g v_i = subtreeGenFunVert T k f g v_i`. -/
theorem algSubtreeGenFunVert_eq {V : Type*} (T : SimpleGraph V) [Finite V]
    (hT : T.IsTree) (k : ℕ) (f : V → Fin (k + 1) → R) (g : Sym2 V → R) (v_i : V) :
    algSubtreeGenFunVert T hT k f g v_i = subtreeGenFunVert T k f g v_i := by
  let _ := Classical.propDecidable (Subsingleton V)
  let _ := Classical.decEq V
  rw [algSubtreeGenFunVert]
  split_ifs with hsub
  · exact (subtreeGenFunVert_of_subsingleton T k f g v_i).symm
  · dsimp only
    have hnt : Nontrivial V := not_subsingleton_iff_nontrivial.mp hsub
    have hex : ∃ u : V, T.IsLeaf u ∧ u ≠ v_i := exists_isLeaf_ne hT v_i
    let u := Classical.choose hex
    have hu : T.IsLeaf u := (Classical.choose_spec hex).1
    have hui : u ≠ v_i := (Classical.choose_spec hex).2
    let v := Classical.choose hu.nonempty_neighborSet
    have huv : T.Adj u v := Classical.choose_spec hu.nonempty_neighborSet
    rw [algSubtreeGenFunVert_eq (T.induce ({u}ᶜ : Set V)) (isTree_induce_compl_singleton hT hu) k
      (subtreeContractWeight f g u v) (fun e ↦ g (e.map Subtype.val)) ⟨v_i, hui.symm⟩,
      ← subtreeGenFunVert_leaf_contraction hT hu huv k f g hui.symm]
termination_by Nat.card V
decreasing_by exact natCard_compl_singleton_lt _

/-- Leaf-contraction unfolding of `algSubtreeGenFunVert` along any leaf `u ≠ v_i`. -/
theorem algSubtreeGenFunVert_leaf_contraction {V : Type*} {T : SimpleGraph V} [Finite V]
    (hT : T.IsTree) {u v : V} (hu : T.IsLeaf u) (huv : T.Adj u v) (k : ℕ)
    (f : V → Fin (k + 1) → R) (g : Sym2 V → R) {v_i : V} (hvi : v_i ≠ u) [DecidableEq V] :
    algSubtreeGenFunVert T hT k f g v_i =
      algSubtreeGenFunVert (T.induce ({u}ᶜ : Set V)) (isTree_induce_compl_singleton hT hu) k
        (subtreeContractWeight f g u v) (fun e ↦ g (e.map Subtype.val)) ⟨v_i, hvi⟩ := by
  rw [algSubtreeGenFunVert_eq, algSubtreeGenFunVert_eq,
    subtreeGenFunVert_leaf_contraction hT hu huv k f g hvi]

/-- Base-case unfolding of `algSubtreeGenFunTwoVerts` when `T` reduces to the `v_i`–`v_j` path. -/
theorem algSubtreeGenFunTwoVerts_of_eq_path {V : Type*} (T : SimpleGraph V) [Finite V]
    (hT : T.IsTree) (k : ℕ) (f : V → Fin (k + 1) → R) (g : Sym2 V → R)
    {v_i v_j : V} (hvij : v_i ≠ v_j)
    (hpath : ∀ w : V, w ∈ (hT.uniquePath v_i v_j).support) :
    algSubtreeGenFunTwoVerts T hT k f g v_i v_j hvij =
      sumLe (f v_i) 1 * sumLe (f v_j) 1 *
        (∏ r ∈ Finset.Ico 1 (hT.uniquePath v_i v_j).length,
          sumLe (f ((hT.uniquePath v_i v_j).getVert r)) 2) *
        (∏ r ∈ Finset.range (hT.uniquePath v_i v_j).length,
          g s((hT.uniquePath v_i v_j).getVert r, (hT.uniquePath v_i v_j).getVert (r + 1))) := by
  let _ := Classical.propDecidable (∃ u : V, T.IsLeaf u ∧ u ≠ v_i ∧ u ≠ v_j)
  rw [algSubtreeGenFunTwoVerts]
  split_ifs with hex
  · obtain ⟨u, hu, hui, huj⟩ := hex
    obtain ⟨v, huv⟩ := hu.nonempty_neighborSet
    have hu_supp : u ∈ (hT.uniquePath v_i v_j).support := hpath u
    have hu_path : u ∈ (hT.pathSubgraph v_i v_j).verts :=
      hT.mem_verts_pathSubgraph_iff.mpr hu_supp
    have hp_tree := hT.isSubtree_pathSubgraph v_i v_j
    have hvi_path : v_i ∈ (hT.pathSubgraph v_i v_j).verts :=
      hT.left_mem_verts_pathSubgraph v_i v_j
    have hvj_path : v_j ∈ (hT.pathSubgraph v_i v_j).verts :=
      hT.right_mem_verts_pathSubgraph v_i v_j
    obtain ⟨q₁, _⟩ := hp_tree.isTree.connected.exists_isPath ⟨u, hu_path⟩ ⟨v_i, hvi_path⟩
    obtain ⟨q₂, _⟩ := hp_tree.isTree.connected.exists_isPath ⟨u, hu_path⟩ ⟨v_j, hvj_path⟩
    cases q₁ with
    | nil => exact absurd rfl hui
    | @cons _ x₁ _ hux₁ _ =>
      cases q₂ with
      | nil => exact absurd rfl huj
      | @cons _ x₂ _ hux₂ _ =>
        have hx₁_eq : x₁.1 = v := hu.eq_of_adj ((hT.pathSubgraph v_i v_j).adj_sub hux₁) huv
        have hx₂_eq : x₂.1 = v := hu.eq_of_adj ((hT.pathSubgraph v_i v_j).adj_sub hux₂) huv
        have hv_path : v ∈ (hT.pathSubgraph v_i v_j).verts := hx₁_eq ▸ x₁.2
        have hdel : ((hT.pathSubgraph v_i v_j).deleteVerts {u}).IsSubtree :=
          (attachLeaf_deleteVerts_eq hT hu huv hp_tree hu_path hv_path).1
        have hle := hT.pathSubgraph_le_of_isSubtree hdel ⟨hvi_path, hui.symm⟩ ⟨hvj_path, huj.symm⟩
        exact absurd (hle.1 hu_path).2 (not_not.mpr rfl)
  · rfl

/-- Correctness of Algorithm 3:
`algSubtreeGenFunTwoVerts T hT k f g v_i v_j hvij = subtreeGenFunTwoVerts T k f g v_i v_j`. -/
theorem algSubtreeGenFunTwoVerts_eq {V : Type*} (T : SimpleGraph V) [Finite V]
    (hT : T.IsTree) (k : ℕ) (f : V → Fin (k + 1) → R) (g : Sym2 V → R)
    (v_i v_j : V) (hvij : v_i ≠ v_j) :
    algSubtreeGenFunTwoVerts T hT k f g v_i v_j hvij = subtreeGenFunTwoVerts T k f g v_i v_j := by
  let _ := Classical.propDecidable (∃ u : V, T.IsLeaf u ∧ u ≠ v_i ∧ u ≠ v_j)
  let _ := Classical.decEq V
  rw [algSubtreeGenFunTwoVerts]
  split_ifs with hex
  · dsimp only
    let u := Classical.choose hex
    have hu : T.IsLeaf u := (Classical.choose_spec hex).1
    have hui : u ≠ v_i := (Classical.choose_spec hex).2.1
    have huj : u ≠ v_j := (Classical.choose_spec hex).2.2
    let v := Classical.choose hu.nonempty_neighborSet
    have huv : T.Adj u v := Classical.choose_spec hu.nonempty_neighborSet
    rw [algSubtreeGenFunTwoVerts_eq (T.induce ({u}ᶜ : Set V))
      (isTree_induce_compl_singleton hT hu) k (subtreeContractWeight f g u v)
      (fun e ↦ g (e.map Subtype.val)) ⟨v_i, hui.symm⟩ ⟨v_j, huj.symm⟩
      (fun h ↦ hvij (congrArg Subtype.val h)),
      ← subtreeGenFunTwoVerts_leaf_contraction hT hu huv k f g hui.symm huj.symm hvij]
  · have hpath : ∀ w : V, w ∈ (hT.uniquePath v_i v_j).support := by
      rcases exists_isLeaf_not_mem_pair_or_eq_path hT v_i v_j with h | h
      · exact absurd h hex
      · exact h
    exact (subtreeGenFunTwoVerts_of_eq_path hT hvij hpath k f g).symm
termination_by Nat.card V
decreasing_by exact natCard_compl_singleton_lt _

/-- Leaf-contraction unfolding of `algSubtreeGenFunTwoVerts` along any leaf `u ∉ {v_i, v_j}`. -/
theorem algSubtreeGenFunTwoVerts_leaf_contraction {V : Type*} {T : SimpleGraph V} [Finite V]
    (hT : T.IsTree) {u v : V} (hu : T.IsLeaf u) (huv : T.Adj u v) (k : ℕ)
    (f : V → Fin (k + 1) → R) (g : Sym2 V → R) {v_i v_j : V}
    (hvi : v_i ≠ u) (hvj : v_j ≠ u) (hvij : v_i ≠ v_j) [DecidableEq V] :
    algSubtreeGenFunTwoVerts T hT k f g v_i v_j hvij =
      algSubtreeGenFunTwoVerts (T.induce ({u}ᶜ : Set V)) (isTree_induce_compl_singleton hT hu) k
        (subtreeContractWeight f g u v) (fun e ↦ g (e.map Subtype.val))
        ⟨v_i, hvi⟩ ⟨v_j, hvj⟩ (fun h ↦ hvij (congrArg Subtype.val h)) := by
  rw [algSubtreeGenFunTwoVerts_eq, algSubtreeGenFunTwoVerts_eq,
    subtreeGenFunTwoVerts_leaf_contraction hT hu huv k f g hvi hvj hvij]

/-- Initial-weight specialization of Algorithm 1: setting `f(v) = (1, 0, ..., 0)` and `g = 1`
returns the count `η_{≤ k}(T)` of subtrees of maximum degree at most `k`. -/
theorem algSubtreeGenFun_init {V : Type*} (T : SimpleGraph V) [Finite V] (hT : T.IsTree)
    (k : ℕ) :
    algSubtreeGenFun (R := R) T hT k (fun _ ↦ initVec k 1) (fun _ ↦ 1) =
      (subtreeCount T k : R) := by
  rw [algSubtreeGenFun_eq, subtreeGenFun_init_eq_count]

/-- Initial-weight specialization of Algorithm 2: setting `f(v) = (1, 0, ..., 0)` and `g = 1`
returns the count `η_{≤ k}(T; v_i)` of subtrees containing `v_i` with maximum degree `≤ k`. -/
theorem algSubtreeGenFunVert_init {V : Type*} (T : SimpleGraph V) [Finite V]
    (hT : T.IsTree) (k : ℕ) (v_i : V) :
    algSubtreeGenFunVert (R := R) T hT k (fun _ ↦ initVec k 1) (fun _ ↦ 1) v_i =
      (subtreeCountContaining T k {v_i} : R) := by
  rw [algSubtreeGenFunVert_eq, subtreeGenFunVert_def, subtreeGenFunContaining_init_eq_count]

/-- Initial-weight specialization of Algorithm 3: setting `f(v) = (1, 0, ..., 0)` and `g = 1`
returns `η_{≤ k}(T; v_i, v_j)`. -/
theorem algSubtreeGenFunTwoVerts_init {V : Type*} (T : SimpleGraph V) [Finite V]
    (hT : T.IsTree) (k : ℕ) (v_i v_j : V) (hvij : v_i ≠ v_j) :
    algSubtreeGenFunTwoVerts (R := R) T hT k (fun _ ↦ initVec k 1) (fun _ ↦ 1) v_i v_j hvij =
      (subtreeCountContaining T k {v_i, v_j} : R) := by
  rw [algSubtreeGenFunTwoVerts_eq, subtreeGenFunTwoVerts_def,
    subtreeGenFunContaining_init_eq_count]

end Algorithms

/-! ### 4. Isomorphism Invariance and Exact-Degree Count Differences -/

section IsoAndExactDegree

variable {R : Type*} [CommSemiring R]

/-- Isomorphism invariance of `F_{≤ k}(T; f, g; V_S)` along a graph isomorphism `e : T ≃g T'`. -/
theorem subtreeGenFunContaining_congr_iso {V V' : Type*} {T : SimpleGraph V} {T' : SimpleGraph V'}
    [Finite V] [Finite V'] (e : T ≃g T') (k : ℕ)
    (f : V' → Fin (k + 1) → R) (g : Sym2 V' → R) (V_S : Set V) :
    subtreeGenFunContaining T k (fun v ↦ f (e v)) (fun s ↦ g (s.map e)) V_S =
      subtreeGenFunContaining T' k f g (e '' V_S) := by
  rw [subtreeGenFunContaining_def, subtreeGenFunContaining_def]
  refine Finset.sum_bij (fun H _ ↦ H.map e.toHom) ?_ ?_ ?_ ?_
  · intro H hH
    have hH_ok := isSubtreeMaxDegContaining_def T k V_S H |>.mp (mem_subgraphFinset.mp hH)
    have hH_sub := isSubtreeMaxDeg_def T k H |>.mp hH_ok.1
    refine mem_subgraphFinset.mpr (isSubtreeMaxDegContaining_def T' k (e '' V_S) _ |>.mpr
      ⟨isSubtreeMaxDeg_def T' k _ |>.mpr ⟨?_, ?_⟩, ?_⟩)
    · exact isSubtree_map_embedding e.toEmbedding |>.mpr hH_sub.1
    · rw [maxDegLe_def]
      intro w hw
      obtain ⟨v, hv, rfl⟩ := hw
      have hdeg_eq : subgraphDegree (H.map e.toHom) (e.toHom v) = subgraphDegree H v := by
        simpa using subgraphDegree_map_embedding e.toEmbedding H v
      rw [hdeg_eq]
      exact (maxDegLe_def k H |>.mp hH_sub.2) v hv
    · rintro _ ⟨v, hv, rfl⟩
      exact ⟨v, hH_ok.2 hv, rfl⟩
  · intro H₁ _ H₂ _ heq
    ext x y
    · have h1 := Set.ext_iff.mp (congrArg Subgraph.verts heq) (e x)
      simp only [Subgraph.map_verts, Set.mem_image] at h1
      constructor
      · intro hx
        obtain ⟨x', hx', hxx'⟩ := h1.mp ⟨x, hx, rfl⟩
        exact e.injective hxx' ▸ hx'
      · intro hx
        obtain ⟨x', hx', hxx'⟩ := h1.mpr ⟨x, hx, rfl⟩
        exact e.injective hxx' ▸ hx'
    · have h2 := congrFun (congrFun (congrArg Subgraph.Adj heq) (e x)) (e y)
      simp only [Subgraph.map_adj] at h2
      constructor
      · intro hadj
        obtain ⟨a, b, hab, ha, hb⟩ := h2.mp ⟨x, y, hadj, rfl, rfl⟩
        exact e.injective ha ▸ e.injective hb ▸ hab
      · intro hadj
        obtain ⟨a, b, hab, ha, hb⟩ := h2.mpr ⟨x, y, hadj, rfl, rfl⟩
        exact e.injective ha ▸ e.injective hb ▸ hab
  · intro H' hH'
    have hH'_ok := isSubtreeMaxDegContaining_def T' k (e '' V_S) H' |>.mp
      (mem_subgraphFinset.mp hH')
    have hH'_sub := isSubtreeMaxDeg_def T' k H' |>.mp hH'_ok.1
    let H := H'.map e.symm.toHom
    have hmap : H.map e.toHom = H' := by
      ext x' y'
      · simp only [H, Subgraph.map_verts, Set.mem_image]
        exact ⟨by rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩; simpa using ha,
          fun hx' ↦ ⟨e.symm x', ⟨x', hx', rfl⟩, by simp⟩⟩
      · simp only [H, Subgraph.map_adj]
        constructor
        · rintro ⟨_, _, ⟨a, b, hab, rfl, rfl⟩, rfl, rfl⟩
          simpa using hab
        · intro hab
          exact ⟨e.symm x', e.symm y', ⟨x', y', hab, rfl, rfl⟩, by simp, by simp⟩
    refine ⟨H, mem_subgraphFinset.mpr (isSubtreeMaxDegContaining_def T k V_S H |>.mpr
      ⟨isSubtreeMaxDeg_def T k H |>.mpr ⟨?_, ?_⟩, ?_⟩), hmap⟩
    · exact isSubtree_map_embedding e.symm.toEmbedding |>.mpr hH'_sub.1
    · rw [maxDegLe_def]
      intro v hv
      obtain ⟨x', hx', rfl⟩ := hv
      have hdeg_eq : subgraphDegree H (e.symm.toHom x') = subgraphDegree H' x' := by
        simpa using subgraphDegree_map_embedding e.symm.toEmbedding H' x'
      rw [hdeg_eq]
      exact (maxDegLe_def k H' |>.mp hH'_sub.2) x' hx'
    · intro v hv
      exact ⟨e v, hH'_ok.2 ⟨v, hv, rfl⟩, by simp⟩
  · intro H _
    rw [subtreeWeight_def, subtreeWeight_def]
    congr 1
    · refine Finset.prod_bij (fun v _ ↦ e v) ?_ ?_ ?_ ?_
      · intro v hv
        exact mem_vertFinset.mpr ⟨v, mem_vertFinset.mp hv, rfl⟩
      · intro _ _ _ _ h
        exact e.injective h
      · intro w hw
        obtain ⟨v, hv, rfl⟩ := mem_vertFinset.mp hw
        exact ⟨v, mem_vertFinset.mpr hv, rfl⟩
      · intro v _
        have hdeg_eq : subgraphDegree (H.map e.toHom) (e v) = subgraphDegree H v := by
          simpa using subgraphDegree_map_embedding e.toEmbedding H v
        rw [hdeg_eq]
    · refine Finset.prod_bij (fun s _ ↦ s.map e) ?_ ?_ ?_ (fun _ _ ↦ rfl)
      · intro s hs
        induction s using Sym2.ind with | _ a b =>
          exact mem_edgeFinset.mpr ⟨a, b, mem_edgeFinset.mp hs, rfl, rfl⟩
      · intro _ _ _ _ h
        exact Sym2.map.injective e.injective h
      · intro s' hs'
        induction s' using Sym2.ind with | _ a' b' =>
          obtain ⟨a, b, hab, rfl, rfl⟩ := mem_edgeFinset.mp hs'
          exact ⟨s(a, b), mem_edgeFinset.mpr hab, rfl⟩

/-- Isomorphism invariance of `F_{≤ k}(T; f, g)` along `e : T ≃g T'`. -/
theorem subtreeGenFun_congr_iso {V V' : Type*} {T : SimpleGraph V} {T' : SimpleGraph V'}
    [Finite V] [Finite V'] (e : T ≃g T') (k : ℕ)
    (f : V' → Fin (k + 1) → R) (g : Sym2 V' → R) :
    subtreeGenFun T k (fun v ↦ f (e v)) (fun s ↦ g (s.map e)) = subtreeGenFun T' k f g := by
  have h1 : subtreeGenFun T k (fun v ↦ f (e v)) (fun s ↦ g (s.map e)) =
      subtreeGenFunContaining T k (fun v ↦ f (e v)) (fun s ↦ g (s.map e)) ∅ := by
    rw [subtreeGenFun_def, subtreeGenFunContaining_def]
    congr 1; ext H; simp [isSubtreeMaxDegContaining_def]
  have h2 : subtreeGenFun T' k f g = subtreeGenFunContaining T' k f g ∅ := by
    rw [subtreeGenFun_def, subtreeGenFunContaining_def]
    congr 1; ext H; simp [isSubtreeMaxDegContaining_def]
  rw [h1, h2, ← Set.image_empty e]
  exact subtreeGenFunContaining_congr_iso e k f g ∅

/-- Isomorphism invariance of `F_{≤ k}(T; f, g; v_i)` along `e : T ≃g T'`. -/
theorem subtreeGenFunVert_congr_iso {V V' : Type*} {T : SimpleGraph V} {T' : SimpleGraph V'}
    [Finite V] [Finite V'] (e : T ≃g T') (k : ℕ)
    (f : V' → Fin (k + 1) → R) (g : Sym2 V' → R) (v_i : V) :
    subtreeGenFunVert T k (fun v ↦ f (e v)) (fun s ↦ g (s.map e)) v_i =
      subtreeGenFunVert T' k f g (e v_i) := by
  rw [subtreeGenFunVert_def, subtreeGenFunVert_def, ← Set.image_singleton]
  exact subtreeGenFunContaining_congr_iso e k f g {v_i}

/-- Isomorphism invariance of `F_{≤ k}(T; f, g; v_i, v_j)` along `e : T ≃g T'`. -/
theorem subtreeGenFunTwoVerts_congr_iso {V V' : Type*} {T : SimpleGraph V} {T' : SimpleGraph V'}
    [Finite V] [Finite V'] (e : T ≃g T') (k : ℕ)
    (f : V' → Fin (k + 1) → R) (g : Sym2 V' → R) (v_i v_j : V) :
    subtreeGenFunTwoVerts T k (fun v ↦ f (e v)) (fun s ↦ g (s.map e)) v_i v_j =
      subtreeGenFunTwoVerts T' k f g (e v_i) (e v_j) := by
  have himg : (e '' ({v_i, v_j} : Set V) : Set V') = {e v_i, e v_j} := by
    ext x; simp
  rw [subtreeGenFunTwoVerts_def, subtreeGenFunTwoVerts_def, ← himg]
  exact subtreeGenFunContaining_congr_iso e k f g {v_i, v_j}

private lemma subtreeCount_eq_card {V : Type*} [Finite V] (T : SimpleGraph V) (k : ℕ) :
    subtreeCount T k = (subgraphFinset {H : T.Subgraph | IsSubtreeMaxDeg T k H}).card := by
  have h1 := subtreeGenFun_init_eq_count (R := ℕ) T k
  rw [subtreeGenFun_def] at h1
  have h2 :
      (∑ H ∈ subgraphFinset {H : T.Subgraph | IsSubtreeMaxDeg T k H},
        subtreeWeight k (fun _ ↦ initVec k (1 : ℕ)) (fun _ ↦ (1 : ℕ)) H) =
      (subgraphFinset {H : T.Subgraph | IsSubtreeMaxDeg T k H}).card := by
    calc
      (∑ H ∈ subgraphFinset {H : T.Subgraph | IsSubtreeMaxDeg T k H},
          subtreeWeight k (fun _ ↦ initVec k (1 : ℕ)) (fun _ ↦ (1 : ℕ)) H)
          = ∑ _H ∈ subgraphFinset {H : T.Subgraph | IsSubtreeMaxDeg T k H}, (1 : ℕ) := by
            refine Finset.sum_congr rfl fun H hH ↦ ?_
            have hdeg := (isSubtreeMaxDeg_def T k H |>.mp (mem_subgraphFinset.mp hH)).2
            rw [subtreeWeight_init hdeg 1 1]
            simp
      _ = (subgraphFinset {H : T.Subgraph | IsSubtreeMaxDeg T k H}).card := by simp
  rw [Nat.cast_id] at h1
  exact h1.symm.trans h2

private lemma subtreeCountContaining_eq_card {V : Type*} [Finite V] (T : SimpleGraph V) (k : ℕ)
    (V_S : Set V) :
    subtreeCountContaining T k V_S =
      (subgraphFinset {H : T.Subgraph | IsSubtreeMaxDegContaining T k V_S H}).card := by
  have h1 := subtreeGenFunContaining_init_eq_count (R := ℕ) T k V_S
  rw [subtreeGenFunContaining_def] at h1
  have h2 :
      (∑ H ∈ subgraphFinset {H : T.Subgraph | IsSubtreeMaxDegContaining T k V_S H},
        subtreeWeight k (fun _ ↦ initVec k (1 : ℕ)) (fun _ ↦ (1 : ℕ)) H) =
      (subgraphFinset {H : T.Subgraph | IsSubtreeMaxDegContaining T k V_S H}).card := by
    calc
      (∑ H ∈ subgraphFinset {H : T.Subgraph | IsSubtreeMaxDegContaining T k V_S H},
          subtreeWeight k (fun _ ↦ initVec k (1 : ℕ)) (fun _ ↦ (1 : ℕ)) H)
          = ∑ _H ∈ subgraphFinset {H : T.Subgraph | IsSubtreeMaxDegContaining T k V_S H},
              (1 : ℕ) := by
            refine Finset.sum_congr rfl fun H hH ↦ ?_
            have hdeg := (isSubtreeMaxDeg_def T k H |>.mp
              (isSubtreeMaxDegContaining_def T k V_S H |>.mp (mem_subgraphFinset.mp hH)).1).2
            rw [subtreeWeight_init hdeg 1 1]
            simp
      _ = (subgraphFinset {H : T.Subgraph | IsSubtreeMaxDegContaining T k V_S H}).card := by simp
  rw [Nat.cast_id] at h1
  exact h1.symm.trans h2

/-- Isomorphism invariance of `η_{≤ k}(T)` along `e : T ≃g T'`. -/
theorem subtreeCount_congr_iso {V V' : Type*} {T : SimpleGraph V} {T' : SimpleGraph V'}
    [Finite V] [Finite V'] (e : T ≃g T') (k : ℕ) :
    subtreeCount T k = subtreeCount T' k := by
  have h := subtreeGenFun_congr_iso (R := ℕ) e k (fun _ ↦ initVec k 1) (fun _ ↦ 1)
  simpa [subtreeGenFun_init_eq_count] using h

/-- Isomorphism invariance of `η_{≤ k}(T; V_S)` along `e : T ≃g T'`. -/
theorem subtreeCountContaining_congr_iso {V V' : Type*} {T : SimpleGraph V} {T' : SimpleGraph V'}
    [Finite V] [Finite V'] (e : T ≃g T') (k : ℕ) (V_S : Set V) :
    subtreeCountContaining T k V_S = subtreeCountContaining T' k (e '' V_S) := by
  have h := subtreeGenFunContaining_congr_iso (R := ℕ) e k (fun _ ↦ initVec k 1) (fun _ ↦ 1) V_S
  simpa [subtreeGenFunContaining_init_eq_count] using h

/-- A subtree has maximum degree `≤ k + 1` and not `≤ k` iff its maximum degree equals `k + 1`. -/
theorem isSubtreeMaxDeg_succ_and_not_iff {V : Type*} {T : SimpleGraph V} {k : ℕ}
    {H : T.Subgraph} :
    (IsSubtreeMaxDeg T (k + 1) H ∧ ¬ maxDegLe k H) ↔
      H.IsSubtree ∧ maxDegLe (k + 1) H ∧ ∃ v ∈ H.verts, subgraphDegree H v = k + 1 := by
  rw [isSubtreeMaxDeg_def, maxDegLe_def, maxDegLe_def]
  constructor
  · rintro ⟨⟨hH, hle⟩, hnot⟩
    have hex : ∃ v ∈ H.verts, k < subgraphDegree H v := by
      by_contra hall
      push Not at hall
      exact hnot hall
    obtain ⟨v, hv, hlt⟩ := hex
    have hvk := hle v hv
    exact ⟨hH, hle, v, hv, by omega⟩
  · rintro ⟨hH, hle, v, hv, hdeg⟩
    exact ⟨⟨hH, hle⟩, fun hle' ↦ by have := hle' v hv; omega⟩

/-- Exact-degree count difference (L1017): `η_{≤ k + 1}(T) - η_{≤ k}(T)` equals the number of
subtrees of `T` with maximum degree equal to `k + 1`. -/
theorem subtreeCount_succ_sub {V : Type*} [Finite V] (T : SimpleGraph V) (k : ℕ) :
    subtreeCount T (k + 1) - subtreeCount T k =
      (subgraphFinset {H : T.Subgraph |
        IsSubtreeMaxDeg T (k + 1) H ∧ ¬ maxDegLe k H}).card := by
  classical
  rw [subtreeCount_eq_card, subtreeCount_eq_card]
  let A := subgraphFinset {H : T.Subgraph | IsSubtreeMaxDeg T (k + 1) H}
  let B := subgraphFinset {H : T.Subgraph | IsSubtreeMaxDeg T k H}
  have hBA : B ⊆ A := by
    intro H hH
    have h := isSubtreeMaxDeg_def T k H |>.mp (mem_subgraphFinset.mp hH)
    exact mem_subgraphFinset.mpr (isSubtreeMaxDeg_def T (k + 1) H |>.mpr
      ⟨h.1, (maxDegLe_def (k + 1) H).mpr fun v hv ↦
        Nat.le_succ_of_le ((maxDegLe_def k H).mp h.2 v hv)⟩)
  have hsdiff : A \ B = subgraphFinset {H : T.Subgraph |
      IsSubtreeMaxDeg T (k + 1) H ∧ ¬ maxDegLe k H} := by
    ext H
    simp only [A, B, Finset.mem_sdiff, mem_subgraphFinset, Set.mem_ofPred_eq,
      isSubtreeMaxDeg_def]
    tauto
  rw [← hsdiff, Finset.card_sdiff, Finset.inter_eq_left.mpr hBA]

/-- Exact-degree count difference containing `V_S` (L1017): `η_{≤ k + 1}(T; V_S) - η_{≤ k}(T; V_S)`
equals the number of subtrees containing `V_S` with maximum degree equal to `k + 1`. -/
theorem subtreeCountContaining_succ_sub {V : Type*} [Finite V] (T : SimpleGraph V) (k : ℕ)
    (V_S : Set V) :
    subtreeCountContaining T (k + 1) V_S - subtreeCountContaining T k V_S =
      (subgraphFinset {H : T.Subgraph |
        IsSubtreeMaxDegContaining T (k + 1) V_S H ∧ ¬ maxDegLe k H}).card := by
  classical
  rw [subtreeCountContaining_eq_card, subtreeCountContaining_eq_card]
  let A := subgraphFinset {H : T.Subgraph | IsSubtreeMaxDegContaining T (k + 1) V_S H}
  let B := subgraphFinset {H : T.Subgraph | IsSubtreeMaxDegContaining T k V_S H}
  have hBA : B ⊆ A := by
    intro H hH
    have h := isSubtreeMaxDegContaining_def T k V_S H |>.mp (mem_subgraphFinset.mp hH)
    have hsub := isSubtreeMaxDeg_def T k H |>.mp h.1
    exact mem_subgraphFinset.mpr (isSubtreeMaxDegContaining_def T (k + 1) V_S H |>.mpr
      ⟨isSubtreeMaxDeg_def T (k + 1) H |>.mpr
        ⟨hsub.1, (maxDegLe_def (k + 1) H).mpr fun v hv ↦
          Nat.le_succ_of_le ((maxDegLe_def k H).mp hsub.2 v hv)⟩, h.2⟩)
  have hsdiff : A \ B = subgraphFinset {H : T.Subgraph |
      IsSubtreeMaxDegContaining T (k + 1) V_S H ∧ ¬ maxDegLe k H} := by
    ext H
    simp only [A, B, Finset.mem_sdiff, mem_subgraphFinset, Set.mem_ofPred_eq,
      isSubtreeMaxDegContaining_def, isSubtreeMaxDeg_def]
    tauto
  rw [← hsdiff, Finset.card_sdiff, Finset.inter_eq_left.mpr hBA]

/-- Ring-valued exact-degree generating-function difference (L1017):
`F_{≤ k + 1}(T; 1) - F_{≤ k}(T; 1)` equals the count of subtrees of maximum degree `k + 1`. -/
theorem subtreeGenFun_init_succ_sub {V : Type*} [Finite V] {S : Type*} [CommRing S]
    (T : SimpleGraph V) (k : ℕ) :
    subtreeGenFun (R := S) T (k + 1) (fun _ ↦ initVec (k + 1) 1) (fun _ ↦ 1) -
      subtreeGenFun (R := S) T k (fun _ ↦ initVec k 1) (fun _ ↦ 1) =
      ((subgraphFinset {H : T.Subgraph |
        IsSubtreeMaxDeg T (k + 1) H ∧ ¬ maxDegLe k H}).card : S) := by
  rw [subtreeGenFun_init_eq_count, subtreeGenFun_init_eq_count]
  have hle : subtreeCount T k ≤ subtreeCount T (k + 1) := by
    rw [subtreeCount_eq_card, subtreeCount_eq_card]
    refine Finset.card_le_card fun H hH ↦ ?_
    have h := isSubtreeMaxDeg_def T k H |>.mp (mem_subgraphFinset.mp hH)
    exact mem_subgraphFinset.mpr (isSubtreeMaxDeg_def T (k + 1) H |>.mpr
      ⟨h.1, (maxDegLe_def (k + 1) H).mpr fun v hv ↦
        Nat.le_succ_of_le ((maxDegLe_def k H).mp h.2 v hv)⟩)
  rw [← Nat.cast_sub hle, subtreeCount_succ_sub]

/-- Ring-valued exact-degree generating-function difference containing `V_S` (L1017). -/
theorem subtreeGenFunContaining_init_succ_sub {V : Type*} [Finite V] {S : Type*} [CommRing S]
    (T : SimpleGraph V) (k : ℕ) (V_S : Set V) :
    subtreeGenFunContaining (R := S) T (k + 1) (fun _ ↦ initVec (k + 1) 1) (fun _ ↦ 1) V_S -
      subtreeGenFunContaining (R := S) T k (fun _ ↦ initVec k 1) (fun _ ↦ 1) V_S =
      ((subgraphFinset {H : T.Subgraph |
        IsSubtreeMaxDegContaining T (k + 1) V_S H ∧ ¬ maxDegLe k H}).card : S) := by
  rw [subtreeGenFunContaining_init_eq_count, subtreeGenFunContaining_init_eq_count]
  have hle : subtreeCountContaining T k V_S ≤ subtreeCountContaining T (k + 1) V_S := by
    rw [subtreeCountContaining_eq_card, subtreeCountContaining_eq_card]
    refine Finset.card_le_card fun H hH ↦ ?_
    have h := isSubtreeMaxDegContaining_def T k V_S H |>.mp (mem_subgraphFinset.mp hH)
    have hsub := isSubtreeMaxDeg_def T k H |>.mp h.1
    exact mem_subgraphFinset.mpr (isSubtreeMaxDegContaining_def T (k + 1) V_S H |>.mpr
      ⟨isSubtreeMaxDeg_def T (k + 1) H |>.mpr
        ⟨hsub.1, (maxDegLe_def (k + 1) H).mpr fun v hv ↦
          Nat.le_succ_of_le ((maxDegLe_def k H).mp hsub.2 v hv)⟩, h.2⟩)
  rw [← Nat.cast_sub hle, subtreeCountContaining_succ_sub]

/-- Algorithmic exact-degree count difference (L1017):
`algSubtreeGenFun` at `k + 1` minus `algSubtreeGenFun` at `k` on initial weights `(1, 0, ..., 0)`
and `1` equals the number of subtrees of maximum degree `k + 1`. -/
theorem algSubtreeGenFun_init_succ_sub {V : Type*} [Finite V] {S : Type*} [CommRing S]
    (T : SimpleGraph V) (hT : T.IsTree) (k : ℕ) :
    algSubtreeGenFun (R := S) T hT (k + 1) (fun _ ↦ initVec (k + 1) 1) (fun _ ↦ 1) -
      algSubtreeGenFun (R := S) T hT k (fun _ ↦ initVec k 1) (fun _ ↦ 1) =
      ((subgraphFinset {H : T.Subgraph |
        IsSubtreeMaxDeg T (k + 1) H ∧ ¬ maxDegLe k H}).card : S) := by
  rw [algSubtreeGenFun_eq, algSubtreeGenFun_eq, subtreeGenFun_init_succ_sub]

end IsoAndExactDegree

end Papers.arxiv_2110_03307
