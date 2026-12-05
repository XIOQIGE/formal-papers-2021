module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. M. Mynhardt, L. Neilson, "Lower Bound
   and Exact Values for the Boundary Independence Broadcast Number of a Tree", arXiv:2105.02312,
   https://arxiv.org/abs/2105.02312. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_02312.Defs

import Papers.arxiv_2105_02312.Endpaths
import Papers.arxiv_2105_02312.LowerBound
import Papers.arxiv_2105_02312.Maximality
import Papers.arxiv_2105_02312.TreeBroadcasts

/-!
# Combined Bounds, Exact Classes, and Caterpillar Evaluation

Combined lower and upper bounds on `bnIndepBroadcastNum` for non-path trees, exact evaluation
when no internal degree-`2` vertices exist and `R(T)` is empty or independent, specialization to
caterpillars whose branch vertices induce a path, a concrete `8`-vertex `3`-branch caterpillar
witness with nonempty independent `R(T)`, and the spider family `Sp(2^k)` separating `α` from
`α_bn`.

## Main declarations

- **Non-path trees**: `IsTree.one_le_branchNum_of_not_iso_pathGraph`,
  `IsTree.bounds_of_not_iso_pathGraph`, `IsTree.bounds_of_isEmpty_iso_pathGraph`.
- **Trees without internal degree-`2` vertices**: `IsTree.bounds_of_intDegTwoSet_eq_empty`,
  `IsTree.bnIndepBroadcastNum_eq_of_intDegTwoSet_eq_empty`.
- **Caterpillars with path-induced branch vertices**:
  `IsTree.intDegTwoSet_eq_empty_of_induce_branchVertexSet_iso_pathGraph`,
  `IsTree.bnIndepBroadcastNum_eq_of_induce_branchVertexSet`,
  `IsCaterpillar.bnIndepBroadcastNum_eq_of_induce_branchVertexSet`.
- **Nontrivial witness & spider separation**: `threeBranchCat`, `exists_threeBranchCat_witness`,
  `spiderGraph_two_bnIndep_and_indepNum`.

## Source correspondence

Corresponds to `arXiv:2105.02312v1`, Section 2 (``, ``,
``), Section 3 (``), and the Section 6 spider separation remark.

## Formalization Notes

None in this module.
-/

@[expose] public section

namespace Papers.arxiv_2105_02312

open SimpleGraph

/-! ### 1. Non-Path Trees and Combined Bounds -/

section CombinedBounds

variable {V : Type*}

/-- Every finite tree not isomorphic to a path graph on its vertices has at least one branch
vertex (`1 ≤ branchNum T`). -/
theorem IsTree.one_le_branchNum_of_not_iso_pathGraph [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (hnp : ¬ Nonempty (T ≃g pathGraph (Fintype.card V))) :
    1 ≤ branchNum T := by
  classical
  by_contra hlt
  push Not at hlt
  have hzero : T.branchVertexFinset = ∅ := by
    rw [← Finset.card_eq_zero, ← branchNum_def]; omega
  have hdeg : ∀ v : V, T.degree v ≤ 2 := fun v ↦ by
    have hnot : ¬ T.IsBranchVertex v := by
      rw [← T.mem_branchVertexFinset, hzero]; simp
    rw [isBranchVertex_iff_three_le_degree] at hnot
    omega
  exact hnp (hT.nonempty_iso_pathGraph_of_degree_le_two hdeg)

/-- Combined lower and upper bounds on `bnIndepBroadcastNum T` for any finite tree `T` not
isomorphic to a path graph on `Fintype.card V` vertices. -/
theorem IsTree.bounds_of_not_iso_pathGraph [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    (hnp : ¬ Nonempty (T ≃g pathGraph (Fintype.card V))) :
    Fintype.card V - branchNum T - (intDegTwoFinset T).card + (interiorGraph T).indepNum ≤
      bnIndepBroadcastNum T ∧
    bnIndepBroadcastNum T ≤ Fintype.card V - branchNum T + rhoNum T :=
  ⟨IsTree.lowerBound_bnIndepBroadcastNum hT (IsTree.one_le_branchNum_of_not_iso_pathGraph hT hnp),
    IsTree.bnIndepBroadcastNum_le_card_sub_branchNum_add_rhoNum hT⟩

/-- Variant of `IsTree.bounds_of_not_iso_pathGraph` phrased with `IsEmpty` on path-graph
isomorphisms. -/
theorem IsTree.bounds_of_isEmpty_iso_pathGraph [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    (hnp : IsEmpty (T ≃g pathGraph (Fintype.card V))) :
    Fintype.card V - branchNum T - (intDegTwoFinset T).card + (interiorGraph T).indepNum ≤
      bnIndepBroadcastNum T ∧
    bnIndepBroadcastNum T ≤ Fintype.card V - branchNum T + rhoNum T :=
  IsTree.bounds_of_not_iso_pathGraph hT (not_nonempty_iff.mpr hnp)

end CombinedBounds

/-! ### 2. Trees Without Internal Degree-2 Vertices -/

section NoInternalDegTwo

variable {V : Type*}

private lemma iso_indepNum_le {α β : Type*} [Finite β]
    {G : SimpleGraph α} {H : SimpleGraph β} (e : G ≃g H) : G.indepNum ≤ H.indepNum := by
  obtain ⟨s, hs⟩ := G.exists_isNIndepSet_indepNum
  have hind : H.IsIndepSet (s.map e.toEquiv.toEmbedding : Finset β) := by
    intro x hx y hy hxy hadj
    rw [Finset.mem_coe, Finset.mem_map] at hx hy
    obtain ⟨x', hx', rfl⟩ := hx
    obtain ⟨y', hy', rfl⟩ := hy
    exact hs.isIndepSet hx' hy' (fun h ↦ hxy (congrArg e h)) (e.map_adj_iff.mp hadj)
  simpa [hs.card_eq] using hind.card_le_indepNum

/-- Graph isomorphisms preserve the independence number of finite graphs. -/
private lemma iso_indepNum_eq {α β : Type*} [Finite α] [Finite β]
    {G : SimpleGraph α} {H : SimpleGraph β} (e : G ≃g H) : G.indepNum = H.indepNum :=
  le_antisymm (iso_indepNum_le e) (iso_indepNum_le e.symm)

/-- When a finite tree with at least one branch vertex has no internal degree-`2` vertices, the
interior graph reduces to the subgraph induced on `smallLeafBranchSet T` and the combined bounds
simplify accordingly. -/
theorem IsTree.bounds_of_intDegTwoSet_eq_empty [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (hb : 1 ≤ branchNum T) (hw : intDegTwoSet T = ∅) :
    Fintype.card V - branchNum T + (T.induce (smallLeafBranchSet T)).indepNum ≤
      bnIndepBroadcastNum T ∧
    bnIndepBroadcastNum T ≤ Fintype.card V - branchNum T + rhoNum T := by
  have hlb := IsTree.lowerBound_bnIndepBroadcastNum hT hb
  have hub := IsTree.bnIndepBroadcastNum_le_card_sub_branchNum_add_rhoNum hT
  have hw_card : (intDegTwoFinset T).card = 0 := by
    rw [Finset.card_eq_zero, ← Finset.coe_eq_empty, coe_intDegTwoFinset, hw]
  have hinter_eq : interiorVerts T = smallLeafBranchSet T := by
    rw [interiorVerts_def, hw, Set.union_empty]
  let e : T.induce (interiorVerts T) ≃g T.induce (smallLeafBranchSet T) :=
    { toFun := fun x ↦ ⟨x.1, hinter_eq ▸ x.2⟩
      invFun := fun x ↦ ⟨x.1, hinter_eq.symm ▸ x.2⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ Subtype.ext rfl
      map_rel_iff' := Iff.rfl }
  have hindep_eq : (interiorGraph T).indepNum = (T.induce (smallLeafBranchSet T)).indepNum := by
    rw [interiorGraph_def]
    exact iso_indepNum_eq e
  rw [hw_card, Nat.sub_zero, hindep_eq] at hlb
  exact ⟨hlb, hub⟩

/-- Exact formula `bnIndepBroadcastNum T = Fintype.card V - branchNum T + rhoNum T` when a finite
tree with `1 ≤ branchNum T` has no internal degree-`2` vertices and `smallLeafBranchSet T` is
either empty or an independent set. -/
theorem IsTree.bnIndepBroadcastNum_eq_of_intDegTwoSet_eq_empty [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (hb : 1 ≤ branchNum T) (hw : intDegTwoSet T = ∅)
    (hR : smallLeafBranchSet T = ∅ ∨ T.IsIndepSet (smallLeafBranchSet T)) :
    bnIndepBroadcastNum T = Fintype.card V - branchNum T + rhoNum T := by
  classical
  have hbounds := IsTree.bounds_of_intDegTwoSet_eq_empty hT hb hw
  have hIndep : T.IsIndepSet (smallLeafBranchSet T) := by
    rcases hR with h0 | hI
    · rw [h0]; exact Set.pairwise_empty _
    · exact hI
  have hmap : (Finset.univ : Finset ↥(smallLeafBranchSet T)).map
      ⟨Subtype.val, Subtype.val_injective⟩ = smallLeafBranchFinset T := by
    ext v
    simp [mem_smallLeafBranchFinset]
  have huniv_card : (Finset.univ : Finset ↥(smallLeafBranchSet T)).card = rhoNum T := by
    rw [rhoNum_def, ← hmap, Finset.card_map]
  have hind_le : (T.induce (smallLeafBranchSet T)).indepNum ≤ rhoNum T := by
    obtain ⟨s, hs⟩ := (T.induce (smallLeafBranchSet T)).exists_isNIndepSet_indepNum
    calc
      (T.induce (smallLeafBranchSet T)).indepNum = s.card := hs.card_eq.symm
      _ ≤ (Finset.univ : Finset ↥(smallLeafBranchSet T)).card := Finset.card_le_univ s
      _ = rhoNum T := huniv_card
  have hle_ind : rhoNum T ≤ (T.induce (smallLeafBranchSet T)).indepNum := by
    have hind_univ : (T.induce (smallLeafBranchSet T)).IsIndepSet
        ((Finset.univ : Finset ↥(smallLeafBranchSet T)) : Set ↥(smallLeafBranchSet T)) :=
      fun x _ y _ hxy hadj ↦ hIndep x.2 y.2 (Subtype.coe_ne_coe.mpr hxy) hadj
    exact huniv_card ▸ hind_univ.card_le_indepNum
  have hindep_eq : (T.induce (smallLeafBranchSet T)).indepNum = rhoNum T :=
    le_antisymm hind_le hle_ind
  rw [hindep_eq] at hbounds
  omega

end NoInternalDegTwo

/-! ### 3. Caterpillars Whose Branch Vertices Induce a Path -/

section CaterpillarPathBranches

variable {V : Type*}

/-- If a finite tree has at least one branch vertex and its branch vertices induce a path graph,
then it has no internal vertices of degree `2`. -/
theorem IsTree.intDegTwoSet_eq_empty_of_induce_branchVertexSet_iso_pathGraph [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) (hb₀ : T.branchVertexSet.Nonempty)
    (hp : Nonempty ((T.induce T.branchVertexSet) ≃g pathGraph (branchNum T))) :
    intDegTwoSet T = ∅ := by
  classical
  obtain ⟨φ⟩ := hp
  have hb1 : 1 ≤ branchNum T :=
    (IsTree.branchVertexSet_nonempty_iff_one_le_branchNum T).mp hb₀
  have hconn_path : (pathGraph (branchNum T)).Connected :=
    connected_pathGraph.mpr (by omega)
  refine Set.eq_empty_iff_forall_notMem.mpr fun v hv ↦ ?_
  rw [mem_intDegTwoSet_iff] at hv
  rcases hv with ⟨hv_deg, hv_not_ext⟩
  obtain ⟨u₁, u₂, hu12, hnb⟩ := Set.ncard_eq_two.mp (mem_degTwoSet_iff.mp hv_deg)
  have hu₁ : T.Adj v u₁ := by rw [← mem_neighborSet, hnb]; simp
  have hu₂ : T.Adj v u₂ := by rw [← mem_neighborSet, hnb]; simp
  let H : SimpleGraph ↥({v}ᶜ : Set V) := T.induce ({v}ᶜ : Set V)
  let e := TauCeti.IsTree.neighborSetEquivConnectedComponentCompl hT v
  let C₁ := e ⟨u₁, hu₁⟩
  let C₂ := e ⟨u₂, hu₂⟩
  have hC_ne : C₁ ≠ C₂ := fun heq ↦
    hu12 (congrArg Subtype.val (e.injective heq))
  have hex_br : ∀ {u : V} (hu : T.Adj v u),
      ∃ b : ↥({v}ᶜ : Set V), b ∈ (e ⟨u, hu⟩).supp ∧ b.1 ∈ T.branchVertexSet := by
    intro u hu
    by_contra hno
    push Not at hno
    obtain ⟨l, hl, _, _⟩ :=
      IsTree.exists_branchLeaves_mem_supp_of_disjoint_branchVertexSet hT hu hno
    obtain ⟨_, p, hp_end⟩ := mem_branchLeaves_iff.mp hl
    exact hv_not_ext (mem_extDegTwoSet_iff_exists_endpath_from.mpr ⟨hv_deg, l, p, hp_end⟩)
  obtain ⟨b₁, hb1_supp, hb1_br⟩ := hex_br hu₁
  obtain ⟨b₂, hb2_supp, hb2_br⟩ := hex_br hu₂
  obtain ⟨q⟩ := hconn_path (φ ⟨b₁.1, hb1_br⟩) (φ ⟨b₂.1, hb2_br⟩)
  let qB : (T.induce T.branchVertexSet).Walk ⟨b₁.1, hb1_br⟩ ⟨b₂.1, hb2_br⟩ :=
    (q.map φ.symm.toHom).copy (φ.symm_apply_apply _) (φ.symm_apply_apply _)
  have hw_ne : ∀ w : ↥T.branchVertexSet, w.1 ≠ v := fun w hw ↦
    Set.disjoint_left.mp (disjoint_degTwoSet_branchVertexSet T) hv_deg (hw ▸ w.2)
  let toH : T.induce T.branchVertexSet →g H :=
    { toFun := fun w ↦ ⟨w.1, Set.mem_compl_singleton_iff.mpr (hw_ne w)⟩
      map_rel' := fun hadj ↦ hadj }
  have hreach : H.Reachable b₁ b₂ :=
    ⟨(qB.map toH).copy (Subtype.ext rfl) (Subtype.ext rfl)⟩
  have hmk1 : H.connectedComponentMk b₁ = C₁ :=
    (ConnectedComponent.mem_supp_iff C₁ b₁).mp hb1_supp
  have hmk2 : H.connectedComponentMk b₂ = C₂ :=
    (ConnectedComponent.mem_supp_iff C₂ b₂).mp hb2_supp
  exact hC_ne (hmk1.symm.trans ((ConnectedComponent.sound hreach).trans hmk2))

/-- Exact value of `bnIndepBroadcastNum` for a finite tree with nonempty branch set inducing a path
graph when `smallLeafBranchSet T` is empty or independent. -/
theorem IsTree.bnIndepBroadcastNum_eq_of_induce_branchVertexSet [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (hb₀ : T.branchVertexSet.Nonempty)
    (hp : Nonempty ((T.induce T.branchVertexSet) ≃g pathGraph (branchNum T)))
    (hR : smallLeafBranchSet T = ∅ ∨ T.IsIndepSet (smallLeafBranchSet T)) :
    bnIndepBroadcastNum T = Fintype.card V - branchNum T + rhoNum T :=
  IsTree.bnIndepBroadcastNum_eq_of_intDegTwoSet_eq_empty hT
    ((IsTree.branchVertexSet_nonempty_iff_one_le_branchNum T).mp hb₀)
    (IsTree.intDegTwoSet_eq_empty_of_induce_branchVertexSet_iso_pathGraph hT hb₀ hp) hR

/-- Exact value of `bnIndepBroadcastNum` for a finite caterpillar with nonempty branch set inducing
a path graph when `smallLeafBranchSet T` is empty or independent. -/
theorem IsCaterpillar.bnIndepBroadcastNum_eq_of_induce_branchVertexSet [Fintype V]
    {T : SimpleGraph V} (hcat : T.IsCaterpillar) (hb₀ : T.branchVertexSet.Nonempty)
    (hp : Nonempty ((T.induce T.branchVertexSet) ≃g pathGraph (branchNum T)))
    (hR : smallLeafBranchSet T = ∅ ∨ T.IsIndepSet (smallLeafBranchSet T)) :
    bnIndepBroadcastNum T = Fintype.card V - branchNum T + rhoNum T :=
  IsTree.bnIndepBroadcastNum_eq_of_induce_branchVertexSet hcat.isTree hb₀ hp hR

end CaterpillarPathBranches

/-! ### 4. Concrete Nontrivial 3-Branch Caterpillar Witness -/

section Witness

/-- A concrete `8`-vertex caterpillar with branch spine `0 - 1 - 2`, two leaves `3, 4` attached to
`0`, one leaf `5` attached to `1`, and two leaves `6, 7` attached to `2`. -/
def threeBranchCat : SimpleGraph (Fin 8) where
  Adj u v :=
    (u = 0 ∧ (v = 1 ∨ v = 3 ∨ v = 4)) ∨ (v = 0 ∧ (u = 1 ∨ u = 3 ∨ u = 4)) ∨
    (u = 1 ∧ (v = 2 ∨ v = 5)) ∨ (v = 1 ∧ (u = 2 ∨ u = 5)) ∨
    (u = 2 ∧ (v = 6 ∨ v = 7)) ∨ (v = 2 ∧ (u = 6 ∨ u = 7))
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

lemma threeBranchCat_def (u v : Fin 8) :
    threeBranchCat.Adj u v =
      ((u = 0 ∧ (v = 1 ∨ v = 3 ∨ v = 4)) ∨ (v = 0 ∧ (u = 1 ∨ u = 3 ∨ u = 4)) ∨
      (u = 1 ∧ (v = 2 ∨ v = 5)) ∨ (v = 1 ∧ (u = 2 ∨ u = 5)) ∨
      (u = 2 ∧ (v = 6 ∨ v = 7)) ∨ (v = 2 ∧ (u = 6 ∨ u = 7))) := rfl

@[simp, grind =] lemma threeBranchCat_adj (u v : Fin 8) :
    threeBranchCat.Adj u v ↔
      (u = 0 ∧ (v = 1 ∨ v = 3 ∨ v = 4)) ∨ (v = 0 ∧ (u = 1 ∨ u = 3 ∨ u = 4)) ∨
      (u = 1 ∧ (v = 2 ∨ v = 5)) ∨ (v = 1 ∧ (u = 2 ∨ u = 5)) ∨
      (u = 2 ∧ (v = 6 ∨ v = 7)) ∨ (v = 2 ∧ (u = 6 ∨ u = 7)) := Iff.rfl

/-- Adjacency in `threeBranchCat` is decidable. -/
instance instDecidableRelThreeBranchCatAdj : DecidableRel threeBranchCat.Adj := fun u v ↦
  inferInstanceAs <| Decidable
    ((u = 0 ∧ (v = 1 ∨ v = 3 ∨ v = 4)) ∨ (v = 0 ∧ (u = 1 ∨ u = 3 ∨ u = 4)) ∨
    (u = 1 ∧ (v = 2 ∨ v = 5)) ∨ (v = 1 ∧ (u = 2 ∨ u = 5)) ∨
    (u = 2 ∧ (v = 6 ∨ v = 7)) ∨ (v = 2 ∧ (u = 6 ∨ u = 7)))

private lemma isTree_threeBranchCat : threeBranchCat.IsTree := by
  rw [isTree_iff_connected_and_card]
  refine ⟨⟨fun u v ↦ ?_⟩, ?_⟩
  · have h0 : ∀ w : Fin 8, threeBranchCat.Reachable 0 w
      | 0 => .refl 0
      | 1 => Adj.reachable (by decide)
      | 2 => (Adj.reachable (by decide : threeBranchCat.Adj 0 1)).trans
          (Adj.reachable (by decide : threeBranchCat.Adj 1 2))
      | 3 => Adj.reachable (by decide)
      | 4 => Adj.reachable (by decide)
      | 5 => (Adj.reachable (by decide : threeBranchCat.Adj 0 1)).trans
          (Adj.reachable (by decide : threeBranchCat.Adj 1 5))
      | 6 => (Adj.reachable (by decide : threeBranchCat.Adj 0 1)).trans
          ((Adj.reachable (by decide : threeBranchCat.Adj 1 2)).trans
            (Adj.reachable (by decide : threeBranchCat.Adj 2 6)))
      | 7 => (Adj.reachable (by decide : threeBranchCat.Adj 0 1)).trans
          ((Adj.reachable (by decide : threeBranchCat.Adj 1 2)).trans
            (Adj.reachable (by decide : threeBranchCat.Adj 2 7)))
    exact (h0 u).symm.trans (h0 v)
  · have hedge : threeBranchCat.edgeFinset.card = 7 := by decide
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← edgeFinset_card, hedge]
    rfl

private lemma one_step_mem_branchLeaves_threeBranchCat {b l : Fin 8}
    (hbl : threeBranchCat.Adj b l) (hl : threeBranchCat.IsLeaf l) :
    l ∈ branchLeaves threeBranchCat b := by
  refine mem_branchLeaves_iff.mpr ⟨threeBranchCat.mem_leafSet_iff.mpr hl,
    Walk.cons hbl Walk.nil, ?_⟩
  refine isEndpath_iff.mpr
    ⟨Walk.IsPath.cons Walk.IsPath.nil (by simp [threeBranchCat.ne_of_adj hbl]),
    hl, fun x hx hxb hxl ↦ ?_⟩
  simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hx
  exact (hx.elim (fun h ↦ absurd h hxb) fun h ↦ absurd h hxl)

/-- Concrete nontrivial `3`-branch caterpillar witness verifying non-vacuity with `R(T) = {1}`
nonempty and independent, `intDegTwoSet T = ∅`, path-induced branch vertices, and
`bnIndepBroadcastNum T = 8 - 3 + 1 = 6`. -/
theorem exists_threeBranchCat_witness :
    let T := threeBranchCat
    T.IsCaterpillar ∧ T.branchVertexSet = {0, 1, 2} ∧ branchNum T = 3 ∧
      smallLeafBranchSet T = {1} ∧ (smallLeafBranchSet T).Nonempty ∧
      T.IsIndepSet (smallLeafBranchSet T) ∧ rhoNum T = 1 ∧ intDegTwoSet T = ∅ ∧
      Nonempty ((T.induce T.branchVertexSet) ≃g pathGraph (branchNum T)) ∧
      bnIndepBroadcastNum T = 6 := by
  let T := threeBranchCat
  have hT : T.IsTree := isTree_threeBranchCat
  have hcat : T.IsCaterpillar := by
    rw [isCaterpillar_iff, isCaterpillarForest_iff]
    refine ⟨hT, hT.isAcyclic, fun v u₁ u₂ u₃ h1 h2 h3 hn1 hn2 hn3 ↦ ?_⟩
    have hd1 : 2 ≤ T.degree u₁ := isNonLeaf_iff_two_le_degree.mp hn1
    have hd2 : 2 ≤ T.degree u₂ := isNonLeaf_iff_two_le_degree.mp hn2
    have hd3 : 2 ≤ T.degree u₃ := isNonLeaf_iff_two_le_degree.mp hn3
    by_cases hv : v = 1
    · subst hv
      have h_one : ∀ u : Fin 8, T.Adj 1 u → 2 ≤ T.degree u → u = 0 ∨ u = 2 := by decide
      rcases h_one u₁ h1 hd1 with rfl | rfl <;> rcases h_one u₂ h2 hd2 with rfl | rfl <;>
        rcases h_one u₃ h3 hd3 with rfl | rfl <;> simp
    · have h_other : ∀ x y : Fin 8, x ≠ 1 → T.Adj x y → 2 ≤ T.degree y →
          y = if x = 3 ∨ x = 4 then 0 else if x = 6 ∨ x = 7 then 2 else 1 := by decide
      exact Or.inl ((h_other v u₁ hv h1 hd1).trans (h_other v u₂ hv h2 hd2).symm)
  have hbr_iff : ∀ v : Fin 8, v ∈ T.branchVertexSet ↔ v = 0 ∨ v = 1 ∨ v = 2 := by
    intro v
    rw [T.mem_branchVertexSet_iff, isBranchVertex_iff_three_le_degree]
    revert v; decide
  have hbr_set : T.branchVertexSet = {0, 1, 2} := by
    ext v; simp [hbr_iff]
  have hb3 : branchNum T = 3 := by
    have hfin : T.branchVertexFinset = {0, 1, 2} := by
      rw [← Finset.coe_inj, T.coe_branchVertexFinset, hbr_set]; simp
    rw [branchNum_def, hfin]; decide
  have hleaf_iff : ∀ v : Fin 8, T.IsLeaf v ↔ v = 3 ∨ v = 4 ∨ v = 5 ∨ v = 6 ∨ v = 7 := by
    intro v
    rw [isLeaf_iff_degree_eq_one]
    revert v; decide
  have hl3 : (3 : Fin 8) ∈ branchLeaves T 0 :=
    one_step_mem_branchLeaves_threeBranchCat (by decide) ((hleaf_iff 3).mpr (by decide))
  have hl4 : (4 : Fin 8) ∈ branchLeaves T 0 :=
    one_step_mem_branchLeaves_threeBranchCat (by decide) ((hleaf_iff 4).mpr (by decide))
  have hl5 : (5 : Fin 8) ∈ branchLeaves T 1 :=
    one_step_mem_branchLeaves_threeBranchCat (by decide) ((hleaf_iff 5).mpr (by decide))
  have hl6 : (6 : Fin 8) ∈ branchLeaves T 2 :=
    one_step_mem_branchLeaves_threeBranchCat (by decide) ((hleaf_iff 6).mpr (by decide))
  have hl7 : (7 : Fin 8) ∈ branchLeaves T 2 :=
    one_step_mem_branchLeaves_threeBranchCat (by decide) ((hleaf_iff 7).mpr (by decide))
  have h0_not : (0 : Fin 8) ∉ smallLeafBranchSet T := by
    intro h0
    have hle := (mem_smallLeafBranchSet_iff.mp h0).2
    have hsub : ({3, 4} : Set (Fin 8)) ⊆ branchLeaves T 0 := by
      intro x hx; rcases hx with rfl | rfl <;> assumption
    have h2 : 2 ≤ (branchLeaves T 0).ncard := by
      calc
        2 = ({3, 4} : Set (Fin 8)).ncard := (Set.ncard_pair (by decide)).symm
        _ ≤ (branchLeaves T 0).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
    omega
  have h2_not : (2 : Fin 8) ∉ smallLeafBranchSet T := by
    intro h2
    have hle := (mem_smallLeafBranchSet_iff.mp h2).2
    have hsub : ({6, 7} : Set (Fin 8)) ⊆ branchLeaves T 2 := by
      intro x hx; rcases hx with rfl | rfl <;> assumption
    have h2' : 2 ≤ (branchLeaves T 2).ncard := by
      calc
        2 = ({6, 7} : Set (Fin 8)).ncard := (Set.ncard_pair (by decide)).symm
        _ ≤ (branchLeaves T 2).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
    omega
  have hbl1 : branchLeaves T 1 = {5} := by
    ext l
    refine ⟨fun hl ↦ ?_, fun hl ↦ (Set.mem_singleton_iff.mp hl) ▸ hl5⟩
    have hl_leaf := (hleaf_iff l).mp (T.mem_leafSet_iff.mp (mem_branchLeaves_iff.mp hl).1)
    have h0b : (0 : Fin 8) ∈ T.branchVertexSet := (hbr_iff 0).mpr (Or.inl rfl)
    have h1b : (1 : Fin 8) ∈ T.branchVertexSet := (hbr_iff 1).mpr (Or.inr (Or.inl rfl))
    have h2b : (2 : Fin 8) ∈ T.branchVertexSet := (hbr_iff 2).mpr (Or.inr (Or.inr rfl))
    rcases hl_leaf with rfl | rfl | rfl | rfl | rfl
    · exact False.elim ((by decide : (1 : Fin 8) ≠ 0)
        (unique_branchVertex_of_mem_branchLeaves h1b h0b hl hl3))
    · exact False.elim ((by decide : (1 : Fin 8) ≠ 0)
        (unique_branchVertex_of_mem_branchLeaves h1b h0b hl hl4))
    · exact Set.mem_singleton 5
    · exact False.elim ((by decide : (1 : Fin 8) ≠ 2)
        (unique_branchVertex_of_mem_branchLeaves h1b h2b hl hl6))
    · exact False.elim ((by decide : (1 : Fin 8) ≠ 2)
        (unique_branchVertex_of_mem_branchLeaves h1b h2b hl hl7))
  have h1_in : (1 : Fin 8) ∈ smallLeafBranchSet T :=
    mem_smallLeafBranchSet_iff.mpr ⟨(hbr_iff 1).mpr (Or.inr (Or.inl rfl)),
      by rw [hbl1, Set.ncard_singleton]⟩
  have hR_set : smallLeafBranchSet T = {1} := by
    ext b
    refine ⟨fun hb ↦ ?_, fun hb ↦ (Set.mem_singleton_iff.mp hb) ▸ h1_in⟩
    rcases (hbr_iff b).mp (mem_smallLeafBranchSet_iff.mp hb).1 with rfl | rfl | rfl
    · exact False.elim (h0_not hb)
    · exact Set.mem_singleton 1
    · exact False.elim (h2_not hb)
  have hR_ne : (smallLeafBranchSet T).Nonempty := ⟨1, h1_in⟩
  have hR_indep : T.IsIndepSet (smallLeafBranchSet T) := by
    rw [hR_set]; exact Set.pairwise_singleton _ _
  have hrho : rhoNum T = 1 := by
    have hfin : smallLeafBranchFinset T = {1} := by
      rw [← Finset.coe_inj, coe_smallLeafBranchFinset, hR_set]; simp
    rw [rhoNum_def, hfin, Finset.card_singleton]
  have hp_iso : Nonempty ((T.induce T.branchVertexSet) ≃g pathGraph (branchNum T)) := by
    rw [hb3]
    refine ⟨{
      toFun := fun x ↦ ⟨x.1.1, by
        rcases (hbr_iff x.1).mp x.2 with h | h | h <;> simp [h]⟩
      invFun := fun i ↦ ⟨⟨i.1, by omega⟩, (hbr_iff _).mpr (by
        rcases i with ⟨k, hk⟩
        have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
        rcases this with rfl | rfl | rfl <;> simp)⟩
      left_inv := fun _ ↦ Subtype.ext (Fin.ext rfl)
      right_inv := fun _ ↦ Fin.ext rfl
      map_rel_iff' := by
        intro x y
        rw [induce_adj, pathGraph_adj]
        have hx := (hbr_iff x.1).mp x.2
        have hy := (hbr_iff y.1).mp y.2
        rcases hx with hx | hx | hx <;> rcases hy with hy | hy | hy <;>
          simp [hx, hy, T, threeBranchCat_adj]
    }⟩
  have hw_empty : intDegTwoSet T = ∅ :=
    IsTree.intDegTwoSet_eq_empty_of_induce_branchVertexSet_iso_pathGraph hT ⟨0, (hbr_iff 0).mpr
      (Or.inl rfl)⟩ hp_iso
  have hbn : bnIndepBroadcastNum T = 6 := by
    have heq := IsCaterpillar.bnIndepBroadcastNum_eq_of_induce_branchVertexSet hcat
      ⟨0, (hbr_iff 0).mpr (Or.inl rfl)⟩ hp_iso (Or.inr hR_indep)
    rw [heq, Fintype.card_fin, hb3, hrho]
  exact ⟨hcat, hbr_set, hb3, hR_set, hR_ne, hR_indep, hrho, hw_empty, hp_iso, hbn⟩

/-- For every `k : ℕ`, the spider `Sp(2^k)` satisfies `α_bn(Sp(2^k)) = 2 * k` and
`α(Sp(2^k)) = k + 1` (demonstrating `α(T) < α_bn(T)` for trees when `2 ≤ k`). -/
theorem spiderGraph_two_bnIndep_and_indepNum (k : ℕ) :
    let T := spiderGraph (fun _ : Fin k ↦ 2)
    bnIndepBroadcastNum T = 2 * k ∧ T.indepNum = k + 1 := by
  classical
  let T := spiderGraph (fun _ : Fin k ↦ 2)
  have hbn : bnIndepBroadcastNum T = 2 * k := by
    rw [bnIndepBroadcastNum_spiderGraph (fun _ : Fin k ↦ 2) (fun _ ↦ by decide)]
    simp [mul_comm]
  have hind : T.indepNum = k + 1 := by
    apply le_antisymm
    · obtain ⟨S, hS⟩ := T.exists_isNIndepSet_indepNum
      let proj : Option (Σ _ : Fin k, Fin 2) → Option (Fin k) := Option.map Sigma.fst
      have hinj : Set.InjOn proj (S : Set (Option (Σ _ : Fin k, Fin 2))) := by
        rintro (none | ⟨i, a⟩) ha (none | ⟨j, b⟩) hb hab
        · rfl
        · simp [proj] at hab
        · simp [proj] at hab
        · simp only [proj, Option.map_some, Option.some.injEq] at hab
          subst hab
          by_contra hne
          have hab_ne : a.1 ≠ b.1 :=
            fun h ↦ hne (congrArg some (Sigma.ext rfl (heq_of_eq (Fin.ext h))))
          have hadj : T.Adj (some ⟨i, a⟩) (some ⟨i, b⟩) := by
            rw [spiderGraph_adj_some_some]
            refine ⟨rfl, ?_⟩
            dsimp
            omega
          exact hS.isIndepSet ha hb hne hadj
      have hle := Finset.card_le_card_of_injOn proj
        (fun x _ ↦ Finset.mem_coe.mpr (Finset.mem_univ _)) hinj
      simpa [hS.card_eq, add_comm] using hle
    · let I : Finset (Option (Σ _ : Fin k, Fin 2)) :=
        insert none (Finset.univ.image fun i : Fin k ↦ some ⟨i, (1 : Fin 2)⟩)
      have hI_indep : T.IsIndepSet (I : Set (Option (Σ _ : Fin k, Fin 2))) := by
        intro u hu v hv huv hadj
        simp only [I, Finset.coe_insert, Finset.coe_image, Finset.coe_univ, Set.image_univ,
          Set.mem_insert_iff, Set.mem_range] at hu hv
        rcases hu with rfl | ⟨i, rfl⟩ <;> rcases hv with rfl | ⟨j, rfl⟩
        · exact huv rfl
        · rw [spiderGraph_adj_none_some] at hadj; simp at hadj
        · rw [spiderGraph_adj_some_none] at hadj; simp at hadj
        · rw [spiderGraph_adj_some_some] at hadj; simp at hadj
      have hnone : none ∉ Finset.univ.image (fun i : Fin k ↦
          (some ⟨i, (1 : Fin 2)⟩ : Option (Σ _ : Fin k, Fin 2))) := by simp
      have hinj : Function.Injective (fun i : Fin k ↦
          (some ⟨i, (1 : Fin 2)⟩ : Option (Σ _ : Fin k, Fin 2))) := fun i j h ↦ by
        injection h with h'; exact congrArg Sigma.fst h'
      have hcard : I.card = k + 1 := by
        rw [Finset.card_insert_of_notMem hnone, Finset.card_image_of_injective _ hinj,
          Finset.card_univ, Fintype.card_fin, add_comm]
      exact hcard ▸ hI_indep.card_le_indepNum
  exact ⟨hbn, hind⟩

end Witness

end Papers.arxiv_2105_02312
