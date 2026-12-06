module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Loïc Magne, Christophe Paul, Abhijat
   Sharma, Dimitrios M. Thilikos, "Edge-trewidth: Algorithmic and combinatorial properties",
   arXiv:2112.07524, https://arxiv.org/abs/2112.07524. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.GraphMinor.Treewidth
public import PaperLib.Combinatorics.SimpleGraph.Multigraph.Basic
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.Block

import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Set.Card

/-!
# Core Definitions for Edge-Treewidth

This module defines the core mathematical objects of Magne, Paul, Sharma, and Thilikos
(`arXiv:2112.07524`) on canonical `Combinatorics.Multigraph` and `SimpleGraph` carriers:

1. **Multigraph degrees, cuts, and induced subgraphs**: vertex-degree `vdeg`, edge-degree `edeg`,
   maximum degrees `maxVdeg` / `maxEdeg`, edge cuts `edgeCut`, vertex boundaries `vertexBoundary`,
   and induced submultigraphs `induce`.
2. **Linear layouts and layout parameters (Section 1)**: `layoutSuffix`, `layoutComp`,
   `deltaV` (`pw`), `deltaVC` (`tw`), `deltaE` (`cw`), `deltaEC` (`etw`), rooted edge-treewidth
   `rootedEtw`, and parameter preorders `ParamLe` (`≲`), `ParamEquiv` (`∼`), `ParamIncomparable`.
3. **Tree layouts (Section 2, Definition 1)**: ancestor relation `IsTreeAncestor`,
   `IsTreeLayout`, `treeSubtreeVerts`, `lambdaE`, `lambdaV`, `treeLayoutEtw` (`p_{λ^e}`), and
   `treeLayoutTw` (`p_{λ^v}`).
4. **Multigraph containment relations and obstructions (Sections 2–4)**: `FinMultigraph`,
   `IsMultigraphSubgraph`, `WeakContractStep`, `WeakContractStar`, `WeakTopMinor` (`≤_wtp`),
   `LiftStep` / `IsImmersion` (`≤_im`), `DissolveStep` / `IsTopMinor` (`≤_tp`),
   `IsWeakTopMinorObstruction`, `etwObstruction`, and block-max parameter `blockParam`.
-/

public section

namespace Papers.arxiv_2112_07524

open Combinatorics SimpleGraph

/-! ### 1. Induced Submultigraphs, Degrees, Cuts, and Boundaries -/

section MultigraphAPI

variable {V : Type*} {E : Type*}

/-- Induced submultigraph on a vertex subset `S : Set V`, retaining edges with both endpoints in
`S`. -/
@[expose] def induce (G : Multigraph V E) (S : Set V) :
    Multigraph S {e : E // ∀ v ∈ G.ends e, v ∈ S} where
  ends e := Sym2.pmap (fun v hv ↦ ⟨v, hv⟩) (G.ends e.1) e.2

/-- Mapping the endpoints of an edge in `induce G S` back to `V` recovers `G.ends`. -/
@[simp]
theorem induce_ends_map (G : Multigraph V E) (S : Set V)
    (e : {e : E // ∀ v ∈ G.ends e, v ∈ S}) :
    ((induce G S).ends e).map Subtype.val = G.ends e.1 := by
  rcases e with ⟨e, he⟩
  change Sym2.map Subtype.val (Sym2.pmap (fun v hv ↦ (⟨v, hv⟩ : S)) (G.ends e) he) = G.ends e
  have hpmap : ∀ (p : Sym2 V) (hp : ∀ v ∈ p, v ∈ S),
      Sym2.map Subtype.val (Sym2.pmap (fun v hv ↦ (⟨v, hv⟩ : S)) p hp) = p := by
    intro p
    induction p using Sym2.ind with
    | _ a b => intro _; rfl
  exact hpmap (G.ends e) he

/-- `IsLink` in an induced submultigraph matches `IsLink` in the ambient multigraph. -/
theorem induce_isLink_iff (G : Multigraph V E) (S : Set V)
    (e : {e : E // ∀ v ∈ G.ends e, v ∈ S}) (u w : S) :
    (induce G S).IsLink e u w ↔ G.IsLink e.1 u.1 w.1 := by
  rw [Multigraph.isLink_iff, Multigraph.isLink_iff]
  constructor
  · intro h
    have hmap := congrArg (Sym2.map Subtype.val) h
    simpa [induce_ends_map] using hmap
  · intro h
    have hinj : Function.Injective (Sym2.map (Subtype.val : S → V)) :=
      Sym2.map.injective Subtype.val_injective
    apply hinj
    simpa [induce_ends_map] using h

/-- An induced submultigraph of a loopless multigraph is loopless. -/
theorem induce_isLoopless (G : Multigraph V E) (S : Set V) (hG : G.IsLoopless) :
    (induce G S).IsLoopless := by
  rw [Multigraph.isLoopless_iff] at hG ⊢
  intro e he
  have hloop : (induce G S).IsLoop e := (Multigraph.isLoop_iff_isDiag _).mpr he
  rcases (induce G S).isLoop_iff_exists.mp hloop with ⟨v, hv⟩
  have hv' : G.IsLink e.1 v.1 v.1 :=
    (induce_isLink_iff G S e v v).mp ((Multigraph.isLink_iff _).mpr hv)
  exact hG e.1 ((Multigraph.isLoop_iff_isDiag _).mp (G.isLoop_of_isLink_self hv'))

/-- The underlying simple graph of `induce G S` is literally `G.toSimpleGraph.induce S`. -/
theorem induce_toSimpleGraph (G : Multigraph V E) (S : Set V) :
    (induce G S).toSimpleGraph = G.toSimpleGraph.induce S := by
  ext u v
  simp only [Multigraph.toSimpleGraph_adj, SimpleGraph.induce_adj, Multigraph.adj_iff,
    Subtype.ext_iff, ne_eq]
  constructor
  · rintro ⟨hne, e, he⟩
    exact ⟨hne, e.1, ((induce_isLink_iff G S e u v).mp ((Multigraph.isLink_iff _).mpr he)).ends_eq⟩
  · rintro ⟨hne, e, he⟩
    have hmem : ∀ x ∈ G.ends e, x ∈ S := by
      intro x hx
      rw [he, Sym2.mem_iff] at hx
      rcases hx with rfl | rfl
      · exact u.2
      · exact v.2
    exact ⟨hne, ⟨e, hmem⟩,
      ((induce_isLink_iff G S ⟨e, hmem⟩ u v).mpr ((Multigraph.isLink_iff _).mpr he)).ends_eq⟩

/-- Vertex-degree `vdeg_G(v)`: number of distinct vertices adjacent to `v` in `G`. -/
noncomputable def vdeg (G : Multigraph V E) (v : V) : ℕ :=
  (G.toSimpleGraph.neighborSet v).ncard

/-- Definitional equation for `vdeg`. -/
theorem vdeg_eq (G : Multigraph V E) (v : V) :
    vdeg G v = (G.toSimpleGraph.neighborSet v).ncard := by rfl

/-- Edge-degree `edeg_G(v)`: number of edges of `G` incident to `v`. -/
noncomputable def edeg (G : Multigraph V E) (v : V) : ℕ :=
  {e : E | G.Inc e v}.ncard

/-- Definitional equation for `edeg`. -/
theorem edeg_eq (G : Multigraph V E) (v : V) :
    edeg G v = {e : E | G.Inc e v}.ncard := by rfl

/-- Maximum vertex-degree `Δ_v(G)` of a finite multigraph (`0` on an empty vertex set). -/
noncomputable def maxVdeg [Finite V] (G : Multigraph V E) : ℕ := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  exact Finset.univ.sup (vdeg G)

/-- Maximum edge-degree `Δ_e(G)` of a finite multigraph (`0` on an empty vertex set). -/
noncomputable def maxEdeg [Finite V] (G : Multigraph V E) : ℕ := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  exact Finset.univ.sup (edeg G)

/-- Edge cut `E_G(S)`: set of edges with one endpoint in `S` and the other outside `S`. -/
def edgeCut (G : Multigraph V E) (S : Set V) : Set E :=
  {e : E | ∃ u ∈ S, ∃ v ∉ S, G.IsLink e u v}

/-- Vertex boundary `N_G(S)`: set of vertices outside `S` adjacent to at least one vertex in
`S`. -/
def vertexBoundary (G : Multigraph V E) (S : Set V) : Set V :=
  {v : V | v ∉ S ∧ ∃ u ∈ S, G.Adj u v}

/-- Membership characterization for `edgeCut`. -/
theorem mem_edgeCut_iff {G : Multigraph V E} {S : Set V} {e : E} :
    e ∈ edgeCut G S ↔ ∃ u ∈ S, ∃ v ∉ S, G.IsLink e u v := Iff.rfl

/-- Membership characterization for `vertexBoundary`. -/
theorem mem_vertexBoundary_iff {G : Multigraph V E} {S : Set V} {v : V} :
    v ∈ vertexBoundary G S ↔ v ∉ S ∧ ∃ u ∈ S, G.Adj u v := Iff.rfl

/-- `edgeCut G ∅ = ∅`. -/
@[simp]
theorem edgeCut_empty (G : Multigraph V E) : edgeCut G ∅ = ∅ := by
  ext e; simp [edgeCut]

/-- `edgeCut G Set.univ = ∅`. -/
@[simp]
theorem edgeCut_univ (G : Multigraph V E) : edgeCut G Set.univ = ∅ := by
  ext e; simp [edgeCut]

/-- `edgeCut G Sᶜ = edgeCut G S`. -/
theorem edgeCut_compl (G : Multigraph V E) (S : Set V) : edgeCut G Sᶜ = edgeCut G S := by
  ext e
  simp only [mem_edgeCut_iff, Set.mem_compl_iff, not_not]
  constructor
  · rintro ⟨u, hu, v, hv, h⟩; exact ⟨v, hv, u, hu, h.symm⟩
  · rintro ⟨u, hu, v, hv, h⟩; exact ⟨v, hv, u, hu, h.symm⟩

/-- `edgeCut G {v}` equals `{e | G.Inc e v}` for a loopless multigraph. -/
theorem edgeCut_singleton_eq_inc {G : Multigraph V E} (hG : G.IsLoopless) (v : V) :
    edgeCut G {v} = {e : E | G.Inc e v} := by
  ext e
  simp only [mem_edgeCut_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨u, rfl, w, _, h⟩
    exact (G.inc_iff).mpr h.left_mem
  · intro he
    rcases G.inc_iff_exists_isLink.mp he with ⟨w, hw⟩
    exact ⟨v, rfl, w, (hG.ne_of_isLink hw).symm, hw⟩

/-- `(edgeCut G {v}).ncard = edeg G v` for a loopless multigraph. -/
theorem ncard_edgeCut_singleton {G : Multigraph V E} (hG : G.IsLoopless) (v : V) :
    (edgeCut G {v}).ncard = edeg G v := by
  rw [edgeCut_singleton_eq_inc hG v, edeg]

/-- `vertexBoundary G ∅ = ∅`. -/
@[simp]
theorem vertexBoundary_empty (G : Multigraph V E) : vertexBoundary G ∅ = ∅ := by
  ext v; simp [vertexBoundary]

/-- `vertexBoundary G Set.univ = ∅`. -/
@[simp]
theorem vertexBoundary_univ (G : Multigraph V E) : vertexBoundary G Set.univ = ∅ := by
  ext v; simp [vertexBoundary]

/-- For a finite loopless multigraph, `edeg G v = G.vertexDegree v`. -/
theorem edeg_eq_vertexDegree [Fintype E] {G : Multigraph V E} (hG : G.IsLoopless) (v : V) :
    edeg G v = G.vertexDegree v := by
  classical
  have hG' := (Multigraph.isLoopless_iff G).mp hG
  rw [edeg, G.vertexDegree_eq_card_nonloop_add_two_mul_card_loop v]
  have hloop : (Finset.univ.filter (fun e : E ↦ G.ends e = s(v, v))).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro e _ h
    exact hG' e ((Multigraph.isLoop_iff_isDiag G).mp
      (G.isLoop_of_isLink_self ((G.isLink_iff).mpr h)))
  rw [hloop, mul_zero, add_zero]
  have heq : {e : E | G.Inc e v} =
      ↑(Finset.univ.filter (fun e : E ↦ v ∈ G.ends e ∧ G.ends e ≠ s(v, v))) := by
    ext e
    simp only [Set.mem_ofPred_eq, Multigraph.inc_iff, Finset.mem_coe, Finset.mem_filter,
      Finset.mem_univ, true_and]
    exact ⟨fun hv ↦ ⟨hv, fun h ↦
      hG' e ((Multigraph.isLoop_iff_isDiag G).mp (G.isLoop_of_isLink_self ((G.isLink_iff).mpr h)))⟩,
      And.left⟩
  rw [heq, Set.ncard_coe_finset]

/-- Vertex-degree never exceeds edge-degree. -/
theorem vdeg_le_edeg [Finite E] (G : Multigraph V E) (v : V) : vdeg G v ≤ edeg G v := by
  classical
  rw [vdeg, edeg]
  by_cases hne : (G.toSimpleGraph.neighborSet v).Nonempty
  · have hchoice : ∀ u ∈ G.toSimpleGraph.neighborSet v,
        ∃ e ∈ {e : E | G.Inc e v}, G.IsLink e v u := by
      intro u hu
      rw [SimpleGraph.mem_neighborSet, Multigraph.toSimpleGraph_adj, Multigraph.adj_iff] at hu
      rcases hu.2 with ⟨e, he⟩
      have hlink : G.IsLink e v u := (G.isLink_iff).mpr he
      exact ⟨e, (G.inc_iff).mpr hlink.left_mem, hlink⟩
    choose f hf_mem hf_link using hchoice
    obtain ⟨u₀, hu₀⟩ := hne
    refine Set.ncard_le_ncard_of_injOn
      (fun u ↦ if h : u ∈ G.toSimpleGraph.neighborSet v then f u h else f u₀ hu₀)
      ?_ ?_ (Set.toFinite _)
    · intro u hu; simp only [hu, ↓reduceDIte]; exact hf_mem u hu
    · intro u₁ hu₁ u₂ hu₂ heq
      simp only [hu₁, hu₂, ↓reduceDIte] at heq
      have h1 : G.ends (f u₁ hu₁) = s(v, u₁) := (hf_link u₁ hu₁).ends_eq
      have h2 : G.ends (f u₂ hu₂) = s(v, u₂) := (hf_link u₂ hu₂).ends_eq
      rw [heq] at h1
      exact Sym2.congr_right.mp (h1.symm.trans h2)
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Set.ncard_empty]
    exact Nat.zero_le _

/-- Every vertex has `vdeg G v ≤ maxVdeg G`. -/
theorem vdeg_le_maxVdeg [Finite V] (G : Multigraph V E) (v : V) : vdeg G v ≤ maxVdeg G := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  change vdeg G v ≤ Finset.univ.sup (vdeg G)
  exact Finset.le_sup (f := vdeg G) (Finset.mem_univ v)

/-- Every vertex has `edeg G v ≤ maxEdeg G`. -/
theorem edeg_le_maxEdeg [Finite V] (G : Multigraph V E) (v : V) : edeg G v ≤ maxEdeg G := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  change edeg G v ≤ Finset.univ.sup (edeg G)
  exact Finset.le_sup (f := edeg G) (Finset.mem_univ v)

/-- `maxEdeg G ≤ k ↔ ∀ v, edeg G v ≤ k`. -/
theorem maxEdeg_le_iff [Finite V] (G : Multigraph V E) {k : ℕ} :
    maxEdeg G ≤ k ↔ ∀ v : V, edeg G v ≤ k := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  change Finset.univ.sup (edeg G) ≤ k ↔ ∀ v : V, edeg G v ≤ k
  simp [Finset.sup_le_iff]

/-- `maxVdeg G ≤ k ↔ ∀ v, vdeg G v ≤ k`. -/
theorem maxVdeg_le_iff [Finite V] (G : Multigraph V E) {k : ℕ} :
    maxVdeg G ≤ k ↔ ∀ v : V, vdeg G v ≤ k := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  change Finset.univ.sup (vdeg G) ≤ k ↔ ∀ v : V, vdeg G v ≤ k
  simp [Finset.sup_le_iff]

/-- `vertexBoundary G S` has cardinality at most `(edgeCut G S).ncard`. -/
theorem ncard_vertexBoundary_le_ncard_edgeCut [Finite E] (G : Multigraph V E) (S : Set V) :
    (vertexBoundary G S).ncard ≤ (edgeCut G S).ncard := by
  classical
  have hchoice : ∀ v ∈ vertexBoundary G S, ∃ e ∈ edgeCut G S, v ∈ G.ends e := by
    intro v hv
    rcases hv with ⟨hvS, u, huS, hadj⟩
    rcases (G.adj_iff).mp hadj with ⟨_, e, he⟩
    have hlink : G.IsLink e u v := (G.isLink_iff).mpr he
    exact ⟨e, ⟨u, huS, v, hvS, hlink⟩, hlink.right_mem⟩
  choose f hf_mem hf_inc using hchoice
  by_cases hne : (vertexBoundary G S).Nonempty
  · obtain ⟨v₀, hv₀⟩ := hne
    refine Set.ncard_le_ncard_of_injOn
      (fun v ↦ if h : v ∈ vertexBoundary G S then f v h else f v₀ hv₀) ?_ ?_ (Set.toFinite _)
    · intro v hv; simp only [hv, ↓reduceDIte]; exact hf_mem v hv
    · intro v₁ hv₁ v₂ hv₂ heq
      simp only [hv₁, hv₂, ↓reduceDIte] at heq
      obtain ⟨u, huS, w, hwS, hlink⟩ := hf_mem v₂ hv₂
      have h1 : v₁ ∈ G.ends (f v₂ hv₂) := heq ▸ hf_inc v₁ hv₁
      have h2 : v₂ ∈ G.ends (f v₂ hv₂) := hf_inc v₂ hv₂
      rw [hlink.ends_eq, Sym2.mem_iff] at h1 h2
      rcases h1 with rfl | rfl
      · exact (hv₁.1 huS).elim
      · rcases h2 with rfl | rfl
        · exact (hv₂.1 huS).elim
        · rfl
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Set.ncard_empty]
    exact Nat.zero_le _

/-- Cut-edge cardinality is bounded by `S.ncard * maxEdeg G`. -/
theorem ncard_edgeCut_le_ncard_mul_maxEdeg [Finite V] [Finite E] (G : Multigraph V E) (S : Set V) :
    (edgeCut G S).ncard ≤ S.ncard * maxEdeg G := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let _ : Fintype E := Fintype.ofFinite E
  let Sf : Finset V := S.toFinset
  have hcov : (edgeCut G S).toFinset ⊆
      Sf.biUnion fun u ↦ Finset.univ.filter (fun e : E ↦ G.Inc e u) := by
    intro e he
    rw [Set.mem_toFinset, mem_edgeCut_iff] at he
    rcases he with ⟨u, huS, _, _, hlink⟩
    exact Finset.mem_biUnion.mpr ⟨u, Set.mem_toFinset.mpr huS,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (G.inc_iff).mpr hlink.left_mem⟩⟩
  calc (edgeCut G S).ncard
      = (edgeCut G S).toFinset.card := Set.ncard_eq_toFinset_card' _
    _ ≤ (Sf.biUnion fun u ↦ Finset.univ.filter (fun e : E ↦ G.Inc e u)).card :=
        Finset.card_le_card hcov
    _ ≤ ∑ u ∈ Sf, (Finset.univ.filter (fun e : E ↦ G.Inc e u)).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _u ∈ Sf, maxEdeg G := by
        refine Finset.sum_le_sum fun u _ ↦ ?_
        have hcard : (Finset.univ.filter (fun e : E ↦ G.Inc e u)).card = edeg G u := by
          rw [edeg, ← Set.ncard_coe_finset]
          congr 1; ext e; simp
        rw [hcard]
        exact edeg_le_maxEdeg G u
    _ = Sf.card * maxEdeg G := by simp
    _ = S.ncard * maxEdeg G := by rw [Set.ncard_eq_toFinset_card']

end MultigraphAPI

/-! ### 2. Linear Layouts and Layout Parameters (Section 1) -/

section LinearLayouts

variable {V : Type*} {E : Type*}

/-- Suffix `S_i = {L j | i ≤ j}` of a linear layout `L : Fin n ≃ V`. -/
def layoutSuffix {n : ℕ} (L : Fin n ≃ V) (i : Fin n) : Set V :=
  {v : V | i ≤ L.symm v}

/-- Membership characterization for `layoutSuffix`. -/
theorem mem_layoutSuffix_iff {n : ℕ} {L : Fin n ≃ V} {i : Fin n} {v : V} :
    v ∈ layoutSuffix L i ↔ i ≤ L.symm v := Iff.rfl

/-- `L i` lies in `layoutSuffix L i`. -/
theorem self_mem_layoutSuffix {n : ℕ} (L : Fin n ≃ V) (i : Fin n) : L i ∈ layoutSuffix L i := by
  simp [layoutSuffix]

/-- Connected component `C_G(S_i, L i)` of `G[S_i]` containing `L i`. -/
def layoutComp (G : Multigraph V E) {n : ℕ} (L : Fin n ≃ V) (i : Fin n) : Set V :=
  {v : V | ∃ hv : v ∈ layoutSuffix L i,
    (G.toSimpleGraph.induce (layoutSuffix L i)).Reachable
      ⟨L i, self_mem_layoutSuffix L i⟩ ⟨v, hv⟩}

/-- Membership characterization for `layoutComp`. -/
theorem mem_layoutComp_iff {G : Multigraph V E} {n : ℕ} {L : Fin n ≃ V} {i : Fin n} {v : V} :
    v ∈ layoutComp G L i ↔ ∃ hv : v ∈ layoutSuffix L i,
      (G.toSimpleGraph.induce (layoutSuffix L i)).Reachable
        ⟨L i, self_mem_layoutSuffix L i⟩ ⟨v, hv⟩ := Iff.rfl

/-- `L i` lies in `layoutComp G L i`. -/
theorem self_mem_layoutComp (G : Multigraph V E) {n : ℕ} (L : Fin n ≃ V) (i : Fin n) :
    L i ∈ layoutComp G L i :=
  ⟨self_mem_layoutSuffix L i, Reachable.refl _⟩

/-- `layoutComp G L i ⊆ layoutSuffix L i`. -/
theorem layoutComp_subset_layoutSuffix (G : Multigraph V E) {n : ℕ} (L : Fin n ≃ V) (i : Fin n) :
    layoutComp G L i ⊆ layoutSuffix L i := fun _ hv ↦ hv.1

/-- Every edge leaving `layoutComp G L i` has its outside endpoint strictly before `i` in `L`. -/
theorem lt_of_adj_layoutComp (G : Multigraph V E) {n : ℕ} (L : Fin n ≃ V) (i : Fin n)
    {u v : V} (hu : u ∈ layoutComp G L i) (hv : v ∉ layoutComp G L i) (hadj : G.Adj u v) :
    L.symm v < i := by
  by_contra hnot
  have hvS : v ∈ layoutSuffix L i := not_lt.mp hnot
  rcases hu with ⟨huS, hreach⟩
  have hadjS : (G.toSimpleGraph.induce (layoutSuffix L i)).Adj ⟨u, huS⟩ ⟨v, hvS⟩ :=
    G.toSimpleGraph_adj.mpr hadj
  exact hv ⟨hvS, hreach.trans hadjS.reachable⟩

/-- `edgeCut G (layoutComp G L i) ⊆ edgeCut G (layoutSuffix L i)`. -/
theorem edgeCut_layoutComp_subset_layoutSuffix (G : Multigraph V E) {n : ℕ} (L : Fin n ≃ V)
    (i : Fin n) : edgeCut G (layoutComp G L i) ⊆ edgeCut G (layoutSuffix L i) := by
  intro e he
  rcases he with ⟨u, hu, v, hv, hlink⟩
  by_cases huv : u = v
  · subst huv; exact (hv hu).elim
  · have hadj : G.Adj u v := (G.adj_iff).mpr ⟨huv, e, hlink.ends_eq⟩
    have hlt := lt_of_adj_layoutComp G L i hu hv hadj
    exact ⟨u, hu.1, v, not_le.mpr hlt, hlink⟩

/-- `vertexBoundary G (layoutComp G L i) ⊆ vertexBoundary G (layoutSuffix L i)`. -/
theorem vertexBoundary_layoutComp_subset_layoutSuffix (G : Multigraph V E) {n : ℕ} (L : Fin n ≃ V)
    (i : Fin n) : vertexBoundary G (layoutComp G L i) ⊆ vertexBoundary G (layoutSuffix L i) := by
  intro v hv
  rcases hv with ⟨hvC, u, huC, hadj⟩
  have hlt := lt_of_adj_layoutComp G L i huC hvC hadj
  exact ⟨not_le.mpr hlt, u, huC.1, hadj⟩

/-- Layout cost `δ^v(i) = |N_G(S_i)|` (pathwidth). -/
noncomputable def deltaV (G : Multigraph V E) {n : ℕ} (L : Fin n ≃ V) (i : Fin n) : ℕ :=
  (vertexBoundary G (layoutSuffix L i)).ncard

/-- Layout cost `δ^{vc}(i) = |N_G(C_G(S_i, x_i))|` (treewidth). -/
noncomputable def deltaVC (G : Multigraph V E) {n : ℕ} (L : Fin n ≃ V) (i : Fin n) : ℕ :=
  (vertexBoundary G (layoutComp G L i)).ncard

/-- Layout cost `δ^e(i) = |E_G(S_i)|` (cutwidth). -/
noncomputable def deltaE (G : Multigraph V E) {n : ℕ} (L : Fin n ≃ V) (i : Fin n) : ℕ :=
  (edgeCut G (layoutSuffix L i)).ncard

/-- Layout cost `δ^{ec}(i) = |E_G(C_G(S_i, x_i))|` (edge-treewidth). -/
noncomputable def deltaEC (G : Multigraph V E) {n : ℕ} (L : Fin n ≃ V) (i : Fin n) : ℕ :=
  (edgeCut G (layoutComp G L i)).ncard

/-- `deltaV` equals the cardinality of the vertex boundary of the suffix. -/
theorem deltaV_eq (G : Multigraph V E) {n : ℕ} (L : Fin n ≃ V) (i : Fin n) :
    deltaV G L i = (vertexBoundary G (layoutSuffix L i)).ncard := by rfl

/-- `deltaVC` equals the cardinality of the vertex boundary of the suffix component. -/
theorem deltaVC_eq (G : Multigraph V E) {n : ℕ} (L : Fin n ≃ V) (i : Fin n) :
    deltaVC G L i = (vertexBoundary G (layoutComp G L i)).ncard := by rfl

/-- `deltaE` equals the cardinality of the edge cut of the suffix. -/
theorem deltaE_eq (G : Multigraph V E) {n : ℕ} (L : Fin n ≃ V) (i : Fin n) :
    deltaE G L i = (edgeCut G (layoutSuffix L i)).ncard := by rfl

/-- `deltaEC` equals the cardinality of the edge cut of the suffix component. -/
theorem deltaEC_eq (G : Multigraph V E) {n : ℕ} (L : Fin n ≃ V) (i : Fin n) :
    deltaEC G L i = (edgeCut G (layoutComp G L i)).ncard := by rfl

/-- Maximum of a cost function over `Fin n` (`0` when `n = 0`). -/
@[expose] def layoutCost {n : ℕ} (cost : Fin n → ℕ) : ℕ :=
  Finset.univ.sup cost

/-- `layoutCost cost ≤ k ↔ ∀ i, cost i ≤ k`. -/
theorem layoutCost_le_iff {n : ℕ} {cost : Fin n → ℕ} {k : ℕ} :
    layoutCost cost ≤ k ↔ ∀ i : Fin n, cost i ≤ k := by
  simp [layoutCost, Finset.sup_le_iff]

/-- Every index satisfies `cost i ≤ layoutCost cost`. -/
theorem le_layoutCost {n : ℕ} (cost : Fin n → ℕ) (i : Fin n) : cost i ≤ layoutCost cost :=
  Finset.le_sup (f := cost) (Finset.mem_univ i)

/-- Predicate `etw(G) ≤ k`: there exists a linear layout `L` of `G` with `max_i δ^{ec}(i) ≤ k`. -/
def HasEtwLe (G : Multigraph V E) (k : ℕ) : Prop :=
  ∃ (n : ℕ) (L : Fin n ≃ V), layoutCost (deltaEC G L) ≤ k

/-- Characterization of `HasEtwLe`. -/
theorem hasEtwLe_iff {G : Multigraph V E} {k : ℕ} :
    HasEtwLe G k ↔ ∃ (n : ℕ) (L : Fin n ≃ V), layoutCost (deltaEC G L) ≤ k := Iff.rfl

/-- Edge-treewidth `etw(G) = p_{δ^{ec}}(G)`. -/
noncomputable def etw (G : Multigraph V E) : ℕ :=
  sInf {k : ℕ | HasEtwLe G k}

/-- Predicate `p_{δ^{vc}}(G) ≤ k` (layout treewidth). -/
def HasTwLayoutLe (G : Multigraph V E) (k : ℕ) : Prop :=
  ∃ (n : ℕ) (L : Fin n ≃ V), layoutCost (deltaVC G L) ≤ k

/-- Characterization of `HasTwLayoutLe`. -/
theorem hasTwLayoutLe_iff {G : Multigraph V E} {k : ℕ} :
    HasTwLayoutLe G k ↔ ∃ (n : ℕ) (L : Fin n ≃ V), layoutCost (deltaVC G L) ≤ k := Iff.rfl

/-- Layout treewidth `p_{δ^{vc}}(G)`. -/
noncomputable def twLayout (G : Multigraph V E) : ℕ :=
  sInf {k : ℕ | HasTwLayoutLe G k}

/-- Predicate `p_{δ^v}(G) ≤ k` (layout pathwidth). -/
def HasPwLayoutLe (G : Multigraph V E) (k : ℕ) : Prop :=
  ∃ (n : ℕ) (L : Fin n ≃ V), layoutCost (deltaV G L) ≤ k

/-- Characterization of `HasPwLayoutLe`. -/
theorem hasPwLayoutLe_iff {G : Multigraph V E} {k : ℕ} :
    HasPwLayoutLe G k ↔ ∃ (n : ℕ) (L : Fin n ≃ V), layoutCost (deltaV G L) ≤ k := Iff.rfl

/-- Layout pathwidth `p_{δ^v}(G)`. -/
noncomputable def pwLayout (G : Multigraph V E) : ℕ :=
  sInf {k : ℕ | HasPwLayoutLe G k}

/-- Predicate `p_{δ^e}(G) ≤ k` (layout cutwidth). -/
def HasCwLayoutLe (G : Multigraph V E) (k : ℕ) : Prop :=
  ∃ (n : ℕ) (L : Fin n ≃ V), layoutCost (deltaE G L) ≤ k

/-- Characterization of `HasCwLayoutLe`. -/
theorem hasCwLayoutLe_iff {G : Multigraph V E} {k : ℕ} :
    HasCwLayoutLe G k ↔ ∃ (n : ℕ) (L : Fin n ≃ V), layoutCost (deltaE G L) ≤ k := Iff.rfl

/-- Layout cutwidth `p_{δ^e}(G)`. -/
noncomputable def cwLayout (G : Multigraph V E) : ℕ :=
  sInf {k : ℕ | HasCwLayoutLe G k}

/-- Rooted edge-treewidth predicate `etw(G, u) ≤ k`: there is a linear layout starting at `u`
with edge-treewidth cost at most `k`. -/
def HasRootedEtwLe (G : Multigraph V E) (u : V) (k : ℕ) : Prop :=
  ∃ (n : ℕ) (hn : 0 < n) (L : Fin n ≃ V), L ⟨0, hn⟩ = u ∧ layoutCost (deltaEC G L) ≤ k

/-- Characterization of `HasRootedEtwLe`. -/
theorem hasRootedEtwLe_iff {G : Multigraph V E} {u : V} {k : ℕ} :
    HasRootedEtwLe G u k ↔
      ∃ (n : ℕ) (hn : 0 < n) (L : Fin n ≃ V), L ⟨0, hn⟩ = u ∧ layoutCost (deltaEC G L) ≤ k :=
  Iff.rfl

/-- Rooted edge-treewidth `etw(G, u)` (minimum cost over layouts starting at `u`). -/
noncomputable def rootedEtw (G : Multigraph V E) (u : V) : ℕ :=
  sInf {k : ℕ | HasRootedEtwLe G u k}

/-- Every finite multigraph has finite edge-treewidth (`≤ Nat.card E`). -/
theorem hasEtwLe_natCard_edges [Finite V] [Finite E] (G : Multigraph V E) :
    HasEtwLe G (Nat.card E) := by
  classical
  let e : V ≃ Fin (Nat.card V) := Finite.equivFin V
  refine ⟨Nat.card V, e.symm, layoutCost_le_iff.mpr fun i ↦ ?_⟩
  rw [deltaEC]
  simpa [Set.ncard_univ] using Set.ncard_le_ncard (Set.subset_univ (edgeCut G _)) (Set.toFinite _)

/-- `HasEtwLe` is monotone in `k`. -/
theorem HasEtwLe.mono {G : Multigraph V E} {k₁ k₂ : ℕ} (h : HasEtwLe G k₁) (hle : k₁ ≤ k₂) :
    HasEtwLe G k₂ := by
  rcases h with ⟨n, L, hL⟩
  exact ⟨n, L, hL.trans hle⟩

/-- `etw G` is attained for every finite multigraph. -/
theorem hasEtwLe_etw [Finite V] [Finite E] (G : Multigraph V E) : HasEtwLe G (etw G) :=
  Nat.sInf_mem (s := {k : ℕ | HasEtwLe G k}) ⟨Nat.card E, hasEtwLe_natCard_edges G⟩

/-- Characterization `etw G ≤ k ↔ HasEtwLe G k` on finite multigraphs. -/
theorem etw_le_iff [Finite V] [Finite E] (G : Multigraph V E) {k : ℕ} :
    etw G ≤ k ↔ HasEtwLe G k :=
  ⟨fun h ↦ (hasEtwLe_etw G).mono h, fun h ↦ Nat.sInf_le h⟩

/-- Every finite multigraph with vertex `u` has finite `rootedEtw G u`. -/
theorem hasRootedEtwLe_natCard_edges [Finite V] [Finite E] (G : Multigraph V E) (u : V) :
    HasRootedEtwLe G u (Nat.card E) := by
  classical
  have : Nonempty V := ⟨u⟩
  let e : V ≃ Fin (Nat.card V) := Finite.equivFin V
  have hn : 0 < Nat.card V := Nat.card_pos
  let σ : Equiv.Perm (Fin (Nat.card V)) := Equiv.swap ⟨0, hn⟩ (e u)
  let L : Fin (Nat.card V) ≃ V := σ.trans e.symm
  refine ⟨Nat.card V, hn, L, by simp [L, σ], layoutCost_le_iff.mpr fun i ↦ ?_⟩
  rw [deltaEC]
  simpa [Set.ncard_univ] using Set.ncard_le_ncard (Set.subset_univ (edgeCut G _)) (Set.toFinite _)

/-- `HasRootedEtwLe` is monotone in `k`. -/
theorem HasRootedEtwLe.mono {G : Multigraph V E} {u : V} {k₁ k₂ : ℕ}
    (h : HasRootedEtwLe G u k₁) (hle : k₁ ≤ k₂) : HasRootedEtwLe G u k₂ := by
  rcases h with ⟨n, hn, L, h0, hL⟩
  exact ⟨n, hn, L, h0, hL.trans hle⟩

/-- `rootedEtw G u` is attained for every finite multigraph. -/
theorem hasRootedEtwLe_rootedEtw [Finite V] [Finite E] (G : Multigraph V E) (u : V) :
    HasRootedEtwLe G u (rootedEtw G u) :=
  Nat.sInf_mem (s := {k : ℕ | HasRootedEtwLe G u k}) ⟨Nat.card E, hasRootedEtwLe_natCard_edges G u⟩

/-- Characterization `rootedEtw G u ≤ k ↔ HasRootedEtwLe G u k`. -/
theorem rootedEtw_le_iff [Finite V] [Finite E] (G : Multigraph V E) (u : V) {k : ℕ} :
    rootedEtw G u ≤ k ↔ HasRootedEtwLe G u k :=
  ⟨fun h ↦ (hasRootedEtwLe_rootedEtw G u).mono h, fun h ↦ Nat.sInf_le h⟩

/-- Unrooted edge-treewidth is at most rooted edge-treewidth at any vertex `u`. -/
theorem etw_le_rootedEtw [Finite V] [Finite E] (G : Multigraph V E) (u : V) :
    etw G ≤ rootedEtw G u := by
  rw [etw_le_iff]
  rcases hasRootedEtwLe_rootedEtw G u with ⟨n, _, L, _, hL⟩
  exact ⟨n, L, hL⟩

/-- `HasTwLayoutLe` is attained at `twLayout G`. -/
theorem hasTwLayoutLe_twLayout [Finite V] (G : Multigraph V E) : HasTwLayoutLe G (twLayout G) := by
  classical
  have hne : ({k : ℕ | HasTwLayoutLe G k}).Nonempty := by
    refine ⟨Nat.card V, Nat.card V, (Finite.equivFin V).symm, layoutCost_le_iff.mpr fun i ↦ ?_⟩
    rw [deltaVC]
    simpa [Set.ncard_univ] using
      Set.ncard_le_ncard (Set.subset_univ (vertexBoundary G _)) (Set.toFinite _)
  exact Nat.sInf_mem hne

/-- Characterization `twLayout G ≤ k ↔ HasTwLayoutLe G k`. -/
theorem twLayout_le_iff [Finite V] (G : Multigraph V E) {k : ℕ} :
    twLayout G ≤ k ↔ HasTwLayoutLe G k :=
  ⟨fun h ↦ by
      rcases hasTwLayoutLe_twLayout G with ⟨n, L, hL⟩
      exact ⟨n, L, hL.trans h⟩,
   fun h ↦ Nat.sInf_le h⟩

/-- `HasCwLayoutLe` is attained at `cwLayout G`. -/
theorem hasCwLayoutLe_cwLayout [Finite V] [Finite E] (G : Multigraph V E) :
    HasCwLayoutLe G (cwLayout G) := by
  classical
  have hne : ({k : ℕ | HasCwLayoutLe G k}).Nonempty := by
    refine ⟨Nat.card E, Nat.card V, (Finite.equivFin V).symm, layoutCost_le_iff.mpr fun i ↦ ?_⟩
    rw [deltaE]
    simpa [Set.ncard_univ] using Set.ncard_le_ncard (Set.subset_univ (edgeCut G _)) (Set.toFinite _)
  exact Nat.sInf_mem hne

/-- Characterization `cwLayout G ≤ k ↔ HasCwLayoutLe G k`. -/
theorem cwLayout_le_iff [Finite V] [Finite E] (G : Multigraph V E) {k : ℕ} :
    cwLayout G ≤ k ↔ HasCwLayoutLe G k :=
  ⟨fun h ↦ by
      rcases hasCwLayoutLe_cwLayout G with ⟨n, L, hL⟩
      exact ⟨n, L, hL.trans h⟩,
   fun h ↦ Nat.sInf_le h⟩

/-- `HasPwLayoutLe` is attained at `pwLayout G`. -/
theorem hasPwLayoutLe_pwLayout [Finite V] (G : Multigraph V E) : HasPwLayoutLe G (pwLayout G) := by
  classical
  have hne : ({k : ℕ | HasPwLayoutLe G k}).Nonempty := by
    refine ⟨Nat.card V, Nat.card V, (Finite.equivFin V).symm, layoutCost_le_iff.mpr fun i ↦ ?_⟩
    rw [deltaV]
    simpa [Set.ncard_univ] using
      Set.ncard_le_ncard (Set.subset_univ (vertexBoundary G _)) (Set.toFinite _)
  exact Nat.sInf_mem hne

/-- Characterization `pwLayout G ≤ k ↔ HasPwLayoutLe G k`. -/
theorem pwLayout_le_iff [Finite V] (G : Multigraph V E) {k : ℕ} :
    pwLayout G ≤ k ↔ HasPwLayoutLe G k :=
  ⟨fun h ↦ by
      rcases hasPwLayoutLe_pwLayout G with ⟨n, L, hL⟩
      exact ⟨n, L, hL.trans h⟩,
   fun h ↦ Nat.sInf_le h⟩

/-- Layout treewidth never exceeds edge-treewidth (`p_{δ^{vc}}(G) ≤ etw(G)`). -/
theorem twLayout_le_etw [Finite V] [Finite E] (G : Multigraph V E) :
    twLayout G ≤ etw G := by
  rw [twLayout_le_iff]
  rcases hasEtwLe_etw G with ⟨n, L, hL⟩
  refine ⟨n, L, layoutCost_le_iff.mpr fun i ↦ ?_⟩
  exact (ncard_vertexBoundary_le_ncard_edgeCut G (layoutComp G L i)).trans
    ((le_layoutCost (deltaEC G L) i).trans hL)

/-- Edge-treewidth never exceeds cutwidth (`etw(G) ≤ cw(G)`). -/
theorem etw_le_cwLayout [Finite V] [Finite E] (G : Multigraph V E) :
    etw G ≤ cwLayout G := by
  rw [etw_le_iff]
  rcases hasCwLayoutLe_cwLayout G with ⟨n, L, hL⟩
  refine ⟨n, L, layoutCost_le_iff.mpr fun i ↦ ?_⟩
  exact (Set.ncard_le_ncard (edgeCut_layoutComp_subset_layoutSuffix G L i) (Set.toFinite _)).trans
    ((le_layoutCost (deltaE G L) i).trans hL)

/-- Layout treewidth never exceeds layout pathwidth (`p_{δ^{vc}}(G) ≤ p_{δ^v}(G)`). -/
theorem twLayout_le_pwLayout [Finite V] (G : Multigraph V E) :
    twLayout G ≤ pwLayout G := by
  rw [twLayout_le_iff]
  rcases hasPwLayoutLe_pwLayout G with ⟨n, L, hL⟩
  refine ⟨n, L, layoutCost_le_iff.mpr fun i ↦ ?_⟩
  exact (Set.ncard_le_ncard (vertexBoundary_layoutComp_subset_layoutSuffix G L i)
    (Set.toFinite _)).trans ((le_layoutCost (deltaV G L) i).trans hL)

/-- Layout pathwidth never exceeds cutwidth (`p_{δ^v}(G) ≤ cw(G)`). -/
theorem pwLayout_le_cwLayout [Finite V] [Finite E] (G : Multigraph V E) :
    pwLayout G ≤ cwLayout G := by
  rw [pwLayout_le_iff]
  rcases hasCwLayoutLe_cwLayout G with ⟨n, L, hL⟩
  refine ⟨n, L, layoutCost_le_iff.mpr fun i ↦ ?_⟩
  exact (ncard_vertexBoundary_le_ncard_edgeCut G (layoutSuffix L i)).trans
    ((le_layoutCost (deltaE G L) i).trans hL)

end LinearLayouts

/-! ### 3. Tree Layouts (Section 2, Definition 1) -/

section TreeLayouts

variable {V : Type*} {E : Type*} {I : Type*}

/-- Ancestor relation in a rooted tree `(T, r)`: `a` is an ancestor of `b` iff every simple path
from `r` to `b` passes through `a`. -/
def IsTreeAncestor (T : SimpleGraph I) (r a b : I) : Prop :=
  ∀ p : T.Walk r b, p.IsPath → a ∈ p.support

/-- Characterization of `IsTreeAncestor`. -/
theorem isTreeAncestor_iff {T : SimpleGraph I} {r a b : I} :
    IsTreeAncestor T r a b ↔ ∀ p : T.Walk r b, p.IsPath → a ∈ p.support := Iff.rfl

/-- Every vertex is an ancestor of itself. -/
theorem isTreeAncestor_refl (T : SimpleGraph I) (r a : I) : IsTreeAncestor T r a a :=
  fun p _ ↦ p.end_mem_support

/-- The root is an ancestor of every vertex. -/
theorem isTreeAncestor_root (T : SimpleGraph I) (r b : I) : IsTreeAncestor T r r b :=
  fun p _ ↦ p.start_mem_support

/-- `IsTreeAncestor` is transitive in a tree. -/
theorem isTreeAncestor_trans {T : SimpleGraph I} (_hT : T.IsTree) {r a b c : I}
    (hab : IsTreeAncestor T r a b) (hbc : IsTreeAncestor T r b c) :
    IsTreeAncestor T r a c := by
  classical
  intro p hp
  have hb : b ∈ p.support := hbc p hp
  have hp1 : (p.takeUntil b hb).IsPath := hp.takeUntil hb
  exact Walk.support_takeUntil_subset_support p hb (hab (p.takeUntil b hb) hp1)

/-- `IsTreeAncestor` is antisymmetric in a tree. -/
theorem isTreeAncestor_antisymm {T : SimpleGraph I} (hT : T.IsTree) {r a b : I}
    (hab : IsTreeAncestor T r a b) (hba : IsTreeAncestor T r b a) : a = b := by
  classical
  obtain ⟨p, hp, huniq⟩ := hT.existsUnique_path r b
  have ha : a ∈ p.support := hab p hp
  have h1 : (p.takeUntil a ha).IsPath := hp.takeUntil ha
  have hb : b ∈ (p.takeUntil a ha).support := hba (p.takeUntil a ha) h1
  have h2 : ((p.takeUntil a ha).takeUntil b hb).IsPath := h1.takeUntil hb
  have heq : (p.takeUntil a ha).takeUntil b hb = p := huniq _ h2
  have hlen2 : p.length ≤ (p.takeUntil a ha).length := by
    have hle := Walk.length_takeUntil_le_length (p.takeUntil a ha) hb
    rwa [heq] at hle
  have hdrop : (p.dropUntil a ha).length = 0 := by
    have hspec := Walk.take_spec p ha
    have hl := congrArg Walk.length hspec
    rw [Walk.length_append] at hl
    omega
  exact Walk.eq_of_length_eq_zero hdrop

/-- Two ancestors of the same vertex `c` in a tree are comparable. -/
theorem isTreeAncestor_total_of_le {T : SimpleGraph I} (hT : T.IsTree) {r a b c : I}
    (hac : IsTreeAncestor T r a c) (hbc : IsTreeAncestor T r b c) :
    IsTreeAncestor T r a b ∨ IsTreeAncestor T r b a := by
  classical
  obtain ⟨p, hp, _⟩ := hT.existsUnique_path r c
  have ha : a ∈ p.support := hac p hp
  have hb : b ∈ p.support := hbc p hp
  by_cases hba : b ∈ (p.takeUntil a ha).support
  · right
    intro q hq
    have heq : q = p.takeUntil a ha :=
      (hT.existsUnique_path r a).unique hq (hp.takeUntil ha)
    exact heq ▸ hba
  · left
    intro q hq
    have heq : q = p.takeUntil b hb :=
      (hT.existsUnique_path r b).unique hq (hp.takeUntil hb)
    rw [heq]
    have hspec := Walk.take_spec p hb
    have ha_app : a ∈ (p.takeUntil b hb).support ∨ a ∈ (p.dropUntil b hb).support := by
      have hmem : a ∈ ((p.takeUntil b hb).append (p.dropUntil b hb)).support := by
        rwa [hspec]
      rw [Walk.support_append, List.mem_append] at hmem
      exact hmem.imp id (List.mem_of_mem_tail)
    rcases ha_app with h | h
    · exact h
    · exfalso
      have hb_in : b ∈ (p.takeUntil a ha).support := by
        have hq1 : (p.takeUntil b hb).append ((p.dropUntil b hb).takeUntil a h) =
            p.takeUntil a ha := by
          apply (hT.existsUnique_path r a).unique _ (hp.takeUntil ha)
          have hsub : ((p.takeUntil b hb).append ((p.dropUntil b hb).takeUntil a h)).append
              ((p.dropUntil b hb).dropUntil a h) = p := by
            rw [← Walk.append_assoc, Walk.take_spec, Walk.take_spec]
          exact Walk.IsPath.of_append_left (hsub.symm ▸ hp)
        rw [← hq1, Walk.support_append, List.mem_append]
        exact Or.inl (Walk.end_mem_support _)
      exact hba hb_in

/-- A tree layout `(T, r, τ)` of a multigraph `G` (Definition 1): `T` is a tree rooted at `r`,
`τ : V → I` is injective, and adjacent vertices of `G` have comparable images in `(T, r)`. -/
structure IsTreeLayout (G : Multigraph V E) (T : SimpleGraph I) (r : I) (τ : V → I) : Prop where
  /-- `T` is a tree. -/
  isTree : T.IsTree
  /-- `τ` is injective. -/
  injective : Function.Injective τ
  /-- Adjacent vertices in `G` map to an ancestor–descendant pair in `(T, r)`. -/
  adj_comparable : ∀ ⦃u v : V⦄, G.Adj u v →
    IsTreeAncestor T r (τ u) (τ v) ∨ IsTreeAncestor T r (τ v) (τ u)

/-- Vertices of `G` mapped into the subtree rooted at `u` (`X_T(u)` in Definition 1). -/
def treeSubtreeVerts (T : SimpleGraph I) (r : I) (τ : V → I) (u : I) : Set V :=
  {v : V | IsTreeAncestor T r u (τ v)}

/-- Membership characterization for `treeSubtreeVerts`. -/
theorem mem_treeSubtreeVerts_iff {T : SimpleGraph I} {r : I} {τ : V → I} {u : I} {v : V} :
    v ∈ treeSubtreeVerts T r τ u ↔ IsTreeAncestor T r u (τ v) := Iff.rfl

/-- Edge cut size `λ^e(u) = |E_G(X_T(u))|` at node `u` of a tree layout. -/
noncomputable def lambdaE (G : Multigraph V E) (T : SimpleGraph I) (r : I) (τ : V → I) (u : I) :
    ℕ :=
  (edgeCut G (treeSubtreeVerts T r τ u)).ncard

/-- Definitional equation for `lambdaE`. -/
theorem lambdaE_eq (G : Multigraph V E) (T : SimpleGraph I) (r : I) (τ : V → I) (u : I) :
    lambdaE G T r τ u = (edgeCut G (treeSubtreeVerts T r τ u)).ncard := by rfl

/-- Vertex boundary size `λ^v(u) = |N_G(X_T(u))|` at node `u` of a tree layout. -/
noncomputable def lambdaV (G : Multigraph V E) (T : SimpleGraph I) (r : I) (τ : V → I) (u : I) :
    ℕ :=
  (vertexBoundary G (treeSubtreeVerts T r τ u)).ncard

/-- Definitional equation for `lambdaV`. -/
theorem lambdaV_eq (G : Multigraph V E) (T : SimpleGraph I) (r : I) (τ : V → I) (u : I) :
    lambdaV G T r τ u = (vertexBoundary G (treeSubtreeVerts T r τ u)).ncard := by rfl

/-- Predicate `p_{λ^e}(G) ≤ k`: `G` admits a finite tree layout with `λ^e(u) ≤ k` for all `u`. -/
def HasTreeLayoutEtwLe (G : Multigraph V E) (k : ℕ) : Prop :=
  ∃ (n : ℕ) (T : SimpleGraph (Fin n)) (r : Fin n) (τ : V → Fin n),
    IsTreeLayout G T r τ ∧ ∀ u : Fin n, lambdaE G T r τ u ≤ k

/-- Characterization of `HasTreeLayoutEtwLe`. -/
theorem hasTreeLayoutEtwLe_iff {G : Multigraph V E} {k : ℕ} :
    HasTreeLayoutEtwLe G k ↔
      ∃ (n : ℕ) (T : SimpleGraph (Fin n)) (r : Fin n) (τ : V → Fin n),
        IsTreeLayout G T r τ ∧ ∀ u : Fin n, lambdaE G T r τ u ≤ k := Iff.rfl

/-- Tree-layout edge parameter `p_{λ^e}(G)`. -/
noncomputable def treeLayoutEtw (G : Multigraph V E) : ℕ :=
  sInf {k : ℕ | HasTreeLayoutEtwLe G k}

/-- Predicate `p_{λ^v}(G) ≤ k`: `G` admits a finite tree layout with `λ^v(u) ≤ k` for all `u`. -/
def HasTreeLayoutTwLe (G : Multigraph V E) (k : ℕ) : Prop :=
  ∃ (n : ℕ) (T : SimpleGraph (Fin n)) (r : Fin n) (τ : V → Fin n),
    IsTreeLayout G T r τ ∧ ∀ u : Fin n, lambdaV G T r τ u ≤ k

/-- Characterization of `HasTreeLayoutTwLe`. -/
theorem hasTreeLayoutTwLe_iff {G : Multigraph V E} {k : ℕ} :
    HasTreeLayoutTwLe G k ↔
      ∃ (n : ℕ) (T : SimpleGraph (Fin n)) (r : Fin n) (τ : V → Fin n),
        IsTreeLayout G T r τ ∧ ∀ u : Fin n, lambdaV G T r τ u ≤ k := Iff.rfl

/-- Tree-layout vertex parameter `p_{λ^v}(G)`. -/
noncomputable def treeLayoutTw (G : Multigraph V E) : ℕ :=
  sInf {k : ℕ | HasTreeLayoutTwLe G k}

/-- `treeLayoutEtw G = sInf {k | HasTreeLayoutEtwLe G k}`. -/
theorem treeLayoutEtw_eq_sInf (G : Multigraph V E) :
    treeLayoutEtw G = sInf {k : ℕ | HasTreeLayoutEtwLe G k} := by rfl

/-- `etw G = sInf {k | HasEtwLe G k}`. -/
theorem etw_eq_sInf (G : Multigraph V E) :
    etw G = sInf {k : ℕ | HasEtwLe G k} := by rfl

/-- `twLayout G = sInf {k | HasTwLayoutLe G k}`. -/
theorem twLayout_eq_sInf (G : Multigraph V E) :
    twLayout G = sInf {k : ℕ | HasTwLayoutLe G k} := by rfl

/-- `treeLayoutTw G = sInf {k | HasTreeLayoutTwLe G k}`. -/
theorem treeLayoutTw_eq_sInf (G : Multigraph V E) :
    treeLayoutTw G = sInf {k : ℕ | HasTreeLayoutTwLe G k} := by rfl

end TreeLayouts

/-! ### 4. Bundled Finite Loopless Multigraphs, Preorders, and Relations -/

section BundledMultigraphs

/-- A finite loopless multigraph on canonical finite vertex and edge index types `Fin n`, `Fin m`.
Used for quantifying over all finite loopless multigraphs in parameter comparisons, obstruction
sets, and universal obstruction families. -/
@[ext]
structure FinMultigraph where
  /-- Number of vertices. -/
  n : ℕ
  /-- Number of edges. -/
  m : ℕ
  /-- Underlying edge-indexed multigraph. -/
  graph : Multigraph (Fin n) (Fin m)
  /-- Looplessness condition. -/
  loopless : graph.IsLoopless

/-- Induced `FinMultigraph` on a vertex subset `S : Finset (Fin G.n)`. -/
@[expose] noncomputable def FinMultigraph.induceFin (G : FinMultigraph)
    (S : Finset (Fin G.n)) : FinMultigraph := by
  classical
  let eV : (S : Set (Fin G.n)) ≃ Fin S.card := Fintype.equivFinOfCardEq (Fintype.card_coe S)
  let Esub := {e : Fin G.m // ∀ v ∈ G.graph.ends e, v ∈ (S : Set (Fin G.n))}
  let eE : Esub ≃ Fin (Fintype.card Esub) := Fintype.equivFin Esub
  refine
    { n := S.card
      m := Fintype.card Esub
      graph := ⟨fun e ↦ ((induce G.graph (S : Set (Fin G.n))).ends (eE.symm e)).map eV⟩
      loopless := ?_ }
  rw [Multigraph.isLoopless_iff]
  intro e he
  have hloop : (Multigraph.mk (fun e ↦ ((induce G.graph (S : Set (Fin G.n))).ends
      (eE.symm e)).map eV)).IsLoop e := (Multigraph.isLoop_iff_isDiag _).mpr he
  rcases (Multigraph.isLoop_iff_exists _).mp hloop with ⟨v, hv⟩
  have hlink : ((induce G.graph (S : Set (Fin G.n))).ends (eE.symm e)).map eV = s(v, v) := hv
  have hdiag : ((induce G.graph (S : Set (Fin G.n))).ends (eE.symm e)).IsDiag := by
    rcases (induce G.graph (S : Set (Fin G.n))).exists_isLink (eE.symm e) with ⟨a, b, hab⟩
    rw [hab.ends_eq] at hlink
    change s(eV a, eV b) = s(v, v) at hlink
    have ha : eV a = v := (Sym2.eq_iff.mp hlink).elim (fun h ↦ h.1) (fun h ↦ h.1)
    have hb : eV b = v := (Sym2.eq_iff.mp hlink).elim (fun h ↦ h.2) (fun h ↦ h.2)
    rw [hab.ends_eq, Sym2.mk_isDiag_iff]
    exact eV.injective (ha.trans hb.symm)
  exact (Multigraph.isLoopless_iff _).mp
    (induce_isLoopless G.graph (S : Set (Fin G.n)) G.loopless) (eE.symm e) hdiag

/-- Parameter dominance `p₁ ≲ p₂` (`∃ f : ℕ → ℕ, ∀ G, p₁ G ≤ f (p₂ G)`). -/
def ParamLe (p₁ p₂ : FinMultigraph → ℕ) : Prop :=
  ∃ f : ℕ → ℕ, ∀ G : FinMultigraph, p₁ G ≤ f (p₂ G)

/-- Characterization of `ParamLe`. -/
theorem paramLe_iff {p₁ p₂ : FinMultigraph → ℕ} :
    ParamLe p₁ p₂ ↔ ∃ f : ℕ → ℕ, ∀ G : FinMultigraph, p₁ G ≤ f (p₂ G) := Iff.rfl

/-- Parameter equivalence `p₁ ∼ p₂` (`p₁ ≲ p₂ ∧ p₂ ≲ p₁`). -/
def ParamEquiv (p₁ p₂ : FinMultigraph → ℕ) : Prop :=
  ParamLe p₁ p₂ ∧ ParamLe p₂ p₁

/-- Characterization of `ParamEquiv`. -/
theorem paramEquiv_iff {p₁ p₂ : FinMultigraph → ℕ} :
    ParamEquiv p₁ p₂ ↔ ParamLe p₁ p₂ ∧ ParamLe p₂ p₁ := Iff.rfl

/-- Parameter incomparability `p₁ ≁ p₂` (`¬ (p₁ ≲ p₂) ∧ ¬ (p₂ ≲ p₁)`). -/
def ParamIncomparable (p₁ p₂ : FinMultigraph → ℕ) : Prop :=
  ¬ ParamLe p₁ p₂ ∧ ¬ ParamLe p₂ p₁

/-- Characterization of `ParamIncomparable`. -/
theorem paramIncomparable_iff {p₁ p₂ : FinMultigraph → ℕ} :
    ParamIncomparable p₁ p₂ ↔ ¬ ParamLe p₁ p₂ ∧ ¬ ParamLe p₂ p₁ := Iff.rfl

/-- `ParamLe` is reflexive. -/
theorem paramLe_refl (p : FinMultigraph → ℕ) : ParamLe p p :=
  ⟨id, fun _ ↦ le_rfl⟩

/-- `ParamLe` is transitive. -/
theorem paramLe_trans {p₁ p₂ p₃ : FinMultigraph → ℕ}
    (h₁₂ : ParamLe p₁ p₂) (h₂₃ : ParamLe p₂ p₃) : ParamLe p₁ p₃ := by
  rcases h₁₂ with ⟨f₁, hf₁⟩
  rcases h₂₃ with ⟨f₂, hf₂⟩
  refine ⟨fun k ↦ (Finset.range (f₂ k + 1)).sup f₁, fun G ↦ ?_⟩
  exact (hf₁ G).trans (Finset.le_sup (f := f₁)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le (hf₂ G))))

/-- `ParamEquiv` is reflexive. -/
theorem paramEquiv_refl (p : FinMultigraph → ℕ) : ParamEquiv p p :=
  ⟨paramLe_refl p, paramLe_refl p⟩

/-- `ParamEquiv` is symmetric. -/
theorem paramEquiv_symm {p₁ p₂ : FinMultigraph → ℕ} (h : ParamEquiv p₁ p₂) : ParamEquiv p₂ p₁ :=
  ⟨h.2, h.1⟩

/-- `ParamEquiv` is transitive. -/
theorem paramEquiv_trans {p₁ p₂ p₃ : FinMultigraph → ℕ}
    (h₁₂ : ParamEquiv p₁ p₂) (h₂₃ : ParamEquiv p₂ p₃) : ParamEquiv p₁ p₃ :=
  ⟨paramLe_trans h₁₂.1 h₂₃.1, paramLe_trans h₂₃.2 h₁₂.2⟩

/-- Edge-treewidth as a `FinMultigraph` parameter. -/
noncomputable def etwParam (G : FinMultigraph) : ℕ := etw G.graph

/-- Evaluation of `etwParam`. -/
theorem etwParam_eq (G : FinMultigraph) : etwParam G = etw G.graph := by rfl

/-- Treewidth as a `FinMultigraph` parameter. -/
noncomputable def twParam (G : FinMultigraph) : ℕ := G.graph.toSimpleGraph.treewidth

/-- Evaluation of `twParam`. -/
theorem twParam_eq (G : FinMultigraph) : twParam G = G.graph.toSimpleGraph.treewidth := by rfl

/-- Maximum of a parameter over all blocks `B ∈ bc(G)`. -/
noncomputable def blockMax (f : FinMultigraph → ℕ) (G : FinMultigraph) : ℕ := by
  classical
  exact (Finset.univ.filter (fun B : Finset (Fin G.n) ↦
    G.graph.toSimpleGraph.IsBlock (B : Set (Fin G.n)))).sup (fun B ↦ f (G.induceFin B))

/-- `blockMax f G ≤ k ↔ ∀ B, IsBlock B → f (G.induceFin B) ≤ k`. -/
theorem blockMax_le_iff {f : FinMultigraph → ℕ} {G : FinMultigraph} {k : ℕ} :
    blockMax f G ≤ k ↔
      ∀ B : Finset (Fin G.n), G.graph.toSimpleGraph.IsBlock (B : Set (Fin G.n)) →
        f (G.induceFin B) ≤ k := by
  classical
  change (Finset.univ.filter (fun B : Finset (Fin G.n) ↦
    G.graph.toSimpleGraph.IsBlock (B : Set (Fin G.n)))).sup (fun B ↦ f (G.induceFin B)) ≤ k ↔ _
  simp [Finset.sup_le_iff]

/-- Every block `B` satisfies `f (G.induceFin B) ≤ blockMax f G`. -/
theorem le_blockMax {f : FinMultigraph → ℕ} {G : FinMultigraph} {B : Finset (Fin G.n)}
    (hB : G.graph.toSimpleGraph.IsBlock (B : Set (Fin G.n))) :
    f (G.induceFin B) ≤ blockMax f G := by
  classical
  change f (G.induceFin B) ≤ (Finset.univ.filter (fun B : Finset (Fin G.n) ↦
    G.graph.toSimpleGraph.IsBlock (B : Set (Fin G.n)))).sup (fun B ↦ f (G.induceFin B))
  exact Finset.le_sup (f := fun B ↦ f (G.induceFin B))
    (Finset.mem_filter.mpr ⟨Finset.mem_univ B, hB⟩)

/-- Block parameter `p(G) = max_{B ∈ bc(G)} max(Δ_e(B), tw(B))` from Theorem 6. -/
noncomputable def blockParam (G : FinMultigraph) : ℕ :=
  blockMax (fun B ↦ max (maxEdeg B.graph) B.graph.toSimpleGraph.treewidth) G

/-- Evaluation of `blockParam`. -/
theorem blockParam_eq (G : FinMultigraph) :
    blockParam G =
      blockMax (fun B ↦ max (maxEdeg B.graph) B.graph.toSimpleGraph.treewidth) G := by rfl

/-- Multigraph subgraph embedding: an injective multigraph homomorphism from `H` into `G`. -/
def IsMultigraphSubgraph {V₁ E₁ V₂ E₂ : Type*}
    (H : Multigraph V₁ E₁) (G : Multigraph V₂ E₂) : Prop :=
  ∃ f : Multigraph.Hom H G, Function.Injective f.toVertex ∧ Function.Injective f.toEdge

/-- Characterization of `IsMultigraphSubgraph`. -/
theorem isMultigraphSubgraph_iff {V₁ E₁ V₂ E₂ : Type*}
    {H : Multigraph V₁ E₁} {G : Multigraph V₂ E₂} :
    IsMultigraphSubgraph H G ↔
      ∃ f : Multigraph.Hom H G, Function.Injective f.toVertex ∧ Function.Injective f.toEdge :=
  Iff.rfl

/-- One edge-contraction step allowed in a weak topological minor: contracting an edge `e₀` whose
endpoints `x, y` both satisfy `vdeg = edeg = 2`. -/
def WeakContractStep (G H : FinMultigraph) : Prop :=
  ∃ (e₀ : Fin G.m) (x y : Fin G.n),
    G.graph.IsLink e₀ x y ∧
    vdeg G.graph x = 2 ∧ edeg G.graph x = 2 ∧
    vdeg G.graph y = 2 ∧ edeg G.graph y = 2 ∧
    Nonempty (Multigraph.Iso (G.graph.contractEdge e₀) H.graph)

/-- Characterization of `WeakContractStep`. -/
theorem weakContractStep_iff {G H : FinMultigraph} :
    WeakContractStep G H ↔
      ∃ (e₀ : Fin G.m) (x y : Fin G.n),
        G.graph.IsLink e₀ x y ∧
        vdeg G.graph x = 2 ∧ edeg G.graph x = 2 ∧
        vdeg G.graph y = 2 ∧ edeg G.graph y = 2 ∧
        Nonempty (Multigraph.Iso (G.graph.contractEdge e₀) H.graph) := Iff.rfl

/-- Zero or more deg-`(2, 2)` edge contractions (up to isomorphism). -/
inductive WeakContractStar : FinMultigraph → FinMultigraph → Prop
  | of_iso {G H : FinMultigraph} (e : Multigraph.Iso G.graph H.graph) : WeakContractStar G H
  | step {G M H : FinMultigraph} (h1 : WeakContractStep G M) (h2 : WeakContractStar M H) :
      WeakContractStar G H

/-- Weak topological minor relation `H ≤_wtp G` (Section 2): `H` is obtained from a subgraph of `G`
by iteratively contracting edges whose endpoints both have `vdeg = edeg = 2`. -/
def WeakTopMinor (H G : FinMultigraph) : Prop :=
  ∃ S : FinMultigraph, IsMultigraphSubgraph S.graph G.graph ∧ WeakContractStar S H

/-- Characterization of `WeakTopMinor`. -/
theorem weakTopMinor_iff {H G : FinMultigraph} :
    WeakTopMinor H G ↔ ∃ S : FinMultigraph, IsMultigraphSubgraph S.graph G.graph ∧
      WeakContractStar S H := Iff.rfl

/-- Single edge-lifting step: replacing two distinct edges `{u, v}` and `{v, w}` (`u ≠ w`) sharing
a vertex `v` by a new edge `{u, w}`. -/
def LiftStep (G H : FinMultigraph) : Prop :=
  ∃ (e₁ e₂ : Fin G.m) (u v w : Fin G.n),
    e₁ ≠ e₂ ∧ u ≠ w ∧ G.graph.IsLink e₁ u v ∧ G.graph.IsLink e₂ v w ∧
    ∃ (e_new : Fin H.m) (fV : Fin G.n ≃ Fin H.n)
      (fE : {e : Fin G.m // e ≠ e₁ ∧ e ≠ e₂} ≃ {e : Fin H.m // e ≠ e_new}),
      H.graph.IsLink e_new (fV u) (fV w) ∧
      ∀ e : {e : Fin G.m // e ≠ e₁ ∧ e ≠ e₂},
        H.graph.ends (fE e).1 = (G.graph.ends e.1).map fV

/-- Characterization of `LiftStep`. -/
theorem liftStep_iff {G H : FinMultigraph} :
    LiftStep G H ↔
      ∃ (e₁ e₂ : Fin G.m) (u v w : Fin G.n),
        e₁ ≠ e₂ ∧ u ≠ w ∧ G.graph.IsLink e₁ u v ∧ G.graph.IsLink e₂ v w ∧
        ∃ (e_new : Fin H.m) (fV : Fin G.n ≃ Fin H.n)
          (fE : {e : Fin G.m // e ≠ e₁ ∧ e ≠ e₂} ≃ {e : Fin H.m // e ≠ e_new}),
          H.graph.IsLink e_new (fV u) (fV w) ∧
          ∀ e : {e : Fin G.m // e ≠ e₁ ∧ e ≠ e₂},
            H.graph.ends (fE e).1 = (G.graph.ends e.1).map fV := Iff.rfl

/-- Multigraph immersion relation `H ≤_im G`: generated by subgraph embeddings and edge liftings. -/
inductive IsImmersion : FinMultigraph → FinMultigraph → Prop
  | of_subgraph {H G : FinMultigraph} (h : IsMultigraphSubgraph H.graph G.graph) : IsImmersion H G
  | of_lift {G H : FinMultigraph} (h : LiftStep G H) : IsImmersion H G
  | trans {A B C : FinMultigraph} (h1 : IsImmersion A B) (h2 : IsImmersion B C) :
      IsImmersion A C

/-- Single degree-2 vertex dissolution step: removing a vertex `v` with `vdeg = edeg = 2` (and its
two incident edges `{u, v}`, `{v, w}` with `u ≠ w`) and adding an edge `{u, w}`. -/
def DissolveStep (G H : FinMultigraph) : Prop :=
  ∃ (v u w : Fin G.n) (e₁ e₂ : Fin G.m)
    (he₁ : G.graph.IsLink e₁ u v) (he₂ : G.graph.IsLink e₂ v w),
    e₁ ≠ e₂ ∧ u ≠ w ∧ vdeg G.graph v = 2 ∧ edeg G.graph v = 2 ∧
    ∃ (e_new : Fin H.m) (fV : {x : Fin G.n // x ≠ v} ≃ Fin H.n)
      (fE : {e : Fin G.m // e ≠ e₁ ∧ e ≠ e₂} ≃ {e : Fin H.m // e ≠ e_new}),
      H.graph.IsLink e_new (fV ⟨u, G.loopless.ne_of_isLink he₁⟩)
        (fV ⟨w, (G.loopless.ne_of_isLink he₂).symm⟩) ∧
      ∀ e : {e : Fin G.m // e ≠ e₁ ∧ e ≠ e₂},
        ∀ hne : ∀ x ∈ G.graph.ends e.1, x ≠ v,
          H.graph.ends (fE e).1 =
            (Sym2.pmap (fun x hx ↦ (⟨x, hx⟩ : {x : Fin G.n // x ≠ v})) (G.graph.ends e.1) hne).map
              fV

/-- Characterization of `DissolveStep`. -/
theorem dissolveStep_iff {G H : FinMultigraph} :
    DissolveStep G H ↔
      ∃ (v u w : Fin G.n) (e₁ e₂ : Fin G.m)
        (he₁ : G.graph.IsLink e₁ u v) (he₂ : G.graph.IsLink e₂ v w),
        e₁ ≠ e₂ ∧ u ≠ w ∧ vdeg G.graph v = 2 ∧ edeg G.graph v = 2 ∧
        ∃ (e_new : Fin H.m) (fV : {x : Fin G.n // x ≠ v} ≃ Fin H.n)
          (fE : {e : Fin G.m // e ≠ e₁ ∧ e ≠ e₂} ≃ {e : Fin H.m // e ≠ e_new}),
          H.graph.IsLink e_new (fV ⟨u, G.loopless.ne_of_isLink he₁⟩)
            (fV ⟨w, (G.loopless.ne_of_isLink he₂).symm⟩) ∧
          ∀ e : {e : Fin G.m // e ≠ e₁ ∧ e ≠ e₂},
            ∀ hne : ∀ x ∈ G.graph.ends e.1, x ≠ v,
              H.graph.ends (fE e).1 =
                (Sym2.pmap (fun x hx ↦ (⟨x, hx⟩ : {x : Fin G.n // x ≠ v}))
                  (G.graph.ends e.1) hne).map fV := Iff.rfl

/-- Multigraph topological minor relation `H ≤_tp G`: generated by subgraph embeddings and
dissolutions of vertices with `vdeg = edeg = 2`. -/
inductive IsTopMinor : FinMultigraph → FinMultigraph → Prop
  | of_subgraph {H G : FinMultigraph} (h : IsMultigraphSubgraph H.graph G.graph) : IsTopMinor H G
  | of_dissolve {G H : FinMultigraph} (h : DissolveStep G H) : IsTopMinor H G
  | trans {A B C : FinMultigraph} (h1 : IsTopMinor A B) (h2 : IsTopMinor B C) : IsTopMinor A C

/-- A class `C` of finite loopless multigraphs is closed under weak topological minors. -/
def IsWeakTopMinorClosed (C : Set FinMultigraph) : Prop :=
  ∀ ⦃H G : FinMultigraph⦄, WeakTopMinor H G → G ∈ C → H ∈ C

/-- Characterization of `IsWeakTopMinorClosed`. -/
theorem isWeakTopMinorClosed_iff {C : Set FinMultigraph} :
    IsWeakTopMinorClosed C ↔ ∀ ⦃H G : FinMultigraph⦄, WeakTopMinor H G → G ∈ C → H ∈ C := Iff.rfl

/-- `H` is a `≤_wtp`-minimal obstruction for a class `C`: `H ∉ C`, and every proper weak
topological minor of `H` lies in `C`. -/
def IsWeakTopMinorObstruction (C : Set FinMultigraph) (H : FinMultigraph) : Prop :=
  H ∉ C ∧ ∀ H' : FinMultigraph, WeakTopMinor H' H →
    ¬ Nonempty (Multigraph.Iso H'.graph H.graph) → H' ∈ C

/-- Characterization of `IsWeakTopMinorObstruction`. -/
theorem isWeakTopMinorObstruction_iff {C : Set FinMultigraph} {H : FinMultigraph} :
    IsWeakTopMinorObstruction C H ↔
      H ∉ C ∧ ∀ H' : FinMultigraph, WeakTopMinor H' H →
        ¬ Nonempty (Multigraph.Iso H'.graph H.graph) → H' ∈ C := Iff.rfl

/-- `H ∈ obs_k`: `H` is a `≤_wtp`-minimal obstruction to `etw ≤ k`. -/
def etwObstruction (k : ℕ) (H : FinMultigraph) : Prop :=
  IsWeakTopMinorObstruction {G : FinMultigraph | etw G.graph ≤ k} H

/-- Characterization of `etwObstruction`. -/
theorem etwObstruction_iff {k : ℕ} {H : FinMultigraph} :
    etwObstruction k H ↔
      IsWeakTopMinorObstruction {G : FinMultigraph | etw G.graph ≤ k} H := Iff.rfl

end BundledMultigraphs

end Papers.arxiv_2112_07524
