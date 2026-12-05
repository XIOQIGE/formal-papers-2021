module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mateja Šajna, Andrew Wagner, "Covering
   hypergraphs are eulerian", arXiv:2101.04561 (v1), https://arxiv.org/abs/2101.04561. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_04561.Defs
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.Block
public import TauCeti.Combinatorics.Graph.Connectivity.Block
public import TauCeti.Combinatorics.Graph.Connectivity.Component

import TauCeti.Combinatorics.SimpleGraph.Connectivity.BlockCut.Forest
import Mathlib.Basic.Finite.Sum
import Mathlib.Data.Finset.Max
import Mathlib.Data.Set.Card

/-!
# Block-Cut Tree Non-Cut-Vertex Bounds for Graphs and Incidence Subgraphs

This module formalizes Section 4.2 (``, Lemma `prop:noncut` and
Corollary `cor:noncut`) of Mateja Šajna and Andrew Wagner, "Covering hypergraphs are eulerian"
(`arXiv:2101.04561v1`), together with connected-component non-cut-vertex helper lemmas used by
the diminishing-cycle analysis.

## Main declarations

- `connected_induce_supp`, `exists_walk_avoiding_of_not_isCutVertex`,
  `connected_induce_sdiff_of_not_isCutVertex`, `isCutVertex_iff_isCutVertex_induce_supp`,
  `not_isCutVertex_iff_connected_induce_sdiff`,
  `connected_induce_sdiff_of_adj_on_sdiff`: connected-component characterization of cut vertices
  and connectivity after deleting a non-cut vertex.
- `ncard_block_le_ncard_not_isCutVertex`, `two_le_ncard_not_isCutVertex_of_isBlock`,
  `graph_ncard_block_le_ncard_not_isCutVertex`,
  `graph_two_le_ncard_not_isCutVertex_of_isBlock`: Proposition `prop:noncut` via the
  block-cut tree `G.blockCutGraph` for finite connected simple graphs and multigraphs.
- `two_le_ncard_noncut_inl_of_isEulerIncidenceSubgraph`,
  `exists_two_noncut_inl_of_isEulerIncidenceSubgraph`, `even_length_of_closed_walk_le_levi`,
  `le_ncard_noncut_inl_of_isCycle`: Corollary `cor:noncut`, proved directly from first
  principles on the induced `v`-vertex multigraph/simple graph of any nontrivial connected
  component of an Euler-incidence subgraph `G'`.

## Source correspondence

- `CoveringPaper.tex`:
  - Section 4.2 (``): `ncard_block_le_ncard_not_isCutVertex`,
    `two_le_ncard_not_isCutVertex_of_isBlock`, `graph_ncard_block_le_ncard_not_isCutVertex`,
    `two_le_ncard_noncut_inl_of_isEulerIncidenceSubgraph`,
    `exists_two_noncut_inl_of_isEulerIncidenceSubgraph`, `le_ncard_noncut_inl_of_isCycle`.
-/

public section

namespace Papers.arxiv_2101_04561

section ComponentCutVertices

open SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-- Every vertex on a walk starting inside a connected component `C` lies in `C.supp`. -/
lemma mem_supp_of_walk_mem_support {C : G.ConnectedComponent} {u v y : V} (hu : u ∈ C.supp)
    (p : G.Walk u v) (hy : y ∈ p.support) : y ∈ C.supp := by
  classical
  rw [ConnectedComponent.mem_supp_iff] at hu ⊢
  have hreach : G.Reachable u y := (p.takeUntil y hy).reachable
  exact (ConnectedComponent.eq.mpr hreach).symm.trans hu

/-- The graph induced on a connected component's support is connected. -/
lemma connected_induce_supp (C : G.ConnectedComponent) : (G.induce C.supp).Connected :=
  C.maximal_connected_induce_supp.prop

/-- If `x` is not a cut vertex of `G`, any two distinct-from-`x` vertices in the same component
`C` are joined by a walk avoiding `x` whose support stays inside `C.supp`. -/
lemma exists_walk_avoiding_of_not_isCutVertex {C : G.ConnectedComponent} {x a b : V}
    (ha : a ∈ C.supp) (hb : b ∈ C.supp) (hx_nc : ¬G.IsCutVertex x) (hax : a ≠ x)
    (hbx : b ≠ x) : ∃ w : G.Walk a b, ∀ y ∈ w.support, y ∈ C.supp ∧ y ≠ x := by
  have hreach : G.Reachable a b := by
    rw [← ConnectedComponent.eq]
    rw [ConnectedComponent.mem_supp_iff] at ha hb
    exact ha.trans hb.symm
  obtain ⟨w, hw⟩ := hreach.exists_walk_notMem_support_of_not_isCutVertex hx_nc hax hbx
  refine ⟨w, fun y hy ↦ ⟨mem_supp_of_walk_mem_support ha w hy, fun hyx ↦ hw (hyx ▸ hy)⟩⟩

/-- Deleting a non-cut vertex `x` from a nontrivial connected component `C` leaves a connected
induced subgraph. -/
lemma connected_induce_sdiff_of_not_isCutVertex {C : G.ConnectedComponent}
    (hC : C.supp.Nontrivial) {x : V} (hx_nc : ¬G.IsCutVertex x) :
    (G.induce (C.supp \ {x})).Connected := by
  obtain ⟨y, hyC, hyx⟩ := hC.exists_ne x
  have : Nonempty ↑(C.supp \ {x}) := ⟨⟨y, hyC, hyx⟩⟩
  refine ⟨fun a b ↦ ?_⟩
  obtain ⟨w, hw⟩ := exists_walk_avoiding_of_not_isCutVertex a.2.1 b.2.1 hx_nc a.2.2 b.2.2
  exact ⟨w.induce (C.supp \ {x}) fun z hz ↦ hw z hz⟩

/-- A vertex `x ∈ C.supp` is a cut vertex of `G` if and only if it is a cut vertex of the
induced subgraph `G.induce C.supp`. -/
theorem isCutVertex_iff_isCutVertex_induce_supp {C : G.ConnectedComponent} {x : V}
    (hx : x ∈ C.supp) : G.IsCutVertex x ↔ (G.induce C.supp).IsCutVertex ⟨x, hx⟩ := by
  classical
  rw [SimpleGraph.isCutVertex_iff_exists_forall_walk_mem_support,
    SimpleGraph.isCutVertex_iff_exists_forall_walk_mem_support]
  constructor
  · rintro ⟨u, w, hux, hwx, ⟨p⟩, hall⟩
    have hxp : x ∈ p.support := hall p
    have huC : u ∈ C.supp := by
      rw [ConnectedComponent.mem_supp_iff] at hx ⊢
      exact (ConnectedComponent.eq.mpr (p.takeUntil x hxp).reachable).trans hx
    have hwC : w ∈ C.supp := by
      rw [ConnectedComponent.mem_supp_iff] at hx ⊢
      exact (ConnectedComponent.eq.mpr (p.dropUntil x hxp).reachable.symm).trans hx
    refine ⟨⟨u, huC⟩, ⟨w, hwC⟩, fun h ↦ hux (congrArg Subtype.val h),
      fun h ↦ hwx (congrArg Subtype.val h), ?_, fun q ↦ ?_⟩
    · exact ⟨p.induce C.supp fun z hz ↦ mem_supp_of_walk_mem_support huC p hz⟩
    · have hx_map : x ∈ (q.map (Embedding.induce (G := G) C.supp).toHom).support :=
        hall (q.map (Embedding.induce (G := G) C.supp).toHom)
      rw [Walk.support_map] at hx_map
      obtain ⟨z, hz, hzx⟩ := List.mem_map.mp hx_map
      have hzx' : z = ⟨x, hx⟩ := Subtype.ext hzx
      exact hzx' ▸ hz
  · rintro ⟨u, w, hux, hwx, ⟨p⟩, hall⟩
    refine ⟨u.1, w.1, fun h ↦ hux (Subtype.ext h), fun h ↦ hwx (Subtype.ext h),
      ⟨p.map (Embedding.induce C.supp).toHom⟩, fun q ↦ ?_⟩
    have hq := hall (q.induce C.supp fun z hz ↦ mem_supp_of_walk_mem_support u.2 q hz)
    rw [Walk.support_induce, List.mem_attachWith] at hq
    exact hq

/-- For a nontrivial connected component `C` and `x ∈ C.supp`, `x` is not a cut vertex of `G`
if and only if `G.induce (C.supp \ {x})` is connected. -/
theorem not_isCutVertex_iff_connected_induce_sdiff {C : G.ConnectedComponent}
    (hC : C.supp.Nontrivial) {x : V} (hx : x ∈ C.supp) :
    ¬G.IsCutVertex x ↔ (G.induce (C.supp \ {x})).Connected := by
  classical
  constructor
  · intro hnc
    exact connected_induce_sdiff_of_not_isCutVertex hC hnc
  · intro hconn hcut
    rw [SimpleGraph.isCutVertex_iff_exists_forall_walk_mem_support] at hcut
    obtain ⟨u, w, hux, hwx, ⟨p⟩, hall⟩ := hcut
    have hxp : x ∈ p.support := hall p
    have huC : u ∈ C.supp := by
      rw [ConnectedComponent.mem_supp_iff] at hx ⊢
      exact (ConnectedComponent.eq.mpr (p.takeUntil x hxp).reachable).trans hx
    have hwC : w ∈ C.supp := by
      rw [ConnectedComponent.mem_supp_iff] at hx ⊢
      exact (ConnectedComponent.eq.mpr (p.dropUntil x hxp).reachable.symm).trans hx
    obtain ⟨q⟩ := hconn.preconnected ⟨u, huC, hux⟩ ⟨w, hwC, hwx⟩
    have hxq : x ∈ (q.map (Embedding.induce (C.supp \ {x})).toHom).support := hall _
    rw [Walk.support_map] at hxq
    obtain ⟨z, -, hzx⟩ := List.mem_map.mp hxq
    exact z.2.2 hzx

/-- Deleting a non-cut vertex `x` from `C` and passing to any simple graph `H` that preserves all
edges of `G` on `C.supp \ {x}` still leaves `(H.induce (C.supp \ {x})).Connected`. -/
lemma connected_induce_sdiff_of_adj_on_sdiff {H : SimpleGraph V} {C : G.ConnectedComponent}
    (hC : C.supp.Nontrivial) {x : V} (hx_nc : ¬G.IsCutVertex x)
    (hsub : ∀ a b, a ∈ C.supp \ {x} → b ∈ C.supp \ {x} → G.Adj a b → H.Adj a b) :
    (H.induce (C.supp \ {x})).Connected := by
  have hconn := connected_induce_sdiff_of_not_isCutVertex hC hx_nc
  have : Nonempty ↑(C.supp \ {x}) := hconn.nonempty
  let f : G.induce (C.supp \ {x}) →g H.induce (C.supp \ {x}) :=
    { toFun := id
      map_rel' := fun {a b} hab ↦ hsub a.1 b.1 a.2 b.2 hab }
  exact ⟨fun a b ↦ (hconn.preconnected a b).map f⟩

end ComponentCutVertices

section BlockCutProposition

open SimpleGraph

private lemma exists_noncut_in_branch {V : Type*} [Finite V] {G : SimpleGraph V}
    (hT : G.blockCutGraph.IsTree) {B : Set V} (hB : G.IsBlock B)
    (pathOf : ∀ x : G.BlockCutVertex, G.blockCutGraph.Path (.inl ⟨B, hB⟩) x)
    {v : V} (hvB : v ∈ B) (hvcut : G.IsCutVertex v) :
    ∃ (bx : G.BlockVertex) (w : V), bx.1 ≠ B ∧ w ∈ bx.1 ∧ ¬G.IsCutVertex w ∧
      (.inr ⟨v, hvcut⟩ : G.BlockCutVertex) ∈ (pathOf (.inl bx)).1.support := by
  classical
  have : Finite G.BlockVertex := Subtype.finite
  have : Finite G.CutVertex := Subtype.finite
  have : Finite (G.BlockVertex ⊕ G.CutVertex) := inferInstance
  let T := G.blockCutGraph
  let r : G.BlockCutVertex := .inl ⟨B, hB⟩
  let c : G.CutVertex := ⟨v, hvcut⟩
  obtain ⟨B₁, B₂, hB₁, hB₂, hB₁₂, hvB₁, hvB₂⟩ := hvcut.exists_isBlock_ne
  obtain ⟨B', hB', hB'ne, hvB'⟩ :
      ∃ B' : Set V, G.IsBlock B' ∧ B' ≠ B ∧ v ∈ B' := by
    by_cases h1 : B₁ = B
    · exact ⟨B₂, hB₂, fun h ↦ hB₁₂ (h1.trans h.symm), hvB₂⟩
    · exact ⟨B₁, hB₁, h1, hvB₁⟩
  let b' : G.BlockVertex := ⟨B', hB'⟩
  have hadj₁ : T.Adj r (.inr c) := (G.blockCutGraph_adj_block_cutVertex ⟨B, hB⟩ c).2 hvB
  have hadj₂ : T.Adj (.inr c) (.inl b') := (G.blockCutGraph_adj_cutVertex_block c b').2 hvB'
  let p₂ : T.Walk r (.inl b') := Walk.cons hadj₁ (Walk.cons hadj₂ .nil)
  have hp₂ : p₂.IsPath := by
    apply Walk.IsPath.mk'
    simp only [p₂, Walk.support_cons, Walk.support_nil, List.nodup_cons, List.mem_cons,
      List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]
    refine ⟨⟨by simp, fun h ↦ hB'ne.symm (congrArg Subtype.val (Sum.inl.inj h))⟩, by simp⟩
  let S : Set G.BlockCutVertex := {x | (.inr c : G.BlockCutVertex) ∈ (pathOf x).1.support}
  have hb'_eq : (pathOf (.inl b')).1 = p₂ :=
    congrArg Subtype.val ((hT.isAcyclic.subsingleton_path r (.inl b')).elim (pathOf (.inl b'))
      ⟨p₂, hp₂⟩)
  have hb'S : (.inl b' : G.BlockCutVertex) ∈ S := by
    change (.inr c : G.BlockCutVertex) ∈ (pathOf (.inl b')).1.support
    rw [hb'_eq]
    simp [p₂]
  have hSfin : S.Finite := Set.toFinite S
  let Sf : Finset G.BlockCutVertex := hSfin.toFinset
  have hSf : Sf.Nonempty := ⟨.inl b', hSfin.mem_toFinset.mpr hb'S⟩
  obtain ⟨x, hxSf, hxmax⟩ := Finset.exists_max_image Sf (fun y ↦ (pathOf y).1.length) hSf
  have hxS : x ∈ S := hSfin.mem_toFinset.mp hxSf
  let px : T.Walk r x := (pathOf x).1
  have hpx : px.IsPath := (pathOf x).2
  have hlen_ge : 2 ≤ px.length := by
    have hle : (pathOf (.inl b')).1.length ≤ (pathOf x).1.length :=
      hxmax (.inl b') (hSfin.mem_toFinset.mpr hb'S)
    have hp₂len : (pathOf (.inl b')).1.length = 2 := by rw [hb'_eq]; rfl
    change 2 ≤ (pathOf x).1.length
    omega
  have hxnil : ¬px.Nil :=
    Walk.not_nil_iff_lt_length.mpr (by omega)
  have hnbr_unique : ∀ z : G.BlockCutVertex, T.Adj x z → z = px.penultimate := by
    intro z hxz
    by_cases hz : z ∈ px.support
    · exact hT.isAcyclic.eq_penultimate_of_adj_end hpx hxz hz
    · exfalso
      have hpz : (px.concat hxz).IsPath := hpx.concat hz hxz
      have hz_eq : (pathOf z).1 = px.concat hxz :=
        congrArg Subtype.val ((hT.isAcyclic.subsingleton_path r z).elim (pathOf z)
          ⟨px.concat hxz, hpz⟩)
      have hzS : z ∈ S := by
        change (.inr c : G.BlockCutVertex) ∈ (pathOf z).1.support
        rw [hz_eq]
        exact Walk.support_subset_support_concat px hxz hxS
      have hle : (pathOf z).1.length ≤ (pathOf x).1.length :=
        hxmax z (hSfin.mem_toFinset.mpr hzS)
      rw [hz_eq, Walk.length_concat] at hle
      change px.length + 1 ≤ px.length at hle
      omega
  rcases x with bx | w
  · have hpen_adj : T.Adj px.penultimate (.inl bx) := px.adj_penultimate hxnil
    have hpen_is_inr : ∃ w₀ : G.CutVertex, px.penultimate = .inr w₀ ∧ w₀.1 ∈ bx.1 := by
      rcases hpen : px.penultimate with C | w₀
      · simp [T, hpen] at hpen_adj
      · exact ⟨w₀, rfl, (G.blockCutGraph_adj_cutVertex_block w₀ bx).1 (hpen ▸ hpen_adj)⟩
    obtain ⟨w₀, hw₀_eq, hw₀_mem⟩ := hpen_is_inr
    have hbx_nontriv : bx.1.Nontrivial :=
      bx.2.nontrivial_of_not_isIsolated hw₀_mem w₀.2.not_isIsolated
    obtain ⟨w, hw_mem, hw_ne⟩ := hbx_nontriv.exists_ne w₀.1
    have hw_nc : ¬G.IsCutVertex w := by
      intro hw_cut
      have hadj_w : T.Adj (.inl bx) (.inr ⟨w, hw_cut⟩) :=
        (G.blockCutGraph_adj_block_cutVertex bx ⟨w, hw_cut⟩).2 hw_mem
      have huniq := (hnbr_unique (.inr ⟨w, hw_cut⟩) hadj_w).trans hw₀_eq
      exact hw_ne (congrArg Subtype.val (Sum.inr.inj huniq))
    have hbx_ne : bx.1 ≠ B := by
      intro hEq
      have hr_eq : r = .inl bx := congrArg Sum.inl (Subtype.ext hEq.symm)
      exact hxnil (hpx.nil_iff_eq.mpr hr_eq)
    exact ⟨bx, w, hbx_ne, hw_mem, hw_nc, hxS⟩
  · exfalso
    obtain ⟨C₁, C₂, hC₁, hC₂, hC₁₂, hwC₁, hwC₂⟩ := w.2.exists_isBlock_ne
    have h1 := hnbr_unique (.inl ⟨C₁, hC₁⟩)
      ((G.blockCutGraph_adj_cutVertex_block w ⟨C₁, hC₁⟩).2 hwC₁)
    have h2 := hnbr_unique (.inl ⟨C₂, hC₂⟩)
      ((G.blockCutGraph_adj_cutVertex_block w ⟨C₂, hC₂⟩).2 hwC₂)
    exact hC₁₂ (congrArg Subtype.val (Sum.inl.inj (h1.trans h2.symm)))

/-- **Proposition `prop:noncut` (`SimpleGraph` version).** Let `G` be a finite connected simple
graph. If `B` is a block of `G`, then `G` has at least `B.ncard` vertices that are not cut
vertices of `G`. -/
theorem ncard_block_le_ncard_not_isCutVertex {V : Type*} [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) {B : Set V} (hB : G.IsBlock B) :
    B.ncard ≤ {v : V | ¬G.IsCutVertex v}.ncard := by
  classical
  have hT : G.blockCutGraph.IsTree := G.blockCutGraph_isTree_iff.mpr hconn
  let r : G.BlockCutVertex := .inl ⟨B, hB⟩
  let pathOf : ∀ x : G.BlockCutVertex, G.blockCutGraph.Path r x := fun x ↦
    (hT.connected.preconnected r x).some.toPath
  have hbranch := fun {v : V} (hvB : v ∈ B) (hvcut : G.IsCutVertex v) ↦
    exists_noncut_in_branch hT hB pathOf hvB hvcut
  let f : V → V := fun v ↦
    if h : v ∈ B ∧ G.IsCutVertex v then (hbranch h.1 h.2).choose_spec.choose else v
  have hf_mem : ∀ v ∈ B, f v ∈ {u : V | ¬G.IsCutVertex u} := by
    intro v hvB
    by_cases hvcut : G.IsCutVertex v
    · have hf_eq : f v = (hbranch hvB hvcut).choose_spec.choose := by
        simp [f, hvB, hvcut]
      rw [hf_eq]
      exact (hbranch hvB hvcut).choose_spec.choose_spec.2.2.1
    · have hf_eq : f v = v := by simp [f, hvcut]
      rw [hf_eq]
      exact hvcut
  have hf_inj : Set.InjOn f B := by
    intro v₁ hv₁ v₂ hv₂ hfeq
    by_cases h1 : G.IsCutVertex v₁ <;> by_cases h2 : G.IsCutVertex v₂
    · have hfeq' : (hbranch hv₁ h1).choose_spec.choose = (hbranch hv₂ h2).choose_spec.choose := by
        simpa [f, hv₁, h1, hv₂, h2] using hfeq
      let bx₁ := (hbranch hv₁ h1).choose
      let bx₂ := (hbranch hv₂ h2).choose
      have hsp₁ := (hbranch hv₁ h1).choose_spec.choose_spec
      have hsp₂ := (hbranch hv₂ h2).choose_spec.choose_spec
      have hbx_eq : bx₁ = bx₂ := by
        have hu := SimpleGraph.not_isCutVertex_iff_existsUnique_isBlock_mem.mp hsp₁.2.2.1
        exact Subtype.ext (hu.unique ⟨bx₁.2, hsp₁.2.1⟩ ⟨bx₂.2, hfeq' ▸ hsp₂.2.1⟩)
      have hsupp₁ : (.inr ⟨v₁, h1⟩ : G.BlockCutVertex) ∈ (pathOf (.inl bx₁)).1.support :=
        hsp₁.2.2.2
      have hsupp₂ : (.inr ⟨v₂, h2⟩ : G.BlockCutVertex) ∈ (pathOf (.inl bx₁)).1.support :=
        hbx_eq ▸ hsp₂.2.2.2
      have hsnd₁ := hT.isAcyclic.eq_snd_of_adj_start (pathOf (.inl bx₁)).2
        ((G.blockCutGraph_adj_block_cutVertex ⟨B, hB⟩ ⟨v₁, h1⟩).2 hv₁) hsupp₁
      have hsnd₂ := hT.isAcyclic.eq_snd_of_adj_start (pathOf (.inl bx₁)).2
        ((G.blockCutGraph_adj_block_cutVertex ⟨B, hB⟩ ⟨v₂, h2⟩).2 hv₂) hsupp₂
      exact congrArg Subtype.val (Sum.inr.inj (hsnd₁.trans hsnd₂.symm))
    · exfalso
      have hfeq' : (hbranch hv₁ h1).choose_spec.choose = v₂ := by
        simpa [f, hv₁, h1, h2] using hfeq
      have hsp₁ := (hbranch hv₁ h1).choose_spec.choose_spec
      have hu := SimpleGraph.not_isCutVertex_iff_existsUnique_isBlock_mem.mp h2
      exact hsp₁.1 (hu.unique ⟨(hbranch hv₁ h1).choose.2, hfeq' ▸ hsp₁.2.1⟩ ⟨hB, hv₂⟩)
    · exfalso
      have hfeq' : v₁ = (hbranch hv₂ h2).choose_spec.choose := by
        simpa [f, h1, hv₂, h2] using hfeq
      have hsp₂ := (hbranch hv₂ h2).choose_spec.choose_spec
      have hu := SimpleGraph.not_isCutVertex_iff_existsUnique_isBlock_mem.mp h1
      exact hsp₂.1 (hu.unique ⟨(hbranch hv₂ h2).choose.2, hfeq'.symm ▸ hsp₂.2.1⟩ ⟨hB, hv₁⟩)
    · simpa [f, h1, h2] using hfeq
  exact Set.ncard_le_ncard_of_injOn f hf_mem hf_inj (Set.toFinite _)

/-- **Proposition `prop:noncut` (`SimpleGraph` version, order `k ≥ 2`).** If `G` is a finite
connected simple graph with a block `B` of order at least `2`, then `G` has at least `2` non-cut
vertices. -/
theorem two_le_ncard_not_isCutVertex_of_isBlock {V : Type*} [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) {B : Set V} (hB : G.IsBlock B) (hk : 2 ≤ B.ncard) :
    2 ≤ {v : V | ¬G.IsCutVertex v}.ncard :=
  hk.trans (ncard_block_le_ncard_not_isCutVertex hconn hB)

/-- **Proposition `prop:noncut` (`Graph` multigraph version).** Let `G` be a finite-vertex
connected multigraph (note that `Graph.IsBlock` and `Graph.IsCutVertex` are invariant under loops
and parallel edges via `G.toSimpleGraph`). If `B` is a vertex block of `G`, then `G` has at
least `B.ncard` vertices in `V(G)` that are not cut vertices of `G`. -/
theorem graph_ncard_block_le_ncard_not_isCutVertex {α β : Type*} {G : Graph α β}
    [Finite G.vertexSet] (hconn : G.Connected) {B : Set G.vertexSet} (hB : G.IsBlock B) :
    B.ncard ≤ {v : α | v ∈ G.vertexSet ∧ ¬G.IsCutVertex v}.ncard := by
  have hle := ncard_block_le_ncard_not_isCutVertex
    (Graph.connected_iff_toSimpleGraph_connected.mp hconn) hB
  have hmap : {v : G.vertexSet | ¬G.toSimpleGraph.IsCutVertex v}.ncard ≤
      {v : α | v ∈ G.vertexSet ∧ ¬G.IsCutVertex v}.ncard := by
    refine Set.ncard_le_ncard_of_injOn Subtype.val ?_ ?_ ?_
    · intro v hv
      refine ⟨v.2, fun hcut ↦ hv ((G.isCutVertex_iff_toSimpleGraph_isCutVertex v.2).mp hcut)⟩
    · intro u _ v _ huv
      exact Subtype.ext huv
    · exact (Set.toFinite G.vertexSet).subset (fun _ h ↦ h.1)
  exact hle.trans hmap

/-- **Proposition `prop:noncut` (`Graph` multigraph version, order `k ≥ 2`).** If a
finite-vertex connected multigraph `G` has a vertex block `B` of order at least `2`, then `G`
has at least `2` vertices in `V(G)` that are not cut vertices of `G`. -/
theorem graph_two_le_ncard_not_isCutVertex_of_isBlock {α β : Type*} {G : Graph α β}
    [Finite G.vertexSet] (hconn : G.Connected) {B : Set G.vertexSet} (hB : G.IsBlock B)
    (hk : 2 ≤ B.ncard) :
    2 ≤ {v : α | v ∈ G.vertexSet ∧ ¬G.IsCutVertex v}.ncard :=
  hk.trans (graph_ncard_block_le_ncard_not_isCutVertex hconn hB)

end BlockCutProposition

section IncidenceCutCorollary

open SimpleGraph

private lemma le_levi_adj_inl {V E : Type*} {H : MultiHypergraph V E}
    {G' : SimpleGraph (H.verts ⊕ H.edges)} (hG' : G' ≤ H.leviGraph)
    {v : H.verts} {z : H.verts ⊕ H.edges} (hadj : G'.Adj (Sum.inl v) z) :
    ∃ e : H.edges, z = Sum.inr e := by
  have hl := hG' hadj
  rcases z with w | e
  · exact False.elim (H.not_leviGraph_adj_inl_inl v w hl)
  · exact ⟨e, rfl⟩

private lemma le_levi_adj_inr {V E : Type*} {H : MultiHypergraph V E}
    {G' : SimpleGraph (H.verts ⊕ H.edges)} (hG' : G' ≤ H.leviGraph)
    {e : H.edges} {z : H.verts ⊕ H.edges} (hadj : G'.Adj (Sum.inr e) z) :
    ∃ v : H.verts, z = Sum.inl v := by
  have hl := hG' hadj
  rcases z with v | f
  · exact ⟨v, rfl⟩
  · exact False.elim (H.not_leviGraph_adj_inr_inr e f hl)

/-- Any walk in a spanning subgraph of `H.leviGraph` alternates between `v`-vertices and
`e`-vertices, so its endpoints lie on the same side if and only if its length is even. -/
theorem walk_isLeft_iff_even_length {V E : Type*} {H : MultiHypergraph V E}
    {G' : SimpleGraph (H.verts ⊕ H.edges)} (hG' : G' ≤ H.leviGraph)
    {u v : H.verts ⊕ H.edges} (w : G'.Walk u v) :
    (u.isLeft ↔ v.isLeft) ↔ Even w.length := by
  induction w with
  | nil => simp
  | cons hadj rest ih =>
    rename_i a b c
    have hflip : ¬(a.isLeft ↔ b.isLeft) := by
      have hl := hG' hadj
      rcases a with x | x <;> rcases b with y | y <;> simp at hl ⊢
    rw [Walk.length_cons, Nat.even_add_one, ← ih]
    tauto

/-- Every closed walk in a spanning subgraph of `H.leviGraph` has even length. -/
theorem even_length_of_closed_walk_le_levi {V E : Type*} {H : MultiHypergraph V E}
    {G' : SimpleGraph (H.verts ⊕ H.edges)} (hG' : G' ≤ H.leviGraph)
    {u : H.verts ⊕ H.edges} (c : G'.Walk u u) : Even c.length :=
  (walk_isLeft_iff_even_length hG' c).mp Iff.rfl

private lemma inr_exists_two_inl_adj {V E : Type*} {H : MultiHypergraph V E}
    {G' : SimpleGraph (H.verts ⊕ H.edges)} (hG' : IsEulerIncidenceSubgraph H G')
    (e : H.edges) :
    ∃ u w : H.verts, u ≠ w ∧
      G'.Adj (Sum.inl u) (Sum.inr e) ∧ G'.Adj (Sum.inl w) (Sum.inr e) := by
  have hG'' := isEulerIncidenceSubgraph_iff.mp hG'
  have hcard : 1 < (G'.neighborSet (Sum.inr e)).ncard := by
    rw [hG''.2.1 e]
    omega
  have hnt : (G'.neighborSet (Sum.inr e)).Nontrivial :=
    Set.one_lt_ncard_iff_nontrivial.mp hcard
  obtain ⟨x, hx, y, hy, hxy⟩ := hnt
  rw [SimpleGraph.mem_neighborSet] at hx hy
  obtain ⟨u, rfl⟩ := le_levi_adj_inr hG''.1 hx
  obtain ⟨w, rfl⟩ := le_levi_adj_inr hG''.1 hy
  exact ⟨u, w, fun h ↦ hxy (congrArg Sum.inl h), hx.symm, hy.symm⟩

private lemma exists_inr_mem_supp_of_nontrivial {V E : Type*} {H : MultiHypergraph V E}
    {G' : SimpleGraph (H.verts ⊕ H.edges)} (hG' : G' ≤ H.leviGraph)
    {C : G'.ConnectedComponent} (hC : C.supp.Nontrivial) :
    ∃ e : H.edges, Sum.inr e ∈ C.supp := by
  obtain ⟨x, hx, y, hy, hxy⟩ := hC
  have hreach : G'.Reachable x y := by
    rw [← ConnectedComponent.eq]
    rw [ConnectedComponent.mem_supp_iff] at hx hy
    exact hx.trans hy.symm
  obtain ⟨p⟩ := hreach
  cases p with
  | nil => exact False.elim (hxy rfl)
  | cons hadj _ =>
    rcases x with v | e
    · obtain ⟨e, rfl⟩ := le_levi_adj_inl hG' hadj
      exact ⟨e, mem_supp_of_walk_mem_support hx (Walk.cons hadj .nil) (by simp)⟩
    · exact ⟨e, hx⟩

private abbrev VComp {V E : Type*} {H : MultiHypergraph V E}
    {G' : SimpleGraph (H.verts ⊕ H.edges)} (C : G'.ConnectedComponent) : Type _ :=
  {v : H.verts | Sum.inl v ∈ C.supp}

private def vCompGraph {V E : Type*} {H : MultiHypergraph V E}
    (G' : SimpleGraph (H.verts ⊕ H.edges)) (C : G'.ConnectedComponent) :
    SimpleGraph (VComp C) where
  Adj u w := u ≠ w ∧ ∃ e : H.edges,
    G'.Adj (Sum.inl u.1) (Sum.inr e) ∧ G'.Adj (Sum.inl w.1) (Sum.inr e)
  symm := ⟨fun _ _ ⟨hne, e, hu, hw⟩ ↦ ⟨hne.symm, e, hw, hu⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

private lemma vCompGraph_exists_adj {V E : Type*} {H : MultiHypergraph V E}
    {G' : SimpleGraph (H.verts ⊕ H.edges)} (hG' : IsEulerIncidenceSubgraph H G')
    {C : G'.ConnectedComponent} (hC : C.supp.Nontrivial) :
    ∃ u w : VComp C, u ≠ w ∧ (vCompGraph G' C).Adj u w := by
  have hG'' := isEulerIncidenceSubgraph_iff.mp hG'
  obtain ⟨e, he⟩ := exists_inr_mem_supp_of_nontrivial hG''.1 hC
  obtain ⟨u, w, huw, hu, hw⟩ := inr_exists_two_inl_adj hG' e
  have huC : Sum.inl u ∈ C.supp :=
    mem_supp_of_walk_mem_support he (Walk.cons hu.symm .nil) (by simp)
  have hwC : Sum.inl w ∈ C.supp :=
    mem_supp_of_walk_mem_support he (Walk.cons hw.symm .nil) (by simp)
  have huw' : (⟨u, huC⟩ : VComp C) ≠ ⟨w, hwC⟩ := fun h ↦ huw (congrArg Subtype.val h)
  exact ⟨⟨u, huC⟩, ⟨w, hwC⟩, huw', ⟨huw', e, hu, hw⟩⟩

private lemma walk_project_vCompGraph {V E : Type*} {H : MultiHypergraph V E}
    {G' : SimpleGraph (H.verts ⊕ H.edges)} (hG' : G' ≤ H.leviGraph)
    {C : G'.ConnectedComponent} :
    ∀ (n : ℕ) {a₀ b₀ : H.verts} (ha₀ : Sum.inl a₀ ∈ C.supp) (hb₀ : Sum.inl b₀ ∈ C.supp)
      (p : G'.Walk (Sum.inl a₀) (Sum.inl b₀)),
      p.length ≤ n →
      ∃ q : (vCompGraph G' C).Walk ⟨a₀, ha₀⟩ ⟨b₀, hb₀⟩,
        ∀ z ∈ q.support, Sum.inl z.1 ∈ p.support := by
  intro n
  induction n with
  | zero =>
    intro a₀ b₀ ha₀ hb₀ p hlen
    cases p with
    | nil =>
      exact ⟨.nil, fun z hz ↦ by
        simp only [Walk.support_nil, List.mem_singleton] at hz; simp [hz]⟩
    | cons _ _ =>
      simp only [Walk.length_cons] at hlen
      omega
  | succ n ih =>
    intro a₀ b₀ ha₀ hb₀ p hlen
    cases p with
    | nil =>
      exact ⟨.nil, fun z hz ↦ by
        simp only [Walk.support_nil, List.mem_singleton] at hz; simp [hz]⟩
    | cons h1 p1 =>
      obtain ⟨e, rfl⟩ := le_levi_adj_inl hG' h1
      cases p1 with
      | cons h2 p2 =>
        obtain ⟨c, rfl⟩ := le_levi_adj_inr hG' h2
        have hcC : Sum.inl c ∈ C.supp :=
          mem_supp_of_walk_mem_support ha₀ (Walk.cons h1 (Walk.cons h2 p2)) (by simp)
        have hlen2 : p2.length ≤ n := by
          simp only [Walk.length_cons] at hlen
          omega
        obtain ⟨q2, hq2⟩ := ih hcC hb₀ p2 hlen2
        by_cases hac : a₀ = c
        · subst hac
          refine ⟨q2, fun w hw ↦ ?_⟩
          have hw' := hq2 w hw
          simp [hw']
        · have hac' : (⟨a₀, ha₀⟩ : VComp C) ≠ ⟨c, hcC⟩ := fun h ↦ hac (congrArg Subtype.val h)
          have hadj : (vCompGraph G' C).Adj ⟨a₀, ha₀⟩ ⟨c, hcC⟩ := ⟨hac', e, h1, h2.symm⟩
          refine ⟨Walk.cons hadj q2, fun w hw ↦ ?_⟩
          simp only [Walk.support_cons, List.mem_cons] at hw
          rcases hw with rfl | hw
          · simp
          · have hw' := hq2 w hw
            simp [hw']

private lemma vCompGraph_connected {V E : Type*} {H : MultiHypergraph V E}
    {G' : SimpleGraph (H.verts ⊕ H.edges)} (hG' : IsEulerIncidenceSubgraph H G')
    {C : G'.ConnectedComponent} (hC : C.supp.Nontrivial) :
    (vCompGraph G' C).Connected := by
  have hG'' := isEulerIncidenceSubgraph_iff.mp hG'
  obtain ⟨u₀, -, -, -⟩ := vCompGraph_exists_adj hG' hC
  have : Nonempty (VComp C) := ⟨u₀⟩
  refine ⟨fun a b ↦ ?_⟩
  have hreach : G'.Reachable (Sum.inl a.1) (Sum.inl b.1) := by
    rw [← ConnectedComponent.eq]
    have ha : Sum.inl a.1 ∈ C.supp := a.2
    have hb : Sum.inl b.1 ∈ C.supp := b.2
    rw [ConnectedComponent.mem_supp_iff] at ha hb
    exact ha.trans hb.symm
  obtain ⟨p⟩ := hreach
  obtain ⟨q, -⟩ := walk_project_vCompGraph hG''.1 p.length a.2 b.2 p le_rfl
  exact ⟨q⟩

private lemma vCompGraph_walk_lift {V E : Type*} {H : MultiHypergraph V E}
    {G' : SimpleGraph (H.verts ⊕ H.edges)} {C : G'.ConnectedComponent}
    {v a b : VComp C} (q : (vCompGraph G' C).Walk a b) (hv : v ∉ q.support) :
    ∃ p : G'.Walk (Sum.inl a.1) (Sum.inl b.1), Sum.inl v.1 ∉ p.support := by
  induction q with
  | nil =>
    rename_i a
    refine ⟨.nil, fun h ↦ hv ?_⟩
    simp only [Walk.support_nil, List.mem_singleton] at h ⊢
    exact Subtype.ext (Sum.inl.inj h)
  | cons hadj rest ih =>
    rename_i x y b
    have hxne : x ≠ v := fun h ↦ hv (by simp [h])
    have hrest : v ∉ rest.support := fun h ↦ hv (by simp [h])
    obtain ⟨_, e, hxe, hye⟩ := hadj
    obtain ⟨prest, hprest⟩ := ih hrest
    refine ⟨Walk.cons hxe (Walk.cons hye.symm prest), fun hmem ↦ ?_⟩
    simp only [Walk.support_cons, List.mem_cons] at hmem
    rcases hmem with h | h | h
    · exact hxne (Subtype.ext (Sum.inl.inj h.symm))
    · cases h
    · exact hprest h

private lemma vCompGraph_isCutVertex_iff {V E : Type*} {H : MultiHypergraph V E}
    {G' : SimpleGraph (H.verts ⊕ H.edges)} (hG' : IsEulerIncidenceSubgraph H G')
    {C : G'.ConnectedComponent} (hC : C.supp.Nontrivial) (v : VComp C) :
    (vCompGraph G' C).IsCutVertex v ↔ G'.IsCutVertex (Sum.inl v.1) := by
  classical
  have hG'' := isEulerIncidenceSubgraph_iff.mp hG'
  have hconn := vCompGraph_connected hG' hC
  constructor
  · intro hcut
    rw [SimpleGraph.isCutVertex_iff_exists_forall_walk_mem_support] at hcut ⊢
    obtain ⟨a, b, hav, hbv, _, hall⟩ := hcut
    refine ⟨Sum.inl a.1, Sum.inl b.1,
      fun h ↦ hav (Subtype.ext (Sum.inl.inj h)),
      fun h ↦ hbv (Subtype.ext (Sum.inl.inj h)), ?_, fun p ↦ ?_⟩
    · rw [← ConnectedComponent.eq]
      have ha : Sum.inl a.1 ∈ C.supp := a.2
      have hb : Sum.inl b.1 ∈ C.supp := b.2
      rw [ConnectedComponent.mem_supp_iff] at ha hb
      exact ha.trans hb.symm
    · by_contra hvp
      obtain ⟨q, hq⟩ := walk_project_vCompGraph hG''.1 p.length a.2 b.2 p le_rfl
      exact hvp (hq v (hall q))
  · intro hcut
    by_contra hnc
    rw [SimpleGraph.isCutVertex_iff_exists_forall_walk_mem_support] at hcut
    obtain ⟨x, y, hxv, hyv, ⟨pxy⟩, hall⟩ := hcut
    have hv_mem : Sum.inl v.1 ∈ pxy.support := hall pxy
    have hxC : x ∈ C.supp := by
      rw [ConnectedComponent.mem_supp_iff]
      have hvC : Sum.inl v.1 ∈ C.supp := v.2
      rw [ConnectedComponent.mem_supp_iff] at hvC
      exact (ConnectedComponent.eq.mpr (pxy.takeUntil (Sum.inl v.1) hv_mem).reachable).trans hvC
    have hyC : y ∈ C.supp := mem_supp_of_walk_mem_support hxC pxy pxy.end_mem_support
    have find_inl : ∀ z ∈ C.supp, z ≠ Sum.inl v.1 →
        ∃ a : VComp C, a ≠ v ∧ ∃ wz : G'.Walk z (Sum.inl a.1), Sum.inl v.1 ∉ wz.support := by
      intro z hzC hzv
      rcases z with u | e
      · exact ⟨⟨u, hzC⟩, fun h ↦ hzv (congrArg (Sum.inl ∘ Subtype.val) h), .nil,
          fun h ↦ hzv (List.mem_singleton.mp h).symm⟩
      · obtain ⟨u₁, u₂, hu₁₂, h1, h2⟩ := inr_exists_two_inl_adj hG' e
        by_cases hu1 : u₁ = v.1
        · have hu₂C : Sum.inl u₂ ∈ C.supp :=
            mem_supp_of_walk_mem_support hzC (Walk.cons h2.symm .nil) (by simp)
          refine ⟨⟨u₂, hu₂C⟩, fun h ↦ hu₁₂ (hu1.trans (congrArg Subtype.val h).symm),
            Walk.cons h2.symm .nil, fun h ↦ ?_⟩
          simp only [Walk.support_cons, Walk.support_nil, List.mem_cons,
            List.not_mem_nil, or_false] at h
          rcases h with h | h
          · cases h
          · exact hu₁₂ (hu1.trans (Sum.inl.inj h))
        · have hu₁C : Sum.inl u₁ ∈ C.supp :=
            mem_supp_of_walk_mem_support hzC (Walk.cons h1.symm .nil) (by simp)
          refine ⟨⟨u₁, hu₁C⟩, fun h ↦ hu1 (congrArg Subtype.val h),
            Walk.cons h1.symm .nil, fun h ↦ ?_⟩
          simp only [Walk.support_cons, Walk.support_nil, List.mem_cons,
            List.not_mem_nil, or_false] at h
          rcases h with h | h
          · cases h
          · exact hu1 (Sum.inl.inj h.symm)
    obtain ⟨a, hav, wx, hwx⟩ := find_inl x hxC hxv
    obtain ⟨b, hbv, wy, hwy⟩ := find_inl y hyC hyv
    obtain ⟨q, hq⟩ := (hconn.preconnected a b).exists_walk_notMem_support_of_not_isCutVertex
      hnc hav hbv
    obtain ⟨pab, hpab⟩ := vCompGraph_walk_lift q hq
    have hmem := hall ((wx.append pab).append wy.reverse)
    simp only [Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse] at hmem
    rcases hmem with (h | h) | h
    · exact hwx h
    · exact hpab h
    · exact hwy h

private lemma vCompGraph_ncard_le_noncut_inl {V E : Type*} {H : MultiHypergraph V E}
    {G' : SimpleGraph (H.verts ⊕ H.edges)} (hG' : IsEulerIncidenceSubgraph H G')
    {C : G'.ConnectedComponent} (hC : C.supp.Nontrivial) {B : Set (VComp C)}
    (hB : (vCompGraph G' C).IsBlock B) :
    B.ncard ≤ {v : H.verts | Sum.inl v ∈ C.supp ∧ ¬G'.IsCutVertex (Sum.inl v)}.ncard := by
  have : Finite (VComp C) := Subtype.finite
  have hle := ncard_block_le_ncard_not_isCutVertex (vCompGraph_connected hG' hC) hB
  have hmap : {v : VComp C | ¬(vCompGraph G' C).IsCutVertex v}.ncard ≤
      {v : H.verts | Sum.inl v ∈ C.supp ∧ ¬G'.IsCutVertex (Sum.inl v)}.ncard := by
    refine Set.ncard_le_ncard_of_injOn (fun v ↦ v.1) ?_ ?_ (Set.toFinite _)
    · intro v hv
      exact ⟨v.2, fun hcut ↦ hv ((vCompGraph_isCutVertex_iff hG' hC v).mpr hcut)⟩
    · intro u _ v _ huv
      exact Subtype.ext huv
  exact hle.trans hmap

/-- **Corollary `cor:noncut` (Part 1).** In any nontrivial connected component `C` of an
Euler-incidence subgraph `G'` of `H.leviGraph`, at least two `v`-vertices in `C` are not cut
vertices of `G'`. -/
theorem two_le_ncard_noncut_inl_of_isEulerIncidenceSubgraph {V E : Type*}
    {H : MultiHypergraph V E} {G' : SimpleGraph (H.verts ⊕ H.edges)}
    (hG' : IsEulerIncidenceSubgraph H G') {C : G'.ConnectedComponent} (hC : C.supp.Nontrivial) :
    2 ≤ {v : H.verts | Sum.inl v ∈ C.supp ∧ ¬G'.IsCutVertex (Sum.inl v)}.ncard := by
  have : Finite (VComp C) := Subtype.finite
  obtain ⟨u, w, huw, hadj⟩ := vCompGraph_exists_adj hG' hC
  obtain ⟨B, hB, huwB⟩ := hadj.exists_isBlock_superset_pair
  have h2 : 2 ≤ B.ncard := by
    have hpair : ({u, w} : Set (VComp C)).ncard = 2 := Set.ncard_pair huw
    rw [← hpair]
    exact Set.ncard_le_ncard huwB (Set.toFinite B)
  exact h2.trans (vCompGraph_ncard_le_noncut_inl hG' hC hB)

/-- **Corollary `cor:noncut` (Part 1, explicit witness form).** Any nontrivial connected
component `C` of an Euler-incidence subgraph `G'` contains two distinct `v`-vertices that are
not cut vertices of `G'`. -/
theorem exists_two_noncut_inl_of_isEulerIncidenceSubgraph {V E : Type*}
    {H : MultiHypergraph V E} {G' : SimpleGraph (H.verts ⊕ H.edges)}
    (hG' : IsEulerIncidenceSubgraph H G') {C : G'.ConnectedComponent} (hC : C.supp.Nontrivial) :
    ∃ u w : H.verts, u ≠ w ∧ Sum.inl u ∈ C.supp ∧ Sum.inl w ∈ C.supp ∧
      ¬G'.IsCutVertex (Sum.inl u) ∧ ¬G'.IsCutVertex (Sum.inl w) := by
  have hcard : 1 < {v : H.verts | Sum.inl v ∈ C.supp ∧ ¬G'.IsCutVertex (Sum.inl v)}.ncard := by
    have h2 := two_le_ncard_noncut_inl_of_isEulerIncidenceSubgraph hG' hC
    omega
  obtain ⟨u, hu, w, hw, huw⟩ := Set.one_lt_ncard_iff_nontrivial.mp hcard
  exact ⟨u, w, huw, hu.1, hw.1, hu.2, hw.2⟩

private lemma isCycle_rotate_one {W : Type*} {G : SimpleGraph W} {u v : W}
    (h : G.Adj u v) (q : G.Walk v u) (hc : (Walk.cons h q).IsCycle) :
    (Walk.cons h.symm q.reverse).IsCycle := by
  rw [Walk.cons_isCycle_iff] at hc ⊢
  refine ⟨hc.1.reverse, ?_⟩
  rw [Walk.edges_reverse, List.mem_reverse, Sym2.eq_swap]
  exact hc.2

private lemma exists_isCycle_inl_of_isCycle {V E : Type*} {H : MultiHypergraph V E}
    {G' : SimpleGraph (H.verts ⊕ H.edges)} (hG' : G' ≤ H.leviGraph)
    {C : G'.ConnectedComponent} {x : H.verts ⊕ H.edges} (hx : x ∈ C.supp)
    (c : G'.Walk x x) (hc : c.IsCycle) :
    ∃ (v₀ : H.verts) (c₀ : G'.Walk (Sum.inl v₀) (Sum.inl v₀)),
      Sum.inl v₀ ∈ C.supp ∧ c₀.IsCycle ∧ c₀.length = c.length := by
  cases c with
  | nil => exact False.elim (hc.not_nil .nil)
  | cons hadj rest =>
    rcases x with v₀ | e₀
    · exact ⟨v₀, Walk.cons hadj rest, hx, hc, rfl⟩
    · obtain ⟨v₀, rfl⟩ := le_levi_adj_inr hG' hadj
      have hv₀C : Sum.inl v₀ ∈ C.supp :=
        mem_supp_of_walk_mem_support hx (Walk.cons hadj .nil) (by simp)
      refine ⟨v₀, Walk.cons hadj.symm rest.reverse, hv₀C,
        isCycle_rotate_one hadj rest hc, ?_⟩
      simp

private lemma path_project_vCompGraph {V E : Type*} {H : MultiHypergraph V E}
    {G' : SimpleGraph (H.verts ⊕ H.edges)} (hG' : G' ≤ H.leviGraph)
    {C : G'.ConnectedComponent} :
    ∀ (m : ℕ) {a₀ b₀ : H.verts} (ha₀ : Sum.inl a₀ ∈ C.supp) (hb₀ : Sum.inl b₀ ∈ C.supp)
      (p : G'.Walk (Sum.inl a₀) (Sum.inl b₀)),
      p.IsPath → p.length = 2 * m →
      ∃ q : (vCompGraph G' C).Walk ⟨a₀, ha₀⟩ ⟨b₀, hb₀⟩,
        q.IsPath ∧ q.length = m ∧ ∀ z ∈ q.support, Sum.inl z.1 ∈ p.support := by
  intro m
  induction m with
  | zero =>
    intro a₀ b₀ ha₀ hb₀ p hp hlen
    cases p with
    | nil =>
      exact ⟨.nil, Walk.IsPath.nil, rfl, fun z hz ↦ by
        simp only [Walk.support_nil, List.mem_singleton] at hz; simp [hz]⟩
    | cons _ _ =>
      simp only [Walk.length_cons] at hlen
      omega
  | succ m ih =>
    intro a₀ b₀ ha₀ hb₀ p hp hlen
    cases p with
    | nil =>
      simp at hlen
    | cons h1 p1 =>
      obtain ⟨e, rfl⟩ := le_levi_adj_inl hG' h1
      cases p1 with
      | cons h2 p2 =>
        obtain ⟨c, rfl⟩ := le_levi_adj_inr hG' h2
        have hcC : Sum.inl c ∈ C.supp :=
          mem_supp_of_walk_mem_support ha₀ (Walk.cons h1 (Walk.cons h2 p2)) (by simp)
        have hp_nodup : (Walk.cons h1 (Walk.cons h2 p2)).support.Nodup := hp.support_nodup
        simp only [Walk.support_cons, List.nodup_cons, List.mem_cons, not_or] at hp_nodup
        have hp2_path : p2.IsPath :=
          ((Walk.cons_isPath_iff h2 p2).mp
            ((Walk.cons_isPath_iff h1 (Walk.cons h2 p2)).mp hp).1).1
        have hlen2 : p2.length = 2 * m := by
          simp only [Walk.length_cons] at hlen
          omega
        have hac : a₀ ≠ c := by
          intro hEq
          exact hp_nodup.1.2 (hEq ▸ p2.start_mem_support)
        obtain ⟨q2, hq2_path, hq2_len, hq2_supp⟩ := ih hcC hb₀ p2 hp2_path hlen2
        have ha_nmem : (⟨a₀, ha₀⟩ : VComp C) ∉ q2.support := by
          intro haq
          exact hp_nodup.1.2 (hq2_supp ⟨a₀, ha₀⟩ haq)
        have hac' : (⟨a₀, ha₀⟩ : VComp C) ≠ ⟨c, hcC⟩ := fun h ↦ hac (congrArg Subtype.val h)
        have hadj : (vCompGraph G' C).Adj ⟨a₀, ha₀⟩ ⟨c, hcC⟩ := ⟨hac', e, h1, h2.symm⟩
        refine ⟨Walk.cons hadj q2, hq2_path.cons ha_nmem, by simp [hq2_len], fun w hw ↦ ?_⟩
        simp only [Walk.support_cons, List.mem_cons] at hw
        rcases hw with rfl | hw
        · simp
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hq2_supp w hw))

private lemma isCycle_two_connected_induce_support {W : Type*} {G : SimpleGraph W}
    {u : W} (c : G.Walk u u) (hc : c.IsCycle) :
    (G.induce {w : W | w ∈ c.support}).Connected ∧
      ∀ z : ↑{w : W | w ∈ c.support}, ¬(G.induce {w : W | w ∈ c.support}).IsCutVertex z := by
  classical
  refine ⟨c.connected_induce_support, ?_⟩
  apply SimpleGraph.not_isCutVertex_induce_of_exists_walk
  intro x hx a ha b hb hax hbx
  let cx := c.rotate x hx
  have hcx_cyc : cx.IsCycle := by
    rw [Walk.isCycle_def]
    refine ⟨?_, ?_, ?_⟩
    · rw [Walk.isTrail_def, (c.rotate_edges x hx).nodup_iff]
      exact hc.isTrail.edges_nodup
    · intro hnil
      have : cx.Nil := hnil ▸ .nil
      exact hc.not_nil ((c.nil_rotate hx).mp this)
    · rw [(c.support_rotate x hx).nodup_iff]
      exact hc.support_nodup
  have hcx_supp : ∀ y, y ∈ cx.support ↔ y ∈ c.support := fun y ↦
    c.mem_support_rotate_iff x hx
  have ha' : a ∈ cx.support := (hcx_supp a).mpr ha
  have hb' : b ∈ cx.support := (hcx_supp b).mpr hb
  cases hcx : cx with
  | nil => exact False.elim (hcx_cyc.not_nil (by simp [hcx]))
  | cons hadj rest =>
    rename_i y
    have hcyc_cons : (Walk.cons hadj rest).IsCycle := hcx ▸ hcx_cyc
    have hrest_path : rest.IsPath := ((Walk.cons_isCycle_iff rest hadj).mp hcyc_cons).1
    have ha_rest : a ∈ rest.support := by
      rw [hcx, Walk.support_cons, List.mem_cons] at ha'
      rcases ha' with rfl | h
      · exact False.elim (hax rfl)
      · exact h
    have hb_rest : b ∈ rest.support := by
      rw [hcx, Walk.support_cons, List.mem_cons] at hb'
      rcases hb' with rfl | h
      · exact False.elim (hbx rfl)
      · exact h
    have htake_ne : ∀ {t : W} (ht : t ∈ rest.support), t ≠ x →
        ∀ z ∈ (rest.takeUntil t ht).support, z ≠ x := by
      intro t ht htx z hz
      have hpath_app : ((rest.takeUntil t ht).append (rest.dropUntil t ht)).IsPath := by
        rwa [rest.take_spec ht]
      exact hpath_app.ne_of_mem_support_of_append htx.symm hz
        (rest.dropUntil t ht).end_mem_support
    let p := (rest.takeUntil a ha_rest).reverse.append (rest.takeUntil b hb_rest)
    refine ⟨p, fun z hz ↦ ⟨(hcx_supp z).mp ?_, ?_⟩⟩
    · rw [hcx, Walk.support_cons]
      apply List.mem_cons_of_mem
      simp only [p, Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse] at hz
      rcases hz with hz | hz
      · exact rest.support_takeUntil_subset_support ha_rest hz
      · exact rest.support_takeUntil_subset_support hb_rest hz
    · simp only [p, Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse] at hz
      rcases hz with hz | hz
      · exact htake_ne ha_rest hax z hz
      · exact htake_ne hb_rest hbx z hz

private lemma isCycle_project_vCompGraph {V E : Type*} {H : MultiHypergraph V E}
    {G' : SimpleGraph (H.verts ⊕ H.edges)} (hG' : G' ≤ H.leviGraph)
    {C : G'.ConnectedComponent} {v₀ : H.verts} (hv₀ : Sum.inl v₀ ∈ C.supp)
    {c₀ : G'.Walk (Sum.inl v₀) (Sum.inl v₀)} (hc₀ : c₀.IsCycle)
    {k : ℕ} (hk : 3 ≤ k) (hlen : c₀.length = 2 * k) :
    ∃ (u : VComp C) (q : (vCompGraph G' C).Walk u u), q.IsCycle ∧ q.length = k := by
  classical
  cases c₀ with
  | nil => exact False.elim (hc₀.not_nil .nil)
  | cons h1 p1 =>
    obtain ⟨e1, rfl⟩ := le_levi_adj_inl hG' h1
    cases p1 with
    | cons h2 p2 =>
      obtain ⟨v₁, rfl⟩ := le_levi_adj_inr hG' h2
      have hv₁C : Sum.inl v₁ ∈ C.supp :=
        mem_supp_of_walk_mem_support hv₀ (Walk.cons h1 (Walk.cons h2 .nil)) (by simp)
      have hp1_path : (Walk.cons h2 p2).IsPath :=
        ((Walk.cons_isCycle_iff (Walk.cons h2 p2) h1).mp hc₀).1
      have hp2_path : p2.IsPath := ((Walk.cons_isPath_iff h2 p2).mp hp1_path).1
      have hp2_len : p2.length = 2 * (k - 1) := by
        rw [Walk.length_cons, Walk.length_cons] at hlen
        omega
      let u₀ : VComp C := ⟨v₀, hv₀⟩
      let u₁ : VComp C := ⟨v₁, hv₁C⟩
      obtain ⟨q2, hq2_path, hq2_len, -⟩ :=
        path_project_vCompGraph hG' (k - 1) hv₁C hv₀ p2 hp2_path hp2_len
      have hv₀₁ : v₀ ≠ v₁ := by
        intro hEq
        subst hEq
        have hnil : p2.Nil := hp2_path.nil_iff_eq.mpr rfl
        cases hnil
        simp at hp2_len
        omega
      have hu₀₁ : u₀ ≠ u₁ := fun h ↦ hv₀₁ (congrArg Subtype.val h)
      have hadj : (vCompGraph G' C).Adj u₀ u₁ := ⟨hu₀₁, e1, h1, h2.symm⟩
      have hedge : s(u₁, u₀) ∉ q2.edges := by
        intro hmem
        have hlen1 := hq2_path.length_eq_one_of_mem_edges hmem
        omega
      have hq_cyc : (Walk.cons hadj q2).IsCycle :=
        (Walk.cons_isCycle_iff q2 hadj).mpr ⟨hq2_path, by rwa [Sym2.eq_swap]⟩
      refine ⟨u₀, Walk.cons hadj q2, hq_cyc, ?_⟩
      rw [Walk.length_cons, hq2_len]
      omega

/-- **Corollary `cor:noncut` (Part 2).** If a nontrivial connected component `C` of an
Euler-incidence subgraph `G'` contains a cycle `c` of length `2 * k`, then at least `k`
`v`-vertices of `C` are not cut vertices of `G'`. -/
theorem le_ncard_noncut_inl_of_isCycle {V E : Type*} {H : MultiHypergraph V E}
    {G' : SimpleGraph (H.verts ⊕ H.edges)} (hG' : IsEulerIncidenceSubgraph H G')
    {C : G'.ConnectedComponent} (hC : C.supp.Nontrivial)
    {x : H.verts ⊕ H.edges} (hx : x ∈ C.supp) (c : G'.Walk x x) (hc : c.IsCycle)
    {k : ℕ} (hlen : c.length = 2 * k) :
    k ≤ {v : H.verts | Sum.inl v ∈ C.supp ∧ ¬G'.IsCutVertex (Sum.inl v)}.ncard := by
  classical
  have hG'' := isEulerIncidenceSubgraph_iff.mp hG'
  have h3 : 3 ≤ c.length := hc.three_le_length
  have hk2 : 2 ≤ k := by omega
  by_cases hk3 : 3 ≤ k
  · obtain ⟨v₀, c₀, hv₀, hc₀, hc₀len⟩ := exists_isCycle_inl_of_isCycle hG''.1 hx c hc
    obtain ⟨u, q, hq_cyc, hq_len⟩ :=
      isCycle_project_vCompGraph hG''.1 hv₀ hc₀ hk3 (hc₀len.trans hlen)
    obtain ⟨hq_conn, hq_nc⟩ := isCycle_two_connected_induce_support q hq_cyc
    have : Finite (VComp C) := Subtype.finite
    obtain ⟨B, hB, hsuppB⟩ := SimpleGraph.exists_isBlock_superset hq_conn hq_nc
    have hcard_supp : {w : VComp C | w ∈ q.support}.ncard = k := by
      have hset : {w : VComp C | w ∈ q.support} =
          (q.support.dropLast.toFinset : Set (VComp C)) := by
        ext w
        simp only [Set.mem_ofPred_eq, Finset.mem_coe, List.mem_toFinset]
        constructor
        · intro hw
          have hw' : w ∈ q.support.dropLast ++ [u] := by
            simpa [q.dropLast_support_concat] using hw
          rcases List.mem_append.mp hw' with h | h
          · exact h
          · rw [List.mem_singleton.mp h]
            cases hq_eq : q with
            | nil => exact False.elim (hq_cyc.not_nil (by simp [hq_eq]))
            | cons _ _ =>
              rw [Walk.support_cons, List.dropLast_cons_of_ne_nil (Walk.support_ne_nil _)]
              exact List.mem_cons_self
        · intro hw
          exact List.dropLast_subset _ hw
      have hnodup : q.support.dropLast.Nodup := hq_cyc.nodup_dropLast_support
      have hcard_list : q.support.dropLast.length = k := by
        rw [List.length_dropLast, q.length_support, hq_len]
        omega
      rw [hset, Set.ncard_coe_finset, List.toFinset_card_of_nodup hnodup, hcard_list]
    have hk_le_B : k ≤ B.ncard := by
      rw [← hcard_supp]
      exact Set.ncard_le_ncard hsuppB (Set.toFinite B)
    exact hk_le_B.trans (vCompGraph_ncard_le_noncut_inl hG' hC hB)
  · have hk_eq : k = 2 := by omega
    rw [hk_eq]
    exact two_le_ncard_noncut_inl_of_isEulerIncidenceSubgraph hG' hC

end IncidenceCutCorollary

end Papers.arxiv_2101_04561
