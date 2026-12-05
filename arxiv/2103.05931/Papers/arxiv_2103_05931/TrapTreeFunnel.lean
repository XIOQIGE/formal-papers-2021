module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. Inkulu, A. Singh, "Vertex Fault-Tolerant
   Spanners for Weighted Points in Polygonal Domains", arXiv:2103.05931,
   https://arxiv.org/abs/2103.05931. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_05931.TrapTree
public import Papers.arxiv_2103_05931.SleeveFunnel

import Mathlib.Analysis.Complex.Norm
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Topology.MetricSpace.Intrinsic.Basic

/-!
# Vertical Splits and Funnel Right-Triangle Inequality on `TrapTreeRegion`

This module builds on `TrapTree.lean` and `SleeveFunnel.lean` to establish:

1. **Vertical trapezoid splitting (`TrapTreeRegion.splitTrapLeft`,
   `TrapTreeRegion.splitTrapRight`)**: splitting any trapezoid `τ` at an interior abscissa
   `xCut ∈ (xL, xR)` yields two geodesically convex `TrapTreeRegion`s meeting in
   `(R.trap τ).chord xCut`.
2. **Funnel right-triangle inequality (`TrapTreeRegion.funnel_right_triangle_bound`)**: for any
   vertical chord `ℓ = (R.trap τ_end).chord xℓ`, any `p ∈ R.region`, any geodesic projection `pℓ`
   of `p` onto `ℓ`, and any `r ∈ ℓ`,
   `3 * geodesicDist R.region p pℓ + dist pℓ.1 r.1 ≤ √10 * geodesicDist R.region p r`.
-/

public section

open scoped BigOperators ENNReal

namespace Papers.arxiv_2103_05931

/-! ### 1. Left/Right Side Vertices and Interior Vertical Splitting -/

section VerticalSplit

/-- Union of all tree components attached to `τ` via left portals (`R.rightAdj u τ`). -/
def TrapTreeRegion.leftSideVerts (R : TrapTreeRegion) (τ : R.V) : Set R.V :=
  {w : R.V | ∃ u : R.V, R.rightAdj u τ ∧ (R.graph.deleteEdges {s(u, τ)}).Reachable u w}

/-- Union of all tree components attached to `τ` via right portals (`R.rightAdj τ v`). -/
def TrapTreeRegion.rightSideVerts (R : TrapTreeRegion) (τ : R.V) : Set R.V :=
  {w : R.V | ∃ v : R.V, R.rightAdj τ v ∧ (R.graph.deleteEdges {s(τ, v)}).Reachable v w}

theorem TrapTreeRegion.mem_leftSideVerts_iff (R : TrapTreeRegion) (τ w : R.V) :
    w ∈ R.leftSideVerts τ ↔
      ∃ u : R.V, R.rightAdj u τ ∧ (R.graph.deleteEdges {s(u, τ)}).Reachable u w := by rfl

theorem TrapTreeRegion.mem_rightSideVerts_iff (R : TrapTreeRegion) (τ w : R.V) :
    w ∈ R.rightSideVerts τ ↔
      ∃ v : R.V, R.rightAdj τ v ∧ (R.graph.deleteEdges {s(τ, v)}).Reachable v w := by rfl

theorem TrapTreeRegion.leftSideVerts_disjoint_rightSideVerts (R : TrapTreeRegion) (τ : R.V) :
    Disjoint (R.leftSideVerts τ) (R.rightSideVerts τ) := by
  rw [Set.disjoint_left]
  rintro w ⟨u, hu, hwu⟩ ⟨v, hv, hwv⟩
  have hne : u ≠ v := fun h ↦ by subst h; exact R.rightAdj_asymm hu hv
  have hadj_u : R.graph.Adj u τ := (R.graph_adj_iff u τ).mpr (Or.inl hu)
  have hadj_v : R.graph.Adj τ v := (R.graph_adj_iff τ v).mpr (Or.inl hv)
  have hnotτ_u : ¬ (R.graph.deleteEdges {s(u, τ)}).Reachable u τ :=
    SimpleGraph.isBridge_iff.mp (isBridge_of_isTree R.isTree_graph hadj_u)
  have hnotτ_v : ¬ (R.graph.deleteEdges {s(τ, v)}).Reachable v τ := fun hr ↦
    (SimpleGraph.isBridge_iff.mp (isBridge_of_isTree R.isTree_graph hadj_v)) hr.symm
  have hτv : (R.graph.deleteEdges {s(u, τ)}).Adj τ v := by
    rw [SimpleGraph.deleteEdges_adj]
    refine ⟨hadj_v, ?_⟩
    intro hmem
    rw [Set.mem_singleton_iff, Sym2.eq_iff] at hmem
    rcases hmem with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact R.rightAdj_asymm hu (h1 ▸ h2 ▸ hv)
    · exact hne h2.symm
  obtain ⟨pvw⟩ := hwv
  have hpvw_no_τ : τ ∉ pvw.support := fun hτ ↦
    hnotτ_v ⟨pvw.takeUntil τ hτ⟩
  have hpvw_in : (R.graph.deleteEdges {s(u, τ)}).Reachable v w := by
    refine ⟨pvw.transfer (R.graph.deleteEdges {s(u, τ)}) ?_⟩
    intro e he
    rw [SimpleGraph.edgeSet_deleteEdges, Set.mem_sdiff]
    refine ⟨SimpleGraph.edgeSet_mono (SimpleGraph.deleteEdges_le {s(τ, v)})
      (pvw.edges_subset_edgeSet he), ?_⟩
    intro heq
    rw [Set.mem_singleton_iff] at heq
    subst heq
    exact hpvw_no_τ (SimpleGraph.Walk.snd_mem_support_of_mem_edges pvw he)
  exact hnotτ_u (hwu.trans (hpvw_in.symm.trans hτv.symm.reachable))

theorem TrapTreeRegion.not_mem_leftSideVerts_self (R : TrapTreeRegion) (τ : R.V) :
    τ ∉ R.leftSideVerts τ := by
  rintro ⟨u, hu, hru⟩
  have hadj : R.graph.Adj u τ := (R.graph_adj_iff u τ).mpr (Or.inl hu)
  exact SimpleGraph.isBridge_iff.mp (isBridge_of_isTree R.isTree_graph hadj) hru

theorem TrapTreeRegion.not_mem_rightSideVerts_self (R : TrapTreeRegion) (τ : R.V) :
    τ ∉ R.rightSideVerts τ := by
  rintro ⟨v, hv, hrv⟩
  have hadj : R.graph.Adj τ v := (R.graph_adj_iff τ v).mpr (Or.inl hv)
  exact SimpleGraph.isBridge_iff.mp (isBridge_of_isTree R.isTree_graph hadj) hrv.symm

theorem TrapTreeRegion.left_union_self_union_right (R : TrapTreeRegion) (τ : R.V) :
    R.leftSideVerts τ ∪ {τ} ∪ R.rightSideVerts τ = Set.univ := by
  ext w
  simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_univ, iff_true]
  by_cases hw : w = τ
  · exact Or.inl (Or.inr hw)
  · obtain ⟨p⟩ := R.isTree_graph.connected τ w
    let q := p.toPath
    cases hq : q.1 with
    | nil => exact absurd rfl hw
    | @cons _ nxt _ hadj rest =>
      have hnoτ : τ ∉ rest.support := by
        have hnd := q.2.support_nodup
        rw [hq, SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
        exact hnd.1
      have hreach : (R.graph.deleteEdges {s(τ, nxt)}).Reachable nxt w := by
        refine ⟨rest.transfer _ fun e he ↦ ?_⟩
        rw [SimpleGraph.edgeSet_deleteEdges, Set.mem_sdiff]
        refine ⟨rest.edges_subset_edgeSet he, ?_⟩
        intro heq
        rw [Set.mem_singleton_iff] at heq; subst heq
        exact hnoτ (SimpleGraph.Walk.fst_mem_support_of_mem_edges rest he)
      rcases (R.graph_adj_iff τ nxt).mp hadj with hr | hl
      · exact Or.inr ⟨nxt, hr, hreach⟩
      · rw [Sym2.eq_swap] at hreach
        exact Or.inl (Or.inl ⟨nxt, hl, hreach⟩)

theorem TrapTreeRegion.connected_insert_leftSideVerts (R : TrapTreeRegion) (τ : R.V) :
    (R.graph.induce (insert τ (R.leftSideVerts τ))).Connected := by
  have hne : Nonempty ↥(insert τ (R.leftSideVerts τ)) := ⟨⟨τ, Set.mem_insert _ _⟩⟩
  refine SimpleGraph.Connected.mk fun a b ↦ ?_
  have htoτ : ∀ x : ↥(insert τ (R.leftSideVerts τ)),
      (R.graph.induce (insert τ (R.leftSideVerts τ))).Reachable ⟨τ, Set.mem_insert _ _⟩ x := by
    intro x
    rcases x.2 with hxτ | ⟨u, hu, hux⟩
    · have hxeq : (⟨τ, Set.mem_insert _ _⟩ : ↥(insert τ (R.leftSideVerts τ))) = x :=
        Subtype.ext hxτ.symm
      rw [hxeq]
    · have hadj : R.graph.Adj u τ := (R.graph_adj_iff u τ).mpr (Or.inl hu)
      have hconn_u := (tree_deleteEdge_components R.isTree_graph hadj).2.2.1
      obtain ⟨w⟩ := hconn_u ⟨u, SimpleGraph.Reachable.refl _⟩ ⟨x.1, hux⟩
      let wG := w.map (SimpleGraph.Embedding.induce (G := R.graph) _).toHom
      let wL : (R.graph.induce (insert τ (R.leftSideVerts τ))).Walk
          ⟨u, Or.inr ⟨u, hu, SimpleGraph.Reachable.refl _⟩⟩ x :=
        wG.induce (insert τ (R.leftSideVerts τ)) (fun y hy ↦ by
          dsimp only [wG] at hy
          rw [SimpleGraph.Walk.support_map] at hy
          obtain ⟨z, _, rfl⟩ := List.mem_map.mp hy
          exact Or.inr ⟨u, hu, z.2⟩)
      have hadj' : (R.graph.induce (insert τ (R.leftSideVerts τ))).Adj
          ⟨τ, Set.mem_insert _ _⟩ ⟨u, Or.inr ⟨u, hu, SimpleGraph.Reachable.refl _⟩⟩ := hadj.symm
      exact ⟨SimpleGraph.Walk.cons hadj' wL⟩
  exact (htoτ a).symm.trans (htoτ b)

theorem TrapTreeRegion.connected_insert_rightSideVerts (R : TrapTreeRegion) (τ : R.V) :
    (R.graph.induce (insert τ (R.rightSideVerts τ))).Connected := by
  have hne : Nonempty ↥(insert τ (R.rightSideVerts τ)) := ⟨⟨τ, Set.mem_insert _ _⟩⟩
  refine SimpleGraph.Connected.mk fun a b ↦ ?_
  have htoτ : ∀ x : ↥(insert τ (R.rightSideVerts τ)),
      (R.graph.induce (insert τ (R.rightSideVerts τ))).Reachable ⟨τ, Set.mem_insert _ _⟩ x := by
    intro x
    rcases x.2 with hxτ | ⟨v, hv, hvx⟩
    · have hxeq : (⟨τ, Set.mem_insert _ _⟩ : ↥(insert τ (R.rightSideVerts τ))) = x :=
        Subtype.ext hxτ.symm
      rw [hxeq]
    · have hadj : R.graph.Adj τ v := (R.graph_adj_iff τ v).mpr (Or.inl hv)
      have hconn_v := (tree_deleteEdge_components R.isTree_graph hadj).2.2.2.1
      obtain ⟨w⟩ := hconn_v ⟨v, SimpleGraph.Reachable.refl _⟩ ⟨x.1, hvx⟩
      let wG := w.map (SimpleGraph.Embedding.induce (G := R.graph) _).toHom
      let wR : (R.graph.induce (insert τ (R.rightSideVerts τ))).Walk
          ⟨v, Or.inr ⟨v, hv, SimpleGraph.Reachable.refl _⟩⟩ x :=
        wG.induce (insert τ (R.rightSideVerts τ)) (fun y hy ↦ by
          dsimp only [wG] at hy
          rw [SimpleGraph.Walk.support_map] at hy
          obtain ⟨z, _, rfl⟩ := List.mem_map.mp hy
          exact Or.inr ⟨v, hv, z.2⟩)
      have hadj' : (R.graph.induce (insert τ (R.rightSideVerts τ))).Adj
          ⟨τ, Set.mem_insert _ _⟩ ⟨v, Or.inr ⟨v, hv, SimpleGraph.Reachable.refl _⟩⟩ := hadj
      exact ⟨SimpleGraph.Walk.cons hadj' wR⟩
  exact (htoτ a).symm.trans (htoτ b)

private lemma walk_induce_support_mem {V : Type*} {G : SimpleGraph V} {S : Set V} {a b : S}
    (w : (G.induce S).Walk a b) {x : V}
    (hx : x ∈ (w.map (SimpleGraph.Embedding.induce (G := G) S).toHom).support) : x ∈ S := by
  rw [SimpleGraph.Walk.support_map] at hx
  obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
  exact y.2

private lemma trapTreeGraphOf_induce_eq (R : TrapTreeRegion) (S : Set R.V)
    (trapS : S → ClosedVertTrap)
    (hright_x : ∀ {u v : S}, R.rightAdj u.1 v.1 → (trapS u).xR = (trapS v).xL) :
    trapTreeGraphOf trapS (fun u v : S ↦ R.rightAdj u.1 v.1) hright_x = R.graph.induce S := by
  ext u v
  simp only [trapTreeGraphOf_adj_iff, SimpleGraph.induce_adj, R.graph_adj_iff]

/-- Left half `TrapTreeRegion` obtained by splitting trapezoid `τ` at `xCut ∈ (xL, xR)`. -/
noncomputable def TrapTreeRegion.splitTrapLeft (R : TrapTreeRegion) (τ : R.V) (xCut : ℝ)
    (hL : (R.trap τ).xL < xCut) (hR : xCut < (R.trap τ).xR) : TrapTreeRegion := by
  classical
  let VL : Set R.V := insert τ (R.leftSideVerts τ)
  let _ : Fintype VL := Fintype.ofFinite VL
  let trapL : VL → ClosedVertTrap := fun v ↦
    if v.1 = τ then (R.trap τ).splitLeft xCut hL hR else R.trap v.1
  have hno_out : ∀ {u v : VL}, R.rightAdj u.1 v.1 → u.1 ≠ τ := by
    intro u v huv huτ
    rw [huτ] at huv
    rcases v.2 with hvτ | hvL
    · exact (R.trap τ).hx.ne (R.rightAdj_x (hvτ ▸ huv)).symm
    · exact Set.disjoint_left.mp (R.leftSideVerts_disjoint_rightSideVerts τ) hvL
        ⟨v.1, huv, SimpleGraph.Reachable.refl _⟩
  have hright_x : ∀ {u v : VL}, R.rightAdj u.1 v.1 → (trapL u).xR = (trapL v).xL := by
    intro u v huv
    have hu : u.1 ≠ τ := hno_out huv
    dsimp only [trapL]
    simp only [hu, ↓reduceIte]
    by_cases hv : v.1 = τ
    · simp only [hv, ↓reduceIte, ClosedVertTrap.splitLeft_xL]
      exact hv ▸ R.rightAdj_x huv
    · simp only [hv, ↓reduceIte]
      exact R.rightAdj_x huv
  have hright_ne : ∀ {u v : VL}, R.rightAdj u.1 v.1 →
      max ((trapL u).yBot (trapL u).xR) ((trapL v).yBot (trapL v).xL) ≤
        min ((trapL u).yTop (trapL u).xR) ((trapL v).yTop (trapL v).xL) := by
    intro u v huv
    have hu : u.1 ≠ τ := hno_out huv
    dsimp only [trapL]
    simp only [hu, ↓reduceIte]
    by_cases hv : v.1 = τ
    · simp only [hv, ↓reduceIte, ClosedVertTrap.splitLeft_xL, ClosedVertTrap.splitLeft_yBot,
        ClosedVertTrap.splitLeft_yTop]
      exact hv ▸ R.rightAdj_nonempty huv
    · simp only [hv, ↓reduceIte]
      exact R.rightAdj_nonempty huv
  have hGeq := trapTreeGraphOf_induce_eq R VL trapL hright_x
  refine
    { V := VL
      trap := trapL
      rightAdj := fun u v ↦ R.rightAdj u.1 v.1
      rightAdj_x := hright_x
      rightAdj_nonempty := hright_ne
      isTree :=
        hGeq ▸ isTree_induce_of_connected R.isTree_graph (R.connected_insert_leftSideVerts τ)
      leftDeg_le_two := fun v ↦ ?_
      rightDeg_le_two := fun u ↦ ?_
      star_preconnected := fun z ↦ ?_ }
  · calc {u : VL | R.rightAdj u.1 v.1}.ncard
        = (Subtype.val '' {u : VL | R.rightAdj u.1 v.1}).ncard :=
          (Set.ncard_image_of_injective _ Subtype.val_injective).symm
      _ ≤ {u : R.V | R.rightAdj u v.1}.ncard :=
          Set.ncard_le_ncard (by rintro _ ⟨u, hu, rfl⟩; exact hu) (Set.toFinite _)
      _ ≤ 2 := R.leftDeg_le_two v.1
  · calc {v : VL | R.rightAdj u.1 v.1}.ncard
        = (Subtype.val '' {v : VL | R.rightAdj u.1 v.1}).ncard :=
          (Set.ncard_image_of_injective _ Subtype.val_injective).symm
      _ ≤ {v : R.V | R.rightAdj u.1 v}.ncard :=
          Set.ncard_le_ncard (by rintro _ ⟨v, hv, rfl⟩; exact hv) (Set.toFinite _)
      _ ≤ 2 := R.rightDeg_le_two u.1
  · rw [hGeq]
    intro a b
    have hsub : ∀ x : VL, z ∈ (trapL x).toSet → z ∈ (R.trap x.1).toSet := by
      intro x hx
      dsimp only [trapL] at hx
      by_cases h : x.1 = τ
      · simp only [h, ↓reduceIte] at hx
        rw [h, ← (R.trap τ).splitLeft_union_splitRight xCut hL hR]
        exact Or.inl hx
      · simp only [h, ↓reduceIte] at hx; exact hx
    have hpre := tree_inter_preconnected R.isTree_graph
      (R.connected_insert_leftSideVerts τ).preconnected (R.star_preconnected_graph z)
    obtain ⟨w⟩ := hpre ⟨a.1.1, a.1.2, hsub a.1 a.2⟩ ⟨b.1.1, b.1.2, hsub b.1 b.2⟩
    let p := w.toPath
    have hmem_L : ∀ x ∈ p.1.support, z ∈ (trapL ⟨x.1, x.2.1⟩).toSet := by
      intro x hx
      by_cases hxτ : x.1 = τ
      · dsimp only [trapL]
        simp only [hxτ, ↓reduceIte]
        have hzτ : z ∈ (R.trap τ).toSet := hxτ ▸ x.2.2
        have hzτ' := (ClosedVertTrap.mem_toSet_iff (R.trap τ) z).mp hzτ
        suffices hzre : z.re ≤ xCut by
          rw [ClosedVertTrap.mem_toSet_iff, ClosedVertTrap.splitLeft_xL,
            ClosedVertTrap.splitLeft_xR, ClosedVertTrap.splitLeft_yBot,
            ClosedVertTrap.splitLeft_yTop]
          exact ⟨hzτ'.1, hzre, hzτ'.2.2.1, hzτ'.2.2.2⟩
        by_cases haτ : a.1.1 = τ
        · have ha2 : z ∈ (trapL a.1).toSet := a.2
          simp only [trapL, haτ, ↓reduceIte] at ha2
          have hre := ((ClosedVertTrap.mem_toSet_iff _ z).mp ha2).2.1
          rwa [ClosedVertTrap.splitLeft_xR] at hre
        · by_cases hbτ : b.1.1 = τ
          · have hb2 : z ∈ (trapL b.1).toSet := b.2
            simp only [trapL, hbτ, ↓reduceIte] at hb2
            have hre := ((ClosedVertTrap.mem_toSet_iff _ z).mp hb2).2.1
            rwa [ClosedVertTrap.splitLeft_xR] at hre
          · have hne_ax : (⟨a.1.1, a.1.2, hsub a.1 a.2⟩ : _) ≠ x := fun h ↦ haτ (by
              exact (congrArg Subtype.val h).trans hxτ)
            have hstep_from_x : ∀ {u v : ↥(VL ∩ {v : R.V | z ∈ (R.trap v).toSet})}
                (q : (R.graph.induce _).Walk u v), u ≠ v →
                ∃ nbr : ↥(VL ∩ {v : R.V | z ∈ (R.trap v).toSet}), R.graph.Adj u.1 nbr.1 := by
              intro u v q hne
              cases q with
              | nil => exact absurd rfl hne
              | @cons _ nbr _ hadj _ => exact ⟨nbr, hadj⟩
            obtain ⟨nbr, hadj⟩ := hstep_from_x (p.1.takeUntil x hx).reverse hne_ax.symm
            rcases (R.graph_adj_iff nbr.1 τ).mp (hxτ ▸ hadj.symm) with hru | hrv
            · have h1 : z ∈ R.portal nbr.1 τ :=
                (R.mem_portal_iff nbr.1 τ z).mpr ⟨nbr.2.2, hzτ⟩
              have hre : z.re = (R.trap τ).xL :=
                ((ClosedVertTrap.mem_chord_iff _ _ z).mp (R.portal_subset_chord_left hru h1)).1
              linarith
            · exact absurd (hno_out (u := ⟨τ, Set.mem_insert _ _⟩) (v := ⟨nbr.1, nbr.2.1⟩) hrv)
                (not_not.mpr rfl)
      · dsimp only [trapL]; simp only [hxτ, ↓reduceIte]; exact x.2.2
    have hmap : ∀ {x y : ↥(VL ∩ {v : R.V | z ∈ (R.trap v).toSet})}
        (walk : (R.graph.induce (VL ∩ {v : R.V | z ∈ (R.trap v).toSet})).Walk x y)
        (hx : z ∈ (trapL ⟨x.1, x.2.1⟩).toSet) (hy : z ∈ (trapL ⟨y.1, y.2.1⟩).toSet)
        (hall : ∀ u ∈ walk.support, z ∈ (trapL ⟨u.1, u.2.1⟩).toSet),
        ((R.graph.induce VL).induce {v : VL | z ∈ (trapL v).toSet}).Walk
          ⟨⟨x.1, x.2.1⟩, hx⟩ ⟨⟨y.1, y.2.1⟩, hy⟩ := by
      intro x y walk
      induction walk with
      | nil => intro hx hy _; exact SimpleGraph.Walk.nil
      | @cons x y c hadj rest ih =>
        intro hx hc hall
        have hy_supp : y ∈ (SimpleGraph.Walk.cons hadj rest).support := by
          rw [SimpleGraph.Walk.support_cons]
          exact List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support _)
        have hy : z ∈ (trapL ⟨y.1, y.2.1⟩).toSet := hall y hy_supp
        have hadj' : ((R.graph.induce VL).induce {v : VL | z ∈ (trapL v).toSet}).Adj
            ⟨⟨x.1, x.2.1⟩, hx⟩ ⟨⟨y.1, y.2.1⟩, hy⟩ := hadj
        exact SimpleGraph.Walk.cons hadj' (ih hy hc fun u hu ↦
          hall u (by rw [SimpleGraph.Walk.support_cons]; exact List.mem_cons_of_mem _ hu))
    exact ⟨hmap p.1 a.2 b.2 hmem_L⟩

/-- Right half `TrapTreeRegion` obtained by splitting trapezoid `τ` at `xCut ∈ (xL, xR)`. -/
noncomputable def TrapTreeRegion.splitTrapRight (R : TrapTreeRegion) (τ : R.V) (xCut : ℝ)
    (hL : (R.trap τ).xL < xCut) (hR : xCut < (R.trap τ).xR) : TrapTreeRegion := by
  classical
  let VR : Set R.V := insert τ (R.rightSideVerts τ)
  let _ : Fintype VR := Fintype.ofFinite VR
  let trapR : VR → ClosedVertTrap := fun v ↦
    if v.1 = τ then (R.trap τ).splitRight xCut hL hR else R.trap v.1
  have hno_in : ∀ {u v : VR}, R.rightAdj u.1 v.1 → v.1 ≠ τ := by
    intro u v huv hvτ
    rw [hvτ] at huv
    rcases u.2 with huτ | huR
    · exact (R.trap τ).hx.ne (R.rightAdj_x (huτ ▸ huv)).symm
    · exact Set.disjoint_left.mp (R.leftSideVerts_disjoint_rightSideVerts τ)
        ⟨u.1, huv, SimpleGraph.Reachable.refl _⟩ huR
  have hright_x : ∀ {u v : VR}, R.rightAdj u.1 v.1 → (trapR u).xR = (trapR v).xL := by
    intro u v huv
    have hv : v.1 ≠ τ := hno_in huv
    dsimp only [trapR]
    simp only [hv, ↓reduceIte]
    by_cases hu : u.1 = τ
    · simp only [hu, ↓reduceIte, ClosedVertTrap.splitRight_xR]
      exact hu ▸ R.rightAdj_x huv
    · simp only [hu, ↓reduceIte]
      exact R.rightAdj_x huv
  have hright_ne : ∀ {u v : VR}, R.rightAdj u.1 v.1 →
      max ((trapR u).yBot (trapR u).xR) ((trapR v).yBot (trapR v).xL) ≤
        min ((trapR u).yTop (trapR u).xR) ((trapR v).yTop (trapR v).xL) := by
    intro u v huv
    have hv : v.1 ≠ τ := hno_in huv
    dsimp only [trapR]
    simp only [hv, ↓reduceIte]
    by_cases hu : u.1 = τ
    · simp only [hu, ↓reduceIte, ClosedVertTrap.splitRight_xR, ClosedVertTrap.splitRight_yBot,
        ClosedVertTrap.splitRight_yTop]
      exact hu ▸ R.rightAdj_nonempty huv
    · simp only [hu, ↓reduceIte]
      exact R.rightAdj_nonempty huv
  have hGeq := trapTreeGraphOf_induce_eq R VR trapR hright_x
  refine
    { V := VR
      trap := trapR
      rightAdj := fun u v ↦ R.rightAdj u.1 v.1
      rightAdj_x := hright_x
      rightAdj_nonempty := hright_ne
      isTree :=
        hGeq ▸ isTree_induce_of_connected R.isTree_graph (R.connected_insert_rightSideVerts τ)
      leftDeg_le_two := fun v ↦ ?_
      rightDeg_le_two := fun u ↦ ?_
      star_preconnected := fun z ↦ ?_ }
  · calc {u : VR | R.rightAdj u.1 v.1}.ncard
        = (Subtype.val '' {u : VR | R.rightAdj u.1 v.1}).ncard :=
          (Set.ncard_image_of_injective _ Subtype.val_injective).symm
      _ ≤ {u : R.V | R.rightAdj u v.1}.ncard :=
          Set.ncard_le_ncard (by rintro _ ⟨u, hu, rfl⟩; exact hu) (Set.toFinite _)
      _ ≤ 2 := R.leftDeg_le_two v.1
  · calc {v : VR | R.rightAdj u.1 v.1}.ncard
        = (Subtype.val '' {v : VR | R.rightAdj u.1 v.1}).ncard :=
          (Set.ncard_image_of_injective _ Subtype.val_injective).symm
      _ ≤ {v : R.V | R.rightAdj u.1 v}.ncard :=
          Set.ncard_le_ncard (by rintro _ ⟨v, hv, rfl⟩; exact hv) (Set.toFinite _)
      _ ≤ 2 := R.rightDeg_le_two u.1
  · rw [hGeq]
    intro a b
    have hsub : ∀ x : VR, z ∈ (trapR x).toSet → z ∈ (R.trap x.1).toSet := by
      intro x hx
      dsimp only [trapR] at hx
      by_cases h : x.1 = τ
      · simp only [h, ↓reduceIte] at hx
        rw [h, ← (R.trap τ).splitLeft_union_splitRight xCut hL hR]
        exact Or.inr hx
      · simp only [h, ↓reduceIte] at hx; exact hx
    have hpre := tree_inter_preconnected R.isTree_graph
      (R.connected_insert_rightSideVerts τ).preconnected (R.star_preconnected_graph z)
    obtain ⟨w⟩ := hpre ⟨a.1.1, a.1.2, hsub a.1 a.2⟩ ⟨b.1.1, b.1.2, hsub b.1 b.2⟩
    let p := w.toPath
    have hmem_R : ∀ x ∈ p.1.support, z ∈ (trapR ⟨x.1, x.2.1⟩).toSet := by
      intro x hx
      by_cases hxτ : x.1 = τ
      · dsimp only [trapR]
        simp only [hxτ, ↓reduceIte]
        have hzτ : z ∈ (R.trap τ).toSet := hxτ ▸ x.2.2
        have hzτ' := (ClosedVertTrap.mem_toSet_iff (R.trap τ) z).mp hzτ
        suffices hzre : xCut ≤ z.re by
          rw [ClosedVertTrap.mem_toSet_iff, ClosedVertTrap.splitRight_xL,
            ClosedVertTrap.splitRight_xR, ClosedVertTrap.splitRight_yBot,
            ClosedVertTrap.splitRight_yTop]
          exact ⟨hzre, hzτ'.2.1, hzτ'.2.2.1, hzτ'.2.2.2⟩
        by_cases haτ : a.1.1 = τ
        · have ha2 : z ∈ (trapR a.1).toSet := a.2
          simp only [trapR, haτ, ↓reduceIte] at ha2
          have hre := ((ClosedVertTrap.mem_toSet_iff _ z).mp ha2).1
          rwa [ClosedVertTrap.splitRight_xL] at hre
        · by_cases hbτ : b.1.1 = τ
          · have hb2 : z ∈ (trapR b.1).toSet := b.2
            simp only [trapR, hbτ, ↓reduceIte] at hb2
            have hre := ((ClosedVertTrap.mem_toSet_iff _ z).mp hb2).1
            rwa [ClosedVertTrap.splitRight_xL] at hre
          · have hne_ax : (⟨a.1.1, a.1.2, hsub a.1 a.2⟩ : _) ≠ x := fun h ↦ haτ (by
              exact (congrArg Subtype.val h).trans hxτ)
            have hstep_from_x : ∀ {u v : ↥(VR ∩ {v : R.V | z ∈ (R.trap v).toSet})}
                (q : (R.graph.induce _).Walk u v), u ≠ v →
                ∃ nbr : ↥(VR ∩ {v : R.V | z ∈ (R.trap v).toSet}), R.graph.Adj u.1 nbr.1 := by
              intro u v q hne
              cases q with
              | nil => exact absurd rfl hne
              | @cons _ nbr _ hadj _ => exact ⟨nbr, hadj⟩
            obtain ⟨nbr, hadj⟩ := hstep_from_x (p.1.takeUntil x hx).reverse hne_ax.symm
            rcases (R.graph_adj_iff nbr.1 τ).mp (hxτ ▸ hadj.symm) with hru | hrv
            · exact absurd (hno_in (u := ⟨nbr.1, nbr.2.1⟩) (v := ⟨τ, Set.mem_insert _ _⟩) hru)
                (not_not.mpr rfl)
            · have h1 : z ∈ R.portal τ nbr.1 :=
                (R.mem_portal_iff τ nbr.1 z).mpr ⟨hzτ, nbr.2.2⟩
              have hre : z.re = (R.trap τ).xR :=
                ((ClosedVertTrap.mem_chord_iff _ _ z).mp (R.portal_subset_chord_right hrv h1)).1
              linarith
      · dsimp only [trapR]; simp only [hxτ, ↓reduceIte]; exact x.2.2
    have hmap : ∀ {x y : ↥(VR ∩ {v : R.V | z ∈ (R.trap v).toSet})}
        (walk : (R.graph.induce (VR ∩ {v : R.V | z ∈ (R.trap v).toSet})).Walk x y)
        (hx : z ∈ (trapR ⟨x.1, x.2.1⟩).toSet) (hy : z ∈ (trapR ⟨y.1, y.2.1⟩).toSet)
        (hall : ∀ u ∈ walk.support, z ∈ (trapR ⟨u.1, u.2.1⟩).toSet),
        ((R.graph.induce VR).induce {v : VR | z ∈ (trapR v).toSet}).Walk
          ⟨⟨x.1, x.2.1⟩, hx⟩ ⟨⟨y.1, y.2.1⟩, hy⟩ := by
      intro x y walk
      induction walk with
      | nil => intro hx hy _; exact SimpleGraph.Walk.nil
      | @cons x y c hadj rest ih =>
        intro hx hc hall
        have hy_supp : y ∈ (SimpleGraph.Walk.cons hadj rest).support := by
          rw [SimpleGraph.Walk.support_cons]
          exact List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support _)
        have hy : z ∈ (trapR ⟨y.1, y.2.1⟩).toSet := hall y hy_supp
        have hadj' : ((R.graph.induce VR).induce {v : VR | z ∈ (trapR v).toSet}).Adj
            ⟨⟨x.1, x.2.1⟩, hx⟩ ⟨⟨y.1, y.2.1⟩, hy⟩ := hadj
        exact SimpleGraph.Walk.cons hadj' (ih hy hc fun u hu ↦
          hall u (by rw [SimpleGraph.Walk.support_cons]; exact List.mem_cons_of_mem _ hu))
    exact ⟨hmap p.1 a.2 b.2 hmem_R⟩

theorem TrapTreeRegion.region_splitTrapLeft (R : TrapTreeRegion) (τ : R.V) (xCut : ℝ)
    (hL : (R.trap τ).xL < xCut) (hR : xCut < (R.trap τ).xR) :
    (R.splitTrapLeft τ xCut hL hR).region =
      ((R.trap τ).splitLeft xCut hL hR).toSet ∪ ⋃ w ∈ R.leftSideVerts τ, (R.trap w).toSet := by
  ext z
  simp only [TrapTreeRegion.splitTrapLeft, TrapTreeRegion.mem_region_iff, Set.mem_union,
    Set.mem_iUnion, Subtype.exists]
  constructor
  · rintro ⟨w, hwV, hzw⟩
    by_cases hw : w = τ
    · left; simp only [hw, ↓reduceIte] at hzw; exact hzw
    · right
      simp only [hw, ↓reduceIte] at hzw
      exact ⟨w, hwV.resolve_left hw, hzw⟩
  · rintro (hz | ⟨w, hwL, hzw⟩)
    · exact ⟨τ, Set.mem_insert _ _, by simpa using hz⟩
    · have hne : w ≠ τ := fun h ↦ R.not_mem_leftSideVerts_self τ (h ▸ hwL)
      exact ⟨w, Set.mem_insert_of_mem _ hwL, by simpa [hne] using hzw⟩

theorem TrapTreeRegion.region_splitTrapRight (R : TrapTreeRegion) (τ : R.V) (xCut : ℝ)
    (hL : (R.trap τ).xL < xCut) (hR : xCut < (R.trap τ).xR) :
    (R.splitTrapRight τ xCut hL hR).region =
      ((R.trap τ).splitRight xCut hL hR).toSet ∪ ⋃ w ∈ R.rightSideVerts τ, (R.trap w).toSet := by
  ext z
  simp only [TrapTreeRegion.splitTrapRight, TrapTreeRegion.mem_region_iff, Set.mem_union,
    Set.mem_iUnion, Subtype.exists]
  constructor
  · rintro ⟨w, hwV, hzw⟩
    by_cases hw : w = τ
    · left; simp only [hw, ↓reduceIte] at hzw; exact hzw
    · right
      simp only [hw, ↓reduceIte] at hzw
      exact ⟨w, hwV.resolve_left hw, hzw⟩
  · rintro (hz | ⟨w, hwR, hzw⟩)
    · exact ⟨τ, Set.mem_insert _ _, by simpa using hz⟩
    · have hne : w ≠ τ := fun h ↦ R.not_mem_rightSideVerts_self τ (h ▸ hwR)
      exact ⟨w, Set.mem_insert_of_mem _ hwR, by simpa [hne] using hzw⟩

theorem TrapTreeRegion.splitTrap_union (R : TrapTreeRegion) (τ : R.V) (xCut : ℝ)
    (hL : (R.trap τ).xL < xCut) (hR : xCut < (R.trap τ).xR) :
    (R.splitTrapLeft τ xCut hL hR).region ∪ (R.splitTrapRight τ xCut hL hR).region = R.region := by
  rw [R.region_splitTrapLeft, R.region_splitTrapRight]
  ext z
  simp only [Set.mem_union, Set.mem_iUnion, TrapTreeRegion.mem_region_iff]
  constructor
  · rintro ((h | ⟨w, _, hw⟩) | (h | ⟨w, _, hw⟩))
    · exact ⟨τ, (R.trap τ).splitLeft_union_splitRight xCut hL hR ▸ Or.inl h⟩
    · exact ⟨w, hw⟩
    · exact ⟨τ, (R.trap τ).splitLeft_union_splitRight xCut hL hR ▸ Or.inr h⟩
    · exact ⟨w, hw⟩
  · rintro ⟨w, hw⟩
    have hmem : w ∈ R.leftSideVerts τ ∪ {τ} ∪ R.rightSideVerts τ :=
      (R.left_union_self_union_right τ).symm ▸ Set.mem_univ w
    rcases hmem with (hwL | rfl) | hwR
    · exact Or.inl (Or.inr ⟨w, hwL, hw⟩)
    · rw [← (R.trap w).splitLeft_union_splitRight xCut hL hR] at hw
      rcases hw with hl | hr
      · exact Or.inl (Or.inl hl)
      · exact Or.inr (Or.inl hr)
    · exact Or.inr (Or.inr ⟨w, hwR, hw⟩)

theorem TrapTreeRegion.splitTrap_inter (R : TrapTreeRegion) (τ : R.V) (xCut : ℝ)
    (hL : (R.trap τ).xL < xCut) (hR : xCut < (R.trap τ).xR) :
    (R.splitTrapLeft τ xCut hL hR).region ∩ (R.splitTrapRight τ xCut hL hR).region =
      (R.trap τ).chord xCut := by
  rw [R.region_splitTrapLeft, R.region_splitTrapRight]
  ext z
  simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_iUnion]
  constructor
  · rintro ⟨hzL, hzR⟩
    rcases hzL with htl | ⟨wL, hwL, hzwL⟩
    · rcases hzR with htr | ⟨wR, hwR, hzwR⟩
      · rw [← (R.trap τ).splitLeft_inter_splitRight xCut hL hR]
        exact ⟨htl, htr⟩
      · have hzτ : z ∈ (R.trap τ).toSet :=
          (R.trap τ).splitLeft_union_splitRight xCut hL hR ▸ Or.inl htl
        obtain ⟨v, hv, hwv⟩ := hwR
        have hadjv : R.graph.Adj τ v := (R.graph_adj_iff τ v).mpr (Or.inl hv)
        obtain ⟨p⟩ := R.star_preconnected_graph z ⟨τ, hzτ⟩ ⟨wR, hzwR⟩
        let pG := p.map (SimpleGraph.Embedding.induce (G := R.graph)
          {x | z ∈ (R.trap x).toSet}).toHom
        obtain ⟨_, hv_supp⟩ :=
          walk_mem_edge_of_deleteEdge R.isTree_graph hadjv (SimpleGraph.Reachable.refl _) hwv pG
        have hzv : z ∈ (R.trap v).toSet := walk_induce_support_mem p hv_supp
        have hre : z.re = (R.trap τ).xR :=
          ((ClosedVertTrap.mem_chord_iff _ _ z).mp
            (R.portal_subset_chord_right hv ((R.mem_portal_iff τ v z).mpr ⟨hzτ, hzv⟩))).1
        have hle : z.re ≤ xCut := by
          have := ((ClosedVertTrap.mem_toSet_iff _ z).mp htl).2.1
          rwa [ClosedVertTrap.splitLeft_xR] at this
        linarith
    · rcases hzR with htr | ⟨wR, hwR, hzwR⟩
      · have hzτ : z ∈ (R.trap τ).toSet :=
          (R.trap τ).splitLeft_union_splitRight xCut hL hR ▸ Or.inr htr
        obtain ⟨u, hu, hwu⟩ := hwL
        have hadju : R.graph.Adj u τ := (R.graph_adj_iff u τ).mpr (Or.inl hu)
        obtain ⟨p⟩ := R.star_preconnected_graph z ⟨wL, hzwL⟩ ⟨τ, hzτ⟩
        let pG := p.map (SimpleGraph.Embedding.induce (G := R.graph)
          {x | z ∈ (R.trap x).toSet}).toHom
        obtain ⟨hu_supp, _⟩ :=
          walk_mem_edge_of_deleteEdge R.isTree_graph hadju hwu (SimpleGraph.Reachable.refl _) pG
        have hzu : z ∈ (R.trap u).toSet := walk_induce_support_mem p hu_supp
        have hre : z.re = (R.trap τ).xL :=
          ((ClosedVertTrap.mem_chord_iff _ _ z).mp
            (R.portal_subset_chord_left hu ((R.mem_portal_iff u τ z).mpr ⟨hzu, hzτ⟩))).1
        have hge : xCut ≤ z.re := by
          have := ((ClosedVertTrap.mem_toSet_iff _ z).mp htr).1
          rwa [ClosedVertTrap.splitRight_xL] at this
        linarith
      · obtain ⟨u, hu, hwu⟩ := hwL
        obtain ⟨v, hv, hwv⟩ := hwR
        have hadju : R.graph.Adj u τ := (R.graph_adj_iff u τ).mpr (Or.inl hu)
        have hadjv : R.graph.Adj τ v := (R.graph_adj_iff τ v).mpr (Or.inl hv)
        obtain ⟨p⟩ := R.star_preconnected_graph z ⟨wL, hzwL⟩ ⟨wR, hzwR⟩
        let pG := p.map (SimpleGraph.Embedding.induce (G := R.graph)
          {x | z ∈ (R.trap x).toSet}).toHom
        have hv_in_τ : (R.graph.deleteEdges {s(u, τ)}).Reachable τ wR := by
          have hτv : (R.graph.deleteEdges {s(u, τ)}).Adj τ v := by
            rw [SimpleGraph.deleteEdges_adj]
            refine ⟨hadjv, ?_⟩
            intro hmem
            rw [Set.mem_singleton_iff, Sym2.eq_iff] at hmem
            rcases hmem with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact R.rightAdj_asymm hu (h1 ▸ h2 ▸ hv)
            · exact R.rightAdj_asymm hu (h2 ▸ hv)
          obtain ⟨q⟩ := hwv
          have hnoτ : τ ∉ q.support := fun hτ ↦
            (SimpleGraph.isBridge_iff.mp (isBridge_of_isTree R.isTree_graph hadjv))
              (SimpleGraph.Reachable.symm ⟨q.takeUntil τ hτ⟩)
          have hvw_in : (R.graph.deleteEdges {s(u, τ)}).Reachable v wR := by
            refine ⟨q.transfer _ fun e he ↦ ?_⟩
            rw [SimpleGraph.edgeSet_deleteEdges, Set.mem_sdiff]
            refine ⟨SimpleGraph.edgeSet_mono (SimpleGraph.deleteEdges_le {s(τ, v)})
              (q.edges_subset_edgeSet he), ?_⟩
            intro heq; rw [Set.mem_singleton_iff] at heq; subst heq
            exact hnoτ (SimpleGraph.Walk.snd_mem_support_of_mem_edges q he)
          exact hτv.reachable.trans hvw_in
        obtain ⟨hu_s, hτ_s⟩ := walk_mem_edge_of_deleteEdge R.isTree_graph hadju hwu hv_in_τ pG
        have hzu : z ∈ (R.trap u).toSet := walk_induce_support_mem p hu_s
        have hzτ : z ∈ (R.trap τ).toSet := walk_induce_support_mem p hτ_s
        have hreL : z.re = (R.trap τ).xL :=
          ((ClosedVertTrap.mem_chord_iff _ _ z).mp
            (R.portal_subset_chord_left hu ((R.mem_portal_iff u τ z).mpr ⟨hzu, hzτ⟩))).1
        obtain ⟨p2⟩ := R.star_preconnected_graph z ⟨τ, hzτ⟩ ⟨wR, hzwR⟩
        let p2G := p2.map (SimpleGraph.Embedding.induce (G := R.graph)
          {x | z ∈ (R.trap x).toSet}).toHom
        obtain ⟨_, hv_s⟩ :=
          walk_mem_edge_of_deleteEdge R.isTree_graph hadjv (SimpleGraph.Reachable.refl _) hwv p2G
        have hzv : z ∈ (R.trap v).toSet := walk_induce_support_mem p2 hv_s
        have hreR : z.re = (R.trap τ).xR :=
          ((ClosedVertTrap.mem_chord_iff _ _ z).mp
            (R.portal_subset_chord_right hv ((R.mem_portal_iff τ v z).mpr ⟨hzτ, hzv⟩))).1
        linarith [(R.trap τ).hx]
  · intro hz
    rw [← (R.trap τ).splitLeft_inter_splitRight xCut hL hR] at hz
    exact ⟨Or.inl hz.1, Or.inl hz.2⟩

theorem TrapTreeRegion.splitTrapLeft_subset (R : TrapTreeRegion) (τ : R.V) (xCut : ℝ)
    (hL : (R.trap τ).xL < xCut) (hR : xCut < (R.trap τ).xR) :
    (R.splitTrapLeft τ xCut hL hR).region ⊆ R.region := by
  rw [← R.splitTrap_union τ xCut hL hR]
  exact Set.subset_union_left

theorem TrapTreeRegion.splitTrapRight_subset (R : TrapTreeRegion) (τ : R.V) (xCut : ℝ)
    (hL : (R.trap τ).xL < xCut) (hR : xCut < (R.trap τ).xR) :
    (R.splitTrapRight τ xCut hL hR).region ⊆ R.region := by
  rw [← R.splitTrap_union τ xCut hL hR]
  exact Set.subset_union_right

theorem TrapTreeRegion.geodesicDist_splitTrapLeft (R : TrapTreeRegion) (τ : R.V) (xCut : ℝ)
    (hL : (R.trap τ).xL < xCut) (hR : xCut < (R.trap τ).xR)
    (p q : ↥(R.splitTrapLeft τ xCut hL hR).region) :
    geodesicDist (R.splitTrapLeft τ xCut hL hR).region p q =
      geodesicDist R.region ⟨p.1, R.splitTrapLeft_subset τ xCut hL hR p.2⟩
        ⟨q.1, R.splitTrapLeft_subset τ xCut hL hR q.2⟩ := by
  have hchord_sub : (R.trap τ).chord xCut ⊆ (R.splitTrapLeft τ xCut hL hR).region := by
    rw [← R.splitTrap_inter τ xCut hL hR]
    exact Set.inter_subset_left
  exact geodesicDist_eq_of_convex_separator
    (R.splitTrapLeft τ xCut hL hR).isCompact_region.isClosed
    (R.splitTrapRight τ xCut hL hR).isCompact_region.isClosed
    (R.splitTrap_union τ xCut hL hR)
    (R.splitTrap_inter τ xCut hL hR).subset
    ((R.trap τ).convex_chord xCut)
    hchord_sub
    (R.splitTrapLeft τ xCut hL hR).intrinsicEDist_ne_top
    R.intrinsicEDist_ne_top
    R.exists_geodesicCurve
    p q

theorem TrapTreeRegion.geodesicDist_splitTrapRight (R : TrapTreeRegion) (τ : R.V) (xCut : ℝ)
    (hL : (R.trap τ).xL < xCut) (hR : xCut < (R.trap τ).xR)
    (p q : ↥(R.splitTrapRight τ xCut hL hR).region) :
    geodesicDist (R.splitTrapRight τ xCut hL hR).region p q =
      geodesicDist R.region ⟨p.1, R.splitTrapRight_subset τ xCut hL hR p.2⟩
        ⟨q.1, R.splitTrapRight_subset τ xCut hL hR q.2⟩ := by
  have hchord_sub : (R.trap τ).chord xCut ⊆ (R.splitTrapRight τ xCut hL hR).region := by
    rw [← R.splitTrap_inter τ xCut hL hR]
    exact Set.inter_subset_right
  have hunion : (R.splitTrapRight τ xCut hL hR).region ∪
      (R.splitTrapLeft τ xCut hL hR).region = R.region := by
    rw [Set.union_comm, R.splitTrap_union]
  have hinter : (R.splitTrapRight τ xCut hL hR).region ∩
      (R.splitTrapLeft τ xCut hL hR).region ⊆ (R.trap τ).chord xCut := by
    rw [Set.inter_comm, R.splitTrap_inter]
  exact geodesicDist_eq_of_convex_separator
    (R.splitTrapRight τ xCut hL hR).isCompact_region.isClosed
    (R.splitTrapLeft τ xCut hL hR).isCompact_region.isClosed
    hunion
    hinter
    ((R.trap τ).convex_chord xCut)
    hchord_sub
    (R.splitTrapRight τ xCut hL hR).intrinsicEDist_ne_top
    R.intrinsicEDist_ne_top
    R.exists_geodesicCurve
    p q

end VerticalSplit

/-! ### 2. Funnel Right-Triangle Inequality on `TrapTreeRegion` -/

section FunnelBound

/-- Combined sleeve-reduction core establishing both the funnel right-triangle inequality and the
1-Lipschitz chord projection distance bound on any `TrapTreeRegion`. -/
private lemma funnel_right_triangle_and_proj_bound (R : TrapTreeRegion) (τ_end : R.V)
    {xℓ : ℝ} (hxℓ : xℓ ∈ Set.Icc (R.trap τ_end).xL (R.trap τ_end).xR)
    (p pℓ r : ↥R.region)
    (hproj : IsGeodesicProjection R.region
      {z : ↥R.region | z.1 ∈ (R.trap τ_end).chord xℓ} p pℓ)
    (hr : r.1 ∈ (R.trap τ_end).chord xℓ) :
    3 * geodesicDist R.region p pℓ + dist pℓ.1 r.1 ≤
      Real.sqrt 10 * geodesicDist R.region p r ∧
    dist pℓ.1 r.1 ≤ geodesicDist R.region p r := by
  classical
  obtain ⟨τ_start, hp_start⟩ := (R.mem_region_iff p.1).mp p.2
  obtain ⟨w_path⟩ := R.isTree_graph.connected τ_start τ_end
  let path := w_path.toPath.1
  set m := path.length
  let v : Fin (m + 1) → R.V := fun j ↦ path.getVert j.1
  have hv0 : v 0 = τ_start := SimpleGraph.Walk.getVert_zero path
  have hvm : v ⟨m, Nat.lt_succ_self m⟩ = τ_end := SimpleGraph.Walk.getVert_length path
  have hv_adj : ∀ i : Fin m, R.graph.Adj (v i.castSucc) (v i.succ) := fun i ↦
    path.adj_getVert_succ i.2
  let px : Fin m → ℝ := fun i ↦
    if R.rightAdj (v i.castSucc) (v i.succ) then (R.trap (v i.castSucc)).xR
    else (R.trap (v i.succ)).xR
  let lo : Fin m → ℝ := fun i ↦
    max ((R.trap (v i.castSucc)).yBot (px i)) ((R.trap (v i.succ)).yBot (px i))
  let hi : Fin m → ℝ := fun i ↦
    min ((R.trap (v i.castSucc)).yTop (px i)) ((R.trap (v i.succ)).yTop (px i))
  have hportal_iff : ∀ (i : Fin m) (z : ℂ),
      z ∈ R.portal (v i.castSucc) (v i.succ) ↔ z.re = px i ∧ z.im ∈ Set.Icc (lo i) (hi i) := by
    intro i z
    rcases (R.graph_adj_iff _ _).mp (hv_adj i) with hr_adj | hl_adj
    · have hpx : px i = (R.trap (v i.castSucc)).xR := by simp only [px, hr_adj, ↓reduceIte]
      have hpx' : px i = (R.trap (v i.succ)).xL := hpx.trans (R.rightAdj_x hr_adj)
      rw [R.portal_eq_of_rightAdj hr_adj]
      simp only [Set.mem_ofPred_eq, Set.mem_Icc, lo, hi, hpx]
      rw [← hpx, hpx']
    · have hnot : ¬ R.rightAdj (v i.castSucc) (v i.succ) := R.rightAdj_asymm hl_adj
      have hpx : px i = (R.trap (v i.succ)).xR := by simp only [px, hnot, ↓reduceIte]
      have hpx' : px i = (R.trap (v i.castSucc)).xL := hpx.trans (R.rightAdj_x hl_adj)
      rw [R.portal_comm, R.portal_eq_of_rightAdj hl_adj]
      simp only [Set.mem_ofPred_eq, Set.mem_Icc, lo, hi, hpx]
      rw [← hpx, hpx', max_comm, min_comm]
  let sx : Fin (m + 2) → ℝ := fun k ↦
    if h0 : k.1 = 0 then p.1.re
    else if h1 : k.1 = m + 1 then xℓ
    else px ⟨k.1 - 1, by omega⟩
  let w : Fin (m + 1) → ℝ := fun j ↦ |sx j.succ - sx j.castSucc|
  have hw_nn : ∀ j, 0 ≤ w j := fun j ↦ abs_nonneg _
  set yL := (R.trap τ_end).yBot xℓ
  set yR := (R.trap τ_end).yTop xℓ
  have hsleeveY_eq : ∀ (y0 : ℝ) (z : Fin m → ℝ) (y : ℝ) (k : Fin (m + 2)),
      sleeveY y0 z y k =
        if h0 : k.1 = 0 then y0
        else if h1 : k.1 = m + 1 then y
        else z ⟨k.1 - 1, by omega⟩ := by
    intro y0 z y k
    by_cases h0 : k.1 = 0
    · have hk0 : k = 0 := Fin.ext h0
      simp only [hk0, sleeveY_zero, Fin.val_zero, ↓reduceDIte]
    · by_cases h1 : k.1 = m + 1
      · have hkl : k = Fin.last (m + 1) := Fin.ext h1
        simp only [hkl, sleeveY_last, Fin.val_last, Nat.succ_ne_zero, ↓reduceDIte]
      · let i : Fin m := ⟨k.1 - 1, by omega⟩
        have hki : k = i.succ.castSucc := Fin.ext (by
          simp only [i, Fin.val_castSucc, Fin.val_succ]; omega)
        simp only [h0, h1, ↓reduceDIte]
        conv_lhs => rw [hki]
        rw [sleeveY_succ_castSucc]
  -- Upper bound: any box tuple `(z, y)` yields a piecewise-linear path of length `sleeveLen`.
  have hupper : ∀ (z : Fin m → ℝ), (∀ i, z i ∈ Set.Icc (lo i) (hi i)) →
      ∀ (y : ℝ) (hy : y ∈ Set.Icc yL yR),
      geodesicDist R.region p ⟨⟨xℓ, y⟩, R.trap_subset_region τ_end
        ((R.trap τ_end).chord_subset_toSet hxℓ
          ((ClosedVertTrap.mem_chord_iff _ _ _).mpr ⟨rfl, hy.1, hy.2⟩))⟩ ≤
        sleeveLen w p.1.im z y := by
    intro z hz y hy
    let q : Fin (m + 2) → ↥R.region := fun k ↦
      if h0 : k.1 = 0 then p
      else if h1 : k.1 = m + 1 then
        ⟨⟨xℓ, y⟩, R.trap_subset_region τ_end
          ((R.trap τ_end).chord_subset_toSet hxℓ
            ((ClosedVertTrap.mem_chord_iff _ _ _).mpr ⟨rfl, hy.1, hy.2⟩))⟩
      else
        let idx : Fin m := ⟨k.1 - 1, by omega⟩
        have hmem : (⟨px idx, z idx⟩ : ℂ) ∈ R.portal (v idx.castSucc) (v idx.succ) :=
          (hportal_iff idx _).mpr ⟨rfl, hz idx⟩
        ⟨⟨px idx, z idx⟩,
          R.trap_subset_region (v idx.castSucc) ((R.mem_portal_iff _ _ _).mp hmem).1⟩
    have hq_re : ∀ k, (q k).1.re = sx k := by
      intro k; dsimp only [q, sx]; split_ifs <;> rfl
    have hq_im : ∀ k, (q k).1.im = sleeveY p.1.im z y k := by
      intro k; rw [hsleeveY_eq]; dsimp only [q]; split_ifs <;> rfl
    have hq_left : ∀ j : Fin (m + 1), (q j.castSucc).1 ∈ (R.trap (v j)).toSet := by
      intro j
      dsimp only [q]
      split_ifs with h0 h1
      · have hj0 : j = 0 := Fin.ext (by simpa [Fin.val_castSucc] using h0)
        rw [hj0, hv0]; exact hp_start
      · simp only [Fin.val_castSucc] at h1; omega
      · simp only [Fin.val_castSucc] at h0 h1
        let idx : Fin m := ⟨j.1 - 1, by omega⟩
        have hmem : (⟨px idx, z idx⟩ : ℂ) ∈ R.portal (v idx.castSucc) (v idx.succ) :=
          (hportal_iff idx _).mpr ⟨rfl, hz idx⟩
        have hidx : idx.succ = j := Fin.ext (by simp only [idx, Fin.val_succ]; omega)
        change (⟨px idx, z idx⟩ : ℂ) ∈ (R.trap (v j)).toSet
        rw [← hidx]; exact ((R.mem_portal_iff _ _ _).mp hmem).2
    have hq_right : ∀ j : Fin (m + 1), (q j.succ).1 ∈ (R.trap (v j)).toSet := by
      intro j
      dsimp only [q]
      split_ifs with h0 h1
      · simp only [Fin.val_succ] at h0; omega
      · simp only [Fin.val_succ] at h1
        have hjm : j = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext (by dsimp only; omega)
        rw [hjm, hvm]
        exact (R.trap τ_end).chord_subset_toSet hxℓ
          ((ClosedVertTrap.mem_chord_iff _ _ _).mpr ⟨rfl, hy.1, hy.2⟩)
      · simp only [Fin.val_succ] at h0 h1
        let idx : Fin m := ⟨j.1, by omega⟩
        have hmem : (⟨px idx, z idx⟩ : ℂ) ∈ R.portal (v idx.castSucc) (v idx.succ) :=
          (hportal_iff idx _).mpr ⟨rfl, hz idx⟩
        have hidx : idx.castSucc = j := Fin.ext rfl
        change (⟨px idx, z idx⟩ : ℂ) ∈ (R.trap (v j)).toSet
        rw [← hidx]; exact ((R.mem_portal_iff _ _ _).mp hmem).1
    have hstep : ∀ j : Fin (m + 1),
        geodesicDist R.region (q j.castSucc) (q j.succ) ≤
          Real.sqrt ((w j) ^ 2 +
            (sleeveY p.1.im z y j.succ - sleeveY p.1.im z y j.castSucc) ^ 2) := by
      intro j
      have hconv := intrinsicEDist_le_of_convex_sub (R.trap (v j)).convex_toSet
        (R.trap_subset_region (v j)) (q j.castSucc) (q j.succ) (hq_left j) (hq_right j)
      have hdist_le : geodesicDist R.region (q j.castSucc) (q j.succ) ≤
          dist (q j.castSucc).1 (q j.succ).1 := by
        rw [geodesicDist_eq_toReal]
        have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hconv
        rwa [ENNReal.toReal_ofReal dist_nonneg] at hto
      have hdist_eq : dist (q j.castSucc).1 (q j.succ).1 =
          Real.sqrt ((w j) ^ 2 +
            (sleeveY p.1.im z y j.succ - sleeveY p.1.im z y j.castSucc) ^ 2) := by
        rw [Complex.dist_eq, Complex.norm_def, Complex.normSq_apply]
        congr 1
        have hre : ((q j.castSucc).1 - (q j.succ).1).re = sx j.castSucc - sx j.succ := by
          simp [hq_re]
        have him : ((q j.castSucc).1 - (q j.succ).1).im =
            sleeveY p.1.im z y j.castSucc - sleeveY p.1.im z y j.succ := by
          simp [hq_im]
        rw [hre, him]
        dsimp only [w]
        rw [sq_abs]
        ring
      exact hdist_le.trans_eq hdist_eq
    have hchain : ∀ k : ℕ, (hk : k ≤ m + 1) →
        geodesicDist R.region (q 0) (q ⟨k, by omega⟩) ≤
          ∑ j : Fin (m + 1), if j.1 < k then
            Real.sqrt ((w j) ^ 2 +
              (sleeveY p.1.im z y j.succ - sleeveY p.1.im z y j.castSucc) ^ 2)
          else 0 := by
      intro k
      induction k with
      | zero =>
        intro _
        simp [geodesicDist_self]
      | succ k ih =>
        intro hk
        let j0 : Fin (m + 1) := ⟨k, by omega⟩
        have htri := geodesicDist_triangle
          (R.intrinsicEDist_ne_top (q 0) (q j0.castSucc))
          (R.intrinsicEDist_ne_top (q j0.castSucc) (q j0.succ))
        have hih := ih (by omega)
        have hst := hstep j0
        have hsum_eq :
            (∑ j : Fin (m + 1), if j.1 < k + 1 then
              Real.sqrt ((w j) ^ 2 +
                (sleeveY p.1.im z y j.succ - sleeveY p.1.im z y j.castSucc) ^ 2)
              else 0) =
            (∑ j : Fin (m + 1), if j.1 < k then
              Real.sqrt ((w j) ^ 2 +
                (sleeveY p.1.im z y j.succ - sleeveY p.1.im z y j.castSucc) ^ 2)
              else 0) +
            Real.sqrt ((w j0) ^ 2 +
              (sleeveY p.1.im z y j0.succ - sleeveY p.1.im z y j0.castSucc) ^ 2) := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j0),
            ← Finset.add_sum_erase (s := Finset.univ) (a := j0)
              (f := fun j : Fin (m + 1) ↦ if j.1 < k then _ else 0) (Finset.mem_univ j0)]
          simp only [j0, Nat.lt_succ_self, ↓reduceIte, lt_irrefl, zero_add]
          rw [add_comm]
          congr 1
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hne : j.1 ≠ k := fun heq ↦ (Finset.mem_erase.mp hj).1 (Fin.ext heq)
          have hiff : j.1 < k + 1 ↔ j.1 < k := by omega
          simp [hiff]
        rw [hsum_eq]
        exact htri.trans (add_le_add hih hst)
    have hfull := hchain (m + 1) le_rfl
    have hq0 : q 0 = p := by simp [q]
    have hqm : q ⟨m + 1, Nat.lt_succ_self _⟩ =
        ⟨⟨xℓ, y⟩, R.trap_subset_region τ_end
          ((R.trap τ_end).chord_subset_toSet hxℓ
            ((ClosedVertTrap.mem_chord_iff _ _ _).mpr ⟨rfl, hy.1, hy.2⟩))⟩ := by
      simp [q]
    rw [hq0, hqm] at hfull
    rw [sleeveLen_eq_sum]
    refine hfull.trans_eq (Finset.sum_congr rfl fun j _ ↦ ?_)
    simp [j.2]
  -- Lower bound: any `q_end ∈ ℓ` has a box tuple `z` with `sleeveLen ≤ geodesicDist p q_end`.
  have hlower : ∀ (q_end : ↥R.region), q_end.1 ∈ (R.trap τ_end).chord xℓ →
      ∃ z : Fin m → ℝ, (∀ i, z i ∈ Set.Icc (lo i) (hi i)) ∧
        sleeveLen w p.1.im z q_end.1.im ≤ geodesicDist R.region p q_end := by
    intro q_end hq_end
    obtain ⟨γ, hγ0, hγ1, hγ_cont, hγ_spd, _⟩ := R.exists_geodesicCurve p q_end
    have hnd := w_path.toPath.2.support_nodup
    have hv_inj : Function.Injective v := by
      intro a b hab
      have h1 : path.support[a.1]'(by simp [SimpleGraph.Walk.length_support]; omega) =
          path.support[b.1]'(by simp [SimpleGraph.Walk.length_support]; omega) := by
        rw [← SimpleGraph.Walk.getVert_eq_support_getElem path (Nat.le_of_lt_succ a.2),
          ← SimpleGraph.Walk.getVert_eq_support_getElem path (Nat.le_of_lt_succ b.2)]
        exact hab
      exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp h1)
    have hreach_end : ∀ i : Fin m,
        (R.graph.deleteEdges {s(v i.castSucc, v i.succ)}).Reachable (v i.succ) τ_end := by
      intro i
      have hwalk_from : ∀ k : ℕ, (hk : i.1 + 1 ≤ k) → (hkm : k ≤ m) →
          (R.graph.deleteEdges {s(v i.castSucc, v i.succ)}).Reachable
            (v i.succ) (v ⟨k, by omega⟩) := by
        intro k hk hkm
        induction k, hk using Nat.le_induction with
        | base => exact SimpleGraph.Reachable.refl _
        | succ k hk ih =>
          have hstep_adj : R.graph.Adj (v ⟨k, by omega⟩) (v ⟨k + 1, by omega⟩) :=
            hv_adj ⟨k, by omega⟩
          have hne_edge : s(v ⟨k, by omega⟩, v ⟨k + 1, by omega⟩) ≠
              s(v i.castSucc, v i.succ) := by
            intro heq
            rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨_, h2⟩
            · have := hv_inj h1; simp [Fin.ext_iff] at this; omega
            · have := hv_inj h2; simp [Fin.ext_iff] at this; omega
          exact (ih (by omega)).trans (SimpleGraph.Adj.reachable ⟨hstep_adj, by simp [hne_edge]⟩)
      simpa [hvm] using hwalk_from m (by omega) le_rfl
    have hside_start : ∀ i : Fin m, ∀ k : Fin (m + 1), k.1 ≤ i.1 →
        (R.graph.deleteEdges {s(v i.castSucc, v i.succ)}).Reachable (v i.castSucc) (v k) := by
      intro i k hk
      suffices hback : ∀ d : ℕ, (hd : d ≤ i.1) →
          (R.graph.deleteEdges {s(v i.castSucc, v i.succ)}).Reachable
            (v i.castSucc) (v ⟨i.1 - d, by omega⟩) by
        have h := hback (i.1 - k.1) (Nat.sub_le _ _)
        have heq : (⟨i.1 - (i.1 - k.1), by omega⟩ : Fin (m + 1)) = k := Fin.ext (by dsimp; omega)
        rwa [heq] at h
      intro d hd
      induction d with
      | zero => exact SimpleGraph.Reachable.refl _
      | succ d ih =>
        have hstep_adj : R.graph.Adj (v ⟨i.1 - (d + 1), by omega⟩) (v ⟨i.1 - d, by omega⟩) := by
          have := hv_adj ⟨i.1 - (d + 1), by omega⟩
          have h1 : (⟨i.1 - (d + 1), by omega⟩ : Fin m).succ = ⟨i.1 - d, by omega⟩ :=
            Fin.ext (by dsimp only [Fin.succ]; omega)
          rwa [h1] at this
        have hne_edge : s(v ⟨i.1 - d, by omega⟩, v ⟨i.1 - (d + 1), by omega⟩) ≠
            s(v i.castSucc, v i.succ) := by
          intro heq
          rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨h1, _⟩
          · have := hv_inj h2; simp [Fin.ext_iff] at this; omega
          · have := hv_inj h1; simp [Fin.ext_iff] at this; omega
        exact (ih (by omega)).trans
          (SimpleGraph.Adj.reachable ⟨hstep_adj.symm, by simp [hne_edge]⟩)
    have hstep_cross : ∀ (i : Fin m) (t0 : ℝ) (ht0 : t0 ∈ Set.Icc (0 : ℝ) 1),
        (γ t0).1 ∈ (R.edgeSide (hv_adj i)).region →
        ∃ t1 ∈ Set.Icc t0 1, (γ t1).1 ∈ R.portal (v i.castSucc) (v i.succ) := by
      intro i t0 ht0 hγt0
      have hq_in_R : (γ 1).1 ∈ (R.edgeSide (hv_adj i).symm).region := by
        rw [hγ1, R.region_edgeSide (hv_adj i).symm]
        have hsymm : R.graph.deleteEdges {s(v i.succ, v i.castSucc)} =
            R.graph.deleteEdges {s(v i.castSucc, v i.succ)} := by rw [Sym2.eq_swap]
        rw [hsymm]
        exact Set.mem_iUnion₂.mpr
          ⟨τ_end, hreach_end i, (R.trap τ_end).chord_subset_toSet hxℓ hq_end⟩
      let A : Set ↥R.region := {x | x.1 ∈ (R.edgeSide (hv_adj i)).region}
      let B : Set ↥R.region := {x | x.1 ∈ (R.edgeSide (hv_adj i).symm).region}
      let L : Set ↥R.region := {x | x.1 ∈ R.portal (v i.castSucc) (v i.succ)}
      have hA : IsClosed A := (R.edgeSide (hv_adj i)).isCompact_region.isClosed.preimage
        continuous_subtype_val
      have hB : IsClosed B := (R.edgeSide (hv_adj i).symm).isCompact_region.isClosed.preimage
        continuous_subtype_val
      have hcov : A ∪ B = Set.univ := by
        ext x; simp only [A, B, Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        have : x.1 ∈ (R.edgeSide (hv_adj i)).region ∪ (R.edgeSide (hv_adj i).symm).region :=
          (R.edgeSide_union (hv_adj i)).symm ▸ x.2
        exact this
      have hinter : A ∩ B ⊆ L := by
        rintro x ⟨hxA, hxB⟩
        exact (R.edgeSide_inter (hv_adj i)).subset ⟨hxA, hxB⟩
      let φ : ℝ → ℝ := fun s ↦ t0 + s * (1 - t0)
      have hφ_maps : Set.MapsTo φ (Set.Icc 0 1) (Set.Icc 0 1) := by
        intro s ⟨hs0, hs1⟩
        refine ⟨by nlinarith [ht0.1, ht0.2], by nlinarith [ht0.1, ht0.2]⟩
      have hφ_cont : ContinuousOn φ (Set.Icc 0 1) := by
        dsimp only [φ]; fun_prop
      have hcomp_cont : ContinuousOn (γ ∘ φ) (Set.Icc 0 1) :=
        hγ_cont.comp hφ_cont hφ_maps
      have h0 : (γ ∘ φ) 0 ∈ A := by
        change (γ (φ 0)).1 ∈ (R.edgeSide (hv_adj i)).region
        have : φ 0 = t0 := by simp [φ]
        rwa [this]
      have h1 : (γ ∘ φ) 1 ∈ B := by
        change (γ (φ 1)).1 ∈ (R.edgeSide (hv_adj i).symm).region
        have : φ 1 = 1 := by simp [φ]
        rwa [this]
      obtain ⟨s, hs, hmem⟩ :=
        exists_mem_separator_of_closed_cover hA hB hcov hinter hcomp_cont h0 h1
      exact ⟨φ s, ⟨by nlinarith [hs.1, ht0.2], by nlinarith [hs.2, ht0.2]⟩, hmem⟩
    have htimes : ∀ k : ℕ, (hk : k ≤ m) →
        ∃ t : Fin k → ℝ,
          (∀ i : Fin k, t i ∈ Set.Icc (0 : ℝ) 1) ∧
          (∀ i j : Fin k, i ≤ j → t i ≤ t j) ∧
          (∀ i : Fin k,
            (γ (t i)).1 ∈ R.portal (v ⟨i.1, by omega⟩) (v ⟨i.1 + 1, by omega⟩)) := by
      intro k
      induction k with
      | zero =>
        intro _
        exact ⟨Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
      | succ k ih =>
        intro hk
        obtain ⟨t_prev, ht_mem, ht_mono, ht_port⟩ := ih (by omega)
        let i_cur : Fin m := ⟨k, by omega⟩
        let t0 : ℝ := if h0 : k = 0 then 0 else t_prev ⟨k - 1, by omega⟩
        have ht0_mem : t0 ∈ Set.Icc (0 : ℝ) 1 := by
          dsimp only [t0]; split_ifs with h0
          · exact Set.left_mem_Icc.mpr zero_le_one
          · exact ht_mem ⟨k - 1, by omega⟩
        have ht0_left : (γ t0).1 ∈ (R.edgeSide (hv_adj i_cur)).region := by
          rw [R.region_edgeSide (hv_adj i_cur)]
          dsimp only [t0]; split_ifs with h0
          · rw [hγ0]
            refine Set.mem_iUnion₂.mpr ⟨τ_start, ?_, hp_start⟩
            rw [← hv0]; exact hside_start i_cur 0 (Nat.zero_le _)
          · have hp_prev := ht_port ⟨k - 1, by omega⟩
            refine Set.mem_iUnion₂.mpr ⟨v i_cur.castSucc, SimpleGraph.Reachable.refl _, ?_⟩
            have heq : (⟨k - 1 + 1, by omega⟩ : Fin (m + 1)) = i_cur.castSucc :=
              Fin.ext (by simp only [i_cur, Fin.val_castSucc]; omega)
            rw [← heq]; exact ((R.mem_portal_iff _ _ _).mp hp_prev).2
        obtain ⟨t1, ht1_rng, ht1_port⟩ := hstep_cross i_cur t0 ht0_mem ht0_left
        let t_new : Fin (k + 1) → ℝ := fun i ↦
          if h : i.1 < k then t_prev ⟨i.1, h⟩ else t1
        refine ⟨t_new, ?_, ?_, ?_⟩
        · intro i; dsimp only [t_new]; split_ifs with h
          · exact ht_mem ⟨i.1, h⟩
          · exact ⟨ht0_mem.1.trans ht1_rng.1, ht1_rng.2⟩
        · intro i j hij
          dsimp only [t_new]; split_ifs with hi hj
          · exact ht_mono ⟨i.1, hi⟩ ⟨j.1, hj⟩ hij
          · have hlast : t_prev ⟨i.1, hi⟩ ≤ t0 := by
              have hk0 : k ≠ 0 := by omega
              simp only [t0, hk0, ↓reduceDIte]
              exact ht_mono ⟨i.1, hi⟩ ⟨k - 1, by omega⟩ (Fin.le_def.mpr (by dsimp only; omega))
            exact hlast.trans ht1_rng.1
          · omega
          · exact le_rfl
        · intro i; dsimp only [t_new]; split_ifs with h
          · exact ht_port ⟨i.1, h⟩
          · have hik : i.1 = k := by omega
            have h1 : (⟨i.1, by omega⟩ : Fin (m + 1)) = i_cur.castSucc := Fin.ext hik
            have h2 : (⟨i.1 + 1, by omega⟩ : Fin (m + 1)) = i_cur.succ :=
              Fin.ext (by dsimp only [Fin.succ, i_cur]; omega)
            rw [h1, h2]; exact ht1_port
    obtain ⟨t, ht_mem, ht_mono, ht_port⟩ := htimes m le_rfl
    let z : Fin m → ℝ := fun i ↦ (γ (t i)).1.im
    have hz_box : ∀ i, z i ∈ Set.Icc (lo i) (hi i) := fun i ↦
      ((hportal_iff i (γ (t i)).1).mp (ht_port i)).2
    refine ⟨z, hz_box, ?_⟩
    let ts : Fin (m + 2) → ℝ := fun k ↦
      if h0 : k.1 = 0 then 0
      else if h1 : k.1 = m + 1 then 1
      else t ⟨k.1 - 1, by omega⟩
    have hts_mem : ∀ k, ts k ∈ Set.Icc (0 : ℝ) 1 := by
      intro k; dsimp only [ts]; split_ifs
      · exact Set.left_mem_Icc.mpr zero_le_one
      · exact Set.right_mem_Icc.mpr zero_le_one
      · exact ht_mem _
    have hts_mono : ∀ j : Fin (m + 1), ts j.castSucc ≤ ts j.succ := by
      intro j
      have hcs : j.castSucc.1 = j.1 := Fin.val_castSucc j
      have hsuc : j.succ.1 = j.1 + 1 := Fin.val_succ j
      have hne2 : j.succ.1 ≠ 0 := by omega
      by_cases h0 : j.1 = 0
      · have hc0 : ts j.castSucc = 0 := by simp only [ts, hcs, h0, ↓reduceDIte]
        rw [hc0]
        exact (hts_mem j.succ).1
      · by_cases hm : j.1 = m
        · have hs1 : ts j.succ = 1 := by
            simp only [ts, hsuc, hm, Nat.succ_ne_zero, ↓reduceDIte]
          rw [hs1]
          exact (hts_mem j.castSucc).2
        · have hne_j : j.1 ≠ m + 1 := by omega
          have hc_eq : ts j.castSucc = t ⟨j.1 - 1, by omega⟩ := by
            simp only [ts, hcs, h0, hne_j, ↓reduceDIte]
          have hs_eq : ts j.succ = t ⟨j.1, by omega⟩ := by
            have hne3 : j.succ.1 ≠ m + 1 := by omega
            simp only [ts, hne2, hne3, ↓reduceDIte]
            rfl
          rw [hc_eq, hs_eq]
          exact ht_mono _ _ (Fin.le_def.mpr (by dsimp only; omega))
    have hγ_re : ∀ k, (γ (ts k)).1.re = sx k := by
      intro k; dsimp only [ts, sx]; split_ifs with h0 h1
      · rw [hγ0]
      · rw [hγ1]; exact ((ClosedVertTrap.mem_chord_iff _ _ _).mp hq_end).1
      · exact ((hportal_iff ⟨k.1 - 1, by omega⟩ _).mp (ht_port ⟨k.1 - 1, by omega⟩)).1
    have hγ_im : ∀ k, (γ (ts k)).1.im = sleeveY p.1.im z q_end.1.im k := by
      intro k; rw [hsleeveY_eq]; dsimp only [ts, z]; split_ifs with h0 h1
      · rw [hγ0]
      · rw [hγ1]
      · rfl
    rw [sleeveLen_eq_sum]
    have hstep_le : ∀ j : Fin (m + 1),
        Real.sqrt ((w j) ^ 2 +
          (sleeveY p.1.im z q_end.1.im j.succ - sleeveY p.1.im z q_end.1.im j.castSucc) ^ 2) ≤
        (ts j.succ - ts j.castSucc) * geodesicDist R.region p q_end := by
      intro j
      have hdist_eq : dist (γ (ts j.castSucc)).1 (γ (ts j.succ)).1 =
          Real.sqrt ((w j) ^ 2 +
            (sleeveY p.1.im z q_end.1.im j.succ - sleeveY p.1.im z q_end.1.im j.castSucc) ^ 2) := by
        rw [Complex.dist_eq, Complex.norm_def, Complex.normSq_apply]
        congr 1
        have hre : ((γ (ts j.castSucc)).1 - (γ (ts j.succ)).1).re = sx j.castSucc - sx j.succ := by
          simp [hγ_re]
        have him : ((γ (ts j.castSucc)).1 - (γ (ts j.succ)).1).im =
            sleeveY p.1.im z q_end.1.im j.castSucc - sleeveY p.1.im z q_end.1.im j.succ := by
          simp [hγ_im]
        rw [hre, him]
        dsimp only [w]
        rw [sq_abs]
        ring
      rw [← hdist_eq]
      calc dist (γ (ts j.castSucc)).1 (γ (ts j.succ)).1
          ≤ geodesicDist R.region (γ (ts j.castSucc)) (γ (ts j.succ)) :=
            dist_le_geodesicDist (R.intrinsicEDist_ne_top _ _)
        _ = |ts j.succ - ts j.castSucc| * geodesicDist R.region p q_end :=
            hγ_spd _ (hts_mem j.castSucc) _ (hts_mem j.succ)
        _ = (ts j.succ - ts j.castSucc) * geodesicDist R.region p q_end := by
            rw [abs_of_nonneg (sub_nonneg.mpr (hts_mono j))]
    have htel : ∑ j : Fin (m + 1), (ts j.succ - ts j.castSucc) =
        ts ⟨m + 1, Nat.lt_succ_self _⟩ - ts 0 := by
      let f : ℕ → ℝ := fun n ↦ if hn : n < m + 2 then ts ⟨n, hn⟩ else 0
      calc ∑ j : Fin (m + 1), (ts j.succ - ts j.castSucc)
          = ∑ j : Fin (m + 1), (f (j.1 + 1) - f j.1) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            simp only [f, Nat.lt_succ_of_lt j.2, show j.1 + 1 < m + 2 by omega, ↓reduceDIte]
            rfl
        _ = ∑ k ∈ Finset.range (m + 1), (f (k + 1) - f k) :=
            Fin.sum_univ_eq_sum_range (fun k ↦ f (k + 1) - f k) (m + 1)
        _ = f (m + 1) - f 0 := Finset.sum_range_sub f (m + 1)
        _ = ts ⟨m + 1, Nat.lt_succ_self _⟩ - ts 0 := by
            simp only [f, Nat.lt_succ_self, Nat.zero_lt_succ, ↓reduceDIte]; rfl
    calc ∑ j : Fin (m + 1), Real.sqrt ((w j) ^ 2 +
            (sleeveY p.1.im z q_end.1.im j.succ - sleeveY p.1.im z q_end.1.im j.castSucc) ^ 2)
        ≤ ∑ j : Fin (m + 1), (ts j.succ - ts j.castSucc) * geodesicDist R.region p q_end :=
          Finset.sum_le_sum fun j _ ↦ hstep_le j
      _ = (∑ j : Fin (m + 1), (ts j.succ - ts j.castSucc)) * geodesicDist R.region p q_end := by
          rw [← Finset.sum_mul]
      _ = (ts ⟨m + 1, Nat.lt_succ_self _⟩ - ts 0) * geodesicDist R.region p q_end := by rw [htel]
      _ = geodesicDist R.region p q_end := by
          have h0 : ts 0 = 0 := by simp [ts]
          have h1 : ts ⟨m + 1, Nat.lt_succ_self _⟩ = 1 := by simp [ts]
          rw [h0, h1, sub_zero, one_mul]
  -- Apply `SleeveFunnel.sleeve_funnel_bound`!
  have hpℓ_chord : pℓ.1 ∈ (R.trap τ_end).chord xℓ := (isGeodesicProjection_iff.mp hproj).1
  have hpℓ_c := (ClosedVertTrap.mem_chord_iff (R.trap τ_end) xℓ pℓ.1).mp hpℓ_chord
  have hr_c := (ClosedVertTrap.mem_chord_iff (R.trap τ_end) xℓ r.1).mp hr
  obtain ⟨z_star, hz_star_box, hlen_star_le⟩ := hlower pℓ hpℓ_chord
  obtain ⟨z_r, hz_r_box, hlen_r_le⟩ := hlower r hr
  have hpℓ_eq : pℓ = ⟨⟨xℓ, pℓ.1.im⟩, R.trap_subset_region τ_end
      ((R.trap τ_end).chord_subset_toSet hxℓ
        ((ClosedVertTrap.mem_chord_iff _ _ _).mpr ⟨rfl, hpℓ_c.2.1, hpℓ_c.2.2⟩))⟩ := by
    apply Subtype.ext; apply Complex.ext
    · exact hpℓ_c.1
    · rfl
  have hr_eq : r = ⟨⟨xℓ, r.1.im⟩, R.trap_subset_region τ_end
      ((R.trap τ_end).chord_subset_toSet hxℓ
        ((ClosedVertTrap.mem_chord_iff _ _ _).mpr ⟨rfl, hr_c.2.1, hr_c.2.2⟩))⟩ := by
    apply Subtype.ext; apply Complex.ext
    · exact hr_c.1
    · rfl
  have hlen_star_eq : sleeveLen w p.1.im z_star pℓ.1.im = geodesicDist R.region p pℓ := by
    refine le_antisymm hlen_star_le ?_
    have hu := hupper z_star hz_star_box pℓ.1.im hpℓ_c.2
    rwa [← hpℓ_eq] at hu
  have hlen_r_eq : sleeveLen w p.1.im z_r r.1.im = geodesicDist R.region p r := by
    refine le_antisymm hlen_r_le ?_
    have hu := hupper z_r hz_r_box r.1.im hr_c.2
    rwa [← hr_eq] at hu
  have hmin_star : ∀ z' : Fin m → ℝ, (∀ i, z' i ∈ Set.Icc (lo i) (hi i)) →
      ∀ y' ∈ Set.Icc yL yR, sleeveLen w p.1.im z_star pℓ.1.im ≤ sleeveLen w p.1.im z' y' := by
    intro z' hz' y' hy'
    rw [hlen_star_eq]
    let q' : ↥R.region := ⟨⟨xℓ, y'⟩, R.trap_subset_region τ_end
      ((R.trap τ_end).chord_subset_toSet hxℓ
        ((ClosedVertTrap.mem_chord_iff _ _ _).mpr ⟨rfl, hy'.1, hy'.2⟩))⟩
    have hq'_mem : q'.1 ∈ (R.trap τ_end).chord xℓ :=
      (ClosedVertTrap.mem_chord_iff _ _ _).mpr ⟨rfl, hy'.1, hy'.2⟩
    exact ((isGeodesicProjection_iff.mp hproj).2 q' hq'_mem).trans (hupper z' hz' y' hy')
  have hmin_r : ∀ z' : Fin m → ℝ, (∀ i, z' i ∈ Set.Icc (lo i) (hi i)) →
      sleeveLen w p.1.im z_r r.1.im ≤ sleeveLen w p.1.im z' r.1.im := by
    intro z' hz'
    rw [hlen_r_eq]
    have hu := hupper z' hz' r.1.im hr_c.2
    rwa [← hr_eq] at hu
  have hbound := sleeve_funnel_bound hw_nn hpℓ_c.2 hr_c.2 hz_star_box hz_r_box hmin_star hmin_r
  have hproj_le := sleeve_proj_dist_le hpℓ_c.2 hr_c.2 hz_star_box hz_r_box hmin_star
  rw [hlen_star_eq, hlen_r_eq] at hbound
  rw [hlen_r_eq] at hproj_le
  have hdist_eq : dist pℓ.1 r.1 = |pℓ.1.im - r.1.im| := by
    rw [Complex.dist_eq, Complex.norm_def, Complex.normSq_apply]
    have hre : (pℓ.1 - r.1).re = 0 := by simp [hpℓ_c.1, hr_c.1]
    have him : (pℓ.1 - r.1).im = pℓ.1.im - r.1.im := rfl
    rw [hre, him, mul_zero, zero_add, ← sq, Real.sqrt_sq_eq_abs]
  rw [hdist_eq]
  exact ⟨hbound, hproj_le⟩

/-- **Funnel Right-Triangle Inequality on any `TrapTreeRegion`**: for any vertical chord
`ℓ = (R.trap τ_end).chord xℓ` (`xℓ ∈ [xL, xR]`), any `p ∈ R.region`, any geodesic projection `pℓ`
of `p` onto `ℓ`, and any `r ∈ ℓ`,
`3 * geodesicDist R.region p pℓ + dist pℓ.1 r.1 ≤ √10 * geodesicDist R.region p r`. -/
theorem TrapTreeRegion.funnel_right_triangle_bound (R : TrapTreeRegion) (τ_end : R.V)
    {xℓ : ℝ} (hxℓ : xℓ ∈ Set.Icc (R.trap τ_end).xL (R.trap τ_end).xR)
    (p pℓ r : ↥R.region)
    (hproj : IsGeodesicProjection R.region
      {z : ↥R.region | z.1 ∈ (R.trap τ_end).chord xℓ} p pℓ)
    (hr : r.1 ∈ (R.trap τ_end).chord xℓ) :
    3 * geodesicDist R.region p pℓ + dist pℓ.1 r.1 ≤
      Real.sqrt 10 * geodesicDist R.region p r :=
  (funnel_right_triangle_and_proj_bound R τ_end hxℓ p pℓ r hproj hr).1

/-- **1-Lipschitz Chord Projection Bound on any `TrapTreeRegion`**: for any vertical chord
`ℓ = (R.trap τ_end).chord xℓ` (`xℓ ∈ [xL, xR]`), any `p ∈ R.region`, any geodesic projection `pℓ`
of `p` onto `ℓ`, and any `r ∈ ℓ`, `dist pℓ.1 r.1 ≤ geodesicDist R.region p r`. -/
theorem TrapTreeRegion.chord_proj_dist_le (R : TrapTreeRegion) (τ_end : R.V)
    {xℓ : ℝ} (hxℓ : xℓ ∈ Set.Icc (R.trap τ_end).xL (R.trap τ_end).xR)
    (p pℓ r : ↥R.region)
    (hproj : IsGeodesicProjection R.region
      {z : ↥R.region | z.1 ∈ (R.trap τ_end).chord xℓ} p pℓ)
    (hr : r.1 ∈ (R.trap τ_end).chord xℓ) :
    dist pℓ.1 r.1 ≤ geodesicDist R.region p r :=
  (funnel_right_triangle_and_proj_bound R τ_end hxℓ p pℓ r hproj hr).2

end FunnelBound

end Papers.arxiv_2103_05931
