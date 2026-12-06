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

public import Papers.arxiv_2112_07524.Blocks

import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Papers.arxiv_2112_07524.Figure3

/-!
# Cycle and Theta-Path Multigraphs for Obstruction Characterizations

This module defines the cycle graphs `cycleGraph r` (`C_r`, `r ≥ 2`, with `cycleC2 := C_2`) and
3-path theta graphs `thetaPathGraph l₁ l₂ l₃` (whose `(1,1,1)`, `(2,1,1)`, `(2,2,1)`, `(2,2,2)`
instances form `obs2Graph 0 .. obs2Graph 3`, i.e. `Z_1^2, …, Z_4^2` from Figure 4 of
`arXiv:2112.07524`), together with:

- `rootedEtw_le_ncard_edges`: universal edge-count upper bound `rootedEtw G x ≤ Nat.card E`.
- `deleteEdgeFin` and `weakTopMinor_proper_imp_deleteEdgeFin_of_no_deg22`: any proper weak
  topological minor of a graph with no isolated vertices and no deg-`(2, 2)` edge is a weak
  topological minor of a single-edge deletion.
- Contraction reductions `weakTopMinor_cycleC2_cycleGraph` and
  `exists_weakTopMinor_obs2_of_thetaPathGraph`.
- Exact edge-treewidth values `etw_cycleC2`, `rootedEtw_cycleGraph_le_two`, and `etw_obs2Graph`.
- `exists_iso_cycleGraph_of_two_regular`: every finite connected simple 2-regular multigraph is
  isomorphic to `cycleGraph r` for some `r ≥ 3`.
-/

public section

namespace Papers.arxiv_2112_07524

open Combinatorics SimpleGraph

/-! ### 1. Universal Edge-Count Bound and Single-Edge Deletion -/

section BasicTools

lemma neighborSet_eq_adj_set {V E : Type*} (G : Multigraph V E) (v : V) :
    G.toSimpleGraph.neighborSet v = {w : V | G.Adj v w} := by
  ext w; exact Multigraph.toSimpleGraph_adj G

/-- For any finite multigraph `G` and any vertex `x`, `rootedEtw G x ≤ Nat.card E`. -/
theorem rootedEtw_le_ncard_edges {V E : Type*} [Finite V] [Finite E]
    (G : Multigraph V E) (x : V) : rootedEtw G x ≤ Nat.card E := by
  classical
  rw [rootedEtw_le_iff]
  let n := Nat.card V
  let e₀ : Fin n ≃ V := (Finite.equivFin V).symm
  have hn : 0 < n := Fin.pos (e₀.symm x)
  let L : Fin n ≃ V := (Equiv.swap ⟨0, hn⟩ (e₀.symm x)).trans e₀
  have hL0 : L ⟨0, hn⟩ = x := by
    change e₀ (Equiv.swap ⟨0, hn⟩ (e₀.symm x) ⟨0, hn⟩) = x
    rw [Equiv.swap_apply_left, Equiv.apply_symm_apply]
  refine hasRootedEtwLe_iff.mpr ⟨n, hn, L, hL0, layoutCost_le_iff.mpr fun i ↦ ?_⟩
  rw [deltaEC_eq]
  calc (edgeCut G (layoutComp G L i)).ncard
      ≤ (Set.univ : Set E).ncard := Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
    _ = Nat.card E := Set.ncard_univ E

/-- Endpoints of `G` with edge `e₀` removed, re-indexed by `Fin (G.m - 1)`. -/
@[expose] def deleteEdgeFinEnds (G : FinMultigraph) (e₀ : Fin G.m) (e : Fin (G.m - 1)) :
    Sym2 (Fin G.n) :=
  G.graph.ends ⟨if e.1 < e₀.1 then e.1 else e.1 + 1, by
    have := e.isLt; have := e₀.isLt; split_ifs <;> omega⟩

lemma deleteEdgeFin_loopless (G : FinMultigraph) (e₀ : Fin G.m) :
    (Multigraph.mk (deleteEdgeFinEnds G e₀)).IsLoopless := by
  rw [Multigraph.isLoopless_iff]
  intro e
  exact (Multigraph.isLoopless_iff _).mp G.loopless _

/-- Delete a single edge `e₀` from a `FinMultigraph`. -/
abbrev deleteEdgeFin (G : FinMultigraph) (e₀ : Fin G.m) : FinMultigraph :=
  ⟨G.n, G.m - 1, ⟨deleteEdgeFinEnds G e₀⟩, deleteEdgeFin_loopless G e₀⟩

lemma deleteEdgeFin_isMultigraphSubgraph (G : FinMultigraph) (e₀ : Fin G.m) :
    IsMultigraphSubgraph (deleteEdgeFin G e₀).graph G.graph := by
  refine isMultigraphSubgraph_iff.mpr
    ⟨⟨id, fun e ↦ ⟨if e.1 < e₀.1 then e.1 else e.1 + 1, by
        have : e.1 < G.m - 1 := e.isLt; have := e₀.isLt; split_ifs <;> omega⟩,
      fun e ↦ by change G.graph.ends _ = Sym2.map id (G.graph.ends _); simp⟩,
     Function.injective_id, fun e₁ e₂ h ↦ Fin.ext (by
      have hv := congrArg Fin.val h; dsimp only at hv; split_ifs at hv <;> omega)⟩

/-- If `G` has no isolated vertices and no edge whose two endpoints both have
`(vdeg, edeg) = (2, 2)`, then every proper weak topological minor `H ≤_wtp G` (`H ≄ G`) is a weak
topological minor of `deleteEdgeFin G e₀` for some edge `e₀`. -/
theorem weakTopMinor_proper_imp_deleteEdgeFin_of_no_deg22 {H G : FinMultigraph}
    (hnoIsoVert : ∀ v : Fin G.n, 1 ≤ edeg G.graph v)
    (hno22 : ∀ (e : Fin G.m) (u v : Fin G.n), G.graph.IsLink e u v →
      ¬ (vdeg G.graph u = 2 ∧ edeg G.graph u = 2 ∧ vdeg G.graph v = 2 ∧ edeg G.graph v = 2))
    (hwtp : WeakTopMinor H G) (hniso : ¬ Nonempty (Multigraph.Iso H.graph G.graph)) :
    ∃ e₀ : Fin G.m, WeakTopMinor H (deleteEdgeFin G e₀) := by
  rcases weakTopMinor_iff.mp hwtp with ⟨S, hsub, hstar⟩
  rcases isMultigraphSubgraph_iff.mp hsub with ⟨φ, hφv, hφe⟩
  by_cases hsurjE : Function.Surjective φ.toEdge
  · exfalso
    have hsurjV : Function.Surjective φ.toVertex := by
      intro v
      have hne : {e : Fin G.m | G.graph.Inc e v}.Nonempty := by
        have hpos : 0 < {e : Fin G.m | G.graph.Inc e v}.ncard := by
          rw [← edeg_eq]; exact hnoIsoVert v
        exact Set.nonempty_of_ncard_ne_zero (Nat.ne_of_gt hpos)
      obtain ⟨e, he⟩ := hne
      obtain ⟨e', rfl⟩ := hsurjE e
      have hv : v ∈ Sym2.map φ.toVertex (S.graph.ends e') := by
        rw [← φ.map_ends e']; exact (G.graph.inc_iff).mp he
      rcases Sym2.mem_map.mp hv with ⟨w, _, rfl⟩
      exact ⟨w, rfl⟩
    let isoSG : Multigraph.Iso S.graph G.graph :=
      ⟨Equiv.ofBijective φ.toVertex ⟨hφv, hsurjV⟩,
       Equiv.ofBijective φ.toEdge ⟨hφe, hsurjE⟩,
       fun e ↦ φ.map_ends e⟩
    have hstarG : WeakContractStar G H := (WeakContractStar.of_iso isoSG.symm).trans hstar
    have hcases : ∀ {A B : FinMultigraph}, WeakContractStar A B →
        (∀ (e : Fin A.m) (u v : Fin A.n), A.graph.IsLink e u v →
          ¬ (vdeg A.graph u = 2 ∧ edeg A.graph u = 2 ∧ vdeg A.graph v = 2 ∧ edeg A.graph v = 2)) →
        Nonempty (Multigraph.Iso B.graph A.graph) := by
      intro A B hst
      induction hst with
      | @of_iso A1 B1 e => intro _; exact ⟨e.symm⟩
      | @step A1 M1 B1 hstep _ _ =>
        intro hnoA
        rcases weakContractStep_iff.mp hstep with ⟨e, u, v, hlink, hvu, heu, hvv, hev, _⟩
        exact (hnoA e u v hlink ⟨hvu, heu, hvv, hev⟩).elim
    exact hniso (hcases hstarG hno22)
  · rw [Function.Surjective, not_forall] at hsurjE
    obtain ⟨e₀, he₀⟩ := hsurjE
    have hm_pos : 0 < G.m := Fin.pos e₀
    let toDel : Fin S.m → Fin (G.m - 1) := fun f ↦
      have hne : φ.toEdge f ≠ e₀ := fun h ↦ he₀ ⟨f, h⟩
      have hlt := (φ.toEdge f).isLt
      if h : (φ.toEdge f).1 < e₀.1 then ⟨(φ.toEdge f).1, by have := e₀.isLt; omega⟩
      else ⟨(φ.toEdge f).1 - 1, by
        have hne' : (φ.toEdge f).1 ≠ e₀.1 := fun h1 ↦ hne (Fin.ext h1)
        omega⟩
    have htoDel_spec : ∀ f : Fin S.m,
        (⟨if (toDel f).1 < e₀.1 then (toDel f).1 else (toDel f).1 + 1, by
          have := (toDel f).isLt; have :=
            e₀.isLt; split_ifs <;> omega⟩ : Fin G.m) = φ.toEdge f := by
      intro f
      have hne : (φ.toEdge f).1 ≠ e₀.1 := fun h ↦ he₀ ⟨f, Fin.ext h⟩
      have hlt := (φ.toEdge f).isLt
      apply Fin.ext; dsimp only [toDel]
      by_cases hlt' : (φ.toEdge f).1 < e₀.1
      · simp only [hlt', ↓reduceDIte, ↓reduceIte]
      · simp only [hlt', ↓reduceDIte]
        have hge : ¬ (φ.toEdge f).1 - 1 < e₀.1 := by omega
        simp only [hge, ↓reduceIte]; omega
    refine ⟨e₀, weakTopMinor_iff.mpr ⟨S, ?_, hstar⟩⟩
    refine isMultigraphSubgraph_iff.mpr
      ⟨⟨φ.toVertex, toDel, fun f ↦ by
        change deleteEdgeFinEnds G e₀ (toDel f) = Sym2.map φ.toVertex (S.graph.ends f)
        dsimp only [deleteEdgeFinEnds]
        rw [htoDel_spec f]; exact φ.map_ends f⟩,
       hφv, fun f₁ f₂ h ↦ hφe (by
        have h' : toDel f₁ = toDel f₂ := h
        rw [← htoDel_spec f₁, ← htoDel_spec f₂]
        exact Fin.ext (by dsimp only; rw [h']))⟩

end BasicTools

/-! ### 2. Cycle Multigraphs `C_r` (`r ≥ 2`) and `C_2` -/

section CycleGraphs

/-- Edge endpoints of the `r`-cycle `C_r` (`r ≥ 2`). -/
@[expose] def cycleGraphEnds (r : ℕ) (hr : 2 ≤ r) (e : Fin r) : Sym2 (Fin r) :=
  s(e, ⟨(e.1 + 1) % r, Nat.mod_lt _ (by omega)⟩)

/-- Semantic endpoint formula for `cycleGraphEnds`. -/
lemma cycleGraphEnds_eq (r : ℕ) (hr : 2 ≤ r) (e : Fin r) :
    cycleGraphEnds r hr e = s(e, ⟨(e.1 + 1) % r, Nat.mod_lt _ (by omega)⟩) := rfl

lemma cycleGraph_loopless (r : ℕ) (hr : 2 ≤ r) :
    (Multigraph.mk (cycleGraphEnds r hr)).IsLoopless := by
  rw [Multigraph.isLoopless_iff]
  intro e he
  change (s(e, (⟨(e.1 + 1) % r, Nat.mod_lt _ (by omega)⟩ : Fin r))).IsDiag at he
  rw [Sym2.mk_isDiag_iff] at he
  have hv := congrArg Fin.val he; dsimp only at hv
  have hlt := e.isLt
  by_cases hlast : e.1 + 1 < r
  · rw [Nat.mod_eq_of_lt hlast] at hv; omega
  · have hlast' : e.1 + 1 = r := by omega
    rw [hlast', Nat.mod_self] at hv; omega

/-- The `r`-cycle multigraph `C_r` for `r ≥ 2` (`C_2` has two parallel edges). -/
abbrev cycleGraph (r : ℕ) (hr : 2 ≤ r) : FinMultigraph :=
  ⟨r, r, ⟨cycleGraphEnds r hr⟩, cycleGraph_loopless r hr⟩

/-- The 2-cycle `C_2` (two vertices joined by two parallel edges). -/
abbrev cycleC2 : FinMultigraph := cycleGraph 2 (by omega)

private lemma mod_pred_succ {r a : ℕ} (hr : 2 ≤ r) (ha : a < r) :
    ((a + r - 1) % r + 1) % r = a := by
  rw [Nat.mod_add_mod]
  have h : a + r - 1 + 1 = a + r := by omega
  rw [h, Nat.add_mod_right, Nat.mod_eq_of_lt ha]

private lemma mod_succ_pred {r a : ℕ} (hr : 2 ≤ r) (ha : a < r) :
    ((a + 1) % r + r - 1) % r = a := by
  by_cases hlast : a + 1 < r
  · rw [Nat.mod_eq_of_lt hlast]
    have : a + 1 + r - 1 = a + r := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt ha]
  · have hlast' : a + 1 = r := by omega
    rw [hlast', Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]; omega

lemma edeg_cycleGraph (r : ℕ) (hr : 2 ≤ r) (v : Fin r) :
    edeg (cycleGraph r hr).graph v = 2 := by
  classical
  let prev : Fin r := ⟨(v.1 + r - 1) % r, Nat.mod_lt _ (by omega)⟩
  have hne : prev ≠ v := by
    intro h; have hv := congrArg Fin.val h; dsimp only [prev] at hv
    have hlt := v.isLt
    by_cases hv0 : v.1 = 0
    · rw [hv0, zero_add, Nat.mod_eq_of_lt (by omega)] at hv; omega
    · have : v.1 + r - 1 = r + (v.1 - 1) := by omega
      rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hv; omega
  have hset : {e : Fin r | (cycleGraph r hr).graph.Inc e v} = {v, prev} := by
    ext e
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Multigraph.inc_iff]
    change v ∈ s(e, (⟨(e.1 + 1) % r, Nat.mod_lt _ (by omega)⟩ : Fin r)) ↔ e = v ∨ e = prev
    rw [Sym2.mem_iff]
    constructor
    · rintro (rfl | h)
      · exact Or.inl rfl
      · right; apply Fin.ext
        have hv := congrArg Fin.val h; dsimp only [prev] at hv ⊢
        rw [hv]; exact (mod_succ_pred hr e.isLt).symm
    · rintro (rfl | rfl)
      · exact Or.inl rfl
      · right; apply Fin.ext; dsimp only [prev]
        exact (mod_pred_succ hr v.isLt).symm
  rw [edeg_eq, hset, Set.ncard_pair hne.symm]

lemma vdeg_cycleGraph (r : ℕ) (hr : 3 ≤ r) (v : Fin r) :
    vdeg (cycleGraph r (by omega)).graph v = 2 := by
  classical
  let nxt : Fin r := ⟨(v.1 + 1) % r, Nat.mod_lt _ (by omega)⟩
  let prv : Fin r := ⟨(v.1 + r - 1) % r, Nat.mod_lt _ (by omega)⟩
  have hne : nxt ≠ prv := by
    intro h; have hv := congrArg Fin.val h; dsimp only [nxt, prv] at hv
    have hlt := v.isLt
    by_cases hv0 : v.1 = 0
    · rw [hv0, zero_add, zero_add, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)] at hv; omega
    · by_cases hlast : v.1 + 1 < r
      · rw [Nat.mod_eq_of_lt hlast] at hv
        have : v.1 + r - 1 = r + (v.1 - 1) := by omega
        rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hv; omega
      · have hlast' : v.1 + 1 = r := by omega
        rw [hlast', Nat.mod_self] at hv
        have : v.1 + r - 1 = r + (v.1 - 1) := by omega
        rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hv; omega
  have hset : {w : Fin r | (cycleGraph r (by omega)).graph.Adj v w} = {nxt, prv} := by
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Multigraph.adj_iff]
    constructor
    · rintro ⟨_, e, he⟩
      change s(e, (⟨(e.1 + 1) % r, _⟩ : Fin r)) = s(v, w) at he
      rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨he1, he2⟩
      · exact Or.inl rfl
      · right; apply Fin.ext
        have hv1 := congrArg Fin.val he1; have hv2 := congrArg Fin.val he2
        dsimp only [prv] at hv1 hv2 ⊢
        rw [← hv2, ← hv1]; exact (mod_succ_pred (by omega) e.isLt).symm
    · rintro (rfl | rfl)
      · refine ⟨fun h ↦ by
          have hv := congrArg Fin.val h; dsimp only [nxt] at hv; have hlt := v.isLt
          by_cases hlast : v.1 + 1 < r
          · rw [Nat.mod_eq_of_lt hlast] at hv; omega
          · have hlast' : v.1 + 1 = r := by omega
            rw [hlast', Nat.mod_self] at hv; omega, v, rfl⟩
      · refine ⟨fun h ↦ by
          have hv := congrArg Fin.val h; dsimp only [prv] at hv; have hlt := v.isLt
          by_cases hv0 : v.1 = 0
          · rw [hv0, zero_add, Nat.mod_eq_of_lt (by omega)] at hv; omega
          · have : v.1 + r - 1 = r + (v.1 - 1) := by omega
            rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hv; omega, prv, ?_⟩
        change s(prv, ⟨(prv.1 + 1) % r, _⟩) = s(v, prv)
        rw [Sym2.eq_swap]; congr 1; apply Fin.ext; dsimp only [prv]
        exact mod_pred_succ (by omega) v.isLt
  rw [vdeg_eq, neighborSet_eq_adj_set, hset, Set.ncard_pair hne]

/-- Contracting the closing edge of `C_{r+1}` (`r ≥ 2`) yields `C_r`. -/
theorem weakTopMinor_cycleGraph_succ (r : ℕ) (hr : 2 ≤ r) :
    WeakTopMinor (cycleGraph r hr) (cycleGraph (r + 1) (by omega)) := by
  let G := (cycleGraph (r + 1) (by omega)).graph
  let e₀ : Fin (r + 1) := ⟨r, by omega⟩
  let u₀ : Fin (r + 1) := ⟨r, by omega⟩
  let v₀ : Fin (r + 1) := ⟨0, by omega⟩
  have hlink : G.IsLink e₀ u₀ v₀ := by
    rw [Multigraph.isLink_iff]
    change s(u₀, (⟨(r + 1) % (r + 1), _⟩ : Fin (r + 1))) = s(u₀, v₀)
    congr 1; exact Fin.ext (Nat.mod_self (r + 1))
  refine WeakTopMinor.of_contractStep (weakContractStep_iff.mpr
    ⟨e₀, u₀, v₀, hlink, vdeg_cycleGraph (r + 1) (by omega) u₀,
     edeg_cycleGraph (r + 1) (by omega) u₀, vdeg_cycleGraph (r + 1) (by omega) v₀,
     edeg_cycleGraph (r + 1) (by omega) v₀, ⟨?_⟩⟩)
  let q : Fin (r + 1) → Quotient (G.contractSetoid e₀) := Quotient.mk _
  have hquv : q u₀ = q v₀ :=
    Quotient.sound ((Multigraph.contractSetoid_rel G e₀).mpr (Or.inr hlink.ends_eq))
  let toQ : Fin r → Quotient (G.contractSetoid e₀) := fun x ↦ q ⟨x.1, by omega⟩
  let fromQ : Quotient (G.contractSetoid e₀) → Fin r :=
    Quotient.lift (fun x : Fin (r + 1) ↦ if h : x.1 < r then ⟨x.1, h⟩ else ⟨0, by omega⟩)
      (fun a b hab ↦ by
        rcases (Multigraph.contractSetoid_rel G e₀).mp hab with rfl | hpair
        · rfl
        · rw [hlink.ends_eq] at hpair
          rcases Sym2.eq_iff.mp hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            exact Fin.ext (by dsimp only [u₀, v₀]; split_ifs <;> omega))
  have hleft : Function.LeftInverse fromQ toQ := fun x ↦ by
    change (if h : x.1 < r then ⟨x.1, h⟩ else ⟨0, by omega⟩) = x
    simp [x.isLt]
  have hright : Function.RightInverse fromQ toQ := fun z ↦ by
    refine Quotient.inductionOn z fun x ↦ ?_
    change toQ (if h : x.1 < r then ⟨x.1, h⟩ else ⟨0, by omega⟩) = q x
    by_cases hx : x.1 < r
    · simp only [hx, ↓reduceDIte]; rfl
    · have hxLt : x.1 < r + 1 := x.isLt
      have hxr : x = u₀ := Fin.ext (by dsimp only [u₀]; omega)
      simp only [hx, ↓reduceDIte]; rw [hxr]; exact hquv.symm
  let eEquiv : {e : Fin (r + 1) // e ≠ e₀} ≃ Fin r :=
    ⟨fun e ↦ ⟨e.1.1, by
        have hne : e.1.1 ≠ r := fun h ↦ e.2 (Fin.ext h)
        have : e.1.1 < r + 1 := e.1.isLt; omega⟩,
     fun e ↦ ⟨⟨e.1, by omega⟩, fun h ↦ by
        have := congrArg Fin.val h; dsimp only [e₀] at this; omega⟩,
     fun _ ↦ Subtype.ext (Fin.ext rfl), fun _ ↦ Fin.ext rfl⟩
  refine ⟨⟨fromQ, toQ, hright, hleft⟩, eEquiv, fun e ↦ ?_⟩
  change (cycleGraph r hr).graph.ends (eEquiv e) = Sym2.map fromQ ((G.contractEdge e₀).ends e)
  rw [Multigraph.contractEdge_ends, Sym2.map_map]
  change s(eEquiv e, (⟨((eEquiv e).1 + 1) % r, Nat.mod_lt _ (by omega)⟩ : Fin r)) =
    Sym2.map (fromQ ∘ q) (s(e.1, (⟨(e.1.1 + 1) % (r + 1), Nat.mod_lt _ (by omega)⟩ : Fin (r + 1))))
  rw [Sym2.map_mk]
  have hne : e.1.1 ≠ r := fun h ↦ e.2 (Fin.ext h)
  have heLt : e.1.1 < r := by have : e.1.1 < r + 1 := e.1.isLt; omega
  have h1 : fromQ (q e.1) = eEquiv e := Fin.ext (by
    change (if h : e.1.1 < r then (⟨e.1.1, h⟩ : Fin r) else ⟨0, by omega⟩).1 = e.1.1
    simp [heLt])
  have h2 : fromQ (q ⟨(e.1.1 + 1) % (r + 1), Nat.mod_lt _ (by omega)⟩) =
      ⟨((eEquiv e).1 + 1) % r, Nat.mod_lt _ (by omega)⟩ := by
    have hlt1 : e.1.1 + 1 < r + 1 := by omega
    rw [show (⟨(e.1.1 + 1) % (r + 1), Nat.mod_lt _ (by omega)⟩ : Fin (r + 1)) =
        ⟨e.1.1 + 1, hlt1⟩ from Fin.ext (Nat.mod_eq_of_lt hlt1)]
    apply Fin.ext
    change (if h : e.1.1 + 1 < r then (⟨e.1.1 + 1, h⟩ : Fin r) else ⟨0, by omega⟩).1 =
      (e.1.1 + 1) % r
    by_cases hlast : e.1.1 + 1 < r
    · simp only [hlast, ↓reduceDIte]; exact (Nat.mod_eq_of_lt hlast).symm
    · have hlast' : e.1.1 + 1 = r := by omega
      simp only [hlast, ↓reduceDIte]
      rw [hlast', Nat.mod_self]
  rw [Function.comp_apply, Function.comp_apply, h1, h2]

/-- Every cycle `C_r` (`r ≥ 2`) contains `C_2` as a weak topological minor. -/
theorem weakTopMinor_cycleC2_cycleGraph (r : ℕ) (hr : 2 ≤ r) :
    WeakTopMinor cycleC2 (cycleGraph r hr) := by
  induction r with
  | zero => omega
  | succ k ih =>
    by_cases hk : k < 2
    · have hk1 : k = 1 := by omega
      subst hk1; exact WeakTopMinor.refl _
    · exact (ih (by omega)).trans (weakTopMinor_cycleGraph_succ k (by omega))

/-- Every `r`-cycle (`r ≥ 2`) has rooted edge-treewidth at most `2` from every root `x`. -/
theorem rootedEtw_cycleGraph_le_two (r : ℕ) (hr : 2 ≤ r) (x : Fin r) :
    rootedEtw (cycleGraph r hr).graph x ≤ 2 := by
  classical
  rw [rootedEtw_le_iff]
  let f : Fin r → Fin r := fun t ↦ ⟨(x.1 + t.1) % r, Nat.mod_lt _ (by omega)⟩
  let g : Fin r → Fin r := fun v ↦ ⟨(v.1 + r - x.1) % r, Nat.mod_lt _ (by omega)⟩
  let L : Fin r ≃ Fin r :=
    ⟨f, g,
     fun t ↦ Fin.ext (by
       change ((x.1 + t.1) % r + r - x.1) % r = t.1
       have hx := x.isLt; have ht := t.isLt
       by_cases h1 : x.1 + t.1 < r
       · rw [Nat.mod_eq_of_lt h1]
         have : x.1 + t.1 + r - x.1 = r + t.1 := by omega
         rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt ht]
       · have hmod : (x.1 + t.1) % r = x.1 + t.1 - r := by
           have hsum : x.1 + t.1 = r + (x.1 + t.1 - r) := by omega
           conv_lhs => rw [hsum]
           rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
         rw [hmod]
         have : x.1 + t.1 - r + r - x.1 = t.1 := by omega
         rw [this, Nat.mod_eq_of_lt ht]),
     fun v ↦ Fin.ext (by
       change (x.1 + (v.1 + r - x.1) % r) % r = v.1
       have hx := x.isLt; have hv := v.isLt
       rw [Nat.add_mod_mod, show x.1 + (v.1 + r - x.1) = r + v.1 by omega,
         Nat.add_mod_left, Nat.mod_eq_of_lt hv])⟩
  have hL0 : L ⟨0, by omega⟩ = x := Fin.ext (by
    change (x.1 + 0) % r = x.1; rw [add_zero, Nat.mod_eq_of_lt x.isLt])
  refine hasRootedEtwLe_iff.mpr ⟨r, by omega, L, hL0, layoutCost_le_iff.mpr fun i ↦ ?_⟩
  rw [deltaEC_eq]
  by_cases hi0 : i.1 = 0
  · have hcut : edgeCut (cycleGraph r hr).graph (layoutComp (cycleGraph r hr).graph L i) = ∅ := by
      have hS0 : layoutSuffix L i = Set.univ := by
        ext v; simp only [mem_layoutSuffix_iff, Set.mem_univ, iff_true]
        exact (Nat.le_of_eq hi0).trans (Nat.zero_le _)
      ext e; simp only [mem_edgeCut_iff, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      intro a ha b hb hlink; apply hb
      have hab : ((cycleGraph r hr).graph.toSimpleGraph.induce (layoutSuffix L i)).Adj
          ⟨a, (mem_layoutComp_iff.mp ha).1⟩ ⟨b, hS0.symm ▸ Set.mem_univ b⟩ :=
        (Multigraph.toSimpleGraph_adj _).mpr
          (((cycleGraph r hr).graph.adj_iff).mpr
            ⟨(cycleGraph r hr).loopless.ne_of_isLink hlink, e, hlink.ends_eq⟩)
      exact mem_layoutComp_iff.mpr
        ⟨hS0.symm ▸ Set.mem_univ b, (mem_layoutComp_iff.mp ha).2.trans hab.reachable⟩
    rw [hcut, Set.ncard_empty]; omega
  · have hS_conn : ∀ t : Fin r, (ht : i ≤ t) →
        ((cycleGraph r hr).graph.toSimpleGraph.induce (layoutSuffix L i)).Reachable
          ⟨L i, self_mem_layoutSuffix L i⟩
          ⟨L t, mem_layoutSuffix_iff.mpr (by rw [Equiv.symm_apply_apply]; exact ht)⟩ := by
      intro t ht
      have hstep : ∀ k (hk : i.1 + k < r),
          ((cycleGraph r hr).graph.toSimpleGraph.induce (layoutSuffix L i)).Reachable
            ⟨L i, self_mem_layoutSuffix L i⟩
            ⟨L ⟨i.1 + k, hk⟩, mem_layoutSuffix_iff.mpr (by
              rw [Equiv.symm_apply_apply]; exact Nat.le_add_right _ _)⟩ := by
        intro k
        induction k with
        | zero => intro hk; exact Reachable.refl _
        | succ m ihm =>
          intro hk
          have hprev := ihm (by omega)
          have hadj : ((cycleGraph r hr).graph.toSimpleGraph.induce (layoutSuffix L i)).Adj
              ⟨L ⟨i.1 + m, by omega⟩, mem_layoutSuffix_iff.mpr (by
                rw [Equiv.symm_apply_apply]; exact Nat.le_add_right _ _)⟩
              ⟨L ⟨i.1 + (m + 1), hk⟩, mem_layoutSuffix_iff.mpr (by
                rw [Equiv.symm_apply_apply]; exact Nat.le_add_right _ _)⟩ := by
            refine (Multigraph.toSimpleGraph_adj _).mpr
              (((cycleGraph r hr).graph.adj_iff).mpr ⟨?_, L ⟨i.1 + m, by omega⟩, ?_⟩)
            · intro h; have h1 := congrArg Fin.val (L.injective h); dsimp only at h1; omega
            · change s(L ⟨i.1 + m, by omega⟩, ⟨((L ⟨i.1 + m, by omega⟩).1 + 1) % r, _⟩) =
                s(L ⟨i.1 + m, by omega⟩, L ⟨i.1 + (m + 1), hk⟩)
              congr 1; apply Fin.ext
              change ((x.1 + (i.1 + m)) % r + 1) % r = (x.1 + (i.1 + (m + 1))) % r
              rw [Nat.mod_add_mod, Nat.add_assoc, Nat.add_assoc]
          exact hprev.trans hadj.reachable
      have hreach := hstep (t.1 - i.1) (by have := t.isLt; omega)
      have hteq : (⟨i.1 + (t.1 - i.1), by have := t.isLt; omega⟩ : Fin r) = t :=
        Fin.ext (by dsimp only; change i.1 ≤ t.1 at ht; omega)
      have hsub : (⟨L ⟨i.1 + (t.1 - i.1), by have := t.isLt; omega⟩,
          mem_layoutSuffix_iff.mpr (by rw [Equiv.symm_apply_apply]; exact Nat.le_add_right _ _)⟩ :
          layoutSuffix L i) =
          ⟨L t, mem_layoutSuffix_iff.mpr (by rw [Equiv.symm_apply_apply]; exact ht)⟩ :=
        Subtype.ext (congrArg L hteq)
      exact hsub ▸ hreach
    have hcomp : layoutComp (cycleGraph r hr).graph L i = layoutSuffix L i := by
      ext v
      exact ⟨fun h ↦ (mem_layoutComp_iff.mp h).1, fun hv ↦ by
        refine mem_layoutComp_iff.mpr ⟨hv, ?_⟩
        have h := hS_conn (L.symm v) (mem_layoutSuffix_iff.mp hv)
        have hsub : (⟨L (L.symm v), mem_layoutSuffix_iff.mpr (by
            rw [Equiv.symm_apply_apply]; exact mem_layoutSuffix_iff.mp hv)⟩ : layoutSuffix L i) =
            ⟨v, hv⟩ := Subtype.ext (L.apply_symm_apply v)
        exact hsub ▸ h⟩
    rw [hcomp]
    have hsub : edgeCut (cycleGraph r hr).graph (layoutSuffix L i) ⊆
        {L ⟨i.1 - 1, by have := i.isLt; omega⟩, L ⟨r - 1, by omega⟩} := by
      intro e he
      rcases mem_edgeCut_iff.mp he with ⟨a, ha, b, hb, hlink⟩
      have h1 : s(e, (⟨(e.1 + 1) % r, Nat.mod_lt _ (by omega)⟩ : Fin r)) = s(a, b) := hlink.ends_eq
      have hpos : ∀ t : Fin r, (⟨((L t).1 + 1) % r, Nat.mod_lt _ (by omega)⟩ : Fin r) =
          L ⟨(t.1 + 1) % r, Nat.mod_lt _ (by omega)⟩ := fun t ↦ Fin.ext (by
        change ((x.1 + t.1) % r + 1) % r = (x.1 + (t.1 + 1) % r) % r
        rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc])
      let t := L.symm e
      have het : e = L t := (L.apply_symm_apply e).symm
      rw [het] at h1
      rw [hpos t] at h1
      have ha' : i.1 ≤ (L.symm a).1 := mem_layoutSuffix_iff.mp ha
      have hb' : (L.symm b).1 < i.1 := not_le.mp (fun h ↦ hb (mem_layoutSuffix_iff.mpr h))
      have htLt := t.isLt
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      rcases Sym2.eq_iff.mp h1 with ⟨hta, hnb⟩ | ⟨htb, hna⟩
      · have hta' : t = L.symm a := by rw [← hta, Equiv.symm_apply_apply]
        have hnb' : (⟨(t.1 + 1) % r, Nat.mod_lt _ (by omega)⟩ : Fin r) = L.symm b := by
          rw [← hnb, Equiv.symm_apply_apply]
        have hta1 : i.1 ≤ t.1 := hta' ▸ ha'
        have hnb1 : (t.1 + 1) % r < i.1 := by
          have := congrArg Fin.val hnb'; dsimp only at this; omega
        right; rw [het]; congr 1; apply Fin.ext; dsimp only
        by_cases hlast : t.1 + 1 < r
        · rw [Nat.mod_eq_of_lt hlast] at hnb1; omega
        · omega
      · have htb' : t = L.symm b := by rw [← htb, Equiv.symm_apply_apply]
        have hna' : (⟨(t.1 + 1) % r, Nat.mod_lt _ (by omega)⟩ : Fin r) = L.symm a := by
          rw [← hna, Equiv.symm_apply_apply]
        have htb1 : t.1 < i.1 := htb' ▸ hb'
        have hna1 : i.1 ≤ (t.1 + 1) % r := by
          have := congrArg Fin.val hna'; dsimp only at this; omega
        left; rw [het]; congr 1; apply Fin.ext; dsimp only
        have hlast : t.1 + 1 < r := by have := i.isLt; omega
        rw [Nat.mod_eq_of_lt hlast] at hna1; omega
    exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (Set.ncard_insert_le _ _ |>.trans
      (by rw [Set.ncard_singleton]))

/-- `etw(C_2) = 2`. -/
theorem etw_cycleC2 : etw cycleC2.graph = 2 := by
  apply le_antisymm
  · exact (etw_le_rootedEtw cycleC2.graph 0).trans (rootedEtw_cycleGraph_le_two 2 (by omega) 0)
  · exact min_edeg_le_etw cycleC2.loopless fun v ↦ (edeg_cycleGraph 2 (by omega) v).ge

/-- Every finite connected simple 2-regular multigraph is isomorphic to `cycleGraph r` (`r ≥ 3`). -/
theorem exists_iso_cycleGraph_of_two_regular {V E : Type*} [Finite V] [Finite E]
    {G : Multigraph V E} (hG : G.IsLoopless) (hconn : G.toSimpleGraph.Connected)
    (hsimp : ∀ u v : V, ∀ e₁ e₂ : E, G.IsLink e₁ u v → G.IsLink e₂ u v → e₁ = e₂)
    (hreg : ∀ v : V, edeg G v = 2) :
    ∃ (r : ℕ) (hr : 3 ≤ r), Nonempty (Multigraph.Iso G (cycleGraph r (by omega)).graph) := by
  classical
  have hvreg : ∀ v : V, vdeg G v = 2 := by
    intro v
    have hle : vdeg G v ≤ 2 := (vdeg_le_edeg G v).trans (hreg v).le
    have hge : 2 ≤ vdeg G v := by
      rw [← hreg v]
      let _ : Fintype V := Fintype.ofFinite V
      let _ : Fintype E := Fintype.ofFinite E
      have hcov : ({e : E | G.Inc e v}).toFinset ⊆
          ({w : V | G.Adj v w}).toFinset.biUnion
            (fun w ↦ Finset.univ.filter fun e : E ↦ G.IsLink e v w) := by
        intro e he
        rw [Set.mem_toFinset] at he
        rcases G.inc_iff_exists_isLink.mp he with ⟨w, hlink⟩
        exact Finset.mem_biUnion.mpr ⟨w, Set.mem_toFinset.mpr
          ((G.adj_iff).mpr ⟨hG.ne_of_isLink hlink, e, hlink.ends_eq⟩),
          Finset.mem_filter.mpr ⟨Finset.mem_univ e, hlink⟩⟩
      calc edeg G v
          = ({e : E | G.Inc e v}).toFinset.card := by
            rw [edeg_eq, ← Set.ncard_coe_finset, Set.coe_toFinset]
        _ ≤ _ := Finset.card_le_card hcov
        _ ≤ ∑ w ∈ ({w : V | G.Adj v w}).toFinset,
              (Finset.univ.filter fun e : E ↦ G.IsLink e v w).card := Finset.card_biUnion_le
        _ ≤ ∑ _w ∈ ({w : V | G.Adj v w}).toFinset, 1 := Finset.sum_le_sum fun w _ ↦ by
            rw [Finset.card_le_one]
            intro e₁ he₁ e₂ he₂
            exact hsimp v w e₁ e₂ (Finset.mem_filter.mp he₁).2 (Finset.mem_filter.mp he₂).2
        _ = vdeg G v := by
            rw [Finset.sum_const, smul_eq_mul, mul_one, vdeg_eq, neighborSet_eq_adj_set,
              ← Set.ncard_coe_finset, Set.coe_toFinset]
    omega
  -- Pick a maximum-length simple path in `G.toSimpleGraph`.
  have hmax : ∃ (u v : V) (p : G.toSimpleGraph.Path u v),
      ∀ (a b : V) (q : G.toSimpleGraph.Path a b), q.1.length ≤ p.1.length := by
    let S : Set ℕ := {k : ℕ | ∃ (a b : V) (q : G.toSimpleGraph.Path a b), q.1.length = k}
    have hSne : S.Nonempty :=
      ⟨0, hconn.nonempty.some, hconn.nonempty.some, ⟨Walk.nil, Walk.IsPath.nil⟩, rfl⟩
    have hSbdd : BddAbove S := ⟨Nat.card V, by
      rintro k ⟨a, b, q, rfl⟩
      have hlen := q.1.length_support
      have hnd : q.1.support.length ≤ Nat.card V := by
        have h1 : q.1.support.toFinset.card ≤ Nat.card V := by
          let _ : Fintype V := Fintype.ofFinite V
          rw [Nat.card_eq_fintype_card]; exact Finset.card_le_univ _
        rw [List.toFinset_card_of_nodup q.2.support_nodup] at h1; exact h1
      omega⟩
    have hmem : sSup S ∈ S := Nat.sSup_mem hSne hSbdd
    rcases hmem with ⟨u, v, p, hp⟩
    exact ⟨u, v, p, fun a b q ↦ hp ▸ le_csSup hSbdd ⟨a, b, q, rfl⟩⟩
  obtain ⟨u, v, p, hpmax⟩ := hmax
  have hlen_pos : 1 ≤ p.1.length := by
    have hne : {w : V | G.Adj u w}.Nonempty :=
      Set.nonempty_of_ncard_ne_zero (by rw [← neighborSet_eq_adj_set, ← vdeg_eq, hvreg u]; omega)
    obtain ⟨w, huw⟩ := hne
    have hq := hpmax u w ⟨Walk.cons ((Multigraph.toSimpleGraph_adj _).mpr huw) Walk.nil,
      Walk.IsPath.cons Walk.IsPath.nil (by
        simp only [Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false]
        exact ((Multigraph.toSimpleGraph_adj _).mpr huw).ne)⟩
    exact hq
  -- Show `G.toSimpleGraph.Adj v u` by inspecting the second neighbor of `v`.
  have hvu_adj : G.toSimpleGraph.Adj v u := by
    cases hrev : p.1.reverse with
    | nil =>
      have : p.1.length = 0 := by rw [← Walk.length_reverse, hrev]; rfl
      omega
    | @cons _ v_prev _ hvvp rest =>
      have hex_w : ∃ w : V, G.Adj v w ∧ w ≠ v_prev := by
        have hcard : (G.toSimpleGraph.neighborSet v \ {v_prev}).ncard ≥ 1 := by
          have h1 := Set.ncard_sdiff_singleton_add_one hvvp
            (Set.toFinite (G.toSimpleGraph.neighborSet v))
          rw [← vdeg_eq, hvreg v] at h1; omega
        obtain ⟨w, hw1, hw2⟩ := Set.nonempty_of_ncard_ne_zero (Nat.ne_of_gt hcard)
        exact ⟨w, (Multigraph.toSimpleGraph_adj _).mp hw1, hw2⟩
      obtain ⟨w, hvw, hwvp⟩ := hex_w
      have hw_mem : w ∈ p.1.support := by
        by_contra hwn
        let q : G.toSimpleGraph.Walk u w := p.1.concat ((Multigraph.toSimpleGraph_adj _).mpr hvw)
        have hqpath : q.IsPath := by
          rw [Walk.isPath_def, Walk.support_concat, List.nodup_append]
          refine ⟨p.2.support_nodup, List.nodup_singleton w, fun a ha b hb ↦ ?_⟩
          rw [List.mem_singleton] at hb; subst hb; exact fun h ↦ hwn (h ▸ ha)
        have hle := hpmax u w ⟨q, hqpath⟩
        simp only [q, Walk.length_concat] at hle; omega
      by_cases hwu : w = u
      · exact hwu ▸ (Multigraph.toSimpleGraph_adj _).mpr hvw
      · exfalso
        have hwv : w ≠ v := ((Multigraph.toSimpleGraph_adj _).mpr hvw).ne.symm
        let p₁ := p.1.takeUntil w hw_mem
        let p₂ := p.1.dropUntil w hw_mem
        have hp_spec := Walk.take_spec p.1 hw_mem
        have hsplit : p.1.support = p₁.support.dropLast ++ p₂.support := by
          have hsup := congrArg Walk.support hp_spec
          rw [Walk.support_append] at hsup; rw [← hsup]
          have hne1 : p₁.support ≠ [] := Walk.support_ne_nil p₁
          have hlast1 : p₁.support.getLast hne1 = w := Walk.getLast_support p₁
          have hhead2 : p₂.support = w :: p₂.support.tail := by
            cases p₂ with
            | nil => rfl
            | cons _ _ => rfl
          conv_lhs => rw [← List.dropLast_append_getLast hne1, hlast1, List.append_assoc,
            List.singleton_append, ← hhead2]
        have hdisj_supp : ∀ x ∈ p₁.support, x ≠ w → x ∉ p₂.support := by
          intro x hx1 hxw hx2
          have hnd := p.2.support_nodup
          rw [hsplit, List.nodup_append] at hnd
          have hne1 : p₁.support ≠ [] := Walk.support_ne_nil p₁
          have h1 := List.dropLast_append_getLast hne1
          rw [Walk.getLast_support p₁] at h1
          rw [← h1, List.mem_append, List.mem_singleton] at hx1
          exact hnd.2.2 x (hx1.resolve_right hxw) x hx2 rfl
        have hp₁_rev : ∃ a₁ : V, G.toSimpleGraph.Adj w a₁ ∧ a₁ ∈ p₁.support ∧ a₁ ≠ w := by
          cases h1 : p₁.reverse with
          | nil => exact (hwu rfl).elim
          | @cons _ a₁ _ hwa₁ r₁ =>
            refine ⟨a₁, hwa₁, ?_, hwa₁.ne.symm⟩
            have : a₁ ∈ p₁.reverse.support := by
              rw [h1]; exact List.mem_cons_of_mem _ r₁.start_mem_support
            rwa [Walk.support_reverse, List.mem_reverse] at this
        have hp₂_fwd : ∃ a₂ : V, G.toSimpleGraph.Adj w a₂ ∧ a₂ ∈ p₂.support ∧ a₂ ≠ w ∧ a₂ ≠ v := by
          cases h2 : p₂ with
          | nil => exact (hwv rfl).elim
          | @cons _ a₂ _ hwa₂ r₂ =>
            have ha₂v : a₂ ≠ v := by
              intro h_eq
              cases r₂ with
              | nil =>
                have hrev_eq : p.1.reverse = Walk.cons hwa₂.symm p₁.reverse := by
                  have h' : p.1 = p₁.append (Walk.cons hwa₂ Walk.nil) := by
                    rw [← h2]; exact hp_spec.symm
                  rw [h', Walk.reverse_append]; rfl
                rw [hrev] at hrev_eq
                exact hwvp (by injection hrev_eq; symm; assumption)
              | cons _ r₃ =>
                have hnd : p₂.support.Nodup := (p.2.dropUntil hw_mem).support_nodup
                rw [h2] at hnd
                exact (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).1
                  (h_eq ▸ r₃.end_mem_support)
            refine ⟨a₂, hwa₂, ?_, hwa₂.ne.symm, ha₂v⟩
            exact List.mem_cons_of_mem _ r₂.start_mem_support
        obtain ⟨a₁, hwa₁, ha₁s, ha₁w⟩ := hp₁_rev
        obtain ⟨a₂, hwa₂, ha₂s, _, ha₂v⟩ := hp₂_fwd
        have ha₁_ne_a₂ : a₁ ≠ a₂ := fun heq ↦ hdisj_supp a₁ ha₁s ha₁w (heq ▸ ha₂s)
        have ha₁_ne_v : a₁ ≠ v := fun heq ↦ hdisj_supp a₁ ha₁s ha₁w (heq ▸ p₂.end_mem_support)
        have hsub3 : ({a₁, a₂, v} : Set V) ⊆ {z : V | G.Adj w z} := by
          intro z hz
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
          rcases hz with rfl | rfl | rfl
          · exact (Multigraph.toSimpleGraph_adj _).mp hwa₁
          · exact (Multigraph.toSimpleGraph_adj _).mp hwa₂
          · exact hvw.symm
        have h3 : 3 ≤ vdeg G w := by
          rw [vdeg_eq, neighborSet_eq_adj_set]
          calc 3 = ({a₁, a₂, v} : Set V).ncard := by
                rw [Set.ncard_insert_of_notMem (by simp [ha₁_ne_a₂, ha₁_ne_v]),
                  Set.ncard_pair ha₂v]
            _ ≤ ({z : V | G.Adj w z}).ncard := Set.ncard_le_ncard hsub3 (Set.toFinite _)
        have := hvreg w; omega
  -- `p.1.support` is a cycle covering ALL of `V`, with length `r = p.1.length + 1 ≥ 3`.
  let Llist : List V := p.1.support
  have hLlen : Llist.length = p.1.length + 1 := p.1.length_support
  have hr3 : 3 ≤ Llist.length := by
    have hlen2 : 2 ≤ p.1.length := by
      by_contra hlt
      have hl1 : p.1.length = 1 := by omega
      have hne : (G.toSimpleGraph.neighborSet v \ {u}).ncard ≥ 1 := by
        have h1 := Set.ncard_sdiff_singleton_add_one hvu_adj
          (Set.toFinite (G.toSimpleGraph.neighborSet v))
        rw [← vdeg_eq, hvreg v] at h1; omega
      obtain ⟨w, hvw', hwu⟩ := Set.nonempty_of_ncard_ne_zero (Nat.ne_of_gt hne)
      have hvw : G.Adj v w := (Multigraph.toSimpleGraph_adj _).mp hvw'
      have hwv : w ≠ v := ((Multigraph.toSimpleGraph_adj _).mpr hvw).ne.symm
      have hwn : w ∉ p.1.support := by
        cases hpeq : p.1 with
        | nil => simp [hpeq] at hl1
        | @cons _ y _ _ r0 =>
          cases r0 with
          | nil =>
            simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
              or_false]; push Not; exact ⟨hwu, hwv⟩
          | cons _ _ => simp [hpeq] at hl1
      let q : G.toSimpleGraph.Walk u w := p.1.concat ((Multigraph.toSimpleGraph_adj _).mpr hvw)
      have hqpath : q.IsPath := by
        rw [Walk.isPath_def, Walk.support_concat, List.nodup_append]
        refine ⟨p.2.support_nodup, List.nodup_singleton w, fun a ha b hb ↦ ?_⟩
        rw [List.mem_singleton] at hb; subst hb; exact fun h ↦ hwn (h ▸ ha)
      have hle := hpmax u w ⟨q, hqpath⟩
      simp only [q, Walk.length_concat] at hle; omega
    omega
  let r := Llist.length
  let vertFn : Fin r → V := fun k ↦ Llist[k]
  have hvert_inj : Function.Injective vertFn := by
    intro a b hab
    exact (List.Nodup.getElem_inj_iff p.2.support_nodup).mp hab |> Fin.ext
  have hcyc_adj : ∀ k : Fin r,
      G.Adj (vertFn k) (vertFn ⟨(k.1 + 1) % r, Nat.mod_lt _ (by omega)⟩) := by
    intro k
    have hk := k.isLt
    by_cases hlast : k.1 + 1 < r
    · have hmod : (⟨(k.1 + 1) % r, Nat.mod_lt _ (by omega)⟩ : Fin r) = ⟨k.1 + 1, hlast⟩ :=
        Fin.ext (Nat.mod_eq_of_lt hlast)
      rw [hmod]
      have hadj := Walk.adj_getVert_succ p.1 (show k.1 < p.1.length by omega)
      have hg1 : p.1.getVert k.1 = vertFn k := by
        rw [Walk.getVert_eq_support_getElem p.1 (by omega)]; rfl
      have hg2 : p.1.getVert (k.1 + 1) = vertFn ⟨k.1 + 1, hlast⟩ := by
        rw [Walk.getVert_eq_support_getElem p.1 (by omega)]; rfl
      rw [hg1, hg2] at hadj
      exact (Multigraph.toSimpleGraph_adj _).mp hadj
    · have hlast' : k.1 + 1 = r := by omega
      have hmod : (⟨(k.1 + 1) % r, Nat.mod_lt _ (by omega)⟩ : Fin r) = ⟨0, by omega⟩ :=
        Fin.ext (by dsimp only; rw [hlast', Nat.mod_self])
      rw [hmod]
      have hfirst : vertFn ⟨0, by omega⟩ = u := by
        change Llist[0] =
          u; rw [← Walk.getVert_eq_support_getElem p.1 (by omega), Walk.getVert_zero]
      have hlastv : vertFn k = v := by
        have hk' : k.1 = p.1.length := by omega
        change Llist[k.1] = v
        rw [← Walk.getVert_eq_support_getElem p.1 (by omega), hk', Walk.getVert_length]
      rw [hfirst, hlastv]; exact (Multigraph.toSimpleGraph_adj _).mp hvu_adj
  have hvert_surj : Function.Surjective vertFn := by
    intro z
    by_contra hzn
    obtain ⟨w⟩ := hconn (vertFn ⟨0, by omega⟩) z
    obtain ⟨_, ⟨k, rfl⟩, b, hbn, _, hab⟩ :=
      walk_exists_exit_edge (A := Set.range vertFn) w ⟨⟨0, by omega⟩, rfl⟩ hzn
    let nxt : Fin r := ⟨(k.1 + 1) % r, Nat.mod_lt _ (by omega)⟩
    let prv : Fin r := ⟨(k.1 + r - 1) % r, Nat.mod_lt _ (by omega)⟩
    have hne_np : nxt ≠ prv := by
      intro h; have hv := congrArg Fin.val h; dsimp only [nxt, prv] at hv; have hk := k.isLt
      by_cases hk0 : k.1 = 0
      · rw [hk0, zero_add, zero_add, Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega)] at hv; omega
      · by_cases hlast : k.1 + 1 < r
        · rw [Nat.mod_eq_of_lt hlast] at hv
          have : k.1 + r - 1 = r + (k.1 - 1) := by omega
          rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hv; omega
        · have hlast' : k.1 + 1 = r := by omega
          rw [hlast', Nat.mod_self] at hv
          have : k.1 + r - 1 = r + (k.1 - 1) := by omega
          rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hv; omega
    have hadj_prv : G.Adj (vertFn k) (vertFn prv) := by
      have h := (hcyc_adj prv).symm
      have heq : (⟨(prv.1 + 1) % r, Nat.mod_lt _ (by omega)⟩ : Fin r) = k :=
        Fin.ext (mod_pred_succ (by omega) k.isLt)
      rwa [heq] at h
    have hsub3 : ({vertFn nxt, vertFn prv, b} : Set V) ⊆ {y : V | G.Adj (vertFn k) y} := by
      intro y hy; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
      rcases hy with rfl | rfl | rfl
      · exact hcyc_adj k
      · exact hadj_prv
      · exact (Multigraph.toSimpleGraph_adj _).mp hab
    have h3 : 3 ≤ vdeg G (vertFn k) := by
      rw [vdeg_eq, neighborSet_eq_adj_set]
      have hbn1 : vertFn nxt ≠ b := fun h ↦ hbn ⟨nxt, h⟩
      have hbn2 : vertFn prv ≠ b := fun h ↦ hbn ⟨prv, h⟩
      calc 3 = ({vertFn nxt, vertFn prv, b} : Set V).ncard := by
            rw [Set.ncard_insert_of_notMem (by simp [hvert_inj.ne hne_np, hbn1]),
              Set.ncard_pair hbn2]
        _ ≤ ({y : V | G.Adj (vertFn k) y}).ncard := Set.ncard_le_ncard hsub3 (Set.toFinite _)
    have := hvreg (vertFn k); omega
  let vEquiv : V ≃ Fin r := (Equiv.ofBijective vertFn ⟨hvert_inj, hvert_surj⟩).symm
  have hex_edge : ∀ k : Fin r, ∃ e : E,
      G.IsLink e (vertFn k) (vertFn ⟨(k.1 + 1) % r, Nat.mod_lt _ (by omega)⟩) := fun k ↦ by
    rcases (G.adj_iff).mp (hcyc_adj k) with ⟨_, e, he⟩
    exact ⟨e, (G.isLink_iff).mpr he⟩
  let edgeFn : Fin r → E := fun k ↦ (hex_edge k).choose
  have hedge_inj : Function.Injective edgeFn := by
    intro k₁ k₂ heq
    have h1 := (hex_edge k₁).choose_spec.ends_eq
    have h2 := (hex_edge k₂).choose_spec.ends_eq
    have hpair : s(vertFn k₁, vertFn ⟨(k₁.1 + 1) % r, Nat.mod_lt _ (by omega)⟩) =
        s(vertFn k₂, vertFn ⟨(k₂.1 + 1) % r, Nat.mod_lt _ (by omega)⟩) :=
      h1.symm.trans ((congrArg G.ends heq).trans h2)
    rcases Sym2.eq_iff.mp hpair with ⟨ha, _⟩ | ⟨hab, hba⟩
    · exact hvert_inj ha
    · exfalso
      have h1' := congrArg Fin.val (hvert_inj hab)
      have h2' := congrArg Fin.val (hvert_inj hba)
      dsimp only at h1' h2'
      have hk1 := k₁.isLt; have hk2 := k₂.isLt
      by_cases h1lt : k₁.1 + 1 < r <;> by_cases h2lt : k₂.1 + 1 < r
      · rw [Nat.mod_eq_of_lt h1lt] at h2'; rw [Nat.mod_eq_of_lt h2lt] at h1'; omega
      · have : k₂.1 + 1 = r := by omega
        rw [this, Nat.mod_self] at h1'; rw [Nat.mod_eq_of_lt h1lt] at h2'; omega
      · have : k₁.1 + 1 = r := by omega
        rw [this, Nat.mod_self] at h2'; rw [Nat.mod_eq_of_lt h2lt] at h1'; omega
      · have h1r : k₁.1 + 1 = r := by omega
        have h2r : k₂.1 + 1 = r := by omega
        rw [h2r, Nat.mod_self] at h1'; omega
  have hedge_surj : Function.Surjective edgeFn := by
    intro e
    rcases G.exists_isLink e with ⟨a, b, hlink⟩
    have ha_ne_b : a ≠ b := hG.ne_of_isLink hlink
    let ka := vEquiv a
    have ha_eq : vertFn ka = a :=
      (Equiv.ofBijective vertFn ⟨hvert_inj, hvert_surj⟩).apply_symm_apply a
    let nxt : Fin r := ⟨(ka.1 + 1) % r, Nat.mod_lt _ (by omega)⟩
    let prv : Fin r := ⟨(ka.1 + r - 1) % r, Nat.mod_lt _ (by omega)⟩
    have hadj_prv : G.Adj (vertFn ka) (vertFn prv) := by
      have h := (hcyc_adj prv).symm
      have heq : (⟨(prv.1 + 1) % r, Nat.mod_lt _ (by omega)⟩ : Fin r) = ka :=
        Fin.ext (mod_pred_succ (by omega) ka.isLt)
      rwa [heq] at h
    have hb_cases : b = vertFn nxt ∨ b = vertFn prv := by
      by_contra hnot; push Not at hnot
      have hne_np : nxt ≠ prv := by
        intro h; have hv := congrArg Fin.val h; dsimp only [nxt, prv] at hv; have hk := ka.isLt
        by_cases hk0 : ka.1 = 0
        · rw [hk0, zero_add, zero_add, Nat.mod_eq_of_lt (by omega),
            Nat.mod_eq_of_lt (by omega)] at hv; omega
        · by_cases hlast : ka.1 + 1 < r
          · rw [Nat.mod_eq_of_lt hlast] at hv
            have : ka.1 + r - 1 = r + (ka.1 - 1) := by omega
            rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hv; omega
          · have hlast' : ka.1 + 1 = r := by omega
            rw [hlast', Nat.mod_self] at hv
            have : ka.1 + r - 1 = r + (ka.1 - 1) := by omega
            rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hv; omega
      have hsub3 : ({vertFn nxt, vertFn prv, b} : Set V) ⊆ {y : V | G.Adj a y} := by
        intro y hy; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
        rcases hy with rfl | rfl | rfl
        · rw [← ha_eq]; exact hcyc_adj ka
        · rw [← ha_eq]; exact hadj_prv
        · exact (G.adj_iff).mpr ⟨ha_ne_b, e, hlink.ends_eq⟩
      have h3 : 3 ≤ vdeg G a := by
        rw [vdeg_eq, neighborSet_eq_adj_set]
        calc 3 = ({vertFn nxt, vertFn prv, b} : Set V).ncard := by
              rw [Set.ncard_insert_of_notMem (by simp [hvert_inj.ne hne_np, hnot.1.symm]),
                Set.ncard_pair hnot.2.symm]
          _ ≤ _ := Set.ncard_le_ncard hsub3 (Set.toFinite _)
      have := hvreg a; omega
    rcases hb_cases with rfl | rfl
    · exact ⟨ka, hsimp _ _ _ _ (hex_edge ka).choose_spec (ha_eq.symm ▸ hlink)⟩
    · have hlink_prv : G.IsLink e (vertFn prv) (vertFn ⟨(prv.1 + 1) % r, Nat.mod_lt _ (by omega)⟩)
        := by
        have heq : (⟨(prv.1 + 1) % r, Nat.mod_lt _ (by omega)⟩ : Fin r) = ka :=
          Fin.ext (mod_pred_succ (by omega) ka.isLt)
        rw [heq, ha_eq]; exact hlink.symm
      exact ⟨prv, hsimp _ _ _ _ (hex_edge prv).choose_spec hlink_prv⟩
  let eEquiv : E ≃ Fin r := (Equiv.ofBijective edgeFn ⟨hedge_inj, hedge_surj⟩).symm
  refine ⟨r, hr3, ⟨⟨vEquiv, eEquiv, fun e ↦ ?_⟩⟩⟩
  have he_eq : e = edgeFn (eEquiv e) :=
    ((Equiv.ofBijective edgeFn ⟨hedge_inj, hedge_surj⟩).apply_symm_apply e).symm
  have hlink := (hex_edge (eEquiv e)).choose_spec
  change s(eEquiv e, ⟨((eEquiv e).1 + 1) % r, _⟩) = Sym2.map vEquiv (G.ends e)
  have hmap : G.ends e =
    s(vertFn (eEquiv e), vertFn ⟨((eEquiv e).1 + 1) % r, Nat.mod_lt _ (by omega)⟩)
    := by conv_lhs => rw [he_eq]; exact hlink.ends_eq
  rw [hmap, Sym2.map_mk]
  have hv : ∀ k : Fin r, vEquiv (vertFn k) = k :=
    (Equiv.ofBijective vertFn ⟨hvert_inj, hvert_surj⟩).symm_apply_apply
  rw [hv, hv]

end CycleGraphs

end Papers.arxiv_2112_07524
