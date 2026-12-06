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

public import Papers.arxiv_2112_07524.UniversalObstructionsSubdiv

import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases

/-!
# Concrete Universal Obstruction Families (`θ_k`, `dot(θ_k)`, `tilde(φ_k)`, `dot(φ_k)`, `dot(W_r)`)

This module defines the five parameterized graph families of Section 5 of `arXiv:2112.07524`:

* `thetaGraph k` (`θ_k`) and `dotTheta k` (`dot(θ_k)`),
* `fanGraph k` (`φ_k`), `tildeFan k` (intended `tilde(φ_k)`), `tildeFanLiteral k` (literal L1516),
  and `dotFan k` (`dot(φ_k)`),
* `wallSimpleGraph r hr`, `wallGraph r hr` (`W_r`), and `dotWall r hr` (`dot(W_r)`),
* `etwUnivObs : Fin 5 → ParamFamily` (`{H^1, …, H^5}`) and `wallImmersionParam`.

It proves their degree formulas, simplicity, biconnectedness, treewidth bounds (including
`r ≤ (dotWall r hr).graph.toSimpleGraph.treewidth` via `rectGridGraph r r ≤_m W_r`), and
subgraph embeddings.
-/

public section

namespace Papers.arxiv_2112_07524

open Combinatorics SimpleGraph

/-! ### 1. Finite Simple Graphs as `FinMultigraph` -/

section SimpleToFinMultigraph

/-- Convert a finite decidable simple graph into a simple `FinMultigraph`. -/
@[expose] noncomputable def simpleGraphToFinMultigraph {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : FinMultigraph :=
  let eV : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let eE : G.edgeFinset ≃ Fin G.edgeFinset.card :=
    Fintype.equivFinOfCardEq (Fintype.card_coe G.edgeFinset)
  { n := Fintype.card V
    m := G.edgeFinset.card
    graph := ⟨fun f ↦ ((eE.symm f).1).map eV⟩
    loopless := by
      rw [Multigraph.isLoopless_iff]
      intro f hdiag
      change (((eE.symm f).1).map eV).IsDiag at hdiag
      have hmem : (eE.symm f).1 ∈ G.edgeFinset := (eE.symm f).2
      generalize hs : (eE.symm f).1 = s at hdiag hmem
      rcases s with ⟨a, b⟩
      rw [Sym2.map_mk, Sym2.mk_isDiag_iff] at hdiag
      have hab : a = b := eV.injective hdiag
      have hadj : G.Adj a b := G.mem_edgeFinset.mp hmem
      exact G.loopless.irrefl a (hab ▸ hadj) }

/-- Underlying simple graph isomorphism
`(simpleGraphToFinMultigraph G).graph.toSimpleGraph ≃g G`. -/
noncomputable def simpleGraphToFinMultigraph_iso {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (simpleGraphToFinMultigraph G).graph.toSimpleGraph ≃g G :=
  let eV : V ≃ Fin (simpleGraphToFinMultigraph G).n := Fintype.equivFin V
  let eE : G.edgeFinset ≃ Fin (simpleGraphToFinMultigraph G).m :=
    Fintype.equivFinOfCardEq (Fintype.card_coe G.edgeFinset)
  { toEquiv := eV.symm
    map_rel_iff' := by
      intro a b
      change G.Adj (eV.symm a) (eV.symm b) ↔
        (simpleGraphToFinMultigraph G).graph.toSimpleGraph.Adj a b
      rw [Multigraph.toSimpleGraph_adj, Multigraph.adj_iff]
      constructor
      · intro hadj
        have hmem : s(eV.symm a, eV.symm b) ∈ G.edgeFinset := G.mem_edgeFinset.mpr hadj
        refine ⟨fun h ↦ hadj.ne (congrArg eV.symm h), eE ⟨s(eV.symm a, eV.symm b), hmem⟩, ?_⟩
        change ((eE.symm (eE ⟨s(eV.symm a, eV.symm b), hmem⟩)).1).map eV = s(a, b)
        rw [Equiv.symm_apply_apply, Sym2.map_mk, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      · rintro ⟨_, f, hf⟩
        change ((eE.symm f).1).map eV = s(a, b) at hf
        have hmem : (eE.symm f).1 ∈ G.edgeFinset := (eE.symm f).2
        have heq : (eE.symm f).1 = s(eV.symm a, eV.symm b) := by
          apply Sym2.map.injective eV.injective
          rw [hf, Sym2.map_mk, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        rw [heq] at hmem
        exact G.mem_edgeFinset.mp hmem }

/-- `simpleGraphToFinMultigraph G` is always simple. -/
theorem isSimpleMultigraph_simpleGraphToFinMultigraph {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsSimpleMultigraph (simpleGraphToFinMultigraph G) := by
  refine isSimpleMultigraph_iff.mpr fun f₁ f₂ heq ↦ ?_
  let eV : V ≃ Fin (simpleGraphToFinMultigraph G).n := Fintype.equivFin V
  let eE : G.edgeFinset ≃ Fin (simpleGraphToFinMultigraph G).m :=
    Fintype.equivFinOfCardEq (Fintype.card_coe G.edgeFinset)
  change ((eE.symm f₁).1).map eV = ((eE.symm f₂).1).map eV at heq
  exact eE.symm.injective (Subtype.ext (Sym2.map.injective eV.injective heq))

/-- Edge-degree in `simpleGraphToFinMultigraph G` equals simple-graph degree. -/
theorem edeg_simpleGraphToFinMultigraph {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : Fin (simpleGraphToFinMultigraph G).n) :
    edeg (simpleGraphToFinMultigraph G).graph v =
      (G.neighborSet ((simpleGraphToFinMultigraph_iso G) v)).ncard := by
  rw [← (isSimpleMultigraph_simpleGraphToFinMultigraph G).vdeg_eq_edeg v, vdeg_eq]
  let iso := simpleGraphToFinMultigraph_iso G
  have himg : G.neighborSet (iso v) =
      iso '' (simpleGraphToFinMultigraph G).graph.toSimpleGraph.neighborSet v := by
    ext w; simp only [Set.mem_image, SimpleGraph.mem_neighborSet]
    constructor
    · intro hw
      refine ⟨iso.symm w, ?_, iso.apply_symm_apply w⟩
      exact iso.map_rel_iff.mp (by simpa only [RelIso.apply_symm_apply] using hw)
    · rintro ⟨u, hu, rfl⟩; exact iso.map_rel_iff.mpr hu
  rw [himg, Set.ncard_image_of_injective _ iso.injective]

/-- An injective simple-graph homomorphism induces an `IsMultigraphSubgraph` on
`simpleGraphToFinMultigraph`. -/
theorem simpleGraphToFinMultigraph_subgraph_of_hom {V W : Type*} [Fintype V]
    [Fintype W] {H : SimpleGraph V} {G : SimpleGraph W}
    [DecidableRel H.Adj] [DecidableRel G.Adj]
    (φ : H →g G) (hφ : Function.Injective φ) :
    IsMultigraphSubgraph (simpleGraphToFinMultigraph H).graph
      (simpleGraphToFinMultigraph G).graph := by
  let eVH : V ≃ Fin (simpleGraphToFinMultigraph H).n := Fintype.equivFin V
  let eVG : W ≃ Fin (simpleGraphToFinMultigraph G).n := Fintype.equivFin W
  let eEH : H.edgeFinset ≃ Fin (simpleGraphToFinMultigraph H).m :=
    Fintype.equivFinOfCardEq (Fintype.card_coe H.edgeFinset)
  let eEG : G.edgeFinset ≃ Fin (simpleGraphToFinMultigraph G).m :=
    Fintype.equivFinOfCardEq (Fintype.card_coe G.edgeFinset)
  let toV : Fin (simpleGraphToFinMultigraph H).n → Fin (simpleGraphToFinMultigraph G).n :=
    fun x ↦ eVG (φ (eVH.symm x))
  have hmemG : ∀ f : Fin (simpleGraphToFinMultigraph H).m,
      ((eEH.symm f).1).map φ ∈ G.edgeFinset := by
    intro f
    have h1 : (eEH.symm f).1 ∈ H.edgeSet := H.mem_edgeFinset.mp (eEH.symm f).2
    generalize hs : (eEH.symm f).1 = s at h1
    rcases s with ⟨a, b⟩
    exact G.mem_edgeFinset.mpr (φ.map_rel h1)
  let toE : Fin (simpleGraphToFinMultigraph H).m → Fin (simpleGraphToFinMultigraph G).m := fun f ↦
    eEG ⟨((eEH.symm f).1).map φ, hmemG f⟩
  refine isMultigraphSubgraph_iff.mpr ⟨⟨toV, toE, fun f ↦ ?_⟩, ?_, ?_⟩
  · change ((eEG.symm (toE f)).1).map eVG = (((eEH.symm f).1).map eVH).map toV
    dsimp only [toE, toV]
    rw [Equiv.symm_apply_apply, Sym2.map_map, Sym2.map_map]
    congr 1
    funext x
    simp only [Function.comp_apply, Equiv.symm_apply_apply]
  · intro x y h; exact eVH.symm.injective (hφ (eVG.injective h))
  · intro f₁ f₂ h
    have h1 := congrArg Subtype.val (eEG.injective h)
    exact eEH.symm.injective (Subtype.ext (Sym2.map.injective hφ h1))

end SimpleToFinMultigraph

/-! ### 2. Theta Graphs `θ_k` and Weak Subdivisions `dot(θ_k)` -/

section ThetaFamily

/-- The `k`-theta multigraph `θ_k` (`arXiv:2112.07524`, Section 5): `2` poles `{0, 1}` joined by
`k` parallel edges. -/
@[expose] def thetaGraph (k : ℕ) : FinMultigraph where
  n := 2
  m := k
  graph := ⟨fun _ ↦ s(⟨0, by omega⟩, ⟨1, by omega⟩)⟩
  loopless := by
    rw [Multigraph.isLoopless_iff]
    intro _ hdiag
    change (s((⟨0, by omega⟩ : Fin 2), ⟨1, by omega⟩)).IsDiag at hdiag
    rw [Sym2.mk_isDiag_iff] at hdiag
    have hv := congrArg Fin.val hdiag; dsimp only at hv; omega

/-- The weak subdivision `dot(θ_k)` of `θ_k`. -/
@[expose] noncomputable def dotTheta (k : ℕ) : FinMultigraph := weakSubdiv (thetaGraph k)

/-- Number of vertices of `thetaGraph k`. -/
lemma thetaGraph_n (k : ℕ) : (thetaGraph k).n = 2 := rfl

/-- Number of edges of `thetaGraph k`. -/
lemma thetaGraph_m (k : ℕ) : (thetaGraph k).m = k := rfl

/-- Characterization of `dotTheta k` as `weakSubdiv (thetaGraph k)`. -/
lemma dotTheta_eq (k : ℕ) : dotTheta k = weakSubdiv (thetaGraph k) := rfl

/-- Every vertex of `θ_k` has edge-degree `k`. -/
theorem edeg_thetaGraph (k : ℕ) (v : Fin (thetaGraph k).n) :
    edeg (thetaGraph k).graph v = k := by
  have hn : (thetaGraph k).n = 2 := rfl
  have hm : (thetaGraph k).m = k := rfl
  rw [edeg_eq]
  have hset : {e : Fin (thetaGraph k).m | (thetaGraph k).graph.Inc e v} = Set.univ := by
    ext e; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, Multigraph.inc_iff]
    change v ∈ s((⟨0, by omega⟩ : Fin (thetaGraph k).n), ⟨1, by omega⟩)
    rw [Sym2.mem_iff]
    have hv := v.isLt
    by_cases h0 : v.1 = 0
    · left; exact Fin.ext (by dsimp only; omega)
    · right; exact Fin.ext (by dsimp only; omega)
  rw [hset, Set.ncard_univ, Nat.card_fin, hm]

/-- Every vertex of `θ_k` has vertex-degree at most `1`. -/
theorem vdeg_thetaGraph_le_one (k : ℕ) (v : Fin (thetaGraph k).n) :
    vdeg (thetaGraph k).graph v ≤ 1 := by
  have hn : (thetaGraph k).n = 2 := rfl
  rw [vdeg_eq]
  have hsub : (thetaGraph k).graph.toSimpleGraph.neighborSet v ⊆
      {(⟨1 - v.1, by omega⟩ : Fin (thetaGraph k).n)} := by
    intro w hw
    rw [SimpleGraph.mem_neighborSet] at hw
    have hne := hw.ne
    have hv := v.isLt; have hwv := w.isLt
    exact Set.mem_singleton_iff.mpr (Fin.ext (by
      dsimp only
      have hne' : v.1 ≠ w.1 := fun h ↦ hne (Fin.ext h)
      omega))
  exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (by rw [Set.ncard_singleton])

/-- `θ_k` has edge multiplicity `k` between poles `0` and `1`. -/
theorem edgeMultiplicity_thetaGraph (k : ℕ) :
    (thetaGraph k).graph.edgeMultiplicity (⟨0, Nat.zero_lt_two⟩ : Fin (thetaGraph k).n)
      (⟨1, Nat.one_lt_two⟩ : Fin (thetaGraph k).n) = k := by
  classical
  have hm : (thetaGraph k).m = k := rfl
  rw [Multigraph.edgeMultiplicity_def]
  have hfilt : (Finset.univ.filter fun e : Fin (thetaGraph k).m ↦
      (thetaGraph k).graph.ends e = s((⟨0, Nat.zero_lt_two⟩ : Fin (thetaGraph k).n),
        (⟨1, Nat.one_lt_two⟩ : Fin (thetaGraph k).n))) = Finset.univ := by
    ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; rfl
  rw [hfilt, Finset.card_univ, Fintype.card_fin, hm]

/-- `θ_k` has treewidth at most `2` (in fact `≤ 1`). -/
theorem treewidth_thetaGraph_le_two (k : ℕ) :
    (thetaGraph k).graph.toSimpleGraph.treewidth ≤ 2 := by
  have hn : (thetaGraph k).n = 2 := rfl
  let T : SimpleGraph (Fin 1) := ⊥
  let X : Fin 1 → Set (Fin (thetaGraph k).n) := fun _ ↦ Set.univ
  have hT : T.IsTree := by
    refine ⟨(connected_iff_exists_forall_reachable _).mpr ⟨0, fun u ↦ ?_⟩, fun u c hc ↦ ?_⟩
    · fin_cases u; exact Reachable.refl _
    · rcases c with _ | ⟨hab, _⟩
      · exact hc.ne_nil rfl
      · exact hab.elim
  have hTD : (thetaGraph k).graph.toSimpleGraph.IsTreeDecomposition T X := by
    rw [SimpleGraph.isTreeDecomposition_iff]
    refine ⟨hT, ?_, fun _ _ _ ↦ ⟨0, trivial, trivial⟩, fun v a b ↦ ?_⟩
    · ext x; simp [X]
    · have ha : a.1 = 0 := Fin.eq_zero a.1
      have hb : b.1 = 0 := Fin.eq_zero b.1
      have hab : a = b := Subtype.ext (ha.trans hb.symm)
      rw [hab]
  refine SimpleGraph.treewidth_le_iff.mpr (SimpleGraph.hasTreewidthLe_iff.mpr
    ⟨1, T, X, SimpleGraph.isTreeDecompositionOfWidthLe_iff.mpr ⟨hTD, fun _ ↦ ⟨Set.toFinite _, ?_⟩⟩⟩)
  change (Set.univ : Set (Fin (thetaGraph k).n)).ncard ≤ 2 + 1
  rw [Set.ncard_univ, Nat.card_fin, hn]; omega

/-- `θ_k` is biconnected for `k ≥ 1`. -/
theorem biconnected_thetaGraph {k : ℕ} (hk : 1 ≤ k) :
    (thetaGraph k).graph.toSimpleGraph.Connected ∧
      ∀ v : Fin (thetaGraph k).n, ¬ (thetaGraph k).graph.toSimpleGraph.IsCutVertex v := by
  have hn : (thetaGraph k).n = 2 := rfl
  have hm : (thetaGraph k).m = k := rfl
  have hadj01 : (thetaGraph k).graph.toSimpleGraph.Adj
      (⟨0, by omega⟩ : Fin (thetaGraph k).n) ⟨1, by omega⟩ :=
    (Multigraph.toSimpleGraph_adj _).mpr (((thetaGraph k).graph.adj_iff).mpr
      ⟨fun h ↦ by have := congrArg Fin.val h; dsimp only at this; omega, ⟨0, by omega⟩, rfl⟩)
  refine ⟨(connected_iff_exists_forall_reachable _).mpr ⟨⟨0, by omega⟩, fun v ↦ ?_⟩,
    fun v hv ↦ ?_⟩
  · have hvLt := v.isLt
    by_cases hv0 : v.1 = 0
    · rw [show v = ⟨0, by omega⟩ from Fin.ext (by dsimp only; omega)]
    · rw [show v = ⟨1, by omega⟩ from Fin.ext (by dsimp only; omega)]; exact hadj01.reachable
  · rw [SimpleGraph.isCutVertex_iff_exists_forall_walk_mem_support] at hv
    rcases hv with ⟨x, y, hxv, hyv, _, hsep⟩
    have hxy : x = y := by
      have := x.isLt; have := y.isLt; have := v.isLt
      have hx : x.1 ≠ v.1 := fun h ↦ hxv (Fin.ext h)
      have hy : y.1 ≠ v.1 := fun h ↦ hyv (Fin.ext h)
      exact Fin.ext (by omega)
    subst hxy
    have hmem := hsep Walk.nil
    simp only [Walk.support_nil, List.mem_singleton] at hmem
    exact hxv hmem.symm

/-- For `k ≥ 3`, `dotTheta k` coincides with `fullSubdiv (thetaGraph k)`. -/
theorem dotTheta_eq_fullSubdiv {k : ℕ} (hk : 3 ≤ k) :
    dotTheta k = fullSubdiv (thetaGraph k) := by
  classical
  rw [dotTheta_eq, weakSubdiv_eq_subdivideEdges, fullSubdiv_eq_subdivideEdges]
  congr 1
  ext e
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
  intro v _
  rw [edeg_thetaGraph]; exact hk

/-- For `k ≥ 3`, `dotTheta k` is simple. -/
theorem isSimpleMultigraph_dotTheta {k : ℕ} (hk : 3 ≤ k) :
    IsSimpleMultigraph (dotTheta k) := by
  rw [dotTheta_eq_fullSubdiv hk]
  exact isSimpleMultigraph_fullSubdiv (thetaGraph k)

/-- For `k ≥ 3`, `dotTheta k` has treewidth at most `2`. -/
theorem treewidth_dotTheta_le_two (k : ℕ) :
    (dotTheta k).graph.toSimpleGraph.treewidth ≤ 2 :=
  treewidth_subdivideEdges_le (thetaGraph k) _ le_rfl (treewidth_thetaGraph_le_two k)

/-- For `k ≥ 3`, `dotTheta k` is biconnected. -/
theorem biconnected_dotTheta {k : ℕ} (hk : 3 ≤ k) :
    (dotTheta k).graph.toSimpleGraph.Connected ∧
      ∀ v : Fin (dotTheta k).n, ¬ (dotTheta k).graph.toSimpleGraph.IsCutVertex v := by
  have hm : (thetaGraph k).m = k := rfl
  rw [dotTheta_eq_fullSubdiv hk]
  obtain ⟨hconn, hcut⟩ := biconnected_thetaGraph (by omega : 1 ≤ k)
  refine biconnected_subdivideEdges Finset.univ hconn hcut fun e _ ↦ ?_
  have h1 : (thetaGraph k).graph.toSimpleGraph.Adj (edgeEndA (thetaGraph k) e)
      (edgeEndB (thetaGraph k) e) :=
    (Multigraph.toSimpleGraph_adj _).mpr (((thetaGraph k).graph.adj_iff).mpr
      ⟨edgeEnd_ne _ e, e, (edgeEnd_isLink _ e).ends_eq⟩)
  refine ⟨Walk.cons h1 Walk.nil, fun f hf hun _ ↦ ?_⟩
  let e' : Fin (thetaGraph k).m := if e.1 = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
  have hne : e' ≠ e := by
    intro h; have hv := congrArg Fin.val h; dsimp only [e'] at hv
    split_ifs at hv <;> (dsimp only at hv; omega)
  exact hun e' hne rfl

/-- `thetaGraph k` is a subgraph of `thetaGraph (k + 1)`. -/
theorem thetaGraph_subgraph_succ (k : ℕ) :
    IsMultigraphSubgraph (thetaGraph k).graph (thetaGraph (k + 1)).graph := by
  have hm1 : (thetaGraph k).m = k := rfl
  have hm2 : (thetaGraph (k + 1)).m = k + 1 := rfl
  refine isMultigraphSubgraph_iff.mpr
    ⟨⟨id, fun e ↦ ⟨e.1, by have := e.isLt; omega⟩, fun _ ↦ rfl⟩, Function.injective_id,
      fun _ _ h ↦ ?_⟩
  have hv := congrArg Fin.val h; exact Fin.ext hv

/-- `dotTheta k` is a subgraph of `dotTheta (k + 1)` for `k ≥ 3`. -/
theorem dotTheta_subgraph_succ {k : ℕ} (hk : 3 ≤ k) :
    IsMultigraphSubgraph (dotTheta k).graph (dotTheta (k + 1)).graph := by
  have hm1 : (thetaGraph k).m = k := rfl
  have hm2 : (thetaGraph (k + 1)).m = k + 1 := rfl
  rw [dotTheta_eq_fullSubdiv hk, dotTheta_eq_fullSubdiv (by omega : 3 ≤ k + 1)]
  let φ : Multigraph.Hom (thetaGraph k).graph (thetaGraph (k + 1)).graph :=
    ⟨id, fun e ↦ ⟨e.1, by have := e.isLt; omega⟩, fun _ ↦ rfl⟩
  have hsub := subdivideEdges_subgraph_of_subgraph φ Function.injective_id
    (fun _ _ h ↦ by have hv := congrArg Fin.val h; exact Fin.ext hv) Finset.univ
  have hfilt : (Finset.univ.filter fun e : Fin (thetaGraph k).m ↦
      φ.toEdge e ∈ (Finset.univ : Finset (Fin (thetaGraph (k + 1)).m))) = Finset.univ := by
    ext e; simp
  rwa [hfilt] at hsub

end ThetaFamily

/-! ### 3. Fan Graphs `φ_k`, `tilde(φ_k)`, `tildeFanLiteral k`, and `dot(φ_k)` -/

section FanFamily

/-- Endpoint map for the `k`-fan `φ_k`: vertex `0` is the universal apex, vertices `1, …, k` form
the path `P_k`. Edges `0, …, k - 1` are spokes `(0, e + 1)` and edges `k, …, 2k - 2` are path edges
`(e - k + 1, e - k + 2)`. -/
@[expose] def fanEnds (k : ℕ) (e : Fin (k + (k - 1))) : Sym2 (Fin (k + 1)) :=
  if h : e.1 < k then
    s(⟨0, by omega⟩, ⟨e.1 + 1, by omega⟩)
  else
    s(⟨e.1 - k + 1, by omega⟩, ⟨e.1 - k + 2, by omega⟩)

/-- The `k`-fan `φ_k` (`arXiv:2112.07524`, Section 5): a path `P_k` on `k` vertices plus a
universal apex `0`. -/
@[expose] def fanGraph (k : ℕ) : FinMultigraph where
  n := k + 1
  m := k + (k - 1)
  graph := ⟨fanEnds k⟩
  loopless := by
    rw [Multigraph.isLoopless_iff]
    intro e hdiag
    change (fanEnds k e).IsDiag at hdiag
    dsimp only [fanEnds] at hdiag
    by_cases h : e.1 < k
    · simp only [h, ↓reduceDIte, Sym2.mk_isDiag_iff] at hdiag
      have hv := congrArg Fin.val hdiag; dsimp only at hv; omega
    · simp only [h, ↓reduceDIte, Sym2.mk_isDiag_iff] at hdiag
      have hv := congrArg Fin.val hdiag; dsimp only at hv; omega

/-- Interior path edges of `φ_k`: path edges `(v_j, v_{j+1})` with `1 ≤ j ≤ k - 3` (i.e.
connecting two interior path vertices of degree `3`). -/
@[expose] def fanInteriorPathEdges (k : ℕ) : Finset (Fin (fanGraph k).m) :=
  Finset.univ.filter fun e : Fin (fanGraph k).m ↦ k + 1 ≤ e.1 ∧ e.1 + 1 < k + (k - 1)

/-- Intended `tilde(φ_k)` (`arXiv:2112.07524`, Figure 5 & Section 5): `φ_k` with all interior
path edges subdivided once. -/
@[expose] noncomputable def tildeFan (k : ℕ) : FinMultigraph :=
  subdivideEdges (fanGraph k) (fanInteriorPathEdges k)

/-- Literal L1516 `tilde(φ_k)`: `φ_k` with every edge whose two endpoints both have `vdeg = 3`
subdivided once. Agrees with `tildeFan k` for all `k ≥ 4`, but at `k = 3` also subdivides the
central spoke `(0, 2)` (breaking Claim 1 monotonicity at `i = 0`). -/
@[expose] noncomputable def tildeFanLiteral (k : ℕ) : FinMultigraph := by
  classical
  exact subdivideEdges (fanGraph k)
    (Finset.univ.filter fun e : Fin (fanGraph k).m ↦
      ∀ v ∈ (fanGraph k).graph.ends e, vdeg (fanGraph k).graph v = 3)

/-- The weak subdivision `dot(φ_k)` of `φ_k`. -/
@[expose] noncomputable def dotFan (k : ℕ) : FinMultigraph := weakSubdiv (fanGraph k)

/-- Number of vertices of `fanGraph k`. -/
lemma fanGraph_n (k : ℕ) : (fanGraph k).n = k + 1 := rfl

/-- Number of edges of `fanGraph k`. -/
lemma fanGraph_m (k : ℕ) : (fanGraph k).m = k + (k - 1) := rfl

/-- Branching endpoint formula for `fanEnds`. -/
lemma fanEnds_eq (k : ℕ) (e : Fin (k + (k - 1))) :
    fanEnds k e =
      if h : e.1 < k then
        s(⟨0, by omega⟩, ⟨e.1 + 1, by omega⟩)
      else
        s(⟨e.1 - k + 1, by omega⟩, ⟨e.1 - k + 2, by omega⟩) := rfl

/-- Membership characterization for `fanInteriorPathEdges k`. -/
lemma mem_fanInteriorPathEdges_iff {k : ℕ} {e : Fin (fanGraph k).m} :
    e ∈ fanInteriorPathEdges k ↔ k + 1 ≤ e.1 ∧ e.1 + 1 < k + (k - 1) := by
  simp only [fanInteriorPathEdges, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Characterization of `tildeFan k` via `subdivideEdges`. -/
lemma tildeFan_eq (k : ℕ) :
    tildeFan k = subdivideEdges (fanGraph k) (fanInteriorPathEdges k) := rfl

/-- Characterization of `dotFan k` as `weakSubdiv (fanGraph k)`. -/
lemma dotFan_eq (k : ℕ) : dotFan k = weakSubdiv (fanGraph k) := rfl

/-- `fanGraph k` is simple for all `k`. -/
theorem isSimpleMultigraph_fanGraph (k : ℕ) : IsSimpleMultigraph (fanGraph k) := by
  refine isSimpleMultigraph_iff.mpr fun e₁ e₂ heq ↦ ?_
  change fanEnds k ⟨e₁.1, e₁.isLt⟩ = fanEnds k ⟨e₂.1, e₂.isLt⟩ at heq
  dsimp only [fanEnds] at heq
  by_cases h1 : e₁.1 < k <;> by_cases h2 : e₂.1 < k
  · simp only [h1, h2, ↓reduceDIte, Sym2.eq_iff] at heq
    rcases heq with ⟨_, hb⟩ | ⟨ha, _⟩
    · have hv := congrArg Fin.val hb; dsimp only at hv; exact Fin.ext (by omega)
    · have hv := congrArg Fin.val ha; dsimp only at hv; omega
  · simp only [h1, h2, ↓reduceDIte, Sym2.eq_iff] at heq
    rcases heq with ⟨ha, _⟩ | ⟨ha, _⟩ <;> (have hv := congrArg Fin.val ha; dsimp only at hv; omega)
  · simp only [h1, h2, ↓reduceDIte, Sym2.eq_iff] at heq
    rcases heq with ⟨ha, _⟩ | ⟨_, hb⟩
    · have hv := congrArg Fin.val ha; dsimp only at hv; omega
    · have hv := congrArg Fin.val hb; dsimp only at hv; omega
  · simp only [h1, h2, ↓reduceDIte, Sym2.eq_iff] at heq
    rcases heq with ⟨ha, _⟩ | ⟨ha, hb⟩
    · have hv := congrArg Fin.val ha; dsimp only at hv; exact Fin.ext (by omega)
    · have hv1 := congrArg Fin.val ha; have hv2 := congrArg Fin.val hb; dsimp only at hv1 hv2
      omega

/-- Exact edge-degree of every vertex in `fanGraph k` (`k ≥ 2`). -/
theorem edeg_fanGraph {k : ℕ} (hk : 2 ≤ k) (v : Fin (fanGraph k).n) :
    edeg (fanGraph k).graph v =
      if v.1 = 0 then k else if v.1 = 1 ∨ v.1 = k then 2 else 3 := by
  classical
  have hn : (fanGraph k).n = k + 1 := rfl
  have hm : (fanGraph k).m = k + (k - 1) := rfl
  rw [edeg_eq]
  have hvLt : v.1 < k + 1 := v.isLt
  by_cases hv0 : v.1 = 0
  · simp only [hv0, ↓reduceIte]
    have hset : {e : Fin (fanGraph k).m | (fanGraph k).graph.Inc e v} =
        {e : Fin (fanGraph k).m | e.1 < k} := by
      ext e; simp only [Set.mem_ofPred_eq, Multigraph.inc_iff]
      change (⟨v.1, hvLt⟩ : Fin (k + 1)) ∈ fanEnds k ⟨e.1, e.isLt⟩ ↔ e.1 < k
      dsimp only [fanEnds]
      by_cases he : e.1 < k
      · simp only [he, ↓reduceDIte, Sym2.mem_iff, iff_true]; left; exact Fin.ext hv0
      · simp only [he, ↓reduceDIte, Sym2.mem_iff, iff_false]; push Not
        exact ⟨fun h ↦ by have := congrArg Fin.val h; dsimp only at this; omega,
               fun h ↦ by have := congrArg Fin.val h; dsimp only at this; omega⟩
    rw [hset]
    have himg : {e : Fin (fanGraph k).m | e.1 < k} =
        (fun i : Fin k ↦ (⟨i.1, by omega⟩ : Fin (fanGraph k).m)) '' Set.univ := by
      ext e; simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_univ, true_and]
      exact ⟨fun h ↦ ⟨⟨e.1, h⟩, Fin.ext rfl⟩, fun ⟨i, hi⟩ ↦ by rw [← hi]; exact i.isLt⟩
    rw [himg, Set.ncard_image_of_injective _ (fun _ _ h ↦ by
        have hv := congrArg Fin.val h; exact Fin.ext hv),
      Set.ncard_univ, Nat.card_fin]
  · simp only [hv0, ↓reduceIte]
    by_cases hv1 : v.1 = 1
    · have hor : v.1 = 1 ∨ v.1 = k := Or.inl hv1
      simp only [hor, ↓reduceIte]
      let e1 : Fin (fanGraph k).m := ⟨0, by omega⟩
      let e2 : Fin (fanGraph k).m := ⟨k, by omega⟩
      have hne : e1 ≠ e2 := fun h ↦ by
        have hv := congrArg Fin.val h; dsimp only [e1, e2] at hv; omega
      have hset : {e : Fin (fanGraph k).m | (fanGraph k).graph.Inc e v} = {e1, e2} := by
        ext e; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
          Multigraph.inc_iff]
        change (⟨v.1, hvLt⟩ : Fin (k + 1)) ∈ fanEnds k ⟨e.1, e.isLt⟩ ↔ e = e1 ∨ e = e2
        dsimp only [fanEnds, e1, e2]
        by_cases he : e.1 < k
        · simp only [he, ↓reduceDIte, Sym2.mem_iff]
          constructor
          · rintro (h | h)
            · have := congrArg Fin.val h; dsimp only at this; omega
            · left; have := congrArg Fin.val h; dsimp only at this
              exact Fin.ext (by dsimp only; omega)
          · rintro (rfl | h)
            · right; exact Fin.ext (by dsimp only; omega)
            · exfalso; have := congrArg Fin.val h; dsimp only at this; omega
        · simp only [he, ↓reduceDIte, Sym2.mem_iff]
          constructor
          · rintro (h | h)
            · right; have := congrArg Fin.val h; dsimp only at this
              exact Fin.ext (by dsimp only; omega)
            · have := congrArg Fin.val h; dsimp only at this; omega
          · rintro (h | rfl)
            · exfalso; have := congrArg Fin.val h; dsimp only at this; omega
            · left; exact Fin.ext (by dsimp only; omega)
      rw [hset, Set.ncard_pair hne]
    · by_cases hvk : v.1 = k
      · have hor : v.1 = 1 ∨ v.1 = k := Or.inr hvk
        simp only [hor, ↓reduceIte]
        let e1 : Fin (fanGraph k).m := ⟨k - 1, by omega⟩
        let e2 : Fin (fanGraph k).m := ⟨k + (k - 2), by omega⟩
        have hne : e1 ≠ e2 := fun h ↦ by
          have hv := congrArg Fin.val h; dsimp only [e1, e2] at hv; omega
        have hset : {e : Fin (fanGraph k).m | (fanGraph k).graph.Inc e v} = {e1, e2} := by
          ext e; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
            Multigraph.inc_iff]
          change (⟨v.1, hvLt⟩ : Fin (k + 1)) ∈ fanEnds k ⟨e.1, e.isLt⟩ ↔ e = e1 ∨ e = e2
          dsimp only [fanEnds, e1, e2]
          have heLt : e.1 < k + (k - 1) := e.isLt
          by_cases he : e.1 < k
          · simp only [he, ↓reduceDIte, Sym2.mem_iff]
            constructor
            · rintro (h | h)
              · have := congrArg Fin.val h; dsimp only at this; omega
              · left; have := congrArg Fin.val h; dsimp only at this
                exact Fin.ext (by dsimp only; omega)
            · rintro (rfl | h)
              · right; exact Fin.ext (by dsimp only; omega)
              · exfalso; have := congrArg Fin.val h; dsimp only at this; omega
          · simp only [he, ↓reduceDIte, Sym2.mem_iff]
            constructor
            · rintro (h | h)
              · have := congrArg Fin.val h; dsimp only at this; omega
              · right; have := congrArg Fin.val h; dsimp only at this
                exact Fin.ext (by dsimp only; omega)
            · rintro (h | rfl)
              · exfalso; have := congrArg Fin.val h; dsimp only at this; omega
              · right; exact Fin.ext (by dsimp only; omega)
        rw [hset, Set.ncard_pair hne]
      · have hor : ¬ (v.1 = 1 ∨ v.1 = k) := fun h ↦ h.elim hv1 hvk
        simp only [hor, ↓reduceIte]
        let e1 : Fin (fanGraph k).m := ⟨v.1 - 1, by omega⟩
        let e2 : Fin (fanGraph k).m := ⟨k + (v.1 - 2), by omega⟩
        let e3 : Fin (fanGraph k).m := ⟨k + (v.1 - 1), by omega⟩
        have h12 : e1 ≠ e2 := fun h ↦ by
          have := congrArg Fin.val h; dsimp only [e1, e2] at this; omega
        have h13 : e1 ≠ e3 := fun h ↦ by
          have := congrArg Fin.val h; dsimp only [e1, e3] at this; omega
        have h23 : e2 ≠ e3 := fun h ↦ by
          have := congrArg Fin.val h; dsimp only [e2, e3] at this; omega
        have hset : {e : Fin (fanGraph k).m | (fanGraph k).graph.Inc e v} = {e1, e2, e3} := by
          ext e; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
            Multigraph.inc_iff]
          change (⟨v.1, hvLt⟩ : Fin (k + 1)) ∈ fanEnds k ⟨e.1, e.isLt⟩ ↔
            e = e1 ∨ e = e2 ∨ e = e3
          dsimp only [fanEnds, e1, e2, e3]
          by_cases he : e.1 < k
          · simp only [he, ↓reduceDIte, Sym2.mem_iff]
            constructor
            · rintro (h | h)
              · have := congrArg Fin.val h; dsimp only at this; omega
              · left; have := congrArg Fin.val h; dsimp only at this
                exact Fin.ext (by dsimp only; omega)
            · rintro (rfl | h | h)
              · right; exact Fin.ext (by dsimp only; omega)
              · exfalso; have := congrArg Fin.val h; dsimp only at this; omega
              · exfalso; have := congrArg Fin.val h; dsimp only at this; omega
          · simp only [he, ↓reduceDIte, Sym2.mem_iff]
            constructor
            · rintro (h | h)
              · right; right; have := congrArg Fin.val h; dsimp only at this
                exact Fin.ext (by dsimp only; omega)
              · right; left; have := congrArg Fin.val h; dsimp only at this
                exact Fin.ext (by dsimp only; omega)
            · rintro (h | rfl | rfl)
              · exfalso; have := congrArg Fin.val h; dsimp only at this; omega
              · right; exact Fin.ext (by dsimp only; omega)
              · left; exact Fin.ext (by dsimp only; omega)
        rw [hset, Set.ncard_insert_of_notMem (by simp [h12, h13]), Set.ncard_pair h23]

/-- For `k ≥ 4`, `tildeFan k = tildeFanLiteral k`. -/
theorem tildeFan_eq_tildeFanLiteral {k : ℕ} (hk : 4 ≤ k) :
    tildeFan k = tildeFanLiteral k := by
  classical
  have hn : (fanGraph k).n = k + 1 := rfl
  have hm : (fanGraph k).m = k + (k - 1) := rfl
  dsimp only [tildeFan, tildeFanLiteral]
  congr 1
  ext e
  simp only [fanInteriorPathEdges, Finset.mem_filter, Finset.mem_univ, true_and]
  have heLt : e.1 < k + (k - 1) := e.isLt
  constructor
  · rintro ⟨h1, h2⟩ v hv
    rw [(isSimpleMultigraph_fanGraph k).vdeg_eq_edeg v, edeg_fanGraph (by omega)]
    have hv' : (⟨v.1, v.isLt⟩ : Fin (k + 1)) ∈ fanEnds k ⟨e.1, heLt⟩ := hv
    dsimp only [fanEnds] at hv'
    have hnot : ¬ e.1 < k := by omega
    simp only [hnot, ↓reduceDIte, Sym2.mem_iff] at hv'
    rcases hv' with hv' | hv' <;>
      (have hvval := congrArg Fin.val hv'; dsimp only at hvval; split_ifs <;> omega)
  · intro hall
    by_cases hlt : e.1 < k
    · exfalso
      have hmem0 : (⟨0, by omega⟩ : Fin (fanGraph k).n) ∈ (fanGraph k).graph.ends e := by
        change (⟨0, by omega⟩ : Fin (k + 1)) ∈ fanEnds k ⟨e.1, heLt⟩
        dsimp only [fanEnds]; simp only [hlt, ↓reduceDIte, Sym2.mem_iff]; left; trivial
      have h0 := hall ⟨0, by omega⟩ hmem0
      rw [(isSimpleMultigraph_fanGraph k).vdeg_eq_edeg, edeg_fanGraph (by omega)] at h0
      dsimp only at h0; simp only [↓reduceIte] at h0; omega
    · have hmem1 : (⟨e.1 - k + 1, by omega⟩ : Fin (fanGraph k).n) ∈
          (fanGraph k).graph.ends e := by
        change (⟨e.1 - k + 1, by omega⟩ : Fin (k + 1)) ∈ fanEnds k ⟨e.1, heLt⟩
        dsimp only [fanEnds]; simp only [hlt, ↓reduceDIte, Sym2.mem_iff]; left; trivial
      have hmem2 : (⟨e.1 - k + 2, by omega⟩ : Fin (fanGraph k).n) ∈
          (fanGraph k).graph.ends e := by
        change (⟨e.1 - k + 2, by omega⟩ : Fin (k + 1)) ∈ fanEnds k ⟨e.1, heLt⟩
        dsimp only [fanEnds]; simp only [hlt, ↓reduceDIte, Sym2.mem_iff]; right; trivial
      have h1 := hall ⟨e.1 - k + 1, by omega⟩ hmem1
      have h2 := hall ⟨e.1 - k + 2, by omega⟩ hmem2
      rw [(isSimpleMultigraph_fanGraph k).vdeg_eq_edeg, edeg_fanGraph (by omega)] at h1 h2
      dsimp only at h1 h2
      split_ifs at h1 <;> split_ifs at h2 <;> omega

/-- `fanGraph k` has treewidth at most `2` for `k ≥ 2`. -/
theorem treewidth_fanGraph_le_two {k : ℕ} (hk : 2 ≤ k) :
    (fanGraph k).graph.toSimpleGraph.treewidth ≤ 2 := by
  have hn : (fanGraph k).n = k + 1 := rfl
  have hm_fan : (fanGraph k).m = k + (k - 1) := rfl
  let m := k - 2
  have hm_eq : m + 1 = k - 1 := by omega
  let T : SimpleGraph (Fin (m + 1)) := SimpleGraph.pathGraph (m + 1)
  let X : Fin (m + 1) → Set (Fin (fanGraph k).n) := fun t ↦
    {⟨0, by omega⟩, ⟨t.1 + 1, by omega⟩, ⟨t.1 + 2, by omega⟩}
  have hT_tree : T.IsTree :=
    ⟨SimpleGraph.connected_pathGraph_add_one m,
      fun _ c hc ↦ SimpleGraph.isAcyclic_pathGraph (m + 1) c hc⟩
  have hTD : (fanGraph k).graph.toSimpleGraph.IsTreeDecomposition T X := by
    rw [SimpleGraph.isTreeDecomposition_iff]
    refine ⟨hT_tree, ?_, ?_, ?_⟩
    · ext v; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      by_cases hv0 : v.1 = 0
      · exact ⟨⟨0, by omega⟩, Or.inl (Fin.ext hv0)⟩
      · by_cases hvk : v.1 < k
        · refine ⟨⟨v.1 - 1, by omega⟩, Or.inr (Or.inl (Fin.ext (by dsimp only; omega)))⟩
        · refine ⟨⟨k - 2, by omega⟩, Or.inr (Or.inr (Fin.ext (by
            have := v.isLt; dsimp only; omega)))⟩
    · intro u v huv
      rw [Multigraph.toSimpleGraph_adj, Multigraph.adj_iff] at huv
      rcases huv with ⟨huv_ne, e, he⟩
      clear huv_ne
      have he' : fanEnds k ⟨e.1, e.isLt⟩ =
          s((⟨u.1, u.isLt⟩ : Fin (k + 1)), (⟨v.1, v.isLt⟩ : Fin (k + 1))) := he
      dsimp only [fanEnds] at he'
      have heLt : e.1 < k + (k - 1) := e.isLt
      by_cases hlt : e.1 < k
      · simp only [hlt, ↓reduceDIte, Sym2.eq_iff] at he'
        let t : Fin (m + 1) := if h : e.1 < m + 1 then ⟨e.1, h⟩ else ⟨m, by omega⟩
        refine ⟨t, ?_⟩
        have hmem_e : (⟨e.1 + 1, by omega⟩ : Fin (fanGraph k).n) ∈ X t := by
          dsimp only [X, t]
          by_cases h : e.1 < m + 1
          · simp only [h, ↓reduceDIte, Set.mem_insert_iff, Set.mem_singleton_iff]
            exact Or.inr (Or.inl trivial)
          · simp only [h, ↓reduceDIte, Set.mem_insert_iff, Set.mem_singleton_iff]
            exact Or.inr (Or.inr (Fin.ext (by dsimp only; omega)))
        have hmem_0 : (⟨0, by omega⟩ : Fin (fanGraph k).n) ∈ X t := Or.inl rfl
        rcases he' with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have hu_eq : u = ⟨0, by omega⟩ := Fin.ext (congrArg Fin.val h1).symm
          have hv_eq : v = ⟨e.1 + 1, by omega⟩ := Fin.ext (congrArg Fin.val h2).symm
          rw [hu_eq, hv_eq]; exact ⟨hmem_0, hmem_e⟩
        · have hv_eq : v = ⟨0, by omega⟩ := Fin.ext (congrArg Fin.val h1).symm
          have hu_eq : u = ⟨e.1 + 1, by omega⟩ := Fin.ext (congrArg Fin.val h2).symm
          rw [hu_eq, hv_eq]; exact ⟨hmem_e, hmem_0⟩
      · simp only [hlt, ↓reduceDIte, Sym2.eq_iff] at he'
        refine ⟨⟨e.1 - k, by omega⟩, ?_⟩
        rcases he' with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have hu_eq : u = ⟨e.1 - k + 1, by omega⟩ := Fin.ext (congrArg Fin.val h1).symm
          have hv_eq : v = ⟨e.1 - k + 2, by omega⟩ := Fin.ext (congrArg Fin.val h2).symm
          rw [hu_eq, hv_eq]
          exact ⟨Or.inr (Or.inl (Fin.ext rfl)), Or.inr (Or.inr (Fin.ext rfl))⟩
        · have hv_eq : v = ⟨e.1 - k + 1, by omega⟩ := Fin.ext (congrArg Fin.val h1).symm
          have hu_eq : u = ⟨e.1 - k + 2, by omega⟩ := Fin.ext (congrArg Fin.val h2).symm
          rw [hu_eq, hv_eq]
          exact ⟨Or.inr (Or.inr (Fin.ext rfl)), Or.inr (Or.inl (Fin.ext rfl))⟩
    · intro v
      have hvLt : v.1 < k + 1 := v.isLt
      by_cases hv0 : v.1 = 0
      · intro a b
        have hall : ∀ t : Fin (m + 1), v ∈ X t := fun t ↦ Or.inl (Fin.ext hv0)
        let emb : T →g T.induce {t | v ∈ X t} := ⟨fun t ↦ ⟨t, hall t⟩, fun h ↦ h⟩
        exact (hT_tree.connected a.1 b.1).map emb
      · intro a b
        have hmem : ∀ t : Fin (m + 1), v ∈ X t → t.1 + 1 = v.1 ∨ t.1 + 2 = v.1 := fun t ht ↦ by
          dsimp only [X] at ht
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
          rcases ht with h1 | h2 | h3
          · exfalso; exact hv0 (congrArg Fin.val h1)
          · left; exact (congrArg Fin.val h2).symm
          · right; exact (congrArg Fin.val h3).symm
        rcases hmem a.1 a.2 with ha | ha <;> rcases hmem b.1 b.2 with hb | hb
        · have hab : a = b := Subtype.ext (Fin.ext (by omega)); rw [hab]
        · exact (show (T.induce {t | v ∈ X t}).Adj a b from by
            change (SimpleGraph.pathGraph (m + 1)).Adj a.1 b.1
            rw [SimpleGraph.pathGraph_adj]; right; omega).reachable
        · exact (show (T.induce {t | v ∈ X t}).Adj a b from by
            change (SimpleGraph.pathGraph (m + 1)).Adj a.1 b.1
            rw [SimpleGraph.pathGraph_adj]; left; omega).reachable
        · have hab : a = b := Subtype.ext (Fin.ext (by omega)); rw [hab]
  refine SimpleGraph.treewidth_le_iff.mpr (SimpleGraph.hasTreewidthLe_iff.mpr
    ⟨m + 1, T, X, SimpleGraph.isTreeDecompositionOfWidthLe_iff.mpr
      ⟨hTD, fun t ↦ ⟨Set.toFinite _, ?_⟩⟩⟩)
  dsimp only [X]
  refine (Set.ncard_insert_le _ _).trans ?_
  have h2 := (Set.ncard_insert_le (⟨t.1 + 1, by omega⟩ : Fin (fanGraph k).n)
    {⟨t.1 + 2, by omega⟩}).trans (by rw [Set.ncard_singleton])
  omega

/-- `tildeFan k` and `dotFan k` both have treewidth at most `2` for `k ≥ 2`. -/
theorem treewidth_tildeFan_le_two {k : ℕ} (hk : 2 ≤ k) :
    (tildeFan k).graph.toSimpleGraph.treewidth ≤ 2 :=
  treewidth_subdivideEdges_le (fanGraph k) _ le_rfl (treewidth_fanGraph_le_two hk)

/-- `dotFan k` has treewidth at most `2` for `k ≥ 2`. -/
theorem treewidth_dotFan_le_two {k : ℕ} (hk : 2 ≤ k) :
    (dotFan k).graph.toSimpleGraph.treewidth ≤ 2 :=
  treewidth_subdivideEdges_le (fanGraph k) _ le_rfl (treewidth_fanGraph_le_two hk)

/-- `fanGraph k` is biconnected and every edge lies in a triangle (hence nonbridge) for `k ≥ 2`. -/
theorem biconnected_fanGraph {k : ℕ} (hk : 2 ≤ k) :
    (fanGraph k).graph.toSimpleGraph.Connected ∧
      (∀ v : Fin (fanGraph k).n, ¬ (fanGraph k).graph.toSimpleGraph.IsCutVertex v) ∧
      ∀ e : Fin (fanGraph k).m,
        ∃ w : (fanGraph k).graph.toSimpleGraph.Walk (edgeEndA (fanGraph k) e)
          (edgeEndB (fanGraph k) e),
          s(edgeEndA (fanGraph k) e, edgeEndB (fanGraph k) e) ∉ w.edges := by
  have hn : (fanGraph k).n = k + 1 := rfl
  have hm : (fanGraph k).m = k + (k - 1) := rfl
  let G := (fanGraph k).graph.toSimpleGraph
  have hspoke : ∀ j : ℕ, (hj : j < k) → G.Adj ⟨0, by omega⟩ ⟨j + 1, by omega⟩ := fun j hj ↦
    (Multigraph.toSimpleGraph_adj _).mpr (((fanGraph k).graph.adj_iff).mpr
      ⟨fun h ↦ by have := congrArg Fin.val h; dsimp only at this; omega, ⟨j, by omega⟩, by
        change fanEnds k ⟨j, by omega⟩ = s(⟨0, by omega⟩, ⟨j + 1, by omega⟩)
        dsimp only [fanEnds]; simp only [hj, ↓reduceDIte]⟩)
  have hpath : ∀ j : ℕ, (hj : j + 1 < k) → G.Adj ⟨j + 1, by omega⟩ ⟨j + 2, by omega⟩ := fun j hj ↦
    (Multigraph.toSimpleGraph_adj _).mpr (((fanGraph k).graph.adj_iff).mpr
      ⟨fun h ↦ by have := congrArg Fin.val h; dsimp only at this; omega, ⟨k + j, by omega⟩, by
        change fanEnds k ⟨k + j, by omega⟩ = s(⟨j + 1, by omega⟩, ⟨j + 2, by omega⟩)
        dsimp only [fanEnds]
        have hnot : ¬ k + j < k := by omega
        simp only [hnot, ↓reduceDIte]
        exact congrArg₂ (fun x y ↦ s(x, y))
          (Fin.ext (by dsimp only; omega)) (Fin.ext (by dsimp only; omega))⟩)
  have hconn : G.Connected := by
    refine (connected_iff_exists_forall_reachable _).mpr ⟨⟨0, by omega⟩, fun v ↦ ?_⟩
    by_cases hv : v.1 = 0
    · rw [show v = ⟨0, by omega⟩ from Fin.ext hv]
    · have hvLt : v.1 < k + 1 := v.isLt
      have h1 := (hspoke (v.1 - 1) (by omega)).reachable
      rwa [show (⟨v.1 - 1 + 1, by omega⟩ : Fin (fanGraph k).n) = v from
        Fin.ext (by dsimp only; omega)] at h1
  have hpath_reach : ∀ (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ k),
      ∃ p : G.Walk ⟨a, by omega⟩ ⟨b, by omega⟩,
        (⟨0, by omega⟩ : Fin (fanGraph k).n) ∉ p.support := by
    intro a b ha hab hb
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    induction d with
    | zero =>
      refine ⟨Walk.nil, fun hmem ↦ ?_⟩
      simp only [Walk.support_nil, List.mem_singleton] at hmem
      have hv := congrArg Fin.val hmem; dsimp only at hv; omega
    | succ d ih =>
      obtain ⟨p, hp⟩ := ih (by omega) (by omega)
      have hadj : G.Adj ⟨a + d, by omega⟩ ⟨a + d + 1, by omega⟩ := by
        have h1 := hpath (a + d - 1) (by omega)
        convert h1 using 1 <;> exact Fin.ext (by dsimp only; omega)
      refine ⟨p.append (Walk.cons hadj Walk.nil), fun hmem ↦ ?_⟩
      rcases (Walk.mem_support_append_iff _ _).mp hmem with h1 | h2
      · exact hp h1
      · simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
          or_false] at h2
        rcases h2 with h | h <;> (have := congrArg Fin.val h; dsimp only at this; omega)
  have hcut : ∀ v : Fin (fanGraph k).n, ¬ G.IsCutVertex v := by
    intro v hv
    rw [SimpleGraph.isCutVertex_iff_exists_forall_walk_mem_support] at hv
    rcases hv with ⟨x, y, hxv, hyv, _, hsep⟩
    by_cases hv0 : v.1 = 0
    · have hv_eq : v = ⟨0, by omega⟩ := Fin.ext hv0
      rw [hv_eq] at hxv hyv hsep
      have hx1 : 1 ≤ x.1 := by have : x.1 ≠ 0 := fun h ↦ hxv (Fin.ext h); omega
      have hy1 : 1 ≤ y.1 := by have : y.1 ≠ 0 := fun h ↦ hyv (Fin.ext h); omega
      have hxLt : x.1 < k + 1 := x.isLt; have hyLt : y.1 < k + 1 := y.isLt
      by_cases hxy : x.1 ≤ y.1
      · obtain ⟨p, hp⟩ := hpath_reach x.1 y.1 hx1 hxy (by omega)
        exact hp (hsep p)
      · obtain ⟨p, hp⟩ := hpath_reach y.1 x.1 hy1 (by omega) (by omega)
        have hm := hsep p.reverse
        rw [Walk.support_reverse, List.mem_reverse] at hm
        exact hp hm
    · -- `v ≠ 0`: walk `x → 0 → y` avoids `v`!
      have hto0 : ∀ z : Fin (fanGraph k).n, z ≠ v →
          ∃ p : G.Walk z ⟨0, by omega⟩, v ∉ p.support := by
        intro z hzv
        by_cases hz0 : z.1 = 0
        · rw [show z = ⟨0, by omega⟩ from Fin.ext hz0]
          refine ⟨Walk.nil, fun hmem ↦ ?_⟩
          simp only [Walk.support_nil, List.mem_singleton] at hmem
          exact hzv (Fin.ext (by rw [hz0]; exact (congrArg Fin.val hmem).symm))
        · have hzLt : z.1 < k + 1 := z.isLt
          have hadj : G.Adj z ⟨0, by omega⟩ := by
            have h1 := (hspoke (z.1 - 1) (by omega)).symm
            rwa [show (⟨z.1 - 1 + 1, by omega⟩ : Fin (fanGraph k).n) = z from
              Fin.ext (by dsimp only; omega)] at h1
          refine ⟨Walk.cons hadj Walk.nil, ?_⟩
          simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
            or_false]
          rintro (rfl | h)
          · exact hzv rfl
          · exact hv0 (congrArg Fin.val h)
      obtain ⟨px, hpx⟩ := hto0 x hxv
      obtain ⟨py, hpy⟩ := hto0 y hyv
      have hmem := hsep (px.append py.reverse)
      rcases (Walk.mem_support_append_iff _ _).mp hmem with h1 | h2
      · exact hpx h1
      · rw [Walk.support_reverse, List.mem_reverse] at h2; exact hpy h2
  refine ⟨hconn, hcut, fun e ↦ ?_⟩
  -- Every edge `e` of `fanGraph k` lies in a 3-cycle, giving a length-2 walk between its ends!
  have htri : ∀ (a b c : Fin (fanGraph k).n), G.Adj a c → G.Adj c b → a ≠ b → c ≠ a → c ≠ b →
      ∃ w : G.Walk a b, s(a, b) ∉ w.edges := by
    intro a b c hac hcb _ hca hcb_ne
    refine ⟨Walk.cons hac (Walk.cons hcb Walk.nil), ?_⟩
    simp only [Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false]
    rintro (h1 | h2)
    · rcases Sym2.eq_iff.mp h1 with ⟨_, h⟩ | ⟨h, _⟩
      · exact hcb_ne h.symm
      · exact hca h.symm
    · rcases Sym2.eq_iff.mp h2 with ⟨h, _⟩ | ⟨_, h⟩
      · exact hca h.symm
      · exact hcb_ne h.symm
  have hlink := edgeEnd_isLink (fanGraph k) e
  have heLt : e.1 < k + (k - 1) := e.isLt
  have hend : fanEnds k ⟨e.1, heLt⟩ =
      s((⟨(edgeEndA (fanGraph k) e).1, (edgeEndA (fanGraph k) e).isLt⟩ : Fin (k + 1)),
        (⟨(edgeEndB (fanGraph k) e).1, (edgeEndB (fanGraph k) e).isLt⟩ : Fin (k + 1))) :=
    hlink.ends_eq
  dsimp only [fanEnds] at hend
  by_cases hlt : e.1 < k
  · simp only [hlt, ↓reduceDIte] at hend
    -- Spoke `(0, e + 1)`: third vertex is `e + 2` (if `e + 1 < k`) or `e` (if `e + 1 = k`).
    by_cases hlast : e.1 + 1 < k
    · let c : Fin (fanGraph k).n := ⟨e.1 + 2, by omega⟩
      have h0c : G.Adj ⟨0, by omega⟩ c := hspoke (e.1 + 1) hlast
      have hec : G.Adj ⟨e.1 + 1, by omega⟩ c := hpath e.1 hlast
      rcases Sym2.eq_iff.mp hend with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · have ha' : edgeEndA (fanGraph k) e = ⟨0, by omega⟩ := Fin.ext (congrArg Fin.val ha).symm
        have hb' : edgeEndB (fanGraph k) e = ⟨e.1 + 1, by omega⟩ :=
          Fin.ext (congrArg Fin.val hb).symm
        rw [ha', hb']
        exact htri _ _ c h0c hec.symm
          (by intro h; have := congrArg Fin.val h; dsimp only at this; omega)
          (by intro h; have := congrArg Fin.val h; dsimp only [c] at this; omega)
          (by intro h; have := congrArg Fin.val h; dsimp only [c] at this; omega)
      · have hb' : edgeEndB (fanGraph k) e = ⟨0, by omega⟩ := Fin.ext (congrArg Fin.val ha).symm
        have ha' : edgeEndA (fanGraph k) e = ⟨e.1 + 1, by omega⟩ :=
          Fin.ext (congrArg Fin.val hb).symm
        rw [ha', hb']
        exact htri _ _ c hec h0c.symm
          (by intro h; have := congrArg Fin.val h; dsimp only at this; omega)
          (by intro h; have := congrArg Fin.val h; dsimp only [c] at this; omega)
          (by intro h; have := congrArg Fin.val h; dsimp only [c] at this; omega)
    · let c : Fin (fanGraph k).n := ⟨e.1, by omega⟩
      have h0c : G.Adj ⟨0, by omega⟩ c := by
        have h1 := hspoke (e.1 - 1) (by omega)
        rwa [show (⟨e.1 - 1 + 1, by omega⟩ : Fin (fanGraph k).n) = c from
          Fin.ext (by dsimp only [c]; omega)] at h1
      have hec : G.Adj c ⟨e.1 + 1, by omega⟩ := by
        have h1 := hpath (e.1 - 1) (by omega)
        have hc1 : (⟨e.1 - 1 + 1, by omega⟩ : Fin (fanGraph k).n) = c :=
          Fin.ext (by dsimp only [c]; omega)
        have hc2 : (⟨e.1 - 1 + 2, by omega⟩ : Fin (fanGraph k).n) = ⟨e.1 + 1, by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        rwa [hc1, hc2] at h1
      rcases Sym2.eq_iff.mp hend with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · have ha' : edgeEndA (fanGraph k) e = ⟨0, by omega⟩ := Fin.ext (congrArg Fin.val ha).symm
        have hb' : edgeEndB (fanGraph k) e = ⟨e.1 + 1, by omega⟩ :=
          Fin.ext (congrArg Fin.val hb).symm
        rw [ha', hb']
        exact htri _ _ c h0c hec (by intro h; have := congrArg Fin.val h; dsimp only at this; omega)
          (by intro h; have := congrArg Fin.val h; dsimp only [c] at this; omega)
          (by intro h; have := congrArg Fin.val h; dsimp only [c] at this; omega)
      · have hb' : edgeEndB (fanGraph k) e = ⟨0, by omega⟩ := Fin.ext (congrArg Fin.val ha).symm
        have ha' : edgeEndA (fanGraph k) e = ⟨e.1 + 1, by omega⟩ :=
          Fin.ext (congrArg Fin.val hb).symm
        rw [ha', hb']
        exact htri _ _ c hec.symm h0c.symm
          (by intro h; have := congrArg Fin.val h; dsimp only at this; omega)
          (by intro h; have := congrArg Fin.val h; dsimp only [c] at this; omega)
          (by intro h; have := congrArg Fin.val h; dsimp only [c] at this; omega)
  · simp only [hlt, ↓reduceDIte] at hend
    -- Path edge `(e - k + 1, e - k + 2)`: third vertex is `0`!
    let c : Fin (fanGraph k).n := ⟨0, by omega⟩
    have hca : G.Adj ⟨e.1 - k + 1, by omega⟩ c := (hspoke (e.1 - k) (by omega)).symm
    have hcb : G.Adj c ⟨e.1 - k + 2, by omega⟩ := hspoke (e.1 - k + 1) (by omega)
    rcases Sym2.eq_iff.mp hend with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · have ha' : edgeEndA (fanGraph k) e = ⟨e.1 - k + 1, by omega⟩ :=
        Fin.ext (congrArg Fin.val ha).symm
      have hb' : edgeEndB (fanGraph k) e = ⟨e.1 - k + 2, by omega⟩ :=
        Fin.ext (congrArg Fin.val hb).symm
      rw [ha', hb']
      exact htri _ _ c hca hcb (by intro h; have := congrArg Fin.val h; dsimp only at this; omega)
        (by intro h; have := congrArg Fin.val h; dsimp only [c] at this; omega)
        (by intro h; have := congrArg Fin.val h; dsimp only [c] at this; omega)
    · have hb' : edgeEndB (fanGraph k) e = ⟨e.1 - k + 1, by omega⟩ :=
        Fin.ext (congrArg Fin.val ha).symm
      have ha' : edgeEndA (fanGraph k) e = ⟨e.1 - k + 2, by omega⟩ :=
        Fin.ext (congrArg Fin.val hb).symm
      rw [ha', hb']
      exact htri _ _ c hcb.symm hca.symm
        (by intro h; have := congrArg Fin.val h; dsimp only at this; omega)
        (by intro h; have := congrArg Fin.val h; dsimp only [c] at this; omega)
        (by intro h; have := congrArg Fin.val h; dsimp only [c] at this; omega)

/-- `tildeFan k` is biconnected for `k ≥ 2`. -/
theorem biconnected_tildeFan {k : ℕ} (hk : 2 ≤ k) :
    (tildeFan k).graph.toSimpleGraph.Connected ∧
      ∀ v : Fin (tildeFan k).n, ¬ (tildeFan k).graph.toSimpleGraph.IsCutVertex v := by
  obtain ⟨hconn, hcut, hnb⟩ := biconnected_fanGraph hk
  exact biconnected_subdivideEdges (fanInteriorPathEdges k) hconn hcut fun e _ ↦ by
    obtain ⟨w, hw⟩ := hnb e
    exact ⟨w, fun f hf _ ↦ hf ▸ hw⟩

/-- `dotFan k` is biconnected for `k ≥ 2`. -/
theorem biconnected_dotFan {k : ℕ} (hk : 2 ≤ k) :
    (dotFan k).graph.toSimpleGraph.Connected ∧
      ∀ v : Fin (dotFan k).n, ¬ (dotFan k).graph.toSimpleGraph.IsCutVertex v := by
  obtain ⟨hconn, hcut, hnb⟩ := biconnected_fanGraph hk
  exact biconnected_subdivideEdges _ hconn hcut fun e _ ↦ by
    obtain ⟨w, hw⟩ := hnb e
    exact ⟨w, fun f hf _ ↦ hf ▸ hw⟩

/-- Canonical subgraph embedding `φ_k ↪ φ_{k+1}` dropping extreme path vertex `v_k`. -/
def fanGraphSubHom (k : ℕ) : Multigraph.Hom (fanGraph k).graph (fanGraph (k + 1)).graph where
  toVertex v := ⟨v.1, by have : v.1 < k + 1 := v.isLt; exact Nat.lt_succ_of_lt this⟩
  toEdge e :=
    if e.1 < k then
      ⟨e.1, by have : e.1 < k + (k - 1) := e.isLt; change e.1 < k + 1 + (k + 1 - 1); omega⟩
    else
      ⟨e.1 + 1, by have : e.1 < k + (k - 1) := e.isLt; change e.1 + 1 < k + 1 + (k + 1 - 1); omega⟩
  map_ends e := by
    change fanEnds (k + 1) _ = Sym2.map (fun v : Fin (k + 1) ↦ (⟨v.1, by omega⟩ : Fin (k + 2)))
      (fanEnds k ⟨e.1, e.isLt⟩)
    dsimp only [fanEnds]
    by_cases h : e.1 < k
    · have h' : e.1 < k + 1 := by omega
      simp only [h, h', ↓reduceIte, ↓reduceDIte, Sym2.map_mk]
    · have h' : ¬ e.1 + 1 < k + 1 := by omega
      simp only [h, h', ↓reduceIte, ↓reduceDIte, Sym2.map_mk]
      exact congrArg₂ (fun x y ↦ s(x, y))
        (Fin.ext (by dsimp only; omega)) (Fin.ext (by dsimp only; omega))

lemma fanGraphSubHom_inj (k : ℕ) :
    Function.Injective (fanGraphSubHom k).toVertex ∧
      Function.Injective (fanGraphSubHom k).toEdge := by
  refine ⟨fun a b h ↦ by have hv := congrArg Fin.val h; exact Fin.ext hv, fun a b h ↦ ?_⟩
  have hv := congrArg Fin.val h; dsimp only [fanGraphSubHom] at hv
  by_cases ha : a.1 < k <;> by_cases hb : b.1 < k <;>
    simp only [ha, hb, ↓reduceIte] at hv <;> exact Fin.ext (by omega)

/-- Edge-index formula for `fanGraphSubHom k`. -/
lemma fanGraphSubHom_toEdge_val (k : ℕ) (e : Fin (fanGraph k).m) :
    ((fanGraphSubHom k).toEdge e).1 = if e.1 < k then e.1 else e.1 + 1 := by
  dsimp only [fanGraphSubHom]
  split_ifs <;> rfl

end FanFamily

end Papers.arxiv_2112_07524
