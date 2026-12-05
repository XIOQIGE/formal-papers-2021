/-
Copyright (c) 2026 Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruoxu Cen, Jason Li, Danupon Nanongkai,
   Debmalya Panigrahi, Thatchaphol Saranurak, "Minimum Cuts in Directed Graphs via $\sqrt{n}$
   Max-Flows", arXiv:2104.07898, https://arxiv.org/abs/2104.07898. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.MaxFlow.Basic
public import Papers.arxiv_2104_07898.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith

/-!
# Mincut Given a 1-Respecting Arborescence (Section 5, `alg:tree` & `thm:tree-alg`)

This module formalizes Section 5 (`main.tex:282-432`) of Cen, Li, Nanongkai, Panigrahi, and
Saranurak (`arXiv:2104.07898`), unconditionally under standard Lean axioms.

Given a weighted digraph `(V, w)`, a root `s`, and a spanning `s`-arborescence `T` that is
1-respected by a global minimum cut `S` with `s ∈ S`:

1. **Undirected tree & path preservation** (`main.tex:391-402`): `undirTree T` is a tree
   (`isTree_undirTree`), and any undirected path in `undirTree T` between two vertices in `V \ S`
   stays entirely inside `V \ S` (`lemma_tree_barS_path`).
2. **Stage I — Centroid decomposition** (`main.tex:299-322`): recursively removing tree centroids
   partitions `V` into layers `C_0 = {s}, C_1, ..., C_ℓ` with `ℓ ≤ Nat.log 2 |V| + 1` and subtree
   components `P_i` (`exists_subtree_centroid`, `centroidLayerP`, `centroidLayerC`). If
   `C_j ⊆ S` for all `j < i`, then `V \ S` lies inside a unique subtree `U ∈ P_i`
   (`lemma_tree_barS_inone`, `main.tex:355-358`).
3. **Stage II — Integrated auxiliary max-flow network `G_i`** (`main.tex:327-332, 360-364`):
   `auxNetwork` builds `G_i` on `Option V` (`some s` → `none`) with `O(m)` edges
   (`auxNetwork_edgeCount_le`). Any max flow `f*_i` on `G_i` simultaneously computes, for every
   `U ∈ P_i` with centroid `u`, the exact minimum cut value separating `V \ U` from `u`, attained
   by the residual-graph candidate `residualCandidateCut f*_i U u` (`lemma_tree_fi`).
4. **Algorithm `alg:tree` & Theorem `thm:tree-alg`** (`main.tex:288-292, 304-335`):
   `treeMinCutAlg` runs `ℓ ≤ Nat.log 2 |V| + 1` max-flow calls (parameterized by any
   `IsMaxFlowOracle`, canonically inhabited via `Network.exists_maxFlow_eq_minCut`) and outputs a
   valid `s`-cut achieving `minCut w` whenever `S` 1-respects `T` (`theorem_tree_alg`).

## Main definitions

* `Papers.arxiv_2104_07898.undirTree`: underlying undirected simple graph of an `s`-arborescence.
* `Papers.arxiv_2104_07898.centroidLayerP`, `centroidLayerC`, `centroidDepth`: Stage I centroid
  decomposition layers (`main.tex:314-322`).
* `Papers.arxiv_2104_07898.auxNetwork`, `residualCandidateCut`: Stage II auxiliary network `G_i`
  and residual-graph candidate cut (`main.tex:327-332`).
* `Papers.arxiv_2104_07898.IsMaxFlowOracle`, `canonicalMaxFlowOracle`, `treeMinCutAlg`:
  Algorithm `alg:tree` (`main.tex:304-335`).

## Main results

* `Papers.arxiv_2104_07898.lemma_tree_barS_path`: Lemma `lem:tree-barS-path` (`main.tex:391-402`).
* `Papers.arxiv_2104_07898.lemma_tree_barS_inone`: Lemma `lem:tree-barS-inone`
  (`main.tex:355-358`).
* `Papers.arxiv_2104_07898.lemma_tree_fi`: Lemma `lem:tree-fi` (`main.tex:360-364`).
* `Papers.arxiv_2104_07898.theorem_tree_alg`: Theorem `thm:tree-alg` (`main.tex:288-292`).
-/

public section

namespace Papers.arxiv_2104_07898

open Cslib.WeightedCut
open Cslib.Algorithms.Lean.MaxFlow

section UndirectedTreeAndBarSPath

/-- Underlying undirected simple graph of a digraph `T`. (`main.tex:392`) -/
@[expose] def undirTree {V : Type*} (T : Digraph V) : SimpleGraph V :=
  SimpleGraph.fromRel T.Adj

/-- The underlying undirected graph of any spanning `s`-arborescence is a tree. -/
theorem isTree_undirTree {V : Type*} {T : Digraph V} {s : V} (hT : IsSArborescence T s) :
    (undirTree T).IsTree := by
  have hB : T.IsBranching := Digraph.IsBranching.of_isOutArborescence hT
  have hacyc : (undirTree T).IsAcyclic := hB.toSimpleGraph_isAcyclic
  have hreach_from_s : ∀ v : V, (undirTree T).Reachable s v := by
    intro v
    have hrt : Relation.ReflTransGen T.Adj s v := (Digraph.isOutArborescence_iff.mp hT).2.2 v
    induction hrt with
    | refl => exact SimpleGraph.Reachable.refl s
    | @tail b c _ hbc ih =>
      have hne : b ≠ c := fun h => hB.loopless b (h ▸ hbc)
      exact ih.trans (SimpleGraph.Adj.reachable (show (undirTree T).Adj b c from ⟨hne, Or.inl hbc⟩))
  have hconn : (undirTree T).Connected :=
    @SimpleGraph.Connected.mk _ _ (fun u v => (hreach_from_s u).symm.trans (hreach_from_s v)) ⟨s⟩
  exact ⟨hconn, hacyc⟩

private theorem mem_support_append {V : Type*} {G : SimpleGraph V} {u v w : V}
    {p : G.Walk u v} {q : G.Walk v w} {z : V} :
    z ∈ (p.append q).support ↔ z ∈ p.support ∨ z ∈ q.support := by
  induction p with
  | nil =>
    simp only [SimpleGraph.Walk.nil_append, SimpleGraph.Walk.support_nil, List.mem_singleton]
    exact ⟨Or.inr, fun h => h.elim (fun hzu => hzu ▸ SimpleGraph.Walk.start_mem_support q) id⟩
  | @cons a b c hab rest ih =>
    simp only [SimpleGraph.Walk.cons_append, SimpleGraph.Walk.support_cons, List.mem_cons, ih]
    tauto

/-- **Lemma `lem:tree-barS-path` (`main.tex:391-402`)**:
If `T` is an `s`-arborescence, `S` is an `s`-cut that 1-respects `T`, and `x, y ∉ S`, then every
vertex on the unique undirected path from `x` to `y` in `undirTree T` lies outside `S`. -/
theorem lemma_tree_barS_path {V : Type*} [Fintype V] [DecidableEq V]
    {T : Digraph V} [DecidableRel T.Adj] {s : V} (hT : IsSArborescence T s)
    {S : Finset V} (hS : IsSCut s S) (h1 : KRespects T 1 S)
    {x y : V} (hx : x ∉ S) (hy : y ∉ S)
    (p : (undirTree T).Path x y) :
    ∀ v ∈ p.1.support, v ∉ S := by
  have htree : (undirTree T).IsTree := isTree_undirTree hT
  have hB : T.IsBranching := Digraph.IsBranching.of_isOutArborescence hT
  have hcard1 : (arborescenceCutEdges T S).card = 1 :=
    (oneRespects_iff_card_eq_one hT hS).mp h1
  obtain ⟨e₀, he₀⟩ := Finset.card_eq_one.mp hcard1
  have he₀_mem : e₀ ∈ arborescenceCutEdges T S := by rw [he₀]; exact Finset.mem_singleton_self e₀
  obtain ⟨hT_e₀, he₀_S, he₀_notS⟩ := mem_arborescenceCutEdges.mp he₀_mem
  have huniq : ∀ u v : V, T.Adj u v → u ∈ S → v ∉ S → (u, v) = e₀ := by
    intro u v huv huS hvS
    have hmem : (u, v) ∈ arborescenceCutEdges T S := mem_arborescenceCutEdges.mpr ⟨huv, huS, hvS⟩
    rw [he₀, Finset.mem_singleton] at hmem
    exact hmem
  -- Every vertex `v ∉ S` is reachable from `e₀.2` along directed arcs of `T` staying outside `S`
  have hreach_out : ∀ v : V, v ∉ S →
      ∃ w : (undirTree T).Walk e₀.2 v, ∀ z ∈ w.support, z ∉ S := by
    intro v hv
    have hrt : Relation.ReflTransGen T.Adj s v := (Digraph.isOutArborescence_iff.mp hT).2.2 v
    induction hrt with
    | refl => exact absurd (isSCut_iff.mp hS).1 hv
    | @tail a b _ hab ih =>
      by_cases haS : a ∈ S
      · have heq : (a, b) = e₀ := huniq a b hab haS hv
        have hb : b = e₀.2 := congrArg Prod.snd heq
        subst hb
        exact ⟨SimpleGraph.Walk.nil, fun z hz => by
          simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
          exact hz ▸ hv⟩
      · obtain ⟨w, hw⟩ := ih haS
        have hne : a ≠ b := fun h => hB.loopless a (h ▸ hab)
        have hadj : (undirTree T).Adj a b := ⟨hne, Or.inl hab⟩
        refine ⟨w.concat hadj, fun z hz => ?_⟩
        rw [SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton] at hz
        rcases hz with hz | rfl
        · exact hw z hz
        · exact hv
  obtain ⟨wx, hwx⟩ := hreach_out x hx
  obtain ⟨wy, hwy⟩ := hreach_out y hy
  let wxy : (undirTree T).Walk x y := wx.reverse.append wy
  have hwxy_out : ∀ z ∈ wxy.support, z ∉ S := by
    intro z hz
    have hmem := mem_support_append.mp hz
    rcases hmem with hz1 | hz2
    · rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hz1
      exact hwx z hz1
    · exact hwy z hz2
  let q : (undirTree T).Path x y := wxy.toPath
  have hpq : p = q := (htree.isAcyclic.subsingleton_path x y).elim p q
  intro v hv
  rw [hpq] at hv
  exact hwxy_out v (SimpleGraph.Walk.support_toPath_subset_support wxy hv)

end UndirectedTreeAndBarSPath

section CentroidDecomposition

/-- Induced reachability relation inside a vertex subset `U : Finset V`. -/
def ReachIn {V : Type*} (G : SimpleGraph V) (U : Finset V) (u v : V) : Prop :=
  Relation.ReflTransGen (fun x y => x ∈ U ∧ y ∈ U ∧ G.Adj x y) u v

/-- Connected component of `v` inside the induced subgraph of `G` on `U`. -/
noncomputable def compIn {V : Type*} [Fintype V] (G : SimpleGraph V) (U : Finset V) (v : V) :
    Finset V := by
  classical
  exact Finset.univ.filter fun w => w ∈ U ∧ ReachIn G U v w

/-- Finset of connected components of the induced subgraph of `G` on `U`. -/
noncomputable def compsIn {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (U : Finset V) : Finset (Finset V) :=
  U.image (compIn G U)

/-- A subset `U : Finset V` is connected in `G` if every pair of vertices in `U` is connected
within `U`. -/
def IsConnectedSet {V : Type*} (G : SimpleGraph V) (U : Finset V) : Prop :=
  ∀ u ∈ U, ∀ v ∈ U, ReachIn G U u v

private theorem reachIn_symm {V : Type*} {G : SimpleGraph V} {U : Finset V} {u v : V}
    (h : ReachIn G U u v) : ReachIn G U v u := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail a b _ hab ih =>
    exact (Relation.ReflTransGen.single ⟨hab.2.1, hab.1, G.symm.symm _ _ hab.2.2⟩).trans ih

private theorem reachIn_mono {V : Type*} {G : SimpleGraph V} {U₁ U₂ : Finset V}
    (hsub : U₁ ⊆ U₂) {u v : V} (h : ReachIn G U₁ u v) : ReachIn G U₂ u v := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail a b _ hab ih => exact ih.tail ⟨hsub hab.1, hsub hab.2.1, hab.2.2⟩

private theorem reachIn_of_walk {V : Type*} {G : SimpleGraph V} {U : Finset V} {u v : V}
    (w : G.Walk u v) (hw : ∀ z ∈ w.support, z ∈ U) : ReachIn G U u v := by
  induction w with
  | nil => exact Relation.ReflTransGen.refl
  | @cons a b c hab rest ih =>
    have ha : a ∈ U := hw a (by simp)
    have hb : b ∈ U := hw b (by simp)
    have hrest : ∀ z ∈ rest.support, z ∈ U := fun z hz => hw z (by simp [hz])
    exact Relation.ReflTransGen.head ⟨ha, hb, hab⟩ (ih hrest)

private theorem exists_path_in_of_reachIn {V : Type*} {G : SimpleGraph V} {U : Finset V}
    {u v : V} (hu : u ∈ U) (h : ReachIn G U u v) :
    ∃ p : G.Path u v, ∀ z ∈ p.1.support, z ∈ U := by
  classical
  have hwalk : ∃ w : G.Walk u v, ∀ z ∈ w.support, z ∈ U := by
    induction h with
    | refl =>
      exact ⟨SimpleGraph.Walk.nil, fun z hz => by
        simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
        exact hz ▸ hu⟩
    | @tail a b _ hab ih =>
      obtain ⟨w, hw⟩ := ih
      refine ⟨w.concat hab.2.2, fun z hz => ?_⟩
      rw [SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton] at hz
      rcases hz with hz | rfl
      · exact hw z hz
      · exact hab.2.1
  obtain ⟨w, hw⟩ := hwalk
  exact ⟨w.toPath, fun z hz => hw z (SimpleGraph.Walk.support_toPath_subset_support w hz)⟩

private theorem mem_compIn_iff {V : Type*} [Fintype V] {G : SimpleGraph V} {U : Finset V}
    {v w : V} : w ∈ compIn G U v ↔ w ∈ U ∧ ReachIn G U v w := by
  simp [compIn]

private theorem mem_compIn_self {V : Type*} [Fintype V] {G : SimpleGraph V} {U : Finset V}
    {v : V} (hv : v ∈ U) : v ∈ compIn G U v :=
  mem_compIn_iff.mpr ⟨hv, Relation.ReflTransGen.refl⟩

private theorem compIn_subset {V : Type*} [Fintype V] (G : SimpleGraph V) (U : Finset V) (v : V) :
    compIn G U v ⊆ U := fun _ hw => (mem_compIn_iff.mp hw).1

private theorem compIn_eq_of_mem {V : Type*} [Fintype V] {G : SimpleGraph V} {U : Finset V}
    {u v : V} (hv : v ∈ compIn G U u) : compIn G U v = compIn G U u := by
  have huv : ReachIn G U u v := (mem_compIn_iff.mp hv).2
  ext w
  simp only [mem_compIn_iff]
  exact ⟨fun ⟨hwU, hvw⟩ => ⟨hwU, huv.trans hvw⟩,
    fun ⟨hwU, huw⟩ => ⟨hwU, (reachIn_symm huv).trans huw⟩⟩

private theorem isConnectedSet_compIn {V : Type*} [Fintype V] (G : SimpleGraph V) (U : Finset V)
    (v : V) : IsConnectedSet G (compIn G U v) := by
  intro x hx y hy
  have hxy : ReachIn G U x y :=
    (reachIn_symm (mem_compIn_iff.mp hx).2).trans (mem_compIn_iff.mp hy).2
  have hreach_in : ∀ z, ReachIn G U x z → ReachIn G (compIn G U v) x z := by
    intro z hxz
    induction hxz with
    | refl => exact Relation.ReflTransGen.refl
    | @tail a b hxa hab ih =>
      have ha : a ∈ compIn G U v :=
        mem_compIn_iff.mpr ⟨hab.1, (mem_compIn_iff.mp hx).2.trans hxa⟩
      have hb : b ∈ compIn G U v :=
        mem_compIn_iff.mpr ⟨hab.2.1, (mem_compIn_iff.mp hx).2.trans (hxa.tail hab)⟩
      exact ih.tail ⟨ha, hb, hab.2.2⟩
  exact hreach_in y hxy

private theorem compsIn_disjoint {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {U : Finset V}
    {C₁ C₂ : Finset V} (h₁ : C₁ ∈ compsIn G U) (h₂ : C₂ ∈ compsIn G U) (hne : C₁ ≠ C₂) :
    Disjoint C₁ C₂ := by
  obtain ⟨v₁, _, rfl⟩ := Finset.mem_image.mp h₁
  obtain ⟨v₂, _, rfl⟩ := Finset.mem_image.mp h₂
  rw [Finset.disjoint_left]
  intro w hw1 hw2
  exact hne ((compIn_eq_of_mem hw1).symm.trans (compIn_eq_of_mem hw2))

private theorem compsIn_biUnion {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (U : Finset V) :
    (compsIn G U).biUnion id = U := by
  ext v
  simp only [Finset.mem_biUnion, id_eq, compsIn, Finset.mem_image]
  constructor
  · rintro ⟨C, ⟨u, _, rfl⟩, hvC⟩
    exact compIn_subset G U u hvC
  · intro hvU
    exact ⟨compIn G U v, ⟨v, hvU, rfl⟩, mem_compIn_self hvU⟩

/-- Existence of a centroid in any nonempty connected subset `U` of an acyclic graph `G`:
some `u ∈ U` disconnects `U.erase u` into components of size at most `|U| / 2`.
(`main.tex:299, 318`) -/
theorem exists_subtree_centroid {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hacyc : G.IsAcyclic) {U : Finset V}
    (hUne : U.Nonempty) (hUconn : IsConnectedSet G U) :
    ∃ u ∈ U, ∀ W ∈ compsIn G (U.erase u), 2 * W.card ≤ U.card := by
  classical
  let maxComp : V → ℕ := fun u => (compsIn G (U.erase u)).sup Finset.card
  obtain ⟨u, huU, hu_min⟩ := Finset.exists_min_image U maxComp hUne
  refine ⟨u, huU, fun W hW => ?_⟩
  by_contra hgt
  have h2W : U.card < 2 * W.card := by omega
  obtain ⟨w₀, hw₀_er, rfl⟩ := Finset.mem_image.mp hW
  have hw₀U : w₀ ∈ U := (Finset.mem_erase.mp hw₀_er).2
  have hw₀_ne : w₀ ≠ u := (Finset.mem_erase.mp hw₀_er).1
  -- Take the unique path from `u` to `w₀` in `U`; its first step `v` lies in `W` with `G.Adj u v`
  obtain ⟨puw, hpuw_U⟩ := exists_path_in_of_reachIn huU (hUconn u huU w₀ hw₀U)
  cases hwalk : puw.1 with
  | nil => exact hw₀_ne rfl
  | @cons _ v _ huv rest =>
    have hnd : (u :: rest.support).Nodup := by
      have h := puw.2.support_nodup
      rw [hwalk, SimpleGraph.Walk.support_cons] at h
      exact h
    have hu_not_rest : u ∉ rest.support := (List.nodup_cons.mp hnd).1
    have hrest_er : ∀ z ∈ rest.support, z ∈ U.erase u := fun z hz =>
      Finset.mem_erase.mpr ⟨fun heq => hu_not_rest (heq ▸ hz),
        hpuw_U z (by rw [hwalk, SimpleGraph.Walk.support_cons]; exact List.mem_cons_of_mem _ hz)⟩
    have hv_er : v ∈ U.erase u := hrest_er v (SimpleGraph.Walk.start_mem_support rest)
    have hvU : v ∈ U := (Finset.mem_erase.mp hv_er).2
    have hv_ne_u : v ≠ u := (Finset.mem_erase.mp hv_er).1
    have hreach_vw₀ : ReachIn G (U.erase u) v w₀ := reachIn_of_walk rest hrest_er
    have hv_memW : v ∈ compIn G (U.erase u) w₀ :=
      mem_compIn_iff.mpr ⟨hv_er, reachIn_symm hreach_vw₀⟩
    have hW_eq_v : compIn G (U.erase u) w₀ = compIn G (U.erase u) v :=
      (compIn_eq_of_mem hv_memW).symm
    -- Show every component `W'` of `U.erase v` has `W'.card < W.card`
    have hlt_all : ∀ W' ∈ compsIn G (U.erase v),
        W'.card < (compIn G (U.erase u) w₀).card := by
      intro W' hW'
      obtain ⟨z, hz_er, rfl⟩ := Finset.mem_image.mp hW'
      by_cases huW' : u ∈ compIn G (U.erase v) z
      · -- Case 1: `u ∈ W'`. Show `W'` is disjoint from `W`, so `|W'| ≤ |U| - |W| < |W|`.
        have hdisj : Disjoint (compIn G (U.erase v) z) (compIn G (U.erase u) w₀) := by
          rw [Finset.disjoint_left, hW_eq_v]
          intro x hx1 hx2
          have hux_reach : ReachIn G (U.erase v) u x :=
            (reachIn_symm (mem_compIn_iff.mp huW').2).trans (mem_compIn_iff.mp hx1).2
          have hvx_reach : ReachIn G (U.erase u) v x := (mem_compIn_iff.mp hx2).2
          have hu_er_v : u ∈ U.erase v := Finset.mem_erase.mpr ⟨hv_ne_u.symm, huU⟩
          obtain ⟨p₁, hp₁⟩ := exists_path_in_of_reachIn hu_er_v hux_reach
          obtain ⟨p₂, hp₂⟩ := exists_path_in_of_reachIn hv_er hvx_reach
          have hv_not_p₁ : v ∉ p₁.1.support := fun hm =>
            (Finset.mem_erase.mp (hp₁ v hm)).1 rfl
          have hu_not_p₂ : u ∉ p₂.1.support := fun hm =>
            (Finset.mem_erase.mp (hp₂ u hm)).1 rfl
          have hcons_path : (SimpleGraph.Walk.cons huv p₂.1).IsPath :=
            SimpleGraph.Walk.IsPath.cons p₂.2 hu_not_p₂
          have heq_paths : p₁ = ⟨SimpleGraph.Walk.cons huv p₂.1, hcons_path⟩ :=
            (hacyc.subsingleton_path u x).elim p₁ ⟨SimpleGraph.Walk.cons huv p₂.1, hcons_path⟩
          have hv_in_p₁ : v ∈ p₁.1.support := by
            rw [heq_paths]
            simp
          exact hv_not_p₁ hv_in_p₁
        have hsubU : compIn G (U.erase v) z ∪ compIn G (U.erase u) w₀ ⊆ U :=
          Finset.union_subset ((compIn_subset G (U.erase v) z).trans (Finset.erase_subset v U))
            ((compIn_subset G (U.erase u) w₀).trans (Finset.erase_subset u U))
        have hsum_le : (compIn G (U.erase v) z).card + (compIn G (U.erase u) w₀).card ≤ U.card := by
          rw [← Finset.card_union_of_disjoint hdisj]
          exact Finset.card_le_card hsubU
        omega
      · -- Case 2: `u ∉ W'`. Show `W' ⊆ W.erase v`, so `|W'| ≤ |W| - 1 < |W|`.
        have hsub_Wer : compIn G (U.erase v) z ⊆ (compIn G (U.erase u) w₀).erase v := by
          intro x hx
          have hx_er_v : x ∈ U.erase v := (mem_compIn_iff.mp hx).1
          have hxv : x ≠ v := (Finset.mem_erase.mp hx_er_v).1
          have hxU : x ∈ U := (Finset.mem_erase.mp hx_er_v).2
          have hxu : x ≠ u := fun heq => huW' (heq ▸ hx)
          refine Finset.mem_erase.mpr ⟨hxv, ?_⟩
          rw [hW_eq_v]
          refine mem_compIn_iff.mpr ⟨Finset.mem_erase.mpr ⟨hxu, hxU⟩, ?_⟩
          -- The unique path from `u` to `x` in `U` must pass through `v` (else `u ∈ W'`)
          obtain ⟨pux, hpux⟩ := exists_path_in_of_reachIn huU (hUconn u huU x hxU)
          have hv_mem_pux : v ∈ pux.1.support := by
            by_contra hv_not
            have hpux_er : ∀ y ∈ pux.1.support, y ∈ U.erase v := fun y hy =>
              Finset.mem_erase.mpr ⟨fun heq => hv_not (heq ▸ hy), hpux y hy⟩
            have hrux : ReachIn G (U.erase v) u x := reachIn_of_walk pux.1 hpux_er
            have hu_memW' : u ∈ compIn G (U.erase v) z :=
              mem_compIn_iff.mpr ⟨Finset.mem_erase.mpr ⟨hv_ne_u.symm, huU⟩,
                (mem_compIn_iff.mp hx).2.trans (reachIn_symm hrux)⟩
            exact huW' hu_memW'
          -- Suffix of `pux` starting at `v` avoids `u` because `pux` is a simple path from `u`
          let suf := pux.1.dropUntil v hv_mem_pux
          have hu_not_suf : u ∉ suf.support := by
            have hspec := SimpleGraph.Walk.take_spec pux.1 hv_mem_pux
            have hnd := pux.2.support_nodup
            -- `pux.1.support` starts with `u` and has no duplicates, so `u` cannot occur in tail
            cases htk : pux.1.takeUntil v hv_mem_pux with
            | nil => exact False.elim (hv_ne_u rfl)
            | @cons _ b _ hab tkRest =>
              have hsupp_eq : pux.1.support = u :: (tkRest.append suf).support := by
                rw [← hspec, htk, SimpleGraph.Walk.cons_append, SimpleGraph.Walk.support_cons]
              rw [hsupp_eq] at hnd
              have hnot_app := (List.nodup_cons.mp hnd).1
              intro hu_suf
              exact hnot_app (mem_support_append.mpr (Or.inr hu_suf))
          have hsuf_er : ∀ y ∈ suf.support, y ∈ U.erase u := fun y hy =>
            Finset.mem_erase.mpr ⟨fun heq => hu_not_suf (heq ▸ hy),
              hpux y (SimpleGraph.Walk.support_dropUntil_subset_support pux.1 hv_mem_pux hy)⟩
          exact reachIn_of_walk suf hsuf_er
        have hcard_le := Finset.card_le_card hsub_Wer
        have hcard_er : ((compIn G (U.erase u) w₀).erase v).card =
            (compIn G (U.erase u) w₀).card - 1 := Finset.card_erase_of_mem hv_memW
        have hW_pos : 1 ≤ (compIn G (U.erase u) w₀).card :=
          Finset.card_pos.mpr ⟨v, hv_memW⟩
        omega
    -- Deduce `maxComp v < maxComp u`, contradicting minimality of `u`
    have hmax_lt : maxComp v < maxComp u := by
      have hW_le_u : (compIn G (U.erase u) w₀).card ≤ maxComp u :=
        Finset.le_sup (f := Finset.card) hW
      have hW_pos : 0 < (compIn G (U.erase u) w₀).card := Finset.card_pos.mpr ⟨v, hv_memW⟩
      have hsup_le : maxComp v ≤ (compIn G (U.erase u) w₀).card - 1 := by
        refine Finset.sup_le fun W' hW' => ?_
        have := hlt_all W' hW'
        omega
      omega
    have hle_min := hu_min v hvU
    omega

/-- Centroid selector on a nonempty connected subset `U` of an acyclic graph `G` (returning
fallback vertex `s` when `U` is empty or disconnected). (`main.tex:318`) -/
noncomputable def chooseCentroid {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (s : V) (U : Finset V) : V := by
  classical
  exact if h : ∃ u ∈ U, ∀ W ∈ compsIn G (U.erase u), 2 * W.card ≤ U.card then
    Classical.choose h
  else
    s

private theorem chooseCentroid_spec {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hacyc : G.IsAcyclic) (s : V) {U : Finset V}
    (hUne : U.Nonempty) (hUconn : IsConnectedSet G U) :
    chooseCentroid G s U ∈ U ∧
      ∀ W ∈ compsIn G (U.erase (chooseCentroid G s U)), 2 * W.card ≤ U.card := by
  have hex := exists_subtree_centroid hacyc hUne hUconn
  simp only [chooseCentroid, dite_eq_left hex]
  exact Classical.choose_spec hex

/-- Stage I subtree partition `P_i` (`main.tex:314-322`): `P_0 = {univ}`,
`P_1 = compsIn G (univ.erase s)`, and `P_{i+1}` collects all subtrees obtained by removing each
subtree's centroid from `P_i`. -/
noncomputable def centroidLayerP {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (s : V) : ℕ → Finset (Finset V)
  | 0 => {Finset.univ}
  | 1 => compsIn G (Finset.univ.erase s)
  | i + 2 =>
    (centroidLayerP G s (i + 1)).biUnion fun U =>
      compsIn G (U.erase (chooseCentroid G s U))

/-- Stage I centroid layer `C_i` (`main.tex:314-322`): `C_0 = {s}`, and for `i ≥ 1`, `C_i` is the
set of centroids of the subtrees in `P_i`. -/
noncomputable def centroidLayerC {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (s : V) : ℕ → Finset V
  | 0 => {s}
  | i + 1 => (centroidLayerP G s (i + 1)).image (chooseCentroid G s)

/-- Upper bound `ℓ = Nat.log 2 n + 1` on the number of non-trivial centroid layers in Stage I.
(`main.tex:296, 384`) -/
@[expose] def centroidDepth (n : ℕ) : ℕ :=
  Nat.log 2 n + 1

/-- Remaining vertices after removing layers `C_0, ..., C_{i-1}`. -/
private noncomputable def remainingVerts {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (s : V) (i : ℕ) : Finset V :=
  Finset.univ \ (Finset.range i).biUnion (centroidLayerC G s)

/-- Structural invariants of Stage I centroid decomposition for every layer `i ≥ 1`. -/
private theorem centroidLayerP_invariants {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hacyc : G.IsAcyclic) (s : V) :
    ∀ k : ℕ,
      let i := k + 1
      centroidLayerP G s i = compsIn G (remainingVerts G s i) ∧
      (∀ U ∈ centroidLayerP G s i,
        U.Nonempty ∧ IsConnectedSet G U ∧ s ∉ U ∧
          2 ^ k * U.card ≤ Fintype.card V) ∧
      (∀ U₁ ∈ centroidLayerP G s i, ∀ U₂ ∈ centroidLayerP G s i, U₁ ≠ U₂ → Disjoint U₁ U₂) := by
  intro k
  induction k with
  | zero =>
    have hrem1 : remainingVerts G s 1 = Finset.univ.erase s := by
      ext v
      simp [remainingVerts, centroidLayerC]
    refine ⟨by simp [centroidLayerP, hrem1], ?_, ?_⟩
    · intro U hU
      simp only [centroidLayerP] at hU
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hU
      refine ⟨⟨v, mem_compIn_self hv⟩, isConnectedSet_compIn G _ v, ?_, ?_⟩
      · intro hs_mem
        exact (Finset.mem_erase.mp (compIn_subset G _ v hs_mem)).1 rfl
      · simp only [pow_zero, one_mul]
        exact Finset.card_le_univ _
    · intro U₁ h₁ U₂ h₂ hne
      simp only [centroidLayerP] at h₁ h₂
      exact compsIn_disjoint h₁ h₂ hne
  | succ k ih =>
    obtain ⟨hP_eq, hU_props, hP_disj⟩ := ih
    set i := k + 1
    set R := remainingVerts G s i
    set C := centroidLayerC G s i
    have hrem_succ : remainingVerts G s (i + 1) = R \ C := by
      ext v
      simp only [remainingVerts, R, C, Finset.mem_sdiff, Finset.mem_univ, true_and,
        Finset.mem_biUnion, Finset.mem_range]
      constructor
      · intro h
        refine ⟨fun ⟨j, hj, hvj⟩ => h ⟨j, Nat.lt_succ_of_lt hj, hvj⟩,
          fun hvC => h ⟨i, Nat.lt_succ_self i, hvC⟩⟩
      · rintro ⟨h1, h2⟩ ⟨j, hj, hvj⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
        · exact h1 ⟨j, hlt, hvj⟩
        · exact h2 hvj
    -- For each `U ∈ P i`, `chooseCentroid G s U ∈ U`, and distinct `U` have distinct centroids
    have hcent_spec : ∀ U ∈ centroidLayerP G s i,
        chooseCentroid G s U ∈ U ∧
          ∀ W ∈ compsIn G (U.erase (chooseCentroid G s U)), 2 * W.card ≤ U.card :=
      fun U hU => chooseCentroid_spec hacyc s (hU_props U hU).1 (hU_props U hU).2.1
    -- Key step: `P (i + 1) = compsIn G (R \ C)`
    have hsub_RC : ∀ U ∈ centroidLayerP G s i, U.erase (chooseCentroid G s U) ⊆ R \ C := by
      intro U hU v hv
      have hv_ne : v ≠ chooseCentroid G s U := (Finset.mem_erase.mp hv).1
      have hvU : v ∈ U := (Finset.mem_erase.mp hv).2
      have hvR : v ∈ R := by
        rw [hP_eq] at hU
        obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hU
        exact compIn_subset G R u hvU
      refine Finset.mem_sdiff.mpr ⟨hvR, fun hvC => ?_⟩
      simp only [C, centroidLayerC] at hvC
      obtain ⟨U', hU', hveq⟩ := Finset.mem_image.mp hvC
      have hvU' : v ∈ U' := hveq ▸ (hcent_spec U' hU').1
      have hUU' : U = U' := by
        by_contra hne
        exact Finset.disjoint_left.mp (hP_disj U hU U' hU' hne) hvU hvU'
      exact hv_ne (hUU' ▸ hveq.symm)
    have hcomp_eq : ∀ U ∈ centroidLayerP G s i, ∀ v ∈ U.erase (chooseCentroid G s U),
        compIn G (U.erase (chooseCentroid G s U)) v = compIn G (R \ C) v := by
      intro U hU v hv
      have hU_sub_R : U ⊆ R := by
        rw [hP_eq] at hU
        obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hU
        exact compIn_subset G R u
      have hvU : v ∈ U := (Finset.mem_erase.mp hv).2
      have hU_eq_comp : U = compIn G R v := by
        rw [hP_eq] at hU
        obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hU
        exact (compIn_eq_of_mem hvU).symm
      ext w
      simp only [mem_compIn_iff]
      constructor
      · rintro ⟨hw_er, hreach⟩
        exact ⟨hsub_RC U hU hw_er, reachIn_mono (hsub_RC U hU) hreach⟩
      · rintro ⟨hw_RC, hreach⟩
        have hreach_er : ∀ z, ReachIn G (R \ C) v z →
            z ∈ U.erase (chooseCentroid G s U) ∧
              ReachIn G (U.erase (chooseCentroid G s U)) v z := by
          intro z hz
          induction hz with
          | refl => exact ⟨hv, Relation.ReflTransGen.refl⟩
          | @tail a b h_va hab ih_z =>
            obtain ⟨ha_er, hreach_a⟩ := ih_z
            have haU : a ∈ U := (Finset.mem_erase.mp ha_er).2
            have hbR : b ∈ R := (Finset.mem_sdiff.mp hab.2.1).1
            have hb_notC : b ∉ C := (Finset.mem_sdiff.mp hab.2.1).2
            have haR : a ∈ R := (Finset.mem_sdiff.mp hab.1).1
            have hvb_R : ReachIn G R v b :=
              (reachIn_mono Finset.sdiff_subset h_va).tail ⟨haR, hbR, hab.2.2⟩
            have hbU : b ∈ U := by
              rw [hU_eq_comp]
              exact mem_compIn_iff.mpr ⟨hbR, hvb_R⟩
            have hb_ne : b ≠ chooseCentroid G s U := fun heq =>
              hb_notC (by
                simp only [C, centroidLayerC]
                exact Finset.mem_image.mpr ⟨U, hU, heq.symm⟩)
            have hb_er : b ∈ U.erase (chooseCentroid G s U) := Finset.mem_erase.mpr ⟨hb_ne, hbU⟩
            exact ⟨hb_er, hreach_a.tail ⟨ha_er, hb_er, hab.2.2⟩⟩
        exact hreach_er w hreach
    have hP_succ_eq : centroidLayerP G s (i + 1) = compsIn G (remainingVerts G s (i + 1)) := by
      rw [hrem_succ]
      ext W
      dsimp only [i]
      simp only [centroidLayerP, Finset.mem_biUnion, compsIn, Finset.mem_image]
      constructor
      · rintro ⟨U, hU, v, hv, rfl⟩
        exact ⟨v, hsub_RC U hU hv, (hcomp_eq U hU v hv).symm⟩
      · rintro ⟨v, hv_RC, rfl⟩
        have hvR : v ∈ R := (Finset.mem_sdiff.mp hv_RC).1
        have hv_notC : v ∉ C := (Finset.mem_sdiff.mp hv_RC).2
        have hU_mem : compIn G R v ∈ centroidLayerP G s i := by
          rw [hP_eq]
          exact Finset.mem_image.mpr ⟨v, hvR, rfl⟩
        have hv_ne : v ≠ chooseCentroid G s (compIn G R v) := fun heq =>
          hv_notC (by
            simp only [C, centroidLayerC]
            exact Finset.mem_image.mpr ⟨compIn G R v, hU_mem, heq.symm⟩)
        have hv_er : v ∈ (compIn G R v).erase (chooseCentroid G s (compIn G R v)) :=
          Finset.mem_erase.mpr ⟨hv_ne, mem_compIn_self hvR⟩
        exact ⟨compIn G R v, hU_mem, v, hv_er, hcomp_eq _ hU_mem v hv_er⟩
    refine ⟨hP_succ_eq, ?_, ?_⟩
    · intro W hW
      dsimp only [i] at hW
      simp only [centroidLayerP, Finset.mem_biUnion] at hW
      obtain ⟨U, hU, hWU⟩ := hW
      obtain ⟨_, _, hsU, hUcard⟩ := hU_props U hU
      have h2W := (hcent_spec U hU).2 W hWU
      obtain ⟨v, hv_er, rfl⟩ := Finset.mem_image.mp hWU
      have hsubU : compIn G (U.erase (chooseCentroid G s U)) v ⊆ U :=
        (compIn_subset G _ v).trans (Finset.erase_subset _ U)
      refine ⟨⟨v, mem_compIn_self hv_er⟩, isConnectedSet_compIn G _ v,
        fun hsW => hsU (hsubU hsW), ?_⟩
      calc
        2 ^ (k + 1) * (compIn G (U.erase (chooseCentroid G s U)) v).card
            = 2 ^ k * (2 * (compIn G (U.erase (chooseCentroid G s U)) v).card) := by
              rw [pow_succ, Nat.mul_assoc]
        _ ≤ 2 ^ k * U.card := Nat.mul_le_mul_left _ h2W
        _ ≤ Fintype.card V := hUcard
    · intro W₁ h₁ W₂ h₂ hne
      rw [hP_succ_eq] at h₁ h₂
      exact compsIn_disjoint h₁ h₂ hne

/-- After `centroidDepth |V| = Nat.log 2 |V| + 1` layers, no subtrees remain (`P_{ℓ+1} = ∅`).
(`main.tex:321, 384`) -/
theorem centroidLayerP_empty_after_depth {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hacyc : G.IsAcyclic) (s : V) :
    centroidLayerP G s (centroidDepth (Fintype.card V) + 1) = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro U hU
  have hinv := (centroidLayerP_invariants hacyc s (centroidDepth (Fintype.card V))).2.1 U hU
  have hU_pos : 1 ≤ U.card := Finset.card_pos.mpr hinv.1
  have hpow_gt : Fintype.card V < 2 ^ centroidDepth (Fintype.card V) := by
    unfold centroidDepth
    exact Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (Fintype.card V)
  have hle : 2 ^ centroidDepth (Fintype.card V) ≤ Fintype.card V := by
    calc
      2 ^ centroidDepth (Fintype.card V)
          = 2 ^ centroidDepth (Fintype.card V) * 1 := (Nat.mul_one _).symm
      _ ≤ 2 ^ centroidDepth (Fintype.card V) * U.card := Nat.mul_le_mul_left _ hU_pos
      _ ≤ Fintype.card V := hinv.2.2.2
  omega

/-- Every vertex `v : V` belongs to some centroid layer `C_i` with `i ≤ centroidDepth |V|`.
(`main.tex:371`) -/
theorem exists_layer_mem_centroidLayerC {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hacyc : G.IsAcyclic) (s : V) (v : V) :
    ∃ i ≤ centroidDepth (Fintype.card V), v ∈ centroidLayerC G s i := by
  by_contra hnone
  push Not at hnone
  have hv_rem : v ∈ remainingVerts G s (centroidDepth (Fintype.card V) + 1) := by
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, fun hmem => ?_⟩
    obtain ⟨j, hj, hvj⟩ := Finset.mem_biUnion.mp hmem
    exact hnone j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hvj
  have hP_eq := (centroidLayerP_invariants hacyc s (centroidDepth (Fintype.card V))).1
  have hmemP : compIn G (remainingVerts G s (centroidDepth (Fintype.card V) + 1)) v ∈
      centroidLayerP G s (centroidDepth (Fintype.card V) + 1) := by
    rw [hP_eq]
    exact Finset.mem_image.mpr ⟨v, hv_rem, rfl⟩
  rw [centroidLayerP_empty_after_depth hacyc s] at hmemP
  exact Finset.notMem_empty _ hmemP

/-- **Lemma `lem:tree-barS-inone` (`main.tex:355-358, 407-416`)**:
Let `T` be an `s`-arborescence and `S` an `s`-cut that 1-respects `T`. If every centroid layer
`C_j` with `0 ≤ j < i` (`i ≥ 1`) satisfies `C_j ⊆ S`, then `V \ S` is contained in a unique
subtree `U ∈ P_i`, and consequently at most one centroid `u ∈ C_i` lies outside `S`. -/
theorem lemma_tree_barS_inone {V : Type*} [Fintype V] [DecidableEq V]
    {T : Digraph V} [DecidableRel T.Adj] {s : V} (hT : IsSArborescence T s)
    {S : Finset V} (hS : IsSCut s S) (h1 : KRespects T 1 S)
    {i : ℕ} (hi : 1 ≤ i)
    (hprev : ∀ j < i, centroidLayerC (undirTree T) s j ⊆ S) :
    (∃! U : Finset V, U ∈ centroidLayerP (undirTree T) s i ∧ Finset.univ \ S ⊆ U) ∧
    (∀ u₁ ∈ centroidLayerC (undirTree T) s i, ∀ u₂ ∈ centroidLayerC (undirTree T) s i,
      u₁ ∉ S → u₂ ∉ S → u₁ = u₂) := by
  have htree : (undirTree T).IsTree := isTree_undirTree hT
  have hacyc : (undirTree T).IsAcyclic := htree.isAcyclic
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
  obtain ⟨hP_eq, hU_props, hP_disj⟩ := centroidLayerP_invariants hacyc s k
  set R := remainingVerts (undirTree T) s (k + 1)
  have hbarS_sub_R : Finset.univ \ S ⊆ R := by
    intro v hv
    have hv_notS : v ∉ S := (Finset.mem_sdiff.mp hv).2
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, fun hmem => ?_⟩
    obtain ⟨j, hj, hvj⟩ := Finset.mem_biUnion.mp hmem
    exact hv_notS (hprev j (Finset.mem_range.mp hj) hvj)
  obtain ⟨x₀, hx₀_notS⟩ := hS.exists_notMem
  have hx₀_barS : x₀ ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx₀_notS⟩
  have hx₀_R : x₀ ∈ R := hbarS_sub_R hx₀_barS
  set U₀ := compIn (undirTree T) R x₀
  have hU₀_mem : U₀ ∈ centroidLayerP (undirTree T) s (k + 1) := by
    rw [hP_eq]
    exact Finset.mem_image.mpr ⟨x₀, hx₀_R, rfl⟩
  have hbarS_sub_U₀ : Finset.univ \ S ⊆ U₀ := by
    intro y hy
    have hy_notS : y ∉ S := (Finset.mem_sdiff.mp hy).2
    have hy_R : y ∈ R := hbarS_sub_R hy
    obtain ⟨p⟩ := htree.connected x₀ y
    let q : (undirTree T).Path x₀ y := p.toPath
    have hq_barS : ∀ z ∈ q.1.support, z ∈ R := fun z hz =>
      hbarS_sub_R (Finset.mem_sdiff.mpr ⟨Finset.mem_univ z,
        lemma_tree_barS_path hT hS h1 hx₀_notS hy_notS q z hz⟩)
    exact mem_compIn_iff.mpr ⟨hy_R, reachIn_of_walk q.1 hq_barS⟩
  have huniq : ∀ U : Finset V,
      U ∈ centroidLayerP (undirTree T) s (k + 1) ∧ Finset.univ \ S ⊆ U → U = U₀ := by
    rintro U ⟨hU_mem, hU_sub⟩
    by_contra hne
    exact Finset.disjoint_left.mp (hP_disj U hU_mem U₀ hU₀_mem hne)
      (hU_sub hx₀_barS) (hbarS_sub_U₀ hx₀_barS)
  refine ⟨⟨U₀, ⟨hU₀_mem, hbarS_sub_U₀⟩, huniq⟩, ?_⟩
  intro u₁ hu₁ u₂ hu₂ hu₁_notS hu₂_notS
  simp only [centroidLayerC, Finset.mem_image] at hu₁ hu₂
  obtain ⟨U₁, hU₁_mem, rfl⟩ := hu₁
  obtain ⟨U₂, hU₂_mem, rfl⟩ := hu₂
  have h1_in_U₁ := (chooseCentroid_spec hacyc s (hU_props U₁ hU₁_mem).1 (hU_props U₁ hU₁_mem).2.1).1
  have h2_in_U₂ := (chooseCentroid_spec hacyc s (hU_props U₂ hU₂_mem).1 (hU_props U₂ hU₂_mem).2.1).1
  have h1_in_U₀ : chooseCentroid (undirTree T) s U₁ ∈ U₀ :=
    hbarS_sub_U₀ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hu₁_notS⟩)
  have h2_in_U₀ : chooseCentroid (undirTree T) s U₂ ∈ U₀ :=
    hbarS_sub_U₀ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hu₂_notS⟩)
  have hU₁_eq : U₁ = U₀ := by
    by_contra hne
    exact Finset.disjoint_left.mp (hP_disj U₁ hU₁_mem U₀ hU₀_mem hne) h1_in_U₁ h1_in_U₀
  have hU₂_eq : U₂ = U₀ := by
    by_contra hne
    exact Finset.disjoint_left.mp (hP_disj U₂ hU₂_mem U₀ hU₀_mem hne) h2_in_U₂ h2_in_U₀
  rw [hU₁_eq, hU₂_eq]

end CentroidDecomposition

section AuxNetworkAndLemmaFi

/-- Stage II integrated auxiliary max-flow network `G_i` on `Option V` (`some s` → `none`) for a
layer `P_i` of disjoint subtrees with centroids `cent U ∈ U` (`main.tex:327-332`):
* `E₁`: intra-subtree edges `(some x, some y)` for `x, y ∈ U ∈ P_i` with capacity `w x y`;
* `E₂`: cross-boundary edges `(some s, some y)` for `y ∈ U ∈ P_i` with combined capacity
  `∑ a ∈ univ \ U, w a y` (the exact parallel-edge sum of `E \ E₁` entering `y`);
* `E₃`: infinite-capacity edges `(some (cent U), none)` with capacity `1 + totalWeight w`. -/
noncomputable def auxNetwork {V : Type*} [Fintype V] [DecidableEq V]
    (w : V → V → ℕ) (s : V) (P_i : Finset (Finset V)) (cent : Finset V → V) :
    Network (Option V) where
  cap a b := by
    classical
    exact match a, b with
      | some x, some y =>
        if x = s then
          if ∃ U ∈ P_i, y ∈ U then
            ∑ a : V, if (∃ U ∈ P_i, a ∈ U ∧ y ∈ U) then 0 else w a y
          else 0
        else
          if ∃ U ∈ P_i, x ∈ U ∧ y ∈ U then w x y else 0
      | some u, none => if ∃ U ∈ P_i, cent U = u then 1 + totalWeight w else 0
      | none, _ => 0
  s := some s
  t := none

/-- Edge-count bound (`main.tex:384`): `auxNetwork` has at most `edgeCount w + 2 * |V|` positive-
capacity directed arcs (hence `O(m)` edges whenever `minCut w > 0`). -/
theorem auxNetwork_edgeCount_le {V : Type*} [Fintype V] [DecidableEq V]
    (w : V → V → ℕ) (s : V) (P_i : Finset (Finset V)) (cent : Finset V → V) :
    edgeCount (auxNetwork w s P_i cent).cap ≤ edgeCount w + 2 * Fintype.card V := by
  classical
  rw [edgeCount_eq_card_filter, edgeCount_eq_card_filter]
  let E₁ : Finset (Option V × Option V) :=
    (Finset.univ.filter fun e : V × V => w e.1 e.2 ≠ 0).image fun e => (some e.1, some e.2)
  let E₂ : Finset (Option V × Option V) :=
    (Finset.univ : Finset V).image fun y => (some s, some y)
  let E₃ : Finset (Option V × Option V) :=
    (Finset.univ : Finset V).image fun u => (some u, none)
  have hsub : (Finset.univ.filter fun e : Option V × Option V =>
      (auxNetwork w s P_i cent).cap e.1 e.2 ≠ 0) ⊆ E₁ ∪ (E₂ ∪ E₃) := by
    intro e he
    have hne := (Finset.mem_filter.mp he).2
    rcases e with ⟨a, b⟩
    cases a with
    | none => simp [auxNetwork] at hne
    | some x =>
      cases b with
      | none =>
        exact Finset.mem_union_right _ (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨x, Finset.mem_univ x, rfl⟩))
      | some y =>
        by_cases hxs : x = s
        · subst hxs
          exact Finset.mem_union_right _ (Finset.mem_union_left _
            (Finset.mem_image.mpr ⟨y, Finset.mem_univ y, rfl⟩))
        · simp only [auxNetwork, hxs, ite_false] at hne
          have hwxy : w x y ≠ 0 := by
            split_ifs at hne
            · exact hne
            · exact absurd rfl hne
          exact Finset.mem_union_left _ (Finset.mem_image.mpr
            ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwxy⟩, rfl⟩)
  have h1 : E₁.card ≤ (Finset.univ.filter fun e : V × V => w e.1 e.2 ≠ 0).card :=
    Finset.card_image_le
  have h2 : E₂.card ≤ Fintype.card V := Finset.card_image_le.trans (by simp)
  have h3 : E₃.card ≤ Fintype.card V := Finset.card_image_le.trans (by simp)
  calc
    (Finset.univ.filter fun e : Option V × Option V =>
        (auxNetwork w s P_i cent).cap e.1 e.2 ≠ 0).card
        ≤ (E₁ ∪ (E₂ ∪ E₃)).card := Finset.card_le_card hsub
    _ ≤ E₁.card + (E₂ ∪ E₃).card := Finset.card_union_le _ _
    _ ≤ E₁.card + (E₂.card + E₃.card) := Nat.add_le_add_left (Finset.card_union_le _ _) _
    _ ≤ (Finset.univ.filter fun e : V × V => w e.1 e.2 ≠ 0).card + 2 * Fintype.card V := by omega

/-- Residual-graph candidate cut (`main.tex:332`) for a subtree `U ∈ P_i` with centroid `u`:
`S = V \ {v ∈ U | f.ResReachable (some v) (some u)}`. -/
noncomputable def residualCandidateCut {V : Type*} [Fintype V] [DecidableEq V]
    {w : V → V → ℕ} {s : V} {P_i : Finset (Finset V)} {cent : Finset V → V}
    (f : (auxNetwork w s P_i cent).Flow) (U : Finset V) (u : V) : Finset V := by
  classical
  exact Finset.univ \ (U.filter fun v => f.ResReachable (some v) (some u))

/-- **Lemma `lem:tree-fi` (`main.tex:360-364, 420-432`)**:
Let `P_i` be a family of pairwise disjoint subsets of `V \ {s}` with chosen centroids
`cent U ∈ U`, and let `f` be any maximum `s`-`t_i` flow on `auxNetwork w s P_i cent`.
Then for every `U ∈ P_i` with `u = cent U`:
1. `f (some u) none ≤ cutWeight w A` for every `A ⊆ V` separating `V \ U` from `u`
   (`univ \ U ⊆ A` and `u ∉ A`);
2. the residual candidate cut `A* = residualCandidateCut f U u` separates `V \ U` from `u`,
   is a valid `s`-cut, and achieves exact equality `cutWeight w A* = f (some u) none`. -/
theorem lemma_tree_fi {V : Type*} [Fintype V] [DecidableEq V]
    (w : V → V → ℕ) (s : V) (P_i : Finset (Finset V)) (cent : Finset V → V)
    (hdisj : ∀ U₁ ∈ P_i, ∀ U₂ ∈ P_i, U₁ ≠ U₂ → Disjoint U₁ U₂)
    (hvalid : ∀ U ∈ P_i, s ∉ U ∧ cent U ∈ U)
    {f : (auxNetwork w s P_i cent).Flow} (hf : f.IsMaxFlow)
    {U : Finset V} (hU : U ∈ P_i) :
    let u := cent U
    let AStar := residualCandidateCut f U u
    (∀ A : Finset V, Finset.univ \ U ⊆ A → u ∉ A → f (some u) none ≤ cutWeight w A) ∧
    (Finset.univ \ U ⊆ AStar ∧ u ∉ AStar ∧ IsSCut s AStar ∧
      cutWeight w AStar = f (some u) none) := by
  classical
  let N := auxNetwork w s P_i cent
  let u := cent U
  have hsU : s ∉ U := (hvalid U hU).1
  have huU : u ∈ U := (hvalid U hU).2
  -- Capacity characterization lemmas for vertices `y ∈ U`
  have huniqU : ∀ U' ∈ P_i, ∀ y ∈ U, y ∈ U' → U' = U := by
    intro U' hU' y hyU hyU'
    by_contra hne
    exact Finset.disjoint_left.mp (hdisj U' hU' U hU hne) hyU' hyU
  have hcap_in_U : ∀ x : V, ∀ y ∈ U,
      N.cap (some x) (some y) =
        if x = s then ∑ a ∈ Finset.univ \ U, w a y
        else if x ∈ U then w x y else 0 := by
    intro x y hyU
    by_cases hxs : x = s
    · subst hxs
      have hex : ∃ U' ∈ P_i, y ∈ U' := ⟨U, hU, hyU⟩
      simp only [N, auxNetwork, ite_true, hex]
      have hterm : ∀ a : V,
          (if (∃ U' ∈ P_i, a ∈ U' ∧ y ∈ U') then 0 else w a y) =
          (if a ∈ Finset.univ \ U then w a y else 0) := by
        intro a
        have hiff : (∃ U' ∈ P_i, a ∈ U' ∧ y ∈ U') ↔ a ∈ U :=
          ⟨fun ⟨U', hU', haU', hyU'⟩ => (huniqU U' hU' y hyU hyU') ▸ haU',
           fun haU => ⟨U, hU, haU, hyU⟩⟩
        by_cases haU : a ∈ U
        · simp [hiff, haU]
        · simp [hiff, haU]
      simp_rw [hterm, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    · simp only [N, auxNetwork, hxs, ite_false]
      have hiff : (∃ U' ∈ P_i, x ∈ U' ∧ y ∈ U') ↔ x ∈ U :=
        ⟨fun ⟨U', hU', hxU', hyU'⟩ => (huniqU U' hU' y hyU hyU') ▸ hxU',
         fun hxU => ⟨U, hU, hxU, hyU⟩⟩
      simp [hiff]
  have hcap_out_U : ∀ x ∈ U, ∀ y : V,
      N.cap (some x) (some y) = if y ∈ U then w x y else 0 := by
    intro x hxU y
    have hxs : x ≠ s := fun h => hsU (h ▸ hxU)
    simp only [N, auxNetwork, hxs, ite_false]
    have hiff : (∃ U' ∈ P_i, x ∈ U' ∧ y ∈ U') ↔ y ∈ U :=
      ⟨fun ⟨U', hU', hxU', hyU'⟩ => (huniqU U' hU' x hxU hxU') ▸ hyU',
       fun hyU => ⟨U, hU, hxU, hyU⟩⟩
    simp [hiff]
  have hcap_sink : ∀ v ∈ U,
      N.cap (some v) none = if v = u then 1 + totalWeight w else 0 := by
    intro v hvU
    simp only [N, auxNetwork]
    have hiff : (∃ U' ∈ P_i, cent U' = v) ↔ v = u := by
      constructor
      · rintro ⟨U', hU', rfl⟩
        have hEq := huniqU U' hU' (cent U') hvU (hvalid U' hU').2
        rw [hEq]
      · rintro rfl; exact ⟨U, hU, rfl⟩
    simp [hiff]
  have hf_none_left : ∀ z : Option V, f none z = 0 := fun z =>
    Nat.eq_zero_of_le_zero (by simpa [N, auxNetwork] using f.le_cap none z)
  have hf_to_s : ∀ x ∈ U, f (some x) (some s) = 0 := by
    intro x hxU
    have h0 := f.le_cap (some x) (some s)
    rw [hcap_out_U x hxU s, ite_eq_right_iff.mpr (fun h => absurd h hsU)] at h0
    exact Nat.eq_zero_of_le_zero h0
  have hf_out_other : ∀ x ∈ U, ∀ y : V, y ∉ U → f (some x) (some y) = 0 := by
    intro x hxU y hyU
    have h0 := f.le_cap (some x) (some y)
    rw [hcap_out_U x hxU y, ite_eq_right_iff.mpr (fun h => absurd h hyU)] at h0
    exact Nat.eq_zero_of_le_zero h0
  have hf_in_other : ∀ x : V, x ≠ s → x ∉ U → ∀ y ∈ U, f (some x) (some y) = 0 := by
    intro x hxs hxU y hyU
    have h0 := f.le_cap (some x) (some y)
    rw [hcap_in_U x y hyU, ite_eq_right_iff.mpr (fun h => absurd h hxs),
      ite_eq_right_iff.mpr (fun h => absurd h hxU)] at h0
    exact Nat.eq_zero_of_le_zero h0
  have hf_sink_ne : ∀ v ∈ U, v ≠ u → f (some v) none = 0 := by
    intro v hvU hvu
    have h0 := f.le_cap (some v) none
    rw [hcap_sink v hvU, ite_eq_right_iff.mpr (fun h => absurd h hvu)] at h0
    exact Nat.eq_zero_of_le_zero h0
  -- Exact flow-conservation balance for any subset `B ⊆ U` with `u ∈ B`
  have hbalance : ∀ B : Finset V, B ⊆ U → u ∈ B →
      (f (some u) none : ℤ) + (∑ v ∈ B, ∑ y ∈ U \ B, (f (some v) (some y) : ℤ)) =
        (∑ y ∈ B, (f (some s) (some y) : ℤ)) +
          (∑ x ∈ U \ B, ∑ y ∈ B, (f (some x) (some y) : ℤ)) := by
    intro B hBU huB
    have hsum0 : ∑ v ∈ B, f.netOut (some v) = 0 := by
      refine Finset.sum_eq_zero fun v hv => ?_
      have hvs : (some v : Option V) ≠ N.s := fun h => hsU (Option.some.inj h ▸ hBU hv)
      have hvt : (some v : Option V) ≠ N.t := Option.some_ne_none v
      exact f.netOut_eq_zero hvs hvt
    simp_rw [f.netOut_eq_sum_sub, Fintype.sum_option, Finset.sum_add_distrib,
      Finset.sum_sub_distrib] at hsum0
    -- Compute each of the 4 sums
    have h1 : ∑ v ∈ B, (f (some v) none : ℤ) = (f (some u) none : ℤ) := by
      rw [Finset.sum_eq_single u]
      · intro v hv hvu; simp [hf_sink_ne v (hBU hv) hvu]
      · intro h; exact absurd huB h
    have h2 : ∑ v ∈ B, (f none (some v) : ℤ) = 0 :=
      Finset.sum_eq_zero fun v _ => by simp [hf_none_left]
    -- Split `∑ y : V, f (some v) (some y)` into `y ∈ B` + `y ∈ U \ B` (rest is `0`)
    have h3 : (∑ v ∈ B, ∑ y : V, (f (some v) (some y) : ℤ)) =
        (∑ v ∈ B, ∑ y ∈ B, (f (some v) (some y) : ℤ)) +
          (∑ v ∈ B, ∑ y ∈ U \ B, (f (some v) (some y) : ℤ)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v hv => ?_
      have hpart : U = B ∪ (U \ B) := (Finset.union_sdiff_of_subset hBU).symm
      have hdisjB : Disjoint B (U \ B) := Finset.disjoint_sdiff
      have hzero : ∑ y ∈ Finset.univ \ U, (f (some v) (some y) : ℤ) = 0 :=
        Finset.sum_eq_zero fun y hy => by
          simp [hf_out_other v (hBU hv) y (Finset.mem_sdiff.mp hy).2]
      have huniv : Finset.univ = U ∪ (Finset.univ \ U) :=
        (Finset.union_sdiff_of_subset (Finset.subset_univ U)).symm
      rw [← Finset.sum_union hdisjB, ← hpart]
      conv_lhs => rw [huniv, Finset.sum_union Finset.disjoint_sdiff, hzero, add_zero]
    -- Split `∑ x : V, f (some x) (some v)` into `x = s`, `x ∈ B`, `x ∈ U \ B` (rest is `0`)
    have h4 : (∑ v ∈ B, ∑ x : V, (f (some x) (some v) : ℤ)) =
        (∑ v ∈ B, (f (some s) (some v) : ℤ)) +
          (∑ v ∈ B, ∑ x ∈ B, (f (some x) (some v) : ℤ)) +
          (∑ v ∈ B, ∑ x ∈ U \ B, (f (some x) (some v) : ℤ)) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v hv => ?_
      have hvU : v ∈ U := hBU hv
      have h1_split : (∑ x : V, (f (some x) (some v) : ℤ)) =
          (f (some s) (some v) : ℤ) + ∑ x ∈ Finset.univ.erase s, (f (some x) (some v) : ℤ) :=
        (Finset.add_sum_erase Finset.univ (fun x => (f (some x) (some v) : ℤ))
          (Finset.mem_univ s)).symm
      have hU_sub_er : U ⊆ Finset.univ.erase s := fun x hx =>
        Finset.mem_erase.mpr ⟨fun h => hsU (h ▸ hx), Finset.mem_univ x⟩
      have hzero2 : ∑ x ∈ (Finset.univ.erase s) \ U, (f (some x) (some v) : ℤ) = 0 :=
        Finset.sum_eq_zero fun x hx => by
          have hxs : x ≠ s := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hx).1).1
          have hxU : x ∉ U := (Finset.mem_sdiff.mp hx).2
          simp [hf_in_other x hxs hxU v hvU]
      have her_eq : Finset.univ.erase s = U ∪ ((Finset.univ.erase s) \ U) :=
        (Finset.union_sdiff_of_subset hU_sub_er).symm
      have hU_eq : U = B ∪ (U \ B) := (Finset.union_sdiff_of_subset hBU).symm
      have hsum_U : (∑ x ∈ U, (f (some x) (some v) : ℤ)) =
          (∑ x ∈ B, (f (some x) (some v) : ℤ)) + (∑ x ∈ U \ B, (f (some x) (some v) : ℤ)) := by
        conv_lhs => rw [hU_eq, Finset.sum_union Finset.disjoint_sdiff]
      have hsum_er : (∑ x ∈ Finset.univ.erase s, (f (some x) (some v) : ℤ)) =
          ∑ x ∈ U, (f (some x) (some v) : ℤ) := by
        conv_lhs => rw [her_eq, Finset.sum_union Finset.disjoint_sdiff, hzero2, add_zero]
      rw [h1_split, hsum_er, hsum_U, add_assoc]
    have hdiag : (∑ v ∈ B, ∑ y ∈ B, (f (some v) (some y) : ℤ)) =
        ∑ v ∈ B, ∑ x ∈ B, (f (some x) (some v) : ℤ) := Finset.sum_comm
    have hswap : (∑ v ∈ B, ∑ x ∈ U \ B, (f (some x) (some v) : ℤ)) =
        ∑ x ∈ U \ B, ∑ y ∈ B, (f (some x) (some y) : ℤ) := Finset.sum_comm
    linarith only [hsum0, h1, h2, h3, h4, hdiag, hswap]
  -- Part 1: upper bound `f (some u) none ≤ cutWeight w A` for every `univ \ U ⊆ A, u ∉ A`
  have hupper : ∀ A : Finset V, Finset.univ \ U ⊆ A → u ∉ A →
      f (some u) none ≤ cutWeight w A := by
    intro A hsubA huA
    set B := Finset.univ \ A
    have hBU : B ⊆ U := by
      intro x hx
      have hxA : x ∉ A := (Finset.mem_sdiff.mp hx).2
      by_contra hxU
      exact hxA (hsubA (Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxU⟩))
    have huB : u ∈ B := Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, huA⟩
    have hbal := hbalance B hBU huB
    have hA_split : A = (Finset.univ \ U) ∪ (U \ B) := by
      ext x
      simp only [B, Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not]
      constructor
      · intro hxA
        by_cases hxU : x ∈ U
        · exact Or.inr ⟨hxU, hxA⟩
        · exact Or.inl hxU
      · rintro (hxU | ⟨_, hxA⟩)
        · exact hsubA (Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxU⟩)
        · exact hxA
    have hA_disj : Disjoint (Finset.univ \ U) (U \ B) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact (Finset.mem_sdiff.mp hx1).2 (Finset.mem_sdiff.mp hx2).1
    have hout_nn : (0 : ℤ) ≤ ∑ v ∈ B, ∑ y ∈ U \ B, (f (some v) (some y) : ℤ) :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Int.natCast_nonneg _
    have hin1 : (∑ y ∈ B, (f (some s) (some y) : ℤ)) ≤
        ∑ a ∈ Finset.univ \ U, ∑ y ∈ B, (w a y : ℤ) := by
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun y hy => ?_
      have hcap := f.le_cap (some s) (some y)
      rw [hcap_in_U s y (hBU hy), ite_eq_left_iff.mpr (fun h => absurd rfl h)] at hcap
      exact_mod_cast hcap
    have hin2 : (∑ x ∈ U \ B, ∑ y ∈ B, (f (some x) (some y) : ℤ)) ≤
        ∑ x ∈ U \ B, ∑ y ∈ B, (w x y : ℤ) := by
      refine Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun y hy => ?_
      have hxU : x ∈ U := (Finset.mem_sdiff.mp hx).1
      have hxs : x ≠ s := fun h => hsU (h ▸ hxU)
      have hcap := f.le_cap (some x) (some y)
      rw [hcap_in_U x y (hBU hy), ite_eq_right_iff.mpr (fun h => absurd h hxs),
        ite_eq_left_iff.mpr (fun h => absurd hxU h)] at hcap
      exact_mod_cast hcap
    have hcut_eq : ((cutWeight w A : ℕ) : ℤ) =
        (∑ a ∈ Finset.univ \ U, ∑ y ∈ B, (w a y : ℤ)) +
          (∑ x ∈ U \ B, ∑ y ∈ B, (w x y : ℤ)) := by
      have hcw : cutWeight w A = ∑ x ∈ A, ∑ y ∈ B, w x y := rfl
      rw [hcw, hA_split, Finset.sum_union hA_disj, Nat.cast_add, Nat.cast_sum, Nat.cast_sum]
      congr 1 <;> refine Finset.sum_congr rfl fun _ _ => by simp
    have hleZ : (f (some u) none : ℤ) ≤ ((cutWeight w A : ℕ) : ℤ) := by
      linarith only [hbal, hout_nn, hin1, hin2, hcut_eq]
    exact_mod_cast hleZ
  -- Part 2: residual candidate cut `AStar = univ \ BStar` attains exact equality
  set BStar : Finset V := U.filter fun v => f.ResReachable (some v) (some u)
  set AStar : Finset V := residualCandidateCut f U u
  have hBStar_sub : BStar ⊆ U := Finset.filter_subset _ U
  have hu_BStar : u ∈ BStar := Finset.mem_filter.mpr ⟨huU, Relation.ReflTransGen.refl⟩
  have hsub_AStar : Finset.univ \ U ⊆ AStar := by
    intro x hx
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, fun hm => ?_⟩
    exact (Finset.mem_sdiff.mp hx).2 (hBStar_sub hm)
  have hu_not_AStar : u ∉ AStar := by simp [AStar, residualCandidateCut, BStar, hu_BStar]
  have hAStar_scut : IsSCut s AStar := by
    rw [isSCut_iff]
    refine ⟨hsub_AStar (Finset.mem_sdiff.mpr ⟨Finset.mem_univ s, hsU⟩), fun heq => ?_⟩
    exact hu_not_AStar (heq ▸ Finset.mem_univ u)
  -- `f (some u) none ≤ totalWeight w < cap (some u) none`, so `(some u, none)` is residual
  have hf_lt_cap : f (some u) none < N.cap (some u) none := by
    have hA0 : Finset.univ \ U ⊆ Finset.univ.erase u := fun x hx =>
      Finset.mem_erase.mpr ⟨fun heq => (Finset.mem_sdiff.mp hx).2 (heq ▸ huU), Finset.mem_univ x⟩
    have hle := (hupper (Finset.univ.erase u) hA0 (Finset.notMem_erase u _)).trans
      (cutWeight_le_totalWeight w _)
    rw [hcap_sink u huU, ite_eq_left_iff.mpr (fun h => absurd rfl h)]
    omega
  have hres_u_none : 0 < f.resCap (some u) none := by
    have hcoe := f.resCap_coe (some u) none
    have h0 := hf_none_left (some u)
    dsimp only [N] at hf_lt_cap
    omega
  have hno_aug : ¬ f.ResReachable (some s) none := by
    change ¬ f.ResReachable N.s N.t
    rw [← f.exists_augmentingPath_iff_resReachable]
    exact (f.isMaxFlow_iff_not_exists_augmentingPath (Option.some_ne_none s)).mp hf
  -- Every `y ∈ BStar` saturates `(some s, some y)` and all `(some x, some y)` with `x ∈ U \ BStar`
  have hs_sat : ∀ y ∈ BStar, (f (some s) (some y) : ℤ) = ∑ a ∈ Finset.univ \ U, (w a y : ℤ) := by
    intro y hy
    have hres0 : f.resCap (some s) (some y) = 0 := by
      by_contra hne
      have hpos : 0 < f.resCap (some s) (some y) := Nat.pos_of_ne_zero hne
      have hreach_sy : f.ResReachable (some s) (some y) := Relation.ReflTransGen.single hpos
      have hreach_yu : f.ResReachable (some y) (some u) := (Finset.mem_filter.mp hy).2
      have hreach_un : f.ResReachable (some u) none := Relation.ReflTransGen.single hres_u_none
      exact hno_aug (hreach_sy.trans (hreach_yu.trans hreach_un))
    have hcoe := f.resCap_coe (some s) (some y)
    have hrev0 : f (some y) (some s) = 0 := hf_to_s y (hBStar_sub hy)
    have hcap_eq : N.cap (some s) (some y) = ∑ a ∈ Finset.univ \ U, w a y := by
      rw [hcap_in_U s y (hBStar_sub hy), ite_eq_left_iff.mpr (fun h => absurd rfl h)]
    rw [hres0, hrev0, hcap_eq] at hcoe
    have hnat : f (some s) (some y) = ∑ a ∈ Finset.univ \ U, w a y := by omega
    exact_mod_cast hnat
  have hU_sat : ∀ x ∈ U \ BStar, ∀ y ∈ BStar,
      (f (some x) (some y) : ℤ) = (w x y : ℤ) ∧ (f (some y) (some x) : ℤ) = 0 := by
    intro x hx y hy
    have hxU : x ∈ U := (Finset.mem_sdiff.mp hx).1
    have hx_notB : x ∉ BStar := (Finset.mem_sdiff.mp hx).2
    have hres0 : f.resCap (some x) (some y) = 0 := by
      by_contra hne
      have hpos : 0 < f.resCap (some x) (some y) := Nat.pos_of_ne_zero hne
      have hreach_xu : f.ResReachable (some x) (some u) :=
        Relation.ReflTransGen.head hpos (Finset.mem_filter.mp hy).2
      exact hx_notB (Finset.mem_filter.mpr ⟨hxU, hreach_xu⟩)
    have hcoe := f.resCap_coe (some x) (some y)
    have hxs : x ≠ s := fun h => hsU (h ▸ hxU)
    have hcap_eq : N.cap (some x) (some y) = w x y := by
      rw [hcap_in_U x y (hBStar_sub hy), ite_eq_right_iff.mpr (fun h => absurd h hxs),
        ite_eq_left_iff.mpr (fun h => absurd hxU h)]
    have hle_cap : f (some x) (some y) ≤ w x y := hcap_eq ▸ f.le_cap (some x) (some y)
    rw [hres0, hcap_eq] at hcoe
    constructor <;> omega
  -- Plug exact saturations into `hbalance BStar`
  have hbal := hbalance BStar hBStar_sub hu_BStar
  have hout0 : ∑ v ∈ BStar, ∑ y ∈ U \ BStar, (f (some v) (some y) : ℤ) = 0 :=
    Finset.sum_eq_zero fun v hv => Finset.sum_eq_zero fun y hy => (hU_sat y hy v hv).2
  have hin1_eq : (∑ y ∈ BStar, (f (some s) (some y) : ℤ)) =
      ∑ a ∈ Finset.univ \ U, ∑ y ∈ BStar, (w a y : ℤ) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun y hy => hs_sat y hy
  have hin2_eq : (∑ x ∈ U \ BStar, ∑ y ∈ BStar, (f (some x) (some y) : ℤ)) =
      ∑ x ∈ U \ BStar, ∑ y ∈ BStar, (w x y : ℤ) :=
    Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => (hU_sat x hx y hy).1
  have hAStar_split : AStar = (Finset.univ \ U) ∪ (U \ BStar) := by
    ext x
    simp only [AStar, residualCandidateCut, BStar, Finset.mem_union, Finset.mem_sdiff,
      Finset.mem_univ, true_and]
    by_cases hxU : x ∈ U
    · simp [hxU]
    · simp [hxU]
  have hAStar_disj : Disjoint (Finset.univ \ U) (U \ BStar) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact (Finset.mem_sdiff.mp hx1).2 (Finset.mem_sdiff.mp hx2).1
  have hcompl_AStar : Finset.univ \ AStar = BStar := by
    dsimp only [AStar, residualCandidateCut]
    exact Finset.sdiff_sdiff_eq_self (Finset.subset_univ BStar)
  have hcut_AStar : ((cutWeight w AStar : ℕ) : ℤ) =
      (∑ a ∈ Finset.univ \ U, ∑ y ∈ BStar, (w a y : ℤ)) +
        (∑ x ∈ U \ BStar, ∑ y ∈ BStar, (w x y : ℤ)) := by
    rw [cutWeight, hcompl_AStar, hAStar_split, Finset.sum_union hAStar_disj, Nat.cast_add,
      Nat.cast_sum, Nat.cast_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun _ _ => by simp
  have heqZ : ((cutWeight w AStar : ℕ) : ℤ) = (f (some u) none : ℤ) := by
    linarith only [hbal, hout0, hin1_eq, hin2_eq, hcut_AStar]
  exact ⟨hupper, hsub_AStar, hu_not_AStar, hAStar_scut, by exact_mod_cast heqZ⟩

end AuxNetworkAndLemmaFi

section AlgorithmTreeAndTheorem

/-- Specification of an exact maximum `s`-`t` flow oracle on `Network (Option V)`.
(`main.tex:291, 331`) -/
def IsMaxFlowOracle (V : Type*) [Fintype V]
    (solver : (N : Network (Option V)) → N.s ≠ N.t → N.Flow) : Prop :=
  ∀ (N : Network (Option V)) (hst : N.s ≠ N.t), (solver N hst).IsMaxFlow

/-- Canonical unconditional realization of `IsMaxFlowOracle` via the verified Max-Flow Min-Cut
theorem `Cslib.Algorithms.Lean.MaxFlow.Network.exists_maxFlow_eq_minCut`. -/
noncomputable def canonicalMaxFlowOracle (V : Type*) [Fintype V] [DecidableEq V]
    (N : Network (Option V)) (hst : N.s ≠ N.t) : N.Flow :=
  (N.exists_maxFlow_eq_minCut hst).choose

/-- `canonicalMaxFlowOracle` satisfies `IsMaxFlowOracle` unconditionally. -/
theorem canonicalMaxFlowOracle_spec (V : Type*) [Fintype V] [DecidableEq V] :
    IsMaxFlowOracle V (canonicalMaxFlowOracle V) := fun N hst =>
  (N.exists_maxFlow_eq_minCut hst).choose_spec.choose_spec.1

/-- Candidate `s`-cuts produced across all `ℓ = centroidDepth |V|` layers in Stage II of
Algorithm `alg:tree`, together with the fallback singleton cut `{s}`. (`main.tex:326-334`) -/
noncomputable def treeMinCutCandidates {V : Type*} [Fintype V] [DecidableEq V]
    (w : V → V → ℕ) (s : V) (T : Digraph V)
    (solver : (N : Network (Option V)) → N.s ≠ N.t → N.Flow) : Finset (Finset V) :=
  insert {s} <|
    (Finset.Icc 1 (centroidDepth (Fintype.card V))).biUnion fun i =>
      let G := undirTree T
      let P_i := centroidLayerP G s i
      let N_i := auxNetwork w s P_i (chooseCentroid G s)
      let f_i := solver N_i (Option.some_ne_none s)
      P_i.image fun U => residualCandidateCut f_i U (chooseCentroid G s U)

/-- **Algorithm `alg:tree` (`main.tex:304-335`)**: runs Stage I centroid decomposition on `T` and
Stage II integrated max-flow on each of the `ℓ = centroidDepth |V| = Nat.log 2 |V| + 1` layers,
returning a minimum-weight candidate `s`-cut. -/
noncomputable def treeMinCutAlg {V : Type*} [Fintype V] [DecidableEq V]
    (w : V → V → ℕ) (s : V) (T : Digraph V)
    (solver : (N : Network (Option V)) → N.s ≠ N.t → N.Flow) : Finset V :=
  let cands := treeMinCutCandidates w s T solver
  have hne : cands.Nonempty := ⟨{s}, Finset.mem_insert_self _ _⟩
  (Finset.exists_min_image cands (cutWeight w) hne).choose

/-- Number of max-flow oracle calls made by `treeMinCutAlg`: `ℓ = Nat.log 2 |V| + 1`.
(`main.tex:285, 384`) -/
@[expose] def treeMinCutMaxFlowCalls (n : ℕ) : ℕ :=
  centroidDepth n

/-- Exact formula for `treeMinCutMaxFlowCalls n`. -/
theorem treeMinCutMaxFlowCalls_eq (n : ℕ) : treeMinCutMaxFlowCalls n = Nat.log 2 n + 1 :=
  rfl

/-- **Theorem `thm:tree-alg` (`main.tex:288-292, 368-387`)**:
Given a weighted digraph `(V, w)` with `|V| ≥ 2`, an `s`-arborescence `T`, and any valid max-flow
oracle `solver` (e.g. `canonicalMaxFlowOracle V`), `treeMinCutAlg w s T solver`:
1. always outputs a valid `s`-cut (and hence a non-trivial cut);
2. outputs a global minimum cut (`IsGlobalMinCut w`) whenever there exists a global minimum cut
   `S` with `s ∈ S` that 1-respects `T` (`|T ∩ (S, V \ S)| = 1`);
3. makes `treeMinCutMaxFlowCalls |V| = Nat.log 2 |V| + 1` max-flow calls, each on an auxiliary
   network of `|V| + 1` vertices and at most `edgeCount w + 2 * |V|` edges. -/
theorem theorem_tree_alg {V : Type*} [Fintype V] [DecidableEq V]
    (hcard : 2 ≤ Fintype.card V) (w : V → V → ℕ) (s : V)
    {T : Digraph V} [DecidableRel T.Adj] (hT : IsSArborescence T s)
    {solver : (N : Network (Option V)) → N.s ≠ N.t → N.Flow}
    (hsolver : IsMaxFlowOracle V solver) :
    let out := treeMinCutAlg w s T solver
    IsSCut s out ∧
    ((∃ S : Finset V, IsGlobalMinCut w S ∧ s ∈ S ∧ KRespects T 1 S) → IsGlobalMinCut w out) ∧
    (∀ i ∈ Finset.Icc 1 (treeMinCutMaxFlowCalls (Fintype.card V)),
      edgeCount (auxNetwork w s (centroidLayerP (undirTree T) s i)
        (chooseCentroid (undirTree T) s)).cap ≤ edgeCount w + 2 * Fintype.card V) := by
  classical
  set G := undirTree T
  have htree : G.IsTree := isTree_undirTree hT
  have hacyc : G.IsAcyclic := htree.isAcyclic
  set cands := treeMinCutCandidates w s T solver
  have hne : cands.Nonempty := ⟨{s}, Finset.mem_insert_self _ _⟩
  set out := treeMinCutAlg w s T solver
  have hout_spec : out ∈ cands ∧ ∀ A ∈ cands, cutWeight w out ≤ cutWeight w A :=
    (Finset.exists_min_image cands (cutWeight w) hne).choose_spec
  -- Every candidate in `cands` is a valid `s`-cut
  have hall_scut : ∀ A ∈ cands, IsSCut s A := by
    intro A hA
    rcases Finset.mem_insert.mp hA with rfl | hmem
    · exact isSCut_singleton hcard s
    · obtain ⟨i, hi, hA_i⟩ := Finset.mem_biUnion.mp hmem
      have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
      obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
      obtain ⟨U, hU, rfl⟩ := Finset.mem_image.mp hA_i
      obtain ⟨_, hU_props, hP_disj⟩ := centroidLayerP_invariants hacyc s k
      have hvalid : ∀ U' ∈ centroidLayerP G s (k + 1),
          s ∉ U' ∧ chooseCentroid G s U' ∈ U' := fun U' hU' =>
        ⟨(hU_props U' hU').2.2.1,
          (chooseCentroid_spec hacyc s (hU_props U' hU').1 (hU_props U' hU').2.1).1⟩
      have hf_max := hsolver (auxNetwork w s (centroidLayerP G s (k + 1)) (chooseCentroid G s))
        (Option.some_ne_none s)
      exact (lemma_tree_fi w s _ _ hP_disj hvalid hf_max hU).2.2.2.1
  have hout_scut : IsSCut s out := hall_scut out hout_spec.1
  refine ⟨hout_scut, ?_, fun i _ => auxNetwork_edgeCount_le w s _ _⟩
  -- Correctness when some global mincut `S` with `s ∈ S` 1-respects `T`
  rintro ⟨S, hS_min, hsS, h1⟩
  have hS_cut : IsSCut s S := isSCut_iff.mpr ⟨hsS, hS_min.isNonTrivialCut.2⟩
  -- Find the FIRST layer `i` containing a centroid outside `S`
  obtain ⟨v₀, hv₀_notS⟩ := hS_cut.exists_notMem
  obtain ⟨i₀, hi₀_le, hv₀_C⟩ := exists_layer_mem_centroidLayerC hacyc s v₀
  have hex_bad : ∃ i : ℕ, ∃ u ∈ centroidLayerC G s i, u ∉ S := ⟨i₀, v₀, hv₀_C, hv₀_notS⟩
  set iStar := Nat.find hex_bad
  have hiStar_spec : ∃ u ∈ centroidLayerC G s iStar, u ∉ S := Nat.find_spec hex_bad
  have hiStar_le : iStar ≤ centroidDepth (Fintype.card V) :=
    (Nat.find_min' hex_bad ⟨v₀, hv₀_C, hv₀_notS⟩).trans hi₀_le
  have hiStar_pos : 1 ≤ iStar := by
    by_contra h0
    have hi0 : iStar = 0 := by omega
    rw [hi0] at hiStar_spec
    obtain ⟨u, huC0, hu_notS⟩ := hiStar_spec
    simp only [centroidLayerC, Finset.mem_singleton] at huC0
    exact hu_notS (huC0 ▸ hsS)
  have hprev : ∀ j < iStar, centroidLayerC G s j ⊆ S := by
    intro j hj u huC
    by_contra hu_notS
    exact Nat.find_min hex_bad hj ⟨u, huC, hu_notS⟩
  -- By `lemma_tree_barS_inone`, `V \ S ⊆ U` for a unique `U ∈ P iStar`, and `u` is its centroid
  obtain ⟨⟨U, ⟨hU_mem, hbarS_sub_U⟩, _⟩, _⟩ :=
    lemma_tree_barS_inone hT hS_cut h1 hiStar_pos hprev
  obtain ⟨u, huC, hu_notS⟩ := hiStar_spec
  obtain ⟨k, hk_eq⟩ : ∃ k, iStar = k + 1 := ⟨iStar - 1, by omega⟩
  obtain ⟨_, hU_props, hP_disj⟩ := centroidLayerP_invariants hacyc s k
  have hvalid : ∀ U' ∈ centroidLayerP G s iStar, s ∉ U' ∧ chooseCentroid G s U' ∈ U' := by
    rw [hk_eq]
    exact fun U' hU' => ⟨(hU_props U' hU').2.2.1,
      (chooseCentroid_spec hacyc s (hU_props U' hU').1 (hU_props U' hU').2.1).1⟩
  have hu_eq : u = chooseCentroid G s U := by
    -- `u ∈ U'` for some `U' ∈ P iStar`; since `u ∈ univ \ S ⊆ U`, disjointness forces `U' = U`
    rw [hk_eq] at huC
    obtain ⟨U', hU'_mem, rfl⟩ := Finset.mem_image.mp huC
    have hU'_in : chooseCentroid G s U' ∈ U' := (hvalid U' (hk_eq ▸ hU'_mem)).2
    have hU'_in_U : chooseCentroid G s U' ∈ U :=
      hbarS_sub_U (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hu_notS⟩)
    have hUU' : U' = U := by
      by_contra hne
      exact Finset.disjoint_left.mp (hP_disj U' hU'_mem U (hk_eq ▸ hU_mem) hne) hU'_in hU'_in_U
    rw [hUU']
  -- Apply `lemma_tree_fi` to `f_iStar` on layer `iStar`
  set N_star := auxNetwork w s (centroidLayerP G s iStar) (chooseCentroid G s)
  set f_star := solver N_star (Option.some_ne_none s)
  have hf_star : f_star.IsMaxFlow := hsolver N_star (Option.some_ne_none s)
  obtain ⟨hfi_upper, _, _, _, hfi_eq⟩ :=
    lemma_tree_fi w s (centroidLayerP G s iStar) (chooseCentroid G s)
      (hk_eq ▸ hP_disj) hvalid hf_star hU_mem
  have hcompl_sub_S : Finset.univ \ U ⊆ S := by
    intro x hx
    have hxU : x ∉ U := (Finset.mem_sdiff.mp hx).2
    by_contra hxS
    exact hxU (hbarS_sub_U (Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxS⟩))
  have hcand_mem : residualCandidateCut f_star U (chooseCentroid G s U) ∈ cands := by
    refine Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨iStar,
      Finset.mem_Icc.mpr ⟨hiStar_pos, hiStar_le⟩, ?_⟩)
    exact Finset.mem_image.mpr ⟨U, hU_mem, rfl⟩
  have hout_le_S : cutWeight w out ≤ cutWeight w S := by
    calc
      cutWeight w out ≤ cutWeight w (residualCandidateCut f_star U (chooseCentroid G s U)) :=
        hout_spec.2 _ hcand_mem
      _ = f_star (some (chooseCentroid G s U)) none := hfi_eq
      _ ≤ cutWeight w S := hfi_upper S hcompl_sub_S (hu_eq ▸ hu_notS)
  have hmin_le_out : minCut w ≤ cutWeight w out :=
    minCut_le_cutWeight w hout_scut.isNonTrivialCut
  refine isGlobalMinCut_iff.mpr ⟨hout_scut.isNonTrivialCut, ?_⟩
  have hS_eq : cutWeight w S = minCut w := hS_min.cutWeight_eq
  omega

end AlgorithmTreeAndTheorem

end Papers.arxiv_2104_07898

