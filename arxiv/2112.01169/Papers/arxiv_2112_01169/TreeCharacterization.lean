module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Li Dai, "Minimum leader selection for
   Structural Controllability of Undirected Graphs with Leader-follower Framework",
   arXiv:2112.01169, https://arxiv.org/abs/2112.01169. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_01169.TreeNecessities

import Mathlib.Tactic.FinCases

/-!
# Characterization of Special Minimal Perfect Critical Sets in Trees

This module formalizes Section 3.4 of Li Dai's *Minimum leader selection for Structural
Controllability of Undirected Graphs with Leader-follower Framework* (`arXiv:2112.01169`),
establishing the spectral and structural properties of critical sets and minimal perfect critical
sets (MPCS) containing an isolated vertex in `G[S]`.

## Main declarations

- **Isolated vertices in `G[S]`**:
  `not_propositionOfIsolatedVertexInGS_unamended`,
  `propositionOfIsolatedVertexInGS_counterexample`,
  `eigenvalue_and_degree_of_isolated_in_sub`,
  `eigenvalue_eq_degree_of_isolated_of_neighborsIn_ne`, and
  `eigenvalue_eq_degree_of_isMinimalPerfectCriticalSet_of_isolated`.
- **Pendant vertices of `\tilde{G}`**:
  `simplifiedGraph_pendant_neighbor_mem_simplifiedCompl`.
- **Tree Laplacian diagonal perturbation**:
  `exists_ne_zero_mulVec_lapMatrix_add_diagonal_iff`.
- **Characterization of special tree MPCS**:
  `theoremCharacterizationOfS_mp_unamended_false`,
  `theoremCharacterizationOfS_mpr_unamended_false`,
  `isMinimalPerfectCriticalSet_iff_of_isolated_and_compl_neighbor_le_one`, and
  `isMinimalPerfectCriticalSet_iff_of_isolated_of_neighborsIn_ne`.

## Source correspondence

- `main.tex` §3.4 (L599–740):
  `\label{PropositonOfIsolatedVertexInG[S]}`, and `\label{theoremCharacterizationOfS}`.

## Formalization Notes

- In `\label{PropositonOfIsolatedVertexInG[S]}` (L603–605), assuming only that `S` is a critical
  set (CS) is insufficient: an inducing eigenvector `y` may vanish at `v₀ ∈ S`, falsifying both
  `μ = d_{\tilde{G}}(v₀)` and equality of degrees across isolated vertices of `G[S]`. Even for a
  perfect critical set (PCS), vertices outside `S` adjacent to all of `S` shift the eigenvalue
  by `|{w ∉ S | N_S(w) = S}|`. Repairing the hypothesis to a PCS (with shift `m`, vanishing when
  `∀ w ∉ S, N_S(w) ≠ S` or when `S` is an MPCS with `|S| ≥ 3`) yields a true theorem.
- In `\label{theoremCharacterizationOfS}` (L682–685), both directions of the unamended literal
  statement fail:
  1. `(⇒)` fails on `P₃` (`S = {0, 2}`, `|S| = 2`), where `S` is an MPCS, `v₀ = 0` is isolated in
     `G[S]`, and `\bar{S}` in `\tilde{G}` is empty (`|N_{\tilde{G}}(v) ∩ \bar{S}| = 0 ≠ 1`); the
     hypothesis `3 ≤ |S|` (or `∀ w ∉ S, N_S(w) ≠ S`) is required.
  2. `(⇐)` fails on `P₄` (`S = {0, 3}`) because the proof invokes
     `\label{propositionForV-SIsolated}` (`\tilde{G}[\bar{S}]` edgeless) and
     `\label{propositionForDegreeInBarS}` (`d_{\tilde{G}}(w) = 2` on `\bar{S}`), which are only
     known for MPCSs, AND fails even with `3 ≤ |S|`, `\tilde{G}[\bar{S}]` edgeless, and
     `d_{\tilde{G}}(w) = 2` on a 7-vertex tree (`S = {0, 1, 2, 3}`, edges
     `4-0, 4-1, 5-2, 5-3, 4-6, 6-5`) where `\tilde{G}` is disconnected. Including connectedness
     of `\tilde{G}`, edgelessness of `\tilde{G}[\bar{S}]`, and `d_{\tilde{G}}(w) = 2` on
     `\bar{S}` yields a true characterization.
-/

public section

namespace Papers.arxiv_2112_01169

open scoped Matrix

section CommonHelpers

private lemma lapMatrix_mulVec_apply_univ {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (z : W → ℝ) (v : W) :
    (H.lapMatrix ℝ *ᵥ z) v = ∑ u : W, if H.Adj v u then z v - z u else 0 := by
  rw [SimpleGraph.lapMatrix_mulVec_apply', ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext u
  simp [SimpleGraph.mem_neighborFinset]

private lemma card_filter_add_card_filter_not {α : Type*} (s : Finset α)
    (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter fun x ↦ ¬ p x).card = s.card := by
  classical
  have h := congrArg Finset.card (Finset.filter_union_filter_not_eq p s)
  rwa [Finset.card_union_of_disjoint (Finset.disjoint_filter_filter_not s s p)] at h

private lemma isTree_of_connected_of_degree_sum {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hconn : G.Connected)
    (hsum : ∑ v : Fin n, G.degree v = 2 * (n - 1)) (hn : 1 ≤ n) :
    G.IsTree := by
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨hconn, ?_⟩
  have h2 := G.sum_degrees_eq_twice_card_edges
  rw [hsum] at h2
  have hedge : G.edgeFinset.card = n - 1 := by omega
  rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card, hedge,
    Nat.card_eq_fintype_card, Fintype.card_fin]
  omega

private lemma neighborsIn_eq_filter {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (v : V) :
    neighborsIn G S v = S.filter (G.Adj v) := by
  ext u
  simp [mem_neighborsIn_iff, and_comm]

private lemma mem_simplifiedVerts_computable {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (v : V) :
    v ∈ simplifiedVerts G S ↔
      v ∈ S ∨ ((S.filter (G.Adj v)).Nonempty ∧ S.filter (G.Adj v) ≠ S) := by
  rw [mem_simplifiedVerts_iff, neighborsIn_eq_filter]

private lemma degree_simplifiedGraph_eq_filter {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (v : ↥(simplifiedVerts G S)) :
    (simplifiedGraph G S).degree v =
      ((G.neighborFinset v.1).filter fun w ↦
        w ∈ S ∨ ((S.filter (G.Adj w)).Nonempty ∧ S.filter (G.Adj w) ≠ S)).card := by
  classical
  simp only [SimpleGraph.degree]
  refine Finset.card_bij (fun w _ ↦ w.1) (fun w hw ↦ ?_)
    (fun _ _ _ _ h ↦ Subtype.ext h) (fun w hw ↦ ?_)
  · have hadj : G.Adj v.1 w.1 :=
      (simplifiedGraph_adj G S v w).mp ((SimpleGraph.mem_neighborFinset _ v w).mp hw)
    exact Finset.mem_filter.mpr
      ⟨(G.mem_neighborFinset v.1 w.1).mpr hadj, (mem_simplifiedVerts_computable G S w.1).mp w.2⟩
  · obtain ⟨hw_adj, hwV⟩ := Finset.mem_filter.mp hw
    have hadj : G.Adj v.1 w := (G.mem_neighborFinset v.1 w).mp hw_adj
    refine ⟨⟨w, (mem_simplifiedVerts_computable G S w).mpr hwV⟩, ?_, rfl⟩
    exact (SimpleGraph.mem_neighborFinset _ v _).mpr ((simplifiedGraph_adj G S v _).mpr hadj)

private lemma card_simplified_neighbor_inter_compl {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) {v : V} (hv : v ∈ S) :
    ((simplifiedGraph G S).neighborFinset ⟨v, subset_simplifiedVerts G S hv⟩ ∩
        simplifiedCompl G S).card =
      ((G.neighborFinset v).filter fun w ↦ w ∉ S ∧ S.filter (G.Adj w) ≠ S).card := by
  classical
  refine Finset.card_bij (fun w _ ↦ w.1) (fun w hw ↦ ?_)
    (fun _ _ _ _ h ↦ Subtype.ext h) (fun w hw ↦ ?_)
  · obtain ⟨hw_adj, hw_compl⟩ := Finset.mem_inter.mp hw
    have hadj : G.Adj v w.1 :=
      (simplifiedGraph_adj G S _ _).mp ((SimpleGraph.mem_neighborFinset _ _ _).mp hw_adj)
    have hw_notS : w.1 ∉ S := (mem_simplifiedCompl_iff G S w).mp hw_compl
    have hw_ne := (neighborsIn_of_mem_simplifiedCompl G hw_compl).2
    rw [neighborsIn_eq_filter] at hw_ne
    exact Finset.mem_filter.mpr ⟨(G.mem_neighborFinset v w.1).mpr hadj, hw_notS, hw_ne⟩
  · obtain ⟨hw_adj, hw_notS, hw_ne⟩ := Finset.mem_filter.mp hw
    have hadj : G.Adj v w := (G.mem_neighborFinset v w).mp hw_adj
    have hne : (S.filter (G.Adj w)).Nonempty :=
      ⟨v, Finset.mem_filter.mpr ⟨hv, hadj.symm⟩⟩
    have hwV : w ∈ simplifiedVerts G S :=
      (mem_simplifiedVerts_computable G S w).mpr (Or.inr ⟨hne, hw_ne⟩)
    refine ⟨⟨w, hwV⟩, Finset.mem_inter.mpr ⟨?_, ?_⟩, rfl⟩
    · exact (SimpleGraph.mem_neighborFinset _ _ _).mpr ((simplifiedGraph_adj G S _ _).mpr hadj)
    · exact (mem_simplifiedCompl_iff G S _).mpr hw_notS

private lemma neighborsIn_ne_of_simplifiedGraph_connected {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (htree : G.IsTree) {S : Finset V}
    (hcard : 2 ≤ S.card) (hconn : (simplifiedGraph G S).Connected)
    {w : V} (hw : w ∉ S) :
    neighborsIn G S w ≠ S := by
  intro hfull
  obtain ⟨u₁, hu₁, u₂, hu₂, hu₁₂⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
  have hwa : G.Adj w u₁ := ((mem_neighborsIn_iff G S w u₁).mp (hfull.symm ▸ hu₁)).1
  have hwb : G.Adj w u₂ := ((mem_neighborsIn_iff G S w u₂).mp (hfull.symm ▸ hu₂)).1
  have hwV : w ∉ simplifiedVerts G S := by
    rw [mem_simplifiedVerts_iff]
    push Not
    exact ⟨hw, fun _ ↦ hfull⟩
  obtain ⟨q, hq_path⟩ := hconn.exists_isPath
    ⟨u₁, subset_simplifiedVerts G S hu₁⟩ ⟨u₂, subset_simplifiedVerts G S hu₂⟩
  let f : simplifiedGraph G S →g G :=
    ⟨Subtype.val, fun h ↦ (simplifiedGraph_adj G S _ _).mp h⟩
  have hq'_path : (q.map f).IsPath := hq_path.map Subtype.val_injective
  let p₂ : G.Walk u₁ u₂ := SimpleGraph.Walk.cons hwa.symm (SimpleGraph.Walk.cons hwb .nil)
  have hp₂_path : p₂.IsPath := by
    rw [SimpleGraph.Walk.isPath_def]
    simp [p₂, hwa.ne.symm, hu₁₂, hwb.ne]
  have heq : q.map f = p₂ :=
    Subtype.mk.inj (htree.isAcyclic.subsingleton_path u₁ u₂ |>.elim
      ⟨q.map f, hq'_path⟩ ⟨p₂, hp₂_path⟩)
  have hw_in_p₂ : w ∈ p₂.support := by simp [p₂]
  have hw_in_q : w ∈ (q.map f).support := heq ▸ hw_in_p₂
  rw [SimpleGraph.Walk.support_map] at hw_in_q
  obtain ⟨z, _, hzeq⟩ := List.mem_map.mp hw_in_q
  exact hwV (hzeq ▸ z.2)

private lemma neighborsIn_ne_of_isMinimalPerfectCriticalSet_of_three_le_card
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (htree : G.IsTree) {S : Finset V} (hS : IsMinimalPerfectCriticalSet G S)
    (hcard : 3 ≤ S.card) {w : V} (hw : w ∉ S) :
    neighborsIn G S w ≠ S :=
  neighborsIn_ne_of_simplifiedGraph_connected htree (by omega)
    (simplifiedGraph_isTree_of_isMinimalPerfectCriticalSet_of_three_le_card
      htree hS hcard).connected
    hw

end CommonHelpers

section IsolatedVertexInSub

private def propIsoCounterAdjBool (u v : Fin 6) : Bool :=
  let a := min u.1 v.1
  let b := max u.1 v.1
  (a == 0 && b == 1) || (a == 0 && b == 2) || (a == 0 && b == 3) ||
  (a == 3 && b == 4) || (a == 4 && b == 5)

private def propIsoCounterGraph : SimpleGraph (Fin 6) where
  Adj u v := propIsoCounterAdjBool u v = true
  symm := ⟨fun _ _ h ↦ by
    simpa [propIsoCounterAdjBool, Nat.min_comm, Nat.max_comm] using h⟩
  loopless := ⟨fun u h ↦ by fin_cases u <;> simp [propIsoCounterAdjBool] at h⟩

private instance instDecidableRelPropIsoCounterGraphAdj : DecidableRel propIsoCounterGraph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (propIsoCounterAdjBool u v = true))

private lemma propIsoCounterGraph_isTree : propIsoCounterGraph.IsTree := by
  refine isTree_of_connected_of_degree_sum propIsoCounterGraph ⟨fun u v ↦ ?_⟩
    (by decide) (by omega)
  have h0 : ∀ x : Fin 6, propIsoCounterGraph.Reachable 0 x := by
    let adj {a b : Fin 6} (h : propIsoCounterGraph.Adj a b) := SimpleGraph.Adj.reachable h
    have r03 := adj (by decide : propIsoCounterGraph.Adj 0 3)
    have r34 := adj (by decide : propIsoCounterGraph.Adj 3 4)
    intro x; fin_cases x
    exacts [.refl 0, adj (by decide), adj (by decide), r03, r03.trans r34,
      (r03.trans r34).trans (adj (by decide))]
  exact (h0 u).symm.trans (h0 v)

private lemma propIsoCounterGraph_eig_props :
    let S : Finset (Fin 6) := {1, 2, 4}
    let y : Fin 6 → ℝ := fun v ↦ if v = 1 then 1 else if v = 2 then -1 else 0
    IsLaplacianEigenvector propIsoCounterGraph 1 y ∧
      (∀ v ∉ S, y v = 0) ∧
      IsCriticalSet propIsoCounterGraph S ∧
      (∀ u ∈ S, ¬ propIsoCounterGraph.Adj 4 u) ∧
      (simplifiedGraph propIsoCounterGraph S).degree
        ⟨4, subset_simplifiedVerts propIsoCounterGraph S (by decide)⟩ = 2 ∧
      (∀ u ∈ S, ¬ propIsoCounterGraph.Adj 1 u) ∧
      (simplifiedGraph propIsoCounterGraph S).degree
        ⟨1, subset_simplifiedVerts propIsoCounterGraph S (by decide)⟩ = 1 := by
  intro S y
  have hy_eig : IsLaplacianEigenvector propIsoCounterGraph 1 y := by
    rw [isLaplacianEigenvector_iff]
    refine ⟨?_, ?_⟩
    · intro h0
      have h1 := congrFun h0 1
      simp [y] at h1
    · funext v
      rw [lapMatrix_mulVec_apply_univ, Pi.smul_apply, smul_eq_mul, one_mul]
      fin_cases v <;> simp [Fin.sum_univ_six, y, propIsoCounterGraph, propIsoCounterAdjBool]
  have hy_zero : ∀ v ∉ S, y v = 0 := by
    intro v hv
    fin_cases v <;> first | (exfalso; revert hv; decide) | simp [y]
  have hCS : IsCriticalSet propIsoCounterGraph S :=
    (isCriticalSet_iff propIsoCounterGraph S).mpr ⟨by decide, 1, y, hy_eig, hy_zero⟩
  refine ⟨hy_eig, hy_zero, hCS, ?_, ?_, ?_, ?_⟩
  · intro u hu
    fin_cases u <;> first | (exfalso; revert hu; decide) | decide
  · rw [degree_simplifiedGraph_eq_filter]
    decide
  · intro u hu
    fin_cases u <;> first | (exfalso; revert hu; decide) | decide
  · rw [degree_simplifiedGraph_eq_filter]
    decide

/-- Explicit 6-vertex tree counterexample to `\label{PropositonOfIsolatedVertexInG[S]}`:
on `0-1, 0-2, 0-3, 3-4, 4-5` with `S = {1, 2, 4}` and `y = (0, 1, -1, 0, 0, 0)` (`μ = 1`),
`v₀ = 4 ∈ S` is isolated in `G[S]` with degree `2` in `\tilde{G}`, yet `μ ≠ 2`, and `1 ∈ S` is
also isolated in `G[S]` with degree `1 ≠ 2` in `\tilde{G}`. -/
theorem propositionOfIsolatedVertexInGS_counterexample :
    ∃ (G : SimpleGraph (Fin 6)) (_ : DecidableRel G.Adj) (S : Finset (Fin 6))
      (μ : ℝ) (y : Fin 6 → ℝ) (v₀ v₁ : Fin 6) (hv₀ : v₀ ∈ S) (hv₁ : v₁ ∈ S),
      G.IsTree ∧ S ≠ Finset.univ ∧ 2 ≤ S.card ∧
      IsCriticalSet G S ∧ IsLaplacianEigenvector G μ y ∧
      (∀ v ∉ S, y v = 0) ∧
      (∀ u ∈ S, ¬ G.Adj v₀ u) ∧
      (simplifiedGraph G S).degree ⟨v₀, subset_simplifiedVerts G S hv₀⟩ = 2 ∧
      μ ≠ 2 ∧
      (∀ u ∈ S, ¬ G.Adj v₁ u) ∧
      (simplifiedGraph G S).degree ⟨v₁, subset_simplifiedVerts G S hv₁⟩ = 1 := by
  obtain ⟨hy_eig, hy_zero, hCS, h4_iso, h4_deg, h1_iso, h1_deg⟩ := propIsoCounterGraph_eig_props
  exact ⟨propIsoCounterGraph, instDecidableRelPropIsoCounterGraphAdj, {1, 2, 4}, 1,
    fun v ↦ if v = 1 then 1 else if v = 2 then -1 else 0, 4, 1, by decide, by decide,
    propIsoCounterGraph_isTree, by decide, by decide,
    hCS, hy_eig, hy_zero, h4_iso, h4_deg, by norm_num, h1_iso, h1_deg⟩

/-- Disproof of the unamended `\label{PropositonOfIsolatedVertexInG[S]}` (L603–605): merely
assuming `S` is a critical set (rather than a perfect critical set with no universal outside
neighbors) does not force either `μ = d_{\tilde{G}}(v₀)` or equal `\tilde{G}`-degrees among
isolated vertices of `G[S]`. -/
theorem not_propositionOfIsolatedVertexInGS_unamended :
    ¬ (∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.IsTree → 2 ≤ Fintype.card V → ∀ (S : Finset V) (μ : ℝ) (y : V → ℝ),
        IsLaplacianEigenvector G μ y → (∀ v ∉ S, y v = 0) →
        S.Nonempty → S ≠ Finset.univ → 2 ≤ S.card →
        ∀ (v₀ : V) (hv₀ : v₀ ∈ S) (t : ℕ),
          (∀ u ∈ S, ¬ G.Adj v₀ u) →
          (simplifiedGraph G S).degree ⟨v₀, subset_simplifiedVerts G S hv₀⟩ = t →
          μ = (t : ℝ) ∧
            ∀ (v : V) (hv : v ∈ S), (∀ u ∈ S, ¬ G.Adj v u) →
              (simplifiedGraph G S).degree ⟨v, subset_simplifiedVerts G S hv⟩ = t) := by
  intro h
  obtain ⟨hy_eig, hy_zero, _, h4_iso, h4_deg, _, _⟩ := propIsoCounterGraph_eig_props
  have hres := h (Fin 6) propIsoCounterGraph propIsoCounterGraph_isTree (by decide)
    {1, 2, 4} 1 (fun v ↦ if v = 1 then 1 else if v = 2 then -1 else 0) hy_eig hy_zero
    (by decide) (by decide) (by decide) 4 (by decide) 2 h4_iso h4_deg
  norm_num at hres

/-- Sharp repair of `\label{PropositonOfIsolatedVertexInG[S]}` (L603–605): when `y` witnesses
that `S` is a perfect critical set (`y = 0` outside `S` and `y ≠ 0` on `S`), any vertex
`v₀ ∈ S` isolated in `G[S]` satisfies
`μ = d_{\tilde{G}}(v₀) + |{w ∉ S | N_S(w) = S}|`, and every isolated vertex `v ∈ S` of `G[S]` has
the same degree in `\tilde{G}` as `v₀`. -/
theorem eigenvalue_and_degree_of_isolated_in_sub {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (_htree : G.IsTree) {S : Finset V} {μ : ℝ}
    {y : V → ℝ} (hy : IsLaplacianEigenvector G μ y) (hzero : ∀ v ∉ S, y v = 0)
    (hnz : ∀ v ∈ S, y v ≠ 0) {v₀ : V} (hv₀ : v₀ ∈ S) (hv₀_iso : ∀ u ∈ S, ¬ G.Adj v₀ u) :
    μ = ((simplifiedGraph G S).degree ⟨v₀, subset_simplifiedVerts G S hv₀⟩ : ℝ) +
        ((Finset.univ.filter fun w ↦ w ∉ S ∧ neighborsIn G S w = S).card : ℝ) ∧
      ∀ (v : V) (hv : v ∈ S), (∀ u ∈ S, ¬ G.Adj v u) →
        (simplifiedGraph G S).degree ⟨v, subset_simplifiedVerts G S hv⟩ =
          (simplifiedGraph G S).degree ⟨v₀, subset_simplifiedVerts G S hv₀⟩ := by
  classical
  let mSet : Finset V := Finset.univ.filter fun w ↦ w ∉ S ∧ neighborsIn G S w = S
  have hdeg_split : ∀ (v : V) (hv : v ∈ S), (∀ u ∈ S, ¬ G.Adj v u) →
      G.degree v = (simplifiedGraph G S).degree ⟨v, subset_simplifiedVerts G S hv⟩ +
        mSet.card := by
    intro v hv hviso
    have hcard_sum : G.degree v =
        ((G.neighborFinset v).filter (· ∈ simplifiedVerts G S)).card +
          ((G.neighborFinset v).filter (· ∉ simplifiedVerts G S)).card := by
      simp only [SimpleGraph.degree]
      exact (card_filter_add_card_filter_not (G.neighborFinset v) (· ∈ simplifiedVerts G S)).symm
    have h1 : ((G.neighborFinset v).filter (· ∈ simplifiedVerts G S)).card =
        (simplifiedGraph G S).degree ⟨v, subset_simplifiedVerts G S hv⟩ := by
      simp only [SimpleGraph.degree]
      refine Finset.card_bij (fun w hw ↦ ⟨w, (Finset.mem_filter.mp hw).2⟩)
        (fun w hw ↦ ?_) (fun a₁ _ a₂ _ h ↦ congrArg Subtype.val h) (fun w hw ↦ ?_)
      · have hadj : G.Adj v w := (G.mem_neighborFinset v w).mp (Finset.mem_filter.mp hw).1
        exact (SimpleGraph.mem_neighborFinset _ _ _).mpr ((simplifiedGraph_adj G S _ _).mpr hadj)
      · have hadj : G.Adj v w.1 :=
          (simplifiedGraph_adj G S _ _).mp ((SimpleGraph.mem_neighborFinset _ _ _).mp hw)
        exact ⟨w.1, Finset.mem_filter.mpr ⟨(G.mem_neighborFinset v w.1).mpr hadj, w.2⟩, rfl⟩
    have h2 : (G.neighborFinset v).filter (· ∉ simplifiedVerts G S) = mSet := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, G.mem_neighborFinset,
        mem_simplifiedVerts_iff, not_or, not_and_or, mSet]
      constructor
      · rintro ⟨hadj, hwS, hne | hfull⟩
        · exact absurd ⟨v, (mem_neighborsIn_iff G S w v).mpr ⟨hadj.symm, hv⟩⟩ hne
        · exact ⟨hwS, not_ne_iff.mp hfull⟩
      · rintro ⟨hwS, hfull⟩
        have hadj : G.Adj v w :=
          ((mem_neighborsIn_iff G S w v).mp (hfull.symm ▸ hv)).1.symm
        exact ⟨hadj, hwS, Or.inr (not_not.mpr hfull)⟩
    rw [hcard_sum, h1, h2]
  have hmu_eq : ∀ (v : V), v ∈ S → (∀ u ∈ S, ¬ G.Adj v u) → μ = (G.degree v : ℝ) := by
    intro v hv hviso
    have heq := hy.apply_eq v
    have hsum0 : ∑ u ∈ G.neighborFinset v, y u = 0 := by
      refine Finset.sum_eq_zero fun u hu ↦ ?_
      have hadj : G.Adj v u := (G.mem_neighborFinset v u).mp hu
      exact hzero u fun huS ↦ hviso u huS hadj
    rw [hsum0, sub_zero] at heq
    exact (mul_right_cancel₀ (hnz v hv) heq).symm
  have hμv₀ : μ = (G.degree v₀ : ℝ) := hmu_eq v₀ hv₀ hv₀_iso
  refine ⟨?_, fun v hv hviso ↦ ?_⟩
  · rw [hμv₀, hdeg_split v₀ hv₀ hv₀_iso, Nat.cast_add]
  · have hμv : μ = (G.degree v : ℝ) := hmu_eq v hv hviso
    have hdeg_nat : G.degree v = G.degree v₀ :=
      Nat.cast_injective (R := ℝ) (hμv.symm.trans hμv₀)
    have hs1 := hdeg_split v hv hviso
    have hs0 := hdeg_split v₀ hv₀ hv₀_iso
    omega

/-- Under the additional condition that no vertex outside `S` is adjacent to all of `S`, the
eigenvalue of a PCS with an isolated vertex `v₀` in `G[S]` equals `d_{\tilde{G}}(v₀)`. -/
theorem eigenvalue_eq_degree_of_isolated_of_neighborsIn_ne {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (htree : G.IsTree) {S : Finset V} {μ : ℝ}
    {y : V → ℝ} (hy : IsLaplacianEigenvector G μ y) (hzero : ∀ v ∉ S, y v = 0)
    (hnz : ∀ v ∈ S, y v ≠ 0) {v₀ : V} (hv₀ : v₀ ∈ S) (hv₀_iso : ∀ u ∈ S, ¬ G.Adj v₀ u)
    (hno_univ : ∀ w ∉ S, neighborsIn G S w ≠ S) :
    μ = ((simplifiedGraph G S).degree ⟨v₀, subset_simplifiedVerts G S hv₀⟩ : ℝ) := by
  have hmain := (eigenvalue_and_degree_of_isolated_in_sub htree hy hzero hnz hv₀ hv₀_iso).1
  have hemp : (Finset.univ.filter fun w ↦ w ∉ S ∧ neighborsIn G S w = S) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    rintro w _ ⟨hwS, hfull⟩
    exact hno_univ w hwS hfull
  rw [hemp, Finset.card_empty, Nat.cast_zero, add_zero] at hmain
  exact hmain

/-- Corollary of `eigenvalue_and_degree_of_isolated_in_sub` for minimal perfect critical sets
of cardinality at least `3`: the eigenvalue equals `d_{\tilde{G}}(v₀)` without any shift. -/
theorem eigenvalue_eq_degree_of_isMinimalPerfectCriticalSet_of_isolated
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (htree : G.IsTree) {S : Finset V} (hS : IsMinimalPerfectCriticalSet G S)
    (hcard : 3 ≤ S.card) {μ : ℝ} {y : V → ℝ} (hy : IsLaplacianEigenvector G μ y)
    (hzero : ∀ v ∉ S, y v = 0) (hnz : ∀ v ∈ S, y v ≠ 0)
    {v₀ : V} (hv₀ : v₀ ∈ S) (hv₀_iso : ∀ u ∈ S, ¬ G.Adj v₀ u) :
    μ = ((simplifiedGraph G S).degree ⟨v₀, subset_simplifiedVerts G S hv₀⟩ : ℝ) :=
  eigenvalue_eq_degree_of_isolated_of_neighborsIn_ne htree hy hzero hnz hv₀ hv₀_iso
    fun _ hw ↦ neighborsIn_ne_of_isMinimalPerfectCriticalSet_of_three_le_card htree hS hcard hw

end IsolatedVertexInSub

section PendantVertexInSub

/-- **Proposition** (`\label{propositionOfPendentVertex}`, L608–610): If `S` is an MPCS of a tree
`G` and some `v₀ ∈ S` is isolated in `G[S]` with degree `1` in `\tilde{G}`, then for every
pendant vertex `v` of `\tilde{G}`, its unique `\tilde{G}`-neighbor `u` belongs to
`simplifiedCompl G S` (hence `u.1 ∉ S`). -/
theorem simplifiedGraph_pendant_neighbor_mem_simplifiedCompl
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (htree : G.IsTree) {S : Finset V} (hS : IsMinimalPerfectCriticalSet G S)
    (hv₀ : ∃ (v₀ : V) (hv₀ : v₀ ∈ S), (∀ u ∈ S, ¬ G.Adj v₀ u) ∧
      (simplifiedGraph G S).degree ⟨v₀, subset_simplifiedVerts G S hv₀⟩ = 1)
    {v u : ↥(simplifiedVerts G S)} (hv_deg : (simplifiedGraph G S).degree v = 1)
    (huv : (simplifiedGraph G S).Adj u v) :
    u ∈ simplifiedCompl G S := by
  classical
  obtain ⟨v₀, hv₀S, hv₀_iso, hv₀_deg⟩ := hv₀
  have hcard : 3 ≤ S.card := by
    by_contra hlt3
    have hpos : 0 < S.card := Finset.card_pos.mpr ⟨v₀, hv₀S⟩
    have hcompl_empty : simplifiedCompl G S = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro w hw
      have hne := (neighborsIn_of_mem_simplifiedCompl G hw).1
      have hne_S := (neighborsIn_of_mem_simplifiedCompl G hw).2
      have hsub : neighborsIn G S w.1 ⊆ S := fun z hz ↦ ((mem_neighborsIn_iff G S w.1 z).mp hz).2
      have hle_card : (neighborsIn G S w.1).card ≤ S.card := Finset.card_le_card hsub
      have hlt_card : (neighborsIn G S w.1).card < S.card :=
        lt_of_le_of_ne hle_card fun heq ↦ hne_S (Finset.eq_of_subset_of_card_le hsub heq.ge)
      have hcases : S.card = 1 ∨ S.card = 2 := by omega
      rcases hcases with h1 | h2
      · have hpos' : 0 < (neighborsIn G S w.1).card := Finset.card_pos.mpr hne
        omega
      · have hK2 : IsMinimalPerfectCriticalKSet G S 2 :=
          (isMinimalPerfectCriticalKSet_iff G S 2).mpr ⟨hS, h2⟩
        have hN := (isMinimalPerfectCriticalKSet_two_iff htree.connected h2).mp hK2
        have hwS : w.1 ∉ S := (mem_simplifiedCompl_iff G S w).mp hw
        rcases hN w.1 hwS with h0 | hfull
        · obtain ⟨z, hz⟩ := hne
          rw [h0] at hz
          exact Finset.notMem_empty z hz
        · exact hne_S hfull
    have hdeg_pos : 0 < ((simplifiedGraph G S).neighborFinset
        ⟨v₀, subset_simplifiedVerts G S hv₀S⟩).card := by
      simpa only [SimpleGraph.degree] using (by omega : 0 <
        (simplifiedGraph G S).degree ⟨v₀, subset_simplifiedVerts G S hv₀S⟩)
    obtain ⟨w, hw_mem⟩ := Finset.card_pos.mp hdeg_pos
    have hw_adj := (SimpleGraph.mem_neighborFinset _ _ _).mp hw_mem
    have hw_not_compl : w ∉ simplifiedCompl G S := by
      rw [hcompl_empty]
      exact Finset.notMem_empty w
    have hwS : w.1 ∈ S := by
      by_contra hnot
      exact hw_not_compl ((mem_simplifiedCompl_iff G S w).mpr hnot)
    exact hv₀_iso w.1 hwS ((simplifiedGraph_adj G S _ _).mp hw_adj)
  have hPCS : IsPerfectCriticalSet G S := ((isMinimalPerfectCriticalSet_iff G S).mp hS).1
  obtain ⟨_, μ, y, hy, hzero, hnz⟩ := (isPerfectCriticalSet_iff G S).mp hPCS
  have hμ1 : μ = 1 := by
    have h := eigenvalue_eq_degree_of_isMinimalPerfectCriticalSet_of_isolated htree hS hcard
      hy hzero hnz hv₀S hv₀_iso
    rw [hv₀_deg, Nat.cast_one] at h
    exact h
  have hno_univ : ∀ w ∉ S, neighborsIn G S w ≠ S := fun _ hw ↦
    neighborsIn_ne_of_isMinimalPerfectCriticalSet_of_three_le_card htree hS hcard hw
  have hy'_eig : IsLaplacianEigenvector (simplifiedGraph G S) 1 (fun x ↦ y x.1) := by
    have h := isLaplacianEigenvector_simplifiedGraph_of_support hy hzero
    have hemp : (Finset.univ.filter fun w ↦ w ∉ S ∧ neighborsIn G S w = S) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      rintro w _ ⟨hwS, hfull⟩
      exact hno_univ w hwS hfull
    rwa [hemp, Finset.card_empty, Nat.cast_zero, sub_zero, hμ1] at h
  have hneigh_v : (simplifiedGraph G S).neighborFinset v = {u} := by
    obtain ⟨w, hw_adj, hw_uniq⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hv_deg
    have huw : u = w := hw_uniq u huv.symm
    subst huw
    ext z
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
    exact ⟨fun h ↦ hw_uniq z h, fun h ↦ h ▸ hw_adj⟩
  have heq_v := hy'_eig.apply_eq v
  simp only [hv_deg, Nat.cast_one, one_mul, hneigh_v, Finset.sum_singleton] at heq_v
  have hyu : y u.1 = 0 := by linarith
  by_contra hu_not
  have huS : u.1 ∈ S := by
    by_contra hu_notS
    exact hu_not ((mem_simplifiedCompl_iff G S u).mpr hu_notS)
  exact hnz u.1 huS hyu

end PendantVertexInSub

section LaplacianDiagonalPerturbation

private lemma exists_ne_zero_mulVec_lapMatrix_add_diagonal_aux :
    ∀ n : ℕ, ∀ {T : Type*} [Fintype T] [DecidableEq T] [Nonempty T]
      (G : SimpleGraph T) [DecidableRel G.Adj],
      Fintype.card T = n → G.IsTree → ∀ (c : T → ℝ), (∀ i, c i = -1 ∨ c i = 0) →
      ∀ (x : T → ℝ), (∀ i, x i ≠ 0) →
      (G.lapMatrix ℝ + Matrix.diagonal c) *ᵥ x = 0 → ∀ i, c i = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro T _ _ _ G _ hcard htree c hc x hx hmul i
    by_cases hle1 : Fintype.card T ≤ 1
    · have : Subsingleton T := Fintype.card_le_one_iff_subsingleton.mp hle1
      have hrow := congrFun hmul i
      rw [Matrix.add_mulVec, Pi.add_apply, lapMatrix_mulVec_apply_univ, Matrix.mulVec_diagonal,
        Pi.zero_apply] at hrow
      have hsum0 : (∑ u : T, if G.Adj i u then x i - x u else 0) = 0 := by
        refine Finset.sum_eq_zero fun u _ ↦ ?_
        have hiu : i = u := Subsingleton.elim i u
        subst hiu
        simp
      rw [hsum0, zero_add] at hrow
      exact (mul_eq_zero.mp hrow).resolve_right (hx i)
    · have hgt1 : 1 < Fintype.card T := by omega
      have : Nontrivial T := Fintype.one_lt_card_iff_nontrivial.mp hgt1
      obtain ⟨v₁, _, _, hdeg₁, _⟩ := htree.exists_ne_and_degree_eq_one
      obtain ⟨v₂, hadj₁₂, huniq⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hdeg₁
      have hneigh₁ : G.neighborFinset v₁ = {v₂} := by
        ext w
        simp only [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
        exact ⟨fun h ↦ huniq w h, fun h ↦ h ▸ hadj₁₂⟩
      have hrow₁ := congrFun hmul v₁
      rw [Matrix.add_mulVec, Pi.add_apply, SimpleGraph.lapMatrix_mulVec_apply', hneigh₁,
        Finset.sum_singleton, Matrix.mulVec_diagonal, Pi.zero_apply] at hrow₁
      have hcv₁ : c v₁ = 0 := by
        rcases hc v₁ with hneg | hzero
        · rw [hneg] at hrow₁
          have hx₂ : x v₂ = 0 := by linarith
          exact absurd hx₂ (hx v₂)
        · exact hzero
      have hx₁₂ : x v₁ = x v₂ := by
        rw [hcv₁, zero_mul, add_zero] at hrow₁
        linarith
      by_cases hiv₁ : i = v₁
      · exact hiv₁ ▸ hcv₁
      · let T' := ({v₁}ᶜ : Set T)
        let H : SimpleGraph T' := G.induce ({v₁}ᶜ : Set T)
        have hv₂_ne : v₂ ≠ v₁ := hadj₁₂.ne.symm
        let : Nonempty T' := ⟨⟨v₂, hv₂_ne⟩⟩
        have htree' : H.IsTree :=
          ⟨htree.connected.induce_compl_singleton_of_degree_eq_one hdeg₁,
            htree.isAcyclic.induce _⟩
        have hcard_lt : Fintype.card T' < n := by
          have hcomp := Fintype.card_subtype_compl (fun z : T ↦ z = v₁)
          have hsing : Fintype.card {z : T // z = v₁} = 1 := Fintype.card_unique
          have hpos : 0 < Fintype.card T := Fintype.card_pos
          change Fintype.card {z : T // z ∉ ({v₁} : Set T)} < n
          simp only [Set.mem_singleton_iff]
          omega
        let c' : T' → ℝ := fun u ↦ c u.1
        let x' : T' → ℝ := fun u ↦ x u.1
        have hmul' : (H.lapMatrix ℝ + Matrix.diagonal c') *ᵥ x' = 0 := by
          funext u
          rw [Matrix.add_mulVec, Pi.add_apply, lapMatrix_mulVec_apply_univ,
            Matrix.mulVec_diagonal, Pi.zero_apply]
          have hrow_u := congrFun hmul u.1
          rw [Matrix.add_mulVec, Pi.add_apply, lapMatrix_mulVec_apply_univ,
            Matrix.mulVec_diagonal, Pi.zero_apply] at hrow_u
          have hsplit := Finset.add_sum_erase (Finset.univ : Finset T)
            (fun z ↦ if G.Adj u.1 z then x u.1 - x z else 0) (Finset.mem_univ v₁)
          have hterm_v₁ : (if G.Adj u.1 v₁ then x u.1 - x v₁ else 0) = 0 := by
            split_ifs with hadj_uv₁
            · have huv₂ : u.1 = v₂ := huniq u.1 hadj_uv₁.symm
              rw [huv₂, hx₁₂, sub_self]
            · rfl
          have hbij : (∑ z : T', if H.Adj u z then x' u - x' z else 0) =
              ∑ z ∈ Finset.univ.erase v₁, if G.Adj u.1 z then x u.1 - x z else 0 := by
            refine Finset.sum_bij (fun z _ ↦ z.1)
              (fun z _ ↦ Finset.mem_erase.mpr ⟨z.2, Finset.mem_univ _⟩)
              (fun _ _ _ _ h ↦ Subtype.ext h)
              (fun z hz ↦ ⟨⟨z, (Finset.mem_erase.mp hz).1⟩, Finset.mem_univ _, rfl⟩)
              (fun _ _ ↦ rfl)
          rw [← hsplit, hterm_v₁, zero_add, ← hbij] at hrow_u
          exact hrow_u
        exact ih (Fintype.card T') hcard_lt H rfl htree' c' (fun u ↦ hc u.1)
          x' (fun u ↦ hx u.1) hmul' ⟨i, hiv₁⟩

/-- **Lemma** (`\label{LemmaForNeighborInBarSLessThen2}`, L621–630): Let `G` be a finite tree and
`c : T → ℝ` with `c i ∈ {-1, 0}` for all `i`. Then `(L(G) + diag(c)) x = 0` has a nowhere-zero
solution `x : T → ℝ` if and only if `c = 0`. -/
theorem exists_ne_zero_mulVec_lapMatrix_add_diagonal_iff
    {T : Type*} [Fintype T] [DecidableEq T] [Nonempty T]
    (G : SimpleGraph T) [DecidableRel G.Adj] (htree : G.IsTree)
    (c : T → ℝ) (hc : ∀ i, c i = -1 ∨ c i = 0) :
    (∃ x : T → ℝ, (∀ i, x i ≠ 0) ∧ (G.lapMatrix ℝ + Matrix.diagonal c) *ᵥ x = 0) ↔
      ∀ i, c i = 0 := by
  constructor
  · rintro ⟨x, hx, hmul⟩
    exact exists_ne_zero_mulVec_lapMatrix_add_diagonal_aux (Fintype.card T) G rfl htree c hc
      x hx hmul
  · intro hzero
    refine ⟨1, fun _ ↦ one_ne_zero, ?_⟩
    have hc0 : c = 0 := funext hzero
    rw [hc0]
    simp [SimpleGraph.lapMatrix_mulVec_one_eq_zero]

end LaplacianDiagonalPerturbation

section SpecialTreeMPCSCharacterization

private def p3AdjBool (u v : Fin 3) : Bool :=
  (min u.1 v.1 == 0 && max u.1 v.1 == 1) || (min u.1 v.1 == 1 && max u.1 v.1 == 2)

private def p3Graph : SimpleGraph (Fin 3) where
  Adj u v := p3AdjBool u v = true
  symm := ⟨fun _ _ h ↦ by simpa [p3AdjBool, Nat.min_comm, Nat.max_comm] using h⟩
  loopless := ⟨fun u h ↦ by fin_cases u <;> simp [p3AdjBool] at h⟩

private instance instDecidableRelP3GraphAdj : DecidableRel p3Graph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (p3AdjBool u v = true))

private lemma p3Graph_isTree : p3Graph.IsTree := by
  refine isTree_of_connected_of_degree_sum p3Graph ⟨fun u v ↦ ?_⟩ (by decide) (by omega)
  have h1 : ∀ x : Fin 3, p3Graph.Reachable 1 x := by
    intro x
    fin_cases x
    · exact SimpleGraph.Adj.reachable (by decide : p3Graph.Adj 1 0)
    · exact SimpleGraph.Reachable.refl 1
    · exact SimpleGraph.Adj.reachable (by decide : p3Graph.Adj 1 2)
  exact (h1 u).symm.trans (h1 v)

/-- Disproof of the unamended forward direction of `\label{theoremCharacterizationOfS}`
(L682–685): on `P₃` (`Fin 3`, edges `0-1, 1-2`) with `S = {0, 2}`, `S` is an MPCS with isolated
vertex `0` in `G[S]` and `|N_{\tilde{G}}(v) ∩ \bar{S}| ≤ 1` for all `v ∈ S`, yet the
intersection cardinality is `0 ≠ 1`. -/
theorem theoremCharacterizationOfS_mp_unamended_false :
    ¬ (∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.IsTree → 2 ≤ Fintype.card V → ∀ (S : Finset V), S ≠ Finset.univ → 2 ≤ S.card →
        (∃ v₀ ∈ S, ∀ u ∈ S, ¬ G.Adj v₀ u) →
        (∀ (v : V) (hv : v ∈ S),
          ((simplifiedGraph G S).neighborFinset ⟨v, subset_simplifiedVerts G S hv⟩ ∩
            simplifiedCompl G S).card ≤ 1) →
        IsMinimalPerfectCriticalSet G S →
        ∀ (v : V) (hv : v ∈ S),
          ((simplifiedGraph G S).neighborFinset ⟨v, subset_simplifiedVerts G S hv⟩ ∩
            simplifiedCompl G S).card = 1) := by
  intro h
  let S : Finset (Fin 3) := {0, 2}
  have hS_mpcs : IsMinimalPerfectCriticalSet p3Graph S := by
    have hcard : S.card = 2 := by decide
    refine ((isMinimalPerfectCriticalKSet_iff p3Graph S 2).mp
      ((isMinimalPerfectCriticalKSet_two_iff p3Graph_isTree.connected hcard).mpr ?_)).1
    intro v hv
    right
    fin_cases v
    · exfalso; revert hv; decide
    · ext w
      fin_cases w <;> simp [mem_neighborsIn_iff, S, p3Graph, p3AdjBool]
    · exfalso; revert hv; decide
  have hiso : ∃ v₀ ∈ S, ∀ u ∈ S, ¬ p3Graph.Adj v₀ u := by
    refine ⟨0, by decide, fun u hu ↦ ?_⟩
    fin_cases u <;> first | (exfalso; revert hu; decide) | decide
  have hle : ∀ (v : Fin 3) (hv : v ∈ S),
      ((simplifiedGraph p3Graph S).neighborFinset ⟨v, subset_simplifiedVerts p3Graph S hv⟩ ∩
        simplifiedCompl p3Graph S).card ≤ 1 := by
    intro v hv
    rw [card_simplified_neighbor_inter_compl p3Graph S hv]
    fin_cases v <;> first | (exfalso; revert hv; decide) | decide
  have hres := h (Fin 3) p3Graph p3Graph_isTree (by decide) S (by decide) (by decide)
    hiso hle hS_mpcs 0 (by decide)
  rw [card_simplified_neighbor_inter_compl p3Graph S (by decide)] at hres
  revert hres
  decide

private def p4AdjBool (u v : Fin 4) : Bool :=
  let a := min u.1 v.1
  let b := max u.1 v.1
  (a == 0 && b == 1) || (a == 1 && b == 2) || (a == 2 && b == 3)

private def p4Graph : SimpleGraph (Fin 4) where
  Adj u v := p4AdjBool u v = true
  symm := ⟨fun _ _ h ↦ by simpa [p4AdjBool, Nat.min_comm, Nat.max_comm] using h⟩
  loopless := ⟨fun u h ↦ by fin_cases u <;> simp [p4AdjBool] at h⟩

private instance instDecidableRelP4GraphAdj : DecidableRel p4Graph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (p4AdjBool u v = true))

private lemma p4Graph_isTree : p4Graph.IsTree := by
  refine isTree_of_connected_of_degree_sum p4Graph ⟨fun u v ↦ ?_⟩ (by decide) (by omega)
  have h0 : ∀ x : Fin 4, p4Graph.Reachable 0 x := by
    have r01 := SimpleGraph.Adj.reachable (by decide : p4Graph.Adj 0 1)
    have r12 := SimpleGraph.Adj.reachable (by decide : p4Graph.Adj 1 2)
    have r23 := SimpleGraph.Adj.reachable (by decide : p4Graph.Adj 2 3)
    intro x; fin_cases x
    exacts [.refl 0, r01, r01.trans r12, (r01.trans r12).trans r23]
  exact (h0 u).symm.trans (h0 v)

private def sevenTreeAdjBool (u v : Fin 7) : Bool :=
  let a := min u.1 v.1
  let b := max u.1 v.1
  (a == 0 && b == 4) || (a == 1 && b == 4) || (a == 2 && b == 5) ||
  (a == 3 && b == 5) || (a == 4 && b == 6) || (a == 5 && b == 6)

private def sevenTreeGraph : SimpleGraph (Fin 7) where
  Adj u v := sevenTreeAdjBool u v = true
  symm := ⟨fun _ _ h ↦ by simpa [sevenTreeAdjBool, Nat.min_comm, Nat.max_comm] using h⟩
  loopless := ⟨fun u h ↦ by fin_cases u <;> simp [sevenTreeAdjBool] at h⟩

private instance instDecidableRelSevenTreeGraphAdj : DecidableRel sevenTreeGraph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (sevenTreeAdjBool u v = true))

private lemma sevenTreeGraph_isTree : sevenTreeGraph.IsTree := by
  refine isTree_of_connected_of_degree_sum sevenTreeGraph ⟨fun u v ↦ ?_⟩ (by decide) (by omega)
  have h4 : ∀ x : Fin 7, sevenTreeGraph.Reachable 4 x := by
    let adj {a b : Fin 7} (h : sevenTreeGraph.Adj a b) := SimpleGraph.Adj.reachable h
    have r46 := adj (by decide : sevenTreeGraph.Adj 4 6)
    have r65 := adj (by decide : sevenTreeGraph.Adj 6 5)
    intro x; fin_cases x
    exacts [adj (by decide), adj (by decide), (r46.trans r65).trans (adj (by decide)),
      (r46.trans r65).trans (adj (by decide)), .refl 4, r46.trans r65, r46]
  exact (h4 u).symm.trans (h4 v)

/-- Disproof of the unamended backward direction of `\label{theoremCharacterizationOfS}`
(L682–685):
1. On `P₄` (`Fin 4`, `S = {0, 3}`), all unamended `(⇐)` hypotheses hold (even with `\tilde{G}`
   connected), yet `S` is not an MPCS because vertex `1 ∉ S` has `|N_S(1)| = 1`.
2. On the 7-vertex tree (`Fin 7`, edges `4-0, 4-1, 5-2, 5-3, 4-6, 6-5`, `S = {0, 1, 2, 3}`),
   even adding `3 ≤ S.card`, `\tilde{G}[\bar{S}]` edgeless, and `d_{\tilde{G}}(w) = 2` for all
   `w ∈ \bar{S}`, `S` still fails to be an MPCS (as `{0, 1} ⊂ S` is a PCS), showing that
   connectedness of `\tilde{G}` is indispensable. -/
theorem theoremCharacterizationOfS_mpr_unamended_false :
    (¬ ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.IsTree → 2 ≤ Fintype.card V → ∀ (S : Finset V), S ≠ Finset.univ → 2 ≤ S.card →
        (∃ v₀ ∈ S, ∀ u ∈ S, ¬ G.Adj v₀ u) →
        (∀ (v : V) (hv : v ∈ S),
          ((simplifiedGraph G S).neighborFinset ⟨v, subset_simplifiedVerts G S hv⟩ ∩
            simplifiedCompl G S).card = 1) →
        IsMinimalPerfectCriticalSet G S) ∧
    (¬ ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.IsTree → 2 ≤ Fintype.card V → ∀ (S : Finset V), S ≠ Finset.univ → 3 ≤ S.card →
        (∃ v₀ ∈ S, ∀ u ∈ S, ¬ G.Adj v₀ u) →
        (∀ (v : V) (hv : v ∈ S),
          ((simplifiedGraph G S).neighborFinset ⟨v, subset_simplifiedVerts G S hv⟩ ∩
            simplifiedCompl G S).card = 1) →
        (∀ u ∈ simplifiedCompl G S, ∀ w ∈ simplifiedCompl G S,
          ¬ (simplifiedGraph G S).Adj u w) →
        (∀ w ∈ simplifiedCompl G S, (simplifiedGraph G S).degree w = 2) →
        IsMinimalPerfectCriticalSet G S) := by
  refine ⟨?_, ?_⟩
  · intro h
    let S : Finset (Fin 4) := {0, 3}
    have hiso : ∃ v₀ ∈ S, ∀ u ∈ S, ¬ p4Graph.Adj v₀ u := by
      refine ⟨0, by decide, fun u hu ↦ ?_⟩
      fin_cases u <;> first | (exfalso; revert hu; decide) | decide
    have h1 : ∀ (v : Fin 4) (hv : v ∈ S),
        ((simplifiedGraph p4Graph S).neighborFinset ⟨v, subset_simplifiedVerts p4Graph S hv⟩ ∩
          simplifiedCompl p4Graph S).card = 1 := by
      intro v hv
      rw [card_simplified_neighbor_inter_compl p4Graph S hv]
      fin_cases v <;> first | (exfalso; revert hv; decide) | decide
    have hmpcs := h (Fin 4) p4Graph p4Graph_isTree (by decide) S (by decide) (by decide) hiso h1
    have hpcs := ((isMinimalPerfectCriticalSet_iff p4Graph S).mp hmpcs).1
    have hne1 := card_neighborsIn_ne_one_of_isPerfectCriticalSet hpcs (v := 1) (by decide)
    have hcard1 : (neighborsIn p4Graph S 1).card = 1 := by
      rw [neighborsIn_eq_filter]
      decide
    exact hne1 hcard1
  · intro h
    let S : Finset (Fin 7) := {0, 1, 2, 3}
    have hiso : ∃ v₀ ∈ S, ∀ u ∈ S, ¬ sevenTreeGraph.Adj v₀ u := by
      refine ⟨0, by decide, fun u hu ↦ ?_⟩
      fin_cases u <;> first | (exfalso; revert hu; decide) | decide
    have h1 : ∀ (v : Fin 7) (hv : v ∈ S),
        ((simplifiedGraph sevenTreeGraph S).neighborFinset
          ⟨v, subset_simplifiedVerts sevenTreeGraph S hv⟩ ∩
          simplifiedCompl sevenTreeGraph S).card = 1 := by
      intro v hv
      rw [card_simplified_neighbor_inter_compl sevenTreeGraph S hv]
      fin_cases v <;> first | (exfalso; revert hv; decide) | decide
    have hno_adj : ∀ u ∈ simplifiedCompl sevenTreeGraph S,
        ∀ w ∈ simplifiedCompl sevenTreeGraph S,
        ¬ (simplifiedGraph sevenTreeGraph S).Adj u w := by
      have hcheck : ∀ u w : Fin 7,
          (u ∈ S ∨ ((S.filter (sevenTreeGraph.Adj u)).Nonempty ∧
            S.filter (sevenTreeGraph.Adj u) ≠ S)) → u ∉ S →
          (w ∈ S ∨ ((S.filter (sevenTreeGraph.Adj w)).Nonempty ∧
            S.filter (sevenTreeGraph.Adj w) ≠ S)) → w ∉ S →
          ¬ sevenTreeGraph.Adj u w := by
        decide
      intro u hu w hw
      rw [simplifiedGraph_adj]
      exact hcheck u.1 w.1
        ((mem_simplifiedVerts_computable sevenTreeGraph S u.1).mp u.2)
        ((mem_simplifiedCompl_iff sevenTreeGraph S u).mp hu)
        ((mem_simplifiedVerts_computable sevenTreeGraph S w.1).mp w.2)
        ((mem_simplifiedCompl_iff sevenTreeGraph S w).mp hw)
    have hdeg2 : ∀ w ∈ simplifiedCompl sevenTreeGraph S,
        (simplifiedGraph sevenTreeGraph S).degree w = 2 := by
      have hcheck : ∀ w : Fin 7,
          (w ∈ S ∨ ((S.filter (sevenTreeGraph.Adj w)).Nonempty ∧
            S.filter (sevenTreeGraph.Adj w) ≠ S)) → w ∉ S →
          ((sevenTreeGraph.neighborFinset w).filter fun u ↦
            u ∈ S ∨ ((S.filter (sevenTreeGraph.Adj u)).Nonempty ∧
              S.filter (sevenTreeGraph.Adj u) ≠ S)).card = 2 := by
        decide
      intro w hw
      rw [degree_simplifiedGraph_eq_filter]
      exact hcheck w.1
        ((mem_simplifiedVerts_computable sevenTreeGraph S w.1).mp w.2)
        ((mem_simplifiedCompl_iff sevenTreeGraph S w).mp hw)
    have hmpcs := h (Fin 7) sevenTreeGraph sevenTreeGraph_isTree (by decide)
      S (by decide) (by decide) hiso h1 hno_adj hdeg2
    have hmin := ((isMinimalPerfectCriticalSet_iff sevenTreeGraph S).mp hmpcs).2
    let T : Finset (Fin 7) := {0, 1}
    let y : Fin 7 → ℝ := fun v ↦ if v = 0 then 1 else if v = 1 then -1 else 0
    have hTPCS : IsPerfectCriticalSet sevenTreeGraph T := by
      rw [isPerfectCriticalSet_iff]
      refine ⟨by decide, 1, y, (isLaplacianEigenvector_iff sevenTreeGraph 1 y).mpr ⟨?_, ?_⟩,
        ?_, ?_⟩
      · intro h0
        have ha := congrFun h0 0
        simp [y] at ha
      · funext v
        rw [lapMatrix_mulVec_apply_univ, Pi.smul_apply, smul_eq_mul, one_mul]
        fin_cases v <;> simp [Fin.sum_univ_seven, y, sevenTreeGraph, sevenTreeAdjBool]
      · intro v hv
        fin_cases v <;> first | (exfalso; revert hv; decide) | simp [y]
      · intro v hv
        fin_cases v <;> first | (exfalso; revert hv; decide) | simp [y]
    exact hmin T (by decide) hTPCS

private lemma component_lapMatrix_add_compl_mulVec {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V}
    (C : ((simplifiedGraph G S).induce (simplifiedS G S : Set _)).ConnectedComponent)
    [Fintype C] [DecidableRel C.toSimpleGraph.Adj]
    {y : V → ℝ} (hy_zero : ∀ w ∉ S, y w = 0)
    (hno_univ : ∀ w ∉ S, neighborsIn G S w ≠ S) (q : C) :
    (C.toSimpleGraph.lapMatrix ℝ *ᵥ (fun r : C ↦ y r.1.1.1)) q +
        (((simplifiedGraph G S).neighborFinset q.1.1 ∩
          simplifiedCompl G S).card : ℝ) * y q.1.1.1 =
      (G.lapMatrix ℝ *ᵥ y) q.1.1.1 := by
  classical
  let H := (simplifiedGraph G S).induce (simplifiedS G S : Set _)
  let zC : C → ℝ := fun r ↦ y r.1.1.1
  have hqS : q.1.1.1 ∈ S := (mem_simplifiedS_iff G S _).mp (Finset.mem_coe.mp q.1.2)
  rw [lapMatrix_mulVec_apply_univ, SimpleGraph.lapMatrix_mulVec_apply']
  rw [← Finset.sum_filter_add_sum_filter_not (G.neighborFinset q.1.1.1) (· ∈ S)]
  have hpartS : (∑ u : C, if C.toSimpleGraph.Adj q u then zC q - zC u else 0) =
      ∑ w ∈ (G.neighborFinset q.1.1.1).filter (· ∈ S), (y q.1.1.1 - y w) := by
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun u _ ↦ u.1.1.1) (fun u hu ↦ ?_)
      (fun a₁ _ a₂ _ h ↦ Subtype.ext (Subtype.ext (Subtype.ext h)))
      (fun w hw ↦ ?_) (fun _ _ ↦ rfl)
    · have hadj : C.toSimpleGraph.Adj q u := by simpa using (Finset.mem_filter.mp hu).2
      have hadjG : G.Adj q.1.1.1 u.1.1.1 :=
        (simplifiedGraph_adj G S _ _).mp ((C.toSimpleGraph_adj q.2 u.2).mp hadj)
      have huS : u.1.1.1 ∈ S := (mem_simplifiedS_iff G S _).mp (Finset.mem_coe.mp u.1.2)
      exact Finset.mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr hadjG, huS⟩
    · obtain ⟨hw_adj, hwS⟩ := Finset.mem_filter.mp hw
      have hadjG : G.Adj q.1.1.1 w := (G.mem_neighborFinset _ _).mp hw_adj
      let ws : ↥(simplifiedS G S) :=
        ⟨⟨w, subset_simplifiedVerts G S hwS⟩,
          Finset.mem_coe.mpr ((mem_simplifiedS_iff G S _).mpr hwS)⟩
      have hadjH : H.Adj q.1 ws := (simplifiedGraph_adj G S _ _).mpr hadjG
      have hC_eq : H.connectedComponentMk ws = C :=
        (SimpleGraph.ConnectedComponent.sound hadjH.reachable).symm.trans
          ((C.mem_supp_iff q.1).mp q.2)
      have hmem : (⟨ws, (C.mem_supp_iff ws).mpr hC_eq⟩ : C) ∈
          (Finset.univ : Finset C).filter (fun u ↦ C.toSimpleGraph.Adj q u) :=
        Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (C.toSimpleGraph_adj q.2 ((C.mem_supp_iff ws).mpr hC_eq)).mpr hadjH⟩
      exact ⟨⟨ws, (C.mem_supp_iff ws).mpr hC_eq⟩, hmem, rfl⟩
  have hpartNotS :
      ∑ w ∈ (G.neighborFinset q.1.1.1).filter (· ∉ S), (y q.1.1.1 - y w) =
        (((simplifiedGraph G S).neighborFinset q.1.1 ∩ simplifiedCompl G S).card : ℝ) *
          y q.1.1.1 := by
    have hconst :
        ∑ w ∈ (G.neighborFinset q.1.1.1).filter (· ∉ S), (y q.1.1.1 - y w) =
          ∑ _ ∈ (G.neighborFinset q.1.1.1).filter (· ∉ S), y q.1.1.1 := by
      refine Finset.sum_congr rfl fun w hw ↦ ?_
      simp [hy_zero w (Finset.mem_filter.mp hw).2]
    have hcard_eq : ((G.neighborFinset q.1.1.1).filter (· ∉ S)).card =
        ((simplifiedGraph G S).neighborFinset q.1.1 ∩ simplifiedCompl G S).card := by
      have hsub := card_simplified_neighbor_inter_compl G S hqS
      change ((simplifiedGraph G S).neighborFinset ⟨q.1.1.1, _⟩ ∩ simplifiedCompl G S).card =
          ((G.neighborFinset q.1.1.1).filter fun w ↦ w ∉ S ∧ S.filter (G.Adj w) ≠ S).card at hsub
      rw [hsub]
      refine congrArg Finset.card (Finset.filter_congr fun w _ ↦ ?_)
      constructor
      · intro hwS
        refine ⟨hwS, ?_⟩
        rw [← neighborsIn_eq_filter]
        exact hno_univ w hwS
      · exact fun h ↦ h.1
    rw [hconst, Finset.sum_const, nsmul_eq_mul, hcard_eq]
  rw [hpartS, hpartNotS]

private lemma characterization_mp {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (htree : G.IsTree) {S : Finset V} (hcard : 3 ≤ S.card)
    (hiso : ∃ v₀ ∈ S, ∀ u ∈ S, ¬ G.Adj v₀ u)
    (hle : ∀ (v : V) (hv : v ∈ S),
      ((simplifiedGraph G S).neighborFinset ⟨v, subset_simplifiedVerts G S hv⟩ ∩
        simplifiedCompl G S).card ≤ 1)
    (hS : IsMinimalPerfectCriticalSet G S) :
    (∀ (v : V) (hv : v ∈ S),
      ((simplifiedGraph G S).neighborFinset ⟨v, subset_simplifiedVerts G S hv⟩ ∩
        simplifiedCompl G S).card = 1) ∧
    (simplifiedGraph G S).Connected ∧
    (∀ u ∈ simplifiedCompl G S, ∀ w ∈ simplifiedCompl G S, ¬ (simplifiedGraph G S).Adj u w) ∧
    (∀ w ∈ simplifiedCompl G S, (simplifiedGraph G S).degree w = 2) := by
  classical
  have htree_tilde : (simplifiedGraph G S).IsTree :=
    simplifiedGraph_isTree_of_isMinimalPerfectCriticalSet_of_three_le_card htree hS hcard
  have hconn : (simplifiedGraph G S).Connected := htree_tilde.connected
  have hno_adj := simplifiedCompl_adj_false_of_isMinimalPerfectCriticalSet htree hS
  have hdeg2 := simplifiedGraph_degree_eq_two_of_isMinimalPerfectCriticalSet htree hS
  refine ⟨?_, hconn, hno_adj, hdeg2⟩
  obtain ⟨v₀, hv₀S, hv₀_iso⟩ := hiso
  let v₀s : ↥(simplifiedVerts G S) := ⟨v₀, subset_simplifiedVerts G S hv₀S⟩
  have hnontriv_tilde : Nontrivial ↥(simplifiedVerts G S) := by
    refine Fintype.one_lt_card_iff_nontrivial.mp ?_
    have hle_verts : S.card ≤ Fintype.card ↥(simplifiedVerts G S) := by
      rw [Fintype.card_coe]
      exact Finset.card_le_card (subset_simplifiedVerts G S)
    omega
  have hdeg_v₀_pos : 0 < (simplifiedGraph G S).degree v₀s :=
    hconn.preconnected.degree_pos_of_nontrivial v₀s
  have hdeg_v₀_eq_inter :
      (simplifiedGraph G S).degree v₀s =
        ((simplifiedGraph G S).neighborFinset v₀s ∩ simplifiedCompl G S).card := by
    refine congrArg Finset.card ?_
    ext w
    simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, mem_simplifiedCompl_iff,
      iff_self_and]
    intro hadj hwS
    exact hv₀_iso w.1 hwS ((simplifiedGraph_adj G S v₀s w).mp hadj)
  have hdeg_v₀_one : (simplifiedGraph G S).degree v₀s = 1 := by
    have hle0 := hle v₀ hv₀S
    change ((simplifiedGraph G S).neighborFinset v₀s ∩ simplifiedCompl G S).card ≤ 1 at hle0
    omega
  have hPCS : IsPerfectCriticalSet G S := ((isMinimalPerfectCriticalSet_iff G S).mp hS).1
  obtain ⟨_, μ, y, hy, hzero, hnz⟩ := (isPerfectCriticalSet_iff G S).mp hPCS
  have hμ1 : μ = 1 := by
    have h := eigenvalue_eq_degree_of_isMinimalPerfectCriticalSet_of_isolated htree hS hcard
      hy hzero hnz hv₀S hv₀_iso
    change μ = ((simplifiedGraph G S).degree v₀s : ℝ) at h
    rw [hdeg_v₀_one, Nat.cast_one] at h
    exact h
  have hno_univ : ∀ w ∉ S, neighborsIn G S w ≠ S := fun _ hw ↦
    neighborsIn_ne_of_isMinimalPerfectCriticalSet_of_three_le_card htree hS hcard hw
  intro v hv
  let H : SimpleGraph ↥(simplifiedS G S) := (simplifiedGraph G S).induce (simplifiedS G S : Set _)
  let vs : ↥(simplifiedS G S) :=
    ⟨⟨v, subset_simplifiedVerts G S hv⟩, Finset.mem_coe.mpr ((mem_simplifiedS_iff G S _).mpr hv)⟩
  let C : H.ConnectedComponent := H.connectedComponentMk vs
  have hC_tree : C.toSimpleGraph.IsTree :=
    (htree_tilde.isAcyclic.induce _).isTree_connectedComponent C
  let : Nonempty C := ⟨⟨vs, rfl⟩⟩
  let xC : C → ℝ := fun z ↦ y z.1.1.1
  let complCount : ↥(simplifiedVerts G S) → ℕ :=
    fun z ↦ ((simplifiedGraph G S).neighborFinset z ∩ simplifiedCompl G S).card
  let cC : C → ℝ := fun z ↦ (complCount z.1.1 : ℝ) - 1
  have hcC : ∀ z : C, cC z = -1 ∨ cC z = 0 := by
    intro z
    have hzS : z.1.1.1 ∈ S := (mem_simplifiedS_iff G S _).mp (Finset.mem_coe.mp z.1.2)
    have hle_z : complCount z.1.1 ≤ 1 := by simpa [complCount] using hle z.1.1.1 hzS
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle_z with h0 | h1
    · left; simp [cC, h0]
    · right; simp [cC, h1]
  have hxC_nz : ∀ z : C, xC z ≠ 0 := fun z ↦
    hnz z.1.1.1 ((mem_simplifiedS_iff G S _).mp (Finset.mem_coe.mp z.1.2))
  have hmulC : (C.toSimpleGraph.lapMatrix ℝ + Matrix.diagonal cC) *ᵥ xC = 0 := by
    funext z
    rw [Matrix.add_mulVec, Pi.add_apply, Matrix.mulVec_diagonal, Pi.zero_apply]
    have heig := congrFun hy.mulVec_eq z.1.1.1
    rw [← component_lapMatrix_add_compl_mulVec C hzero hno_univ z, Pi.smul_apply, smul_eq_mul,
      hμ1, one_mul] at heig
    change (C.toSimpleGraph.lapMatrix ℝ *ᵥ xC) z + (complCount z.1.1 : ℝ) * xC z = xC z at heig
    change (C.toSimpleGraph.lapMatrix ℝ *ᵥ xC) z + ((complCount z.1.1 : ℝ) - 1) * xC z = 0
    linarith
  have hc0 := (exists_ne_zero_mulVec_lapMatrix_add_diagonal_iff
    C.toSimpleGraph hC_tree cC hcC).mp ⟨xC, hxC_nz, hmulC⟩ ⟨vs, rfl⟩
  have h1 : (complCount vs.1 : ℝ) = 1 := by
    have : cC ⟨vs, rfl⟩ = 0 := hc0
    simp only [cC] at this
    linarith
  exact Nat.cast_injective (R := ℝ) (by simpa [complCount, vs] using h1)

private lemma characterization_mpr_pcs {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (htree : G.IsTree) {S : Finset V}
    (hcard : 3 ≤ S.card) (hiso : ∃ v₀ ∈ S, ∀ u ∈ S, ¬ G.Adj v₀ u)
    (h1 : ∀ (v : V) (hv : v ∈ S),
      ((simplifiedGraph G S).neighborFinset ⟨v, subset_simplifiedVerts G S hv⟩ ∩
        simplifiedCompl G S).card = 1)
    (hconn : (simplifiedGraph G S).Connected)
    (hno_adj : ∀ u ∈ simplifiedCompl G S, ∀ w ∈ simplifiedCompl G S,
      ¬ (simplifiedGraph G S).Adj u w)
    (hdeg2 : ∀ w ∈ simplifiedCompl G S, (simplifiedGraph G S).degree w = 2) :
    IsPerfectCriticalSet G S := by
  classical
  let Gtilde := simplifiedGraph G S
  have htilde_acyc : Gtilde.IsAcyclic := by
    rw [show Gtilde = simplifiedGraph G S from rfl, simplifiedGraph_def]
    exact htree.isAcyclic.induce _
  have htilde_tree : Gtilde.IsTree := ⟨hconn, htilde_acyc⟩
  have hno_univ : ∀ w ∉ S, neighborsIn G S w ≠ S := fun _ hw ↦
    neighborsIn_ne_of_simplifiedGraph_connected htree (by omega) hconn hw
  obtain ⟨v₀, hv₀S, _⟩ := hiso
  let v₀s : ↥(simplifiedVerts G S) := ⟨v₀, subset_simplifiedVerts G S hv₀S⟩
  let p : ∀ x : ↥(simplifiedVerts G S), Gtilde.Walk v₀s x :=
    fun x ↦ (htilde_tree.existsUnique_path v₀s x).choose
  have hp_isPath : ∀ x, (p x).IsPath :=
    fun x ↦ (htilde_tree.existsUnique_path v₀s x).choose_spec.1
  let c : ↥(simplifiedVerts G S) → ℕ :=
    fun x ↦ ((p x).support.filter (fun z ↦ decide (z ∈ simplifiedCompl G S))).length
  have hc_concat : ∀ {a b : ↥(simplifiedVerts G S)} (hadj : Gtilde.Adj a b),
      p b = (p a).concat hadj →
        c b = c a + if b ∈ simplifiedCompl G S then 1 else 0 := by
    intro a b hadj heq
    dsimp only [c]
    rw [heq, SimpleGraph.Walk.support_concat, List.filter_append, List.length_append]
    by_cases hb : b ∈ simplifiedCompl G S
    · simp only [hb, ↓reduceIte, List.filter_cons, decide_true, List.filter_nil,
        List.length_singleton]
    · simp only [hb, ↓reduceIte, add_zero, List.filter_cons, decide_false,
        Bool.false_eq_true, List.filter_nil, List.length_nil]
  have hc_adj_S : ∀ {a b : ↥(simplifiedVerts G S)},
      Gtilde.Adj a b → a ∉ simplifiedCompl G S → b ∉ simplifiedCompl G S → c a = c b := by
    intro a b hadj ha hb
    by_cases ha_in : a ∈ (p b).support
    · have hpb := htilde_tree.isAcyclic.path_concat (hp_isPath a) (hp_isPath b) hadj ha_in
      have hcb := hc_concat hadj hpb
      simp only [hb, ↓reduceIte, add_zero] at hcb
      exact hcb.symm
    · have hb_in : b ∈ (p a).support :=
        htilde_tree.isAcyclic.mem_support_of_ne_mem_support_of_adj_of_isPath
          (hp_isPath a) (hp_isPath b) hadj ha_in
      have hpa := htilde_tree.isAcyclic.path_concat (hp_isPath b) (hp_isPath a) hadj.symm hb_in
      have hca := hc_concat hadj.symm hpa
      simp only [ha, ↓reduceIte, add_zero] at hca
      exact hca
  have hcompl_sum : ∀ w ∈ simplifiedCompl G S,
      ∑ u ∈ Gtilde.neighborFinset w, ((-1 : ℝ) ^ c u) = 0 := by
    intro w hw
    obtain ⟨a, b, hab, hneigh_eq⟩ := Finset.card_eq_two.mp (hdeg2 w hw)
    have haw : Gtilde.Adj w a :=
      (Gtilde.mem_neighborFinset w a).mp (hneigh_eq ▸ Finset.mem_insert_self a {b})
    have hbw : Gtilde.Adj w b :=
      (Gtilde.mem_neighborFinset w b).mp
        (hneigh_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
    have ha_not : a ∉ simplifiedCompl G S := fun ha ↦ hno_adj w hw a ha haw
    have hb_not : b ∉ simplifiedCompl G S := fun hb ↦ hno_adj w hw b hb hbw
    have hnw : v₀s ≠ w := fun heq ↦
      ((mem_simplifiedCompl_iff G S v₀s).not.mpr (not_not.mpr hv₀S)) (heq ▸ hw)
    have hnil : ¬ (p w).Nil := SimpleGraph.Walk.not_nil_of_ne hnw
    have hpen_mem : (p w).penultimate ∈ (p w).support :=
      List.dropLast_subset (p w).support (SimpleGraph.Walk.penultimate_mem_dropLast_support hnil)
    have hpen_in : (p w).penultimate ∈ Gtilde.neighborFinset w :=
      (Gtilde.mem_neighborFinset w _).mpr (SimpleGraph.Walk.adj_penultimate hnil).symm
    rw [hneigh_eq] at hpen_in
    have hstep : ∀ {x y : ↥(simplifiedVerts G S)},
        x ≠ y → Gtilde.Adj w x → Gtilde.Adj w y → y ∉ simplifiedCompl G S →
        (p w).penultimate = x → c y = c x + 1 := by
      intro x y hxy hwx hwy hy_not hpx
      have hx_supp : x ∈ (p w).support := hpx ▸ hpen_mem
      have hpw : p w = (p x).concat hwx.symm :=
        htilde_tree.isAcyclic.path_concat (hp_isPath x) (hp_isPath w) hwx.symm hx_supp
      have hcw := hc_concat hwx.symm hpw
      simp only [hw, ↓reduceIte] at hcw
      have hy_not_supp : y ∉ (p w).support := by
        intro hy_supp
        have hy_pen := htilde_tree.isAcyclic.eq_penultimate_of_adj_end (hp_isPath w) hwy hy_supp
        exact hxy (hy_pen.trans hpx).symm
      have hw_supp : w ∈ (p y).support :=
        htilde_tree.isAcyclic.mem_support_of_ne_mem_support_of_adj_of_isPath
          (hp_isPath y) (hp_isPath w) hwy.symm hy_not_supp
      have hpy : p y = (p w).concat hwy :=
        htilde_tree.isAcyclic.path_concat (hp_isPath w) (hp_isPath y) hwy hw_supp
      have hcy := hc_concat hwy hpy
      simp only [hy_not, ↓reduceIte, add_zero] at hcy
      omega
    have hcases : c b = c a + 1 ∨ c a = c b + 1 := by
      rcases Finset.mem_insert.mp hpen_in with hpa | hpb
      · exact Or.inl (hstep hab haw hbw hb_not hpa)
      · exact Or.inr (hstep hab.symm hbw haw ha_not (Finset.mem_singleton.mp hpb))
    rw [hneigh_eq, Finset.sum_pair hab]
    rcases hcases with hba | hab'
    · rw [hba, pow_succ]; ring
    · rw [hab', pow_succ]; ring
  let y' : ↥(simplifiedVerts G S) → ℝ := fun x ↦ if x.1 ∈ S then (-1 : ℝ) ^ c x else 0
  have hy'_eig : IsLaplacianEigenvector Gtilde 1 y' := by
    rw [isLaplacianEigenvector_iff]
    refine ⟨?_, ?_⟩
    · intro h0
      have hv0 := congrFun h0 v₀s
      simp only [y', v₀s, hv₀S, ↓reduceIte, Pi.zero_apply] at hv0
      exact pow_ne_zero _ (by norm_num) hv0
    · funext x
      rw [SimpleGraph.lapMatrix_mulVec_apply', Pi.smul_apply, smul_eq_mul, one_mul]
      by_cases hxS : x.1 ∈ S
      · have hx_not : x ∉ simplifiedCompl G S :=
          (mem_simplifiedCompl_iff G S x).not.mpr (not_not.mpr hxS)
        have hsplit := Finset.sum_filter_add_sum_filter_not (Gtilde.neighborFinset x)
          (· ∈ simplifiedCompl G S) (f := fun u ↦ y' x - y' u)
        have hfilt1 : (Gtilde.neighborFinset x).filter (· ∈ simplifiedCompl G S) =
            Gtilde.neighborFinset x ∩ simplifiedCompl G S := by
          ext u; simp
        have hpart1 :
            ∑ u ∈ (Gtilde.neighborFinset x).filter (· ∈ simplifiedCompl G S), (y' x - y' u) =
              y' x := by
          rw [hfilt1]
          have hconst :
              ∑ u ∈ Gtilde.neighborFinset x ∩ simplifiedCompl G S, (y' x - y' u) =
                ∑ _ ∈ Gtilde.neighborFinset x ∩ simplifiedCompl G S, y' x := by
            refine Finset.sum_congr rfl fun u hu ↦ ?_
            have hu_notS : u.1 ∉ S :=
              (mem_simplifiedCompl_iff G S u).mp (Finset.mem_inter.mp hu).2
            simp [y', hu_notS]
          rw [hconst, Finset.sum_const, nsmul_eq_mul, h1 x.1 hxS, Nat.cast_one, one_mul]
        have hpart2 :
            ∑ u ∈ (Gtilde.neighborFinset x).filter (· ∉ simplifiedCompl G S),
              (y' x - y' u) = 0 := by
          refine Finset.sum_eq_zero fun u hu ↦ ?_
          obtain ⟨hu_adj, hu_not⟩ := Finset.mem_filter.mp hu
          have hadj : Gtilde.Adj x u := (Gtilde.mem_neighborFinset x u).mp hu_adj
          have huS : u.1 ∈ S := by
            by_contra hnot
            exact hu_not ((mem_simplifiedCompl_iff G S u).mpr hnot)
          have hceq := hc_adj_S hadj hx_not hu_not
          simp [y', hxS, huS, hceq]
        rw [← hsplit, hpart1, hpart2, add_zero]
      · have hx_compl : x ∈ simplifiedCompl G S := (mem_simplifiedCompl_iff G S x).mpr hxS
        have hyx : y' x = 0 := by simp [y', hxS]
        rw [hyx]
        have hsum_eq :
            ∑ u ∈ Gtilde.neighborFinset x, (0 - y' u) =
              - ∑ u ∈ Gtilde.neighborFinset x, ((-1 : ℝ) ^ c u) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun u hu ↦ ?_
          have hu_adj : Gtilde.Adj x u := (Gtilde.mem_neighborFinset x u).mp hu
          have hu_not : u ∉ simplifiedCompl G S := fun hu_c ↦ hno_adj x hx_compl u hu_c hu_adj
          have huS : u.1 ∈ S := by
            by_contra hnot
            exact hu_not ((mem_simplifiedCompl_iff G S u).mpr hnot)
          simp [y', huS]
        rw [hsum_eq, hcompl_sum x hx_compl, neg_zero]
  let y : V → ℝ := fun v ↦ if hv : v ∈ simplifiedVerts G S then y' ⟨v, hv⟩ else 0
  have hy_eig := isLaplacianEigenvector_of_simplifiedGraph_sum_zero hy'_eig
    (fun v hv ↦ by
      have hvS : v.1 ∉ S := fun h ↦ hv ((mem_simplifiedS_iff G S v).mpr h)
      simp [y', hvS])
    (Or.inr hno_univ)
  rw [isPerfectCriticalSet_iff]
  refine ⟨⟨v₀, hv₀S⟩, _, y, hy_eig, ?_, ?_⟩
  · intro v hvS
    dsimp only [y]
    split_ifs with hvV
    · simp [y', hvS]
    · rfl
  · intro v hvS
    have hvV : v ∈ simplifiedVerts G S := subset_simplifiedVerts G S hvS
    simp only [y, hvV, ↓reduceDIte, y', hvS]
    exact pow_ne_zero _ (by norm_num)

private lemma walk_abs_eq_of_laplacian_props {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V} {y' : V → ℝ}
    (hS_eq : ∀ a b : ↥(simplifiedVerts G S),
      (simplifiedGraph G S).Adj a b → a.1 ∈ S → b.1 ∈ S → y' a.1 = y' b.1)
    (hno_adj : ∀ u ∈ simplifiedCompl G S, ∀ w ∈ simplifiedCompl G S,
      ¬ (simplifiedGraph G S).Adj u w)
    (hdeg2 : ∀ w ∈ simplifiedCompl G S, (simplifiedGraph G S).degree w = 2)
    (hcompl_neg : ∀ (w : ↥(simplifiedVerts G S)), w ∈ simplifiedCompl G S →
      ∀ (a b : ↥(simplifiedVerts G S)), a ≠ b →
      (simplifiedGraph G S).neighborFinset w = {a, b} → y' a.1 = - y' b.1) :
    ∀ (n : ℕ) (s t : ↥(simplifiedVerts G S)) (q : (simplifiedGraph G S).Walk s t),
      q.length = n → s.1 ∈ S → t.1 ∈ S → |y' s.1| = |y' t.1| := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro s t q hlen hsS htS
    cases q with
    | nil => rfl
    | @cons _ m _ hadj tail =>
      by_cases hmS : m.1 ∈ S
      · have hsm : y' s.1 = y' m.1 := hS_eq s m hadj hsS hmS
        rw [SimpleGraph.Walk.length_cons] at hlen
        have hmt := ih tail.length (by omega) m t tail rfl hmS htS
        rw [hsm, hmt]
      · have hm_compl : m ∈ simplifiedCompl G S := (mem_simplifiedCompl_iff G S m).mpr hmS
        cases tail with
        | nil => exact absurd htS hmS
        | @cons _ m₂ _ hadj₂ tail₂ =>
          have hm₂_not_compl : m₂ ∉ simplifiedCompl G S := fun h ↦ hno_adj m hm_compl m₂ h hadj₂
          have hm₂S : m₂.1 ∈ S := by
            by_contra hnot
            exact hm₂_not_compl ((mem_simplifiedCompl_iff G S m₂).mpr hnot)
          have hsm₂ : |y' s.1| = |y' m₂.1| := by
            by_cases heq : s = m₂
            · rw [heq]
            · obtain ⟨a, b, hab, hneigh⟩ := Finset.card_eq_two.mp (hdeg2 m hm_compl)
              have hs_in : s ∈ (simplifiedGraph G S).neighborFinset m :=
                (SimpleGraph.mem_neighborFinset _ m s).mpr hadj.symm
              have hm₂_in : m₂ ∈ (simplifiedGraph G S).neighborFinset m :=
                (SimpleGraph.mem_neighborFinset _ m m₂).mpr hadj₂
              rw [hneigh] at hs_in hm₂_in
              have hpair : (simplifiedGraph G S).neighborFinset m = {s, m₂} := by
                rcases Finset.mem_insert.mp hs_in with hsa | hsb <;>
                  rcases Finset.mem_insert.mp hm₂_in with hma | hmb
                · exact absurd (hsa.trans hma.symm) heq
                · rw [hneigh, hsa, Finset.mem_singleton.mp hmb]
                · rw [hneigh, Finset.mem_singleton.mp hsb, hma, Finset.pair_comm]
                · exact absurd ((Finset.mem_singleton.mp hsb).trans
                    (Finset.mem_singleton.mp hmb).symm) heq
              have hneg := hcompl_neg m hm_compl s m₂ heq hpair
              rw [hneg, abs_neg]
          rw [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_cons] at hlen
          have hm₂t := ih tail₂.length (by omega) m₂ t tail₂ rfl hm₂S htS
          exact hsm₂.trans hm₂t

private lemma characterization_mpr_min {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (htree : G.IsTree) {S : Finset V}
    (hcard : 3 ≤ S.card)
    (h1 : ∀ (v : V) (hv : v ∈ S),
      ((simplifiedGraph G S).neighborFinset ⟨v, subset_simplifiedVerts G S hv⟩ ∩
        simplifiedCompl G S).card = 1)
    (hconn : (simplifiedGraph G S).Connected)
    (hno_adj : ∀ u ∈ simplifiedCompl G S, ∀ w ∈ simplifiedCompl G S,
      ¬ (simplifiedGraph G S).Adj u w)
    (hdeg2 : ∀ w ∈ simplifiedCompl G S, (simplifiedGraph G S).degree w = 2)
    {S' : Finset V} (hSS' : S' ⊂ S) (hS' : IsPerfectCriticalSet G S') : False := by
  classical
  let Gtilde := simplifiedGraph G S
  have hno_univ : ∀ w ∉ S, neighborsIn G S w ≠ S := fun _ hw ↦
    neighborsIn_ne_of_simplifiedGraph_connected htree (by omega) hconn hw
  have hnontriv : 2 ≤ Fintype.card V := by
    have := Finset.card_le_univ S
    omega
  obtain ⟨hS'_ne, μ', y', hy', hzero', hnz'⟩ := (isPerfectCriticalSet_iff G S').mp hS'
  have hpend := two_le_card_pendant_of_isCriticalSet_of_isTree htree hnontriv hS'.isCriticalSet
  obtain ⟨p, hp_pend⟩ :=
    Finset.card_pos.mp (by omega : 0 < (S'.filter fun v ↦ G.degree v = 1).card)
  obtain ⟨hpS', hp_deg⟩ := Finset.mem_filter.mp hp_pend
  have hpS : p ∈ S := hSS'.subset hpS'
  have hcompl_p : (Gtilde.neighborFinset ⟨p, subset_simplifiedVerts G S hpS⟩ ∩
      simplifiedCompl G S).card = 1 := h1 p hpS
  obtain ⟨w_p, hw_p_mem⟩ := Finset.card_pos.mp (hcompl_p ▸ Nat.zero_lt_one)
  obtain ⟨hw_p_adj, hw_p_compl⟩ := Finset.mem_inter.mp hw_p_mem
  have hG_pw : G.Adj p w_p.1 :=
    (simplifiedGraph_adj G S _ _).mp ((Gtilde.mem_neighborFinset _ _).mp hw_p_adj)
  have hw_p_notS : w_p.1 ∉ S := (mem_simplifiedCompl_iff G S w_p).mp hw_p_compl
  have hw_p_notS' : w_p.1 ∉ S' := fun h ↦ hw_p_notS (hSS'.subset h)
  have hneigh_p : G.neighborFinset p = {w_p.1} := by
    obtain ⟨z, hz_adj, hz_uniq⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hp_deg
    have hzw : w_p.1 = z := hz_uniq w_p.1 hG_pw
    subst hzw
    ext u
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
    exact ⟨fun h ↦ hz_uniq u h, fun h ↦ h ▸ hz_adj⟩
  have hμ' : μ' = 1 := by
    have heq := hy'.apply_eq p
    rw [hp_deg, Nat.cast_one, hneigh_p, Finset.sum_singleton,
      hzero' w_p.1 hw_p_notS', sub_zero] at heq
    exact (mul_right_cancel₀ (hnz' p hpS') heq).symm
  have hS_eq : ∀ a b : ↥(simplifiedVerts G S),
      Gtilde.Adj a b → a.1 ∈ S → b.1 ∈ S → y' a.1 = y' b.1 := by
    intro a b hadj haS hbS
    let H : SimpleGraph ↥(simplifiedS G S) := Gtilde.induce (simplifiedS G S : Set _)
    let as : ↥(simplifiedS G S) := ⟨a, Finset.mem_coe.mpr ((mem_simplifiedS_iff G S a).mpr haS)⟩
    let bs : ↥(simplifiedS G S) := ⟨b, Finset.mem_coe.mpr ((mem_simplifiedS_iff G S b).mpr hbS)⟩
    let C : H.ConnectedComponent := H.connectedComponentMk as
    let : Nonempty C := ⟨⟨as, rfl⟩⟩
    let zC : C → ℝ := fun q ↦ y' q.1.1.1
    have hlap_zero : C.toSimpleGraph.lapMatrix ℝ *ᵥ zC = 0 := by
      funext q
      rw [Pi.zero_apply]
      have hqS : q.1.1.1 ∈ S := (mem_simplifiedS_iff G S _).mp (Finset.mem_coe.mp q.1.2)
      have heig_q := congrFun hy'.mulVec_eq q.1.1.1
      rw [← component_lapMatrix_add_compl_mulVec C
          (fun w hw ↦ hzero' w fun hw' ↦ hw (hSS'.subset hw')) hno_univ q,
        Pi.smul_apply, smul_eq_mul, hμ', one_mul, h1 q.1.1.1 hqS, Nat.cast_one, one_mul] at heig_q
      change (C.toSimpleGraph.lapMatrix ℝ *ᵥ zC) q + zC q = zC q at heig_q
      linarith
    rw [SimpleGraph.lapMatrix_mulVec_eq_zero_iff_forall_reachable] at hlap_zero
    have hadjH : H.Adj as bs := hadj
    have hC_bs : H.connectedComponentMk bs = C :=
      (SimpleGraph.ConnectedComponent.sound hadjH.reachable).symm
    exact hlap_zero ⟨as, rfl⟩ ⟨bs, (C.mem_supp_iff bs).mpr hC_bs⟩ (C.connected_toSimpleGraph _ _)
  have hcompl_neg : ∀ (w : ↥(simplifiedVerts G S)), w ∈ simplifiedCompl G S →
      ∀ (a b : ↥(simplifiedVerts G S)), a ≠ b → Gtilde.neighborFinset w = {a, b} →
        y' a.1 = - y' b.1 := by
    intro w hw a b hab hneigh
    have hw_notS : w.1 ∉ S := (mem_simplifiedCompl_iff G S w).mp hw
    have hw_notS' : w.1 ∉ S' := fun h ↦ hw_notS (hSS'.subset h)
    have hsum0 := hy'.sum_neighbors_eq_zero (hzero' w.1 hw_notS')
    have hsplit := Finset.sum_filter_add_sum_filter_not (G.neighborFinset w.1)
      (· ∈ simplifiedVerts G S) (f := y')
    have hdrop0 : ∑ u ∈ (G.neighborFinset w.1).filter (· ∉ simplifiedVerts G S), y' u = 0 :=
      Finset.sum_eq_zero fun u hu ↦ hzero' u fun huS' ↦
        (Finset.mem_filter.mp hu).2 (subset_simplifiedVerts G S (hSS'.subset huS'))
    have hkeep : ∑ u ∈ (G.neighborFinset w.1).filter (· ∈ simplifiedVerts G S), y' u =
        y' a.1 + y' b.1 := by
      have hbij : ∑ u ∈ (G.neighborFinset w.1).filter (· ∈ simplifiedVerts G S), y' u =
          ∑ u ∈ Gtilde.neighborFinset w, y' u.1 := by
        refine Finset.sum_bij (fun u hu ↦ ⟨u, (Finset.mem_filter.mp hu).2⟩)
          (fun u hu ↦ (Gtilde.mem_neighborFinset w _).mpr
            ((simplifiedGraph_adj G S _ _).mpr ((G.mem_neighborFinset _ _).mp
              (Finset.mem_filter.mp hu).1)))
          (fun _ _ _ _ h ↦ congrArg Subtype.val h)
          (fun u hu ↦ ⟨u.1, Finset.mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr
            ((simplifiedGraph_adj G S _ _).mp
              ((Gtilde.mem_neighborFinset _ _).mp hu)), u.2⟩, rfl⟩)
          (fun _ _ ↦ rfl)
      rw [hbij, hneigh, Finset.sum_pair hab]
    rw [← hsplit, hdrop0, add_zero, hkeep] at hsum0
    linarith
  have hS_sub : S ⊆ S' := by
    intro x hxS
    obtain ⟨u₀, hu₀S'⟩ := hS'_ne
    have hu₀S : u₀ ∈ S := hSS'.subset hu₀S'
    obtain ⟨q⟩ := hconn ⟨u₀, subset_simplifiedVerts G S hu₀S⟩ ⟨x, subset_simplifiedVerts G S hxS⟩
    have habs := walk_abs_eq_of_laplacian_props hS_eq hno_adj hdeg2 hcompl_neg q.length
      ⟨u₀, subset_simplifiedVerts G S hu₀S⟩ ⟨x, subset_simplifiedVerts G S hxS⟩ q rfl hu₀S hxS
    have hy'x : y' x ≠ 0 := by
      intro hx0
      rw [hx0, abs_zero, abs_eq_zero] at habs
      exact hnz' u₀ hu₀S' habs
    by_contra hxS'
    exact hy'x (hzero' x hxS')
  exact hSS'.not_subset hS_sub

/-- **Sharp repair of Theorem `\label{theoremCharacterizationOfS}`** (L682–685): for a tree `G`
and proper subset `S` of cardinality at least `3` containing an isolated vertex in `G[S]` such
that every `v ∈ S` has at most `1` neighbor in `simplifiedCompl G S`, `S` is a minimal perfect
critical set if and only if every `v ∈ S` has exactly `1` neighbor in `simplifiedCompl G S`,
`simplifiedGraph G S` is connected, `simplifiedCompl G S` is edgeless in `simplifiedGraph G S`,
and every vertex of `simplifiedCompl G S` has degree `2` in `simplifiedGraph G S`. -/
theorem isMinimalPerfectCriticalSet_iff_of_isolated_and_compl_neighbor_le_one
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (htree : G.IsTree) {S : Finset V} (_hproper : S ≠ Finset.univ)
    (hcard : 3 ≤ S.card) (hiso : ∃ v₀ ∈ S, ∀ u ∈ S, ¬ G.Adj v₀ u)
    (hle : ∀ (v : V) (hv : v ∈ S),
      ((simplifiedGraph G S).neighborFinset ⟨v, subset_simplifiedVerts G S hv⟩ ∩
        simplifiedCompl G S).card ≤ 1) :
    IsMinimalPerfectCriticalSet G S ↔
      (∀ (v : V) (hv : v ∈ S),
        ((simplifiedGraph G S).neighborFinset ⟨v, subset_simplifiedVerts G S hv⟩ ∩
          simplifiedCompl G S).card = 1) ∧
      (simplifiedGraph G S).Connected ∧
      (∀ u ∈ simplifiedCompl G S, ∀ w ∈ simplifiedCompl G S, ¬ (simplifiedGraph G S).Adj u w) ∧
      (∀ w ∈ simplifiedCompl G S, (simplifiedGraph G S).degree w = 2) := by
  constructor
  · exact fun hS ↦ characterization_mp htree hcard hiso hle hS
  · rintro ⟨h1, hconn, hno_adj, hdeg2⟩
    refine (isMinimalPerfectCriticalSet_iff G S).mpr
      ⟨characterization_mpr_pcs htree hcard hiso h1 hconn hno_adj hdeg2, ?_⟩
    intro S' hSS' hS'
    exact characterization_mpr_min htree hcard h1 hconn hno_adj hdeg2 hSS' hS'

/-- Alternative form of the repaired characterization replacing `3 ≤ S.card` with
`∀ w ∉ S, neighborsIn G S w ≠ S`. -/
theorem isMinimalPerfectCriticalSet_iff_of_isolated_of_neighborsIn_ne
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (htree : G.IsTree) {S : Finset V} (hproper : S ≠ Finset.univ)
    (hno_univ : ∀ w ∉ S, neighborsIn G S w ≠ S)
    (hiso : ∃ v₀ ∈ S, ∀ u ∈ S, ¬ G.Adj v₀ u)
    (hle : ∀ (v : V) (hv : v ∈ S),
      ((simplifiedGraph G S).neighborFinset ⟨v, subset_simplifiedVerts G S hv⟩ ∩
        simplifiedCompl G S).card ≤ 1) :
    IsMinimalPerfectCriticalSet G S ↔
      (∀ (v : V) (hv : v ∈ S),
        ((simplifiedGraph G S).neighborFinset ⟨v, subset_simplifiedVerts G S hv⟩ ∩
          simplifiedCompl G S).card = 1) ∧
      (simplifiedGraph G S).Connected ∧
      (∀ u ∈ simplifiedCompl G S, ∀ w ∈ simplifiedCompl G S, ¬ (simplifiedGraph G S).Adj u w) ∧
      (∀ w ∈ simplifiedCompl G S, (simplifiedGraph G S).degree w = 2) := by
  have hcard3_of_mpcs : IsMinimalPerfectCriticalSet G S → 3 ≤ S.card := by
    intro hS
    obtain ⟨v₀, hv₀S, _⟩ := hiso
    have hnontriv : 2 ≤ Fintype.card V := by
      by_contra hlt2
      have hcardV : Fintype.card V = 1 := by
        have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨v₀⟩
        omega
      have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
      exact hproper (Finset.eq_univ_of_forall fun x ↦ Subsingleton.elim x v₀ ▸ hv₀S)
    have hPCS := ((isMinimalPerfectCriticalSet_iff G S).mp hS).1
    have hge2 := two_le_card_of_isCriticalSet htree.connected hnontriv hPCS.isCriticalSet
    by_contra hlt3
    have hcard2 : S.card = 2 := by omega
    have hN := (isMinimalPerfectCriticalKSet_two_iff htree.connected hcard2).mp
      ((isMinimalPerfectCriticalKSet_iff G S 2).mpr ⟨hS, hcard2⟩)
    obtain ⟨w₀, hw₀⟩ : ∃ w₀ : V, w₀ ∉ S := by
      by_contra hall
      push Not at hall
      exact hproper (Finset.eq_univ_of_forall hall)
    obtain ⟨q⟩ := htree.connected v₀ w₀
    have hwalk : ∀ {a b : V} (p : G.Walk a b), a ∈ S → b ∉ S → False := by
      intro a b p ha hb
      induction p with
      | nil => exact hb ha
      | @cons x y z hadj tail ih =>
        by_cases hyS : y ∈ S
        · exact ih hyS hb
        · rcases hN y hyS with h0 | hfull
          · have hmem : x ∈ neighborsIn G S y := (mem_neighborsIn_iff G S y x).mpr ⟨hadj.symm, ha⟩
            rw [h0] at hmem
            exact Finset.notMem_empty x hmem
          · exact hno_univ y hyS hfull
    exact hwalk q hv₀S hw₀
  have hcard3_of_rhs :
      ((∀ (v : V) (hv : v ∈ S),
        ((simplifiedGraph G S).neighborFinset ⟨v, subset_simplifiedVerts G S hv⟩ ∩
          simplifiedCompl G S).card = 1) ∧
      (simplifiedGraph G S).Connected ∧
      (∀ u ∈ simplifiedCompl G S, ∀ w ∈ simplifiedCompl G S, ¬ (simplifiedGraph G S).Adj u w) ∧
      (∀ w ∈ simplifiedCompl G S, (simplifiedGraph G S).degree w = 2)) →
      3 ≤ S.card := by
    rintro ⟨h1, _, hno_adj, hdeg2⟩
    obtain ⟨v₀, hv₀S, _⟩ := hiso
    have hcard_p := h1 v₀ hv₀S
    obtain ⟨w, hw_mem⟩ := Finset.card_pos.mp (by rw [hcard_p]; exact Nat.zero_lt_one)
    have hw_compl := (Finset.mem_inter.mp hw_mem).2
    obtain ⟨a, b, hab, hneigh⟩ := Finset.card_eq_two.mp (hdeg2 w hw_compl)
    have ha_adj : (simplifiedGraph G S).Adj w a :=
      (SimpleGraph.mem_neighborFinset _ w a).mp (hneigh ▸ Finset.mem_insert_self a {b})
    have hb_adj : (simplifiedGraph G S).Adj w b :=
      (SimpleGraph.mem_neighborFinset _ w b).mp
        (hneigh ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
    have haS : a.1 ∈ S := by
      by_contra hnot
      exact hno_adj w hw_compl a ((mem_simplifiedCompl_iff G S a).mpr hnot) ha_adj
    have hbS : b.1 ∈ S := by
      by_contra hnot
      exact hno_adj w hw_compl b ((mem_simplifiedCompl_iff G S b).mpr hnot) hb_adj
    have hab_val : a.1 ≠ b.1 := fun h ↦ hab (Subtype.ext h)
    have hsub : ({a.1, b.1} : Finset V) ⊆ S := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz2
      · exact haS
      · exact Finset.mem_singleton.mp hz2 ▸ hbS
    have h2 : 2 ≤ S.card := by
      simpa [Finset.card_pair hab_val] using Finset.card_le_card hsub
    by_contra hlt3
    have hcard2 : S.card = 2 := by omega
    have hpair_S : ({a.1, b.1} : Finset V) = S :=
      Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hab_val, hcard2])
    have hw_notS : w.1 ∉ S := (mem_simplifiedCompl_iff G S w).mp hw_compl
    have hfull : neighborsIn G S w.1 = S := by
      ext z
      rw [mem_neighborsIn_iff]
      refine ⟨fun h ↦ h.2, fun hz ↦ ?_⟩
      have hz' : z ∈ ({a.1, b.1} : Finset V) := hpair_S.symm ▸ hz
      rcases Finset.mem_insert.mp hz' with rfl | hz2
      · exact ⟨(simplifiedGraph_adj G S w a).mp ha_adj, hz⟩
      · exact ⟨Finset.mem_singleton.mp hz2 ▸ (simplifiedGraph_adj G S w b).mp hb_adj, hz⟩
    exact hno_univ w.1 hw_notS hfull
  exact ⟨fun hS ↦ (isMinimalPerfectCriticalSet_iff_of_isolated_and_compl_neighbor_le_one htree
      hproper (hcard3_of_mpcs hS) hiso hle).mp hS,
    fun hrhs ↦ (isMinimalPerfectCriticalSet_iff_of_isolated_and_compl_neighbor_le_one htree
      hproper (hcard3_of_rhs hrhs) hiso hle).mpr hrhs⟩

end SpecialTreeMPCSCharacterization

end Papers.arxiv_2112_01169
