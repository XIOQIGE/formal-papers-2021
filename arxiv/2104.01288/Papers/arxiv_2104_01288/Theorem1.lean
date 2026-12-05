module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chang Liu, Jianping Li, "Distance signless
   Laplacian spectral radius and perfect matching in graphs and bipartite graphs",
   arXiv:2104.01288, https://arxiv.org/abs/2104.01288. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_01288.ClusterJoinBasic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2104_01288.ClusterJoin

/-!
# Spectral Threshold for Perfect Matchings in Connected Graphs

This module formalizes Section 3 (``) of Chang Liu and Jianping Li, *Distance signless
Laplacian spectral radius and perfect matching in graphs and bipartite graphs* (`arXiv:2104.01288`),
under standard Lean axioms.

## Main declarations

- **Cluster-join vertex partition and spectral transfer**:
  `Papers.arxiv_2104_01288.clusterJoinEquivOfDeleteVerts`,
  `Papers.arxiv_2104_01288.clusterJoinEquivOfDeleteVerts_symm_inl_mem`,
  `Papers.arxiv_2104_01288.clusterJoinEquivOfDeleteVerts_symm_inr_mem`,
  `Papers.arxiv_2104_01288.comap_clusterJoinEquivOfDeleteVerts_le`,
  `Papers.arxiv_2104_01288.distSignlessLapSpectralRadius_clusterJoin_le_of_connected`.
- **Main theorem (general-graph spectral condition for a perfect matching)**:
  `Papers.arxiv_2104_01288.hasPerfectMatching_of_distSignlessLapSpectralRadius_lt`,
  `Papers.arxiv_2104_01288.hasPerfectMatching_of_distSignlessLapSpectralRadius_lt_cases`.
- **Sharpness, non-vacuity, and Section 3 proof-step witnesses**:
  `Papers.arxiv_2104_01288.not_exists_isPerfectMatching_clusterJoin_of_lt`,
  `Papers.arxiv_2104_01288.not_exists_isPerfectMatching_fourPrimeGraph`,
  `Papers.arxiv_2104_01288.not_exists_isPerfectMatching_fivePrimeGraph`,
  `Papers.arxiv_2104_01288.sharpness_theorem1_fourPrime`,
  `Papers.arxiv_2104_01288.sharpness_theorem1_fivePrime`,
  `Papers.arxiv_2104_01288.sharpness_theorem1`,
  `Papers.arxiv_2104_01288.nonvacuity_theorem1_completeGraph`,
  `Papers.arxiv_2104_01288.nonvacuity_theorem1_fin4`,
  `Papers.arxiv_2104_01288.nonvacuity_theorem1_fin6`,
  `Papers.arxiv_2104_01288.nonvacuity_theorem1_fin12`,
  `Papers.arxiv_2104_01288.nonvacuity_theorem1_completeBipartite_fin2`,
  `Papers.arxiv_2104_01288.nonvacuity_theorem1_completeBipartite_fin3`,
  `Papers.arxiv_2104_01288.nonvacuity_theorem1_doublePrime_fin12`,
  `Papers.arxiv_2104_01288.counterexample_section3_equal_components`.

## Source correspondence

Corresponds to `main.tex`:
- Section 1 (``) and Section 3 (`\begin{proof}[Proof of Theorem \ref{them1}]`):
  `clusterJoinEquivOfDeleteVerts`, `comap_clusterJoinEquivOfDeleteVerts_le`,
  `hasPerfectMatching_of_distSignlessLapSpectralRadius_lt`,
  `hasPerfectMatching_of_distSignlessLapSpectralRadius_lt_cases`, `sharpness_theorem1`,
  `counterexample_section3_equal_components`.

## Formalization Notes

See `README.md#formalization-notes` §2 regarding the Section 3 (line 215) tie case
`n₁ = n₂` (`counterexample_section3_equal_components`), which does not affect Theorem 1.
-/

@[expose] public section

noncomputable section

open scoped Matrix Polynomial

namespace Papers.arxiv_2104_01288

open SimpleGraph

/-! ### 1. Vertex-Partition Equivalence to `clusterJoin` and Spectral Transfer -/

section VertexPartition

variable {V : Type*} {G : SimpleGraph V}

/-- Bijection between `V` and `Fin S.card ⊕ Σ i : Fin q, Fin (c i).supp.ncard` induced by
a vertex subset `S : Finset V` and an enumeration `c` of the connected components of `G - S`. -/
noncomputable def clusterJoinEquivOfDeleteVerts [Finite V] (S : Finset V) {q : ℕ}
    (c : Fin q ≃ ((⊤ : G.Subgraph).deleteVerts (S : Set V)).coe.ConnectedComponent) :
    V ≃ (Fin S.card ⊕ Σ i : Fin q, Fin (c i).supp.ncard) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let Gsub := (⊤ : G.Subgraph).deleteVerts (S : Set V)
  let H := Gsub.coe
  let eS : S ≃ Fin S.card := Fintype.equivFinOfCardEq (Fintype.card_coe S)
  let eV_split : V ≃ S ⊕ Gsub.verts :=
    { toFun := fun v ↦ if hv : v ∈ S then .inl ⟨v, hv⟩ else .inr ⟨v, ⟨trivial, hv⟩⟩
      invFun := Sum.elim Subtype.val Subtype.val
      left_inv := fun v ↦ by by_cases hv : v ∈ S <;> simp [hv]
      right_inv := by
        rintro (⟨v, hv⟩ | ⟨v, hv⟩)
        · simp [hv]
        · have hvS : v ∉ S := hv.2
          simp [hvS] }
  let eH_sigma : Gsub.verts ≃ Σ i : Fin q, (c i).supp :=
    { toFun := fun x ↦ ⟨c.symm (H.connectedComponentMk x),
        ⟨x, by rw [SimpleGraph.ConnectedComponent.mem_supp_iff, c.apply_symm_apply]⟩⟩
      invFun := fun ⟨_, y⟩ ↦ y.1
      left_inv := fun _ ↦ rfl
      right_inv := by
        rintro ⟨i, ⟨x, hx⟩⟩
        have hi : c.symm (H.connectedComponentMk x) = i := by
          rw [(SimpleGraph.ConnectedComponent.mem_supp_iff (c i) x).mp hx, c.symm_apply_apply]
        exact Sigma.ext hi ((Subtype.heq_iff_coe_eq (fun _ ↦ by dsimp only; rw [hi])).mpr rfl) }
  let eComp : ∀ i : Fin q, (c i).supp ≃ Fin (c i).supp.ncard := fun i ↦
    Fintype.equivFinOfCardEq (Nat.card_eq_fintype_card).symm
  exact eV_split.trans (Equiv.sumCongr eS (eH_sigma.trans (Equiv.sigmaCongrRight eComp)))

/-- Every left-summand index maps back into `S` under `(clusterJoinEquivOfDeleteVerts S c).symm`.
-/
theorem clusterJoinEquivOfDeleteVerts_symm_inl_mem [Finite V] (S : Finset V) {q : ℕ}
    (c : Fin q ≃ ((⊤ : G.Subgraph).deleteVerts (S : Set V)).coe.ConnectedComponent)
    (u : Fin S.card) :
    (clusterJoinEquivOfDeleteVerts S c).symm (.inl u) ∈ S := by
  classical
  unfold clusterJoinEquivOfDeleteVerts
  dsimp only [Equiv.trans_apply, Equiv.sumCongr_symm, Equiv.coe_fn_symm_mk,
    Equiv.sumCongr_apply, Sum.map_inl, Sum.elim_inl]
  exact Subtype.coe_prop _

/-- Every right-summand index `(i, k)` maps back into `(c i).supp` under
`(clusterJoinEquivOfDeleteVerts S c).symm`. -/
theorem clusterJoinEquivOfDeleteVerts_symm_inr_mem [Finite V] (S : Finset V) {q : ℕ}
    (c : Fin q ≃ ((⊤ : G.Subgraph).deleteVerts (S : Set V)).coe.ConnectedComponent)
    (i : Fin q) (k : Fin (c i).supp.ncard) :
    ∃ h : (clusterJoinEquivOfDeleteVerts S c).symm (.inr ⟨i, k⟩) ∈
        ((⊤ : G.Subgraph).deleteVerts (S : Set V)).verts,
      ⟨_, h⟩ ∈ (c i).supp := by
  classical
  unfold clusterJoinEquivOfDeleteVerts
  dsimp only [Equiv.trans_apply, Equiv.sumCongr_symm, Equiv.coe_fn_symm_mk,
    Equiv.sumCongr_apply, Sum.map_inr, Equiv.sigmaCongrRight_symm, Equiv.sigmaCongrRight_apply,
    Sum.elim_inr]
  exact ⟨Subtype.coe_prop _, Subtype.coe_prop _⟩

/-- Relabeling `G` by `clusterJoinEquivOfDeleteVerts S c` yields a spanning subgraph of
`clusterJoin S.card (fun i ↦ (c i).supp.ncard)`. -/
theorem comap_clusterJoinEquivOfDeleteVerts_le [Finite V] (S : Finset V) {q : ℕ}
    (c : Fin q ≃ ((⊤ : G.Subgraph).deleteVerts (S : Set V)).coe.ConnectedComponent) :
    G.comap (clusterJoinEquivOfDeleteVerts S c).symm ≤
      clusterJoin S.card (fun i ↦ (c i).supp.ncard) := by
  intro x y hadj
  rcases x with u | x
  · rcases y with v | y
    · rw [clusterJoin_adj_inl]
      intro huv
      subst huv
      exact G.loopless.irrefl _ hadj
    · exact clusterJoin_adj_inl_inr u y
  · rcases y with v | y
    · exact clusterJoin_adj_inr_inl x v
    · rcases x with ⟨i, k⟩
      rcases y with ⟨j, l⟩
      rw [clusterJoin_adj_inr]
      have hne : (⟨i, k⟩ : Σ m : Fin q, Fin (c m).supp.ncard) ≠ ⟨j, l⟩ := fun heq ↦ by
        have hadj' : G.Adj ((clusterJoinEquivOfDeleteVerts S c).symm (.inr ⟨i, k⟩))
            ((clusterJoinEquivOfDeleteVerts S c).symm (.inr ⟨j, l⟩)) := hadj
        rw [heq] at hadj'
        exact G.loopless.irrefl _ hadj'
      refine ⟨?_, hne⟩
      obtain ⟨hi_vert, hi_supp⟩ := clusterJoinEquivOfDeleteVerts_symm_inr_mem S c i k
      obtain ⟨hj_vert, hj_supp⟩ := clusterJoinEquivOfDeleteVerts_symm_inr_mem S c j l
      have hadj_H : ((⊤ : G.Subgraph).deleteVerts (S : Set V)).coe.Adj
          ⟨(clusterJoinEquivOfDeleteVerts S c).symm (.inr ⟨i, k⟩), hi_vert⟩
          ⟨(clusterJoinEquivOfDeleteVerts S c).symm (.inr ⟨j, l⟩), hj_vert⟩ := by
        change ((⊤ : G.Subgraph).deleteVerts (S : Set V)).Adj _ _
        rw [Subgraph.deleteVerts_adj, Subgraph.top_adj]
        exact ⟨hi_vert.1, hi_vert.2, hj_vert.1, hj_vert.2, hadj⟩
      have hreach : ((⊤ : G.Subgraph).deleteVerts (S : Set V)).coe.Reachable
          ⟨(clusterJoinEquivOfDeleteVerts S c).symm (.inr ⟨i, k⟩), hi_vert⟩
          ⟨(clusterJoinEquivOfDeleteVerts S c).symm (.inr ⟨j, l⟩), hj_vert⟩ :=
        hadj_H.reachable
      have hcomp_eq :
          ((⊤ : G.Subgraph).deleteVerts (S : Set V)).coe.connectedComponentMk
              ⟨(clusterJoinEquivOfDeleteVerts S c).symm (.inr ⟨i, k⟩), hi_vert⟩ =
            ((⊤ : G.Subgraph).deleteVerts (S : Set V)).coe.connectedComponentMk
              ⟨(clusterJoinEquivOfDeleteVerts S c).symm (.inr ⟨j, l⟩), hj_vert⟩ :=
        SimpleGraph.ConnectedComponent.sound hreach
      rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hi_supp hj_supp
      exact c.injective (hi_supp.symm.trans (hcomp_eq.trans hj_supp))

/-- If `G` is connected, then the distance signless Laplacian spectral radius of the cluster-join
majorant `clusterJoin S.card (fun i ↦ (c i).supp.ncard)` is at most
`G.distSignlessLapSpectralRadius`. -/
theorem distSignlessLapSpectralRadius_clusterJoin_le_of_connected [Fintype V] (S : Finset V) {q : ℕ}
    (c : Fin q ≃ ((⊤ : G.Subgraph).deleteVerts (S : Set V)).coe.ConnectedComponent)
    (hconn : G.Connected) :
    (clusterJoin S.card (fun i ↦ (c i).supp.ncard)).distSignlessLapSpectralRadius ≤
      G.distSignlessLapSpectralRadius := by
  let e := clusterJoinEquivOfDeleteVerts S c
  let G' := G.comap e.symm
  let iso : G ≃g G' :=
    { toEquiv := e
      map_rel_iff' := fun {a b} ↦ by
        dsimp only [G']
        rw [SimpleGraph.comap_adj, e.symm_apply_apply, e.symm_apply_apply] }
  have hG'_conn : G'.Connected := iso.connected_iff.mp hconn
  have hle : G' ≤ clusterJoin S.card (fun i ↦ (c i).supp.ncard) :=
    comap_clusterJoinEquivOfDeleteVerts_le S c
  have hanti := distSignlessLapSpectralRadius_anti hG'_conn hle
  rwa [← iso.distSignlessLapSpectralRadius_eq] at hanti

end VertexPartition

/-! ### 2. Main Spectral Condition for a Perfect Matching in Connected Graphs -/

section Theorem1

/-- **General-graph spectral condition for a perfect matching**: if `G` is a connected finite
simple graph of even order `n ≥ 4` satisfying `η₁(G) < matchingThreshold n`, then `G` contains a
perfect matching. -/
theorem hasPerfectMatching_of_distSignlessLapSpectralRadius_lt
    {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (heven : Even (Fintype.card V)) (hn : 4 ≤ Fintype.card V)
    (hspec : G.distSignlessLapSpectralRadius < matchingThreshold (Fintype.card V)) :
    ∃ M : G.Subgraph, M.IsPerfectMatching := by
  by_contra hno
  push Not at hno
  obtain ⟨S, hs, hq, hall_odd⟩ := exists_tutte_violator_all_odd_of_connected hconn hno heven
  obtain ⟨c, hant, hodd, hsum⟩ := exists_sorted_odd_components hall_odd
  let a : Fin (oddComponentCount G S) → ℕ := fun i ↦ (c i).supp.ncard
  have hle_cluster :
      matchingThreshold (Fintype.card V) ≤ (clusterJoin S.card a).distSignlessLapSpectralRadius :=
    matchingThreshold_le_distSignlessLapSpectralRadius_clusterJoin heven hs hq hant hodd hsum
  have hle_G : matchingThreshold (Fintype.card V) ≤ G.distSignlessLapSpectralRadius :=
    hle_cluster.trans (distSignlessLapSpectralRadius_clusterJoin_le_of_connected S c hconn)
  rw [matchingThreshold_eq_min heven hn] at hspec hle_G
  linarith

/-- **Piecewise threshold formulation for a perfect matching**: if `G` is a connected finite simple
graph of even order `n ≥ 4` such that `η₁(G) < θ(n)` when `n = 4` or `12 ≤ n`, and
`η₁(G) < 2n + √(n(n + 2) / 2) - 2` when `n ∈ {6, 8, 10}`, then `G` contains a perfect matching. -/
theorem hasPerfectMatching_of_distSignlessLapSpectralRadius_lt_cases
    {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (heven : Even (Fintype.card V)) (hn : 4 ≤ Fintype.card V)
    (hcase₁ : Fintype.card V = 4 ∨ 12 ≤ Fintype.card V →
      G.distSignlessLapSpectralRadius < theta (Fintype.card V))
    (hcase₂ : Fintype.card V ∈ ({6, 8, 10} : Finset ℕ) →
      G.distSignlessLapSpectralRadius <
        2 * (Fintype.card V : ℝ) +
          Real.sqrt ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) + 2) / 2) - 2) :
    ∃ M : G.Subgraph, M.IsPerfectMatching := by
  refine hasPerfectMatching_of_distSignlessLapSpectralRadius_lt hconn heven hn ?_
  rw [matchingThreshold_def]
  split_ifs with hcond
  · exact hcase₁ hcond
  · rw [bipartiteCliqueThreshold_def]
    refine hcase₂ ?_
    rcases heven with ⟨k, hk⟩
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega

end Theorem1

/-! ### 3. Sharpness and Non-Vacuity Witnesses -/

section Witnesses

private lemma inl_mem_map_inl {s q : ℕ} {a : Fin q → ℕ}
    {S : Finset (Fin s ⊕ Σ i : Fin q, Fin (a i))}
    (hS : S = Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩) (u : Fin s) : Sum.inl u ∈ S := by
  rw [hS]
  exact Finset.mem_map.mpr ⟨u, Finset.mem_univ u, rfl⟩

private lemma inr_mem_deleteInl {s q : ℕ} {a : Fin q → ℕ}
    {S : Finset (Fin s ⊕ Σ i : Fin q, Fin (a i))}
    (hS : S = Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩) (x : Σ i : Fin q, Fin (a i)) :
    Sum.inr x ∈ ((⊤ : (clusterJoin s a).Subgraph).deleteVerts (S : Set _)).verts :=
  ⟨trivial, by rw [hS]; simp⟩

private def deleteInlBlock {s q : ℕ} {a : Fin q → ℕ}
    (S : Finset (Fin s ⊕ Σ i : Fin q, Fin (a i)))
    (hS : S = Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩)
    (u : ((⊤ : (clusterJoin s a).Subgraph).deleteVerts (S : Set _)).verts) : Fin q :=
  match u with
  | ⟨.inr x, _⟩ => x.1
  | ⟨.inl z, hz⟩ => False.elim <| hz.2 (inl_mem_map_inl hS z)

private lemma deleteInlBlock_eq_of_adj {s q : ℕ} {a : Fin q → ℕ}
    {S : Finset (Fin s ⊕ Σ i : Fin q, Fin (a i))}
    (hS : S = Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩)
    {u v : ((⊤ : (clusterJoin s a).Subgraph).deleteVerts (S : Set _)).verts}
    (hadj : ((⊤ : (clusterJoin s a).Subgraph).deleteVerts (S : Set _)).coe.Adj u v) :
    deleteInlBlock S hS u = deleteInlBlock S hS v := by
  rcases u with ⟨u0 | x, hu⟩ <;> rcases v with ⟨v0 | y, hv⟩
  · exact False.elim <| hu.2 (inl_mem_map_inl hS u0)
  · exact False.elim <| hu.2 (inl_mem_map_inl hS u0)
  · exact False.elim <| hv.2 (inl_mem_map_inl hS v0)
  · have hadj' : (clusterJoin s a).Adj (.inr x) (.inr y) :=
      SimpleGraph.Subgraph.coe_adj_sub _ _ _ hadj
    exact (clusterJoin_adj_inr.mp hadj').1

private lemma deleteInlBlock_eq_of_reachable {s q : ℕ} {a : Fin q → ℕ}
    {S : Finset (Fin s ⊕ Σ i : Fin q, Fin (a i))}
    (hS : S = Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩)
    {u v : ((⊤ : (clusterJoin s a).Subgraph).deleteVerts (S : Set _)).verts}
    (hreach : ((⊤ : (clusterJoin s a).Subgraph).deleteVerts (S : Set _)).coe.Reachable u v) :
    deleteInlBlock S hS u = deleteInlBlock S hS v := by
  obtain ⟨p⟩ := hreach
  induction p with
  | nil => rfl
  | cons hadj _ ih => exact (deleteInlBlock_eq_of_adj hS hadj).trans ih

private lemma deleteInl_reachable_base {s q : ℕ} {a : Fin q → ℕ} (ha : ∀ i, 0 < a i)
    {S : Finset (Fin s ⊕ Σ i : Fin q, Fin (a i))}
    (hS : S = Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩)
    (i : Fin q) (k : Fin (a i))
    (hk : Sum.inr ⟨i, k⟩ ∈ ((⊤ : (clusterJoin s a).Subgraph).deleteVerts (S : Set _)).verts) :
    ((⊤ : (clusterJoin s a).Subgraph).deleteVerts (S : Set _)).coe.Reachable
      ⟨.inr ⟨i, k⟩, hk⟩
      ⟨.inr ⟨i, ⟨0, ha i⟩⟩, inr_mem_deleteInl hS ⟨i, ⟨0, ha i⟩⟩⟩ := by
  by_cases hk0 : k.1 = 0
  · have hk_eq : k = ⟨0, ha i⟩ := Fin.ext hk0
    subst hk_eq
    exact SimpleGraph.Reachable.rfl
  · have hadj : ((⊤ : (clusterJoin s a).Subgraph).deleteVerts (S : Set _)).coe.Adj
        ⟨.inr ⟨i, k⟩, hk⟩
        ⟨.inr ⟨i, ⟨0, ha i⟩⟩, inr_mem_deleteInl hS ⟨i, ⟨0, ha i⟩⟩⟩ := by
      change ((⊤ : (clusterJoin s a).Subgraph).deleteVerts (S : Set _)).Adj _ _
      rw [Subgraph.deleteVerts_adj, Subgraph.top_adj]
      refine ⟨hk.1, hk.2, (inr_mem_deleteInl hS _).1, (inr_mem_deleteInl hS _).2, ?_⟩
      rw [clusterJoin_adj_inr]
      refine ⟨rfl, fun h ↦ hk0 ?_⟩
      simpa using congrArg Fin.val (eq_of_heq (Sigma.mk.inj h).2)
    exact hadj.reachable

private lemma deleteInl_comp_injective {s q : ℕ} {a : Fin q → ℕ} (ha : ∀ i, 0 < a i)
    {S : Finset (Fin s ⊕ Σ i : Fin q, Fin (a i))}
    (hS : S = Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩) :
    Function.Injective (fun i : Fin q ↦
      ((⊤ : (clusterJoin s a).Subgraph).deleteVerts (S : Set _)).coe.connectedComponentMk
        ⟨.inr ⟨i, ⟨0, ha i⟩⟩, inr_mem_deleteInl hS ⟨i, ⟨0, ha i⟩⟩⟩) := by
  intro i j hij
  have hreach := SimpleGraph.ConnectedComponent.exact hij
  have hblk := deleteInlBlock_eq_of_reachable hS hreach
  dsimp only [deleteInlBlock] at hblk
  exact hblk

private lemma deleteInl_comp_surjective {s q : ℕ} {a : Fin q → ℕ} (ha : ∀ i, 0 < a i)
    {S : Finset (Fin s ⊕ Σ i : Fin q, Fin (a i))}
    (hS : S = Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩) :
    Function.Surjective (fun i : Fin q ↦
      ((⊤ : (clusterJoin s a).Subgraph).deleteVerts (S : Set _)).coe.connectedComponentMk
        ⟨.inr ⟨i, ⟨0, ha i⟩⟩, inr_mem_deleteInl hS ⟨i, ⟨0, ha i⟩⟩⟩) := by
  intro c
  obtain ⟨⟨v, hv⟩, hvc⟩ := c.nonempty_supp
  rcases v with u0 | ⟨i, k⟩
  · exact False.elim <| hv.2 (inl_mem_map_inl hS u0)
  · refine ⟨i, ?_⟩
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hvc
    exact (SimpleGraph.ConnectedComponent.sound (deleteInl_reachable_base ha hS i k hv)).symm.trans
      hvc

private lemma deleteInl_comp_ncard_eq {s q : ℕ} {a : Fin q → ℕ} (ha : ∀ i, 0 < a i)
    {S : Finset (Fin s ⊕ Σ i : Fin q, Fin (a i))}
    (hS : S = Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩) (i : Fin q) :
    (((⊤ : (clusterJoin s a).Subgraph).deleteVerts (S : Set _)).coe.connectedComponentMk
      ⟨.inr ⟨i, ⟨0, ha i⟩⟩, inr_mem_deleteInl hS ⟨i, ⟨0, ha i⟩⟩⟩).supp.ncard = a i := by
  classical
  let w : ((⊤ : (clusterJoin s a).Subgraph).deleteVerts (S : Set _)).verts :=
    ⟨.inr ⟨i, ⟨0, ha i⟩⟩, inr_mem_deleteInl hS ⟨i, ⟨0, ha i⟩⟩⟩
  let f : Fin (a i) →
      (((⊤ : (clusterJoin s a).Subgraph).deleteVerts (S : Set _)).coe.connectedComponentMk
        w).supp :=
    fun k ↦ ⟨⟨.inr ⟨i, k⟩, inr_mem_deleteInl hS ⟨i, k⟩⟩, by
      rw [SimpleGraph.ConnectedComponent.mem_supp_iff]
      exact SimpleGraph.ConnectedComponent.sound
        (deleteInl_reachable_base ha hS i k (inr_mem_deleteInl hS ⟨i, k⟩))⟩
  have hf_bij : Function.Bijective f := by
    refine ⟨fun k₁ k₂ heq ↦ ?_, ?_⟩
    · have hval := congrArg (fun x ↦ x.1.1) heq
      dsimp only [f] at hval
      exact Fin.ext (congrArg Fin.val (eq_of_heq (Sigma.mk.inj (Sum.inr.inj hval)).2))
    · rintro ⟨⟨u0 | ⟨j, k⟩, hu⟩, hmem⟩
      · exact False.elim <| hu.2 (inl_mem_map_inl hS u0)
      · have hreach := SimpleGraph.ConnectedComponent.exact
          ((SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mp hmem).symm
        have hji : i = j := by
          have hblk := deleteInlBlock_eq_of_reachable hS hreach
          dsimp only [deleteInlBlock, w] at hblk
          exact hblk
        subst hji
        exact ⟨k, rfl⟩
  let e_supp := (Equiv.ofBijective f hf_bij).symm
  rw [← Nat.card_coe_set_eq, Nat.card_congr e_supp, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- If `s < q` and every clique size `a i` is odd, then `clusterJoin s a` has no perfect matching.
-/
theorem not_exists_isPerfectMatching_clusterJoin_of_lt {s q : ℕ} {a : Fin q → ℕ}
    (hsq : s < q) (hodd : ∀ i : Fin q, Odd (a i)) :
    ¬ ∃ M : (clusterJoin s a).Subgraph, M.IsPerfectMatching := by
  classical
  intro hmatch
  let S : Finset (Fin s ⊕ Σ i : Fin q, Fin (a i)) :=
    Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩
  have hS : S = Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩ := rfl
  have hle : oddComponentCount (clusterJoin s a) S ≤ S.card :=
    (tutte_one_factor (clusterJoin s a)).mp hmatch S
  have hScard : S.card = s := by simp [S]
  have ha_pos : ∀ i, 0 < a i := fun i ↦ (hodd i).pos
  let H := ((⊤ : (clusterJoin s a).Subgraph).deleteVerts (S : Set _)).coe
  let comp : Fin q → H.ConnectedComponent := fun i ↦
    H.connectedComponentMk ⟨.inr ⟨i, ⟨0, ha_pos i⟩⟩, inr_mem_deleteInl hS ⟨i, ⟨0, ha_pos i⟩⟩⟩
  have hcomp_inj : Function.Injective comp := deleteInl_comp_injective ha_pos hS
  have hcomp_odd : ∀ i : Fin q, comp i ∈ H.oddComponents := fun i ↦ by
    rw [SimpleGraph.oddComponents, Set.mem_ofPred_eq, deleteInl_comp_ncard_eq ha_pos hS i]
    exact hodd i
  let f : Fin q → H.oddComponents := fun i ↦ ⟨comp i, hcomp_odd i⟩
  have hf_inj : Function.Injective f := fun i j hij ↦ hcomp_inj (congrArg Subtype.val hij)
  have hq_le : q ≤ oddComponentCount (clusterJoin s a) S := by
    rw [oddComponentCount_def]
    change q ≤ Nat.card H.oddComponents
    simpa only [Nat.card_eq_fintype_card, Fintype.card_fin] using
      Nat.card_le_card_of_injective f hf_inj
  omega

/-- For every `4 ≤ n`, `fourPrimeGraph n` (`K_1 ∨ (K_{n - 3} ∪ \overline{K_2})`) has no perfect
matching. -/
theorem not_exists_isPerfectMatching_fourPrimeGraph {n : ℕ} (hn : 4 ≤ n) :
    ¬ ∃ M : (fourPrimeGraph n).Subgraph, M.IsPerfectMatching := by
  rintro ⟨M, hM⟩
  have hcard : Fintype.card (Fin 1 ⊕ Σ i : Fin 3, Fin (doublePrimeSizes n 1 3 i)) = n :=
    card_doublePrimeVert (by omega) (by omega)
  have heven : Even n := hcard ▸ hM.even_card
  have hodd : ∀ i : Fin 3, Odd (doublePrimeSizes n 1 3 i) := by
    intro i
    fin_cases i
    · change Odd (n - 1 - 3 + 1)
      rcases heven with ⟨k, hk⟩
      refine ⟨k - 2, ?_⟩
      omega
    · change Odd 1; decide
    · change Odd 1; decide
  exact not_exists_isPerfectMatching_clusterJoin_of_lt (by omega) hodd ⟨M, hM⟩

/-- For every `s : ℕ`, `fivePrimeGraph s` (`K_s ∨ \overline{K_{s + 2}}`) has no perfect matching.
-/
theorem not_exists_isPerfectMatching_fivePrimeGraph (s : ℕ) :
    ¬ ∃ M : (fivePrimeGraph s).Subgraph, M.IsPerfectMatching :=
  not_exists_isPerfectMatching_clusterJoin_of_lt (by omega) (fun _ ↦ by decide)

/-- **Sharpness in the `n = 4` or `n ≥ 12` regime**: `fourPrimeGraph n` is a connected `n`-vertex
graph with `η₁ = matchingThreshold n = θ(n)` and no perfect matching. -/
theorem sharpness_theorem1_fourPrime {n : ℕ} (hn : n = 4 ∨ 12 ≤ n) :
    let G := fourPrimeGraph n
    G.Connected ∧
      Fintype.card (Fin 1 ⊕ Σ i : Fin 3, Fin (doublePrimeSizes n 1 3 i)) = n ∧
      G.distSignlessLapSpectralRadius = matchingThreshold n ∧
      G.distSignlessLapSpectralRadius = theta n ∧
      ¬ ∃ M : G.Subgraph, M.IsPerfectMatching := by
  have hn4 : 4 ≤ n := by omega
  have hspec : (fourPrimeGraph n).distSignlessLapSpectralRadius = theta n :=
    distSignlessLapSpectralRadius_fourPrimeGraph hn4
  have hthresh : matchingThreshold n = theta n := by
    rw [matchingThreshold_def]
    exact ite_eq_left_iff.mpr fun h ↦ absurd hn h
  exact ⟨connected_fourPrimeGraph n, card_doublePrimeVert (by omega) (by omega),
    hspec.trans hthresh.symm, hspec, not_exists_isPerfectMatching_fourPrimeGraph hn4⟩

/-- **Sharpness in the `n ∈ {6, 8, 10}` regime**: for `s = n / 2 - 1`, `fivePrimeGraph s` is a
connected `n`-vertex graph with `η₁ = matchingThreshold n = 2n + √(n(n + 2) / 2) - 2` and no
perfect matching. -/
theorem sharpness_theorem1_fivePrime {n : ℕ} (hn : n ∈ ({6, 8, 10} : Finset ℕ)) :
    let s := n / 2 - 1
    let G := fivePrimeGraph s
    G.Connected ∧
      Fintype.card (Fin s ⊕ Σ i : Fin (s + 2), Fin ((fun _ : Fin (s + 2) ↦ 1) i)) = n ∧
      G.distSignlessLapSpectralRadius = matchingThreshold n ∧
      G.distSignlessLapSpectralRadius = bipartiteCliqueThreshold n ∧
      ¬ ∃ M : G.Subgraph, M.IsPerfectMatching := by
  dsimp only
  have hn_cases : n = 6 ∨ n = 8 ∨ n = 10 := by
    simpa [Finset.mem_insert, Finset.mem_singleton] using hn
  have hs : 1 ≤ n / 2 - 1 := by omega
  have hn_eq : 2 * (n / 2 - 1) + 2 = n := by omega
  have hnot : ¬ (n = 4 ∨ 12 ≤ n) := by omega
  have hcard : Fintype.card (Fin (n / 2 - 1) ⊕
      Σ i : Fin (n / 2 - 1 + 2), Fin ((fun _ : Fin (n / 2 - 1 + 2) ↦ 1) i)) = n := by
    simp [Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin]
    omega
  have hspec : (fivePrimeGraph (n / 2 - 1)).distSignlessLapSpectralRadius =
      bipartiteCliqueThreshold n := by
    rw [distSignlessLapSpectralRadius_fivePrimeGraph hs, hn_eq]
  have hthresh : matchingThreshold n = bipartiteCliqueThreshold n := by
    rw [matchingThreshold_def]
    exact ite_eq_right_iff.mpr fun h ↦ absurd h hnot
  exact ⟨connected_fivePrimeGraph hs, hcard, hspec.trans hthresh.symm, hspec,
    not_exists_isPerfectMatching_fivePrimeGraph (n / 2 - 1)⟩

/-- **Sharpness across all even orders `n ≥ 4`**: in each regime of the threshold, the extremal
graph (`fourPrimeGraph n` for `n = 4` or `12 ≤ n`, and `fivePrimeGraph (n / 2 - 1)` for
`n ∈ {6, 8, 10}`) is connected of order `n`, attains equality `η₁ = matchingThreshold n`, and
contains no perfect matching. -/
theorem sharpness_theorem1 {n : ℕ} (heven : Even n) (hn : 4 ≤ n) :
    if n = 4 ∨ 12 ≤ n then
      (fourPrimeGraph n).Connected ∧
        Fintype.card (Fin 1 ⊕ Σ i : Fin 3, Fin (doublePrimeSizes n 1 3 i)) = n ∧
        (fourPrimeGraph n).distSignlessLapSpectralRadius = matchingThreshold n ∧
        (fourPrimeGraph n).distSignlessLapSpectralRadius = theta n ∧
        ¬ ∃ M : (fourPrimeGraph n).Subgraph, M.IsPerfectMatching
    else
      let s := n / 2 - 1
      (fivePrimeGraph s).Connected ∧
        Fintype.card (Fin s ⊕ Σ i : Fin (s + 2), Fin ((fun _ : Fin (s + 2) ↦ 1) i)) = n ∧
        (fivePrimeGraph s).distSignlessLapSpectralRadius = matchingThreshold n ∧
        (fivePrimeGraph s).distSignlessLapSpectralRadius = bipartiteCliqueThreshold n ∧
        ¬ ∃ M : (fivePrimeGraph s).Subgraph, M.IsPerfectMatching := by
  split_ifs with hcond
  · exact sharpness_theorem1_fourPrime hcond
  · refine sharpness_theorem1_fivePrime ?_
    rcases heven with ⟨k, hk⟩
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega

private lemma two_mul_pred_lt_bipartiteCliqueThreshold {n : ℕ} (hn : 1 ≤ n) :
    2 * ((n : ℝ) - 1) < bipartiteCliqueThreshold n := by
  rw [bipartiteCliqueThreshold_def]
  have harg : 0 < (n : ℝ) * ((n : ℝ) + 2) / 2 := by
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    positivity
  have hsqrt : 0 < Real.sqrt ((n : ℝ) * ((n : ℝ) + 2) / 2) := Real.sqrt_pos.mpr harg
  linarith

/-- **Uniform non-vacuity witness**: for every even `n ≥ 4`, the complete graph `⊤` on `Fin n` is
connected, satisfies `η₁(⊤) = 2(n - 1) < matchingThreshold n`, and admits a perfect matching. -/
theorem nonvacuity_theorem1_completeGraph {n : ℕ} (heven : Even n) (hn : 4 ≤ n) :
    let G : SimpleGraph (Fin n) := ⊤
    G.Connected ∧
      G.distSignlessLapSpectralRadius = 2 * ((n : ℝ) - 1) ∧
      G.distSignlessLapSpectralRadius < matchingThreshold n ∧
      ∃ M : G.Subgraph, M.IsPerfectMatching := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let G : SimpleGraph (Fin n) := ⊤
  have hconn : G.Connected := SimpleGraph.connected_top
  have hspec_eq : G.distSignlessLapSpectralRadius = 2 * ((n : ℝ) - 1) := by
    simpa [G] using SimpleGraph.distSignlessLapSpectralRadius_top (V := Fin n)
  have hspec_lt : G.distSignlessLapSpectralRadius < matchingThreshold n := by
    rw [hspec_eq, matchingThreshold_def]
    split_ifs with hcond
    · linarith [two_mul_lt_theta hn]
    · exact two_mul_pred_lt_bipartiteCliqueThreshold (by omega)
  have hmatch : ∃ M : G.Subgraph, M.IsPerfectMatching :=
    hasPerfectMatching_of_distSignlessLapSpectralRadius_lt hconn
      (by simpa using heven) (by simpa using hn) (by simpa using hspec_lt)
  exact ⟨hconn, hspec_eq, hspec_lt, hmatch⟩

/-- Concrete non-vacuity witness in the `n = 4` regime on `⊤ : SimpleGraph (Fin 4)`. -/
theorem nonvacuity_theorem1_fin4 :
    let G : SimpleGraph (Fin 4) := ⊤
    G.Connected ∧
      G.distSignlessLapSpectralRadius = 6 ∧
      G.distSignlessLapSpectralRadius < theta 4 ∧
      G.distSignlessLapSpectralRadius < matchingThreshold 4 ∧
      ∃ M : G.Subgraph, M.IsPerfectMatching := by
  obtain ⟨hconn, hspec_eq, hspec_lt, hmatch⟩ :=
    nonvacuity_theorem1_completeGraph (n := 4) (by decide) (by omega)
  have h6 : (⊤ : SimpleGraph (Fin 4)).distSignlessLapSpectralRadius = 6 := by
    rw [hspec_eq]
    norm_num
  have htheta : (⊤ : SimpleGraph (Fin 4)).distSignlessLapSpectralRadius < theta 4 := by
    simpa [matchingThreshold_def] using hspec_lt
  exact ⟨hconn, h6, htheta, hspec_lt, hmatch⟩

/-- Concrete non-vacuity witness in the `n ∈ {6, 8, 10}` regime on `⊤ : SimpleGraph (Fin 6)`. -/
theorem nonvacuity_theorem1_fin6 :
    let G : SimpleGraph (Fin 6) := ⊤
    G.Connected ∧
      G.distSignlessLapSpectralRadius = 10 ∧
      G.distSignlessLapSpectralRadius < bipartiteCliqueThreshold 6 ∧
      G.distSignlessLapSpectralRadius < matchingThreshold 6 ∧
      ∃ M : G.Subgraph, M.IsPerfectMatching := by
  obtain ⟨hconn, hspec_eq, hspec_lt, hmatch⟩ :=
    nonvacuity_theorem1_completeGraph (n := 6) (by decide) (by omega)
  have h10 : (⊤ : SimpleGraph (Fin 6)).distSignlessLapSpectralRadius = 10 := by
    rw [hspec_eq]
    norm_num
  have hbip : (⊤ : SimpleGraph (Fin 6)).distSignlessLapSpectralRadius <
      bipartiteCliqueThreshold 6 := by
    simpa [matchingThreshold_def] using hspec_lt
  exact ⟨hconn, h10, hbip, hspec_lt, hmatch⟩

/-- Concrete non-vacuity witness in the `12 ≤ n` regime on `⊤ : SimpleGraph (Fin 12)`. -/
theorem nonvacuity_theorem1_fin12 :
    let G : SimpleGraph (Fin 12) := ⊤
    G.Connected ∧
      G.distSignlessLapSpectralRadius = 22 ∧
      G.distSignlessLapSpectralRadius < theta 12 ∧
      G.distSignlessLapSpectralRadius < matchingThreshold 12 ∧
      ∃ M : G.Subgraph, M.IsPerfectMatching := by
  obtain ⟨hconn, hspec_eq, hspec_lt, hmatch⟩ :=
    nonvacuity_theorem1_completeGraph (n := 12) (by decide) (by omega)
  have h22 : (⊤ : SimpleGraph (Fin 12)).distSignlessLapSpectralRadius = 22 := by
    rw [hspec_eq]
    norm_num
  have htheta : (⊤ : SimpleGraph (Fin 12)).distSignlessLapSpectralRadius < theta 12 := by
    simpa [matchingThreshold_def] using hspec_lt
  exact ⟨hconn, h22, htheta, hspec_lt, hmatch⟩

private lemma connected_completeBipartiteGraph_fin {m : ℕ} (hm : 1 ≤ m) :
    (completeBipartiteGraph (Fin m) (Fin m)).Connected := by
  let r₀ : Fin m ⊕ Fin m := .inr ⟨0, hm⟩
  let l₀ : Fin m ⊕ Fin m := .inl ⟨0, hm⟩
  have hreach : ∀ u : Fin m ⊕ Fin m, (completeBipartiteGraph (Fin m) (Fin m)).Reachable u r₀ := by
    rintro (i | j)
    · exact (show (completeBipartiteGraph (Fin m) (Fin m)).Adj (.inl i) r₀ by simp [r₀]).reachable
    · have h1 : (completeBipartiteGraph (Fin m) (Fin m)).Adj (.inr j) l₀ := by simp [l₀]
      have h2 : (completeBipartiteGraph (Fin m) (Fin m)).Adj l₀ r₀ := by simp [l₀, r₀]
      exact h1.reachable.trans h2.reachable
  have : Nonempty (Fin m ⊕ Fin m) := ⟨r₀⟩
  exact ⟨fun u v ↦ (hreach u).trans (hreach v).symm⟩

private lemma completeBipartiteGraph_dist_inl_inl {m : ℕ} (hm : 1 ≤ m) (i i' : Fin m) :
    (completeBipartiteGraph (Fin m) (Fin m)).dist (.inl i) (.inl i') =
      if i = i' then 0 else 2 := by
  split_ifs with hii
  · subst hii; simp
  · have h1 : (completeBipartiteGraph (Fin m) (Fin m)).Adj (.inl i) (.inr ⟨0, hm⟩) := by simp
    have h2 : (completeBipartiteGraph (Fin m) (Fin m)).Adj (.inr ⟨0, hm⟩) (.inl i') := by simp
    let p : (completeBipartiteGraph (Fin m) (Fin m)).Walk (.inl i) (.inl i') :=
      Walk.cons h1 (Walk.cons h2 Walk.nil)
    have hle : (completeBipartiteGraph (Fin m) (Fin m)).dist (.inl i) (.inl i') ≤ 2 := by
      simpa [p] using SimpleGraph.dist_le p
    have hgt : 1 < (completeBipartiteGraph (Fin m) (Fin m)).dist (.inl i) (.inl i') :=
      p.reachable.one_lt_dist_of_ne_of_not_adj (by simp [hii]) (by simp)
    omega

private lemma completeBipartiteGraph_dist_inr_inr {m : ℕ} (hm : 1 ≤ m) (j j' : Fin m) :
    (completeBipartiteGraph (Fin m) (Fin m)).dist (.inr j) (.inr j') =
      if j = j' then 0 else 2 := by
  split_ifs with hjj
  · subst hjj; simp
  · have h1 : (completeBipartiteGraph (Fin m) (Fin m)).Adj (.inr j) (.inl ⟨0, hm⟩) := by simp
    have h2 : (completeBipartiteGraph (Fin m) (Fin m)).Adj (.inl ⟨0, hm⟩) (.inr j') := by simp
    let p : (completeBipartiteGraph (Fin m) (Fin m)).Walk (.inr j) (.inr j') :=
      Walk.cons h1 (Walk.cons h2 Walk.nil)
    have hle : (completeBipartiteGraph (Fin m) (Fin m)).dist (.inr j) (.inr j') ≤ 2 := by
      simpa [p] using SimpleGraph.dist_le p
    have hgt : 1 < (completeBipartiteGraph (Fin m) (Fin m)).dist (.inr j) (.inr j') :=
      p.reachable.one_lt_dist_of_ne_of_not_adj (by simp [hjj]) (by simp)
    omega

private lemma distSignlessLapSpectralRadius_completeBipartiteGraph_fin {m : ℕ} (hm : 1 ≤ m) :
    (completeBipartiteGraph (Fin m) (Fin m)).distSignlessLapSpectralRadius =
      6 * (m : ℝ) - 4 := by
  classical
  have : Nonempty (Fin m ⊕ Fin m) := ⟨.inl ⟨0, hm⟩⟩
  have htr : ∀ u : Fin m ⊕ Fin m,
      (completeBipartiteGraph (Fin m) (Fin m)).transmission u = 3 * m - 2 := by
    intro u
    rw [SimpleGraph.transmission_def, Fintype.sum_sum_type]
    rcases u with i | j
    · have hL : ∑ i' : Fin m, (completeBipartiteGraph (Fin m) (Fin m)).dist (.inl i) (.inl i') =
          (m - 1) * 2 := by
        have hc : (∑ i' : Fin m, (completeBipartiteGraph (Fin m) (Fin m)).dist (.inl i) (.inl i')) =
            ∑ i' : Fin m, if i = i' then 0 else 2 :=
          Finset.sum_congr rfl fun i' _ ↦ completeBipartiteGraph_dist_inl_inl hm i i'
        rw [hc, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        have he : ∑ i' ∈ Finset.univ.erase i, (if i = i' then (0 : ℕ) else 2) =
            ∑ _i' ∈ Finset.univ.erase i, 2 :=
          Finset.sum_congr rfl fun i' hi' ↦ by simp [(Finset.mem_erase.mp hi').1.symm]
        rw [he, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
          Fintype.card_fin]
        simp
      have hR : ∑ j' : Fin m, (completeBipartiteGraph (Fin m) (Fin m)).dist (.inl i) (.inr j') =
          m := by
        have hc : (∑ j' : Fin m, (completeBipartiteGraph (Fin m) (Fin m)).dist (.inl i) (.inr j')) =
            ∑ _j' : Fin m, 1 :=
          Finset.sum_congr rfl fun j' _ ↦ SimpleGraph.dist_eq_one_iff_adj.mpr (by simp)
        rw [hc, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
      rw [hL, hR]; omega
    · have hL : ∑ i' : Fin m, (completeBipartiteGraph (Fin m) (Fin m)).dist (.inr j) (.inl i') =
          m := by
        have hc : (∑ i' : Fin m, (completeBipartiteGraph (Fin m) (Fin m)).dist (.inr j) (.inl i')) =
            ∑ _i' : Fin m, 1 :=
          Finset.sum_congr rfl fun i' _ ↦ SimpleGraph.dist_eq_one_iff_adj.mpr (by simp)
        rw [hc, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
      have hR : ∑ j' : Fin m, (completeBipartiteGraph (Fin m) (Fin m)).dist (.inr j) (.inr j') =
          (m - 1) * 2 := by
        have hc : (∑ j' : Fin m, (completeBipartiteGraph (Fin m) (Fin m)).dist (.inr j) (.inr j')) =
            ∑ j' : Fin m, if j = j' then 0 else 2 :=
          Finset.sum_congr rfl fun j' _ ↦ completeBipartiteGraph_dist_inr_inr hm j j'
        rw [hc, ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
        have he : ∑ j' ∈ Finset.univ.erase j, (if j = j' then (0 : ℕ) else 2) =
            ∑ _j' ∈ Finset.univ.erase j, 2 :=
          Finset.sum_congr rfl fun j' hj' ↦ by simp [(Finset.mem_erase.mp hj').1.symm]
        rw [he, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ,
          Fintype.card_fin]
        simp
      rw [hL, hR]; omega
  rw [SimpleGraph.distSignlessLapSpectralRadius_def]
  refine Matrix.realSpectralRadius_eq_of_mulVec_eq_smul
    (completeBipartiteGraph (Fin m) (Fin m)).distSignlessLapMatrix_nonneg (v := 1)
    (fun _ ↦ zero_lt_one) ?_
  ext u
  simp only [SimpleGraph.distSignlessLapMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul,
    Pi.one_apply, mul_one]
  have hsum :
      ∑ v : Fin m ⊕ Fin m, ((completeBipartiteGraph (Fin m) (Fin m)).dist v u : ℝ) * (1 + 1) =
        2 * (((completeBipartiteGraph (Fin m) (Fin m)).transmission u : ℕ) : ℝ) := by
    rw [SimpleGraph.transmission_def, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [SimpleGraph.dist_comm]; ring
  rw [hsum, htr u, Nat.cast_sub (by omega)]
  push_cast
  ring

/-- Non-complete witness in the `n = 4` regime: `K_{2,2}` (`C_4`) is connected, non-complete,
satisfies `η₁(K_{2,2}) = 8 < θ(4)`, and admits a perfect matching. -/
theorem nonvacuity_theorem1_completeBipartite_fin2 :
    let G := completeBipartiteGraph (Fin 2) (Fin 2)
    G.Connected ∧ G ≠ ⊤ ∧
      G.distSignlessLapSpectralRadius = 8 ∧
      G.distSignlessLapSpectralRadius < matchingThreshold 4 ∧
      ∃ M : G.Subgraph, M.IsPerfectMatching := by
  let G := completeBipartiteGraph (Fin 2) (Fin 2)
  have hconn : G.Connected := connected_completeBipartiteGraph_fin (by decide)
  have hne : G ≠ ⊤ := fun h ↦ by
    have hadj : G.Adj (.inl 0) (.inl 1) := h ▸ (by simp : (⊤ : SimpleGraph (Fin 2 ⊕ Fin 2)).Adj _ _)
    simp [G] at hadj
  have h8 : G.distSignlessLapSpectralRadius = 8 := by
    rw [distSignlessLapSpectralRadius_completeBipartiteGraph_fin (by decide)]
    norm_num
  have hlt : G.distSignlessLapSpectralRadius < matchingThreshold 4 := by
    rw [matchingThreshold_def]
    split_ifs with hcond
    · rw [theta_four_eq, h8]
      have hsqrt : (1 : ℝ) < Real.sqrt 3 := by
        calc (1 : ℝ) = Real.sqrt (1 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
          _ < Real.sqrt 3 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      linarith
    · exact absurd (Or.inl rfl) hcond
  have hmatch : ∃ M : G.Subgraph, M.IsPerfectMatching :=
    hasPerfectMatching_of_distSignlessLapSpectralRadius_lt hconn
      (by decide) (by decide) (by simpa using hlt)
  exact ⟨hconn, hne, h8, hlt, hmatch⟩

/-- Non-complete witness in the `n ∈ {6, 8, 10}` regime: `K_{3,3}` is connected, non-complete,
satisfies `η₁(K_{3,3}) = 14 < 10 + √24 = matchingThreshold 6`, and admits a perfect matching. -/
theorem nonvacuity_theorem1_completeBipartite_fin3 :
    let G := completeBipartiteGraph (Fin 3) (Fin 3)
    G.Connected ∧ G ≠ ⊤ ∧
      G.distSignlessLapSpectralRadius = 14 ∧
      G.distSignlessLapSpectralRadius < matchingThreshold 6 ∧
      ∃ M : G.Subgraph, M.IsPerfectMatching := by
  let G := completeBipartiteGraph (Fin 3) (Fin 3)
  have hconn : G.Connected := connected_completeBipartiteGraph_fin (by decide)
  have hne : G ≠ ⊤ := fun h ↦ by
    have hadj : G.Adj (.inl 0) (.inl 1) := h ▸ (by simp : (⊤ : SimpleGraph (Fin 3 ⊕ Fin 3)).Adj _ _)
    simp [G] at hadj
  have h14 : G.distSignlessLapSpectralRadius = 14 := by
    rw [distSignlessLapSpectralRadius_completeBipartiteGraph_fin (by decide)]
    norm_num
  have hlt : G.distSignlessLapSpectralRadius < matchingThreshold 6 := by
    rw [matchingThreshold_def]
    split_ifs with hcond
    · omega
    · rw [bipartiteCliqueThreshold_def, h14]
      have hsqrt : (4 : ℝ) < Real.sqrt ((6 : ℝ) * (6 + 2) / 2) := by
        calc (4 : ℝ) = Real.sqrt (4 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
          _ < Real.sqrt ((6 : ℝ) * (6 + 2) / 2) := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      norm_num at hsqrt ⊢
      linarith
  have hmatch : ∃ M : G.Subgraph, M.IsPerfectMatching :=
    hasPerfectMatching_of_distSignlessLapSpectralRadius_lt hconn
      (by decide) (by decide) (by simpa using hlt)
  exact ⟨hconn, hne, h14, hlt, hmatch⟩

/-- Non-complete witness in the `12 ≤ n` regime: `K_{10} ∨ \overline{K_2}` (`K_{12}` minus one
edge, `doublePrimeGraph 12 10 2`) is connected, non-complete, satisfies `η₁ < 24 < θ(12)`, and
admits a perfect matching. -/
theorem nonvacuity_theorem1_doublePrime_fin12 :
    let G := doublePrimeGraph 12 10 2
    G.Connected ∧ G ≠ ⊤ ∧
      G.distSignlessLapSpectralRadius < matchingThreshold 12 ∧
      ∃ M : G.Subgraph, M.IsPerfectMatching := by
  let G := doublePrimeGraph 12 10 2
  have hconn : G.Connected := connected_doublePrimeGraph (by omega)
  have hne : G ≠ ⊤ := fun h ↦ by
    let u : Fin 10 ⊕ Σ i : Fin 2, Fin (doublePrimeSizes 12 10 2 i) :=
      .inr ⟨⟨0, by decide⟩, ⟨0, by decide⟩⟩
    let v : Fin 10 ⊕ Σ i : Fin 2, Fin (doublePrimeSizes 12 10 2 i) :=
      .inr ⟨⟨1, by decide⟩, ⟨0, by decide⟩⟩
    have huv : u ≠ v := fun heq ↦ by
      have := congrArg Sigma.fst (Sum.inr.inj heq)
      simp at this
    have hadj : G.Adj u v :=
      h ▸ (by simp [huv] : (⊤ : SimpleGraph _).Adj u v)
    dsimp only [G] at hadj
    rw [doublePrimeGraph_def, clusterJoin_adj_inr] at hadj
    have := congrArg Fin.val hadj.1
    simp at this
  have heq : Matrix.IsEquitablePartition (doublePrimePartition 12 10 2)
      (doublePrimeQuotient 12 10 2) (G.distSignlessLapMatrix ℝ) :=
    isEquitablePartition_doublePrimeGraph (by omega) (by omega) (by omega)
  have hsurj : Function.Surjective (doublePrimePartition 12 10 2) :=
    doublePrimePartition_surjective (by omega) (by omega)
  have : Nonempty (Fin 10 ⊕ Σ i : Fin 2, Fin (doublePrimeSizes 12 10 2 i)) := hconn.nonempty
  have hgreat := equitable_isGreatest_isRoot_charpoly hsurj heq
    (G.isSymm_distSignlessLapMatrix ℝ) (SimpleGraph.distSignlessLapMatrix_nonneg G)
  rw [← SimpleGraph.distSignlessLapSpectralRadius_def] at hgreat
  have hchar : (doublePrimeQuotient 12 10 2).charpoly =
      (Polynomial.X - Polynomial.C 10) * (Polynomial.X ^ 2 - Polynomial.C 34 * Polynomial.X +
        Polynomial.C 260) := by
    apply Polynomial.funext
    intro x
    rw [Matrix.eval_charpoly, Matrix.det_fin_three]
    simp only [Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply, Fin.isValue,
      doublePrimeQuotient_apply, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_add,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
    norm_num [Fin.isValue]
    ring
  have hroot : (doublePrimeQuotient 12 10 2).charpoly.IsRoot G.distSignlessLapSpectralRadius :=
    hgreat.1
  change (doublePrimeQuotient 12 10 2).charpoly.eval G.distSignlessLapSpectralRadius = 0 at hroot
  rw [hchar] at hroot
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_C, mul_eq_zero] at hroot
  have hlt24 : G.distSignlessLapSpectralRadius < 24 := by
    rcases hroot with h10 | hquad
    · linarith
    · nlinarith
  have hlt : G.distSignlessLapSpectralRadius < matchingThreshold 12 := by
    rw [matchingThreshold_def]
    split_ifs with hcond
    · have h24 : (24 : ℝ) < theta 12 := by
        have h := two_mul_lt_theta (n := 12) (by omega)
        norm_num at h
        exact h
      exact lt_trans hlt24 h24
    · omega
  have hcard : Fintype.card (Fin 10 ⊕ Σ i : Fin 2, Fin (doublePrimeSizes 12 10 2 i)) = 12 :=
    card_doublePrimeVert (by omega) (by omega)
  have heven : Even (Fintype.card (Fin 10 ⊕ Σ i : Fin 2, Fin (doublePrimeSizes 12 10 2 i))) := by
    rw [hcard]
    decide
  have h4 : 4 ≤ Fintype.card (Fin 10 ⊕ Σ i : Fin 2, Fin (doublePrimeSizes 12 10 2 i)) := by omega
  have hspec' : G.distSignlessLapSpectralRadius <
      matchingThreshold (Fintype.card (Fin 10 ⊕ Σ i : Fin 2, Fin (doublePrimeSizes 12 10 2 i))) :=
    by rwa [hcard]
  have hmatch : ∃ M : G.Subgraph, M.IsPerfectMatching :=
    hasPerfectMatching_of_distSignlessLapSpectralRadius_lt hconn heven h4 hspec'
  exact ⟨hconn, hne, hlt, hmatch⟩

/-- **Counterexample to the intermediate step `n₁ > n₂ ≥ ... ≥ n_q > 1` (`n₁ - n₂ ≥ 2`) in the
proof of Theorem 1**: on `G := clusterJoin 1 ![3, 3, 1]` of order `8`, `G` is connected, has no
perfect matching, and deleting `S = {inl 0}` (`|S| = 1`) leaves `3` odd components of nonincreasing
orders `(3, 3, 1)` with `a 1 = 3`, yet `a 0 = a 1` (`¬ (a 1 < a 0)`, `¬ (2 ≤ a 0 - a 1)`) and
`¬ (1 < a 2)`. The strict bound `η₁(G'') < η₁(G)` holds nonetheless via `rLower`. -/
theorem counterexample_section3_equal_components :
    let a : Fin 3 → ℕ := ![3, 3, 1]
    let G := clusterJoin 1 a
    let S : Finset (Fin 1 ⊕ Σ i : Fin 3, Fin (a i)) :=
      Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩
    G.Connected ∧
      Fintype.card (Fin 1 ⊕ Σ i : Fin 3, Fin (a i)) = 8 ∧
      (¬ ∃ M : G.Subgraph, M.IsPerfectMatching) ∧
      S.card = 1 ∧
      oddComponentCount G S = 3 ∧
      (∀ c : ((⊤ : G.Subgraph).deleteVerts (S : Set _)).coe.ConnectedComponent,
        Odd c.supp.ncard) ∧
      Antitone a ∧ (∀ i, Odd (a i)) ∧ (1 + ∑ i : Fin 3, a i = 8) ∧ 3 ≤ a 1 ∧
      ¬ a 1 < a 0 ∧ ¬ 2 ≤ a 0 - a 1 ∧ ¬ 1 < a 2 ∧
      (doublePrimeGraph 8 1 3).distSignlessLapSpectralRadius < G.distSignlessLapSpectralRadius := by
  classical
  let a : Fin 3 → ℕ := ![3, 3, 1]
  let G := clusterJoin 1 a
  let S : Finset (Fin 1 ⊕ Σ i : Fin 3, Fin (a i)) :=
    Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩
  have hS : S = Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩ := rfl
  have hconn : G.Connected := connected_clusterJoin (by omega)
  have hcard : Fintype.card (Fin 1 ⊕ Σ i : Fin 3, Fin (a i)) = 8 := by
    rw [card_clusterJoinVert]
    decide
  have hant : Antitone a := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [a]
  have hodd_a : ∀ i, Odd (a i) := by
    intro i
    fin_cases i <;> decide
  have hno : ¬ ∃ M : G.Subgraph, M.IsPerfectMatching :=
    not_exists_isPerfectMatching_clusterJoin_of_lt (by omega) hodd_a
  have hScard : S.card = 1 := by simp [S]
  have hsum : 1 + ∑ i : Fin 3, a i = 8 := by decide
  have ha_pos' : ∀ i, 0 < a i := fun i ↦ (hodd_a i).pos
  let H := ((⊤ : G.Subgraph).deleteVerts (S : Set _)).coe
  let comp : Fin 3 → H.ConnectedComponent := fun i ↦
    H.connectedComponentMk ⟨.inr ⟨i, ⟨0, ha_pos' i⟩⟩, inr_mem_deleteInl hS ⟨i, ⟨0, ha_pos' i⟩⟩⟩
  let eComp : Fin 3 ≃ H.ConnectedComponent :=
    Equiv.ofBijective comp
      ⟨deleteInl_comp_injective ha_pos' hS, deleteInl_comp_surjective ha_pos' hS⟩
  have hcomp_card : ∀ i : Fin 3, (comp i).supp.ncard = a i := deleteInl_comp_ncard_eq ha_pos' hS
  have hall_odd : ∀ c : H.ConnectedComponent, Odd c.supp.ncard := fun c ↦ by
    obtain ⟨i, rfl⟩ := eComp.surjective c
    change Odd (comp i).supp.ncard
    rw [hcomp_card i]
    exact hodd_a i
  have hodd_count : oddComponentCount G S = 3 := by
    rw [oddComponentCount_eq_card_filter]
    have hfilt : (Finset.univ.filter fun c : H.ConnectedComponent ↦ Odd c.supp.ncard) =
        Finset.univ := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact hall_odd c
    rw [hfilt, Finset.card_univ, Fintype.card_congr eComp.symm, Fintype.card_fin]
  have ha_pos : ∀ i, 1 ≤ a i := fun i ↦ (hodd_a i).pos
  refine ⟨hconn, hcard, hno, hScard, hodd_count, hall_odd, hant, hodd_a, hsum, ?_, ?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · decide
  · decide
  · exact distSignlessLapSpectralRadius_doublePrimeGraph_lt_clusterJoin (n := 8) (s := 1) (q := 3)
      (by omega) (by omega) hant ha_pos (by decide) hsum

end Witnesses

end Papers.arxiv_2104_01288
