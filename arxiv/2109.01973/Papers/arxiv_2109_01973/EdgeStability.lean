module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yongtao Li and Yuejian Peng,
   "Sufficient spectral conditions for graphs being k-edge-Hamiltonian or k-Hamiltonian",
   arXiv:2109.01973 (https://arxiv.org/abs/2109.01973; final revised version 2021-12-20;
   published in Linear and Multilinear Algebra 71 (13) (2023), 2093-2113,
   DOI: 10.1080/03081087.2022.2093321). Original paper copyright (c) 2021 the authors,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4 (licensed under
   Apache-2.0); no endorsement by the original authors is implied.
   See README.md. -/

public import Papers.arxiv_2109_01973.LinearForestDetours

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Edge-Count Stability Theorems for $k$-Hamiltonian and $k$-Edge-Hamiltonian Graphs

This module completes the edge-count stability theorems in Sections 1 and 3 of Yongtao Li and
Yuejian Peng, *Sufficient spectral conditions for graphs being $k$-edge-Hamiltonian or
$k$-Hamiltonian* (`arXiv:2109.01973`, final revised version 2021-12-20), proved under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Middle-frontier $k$-edge-Hamiltonicity**: any $(n + k)$-closed graph in the middle frontier
   regime $k + 2 \le |F| \le \delta - 1$ is $k$-edge-Hamiltonian.
2. **Theorem 3.6**: if $k < \delta$, $6\delta - 5k + 5 \le n$,
   $\delta(G) \ge \delta$, and $e(G) > e(H_{n,k,\delta+1})$, then either $G$ is $k$-Hamiltonian or
   $G$ is a spanning subgraph of $H_{n,k,\delta}$ or $L_{n,k,\delta}$.
3. **Theorem 3.5 (`\label{thmFKL}`, Füredi–Kostochka–Luo 2019)**: under the same hypotheses,
   either $G$ is $k$-edge-Hamiltonian or $G$ is a spanning subgraph of $H_{n,k,\delta}$ or
   $L_{n,k,\delta}$.
4. **Corollary 3.7 and Corollary 1.3**: if $k < \delta$,
   $6\delta - 5k + 5 \le n$, $\delta(G) \ge \delta$, and $e(G) \ge e(H_{n,k,\delta})$, then either
   $G$ is both $k$-edge-Hamiltonian and $k$-Hamiltonian or $G \cong H_{n,k,\delta}$; for $k = 0$
   and $6\delta \le n$, either $G$ is Hamiltonian or $G \cong H_{n,0,\delta}$.

## Main declarations

* `isKEdgeHamiltonian_of_sClosed_middle_frontier`:
  $k$-edge-Hamiltonicity in the middle-frontier regime $k + 2 \le |F| \le \delta - 1$.
* `isKHamiltonian_or_isSpanningSubgraphOf_of_card_edgeFinset_gt`:
  Theorem 3.6, edge-count stability for $k$-Hamiltonian graphs.
* `isKEdgeHamiltonian_or_isSpanningSubgraphOf_of_card_edgeFinset_gt`:
  Theorem 3.5, edge-count stability for $k$-edge-Hamiltonian graphs.
* `isKEdgeHamiltonian_and_isKHamiltonian_or_iso_HGraph_of_card_edgeFinset_ge`:
  Corollary 3.7, joint $k$-edge-Hamiltonian and $k$-Hamiltonian classification at the
  $H_{n,k,\delta}$ threshold.
* `isHamiltonian_or_iso_HGraph_of_card_edgeFinset_ge`:
  Corollary 1.3, $k = 0$ specialization for Hamiltonian graphs.

## Source correspondence

Corresponds to `Final-Revised-Li-Peng-k-Hamiltonian-2021-12-20.tex`
(`arXiv:2109.01973`, Section 1.1 `\label{coro34}` and Section 3 `\label{thmFKL}`,
and Corollary 3.7).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2109_01973

open Finset Function SimpleGraph

/-! ### 1. Middle-Frontier $k$-Edge-Hamiltonicity -/

section KEdgeHamiltonianFrontier

private structure WalkDecomp {V : Type*} (G' F₀ : SimpleGraph V) (F R FH : Finset V)
    (hF_FH : F ⊆ FH) {q_a q_b : F₀.ConnectedComponent → V}
    (q_walk : ∀ K, G'.Walk (q_a K) (q_b K)) (L : List F₀.ConnectedComponent) where
  P : SimpleGraph ↥(FH : Set V)
  dets : List (EdgeDetour G' F R)
  dangs : List (DanglingR G' F R)
  rpaths : List (RPath G' R)
  hP_le : P ≤ G'.induce (FH : Set V)
  hP_lf : IsLinearForest P
  hP_card : ∀ [DecidableEq F₀.ConnectedComponent],
    P.edgeSet.ncard + dangs.length ≤ ∑ K ∈ L.toFinset, (q_walk K).length
  hP_out : ∀ [DecidableRel P.Adj] (w : ↥(FH : Set V)),
    (∀ K ∈ L, w.1 ∉ (q_walk K).support) → P.degree w = 0
  hP_deg : ∀ [DecidableRel P.Adj] [DecidableEq V] (w : ↥(FH : Set V)),
    P.degree w + (dangs.filter fun d ↦ d.f = w.1).length ≤ 2
  hdet_adj : ∀ d ∈ dets, P.Adj ⟨d.u, hF_FH d.huF⟩ ⟨d.v, hF_FH d.hvF⟩
  hdet_supp : ∀ d ∈ dets, ∃ K ∈ L, ∀ x ∈ d.walk.support.tail.dropLast, x ∈ (q_walk K).support
  hdet_F0 : ∀ d ∈ dets, ∀ e ∈ d.walk.edges, e ∈ F₀.edgeSet
  hdang_supp : ∀ d ∈ dangs, ∃ K ∈ L, d.f ∈ (q_walk K).support ∧
    ∀ x ∈ d.walk.support.tail, x ∈ (q_walk K).support
  hrp_supp : ∀ rp ∈ rpaths, ∃ K ∈ L, ∀ x ∈ rp.walk.support, x ∈ (q_walk K).support
  hnd_det : dets.Pairwise (fun d₁ d₂ ↦ s(d₁.u, d₁.v) ≠ s(d₂.u, d₂.v))
  hpw_det : dets.Pairwise (fun d₁ d₂ ↦
    d₁.walk.support.tail.dropLast.Disjoint d₂.walk.support.tail.dropLast)
  hdisj_dd : ∀ d₁ ∈ dets, ∀ d₂ ∈ dangs,
    d₁.walk.support.tail.dropLast.Disjoint d₂.walk.support.tail
  hpw_dang : dangs.Pairwise (fun d₁ d₂ ↦ d₁.walk.support.tail.Disjoint d₂.walk.support.tail)
  hpw_rp : rpaths.Pairwise (fun r₁ r₂ ↦ r₁.walk.support.Disjoint r₂.walk.support)
  hdisj_dr : ∀ d ∈ dets, ∀ rp ∈ rpaths, d.walk.support.tail.dropLast.Disjoint rp.walk.support
  hdisj_dang_rp : ∀ d ∈ dangs, ∀ rp ∈ rpaths, d.walk.support.tail.Disjoint rp.walk.support
  hcov_R : ∀ K ∈ L, ∀ x ∈ (q_walk K).support, x ∈ R →
    (∃ d ∈ dets, x ∈ d.walk.support.tail.dropLast) ∨
    (∃ d ∈ dangs, x ∈ d.walk.support.tail) ∨ (∃ rp ∈ rpaths, x ∈ rp.walk.support)
  hcov_edges : ∀ K ∈ L, ∀ e ∈ (q_walk K).edges,
    (∃ e' ∈ P.edgeSet, Sym2.map Subtype.val e' = e) ∨
    (∃ d ∈ dets, e ∈ d.walk.edges) ∨
    (∃ d ∈ dangs, e ∈ d.walk.edges) ∨ (∃ rp ∈ rpaths, e ∈ rp.walk.edges)

/-- **Middle-frontier $k$-edge-Hamiltonicity**: if an $(n + k)$-closed graph `G'` has a clique `C`
and universal frontier `F ⊆ C` with `k < δ`, `k + 2 ≤ F.card`, `F.card ≤ δ - 1`, `Cᶜ.card = δ - k`,
every vertex in `F` adjacent to all other vertices of `G'`, every vertex in `Cᶜ` of degree `δ`,
and no edges between `C \ F` and `Cᶜ`, then `G'` is `k`-edge-Hamiltonian. -/
theorem isKEdgeHamiltonian_of_sClosed_middle_frontier {V : Type*} [Fintype V] [DecidableEq V]
    {G' : SimpleGraph V} [DecidableRel G'.Adj] {C F : Finset V} {k δ : ℕ}
    (hk : k < δ) (hC_cl : G'.IsClique (C : Set V)) (hFC : F ⊆ C)
    (hF_ge : k + 2 ≤ F.card) (hF_le : F.card ≤ δ - 1) (hH_card : Cᶜ.card = δ - k)
    (hF_univ : ∀ u ∈ F, ∀ w : V, w ≠ u → G'.Adj u w) (hdeg_H : ∀ v ∈ Cᶜ, G'.degree v = δ)
    (hUF_nadj : ∀ u ∈ C \ F, ∀ v ∈ Cᶜ, ¬ G'.Adj u v) : IsKEdgeHamiltonian G' k := by
  intro F₀ hF₀_le hF₀_lf hF₀_card
  classical
  let _ : Fintype F₀.ConnectedComponent := Fintype.ofFinite _; let R : Finset V := C \ F
  let H : Finset V := Cᶜ; let FH : Finset V := F ∪ H; have hRC : R ⊆ C := Finset.sdiff_subset
  have hFR : Disjoint F R := Finset.disjoint_sdiff
  have hF_FH : F ⊆ FH := Finset.subset_union_left
  have hR_iff : ∀ x : V, x ∈ R ↔ x ∉ FH := fun x ↦ by
    simp only [R, FH, H, Finset.mem_sdiff, Finset.mem_union, Finset.mem_compl, not_or, not_not]
    exact and_comm
  have hadj_R : ∀ x ∈ R, ∀ y : V, G'.Adj x y → y ∈ F ∪ R := fun x hx y hadj ↦ by
    by_contra hy; exact hUF_nadj x hx y (by
      simp only [R, Finset.mem_compl, Finset.mem_union, Finset.mem_sdiff] at hy ⊢; tauto) hadj
  have hFH_R_F : ∀ x ∈ FH, ∀ y ∈ R, G'.Adj x y → x ∈ F := fun x hx y hy hadj ↦
    (Finset.mem_union.mp hx).elim (fun h ↦ h) (fun hxH ↦ (hUF_nadj y hy x hxH hadj.symm).elim)
  have hFH_card : FH.card = F.card + (δ - k) := by
    rw [Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun _ hxF hxH ↦
      (Finset.mem_compl.mp hxH) (hFC hxF)), hH_card]
  have hcomp_walk : ∀ K : F₀.ConnectedComponent,
      ∃ (a b : V) (q : G'.Walk a b), q.IsPath ∧
        (∀ x : V, x ∈ q.support ↔ F₀.connectedComponentMk x = K) ∧
        (∀ ⦃x y : V⦄, F₀.connectedComponentMk x = K → F₀.Adj x y → s(x, y) ∈ q.edges) ∧
        (∀ e ∈ q.edges, e ∈ F₀.edgeFinset) := by
    intro K; have hT := hF₀_lf.1.isTree_connectedComponent K
    have hK_lf : IsLinearForest K.toSimpleGraph := by
      rw [isLinearForest_iff]; refine ⟨hT.isAcyclic, fun ⟨x, hx⟩ ↦ ?_⟩
      have hsub : Subtype.val '' K.toSimpleGraph.neighborSet ⟨x, hx⟩ ⊆ F₀.neighborSet x := by
        rintro _ ⟨⟨y, _⟩, hy, rfl⟩; exact hy
      rw [← Set.ncard_image_of_injective _ Subtype.val_injective]
      exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (hF₀_lf.2 x)
    obtain ⟨a₀, b₀, q₀, hq₀⟩ := exists_isHamiltonian_walk_of_connected_isLinearForest hT.1 hK_lf
    let emb : K.toSimpleGraph ↪g F₀ := Embedding.induce K.supp; let q_f0 := q₀.map emb.toHom
    have htr : ∀ e ∈ q_f0.edges, e ∈ G'.edgeSet :=
      fun _ he ↦ edgeSet_mono hF₀_le (q_f0.edges_subset_edgeSet he)
    let q := q_f0.transfer G' htr
    refine ⟨emb.toHom a₀, emb.toHom b₀, q, (hq₀.isPath.map emb.injective).transfer htr, fun x ↦ ?_,
      fun x y hxK hadj ↦ ?_, fun e he ↦ ?_⟩
    · dsimp only [q, q_f0]; rw [Walk.support_transfer, Walk.support_map, List.mem_map]
      exact ⟨fun ⟨⟨z, hz⟩, _, hzeq⟩ ↦ (hzeq : z = x) ▸ (K.mem_supp_iff z).mp hz,
        fun hxK ↦ ⟨⟨x, (K.mem_supp_iff x).mpr hxK⟩, hq₀.mem_support _, rfl⟩⟩
    · have hx := (K.mem_supp_iff x).mpr hxK
      have hy := (K.mem_supp_iff y).mpr ((ConnectedComponent.sound hadj.reachable).symm.trans hxK)
      dsimp only [q, q_f0]; rw [Walk.edges_transfer, Walk.edges_map, List.mem_map]
      exact ⟨s(⟨x, hx⟩, ⟨y, hy⟩), tree_hamWalk_edges_mem hT q₀ hq₀ hadj, rfl⟩
    · dsimp only [q, q_f0] at he; rw [Walk.edges_transfer, Walk.edges_map, List.mem_map] at he
      obtain ⟨e₀, he₀, rfl⟩ := he; induction e₀ using Sym2.ind with
      | h _ _ => exact mem_edgeFinset.mpr (q₀.edges_subset_edgeSet he₀)
  choose q_a q_b q_walk hq_path hq_supp hq_edges hq_F0 using hcomp_walk
  have hq_total_len : ∑ K : F₀.ConnectedComponent, (q_walk K).length ≤ k := by
    have hdisj_E : ((Finset.univ : Finset F₀.ConnectedComponent) :
        Set F₀.ConnectedComponent).PairwiseDisjoint (fun K ↦ (q_walk K).edges.toFinset) :=
      fun K₁ _ K₂ _ hne ↦ Finset.disjoint_left.mpr fun e he1 he2 ↦ by
        induction e using Sym2.ind with | h u v =>
          exact hne (((hq_supp K₁ u).mp
            (Walk.fst_mem_support_of_mem_edges _ (List.mem_toFinset.mp he1))).symm.trans
            ((hq_supp K₂ u).mp (Walk.fst_mem_support_of_mem_edges _ (List.mem_toFinset.mp he2))))
    calc ∑ K : F₀.ConnectedComponent, (q_walk K).length
        = ∑ K : F₀.ConnectedComponent, (q_walk K).edges.toFinset.card :=
          Finset.sum_congr rfl fun K _ ↦ by
            rw [List.toFinset_card_of_nodup (hq_path K).isTrail.edges_nodup, Walk.length_edges]
      _ = (Finset.univ.biUnion (fun K ↦ (q_walk K).edges.toFinset)).card :=
          (Finset.card_biUnion hdisj_E).symm
      _ ≤ F₀.edgeFinset.card := Finset.card_le_card fun e he ↦ by
          obtain ⟨K, _, heK⟩ := Finset.mem_biUnion.mp he
          exact hq_F0 K e ((List.mem_toFinset (a := e)).mp heK)
      _ = F₀.edgeSet.ncard := (Set.ncard_eq_toFinset_card' F₀.edgeSet).symm
      _ ≤ k := hF₀_card
  have hcomp_decomp : ∀ K : F₀.ConnectedComponent,
    Nonempty (WalkDecomp G' F₀ F R FH hF_FH q_walk [K]) := by
    intro K; by_cases hex : ∃ x ∈ (q_walk K).support, x ∉ R
    · obtain ⟨f₁, hf₁R, q_mid, d_pre_opt, hq_mid, hlen₁, hsupp_mid, hedge_mid, hd_pre_spec,
        hnone_pre⟩ := splitPrefixR hadj_R (q_walk K) (hq_path K) hex
      obtain ⟨f₂, hf₂R, q_core, d_suf_opt, hq_core, hlen₂, hsupp_core, hedge_core, hd_suf_spec,
        hnone_suf⟩ := splitSuffixR hadj_R q_mid hq_mid hf₁R
      have hf₁FH : f₁ ∈ FH := by by_contra h; exact hf₁R ((hR_iff f₁).mpr h)
      have hf₂FH : f₂ ∈ FH := by by_contra h; exact hf₂R ((hR_iff f₂).mpr h)
      obtain ⟨p_fh, dets_K, hp_fh, hlen_fh, hsupp_fh, hdet_supp, hcov_supp, hdet_edge,
        hdet_qedge, hcov_edge, hnd_det, hpw_det⟩ :=
        contractCore hF_FH hR_iff hadj_R hFH_R_F hF_univ q_core hq_core hf₁FH hf₂FH
      let P_K : SimpleGraph ↥(FH : Set V) := walkGraph p_fh
      let dangs_K : List (DanglingR G' F R) := d_pre_opt.toList ++ d_suf_opt.toList
      obtain ⟨hPK_lf, hPK_card, hPK_supp0, hPK_ends⟩ := isPath_walkGraph_props p_fh hp_fh
      have hd_pre_in_q : ∀ d ∈ d_pre_opt.toList,
          d.f = f₁ ∧ (∀ x ∈ d.walk.support.tail, x ∈ (q_walk K).support) ∧
          (∀ e ∈ d.walk.edges, e ∈ (q_walk K).edges) ∧
          q_mid.support.Disjoint d.walk.support.tail := fun d hd ↦ by
        obtain ⟨hf, _, hs, he, _, _, hdisj⟩ := hd_pre_spec d hd; exact ⟨hf, hs, he, hdisj⟩
      have hd_suf_in_q : ∀ d ∈ d_suf_opt.toList,
          d.f = f₂ ∧ (∀ x ∈ d.walk.support.tail, x ∈ (q_walk K).support) ∧
          (∀ e ∈ d.walk.edges, e ∈ (q_walk K).edges) ∧
          q_core.support.Disjoint d.walk.support.tail := fun d hd ↦ by
        obtain ⟨hf, _, hs, he, _, _, hdisj⟩ := hd_suf_spec d hd
        exact ⟨hf, fun x hx ↦ hsupp_mid x (hs x hx), fun e he' ↦ hedge_mid e (he e he'), hdisj⟩
      refine ⟨WalkDecomp.mk P_K dets_K dangs_K [] (walkGraph_le p_fh) hPK_lf ?_ ?_
        (fun w ↦ ?_) (fun d hd ↦ (mem_edgeSet_walkGraph p_fh _).mpr (hdet_edge d hd))
        (fun d hd ↦ ⟨K, List.mem_cons_self,
          fun x hx ↦ hsupp_mid x (hsupp_core x (hdet_supp d hd x hx))⟩)
        (fun d hd e he ↦
          mem_edgeFinset.mp (hq_F0 K e (hedge_mid e (hedge_core e (hdet_qedge d hd e he)))))
        (fun d hd ↦ ⟨K, List.mem_cons_self, by
          rcases List.mem_append.mp (show d ∈ d_pre_opt.toList ++ d_suf_opt.toList from hd) with
            hd1 | hd2
          · obtain ⟨hf, hs, _, _⟩ := hd_pre_in_q d hd1
            exact ⟨hf ▸ hsupp_mid f₁ (hsupp_core f₁ q_core.start_mem_support), hs⟩
          · obtain ⟨hf, hs, _, _⟩ := hd_suf_in_q d hd2
            exact ⟨hf ▸ hsupp_mid f₂ (hsupp_core f₂ q_core.end_mem_support), hs⟩⟩)
        (by simp) hnd_det hpw_det (fun d₁ hd₁ d₂ hd₂ ↦ List.disjoint_left.mpr fun x hx1 hx2 ↦ by
          rcases List.mem_append.mp (show d₂ ∈ d_pre_opt.toList ++ d_suf_opt.toList from hd₂) with
            hpre | hsuf
          · exact List.disjoint_left.mp (hd_pre_in_q d₂ hpre).2.2.2
              (hsupp_core x (hdet_supp d₁ hd₁ x hx1)) hx2
          · exact List.disjoint_left.mp (hd_suf_in_q d₂ hsuf).2.2.2
              (hdet_supp d₁ hd₁ x hx1) hx2)
        (List.pairwise_append.mpr ⟨by cases d_pre_opt <;> simp, by cases d_suf_opt <;> simp,
          fun d₁ hd₁ d₂ hd₂ ↦ List.disjoint_left.mpr fun x hx1 hx2 ↦ by
            obtain ⟨_, _, hs_suf, _, _, _, _⟩ := hd_suf_spec d₂ hd₂
            exact List.disjoint_left.mp (hd_pre_in_q d₁ hd₁).2.2.2 (hs_suf x hx2) hx1⟩)
        .nil (by simp) (by simp) (fun K' hK' x hx hxR ↦ ?_) (fun K' hK' e he ↦ ?_)⟩
      · intro _
        have : dangs_K.length = d_pre_opt.toList.length + d_suf_opt.toList.length :=
          List.length_append
        change (walkGraph p_fh).edgeSet.ncard + dangs_K.length ≤ _; simp; omega
      · intro _ w hw
        convert hPK_supp0 w fun hm ↦
          hw K List.mem_cons_self (hsupp_mid w.1 (hsupp_core w.1 (hsupp_fh w.1
            (List.mem_map.mpr ⟨w, hm, rfl⟩))))
      · have hPK_le2 := (isLinearForest_iff_isAcyclic_and_degree_le_two P_K).mp hPK_lf |>.2 w
        have hopt_le : ∀ (o : Option (DanglingR G' F R)) (f₀ : V),
            (∀ d ∈ o.toList, d.f = f₀) →
            (o.toList.filter fun d ↦ d.f = w.1).length ≤ if w.1 = f₀ then 1 else 0 := by
          rintro (_ | d) f₀ hf; · simp
          simp only [Option.toList_some, List.filter_cons]; split_ifs with h1 h2
          · simp
          · exact (h2 ((decide_eq_true_eq.mp h1).symm.trans (hf d (by simp)))).elim
          · simp
          · simp
        simp only [dangs_K, List.filter_append, List.length_append]
        have h1 := hopt_le d_pre_opt f₁ fun d hd ↦ (hd_pre_in_q d hd).1
        have h2 := hopt_le d_suf_opt f₂ fun d hd ↦ (hd_suf_in_q d hd).1
        by_cases hf12 : f₁ = f₂
        · have : P_K.degree w = 0 := by
            subst hf12
            have hnil : p_fh = .nil := (Walk.isPath_iff_nil.mp hp_fh).eq_nil
            subst hnil; rw [← card_neighborFinset_eq_degree]; exact Finset.card_eq_zero.mpr (by
              ext y; rw [SimpleGraph.mem_neighborFinset]; simp [P_K, walkGraph_nil])
          by_cases hw1 : w.1 = f₁
          · rw [ite_eq_left_iff.mpr (fun h ↦ (h hw1).elim)] at h1
            rw [ite_eq_left_iff.mpr (fun h ↦ (h (hw1.trans hf12)).elim)] at h2; omega
          · rw [ite_eq_right_iff.mpr (fun h ↦ (hw1 h).elim)] at h1
            rw [ite_eq_right_iff.mpr (fun h ↦ (hw1 (h.trans hf12.symm)).elim)] at h2; omega
        · have hw_ne : (⟨f₁, hf₁FH⟩ : ↥(FH : Set V)) ≠ ⟨f₂, hf₂FH⟩ :=
            fun h ↦ hf12 (congrArg Subtype.val h)
          by_cases hw1 : w.1 = f₁
          · have hw2 : w.1 ≠ f₂ := fun h ↦ hf12 (hw1.symm.trans h); have : P_K.degree w = 1 := by
              rw [show w = ⟨f₁, hf₁FH⟩ from Subtype.ext hw1]; convert (hPK_ends hw_ne).1
            rw [ite_eq_left_iff.mpr (fun h ↦ (h hw1).elim)] at h1
            rw [ite_eq_right_iff.mpr (fun h ↦ (hw2 h).elim)] at h2; omega
          · by_cases hw2 : w.1 = f₂
            · have : P_K.degree w = 1 := by
                rw [show w = ⟨f₂, hf₂FH⟩ from Subtype.ext hw2]; convert (hPK_ends hw_ne).2
              rw [ite_eq_right_iff.mpr (fun h ↦ (hw1 h).elim)] at h1
              rw [ite_eq_left_iff.mpr (fun h ↦ (h hw2).elim)] at h2; omega
            · rw [ite_eq_right_iff.mpr (fun h ↦ (hw1 h).elim)] at h1
              rw [ite_eq_right_iff.mpr (fun h ↦ (hw2 h).elim)] at h2; omega
      · rw [List.mem_singleton.mp hK'] at hx
        have hx_mid : x ∈ q_mid.support ∨ ∃ d ∈ d_pre_opt.toList, x ∈ d.walk.support.tail := by
          cases d_pre_opt with | none => exact .inl ((hnone_pre rfl).2.1 x hx) | some d =>
            exact ((hd_pre_spec d (by simp)).2.2.2.2.1 x hx).elim .inl fun ht ↦
              .inr ⟨d, by simp, ht⟩
        rcases hx_mid with hxm | ⟨d, hd, hxt⟩
        · have hx_core : x ∈ q_core.support ∨ ∃ d ∈ d_suf_opt.toList, x ∈ d.walk.support.tail := by
            cases d_suf_opt with | none => exact .inl ((hnone_suf rfl).2.1 x hxm) | some d =>
              exact ((hd_suf_spec d (by simp)).2.2.2.2.1 x hxm).elim .inl fun ht ↦
                .inr ⟨d, by simp, ht⟩
          rcases hx_core with hxc | ⟨d, hd, hxt⟩
          · rcases hcov_supp x hxc with hfh | ⟨d, hd, hdt⟩
            · obtain ⟨w, _, rfl⟩ := List.mem_map.mp hfh; exact (((hR_iff w.1).mp hxR) w.2).elim
            · exact .inl ⟨d, hd, hdt⟩
          · exact .inr (.inl ⟨d, List.mem_append_right _ hd, hxt⟩)
        · exact .inr (.inl ⟨d, List.mem_append_left _ hd, hxt⟩)
      · rw [List.mem_singleton.mp hK'] at he
        have he_mid : e ∈ q_mid.edges ∨ ∃ d ∈ d_pre_opt.toList, e ∈ d.walk.edges := by
          cases d_pre_opt with | none => exact .inl ((hnone_pre rfl).2.2 e he) | some d =>
            exact ((hd_pre_spec d (by simp)).2.2.2.2.2.1 e he).elim .inl fun ht ↦
              .inr ⟨d, by simp, ht⟩
        rcases he_mid with hem | ⟨d, hd, het⟩
        · have he_core : e ∈ q_core.edges ∨ ∃ d ∈ d_suf_opt.toList, e ∈ d.walk.edges := by
            cases d_suf_opt with | none => exact .inl ((hnone_suf rfl).2.2 e hem) | some d =>
              exact ((hd_suf_spec d (by simp)).2.2.2.2.2.1 e hem).elim .inl fun ht ↦
                .inr ⟨d, by simp, ht⟩
          rcases he_core with hec | ⟨d, hd, het⟩
          · rcases hcov_edge e hec with hfh | ⟨d, hd, hdt⟩
            · obtain ⟨e', he', rfl⟩ := List.mem_map.mp hfh
              exact .inl ⟨e', (mem_edgeSet_walkGraph p_fh e').mpr he', rfl⟩
            · exact .inr (.inl ⟨d, hd, hdt⟩)
          · exact .inr (.inr (.inl ⟨d, List.mem_append_right _ hd, het⟩))
        · exact .inr (.inr (.inl ⟨d, List.mem_append_left _ hd, het⟩))
    · push Not at hex; let rp : RPath G' R := ⟨q_a K, hex _ (q_walk K).start_mem_support, q_b K,
        hex _ (q_walk K).end_mem_support, q_walk K, hq_path K, hex⟩
      refine ⟨WalkDecomp.mk ⊥ [] [] [rp] bot_le isLinearForest_bot (by simp)
        (fun _ _ ↦ by simp) (fun _ ↦ by simp) (by simp) (by simp) (by simp) (by simp)
        (fun r hr ↦ ⟨K, List.mem_cons_self, by
          simp only [List.mem_singleton] at hr; subst hr; exact fun x hx ↦ hx⟩)
        .nil .nil (by simp) .nil (List.pairwise_singleton _ _) (by simp) (by simp)
        (fun K' hK' x hx _ ↦ .inr (.inr ⟨rp, List.mem_cons_self,
          by rw [List.mem_singleton.mp hK'] at hx; exact hx⟩))
        (fun K' hK' e he ↦ .inr (.inr (.inr ⟨rp, List.mem_cons_self,
          by rw [List.mem_singleton.mp hK'] at he; exact he⟩)))⟩
  have hcomp_disj : ∀ {K₁ K₂ : F₀.ConnectedComponent}, K₁ ≠ K₂ →
      (q_walk K₁).support.Disjoint (q_walk K₂).support := fun hne ↦
    List.disjoint_left.mpr fun x hx1 hx2 ↦
      hne (((hq_supp _ x).mp hx1).symm.trans ((hq_supp _ x).mp hx2))
  have hfold : ∀ (L : List F₀.ConnectedComponent), L.Nodup →
      Nonempty (WalkDecomp G' F₀ F R FH hF_FH q_walk L) := by
    intro L; induction L with
    | nil =>
      exact fun _ ↦ ⟨WalkDecomp.mk ⊥ [] [] [] bot_le isLinearForest_bot (by simp)
        (fun _ _ ↦ by simp) (fun _ ↦ by simp) (by simp) (by simp) (by simp) (by simp)
        (by simp) .nil .nil (by simp) .nil .nil (by simp) (by simp) (by simp) (by simp)⟩
    | cons K L' ih =>
      intro hnd; rw [List.nodup_cons] at hnd; obtain ⟨dK⟩ := hcomp_decomp K
      obtain ⟨dL⟩ := ih hnd.2
      have hdisj_KL : ∀ {K'}, K' ∈ L' → (q_walk K).support.Disjoint (q_walk K').support :=
        fun hK' ↦ hcomp_disj fun h ↦ hnd.1 (h ▸ hK')
      have hcross : ∀ {L₁ L₂ : List V},
          (∃ K' ∈ [K], ∀ x ∈ L₁, x ∈ (q_walk K').support) →
          (∃ K' ∈ L', ∀ x ∈ L₂, x ∈ (q_walk K').support) → L₁.Disjoint L₂ :=
        fun ⟨K₁, hK₁, h1⟩ ⟨K₂, hK₂, h2⟩ ↦ List.disjoint_left.mpr fun x hx1 hx2 ↦
          List.disjoint_left.mp (hdisj_KL hK₂)
            (List.mem_singleton.mp hK₁ ▸ h1 x hx1) (h2 x hx2)
      have hdisj_deg : ∀ w : ↥(FH : Set V), dK.P.degree w = 0 ∨ dL.P.degree w = 0 := fun w ↦ by
        by_cases hwK : w.1 ∈ (q_walk K).support
        · exact .inr (dL.hP_out w fun K' hK' ↦ List.disjoint_left.mp (hdisj_KL hK') hwK)
        · exact .inl (dK.hP_out w fun K' hK' ↦ List.mem_singleton.mp hK' ▸ hwK)
      obtain ⟨hsup_lf, hsup_card, hsup_deg⟩ :=
        isLinearForest_sup_of_disjoint_degree dK.hP_lf dL.hP_lf hdisj_deg
      have hdK_dang : ∀ d ∈ dK.dangs,
          ∃ K' ∈ [K], ∀ x ∈ d.walk.support.tail, x ∈ (q_walk K').support :=
        fun d hd ↦ by obtain ⟨K', hK', _, hs⟩ := dK.hdang_supp d hd; exact ⟨K', hK', hs⟩
      have hdL_dang : ∀ d ∈ dL.dangs,
          ∃ K' ∈ L', ∀ x ∈ d.walk.support.tail, x ∈ (q_walk K').support :=
        fun d hd ↦ by obtain ⟨K', hK', _, hs⟩ := dL.hdang_supp d hd; exact ⟨K', hK', hs⟩
      have hdisj_dang_rp' : ∀ d ∈ dK.dangs ++ dL.dangs, ∀ rp ∈ dK.rpaths ++ dL.rpaths,
          d.walk.support.tail.Disjoint rp.walk.support := fun d hd rp hrp ↦ by
        rcases List.mem_append.mp hd with hd1 | hd2 <;>
          rcases List.mem_append.mp hrp with hr1 | hr2
        · exact dK.hdisj_dang_rp d hd1 rp hr1
        · exact hcross (hdK_dang d hd1) (dL.hrp_supp rp hr2)
        · exact (hcross (dK.hrp_supp rp hr1) (hdL_dang d hd2)).symm
        · exact dL.hdisj_dang_rp d hd2 rp hr2
      have hdisj_dr' : ∀ d ∈ dK.dets ++ dL.dets, ∀ rp ∈ dK.rpaths ++ dL.rpaths,
          d.walk.support.tail.dropLast.Disjoint rp.walk.support := fun d hd rp hrp ↦ by
        rcases List.mem_append.mp hd with hd1 | hd2 <;>
          rcases List.mem_append.mp hrp with hr1 | hr2
        · exact dK.hdisj_dr d hd1 rp hr1
        · exact hcross (dK.hdet_supp d hd1) (dL.hrp_supp rp hr2)
        · exact (hcross (dK.hrp_supp rp hr1) (dL.hdet_supp d hd2)).symm
        · exact dL.hdisj_dr d hd2 rp hr2
      refine ⟨WalkDecomp.mk (dK.P ⊔ dL.P) (dK.dets ++ dL.dets) (dK.dangs ++ dL.dangs)
        (dK.rpaths ++ dL.rpaths) (sup_le dK.hP_le dL.hP_le) hsup_lf ?_ (fun w hw ↦ by
          have h1 := dK.hP_out w fun K' hK' ↦
            hw K' (List.mem_singleton.mp hK' ▸ List.mem_cons_self)
          have h2 := dL.hP_out w fun K' hK' ↦ hw K' (List.mem_cons_of_mem _ hK')
          have h0 : @SimpleGraph.degree _ (dK.P ⊔ dL.P) w _ = dK.P.degree w + dL.P.degree w := by
            convert hsup_deg w
          rw [h1, h2] at h0; exact h0)
        (fun w ↦ ?_) (fun d hd ↦ (List.mem_append.mp hd).elim
          (fun h1 ↦ .inl (dK.hdet_adj d h1)) fun h2 ↦ .inr (dL.hdet_adj d h2))
        (fun d hd ↦ by
          rcases List.mem_append.mp hd with h | h
          · obtain ⟨K', hK', hs⟩ := dK.hdet_supp d h
            rw [List.mem_singleton.mp hK'] at hs; exact ⟨K, List.mem_cons_self, hs⟩
          · obtain ⟨K', hK', hs⟩ := dL.hdet_supp d h; exact ⟨K', List.mem_cons_of_mem _ hK', hs⟩)
        (fun d hd e he ↦ (List.mem_append.mp hd).elim
          (fun h1 ↦ dK.hdet_F0 d h1 e he) fun h2 ↦ dL.hdet_F0 d h2 e he)
        (fun d hd ↦ by
          rcases List.mem_append.mp hd with h | h
          · obtain ⟨K', hK', hf, hs⟩ := dK.hdang_supp d h
            rw [List.mem_singleton.mp hK'] at hf hs; exact ⟨K, List.mem_cons_self, hf, hs⟩
          · obtain ⟨K', hK', hf, hs⟩ := dL.hdang_supp d h
            exact ⟨K', List.mem_cons_of_mem _ hK', hf, hs⟩)
        (fun rp hrp ↦ by
          rcases List.mem_append.mp hrp with h | h
          · obtain ⟨K', hK', hs⟩ := dK.hrp_supp rp h
            rw [List.mem_singleton.mp hK'] at hs; exact ⟨K, List.mem_cons_self, hs⟩
          · obtain ⟨K', hK', hs⟩ := dL.hrp_supp rp h; exact ⟨K', List.mem_cons_of_mem _ hK', hs⟩)
        (List.pairwise_append.mpr ⟨dK.hnd_det, dL.hnd_det, fun d₁ hd₁ d₂ hd₂ heq ↦ ?_⟩)
        (List.pairwise_append.mpr ⟨dK.hpw_det, dL.hpw_det,
          fun d₁ hd₁ d₂ hd₂ ↦ hcross (dK.hdet_supp d₁ hd₁) (dL.hdet_supp d₂ hd₂)⟩)
        (fun d₁ hd₁ d₂ hd₂ ↦ by
          rcases List.mem_append.mp hd₁ with h1 | h2 <;>
            rcases List.mem_append.mp hd₂ with g1 | g2
          · exact dK.hdisj_dd d₁ h1 d₂ g1
          · exact hcross (dK.hdet_supp d₁ h1) (hdL_dang d₂ g2)
          · exact (hcross (hdK_dang d₂ g1) (dL.hdet_supp d₁ h2)).symm
          · exact dL.hdisj_dd d₁ h2 d₂ g2)
        (List.pairwise_append.mpr ⟨dK.hpw_dang, dL.hpw_dang,
          fun d₁ hd₁ d₂ hd₂ ↦ hcross (hdK_dang d₁ hd₁) (hdL_dang d₂ hd₂)⟩)
        (List.pairwise_append.mpr ⟨dK.hpw_rp, dL.hpw_rp,
          fun r₁ hr₁ r₂ hr₂ ↦ hcross (dK.hrp_supp r₁ hr₁) (dL.hrp_supp r₂ hr₂)⟩)
        hdisj_dr' hdisj_dang_rp' (fun K' hK' x hx hxR ↦ ?_) (fun K' hK' e he ↦ ?_)⟩
      · intro _
        have hfin : (K :: L').toFinset = insert K L'.toFinset := List.toFinset_cons
        rw [hfin, Finset.sum_insert (by simpa using hnd.1), List.length_append]
        have h1 := dK.hP_card; simp at h1; have h2 := dL.hP_card; omega
      · have hdeg_w := hsup_deg w; rw [← card_neighborFinset_eq_degree] at hdeg_w ⊢
        rw [← card_neighborFinset_eq_degree] at hdeg_w
        have hcongr : ∀ (G : SimpleGraph ↥(FH : Set V)) (i₁ i₂ : Fintype (G.neighborSet w)),
            @Finset.card _ (@SimpleGraph.neighborFinset _ G w i₁) =
              @Finset.card _ (@SimpleGraph.neighborFinset _ G w i₂) :=
          fun _ _ _ ↦ by congr 1; ext; simp
        have hcard_dK : #(dK.P.neighborFinset w) = dK.P.degree w := by
          rw [← card_neighborFinset_eq_degree]
        rw [hcongr (dK.P ⊔ dL.P) _ _, hdeg_w, hcongr dK.P _ _, hcard_dK,
          List.filter_append, List.length_append]
        by_cases hwK : w.1 ∈ (q_walk K).support
        · have hPL0 : dL.P.degree w = 0 :=
            dL.hP_out w fun K' hK' ↦ List.disjoint_left.mp (hdisj_KL hK') hwK
          have hlenL : (List.filter (fun d ↦ decide (d.f = (w : V))) dL.dangs).length = 0 := by
            rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
            intro d hd; obtain ⟨K', hK', hdf, _⟩ := dL.hdang_supp d hd
            simp only [decide_eq_true_eq]
            exact fun heq ↦ List.disjoint_left.mp (hdisj_KL hK') hwK (heq ▸ hdf)
          have h1 := dK.hP_deg w
          omega
        · have hPK0 : dK.P.degree w = 0 :=
            dK.hP_out w fun K' hK' ↦ List.mem_singleton.mp hK' ▸ hwK
          have hlenK : (List.filter (fun d ↦ decide (d.f = (w : V))) dK.dangs).length = 0 := by
            rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
            intro d hd; obtain ⟨K', hK', hdf, _⟩ := dK.hdang_supp d hd
            rw [List.mem_singleton.mp hK'] at hdf; simp only [decide_eq_true_eq]
            exact fun heq ↦ hwK (heq ▸ hdf)
          have h1 := dL.hP_deg w
          omega
      · have hnot_adj0 : ∀ {Q : SimpleGraph ↥(FH : Set V)} [DecidableRel Q.Adj] {a b},
            Q.degree a = 0 → ¬ Q.Adj a b := fun {Q _ a b} h0 ha ↦ by
          rw [← card_neighborFinset_eq_degree, Finset.card_eq_zero] at h0
          exact Finset.notMem_empty b (h0 ▸ (mem_neighborFinset Q a b).mpr ha)
        have hu1K : d₁.u ∈ (q_walk K).support := by
          by_contra hnot; exact hnot_adj0 (dK.hP_out ⟨d₁.u, hF_FH d₁.huF⟩
            fun K' hK' ↦ List.mem_singleton.mp hK' ▸ hnot) (dK.hdet_adj d₁ hd₁)
        have hadj2 := dL.hdet_adj d₂ hd₂; rcases Sym2.eq_iff.mp heq with ⟨hu_eq, _⟩ | ⟨hv_eq, _⟩
        · exact hnot_adj0 (dL.hP_out ⟨d₂.u, hF_FH d₂.huF⟩ fun K' hK' ↦
            List.disjoint_left.mp (hdisj_KL hK') (show d₂.u ∈ (q_walk K).support by
              rw [← hu_eq]; exact hu1K)) hadj2
        · exact hnot_adj0 (dL.hP_out ⟨d₂.v, hF_FH d₂.hvF⟩ fun K' hK' ↦
            List.disjoint_left.mp (hdisj_KL hK') (show d₂.v ∈ (q_walk K).support by
              rw [← hv_eq]; exact hu1K)) hadj2.symm
      · rcases List.mem_cons.mp hK' with rfl | hK'_old
        · rcases dK.hcov_R K' List.mem_cons_self x hx hxR with
            ⟨d, hd, h⟩ | ⟨d, hd, h⟩ | ⟨rp, hrp, h⟩
          · exact .inl ⟨d, List.mem_append_left _ hd, h⟩
          · exact .inr (.inl ⟨d, List.mem_append_left _ hd, h⟩)
          · exact .inr (.inr ⟨rp, List.mem_append_left _ hrp, h⟩)
        · rcases dL.hcov_R K' hK'_old x hx hxR with
            ⟨d, hd, h⟩ | ⟨d, hd, h⟩ | ⟨rp, hrp, h⟩
          · exact .inl ⟨d, List.mem_append_right _ hd, h⟩
          · exact .inr (.inl ⟨d, List.mem_append_right _ hd, h⟩)
          · exact .inr (.inr ⟨rp, List.mem_append_right _ hrp, h⟩)
      · rcases List.mem_cons.mp hK' with rfl | hK'_old
        · rcases dK.hcov_edges K' List.mem_cons_self e he with
            ⟨e', he', h⟩ | ⟨d, hd, h⟩ | ⟨d, hd, h⟩ | ⟨rp, hrp, h⟩
          · exact .inl ⟨e', by rw [edgeSet_sup]; exact .inl he', h⟩
          · exact .inr (.inl ⟨d, List.mem_append_left _ hd, h⟩)
          · exact .inr (.inr (.inl ⟨d, List.mem_append_left _ hd, h⟩))
          · exact .inr (.inr (.inr ⟨rp, List.mem_append_left _ hrp, h⟩))
        · rcases dL.hcov_edges K' hK'_old e he with
            ⟨e', he', h⟩ | ⟨d, hd, h⟩ | ⟨d, hd, h⟩ | ⟨rp, hrp, h⟩
          · exact .inl ⟨e', by rw [edgeSet_sup]; exact .inr he', h⟩
          · exact .inr (.inl ⟨d, List.mem_append_right _ hd, h⟩)
          · exact .inr (.inr (.inl ⟨d, List.mem_append_right _ hd, h⟩))
          · exact .inr (.inr (.inr ⟨rp, List.mem_append_right _ hrp, h⟩))
  obtain ⟨dec₀⟩ := hfold (Finset.univ : Finset F₀.ConnectedComponent).toList (Finset.nodup_toList _)
  have hP₀_card' : dec₀.P.edgeSet.ncard + dec₀.dangs.length ≤ k := by
    have hcard := dec₀.hP_card; rw [Finset.toList_toFinset] at hcard; exact hcard.trans hq_total_len
  obtain ⟨res⟩ := resolveDanglingAndBridge hC_cl hFC hRC hFR hF_FH hF_univ hF_ge
    dec₀.P dec₀.dets dec₀.dangs dec₀.hP_le dec₀.hP_lf hP₀_card'
    (fun w ↦ by convert dec₀.hP_deg w)
    dec₀.hdet_adj dec₀.hnd_det dec₀.hpw_det dec₀.hdisj_dd dec₀.hpw_dang
  let Gstar := G'.induce (FH : Set V)
  have hcard_FH : Fintype.card ↥(FH : Set V) = FH.card := Fintype.card_coe FH
  have hGstar_deg : ∀ x : ↥(FH : Set V), δ ≤ Gstar.degree x := fun x ↦ by
    rcases Finset.mem_union.mp x.2 with hxF | hxH
    · have hnbr : Gstar.neighborFinset x = Finset.univ.erase x := by
        ext y; simp only [Gstar, mem_neighborFinset, comap_adj, Function.Embedding.coe_subtype,
          Finset.mem_erase, Finset.mem_univ, and_true]
        exact ⟨fun hadj hne ↦ G'.ne_of_adj hadj.symm (congrArg Subtype.val hne),
          fun hne ↦ hF_univ x.1 hxF y.1 (Subtype.coe_ne_coe.mpr hne)⟩
      rw [← card_neighborFinset_eq_degree, hnbr, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, hcard_FH, hFH_card]; omega
    · have hsub_FH : ∀ w ∈ G'.neighborFinset x.1, w ∈ FH := fun w hw ↦ by
        by_contra hnot
        exact hUF_nadj w ((hR_iff w).mpr hnot) x.1 hxH ((mem_neighborFinset G' x.1 w).mp hw).symm
      have hcard_eq : ((G'.neighborFinset x.1).subtype (· ∈ FH)).card =
          (G'.neighborFinset x.1).card :=
        Finset.card_bij (fun y _ ↦ y.1) (fun _ hy ↦ Finset.mem_subtype.mp hy)
          (fun _ _ _ _ h ↦ Subtype.ext h)
          (fun w hw ↦ ⟨⟨w, hsub_FH w hw⟩, Finset.mem_subtype.mpr hw, rfl⟩)
      have hnbr_map : Gstar.neighborFinset x = (G'.neighborFinset x.1).subtype (· ∈ FH) := by
        ext y; simp [Gstar, mem_neighborFinset]
      rw [← card_neighborFinset_eq_degree, hnbr_map, hcard_eq,
        card_neighborFinset_eq_degree, hdeg_H x.1 hxH]
  have hGstar_k1 : IsKEdgeHamiltonian Gstar (k + 1) :=
    (isKEdgeHamiltonian_and_isKHamiltonian_of_add_degree_ge (by omega) fun x y _ _ ↦ by
      have hx := hGstar_deg x; have hy := hGstar_deg y; omega).1
  obtain ⟨a_fh, cyc_FH, hcyc_FH, hcyc_edges⟩ :=
    hGstar_k1 res.P_star res.hPstar_le res.hPstar_lf res.hPstar_card
  obtain ⟨p_fh_uv, hp_fh_uv, hp_fh_edges⟩ :=
    hamCycle_delete_edge cyc_FH hcyc_FH (hcyc_edges res.hPstar_uv)
  let embFH : Gstar ↪g G' := Embedding.induce (FH : Set V)
  let p₀' : G'.Walk res.u.1 res.v.1 := p_fh_uv.map embFH.toHom
  have hp₀' : p₀'.IsPath := hp_fh_uv.isPath.map embFH.injective
  have hp₀'_supp : ∀ x : V, x ∈ p₀'.support ↔ x ∈ FH := fun x ↦ by
    change x ∈ (p_fh_uv.map embFH.toHom).support ↔ x ∈ FH; rw [Walk.support_map, List.mem_map]
    exact ⟨fun ⟨y, _, hy⟩ ↦ hy ▸ y.2, fun hx ↦ ⟨⟨x, hx⟩, hp_fh_uv.mem_support ⟨x, hx⟩, rfl⟩⟩
  have hdet_in_p₀' : ∀ d ∈ res.dets₁, s(d.u, d.v) ∈ p₀'.edges := fun d hd ↦ by
    have he1 := hp_fh_edges _ (hcyc_edges (res.hdet_adj d hd)) (res.hdet_ne_uv d hd)
    change Sym2.map embFH.toHom s(⟨d.u, hF_FH d.huF⟩, ⟨d.v, hF_FH d.hvF⟩) ∈
      (p_fh_uv.map embFH.toHom).edges
    rw [Walk.edges_map]; exact List.mem_map.mpr ⟨_, he1, rfl⟩
  have hdisj_p₀'_det : ∀ d ∈ res.dets₁, p₀'.support.Disjoint d.walk.support.tail.dropLast :=
    fun d hd ↦ List.disjoint_left.mpr fun x hx1 hx2 ↦
      ((hR_iff x).mp (d.int_mem_R x hx2)) ((hp₀'_supp x).mp hx1)
  obtain ⟨p₁, hp₁, hsupp₁_or, hsupp₁_p₀, _, hedge₁_p₀, hedge₁_det⟩ :=
    spliceDetours hFR p₀' hp₀' res.dets₁ hdet_in_p₀' res.hnd hdisj_p₀'_det res.hpw
  have hp₁_disj_rp : ∀ rp ∈ dec₀.rpaths, p₁.support.Disjoint rp.walk.support := fun rp hrp ↦
    List.disjoint_left.mpr fun x hx1 hx2 ↦ by
      rcases hsupp₁_or x hx1 with hfh | ⟨d, hd, hdt⟩
      · exact ((hR_iff x).mp (rp.supp_mem_R x hx2)) ((hp₀'_supp x).mp hfh)
      · rcases res.hdet_prov d hd with ⟨d₀, hd₀, rfl⟩ | ⟨_, d₁, hd₁, hint⟩
        · exact List.disjoint_left.mp (dec₀.hdisj_dr d hd₀ rp hrp) hdt hx2
        · exact List.disjoint_left.mp (dec₀.hdisj_dang_rp d₁ hd₁ rp hrp) (hint ▸ hdt) hx2
  have hex_p₂ : ∃ (cur : V) (_ : cur ∈ C) (p₂ : G'.Walk res.u.1 cur),
      p₂.IsPath ∧ (∀ x ∈ FH, x ∈ p₂.support) ∧
      (∀ rp ∈ dec₀.rpaths, p₂.support.Disjoint rp.walk.support) ∧
      (∀ e ∈ p₁.edges, e ∈ p₂.edges) ∧
      (∀ d_last ∈ res.d_opt.toList, ∀ e ∈ d_last.walk.edges, e ∈ p₂.edges) := by
    cases hdopt_eq : res.d_opt with
    | none =>
      exact ⟨res.v.1, hFC res.hvF, p₁, hp₁, fun x hx ↦ hsupp₁_p₀ x ((hp₀'_supp x).mpr hx),
        hp₁_disj_rp, fun _ h ↦ h, by simp⟩
    | some d_last =>
      obtain ⟨hd_mem, hd_f, hd_disj⟩ := res.hd_opt d_last (by simp [hdopt_eq])
      let w_last : G'.Walk res.v.1 d_last.r := d_last.walk.copy hd_f rfl
      have hv_not_drop : res.v.1 ∉ p₁.support.dropLast := by
        have hnd := hp₁.support_nodup
        have hsplit : p₁.support = p₁.support.dropLast ++ [res.v.1] := by
          conv_lhs =>
            rw [← List.dropLast_append_getLast (Walk.support_ne_nil _), Walk.getLast_support]
        rw [hsplit, List.nodup_append] at hnd
        exact fun hm ↦ hnd.2.2 res.v.1 hm res.v.1 (List.mem_singleton.mpr rfl) rfl
      have hp₁_disj_tail : p₁.support.Disjoint d_last.walk.support.tail :=
        List.disjoint_left.mpr fun x hx1 hx2 ↦ by
          rcases hsupp₁_or x hx1 with hfh | ⟨d, hd, hdt⟩
          · exact ((hR_iff x).mp (d_last.tail_mem_R x hx2)) ((hp₀'_supp x).mp hfh)
          · exact List.disjoint_left.mp (hd_disj d hd) hdt hx2
      have hdisj_app : p₁.support.dropLast.Disjoint w_last.support := by
        rw [← List.cons_head_tail (Walk.support_ne_nil w_last), Walk.head_support]
        have : w_last.support.tail = d_last.walk.support.tail := by simp [w_last]
        rw [this, List.disjoint_cons_right]
        exact ⟨hv_not_drop, List.disjoint_of_subset_left (List.dropLast_subset _) hp₁_disj_tail⟩
      refine ⟨d_last.r, hRC d_last.hrR, p₁.append w_last,
        isPath_append_of_disjoint hp₁ (by simpa [w_last] using d_last.isPath) hdisj_app,
        fun x hx ↦ by
          rw [Walk.mem_support_append_iff]; exact .inl (hsupp₁_p₀ x ((hp₀'_supp x).mpr hx)),
        fun rp hrp ↦ List.disjoint_left.mpr fun x hx1 hx2 ↦ ?_,
        fun e he ↦ Walk.edges_append _ _ ▸ List.mem_append_left _ he,
        fun d' hd' e he ↦ ?_⟩
      · rw [Walk.mem_support_append_iff] at hx1; rcases hx1 with h1 | h2
        · exact List.disjoint_left.mp (hp₁_disj_rp rp hrp) h1 hx2
        · rw [← List.cons_head_tail (Walk.support_ne_nil w_last), Walk.head_support] at h2
          have : w_last.support.tail = d_last.walk.support.tail := by simp [w_last]
          rcases List.mem_cons.mp (this ▸ h2) with rfl | htl
          · exact List.disjoint_left.mp (hp₁_disj_rp rp hrp) p₁.end_mem_support hx2
          · exact List.disjoint_left.mp (dec₀.hdisj_dang_rp d_last hd_mem rp hrp) htl hx2
      · simp only [Option.toList_some, List.mem_singleton] at hd'; subst hd'
        rw [Walk.edges_append, List.mem_append]; right; simpa [w_last] using he
  obtain ⟨cur, hcur, p₂, hp₂, hp₂_FH, hp₂_rp, hp₂_edges, hp₂_dopt⟩ := hex_p₂
  let cov_rp : Finset V := dec₀.rpaths.foldr (fun rp s ↦ rp.walk.support.toFinset ∪ s) ∅
  have hmem_cov_rp : ∀ x : V, x ∈ cov_rp ↔ ∃ rp ∈ dec₀.rpaths, x ∈ rp.walk.support := fun x ↦ by
    suffices ∀ L : List (RPath G' R),
        x ∈ L.foldr (fun rp s ↦ rp.walk.support.toFinset ∪ s) ∅ ↔ ∃ rp ∈ L, x ∈ rp.walk.support from
      this dec₀.rpaths
    intro L; induction L with | nil => simp | cons rp rs ih =>
      simp only [List.foldr_cons, Finset.mem_union, List.mem_toFinset, List.mem_cons,
        exists_eq_or_imp]
      exact or_congr_right ih
  let rem_R : Finset V := R \ (p₂.support.toFinset ∪ cov_rp)
  let singR : ∀ x ∈ rem_R.toList, RPath G' R := fun x hx ↦
    { u := x, huR := (Finset.mem_sdiff.mp (Finset.mem_toList.mp hx)).1,
      v := x, hvR := (Finset.mem_sdiff.mp (Finset.mem_toList.mp hx)).1,
      walk := .nil, isPath := .nil,
      supp_mem_R := fun y hy ↦ by
        simp only [Walk.support_nil, List.mem_singleton] at hy; subst hy
        exact (Finset.mem_sdiff.mp (Finset.mem_toList.mp hx)).1 }
  let extra_rpaths : List (RPath G' R) := rem_R.toList.attach.map fun ⟨x, hx⟩ ↦ singR x hx
  let all_rpaths : List (RPath G' R) := dec₀.rpaths ++ extra_rpaths
  have hp₂_all_rp : ∀ rp ∈ all_rpaths, p₂.support.Disjoint rp.walk.support := fun rp hrp ↦ by
    rcases List.mem_append.mp hrp with h1 | h2
    · exact hp₂_rp rp h1
    · obtain ⟨⟨x, hx⟩, _, rfl⟩ := List.mem_map.mp h2; rw [List.disjoint_right]; intro y hy
      simp only [singR, Walk.support_nil, List.mem_singleton] at hy; subst hy
      exact fun hm ↦ (Finset.mem_sdiff.mp (Finset.mem_toList.mp hx)).2
        (Finset.mem_union_left _ (List.mem_toFinset.mpr hm))
  have hpw_all_rp :
      all_rpaths.Pairwise (fun r₁ r₂ ↦ r₁.walk.support.Disjoint r₂.walk.support) := by
    refine List.pairwise_append.mpr ⟨dec₀.hpw_rp, ?_, fun r₁ hr₁ r₂ hr₂ ↦ ?_⟩
    · dsimp only [extra_rpaths]
      have hnd_att : rem_R.toList.attach.Nodup := List.Nodup.attach (Finset.nodup_toList _)
      generalize rem_R.toList.attach = L at hnd_att ⊢
      induction L with | nil => exact .nil | cons a l ih =>
        rw [List.nodup_cons] at hnd_att; simp only [List.map_cons]
        refine .cons (fun r₂ hr₂ ↦ ?_) (ih hnd_att.2); obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hr₂
        rw [List.disjoint_left]; intro y hy1 hy2
        simp only [singR, Walk.support_nil, List.mem_singleton] at hy1 hy2; subst hy1
        exact hnd_att.1 (Subtype.ext hy2 ▸ hb)
    · obtain ⟨⟨x, hx⟩, _, rfl⟩ := List.mem_map.mp hr₂; rw [List.disjoint_right]; intro y hy2 hy1
      simp only [singR, Walk.support_nil, List.mem_singleton] at hy2; subst hy2
      exact (Finset.mem_sdiff.mp (Finset.mem_toList.mp hx)).2
        (Finset.mem_union_right _ ((hmem_cov_rp y).mpr ⟨r₁, hr₁, hy1⟩))
  obtain ⟨last, hlast, w_R, hw_R, hw_R_or, hw_R_supp, hw_R_edges, _, _⟩ :=
    chainRPaths hC_cl hRC all_rpaths cur hcur
      (fun rp hrp ↦ List.disjoint_left.mp (hp₂_all_rp rp hrp) p₂.end_mem_support) hpw_all_rp
  have hcur_not_drop2 : cur ∉ p₂.support.dropLast := by
    have hnd := hp₂.support_nodup; have hsplit : p₂.support = p₂.support.dropLast ++ [cur] := by
      conv_lhs =>
        rw [← List.dropLast_append_getLast (Walk.support_ne_nil _), Walk.getLast_support]
    rw [hsplit, List.nodup_append] at hnd
    exact fun hm ↦ hnd.2.2 cur hm cur (List.mem_singleton.mpr rfl) rfl
  have hdisj_p₂_wR : p₂.support.dropLast.Disjoint w_R.support :=
    List.disjoint_right.mpr fun x hx ↦ by
      rcases hw_R_or x hx with rfl | ⟨rp, hrp, hxr⟩
      · exact hcur_not_drop2
      · exact fun hm ↦
          List.disjoint_left.mp (hp₂_all_rp rp hrp) (List.mem_of_mem_dropLast hm) hxr
  let p_full : G'.Walk res.u.1 last := p₂.append w_R
  have hp_full : p_full.IsPath := isPath_append_of_disjoint hp₂ hw_R hdisj_p₂_wR
  have hp_full_supp : ∀ x : V, x ∈ p_full.support := fun x ↦ by
    rw [Walk.mem_support_append_iff]; if hxFH : x ∈ FH then exact .inl (hp₂_FH x hxFH)
    else if hxp2 : x ∈ p₂.support then exact .inl hxp2
    else if hxcov : x ∈ cov_rp then
      obtain ⟨rp, hrp, hxr⟩ := (hmem_cov_rp x).mp hxcov
      exact .inr (hw_R_supp rp (List.mem_append_left _ hrp) x hxr)
    else
      have hx_rem : x ∈ rem_R.toList :=
        Finset.mem_toList.mpr (Finset.mem_sdiff.mpr ⟨(hR_iff x).mpr hxFH, by simp [hxp2, hxcov]⟩)
      exact .inr (hw_R_supp (singR x hx_rem)
        (List.mem_append_right _ (List.mem_map.mpr ⟨⟨x, hx_rem⟩, List.mem_attach _ _, rfl⟩))
        x (by simp [singR]))
  have hcard_ge_full : Fintype.card V ≤ p_full.length + 1 :=
    (Finset.card_le_card fun x _ ↦ List.mem_toFinset.mpr (hp_full_supp x)).trans
      ((List.toFinset_card_le _).trans (Walk.length_support _).le)
  have hu_ne_last : res.u.1 ≠ last := fun heq ↦ by
    have heq' := heq.symm; subst heq'
    have hnil : p_full = .nil := (Walk.isPath_iff_nil.mp hp_full).eq_nil
    rw [hnil, Walk.length_nil] at hcard_ge_full; have := Finset.card_le_univ FH; omega
  let cyc : G'.Walk last last := Walk.cons (hC_cl hlast (hFC res.huF) hu_ne_last.symm) p_full
  have hcyc_ham : cyc.IsHamiltonianCycle :=
    Walk.isHamiltonianCycle_iff_isCycle_and_length_eq.mpr
      ⟨(Walk.cons_isCycle_iff p_full (hC_cl hlast (hFC res.huF) hu_ne_last.symm)).mpr
        ⟨hp_full, fun he ↦ by
          have hlen1 := length_eq_one_of_endpoints_mem_edges hp_full (Sym2.eq_swap ▸ he)
          have := Finset.card_le_univ FH; omega⟩, by
        have hlen_le : p_full.length + 1 ≤ Fintype.card V := by
          rw [← Walk.length_support]; exact hp_full.support_nodup.length_le_card
        simp only [cyc, Walk.length_cons]; omega⟩
  refine ⟨last, cyc, hcyc_ham, fun x y hadj ↦ ?_⟩; let K := F₀.connectedComponentMk x
  have hK_in : K ∈ (Finset.univ : Finset F₀.ConnectedComponent).toList :=
    Finset.mem_toList.mpr (Finset.mem_univ _)
  have he_cyc_p2 : ∀ e ∈ p₂.edges, e ∈ cyc.edges := fun e he ↦
    Walk.edges_cons _ _ ▸ List.mem_cons_of_mem _ (Walk.edges_append _ _ ▸ List.mem_append_left _ he)
  rcases dec₀.hcov_edges K hK_in s(x, y) (hq_edges K rfl hadj) with
    ⟨e', he', hmap_e⟩ | ⟨d, hd, hed⟩ | ⟨d, hd, hed⟩ | ⟨rp, hrp, her⟩
  · have hcyc_e : e' ∈ cyc_FH.edges := by
      induction e' using Sym2.ind with | h a b => exact hcyc_edges (edgeSet_mono res.hP₀_le he')
    have hne_uv : e' ≠ s(res.u, res.v) := fun heq_uv ↦ by
      rw [heq_uv] at he'; exact res.hnr (he' : dec₀.P.Adj res.u res.v).reachable
    have he_p0' : s(x, y) ∈ p₀'.edges := by
      rw [← hmap_e]; change Sym2.map embFH.toHom e' ∈ (p_fh_uv.map embFH.toHom).edges
      rw [Walk.edges_map]; exact List.mem_map.mpr ⟨e', hp_fh_edges e' hcyc_e hne_uv, rfl⟩
    have hnot_det : ∀ d ∈ res.dets₁, s(x, y) ≠ s(d.u, d.v) := fun d hd heq_d ↦ by
      have hdu_dv : F₀.Adj d.u d.v := by
        rcases Sym2.eq_iff.mp heq_d with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact h1 ▸ h2 ▸ hadj
        · exact (h1 ▸ h2 ▸ hadj).symm
      have he'_det : e' = s(⟨d.u, hF_FH d.huF⟩, ⟨d.v, hF_FH d.hvF⟩) := by
        induction e' using Sym2.ind with | h a b =>
          dsimp only [Sym2.map] at hmap_e; rw [heq_d] at hmap_e
          rcases Sym2.eq_iff.mp hmap_e with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [Sym2.eq_iff]; exact .inl ⟨Subtype.ext h1, Subtype.ext h2⟩
          · rw [Sym2.eq_iff]; exact .inr ⟨Subtype.ext h1, Subtype.ext h2⟩
      have hadj_P0 : dec₀.P.Adj ⟨d.u, hF_FH d.huF⟩ ⟨d.v, hF_FH d.hvF⟩ := by
        rw [he'_det] at he'; exact he'
      rcases res.hdet_prov d hd with ⟨d₀, hd₀, rfl⟩ | ⟨hnadj, _, _, _⟩
      · let w_F0 : F₀.Walk d.u d.v := d.walk.transfer F₀ (dec₀.hdet_F0 d hd₀)
        have hw_F0_path := d.isPath.transfer (dec₀.hdet_F0 d hd₀)
        have hlen_ge2 : 2 ≤ d.walk.length := by
          have htl_pos := List.length_pos_of_ne_nil d.int_nonempty
          rw [List.length_dropLast, List.length_tail, Walk.length_support] at htl_pos; omega
        exact hF₀_lf.1 (Walk.cons hdu_dv.symm w_F0)
          ((Walk.cons_isCycle_iff w_F0 hdu_dv.symm).mpr ⟨hw_F0_path, fun he_in ↦ by
            have hlen1 := length_eq_one_of_endpoints_mem_edges hw_F0_path (Sym2.eq_swap ▸ he_in)
            rw [Walk.length_transfer] at hlen1; omega⟩)
      · exact hnadj hadj_P0
    exact he_cyc_p2 s(x, y) (hp₂_edges s(x, y) (hedge₁_p₀ s(x, y) he_p0' hnot_det))
  · exact he_cyc_p2 s(x, y) (hp₂_edges s(x, y) (hedge₁_det d (res.hsub hd) s(x, y) hed))
  · rcases res.hdang_prov d hd with ⟨d', hd', hsub⟩ | hd_opt
    · exact he_cyc_p2 s(x, y) (hp₂_edges s(x, y) (hedge₁_det d' hd' s(x, y) (hsub s(x, y) hed)))
    · exact he_cyc_p2 s(x, y) (hp₂_dopt d hd_opt s(x, y) hed)
  · exact Walk.edges_cons _ _ ▸ List.mem_cons_of_mem _
      (Walk.edges_append _ _ ▸ List.mem_append_right _
        (hw_R_edges rp (List.mem_append_left _ hrp) s(x, y) her))

end KEdgeHamiltonianFrontier

/-! ### 2. Clique-Size Edge Bounds and Theorems 3.5 & 3.6 -/

section EdgeStabilityTheorems

private lemma two_mul_choose_two_eq (m : ℕ) : 2 * m.choose 2 = m * (m - 1) := by
  rw [Nat.choose_two_right]; exact Nat.mul_div_cancel' (Nat.even_mul_pred_self m).two_dvd

private lemma not_sClosed_bounds_of_card_edgeFinset_gt {n k δ eG' t : ℕ}
    (hk : k < δ) (hn : 6 * δ - 5 * k + 5 ≤ n)
    (hedge : (HGraph n k (δ + 1)).edgeFinset.card < eG')
    (ht1 : 1 ≤ t) (ht2 : t ≤ n - δ + k - 1)
    (h4 : 4 * eG' ≤ 2 * t * (t - 1) + (n - t) * (n + k - 1 + 2 * (t - 1)))
    (h2 : 2 * eG' ≤ t * (t - 1) + 2 * (n - t) * (n + k - t)) :
    False := by
  have hH_card : (HGraph n k (δ + 1)).edgeFinset.card =
      (n - (δ + 1) + k).choose 2 + (δ + 1) * (δ + 1 - k) :=
    card_edgeFinset_HGraph (by omega) (by omega)
  have hH2 : 2 * (HGraph n k (δ + 1)).edgeFinset.card =
      (n - δ + k - 1) * (n - δ + k - 2) + 2 * (δ + 1) * (δ + 1 - k) := by
    rw [hH_card, mul_add, two_mul_choose_two_eq]
    have h1 : n - (δ + 1) + k = n - δ + k - 1 := by omega
    rw [h1]
    have h2' : n - δ + k - 1 - 1 = n - δ + k - 2 := by omega
    rw [h2', mul_assoc]
  have ht_le_n : t ≤ n := by omega
  have ht_le_nk : t ≤ n + k := by omega
  have hδ_le_n : δ ≤ n := by omega
  have hk_le_n : k ≤ n := by omega
  have h1_le_nd : 1 ≤ n - δ + k := by omega
  have h2_le_nd : 2 ≤ n - δ + k := by omega
  have hk_le_d1 : k ≤ δ + 1 := by omega
  have h1_le_nk : 1 ≤ n + k := by omega
  have h5k_le_6δ : 5 * k ≤ 6 * δ := by omega
  by_cases hsplit : n - k + 3 * δ + 4 ≤ 3 * t
  · zify [ht1, ht_le_n, ht_le_nk, hδ_le_n, h1_le_nd, h2_le_nd, hk_le_d1, h5k_le_6δ]
      at h2 hH2 hedge hsplit hk hn ht1 ht2
    have hquad : (0 : ℤ) ≤
        ((n - δ + k - 1 : ℤ) - t) * (3 * ((n - δ + k - 1 : ℤ) + t) - (4 * n + 2 * k + 1)) :=
      mul_nonneg (by omega) (by omega)
    ring_nf at h2 hH2 hquad
    linarith
  · push Not at hsplit
    zify [ht1, ht_le_n, ht_le_nk, hδ_le_n, hk_le_n, h1_le_nd, h2_le_nd, hk_le_d1, h1_le_nk,
        h5k_le_6δ]
      at h4 hH2 hedge hsplit hk hn ht1 ht2
    have hlin : (0 : ℤ) ≤ (n - k + 1 : ℤ) * ((n - k + 3 * δ + 3 : ℤ) - 3 * t) :=
      mul_nonneg (by omega) (by omega)
    set m : ℤ := (n : ℤ) - (6 * (δ : ℤ) - 5 * (k : ℤ) + 5)
    set d : ℤ := (δ : ℤ) - (k : ℤ) - 1
    have hm : 0 ≤ m := by omega
    have hd : 0 ≤ d := by omega
    have hpoly : (0 : ℤ) < 2 * m ^ 2 + 9 * m * d + 16 * m + 6 * d + 24 := by positivity
    ring_nf at h4 hH2 hlin hpoly
    linarith

private lemma not_sClosed_bounds_of_card_edgeFinset_ge_HGraph_zero {n δ eG' t : ℕ}
    (hδ : 1 ≤ δ) (hn : 6 * δ ≤ n)
    (hedge : (HGraph n 0 δ).edgeFinset.card ≤ eG')
    (ht1 : 1 ≤ t) (ht2 : t ≤ n - δ - 1)
    (h4 : 4 * eG' ≤ 2 * t * (t - 1) + (n - t) * (n - 1 + 2 * (t - 1)))
    (h2 : 2 * eG' ≤ t * (t - 1) + 2 * (n - t) * (n - t)) :
    False := by
  have hH_card : (HGraph n 0 δ).edgeFinset.card = (n - δ).choose 2 + δ ^ 2 := by
    simpa [sq] using card_edgeFinset_HGraph (n := n) (k := 0) (δ := δ) (by omega) (by omega)
  have hH2 : 2 * (HGraph n 0 δ).edgeFinset.card = (n - δ) * (n - δ - 1) + 2 * δ ^ 2 := by
    rw [hH_card, mul_add, two_mul_choose_two_eq]
  have ht_le_n : t ≤ n := by omega
  have hδ_le_n : δ ≤ n := by omega
  have h1_le_nd : 1 ≤ n - δ := by omega
  have h1_le_n : 1 ≤ n := by omega
  by_cases hsplit : n + 3 * δ + 2 ≤ 3 * t
  · zify [ht1, ht_le_n, hδ_le_n, h1_le_nd] at h2 hH2 hedge hsplit hδ hn ht1 ht2
    have hquad : (1 : ℤ) ≤
        ((n - δ : ℤ) - t) * (3 * ((n - δ : ℤ) + t) - (4 * n + 1)) :=
      one_le_mul_of_one_le_of_one_le (by omega) (by omega)
    ring_nf at h2 hH2 hquad
    linarith
  · push Not at hsplit
    zify [ht1, ht_le_n, hδ_le_n, h1_le_nd, h1_le_n] at h4 hH2 hedge hsplit hδ hn ht1 ht2
    have hlin : (0 : ℤ) ≤ (n + 1 : ℤ) * ((n + 3 * δ + 1 : ℤ) - 3 * t) :=
      mul_nonneg (by omega) (by omega)
    set m : ℤ := (n : ℤ) - 6 * (δ : ℤ)
    set d : ℤ := (δ : ℤ) - 1
    have hm : 0 ≤ m := by omega
    have hd : 0 ≤ d := by omega
    have hpoly : (0 : ℤ) < 2 * m ^ 2 + 9 * m * d + 10 * m + 9 * d + 8 := by positivity
    ring_nf at h4 hH2 hlin hpoly
    linarith

private lemma sClosure_minDegree_ge_and_card_gt {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k δ : ℕ}
    (hmin : δ ≤ G.minDegree)
    (hedge : (HGraph (Fintype.card V) k (δ + 1)).edgeFinset.card < G.edgeFinset.card) :
    let G' := sClosure (Fintype.card V + k) G
    let _ := Classical.decRel G'.Adj
    δ ≤ G'.minDegree ∧
      (HGraph (Fintype.card V) k (δ + 1)).edgeFinset.card < G'.edgeFinset.card := by
  classical
  set n := Fintype.card V
  let G' := sClosure (n + k) G
  have hle : G ≤ G' := le_sClosure (n + k) G
  refine ⟨hmin.trans (minDegree_le_minDegree hle), hedge.trans_le ?_⟩
  exact Finset.card_le_card (edgeFinset_mono hle)

/-- **Theorem 3.6**: if `k < δ`, `6 * δ - 5 * k + 5 ≤ Fintype.card V`,
`δ ≤ G.minDegree`, and `(HGraph (Fintype.card V) k (δ + 1)).edgeFinset.card < G.edgeFinset.card`,
then either `G` is `k`-Hamiltonian or `G` is a spanning subgraph of `HGraph (Fintype.card V) k δ`
or `LGraph (Fintype.card V) k δ`. -/
theorem isKHamiltonian_or_isSpanningSubgraphOf_of_card_edgeFinset_gt
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {k δ : ℕ} (hk : k < δ) (hn : 6 * δ - 5 * k + 5 ≤ Fintype.card V)
    (hmin : δ ≤ G.minDegree)
    (hedge : (HGraph (Fintype.card V) k (δ + 1)).edgeFinset.card < G.edgeFinset.card) :
    IsKHamiltonian G k ∨
      IsSpanningSubgraphOf G (HGraph (Fintype.card V) k δ) ∨
      IsSpanningSubgraphOf G (LGraph (Fintype.card V) k δ) := by
  classical
  obtain ⟨hmin', hedge'⟩ := sClosure_minDegree_ge_and_card_gt (k := k) hmin hedge
  exact isKHamiltonian_or_isSpanningSubgraphOf_of_sClosure_bounds hk (by omega) hmin'
    fun t ht1 ht2 h4 h2 ↦ not_sClosed_bounds_of_card_edgeFinset_gt hk hn hedge' ht1 ht2 h4 h2

/-- **Theorem 3.5 (`\label{thmFKL}`, Füredi–Kostochka–Luo 2019)**: if `k < δ`,
`6 * δ - 5 * k + 5 ≤ Fintype.card V`, `δ ≤ G.minDegree`, and
`(HGraph (Fintype.card V) k (δ + 1)).edgeFinset.card < G.edgeFinset.card`, then either `G` is
`k`-edge-Hamiltonian or `G` is a spanning subgraph of `HGraph (Fintype.card V) k δ` or
`LGraph (Fintype.card V) k δ`. -/
theorem isKEdgeHamiltonian_or_isSpanningSubgraphOf_of_card_edgeFinset_gt
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {k δ : ℕ} (hk : k < δ) (hn : 6 * δ - 5 * k + 5 ≤ Fintype.card V)
    (hmin : δ ≤ G.minDegree)
    (hedge : (HGraph (Fintype.card V) k (δ + 1)).edgeFinset.card < G.edgeFinset.card) :
    IsKEdgeHamiltonian G k ∨
      IsSpanningSubgraphOf G (HGraph (Fintype.card V) k δ) ∨
      IsSpanningSubgraphOf G (LGraph (Fintype.card V) k δ) := by
  classical
  set n := Fintype.card V
  let G' := sClosure (n + k) G
  obtain ⟨hmin', hedge'⟩ := sClosure_minDegree_ge_and_card_gt (k := k) hmin hedge
  rcases sClosed_structure_of_bounds hk (by omega) hmin'
    (fun t ht1 ht2 h4 h2 ↦ not_sClosed_bounds_of_card_edgeFinset_gt hk hn hedge' ht1 ht2 h4 h2) with
    htop | hH | hL | ⟨C, F, hC_cl, hC_card, hFC, hF_ge, hF_le, hF_univ, hdeg_nbr, hUF_nadj⟩
  · left
    exact isKEdgeHamiltonian_of_sClosure (by
      change IsKEdgeHamiltonian G' k
      dsimp [G'] at htop ⊢
      rw [htop]
      exact isKEdgeHamiltonian_top (by omega))
  · exact .inr (.inl hH)
  · exact .inr (.inr hL)
  · left
    apply isKEdgeHamiltonian_of_sClosure
    have hH_card : Cᶜ.card = δ - k := by rw [Finset.card_compl, hC_card]; omega
    exact isKEdgeHamiltonian_of_sClosed_middle_frontier hk hC_cl hFC hF_ge hF_le hH_card hF_univ
      (fun v hv ↦ (hdeg_nbr v hv).1) hUF_nadj

/-- **Corollary 3.7**: if `k < δ`, `6 * δ - 5 * k + 5 ≤ Fintype.card V`, `δ ≤ G.minDegree`, and
`(HGraph (Fintype.card V) k δ).edgeFinset.card ≤ G.edgeFinset.card`, then either `G` is both
`k`-edge-Hamiltonian and `k`-Hamiltonian or `G` is isomorphic to `HGraph (Fintype.card V) k δ`. -/
theorem isKEdgeHamiltonian_and_isKHamiltonian_or_iso_HGraph_of_card_edgeFinset_ge
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {k δ : ℕ} (hk : k < δ) (hn : 6 * δ - 5 * k + 5 ≤ Fintype.card V)
    (hmin : δ ≤ G.minDegree)
    (hedge : (HGraph (Fintype.card V) k δ).edgeFinset.card ≤ G.edgeFinset.card) :
    (IsKEdgeHamiltonian G k ∧ IsKHamiltonian G k) ∨
      Nonempty (G ≃g HGraph (Fintype.card V) k δ) := by
  classical
  set n := Fintype.card V
  have hlt : (HGraph n k (δ + 1)).edgeFinset.card < G.edgeFinset.card :=
    (card_edgeFinset_HGraph_succ_lt_HGraph_of_fkl_bound hk (by omega)).trans_le hedge
  have hEH := isKEdgeHamiltonian_or_isSpanningSubgraphOf_of_card_edgeFinset_gt hk hn hmin hlt
  have hKH := isKHamiltonian_or_isSpanningSubgraphOf_of_card_edgeFinset_gt hk hn hmin hlt
  have hL_elim : IsSpanningSubgraphOf G (LGraph n k δ) →
      Nonempty (G ≃g HGraph n k δ) := fun hL ↦ by
    by_cases hk2 : k + 2 ≤ δ
    · exfalso
      have hL_lt := card_edgeFinset_LGraph_lt_HGraph (n := n) (k := k) (δ := δ) hk2 (by omega)
      have hG_le := hL.card_edgeFinset_le
      omega
    · have hδ_eq : δ = k + 1 := by omega
      subst hδ_eq
      have hH : IsSpanningSubgraphOf G (HGraph n k (k + 1)) :=
        hL.trans (Iso.isSpanningSubgraphOf (LGraph_succ_iso_HGraph_succ n k))
      exact hH.iso_of_card_edgeFinset_eq (le_antisymm hH.card_edgeFinset_le hedge)
  rcases hEH with h1 | hH | hL
  · rcases hKH with h2 | hH | hL
    · exact .inl ⟨h1, h2⟩
    · exact .inr (hH.iso_of_card_edgeFinset_eq (le_antisymm hH.card_edgeFinset_le hedge))
    · exact .inr (hL_elim hL)
  · exact .inr (hH.iso_of_card_edgeFinset_eq (le_antisymm hH.card_edgeFinset_le hedge))
  · exact .inr (hL_elim hL)

/-- **Corollary 1.3**: if `1 ≤ δ`, `6 * δ ≤ Fintype.card V`,
`δ ≤ G.minDegree`, and `(HGraph (Fintype.card V) 0 δ).edgeFinset.card ≤ G.edgeFinset.card`, then
either `G` is Hamiltonian or `G` is isomorphic to `HGraph (Fintype.card V) 0 δ`. -/
theorem isHamiltonian_or_iso_HGraph_of_card_edgeFinset_ge
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {δ : ℕ} (hδ : 1 ≤ δ) (hn : 6 * δ ≤ Fintype.card V)
    (hmin : δ ≤ G.minDegree)
    (hedge : (HGraph (Fintype.card V) 0 δ).edgeFinset.card ≤ G.edgeFinset.card) :
    G.IsHamiltonian ∨ Nonempty (G ≃g HGraph (Fintype.card V) 0 δ) := by
  classical
  set n := Fintype.card V
  let G' := sClosure n G
  have hle : G ≤ G' := le_sClosure n G
  have hmin' : δ ≤ G'.minDegree := hmin.trans (minDegree_le_minDegree hle)
  have hedge' : (HGraph n 0 δ).edgeFinset.card ≤ G'.edgeFinset.card :=
    hedge.trans (Finset.card_le_card (edgeFinset_mono hle))
  rcases isHamiltonian_or_isSpanningSubgraphOf_of_sClosure_bounds hδ (by omega) hmin'
    (fun t ht1 ht2 h4 h2 ↦
      not_sClosed_bounds_of_card_edgeFinset_ge_HGraph_zero hδ hn hedge' ht1 ht2 h4 h2) with
    hHam | hH | hL
  · exact .inl hHam
  · exact .inr (hH.iso_of_card_edgeFinset_eq (le_antisymm hH.card_edgeFinset_le hedge))
  · right
    by_cases hδ2 : 2 ≤ δ
    · exfalso
      have hL_lt := card_edgeFinset_LGraph_lt_HGraph
        (n := Fintype.card V) (k := 0) (δ := δ) hδ2 (by omega)
      have hG_le := hL.card_edgeFinset_le
      exact absurd (hG_le.trans_lt hL_lt) (not_lt.mpr hedge)
    · have hδ1 : δ = 1 := by omega
      subst hδ1
      have hH : IsSpanningSubgraphOf G (HGraph n 0 1) :=
        hL.trans (Iso.isSpanningSubgraphOf (LGraph_succ_iso_HGraph_succ n 0))
      exact hH.iso_of_card_edgeFinset_eq (le_antisymm hH.card_edgeFinset_le hedge)

end EdgeStabilityTheorems

end Papers.arxiv_2109_01973
