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

public import Papers.arxiv_2112_07524.BlockGluing

import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.SimpleGraph.Connectivity.Block

/-!
# Block Decomposition, Parametric Equivalence (Theorems 5 & 6), and Corollary 1

This module formalizes Section 4 of Magne, Paul, Sharma, and Thilikos (`arXiv:2112.07524`):

1. **Universal layout rooting & treewidth–degree bound**: `rootedEtw_le_etw_add_edeg`
   (`rootedEtw G u ≤ etw G + edeg G u`) and `etw_le_treewidth_mul_maxEdeg`
   (`etw G ≤ tw(G) * Δ_e(G)`).
2. **Biconnected degree bound & Lemma 2**: `biconnected_edeg_le_etw_sq`,
   `biconnected_maxEdeg_le_etw_sq`, `rootedEtw_le_etw_sq_add`, and
   `lemma2_biconnected_rooted_layout` (`rootedEtw G u ≤ etw G ^ 2 + 2 * etw G`).
3. **Theorem 5 (`etw_le_blockMax_etw_sq_add`, `etw_le_blockMax_etw_sq_add_two`)**:
   `etw(G) ≤ max_{B ∈ bc(G)} (etw(B)^2 + etw(B))`.
4. **Theorem 6 (`blockParam_le_etw_sq`, `etw_le_blockParam_quartic`,
   `etw_paramEquiv_blockParam`)**: `√p(G) ≤ etw(G) ≤ p(G)^4 + p(G)^2`, proving
   `etw ∼ max_{B ∈ bc(G)} max(Δ_e(B), tw(B))`.
5. **Corollary 1 (`corollary1_layout_dichotomy`, `corollary1_from_block_tree_decomps`)**:
   constructive layout certification of `etw(G) = O(k^4)` (`≤ (5k + 5) * k^2` from width-`(5k + 4)`
   block tree decompositions, and `≤ (k + 1) * k^2` whenever `etw(G) ≤ k`).
-/

public section

namespace Papers.arxiv_2112_07524

open Combinatorics SimpleGraph

/-! ### 1. Universal Layout Rooting and Treewidth–Degree Upper Bound -/

section UniversalBounds

variable {V E : Type*}

private lemma reachable_of_eq' {W : Type*} {G : SimpleGraph W} {a a' b b' : W}
    (ha : a = a') (hb : b = b') (h : G.Reachable a' b') : G.Reachable a b := by
  subst ha; subst hb; exact h

/-- Moving a vertex `u` to the front of an optimal layout increases the edge-treewidth cost by at
most `edeg G u`: `rootedEtw G u ≤ etw G + edeg G u` for every finite loopless multigraph `G`. -/
theorem rootedEtw_le_etw_add_edeg [Finite V] [Finite E] {G : Multigraph V E}
    (hG : G.IsLoopless) (u : V) : rootedEtw G u ≤ etw G + edeg G u := by
  classical
  rw [rootedEtw_le_iff]
  rcases hasEtwLe_iff.mp (hasEtwLe_etw G) with ⟨n, L, hL⟩
  let i₀ : Fin n := L.symm u
  have hi₀_lt : i₀.1 < n := i₀.isLt
  have hn : 0 < n := Fin.pos i₀
  let f : Fin n → Fin n := fun j ↦
    if j.1 = 0 then i₀
    else if j.1 ≤ i₀.1 then ⟨j.1 - 1, by have := j.isLt; omega⟩
    else j
  let g : Fin n → Fin n := fun k ↦
    if k.1 = i₀.1 then ⟨0, hn⟩
    else if h : k.1 < i₀.1 then ⟨k.1 + 1, by omega⟩
    else k
  have hfg : Function.LeftInverse g f := by
    intro j
    have hj := j.isLt
    apply Fin.ext
    dsimp only [f, g]
    split_ifs <;> (try dsimp only at *) <;> omega
  have hgf : Function.RightInverse g f := by
    intro k
    have hk := k.isLt
    apply Fin.ext
    dsimp only [f, g]
    split_ifs <;> (try dsimp only at *) <;> omega
  let σ : Fin n ≃ Fin n := ⟨f, g, hfg, hgf⟩
  let L' : Fin n ≃ V := σ.trans L
  have hL'0 : L' ⟨0, hn⟩ = u := by
    change L (f ⟨0, hn⟩) = u
    simp [f, i₀]
  refine hasRootedEtwLe_iff.mpr ⟨n, hn, L', hL'0, layoutCost_le_iff.mpr fun j ↦ ?_⟩
  rw [deltaEC_eq]
  have hj_lt := j.isLt
  by_cases hj0 : j.1 = 0
  · have hS0 : layoutSuffix L' j = Set.univ := by
      ext v; simp only [mem_layoutSuffix_iff, Set.mem_univ, iff_true]
      exact (Nat.le_of_eq hj0).trans (Nat.zero_le _)
    have hcut_empty : edgeCut G (layoutComp G L' j) = ∅ := by
      ext e; simp only [mem_edgeCut_iff, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      intro a ha b hb hlink
      apply hb
      have hreach_a := (mem_layoutComp_iff.mp ha).2
      have hab : (G.toSimpleGraph.induce (layoutSuffix L' j)).Adj
          ⟨a, (mem_layoutComp_iff.mp ha).1⟩ ⟨b, hS0.symm ▸ Set.mem_univ b⟩ :=
        (Multigraph.toSimpleGraph_adj _).mpr
          ((G.adj_iff).mpr ⟨hG.ne_of_isLink hlink, e, hlink.ends_eq⟩)
      exact mem_layoutComp_iff.mpr ⟨hS0.symm ▸ Set.mem_univ b, hreach_a.trans hab.reachable⟩
    rw [hcut_empty, Set.ncard_empty]; omega
  · by_cases hji : j.1 ≤ i₀.1
    · let j' : Fin n := ⟨j.1 - 1, by omega⟩
      have hL'j : L' j = L j' := by
        change L (f j) = L j'
        simp only [f, hj0, ↓reduceIte, hji]
        rfl
      have hS_eq : layoutSuffix L' j = layoutSuffix L j' \ {u} := by
        ext v
        simp only [mem_layoutSuffix_iff, Set.mem_sdiff, Set.mem_singleton_iff]
        have hv_symm : L'.symm v = g (L.symm v) := rfl
        rw [hv_symm]
        have huv : v = u ↔ L.symm v = i₀ := by
          constructor
          · rintro rfl; rfl
          · intro h; exact (L.apply_symm_apply v).symm.trans (congrArg L h |>.trans
              (L.apply_symm_apply u))
        rw [huv]
        change j.1 ≤ (g (L.symm v)).1 ↔ j'.1 ≤ (L.symm v).1 ∧ L.symm v ≠ i₀
        have hv_lt := (L.symm v).isLt
        dsimp only [g, j']
        split_ifs with h1 h2
        · constructor
          · intro h; dsimp only at h; omega
          · rintro ⟨_, hne⟩; exact (hne (Fin.ext h1)).elim
        · constructor
          · intro h; dsimp only at h; exact ⟨by omega, fun heq ↦ h1 (congrArg Fin.val heq)⟩
          · rintro ⟨h, _⟩; dsimp only; omega
        · constructor
          · intro h; exact ⟨by omega, fun heq ↦ h1 (congrArg Fin.val heq)⟩
          · rintro ⟨h, _⟩; omega
      have hcomp_sub : layoutComp G L' j ⊆ layoutComp G L j' := by
        intro v hv
        rcases mem_layoutComp_iff.mp hv with ⟨hvS, ⟨p⟩⟩
        have hvS' : v ∈ layoutSuffix L j' := ((Set.ext_iff.mp hS_eq v).mp hvS).1
        refine mem_layoutComp_iff.mpr ⟨hvS', ?_⟩
        let emb : G.toSimpleGraph.induce (layoutSuffix L' j) →g
            G.toSimpleGraph.induce (layoutSuffix L j') :=
          ⟨fun z ↦ ⟨z.1, ((Set.ext_iff.mp hS_eq z.1).mp z.2).1⟩, fun hab ↦ hab⟩
        exact reachable_of_eq' (Subtype.ext hL'j.symm) rfl ⟨p.map emb⟩
      have hcut_sub : edgeCut G (layoutComp G L' j) ⊆
          edgeCut G (layoutComp G L j') ∪ {e : E | G.Inc e u} := by
        intro e he
        rcases mem_edgeCut_iff.mp he with ⟨a, ha, b, hb, hlink⟩
        by_cases hbu : b = u
        · right; exact (G.inc_iff).mpr (hbu ▸ hlink.right_mem)
        · left
          refine mem_edgeCut_iff.mpr ⟨a, hcomp_sub ha, b, fun hbC ↦ hb ?_, hlink⟩
          have hbS' : b ∈ layoutSuffix L' j := hS_eq.symm ▸ ⟨(mem_layoutComp_iff.mp hbC).1, hbu⟩
          have hab : (G.toSimpleGraph.induce (layoutSuffix L' j)).Adj
              ⟨a, (mem_layoutComp_iff.mp ha).1⟩ ⟨b, hbS'⟩ :=
            (Multigraph.toSimpleGraph_adj _).mpr
              ((G.adj_iff).mpr ⟨hG.ne_of_isLink hlink, e, hlink.ends_eq⟩)
          exact mem_layoutComp_iff.mpr ⟨hbS', (mem_layoutComp_iff.mp ha).2.trans hab.reachable⟩
      have hcard : (edgeCut G (layoutComp G L' j)).ncard ≤
          (edgeCut G (layoutComp G L j')).ncard + {e : E | G.Inc e u}.ncard :=
        (Set.ncard_le_ncard hcut_sub (Set.toFinite _)).trans
          (Set.ncard_union_le (edgeCut G (layoutComp G L j')) {e : E | G.Inc e u})
      have h1 : (edgeCut G (layoutComp G L j')).ncard ≤ etw G := by
        rw [← deltaEC_eq]; exact (le_layoutCost (deltaEC G L) j').trans hL
      rw [← edeg_eq] at hcard
      exact hcard.trans (Nat.add_le_add_right h1 _)
    · have hL'j : L' j = L j := by
        change L (f j) = L j
        simp only [f, hj0, ↓reduceIte, hji]
      have hS_eq : layoutSuffix L' j = layoutSuffix L j := by
        ext v
        simp only [mem_layoutSuffix_iff]
        have hv_symm : L'.symm v = g (L.symm v) := rfl
        rw [hv_symm]
        change j.1 ≤ (g (L.symm v)).1 ↔ j.1 ≤ (L.symm v).1
        have hv_lt := (L.symm v).isLt
        dsimp only [g]
        split_ifs <;> (try dsimp only) <;> omega
      have hcomp_eq : layoutComp G L' j = layoutComp G L j := by
        ext v
        simp only [mem_layoutComp_iff]
        constructor
        · rintro ⟨hvS, ⟨p⟩⟩
          refine ⟨hS_eq ▸ hvS, ?_⟩
          let emb : G.toSimpleGraph.induce (layoutSuffix L' j) →g
              G.toSimpleGraph.induce (layoutSuffix L j) :=
            ⟨fun z ↦ ⟨z.1, hS_eq ▸ z.2⟩, fun hab ↦ hab⟩
          exact reachable_of_eq' (Subtype.ext hL'j.symm) rfl ⟨p.map emb⟩
        · rintro ⟨hvS, ⟨p⟩⟩
          refine ⟨hS_eq.symm ▸ hvS, ?_⟩
          let emb : G.toSimpleGraph.induce (layoutSuffix L j) →g
              G.toSimpleGraph.induce (layoutSuffix L' j) :=
            ⟨fun z ↦ ⟨z.1, hS_eq.symm ▸ z.2⟩, fun hab ↦ hab⟩
          exact reachable_of_eq' (Subtype.ext hL'j) rfl ⟨p.map emb⟩
      rw [hcomp_eq, ← deltaEC_eq]
      exact ((le_layoutCost (deltaEC G L) j).trans hL).trans (Nat.le_add_right _ _)

/-- Every cut edge of `S` is incident to a vertex in `vertexBoundary G S`, giving
`|edgeCut G S| ≤ |vertexBoundary G S| * Δ_e(G)`. -/
theorem ncard_edgeCut_le_ncard_vertexBoundary_mul_maxEdeg [Finite V] [Finite E]
    {G : Multigraph V E} (hG : G.IsLoopless) (S : Set V) :
    (edgeCut G S).ncard ≤ (vertexBoundary G S).ncard * maxEdeg G := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let _ : Fintype E := Fintype.ofFinite E
  let B : Finset V := (vertexBoundary G S).toFinset
  have hcov : (edgeCut G S).toFinset ⊆ B.biUnion (fun v ↦ Finset.univ.filter fun e : E ↦ G.Inc e v)
    := by
    intro e he
    rw [Set.mem_toFinset] at he
    rcases mem_edgeCut_iff.mp he with ⟨a, ha, b, hb, hlink⟩
    have hbB : b ∈ B := by
      rw [Set.mem_toFinset]
      exact mem_vertexBoundary_iff.mpr
        ⟨hb, a, ha, (G.adj_iff).mpr ⟨hG.ne_of_isLink hlink, e, hlink.ends_eq⟩⟩
    exact Finset.mem_biUnion.mpr ⟨b, hbB, Finset.mem_filter.mpr
      ⟨Finset.mem_univ e, (G.inc_iff).mpr hlink.right_mem⟩⟩
  calc (edgeCut G S).ncard
      = (edgeCut G S).toFinset.card := by rw [← Set.ncard_coe_finset, Set.coe_toFinset]
    _ ≤ (B.biUnion (fun v ↦ Finset.univ.filter fun e : E ↦ G.Inc e v)).card :=
        Finset.card_le_card hcov
    _ ≤ ∑ v ∈ B, (Finset.univ.filter fun e : E ↦ G.Inc e v).card := Finset.card_biUnion_le
    _ ≤ ∑ _v ∈ B, maxEdeg G := Finset.sum_le_sum fun v _ ↦ by
        have heq : (Finset.univ.filter fun e : E ↦ G.Inc e v).card = edeg G v := by
          rw [edeg_eq, ← Set.ncard_coe_finset]; congr 1; ext e; simp
        rw [heq]; exact edeg_le_maxEdeg G v
    _ = B.card * maxEdeg G := by rw [Finset.sum_const, smul_eq_mul]
    _ = (vertexBoundary G S).ncard * maxEdeg G := by
        rw [← Set.ncard_coe_finset, Set.coe_toFinset]

/-- For every finite loopless multigraph `G`, `etw(G) ≤ tw(G) * Δ_e(G)`. -/
theorem etw_le_treewidth_mul_maxEdeg [Finite V] [Finite E] {G : Multigraph V E}
    (hG : G.IsLoopless) : etw G ≤ G.toSimpleGraph.treewidth * maxEdeg G := by
  rw [etw_le_iff, treewidth_eq_twLayout G]
  rcases hasTwLayoutLe_iff.mp (hasTwLayoutLe_twLayout G) with ⟨n, L, hL⟩
  refine hasEtwLe_iff.mpr ⟨n, L, layoutCost_le_iff.mpr fun i ↦ ?_⟩
  rw [deltaEC_eq]
  have h1 := ncard_edgeCut_le_ncard_vertexBoundary_mul_maxEdeg hG (layoutComp G L i)
  rw [← deltaVC_eq] at h1
  exact h1.trans (Nat.mul_le_mul_right _ ((le_layoutCost (deltaVC G L) i).trans hL))

end UniversalBounds

/-! ### 2. Biconnected Edge-Degree Bound and Lemma 2 -/

section Biconnected

variable {V E : Type*}

/-- For every biconnected (connected, cut-vertex-free) finite loopless multigraph `G` and every
vertex `u`, `edeg G u ≤ etw G ^ 2`. -/
theorem biconnected_edeg_le_etw_sq [Finite V] [Finite E] {G : Multigraph V E}
    (hG : G.IsLoopless) (hconn : G.toSimpleGraph.Connected)
    (hcut : ∀ v : V, ¬ G.toSimpleGraph.IsCutVertex v) (u : V) :
    edeg G u ≤ etw G ^ 2 := by
  classical
  rcases hasEtwLe_iff.mp (hasEtwLe_etw G) with ⟨n, L, hL⟩
  let i₀ : Fin n := L.symm u
  let k : ℕ := etw G
  have hk_step : ∀ j : Fin n, (edgeCut G (layoutComp G L j)).ncard ≤ k := fun j ↦ by
    rw [← deltaEC_eq]; exact (le_layoutCost (deltaEC G L) j).trans hL
  by_cases hn1 : n ≤ 1
  · have hempty : {e : E | G.Inc e u} = ∅ := by
      ext e; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro hinc
      rcases G.inc_iff_exists_isLink.mp hinc with ⟨w, hlink⟩
      have hne : u ≠ w := hG.ne_of_isLink hlink
      have hlt1 := (L.symm u).isLt; have hlt2 := (L.symm w).isLt
      exact hne (L.symm.injective (Fin.ext (by omega)))
    rw [edeg_eq, hempty, Set.ncard_empty]; exact Nat.zero_le _
  · by_cases hi0 : i₀.1 = 0
    · have hn2 : 1 < n := by omega
      let i₁ : Fin n := ⟨1, hn2⟩
      have hS1 : layoutSuffix L i₁ = {v : V | v ≠ u} := by
        ext v; simp only [mem_layoutSuffix_iff, Set.mem_ofPred_eq]
        constructor
        · intro h hv; subst hv; change 1 ≤ i₀.1 at h; omega
        · intro hv; change 1 ≤ (L.symm v).1
          have hne : (L.symm v).1 ≠ 0 := fun h0 ↦
            hv (L.symm.injective (Fin.ext (h0.trans hi0.symm)))
          omega
      have hcomp1 : layoutComp G L i₁ = {v : V | v ≠ u} := by
        ext v; simp only [mem_layoutComp_iff]
        constructor
        · intro hv; exact hS1 ▸ hv.1
        · intro hv
          have hvS1 : v ∈ layoutSuffix L i₁ := by rw [hS1]; exact hv
          refine ⟨hvS1, ?_⟩
          have hL1_ne : L i₁ ≠ u := by
            have := self_mem_layoutSuffix L i₁; rw [hS1] at this; exact this
          obtain ⟨p, hp⟩ := (hconn (L i₁) v).exists_walk_notMem_support_of_not_isCutVertex
            (hcut u) hL1_ne hv
          have hp_sub : ∀ x ∈ p.support, x ∈ layoutSuffix L i₁ := fun x hx ↦ by
            rw [hS1]; intro hxu; exact hp (hxu ▸ hx)
          exact ⟨p.induce (layoutSuffix L i₁) hp_sub⟩
      have hsub : {e : E | G.Inc e u} ⊆ edgeCut G (layoutComp G L i₁) := by
        intro e he
        rcases G.inc_iff_exists_isLink.mp he with ⟨w, hlink⟩
        have hwu : w ≠ u := (hG.ne_of_isLink hlink).symm
        exact mem_edgeCut_iff.mpr ⟨w, by rw [hcomp1]; exact hwu, u,
          fun hu ↦ by rw [hcomp1] at hu; exact hu rfl, hlink.symm⟩
      have hle_k : edeg G u ≤ k := by
        rw [edeg_eq]; exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (hk_step i₁)
      exact hle_k.trans (by rw [sq]; exact Nat.le_mul_self k)
    · have hpos_i0 : 0 < i₀.1 := Nat.pos_of_ne_zero hi0
      let E_prev : Set E := {e : E | ∃ w : V, G.IsLink e u w ∧ L.symm w < i₀}
      let E_next : Set E := {e : E | ∃ w : V, G.IsLink e u w ∧ i₀ < L.symm w}
      have hE_sub : {e : E | G.Inc e u} ⊆ E_prev ∪ E_next := by
        intro e he
        rcases G.inc_iff_exists_isLink.mp he with ⟨w, hlink⟩
        have hne : L.symm w ≠ i₀ := L.symm.injective.ne (hG.ne_of_isLink hlink).symm
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact Or.inl ⟨w, hlink, hlt⟩
        · exact Or.inr ⟨w, hlink, hgt⟩
      let S' : Set V := {w : V | i₀ < L.symm w}
      let G' : SimpleGraph S' := G.toSimpleGraph.induce S'
      let _ : Fintype S' := Fintype.ofFinite S'
      let _ : Fintype G'.ConnectedComponent := Fintype.ofFinite G'.ConnectedComponent
      let CompSet : Finset G'.ConnectedComponent :=
        Finset.univ.filter fun C ↦ ∃ w : S', G'.connectedComponentMk w = C ∧ G.Adj u w.1
      have hC_in_comp : ∀ C ∈ CompSet, ∀ w : S', G'.connectedComponentMk w = C →
          w.1 ∈ layoutComp G L i₀ := by
        intro C hC w hwC
        rcases (Finset.mem_filter.mp hC).2 with ⟨w₀, hw₀C, hadj0⟩
        have hreach0 : G'.Reachable w₀ w :=
          SimpleGraph.ConnectedComponent.exact (hw₀C.trans hwC.symm)
        have hS'_sub : ∀ z : S', z.1 ∈ layoutSuffix L i₀ := fun z ↦
          mem_layoutSuffix_iff.mpr (le_of_lt z.2)
        let emb : G' →g G.toSimpleGraph.induce (layoutSuffix L i₀) :=
          ⟨fun z ↦ ⟨z.1, hS'_sub z⟩, fun h ↦ h⟩
        have hstep0 : (G.toSimpleGraph.induce (layoutSuffix L i₀)).Adj
            ⟨L i₀, self_mem_layoutSuffix L i₀⟩ ⟨w₀.1, hS'_sub w₀⟩ := by
          have hu_eq : L i₀ = u := L.apply_symm_apply u
          exact (Multigraph.toSimpleGraph_adj _).mpr (hu_eq.symm ▸ hadj0)
        exact mem_layoutComp_iff.mpr ⟨hS'_sub w, hstep0.reachable.trans (hreach0.map emb)⟩
      have hex_exit : ∀ C ∈ CompSet,
          ∃ e : E, ∃ a : S', G'.connectedComponentMk a = C ∧
            ∃ b : V, L.symm b < i₀ ∧ G.IsLink e a.1 b := by
        intro C hC
        rcases (Finset.mem_filter.mp hC).2 with ⟨w₀, hw₀C, _⟩
        let v₀ : V := L ⟨0, by omega⟩
        have hv₀_lt : L.symm v₀ < i₀ := by
          change (L.symm (L ⟨0, by omega⟩)).1 < i₀.1; simp [hpos_i0]
        have hv₀_ne_u : v₀ ≠ u := fun h ↦ ne_of_lt hv₀_lt (congrArg L.symm h)
        have hw₀_ne_u : w₀.1 ≠ u := fun h ↦ ne_of_gt w₀.2 (congrArg L.symm h)
        obtain ⟨p, hp⟩ := (hconn w₀.1 v₀).exists_walk_notMem_support_of_not_isCutVertex
          (hcut u) hw₀_ne_u hv₀_ne_u
        let A : Set V := {z : V | ∃ hz : z ∈ S', G'.connectedComponentMk ⟨z, hz⟩ = C}
        have hw₀A : w₀.1 ∈ A := ⟨w₀.2, hw₀C⟩
        have hv₀nA : v₀ ∉ A := fun ⟨hv₀S, _⟩ ↦ not_lt.mpr (le_of_lt hv₀_lt) hv₀S
        obtain ⟨a, ⟨haS, haC⟩, b, hbA, hbp, hab⟩ := walk_exists_exit_edge p hw₀A hv₀nA
        have hbu : b ≠ u := fun h ↦ hp (h ▸ hbp)
        have hbnS' : b ∉ S' := by
          intro hbS; apply hbA; refine ⟨hbS, ?_⟩
          have hab' : G'.Adj ⟨a, haS⟩ ⟨b, hbS⟩ := hab
          exact (SimpleGraph.ConnectedComponent.eq.mpr hab'.reachable).symm.trans haC
        have hblt : L.symm b < i₀ :=
          lt_of_le_of_ne (not_lt.mp hbnS') fun h ↦ hbu (L.symm.injective h)
        rcases (G.adj_iff).mp ((Multigraph.toSimpleGraph_adj _).mp hab) with ⟨_, e, he⟩
        exact ⟨e, ⟨a, haS⟩, haC, b, hblt, (G.isLink_iff).mpr he⟩
      have hprev_add_r : E_prev.ncard + CompSet.card ≤ k := by
        let fExit : {C // C ∈ CompSet} → E := fun C ↦ (hex_exit C.1 C.2).choose
        have hfExit_inj : Function.Injective fExit := by
          intro ⟨C₁, hC₁⟩ ⟨C₂, hC₂⟩ heq
          apply Subtype.ext
          obtain ⟨a₁, ha₁C, b₁, hb₁lt, hlink₁⟩ := (hex_exit C₁ hC₁).choose_spec
          obtain ⟨a₂, ha₂C, b₂, hb₂lt, hlink₂⟩ := (hex_exit C₂ hC₂).choose_spec
          have heq' : (hex_exit C₁ hC₁).choose = (hex_exit C₂ hC₂).choose := heq
          have hpair : s(a₁.1, b₁) = s(a₂.1, b₂) :=
            hlink₁.ends_eq.symm.trans ((congrArg G.ends heq').trans hlink₂.ends_eq)
          rcases Sym2.eq_iff.mp hpair with ⟨ha, _⟩ | ⟨hab, _⟩
          · exact ha₁C.symm.trans (congrArg G'.connectedComponentMk (Subtype.ext ha) |>.trans ha₂C)
          · exfalso
            have h1 : i₀ < L.symm a₁.1 := a₁.2
            rw [hab] at h1; exact not_lt.mpr (le_of_lt hb₂lt) h1
        let exitE : Set E := fExit '' Set.univ
        have hexit_card : exitE.ncard = CompSet.card := by
          rw [Set.ncard_image_of_injective _ hfExit_inj, Set.ncard_univ,
            Nat.card_eq_fintype_card, Fintype.card_coe]
        have hdisj : Disjoint E_prev exitE := by
          rw [Set.disjoint_left]
          intro e he1 he2
          rcases he1 with ⟨w, hlink1, _⟩
          rcases he2 with ⟨⟨C, hC⟩, _, hfe⟩
          obtain ⟨a, _, b, hblt, hlink2⟩ := (hex_exit C hC).choose_spec
          have hfe' : (hex_exit C hC).choose = e := hfe
          have hu_mem : u ∈ G.ends (hex_exit C hC).choose := by rw [hfe']; exact hlink1.left_mem
          rw [hlink2.ends_eq, Sym2.mem_iff] at hu_mem
          rcases hu_mem with hu_a | hu_b
          · have hlt : i₀ < L.symm a.1 := a.2; rw [← hu_a] at hlt; exact lt_irrefl _ hlt
          · have hlt := hblt; rw [← hu_b] at hlt; exact lt_irrefl _ hlt
        have hsub_cut : E_prev ∪ exitE ⊆ edgeCut G (layoutComp G L i₀) := by
          intro e he
          rcases he with ⟨w, hlink, hwlt⟩ | ⟨⟨C, hC⟩, _, hfe⟩
          · have huC : u ∈ layoutComp G L i₀ := by
              have h : L i₀ ∈ layoutComp G L i₀ :=
                mem_layoutComp_iff.mpr ⟨self_mem_layoutSuffix L i₀, Reachable.refl _⟩
              rwa [L.apply_symm_apply] at h
            have hwnC : w ∉ layoutComp G L i₀ := fun hw ↦
              not_lt.mpr (mem_layoutSuffix_iff.mp (mem_layoutComp_iff.mp hw).1) hwlt
            exact mem_edgeCut_iff.mpr ⟨u, huC, w, hwnC, hlink⟩
          · rw [← hfe]
            obtain ⟨a, haC, b, hblt, hlink⟩ := (hex_exit C hC).choose_spec
            have haComp := hC_in_comp C hC a haC
            have hbnComp : b ∉ layoutComp G L i₀ := fun hb ↦
              not_lt.mpr (mem_layoutSuffix_iff.mp (mem_layoutComp_iff.mp hb).1) hblt
            exact mem_edgeCut_iff.mpr ⟨a.1, haComp, b, hbnComp, hlink⟩
        rw [← hexit_card, ← Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)]
        exact (Set.ncard_le_ncard hsub_cut (Set.toFinite _)).trans (hk_step i₀)
      let E_C : G'.ConnectedComponent → Set E := fun C ↦
        {e : E | ∃ w : S', G'.connectedComponentMk w = C ∧ G.IsLink e u w.1}
      have hEC_le : ∀ C ∈ CompSet, (E_C C).ncard ≤ k := by
        intro C hC
        let vertsC : Finset S' := Finset.univ.filter fun w : S' ↦ G'.connectedComponentMk w = C
        have hneC : vertsC.Nonempty := by
          rcases (Finset.mem_filter.mp hC).2 with ⟨w₀, hw₀C, _⟩
          exact ⟨w₀, Finset.mem_filter.mpr ⟨Finset.mem_univ w₀, hw₀C⟩⟩
        obtain ⟨w_min, hw_min_mem, hw_min_le⟩ :=
          vertsC.exists_min_image (fun w : S' ↦ L.symm w.1) hneC
        let j : Fin n := L.symm w_min.1
        have hj_gt : i₀ < j := w_min.2
        have hC_sub : ∀ w : S', G'.connectedComponentMk w = C → w.1 ∈ layoutComp G L j := by
          intro w hwC
          have hw_ge : j ≤ L.symm w.1 :=
            hw_min_le w (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hwC⟩)
          have hreach : G'.Reachable w_min w :=
            SimpleGraph.ConnectedComponent.exact
              ((Finset.mem_filter.mp hw_min_mem).2.trans hwC.symm)
          obtain ⟨p⟩ := hreach
          have hp_sub : ∀ z ∈ p.support, z.1 ∈ layoutSuffix L j := fun z hz ↦ by
            have hzC : G'.connectedComponentMk z = C :=
              (SimpleGraph.ConnectedComponent.eq.mpr (p.takeUntil z hz).reachable).symm.trans
                (Finset.mem_filter.mp hw_min_mem).2
            exact mem_layoutSuffix_iff.mpr
              (hw_min_le z (Finset.mem_filter.mpr ⟨Finset.mem_univ z, hzC⟩))
          have hwalk_reach : ∀ {a b : S'} (q : G'.Walk a b) (hq : ∀ z ∈ q.support,
            z.1 ∈ layoutSuffix L j),
              (G.toSimpleGraph.induce (layoutSuffix L j)).Reachable
                ⟨a.1, hq a q.start_mem_support⟩ ⟨b.1, hq b q.end_mem_support⟩ := by
            intro a b q hq
            induction q with
            | nil => exact Reachable.refl _
            | @cons x y c hxy rest ih =>
              have hstep : (G.toSimpleGraph.induce (layoutSuffix L j)).Adj
                  ⟨x.1, hq x (List.mem_cons_self ..)⟩
                  ⟨y.1, hq y (List.mem_cons_of_mem x rest.start_mem_support)⟩ := hxy
              exact hstep.reachable.trans (ih fun z hz ↦ hq z (List.mem_cons_of_mem x hz))
          exact mem_layoutComp_iff.mpr ⟨mem_layoutSuffix_iff.mpr hw_ge,
            reachable_of_eq' (Subtype.ext (L.apply_symm_apply w_min.1)) rfl (hwalk_reach p hp_sub)⟩
        have hunC : u ∉ layoutComp G L j := fun hu ↦
          not_lt.mpr (mem_layoutSuffix_iff.mp (mem_layoutComp_iff.mp hu).1) hj_gt
        have hsub : E_C C ⊆ edgeCut G (layoutComp G L j) := by
          rintro e ⟨w, hwC, hlink⟩
          exact mem_edgeCut_iff.mpr ⟨w.1, hC_sub w hwC, u, hunC, hlink.symm⟩
        exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (hk_step j)
      have hnext_sub : E_next ⊆ ⋃ C ∈ CompSet, E_C C := by
        rintro e ⟨w, hlink, hwgt⟩
        refine Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨⟨w, hwgt⟩, rfl,
          (G.adj_iff).mpr ⟨hG.ne_of_isLink hlink, e, hlink.ends_eq⟩⟩⟩) ⟨⟨w, hwgt⟩, rfl, hlink⟩
      have hnext_card : E_next.ncard ≤ CompSet.card * k := by
        have h1 : E_next.ncard ≤ (⋃ C ∈ CompSet, E_C C).ncard :=
          Set.ncard_le_ncard hnext_sub (Set.toFinite _)
        have h2 : (⋃ C ∈ CompSet, E_C C).ncard ≤ ∑ C ∈ CompSet, (E_C C).ncard := by
          induction CompSet using Finset.cons_induction with
          | empty => simp
          | cons a s ha ih =>
            have hcons : (⋃ C ∈ Finset.cons a s ha, E_C C) = E_C a ∪ ⋃ C ∈ s, E_C C := by
              ext e; simp
            rw [hcons, Finset.sum_cons]
            exact (Set.ncard_union_le _ _).trans (Nat.add_le_add_left ih _)
        have h3 : ∑ C ∈ CompSet, (E_C C).ncard ≤ ∑ _C ∈ CompSet, k :=
          Finset.sum_le_sum fun C hC ↦ hEC_le C hC
        rw [Finset.sum_const, smul_eq_mul] at h3
        exact h1.trans (h2.trans h3)
      have hed : edeg G u ≤ E_prev.ncard + CompSet.card * k := by
        rw [edeg_eq]
        exact (Set.ncard_le_ncard hE_sub (Set.toFinite _)).trans
          ((Set.ncard_union_le E_prev E_next).trans (Nat.add_le_add_left hnext_card _))
      have harith : E_prev.ncard + CompSet.card * k ≤ k ^ 2 := by
        rw [sq]
        rcases Nat.eq_zero_or_pos k with hk0 | hkpos
        · have hp0 : E_prev.ncard = 0 := by omega
          have hr0 : CompSet.card = 0 := by omega
          simp [hk0, hp0, hr0]
        · have h1 : E_prev.ncard * 1 + CompSet.card * k ≤ E_prev.ncard * k + CompSet.card * k :=
            Nat.add_le_add_right (Nat.mul_le_mul_left _ hkpos) _
          have h2 : E_prev.ncard * k + CompSet.card * k = (E_prev.ncard + CompSet.card) * k :=
            (Nat.add_mul _ _ _).symm
          have h3 : (E_prev.ncard + CompSet.card) * k ≤ k * k :=
            Nat.mul_le_mul_right k hprev_add_r
          simpa using h1.trans (h2.le.trans h3)
      exact hed.trans harith

/-- For every biconnected finite loopless multigraph `G`, `Δ_e(G) ≤ etw(G)^2`. -/
theorem biconnected_maxEdeg_le_etw_sq [Finite V] [Finite E] {G : Multigraph V E}
    (hG : G.IsLoopless) (hconn : G.toSimpleGraph.Connected)
    (hcut : ∀ v : V, ¬ G.toSimpleGraph.IsCutVertex v) :
    maxEdeg G ≤ etw G ^ 2 :=
  (maxEdeg_le_iff G).mpr fun u ↦ biconnected_edeg_le_etw_sq hG hconn hcut u

/-- Sharp rooted layout bound for biconnected graphs: `etw(G, u) ≤ etw(G)^2 + etw(G)`. -/
theorem rootedEtw_le_etw_sq_add [Finite V] [Finite E] {G : Multigraph V E}
    (hG : G.IsLoopless) (hconn : G.toSimpleGraph.Connected)
    (hcut : ∀ v : V, ¬ G.toSimpleGraph.IsCutVertex v) (u : V) :
    rootedEtw G u ≤ etw G ^ 2 + etw G := by
  have h1 := rootedEtw_le_etw_add_edeg hG u
  have h2 := biconnected_edeg_le_etw_sq hG hconn hcut u
  omega

/-- **Lemma 2** (`arXiv:2112.07524`, Section 4): for any biconnected finite loopless multigraph `G`
and any vertex `u`, `etw(G, u) ≤ etw(G)^2 + 2 * etw(G)`. -/
theorem lemma2_biconnected_rooted_layout [Finite V] [Finite E] {G : Multigraph V E}
    (hG : G.IsLoopless) (hconn : G.toSimpleGraph.Connected)
    (hcut : ∀ v : V, ¬ G.toSimpleGraph.IsCutVertex v) (u : V) :
    rootedEtw G u ≤ etw G ^ 2 + 2 * etw G := by
  have h := rootedEtw_le_etw_sq_add hG hconn hcut u
  omega

end Biconnected

/-! ### 3. Theorems 5 & 6 and Corollary 1 -/

section Theorems56AndCorollary1

/-- `G.induceFin S` is isomorphic to `induce G.graph (S : Set (Fin G.n))`. -/
theorem induceFin_iso_induce (G : FinMultigraph) (S : Finset (Fin G.n)) :
    Nonempty (Multigraph.Iso (induce G.graph (S : Set (Fin G.n))) (G.induceFin S).graph) := by
  classical
  let eV : (S : Set (Fin G.n)) ≃ Fin S.card := Fintype.equivFinOfCardEq (Fintype.card_coe S)
  let Esub := {e : Fin G.m // ∀ v ∈ G.graph.ends e, v ∈ (S : Set (Fin G.n))}
  let eE : Esub ≃ Fin (Fintype.card Esub) := Fintype.equivFin Esub
  refine ⟨⟨eV, eE, fun e ↦ ?_⟩⟩
  change ((induce G.graph (S : Set (Fin G.n))).ends (eE.symm (eE e))).map eV =
    ((induce G.graph (S : Set (Fin G.n))).ends e).map eV
  rw [Equiv.symm_apply_apply]

/-- Every induced sub-multigraph `G.induceFin S` embeds as a subgraph of `G`. -/
theorem induceFin_isMultigraphSubgraph (G : FinMultigraph) (S : Finset (Fin G.n)) :
    IsMultigraphSubgraph (G.induceFin S).graph G.graph := by
  obtain ⟨iso⟩ := induceFin_iso_induce G S
  refine (isMultigraphSubgraph_of_iso iso.symm).trans ?_
  refine isMultigraphSubgraph_iff.mpr ⟨⟨Subtype.val, Subtype.val, fun e ↦ ?_⟩,
    Subtype.val_injective, Subtype.val_injective⟩
  exact (induce_ends_map G.graph (S : Set (Fin G.n)) e).symm

private lemma rootedEtw_induce_congr {V E : Type*} {G : Multigraph V E}
    {S T : Set V} (h : S = T) (x : S) :
    rootedEtw (induce G S) x = rootedEtw (induce G T) ⟨x.1, h ▸ x.2⟩ := by
  subst h; rfl

private lemma etw_le_of_forall_isBlock_finset (G : FinMultigraph) (k : ℕ)
    (h : ∀ (B : Finset (Fin G.n)), G.graph.toSimpleGraph.IsBlock (B : Set (Fin G.n)) →
      ∀ x : (B : Set (Fin G.n)), rootedEtw (induce G.graph (B : Set (Fin G.n))) x ≤ k) :
    etw G.graph ≤ k := by
  classical
  refine etw_le_of_forall_isBlock G.loopless fun B hB x ↦ ?_
  let Bf : Finset (Fin G.n) := B.toFinset
  have hBf_coe : B = (Bf : Set (Fin G.n)) := (Set.coe_toFinset B).symm
  rw [rootedEtw_induce_congr hBf_coe x]
  exact h Bf (hBf_coe ▸ hB) ⟨x.1, hBf_coe ▸ x.2⟩

/-- **Theorem 5** (`arXiv:2112.07524`, Section 4):
`etw(G) ≤ max_{B ∈ bc(G)} (etw(B)^2 + etw(B))`. -/
theorem etw_le_blockMax_etw_sq_add (G : FinMultigraph) :
    etw G.graph ≤ blockMax (fun B ↦ etw B.graph ^ 2 + etw B.graph) G := by
  refine etw_le_of_forall_isBlock_finset G _ fun Bf hBf_block x' ↦ ?_
  have hconn : (induce G.graph (Bf : Set (Fin G.n))).toSimpleGraph.Connected := by
    rw [induce_toSimpleGraph]; exact hBf_block.connected
  have hcut : ∀ v : (Bf : Set (Fin G.n)),
      ¬ (induce G.graph (Bf : Set (Fin G.n))).toSimpleGraph.IsCutVertex v := by
    intro v; rw [induce_toSimpleGraph]; exact hBf_block.not_isCutVertex v
  have h1 := rootedEtw_le_etw_sq_add (induce_isLoopless G.graph _ G.loopless) hconn hcut x'
  obtain ⟨iso⟩ := induceFin_iso_induce G Bf
  rw [← iso_etw_eq iso] at h1
  exact h1.trans (le_blockMax (f := fun B ↦ etw B.graph ^ 2 + etw B.graph) hBf_block)

/-- **Theorem 5 (variant with `+ 2 * etw(B)`)**:
`etw(G) ≤ max_{B ∈ bc(G)} (etw(B)^2 + 2 * etw(B))`. -/
theorem etw_le_blockMax_etw_sq_add_two (G : FinMultigraph) :
    etw G.graph ≤ blockMax (fun B ↦ etw B.graph ^ 2 + 2 * etw B.graph) G := by
  refine (etw_le_blockMax_etw_sq_add G).trans ?_
  rw [blockMax_le_iff]
  intro B hB
  have h := le_blockMax (f := fun B ↦ etw B.graph ^ 2 + 2 * etw B.graph) hB
  omega

/-- **Theorem 6 (lower bound)**: `p(G) ≤ etw(G)^2` (equivalently `√p(G) ≤ etw(G)`), where
`p(G) = max_{B ∈ bc(G)} max(Δ_e(B), tw(B))`. -/
theorem blockParam_le_etw_sq (G : FinMultigraph) : blockParam G ≤ etw G.graph ^ 2 := by
  rw [blockParam_eq, blockMax_le_iff]
  intro B hB
  have hsub : IsMultigraphSubgraph (G.induceFin B).graph G.graph :=
    induceFin_isMultigraphSubgraph G B
  have hetwB : etw (G.induceFin B).graph ≤ etw G.graph := hsub.etw_le
  have htwB : (G.induceFin B).graph.toSimpleGraph.treewidth ≤ etw G.graph :=
    hsub.treewidth_le.trans (treewidth_le_etw G.graph)
  have htwB_sq : (G.induceFin B).graph.toSimpleGraph.treewidth ≤ etw G.graph ^ 2 :=
    htwB.trans (by rw [sq]; exact Nat.le_mul_self _)
  obtain ⟨iso⟩ := induceFin_iso_induce G B
  have hconn : (G.induceFin B).graph.toSimpleGraph.Connected := by
    have h1 : (induce G.graph (B : Set (Fin G.n))).toSimpleGraph.Connected := by
      rw [induce_toSimpleGraph]; exact hB.connected
    exact (isoToSimpleGraph iso).connected_iff.mp h1
  have hcut : ∀ v, ¬ (G.induceFin B).graph.toSimpleGraph.IsCutVertex v := by
    intro v hv
    have h1 : ¬ (induce G.graph (B : Set (Fin G.n))).toSimpleGraph.IsCutVertex
        ((isoToSimpleGraph iso).symm v) := by
      have hnc := hB.not_isCutVertex ((isoToSimpleGraph iso).symm v)
      rwa [← induce_toSimpleGraph G.graph (B : Set (Fin G.n))] at hnc
    exact h1 ((isoToSimpleGraph iso).isCutVertex_iff.mp (by simpa using hv))
  have hdegB : maxEdeg (G.induceFin B).graph ≤ etw G.graph ^ 2 :=
    (biconnected_maxEdeg_le_etw_sq (G.induceFin B).loopless hconn hcut).trans
      (Nat.pow_le_pow_left hetwB 2)
  exact max_le hdegB htwB_sq

/-- **Theorem 6 (upper bound)**: `etw(G) ≤ p(G)^4 + p(G)^2`. -/
theorem etw_le_blockParam_quartic (G : FinMultigraph) :
    etw G.graph ≤ blockParam G ^ 4 + blockParam G ^ 2 := by
  refine (etw_le_blockMax_etw_sq_add G).trans ?_
  rw [blockMax_le_iff]
  intro B hB
  have hBp : max (maxEdeg (G.induceFin B).graph) (G.induceFin B).graph.toSimpleGraph.treewidth ≤
      blockParam G := by
    rw [blockParam_eq]
    exact le_blockMax
      (f := fun H ↦ max (maxEdeg H.graph) H.graph.toSimpleGraph.treewidth) hB
  have hdeg : maxEdeg (G.induceFin B).graph ≤ blockParam G := (le_max_left _ _).trans hBp
  have htw : (G.induceFin B).graph.toSimpleGraph.treewidth ≤ blockParam G :=
    (le_max_right _ _).trans hBp
  have hetwB : etw (G.induceFin B).graph ≤ blockParam G ^ 2 := by
    calc etw (G.induceFin B).graph
        ≤ (G.induceFin B).graph.toSimpleGraph.treewidth * maxEdeg (G.induceFin B).graph :=
          etw_le_treewidth_mul_maxEdeg (G.induceFin B).loopless
      _ ≤ blockParam G * blockParam G := Nat.mul_le_mul htw hdeg
      _ = blockParam G ^ 2 := (sq _).symm
  have hsq : etw (G.induceFin B).graph ^ 2 ≤ blockParam G ^ 4 := by
    calc etw (G.induceFin B).graph ^ 2
        ≤ (blockParam G ^ 2) ^ 2 := Nat.pow_le_pow_left hetwB 2
      _ = blockParam G ^ 4 := by ring
  exact Nat.add_le_add hsq hetwB

/-- **Theorem 6** (`arXiv:2112.07524`, Section 4):
`etw ∼ max_{B ∈ bc(G)} max(Δ_e(B), tw(B))`. -/
theorem etw_paramEquiv_blockParam : ParamEquiv etwParam blockParam := by
  rw [paramEquiv_iff, paramLe_iff, paramLe_iff]
  refine ⟨⟨fun p ↦ p ^ 4 + p ^ 2, fun G ↦ by rw [etwParam_eq]; exact etw_le_blockParam_quartic G⟩,
          ⟨fun k ↦ k ^ 2, fun G ↦ by rw [etwParam_eq]; exact blockParam_le_etw_sq G⟩⟩

/-- **Corollary 1 (block tree-decomposition certificate)**: given any `G : FinMultigraph`, `k : ℕ`,
and width-`(5 * k + 4)` tree decompositions (e.g., from Bodlaender et al., FOCS 2013) for every
block `B ∈ bc(G)` together with `Δ_e(B) ≤ k^2`, there exists a linear layout `L` of `G` certifying
`etw(G) ≤ (5 * k + 5) * k^2` (`= O(k^3) ⊆ O(k^4)`). -/
theorem corollary1_from_block_tree_decomps (G : FinMultigraph) (k : ℕ)
    (hdeg : ∀ B : Finset (Fin G.n), G.graph.toSimpleGraph.IsBlock (B : Set (Fin G.n)) →
      maxEdeg (G.induceFin B).graph ≤ k ^ 2)
    (htw : ∀ B : Finset (Fin G.n), G.graph.toSimpleGraph.IsBlock (B : Set (Fin G.n)) →
      (G.induceFin B).graph.toSimpleGraph.treewidth ≤ 5 * k + 4) :
    ∃ L : Fin G.n ≃ Fin G.n, layoutCost (deltaEC G.graph L) ≤ (5 * k + 5) * k ^ 2 := by
  classical
  have hetw : etw G.graph ≤ (5 * k + 5) * k ^ 2 := by
    refine etw_le_of_forall_isBlock_finset G _ fun Bf hBf_block x' ↦ ?_
    obtain ⟨iso⟩ := induceFin_iso_induce G Bf
    have h1 := rootedEtw_le_etw_add_edeg (induce_isLoopless G.graph _ G.loopless) x'
    have hdeg_le : edeg (induce G.graph (Bf : Set (Fin G.n))) x' ≤
        maxEdeg (G.induceFin Bf).graph :=
      (edeg_le_maxEdeg _ x').trans (iso_maxEdeg_eq iso).symm.le
    have hetw_B : etw (G.induceFin Bf).graph ≤ (5 * k + 4) * k ^ 2 := by
      calc etw (G.induceFin Bf).graph
          ≤ (G.induceFin Bf).graph.toSimpleGraph.treewidth * maxEdeg (G.induceFin Bf).graph :=
            etw_le_treewidth_mul_maxEdeg (G.induceFin Bf).loopless
        _ ≤ (5 * k + 4) * k ^ 2 := Nat.mul_le_mul (htw Bf hBf_block) (hdeg Bf hBf_block)
    calc rootedEtw (induce G.graph (Bf : Set (Fin G.n))) x'
        ≤ etw (induce G.graph (Bf : Set (Fin G.n))) +
            edeg (induce G.graph (Bf : Set (Fin G.n))) x' := h1
      _ ≤ (5 * k + 4) * k ^ 2 + k ^ 2 := by
          rw [← iso_etw_eq iso]; exact Nat.add_le_add hetw_B (hdeg_le.trans (hdeg Bf hBf_block))
      _ = (5 * k + 5) * k ^ 2 := by ring
  rcases hasEtwLe_iff.mp ((etw_le_iff G.graph).mp hetw) with ⟨n, L, hL⟩
  have hn : n = G.n := by simpa using Fintype.card_congr L
  subst hn
  exact ⟨L, hL⟩

/-- **Corollary 1** (`arXiv:2112.07524`, Section 4): for every finite loopless multigraph `G` and
`k : ℕ`, either `etw(G) > k` or there exists a linear layout `L` of `G` certifying
`layoutCost (deltaEC G.graph L) ≤ (k + 1) * k ^ 2` (in particular `O(k^4)`). -/
theorem corollary1_layout_dichotomy (G : FinMultigraph) (k : ℕ) :
    k < etw G.graph ∨
      ∃ L : Fin G.n ≃ Fin G.n, layoutCost (deltaEC G.graph L) ≤ (k + 1) * k ^ 2 := by
  by_cases hk : k < etw G.graph
  · exact Or.inl hk
  · right
    have hle : etw G.graph ≤ k := Nat.le_of_not_lt hk
    have hetw : etw G.graph ≤ (k + 1) * k ^ 2 := by
      refine etw_le_of_forall_isBlock_finset G _ fun Bf hBf_block x' ↦ ?_
      obtain ⟨iso⟩ := induceFin_iso_induce G Bf
      have h1 := rootedEtw_le_etw_add_edeg (induce_isLoopless G.graph _ G.loopless) x'
      have hBp : max (maxEdeg (G.induceFin Bf).graph)
          (G.induceFin Bf).graph.toSimpleGraph.treewidth ≤ k ^ 2 := by
        have h2 := le_blockMax
          (f := fun H ↦ max (maxEdeg H.graph) H.graph.toSimpleGraph.treewidth) hBf_block
        rw [← blockParam_eq] at h2
        exact h2.trans ((blockParam_le_etw_sq G).trans (Nat.pow_le_pow_left hle 2))
      have hdeg_B : maxEdeg (G.induceFin Bf).graph ≤ k ^ 2 := (le_max_left _ _).trans hBp
      have htw_B : (G.induceFin Bf).graph.toSimpleGraph.treewidth ≤ k :=
        (induceFin_isMultigraphSubgraph G Bf).treewidth_le.trans
          ((treewidth_le_etw G.graph).trans hle)
      have hdeg_le : edeg (induce G.graph (Bf : Set (Fin G.n))) x' ≤ k ^ 2 :=
        ((edeg_le_maxEdeg _ x').trans (iso_maxEdeg_eq iso).symm.le).trans hdeg_B
      have hetw_B : etw (G.induceFin Bf).graph ≤ k * k ^ 2 := by
        calc etw (G.induceFin Bf).graph
            ≤ (G.induceFin Bf).graph.toSimpleGraph.treewidth * maxEdeg (G.induceFin Bf).graph :=
              etw_le_treewidth_mul_maxEdeg (G.induceFin Bf).loopless
          _ ≤ k * k ^ 2 := Nat.mul_le_mul htw_B hdeg_B
      calc rootedEtw (induce G.graph (Bf : Set (Fin G.n))) x'
          ≤ etw (induce G.graph (Bf : Set (Fin G.n))) +
              edeg (induce G.graph (Bf : Set (Fin G.n))) x' := h1
        _ ≤ k * k ^ 2 + k ^ 2 := by
            rw [← iso_etw_eq iso]; exact Nat.add_le_add hetw_B hdeg_le
        _ = (k + 1) * k ^ 2 := by ring
    rcases hasEtwLe_iff.mp ((etw_le_iff G.graph).mp hetw) with ⟨n, L, hL⟩
    have hn : n = G.n := by simpa using Fintype.card_congr L
    subst hn
    exact ⟨L, hL⟩

end Theorems56AndCorollary1

end Papers.arxiv_2112_07524
