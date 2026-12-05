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
public import Papers.arxiv_2101_04561.IncidenceGraph
public import Papers.arxiv_2101_04561.QuasiEulerian
public import Papers.arxiv_2101_04561.BlockCutLemmas
public import Papers.arxiv_2101_04561.CycleHelpers
public import Papers.arxiv_2101_04561.DiminishingCycles

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Card
import Mathlib.Tactic.FinCases

/-!
# Eulerianity of Covering 3-Hypergraphs of Orders 3 to 6

This module formalizes Section 4.4 (``, Lemma `lem:coveringorder3-5`) of Mateja
Šajna and Andrew Wagner, "Covering hypergraphs are eulerian" (`arXiv:2101.04561v1`), proving
using only standard Lean axioms that every covering `3`-hypergraph on `3 ≤ n ≤ 6` vertices with
at least two edges is eulerian (including a direct proof for the `n = 3` triple-system case).

## Main declarations

- `isEulerian_of_card_verts_eq_three`: every covering `3`-hypergraph on `3` vertices with at
  least `2` edges is eulerian.
- `covering3_isEulerian_of_card_verts_le_six`: Lemma `lem:coveringorder3-5`, showing that every
  covering `3`-hypergraph on `3 ≤ n ≤ 6` vertices with at least `2` edges is eulerian.

## Source correspondence

- `CoveringPaper.tex`:
  - Section 4.4 (``, L443–488): `isEulerian_of_card_verts_eq_three` (`n = 3`),
    `covering3_isEulerian_of_card_verts_le_six` (`lem:coveringorder3-5`).
-/

public section

namespace Papers.arxiv_2101_04561

open SimpleGraph
open scoped Finset Sym2

section SharedHelpers

private def fin2Pair {α : Type*} (a b : α) : Fin 2 → α | 0 => a | 1 => b

private lemma fin2Pair_inj {α : Type*} {a b : α} (hab : a ≠ b) :
    Function.Injective (fin2Pair a b) := fun i j h ↦ by
  fin_cases i <;> fin_cases j <;> first | rfl |
    exact (hab (by simpa [fin2Pair] using h)).elim |
    exact (hab (by simpa [fin2Pair] using h.symm)).elim

private def fin3Triple {α : Type*} (a b c : α) : Fin 3 → α | 0 => a | 1 => b | 2 => c

private lemma fin3Triple_inj {α : Type*} {a b c : α} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Function.Injective (fin3Triple a b c) := fun i j h ↦ by
  fin_cases i <;> fin_cases j <;> first | rfl |
    exact (hab (by simpa [fin3Triple] using h)).elim |
    exact (hab (by simpa [fin3Triple] using h.symm)).elim |
    exact (hac (by simpa [fin3Triple] using h)).elim |
    exact (hac (by simpa [fin3Triple] using h.symm)).elim |
    exact (hbc (by simpa [fin3Triple] using h)).elim |
    exact (hbc (by simpa [fin3Triple] using h.symm)).elim

private lemma exists_fourCycle {V E : Type*} {H : MultiHypergraph V E}
    (G' : SimpleGraph (H.verts ⊕ H.edges))
    {a b : H.verts} (hab : a ≠ b) {e₁ e₂ : H.edges} (he12 : e₁ ≠ e₂)
    (ha1 : a.1 ∈ H.inc e₁.1) (hb1 : b.1 ∈ H.inc e₁.1)
    (hb2 : b.1 ∈ H.inc e₂.1) (ha2 : a.1 ∈ H.inc e₂.1) :
    ∃ c : H.leviGraph.Walk (Sum.inl a) (Sum.inl a), c.IsCycle ∧
      (∀ x : H.verts, Sum.inl x ∈ c.support ↔ x = a ∨ x = b) ∧
      (∀ p : Sym2 (H.verts ⊕ H.edges), p ∈ c.edgeSet ↔
        p = s(Sum.inl a, Sum.inr e₁) ∨ p = s(Sum.inr e₁, Sum.inl b) ∨
        p = s(Sum.inl b, Sum.inr e₂) ∨ p = s(Sum.inr e₂, Sum.inl a)) ∧
      (IsInterchangingCycle H G' c ↔
        Xor (G'.Adj (Sum.inl a) (Sum.inr e₁)) (G'.Adj (Sum.inl b) (Sum.inr e₁)) ∧
        Xor (G'.Adj (Sum.inl b) (Sum.inr e₂)) (G'.Adj (Sum.inl a) (Sum.inr e₂))) := by
  let vs := fin2Pair a b; let es := fin2Pair e₁ e₂
  have hvs := fin2Pair_inj hab; have hes := fin2Pair_inj he12
  have hinc1 : ∀ i : Fin 2, (vs i).1 ∈ H.inc (es i).1 := fun i ↦ by fin_cases i <;> assumption
  have hinc2 : ∀ i : Fin 2,
      (vs ⟨(i.1 + 1) % 2, Nat.mod_lt _ (by omega)⟩).1 ∈ H.inc (es i).1 := fun i ↦ by
    fin_cases i <;> assumption
  have hsup (x : H.verts) : Sum.inl x ∈
      (bipartiteCycle (by omega : 2 ≤ 2) vs es hinc1 hinc2).support ↔ x = a ∨ x = b := by
    rw [mem_bipartiteCycle_support_inl_iff]
    exact ⟨fun ⟨i, hi⟩ ↦ by subst hi; fin_cases i <;> simp [vs, fin2Pair],
      fun h ↦ h.elim (fun h ↦ ⟨0, h.symm⟩) (fun h ↦ ⟨1, h.symm⟩)⟩
  have hedg (p : Sym2 (H.verts ⊕ H.edges)) :
      p ∈ (bipartiteCycle (by omega : 2 ≤ 2) vs es hinc1 hinc2).edgeSet ↔
        p = s(Sum.inl a, Sum.inr e₁) ∨ p = s(Sum.inr e₁, Sum.inl b) ∨
        p = s(Sum.inl b, Sum.inr e₂) ∨ p = s(Sum.inr e₂, Sum.inl a) := by
    rw [Walk.mem_edgeSet, mem_bipartiteCycle_edges_iff]
    exact ⟨fun ⟨i, hi⟩ ↦ by fin_cases i <;> rcases hi with hi | hi <;>
        simp [vs, es, fin2Pair] at hi <;> tauto,
      by rintro (rfl | rfl | rfl | rfl)
         exacts [⟨0, Or.inl rfl⟩, ⟨0, Or.inr rfl⟩, ⟨1, Or.inl rfl⟩, ⟨1, Or.inr rfl⟩]⟩
  have hint : IsInterchangingCycle H G'
      (bipartiteCycle (by omega : 2 ≤ 2) vs es hinc1 hinc2) ↔
      Xor (G'.Adj (Sum.inl a) (Sum.inr e₁)) (G'.Adj (Sum.inl b) (Sum.inr e₁)) ∧
      Xor (G'.Adj (Sum.inl b) (Sum.inr e₂)) (G'.Adj (Sum.inl a) (Sum.inr e₂)) := by
    rw [isInterchangingCycle_bipartiteCycle_iff _ vs es hvs hes hinc1 hinc2]
    exact ⟨fun h ↦ ⟨h 0, h 1⟩, fun ⟨h0, h1⟩ i ↦ by fin_cases i <;> assumption⟩
  exact ⟨bipartiteCycle (by omega : 2 ≤ 2) vs es hinc1 hinc2,
    bipartiteCycle_isCycle _ vs es hvs hes hinc1 hinc2, hsup, hedg, hint⟩

private lemma exists_sixCycle {V E : Type*} {H : MultiHypergraph V E}
    (G' : SimpleGraph (H.verts ⊕ H.edges))
    {v₀ v₁ v₂ : H.verts} (h01 : v₀ ≠ v₁) (h02 : v₀ ≠ v₂) (h12 : v₁ ≠ v₂)
    {e₀ e₁ e₂ : H.edges} (he01 : e₀ ≠ e₁) (he02 : e₀ ≠ e₂) (he12 : e₁ ≠ e₂)
    (h0a : v₀.1 ∈ H.inc e₀.1) (h0b : v₁.1 ∈ H.inc e₀.1)
    (h1a : v₁.1 ∈ H.inc e₁.1) (h1b : v₂.1 ∈ H.inc e₁.1)
    (h2a : v₂.1 ∈ H.inc e₂.1) (h2b : v₀.1 ∈ H.inc e₂.1) :
    ∃ c : H.leviGraph.Walk (Sum.inl v₀) (Sum.inl v₀), c.IsCycle ∧ c.length = 6 ∧
      (∀ x : H.verts, Sum.inl x ∈ c.support ↔ x = v₀ ∨ x = v₁ ∨ x = v₂) ∧
      (∀ e : H.edges, Sum.inr e ∈ c.support ↔ e = e₀ ∨ e = e₁ ∨ e = e₂) ∧
      (∀ p : Sym2 (H.verts ⊕ H.edges), p ∈ c.edgeSet ↔
        p = s(Sum.inl v₀, Sum.inr e₀) ∨ p = s(Sum.inr e₀, Sum.inl v₁) ∨
        p = s(Sum.inl v₁, Sum.inr e₁) ∨ p = s(Sum.inr e₁, Sum.inl v₂) ∨
        p = s(Sum.inl v₂, Sum.inr e₂) ∨ p = s(Sum.inr e₂, Sum.inl v₀)) ∧
      (IsInterchangingCycle H G' c ↔
        Xor (G'.Adj (Sum.inl v₀) (Sum.inr e₀)) (G'.Adj (Sum.inl v₁) (Sum.inr e₀)) ∧
        Xor (G'.Adj (Sum.inl v₁) (Sum.inr e₁)) (G'.Adj (Sum.inl v₂) (Sum.inr e₁)) ∧
        Xor (G'.Adj (Sum.inl v₂) (Sum.inr e₂)) (G'.Adj (Sum.inl v₀) (Sum.inr e₂))) := by
  let vs := fin3Triple v₀ v₁ v₂; let es := fin3Triple e₀ e₁ e₂
  have hvs := fin3Triple_inj h01 h02 h12; have hes := fin3Triple_inj he01 he02 he12
  have hinc1 : ∀ i : Fin 3, (vs i).1 ∈ H.inc (es i).1 := fun i ↦ by fin_cases i <;> assumption
  have hinc2 : ∀ i : Fin 3,
      (vs ⟨(i.1 + 1) % 3, Nat.mod_lt _ (by omega)⟩).1 ∈ H.inc (es i).1 := fun i ↦ by
    fin_cases i <;> assumption
  have hsup_v (x : H.verts) : Sum.inl x ∈
      (bipartiteCycle (by omega : 2 ≤ 3) vs es hinc1 hinc2).support ↔
        x = v₀ ∨ x = v₁ ∨ x = v₂ := by
    rw [mem_bipartiteCycle_support_inl_iff]
    exact ⟨fun ⟨i, hi⟩ ↦ by subst hi; fin_cases i <;> simp [vs, fin3Triple],
      fun h ↦ by rcases h with rfl | rfl | rfl; exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]⟩
  have hsup_e (e : H.edges) : Sum.inr e ∈
      (bipartiteCycle (by omega : 2 ≤ 3) vs es hinc1 hinc2).support ↔
        e = e₀ ∨ e = e₁ ∨ e = e₂ := by
    rw [mem_bipartiteCycle_support_inr_iff]
    exact ⟨fun ⟨i, hi⟩ ↦ by subst hi; fin_cases i <;> simp [es, fin3Triple],
      fun h ↦ by rcases h with rfl | rfl | rfl; exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]⟩
  have hedg (p : Sym2 (H.verts ⊕ H.edges)) :
      p ∈ (bipartiteCycle (by omega : 2 ≤ 3) vs es hinc1 hinc2).edgeSet ↔
        p = s(Sum.inl v₀, Sum.inr e₀) ∨ p = s(Sum.inr e₀, Sum.inl v₁) ∨
        p = s(Sum.inl v₁, Sum.inr e₁) ∨ p = s(Sum.inr e₁, Sum.inl v₂) ∨
        p = s(Sum.inl v₂, Sum.inr e₂) ∨ p = s(Sum.inr e₂, Sum.inl v₀) := by
    rw [Walk.mem_edgeSet, mem_bipartiteCycle_edges_iff]
    exact ⟨fun ⟨i, hi⟩ ↦ by fin_cases i <;> rcases hi with hi | hi <;>
        simp [vs, es, fin3Triple] at hi <;> tauto,
      by rintro (rfl | rfl | rfl | rfl | rfl | rfl)
         exacts [⟨0, Or.inl rfl⟩, ⟨0, Or.inr rfl⟩, ⟨1, Or.inl rfl⟩,
           ⟨1, Or.inr rfl⟩, ⟨2, Or.inl rfl⟩, ⟨2, Or.inr rfl⟩]⟩
  have hint : IsInterchangingCycle H G'
      (bipartiteCycle (by omega : 2 ≤ 3) vs es hinc1 hinc2) ↔
      Xor (G'.Adj (Sum.inl v₀) (Sum.inr e₀)) (G'.Adj (Sum.inl v₁) (Sum.inr e₀)) ∧
      Xor (G'.Adj (Sum.inl v₁) (Sum.inr e₁)) (G'.Adj (Sum.inl v₂) (Sum.inr e₁)) ∧
      Xor (G'.Adj (Sum.inl v₂) (Sum.inr e₂)) (G'.Adj (Sum.inl v₀) (Sum.inr e₂)) := by
    rw [isInterchangingCycle_bipartiteCycle_iff _ vs es hvs hes hinc1 hinc2]
    exact ⟨fun h ↦ ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ i ↦ by fin_cases i <;> assumption⟩
  exact ⟨bipartiteCycle (by omega : 2 ≤ 3) vs es hinc1 hinc2,
    bipartiteCycle_isCycle _ vs es hvs hes hinc1 hinc2,
    bipartiteCycle_length _ vs es hinc1 hinc2, hsup_v, hsup_e, hedg, hint⟩

private lemma nonTrivialCompCount_le_one_of_forall_adj_reachable {W : Type*} [Finite W]
    {G : SimpleGraph W}
    (hreach : ∀ x₁ y₁ x₂ y₂ : W, G.Adj x₁ y₁ → G.Adj x₂ y₂ → G.Reachable x₁ x₂) :
    nonTrivialCompCount G ≤ 1 := by
  rw [nonTrivialCompCount_def, Finite.card_le_one_iff_subsingleton]
  refine ⟨fun ⟨C₁, hC₁⟩ ⟨C₂, hC₂⟩ ↦ Subtype.ext ?_⟩
  have hasAdj : ∀ C : G.ConnectedComponent, C.supp.Nontrivial → ∃ x z, x ∈ C.supp ∧ G.Adj x z :=
    fun C hC ↦ by
      obtain ⟨x, hx⟩ := hC.nonempty; obtain ⟨y, hy, hxy⟩ := hC.exists_ne x
      obtain ⟨w⟩ := C.reachable_of_mem_supp hx hy
      cases w with | nil => exact (hxy rfl).elim | cons h _ => exact ⟨x, _, hx, h⟩
  obtain ⟨x₁, z₁, hx₁, hz₁⟩ := hasAdj C₁ hC₁; obtain ⟨x₂, z₂, hx₂, hz₂⟩ := hasAdj C₂ hC₂
  rw [ConnectedComponent.mem_supp_iff] at hx₁ hx₂
  exact hx₁.symm.trans ((ConnectedComponent.eq.mpr (hreach x₁ z₁ x₂ z₂ hz₁ hz₂)).trans hx₂)

private lemma nonTrivialCompCount_le_one_of_connected {W : Type*} [Finite W]
    {G : SimpleGraph W} (hconn : G.Connected) : nonTrivialCompCount G ≤ 1 :=
  nonTrivialCompCount_le_one_of_forall_adj_reachable fun x _ y _ _ _ ↦ hconn.preconnected x y

private lemma nonTrivialCompCount_induce_le_one_of_connected_sdiff {W : Type*} [Finite W]
    {G : SimpleGraph W} {S : Set W} {x : W} (hx : x ∈ S)
    (hconn : (G.induce (S \ {x})).Connected) : nonTrivialCompCount (G.induce S) ≤ 1 := by
  rw [nonTrivialCompCount_def, Finite.card_le_one_iff_subsingleton]
  refine ⟨fun ⟨D₁, hD₁⟩ ⟨D₂, hD₂⟩ ↦ Subtype.ext ?_⟩
  obtain ⟨a₁, ha₁_D, ha₁_ne⟩ := hD₁.exists_ne ⟨x, hx⟩
  obtain ⟨a₂, ha₂_D, ha₂_ne⟩ := hD₂.exists_ne ⟨x, hx⟩
  obtain ⟨w⟩ := hconn.preconnected ⟨a₁.1, a₁.2, fun h ↦ ha₁_ne (Subtype.ext h)⟩
    ⟨a₂.1, a₂.2, fun h ↦ ha₂_ne (Subtype.ext h)⟩
  let f : G.induce (S \ {x}) →g G.induce S := ⟨fun z ↦ ⟨z.1, z.2.1⟩, fun h ↦ h⟩
  rw [ConnectedComponent.mem_supp_iff] at ha₁_D ha₂_D
  exact ha₁_D.symm.trans ((ConnectedComponent.eq.mpr ⟨w.map f⟩).trans ha₂_D)

private lemma isCycle_transfer {W : Type*} {G G' : SimpleGraph W} {u : W}
    {c : G.Walk u u} (hc : c.IsCycle) (hsub : ∀ e ∈ c.edges, e ∈ G'.edgeSet) :
    (c.transfer G' hsub).IsCycle := by
  rw [Walk.isCycle_def]
  refine ⟨⟨by rw [Walk.edges_transfer]; exact hc.isTrail.edges_nodup⟩,
    fun hnil ↦ hc.not_nil (Walk.nil_transfer.mp (hnil ▸ Walk.Nil.nil)),
    by rw [Walk.support_transfer]; exact hc.support_nodup⟩

private lemma mem_of_mem_edges_of_support {W : Type*} {G : SimpleGraph W} {S : Set W}
    {x y : W} (w : G.Walk x y) (hw : ∀ z ∈ w.support, z ∈ S)
    {p : Sym2 W} (hp : p ∈ w.edges) {z : W} (hz : z ∈ p) : z ∈ S := by
  revert hp hz
  exact Sym2.ind (fun a b hp hz ↦ (Sym2.mem_iff.mp hz).elim
    (· ▸ hw a (Walk.fst_mem_support_of_mem_edges w hp))
    (· ▸ hw b (Walk.snd_mem_support_of_mem_edges w hp))) p

end SharedHelpers

section OrderThree

variable {V E : Type*}

private def excludedGraph (H : MultiHypergraph V E)
    (d : H.edges → H.verts) : SimpleGraph (H.verts ⊕ H.edges) where
  Adj x y := match x, y with
    | Sum.inl v, Sum.inr e => v.1 ∈ H.inc e.1 ∧ v ≠ d e
    | Sum.inr e, Sum.inl v => v.1 ∈ H.inc e.1 ∧ v ≠ d e
    | _, _ => False
  symm := ⟨fun x y h ↦ by cases x <;> cases y <;> exact h⟩
  loopless := ⟨fun x h ↦ by cases x <;> exact h⟩

private lemma isEulerIncidenceSubgraph_excludedGraph_of_three {H : MultiHypergraph V E}
    (hU : H.IsUniform 3) (hv3 : #H.verts = 3) (d : H.edges → H.verts)
    (heven : ∀ v : H.verts, Even ((excludedGraph H d).neighborSet (Sum.inl v)).ncard) :
    IsEulerIncidenceSubgraph H (excludedGraph H d) := by
  classical
  refine isEulerIncidenceSubgraph_iff.mpr ⟨fun x y hxy ↦ ?_, fun e ↦ ?_, heven⟩
  · rcases x with _ | _ <;> rcases y with _ | _ <;> first | exact False.elim hxy | exact hxy.1
  · have hinc : H.inc e.1 = H.verts :=
      Finset.eq_of_subset_of_card_le (H.inc_subset_verts e.2) (by rw [hU e.1 e.2, hv3])
    have himg : (excludedGraph H d).neighborSet (Sum.inr e) =
        Sum.inl '' ((Finset.univ.erase (d e) : Finset H.verts) : Set H.verts) := by
      ext x; rcases x with v | f
      · simp [excludedGraph, hinc, v.2]
      · simp [excludedGraph]
    rw [himg, Set.ncard_image_of_injective _ Sum.inl_injective, Set.ncard_coe_finset,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_coe, hv3]

/-- Every covering `3`-hypergraph on `3` vertices with at least `2` edges is eulerian. -/
theorem isEulerian_of_card_verts_eq_three {H : MultiHypergraph V E}
    (hH : IsCovering H 3) (hv3 : #H.verts = 3) (hE : 2 ≤ #H.edges) :
    IsEulerian H := by
  classical
  have hinc : ∀ e : H.edges, H.inc e.1 = H.verts := fun e ↦
    Finset.eq_of_subset_of_card_le (H.inc_subset_verts e.2) (by rw [hH.isUniform e.1 e.2, hv3])
  have heV : H.verts ≃ Fin 3 := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hv3])
  let v₀ : H.verts := heV.symm 0; let v₁ : H.verts := heV.symm 1; let v₂ : H.verts := heV.symm 2
  have h01 : v₀ ≠ v₁ := heV.symm.injective.ne (by decide)
  have h02 : v₀ ≠ v₂ := heV.symm.injective.ne (by decide)
  have h12 : v₁ ≠ v₂ := heV.symm.injective.ne (by decide)
  have hv_cases : ∀ v : H.verts, v = v₀ ∨ v = v₁ ∨ v = v₂ := fun v ↦ by
    obtain ⟨j, hj⟩ := heV.symm.surjective v
    fin_cases j <;> [exact Or.inl hj.symm; exact Or.inr (Or.inl hj.symm);
      exact Or.inr (Or.inr hj.symm)]
  rw [isEulerian_iff_exists_isEulerIncidenceSubgraph]
  by_cases hEven : Even #H.edges
  · let d : H.edges → H.verts := fun _ ↦ v₀
    have hEul : IsEulerIncidenceSubgraph H (excludedGraph H d) := by
      refine isEulerIncidenceSubgraph_excludedGraph_of_three hH.isUniform hv3 d fun v ↦ ?_
      by_cases hv : v = v₀
      · subst hv; rw [show (excludedGraph H d).neighborSet (Sum.inl v₀) = ∅ from by
          ext x; rcases x with _ | _ <;> simp [excludedGraph, d], Set.ncard_empty]; exact .zero
      · rw [show (excludedGraph H d).neighborSet (Sum.inl v) =
          Sum.inr '' ((Finset.univ : Finset H.edges) : Set H.edges) from by
            ext x; rcases x with _ | e <;> simp [excludedGraph, d, hinc, hv],
          Set.ncard_image_of_injective _ Sum.inr_injective, Set.ncard_coe_finset,
          Finset.card_univ, Fintype.card_coe]; exact hEven
    refine ⟨excludedGraph H d, hEul, ?_⟩
    obtain ⟨e₀_val, he₀⟩ := hH.edges_nonempty; let e₀ : H.edges := ⟨e₀_val, he₀⟩
    have hadj_v1 : ∀ e, (excludedGraph H d).Adj (Sum.inl v₁) (Sum.inr e) :=
      fun e ↦ ⟨by rw [hinc e]; exact v₁.2, h01.symm⟩
    have hto : ∀ x y, (excludedGraph H d).Adj x y →
        (excludedGraph H d).Reachable x (Sum.inr e₀) := fun x y hxy ↦ by
      rcases x with v | e
      · rcases y with _ | _
        exacts [False.elim hxy, SimpleGraph.Adj.reachable ⟨by rw [hinc e₀]; exact v.2, hxy.2⟩]
      · exact (hadj_v1 e).symm.reachable.trans (hadj_v1 e₀).reachable
    exact nonTrivialCompCount_le_one_of_forall_adj_reachable fun x₁ y₁ x₂ y₂ h₁ h₂ ↦
      (hto x₁ y₁ h₁).trans (hto x₂ y₂ h₂).symm
  · obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.mp hEven
    obtain ⟨e₁_val, he₁, e₂_val, he₂, hene⟩ := Finset.one_lt_card.mp (by omega : 1 < #H.edges)
    let e₁ : H.edges := ⟨e₁_val, he₁⟩; let e₂ : H.edges := ⟨e₂_val, he₂⟩
    have he12 : e₁ ≠ e₂ := fun h ↦ hene (congrArg Subtype.val h)
    let d : H.edges → H.verts := fun e ↦ if e = e₁ then v₁ else if e = e₂ then v₂ else v₀
    have hEul : IsEulerIncidenceSubgraph H (excludedGraph H d) := by
      refine isEulerIncidenceSubgraph_excludedGraph_of_three hH.isUniform hv3 d fun v ↦ ?_
      have heven_erase : ∀ (w : H.verts) (e₀ : H.edges), (∀ e, w ≠ d e ↔ e ≠ e₀) →
          Even ((excludedGraph H d).neighborSet (Sum.inl w)).ncard := fun w e₀ hneq ↦ by
        rw [show (excludedGraph H d).neighborSet (Sum.inl w) =
            Sum.inr '' ((Finset.univ.erase e₀ : Finset H.edges) : Set H.edges) from by
              ext x; rcases x with _ | e <;> simp [excludedGraph, hinc, hneq],
          Set.ncard_image_of_injective _ Sum.inr_injective, Set.ncard_coe_finset,
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_coe]
        exact ⟨k, by omega⟩
      rcases hv_cases v with rfl | rfl | rfl
      · have hpair : (excludedGraph H d).neighborSet (Sum.inl v₀) = {Sum.inr e₁, Sum.inr e₂} := by
          ext x; rcases x with _ | e
          · simp [excludedGraph]
          · simp only [SimpleGraph.mem_neighborSet, excludedGraph, hinc e, v₀.2, true_and,
              Set.mem_insert_iff, Set.mem_singleton_iff, Sum.inr.injEq, d]
            split_ifs with h1 h2 <;> [simp [h1, h01]; simp [h2, h02]; simp [h1, h2]]
        rw [hpair, Set.ncard_pair (fun h ↦ he12 (Sum.inr.inj h))]; exact ⟨1, rfl⟩
      · exact heven_erase v₁ e₁ fun e ↦ by
          dsimp only [d]
          split_ifs with h1 h2 <;> [simp [h1]; simp [h1, h12]; simp [h1, h01.symm]]
      · exact heven_erase v₂ e₂ fun e ↦ by
          dsimp only [d]
          split_ifs with h1 h2 <;> [simp [h1, h12.symm, he12]; simp [h2]; simp [h2, h02.symm]]
    refine ⟨excludedGraph H d, hEul, ?_⟩
    have hadj : ∀ v e, v ≠ d e → (excludedGraph H d).Adj (Sum.inl v) (Sum.inr e) :=
      fun v e hne ↦ ⟨by rw [hinc e]; exact v.2, hne⟩
    have hv0_e1 := hadj v₀ e₁ (by simp [d, h01])
    have hv0_e2 := hadj v₀ e₂ (by simp [d, he12.symm, h02])
    have hv1_e2 := hadj v₁ e₂ (by simp [d, he12.symm, h12])
    have hv2_e1 := hadj v₂ e₁ (by simp [d, h12.symm])
    have hto : ∀ x, (excludedGraph H d).Reachable x (Sum.inl v₀) := fun x ↦ by
      rcases x with v | e
      · rcases hv_cases v with rfl | rfl | rfl
        exacts [.rfl, hv1_e2.reachable.trans hv0_e2.symm.reachable,
          hv2_e1.reachable.trans hv0_e1.symm.reachable]
      · by_cases he1 : e = e₁; · subst he1; exact hv0_e1.symm.reachable
        by_cases he2 : e = e₂; · subst he2; exact hv0_e2.symm.reachable
        exact (hadj v₁ e (by simp [d, he1, he2, h01.symm])).symm.reachable.trans
          (hv1_e2.reachable.trans hv0_e2.symm.reachable)
    exact nonTrivialCompCount_le_one_of_forall_adj_reachable fun x₁ _ x₂ _ _ _ ↦
      (hto x₁).trans (hto x₂).symm

end OrderThree

section CaseLemmas

variable {V E : Type*}

private lemma ne_of_mem_supp {H : MultiHypergraph V E} {G' : SimpleGraph (H.verts ⊕ H.edges)}
    {C₁ C₂ : G'.ConnectedComponent} (hC : C₁ ≠ C₂) {x y : H.verts ⊕ H.edges}
    (hx : x ∈ C₁.supp) (hy : y ∈ C₂.supp) : x ≠ y := fun h ↦
  hC (((ConnectedComponent.mem_supp_iff _ _).mp hx).symm.trans
    (h ▸ (ConnectedComponent.mem_supp_iff _ _).mp hy))

private lemma not_reachable_of_mem_supp {H : MultiHypergraph V E}
    {G' : SimpleGraph (H.verts ⊕ H.edges)} {C₁ C₂ : G'.ConnectedComponent} (hC : C₁ ≠ C₂)
    {x y : H.verts ⊕ H.edges} (hx : x ∈ C₁.supp) (hy : y ∈ C₂.supp) : ¬G'.Reachable x y :=
  fun hr ↦ hC (((ConnectedComponent.mem_supp_iff _ _).mp hx).symm.trans
    ((ConnectedComponent.eq.mpr hr).trans ((ConnectedComponent.mem_supp_iff _ _).mp hy)))

private lemma ne_inl_of_mem_supp {H : MultiHypergraph V E} {G' : SimpleGraph (H.verts ⊕ H.edges)}
    {C₁ C₂ : G'.ConnectedComponent} (hC : C₁ ≠ C₂) {x y : H.verts}
    (hx : Sum.inl x ∈ C₁.supp) (hy : Sum.inl y ∈ C₂.supp) : x ≠ y :=
  fun h ↦ ne_of_mem_supp hC hx hy (congrArg Sum.inl h)

private lemma ne_inr_of_mem_supp {H : MultiHypergraph V E} {G' : SimpleGraph (H.verts ⊕ H.edges)}
    {C₁ C₂ : G'.ConnectedComponent} (hC : C₁ ≠ C₂) {e₁ e₂ : H.edges}
    (h1 : Sum.inr e₁ ∈ C₁.supp) (h2 : Sum.inr e₂ ∈ C₂.supp) : e₁ ≠ e₂ :=
  fun h ↦ ne_of_mem_supp hC h1 h2 (congrArg Sum.inr h)

private lemma not_adj_of_mem_supp {H : MultiHypergraph V E} {G' : SimpleGraph (H.verts ⊕ H.edges)}
    {C₁ C₂ : G'.ConnectedComponent} (hC : C₁ ≠ C₂) {x : H.verts} {e : H.edges}
    (hx : Sum.inl x ∈ C₁.supp) (he : Sum.inr e ∈ C₂.supp) : ¬G'.Adj (Sum.inl x) (Sum.inr e) :=
  fun hadj ↦ not_reachable_of_mem_supp hC hx he hadj.reachable

private lemma mem_supp_of_adj_inl {H : MultiHypergraph V E} {G' : SimpleGraph (H.verts ⊕ H.edges)}
    {C : G'.ConnectedComponent} {x : H.verts} {e : H.edges}
    (he : Sum.inr e ∈ C.supp) (hadj : G'.Adj (Sum.inl x) (Sum.inr e)) : Sum.inl x ∈ C.supp :=
  (ConnectedComponent.mem_supp_iff _ _).mpr ((ConnectedComponent.eq.mpr hadj.reachable).trans
    ((ConnectedComponent.mem_supp_iff _ _).mp he))

private lemma mem_supp_of_adj_inr {H : MultiHypergraph V E} {G' : SimpleGraph (H.verts ⊕ H.edges)}
    {C : G'.ConnectedComponent} {x : H.verts} {e : H.edges}
    (hx : Sum.inl x ∈ C.supp) (hadj : G'.Adj (Sum.inl x) (Sum.inr e)) : Sum.inr e ∈ C.supp :=
  (ConnectedComponent.mem_supp_iff _ _).mpr ((ConnectedComponent.eq.mpr hadj.symm.reachable).trans
    ((ConnectedComponent.mem_supp_iff _ _).mp hx))

private lemma not_four_mem_inc {H : MultiHypergraph V E} (hU : H.IsUniform 3) (e : H.edges)
    {v₁ v₂ v₃ v₄ : H.verts} (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h14 : v₁ ≠ v₄)
    (h23 : v₂ ≠ v₃) (h24 : v₂ ≠ v₄) (h34 : v₃ ≠ v₄)
    (hv₁ : v₁.1 ∈ H.inc e.1) (hv₂ : v₂.1 ∈ H.inc e.1)
    (hv₃ : v₃.1 ∈ H.inc e.1) (hv₄ : v₄.1 ∈ H.inc e.1) : False := by
  classical
  have hsub : ({v₁.1, v₂.1, v₃.1, v₄.1} : Finset V) ⊆ H.inc e.1 := fun z hz ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> assumption
  have hcard4 : #({v₁.1, v₂.1, v₃.1, v₄.1} : Finset V) = 4 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair] <;>
      simp [Subtype.val_injective.eq_iff, *]
  have hle := Finset.card_le_card hsub; rw [hcard4, hU e.1 e.2] at hle; omega

private lemma contradiction_of_distinct_comp_fourCycle {H : MultiHypergraph V E}
    (hU : H.IsUniform 3) {G' : SimpleGraph (H.verts ⊕ H.edges)}
    (hG' : IsEulerIncidenceSubgraph H G')
    (hno_dim : ∀ {u : H.verts ⊕ H.edges} {c : H.leviGraph.Walk u u}, ¬IsDiminishingCycle H G' c)
    {a u : H.verts} (hnot : ¬G'.Reachable (Sum.inl a) (Sum.inl u))
    {e₁ e₂ : H.edges} (he12 : e₁ ≠ e₂)
    (ha1 : a.1 ∈ H.inc e₁.1) (hu1 : u.1 ∈ H.inc e₁.1)
    (ha2 : a.1 ∈ H.inc e₂.1) (hu2 : u.1 ∈ H.inc e₂.1)
    (hcomp : ¬G'.Reachable (Sum.inr e₁) (Sum.inr e₂)) : False := by
  have hau : a ≠ u := fun h ↦ hnot (h ▸ SimpleGraph.Reachable.rfl)
  obtain ⟨c, _, _, hc_edge, hc_int_iff⟩ := exists_fourCycle G' hau he12 ha1 hu1 hu2 ha2
  have hc_int : IsInterchangingCycle H G' c := hc_int_iff.mpr
    ⟨hG'.adj_xor_adj_of_not_reachable hU e₁ ha1 hu1 hnot,
     (hG'.adj_xor_adj_of_not_reachable hU e₂ ha2 hu2 hnot).symm⟩
  have hside : ∀ p ∈ c.edgeSet, p ∈ G'.edgeSet →
      ((p = s(Sum.inl a, Sum.inr e₁) ∨ p = s(Sum.inr e₁, Sum.inl u)) ∧
        ∀ x ∈ p, G'.Reachable x (Sum.inr e₁)) ∨
      ((p = s(Sum.inl u, Sum.inr e₂) ∨ p = s(Sum.inr e₂, Sum.inl a)) ∧
        ∀ x ∈ p, G'.Reachable x (Sum.inr e₂)) := fun p hp hpG ↦ by
    rcases (hc_edge p).mp hp with rfl | rfl | rfl | rfl
    · exact Or.inl ⟨Or.inl rfl, fun x hx ↦
        (Sym2.mem_iff.mp hx).elim (· ▸ (G'.mem_edgeSet.mp hpG).reachable) (· ▸ .rfl)⟩
    · exact Or.inl ⟨Or.inr rfl, fun x hx ↦
        (Sym2.mem_iff.mp hx).elim (· ▸ .rfl) (· ▸ (G'.mem_edgeSet.mp hpG).symm.reachable)⟩
    · exact Or.inr ⟨Or.inl rfl, fun x hx ↦
        (Sym2.mem_iff.mp hx).elim (· ▸ (G'.mem_edgeSet.mp hpG).reachable) (· ▸ .rfl)⟩
    · exact Or.inr ⟨Or.inr rfl, fun x hx ↦
        (Sym2.mem_iff.mp hx).elim (· ▸ .rfl) (· ▸ (G'.mem_edgeSet.mp hpG).symm.reachable)⟩
  have hdist : ∀ p₁ p₂ : Sym2 (H.verts ⊕ H.edges), p₁ ∈ c.edgeSet → p₂ ∈ c.edgeSet →
      p₁ ∈ G'.edgeSet → p₂ ∈ G'.edgeSet →
      (∃ x ∈ p₁, ∃ y ∈ p₂, G'.Reachable x y) → p₁ = p₂ :=
    fun p₁ p₂ hp₁ hp₂ hp₁G hp₂G ⟨x, hx, y, hy, hxy⟩ ↦ by
      rcases hside p₁ hp₁ hp₁G with ⟨hs1, hr1⟩ | ⟨hs1, hr1⟩ <;>
        rcases hside p₂ hp₂ hp₂G with ⟨hs2, hr2⟩ | ⟨hs2, hr2⟩
      · rcases hs1 with rfl | rfl <;> rcases hs2 with rfl | rfl
        exacts [rfl,
          (hnot ((G'.mem_edgeSet.mp hp₁G).reachable.trans
            (G'.mem_edgeSet.mp hp₂G).reachable)).elim,
          (hnot ((G'.mem_edgeSet.mp hp₂G).reachable.trans
            (G'.mem_edgeSet.mp hp₁G).reachable)).elim, rfl]
      · exact (hcomp ((hr1 x hx).symm.trans (hxy.trans (hr2 y hy)))).elim
      · exact (hcomp ((hr2 y hy).symm.trans (hxy.symm.trans (hr1 x hx)))).elim
      · rcases hs1 with rfl | rfl <;> rcases hs2 with rfl | rfl
        exacts [rfl,
          (hnot ((G'.mem_edgeSet.mp hp₂G).symm.reachable.trans
            (G'.mem_edgeSet.mp hp₁G).symm.reachable)).elim,
          (hnot ((G'.mem_edgeSet.mp hp₁G).symm.reachable.trans
            (G'.mem_edgeSet.mp hp₂G).symm.reachable)).elim, rfl]
  exact hno_dim (isDiminishingCycle_of_distinct_components hG' hc_int hdist)

private lemma dim_fourCycle_in_C1 {H : MultiHypergraph V E} (hU : H.IsUniform 3)
    {G' : SimpleGraph (H.verts ⊕ H.edges)} (hG' : IsEulerIncidenceSubgraph H G')
    (hnt_G' : nonTrivialCompCount G' = 2)
    (hno_dim : ∀ {u : H.verts ⊕ H.edges} {c : H.leviGraph.Walk u u}, ¬IsDiminishingCycle H G' c)
    {C₁ C₂ : G'.ConnectedComponent} (hC12 : C₁ ≠ C₂)
    (hCuniv : ∀ C : G'.ConnectedComponent, C = C₁ ∨ C = C₂)
    {x u : H.verts} (hxC₁ : Sum.inl x ∈ C₁.supp) (huC₂ : Sum.inl u ∈ C₂.supp)
    {e₁ e₂ : H.edges} (he12 : e₁ ≠ e₂)
    (hx1 : x.1 ∈ H.inc e₁.1) (hu1 : u.1 ∈ H.inc e₁.1)
    (hx2 : x.1 ∈ H.inc e₂.1) (hu2 : u.1 ∈ H.inc e₂.1)
    (he₁C₁ : Sum.inr e₁ ∈ C₁.supp) (he₂C₁ : Sum.inr e₂ ∈ C₁.supp)
    (hdel1 : ∀ (c : H.leviGraph.Walk (Sum.inl x) (Sum.inl x)),
      (∀ p : Sym2 (H.verts ⊕ H.edges), p ∈ c.edgeSet ↔
        p = s(Sum.inl x, Sum.inr e₁) ∨ p = s(Sum.inr e₁, Sum.inl u) ∨
        p = s(Sum.inl u, Sum.inr e₂) ∨ p = s(Sum.inr e₂, Sum.inl x)) →
      nonTrivialCompCount ((G'.deleteEdges c.edgeSet).induce C₁.supp) ≤ 1) :
    False := by
  have hxu := ne_inl_of_mem_supp hC12 hxC₁ huC₂
  have hnot_u1 := not_adj_of_mem_supp hC12.symm huC₂ he₁C₁
  have hnot_u2 := not_adj_of_mem_supp hC12.symm huC₂ he₂C₁
  have hadj_x1 := hG'.adj_inr_of_not_adj hU e₁ hu1 hx1 hxu.symm hnot_u1
  have hadj_x2 := hG'.adj_inr_of_not_adj hU e₂ hu2 hx2 hxu.symm hnot_u2
  obtain ⟨c, _, hc_inl, hc_edge, hc_int_iff⟩ := exists_fourCycle G' hxu he12 hx1 hu1 hu2 hx2
  have hc_int : IsInterchangingCycle H G' c := hc_int_iff.mpr
    ⟨Or.inl ⟨hadj_x1, hnot_u1⟩, Or.inr ⟨hadj_x2, hnot_u2⟩⟩
  have hle1 := nonTrivialCompCount_graphSymmDiff_le_one_of_forall_nontrivial hG' hc_int
    (fun C _ ↦ by
      rcases hCuniv C with rfl | hC2
      · exact hdel1 c hc_edge
      · rw [hC2]
        have hind : (G'.deleteEdges c.edgeSet).induce C₂.supp = G'.induce C₂.supp := by
          ext ⟨p, hp⟩ ⟨q, hq⟩
          simp only [SimpleGraph.induce_adj, SimpleGraph.deleteEdges_adj]
          refine ⟨And.left, fun hpq ↦ ⟨hpq, fun hmem ↦ ?_⟩⟩
          have hdis : ∀ {z : H.verts ⊕ H.edges}, z ∈ s(p, q) → z ∈ C₁.supp → False :=
            fun {z} hz hzC₁ ↦ (Sym2.mem_iff.mp hz).elim
              (ne_of_mem_supp hC12 hzC₁ hp) (ne_of_mem_supp hC12 hzC₁ hq)
          rcases (hc_edge s(p, q)).mp hmem with h | h | h | h
          exacts [hdis (h ▸ Sym2.mem_mk_left _ _) hxC₁, hdis (h ▸ Sym2.mem_mk_left _ _) he₁C₁,
            hdis (h ▸ Sym2.mem_mk_right _ _) he₂C₁, hdis (h ▸ Sym2.mem_mk_right _ _) hxC₁]
        rw [hind]
        exact nonTrivialCompCount_le_one_of_connected (connected_induce_supp C₂))
    (fun C _ ↦ by
      rcases hCuniv C with rfl | rfl
      exacts [⟨Sum.inl x, (hc_inl x).mpr (Or.inl rfl), hxC₁⟩,
        ⟨Sum.inl u, (hc_inl u).mpr (Or.inr rfl), huC₂⟩])
  exact hno_dim (isDiminishingCycle_iff.mpr ⟨hc_int, by omega⟩)

private lemma graphSymmDiff_adj_of_not_mem {W : Type*} {G0 G' : SimpleGraph W}
    {u : W} (c : G0.Walk u u) {x y : W} (hadj : G'.Adj x y)
    (hx : x ∉ c.support ∨ y ∉ c.support) : (graphSymmDiff G' (walkGraph c)).Adj x y :=
  deleteEdges_le_graphSymmDiff_walkGraph c Set.inter_subset_left
    (SimpleGraph.deleteEdges_adj.mpr ⟨hadj, fun hm ↦ hx.elim
      (fun h ↦ h (Walk.fst_mem_support_of_mem_edges c hm))
      (fun h ↦ h (Walk.snd_mem_support_of_mem_edges c hm))⟩)

private lemma reachable_graphSymmDiff_prefix_of_walk {W : Type*} {G0 G' : SimpleGraph W}
    {u : W} (c : G0.Walk u u) {C : G'.ConnectedComponent} {x y : W}
    (hx : x ∈ C.supp) (w : G'.Walk x y) :
    ∃ z ∈ C.supp, (z = y ∨ ∃ p ∈ c.edgeSet ∩ G'.edgeSet, z ∈ p) ∧
      (graphSymmDiff G' (walkGraph c)).Reachable x z := by
  induction w with
  | nil => exact ⟨_, hx, Or.inl rfl, .rfl⟩
  | @cons a b _ hadj _ ih =>
    by_cases hmem : s(a, b) ∈ c.edgeSet
    · exact ⟨a, hx, Or.inr ⟨s(a, b), ⟨hmem, G'.mem_edgeSet.mpr hadj⟩,
        Sym2.mem_mk_left a b⟩, .rfl⟩
    · have hbC : b ∈ C.supp := mem_supp_of_walk_mem_support hx (Walk.cons hadj .nil) (by simp)
      obtain ⟨z, hzC, hzc, hrz⟩ := ih hbC
      have hadj_star : (graphSymmDiff G' (walkGraph c)).Adj a b :=
        deleteEdges_le_graphSymmDiff_walkGraph c Set.inter_subset_left
          (SimpleGraph.deleteEdges_adj.mpr ⟨hadj, fun hm ↦ hmem hm⟩)
      exact ⟨z, hzC, hzc, hadj_star.reachable.trans hrz⟩

private lemma two_le_ncard_inl_of_comp {H : MultiHypergraph V E}
    {G' : SimpleGraph (H.verts ⊕ H.edges)} (hG' : IsEulerIncidenceSubgraph H G')
    {C : G'.ConnectedComponent} (hC : C.supp.Nontrivial) :
    2 ≤ ({v : H.verts | Sum.inl v ∈ C.supp} : Set H.verts).ncard :=
  (two_le_ncard_noncut_inl_of_isEulerIncidenceSubgraph hG' hC).trans
    (Set.ncard_le_ncard (fun _ hv ↦ hv.1) (Set.toFinite _))

private lemma mem_comp_of_two_mem_inc {H : MultiHypergraph V E} (hU : H.IsUniform 3)
    {G' : SimpleGraph (H.verts ⊕ H.edges)} (hG' : IsEulerIncidenceSubgraph H G')
    {C₁ C₂ : G'.ConnectedComponent} (hC12 : C₁ ≠ C₂)
    (hCuniv : ∀ C : G'.ConnectedComponent, C = C₁ ∨ C = C₂)
    {e : H.edges} {x y : H.verts} (hxy : x ≠ y)
    (hx : Sum.inl x ∈ C₁.supp) (hy : Sum.inl y ∈ C₁.supp)
    (hxe : x.1 ∈ H.inc e.1) (hye : y.1 ∈ H.inc e.1) : Sum.inr e ∈ C₁.supp := by
  rcases hCuniv (G'.connectedComponentMk (Sum.inr e)) with h1 | h2
  · rwa [ConnectedComponent.mem_supp_iff]
  · obtain ⟨w₁, w₂, hw12, hw₁, hw₂, _⟩ := hG'.exists_two_adj_inr e
    have heC₂ : Sum.inr e ∈ C₂.supp := (ConnectedComponent.mem_supp_iff _ _).mpr h2
    have hG_le := (isEulerIncidenceSubgraph_iff.mp hG').1
    exact (not_four_mem_inc hU e hxy
      (ne_inl_of_mem_supp hC12 hx (mem_supp_of_adj_inl heC₂ hw₁))
      (ne_inl_of_mem_supp hC12 hx (mem_supp_of_adj_inl heC₂ hw₂))
      (ne_inl_of_mem_supp hC12 hy (mem_supp_of_adj_inl heC₂ hw₁))
      (ne_inl_of_mem_supp hC12 hy (mem_supp_of_adj_inl heC₂ hw₂)) hw12 hxe hye
      ((H.leviGraph_adj_inl_inr w₁ e).mp (hG_le hw₁))
      ((H.leviGraph_adj_inl_inr w₂ e).mp (hG_le hw₂))).elim

private lemma le_graphSymmDiff_of_deleteEdges_comp {H : MultiHypergraph V E}
    {G' : SimpleGraph (H.verts ⊕ H.edges)} {u : H.verts ⊕ H.edges}
    (c : H.leviGraph.Walk u u) {C : G'.ConnectedComponent} {e₀ : Sym2 (H.verts ⊕ H.edges)}
    (hc_only : ∀ p ∈ c.edgeSet, p ∈ G'.edgeSet → (∀ z ∈ p, z ∈ C.supp) → p = e₀)
    {x y : H.verts ⊕ H.edges} (hx : x ∈ C.supp) (hr : (G'.deleteEdges {e₀}).Reachable x y) :
    (graphSymmDiff G' (walkGraph c)).Reachable x y := by
  obtain ⟨w⟩ := hr
  have hwC : ∀ z ∈ w.support, z ∈ C.supp := fun z hz ↦
    mem_supp_of_walk_mem_support hx (w.mapLe (SimpleGraph.deleteEdges_le _)) (by simpa using hz)
  refine ⟨w.transfer (graphSymmDiff G' (walkGraph c)) fun p hp ↦ ?_⟩
  have hq := w.edges_subset_edgeSet hp
  rw [SimpleGraph.edgeSet_deleteEdges, Set.mem_sdiff, Set.mem_singleton_iff] at hq
  revert hp hq
  refine Sym2.ind (fun a b hp hq ↦ ?_) p
  rw [SimpleGraph.mem_edgeSet, graphSymmDiff_adj, walkGraph_adj]
  exact Or.inl ⟨hq.1, fun hc ↦ hq.2 (hc_only s(a, b) hc hq.1 fun z hz ↦
    mem_of_mem_edges_of_support w hwC hp hz)⟩

end CaseLemmas

section CaseOne

variable {V E : Type*}

private lemma case1_double_count {H : MultiHypergraph V E} (hH : IsCovering H 3)
    {U₁ U₂ : Set H.verts} (hdisj : Disjoint U₁ U₂) (hunion : U₁ ∪ U₂ = Set.univ)
    (hc1 : U₁.ncard = 3) (hc2 : U₂.ncard = 3) :
    ∃ (a u : H.verts) (e₁ e₂ : H.edges),
      a ∈ U₁ ∧ u ∈ U₂ ∧ e₁ ≠ e₂ ∧
        a.1 ∈ H.inc e₁.1 ∧ u.1 ∈ H.inc e₁.1 ∧
        a.1 ∈ H.inc e₂.1 ∧ u.1 ∈ H.inc e₂.1 := by
  classical
  let F₁ : Finset H.verts := Finset.univ.filter (· ∈ U₁)
  let F₂ : Finset H.verts := Finset.univ.filter (· ∈ U₂)
  have hdisjF : Disjoint F₁ F₂ := Finset.disjoint_left.mpr fun v h1 h2 ↦
    Set.disjoint_left.mp hdisj (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  have hunionF : F₁ ∪ F₂ = Finset.univ := by
    ext v; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true,
      F₁, F₂]; rw [← Set.mem_union, hunion]; trivial
  have hc1F : #F₁ = 3 := by rw [← Set.ncard_coe_finset]; convert hc1 using 2; ext v; simp [F₁]
  have hc2F : #F₂ = 3 := by rw [← Set.ncard_coe_finset]; convert hc2 using 2; ext v; simp [F₂]
  by_contra hnone; push Not at hnone
  let A : H.edges → Finset H.verts := fun e ↦ F₁.filter fun a ↦ a.1 ∈ H.inc e.1
  let B : H.edges → Finset H.verts := fun e ↦ F₂.filter fun u ↦ u.1 ∈ H.inc e.1
  let S : H.edges → Finset (H.verts × H.verts) := fun e ↦ A e ×ˢ B e
  have hbi : F₁ ×ˢ F₂ = (Finset.univ : Finset H.edges).biUnion S := by
    ext ⟨a, u⟩
    simp only [Finset.mem_product, Finset.mem_biUnion, Finset.mem_univ, true_and,
      Finset.mem_filter, S, A, B]
    refine ⟨fun ⟨ha, hu⟩ ↦ ?_, fun ⟨_, ⟨ha, _⟩, ⟨hu, _⟩⟩ ↦ ⟨ha, hu⟩⟩
    have hau : a.1 ≠ u.1 := fun h ↦ Finset.disjoint_left.mp hdisjF ha (Subtype.ext h ▸ hu)
    obtain ⟨e_val, he, hae, hue⟩ := hH.exists_edge_pair a.2 u.2 hau
    exact ⟨⟨e_val, he⟩, ⟨ha, hae⟩, ⟨hu, hue⟩⟩
  have hpdisj : Set.PairwiseDisjoint (Finset.univ : Finset H.edges) S := by
    rintro e₁ _ e₂ _ he12
    rw [Function.onFun, Finset.disjoint_left]; rintro ⟨a, u⟩ h1 h2
    simp only [Finset.mem_product, Finset.mem_filter, S, A, B] at h1 h2
    exact hnone a u e₁ e₂ (Finset.mem_filter.mp h1.1.1).2 (Finset.mem_filter.mp h1.2.1).2 he12
      h1.1.2 h1.2.2 h2.1.2 h2.2.2
  have hcard_eq : #(F₁ ×ˢ F₂) = ∑ e : H.edges, #(S e) := by rw [hbi, Finset.card_biUnion hpdisj]
  have hcard_lhs : #(F₁ ×ˢ F₂) = 9 := by rw [Finset.card_product, hc1F, hc2F]
  have heven_each : ∀ e : H.edges, Even #(S e) := fun e ↦ by
    have hsplit : #(A e) + #(B e) = 3 := by
      have hdisj_f := Finset.disjoint_filter_filter
        (p := fun a ↦ a.1 ∈ H.inc e.1) (q := fun u ↦ u.1 ∈ H.inc e.1) hdisjF
      have hunion_f : A e ∪ B e = Finset.univ.filter fun v : H.verts ↦ v.1 ∈ H.inc e.1 := by
        ext v; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, A, B]
        have hv_un : v ∈ F₁ ∪ F₂ := hunionF ▸ Finset.mem_univ v
        rcases Finset.mem_union.mp hv_un with hv | hv <;> tauto
      have himg : (Finset.univ.filter fun v : H.verts ↦ v.1 ∈ H.inc e.1).image Subtype.val =
          H.inc e.1 := by
        ext x; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨v, hv, hvx⟩ ↦ hvx ▸ hv, fun hx ↦ ⟨⟨x, H.inc_subset_verts e.2 hx⟩, hx, rfl⟩⟩
      rw [← Finset.card_union_of_disjoint hdisj_f, hunion_f,
        ← Finset.card_image_of_injective _ Subtype.val_injective, himg, hH.isUniform e.1 e.2]
    rw [Finset.card_product]
    by_cases h1 : Even #(A e)
    · exact h1.mul_right #(B e)
    · obtain ⟨m, hm⟩ := Nat.not_even_iff_odd.mp h1
      exact Even.mul_left ⟨1 - m, by omega⟩ #(A e)
  have heven_sum : Even (∑ e : H.edges, #(S e)) :=
    Finset.sum_induction _ (fun n ↦ Even n) (fun _ _ ha hb ↦ ha.add hb) .zero
      fun e _ ↦ heven_each e
  rw [← hcard_eq, hcard_lhs] at heven_sum; obtain ⟨k, hk⟩ := heven_sum; omega

private lemma case1_noncut_contra {H : MultiHypergraph V E} (hH : IsCovering H 3)
    {G' : SimpleGraph (H.verts ⊕ H.edges)} (hG' : IsEulerIncidenceSubgraph H G')
    (hnt_G' : nonTrivialCompCount G' = 2)
    (hcomp_nt : ∀ C : G'.ConnectedComponent, C.supp.Nontrivial)
    (hno_dim : ∀ {u : H.verts ⊕ H.edges} {c : H.leviGraph.Walk u u}, ¬IsDiminishingCycle H G' c)
    {C₁ C₂ : G'.ConnectedComponent} (hC12 : C₁ ≠ C₂)
    (hCuniv : ∀ C : G'.ConnectedComponent, C = C₁ ∨ C = C₂)
    {x u : H.verts} (hxC₁ : Sum.inl x ∈ C₁.supp) (huC₂ : Sum.inl u ∈ C₂.supp)
    (hx_nc : ¬G'.IsCutVertex (Sum.inl x))
    {e₁ e₂ : H.edges} (he12 : e₁ ≠ e₂)
    (hx1 : x.1 ∈ H.inc e₁.1) (hu1 : u.1 ∈ H.inc e₁.1)
    (hx2 : x.1 ∈ H.inc e₂.1) (hu2 : u.1 ∈ H.inc e₂.1)
    (he₁C₁ : Sum.inr e₁ ∈ C₁.supp) (he₂C₁ : Sum.inr e₂ ∈ C₁.supp) : False := by
  refine dim_fourCycle_in_C1 hH.isUniform hG' hnt_G' hno_dim hC12 hCuniv hxC₁ huC₂ he12
    hx1 hu1 hx2 hu2 he₁C₁ he₂C₁ fun c hc_edge ↦ ?_
  have hu_nC₁ : Sum.inl u ∉ C₁.supp := fun h ↦ ne_inl_of_mem_supp hC12 h huC₂ rfl
  refine nonTrivialCompCount_induce_le_one_of_connected_sdiff hxC₁
    (connected_induce_sdiff_of_adj_on_sdiff (hcomp_nt C₁) hx_nc fun a' b' ha' hb' hab ↦ ?_)
  refine SimpleGraph.deleteEdges_adj.mpr ⟨hab, fun hmem ↦ ?_⟩
  have hor : Sum.inl x ∈ s(a', b') ∨ Sum.inl u ∈ s(a', b') := by
    rcases (hc_edge s(a', b')).mp hmem with h | h | h | h <;> rw [h] <;> simp
  rcases hor with h | h <;> rcases Sym2.mem_iff.mp h with rfl | rfl
  exacts [ha'.2 rfl, hb'.2 rfl, hu_nC₁ ha'.1, hu_nC₁ hb'.1]

private lemma case1_cut_ordered {H : MultiHypergraph V E} (hH : IsCovering H 3)
    {G' : SimpleGraph (H.verts ⊕ H.edges)} (hG' : IsEulerIncidenceSubgraph H G')
    (hnt_G' : nonTrivialCompCount G' = 2)
    (hcomp_nt : ∀ C : G'.ConnectedComponent, C.supp.Nontrivial)
    (hdeg_v : ∀ v : H.verts, 2 ≤ (G'.neighborSet (Sum.inl v)).ncard)
    (hno_dim : ∀ {u : H.verts ⊕ H.edges} {c : H.leviGraph.Walk u u}, ¬IsDiminishingCycle H G' c)
    {C₁ C₂ : G'.ConnectedComponent} (hC12 : C₁ ≠ C₂)
    (hCuniv : ∀ C : G'.ConnectedComponent, C = C₁ ∨ C = C₂)
    (hc1 : ({v : H.verts | Sum.inl v ∈ C₁.supp} : Set H.verts).ncard = 3)
    {a b c u : H.verts} (haC₁ : Sum.inl a ∈ C₁.supp) (hbC₁ : Sum.inl b ∈ C₁.supp)
    (hcC₁ : Sum.inl c ∈ C₁.supp) (huC₂ : Sum.inl u ∈ C₂.supp)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (ha_cut : G'.IsCutVertex (Sum.inl a))
    {e₁ e₂ : H.edges} (he12 : e₁ ≠ e₂)
    (ha1 : a.1 ∈ H.inc e₁.1) (hu1 : u.1 ∈ H.inc e₁.1)
    (ha2 : a.1 ∈ H.inc e₂.1) (hu2 : u.1 ∈ H.inc e₂.1)
    (he₁C₁ : Sum.inr e₁ ∈ C₁.supp) (he₂C₁ : Sum.inr e₂ ∈ C₁.supp)
    (hadj_a1 : G'.Adj (Sum.inl a) (Sum.inr e₁)) (hadj_a2 : G'.Adj (Sum.inl a) (Sum.inr e₂))
    (hb1 : G'.Adj (Sum.inl b) (Sum.inr e₁)) (hc2 : G'.Adj (Sum.inl c) (Sum.inr e₂)) :
    False := by
  have hG_le := (isEulerIncidenceSubgraph_iff.mp hG').1
  have hU₁_univ : ∀ v : H.verts, Sum.inl v ∈ C₁.supp → v = a ∨ v = b ∨ v = c := fun v hv ↦ by
    have hsub : ({a, b, c} : Set H.verts) ⊆ {v | Sum.inl v ∈ C₁.supp} := by
      rintro z (rfl | rfl | rfl) <;> assumption
    have hcard3 : ({a, b, c} : Set H.verts).ncard = 3 := by
      rw [Set.ncard_insert_of_notMem, Set.ncard_pair hbc]; simp [hab, hac]
    have heq := Set.eq_of_subset_of_ncard_le hsub (by rw [hc1, hcard3]) (Set.toFinite _)
    change v ∈ {v : H.verts | Sum.inl v ∈ C₁.supp} at hv; rwa [← heq] at hv
  have hb2_not := hG'.not_adj_third_of_adj_adj e₂ hac hab hbc.symm hadj_a2 hc2
  have hc1_not := hG'.not_adj_third_of_adj_adj e₁ hab hac hbc hadj_a1 hb1
  have exists_loop_back : ∀ (x y : H.verts) (ex ey : H.edges),
      Sum.inl x ∈ C₁.supp → Sum.inl y ∈ C₁.supp → a ≠ x → a ≠ y → x ≠ y → ex ≠ ey →
      G'.Adj (Sum.inl a) (Sum.inr ex) → G'.Adj (Sum.inl a) (Sum.inr ey) →
      G'.Adj (Sum.inl x) (Sum.inr ex) → ¬G'.Adj (Sum.inl x) (Sum.inr ey) →
      G'.Adj (Sum.inl y) (Sum.inr ey) →
      ∃ ez : H.edges, ez ≠ ex ∧ ez ≠ ey ∧
        G'.Adj (Sum.inl x) (Sum.inr ez) ∧ G'.Adj (Sum.inl a) (Sum.inr ez) := by
    intro x y ex ey hxC hyC hax hay hxy hexy haex haey hxx hxey hyey
    have h2x := hdeg_v x
    have hntx : (G'.neighborSet (Sum.inl x)).Nontrivial :=
      Set.one_lt_ncard_iff_nontrivial.mp (by omega)
    obtain ⟨pz, hpz_mem, hpz_ne⟩ := hntx.exists_ne (Sum.inr ex)
    have hpz : G'.Adj (Sum.inl x) pz := hpz_mem
    rcases pz with vx | ez
    · exact False.elim (H.not_leviGraph_adj_inl_inl x vx (hG_le hpz))
    · have hezx : ez ≠ ex := fun h ↦ hpz_ne (congrArg Sum.inr h)
      have hezy : ez ≠ ey := fun h ↦ hxey (h ▸ hpz)
      have hezC := mem_supp_of_adj_inr hxC hpz
      obtain ⟨w₁, w₂, hw12, hw₁, hw₂, _⟩ := hG'.exists_two_adj_inr ez
      obtain ⟨w, hwx, hwC, hwadj⟩ : ∃ w : H.verts, w ≠ x ∧ Sum.inl w ∈ C₁.supp ∧
          G'.Adj (Sum.inl w) (Sum.inr ez) := by
        by_cases h1 : w₁ = x
        exacts [⟨w₂, h1 ▸ hw12.symm, mem_supp_of_adj_inl hezC hw₂, hw₂⟩,
          ⟨w₁, h1, mem_supp_of_adj_inl hezC hw₁, hw₁⟩]
      have hw_axy : w = a ∨ w = x ∨ w = y := by
        rcases hU₁_univ w hwC with rfl | rfl | rfl
        · exact Or.inl rfl
        all_goals (rcases hU₁_univ x hxC with rfl | rfl | rfl <;>
          rcases hU₁_univ y hyC with rfl | rfl | rfl <;> tauto)
      rcases hw_axy with rfl | rfl | hwy
      · exact ⟨ez, hezx, hezy, hpz, hwadj⟩
      · exact False.elim (hwx rfl)
      · exfalso; rw [hwy] at hwadj
        obtain ⟨c6, hc6_cyc, hc6_len, _, _, hc6_edge, _⟩ :=
          exists_sixCycle G' hax hay hxy hezx.symm hexy hezy
            ((H.leviGraph_adj_inl_inr a ex).mp (hG_le haex))
            ((H.leviGraph_adj_inl_inr x ex).mp (hG_le hxx))
            ((H.leviGraph_adj_inl_inr x ez).mp (hG_le hpz))
            ((H.leviGraph_adj_inl_inr y ez).mp (hG_le hwadj))
            ((H.leviGraph_adj_inl_inr y ey).mp (hG_le hyey))
            ((H.leviGraph_adj_inl_inr a ey).mp (hG_le haey))
        have hc6_sub : ∀ p ∈ c6.edges, p ∈ G'.edgeSet := fun p hp ↦ by
          rcases (hc6_edge p).mp hp with rfl | rfl | rfl | rfl | rfl | rfl <;> rw [G'.mem_edgeSet]
          exacts [haex, hxx.symm, hpz, hwadj.symm, hyey, haey.symm]
        have h3 := le_ncard_noncut_inl_of_isCycle hG' (hcomp_nt C₁) haC₁
          (c6.transfer G' hc6_sub) (isCycle_transfer hc6_cyc hc6_sub) (k := 3)
          (by rw [Walk.length_transfer, hc6_len])
        have hle := Set.ncard_le_ncard (show {v : H.verts | Sum.inl v ∈ C₁.supp ∧
            ¬G'.IsCutVertex (Sum.inl v)} ⊆ {b, c} from fun v hv ↦ by
          rcases hU₁_univ v hv.1 with rfl | rfl | rfl
          exacts [(hv.2 ha_cut).elim, Set.mem_insert _ _, Set.mem_insert_of_mem _ rfl])
          (Set.toFinite _)
        rw [Set.ncard_pair hbc] at hle; omega
  obtain ⟨e₃, he31, he32, hb3, ha3⟩ := exists_loop_back b c e₁ e₂ hbC₁ hcC₁ hab hac hbc
    he12 hadj_a1 hadj_a2 hb1 hb2_not hc2
  obtain ⟨e₄, he42, he41, hc4, ha4⟩ := exists_loop_back c b e₂ e₁ hcC₁ hbC₁ hac hab hbc.symm
    he12.symm hadj_a2 hadj_a1 hc2 hc1_not hb1
  refine dim_fourCycle_in_C1 hH.isUniform hG' hnt_G' hno_dim hC12 hCuniv haC₁ huC₂ he12
    ha1 hu1 ha2 hu2 he₁C₁ he₂C₁ fun c4 hc4_edge ↦ ?_
  have hdel_adj : ∀ {v : H.verts} {e : H.edges}, Sum.inl v ∈ C₁.supp →
      (v = a → e ≠ e₁ ∧ e ≠ e₂) → G'.Adj (Sum.inl v) (Sum.inr e) →
      (G'.deleteEdges c4.edgeSet).Adj (Sum.inl v) (Sum.inr e) := fun {v e} hvC hne hadj ↦ by
    refine SimpleGraph.deleteEdges_adj.mpr ⟨hadj, fun hmem ↦ ?_⟩
    have hvu := ne_inl_of_mem_supp hC12 hvC huC₂
    rcases (hc4_edge _).mp hmem with h | h | h | h <;>
      simp only [Sym2.eq_iff, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq,
        and_false, or_false, false_or] at h <;> rcases h with ⟨rfl, rfl⟩
    exacts [(hne rfl).1 rfl, hvu rfl, hvu rfl, (hne rfl).2 rfl]
  have hreach_b := (hdel_adj hbC₁ (fun h ↦ (hab h.symm).elim) hb3).reachable.trans
    (hdel_adj haC₁ (fun _ ↦ ⟨he31, he32⟩) ha3).symm.reachable
  have hreach_c := (hdel_adj hcC₁ (fun h ↦ (hac h.symm).elim) hc4).reachable.trans
    (hdel_adj haC₁ (fun _ ↦ ⟨he41, he42⟩) ha4).symm.reachable
  have hto_a : ∀ x, ∀ hx : x ∈ C₁.supp,
      ((G'.deleteEdges c4.edgeSet).induce C₁.supp).Reachable ⟨x, hx⟩ ⟨Sum.inl a, haC₁⟩ := by
    intro x hx
    have hr_del : (G'.deleteEdges c4.edgeSet).Reachable x (Sum.inl a) := by
      rcases x with v | e
      · rcases hU₁_univ v hx with rfl | rfl | rfl; exacts [.rfl, hreach_b, hreach_c]
      · obtain ⟨w₁, w₂, hw12, hw₁, hw₂, _⟩ := hG'.exists_two_adj_inr e
        obtain ⟨w, hwa, hwC, hwadj⟩ : ∃ w : H.verts, w ≠ a ∧ Sum.inl w ∈ C₁.supp ∧
            G'.Adj (Sum.inl w) (Sum.inr e) := by
          rcases eq_or_ne w₁ a with rfl | h1
          exacts [⟨w₂, hw12.symm, mem_supp_of_adj_inl hx hw₂, hw₂⟩,
            ⟨w₁, h1, mem_supp_of_adj_inl hx hw₁, hw₁⟩]
        have hd := (hdel_adj hwC (fun h ↦ (hwa h).elim) hwadj).symm
        rcases hU₁_univ w hwC with rfl | rfl | rfl
        exacts [(hwa rfl).elim, hd.reachable.trans hreach_b, hd.reachable.trans hreach_c]
    obtain ⟨w⟩ := hr_del
    exact ⟨w.induce C₁.supp fun z hz ↦ mem_supp_of_walk_mem_support hx
      (w.mapLe (SimpleGraph.deleteEdges_le _)) (by simpa using hz)⟩
  have : Nonempty C₁.supp := ⟨⟨Sum.inl a, haC₁⟩⟩
  exact nonTrivialCompCount_le_one_of_connected
    ⟨fun p q ↦ (hto_a p.1 p.2).trans (hto_a q.1 q.2).symm⟩

private lemma case1_same_comp {H : MultiHypergraph V E} (hH : IsCovering H 3)
    {G' : SimpleGraph (H.verts ⊕ H.edges)} (hG' : IsEulerIncidenceSubgraph H G')
    (hnt_G' : nonTrivialCompCount G' = 2)
    (hcomp_nt : ∀ C : G'.ConnectedComponent, C.supp.Nontrivial)
    (hdeg_v : ∀ v : H.verts, 2 ≤ (G'.neighborSet (Sum.inl v)).ncard)
    (hno_dim : ∀ {u : H.verts ⊕ H.edges} {c : H.leviGraph.Walk u u}, ¬IsDiminishingCycle H G' c)
    {C₁ C₂ : G'.ConnectedComponent} (hC12 : C₁ ≠ C₂)
    (hCuniv : ∀ C : G'.ConnectedComponent, C = C₁ ∨ C = C₂)
    (hc1 : ({v : H.verts | Sum.inl v ∈ C₁.supp} : Set H.verts).ncard = 3)
    {a u : H.verts} (haC₁ : Sum.inl a ∈ C₁.supp) (huC₂ : Sum.inl u ∈ C₂.supp)
    {e₁ e₂ : H.edges} (he12 : e₁ ≠ e₂)
    (ha1 : a.1 ∈ H.inc e₁.1) (hu1 : u.1 ∈ H.inc e₁.1)
    (ha2 : a.1 ∈ H.inc e₂.1) (hu2 : u.1 ∈ H.inc e₂.1)
    (he₁C₁ : Sum.inr e₁ ∈ C₁.supp) (he₂C₁ : Sum.inr e₂ ∈ C₁.supp) : False := by
  classical
  let U₁ := Finset.univ.filter fun v : H.verts ↦ Sum.inl v ∈ C₁.supp
  have hc1F : #U₁ = 3 := by
    rw [← Set.ncard_coe_finset]; convert hc1 using 2; ext v; simp [U₁]
  by_cases ha_cut : G'.IsCutVertex (Sum.inl a)
  · have ha_mem : a ∈ U₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, haC₁⟩
    obtain ⟨b, c, hbc, hU₁_er⟩ :=
      Finset.card_eq_two.mp (by rw [Finset.card_erase_of_mem ha_mem, hc1F])
    obtain ⟨hba, hbU⟩ := Finset.mem_erase.mp (hU₁_er ▸ Finset.mem_insert_self b {c})
    obtain ⟨hca, hcU⟩ := Finset.mem_erase.mp
      (hU₁_er ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self c))
    have hbC₁ := (Finset.mem_filter.mp hbU).2; have hcC₁ := (Finset.mem_filter.mp hcU).2
    have hU₁_univ : ∀ v : H.verts, Sum.inl v ∈ C₁.supp → v = a ∨ v = b ∨ v = c := fun v hv ↦ by
      by_cases hva : v = a
      · exact Or.inl hva
      · have hve : v ∈ U₁.erase a :=
          Finset.mem_erase.mpr ⟨hva, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩
        rw [hU₁_er, Finset.mem_insert, Finset.mem_singleton] at hve; exact Or.inr hve
    have hnoncut_bc : ¬G'.IsCutVertex (Sum.inl b) ∧ ¬G'.IsCutVertex (Sum.inl c) := by
      have h2 := two_le_ncard_noncut_inl_of_isEulerIncidenceSubgraph hG' (hcomp_nt C₁)
      have hnot_cut : ∀ w₀, (w₀ = b ∨ w₀ = c) → G'.IsCutVertex (Sum.inl w₀) → False :=
        fun w₀ hw₀ hw_cut ↦ by
          have hle := Set.ncard_le_ncard (show {v : H.verts | Sum.inl v ∈ C₁.supp ∧
              ¬G'.IsCutVertex (Sum.inl v)} ⊆ ({b, c} : Set H.verts) \ {w₀} from fun v hv ↦
            ⟨by rcases hU₁_univ v hv.1 with rfl | rfl | rfl
                exacts [(hv.2 ha_cut).elim, Set.mem_insert _ _, Set.mem_insert_of_mem _ rfl],
              fun hvw ↦ hv.2 (hvw ▸ hw_cut)⟩) (Set.toFinite _)
          rcases hw₀ with rfl | rfl
          · rw [Set.insert_sdiff_self_of_notMem hbc, Set.ncard_singleton] at hle; omega
          · rw [Set.pair_comm, Set.insert_sdiff_self_of_notMem hbc.symm,
              Set.ncard_singleton] at hle; omega
      exact ⟨fun h ↦ hnot_cut b (Or.inl rfl) h, fun h ↦ hnot_cut c (Or.inr rfl) h⟩
    have hau := ne_inl_of_mem_supp hC12 haC₁ huC₂
    have hadj_a1 := hG'.adj_inr_of_not_adj hH.isUniform e₁ hu1 ha1 hau.symm
      (not_adj_of_mem_supp hC12.symm huC₂ he₁C₁)
    have hadj_a2 := hG'.adj_inr_of_not_adj hH.isUniform e₂ hu2 ha2 hau.symm
      (not_adj_of_mem_supp hC12.symm huC₂ he₂C₁)
    have hother_adj : ∀ e : H.edges, Sum.inr e ∈ C₁.supp →
        G'.Adj (Sum.inl b) (Sum.inr e) ∨ G'.Adj (Sum.inl c) (Sum.inr e) := fun e heC₁ ↦ by
      obtain ⟨w₁, w₂, hw12, hw₁, hw₂, _⟩ := hG'.exists_two_adj_inr e
      rcases hU₁_univ w₁ (mem_supp_of_adj_inl heC₁ hw₁) with rfl | rfl | rfl
      · rcases hU₁_univ w₂ (mem_supp_of_adj_inl heC₁ hw₂) with rfl | rfl | rfl
        exacts [(hw12 rfl).elim, Or.inl hw₂, Or.inr hw₂]
      exacts [Or.inl hw₁, Or.inr hw₁]
    have hG_le := (isEulerIncidenceSubgraph_iff.mp hG').1
    rcases hother_adj e₁ he₁C₁ with hb1 | hc1' <;>
      rcases hother_adj e₂ he₂C₁ with hb2 | hc2'
    · exact case1_noncut_contra hH hG' hnt_G' hcomp_nt hno_dim hC12 hCuniv hbC₁ huC₂
        hnoncut_bc.1 he12 ((H.leviGraph_adj_inl_inr b e₁).mp (hG_le hb1)) hu1
        ((H.leviGraph_adj_inl_inr b e₂).mp (hG_le hb2)) hu2 he₁C₁ he₂C₁
    · exact case1_cut_ordered hH hG' hnt_G' hcomp_nt hdeg_v hno_dim hC12 hCuniv hc1 haC₁ hbC₁
        hcC₁ huC₂ hba.symm hca.symm hbc ha_cut he12 ha1 hu1 ha2 hu2 he₁C₁ he₂C₁
        hadj_a1 hadj_a2 hb1 hc2'
    · exact case1_cut_ordered hH hG' hnt_G' hcomp_nt hdeg_v hno_dim hC12 hCuniv hc1 haC₁ hcC₁
        hbC₁ huC₂ hca.symm hba.symm hbc.symm ha_cut he12 ha1 hu1 ha2 hu2 he₁C₁ he₂C₁
        hadj_a1 hadj_a2 hc1' hb2
    · exact case1_noncut_contra hH hG' hnt_G' hcomp_nt hno_dim hC12 hCuniv hcC₁ huC₂
        hnoncut_bc.2 he12 ((H.leviGraph_adj_inl_inr c e₁).mp (hG_le hc1')) hu1
        ((H.leviGraph_adj_inl_inr c e₂).mp (hG_le hc2')) hu2 he₁C₁ he₂C₁
  · exact case1_noncut_contra hH hG' hnt_G' hcomp_nt hno_dim hC12 hCuniv haC₁ huC₂ ha_cut
      he12 ha1 hu1 ha2 hu2 he₁C₁ he₂C₁

private lemma case1_contradiction {H : MultiHypergraph V E} (hH : IsCovering H 3)
    {G' : SimpleGraph (H.verts ⊕ H.edges)} (hG' : IsEulerIncidenceSubgraph H G')
    (hnt_G' : nonTrivialCompCount G' = 2)
    (hcomp_nt : ∀ C : G'.ConnectedComponent, C.supp.Nontrivial)
    (hdeg_v : ∀ v : H.verts, 2 ≤ (G'.neighborSet (Sum.inl v)).ncard)
    (hno_dim : ∀ {u : H.verts ⊕ H.edges} {c : H.leviGraph.Walk u u}, ¬IsDiminishingCycle H G' c)
    {C₁ C₂ : G'.ConnectedComponent} (hC12 : C₁ ≠ C₂)
    (hCuniv : ∀ C : G'.ConnectedComponent, C = C₁ ∨ C = C₂)
    (hc1 : ({v : H.verts | Sum.inl v ∈ C₁.supp} : Set H.verts).ncard = 3)
    (hc2 : ({v : H.verts | Sum.inl v ∈ C₂.supp} : Set H.verts).ncard = 3) : False := by
  let U₁ : Set H.verts := {v : H.verts | Sum.inl v ∈ C₁.supp}
  let U₂ : Set H.verts := {v : H.verts | Sum.inl v ∈ C₂.supp}
  have hdisj : Disjoint U₁ U₂ :=
    Set.disjoint_left.mpr fun v hv1 hv2 ↦ ne_inl_of_mem_supp hC12 hv1 hv2 rfl
  have hunion : U₁ ∪ U₂ = Set.univ := by
    ext v; simp only [Set.mem_union, Set.mem_univ, iff_true, U₁, U₂, Set.mem_ofPred_eq,
      ConnectedComponent.mem_supp_iff]; exact hCuniv (G'.connectedComponentMk (Sum.inl v))
  obtain ⟨a, u, e₁, e₂, haC₁, huC₂, he12, ha1, hu1, ha2, hu2⟩ :=
    case1_double_count hH hdisj hunion hc1 hc2
  rcases hCuniv (G'.connectedComponentMk (Sum.inr e₁)) with h1 | h1 <;>
    rcases hCuniv (G'.connectedComponentMk (Sum.inr e₂)) with h2 | h2 <;>
    simp only [← ConnectedComponent.mem_supp_iff] at h1 h2
  · exact case1_same_comp hH hG' hnt_G' hcomp_nt hdeg_v hno_dim hC12 hCuniv hc1 haC₁ huC₂ he12
      ha1 hu1 ha2 hu2 h1 h2
  · exact contradiction_of_distinct_comp_fourCycle hH.isUniform hG' hno_dim
      (not_reachable_of_mem_supp hC12 haC₁ huC₂) he12 ha1 hu1 ha2 hu2
      (not_reachable_of_mem_supp hC12 h1 h2)
  · exact contradiction_of_distinct_comp_fourCycle hH.isUniform hG' hno_dim
      (not_reachable_of_mem_supp hC12 haC₁ huC₂) he12 ha1 hu1 ha2 hu2
      (fun hr ↦ not_reachable_of_mem_supp hC12 h2 h1 hr.symm)
  · exact case1_same_comp hH hG' hnt_G' hcomp_nt hdeg_v hno_dim hC12.symm
      (fun C ↦ (hCuniv C).symm) hc2 huC₂ haC₁ he12 hu1 ha1 hu2 ha2 h1 h2

end CaseOne

section CaseTwo

variable {V E : Type*}

private lemma case2_subcase4 {H : MultiHypergraph V E} (hH : IsCovering H 3)
    {G' : SimpleGraph (H.verts ⊕ H.edges)} (hG' : IsEulerIncidenceSubgraph H G')
    (hnt_G' : nonTrivialCompCount G' = 2)
    (hno_dim : ∀ {u : H.verts ⊕ H.edges} {c : H.leviGraph.Walk u u}, ¬IsDiminishingCycle H G' c)
    {C₁ C₂ : G'.ConnectedComponent} (hC12 : C₁ ≠ C₂)
    (hCuniv : ∀ C : G'.ConnectedComponent, C = C₁ ∨ C = C₂)
    {a b : H.verts} (hab : a ≠ b) (haC₁ : Sum.inl a ∈ C₁.supp) (hbC₁ : Sum.inl b ∈ C₁.supp)
    (hU₁_sub : ∀ v : H.verts, Sum.inl v ∈ C₁.supp → v = a ∨ v = b)
    (hE₁_adj : ∀ e : H.edges, Sum.inr e ∈ C₁.supp →
      G'.Adj (Sum.inl a) (Sum.inr e) ∧ G'.Adj (Sum.inl b) (Sum.inr e))
    {u v w : H.verts} (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (huC₂ : Sum.inl u ∈ C₂.supp) (hvC₂ : Sum.inl v ∈ C₂.supp) (hwC₂ : Sum.inl w ∈ C₂.supp)
    {e₁ e₂ e₃ e₅ : H.edges}
    (he₁C₁ : Sum.inr e₁ ∈ C₁.supp) (he₂C₁ : Sum.inr e₂ ∈ C₁.supp) (he₃C₁ : Sum.inr e₃ ∈ C₁.supp)
    (he12 : e₁ ≠ e₂) (he13 : e₁ ≠ e₃) (he23 : e₂ ≠ e₃)
    (hu1 : u.1 ∈ H.inc e₁.1) (hv2 : v.1 ∈ H.inc e₂.1) (hw3 : w.1 ∈ H.inc e₃.1)
    (ha1 : a.1 ∈ H.inc e₁.1) (ha2 : a.1 ∈ H.inc e₂.1) (ha3 : a.1 ∈ H.inc e₃.1)
    (he₅C₂ : Sum.inr e₅ ∈ C₂.supp)
    (hu5 : u.1 ∈ H.inc e₅.1) (hv5 : v.1 ∈ H.inc e₅.1) (hw5 : w.1 ∈ H.inc e₅.1) : False := by
  have haux : ∀ (x₁ x₂ x₃ : H.verts) (ex ey er : H.edges),
      x₁ ≠ x₂ → x₁ ≠ x₃ → x₂ ≠ x₃ →
      Sum.inl x₁ ∈ C₂.supp → Sum.inl x₂ ∈ C₂.supp → Sum.inl x₃ ∈ C₂.supp →
      ex ≠ ey → ex ≠ er → ey ≠ er →
      Sum.inr ex ∈ C₁.supp → Sum.inr ey ∈ C₁.supp → Sum.inr er ∈ C₁.supp →
      a.1 ∈ H.inc ex.1 → x₁.1 ∈ H.inc ex.1 → a.1 ∈ H.inc ey.1 → x₂.1 ∈ H.inc ey.1 →
      x₁.1 ∈ H.inc e₅.1 → x₂.1 ∈ H.inc e₅.1 → x₃.1 ∈ H.inc e₅.1 →
      G'.Adj (Sum.inl x₁) (Sum.inr e₅) → G'.Adj (Sum.inl x₃) (Sum.inr e₅) → False := by
    intro x₁ x₂ x₃ ex ey er h12 h13 h23 hx₁C₂ hx₂C₂ hx₃C₂ hex_y hex_r hey_r
      hexC₁ heyC₁ herC₁ haex hx₁ex haey hx₂ey hx₁5 hx₂5 hx₃5 hx₁5_adj hx₃5_adj
    have hx₂5_not := hG'.not_adj_third_of_adj_adj e₅ h13 h12 h23.symm hx₁5_adj hx₃5_adj
    obtain ⟨c, _, _, hc_inl, hc_inr, hc_edge, hc_int_iff⟩ := exists_sixCycle G'
      (ne_inl_of_mem_supp hC12 haC₁ hx₁C₂) (ne_inl_of_mem_supp hC12 haC₁ hx₂C₂) h12
      (ne_inr_of_mem_supp hC12 hexC₁ he₅C₂) hex_y (ne_inr_of_mem_supp hC12 heyC₁ he₅C₂).symm
      haex hx₁ex hx₁5 hx₂5 hx₂ey haey
    have hc_int : IsInterchangingCycle H G' c := hc_int_iff.mpr
      ⟨Or.inl ⟨(hE₁_adj ex hexC₁).1, not_adj_of_mem_supp hC12.symm hx₁C₂ hexC₁⟩,
       Or.inl ⟨hx₁5_adj, hx₂5_not⟩,
       Or.inr ⟨(hE₁_adj ey heyC₁).1, not_adj_of_mem_supp hC12.symm hx₂C₂ heyC₁⟩⟩
    have hconn1 : ((G'.deleteEdges c.edgeSet).induce C₁.supp).Connected := by
      have hb_nC : Sum.inl b ∉ c.support := by
        rw [hc_inl]; rintro (rfl | rfl | rfl)
        exacts [hab rfl, ne_inl_of_mem_supp hC12 hbC₁ hx₁C₂ rfl,
          ne_inl_of_mem_supp hC12 hbC₁ hx₂C₂ rfl]
      have her_nC : Sum.inr er ∉ c.support := by
        rw [hc_inr]; rintro (rfl | rfl | rfl)
        exacts [hex_r rfl, ne_inr_of_mem_supp hC12 herC₁ he₅C₂ rfl, hey_r rfl]
      have hnot_c : ∀ {p q}, G'.Adj p q → q ∉ c.support → (G'.deleteEdges c.edgeSet).Adj p q :=
        fun hadj hq ↦ SimpleGraph.deleteEdges_adj.mpr
          ⟨hadj, fun hm ↦ hq (Walk.snd_mem_support_of_mem_edges c hm)⟩
      have hba_del : (G'.deleteEdges c.edgeSet).Reachable (Sum.inl a) (Sum.inl b) :=
        (hnot_c (hE₁_adj er herC₁).1 her_nC).reachable.trans
          (hnot_c (hE₁_adj er herC₁).2.symm hb_nC).reachable
      have hto_b : ∀ q, ∀ hq : q ∈ C₁.supp,
          ((G'.deleteEdges c.edgeSet).induce C₁.supp).Reachable ⟨q, hq⟩ ⟨Sum.inl b, hbC₁⟩ := by
        intro q hq
        have hr_del : (G'.deleteEdges c.edgeSet).Reachable q (Sum.inl b) := by
          rcases q with v | e
          · rcases hU₁_sub v hq with rfl | rfl; exacts [hba_del, .rfl]
          · exact (hnot_c (hE₁_adj e hq).2.symm hb_nC).reachable
        obtain ⟨w⟩ := hr_del
        exact ⟨w.induce C₁.supp fun z hz ↦ mem_supp_of_walk_mem_support hq
          (w.mapLe (SimpleGraph.deleteEdges_le _)) (by simpa using hz)⟩
      have : Nonempty C₁.supp := ⟨⟨Sum.inl b, hbC₁⟩⟩
      exact ⟨fun p q ↦ (hto_b p.1 p.2).trans (hto_b q.1 q.2).symm⟩
    have hconn2 : ((G'.deleteEdges c.edgeSet).induce C₂.supp).Connected := by
      let e₀ := s(Sum.inl x₁, Sum.inr e₅)
      have hc_only : ∀ p ∈ c.edgeSet, p ∈ G'.edgeSet → (∀ z ∈ p, z ∈ C₂.supp) → p = e₀ :=
        fun p hpc hpG hpC₂ ↦ by
          rcases (hc_edge p).mp hpc with rfl | rfl | rfl | rfl | rfl | rfl
          · exact (ne_of_mem_supp hC12 haC₁ (hpC₂ _ (Sym2.mem_mk_left _ _)) rfl).elim
          · exact (ne_of_mem_supp hC12 hexC₁ (hpC₂ _ (Sym2.mem_mk_left _ _)) rfl).elim
          · rfl
          · exact (hx₂5_not (G'.mem_edgeSet.mp hpG).symm).elim
          · exact (ne_of_mem_supp hC12 heyC₁ (hpC₂ _ (Sym2.mem_mk_right _ _)) rfl).elim
          · exact (ne_of_mem_supp hC12 heyC₁ (hpC₂ _ (Sym2.mem_mk_left _ _)) rfl).elim
      have : Nonempty C₂.supp := ⟨⟨Sum.inl x₁, hx₁C₂⟩⟩
      refine ⟨fun ⟨p, hp⟩ ⟨q, hq⟩ ↦ ?_⟩
      obtain ⟨w⟩ :=
        (hG'.reachable_deleteEdges_singleton e₀ p q).mpr (C₂.reachable_of_mem_supp hp hq)
      have hsub : ∀ r ∈ w.edges, r ∈ (G'.deleteEdges c.edgeSet).edgeSet := fun r hr_e ↦ by
        have hr_del := w.edges_subset_edgeSet hr_e
        rw [SimpleGraph.edgeSet_deleteEdges, Set.mem_sdiff, Set.mem_singleton_iff] at hr_del
        rw [SimpleGraph.edgeSet_deleteEdges]
        exact ⟨hr_del.1, fun hrc ↦ hr_del.2 (hc_only r hrc hr_del.1 fun z hz ↦
          mem_of_mem_edges_of_support w (fun z hz ↦ mem_supp_of_walk_mem_support hp
            (w.mapLe (SimpleGraph.deleteEdges_le _)) (by simpa using hz)) hr_e hz)⟩
      let w' := w.transfer (G'.deleteEdges c.edgeSet) hsub
      exact ⟨w'.induce C₂.supp fun z hz ↦ mem_supp_of_walk_mem_support hp
        (w'.mapLe (SimpleGraph.deleteEdges_le _)) (by simpa using hz)⟩
    have hle1 := nonTrivialCompCount_graphSymmDiff_le_one_of_forall_nontrivial hG' hc_int
      (fun C _ ↦ by
        rcases hCuniv C with rfl | hC2
        · exact nonTrivialCompCount_le_one_of_connected hconn1
        · rw [hC2]; exact nonTrivialCompCount_le_one_of_connected hconn2)
      (fun C _ ↦ by
        rcases hCuniv C with rfl | hC2
        · exact ⟨Sum.inl a, (hc_inl a).mpr (Or.inl rfl), haC₁⟩
        · rw [hC2]; exact ⟨Sum.inl x₁, (hc_inl x₁).mpr (Or.inr (Or.inl rfl)), hx₁C₂⟩)
    exact hno_dim (isDiminishingCycle_iff.mpr ⟨hc_int, by omega⟩)
  by_cases hu5_adj : G'.Adj (Sum.inl u) (Sum.inr e₅)
  · by_cases hw5_adj : G'.Adj (Sum.inl w) (Sum.inr e₅)
    · exact haux u v w e₁ e₂ e₃ huv huw hvw huC₂ hvC₂ hwC₂ he12 he13 he23
        he₁C₁ he₂C₁ he₃C₁ ha1 hu1 ha2 hv2 hu5 hv5 hw5 hu5_adj hw5_adj
    · exact haux u w v e₁ e₃ e₂ huw huv hvw.symm huC₂ hwC₂ hvC₂ he13 he12 he23.symm
        he₁C₁ he₃C₁ he₂C₁ ha1 hu1 ha3 hw3 hu5 hw5 hv5 hu5_adj
        (hG'.adj_inr_of_not_adj hH.isUniform e₅ hw5 hv5 hvw.symm hw5_adj)
  · exact haux v u w e₂ e₁ e₃ huv.symm hvw huw hvC₂ huC₂ hwC₂ he12.symm he23 he13
      he₂C₁ he₁C₁ he₃C₁ ha2 hv2 ha1 hu1 hv5 hu5 hw5
      (hG'.adj_inr_of_not_adj hH.isUniform e₅ hu5 hv5 huv hu5_adj)
      (hG'.adj_inr_of_not_adj hH.isUniform e₅ hu5 hw5 huw hu5_adj)

private lemma case2_subcase2_aux {H : MultiHypergraph V E}
    {G' : SimpleGraph (H.verts ⊕ H.edges)} (hG' : IsEulerIncidenceSubgraph H G')
    (hnt_G' : nonTrivialCompCount G' = 2)
    (hno_dim : ∀ {u : H.verts ⊕ H.edges} {c : H.leviGraph.Walk u u}, ¬IsDiminishingCycle H G' c)
    {C₁ C₂ : G'.ConnectedComponent} (hC12 : C₁ ≠ C₂)
    (hCuniv : ∀ C : G'.ConnectedComponent, C = C₁ ∨ C = C₂)
    {x x' : H.verts} (hxx' : x ≠ x') (hxC₁ : Sum.inl x ∈ C₁.supp) (hx'C₁ : Sum.inl x' ∈ C₁.supp)
    {y w z : H.verts} (hyw : y ≠ w) (hyz : y ≠ z) (hwz : w ≠ z)
    (hyC₂ : Sum.inl y ∈ C₂.supp) (hwC₂ : Sum.inl w ∈ C₂.supp) (hzC₂ : Sum.inl z ∈ C₂.supp)
    {e_x e_y e_w e_z e₅ : H.edges}
    (he_xC₁ : Sum.inr e_x ∈ C₁.supp) (he_yC₁ : Sum.inr e_y ∈ C₁.supp)
    (he_wC₂ : Sum.inr e_w ∈ C₂.supp) (he_zC₂ : Sum.inr e_z ∈ C₂.supp)
    (he₅C₂ : Sum.inr e₅ ∈ C₂.supp)
    (hexy : e_x ≠ e_y) (hewz : e_w ≠ e_z) (hew5 : e_w ≠ e₅) (hez5 : e_z ≠ e₅)
    (hE₁_adj : ∀ e : H.edges, Sum.inr e ∈ C₁.supp →
      G'.Adj (Sum.inl x) (Sum.inr e) ∧ G'.Adj (Sum.inl x') (Sum.inr e))
    (hx_ex : x.1 ∈ H.inc e_x.1) (hy_ex : y.1 ∈ H.inc e_x.1)
    (hx_ew : x.1 ∈ H.inc e_w.1) (hw_ew : w.1 ∈ H.inc e_w.1)
    (hw_ew_adj : G'.Adj (Sum.inl w) (Sum.inr e_w)) (hz_ew_adj : G'.Adj (Sum.inl z) (Sum.inr e_w))
    (hw_ez_adj : G'.Adj (Sum.inl w) (Sum.inr e_z)) (hz_ez_adj : G'.Adj (Sum.inl z) (Sum.inr e_z))
    (hy_5 : y.1 ∈ H.inc e₅.1) (hw_5 : w.1 ∈ H.inc e₅.1)
    (hxor5 : Xor (G'.Adj (Sum.inl y) (Sum.inr e₅)) (G'.Adj (Sum.inl w) (Sum.inr e₅))) :
    False := by
  have hy_ex_not := not_adj_of_mem_supp hC12.symm hyC₂ he_xC₁
  have hx_ew_not := not_adj_of_mem_supp hC12 hxC₁ he_wC₂
  obtain ⟨c, _, _, hc_inl, hc_inr, hc_edge, hc_int_iff⟩ := exists_sixCycle G'
    (ne_inl_of_mem_supp hC12 hxC₁ hyC₂) (ne_inl_of_mem_supp hC12 hxC₁ hwC₂) hyw
    (ne_inr_of_mem_supp hC12 he_xC₁ he₅C₂) (ne_inr_of_mem_supp hC12 he_xC₁ he_wC₂) hew5.symm
    hx_ex hy_ex hy_5 hw_5 hw_ew hx_ew
  have hc_int : IsInterchangingCycle H G' c := hc_int_iff.mpr
    ⟨Or.inl ⟨(hE₁_adj e_x he_xC₁).1, hy_ex_not⟩, hxor5, Or.inl ⟨hw_ew_adj, hx_ew_not⟩⟩
  let Gstar := graphSymmDiff G' (walkGraph c)
  have hflip : ∀ {p q}, s(p, q) ∈ c.edgeSet → ¬G'.Adj p q → Gstar.Adj p q := fun hm hn ↦
    graphSymmDiff_adj.mpr (Or.inr ⟨(walkGraph_adj c).mpr hm, hn⟩)
  have hx'_nC : Sum.inl x' ∉ c.support := by
    rw [hc_inl]; rintro (rfl | rfl | rfl)
    exacts [hxx' rfl, ne_inl_of_mem_supp hC12 hx'C₁ hyC₂ rfl,
      ne_inl_of_mem_supp hC12 hx'C₁ hwC₂ rfl]
  have hz_nC : Sum.inl z ∉ c.support := by
    rw [hc_inl]; rintro (rfl | rfl | rfl)
    exacts [ne_inl_of_mem_supp hC12 hxC₁ hzC₂ rfl, hyz.symm rfl, hwz.symm rfl]
  have he_y_nC : Sum.inr e_y ∉ c.support := by
    rw [hc_inr]; rintro (rfl | rfl | rfl)
    exacts [hexy.symm rfl, ne_inr_of_mem_supp hC12 he_yC₁ he₅C₂ rfl,
      ne_inr_of_mem_supp hC12 he_yC₁ he_wC₂ rfl]
  have he_z_nC : Sum.inr e_z ∉ c.support := by
    rw [hc_inr]; rintro (rfl | rfl | rfl)
    exacts [ne_inr_of_mem_supp hC12 he_xC₁ he_zC₂ rfl, hez5.symm rfl, hewz.symm rfl]
  have h_ew_x := hflip ((hc_edge _).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))
    (fun h ↦ hx_ew_not h.symm)
  have h_w_x : Gstar.Reachable (Sum.inl w) (Sum.inl x) :=
    ((graphSymmDiff_adj_of_not_mem c hw_ez_adj (Or.inr he_z_nC)).reachable.trans
      (graphSymmDiff_adj_of_not_mem c hz_ez_adj.symm (Or.inr hz_nC)).reachable).trans
      ((graphSymmDiff_adj_of_not_mem c hz_ew_adj (Or.inl hz_nC)).reachable.trans h_ew_x.reachable)
  have h_y_x : Gstar.Reachable (Sum.inl y) (Sum.inl x) :=
    ((hflip ((hc_edge _).mpr (Or.inr (Or.inl Sym2.eq_swap))) hy_ex_not).reachable.trans
      (graphSymmDiff_adj_of_not_mem c
        (hE₁_adj e_x he_xC₁).2.symm (Or.inr hx'_nC)).reachable).trans
      ((graphSymmDiff_adj_of_not_mem c (hE₁_adj e_y he_yC₁).2 (Or.inr he_y_nC)).reachable.trans
        (graphSymmDiff_adj_of_not_mem c (hE₁_adj e_y he_yC₁).1.symm (Or.inl he_y_nC)).reachable)
  have h_e5_x : Gstar.Reachable (Sum.inr e₅) (Sum.inl x) := by
    rcases hxor5 with ⟨_, hnot⟩ | ⟨_, hnot⟩
    · exact (hflip ((hc_edge _).mpr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
        fun h ↦ hnot h.symm).reachable.trans h_w_x
    · exact (hflip ((hc_edge _).mpr (Or.inr (Or.inr (Or.inl Sym2.eq_swap))))
        fun h ↦ hnot h.symm).reachable.trans h_y_x
  have hto_x : ∀ q : H.verts ⊕ H.edges, Gstar.Reachable q (Sum.inl x) := fun q ↦ by
    rcases hCuniv (G'.connectedComponentMk q) with hC1 | hC2
    · have hq : q ∈ C₁.supp := (ConnectedComponent.mem_supp_iff _ _).mpr hC1
      have hc_only : ∀ p ∈ c.edgeSet, p ∈ G'.edgeSet → (∀ r ∈ p, r ∈ C₁.supp) →
          p = s(Sum.inl x, Sum.inr e_x) := fun p hpc _ hpC₁ ↦ by
        rcases (hc_edge p).mp hpc with rfl | rfl | rfl | rfl | rfl | rfl
        exacts [rfl,
          (ne_of_mem_supp hC12 (hpC₁ _ (Sym2.mem_mk_right _ _)) hyC₂ rfl).elim,
          (ne_of_mem_supp hC12 (hpC₁ _ (Sym2.mem_mk_left _ _)) hyC₂ rfl).elim,
          (ne_of_mem_supp hC12 (hpC₁ _ (Sym2.mem_mk_left _ _)) he₅C₂ rfl).elim,
          (ne_of_mem_supp hC12 (hpC₁ _ (Sym2.mem_mk_left _ _)) hwC₂ rfl).elim,
          (ne_of_mem_supp hC12 (hpC₁ _ (Sym2.mem_mk_left _ _)) he_wC₂ rfl).elim]
      exact le_graphSymmDiff_of_deleteEdges_comp c hc_only hq
        ((hG'.reachable_deleteEdges_singleton _ q (Sum.inl x)).mpr
          (C₁.reachable_of_mem_supp hq hxC₁))
    · have hq : q ∈ C₂.supp := (ConnectedComponent.mem_supp_iff _ _).mpr hC2
      obtain ⟨w0⟩ := C₂.reachable_of_mem_supp hq hwC₂
      obtain ⟨r, hrC₂, hr, hqr⟩ := reachable_graphSymmDiff_prefix_of_walk c hq w0
      rcases hr with rfl | ⟨p, ⟨hpc, hpG⟩, hrp⟩
      · exact hqr.trans h_w_x
      · rcases (hc_edge p).mp hpc with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ((Sym2.mem_iff.mp hrp).elim (fun h ↦ ne_of_mem_supp hC12 hxC₁ hrC₂ h.symm)
            (fun h ↦ ne_of_mem_supp hC12 he_xC₁ hrC₂ h.symm)).elim
        · exact (hy_ex_not (G'.mem_edgeSet.mp hpG).symm).elim
        · exact hqr.trans ((Sym2.mem_iff.mp hrp).elim (· ▸ h_y_x) (· ▸ h_e5_x))
        · exact hqr.trans ((Sym2.mem_iff.mp hrp).elim (· ▸ h_e5_x) (· ▸ h_w_x))
        · exact hqr.trans ((Sym2.mem_iff.mp hrp).elim (· ▸ h_w_x) (· ▸ h_ew_x.reachable))
        · exact (hx_ew_not (G'.mem_edgeSet.mp hpG).symm).elim
  have : Nonempty (H.verts ⊕ H.edges) := ⟨Sum.inl x⟩
  have hle1 := nonTrivialCompCount_le_one_of_connected ⟨fun p q ↦ (hto_x p).trans (hto_x q).symm⟩
  dsimp only [Gstar] at hle1; exact hno_dim (isDiminishingCycle_iff.mpr ⟨hc_int, by omega⟩)

private lemma exists_edge_xw_in_C2 {H : MultiHypergraph V E} (hH : IsCovering H 3)
    {G' : SimpleGraph (H.verts ⊕ H.edges)} (hG' : IsEulerIncidenceSubgraph H G')
    {C₁ C₂ : G'.ConnectedComponent} (hC12 : C₁ ≠ C₂)
    (hCuniv : ∀ C : G'.ConnectedComponent, C = C₁ ∨ C = C₂)
    {a b u v w x : H.verts} (hab : a ≠ b) (huw : u ≠ w) (hvw : v ≠ w)
    (haC₁ : Sum.inl a ∈ C₁.supp) (hbC₁ : Sum.inl b ∈ C₁.supp) (hxC₁ : Sum.inl x ∈ C₁.supp)
    (hx_ab : x = a ∨ x = b)
    (huC₂ : Sum.inl u ∈ C₂.supp) (hvC₂ : Sum.inl v ∈ C₂.supp) (hwC₂ : Sum.inl w ∈ C₂.supp)
    {e₁ e₂ : H.edges} (hE₁_pair : ∀ e : H.edges, Sum.inr e ∈ C₁.supp → e = e₁ ∨ e = e₂)
    (ha1 : a.1 ∈ H.inc e₁.1) (hb1 : b.1 ∈ H.inc e₁.1) (hu1 : u.1 ∈ H.inc e₁.1)
    (ha2 : a.1 ∈ H.inc e₂.1) (hb2 : b.1 ∈ H.inc e₂.1) (hv2 : v.1 ∈ H.inc e₂.1)
    (hno_cross : ∀ e : H.edges, Sum.inr e ∈ C₂.supp →
      ∀ y₁ : H.verts, (y₁ = a ∨ y₁ = b) → ∀ y₂ : H.verts, (y₂ = u ∨ y₂ = v) →
      ¬(y₁.1 ∈ H.inc e.1 ∧ y₂.1 ∈ H.inc e.1)) :
    ∃ (e : H.edges) (t : H.verts), Sum.inr e ∈ C₂.supp ∧ Sum.inl t ∈ C₂.supp ∧
      t ≠ u ∧ t ≠ v ∧ t ≠ w ∧ x.1 ∈ H.inc e.1 ∧ w.1 ∈ H.inc e.1 ∧ t.1 ∈ H.inc e.1 := by
  have hxw := ne_inl_of_mem_supp hC12 hxC₁ hwC₂
  obtain ⟨e_val, he, hxe, hwe⟩ := hH.exists_edge_pair x.2 w.2 (fun h ↦ hxw (Subtype.ext h))
  let e : H.edges := ⟨e_val, he⟩
  have heC₂ : Sum.inr e ∈ C₂.supp := by
    rcases hCuniv (G'.connectedComponentMk (Sum.inr e)) with h1 | h2
    · exfalso
      rcases hE₁_pair e ((ConnectedComponent.mem_supp_iff _ _).mpr h1) with he1 | he2
      · exact not_four_mem_inc hH.isUniform e₁ hab (ne_inl_of_mem_supp hC12 haC₁ huC₂)
          (ne_inl_of_mem_supp hC12 haC₁ hwC₂) (ne_inl_of_mem_supp hC12 hbC₁ huC₂)
          (ne_inl_of_mem_supp hC12 hbC₁ hwC₂) huw ha1 hb1 hu1 (he1 ▸ hwe)
      · exact not_four_mem_inc hH.isUniform e₂ hab (ne_inl_of_mem_supp hC12 haC₁ hvC₂)
          (ne_inl_of_mem_supp hC12 haC₁ hwC₂) (ne_inl_of_mem_supp hC12 hbC₁ hvC₂)
          (ne_inl_of_mem_supp hC12 hbC₁ hwC₂) hvw ha2 hb2 hv2 (he2 ▸ hwe)
    · exact (ConnectedComponent.mem_supp_iff _ _).mpr h2
  obtain ⟨t₀, ht₀, htx, htw, _⟩ :=
    exists_third_mem_inc_of_ne hH.isUniform e.2 hxe hwe (fun h ↦ hxw (Subtype.ext h))
  let t : H.verts := ⟨t₀, H.inc_subset_verts e.2 ht₀⟩
  have htC₂ : Sum.inl t ∈ C₂.supp := by
    rcases hCuniv (G'.connectedComponentMk (Sum.inl t)) with hC1 | hC2
    · have heC₁ := mem_comp_of_two_mem_inc hH.isUniform hG' hC12 hCuniv
        (fun h ↦ htx (congrArg Subtype.val h.symm)) hxC₁
        ((ConnectedComponent.mem_supp_iff _ _).mpr hC1) hxe ht₀
      exact (ne_of_mem_supp hC12 heC₁ heC₂ rfl).elim
    · exact (ConnectedComponent.mem_supp_iff _ _).mpr hC2
  exact ⟨e, t, heC₂, htC₂, fun h ↦ hno_cross e heC₂ x hx_ab u (Or.inl rfl) ⟨hxe, h ▸ ht₀⟩,
    fun h ↦ hno_cross e heC₂ x hx_ab v (Or.inr rfl) ⟨hxe, h ▸ ht₀⟩,
    fun h ↦ htw (congrArg Subtype.val h), hxe, hwe, ht₀⟩

private lemma case2_subcase2 {H : MultiHypergraph V E} (hH : IsCovering H 3)
    {G' : SimpleGraph (H.verts ⊕ H.edges)} (hG' : IsEulerIncidenceSubgraph H G')
    (hnt_G' : nonTrivialCompCount G' = 2)
    (hno_dim : ∀ {u : H.verts ⊕ H.edges} {c : H.leviGraph.Walk u u}, ¬IsDiminishingCycle H G' c)
    {C₁ C₂ : G'.ConnectedComponent} (hC12 : C₁ ≠ C₂)
    (hCuniv : ∀ C : G'.ConnectedComponent, C = C₁ ∨ C = C₂)
    {a b : H.verts} (hab : a ≠ b) (haC₁ : Sum.inl a ∈ C₁.supp) (hbC₁ : Sum.inl b ∈ C₁.supp)
    (hE₁_adj : ∀ e : H.edges, Sum.inr e ∈ C₁.supp →
      G'.Adj (Sum.inl a) (Sum.inr e) ∧ G'.Adj (Sum.inl b) (Sum.inr e))
    {u v w z : H.verts} (huv : u ≠ v) (huw : u ≠ w) (huz : u ≠ z)
    (hvw : v ≠ w) (hvz : v ≠ z) (hwz : w ≠ z)
    (huC₂ : Sum.inl u ∈ C₂.supp) (hvC₂ : Sum.inl v ∈ C₂.supp)
    (hwC₂ : Sum.inl w ∈ C₂.supp) (hzC₂ : Sum.inl z ∈ C₂.supp)
    (hU₂_univ : ∀ t : H.verts, Sum.inl t ∈ C₂.supp → t = u ∨ t = v ∨ t = w ∨ t = z)
    {e₁ e₂ e₅ : H.edges} (he12 : e₁ ≠ e₂)
    (he₁C₁ : Sum.inr e₁ ∈ C₁.supp) (he₂C₁ : Sum.inr e₂ ∈ C₁.supp)
    (hE₁_pair : ∀ e : H.edges, Sum.inr e ∈ C₁.supp → e = e₁ ∨ e = e₂)
    (ha1 : a.1 ∈ H.inc e₁.1) (hu1 : u.1 ∈ H.inc e₁.1) (hb1 : b.1 ∈ H.inc e₁.1)
    (ha2 : a.1 ∈ H.inc e₂.1) (hv2 : v.1 ∈ H.inc e₂.1) (hb2 : b.1 ∈ H.inc e₂.1)
    (he₅C₂ : Sum.inr e₅ ∈ C₂.supp)
    (hu5 : u.1 ∈ H.inc e₅.1) (hv5 : v.1 ∈ H.inc e₅.1) (hw5 : w.1 ∈ H.inc e₅.1)
    (hno_cross : ∀ e : H.edges, Sum.inr e ∈ C₂.supp →
      ∀ x : H.verts, (x = a ∨ x = b) → ∀ y : H.verts, (y = u ∨ y = v) →
      ¬(x.1 ∈ H.inc e.1 ∧ y.1 ∈ H.inc e.1)) : False := by
  obtain ⟨e₃, t₃, he₃C₂, ht₃C₂, ht₃u, ht₃v, ht₃w, ha3, hw3, ht₃⟩ :=
    exists_edge_xw_in_C2 hH hG' hC12 hCuniv hab huw hvw haC₁ hbC₁ haC₁ (Or.inl rfl)
      huC₂ hvC₂ hwC₂ hE₁_pair ha1 hb1 hu1 ha2 hb2 hv2 hno_cross
  have hz3 : z.1 ∈ H.inc e₃.1 := by rcases hU₂_univ t₃ ht₃C₂ with rfl | rfl | rfl | rfl <;> tauto
  obtain ⟨e₄, t₄, he₄C₂, ht₄C₂, ht₄u, ht₄v, ht₄w, hb4, hw4, ht₄⟩ :=
    exists_edge_xw_in_C2 hH hG' hC12 hCuniv hab huw hvw haC₁ hbC₁ hbC₁ (Or.inr rfl)
      huC₂ hvC₂ hwC₂ hE₁_pair ha1 hb1 hu1 ha2 hb2 hv2 hno_cross
  have hz4 : z.1 ∈ H.inc e₄.1 := by rcases hU₂_univ t₄ ht₄C₂ with rfl | rfl | rfl | rfl <;> tauto
  have hadj_C2 : ∀ (t : H.verts) (e : H.edges) (xt : H.verts),
      Sum.inl xt ∈ C₁.supp → Sum.inl t ∈ C₂.supp → Sum.inr e ∈ C₂.supp →
      xt.1 ∈ H.inc e.1 → t.1 ∈ H.inc e.1 → G'.Adj (Sum.inl t) (Sum.inr e) :=
    fun t e xt hxt ht he h1 h2 ↦ hG'.adj_inr_of_not_adj hH.isUniform e h1 h2
      (ne_inl_of_mem_supp hC12 hxt ht) (not_adj_of_mem_supp hC12 hxt he)
  have hw3_adj := hadj_C2 w e₃ a haC₁ hwC₂ he₃C₂ ha3 hw3
  have hz3_adj := hadj_C2 z e₃ a haC₁ hzC₂ he₃C₂ ha3 hz3
  have hw4_adj := hadj_C2 w e₄ b hbC₁ hwC₂ he₄C₂ hb4 hw4
  have hz4_adj := hadj_C2 z e₄ b hbC₁ hzC₂ he₄C₂ hb4 hz4
  have he34 : e₃ ≠ e₄ := fun h ↦ not_four_mem_inc hH.isUniform e₃ hab
    (ne_inl_of_mem_supp hC12 haC₁ hwC₂) (ne_inl_of_mem_supp hC12 haC₁ hzC₂)
    (ne_inl_of_mem_supp hC12 hbC₁ hwC₂) (ne_inl_of_mem_supp hC12 hbC₁ hzC₂) hwz
    ha3 (h ▸ hb4) hw3 hz3
  have he35 : e₃ ≠ e₅ := fun h ↦ not_four_mem_inc hH.isUniform e₃
    (ne_inl_of_mem_supp hC12 haC₁ huC₂) (ne_inl_of_mem_supp hC12 haC₁ hwC₂)
    (ne_inl_of_mem_supp hC12 haC₁ hzC₂) huw huz hwz ha3 (h ▸ hu5) hw3 hz3
  have he45 : e₄ ≠ e₅ := fun h ↦ not_four_mem_inc hH.isUniform e₄
    (ne_inl_of_mem_supp hC12 hbC₁ huC₂) (ne_inl_of_mem_supp hC12 hbC₁ hwC₂)
    (ne_inl_of_mem_supp hC12 hbC₁ hzC₂) huw huz hwz hb4 (h ▸ hu5) hw4 hz4
  by_cases hw5_adj : G'.Adj (Sum.inl w) (Sum.inr e₅)
  · by_cases hu5_adj : G'.Adj (Sum.inl u) (Sum.inr e₅)
    · have hv5_not := hG'.not_adj_third_of_adj_adj e₅ huw huv hvw.symm hu5_adj hw5_adj
      exact case2_subcase2_aux hG' hnt_G' hno_dim hC12 hCuniv hab.symm hbC₁ haC₁
        hvw hvz hwz hvC₂ hwC₂ hzC₂ he₂C₁ he₁C₁ he₄C₂ he₃C₂ he₅C₂ he12.symm he34.symm he45 he35
        (fun e he ↦ ⟨(hE₁_adj e he).2, (hE₁_adj e he).1⟩) hb2 hv2 hb4 hw4
        hw4_adj hz4_adj hw3_adj hz3_adj hv5 hw5 (Or.inr ⟨hw5_adj, hv5_not⟩)
    · exact case2_subcase2_aux hG' hnt_G' hno_dim hC12 hCuniv hab haC₁ hbC₁
        huw huz hwz huC₂ hwC₂ hzC₂ he₁C₁ he₂C₁ he₃C₂ he₄C₂ he₅C₂ he12 he34 he35 he45
        hE₁_adj ha1 hu1 ha3 hw3 hw3_adj hz3_adj hw4_adj hz4_adj hu5 hw5
        (Or.inr ⟨hw5_adj, hu5_adj⟩)
  · have hu5_adj := hG'.adj_inr_of_not_adj hH.isUniform e₅ hw5 hu5 huw.symm hw5_adj
    exact case2_subcase2_aux hG' hnt_G' hno_dim hC12 hCuniv hab haC₁ hbC₁
      huw huz hwz huC₂ hwC₂ hzC₂ he₁C₁ he₂C₁ he₃C₂ he₄C₂ he₅C₂ he12 he34 he35 he45
      hE₁_adj ha1 hu1 ha3 hw3 hw3_adj hz3_adj hw4_adj hz4_adj hu5 hw5 (Or.inl ⟨hu5_adj, hw5_adj⟩)

private lemma case2_contradiction {H : MultiHypergraph V E} (hH : IsCovering H 3)
    {G' : SimpleGraph (H.verts ⊕ H.edges)} (hG' : IsEulerIncidenceSubgraph H G')
    (hnt_G' : nonTrivialCompCount G' = 2)
    (hcomp_nt : ∀ C : G'.ConnectedComponent, C.supp.Nontrivial)
    (hdeg_v : ∀ v : H.verts, 2 ≤ (G'.neighborSet (Sum.inl v)).ncard)
    (hno_dim : ∀ {u : H.verts ⊕ H.edges} {c : H.leviGraph.Walk u u}, ¬IsDiminishingCycle H G' c)
    {C₁ C₂ : G'.ConnectedComponent} (hC12 : C₁ ≠ C₂)
    (hCuniv : ∀ C : G'.ConnectedComponent, C = C₁ ∨ C = C₂)
    (hc1 : ({v : H.verts | Sum.inl v ∈ C₁.supp} : Set H.verts).ncard = 2)
    (hn6 : #H.verts ≤ 6) : False := by
  classical
  let U₁ := Finset.univ.filter fun v : H.verts ↦ Sum.inl v ∈ C₁.supp
  let U₂ := Finset.univ.filter fun v : H.verts ↦ Sum.inl v ∈ C₂.supp
  have hdisj : Disjoint U₁ U₂ := Finset.disjoint_left.mpr fun v h1 h2 ↦
    ne_inl_of_mem_supp hC12 (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2 rfl
  have hunion : U₁ ∪ U₂ = Finset.univ := by
    ext v; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      ConnectedComponent.mem_supp_iff, iff_true, U₁, U₂]
    exact hCuniv (G'.connectedComponentMk (Sum.inl v))
  have hc1F : #U₁ = 2 := by rw [← Set.ncard_coe_finset]; convert hc1 using 2; ext v; simp [U₁]
  have hc2_lb : 2 ≤ #U₂ := by
    have h2 := two_le_ncard_inl_of_comp hG' (hcomp_nt C₂)
    rwa [show ({v : H.verts | Sum.inl v ∈ C₂.supp} : Set H.verts).ncard = #U₂ from by
      rw [← Set.ncard_coe_finset]; congr 1; ext v; simp [U₂]] at h2
  have hc2_ub : #U₂ ≤ 4 := by
    have hsum : #U₁ + #U₂ = #H.verts := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_coe]
    omega
  obtain ⟨a, b, hab, hU₁_eq⟩ := Finset.card_eq_two.mp hc1F
  have haC₁ := (Finset.mem_filter.mp (hU₁_eq ▸ Finset.mem_insert_self a {b})).2
  have hbC₁ := (Finset.mem_filter.mp
    (hU₁_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b))).2
  have hU₁_sub : ∀ v : H.verts, Sum.inl v ∈ C₁.supp → v = a ∨ v = b := fun v hv ↦ by
    simpa only [Finset.mem_insert, Finset.mem_singleton] using
      (hU₁_eq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩ : v ∈ ({a, b} : Finset H.verts))
  have hE₁_adj : ∀ e : H.edges, Sum.inr e ∈ C₁.supp →
      G'.Adj (Sum.inl a) (Sum.inr e) ∧ G'.Adj (Sum.inl b) (Sum.inr e) := fun e heC₁ ↦ by
    obtain ⟨w₁, w₂, hw12, hw₁, hw₂, _⟩ := hG'.exists_two_adj_inr e
    rcases hU₁_sub w₁ (mem_supp_of_adj_inl heC₁ hw₁) with rfl | rfl <;>
      rcases hU₁_sub w₂ (mem_supp_of_adj_inl heC₁ hw₂) with rfl | rfl
    exacts [(hw12 rfl).elim, ⟨hw₁, hw₂⟩, ⟨hw₂, hw₁⟩, (hw12 rfl).elim]
  have hG_le := (isEulerIncidenceSubgraph_iff.mp hG').1
  let E₁ := Finset.univ.filter fun e : H.edges ↦ Sum.inr e ∈ C₁.supp
  have hE₁_card : #E₁ = (G'.neighborSet (Sum.inl a)).ncard := by
    have himg : G'.neighborSet (Sum.inl a) = Sum.inr '' (E₁ : Set H.edges) := by
      ext x; rcases x with v | e
      · simp only [SimpleGraph.mem_neighborSet, Set.mem_image, Finset.mem_coe, reduceCtorEq,
          and_false, exists_false, iff_false]
        exact fun h ↦ H.not_leviGraph_adj_inl_inl a v (hG_le h)
      · simp only [SimpleGraph.mem_neighborSet, Set.mem_image, Finset.mem_coe, Finset.mem_filter,
          Finset.mem_univ, true_and, Sum.inr.injEq, exists_eq_right, E₁]
        exact ⟨mem_supp_of_adj_inr haC₁, fun h ↦ (hE₁_adj e h).1⟩
    rw [himg, Set.ncard_image_of_injective _ Sum.inr_injective, Set.ncard_coe_finset]
  have hE₁_even : Even #E₁ := hE₁_card ▸ hG'.even_ncard_neighborSet (Sum.inl a)
  have hE₁_ge2 : 2 ≤ #E₁ := hE₁_card ▸ hdeg_v a
  have hthird : ∀ e : H.edges, Sum.inr e ∈ C₁.supp → ∃ x ∈ U₂, x.1 ∈ H.inc e.1 := fun e heC₁ ↦ by
    obtain ⟨x₀, hx₀, hxa, hxb, _⟩ := exists_third_mem_inc_of_ne hH.isUniform e.2
      ((H.leviGraph_adj_inl_inr a e).mp (hG_le (hE₁_adj e heC₁).1))
      ((H.leviGraph_adj_inl_inr b e).mp (hG_le (hE₁_adj e heC₁).2)) (fun h ↦ hab (Subtype.ext h))
    let x : H.verts := ⟨x₀, H.inc_subset_verts e.2 hx₀⟩
    have hxC₂ : Sum.inl x ∈ C₂.supp := by
      rcases hCuniv (G'.connectedComponentMk (Sum.inl x)) with h1 | h2
      · rcases hU₁_sub x ((ConnectedComponent.mem_supp_iff _ _).mpr h1) with rfl | rfl
        exacts [(hxa rfl).elim, (hxb rfl).elim]
      · exact (ConnectedComponent.mem_supp_iff _ _).mpr h2
    exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxC₂⟩, hx₀⟩
  have hE₁_inj : ∀ e e' : H.edges, Sum.inr e ∈ C₁.supp → Sum.inr e' ∈ C₁.supp →
      ∀ x : H.verts, Sum.inl x ∈ C₂.supp → x.1 ∈ H.inc e.1 → x.1 ∈ H.inc e'.1 → e = e' :=
    fun e e' heC₁ he'C₁ x hxC₂ hxe hxe' ↦ by
      by_contra hee'
      refine dim_fourCycle_in_C1 hH.isUniform hG' hnt_G' hno_dim hC12 hCuniv haC₁ hxC₂ hee'
        ((H.leviGraph_adj_inl_inr a e).mp (hG_le (hE₁_adj e heC₁).1)) hxe
        ((H.leviGraph_adj_inl_inr a e').mp (hG_le (hE₁_adj e' he'C₁).1)) hxe'
        heC₁ he'C₁ fun c hc_edge ↦ ?_
      have hxb := (ne_inl_of_mem_supp hC12 hbC₁ hxC₂).symm
      have hto_b : ∀ q, ∀ hq : q ∈ C₁.supp \ {Sum.inl a},
          ((G'.deleteEdges c.edgeSet).induce (C₁.supp \ {Sum.inl a})).Reachable ⟨q, hq⟩
            ⟨Sum.inl b, hbC₁, fun h ↦ hab (Sum.inl.inj h).symm⟩ := fun q ⟨hq1, hq2⟩ ↦ by
        rcases q with v | f
        · rcases hU₁_sub v hq1 with rfl | rfl; exacts [(hq2 rfl).elim, .rfl]
        · refine SimpleGraph.Adj.reachable (SimpleGraph.deleteEdges_adj.mpr
            ⟨(hE₁_adj f hq1).2, fun hmem ↦ ?_⟩).symm
          have hor : Sum.inl b ∈ s(Sum.inl b, Sum.inr f) := Sym2.mem_mk_left _ _
          rcases (hc_edge _).mp hmem with h | h | h | h <;> rw [h] at hor <;>
            simp [hab.symm, hxb.symm] at hor
      have : Nonempty ↥(C₁.supp \ {Sum.inl a}) :=
        ⟨⟨Sum.inl b, hbC₁, fun h ↦ hab (Sum.inl.inj h).symm⟩⟩
      exact nonTrivialCompCount_induce_le_one_of_connected_sdiff haC₁
        ⟨fun p q ↦ (hto_b p.1 p.2).trans (hto_b q.1 q.2).symm⟩
  choose φ hφ using show ∀ e : H.edges, ∃ x : H.verts, Sum.inr e ∈ C₁.supp →
      x ∈ U₂ ∧ x.1 ∈ H.inc e.1 from fun e ↦ if he : Sum.inr e ∈ C₁.supp then
    let ⟨x, hxU, hxe⟩ := hthird e he; ⟨x, fun _ ↦ ⟨hxU, hxe⟩⟩ else ⟨a, fun h ↦ (he h).elim⟩
  have hφ_inj : Set.InjOn φ E₁ := fun e₁ he₁ e₂ he₂ heq ↦
    hE₁_inj e₁ e₂ (Finset.mem_filter.mp he₁).2 (Finset.mem_filter.mp he₂).2 (φ e₁)
      (Finset.mem_filter.mp (hφ e₁ (Finset.mem_filter.mp he₁).2).1).2
      (hφ e₁ (Finset.mem_filter.mp he₁).2).2 (heq ▸ (hφ e₂ (Finset.mem_filter.mp he₂).2).2)
  have hE₁_le_U₂ : #E₁ ≤ #U₂ := Finset.card_le_card_of_injOn φ
    (fun e he ↦ (hφ e (Finset.mem_filter.mp he).2).1) hφ_inj
  obtain ⟨e₁, he₁E, e₂, he₂E, he12⟩ := Finset.one_lt_card.mp (by omega : 1 < #E₁)
  have he₁C₁ := (Finset.mem_filter.mp he₁E).2; have he₂C₁ := (Finset.mem_filter.mp he₂E).2
  let u := φ e₁; let v := φ e₂
  have huU₂ := (hφ e₁ he₁C₁).1; have hvU₂ := (hφ e₂ he₂C₁).1
  have huC₂ := (Finset.mem_filter.mp huU₂).2; have hvC₂ := (Finset.mem_filter.mp hvU₂).2
  have huv : u ≠ v := fun h ↦ he12 (hφ_inj he₁E he₂E h)
  have hinc_of : ∀ {w : H.verts} {e : H.edges},
      G'.Adj (Sum.inl w) (Sum.inr e) → w.1 ∈ H.inc e.1 :=
    fun h ↦ (H.leviGraph_adj_inl_inr _ _).mp (hG_le h)
  have ha1 := hinc_of (hE₁_adj e₁ he₁C₁).1; have hb1 := hinc_of (hE₁_adj e₁ he₁C₁).2
  have ha2 := hinc_of (hE₁_adj e₂ he₂C₁).1; have hb2 := hinc_of (hE₁_adj e₂ he₂C₁).2
  have hu1 := (hφ e₁ he₁C₁).2; have hv2 := (hφ e₂ he₂C₁).2
  have hno_cross : ∀ e : H.edges, Sum.inr e ∈ C₂.supp →
      ∀ x : H.verts, (x = a ∨ x = b) → ∀ y : H.verts, (y = u ∨ y = v) →
      ¬(x.1 ∈ H.inc e.1 ∧ y.1 ∈ H.inc e.1) := fun e heC₂ x hx y hy ⟨hxe, hye⟩ ↦ by
    have hxC₁ : Sum.inl x ∈ C₁.supp := by rcases hx with rfl | rfl <;> assumption
    have hyC₂ : Sum.inl y ∈ C₂.supp := by rcases hy with rfl | rfl <;> assumption
    rcases hy with rfl | rfl
    · exact contradiction_of_distinct_comp_fourCycle hH.isUniform hG' hno_dim
        (not_reachable_of_mem_supp hC12 hxC₁ hyC₂) (ne_inr_of_mem_supp hC12 he₁C₁ heC₂)
        (by rcases hx with rfl | rfl <;> assumption) hu1 hxe hye
        (not_reachable_of_mem_supp hC12 he₁C₁ heC₂)
    · exact contradiction_of_distinct_comp_fourCycle hH.isUniform hG' hno_dim
        (not_reachable_of_mem_supp hC12 hxC₁ hyC₂) (ne_inr_of_mem_supp hC12 he₂C₁ heC₂)
        (by rcases hx with rfl | rfl <;> assumption) hv2 hxe hye
        (not_reachable_of_mem_supp hC12 he₂C₁ heC₂)
  obtain ⟨e₅_val, he₅, hu5, hv5⟩ := hH.exists_edge_pair u.2 v.2 (fun h ↦ huv (Subtype.ext h))
  let e₅ : H.edges := ⟨e₅_val, he₅⟩
  have he₅C₂ : Sum.inr e₅ ∈ C₂.supp := by
    rcases hCuniv (G'.connectedComponentMk (Sum.inr e₅)) with h1 | h2
    · have he₅C₁ := (ConnectedComponent.mem_supp_iff _ _).mpr h1
      exact (not_four_mem_inc hH.isUniform e₅ hab (ne_inl_of_mem_supp hC12 haC₁ huC₂)
        (ne_inl_of_mem_supp hC12 haC₁ hvC₂) (ne_inl_of_mem_supp hC12 hbC₁ huC₂)
        (ne_inl_of_mem_supp hC12 hbC₁ hvC₂) huv
        (hinc_of (hE₁_adj e₅ he₅C₁).1) (hinc_of (hE₁_adj e₅ he₅C₁).2) hu5 hv5).elim
    · exact (ConnectedComponent.mem_supp_iff _ _).mpr h2
  obtain ⟨w₀, hw₀, hwu_raw, hwv_raw, _⟩ :=
    exists_third_mem_inc_of_ne hH.isUniform e₅.2 hu5 hv5 (fun h ↦ huv (Subtype.ext h))
  let w : H.verts := ⟨w₀, H.inc_subset_verts e₅.2 hw₀⟩
  have huw : u ≠ w := fun h ↦ hwu_raw (congrArg Subtype.val h).symm
  have hvw : v ≠ w := fun h ↦ hwv_raw (congrArg Subtype.val h).symm
  have hwC₂ : Sum.inl w ∈ C₂.supp := by
    rcases hCuniv (G'.connectedComponentMk (Sum.inl w)) with h1 | h2
    · exact (hno_cross e₅ he₅C₂ w (hU₁_sub w ((ConnectedComponent.mem_supp_iff _ _).mpr h1))
        u (Or.inl rfl) ⟨hw₀, hu5⟩).elim
    · exact (ConnectedComponent.mem_supp_iff _ _).mpr h2
  have hwU₂ : w ∈ U₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwC₂⟩
  have mk_E₁_pair : #E₁ = 2 → ∀ e : H.edges, Sum.inr e ∈ C₁.supp → e = e₁ ∨ e = e₂ :=
    fun hE2 e he ↦ by
      have heq : ({e₁, e₂} : Finset H.edges) = E₁ := Finset.eq_of_subset_of_card_le
        (fun f hf ↦ (Finset.mem_insert.mp hf).elim (· ▸ he₁E)
          (fun h ↦ Finset.mem_singleton.mp h ▸ he₂E))
        (by rw [Finset.card_pair he12, hE2])
      simpa only [Finset.mem_insert, Finset.mem_singleton] using
        (heq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩ : e ∈ ({e₁, e₂} : Finset H.edges))
  have hsub_uvw : ({u, v, w} : Finset H.verts) ⊆ U₂ := fun t ht ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl; exacts [huU₂, hvU₂, hwU₂]
  have hcard_uvw : #({u, v, w} : Finset H.verts) = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [huv, huw]), Finset.card_pair hvw]
  rcases (show #U₂ = 2 ∨ #U₂ = 3 ∨ #U₂ = 4 by omega) with hm2 | hm3 | hm4
  · have hle := Finset.card_le_card hsub_uvw; rw [hcard_uvw, hm2] at hle; omega
  · have hE₁_eq2 : #E₁ = 2 := by obtain ⟨k, hk⟩ := hE₁_even; omega
    have hU₂_eq : ({u, v, w} : Finset H.verts) = U₂ :=
      Finset.eq_of_subset_of_card_le hsub_uvw (by rw [hcard_uvw, hm3])
    obtain ⟨_, t, _, htC₂, htu, htv, htw, _⟩ := exists_edge_xw_in_C2 hH hG' hC12 hCuniv hab
      huw hvw haC₁ hbC₁ haC₁ (Or.inl rfl) huC₂ hvC₂ hwC₂ (mk_E₁_pair hE₁_eq2)
      ha1 hb1 hu1 ha2 hb2 hv2 hno_cross
    have ht_mem : t ∈ ({u, v, w} : Finset H.verts) :=
      hU₂_eq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, htC₂⟩
    simp [htu, htv, htw] at ht_mem
  · obtain ⟨z, hz_eq⟩ := Finset.card_eq_one.mp (show #(((U₂.erase u).erase v).erase w) = 1 by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hvw.symm, Finset.mem_erase.mpr
          ⟨huw.symm, hwU₂⟩⟩),
        Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huv.symm, hvU₂⟩),
        Finset.card_erase_of_mem huU₂, hm4])
    have hz_mem : z ∈ ((U₂.erase u).erase v).erase w := hz_eq ▸ Finset.mem_singleton_self z
    simp only [Finset.mem_erase] at hz_mem
    rcases hz_mem with ⟨hwz', hvz', huz', hzU₂⟩
    have hwz := hwz'.symm; have hvz := hvz'.symm; have huz := huz'.symm
    have hzC₂ : Sum.inl z ∈ C₂.supp := (Finset.mem_filter.mp hzU₂).2
    have hU₂_eq : ({u, v, w, z} : Finset H.verts) = U₂ := Finset.eq_of_subset_of_card_le
      (fun t ht ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl | rfl | rfl; exacts [huU₂, hvU₂, hwU₂, hzU₂])
      (by rw [Finset.card_insert_of_notMem (by simp [huv, huw, huz]),
        Finset.card_insert_of_notMem (by simp [hvw, hvz]), Finset.card_pair hwz, hm4])
    have hU₂_univ : ∀ t : H.verts, Sum.inl t ∈ C₂.supp → t = u ∨ t = v ∨ t = w ∨ t = z :=
      fun t ht ↦ by simpa only [Finset.mem_insert, Finset.mem_singleton] using
        (hU₂_eq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩ :
          t ∈ ({u, v, w, z} : Finset H.verts))
    rcases (show #E₁ = 2 ∨ #E₁ = 4 by obtain ⟨k, hk⟩ := hE₁_even; omega) with hE2 | hE4
    · exact case2_subcase2 hH hG' hnt_G' hno_dim hC12 hCuniv hab haC₁ hbC₁ hE₁_adj
        huv huw huz hvw hvz hwz huC₂ hvC₂ hwC₂ hzC₂ hU₂_univ he12 he₁C₁ he₂C₁
        (mk_E₁_pair hE2) ha1 hu1 hb1 ha2 hv2 hb2 he₅C₂ hu5 hv5 hw₀ hno_cross
    · have hsurj : E₁.image φ = U₂ := Finset.eq_of_subset_of_card_le
        (Finset.image_subset_iff.mpr fun e he ↦ (hφ e (Finset.mem_filter.mp he).2).1)
        (by rw [Finset.card_image_of_injOn hφ_inj, hE4, hm4])
      obtain ⟨e₃, he₃E, he₃φ⟩ := Finset.mem_image.mp (hsurj ▸ hwU₂)
      have he₃C₁ := (Finset.mem_filter.mp he₃E).2
      exact case2_subcase4 hH hG' hnt_G' hno_dim hC12 hCuniv hab haC₁ hbC₁ hU₁_sub hE₁_adj
        huv huw hvw huC₂ hvC₂ hwC₂ he₁C₁ he₂C₁ he₃C₁ he12
        (fun h ↦ huw ((congrArg φ h).trans he₃φ)) (fun h ↦ hvw ((congrArg φ h).trans he₃φ))
        hu1 hv2 (he₃φ ▸ (hφ e₃ he₃C₁).2) ha1 ha2 (hinc_of (hE₁_adj e₃ he₃C₁).1)
        he₅C₂ hu5 hv5 hw₀

end CaseTwo

section MainTheorem

/-- Every covering `3`-hypergraph on `3 ≤ n ≤ 6` vertices with at least `2` edges is eulerian. -/
theorem covering3_isEulerian_of_card_verts_le_six {V E : Type*} {H : MultiHypergraph V E}
    (hH : IsCovering H 3) (hv3 : 3 ≤ #H.verts) (hv6 : #H.verts ≤ 6) (hE : 2 ≤ #H.edges) :
    IsEulerian H := by
  classical
  by_cases hn3 : #H.verts = 3
  · exact isEulerian_of_card_verts_eq_three hH hn3 hE
  · by_contra hnot
    obtain ⟨v₀_val, hv₀⟩ := hH.verts_nonempty
    obtain ⟨F, hF_min, _⟩ := exists_min_degree_minimumEulerFamily
      (covering3_isQuasiEulerian hH hE) hH.edges_nonempty ⟨v₀_val, hv₀⟩
    let G' := correspondingGraph H F; have hG' := isEulerIncidenceSubgraph_correspondingGraph F
    have hnt_G' : nonTrivialCompCount G' = 2 := by
      rw [nonTrivialCompCount_correspondingGraph F, eulerFamily_size_eq_two hH hnot F]
    have hcomp_nt := eulerFamily_comp_nontrivial hH hnot F
    have hdeg_v := eulerFamily_two_le_ncard_neighborSet_inl hH hnot F
    have hno_dim : ∀ {u : H.verts ⊕ H.edges} {c : H.leviGraph.Walk u u},
        ¬IsDiminishingCycle H G' c :=
      fun {_ _} ↦ not_isDiminishingCycle_of_isMinimumEulerFamily hH hnot F hF_min
    have : Fintype G'.ConnectedComponent := Fintype.ofFinite _
    have hcard2 : #(Finset.univ : Finset G'.ConnectedComponent) = 2 := by
      rw [Finset.card_univ, ← Nat.card_eq_fintype_card]
      exact eulerFamily_ncard_connectedComponent_eq_two hH hnot F
    obtain ⟨C₁, C₂, hC12, hCuniv⟩ := Finset.card_eq_two.mp hcard2
    have hCuniv' : ∀ C : G'.ConnectedComponent, C = C₁ ∨ C = C₂ := fun C ↦ by
      simpa only [Finset.mem_insert, Finset.mem_singleton] using
        (hCuniv ▸ Finset.mem_univ C : C ∈ ({C₁, C₂} : Finset G'.ConnectedComponent))
    let U₁ := Finset.univ.filter fun v : H.verts ↦ Sum.inl v ∈ C₁.supp
    let U₂ := Finset.univ.filter fun v : H.verts ↦ Sum.inl v ∈ C₂.supp
    have hdisj : Disjoint U₁ U₂ := Finset.disjoint_left.mpr fun v h1 h2 ↦
      ne_inl_of_mem_supp hC12 (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2 rfl
    have hunion : U₁ ∪ U₂ = Finset.univ := by
      ext v; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        ConnectedComponent.mem_supp_iff, iff_true, U₁, U₂]
      exact hCuniv' (G'.connectedComponentMk (Sum.inl v))
    have hc1_eq : ({v : H.verts | Sum.inl v ∈ C₁.supp} : Set H.verts).ncard = #U₁ := by
      rw [← Set.ncard_coe_finset]; congr 1; ext v; simp [U₁]
    have hc2_eq : ({v : H.verts | Sum.inl v ∈ C₂.supp} : Set H.verts).ncard = #U₂ := by
      rw [← Set.ncard_coe_finset]; congr 1; ext v; simp [U₂]
    have h1_ge2 : 2 ≤ #U₁ := hc1_eq ▸ two_le_ncard_inl_of_comp hG' (hcomp_nt C₁)
    have h2_ge2 : 2 ≤ #U₂ := hc2_eq ▸ two_le_ncard_inl_of_comp hG' (hcomp_nt C₂)
    have hsum : #U₁ + #U₂ = #H.verts := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_coe]
    rcases (show (#U₁ = 3 ∧ #U₂ = 3) ∨ #U₁ = 2 ∨ #U₂ = 2 by omega) with ⟨h1, h2⟩ | h1 | h2
    · exact case1_contradiction hH hG' hnt_G' hcomp_nt hdeg_v hno_dim hC12 hCuniv'
        (hc1_eq.trans h1) (hc2_eq.trans h2)
    · exact case2_contradiction hH hG' hnt_G' hcomp_nt hdeg_v hno_dim hC12 hCuniv'
        (hc1_eq.trans h1) hv6
    · exact case2_contradiction hH hG' hnt_G' hcomp_nt hdeg_v hno_dim hC12.symm
        (fun C ↦ (hCuniv' C).symm) (hc2_eq.trans h2) hv6

end MainTheorem

end Papers.arxiv_2101_04561
