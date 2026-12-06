module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Debarun Ghosh, Ervin Győri, Addisu Paulos,
   Chuanqi Xiao, "Planar Tur\'an Number of Double Stars", arXiv:2110.10515,
   https://arxiv.org/abs/2110.10515. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.PlanarExtremal.Outerplanar
public import PaperLib.Combinatorics.PlanarExtremal.PlanarTuran
public import PaperLib.Combinatorics.Ramsey.DoubleStar
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum

import PaperLib.Combinatorics.GraphMinor.GridForcing.MinorPacking
import PaperLib.Combinatorics.StructuralDecomposition.EulerFormula
import PaperLib.Topology.JordanCurve.PlanarGraph.Kuratowski
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Nat.Cast.Order.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Shared Definitions and Combinatorial Lemmas for `arXiv:2110.10515`

Formalizes the paper's notation (`outerEdgeCount`, `innerEdgeCount`, `cutEdgeCount`) and
shared combinatorial, planar Euler, outerplanar neighborhood, forest-isolation, Cauchy–Schwarz,
and $K_{3,3}$-minor bridge lemmas on canonical `SimpleGraph`, `SimpleGraph.doubleStar`,
`SimpleGraph.IsTopologicallyPlanar`, `SimpleGraph.IsOuterplanar`, and
`SimpleGraph.planarExtremalNumber` carriers.

## Main declarations

* `Papers.«arxiv-2110.10515».outerEdgeCount`, `Papers.«arxiv-2110.10515».innerEdgeCount`,
  `Papers.«arxiv-2110.10515».cutEdgeCount`: paper edge-count definitions and partition identities.
* `Papers.«arxiv-2110.10515».free_induce`, `Papers.«arxiv-2110.10515».doubleStar_free_comm`,
  `Papers.«arxiv-2110.10515».card_commonNeighbors_ge_of_doubleStar_free`: hereditary freeness
  and triangle-count lower bounds from `doubleStar a b`-freeness.
* `Papers.«arxiv-2110.10515».isAcyclic_induce_commonNeighbors`,
  `Papers.«arxiv-2110.10515».card_edgeFinset_induce_add_outer_le_of_isAcyclic`,
  `Papers.«arxiv-2110.10515».card_inter_neighborFinset_le_two_of_isTopologicallyPlanar`:
  outerplanar neighborhood acyclicity, forest-isolation bounds, and $K_{2,3}$-free bounds.
* `Papers.«arxiv-2110.10515».cauchy_schwarz_edge_bound`: degree-sum Cauchy–Schwarz edge bound
  `4 * E ≤ M * n` when `G.degree u + G.degree v ≤ M` on every edge.
* `Papers.«arxiv-2110.10515».card_common_adj_component_le_two`: $K_{3,3}$-minor cut bound for
  planar components attached to two common vertices' neighborhood.

## Source correspondence

Corresponds to `main.tex` (`\section{Introduction}`,
lines 102–167).

## Formalization notes

None in this foundational definitions module.
-/

@[expose] public section

namespace Papers.arxiv_2110_10515

open SimpleGraph Finset

section BasicDefs

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Number of outer edges from vertex `v` in `H` to `V \ H` (the complement `G - H`). -/
def outerEdgeCount (G : SimpleGraph V) [DecidableRel G.Adj] (H : Finset V) (v : V) : ℕ :=
  (G.neighborFinset v \ H).card

/-- Definitional expansion of `outerEdgeCount`. -/
theorem outerEdgeCount_def (G : SimpleGraph V) [DecidableRel G.Adj] (H : Finset V) (v : V) :
    outerEdgeCount G H v = (G.neighborFinset v \ H).card := rfl

/-- Number of inner edges from vertex `v` to `H`. -/
def innerEdgeCount (G : SimpleGraph V) [DecidableRel G.Adj] (H : Finset V) (v : V) : ℕ :=
  (G.neighborFinset v ∩ H).card

/-- Definitional expansion of `innerEdgeCount`. -/
theorem innerEdgeCount_def (G : SimpleGraph V) [DecidableRel G.Adj] (H : Finset V) (v : V) :
    innerEdgeCount G H v = (G.neighborFinset v ∩ H).card := rfl

/-- Directed incidence sum `∑ u ∈ A, |N(u) ∩ B|`, equal to `e(A, B)` when `A` and `B` are
disjoint. -/
def cutEdgeCount (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) : ℕ :=
  ∑ u ∈ A, (G.neighborFinset u ∩ B).card

/-- Definitional expansion of `cutEdgeCount`. -/
theorem cutEdgeCount_def (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) :
    cutEdgeCount G A B = ∑ u ∈ A, (G.neighborFinset u ∩ B).card := rfl

@[simp]
theorem outerEdgeCount_add_innerEdgeCount (G : SimpleGraph V) [DecidableRel G.Adj]
    (H : Finset V) (v : V) :
    outerEdgeCount G H v + innerEdgeCount G H v = G.degree v := by
  rw [outerEdgeCount_def, innerEdgeCount_def, Finset.card_sdiff_add_card_inter,
    G.card_neighborFinset_eq_degree]

theorem outerEdgeCount_le (G : SimpleGraph V) [DecidableRel G.Adj] (H : Finset V) (v : V) :
    outerEdgeCount G H v ≤ G.degree v := by
  have h := outerEdgeCount_add_innerEdgeCount G H v
  omega

theorem innerEdgeCount_le (G : SimpleGraph V) [DecidableRel G.Adj] (H : Finset V) (v : V) :
    innerEdgeCount G H v ≤ G.degree v := by
  have h := outerEdgeCount_add_innerEdgeCount G H v
  omega

theorem outerEdgeCount_eq_degree_sub_inner (G : SimpleGraph V) [DecidableRel G.Adj]
    (H : Finset V) (v : V) :
    outerEdgeCount G H v = G.degree v - innerEdgeCount G H v := by
  have h := outerEdgeCount_add_innerEdgeCount G H v
  omega

theorem cutEdgeCount_comm (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) :
    cutEdgeCount G A B = cutEdgeCount G B A := by
  classical
  have hfilter : ∀ (X Y : Finset V),
      (∑ u ∈ X, (G.neighborFinset u ∩ Y).card) =
        ((X ×ˢ Y).filter fun p ↦ G.Adj p.1 p.2).card := by
    intro X Y
    have h1 : ∀ u ∈ X, (G.neighborFinset u ∩ Y).card = (Y.filter (G.Adj u ·)).card := by
      intro u _
      congr 1
      ext v
      simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_filter, and_comm]
    rw [Finset.sum_congr rfl h1, Finset.card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.card_filter]
  rw [cutEdgeCount_def, cutEdgeCount_def, hfilter A B, hfilter B A]
  refine Finset.card_bij (fun p _ ↦ (p.2, p.1)) ?_ ?_ ?_
  · rintro ⟨u, v⟩ hp
    simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
    exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2.symm⟩
  · rintro ⟨u₁, v₁⟩ _ ⟨u₂, v₂⟩ _ h
    exact Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1
  · rintro ⟨v, u⟩ hq
    simp only [Finset.mem_filter, Finset.mem_product] at hq
    exact ⟨(u, v),
      by simp only [Finset.mem_filter, Finset.mem_product, hq.1.2, hq.1.1, hq.2.symm, and_self],
      rfl⟩

theorem cutEdgeCount_eq_sum_outerEdgeCount (G : SimpleGraph V) [DecidableRel G.Adj]
    (H : Finset V) :
    cutEdgeCount G H Hᶜ = ∑ v ∈ H, outerEdgeCount G H v := by
  rw [cutEdgeCount_def]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [outerEdgeCount_def, sdiff_eq_inter_compl]

theorem cutEdgeCount_union_left (G : SimpleGraph V) [DecidableRel G.Adj]
    {A B C : Finset V} (hdisj : Disjoint A B) :
    cutEdgeCount G (A ∪ B) C = cutEdgeCount G A C + cutEdgeCount G B C := by
  simp only [cutEdgeCount_def, Finset.sum_union hdisj]

theorem cutEdgeCount_union_right (G : SimpleGraph V) [DecidableRel G.Adj]
    {A B C : Finset V} (hdisj : Disjoint B C) :
    cutEdgeCount G A (B ∪ C) = cutEdgeCount G A B + cutEdgeCount G A C := by
  rw [cutEdgeCount_comm, cutEdgeCount_union_left G hdisj, cutEdgeCount_comm,
    cutEdgeCount_comm G A C]

theorem outerEdgeCount_le_card_compl (G : SimpleGraph V) [DecidableRel G.Adj]
    (H : Finset V) (v : V) :
    outerEdgeCount G H v ≤ (Hᶜ : Finset V).card := by
  rw [outerEdgeCount_def, sdiff_eq_inter_compl]
  exact Finset.card_le_card Finset.inter_subset_right

end BasicDefs

section EdgePartitions

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma degree_induce_eq_card_inter (G : SimpleGraph V) [DecidableRel G.Adj]
    (A : Finset V) (v : ↥(A : Set V)) :
    (G.induce (A : Set V)).degree v = (G.neighborFinset v.1 ∩ A).card := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun w _ ↦ w.1) ?_ ?_ ?_
  · rintro ⟨w, hw⟩ hmem
    rw [SimpleGraph.mem_neighborFinset, SimpleGraph.induce_adj] at hmem
    exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr hmem, hw⟩
  · rintro ⟨w₁, _⟩ _ ⟨w₂, _⟩ _ h
    exact Subtype.ext h
  · intro w hw
    rcases Finset.mem_inter.mp hw with ⟨hvw, hwA⟩
    exact ⟨⟨w, hwA⟩, (SimpleGraph.mem_neighborFinset _ _ _).mpr
      ((G.mem_neighborFinset _ _).mp hvw), rfl⟩

/-- Exact edge-count partition across `A` and `Aᶜ`: every edge of `G` has both endpoints in `A`,
both endpoints in `Aᶜ`, or one endpoint in `A` and one in `Aᶜ`. -/
theorem card_edgeFinset_eq_induce_add_compl (G : SimpleGraph V) [DecidableRel G.Adj]
    (A : Finset V) :
    G.edgeFinset.card =
      (G.induce (A : Set V)).edgeFinset.card +
        (G.induce ((Aᶜ : Finset V) : Set V)).edgeFinset.card +
        cutEdgeCount G A Aᶜ := by
  have hG := G.sum_degrees_eq_twice_card_edges
  have hA := (G.induce (A : Set V)).sum_degrees_eq_twice_card_edges
  have hAc := (G.induce ((Aᶜ : Finset V) : Set V)).sum_degrees_eq_twice_card_edges
  have hsumA : (∑ v : ↥(A : Set V), (G.induce (A : Set V)).degree v) =
      ∑ v ∈ A, (G.neighborFinset v ∩ A).card := by
    have h1 : (∑ v : ↥(A : Set V), (G.induce (A : Set V)).degree v) =
        ∑ v : ↥(A : Set V), (G.neighborFinset v.1 ∩ A).card :=
      Finset.sum_congr rfl fun v _ ↦ degree_induce_eq_card_inter G A v
    rw [h1]
    exact Finset.sum_coe_sort A fun v ↦ (G.neighborFinset v ∩ A).card
  have hsumAc : (∑ v : ↥((Aᶜ : Finset V) : Set V),
        (G.induce ((Aᶜ : Finset V) : Set V)).degree v) =
      ∑ v ∈ Aᶜ, (G.neighborFinset v ∩ Aᶜ).card := by
    have h1 : (∑ v : ↥((Aᶜ : Finset V) : Set V),
          (G.induce ((Aᶜ : Finset V) : Set V)).degree v) =
        ∑ v : ↥((Aᶜ : Finset V) : Set V), (G.neighborFinset v.1 ∩ Aᶜ).card :=
      Finset.sum_congr rfl fun v _ ↦ degree_induce_eq_card_inter G Aᶜ v
    rw [h1]
    exact Finset.sum_coe_sort Aᶜ fun v ↦ (G.neighborFinset v ∩ Aᶜ).card
  have hdeg_split : ∀ v : V,
      G.degree v = (G.neighborFinset v ∩ A).card + (G.neighborFinset v ∩ Aᶜ).card := by
    intro v
    rw [← G.card_neighborFinset_eq_degree, ← Finset.sdiff_eq_inter_compl]
    exact (Finset.card_inter_add_card_sdiff (G.neighborFinset v) A).symm
  have hsplit : (∑ v : V, G.degree v) =
      (∑ v ∈ A, (G.neighborFinset v ∩ A).card) +
        (∑ v ∈ A, (G.neighborFinset v ∩ Aᶜ).card) +
        ((∑ v ∈ Aᶜ, (G.neighborFinset v ∩ A).card) +
          (∑ v ∈ Aᶜ, (G.neighborFinset v ∩ Aᶜ).card)) := by
    rw [← Finset.sum_add_sum_compl A (fun v ↦ G.degree v)]
    simp only [hdeg_split, Finset.sum_add_distrib]
  have hcomm : cutEdgeCount G Aᶜ A = cutEdgeCount G A Aᶜ := cutEdgeCount_comm G Aᶜ A
  rw [hsumA] at hA
  rw [hsumAc] at hAc
  simp only [cutEdgeCount_def] at hcomm ⊢
  rw [hsplit, hA, hAc, hcomm] at hG
  omega

/-- Edge-count partition when deleting a vertex set `H` (`G - H = G.induce Hᶜ`). -/
theorem card_edgeFinset_eq_induce_add_sum_outer (G : SimpleGraph V) [DecidableRel G.Adj]
    (H : Finset V) :
    G.edgeFinset.card =
      (G.induce ((Hᶜ : Finset V) : Set V)).edgeFinset.card +
        (G.induce (H : Set V)).edgeFinset.card +
        ∑ v ∈ H, outerEdgeCount G H v := by
  rw [card_edgeFinset_eq_induce_add_compl G H, cutEdgeCount_eq_sum_outerEdgeCount]
  omega

/-- Edge-count partition of an induced subgraph across two disjoint subsets `H₀` and `S₁`. -/
theorem card_edgeFinset_induce_union (G : SimpleGraph V) [DecidableRel G.Adj]
    {H₀ S₁ : Finset V} (hdisj : Disjoint H₀ S₁) :
    (G.induce ((H₀ ∪ S₁ : Finset V) : Set V)).edgeFinset.card =
      (G.induce (H₀ : Set V)).edgeFinset.card +
        cutEdgeCount G H₀ S₁ +
        (G.induce (S₁ : Set V)).edgeFinset.card := by
  have hK := (G.induce ((H₀ ∪ S₁ : Finset V) : Set V)).sum_degrees_eq_twice_card_edges
  have hH₀ := (G.induce (H₀ : Set V)).sum_degrees_eq_twice_card_edges
  have hS₁ := (G.induce (S₁ : Set V)).sum_degrees_eq_twice_card_edges
  have hdegK : ∀ v : ↥((H₀ ∪ S₁ : Finset V) : Set V),
      (G.induce ((H₀ ∪ S₁ : Finset V) : Set V)).degree v =
        (G.neighborFinset v.1 ∩ (H₀ ∪ S₁)).card :=
    degree_induce_eq_card_inter G (H₀ ∪ S₁)
  have hsumK : (∑ v : ↥((H₀ ∪ S₁ : Finset V) : Set V),
        (G.induce ((H₀ ∪ S₁ : Finset V) : Set V)).degree v) =
      ∑ v ∈ H₀ ∪ S₁, (G.neighborFinset v ∩ (H₀ ∪ S₁)).card := by
    rw [Finset.sum_congr rfl fun v _ ↦ hdegK v]
    exact Finset.sum_coe_sort (H₀ ∪ S₁) fun v ↦ (G.neighborFinset v ∩ (H₀ ∪ S₁)).card
  have hsumH₀ : (∑ v : ↥(H₀ : Set V), (G.induce (H₀ : Set V)).degree v) =
      ∑ v ∈ H₀, (G.neighborFinset v ∩ H₀).card := by
    rw [Finset.sum_congr rfl fun v _ ↦ degree_induce_eq_card_inter G H₀ v]
    exact Finset.sum_coe_sort H₀ fun v ↦ (G.neighborFinset v ∩ H₀).card
  have hsumS₁ : (∑ v : ↥(S₁ : Set V), (G.induce (S₁ : Set V)).degree v) =
      ∑ v ∈ S₁, (G.neighborFinset v ∩ S₁).card := by
    rw [Finset.sum_congr rfl fun v _ ↦ degree_induce_eq_card_inter G S₁ v]
    exact Finset.sum_coe_sort S₁ fun v ↦ (G.neighborFinset v ∩ S₁).card
  have hinter : ∀ v : V,
      (G.neighborFinset v ∩ (H₀ ∪ S₁)).card =
        (G.neighborFinset v ∩ H₀).card + (G.neighborFinset v ∩ S₁).card := by
    intro v
    rw [show G.neighborFinset v ∩ (H₀ ∪ S₁) =
        (G.neighborFinset v ∩ H₀) ∪ (G.neighborFinset v ∩ S₁) by
      simp [Finset.inter_union_distrib_left]]
    exact Finset.card_union_of_disjoint
      (Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hdisj)
  have hcomm : cutEdgeCount G S₁ H₀ = cutEdgeCount G H₀ S₁ := cutEdgeCount_comm G S₁ H₀
  rw [hsumK, Finset.sum_union hdisj] at hK
  simp only [hinter, Finset.sum_add_distrib] at hK
  rw [hsumH₀] at hH₀
  rw [hsumS₁] at hS₁
  simp only [cutEdgeCount_def] at hcomm ⊢
  rw [hH₀, hS₁, hcomm] at hK
  omega

/-- Deleting a single vertex `v` removes exactly `G.degree v` edges. -/
theorem card_edgeFinset_erase_vertex (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    G.edgeFinset.card =
      (G.induce (({v}ᶜ : Finset V) : Set V)).edgeFinset.card + G.degree v := by
  have h := card_edgeFinset_eq_induce_add_compl G {v}
  have h0 : (G.induce (({v} : Finset V) : Set V)).edgeFinset.card = 0 := by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro e he
    induction e using Sym2.ind with | _ a b =>
    simp only [SimpleGraph.mem_edgeFinset] at he
    have ha : a.1 = v := by simpa using a.2
    have hb : b.1 = v := by simpa using b.2
    exact he.ne (ha.trans hb.symm)
  have hcut : cutEdgeCount G {v} {v}ᶜ = G.degree v := by
    rw [cutEdgeCount_def, Finset.sum_singleton, ← G.card_neighborFinset_eq_degree]
    congr 1
    ext w
    simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_compl,
      Finset.mem_singleton, and_iff_left_iff_imp]
    intro hvw hw
    exact G.ne_of_adj hvw hw.symm
  omega

/-- Deleting two adjacent vertices `u` and `v` removes `G.degree u + G.degree v - 1` edges. -/
theorem card_edgeFinset_erase_pair (G : SimpleGraph V) [DecidableRel G.Adj]
    {u v : V} (huv : G.Adj u v) :
    G.edgeFinset.card =
      (G.induce ((({u, v}ᶜ : Finset V) : Set V))).edgeFinset.card +
        (G.degree u + G.degree v - 1) := by
  have h := card_edgeFinset_eq_induce_add_compl G {u, v}
  have hne : u ≠ v := huv.ne
  have hpair : (G.induce (({u, v} : Finset V) : Set V)).edgeFinset.card = 1 := by
    let a : ↥(({u, v} : Finset V) : Set V) := ⟨u, by simp⟩
    let b : ↥(({u, v} : Finset V) : Set V) := ⟨v, by simp⟩
    have hset : (G.induce (({u, v} : Finset V) : Set V)).edgeFinset = {s(a, b)} := by
      ext e
      induction e using Sym2.ind with | _ x y =>
      simp only [SimpleGraph.mem_edgeFinset, Finset.mem_singleton, Sym2.eq_iff]
      constructor
      · intro hxy
        rcases x with ⟨x, hx⟩; rcases y with ⟨y, hy⟩
        simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · exact (G.loopless.irrefl _ hxy).elim
        · left; exact ⟨Subtype.ext rfl, Subtype.ext rfl⟩
        · right; exact ⟨Subtype.ext rfl, Subtype.ext rfl⟩
        · exact (G.loopless.irrefl _ hxy).elim
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact huv
        · exact huv.symm
    rw [hset, Finset.card_singleton]
  have hcut : cutEdgeCount G {u, v} {u, v}ᶜ = G.degree u + G.degree v - 2 := by
    rw [cutEdgeCount_def, Finset.sum_pair hne]
    have hu_in : (G.neighborFinset u ∩ {u, v}).card = 1 := by
      rw [show G.neighborFinset u ∩ {u, v} = {v} by
        ext w
        simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · rintro ⟨huw, hwu | rfl⟩
          · exact (G.ne_of_adj huw hwu.symm).elim
          · rfl
        · rintro rfl
          exact ⟨huv, Or.inr rfl⟩]
      exact Finset.card_singleton v
    have hv_in : (G.neighborFinset v ∩ {u, v}).card = 1 := by
      rw [show G.neighborFinset v ∩ {u, v} = {u} by
        ext w
        simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · rintro ⟨hvw, rfl | hwv⟩
          · rfl
          · exact (G.ne_of_adj hvw hwv.symm).elim
        · rintro rfl
          exact ⟨huv.symm, Or.inl rfl⟩]
      exact Finset.card_singleton u
    have hu_sp := Finset.card_inter_add_card_sdiff (G.neighborFinset u) {u, v}
    have hv_sp := Finset.card_inter_add_card_sdiff (G.neighborFinset v) {u, v}
    rw [G.card_neighborFinset_eq_degree, hu_in] at hu_sp
    rw [G.card_neighborFinset_eq_degree, hv_in] at hv_sp
    rw [← Finset.sdiff_eq_inter_compl, ← Finset.sdiff_eq_inter_compl]
    omega
  have hdu : 1 ≤ G.degree u := by
    rw [← G.card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨v, (G.mem_neighborFinset _ _).mpr huv⟩
  have hdv : 1 ≤ G.degree v := by
    rw [← G.card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨u, (G.mem_neighborFinset _ _).mpr huv.symm⟩
  omega

/-- Planar bipartite edge bound across two disjoint subsets `A` and `B`: if `3 ≤ |A ∪ B|`,
then `cutEdgeCount G A B + 4 ≤ 2 * (|A| + |B|)`. -/
theorem card_bipartite_cutEdgeCount_le {G : SimpleGraph V} [DecidableRel G.Adj]
    (hpl : G.IsTopologicallyPlanar) {A B : Finset V} (hdisj : Disjoint A B)
    (hcard : 3 ≤ A.card + B.card) :
    cutEdgeCount G A B + 4 ≤ 2 * (A.card + B.card) := by
  classical
  let W : Finset V := A ∪ B
  let Bip : SimpleGraph ↥(W : Set V) :=
    SimpleGraph.fromRel (fun x y ↦ G.Adj x.1 y.1 ∧ ((x.1 ∈ A ∧ y.1 ∈ B) ∨ (x.1 ∈ B ∧ y.1 ∈ A)))
  have hle : Bip ≤ G.induce (W : Set V) := by
    intro x y hxy
    simp only [Bip, SimpleGraph.fromRel_adj] at hxy
    rcases hxy with ⟨_, ⟨h, _⟩ | ⟨h, _⟩⟩
    · exact h
    · exact h.symm
  have hBip_pl : Bip.IsTopologicallyPlanar := (hpl.induce (W : Set V)).mono hle
  have hcf : Bip.CliqueFree 3 := by
    intro s hs
    obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp hs.2
    have hadj1 : Bip.Adj x y := hs.1 (by simp) (by simp) hxy
    have hadj2 : Bip.Adj x z := hs.1 (by simp) (by simp) hxz
    have hadj3 : Bip.Adj y z := hs.1 (by simp) (by simp) hyz
    have hside : ∀ u v : ↥(W : Set V), Bip.Adj u v →
        (u.1 ∈ A ∧ v.1 ∈ B) ∨ (u.1 ∈ B ∧ v.1 ∈ A) := by
      intro u v huv
      simp only [Bip, SimpleGraph.fromRel_adj] at huv
      rcases huv with ⟨_, ⟨_, h⟩ | ⟨_, h⟩⟩
      · exact h
      · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inr ⟨h2, h1⟩
        · exact Or.inl ⟨h2, h1⟩
    rcases hside x y hadj1 with ⟨hxA, hyB⟩ | ⟨hxB, hyA⟩ <;>
      rcases hside x z hadj2 with ⟨hxA', hzB⟩ | ⟨hxB', hzA⟩ <;>
      rcases hside y z hadj3 with ⟨hyA', hzB'⟩ | ⟨hyB', hzA'⟩
    · exact Finset.disjoint_left.mp hdisj hyA' hyB
    · exact Finset.disjoint_left.mp hdisj hzA' hzB
    · exact Finset.disjoint_left.mp hdisj hxA hxB'
    · exact Finset.disjoint_left.mp hdisj hxA hxB'
    · exact Finset.disjoint_left.mp hdisj hxA' hxB
    · exact Finset.disjoint_left.mp hdisj hxA' hxB
    · exact Finset.disjoint_left.mp hdisj hzA hzB'
    · exact Finset.disjoint_left.mp hdisj hyA hyB'
  have hW_card : Nat.card ↥(W : Set V) = A.card + B.card := by
    rw [Nat.card_coe_set_eq, Set.ncard_coe_finset, Finset.card_union_of_disjoint hdisj]
  have hEuler := hBip_pl.euler_edge_bounds.2 (by omega) hcf
  have hcut_eq : Bip.edgeFinset.card = cutEdgeCount G A B := by
    have hBip_sum := Bip.sum_degrees_eq_twice_card_edges
    have hdeg_eq : ∀ x : ↥(W : Set V),
        Bip.degree x =
          if x.1 ∈ A then (G.neighborFinset x.1 ∩ B).card
          else (G.neighborFinset x.1 ∩ A).card := by
      intro x
      rw [← Bip.card_neighborFinset_eq_degree]
      by_cases hxA : x.1 ∈ A
      · simp only [hxA, ↓reduceIte]
        refine Finset.card_bij (fun y _ ↦ y.1) ?_ ?_ ?_
        · intro y hy
          rw [SimpleGraph.mem_neighborFinset] at hy
          simp only [Bip, SimpleGraph.fromRel_adj] at hy
          rcases hy with ⟨_, ⟨hadj, (⟨_, hyB⟩ | ⟨hxB, _⟩)⟩ |
              ⟨hadj, (⟨_, hxB⟩ | ⟨hyB, _⟩)⟩⟩
          · exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr hadj, hyB⟩
          · exact (Finset.disjoint_left.mp hdisj hxA hxB).elim
          · exact (Finset.disjoint_left.mp hdisj hxA hxB).elim
          · exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr hadj.symm, hyB⟩
        · intro y₁ _ y₂ _ h; exact Subtype.ext h
        · intro y hy
          rcases Finset.mem_inter.mp hy with ⟨hxy, hyB⟩
          have hyW : y ∈ W := Finset.mem_union_right A hyB
          refine ⟨⟨y, hyW⟩, (Bip.mem_neighborFinset x ⟨y, hyW⟩).mpr ?_, rfl⟩
          simp only [Bip, SimpleGraph.fromRel_adj]
          exact ⟨fun heq ↦
              G.ne_of_adj ((G.mem_neighborFinset x.1 y).mp hxy) (congrArg Subtype.val heq),
            Or.inl ⟨(G.mem_neighborFinset x.1 y).mp hxy, Or.inl ⟨hxA, hyB⟩⟩⟩
      · simp only [hxA, ↓reduceIte]
        have hxB : x.1 ∈ B := (Finset.mem_union.mp x.2).resolve_left hxA
        refine Finset.card_bij (fun y _ ↦ y.1) ?_ ?_ ?_
        · intro y hy
          rw [SimpleGraph.mem_neighborFinset] at hy
          simp only [Bip, SimpleGraph.fromRel_adj] at hy
          rcases hy with ⟨_, ⟨hadj, (⟨hxA', _⟩ | ⟨_, hyA⟩)⟩ |
              ⟨hadj, (⟨hyA, _⟩ | ⟨_, hxA'⟩)⟩⟩
          · exact (hxA hxA').elim
          · exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr hadj, hyA⟩
          · exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr hadj.symm, hyA⟩
          · exact (hxA hxA').elim
        · intro y₁ _ y₂ _ h; exact Subtype.ext h
        · intro y hy
          rcases Finset.mem_inter.mp hy with ⟨hxy, hyA⟩
          have hyW : y ∈ W := Finset.mem_union_left B hyA
          refine ⟨⟨y, hyW⟩, (Bip.mem_neighborFinset x ⟨y, hyW⟩).mpr ?_, rfl⟩
          simp only [Bip, SimpleGraph.fromRel_adj]
          exact ⟨fun heq ↦
              G.ne_of_adj ((G.mem_neighborFinset x.1 y).mp hxy) (congrArg Subtype.val heq),
            Or.inl ⟨(G.mem_neighborFinset x.1 y).mp hxy, Or.inr ⟨hxB, hyA⟩⟩⟩
    have hsum : (∑ x : ↥(W : Set V), Bip.degree x) =
        ∑ x ∈ W, if x ∈ A then (G.neighborFinset x ∩ B).card
          else (G.neighborFinset x ∩ A).card := by
      rw [Finset.sum_congr rfl fun x _ ↦ hdeg_eq x]
      exact Finset.sum_coe_sort W fun x ↦
        if x ∈ A then (G.neighborFinset x ∩ B).card else (G.neighborFinset x ∩ A).card
    rw [hsum, Finset.sum_union hdisj] at hBip_sum
    have hA_sum :
        (∑ x ∈ A, if x ∈ A then (G.neighborFinset x ∩ B).card
          else (G.neighborFinset x ∩ A).card) = cutEdgeCount G A B := by
      rw [cutEdgeCount_def]
      exact Finset.sum_congr rfl fun x hx ↦ by simp only [hx, ↓reduceIte]
    have hB_sum :
        (∑ x ∈ B, if x ∈ A then (G.neighborFinset x ∩ B).card
          else (G.neighborFinset x ∩ A).card) = cutEdgeCount G B A := by
      rw [cutEdgeCount_def]
      exact Finset.sum_congr rfl fun x hx ↦ by
        simp only [Finset.disjoint_right.mp hdisj hx, ↓reduceIte]
    rw [hA_sum, hB_sum, cutEdgeCount_comm G B A] at hBip_sum
    omega
  rw [← Bip.coe_edgeFinset, Set.ncard_coe_finset, hW_card, hcut_eq] at hEuler
  exact hEuler

end EdgePartitions

section PlanarEdgeBounds

variable {V : Type*} [Fintype V]

/-- Euler's `3n - 6` edge bound on `edgeFinset.card`. -/
theorem card_edgeFinset_le_three_mul_sub_six {G : SimpleGraph V} [DecidableRel G.Adj]
    (hpl : G.IsTopologicallyPlanar) (hn : 3 ≤ Fintype.card V) :
    G.edgeFinset.card + 6 ≤ 3 * Fintype.card V := by
  have h := hpl.ncard_edgeSet_add_six_le (by simpa only [Nat.card_eq_fintype_card] using hn)
  rw [← G.coe_edgeFinset, Set.ncard_coe_finset, Nat.card_eq_fintype_card] at h
  exact h

/-- Small-order edge bound for graphs on at most `2` vertices. -/
theorem card_edgeFinset_le_of_card_le_two (G : SimpleGraph V) [DecidableRel G.Adj]
    (hn : Fintype.card V ≤ 2) :
    G.edgeFinset.card ≤ Fintype.card V - 1 := by
  classical
  have hsub : G.edgeFinset.card ≤ (⊤ : SimpleGraph V).edgeFinset.card :=
    Finset.card_le_card (SimpleGraph.edgeFinset_mono le_top)
  rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two] at hsub
  have hc : Nat.choose (Fintype.card V) 2 ≤ Fintype.card V - 1 := by
    interval_cases Fintype.card V <;> decide
  exact hsub.trans hc

end PlanarEdgeBounds

section DoubleStarFree

variable {V W : Type*}

/-- Subgraph freeness transfers to induced subgraphs. -/
theorem free_induce {H : SimpleGraph W} {G : SimpleGraph V} (hfree : H.Free G) (s : Set V) :
    H.Free (G.induce s) :=
  fun hcopy ↦ hfree (hcopy.trans (Copy.induce G s).isContained)

/-- `doubleStar` freeness is symmetric in `a` and `b`. -/
theorem doubleStar_free_comm {G : SimpleGraph V} {a b : ℕ} :
    (doubleStar a b).Free G ↔ (doubleStar b a).Free G :=
  free_congr_left (doubleStarCommIso a b)

variable [Fintype V] [DecidableEq V]

theorem card_union_neighborFinset_eq (G : SimpleGraph V) [DecidableRel G.Adj]
    (u v : V) :
    (G.neighborFinset u ∪ G.neighborFinset v).card +
        (G.neighborFinset u ∩ G.neighborFinset v).card =
      G.degree u + G.degree v := by
  rw [Finset.card_union_add_card_inter, G.card_neighborFinset_eq_degree,
    G.card_neighborFinset_eq_degree]

/-- In a `doubleStar a b`-free graph, any edge `u ~ v` with `a + 1 ≤ degree u` and
`b + 1 ≤ degree v` satisfies `|N(u) ∪ N(v)| ≤ a + b + 1`. -/
theorem card_union_neighborFinset_le_of_doubleStar_free {G : SimpleGraph V} [DecidableRel G.Adj]
    {a b : ℕ} (hfree : (doubleStar a b).Free G) {u v : V} (huv : G.Adj u v)
    (hdu : a + 1 ≤ G.degree u) (hdv : b + 1 ≤ G.degree v) :
    (G.neighborFinset u ∪ G.neighborFinset v).card ≤ a + b + 1 :=
  card_union_neighborFinset_le_of_not_doubleStar hfree huv hdu hdv

/-- Common-neighbor (triangle) lower bound forced by `doubleStar a b`-freeness on an edge `u ~ v`
with `a + 1 ≤ degree u` and `b + 1 ≤ degree v`. -/
theorem card_commonNeighbors_ge_of_doubleStar_free {G : SimpleGraph V} [DecidableRel G.Adj]
    {a b : ℕ} (hfree : (doubleStar a b).Free G) {u v : V} (huv : G.Adj u v)
    (hdu : a + 1 ≤ G.degree u) (hdv : b + 1 ≤ G.degree v) :
    G.degree u + G.degree v ≤ a + b + 1 + (G.neighborFinset u ∩ G.neighborFinset v).card := by
  have h1 := card_union_neighborFinset_le_of_doubleStar_free hfree huv hdu hdv
  have h2 := card_union_neighborFinset_eq G u v
  omega

/-- General `outerEdgeCount` bound for a vertex `v ∈ H` adjacent to `u ∈ H`: if
`a + 1 ≤ degree u`, `b + 1 ≤ degree v`, and `S ⊆ H ∩ (N(u) ∪ N(v))`, then `(doubleStar a b)`-
freeness implies `S.card + outerEdgeCount G H v ≤ a + b + 1`. -/
theorem card_subset_add_outerEdgeCount_le {G : SimpleGraph V} [DecidableRel G.Adj]
    {a b : ℕ} (hfree : (doubleStar a b).Free G) {H S : Finset V} {u v : V}
    (huv : G.Adj u v) (hdu : a + 1 ≤ G.degree u) (hdv : b + 1 ≤ G.degree v)
    (hSH : S ⊆ H) (hSN : S ⊆ G.neighborFinset u ∪ G.neighborFinset v) :
    S.card + outerEdgeCount G H v ≤ a + b + 1 := by
  have hunion := card_union_neighborFinset_le_of_doubleStar_free hfree huv hdu hdv
  have hdisj : Disjoint S (G.neighborFinset v \ H) :=
    Finset.disjoint_left.mpr fun w hwS hwOut ↦ (Finset.mem_sdiff.mp hwOut).2 (hSH hwS)
  have hsub : S ∪ (G.neighborFinset v \ H) ⊆ G.neighborFinset u ∪ G.neighborFinset v :=
    Finset.union_subset hSN (Finset.sdiff_subset.trans Finset.subset_union_right)
  have hle := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj, ← outerEdgeCount_def] at hle
  omega

/-- Contrapositive form when `outerEdgeCount G H v` pushes `G.degree v` above `b + 1`:
if `a + 1 ≤ G.degree u` and `b + 1 ≤ innerEdgeCount G H v + outerEdgeCount G H v`,
then `S.card + outerEdgeCount G H v ≤ a + b + 1`. -/
theorem outerEdgeCount_le_of_inner_and_subset {G : SimpleGraph V} [DecidableRel G.Adj]
    {a b : ℕ} (hfree : (doubleStar a b).Free G) {H S : Finset V} {u v : V}
    (huv : G.Adj u v) (hdu : a + 1 ≤ G.degree u)
    (hSH : S ⊆ H) (hSN : S ⊆ G.neighborFinset u ∪ G.neighborFinset v)
    (hk : b + 1 ≤ innerEdgeCount G H v + outerEdgeCount G H v) :
    S.card + outerEdgeCount G H v ≤ a + b + 1 := by
  rw [add_comm _ (outerEdgeCount G H v), outerEdgeCount_add_innerEdgeCount] at hk
  exact card_subset_add_outerEdgeCount_le hfree huv hdu hk hSH hSN

/-- If `S ⊆ H ∩ (N(u) ∪ N(v))`, `G.Adj u v`, `a + 1 ≤ G.degree u`, `innerEdgeCount G H v ≥ b`,
and `S.card ≥ a + b + 1`, then `outerEdgeCount G H v = 0` (every outer edge would create
`doubleStar a b` with backbone `uv`). -/
theorem outerEdgeCount_eq_zero_of_inner_ge {G : SimpleGraph V} [DecidableRel G.Adj]
    {a b : ℕ} (hfree : (doubleStar a b).Free G) {H S : Finset V} {u v : V}
    (huv : G.Adj u v) (hdu : a + 1 ≤ G.degree u)
    (hSH : S ⊆ H) (hSN : S ⊆ G.neighborFinset u ∪ G.neighborFinset v)
    (hinner : b ≤ innerEdgeCount G H v) (hScard : a + b + 1 ≤ S.card) :
    outerEdgeCount G H v = 0 := by
  by_contra hpos
  have h1 : 1 ≤ outerEdgeCount G H v := Nat.pos_of_ne_zero hpos
  have h2 := outerEdgeCount_le_of_inner_and_subset hfree huv hdu hSH hSN (by omega)
  omega

end DoubleStarFree

section OuterplanarNeighborhoods

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
/-- Every induced subgraph of common neighbors `S₁ ⊆ N(x) ∩ N(y)` along an edge `x ~ y` in a
topologically planar graph `G` is acyclic (a forest). -/
theorem isAcyclic_induce_commonNeighbors {G : SimpleGraph V}
    (hpl : G.IsTopologicallyPlanar) {x y : V} (hxy : G.Adj x y) (S₁ : Set V)
    (hS : S₁ ⊆ G.neighborSet x ∩ G.neighborSet y) :
    (G.induce S₁).IsAcyclic := by
  let Hx := G.induce (G.neighborSet x)
  have hHx : Hx.IsOuterplanar := hpl.isOuterplanar_induce_neighborSet x
  let y' : G.neighborSet x := ⟨y, hxy⟩
  have hacyc : (Hx.induce (Hx.neighborSet y')).IsAcyclic := hHx.isAcyclic_induce_neighborSet y'
  let f : G.induce S₁ ↪g Hx.induce (Hx.neighborSet y') :=
    { toFun := fun v ↦ ⟨⟨v.1, (hS v.2).1⟩, (hS v.2).2⟩
      inj' := fun _ _ h ↦ Subtype.ext (congrArg (fun z : ↥(Hx.neighborSet y') ↦ z.1.1) h)
      map_rel_iff' := fun {_ _} ↦ Iff.rfl }
  exact hacyc.comap f.toHom f.injective

omit [Fintype V] [DecidableEq V] in
/-- In a nonempty finite acyclic induced subgraph `G.induce S₁`, `|E(G[S₁])| + 1 ≤ |S₁|`. -/
theorem card_edgeFinset_induce_le_sub_one_of_isAcyclic (G : SimpleGraph V) [DecidableRel G.Adj]
    {S₁ : Finset V} (hacyc : (G.induce (S₁ : Set V)).IsAcyclic) (hne : S₁.Nonempty) :
    (G.induce (S₁ : Set V)).edgeFinset.card + 1 ≤ S₁.card := by
  have hne' : Nonempty ↥(S₁ : Set V) := ⟨⟨hne.choose, hne.choose_spec⟩⟩
  have hle := hacyc.ncard_edgeSet_add_one_le_card (V := ↥(S₁ : Set V))
  rw [← (G.induce (S₁ : Set V)).coe_edgeFinset, Set.ncard_coe_finset,
    Nat.card_coe_set_eq, Set.ncard_coe_finset] at hle
  exact hle

omit [Fintype V] in
/-- Forest-isolation bound on an acyclic subset `S₁`: if `F ⊆ S₁` is forbidden from having outer
edges (`out v = 0`), every `v ∈ S₁ \ F` satisfies `out v ≤ 1`, and every `v ∈ S₁ \ F` having a
neighbor in `S₁` satisfies `out v = 0`, then:
1. `|E(G[S₁])| + ∑ v ∈ S₁, out v ≤ |S₁|`, and
2. if `F.Nonempty` (or `(G.induce S₁).edgeFinset.Nonempty`),
   `|E(G[S₁])| + ∑ v ∈ S₁, out v + 1 ≤ |S₁|`. -/
theorem card_edgeFinset_induce_add_outer_le_of_isAcyclic (G : SimpleGraph V) [DecidableRel G.Adj]
    {S₁ F : Finset V} (hacyc : (G.induce (S₁ : Set V)).IsAcyclic) (hFS : F ⊆ S₁)
    (out : V → ℕ) (hF0 : ∀ v ∈ F, out v = 0) (hSle1 : ∀ v ∈ S₁ \ F, out v ≤ 1)
    (hSiso : ∀ v ∈ S₁ \ F, (∃ u ∈ S₁, G.Adj u v) → out v = 0) :
    (G.induce (S₁ : Set V)).edgeFinset.card + ∑ v ∈ S₁, out v ≤ S₁.card ∧
      ((F.Nonempty ∨ (G.induce (S₁ : Set V)).edgeFinset.Nonempty) →
        (G.induce (S₁ : Set V)).edgeFinset.card + ∑ v ∈ S₁, out v + 1 ≤ S₁.card) := by
  classical
  let iso : Finset V := (S₁ \ F).filter fun v ↦ ¬ ∃ u ∈ S₁, G.Adj u v
  let core : Finset V := S₁ \ iso
  have hiso_sub : iso ⊆ S₁ := (Finset.filter_subset _ _).trans Finset.sdiff_subset
  have hcore_sub : core ⊆ S₁ := Finset.sdiff_subset
  have hsplit : S₁ = core ∪ iso := (Finset.sdiff_union_of_subset hiso_sub).symm
  have hdisj : Disjoint core iso := disjoint_sdiff_self_left
  have hcard_split : core.card + iso.card = S₁.card := by
    rw [← Finset.card_union_of_disjoint hdisj, ← hsplit]
  have hsum_out : ∑ v ∈ S₁, out v ≤ iso.card := by
    rw [hsplit, Finset.sum_union hdisj]
    have hcore0 : ∑ v ∈ core, out v = 0 := by
      refine Finset.sum_eq_zero fun v hv ↦ ?_
      have hvS : v ∈ S₁ := hcore_sub hv
      have hvNotIso : v ∉ iso := (Finset.mem_sdiff.mp hv).2
      by_cases hvF : v ∈ F
      · exact hF0 v hvF
      · have hmem : v ∈ S₁ \ F := Finset.mem_sdiff.mpr ⟨hvS, hvF⟩
        simp only [iso, Finset.mem_filter, hmem, true_and, not_not] at hvNotIso
        exact hSiso v hmem hvNotIso
    rw [hcore0, zero_add]
    calc
      ∑ v ∈ iso, out v ≤ ∑ _v ∈ iso, 1 := Finset.sum_le_sum fun v hv ↦
        hSle1 v (Finset.filter_subset _ _ hv)
      _ = iso.card := by simp
  have hcore_edge : ∀ e ∈ (G.induce (S₁ : Set V)).edgeFinset, ∀ x ∈ e, x.1 ∈ core := by
    intro e he x hx
    induction e using Sym2.ind with | _ a b =>
    simp only [SimpleGraph.mem_edgeFinset] at he
    have hcases := Sym2.mem_iff.mp hx
    refine Finset.mem_sdiff.mpr ⟨x.2, fun hxi ↦ ?_⟩
    have hnot := (Finset.mem_filter.mp hxi).2
    rcases hcases with rfl | rfl
    · exact hnot ⟨b.1, b.2, he.symm⟩
    · exact hnot ⟨a.1, a.2, he⟩
  let ι : ↥(core : Set V) → ↥(S₁ : Set V) := fun x ↦ ⟨x.1, hcore_sub x.2⟩
  have hι_inj : Function.Injective ι := fun _ _ h ↦
    Subtype.ext (congrArg (fun z : ↥(S₁ : Set V) ↦ z.1) h)
  have hedge_eq : (G.induce (S₁ : Set V)).edgeFinset.card =
      (G.induce (core : Set V)).edgeFinset.card := by
    symm
    refine Finset.card_bij (fun e _ ↦ Sym2.map ι e) ?_ ?_ ?_
    · intro e he
      induction e using Sym2.ind with | _ a b =>
      simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, Sym2.map_mk,
        SimpleGraph.induce_adj] at he ⊢
      exact he
    · intro e₁ _ e₂ _ h
      exact Sym2.map.injective hι_inj h
    · intro e he
      induction e using Sym2.ind with | _ a b =>
      have ha : a.1 ∈ core := hcore_edge s(a, b) he a (Sym2.mem_mk_left a b)
      have hb : b.1 ∈ core := hcore_edge s(a, b) he b (Sym2.mem_mk_right a b)
      refine ⟨s(⟨a.1, ha⟩, ⟨b.1, hb⟩), ?_, rfl⟩
      simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
        SimpleGraph.induce_adj] at he ⊢
      exact he
  have hF_sub_core : F ⊆ core := by
    intro v hvF
    refine Finset.mem_sdiff.mpr ⟨hFS hvF, fun hvi ↦ ?_⟩
    exact (Finset.mem_sdiff.mp (Finset.filter_subset _ _ hvi)).2 hvF
  have hcore_acyc : (G.induce (core : Set V)).IsAcyclic := by
    let f : G.induce (core : Set V) ↪g G.induce (S₁ : Set V) :=
      { toFun := ι
        inj' := hι_inj
        map_rel_iff' := fun {_ _} ↦ Iff.rfl }
    exact hacyc.comap f.toHom hι_inj
  have hcore_ne : core.Nonempty →
      (G.induce (S₁ : Set V)).edgeFinset.card + ∑ v ∈ S₁, out v + 1 ≤ S₁.card := by
    intro hne
    have h1 := card_edgeFinset_induce_le_sub_one_of_isAcyclic G hcore_acyc hne
    omega
  constructor
  · by_cases hne : core.Nonempty
    · exact Nat.le_of_succ_le (hcore_ne hne)
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      have hcard0 : (G.induce (core : Set V)).edgeFinset.card = 0 := by
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro e _
        induction e using Sym2.ind with | _ a b =>
        exact Finset.notMem_empty a.1 (hne ▸ a.2)
      omega
  · rintro (⟨v, hvF⟩ | ⟨e, he⟩)
    · exact hcore_ne ⟨v, hF_sub_core hvF⟩
    · induction e using Sym2.ind with | _ a b =>
      exact hcore_ne ⟨a.1, hcore_edge s(a, b) he a (Sym2.mem_mk_left a b)⟩

/-- In a topologically planar graph `G`, any two distinct vertices `u ≠ v` inside the neighborhood
`G.neighborFinset x` have at most `2` common neighbors inside `G.neighborFinset x` (by
$K_{2,3}$-freeness of the outerplanar graph `G.induce (G.neighborSet x)`). -/
theorem card_inter_neighborFinset_le_two_of_isTopologicallyPlanar
    {G : SimpleGraph V} [DecidableRel G.Adj] (hpl : G.IsTopologicallyPlanar)
    {x u v : V} (hux : u ∈ G.neighborFinset x) (hvx : v ∈ G.neighborFinset x) (huv : u ≠ v) :
    (G.neighborFinset u ∩ G.neighborFinset v ∩ G.neighborFinset x).card ≤ 2 := by
  classical
  by_contra hlt
  have h3 : 3 ≤ (G.neighborFinset u ∩ G.neighborFinset v ∩ G.neighborFinset x).card := by omega
  obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq h3
  let Hx := G.induce (G.neighborSet x)
  have hHx_free : (completeBipartiteGraph (Fin 2) (Fin 3)).Free Hx :=
    (hpl.isOuterplanar_induce_neighborSet x).free_completeBipartiteGraph_fin2_fin3
  let eT : Fin 3 ≃ T := (Fintype.equivFinOfCardEq (by simp [hTcard])).symm
  let fL : Fin 2 → ↥(G.neighborSet x)
    | 0 => ⟨u, (G.mem_neighborFinset x u).mp hux⟩
    | 1 => ⟨v, (G.mem_neighborFinset x v).mp hvx⟩
  let fR : Fin 3 → ↥(G.neighborSet x) := fun j ↦
    ⟨(eT j).1, (G.mem_neighborFinset x _).mp (Finset.mem_inter.mp (hTsub (eT j).2)).2⟩
  have hmemT : ∀ j : Fin 3, G.Adj u (fR j).1 ∧ G.Adj v (fR j).1 := fun j ↦ by
    have hj := Finset.mem_inter.mp (Finset.mem_inter.mp (hTsub (eT j).2)).1
    exact ⟨(G.mem_neighborFinset _ _).mp hj.1, (G.mem_neighborFinset _ _).mp hj.2⟩
  let φ : Fin 2 ⊕ Fin 3 → ↥(G.neighborSet x) := Sum.elim fL fR
  have hφ_inj : Function.Injective φ := by
    rintro (i | j) (i' | j') h
    · fin_cases i <;> fin_cases i'
      · rfl
      · exact (huv (congrArg Subtype.val h)).elim
      · exact (huv (congrArg Subtype.val h).symm).elim
      · rfl
    · fin_cases i
      · exact ((hmemT j').1.ne (congrArg Subtype.val h)).elim
      · exact ((hmemT j').2.ne (congrArg Subtype.val h)).elim
    · fin_cases i'
      · exact ((hmemT j).1.ne.symm (congrArg Subtype.val h)).elim
      · exact ((hmemT j).2.ne.symm (congrArg Subtype.val h)).elim
    · exact congrArg Sum.inr
        (eT.injective (Subtype.ext (congrArg (fun z : ↥(G.neighborSet x) ↦ z.1) h)))
  refine hHx_free ⟨⟨⟨φ, ?_⟩, hφ_inj⟩⟩
  rintro (i | j) (i' | j') hadj
  · simp at hadj
  · fin_cases i
    · exact (hmemT j').1
    · exact (hmemT j').2
  · fin_cases i'
    · exact (hmemT j).1.symm
    · exact (hmemT j).2.symm
  · simp at hadj

/-- Specialized $K_{2,3}$-freeness bound along an edge `x ~ y`: any `e ∈ N(x)` with `e ≠ y` has
at most `2` neighbors inside any subset `S₁ ⊆ N(x) ∩ N(y)`. -/
theorem card_neighborFinset_inter_common_le_two
    {G : SimpleGraph V} [DecidableRel G.Adj] (hpl : G.IsTopologicallyPlanar)
    {x y e : V} (hxy : G.Adj x y) (hex : G.Adj x e) (hey : e ≠ y) {S₁ : Finset V}
    (hS₁ : S₁ ⊆ G.neighborFinset x ∩ G.neighborFinset y) :
    (G.neighborFinset e ∩ S₁).card ≤ 2 := by
  have hsub : G.neighborFinset e ∩ S₁ ⊆
      G.neighborFinset e ∩ G.neighborFinset y ∩ G.neighborFinset x := by
    intro w hw
    rcases Finset.mem_inter.mp hw with ⟨hew, hwS⟩
    rcases Finset.mem_inter.mp (hS₁ hwS) with ⟨hwx, hwy⟩
    exact Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hew, hwy⟩, hwx⟩
  exact (Finset.card_le_card hsub).trans (card_inter_neighborFinset_le_two_of_isTopologicallyPlanar
    hpl ((G.mem_neighborFinset x e).mpr hex) ((G.mem_neighborFinset x y).mpr hxy) hey)

/-- In a topologically planar graph `G`, any three pairwise distinct vertices `a, b, c` have at
most `2` common neighbors (since $K_{3,3}$ is not topologically planar). -/
theorem card_commonNeighbors_three_le_two_of_isTopologicallyPlanar
    {G : SimpleGraph V} [DecidableRel G.Adj] (hpl : G.IsTopologicallyPlanar)
    {a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (G.neighborFinset a ∩ G.neighborFinset b ∩ G.neighborFinset c).card ≤ 2 := by
  classical
  by_contra hlt
  have h3 : 3 ≤ (G.neighborFinset a ∩ G.neighborFinset b ∩ G.neighborFinset c).card := by omega
  obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq h3
  let eT : Fin 3 ≃ T := (Fintype.equivFinOfCardEq (by simp [hTcard])).symm
  let fL : Fin 3 → V
    | 0 => a
    | 1 => b
    | 2 => c
  let fR : Fin 3 → V := fun j ↦ (eT j).1
  have hmemT : ∀ j : Fin 3, G.Adj a (fR j) ∧ G.Adj b (fR j) ∧ G.Adj c (fR j) := fun j ↦ by
    have hj := Finset.mem_inter.mp (hTsub (eT j).2)
    have hj1 := Finset.mem_inter.mp hj.1
    exact ⟨(G.mem_neighborFinset _ _).mp hj1.1, (G.mem_neighborFinset _ _).mp hj1.2,
      (G.mem_neighborFinset _ _).mp hj.2⟩
  let φ : Fin 3 ⊕ Fin 3 → V := Sum.elim fL fR
  have hφ_inj : Function.Injective φ := by
    rintro (i | j) (i' | j') h
    · fin_cases i <;> fin_cases i'
      · rfl
      · exact (hab h).elim
      · exact (hac h).elim
      · exact (hab h.symm).elim
      · rfl
      · exact (hbc h).elim
      · exact (hac h.symm).elim
      · exact (hbc h.symm).elim
      · rfl
    · fin_cases i
      · exact ((hmemT j').1.ne h).elim
      · exact ((hmemT j').2.1.ne h).elim
      · exact ((hmemT j').2.2.ne h).elim
    · fin_cases i'
      · exact ((hmemT j).1.ne.symm h).elim
      · exact ((hmemT j).2.1.ne.symm h).elim
      · exact ((hmemT j).2.2.ne.symm h).elim
    · exact congrArg Sum.inr (eT.injective (Subtype.ext h))
  have hcopy : completeBipartiteGraph (Fin 3) (Fin 3) ⊑ G := by
    refine ⟨⟨⟨φ, ?_⟩, hφ_inj⟩⟩
    rintro (i | j) (i' | j') hadj
    · simp at hadj
    · fin_cases i
      · exact (hmemT j').1
      · exact (hmemT j').2.1
      · exact (hmemT j').2.2
    · fin_cases i'
      · exact (hmemT j).1.symm
      · exact (hmemT j).2.1.symm
      · exact (hmemT j).2.2.symm
    · simp at hadj
  exact not_isTopologicallyPlanar_completeBipartiteGraph_fin3 (hcopy.isTopologicallyPlanar hpl)

end OuterplanarNeighborhoods

section DegreeSumAndMinorCuts

variable {V : Type*} [Fintype V]

private lemma sum_dart_fst_eq_sum_degree_mul (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : V → ℕ) :
    ∑ d : G.Dart, f d.fst = ∑ v : V, G.degree v * f v := by
  classical
  have hfib : (∑ d : G.Dart, f d.fst) =
      ∑ v : V, ∑ _d ∈ Finset.univ.filter (fun d : G.Dart ↦ d.fst = v), f v :=
    (Finset.sum_fiberwise' Finset.univ (fun d : G.Dart ↦ d.fst) f).symm
  rw [hfib]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [Finset.sum_const, smul_eq_mul, G.dart_fst_fiber_card_eq_degree v]

private lemma sum_dart_snd_eq_sum_dart_fst (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : V → ℕ) :
    ∑ d : G.Dart, f d.snd = ∑ d : G.Dart, f d.fst := by
  refine Fintype.sum_equiv (Equiv.mk SimpleGraph.Dart.symm SimpleGraph.Dart.symm
    SimpleGraph.Dart.symm_symm SimpleGraph.Dart.symm_symm) _ _ fun d ↦ ?_
  rfl

/-- Edge-sum identity `∑_{xy ∈ E(G)} (d(x) + d(y)) = ∑_{x ∈ V(G)} d(x)^2`. -/
theorem sum_edgeFinset_degree_add_eq_sum_sq (G : SimpleGraph V) [DecidableRel G.Adj] :
    (∑ e ∈ G.edgeFinset,
      Sym2.lift ⟨fun u v ↦ G.degree u + G.degree v, fun _ _ ↦ add_comm _ _⟩ e) =
      ∑ v : V, G.degree v ^ 2 := by
  classical
  let g : Sym2 V → ℕ :=
    Sym2.lift ⟨fun u v ↦ G.degree u + G.degree v, fun _ _ ↦ add_comm _ _⟩
  have hdart_edge : ∑ d : G.Dart, g d.edge = 2 * ∑ e ∈ G.edgeFinset, g e := by
    have hfib : (∑ d : G.Dart, g d.edge) =
        ∑ e ∈ G.edgeFinset, ∑ _d ∈ Finset.univ.filter (fun d : G.Dart ↦ d.edge = e), g e := by
      have h0 := (Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := G.edgeFinset)
        (g := fun d : G.Dart ↦ d.edge)
        (fun (d : G.Dart) _ ↦ G.mem_edgeFinset.mpr d.edge_mem)
        (fun d : G.Dart ↦ g d.edge)).symm
      refine h0.trans (Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun d hd ↦ ?_)
      rw [(Finset.mem_filter.mp hd).2]
    rw [hfib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    rw [Finset.sum_const, smul_eq_mul, G.dart_edge_fiber_card e (G.mem_edgeFinset.mp he)]
  have hdart_deg : ∑ d : G.Dart, g d.edge = 2 * ∑ v : V, G.degree v ^ 2 := by
    have heq : (∑ d : G.Dart, g d.edge) = ∑ d : G.Dart, (G.degree d.fst + G.degree d.snd) := by
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      change g s(d.fst, d.snd) = G.degree d.fst + G.degree d.snd
      rfl
    have hfst : ∑ d : G.Dart, G.degree d.fst = ∑ v : V, G.degree v * G.degree v :=
      sum_dart_fst_eq_sum_degree_mul G (fun v ↦ G.degree v)
    have hsnd : ∑ d : G.Dart, G.degree d.snd = ∑ d : G.Dart, G.degree d.fst :=
      sum_dart_snd_eq_sum_dart_fst G (fun v ↦ G.degree v)
    rw [heq, Finset.sum_add_distrib]
    have hsum : ∑ x : G.Dart, G.degree x.fst + ∑ x : G.Dart, G.degree x.snd =
        2 * ∑ v : V, G.degree v ^ 2 := by
      rw [hsnd, hfst, ← two_mul]
      congr 1
      refine Finset.sum_congr rfl fun v _ ↦ (sq (G.degree v)).symm
    exact hsum
  dsimp only [g] at hdart_edge hdart_deg
  omega

/-- Degree-sum Cauchy–Schwarz edge bound: if `G.degree u + G.degree v ≤ M` on every edge
`u ~ v` of `G`, then `4 * G.edgeFinset.card ≤ M * Fintype.card V`. -/
theorem cauchy_schwarz_edge_bound (G : SimpleGraph V) [DecidableRel G.Adj] {M : ℕ}
    (hdeg : ∀ u v : V, G.Adj u v → G.degree u + G.degree v ≤ M) :
    4 * G.edgeFinset.card ≤ M * Fintype.card V := by
  have hdart_sum : ∑ d : G.Dart, (G.degree d.fst + G.degree d.snd) ≤ Fintype.card G.Dart * M := by
    calc
      ∑ d : G.Dart, (G.degree d.fst + G.degree d.snd) ≤ ∑ _d : G.Dart, M :=
        Finset.sum_le_sum fun d _ ↦ hdeg d.fst d.snd d.adj
      _ = Fintype.card G.Dart * M := by simp
  have hfst : ∑ d : G.Dart, G.degree d.fst = ∑ v : V, G.degree v * G.degree v :=
    sum_dart_fst_eq_sum_degree_mul G (fun v ↦ G.degree v)
  have hsnd : ∑ d : G.Dart, G.degree d.snd = ∑ d : G.Dart, G.degree d.fst :=
    sum_dart_snd_eq_sum_dart_fst G (fun v ↦ G.degree v)
  rw [Finset.sum_add_distrib] at hdart_sum
  have hsq_sum : ∑ v : V, G.degree v ^ 2 ≤ G.edgeFinset.card * M := by
    have hmul : 2 * ∑ v : V, G.degree v ^ 2 ≤ 2 * (G.edgeFinset.card * M) := by
      calc
        2 * ∑ v : V, G.degree v ^ 2 = ∑ v : V, G.degree v * G.degree v +
            ∑ v : V, G.degree v * G.degree v := by
          rw [two_mul]
          congr 1 <;> exact Finset.sum_congr rfl fun v _ ↦ sq (G.degree v)
        _ = ∑ x : G.Dart, G.degree x.fst + ∑ x : G.Dart, G.degree x.snd := by
          rw [hsnd, hfst]
        _ ≤ Fintype.card G.Dart * M := hdart_sum
        _ = 2 * (G.edgeFinset.card * M) := by
          rw [G.dart_card_eq_twice_card_edges]; ring
    omega
  have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun v ↦ G.degree v)
  rw [Finset.card_univ, G.sum_degrees_eq_twice_card_edges] at hcs
  by_cases he : G.edgeFinset.card = 0
  · rw [he, mul_zero]; exact Nat.zero_le _
  · have hpos : 0 < G.edgeFinset.card := Nat.pos_of_ne_zero he
    have hmul_le : G.edgeFinset.card * (4 * G.edgeFinset.card) ≤
        G.edgeFinset.card * (M * Fintype.card V) := by
      calc
        G.edgeFinset.card * (4 * G.edgeFinset.card) = (2 * G.edgeFinset.card) ^ 2 := by ring
        _ ≤ Fintype.card V * ∑ v : V, G.degree v ^ 2 := hcs
        _ ≤ Fintype.card V * (G.edgeFinset.card * M) := Nat.mul_le_mul_left _ hsq_sum
        _ = G.edgeFinset.card * (M * Fintype.card V) := by ring
    exact Nat.le_of_mul_le_mul_left hmul_le hpos

omit [Fintype V] in
/-- $K_{3,3}$-minor bridge/cut bound: if `x ≠ y` both dominate a set `A` (`x ∉ A`, `y ∉ A`), and
`D` is a vertex set inducing a connected subgraph disjoint from `insert x (insert y A)`, then `D`
is adjacent to at most `2` vertices of `A` in any topologically planar graph `G`. -/
theorem card_common_adj_component_le_two {G : SimpleGraph V}
    (hpl : G.IsTopologicallyPlanar) {x y : V} (hxy : x ≠ y) {A : Finset V}
    (hxA : x ∉ A) (hyA : y ∉ A) (hAx : ∀ a ∈ A, G.Adj x a) (hAy : ∀ a ∈ A, G.Adj y a)
    {D : Set V} [DecidablePred fun a : V ↦ ∃ d ∈ D, G.Adj d a]
    (hDconn : (G.induce D).Connected) (hxD : x ∉ D) (hyD : y ∉ D) (hAD : ∀ a ∈ A, a ∉ D) :
    (A.filter fun a ↦ ∃ d ∈ D, G.Adj d a).card ≤ 2 := by
  by_contra hlt
  have h3 : 3 ≤ (A.filter fun a ↦ ∃ d ∈ D, G.Adj d a).card := by omega
  obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq h3
  classical
  let eT : Fin 3 ≃ T := (Fintype.equivFinOfCardEq (by simp [hTcard])).symm
  let B : Fin 3 ⊕ Fin 3 → Set V
    | .inl 0 => {x}
    | .inl 1 => {y}
    | .inl 2 => D
    | .inr j => {(eT j).1}
  have hsing_conn : ∀ v : V, (G.induce ({v} : Set V)).Connected := fun v ↦ by
    rw [SimpleGraph.connected_iff]
    refine ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ ?_, ⟨⟨v, Set.mem_singleton v⟩⟩⟩
    rw [Set.mem_singleton_iff] at ha hb
    subst ha hb
    exact SimpleGraph.Reachable.refl _
  have hT_spec : ∀ j : Fin 3, (eT j).1 ∈ A ∧ ∃ d ∈ D, G.Adj d (eT j).1 := fun j ↦ by
    exact Finset.mem_filter.mp (hTsub (eT j).2)
  have hminor : IsMinor (completeBipartiteGraph (Fin 3) (Fin 3)) G := by
    rw [isMinor_iff]
    refine ⟨B, (isMinorModel_iff _ _ _).mpr ⟨?_, ?_, ?_, ?_⟩⟩
    · rintro (i | j)
      · fin_cases i
        · exact Set.singleton_nonempty x
        · exact Set.singleton_nonempty y
        · obtain ⟨d, hd⟩ := hDconn.nonempty
          exact ⟨d, hd⟩
      · exact Set.singleton_nonempty _
    · rintro (i | j)
      · fin_cases i
        · exact hsing_conn x
        · exact hsing_conn y
        · simpa [B] using hDconn
      · exact hsing_conn _
    · intro u v huv
      rw [Set.disjoint_left]
      intro z hzu hzv
      rcases u with i | j <;> rcases v with i' | j'
      · fin_cases i <;> fin_cases i'
        · exact huv rfl
        · rw [Set.mem_singleton_iff] at hzu hzv; exact hxy (hzu.symm.trans hzv)
        · rw [Set.mem_singleton_iff] at hzu; exact hxD (hzu ▸ hzv)
        · rw [Set.mem_singleton_iff] at hzu hzv; exact hxy (hzv.symm.trans hzu)
        · exact huv rfl
        · rw [Set.mem_singleton_iff] at hzu; exact hyD (hzu ▸ hzv)
        · rw [Set.mem_singleton_iff] at hzv; exact hxD (hzv ▸ hzu)
        · rw [Set.mem_singleton_iff] at hzv; exact hyD (hzv ▸ hzu)
        · exact huv rfl
      · fin_cases i <;> rw [Set.mem_singleton_iff] at hzv
        · rw [Set.mem_singleton_iff] at hzu
          exact hxA ((hzu.symm.trans hzv) ▸ (hT_spec j').1)
        · rw [Set.mem_singleton_iff] at hzu
          exact hyA ((hzu.symm.trans hzv) ▸ (hT_spec j').1)
        · exact hAD _ (hT_spec j').1 (hzv ▸ hzu)
      · fin_cases i' <;> rw [Set.mem_singleton_iff] at hzu
        · rw [Set.mem_singleton_iff] at hzv
          exact hxA ((hzv.symm.trans hzu) ▸ (hT_spec j).1)
        · rw [Set.mem_singleton_iff] at hzv
          exact hyA ((hzv.symm.trans hzu) ▸ (hT_spec j).1)
        · exact hAD _ (hT_spec j).1 (hzu ▸ hzv)
      · rw [Set.mem_singleton_iff] at hzu hzv
        exact huv (congrArg Sum.inr (eT.injective (Subtype.ext (hzu.symm.trans hzv))))
    · intro u v huv
      have hpair : ∀ (i : Fin 3) (j : Fin 3),
          ∃ p ∈ B (Sum.inl i), ∃ q ∈ B (Sum.inr j), G.Adj p q := by
        intro i j
        fin_cases i
        · exact ⟨x, Set.mem_singleton x, (eT j).1, Set.mem_singleton _, hAx _ (hT_spec j).1⟩
        · exact ⟨y, Set.mem_singleton y, (eT j).1, Set.mem_singleton _, hAy _ (hT_spec j).1⟩
        · obtain ⟨d, hdD, hda⟩ := (hT_spec j).2
          exact ⟨d, by simpa [B] using hdD, (eT j).1, Set.mem_singleton _, hda⟩
      rcases u with i | j <;> rcases v with i' | j'
      · simp at huv
      · exact hpair i j'
      · obtain ⟨p, hp, q, hq, hpq⟩ := hpair i' j
        exact ⟨q, hq, p, hp, hpq.symm⟩
      · simp at huv
  exact hpl.not_isMinor_completeBipartiteGraph_fin3 hminor

end DegreeSumAndMinorCuts

section PlanarExtremalBridges

/-- Real-valued upper-bound bridge for `doubleStar a b`: if every `(doubleStar a b)`-free
topologically planar graph on `Fin n` has `(G.edgeFinset.card : ℝ) ≤ B`, then
`(planarExtremalNumber n (doubleStar a b) : ℝ) ≤ B`. -/
theorem planarExtremalNumber_doubleStar_le_real {n a b : ℕ} {B : ℝ}
    (hbound : ∀ G : SimpleGraph (Fin n), [DecidableRel G.Adj] →
      G.IsTopologicallyPlanar → (doubleStar a b).Free G → (G.edgeFinset.card : ℝ) ≤ B) :
    (planarExtremalNumber n (doubleStar a b) : ℝ) ≤ B := by
  classical
  have hbot_free : (doubleStar a b).Free (⊥ : SimpleGraph (Fin n)) := fun ⟨f⟩ ↦
    (f.toHom.map_adj (by simp : (doubleStar a b).Adj (.inl none) (.inr none))).elim
  obtain ⟨G, hGext, hedge⟩ := exists_isPlanarExtremal (n := n) (H := doubleStar a b)
    ⟨⊥, isOuterplanar_bot.isTopologicallyPlanar, hbot_free⟩
  rw [← hedge, ← G.coe_edgeFinset, Set.ncard_coe_finset]
  exact hbound G hGext.1 hGext.2.1

/-- Real-valued lower-bound witness principle from `edgeFinset.card`. -/
theorem real_le_planarExtremalNumber_of_exists {V W : Type*} [Fintype V]
    {n : ℕ} {x : ℝ} {G : SimpleGraph V} [DecidableRel G.Adj] {H : SimpleGraph W}
    (hcard : Fintype.card V = n) (hpl : G.IsTopologicallyPlanar) (hfree : H.Free G)
    (hx : x ≤ (G.edgeFinset.card : ℝ)) :
    x ≤ (planarExtremalNumber n H : ℝ) := by
  have hle : G.edgeFinset.card ≤ planarExtremalNumber n H := by
    rw [← hcard]
    exact card_edgeFinset_le_planarExtremalNumber hpl hfree
  exact hx.trans (by exact_mod_cast hle)

end PlanarExtremalBridges

end Papers.arxiv_2110_10515
