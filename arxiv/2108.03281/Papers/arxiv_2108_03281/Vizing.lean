module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rebekah Herrman, Lorna Treffert, James
   Ostrowski, Phillip C. Lotshaw, Travis S. Humble, George Siopsis, "Globally optimizing QAOA
   circuit depth for constrained optimization problems", arXiv:2108.03281,
   https://arxiv.org/abs/2108.03281. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import PaperLib.Combinatorics.Hypergraph.Defs
public import PaperLib.Combinatorics.Hypergraph.TreeLike
public import TauCeti.Combinatorics.SimpleGraph.Coloring.Edge

import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-!
# Vizing's Theorem and Hypergraph Edge-Coloring Bridge

Unconditional proof of Vizing's edge-coloring theorem (`vizing1964estimate`, cited in
`arXiv:2108.03281` Sec. 1 and Sec. 2.3.1, `main.tex:97, 180`) on finite simple graphs under
standard Lean axioms, together with the chromatic-index bridge between `SimpleGraph.chromaticIndex`
(from `TauCeti`) and `Hypergraph.lineGraph.chromaticNumber` (from `PaperLib`) on
`SimpleGraph.toHypergraph`.

## Main results

- `Papers.arxiv_2108_03281.maxDegree_le_of_edgeColorable`: every `k`-edge-colorable finite simple
  graph has `G.maxDegree ≤ k`.
- `Papers.arxiv_2108_03281.edgeColorable_maxDegree_add_one`: Vizing's theorem — every finite
  simple graph is `(G.maxDegree + 1)`-edge-colorable.
- `Papers.arxiv_2108_03281.chromaticIndex_eq_maxDegree_or_succ`: the chromatic index of a finite
  simple graph is either `G.maxDegree` or `G.maxDegree + 1`.
- `Papers.arxiv_2108_03281.toHypergraph_chromaticIndex_eq`: bridging
  `hypergraphChromaticIndex G.toHypergraph` with `G.chromaticIndex`.
-/

public section

namespace Papers.arxiv_2108_03281

open Finset SimpleGraph
open scoped Hypergraph

section Vizing

variable {V : Type*}

private theorem edgeColoring_congr {k : ℕ} {G : SimpleGraph V} (c : G.EdgeColoring (Fin k))
    {u₁ u₂ v₁ v₂ : V} (hu : u₁ = u₂) (hv : v₁ = v₂) (h₁ : G.Adj u₁ v₁) (h₂ : G.Adj u₂ v₂) :
    c ⟨s(u₁, v₁), h₁⟩ = c ⟨s(u₂, v₂), h₂⟩ := by
  subst hu; subst hv; rfl

private theorem edgeColoring_symm {k : ℕ} {G : SimpleGraph V} (c : G.EdgeColoring (Fin k))
    {u v : V} (h : G.Adj u v) :
    c ⟨s(v, u), h.symm⟩ = c ⟨s(u, v), h⟩ :=
  congrArg c (Subtype.ext Sym2.eq_swap)

/-- If a finite simple graph admits a proper `k`-edge-coloring, then every vertex has degree at most
`k`. -/
theorem degree_le_of_edgeColorable [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    (hc : G.EdgeColorable k) (v : V) : G.degree v ≤ k := by
  classical
  obtain ⟨c⟩ := hc
  let f : G.neighborFinset v → Fin k :=
    fun w ↦ c ⟨s(v, w.1), (G.mem_neighborFinset v w.1).1 w.2⟩
  have hf : Function.Injective f := by
    intro w₁ w₂ hEq
    by_contra hne
    have hval : w₁.1 ≠ w₂.1 := fun h ↦ hne (Subtype.ext h)
    have hadj₁ : G.Adj v w₁.1 := (G.mem_neighborFinset v w₁.1).1 w₁.2
    have hadj₂ : G.Adj v w₂.1 := (G.mem_neighborFinset v w₂.1).1 w₂.2
    have hene : (⟨s(v, w₁.1), hadj₁⟩ : G.edgeSet) ≠ ⟨s(v, w₂.1), hadj₂⟩ := by
      intro h
      have hsym : s(v, w₁.1) = s(v, w₂.1) := congrArg Subtype.val h
      rcases Sym2.eq_iff.1 hsym with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact hval h2
      · exact hadj₂.ne h1
    exact SimpleGraph.EdgeColoring.ne_of_mem c hene
      (Sym2.mem_mk_left v w₁.1) (Sym2.mem_mk_left v w₂.1) hEq
  have hcard : Fintype.card (G.neighborFinset v) ≤ Fintype.card (Fin k) :=
    Fintype.card_le_of_injective f hf
  rw [Fintype.card_coe, G.card_neighborFinset_eq_degree v, Fintype.card_fin] at hcard
  exact hcard

/-- If a finite simple graph admits a proper `k`-edge-coloring, then `G.maxDegree ≤ k`. -/
theorem maxDegree_le_of_edgeColorable [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    (hc : G.EdgeColorable k) : G.maxDegree ≤ k :=
  G.maxDegree_le_of_forall_degree_le k (degree_le_of_edgeColorable hc)

/-- A color `a` is free (unused) at vertex `v` under a proper edge-coloring `c` of `G`. -/
private def IsFreeColor {k : ℕ} (G : SimpleGraph V) (c : G.EdgeColoring (Fin k))
    (v : V) (a : Fin k) : Prop :=
  ∀ (w : V) (h : G.Adj v w), c ⟨s(v, w), h⟩ ≠ a

private theorem exists_freeColor [Fintype V] {k : ℕ} {G : SimpleGraph V} [DecidableRel G.Adj]
    (c : G.EdgeColoring (Fin (k + 1))) (v : V) (hdeg : G.degree v ≤ k) :
    ∃ a : Fin (k + 1), IsFreeColor G c v a := by
  classical
  let used : Finset (Fin (k + 1)) :=
    (G.neighborFinset v).attach.image fun w ↦
      c ⟨s(v, w.1), G.mem_edgeSet.2 ((G.mem_neighborFinset v w.1).1 w.2)⟩
  have hcard : used.card ≤ k := by
    calc used.card ≤ (G.neighborFinset v).attach.card := Finset.card_image_le
      _ = (G.neighborFinset v).card := Finset.card_attach
      _ = G.degree v := G.card_neighborFinset_eq_degree v
      _ ≤ k := hdeg
  have hlt : used.card < (Finset.univ : Finset (Fin (k + 1))).card := by
    simpa using Nat.lt_succ_of_le hcard
  obtain ⟨a, _, ha⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  refine ⟨a, fun w hw hEq ↦ ha ?_⟩
  refine Finset.mem_image.2 ⟨⟨w, (G.mem_neighborFinset v w).2 hw⟩, Finset.mem_attach _ _, hEq⟩

private theorem exists_adj_of_not_isFreeColor {k : ℕ} {G : SimpleGraph V}
    {c : G.EdgeColoring (Fin k)} {v : V} {a : Fin k} (h : ¬ IsFreeColor G c v a) :
    ∃ (w : V) (hw : G.Adj v w), c ⟨s(v, w), hw⟩ = a := by
  unfold IsFreeColor at h
  push Not at h
  exact h

private theorem eq_of_color_eq {k : ℕ} {G : SimpleGraph V} {c : G.EdgeColoring (Fin k)}
    {v w₁ w₂ : V} {h₁ : G.Adj v w₁} {h₂ : G.Adj v w₂}
    (hEq : c ⟨s(v, w₁), h₁⟩ = c ⟨s(v, w₂), h₂⟩) : w₁ = w₂ := by
  by_contra hne
  have hene : (⟨s(v, w₁), h₁⟩ : G.edgeSet) ≠ ⟨s(v, w₂), h₂⟩ := by
    intro h
    have hsym : s(v, w₁) = s(v, w₂) := congrArg Subtype.val h
    rcases Sym2.eq_iff.1 hsym with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact hne h2
    · exact h₂.ne h1
  exact SimpleGraph.EdgeColoring.ne_of_mem c hene
    (Sym2.mem_mk_left v w₁) (Sym2.mem_mk_left v w₂) hEq

/-- The two-color Kempe subgraph induced by edges of colors `a` and `b`. -/
private def kempeGraph {k : ℕ} (G : SimpleGraph V) (c : G.EdgeColoring (Fin k))
    (a b : Fin k) : SimpleGraph V where
  Adj u v := ∃ h : G.Adj u v, c ⟨s(u, v), h⟩ = a ∨ c ⟨s(u, v), h⟩ = b
  symm := ⟨fun u v ⟨h, hc⟩ ↦ by
    refine ⟨h.symm, ?_⟩
    have hsym : (⟨s(v, u), h.symm⟩ : G.edgeSet) = ⟨s(u, v), h⟩ := Subtype.ext Sym2.eq_swap
    rwa [hsym]⟩
  loopless := ⟨fun u ⟨h, _⟩ ↦ G.loopless.irrefl u h⟩

private theorem kempeGraph_degree_le_two [Fintype V] {k : ℕ} (G : SimpleGraph V)
    (c : G.EdgeColoring (Fin k)) (a b : Fin k)
    [DecidableRel (kempeGraph G c a b).Adj] (v : V) :
    (kempeGraph G c a b).degree v ≤ 2 := by
  classical
  let H := kempeGraph G c a b
  let S_a : Finset V := (H.neighborFinset v).filter fun w ↦
    ∃ h : G.Adj v w, c ⟨s(v, w), h⟩ = a
  let S_b : Finset V := (H.neighborFinset v).filter fun w ↦
    ∃ h : G.Adj v w, c ⟨s(v, w), h⟩ = b
  have hsub : H.neighborFinset v ⊆ S_a ∪ S_b := by
    intro w hw
    obtain ⟨h, hc⟩ := (H.mem_neighborFinset v w).1 hw
    rw [Finset.mem_union]
    rcases hc with hca | hcb
    · exact Or.inl (Finset.mem_filter.2 ⟨hw, h, hca⟩)
    · exact Or.inr (Finset.mem_filter.2 ⟨hw, h, hcb⟩)
  have hcard_a : S_a.card ≤ 1 := Finset.card_le_one.2 fun w₁ hw₁ w₂ hw₂ ↦ by
    obtain ⟨h₁, hc₁⟩ := (Finset.mem_filter.1 hw₁).2
    obtain ⟨h₂, hc₂⟩ := (Finset.mem_filter.1 hw₂).2
    exact eq_of_color_eq (hc₁.trans hc₂.symm)
  have hcard_b : S_b.card ≤ 1 := Finset.card_le_one.2 fun w₁ hw₁ w₂ hw₂ ↦ by
    obtain ⟨h₁, hc₁⟩ := (Finset.mem_filter.1 hw₁).2
    obtain ⟨h₂, hc₂⟩ := (Finset.mem_filter.1 hw₂).2
    exact eq_of_color_eq (hc₁.trans hc₂.symm)
  calc H.degree v = (H.neighborFinset v).card := (H.card_neighborFinset_eq_degree v).symm
    _ ≤ (S_a ∪ S_b).card := Finset.card_le_card hsub
    _ ≤ S_a.card + S_b.card := Finset.card_union_le S_a S_b
    _ ≤ 1 + 1 := Nat.add_le_add hcard_a hcard_b

private theorem kempeGraph_degree_le_one_of_free [Fintype V] {k : ℕ} {G : SimpleGraph V}
    {c : G.EdgeColoring (Fin k)} {a b : Fin k}
    [DecidableRel (kempeGraph G c a b).Adj] {v : V}
    (hfree : IsFreeColor G c v a ∨ IsFreeColor G c v b) :
    (kempeGraph G c a b).degree v ≤ 1 := by
  let H := kempeGraph G c a b
  rw [← H.card_neighborFinset_eq_degree v]
  refine Finset.card_le_one.2 fun w₁ hw₁ w₂ hw₂ ↦ ?_
  obtain ⟨h₁, hc₁⟩ := (H.mem_neighborFinset v w₁).1 hw₁
  obtain ⟨h₂, hc₂⟩ := (H.mem_neighborFinset v w₂).1 hw₂
  rcases hfree with hfa | hfb
  · have hb₁ : c ⟨s(v, w₁), h₁⟩ = b := hc₁.resolve_left (hfa w₁ h₁)
    have hb₂ : c ⟨s(v, w₂), h₂⟩ = b := hc₂.resolve_left (hfa w₂ h₂)
    exact eq_of_color_eq (hb₁.trans hb₂.symm)
  · have ha₁ : c ⟨s(v, w₁), h₁⟩ = a := hc₁.resolve_right (hfb w₁ h₁)
    have ha₂ : c ⟨s(v, w₂), h₂⟩ = a := hc₂.resolve_right (hfb w₂ h₂)
    exact eq_of_color_eq (ha₁.trans ha₂.symm)

/-- In a finite simple graph of maximum degree at most `2`, no connected component can contain
three pairwise distinct vertices of degree at most `1`. -/
private theorem not_three_low_degree_in_component [Fintype V] {H : SimpleGraph V}
    [DecidableRel H.Adj] (hmax : ∀ v, H.degree v ≤ 2) {u₁ u₂ u₃ : V}
    (h12 : u₁ ≠ u₂) (h13 : u₁ ≠ u₃) (h23 : u₂ ≠ u₃)
    (hr12 : H.Reachable u₁ u₂) (hr13 : H.Reachable u₁ u₃)
    (hd1 : H.degree u₁ ≤ 1) (hd2 : H.degree u₂ ≤ 1) (hd3 : H.degree u₃ ≤ 1) : False := by
  classical
  let S : Set V := {v : V | H.Reachable u₁ v}
  let HC : SimpleGraph S := H.induce S
  let _ : Nonempty S := ⟨⟨u₁, SimpleGraph.Reachable.refl u₁⟩⟩
  have hconn : HC.Connected := by
    refine ⟨fun x y ↦ ?_⟩
    have hxy : H.Reachable x.1 y.1 := x.2.symm.trans y.2
    obtain ⟨p⟩ := hxy
    have hmem : ∀ v ∈ p.support, v ∈ S := fun v hv ↦
      x.2.trans (p.takeUntil v hv).reachable
    exact ⟨p.induce S hmem⟩
  have hdeg_eq : ∀ v : S, HC.degree v = H.degree v.1 := by
    intro v
    rw [← HC.card_neighborFinset_eq_degree, ← H.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun (w : S) _ ↦ w.1) ?_ ?_ ?_
    · intro w hw
      exact (H.mem_neighborFinset v.1 w.1).2 ((HC.mem_neighborFinset v w).1 hw)
    · intro w₁ _ w₂ _ hEq
      exact Subtype.ext hEq
    · intro w hw
      have hadj : H.Adj v.1 w := (H.mem_neighborFinset v.1 w).1 hw
      have hwS : w ∈ S := v.2.trans hadj.reachable
      exact ⟨⟨w, hwS⟩, (HC.mem_neighborFinset v ⟨w, hwS⟩).2 hadj, rfl⟩
  have htree := hconn.card_vert_le_card_edgeSet_add_one
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at htree
  have hedge_card : Fintype.card HC.edgeSet = HC.edgeFinset.card := by
    simp [SimpleGraph.edgeFinset]
  rw [hedge_card] at htree
  have hhand := HC.sum_degrees_eq_twice_card_edges
  have hsum_deficit : ∑ v : S, (2 - HC.degree v) ≤ 2 := by
    have hle : ∀ v ∈ (Finset.univ : Finset S), HC.degree v ≤ 2 := fun v _ ↦ by
      rw [hdeg_eq v]; exact hmax v.1
    have hadd : ∑ v : S, (2 - HC.degree v) + ∑ v : S, HC.degree v = 2 * Fintype.card S := by
      rw [← Finset.sum_add_distrib]
      have hconst : ∀ v ∈ (Finset.univ : Finset S), (2 - HC.degree v) + HC.degree v = 2 :=
        fun v hv ↦ Nat.sub_add_cancel (hle v hv)
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
    omega
  let x₁ : S := ⟨u₁, SimpleGraph.Reachable.refl u₁⟩
  let x₂ : S := ⟨u₂, hr12⟩
  let x₃ : S := ⟨u₃, hr13⟩
  let T : Finset S := {x₁, x₂, x₃}
  have hx12 : x₁ ≠ x₂ := fun h ↦ h12 (congrArg Subtype.val h)
  have hx13 : x₁ ≠ x₃ := fun h ↦ h13 (congrArg Subtype.val h)
  have hx23 : x₂ ≠ x₃ := fun h ↦ h23 (congrArg Subtype.val h)
  have hT_card : T.card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair hx23]
    simp [hx12, hx13]
  have hT_le : ∑ v ∈ T, (2 - HC.degree v) ≤ ∑ v : S, (2 - HC.degree v) :=
    Finset.sum_le_univ_sum_of_nonneg (fun _ ↦ Nat.zero_le _)
  have hT_ge : 3 ≤ ∑ v ∈ T, (2 - HC.degree v) := by
    have h1 : ∀ v ∈ T, 1 ≤ 2 - HC.degree v := by
      intro v hv
      simp only [T, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl
      · rw [hdeg_eq]; change 1 ≤ 2 - H.degree u₁; omega
      · rw [hdeg_eq]; change 1 ≤ 2 - H.degree u₂; omega
      · rw [hdeg_eq]; change 1 ≤ 2 - H.degree u₃; omega
    calc 3 = ∑ _v ∈ T, 1 := by simp [hT_card]
      _ ≤ ∑ v ∈ T, (2 - HC.degree v) := Finset.sum_le_sum h1
  omega

/-- Swap colors `a` and `b` on the `(a, b)`-Kempe component of vertex `x`. -/
private noncomputable def swapOnComponent {k : ℕ} (G : SimpleGraph V)
    (c : G.EdgeColoring (Fin k)) (a b : Fin k) (x : V) : G.EdgeColoring (Fin k) := by
  classical
  let H := kempeGraph G c a b
  let col : G.edgeSet → Fin k := fun e ↦
    if (∃ u ∈ (e : Sym2 V), H.Reachable x u) then Equiv.swap a b (c e) else c e
  refine EdgeColoring.mk col ?_
  intro e₁ e₂ w hne hw₁ hw₂
  have hswap_iff : ∀ e : G.edgeSet, w ∈ (e : Sym2 V) →
      (c e = a ∨ c e = b) →
      ((∃ u ∈ (e : Sym2 V), H.Reachable x u) ↔ H.Reachable x w) := by
    intro e hwe hce
    constructor
    · rintro ⟨u, hue, hxu⟩
      by_cases huw : u = w
      · exact huw ▸ hxu
      · obtain ⟨z, hz⟩ := Sym2.mem_iff_exists.1 hwe
        have hzu : z = u := by
          rw [hz] at hue
          rcases Sym2.mem_iff.1 hue with h1 | h2
          · exact (huw h1).elim
          · exact h2.symm
        have he_eq : e.1 = s(u, w) := by rw [hz, hzu, Sym2.eq_swap]
        have hadj_uw : G.Adj u w := G.mem_edgeSet.1 (he_eq ▸ e.2)
        have hcol_uw : c ⟨s(u, w), hadj_uw⟩ = c e := congrArg c (Subtype.ext he_eq.symm)
        exact hxu.trans (SimpleGraph.Adj.reachable ⟨hadj_uw, hcol_uw.symm ▸ hce⟩)
    · exact fun hxw ↦ ⟨w, hwe, hxw⟩
  have hcol_eval : ∀ e : G.edgeSet, w ∈ (e : Sym2 V) →
      col e = if H.Reachable x w then Equiv.swap a b (c e) else c e := by
    intro e hwe
    simp only [col]
    by_cases hce : c e = a ∨ c e = b
    · rw [if_congr (hswap_iff e hwe hce) rfl rfl]
    · push Not at hce
      have hfix : Equiv.swap a b (c e) = c e := Equiv.swap_apply_of_ne_of_ne hce.1 hce.2
      simp [hfix]
  rw [hcol_eval e₁ hw₁, hcol_eval e₂ hw₂]
  have hcne : c e₁ ≠ c e₂ := SimpleGraph.EdgeColoring.ne_of_mem c hne hw₁ hw₂
  split_ifs
  · exact (Equiv.swap a b).injective.ne hcne
  · exact hcne

private theorem swapOnComponent_apply_of_reachable {k : ℕ} (G : SimpleGraph V)
    (c : G.EdgeColoring (Fin k)) (a b : Fin k) {x u v : V} (h : G.Adj u v)
    (hreach : (kempeGraph G c a b).Reachable x u) :
    swapOnComponent G c a b x ⟨s(u, v), h⟩ = Equiv.swap a b (c ⟨s(u, v), h⟩) := by
  simp [swapOnComponent, hreach]

private theorem swapOnComponent_apply_of_not_reachable {k : ℕ} (G : SimpleGraph V)
    (c : G.EdgeColoring (Fin k)) (a b : Fin k) {x u v : V} (h : G.Adj u v)
    (hnot : ¬ (kempeGraph G c a b).Reachable x u) :
    swapOnComponent G c a b x ⟨s(u, v), h⟩ = c ⟨s(u, v), h⟩ := by
  by_cases hcol : c ⟨s(u, v), h⟩ = a ∨ c ⟨s(u, v), h⟩ = b
  · have hnotv : ¬ (kempeGraph G c a b).Reachable x v := fun hxv ↦
      hnot (hxv.trans (SimpleGraph.Adj.reachable (SimpleGraph.Adj.symm (G := kempeGraph G c a b)
        ⟨h, hcol⟩)))
    simp [swapOnComponent, hnot, hnotv]
  · push Not at hcol
    have hfix : Equiv.swap a b (c ⟨s(u, v), h⟩) = c ⟨s(u, v), h⟩ :=
      Equiv.swap_apply_of_ne_of_ne hcol.1 hcol.2
    simp [swapOnComponent, hfix]

private theorem isFreeColor_swapOnComponent_of_reachable {k : ℕ} {G : SimpleGraph V}
    {c : G.EdgeColoring (Fin k)} {a b : Fin k} {x v : V} {d : Fin k}
    (hreach : (kempeGraph G c a b).Reachable x v)
    (hfree : IsFreeColor G c v (Equiv.swap a b d)) :
    IsFreeColor G (swapOnComponent G c a b x) v d := by
  intro w hw hEq
  rw [swapOnComponent_apply_of_reachable G c a b hw hreach] at hEq
  exact hfree w hw (by rw [← hEq, Equiv.swap_apply_self])

private theorem isFreeColor_swapOnComponent_of_not_reachable {k : ℕ} {G : SimpleGraph V}
    {c : G.EdgeColoring (Fin k)} {a b : Fin k} {x v : V} {d : Fin k}
    (hnot : ¬ (kempeGraph G c a b).Reachable x v) (hfree : IsFreeColor G c v d) :
    IsFreeColor G (swapOnComponent G c a b x) v d := by
  intro w hw hEq
  rw [swapOnComponent_apply_of_not_reachable G c a b hw hnot] at hEq
  exact hfree w hw hEq

/-- Recolor a single edge `s(x, y)` of `G'` to a color `d` that is free at both `x` and `y`. -/
private noncomputable def recolorEdge {k : ℕ} {G' : SimpleGraph V}
    (c : G'.EdgeColoring (Fin k)) {x y : V} (_hxy : G'.Adj x y) (d : Fin k)
    (hfx : IsFreeColor G' c x d) (hfy : IsFreeColor G' c y d) :
    G'.EdgeColoring (Fin k) := by
  classical
  refine EdgeColoring.mk (fun e ↦ if e.1 = s(x, y) then d else c e) ?_
  intro e₁ e₂ w hne hw₁ hw₂
  have hfree_at : ∀ e : G'.edgeSet, w ∈ (e : Sym2 V) → e.1 ≠ s(x, y) →
      w ∈ s(x, y) → c e ≠ d := by
    intro e hwe _ hwxy
    rcases Sym2.mem_iff.1 hwxy with hwx | hwy
    · obtain ⟨u, hu⟩ := Sym2.mem_iff_exists.1 hwe
      rw [hwx] at hu
      have hadj : G'.Adj x u := G'.mem_edgeSet.1 (hu ▸ e.2)
      have hce : c e = c ⟨s(x, u), hadj⟩ := congrArg c (Subtype.ext hu)
      rw [hce]; exact hfx u hadj
    · obtain ⟨u, hu⟩ := Sym2.mem_iff_exists.1 hwe
      rw [hwy] at hu
      have hadj : G'.Adj y u := G'.mem_edgeSet.1 (hu ▸ e.2)
      have hce : c e = c ⟨s(y, u), hadj⟩ := congrArg c (Subtype.ext hu)
      rw [hce]; exact hfy u hadj
  by_cases h1 : e₁.1 = s(x, y) <;> by_cases h2 : e₂.1 = s(x, y) <;>
    simp only [h1, h2, ↓reduceIte]
  · exact (hne (Subtype.ext (h1.trans h2.symm))).elim
  · exact (hfree_at e₂ hw₂ h2 (h1 ▸ hw₁)).symm
  · exact hfree_at e₁ hw₁ h1 (h2 ▸ hw₂)
  · exact SimpleGraph.EdgeColoring.ne_of_mem c hne hw₁ hw₂

private theorem recolorEdge_apply_eq {k : ℕ} {G' : SimpleGraph V}
    (c : G'.EdgeColoring (Fin k)) {x y : V} (hxy : G'.Adj x y) (d : Fin k)
    (hfx : IsFreeColor G' c x d) (hfy : IsFreeColor G' c y d)
    {e : G'.edgeSet} (he : e.1 = s(x, y)) :
    recolorEdge c hxy d hfx hfy e = d := by
  simp [recolorEdge, he]

private theorem recolorEdge_apply_ne {k : ℕ} {G' : SimpleGraph V}
    (c : G'.EdgeColoring (Fin k)) {x y : V} (hxy : G'.Adj x y) (d : Fin k)
    (hfx : IsFreeColor G' c x d) (hfy : IsFreeColor G' c y d)
    {e : G'.edgeSet} (he : e.1 ≠ s(x, y)) :
    recolorEdge c hxy d hfx hfy e = c e := by
  simp [recolorEdge, he]

/-- Add one missing edge `s(x, y)` with a color `d` free at both endpoints in `G.deleteEdges`. -/
private noncomputable def extendColoring {k : ℕ} {G : SimpleGraph V} {x y : V}
    (c : (G.deleteEdges {s(x, y)}).EdgeColoring (Fin k)) (d : Fin k)
    (hfx : IsFreeColor (G.deleteEdges {s(x, y)}) c x d)
    (hfy : IsFreeColor (G.deleteEdges {s(x, y)}) c y d) :
    G.EdgeColoring (Fin k) := by
  classical
  let G' := G.deleteEdges {s(x, y)}
  have hmem' : ∀ (e : G.edgeSet), e.1 ≠ s(x, y) → e.1 ∈ G'.edgeSet := fun e hnot ↦ by
    rw [SimpleGraph.edgeSet_deleteEdges]
    exact ⟨e.2, hnot⟩
  refine EdgeColoring.mk
    (fun e ↦ if h : e.1 = s(x, y) then d else c ⟨e.1, hmem' e h⟩) ?_
  intro e₁ e₂ w hne hw₁ hw₂
  have hfree_at : ∀ (e : G.edgeSet) (hnot : e.1 ≠ s(x, y)), w ∈ (e : Sym2 V) →
      w ∈ s(x, y) → c ⟨e.1, hmem' e hnot⟩ ≠ d := by
    intro e hnot hwe hwxy
    rcases Sym2.mem_iff.1 hwxy with hwx | hwy
    · obtain ⟨u, hu⟩ := Sym2.mem_iff_exists.1 hwe
      rw [hwx] at hu
      have hadj : G'.Adj x u := (G'.mem_edgeSet).1 (hu ▸ hmem' e hnot)
      have hce : c ⟨e.1, hmem' e hnot⟩ = c ⟨s(x, u), hadj⟩ := congrArg c (Subtype.ext hu)
      rw [hce]; exact hfx u hadj
    · obtain ⟨u, hu⟩ := Sym2.mem_iff_exists.1 hwe
      rw [hwy] at hu
      have hadj : G'.Adj y u := (G'.mem_edgeSet).1 (hu ▸ hmem' e hnot)
      have hce : c ⟨e.1, hmem' e hnot⟩ = c ⟨s(y, u), hadj⟩ := congrArg c (Subtype.ext hu)
      rw [hce]; exact hfy u hadj
  by_cases h1 : e₁.1 = s(x, y) <;> by_cases h2 : e₂.1 = s(x, y) <;>
    simp only [h1, h2, ↓reduceDIte]
  · exact (hne (Subtype.ext (h1.trans h2.symm))).elim
  · exact (hfree_at e₂ h2 hw₂ (h1 ▸ hw₁)).symm
  · exact hfree_at e₁ h1 hw₁ (h2 ▸ hw₂)
  · have hne' : (⟨e₁.1, hmem' e₁ h1⟩ : G'.edgeSet) ≠ ⟨e₂.1, hmem' e₂ h2⟩ :=
      fun h ↦ hne (Subtype.ext (congrArg (fun a : G'.edgeSet ↦ a.1) h))
    exact SimpleGraph.EdgeColoring.ne_of_mem c hne' hw₁ hw₂

/-- A Vizing fan at vertex `x` starting from uncolored neighbor `y₀`. -/
private structure IsFan {k : ℕ} (G : SimpleGraph V) {x y₀ : V}
    (c : (G.deleteEdges {s(x, y₀)}).EdgeColoring (Fin k)) (F : List V) : Prop where
  nodup : F.Nodup
  nonempty : F ≠ []
  head_eq : F.head nonempty = y₀
  adj : ∀ y ∈ F, G.Adj x y
  free_step : ∀ (i : ℕ) (hi : i + 1 < F.length),
    ∃ h : (G.deleteEdges {s(x, y₀)}).Adj x F[i + 1],
      IsFreeColor (G.deleteEdges {s(x, y₀)}) c F[i] (c ⟨s(x, F[i + 1]), h⟩)

/-- Shifting colors along a Vizing fan when the last vertex and `x` share a free color `d`. -/
private theorem shiftFan {k : ℕ} {G : SimpleGraph V} {x y₀ : V} :
    ∀ (r : ℕ) (c : (G.deleteEdges {s(x, y₀)}).EdgeColoring (Fin k))
      (F : List V) (hF : IsFan G c F),
      F.length = r + 1 →
      ∀ (d : Fin k),
        IsFreeColor (G.deleteEdges {s(x, y₀)}) c x d →
        IsFreeColor (G.deleteEdges {s(x, y₀)}) c (F.getLast hF.nonempty) d →
        G.EdgeColorable k
  | 0, c, F, hF, hlen, d, hfx, hflast => by
    cases F with
    | nil => exact (hF.nonempty rfl).elim
    | cons a t =>
      cases t with
      | nil =>
        have ha : a = y₀ := hF.head_eq
        subst ha
        exact ⟨extendColoring c d hfx hflast⟩
      | cons _ _ => simp at hlen
  | r + 1, c, F, hF, hlen, d, hfx, hflast => by
    let G' := G.deleteEdges {s(x, y₀)}
    let y_m : V := F.getLast hF.nonempty
    let F_init : List V := F.dropLast
    have hF_eq : F_init ++ [y_m] = F := List.dropLast_append_getLast hF.nonempty
    have hinit_len : F_init.length = r + 1 := by
      have := congrArg List.length hF_eq
      simp only [List.length_append, List.length_singleton] at this
      omega
    have hinit_ne : F_init ≠ [] := by
      intro h; simp [h] at hinit_len
    have hstep_last := hF.free_step r (by omega)
    have hF_r1 : F[r + 1]'(by omega) = y_m := by
      simp [y_m, List.getLast_eq_getElem, hlen]
    have hF_r : F[r]'(by omega) = F_init.getLast hinit_ne := by
      rw [List.getLast_eq_getElem]
      have hidx : F_init.length - 1 = r := by omega
      simp only [hidx, F_init, List.getElem_dropLast]
    have hxy_m : G'.Adj x y_m := hF_r1 ▸ hstep_last.1
    let d' : Fin k := c ⟨s(x, y_m), hxy_m⟩
    have hfree_prev : IsFreeColor G' c (F_init.getLast hinit_ne) d' := by
      have hcEq : c ⟨s(x, F[r + 1]'(by omega)), hstep_last.1⟩ = d' :=
        edgeColoring_congr c rfl hF_r1 hstep_last.1 hxy_m
      rw [← hF_r, ← hcEq]
      exact hstep_last.2
    let c₁ : G'.EdgeColoring (Fin k) := recolorEdge c hxy_m d hfx hflast
    have hx_ne_ym : x ≠ y_m := hxy_m.ne
    have hfx₁ : IsFreeColor G' c₁ x d' := by
      intro w hw hEq
      by_cases hsym : s(x, w) = s(x, y_m)
      · rw [recolorEdge_apply_eq c hxy_m d hfx hflast hsym] at hEq
        exact hfx y_m hxy_m hEq.symm
      · rw [recolorEdge_apply_ne c hxy_m d hfx hflast hsym] at hEq
        have hweq : w = y_m := eq_of_color_eq hEq
        exact hsym (by rw [hweq])
    have hym_notMem : y_m ∉ F_init := by
      have hnd := hF.nodup
      rw [← hF_eq, List.nodup_append] at hnd
      intro hmem
      exact hnd.2.2 y_m hmem y_m (List.mem_singleton_self y_m) rfl
    have hprev_ne_ym : F_init.getLast hinit_ne ≠ y_m :=
      fun h ↦ hym_notMem (h ▸ List.getLast_mem hinit_ne)
    have hprev_ne_x : F_init.getLast hinit_ne ≠ x := by
      have hmem : F_init.getLast hinit_ne ∈ F := by
        rw [← hF_eq]; exact List.mem_append_left _ (List.getLast_mem hinit_ne)
      exact (hF.adj _ hmem).ne.symm
    have hflast₁ : IsFreeColor G' c₁ (F_init.getLast hinit_ne) d' := by
      intro w hw hEq
      have hne_sym : s(F_init.getLast hinit_ne, w) ≠ s(x, y_m) := by
        intro hsym
        rcases Sym2.eq_iff.1 hsym with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact hprev_ne_x h1
        · exact hprev_ne_ym h1
      rw [recolorEdge_apply_ne c hxy_m d hfx hflast hne_sym] at hEq
      exact hfree_prev w hw hEq
    have hF_init : IsFan G c₁ F_init := by
      refine ⟨?_, hinit_ne, ?_, ?_, ?_⟩
      · have hnd := hF.nodup
        rw [← hF_eq, List.nodup_append] at hnd
        exact hnd.1
      · have hhead : F_init.head hinit_ne = F.head hF.nonempty := by
          have : (F_init ++ [y_m]).head (by simp [hinit_ne]) = F_init.head hinit_ne :=
            List.head_append_of_ne_nil hinit_ne
          simpa [hF_eq] using this.symm
        exact hhead.trans hF.head_eq
      · intro y hy
        exact hF.adj y (by rw [← hF_eq]; exact List.mem_append_left _ hy)
      · intro i hi
        have hiF : i + 1 < F.length := by omega
        obtain ⟨hadj, hfree⟩ := hF.free_step i hiF
        have hget1 : F[i + 1]'hiF = F_init[i + 1]'hi := by simp [F_init]
        have hget0 : F[i]'(by omega) = F_init[i]'(by omega) := by simp [F_init]
        have hadj' : G'.Adj x F_init[i + 1] := hget1 ▸ hadj
        refine ⟨hadj', ?_⟩
        have hmem1 : F_init[i + 1] ∈ F_init := List.getElem_mem hi
        have hmem0 : F_init[i] ∈ F_init := List.getElem_mem (by omega)
        have hne1 : F_init[i + 1] ≠ y_m := fun h ↦ hym_notMem (h ▸ hmem1)
        have hne0_ym : F_init[i] ≠ y_m := fun h ↦ hym_notMem (h ▸ hmem0)
        have hmem0F : F_init[i] ∈ F := hget0 ▸ List.getElem_mem (by omega)
        have hne0_x : F_init[i] ≠ x := (hF.adj _ hmem0F).ne.symm
        have hsym1 : s(x, F_init[i + 1]) ≠ s(x, y_m) := by
          intro hsym
          rcases Sym2.eq_iff.1 hsym with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact hne1 h2
          · exact hx_ne_ym h1
        rw [recolorEdge_apply_ne c hxy_m d hfx hflast hsym1]
        intro w hw hEq
        have hsym0 : s(F_init[i], w) ≠ s(x, y_m) := by
          intro hsym
          rcases Sym2.eq_iff.1 hsym with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact hne0_x h1
          · exact hne0_ym h1
        rw [recolorEdge_apply_ne c hxy_m d hfx hflast hsym0] at hEq
        have hcEq : c ⟨s(x, F_init[i + 1]), hadj'⟩ = c ⟨s(x, F[i + 1]'hiF), hadj⟩ :=
          edgeColoring_congr c rfl hget1.symm hadj' hadj
        have hw' : G'.Adj (F[i]'(by omega)) w := hget0.symm ▸ hw
        have hcEq0 : c ⟨s(F_init[i], w), hw⟩ = c ⟨s(F[i]'(by omega), w), hw'⟩ :=
          edgeColoring_congr c hget0.symm rfl hw hw'
        exact hfree w hw' (hcEq0.symm.trans (hEq.trans hcEq))
    exact shiftFan r c₁ F_init hF_init hinit_len d' hfx₁ hflast₁

private theorem edgeColorable_of_card_edgeFinset [Fintype V] {k : ℕ} :
    ∀ (m : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj],
      G.edgeFinset.card = m → (∀ v, G.degree v ≤ k) → G.EdgeColorable (k + 1)
  | 0, G, _, hm, _ => by
    have hbot : G = ⊥ := by
      rw [← SimpleGraph.edgeSet_eq_empty]
      have hempty : G.edgeFinset = ∅ := Finset.card_eq_zero.1 hm
      ext e
      simpa [SimpleGraph.mem_edgeFinset] using Finset.notMem_empty e ∘ (hempty ▸ ·)
    rw [hbot]
    exact (SimpleGraph.edgeColorable_zero_iff.2 rfl).mono (Nat.zero_le _)
  | m + 1, G, _, hm, hdeg => by
    classical
    have hne : G.edgeFinset.Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨e, he⟩ := hne
    induction e using Sym2.ind with
    | _ x y₀ =>
      have hxy₀ : G.Adj x y₀ := (G.mem_edgeFinset).1 he
      let G' := G.deleteEdges {s(x, y₀)}
      have hle : G' ≤ G := SimpleGraph.deleteEdges_le _
      have hcard' : G'.edgeFinset.card = m := by
        have hset : G'.edgeFinset = G.edgeFinset.erase s(x, y₀) := by
          ext a
          simp [G', SimpleGraph.mem_edgeFinset, SimpleGraph.edgeSet_deleteEdges, and_comm]
        rw [hset, Finset.card_erase_of_mem he, hm]
        omega
      have hdeg' : ∀ v, G'.degree v ≤ k := fun v ↦
        (SimpleGraph.degree_le_of_le hle).trans (hdeg v)
      obtain ⟨c⟩ := edgeColorable_of_card_edgeFinset m G' hcard' hdeg'
      have hbase_fan : IsFan G c [y₀] := by
        refine ⟨List.nodup_singleton y₀, List.cons_ne_nil _ _, rfl, ?_, ?_⟩
        · intro y hy; rw [List.mem_singleton.1 hy]; exact hxy₀
        · intro i hi; simp at hi
      have hfan_len_le : ∀ F : List V, IsFan G c F → F.length ≤ Fintype.card V := fun F hF ↦
        hF.nodup.length_le_card
      let S_len : Finset ℕ := (Finset.range (Fintype.card V + 1)).filter fun L ↦
        ∃ F : List V, IsFan G c F ∧ F.length = L
      have hS_ne : S_len.Nonempty := by
        refine ⟨1, Finset.mem_filter.2 ⟨Finset.mem_range.2 ?_, [y₀], hbase_fan, rfl⟩⟩
        have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.2 ⟨x⟩
        omega
      obtain ⟨F, hF, hFlen⟩ := (Finset.mem_filter.1 (Finset.max'_mem S_len hS_ne)).2
      have hF_max : ∀ F' : List V, IsFan G c F' → F'.length ≤ F.length := by
        intro F' hF'
        rw [hFlen]
        refine Finset.le_max' S_len F'.length
          (Finset.mem_filter.2 ⟨Finset.mem_range.2 ?_, F', hF', rfl⟩)
        exact Nat.lt_succ_of_le (hfan_len_le F' hF')
      have hF_pos : 0 < F.length := List.length_pos_of_ne_nil hF.nonempty
      let y_r : V := F.getLast hF.nonempty
      obtain ⟨cx, hcx⟩ := exists_freeColor c x (hdeg' x)
      obtain ⟨cr, hcr⟩ := exists_freeColor c y_r (hdeg' y_r)
      by_cases hcrx : IsFreeColor G' c x cr
      · exact shiftFan (F.length - 1) c F hF (by omega) cr hcrx hcr
      · obtain ⟨w, hxw, hcw⟩ := exists_adj_of_not_isFreeColor hcrx
        have hw_mem : w ∈ F := by
          by_contra hw_not
          have hF' : IsFan G c (F ++ [w]) := by
            refine ⟨?_, by simp, ?_, ?_, ?_⟩
            · rw [List.nodup_append]
              exact ⟨hF.nodup, List.nodup_singleton w, fun a ha b hb hab ↦
                hw_not (by rw [List.mem_singleton.1 hb] at hab; exact hab ▸ ha)⟩
            · have : (F ++ [w]).head (by simp) = F.head hF.nonempty :=
                List.head_append_of_ne_nil hF.nonempty
              exact this.trans hF.head_eq
            · intro y hy
              rcases List.mem_append.1 hy with hyF | hyw
              · exact hF.adj y hyF
              · rw [List.mem_singleton.1 hyw]; exact hle hxw
            · intro i hi
              simp only [List.length_append, List.length_singleton] at hi
              by_cases hiF : i + 1 < F.length
              · obtain ⟨hadj, hfree⟩ := hF.free_step i hiF
                have hget1 : (F ++ [w])[i + 1]'(by simp; omega) = F[i + 1]'hiF :=
                  List.getElem_append_left hiF
                have hget0 : (F ++ [w])[i]'(by simp; omega) = F[i]'(by omega) :=
                  List.getElem_append_left (by omega)
                have hadj' : G'.Adj x ((F ++ [w])[i + 1]'(by simp; omega)) := hget1.symm ▸ hadj
                refine ⟨hadj', ?_⟩
                have hcEq := edgeColoring_congr c rfl hget1 hadj' hadj
                rw [hget0, hcEq]
                exact hfree
              · have hi_eq : i + 1 = F.length := by omega
                have hget1 : (F ++ [w])[i + 1]'(by simp; omega) = w := by simp [hi_eq]
                have hget0 : (F ++ [w])[i]'(by simp; omega) = y_r := by
                  rw [List.getElem_append_left (by omega)]
                  simp [y_r, List.getLast_eq_getElem, show i = F.length - 1 by omega]
                have hadj' : G'.Adj x ((F ++ [w])[i + 1]'(by simp; omega)) := hget1.symm ▸ hxw
                refine ⟨hadj', ?_⟩
                have hcEq := edgeColoring_congr c rfl hget1 hadj' hxw
                rw [hget0, hcEq, hcw]
                exact hcr
          have := hF_max (F ++ [w]) hF'
          simp at this
        obtain ⟨j, hj_lt, hj_eq⟩ := List.getElem_of_mem hw_mem
        have hj_pos : 0 < j := by
          by_contra hj0
          have hj_eq0 : j = 0 := by omega
          have hw_y0 : w = y₀ := by
            rw [← hj_eq, ← hF.head_eq, List.head_eq_getElem_zero]
            simp [hj_eq0]
          exact hxw.2 (by rw [hw_y0]; exact ⟨Set.mem_singleton _, hxy₀.ne⟩)
        have hj_lt_last : j < F.length - 1 := by
          by_contra hge
          have hj_last : j = F.length - 1 := by omega
          have hw_yr : w = y_r := by
            rw [← hj_eq]
            simp [y_r, List.getLast_eq_getElem, hj_last]
          have hyr_x : G'.Adj y_r x := (hw_yr ▸ hxw).symm
          have hcol_yr : c ⟨s(y_r, x), hyr_x⟩ = cr := by
            calc c ⟨s(y_r, x), hyr_x⟩ = c ⟨s(x, y_r), hyr_x.symm⟩ := edgeColoring_symm c hyr_x.symm
              _ = c ⟨s(x, w), hxw⟩ := edgeColoring_congr c rfl hw_yr.symm hyr_x.symm hxw
              _ = cr := hcw
          exact hcr x hyr_x hcol_yr
        let j' : ℕ := j - 1
        have hj'_add : j' + 1 = j := by omega
        let y_prev : V := F[j']'(by omega)
        have hstep_j := hF.free_step j' (by omega)
        have hfree_yprev : IsFreeColor G' c y_prev cr := by
          have h1 : F[j' + 1]'(by omega) = w := by simp [hj'_add, hj_eq]
          have hcEq := edgeColoring_congr c rfl h1 hstep_j.1 hxw
          simpa [y_prev, hcEq, hcw] using hstep_j.2
        let H := kempeGraph G' c cx cr
        let c' := swapOnComponent G' c cx cr x
        have hcr_free_x : IsFreeColor G' c' x cr :=
          isFreeColor_swapOnComponent_of_reachable (SimpleGraph.Reachable.refl x)
            (by simpa [Equiv.swap_apply_right] using hcx)
        have hnot_both : ¬ (H.Reachable x y_prev ∧ H.Reachable x y_r) := by
          rintro ⟨hreach_prev, hreach_r⟩
          have hx_ne_prev : x ≠ y_prev := (hF.adj y_prev (List.getElem_mem _)).ne
          have hx_ne_r : x ≠ y_r := (hF.adj y_r (List.getLast_mem _)).ne
          have hprev_ne_r : y_prev ≠ y_r := by
            intro hEq
            have hget_r : y_r = F[F.length - 1]'(by omega) := List.getLast_eq_getElem hF.nonempty
            rw [hget_r] at hEq
            have hidx := (List.Nodup.getElem_inj_iff hF.nodup).1 hEq
            omega
          exact not_three_low_degree_in_component
            (kempeGraph_degree_le_two G' c cx cr)
            hx_ne_prev hx_ne_r hprev_ne_r hreach_prev hreach_r
            (kempeGraph_degree_le_one_of_free (Or.inl hcx))
            (kempeGraph_degree_le_one_of_free (Or.inr hfree_yprev))
            (kempeGraph_degree_le_one_of_free (Or.inr hcr))
        have hcol_ne_cx_cr : ∀ (i : ℕ) (hi : i + 1 < F.length) (hneq : i + 1 ≠ j)
            (hadj : G'.Adj x F[i + 1]),
            c ⟨s(x, F[i + 1]), hadj⟩ ≠ cx ∧ c ⟨s(x, F[i + 1]), hadj⟩ ≠ cr := by
          intro i hi hneq hadj
          refine ⟨hcx _ hadj, fun hEq ↦ hneq ?_⟩
          have hweq : F[i + 1] = w := eq_of_color_eq (hEq.trans hcw.symm)
          rw [← hj_eq] at hweq
          exact (List.Nodup.getElem_inj_iff hF.nodup).1 hweq
        by_cases hreach_prev : H.Reachable x y_prev
        · have hnot_r : ¬ H.Reachable x y_r := fun hr ↦ hnot_both ⟨hreach_prev, hr⟩
          have hcr_free_r : IsFreeColor G' c' y_r cr :=
            isFreeColor_swapOnComponent_of_not_reachable hnot_r hcr
          have hF' : IsFan G c' F := by
            refine ⟨hF.nodup, hF.nonempty, hF.head_eq, hF.adj, ?_⟩
            intro i hi
            obtain ⟨hadj, hfree⟩ := hF.free_step i hi
            refine ⟨hadj, ?_⟩
            rw [swapOnComponent_apply_of_reachable G' c cx cr hadj (SimpleGraph.Reachable.refl x)]
            by_cases hij : i + 1 = j
            · have hi_eq : i = j' := by omega
              have hFi : F[i] = y_prev := by simp [y_prev, hi_eq]
              have hFi1 : F[i + 1] = w := by simp [hij, hj_eq]
              have hcEq := edgeColoring_congr c rfl hFi1 hadj hxw
              rw [hcEq, hcw, Equiv.swap_apply_right, hFi]
              exact isFreeColor_swapOnComponent_of_reachable hreach_prev
                (by simpa [Equiv.swap_apply_left] using hfree_yprev)
            · obtain ⟨hne_cx, hne_cr⟩ := hcol_ne_cx_cr i hi hij hadj
              have hfix := Equiv.swap_apply_of_ne_of_ne hne_cx hne_cr
              rw [hfix]
              by_cases hreach_i : H.Reachable x F[i]
              · exact isFreeColor_swapOnComponent_of_reachable hreach_i (by rwa [hfix])
              · exact isFreeColor_swapOnComponent_of_not_reachable hreach_i hfree
          exact shiftFan (F.length - 1) c' F hF' (by omega) cr hcr_free_x hcr_free_r
        · let F_pref := F.take (j' + 1)
          have hpref_len : F_pref.length = j' + 1 := by
            simp [F_pref, Nat.min_eq_left (show j' + 1 ≤ F.length by omega)]
          have hpref_ne : F_pref ≠ [] := by
            intro h; simp [h] at hpref_len
          have hpref_last : F_pref.getLast hpref_ne = y_prev := by
            rw [List.getLast_eq_getElem]
            simp [F_pref, y_prev, hpref_len]
          have hcr_free_prev : IsFreeColor G' c' (F_pref.getLast hpref_ne) cr := by
            rw [hpref_last]
            exact isFreeColor_swapOnComponent_of_not_reachable hreach_prev hfree_yprev
          have hF_pref : IsFan G c' F_pref := by
            refine ⟨hF.nodup.sublist (List.take_sublist _ _), hpref_ne, ?_, ?_, ?_⟩
            · rw [List.head_eq_getElem_zero, ← hF.head_eq, List.head_eq_getElem_zero]
              simp [F_pref]
            · intro y hy
              exact hF.adj y (List.mem_of_mem_take hy)
            · intro i hi
              have hi_lt : i + 1 < j' + 1 := by omega
              have hiF : i + 1 < F.length := by omega
              obtain ⟨hadj, hfree⟩ := hF.free_step i hiF
              have hget1 : F_pref[i + 1]'hi = F[i + 1]'hiF := List.getElem_take
              have hget0 : F_pref[i]'(by omega) = F[i]'(by omega) := List.getElem_take
              have hadj' : G'.Adj x F_pref[i + 1] := hget1.symm ▸ hadj
              refine ⟨hadj', ?_⟩
              rw [swapOnComponent_apply_of_reachable G' c cx cr hadj'
                (SimpleGraph.Reachable.refl x)]
              have hij : i + 1 ≠ j := by omega
              obtain ⟨hne_cx, hne_cr⟩ := hcol_ne_cx_cr i hiF hij hadj
              have hcEq := edgeColoring_congr c rfl hget1 hadj' hadj
              have hfix := Equiv.swap_apply_of_ne_of_ne hne_cx hne_cr
              rw [hcEq, hfix, hget0]
              by_cases hreach_i : H.Reachable x F[i]
              · exact isFreeColor_swapOnComponent_of_reachable hreach_i (by rwa [hfix])
              · exact isFreeColor_swapOnComponent_of_not_reachable hreach_i hfree
          exact shiftFan j' c' F_pref hF_pref hpref_len cr hcr_free_x hcr_free_prev

/-- **Vizing's theorem** (`vizing1964estimate`, cited in `arXiv:2108.03281`, `main.tex:97, 180`):
every finite simple graph `G` is `(G.maxDegree + 1)`-edge-colorable. -/
theorem edgeColorable_maxDegree_add_one [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.EdgeColorable (G.maxDegree + 1) :=
  edgeColorable_of_card_edgeFinset G.edgeFinset.card G rfl (fun v ↦ G.degree_le_maxDegree v)

/-- The chromatic index of a finite simple graph is at least its maximum degree. -/
theorem maxDegree_le_chromaticIndex [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.maxDegree : ℕ∞) ≤ G.chromaticIndex := by
  by_cases htop : G.chromaticIndex = ⊤
  · rw [htop]; exact le_top
  · obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.1 htop
    rw [← hk, Nat.cast_le]
    exact maxDegree_le_of_edgeColorable
      ((SimpleGraph.chromaticIndex_le_iff_edgeColorable G).1 (by rw [← hk]))

/-- The chromatic index of a finite simple graph is at most `G.maxDegree + 1`. -/
theorem chromaticIndex_le_maxDegree_add_one [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.chromaticIndex ≤ (G.maxDegree + 1 : ℕ) :=
  (SimpleGraph.chromaticIndex_le_iff_edgeColorable G).2 (edgeColorable_maxDegree_add_one G)

/-- **Vizing's dichotomy** (`arXiv:2108.03281`, `main.tex:97, 180`): the chromatic index of a finite
simple graph is either its maximum degree or its maximum degree plus one. -/
theorem chromaticIndex_eq_maxDegree_or_succ [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.chromaticIndex = G.maxDegree ∨ G.chromaticIndex = (G.maxDegree + 1 : ℕ) := by
  have hlo := maxDegree_le_chromaticIndex G
  have hhi := chromaticIndex_le_maxDegree_add_one G
  have hne : G.chromaticIndex ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top _) hhi
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.1 hne
  rw [← hk] at hlo hhi ⊢
  rw [Nat.cast_le] at hlo hhi
  rcases Nat.le_or_eq_of_le_succ hhi with h | h
  · exact Or.inl (congrArg Nat.cast (le_antisymm h hlo))
  · exact Or.inr (congrArg Nat.cast h)

end Vizing

section HypergraphBridge

variable {V : Type*}

/-- The chromatic index `χ'(H)` of a hypergraph `H` is the chromatic number of its line graph
`H.lineGraph`, matching `SimpleGraph.chromaticIndex` from `TauCeti`. -/
noncomputable abbrev hypergraphChromaticIndex (H : Hypergraph V) : ℕ∞ :=
  H.lineGraph.chromaticNumber

/-- Every proper edge-coloring of a simple graph `G` corresponds to a proper edge-coloring of its
2-uniform hypergraph `G.toHypergraph`, and conversely. -/
theorem toHypergraph_lineGraph_colorable_iff (G : SimpleGraph V) (k : ℕ) :
    G.toHypergraph.lineGraph.Colorable k ↔ G.EdgeColorable k := by
  classical
  have hsym2_mem : ∀ (e : G.edgeSet), (e.1 : Set V) ∈ E(G.toHypergraph) := by
    rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v =>
      have huv : G.Adj u v := he
      have hset : (s(u, v) : Set V) = {u, v} := by ext x; simp
      rw [hset]
      exact SimpleGraph.pair_mem_toHypergraph_edgeSet_iff.2 huv
  constructor
  · rintro ⟨c⟩
    refine ⟨EdgeColoring.mk (fun e ↦ c ⟨(e.1 : Set V), hsym2_mem e⟩) ?_⟩
    intro e₁ e₂ x hne hx₁ hx₂
    have hne_set : (⟨(e₁.1 : Set V), hsym2_mem e₁⟩ : E(G.toHypergraph)) ≠
        ⟨(e₂.1 : Set V), hsym2_mem e₂⟩ := by
      intro hEq
      have hsetEq : (e₁.1 : Set V) = (e₂.1 : Set V) := congrArg Subtype.val hEq
      apply hne
      apply Subtype.ext
      rcases e₁ with ⟨e₁, he₁⟩
      rcases e₂ with ⟨e₂, he₂⟩
      induction e₁ using Sym2.ind with
      | _ u₁ v₁ =>
        induction e₂ using Sym2.ind with
        | _ u₂ v₂ =>
          have h1 : (s(u₁, v₁) : Set V) = {u₁, v₁} := by ext z; simp
          have h2 : (s(u₂, v₂) : Set V) = {u₂, v₂} := by ext z; simp
          rw [h1, h2] at hsetEq
          have hu₁ : u₁ ∈ ({u₂, v₂} : Set V) := hsetEq ▸ Set.mem_insert u₁ {v₁}
          have hv₁ : v₁ ∈ ({u₂, v₂} : Set V) :=
            hsetEq ▸ Set.mem_insert_of_mem u₁ (Set.mem_singleton v₁)
          rcases hu₁ with rfl | rfl <;> rcases hv₁ with rfl | rfl
          · exact (he₁.ne rfl).elim
          · rfl
          · exact Sym2.eq_swap
          · exact (he₁.ne rfl).elim
    exact c.valid ⟨hne_set, ⟨x, hx₁, hx₂⟩⟩
  · rintro ⟨c⟩
    have hex : ∀ e : E(G.toHypergraph), ∃ e' : G.edgeSet, (e'.1 : Set V) = e.1 := by
      rintro ⟨e, u, v, huv, rfl⟩
      exact ⟨⟨s(u, v), huv⟩, by ext z; simp⟩
    choose f hf using hex
    refine ⟨SimpleGraph.Coloring.mk (fun e ↦ c (f e)) ?_⟩
    intro e₁ e₂ hadj
    have hne : f e₁ ≠ f e₂ := fun hEq ↦
      hadj.1 (Subtype.ext ((hf e₁).symm.trans (congrArg (fun a : G.edgeSet ↦ (a.1 : Set V)) hEq
        |>.trans (hf e₂))))
    obtain ⟨x, hx₁, hx₂⟩ := hadj.2
    have hmem₁ : x ∈ ((f e₁).1 : Sym2 V) := by
      have : x ∈ ((f e₁).1 : Set V) := (hf e₁).symm ▸ hx₁
      exact this
    have hmem₂ : x ∈ ((f e₂).1 : Sym2 V) := by
      have : x ∈ ((f e₂).1 : Set V) := (hf e₂).symm ▸ hx₂
      exact this
    exact SimpleGraph.EdgeColoring.ne_of_mem c hne hmem₁ hmem₂

/-- The hypergraph chromatic index of `G.toHypergraph` coincides with
`SimpleGraph.chromaticIndex G`. -/
theorem toHypergraph_chromaticIndex_eq (G : SimpleGraph V) :
    hypergraphChromaticIndex G.toHypergraph = G.chromaticIndex := by
  apply le_antisymm
  · by_cases htop : G.chromaticIndex = ⊤
    · rw [htop]; exact le_top
    · obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.1 htop
      rw [← hk, hypergraphChromaticIndex, SimpleGraph.chromaticNumber_le_iff_colorable,
        toHypergraph_lineGraph_colorable_iff]
      exact (SimpleGraph.chromaticIndex_le_iff_edgeColorable G).1 (by rw [← hk])
  · by_cases htop : hypergraphChromaticIndex G.toHypergraph = ⊤
    · rw [htop]; exact le_top
    · obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.1 htop
      rw [← hk, SimpleGraph.chromaticIndex_le_iff_edgeColorable,
        ← toHypergraph_lineGraph_colorable_iff]
      have hle : G.toHypergraph.lineGraph.chromaticNumber ≤ k := by
        change hypergraphChromaticIndex G.toHypergraph ≤ k
        rw [← hk]
      exact SimpleGraph.chromaticNumber_le_iff_colorable.1 hle

/-- **Vizing's dichotomy for `G.toHypergraph`**: for a finite simple graph `G`,
`hypergraphChromaticIndex G.toHypergraph` equals either `G.maxDegree` or `G.maxDegree + 1`. -/
theorem toHypergraph_chromaticIndex_eq_maxDegree_or_succ [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    hypergraphChromaticIndex G.toHypergraph = G.maxDegree ∨
      hypergraphChromaticIndex G.toHypergraph = (G.maxDegree + 1 : ℕ) := by
  rw [toHypergraph_chromaticIndex_eq]
  exact chromaticIndex_eq_maxDegree_or_succ G

end HypergraphBridge

end Papers.arxiv_2108_03281
