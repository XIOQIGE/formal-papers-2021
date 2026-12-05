module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jafar Jafarov, Sanchit Kalhan, Konstantin
   Makarychev, Yury Makarychev, "Correlation Clustering with Asymmetric Classification Errors",
   arXiv:2108.05696, https://arxiv.org/abs/2108.05696. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Papers.arxiv_2108_05696.Defs

import CslibFrontier.Foundations.Combinatorics.Expander.Random
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.Metric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bounded-Degree Expanders and Integrality-Gap Building Blocks

This module provides the bounded-degree edge expanders (general and bipartite), the
shortest-path distance LP solution `distLP`, the LP cost upper bound, and the integral OPT lower
bounds used to prove Lemma `lemma:gap-computation` and Theorems `thm:intGap` and
`thm:intGapBipartite` in Section 6 of Jafarov–Kalhan–Makarychev–Makarychev (`arXiv:2108.05696`).

## Main definitions

* `cutEdgeCount`: Number of unordered crossing edges between a vertex subset `S` and `Sᶜ`.
* `IsEdgeExpander`: Bounded maximum degree `≤ D` and edge expansion `≥ h` for subsets `|S| ≤ n/2`.
* `distLP`: Shortest-path metric LP solution `x_{uv} = min(ε · d(u, v), 1)`.
* `expanderCC`, `bipartiteExpanderCC`: Asymmetric Correlation Clustering instances built from
  (bipartite) simple graphs with `w⁺ = 1`, `w⁻ = α`.

## Main results

* `exists_simple_expander`: Unconditional existence of a simple graph of max degree `≤ 60` and
  edge expansion `≥ 1/10` on any finite vertex set (via
  `Cslib.exists_perms_card_le_mul_card_filter_notMem`).
* `exists_bipartite_expander`: Unconditional existence of a bipartite simple graph on `V ⊕ V` of
  max degree `≤ 61` and edge expansion `≥ 1/41`.
* `isFeasibleLP_distLP`: Feasibility of `distLP G ε` for every simple graph `G` and `ε ≥ 0`.
* `lpCost_expanderCC_distLP_le`: Upper bound on the LP cost of `distLP` via
  `SimpleGraph.card_edist_le_le`.
* `clusteringCost_expanderCC_ge`, `clusteringCost_bipartiteExpanderCC_ge`: Lower bounds on integral
  clustering cost via the 90%-cluster case split.
-/

namespace Papers.arxiv_2108_05696

open scoped BigOperators

public section

/-! ### Edge Expansion and Unconditional Expander Constructions -/

/-- Number of crossing edges of `G` between `S` and `Sᶜ`, counted as ordered pairs `(u, v)` with
`u ∈ S`, `v ∉ S`, and `G.Adj u v` (in bijection with unordered crossing edges). -/
def cutEdgeCount {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : ℕ :=
  ((S ×ˢ Sᶜ).filter fun p ↦ G.Adj p.1 p.2).card

/-- A finite simple graph `G` is a `(D, h)`-edge expander if every vertex has degree at most `D`
and every subset `S` of size at most `|V| / 2` has at least `h · |S|` crossing edges. -/
def IsEdgeExpander {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (D : ℕ) (h : ℝ) : Prop :=
  (∀ v : V, G.degree v ≤ D) ∧
    ∀ S : Finset V, 2 * S.card ≤ Fintype.card V → h * (S.card : ℝ) ≤ (cutEdgeCount G S : ℝ)

theorem IsEdgeExpander.degree_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {D : ℕ} {h : ℝ}
    (hexp : IsEdgeExpander G D h) (v : V) : G.degree v ≤ D :=
  hexp.1 v

theorem IsEdgeExpander.cut_ge {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {D : ℕ} {h : ℝ}
    (hexp : IsEdgeExpander G D h) (S : Finset V) (hS : 2 * S.card ≤ Fintype.card V) :
    h * (S.card : ℝ) ≤ (cutEdgeCount G S : ℝ) :=
  hexp.2 S hS

theorem isEdgeExpander_of_bounds {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {D : ℕ} {h : ℝ}
    (hdeg : ∀ v : V, G.degree v ≤ D)
    (hcut : ∀ S : Finset V, 2 * S.card ≤ Fintype.card V →
      h * (S.card : ℝ) ≤ (cutEdgeCount G S : ℝ)) :
    IsEdgeExpander G D h :=
  ⟨hdeg, hcut⟩

theorem cutEdgeCount_compl {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    cutEdgeCount G Sᶜ = cutEdgeCount G S := by
  unfold cutEdgeCount
  apply Finset.card_bij (fun p _ ↦ (p.2, p.1))
  · intro ⟨u, v⟩ hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_compl, not_not] at hp ⊢
    exact ⟨⟨hp.1.2, hp.1.1⟩, (G.adj_comm u v).mp hp.2⟩
  · intro ⟨u₁, v₁⟩ _ ⟨u₂, v₂⟩ _ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext h.2 h.1
  · intro ⟨u, v⟩ hp
    refine ⟨(v, u), ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_compl, not_not] at hp ⊢
    exact ⟨⟨hp.1.2, hp.1.1⟩, (G.adj_comm u v).mp hp.2⟩

theorem cutEdgeCount_eq_sum {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    (cutEdgeCount G S : ℝ) = ∑ u ∈ S, ∑ v ∈ Sᶜ, if G.Adj u v then (1 : ℝ) else 0 := by
  unfold cutEdgeCount
  rw [Finset.card_filter, Finset.sum_product]
  push_cast
  refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
  split_ifs <;> simp

/-- Unconditional existence of a bounded-degree simple edge expander on every finite vertex set
`V`, constructed by taking the union of 30 permutations from
`Cslib.exists_perms_card_le_mul_card_filter_notMem`. -/
theorem exists_simple_expander (V : Type*) [Fintype V] [DecidableEq V] :
    ∃ (G : SimpleGraph V) (_ : DecidableRel G.Adj), IsEdgeExpander G 60 (1 / 10) := by
  obtain ⟨σ, hσ⟩ := Cslib.exists_perms_card_le_mul_card_filter_notMem V
  let G : SimpleGraph V :=
    { Adj u v := u ≠ v ∧ ∃ i : Fin 30, σ i u = v ∨ σ i v = u
      symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.imp fun _ ↦ Or.symm⟩⟩
      loopless := ⟨fun _ h ↦ h.1 rfl⟩ }
  let instDec : DecidableRel G.Adj := fun u v ↦
    inferInstanceAs (Decidable (u ≠ v ∧ ∃ i : Fin 30, σ i u = v ∨ σ i v = u))
  refine ⟨G, instDec, ?_, ?_⟩
  · intro v
    have hsub : G.neighborFinset v ⊆
        (Finset.univ.image fun i : Fin 30 ↦ σ i v) ∪
          (Finset.univ.image fun i : Fin 30 ↦ (σ i).symm v) := by
      intro w hw
      rw [SimpleGraph.mem_neighborFinset] at hw
      obtain ⟨_, i, h | h⟩ := hw
      · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, h⟩)
      · exact Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, (σ i).symm_apply_eq.mpr h.symm⟩)
    calc G.degree v = (G.neighborFinset v).card := rfl
      _ ≤ ((Finset.univ.image fun i : Fin 30 ↦ σ i v) ∪
            (Finset.univ.image fun i : Fin 30 ↦ (σ i).symm v)).card := Finset.card_le_card hsub
      _ ≤ (Finset.univ.image fun i : Fin 30 ↦ σ i v).card +
            (Finset.univ.image fun i : Fin 30 ↦ (σ i).symm v).card := Finset.card_union_le _ _
      _ ≤ (Finset.univ : Finset (Fin 30)).card + (Finset.univ : Finset (Fin 30)).card :=
            Nat.add_le_add Finset.card_image_le Finset.card_image_le
      _ = 60 := by simp
  · intro S hS
    obtain ⟨i, hi⟩ := hσ S hS
    let T := S.filter fun u ↦ σ i u ∉ S
    let f : V → V × V := fun u ↦ (u, σ i u)
    have hf_inj : Function.Injective f := fun _ _ h ↦ congrArg Prod.fst h
    have hsub : T.image f ⊆ (S ×ˢ Sᶜ).filter fun p ↦ G.Adj p.1 p.2 := by
      intro p hp
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hp
      simp only [T, Finset.mem_filter] at hu
      simp only [f, Finset.mem_filter, Finset.mem_product, Finset.mem_compl]
      refine ⟨⟨hu.1, hu.2⟩, ?_, i, Or.inl rfl⟩
      intro heq
      exact hu.2 (heq ▸ hu.1)
    have hcard : T.card ≤ cutEdgeCount G S := by
      unfold cutEdgeCount
      calc T.card = (T.image f).card := (Finset.card_image_of_injective T hf_inj).symm
        _ ≤ _ := Finset.card_le_card hsub
    have hnat : S.card ≤ 10 * cutEdgeCount G S := hi.trans (Nat.mul_le_mul_left 10 hcard)
    have hreal : (S.card : ℝ) ≤ 10 * (cutEdgeCount G S : ℝ) := by exact_mod_cast hnat
    linarith only [hreal]

/-- Unconditional existence of a bounded-degree bipartite simple edge expander on `V ⊕ V`
(with all edges crossing between `.inl` and `.inr`), max degree `≤ 61`, and edge expansion
`≥ 1/41`. -/
theorem exists_bipartite_expander (V : Type*) [Fintype V] [DecidableEq V] :
    ∃ (G : SimpleGraph (V ⊕ V)) (_ : DecidableRel G.Adj),
      (∀ u v, G.Adj u v → u.isLeft ≠ v.isLeft) ∧ IsEdgeExpander G 61 (1 / 41) := by
  obtain ⟨σ, hσ⟩ := Cslib.exists_perms_card_le_mul_card_filter_notMem V
  let E : V → V → Prop := fun u v ↦ u = v ∨ ∃ i : Fin 30, σ i u = v ∨ σ i v = u
  let G : SimpleGraph (V ⊕ V) :=
    { Adj a b := match a, b with
        | .inl u, .inr v => E u v
        | .inr v, .inl u => E u v
        | _, _ => False
      symm := ⟨fun a b h ↦ by cases a <;> cases b <;> exact h⟩
      loopless := ⟨fun a h ↦ by cases a <;> exact h⟩ }
  let instDec : DecidableRel G.Adj := fun a b ↦ by
    cases a <;> cases b
    · exact isFalse id
    · exact inferInstanceAs (Decidable (E _ _))
    · exact inferInstanceAs (Decidable (E _ _))
    · exact isFalse id
  refine ⟨G, instDec, ?_, ?_, ?_⟩
  · intro a b hab
    cases a <;> cases b <;> simp [G] at hab ⊢
  · intro a
    cases a with
    | inl u =>
      have hsub : G.neighborFinset (.inl u) ⊆
          ({Sum.inr u} : Finset (V ⊕ V)) ∪
            ((Finset.univ.image fun i : Fin 30 ↦ Sum.inr (σ i u)) ∪
              (Finset.univ.image fun i : Fin 30 ↦ Sum.inr ((σ i).symm u))) := by
        intro b hb
        rw [SimpleGraph.mem_neighborFinset] at hb
        cases b with
        | inl _ => exact False.elim hb
        | inr v =>
          rcases hb with rfl | ⟨i, h | h⟩
          · exact Finset.mem_union_left _ (Finset.mem_singleton_self _)
          · exact Finset.mem_union_right _ (Finset.mem_union_left _
              (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, congrArg Sum.inr h⟩))
          · exact Finset.mem_union_right _ (Finset.mem_union_right _
              (Finset.mem_image.mpr ⟨i, Finset.mem_univ i,
                congrArg Sum.inr ((σ i).symm_apply_eq.mpr h.symm)⟩))
      calc G.degree (.inl u) = (G.neighborFinset (.inl u)).card := rfl
        _ ≤ _ := Finset.card_le_card hsub
        _ ≤ ({Sum.inr u} : Finset (V ⊕ V)).card +
              ((Finset.univ.image fun i : Fin 30 ↦ Sum.inr (σ i u)).card +
                (Finset.univ.image fun i : Fin 30 ↦ Sum.inr ((σ i).symm u)).card) :=
              (Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le _ _) _)
        _ ≤ 1 + ((Finset.univ : Finset (Fin 30)).card + (Finset.univ : Finset (Fin 30)).card) := by
              simp only [Finset.card_singleton]
              exact Nat.add_le_add_left (Nat.add_le_add Finset.card_image_le Finset.card_image_le) 1
        _ = 61 := by simp
    | inr v =>
      have hsub : G.neighborFinset (.inr v) ⊆
          ({Sum.inl v} : Finset (V ⊕ V)) ∪
            ((Finset.univ.image fun i : Fin 30 ↦ Sum.inl ((σ i).symm v)) ∪
              (Finset.univ.image fun i : Fin 30 ↦ Sum.inl (σ i v))) := by
        intro b hb
        rw [SimpleGraph.mem_neighborFinset] at hb
        cases b with
        | inr _ => exact False.elim hb
        | inl u =>
          rcases hb with rfl | ⟨i, h | h⟩
          · exact Finset.mem_union_left _ (Finset.mem_singleton_self _)
          · exact Finset.mem_union_right _ (Finset.mem_union_left _
              (Finset.mem_image.mpr ⟨i, Finset.mem_univ i,
                congrArg Sum.inl ((σ i).symm_apply_eq.mpr h.symm)⟩))
          · exact Finset.mem_union_right _ (Finset.mem_union_right _
              (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, congrArg Sum.inl h⟩))
      calc G.degree (.inr v) = (G.neighborFinset (.inr v)).card := rfl
        _ ≤ _ := Finset.card_le_card hsub
        _ ≤ ({Sum.inl v} : Finset (V ⊕ V)).card +
              ((Finset.univ.image fun i : Fin 30 ↦ Sum.inl ((σ i).symm v)).card +
                (Finset.univ.image fun i : Fin 30 ↦ Sum.inl (σ i v)).card) :=
              (Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le _ _) _)
        _ ≤ 1 + ((Finset.univ : Finset (Fin 30)).card + (Finset.univ : Finset (Fin 30)).card) := by
              simp only [Finset.card_singleton]
              exact Nat.add_le_add_left (Nat.add_le_add Finset.card_image_le Finset.card_image_le) 1
        _ = 61 := by simp
  · intro S hS
    let SL : Finset V := Finset.univ.filter fun u ↦ Sum.inl u ∈ S
    let SR : Finset V := Finset.univ.filter fun v ↦ Sum.inr v ∈ S
    have hS_eq : S = (SL.image Sum.inl) ∪ (SR.image Sum.inr) := by
      ext a
      cases a with
      | inl u => simp [SL]
      | inr v => simp [SR]
    have hdisj : Disjoint (SL.image Sum.inl) (SR.image Sum.inr) := by
      rw [Finset.disjoint_left]
      intro a ha1 ha2
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp ha1
      obtain ⟨v, _, h⟩ := Finset.mem_image.mp ha2
      cases h
    have hS_card : S.card = SL.card + SR.card := by
      rw [hS_eq, Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injective _ Sum.inl_injective,
        Finset.card_image_of_injective _ Sum.inr_injective]
    have hcard_sum : Fintype.card (V ⊕ V) = 2 * Fintype.card V := by
      rw [Fintype.card_sum]; omega
    have hSLR_le : SL.card + SR.card ≤ Fintype.card V := by omega
    let e := cutEdgeCount G S
    have hdiffL : (SL \ SR).card ≤ e := by
      let f : V → (V ⊕ V) × (V ⊕ V) := fun u ↦ (.inl u, .inr u)
      have hf_inj : Function.Injective f := fun _ _ h ↦ Sum.inl.inj (congrArg Prod.fst h)
      have hsub : (SL \ SR).image f ⊆ (S ×ˢ Sᶜ).filter fun p ↦ G.Adj p.1 p.2 := by
        intro p hp
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hp
        simp only [Finset.mem_sdiff, SL, SR, Finset.mem_filter, Finset.mem_univ, true_and] at hu
        simp only [f, Finset.mem_filter, Finset.mem_product, Finset.mem_compl]
        exact ⟨⟨hu.1, hu.2⟩, Or.inl rfl⟩
      calc (SL \ SR).card = ((SL \ SR).image f).card :=
              (Finset.card_image_of_injective _ hf_inj).symm
        _ ≤ e := Finset.card_le_card hsub
    have hdiffR : (SR \ SL).card ≤ e := by
      let f : V → (V ⊕ V) × (V ⊕ V) := fun v ↦ (.inr v, .inl v)
      have hf_inj : Function.Injective f := fun _ _ h ↦ Sum.inr.inj (congrArg Prod.fst h)
      have hsub : (SR \ SL).image f ⊆ (S ×ˢ Sᶜ).filter fun p ↦ G.Adj p.1 p.2 := by
        intro p hp
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hp
        simp only [Finset.mem_sdiff, SL, SR, Finset.mem_filter, Finset.mem_univ, true_and] at hv
        simp only [f, Finset.mem_filter, Finset.mem_product, Finset.mem_compl]
        exact ⟨⟨hv.1, hv.2⟩, Or.inl rfl⟩
      calc (SR \ SL).card = ((SR \ SL).image f).card :=
              (Finset.card_image_of_injective _ hf_inj).symm
        _ ≤ e := Finset.card_le_card hsub
    have hnat : S.card ≤ 41 * e := by
      rcases le_total SR.card SL.card with hle | hle
      · have h2R : 2 * SR.card ≤ Fintype.card V := by omega
        obtain ⟨i, hi⟩ := hσ SR h2R
        let T := SR.filter fun v ↦ σ i v ∉ SR
        let T1 := T.filter fun v ↦ σ i v ∉ SL
        let T2 := T.filter fun v ↦ σ i v ∈ SL
        have hiT : SR.card ≤ 10 * T.card := hi
        have hT_split : T.card ≤ T1.card + T2.card := by
          have hsub : T ⊆ T1 ∪ T2 := by
            intro v hv
            by_cases hmem : σ i v ∈ SL
            · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hv, hmem⟩)
            · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hv, hmem⟩)
          exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
        have hT1_le : T1.card ≤ e := by
          let f : V → (V ⊕ V) × (V ⊕ V) := fun v ↦ (.inr v, .inl (σ i v))
          have hf_inj : Function.Injective f := fun _ _ h ↦ Sum.inr.inj (congrArg Prod.fst h)
          have hsub : T1.image f ⊆ (S ×ˢ Sᶜ).filter fun p ↦ G.Adj p.1 p.2 := by
            intro p hp
            obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hp
            simp only [T1, T, SL, SR, Finset.mem_filter, Finset.mem_univ, true_and] at hv
            simp only [f, Finset.mem_filter, Finset.mem_product, Finset.mem_compl]
            exact ⟨⟨hv.1.1, hv.2⟩, Or.inr ⟨i, Or.inr rfl⟩⟩
          calc T1.card = (T1.image f).card := (Finset.card_image_of_injective _ hf_inj).symm
            _ ≤ e := Finset.card_le_card hsub
        have hT2_le : T2.card ≤ (SL \ SR).card := by
          have hsub : T2.image (σ i) ⊆ SL \ SR := by
            intro w hw
            obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
            simp only [T2, T, Finset.mem_filter] at hv
            exact Finset.mem_sdiff.mpr ⟨hv.2, hv.1.2⟩
          calc T2.card = (T2.image (σ i)).card :=
                  (Finset.card_image_of_injective _ (σ i).injective).symm
            _ ≤ (SL \ SR).card := Finset.card_le_card hsub
        have hSR_le : SR.card ≤ 20 * e := by omega
        have hSL_le : SL.card ≤ SR.card + (SL \ SR).card := by
          have hsub : SL ⊆ SR ∪ (SL \ SR) := by
            intro u hu
            by_cases hmem : u ∈ SR
            · exact Finset.mem_union_left _ hmem
            · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hu, hmem⟩)
          exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
        omega
      · have h2L : 2 * SL.card ≤ Fintype.card V := by omega
        obtain ⟨i, hi⟩ := hσ SL h2L
        let T := SL.filter fun u ↦ σ i u ∉ SL
        let T1 := T.filter fun u ↦ σ i u ∉ SR
        let T2 := T.filter fun u ↦ σ i u ∈ SR
        have hiT : SL.card ≤ 10 * T.card := hi
        have hT_split : T.card ≤ T1.card + T2.card := by
          have hsub : T ⊆ T1 ∪ T2 := by
            intro u hu
            by_cases hmem : σ i u ∈ SR
            · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hu, hmem⟩)
            · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hu, hmem⟩)
          exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
        have hT1_le : T1.card ≤ e := by
          let f : V → (V ⊕ V) × (V ⊕ V) := fun u ↦ (.inl u, .inr (σ i u))
          have hf_inj : Function.Injective f := fun _ _ h ↦ Sum.inl.inj (congrArg Prod.fst h)
          have hsub : T1.image f ⊆ (S ×ˢ Sᶜ).filter fun p ↦ G.Adj p.1 p.2 := by
            intro p hp
            obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hp
            simp only [T1, T, SL, SR, Finset.mem_filter, Finset.mem_univ, true_and] at hu
            simp only [f, Finset.mem_filter, Finset.mem_product, Finset.mem_compl]
            exact ⟨⟨hu.1.1, hu.2⟩, Or.inr ⟨i, Or.inl rfl⟩⟩
          calc T1.card = (T1.image f).card := (Finset.card_image_of_injective _ hf_inj).symm
            _ ≤ e := Finset.card_le_card hsub
        have hT2_le : T2.card ≤ (SR \ SL).card := by
          have hsub : T2.image (σ i) ⊆ SR \ SL := by
            intro w hw
            obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hw
            simp only [T2, T, Finset.mem_filter] at hu
            exact Finset.mem_sdiff.mpr ⟨hu.2, hu.1.2⟩
          calc T2.card = (T2.image (σ i)).card :=
                  (Finset.card_image_of_injective _ (σ i).injective).symm
            _ ≤ (SR \ SL).card := Finset.card_le_card hsub
        have hSL_le : SL.card ≤ 20 * e := by omega
        have hSR_le : SR.card ≤ SL.card + (SR \ SL).card := by
          have hsub : SR ⊆ SL ∪ (SR \ SL) := by
            intro v hv
            by_cases hmem : v ∈ SL
            · exact Finset.mem_union_left _ hmem
            · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hv, hmem⟩)
          exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
        omega
    have hreal : (S.card : ℝ) ≤ 41 * (e : ℝ) := by exact_mod_cast hnat
    linarith only [hreal]

/-! ### Shortest-Path Distance LP Solution and Expander Instances -/

/-- Shortest-path metric LP solution `x_{uv} = min(ε · d_G(u, v), 1)` (with `d_G(u, v) = ∞`
mapped to `1`), from Section 6 (`main.tex:1214-1215`). -/
noncomputable def distLP {V : Type*} (G : SimpleGraph V) (ε : ℝ) (u v : V) : ℝ :=
  WithTop.recTopCoe (1 : ℝ) (fun d : ℕ ↦ min (ε * (d : ℝ)) 1) (G.edist u v)

theorem distLP_eq_of_edist_eq_top {V : Type*} {G : SimpleGraph V} {ε : ℝ} {u v : V}
    (h : G.edist u v = ⊤) : distLP G ε u v = 1 := by
  rw [distLP, h]; rfl

theorem distLP_eq_of_edist_eq_coe {V : Type*} {G : SimpleGraph V} {ε : ℝ} {u v : V} {d : ℕ}
    (h : G.edist u v = (d : ℕ∞)) : distLP G ε u v = min (ε * (d : ℝ)) 1 := by
  rw [distLP, h]; rfl

theorem distLP_le_one {V : Type*} (G : SimpleGraph V) (ε : ℝ) (u v : V) :
    distLP G ε u v ≤ 1 := by
  cases h : G.edist u v with
  | top => rw [distLP_eq_of_edist_eq_top h]
  | coe d => rw [distLP_eq_of_edist_eq_coe h]; exact min_le_right _ _

theorem distLP_nonneg {V : Type*} (G : SimpleGraph V) {ε : ℝ} (hε : 0 ≤ ε) (u v : V) :
    0 ≤ distLP G ε u v := by
  cases h : G.edist u v with
  | top => rw [distLP_eq_of_edist_eq_top h]; norm_num
  | coe d =>
    rw [distLP_eq_of_edist_eq_coe h]
    exact le_min (mul_nonneg hε (Nat.cast_nonneg d)) (by norm_num)

theorem distLP_eq_min_of_adj {V : Type*} {G : SimpleGraph V} {ε : ℝ} {u v : V}
    (h : G.Adj u v) : distLP G ε u v = min ε 1 := by
  have h1 : G.edist u v = ((1 : ℕ) : ℕ∞) := by
    simpa using SimpleGraph.edist_eq_one_iff_adj.mpr h
  rw [distLP_eq_of_edist_eq_coe h1]
  simp

/-- Feasibility of `distLP G ε` for any simple graph `G` and any `ε ≥ 0`. -/
theorem isFeasibleLP_distLP {V : Type*} (G : SimpleGraph V) {ε : ℝ} (hε : 0 ≤ ε) :
    IsFeasibleLP (distLP G ε) where
  triangle u v w := by
    have htri := G.edist_triangle (u := u) (v := v) (w := w)
    cases huv : G.edist u v with
    | top =>
      rw [distLP_eq_of_edist_eq_top huv]
      have h1 := distLP_le_one G ε u w
      have h2 := distLP_nonneg G hε v w
      linarith only [h1, h2]
    | coe a =>
      cases hvw : G.edist v w with
      | top =>
        rw [distLP_eq_of_edist_eq_top hvw]
        have h1 := distLP_le_one G ε u w
        have h2 := distLP_nonneg G hε u v
        linarith only [h1, h2]
      | coe b =>
        rw [huv, hvw] at htri
        cases huw : G.edist u w with
        | top =>
          rw [huw] at htri
          exact absurd htri (by rw [← Nat.cast_add]; exact not_le.mpr (WithTop.coe_lt_top _))
        | coe c =>
          rw [huw] at htri
          have hle : c ≤ a + b := by
            rw [← Nat.cast_add, Nat.cast_le] at htri
            exact htri
          rw [distLP_eq_of_edist_eq_coe huw, distLP_eq_of_edist_eq_coe huv,
            distLP_eq_of_edist_eq_coe hvw]
          have hcle : (c : ℝ) ≤ (a : ℝ) + (b : ℝ) := by exact_mod_cast hle
          rcases le_total (ε * (a : ℝ)) 1 with ha | ha
          · rcases le_total (ε * (b : ℝ)) 1 with hb | hb
            · rw [min_eq_left ha, min_eq_left hb]
              have hm := mul_le_mul_of_nonneg_left hcle hε
              exact (min_le_left _ _).trans (by linarith only [hm])
            · rw [min_eq_right hb]
              have hnn : 0 ≤ min (ε * (a : ℝ)) 1 :=
                le_min (mul_nonneg hε (Nat.cast_nonneg a)) (by norm_num)
              exact (min_le_right _ _).trans (by linarith only [hnn])
          · rw [min_eq_right ha]
            have hnn : 0 ≤ min (ε * (b : ℝ)) 1 :=
              le_min (mul_nonneg hε (Nat.cast_nonneg b)) (by norm_num)
            exact (min_le_right _ _).trans (by linarith only [hnn])
  symm u v := by simp [distLP, SimpleGraph.edist_comm]
  diag u := by
    have h0 : G.edist u u = ((0 : ℕ) : ℕ∞) := by simp
    rw [distLP_eq_of_edist_eq_coe h0]
    simp
  nonneg u v := distLP_nonneg G hε u v
  le_one u v := distLP_le_one G ε u v

/-- Correlation clustering instance on a complete graph built from a simple graph `G`:
positive edges are edges of `G` (weight `1`), negative edges are non-edges of `G` (weight `α`). -/
def expanderCC {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ) (hα0 : 0 ≤ α) : CCInstance V where
  sign u v := decide (G.Adj u v)
  sign_symm u v := by simp [G.adj_comm]
  weight u v := if u = v then 0 else if G.Adj u v then 1 else α
  weight_symm u v := by
    by_cases huv : u = v
    · subst huv; simp
    · have hvu : v ≠ u := Ne.symm huv
      simp [huv, hvu, G.adj_comm]
  weight_nonneg u v := by split_ifs <;> linarith

theorem expanderCC_sign {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ) (hα0 : 0 ≤ α) (u v : V) :
    (expanderCC G α hα0).sign u v = decide (G.Adj u v) := by
  rfl

theorem expanderCC_weight {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ) (hα0 : 0 ≤ α) (u v : V) :
    (expanderCC G α hα0).weight u v = if u = v then 0 else if G.Adj u v then 1 else α := by
  rfl

theorem isAsymmetric_expanderCC {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    (expanderCC G α hα0.le).IsAsymmetric α 1 where
  alpha_pos := hα0
  alpha_le_one := hα1
  scale_pos := by norm_num
  pos_weight_ge {u v} huv hpos := by
    have hadj : G.Adj u v := by simpa [expanderCC] using hpos
    simp [expanderCC, huv, hadj, hα1]
  pos_weight_le {u v} huv hpos := by
    have hadj : G.Adj u v := by simpa [expanderCC] using hpos
    simp [expanderCC, huv, hadj]
  neg_weight_ge {u v} huv hneg := by
    have hnadj : ¬ G.Adj u v := by simpa [expanderCC] using hneg
    simp [expanderCC, huv, hnadj]

/-- Correlation clustering instance on a complete bipartite graph `V ⊕ V` built from a bipartite
simple graph `G`: cross-edges in `G` are positive (weight `1`), cross non-edges are negative
(weight `α`), and same-side pairs have weight `0`. -/
def bipartiteExpanderCC {V : Type*}
    (G : SimpleGraph (V ⊕ V)) [DecidableRel G.Adj] (α : ℝ) (hα0 : 0 ≤ α) :
    CCInstance (V ⊕ V) where
  sign u v := decide (G.Adj u v)
  sign_symm u v := by simp [G.adj_comm]
  weight u v := if u.isLeft = v.isLeft then 0 else if G.Adj u v then 1 else α
  weight_symm u v := by
    by_cases h : u.isLeft = v.isLeft
    · simp only [h, ↓reduceIte]
    · have h' : v.isLeft ≠ u.isLeft := Ne.symm h
      simp only [h, h', ↓reduceIte, G.adj_comm]
  weight_nonneg u v := by split_ifs <;> linarith

theorem isAsymmetricBipartite_bipartiteExpanderCC {V : Type*}
    (G : SimpleGraph (V ⊕ V)) [DecidableRel G.Adj] {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    (bipartiteExpanderCC G α hα0.le).IsAsymmetricBipartite α 1 where
  alpha_pos := hα0
  alpha_le_one := hα1
  scale_pos := by norm_num
  same_left_zero u v := by simp [bipartiteExpanderCC]
  same_right_zero u v := by simp [bipartiteExpanderCC]
  cross_pos_ge u v hpos := by
    have hadj : G.Adj (.inl u) (.inr v) := by simpa [bipartiteExpanderCC] using hpos
    simp [bipartiteExpanderCC, hadj, hα1]
  cross_pos_le u v hpos := by
    have hadj : G.Adj (.inl u) (.inr v) := by simpa [bipartiteExpanderCC] using hpos
    simp [bipartiteExpanderCC, hadj]
  cross_neg_ge u v hneg := by
    have hnadj : ¬ G.Adj (.inl u) (.inr v) := by simpa [bipartiteExpanderCC] using hneg
    simp [bipartiteExpanderCC, hnadj]

theorem lpCost_bipartiteExpanderCC_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph (V ⊕ V)) [DecidableRel G.Adj] (hbip : ∀ u v, G.Adj u v → u.isLeft ≠ v.isLeft)
    {α : ℝ} (hα0 : 0 ≤ α) {x : V ⊕ V → V ⊕ V → ℝ} (hx : IsFeasibleLP x) :
    (bipartiteExpanderCC G α hα0).lpCost x ≤ (expanderCC G α hα0).lpCost x := by
  rw [← CCInstance.lpCostOn_univ, ← CCInstance.lpCostOn_univ,
    CCInstance.lpCostOn_eq, CCInstance.lpCostOn_eq]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ ?_
  by_cases huv : u = v
  · subst huv; simp
  · by_cases hadj : G.Adj u v
    · have hdiff : u.isLeft ≠ v.isLeft := hbip u v hadj
      simp [bipartiteExpanderCC, expanderCC, huv, hadj, hdiff]
    · simp only [bipartiteExpanderCC, expanderCC, huv, ne_eq, not_false_eq_true, ↓reduceIte,
        hadj, decide_false, Bool.false_eq_true]
      have h1x : 0 ≤ 1 - x u v := sub_nonneg.mpr (hx.le_one u v)
      split_ifs
      · simp [mul_nonneg hα0 h1x]
      · exact le_rfl

/-! ### LP Upper Bound and Integral OPT Lower Bounds -/

/-- LP cost upper bound for `expanderCC G α` evaluated at `distLP G ε` with
`ε = 2 * log (D + 1) / log n`, generalizing Lemma `lemma:gap-computation` (`main.tex:1214-1227`)
from `D = 3` to any max-degree `D ≥ 1`. -/
theorem lpCost_expanderCC_distLP_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {D : ℕ} (hD1 : 1 ≤ D)
    (hD : ∀ v : V, G.degree v ≤ D) {α : ℝ} (hα0 : 0 ≤ α)
    (hn2 : 2 ≤ Fintype.card V) :
    let n : ℝ := (Fintype.card V : ℝ)
    let ε : ℝ := 2 * Real.log ((D : ℝ) + 1) / Real.log n
    (expanderCC G α hα0).lpCost (distLP G ε) ≤
      (D : ℝ) * Real.log ((D : ℝ) + 1) * n / Real.log n +
        (1 / 2) * α * n * Real.sqrt n := by
  intro n ε
  have hn2_r : (2 : ℝ) ≤ n := by dsimp only [n]; exact_mod_cast hn2
  have hn_pos : (0 : ℝ) < n := by linarith only [hn2_r]
  have hlogn_pos : 0 < Real.log n := Real.log_pos (by linarith only [hn2_r])
  have hD1_r : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD1
  have hlogD_pos : 0 < Real.log ((D : ℝ) + 1) := Real.log_pos (by linarith only [hD1_r])
  have hε_pos : 0 < ε := by positivity
  let r : ℕ := Nat.floor (Real.log n / (2 * Real.log ((D : ℝ) + 1)))
  have hsplit : (expanderCC G α hα0).lpCost (distLP G ε) =
      (1 / 2) * (∑ u : V, ∑ v : V, if G.Adj u v then distLP G ε u v else 0) +
      (1 / 2) * (∑ u : V, ∑ v : V,
        if u ≠ v ∧ ¬ G.Adj u v then α * (1 - distLP G ε u v) else 0) := by
    rw [← CCInstance.lpCostOn_univ, CCInstance.lpCostOn_eq, ← mul_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases huv : u = v
    · subst huv
      simp
    · by_cases hadj : G.Adj u v
      · simp [expanderCC, huv, hadj]
      · simp [expanderCC, huv, hadj]
  have hpos_bound : (1 / 2) * (∑ u : V, ∑ v : V, if G.Adj u v then distLP G ε u v else 0) ≤
      (D : ℝ) * Real.log ((D : ℝ) + 1) * n / Real.log n := by
    have hinner : ∀ u : V,
        (∑ v : V, if G.Adj u v then distLP G ε u v else 0) ≤ (D : ℝ) * ε := by
      intro u
      have h1 : (∑ v : V, if G.Adj u v then distLP G ε u v else 0) ≤
          ∑ v : V, if G.Adj u v then ε else 0 := by
        refine Finset.sum_le_sum fun v _ ↦ ?_
        split_ifs with hadj
        · rw [distLP_eq_min_of_adj hadj]; exact min_le_left _ _
        · exact le_rfl
      have h2 : (∑ v : V, if G.Adj u v then ε else 0) = (G.degree u : ℝ) * ε := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        congr 1
        have hfilt : Finset.univ.filter (fun v ↦ G.Adj u v) = G.neighborFinset u := by
          ext v; simp [SimpleGraph.mem_neighborFinset]
        rw [hfilt]
        rfl
      exact h1.trans (h2.le.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hD u) hε_pos.le))
    have hsum : (∑ u : V, ∑ v : V, if G.Adj u v then distLP G ε u v else 0) ≤
        n * ((D : ℝ) * ε) := by
      calc (∑ u : V, ∑ v : V, if G.Adj u v then distLP G ε u v else 0)
          ≤ ∑ _u : V, (D : ℝ) * ε := Finset.sum_le_sum fun u _ ↦ hinner u
        _ = n * ((D : ℝ) * ε) := by simp [n]
    have hEq : (1 / 2) * (n * ((D : ℝ) * ε)) =
        (D : ℝ) * Real.log ((D : ℝ) + 1) * n / Real.log n := by
      simp only [ε]
      field_simp
    linarith only [hsum, hEq]
  have hneg_bound : (1 / 2) * (∑ u : V, ∑ v : V,
        if u ≠ v ∧ ¬ G.Adj u v then α * (1 - distLP G ε u v) else 0) ≤
      (1 / 2) * α * n * Real.sqrt n := by
    have hpow_le : ((D + 1 : ℕ) : ℝ) ^ r ≤ Real.sqrt n := by
      have hr_le : (r : ℝ) ≤ Real.log n / (2 * Real.log ((D : ℝ) + 1)) :=
        Nat.floor_le (by positivity)
      have hmul : (r : ℝ) * Real.log ((D : ℝ) + 1) ≤ Real.log n / 2 := by
        have h := mul_le_mul_of_nonneg_right hr_le hlogD_pos.le
        have hEq : Real.log n / (2 * Real.log ((D : ℝ) + 1)) * Real.log ((D : ℝ) + 1) =
            Real.log n / 2 := by field_simp
        linarith only [h, hEq]
      have hD_pos : (0 : ℝ) < (D : ℝ) + 1 := by positivity
      calc ((D + 1 : ℕ) : ℝ) ^ r = ((D : ℝ) + 1) ^ r := by push_cast; rfl
        _ = Real.exp ((r : ℝ) * Real.log ((D : ℝ) + 1)) := by
            rw [← Real.rpow_natCast, Real.rpow_def_of_pos hD_pos, mul_comm]
        _ ≤ Real.exp (Real.log n / 2) := Real.exp_le_exp.mpr hmul
        _ = Real.sqrt n := by
            rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hn_pos, div_eq_mul_inv, mul_comm]
            ring_nf
    have hinner : ∀ u : V,
        (∑ v : V, if u ≠ v ∧ ¬ G.Adj u v then α * (1 - distLP G ε u v) else 0) ≤
          α * Real.sqrt n := by
      intro u
      classical
      have hterm : ∀ v : V,
          (if u ≠ v ∧ ¬ G.Adj u v then α * (1 - distLP G ε u v) else 0) ≤
            if G.edist u v ≤ (r : ℕ∞) then α else 0 := by
        intro v
        by_cases hball : G.edist u v ≤ (r : ℕ∞)
        · simp only [hball, ↓reduceIte]
          split_ifs
          · have h0 := distLP_nonneg G hε_pos.le u v
            nlinarith
          · exact hα0
        · simp only [hball, ↓reduceIte]
          split_ifs
          · have hdist1 : distLP G ε u v = 1 := by
              cases hd : G.edist u v with
              | top => exact distLP_eq_of_edist_eq_top hd
              | coe d =>
                rw [distLP_eq_of_edist_eq_coe hd]
                have hlt : r < d := by
                  rw [hd, Nat.cast_le] at hball
                  exact not_le.mp hball
                have hd_gt : Real.log n / (2 * Real.log ((D : ℝ) + 1)) < (d : ℝ) := by
                  have hfl := Nat.lt_floor_add_one (Real.log n / (2 * Real.log ((D : ℝ) + 1)))
                  have hd_ge : (r : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast hlt
                  linarith only [hfl, hd_ge]
                have hεd : 1 ≤ ε * (d : ℝ) := by
                  have hm := mul_lt_mul_of_pos_left hd_gt hε_pos
                  have hEq : ε * (Real.log n / (2 * Real.log ((D : ℝ) + 1))) = 1 := by
                    simp only [ε]; field_simp
                  linarith only [hm, hEq]
                exact min_eq_right hεd
            rw [hdist1]; ring_nf; exact le_rfl
          · exact le_rfl
      have h1 : (∑ v : V, if u ≠ v ∧ ¬ G.Adj u v then α * (1 - distLP G ε u v) else 0) ≤
          ∑ v : V, if G.edist u v ≤ (r : ℕ∞) then α else 0 :=
        Finset.sum_le_sum fun v _ ↦ hterm v
      have h2 : (∑ v : V, if G.edist u v ≤ (r : ℕ∞) then α else 0) =
          ((Finset.univ.filter fun v : V ↦ G.edist u v ≤ (r : ℕ∞)).card : ℝ) * α := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hcard : ((Finset.univ.filter fun v : V ↦ G.edist u v ≤ (r : ℕ∞)).card : ℝ) ≤
          ((D + 1 : ℕ) : ℝ) ^ r := by
        exact_mod_cast SimpleGraph.card_edist_le_le hD u r
      calc (∑ v : V, if u ≠ v ∧ ¬ G.Adj u v then α * (1 - distLP G ε u v) else 0)
          ≤ ((Finset.univ.filter fun v : V ↦ G.edist u v ≤ (r : ℕ∞)).card : ℝ) * α :=
              h1.trans h2.le
        _ ≤ (((D + 1 : ℕ) : ℝ) ^ r) * α := mul_le_mul_of_nonneg_right hcard hα0
        _ ≤ Real.sqrt n * α := mul_le_mul_of_nonneg_right hpow_le hα0
        _ = α * Real.sqrt n := mul_comm _ _
    have hsum : (∑ u : V, ∑ v : V,
        if u ≠ v ∧ ¬ G.Adj u v then α * (1 - distLP G ε u v) else 0) ≤
          n * (α * Real.sqrt n) := by
      calc _ ≤ ∑ _u : V, α * Real.sqrt n := Finset.sum_le_sum fun u _ ↦ hinner u
        _ = n * (α * Real.sqrt n) := by simp [n]
    linarith only [hsum]
  rw [hsplit]
  linarith only [hpos_bound, hneg_bound]

/-- Shared Case 1 lower bound: if every equivalence class of `r` has strictly fewer than `0.9 n`
vertices in a `(D, h)`-edge expander `G`, then at least `(h / 10) * n` unordered edges of `G` are
cut by `r`. -/
private theorem cut_edges_ge_of_no_large_cluster {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {D : ℕ} {h : ℝ}
    (hexp : IsEdgeExpander G D h) (hh0 : 0 ≤ h) (r : Setoid V) [DecidableRel r.r]
    (hsmall : ∀ u : V, ((Finset.univ.filter fun v ↦ r.r u v).card : ℝ) <
      (9 / 10 : ℝ) * (Fintype.card V : ℝ)) :
    h / 10 * (Fintype.card V : ℝ) ≤
      (1 / 2) * ∑ u : V, ∑ v : V, if G.Adj u v ∧ ¬ r.r u v then (1 : ℝ) else 0 := by
  let cls : V → Finset V := fun u ↦ Finset.univ.filter fun v ↦ r.r u v
  let classes : Finset (Finset V) := Finset.univ.image cls
  have hmem_cls : ∀ u v, v ∈ cls u ↔ r.r u v := fun u v ↦ by simp [cls]
  have hcls_eq : ∀ u v, r.r u v → cls u = cls v := by
    intro u v huv
    ext w
    simp only [cls, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun huw ↦ r.trans (r.symm huv) huw, fun hvw ↦ r.trans huv hvw⟩
  have hcls_disj : Set.PairwiseDisjoint (classes : Set (Finset V)) id := by
    intro C₁ hC₁ C₂ hC₂ hne
    obtain ⟨u₁, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hC₁)
    obtain ⟨u₂, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hC₂)
    rw [Function.onFun, Finset.disjoint_left]
    intro w hw1 hw2
    simp only [id_eq, hmem_cls] at hw1 hw2
    exact hne (hcls_eq u₁ u₂ (r.trans hw1 (r.symm hw2)))
  have hbiUnion : classes.biUnion id = Finset.univ := by
    ext u
    simp only [Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true]
    exact ⟨cls u, Finset.mem_image.mpr ⟨u, Finset.mem_univ u, rfl⟩,
      (hmem_cls u u).mpr (r.refl u)⟩
  have hsum_card : ∑ C ∈ classes, (C.card : ℝ) = (Fintype.card V : ℝ) := by
    have hnat : ∑ C ∈ classes, C.card = Fintype.card V := by
      have h1 := Finset.card_biUnion hcls_disj
      simp only [id_eq, hbiUnion, Finset.card_univ] at h1
      exact h1.symm
    exact_mod_cast hnat
  have hrew : ∑ C ∈ classes, (cutEdgeCount G C : ℝ) =
      ∑ u : V, ∑ v : V, if G.Adj u v ∧ ¬ r.r u v then (1 : ℝ) else 0 := by
    calc ∑ C ∈ classes, (cutEdgeCount G C : ℝ)
        = ∑ C ∈ classes, ∑ u ∈ C, ∑ v ∈ Cᶜ, if G.Adj u v then (1 : ℝ) else 0 :=
            Finset.sum_congr rfl fun C _ ↦ cutEdgeCount_eq_sum G C
      _ = ∑ C ∈ classes, ∑ u ∈ C, ∑ v : V, if G.Adj u v ∧ ¬ r.r u v then (1 : ℝ) else 0 := by
            refine Finset.sum_congr rfl fun C hC ↦ Finset.sum_congr rfl fun u hu ↦ ?_
            obtain ⟨u₀, _, rfl⟩ := Finset.mem_image.mp hC
            have hCu : cls u₀ = cls u := hcls_eq u₀ u ((hmem_cls u₀ u).mp hu)
            rw [hCu, ← Finset.sum_filter]
            have hfilt : (Finset.univ.filter fun v ↦ G.Adj u v ∧ ¬ r.r u v) =
                ((cls u)ᶜ).filter fun v ↦ G.Adj u v := by
              ext v; simp [cls, and_comm]
            rw [← hfilt, Finset.sum_filter]
      _ = ∑ u : V, ∑ v : V, if G.Adj u v ∧ ¬ r.r u v then (1 : ℝ) else 0 := by
            have h1 := Finset.sum_biUnion hcls_disj
              (f := fun u ↦ ∑ v : V, if G.Adj u v ∧ ¬ r.r u v then (1 : ℝ) else 0)
            simp only [id_eq, hbiUnion] at h1
            exact h1.symm
  rw [← hrew]
  by_cases hhalf : ∃ C ∈ classes, Fintype.card V < 2 * C.card
  · obtain ⟨C, hC_mem, hC_gt⟩ := hhalf
    obtain ⟨u₀, _, rfl⟩ := Finset.mem_image.mp hC_mem
    have hCc_le : 2 * (cls u₀)ᶜ.card ≤ Fintype.card V := by
      rw [Finset.card_compl]; omega
    have hCc_ge : (1 / 10 : ℝ) * (Fintype.card V : ℝ) ≤ ((cls u₀)ᶜ.card : ℝ) := by
      have hadd : ((cls u₀).card : ℝ) + ((cls u₀)ᶜ.card : ℝ) = (Fintype.card V : ℝ) := by
        exact_mod_cast Finset.card_add_card_compl (cls u₀)
      have hlt := hsmall u₀
      linarith only [hadd, hlt]
    have hcutC : h * ((cls u₀)ᶜ.card : ℝ) ≤ (cutEdgeCount G (cls u₀) : ℝ) := by
      rw [← cutEdgeCount_compl]
      exact hexp.2 (cls u₀)ᶜ hCc_le
    have hcut_double : 2 * (cutEdgeCount G (cls u₀) : ℝ) ≤
        ∑ C' ∈ classes, (cutEdgeCount G C' : ℝ) := by
      have hCc_eq : (classes.erase (cls u₀)).biUnion id = (cls u₀)ᶜ := by
        ext u
        simp only [Finset.mem_biUnion, Finset.mem_erase, id_eq, Finset.mem_compl]
        constructor
        · rintro ⟨C', ⟨hne, hC'⟩, hu⟩ huC
          have hd := hcls_disj (Finset.mem_coe.mpr hC') (Finset.mem_coe.mpr hC_mem) hne
          exact Finset.disjoint_left.mp hd hu huC
        · intro hu
          refine ⟨cls u, ⟨?_, Finset.mem_image.mpr ⟨u, Finset.mem_univ u, rfl⟩⟩,
            (hmem_cls u u).mpr (r.refl u)⟩
          intro heq
          exact hu (heq ▸ (hmem_cls u u).mpr (r.refl u))
      have hdisj' : Set.PairwiseDisjoint (classes.erase (cls u₀) : Set (Finset V)) id :=
        hcls_disj.subset (Finset.coe_subset.mpr (Finset.erase_subset (cls u₀) classes))
      have h1 : (cutEdgeCount G (cls u₀)ᶜ : ℝ) ≤
          ∑ C' ∈ classes.erase (cls u₀), (cutEdgeCount G C' : ℝ) := by
        calc (cutEdgeCount G (cls u₀)ᶜ : ℝ)
            = ∑ u ∈ (cls u₀)ᶜ, ∑ v ∈ (cls u₀)ᶜᶜ, if G.Adj u v then (1 : ℝ) else 0 :=
                cutEdgeCount_eq_sum G (cls u₀)ᶜ
          _ = ∑ u ∈ (classes.erase (cls u₀)).biUnion id,
                ∑ v ∈ cls u₀, if G.Adj u v then (1 : ℝ) else 0 := by
                rw [hCc_eq, compl_compl]
          _ = ∑ C' ∈ classes.erase (cls u₀), ∑ u ∈ C',
                ∑ v ∈ cls u₀, if G.Adj u v then (1 : ℝ) else 0 :=
                Finset.sum_biUnion hdisj'
          _ ≤ ∑ C' ∈ classes.erase (cls u₀), (cutEdgeCount G C' : ℝ) := by
                refine Finset.sum_le_sum fun C' hC' ↦ ?_
                rw [cutEdgeCount_eq_sum]
                refine Finset.sum_le_sum fun u _ ↦ ?_
                have hne : C' ≠ cls u₀ := (Finset.mem_erase.mp hC').1
                have hC'm : C' ∈ classes := (Finset.mem_erase.mp hC').2
                have hd := hcls_disj (Finset.mem_coe.mpr hC_mem) (Finset.mem_coe.mpr hC'm) hne.symm
                have hsub : cls u₀ ⊆ C'ᶜ := Finset.subset_compl_iff_disjoint_right.mpr hd
                exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by
                  split_ifs <;> norm_num
      rw [cutEdgeCount_compl] at h1
      have hadd := Finset.add_sum_erase classes (fun C' ↦ (cutEdgeCount G C' : ℝ)) hC_mem
      linarith only [h1, hadd]
    have hmul := mul_le_mul_of_nonneg_left hCc_ge hh0
    linarith only [hmul, hcutC, hcut_double]
  · push Not at hhalf
    have hsum_ge : h * (Fintype.card V : ℝ) ≤ ∑ C ∈ classes, (cutEdgeCount G C : ℝ) := by
      calc h * (Fintype.card V : ℝ) = h * ∑ C ∈ classes, (C.card : ℝ) := by rw [hsum_card]
        _ = ∑ C ∈ classes, h * (C.card : ℝ) := Finset.mul_sum _ _ _
        _ ≤ ∑ C ∈ classes, (cutEdgeCount G C : ℝ) :=
            Finset.sum_le_sum fun C hC ↦ hexp.2 C (hhalf C hC)
    have hn0 : (0 : ℝ) ≤ (Fintype.card V : ℝ) := Nat.cast_nonneg _
    nlinarith only [hsum_ge, hh0, hn0]

/-- Lower bound on the cost of any clustering of `expanderCC G α` when `G` is a `(D, h)`-edge
expander (Case 1 + Case 2 of Lemma `lemma:gap-computation`, `main.tex:1229-1237`). -/
theorem clusteringCost_expanderCC_ge {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {D : ℕ} {h α : ℝ}
    (hexp : IsEdgeExpander G D h) (hh0 : 0 ≤ h) (hα0 : 0 ≤ α)
    (hnD : 4 * ((D : ℝ) + 1) ≤ (Fintype.card V : ℝ))
    (r : Setoid V) :
    min (h / 10 * (Fintype.card V : ℝ))
      (1 / 4 * α * (Fintype.card V : ℝ) ^ 2) ≤ (expanderCC G α hα0).clusteringCost r := by
  classical
  let cls : V → Finset V := fun u ↦ Finset.univ.filter fun v ↦ r.r u v
  by_cases hbig : ∃ u₀ : V, (9 / 10 : ℝ) * (Fintype.card V : ℝ) ≤ ((cls u₀).card : ℝ)
  · obtain ⟨u₀, hC_big⟩ := hbig
    have hcost_ge : (1 / 2) * (∑ u ∈ cls u₀, ∑ v ∈ cls u₀,
        if u ≠ v ∧ ¬ G.Adj u v then α else 0) ≤ (expanderCC G α hα0).clusteringCost r := by
      rw [← CCInstance.clusteringCostOn_univ, CCInstance.clusteringCostOn_eq]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      let g : V → V → ℝ := fun u v ↦
        if u ≠ v then
          if (expanderCC G α hα0).sign u v then
            (if ¬ r.r u v then (expanderCC G α hα0).weight u v else 0)
          else (if r.r u v then (expanderCC G α hα0).weight u v else 0)
        else 0
      have hg_nn : ∀ u v, 0 ≤ g u v := fun u v ↦ by
        simp only [g]; split_ifs <;> linarith [(expanderCC G α hα0).weight_nonneg u v]
      calc (∑ u ∈ cls u₀, ∑ v ∈ cls u₀, if u ≠ v ∧ ¬ G.Adj u v then α else 0)
          ≤ ∑ u ∈ cls u₀, ∑ v ∈ cls u₀, g u v := by
              refine Finset.sum_le_sum fun u hu ↦ Finset.sum_le_sum fun v hv ↦ ?_
              have hu' : r.r u₀ u := (Finset.mem_filter.mp hu).2
              have hv' : r.r u₀ v := (Finset.mem_filter.mp hv).2
              have hruv : r.r u v := r.trans (r.symm hu') hv'
              by_cases hneg : u ≠ v ∧ ¬ G.Adj u v
              · simp [g, hneg, hruv, expanderCC]
              · simp only [hneg, ↓reduceIte]; exact hg_nn u v
        _ ≤ ∑ u ∈ cls u₀, ∑ v : V, g u v :=
              Finset.sum_le_sum fun u _ ↦ Finset.sum_le_univ_sum_of_nonneg fun v ↦ hg_nn u v
        _ ≤ ∑ u : V, ∑ v : V, g u v :=
              Finset.sum_le_univ_sum_of_nonneg fun u ↦ Finset.sum_nonneg fun v _ ↦ hg_nn u v
    have hinner_ge : ∀ u ∈ cls u₀,
        α * (((cls u₀).card : ℝ) - 1 - (D : ℝ)) ≤
          ∑ v ∈ cls u₀, if u ≠ v ∧ ¬ G.Adj u v then α else 0 := by
      intro u _
      have hsub : cls u₀ ⊆ ({u} : Finset V) ∪
          (G.neighborFinset u ∪ (cls u₀).filter fun v ↦ u ≠ v ∧ ¬ G.Adj u v) := by
        intro v hv
        by_cases huv : u = v
        · subst huv; exact Finset.mem_union_left _ (Finset.mem_singleton_self _)
        · by_cases hadj : G.Adj u v
          · exact Finset.mem_union_right _
              (Finset.mem_union_left _ ((G.mem_neighborFinset u v).mpr hadj))
          · exact Finset.mem_union_right _
              (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hv, huv, hadj⟩))
      have hcard_le : (cls u₀).card ≤
          1 + (D + ((cls u₀).filter fun v ↦ u ≠ v ∧ ¬ G.Adj u v).card) := by
        calc (cls u₀).card
            ≤ ({u} ∪ (G.neighborFinset u ∪
                (cls u₀).filter fun v ↦ u ≠ v ∧ ¬ G.Adj u v)).card := Finset.card_le_card hsub
          _ ≤ 1 + (G.neighborFinset u ∪
                (cls u₀).filter fun v ↦ u ≠ v ∧ ¬ G.Adj u v).card := by
                have h := Finset.card_union_le ({u} : Finset V)
                  (G.neighborFinset u ∪ (cls u₀).filter fun v ↦ u ≠ v ∧ ¬ G.Adj u v)
                rw [Finset.card_singleton] at h
                exact h
          _ ≤ 1 + (G.degree u + ((cls u₀).filter fun v ↦ u ≠ v ∧ ¬ G.Adj u v).card) :=
                Nat.add_le_add_left (Finset.card_union_le _ _) 1
          _ ≤ 1 + (D + ((cls u₀).filter fun v ↦ u ≠ v ∧ ¬ G.Adj u v).card) :=
                Nat.add_le_add_left (Nat.add_le_add_right (hexp.1 u) _) 1
      have hcard_r : ((cls u₀).card : ℝ) - 1 - (D : ℝ) ≤
          (((cls u₀).filter fun v ↦ u ≠ v ∧ ¬ G.Adj u v).card : ℝ) := by
        have : ((cls u₀).card : ℝ) ≤
            1 + ((D : ℝ) + (((cls u₀).filter fun v ↦ u ≠ v ∧ ¬ G.Adj u v).card : ℝ)) := by
          exact_mod_cast hcard_le
        linarith only [this]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right hcard_r hα0
    have hsum_ge : α * ((cls u₀).card : ℝ) * (((cls u₀).card : ℝ) - 1 - (D : ℝ)) ≤
        ∑ u ∈ cls u₀, ∑ v ∈ cls u₀, if u ≠ v ∧ ¬ G.Adj u v then α else 0 := by
      calc α * ((cls u₀).card : ℝ) * (((cls u₀).card : ℝ) - 1 - (D : ℝ))
          = ∑ _u ∈ cls u₀, α * (((cls u₀).card : ℝ) - 1 - (D : ℝ)) := by
              rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ _ := Finset.sum_le_sum hinner_ge
    have hnum : (1 / 4) * α * (Fintype.card V : ℝ) ^ 2 ≤
        (1 / 2) * (α * ((cls u₀).card : ℝ) * (((cls u₀).card : ℝ) - 1 - (D : ℝ))) := by
      have hn0 : (0 : ℝ) ≤ (Fintype.card V : ℝ) := Nat.cast_nonneg _
      have h1 : (65 / 100 : ℝ) * (Fintype.card V : ℝ) ≤ ((cls u₀).card : ℝ) - 1 - (D : ℝ) := by
        linarith only [hC_big, hnD]
      have hprod : (9 / 10 : ℝ) * (Fintype.card V : ℝ) *
            ((65 / 100 : ℝ) * (Fintype.card V : ℝ)) ≤
          ((cls u₀).card : ℝ) * (((cls u₀).card : ℝ) - 1 - (D : ℝ)) :=
        mul_le_mul hC_big h1 (by positivity) (by positivity)
      have hmul := mul_le_mul_of_nonneg_left hprod (by positivity : 0 ≤ (1 / 2) * α)
      nlinarith only [hmul, hα0, sq_nonneg (Fintype.card V : ℝ)]
    exact (min_le_right _ _).trans (hnum.trans (by linarith only [hsum_ge, hcost_ge]))
  · push Not at hbig
    have hcut := cut_edges_ge_of_no_large_cluster G hexp hh0 r hbig
    have hle : (1 / 2) * (∑ u : V, ∑ v : V, if G.Adj u v ∧ ¬ r.r u v then (1 : ℝ) else 0) ≤
        (expanderCC G α hα0).clusteringCost r := by
      rw [← CCInstance.clusteringCostOn_univ, CCInstance.clusteringCostOn_eq]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      refine Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ ?_
      by_cases hcut_uv : G.Adj u v ∧ ¬ r.r u v
      · have huv : u ≠ v := G.ne_of_adj hcut_uv.1
        simp [hcut_uv, huv, expanderCC]
      · simp only [hcut_uv, ↓reduceIte]
        split_ifs <;> linarith [(expanderCC G α hα0).weight_nonneg u v]
    exact (min_le_left _ _).trans (hcut.trans hle)

/-- Lower bound on the cost of any clustering of `bipartiteExpanderCC G α` on `V ⊕ V` when `G` is
a bipartite `(D, h)`-edge expander (`main.tex:1244-1248`). -/
theorem clusteringCost_bipartiteExpanderCC_ge {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph (V ⊕ V)) [DecidableRel G.Adj] (hbip : ∀ u v, G.Adj u v → u.isLeft ≠ v.isLeft)
    {D : ℕ} {h α : ℝ} (hexp : IsEdgeExpander G D h) (hh0 : 0 ≤ h) (hα0 : 0 ≤ α)
    (hmD : 4 * (D : ℝ) ≤ (Fintype.card V : ℝ))
    (r : Setoid (V ⊕ V)) :
    min (h / 10 * (Fintype.card (V ⊕ V) : ℝ))
      (1 / 10 * α * (Fintype.card (V ⊕ V) : ℝ) ^ 2) ≤
      (bipartiteExpanderCC G α hα0).clusteringCost r := by
  classical
  have hn_eq : (Fintype.card (V ⊕ V) : ℝ) = 2 * (Fintype.card V : ℝ) := by
    rw [Fintype.card_sum]; push_cast; ring
  let cls : V ⊕ V → Finset (V ⊕ V) := fun u ↦ Finset.univ.filter fun v ↦ r.r u v
  by_cases hbig : ∃ u₀ : V ⊕ V, (9 / 10 : ℝ) * (Fintype.card (V ⊕ V) : ℝ) ≤ ((cls u₀).card : ℝ)
  · obtain ⟨u₀, hC_big⟩ := hbig
    let CL : Finset V := Finset.univ.filter fun u ↦ Sum.inl u ∈ cls u₀
    let CR : Finset V := Finset.univ.filter fun v ↦ Sum.inr v ∈ cls u₀
    have hC_split : (cls u₀).card = CL.card + CR.card := by
      have heq : cls u₀ = (CL.image Sum.inl) ∪ (CR.image Sum.inr) := by
        ext a; cases a <;> simp [CL, CR]
      have hdisj : Disjoint (CL.image Sum.inl) (CR.image Sum.inr) := by
        rw [Finset.disjoint_left]
        intro a ha1 ha2
        obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp ha1
        obtain ⟨v, _, h⟩ := Finset.mem_image.mp ha2
        cases h
      rw [heq, Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injective _ Sum.inl_injective,
        Finset.card_image_of_injective _ Sum.inr_injective]
    have hCL_le : (CL.card : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast Finset.card_le_univ CL
    have hCR_le : (CR.card : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast Finset.card_le_univ CR
    have hcard_r : ((cls u₀).card : ℝ) = (CL.card : ℝ) + (CR.card : ℝ) := by
      exact_mod_cast hC_split
    have hCL_ge : (8 / 10 : ℝ) * (Fintype.card V : ℝ) ≤ (CL.card : ℝ) := by
      linarith only [hC_big, hn_eq, hcard_r, hCR_le]
    have hCR_ge : (8 / 10 : ℝ) * (Fintype.card V : ℝ) ≤ (CR.card : ℝ) := by
      linarith only [hC_big, hn_eq, hcard_r, hCL_le]
    have hcost_ge : (∑ u ∈ CL, ∑ v ∈ CR,
        if ¬ G.Adj (.inl u) (.inr v) then α else 0) ≤
        (bipartiteExpanderCC G α hα0).clusteringCost r := by
      rw [← CCInstance.clusteringCostOn_univ, CCInstance.clusteringCostOn_eq]
      let f : V ⊕ V → V ⊕ V → ℝ := fun a b ↦
        if a ≠ b then
          if (bipartiteExpanderCC G α hα0).sign a b then
            (if ¬ r.r a b then (bipartiteExpanderCC G α hα0).weight a b else 0)
          else (if r.r a b then (bipartiteExpanderCC G α hα0).weight a b else 0)
        else 0
      have hf_nn : ∀ a b, 0 ≤ f a b := fun a b ↦ by
        simp only [f]; split_ifs <;> linarith [(bipartiteExpanderCC G α hα0).weight_nonneg a b]
      have hterm_lr : ∀ u ∈ CL, ∀ v ∈ CR,
          (if ¬ G.Adj (.inl u) (.inr v) then α else 0) ≤ f (.inl u) (.inr v) := by
        intro u hu v hv
        have hu' : r.r u₀ (.inl u) := (Finset.mem_filter.mp (Finset.mem_filter.mp hu).2).2
        have hv' : r.r u₀ (.inr v) := (Finset.mem_filter.mp (Finset.mem_filter.mp hv).2).2
        have hruv : r.r (.inl u) (.inr v) := r.trans (r.symm hu') hv'
        by_cases hadj : G.Adj (.inl u) (.inr v)
        · simp only [hadj, not_true_eq_false, ↓reduceIte]; exact hf_nn _ _
        · simp [f, hruv, bipartiteExpanderCC, hadj]
      have hterm_rl : ∀ u ∈ CL, ∀ v ∈ CR,
          (if ¬ G.Adj (.inl u) (.inr v) then α else 0) ≤ f (.inr v) (.inl u) := by
        intro u hu v hv
        have hu' : r.r u₀ (.inl u) := (Finset.mem_filter.mp (Finset.mem_filter.mp hu).2).2
        have hv' : r.r u₀ (.inr v) := (Finset.mem_filter.mp (Finset.mem_filter.mp hv).2).2
        have hrvu : r.r (.inr v) (.inl u) := r.trans (r.symm hv') hu'
        by_cases hadj : G.Adj (.inl u) (.inr v)
        · simp only [hadj, not_true_eq_false, ↓reduceIte]; exact hf_nn _ _
        · have hnadj' : ¬ G.Adj (.inr v) (.inl u) := fun h ↦ hadj ((G.adj_comm _ _).mp h)
          simp [f, hrvu, bipartiteExpanderCC, hadj, hnadj']
      have hsum_lr : (∑ u ∈ CL, ∑ v ∈ CR, if ¬ G.Adj (.inl u) (.inr v) then α else 0) ≤
          ∑ u : V, ∑ v : V, f (.inl u) (.inr v) := by
        calc _ ≤ ∑ u ∈ CL, ∑ v ∈ CR, f (.inl u) (.inr v) :=
                Finset.sum_le_sum fun u hu ↦ Finset.sum_le_sum fun v hv ↦ hterm_lr u hu v hv
          _ ≤ ∑ u ∈ CL, ∑ v : V, f (.inl u) (.inr v) :=
                Finset.sum_le_sum fun u _ ↦ Finset.sum_le_univ_sum_of_nonneg fun v ↦ hf_nn _ _
          _ ≤ ∑ u : V, ∑ v : V, f (.inl u) (.inr v) :=
                Finset.sum_le_univ_sum_of_nonneg fun u ↦ Finset.sum_nonneg fun v _ ↦ hf_nn _ _
      have hsum_rl : (∑ u ∈ CL, ∑ v ∈ CR, if ¬ G.Adj (.inl u) (.inr v) then α else 0) ≤
          ∑ v : V, ∑ u : V, f (.inr v) (.inl u) := by
        rw [Finset.sum_comm]
        calc _ ≤ ∑ v ∈ CR, ∑ u ∈ CL, f (.inr v) (.inl u) :=
                Finset.sum_le_sum fun v hv ↦ Finset.sum_le_sum fun u hu ↦ hterm_rl u hu v hv
          _ ≤ ∑ v ∈ CR, ∑ u : V, f (.inr v) (.inl u) :=
                Finset.sum_le_sum fun v _ ↦ Finset.sum_le_univ_sum_of_nonneg fun u ↦ hf_nn _ _
          _ ≤ ∑ v : V, ∑ u : V, f (.inr v) (.inl u) :=
                Finset.sum_le_univ_sum_of_nonneg fun v ↦ Finset.sum_nonneg fun u _ ↦ hf_nn _ _
      have htotal : (∑ u : V, ∑ v : V, f (.inl u) (.inr v)) +
          (∑ v : V, ∑ u : V, f (.inr v) (.inl u)) ≤ ∑ a : V ⊕ V, ∑ b : V ⊕ V, f a b := by
        simp only [Fintype.sum_sum_type]
        have h1 : 0 ≤ ∑ u : V, ∑ v : V, f (.inl u) (.inl v) :=
          Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hf_nn _ _
        have h2 : 0 ≤ ∑ u : V, ∑ v : V, f (.inr u) (.inr v) :=
          Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hf_nn _ _
        simp only [Finset.sum_add_distrib]
        linarith only [h1, h2]
      change _ ≤ (1 / 2) * ∑ a : V ⊕ V, ∑ b : V ⊕ V, f a b
      linarith only [hsum_lr, hsum_rl, htotal]
    have hinner_ge : ∀ u ∈ CL, α * ((CR.card : ℝ) - (D : ℝ)) ≤
        ∑ v ∈ CR, if ¬ G.Adj (.inl u) (.inr v) then α else 0 := by
      intro u _
      have hsub : CR.image Sum.inr ⊆ G.neighborFinset (.inl u) ∪
          ((CR.filter fun v ↦ ¬ G.Adj (.inl u) (.inr v)).image Sum.inr) := by
        intro b hb
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hb
        by_cases hadj : G.Adj (.inl u) (.inr v)
        · exact Finset.mem_union_left _ ((G.mem_neighborFinset (.inl u) (.inr v)).mpr hadj)
        · exact Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨hv, hadj⟩, rfl⟩)
      have hcard_le : CR.card ≤ D + (CR.filter fun v ↦ ¬ G.Adj (.inl u) (.inr v)).card := by
        calc CR.card = (CR.image Sum.inr).card :=
                (Finset.card_image_of_injective CR Sum.inr_injective).symm
          _ ≤ (G.neighborFinset (.inl u) ∪
                ((CR.filter fun v ↦ ¬ G.Adj (.inl u) (.inr v)).image Sum.inr)).card :=
                Finset.card_le_card hsub
          _ ≤ G.degree (.inl u) + ((CR.filter fun v ↦ ¬ G.Adj (.inl u) (.inr v)).image
                Sum.inr).card := Finset.card_union_le _ _
          _ = G.degree (.inl u) + (CR.filter fun v ↦ ¬ G.Adj (.inl u) (.inr v)).card := by
                rw [Finset.card_image_of_injective _ Sum.inr_injective]
          _ ≤ D + _ := Nat.add_le_add_right (hexp.1 (.inl u)) _
      have hcard_r : (CR.card : ℝ) - (D : ℝ) ≤
          ((CR.filter fun v ↦ ¬ G.Adj (.inl u) (.inr v)).card : ℝ) := by
        have : (CR.card : ℝ) ≤
            (D : ℝ) + ((CR.filter fun v ↦ ¬ G.Adj (.inl u) (.inr v)).card : ℝ) := by
          exact_mod_cast hcard_le
        linarith only [this]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right hcard_r hα0
    have hsum_ge : α * (CL.card : ℝ) * ((CR.card : ℝ) - (D : ℝ)) ≤
        ∑ u ∈ CL, ∑ v ∈ CR, if ¬ G.Adj (.inl u) (.inr v) then α else 0 := by
      calc α * (CL.card : ℝ) * ((CR.card : ℝ) - (D : ℝ))
          = ∑ _u ∈ CL, α * ((CR.card : ℝ) - (D : ℝ)) := by
              rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ _ := Finset.sum_le_sum hinner_ge
    have hnum : (1 / 10) * α * (Fintype.card (V ⊕ V) : ℝ) ^ 2 ≤
        α * (CL.card : ℝ) * ((CR.card : ℝ) - (D : ℝ)) := by
      have hm0 : (0 : ℝ) ≤ (Fintype.card V : ℝ) := Nat.cast_nonneg _
      have h1 : (55 / 100 : ℝ) * (Fintype.card V : ℝ) ≤ (CR.card : ℝ) - (D : ℝ) := by
        linarith only [hCR_ge, hmD]
      have hprod : (8 / 10 : ℝ) * (Fintype.card V : ℝ) *
            ((55 / 100 : ℝ) * (Fintype.card V : ℝ)) ≤
          (CL.card : ℝ) * ((CR.card : ℝ) - (D : ℝ)) :=
        mul_le_mul hCL_ge h1 (by positivity) (by positivity)
      have hmul := mul_le_mul_of_nonneg_left hprod hα0
      rw [hn_eq]
      nlinarith only [hmul, hα0, sq_nonneg (Fintype.card V : ℝ)]
    exact (min_le_right _ _).trans (hnum.trans (hsum_ge.trans hcost_ge))
  · push Not at hbig
    have hcut := cut_edges_ge_of_no_large_cluster G hexp hh0 r hbig
    have hle : (1 / 2) * (∑ u : V ⊕ V, ∑ v : V ⊕ V,
        if G.Adj u v ∧ ¬ r.r u v then (1 : ℝ) else 0) ≤
        (bipartiteExpanderCC G α hα0).clusteringCost r := by
      rw [← CCInstance.clusteringCostOn_univ, CCInstance.clusteringCostOn_eq]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      refine Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ ?_
      by_cases hcut_uv : G.Adj u v ∧ ¬ r.r u v
      · have huv : u ≠ v := G.ne_of_adj hcut_uv.1
        have hdiff : u.isLeft ≠ v.isLeft := hbip u v hcut_uv.1
        simp [hcut_uv, huv, hdiff, bipartiteExpanderCC]
      · simp only [hcut_uv, ↓reduceIte]
        split_ifs <;> linarith [(bipartiteExpanderCC G α hα0).weight_nonneg u v]
    exact (min_le_left _ _).trans (hcut.trans hle)

end

end Papers.arxiv_2108_05696
