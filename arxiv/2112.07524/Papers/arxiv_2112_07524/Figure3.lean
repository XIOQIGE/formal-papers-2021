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

public import Papers.arxiv_2112_07524.WeakTopMinor

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases

/-!
# Figure 3 Non-Closure Counterexamples (Immersion and Topological Minor)

This module formalizes the four counterexample multigraphs `G_1, G_2, G_3, G_4` from Figure 3 of
Magne, Paul, Sharma, and Thilikos (`arXiv:2112.07524`, Section 2):

- `etw(G_1) = 3 < 4 = etw(G_2)` with `IsImmersion G_2 G_1`, proving that edge-treewidth is not
  closed under multigraph immersions (`not_closed_under_immersion`).
- `etw(G_3) = 6 < 8 = etw(G_4)` with `IsTopMinor G_4 G_3`, proving that edge-treewidth is not
  closed under topological minors (`not_closed_under_topMinor`).
-/

public section

namespace Papers.arxiv_2112_07524

open Combinatorics SimpleGraph

/-! ### 1. General Lower-Bound Helpers -/

section Helpers

/-- In any nonempty finite loopless multigraph, `etw G` is at least the minimum `edeg`. -/
theorem min_edeg_le_etw {V E : Type*} [Finite V] [Finite E] [Nonempty V]
    {G : Multigraph V E} (hG : G.IsLoopless) {d : ℕ} (hd : ∀ v : V, d ≤ edeg G v) :
    d ≤ etw G := by
  rcases hasEtwLe_iff.mp (hasEtwLe_etw G) with ⟨n, L, hL⟩
  have hn : 0 < n := by
    have : Nonempty (Fin n) := ⟨L.symm (Classical.arbitrary V)⟩
    exact Fin.pos (Classical.arbitrary (Fin n))
  let last : Fin n := ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
  have hcomp : layoutComp G L last = {L last} := by
    ext v
    simp only [mem_layoutComp_iff, mem_layoutSuffix_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hv, _⟩
      have hle : L.symm v ≤ last := Nat.le_sub_one_of_lt (L.symm v).isLt
      have heq : L.symm v = last := le_antisymm hle hv
      exact (L.apply_symm_apply v).symm.trans (congrArg L heq)
    · rintro rfl
      exact ⟨by simp, Reachable.refl _⟩
  have hcut : deltaEC G L last = edeg G (L last) := by
    rw [deltaEC_eq, hcomp, ncard_edgeCut_singleton hG]
  exact (hd (L last)).trans (hcut ▸ le_layoutCost (deltaEC G L) last |>.trans hL)

/-- In any 4-vertex loopless multigraph whose underlying simple graph is `K_4`, for any layout
`L : Fin 4 ≃ Fin 4`, `layoutComp G L 2 = {L 2, L 3}`. -/
private lemma layoutComp_two_of_complete4 {E : Type*} {G : Multigraph (Fin 4) E}
    (hK : ∀ u v : Fin 4, u ≠ v → G.Adj u v) (L : Fin 4 ≃ Fin 4) :
    layoutComp G L 2 = {L 2, L 3} := by
  ext v
  simp only [mem_layoutComp_iff, mem_layoutSuffix_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hv, _⟩
    have h23 : L.symm v = 2 ∨ L.symm v = 3 := by omega
    rcases h23 with h | h
    · left; exact (L.apply_symm_apply v).symm.trans (congrArg L h)
    · right; exact (L.apply_symm_apply v).symm.trans (congrArg L h)
  · rintro (rfl | rfl)
    · exact ⟨by simp, Reachable.refl _⟩
    · refine ⟨by simp, ?_⟩
      have hadj : (G.toSimpleGraph.induce (layoutSuffix L 2)).Adj
          ⟨L 2, self_mem_layoutSuffix L 2⟩
          ⟨L 3, mem_layoutSuffix_iff.mpr (by simp)⟩ :=
        (Multigraph.toSimpleGraph_adj _).mpr (hK (L 2) (L 3) (L.injective.ne (by decide)))
      exact hadj.reachable

private lemma ncard_triple {α : Type*} (a b c : α) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ({a, b, c} : Set α).ncard = 3 := by
  rw [Set.ncard_insert_of_notMem (by simp [hab, hac]), Set.ncard_pair hbc]

end Helpers

/-! ### 2. Figure 3 Immersion Counterexample (`G_1`, `G_2`) -/

section ImmersionCounterexample

/-- Edge incidence function of `G_1`. -/
@[expose] def fig3G1Ends (e : Fin 7) : Sym2 (Fin 4) :=
  match e.1 with
  | 0 => s(0, 3) | 1 => s(1, 3) | 2 => s(2, 3)
  | 3 => s(0, 1) | 4 => s(0, 1) | 5 => s(1, 2) | _ => s(1, 2)

lemma fig3G1_loopless : (⟨fig3G1Ends⟩ : Multigraph (Fin 4) (Fin 7)).IsLoopless := by
  rw [Multigraph.isLoopless_iff]; intro e; fin_cases e <;> decide

/-- Figure 3 graph `G_1`: 4 vertices (`0, 1, 2` path with doubled edges, `3` apex adjacent to all
three), 7 edges, `etw(G_1) = 3`. -/
abbrev fig3G1 : FinMultigraph := ⟨4, 7, ⟨fig3G1Ends⟩, fig3G1_loopless⟩

/-- Edge incidence function of `G_2 = K_4`. -/
@[expose] def fig3G2Ends (e : Fin 6) : Sym2 (Fin 4) :=
  match e.1 with
  | 0 => s(0, 3) | 1 => s(1, 3) | 2 => s(2, 3)
  | 3 => s(0, 1) | 4 => s(1, 2) | _ => s(0, 2)

lemma fig3G2_loopless : (⟨fig3G2Ends⟩ : Multigraph (Fin 4) (Fin 6)).IsLoopless := by
  rw [Multigraph.isLoopless_iff]; intro e; fin_cases e <;> decide

/-- Figure 3 graph `G_2 = K_4`: 4 vertices, 6 edges, `etw(G_2) = 4`. -/
abbrev fig3G2 : FinMultigraph := ⟨4, 6, ⟨fig3G2Ends⟩, fig3G2_loopless⟩

/-- `etw(G_1) = 3` (Figure 3). -/
theorem etw_fig3G1 : etw fig3G1.graph = 3 := by
  refine le_antisymm ?_ ?_
  · rw [etw_le_iff]
    let f : Fin 4 → Fin 4 := fun i ↦ match i.1 with | 0 => 3 | 1 => 1 | 2 => 0 | _ => 2
    let g : Fin 4 → Fin 4 := fun v ↦ match v.1 with | 3 => 0 | 1 => 1 | 0 => 2 | _ => 3
    let L : Fin 4 ≃ Fin 4 :=
      ⟨f, g, by intro i; fin_cases i <;> rfl, by intro v; fin_cases v <;> rfl⟩
    refine hasEtwLe_iff.mpr ⟨4, L, layoutCost_le_iff.mpr fun i ↦ ?_⟩
    rw [deltaEC_eq]
    have hfin : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> simp
    rcases hfin with rfl | rfl | rfl | rfl
    · have h0 : layoutComp fig3G1.graph L 0 = Set.univ := by
        ext v; simp only [Set.mem_univ, iff_true, mem_layoutComp_iff, mem_layoutSuffix_iff]
        refine ⟨Nat.zero_le _, ?_⟩
        have hadj30 : fig3G1.graph.toSimpleGraph.Adj 3 0 :=
          (Multigraph.toSimpleGraph_adj _).mpr ((fig3G1.graph.adj_iff).mpr ⟨by decide, 0,
            by decide⟩)
        have hadj31 : fig3G1.graph.toSimpleGraph.Adj 3 1 :=
          (Multigraph.toSimpleGraph_adj _).mpr ((fig3G1.graph.adj_iff).mpr ⟨by decide, 1,
            by decide⟩)
        have hadj32 : fig3G1.graph.toSimpleGraph.Adj 3 2 :=
          (Multigraph.toSimpleGraph_adj _).mpr ((fig3G1.graph.adj_iff).mpr ⟨by decide, 2,
            by decide⟩)
        have hv : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by fin_cases v <;> simp
        rcases hv with rfl | rfl | rfl | rfl
        · exact (show (fig3G1.graph.toSimpleGraph.induce (layoutSuffix L 0)).Adj
            ⟨3, self_mem_layoutSuffix L 0⟩ ⟨0, mem_layoutSuffix_iff.mpr (Nat.zero_le _)⟩
            from hadj30).reachable
        · exact (show (fig3G1.graph.toSimpleGraph.induce (layoutSuffix L 0)).Adj
            ⟨3, self_mem_layoutSuffix L 0⟩ ⟨1, mem_layoutSuffix_iff.mpr (Nat.zero_le _)⟩
            from hadj31).reachable
        · exact (show (fig3G1.graph.toSimpleGraph.induce (layoutSuffix L 0)).Adj
            ⟨3, self_mem_layoutSuffix L 0⟩ ⟨2, mem_layoutSuffix_iff.mpr (Nat.zero_le _)⟩
            from hadj32).reachable
        · exact Reachable.refl _
      rw [h0]
      have hempty : edgeCut fig3G1.graph Set.univ = ∅ := by
        ext e; simp only [mem_edgeCut_iff, Set.mem_univ, not_true_eq_false, false_and,
          and_false, exists_false, Set.mem_empty_iff_false]
      rw [hempty, Set.ncard_empty]; omega
    · have hcomp : layoutComp fig3G1.graph L 1 = {0, 1, 2} := by
        ext v
        simp only [mem_layoutComp_iff, mem_layoutSuffix_iff, Set.mem_insert_iff,
          Set.mem_singleton_iff]
        have hadj10 : fig3G1.graph.toSimpleGraph.Adj 1 0 :=
          (Multigraph.toSimpleGraph_adj _).mpr ((fig3G1.graph.adj_iff).mpr ⟨by decide, 3,
            by decide⟩)
        have hadj12 : fig3G1.graph.toSimpleGraph.Adj 1 2 :=
          (Multigraph.toSimpleGraph_adj _).mpr ((fig3G1.graph.adj_iff).mpr ⟨by decide, 5,
            by decide⟩)
        have hv : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by fin_cases v <;> simp
        rcases hv with rfl | rfl | rfl | rfl
        · refine iff_of_true ⟨by change (1 : Fin 4) ≤ g 0; decide, ?_⟩ (by simp)
          exact (show (fig3G1.graph.toSimpleGraph.induce (layoutSuffix L 1)).Adj
            ⟨1, self_mem_layoutSuffix L 1⟩
            ⟨0, mem_layoutSuffix_iff.mpr (by change (1 : Fin 4) ≤ g 0; decide)⟩
            from hadj10).reachable
        · exact iff_of_true ⟨by change (1 : Fin 4) ≤ g 1; decide, Reachable.refl _⟩ (by simp)
        · refine iff_of_true ⟨by change (1 : Fin 4) ≤ g 2; decide, ?_⟩ (by simp)
          exact (show (fig3G1.graph.toSimpleGraph.induce (layoutSuffix L 1)).Adj
            ⟨1, self_mem_layoutSuffix L 1⟩
            ⟨2, mem_layoutSuffix_iff.mpr (by change (1 : Fin 4) ≤ g 2; decide)⟩
            from hadj12).reachable
        · exact iff_of_false
            (fun h ↦ absurd h.1 (by change ¬ (1 : Fin 4) ≤ g 3; decide)) (by decide)
      have hsub : edgeCut fig3G1.graph (layoutComp fig3G1.graph L 1) ⊆ ({0, 1,
        2} : Set (Fin 7)) := by
        rw [hcomp]
        intro e he
        rcases mem_edgeCut_iff.mp he with ⟨_, _, b, hb, hlink⟩
        have hb3 : b = 3 := by fin_cases b <;> simp_all
        subst hb3
        have hinc : (3 : Fin 4) ∈ fig3G1Ends e := hlink.right_mem
        fin_cases e <;> simp [fig3G1Ends] at hinc ⊢
      exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans
        (le_of_eq (ncard_triple (0 : Fin 7) 1 2 (by decide) (by decide) (by decide)))
    · have hcomp : layoutComp fig3G1.graph L 2 = {0} := by
        ext v; simp only [mem_layoutComp_iff, mem_layoutSuffix_iff, Set.mem_singleton_iff]
        constructor
        · rintro ⟨_, ⟨p⟩⟩
          cases p with
          | nil => rfl
          | @cons _ w _ hadj _ =>
            exfalso
            have hws : (2 : Fin 4) ≤ g w.1 := mem_layoutSuffix_iff.mp w.2
            have hw : w.1 = 0 ∨ w.1 = 2 := by
              have hcases : w.1 = 0 ∨ w.1 = 1 ∨ w.1 = 2 ∨ w.1 = 3 := by
                rcases w with ⟨wv, _⟩; fin_cases wv <;> simp
              rcases hcases with h | h | h | h
              · exact Or.inl h
              · rw [h] at hws; exact absurd hws (by decide)
              · exact Or.inr h
              · rw [h] at hws; exact absurd hws (by decide)
            have hadjG : fig3G1.graph.Adj (0 : Fin 4) w.1 :=
              (Multigraph.toSimpleGraph_adj _).mp hadj
            rcases (fig3G1.graph.adj_iff).mp hadjG with ⟨hne, e, he⟩
            rcases hw with hw0 | hw2
            · exact hne hw0.symm
            · rw [hw2] at he
              have hno : ∀ e : Fin 7, fig3G1Ends e ≠ s(0, 2) := by intro e; fin_cases e <;> decide
              exact hno e he
        · rintro rfl; exact ⟨by change (2 : Fin 4) ≤ g 0; decide, Reachable.refl _⟩
      rw [hcomp, ncard_edgeCut_singleton fig3G1.loopless, edeg_eq]
      have hset : {e : Fin 7 | fig3G1.graph.Inc e 0} = {0, 3, 4} := by
        ext e; simp only [Set.mem_ofPred_eq, Multigraph.inc_iff, Set.mem_insert_iff,
          Set.mem_singleton_iff]
        fin_cases e <;> decide
      rw [hset, ncard_triple (0 : Fin 7) 3 4 (by decide) (by decide) (by decide)]
    · have hcomp : layoutComp fig3G1.graph L 3 = {2} := by
        ext v; simp only [mem_layoutComp_iff, mem_layoutSuffix_iff, Set.mem_singleton_iff]
        constructor
        · rintro ⟨hv, _⟩
          have hv' : (3 : Fin 4) ≤ g v := hv
          have hc : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by fin_cases v <;> simp
          rcases hc with rfl | rfl | rfl | rfl
          · exact absurd hv' (by decide)
          · exact absurd hv' (by decide)
          · rfl
          · exact absurd hv' (by decide)
        · rintro rfl; exact ⟨by change (3 : Fin 4) ≤ g 2; decide, Reachable.refl _⟩
      rw [hcomp, ncard_edgeCut_singleton fig3G1.loopless, edeg_eq]
      have hset : {e : Fin 7 | fig3G1.graph.Inc e 2} = {2, 5, 6} := by
        ext e; simp only [Set.mem_ofPred_eq, Multigraph.inc_iff, Set.mem_insert_iff,
          Set.mem_singleton_iff]
        fin_cases e <;> decide
      rw [hset, ncard_triple (2 : Fin 7) 5 6 (by decide) (by decide) (by decide)]
  · refine min_edeg_le_etw fig3G1.loopless fun v ↦ ?_
    rw [edeg_eq]
    have hv : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by fin_cases v <;> simp
    rcases hv with rfl | rfl | rfl | rfl
    · have h : {e : Fin 7 | fig3G1.graph.Inc e 0} = {0, 3, 4} := by
        ext e; simp only [Set.mem_ofPred_eq, Multigraph.inc_iff, Set.mem_insert_iff,
          Set.mem_singleton_iff]; fin_cases e <;> decide
      rw [h, ncard_triple (0 : Fin 7) 3 4 (by decide) (by decide) (by decide)]
    · have h : ({1, 3, 4} : Set (Fin 7)) ⊆ {e : Fin 7 | fig3G1.graph.Inc e 1} := by
        intro e he; rcases he with rfl | rfl | rfl <;> exact (Multigraph.inc_iff _).mpr (by decide)
      exact (le_of_eq (ncard_triple (1 : Fin 7) 3 4 (by decide) (by decide) (by decide)).symm).trans
        (Set.ncard_le_ncard h (Set.toFinite _))
    · have h : {e : Fin 7 | fig3G1.graph.Inc e 2} = {2, 5, 6} := by
        ext e; simp only [Set.mem_ofPred_eq, Multigraph.inc_iff, Set.mem_insert_iff,
          Set.mem_singleton_iff]; fin_cases e <;> decide
      rw [h, ncard_triple (2 : Fin 7) 5 6 (by decide) (by decide) (by decide)]
    · have h : {e : Fin 7 | fig3G1.graph.Inc e 3} = {0, 1, 2} := by
        ext e; simp only [Set.mem_ofPred_eq, Multigraph.inc_iff, Set.mem_insert_iff,
          Set.mem_singleton_iff]; fin_cases e <;> decide
      rw [h, ncard_triple (0 : Fin 7) 1 2 (by decide) (by decide) (by decide)]

/-- `etw(G_2) = 4` (Figure 3, `G_2 = K_4`). -/
theorem etw_fig3G2 : etw fig3G2.graph = 4 := by
  have hK : ∀ u v : Fin 4, u ≠ v → fig3G2.graph.Adj u v := by
    intro u v hne
    rw [Multigraph.adj_iff]
    refine ⟨hne, ?_⟩
    fin_cases u <;> fin_cases v
    all_goals first | exact (hne rfl).elim | exact ⟨0, by decide⟩ | exact ⟨1, by decide⟩ |
      exact ⟨2, by decide⟩ | exact ⟨3, by decide⟩ | exact ⟨4, by decide⟩ | exact ⟨5, by decide⟩
  refine le_antisymm ?_ ?_
  · rw [etw_le_iff]
    refine hasEtwLe_iff.mpr ⟨4, Equiv.refl (Fin 4), layoutCost_le_iff.mpr fun i ↦ ?_⟩
    rw [deltaEC_eq]
    have hle : ∀ X : Set (Fin 4), (edgeCut fig3G2.graph X).ncard ≤ 4 := by
      classical
      intro X
      have huniq_e : ∀ (e₁ e₂ : Fin 6) (a₁ b₁ a₂ b₂ : Fin 4),
          fig3G2.graph.IsLink e₁ a₁ b₁ → fig3G2.graph.IsLink e₂ a₂ b₂ →
          a₁ = a₂ → b₁ = b₂ → e₁ = e₂ := by
        intro e₁ e₂ a₁ b₁ a₂ b₂ h1 h2 ha hb
        subst ha; subst hb
        have heq : fig3G2Ends e₁ = fig3G2Ends e₂ := h1.ends_eq.trans h2.ends_eq.symm
        fin_cases e₁ <;> fin_cases e₂ <;> first | rfl | exact absurd heq (by decide)
      let Xf : Finset (Fin 4) := Finset.univ.filter (· ∈ X)
      let Yf : Finset (Fin 4) := Finset.univ \ Xf
      have hcard_sum : Xf.card + Yf.card = 4 := by
        have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ Xf)
        simpa [Yf, Nat.add_comm] using h
      have hprod_le : Xf.card * Yf.card ≤ 4 := by
        match h : Xf.card with
        | 0 | 1 | 2 | 3 | 4 => omega
        | _ + 5 => omega
      refine le_trans ?_ hprod_le
      rw [← Finset.card_product, ← Set.ncard_coe_finset]
      refine Set.ncard_le_ncard_of_injOn (fun e ↦
          if h : ∃ a b : Fin 4, a ∈ X ∧ b ∉ X ∧ fig3G2.graph.IsLink e a b then
            (h.choose, h.choose_spec.choose)
          else (0, 0)) ?_ ?_ (Set.toFinite _)
      · intro e he
        have hex : ∃ a b : Fin 4, a ∈ X ∧ b ∉ X ∧ fig3G2.graph.IsLink e a b := by
          rcases mem_edgeCut_iff.mp he with ⟨a, ha, b, hb, hlink⟩; exact ⟨a, b, ha, hb, hlink⟩
        simp only [hex, ↓reduceDIte, Finset.mem_coe, Finset.mem_product, Finset.mem_sdiff,
          Finset.mem_filter, Finset.mem_univ, true_and, Xf, Yf]
        exact ⟨hex.choose_spec.choose_spec.1, hex.choose_spec.choose_spec.2.1⟩
      · intro e₁ he₁ e₂ he₂ heq
        have hex₁ : ∃ a b : Fin 4, a ∈ X ∧ b ∉ X ∧ fig3G2.graph.IsLink e₁ a b := by
          rcases mem_edgeCut_iff.mp he₁ with ⟨a, ha, b, hb, hlink⟩; exact ⟨a, b, ha, hb, hlink⟩
        have hex₂ : ∃ a b : Fin 4, a ∈ X ∧ b ∉ X ∧ fig3G2.graph.IsLink e₂ a b := by
          rcases mem_edgeCut_iff.mp he₂ with ⟨a, ha, b, hb, hlink⟩; exact ⟨a, b, ha, hb, hlink⟩
        simp only [hex₁, hex₂, ↓reduceDIte, Prod.mk.injEq] at heq
        exact huniq_e e₁ e₂ _ _ _ _ hex₁.choose_spec.choose_spec.2.2
          hex₂.choose_spec.choose_spec.2.2 heq.1 heq.2
    exact hle _
  · rcases hasEtwLe_iff.mp (hasEtwLe_etw fig3G2.graph) with ⟨n, L, hL⟩
    have hn : n = 4 := by simpa using Fintype.card_congr L
    subst hn
    have hcomp := layoutComp_two_of_complete4 hK L
    have hstep : (edgeCut fig3G2.graph (layoutComp fig3G2.graph L 2)).ncard ≤ etw fig3G2.graph := by
      rw [← deltaEC_eq]; exact (le_layoutCost (deltaEC fig3G2.graph L) 2).trans hL
    rw [hcomp] at hstep
    refine le_trans ?_ hstep
    have hedge : ∀ a b : Fin 4, a ≠ b → ∃ e : Fin 6, fig3G2.graph.IsLink e a b := by
      intro a b hab
      rcases (fig3G2.graph.adj_iff).mp (hK a b hab) with ⟨_, e, he⟩
      exact ⟨e, (fig3G2.graph.isLink_iff).mpr he⟩
    let S : Set (Fin 2 × Fin 2) := Set.univ
    have hcardS : S.ncard = 4 := by simp [S]
    refine hcardS.symm.le.trans ?_
    let φ : Fin 2 × Fin 2 → Fin 6 := fun pq ↦
      let a := if pq.1 = 0 then L 2 else L 3
      let b := if pq.2 = 0 then L 0 else L 1
      (hedge a b (by
        dsimp only [a, b]
        rcases pq with ⟨p, q⟩
        fin_cases p <;> fin_cases q <;> exact L.injective.ne (by decide))).choose
    refine Set.ncard_le_ncard_of_injOn φ ?_ ?_ (Set.toFinite _)
    · intro pq _
      let a := if pq.1 = 0 then L 2 else L 3
      let b := if pq.2 = 0 then L 0 else L 1
      have ha : a ∈ ({L 2, L 3} : Set (Fin 4)) := by dsimp only [a]; split_ifs <;> simp
      have hb : b ∉ ({L 2, L 3} : Set (Fin 4)) := by
        dsimp only [b]; split_ifs <;> simp [L.injective.eq_iff]
      exact mem_edgeCut_iff.mpr ⟨a, ha, b, hb, (hedge a b (fun h ↦ hb (h ▸ ha))).choose_spec⟩
    · rintro ⟨p₁, q₁⟩ _ ⟨p₂, q₂⟩ _ heq
      have hne_pair : ∀ (p q : Fin 2),
          (if p = 0 then L 2 else L 3) ≠ (if q = 0 then L 0 else L 1) := by
        intro p q
        fin_cases p <;> fin_cases q <;> exact L.injective.ne (by decide)
      have h1 := (hedge _ _ (hne_pair p₁ q₁)).choose_spec
      have h2 := (hedge _ _ (hne_pair p₂ q₂)).choose_spec
      have heq' : (hedge _ _ (hne_pair p₁ q₁)).choose = (hedge _ _ (hne_pair p₂ q₂)).choose := heq
      have hs : s(if p₁ = 0 then L 2 else L 3, if q₁ = 0 then L 0 else L 1) =
          s(if p₂ = 0 then L 2 else L 3, if q₂ = 0 then L 0 else L 1) :=
        h1.ends_eq.symm.trans ((congrArg fig3G2.graph.ends heq').trans h2.ends_eq)
      rcases Sym2.eq_iff.mp hs with ⟨ha, hb⟩ | ⟨hab, _⟩
      · have h1' : p₁ = p₂ := by
          fin_cases p₁ <;> fin_cases p₂ <;> simp [L.injective.eq_iff] at ha ⊢
        have h2' : q₁ = q₂ := by
          fin_cases q₁ <;> fin_cases q₂ <;> simp [L.injective.eq_iff] at hb ⊢
        exact Prod.ext h1' h2'
      · exfalso
        fin_cases p₁ <;> fin_cases q₂ <;> simp [L.injective.eq_iff] at hab

/-- `G_2 ≤_im G_1` (single lifting of edges `{0, 1}` and `{1, 2}` at vertex `1` into `{0, 2}`). -/
theorem isImmersion_fig3G2_fig3G1 : IsImmersion fig3G2 fig3G1 := by
  refine IsImmersion.of_lift (liftStep_iff.mpr ⟨4, 6, 0, 1, 2, by decide, by decide,
    (Multigraph.isLink_iff _).mpr (by decide), (Multigraph.isLink_iff _).mpr (by decide),
    5, Equiv.refl (Fin 4), ?_, (Multigraph.isLink_iff _).mpr (by decide), ?_⟩)
  · refine ⟨fun e ↦ ⟨⟨if e.1.1 = 5 then 4 else e.1.1, by
      have h1 : e.1.1 ≠ 4 := fun h ↦ e.2.1 (Fin.ext h)
      have h2 : e.1.1 ≠ 6 := fun h ↦ e.2.2 (Fin.ext h)
      have hlt : e.1.1 < 7 := e.1.isLt
      change (if e.1.1 = 5 then 4 else e.1.1) < 6
      split_ifs <;> omega⟩, by
      intro h; have hv := congrArg Fin.val h
      have h1 : e.1.1 ≠ 4 := fun h ↦ e.2.1 (Fin.ext h)
      have h2 : e.1.1 ≠ 6 := fun h ↦ e.2.2 (Fin.ext h)
      dsimp only at hv; split_ifs at hv <;> omega⟩,
      fun e ↦ ⟨⟨if e.1.1 = 4 then 5 else e.1.1, by
      have h : e.1.1 ≠ 5 := fun h ↦ e.2 (Fin.ext h)
      have hlt : e.1.1 < 6 := e.1.isLt
      change (if e.1.1 = 4 then 5 else e.1.1) < 7
      split_ifs <;> omega⟩,
      ⟨fun he ↦ by
        have h : e.1.1 ≠ 5 := fun h' ↦ e.2 (Fin.ext h')
        have hv := congrArg Fin.val he; dsimp only at hv; split_ifs at hv <;> omega,
       fun he ↦ by
        have h : e.1.1 ≠ 5 := fun h' ↦ e.2 (Fin.ext h')
        have hv := congrArg Fin.val he; dsimp only at hv; split_ifs at hv <;> omega⟩⟩,
      fun ⟨e, h1, h2⟩ ↦ by
        apply Subtype.ext; apply Fin.ext
        have h1' : e.1 ≠ 4 := fun h ↦ h1 (Fin.ext h)
        have h2' : e.1 ≠ 6 := fun h ↦ h2 (Fin.ext h)
        dsimp only; split_ifs <;> omega,
      fun ⟨e, h⟩ ↦ by
        apply Subtype.ext; apply Fin.ext
        have h' : e.1 ≠ 5 := fun he ↦ h (Fin.ext he)
        dsimp only; split_ifs <;> omega⟩
  · intro ⟨e, h1, h2⟩
    have h1' : e.1 ≠ 4 := fun h ↦ h1 (Fin.ext h)
    have h2' : e.1 ≠ 6 := fun h ↦ h2 (Fin.ext h)
    fin_cases e <;> first | exact absurd rfl h1' | exact absurd rfl h2' | rfl

/-- Edge-treewidth is NOT closed under multigraph immersions (Figure 3: `G_2 ≤_im G_1` yet
`etw(G_1) = 3 < 4 = etw(G_2)`). -/
theorem not_closed_under_immersion :
    ¬ (∀ H G : FinMultigraph, IsImmersion H G → etw H.graph ≤ etw G.graph) := by
  intro h
  have := h fig3G2 fig3G1 isImmersion_fig3G2_fig3G1
  rw [etw_fig3G2, etw_fig3G1] at this
  omega

end ImmersionCounterexample

/-! ### 3. Figure 3 Topological-Minor Counterexample (`G_3`, `G_4`) -/

section TopMinorCounterexample

/-- Edge incidence function of `G_3`. -/
@[expose] def fig3G3Ends (e : Fin 15) : Sym2 (Fin 7) :=
  match e.1 with
  | 0 => s(0, 1) | 1 => s(0, 1) | 2 => s(0, 1)
  | 3 => s(0, 2) | 4 => s(0, 2) | 5 => s(0, 2)
  | 6 => s(0, 3) | 7 => s(0, 3) | 8 => s(0, 3)
  | 9 => s(4, 1) | 10 => s(4, 2)
  | 11 => s(5, 2) | 12 => s(5, 3)
  | 13 => s(6, 3) | _ => s(6, 1)

lemma fig3G3_loopless : (⟨fig3G3Ends⟩ : Multigraph (Fin 7) (Fin 15)).IsLoopless := by
  rw [Multigraph.isLoopless_iff]; intro e; fin_cases e <;> decide

/-- Figure 3 graph `G_3`: 7 vertices (`0` = center, `1, 2, 3` = three hubs linked to `0` with
multiplicity 3, `4, 5, 6` = three degree-2 cycle midpoints connecting `(1,2)`, `(2,3)`, `(3,1)`),
15 edges, `etw(G_3) = 6`. -/
abbrev fig3G3 : FinMultigraph := ⟨7, 15, ⟨fig3G3Ends⟩, fig3G3_loopless⟩

/-- Edge incidence function of `G_4`. -/
@[expose] def fig3G4Ends (e : Fin 12) : Sym2 (Fin 4) :=
  match e.1 with
  | 0 => s(0, 1) | 1 => s(0, 1) | 2 => s(0, 1)
  | 3 => s(0, 2) | 4 => s(0, 2) | 5 => s(0, 2)
  | 6 => s(0, 3) | 7 => s(0, 3) | 8 => s(0, 3)
  | 9 => s(1, 2) | 10 => s(2, 3) | _ => s(3, 1)

lemma fig3G4_loopless : (⟨fig3G4Ends⟩ : Multigraph (Fin 4) (Fin 12)).IsLoopless := by
  rw [Multigraph.isLoopless_iff]; intro e; fin_cases e <;> decide

/-- Figure 3 graph `G_4`: 4 vertices (`0` = center, `1, 2, 3` = three hubs linked to `0` with
multiplicity 3 and pairwise forming a triangle), 12 edges, `etw(G_4) = 8`. -/
abbrev fig3G4 : FinMultigraph := ⟨4, 12, ⟨fig3G4Ends⟩, fig3G4_loopless⟩

/-- `etw(G_3) = 6` (Figure 3). -/
theorem etw_fig3G3 : etw fig3G3.graph = 6 := by
  refine le_antisymm ?_ ?_
  · rw [etw_le_iff]
    let f : Fin 7 → Fin 7 := fun i ↦
      match i.1 with | 0 => 4 | 1 => 5 | 2 => 6 | 3 => 0 | 4 => 1 | 5 => 2 | _ => 3
    let g : Fin 7 → Fin 7 := fun v ↦
      match v.1 with | 4 => 0 | 5 => 1 | 6 => 2 | 0 => 3 | 1 => 4 | 2 => 5 | _ => 6
    let L : Fin 7 ≃ Fin 7 :=
      ⟨f, g, by intro i; fin_cases i <;> rfl, by intro v; fin_cases v <;> rfl⟩
    refine hasEtwLe_iff.mpr ⟨7, L, layoutCost_le_iff.mpr fun i ↦ ?_⟩
    rw [deltaEC_eq]
    have hadj01 : fig3G3.graph.toSimpleGraph.Adj 0 1 :=
      (Multigraph.toSimpleGraph_adj _).mpr ((fig3G3.graph.adj_iff).mpr ⟨by decide, 0, by decide⟩)
    have hadj02 : fig3G3.graph.toSimpleGraph.Adj 0 2 :=
      (Multigraph.toSimpleGraph_adj _).mpr ((fig3G3.graph.adj_iff).mpr ⟨by decide, 3, by decide⟩)
    have hadj03 : fig3G3.graph.toSimpleGraph.Adj 0 3 :=
      (Multigraph.toSimpleGraph_adj _).mpr ((fig3G3.graph.adj_iff).mpr ⟨by decide, 6, by decide⟩)
    have hadj41 : fig3G3.graph.toSimpleGraph.Adj 4 1 :=
      (Multigraph.toSimpleGraph_adj _).mpr ((fig3G3.graph.adj_iff).mpr ⟨by decide, 9, by decide⟩)
    have hadj52 : fig3G3.graph.toSimpleGraph.Adj 5 2 :=
      (Multigraph.toSimpleGraph_adj _).mpr ((fig3G3.graph.adj_iff).mpr ⟨by decide, 11, by decide⟩)
    have hadj63 : fig3G3.graph.toSimpleGraph.Adj 6 3 :=
      (Multigraph.toSimpleGraph_adj _).mpr ((fig3G3.graph.adj_iff).mpr ⟨by decide, 13, by decide⟩)
    have h0123_in : ∀ (i : Fin 7), i.1 ≤ 3 →
        ({0, 1, 2, 3} : Set (Fin 7)) ⊆ layoutComp fig3G3.graph L i := by
      intro i hi
      have hS : ∀ v : Fin 7, v.1 ≤ 3 → v ∈ layoutSuffix L i := by
        intro v hv; rw [mem_layoutSuffix_iff]
        have hgv : 3 ≤ (g v).1 := by
          have hc : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by
            have := v.isLt; fin_cases v <;> simp_all
          rcases hc with rfl | rfl | rfl | rfl <;> decide
        change i.1 ≤ (g v).1; omega
      have h0_reach : ∀ (v : Fin 7) (hv : v.1 ≤ 3),
          (fig3G3.graph.toSimpleGraph.induce (layoutSuffix L i)).Reachable
            ⟨0, hS 0 (by omega)⟩ ⟨v, hS v hv⟩ := by
        intro v hv
        have hc : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by fin_cases v <;> simp_all
        rcases hc with rfl | rfl | rfl | rfl
        · exact Reachable.refl _
        · exact (show (fig3G3.graph.toSimpleGraph.induce (layoutSuffix L i)).Adj
            ⟨0, hS 0 (by omega)⟩ ⟨1, hS 1 (by omega)⟩ from hadj01).reachable
        · exact (show (fig3G3.graph.toSimpleGraph.induce (layoutSuffix L i)).Adj
            ⟨0, hS 0 (by omega)⟩ ⟨2, hS 2 (by omega)⟩ from hadj02).reachable
        · exact (show (fig3G3.graph.toSimpleGraph.induce (layoutSuffix L i)).Adj
            ⟨0, hS 0 (by omega)⟩ ⟨3, hS 3 (by omega)⟩ from hadj03).reachable
      have hLi_reach : (fig3G3.graph.toSimpleGraph.induce (layoutSuffix L i)).Reachable
          ⟨L i, self_mem_layoutSuffix L i⟩ ⟨0, hS 0 (by omega)⟩ := by
        have hc : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> simp_all
        rcases hc with rfl | rfl | rfl | rfl
        · exact (show (fig3G3.graph.toSimpleGraph.induce (layoutSuffix L 0)).Adj
            ⟨4, self_mem_layoutSuffix L 0⟩ ⟨1, hS 1 (by omega)⟩ from hadj41).reachable.trans
            (h0_reach 1 (by omega)).symm
        · exact (show (fig3G3.graph.toSimpleGraph.induce (layoutSuffix L 1)).Adj
            ⟨5, self_mem_layoutSuffix L 1⟩ ⟨2, hS 2 (by omega)⟩ from hadj52).reachable.trans
            (h0_reach 2 (by omega)).symm
        · exact (show (fig3G3.graph.toSimpleGraph.induce (layoutSuffix L 2)).Adj
            ⟨6, self_mem_layoutSuffix L 2⟩ ⟨3, hS 3 (by omega)⟩ from hadj63).reachable.trans
            (h0_reach 3 (by omega)).symm
        · exact Reachable.refl _
      intro v hv
      have hvl : v.1 ≤ 3 := by rcases hv with rfl | rfl | rfl | rfl <;> decide
      exact mem_layoutComp_iff.mpr ⟨hS v hvl, hLi_reach.trans (h0_reach v hvl)⟩
    by_cases hi : i.1 ≤ 3
    · have hsub : edgeCut fig3G3.graph (layoutComp fig3G3.graph L i) ⊆
          {e : Fin 15 | 9 ≤ e.1} := by
        intro e he
        rcases mem_edgeCut_iff.mp he with ⟨_, _, b, hb, hlink⟩
        by_contra hlt
        have hlt' : e.1 < 9 := Nat.lt_of_not_le hlt
        have hb03 : b ∈ ({0, 1, 2, 3} : Set (Fin 7)) := by
          have hb_mem : b ∈ fig3G3Ends e := hlink.right_mem
          have he_sub : ∀ e : Fin 15, e.1 < 9 →
            ∀ x ∈ fig3G3Ends e, x ∈ ({0, 1, 2, 3} : Set (Fin 7)) := by
            intro e' he' x hx
            fin_cases e' <;> first | exact absurd he' (by decide) |
              (simp only [fig3G3Ends, Sym2.mem_iff, Set.mem_insert_iff,
                Set.mem_singleton_iff] at hx ⊢; rcases hx with rfl | rfl <;> simp)
          exact he_sub e hlt' b hb_mem
        exact hb (h0123_in i hi hb03)
      have hcard6 : ({e : Fin 15 | 9 ≤ e.1} : Set (Fin 15)).ncard ≤ 6 := by
        have hEq : ({e : Fin 15 | 9 ≤ e.1} : Set (Fin 15)) =
            (Finset.univ.filter (fun e : Fin 15 ↦ 9 ≤ e.1) : Set (Fin 15)) := by ext e; simp
        rw [hEq, Set.ncard_coe_finset]; decide
      exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans hcard6
    · have hcomp : layoutComp fig3G3.graph L i = {L i} := by
        ext v; simp only [mem_layoutComp_iff, mem_layoutSuffix_iff, Set.mem_singleton_iff]
        constructor
        · rintro ⟨_, ⟨p⟩⟩
          cases p with
          | nil => rfl
          | @cons _ w _ hadj _ =>
            exfalso
            have hLi : L i = 1 ∨ L i = 2 ∨ L i = 3 := by
              have hci : i = 4 ∨ i = 5 ∨ i = 6 := by fin_cases i <;> simp_all
              rcases hci with rfl | rfl | rfl <;> simp [L, f]
            have hw : w.1 = 1 ∨ w.1 = 2 ∨ w.1 = 3 := by
              have hws : i.1 ≤ (g w.1).1 := mem_layoutSuffix_iff.mp w.2
              have hgw : ∀ z : Fin 7, 4 ≤ (g z).1 → z = 1 ∨ z = 2 ∨ z = 3 := by
                intro z hz
                have hc : z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 ∨ z = 5 ∨ z = 6 := by
                  fin_cases z <;> simp
                rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · exact absurd hz (by decide)
                · exact Or.inl rfl
                · exact Or.inr (Or.inl rfl)
                · exact Or.inr (Or.inr rfl)
                · exact absurd hz (by decide)
                · exact absurd hz (by decide)
                · exact absurd hz (by decide)
              exact hgw w.1 (by omega)
            have hadjG : fig3G3.graph.Adj (L i) w.1 := (Multigraph.toSimpleGraph_adj _).mp hadj
            rcases (fig3G3.graph.adj_iff).mp hadjG with ⟨_, e, he⟩
            have hno : ∀ e : Fin 15, ∀ a b : Fin 7, fig3G3Ends e = s(a, b) →
                (a = 1 ∨ a = 2 ∨ a = 3) → (b = 1 ∨ b = 2 ∨ b = 3) → False := by
              intro e a b he ha hb
              have hmem : ∃ x ∈ fig3G3Ends e, x ≠ 1 ∧ x ≠ 2 ∧ x ≠ 3 := by
                fin_cases e
                · exact ⟨0, by decide, by decide⟩
                · exact ⟨0, by decide, by decide⟩
                · exact ⟨0, by decide, by decide⟩
                · exact ⟨0, by decide, by decide⟩
                · exact ⟨0, by decide, by decide⟩
                · exact ⟨0, by decide, by decide⟩
                · exact ⟨0, by decide, by decide⟩
                · exact ⟨0, by decide, by decide⟩
                · exact ⟨0, by decide, by decide⟩
                · exact ⟨4, by decide, by decide⟩
                · exact ⟨4, by decide, by decide⟩
                · exact ⟨5, by decide, by decide⟩
                · exact ⟨5, by decide, by decide⟩
                · exact ⟨6, by decide, by decide⟩
                · exact ⟨6, by decide, by decide⟩
              rcases hmem with ⟨x, hx, hx1, hx2, hx3⟩
              rw [he, Sym2.mem_iff] at hx
              rcases hx with rfl | rfl
              · rcases ha with h | h | h
                · exact hx1 h
                · exact hx2 h
                · exact hx3 h
              · rcases hb with h | h | h
                · exact hx1 h
                · exact hx2 h
                · exact hx3 h
            exact hno e (L i) w.1 he hLi hw
        · rintro rfl; exact ⟨by rw [L.symm_apply_apply], Reachable.refl _⟩
      rw [hcomp, ncard_edgeCut_singleton fig3G3.loopless, edeg_eq]
      have h5 : ∀ v : Fin 7, v = 1 ∨ v = 2 ∨ v = 3 →
          {e : Fin 15 | fig3G3.graph.Inc e v}.ncard ≤ 6 := by
        intro v hv
        have hEq : {e : Fin 15 | fig3G3.graph.Inc e v} =
            (Finset.univ.filter (fun e : Fin 15 ↦ v ∈ fig3G3Ends e) : Set (Fin 15)) := by
          ext e; simp [Multigraph.inc_iff]
        rw [hEq, Set.ncard_coe_finset]
        rcases hv with rfl | rfl | rfl <;> decide
      exact h5 (L i) (by
        have hci : i = 4 ∨ i = 5 ∨ i = 6 := by fin_cases i <;> simp_all
        rcases hci with rfl | rfl | rfl <;> simp [L, f])
  · rcases hasEtwLe_iff.mp (hasEtwLe_etw fig3G3.graph) with ⟨n, L, hL⟩
    have hn : n = 7 := by simpa using Fintype.card_congr L
    subst hn
    let pos := L.symm
    have hstep_le : ∀ i : Fin 7, (edgeCut fig3G3.graph (layoutComp fig3G3.graph L i)).ncard ≤
        etw fig3G3.graph := fun i ↦ by
      rw [← deltaEC_eq]; exact (le_layoutCost (deltaEC fig3G3.graph L) i).trans hL
    have hcut_hub : ∀ (X : Set (Fin 7)) (h : Fin 7), 0 ∈ X → h ∉ X →
        (h = 1 → ({0, 1, 2} : Set (Fin 15)) ⊆ edgeCut fig3G3.graph X) ∧
        (h = 2 → ({3, 4, 5} : Set (Fin 15)) ⊆ edgeCut fig3G3.graph X) ∧
        (h = 3 → ({6, 7, 8} : Set (Fin 15)) ⊆ edgeCut fig3G3.graph X) := by
      intro X h h0 hh
      refine ⟨?_, ?_, ?_⟩
      · rintro rfl e he; rcases he with rfl | rfl | rfl <;>
          exact mem_edgeCut_iff.mpr ⟨0, h0, 1, hh, (Multigraph.isLink_iff _).mpr (by decide)⟩
      · rintro rfl e he; rcases he with rfl | rfl | rfl <;>
          exact mem_edgeCut_iff.mpr ⟨0, h0, 2, hh, (Multigraph.isLink_iff _).mpr (by decide)⟩
      · rintro rfl e he; rcases he with rfl | rfl | rfl <;>
          exact mem_edgeCut_iff.mpr ⟨0, h0, 3, hh, (Multigraph.isLink_iff _).mpr (by decide)⟩
    have hcut_hub_rev : ∀ (X : Set (Fin 7)) (h : Fin 7), h ∈ X → 0 ∉ X →
        (h = 1 → ({0, 1, 2} : Set (Fin 15)) ⊆ edgeCut fig3G3.graph X) ∧
        (h = 2 → ({3, 4, 5} : Set (Fin 15)) ⊆ edgeCut fig3G3.graph X) ∧
        (h = 3 → ({6, 7, 8} : Set (Fin 15)) ⊆ edgeCut fig3G3.graph X) := by
      intro X h hh h0
      refine ⟨?_, ?_, ?_⟩
      · rintro rfl e he; rcases he with rfl | rfl | rfl <;>
          exact mem_edgeCut_iff.mpr ⟨1, hh, 0, h0, (Multigraph.isLink_iff _).mpr (by decide)⟩
      · rintro rfl e he; rcases he with rfl | rfl | rfl <;>
          exact mem_edgeCut_iff.mpr ⟨2, hh, 0, h0, (Multigraph.isLink_iff _).mpr (by decide)⟩
      · rintro rfl e he; rcases he with rfl | rfl | rfl <;>
          exact mem_edgeCut_iff.mpr ⟨3, hh, 0, h0, (Multigraph.isLink_iff _).mpr (by decide)⟩
    have h6_of_sub : ∀ (i : Fin 7) (S : Finset (Fin 15)), S.card = 6 →
        (S : Set (Fin 15)) ⊆ edgeCut fig3G3.graph (layoutComp fig3G3.graph L i) →
        6 ≤ etw fig3G3.graph := fun i S hSc hsub ↦ by
      have h1 : 6 ≤ (edgeCut fig3G3.graph (layoutComp fig3G3.graph L i)).ncard := by
        rw [← hSc, ← Set.ncard_coe_finset]; exact Set.ncard_le_ncard hsub (Set.toFinite _)
      exact h1.trans (hstep_le i)
    have hhub_in_C0 : ∀ h : Fin 7, (h = 1 ∨ h = 2 ∨ h = 3) → pos 0 < pos h →
        h ∈ layoutComp fig3G3.graph L (pos 0) := by
      intro h hh hlt
      refine mem_layoutComp_iff.mpr ⟨mem_layoutSuffix_iff.mpr (le_of_lt hlt), ?_⟩
      have h0eq : L (pos 0) = 0 := L.apply_symm_apply 0
      have hadj : fig3G3.graph.Adj 0 h := by
        rcases hh with rfl | rfl | rfl
        · exact (fig3G3.graph.adj_iff).mpr ⟨by decide, 0, by decide⟩
        · exact (fig3G3.graph.adj_iff).mpr ⟨by decide, 3, by decide⟩
        · exact (fig3G3.graph.adj_iff).mpr ⟨by decide, 6, by decide⟩
      exact (show (fig3G3.graph.toSimpleGraph.induce (layoutSuffix L (pos 0))).Adj
        ⟨L (pos 0), self_mem_layoutSuffix L (pos 0)⟩
        ⟨h, mem_layoutSuffix_iff.mpr (le_of_lt hlt)⟩ from
        (Multigraph.toSimpleGraph_adj _).mpr (h0eq.symm ▸ hadj)).reachable
    have hnot_in_C : ∀ (i : Fin 7) (v : Fin 7), pos v < i →
        v ∉ layoutComp fig3G3.graph L i := fun i v hlt hv ↦
      not_le.mpr hlt (mem_layoutSuffix_iff.mp (mem_layoutComp_iff.mp hv).1)
    have h0_in_C0 : (0 : Fin 7) ∈ layoutComp fig3G3.graph L (pos 0) := by
      have h0mem : L (pos 0) ∈ layoutComp fig3G3.graph L (pos 0) :=
        mem_layoutComp_iff.mpr ⟨self_mem_layoutSuffix L (pos 0), Reachable.refl _⟩
      rwa [L.apply_symm_apply] at h0mem
    have hpair_after : ∀ (u v m : Fin 7) (eu ev : Fin 15),
        (u = 1 ∨ u = 2 ∨ u = 3) → (v = 1 ∨ v = 2 ∨ v = 3) → u ≠ v →
        fig3G3.graph.IsLink eu m u → fig3G3.graph.IsLink ev m v →
        pos 0 < pos u → pos 0 < pos v → pos 0 < pos m → 6 ≤ etw fig3G3.graph := by
      intro u v m eu ev hu hv huv heu hev h0u h0v h0m
      let i : Fin 7 := min (pos u) (min (pos v) (pos m))
      have h0i : pos 0 < i := lt_min h0u (lt_min h0v h0m)
      have huS : u ∈ layoutSuffix L i := mem_layoutSuffix_iff.mpr (min_le_left _ _)
      have hvS : v ∈ layoutSuffix L i :=
        mem_layoutSuffix_iff.mpr ((min_le_right _ _).trans (min_le_left _ _))
      have hmS : m ∈ layoutSuffix L i :=
        mem_layoutSuffix_iff.mpr ((min_le_right _ _).trans (min_le_right _ _))
      have hmu : (fig3G3.graph.toSimpleGraph.induce (layoutSuffix L i)).Reachable
          ⟨m, hmS⟩ ⟨u, huS⟩ :=
        (show (fig3G3.graph.toSimpleGraph.induce (layoutSuffix L i)).Adj ⟨m, hmS⟩ ⟨u, huS⟩ from
          (Multigraph.toSimpleGraph_adj _).mpr ((fig3G3.graph.adj_iff).mpr
            ⟨fig3G3.loopless.ne_of_isLink heu, eu, heu.ends_eq⟩)).reachable
      have hmv : (fig3G3.graph.toSimpleGraph.induce (layoutSuffix L i)).Reachable
          ⟨m, hmS⟩ ⟨v, hvS⟩ :=
        (show (fig3G3.graph.toSimpleGraph.induce (layoutSuffix L i)).Adj ⟨m, hmS⟩ ⟨v, hvS⟩ from
          (Multigraph.toSimpleGraph_adj _).mpr ((fig3G3.graph.adj_iff).mpr
            ⟨fig3G3.loopless.ne_of_isLink hev, ev, hev.ends_eq⟩)).reachable
      have hLi_eq : L i = u ∨ L i = v ∨ L i = m := by
        have hmin : i = pos u ∨ i = pos v ∨ i = pos m := by
          rcases min_cases (pos u) (min (pos v) (pos m)) with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact Or.inl h1
          · rcases min_cases (pos v) (pos m) with ⟨h2, _⟩ | ⟨h2, _⟩
            · exact Or.inr (Or.inl (h1.trans h2))
            · exact Or.inr (Or.inr (h1.trans h2))
        rcases hmin with h | h | h
        · left; rw [h]; exact L.apply_symm_apply u
        · right; left; rw [h]; exact L.apply_symm_apply v
        · right; right; rw [h]; exact L.apply_symm_apply m
      have hLm : (fig3G3.graph.toSimpleGraph.induce (layoutSuffix L i)).Reachable
          ⟨L i, self_mem_layoutSuffix L i⟩ ⟨m, hmS⟩ := by
        rcases hLi_eq with h | h | h
        · exact (show ⟨L i, self_mem_layoutSuffix L i⟩ = (⟨u, huS⟩ : layoutSuffix L i) from
            Subtype.ext h) ▸ hmu.symm
        · exact (show ⟨L i, self_mem_layoutSuffix L i⟩ = (⟨v, hvS⟩ : layoutSuffix L i) from
            Subtype.ext h) ▸ hmv.symm
        · exact (show ⟨L i, self_mem_layoutSuffix L i⟩ = (⟨m, hmS⟩ : layoutSuffix L i) from
            Subtype.ext h) ▸ Reachable.refl _
      have huC : u ∈ layoutComp fig3G3.graph L i := mem_layoutComp_iff.mpr ⟨huS, hLm.trans hmu⟩
      have hvC : v ∈ layoutComp fig3G3.graph L i := mem_layoutComp_iff.mpr ⟨hvS, hLm.trans hmv⟩
      have h0nC : (0 : Fin 7) ∉ layoutComp fig3G3.graph L i := hnot_in_C i 0 h0i
      rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
      · exact (huv rfl).elim
      · refine h6_of_sub i {0, 1, 2, 3, 4, 5} (by decide) fun e he ↦ ?_
        simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl
        · exact (hcut_hub_rev _ 1 huC h0nC).1 rfl (by simp)
        · exact (hcut_hub_rev _ 1 huC h0nC).1 rfl (by simp)
        · exact (hcut_hub_rev _ 1 huC h0nC).1 rfl (by simp)
        · exact (hcut_hub_rev _ 2 hvC h0nC).2.1 rfl (by simp)
        · exact (hcut_hub_rev _ 2 hvC h0nC).2.1 rfl (by simp)
        · exact (hcut_hub_rev _ 2 hvC h0nC).2.1 rfl (by simp)
      · refine h6_of_sub i {0, 1, 2, 6, 7, 8} (by decide) fun e he ↦ ?_
        simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl
        · exact (hcut_hub_rev _ 1 huC h0nC).1 rfl (by simp)
        · exact (hcut_hub_rev _ 1 huC h0nC).1 rfl (by simp)
        · exact (hcut_hub_rev _ 1 huC h0nC).1 rfl (by simp)
        · exact (hcut_hub_rev _ 3 hvC h0nC).2.2 rfl (by simp)
        · exact (hcut_hub_rev _ 3 hvC h0nC).2.2 rfl (by simp)
        · exact (hcut_hub_rev _ 3 hvC h0nC).2.2 rfl (by simp)
      · refine h6_of_sub i {0, 1, 2, 3, 4, 5} (by decide) fun e he ↦ ?_
        simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl
        · exact (hcut_hub_rev _ 1 hvC h0nC).1 rfl (by simp)
        · exact (hcut_hub_rev _ 1 hvC h0nC).1 rfl (by simp)
        · exact (hcut_hub_rev _ 1 hvC h0nC).1 rfl (by simp)
        · exact (hcut_hub_rev _ 2 huC h0nC).2.1 rfl (by simp)
        · exact (hcut_hub_rev _ 2 huC h0nC).2.1 rfl (by simp)
        · exact (hcut_hub_rev _ 2 huC h0nC).2.1 rfl (by simp)
      · exact (huv rfl).elim
      · refine h6_of_sub i {3, 4, 5, 6, 7, 8} (by decide) fun e he ↦ ?_
        simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl
        · exact (hcut_hub_rev _ 2 huC h0nC).2.1 rfl (by simp)
        · exact (hcut_hub_rev _ 2 huC h0nC).2.1 rfl (by simp)
        · exact (hcut_hub_rev _ 2 huC h0nC).2.1 rfl (by simp)
        · exact (hcut_hub_rev _ 3 hvC h0nC).2.2 rfl (by simp)
        · exact (hcut_hub_rev _ 3 hvC h0nC).2.2 rfl (by simp)
        · exact (hcut_hub_rev _ 3 hvC h0nC).2.2 rfl (by simp)
      · refine h6_of_sub i {0, 1, 2, 6, 7, 8} (by decide) fun e he ↦ ?_
        simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl
        · exact (hcut_hub_rev _ 1 hvC h0nC).1 rfl (by simp)
        · exact (hcut_hub_rev _ 1 hvC h0nC).1 rfl (by simp)
        · exact (hcut_hub_rev _ 1 hvC h0nC).1 rfl (by simp)
        · exact (hcut_hub_rev _ 3 huC h0nC).2.2 rfl (by simp)
        · exact (hcut_hub_rev _ 3 huC h0nC).2.2 rfl (by simp)
        · exact (hcut_hub_rev _ 3 huC h0nC).2.2 rfl (by simp)
      · refine h6_of_sub i {3, 4, 5, 6, 7, 8} (by decide) fun e he ↦ ?_
        simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl
        · exact (hcut_hub_rev _ 2 hvC h0nC).2.1 rfl (by simp)
        · exact (hcut_hub_rev _ 2 hvC h0nC).2.1 rfl (by simp)
        · exact (hcut_hub_rev _ 2 hvC h0nC).2.1 rfl (by simp)
        · exact (hcut_hub_rev _ 3 huC h0nC).2.2 rfl (by simp)
        · exact (hcut_hub_rev _ 3 huC h0nC).2.2 rfl (by simp)
        · exact (hcut_hub_rev _ 3 huC h0nC).2.2 rfl (by simp)
      · exact (huv rfl).elim
    have hne1 : pos 1 ≠ pos 0 := pos.injective.ne (by decide)
    have hne2 : pos 2 ≠ pos 0 := pos.injective.ne (by decide)
    have hne3 : pos 3 ≠ pos 0 := pos.injective.ne (by decide)
    have hne4 : pos 4 ≠ pos 0 := pos.injective.ne (by decide)
    have hne5 : pos 5 ≠ pos 0 := pos.injective.ne (by decide)
    have hne6 : pos 6 ≠ pos 0 := pos.injective.ne (by decide)
    rcases lt_or_gt_of_ne hne1 with h1lt | h1gt <;>
    rcases lt_or_gt_of_ne hne2 with h2lt | h2gt <;>
    rcases lt_or_gt_of_ne hne3 with h3lt | h3gt
    · refine h6_of_sub (pos 0) {0, 1, 2, 3, 4, 5} (by decide) fun e he ↦ ?_
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl
      · exact (hcut_hub _ 1 h0_in_C0 (hnot_in_C _ 1 h1lt)).1 rfl (by simp)
      · exact (hcut_hub _ 1 h0_in_C0 (hnot_in_C _ 1 h1lt)).1 rfl (by simp)
      · exact (hcut_hub _ 1 h0_in_C0 (hnot_in_C _ 1 h1lt)).1 rfl (by simp)
      · exact (hcut_hub _ 2 h0_in_C0 (hnot_in_C _ 2 h2lt)).2.1 rfl (by simp)
      · exact (hcut_hub _ 2 h0_in_C0 (hnot_in_C _ 2 h2lt)).2.1 rfl (by simp)
      · exact (hcut_hub _ 2 h0_in_C0 (hnot_in_C _ 2 h2lt)).2.1 rfl (by simp)
    · refine h6_of_sub (pos 0) {0, 1, 2, 3, 4, 5} (by decide) fun e he ↦ ?_
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl
      · exact (hcut_hub _ 1 h0_in_C0 (hnot_in_C _ 1 h1lt)).1 rfl (by simp)
      · exact (hcut_hub _ 1 h0_in_C0 (hnot_in_C _ 1 h1lt)).1 rfl (by simp)
      · exact (hcut_hub _ 1 h0_in_C0 (hnot_in_C _ 1 h1lt)).1 rfl (by simp)
      · exact (hcut_hub _ 2 h0_in_C0 (hnot_in_C _ 2 h2lt)).2.1 rfl (by simp)
      · exact (hcut_hub _ 2 h0_in_C0 (hnot_in_C _ 2 h2lt)).2.1 rfl (by simp)
      · exact (hcut_hub _ 2 h0_in_C0 (hnot_in_C _ 2 h2lt)).2.1 rfl (by simp)
    · refine h6_of_sub (pos 0) {0, 1, 2, 6, 7, 8} (by decide) fun e he ↦ ?_
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl
      · exact (hcut_hub _ 1 h0_in_C0 (hnot_in_C _ 1 h1lt)).1 rfl (by simp)
      · exact (hcut_hub _ 1 h0_in_C0 (hnot_in_C _ 1 h1lt)).1 rfl (by simp)
      · exact (hcut_hub _ 1 h0_in_C0 (hnot_in_C _ 1 h1lt)).1 rfl (by simp)
      · exact (hcut_hub _ 3 h0_in_C0 (hnot_in_C _ 3 h3lt)).2.2 rfl (by simp)
      · exact (hcut_hub _ 3 h0_in_C0 (hnot_in_C _ 3 h3lt)).2.2 rfl (by simp)
      · exact (hcut_hub _ 3 h0_in_C0 (hnot_in_C _ 3 h3lt)).2.2 rfl (by simp)
    · rcases lt_or_gt_of_ne hne5 with h5lt | h5gt
      · have h2C := hhub_in_C0 2 (Or.inr (Or.inl rfl)) h2gt
        have h3C := hhub_in_C0 3 (Or.inr (Or.inr rfl)) h3gt
        have h1n := hnot_in_C (pos 0) 1 h1lt
        have h5n := hnot_in_C (pos 0) 5 h5lt
        by_cases h4C : (4 : Fin 7) ∈ layoutComp fig3G3.graph L (pos 0)
        · refine h6_of_sub (pos 0) {0, 1, 2, 11, 12, 9} (by decide) fun e he ↦ ?_
          simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at he
          rcases he with rfl | rfl | rfl | rfl | rfl | rfl
          · exact (hcut_hub _ 1 h0_in_C0 h1n).1 rfl (by simp)
          · exact (hcut_hub _ 1 h0_in_C0 h1n).1 rfl (by simp)
          · exact (hcut_hub _ 1 h0_in_C0 h1n).1 rfl (by simp)
          · exact mem_edgeCut_iff.mpr ⟨2, h2C, 5, h5n, (Multigraph.isLink_iff _).mpr (by decide)⟩
          · exact mem_edgeCut_iff.mpr ⟨3, h3C, 5, h5n, (Multigraph.isLink_iff _).mpr (by decide)⟩
          · exact mem_edgeCut_iff.mpr ⟨4, h4C, 1, h1n, (Multigraph.isLink_iff _).mpr (by decide)⟩
        · refine h6_of_sub (pos 0) {0, 1, 2, 11, 12, 10} (by decide) fun e he ↦ ?_
          simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at he
          rcases he with rfl | rfl | rfl | rfl | rfl | rfl
          · exact (hcut_hub _ 1 h0_in_C0 h1n).1 rfl (by simp)
          · exact (hcut_hub _ 1 h0_in_C0 h1n).1 rfl (by simp)
          · exact (hcut_hub _ 1 h0_in_C0 h1n).1 rfl (by simp)
          · exact mem_edgeCut_iff.mpr ⟨2, h2C, 5, h5n, (Multigraph.isLink_iff _).mpr (by decide)⟩
          · exact mem_edgeCut_iff.mpr ⟨3, h3C, 5, h5n, (Multigraph.isLink_iff _).mpr (by decide)⟩
          · exact mem_edgeCut_iff.mpr ⟨2, h2C, 4, h4C, (Multigraph.isLink_iff _).mpr (by decide)⟩
      · exact hpair_after 2 3 5 11 12 (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) (by decide)
          ((Multigraph.isLink_iff _).mpr (by decide)) ((Multigraph.isLink_iff _).mpr (by decide))
          h2gt h3gt h5gt
    · refine h6_of_sub (pos 0) {3, 4, 5, 6, 7, 8} (by decide) fun e he ↦ ?_
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl
      · exact (hcut_hub _ 2 h0_in_C0 (hnot_in_C _ 2 h2lt)).2.1 rfl (by simp)
      · exact (hcut_hub _ 2 h0_in_C0 (hnot_in_C _ 2 h2lt)).2.1 rfl (by simp)
      · exact (hcut_hub _ 2 h0_in_C0 (hnot_in_C _ 2 h2lt)).2.1 rfl (by simp)
      · exact (hcut_hub _ 3 h0_in_C0 (hnot_in_C _ 3 h3lt)).2.2 rfl (by simp)
      · exact (hcut_hub _ 3 h0_in_C0 (hnot_in_C _ 3 h3lt)).2.2 rfl (by simp)
      · exact (hcut_hub _ 3 h0_in_C0 (hnot_in_C _ 3 h3lt)).2.2 rfl (by simp)
    · rcases lt_or_gt_of_ne hne6 with h6lt | h6gt
      · have h1C := hhub_in_C0 1 (Or.inl rfl) h1gt
        have h3C := hhub_in_C0 3 (Or.inr (Or.inr rfl)) h3gt
        have h2n := hnot_in_C (pos 0) 2 h2lt
        have h6n := hnot_in_C (pos 0) 6 h6lt
        by_cases h4C : (4 : Fin 7) ∈ layoutComp fig3G3.graph L (pos 0)
        · refine h6_of_sub (pos 0) {3, 4, 5, 13, 14, 10} (by decide) fun e he ↦ ?_
          simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at he
          rcases he with rfl | rfl | rfl | rfl | rfl | rfl
          · exact (hcut_hub _ 2 h0_in_C0 h2n).2.1 rfl (by simp)
          · exact (hcut_hub _ 2 h0_in_C0 h2n).2.1 rfl (by simp)
          · exact (hcut_hub _ 2 h0_in_C0 h2n).2.1 rfl (by simp)
          · exact mem_edgeCut_iff.mpr ⟨3, h3C, 6, h6n, (Multigraph.isLink_iff _).mpr (by decide)⟩
          · exact mem_edgeCut_iff.mpr ⟨1, h1C, 6, h6n, (Multigraph.isLink_iff _).mpr (by decide)⟩
          · exact mem_edgeCut_iff.mpr ⟨4, h4C, 2, h2n, (Multigraph.isLink_iff _).mpr (by decide)⟩
        · refine h6_of_sub (pos 0) {3, 4, 5, 13, 14, 9} (by decide) fun e he ↦ ?_
          simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at he
          rcases he with rfl | rfl | rfl | rfl | rfl | rfl
          · exact (hcut_hub _ 2 h0_in_C0 h2n).2.1 rfl (by simp)
          · exact (hcut_hub _ 2 h0_in_C0 h2n).2.1 rfl (by simp)
          · exact (hcut_hub _ 2 h0_in_C0 h2n).2.1 rfl (by simp)
          · exact mem_edgeCut_iff.mpr ⟨3, h3C, 6, h6n, (Multigraph.isLink_iff _).mpr (by decide)⟩
          · exact mem_edgeCut_iff.mpr ⟨1, h1C, 6, h6n, (Multigraph.isLink_iff _).mpr (by decide)⟩
          · exact mem_edgeCut_iff.mpr ⟨1, h1C, 4, h4C, (Multigraph.isLink_iff _).mpr (by decide)⟩
      · exact hpair_after 1 3 6 14 13 (Or.inl rfl) (Or.inr (Or.inr rfl)) (by decide)
          ((Multigraph.isLink_iff _).mpr (by decide)) ((Multigraph.isLink_iff _).mpr (by decide))
          h1gt h3gt h6gt
    · rcases lt_or_gt_of_ne hne4 with h4lt | h4gt
      · have h1C := hhub_in_C0 1 (Or.inl rfl) h1gt
        have h2C := hhub_in_C0 2 (Or.inr (Or.inl rfl)) h2gt
        have h3n := hnot_in_C (pos 0) 3 h3lt
        have h4n := hnot_in_C (pos 0) 4 h4lt
        by_cases h5C : (5 : Fin 7) ∈ layoutComp fig3G3.graph L (pos 0)
        · refine h6_of_sub (pos 0) {6, 7, 8, 9, 10, 12} (by decide) fun e he ↦ ?_
          simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at he
          rcases he with rfl | rfl | rfl | rfl | rfl | rfl
          · exact (hcut_hub _ 3 h0_in_C0 h3n).2.2 rfl (by simp)
          · exact (hcut_hub _ 3 h0_in_C0 h3n).2.2 rfl (by simp)
          · exact (hcut_hub _ 3 h0_in_C0 h3n).2.2 rfl (by simp)
          · exact mem_edgeCut_iff.mpr ⟨1, h1C, 4, h4n, (Multigraph.isLink_iff _).mpr (by decide)⟩
          · exact mem_edgeCut_iff.mpr ⟨2, h2C, 4, h4n, (Multigraph.isLink_iff _).mpr (by decide)⟩
          · exact mem_edgeCut_iff.mpr ⟨5, h5C, 3, h3n, (Multigraph.isLink_iff _).mpr (by decide)⟩
        · refine h6_of_sub (pos 0) {6, 7, 8, 9, 10, 11} (by decide) fun e he ↦ ?_
          simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at he
          rcases he with rfl | rfl | rfl | rfl | rfl | rfl
          · exact (hcut_hub _ 3 h0_in_C0 h3n).2.2 rfl (by simp)
          · exact (hcut_hub _ 3 h0_in_C0 h3n).2.2 rfl (by simp)
          · exact (hcut_hub _ 3 h0_in_C0 h3n).2.2 rfl (by simp)
          · exact mem_edgeCut_iff.mpr ⟨1, h1C, 4, h4n, (Multigraph.isLink_iff _).mpr (by decide)⟩
          · exact mem_edgeCut_iff.mpr ⟨2, h2C, 4, h4n, (Multigraph.isLink_iff _).mpr (by decide)⟩
          · exact mem_edgeCut_iff.mpr ⟨2, h2C, 5, h5C, (Multigraph.isLink_iff _).mpr (by decide)⟩
      · exact hpair_after 1 2 4 9 10 (Or.inl rfl) (Or.inr (Or.inl rfl)) (by decide)
          ((Multigraph.isLink_iff _).mpr (by decide)) ((Multigraph.isLink_iff _).mpr (by decide))
          h1gt h2gt h4gt
    · rcases lt_or_gt_of_ne hne4 with h4lt | h4gt
      · rcases lt_or_gt_of_ne hne5 with h5lt | h5gt
        · rcases lt_or_gt_of_ne hne6 with h6lt | h6gt
          · have h1C := hhub_in_C0 1 (Or.inl rfl) h1gt
            have h2C := hhub_in_C0 2 (Or.inr (Or.inl rfl)) h2gt
            have h3C := hhub_in_C0 3 (Or.inr (Or.inr rfl)) h3gt
            have h4n := hnot_in_C (pos 0) 4 h4lt
            have h5n := hnot_in_C (pos 0) 5 h5lt
            have h6n := hnot_in_C (pos 0) 6 h6lt
            refine h6_of_sub (pos 0) {9, 10, 11, 12, 13, 14} (by decide) fun e he ↦ ?_
            simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at he
            rcases he with rfl | rfl | rfl | rfl | rfl | rfl
            · exact mem_edgeCut_iff.mpr ⟨1, h1C, 4, h4n, (Multigraph.isLink_iff _).mpr (by decide)⟩
            · exact mem_edgeCut_iff.mpr ⟨2, h2C, 4, h4n, (Multigraph.isLink_iff _).mpr (by decide)⟩
            · exact mem_edgeCut_iff.mpr ⟨2, h2C, 5, h5n, (Multigraph.isLink_iff _).mpr (by decide)⟩
            · exact mem_edgeCut_iff.mpr ⟨3, h3C, 5, h5n, (Multigraph.isLink_iff _).mpr (by decide)⟩
            · exact mem_edgeCut_iff.mpr ⟨3, h3C, 6, h6n, (Multigraph.isLink_iff _).mpr (by decide)⟩
            · exact mem_edgeCut_iff.mpr ⟨1, h1C, 6, h6n, (Multigraph.isLink_iff _).mpr (by decide)⟩
          · exact hpair_after 1 3 6 14 13 (Or.inl rfl) (Or.inr (Or.inr rfl)) (by decide)
              ((Multigraph.isLink_iff _).mpr (by decide))
                ((Multigraph.isLink_iff _).mpr (by decide))
              h1gt h3gt h6gt
        · exact hpair_after 2 3 5 11 12 (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) (by decide)
            ((Multigraph.isLink_iff _).mpr (by decide)) ((Multigraph.isLink_iff _).mpr (by decide))
            h2gt h3gt h5gt
      · exact hpair_after 1 2 4 9 10 (Or.inl rfl) (Or.inr (Or.inl rfl)) (by decide)
          ((Multigraph.isLink_iff _).mpr (by decide)) ((Multigraph.isLink_iff _).mpr (by decide))
          h1gt h2gt h4gt

/-- `etw(G_4) = 8` (Figure 3). -/
theorem etw_fig3G4 : etw fig3G4.graph = 8 := by
  have hK : ∀ u v : Fin 4, u ≠ v → fig3G4.graph.Adj u v := by
    intro u v hne
    rw [Multigraph.adj_iff]
    refine ⟨hne, ?_⟩
    fin_cases u <;> fin_cases v
    all_goals first | exact (hne rfl).elim | exact ⟨0, by decide⟩ | exact ⟨3, by decide⟩ |
      exact ⟨6, by decide⟩ | exact ⟨9, by decide⟩ | exact ⟨10, by decide⟩ | exact ⟨11, by decide⟩
  refine le_antisymm ?_ ?_
  · rw [etw_le_iff]
    let f : Fin 4 → Fin 4 := fun i ↦ match i.1 with | 0 => 1 | 1 => 0 | 2 => 2 | _ => 3
    let g : Fin 4 → Fin 4 := fun v ↦ match v.1 with | 1 => 0 | 0 => 1 | 2 => 2 | _ => 3
    let L : Fin 4 ≃ Fin 4 :=
      ⟨f, g, by intro i; fin_cases i <;> rfl, by intro v; fin_cases v <;> rfl⟩
    refine hasEtwLe_iff.mpr ⟨4, L, layoutCost_le_iff.mpr fun i ↦ ?_⟩
    rw [deltaEC_eq]
    have hcard_le : ∀ (X : Finset (Fin 4)), layoutComp fig3G4.graph L i = (X : Set (Fin 4)) →
        (Finset.univ.filter (fun e : Fin 12 ↦
          ∃ a ∈ X, ∃ b ∉ X, fig3G4Ends e = s(a, b))).card ≤ 8 →
        (edgeCut fig3G4.graph (layoutComp fig3G4.graph L i)).ncard ≤ 8 := by
      intro X hX hfin
      rw [hX]
      refine le_trans ?_ hfin
      rw [← Set.ncard_coe_finset]
      refine Set.ncard_le_ncard (fun e he ↦ ?_) (Set.toFinite _)
      rcases mem_edgeCut_iff.mp he with ⟨a, ha, b, hb, hlink⟩
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
        ⟨Finset.mem_univ e, a, ha, b, hb, hlink.ends_eq⟩)
    have hci : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> simp
    rcases hci with rfl | rfl | rfl | rfl
    · refine hcard_le {0, 1, 2, 3} ?_ (by decide)
      ext v; simp only [mem_layoutComp_iff, mem_layoutSuffix_iff, Finset.coe_insert,
        Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · intro _; fin_cases v <;> simp
      · intro _
        refine ⟨Nat.zero_le _, ?_⟩
        by_cases hv : v = 1
        · subst hv; exact Reachable.refl _
        · exact (show (fig3G4.graph.toSimpleGraph.induce (layoutSuffix L 0)).Adj
            ⟨1, self_mem_layoutSuffix L 0⟩ ⟨v, mem_layoutSuffix_iff.mpr (Nat.zero_le _)⟩ from
            (Multigraph.toSimpleGraph_adj _).mpr (hK 1 v (Ne.symm hv))).reachable
    · refine hcard_le {0, 2, 3} ?_ (by decide)
      ext v; simp only [mem_layoutComp_iff, mem_layoutSuffix_iff, Finset.coe_insert,
        Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hv, _⟩
        have hv' : (1 : Fin 4) ≤ g v := hv
        have hcv : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by fin_cases v <;> simp
        rcases hcv with rfl | rfl | rfl | rfl
        · simp
        · exact absurd hv' (by decide)
        · simp
        · simp
      · rintro (rfl | rfl | rfl)
        · exact ⟨by change (1 : Fin 4) ≤ g 0; decide, Reachable.refl _⟩
        · exact ⟨by change (1 : Fin 4) ≤ g 2; decide,
            (show (fig3G4.graph.toSimpleGraph.induce (layoutSuffix L 1)).Adj
              ⟨0, self_mem_layoutSuffix L 1⟩
              ⟨2, mem_layoutSuffix_iff.mpr (by change (1 : Fin 4) ≤ g 2; decide)⟩ from
              (Multigraph.toSimpleGraph_adj _).mpr (hK 0 2 (by decide))).reachable⟩
        · exact ⟨by change (1 : Fin 4) ≤ g 3; decide,
            (show (fig3G4.graph.toSimpleGraph.induce (layoutSuffix L 1)).Adj
              ⟨0, self_mem_layoutSuffix L 1⟩
              ⟨3, mem_layoutSuffix_iff.mpr (by change (1 : Fin 4) ≤ g 3; decide)⟩ from
              (Multigraph.toSimpleGraph_adj _).mpr (hK 0 3 (by decide))).reachable⟩
    · refine hcard_le {2, 3} ?_ (by decide)
      rw [layoutComp_two_of_complete4 hK L]; ext v; simp [L, f]
    · refine hcard_le {3} ?_ (by decide)
      ext v; simp only [mem_layoutComp_iff, mem_layoutSuffix_iff, Finset.coe_singleton,
        Set.mem_singleton_iff]
      constructor
      · rintro ⟨hv, _⟩
        have hv' : (3 : Fin 4) ≤ g v := hv
        have hcv : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by fin_cases v <;> simp
        rcases hcv with rfl | rfl | rfl | rfl
        · exact absurd hv' (by decide)
        · exact absurd hv' (by decide)
        · exact absurd hv' (by decide)
        · rfl
      · rintro rfl; exact ⟨by change (3 : Fin 4) ≤ g 3; decide, Reachable.refl _⟩
  · rcases hasEtwLe_iff.mp (hasEtwLe_etw fig3G4.graph) with ⟨n, L, hL⟩
    have hn : n = 4 := by simpa using Fintype.card_congr L
    subst hn
    have hcomp := layoutComp_two_of_complete4 hK L
    have hstep : (edgeCut fig3G4.graph (layoutComp fig3G4.graph L 2)).ncard ≤ etw fig3G4.graph := by
      rw [← deltaEC_eq]; exact (le_layoutCost (deltaEC fig3G4.graph L) 2).trans hL
    rw [hcomp] at hstep
    refine le_trans ?_ hstep
    have h2cut : ∀ u v : Fin 4, u ≠ v →
        8 ≤ (edgeCut fig3G4.graph ({u, v} : Set (Fin 4))).ncard := by
      intro u v huv
      let S : Finset (Fin 12) := Finset.univ.filter (fun e : Fin 12 ↦
        ∃ a ∈ ({u, v} : Finset (Fin 4)), ∃ b ∉ ({u, v} : Finset (Fin 4)),
          fig3G4Ends e = s(a, b))
      have hsub : (S : Set (Fin 12)) ⊆ edgeCut fig3G4.graph ({u, v} : Set (Fin 4)) := by
        intro e he
        simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with ⟨a, ha, b, hb, hend⟩
        exact mem_edgeCut_iff.mpr ⟨a, ha, b, hb, (Multigraph.isLink_iff _).mpr hend⟩
      have hScard : 8 ≤ S.card := by
        fin_cases u <;> fin_cases v
        all_goals first | exact (huv rfl).elim | decide
      exact hScard.trans ((Set.ncard_coe_finset S) ▸ Set.ncard_le_ncard hsub (Set.toFinite _))
    exact h2cut (L 2) (L 3) (L.injective.ne (by decide))

/-- Edge incidence function of intermediate graph `G_{3,1}` (6 vertices, 14 edges). -/
private def fig3G3_1Ends (e : Fin 14) : Sym2 (Fin 6) :=
  match e.1 with
  | 0 => s(0, 1) | 1 => s(0, 1) | 2 => s(0, 1)
  | 3 => s(0, 2) | 4 => s(0, 2) | 5 => s(0, 2)
  | 6 => s(0, 3) | 7 => s(0, 3) | 8 => s(0, 3)
  | 9 => s(1, 2)
  | 10 => s(4, 2) | 11 => s(4, 3)
  | 12 => s(5, 3) | _ => s(5, 1)

private lemma fig3G3_1_loopless : (⟨fig3G3_1Ends⟩ : Multigraph (Fin 6) (Fin 14)).IsLoopless := by
  rw [Multigraph.isLoopless_iff]; intro e; fin_cases e <;> decide

private abbrev fig3G3_1 : FinMultigraph := ⟨6, 14, ⟨fig3G3_1Ends⟩, fig3G3_1_loopless⟩

/-- Edge incidence function of intermediate graph `G_{3,2}` (5 vertices, 13 edges). -/
private def fig3G3_2Ends (e : Fin 13) : Sym2 (Fin 5) :=
  match e.1 with
  | 0 => s(0, 1) | 1 => s(0, 1) | 2 => s(0, 1)
  | 3 => s(0, 2) | 4 => s(0, 2) | 5 => s(0, 2)
  | 6 => s(0, 3) | 7 => s(0, 3) | 8 => s(0, 3)
  | 9 => s(1, 2) | 10 => s(2, 3)
  | 11 => s(4, 3) | _ => s(4, 1)

private lemma fig3G3_2_loopless : (⟨fig3G3_2Ends⟩ : Multigraph (Fin 5) (Fin 13)).IsLoopless := by
  rw [Multigraph.isLoopless_iff]; intro e; fin_cases e <;> decide

private abbrev fig3G3_2 : FinMultigraph := ⟨5, 13, ⟨fig3G3_2Ends⟩, fig3G3_2_loopless⟩

/-- Helper: vertex bijection `{x : Fin (n + 1) // x ≠ v} ≃ Fin n` via order-preserving shift. -/
private def eraseFinEquiv {n : ℕ} (v : Fin (n + 1)) : {x : Fin (n + 1) // x ≠ v} ≃ Fin n where
  toFun x := ⟨if x.1.1 < v.1 then x.1.1 else x.1.1 - 1, by
    have hne : x.1.1 ≠ v.1 := fun h ↦ x.2 (Fin.ext h)
    split_ifs <;> omega⟩
  invFun y := ⟨⟨if y.1 < v.1 then y.1 else y.1 + 1, by split_ifs <;> omega⟩, by
    intro h; have hv := congrArg Fin.val h; dsimp only at hv; split_ifs at hv <;> omega⟩
  left_inv x := by
    apply Subtype.ext; apply Fin.ext
    have hne : x.1.1 ≠ v.1 := fun h ↦ x.2 (Fin.ext h)
    dsimp only; split_ifs <;> omega
  right_inv y := by
    apply Fin.ext; dsimp only; split_ifs <;> omega

/-- Helper: edge bijection `{e : Fin (m + 2) // e ≠ k ∧ e ≠ k + 1} ≃ {e : Fin (m + 1) // e ≠ k}`
for consecutive removed edges `k, k + 1` replaced by `k`. -/
private def dissolveEdgeEquiv {m : ℕ} (k : ℕ) (hk : k + 1 < m + 2) :
    {e : Fin (m + 2) // e ≠ ⟨k, by omega⟩ ∧ e ≠ ⟨k + 1, hk⟩} ≃
      {e : Fin (m + 1) // e ≠ ⟨k, by omega⟩} where
  toFun e := ⟨⟨if e.1.1 < k then e.1.1 else e.1.1 - 1, by
    have h1 : e.1.1 ≠ k := fun h ↦ e.2.1 (Fin.ext h)
    have h2 : e.1.1 ≠ k + 1 := fun h ↦ e.2.2 (Fin.ext h)
    split_ifs <;> omega⟩, by
    intro h; have hv := congrArg Fin.val h
    have h1 : e.1.1 ≠ k := fun h ↦ e.2.1 (Fin.ext h)
    have h2 : e.1.1 ≠ k + 1 := fun h ↦ e.2.2 (Fin.ext h)
    dsimp only at hv; split_ifs at hv <;> omega⟩
  invFun e := ⟨⟨if e.1.1 < k then e.1.1 else e.1.1 + 1, by
    have h : e.1.1 ≠ k := fun h ↦ e.2 (Fin.ext h)
    split_ifs <;> omega⟩,
    ⟨fun he ↦ by
      have h : e.1.1 ≠ k := fun h' ↦ e.2 (Fin.ext h')
      have hv := congrArg Fin.val he; dsimp only at hv; split_ifs at hv <;> omega,
     fun he ↦ by
      have h : e.1.1 ≠ k := fun h' ↦ e.2 (Fin.ext h')
      have hv := congrArg Fin.val he; dsimp only at hv; split_ifs at hv <;> omega⟩⟩
  left_inv e := by
    apply Subtype.ext; apply Fin.ext
    have h1 : e.1.1 ≠ k := fun h ↦ e.2.1 (Fin.ext h)
    have h2 : e.1.1 ≠ k + 1 := fun h ↦ e.2.2 (Fin.ext h)
    dsimp only; split_ifs <;> omega
  right_inv e := by
    apply Subtype.ext; apply Fin.ext
    have h : e.1.1 ≠ k := fun h ↦ e.2 (Fin.ext h)
    dsimp only; split_ifs <;> omega

/-- `G_4 ≤_tp G_3` (dissolving the three degree-2 cycle vertices `4, 5, 6`). -/
theorem isTopMinor_fig3G4_fig3G3 : IsTopMinor fig3G4 fig3G3 := by
  have h1 : DissolveStep fig3G3 fig3G3_1 := by
    refine dissolveStep_iff.mpr ⟨4, 1, 2, 9, 10,
      (Multigraph.isLink_iff _).mpr (by decide), (Multigraph.isLink_iff _).mpr (by decide),
      by decide, by decide, ?_, ?_, 9, eraseFinEquiv 4, dissolveEdgeEquiv 9 (by omega),
      (Multigraph.isLink_iff _).mpr (by decide), ?_⟩
    · rw [vdeg_eq]
      have hset : fig3G3.graph.toSimpleGraph.neighborSet 4 = {1, 2} := by
        ext v; simp only [SimpleGraph.mem_neighborSet, Multigraph.toSimpleGraph_adj,
          Multigraph.adj_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
        have hv : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 ∨ v = 6 := by fin_cases v <;> simp
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact iff_of_false (fun ⟨_, e,
          he⟩ ↦ by fin_cases e <;> exact absurd he (by decide)) (by decide)
        · exact iff_of_true ⟨by decide, 9, by decide⟩ (by simp)
        · exact iff_of_true ⟨by decide, 10, by decide⟩ (by simp)
        · exact iff_of_false (fun ⟨_, e,
          he⟩ ↦ by fin_cases e <;> exact absurd he (by decide)) (by decide)
        · exact iff_of_false (fun ⟨h, _⟩ ↦ h rfl) (by decide)
        · exact iff_of_false (fun ⟨_, e,
          he⟩ ↦ by fin_cases e <;> exact absurd he (by decide)) (by decide)
        · exact iff_of_false (fun ⟨_, e,
          he⟩ ↦ by fin_cases e <;> exact absurd he (by decide)) (by decide)
      rw [hset, Set.ncard_pair (by decide)]
    · rw [edeg_eq]
      have hset : {e : Fin 15 | fig3G3.graph.Inc e 4} = {9, 10} := by
        ext e; simp only [Set.mem_ofPred_eq, Multigraph.inc_iff, Set.mem_insert_iff,
          Set.mem_singleton_iff]; fin_cases e <;> decide
      rw [hset, Set.ncard_pair (by decide)]
    · intro ⟨e, h1, h2⟩ hne
      have h1' : e.1 ≠ 9 := fun h ↦ h1 (Fin.ext h)
      have h2' : e.1 ≠ 10 := fun h ↦ h2 (Fin.ext h)
      fin_cases e <;> first | exact absurd rfl h1' | exact absurd rfl h2' | rfl
  have h2 : DissolveStep fig3G3_1 fig3G3_2 := by
    refine dissolveStep_iff.mpr ⟨4, 2, 3, 10, 11,
      (Multigraph.isLink_iff _).mpr (by decide), (Multigraph.isLink_iff _).mpr (by decide),
      by decide, by decide, ?_, ?_, 10, eraseFinEquiv 4, dissolveEdgeEquiv 10 (by omega),
      (Multigraph.isLink_iff _).mpr (by decide), ?_⟩
    · rw [vdeg_eq]
      have hset : fig3G3_1.graph.toSimpleGraph.neighborSet 4 = {2, 3} := by
        ext v; simp only [SimpleGraph.mem_neighborSet, Multigraph.toSimpleGraph_adj,
          Multigraph.adj_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
        have hv : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 := by fin_cases v <;> simp
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
        · exact iff_of_false (fun ⟨_, e,
          he⟩ ↦ by fin_cases e <;> exact absurd he (by decide)) (by decide)
        · exact iff_of_false (fun ⟨_, e,
          he⟩ ↦ by fin_cases e <;> exact absurd he (by decide)) (by decide)
        · exact iff_of_true ⟨by decide, 10, by decide⟩ (by simp)
        · exact iff_of_true ⟨by decide, 11, by decide⟩ (by simp)
        · exact iff_of_false (fun ⟨h, _⟩ ↦ h rfl) (by decide)
        · exact iff_of_false (fun ⟨_, e,
          he⟩ ↦ by fin_cases e <;> exact absurd he (by decide)) (by decide)
      rw [hset, Set.ncard_pair (by decide)]
    · rw [edeg_eq]
      have hset : {e : Fin 14 | fig3G3_1.graph.Inc e 4} = {10, 11} := by
        ext e; simp only [Set.mem_ofPred_eq, Multigraph.inc_iff, Set.mem_insert_iff,
          Set.mem_singleton_iff]; fin_cases e <;> decide
      rw [hset, Set.ncard_pair (by decide)]
    · intro ⟨e, h1, h2⟩ hne
      have h1' : e.1 ≠ 10 := fun h ↦ h1 (Fin.ext h)
      have h2' : e.1 ≠ 11 := fun h ↦ h2 (Fin.ext h)
      fin_cases e <;> first | exact absurd rfl h1' | exact absurd rfl h2' | rfl
  have h3 : DissolveStep fig3G3_2 fig3G4 := by
    refine dissolveStep_iff.mpr ⟨4, 3, 1, 11, 12,
      (Multigraph.isLink_iff _).mpr (by decide), (Multigraph.isLink_iff _).mpr (by decide),
      by decide, by decide, ?_, ?_, 11, eraseFinEquiv 4, dissolveEdgeEquiv 11 (by omega),
      (Multigraph.isLink_iff _).mpr (by decide), ?_⟩
    · rw [vdeg_eq]
      have hset : fig3G3_2.graph.toSimpleGraph.neighborSet 4 = {3, 1} := by
        ext v; simp only [SimpleGraph.mem_neighborSet, Multigraph.toSimpleGraph_adj,
          Multigraph.adj_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
        have hv : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 := by fin_cases v <;> simp
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact iff_of_false (fun ⟨_, e,
          he⟩ ↦ by fin_cases e <;> exact absurd he (by decide)) (by decide)
        · exact iff_of_true ⟨by decide, 12, by decide⟩ (by simp)
        · exact iff_of_false (fun ⟨_, e,
          he⟩ ↦ by fin_cases e <;> exact absurd he (by decide)) (by decide)
        · exact iff_of_true ⟨by decide, 11, by decide⟩ (by simp)
        · exact iff_of_false (fun ⟨h, _⟩ ↦ h rfl) (by decide)
      rw [hset, Set.ncard_pair (by decide)]
    · rw [edeg_eq]
      have hset : {e : Fin 13 | fig3G3_2.graph.Inc e 4} = {11, 12} := by
        ext e; simp only [Set.mem_ofPred_eq, Multigraph.inc_iff, Set.mem_insert_iff,
          Set.mem_singleton_iff]; fin_cases e <;> decide
      rw [hset, Set.ncard_pair (by decide)]
    · intro ⟨e, h1, h2⟩ hne
      have h1' : e.1 ≠ 11 := fun h ↦ h1 (Fin.ext h)
      have h2' : e.1 ≠ 12 := fun h ↦ h2 (Fin.ext h)
      fin_cases e <;> first | exact absurd rfl h1' | exact absurd rfl h2' | rfl
  exact IsTopMinor.trans (IsTopMinor.of_dissolve h3)
    (IsTopMinor.trans (IsTopMinor.of_dissolve h2) (IsTopMinor.of_dissolve h1))

/-- Edge-treewidth is NOT closed under topological minors (Figure 3: `G_4 ≤_tp G_3` yet
`etw(G_3) = 6 < 8 = etw(G_4)`). -/
theorem not_closed_under_topMinor :
    ¬ (∀ H G : FinMultigraph, IsTopMinor H G → etw H.graph ≤ etw G.graph) := by
  intro h
  have := h fig3G4 fig3G3 isTopMinor_fig3G4_fig3G3
  rw [etw_fig3G4, etw_fig3G3] at this
  omega

end TopMinorCounterexample

end Papers.arxiv_2112_07524
