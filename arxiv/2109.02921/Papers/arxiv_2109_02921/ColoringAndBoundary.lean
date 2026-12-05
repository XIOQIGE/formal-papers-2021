/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Lukoťka, "Circular flow number of
   Goldberg snarks", arXiv:2109.02921, https://arxiv.org/abs/2109.02921, DOI:
   https://doi.org/10.1016/j.disc.2023.113792. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2109_02921.Boundaries

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Colouring Obstructions, Configurations 1–4, and `Claim 9`

This module formalizes:

* **`Claim 4`** (`goldberg.tex:212-214`): no monochromatic path of three degree-3
  vertices when `φ(b) < 4.5`.
* **`Claim 5`** (`goldberg.tex:215-217`): no seven-vertex tree on degree-3 vertices
  containing at most one vertex of one colour when `φ(b) < 4.5`.
* **`Claim 6`** (`goldberg.tex:218-220`): no two 5-cycles intersecting in three
  vertices on degree-3 vertices containing at most two vertices of one colour when `φ(b) < 4.5`.
* **`Claim 7`** (`goldberg.tex:222-236`, `Figure 2`, `goldberg1..4.mps`): every block
  colouring matches one of Configurations 1–4 up to colour switching and block reversal, with
  `conf4 = conf2.twist.rev`.
* **`Claim 9`** (`goldberg.tex:253-256`): repeated `Lemma 6` perturbations
  preserve `φ(S', b) = φ(b)` and `4k + 9 ≤ ∂(S')`, so neither `H[S']` nor `H[V \ S']` admits
  a proper component with edge cut smaller than `4k + 9`.
-/

public section

namespace Papers.arxiv_2109_02921

open Finset Set Graph
open scoped Graph Sym2

/-! ### `Claim 4`, `Claim 5`, and `Claim 6` -/

section ColoringObstructions

private theorem ncard_edgeCut_add_two_mul_induce_eq_three_mul {α β : Type*} {G : Graph α β}
    [Finite E(G)] {X : Finset α} (hXV : (X : Set α) ⊆ V(G))
    (hdeg : ∀ v ∈ X, G.degree v = 3) :
    2 * E(G.induce (X : Set α)).ncard + (G.edgeCut (X : Set α)).ncard = 3 * X.card := by
  have hsum := G.sum_degree_eq_two_mul_ncard_induce_add_ncard_edgeCut hXV
  have h3 : ∑ x ∈ X, G.degree x = 3 * X.card := by
    rw [Finset.sum_congr rfl fun v hv ↦ hdeg v hv, Finset.sum_const, smul_eq_mul, mul_comm]
  omega

private theorem edgeCut_nonempty_of_abs_vertexSum_pos {α β : Type*} {G : Graph α β}
    [Finite V(G)] [Finite E(G)] {b : α → ℤ} (hb : G.IsOrientableBalancedValuation b)
    {X : Set α} (hne : G.vertexSum b X ≠ 0) : (G.edgeCut X).Nonempty := by
  by_contra h
  rw [Set.not_nonempty_iff_eq_empty] at h
  exact hne (hb.isBalancedValuation.vertexSum_eq_zero_of_edgeCut_empty h)

private theorem cut_bound_contra_of_phi_lt_nine_halves {α β : Type*} {G : Graph α β}
    [Finite V(G)] [Finite E(G)] {b : α → ℤ} (hb : G.IsOrientableBalancedValuation b)
    (hval : G.valuationFlowNumber b < 9 / 2) {X : Set α} (hX_cut : (G.edgeCut X).Nonempty)
    (hfive : 5 * ((G.edgeCut X).ncard : ℤ) ≤ 9 * |G.vertexSum b X|) : False := by
  have hpos_den : 0 < ((G.edgeCut X).ncard : ℤ) - G.vertexSum b X :=
    Int.sub_pos.mpr (hb.vertexSum_lt_ncard_edgeCut X hX_cut)
  have hpos_neg_den : 0 < ((G.edgeCut X).ncard : ℤ) + G.vertexSum b X := by
    have hlt := hb.neg.vertexSum_lt_ncard_edgeCut X hX_cut
    rw [Graph.vertexSum_neg] at hlt
    omega
  have hphi_le : G.phiCut b X < 9 / 2 := (G.phiCut_le_valuationFlowNumber b hX_cut).trans_lt hval
  have hphi_neg_le : G.phiCut (-b) X < 9 / 2 := by
    have hle := G.phiCut_le_valuationFlowNumber (-b) hX_cut
    rw [valuationFlowNumber_neg_eq hb.isBalancedValuation] at hle
    exact hle.trans_lt hval
  rcases le_or_gt 0 (G.vertexSum b X) with hnonneg | hneg
  · rw [abs_of_nonneg hnonneg] at hfive
    have hsR : (0 : ℝ) < ((G.edgeCut X).ncard : ℝ) - (G.vertexSum b X : ℝ) := by
      exact_mod_cast hpos_den
    rw [Graph.phiCut_def] at hphi_le
    have h1 : (((G.edgeCut X).ncard : ℝ) + (G.vertexSum b X : ℝ)) /
        (((G.edgeCut X).ncard : ℝ) - (G.vertexSum b X : ℝ)) < 7 / 2 := by linarith
    rw [div_lt_iff₀ hsR] at h1
    have hfiveR : (5 : ℝ) * ((G.edgeCut X).ncard : ℝ) ≤ 9 * (G.vertexSum b X : ℝ) := by
      exact_mod_cast hfive
    linarith
  · rw [abs_of_neg hneg] at hfive
    have hsR : (0 : ℝ) < ((G.edgeCut X).ncard : ℝ) + (G.vertexSum b X : ℝ) := by
      exact_mod_cast hpos_neg_den
    rw [Graph.phiCut_def, Graph.vertexSum_neg] at hphi_neg_le
    simp only [Int.cast_neg, sub_neg_eq_add] at hphi_neg_le
    have h1 : (((G.edgeCut X).ncard : ℝ) + -(G.vertexSum b X : ℝ)) /
        (((G.edgeCut X).ncard : ℝ) + (G.vertexSum b X : ℝ)) < 7 / 2 := by linarith
    rw [div_lt_iff₀ hsR] at h1
    have hfiveR : (5 : ℝ) * ((G.edgeCut X).ncard : ℝ) ≤ 9 * -(G.vertexSum b X : ℝ) := by
      exact_mod_cast hfive
    linarith

private theorem vertexSum_of_finset_values {α β : Type*} {G : Graph α β} [Finite V(G)]
    (b : α → ℤ) {X : Finset α} (hXV : (X : Set α) ⊆ V(G)) :
    G.vertexSum b (X : Set α) = ∑ v ∈ X, b v := by
  classical
  let _ := Fintype.ofFinite V(G)
  rw [Graph.vertexSum_def]
  refine Finset.sum_bij (fun v _ ↦ v.1)
    (fun v hv ↦ by simpa using hv)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun v hv ↦ ⟨⟨v, hXV hv⟩, by simpa using hv, rfl⟩)
    fun _ _ ↦ rfl

/-- **`Claim 4` (3-vertex set form, `goldberg.tex:212-214`)**: three degree-3 vertices
inducing at least 2 edges cannot all have the same colour (`+1` or `-1`) when `φ(b) < 4.5`. -/
theorem not_all_same_color_of_three_set {α β : Type*} {G : Graph α β}
    [Finite V(G)] [Finite E(G)] {b : α → ℤ} (hb : G.IsOrientableBalancedValuation b)
    (hval : G.valuationFlowNumber b < 9 / 2) {X : Finset α} (hXV : (X : Set α) ⊆ V(G))
    (hcard : X.card = 3) (hdeg : ∀ v ∈ X, G.degree v = 3)
    (hedges : 2 ≤ E(G.induce (X : Set α)).ncard) :
    ¬ (∀ v ∈ X, b v = 1) ∧ ¬ (∀ v ∈ X, b v = -1) := by
  have hrel := ncard_edgeCut_add_two_mul_induce_eq_three_mul hXV hdeg
  rw [hcard] at hrel
  have hcut_le : (G.edgeCut (X : Set α)).ncard ≤ 5 := by omega
  have hgo : ∀ c : ℤ, c = 1 ∨ c = -1 → (∀ v ∈ X, b v = c) → False := by
    intro c hc hsame
    have hsum : G.vertexSum b (X : Set α) = 3 * c := by
      rw [vertexSum_of_finset_values b hXV, Finset.sum_congr rfl hsame, Finset.sum_const,
        hcard, nsmul_eq_mul]
      norm_num
    have hne : G.vertexSum b (X : Set α) ≠ 0 := by rcases hc with rfl | rfl <;> omega
    have hcut_ne := edgeCut_nonempty_of_abs_vertexSum_pos hb hne
    have habs : 3 ≤ |G.vertexSum b (X : Set α)| := by
      rw [hsum]; rcases hc with rfl | rfl <;> decide
    exact cut_bound_contra_of_phi_lt_nine_halves hb hval hcut_ne (by omega)
  exact ⟨fun h ↦ hgo 1 (.inl rfl) h, fun h ↦ hgo (-1) (.inr rfl) h⟩

/-- **`Claim 4` (walk form, `goldberg.tex:212-214`)**: a 3-vertex path (`IsPath` of
length `2`) on degree-3 vertices cannot be monochromatic when `φ(b) < 4.5`. -/
theorem not_mono_walk_length_two_of_lt_nine_halves {α β : Type*} {G : Graph α β}
    [Finite V(G)] [Finite E(G)] {b : α → ℤ} (hb : G.IsOrientableBalancedValuation b)
    (hval : G.valuationFlowNumber b < 9 / 2) {u w : α} (p : G.Walk u w)
    (hp : p.IsPath) (hlen : p.length = 2)
    (hdeg : ∀ v ∈ p.support, G.degree v = 3) :
    ¬ (∀ v ∈ p.support, b v = 1) ∧ ¬ (∀ v ∈ p.support, b v = -1) := by
  classical
  cases p with
  | nil => simp at hlen
  | cons e₁ h₁ p₁ =>
    cases p₁ with
    | nil => simp at hlen
    | cons e₂ h₂ p₂ =>
      cases p₂ with
      | cons _ _ _ => simp at hlen
      | nil =>
        rename_i v
        have hnodup := (Graph.Walk.isPath_def _).mp hp
        simp only [Graph.Walk.support_cons, Graph.Walk.support_nil, List.nodup_cons,
          List.mem_cons, List.not_mem_nil, or_false, not_or] at hnodup
        have huv : u ≠ v := hnodup.1.1
        have huw : u ≠ w := hnodup.1.2
        have hvw : v ≠ w := hnodup.2.1
        let X : Finset α := {u, v, w}
        have hcard : X.card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [huv, huw]),
            Finset.card_insert_of_notMem (by simp [hvw]), Finset.card_singleton]
        have hmem_sup : ∀ x, x ∈ X ↔ x = u ∨ x = v ∨ x = w := fun x ↦ by
          simp [X]
        have hXV : (X : Set α) ⊆ V(G) := fun x hx ↦ by
          rcases (hmem_sup x).mp hx with rfl | rfl | rfl
          exacts [h₁.left_mem, h₁.right_mem, h₂.right_mem]
        have he12 : e₁ ≠ e₂ := fun heq ↦ by
          subst heq
          rcases h₁.left_eq_or_eq h₂ with rfl | rfl
          · exact huv rfl
          · exact huw rfl
        have he1_ind : e₁ ∈ E(G.induce (X : Set α)) := by
          rw [Graph.edgeSet_induce]
          exact ⟨u, v, h₁, by simp [X], by simp [X]⟩
        have he2_ind : e₂ ∈ E(G.induce (X : Set α)) := by
          rw [Graph.edgeSet_induce]
          exact ⟨v, w, h₂, by simp [X], by simp [X]⟩
        have hedges : 2 ≤ E(G.induce (X : Set α)).ncard := by
          have hsub : ({e₁, e₂} : Set β) ⊆ E(G.induce (X : Set α)) := by
            intro e he
            rcases he with rfl | rfl <;> assumption
          have hnc : ({e₁, e₂} : Set β).ncard = 2 := by
            rw [Set.ncard_insert_of_notMem (by simp [he12]), Set.ncard_singleton]
          calc 2 = ({e₁, e₂} : Set β).ncard := hnc.symm
            _ ≤ E(G.induce (X : Set α)).ncard :=
              Set.ncard_le_ncard hsub ((Set.toFinite E(G)).subset fun e he ↦ by
                rw [Graph.edgeSet_induce] at he; exact he.choose_spec.choose_spec.1.edge_mem)
        have hdeg' : ∀ x ∈ X, G.degree x = 3 := fun x hx ↦ by
          apply hdeg x
          simpa [Graph.Walk.support_cons, Graph.Walk.support_nil, or_assoc] using
            (hmem_sup x).mp hx
        have hres := not_all_same_color_of_three_set hb hval hXV hcard hdeg' hedges
        have ha : (∀ x ∈ X, b x = 1) ↔
            ∀ x ∈ (Graph.Walk.cons e₁ h₁ (.cons e₂ h₂ .nil)).support, b x = 1 :=
          ⟨fun h x hx ↦ h x ((hmem_sup x).mpr (by
            simpa [Graph.Walk.support_cons, Graph.Walk.support_nil, or_assoc] using hx)),
           fun h x hx ↦ h x (by
            simpa [Graph.Walk.support_cons, Graph.Walk.support_nil, or_assoc] using
              (hmem_sup x).mp hx)⟩
        have hb' : (∀ x ∈ X, b x = -1) ↔
            ∀ x ∈ (Graph.Walk.cons e₁ h₁ (.cons e₂ h₂ .nil)).support, b x = -1 :=
          ⟨fun h x hx ↦ h x ((hmem_sup x).mpr (by
            simpa [Graph.Walk.support_cons, Graph.Walk.support_nil, or_assoc] using hx)),
           fun h x hx ↦ h x (by
            simpa [Graph.Walk.support_cons, Graph.Walk.support_nil, or_assoc] using
              (hmem_sup x).mp hx)⟩
        exact ⟨fun h ↦ hres.1 (ha.mpr h), fun h ↦ hres.2 (hb'.mpr h)⟩

/-- Direct 3-path specialization of `Claim 4` on `H_{2k+1}`. -/
theorem not_mono_three_path_of_lt {k : ℕ} {b : ReducedVertex k → ℤ}
    (hb : (reducedGoldbergGraph k).IsOrientableBalancedValuation b)
    (hval : (reducedGoldbergGraph k).valuationFlowNumber b < 9 / 2)
    {x y z : ReducedVertex k} (hxy_ne : x ≠ y) (hyz_ne : y ≠ z) (hxz_ne : x ≠ z)
    (hx : x ≠ .center) (hy : y ≠ .center) (hz : z ≠ .center)
    (hxy : (reducedGoldbergGraph k).Adj x y) (hyz : (reducedGoldbergGraph k).Adj y z)
    (hc1 : b x = b y) (hc2 : b y = b z) : False := by
  obtain ⟨e₁, he₁⟩ := hxy
  obtain ⟨e₂, he₂⟩ := hyz
  let p : (reducedGoldbergGraph k).Walk x z := .cons e₁ he₁ (.cons e₂ he₂ .nil)
  have hp : p.IsPath := by
    rw [Graph.Walk.isPath_def]
    simp [p, hxy_ne, hyz_ne, hxz_ne]
  have hlen : p.length = 2 := by
    simp [p]
  have hdeg : ∀ v ∈ p.support, (reducedGoldbergGraph k).degree v = 3 := by
    intro v hv
    simp only [p, Graph.Walk.support_cons, Graph.Walk.support_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hv
    have hv_ne : v ≠ .center := by
      rcases hv with rfl | rfl | rfl <;> assumption
    cases v with
    | block s i => exact degree_reducedGoldbergGraph_block k s i
    | center => exact absurd rfl hv_ne
  have hres := not_mono_walk_length_two_of_lt_nine_halves hb hval p hp hlen hdeg
  have hbx : b x = 1 ∨ b x = -1 := by
    cases hx' : x with
    | center => exact absurd hx' hx
    | block s i =>
      exact valuation_eq_one_or_neg_one_of_degree_three hb (by simp)
        (degree_reducedGoldbergGraph_block k s i)
  have hall : ∀ c : ℤ, b x = c → ∀ v ∈ p.support, b v = c := by
    intro c hbc v hv
    simp only [p, Graph.Walk.support_cons, Graph.Walk.support_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl
    · exact hbc
    · exact hc1.symm.trans hbc
    · exact (hc1.trans hc2).symm.trans hbc
  rcases hbx with h1 | hm1
  · exact hres.1 (hall 1 h1)
  · exact hres.2 (hall (-1) hm1)

private theorem vertexSum_abs_ge_of_minority_le {α β : Type*} {G : Graph α β} [Finite V(G)]
    {b : α → ℤ} {X : Finset α} (hXV : (X : Set α) ⊆ V(G))
    (hpm : ∀ v ∈ X, b v = 1 ∨ b v = -1) (m : ℕ)
    (hmin : (X.filter fun v ↦ b v = -1).card ≤ m ∨
      (X.filter fun v ↦ b v = 1).card ≤ m) :
    ((X.card : ℤ) - 2 * m) ≤ |G.vertexSum b (X : Set α)| := by
  classical
  have hsplit : X = (X.filter fun v ↦ b v = 1) ∪ (X.filter fun v ↦ b v = -1) := by
    ext v
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hv
      rcases hpm v hv with h | h
      · exact .inl ⟨hv, h⟩
      · exact .inr ⟨hv, h⟩
    · rintro (⟨hv, _⟩ | ⟨hv, _⟩) <;> exact hv
  have hdisj : Disjoint (X.filter fun v ↦ b v = 1) (X.filter fun v ↦ b v = -1) := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    simp only [Finset.mem_filter] at hv1 hv2
    omega
  have hcard_add : X.card = (X.filter fun v ↦ b v = 1).card +
      (X.filter fun v ↦ b v = -1).card := by
    conv_lhs => rw [hsplit]
    exact Finset.card_union_of_disjoint hdisj
  have hsum : G.vertexSum b (X : Set α) =
      ((X.filter fun v ↦ b v = 1).card : ℤ) -
        ((X.filter fun v ↦ b v = -1).card : ℤ) := by
    rw [vertexSum_of_finset_values b hXV]
    conv_lhs => rw [hsplit]
    rw [Finset.sum_union hdisj]
    have h1 : ∑ v ∈ X.filter (fun v ↦ b v = 1), b v =
        ((X.filter fun v ↦ b v = 1).card : ℤ) := by
      rw [Finset.sum_congr rfl fun v hv ↦ (Finset.mem_filter.mp hv).2,
        Finset.sum_const, nsmul_eq_mul, mul_one]
    have h2 : ∑ v ∈ X.filter (fun v ↦ b v = -1), b v =
        -((X.filter fun v ↦ b v = -1).card : ℤ) := by
      rw [Finset.sum_congr rfl fun v hv ↦ (Finset.mem_filter.mp hv).2,
        Finset.sum_const, nsmul_eq_mul]
      ring
    rw [h1, h2, sub_eq_add_neg]
  have habs_le : G.vertexSum b (X : Set α) ≤ |G.vertexSum b (X : Set α)| := le_abs_self _
  have hneg_le : -G.vertexSum b (X : Set α) ≤ |G.vertexSum b (X : Set α)| := neg_le_abs _
  rcases hmin with h | h <;> omega

/-- **`Claim 5` (7-vertex, ≥6-edge form, `goldberg.tex:215-217`)**: seven degree-3
vertices inducing at least 6 edges cannot have at most one vertex of one colour when `φ(b) < 4.5`.
-/
theorem not_le_one_color_of_seven_set {α β : Type*} {G : Graph α β}
    [Finite V(G)] [Finite E(G)] {b : α → ℤ} (hb : G.IsOrientableBalancedValuation b)
    (hval : G.valuationFlowNumber b < 9 / 2) {X : Finset α} (hXV : (X : Set α) ⊆ V(G))
    (hcard : X.card = 7) (hdeg : ∀ v ∈ X, G.degree v = 3)
    (hedges : 6 ≤ E(G.induce (X : Set α)).ncard) :
    ¬ ((X.filter fun v ↦ b v = -1).card ≤ 1) ∧
      ¬ ((X.filter fun v ↦ b v = 1).card ≤ 1) := by
  have hrel := ncard_edgeCut_add_two_mul_induce_eq_three_mul hXV hdeg
  rw [hcard] at hrel
  have hcut_le : (G.edgeCut (X : Set α)).ncard ≤ 9 := by omega
  have hpm : ∀ v ∈ X, b v = 1 ∨ b v = -1 := fun v hv ↦
    valuation_eq_one_or_neg_one_of_degree_three hb (hXV hv) (hdeg v hv)
  have hgo : ((X.filter fun v ↦ b v = -1).card ≤ 1 ∨
      (X.filter fun v ↦ b v = 1).card ≤ 1) → False := by
    intro hmin
    have hge := vertexSum_abs_ge_of_minority_le hXV hpm 1 hmin
    rw [hcard] at hge
    norm_num at hge
    have hne : G.vertexSum b (X : Set α) ≠ 0 := fun h0 ↦ by
      rw [h0, abs_zero] at hge
      omega
    have hcut_ne := edgeCut_nonempty_of_abs_vertexSum_pos hb hne
    exact cut_bound_contra_of_phi_lt_nine_halves hb hval hcut_ne (by omega)
  exact ⟨fun h ↦ hgo (.inl h), fun h ↦ hgo (.inr h)⟩

/-- **`Claim 5` (literal `IsTree` form, `goldberg.tex:215-217`)**: no 7-vertex tree on
degree-3 vertices contains at most one vertex of one colour when `φ(b) < 4.5`. -/
theorem not_le_one_color_of_isTree_seven_of_lt_nine_halves {α β : Type*} {G : Graph α β}
    [Finite V(G)] [Finite E(G)] {b : α → ℤ} (hb : G.IsOrientableBalancedValuation b)
    (hval : G.valuationFlowNumber b < 9 / 2) {X : Finset α} (hXV : (X : Set α) ⊆ V(G))
    (hcard : X.card = 7) (hdeg : ∀ v ∈ X, G.degree v = 3)
    (htree : (G.induce (X : Set α)).IsTree) :
    ¬ ((X.filter fun v ↦ b v = -1).card ≤ 1) ∧
      ¬ ((X.filter fun v ↦ b v = 1).card ≤ 1) := by
  have _ : Finite V(G.induce (X : Set α)) := by
    rw [Graph.vertexSet_induce]; exact X.finite_toSet
  have _ : Finite E(G.induce (X : Set α)) :=
    (Set.toFinite E(G)).subset fun e he ↦ by
      rw [Graph.edgeSet_induce] at he; exact he.choose_spec.choose_spec.1.edge_mem
  have hrel := (Graph.isTree_iff_connected_and_ncard_vertexSet_eq.mp htree).2
  rw [Graph.vertexSet_induce, Set.ncard_coe_finset, hcard] at hrel
  exact not_le_one_color_of_seven_set hb hval hXV hcard hdeg (by omega)

/-- **`Claim 6` (7-vertex, ≥8-edge form, `goldberg.tex:218-220`)**: seven degree-3
vertices inducing at least 8 edges cannot have at most two vertices of one colour when `φ(b) < 4.5`.
-/
theorem not_le_two_color_of_seven_eight_edges {α β : Type*} {G : Graph α β}
    [Finite V(G)] [Finite E(G)] {b : α → ℤ} (hb : G.IsOrientableBalancedValuation b)
    (hval : G.valuationFlowNumber b < 9 / 2) {X : Finset α} (hXV : (X : Set α) ⊆ V(G))
    (hcard : X.card = 7) (hdeg : ∀ v ∈ X, G.degree v = 3)
    (hedges : 8 ≤ E(G.induce (X : Set α)).ncard) :
    ¬ ((X.filter fun v ↦ b v = -1).card ≤ 2) ∧
      ¬ ((X.filter fun v ↦ b v = 1).card ≤ 2) := by
  have hrel := ncard_edgeCut_add_two_mul_induce_eq_three_mul hXV hdeg
  rw [hcard] at hrel
  have hcut_le : (G.edgeCut (X : Set α)).ncard ≤ 5 := by omega
  have hpm : ∀ v ∈ X, b v = 1 ∨ b v = -1 := fun v hv ↦
    valuation_eq_one_or_neg_one_of_degree_three hb (hXV hv) (hdeg v hv)
  have hgo : ((X.filter fun v ↦ b v = -1).card ≤ 2 ∨
      (X.filter fun v ↦ b v = 1).card ≤ 2) → False := by
    intro hmin
    have hge := vertexSum_abs_ge_of_minority_le hXV hpm 2 hmin
    rw [hcard] at hge
    norm_num at hge
    have hne : G.vertexSum b (X : Set α) ≠ 0 := fun h0 ↦ by
      rw [h0, abs_zero] at hge
      omega
    have hcut_ne := edgeCut_nonempty_of_abs_vertexSum_pos hb hne
    exact cut_bound_contra_of_phi_lt_nine_halves hb hval hcut_ne (by omega)
  exact ⟨fun h ↦ hgo (.inl h), fun h ↦ hgo (.inr h)⟩

private theorem fin5_three_edges_cover_four :
    ∀ S : Finset (Fin 5), S.card = 3 →
      4 ≤ (S.biUnion fun i ↦ ({i, i + 1} : Finset (Fin 5))).card := by
  decide

private theorem five_cycle_decomp {α β : Type*} {G : Graph α β} {u : α}
    (C : G.Walk u u) (hc : C.IsCycle) (hlen : C.length = 5) :
    ∃ (u₁ u₂ u₃ u₄ : α) (e₀ e₁ e₂ e₃ e₄ : β),
      G.IsLink e₀ u u₁ ∧ G.IsLink e₁ u₁ u₂ ∧ G.IsLink e₂ u₂ u₃ ∧
        G.IsLink e₃ u₃ u₄ ∧ G.IsLink e₄ u₄ u ∧
      [u, u₁, u₂, u₃, u₄].Nodup ∧ [e₀, e₁, e₂, e₃, e₄].Nodup ∧
      (∀ x, x ∈ C.support ↔ x ∈ [u, u₁, u₂, u₃, u₄]) ∧
      (∀ e, e ∈ C.edges ↔ e ∈ [e₀, e₁, e₂, e₃, e₄]) := by
  rcases C with _ | ⟨e₀, h₀, C₁⟩; · simp at hlen
  rcases C₁ with _ | ⟨e₁, h₁, C₂⟩; · simp at hlen
  rcases C₂ with _ | ⟨e₂, h₂, C₃⟩; · simp at hlen
  rcases C₃ with _ | ⟨e₃, h₃, C₄⟩; · simp at hlen
  rcases C₄ with _ | ⟨e₄, h₄, C₅⟩; · simp at hlen
  cases C₅ with
  | cons _ _ _ => simp at hlen
  | nil =>
    rename_i u₁ u₂ u₃ u₄
    have hcyc := (Graph.Walk.isCycle_def _).mp hc
    simp only [Graph.Walk.edges_cons, Graph.Walk.edges_nil, Graph.Walk.support_cons,
      Graph.Walk.support_nil, List.tail_cons] at hcyc
    obtain ⟨-, hed, hnod⟩ := hcyc
    have hperm : [u₁, u₂, u₃, u₄, u].Perm [u, u₁, u₂, u₃, u₄] := by
      have : ([u₁, u₂, u₃, u₄] ++ [u]) = [u₁, u₂, u₃, u₄, u] := rfl
      rw [← this]
      exact List.perm_append_singleton u [u₁, u₂, u₃, u₄]
    refine ⟨u₁, u₂, u₃, u₄, e₀, e₁, e₂, e₃, e₄, h₀, h₁, h₂, h₃, h₄, hnod.perm hperm, hed,
      fun x ↦ ?_, fun e ↦ ?_⟩
    · simp only [Graph.Walk.support_cons, Graph.Walk.support_nil, List.mem_cons,
        List.not_mem_nil, or_false]
      tauto
    · simp [Graph.Walk.edges_cons, Graph.Walk.edges_nil]

/-- **`Claim 6` (literal two-5-cycles form, `goldberg.tex:218-220`)**: two 5-cycles
intersecting in three vertices on degree-3 vertices cannot have at most two vertices of one
colour when `φ(b) < 4.5`. -/
theorem not_le_two_color_of_two_five_cycles_of_lt_nine_halves {α β : Type*} {G : Graph α β}
    [Finite V(G)] [Finite E(G)] {b : α → ℤ} (hb : G.IsOrientableBalancedValuation b)
    (hval : G.valuationFlowNumber b < 9 / 2)
    {u₁ u₂ : α} (C₁ : G.Walk u₁ u₁) (C₂ : G.Walk u₂ u₂)
    (hc₁ : C₁.IsCycle) (hlen₁ : C₁.length = 5)
    (hc₂ : C₂.IsCycle) (hlen₂ : C₂.length = 5)
    (hinter : ({v | v ∈ C₁.support} ∩ {v | v ∈ C₂.support}).ncard = 3)
    (hdeg : ∀ v ∈ ({v | v ∈ C₁.support} ∪ {v | v ∈ C₂.support}), G.degree v = 3) :
    ¬ ({v ∈ ({v | v ∈ C₁.support} ∪ {v | v ∈ C₂.support}) | b v = -1}.ncard ≤ 2) ∧
      ¬ ({v ∈ ({v | v ∈ C₁.support} ∪ {v | v ∈ C₂.support}) | b v = 1}.ncard ≤ 2) := by
  classical
  obtain ⟨a₁, a₂, a₃, a₄, e₀, e₁, e₂, e₃, e₄, ha0, ha1, ha2, ha3, ha4, hnod1, hed1,
      hsup1, hedge1⟩ := five_cycle_decomp C₁ hc₁ hlen₁
  obtain ⟨b₁, b₂, b₃, b₄, f₀, f₁, f₂, f₃, f₄, hb0, hb1, hb2, hb3, hb4, hnod2, hed2,
      hsup2, hedge2⟩ := five_cycle_decomp C₂ hc₂ hlen₂
  let vl1 : List α := [u₁, a₁, a₂, a₃, a₄]
  let vl2 : List α := [u₂, b₁, b₂, b₃, b₄]
  let el1 : List β := [e₀, e₁, e₂, e₃, e₄]
  let el2 : List β := [f₀, f₁, f₂, f₃, f₄]
  let V₁ : Finset α := vl1.toFinset
  let V₂ : Finset α := vl2.toFinset
  let X : Finset α := V₁ ∪ V₂
  have hV1_eq : (V₁ : Set α) = {v | v ∈ C₁.support} := by
    ext v; simp [V₁, vl1, hsup1]
  have hV2_eq : (V₂ : Set α) = {v | v ∈ C₂.support} := by
    ext v; simp [V₂, vl2, hsup2]
  have hX_eq : (X : Set α) = {v | v ∈ C₁.support} ∪ {v | v ∈ C₂.support} := by
    rw [Finset.coe_union, hV1_eq, hV2_eq]
  have hcV1 : V₁.card = 5 := List.toFinset_card_of_nodup hnod1
  have hcV2 : V₂.card = 5 := List.toFinset_card_of_nodup hnod2
  have hinter' : (V₁ ∩ V₂).card = 3 := by
    rw [← Set.ncard_coe_finset, Finset.coe_inter, hV1_eq, hV2_eq]
    exact hinter
  have hcardX : X.card = 7 := by
    have hX_def : X = V₁ ∪ V₂ := rfl
    have hu := Finset.card_union_add_card_inter V₁ V₂
    rw [hX_def]
    omega
  have hXV : (X : Set α) ⊆ V(G) := by
    intro v hv
    rcases Finset.mem_union.mp (Finset.mem_coe.mp hv) with hv1 | hv2
    · simp only [V₁, vl1, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hv1
      rcases hv1 with rfl | rfl | rfl | rfl | rfl
      exacts [ha0.left_mem, ha0.right_mem, ha1.right_mem, ha2.right_mem, ha3.right_mem]
    · simp only [V₂, vl2, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hv2
      rcases hv2 with rfl | rfl | rfl | rfl | rfl
      exacts [hb0.left_mem, hb0.right_mem, hb1.right_mem, hb2.right_mem, hb3.right_mem]
  let vert : Fin 5 → α := fun i ↦ vl1[i.1]'(by simp [vl1, i.isLt])
  let edge : Fin 5 → β := fun i ↦ el1[i.1]'(by simp [el1, i.isLt])
  have hlink_i : ∀ i : Fin 5, G.IsLink (edge i) (vert i) (vert (i + 1)) := by
    intro i; fin_cases i <;> assumption
  have hvert_mem : ∀ i : Fin 5, vert i ∈ V₁ := fun i ↦ by
    simp only [V₁, List.mem_toFinset]
    exact List.getElem_mem _
  have hvert_inj : Function.Injective vert := fun i j hij ↦
    Fin.ext (hnod1.getElem_inj_iff.mp hij)
  have hedge_inj : Function.Injective edge := fun i j hij ↦
    Fin.ext (hed1.getElem_inj_iff.mp hij)
  let E₁ : Finset β := el1.toFinset
  let E₂ : Finset β := el2.toFinset
  have hcE1 : E₁.card = 5 := List.toFinset_card_of_nodup hed1
  have hcE2 : E₂.card = 5 := List.toFinset_card_of_nodup hed2
  have hmem_V2 : ∀ {e x y}, G.IsLink e x y → e ∈ E₂ → x ∈ V₂ ∧ y ∈ V₂ := by
    intro e x y hxy he2
    have step : ∀ {p q}, G.IsLink e p q → p ∈ V₂ → q ∈ V₂ → x ∈ V₂ ∧ y ∈ V₂ := by
      intro p q hpq hp hq
      rcases hxy.left_eq_or_eq hpq with rfl | rfl
      · rcases hxy.right_eq_or_eq hpq with h | h <;> rw [h]
        · exact ⟨hp, hp⟩
        · exact ⟨hp, hq⟩
      · rcases hxy.right_eq_or_eq hpq with h | h <;> rw [h]
        · exact ⟨hq, hp⟩
        · exact ⟨hq, hq⟩
    simp only [E₂, el2, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at he2
    rcases he2 with rfl | rfl | rfl | rfl | rfl
    · exact step hb0 (by simp [V₂, vl2]) (by simp [V₂, vl2])
    · exact step hb1 (by simp [V₂, vl2]) (by simp [V₂, vl2])
    · exact step hb2 (by simp [V₂, vl2]) (by simp [V₂, vl2])
    · exact step hb3 (by simp [V₂, vl2]) (by simp [V₂, vl2])
    · exact step hb4 (by simp [V₂, vl2]) (by simp [V₂, vl2])
  have hE1_E2_le : (E₁ ∩ E₂).card ≤ 2 := by
    by_contra hgt
    have hge3 : 3 ≤ (E₁ ∩ E₂).card := by omega
    obtain ⟨Sbeta, hSsub, hScard⟩ := Finset.exists_subset_card_eq hge3
    let Sfin : Finset (Fin 5) := Finset.univ.filter fun i ↦ edge i ∈ Sbeta
    have hSfin_card : Sfin.card = 3 := by
      rw [← hScard]
      refine Finset.card_bij (fun i _ ↦ edge i)
        (fun i hi ↦ (Finset.mem_filter.mp hi).2)
        (fun _ _ _ _ h ↦ hedge_inj h)
        fun e he ↦ ?_
      have he1 : e ∈ el1 := List.mem_toFinset.mp (Finset.mem_inter.mp (hSsub he)).1
      obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp he1
      exact ⟨⟨idx, by simpa [el1] using hidx⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩, rfl⟩
    have hcov := fin5_three_edges_cover_four Sfin hSfin_card
    have himg_sub : (Sfin.biUnion fun i ↦ ({i, i + 1} : Finset (Fin 5))).image vert ⊆ V₁ ∩ V₂ := by
      intro x hx
      rw [Finset.mem_image] at hx
      obtain ⟨j, hj, rfl⟩ := hx
      rw [Finset.mem_biUnion] at hj
      obtain ⟨i, hi, hji⟩ := hj
      have he_mem : edge i ∈ E₂ := (Finset.mem_inter.mp (hSsub (Finset.mem_filter.mp hi).2)).2
      have hboth := hmem_V2 (hlink_i i) he_mem
      have hjj : j = i ∨ j = i + 1 := by simpa using hji
      rcases hjj with rfl | rfl
      · exact Finset.mem_inter.mpr ⟨hvert_mem j, hboth.1⟩
      · exact Finset.mem_inter.mpr ⟨hvert_mem (i + 1), hboth.2⟩
    have h4le : 4 ≤ (V₁ ∩ V₂).card := by
      calc 4 ≤ (Sfin.biUnion fun i ↦ ({i, i + 1} : Finset (Fin 5))).card := hcov
        _ = ((Sfin.biUnion fun i ↦ ({i, i + 1} : Finset (Fin 5))).image vert).card :=
          (Finset.card_image_of_injective _ hvert_inj).symm
        _ ≤ (V₁ ∩ V₂).card := Finset.card_le_card himg_sub
    omega
  have hE1_sub : (E₁ : Set β) ⊆ E(G.induce (X : Set α)) := by
    intro e he
    rw [Graph.edgeSet_induce]
    have he' : e ∈ E₁ := Finset.mem_coe.mp he
    simp only [E₁, el1, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at he'
    rcases he' with rfl | rfl | rfl | rfl | rfl
    · exact ⟨u₁, a₁, ha0, Finset.mem_coe.mpr (Finset.mem_union_left _ (by simp [V₁, vl1])),
        Finset.mem_coe.mpr (Finset.mem_union_left _ (by simp [V₁, vl1]))⟩
    · exact ⟨a₁, a₂, ha1, Finset.mem_coe.mpr (Finset.mem_union_left _ (by simp [V₁, vl1])),
        Finset.mem_coe.mpr (Finset.mem_union_left _ (by simp [V₁, vl1]))⟩
    · exact ⟨a₂, a₃, ha2, Finset.mem_coe.mpr (Finset.mem_union_left _ (by simp [V₁, vl1])),
        Finset.mem_coe.mpr (Finset.mem_union_left _ (by simp [V₁, vl1]))⟩
    · exact ⟨a₃, a₄, ha3, Finset.mem_coe.mpr (Finset.mem_union_left _ (by simp [V₁, vl1])),
        Finset.mem_coe.mpr (Finset.mem_union_left _ (by simp [V₁, vl1]))⟩
    · exact ⟨a₄, u₁, ha4, Finset.mem_coe.mpr (Finset.mem_union_left _ (by simp [V₁, vl1])),
        Finset.mem_coe.mpr (Finset.mem_union_left _ (by simp [V₁, vl1]))⟩
  have hE2_sub : (E₂ : Set β) ⊆ E(G.induce (X : Set α)) := by
    intro e he
    rw [Graph.edgeSet_induce]
    have he' : e ∈ E₂ := Finset.mem_coe.mp he
    simp only [E₂, el2, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at he'
    rcases he' with rfl | rfl | rfl | rfl | rfl
    · exact ⟨u₂, b₁, hb0, Finset.mem_coe.mpr (Finset.mem_union_right _ (by simp [V₂, vl2])),
        Finset.mem_coe.mpr (Finset.mem_union_right _ (by simp [V₂, vl2]))⟩
    · exact ⟨b₁, b₂, hb1, Finset.mem_coe.mpr (Finset.mem_union_right _ (by simp [V₂, vl2])),
        Finset.mem_coe.mpr (Finset.mem_union_right _ (by simp [V₂, vl2]))⟩
    · exact ⟨b₂, b₃, hb2, Finset.mem_coe.mpr (Finset.mem_union_right _ (by simp [V₂, vl2])),
        Finset.mem_coe.mpr (Finset.mem_union_right _ (by simp [V₂, vl2]))⟩
    · exact ⟨b₃, b₄, hb3, Finset.mem_coe.mpr (Finset.mem_union_right _ (by simp [V₂, vl2])),
        Finset.mem_coe.mpr (Finset.mem_union_right _ (by simp [V₂, vl2]))⟩
    · exact ⟨b₄, u₂, hb4, Finset.mem_coe.mpr (Finset.mem_union_right _ (by simp [V₂, vl2])),
        Finset.mem_coe.mpr (Finset.mem_union_right _ (by simp [V₂, vl2]))⟩
  have hE_ge8 : 8 ≤ E(G.induce (X : Set α)).ncard := by
    have hcard_u : (E₁ ∪ E₂).card ≥ 8 := by
      have hu := Finset.card_union_add_card_inter E₁ E₂
      omega
    have hsub : ((E₁ ∪ E₂ : Finset β) : Set β) ⊆ E(G.induce (X : Set α)) := by
      rw [Finset.coe_union]
      exact Set.union_subset hE1_sub hE2_sub
    calc 8 ≤ (E₁ ∪ E₂).card := hcard_u
      _ = ((E₁ ∪ E₂ : Finset β) : Set β).ncard := (Set.ncard_coe_finset _).symm
      _ ≤ E(G.induce (X : Set α)).ncard :=
        Set.ncard_le_ncard hsub ((Set.toFinite E(G)).subset fun e he ↦ by
          rw [Graph.edgeSet_induce] at he; exact he.choose_spec.choose_spec.1.edge_mem)
  have hdeg' : ∀ v ∈ X, G.degree v = 3 := fun v hv ↦ by
    apply hdeg v
    rw [← hX_eq]; exact Finset.mem_coe.mpr hv
  have hres := not_le_two_color_of_seven_eight_edges hb hval hXV hcardX hdeg' hE_ge8
  have hfm1 : {v ∈ ({v | v ∈ C₁.support} ∪ {v | v ∈ C₂.support}) | b v = -1}.ncard =
      (X.filter fun v ↦ b v = -1).card := by
    have h1 : {v ∈ ({v | v ∈ C₁.support} ∪ {v | v ∈ C₂.support}) | b v = -1} =
        ((X.filter fun v ↦ b v = -1 : Finset α) : Set α) := by
      ext v
      simp only [Set.mem_ofPred_eq, Set.mem_union, Finset.mem_coe, Finset.mem_filter]
      exact ⟨fun ⟨hv, hbv⟩ ↦ ⟨by rwa [← Finset.mem_coe, hX_eq], hbv⟩,
        fun ⟨hv, hbv⟩ ↦ ⟨by rwa [← Finset.mem_coe, hX_eq] at hv, hbv⟩⟩
    rw [h1, Set.ncard_coe_finset]
  have hf1 : {v ∈ ({v | v ∈ C₁.support} ∪ {v | v ∈ C₂.support}) | b v = 1}.ncard =
      (X.filter fun v ↦ b v = 1).card := by
    have h1 : {v ∈ ({v | v ∈ C₁.support} ∪ {v | v ∈ C₂.support}) | b v = 1} =
        ((X.filter fun v ↦ b v = 1 : Finset α) : Set α) := by
      ext v
      simp only [Set.mem_ofPred_eq, Set.mem_union, Finset.mem_coe, Finset.mem_filter]
      exact ⟨fun ⟨hv, hbv⟩ ↦ ⟨by rwa [← Finset.mem_coe, hX_eq], hbv⟩,
        fun ⟨hv, hbv⟩ ↦ ⟨by rwa [← Finset.mem_coe, hX_eq] at hv, hbv⟩⟩
    rw [h1, Set.ncard_coe_finset]
  rw [hfm1, hf1]
  exact hres

end ColoringObstructions

/-! ### Block Colourings and Configurations 1–4 (`Claim 7`, `Figure 2`, `goldberg1..4.mps`) -/

section BlockColorings

/-- Boolean colouring of the seven slots of a Goldberg block (`true` = white `+1`, `false` =
black `-1`). -/
abbrev BlockColoring := BlockSlot → Bool

/-- Colouring induced by a valuation `b` on block `i`. -/
@[expose] def blockColoringOf {k : ℕ} (b : ReducedVertex k → ℤ) (i : ZMod (2 * k + 1)) :
    BlockColoring :=
  fun s ↦ decide (b (.block s i) = 1)

/-- Colour switching (`b ↦ -b`) on a `BlockColoring`. -/
@[expose] def BlockColoring.flip (c : BlockColoring) : BlockColoring :=
  fun s ↦ !c s

/-- Block reversal (`BlockSlot.rev`) on a `BlockColoring`. -/
@[expose] def BlockColoring.rev (c : BlockColoring) : BlockColoring :=
  fun s ↦ c s.rev

/-- Block twisting (`BlockSlot.twist`) on a `BlockColoring`. -/
@[expose] def BlockColoring.twist (c : BlockColoring) : BlockColoring :=
  fun s ↦ c s.twist

@[simp] theorem BlockColoring.flip_flip (c : BlockColoring) : c.flip.flip = c := by
  funext s; simp [BlockColoring.flip]

@[simp] theorem BlockColoring.rev_rev (c : BlockColoring) : c.rev.rev = c := by
  funext s; simp [BlockColoring.rev]

@[simp] theorem BlockColoring.twist_twist (c : BlockColoring) : c.twist.twist = c := by
  funext s; simp [BlockColoring.twist]

/-- Configuration 1 (`goldberg1.mps`, `BWBWWWB`). -/
@[expose] def conf1 : BlockColoring
  | .a => false | .b => true | .c => false | .d => true | .e => true | .f => true | .g => false

/-- Configuration 2 (`goldberg2.mps`, `BWBWBWW`). -/
@[expose] def conf2 : BlockColoring
  | .a => false | .b => true | .c => false | .d => true | .e => false | .f => true | .g => true

/-- Configuration 3 (`goldberg3.mps`, `BWBWBBW`). -/
@[expose] def conf3 : BlockColoring
  | .a => false | .b => true | .c => false | .d => true | .e => false | .f => false | .g => true

/-- Configuration 4 (`goldberg4.mps`, `WWBWBBW`). -/
@[expose] def conf4 : BlockColoring
  | .a => true | .b => true | .c => false | .d => true | .e => false | .f => false | .g => true

/-- `goldberg.tex:236`: Configuration 4 equals Configuration 2 twisted and reversed. -/
theorem conf4_eq_rev_twist_conf2 : conf4 = conf2.twist.rev := by
  funext s; cases s <;> rfl

/-- The 16 admissible block colourings matching Configurations 1–4 up to colour switching and
reversal. -/
def IsConfColoring (c : BlockColoring) : Prop :=
  ∃ c₀ ∈ ({conf1, conf2, conf3, conf4} : Set BlockColoring),
    ∃ sw rev : Bool, c = (if sw then BlockColoring.flip else id)
      ((if rev then BlockColoring.rev else id) c₀)

private def blockInternalPairs : List (BlockSlot × BlockSlot) :=
  [(.a, .b), (.a, .e), (.b, .c), (.c, .d), (.c, .f), (.d, .e), (.e, .g), (.f, .g)]

private def hasMonoThreePathLocal (c : BlockColoring) : Bool :=
  (List.finRange 7).any fun u ↦
    (List.finRange 7).any fun v ↦
      (List.finRange 7).any fun w ↦
        let su := blockSlotEquivFin.symm u
        let sv := blockSlotEquivFin.symm v
        let sw := blockSlotEquivFin.symm w
        (su != sw) &&
          ((su, sv) ∈ blockInternalPairs || (sv, su) ∈ blockInternalPairs) &&
          ((sv, sw) ∈ blockInternalPairs || (sw, sv) ∈ blockInternalPairs) &&
          (c su == c sv) && (c sv == c sw)

private def isBalancedCountLocal (c : BlockColoring) : Bool :=
  let whites := (List.finRange 7).countP fun i ↦ c (blockSlotEquivFin.symm i)
  (3 ≤ whites) && (whites ≤ 4)

private def matchesConf16Bool (c : BlockColoring) : Bool :=
  [conf1, conf1.flip, conf1.rev, conf1.rev.flip,
   conf2, conf2.flip, conf2.rev, conf2.rev.flip,
   conf3, conf3.flip, conf3.rev, conf3.rev.flip,
   conf4, conf4.flip, conf4.rev, conf4.rev.flip].any fun c0 ↦
    decide (∀ i : Fin 7, c (blockSlotEquivFin.symm i) = c0 (blockSlotEquivFin.symm i))

private def mkBlockColoring (ba bb bc bd be bf bg : Bool) : BlockColoring
  | .a => ba | .b => bb | .c => bc | .d => bd | .e => be | .f => bf | .g => bg

private theorem conf16_of_local_conditions_fn :
    ∀ ba bb bc bd be bf bg : Bool,
      let c := mkBlockColoring ba bb bc bd be bf bg
      hasMonoThreePathLocal c = false → isBalancedCountLocal c = true →
        matchesConf16Bool c = true := by
  decide

private theorem block_has_eight_internal_edges (k : ℕ) (i : ZMod (2 * k + 1)) :
    let X : Finset (ReducedVertex k) := Finset.univ.image fun s : BlockSlot ↦ .block s i
    X.card = 7 ∧ 8 ≤ E((reducedGoldbergGraph k).induce (X : Set (ReducedVertex k))).ncard := by
  classical
  intro X
  have hinj : Function.Injective (fun s : BlockSlot ↦ ReducedVertex.block s i) :=
    fun s t h ↦ by simpa using h
  have hcard : X.card = 7 := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]
    rw [Fintype.card_congr blockSlotEquivFin, Fintype.card_fin]
  let es : Finset (ReducedEdge k) :=
    ({ReducedEdgeSlot.ab, .ae, .bc, .cd, .cf, .de, .eg, .fg} : Finset ReducedEdgeSlot).image
      fun s ↦ (s, i)
  have hes8 : es.card = 8 := by
    rw [Finset.card_image_of_injective _ fun s t h ↦ by simpa using h]
    decide
  have hsub : (es : Set (ReducedEdge k)) ⊆
      E((reducedGoldbergGraph k).induce (X : Set (ReducedVertex k))) := by
    intro e he
    rw [Finset.mem_coe, Finset.mem_image] at he
    obtain ⟨slot, hslot, rfl⟩ := he
    rw [Graph.edgeSet_induce]
    have hmem : ∀ s : BlockSlot, ReducedVertex.block s i ∈ (X : Set (ReducedVertex k)) :=
      fun s ↦ Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨s, Finset.mem_univ _, rfl⟩)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hslot
    rcases hslot with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨_, _, by simp, hmem .a, hmem .b⟩
    · exact ⟨_, _, by simp, hmem .a, hmem .e⟩
    · exact ⟨_, _, by simp, hmem .b, hmem .c⟩
    · exact ⟨_, _, by simp, hmem .c, hmem .d⟩
    · exact ⟨_, _, by simp, hmem .c, hmem .f⟩
    · exact ⟨_, _, by simp, hmem .d, hmem .e⟩
    · exact ⟨_, _, by simp, hmem .e, hmem .g⟩
    · exact ⟨_, _, by simp, hmem .f, hmem .g⟩
  refine ⟨hcard, ?_⟩
  calc 8 = es.card := hes8.symm
    _ = (es : Set (ReducedEdge k)).ncard := (Set.ncard_coe_finset _).symm
    _ ≤ E((reducedGoldbergGraph k).induce (X : Set (ReducedVertex k))).ncard :=
      Set.ncard_le_ncard hsub (Set.toFinite _)

private theorem isConfColoring_of_mem_conf16 {c₀ : BlockColoring}
    (hc₀ : c₀ ∈ ([conf1, conf1.flip, conf1.rev, conf1.rev.flip,
      conf2, conf2.flip, conf2.rev, conf2.rev.flip,
      conf3, conf3.flip, conf3.rev, conf3.rev.flip,
      conf4, conf4.flip, conf4.rev, conf4.rev.flip] : List BlockColoring)) :
    IsConfColoring c₀ := by
  have hflip_rev : ∀ c1 : BlockColoring, c1.rev.flip = c1.flip.rev := fun _ ↦ rfl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc₀
  rcases hc₀ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨conf1, by simp, false, false, rfl⟩
  · exact ⟨conf1, by simp, true, false, rfl⟩
  · exact ⟨conf1, by simp, false, true, rfl⟩
  · exact ⟨conf1, by simp, true, true, hflip_rev conf1⟩
  · exact ⟨conf2, by simp, false, false, rfl⟩
  · exact ⟨conf2, by simp, true, false, rfl⟩
  · exact ⟨conf2, by simp, false, true, rfl⟩
  · exact ⟨conf2, by simp, true, true, hflip_rev conf2⟩
  · exact ⟨conf3, by simp, false, false, rfl⟩
  · exact ⟨conf3, by simp, true, false, rfl⟩
  · exact ⟨conf3, by simp, false, true, rfl⟩
  · exact ⟨conf3, by simp, true, true, hflip_rev conf3⟩
  · exact ⟨conf4, by simp, false, false, rfl⟩
  · exact ⟨conf4, by simp, true, false, rfl⟩
  · exact ⟨conf4, by simp, false, true, rfl⟩
  · exact ⟨conf4, by simp, true, true, hflip_rev conf4⟩

/-- **`Claim 7` (`goldberg.tex:222-236`, `Figure 2`)**: on every block `i`, `b`
matches one of Configurations 1–4 up to colour switching and block reversal when `φ(b) < 4.5`. -/
theorem blockColoring_matches_confs {k : ℕ} {b : ReducedVertex k → ℤ}
    (hb : (reducedGoldbergGraph k).IsOrientableBalancedValuation b)
    (hval : (reducedGoldbergGraph k).valuationFlowNumber b < 9 / 2)
    (i : ZMod (2 * k + 1)) :
    IsConfColoring (blockColoringOf b i) := by
  let c := blockColoringOf b i
  have hpm : ∀ s : BlockSlot, b (.block s i) = 1 ∨ b (.block s i) = -1 := fun s ↦
    valuation_eq_one_or_neg_one_of_degree_three hb (by simp)
      (degree_reducedGoldbergGraph_block k s i)
  have hadj : ∀ s t : BlockSlot, (s, t) ∈ blockInternalPairs ∨ (t, s) ∈ blockInternalPairs →
      (reducedGoldbergGraph k).Adj (.block s i) (.block t i) := by
    have hlink : ∀ s t : BlockSlot, (s, t) ∈ blockInternalPairs →
        (reducedGoldbergGraph k).Adj (.block s i) (.block t i) := by
      intro s t hst
      simp only [blockInternalPairs, List.mem_cons, Prod.mk.injEq, List.not_mem_nil,
        or_false] at hst
      rcases hst with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨(.ab, i), by simp⟩
      · exact ⟨(.ae, i), by simp⟩
      · exact ⟨(.bc, i), by simp⟩
      · exact ⟨(.cd, i), by simp⟩
      · exact ⟨(.cf, i), by simp⟩
      · exact ⟨(.de, i), by simp⟩
      · exact ⟨(.eg, i), by simp⟩
      · exact ⟨(.fg, i), by simp⟩
    intro s t h
    rcases h with h | h
    · exact hlink s t h
    · exact (hlink t s h).symm
  have hnot_self_mem : ∀ s : BlockSlot, (s, s) ∉ blockInternalPairs := by
    intro s; cases s <;> simp [blockInternalPairs]
  have hno3 : hasMonoThreePathLocal c = false := by
    rw [Bool.eq_false_iff]
    intro htrue
    simp only [hasMonoThreePathLocal, List.any_eq_true, List.mem_finRange, true_and,
      Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, beq_iff_eq] at htrue
    obtain ⟨u, v, w, ⟨⟨⟨⟨huw, huv_adj⟩, hvw_adj⟩, hcuv⟩, hcvw⟩⟩ := htrue
    set su := blockSlotEquivFin.symm u
    set sv := blockSlotEquivFin.symm v
    set sw := blockSlotEquivFin.symm w
    have huv_ne : su ≠ sv := fun heq ↦ by
      rw [← heq] at huv_adj
      exact huv_adj.elim (hnot_self_mem su) (hnot_self_mem su)
    have hvw_ne : sv ≠ sw := fun heq ↦ by
      rw [← heq] at hvw_adj
      exact hvw_adj.elim (hnot_self_mem sv) (hnot_self_mem sv)
    have hb_eq : ∀ x y : BlockSlot, c x = c y → b (.block x i) = b (.block y i) := by
      intro x y hxy
      rcases hpm x with hx | hx <;> rcases hpm y with hy | hy
      · rw [hx, hy]
      · exfalso
        have : c x = true := by simp [c, blockColoringOf, hx]
        have : c y = false := by simp [c, blockColoringOf, hy]
        simp_all
      · exfalso
        have : c x = false := by simp [c, blockColoringOf, hx]
        have : c y = true := by simp [c, blockColoringOf, hy]
        simp_all
      · rw [hx, hy]
    exact not_mono_three_path_of_lt hb hval
      (fun h ↦ huv_ne (by simpa using h))
      (fun h ↦ hvw_ne (by simpa using h))
      (fun h ↦ huw (by simpa using h))
      (by simp) (by simp) (by simp)
      (hadj su sv huv_adj) (hadj sv sw hvw_adj)
      (hb_eq su sv hcuv) (hb_eq sv sw hcvw)
  have hbal : isBalancedCountLocal c = true := by
    obtain ⟨hcardX, hE_ge8⟩ := block_has_eight_internal_edges k i
    let X : Finset (ReducedVertex k) := Finset.univ.image fun s : BlockSlot ↦ .block s i
    have hXV : (X : Set (ReducedVertex k)) ⊆ V(reducedGoldbergGraph k) := by simp
    have hdegX : ∀ v ∈ X, (reducedGoldbergGraph k).degree v = 3 := by
      intro v hv
      rw [Finset.mem_image] at hv
      obtain ⟨s, _, rfl⟩ := hv
      exact degree_reducedGoldbergGraph_block k s i
    have hcirc := not_le_two_color_of_seven_eight_edges hb hval hXV hcardX hdegX hE_ge8
    have hW_eq : (List.finRange 7).countP (fun t ↦ c (blockSlotEquivFin.symm t)) =
        (X.filter fun v ↦ b v = 1).card := by
      let Wslot : Finset (Fin 7) := Finset.univ.filter fun t ↦ c (blockSlotEquivFin.symm t) = true
      have hcp : (List.finRange 7).countP (fun t ↦ c (blockSlotEquivFin.symm t)) = Wslot.card := by
        rw [List.countP_eq_length_filter]
        have hnod : ((List.finRange 7).filter fun t ↦ c (blockSlotEquivFin.symm t)).Nodup :=
          (List.nodup_finRange 7).filter _
        rw [← List.toFinset_card_of_nodup hnod]
        congr 1
        ext t
        simp [Wslot]
      rw [hcp]
      refine Finset.card_bij (fun t _ ↦ .block (blockSlotEquivFin.symm t) i)
        (fun t ht ↦ Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩, by
          have ht' := (Finset.mem_filter.mp ht).2
          simpa [c, blockColoringOf] using ht'⟩)
        (fun t₁ t₂ _ _ h ↦ blockSlotEquivFin.symm.injective (by simpa using h))
        fun v hv ↦ ?_
      obtain ⟨hvX, hbv⟩ := Finset.mem_filter.mp hv
      obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hvX
      exact ⟨blockSlotEquivFin s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        simp [c, blockColoringOf, hbv]⟩, by simp⟩
    have hB_eq : 7 - (List.finRange 7).countP (fun t ↦ c (blockSlotEquivFin.symm t)) =
        (X.filter fun v ↦ b v = -1).card := by
      have hsplit : X = (X.filter fun v ↦ b v = 1) ∪ (X.filter fun v ↦ b v = -1) := by
        ext v
        simp only [Finset.mem_union, Finset.mem_filter]
        refine ⟨fun hv ↦ ?_, by rintro (⟨hv, _⟩ | ⟨hv, _⟩) <;> exact hv⟩
        obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hv
        rcases hpm s with h | h
        · exact .inl ⟨hv, h⟩
        · exact .inr ⟨hv, h⟩
      have hdisj : Disjoint (X.filter fun v ↦ b v = 1) (X.filter fun v ↦ b v = -1) := by
        rw [Finset.disjoint_left]
        intro v h1 h2
        simp only [Finset.mem_filter] at h1 h2
        omega
      have hadd : 7 = (X.filter fun v ↦ b v = 1).card + (X.filter fun v ↦ b v = -1).card := by
        have hXc : X.card = 7 := hcardX
        rw [← hXc, ← Finset.card_union_of_disjoint hdisj, ← hsplit]
      omega
    have hw3 : 3 ≤ (List.finRange 7).countP (fun t ↦ c (blockSlotEquivFin.symm t)) := by omega
    have hw4 : (List.finRange 7).countP (fun t ↦ c (blockSlotEquivFin.symm t)) ≤ 4 := by omega
    simp only [isBalancedCountLocal, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hw3, hw4⟩
  have hmk : mkBlockColoring (c .a) (c .b) (c .c) (c .d) (c .e) (c .f) (c .g) = c := by
    funext s; cases s <;> rfl
  have hmatch := conf16_of_local_conditions_fn (c .a) (c .b) (c .c) (c .d) (c .e) (c .f) (c .g)
    (by rwa [hmk]) (by rwa [hmk])
  rw [hmk] at hmatch
  simp only [matchesConf16Bool, List.any_eq_true, decide_eq_true_eq] at hmatch
  obtain ⟨c₀, hc₀, hfun⟩ := hmatch
  have hceq : c = c₀ := by
    funext s
    simpa using hfun (blockSlotEquivFin s)
  rw [show blockColoringOf b i = c from rfl, hceq]
  exact isConfColoring_of_mem_conf16 hc₀

/-- Alternative 8-orbit formulation of `Claim 7` (up to `BlockSlot.rev` only): every block
colouring matches one of `{conf1, conf2, conf3, conf2.twist}` or their colour-switches, or its
block-reverse does. -/
theorem blockColoring_matches_eight_up_to_rev {k : ℕ} {b : ReducedVertex k → ℤ}
    (hb : (reducedGoldbergGraph k).IsOrientableBalancedValuation b)
    (hval : (reducedGoldbergGraph k).valuationFlowNumber b < 9 / 2)
    (i : ZMod (2 * k + 1)) :
    let c := blockColoringOf b i
    (∃ c₀ ∈ ({conf1, conf1.flip, conf2, conf2.flip, conf3, conf3.flip,
        conf2.twist, conf2.twist.flip} : Set BlockColoring), c = c₀ ∨ c = c₀.rev) := by
  obtain ⟨c₀, hc₀, sw, rev, heq⟩ := blockColoring_matches_confs hb hval i
  have hflip_rev : ∀ c1 : BlockColoring, c1.rev.flip = c1.flip.rev := fun _ ↦ rfl
  have htw : conf4.flip = conf2.twist.flip.rev := by
    rw [conf4_eq_rev_twist_conf2, hflip_rev]
  rcases hc₀ with rfl | rfl | rfl | rfl
  · cases sw <;> cases rev
    · exact ⟨conf1, by simp, .inl heq⟩
    · exact ⟨conf1, by simp, .inr heq⟩
    · exact ⟨conf1.flip, by simp, .inl heq⟩
    · exact ⟨conf1.flip, by simp, .inr (by simpa [hflip_rev] using heq)⟩
  · cases sw <;> cases rev
    · exact ⟨conf2, by simp, .inl heq⟩
    · exact ⟨conf2, by simp, .inr heq⟩
    · exact ⟨conf2.flip, by simp, .inl heq⟩
    · exact ⟨conf2.flip, by simp, .inr (by simpa [hflip_rev] using heq)⟩
  · cases sw <;> cases rev
    · exact ⟨conf3, by simp, .inl heq⟩
    · exact ⟨conf3, by simp, .inr heq⟩
    · exact ⟨conf3.flip, by simp, .inl heq⟩
    · exact ⟨conf3.flip, by simp, .inr (by simpa [hflip_rev] using heq)⟩
  · cases sw <;> cases rev
    · exact ⟨conf2.twist, by simp, .inr (by simpa [conf4_eq_rev_twist_conf2] using heq)⟩
    · exact ⟨conf2.twist, by simp, .inl (by simpa [conf4_eq_rev_twist_conf2] using heq)⟩
    · exact ⟨conf2.twist.flip, by simp, .inr (by simpa [htw] using heq)⟩
    · exact ⟨conf2.twist.flip, by simp, .inl (by simpa [htw, hflip_rev] using heq)⟩

end BlockColorings

/-! ### Repeated `Lemma 6` Perturbations (`Claim 9`) -/

section SwapChain

/-- Single `Lemma 6` step (`goldberg.tex:155-159`, `253-256`): adding `T ⊆ V(H) \ S`
or removing `T ⊆ S` with `b(T) = 0` and half the edges of `∂(T)` crossing `S`. -/
inductive SwapStep (k : ℕ) (b : ReducedVertex k → ℤ) :
    Set (ReducedVertex k) → Set (ReducedVertex k) → Prop
  | add {S T : Set (ReducedVertex k)} (hTS : T ⊆ V(reducedGoldbergGraph k) \ S)
      (hbT : (reducedGoldbergGraph k).vertexSum b T = 0)
      (hhalf : 2 * {e ∈ (reducedGoldbergGraph k).edgeCut T |
          ∃ u v, (reducedGoldbergGraph k).IsLink e u v ∧ u ∈ T ∧ v ∉ T ∧ v ∈ S}.ncard =
        ((reducedGoldbergGraph k).edgeCut T).ncard) :
      SwapStep k b S (S ∪ T)
  | sub {S T : Set (ReducedVertex k)} (hTS : T ⊆ S)
      (hbT : (reducedGoldbergGraph k).vertexSum b T = 0)
      (hhalf : 2 * {e ∈ (reducedGoldbergGraph k).edgeCut T |
          ∃ u v, (reducedGoldbergGraph k).IsLink e u v ∧ u ∈ T ∧ v ∉ T ∧ v ∈ S}.ncard =
        ((reducedGoldbergGraph k).edgeCut T).ncard) :
      SwapStep k b S (S \ T)

/-- Finite chain of `Lemma 6` steps (`Claim 9`, `goldberg.tex:253-256`). -/
abbrev SwapChain (k : ℕ) (b : ReducedVertex k → ℤ) :
    Set (ReducedVertex k) → Set (ReducedVertex k) → Prop :=
  Relation.ReflTransGen (SwapStep k b)

theorem swapStep_phiCut_eq {k : ℕ} {b : ReducedVertex k → ℤ} {S S' : Set (ReducedVertex k)}
    (hS : ((reducedGoldbergGraph k).edgeCut S).Nonempty) (hstep : SwapStep k b S S') :
    ((reducedGoldbergGraph k).edgeCut S').Nonempty ∧
      (reducedGoldbergGraph k).phiCut b S' = (reducedGoldbergGraph k).phiCut b S := by
  cases hstep with
  | add hTS hbT hhalf => exact phiCut_union_eq_of_swap hS hbT hTS hhalf
  | sub hTS hbT hhalf => exact phiCut_sdiff_eq_of_swap hS hbT hTS hhalf

/-- Any `S'` reachable along a `SwapChain` preserves `(H.edgeCut S').Nonempty` and
`φ(S', b) = φ(S, b)`. -/
theorem swapChain_phiCut_eq {k : ℕ} {b : ReducedVertex k → ℤ} {S S' : Set (ReducedVertex k)}
    (hS : ((reducedGoldbergGraph k).edgeCut S).Nonempty) (hchain : SwapChain k b S S') :
    ((reducedGoldbergGraph k).edgeCut S').Nonempty ∧
      (reducedGoldbergGraph k).phiCut b S' = (reducedGoldbergGraph k).phiCut b S := by
  induction hchain with
  | refl => exact ⟨hS, rfl⟩
  | tail _ hstep ih =>
    obtain ⟨h1, h2⟩ := swapStep_phiCut_eq ih.1 hstep
    exact ⟨h1, h2.trans ih.2⟩

theorem swapChain_valuation_eq_neg_one_of_not_mem_adj {k : ℕ} (hk : 1 ≤ k)
    {b : ReducedVertex k → ℤ} (hb : (reducedGoldbergGraph k).IsOrientableBalancedValuation b)
    {S S' : Set (ReducedVertex k)} (hS : ((reducedGoldbergGraph k).edgeCut S).Nonempty)
    (hS_eq : (reducedGoldbergGraph k).phiCut b S = (reducedGoldbergGraph k).valuationFlowNumber b)
    (hchain : SwapChain k b S S') {v : ReducedVertex k} (hv_ne : v ≠ .center)
    (hvS' : v ∉ S') (hadj : ∃ u ∈ S', (reducedGoldbergGraph k).Adj u v) :
    b v = -1 := by
  obtain ⟨hS'_cut, hS'_eq⟩ := swapChain_phiCut_eq hS hchain
  have h3 : 3 < (reducedGoldbergGraph k).valuationFlowNumber b := by
    linarith [four_lt_valuationFlowNumber_of_reducedGoldbergGraph hk hb]
  have hdeg : (reducedGoldbergGraph k).degree v = 3 := by
    cases v with
    | block s i => exact degree_reducedGoldbergGraph_block k s i
    | center => exact absurd rfl hv_ne
  exact valuation_eq_neg_one_of_not_mem_adj hb hS'_cut (hS'_eq.trans hS_eq) h3
    (by simp) hvS' hdeg hadj

theorem swapChain_valuation_eq_one_of_mem_adj {k : ℕ} (hk : 1 ≤ k)
    {b : ReducedVertex k → ℤ} (hb : (reducedGoldbergGraph k).IsOrientableBalancedValuation b)
    {S S' : Set (ReducedVertex k)} (hS : ((reducedGoldbergGraph k).edgeCut S).Nonempty)
    (hS_eq : (reducedGoldbergGraph k).phiCut b S = (reducedGoldbergGraph k).valuationFlowNumber b)
    (hchain : SwapChain k b S S') {v : ReducedVertex k} (hv_ne : v ≠ .center)
    (hvS' : v ∈ S') (hadj : ∃ u ∉ S', (reducedGoldbergGraph k).Adj u v) :
    b v = 1 := by
  obtain ⟨hS'_cut, hS'_eq⟩ := swapChain_phiCut_eq hS hchain
  have h3 : 3 < (reducedGoldbergGraph k).valuationFlowNumber b := by
    linarith [four_lt_valuationFlowNumber_of_reducedGoldbergGraph hk hb]
  have hdeg : (reducedGoldbergGraph k).degree v = 3 := by
    cases v with
    | block s i => exact degree_reducedGoldbergGraph_block k s i
    | center => exact absurd rfl hv_ne
  obtain ⟨u, hu, huadj⟩ := hadj
  exact valuation_eq_one_of_mem_adj hb hS'_cut (hS'_eq.trans hS_eq) h3
    (by simp) hvS' hdeg ⟨u, ⟨by simp, hu⟩, huadj⟩

/-- **`Claim 9` (side `S'`, `goldberg.tex:253-256`)**: if `S'` is reached from `S` by a
`SwapChain` and `C ⊆ S'` is a nonempty proper subset with no edges to `S' \ C`, then
`4k + 9 ≤ ∂(C)`. -/
theorem ncard_edgeCut_ge_of_swapChain_component_S {k : ℕ} (hk : 1 ≤ k)
    {b : ReducedVertex k → ℤ} (hb : (reducedGoldbergGraph k).IsOrientableBalancedValuation b)
    (hval : (reducedGoldbergGraph k).valuationFlowNumber b < 4 + 1 / ((k : ℝ) + 1))
    {S S' : Set (ReducedVertex k)} (hS : ((reducedGoldbergGraph k).edgeCut S).Nonempty)
    (hS_eq : (reducedGoldbergGraph k).phiCut b S = (reducedGoldbergGraph k).valuationFlowNumber b)
    (hchain : SwapChain k b S S') {C : Set (ReducedVertex k)} (hCS' : C ⊆ S')
    (hC_ne : C.Nonempty) (hSC_ne : (S' \ C).Nonempty)
    (hno : ∀ e x y, (reducedGoldbergGraph k).IsLink e x y → x ∈ C → y ∈ S' \ C → False) :
    4 * k + 9 ≤ ((reducedGoldbergGraph k).edgeCut C).ncard := by
  obtain ⟨hS'_cut, hS'_eq⟩ := swapChain_phiCut_eq hS hchain
  have hphi_eq := (phiCut_eq_of_partition_of_connected (reducedGoldbergGraph_connected k) hb
    hS'_cut (hS'_eq.trans hS_eq) (by simp) (by simp) hC_ne hSC_ne disjoint_sdiff_self_right
    (by rw [vertexSet_reducedGoldbergGraph, Set.inter_univ]; exact Set.union_sdiff_cancel hCS')
    hno).1
  obtain ⟨a, ha⟩ := hC_ne
  obtain ⟨d, hd⟩ := hSC_ne
  have hC_cut : ((reducedGoldbergGraph k).edgeCut C).Nonempty :=
    ((reducedGoldbergGraph_connected k).reachable (by simp) (by simp)).edgeCut_nonempty
      ha (fun h ↦ hd.2 h)
  exact ncard_edgeCut_ge_four_mul_add_nine hk hb hval hC_cut hphi_eq

/-- **`Claim 9` (side `V \ S'`, `goldberg.tex:253-256`)**: if `S'` is reached from `S` by
a `SwapChain` and `C ⊆ V(H) \ S'` is a nonempty subset with no edges to `(V(H) \ S') \ C`, then
`4k + 9 ≤ ∂(C)`. -/
theorem ncard_edgeCut_ge_of_swapChain_component_compl {k : ℕ} (hk : 1 ≤ k)
    {b : ReducedVertex k → ℤ} (hb : (reducedGoldbergGraph k).IsOrientableBalancedValuation b)
    (hval : (reducedGoldbergGraph k).valuationFlowNumber b < 4 + 1 / ((k : ℝ) + 1))
    {S S' : Set (ReducedVertex k)} (hS : ((reducedGoldbergGraph k).edgeCut S).Nonempty)
    (hS_eq : (reducedGoldbergGraph k).phiCut b S = (reducedGoldbergGraph k).valuationFlowNumber b)
    (hchain : SwapChain k b S S') {C : Set (ReducedVertex k)}
    (hCU : C ⊆ V(reducedGoldbergGraph k) \ S') (hC_ne : C.Nonempty)
    (hno : ∀ e x y, (reducedGoldbergGraph k).IsLink e x y →
      x ∈ C → y ∈ (V(reducedGoldbergGraph k) \ S') \ C → False) :
    4 * k + 9 ≤ ((reducedGoldbergGraph k).edgeCut C).ncard := by
  let U' := V(reducedGoldbergGraph k) \ S'
  by_cases hUC_ne : (U' \ C).Nonempty
  · obtain ⟨hS'_cut, hS'_eq⟩ := swapChain_phiCut_eq hS hchain
    have hphi_eq := (phiCut_compl_eq_of_partition_of_connected (reducedGoldbergGraph_connected k)
      hb hS'_cut (hS'_eq.trans hS_eq) hC_ne hUC_ne disjoint_sdiff_self_right
      (Set.union_sdiff_cancel hCU) hno).1
    obtain ⟨a, ha⟩ := hC_ne
    obtain ⟨d, hd⟩ := hUC_ne
    have hC_cut : ((reducedGoldbergGraph k).edgeCut C).Nonempty :=
      ((reducedGoldbergGraph_connected k).reachable (by simp) (by simp)).edgeCut_nonempty
        ha (fun h ↦ hd.2 h)
    have hC_cut_diff :
        ((reducedGoldbergGraph k).edgeCut (V(reducedGoldbergGraph k) \ C)).Nonempty := by
      rw [Graph.edgeCut_vertexSet_diff]
      exact hC_cut
    have hC_lt := ncard_edgeCut_ge_four_mul_add_nine hk hb hval hC_cut_diff hphi_eq
    rw [Graph.edgeCut_vertexSet_diff] at hC_lt
    exact hC_lt
  · rw [Set.not_nonempty_iff_eq_empty] at hUC_ne
    have hCU_eq : C = U' := Set.Subset.antisymm hCU (Set.sdiff_eq_empty.mp hUC_ne)
    obtain ⟨hS'_cut, hS'_eq⟩ := swapChain_phiCut_eq hS hchain
    have hge := ncard_edgeCut_ge_four_mul_add_nine hk hb hval hS'_cut (hS'_eq.trans hS_eq)
    rw [hCU_eq]
    dsimp only [U']
    rw [Graph.edgeCut_vertexSet_diff]
    exact hge

end SwapChain

end Papers.arxiv_2109_02921
