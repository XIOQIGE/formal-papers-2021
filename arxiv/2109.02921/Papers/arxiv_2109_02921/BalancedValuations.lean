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

public import PaperLib.Combinatorics.NowhereZeroFlow.CircularFlow

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Balanced Valuations for Circular Flows (Section 2 of `goldberg.tex`)

This module formalizes Section 2 ("Balanced valuations") of Robert Lukoťka,
*Circular flow number of Goldberg snarks* (`arXiv:2109.02921`,
`goldberg.tex`).

## Missing Total-Sum Condition `b(V(G)) = 0` (`goldberg.tex:89-95`)

Lines 89--95 of `goldberg.tex` define a balanced valuation on a bridgeless graph `G` as a map
`b : V(G) → ℤ` satisfying `b(S) ≤ ∂(S)` for all `S ⊆ V(G)` and `b(v) ≡ ∂({v}) (mod 2)` for all
`v ∈ V(G)`, omitting Jaeger's total-sum condition `b(V(G)) = 0`. Without `b(V(G)) = 0`, the
constant map `b_err(v) = -1` on `K_4` satisfies every literal condition (including orientability
`b_err(S) < ∂(S)` for all `S ⊑ K_4` and `φ(S, b_err) ≤ 3/2 ≤ 2`), yet `b_err(V(K_4)) = -4 ≠ 0`
(refuting `goldberg.tex:94`), `-b_err` fails literal balance and `Lemma 2`, and
`Theorem 1` would falsely imply `K_4` has a circular `2`-flow. We formalize these `K_4`
counterexamples, prove equivalence between `Graph.IsBalancedValuation` and the literal definition
plus `b(V(G)) = 0`, and formalize `Theorem 1`, `Lemma 2`, `Lemma 3`, `Lemma 4`, `Lemma 5`,
`Lemma 6`, and `Lemma 7` on the repaired canonical carrier `Graph.IsOrientableBalancedValuation`.

## Source correspondence (`goldberg.tex`)

* `L89-95`: `IsLiteralBalancedValuation`, `IsLiteralOrientableBalancedValuation`,
  `isBalancedValuation_iff_isLiteralBalancedValuation_and_vertexSum_vertexSet`, and `K_4`
  counterexamples (`literalCounterexample_*`).
* `Theorem 1` (`L99-104`): `balancedValuationTheorem_of_two_le`,
  `balancedValuationTheorem_of_loopless`.
* `Lemma 2` (`L107-110`): `phiCut_complement`, `valuationFlowNumber_neg_eq`.
* `Lemma 3` (`L113-128`): `phiCut_eq_of_partition`,
  `phiCut_eq_of_partition_of_connected`.
* `Lemma 4` (`L130-136`): `phiCut_compl_eq_of_partition`,
  `phiCut_compl_eq_of_partition_of_connected`.
* `Lemma 5` (`L140-152`): `not_isLoopAt_of_degree_three`,
  `ncard_edgeCut_singleton_eq_three`, `valuation_eq_one_or_neg_one_of_degree_three`,
  `valuation_eq_neg_one_of_not_mem_adj`, `valuation_eq_one_of_mem_adj`.
* `Lemma 6` (`L155-159`): `phiCut_sdiff_eq_of_swap`, `phiCut_union_eq_of_swap`,
  `phiCut_sdiff_eq_of_half_inter`, `phiCut_union_eq_of_half_inter`.
* `Lemma 7` (`L162-170`): `ncard_edgeCut_ge_of_four_lt_phiCut`.
-/

public section

namespace Papers.arxiv_2109_02921

open Finset Set Graph
open scoped Graph Sym2

universe u v

/-! ### Missing Total-Sum Condition on `goldberg.tex` Lines 89--95 and Sharp Repair -/

section ErratumAndRepair

/-- The literal balanced-valuation predicate from `goldberg.tex:89-93`, omitting `b(V(G)) = 0`. -/
structure IsLiteralBalancedValuation {α : Type u} {β : Type v} (G : Graph α β)
    [Finite V(G)] [Finite E(G)] (b : α → ℤ) : Prop where
  /-- Subset cut bound `b(S) ≤ ∂(S)`. -/
  vertexSum_le_ncard_edgeCut : ∀ S : Set α, G.vertexSum b S ≤ ((G.edgeCut S).ncard : ℤ)
  /-- Vertex parity `b(v) ≡ ∂({v}) (mod 2)`. -/
  modEq_ncard_edgeCut_singleton :
    ∀ v ∈ V(G), Int.ModEq 2 (b v) ((G.edgeCut {v}).ncard : ℤ)

/-- The literal orientable balanced-valuation predicate from `goldberg.tex:95`. -/
structure IsLiteralOrientableBalancedValuation {α : Type u} {β : Type v} (G : Graph α β)
    [Finite V(G)] [Finite E(G)] (b : α → ℤ) : Prop extends IsLiteralBalancedValuation G b where
  /-- Strict cut bound `b(S) < ∂(S)` for nonempty cuts. -/
  vertexSum_lt_ncard_edgeCut :
    ∀ S : Set α, (G.edgeCut S).Nonempty → G.vertexSum b S < ((G.edgeCut S).ncard : ℤ)

/-- Sharp repair: a valuation is balanced in Jaeger's canonical sense iff it satisfies the literal
conditions of `goldberg.tex:89-93` together with `b(V(G)) = 0`. -/
theorem isBalancedValuation_iff_isLiteralBalancedValuation_and_vertexSum_vertexSet
    {α : Type u} {β : Type v} (G : Graph α β) [Finite V(G)] [Finite E(G)] (b : α → ℤ) :
    G.IsBalancedValuation b ↔
      IsLiteralBalancedValuation G b ∧ G.vertexSum b V(G) = 0 :=
  ⟨fun hb ↦ ⟨⟨hb.vertexSum_le_ncard_edgeCut, hb.modEq_ncard_edgeCut_singleton⟩,
      hb.vertexSum_vertexSet⟩,
    fun ⟨hlit, hzero⟩ ↦ ⟨hzero, hlit.vertexSum_le_ncard_edgeCut,
      hlit.modEq_ncard_edgeCut_singleton⟩⟩

private theorem k4_edgeCut_ncard (S : Set (Fin 4)) [DecidablePred (· ∈ S)] :
    ((Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 4))).edgeCut S).ncard =
      ((Finset.univ.filter fun x : Fin 4 ↦ x ∈ S).card) *
        (4 - (Finset.univ.filter fun x : Fin 4 ↦ x ∈ S).card) := by
  classical
  let K₄ := Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 4))
  let P := Finset.univ.filter fun p : Fin 4 × Fin 4 ↦ p.1 ∈ S ∧ p.2 ∉ S
  have hcardP : P.card =
      (Finset.univ.filter fun x : Fin 4 ↦ x ∈ S).card *
        (4 - (Finset.univ.filter fun x : Fin 4 ↦ x ∈ S).card) := by
    have hprod : P = (Finset.univ.filter fun x : Fin 4 ↦ x ∈ S) ×ˢ
        (Finset.univ.filter fun y : Fin 4 ↦ y ∉ S) := by
      ext ⟨x, y⟩; simp [P]
    rw [hprod, Finset.card_product]
    congr 1
    have hc : (Finset.univ.filter fun y : Fin 4 ↦ y ∉ S) =
        (Finset.univ.filter fun y : Fin 4 ↦ y ∈ S)ᶜ := by
      ext y; simp
    rw [hc, Finset.card_compl, Fintype.card_fin]
  rw [← hcardP, ← Set.ncard_coe_finset]
  refine (Set.ncard_congr (fun p _ ↦ s(p.1, p.2)) ?_ ?_ ?_).symm
  · rintro ⟨x, y⟩ hp
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, P] at hp
    have hne : x ≠ y := fun h ↦ hp.2 (h ▸ hp.1)
    exact mem_edgeCut_iff.mpr ⟨x, y, by simpa [K₄] using hne, hp.1, hp.2⟩
  · intro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ hp₁ hp₂ heq
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, P] at hp₁ hp₂
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact absurd hp₁.1 hp₂.2
  · intro e he
    obtain ⟨x, y, hxy, hxS, hyS⟩ := mem_edgeCut_iff.mp he
    have ⟨heq, _⟩ : e = s(x, y) ∧ ¬ e.IsDiag := by simpa [K₄] using hxy
    exact ⟨(x, y), by simp [P, hxS, hyS], heq.symm⟩

private theorem k4_vertexSum_neg_one (S : Set (Fin 4)) [DecidablePred (· ∈ S)] :
    (Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 4))).vertexSum (fun _ ↦ (-1 : ℤ)) S =
      -((Finset.univ.filter fun x : Fin 4 ↦ x ∈ S).card : ℤ) := by
  let := Fintype.ofFinite V(Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 4)))
  rw [Graph.vertexSum_def]
  have hbij : (∑ v : V(Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 4))) with v.1 ∈ S, (-1 : ℤ)) =
      ∑ _x ∈ (Finset.univ.filter fun x : Fin 4 ↦ x ∈ S), (-1 : ℤ) := by
    refine Finset.sum_bij (fun v _ ↦ v.1)
      (fun v hv ↦ by simpa using hv)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun x hx ↦ ⟨⟨x, Set.mem_univ _⟩, by simpa using hx, rfl⟩)
      fun _ _ ↦ rfl
  rw [hbij, Finset.sum_const, nsmul_eq_mul]
  ring

/-- Counterexample witnessing that `b_err = -1` on `K_4` satisfies
`IsLiteralOrientableBalancedValuation` from `goldberg.tex:89-95`. -/
theorem literalCounterexample_isLiteralOrientableBalancedValuation :
    let K₄ := Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 4))
    IsLiteralOrientableBalancedValuation K₄ (fun _ ↦ (-1 : ℤ)) := by
  classical
  refine ⟨⟨fun S ↦ ?_, fun v _ ↦ ?_⟩, fun S hne ↦ ?_⟩
  · rw [k4_vertexSum_neg_one, k4_edgeCut_ncard]
    omega
  · have hcard : (Finset.univ.filter fun x : Fin 4 ↦ x ∈ ({v} : Set (Fin 4))).card = 1 := by
      have hf : (Finset.univ.filter fun x : Fin 4 ↦ x ∈ ({v} : Set (Fin 4))) = {v} := by
        ext x; simp
      rw [hf, Finset.card_singleton]
    rw [k4_edgeCut_ncard, hcard]
    norm_num [Int.ModEq]
  · have hpos : 0 < ((Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 4))).edgeCut S).ncard :=
      (Set.ncard_pos
        ((Set.toFinite E(Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 4)))).subset
          Graph.edgeCut_subset_edgeSet)).mpr hne
    rw [k4_vertexSum_neg_one]
    have hle : (0 : ℤ) ≤ (Finset.univ.filter fun x : Fin 4 ↦ x ∈ S).card := Int.natCast_nonneg _
    omega

/-- Counterexample to `goldberg.tex:94` under the literal definition: `∂(V(K_4)) = 0` yet
`b_err(V(K_4)) = -4 ≠ 0`. -/
theorem literalCounterexample_refutes_vertexSum_zero :
    let K₄ := Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 4))
    let b_err : Fin 4 → ℤ := fun _ ↦ -1
    IsLiteralOrientableBalancedValuation K₄ b_err ∧
      K₄.edgeCut V(K₄) = ∅ ∧
      K₄.vertexSum b_err V(K₄) ≠ 0 := by
  classical
  intro K₄ b_err
  refine ⟨literalCounterexample_isLiteralOrientableBalancedValuation, K₄.edgeCut_vertexSet, ?_⟩
  rw [k4_vertexSum_neg_one]
  have hf : (Finset.univ.filter fun x : Fin 4 ↦ x ∈ V(K₄)) = Finset.univ := by
    ext x; simp [K₄]
  rw [hf, Finset.card_univ, Fintype.card_fin]
  decide

/-- Counterexample to `Lemma 2` under the literal definition: `-b_err` fails
literal balance and `φ(S, b_err) ≠ φ(V(K_4) \ S, -b_err)`. -/
theorem literalCounterexample_refutes_complement :
    let K₄ := Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 4))
    let b_err : Fin 4 → ℤ := fun _ ↦ -1
    IsLiteralOrientableBalancedValuation K₄ b_err ∧
      ¬ IsLiteralBalancedValuation K₄ (-b_err) ∧
      K₄.phiCut b_err ({0} : Set (Fin 4)) ≠
        K₄.phiCut (-b_err) (V(K₄) \ {0}) := by
  classical
  intro K₄ b_err
  refine ⟨literalCounterexample_isLiteralOrientableBalancedValuation, fun hneg ↦ ?_, ?_⟩
  · have hV := hneg.vertexSum_le_ncard_edgeCut V(K₄)
    rw [Graph.vertexSum_neg, K₄.edgeCut_vertexSet, Set.ncard_empty,
      k4_vertexSum_neg_one] at hV
    have hf : (Finset.univ.filter fun x : Fin 4 ↦ x ∈ V(K₄)) = Finset.univ := by
      ext x; simp [K₄]
    rw [hf, Finset.card_univ, Fintype.card_fin] at hV
    omega
  · have hc1 : (Finset.univ.filter fun x : Fin 4 ↦ x ∈ ({0} : Set (Fin 4))).card = 1 := by decide
    have hc3 : (Finset.univ.filter fun x : Fin 4 ↦ x ∈ (V(K₄) \ {0})).card = 3 := by
      have hf : (Finset.univ.filter fun x : Fin 4 ↦ x ∈ (V(K₄) \ {0})) =
          ({1, 2, 3} : Finset (Fin 4)) := by
        ext x; fin_cases x <;> simp [K₄]
      rw [hf]; decide
    have he1 : (K₄.edgeCut ({0} : Set (Fin 4))).ncard = 3 := by
      rw [k4_edgeCut_ncard, hc1]
    have he3 : (K₄.edgeCut (V(K₄) \ {0})).ncard = 3 := by
      rw [k4_edgeCut_ncard, hc3]
    have hv1 : K₄.vertexSum b_err ({0} : Set (Fin 4)) = -1 := by
      rw [k4_vertexSum_neg_one, hc1]; rfl
    have hv3 : K₄.vertexSum (-b_err) (V(K₄) \ {0}) = 3 := by
      rw [Graph.vertexSum_neg, k4_vertexSum_neg_one, hc3]; rfl
    simp only [Graph.phiCut_def, he1, he3, hv1, hv3]
    norm_num

/-- Counterexample to `Theorem 1` under the literal definition: `b_err` satisfies
`φ(S, b_err) ≤ 2` for all `S ⊑ K_4`, yet `K_4` admits no circular `2`-flow. -/
theorem literalCounterexample_refutes_bv :
    let K₄ := Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 4))
    let b_err : Fin 4 → ℤ := fun _ ↦ -1
    IsLiteralOrientableBalancedValuation K₄ b_err ∧
      (∀ S : Set (Fin 4), (K₄.edgeCut S).Nonempty → K₄.phiCut b_err S ≤ 2) ∧
      ¬ K₄.HasCircularFlow 2 := by
  classical
  intro K₄ b_err
  refine ⟨literalCounterexample_isLiteralOrientableBalancedValuation, fun S hne ↦ ?_, fun h2 ↦ ?_⟩
  · have hpos : 0 < (K₄.edgeCut S).ncard :=
      (Set.ncard_pos ((Set.toFinite E(K₄)).subset K₄.edgeCut_subset_edgeSet)).mpr hne
    rw [k4_edgeCut_ncard] at hpos
    set c := (Finset.univ.filter fun x : Fin 4 ↦ x ∈ S).card
    have hc_le : c ≤ 4 := by
      calc c ≤ Finset.univ.card := Finset.card_filter_le _ _
        _ = 4 := Fintype.card_fin 4
    have hphi : K₄.phiCut b_err S =
        (((c : ℝ) * (4 - (c : ℝ))) - (c : ℝ)) /
          (((c : ℝ) * (4 - (c : ℝ))) + (c : ℝ)) + 1 := by
      rw [Graph.phiCut_def, k4_edgeCut_ncard, k4_vertexSum_neg_one]
      simp only [c, Nat.cast_mul, Nat.cast_sub hc_le, Nat.cast_ofNat, Int.cast_neg,
        Int.cast_natCast]
      ring
    rw [hphi]
    interval_cases c <;> simp_all <;> norm_num
  · exact Graph.hasCircularFlow_k4_four_and_not_three.2 (h2.mono (by norm_num))

end ErratumAndRepair

/-! ### Balanced Valuation Theorem, Complement, Connectivity, Boundary, and Swap Lemmas -/

section SectionTwoLemmas

variable {α : Type u} {β : Type v} {G : Graph α β}

private theorem edgeCut_inter_vertexSet (G : Graph α β) (S : Set α) :
    G.edgeCut (S ∩ V(G)) = G.edgeCut S := by
  ext e
  simp only [mem_edgeCut_iff]
  refine ⟨fun ⟨u, v, huv, ⟨huS, _⟩, hv⟩ ↦ ⟨u, v, huv, huS, fun hvS ↦ hv ⟨hvS, huv.right_mem⟩⟩,
    fun ⟨u, v, huv, huS, hvS⟩ ↦ ⟨u, v, huv, ⟨huS, huv.left_mem⟩, fun ⟨hv, _⟩ ↦ hvS hv⟩⟩

/-- **Theorem 1** (`goldberg.tex:99-104`, repaired with `b(V(G)) = 0`): for `r ≥ 2`,
a finite multigraph `G` has a circular nowhere-zero `r`-flow iff it admits an orientable balanced
valuation `b` with `φ(S, b) ≤ r` for all `S ⊑ G`. -/
theorem balancedValuationTheorem_of_two_le [Finite V(G)] [Finite E(G)] {r : ℝ} (hr : 2 ≤ r) :
    G.HasCircularFlow r ↔
      ∃ b : α → ℤ, G.IsOrientableBalancedValuation b ∧
        ∀ S : Set α, (G.edgeCut S).Nonempty → G.phiCut b S ≤ r :=
  G.exists_hasCircularFlow_iff_exists_orientableBalancedValuation hr

/-- **Theorem 1 (loopless form, `r ≥ 1`)**. -/
theorem balancedValuationTheorem_of_loopless [Finite V(G)] [Finite E(G)] [G.Loopless]
    {r : ℝ} (hr : 1 ≤ r) :
    G.HasCircularFlow r ↔
      ∃ b : α → ℤ, G.IsOrientableBalancedValuation b ∧ G.valuationFlowNumber b ≤ r :=
  G.exists_hasCircularFlow_iff_exists_orientableBalancedValuation_of_loopless hr

/-- **Lemma 2 (cut-ratio part, `goldberg.tex:107-110`)**:
`φ(S, b) = φ(V(G) \ S, -b)`. -/
theorem phiCut_complement [Finite V(G)] [Finite E(G)] {b : α → ℤ}
    (hb : G.IsBalancedValuation b) (S : Set α) :
    G.phiCut b S = G.phiCut (-b) (V(G) \ S) := by
  have h := G.phiCut_vertexSum_vertexSet_zero (b := -b)
    (by rw [Graph.vertexSum_neg, hb.vertexSum_vertexSet, neg_zero]) S
  rw [neg_neg] at h
  exact h.symm

/-- **Lemma 2 (valuation flow number part, `goldberg.tex:107-110`)**:
`φ(b) = φ(-b)`. -/
theorem valuationFlowNumber_neg_eq [Finite V(G)] [Finite E(G)] {b : α → ℤ}
    (hb : G.IsBalancedValuation b) :
    G.valuationFlowNumber (-b) = G.valuationFlowNumber b :=
  G.valuationFlowNumber_neg hb.vertexSum_vertexSet

/-- **Lemma 3 (`goldberg.tex:113-128`)**: if `S` attains `φ(S, b) = φ(b)` and
`S ∩ V(G)` partitions into nonempty cuts `A` and `B` with no edges between them, then
`φ(A, b) = φ(b)` and `φ(B, b) = φ(b)`. -/
theorem phiCut_eq_of_partition [Finite V(G)] [Finite E(G)] {b : α → ℤ}
    (hb : G.IsOrientableBalancedValuation b) {S A B : Set α}
    (hS_eq : G.phiCut b S = G.valuationFlowNumber b)
    (hAB_disj : Disjoint A B) (hAB_union : A ∪ B = S ∩ V(G))
    (hno : ∀ e x y, G.IsLink e x y → x ∈ A → y ∈ B → False)
    (hA : (G.edgeCut A).Nonempty) (hB : (G.edgeCut B).Nonempty) :
    G.phiCut b A = G.valuationFlowNumber b ∧ G.phiCut b B = G.valuationFlowNumber b := by
  have hcut_disj : Disjoint (G.edgeCut A) (G.edgeCut B) := by
    rw [Set.disjoint_left]
    intro e heA heB
    obtain ⟨x, y, hxy, hxA, _⟩ := mem_edgeCut_iff.mp heA
    rcases hxy.mem_edgeCut_iff.mp heB with ⟨hxB, -⟩ | ⟨hyB, -⟩
    · exact Set.disjoint_left.mp hAB_disj hxA hxB
    · exact hno e x y hxy hxA hyB
  have hcut_union : G.edgeCut S = G.edgeCut A ∪ G.edgeCut B := by
    rw [← edgeCut_inter_vertexSet G S, ← hAB_union]
    ext e
    simp only [mem_edgeCut_iff, mem_union]
    constructor
    · rintro ⟨x, y, hxy, hx | hx, hy⟩
      · exact .inl ⟨x, y, hxy, hx, fun h ↦ hy (.inl h)⟩
      · exact .inr ⟨x, y, hxy, hx, fun h ↦ hy (.inr h)⟩
    · rintro (⟨x, y, hxy, hxA, hyA⟩ | ⟨x, y, hxy, hxB, hyB⟩)
      · exact ⟨x, y, hxy, .inl hxA, by rintro (h | h); exacts [hyA h, hno e x y hxy hxA h]⟩
      · exact ⟨x, y, hxy, .inr hxB,
          by rintro (h | h); exacts [hno e y x hxy.symm h hxB, hyB h]⟩
  have hnc_add : (G.edgeCut S).ncard = (G.edgeCut A).ncard + (G.edgeCut B).ncard := by
    rw [hcut_union]
    exact Set.ncard_union_eq hcut_disj
      ((Set.toFinite E(G)).subset G.edgeCut_subset_edgeSet)
      ((Set.toFinite E(G)).subset G.edgeCut_subset_edgeSet)
  have hsum_add : G.vertexSum b S = G.vertexSum b A + G.vertexSum b B := by
    rw [← G.vertexSum_inter_vertexSet b S, ← hAB_union]
    exact G.vertexSum_union_disjoint b
      (hAB_disj.mono inter_subset_left inter_subset_left)
  have hqA : 0 < ((G.edgeCut A).ncard : ℝ) - (G.vertexSum b A : ℝ) := by
    have : (G.vertexSum b A : ℝ) < ((G.edgeCut A).ncard : ℝ) := by
      exact_mod_cast hb.vertexSum_lt_ncard_edgeCut A hA
    linarith
  have hqB : 0 < ((G.edgeCut B).ncard : ℝ) - (G.vertexSum b B : ℝ) := by
    have : (G.vertexSum b B : ℝ) < ((G.edgeCut B).ncard : ℝ) := by
      exact_mod_cast hb.vertexSum_lt_ncard_edgeCut B hB
    linarith
  have hphiA := (G.phiCut_le_iff hb hA (r := G.valuationFlowNumber b)).mp
    (G.phiCut_le_valuationFlowNumber b hA)
  have hphiB := (G.phiCut_le_iff hb hB (r := G.valuationFlowNumber b)).mp
    (G.phiCut_le_valuationFlowNumber b hB)
  have hS_ne : (G.edgeCut S).Nonempty := by
    rw [hcut_union]; exact hA.inl
  have hphiS := (G.phiCut_le_iff hb hS_ne (r := G.valuationFlowNumber b)).mp hS_eq.le
  have hphiS_ge : ((G.valuationFlowNumber b) - 1) *
      (((G.edgeCut S).ncard : ℝ) - (G.vertexSum b S : ℝ)) ≤
      ((G.edgeCut S).ncard : ℝ) + (G.vertexSum b S : ℝ) := by
    have hdenS : 0 < ((G.edgeCut S).ncard : ℝ) - (G.vertexSum b S : ℝ) := by
      have : (G.vertexSum b S : ℝ) < ((G.edgeCut S).ncard : ℝ) := by
        exact_mod_cast hb.vertexSum_lt_ncard_edgeCut S hS_ne
      linarith
    have hge : G.valuationFlowNumber b ≤ G.phiCut b S := hS_eq.symm.le
    rw [Graph.phiCut_def, ← sub_le_iff_le_add] at hge
    exact (le_div_iff₀ hdenS).mp hge
  have hncR : ((G.edgeCut S).ncard : ℝ) =
      ((G.edgeCut A).ncard : ℝ) + ((G.edgeCut B).ncard : ℝ) := by exact_mod_cast hnc_add
  have hsumR : (G.vertexSum b S : ℝ) =
      (G.vertexSum b A : ℝ) + (G.vertexSum b B : ℝ) := by exact_mod_cast hsum_add
  rw [hncR, hsumR] at hphiS hphiS_ge
  have hEqA : ((G.edgeCut A).ncard : ℝ) + (G.vertexSum b A : ℝ) =
      (G.valuationFlowNumber b - 1) *
        (((G.edgeCut A).ncard : ℝ) - (G.vertexSum b A : ℝ)) := by linarith
  have hEqB : ((G.edgeCut B).ncard : ℝ) + (G.vertexSum b B : ℝ) =
      (G.valuationFlowNumber b - 1) *
        (((G.edgeCut B).ncard : ℝ) - (G.vertexSum b B : ℝ)) := by linarith
  refine ⟨?_, ?_⟩
  · rw [Graph.phiCut_def, ← eq_sub_iff_add_eq, div_eq_iff hqA.ne']; linarith
  · rw [Graph.phiCut_def, ← eq_sub_iff_add_eq, div_eq_iff hqB.ne']; linarith

/-- Connected-graph form of **Lemma 3**: nonempty disjoint `A, B ⊆ V(G)`
partitioning `S ∩ V(G)` with `(G.edgeCut S).Nonempty` automatically have nonempty cuts. -/
theorem phiCut_eq_of_partition_of_connected [Finite V(G)] [Finite E(G)] (hG : G.Connected)
    {b : α → ℤ} (hb : G.IsOrientableBalancedValuation b) {S A B : Set α}
    (_hS : (G.edgeCut S).Nonempty) (hS_eq : G.phiCut b S = G.valuationFlowNumber b)
    (hA_sub : A ⊆ V(G)) (hB_sub : B ⊆ V(G)) (hA_ne : A.Nonempty) (hB_ne : B.Nonempty)
    (hAB_disj : Disjoint A B) (hAB_union : A ∪ B = S ∩ V(G))
    (hno : ∀ e x y, G.IsLink e x y → x ∈ A → y ∈ B → False) :
    G.phiCut b A = G.valuationFlowNumber b ∧ G.phiCut b B = G.valuationFlowNumber b := by
  obtain ⟨a, ha⟩ := hA_ne
  obtain ⟨b₀, hb₀⟩ := hB_ne
  have hA_cut : (G.edgeCut A).Nonempty :=
    (hG.reachable (hA_sub ha) (hB_sub hb₀)).edgeCut_nonempty ha
      (Set.disjoint_left.mp hAB_disj.symm hb₀)
  have hB_cut : (G.edgeCut B).Nonempty :=
    (hG.reachable (hB_sub hb₀) (hA_sub ha)).edgeCut_nonempty hb₀
      (Set.disjoint_left.mp hAB_disj ha)
  exact phiCut_eq_of_partition hb hS_eq hAB_disj hAB_union hno hA_cut hB_cut

/-- **Lemma 4 (`goldberg.tex:130-136`)**:
dual partition statement on `V(G) \ S`. -/
theorem phiCut_compl_eq_of_partition [Finite V(G)] [Finite E(G)] {b : α → ℤ}
    (hb : G.IsOrientableBalancedValuation b) {S A B : Set α}
    (hS_eq : G.phiCut b S = G.valuationFlowNumber b)
    (hAB_disj : Disjoint A B) (hAB_union : A ∪ B = V(G) \ S)
    (hno : ∀ e x y, G.IsLink e x y → x ∈ A → y ∈ B → False)
    (hA : (G.edgeCut A).Nonempty) (hB : (G.edgeCut B).Nonempty) :
    G.phiCut b (V(G) \ A) = G.valuationFlowNumber b ∧
      G.phiCut b (V(G) \ B) = G.valuationFlowNumber b := by
  have hnegS : G.phiCut (-b) (V(G) \ S) = G.valuationFlowNumber (-b) := by
    rw [← phiCut_complement hb.isBalancedValuation S,
      valuationFlowNumber_neg_eq hb.isBalancedValuation, hS_eq]
  have hAB' : A ∪ B = (V(G) \ S) ∩ V(G) := by
    rw [hAB_union, inter_eq_left.mpr sdiff_subset]
  obtain ⟨h1, h2⟩ := phiCut_eq_of_partition hb.neg hnegS hAB_disj hAB' hno hA hB
  rw [G.phiCut_vertexSum_vertexSet_zero hb.isBalancedValuation.vertexSum_vertexSet A,
    G.phiCut_vertexSum_vertexSet_zero hb.isBalancedValuation.vertexSum_vertexSet B,
    ← valuationFlowNumber_neg_eq hb.isBalancedValuation]
  exact ⟨h1, h2⟩

/-- Connected-graph form of **Lemma 4**. -/
theorem phiCut_compl_eq_of_partition_of_connected [Finite V(G)] [Finite E(G)] (hG : G.Connected)
    {b : α → ℤ} (hb : G.IsOrientableBalancedValuation b) {S A B : Set α}
    (_hS : (G.edgeCut S).Nonempty) (hS_eq : G.phiCut b S = G.valuationFlowNumber b)
    (hA_ne : A.Nonempty) (hB_ne : B.Nonempty)
    (hAB_disj : Disjoint A B) (hAB_union : A ∪ B = V(G) \ S)
    (hno : ∀ e x y, G.IsLink e x y → x ∈ A → y ∈ B → False) :
    G.phiCut b (V(G) \ A) = G.valuationFlowNumber b ∧
      G.phiCut b (V(G) \ B) = G.valuationFlowNumber b := by
  have hA_sub : A ⊆ V(G) := fun x hx ↦ (hAB_union ▸ Set.mem_union_left B hx).1
  have hB_sub : B ⊆ V(G) := fun x hx ↦ (hAB_union ▸ Set.mem_union_right A hx).1
  obtain ⟨a, ha⟩ := hA_ne
  obtain ⟨b₀, hb₀⟩ := hB_ne
  have hA_cut : (G.edgeCut A).Nonempty :=
    (hG.reachable (hA_sub ha) (hB_sub hb₀)).edgeCut_nonempty ha
      (Set.disjoint_left.mp hAB_disj.symm hb₀)
  have hB_cut : (G.edgeCut B).Nonempty :=
    (hG.reachable (hB_sub hb₀) (hA_sub ha)).edgeCut_nonempty hb₀
      (Set.disjoint_left.mp hAB_disj ha)
  exact phiCut_compl_eq_of_partition hb hS_eq hAB_disj hAB_union hno hA_cut hB_cut

/-- A degree-3 vertex in a multigraph admitting an orientable balanced valuation cannot carry a
loop (as the remaining edge would be a bridge). -/
theorem not_isLoopAt_of_degree_three [Finite V(G)] [Finite E(G)] {b : α → ℤ}
    (hb : G.IsOrientableBalancedValuation b) {v : α} (hdeg : G.degree v = 3) (e : β) :
    ¬ G.IsLoopAt e v := by
  intro hl
  have hv : v ∈ V(G) := hl.vertex_mem
  have hsum := G.sum_degree_eq_two_mul_ncard_induce_add_ncard_edgeCut
    (S := ({v} : Finset α)) (by simpa using hv)
  simp only [Finset.coe_singleton, Finset.sum_singleton] at hsum
  have heE : e ∈ E(G.induce ({v} : Set α)) := by
    rw [edgeSet_induce]; exact ⟨v, v, hl, rfl, rfl⟩
  have hind_pos : 0 < E(G.induce ({v} : Set α)).ncard :=
    (Set.ncard_pos ((Set.toFinite E(G)).subset (by
      intro x hx; rw [edgeSet_induce] at hx; obtain ⟨_, _, hxy, _⟩ := hx; exact hxy.edge_mem))).mpr
      ⟨e, heE⟩
  have hcut_eq : (G.edgeCut {v}).ncard = 1 := by omega
  obtain ⟨f, hf⟩ := Set.ncard_eq_one.mp hcut_eq
  have hbr : G.IsBridge f := isEdgeCut_iff.mpr ⟨{v}, hf⟩
  exact hb.not_isBridge hbr

/-- A degree-3 vertex in a multigraph admitting an orientable balanced valuation has singleton
edge cut of size `3`. -/
theorem ncard_edgeCut_singleton_eq_three [Finite V(G)] [Finite E(G)] {b : α → ℤ}
    (hb : G.IsOrientableBalancedValuation b) {v : α} (hv : v ∈ V(G)) (hdeg : G.degree v = 3) :
    (G.edgeCut {v}).ncard = 3 := by
  have hsum := G.sum_degree_eq_two_mul_ncard_induce_add_ncard_edgeCut
    (S := ({v} : Finset α)) (by simpa using hv)
  simp only [Finset.coe_singleton, Finset.sum_singleton] at hsum
  have hind0 : E(G.induce ({v} : Set α)) = ∅ := by
    ext e
    simp only [edgeSet_induce, Set.mem_ofPred_eq, mem_empty_iff_false, iff_false]
    rintro ⟨x, y, hxy, hx, hy⟩
    rw [Set.mem_singleton_iff] at hx hy
    subst hx hy
    exact not_isLoopAt_of_degree_three hb hdeg e hxy
  rw [hind0, Set.ncard_empty, mul_zero, zero_add] at hsum
  omega

/-- Every degree-3 vertex under an orientable balanced valuation satisfies `b v = 1` (white) or
`b v = -1` (black). -/
theorem valuation_eq_one_or_neg_one_of_degree_three [Finite V(G)] [Finite E(G)] {b : α → ℤ}
    (hb : G.IsOrientableBalancedValuation b) {v : α} (hv : v ∈ V(G)) (hdeg : G.degree v = 3) :
    b v = 1 ∨ b v = -1 := by
  have hcut : (G.edgeCut {v}).ncard = 3 := ncard_edgeCut_singleton_eq_three hb hv hdeg
  have hlt1 : G.vertexSum b {v} < 3 := by
    have := hb.vertexSum_lt_ncard_edgeCut {v}
      ((Set.ncard_pos ((Set.toFinite E(G)).subset G.edgeCut_subset_edgeSet)).mp (by omega))
    omega
  have hlt2 : G.vertexSum (-b) {v} < 3 := by
    have := hb.neg.vertexSum_lt_ncard_edgeCut {v}
      ((Set.ncard_pos ((Set.toFinite E(G)).subset G.edgeCut_subset_edgeSet)).mp (by omega))
    omega
  rw [Graph.vertexSum_singleton b hv] at hlt1
  rw [Graph.vertexSum_neg, Graph.vertexSum_singleton b hv] at hlt2
  have hmod := hb.isBalancedValuation.modEq_ncard_edgeCut_singleton v hv
  rw [hcut, Int.ModEq] at hmod
  omega

private theorem ncard_symmDiff_eq {γ : Type*} {A B : Set γ} (hA : A.Finite) (hB : B.Finite) :
    (symmDiff A B).ncard + 2 * (A ∩ B).ncard = A.ncard + B.ncard := by
  have h1 : (A ∩ B).ncard + (A \ B).ncard = A.ncard :=
    Set.ncard_inter_add_ncard_sdiff_eq_ncard A B hA
  have h2 : (B ∩ A).ncard + (B \ A).ncard = B.ncard :=
    Set.ncard_inter_add_ncard_sdiff_eq_ncard B A hB
  rw [Set.inter_comm B A] at h2
  have hd : Disjoint (A \ B) (B \ A) := disjoint_sdiff_sdiff
  have hu : (symmDiff A B).ncard = (A \ B).ncard + (B \ A).ncard := by
    rw [symmDiff_def]
    exact Set.ncard_union_eq hd (hA.subset Set.sdiff_subset) (hB.subset Set.sdiff_subset)
  omega

/-- **Lemma 5 (outside `S` part, `goldberg.tex:140-152`)**: if `φ(S, b) = φ(b) > 3`,
any degree-3 vertex in `V(G) \ S` adjacent to a vertex in `S` satisfies `b v = -1` (black). -/
theorem valuation_eq_neg_one_of_not_mem_adj [Finite V(G)] [Finite E(G)] {b : α → ℤ}
    (hb : G.IsOrientableBalancedValuation b) {S : Set α}
    (hS : (G.edgeCut S).Nonempty) (hS_eq : G.phiCut b S = G.valuationFlowNumber b)
    (h3 : 3 < G.valuationFlowNumber b) {v : α} (hvV : v ∈ V(G)) (hvS : v ∉ S)
    (hdeg : G.degree v = 3) (hadj : ∃ u ∈ S, G.Adj u v) :
    b v = -1 := by
  rcases valuation_eq_one_or_neg_one_of_degree_three hb hvV hdeg with hwhite | hblack
  · exfalso
    obtain ⟨u, huS, e₀, he₀⟩ := hadj
    have hfinE := Set.toFinite E(G)
    have hcutv : (G.edgeCut {v}).ncard = 3 := ncard_edgeCut_singleton_eq_three hb hvV hdeg
    set k := (G.edgeCut S ∩ G.edgeCut {v}).ncard
    have he₀F : e₀ ∈ G.edgeCut S ∩ G.edgeCut {v} :=
      ⟨mem_edgeCut_iff.mpr ⟨u, v, he₀, huS, hvS⟩,
        mem_edgeCut_iff.mpr ⟨v, u, he₀.symm, rfl, fun h ↦ hvS (h ▸ huS)⟩⟩
    have hk_pos : 1 ≤ k :=
      (Set.ncard_pos (hfinE.subset (inter_subset_left.trans G.edgeCut_subset_edgeSet))).mpr
        ⟨e₀, he₀F⟩
    have hk_le : k ≤ 3 := by
      rw [← hcutv]
      exact Set.ncard_le_ncard inter_subset_right (hfinE.subset G.edgeCut_subset_edgeSet)
    have hsymm : symmDiff S {v} = S ∪ {v} := by
      ext x
      simp only [Set.mem_symmDiff, Set.mem_union, Set.mem_singleton_iff]
      constructor
      · rintro (⟨hx, _⟩ | ⟨rfl, _⟩); exacts [.inl hx, .inr rfl]
      · rintro (hx | rfl); exacts [.inl ⟨hx, fun h ↦ hvS (h ▸ hx)⟩, .inr ⟨rfl, hvS⟩]
    have hnc_union : (G.edgeCut (S ∪ {v})).ncard + 2 * k = (G.edgeCut S).ncard + 3 := by
      rw [← hsymm, G.edgeCut_symmDiff, ← hcutv]
      exact ncard_symmDiff_eq (hfinE.subset G.edgeCut_subset_edgeSet)
        (hfinE.subset G.edgeCut_subset_edgeSet)
    have hsum_union : G.vertexSum b (S ∪ {v}) = G.vertexSum b S + 1 := by
      have hdisj : Disjoint (S ∩ V(G)) (({v} : Set α) ∩ V(G)) := by
        rw [Set.disjoint_left]
        rintro x ⟨hxS, _⟩ ⟨hx, _⟩
        exact hvS (hx ▸ hxS)
      rw [G.vertexSum_union_disjoint b hdisj, G.vertexSum_singleton b hvV, hwhite]
    have hq_pos : 0 < ((G.edgeCut S).ncard : ℤ) - G.vertexSum b S := by
      have := hb.vertexSum_lt_ncard_edgeCut S hS
      omega
    have hq_even : Even (((G.edgeCut S).ncard : ℤ) - G.vertexSum b S) :=
      hb.isBalancedValuation.even_ncard_edgeCut_sub_vertexSum S
    have hq_ge2 : 2 ≤ ((G.edgeCut S).ncard : ℤ) - G.vertexSum b S := by
      rcases hq_even with ⟨t, ht⟩; omega
    have hp_gt_2q : 2 * (((G.edgeCut S).ncard : ℝ) - (G.vertexSum b S : ℝ)) <
        ((G.edgeCut S).ncard : ℝ) + (G.vertexSum b S : ℝ) := by
      have hden : 0 < ((G.edgeCut S).ncard : ℝ) - (G.vertexSum b S : ℝ) := by exact_mod_cast hq_pos
      have hphi3 : 3 < G.phiCut b S := hS_eq.symm ▸ h3
      rw [Graph.phiCut_def, ← sub_lt_iff_lt_add, lt_div_iff₀ hden] at hphi3
      linarith
    have hcutS_ge4 : 4 ≤ (G.edgeCut S).ncard := by
      have h1 : 2 * (((G.edgeCut S).ncard : ℤ) - G.vertexSum b S) <
          ((G.edgeCut S).ncard : ℤ) + G.vertexSum b S := by exact_mod_cast hp_gt_2q
      omega
    have hSv_ne : (G.edgeCut (S ∪ {v})).Nonempty :=
      (Set.ncard_pos (hfinE.subset G.edgeCut_subset_edgeSet)).mp (by omega)
    have hle := G.phiCut_le_valuationFlowNumber b hSv_ne
    rw [← hS_eq] at hle
    have hden' : 0 < ((G.edgeCut (S ∪ {v})).ncard : ℝ) - (G.vertexSum b (S ∪ {v}) : ℝ) := by
      have : (G.vertexSum b (S ∪ {v}) : ℝ) < ((G.edgeCut (S ∪ {v})).ncard : ℝ) := by
        exact_mod_cast hb.vertexSum_lt_ncard_edgeCut (S ∪ {v}) hSv_ne
      linarith
    have hden : 0 < ((G.edgeCut S).ncard : ℝ) - (G.vertexSum b S : ℝ) := by exact_mod_cast hq_pos
    rw [Graph.phiCut_def, Graph.phiCut_def, add_le_add_iff_right, div_le_div_iff₀ hden' hden]
      at hle
    have hncR : ((G.edgeCut (S ∪ {v})).ncard : ℝ) =
        ((G.edgeCut S).ncard : ℝ) + 3 - 2 * (k : ℝ) := by
      have hZ : ((G.edgeCut (S ∪ {v})).ncard : ℤ) = ((G.edgeCut S).ncard : ℤ) + 3 - 2 * k := by
        omega
      exact_mod_cast hZ
    have hsumR : (G.vertexSum b (S ∪ {v}) : ℝ) = (G.vertexSum b S : ℝ) + 1 := by
      exact_mod_cast hsum_union
    rw [hncR, hsumR] at hle
    interval_cases k <;> norm_num at hle <;> nlinarith
  · exact hblack

/-- **Lemma 5 (inside `S` part, `goldberg.tex:140-152`)**: if `φ(S, b) = φ(b) > 3`,
any degree-3 vertex in `S ∩ V(G)` adjacent to a vertex in `V(G) \ S` satisfies `b v = 1` (white). -/
theorem valuation_eq_one_of_mem_adj [Finite V(G)] [Finite E(G)] {b : α → ℤ}
    (hb : G.IsOrientableBalancedValuation b) {S : Set α}
    (hS : (G.edgeCut S).Nonempty) (hS_eq : G.phiCut b S = G.valuationFlowNumber b)
    (h3 : 3 < G.valuationFlowNumber b) {v : α} (hvV : v ∈ V(G)) (hvS : v ∈ S)
    (hdeg : G.degree v = 3) (hadj : ∃ u ∈ V(G) \ S, G.Adj u v) :
    b v = 1 := by
  have hS' : (G.edgeCut (V(G) \ S)).Nonempty := by simpa [G.edgeCut_vertexSet_diff] using hS
  have hS'_eq : G.phiCut (-b) (V(G) \ S) = G.valuationFlowNumber (-b) := by
    rw [← phiCut_complement hb.isBalancedValuation S,
      valuationFlowNumber_neg_eq hb.isBalancedValuation, hS_eq]
  have h3' : 3 < G.valuationFlowNumber (-b) := by
    rwa [valuationFlowNumber_neg_eq hb.isBalancedValuation]
  have hneg : (-b) v = -1 :=
    valuation_eq_neg_one_of_not_mem_adj hb.neg hS' hS'_eq h3' hvV (fun h ↦ h.2 hvS) hdeg
      (let ⟨u, hu, huadj⟩ := hadj; ⟨u, ⟨hu.1, hu.2⟩, huadj⟩)
  change -b v = -1 at hneg
  omega

/-- Edge-cut invariance under swapping a subset `T` whose cut meets `G.edgeCut S` in half of its
edges (`2 * (G.edgeCut S ∩ G.edgeCut T).ncard = (G.edgeCut T).ncard`). -/
theorem ncard_edgeCut_symmDiff_eq_of_half_inter [Finite E(G)] (S T : Set α)
    (hhalf : 2 * (G.edgeCut S ∩ G.edgeCut T).ncard = (G.edgeCut T).ncard) :
    (G.edgeCut (symmDiff S T)).ncard = (G.edgeCut S).ncard := by
  have hfinE := Set.toFinite E(G)
  have h := ncard_symmDiff_eq (hfinE.subset G.edgeCut_subset_edgeSet)
    (hfinE.subset G.edgeCut_subset_edgeSet) (A := G.edgeCut S) (B := G.edgeCut T)
  rw [← G.edgeCut_symmDiff] at h
  omega

/-- **Lemma 6 (half-intersection form, removing `T ⊆ S`)**: if `b(T) = 0`, `T ⊆ S`,
and half the edges of `∂(T)` also cross `S`, then `∂(S \ T) = ∂(S)` and
`φ(S \ T, b) = φ(S, b)`. -/
theorem phiCut_sdiff_eq_of_half_inter [Finite V(G)] [Finite E(G)] {b : α → ℤ}
    {S T : Set α} (hS : (G.edgeCut S).Nonempty) (hbT : G.vertexSum b T = 0) (hTS : T ⊆ S)
    (hhalf : 2 * (G.edgeCut S ∩ G.edgeCut T).ncard = (G.edgeCut T).ncard) :
    (G.edgeCut (S \ T)).Nonempty ∧ G.phiCut b (S \ T) = G.phiCut b S := by
  have hsymm : symmDiff S T = S \ T := by
    ext x
    simp only [Set.mem_symmDiff, Set.mem_sdiff]
    exact ⟨by rintro (⟨hxS, hxT⟩ | ⟨hxT, hxS⟩); exacts [⟨hxS, hxT⟩, absurd (hTS hxT) hxS],
      fun ⟨hxS, hxT⟩ ↦ .inl ⟨hxS, hxT⟩⟩
  have hnc : (G.edgeCut (S \ T)).ncard = (G.edgeCut S).ncard := by
    rw [← hsymm]
    exact ncard_edgeCut_symmDiff_eq_of_half_inter S T hhalf
  have hne' : (G.edgeCut (S \ T)).Nonempty := by
    have hfin := (Set.toFinite E(G)).subset (G.edgeCut_subset_edgeSet (S := S \ T))
    rw [← Set.ncard_pos hfin, hnc]
    exact (Set.ncard_pos ((Set.toFinite E(G)).subset G.edgeCut_subset_edgeSet)).mpr hS
  have hsum' : G.vertexSum b (S \ T) = G.vertexSum b S := by
    rw [G.vertexSum_sdiff b hTS, hbT, sub_zero]
  exact ⟨hne', by simp only [Graph.phiCut_def, hnc, hsum']⟩

/-- **Lemma 6 (half-intersection form, adding `T ⊆ V(G) \ S`)**: if `b(T) = 0`,
`T ⊆ V(G) \ S`, and half the edges of `∂(T)` also cross `S`, then `∂(S ∪ T) = ∂(S)` and
`φ(S ∪ T, b) = φ(S, b)`. -/
theorem phiCut_union_eq_of_half_inter [Finite V(G)] [Finite E(G)] {b : α → ℤ}
    {S T : Set α} (hS : (G.edgeCut S).Nonempty) (hbT : G.vertexSum b T = 0)
    (hTS : T ⊆ V(G) \ S)
    (hhalf : 2 * (G.edgeCut S ∩ G.edgeCut T).ncard = (G.edgeCut T).ncard) :
    (G.edgeCut (S ∪ T)).Nonempty ∧ G.phiCut b (S ∪ T) = G.phiCut b S := by
  have hinter_eq : (symmDiff S T) ∩ V(G) = (S ∪ T) ∩ V(G) := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_symmDiff, Set.mem_union]
    refine ⟨fun ⟨hx, hxV⟩ ↦ ?_, fun ⟨hx, hxV⟩ ↦ ?_⟩
    · rcases hx with ⟨hxS, -⟩ | ⟨hxT, -⟩
      exacts [⟨.inl hxS, hxV⟩, ⟨.inr hxT, hxV⟩]
    · rcases hx with hxS | hxT
      · exact ⟨.inl ⟨hxS, fun hxT ↦ (hTS hxT).2 hxS⟩, hxV⟩
      · exact ⟨.inr ⟨hxT, (hTS hxT).2⟩, hxV⟩
  have hcut_eq : G.edgeCut (S ∪ T) = G.edgeCut (symmDiff S T) := by
    rw [← edgeCut_inter_vertexSet G (S ∪ T), ← hinter_eq, edgeCut_inter_vertexSet]
  have hnc : (G.edgeCut (S ∪ T)).ncard = (G.edgeCut S).ncard := by
    rw [hcut_eq]
    exact ncard_edgeCut_symmDiff_eq_of_half_inter S T hhalf
  have hne' : (G.edgeCut (S ∪ T)).Nonempty := by
    have hfin := (Set.toFinite E(G)).subset (G.edgeCut_subset_edgeSet (S := S ∪ T))
    rw [← Set.ncard_pos hfin, hnc]
    exact (Set.ncard_pos ((Set.toFinite E(G)).subset G.edgeCut_subset_edgeSet)).mpr hS
  have hdisj : Disjoint (S ∩ V(G)) (T ∩ V(G)) := by
    rw [Set.disjoint_left]
    rintro x ⟨hxS, _⟩ ⟨hxT, _⟩
    exact (hTS hxT).2 hxS
  have hsum' : G.vertexSum b (S ∪ T) = G.vertexSum b S := by
    rw [G.vertexSum_union_disjoint b hdisj, hbT, add_zero]
  exact ⟨hne', by simp only [Graph.phiCut_def, hnc, hsum']⟩

/-- **Lemma 6 (removing `T ⊆ S`, `goldberg.tex:155-159`)**: literal statement in
terms of the edges of `∂(T)` whose outside endpoint lies in `S`. -/
theorem phiCut_sdiff_eq_of_swap [Finite V(G)] [Finite E(G)] {b : α → ℤ}
    {S T : Set α} (hS : (G.edgeCut S).Nonempty) (hbT : G.vertexSum b T = 0) (hTS : T ⊆ S)
    (hhalf : 2 * {e ∈ G.edgeCut T | ∃ u v, G.IsLink e u v ∧ u ∈ T ∧ v ∉ T ∧ v ∈ S}.ncard =
      (G.edgeCut T).ncard) :
    (G.edgeCut (S \ T)).Nonempty ∧ G.phiCut b (S \ T) = G.phiCut b S := by
  let A := {e ∈ G.edgeCut T | ∃ u v, G.IsLink e u v ∧ u ∈ T ∧ v ∉ T ∧ v ∈ S}
  have hpart : G.edgeCut T = A ∪ (G.edgeCut S ∩ G.edgeCut T) := by
    ext e
    simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq, A]
    constructor
    · intro heT
      obtain ⟨u, v, huv, huT, hvT⟩ := mem_edgeCut_iff.mp heT
      by_cases hvS : v ∈ S
      · exact .inl ⟨heT, u, v, huv, huT, hvT, hvS⟩
      · exact .inr ⟨mem_edgeCut_iff.mpr ⟨u, v, huv, hTS huT, hvS⟩, heT⟩
    · rintro (⟨heT, _⟩ | ⟨-, heT⟩); exacts [heT, heT]
  have hdisj : Disjoint A (G.edgeCut S ∩ G.edgeCut T) := by
    rw [Set.disjoint_left]
    rintro e ⟨-, u, v, huv, huT, -, hvS⟩ ⟨heS, -⟩
    rcases huv.mem_edgeCut_iff.mp heS with ⟨-, hv_not⟩ | ⟨-, hu_not⟩
    · exact hv_not hvS
    · exact hu_not (hTS huT)
  have hfinE := Set.toFinite E(G)
  have hnc_add : (G.edgeCut T).ncard = A.ncard + (G.edgeCut S ∩ G.edgeCut T).ncard := by
    conv_lhs => rw [hpart]
    exact Set.ncard_union_eq hdisj
      (hfinE.subset ((Set.sep_subset _ _).trans G.edgeCut_subset_edgeSet))
      (hfinE.subset (inter_subset_right.trans G.edgeCut_subset_edgeSet))
  have hhalf' : 2 * A.ncard = (G.edgeCut T).ncard := hhalf
  exact phiCut_sdiff_eq_of_half_inter hS hbT hTS (by omega)

/-- **Lemma 6 (adding `T ⊆ V(G) \ S`, `goldberg.tex:155-159`)**: literal statement in
terms of the edges of `∂(T)` whose outside endpoint lies in `S`. -/
theorem phiCut_union_eq_of_swap [Finite V(G)] [Finite E(G)] {b : α → ℤ}
    {S T : Set α} (hS : (G.edgeCut S).Nonempty) (hbT : G.vertexSum b T = 0) (hTS : T ⊆ V(G) \ S)
    (hhalf : 2 * {e ∈ G.edgeCut T | ∃ u v, G.IsLink e u v ∧ u ∈ T ∧ v ∉ T ∧ v ∈ S}.ncard =
      (G.edgeCut T).ncard) :
    (G.edgeCut (S ∪ T)).Nonempty ∧ G.phiCut b (S ∪ T) = G.phiCut b S := by
  have heq : {e ∈ G.edgeCut T | ∃ u v, G.IsLink e u v ∧ u ∈ T ∧ v ∉ T ∧ v ∈ S} =
      G.edgeCut S ∩ G.edgeCut T := by
    ext e
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
    constructor
    · rintro ⟨heT, u, v, huv, huT, -, hvS⟩
      exact ⟨mem_edgeCut_iff.mpr ⟨v, u, huv.symm, hvS, (hTS huT).2⟩, heT⟩
    · rintro ⟨heS, heT⟩
      obtain ⟨u, v, huv, huT, hvT⟩ := mem_edgeCut_iff.mp heT
      refine ⟨heT, u, v, huv, huT, hvT, ?_⟩
      rcases huv.mem_edgeCut_iff.mp heS with ⟨huS, -⟩ | ⟨hvS, -⟩
      · exact absurd huS (hTS huT).2
      · exact hvS
  rw [heq] at hhalf
  exact phiCut_union_eq_of_half_inter hS hbT hTS hhalf

/-- **Lemma 7 (`goldberg.tex:162-170`)**: if `4 < φ(S, b) < 4 + 1 / k` (`k > 0`),
then `∂(S) ≥ 4k + 5`. -/
theorem ncard_edgeCut_ge_of_four_lt_phiCut [Finite V(G)] [Finite E(G)] {b : α → ℤ}
    (hb : G.IsOrientableBalancedValuation b) {S : Set α} (hS : (G.edgeCut S).Nonempty)
    {k : ℕ} (hk : 0 < k) (h4 : 4 < G.phiCut b S) (hup : G.phiCut b S < 4 + 1 / (k : ℝ)) :
    4 * k + 5 ≤ (G.edgeCut S).ncard := by
  set p : ℤ := ((G.edgeCut S).ncard : ℤ) + G.vertexSum b S
  set q : ℤ := ((G.edgeCut S).ncard : ℤ) - G.vertexSum b S
  have hpR : (p : ℝ) = ((G.edgeCut S).ncard : ℝ) + (G.vertexSum b S : ℝ) := by simp [p]
  have hqR : (q : ℝ) = ((G.edgeCut S).ncard : ℝ) - (G.vertexSum b S : ℝ) := by simp [q]
  have hpeven : Even p := hb.isBalancedValuation.even_ncard_edgeCut_add_vertexSum S
  have hqeven : Even q := hb.isBalancedValuation.even_ncard_edgeCut_sub_vertexSum S
  have hqpos : 0 < q := by
    have := hb.vertexSum_lt_ncard_edgeCut S hS
    omega
  have hqposR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hqpos
  have hkposR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have h4' : 3 * (q : ℝ) < (p : ℝ) := by
    rw [Graph.phiCut_def, ← hpR, ← hqR] at h4
    have : 3 < (p : ℝ) / (q : ℝ) := by linarith
    rw [lt_div_iff₀ hqposR] at this
    linarith
  have hup' : (k : ℝ) * (p : ℝ) < ((3 * (k : ℝ) + 1) * (q : ℝ)) := by
    rw [Graph.phiCut_def, ← hpR, ← hqR] at hup
    have h1 : (p : ℝ) / (q : ℝ) < 3 + 1 / (k : ℝ) := by linarith
    rw [div_lt_iff₀ hqposR] at h1
    have h2 := mul_lt_mul_of_pos_left h1 hkposR
    have hkinv : (k : ℝ) * (1 / (k : ℝ)) = 1 := by field_simp [hkposR.ne']
    nlinarith
  have hp_gt : 3 * q < p := by exact_mod_cast h4'
  have hp_ge : 3 * q + 2 ≤ p := by
    rcases hpeven with ⟨a, ha⟩
    rcases hqeven with ⟨c, hc⟩
    omega
  have hkp_lt : (k : ℤ) * p < (3 * (k : ℤ) + 1) * q := by exact_mod_cast hup'
  have h2k_lt_q : 2 * (k : ℤ) < q := by
    have h1 : (k : ℤ) * (3 * q + 2) ≤ (k : ℤ) * p :=
      Int.mul_le_mul_of_nonneg_left hp_ge (Int.natCast_nonneg k)
    nlinarith
  have hq_ge : 2 * (k : ℤ) + 2 ≤ q := by
    rcases hqeven with ⟨c, hc⟩
    omega
  omega

end SectionTwoLemmas

end Papers.arxiv_2109_02921

