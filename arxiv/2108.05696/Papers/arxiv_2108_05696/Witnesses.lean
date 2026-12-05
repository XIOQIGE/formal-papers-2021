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

public import Papers.arxiv_2108_05696.IntegralityGap

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Joint Non-Vacuity Witnesses on Concrete Instances

This module provides unconditional, non-degenerate ground witnesses on intended-domain instances
confirming joint satisfiability of all main definitions, predicates, and headline theorems in
`Papers.arxiv_2108_05696`:

* `witness_complete_asymmetric`: A 4-vertex complete-graph instance (`Fin 4`, `α = 1/2`, `w = 2`)
  with distinct positive weights in `[1, 2]`, distinct negative weights in `[1, ∞)` (including
  weight `3 > w`), and a strictly fractional feasible LP solution (`0 < lpCost`), jointly
  instantiating `CCInstance.IsAsymmetric`, `IsFeasibleLP`, and `theorem_main`.
* `witness_bipartite_asymmetric`: A complete bipartite instance on `Fin 3 ⊕ Fin 3` (`α = 1/2`,
  `w = 2`) with distinct cross-bipartition positive/negative weights and a strictly fractional
  feasible LP solution, jointly instantiating `CCInstance.IsAsymmetricBipartite`, `IsFeasibleLP`,
  and `theorem_main_bipartite`.
* `witness_three_regular_expander`: Concrete 3-regular simple graph (`K₄` on `Fin 4`) proving
  `IsEdgeExpander` with exact degree `3` and expansion `2`.
* `witness_ground_truth_model`: Concrete Section 1.1 noisy-classifier parameters
  (`p⁺ = 3/10`, `q⁻ = 9/10`, `main.tex:325-326`) jointly instantiating
  `CCInstance.logLikelihood_eq_const_sub_clusteringCost` and `posWeight_gt_negWeight_of_lt_half`.
-/

namespace Papers.arxiv_2108_05696

public section

/-- Non-degenerate 4-vertex asymmetric instance (`α = 1/2`, `w = 2`):
positive path `0-1-2-3` with weights `2, 3/2, 1 ∈ [1, 2]` and negative non-edges `{0,2}, {1,3},
{0,3}` with weights `1, 2, 3 ∈ [1, ∞)`. -/
noncomputable def sampleCompleteInstance : CCInstance (Fin 4) where
  sign u v := decide ((u.val + 1 = v.val) ∨ (v.val + 1 = u.val))
  sign_symm u v := by simp only [or_comm]
  weight u v :=
    if u = v then 0
    else if (u.val = 0 ∧ v.val = 1) ∨ (u.val = 1 ∧ v.val = 0) then 2
    else if (u.val = 1 ∧ v.val = 2) ∨ (u.val = 2 ∧ v.val = 1) then 3 / 2
    else if (u.val = 2 ∧ v.val = 3) ∨ (u.val = 3 ∧ v.val = 2) then 1
    else if (u.val = 0 ∧ v.val = 3) ∨ (u.val = 3 ∧ v.val = 0) then 3
    else if (u.val = 1 ∧ v.val = 3) ∨ (u.val = 3 ∧ v.val = 1) then 2
    else 1
  weight_symm u v := by
    by_cases huv : u = v
    · subst huv; simp
    · have hvu : v ≠ u := Ne.symm huv
      simp only [huv, hvu, ↓reduceIte]
      split_ifs <;> first | rfl | omega
  weight_nonneg u v := by
    split_ifs <;> norm_num

/-- Joint non-vacuity witness for `CCInstance.IsAsymmetric`, `IsFeasibleLP`, and `theorem_main`
on a concrete 4-vertex graph with strictly fractional LP solution and strictly positive LP cost. -/
theorem witness_complete_asymmetric :
    let G := sampleCompleteInstance
    ∃ x : Fin 4 → Fin 4 → ℝ,
      G.IsAsymmetric (1 / 2) 2 ∧
      IsFeasibleLP x ∧
      0 < G.lpCost x ∧
      expectedAlgCost G (thresholdFn (1 / 2)) x ≤
        (3 + 2 * Real.log (1 / (1 / 2))) * G.lpCost x := by
  intro G
  let P4 : SimpleGraph (Fin 4) :=
    { Adj u v := (u.val + 1 = v.val) ∨ (v.val + 1 = u.val)
      symm := ⟨fun _ _ h ↦ h.symm⟩
      loopless := ⟨fun _ h ↦ by omega⟩ }
  let x := distLP P4 (1 / 3)
  have hG : G.IsAsymmetric (1 / 2) 2 :=
    { alpha_pos := by norm_num
      alpha_le_one := by norm_num
      scale_pos := by norm_num
      pos_weight_ge {u v} huv _ := by
        simp only [G, sampleCompleteInstance, huv, ↓reduceIte]
        split_ifs <;> norm_num
      pos_weight_le {u v} huv hpos := by
        have hpath : u.val + 1 = v.val ∨ v.val + 1 = u.val := by
          simpa [G, sampleCompleteInstance] using hpos
        simp only [G, sampleCompleteInstance, huv, ↓reduceIte]
        split_ifs <;> first | (norm_num; done) | (exfalso; omega)
      neg_weight_ge {u v} huv _ := by
        simp only [G, sampleCompleteInstance, huv, ↓reduceIte]
        split_ifs <;> norm_num }
  have hx : IsFeasibleLP x := isFeasibleLP_distLP P4 (by norm_num)
  have hlp_pos : 0 < G.lpCost x := by
    rw [← CCInstance.lpCostOn_univ, CCInstance.lpCostOn_eq]
    have h01_adj : P4.Adj 0 1 := Or.inl rfl
    have hx01 : x 0 1 = 1 / 3 := by
      dsimp only [x]
      rw [distLP_eq_min_of_adj h01_adj]
      norm_num
    have hterm : (0 : ℝ) <
        (if (0 : Fin 4) ≠ 1 then
          if G.sign 0 1 then G.weight 0 1 * x 0 1 else G.weight 0 1 * (1 - x 0 1)
        else 0) := by
      have hne : (0 : Fin 4) ≠ 1 := by decide
      have hs : G.sign 0 1 = true := by decide
      have hw : G.weight 0 1 = 2 := by simp [G, sampleCompleteInstance]
      simp only [hne, ne_eq, not_false_eq_true, ↓reduceIte, hs, hw, hx01]
      norm_num
    have hnn : ∀ u v : Fin 4, 0 ≤
        (if u ≠ v then
          if G.sign u v then G.weight u v * x u v else G.weight u v * (1 - x u v)
        else 0) := fun u v ↦ by
      split_ifs
      · exact mul_nonneg (G.weight_nonneg u v) (hx.nonneg u v)
      · exact mul_nonneg (G.weight_nonneg u v) (sub_nonneg.mpr (hx.le_one u v))
      · exact le_rfl
    have hinner : (if (0 : Fin 4) ≠ 1 then
          if G.sign 0 1 then G.weight 0 1 * x 0 1 else G.weight 0 1 * (1 - x 0 1)
        else 0) ≤
        ∑ v : Fin 4,
          if (0 : Fin 4) ≠ v then
            if G.sign 0 v then G.weight 0 v * x 0 v else G.weight 0 v * (1 - x 0 v)
          else 0 :=
      Finset.single_le_sum (fun v _ ↦ hnn 0 v) (Finset.mem_univ (1 : Fin 4))
    have houter : (∑ v : Fin 4,
          if (0 : Fin 4) ≠ v then
            if G.sign 0 v then G.weight 0 v * x 0 v else G.weight 0 v * (1 - x 0 v)
          else 0) ≤
        ∑ u : Fin 4, ∑ v : Fin 4,
          if u ≠ v then
            if G.sign u v then G.weight u v * x u v else G.weight u v * (1 - x u v)
          else 0 :=
      Finset.single_le_sum (fun u _ ↦ Finset.sum_nonneg fun v _ ↦ hnn u v)
        (Finset.mem_univ (0 : Fin 4))
    linarith only [hterm, hinner, houter]
  exact ⟨x, hG, hx, hlp_pos, theorem_main G hG hx⟩

/-- Non-degenerate complete bipartite asymmetric instance on `Fin 3 ⊕ Fin 3` (`α = 1/2`, `w = 2`):
matching edges `(inl i, inr i)` are positive (weights `2, 3/2, 1 ∈ [1, 2]`), non-matching
cross-edges are negative (weight `3` for `(0, 1)` and `1` elsewhere), and same-side pairs have
weight `0`. -/
noncomputable def sampleBipartiteInstance : CCInstance (Fin 3 ⊕ Fin 3) where
  sign a b :=
    match a, b with
    | .inl i, .inr j => decide (i = j)
    | .inr j, .inl i => decide (i = j)
    | _, _ => false
  sign_symm a b := by cases a <;> cases b <;> rfl
  weight a b :=
    match a, b with
    | .inl i, .inr j =>
        if i = j then (if i.val = 0 then 2 else if i.val = 1 then 3 / 2 else 1)
        else if i.val = 0 ∧ j.val = 1 then 3 else 1
    | .inr j, .inl i =>
        if i = j then (if i.val = 0 then 2 else if i.val = 1 then 3 / 2 else 1)
        else if i.val = 0 ∧ j.val = 1 then 3 else 1
    | _, _ => 0
  weight_symm a b := by cases a <;> cases b <;> rfl
  weight_nonneg a b := by
    cases a <;> cases b <;> dsimp only
    · norm_num
    · split_ifs <;> norm_num
    · split_ifs <;> norm_num
    · norm_num

/-- Joint non-vacuity witness for `CCInstance.IsAsymmetricBipartite`, `IsFeasibleLP`, and
`theorem_main_bipartite` on `Fin 3 ⊕ Fin 3` with strictly positive LP cost. -/
theorem witness_bipartite_asymmetric :
    let G := sampleBipartiteInstance
    ∃ x : (Fin 3 ⊕ Fin 3) → (Fin 3 ⊕ Fin 3) → ℝ,
      G.IsAsymmetricBipartite (1 / 2) 2 ∧
      IsFeasibleLP x ∧
      0 < G.lpCost x ∧
      expectedAlgCost G (bipartiteThresholdFn (1 / 2)) x ≤
        (5 + 2 * Real.log (1 / (1 / 2))) * G.lpCost x := by
  intro G
  let M3 : SimpleGraph (Fin 3 ⊕ Fin 3) :=
    { Adj a b := match a, b with
        | .inl i, .inr j => i = j
        | .inr j, .inl i => i = j
        | _, _ => False
      symm := ⟨fun a b h ↦ by cases a <;> cases b <;> exact h⟩
      loopless := ⟨fun a h ↦ by cases a <;> exact h⟩ }
  let x := distLP M3 (1 / 2)
  have hG : G.IsAsymmetricBipartite (1 / 2) 2 :=
    { alpha_pos := by norm_num
      alpha_le_one := by norm_num
      scale_pos := by norm_num
      same_left_zero u v := by simp [G, sampleBipartiteInstance]
      same_right_zero u v := by simp [G, sampleBipartiteInstance]
      cross_pos_ge u v _ := by
        simp only [G, sampleBipartiteInstance]
        split_ifs <;> norm_num
      cross_pos_le u v hpos := by
        have hij : u = v := by simpa [G, sampleBipartiteInstance] using hpos
        simp only [G, sampleBipartiteInstance, hij, ↓reduceIte]
        split_ifs <;> norm_num
      cross_neg_ge u v _ := by
        simp only [G, sampleBipartiteInstance]
        split_ifs <;> norm_num }
  have hx : IsFeasibleLP x := isFeasibleLP_distLP M3 (by norm_num)
  have hlp_pos : 0 < G.lpCost x := by
    rw [← CCInstance.lpCostOn_univ, CCInstance.lpCostOn_eq]
    have hadj : M3.Adj (.inl 0) (.inr 0) := rfl
    have hx00 : x (.inl 0) (.inr 0) = 1 / 2 := by
      dsimp only [x]
      rw [distLP_eq_min_of_adj hadj]
      norm_num
    let f : (Fin 3 ⊕ Fin 3) → (Fin 3 ⊕ Fin 3) → ℝ := fun a b ↦
      if a ≠ b then
        if G.sign a b then G.weight a b * x a b else G.weight a b * (1 - x a b)
      else 0
    have hterm : (0 : ℝ) < f (.inl 0) (.inr 0) := by
      have hne : (Sum.inl (0 : Fin 3) : Fin 3 ⊕ Fin 3) ≠ .inr 0 := by decide
      have hs : G.sign (.inl 0) (.inr 0) = true := by decide
      have hw : G.weight (.inl 0) (.inr 0) = 2 := by simp [G, sampleBipartiteInstance]
      simp only [f, hne, ne_eq, not_false_eq_true, ↓reduceIte, hs, hw, hx00]
      norm_num
    have hnn : ∀ a b : Fin 3 ⊕ Fin 3, 0 ≤ f a b := fun a b ↦ by
      simp only [f]
      split_ifs
      · exact mul_nonneg (G.weight_nonneg a b) (hx.nonneg a b)
      · exact mul_nonneg (G.weight_nonneg a b) (sub_nonneg.mpr (hx.le_one a b))
      · exact le_rfl
    have hinner : f (.inl 0) (.inr 0) ≤ ∑ b : Fin 3 ⊕ Fin 3, f (.inl 0) b :=
      Finset.single_le_sum (fun b _ ↦ hnn (.inl 0) b) (Finset.mem_univ (Sum.inr (0 : Fin 3)))
    have houter : (∑ b : Fin 3 ⊕ Fin 3, f (.inl 0) b) ≤
        ∑ a : Fin 3 ⊕ Fin 3, ∑ b : Fin 3 ⊕ Fin 3, f a b :=
      Finset.single_le_sum (fun a _ ↦ Finset.sum_nonneg fun b _ ↦ hnn a b)
        (Finset.mem_univ (Sum.inl (0 : Fin 3)))
    change (0 : ℝ) < (1 / 2 : ℝ) * ∑ a : Fin 3 ⊕ Fin 3, ∑ b : Fin 3 ⊕ Fin 3, f a b
    linarith only [hterm, hinner, houter]
  exact ⟨x, hG, hx, hlp_pos, theorem_main_bipartite G hG hx⟩

/-- Concrete 3-regular simple expander (`K₄` on `Fin 4`) with every vertex of degree exactly `3`
and edge expansion `2`, witnessing the bounded-degree edge-expander predicate `IsEdgeExpander`
at `D = 3`. -/
theorem witness_three_regular_expander :
    (∀ v : Fin 4, (⊤ : SimpleGraph (Fin 4)).degree v = 3) ∧
      IsEdgeExpander (⊤ : SimpleGraph (Fin 4)) 3 2 := by
  have hdeg : ∀ v : Fin 4, (⊤ : SimpleGraph (Fin 4)).degree v = 3 := by
    intro v; fin_cases v <;> decide
  refine ⟨hdeg, isEdgeExpander_of_bounds (fun v ↦ (hdeg v).le) ?_⟩
  intro S hS
  rw [cutEdgeCount_eq_sum]
  have hsum : (∑ u ∈ S, ∑ v ∈ Sᶜ,
      if (⊤ : SimpleGraph (Fin 4)).Adj u v then (1 : ℝ) else 0) =
      (S.card : ℝ) * (Sᶜ.card : ℝ) := by
    have hinner : ∀ u ∈ S,
        (∑ v ∈ Sᶜ, if (⊤ : SimpleGraph (Fin 4)).Adj u v then (1 : ℝ) else 0) = (Sᶜ.card : ℝ) := by
      intro u hu
      have hcongr : ∀ v ∈ Sᶜ,
          (if (⊤ : SimpleGraph (Fin 4)).Adj u v then (1 : ℝ) else 0) = (1 : ℝ) := by
        intro v hv
        have huv : u ≠ v := fun heq ↦ (Finset.mem_compl.mp hv) (heq ▸ hu)
        simp [SimpleGraph.top_adj, huv]
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul]
  rw [hsum]
  have hSc : S.card + Sᶜ.card = 4 := Finset.card_add_card_compl S
  have hcard_f4 : Fintype.card (Fin 4) = 4 := by decide
  have h2 : (2 : ℝ) ≤ (Sᶜ.card : ℝ) := by
    have : 2 ≤ Sᶜ.card := by omega
    exact_mod_cast this
  have hS0 : (0 : ℝ) ≤ (S.card : ℝ) := Nat.cast_nonneg _
  nlinarith only [h2, hS0]

/-- Concrete Section 1.1 (`sec:LML`, `main.tex:325-326`) noisy-classifier witness (`p⁺ = 3/10`,
`q⁻ = 9/10`): the log-likelihood equals a clustering-independent constant minus the weighted
MinDisagree cost with strictly larger positive edge weight `w⁺ = log 3 > log (9/7) = w⁻`. -/
theorem witness_ground_truth_model :
    let pPos : ℝ := 3 / 10
    let qNeg : ℝ := 9 / 10
    let wPos := Real.log (pPos / (1 - qNeg))
    let wNeg := Real.log (qNeg / (1 - pPos))
    have hwPos : 0 ≤ wPos := Real.log_nonneg (by norm_num [pPos, qNeg])
    have hwNeg : 0 ≤ wNeg := Real.log_nonneg (by norm_num [pPos, qNeg])
    wNeg < wPos ∧
      ∀ C : Setoid (Fin 4),
        sampleCompleteInstance.logLikelihood pPos qNeg C =
          (sampleCompleteInstance.posEdgeCount * Real.log pPos +
            sampleCompleteInstance.negEdgeCount * Real.log qNeg) -
            (sampleCompleteInstance.withUniformWeights hwPos hwNeg).clusteringCost C := by
  intro pPos qNeg wPos wNeg hwPos hwNeg
  refine ⟨posWeight_gt_negWeight_of_lt_half (by norm_num [pPos]) (by norm_num [qNeg])
    (by norm_num [qNeg]) (by norm_num [pPos, qNeg]), ?_⟩
  intro C
  exact sampleCompleteInstance.logLikelihood_eq_const_sub_clusteringCost
    (by norm_num [pPos]) (by norm_num [pPos]) (by norm_num [qNeg]) (by norm_num [qNeg])
    (by norm_num [pPos, qNeg]) C

end

end Papers.arxiv_2108_05696
