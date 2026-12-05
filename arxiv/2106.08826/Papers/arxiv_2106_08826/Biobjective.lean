module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. E. Beasley, "A discrete optimisation
   approach for target path planning whilst evading sensors", arXiv:2106.08826 (June 2021, rev.
   September 2021), https://arxiv.org/abs/2106.08826. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4 (licensed under
   Apache-2.0); no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Optimization.Multiobjective.Basic
public import Papers.arxiv_2106_08826.Confusion

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Biobjective Shortest Path Formulation for Time and Detection Evasion

Formalization of Section 5.2 (`lines 1628–1643`) of J. E. Beasley, *A discrete optimisation
approach for target path planning whilst evading sensors* (`arXiv:2106.08826`, June 2021, rev.
September 2021):

- Modeling the time-versus-PED trade-off `(minTimeObj x target, -confusionPathPED Q Qc target x z)`
  via `Multiobjective.IsEfficient` and `Multiobjective.IsWeaklyEfficient`
  (`Papers.arxiv_2106_08826.timePEDBiobjective`).
- Equivalence of strong Pareto dominance with strict improvement in both time to target and `PED`,
  and weak Pareto efficiency of minimum-time and maximum-`PED` optima.
- Non-separability of the `PED` criterion from confusion scheduling (`\beta_{at}`): fixing a path
  does not uniquely determine `PED`, and a suboptimal confusion schedule along an optimal-time
  path is only weakly Pareto efficient
  (`Papers.arxiv_2106_08826.biobjective_fixed_path_non_unique_PED`).
- Concrete Pareto-efficient trade-off frontier witness separating strict time optimality from
  strict `PED` optimality (`Papers.arxiv_2106_08826.biobjective_pareto_tradeoff_witness`).

## Main declarations

- `Papers.arxiv_2106_08826.timePEDBiobjective`,
  `Papers.arxiv_2106_08826.timePEDBiobjective_def`,
  `Papers.arxiv_2106_08826.timePEDBiobjective_zero`,
  `Papers.arxiv_2106_08826.timePEDBiobjective_one`.
- `Papers.arxiv_2106_08826.stronglyDominates_timePEDBiobjective_iff`,
  `Papers.arxiv_2106_08826.isWeaklyEfficient_timePEDBiobjective_of_isMinTime`,
  `Papers.arxiv_2106_08826.isWeaklyEfficient_timePEDBiobjective_of_isMaxPED`,
  `Papers.arxiv_2106_08826.not_isEfficient_of_fixed_path_suboptimal_PED`.
- `Papers.arxiv_2106_08826.biobjective_fixed_path_non_unique_PED`,
  `Papers.arxiv_2106_08826.biobjective_pareto_tradeoff_witness`.

## Source correspondence

Corresponds to Section 5.2 (`report.tex`, lines 1628–1643) of `arXiv:2106.08826`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2106_08826

/-! ### Private helpers -/

section Helpers

private lemma confusionPathPED_zero_eq_pathPED {V α : Type*} {T : ℕ} [Fintype α] [Fintype V]
    (Q Qc : V → ℝ) (target : V) (x : α → Fin (T + 1) → Option V → ℝ) :
    confusionPathPED Q Qc target x (fun _ ↦ 0) = pathPED Q target x := by
  rw [confusionPathPED_def, pathPED_def]
  have hL : ∏ t ∈ Finset.univ.filter (fun t : Fin (T + 1) ↦ 0 < t.val), ∏ a : α,
      ∏ v ∈ @Finset.filter V (fun v ↦ v ≠ target ∧ x a t (some v) = 1 ∧ (0 : ℝ) = 0)
        (Classical.decPred _) Finset.univ, Q v =
      ∏ t ∈ Finset.univ.filter (fun t : Fin (T + 1) ↦ 0 < t.val), ∏ a : α,
        stepEvasionProb Q target x a t := by
    refine Finset.prod_congr rfl fun t _ ↦ Finset.prod_congr rfl fun a _ ↦ ?_
    rw [stepEvasionProb_def]
    congr 1; ext v; simp
  have hR : ∏ t ∈ Finset.univ.filter (fun t : Fin (T + 1) ↦ 0 < t.val), ∏ a : α,
      ∏ v ∈ @Finset.filter V (fun v ↦ v ≠ target ∧ x a t (some v) = 1 ∧ (0 : ℝ) = 1)
        (Classical.decPred _) Finset.univ, Qc v = 1 :=
    Finset.prod_eq_one fun t _ ↦ Finset.prod_eq_one fun a _ ↦ by
      have hz1 : (0 : ℝ) ≠ 1 := by norm_num
      have he : @Finset.filter V (fun v ↦ v ≠ target ∧ x a t (some v) = 1 ∧ (0 : ℝ) = 1)
          (Classical.decPred _) Finset.univ = ∅ := by ext v; simp [hz1]
      rw [he, Finset.prod_empty]
  rw [hL, hR, mul_one]

end Helpers

/-! ### Section 5.2: Biobjective shortest path problem -/

section Biobjective

variable {V α : Type*} {T : ℕ} [Fintype α] [Fintype V]

/-- Biobjective criterion vector `(minTimeObj x target, -confusionPathPED Q Qc target x z)` in
`Fin 2 → ℝ`, placing time minimization and `PED` maximization in standard Pareto minimization form
compatible with `Multiobjective.IsEfficient` and `Multiobjective.IsWeaklyEfficient`. -/
noncomputable def timePEDBiobjective (Q Qc : V → ℝ) (target : V)
    (u : (α → Fin (T + 1) → Option V → ℝ) × (Fin (T + 1) → ℝ)) : Fin 2 → ℝ :=
  ![minTimeObj u.1 target, -confusionPathPED Q Qc target u.1 u.2]

lemma timePEDBiobjective_def (Q Qc : V → ℝ) (target : V)
    (u : (α → Fin (T + 1) → Option V → ℝ) × (Fin (T + 1) → ℝ)) :
    timePEDBiobjective Q Qc target u =
      ![minTimeObj u.1 target, -confusionPathPED Q Qc target u.1 u.2] := rfl

@[simp, grind =]
lemma timePEDBiobjective_zero (Q Qc : V → ℝ) (target : V)
    (u : (α → Fin (T + 1) → Option V → ℝ) × (Fin (T + 1) → ℝ)) :
    timePEDBiobjective Q Qc target u 0 = minTimeObj u.1 target := rfl

@[simp, grind =]
lemma timePEDBiobjective_one (Q Qc : V → ℝ) (target : V)
    (u : (α → Fin (T + 1) → Option V → ℝ) × (Fin (T + 1) → ℝ)) :
    timePEDBiobjective Q Qc target u 1 = -confusionPathPED Q Qc target u.1 u.2 := rfl

/-- Strong dominance for `timePEDBiobjective` holds iff time is strictly smaller and `PED` is
strictly larger. -/
theorem stronglyDominates_timePEDBiobjective_iff (Q Qc : V → ℝ) (target : V)
    (u₁ u₂ : (α → Fin (T + 1) → Option V → ℝ) × (Fin (T + 1) → ℝ)) :
    Multiobjective.StronglyDominates
        (timePEDBiobjective Q Qc target u₁) (timePEDBiobjective Q Qc target u₂) ↔
      minTimeObj u₁.1 target < minTimeObj u₂.1 target ∧
        confusionPathPED Q Qc target u₂.1 u₂.2 < confusionPathPED Q Qc target u₁.1 u₁.2 := by
  rw [Multiobjective.stronglyDominates_fin_two]
  simp only [timePEDBiobjective_zero, timePEDBiobjective_one, neg_lt_neg_iff]

/-- Any feasible solution minimizing `minTimeObj` over `S` is weakly Pareto efficient for
`timePEDBiobjective`. -/
theorem isWeaklyEfficient_timePEDBiobjective_of_isMinTime (Q Qc : V → ℝ) (target : V)
    {S : Set ((α → Fin (T + 1) → Option V → ℝ) × (Fin (T + 1) → ℝ))}
    {uStar : (α → Fin (T + 1) → Option V → ℝ) × (Fin (T + 1) → ℝ)}
    (huStar : uStar ∈ S) (hmin : IsMinOn (fun u ↦ minTimeObj u.1 target) S uStar) :
    Multiobjective.IsWeaklyEfficient S (timePEDBiobjective Q Qc target) uStar :=
  Multiobjective.isWeaklyEfficient_of_isMinOn_coord 0 huStar hmin

/-- Any feasible solution maximizing `confusionPathPED` over `S` is weakly Pareto efficient for
`timePEDBiobjective`. -/
theorem isWeaklyEfficient_timePEDBiobjective_of_isMaxPED (Q Qc : V → ℝ) (target : V)
    {S : Set ((α → Fin (T + 1) → Option V → ℝ) × (Fin (T + 1) → ℝ))}
    {uStar : (α → Fin (T + 1) → Option V → ℝ) × (Fin (T + 1) → ℝ)}
    (huStar : uStar ∈ S)
    (hmax : IsMaxOn (fun u ↦ confusionPathPED Q Qc target u.1 u.2) S uStar) :
    Multiobjective.IsWeaklyEfficient S (timePEDBiobjective Q Qc target) uStar :=
  Multiobjective.isWeaklyEfficient_of_isMinOn_coord 1 huStar fun _ hu ↦ neg_le_neg (hmax hu)

/-- Fixed-path dominance (Section 5.2): when two feasible pairs `(x, z₁)` and `(x, z₂)` share the
same movement plan `x` and `confusionPathPED Q Qc target x z₁ < confusionPathPED Q Qc target x z₂`,
`(x, z₂)` strictly Pareto-dominates `(x, z₁)` and hence `(x, z₁)` is not Pareto efficient. -/
theorem not_isEfficient_of_fixed_path_suboptimal_PED {Q Qc : V → ℝ} {target : V}
    {S : Set ((α → Fin (T + 1) → Option V → ℝ) × (Fin (T + 1) → ℝ))}
    {x : α → Fin (T + 1) → Option V → ℝ} {z₁ z₂ : Fin (T + 1) → ℝ}
    (hz₂ : (x, z₂) ∈ S)
    (hlt : confusionPathPED Q Qc target x z₁ < confusionPathPED Q Qc target x z₂) :
    timePEDBiobjective Q Qc target (x, z₂) < timePEDBiobjective Q Qc target (x, z₁) ∧
      ¬ Multiobjective.IsEfficient S (timePEDBiobjective Q Qc target) (x, z₁) := by
  have hpi : timePEDBiobjective Q Qc target (x, z₂) < timePEDBiobjective Q Qc target (x, z₁) := by
    rw [Pi.lt_def]
    refine ⟨fun i ↦ ?_, ⟨1, by simp [hlt]⟩⟩
    fin_cases i
    · exact le_rfl
    · simp [hlt.le]
  exact ⟨hpi, fun heff ↦ heff.not_lt hz₂ hpi⟩

end Biobjective

section BiobjectiveWitnesses

/-- Non-separability of the biobjective time/PED problem (Section 5.2, lines 1636–1640): on
`SimpleGraph.pathGraph 4` (`T = 3`, 1 agent, `target = 3`, `B = 1`, `Δc = 0`), a single fixed path
`x` (`0 → 1 → 2 → 3`) admits two distinct feasible confusion schedules `(β₁, z₁, δ₁)` (confuse at
`t = 2`) and `(β₂, z₂, δ₂)` (confuse at `t = 1`) with identical `minTimeObj x 3 = 3` yet strictly
ordered `PED` values (`9/20 < 18/25`), showing that fixing a path does not determine the second
criterion and separates weak efficiency from strict Pareto efficiency. -/
theorem biobjective_fixed_path_non_unique_PED :
    let G := SimpleGraph.pathGraph 4
    let Q : Fin 4 → ℝ := fun v ↦ if v = 1 then 1 / 2 else if v = 2 then 4 / 5 else 1
    let Qc : Fin 4 → ℝ := fun v ↦ if v = 1 ∨ v = 2 then 9 / 10 else 1
    ∃ (x : Unit → Fin 4 → Option (Fin 4) → ℝ)
      (αVar : Unit → Fin 4 → Fin 4 → ℝ)
      (β₁ β₂ : Unit → Fin 4 → ℝ) (z₁ z₂ : Fin 4 → ℝ)
      (δ₁ δ₂ : Unit → Fin 4 → Fin 4 → ℝ),
      IsMovementFeasible G (fun _ ↦ (0 : Fin 4)) 3 x ∧
      SatisfiesHorizonTarget x 3 ∧ SatisfiesTargetExit x 3 ∧
      IsConfusionFeasible (fun _ ↦ (1 : ℝ)) (fun _ ↦ (1 : ℝ)) 1 (fun _ ↦ 0) 3
        x αVar β₁ z₁ δ₁ ∧
      IsConfusionFeasible (fun _ ↦ (1 : ℝ)) (fun _ ↦ (1 : ℝ)) 1 (fun _ ↦ 0) 3
        x αVar β₂ z₂ δ₂ ∧
      minTimeObj x 3 = 3 ∧
      confusionPathPED Q Qc 3 x z₁ = 9 / 20 ∧
      confusionPathPED Q Qc 3 x z₂ = 18 / 25 ∧
      confusionPathPED Q Qc 3 x z₁ < confusionPathPED Q Qc 3 x z₂ ∧
      let S : Set ((Unit → Fin 4 → Option (Fin 4) → ℝ) × (Fin 4 → ℝ)) := {(x, z₁), (x, z₂)}
      Multiobjective.IsEfficient S (timePEDBiobjective Q Qc 3) (x, z₂) ∧
      Multiobjective.IsWeaklyEfficient S (timePEDBiobjective Q Qc 3) (x, z₁) ∧
      ¬ Multiobjective.IsEfficient S (timePEDBiobjective Q Qc 3) (x, z₁) := by
  let G := SimpleGraph.pathGraph 4
  let Q : Fin 4 → ℝ := fun v ↦ if v = 1 then 1 / 2 else if v = 2 then 4 / 5 else 1
  let Qc : Fin 4 → ℝ := fun v ↦ if v = 1 ∨ v = 2 then 9 / 10 else 1
  let pos : Unit → Fin 4 → Option (Fin 4) := fun _ t ↦
    match t.val with | 0 => some 0 | 1 => some 1 | 2 => some 2 | _ => some 3
  let x := indicatorOfWalk pos
  let αVar : Unit → Fin 4 → Fin 4 → ℝ := fun _ _ _ ↦ 0
  let β₁ : Unit → Fin 4 → ℝ := fun _ t ↦ if t.val = 2 then 1 else 0
  let β₂ : Unit → Fin 4 → ℝ := fun _ t ↦ if t.val = 1 then 1 else 0
  let z₁ : Fin 4 → ℝ := fun t ↦ if t.val = 2 then 1 else 0
  let z₂ : Fin 4 → ℝ := fun t ↦ if t.val = 1 then 1 else 0
  let δ₁ : Unit → Fin 4 → Fin 4 → ℝ := fun _ t v ↦ if t.val = 2 ∧ v = 2 then 1 else 0
  let δ₂ : Unit → Fin 4 → Fin 4 → ℝ := fun _ t v ↦ if t.val = 1 ∧ v = 1 then 1 else 0
  have hwalk : IsAbsorbingWalk G (fun _ ↦ (0 : Fin 4)) 3 pos := by
    refine ⟨fun _ ↦ rfl, fun _ t ↦ ?_⟩
    fin_cases t <;> simp [pos, G, SimpleGraph.pathGraph_adj]
  have hxfeas := isMovementFeasible_indicatorOfWalk_iff.mpr hwalk
  have hmk : ∀ (k : ℕ) (β : Unit → Fin 4 → ℝ) (z : Fin 4 → ℝ) (δ : Unit → Fin 4 → Fin 4 → ℝ),
      k = 1 ∨ k = 2 →
      (∀ t : Fin 4, β () t = if t.val = k then 1 else 0) →
      (∀ t : Fin 4, z t = if t.val = k then 1 else 0) →
      (∀ t v : Fin 4, δ () t v = if t.val = k ∧ v.val = k then 1 else 0) →
      IsConfusionFeasible (fun _ ↦ (1 : ℝ)) (fun _ ↦ (1 : ℝ)) 1 (fun _ ↦ 0) 3 x αVar β z δ := by
    intro k β z δ hk hβ hz hδ
    have hbin : IsBinaryConfusionVars β z δ := by
      refine ⟨fun _ t ↦ ?_, fun t ↦ ?_, fun _ t v ↦ ?_⟩
      · rw [hβ t]; exact Optimization.isBinary_ite _
      · rw [hz t]; exact Optimization.isBinary_ite _
      · rw [hδ t v]; exact Optimization.isBinary_ite _
    have hact : SatisfiesConfusionActive (fun _ ↦ 0) β z := fun t ht ↦ by
      rw [confusionWindowCount_def, Fintype.sum_unique]
      have hf : Finset.univ.filter (fun τ : Fin 4 ↦ max 1 (t.val - 0) ≤ τ.val ∧ τ.val ≤ t.val) =
          {t} := by
        ext τ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        omega
      rw [hf, Finset.sum_singleton, hz t, hβ t]
    have hwhen : SatisfiesConfusionWhenActive x β := fun _ t ht ↦ by
      rw [hβ t]
      fin_cases t <;> first
        | exact absurd ht (by decide)
        | simp [x, indicatorOfWalk_apply, pos]; split_ifs <;> norm_num
    have hbud : SatisfiesActionBudget (fun _ ↦ (1 : ℝ)) (fun _ ↦ (1 : ℝ)) 1 αVar β := by
      rw [satisfiesActionBudget_iff, Fintype.sum_unique]
      simp only [Finset.sum_filter, Fin.sum_univ_succ, Fin.sum_univ_zero, αVar, mul_zero,
        add_zero, Finset.sum_const_zero, zero_add, one_mul, hβ]
      rcases hk with rfl | rfl <;> norm_num
    have hdel : SatisfiesConfusionDelta 3 x z δ :=
      (satisfiesConfusionDelta_iff_eq_one hxfeas.binary hbin.z hbin.delta).mpr
        fun _ t v ht hv ↦ by
          rw [hδ t v, hz t]
          rcases hk with rfl | rfl <;> fin_cases t <;> fin_cases v <;> first
            | exact absurd ht (by decide)
            | exact absurd rfl hv
            | norm_num [x, indicatorOfWalk_apply, pos]
    exact ⟨hbin, hact, hwhen, hbud, hdel⟩
  have hc₁ := hmk 2 β₁ z₁ δ₁ (Or.inr rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun t v ↦ by simp [δ₁, Fin.ext_iff])
  have hc₂ := hmk 1 β₂ z₂ δ₂ (Or.inl rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun t v ↦ by simp [δ₂, Fin.ext_iff])
  have htgt : SatisfiesHorizonTarget x 3 := by
    rw [satisfiesHorizonTarget_iff, Fintype.sum_unique]
    simp only [Finset.sum_filter, Fin.sum_univ_succ, Fin.sum_univ_zero]
    norm_num [x, indicatorOfWalk_apply, pos]
  have hexit : SatisfiesTargetExit x 3 := fun _ t ht ↦ by
    fin_cases t <;> first
      | exact absurd ht (by decide)
      | norm_num [x, indicatorOfWalk_apply, pos]
  have htime : minTimeObj x 3 = 3 := by
    rw [minTimeObj_def, Fintype.sum_unique]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
    norm_num [x, indicatorOfWalk_apply, pos]
  have hped₁ : confusionPathPED Q Qc 3 x z₁ = 9 / 20 := by
    rw [confusionPathPED_def]
    simp only [Finset.prod_filter, Fintype.prod_unique]
    simp [Fin.prod_univ_succ, x, indicatorOfWalk_apply, pos, z₁, Q, Qc]
    norm_num
  have hped₂ : confusionPathPED Q Qc 3 x z₂ = 18 / 25 := by
    rw [confusionPathPED_def]
    simp only [Finset.prod_filter, Fintype.prod_unique]
    simp [Fin.prod_univ_succ, x, indicatorOfWalk_apply, pos, z₂, Q, Qc]
    norm_num
  have hlt : confusionPathPED Q Qc 3 x z₁ < confusionPathPED Q Qc 3 x z₂ := by
    rw [hped₁, hped₂]; norm_num
  refine ⟨x, αVar, β₁, β₂, z₁, z₂, δ₁, δ₂, hxfeas, htgt, hexit, hc₁, hc₂,
    htime, hped₁, hped₂, hlt, ?_, ?_, ?_⟩
  · rw [Multiobjective.isEfficient_iff]
    refine ⟨Or.inr rfl, fun u hu hpi ↦ ?_⟩
    rcases hu with rfl | rfl
    · rw [Pi.lt_def] at hpi
      have := hpi.1 1
      simp only [timePEDBiobjective_one, neg_le_neg_iff] at this
      linarith
    · exact lt_irrefl _ hpi
  · exact isWeaklyEfficient_timePEDBiobjective_of_isMinTime Q Qc 3 (Or.inl rfl) fun u hu ↦ by
      rcases hu with rfl | rfl <;> exact le_rfl
  · exact (not_isEfficient_of_fixed_path_suboptimal_PED (S := {(x, z₁), (x, z₂)})
      (Or.inr rfl) hlt).2

/-- Genuine Pareto-efficient trade-off frontier on `Fin 5` (`T = 3`, `target = 4`): a 2-step path
`0 → 1 → 4` (`minTimeObj = 2`, `PED = 1/2`) and a 3-step safe path `0 → 2 → 3 → 4`
(`minTimeObj = 3`, `PED = 1`) are both `Multiobjective.IsEfficient` for `timePEDBiobjective`. -/
theorem biobjective_pareto_tradeoff_witness :
    let G : SimpleGraph (Fin 5) := SimpleGraph.fromRel fun u v : Fin 5 ↦
      (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 4) ∨ (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 4)
    let Q : Fin 5 → ℝ := fun v ↦ if v = 1 then 1 / 2 else 1
    ∃ x₁ x₂ : Unit → Fin 4 → Option (Fin 5) → ℝ,
      IsMovementFeasible G (fun _ ↦ (0 : Fin 5)) 3 x₁ ∧
      IsMovementFeasible G (fun _ ↦ (0 : Fin 5)) 3 x₂ ∧
      SatisfiesHorizonTarget x₁ 4 ∧ SatisfiesTargetExit x₁ 4 ∧
      SatisfiesHorizonTarget x₂ 4 ∧ SatisfiesTargetExit x₂ 4 ∧
      minTimeObj x₁ 4 = 2 ∧ confusionPathPED Q Q 4 x₁ (fun _ ↦ 0) = 1 / 2 ∧
      minTimeObj x₂ 4 = 3 ∧ confusionPathPED Q Q 4 x₂ (fun _ ↦ 0) = 1 ∧
      let S : Set ((Unit → Fin 4 → Option (Fin 5) → ℝ) × (Fin 4 → ℝ)) :=
        {(x₁, fun _ ↦ 0), (x₂, fun _ ↦ 0)}
      Multiobjective.IsEfficient S (timePEDBiobjective Q Q 4) (x₁, fun _ ↦ 0) ∧
      Multiobjective.IsEfficient S (timePEDBiobjective Q Q 4) (x₂, fun _ ↦ 0) := by
  let G : SimpleGraph (Fin 5) := SimpleGraph.fromRel fun u v : Fin 5 ↦
    (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 4) ∨ (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 4)
  let Q : Fin 5 → ℝ := fun v ↦ if v = 1 then 1 / 2 else 1
  let pos₁ : Unit → Fin 4 → Option (Fin 5) := fun _ t ↦
    match t.val with | 0 => some 0 | 1 => some 1 | 2 => some 4 | _ => none
  let pos₂ : Unit → Fin 4 → Option (Fin 5) := fun _ t ↦
    match t.val with | 0 => some 0 | 1 => some 2 | 2 => some 3 | _ => some 4
  let x₁ := indicatorOfWalk pos₁
  let x₂ := indicatorOfWalk pos₂
  have hw₁ : IsAbsorbingWalk G (fun _ ↦ (0 : Fin 5)) 3 pos₁ := by
    refine ⟨fun _ ↦ rfl, fun _ t ↦ ?_⟩
    fin_cases t <;> simp [pos₁, G]
  have hw₂ : IsAbsorbingWalk G (fun _ ↦ (0 : Fin 5)) 3 pos₂ := by
    refine ⟨fun _ ↦ rfl, fun _ t ↦ ?_⟩
    fin_cases t <;> simp [pos₂, G]
  have htgt₁ : SatisfiesHorizonTarget x₁ 4 := by
    rw [satisfiesHorizonTarget_iff, Fintype.sum_unique]
    simp only [Finset.sum_filter, Fin.sum_univ_succ, Fin.sum_univ_zero]
    norm_num [x₁, indicatorOfWalk_apply, pos₁]
  have htgt₂ : SatisfiesHorizonTarget x₂ 4 := by
    rw [satisfiesHorizonTarget_iff, Fintype.sum_unique]
    simp only [Finset.sum_filter, Fin.sum_univ_succ, Fin.sum_univ_zero]
    norm_num [x₂, indicatorOfWalk_apply, pos₂]
  have hex₁ : SatisfiesTargetExit x₁ 4 := fun _ t ht ↦ by
    fin_cases t <;> first | exact absurd ht (by decide) | norm_num [x₁, indicatorOfWalk_apply, pos₁]
  have hex₂ : SatisfiesTargetExit x₂ 4 := fun _ t ht ↦ by
    fin_cases t <;> first | exact absurd ht (by decide) | norm_num [x₂, indicatorOfWalk_apply, pos₂]
  have hm₁ : minTimeObj x₁ 4 = 2 := by
    rw [minTimeObj_def, Fintype.sum_unique]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
    norm_num [x₁, indicatorOfWalk_apply, pos₁]
  have hm₂ : minTimeObj x₂ 4 = 3 := by
    rw [minTimeObj_def, Fintype.sum_unique]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
    norm_num [x₂, indicatorOfWalk_apply, pos₂]
  have hp₁ : confusionPathPED Q Q 4 x₁ (fun _ ↦ 0) = 1 / 2 := by
    rw [confusionPathPED_zero_eq_pathPED, pathPED_indicatorOfWalk, pathPEDOfWalk_def,
      Finset.prod_filter, Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ,
      Fin.prod_univ_succ, Fin.prod_univ_zero, Fintype.prod_unique, Fintype.prod_unique,
      Fintype.prod_unique, Fintype.prod_unique]
    norm_num [pos₁, Q]
  have hp₂ : confusionPathPED Q Q 4 x₂ (fun _ ↦ 0) = 1 := by
    rw [confusionPathPED_zero_eq_pathPED, pathPED_indicatorOfWalk, pathPEDOfWalk_def,
      Finset.prod_filter, Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ,
      Fin.prod_univ_succ, Fin.prod_univ_zero, Fintype.prod_unique, Fintype.prod_unique,
      Fintype.prod_unique, Fintype.prod_unique]
    norm_num [pos₂, Q]
  refine ⟨x₁, x₂, isMovementFeasible_indicatorOfWalk_iff.mpr hw₁,
    isMovementFeasible_indicatorOfWalk_iff.mpr hw₂, htgt₁, hex₁, htgt₂, hex₂,
    hm₁, hp₁, hm₂, hp₂, ?_, ?_⟩
  · rw [Multiobjective.isEfficient_iff]
    refine ⟨Or.inl rfl, fun u hu hpi ↦ ?_⟩
    rcases hu with rfl | rfl
    · exact lt_irrefl _ hpi
    · rw [Pi.lt_def] at hpi
      have := hpi.1 0
      simp only [timePEDBiobjective_zero] at this
      linarith
  · rw [Multiobjective.isEfficient_iff]
    refine ⟨Or.inr rfl, fun u hu hpi ↦ ?_⟩
    rcases hu with rfl | rfl
    · rw [Pi.lt_def] at hpi
      have := hpi.1 1
      simp only [timePEDBiobjective_one, neg_le_neg_iff] at this
      linarith
    · exact lt_irrefl _ hpi

end BiobjectiveWitnesses

end Papers.arxiv_2106_08826
