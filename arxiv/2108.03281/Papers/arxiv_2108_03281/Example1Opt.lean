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

public import Papers.arxiv_2108_03281.Example1

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Example 1: Global IP Optimality, Uniqueness, and Greedy Heuristic Sensitivity

Continues the formalization of Example 1 (`3satexample`, `main.tex:549-683`) of `arXiv:2108.03281`:

- **Global IP optimality and uniqueness (`main.tex:613-628`)**: every feasible `GVSIPSolution` on
  Example 1 satisfies `obj ≥ 8`, and `u₁₃ = x₁x₃, u₂₅ = x₂x₅` is the unique feasible solution with
  `obj ≤ 8` (and hence the unique global minimizer of Eq. (15) with `objective = 8.05`).
- **Greedy by Covering Heuristic sensitivity (`alg:covering`, `main.tex:666-683`)**: one valid
  maximum-coverage tie-breaker recovers the optimal 2-substitution `Δ = 8` plan, whereas breaking
  the initial tie with `{x₁, x₂}` forces 3 substitutions and `Δ ≥ 9`.
-/

public section

namespace Papers.arxiv_2108_03281

open Finset

section Example1GlobalIPOptimality

/-- The IP solution corresponding to `example1OptimalPlan` (`main.tex:613-628`), with `obj = 8`,
`subCount = 2`, and Eq. (15) objective `8 + 2 / 40 = 8.05`. -/
noncomputable def example1OptimalIP : GVSIPSolution example1 :=
  example1OptimalPlan.toIPSolution example1_vars_injective

/-- Numerical parameters of `example1OptimalIP`: `obj = 8`, `subCount = 2`, and
`objective = 8 + 1 / 20`. -/
theorem example1OptimalIP_values :
    (example1OptimalIP).obj = 8 ∧
    (example1OptimalIP).subCount = 2 ∧
    (example1OptimalIP).objective = 8 + (1 : ℝ) / 20 := by
  have hobj : (example1OptimalIP).obj = 8 := by
    rw [example1OptimalIP, ThreeSATGVSPlan.toIPSolution_obj]
    exact (example1_gvs_degrees).2.2.2.2.2.2.2.2.2
  have hsc : (example1OptimalIP).subCount = 2 := by
    rw [example1OptimalIP, ThreeSATGVSPlan.toIPSolution_subCount, example1OptimalPlan_usedSubs]
    decide
  refine ⟨hobj, hsc, ?_⟩
  rw [GVSIPSolution.objective_eq_add, hobj, hsc]
  norm_num

/-- **Global IP optimality and uniqueness for Example 1 (`main.tex:613-628`)**:
1. Every feasible `GVSIPSolution example1` satisfies `8 ≤ sol.obj` and
   `example1OptimalIP.objective ≤ sol.objective`.
2. Moreover, `example1OptimalPlan` (`u₁₃` covering `c0, c1` and `u₂₅` covering `c2, c3`) is the
   **unique** feasible solution with `sol.obj ≤ 8` (and hence the unique global minimizer of
   Eq. (15)): any feasible `sol` with `sol.obj ≤ 8` satisfies `sol.obj = 8`, `sol.subCount = 2`,
   `sol.y s = true ↔ s = {0, 2} ∨ s = {1, 4}`, and `sol.toPlan.cover =
   example1OptimalPlan.cover`. -/
theorem example1_ip_global_optimum_unique (sol : GVSIPSolution example1) :
    8 ≤ sol.obj ∧
    (example1OptimalIP).objective ≤ sol.objective ∧
    (sol.obj ≤ 8 →
      sol.obj = 8 ∧
      sol.subCount = 2 ∧
      (∀ s : Finset (Fin 5), sol.y s = true ↔ s = {0, 2} ∨ s = {1, 4}) ∧
      sol.toPlan.cover = example1OptimalPlan.cover) := by
  classical
  have hS := example1_allCandidatePairs_eq
  have hP := example1_allExpansionPairs_eq
  obtain ⟨hc0, hc1, hc2, hc3⟩ := example1_clausePairs_eq
  obtain ⟨hv0, hv1, hv2, hv3⟩ := example1_vars_eq
  let plan := sol.toPlan
  have hy_cov : ∀ c : Fin 4, sol.y (plan.cover c) = true := fun c ↦
    sol.sub_indicator c (plan.cover c) (plan.cover_mem c) (sol.z_toPlan_cover c)
  have hcover_iff : ∀ c : Fin 4, ∀ s, sol.z c s = true ↔ s = plan.cover c := by
    intro c s
    obtain ⟨s₀, hs₀⟩ := Finset.card_eq_one.1 (sol.set_cover c)
    have hcov_mem : plan.cover c ∈ (clausePairs (example1 c)).filter fun t ↦ sol.z c t = true :=
      Finset.mem_filter.2 ⟨plan.cover_mem c, sol.z_toPlan_cover c⟩
    have hcov_eq : plan.cover c = s₀ := Finset.mem_singleton.1 (hs₀ ▸ hcov_mem)
    constructor
    · intro hz
      have hmem : s ∈ (clausePairs (example1 c)).filter fun t ↦ sol.z c t = true :=
        Finset.mem_filter.2 ⟨sol.z_support c s hz, hz⟩
      exact (Finset.mem_singleton.1 (hs₀ ▸ hmem)).trans hcov_eq.symm
    · rintro rfl; exact sol.z_toPlan_cover c
  have hdeg_var : ∀ a : Fin 5,
      let S_a := (allCandidatePairs example1).filter fun s ↦ a ∈ s
      let P_a := (allExpansionPairs example1).filter fun s ↦ a ∈ s
      4 * (S_a.filter fun s ↦ sol.y s = true).card -
        (P_a.filter fun s ↦ sol.y s = true).card + P_a.card +
        (Finset.univ.filter fun c : Fin 4 ↦ a ∈ (example1 c).vars ∧ a ∉ plan.cover c).card ≤
      sol.obj := by
    intro a
    have h13 := sol.deg_var_le a
    dsimp only at h13 ⊢
    have hunsub : (Finset.univ.filter fun c : Fin 4 ↦
        ∃ s ∈ clausePairs (example1 c), a ∈ (example1 c).vars ∧ a ∉ s ∧ sol.z c s = true) =
        (Finset.univ.filter fun c : Fin 4 ↦ a ∈ (example1 c).vars ∧ a ∉ plan.cover c) := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨s, _, ha, hnot, hz⟩
        rw [(hcover_iff c s).1 hz] at hnot; exact ⟨ha, hnot⟩
      · rintro ⟨ha, hnot⟩
        exact ⟨plan.cover c, plan.cover_mem c, ha, hnot, sol.z_toPlan_cover c⟩
    rwa [← hunsub]
  have hS0 : (allCandidatePairs example1).filter (fun s ↦ (0 : Fin 5) ∈ s) =
      {{0, 1}, {0, 2}, {0, 3}, {0, 4}} := by rw [hS]; decide
  have hP0 : (allExpansionPairs example1).filter (fun s ↦ (0 : Fin 5) ∈ s) =
      {{0, 1}, {0, 2}, {0, 3}} := by rw [hP]; decide
  have hS1 : (allCandidatePairs example1).filter (fun s ↦ (1 : Fin 5) ∈ s) =
      {{0, 1}, {1, 2}, {1, 3}, {1, 4}} := by rw [hS]; decide
  have hP1 : (allExpansionPairs example1).filter (fun s ↦ (1 : Fin 5) ∈ s) =
      {{0, 1}, {1, 2}, {1, 3}, {1, 4}} := by rw [hP]; decide
  have hS2 : (allCandidatePairs example1).filter (fun s ↦ (2 : Fin 5) ∈ s) =
      {{0, 2}, {1, 2}, {2, 3}} := by rw [hS]; decide
  have hP2 : (allExpansionPairs example1).filter (fun s ↦ (2 : Fin 5) ∈ s) =
      {{0, 2}, {1, 2}, {2, 3}} := by rw [hP]; decide
  have hS3 : (allCandidatePairs example1).filter (fun s ↦ (3 : Fin 5) ∈ s) =
      {{0, 3}, {1, 3}, {2, 3}, {3, 4}} := by rw [hS]; decide
  have hP3 : (allExpansionPairs example1).filter (fun s ↦ (3 : Fin 5) ∈ s) =
      {{0, 3}, {1, 3}, {2, 3}} := by rw [hP]; decide
  let U0 := ({{0, 1}, {0, 2}, {0, 3}, {0, 4}} : Finset (Finset (Fin 5))).filter
    fun s ↦ sol.y s = true
  let U1 := ({{0, 1}, {1, 2}, {1, 3}, {1, 4}} : Finset (Finset (Fin 5))).filter
    fun s ↦ sol.y s = true
  let U2 := ({{0, 2}, {1, 2}, {2, 3}} : Finset (Finset (Fin 5))).filter
    fun s ↦ sol.y s = true
  let U3 := ({{0, 3}, {1, 3}, {2, 3}, {3, 4}} : Finset (Finset (Fin 5))).filter
    fun s ↦ sol.y s = true
  let P0U := ({{0, 1}, {0, 2}, {0, 3}} : Finset (Finset (Fin 5))).filter
    fun s ↦ sol.y s = true
  let P3U := ({{0, 3}, {1, 3}, {2, 3}} : Finset (Finset (Fin 5))).filter
    fun s ↦ sol.y s = true
  have h0_bound : 4 * U0.card - P0U.card + 3 +
      (Finset.univ.filter fun c : Fin 4 ↦ (0 : Fin 5) ∈ (example1 c).vars ∧
        (0 : Fin 5) ∉ plan.cover c).card ≤ sol.obj := by
    have h := hdeg_var 0; dsimp only at h; rw [hS0, hP0] at h
    have hcP0 : ({{0, 1}, {0, 2}, {0, 3}} : Finset (Finset (Fin 5))).card = 3 := by decide
    rwa [hcP0] at h
  have h1_bound : 3 * U1.card + 4 +
      (Finset.univ.filter fun c : Fin 4 ↦ (1 : Fin 5) ∈ (example1 c).vars ∧
        (1 : Fin 5) ∉ plan.cover c).card ≤ sol.obj := by
    have h := hdeg_var 1; dsimp only at h; rw [hS1, hP1] at h
    have hcP1 : ({{0, 1}, {1, 2}, {1, 3}, {1, 4}} : Finset (Finset (Fin 5))).card = 4 := by decide
    rw [hcP1] at h
    change 4 * U1.card - U1.card + 4 + _ ≤ sol.obj at h
    omega
  have h2_bound : 3 * U2.card + 3 +
      (Finset.univ.filter fun c : Fin 4 ↦ (2 : Fin 5) ∈ (example1 c).vars ∧
        (2 : Fin 5) ∉ plan.cover c).card ≤ sol.obj := by
    have h := hdeg_var 2; dsimp only at h; rw [hS2, hP2] at h
    have hcP2 : ({{0, 2}, {1, 2}, {2, 3}} : Finset (Finset (Fin 5))).card = 3 := by decide
    rw [hcP2] at h
    change 4 * U2.card - U2.card + 3 + _ ≤ sol.obj at h
    omega
  have h3_bound : 4 * U3.card - P3U.card + 3 +
      (Finset.univ.filter fun c : Fin 4 ↦ (3 : Fin 5) ∈ (example1 c).vars ∧
        (3 : Fin 5) ∉ plan.cover c).card ≤ sol.obj := by
    have h := hdeg_var 3; dsimp only at h; rw [hS3, hP3] at h
    have hcP3 : ({{0, 3}, {1, 3}, {2, 3}} : Finset (Finset (Fin 5))).card = 3 := by decide
    rwa [hcP3] at h
  have hP0U_le : P0U.card ≤ U0.card := Finset.card_le_card (by
    intro s hs; simp only [P0U, U0, Finset.mem_filter, Finset.mem_insert,
      Finset.mem_singleton] at hs ⊢; tauto)
  have hP3U_le : P3U.card ≤ U3.card := Finset.card_le_card (by
    intro s hs; simp only [P3U, U3, Finset.mem_filter, Finset.mem_insert,
      Finset.mem_singleton] at hs ⊢; tauto)
  have hc0_opts : plan.cover 0 = {0, 1} ∨ plan.cover 0 = {0, 2} ∨ plan.cover 0 = {1, 2} := by
    have h := plan.cover_mem 0; rw [hc0] at h; simpa using h
  have hc1_opts : plan.cover 1 = {0, 2} ∨ plan.cover 1 = {0, 3} ∨ plan.cover 1 = {2, 3} := by
    have h := plan.cover_mem 1; rw [hc1] at h; simpa using h
  have hc2_opts : plan.cover 2 = {1, 3} ∨ plan.cover 2 = {1, 4} ∨ plan.cover 2 = {3, 4} := by
    have h := plan.cover_mem 2; rw [hc2] at h; simpa using h
  have hc3_opts : plan.cover 3 = {0, 1} ∨ plan.cover 3 = {0, 4} ∨ plan.cover 3 = {1, 4} := by
    have h := plan.cover_mem 3; rw [hc3] at h; simpa using h
  have hobj_ge_8 : 8 ≤ sol.obj := by
    by_cases hU1_ge2 : 2 ≤ U1.card
    · omega
    · by_cases hU1_0 : U1.card = 0
      · have hy_not1 : ∀ s ∈ ({{0, 1}, {1, 2}, {1, 3}, {1, 4}} : Finset (Finset (Fin 5))),
            sol.y s ≠ true := fun s hs hy ↦ by
          have : 0 < U1.card := Finset.card_pos.2 ⟨s, Finset.mem_filter.2 ⟨hs, hy⟩⟩
          omega
        have hc0_02 : plan.cover 0 = {0, 2} := by
          rcases hc0_opts with h | h | h
          · exact (hy_not1 {0, 1} (by decide) (h ▸ hy_cov 0)).elim
          · exact h
          · exact (hy_not1 {1, 2} (by decide) (h ▸ hy_cov 0)).elim
        have hc3_04 : plan.cover 3 = {0, 4} := by
          rcases hc3_opts with h | h | h
          · exact (hy_not1 {0, 1} (by decide) (h ▸ hy_cov 3)).elim
          · exact h
          · exact (hy_not1 {1, 4} (by decide) (h ▸ hy_cov 3)).elim
        have h02_U0 : ({0, 2} : Finset (Fin 5)) ∈ U0 :=
          Finset.mem_filter.2 ⟨by decide, hc0_02 ▸ hy_cov 0⟩
        have h04_U0 : ({0, 4} : Finset (Fin 5)) ∈ U0 :=
          Finset.mem_filter.2 ⟨by decide, hc3_04 ▸ hy_cov 3⟩
        have hU0_ge2 : 2 ≤ U0.card := by
          have hsub : ({{0, 2}, {0, 4}} : Finset (Finset (Fin 5))) ⊆ U0 := by
            intro s hs
            simp only [Finset.mem_insert, Finset.mem_singleton] at hs
            rcases hs with rfl | rfl <;> assumption
          exact (by decide : 2 ≤ ({{0, 2}, {0, 4}} : Finset (Finset (Fin 5))).card).trans
            (Finset.card_le_card hsub)
        omega
      · have hU1_1 : U1.card = 1 := by omega
        obtain ⟨u₁, hu₁⟩ := Finset.card_eq_one.1 hU1_1
        have hu₁_mem : u₁ ∈ ({{0, 1}, {1, 2}, {1, 3}, {1, 4}} : Finset (Finset (Fin 5))) :=
          (Finset.mem_filter.1 (hu₁ ▸ Finset.mem_singleton_self u₁)).1
        have hunsub1_ge1 : 1 ≤ (Finset.univ.filter fun c : Fin 4 ↦
            (1 : Fin 5) ∈ (example1 c).vars ∧ (1 : Fin 5) ∉ plan.cover c).card := by
          have hnot_all : ∃ c : Fin 4, (1 : Fin 5) ∈ (example1 c).vars ∧
              (1 : Fin 5) ∉ plan.cover c := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hu₁_mem
            rcases hu₁_mem with rfl | rfl | rfl | rfl
            · refine ⟨2, by rw [hv2]; decide, ?_⟩
              rcases hc2_opts with h | h | h
              · exfalso
                have : ({1, 3} : Finset (Fin 5)) ∈ U1 :=
                  Finset.mem_filter.2 ⟨by decide, h ▸ hy_cov 2⟩
                rw [hu₁, Finset.mem_singleton] at this; revert this; decide
              · exfalso
                have : ({1, 4} : Finset (Fin 5)) ∈ U1 :=
                  Finset.mem_filter.2 ⟨by decide, h ▸ hy_cov 2⟩
                rw [hu₁, Finset.mem_singleton] at this; revert this; decide
              · rw [h]; decide
            · refine ⟨2, by rw [hv2]; decide, ?_⟩
              rcases hc2_opts with h | h | h
              · exfalso
                have : ({1, 3} : Finset (Fin 5)) ∈ U1 :=
                  Finset.mem_filter.2 ⟨by decide, h ▸ hy_cov 2⟩
                rw [hu₁, Finset.mem_singleton] at this; revert this; decide
              · exfalso
                have : ({1, 4} : Finset (Fin 5)) ∈ U1 :=
                  Finset.mem_filter.2 ⟨by decide, h ▸ hy_cov 2⟩
                rw [hu₁, Finset.mem_singleton] at this; revert this; decide
              · rw [h]; decide
            · refine ⟨0, by rw [hv0]; decide, ?_⟩
              rcases hc0_opts with h | h | h
              · exfalso
                have : ({0, 1} : Finset (Fin 5)) ∈ U1 :=
                  Finset.mem_filter.2 ⟨by decide, h ▸ hy_cov 0⟩
                rw [hu₁, Finset.mem_singleton] at this; revert this; decide
              · rw [h]; decide
              · exfalso
                have : ({1, 2} : Finset (Fin 5)) ∈ U1 :=
                  Finset.mem_filter.2 ⟨by decide, h ▸ hy_cov 0⟩
                rw [hu₁, Finset.mem_singleton] at this; revert this; decide
            · refine ⟨0, by rw [hv0]; decide, ?_⟩
              rcases hc0_opts with h | h | h
              · exfalso
                have : ({0, 1} : Finset (Fin 5)) ∈ U1 :=
                  Finset.mem_filter.2 ⟨by decide, h ▸ hy_cov 0⟩
                rw [hu₁, Finset.mem_singleton] at this; revert this; decide
              · rw [h]; decide
              · exfalso
                have : ({1, 2} : Finset (Fin 5)) ∈ U1 :=
                  Finset.mem_filter.2 ⟨by decide, h ▸ hy_cov 0⟩
                rw [hu₁, Finset.mem_singleton] at this; revert this; decide
          obtain ⟨c, hc1', hc2'⟩ := hnot_all
          exact Finset.card_pos.2 ⟨c, Finset.mem_filter.2 ⟨Finset.mem_univ c, hc1', hc2'⟩⟩
        omega
  have huniq : sol.obj ≤ 8 →
      sol.obj = 8 ∧
      sol.subCount = 2 ∧
      (∀ s : Finset (Fin 5), sol.y s = true ↔ s = {0, 2} ∨ s = {1, 4}) ∧
      plan.cover = example1OptimalPlan.cover := by
    intro hle8
    have hobj8 : sol.obj = 8 := le_antisymm hle8 hobj_ge_8
    have hU1_1 : U1.card = 1 := by
      by_contra hne1
      by_cases h0 : U1.card = 0
      · have hy_not1 : ∀ s ∈ ({{0, 1}, {1, 2}, {1, 3}, {1, 4}} : Finset (Finset (Fin 5))),
            sol.y s ≠ true := fun s hs hy ↦ by
          have : 0 < U1.card := Finset.card_pos.2 ⟨s, Finset.mem_filter.2 ⟨hs, hy⟩⟩
          omega
        have hc0_02 : plan.cover 0 = {0, 2} := by
          rcases hc0_opts with h | h | h
          · exact (hy_not1 {0, 1} (by decide) (h ▸ hy_cov 0)).elim
          · exact h
          · exact (hy_not1 {1, 2} (by decide) (h ▸ hy_cov 0)).elim
        have hc3_04 : plan.cover 3 = {0, 4} := by
          rcases hc3_opts with h | h | h
          · exact (hy_not1 {0, 1} (by decide) (h ▸ hy_cov 3)).elim
          · exact h
          · exact (hy_not1 {1, 4} (by decide) (h ▸ hy_cov 3)).elim
        have hsub : ({{0, 2}, {0, 4}} : Finset (Finset (Fin 5))) ⊆ U0 := by
          intro s hs; simp only [Finset.mem_insert, Finset.mem_singleton] at hs
          rcases hs with rfl | rfl
          · exact Finset.mem_filter.2 ⟨by decide, hc0_02 ▸ hy_cov 0⟩
          · exact Finset.mem_filter.2 ⟨by decide, hc3_04 ▸ hy_cov 3⟩
        have hU0_ge2 : 2 ≤ U0.card :=
          (by decide : 2 ≤ ({{0, 2}, {0, 4}} : Finset (Finset (Fin 5))).card).trans
            (Finset.card_le_card hsub)
        omega
      · omega
    obtain ⟨u₁, hu₁⟩ := Finset.card_eq_one.1 hU1_1
    have hu₁_mem : u₁ ∈ ({{0, 1}, {1, 2}, {1, 3}, {1, 4}} : Finset (Finset (Fin 5))) :=
      (Finset.mem_filter.1 (hu₁ ▸ Finset.mem_singleton_self u₁)).1
    have hy_of_U1 : ∀ s ∈ ({{0, 1}, {1, 2}, {1, 3}, {1, 4}} : Finset (Finset (Fin 5))),
        sol.y s = true ↔ s = u₁ := fun s hs ↦ by
      constructor
      · intro hy
        have : s ∈ U1 := Finset.mem_filter.2 ⟨hs, hy⟩
        rwa [hu₁, Finset.mem_singleton] at this
      · intro hEq
        rw [hEq]
        have hu₁_U1 : u₁ ∈ U1 := by rw [hu₁]; exact Finset.mem_singleton_self u₁
        exact (Finset.mem_filter.1 hu₁_U1).2
    have hu₁_eq : u₁ = {1, 4} := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu₁_mem
      rcases hu₁_mem with rfl | rfl | rfl | rfl
      · exfalso
        have hy01 : sol.y {0, 1} = true := (hy_of_U1 {0, 1} (by decide)).2 rfl
        have h01_U0 : ({0, 1} : Finset (Fin 5)) ∈ U0 := Finset.mem_filter.2 ⟨by decide, hy01⟩
        have hc2_34 : plan.cover 2 = {3, 4} := by
          rcases hc2_opts with h | h | h
          · exfalso; have := (hy_of_U1 {1, 3} (by decide)).1 (h ▸ hy_cov 2); revert this; decide
          · exfalso; have := (hy_of_U1 {1, 4} (by decide)).1 (h ▸ hy_cov 2); revert this; decide
          · exact h
        rcases hc1_opts with h | h | h
        · have hsub : ({{0, 1}, {0, 2}} : Finset (Finset (Fin 5))) ⊆ U0 := by
            intro s hs; simp only [Finset.mem_insert, Finset.mem_singleton] at hs
            rcases hs with rfl | rfl
            · exact h01_U0
            · exact Finset.mem_filter.2 ⟨by decide, h ▸ hy_cov 1⟩
          have hU0_ge2 : 2 ≤ U0.card :=
            (by decide : 2 ≤ ({{0, 1}, {0, 2}} : Finset (Finset (Fin 5))).card).trans
              (Finset.card_le_card hsub)
          omega
        · have hsub : ({{0, 1}, {0, 3}} : Finset (Finset (Fin 5))) ⊆ U0 := by
            intro s hs; simp only [Finset.mem_insert, Finset.mem_singleton] at hs
            rcases hs with rfl | rfl
            · exact h01_U0
            · exact Finset.mem_filter.2 ⟨by decide, h ▸ hy_cov 1⟩
          have hU0_ge2 : 2 ≤ U0.card :=
            (by decide : 2 ≤ ({{0, 1}, {0, 3}} : Finset (Finset (Fin 5))).card).trans
              (Finset.card_le_card hsub)
          omega
        · have hsub : ({{2, 3}, {3, 4}} : Finset (Finset (Fin 5))) ⊆ U3 := by
            intro s hs; simp only [Finset.mem_insert, Finset.mem_singleton] at hs
            rcases hs with rfl | rfl
            · exact Finset.mem_filter.2 ⟨by decide, h ▸ hy_cov 1⟩
            · exact Finset.mem_filter.2 ⟨by decide, hc2_34 ▸ hy_cov 2⟩
          have hU3_ge2 : 2 ≤ U3.card :=
            (by decide : 2 ≤ ({{2, 3}, {3, 4}} : Finset (Finset (Fin 5))).card).trans
              (Finset.card_le_card hsub)
          omega
      · exfalso
        have hc2_34 : plan.cover 2 = {3, 4} := by
          rcases hc2_opts with h | h | h
          · exfalso; have := (hy_of_U1 {1, 3} (by decide)).1 (h ▸ hy_cov 2); revert this; decide
          · exfalso; have := (hy_of_U1 {1, 4} (by decide)).1 (h ▸ hy_cov 2); revert this; decide
          · exact h
        have hc3_04 : plan.cover 3 = {0, 4} := by
          rcases hc3_opts with h | h | h
          · exfalso; have := (hy_of_U1 {0, 1} (by decide)).1 (h ▸ hy_cov 3); revert this; decide
          · exact h
          · exfalso; have := (hy_of_U1 {1, 4} (by decide)).1 (h ▸ hy_cov 3); revert this; decide
        have hsub : ({2, 3} : Finset (Fin 4)) ⊆ Finset.univ.filter (fun c : Fin 4 ↦
            (1 : Fin 5) ∈ (example1 c).vars ∧ (1 : Fin 5) ∉ plan.cover c) := by
          intro c hc
          simp only [Finset.mem_insert, Finset.mem_singleton] at hc
          rcases hc with rfl | rfl
          · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [hv2]; decide,
              by rw [hc2_34]; decide⟩
          · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [hv3]; decide,
              by rw [hc3_04]; decide⟩
        have hge2 : 2 ≤ (Finset.univ.filter fun c : Fin 4 ↦
            (1 : Fin 5) ∈ (example1 c).vars ∧ (1 : Fin 5) ∉ plan.cover c).card :=
          (by decide : 2 ≤ ({2, 3} : Finset (Fin 4)).card).trans (Finset.card_le_card hsub)
        omega
      · exfalso
        have hc0_02 : plan.cover 0 = {0, 2} := by
          rcases hc0_opts with h | h | h
          · exfalso; have := (hy_of_U1 {0, 1} (by decide)).1 (h ▸ hy_cov 0); revert this; decide
          · exact h
          · exfalso; have := (hy_of_U1 {1, 2} (by decide)).1 (h ▸ hy_cov 0); revert this; decide
        have hc3_04 : plan.cover 3 = {0, 4} := by
          rcases hc3_opts with h | h | h
          · exfalso; have := (hy_of_U1 {0, 1} (by decide)).1 (h ▸ hy_cov 3); revert this; decide
          · exact h
          · exfalso; have := (hy_of_U1 {1, 4} (by decide)).1 (h ▸ hy_cov 3); revert this; decide
        have hsub : ({0, 3} : Finset (Fin 4)) ⊆ Finset.univ.filter (fun c : Fin 4 ↦
            (1 : Fin 5) ∈ (example1 c).vars ∧ (1 : Fin 5) ∉ plan.cover c) := by
          intro c hc
          simp only [Finset.mem_insert, Finset.mem_singleton] at hc
          rcases hc with rfl | rfl
          · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [hv0]; decide,
              by rw [hc0_02]; decide⟩
          · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [hv3]; decide,
              by rw [hc3_04]; decide⟩
        have hge2 : 2 ≤ (Finset.univ.filter fun c : Fin 4 ↦
            (1 : Fin 5) ∈ (example1 c).vars ∧ (1 : Fin 5) ∉ plan.cover c).card :=
          (by decide : 2 ≤ ({0, 3} : Finset (Fin 4)).card).trans (Finset.card_le_card hsub)
        omega
      · rfl
    subst hu₁_eq
    have hy14 : sol.y {1, 4} = true := (hy_of_U1 {1, 4} (by decide)).2 rfl
    have hc0_02 : plan.cover 0 = {0, 2} := by
      rcases hc0_opts with h | h | h
      · exfalso; have := (hy_of_U1 {0, 1} (by decide)).1 (h ▸ hy_cov 0); revert this; decide
      · exact h
      · exfalso; have := (hy_of_U1 {1, 2} (by decide)).1 (h ▸ hy_cov 0); revert this; decide
    have hy02 : sol.y {0, 2} = true := hc0_02 ▸ hy_cov 0
    have hc0_unsub1 : (0 : Fin 4) ∈ Finset.univ.filter (fun c : Fin 4 ↦
        (1 : Fin 5) ∈ (example1 c).vars ∧ (1 : Fin 5) ∉ plan.cover c) :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [hv0]; decide, by rw [hc0_02]; decide⟩
    have hc2_14 : plan.cover 2 = {1, 4} := by
      rcases hc2_opts with h | h | h
      · exfalso; have := (hy_of_U1 {1, 3} (by decide)).1 (h ▸ hy_cov 2); revert this; decide
      · exact h
      · exfalso
        have hsub : ({0, 2} : Finset (Fin 4)) ⊆ Finset.univ.filter (fun c : Fin 4 ↦
            (1 : Fin 5) ∈ (example1 c).vars ∧ (1 : Fin 5) ∉ plan.cover c) := by
          intro c hc; simp only [Finset.mem_insert, Finset.mem_singleton] at hc
          rcases hc with rfl | rfl
          · exact hc0_unsub1
          · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [hv2]; decide,
              by rw [h]; decide⟩
        have hge2 : 2 ≤ (Finset.univ.filter fun c : Fin 4 ↦
            (1 : Fin 5) ∈ (example1 c).vars ∧ (1 : Fin 5) ∉ plan.cover c).card :=
          (by decide : 2 ≤ ({0, 2} : Finset (Fin 4)).card).trans (Finset.card_le_card hsub)
        omega
    have hc3_14 : plan.cover 3 = {1, 4} := by
      rcases hc3_opts with h | h | h
      · exfalso; have := (hy_of_U1 {0, 1} (by decide)).1 (h ▸ hy_cov 3); revert this; decide
      · exfalso
        have hsub : ({0, 3} : Finset (Fin 4)) ⊆ Finset.univ.filter (fun c : Fin 4 ↦
            (1 : Fin 5) ∈ (example1 c).vars ∧ (1 : Fin 5) ∉ plan.cover c) := by
          intro c hc; simp only [Finset.mem_insert, Finset.mem_singleton] at hc
          rcases hc with rfl | rfl
          · exact hc0_unsub1
          · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [hv3]; decide,
              by rw [h]; decide⟩
        have hge2 : 2 ≤ (Finset.univ.filter fun c : Fin 4 ↦
            (1 : Fin 5) ∈ (example1 c).vars ∧ (1 : Fin 5) ∉ plan.cover c).card :=
          (by decide : 2 ≤ ({0, 3} : Finset (Fin 4)).card).trans (Finset.card_le_card hsub)
        omega
      · exact h
    have hc3_unsub0 : 1 ≤ (Finset.univ.filter fun c : Fin 4 ↦
        (0 : Fin 5) ∈ (example1 c).vars ∧ (0 : Fin 5) ∉ plan.cover c).card :=
      Finset.card_pos.2 ⟨3, Finset.mem_filter.2 ⟨Finset.mem_univ _,
        by rw [hv3]; decide, by rw [hc3_14]; decide⟩⟩
    have hU0_le1 : U0.card ≤ 1 := by omega
    have hy03_f : sol.y {0, 3} ≠ true := fun hy ↦ by
      have hsub : ({{0, 2}, {0, 3}} : Finset (Finset (Fin 5))) ⊆ U0 := by
        intro s hs; simp only [Finset.mem_insert, Finset.mem_singleton] at hs
        rcases hs with rfl | rfl <;> exact Finset.mem_filter.2 ⟨by decide, by assumption⟩
      have : 2 ≤ U0.card :=
        (by decide : 2 ≤ ({{0, 2}, {0, 3}} : Finset (Finset (Fin 5))).card).trans
          (Finset.card_le_card hsub)
      omega
    have hy04_f : sol.y {0, 4} ≠ true := fun hy ↦ by
      have hsub : ({{0, 2}, {0, 4}} : Finset (Finset (Fin 5))) ⊆ U0 := by
        intro s hs; simp only [Finset.mem_insert, Finset.mem_singleton] at hs
        rcases hs with rfl | rfl <;> exact Finset.mem_filter.2 ⟨by decide, by assumption⟩
      have : 2 ≤ U0.card :=
        (by decide : 2 ≤ ({{0, 2}, {0, 4}} : Finset (Finset (Fin 5))).card).trans
          (Finset.card_le_card hsub)
      omega
    have hU2_le1 : U2.card ≤ 1 := by omega
    have hy23_f : sol.y {2, 3} ≠ true := fun hy ↦ by
      have hsub : ({{0, 2}, {2, 3}} : Finset (Finset (Fin 5))) ⊆ U2 := by
        intro s hs; simp only [Finset.mem_insert, Finset.mem_singleton] at hs
        rcases hs with rfl | rfl <;> exact Finset.mem_filter.2 ⟨by decide, by assumption⟩
      have : 2 ≤ U2.card :=
        (by decide : 2 ≤ ({{0, 2}, {2, 3}} : Finset (Finset (Fin 5))).card).trans
          (Finset.card_le_card hsub)
      omega
    have hc1_02 : plan.cover 1 = {0, 2} := by
      rcases hc1_opts with h | h | h
      · exact h
      · exact (hy03_f (h ▸ hy_cov 1)).elim
      · exact (hy23_f (h ▸ hy_cov 1)).elim
    have hy34_f : sol.y {3, 4} ≠ true := fun hy ↦ by
      have hU3_eq : U3 = {{3, 4}} := by
        ext s
        simp only [U3, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl | rfl | rfl, hys⟩
          · exact (hy03_f hys).elim
          · have := (hy_of_U1 {1, 3} (by decide)).1 hys; revert this; decide
          · exact (hy23_f hys).elim
          · rfl
        · rintro rfl; exact ⟨Or.inr (Or.inr (Or.inr rfl)), hy⟩
      have hP3U_eq : P3U = ∅ := by
        ext s
        simp only [P3U, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
          Finset.notMem_empty, iff_false, not_and]
        rintro (rfl | rfl | rfl) hys
        · exact hy03_f hys
        · have := (hy_of_U1 {1, 3} (by decide)).1 hys; revert this; decide
        · exact hy23_f hys
      have hsub : ({1, 2} : Finset (Fin 4)) ⊆ Finset.univ.filter (fun c : Fin 4 ↦
          (3 : Fin 5) ∈ (example1 c).vars ∧ (3 : Fin 5) ∉ plan.cover c) := by
        intro c hc; simp only [Finset.mem_insert, Finset.mem_singleton] at hc
        rcases hc with rfl | rfl
        · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [hv1]; decide,
            by rw [hc1_02]; decide⟩
        · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [hv2]; decide,
            by rw [hc2_14]; decide⟩
      have hge2 : 2 ≤ (Finset.univ.filter fun c : Fin 4 ↦
          (3 : Fin 5) ∈ (example1 c).vars ∧ (3 : Fin 5) ∉ plan.cover c).card :=
        (by decide : 2 ≤ ({1, 2} : Finset (Fin 4)).card).trans (Finset.card_le_card hsub)
      rw [hU3_eq, hP3U_eq] at h3_bound
      simp at h3_bound
      omega
    have hy_iff : ∀ s : Finset (Fin 5), sol.y s = true ↔ s = {0, 2} ∨ s = {1, 4} := by
      intro s
      constructor
      · intro hys
        have hsS := sol.y_support s hys
        rw [hS] at hsS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hsS
        rcases hsS with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · have := (hy_of_U1 {0, 1} (by decide)).1 hys; revert this; decide
        · exact Or.inl rfl
        · exact (hy03_f hys).elim
        · exact (hy04_f hys).elim
        · have := (hy_of_U1 {1, 2} (by decide)).1 hys; revert this; decide
        · have := (hy_of_U1 {1, 3} (by decide)).1 hys; revert this; decide
        · exact Or.inr rfl
        · exact (hy23_f hys).elim
        · exact (hy34_f hys).elim
      · rintro (rfl | rfl)
        · exact hy02
        · exact hy14
    have hsc2 : sol.subCount = 2 := by
      rw [GVSIPSolution.subCount_eq_card_filter]
      have hflt : (allCandidatePairs example1).filter (fun s ↦ sol.y s = true) =
          {{0, 2}, {1, 4}} := by
        ext s
        simp only [Finset.mem_filter, hy_iff, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · exact And.right
        · rintro (rfl | rfl)
          · exact ⟨by rw [hS]; decide, Or.inl rfl⟩
          · exact ⟨by rw [hS]; decide, Or.inr rfl⟩
      rw [hflt]; decide
    have hcov_eq : plan.cover = example1OptimalPlan.cover := by
      rw [example1OptimalPlan_cover]
      funext c
      fin_cases c
      · exact hc0_02
      · exact hc1_02
      · exact hc2_14
      · exact hc3_14
    exact ⟨hobj8, hsc2, hy_iff, hcov_eq⟩
  refine ⟨hobj_ge_8, ?_, huniq⟩
  rw [GVSIPSolution.objective_le_iff_lex]
  obtain ⟨hopt_obj, hopt_sc, _⟩ := example1OptimalIP_values
  by_cases h8 : sol.obj ≤ 8
  · right
    obtain ⟨h8', hsc2, _⟩ := huniq h8
    exact ⟨hopt_obj.trans h8'.symm, by rw [hopt_sc, hsc2]⟩
  · left
    omega

end Example1GlobalIPOptimality

section Example1GreedyHeuristic

private theorem example1_initial_coverage :
    (∀ s ∈ allCandidatePairs example1,
      ((Finset.univ : Finset (Fin 4)).filter fun c ↦ s ∈ clausePairs (example1 c)).card ≤ 2) ∧
    ((Finset.univ : Finset (Fin 4)).filter fun c ↦
      ({0, 2} : Finset (Fin 5)) ∈ clausePairs (example1 c)).card = 2 ∧
    ((Finset.univ : Finset (Fin 4)).filter fun c ↦
      ({0, 1} : Finset (Fin 5)) ∈ clausePairs (example1 c)).card = 2 := by
  obtain ⟨hc0, hc1, hc2, hc3⟩ := example1_clausePairs_eq
  have hS := example1_allCandidatePairs_eq
  have hcard_eq : ∀ s : Finset (Fin 5),
      ((Finset.univ : Finset (Fin 4)).filter fun c ↦ s ∈ clausePairs (example1 c)) =
      (Finset.univ : Finset (Fin 4)).filter fun c ↦
        s ∈ (![({{0, 1}, {0, 2}, {1, 2}} : Finset (Finset (Fin 5))),
              {{0, 2}, {0, 3}, {2, 3}},
              {{1, 3}, {1, 4}, {3, 4}},
              {{0, 1}, {0, 4}, {1, 4}}] c) := by
    intro s; ext c; fin_cases c <;> simp [hc0, hc1, hc2, hc3]
  refine ⟨?_, ?_, ?_⟩
  · intro s hs
    rw [hS] at hs
    rw [hcard_eq s]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · rw [hcard_eq]; decide
  · rw [hcard_eq]; decide

private theorem greedyLoop_congr {V C : Type*} [DecidableEq V] [DecidableEq C]
    {I : C → ThreeClause V} (sel : GreedySelector I) {U₁ U₂ : Finset C} {S : Finset (Finset V)}
    (hU : U₁ = U₂) (h₁ : ∀ c ∈ U₁, ∃ s ∈ S, s ∈ clausePairs (I c))
    (h₂ : ∀ c ∈ U₂, ∃ s ∈ S, s ∈ clausePairs (I c)) :
    greedyLoop sel U₁ S h₁ = greedyLoop sel U₂ S h₂ := by
  subst hU; rfl

/-- **Greedy heuristic on Example 1 (`alg:covering`, `main.tex:666-683`)** (tie-breaking):
1. There exists a valid maximum-coverage tie-breaker `sel_opt` for Algorithm 1 on Example 1 that
   recovers the globally optimal 2-substitution plan (`{x₁, x₃}` and `{x₂, x₅}`, `Δ = 8`).
2. There exists a valid maximum-coverage tie-breaker `sel_sub` (breaking the initial 3-way tie
   with `{x₁, x₂}`) whose output requires `3` substitutions and strictly worse maximum degree
   `Δ ≥ 9`. -/
theorem example1_greedy_tie_break_sensitivity :
    (∃ sel_opt : GreedySelector example1,
      (greedyCoveringPlan example1 sel_opt).usedSubs = {{0, 2}, {1, 4}} ∧
      (greedyCoveringPlan example1 sel_opt).cover = example1OptimalPlan.cover) ∧
    (∃ sel_sub : GreedySelector example1,
      (greedyCoveringPlan example1 sel_sub).usedSubs.card = 3 ∧
      ∃ (_ : DecidableRel ((greedyCoveringPlan example1 sel_sub).toGVSDecomposition.fullGraph
        (allExpansionPairs example1)).Adj),
        9 ≤ ((greedyCoveringPlan example1 sel_sub).toGVSDecomposition.fullGraph
          (allExpansionPairs example1)).maxDegree) := by
  classical
  obtain ⟨hc0, hc1, hc2, hc3⟩ := example1_clausePairs_eq
  have hS := example1_allCandidatePairs_eq
  obtain ⟨hmax2, hcov02, hcov01⟩ := example1_initial_coverage
  let defSel := defaultGreedySelector example1
  let hcov_init : ∀ c ∈ (Finset.univ : Finset (Fin 4)),
      ∃ s ∈ allCandidatePairs example1, s ∈ clausePairs (example1 c) :=
    fun c _ ↦ ⟨{(example1 c).lit₁.1, (example1 c).lit₂.1},
      mem_allCandidatePairs_iff.2 ⟨c, mem_clausePairs_iff.2 (Or.inl rfl)⟩,
      mem_clausePairs_iff.2 (Or.inl rfl)⟩
  let sel_opt : GreedySelector example1 :=
    { pick := fun U S hU hcov ↦
        if U = Finset.univ ∧ S = allCandidatePairs example1 then {0, 2}
        else if U = {2, 3} ∧ ({1, 4} : Finset (Fin 5)) ∈ S then {1, 4}
        else defSel.pick U S hU hcov
      pick_mem := fun U S hU hcov ↦ by
        split_ifs with h1 h2
        · rw [h1.2, hS]; decide
        · exact h2.2
        · exact defSel.pick_mem U S hU hcov
      pick_max := fun U S hU hcov s' hs' ↦ by
        split_ifs with h1 h2
        · rw [h1.1, hcov02]
          exact hmax2 s' (h1.2 ▸ hs')
        · rw [h2.1]
          have h14 : (({2, 3} : Finset (Fin 4)).filter fun c ↦
              ({1, 4} : Finset (Fin 5)) ∈ clausePairs (example1 c)).card = 2 := by
            have hEq : (({2, 3} : Finset (Fin 4)).filter fun c ↦
                ({1, 4} : Finset (Fin 5)) ∈ clausePairs (example1 c)) = {2, 3} := by
              ext c; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
              constructor
              · exact And.left
              · rintro (rfl | rfl)
                · exact ⟨Or.inl rfl, by rw [hc2]; decide⟩
                · exact ⟨Or.inr rfl, by rw [hc3]; decide⟩
            rw [hEq]; decide
          rw [h14]
          exact (Finset.card_filter_le _ _).trans (by decide)
        · exact defSel.pick_max U S hU hcov s' hs' }
  let sel_sub : GreedySelector example1 :=
    { pick := fun U S hU hcov ↦
        if U = Finset.univ ∧ S = allCandidatePairs example1 then {0, 1}
        else defSel.pick U S hU hcov
      pick_mem := fun U S hU hcov ↦ by
        split_ifs with h1
        · rw [h1.2, hS]; decide
        · exact defSel.pick_mem U S hU hcov
      pick_max := fun U S hU hcov s' hs' ↦ by
        split_ifs with h1
        · rw [h1.1, hcov01]
          exact hmax2 s' (h1.2 ▸ hs')
        · exact defSel.pick_max U S hU hcov s' hs' }
  refine ⟨⟨sel_opt, ?_, ?_⟩, ⟨sel_sub, ?_, inferInstance, ?_⟩⟩
  · have hEq := greedyCoveringPlan_eq_greedyLoop example1 sel_opt hcov_init
    rw [hEq.1]
    obtain ⟨hcov1, hstep1⟩ := greedyLoop_nonempty sel_opt Finset.univ
      (allCandidatePairs example1) ⟨0, Finset.mem_univ 0⟩ hcov_init
    have hp1 : sel_opt.pick Finset.univ (allCandidatePairs example1)
        ⟨0, Finset.mem_univ 0⟩ hcov_init = {0, 2} := by
      simp [sel_opt]
    have hcovSet1 : ((Finset.univ : Finset (Fin 4)).filter fun c ↦
        ({0, 2} : Finset (Fin 5)) ∈ clausePairs (example1 c)) = {0, 1} := by
      ext c
      rcases (by omega : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3) with rfl | rfl | rfl | rfl <;>
        (simp only [Finset.mem_filter, Finset.mem_univ, true_and, hc0, hc1, hc2, hc3]; decide)
    have hU1 : (Finset.univ : Finset (Fin 4)) \ {0, 1} = {2, 3} := by decide
    rw [hstep1]
    simp only [hp1, hcovSet1, hU1]
    have h14_mem : ({1, 4} : Finset (Fin 5)) ∈ (allCandidatePairs example1).erase {0, 2} := by
      rw [hS]; decide
    have hcov1' : ∀ c ∈ ({2, 3} : Finset (Fin 4)),
        ∃ t ∈ (allCandidatePairs example1).erase {0, 2}, t ∈ clausePairs (example1 c) := by
      simpa [hp1, hcovSet1, hU1] using hcov1
    obtain ⟨hcov2, hstep2⟩ := greedyLoop_nonempty sel_opt {2, 3}
      ((allCandidatePairs example1).erase {0, 2}) ⟨2, by decide⟩ hcov1'
    have hp2 : sel_opt.pick {2, 3} ((allCandidatePairs example1).erase {0, 2})
        ⟨2, by decide⟩ hcov1' = {1, 4} := by
      have hne_univ : ({2, 3} : Finset (Fin 4)) ≠ Finset.univ := by decide
      simp [sel_opt, hne_univ, h14_mem]
    have hcovSet2 : (({2, 3} : Finset (Fin 4)).filter fun c ↦
        ({1, 4} : Finset (Fin 5)) ∈ clausePairs (example1 c)) = {2, 3} := by
      ext c
      rcases (by omega : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3) with rfl | rfl | rfl | rfl <;>
        (simp only [Finset.mem_filter, hc0, hc1, hc2, hc3]; decide)
    have hU2 : ({2, 3} : Finset (Fin 4)) \ {2, 3} = ∅ := by decide
    have hstep2' : greedyLoop sel_opt {2, 3} ((allCandidatePairs example1).erase {0, 2}) hcov1' =
        ({{1, 4}}, fun c ↦ if c ∈ ({2, 3} : Finset (Fin 4)) then {1, 4} else ∅) := by
      rw [hstep2]
      simp only [hp2, hcovSet2, hU2, greedyLoop_empty]
      rfl
    have hstep2_1 : (greedyLoop sel_opt {2, 3}
        ((allCandidatePairs example1).erase {0, 2}) hcov1').1 = {{1, 4}} :=
      congrArg Prod.fst hstep2'
    change insert {0, 2} (greedyLoop sel_opt {2, 3}
      ((allCandidatePairs example1).erase {0, 2}) hcov1').1 = {{0, 2}, {1, 4}}
    rw [hstep2_1]
  · have hEq := greedyCoveringPlan_eq_greedyLoop example1 sel_opt hcov_init
    rw [hEq.2, example1OptimalPlan_cover]
    obtain ⟨hcov1, hstep1⟩ := greedyLoop_nonempty sel_opt Finset.univ
      (allCandidatePairs example1) ⟨0, Finset.mem_univ 0⟩ hcov_init
    have hp1 : sel_opt.pick Finset.univ (allCandidatePairs example1)
        ⟨0, Finset.mem_univ 0⟩ hcov_init = {0, 2} := by simp [sel_opt]
    have hcovSet1 : ((Finset.univ : Finset (Fin 4)).filter fun c ↦
        ({0, 2} : Finset (Fin 5)) ∈ clausePairs (example1 c)) = {0, 1} := by
      ext c
      rcases (by omega : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3) with rfl | rfl | rfl | rfl <;>
        (simp only [Finset.mem_filter, Finset.mem_univ, true_and, hc0, hc1, hc2, hc3]; decide)
    have hU1 : (Finset.univ : Finset (Fin 4)) \ {0, 1} = {2, 3} := by decide
    have h14_mem : ({1, 4} : Finset (Fin 5)) ∈ (allCandidatePairs example1).erase {0, 2} := by
      rw [hS]; decide
    have hcov1' : ∀ c ∈ ({2, 3} : Finset (Fin 4)),
        ∃ t ∈ (allCandidatePairs example1).erase {0, 2}, t ∈ clausePairs (example1 c) := by
      simpa [hp1, hcovSet1, hU1] using hcov1
    obtain ⟨_, hstep2⟩ := greedyLoop_nonempty sel_opt {2, 3}
      ((allCandidatePairs example1).erase {0, 2}) ⟨2, by decide⟩ hcov1'
    have hp2 : sel_opt.pick {2, 3} ((allCandidatePairs example1).erase {0, 2})
        ⟨2, by decide⟩ hcov1' = {1, 4} := by
      have hne_univ : ({2, 3} : Finset (Fin 4)) ≠ Finset.univ := by decide
      simp [sel_opt, hne_univ, h14_mem]
    have hcovSet2 : (({2, 3} : Finset (Fin 4)).filter fun c ↦
        ({1, 4} : Finset (Fin 5)) ∈ clausePairs (example1 c)) = {2, 3} := by
      ext c
      rcases (by omega : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3) with rfl | rfl | rfl | rfl <;>
        (simp only [Finset.mem_filter, hc0, hc1, hc2, hc3]; decide)
    have hU2 : ({2, 3} : Finset (Fin 4)) \ {2, 3} = ∅ := by decide
    have hstep2_2 : (greedyLoop sel_opt {2, 3}
        ((allCandidatePairs example1).erase {0, 2}) hcov1').2 =
        fun c ↦ if c ∈ ({2, 3} : Finset (Fin 4)) then ({1, 4} : Finset (Fin 5)) else ∅ := by
      rw [hstep2]; simp only [hp2, hcovSet2, hU2, greedyLoop_empty]
    funext c
    rw [hstep1]
    dsimp only
    simp only [hp1, hcovSet1]
    have hrec2 : (greedyLoop sel_opt ((Finset.univ : Finset (Fin 4)) \ {0, 1})
        ((allCandidatePairs example1).erase {0, 2}) (by simpa [hp1, hcovSet1] using hcov1)).2 c =
        if c ∈ ({2, 3} : Finset (Fin 4)) then ({1, 4} : Finset (Fin 5)) else ∅ := by
      have hEqRec := greedyLoop_congr sel_opt hU1 (by simpa [hp1, hcovSet1] using hcov1) hcov1'
      rw [hEqRec, hstep2_2]
    rw [hrec2]
    fin_cases c <;> decide
  · let plan := greedyCoveringPlan example1 sel_sub
    have hEq := greedyCoveringPlan_eq_greedyLoop example1 sel_sub hcov_init
    obtain ⟨hcov1, hstep1⟩ := greedyLoop_nonempty sel_sub Finset.univ
      (allCandidatePairs example1) ⟨0, Finset.mem_univ 0⟩ hcov_init
    have hp1 : sel_sub.pick Finset.univ (allCandidatePairs example1)
        ⟨0, Finset.mem_univ 0⟩ hcov_init = {0, 1} := by simp [sel_sub]
    have hcovSet1 : ((Finset.univ : Finset (Fin 4)).filter fun c ↦
        ({0, 1} : Finset (Fin 5)) ∈ clausePairs (example1 c)) = {0, 3} := by
      ext c
      rcases (by omega : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3) with rfl | rfl | rfl | rfl <;>
        (simp only [Finset.mem_filter, Finset.mem_univ, true_and, hc0, hc1, hc2, hc3]; decide)
    have hU1 : (Finset.univ : Finset (Fin 4)) \ {0, 3} = {1, 2} := by decide
    have hcov1' : ∀ c ∈ ({1, 2} : Finset (Fin 4)),
        ∃ t ∈ (allCandidatePairs example1).erase {0, 1}, t ∈ clausePairs (example1 c) := by
      simpa [hp1, hcovSet1, hU1] using hcov1
    have hdisj12 : Disjoint (clausePairs (example1 1)) (clausePairs (example1 2)) := by
      rw [hc1, hc2]; decide
    have hused_eq : plan.usedSubs =
        insert {0, 1} (greedyLoop sel_sub {1, 2}
          ((allCandidatePairs example1).erase {0, 1}) hcov1').1 := by
      have h1 := hEq.1
      rw [hstep1] at h1
      simpa [plan, hp1, hcovSet1, hU1] using h1
    have hrec_card_le : (greedyLoop sel_sub {1, 2}
        ((allCandidatePairs example1).erase {0, 1}) hcov1').1.card ≤ 2 := by
      obtain ⟨hcov2, hstep2⟩ := greedyLoop_nonempty sel_sub {1, 2}
        ((allCandidatePairs example1).erase {0, 1}) ⟨1, by decide⟩ hcov1'
      let s₂ := sel_sub.pick {1, 2} ((allCandidatePairs example1).erase {0, 1})
        ⟨1, by decide⟩ hcov1'
      have hs₂_cov : 0 < (({1, 2} : Finset (Fin 4)).filter fun c ↦
          s₂ ∈ clausePairs (example1 c)).card :=
        sel_sub.pick_covers_pos _ _ _ _
      have hs₂_le1 : (({1, 2} : Finset (Fin 4)).filter fun c ↦
          s₂ ∈ clausePairs (example1 c)).card ≤ 1 := by
        refine Finset.card_le_one.2 fun a ha b hb ↦ ?_
        have ha' := Finset.mem_filter.1 ha
        have hb' := Finset.mem_filter.1 hb
        have ha12 : a = 1 ∨ a = 2 := by simpa using ha'.1
        have hb12 : b = 1 ∨ b = 2 := by simpa using hb'.1
        rcases ha12 with rfl | rfl <;> rcases hb12 with rfl | rfl
        · rfl
        · exact (Finset.disjoint_left.1 hdisj12 ha'.2 hb'.2).elim
        · exact (Finset.disjoint_left.1 hdisj12 hb'.2 ha'.2).elim
        · rfl
      have hU2_card : (({1, 2} : Finset (Fin 4)) \ (({1, 2} : Finset (Fin 4)).filter fun c ↦
          s₂ ∈ clausePairs (example1 c))).card = 1 := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.2 (Finset.filter_subset _ _)]
        have : ({1, 2} : Finset (Fin 4)).card = 2 := by decide
        omega
      obtain ⟨c_rem, hc_rem⟩ := Finset.card_eq_one.1 hU2_card
      rw [hstep2]
      dsimp only
      let S₂ := ((allCandidatePairs example1).erase {0, 1}).erase s₂
      have hcov2' : ∀ c ∈ ({c_rem} : Finset (Fin 4)), ∃ t ∈ S₂, t ∈ clausePairs (example1 c) :=
        fun c hc ↦ hcov2 c (hc_rem.symm ▸ hc)
      obtain ⟨_, hstep3⟩ := greedyLoop_nonempty sel_sub {c_rem} S₂
        ⟨c_rem, Finset.mem_singleton_self c_rem⟩ hcov2'
      have hcovSet3 : (({c_rem} : Finset (Fin 4)).filter fun c ↦
          sel_sub.pick {c_rem} S₂ ⟨c_rem, Finset.mem_singleton_self c_rem⟩ hcov2' ∈
            clausePairs (example1 c)) = {c_rem} := by
        have hpos3 := sel_sub.pick_covers_pos {c_rem} S₂
          ⟨c_rem, Finset.mem_singleton_self c_rem⟩ hcov2'
        exact Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by simpa using hpos3)
      have hstep3_1 : (greedyLoop sel_sub {c_rem} S₂ hcov2').1 =
          {sel_sub.pick {c_rem} S₂ ⟨c_rem, Finset.mem_singleton_self c_rem⟩ hcov2'} := by
        rw [hstep3]; simp only [hcovSet3, Finset.sdiff_self, greedyLoop_empty]; rfl
      have hEqRec2 : (greedyLoop sel_sub (({1, 2} : Finset (Fin 4)) \
          (({1, 2} : Finset (Fin 4)).filter fun c ↦ s₂ ∈ clausePairs (example1 c))) S₂ hcov2).1 =
          (greedyLoop sel_sub {c_rem} S₂ hcov2').1 :=
        congrArg Prod.fst (greedyLoop_congr sel_sub hc_rem hcov2 hcov2')
      change (insert s₂ (greedyLoop sel_sub _ S₂ hcov2).1).card ≤ 2
      rw [hEqRec2, hstep3_1]
      exact (Finset.card_insert_le _ _).trans (by simp)
    have hcard_le3 : plan.usedSubs.card ≤ 3 := by
      rw [hused_eq]
      exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right hrec_card_le 1)
    have h01_mem : ({0, 1} : Finset (Fin 5)) ∈ plan.usedSubs := by
      rw [hused_eq]; exact Finset.mem_insert_self _ _
    have hcov1_mem : plan.cover 1 ∈ plan.usedSubs := plan.cover_mem_used 1
    have hcov2_mem : plan.cover 2 ∈ plan.usedSubs := plan.cover_mem_used 2
    have hne1 : plan.cover 1 ≠ {0, 1} := fun h ↦ by
      have := plan.cover_mem 1; rw [h, hc1] at this; revert this; decide
    have hne2 : plan.cover 2 ≠ {0, 1} := fun h ↦ by
      have := plan.cover_mem 2; rw [h, hc2] at this; revert this; decide
    have hne12 : plan.cover 1 ≠ plan.cover 2 := fun h ↦
      Finset.disjoint_left.1 hdisj12 (plan.cover_mem 1) (h ▸ plan.cover_mem 2)
    have hcard_ge3 : 3 ≤ plan.usedSubs.card := by
      have hsub : ({{0, 1}, plan.cover 1, plan.cover 2} : Finset (Finset (Fin 5))) ⊆
          plan.usedSubs := by
        intro s hs; simp only [Finset.mem_insert, Finset.mem_singleton] at hs
        rcases hs with rfl | rfl | rfl <;> assumption
      have h3 : ({{0, 1}, plan.cover 1, plan.cover 2} : Finset (Finset (Fin 5))).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_pair hne12]
        simp [hne1.symm, hne2.symm]
      exact h3 ▸ Finset.card_le_card hsub
    exact le_antisymm hcard_le3 hcard_ge3
  · let plan := greedyCoveringPlan example1 sel_sub
    let sol := plan.toIPSolution example1_vars_injective
    have huniq := (example1_ip_global_optimum_unique sol).2.2
    have hobj_eq : sol.obj =
        (plan.toGVSDecomposition.fullGraph (allExpansionPairs example1)).maxDegree :=
      plan.toIPSolution_obj example1_vars_injective
    by_contra hlt9
    change ¬ 9 ≤ (plan.toGVSDecomposition.fullGraph (allExpansionPairs example1)).maxDegree at hlt9
    have hle8 : sol.obj ≤ 8 := by omega
    obtain ⟨_, _, hy_iff, _⟩ := huniq hle8
    have h01_mem : ({0, 1} : Finset (Fin 5)) ∈ plan.usedSubs := by
      have hEq := greedyCoveringPlan_eq_greedyLoop example1 sel_sub hcov_init
      obtain ⟨_, hstep1⟩ := greedyLoop_nonempty sel_sub Finset.univ
        (allCandidatePairs example1) ⟨0, Finset.mem_univ 0⟩ hcov_init
      have hp1 : sel_sub.pick Finset.univ (allCandidatePairs example1)
          ⟨0, Finset.mem_univ 0⟩ hcov_init = {0, 1} := by simp [sel_sub]
      have h1 := hEq.1
      rw [hstep1] at h1
      change ({0, 1} : Finset (Fin 5)) ∈ (greedyCoveringPlan example1 sel_sub).usedSubs
      rw [h1]; simp [hp1]
    have hy01 : sol.y {0, 1} = true := by
      rw [show sol = plan.toIPSolution example1_vars_injective from rfl,
        plan.toIPSolution_y example1_vars_injective]
      exact decide_eq_true h01_mem
    have hbad := (hy_iff {0, 1}).1 hy01
    revert hbad; decide

end Example1GreedyHeuristic

end Papers.arxiv_2108_03281
