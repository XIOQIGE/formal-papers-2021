/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Risheng Liu, Xuan Liu, Shangzhi Zeng, Jin
   Zhang, Yixuan Zhang, "Value-Function-based Sequential Minimization for Bi-level
   Optimization", arXiv:2110.04974 (v1), https://arxiv.org/abs/2110.04974. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_04974.Convergence

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FinCases

/-!
# Section 5.1 Euclidean Benchmarks for Optimistic and Constrained BLO

This module provides the concrete Euclidean benchmark problems from Section 5.1 of Liu, Liu, Zeng,
Zhang, and Zhang (`arXiv:2110.04974v1`) (with concrete Euclidean witnesses for Propositions 1–3
and Corollary 1 in `Papers.arxiv_2110_04974.Witnesses`):

1. **Section 5.1 constrained BLO benchmark**:
   - `conObjF`, `conObjf`, `conConstrh` on `ℝ × EuclideanSpace ℝ (Fin 2)` (`n = 2`, `a = 2`),
     proving `constrLowerSolSet`, `constrOptBilevelVal`, global minimum `x* = -2/3` with optimal
     value `32/3`, `BilevelAssumptions`, and strict joint lower-level feasibility.
2. **Section 5.1 unconstrained non-convex BLO benchmark (`\eqref{eq:non-convexExperiment}`)**:
   - `ncObjF`, `ncObjf` on `ℝ × EuclideanSpace ℝ (Fin 2)` (`n = 2`, `a = 2`, `c = (2, 2)`),
     proving non-convex countable lower-level solution sets, global minimum `x* = -2/3 + π`, and
     optimal value `(2/3) * (3 * π / 2 - 4)^2`.

## Main declarations

- `Papers.arxiv_2110_04974.conObjF`, `Papers.arxiv_2110_04974.conObjf`,
  `Papers.arxiv_2110_04974.conConstrh`,
  `Papers.arxiv_2110_04974.constrLowerSolSet_con_eq`,
  `Papers.arxiv_2110_04974.constrOptBilevelVal_con_eq`,
  `Papers.arxiv_2110_04974.isMinOn_con_opt`,
  `Papers.arxiv_2110_04974.bilevelAssumptions_con`,
  `Papers.arxiv_2110_04974.strictFeas_con`.
- `Papers.arxiv_2110_04974.ncObjF`, `Papers.arxiv_2110_04974.ncObjf`,
  `Papers.arxiv_2110_04974.ncOptX`, `Papers.arxiv_2110_04974.ncOptY`,
  `Papers.arxiv_2110_04974.mem_lowerSolSet_ncObjf_iff`,
  `Papers.arxiv_2110_04974.optBilevelVal_nc_ge`,
  `Papers.arxiv_2110_04974.isMinOn_nc_opt`.

## Source correspondence (`draft.tex`, `arXiv:2110.04974v1`)

- Section 5.1 (`\label{sec:8.1}`, Eq. `\eqref{eq:non-convexExperiment}`,
  lines 3200–3245, 3422–3514): `conObjF` through `isMinOn_nc_opt`.

## Formalization Notes

See `README.md#formalization-notes` and `Papers/arxiv_2110_04974/Errata.lean` for the
pessimistic variant discussed at `draft.tex` lines 3566–3567.
-/

@[expose] public section

noncomputable section

open Filter Set Topology Optimization.Bilevel

namespace Papers.arxiv_2110_04974

private abbrev Vec2 := EuclideanSpace ℝ (Fin 2)

private lemma vec2_eq_iff {y z : Vec2} : y = z ↔ y 0 = z 0 ∧ y 1 = z 1 := by
  rw [PiLp.ext_iff]
  exact ⟨fun h ↦ ⟨h 0, h 1⟩, fun ⟨h0, h1⟩ i ↦ by fin_cases i <;> assumption⟩

private lemma vec2_norm_sq (y : Vec2) : ‖y‖ ^ 2 = (y 0) ^ 2 + (y 1) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]

private lemma vec2_contDiff_coord (i : Fin 2) :
    ContDiff ℝ 1 (fun p : ℝ × Vec2 ↦ p.2 i) :=
  ((PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) i).comp (ContinuousLinearMap.snd ℝ ℝ Vec2)).contDiff

private def basisVec2 (i : Fin 2) (t : ℝ) : Vec2 :=
  !₂[if i = 0 then t else 0, if i = 1 then t else 0]

private lemma basisVec2_apply (i j : Fin 2) (t : ℝ) :
    basisVec2 i t j = if i = j then t else 0 := by
  fin_cases i <;> fin_cases j <;> rfl

private lemma basisVec2_norm (i : Fin 2) {t : ℝ} (ht : 0 ≤ t) :
    ‖basisVec2 i t‖ = t := by
  have hsq : ‖basisVec2 i t‖ ^ 2 = t ^ 2 := by
    rw [vec2_norm_sq, basisVec2_apply, basisVec2_apply]
    fin_cases i <;> simp
  exact (Real.sqrt_sq (norm_nonneg _)).symm.trans (hsq ▸ Real.sqrt_sq ht)

section ConstrainedBenchmark

/-- Upper-level objective `F(x, y) = (x - 2)^2 + (y₀ - 2)^2 + (y₁ - 2)^2` for the Section 5.1
constrained BLO benchmark (`n = 2`, `a = 2`, `draft.tex` line 3424). -/
def conObjF (p : ℝ × EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (p.1 - 2) ^ 2 + (p.2 0 - 2) ^ 2 + (p.2 1 - 2) ^ 2

/-- Lower-level objective `f(x, y) = sin(x + y₀ - 1) + sin(x + y₁ - 1)` for the Section 5.1
constrained BLO benchmark (`n = 2`, `c = (1, 1)`, `draft.tex` line 3425). -/
def conObjf (p : ℝ × EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.sin (p.1 + p.2 0 - 1) + Real.sin (p.1 + p.2 1 - 1)

/-- Lower-level constraints `hᵢ(x, y) = (x + yᵢ - 1/2)^2 - 1/4 ≤ 0` (`x + yᵢ ∈ [0, 1]`) for the
Section 5.1 constrained BLO benchmark (`draft.tex` line 3514). -/
def conConstrh (i : Fin 2) (p : ℝ × EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (p.1 + p.2 i - 1 / 2) ^ 2 - 1 / 4

/-- Parametric lower-level optimal solution `y*(x) = (-x, -x)` (`draft.tex` line 3431). -/
def conOptSolY (x : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[-x, -x]

@[simp]
lemma conOptSolY_apply (x : ℝ) (i : Fin 2) : conOptSolY x i = -x := by
  fin_cases i <;> rfl

/-- Characterization of the lower-level feasible set for the Section 5.1 constrained BLO
benchmark. -/
lemma mem_constrLowerFeasSet_con_iff (x : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    y ∈ constrLowerFeasSet conConstrh x ↔ ∀ i : Fin 2, 0 ≤ x + y i ∧ x + y i ≤ 1 := by
  rw [mem_constrLowerFeasSet_iff]
  refine forall_congr' fun i ↦ ?_
  dsimp only [conConstrh]
  constructor
  · intro h
    have hsq : (x + y i - 1 / 2) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by linarith
    have habs := abs_le_of_sq_le_sq' hsq (by norm_num)
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h0, h1⟩
    nlinarith

private lemma sin_sub_one_ge_of_mem_Icc {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) :
    Real.sin (-1) ≤ Real.sin (u - 1) := by
  have hpi : (1 : ℝ) < Real.pi / 2 := by linarith [Real.pi_gt_three]
  exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)

private lemma sin_sub_one_eq_iff_of_mem_Icc {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) :
    Real.sin (u - 1) = Real.sin (-1) ↔ u = 0 := by
  refine ⟨fun heq ↦ ?_, fun hu ↦ by rw [hu]; ring_nf⟩
  have hpi : (1 : ℝ) < Real.pi / 2 := by linarith [Real.pi_gt_three]
  have hinj := Real.strictMonoOn_sin.injOn
    (⟨by linarith, by linarith⟩ : u - 1 ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2))
    (⟨by linarith, by linarith⟩ : (-1 : ℝ) ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2)) heq
  linarith

/-- Exact lower-level solution set `S(x) = {(-x, -x)}` for `conObjf` under `conConstrh`. -/
theorem constrLowerSolSet_con_eq (x : ℝ) :
    constrLowerSolSet conObjf conConstrh x = {conOptSolY x} := by
  ext y
  rw [mem_constrLowerSolSet_iff, Set.mem_singleton_iff]
  have hfeas_opt : conOptSolY x ∈ constrLowerFeasSet conConstrh x :=
    (mem_constrLowerFeasSet_con_iff x (conOptSolY x)).2 fun i ↦ by
      simp [conOptSolY_apply]
  have hval_opt : conObjf (x, conOptSolY x) = 2 * Real.sin (-1) := by
    simp [conObjf, conOptSolY_apply]
    ring
  constructor
  · rintro ⟨hy_feas, hy_min⟩
    have hy_coord := (mem_constrLowerFeasSet_con_iff x y).1 hy_feas
    have h0 := sin_sub_one_ge_of_mem_Icc (hy_coord 0).1 (hy_coord 0).2
    have h1 := sin_sub_one_ge_of_mem_Icc (hy_coord 1).1 (hy_coord 1).2
    have hle : conObjf (x, y) ≤ 2 * Real.sin (-1) := hval_opt ▸ hy_min (conOptSolY x) hfeas_opt
    have h0_eq : Real.sin (x + y 0 - 1) = Real.sin (-1) := by
      dsimp only [conObjf] at hle; linarith
    have h1_eq : Real.sin (x + y 1 - 1) = Real.sin (-1) := by
      dsimp only [conObjf] at hle; linarith
    have hy0 : y 0 = -x := by
      linarith [(sin_sub_one_eq_iff_of_mem_Icc (hy_coord 0).1 (hy_coord 0).2).1 h0_eq]
    have hy1 : y 1 = -x := by
      linarith [(sin_sub_one_eq_iff_of_mem_Icc (hy_coord 1).1 (hy_coord 1).2).1 h1_eq]
    exact vec2_eq_iff.2 ⟨hy0, hy1⟩
  · rintro rfl
    refine ⟨hfeas_opt, fun z hz_feas ↦ ?_⟩
    have hz_coord := (mem_constrLowerFeasSet_con_iff x z).1 hz_feas
    have h0 := sin_sub_one_ge_of_mem_Icc (hz_coord 0).1 (hz_coord 0).2
    have h1 := sin_sub_one_ge_of_mem_Icc (hz_coord 1).1 (hz_coord 1).2
    dsimp only [conObjf] at hval_opt ⊢
    linarith

/-- Closed-form optimistic bilevel value function `φ(x) = 3(x + 2/3)^2 + 32/3` for the Section 5.1
constrained benchmark (`draft.tex` line 3433). -/
theorem constrOptBilevelVal_con_eq (x : ℝ) :
    constrOptBilevelVal conObjF conObjf Fin.elim0 conConstrh x =
      ((3 * (x + 2 / 3) ^ 2 + 32 / 3 : ℝ) : EReal) := by
  rw [constrOptBilevelVal_def]
  have hval : conObjF (x, conOptSolY x) = 3 * (x + 2 / 3) ^ 2 + 32 / 3 := by
    dsimp only [conObjF]
    rw [conOptSolY_apply x 0, conOptSolY_apply x 1]
    ring
  rw [← hval]
  refine le_antisymm ?_ ?_
  · refine iInf₂_le (conOptSolY x) ⟨fun j ↦ Fin.elim0 j, ?_⟩
    rw [constrLowerSolSet_con_eq x]
    exact Set.mem_singleton _
  · refine le_iInf₂ fun y ⟨_, hy_sol⟩ ↦ ?_
    rw [constrLowerSolSet_con_eq x, Set.mem_singleton_iff] at hy_sol
    rw [hy_sol]

/-- Global optimality of `x* = -2/3` and optimal value `32/3` for the Section 5.1 constrained
BLO benchmark (`draft.tex` lines 3430–3433). -/
theorem isMinOn_con_opt :
    IsMinOn (constrOptBilevelVal conObjF conObjf Fin.elim0 conConstrh) Set.univ (-2 / 3) ∧
      constrOptBilevelVal conObjF conObjf Fin.elim0 conConstrh (-2 / 3) =
        ((32 / 3 : ℝ) : EReal) := by
  refine ⟨fun x _ ↦ ?_, ?_⟩
  · simp only [Set.mem_ofPred_eq]
    rw [constrOptBilevelVal_con_eq x, constrOptBilevelVal_con_eq (-2 / 3), EReal.coe_le_coe_iff]
    nlinarith
  · rw [constrOptBilevelVal_con_eq (-2 / 3)]
    norm_num

/-- Verification that the Section 5.1 constrained BLO benchmark satisfies all 7 conjuncts of
`BilevelAssumptions` on `Set.univ`. -/
theorem bilevelAssumptions_con :
    BilevelAssumptions conObjF conObjf Fin.elim0 conConstrh Set.univ := by
  refine ⟨?_, ?_, ?_, fun j ↦ Fin.elim0 j, ?_, ?_, ?_⟩
  · intro x _
    rw [constrLowerSolSet_con_eq x]
    exact Set.singleton_nonempty _
  · have h0 : ContDiff ℝ 1 (fun p : ℝ × Vec2 ↦ p.1) :=
      (ContinuousLinearMap.fst ℝ ℝ Vec2).contDiff
    have h1 := vec2_contDiff_coord 0
    have h2 := vec2_contDiff_coord 1
    exact (((h0.sub contDiff_const).pow 2).add ((h1.sub contDiff_const).pow 2)).add
      ((h2.sub contDiff_const).pow 2)
  · have h0 : ContDiff ℝ 1 (fun p : ℝ × Vec2 ↦ p.1) :=
      (ContinuousLinearMap.fst ℝ ℝ Vec2).contDiff
    exact (((h0.add (vec2_contDiff_coord 0)).sub contDiff_const).sin).add
      (((h0.add (vec2_contDiff_coord 1)).sub contDiff_const).sin)
  · intro j'
    have h0 : ContDiff ℝ 1 (fun p : ℝ × Vec2 ↦ p.1) :=
      (ContinuousLinearMap.fst ℝ ℝ Vec2).contDiff
    exact (((h0.add (vec2_contDiff_coord j')).sub contDiff_const).pow 2).sub contDiff_const
  · rw [isLevelBoundedLocallyUniformlyOn_iff_exists_norm_le]
    intro x₀ _ α
    refine ⟨Set.univ, Filter.univ_mem, 2 * Real.sqrt (max α 0) + 4, fun x _ y hy ↦ ?_⟩
    rw [EReal.coe_le_coe_iff] at hy
    have hF_lb : (y 0 - 2) ^ 2 + (y 1 - 2) ^ 2 ≤ max α 0 := by
      dsimp only [conObjF] at hy
      have hsq : 0 ≤ (x - 2) ^ 2 := sq_nonneg _
      exact le_trans (by linarith) (le_max_left α 0)
    have hy0_sq : (y 0 - 2) ^ 2 ≤ max α 0 := le_trans (by nlinarith [sq_nonneg (y 1 - 2)]) hF_lb
    have hy1_sq : (y 1 - 2) ^ 2 ≤ max α 0 := le_trans (by nlinarith [sq_nonneg (y 0 - 2)]) hF_lb
    have hy0_abs : |y 0 - 2| ≤ Real.sqrt (max α 0) := Real.abs_le_sqrt hy0_sq
    have hy1_abs : |y 1 - 2| ≤ Real.sqrt (max α 0) := Real.abs_le_sqrt hy1_sq
    have hnorm_le : ‖y‖ ≤ |y 0| + |y 1| := by
      have hsq : ‖y‖ ^ 2 ≤ (|y 0| + |y 1|) ^ 2 := by
        rw [vec2_norm_sq]
        nlinarith [abs_nonneg (y 0), abs_nonneg (y 1), sq_abs (y 0), sq_abs (y 1)]
      exact (abs_le_of_sq_le_sq' hsq (by positivity)).2
    rw [abs_le] at hy0_abs hy1_abs
    have ha0 : |y 0| ≤ Real.sqrt (max α 0) + 2 := abs_le.2 ⟨by linarith, by linarith⟩
    have ha1 : |y 1| ≤ Real.sqrt (max α 0) + 2 := abs_le.2 ⟨by linarith, by linarith⟩
    linarith
  · intro j' x _ y hy_eq
    dsimp only [conConstrh] at hy_eq
    have hroots : x + y j' = 0 ∨ x + y j' = 1 := by
      have hfac : (x + y j') * (x + y j' - 1) = 0 := by linarith
      rcases mul_eq_zero.1 hfac with h0 | h1
      · exact .inl h0
      · exact .inr (sub_eq_zero.1 h1)
    rw [IsLocalMin, IsMinFilter, Metric.nhds_basis_ball.eventually_iff]
    push Not
    intro δ hδ
    rcases hroots with h0 | h1
    · set t : ℝ := min (δ / 2) (1 / 2)
      have ht_pos : 0 < t := lt_min (by positivity) (by norm_num)
      refine ⟨y + basisVec2 j' t, ?_, ?_⟩
      · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, basisVec2_norm j' ht_pos.le]
        exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
      · dsimp only [conConstrh]
        simp only [PiLp.add_apply, basisVec2_apply, ↓reduceIte]
        have ht_le : t ≤ 1 / 2 := min_le_right _ _
        nlinarith
    · set t : ℝ := min (δ / 2) (1 / 2)
      have ht_pos : 0 < t := lt_min (by positivity) (by norm_num)
      refine ⟨y - basisVec2 j' t, ?_, ?_⟩
      · rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg,
          basisVec2_norm j' ht_pos.le]
        exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
      · dsimp only [conConstrh]
        simp only [PiLp.sub_apply, basisVec2_apply, ↓reduceIte]
        have ht_le : t ≤ 1 / 2 := min_le_right _ _
        nlinarith

/-- Verification of strict joint lower-level feasibility for the Section 5.1 constrained BLO
benchmark (confirming joint consistency of Theorem 1's hypotheses on a genuine `J' = 2` problem). -/
theorem strictFeas_con :
    ∀ x ∈ (Set.univ : Set ℝ), ∀ y ∈ constrLowerFeasSet conConstrh x, ∀ ε > 0,
      ∃ z : EuclideanSpace ℝ (Fin 2), (∀ j' : Fin 2, conConstrh j' (x, z) < 0) ∧ ‖z - y‖ < ε := by
  intro x _ y hy ε hε
  have hy_coord := (mem_constrLowerFeasSet_con_iff x y).1 hy
  let cVec : Vec2 := !₂[1 / 2 - x, 1 / 2 - x]
  set t : ℝ := min (1 / 2 : ℝ) (ε / (‖y‖ + ‖cVec‖ + 1))
  have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hε (by positivity))
  have ht_lt1 : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  let z : Vec2 := (1 - t) • y + t • cVec
  refine ⟨z, fun j' ↦ ?_, ?_⟩
  · have hc_val : cVec j' = 1 / 2 - x := by fin_cases j' <;> rfl
    have hz_val : x + z j' - 1 / 2 = (1 - t) * (x + y j' - 1 / 2) := by
      simp only [z, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hc_val]
      ring
    dsimp only [conConstrh]
    rw [hz_val, mul_pow]
    have h1 : (1 - t) ^ 2 < 1 := by nlinarith
    have h2 : (x + y j' - 1 / 2) ^ 2 ≤ 1 / 4 := by
      have := hy_coord j'
      nlinarith
    have h3 : 0 ≤ (1 - t) ^ 2 := sq_nonneg _
    nlinarith
  · have hdiff : z - y = t • (cVec - y) := by
      ext i
      simp only [z, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    rw [hdiff, norm_smul, Real.norm_of_nonneg ht_pos.le]
    have hnorm_diff : ‖cVec - y‖ ≤ ‖y‖ + ‖cVec‖ := by
      rw [add_comm]
      exact norm_sub_le cVec y
    have ht_le : t ≤ ε / (‖y‖ + ‖cVec‖ + 1) := min_le_right _ _
    have hden_pos : 0 < ‖y‖ + ‖cVec‖ + 1 := by positivity
    calc
      t * ‖cVec - y‖ ≤ (ε / (‖y‖ + ‖cVec‖ + 1)) * (‖y‖ + ‖cVec‖) :=
        mul_le_mul ht_le hnorm_diff (norm_nonneg _) (by positivity)
      _ < (ε / (‖y‖ + ‖cVec‖ + 1)) * (‖y‖ + ‖cVec‖ + 1) :=
        mul_lt_mul_of_pos_left (by linarith) (div_pos hε hden_pos)
      _ = ε := div_mul_cancel₀ ε hden_pos.ne'

end ConstrainedBenchmark

section NonConvexOptimisticBenchmark

/-- Upper-level objective `F(x, y) = (x - 2)^2 + (y₀ - 4)^2 + (y₁ - 4)^2` for the Section 5.1
unconstrained non-convex BLO benchmark (`\eqref{eq:non-convexExperiment}`, `n = 2`, `a = 2`,
`c = (2, 2)`, `draft.tex` line 3203). -/
def ncObjF (p : ℝ × EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (p.1 - 2) ^ 2 + (p.2 0 - 4) ^ 2 + (p.2 1 - 4) ^ 2

/-- Lower-level objective `f(x, y) = sin(x + y₀ - 2) + sin(x + y₁ - 2)` for the Section 5.1
unconstrained non-convex BLO benchmark (`\eqref{eq:non-convexExperiment}`,
`draft.tex` line 3204). -/
def ncObjf (p : ℝ × EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.sin (p.1 + p.2 0 - 2) + Real.sin (p.1 + p.2 1 - 2)

/-- Optimal upper-level solution `x* = -2/3 + π` (`draft.tex` line 3244). -/
def ncOptX : ℝ := -2 / 3 + Real.pi

/-- Optimal lower-level solution `y* = (8/3 + π/2, 8/3 + π/2)` (`draft.tex` line 3244). -/
def ncOptY : EuclideanSpace ℝ (Fin 2) := !₂[8 / 3 + Real.pi / 2, 8 / 3 + Real.pi / 2]

private lemma sin_eq_neg_one_iff_exists_int {u : ℝ} :
    Real.sin u = -1 ↔ ∃ k : ℤ, u = -(Real.pi / 2) + (k : ℝ) * (2 * Real.pi) := by
  have hcos : Real.sin u = -Real.cos (u + Real.pi / 2) := by
    rw [Real.cos_add_pi_div_two, neg_neg]
  rw [hcos, neg_eq_iff_eq_neg, neg_neg, Real.cos_eq_one_iff]
  refine exists_congr fun k ↦ ?_
  constructor
  · intro hk; linarith
  · intro hu; linarith

/-- Exact characterization of the non-convex countable lower-level solution set `S(x)` for
`ncObjf`. -/
theorem mem_lowerSolSet_ncObjf_iff (x : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    y ∈ lowerSolSet ncObjf x ↔
      ∀ i : Fin 2, ∃ k : ℤ, x + y i - 2 = -(Real.pi / 2) + (k : ℝ) * (2 * Real.pi) := by
  rw [mem_lowerSolSet_iff]
  let yMin : Vec2 := !₂[-(Real.pi / 2) + 2 - x, -(Real.pi / 2) + 2 - x]
  have hyMin_val : ncObjf (x, yMin) = -2 := by
    have h0 : x + yMin 0 - 2 = -(Real.pi / 2) := by simp [yMin]
    have h1 : x + yMin 1 - 2 = -(Real.pi / 2) := by simp [yMin]
    dsimp only [ncObjf]
    rw [h0, h1, Real.sin_neg, Real.sin_pi_div_two]
    norm_num
  constructor
  · intro hy i
    have hle : ncObjf (x, y) ≤ -2 := hyMin_val ▸ hy yMin
    have hs0 : -1 ≤ Real.sin (x + y 0 - 2) := Real.neg_one_le_sin _
    have hs1 : -1 ≤ Real.sin (x + y 1 - 2) := Real.neg_one_le_sin _
    dsimp only [ncObjf] at hle
    fin_cases i
    · exact sin_eq_neg_one_iff_exists_int.1 (by dsimp; linarith)
    · exact sin_eq_neg_one_iff_exists_int.1 (by dsimp; linarith)
  · intro hex z
    obtain ⟨k0, hk0⟩ := hex 0
    obtain ⟨k1, hk1⟩ := hex 1
    have hs0 : Real.sin (x + y 0 - 2) = -1 := sin_eq_neg_one_iff_exists_int.2 ⟨k0, hk0⟩
    have hs1 : Real.sin (x + y 1 - 2) = -1 := sin_eq_neg_one_iff_exists_int.2 ⟨k1, hk1⟩
    dsimp only [ncObjf]
    rw [hs0, hs1]
    linarith [Real.neg_one_le_sin (x + z 0 - 2), Real.neg_one_le_sin (x + z 1 - 2)]

private lemma dist_pi_lattice_ge (k : ℤ) :
    (3 * Real.pi / 2 - 4) ^ 2 ≤ (-(Real.pi / 2) + (k : ℝ) * (2 * Real.pi) - 4) ^ 2 := by
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi4 : Real.pi < 4 := Real.pi_lt_four
  have hpos : 0 < 3 * Real.pi / 2 - 4 := by linarith
  rcases le_or_gt k 0 with hk0 | hk1
  · have hk_real : (k : ℝ) ≤ 0 := Int.cast_nonpos.2 hk0
    have hle : -(Real.pi / 2) + (k : ℝ) * (2 * Real.pi) - 4 ≤ -(3 * Real.pi / 2 - 4) := by
      nlinarith
    nlinarith
  · have hk_ge : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    have hge : 3 * Real.pi / 2 - 4 ≤ -(Real.pi / 2) + (k : ℝ) * (2 * Real.pi) - 4 := by
      nlinarith
    nlinarith

/-- Uniform lower bound `φ(x) ≥ (2/3) * (3π/2 - 4)^2` for all `x ∈ ℝ` in
`\eqref{eq:non-convexExperiment}`. -/
theorem optBilevelVal_nc_ge (x : ℝ) :
    (((2 / 3 : ℝ) * (3 * Real.pi / 2 - 4) ^ 2 : ℝ) : EReal) ≤ optBilevelVal ncObjF ncObjf x := by
  rw [optBilevelVal_def]
  refine le_iInf₂ fun y hy ↦ EReal.coe_le_coe_iff.2 ?_
  rw [mem_lowerSolSet_ncObjf_iff] at hy
  obtain ⟨k0, hk0⟩ := hy 0
  obtain ⟨k1, hk1⟩ := hy 1
  set c0 : ℝ := -(Real.pi / 2) + (k0 : ℝ) * (2 * Real.pi)
  set c1 : ℝ := -(Real.pi / 2) + (k1 : ℝ) * (2 * Real.pi)
  have hy0 : y 0 - 4 = (c0 - 4) - (x - 2) := by linarith
  have hy1 : y 1 - 4 = (c1 - 4) - (x - 2) := by linarith
  have hF_eq : ncObjF (x, y) = (x - 2) ^ 2 + ((c0 - 4) - (x - 2)) ^ 2 +
      ((c1 - 4) - (x - 2)) ^ 2 := by
    dsimp only [ncObjF]
    rw [hy0, hy1]
  have hsos : (c0 - 4) ^ 2 + (c1 - 4) ^ 2 ≤ 3 * ncObjF (x, y) := by
    rw [hF_eq]
    nlinarith [sq_nonneg (3 * (x - 2) - (c0 - 4) - (c1 - 4)), sq_nonneg ((c0 - 4) - (c1 - 4))]
  have hc0 := dist_pi_lattice_ge k0
  have hc1 := dist_pi_lattice_ge k1
  dsimp only [c0, c1] at hsos
  linarith

/-- Exact optimal value and global optimality of `(x*, y*) = (-2/3 + π, 8/3 + π/2, 8/3 + π/2)`
for `\eqref{eq:non-convexExperiment}` (`draft.tex` lines 3221 & 3244). -/
theorem isMinOn_nc_opt :
    IsMinOn (optBilevelVal ncObjF ncObjf) Set.univ ncOptX ∧
      ncOptY ∈ lowerSolSet ncObjf ncOptX ∧
      optBilevelVal ncObjF ncObjf ncOptX =
        (((2 / 3 : ℝ) * (3 * Real.pi / 2 - 4) ^ 2 : ℝ) : EReal) := by
  have hy_sol : ncOptY ∈ lowerSolSet ncObjf ncOptX := by
    rw [mem_lowerSolSet_ncObjf_iff]
    intro i
    refine ⟨1, ?_⟩
    have hi : ncOptY i = 8 / 3 + Real.pi / 2 := by fin_cases i <;> rfl
    rw [ncOptX, hi]
    push_cast
    ring
  have hval : optBilevelVal ncObjF ncObjf ncOptX =
      (((2 / 3 : ℝ) * (3 * Real.pi / 2 - 4) ^ 2 : ℝ) : EReal) := by
    refine le_antisymm ?_ (optBilevelVal_nc_ge ncOptX)
    refine (iInf₂_le ncOptY hy_sol).trans_eq (EReal.coe_eq_coe_iff.2 ?_)
    have h0 : ncOptY 0 = 8 / 3 + Real.pi / 2 := rfl
    have h1 : ncOptY 1 = 8 / 3 + Real.pi / 2 := rfl
    dsimp only [ncObjF]
    rw [ncOptX, h0, h1]
    ring
  exact ⟨fun x _ ↦ hval ▸ optBilevelVal_nc_ge x, hy_sol, hval⟩

end NonConvexOptimisticBenchmark

end Papers.arxiv_2110_04974
