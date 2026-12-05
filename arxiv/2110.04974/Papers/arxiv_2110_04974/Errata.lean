/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Risheng Liu, Xuan Liu, Shangzhi Zeng, Jin
   Zhang, Yixuan Zhang, "Value-Function-based Sequential Minimization for Bi-level
   Optimization", arXiv:2110.04974 (v2), https://arxiv.org/abs/2110.04974. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_04974.Examples

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FinCases

/-!
# Compiling Euclidean Counterexamples for Formalization Notes

This module formalizes compiling Euclidean counterexamples on genuine carriers for formalization
notes on Liu, Liu, Zeng, Zhang, and Zhang (`arXiv:2110.04974v2`) (with the Corollary 1 pessimistic
minimizer counterexample formalized in `Papers.arxiv_2110_04974.PessimisticCounterexample`):

1. **`erratum_lemma2_theorem1_multiConstraint` (Section 4.1, Assumption 1, Lemma 2, Theorem 1)**:
   `J' = 2` counterexample satisfying all 7 conjuncts of `BilevelAssumptions` where strict joint
   lower-level feasibility fails and both Lemma 2 and Theorem 1 fail.
2. **`erratum_sec4_pessimistic_example_optimal_solution` (v1-only Section 5.1 benchmark check)**:
   Historical verification that the optimistic minimizer `-2/3 + π` is not optimal for the
   Section 5.1 pessimistic benchmark, proving `φ^p(2) ≤ 0 < (1/2) * (π - 8/3)^2 ≤ φ^p(-2/3 + π)`.
   The `arXiv:2110.04974v1` claim that this benchmark shared `-2/3 + π` was already corrected to
   `(-2 + π/2, 4 ± π, 4 ± π)` in `arXiv:2110.04974v2` (Section 5.1 and Appendix B.3).

## Main declarations

- `Papers.arxiv_2110_04974.erratum_lemma2_theorem1_multiConstraint`
- `Papers.arxiv_2110_04974.erratum_sec4_pessimistic_example_optimal_solution`

## Source correspondence (`arXiv:2110.04974v2`)

- Section 4.1, Assumption 1, Lemma 2, and Theorem 1: `erratum_lemma2_theorem1_multiConstraint`.
- Section 5.1 Pessimistic Benchmark (v1-only claim already corrected in v2 Section 5.1 and
  Appendix B.3): `erratum_sec4_pessimistic_example_optimal_solution`.

## Formalization notes

See `README.md` (`## Formalization Notes`) for full mathematical explanations and references to the
repaired statements in `Papers/arxiv_2110_04974/ConvergenceBounds.lean` and
`Papers/arxiv_2110_04974/Convergence.lean`.
-/

@[expose] public section

noncomputable section

open Filter Set Topology Optimization.Bilevel

namespace Papers.arxiv_2110_04974

private abbrev Vec2 := EuclideanSpace ℝ (Fin 2)

private lemma tendsto_ereal_add_zero {f g : ℕ → EReal} {a : ℝ}
    (hf : Tendsto f atTop (𝓝 (a : EReal))) (hg : Tendsto g atTop (𝓝 0)) :
    Tendsto (fun k ↦ f k + g k) atTop (𝓝 (a : EReal)) := by
  rw [tendsto_order]
  refine ⟨fun c hc ↦ ?_, fun c hc ↦ ?_⟩
  · obtain ⟨r, hcr, hra⟩ := EReal.exists_between_coe_real hc
    have hra' : r < a := EReal.coe_lt_coe_iff.1 hra
    have h1 := (tendsto_order.1 hf).1 ((a + r) / 2 : ℝ)
      (EReal.coe_lt_coe_iff.2 (by linarith))
    have h2 := (tendsto_order.1 hg).1 ((r - a) / 2 : ℝ)
      (EReal.coe_lt_coe_iff.2 (by linarith))
    filter_upwards [h1, h2] with k hk1 hk2
    have hsum : (r : EReal) = (((a + r) / 2 : ℝ) : EReal) + (((r - a) / 2 : ℝ) : EReal) := by
      rw [← EReal.coe_add]; congr 1; ring
    exact hcr.trans_le (hsum ▸ add_le_add hk1.le hk2.le)
  · obtain ⟨r, har, hrc⟩ := EReal.exists_between_coe_real hc
    have har' : a < r := EReal.coe_lt_coe_iff.1 har
    have h1 := (tendsto_order.1 hf).2 ((a + r) / 2 : ℝ)
      (EReal.coe_lt_coe_iff.2 (by linarith))
    have h2 := (tendsto_order.1 hg).2 ((r - a) / 2 : ℝ)
      (EReal.coe_lt_coe_iff.2 (by linarith))
    filter_upwards [h1, h2] with k hk1 hk2
    have hsum : (((a + r) / 2 : ℝ) : EReal) + (((r - a) / 2 : ℝ) : EReal) = (r : EReal) := by
      rw [← EReal.coe_add]; congr 1; ring
    exact lt_of_le_of_lt ((add_le_add hk1.le hk2.le).trans_eq hsum) hrc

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

private lemma no_localMin_coord_pos (i : Fin 2) (y : Vec2) :
    ¬ IsLocalMin (fun z : Vec2 ↦ z i) y := by
  rw [IsLocalMin, IsMinFilter, Metric.nhds_basis_ball.eventually_iff]
  push Not
  intro δ hδ
  refine ⟨y - basisVec2 i (δ / 2), ?_, ?_⟩
  · rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg,
      basisVec2_norm i (by positivity)]
    linarith
  · simp [basisVec2_apply]
    linarith

private lemma no_localMin_coord_neg (i : Fin 2) (y : Vec2) :
    ¬ IsLocalMin (fun z : Vec2 ↦ -(z i)) y := by
  rw [IsLocalMin, IsMinFilter, Metric.nhds_basis_ball.eventually_iff]
  push Not
  intro δ hδ
  refine ⟨y + basisVec2 i (δ / 2), ?_, ?_⟩
  · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, basisVec2_norm i (by positivity)]
    linarith
  · simp [basisVec2_apply]
    linarith

section ErrataCounterexamples

/-- **Formalization Note 1 Counterexample (`arXiv:2110.04974v2`, Section 4.1, Assumption 1, Lemma 2,
and Theorem 1)**:
On `E = ℝ`, `Y = EuclideanSpace ℝ (Fin 2)`, `X = {0}`, `J = 0`, `J' = 2` with
`F(x, y) = (y₁ - 1)^2 + y₀^2`, `f(x, y) = y₁^2`, `h₀(x, y) = y₀`, and `h₁(x, y) = -y₀`, all 7
conjuncts of `BilevelAssumptions` hold, yet `{z | ∀ j', h j' (0, z) < 0} = ∅`. Consequently:
1. For any barrier `P_B`, `constrRegLowerVal f h P_B μ 0 = ⊤ > 0 = constrLowerVal f h 0` (refuting
   Lemma 2), and
2. For any sequential penalty/modified-barrier schedules `P_H, P_h, P_f` and `θ k, μ k → 0`,
   `constrBvfsmApproxVal ... 0 → 0 < 1 = constrOptBilevelVal ... 0`, refuting both
   epiconvergence (`Epiconverges`) and optimal-value convergence in Theorem 1. -/
theorem erratum_lemma2_theorem1_multiConstraint :
    let F : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ := fun p ↦ (p.2 1 - 1) ^ 2 + (p.2 0) ^ 2
    let f : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ := fun p ↦ (p.2 1) ^ 2
    let h : Fin 2 → ℝ × EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun j' p ↦ if j' = 0 then p.2 0 else -(p.2 0)
    let X : Set ℝ := {0}
    BilevelAssumptions F f Fin.elim0 h X ∧
      (∀ (P_B : ℝ → EReal), (∀ ω, 0 ≤ P_B ω) → (∀ ω, 0 ≤ ω → P_B ω = ⊤) →
        ∀ μ : ℝ, constrLowerVal f h 0 < constrRegLowerVal f h P_B μ 0) ∧
      (∀ (P_B P_H P_h P_f : ℕ → ℝ → EReal),
        (∀ k ω, 0 ≤ P_B k ω) → (∀ k ω, 0 ≤ ω → P_B k ω = ⊤) →
        IsSeqPenaltyOrModifiedBarrier P_H →
        IsSeqPenaltyOrModifiedBarrier P_h →
        IsSeqPenaltyOrModifiedBarrier P_f →
        ∀ (θ μ : ℕ → ℝ), (∀ k, 0 ≤ θ k) → Tendsto θ atTop (𝓝 0) →
        let φ_k : ℕ → ℝ → EReal := fun k x ↦
          constrBvfsmApproxVal F f Fin.elim0 h (P_B k) (P_H k) (P_h k) (P_f k) (θ k) (μ k) x
        Tendsto (fun k ↦ φ_k k 0) atTop (𝓝 0) ∧
        constrOptBilevelVal F f Fin.elim0 h 0 = (1 : EReal) ∧
        ¬ Epiconverges (fun k ↦ indicatorExtend (φ_k k) X)
            (indicatorExtend (constrOptBilevelVal F f Fin.elim0 h) X) ∧
        ¬ (⨅ x ∈ X, constrOptBilevelVal F f Fin.elim0 h x ≤
            liminf (fun k ↦ ⨅ x ∈ X, φ_k k x) atTop)) := by
  intro F f h X
  have h0_mem : (0 : Vec2) ∈ constrLowerSolSet f h 0 := by
    rw [mem_constrLowerSolSet_iff]
    refine ⟨fun j' ↦ by fin_cases j' <;> simp [h], fun z _ ↦ by simpa [f] using sq_nonneg (z 1)⟩
  have hass : BilevelAssumptions F f Fin.elim0 h X := by
    refine ⟨?_, ?_, ?_, fun j ↦ Fin.elim0 j, ?_, ?_, ?_⟩
    · intro x hx
      rw [Set.mem_singleton_iff] at hx
      subst hx
      exact ⟨0, h0_mem⟩
    · exact (((vec2_contDiff_coord 1).sub contDiff_const).pow 2).add
        ((vec2_contDiff_coord 0).pow 2)
    · exact (vec2_contDiff_coord 1).pow 2
    · intro j'
      fin_cases j'
      · exact vec2_contDiff_coord 0
      · exact (vec2_contDiff_coord 0).neg
    · rw [isLevelBoundedLocallyUniformlyOn_iff_exists_norm_le]
      intro x₀ _ α
      refine ⟨Set.univ, Filter.univ_mem, 2 * Real.sqrt (max α 0) + 2, fun x _ y hy ↦ ?_⟩
      rw [EReal.coe_le_coe_iff] at hy
      have hsq1 : (y 1 - 1) ^ 2 ≤ max α 0 := by
        dsimp [F] at hy
        nlinarith [sq_nonneg (y 0), le_max_left α 0]
      have hsq0 : (y 0) ^ 2 ≤ max α 0 := by
        dsimp [F] at hy
        nlinarith [sq_nonneg (y 1 - 1), le_max_left α 0]
      have habs1 : |y 1 - 1| ≤ Real.sqrt (max α 0) := Real.abs_le_sqrt hsq1
      have habs0 : |y 0| ≤ Real.sqrt (max α 0) := Real.abs_le_sqrt hsq0
      rw [abs_le] at habs1 habs0
      have hnorm : ‖y‖ ≤ |y 0| + |y 1| := by
        have hsq : ‖y‖ ^ 2 ≤ (|y 0| + |y 1|) ^ 2 := by
          rw [vec2_norm_sq]
          nlinarith [abs_nonneg (y 0), abs_nonneg (y 1), sq_abs (y 0), sq_abs (y 1)]
        exact (abs_le_of_sq_le_sq' hsq (by positivity)).2
      have ha0 : |y 0| ≤ Real.sqrt (max α 0) := abs_le.2 habs0
      have ha1 : |y 1| ≤ Real.sqrt (max α 0) + 1 := abs_le.2 ⟨by linarith, by linarith⟩
      linarith
    · intro j' x _ y _
      fin_cases j'
      · simpa [h] using no_localMin_coord_pos 0 y
      · simpa [h] using no_localMin_coord_neg 0 y
  have hlowerVal : constrLowerVal f h 0 = 0 := by
    refine le_antisymm ?_ ?_
    · exact (iInf₂_le (0 : Vec2) h0_mem.1).trans_eq
        (EReal.coe_eq_coe_iff.2 (by dsimp [f]; simp))
    · exact le_iInf₂ fun y _ ↦ EReal.coe_nonneg.2 (by dsimp [f]; positivity)
  have hreg_top : ∀ (P_B : ℝ → EReal), (∀ ω, 0 ≤ P_B ω) → (∀ ω, 0 ≤ ω → P_B ω = ⊤) →
      ∀ μ : ℝ, constrRegLowerVal f h P_B μ 0 = ⊤ := by
    intro P_B hP_nn hP_top μ
    rw [constrRegLowerVal_def]
    refine eq_top_iff.2 (le_iInf fun y ↦ ?_)
    have hsum_top : (∑ j' : Fin 2, P_B (h j' (0, y))) = ⊤ := by
      rw [Fin.sum_univ_two]
      rcases le_or_gt 0 (y 0) with hy0 | hy0
      · have ht : P_B (h 0 (0, y)) = ⊤ := hP_top (y 0) hy0
        rw [ht, EReal.top_add_of_ne_bot (lt_of_lt_of_le (EReal.bot_lt_coe 0) (hP_nn _)).ne']
      · have ht : P_B (h 1 (0, y)) = ⊤ := hP_top (-(y 0)) (by linarith)
        rw [ht, EReal.add_top_of_ne_bot (lt_of_lt_of_le (EReal.bot_lt_coe 0) (hP_nn _)).ne']
    rw [hsum_top, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _),
      EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
  have hopt_val : constrOptBilevelVal F f Fin.elim0 h 0 = (1 : EReal) := by
    refine le_antisymm ?_ ?_
    · refine (iInf₂_le (0 : Vec2) ⟨fun j ↦ Fin.elim0 j, h0_mem⟩).trans_eq ?_
      dsimp [F]
      norm_num
    · refine le_iInf₂ fun y ⟨_, hy_sol⟩ ↦ ?_
      have hy0_le : y 0 ≤ 0 := by simpa [h] using hy_sol.1 0
      have hy0_ge : 0 ≤ y 0 := by
        have := hy_sol.1 1
        dsimp [h] at this
        linarith
      have hy0 : y 0 = 0 := le_antisymm hy0_le hy0_ge
      have hy1_sq : (y 1) ^ 2 ≤ 0 := by
        have := hy_sol.2 0 h0_mem.1
        dsimp [f] at this
        simpa using this
      have hy1 : y 1 = 0 := sq_eq_zero_iff.1 (le_antisymm hy1_sq (sq_nonneg _))
      have hF1 : F (0, y) = 1 := by
        dsimp [F]
        rw [hy0, hy1]
        norm_num
      rw [hF1]
      norm_num
  refine ⟨hass, fun P_B hP_nn hP_top μ ↦ ?_,
      fun P_B P_H P_h P_f hB_nn hB_top hH hh hf θ μ hθ_nn hθ_lim ↦ ?_⟩
  · rw [hlowerVal, hreg_top P_B hP_nn hP_top μ]
    exact EReal.coe_lt_top 0
  · dsimp only
    set φ_k : ℕ → ℝ → EReal := fun k x ↦
      constrBvfsmApproxVal F f Fin.elim0 h (P_B k) (P_H k) (P_h k) (P_f k) (θ k) (μ k) x
    have hφ_lim : Tendsto (fun k ↦ φ_k k 0) atTop (𝓝 0) := by
      have hnn : ∀ k : ℕ, 0 ≤ φ_k k 0 := fun k ↦ le_iInf fun y ↦ by
        have h1 : (0 : EReal) ≤ F (0, y) := EReal.coe_nonneg.2 (by dsimp [F]; positivity)
        have h2 : (0 : EReal) ≤ ∑ j : Fin 0, P_H k ((Fin.elim0 j : ℝ × Vec2 → ℝ) (0, y)) :=
          Finset.sum_nonneg fun j _ ↦ (hH.1 k).2.1 _
        have h3 : (0 : EReal) ≤ ∑ j' : Fin 2, P_h k (h j' (0, y)) :=
          Finset.sum_nonneg fun j' _ ↦ (hh.1 k).2.1 _
        have h4 : (0 : EReal) ≤ erealLift (P_f k) ((f (0, y) : EReal) -
            constrRegLowerVal f h (P_B k) (μ k) 0) :=
          erealLift_nonneg (fun ω ↦ (hf.1 k).2.1 ω) _
        have h5 : (0 : EReal) ≤ (((θ k / 2) * ‖y‖ ^ 2 : ℝ) : EReal) :=
          EReal.coe_nonneg.2 (by have := hθ_nn k; positivity)
        exact le_add_of_le_of_nonneg (le_add_of_le_of_nonneg (le_add_of_le_of_nonneg
          (le_add_of_le_of_nonneg h1 h2) h3) h4) h5
      let yStar : Vec2 := !₂[0, 1]
      have hyStar_norm : ‖yStar‖ ^ 2 = 1 := by
        rw [vec2_norm_sq]
        have h0 : yStar 0 = 0 := rfl
        have h1 : yStar 1 = 1 := rfl
        rw [h0, h1]
        norm_num
      have hle : ∀ k : ℕ, φ_k k 0 ≤
          P_h k 0 + P_h k 0 + P_f k 0 + (((θ k / 2 : ℝ) : EReal)) := fun k ↦ by
        have hinf := iInf_le (fun y : Vec2 ↦ (F (0, y) : EReal) +
          (∑ j : Fin 0, P_H k ((Fin.elim0 j : ℝ × Vec2 → ℝ) (0, y))) +
          (∑ j' : Fin 2, P_h k (h j' (0, y))) +
          erealLift (P_f k) ((f (0, y) : EReal) - constrRegLowerVal f h (P_B k) (μ k) 0) +
          (((θ k / 2) * ‖y‖ ^ 2 : ℝ) : EReal)) yStar
        have hF0 : (F (0, yStar) : EReal) = 0 := by
          dsimp [F, yStar]; norm_num
        have hH0 : (∑ j : Fin 0, P_H k ((Fin.elim0 j : ℝ × Vec2 → ℝ) (0, yStar))) = 0 :=
          Finset.sum_empty
        have hh0 : (∑ j' : Fin 2, P_h k (h j' (0, yStar))) = P_h k 0 + P_h k 0 := by
          rw [Fin.sum_univ_two]
          have ha : h 0 (0, yStar) = 0 := rfl
          have hb : h 1 (0, yStar) = 0 := by dsimp [h, yStar]; norm_num
          rw [ha, hb]
        have hf_bot : (f (0, yStar) : EReal) - constrRegLowerVal f h (P_B k) (μ k) 0 = ⊥ := by
          rw [hreg_top (P_B k) (hB_nn k) (hB_top k) (μ k), sub_eq_add_neg, EReal.neg_top,
            EReal.add_bot]
        have hPf_le : erealLift (P_f k) ⊥ ≤ P_f k 0 := by
          rw [erealLift_bot]
          exact sInf_le ⟨0, rfl⟩
        rw [hF0, hH0, add_zero, zero_add, hh0, hf_bot, hyStar_norm, mul_one] at hinf
        exact hinf.trans (add_le_add (add_le_add le_rfl hPf_le) le_rfl)
      have htop_lim : Tendsto (fun k : ℕ ↦
          P_h k 0 + P_h k 0 + P_f k 0 + (((θ k / 2 : ℝ) : EReal))) atTop (𝓝 0) := by
        have h1 : Tendsto (fun k ↦ P_h k 0) atTop (𝓝 (0 : EReal)) := hh.2.1 0 le_rfl
        have h2 : Tendsto (fun k ↦ P_f k 0) atTop (𝓝 (0 : EReal)) := hf.2.1 0 le_rfl
        have h3 : Tendsto (fun k ↦ (((θ k / 2 : ℝ) : EReal))) atTop (𝓝 0) :=
          (continuous_coe_real_ereal.tendsto 0).comp (by simpa using hθ_lim.div_const 2)
        have h12 : Tendsto (fun k ↦ P_h k 0 + P_h k 0) atTop (𝓝 (0 : EReal)) := by
          simpa using tendsto_ereal_add_zero (a := 0) h1 h1
        have h123 : Tendsto (fun k ↦ P_h k 0 + P_h k 0 + P_f k 0) atTop (𝓝 (0 : EReal)) := by
          simpa using tendsto_ereal_add_zero (a := 0) h12 h2
        exact tendsto_ereal_add_zero (a := 0) h123 h3
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htop_lim hnn hle
    refine ⟨hφ_lim, hopt_val, ?_, ?_⟩
    · intro hepi
      have h1 := (hepi 0).1 (fun _ ↦ 0) tendsto_const_nhds
      have hsimp : (fun k ↦ indicatorExtend (φ_k k) X 0) = fun k ↦ φ_k k 0 := by
        ext k
        exact indicatorExtend_of_mem (φ := φ_k k) (Set.mem_singleton 0)
      rw [indicatorExtend_of_mem (φ := constrOptBilevelVal F f Fin.elim0 h) (Set.mem_singleton 0),
        hopt_val, hsimp, hφ_lim.liminf_eq] at h1
      exact not_le_of_gt (EReal.coe_lt_coe_iff.2 zero_lt_one) h1
    · have hinf_k : (fun k ↦ ⨅ x ∈ X, φ_k k x) = fun k ↦ φ_k k 0 := by
        ext k
        dsimp [X]
        simp
      have hinf_opt : (⨅ x ∈ X, constrOptBilevelVal F f Fin.elim0 h x) = (1 : EReal) := by
        have h1 : (⨅ x ∈ X, constrOptBilevelVal F f Fin.elim0 h x) =
            constrOptBilevelVal F f Fin.elim0 h 0 := by
          dsimp [X]
          simp
        exact h1.trans hopt_val
      rw [hinf_k, hinf_opt, hφ_lim.liminf_eq]
      exact not_le_of_gt (EReal.coe_lt_coe_iff.2 zero_lt_one)

/-- **Formalization Note 3 (v1-only Section 5.1 Pessimistic Benchmark check; already corrected in
`arXiv:2110.04974v2`, Section 5.1 and Appendix B.3)**:
Replacing `+ ‖y - a - c‖^2` with `- ‖y - a - c‖^2` in the Section 5.1 non-convex benchmark
(`n = 2`, `a = 2`, `c = (2, 2)`) yields `F_pbo(x, y) = (x - 2)^2 - ((y₀ - 4)^2 + (y₁ - 4)^2)` and
`f_pbo(x, y) = sin(x + y₀ - 2) + sin(x + y₁ - 2)`. In `arXiv:2110.04974v1` (Section 5.1), it was
stated that this pessimistic problem shared the optimistic minimizer `x* = -2/3 + π`;
`arXiv:2110.04974v2` (Section 5.1 and Appendix B.3) already corrected the optimal solution to
`(-2 + π/2, 4 ± π, 4 ± π)`. This lemma verifies
`φ^p(2) ≤ 0 < (1/2) * (π - 8/3)^2 ≤ φ^p(-2/3 + π)`, confirming that `-2/3 + π` is not optimal. -/
theorem erratum_sec4_pessimistic_example_optimal_solution :
    let F_pbo : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun p ↦ (p.1 - 2) ^ 2 - ((p.2 0 - 4) ^ 2 + (p.2 1 - 4) ^ 2)
    let f_pbo : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ := ncObjf
    pessBilevelVal F_pbo f_pbo 2 ≤ 0 ∧
      (0 : EReal) < (((1 / 2 : ℝ) * (Real.pi - 8 / 3) ^ 2 : ℝ) : EReal) ∧
      (((1 / 2 : ℝ) * (Real.pi - 8 / 3) ^ 2 : ℝ) : EReal) ≤ pessBilevelVal F_pbo f_pbo ncOptX ∧
      (0 : EReal) < pessBilevelVal F_pbo f_pbo ncOptX ∧
      ¬ IsMinOn (pessBilevelVal F_pbo f_pbo) Set.univ ncOptX := by
  intro F_pbo f_pbo
  have h2_le : pessBilevelVal F_pbo f_pbo 2 ≤ 0 := by
    rw [pessBilevelVal_def]
    refine iSup₂_le fun y _ ↦ EReal.coe_le_coe_iff.2 ?_
    dsimp [F_pbo]
    nlinarith [sq_nonneg (y 0 - 4), sq_nonneg (y 1 - 4)]
  have hy_sol : ncOptY ∈ lowerSolSet f_pbo ncOptX := isMinOn_nc_opt.2.1
  have hid : F_pbo (ncOptX, ncOptY) = (1 / 2 : ℝ) * (Real.pi - 8 / 3) ^ 2 := by
    have hx : ncOptX = -2 / 3 + Real.pi := rfl
    have h0 : ncOptY 0 = 8 / 3 + Real.pi / 2 := rfl
    have h1 : ncOptY 1 = 8 / 3 + Real.pi / 2 := rfl
    dsimp [F_pbo]
    rw [hx, h0, h1]
    ring
  have hpi : (8 / 3 : ℝ) < Real.pi := by linarith [Real.pi_gt_three]
  have hpos_val : (0 : EReal) < (((1 / 2 : ℝ) * (Real.pi - 8 / 3) ^ 2 : ℝ) : EReal) :=
    EReal.coe_pos.2 (by positivity)
  have hle_opt : (((1 / 2 : ℝ) * (Real.pi - 8 / 3) ^ 2 : ℝ) : EReal) ≤
      pessBilevelVal F_pbo f_pbo ncOptX := by
    rw [← hid, pessBilevelVal_def]
    exact le_iSup₂ (f := fun y (_ : y ∈ lowerSolSet f_pbo ncOptX) ↦ (F_pbo (ncOptX, y) : EReal))
      ncOptY hy_sol
  have hopt_pos : (0 : EReal) < pessBilevelVal F_pbo f_pbo ncOptX :=
    hpos_val.trans_le hle_opt
  refine ⟨h2_le, hpos_val, hle_opt, hopt_pos, fun hmin ↦ ?_⟩
  have hle := hmin (Set.mem_univ (2 : ℝ))
  exact not_lt_of_ge (hle.trans h2_le) hopt_pos

end ErrataCounterexamples

end Papers.arxiv_2110_04974
