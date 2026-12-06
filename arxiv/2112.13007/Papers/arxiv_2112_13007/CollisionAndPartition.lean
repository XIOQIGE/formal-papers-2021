module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from: Carl
Mueller, Eyal Neuman, "The Effective Radius of Self Repelling Elastic Manifolds", arXiv:2112.13007
(staged source; published in The Annals of Applied Probability, 2023,
https://doi.org/10.1214/23-aap1956), https://arxiv.org/abs/2112.13007. Original paper copyright (c)
2021-2023 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: definitions, statements, and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2112_13007.CollisionProbability

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Collision Energy Bounds and Partition Function Lower Bound

This module formalizes Section 3 (Proposition 2.2(i) and (ii)) and Section 2
(Proposition 2.1) of Mueller and Neuman (*The Effective Radius of Self Repelling Elastic
Manifolds*, `arXiv:2112.13007`):

1. **Collision energy bounds (Proposition 2.2(i) and (ii))**:
   `shifted_integral_localTime_sq_le`, `driftCollisionEnergy_le_two` (`d = 2`), and
   `driftCollisionEnergy_le_three` (`d ≥ 3`, with the corrected `a^{-d} ∨ 1` scaling).
2. **Partition function lower bounds (Proposition 2.1)**:
   `log_partitionFunction_ge_two` (`d = 2`, choosing $a = \sqrt{\log N}$) and
   `log_partitionFunction_ge_three` (`d ≥ 3`, choosing $a = 1$).

## Main declarations

* `Papers.arxiv_2112_13007.driftCollisionEnergy_le_two`,
  `Papers.arxiv_2112_13007.driftCollisionEnergy_le_three`: Proposition 2.2(i)-(ii).
* `Papers.arxiv_2112_13007.log_partitionFunction_ge_two`,
  `Papers.arxiv_2112_13007.log_partitionFunction_ge_three`: Proposition 2.1.

## Source correspondence

* Section 3 (Proposition 2.2, `main.tex` lines 654--865):
  `shifted_integral_localTime_sq_le`, `driftCollisionEnergy_le_two`,
  `driftCollisionEnergy_le_three`.
* Section 2 (Proposition 2.1, `main.tex` lines 555--630):
  `log_partitionFunction_ge_two`, `log_partitionFunction_ge_three`.
-/

public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2112_13007

/-! ### 1. Collision Energy Bounds (Proposition 2.2(i) and (ii)) -/

section CollisionEnergyBounds

/-- Expectation of `∫ ℓ_N(y, u)^2 dy` under `shiftedDgffMeasure` is bounded by `(2N+1)^d` plus the
sum of off-diagonal coordinate proximity probabilities (eq. (3.1)). -/
theorem shifted_integral_localTime_sq_le (d N : ℕ) (β a : ℝ) :
    (∫ u : FieldSpace d d N,
      (∫ z : EuclideanSpace ℝ (Fin d), localTime d d N z u ^ 2) ∂(shiftedDgffMeasure d N β a)) ≤
    ((2 * N + 1 : ℝ) ^ d) +
      ∑ p ∈ Finset.univ.filter (fun p : CubePoint d N × CubePoint d N ↦ p.1 ≠ p.2),
        (shiftedDgffMeasure d N β a).real
          {u : FieldSpace d d N | ∀ i : Fin d, |(u p.1).ofLp i - (u p.2).ofLp i| ≤ 1} := by
  let ind : CubePoint d N × CubePoint d N → FieldSpace d d N → ℝ := fun p u ↦
    if ∀ i : Fin d, |(u p.1).ofLp i - (u p.2).ofLp i| ≤ 1 then 1 else 0
  have hind_meas : ∀ p : CubePoint d N × CubePoint d N, Measurable (ind p) := by
    intro p
    have hset :
        MeasurableSet
          {u : FieldSpace d d N | ∀ i : Fin d, |(u p.1).ofLp i - (u p.2).ofLp i| ≤ 1} := by
      have heq :
          {u : FieldSpace d d N | ∀ i : Fin d, |(u p.1).ofLp i - (u p.2).ofLp i| ≤ 1} =
            ⋂ i : Fin d,
              {u : FieldSpace d d N | (u p.1).ofLp i - (u p.2).ofLp i ∈ Set.Icc (-1 : ℝ) 1} := by
        ext u; simp [abs_le]
      rw [heq]
      refine MeasurableSet.iInter fun i ↦ measurableSet_Icc.preimage ?_
      exact (((continuous_apply i).comp
        ((PiLp.continuous_ofLp (p := 2) (β := fun _ : Fin d ↦ ℝ)).comp
          (continuous_apply p.1))).sub
        ((continuous_apply i).comp
          ((PiLp.continuous_ofLp (p := 2) (β := fun _ : Fin d ↦ ℝ)).comp
            (continuous_apply p.2)))).measurable
    exact measurable_const.ite hset measurable_const
  have hind_int : ∀ p : CubePoint d N × CubePoint d N,
      Integrable (ind p) (shiftedDgffMeasure d N β a) := fun p ↦
    Integrable.of_bound (hind_meas p).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun u ↦ by
        dsimp [ind]
        split_ifs <;> simp)
  have hint_ind : ∀ p : CubePoint d N × CubePoint d N,
      (∫ u : FieldSpace d d N, ind p u ∂(shiftedDgffMeasure d N β a)) =
        (shiftedDgffMeasure d N β a).real
          {u : FieldSpace d d N | ∀ i : Fin d, |(u p.1).ofLp i - (u p.2).ofLp i| ≤ 1} := by
    intro p
    have hset :
        MeasurableSet
          {u : FieldSpace d d N | ∀ i : Fin d, |(u p.1).ofLp i - (u p.2).ofLp i| ≤ 1} := by
      have heq :
          {u : FieldSpace d d N | ∀ i : Fin d, |(u p.1).ofLp i - (u p.2).ofLp i| ≤ 1} =
            ⋂ i : Fin d,
              {u : FieldSpace d d N | (u p.1).ofLp i - (u p.2).ofLp i ∈ Set.Icc (-1 : ℝ) 1} := by
        ext u; simp [abs_le]
      rw [heq]
      refine MeasurableSet.iInter fun i ↦ measurableSet_Icc.preimage ?_
      exact (((continuous_apply i).comp
        ((PiLp.continuous_ofLp (p := 2) (β := fun _ : Fin d ↦ ℝ)).comp
          (continuous_apply p.1))).sub
        ((continuous_apply i).comp
          ((PiLp.continuous_ofLp (p := 2) (β := fun _ : Fin d ↦ ℝ)).comp
            (continuous_apply p.2)))).measurable
    have heq :
        ind p =
          {u : FieldSpace d d N |
            ∀ i : Fin d, |(u p.1).ofLp i - (u p.2).ofLp i| ≤ 1}.indicator
            (fun _ ↦ (1 : ℝ)) := by
      funext u
      dsimp [ind, Set.indicator]
      split_ifs <;> rfl
    rw [heq, integral_indicator hset, setIntegral_const, smul_eq_mul, mul_one]
  have hint_sum : ∀ S : Finset (CubePoint d N × CubePoint d N),
      Integrable (fun u : FieldSpace d d N ↦ ∑ p ∈ S, ind p u)
        (shiftedDgffMeasure d N β a) := fun S ↦
    Finset.induction_on S (integrable_zero _ _ _) fun p t hp ih ↦ by
      simp only [Finset.sum_insert hp]
      exact (hind_int p).add ih
  have hint_sum_eq : ∀ S : Finset (CubePoint d N × CubePoint d N),
      (∫ u : FieldSpace d d N, (∑ p ∈ S, ind p u) ∂(shiftedDgffMeasure d N β a)) =
        ∑ p ∈ S, ∫ u : FieldSpace d d N, ind p u ∂(shiftedDgffMeasure d N β a) := fun S ↦
    Finset.induction_on S (by simp) fun p t hp ih ↦ by
      simp only [Finset.sum_insert hp]
      rw [integral_add (hind_int p) (hint_sum t), ih]
  calc
    (∫ u : FieldSpace d d N,
      (∫ z : EuclideanSpace ℝ (Fin d), localTime d d N z u ^ 2) ∂(shiftedDgffMeasure d N β a))
      ≤ ∫ u : FieldSpace d d N,
          (((2 * N + 1 : ℝ) ^ d) +
            ∑ p ∈ Finset.univ.filter (fun p : CubePoint d N × CubePoint d N ↦ p.1 ≠ p.2), ind p u)
          ∂(shiftedDgffMeasure d N β a) := by
        refine integral_mono integrable_integral_localTime_sq
          ((integrable_const _).add (hint_sum _))
          fun u ↦ ?_
        have hle := integral_localTime_sq_le d d N u
        push_cast at hle ⊢
        exact hle
    _ = ((2 * N + 1 : ℝ) ^ d) +
          ∑ p ∈ Finset.univ.filter (fun p : CubePoint d N × CubePoint d N ↦ p.1 ≠ p.2),
            (shiftedDgffMeasure d N β a).real
              {u : FieldSpace d d N | ∀ i : Fin d, |(u p.1).ofLp i - (u p.2).ofLp i| ≤ 1} := by
        rw [integral_add (integrable_const _) (hint_sum _),
          integral_const, probReal_univ, one_smul, hint_sum_eq]
        simp_rw [hint_ind]

/-- Upper bound on $I_1$ in dimension $d = 2$ (Proposition 2.2(i)):
there exists `C > 0` independent of `N, β, γ, a` such that for all `N ≥ 1`, `β > 0`, `γ ≥ 0`,
`a > 0`, `I_1 ≤ C * γ * ((a⁻¹ * log N)^2 ∨ 1) * N^2`. -/
theorem driftCollisionEnergy_le_two :
    ∃ C : ℝ, 0 < C ∧
      ∀ (N : ℕ), 1 ≤ N → ∀ {β γ a : ℝ}, 0 < β → 0 ≤ γ → 0 < a →
        driftCollisionEnergy 2 N β γ a ≤
          C * γ * max ((a⁻¹ * Real.log (N : ℝ)) ^ 2) 1 * (N : ℝ) ^ 2 := by
  set K : ℝ := collisionConstant ((8 : ℝ)⁻¹) 144
  have hK_pos : 0 < K := collisionConstant_pos (by norm_num) (by norm_num)
  refine ⟨max (9 * (1 + 4 * K ^ 2)) 90, by positivity, fun N hN {β γ a} hβ hγ ha ↦ ?_⟩
  rcases eq_or_ne N 1 with rfl | hN1
  · have hC_ge : (90 : ℝ) ≤ max (9 * (1 + 4 * K ^ 2)) 90 := le_max_right _ _
    have hprob_sum :
        (∑ p ∈ Finset.univ.filter (fun p : CubePoint 2 1 × CubePoint 2 1 ↦ p.1 ≠ p.2),
          (shiftedDgffMeasure 2 1 β a).real
            {u : FieldSpace 2 2 1 | ∀ i : Fin 2, |(u p.1).ofLp i - (u p.2).ofLp i| ≤ 1}) ≤
          81 := by
      calc
        (∑ p ∈ Finset.univ.filter (fun p : CubePoint 2 1 × CubePoint 2 1 ↦ p.1 ≠ p.2),
          (shiftedDgffMeasure 2 1 β a).real
            {u : FieldSpace 2 2 1 | ∀ i : Fin 2, |(u p.1).ofLp i - (u p.2).ofLp i| ≤ 1})
          ≤ ∑ _p ∈ Finset.univ.filter (fun p : CubePoint 2 1 × CubePoint 2 1 ↦ p.1 ≠ p.2),
              (1 : ℝ) := Finset.sum_le_sum fun _ _ ↦ measureReal_le_one
        _ = ((Finset.univ.filter
              (fun p : CubePoint 2 1 × CubePoint 2 1 ↦ p.1 ≠ p.2)).card : ℝ) := by
            simp
        _ ≤ ((Fintype.card (CubePoint 2 1 × CubePoint 2 1) : ℕ) : ℝ) := by
            exact_mod_cast Finset.card_filter_le _ _
        _ = 81 := by
            rw [Fintype.card_prod, card_cubePoint]
            norm_num
    have hinner :
        (∫ u : FieldSpace 2 2 1,
          (∫ z : EuclideanSpace ℝ (Fin 2), localTime 2 2 1 z u ^ 2)
            ∂(shiftedDgffMeasure 2 1 β a)) ≤ 90 := by
      have hstep := shifted_integral_localTime_sq_le 2 1 β a
      have h9 : ((2 * (1 : ℕ) + 1 : ℝ) ^ 2) = 9 := by norm_num
      rw [h9] at hstep
      linarith
    rw [driftCollisionEnergy_def]
    simp only [Nat.cast_one, Real.log_one, mul_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, zero_le_one, max_eq_right, mul_one, one_pow]
    calc
      γ * (∫ u : FieldSpace 2 2 1,
            (∫ z : EuclideanSpace ℝ (Fin 2), localTime 2 2 1 z u ^ 2)
              ∂(shiftedDgffMeasure 2 1 β a))
        ≤ γ * 90 := mul_le_mul_of_nonneg_left hinner hγ
      _ ≤ γ * max (9 * (1 + 4 * K ^ 2)) 90 := mul_le_mul_of_nonneg_left hC_ge hγ
      _ = max (9 * (1 + 4 * K ^ 2)) 90 * γ := by ring
  · have hN2 : 2 ≤ N := by omega
    have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
    have hN_ge2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
    have hlog_ge_half : (1 / 2 : ℝ) ≤ Real.log (N : ℝ) := by
      have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
        have hexp : Real.exp (1 / 2 : ℝ) ≤ 2 := by
          have hsq : Real.exp 1 ≤ 2 ^ 2 := by
            have := Real.exp_one_lt_d9
            norm_num at this ⊢
            linarith
          have h1 : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
            rw [← Real.exp_nat_mul]; norm_num
          nlinarith [Real.exp_pos (1 / 2 : ℝ)]
        rwa [Real.le_log_iff_exp_le zero_lt_two]
      exact hlog2.trans (Real.log_le_log zero_lt_two hN_ge2)
    have hlog_pos : 0 < Real.log (N : ℝ) := by linarith
    set M : ℝ := max ((Real.log (N : ℝ)) ^ 2) 1
    have hM : 1 ≤ M := le_max_right _ _
    have hM_le : M ≤ 4 * (Real.log (N : ℝ)) ^ 2 := by
      refine max_le ?_ ?_
      · nlinarith [sq_nonneg (Real.log (N : ℝ))]
      · nlinarith
    have hsqrtM_le : Real.sqrt M ≤ 2 * Real.log (N : ℝ) := by
      have h4 : Real.sqrt M ≤ Real.sqrt (4 * (Real.log (N : ℝ)) ^ 2) := Real.sqrt_le_sqrt hM_le
      have h4_eq : Real.sqrt (4 * (Real.log (N : ℝ)) ^ 2) = 2 * Real.log (N : ℝ) := by
        rw [show (4 : ℝ) * (Real.log (N : ℝ)) ^ 2 = (2 * Real.log (N : ℝ)) ^ 2 by ring,
          Real.sqrt_sq (by positivity)]
      linarith
    have hvar_lo :
        ∀ z w : CubePoint 2 N, z ≠ w → (8 : ℝ)⁻¹ * β⁻¹ ≤ (incrementVarNNReal 2 N β z w : ℝ) := by
      intro z w hzw
      rw [coe_incrementVarNNReal hβ z w, ← variance_dgff_increment_eq_sum hβ (0 : Fin 2) z w]
      have hge := variance_dgff_increment_ge (d := 2) (D := 2) (N := N) (by norm_num) hβ
        (0 : Fin 2) hzw.symm
      norm_num at hge
      simpa using hge
    have hvar_hi :
        ∀ z w : CubePoint 2 N, (incrementVarNNReal 2 N β z w : ℝ) ≤ 144 * β⁻¹ * M := by
      intro z w
      rw [coe_incrementVarNNReal hβ z w, ← variance_dgff_increment_eq_sum hβ (0 : Fin 2) z w]
      exact variance_dgff_increment_le_two_of_one_le (by omega) hβ (0 : Fin 2) w z
    have hcol := sum_shifted_box_prob_le (d := 2) (N := N) (by norm_num) hβ (by norm_num)
      (by norm_num) hM ha hvar_lo hvar_hi
    have hmax_sq :
        (max (Real.sqrt M / a) 1) ^ 2 ≤ 4 * max ((a⁻¹ * Real.log (N : ℝ)) ^ 2) 1 := by
      have hdiv_le : Real.sqrt M / a ≤ 2 * (a⁻¹ * Real.log (N : ℝ)) := by
        have hm := mul_le_mul_of_nonneg_left hsqrtM_le (inv_nonneg.mpr ha.le)
        have hrew1 : Real.sqrt M / a = a⁻¹ * Real.sqrt M := by ring
        have hrew2 : 2 * (a⁻¹ * Real.log (N : ℝ)) = a⁻¹ * (2 * Real.log (N : ℝ)) := by ring
        linarith
      rcases le_total (Real.sqrt M / a) 1 with hle1 | hge1
      · rw [max_eq_right hle1]
        have : (1 : ℝ) ≤ max ((a⁻¹ * Real.log (N : ℝ)) ^ 2) 1 := le_max_right _ _
        linarith
      · rw [max_eq_left hge1]
        have hsq : (Real.sqrt M / a) ^ 2 ≤ 4 * (a⁻¹ * Real.log (N : ℝ)) ^ 2 := by
          nlinarith [show (0 : ℝ) ≤ Real.sqrt M / a by positivity]
        have hle_max :
            (a⁻¹ * Real.log (N : ℝ)) ^ 2 ≤ max ((a⁻¹ * Real.log (N : ℝ)) ^ 2) 1 :=
          le_max_left _ _
        linarith
    have hcube_le : (2 * (N : ℝ) + 1) ^ 2 ≤ 9 * (N : ℝ) ^ 2 := by
      have : 2 * (N : ℝ) + 1 ≤ 3 * (N : ℝ) := by linarith
      nlinarith
    have hstep :=
      (shifted_integral_localTime_sq_le 2 N β a).trans
        (add_le_add_right hcol ((2 * (N : ℝ) + 1) ^ 2))
    have h1_le_max : (1 : ℝ) ≤ max ((a⁻¹ * Real.log (N : ℝ)) ^ 2) 1 := le_max_right _ _
    have hinner :
        (∫ u : FieldSpace 2 2 N,
          (∫ z : EuclideanSpace ℝ (Fin 2), localTime 2 2 N z u ^ 2)
            ∂(shiftedDgffMeasure 2 N β a)) ≤
        9 * (1 + 4 * K ^ 2) * max ((a⁻¹ * Real.log (N : ℝ)) ^ 2) 1 * (N : ℝ) ^ 2 := by
      calc
        (∫ u : FieldSpace 2 2 N,
          (∫ z : EuclideanSpace ℝ (Fin 2), localTime 2 2 N z u ^ 2)
            ∂(shiftedDgffMeasure 2 N β a))
          ≤ (2 * (N : ℝ) + 1) ^ 2 +
              (2 * (N : ℝ) + 1) ^ 2 * (K * max (Real.sqrt M / a) 1) ^ 2 := hstep
        _ = (2 * (N : ℝ) + 1) ^ 2 * (1 + K ^ 2 * (max (Real.sqrt M / a) 1) ^ 2) := by ring
        _ ≤ (9 * (N : ℝ) ^ 2) * (1 + K ^ 2 * (4 * max ((a⁻¹ * Real.log (N : ℝ)) ^ 2) 1)) := by
            refine mul_le_mul hcube_le ?_ (by positivity) (by positivity)
            nlinarith [sq_nonneg K]
        _ ≤ (9 * (N : ℝ) ^ 2) *
              ((1 + 4 * K ^ 2) * max ((a⁻¹ * Real.log (N : ℝ)) ^ 2) 1) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            nlinarith [sq_nonneg K]
        _ = 9 * (1 + 4 * K ^ 2) * max ((a⁻¹ * Real.log (N : ℝ)) ^ 2) 1 * (N : ℝ) ^ 2 := by ring
    rw [driftCollisionEnergy_def]
    calc
      γ * (∫ u : FieldSpace 2 2 N,
            (∫ z : EuclideanSpace ℝ (Fin 2), localTime 2 2 N z u ^ 2)
              ∂(shiftedDgffMeasure 2 N β a))
        ≤ γ * (9 * (1 + 4 * K ^ 2) * max ((a⁻¹ * Real.log (N : ℝ)) ^ 2) 1 * (N : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left hinner hγ
      _ = 9 * (1 + 4 * K ^ 2) * γ * max ((a⁻¹ * Real.log (N : ℝ)) ^ 2) 1 * (N : ℝ) ^ 2 := by
          ring
      _ ≤ max (9 * (1 + 4 * K ^ 2)) 90 * γ *
            max ((a⁻¹ * Real.log (N : ℝ)) ^ 2) 1 * (N : ℝ) ^ 2 := by
          refine mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (le_max_left _ _) hγ) (by positivity))
            (by positivity)

/-- Upper bound on $I_1$ in dimension $d \ge 3$ (Proposition 2.2(ii) with the
corrected `a^{-d} ∨ 1` scaling): there exists `C > 0` independent of `N, β, γ, a` such that for
all `N ≥ 1`, `β > 0`, `γ ≥ 0`, `a > 0`, `I_1 ≤ C * γ * ((a⁻¹ ^ d) ∨ 1) * N^d`. -/
theorem driftCollisionEnergy_le_three {d : ℕ} (hd : 3 ≤ d) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (N : ℕ), 1 ≤ N → ∀ {β γ a : ℝ}, 0 < β → 0 ≤ γ → 0 < a →
        driftCollisionEnergy d N β γ a ≤
          C * γ * max (a⁻¹ ^ d) 1 * (N : ℝ) ^ d := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  set C₁ : ℝ := (4 * (d : ℝ))⁻¹
  set C₂ : ℝ := 2 ^ d * (d : ℝ) * 3 ^ (d - 1)
  set K : ℝ := collisionConstant C₁ C₂
  have hC₁_pos : 0 < C₁ := by positivity
  have hC₂_pos : 0 < C₂ := by positivity
  have hK_pos : 0 < K := collisionConstant_pos hC₁_pos hC₂_pos
  refine ⟨(3 : ℝ) ^ d * (1 + K ^ d), by positivity, fun N hN {β γ a} hβ hγ ha ↦ ?_⟩
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hvar_lo :
      ∀ z w : CubePoint d N, z ≠ w → C₁ * β⁻¹ ≤ (incrementVarNNReal d N β z w : ℝ) := by
    intro z w hzw
    rw [coe_incrementVarNNReal hβ z w,
      ← variance_dgff_increment_eq_sum hβ (⟨0, by omega⟩ : Fin d) z w]
    exact variance_dgff_increment_ge (d := d) (D := d) (N := N) (by omega) hβ
      (⟨0, by omega⟩ : Fin d) hzw.symm
  have hvar_hi :
      ∀ z w : CubePoint d N, (incrementVarNNReal d N β z w : ℝ) ≤ C₂ * β⁻¹ * 1 := by
    intro z w
    rw [coe_incrementVarNNReal hβ z w,
      ← variance_dgff_increment_eq_sum hβ (⟨0, by omega⟩ : Fin d) z w, mul_one]
    exact variance_dgff_increment_le_three hd hN hβ (⟨0, by omega⟩ : Fin d) w z
  have hcol := sum_shifted_box_prob_le (d := d) (N := N) (by omega) hβ hC₁_pos hC₂_pos le_rfl
    ha hvar_lo hvar_hi
  have hmax_pow : (max (Real.sqrt 1 / a) 1) ^ d = max (a⁻¹ ^ d) 1 := by
    rw [Real.sqrt_one, one_div]
    rcases le_total a⁻¹ 1 with hle | hge
    · rw [max_eq_right hle, one_pow,
        max_eq_right (pow_le_one₀ (by positivity) hle)]
    · rw [max_eq_left hge, max_eq_left (one_le_pow₀ hge)]
  have hcube_le : (2 * (N : ℝ) + 1) ^ d ≤ (3 : ℝ) ^ d * (N : ℝ) ^ d := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by linarith) d
  have hstep :=
    (shifted_integral_localTime_sq_le d N β a).trans (add_le_add_right hcol ((2 * (N : ℝ) + 1) ^ d))
  have h1_le_max : (1 : ℝ) ≤ max (a⁻¹ ^ d) 1 := le_max_right _ _
  have hinner :
      (∫ u : FieldSpace d d N,
        (∫ z : EuclideanSpace ℝ (Fin d), localTime d d N z u ^ 2) ∂(shiftedDgffMeasure d N β a)) ≤
      (3 : ℝ) ^ d * (1 + K ^ d) * max (a⁻¹ ^ d) 1 * (N : ℝ) ^ d := by
    calc
      (∫ u : FieldSpace d d N,
        (∫ z : EuclideanSpace ℝ (Fin d), localTime d d N z u ^ 2) ∂(shiftedDgffMeasure d N β a))
        ≤ (2 * (N : ℝ) + 1) ^ d +
            (2 * (N : ℝ) + 1) ^ d * (K * max (Real.sqrt 1 / a) 1) ^ d := hstep
      _ = (2 * (N : ℝ) + 1) ^ d * (1 + K ^ d * (max (Real.sqrt 1 / a) 1) ^ d) := by
          rw [mul_pow]; ring
      _ = (2 * (N : ℝ) + 1) ^ d * (1 + K ^ d * max (a⁻¹ ^ d) 1) := by
          rw [hmax_pow]
      _ ≤ ((3 : ℝ) ^ d * (N : ℝ) ^ d) * ((1 + K ^ d) * max (a⁻¹ ^ d) 1) := by
          refine mul_le_mul hcube_le ?_ (by positivity) (by positivity)
          nlinarith [pow_nonneg hK_pos.le d]
      _ = (3 : ℝ) ^ d * (1 + K ^ d) * max (a⁻¹ ^ d) 1 * (N : ℝ) ^ d := by ring
  rw [driftCollisionEnergy_def]
  calc
    γ * (∫ u : FieldSpace d d N,
          (∫ z : EuclideanSpace ℝ (Fin d), localTime d d N z u ^ 2) ∂(shiftedDgffMeasure d N β a))
      ≤ γ * ((3 : ℝ) ^ d * (1 + K ^ d) * max (a⁻¹ ^ d) 1 * (N : ℝ) ^ d) :=
        mul_le_mul_of_nonneg_left hinner hγ
    _ = (3 : ℝ) ^ d * (1 + K ^ d) * γ * max (a⁻¹ ^ d) 1 * (N : ℝ) ^ d := by ring

end CollisionEnergyBounds

/-! ### 2. Partition Function Lower Bounds (Proposition 2.1) -/

section PartitionFunctionLowerBound

/-- Partition function lower bound in dimension $d = 2$ (Proposition 2.1(i)):
there exists `C > 0` independent of `N, β, γ` such that for all `N ≥ 2`, `β > 0`, `γ ≥ 0`,
`-(C * (β + γ) * N^2 * log N) ≤ log Z_{N, 2, 2, β, γ}`. -/
theorem log_partitionFunction_ge_two :
    ∃ C : ℝ, 0 < C ∧
      ∀ (N : ℕ), 2 ≤ N → ∀ {β γ : ℝ}, 0 < β → 0 ≤ γ →
        -(C * (β + γ) * (N : ℝ) ^ 2 * Real.log (N : ℝ)) ≤
          Real.log (partitionFunction 2 2 N β γ) := by
  obtain ⟨C₁, hC₁, hI1⟩ := driftCollisionEnergy_le_two
  set C₂ : ℝ := (2 : ℝ) * Real.pi ^ 2 * (3 : ℝ) ^ 2
  refine ⟨max (4 * C₁) C₂, by positivity, fun N hN {β γ} hβ hγ ↦ ?_⟩
  have hN_ge2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hlog_ge_half : (1 / 2 : ℝ) ≤ Real.log (N : ℝ) := by
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have hexp : Real.exp (1 / 2 : ℝ) ≤ 2 := by
        have hsq : Real.exp 1 ≤ 2 ^ 2 := by
          have := Real.exp_one_lt_d9
          norm_num at this ⊢
          linarith
        have h1 : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
          rw [← Real.exp_nat_mul]; norm_num
        nlinarith [Real.exp_pos (1 / 2 : ℝ)]
      rwa [Real.le_log_iff_exp_le zero_lt_two]
    exact hlog2.trans (Real.log_le_log zero_lt_two hN_ge2)
  have hlog_pos : 0 < Real.log (N : ℝ) := by linarith
  let a : ℝ := Real.sqrt (Real.log (N : ℝ))
  have ha : 0 < a := Real.sqrt_pos.mpr hlog_pos
  have ha_sq : a ^ 2 = Real.log (N : ℝ) := Real.sq_sqrt hlog_pos.le
  have hmax_le : max ((a⁻¹ * Real.log (N : ℝ)) ^ 2) 1 ≤ 4 * Real.log (N : ℝ) := by
    have h1 : (a⁻¹ * Real.log (N : ℝ)) ^ 2 = Real.log (N : ℝ) := by
      have ha_ne : a ≠ 0 := ha.ne'
      calc
        (a⁻¹ * Real.log (N : ℝ)) ^ 2 = (Real.log (N : ℝ)) ^ 2 / a ^ 2 := by ring
        _ = (Real.log (N : ℝ)) ^ 2 / Real.log (N : ℝ) := by rw [ha_sq]
        _ = Real.log (N : ℝ) := by field_simp [hlog_pos.ne']
    rw [h1]
    exact max_le (by linarith) (by linarith)
  have hbnd1 :
      driftCollisionEnergy 2 N β γ a ≤
        (4 * C₁) * γ * (N : ℝ) ^ 2 * Real.log (N : ℝ) := by
    calc
      driftCollisionEnergy 2 N β γ a
        ≤ C₁ * γ * max ((a⁻¹ * Real.log (N : ℝ)) ^ 2) 1 * (N : ℝ) ^ 2 :=
          hI1 N (by omega) hβ hγ ha
      _ ≤ C₁ * γ * (4 * Real.log (N : ℝ)) * (N : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hmax_le (by positivity)) (sq_nonneg _)
      _ = (4 * C₁) * γ * (N : ℝ) ^ 2 * Real.log (N : ℝ) := by ring
  have hbnd2 :
      driftTiltEntropy 2 N β a ≤ C₂ * β * (N : ℝ) ^ 2 * Real.log (N : ℝ) := by
    have h2 := driftTiltEntropy_le (d := 2) (by norm_num) N hβ.le a
    rw [ha_sq] at h2
    calc
      driftTiltEntropy 2 N β a ≤ C₂ * β * Real.log (N : ℝ) * (N : ℝ) ^ 2 := h2
      _ = C₂ * β * (N : ℝ) ^ 2 * Real.log (N : ℝ) := by ring
  have hsum_le :
      driftCollisionEnergy 2 N β γ a + driftTiltEntropy 2 N β a ≤
        max (4 * C₁) C₂ * (β + γ) * (N : ℝ) ^ 2 * Real.log (N : ℝ) := by
    have hscale : 0 ≤ (N : ℝ) ^ 2 * Real.log (N : ℝ) := by positivity
    have h1 :
        (4 * C₁) * γ * (N : ℝ) ^ 2 * Real.log (N : ℝ) ≤
          max (4 * C₁) C₂ * γ * (N : ℝ) ^ 2 * Real.log (N : ℝ) := by
      have := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left (4 * C₁) C₂) hγ) hscale
      linarith
    have h2 :
        C₂ * β * (N : ℝ) ^ 2 * Real.log (N : ℝ) ≤
          max (4 * C₁) C₂ * β * (N : ℝ) ^ 2 * Real.log (N : ℝ) := by
      have := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right (4 * C₁) C₂) hβ.le) hscale
      linarith
    calc
      driftCollisionEnergy 2 N β γ a + driftTiltEntropy 2 N β a
        ≤ (4 * C₁) * γ * (N : ℝ) ^ 2 * Real.log (N : ℝ) +
            C₂ * β * (N : ℝ) ^ 2 * Real.log (N : ℝ) := add_le_add hbnd1 hbnd2
      _ ≤ max (4 * C₁) C₂ * γ * (N : ℝ) ^ 2 * Real.log (N : ℝ) +
            max (4 * C₁) C₂ * β * (N : ℝ) ^ 2 * Real.log (N : ℝ) := add_le_add h1 h2
      _ = max (4 * C₁) C₂ * (β + γ) * (N : ℝ) ^ 2 * Real.log (N : ℝ) := by ring
  exact (neg_le_neg hsum_le).trans (neg_add_le_log_partitionFunction 2 N hβ hγ a)

/-- Partition function lower bound in dimension $d \ge 3$ (Proposition 2.1(ii)):
there exists `C > 0` independent of `N, β, γ` such that for all `N ≥ 1`, `β > 0`, `γ ≥ 0`,
`-(C * (β + γ) * N^d) ≤ log Z_{N, d, d, β, γ}`. -/
theorem log_partitionFunction_ge_three {d : ℕ} (hd : 3 ≤ d) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (N : ℕ), 1 ≤ N → ∀ {β γ : ℝ}, 0 < β → 0 ≤ γ →
        -(C * (β + γ) * (N : ℝ) ^ d) ≤ Real.log (partitionFunction d d N β γ) := by
  obtain ⟨C₁, hC₁, hI1⟩ := driftCollisionEnergy_le_three hd
  set C₂ : ℝ := (d : ℝ) * Real.pi ^ 2 * (3 : ℝ) ^ d
  refine ⟨max C₁ C₂, by positivity, fun N hN {β γ} hβ hγ ↦ ?_⟩
  have hbnd1 : driftCollisionEnergy d N β γ 1 ≤ C₁ * γ * (N : ℝ) ^ d := by
    have h1 := hI1 N hN hβ hγ zero_lt_one
    simp only [inv_one, one_pow, max_self, mul_one] at h1
    exact h1
  have hbnd2 : driftTiltEntropy d N β 1 ≤ C₂ * β * (N : ℝ) ^ d := by
    have h2 := driftTiltEntropy_le (d := d) (by omega) N hβ.le 1
    simp only [one_pow, mul_one] at h2
    exact h2
  have hsum_le :
      driftCollisionEnergy d N β γ 1 + driftTiltEntropy d N β 1 ≤
        max C₁ C₂ * (β + γ) * (N : ℝ) ^ d := by
    have hNd_nn : 0 ≤ (N : ℝ) ^ d := by positivity
    have h1 : C₁ * γ * (N : ℝ) ^ d ≤ max C₁ C₂ * γ * (N : ℝ) ^ d := by
      have := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left C₁ C₂) hγ) hNd_nn
      linarith
    have h2 : C₂ * β * (N : ℝ) ^ d ≤ max C₁ C₂ * β * (N : ℝ) ^ d := by
      have := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right C₁ C₂) hβ.le) hNd_nn
      linarith
    calc
      driftCollisionEnergy d N β γ 1 + driftTiltEntropy d N β 1
        ≤ C₁ * γ * (N : ℝ) ^ d + C₂ * β * (N : ℝ) ^ d := add_le_add hbnd1 hbnd2
      _ ≤ max C₁ C₂ * γ * (N : ℝ) ^ d + max C₁ C₂ * β * (N : ℝ) ^ d := add_le_add h1 h2
      _ = max C₁ C₂ * (β + γ) * (N : ℝ) ^ d := by ring
  exact (neg_le_neg hsum_le).trans (neg_add_le_log_partitionFunction d N hβ hγ 1)

end PartitionFunctionLowerBound

end Papers.arxiv_2112_13007
