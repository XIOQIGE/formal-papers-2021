module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Judith J. Lok, Department of Mathematics,
   Statistics, Boston University, "Optimal estimation of coarse structural nested mean models
   with application to initiating ART in HIV infected patients", arXiv:2106.12677,
   https://arxiv.org/abs/2106.12677. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_12677.WitnessProcess

import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-!
# Pooled Logistic Fisher Information and `Theorem \ref{qoptHH2}` Witness (`sysW`)

Explicit instantiation of the pooled logistic propensity score (`Theorem \ref{thetahat}`) and
optimal longitudinal coarse-SNMM theorem (`Theorem \ref{qoptHH2}`) of Judith J. Lok
(`arXiv:2106.12677`) on the non-rank-preserving `128`-point process `sysW`:

* Exact pooled-logistic parameter `θ_* = (log 3, log 3)` matching `pModW`, with diagonal
  non-singular Fisher information `I_{θ_*} = diag(3/16, 3/32)`.
* Explicit evaluation of the optimal contrast `deltaVecLinearFn` and optimal weight `qOptLinear`.
* Exact expected derivative matrices for `qOpt` (`-!![21/64, 3/64; 3/64, 9/64]`) and `ϕW`
  (`-!![27/32, -3/32; 3/32, 3/32]`), and full instantiation of `qoptHH2_optimality_eq` and
  `qoptHH2_sandwichVar_le`.

## Formalization Notes

None (see `Papers/arxiv_2106_12677/WitnessErrata.lean` and `README.md#formalization-notes` for
errata demonstrations on `sysW` and `sysW.toEndOfStudy`).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set WithLp
open scoped ENNReal NNReal ProbabilityTheory InnerProductSpace Topology Matrix

namespace Papers.arxiv_2106_12677

section LogisticAndOptimalWitness

private lemma eq_of_measurable_comap {Ω α : Type*} [MeasurableSpace α]
    (φ : Ω → α) {g : Ω → ℝ}
    (hg : Measurable[MeasurableSpace.comap φ inferInstance] g) {ω₁ ω₂ : Ω}
    (hφ : φ ω₁ = φ ω₂) : g ω₁ = g ω₂ := by
  rcases hg (measurableSet_singleton (g ω₁)) with ⟨U, _, hU⟩
  have h1 : ω₁ ∈ φ ⁻¹' U := hU.symm ▸ (Set.mem_singleton (g ω₁))
  rw [Set.mem_preimage, hφ] at h1
  have h2 : ω₂ ∈ g ⁻¹' {g ω₁} := hU ▸ h1
  exact h2.symm

private lemma sum_omegaW_app (f : ΩW → ℝ) :
    ∑ ω : ΩW, f ω = ∑ l₀ : Bool, ∑ r₀ : Fin 4, ∑ r₁ : Fin 4, ∑ e₁ : Bool, ∑ e₂ : Bool,
      f (l₀, r₀, r₁, e₁, e₂) := by
  simp only [Fintype.sum_prod_type]

/-- Pooled-logistic covariate vector matching `pModW` on `sysW.overlineAZero`. -/
def xPW (m : ℕ) (hl : Fin (m + 1) → ℝ) : EuclideanSpace ℝ (Fin 2) :=
  match m with
  | 0 => toLp 2 ![if 0 < hl 0 then 1 else -1, 0]
  | 1 => toLp 2 ![0, if 0 < hl ⟨1, by omega⟩ then 1 else -1]
  | _ + 2 => 0

lemma xPW_def (m : ℕ) (hl : Fin (m + 1) → ℝ) :
    xPW m hl = match m with
      | 0 => toLp 2 ![if 0 < hl 0 then 1 else -1, 0]
      | 1 => toLp 2 ![0, if 0 < hl ⟨1, by omega⟩ then 1 else -1]
      | _ + 2 => 0 := rfl

/-- True pooled-logistic nuisance parameter `θ_* = (log 3, log 3)`. -/
def θWStar : EuclideanSpace ℝ (Fin 2) := toLp 2 ![Real.log 3, Real.log 3]

private lemma logisticProb_log_three : logisticProb (Real.log 3) = 3 / 4 := by
  rw [logisticProb_def, Real.exp_neg, Real.exp_log (by norm_num)]; norm_num

private lemma logisticProb_neg_log_three : logisticProb (-Real.log 3) = 1 / 4 := by
  rw [logisticProb_def, neg_neg, Real.exp_log (by norm_num)]; norm_num

lemma logisticPropensity_xPW_eq_pModW : logisticPropensity xPW θWStar = pModW := by
  funext m hl
  rcases m with _ | _ | m
  · simp only [logisticPropensity_def, xPW, θWStar, pModW_zero, PiLp.inner_apply,
      RCLike.inner_apply, conj_trivial, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    by_cases h : 0 < hl 0
    · simp [h, logisticProb_log_three]
    · simp [h, logisticProb_neg_log_three]
  · rw [show pModW (0 + 1) hl = if 0 < hl 1 then 3 / 4 else 1 / 4 from rfl,
      logisticPropensity_def,
      show xPW (0 + 1) hl = toLp 2 ![0, if 0 < hl 1 then 1 else -1] from rfl]
    simp only [θWStar, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    by_cases h : 0 < hl 1
    · rw [ite_eq_left h, ite_eq_left h]; simp [logisticProb_log_three]
    · rw [ite_eq_right h, ite_eq_right h]; simp [logisticProb_neg_log_three]
  · simp [logisticPropensity_def, xPW, pModW_add_two, logisticProb_def]
    norm_num

lemma sysW_correctPropensity_logistic :
    IsCorrectPropensityModel sysW PW (logisticPropensity xPW θWStar) := by
  rw [logisticPropensity_xPW_eq_pModW]; exact sysW_correctPropensity

lemma xPW_meas : ∀ m ≤ 1, Measurable (xPW m) := by
  intro m hm
  interval_cases m
  · refine (WithLp.measurable_toLp 2 (Fin 2 → ℝ)).comp (measurable_pi_iff.mpr fun i ↦ ?_)
    fin_cases i
    · exact Measurable.ite ((measurable_pi_apply 0) measurableSet_Ioi)
        measurable_const measurable_const
    · exact measurable_const
  · refine (WithLp.measurable_toLp 2 (Fin 2 → ℝ)).comp (measurable_pi_iff.mpr fun i ↦ ?_)
    fin_cases i
    · exact measurable_const
    · exact Measurable.ite ((measurable_pi_apply (⟨1, by omega⟩ : Fin 2)) measurableSet_Ioi)
        measurable_const measurable_const

lemma xPW_bdd : ∀ m ≤ 1, ∃ C : ℝ, ∀ u, ‖xPW m u‖ ≤ C := by
  intro m hm; refine ⟨1, fun u ↦ ?_⟩
  interval_cases m <;> rw [EuclideanSpace.norm_eq] <;> refine Real.sqrt_le_one.mpr ?_
  · simp only [xPW, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs,
      sq_abs, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
    split_ifs <;> norm_num
  · simp only [xPW, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs,
      sq_abs, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
    split_ifs <;> norm_num

lemma pooledLogisticScore_sysW_eval (ω : ΩW) :
    pooledLogisticScore sysW xPW θWStar ω 0 =
      (boolInd (a0Fn ω.1 ω.2.1) - (if ω.1 then (3 : ℝ) / 4 else 1 / 4)) *
        (if ω.1 then 1 else -1) ∧
    pooledLogisticScore sysW xPW θWStar ω 1 =
      if a0Fn ω.1 ω.2.1 = false then
        (boolInd (a1Step ω.2.2.2.1 ω.2.2.1) -
          (if ω.2.2.2.1 then (3 : ℝ) / 4 else 1 / 4)) * rademacher ω.2.2.2.1
      else 0 := by
  classical
  have hmem0 : ω ∈ sysW.overlineAZero 0 := fun j hj ↦ absurd hj (Nat.not_lt_zero j)
  have hp0 : logisticPropensity xPW θWStar 0 (sysW.histL 0 ω) =
      if ω.1 then (3 : ℝ) / 4 else 1 / 4 := by
    rw [logisticPropensity_xPW_eq_pModW]; cases h : ω.1 <;>
      simp [pModW_zero, sysW_histL_apply, sysW_L_zero, h]
  have hx0 : xPW 0 (sysW.histL 0 ω) = toLp 2 ![if ω.1 then (1 : ℝ) else -1, 0] := by
    cases h : ω.1 <;> simp [xPW, sysW_histL_apply, sysW_L_zero, h]
  have hx01 : xPW 0 (sysW.histL 0 ω) 1 = 0 := rfl
  have hx10 : xPW 1 (sysW.histL 1 ω) 0 = 0 := rfl
  rw [pooledLogisticScore_def, nuisanceScoreSum_def, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [nuisanceTerm_def, Set.indicator_apply, PiLp.add_apply]
  constructor
  · rw [ite_eq_left hmem0, PiLp.smul_apply, smul_eq_mul, hp0, hx0]
    by_cases hm1 : ω ∈ sysW.overlineAZero 1
    · rw [ite_eq_left hm1, PiLp.smul_apply, smul_eq_mul, hx10, mul_zero, add_zero]
      cases h : ω.1 <;> simp [sysW_A_zero, h]
    · rw [ite_eq_right hm1, PiLp.zero_apply, add_zero]
      cases h : ω.1 <;> simp [sysW_A_zero, h]
  · rw [ite_eq_left hmem0, PiLp.smul_apply, smul_eq_mul, hx01, mul_zero, zero_add]
    by_cases ha0 : a0Fn ω.1 ω.2.1 = false
    · have hm1 : ω ∈ sysW.overlineAZero 1 := (sysW_overlineAZero_one_iff ω).mpr ha0
      rw [ite_eq_left hm1, PiLp.smul_apply, smul_eq_mul, ite_eq_left ha0]
      have hA1 : sysW.A 1 ω = a1Step ω.2.2.2.1 ω.2.2.1 := by
        rw [sysW_A_succ]; simp [a1Fn_def, ha0]
      have hp1 : logisticPropensity xPW θWStar 1 (sysW.histL 1 ω) =
          if ω.2.2.2.1 then (3 : ℝ) / 4 else 1 / 4 := by
        rw [logisticPropensity_xPW_eq_pModW]; cases he : ω.2.2.2.1 <;>
          simp [pModW_one, sysW_histL_apply, sysW_L_one, ha0, he, rademacher_def]
      have hx11 : xPW 1 (sysW.histL 1 ω) 1 = rademacher ω.2.2.2.1 := by
        cases he : ω.2.2.2.1 <;>
          simp [xPW, sysW_histL_apply, sysW_L_one, ha0, he, rademacher_def]
      rw [hA1, hp1, hx11]
    · have hm1 : ω ∉ sysW.overlineAZero 1 := fun h ↦ ha0 ((sysW_overlineAZero_one_iff ω).mp h)
      rw [ite_eq_right hm1, ite_eq_right ha0, PiLp.zero_apply]

lemma sysW_pooledLogisticScore_secondMomentMatrix :
    secondMomentMatrix PW (pooledLogisticScore sysW xPW θWStar) = !![3 / 16, 0; 0, 3 / 32] := by
  have hsum_a0_sq : ∀ l₀ : Bool,
      ∑ r₀ : Fin 4, ((boolInd (a0Fn l₀ r₀) - (if l₀ then (3 : ℝ) / 4 else 1 / 4)) *
        (if l₀ then 1 else -1)) ^ 2 = 3 / 4 := fun l₀ ↦ by
    cases l₀ <;> rw [Fin.sum_univ_four] <;> simp [a0Fn_def, boolInd_def] <;> norm_num
  have hsum_a1_zero : ∀ e₁ : Bool,
      ∑ r₁ : Fin 4, (boolInd (a1Step e₁ r₁) - (if e₁ then (3 : ℝ) / 4 else 1 / 4)) *
        rademacher e₁ = 0 := fun e₁ ↦ by
    cases e₁ <;> rw [Fin.sum_univ_four] <;> simp [a1Step_def, boolInd_def, rademacher_def] <;>
      norm_num
  have hsum_a1_sq : ∀ e₁ : Bool,
      ∑ r₁ : Fin 4, ((boolInd (a1Step e₁ r₁) - (if e₁ then (3 : ℝ) / 4 else 1 / 4)) *
        rademacher e₁) ^ 2 = 3 / 4 := fun e₁ ↦ by
    cases e₁ <;> rw [Fin.sum_univ_four] <;> simp [a1Step_def, boolInd_def, rademacher_def] <;>
      norm_num
  have hcard : (Fintype.card ΩW : ℝ) = 128 := by norm_num
  ext i j
  simp only [secondMomentMatrix_def, crossSecondMomentMatrix_apply, PW_def,
    integral_uniformFinMeasure, hcard]
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one]
  · have hs : ∑ ω : ΩW, pooledLogisticScore sysW xPW θWStar ω 0 *
        pooledLogisticScore sysW xPW θWStar ω 0 = 24 := by
      rw [sum_omegaW_app]
      have hterm : ∀ ω : ΩW, pooledLogisticScore sysW xPW θWStar ω 0 *
          pooledLogisticScore sysW xPW θWStar ω 0 =
          ((boolInd (a0Fn ω.1 ω.2.1) - (if ω.1 then (3 : ℝ) / 4 else 1 / 4)) *
            (if ω.1 then 1 else -1)) ^ 2 := fun ω ↦ by
        rw [(pooledLogisticScore_sysW_eval ω).1, sq]
      have hinner : ∀ l₀ : Bool, ∀ r₀ : Fin 4,
          (∑ _r₁ : Fin 4, ∑ _e₁ : Bool, ∑ _e₂ : Bool,
            ((boolInd (a0Fn l₀ r₀) - (if l₀ then (3 : ℝ) / 4 else 1 / 4)) *
              (if l₀ then 1 else -1)) ^ 2) =
          ((boolInd (a0Fn l₀ r₀) - (if l₀ then (3 : ℝ) / 4 else 1 / 4)) *
            (if l₀ then 1 else -1)) ^ 2 * 16 := fun l₀ r₀ ↦ by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Fintype.card_bool,
          nsmul_eq_mul]
        ring
      simp_rw [hterm, hinner, ← Finset.sum_mul, hsum_a0_sq]
      norm_num
    rw [hs]; norm_num
  · have hs : ∑ ω : ΩW, pooledLogisticScore sysW xPW θWStar ω 0 *
        pooledLogisticScore sysW xPW θWStar ω 1 = 0 := by
      rw [sum_omegaW_app]
      refine Finset.sum_eq_zero fun l₀ _ ↦ Finset.sum_eq_zero fun r₀ _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun e₁ _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun _ _ ↦ ?_
      have hsw : ∀ e₂ : Bool, ∀ r₁ : Fin 4,
          pooledLogisticScore sysW xPW θWStar (l₀, r₀, r₁, e₁, e₂) 0 *
            pooledLogisticScore sysW xPW θWStar (l₀, r₀, r₁, e₁, e₂) 1 =
          if a0Fn l₀ r₀ = false then
            ((boolInd (a0Fn l₀ r₀) - (if l₀ then (3 : ℝ) / 4 else 1 / 4)) *
              (if l₀ then 1 else -1)) *
              ((boolInd (a1Step e₁ r₁) - (if e₁ then (3 : ℝ) / 4 else 1 / 4)) * rademacher e₁)
          else 0 := fun e₂ r₁ ↦ by
        rw [(pooledLogisticScore_sysW_eval _).1, (pooledLogisticScore_sysW_eval _).2]
        split_ifs <;> simp
      simp_rw [hsw]
      by_cases ha : a0Fn l₀ r₀ = false
      · have hite : ∀ r₁ : Fin 4, (if a0Fn l₀ r₀ = false then
            ((boolInd (a0Fn l₀ r₀) - (if l₀ then (3 : ℝ) / 4 else 1 / 4)) *
              (if l₀ then 1 else -1)) *
              ((boolInd (a1Step e₁ r₁) - (if e₁ then (3 : ℝ) / 4 else 1 / 4)) * rademacher e₁)
            else 0) = ((boolInd (a0Fn l₀ r₀) - (if l₀ then (3 : ℝ) / 4 else 1 / 4)) *
              (if l₀ then 1 else -1)) *
              ((boolInd (a1Step e₁ r₁) - (if e₁ then (3 : ℝ) / 4 else 1 / 4)) * rademacher e₁) :=
          fun _ ↦ ite_eq_left ha
        simp_rw [hite, ← Finset.mul_sum, hsum_a1_zero e₁, mul_zero]
      · simp [ha]
    rw [hs, mul_zero]; norm_num
  · have hcomm : ∑ ω : ΩW, pooledLogisticScore sysW xPW θWStar ω 1 *
        pooledLogisticScore sysW xPW θWStar ω 0 =
        ∑ ω : ΩW, pooledLogisticScore sysW xPW θWStar ω 0 *
        pooledLogisticScore sysW xPW θWStar ω 1 :=
      Finset.sum_congr rfl fun ω _ ↦ mul_comm _ _
    have hs : ∑ ω : ΩW, pooledLogisticScore sysW xPW θWStar ω 0 *
        pooledLogisticScore sysW xPW θWStar ω 1 = 0 := by
      rw [sum_omegaW_app]
      refine Finset.sum_eq_zero fun l₀ _ ↦ Finset.sum_eq_zero fun r₀ _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun e₁ _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun _ _ ↦ ?_
      have hsw : ∀ e₂ : Bool, ∀ r₁ : Fin 4,
          pooledLogisticScore sysW xPW θWStar (l₀, r₀, r₁, e₁, e₂) 0 *
            pooledLogisticScore sysW xPW θWStar (l₀, r₀, r₁, e₁, e₂) 1 =
          if a0Fn l₀ r₀ = false then
            ((boolInd (a0Fn l₀ r₀) - (if l₀ then (3 : ℝ) / 4 else 1 / 4)) *
              (if l₀ then 1 else -1)) *
              ((boolInd (a1Step e₁ r₁) - (if e₁ then (3 : ℝ) / 4 else 1 / 4)) * rademacher e₁)
          else 0 := fun e₂ r₁ ↦ by
        rw [(pooledLogisticScore_sysW_eval _).1, (pooledLogisticScore_sysW_eval _).2]
        split_ifs <;> simp
      simp_rw [hsw]
      by_cases ha : a0Fn l₀ r₀ = false
      · have hite : ∀ r₁ : Fin 4, (if a0Fn l₀ r₀ = false then
            ((boolInd (a0Fn l₀ r₀) - (if l₀ then (3 : ℝ) / 4 else 1 / 4)) *
              (if l₀ then 1 else -1)) *
              ((boolInd (a1Step e₁ r₁) - (if e₁ then (3 : ℝ) / 4 else 1 / 4)) * rademacher e₁)
            else 0) = ((boolInd (a0Fn l₀ r₀) - (if l₀ then (3 : ℝ) / 4 else 1 / 4)) *
              (if l₀ then 1 else -1)) *
              ((boolInd (a1Step e₁ r₁) - (if e₁ then (3 : ℝ) / 4 else 1 / 4)) * rademacher e₁) :=
          fun _ ↦ ite_eq_left ha
        simp_rw [hite, ← Finset.mul_sum, hsum_a1_zero e₁, mul_zero]
      · simp [ha]
    rw [hcomm, hs, mul_zero]; norm_num
  · have hs : ∑ ω : ΩW, pooledLogisticScore sysW xPW θWStar ω 1 *
        pooledLogisticScore sysW xPW θWStar ω 1 = 12 := by
      rw [sum_omegaW_app]
      have hterm : ∀ ω : ΩW, pooledLogisticScore sysW xPW θWStar ω 1 *
          pooledLogisticScore sysW xPW θWStar ω 1 =
          if a0Fn ω.1 ω.2.1 = false then
            ((boolInd (a1Step ω.2.2.2.1 ω.2.2.1) -
              (if ω.2.2.2.1 then (3 : ℝ) / 4 else 1 / 4)) * rademacher ω.2.2.2.1) ^ 2
          else 0 := fun ω ↦ by
        rw [(pooledLogisticScore_sysW_eval ω).2]; split_ifs <;> simp [sq]
      have hr1 : ∀ l₀ r₀ e₁, (∑ r₁ : Fin 4, ∑ _e₂ : Bool, if a0Fn l₀ r₀ = false then
          ((boolInd (a1Step e₁ r₁) - (if e₁ then (3 : ℝ) / 4 else 1 / 4)) * rademacher e₁) ^ 2
          else 0) = if a0Fn l₀ r₀ = false then (3 / 2 : ℝ) else 0 := fun l₀ r₀ e₁ ↦ by
        by_cases ha : a0Fn l₀ r₀ = false
        · have hite : ∀ r₁ : Fin 4, (∑ _e₂ : Bool, if a0Fn l₀ r₀ = false then
              ((boolInd (a1Step e₁ r₁) - (if e₁ then (3 : ℝ) / 4 else 1 / 4)) *
                rademacher e₁) ^ 2 else 0) =
              ((boolInd (a1Step e₁ r₁) - (if e₁ then (3 : ℝ) / 4 else 1 / 4)) *
                rademacher e₁) ^ 2 * 2 := fun r₁ ↦ by
            rw [ite_eq_left ha, Finset.sum_const, Finset.card_univ, Fintype.card_bool,
              nsmul_eq_mul]
            ring
          rw [ite_eq_left ha]
          simp_rw [hite, ← Finset.sum_mul, hsum_a1_sq e₁]; norm_num
        · simp [ha]
      have hsw : ∀ l₀ : Bool, ∀ r₀ : Fin 4,
          (∑ r₁ : Fin 4, ∑ e₁ : Bool, ∑ _e₂ : Bool, if a0Fn l₀ r₀ = false then
            ((boolInd (a1Step e₁ r₁) - (if e₁ then (3 : ℝ) / 4 else 1 / 4)) * rademacher e₁) ^ 2
            else 0) = if a0Fn l₀ r₀ = false then (3 : ℝ) else 0 := fun l₀ r₀ ↦ by
        rw [Finset.sum_comm]; simp_rw [hr1]; rw [Fintype.sum_bool]; split_ifs <;> norm_num
      simp_rw [hterm, hsw, Fintype.sum_bool, Fin.sum_univ_four]
      simp [a0Fn_def]; norm_num
    rw [hs]; norm_num

lemma sysW_pooledLogisticScore_isUnit :
    IsUnit (secondMomentMatrix PW (pooledLogisticScore sysW xPW θWStar)) := by
  rw [sysW_pooledLogisticScore_secondMomentMatrix, Matrix.isUnit_iff_isUnit_det]
  refine isUnit_iff_ne_zero.mpr ?_
  rw [Matrix.det_fin_two_of]; norm_num

lemma sysW_deltaVecLinearFn_eval :
    (∀ ω : ΩW, deltaVecLinearFn sysW PW ϕW 0 1 (sysW.histL 0 ω) = toLp 2 ![1, 0]) ∧
    (∀ ω : ΩW, deltaVecLinearFn sysW PW ϕW 0 2 (sysW.histL 0 ω) = toLp 2 ![3 / 2, -1 / 2]) ∧
    (∀ ω ∈ sysW.overlineAZero 1,
      deltaVecLinearFn sysW PW ϕW 1 2 (sysW.histL 1 ω) = toLp 2 ![1, 1]) := by
  classical
  have h10 : ∀ j : Fin 2, ∀ ω : ΩW, condExpOn (sysW.overlineAZero 1) (sysW.sigmaL 0) PW
      (fun ω' ↦ realizedLinearFeature sysW ϕW 1 ω' j) ω = 0 := by
    intro j ω
    let ω₀ : ΩW := (ω.1, 3, 0, true, true)
    have hω₀_mem : ω₀ ∈ sysW.overlineAZero 1 := by
      rw [sysW_overlineAZero_one_iff]; cases ω.1 <;> simp [ω₀, a0Fn_def]
    have hhist : sysW.histL 0 ω = sysW.histL 0 ω₀ := by
      ext i; fin_cases i; rfl
    have hzero : ∀ ω' ∈ sysW.overlineAZero 1,
        realizedLinearFeature sysW ϕW 1 ω' j = 0 := fun ω' hω' ↦ by
      rw [realizedLinearFeature_def]
      have h1T := (sysW.mem_overlineAZero_iff_le_initTime (m := 1) (by omega)).mp hω'
      rw [ite_eq_right (not_lt.mpr h1T)]; simp
    rw [eq_of_measurable_comap (sysW.histL 0)
      (g := condExpOn (sysW.overlineAZero 1) (sysW.sigmaL 0) PW
        (fun ω' ↦ realizedLinearFeature sysW ϕW 1 ω' j))
      (measurable_condExpOn (sysW.overlineAZero 1) (sysW.sigmaL 0) PW _) hhist]
    have hae := ae_iff_forall_uniformFinMeasure.mp
      (condExpOn_comap_eq_fiberAvgOn (sysW.overlineAZero 1) (sysW.histL 0)
        (fun ω' ↦ realizedLinearFeature sysW ϕW 1 ω' j)) ω₀ hω₀_mem
    change condExpOn (sysW.overlineAZero 1) (sysW.sigmaL 0) PW _ ω₀ = _ at hae
    rw [hae, fiberAvgOn_eq_sum_filter]
    have hnum : ∑ ω' : ΩW, (if ω' ∈ sysW.overlineAZero 1 ∧ sysW.histL 0 ω' = sysW.histL 0 ω₀
        then realizedLinearFeature sysW ϕW 1 ω' j else 0) = 0 :=
      Finset.sum_eq_zero fun ω' _ ↦ by
        split_ifs with h
        · exact hzero ω' h.1
        · rfl
    rw [hnum, zero_div]
  have h2_0 : ∀ j : Fin 2, ∀ ω : ΩW,
      condExpOn (sysW.overlineAZero 1) (sysW.sigmaL 0) PW
        (fun ω' ↦ realizedLinearFeature sysW ϕW 2 ω' j) ω = 1 / 2 := by
    intro j ω
    let ω₀ : ΩW := (ω.1, 3, 0, true, true)
    have hω₀_mem : ω₀ ∈ sysW.overlineAZero 1 := by
      rw [sysW_overlineAZero_one_iff]; cases ω.1 <;> simp [ω₀, a0Fn_def]
    have hhist : sysW.histL 0 ω = sysW.histL 0 ω₀ := by
      ext i; fin_cases i; rfl
    rw [eq_of_measurable_comap (sysW.histL 0)
      (g := condExpOn (sysW.overlineAZero 1) (sysW.sigmaL 0) PW
        (fun ω' ↦ realizedLinearFeature sysW ϕW 2 ω' j))
      (measurable_condExpOn (sysW.overlineAZero 1) (sysW.sigmaL 0) PW _) hhist]
    have hae := ae_iff_forall_uniformFinMeasure.mp
      (condExpOn_comap_eq_fiberAvgOn (sysW.overlineAZero 1) (sysW.histL 0)
        (fun ω' ↦ realizedLinearFeature sysW ϕW 2 ω' j)) ω₀ hω₀_mem
    change condExpOn (sysW.overlineAZero 1) (sysW.sigmaL 0) PW _ ω₀ = _ at hae
    rw [hae, fiberAvgOn_eq_sum_filter]
    have hfeat : ∀ ω' : ΩW, ω' ∈ sysW.overlineAZero 1 →
        realizedLinearFeature sysW ϕW 2 ω' j = boolInd (a1Step ω'.2.2.2.1 ω'.2.2.1) :=
      fun ω' hω' ↦ by
        have ha0f := (sysW_overlineAZero_one_iff ω').mp hω'
        rw [realizedLinearFeature_def]
        by_cases ha1 : a1Step ω'.2.2.2.1 ω'.2.2.1 = true
        · have hT1 := (sysW_initTime_eq_one_iff ω').mpr ⟨ha0f, ha1⟩
          rw [ite_eq_left (by omega), hT1]
          fin_cases j <;> simp [ϕW_def, ha1, boolInd_def]
        · have ha1f := Bool.eq_false_iff.mpr ha1
          have hT2 := (sysW_initTime_ge_two_iff ω').mpr ⟨ha0f, ha1f⟩
          rw [ite_eq_right (not_lt.mpr hT2)]
          simp [ha1f, boolInd_def]
    have hhl0 : ∀ ω' : ΩW, sysW.histL 0 ω' = sysW.histL 0 ω₀ ↔ ω'.1 = ω.1 := fun ω' ↦ by
      constructor
      · intro h
        have h0 := congrFun h 0
        change (if ω'.1 then (1 : ℝ) else 0) = if ω₀.1 then 1 else 0 at h0
        cases h1 : ω.1 <;> cases h2 : ω'.1 <;> simp [ω₀, h1, h2] at h0 ⊢
      · intro h; ext i; fin_cases i; simp [ω₀, sysW_histL_apply, sysW_L_zero, h]
    have hsplit : ∀ (g : Bool → Fin 4 → ℝ),
        (∑ ω' : ΩW, if ω' ∈ sysW.overlineAZero 1 ∧ sysW.histL 0 ω' = sysW.histL 0 ω₀
          then g ω'.2.2.2.1 ω'.2.2.1 else 0) =
        ((∑ r₀ : Fin 4, if a0Fn ω.1 r₀ = false then (1 : ℝ) else 0) * 2) *
          ∑ r₁ : Fin 4, ∑ e₁ : Bool, g e₁ r₁ := fun g ↦ by
      rw [sum_omegaW_app]
      have hl : ∀ l₀ : Bool, (∑ r₀ : Fin 4, ∑ r₁ : Fin 4, ∑ e₁ : Bool, ∑ e₂ : Bool,
          if (l₀, r₀, r₁, e₁, e₂) ∈ sysW.overlineAZero 1 ∧
              sysW.histL 0 (l₀, r₀, r₁, e₁, e₂) = sysW.histL 0 ω₀
          then g e₁ r₁ else 0) =
          if l₀ = ω.1 then ((∑ r₀ : Fin 4, if a0Fn ω.1 r₀ = false then (1 : ℝ) else 0) * 2) *
            ∑ r₁ : Fin 4, ∑ e₁ : Bool, g e₁ r₁ else 0 := fun l₀ ↦ by
        by_cases hl0 : l₀ = ω.1
        · subst hl0; rw [ite_eq_left rfl]
          have hcond : ∀ r₀ r₁ e₁ e₂,
              ((ω.1, r₀, r₁, e₁, e₂) ∈ sysW.overlineAZero 1 ∧
                sysW.histL 0 (ω.1, r₀, r₁, e₁, e₂) = sysW.histL 0 ω₀) ↔
              a0Fn ω.1 r₀ = false := fun r₀ r₁ e₁ e₂ ↦ by
            rw [sysW_overlineAZero_one_iff, hhl0]; simp
          have hbool : ∀ c : ℝ, (∑ _e₂ : Bool, c) = c * 2 := fun c ↦ by
            simp; ring
          simp_rw [hcond, hbool]
          have hr : ∀ r₀ : Fin 4, (∑ r₁ : Fin 4, ∑ e₁ : Bool,
              (if a0Fn ω.1 r₀ = false then g e₁ r₁ else 0) * 2) =
              if a0Fn ω.1 r₀ = false then 2 * ∑ r₁ : Fin 4, ∑ e₁ : Bool, g e₁ r₁ else 0 :=
            fun r₀ ↦ by
              by_cases ha : a0Fn ω.1 r₀ = false
              · have hite : ∀ r₁ e₁, (if a0Fn ω.1 r₀ = false then g e₁ r₁ else 0) = g e₁ r₁ :=
                  fun _ _ ↦ ite_eq_left ha
                rw [ite_eq_left ha]
                simp_rw [hite, ← Finset.sum_mul]; ring
              · simp [ha]
          have hpull : ∀ r₀ : Fin 4,
              (if a0Fn ω.1 r₀ = false then 2 * ∑ r₁ : Fin 4, ∑ e₁ : Bool, g e₁ r₁ else 0) =
              (if a0Fn ω.1 r₀ = false then (1 : ℝ) else 0) *
                (2 * ∑ r₁ : Fin 4, ∑ e₁ : Bool, g e₁ r₁) := fun r₀ ↦ by
            split_ifs <;> ring
          simp_rw [hr, hpull, ← Finset.sum_mul]; ring
        · rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc hl0]
          refine Finset.sum_eq_zero fun r₀ _ ↦ Finset.sum_eq_zero fun r₁ _ ↦
            Finset.sum_eq_zero fun e₁ _ ↦ Finset.sum_eq_zero fun e₂ _ ↦ ?_
          have hne : sysW.histL 0 (l₀, r₀, r₁, e₁, e₂) ≠ sysW.histL 0 ω₀ := fun h ↦
            hl0 ((hhl0 _).mp h)
          simp [hne]
      simp_rw [hl]; rw [Finset.sum_eq_single ω.1 (fun b _ hb ↦ by simp [hb]) (by simp)]
      simp
    have hnum_eq : (∑ ω' : ΩW, if ω' ∈ sysW.overlineAZero 1 ∧ sysW.histL 0 ω' = sysW.histL 0 ω₀
        then realizedLinearFeature sysW ϕW 2 ω' j else 0) =
        ∑ ω' : ΩW, if ω' ∈ sysW.overlineAZero 1 ∧ sysW.histL 0 ω' = sysW.histL 0 ω₀
        then boolInd (a1Step ω'.2.2.2.1 ω'.2.2.1) else 0 :=
      Finset.sum_congr rfl fun ω' _ ↦ by
        split_ifs with h
        · exact hfeat ω' h.1
        · rfl
    have hc_pos : 0 < (∑ r₀ : Fin 4, if a0Fn ω.1 r₀ = false then (1 : ℝ) else 0) * 2 := by
      refine mul_pos ?_ (by norm_num)
      exact Finset.sum_pos' (fun _ _ ↦ by split_ifs <;> norm_num)
        ⟨3, Finset.mem_univ _, by cases ω.1 <;> simp [a0Fn_def]⟩
    rw [hnum_eq, hsplit (fun e₁ r₁ ↦ boolInd (a1Step e₁ r₁)), hsplit (fun _ _ ↦ 1),
      mul_div_mul_left _ _ hc_pos.ne']
    have hg : (∑ r₁ : Fin 4, ∑ e₁ : Bool, boolInd (a1Step e₁ r₁)) = 4 := by
      rw [Finset.sum_comm, Fintype.sum_bool, Fin.sum_univ_four]
      simp [a1Step_def, boolInd_def]; norm_num
    have hd : (∑ _r₁ : Fin 4, ∑ _e₁ : Bool, (1 : ℝ)) = 8 := by norm_num
    rw [hg, hd]; norm_num
  have h2_1 : ∀ j : Fin 2, ∀ ω ∈ sysW.overlineAZero 1,
      condExpOn (sysW.overlineAZero 2) (sysW.sigmaL 1) PW
        (fun ω' ↦ realizedLinearFeature sysW ϕW 2 ω' j) ω = 0 := by
    intro j ω hω
    have ha0_ω := (sysW_overlineAZero_one_iff ω).mp hω
    let ω₀ : ΩW := (ω.1, ω.2.1, 3, ω.2.2.2.1, true)
    have hω₀_mem : ω₀ ∈ sysW.overlineAZero 2 := by
      rw [sysW.mem_overlineAZero_iff_le_initTime (m := 2) (by omega), sysW_initTime_ge_two_iff]
      refine ⟨ha0_ω, ?_⟩; cases ω.2.2.2.1 <;> simp [ω₀, a1Step_def]
    have hhist : sysW.histL 1 ω = sysW.histL 1 ω₀ := by
      ext i; fin_cases i <;> rfl
    rw [eq_of_measurable_comap (sysW.histL 1)
      (g := condExpOn (sysW.overlineAZero 2) (sysW.sigmaL 1) PW
        (fun ω' ↦ realizedLinearFeature sysW ϕW 2 ω' j))
      (measurable_condExpOn (sysW.overlineAZero 2) (sysW.sigmaL 1) PW _) hhist]
    have hae := ae_iff_forall_uniformFinMeasure.mp
      (condExpOn_comap_eq_fiberAvgOn (sysW.overlineAZero 2) (sysW.histL 1)
        (fun ω' ↦ realizedLinearFeature sysW ϕW 2 ω' j)) ω₀ hω₀_mem
    change condExpOn (sysW.overlineAZero 2) (sysW.sigmaL 1) PW _ ω₀ = _ at hae
    rw [hae, fiberAvgOn_eq_sum_filter]
    have hnum : ∑ ω' : ΩW, (if ω' ∈ sysW.overlineAZero 2 ∧ sysW.histL 1 ω' = sysW.histL 1 ω₀
        then realizedLinearFeature sysW ϕW 2 ω' j else 0) = 0 :=
      Finset.sum_eq_zero fun ω' _ ↦ by
        split_ifs with h
        · rw [realizedLinearFeature_def]
          have h2T := (sysW.mem_overlineAZero_iff_le_initTime (m := 2) (by omega)).mp h.1
          rw [ite_eq_right (not_lt.mpr h2T)]; rfl
        · rfl
    rw [hnum, zero_div]
  refine ⟨fun ω ↦ ?_, fun ω ↦ ?_, fun ω hω ↦ ?_⟩
  · apply PiLp.ext fun j ↦ ?_; rw [deltaVecLinearFn_apply]
    fin_cases j <;> simp [ϕW_def, h10 0 ω, h10 1 ω]
  · apply PiLp.ext fun j ↦ ?_; rw [deltaVecLinearFn_apply]
    fin_cases j <;> simp [ϕW_def, h2_0 0 ω, h2_0 1 ω] <;> norm_num
  · apply PiLp.ext fun j ↦ ?_; rw [deltaVecLinearFn_apply]
    fin_cases j <;> simp [ϕW_def, h2_1 0 ω hω, h2_1 1 ω hω]

lemma sysW_qOptLinear_eval :
    let H := mimickingHParam sysW (linearGamma ϕW) ψWStar
    let qOpt := qOptLinear sysW PW H ϕW
    (∀ ω : ΩW, qOpt 0 1 (sysW.histL 0 ω) = toLp 2 ![1 / 2, 1 / 2]) ∧
    (∀ ω : ΩW, qOpt 0 2 (sysW.histL 0 ω) = toLp 2 ![1 / 2, -1 / 2]) ∧
    (∀ ω ∈ sysW.overlineAZero 1, qOpt 1 2 (sysW.histL 1 ω) = toLp 2 ![1, 1]) := by
  intro H qOpt
  have hc := sysW_homoscedastic_and_condCov
  have hinv0 : (!![(1 : ℝ), 1; 1, 2])⁻¹ = !![2, -1; -1, 1] := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j; fin_cases i <;> fin_cases j <;> norm_num
  have hinv1 : (!![(1 : ℝ)])⁻¹ = !![1] := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j; fin_cases i; fin_cases j; norm_num
  have hG0 : ∀ ω : ΩW, gammaCovMatrix sysW PW H 0 (sysW.histL 0 ω) = !![1, 1; 1, 2] := fun ω ↦ by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [gammaCovMatrix_eq_condCovH, H, hc.2.1 ω, hc.2.2.1 ω, hc.2.2.2.1 ω, hc.2.2.2.2.1 ω]
  have hG1 : ∀ ω ∈ sysW.overlineAZero 1,
      gammaCovMatrix sysW PW H 1 (sysW.histL 1 ω) = !![1] := fun ω hω ↦ by
    ext i j; fin_cases i; fin_cases j
    simp [gammaCovMatrix_eq_condCovH, H, hc.2.2.2.2.2 ω hω]
  have hd := sysW_deltaVecLinearFn_eval
  refine ⟨fun ω ↦ ?_, fun ω ↦ ?_, fun ω hω ↦ ?_⟩
  · apply PiLp.ext fun i ↦ ?_
    rw [qOptLinear_apply sysW PW H ϕW (m := 0) (k := 1) (by omega) (by omega), hG0 ω, hinv0,
      Fin.sum_univ_two]
    change !![(2 : ℝ), -1; -1, 1] 0 0 *
        deltaVecLinearFn sysW PW ϕW 0 1 (sysW.histL 0 ω) i +
      !![(2 : ℝ), -1; -1, 1] 0 1 *
        deltaVecLinearFn sysW PW ϕW 0 2 (sysW.histL 0 ω) i = _
    rw [hd.1 ω, hd.2.1 ω]
    fin_cases i <;> simp <;> norm_num
  · apply PiLp.ext fun i ↦ ?_
    rw [qOptLinear_apply sysW PW H ϕW (m := 0) (k := 2) (by omega) (by omega), hG0 ω, hinv0,
      Fin.sum_univ_two]
    change !![(2 : ℝ), -1; -1, 1] 1 0 *
        deltaVecLinearFn sysW PW ϕW 0 1 (sysW.histL 0 ω) i +
      !![(2 : ℝ), -1; -1, 1] 1 1 *
        deltaVecLinearFn sysW PW ϕW 0 2 (sysW.histL 0 ω) i = _
    rw [hd.1 ω, hd.2.1 ω]
    fin_cases i
    · simp; norm_num
    · simp
  · apply PiLp.ext fun i ↦ ?_
    rw [qOptLinear_apply sysW PW H ϕW (m := 1) (k := 2) (by omega) (by omega), hG1 ω hω, hinv1,
      Fin.sum_univ_one]
    change !![(1 : ℝ)] 0 0 * deltaVecLinearFn sysW PW ϕW 1 2 (sysW.histL 1 ω) i = _
    rw [hd.2.2 ω hω]
    fin_cases i <;> simp

lemma sysW_p_one_sub_p_eval :
    (∀ ω : ΩW, propensityCondExp sysW PW 0 ω * (1 - propensityCondExp sysW PW 0 ω) = 3 / 16) ∧
    (∀ ω ∈ sysW.overlineAZero 1,
      propensityCondExp sysW PW 1 ω * (1 - propensityCondExp sysW PW 1 ω) = 3 / 16) := by
  have hp0 := ae_iff_forall_uniformFinMeasure.mp (sysW_propensity_eq 0 (by omega))
  have hp1 := ae_iff_forall_uniformFinMeasure.mp (sysW_propensity_eq 1 (by omega))
  refine ⟨fun ω ↦ ?_, fun ω hω ↦ ?_⟩
  · rw [hp0 ω (fun j hj ↦ absurd hj (Nat.not_lt_zero j)), pModW_zero]
    split_ifs <;> norm_num
  · rw [hp1 ω hω, pModW_one]
    split_ifs <;> norm_num

lemma sysW_measure_overlineAZero :
    PW.real (sysW.overlineAZero 0) = 1 ∧ PW.real (sysW.overlineAZero 1) = 1 / 2 := by
  classical
  have huniv : sysW.overlineAZero 0 = Set.univ :=
    Set.eq_univ_of_forall fun _ _ hj ↦ absurd hj (Nat.not_lt_zero _)
  refine ⟨by rw [huniv, measureReal_def, measure_univ, ENNReal.toReal_one], ?_⟩
  have hint : ∫ _ω in sysW.overlineAZero 1, (1 : ℝ) ∂PW = PW.real (sysW.overlineAZero 1) := by
    rw [setIntegral_const, smul_eq_mul, mul_one]
  rw [← hint, PW_def, setIntegral_uniformFinMeasure]
  have hs : (∑ ω : ΩW, if ω ∈ sysW.overlineAZero 1 then (1 : ℝ) else 0) = 64 := by
    simp_rw [sysW_overlineAZero_one_iff]
    rw [sum_omegaW_app]
    simp only [Fintype.sum_bool, Fin.sum_univ_four, a0Fn_def]
    norm_num
  have hcard : (Fintype.card ΩW : ℝ) = 128 := by norm_num
  rw [hs, hcard]; norm_num

lemma sysW_estGStarDerivMatrix_qOpt :
    estGStarDerivMatrix sysW PW ϕW
        (qOptLinear sysW PW (mimickingHParam sysW (linearGamma ϕW) ψWStar) ϕW) =
      -!![21 / 64, 3 / 64; 3 / 64, 9 / 64] := by
  have hq := sysW_qOptLinear_eval
  dsimp only at hq
  have hd := sysW_deltaVecLinearFn_eval
  have hpp := sysW_p_one_sub_p_eval
  have hm := sysW_measure_overlineAZero
  ext i j
  rw [estGStarDerivMatrix_apply, Finset.sum_range_succ, Finset.sum_range_one]
  have h01 : ∫ ω in sysW.overlineAZero 0,
      qOptLinear sysW PW (mimickingHParam sysW (linearGamma ϕW) ψWStar) ϕW 0 1 (sysW.histL 0 ω) i *
        propensityCondExp sysW PW 0 ω * (1 - propensityCondExp sysW PW 0 ω) *
        deltaVecLinearFn sysW PW ϕW 0 1 (sysW.histL 0 ω) j ∂PW =
      (3 / 16 : ℝ) * ((![(1 : ℝ) / 2, 1 / 2] : Fin 2 → ℝ) i * (![(1 : ℝ), 0] : Fin 2 → ℝ) j) := by
    have hcongr : Set.EqOn (fun ω ↦ qOptLinear sysW PW (mimickingHParam sysW (linearGamma ϕW)
          ψWStar) ϕW 0 1 (sysW.histL 0 ω) i * propensityCondExp sysW PW 0 ω *
          (1 - propensityCondExp sysW PW 0 ω) * deltaVecLinearFn sysW PW ϕW 0 1 (sysW.histL 0 ω) j)
        (fun _ ↦ (3 / 16 : ℝ) * ((![1 / 2, 1 / 2] : Fin 2 → ℝ) i * (![1, 0] : Fin 2 → ℝ) j))
        (sysW.overlineAZero 0) := fun ω _ ↦ by
      dsimp only
      rw [hq.1 ω, hd.1 ω]
      change (![(1 : ℝ) / 2, 1 / 2] : Fin 2 → ℝ) i * propensityCondExp sysW PW 0 ω *
          (1 - propensityCondExp sysW PW 0 ω) * (![(1 : ℝ), 0] : Fin 2 → ℝ) j = _
      linear_combination
        ((![(1 : ℝ) / 2, 1 / 2] : Fin 2 → ℝ) i * (![(1 : ℝ), 0] : Fin 2 → ℝ) j) * hpp.1 ω
    rw [setIntegral_congr_fun (measurableSet_overlineAZero sysW 0) hcongr, setIntegral_const,
      smul_eq_mul, hm.1, one_mul]
  have h02 : ∫ ω in sysW.overlineAZero 0,
      qOptLinear sysW PW (mimickingHParam sysW (linearGamma ϕW) ψWStar) ϕW 0 2 (sysW.histL 0 ω) i *
        propensityCondExp sysW PW 0 ω * (1 - propensityCondExp sysW PW 0 ω) *
        deltaVecLinearFn sysW PW ϕW 0 2 (sysW.histL 0 ω) j ∂PW =
      (3 / 16 : ℝ) *
        ((![(1 : ℝ) / 2, -1 / 2] : Fin 2 → ℝ) i * (![(3 : ℝ) / 2, -1 / 2] : Fin 2 → ℝ) j) := by
    have hcongr : Set.EqOn (fun ω ↦ qOptLinear sysW PW (mimickingHParam sysW (linearGamma ϕW)
          ψWStar) ϕW 0 2 (sysW.histL 0 ω) i * propensityCondExp sysW PW 0 ω *
          (1 - propensityCondExp sysW PW 0 ω) * deltaVecLinearFn sysW PW ϕW 0 2 (sysW.histL 0 ω) j)
        (fun _ ↦ (3 / 16 : ℝ) *
          ((![(1 : ℝ) / 2, -1 / 2] : Fin 2 → ℝ) i * (![(3 : ℝ) / 2, -1 / 2] : Fin 2 → ℝ) j))
        (sysW.overlineAZero 0) := fun ω _ ↦ by
      dsimp only
      rw [hq.2.1 ω, hd.2.1 ω]
      change (![(1 : ℝ) / 2, -1 / 2] : Fin 2 → ℝ) i * propensityCondExp sysW PW 0 ω *
          (1 - propensityCondExp sysW PW 0 ω) * (![(3 : ℝ) / 2, -1 / 2] : Fin 2 → ℝ) j = _
      linear_combination
        ((![(1 : ℝ) / 2, -1 / 2] : Fin 2 → ℝ) i * (![(3 : ℝ) / 2, -1 / 2] : Fin 2 → ℝ) j) *
          hpp.1 ω
    rw [setIntegral_congr_fun (measurableSet_overlineAZero sysW 0) hcongr, setIntegral_const,
      smul_eq_mul, hm.1, one_mul]
  have h12 : ∫ ω in sysW.overlineAZero 1,
      qOptLinear sysW PW (mimickingHParam sysW (linearGamma ϕW) ψWStar) ϕW 1 2 (sysW.histL 1 ω) i *
        propensityCondExp sysW PW 1 ω * (1 - propensityCondExp sysW PW 1 ω) *
        deltaVecLinearFn sysW PW ϕW 1 2 (sysW.histL 1 ω) j ∂PW =
      (3 / 32 : ℝ) * ((![(1 : ℝ), 1] : Fin 2 → ℝ) i * (![(1 : ℝ), 1] : Fin 2 → ℝ) j) := by
    have hcongr : Set.EqOn (fun ω ↦ qOptLinear sysW PW (mimickingHParam sysW (linearGamma ϕW)
          ψWStar) ϕW 1 2 (sysW.histL 1 ω) i * propensityCondExp sysW PW 1 ω *
          (1 - propensityCondExp sysW PW 1 ω) * deltaVecLinearFn sysW PW ϕW 1 2 (sysW.histL 1 ω) j)
        (fun _ ↦ (3 / 16 : ℝ) * ((![1, 1] : Fin 2 → ℝ) i * (![1, 1] : Fin 2 → ℝ) j))
        (sysW.overlineAZero 1) := fun ω hω ↦ by
      dsimp only
      rw [hq.2.2 ω hω, hd.2.2 ω hω]
      change (![(1 : ℝ), 1] : Fin 2 → ℝ) i * propensityCondExp sysW PW 1 ω *
          (1 - propensityCondExp sysW PW 1 ω) * (![(1 : ℝ), 1] : Fin 2 → ℝ) j = _
      linear_combination
        ((![(1 : ℝ), 1] : Fin 2 → ℝ) i * (![(1 : ℝ), 1] : Fin 2 → ℝ) j) * hpp.2 ω hω
    rw [setIntegral_congr_fun (measurableSet_overlineAZero sysW 1) hcongr, setIntegral_const,
      smul_eq_mul, hm.2]; ring
  have hI0 : Finset.Icc (0 + 1) (1 + 1) = {1, 2} := by decide
  have hI1 : Finset.Icc (1 + 1) (1 + 1) = {2} := by decide
  rw [hI0, hI1, Finset.sum_pair (by decide), Finset.sum_singleton, h01, h02, h12]
  fin_cases i <;> fin_cases j <;> norm_num

lemma sysW_estGStarDerivMatrix_ϕW :
    estGStarDerivMatrix sysW PW ϕW ϕW = -!![27 / 32, -3 / 32; 3 / 32, 3 / 32] := by
  have hd := sysW_deltaVecLinearFn_eval
  have hpp := sysW_p_one_sub_p_eval
  have hm := sysW_measure_overlineAZero
  ext i j
  rw [estGStarDerivMatrix_apply, Finset.sum_range_succ, Finset.sum_range_one]
  have h01 : ∫ ω in sysW.overlineAZero 0,
      ϕW 0 1 (sysW.histL 0 ω) i * propensityCondExp sysW PW 0 ω *
        (1 - propensityCondExp sysW PW 0 ω) * deltaVecLinearFn sysW PW ϕW 0 1 (sysW.histL 0 ω) j
        ∂PW = (3 / 16 : ℝ) * (ϕW 0 1 (fun _ ↦ 0) i * (![(1 : ℝ), 0] : Fin 2 → ℝ) j) := by
    have hcongr : Set.EqOn (fun ω ↦ ϕW 0 1 (sysW.histL 0 ω) i * propensityCondExp sysW PW 0 ω *
          (1 - propensityCondExp sysW PW 0 ω) * deltaVecLinearFn sysW PW ϕW 0 1 (sysW.histL 0 ω) j)
        (fun _ ↦ (3 / 16 : ℝ) * (ϕW 0 1 (fun _ ↦ 0) i * (![(1 : ℝ), 0] : Fin 2 → ℝ) j))
        (sysW.overlineAZero 0) := fun ω _ ↦ by
      dsimp only
      rw [hd.1 ω]
      have hϕ : ϕW 0 1 (sysW.histL 0 ω) = ϕW 0 1 (fun _ ↦ 0) := rfl
      rw [hϕ]
      change ϕW 0 1 (fun _ ↦ 0) i * propensityCondExp sysW PW 0 ω *
          (1 - propensityCondExp sysW PW 0 ω) * (![(1 : ℝ), 0] : Fin 2 → ℝ) j = _
      linear_combination (ϕW 0 1 (fun _ ↦ 0) i * (![(1 : ℝ), 0] : Fin 2 → ℝ) j) * hpp.1 ω
    rw [setIntegral_congr_fun (measurableSet_overlineAZero sysW 0) hcongr, setIntegral_const,
      smul_eq_mul, hm.1, one_mul]
  have h02 : ∫ ω in sysW.overlineAZero 0,
      ϕW 0 2 (sysW.histL 0 ω) i * propensityCondExp sysW PW 0 ω *
        (1 - propensityCondExp sysW PW 0 ω) * deltaVecLinearFn sysW PW ϕW 0 2 (sysW.histL 0 ω) j
        ∂PW =
      (3 / 16 : ℝ) * (ϕW 0 2 (fun _ ↦ 0) i * (![(3 : ℝ) / 2, -1 / 2] : Fin 2 → ℝ) j) := by
    have hcongr : Set.EqOn (fun ω ↦ ϕW 0 2 (sysW.histL 0 ω) i * propensityCondExp sysW PW 0 ω *
          (1 - propensityCondExp sysW PW 0 ω) * deltaVecLinearFn sysW PW ϕW 0 2 (sysW.histL 0 ω) j)
        (fun _ ↦
          (3 / 16 : ℝ) * (ϕW 0 2 (fun _ ↦ 0) i * (![(3 : ℝ) / 2, -1 / 2] : Fin 2 → ℝ) j))
        (sysW.overlineAZero 0) := fun ω _ ↦ by
      dsimp only
      rw [hd.2.1 ω]
      have hϕ : ϕW 0 2 (sysW.histL 0 ω) = ϕW 0 2 (fun _ ↦ 0) := rfl
      rw [hϕ]
      change ϕW 0 2 (fun _ ↦ 0) i * propensityCondExp sysW PW 0 ω *
          (1 - propensityCondExp sysW PW 0 ω) * (![(3 : ℝ) / 2, -1 / 2] : Fin 2 → ℝ) j = _
      linear_combination
        (ϕW 0 2 (fun _ ↦ 0) i * (![(3 : ℝ) / 2, -1 / 2] : Fin 2 → ℝ) j) * hpp.1 ω
    rw [setIntegral_congr_fun (measurableSet_overlineAZero sysW 0) hcongr, setIntegral_const,
      smul_eq_mul, hm.1, one_mul]
  have h12 : ∫ ω in sysW.overlineAZero 1,
      ϕW 1 2 (sysW.histL 1 ω) i * propensityCondExp sysW PW 1 ω *
        (1 - propensityCondExp sysW PW 1 ω) * deltaVecLinearFn sysW PW ϕW 1 2 (sysW.histL 1 ω) j
        ∂PW = (3 / 32 : ℝ) * (ϕW 1 2 (fun _ ↦ 0) i * (![(1 : ℝ), 1] : Fin 2 → ℝ) j) := by
    have hcongr : Set.EqOn (fun ω ↦ ϕW 1 2 (sysW.histL 1 ω) i * propensityCondExp sysW PW 1 ω *
          (1 - propensityCondExp sysW PW 1 ω) * deltaVecLinearFn sysW PW ϕW 1 2 (sysW.histL 1 ω) j)
        (fun _ ↦ (3 / 16 : ℝ) * (ϕW 1 2 (fun _ ↦ 0) i * (![(1 : ℝ), 1] : Fin 2 → ℝ) j))
        (sysW.overlineAZero 1) := fun ω hω ↦ by
      dsimp only
      rw [hd.2.2 ω hω]
      have hϕ : ϕW 1 2 (sysW.histL 1 ω) = ϕW 1 2 (fun _ ↦ 0) := rfl
      rw [hϕ]
      change ϕW 1 2 (fun _ ↦ 0) i * propensityCondExp sysW PW 1 ω *
          (1 - propensityCondExp sysW PW 1 ω) * (![(1 : ℝ), 1] : Fin 2 → ℝ) j = _
      linear_combination (ϕW 1 2 (fun _ ↦ 0) i * (![(1 : ℝ), 1] : Fin 2 → ℝ) j) * hpp.2 ω hω
    rw [setIntegral_congr_fun (measurableSet_overlineAZero sysW 1) hcongr, setIntegral_const,
      smul_eq_mul, hm.2]; ring
  have hI0 : Finset.Icc (0 + 1) (1 + 1) = {1, 2} := by decide
  have hI1 : Finset.Icc (1 + 1) (1 + 1) = {2} := by decide
  rw [hI0, hI1, Finset.sum_pair (by decide), Finset.sum_singleton, h01, h02, h12]
  fin_cases i <;> fin_cases j <;> simp [ϕW_def] <;> norm_num

lemma sysW_qoptHH2_witness :
    let H := mimickingHParam sysW (linearGamma ϕW) ψWStar
    let qOpt := qOptLinear sysW PW H ϕW
    let Gϕ := estFnGStar sysW PW (linearGamma ϕW) pModW ϕW ψWStar
    let Gopt := estFnGStar sysW PW (linearGamma ϕW) pModW qOpt ψWStar
    estGStarCrossMatrix sysW PW (linearGamma ϕW) pModW ϕW (fun m k hl ↦ -qOpt m k hl) ψWStar =
        estGStarDerivMatrix sysW PW ϕW ϕW ∧
      sandwichVar (estGStarDerivMatrix sysW PW ϕW qOpt) (estFnCovMatrix PW Gopt) =
        (estFnCovMatrix PW Gopt)⁻¹ ∧
      (sandwichVar (estGStarDerivMatrix sysW PW ϕW ϕW) (estFnCovMatrix PW Gϕ) -
        sandwichVar (estGStarDerivMatrix sysW PW ϕW qOpt)
          (estFnCovMatrix PW Gopt)).PosSemidef := by
  intro H qOpt Gϕ Gopt
  have hϕ_m : ∀ m ≤ 1, ∀ k, Measurable (ϕW m k) := fun _ _ _ ↦ measurable_const
  have hϕ_b : ∀ m ≤ 1, ∀ k, m < k → k ≤ 2 →
      ∃ C : ℝ, ∀ᵐ ω ∂(PW.restrict (sysW.overlineAZero m)), ‖ϕW m k (sysW.histL m ω)‖ ≤ C :=
    fun m _ k _ _ ↦ ⟨‖ϕW m k (fun _ ↦ 0)‖, Eventually.of_forall fun _ ↦ le_rfl⟩
  have hDq : IsUnit (estGStarDerivMatrix sysW PW ϕW ϕW).det := by
    rw [sysW_estGStarDerivMatrix_ϕW, Matrix.det_neg, Fintype.card_fin, Matrix.det_fin_two_of]
    exact isUnit_iff_ne_zero.mpr (by norm_num)
  have hDopt : IsUnit (estGStarDerivMatrix sysW PW ϕW qOpt).det := by
    rw [sysW_estGStarDerivMatrix_qOpt, Matrix.det_neg, Fintype.card_fin, Matrix.det_fin_two_of]
    exact isUnit_iff_ne_zero.mpr (by norm_num)
  refine ⟨qoptHH2_optimality_eq sysW sysW_consistent sysW_nuc sysW_correctSNMM
      sysW_correctPropensity sysW_homoscedastic_and_condCov.1 hϕ_m hϕ_b
      (fun m hm k _ _ ↦ hϕ_m m hm k) hϕ_b
      sysW_propensity_lt_one sysW_gammaCovMatrix_posDef (fun _ _ ↦ Integrable.of_finite)
      (fun _ _ _ _ ↦ Integrable.of_finite) (fun _ _ ↦ MemLp.of_discrete),
    qoptHH2_sandwichVar_le sysW sysW_consistent sysW_nuc sysW_correctSNMM
      sysW_correctPropensity sysW_homoscedastic_and_condCov.1 hϕ_m hϕ_b
      (fun m hm k _ _ ↦ hϕ_m m hm k) hϕ_b
      sysW_propensity_lt_one sysW_gammaCovMatrix_posDef (fun _ _ ↦ Integrable.of_finite)
      (fun _ _ _ _ ↦ Integrable.of_finite) (fun _ _ ↦ MemLp.of_discrete) hDq hDopt⟩

/-- Global coarse-SNMM model specification implies restricted-window specification
`HasRestrictedWindow` on any window `[max (m + 1) rMin, min (m + rMax) (K + 1)]`. -/
theorem isCorrectSNMMModel_hasRestrictedWindow {K p rMin rMax : ℕ} {Ω Cov : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Cov] {sys : CoarseSNMMProcess K Ω Cov}
    {P : Measure Ω} {γ : EuclideanSpace ℝ (Fin p) → ∀ m : ℕ, ℕ → (Fin (m + 1) → Cov) → ℝ}
    {ψStar : EuclideanSpace ℝ (Fin p)} (hmod : IsCorrectSNMMModel sys P γ ψStar) :
    HasRestrictedWindow sys P rMin rMax γ ψStar := by
  intro m hm k hk
  have hk_icc := Finset.mem_Icc.mp hk
  exact hmod m hm k ((le_max_left (m + 1) rMin).trans hk_icc.1)
    (hk_icc.2.trans (min_le_right _ _))

/-- Global no-unmeasured-confounding implies restricted-window no-unmeasured-confounding
`IsRestrictedWindowNoUnmeasuredConfounding` on any window `[max (m + 1) rMin, min (m + rMax) (K +
  1)]`. -/
theorem isNoUnmeasuredConfounding_isRestrictedWindowNoUnmeasuredConfounding {K rMin rMax : ℕ}
    {Ω Cov : Type*} [MeasurableSpace Ω] [MeasurableSpace Cov] [StandardBorelSpace Ω]
    {sys : CoarseSNMMProcess K Ω Cov} {P : Measure Ω} [IsFiniteMeasure P]
    (hnuc : IsNoUnmeasuredConfounding sys P) :
    IsRestrictedWindowNoUnmeasuredConfounding sys P rMin rMax := by
  intro m hm k hk
  have hk_icc := Finset.mem_Icc.mp hk
  exact hnuc m hm k ((le_max_left (m + 1) rMin).trans hk_icc.1)
    (hk_icc.2.trans (min_le_right _ _))

/-- Concrete witness on `sysW` instantiating `HasRestrictedWindow`,
`IsRestrictedWindowNoUnmeasuredConfounding`, and Section 9 restricted-window unbiasedness
`integral_estFnGWindow_eq_zero`. -/
lemma sysW_restrictedWindow_witness :
    HasRestrictedWindow sysW PW 1 2 (linearGamma ϕW) ψWStar ∧
    IsRestrictedWindowNoUnmeasuredConfounding sysW PW 1 2 ∧
    ∫ ω, estFnGWindow sysW 1 2 (linearGamma ϕW) pModW ϕW ψWStar ω ∂PW = 0 := by
  have hmod_win : HasRestrictedWindow sysW PW 1 2 (linearGamma ϕW) ψWStar :=
    isCorrectSNMMModel_hasRestrictedWindow sysW_correctSNMM
  have hnuc_win : IsRestrictedWindowNoUnmeasuredConfounding sysW PW 1 2 :=
    isNoUnmeasuredConfounding_isRestrictedWindowNoUnmeasuredConfounding sysW_nuc
  have hγ_m : ∀ m ≤ 1, ∀ k, Measurable (linearGamma ϕW ψWStar m k) :=
    measurable_linearGamma (fun _ _ _ ↦ measurable_const) ψWStar
  have hp_m : ∀ m ≤ 1, Measurable (pModW m) := by
    intro m hm
    interval_cases m
    · exact measurable_const.ite
        (measurableSet_lt measurable_const (measurable_pi_apply (0 : Fin 1))) measurable_const
    · exact measurable_const.ite
        (measurableSet_lt measurable_const (measurable_pi_apply (1 : Fin 2))) measurable_const
  refine ⟨hmod_win, hnuc_win, integral_estFnGWindow_eq_zero sysW sysW_consistent hnuc_win
    hmod_win sysW_correctPropensity hγ_m hp_m (fun _ _ _ _ ↦ measurable_const)
    (fun m _ k _ ↦ ⟨‖ϕW m k (fun _ ↦ 0)‖, fun _ ↦ le_rfl⟩)
    (fun _ _ ↦ Integrable.of_finite) (fun _ _ _ _ ↦ Integrable.of_finite)
    (fun _ _ ↦ Integrable.of_finite)⟩

end LogisticAndOptimalWitness

end Papers.arxiv_2106_12677

end
