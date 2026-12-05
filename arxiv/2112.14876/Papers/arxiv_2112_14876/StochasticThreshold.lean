module

public import Papers.arxiv_2112_14876.UniformBasinExtinction

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Stochastic SIRS Extinction and Persistence Threshold Theorems

This module proves the almost-sure exponential extinction theorem (`Theorem 6`, `\label{Exit-thr}`)
and the almost-sure persistence-in-time-average theorem (`Theorem 7`, `\label{persis-thr}`) for
the Lévy-jump-perturbed COVID-19 SIRS model (`arXiv:2112.14876`, Section 4):

1. **Almost-sure exponential extinction (`Theorem 6`, `\label{Exit-thr}`)**:
   `ae_tendsto_infected_zero_of_stochRepro_lt_one`,
   `ae_tendsto_log_infected_div_of_stochRepro_lt_one`, and
   `ae_eventually_log_infected_div_le_of_stochRepro_lt_one`.
2. **Almost-sure persistence in time average (`Theorem 7`, `\label{persis-thr}`)**: `timeAvg`,
   `timeAvg_def`, `IsSimpleJumpMeasure.population_balance_timeAvg`, and
   `ae_liminf_timeAvg_of_one_lt_stochRepro`.
-/

@[expose] public section

noncomputable section

open Asymptotics Filter MeasureTheory ProbabilityTheory Set Topology
open TauCeti TauCeti.Probability
open scoped ENNReal NNReal

namespace Papers.arxiv_2112_14876

/-! ### 1. Repaired Theorem 6 (`\label{Exit-thr}`): Almost-Sure Exponential Extinction -/

section Extinction

/-- **Repaired Theorem 6 — Almost-Sure Extinction (`\label{Exit-thr}`)**: when the corrected
stochastic reproduction number satisfies `stochRepro p ν ε < 1`, for every positive initial state
`x₀ ∈ posOrthant3` under `HasJumpPositivityBound`, the infectious compartment
`I_t = sirJumpSol p ν ε (Prm ω) x₀ t 1` converges to `0` as `t → ∞` almost surely. -/
theorem ae_tendsto_infected_zero_of_stochRepro_lt_one {Z : Type*} [MeasurableSpace Z]
    [StandardBorelSpace Z] {p : SIRParams} (hp : p.IsPos) {ν : Measure Z} [IsFiniteMeasure ν]
    {ε : Z → ℝ} {x₀ : Fin 3 → ℝ} (hx₀ : x₀ ∈ posOrthant3)
    (hbound : HasJumpPositivityBound ε (max (totalPop x₀) (p.θ / p.η)))
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Prm : Ω → Measure (ℝ≥0 × Z)}
    (hPrm : IsPoissonRandomMeasure P Prm (nnvolume.prod ν))
    (hpsi : stochRepro p ν ε < 1) :
    ∀ᵐ ω ∂P, Tendsto (fun t : ℝ ↦ sirJumpSol p ν ε (Prm ω) x₀ t 1) atTop (𝓝 0) :=
  ae_tendsto_infected_zero_of_stochRepro_lt_one_uncond hp hx₀ hbound hPrm hpsi

/-- **Exact Asymptotic Exponential Extinction Rate (`Theorem 6`, `\label{Exit-thr}`)**: when
`stochRepro p ν ε < 1`, for every initial state `x₀ ∈ posOrthant3` under `HasJumpPositivityBound`,
`Real.log (sirJumpSol p ν ε (Prm ω) x₀ t 1) / t` converges almost surely to the strictly negative
Lyapunov exponent `r₀ = (p.η + p.γ) * (stochRepro p ν ε - 1) < 0`. -/
theorem ae_tendsto_log_infected_div_of_stochRepro_lt_one {Z : Type*} [MeasurableSpace Z]
    [StandardBorelSpace Z] {p : SIRParams} (hp : p.IsPos) {ν : Measure Z} [IsFiniteMeasure ν]
    {ε : Z → ℝ} {x₀ : Fin 3 → ℝ} (hx₀ : x₀ ∈ posOrthant3)
    (hbound : HasJumpPositivityBound ε (max (totalPop x₀) (p.θ / p.η)))
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Prm : Ω → Measure (ℝ≥0 × Z)}
    (hPrm : IsPoissonRandomMeasure P Prm (nnvolume.prod ν))
    (hpsi : stochRepro p ν ε < 1) :
    let r₀ := (p.η + p.γ) * (stochRepro p ν ε - 1)
    r₀ < 0 ∧
      ∀ᵐ ω ∂P, Tendsto (fun t : ℝ ↦ Real.log (sirJumpSol p ν ε (Prm ω) x₀ t 1) / t)
        atTop (𝓝 r₀) := by
  intro r₀
  have hηγ : 0 < p.η + p.γ := add_pos hp.η_pos hp.γ_pos
  refine ⟨mul_neg_of_pos_of_neg hηγ (sub_neg.mpr hpsi), ?_⟩
  filter_upwards [ae_tendsto_infected_zero_of_stochRepro_lt_one hp hx₀ hbound hPrm hpsi,
    tendsto_log_infected_div_of_tendsto_zero hp hx₀ hbound hPrm] with ω hzero hlog
  exact hlog hzero

/-- **Repaired Theorem 6 — Exponential Extinction Upper Bound (`\label{Exit-thr}`)**: when
`stochRepro p ν ε < 1`, for every initial state `x₀ ∈ posOrthant3` under `HasJumpPositivityBound`,
the infectious compartment `I_t = sirJumpSol p ν ε (Prm ω) x₀ t 1` satisfies
`log (I_t) / t ≤ c` eventually as `t → ∞` almost surely for every
`c > (p.η + p.γ) * (stochRepro p ν ε - 1) < 0`. -/
theorem ae_eventually_log_infected_div_le_of_stochRepro_lt_one {Z : Type*} [MeasurableSpace Z]
    [StandardBorelSpace Z] {p : SIRParams} (hp : p.IsPos) {ν : Measure Z} [IsFiniteMeasure ν]
    {ε : Z → ℝ} {x₀ : Fin 3 → ℝ} (hx₀ : x₀ ∈ posOrthant3)
    (hbound : HasJumpPositivityBound ε (max (totalPop x₀) (p.θ / p.η)))
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Prm : Ω → Measure (ℝ≥0 × Z)}
    (hPrm : IsPoissonRandomMeasure P Prm (nnvolume.prod ν))
    (hpsi : stochRepro p ν ε < 1) :
    let r₀ := (p.η + p.γ) * (stochRepro p ν ε - 1)
    r₀ < 0 ∧
      ∀ᵐ ω ∂P, ∀ c > r₀, ∀ᶠ t : ℝ in atTop,
        Real.log (sirJumpSol p ν ε (Prm ω) x₀ t 1) / t ≤ c := by
  obtain ⟨hr₀, hae⟩ := ae_tendsto_log_infected_div_of_stochRepro_lt_one hp hx₀ hbound hPrm hpsi
  refine ⟨hr₀, ?_⟩
  filter_upwards [hae] with ω hlim c hc
  exact hlim.eventually (Iic_mem_nhds hc)

end Extinction

/-! ### 2. Repaired Theorem 7 (`\label{persis-thr}`): Almost-Sure Persistence in Time Average -/

section Persistence

/-- Cumulative time average `⟨f⟩_t = (1 / t) ∫_0^t f(s) ds`. -/
def timeAvg (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  (∫ s in (0 : ℝ)..t, f s) / t

/-- Defining equation for `timeAvg`. -/
theorem timeAvg_def (f : ℝ → ℝ) (t : ℝ) :
    timeAvg f t = (∫ s in (0 : ℝ)..t, f s) / t := rfl

/-- Exact population-balance identities (`\label{S-1}`–`\label{S-2}` and `\label{R-1}`) relating
the time averages of `S_t`, `I_t`, and `R_t` along `sirJumpSol p ν ε μ x₀`. -/
theorem IsSimpleJumpMeasure.population_balance_timeAvg {Z : Type*} [MeasurableSpace Z]
    [StandardBorelSpace Z] {p : SIRParams} (hp : p.IsPos) {ν : Measure Z} [IsFiniteMeasure ν]
    {ε : Z → ℝ} {x₀ : Fin 3 → ℝ} (hx₀ : x₀ ∈ nonnegOrthant3)
    (hbound : HasJumpPositivityBound ε (max (totalPop x₀) (p.θ / p.η)))
    {μ : Measure (ℝ≥0 × Z)} (hμ : IsSimpleJumpMeasure μ) {t : ℝ} (ht : 0 < t) :
    let X := sirJumpSol p ν ε μ x₀
    ((X t 0 - x₀ 0) / t + (X t 1 - x₀ 1) / t +
        (p.ρ / (p.η + p.ρ)) * ((X t 2 - x₀ 2) / t) =
      p.θ - p.η * timeAvg (fun s ↦ X s 0) t -
        (p.η * (p.η + p.γ + p.ρ) / (p.η + p.ρ)) * timeAvg (fun s ↦ X s 1) t) ∧
    ((X t 2 - x₀ 2) / t =
      p.γ * timeAvg (fun s ↦ X s 1) t - (p.η + p.ρ) * timeAvg (fun s ↦ X s 2) t) := by
  intro X
  have hη := hp.η_pos; have hγ := hp.γ_pos; have hρ := hp.ρ_pos
  have hηρ : p.η + p.ρ ≠ 0 := by linarith
  have hsol := hμ.isJumpSIRSIntegralSol_sirJumpSol hp.isNonneg ν hx₀ hbound
  obtain ⟨_, _, _, _, _, hX_eq⟩ := hsol
  obtain ⟨hc0, hc1, hc2⟩ := hX_eq t ht.le
  have hint_c (i : Fin 3) : IntervalIntegrable (fun s ↦ sirField p (X s) i) volume 0 t := by
    have hc_f : ContinuousOn (fun y : Fin 3 → ℝ ↦ sirField p y i) nonnegOrthant3 := by
      fin_cases i
      · exact ((((continuousOn_const.sub
            ((continuousOn_const.mul (continuous_apply 0).continuousOn).mul
              (continuous_apply 1).continuousOn)).sub
          (continuousOn_const.mul (continuous_apply 0).continuousOn)).add
          (continuousOn_const.mul (continuous_apply 2).continuousOn)))
      · exact ((continuousOn_const.mul (continuous_apply 0).continuousOn).mul
          (continuous_apply 1).continuousOn).sub
          (continuousOn_const.mul (continuous_apply 1).continuousOn)
      · exact (continuousOn_const.mul (continuous_apply 1).continuousOn).sub
          (continuousOn_const.mul (continuous_apply 2).continuousOn)
    exact intervalIntegrable_piecewise_sirJumpSol hp.isNonneg hx₀ hbound hμ hc_f ht.le
  have hint_S : IntervalIntegrable (fun s ↦ X s 0) volume 0 t :=
    intervalIntegrable_piecewise_sirJumpSol hp.isNonneg hx₀ hbound hμ
      (continuous_apply 0).continuousOn ht.le
  have hint_I : IntervalIntegrable (fun s ↦ X s 1) volume 0 t :=
    intervalIntegrable_piecewise_sirJumpSol hp.isNonneg hx₀ hbound hμ
      (continuous_apply 1).continuousOn ht.le
  have hint_R : IntervalIntegrable (fun s ↦ X s 2) volume 0 t :=
    intervalIntegrable_piecewise_sirJumpSol hp.isNonneg hx₀ hbound hμ
      (continuous_apply 2).continuousOn ht.le
  have hsum_01 : (X t 0 - x₀ 0) + (X t 1 - x₀ 1) =
      ∫ s in (0 : ℝ)..t, (p.θ - p.η * X s 0 - (p.η + p.γ) * X s 1 + p.ρ * X s 2) := by
    have hadd := intervalIntegral.integral_add (hint_c 0) (hint_c 1)
    have hcongr : ∫ s in (0 : ℝ)..t, (sirField p (X s) 0 + sirField p (X s) 1) =
        ∫ s in (0 : ℝ)..t, (p.θ - p.η * X s 0 - (p.η + p.γ) * X s 1 + p.ρ * X s 2) :=
      intervalIntegral.integral_congr fun s _ ↦ by simp only [sirField_zero, sirField_one]; ring
    linarith
  have hR_eq : X t 2 - x₀ 2 =
      p.γ * (∫ s in (0 : ℝ)..t, X s 1) - (p.η + p.ρ) * (∫ s in (0 : ℝ)..t, X s 2) := by
    have hcongr : ∫ s in (0 : ℝ)..t, sirField p (X s) 2 =
        p.γ * (∫ s in (0 : ℝ)..t, X s 1) - (p.η + p.ρ) * (∫ s in (0 : ℝ)..t, X s 2) := by
      have h1 : (fun s ↦ sirField p (X s) 2) = fun s ↦ p.γ * X s 1 - (p.η + p.ρ) * X s 2 := by
        funext s; simp [sirField_two]
      rw [h1, intervalIntegral.integral_sub (hint_I.const_mul _) (hint_R.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    linarith
  have htot_eq : (X t 0 - x₀ 0) + (X t 1 - x₀ 1) + (p.ρ / (p.η + p.ρ)) * (X t 2 - x₀ 2) =
      p.θ * t - p.η * (∫ s in (0 : ℝ)..t, X s 0) -
        (p.η * (p.η + p.γ + p.ρ) / (p.η + p.ρ)) * (∫ s in (0 : ℝ)..t, X s 1) := by
    have hcongr : ∫ s in (0 : ℝ)..t, (p.θ - p.η * X s 0 - (p.η + p.γ) * X s 1 + p.ρ * X s 2) =
        p.θ * t - p.η * (∫ s in (0 : ℝ)..t, X s 0) -
          (p.η + p.γ) * (∫ s in (0 : ℝ)..t, X s 1) + p.ρ * (∫ s in (0 : ℝ)..t, X s 2) := by
      have h1 := intervalIntegral.integral_add
        ((intervalIntegrable_const (c := p.θ)).sub (hint_S.const_mul p.η) |>.sub
          (hint_I.const_mul (p.η + p.γ)))
        (hint_R.const_mul p.ρ)
      have h2 := intervalIntegral.integral_sub
        ((intervalIntegrable_const (c := p.θ)).sub (hint_S.const_mul p.η))
        (hint_I.const_mul (p.η + p.γ))
      have h3 := intervalIntegral.integral_sub
        (intervalIntegrable_const (c := p.θ)) (hint_S.const_mul p.η)
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm t p.θ,
        intervalIntegral.integral_const_mul] at h3
      rw [intervalIntegral.integral_const_mul] at h2
      rw [intervalIntegral.integral_const_mul] at h1
      linarith
    rw [hsum_01, hcongr, hR_eq]
    field_simp [hηρ]
    ring
  refine ⟨?_, ?_⟩
  · simp only [timeAvg_def]
    have hdiv := congrArg (fun z ↦ z / t) htot_eq
    field_simp [ht.ne'] at hdiv ⊢
    linarith
  · simp only [timeAvg_def]
    have hdiv := congrArg (fun z ↦ z / t) hR_eq
    field_simp [ht.ne'] at hdiv ⊢
    linarith

/-- **Repaired Theorem 7 (Persistence in Time Average, `\label{persis-thr}`)**: when
`1 < stochRepro p ν ε`, for every initial state `x₀ ∈ posOrthant3`, the time averages of `S_t`,
`I_t`, and `R_t` along `sirJumpSol p ν ε (Prm ω) x₀` satisfy the strictly positive asymptotic
lower bounds `stochPersistSLower p > 0`, `stochEndemicI p ν ε > 0`, and `stochEndemicR p ν ε > 0`
almost surely. -/
theorem ae_liminf_timeAvg_of_one_lt_stochRepro {Z : Type*} [MeasurableSpace Z]
    [StandardBorelSpace Z] {p : SIRParams} (hp : p.IsPos) {ν : Measure Z} [IsFiniteMeasure ν]
    {ε : Z → ℝ} {x₀ : Fin 3 → ℝ} (hx₀ : x₀ ∈ posOrthant3)
    (hbound : HasJumpPositivityBound ε (max (totalPop x₀) (p.θ / p.η)))
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Prm : Ω → Measure (ℝ≥0 × Z)}
    (hPrm : IsPoissonRandomMeasure P Prm (nnvolume.prod ν))
    (hpsi : 1 < stochRepro p ν ε) :
    0 < stochPersistSLower p ∧ 0 < stochEndemicI p ν ε ∧ 0 < stochEndemicR p ν ε ∧
      ∀ᵐ ω ∂P,
        stochPersistSLower p ≤
          Filter.liminf (fun t : ℝ ↦ timeAvg (fun s ↦ sirJumpSol p ν ε (Prm ω) x₀ s 0) t) atTop ∧
        stochEndemicI p ν ε ≤
          Filter.liminf (fun t : ℝ ↦ timeAvg (fun s ↦ sirJumpSol p ν ε (Prm ω) x₀ s 1) t) atTop ∧
        stochEndemicR p ν ε ≤
          Filter.liminf (fun t : ℝ ↦
            timeAvg (fun s ↦ sirJumpSol p ν ε (Prm ω) x₀ s 2) t) atTop := by
  have hθ := hp.θ_pos; have hξ := hp.ξ_pos; have hη := hp.η_pos
  have hγ := hp.γ_pos; have hρ := hp.ρ_pos
  have hS_pos : 0 < stochPersistSLower p := by
    rw [stochPersistSLower_def]; positivity
  have hI_pos : 0 < stochEndemicI p ν ε := by
    rw [stochEndemicI_def]
    exact mul_pos (div_pos (by positivity) (by positivity)) (sub_pos.mpr hpsi)
  have hR_pos : 0 < stochEndemicR p ν ε := by
    rw [stochEndemicR_def]
    exact mul_pos (div_pos (by positivity) (by positivity)) (sub_pos.mpr hpsi)
  refine ⟨hS_pos, hI_pos, hR_pos, ?_⟩
  let M := max (totalPop x₀) (p.θ / p.η)
  have hx₀_nn := posOrthant3_subset_nonnegOrthant3 hx₀
  have hM_pos : 0 < M := lt_of_lt_of_le (div_pos hθ hη) (le_max_right _ _)
  have hsimp_ae := IsPoissonRandomMeasure.ae_isSimpleJumpMeasure hPrm
  have hslln_log := ae_tendsto_logJumpCompensated_div_zero hp.isNonneg hx₀_nn hbound hPrm
  have hslln_lin := ae_tendsto_linearJumpCompensated_div_zero hp.isNonneg hx₀_nn hbound hPrm
  have hdrift_cont := jumpLogDrift_continuousOn (ν := ν) hbound
  have hdrift_anti := jumpLogDrift_antitoneOn (ν := ν) hbound
  filter_upwards [hsimp_ae, hslln_log, hslln_lin] with ω hω hlog_slln hlin_slln
  let X := sirJumpSol p ν ε (Prm ω) x₀
  let SProc : Measure (ℝ≥0 × Z) → ℝ → ℝ := fun μ' s ↦ sirJumpSol p ν ε μ' x₀ s 0
  let SIProc : Measure (ℝ≥0 × Z) → ℝ → ℝ :=
    fun μ' s ↦ sirJumpSol p ν ε μ' x₀ s 0 * sirJumpSol p ν ε μ' x₀ s 1
  have htimeAvg_bd : ∀ i : Fin 3, ∀ t > (0 : ℝ), 0 ≤ timeAvg (fun s ↦ X s i) t ∧
      timeAvg (fun s ↦ X s i) t ≤ M := by
    intro i t ht
    have hint_i : IntervalIntegrable (fun s ↦ X s i) volume 0 t :=
      intervalIntegrable_piecewise_sirJumpSol hp.isNonneg hx₀_nn hbound hω
        (continuous_apply i).continuousOn ht.le
    rw [timeAvg_def]
    refine ⟨div_nonneg (intervalIntegral.integral_nonneg ht.le fun s hs ↦
        (hω.sirJumpSol_mem_nonnegOrthant3 hp.isNonneg ν hx₀_nn hbound hs.1).1 i) ht.le, ?_⟩
    have hle := intervalIntegral.integral_mono_on ht.le hint_i intervalIntegrable_const
      fun s hs ↦ by
        have hXs := hω.sirJumpSol_mem_nonnegOrthant3 hp.isNonneg ν hx₀_nn hbound hs.1
        exact (coord_le_totalPop_of_mem_nonnegOrthant3 hXs.1 i).trans hXs.2
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm] at hle
    rw [div_le_iff₀ ht]
    linarith
  have hN_tend : Tendsto (fun s : ℝ ↦ totalPop (X s)) atTop (𝓝 (p.θ / p.η)) := by
    have hexp : Tendsto (fun s : ℝ ↦ Real.exp (-p.η * s)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hη))
    have hlin : Tendsto (fun s : ℝ ↦ p.θ / p.η + (totalPop x₀ - p.θ / p.η) * Real.exp (-p.η * s))
        atTop (𝓝 (p.θ / p.η + (totalPop x₀ - p.θ / p.η) * 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.mul hexp)
    rw [mul_zero, add_zero] at hlin
    refine hlin.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun s hs ↦ ?_)
    exact (hω.totalPop_sirJumpSol_eq hp.isNonneg ν hx₀_nn hbound hs).symm
  have hcomp_tend : ∀ i : Fin 3, Tendsto (fun t : ℝ ↦ (X t i - x₀ i) / t) atTop (𝓝 0) := by
    intro i
    have h1 : Tendsto (fun t : ℝ ↦ M * t⁻¹) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (tendsto_const_nhds (x := M)).mul (tendsto_inv_atTop_zero (𝕜 := ℝ))
    have h0 : Tendsto (fun t : ℝ ↦ -(M * t⁻¹)) atTop (𝓝 0) := by
      simpa only [neg_zero] using h1.neg
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h0 h1 ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      have hXt := hω.sirJumpSol_mem_nonnegOrthant3 hp.isNonneg ν hx₀_nn hbound ht.le
      have hx0_le : x₀ i ≤ M := (coord_le_totalPop_of_mem_nonnegOrthant3 hx₀_nn i).trans
        (le_max_left _ _)
      rw [← div_eq_mul_inv, ← neg_div, div_le_div_iff_of_pos_right ht]
      linarith [hXt.1 i]
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      have hXt := hω.sirJumpSol_mem_nonnegOrthant3 hp.isNonneg ν hx₀_nn hbound ht.le
      have hXt_le : X t i ≤ M := (coord_le_totalPop_of_mem_nonnegOrthant3 hXt.1 i).trans hXt.2
      rw [← div_eq_mul_inv, div_le_div_iff_of_pos_right ht]
      linarith [hx₀_nn i]
  have hS_liminf : stochPersistSLower p ≤
      Filter.liminf (fun t : ℝ ↦ timeAvg (fun s ↦ X s 0) t) atTop := by
    refine (Filter.le_liminf_iff
      (Filter.IsBoundedUnder.isCoboundedUnder_ge
        (u := fun t : ℝ ↦ timeAvg (fun s ↦ X s 0) t)
        ⟨M, (eventually_gt_atTop (0 : ℝ)).mono fun t ht ↦ (htimeAvg_bd 0 t ht).2⟩)
      ⟨0, (eventually_gt_atTop (0 : ℝ)).mono fun t ht ↦ (htimeAvg_bd 0 t ht).1⟩).mpr
      fun b hb ↦ ?_
    have hgap : 0 < stochPersistSLower p - b := sub_pos.mpr hb
    have hcont_f : ContinuousAt (fun δ : ℝ ↦ p.θ / (p.η + p.ξ * (p.θ / p.η + δ))) 0 := by
      have hden : p.η + p.ξ * (p.θ / p.η + 0) ≠ 0 := by positivity
      exact ContinuousAt.div continuousAt_const
        (continuousAt_const.add (continuousAt_const.mul (continuousAt_const.add continuousAt_id)))
        hden
    have heq0 : p.θ / (p.η + p.ξ * (p.θ / p.η + 0)) = stochPersistSLower p := by
      simp [stochPersistSLower_def, mul_div_assoc]
    obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.continuousAt_iff.mp hcont_f
      ((stochPersistSLower p - b) / 2) (half_pos hgap)
    let δ := δ₀ / 2
    have hδ_pos : 0 < δ := half_pos hδ₀_pos
    have hδ_val : stochPersistSLower p - (stochPersistSLower p - b) / 2 <
        p.θ / (p.η + p.ξ * (p.θ / p.η + δ)) := by
      have h1 := hδ₀ (by
        rw [Real.dist_eq, sub_zero, abs_of_pos hδ_pos]
        dsimp only [δ]
        linarith : dist δ 0 < δ₀)
      rw [heq0, Real.dist_eq, abs_lt] at h1
      linarith [h1.1]
    obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp (hN_tend.eventually
      (Iic_mem_nhds (by linarith : p.θ / p.η < p.θ / p.η + δ)))
    let T := max T₁ 1
    have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    let k_rate := p.η + p.ξ * (p.θ / p.η + δ)
    have hk_pos : 0 < k_rate := by dsimp only [k_rate]; positivity
    let C_err := ∫ s in (0 : ℝ)..T, |sirField p (X s) 0 - (p.θ - k_rate * X s 0)|
    have hlin_ev : ∀ᶠ t : ℝ in atTop,
        compPoissonInt SIProc (fun y u ↦ ε u * y) ν (Prm ω) t / t ≤
          k_rate * ((stochPersistSLower p - b) / 8) :=
      hlin_slln.eventually (Iic_mem_nhds (by positivity))
    have hS0_ev : ∀ᶠ t : ℝ in atTop,
        (X t 0 - x₀ 0) / t ≤ k_rate * ((stochPersistSLower p - b) / 8) :=
      (hcomp_tend 0).eventually (Iic_mem_nhds (by positivity))
    have hC_ev : ∀ᶠ t : ℝ in atTop,
        (C_err + p.θ * T) / t ≤ k_rate * ((stochPersistSLower p - b) / 4) := by
      have ht0 : Tendsto (fun t : ℝ ↦ (C_err + p.θ * T) * t⁻¹) atTop (𝓝 0) := by
        simpa only [mul_zero] using
          (tendsto_const_nhds (x := C_err + p.θ * T)).mul (tendsto_inv_atTop_zero (𝕜 := ℝ))
      exact (ht0.congr fun t ↦ by ring).eventually (Iic_mem_nhds (by positivity))
    filter_upwards [eventually_ge_atTop T, hlin_ev, hS0_ev, hC_ev] with t ht h1 h2 h3
    have ht_pos : 0 < t := hT_pos.trans_le ht
    have hsol := hω.isJumpSIRSIntegralSol_sirJumpSol hp.isNonneg ν hx₀_nn hbound
    have hc0 := (hsol.2.2.2.2.2 t ht_pos.le).1
    have hint_f0 : IntervalIntegrable (fun s ↦ sirField p (X s) 0) volume 0 t := by
      have hc_f : ContinuousOn (fun y : Fin 3 → ℝ ↦ sirField p y 0) nonnegOrthant3 :=
        (((continuousOn_const.sub ((continuousOn_const.mul (continuous_apply 0).continuousOn).mul
          (continuous_apply 1).continuousOn)).sub
          (continuousOn_const.mul (continuous_apply 0).continuousOn)).add
          (continuousOn_const.mul (continuous_apply 2).continuousOn))
      exact intervalIntegrable_piecewise_sirJumpSol hp.isNonneg hx₀_nn hbound hω hc_f ht_pos.le
    have hint_S : IntervalIntegrable (fun s ↦ X s 0) volume 0 t :=
      intervalIntegrable_piecewise_sirJumpSol hp.isNonneg hx₀_nn hbound hω
        (continuous_apply 0).continuousOn ht_pos.le
    have hint_rhs : IntervalIntegrable (fun s ↦ p.θ - k_rate * X s 0) volume 0 t :=
      intervalIntegrable_const.sub (hint_S.const_mul k_rate)
    have hdiff_split := intervalIntegral.integral_add_adjacent_intervals
      ((hint_f0.sub hint_rhs).mono_set (Set.uIcc_subset_uIcc_left
        (Set.mem_uIcc.mpr (Or.inl ⟨hT_pos.le, ht⟩))))
      ((hint_f0.sub hint_rhs).mono_set (Set.uIcc_subset_uIcc_right
        (Set.mem_uIcc.mpr (Or.inl ⟨hT_pos.le, ht⟩))))
    have hhead_ge : -C_err ≤ ∫ s in (0 : ℝ)..T, (sirField p (X s) 0 - (p.θ - k_rate * X s 0)) := by
      have habs := intervalIntegral.norm_integral_le_integral_norm (μ := volume)
        (f := fun s ↦ sirField p (X s) 0 - (p.θ - k_rate * X s 0)) hT_pos.le
      rw [Real.norm_eq_abs, abs_le] at habs
      exact habs.1
    have htail_nn : 0 ≤ ∫ s in T..t, (sirField p (X s) 0 - (p.θ - k_rate * X s 0)) := by
      refine intervalIntegral.integral_nonneg ht fun s hs ↦ ?_
      have hs_nn : 0 ≤ s := hT_pos.le.trans hs.1
      have hXs := hω.sirJumpSol_mem_nonnegOrthant3 hp.isNonneg ν hx₀_nn hbound hs_nn
      have hI_le : X s 1 ≤ p.θ / p.η + δ :=
        (coord_le_totalPop_of_mem_nonnegOrthant3 hXs.1 1).trans
          (hT₁ s ((le_max_left T₁ 1).trans hs.1))
      simp only [sirField_zero, k_rate]
      have hmul : p.ξ * X s 0 * X s 1 ≤ p.ξ * X s 0 * (p.θ / p.η + δ) :=
        mul_le_mul_of_nonneg_left hI_le (mul_nonneg hξ.le (hXs.1 0))
      have hR_nn : 0 ≤ p.ρ * X s 2 := mul_nonneg hρ.le (hXs.1 2)
      linarith
    have hint_ge : p.θ * t - k_rate * (∫ s in (0 : ℝ)..t, X s 0) - C_err ≤
        ∫ s in (0 : ℝ)..t, sirField p (X s) 0 := by
      have hsub_eq : ∫ s in (0 : ℝ)..t, (sirField p (X s) 0 - (p.θ - k_rate * X s 0)) =
          (∫ s in (0 : ℝ)..t, sirField p (X s) 0) -
            (p.θ * t - k_rate * (∫ s in (0 : ℝ)..t, X s 0)) := by
        rw [intervalIntegral.integral_sub hint_f0 hint_rhs,
          intervalIntegral.integral_sub intervalIntegrable_const (hint_S.const_mul k_rate),
          intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm t p.θ,
          intervalIntegral.integral_const_mul]
      linarith
    have hJ_eq : compPoissonInt SIProc (fun y u ↦ ε u * y) ν (Prm ω) t =
        (∫ q in Ioc (0 : ℝ≥0) t.toNNReal ×ˢ Set.univ,
          ε q.2 * Function.leftLim (fun s ↦ X s 0) (q.1 : ℝ) *
            Function.leftLim (fun s ↦ X s 1) (q.1 : ℝ) ∂(Prm ω)) -
        ∫ s in (0 : ℝ)..t, ∫ u, ε u * X s 0 * X s 1 ∂ν := by
      rw [compPoissonInt_def]
      congr 1
      · refine setIntegral_congr_fun (measurableSet_Ioc.prod MeasurableSet.univ) fun q hq ↦ ?_
        have hq_pos : (0 : ℝ) < (q.1 : ℝ) := by exact_mod_cast hq.1.1
        obtain ⟨l, hl⟩ := hω.tendsto_sirJumpSol_nhdsLT hp.isNonneg ν hx₀_nn hbound hq_pos
        have hl0 : Function.leftLim (fun s ↦ X s 0) (q.1 : ℝ) = l 0 :=
          leftLim_eq_of_tendsto ((continuous_apply 0).continuousAt.tendsto.comp hl)
        have hl1 : Function.leftLim (fun s ↦ X s 1) (q.1 : ℝ) = l 1 :=
          leftLim_eq_of_tendsto ((continuous_apply 1).continuousAt.tendsto.comp hl)
        have hl01 : Function.leftLim (SIProc (Prm ω)) (q.1 : ℝ) = l 0 * l 1 :=
          leftLim_eq_of_tendsto (((continuous_apply 0).continuousAt.tendsto.comp hl).mul
            ((continuous_apply 1).continuousAt.tendsto.comp hl))
        rw [hl01, hl0, hl1]
        ring
      · refine intervalIntegral.integral_congr fun s _ ↦
          integral_congr_ae (ae_of_all _ fun u ↦ by dsimp only [SIProc, X]; ring)
    have hS_step : k_rate * timeAvg (fun s ↦ X s 0) t ≥
        p.θ - (X t 0 - x₀ 0) / t - (C_err + p.θ * T) / t -
          compPoissonInt SIProc (fun y u ↦ ε u * y) ν (Prm ω) t / t := by
      rw [timeAvg_def]
      have hsub_t : p.θ * t - k_rate * (∫ s in (0 : ℝ)..t, X s 0) - C_err ≤
          (X t 0 - x₀ 0) + compPoissonInt SIProc (fun y u ↦ ε u * y) ν (Prm ω) t := by
        linarith
      field_simp [ht_pos.ne']
      linarith [mul_nonneg hθ.le hT_pos.le]
    have hdiv_k : timeAvg (fun s ↦ X s 0) t ≥
        p.θ / k_rate - (stochPersistSLower p - b) / 2 := by
      have h1 : k_rate * (p.θ / k_rate - (stochPersistSLower p - b) / 2) ≤
          k_rate * timeAvg (fun s ↦ X s 0) t := by
        have hk_cancel : k_rate * (p.θ / k_rate) = p.θ := mul_div_cancel₀ p.θ hk_pos.ne'
        linarith
      exact le_of_mul_le_mul_left h1 hk_pos
    linarith
  have hI_liminf : stochEndemicI p ν ε ≤
      Filter.liminf (fun t : ℝ ↦ timeAvg (fun s ↦ X s 1) t) atTop := by
    refine (Filter.le_liminf_iff
      (Filter.IsBoundedUnder.isCoboundedUnder_ge
        (u := fun t : ℝ ↦ timeAvg (fun s ↦ X s 1) t)
        ⟨M, (eventually_gt_atTop (0 : ℝ)).mono fun t ht ↦ (htimeAvg_bd 1 t ht).2⟩)
      ⟨0, (eventually_gt_atTop (0 : ℝ)).mono fun t ht ↦ (htimeAvg_bd 1 t ht).1⟩).mpr
      fun b hb ↦ ?_
    have hgap : 0 < stochEndemicI p ν ε - b := sub_pos.mpr hb
    let cI := p.ξ * (p.η + p.γ + p.ρ) / (p.η + p.ρ)
    have hcI_pos : 0 < cI := by dsimp only [cI]; positivity
    have hca := hdrift_cont (p.θ / p.η) ⟨div_nonneg hθ.le hη.le, le_max_right _ _⟩
    rw [Metric.continuousWithinAt_iff] at hca
    obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := hca (cI * ((stochEndemicI p ν ε - b) / 4)) (by positivity)
    let δ := δ₀ / 2
    have hδ_pos : 0 < δ := half_pos hδ₀_pos
    let s_cap := min M (p.θ / p.η + δ)
    have hs_cap_mem : s_cap ∈ Icc 0 M :=
      ⟨le_min hM_pos.le (by positivity), min_le_left _ _⟩
    have hdrift_low : paperPhi p ν ε - cI * ((stochEndemicI p ν ε - b) / 4) ≤
        jumpLogDrift ν ε s_cap := by
      have hdist : dist s_cap (p.θ / p.η) < δ₀ := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr
          (le_min (le_max_right _ _) (by linarith)))]
        have hle1 : s_cap ≤ p.θ / p.η + δ := min_le_right _ _
        dsimp only [δ] at hle1
        linarith
      have hnear := hδ₀ hs_cap_mem hdist
      rw [Real.dist_eq, abs_lt, ← paperPhi_def] at hnear
      linarith [hnear.1]
    obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp (hN_tend.eventually
      (Iic_mem_nhds (by linarith : p.θ / p.η < p.θ / p.η + δ)))
    let T := max T₁ 1
    have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    let C_err := ∫ s in (0 : ℝ)..T, |jumpLogDrift ν ε (X s 0) - jumpLogDrift ν ε s_cap|
    have hlog_ev : ∀ᶠ t : ℝ in atTop,
        compPoissonInt SProc (logJumpKernel ε) ν (Prm ω) t / t ≥
          -(cI * ((stochEndemicI p ν ε - b) / 8)) :=
      hlog_slln.eventually (Ici_mem_nhds (by
        have : 0 < cI * ((stochEndemicI p ν ε - b) / 8) := by positivity
        linarith))
    have hlogXt_ev : ∀ᶠ t : ℝ in atTop,
        (Real.log (X t 1) - Real.log (x₀ 1)) / t ≤
          cI * ((stochEndemicI p ν ε - b) / 8) := by
      have hup : Tendsto (fun t : ℝ ↦ (max (Real.log M) 0 + |Real.log (x₀ 1)|) * t⁻¹)
          atTop (𝓝 0) := by
        simpa only [mul_zero] using
          (tendsto_const_nhds (x := max (Real.log M) 0 + |Real.log (x₀ 1)|)).mul
            (tendsto_inv_atTop_zero (𝕜 := ℝ))
      obtain ⟨T₃, hT₃⟩ := eventually_atTop.mp (hup.eventually
        (Iic_mem_nhds (by positivity : (0 : ℝ) < cI * ((stochEndemicI p ν ε - b) / 8))))
      filter_upwards [eventually_ge_atTop (max T₃ 1)] with t ht
      have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ((le_max_right T₃ 1).trans ht)
      have hXt := hω.sirJumpSol_mem_nonnegOrthant3 hp.isNonneg ν hx₀_nn hbound ht_pos.le
      have hXt_pos := hω.sirJumpSol_mem_posOrthant3 hp.isNonneg ν hx₀ hbound ht_pos.le
      have hXt1_le : X t 1 ≤ M := (coord_le_totalPop_of_mem_nonnegOrthant3 hXt.1 1).trans hXt.2
      have hlog_le : Real.log (X t 1) ≤ max (Real.log M) 0 :=
        (Real.log_le_log (hXt_pos 1) hXt1_le).trans (le_max_left _ _)
      have h1 : (Real.log (X t 1) - Real.log (x₀ 1)) / t ≤
          (max (Real.log M) 0 + |Real.log (x₀ 1)|) * t⁻¹ := by
        rw [← div_eq_mul_inv, div_le_div_iff_of_pos_right ht_pos]
        linarith [neg_abs_le (Real.log (x₀ 1))]
      exact h1.trans (hT₃ t ((le_max_left T₃ 1).trans ht))
    have hbal_ev : ∀ᶠ t : ℝ in atTop,
        (p.ξ / p.η) * ((X t 0 - x₀ 0) / t + (X t 1 - x₀ 1) / t +
          (p.ρ / (p.η + p.ρ)) * ((X t 2 - x₀ 2) / t)) ≤
          cI * ((stochEndemicI p ν ε - b) / 8) := by
      have ht0 : Tendsto (fun t : ℝ ↦
          (p.ξ / p.η) * ((X t 0 - x₀ 0) / t + (X t 1 - x₀ 1) / t +
            (p.ρ / (p.η + p.ρ)) * ((X t 2 - x₀ 2) / t))) atTop (𝓝 0) := by
        simpa only [mul_zero, add_zero] using
          (tendsto_const_nhds (x := p.ξ / p.η)).mul
            (((hcomp_tend 0).add (hcomp_tend 1)).add
              ((tendsto_const_nhds (x := p.ρ / (p.η + p.ρ))).mul (hcomp_tend 2)))
      exact ht0.eventually (Iic_mem_nhds (by positivity))
    have hCerr_ev : ∀ᶠ t : ℝ in atTop,
        C_err / t ≤ cI * ((stochEndemicI p ν ε - b) / 8) := by
      have ht0 : Tendsto (fun t : ℝ ↦ C_err * t⁻¹) atTop (𝓝 0) := by
        simpa only [mul_zero] using
          (tendsto_const_nhds (x := C_err)).mul (tendsto_inv_atTop_zero (𝕜 := ℝ))
      exact (ht0.congr fun t ↦ by ring).eventually (Iic_mem_nhds (by positivity))
    filter_upwards [eventually_ge_atTop T, hlog_ev, hlogXt_ev, hbal_ev, hCerr_ev] with
      t ht h1 h2 h3 h4
    have ht_pos : 0 < t := hT_pos.trans_le ht
    have hlog_id := hω.log_sirJumpSol_one_sub_log_zero (ν := ν) (ε := ε)
      hp.isNonneg hx₀ hbound ht_pos.le
    dsimp only at hlog_id
    have hint_S : IntervalIntegrable (fun s ↦ X s 0) volume 0 t :=
      intervalIntegrable_piecewise_sirJumpSol (ν := ν) (ε := ε) hp.isNonneg hx₀_nn hbound hω
        (continuous_apply 0).continuousOn ht_pos.le
    have hint_drift : IntervalIntegrable (fun s ↦ jumpLogDrift ν ε (X s 0)) volume 0 t := by
      let safeDrift : (Fin 3 → ℝ) → ℝ := fun y ↦ jumpLogDrift ν ε (min (max (y 0) 0) M)
      have hc_s : ContinuousOn safeDrift nonnegOrthant3 :=
        hdrift_cont.comp (((continuous_apply 0).max continuous_const).min
          continuous_const).continuousOn
          fun y _ ↦ ⟨le_min (le_max_right _ _) hM_pos.le, min_le_right _ _⟩
      refine (intervalIntegrable_piecewise_sirJumpSol (ν := ν) (ε := ε) hp.isNonneg hx₀_nn
        hbound hω hc_s ht_pos.le).congr fun s hs ↦ ?_
      rw [uIoc_of_le ht_pos.le] at hs
      have hXs := hω.sirJumpSol_mem_nonnegOrthant3 hp.isNonneg ν hx₀_nn hbound hs.1.le
      simp only [safeDrift, max_eq_left (hXs.1 0)]
      rw [min_eq_left ((coord_le_totalPop_of_mem_nonnegOrthant3 hXs.1 0).trans hXs.2)]
    have hdiff_split := intervalIntegral.integral_add_adjacent_intervals
      ((hint_drift.sub (intervalIntegrable_const (c := jumpLogDrift ν ε s_cap))).mono_set
        (Set.uIcc_subset_uIcc_left (Set.mem_uIcc.mpr (Or.inl ⟨hT_pos.le, ht⟩))))
      ((hint_drift.sub (intervalIntegrable_const (c := jumpLogDrift ν ε s_cap))).mono_set
        (Set.uIcc_subset_uIcc_right (Set.mem_uIcc.mpr (Or.inl ⟨hT_pos.le, ht⟩))))
    have hhead_ge :
        -C_err ≤ ∫ s in (0 : ℝ)..T, (jumpLogDrift ν ε (X s 0) - jumpLogDrift ν ε s_cap) := by
      have habs := intervalIntegral.norm_integral_le_integral_norm (μ := volume)
        (f := fun s ↦ jumpLogDrift ν ε (X s 0) - jumpLogDrift ν ε s_cap) hT_pos.le
      rw [Real.norm_eq_abs, abs_le] at habs
      exact habs.1
    have htail_nn : 0 ≤ ∫ s in T..t, (jumpLogDrift ν ε (X s 0) - jumpLogDrift ν ε s_cap) := by
      refine intervalIntegral.integral_nonneg ht fun s hs ↦ ?_
      have hs_nn : 0 ≤ s := hT_pos.le.trans hs.1
      have hXs := hω.sirJumpSol_mem_nonnegOrthant3 hp.isNonneg ν hx₀_nn hbound hs_nn
      have hXs0_M : X s 0 ≤ M := (coord_le_totalPop_of_mem_nonnegOrthant3 hXs.1 0).trans hXs.2
      have hXs0_cap : X s 0 ≤ s_cap :=
        le_min hXs0_M ((coord_le_totalPop_of_mem_nonnegOrthant3 hXs.1 0).trans
          (hT₁ s ((le_max_left T₁ 1).trans hs.1)))
      exact sub_nonneg.mpr (hdrift_anti ⟨hXs.1 0, hXs0_M⟩ hs_cap_mem hXs0_cap)
    have hdrift_int_ge : jumpLogDrift ν ε s_cap * t - C_err ≤
        ∫ s in (0 : ℝ)..t, jumpLogDrift ν ε (X s 0) := by
      have hsub_eq : ∫ s in (0 : ℝ)..t, (jumpLogDrift ν ε (X s 0) - jumpLogDrift ν ε s_cap) =
          (∫ s in (0 : ℝ)..t, jumpLogDrift ν ε (X s 0)) - jumpLogDrift ν ε s_cap * t := by
        rw [intervalIntegral.integral_sub hint_drift intervalIntegrable_const,
          intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm t]
      linarith
    have hmain_int_ge : p.ξ * (∫ s in (0 : ℝ)..t, X s 0) - (p.η + p.γ) * t +
        jumpLogDrift ν ε s_cap * t - C_err ≤
        ∫ s in (0 : ℝ)..t, (p.ξ * X s 0 - (p.η + p.γ) + jumpLogDrift ν ε (X s 0)) := by
      have h1 := intervalIntegral.integral_add
        ((hint_S.const_mul p.ξ).sub (intervalIntegrable_const (c := p.η + p.γ))) hint_drift
      have h2 := intervalIntegral.integral_sub (hint_S.const_mul p.ξ)
        (intervalIntegrable_const (c := p.η + p.γ))
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul,
        sub_zero, mul_comm t (p.η + p.γ)] at h2
      linarith
    have hdiv_log : (Real.log (X t 1) - Real.log (x₀ 1)) / t ≥
        p.ξ * timeAvg (fun s ↦ X s 0) t - (p.η + p.γ) + jumpLogDrift ν ε s_cap - C_err / t +
          compPoissonInt SProc (logJumpKernel ε) ν (Prm ω) t / t := by
      rw [timeAvg_def]
      have hsub_t : p.ξ * (∫ s in (0 : ℝ)..t, X s 0) - (p.η + p.γ) * t +
          jumpLogDrift ν ε s_cap * t - C_err +
          compPoissonInt SProc (logJumpKernel ε) ν (Prm ω) t ≤
          Real.log (X t 1) - Real.log (x₀ 1) := by
        linarith
      have hdiv_t := div_le_div_of_nonneg_right hsub_t ht_pos.le
      field_simp [ht_pos.ne'] at hdiv_t ⊢
      linarith
    have hbal := (hω.population_balance_timeAvg (ν := ν) (ε := ε) hp hx₀_nn hbound ht_pos).1
    have hξS : p.ξ * timeAvg (fun s ↦ X s 0) t =
        p.ξ * (p.θ / p.η) - cI * timeAvg (fun s ↦ X s 1) t -
          (p.ξ / p.η) * ((X t 0 - x₀ 0) / t + (X t 1 - x₀ 1) / t +
            (p.ρ / (p.η + p.ρ)) * ((X t 2 - x₀ 2) / t)) := by
      dsimp only [cI]
      have h1 := congrArg (fun z ↦ (p.ξ / p.η) * z) hbal
      field_simp [hη.ne', show p.η + p.ρ ≠ 0 by positivity] at h1 ⊢
      linarith
    have hrepro_id : p.ξ * (p.θ / p.η) - (p.η + p.γ) + paperPhi p ν ε =
        cI * stochEndemicI p ν ε := by
      dsimp only [cI]
      rw [stochEndemicI_def, stochRepro_def, SIRParams.basicRepro_def]
      field_simp [hξ.ne', hη.ne', show p.η + p.γ ≠ 0 by positivity,
        show p.η + p.ρ ≠ 0 by positivity, show p.η + p.ρ + p.γ ≠ 0 by positivity]
      ring
    have hcI_mul : cI * (stochEndemicI p ν ε - (3 / 4) * (stochEndemicI p ν ε - b)) ≤
        cI * timeAvg (fun s ↦ X s 1) t := by
      have h_lin : cI * (stochEndemicI p ν ε - (3 / 4) * (stochEndemicI p ν ε - b)) =
          cI * stochEndemicI p ν ε - cI * ((stochEndemicI p ν ε - b) / 4) -
            4 * (cI * ((stochEndemicI p ν ε - b) / 8)) := by
        ring
      linarith
    have hI_ge := le_of_mul_le_mul_left hcI_mul hcI_pos
    linarith
  have hR_liminf : stochEndemicR p ν ε ≤
      Filter.liminf (fun t : ℝ ↦ timeAvg (fun s ↦ X s 2) t) atTop := by
    refine (Filter.le_liminf_iff
      (Filter.IsBoundedUnder.isCoboundedUnder_ge
        (u := fun t : ℝ ↦ timeAvg (fun s ↦ X s 2) t)
        ⟨M, (eventually_gt_atTop (0 : ℝ)).mono fun t ht ↦ (htimeAvg_bd 2 t ht).2⟩)
      ⟨0, (eventually_gt_atTop (0 : ℝ)).mono fun t ht ↦ (htimeAvg_bd 2 t ht).1⟩).mpr
      fun b hb ↦ ?_
    have hgap : 0 < stochEndemicR p ν ε - b := sub_pos.mpr hb
    have hR_rel : stochEndemicR p ν ε = (p.γ / (p.η + p.ρ)) * stochEndemicI p ν ε := by
      rw [stochEndemicR_def, stochEndemicI_def]
      field_simp [hξ.ne', show p.η + p.ρ ≠ 0 by positivity, show p.η + p.ρ + p.γ ≠ 0 by positivity]
    have hbI : stochEndemicI p ν ε - ((p.η + p.ρ) / p.γ) * ((stochEndemicR p ν ε - b) / 2) <
        stochEndemicI p ν ε := by
      have : 0 < ((p.η + p.ρ) / p.γ) * ((stochEndemicR p ν ε - b) / 2) := by positivity
      linarith
    have hI_ev : ∀ᶠ t : ℝ in atTop,
        stochEndemicI p ν ε - ((p.η + p.ρ) / p.γ) * ((stochEndemicR p ν ε - b) / 2) <
          timeAvg (fun s ↦ X s 1) t :=
      Filter.eventually_lt_of_lt_liminf (hbI.trans_le hI_liminf)
        ⟨0, eventually_gt_atTop (0 : ℝ) |>.mono fun t ht ↦ (htimeAvg_bd 1 t ht).1⟩
    have hR2_ev : ∀ᶠ t : ℝ in atTop,
        (X t 2 - x₀ 2) / t ≤ (p.η + p.ρ) * ((stochEndemicR p ν ε - b) / 2) :=
      (hcomp_tend 2).eventually (Iic_mem_nhds (by positivity))
    filter_upwards [eventually_gt_atTop (0 : ℝ), hI_ev, hR2_ev] with t ht h1 h2
    have hbal2 := (hω.population_balance_timeAvg (ν := ν) (ε := ε) hp hx₀_nn hbound ht).2
    have hηρ_pos : 0 < p.η + p.ρ := by positivity
    have hmul : (p.η + p.ρ) * b < (p.η + p.ρ) * timeAvg (fun s ↦ X s 2) t := by
      have hγ_cancel : p.γ * ((p.η + p.ρ) / p.γ) = p.η + p.ρ := mul_div_cancel₀ _ hγ.ne'
      have hR_cancel : (p.η + p.ρ) * stochEndemicR p ν ε = p.γ * stochEndemicI p ν ε := by
        rw [hR_rel]; field_simp [hηρ_pos.ne']
      nlinarith
    exact lt_of_mul_lt_mul_left hmul hηρ_pos.le
  exact ⟨hS_liminf, hI_liminf, hR_liminf⟩

end Persistence

end Papers.arxiv_2112_14876
