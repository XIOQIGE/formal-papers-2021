module

public import Papers.arxiv_2112_14876.StochasticThreshold

import Mathlib.Analysis.Calculus.Deriv.Pi

/-!
# Section 5 Numerical Experiments and Source Discrepancy Counterexamples

This module formalizes the concrete parameter regimes from Section 5 of `arXiv:2112.14876` and
provides formal counterexamples on genuine carriers for the source discrepancies documented in
`README.md#formalization-notes`:

1. **Section 5 Extinction Regime (`\label{SIR-2}`)**: `section5MarkMeasure`,
   `section5JumpKernel`, `section5InitState`, `section5_extinction_stochRepro_lt_one`,
   `section5_extinction_ae_tendsto_zero`, and `section5_extinction_ae_tendsto_log_div`.
2. **Section 5 Persistence Regime (`\label{SIR-3}`)**:
   `section5_persistence_one_lt_stochRepro` and `section5_persistence_ae_liminf_pos`.
3. **Source Discrepancy Counterexamples (`README.md#formalization-notes`)**:
   `counterexample_theorem4_dfe_unstable`,
   `counterexample_theorem5_jump_leaves_orthant`, `counterexample_eqP_sign_reversal`,
   `counterexample_theorem7_persistence_formula`, and `subcritical_jumpLogDrift_not_monotone`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open TauCeti TauCeti.Probability
open scoped ENNReal NNReal

namespace Papers.arxiv_2112_14876

/-! ### 1. Concrete Section 5 Jump-Measure and Initial-State Configuration -/

/-- Concrete finite mark measure `ν = 35 · δ₁` on `ℝ` (`ν(ℝ) = 35`) for Section 5. -/
def section5MarkMeasure : Measure ℝ :=
  (35 : ℝ≥0) • Measure.dirac (1 : ℝ)

/-- Defining equation for `section5MarkMeasure`. -/
theorem section5MarkMeasure_def :
    section5MarkMeasure = (35 : ℝ≥0) • Measure.dirac (1 : ℝ) := rfl

instance instIsFiniteMeasureSection5MarkMeasure : IsFiniteMeasure section5MarkMeasure := by
  rw [section5MarkMeasure_def]
  infer_instance

/-- Section 5 jump amplitude `ε(u) = 0.001 = 1 / 1000`. -/
def section5JumpKernel (_ : ℝ) : ℝ :=
  1 / 1000

/-- Defining equation for `section5JumpKernel`. -/
theorem section5JumpKernel_def (u : ℝ) :
    section5JumpKernel u = 1 / 1000 := rfl

/-- Concrete positive initial compartment state `(S₀, I₀, R₀) = (7, 0.1, 0.1) ∈ posOrthant3`. -/
def section5InitState : Fin 3 → ℝ :=
  sirVec 7 (1 / 10) (1 / 10)

/-- Defining equation for `section5InitState`. -/
theorem section5InitState_def :
    section5InitState = sirVec 7 (1 / 10) (1 / 10) := rfl

theorem section5InitState_mem_posOrthant3 : section5InitState ∈ posOrthant3 := by
  rw [section5InitState_def, sirVec_mem_posOrthant3_iff]
  norm_num

theorem section5_extinction_max_pop :
    max (totalPop section5InitState) (paperExtinctionParams.θ / paperExtinctionParams.η) =
      73 / 10 := by
  rw [section5InitState_def, totalPop_sirVec]
  norm_num

theorem section5_persistence_max_pop :
    max (totalPop section5InitState) (paperPersistenceParams.θ / paperPersistenceParams.η) =
      73 / 10 := by
  rw [section5InitState_def, totalPop_sirVec]
  norm_num

/-- `section5JumpKernel` satisfies `HasJumpPositivityBound` (`B = 1 / 1000`, `M = 7.3`,
`B * M = 73 / 10000 < 1`) for the Section 5 extinction parameters. -/
theorem section5_extinction_hasJumpPositivityBound :
    HasJumpPositivityBound section5JumpKernel
      (max (totalPop section5InitState) (paperExtinctionParams.θ / paperExtinctionParams.η)) := by
  rw [hasJumpPositivityBound_iff, section5_extinction_max_pop]
  refine ⟨measurable_const, 1 / 1000, by norm_num, by norm_num, fun u ↦ ?_⟩
  rw [section5JumpKernel_def]
  norm_num

/-- `section5JumpKernel` satisfies `HasJumpPositivityBound` for the Section 5 persistence
parameters. -/
theorem section5_persistence_hasJumpPositivityBound :
    HasJumpPositivityBound section5JumpKernel
      (max (totalPop section5InitState) (paperPersistenceParams.θ / paperPersistenceParams.η)) := by
  rw [hasJumpPositivityBound_iff, section5_persistence_max_pop]
  refine ⟨measurable_const, 1 / 1000, by norm_num, by norm_num, fun u ↦ ?_⟩
  rw [section5JumpKernel_def]
  norm_num

/-! ### 2. Rational Logarithm Bounds and Section 5 Threshold Proofs -/

private lemma log_one_add_le_quad {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 50) :
    Real.log (1 + x) ≤ x - (49 / 100) * x ^ 2 := by
  let f : ℝ → ℝ := fun t ↦ t - (49 / 100) * t ^ 2 - Real.log (1 + t)
  have hf_mono : MonotoneOn f (Icc 0 x) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 x) ?_ ?_ ?_
    · exact (continuousOn_id.sub (continuousOn_const.mul (continuousOn_id.pow 2))).sub
        ((continuousOn_const.add continuousOn_id).log fun r hr h ↦ by dsimp at h; linarith [hr.1])
    · intro t ht
      rw [interior_Icc] at ht
      have hpos : 0 < 1 + t := by linarith [ht.1]
      have hd : HasDerivAt f (1 - (49 / 50) * t - (1 + t)⁻¹) t := by
        have h1 : HasDerivAt (fun r : ℝ ↦ r - (49 / 100) * r ^ 2) (1 - (49 / 50) * t) t :=
          (hasDerivAt_id t).fun_sub
            (((hasDerivAt_pow 2 t).const_mul (49 / 100)).congr_deriv
              (by norm_num [← mul_assoc]))
        have h2 : HasDerivAt (fun r : ℝ ↦ Real.log (1 + r)) (1 + t)⁻¹ t := by
          simpa using ((hasDerivAt_id t).const_add (1 : ℝ)).log hpos.ne'
        exact h1.fun_sub h2
      exact hd.differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have hpos : 0 < 1 + t := by linarith [ht.1]
      have hd : HasDerivAt f (1 - (49 / 50) * t - (1 + t)⁻¹) t := by
        have h1 : HasDerivAt (fun r : ℝ ↦ r - (49 / 100) * r ^ 2) (1 - (49 / 50) * t) t :=
          (hasDerivAt_id t).fun_sub
            (((hasDerivAt_pow 2 t).const_mul (49 / 100)).congr_deriv
              (by norm_num [← mul_assoc]))
        have h2 : HasDerivAt (fun r : ℝ ↦ Real.log (1 + r)) (1 + t)⁻¹ t := by
          simpa using ((hasDerivAt_id t).const_add (1 : ℝ)).log hpos.ne'
        exact h1.fun_sub h2
      rw [hd.deriv]
      have hrew : 1 - (49 / 50) * t - (1 + t)⁻¹ = t * (1 - 49 * t) / (50 * (1 + t)) := by
        field_simp [hpos.ne']; ring
      rw [hrew]
      have ht_le : t ≤ 1 / 50 := ht.2.le.trans hx1
      exact div_nonneg (mul_nonneg ht.1.le (by linarith)) (by positivity)
  have h0x := hf_mono ⟨le_rfl, hx0⟩ ⟨hx0, le_rfl⟩ hx0
  dsimp only [f] at h0x
  norm_num at h0x
  linarith

private lemma div_one_add_le_log_one_add {x : ℝ} (hx0 : 0 ≤ x) :
    x / (1 + x) ≤ Real.log (1 + x) := by
  have hpos : 0 < 1 + x := by linarith
  have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
  rw [Real.log_inv] at h1
  have hrew : -((1 + x)⁻¹ - 1) = x / (1 + x) := by
    field_simp [hpos.ne']; ring
  linarith

private lemma section5_paperPhi_eq :
    paperPhi paperExtinctionParams section5MarkMeasure section5JumpKernel =
      35 * (Real.log (10073 / 10000) - 73 / 10000) := by
  rw [paperPhi_def, jumpLogDrift_def, section5MarkMeasure_def, integral_smul_nnreal_measure,
    integral_dirac]
  simp only [NNReal.smul_def, smul_eq_mul, section5JumpKernel_def,
    paperExtinctionParams_θ, paperExtinctionParams_η]
  norm_num

private lemma section5_persistence_paperPhi_eq :
    paperPhi paperPersistenceParams section5MarkMeasure section5JumpKernel =
      35 * (Real.log (10073 / 10000) - 73 / 10000) := by
  rw [paperPhi_def, jumpLogDrift_def, section5MarkMeasure_def, integral_smul_nnreal_measure,
    integral_dirac]
  simp only [NNReal.smul_def, smul_eq_mul, section5JumpKernel_def,
    paperPersistenceParams_θ, paperPersistenceParams_η]
  norm_num

/-- **Section 5 Extinction Regime (`\label{SIR-2}`)**: for `paperExtinctionParams`
(`ψ₀ = 73/70 > 1`), `section5MarkMeasure`, and `section5JumpKernel`, the corrected stochastic
reproduction number satisfies `stochRepro < 1` (while `0 < stochRepro`). -/
theorem section5_extinction_stochRepro_lt_one :
    0 < stochRepro paperExtinctionParams section5MarkMeasure section5JumpKernel ∧
      stochRepro paperExtinctionParams section5MarkMeasure section5JumpKernel < 1 := by
  rw [stochRepro_def, section5_paperPhi_eq, paperExtinctionParams_basicRepro]
  have hup : Real.log (10073 / 10000) ≤
      73 / 10000 - (49 / 100) * (73 / 10000 : ℝ) ^ 2 := by
    have h1 := log_one_add_le_quad (x := 73 / 10000) (by norm_num) (by norm_num)
    norm_num at h1 ⊢
    exact h1
  have hlo : (73 / 10000 : ℝ) / (10073 / 10000) ≤ Real.log (10073 / 10000) := by
    have h1 := div_one_add_le_log_one_add (x := 73 / 10000) (by norm_num)
    norm_num at h1 ⊢
    exact h1
  have hden : paperExtinctionParams.η + paperExtinctionParams.γ = 21 / 1000 := by
    norm_num
  rw [hden]
  constructor <;> linarith

/-- **Section 5 Extinction Simulation (`\label{SIR-2}`)**: under the canonical Poisson random
measure with mark intensity `section5MarkMeasure`, the infected population `I_t` decays
exponentially to `0` almost surely even though the deterministic model has `ψ₀ = 73/70 > 1`. -/
theorem section5_extinction_ae_tendsto_zero :
    let P := (nnvolume.prod section5MarkMeasure).poissonLaw
    ∀ᵐ μ ∂P, Tendsto
      (fun t : ℝ ↦ sirJumpSol paperExtinctionParams section5MarkMeasure
        section5JumpKernel μ section5InitState t 1) atTop (𝓝 0) :=
  ae_tendsto_infected_zero_of_stochRepro_lt_one
    paperExtinctionParams_isPos section5InitState_mem_posOrthant3
    section5_extinction_hasJumpPositivityBound
    (isPoissonRandomMeasure_poissonLaw _)
    section5_extinction_stochRepro_lt_one.2

/-- **Section 5 Extinction Lyapunov Exponent (`\label{SIR-2}`)**: in the Section 5 extinction
regime, `log (I_t) / t` converges almost surely to the strictly negative rate
`(η + γ) * (stochRepro - 1) < 0`. -/
theorem section5_extinction_ae_tendsto_log_div :
    let P := (nnvolume.prod section5MarkMeasure).poissonLaw
    let r₀ := (paperExtinctionParams.η + paperExtinctionParams.γ) *
      (stochRepro paperExtinctionParams section5MarkMeasure section5JumpKernel - 1)
    r₀ < 0 ∧
      ∀ᵐ μ ∂P, Tendsto (fun t : ℝ ↦ Real.log (sirJumpSol paperExtinctionParams
        section5MarkMeasure section5JumpKernel μ section5InitState t 1) / t) atTop (𝓝 r₀) :=
  ae_tendsto_log_infected_div_of_stochRepro_lt_one
    paperExtinctionParams_isPos section5InitState_mem_posOrthant3
    section5_extinction_hasJumpPositivityBound
    (isPoissonRandomMeasure_poissonLaw _)
    section5_extinction_stochRepro_lt_one.2

/-- **Section 5 Persistence Regime (`\label{SIR-3}`)**: for `paperPersistenceParams` (`ξ = 0.0033`),
`section5MarkMeasure`, and `section5JumpKernel`, the corrected stochastic reproduction number
satisfies `1 < stochRepro`. -/
theorem section5_persistence_one_lt_stochRepro :
    1 < stochRepro paperPersistenceParams section5MarkMeasure section5JumpKernel := by
  rw [stochRepro_def, section5_persistence_paperPhi_eq, paperPersistenceParams_basicRepro]
  have hlo : (73 / 10000 : ℝ) / (10073 / 10000) ≤ Real.log (10073 / 10000) := by
    have h1 := div_one_add_le_log_one_add (x := 73 / 10000) (by norm_num)
    norm_num at h1 ⊢
    exact h1
  have hden : paperPersistenceParams.η + paperPersistenceParams.γ = 21 / 1000 := by
    norm_num
  rw [hden]
  linarith

/-- **Section 5 Persistence Simulation (`\label{SIR-3}`)**: under the canonical Poisson random
measure with mark intensity `section5MarkMeasure`, the cumulative time averages of `S_t`, `I_t`,
and `R_t` satisfy strictly positive asymptotic lower bounds almost surely. -/
theorem section5_persistence_ae_liminf_pos :
    let P := (nnvolume.prod section5MarkMeasure).poissonLaw
    ∀ᵐ μ ∂P,
      stochPersistSLower paperPersistenceParams ≤
        Filter.liminf (fun t : ℝ ↦ timeAvg (fun s ↦
          sirJumpSol paperPersistenceParams section5MarkMeasure
            section5JumpKernel μ section5InitState s 0) t) atTop ∧
      stochEndemicI paperPersistenceParams section5MarkMeasure section5JumpKernel ≤
        Filter.liminf (fun t : ℝ ↦ timeAvg (fun s ↦
          sirJumpSol paperPersistenceParams section5MarkMeasure
            section5JumpKernel μ section5InitState s 1) t) atTop ∧
      stochEndemicR paperPersistenceParams section5MarkMeasure section5JumpKernel ≤
        Filter.liminf (fun t : ℝ ↦ timeAvg (fun s ↦
          sirJumpSol paperPersistenceParams section5MarkMeasure
            section5JumpKernel μ section5InitState s 2) t) atTop :=
  (ae_liminf_timeAvg_of_one_lt_stochRepro
    paperPersistenceParams_isPos section5InitState_mem_posOrthant3
    section5_persistence_hasJumpPositivityBound
    (isPoissonRandomMeasure_poissonLaw _)
    section5_persistence_one_lt_stochRepro).2.2.2

/-- **Deterministic Disease-Free Elimination Instantiation**: for `paperEliminationParams`
(`ψ₀ = 6/7 < 1`), every trajectory of the deterministic model starting in `nonnegOrthant3`
converges to the disease-free equilibrium `(6, 0, 0)`. -/
theorem section5_elimination_tendsto_dfe {x₀ : Fin 3 → ℝ} (hx₀ : x₀ ∈ nonnegOrthant3) :
    Tendsto (fun t ↦ sirFlow paperEliminationParams x₀ t) atTop
      (𝓝 paperEliminationParams.dfe) :=
  SIRParams.tendsto_sirFlow_dfe_of_basicRepro_lt_one
    paperEliminationParams_isPos.θ_pos.le paperEliminationParams_isPos.ξ_pos
    paperEliminationParams_isPos.η_pos paperEliminationParams_isPos.γ_pos.le
    paperEliminationParams_isPos.ρ_pos.le
    (by rw [paperEliminationParams_basicRepro]; norm_num) hx₀

/-! ### 3. Counterexamples to Source Discrepancies (`README.md#formalization-notes`) -/

/-- **Counterexample to Theorem 4 (`\label{maintheorem01}`)**: `paperExtinctionParams` has
strictly positive rates and `ψ₀ = 73 / 70 > 1`, yet its disease-free equilibrium is nonlinearly
Lyapunov unstable rather than globally stable. -/
theorem counterexample_theorem4_dfe_unstable :
    paperExtinctionParams.IsPos ∧ 1 < paperExtinctionParams.basicRepro ∧
      ∃ r > (0 : ℝ), ∀ δ > (0 : ℝ), ∃ x₀ ∈ posOrthant3,
        ‖x₀ - paperExtinctionParams.dfe‖ < δ ∧
        ∃ t ≥ (0 : ℝ), r ≤ ‖sirFlow paperExtinctionParams x₀ t - paperExtinctionParams.dfe‖ :=
  ⟨paperExtinctionParams_isPos,
    by rw [paperExtinctionParams_basicRepro]; norm_num,
    SIRParams.not_lyapunovStable_dfe_of_one_lt_basicRepro
      paperExtinctionParams_isPos.θ_pos paperExtinctionParams_isPos.ξ_pos
      paperExtinctionParams_isPos.η_pos paperExtinctionParams_isPos.γ_pos.le
      paperExtinctionParams_isPos.ρ_pos.le
      (by rw [paperExtinctionParams_basicRepro]; norm_num)⟩

/-- **Counterexample to Theorem 5 (`\label{Ext.Soln}`) without jump-amplitude bound**: for
positive rates `p = (1, 1, 1, 1, 1)`, mark measure `ν = δ₁` supported on `(0, ∞)`, constant kernel
`ε(u) = 1` (which satisfies `IsPaperAssumption1 ν ε` since `ε(u) > -1` and
`∫ (log (1 + ε(u)))^2 dν = (log 2)^2 < 1`), initial state `x₀ = (2, 2, 1) ∈ posOrthant3`, and the
simple jump measure `μ = δ_{(1/10, 1)}`, both the instantaneous jump `jumpUpdate ε 1 x₀` and every
global pathwise integral solution `IsJumpSIRSIntegralSol p ν ε μ x₀ X` exit `nonnegOrthant3`. -/
theorem counterexample_theorem5_jump_leaves_orthant :
    let p : SIRParams := ⟨1, 1, 1, 1, 1⟩
    let ν : Measure ℝ := Measure.dirac 1
    let ε : ℝ → ℝ := fun _ ↦ 1
    let x₀ : Fin 3 → ℝ := sirVec 2 2 1
    let μ : Measure (ℝ≥0 × ℝ) := Measure.dirac ((1 / 10 : ℝ≥0), (1 : ℝ))
    p.IsPos ∧ ν (Set.Iic 0) = 0 ∧ IsPaperAssumption1 ν ε ∧ x₀ ∈ posOrthant3 ∧
      IsSimpleJumpMeasure μ ∧ jumpUpdate ε 1 x₀ ∉ nonnegOrthant3 ∧
      ¬ ∃ X : ℝ → Fin 3 → ℝ, IsJumpSIRSIntegralSol p ν ε μ x₀ X ∧
        ∀ t ≥ (0 : ℝ), X t ∈ nonnegOrthant3 := by
  intro p ν ε x₀ μ
  have hp : p.IsPos := by rw [SIRParams.isPos_iff]; norm_num [p]
  have hν0 : ν (Set.Iic 0) = 0 := by simp [ν, Measure.dirac_apply']
  have hass1 : IsPaperAssumption1 ν ε := by
    refine ⟨measurable_const, ⟨1, fun _ ↦ by norm_num [ε]⟩, fun _ ↦ by norm_num [ε],
      1, zero_lt_one, integrable_dirac (by simp), ?_⟩
    rw [integral_dirac]
    dsimp only [ε]
    norm_num
    have hlog2 : Real.log 2 < 1 := by
      have h1 := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) (by norm_num)
      linarith
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    rw [abs_of_pos hlog2_pos]
    exact hlog2
  have hx₀_pos : x₀ ∈ posOrthant3 := by
    rw [sirVec_mem_posOrthant3_iff]
    norm_num [x₀]
  have hx₀_nn : x₀ ∈ nonnegOrthant3 := posOrthant3_subset_nonnegOrthant3 hx₀_pos
  have hμ_fst : μ.map Prod.fst = Measure.dirac (1 / 10 : ℝ≥0) :=
    Measure.map_dirac (f := Prod.fst) ((1 / 10 : ℝ≥0), (1 : ℝ))
  have hμ_simp : IsSimpleJumpMeasure μ := by
    rw [isSimpleJumpMeasure_iff, hμ_fst]
    refine ⟨?_, inferInstance, ?_, fun t ↦ ?_, ?_⟩
    · dsimp only [μ]
      rw [Measure.dirac_apply' _ (measurableSet_singleton _ |>.prod MeasurableSet.univ),
        Set.indicator_of_notMem (by simp)]
    · exact Measure.isIntegerValued_dirac _
    · rw [Measure.dirac_apply' _ (measurableSet_singleton t)]
      exact Set.indicator_le_self' (fun _ _ ↦ zero_le_one) _
    · exact Measure.isIntegerValued_dirac _
  have hjump_out : jumpUpdate ε 1 x₀ ∉ nonnegOrthant3 := by
    intro hmem
    have h0 := hmem 0
    simp only [jumpUpdate_zero, x₀, ε, sirVec_zero, sirVec_one] at h0
    linarith
  refine ⟨hp, hν0, hass1, hx₀_pos, hμ_simp, hjump_out, ?_⟩
  rintro ⟨X, hX, hX_nn⟩
  obtain ⟨hX0, hX_left, hX_int1, hX_int2, _, hX_eq⟩ := hX
  let t₁ : ℝ := 1 / 10
  have ht₁_pos : 0 < t₁ := by norm_num [t₁]
  have ht₁_nn : t₁.toNNReal = (1 / 10 : ℝ≥0) := by
    dsimp only [t₁]
    rw [show (1 / 10 : ℝ) = ((1 / 10 : ℝ≥0) : ℝ) by norm_num, Real.toNNReal_coe]
  have hint_eps : Integrable ε ν := integrable_dirac (by simp)
  have hcomp_nu (r : ℝ) :
      ∫ u, ε u * X r 0 * X r 1 ∂ν = X r 0 * X r 1 := by
    have hr : (fun u ↦ ε u * X r 0 * X r 1) = fun u ↦ ε u * (X r 0 * X r 1) := by
      funext u; ring
    rw [hr, integral_mul_const]
    simp [ν, ε]
  have hX_pre : ∀ s ∈ Ico 0 t₁,
      X s = x₀ + ∫ r in (0 : ℝ)..s, sirFieldWith p 0 (X r) := by
    intro s hs
    have hnot_mem : ((1 / 10 : ℝ≥0), (1 : ℝ)) ∉ Ioc (0 : ℝ≥0) s.toNNReal ×ˢ Set.univ := by
      rw [Set.mem_prod, Set.mem_Ioc]
      rintro ⟨⟨_, hle⟩, _⟩
      have hle' : ((1 / 10 : ℝ≥0) : ℝ) ≤ (s.toNNReal : ℝ) := by exact_mod_cast hle
      rw [Real.coe_toNNReal s hs.1] at hle'
      push_cast at hle'
      have hs_lt : s < 1 / 10 := hs.2
      linarith
    have hμ_zero : μ (Ioc (0 : ℝ≥0) s.toNNReal ×ˢ Set.univ) = 0 := by
      dsimp only [μ]
      rw [Measure.dirac_apply' _ (measurableSet_Ioc.prod MeasurableSet.univ),
        Set.indicator_of_notMem hnot_mem]
    obtain ⟨hc0, hc1, hc2⟩ := hX_eq s hs.1
    rw [setIntegral_measure_zero _ hμ_zero, zero_sub] at hc0 hc1
    have hint_0 : IntervalIntegrable (fun r ↦ sirField p (X r) 0) volume 0 s := by
      let proj : (Fin 3 → ℝ) →L[ℝ] ℝ :=
        ContinuousLinearMap.proj (R := ℝ) (ι := Fin 3) (φ := fun _ ↦ ℝ) 0
      exact ⟨proj.integrable_comp (hX_int1 s hs.1).1, proj.integrable_comp (hX_int1 s hs.1).2⟩
    have hint_1 : IntervalIntegrable (fun r ↦ sirField p (X r) 1) volume 0 s := by
      let proj : (Fin 3 → ℝ) →L[ℝ] ℝ :=
        ContinuousLinearMap.proj (R := ℝ) (ι := Fin 3) (φ := fun _ ↦ ℝ) 1
      exact ⟨proj.integrable_comp (hX_int1 s hs.1).1, proj.integrable_comp (hX_int1 s hs.1).2⟩
    have hint_2 : IntervalIntegrable (fun r ↦ sirField p (X r) 2) volume 0 s := by
      let proj : (Fin 3 → ℝ) →L[ℝ] ℝ :=
        ContinuousLinearMap.proj (R := ℝ) (ι := Fin 3) (φ := fun _ ↦ ℝ) 2
      exact ⟨proj.integrable_comp (hX_int1 s hs.1).1, proj.integrable_comp (hX_int1 s hs.1).2⟩
    have hint_f : IntervalIntegrable (fun r ↦ sirFieldWith p 0 (X r)) volume 0 s := by
      have h0 : IntervalIntegrable (fun r ↦ X r 0 * X r 1) volume 0 s :=
        (hX_int2 s hs.1).congr fun r _ ↦ hcomp_nu r
      have hvec : IntervalIntegrable
          (fun r ↦ (X r 0 * X r 1) • sirVec 1 (-1) 0) volume 0 s :=
        ⟨h0.1.smul_const _, h0.2.smul_const _⟩
      refine ((hX_int1 s hs.1).add hvec).congr fun r _ ↦ ?_
      ext i; fin_cases i <;> simp [sirFieldWith_zero, sirFieldWith_one, sirFieldWith_two,
        sirField_zero, sirField_one, sirField_two, p] <;> ring
    ext i
    let proj : (Fin 3 → ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) (ι := Fin 3) (φ := fun _ ↦ ℝ) i
    have hproj : (∫ r in (0 : ℝ)..s, sirFieldWith p 0 (X r)) i =
        ∫ r in (0 : ℝ)..s, sirFieldWith p 0 (X r) i :=
      (proj.intervalIntegral_comp_comm hint_f).symm
    rw [Pi.add_apply, hproj]
    fin_cases i
    · change X s 0 = x₀ 0 + ∫ r in (0 : ℝ)..s, sirFieldWith p 0 (X r) 0
      have heq0 : ∫ r in (0 : ℝ)..s, sirFieldWith p 0 (X r) 0 =
          (∫ r in (0 : ℝ)..s, sirField p (X r) 0) +
            ∫ r in (0 : ℝ)..s, ∫ u, ε u * X r 0 * X r 1 ∂ν := by
        rw [← intervalIntegral.integral_add hint_0 (hX_int2 s hs.1)]
        refine intervalIntegral.integral_congr fun r _ ↦ ?_
        simp [sirFieldWith_zero, sirField_zero, hcomp_nu, p]; ring
      linarith
    · change X s 1 = x₀ 1 + ∫ r in (0 : ℝ)..s, sirFieldWith p 0 (X r) 1
      have heq1 : ∫ r in (0 : ℝ)..s, sirFieldWith p 0 (X r) 1 =
          (∫ r in (0 : ℝ)..s, sirField p (X r) 1) -
            ∫ r in (0 : ℝ)..s, ∫ u, ε u * X r 0 * X r 1 ∂ν := by
        rw [← intervalIntegral.integral_sub hint_1 (hX_int2 s hs.1)]
        refine intervalIntegral.integral_congr fun r _ ↦ ?_
        simp [sirFieldWith_one, sirField_one, hcomp_nu, p]
      linarith
    · change X s 2 = x₀ 2 + ∫ r in (0 : ℝ)..s, sirFieldWith p 0 (X r) 2
      have heq2 : ∫ r in (0 : ℝ)..s, sirFieldWith p 0 (X r) 2 =
          ∫ r in (0 : ℝ)..s, sirField p (X r) 2 :=
        intervalIntegral.integral_congr fun r _ ↦ by simp [sirFieldWith_two, sirField_two]
      linarith
  have hint_f_t₁ : IntervalIntegrable (fun r ↦ sirFieldWith p 0 (X r)) volume 0 t₁ := by
    have h0 : IntervalIntegrable (fun r ↦ X r 0 * X r 1) volume 0 t₁ :=
      (hX_int2 t₁ ht₁_pos.le).congr fun r _ ↦ hcomp_nu r
    have hvec : IntervalIntegrable (fun r ↦ (X r 0 * X r 1) • sirVec 1 (-1) 0) volume 0 t₁ :=
      ⟨h0.1.smul_const _, h0.2.smul_const _⟩
    refine ((hX_int1 t₁ ht₁_pos.le).add hvec).congr fun r _ ↦ ?_
    ext i; fin_cases i <;> simp [sirFieldWith_zero, sirFieldWith_one, sirFieldWith_two,
      sirField_zero, sirField_one, sirField_two, p] <;> ring
  let Zint : ℝ → Fin 3 → ℝ := fun s ↦ x₀ + ∫ r in (0 : ℝ)..s, sirFieldWith p 0 (X r)
  have hZint_cont : ContinuousOn Zint (Icc 0 t₁) := by
    refine continuousOn_const.add ?_
    have hprim := intervalIntegral.continuousOn_primitive_Icc
      ((intervalIntegrable_iff_integrableOn_Icc_of_le ht₁_pos.le).mp hint_f_t₁)
    refine hprim.congr fun s hs ↦ ?_
    rw [intervalIntegral.integral_of_le hs.1, ← integral_Icc_eq_integral_Ioc]
  have hX_cont_ico : ContinuousOn X (Ico 0 t₁) :=
    (hZint_cont.mono Ico_subset_Icc_self).congr hX_pre
  have hX_ode : EqOn X (sirFlowWith p 0 x₀) (Ico 0 t₁) := by
    refine eqOn_Ico_sirFlowWith 0 (by norm_num [p]) (by norm_num [p]) (by norm_num [p])
      (by norm_num [p]) hx₀_nn ht₁_pos hX0 fun s hs ↦ ?_
    have hc_ico : ContinuousOn (fun r ↦ sirFieldWith p 0 (X r)) (Ico 0 t₁) :=
      (contDiff_sirFieldWith p 0).continuous.comp_continuousOn hX_cont_ico
    have hint_0s : IntervalIntegrable (fun r ↦ sirFieldWith p 0 (X r)) volume 0 s :=
      hint_f_t₁.mono_set (Set.uIcc_subset_uIcc_left
        (Set.mem_uIcc.mpr (Or.inl ⟨hs.1, hs.2.le⟩)))
    have hnhds : Ico 0 t₁ ∈ 𝓝[Ici 0] s :=
      mem_nhdsWithin.mpr ⟨Iio t₁, isOpen_Iio, hs.2, fun w hw ↦ ⟨hw.2, hw.1⟩⟩
    by_cases hs0 : s = 0
    · subst hs0
      refine hasDerivWithinAt_Ioi_iff_Ici.mp ?_
      rw [hasDerivWithinAt_iff_tendsto_slope, tendsto_pi_nhds]
      intro i
      rw [Metric.tendsto_nhdsWithin_nhds]
      intro ε' hε'
      have hioo : Ioo 0 t₁ ∈ 𝓝[Ioi 0] 0 :=
        mem_nhdsWithin.mpr ⟨Iio t₁, isOpen_Iio, ht₁_pos, fun _ hx ↦ ⟨hx.2, hx.1⟩⟩
      have hca_i : ContinuousWithinAt (fun r ↦ sirFieldWith p 0 (X r) i) (Ioi 0) 0 :=
        (((continuous_apply (ι := Fin 3) (A := fun _ : Fin 3 ↦ ℝ) i).continuousAt.tendsto.comp
          (hc_ico 0 ⟨le_rfl, ht₁_pos⟩)).mono_left
          ((nhdsWithin_le_of_mem hioo).trans (nhdsWithin_mono 0 Ioo_subset_Ico_self)))
      obtain ⟨δ₁, hδ₁, hball⟩ := Metric.tendsto_nhdsWithin_nhds.mp hca_i ε' hε'
      refine ⟨min δ₁ t₁, lt_min hδ₁ ht₁_pos, fun r hr hdist ↦ ?_⟩
      have hr_pos : 0 < r := hr.1
      have hr_lt : r < t₁ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hr_pos] at hdist
        exact hdist.trans_le (min_le_right _ _)
      have hw_cont : ContinuousOn (fun x ↦ Zint x i) (Icc 0 r) :=
        ((continuous_apply (ι := Fin 3) (A := fun _ : Fin 3 ↦ ℝ) i).comp_continuousOn
          (hZint_cont.mono (Icc_subset_Icc_right hr_lt.le)))
      have hw_deriv : ∀ x ∈ Ioo 0 r,
          HasDerivAt (fun x ↦ Zint x i) (sirFieldWith p 0 (X x) i) x := by
        intro x hx
        have hx_mem : x ∈ Ioo 0 t₁ := ⟨hx.1, hx.2.trans hr_lt⟩
        have hmem_x : Ioo 0 t₁ ∈ 𝓝 x := isOpen_Ioo.mem_nhds hx_mem
        have hsm_x : StronglyMeasurableAtFilter (fun w ↦ sirFieldWith p 0 (X w)) (𝓝 x) volume :=
          AEStronglyMeasurable.stronglyMeasurableAtFilter_of_mem
            ((hc_ico.mono Ioo_subset_Ico_self).aestronglyMeasurable measurableSet_Ioo) hmem_x
        have hca_x : ContinuousAt (fun w ↦ sirFieldWith p 0 (X w)) x :=
          (hc_ico.mono Ioo_subset_Ico_self).continuousAt hmem_x
        have hint_0x : IntervalIntegrable (fun w ↦ sirFieldWith p 0 (X w)) volume 0 x :=
          hint_f_t₁.mono_set (Set.uIcc_subset_uIcc_left
            (Set.mem_uIcc.mpr (Or.inl ⟨hx_mem.1.le, hx_mem.2.le⟩)))
        have hdr_x := (intervalIntegral.integral_hasDerivAt_right hint_0x hsm_x hca_x).const_add x₀
        let proj_i : (Fin 3 → ℝ) →L[ℝ] ℝ :=
          ContinuousLinearMap.proj (R := ℝ) (ι := Fin 3) (φ := fun _ ↦ ℝ) i
        exact proj_i.hasFDerivAt.comp_hasDerivAt x hdr_x
      obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope (fun x ↦ Zint x i)
        (fun x ↦ sirFieldWith p 0 (X x) i) hr_pos hw_cont hw_deriv
      have hc_dist : dist c 0 < δ₁ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hc_mem.1]
        rw [Real.dist_eq, sub_zero, abs_of_pos hr_pos] at hdist
        exact hc_mem.2.trans (hdist.trans_le (min_le_left _ _))
      have hr_ico : r ∈ Ico 0 t₁ := ⟨hr_pos.le, hr_lt⟩
      have h0_ico : (0 : ℝ) ∈ Ico 0 t₁ := ⟨le_rfl, ht₁_pos⟩
      have hslope : slope X 0 r i = sirFieldWith p 0 (X c) i := by
        dsimp only [slope_def_module, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
        rw [hX_pre r hr_ico, hX_pre 0 h0_ico, ← div_eq_inv_mul]
        exact hc_eq.symm
      rw [hslope]
      exact hball hc_mem.1 hc_dist
    · have hs_pos : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm hs0)
      have hmem : Ioo 0 t₁ ∈ 𝓝 s := isOpen_Ioo.mem_nhds ⟨hs_pos, hs.2⟩
      have hsm : StronglyMeasurableAtFilter (fun r ↦ sirFieldWith p 0 (X r)) (𝓝 s) volume :=
        AEStronglyMeasurable.stronglyMeasurableAtFilter_of_mem
          ((hc_ico.mono Ioo_subset_Ico_self).aestronglyMeasurable measurableSet_Ioo) hmem
      have hca : ContinuousAt (fun r ↦ sirFieldWith p 0 (X r)) s :=
        (hc_ico.mono Ioo_subset_Ico_self).continuousAt hmem
      have hdr := intervalIntegral.integral_hasDerivAt_right hint_0s hsm hca
      exact (hdr.const_add x₀).hasDerivWithinAt.congr_of_eventuallyEq
        (Filter.eventually_of_mem hnhds fun w hw ↦ hX_pre w hw) (hX_pre s hs)
  let y₁ : Fin 3 → ℝ := sirFlowWith p 0 x₀ t₁
  have hll_X : Tendsto X (𝓝[<] t₁) (𝓝 y₁) := by
    have hcont_f : ContinuousAt (sirFlowWith p 0 x₀) t₁ :=
      (continuousOn_sirFlowWith 0 (by norm_num [p]) (by norm_num [p]) (by norm_num [p])
        (by norm_num [p]) hx₀_nn).continuousAt (Ici_mem_nhds ht₁_pos)
    refine (hcont_f.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT ht₁_pos] with r hr
    exact (hX_ode ⟨hr.1.le, hr.2⟩).symm
  have hll0 : Function.leftLim (fun s ↦ X s 0) t₁ = y₁ 0 :=
    leftLim_eq_of_tendsto ((continuous_apply 0).continuousAt.tendsto.comp hll_X)
  have hll1 : Function.leftLim (fun s ↦ X s 1) t₁ = y₁ 1 :=
    leftLim_eq_of_tendsto ((continuous_apply 1).continuousAt.tendsto.comp hll_X)
  have hint_ode_0 : (∫ r in (0 : ℝ)..t₁, sirField p (X r) 0) +
      (∫ r in (0 : ℝ)..t₁, ∫ u, ε u * X r 0 * X r 1 ∂ν) = y₁ 0 - x₀ 0 := by
    have hint_0 : IntervalIntegrable (fun r ↦ sirField p (X r) 0) volume 0 t₁ := by
      let proj : (Fin 3 → ℝ) →L[ℝ] ℝ :=
        ContinuousLinearMap.proj (R := ℝ) (ι := Fin 3) (φ := fun _ ↦ ℝ) 0
      exact ⟨proj.integrable_comp (hX_int1 t₁ ht₁_pos.le).1,
        proj.integrable_comp (hX_int1 t₁ ht₁_pos.le).2⟩
    have hsum_int : (∫ r in (0 : ℝ)..t₁, sirField p (X r) 0) +
        (∫ r in (0 : ℝ)..t₁, ∫ u, ε u * X r 0 * X r 1 ∂ν) =
        ∫ r in (0 : ℝ)..t₁, sirFieldWith p 0 (sirFlowWith p 0 x₀ r) 0 := by
      rw [← intervalIntegral.integral_add hint_0 (hX_int2 t₁ ht₁_pos.le)]
      rw [intervalIntegral.integral_of_le ht₁_pos.le, intervalIntegral.integral_of_le ht₁_pos.le]
      refine setIntegral_congr_ae measurableSet_Ioc ?_
      have hne : ∀ᵐ r ∂volume, r ≠ t₁ := compl_mem_ae_iff.mpr (measure_singleton t₁)
      filter_upwards [hne] with r hrt hr
      rw [hX_ode ⟨hr.1.le, lt_of_le_of_ne hr.2 hrt⟩]
      have hnu_r : ∫ u, ε u * sirFlowWith p 0 x₀ r 0 * sirFlowWith p 0 x₀ r 1 ∂ν =
          sirFlowWith p 0 x₀ r 0 * sirFlowWith p 0 x₀ r 1 := by
        have hr' : (fun u ↦ ε u * sirFlowWith p 0 x₀ r 0 * sirFlowWith p 0 x₀ r 1) =
            fun u ↦ ε u * (sirFlowWith p 0 x₀ r 0 * sirFlowWith p 0 x₀ r 1) := by funext u; ring
        rw [hr', integral_mul_const]; simp [ν, ε]
      simp only [sirFieldWith_zero, sirField_zero, p]
      linarith
    have hint_rhs : IntervalIntegrable
        (fun r ↦ sirFieldWith p 0 (sirFlowWith p 0 x₀ r) 0) volume 0 t₁ := by
      have hc_flow : ContinuousOn (sirFlowWith p 0 x₀) (Ici 0) :=
        continuousOn_sirFlowWith (p := p) 0 (by norm_num [p]) (by norm_num [p]) (by norm_num [p])
          (by norm_num [p]) hx₀_nn
      have hc0 : ContinuousOn (fun r ↦ sirFieldWith p 0 (sirFlowWith p 0 x₀ r) 0) (Icc 0 t₁) :=
        ((continuous_apply (ι := Fin 3) (A := fun _ : Fin 3 ↦ ℝ) 0).comp_continuousOn
          ((contDiff_sirFieldWith p 0).continuous.comp_continuousOn hc_flow)).mono
            Icc_subset_Ici_self
      exact hc0.intervalIntegrable_of_Icc ht₁_pos.le
    let proj0 : (Fin 3 → ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) (ι := Fin 3) (φ := fun _ ↦ ℝ) 0
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (a := 0) (b := t₁) (f := fun r ↦ sirFlowWith p 0 x₀ r 0)
      (f' := fun r ↦ sirFieldWith p 0 (sirFlowWith p 0 x₀ r) 0)
      (fun r hr ↦ by
        rw [uIcc_of_le ht₁_pos.le] at hr
        exact proj0.hasFDerivAt.comp_hasDerivAt r (hasDerivAt_sirFlowWith (p := p) 0
          (by norm_num [p]) (by norm_num [p]) (by norm_num [p]) (by norm_num [p]) hx₀_nn hr.1))
      hint_rhs
    rw [sirFlowWith_zero] at hftc
    linarith
  have hjump_eval : (∫ q in Ioc (0 : ℝ≥0) t₁.toNNReal ×ˢ Set.univ,
      ε q.2 * Function.leftLim (fun s ↦ X s 0) (q.1 : ℝ) *
        Function.leftLim (fun s ↦ X s 1) (q.1 : ℝ) ∂μ) = y₁ 0 * y₁ 1 := by
    have hmem_pt : ((1 / 10 : ℝ≥0), (1 : ℝ)) ∈ Ioc (0 : ℝ≥0) t₁.toNNReal ×ˢ Set.univ := by
      rw [ht₁_nn]
      exact ⟨⟨by norm_num, le_rfl⟩, Set.mem_univ _⟩
    dsimp only [μ]
    rw [setIntegral_dirac (f := fun q : ℝ≥0 × ℝ ↦
      ε q.2 * Function.leftLim (fun s ↦ X s 0) (q.1 : ℝ) *
        Function.leftLim (fun s ↦ X s 1) (q.1 : ℝ))
      ((1 / 10 : ℝ≥0), (1 : ℝ)) (Ioc (0 : ℝ≥0) t₁.toNNReal ×ˢ Set.univ),
      ite_eq_left hmem_pt]
    simp only [ε]
    rw [show (((1 / 10 : ℝ≥0) : ℝ)) = t₁ by norm_num [t₁], hll0, hll1]
    ring
  have hXt₁_0 : X t₁ 0 = y₁ 0 * (1 - y₁ 1) := by
    have hc0 := (hX_eq t₁ ht₁_pos.le).1
    rw [hjump_eval] at hc0
    linarith
  have hy₁_pos : y₁ 0 > 0 :=
    sirFlowWith_mem_posOrthant3 0 (by norm_num [p]) (by norm_num [p]) (by norm_num [p])
      (by norm_num [p]) hx₀_pos ht₁_pos.le 0
  have hy₁_1 : y₁ 1 = 2 * Real.exp (-1 / 5) := by
    let w : ℝ → ℝ := fun r ↦ Real.exp (2 * r) * sirFlowWith p 0 x₀ r 1
    let proj1 : (Fin 3 → ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) (ι := Fin 3) (φ := fun _ ↦ ℝ) 1
    have hw_deriv : ∀ r ∈ Icc 0 t₁, HasDerivAt w 0 r := by
      intro r hr
      have hd1 := proj1.hasFDerivAt.comp_hasDerivAt r (hasDerivAt_sirFlowWith (p := p) 0
        (by norm_num [p]) (by norm_num [p]) (by norm_num [p]) (by norm_num [p]) hx₀_nn hr.1)
      dsimp only [proj1, ContinuousLinearMap.proj_apply] at hd1
      rw [sirFieldWith_one] at hd1
      have hexp : HasDerivAt (fun s ↦ Real.exp (2 * s)) (Real.exp (2 * r) * 2) r :=
        (((hasDerivAt_id r).const_mul 2).congr_deriv (by ring)).exp
      refine (hexp.mul hd1).congr_deriv ?_
      simp [p]; ring
    obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope w (fun _ ↦ (0 : ℝ)) ht₁_pos
      (fun r hr ↦ (hw_deriv r hr).continuousAt.continuousWithinAt)
      (fun r hr ↦ hw_deriv r (Ioo_subset_Icc_self hr))
    have hw_eq : w t₁ = w 0 := by
      have hnum : w t₁ - w 0 = 0 :=
        (div_eq_zero_iff.mp hc.symm).resolve_right (sub_ne_zero.mpr ht₁_pos.ne')
      linarith
    dsimp only [w] at hw_eq
    rw [mul_zero, Real.exp_zero, one_mul, sirFlowWith_zero] at hw_eq
    have hmul := congrArg (fun z ↦ Real.exp (-1 / 5) * z) hw_eq
    have h2t₁ : 2 * t₁ = 1 / 5 := by norm_num [t₁]
    rw [h2t₁, ← mul_assoc, ← Real.exp_add, show -1 / 5 + 1 / 5 = (0 : ℝ) by norm_num,
      Real.exp_zero, one_mul] at hmul
    simpa [y₁, x₀, mul_comm] using hmul
  have hexp_ge : (4 / 5 : ℝ) ≤ Real.exp (-1 / 5) := by
    have h1 := Real.add_one_le_exp (-1 / 5 : ℝ)
    linarith
  have hXt₁_neg : X t₁ 0 < 0 := by
    rw [hXt₁_0]
    nlinarith
  linarith [hX_nn t₁ ht₁_pos.le 0]

/-- **Counterexample to `\eqref{P}` and Theorem 6 (`\label{Exit-thr}`)**: for
`paperExtinctionParams`, `section5MarkMeasure`, and `section5JumpKernel`, the paper's formula
`paperStochRepro` exceeds `basicRepro > 1`, whereas the true threshold `stochRepro` is strictly
less than `1` and exponential extinction holds almost surely. -/
theorem counterexample_eqP_sign_reversal :
    1 < paperStochRepro paperExtinctionParams section5MarkMeasure section5JumpKernel ∧
      stochRepro paperExtinctionParams section5MarkMeasure section5JumpKernel < 1 := by
  refine ⟨?_, section5_extinction_stochRepro_lt_one.2⟩
  have hphi_neg : paperPhi paperExtinctionParams section5MarkMeasure section5JumpKernel < 0 :=
    paperPhi_lt_zero_of_exists_nonzero
      paperExtinctionParams_isPos.θ_pos paperExtinctionParams_isPos.η_pos
      section5_extinction_hasJumpPositivityBound
      (by rw [section5_extinction_max_pop]; norm_num)
      ⟨Set.univ, MeasurableSet.univ, by simp [section5MarkMeasure_def],
        fun _ _ ↦ by norm_num [section5JumpKernel_def]⟩
  rw [paperStochRepro_def, paperExtinctionParams_basicRepro]
  have hηγ : 0 < paperExtinctionParams.η + paperExtinctionParams.γ := by
    norm_num
  have hdiv : paperPhi paperExtinctionParams section5MarkMeasure section5JumpKernel /
      (paperExtinctionParams.η + paperExtinctionParams.γ) < 0 :=
    div_neg_of_neg_of_pos hphi_neg hηγ
  linarith

/-- **Counterexample to Theorem 7 (`\label{persis-thr}`) formulas**: in the zero-noise limit
`ε ≡ 0` on `paperPersistenceParams`, `stochRepro = basicRepro = 2409 / 2100 > 1` and the
stationary solution starting at `x₀ = paperPersistenceParams.endemicEquil ∈ posOrthant3` has
time average `timeAvg (fun s ↦ sirJumpSol paperPersistenceParams ν ε μ x₀ s 1) t = endemicEquil 1`
for every `t > 0` and every simple jump measure `μ`, which differs from the paper's `paperIStar`
formula `309 / 100000` (whereas `endemicEquil 1 = 103 / 310`). -/
theorem counterexample_theorem7_persistence_formula :
    let ν : Measure ℝ := Measure.dirac 1
    let ε : ℝ → ℝ := fun _ ↦ 0
    let x₀ : Fin 3 → ℝ := paperPersistenceParams.endemicEquil
    1 < stochRepro paperPersistenceParams ν ε ∧
      x₀ ∈ posOrthant3 ∧
      (∀ (μ : Measure (ℝ≥0 × ℝ)) (t : ℝ), 0 < t →
        timeAvg (fun s ↦ sirJumpSol paperPersistenceParams ν ε μ x₀ s 1) t =
          paperPersistenceParams.endemicEquil 1) ∧
      paperPersistenceParams.endemicEquil 1 ≠
        paperIStar paperPersistenceParams (stochRepro paperPersistenceParams ν ε) := by
  intro ν ε x₀
  have hpsi_gt : 1 < paperPersistenceParams.basicRepro := by
    rw [paperPersistenceParams_basicRepro]; norm_num
  have hpsi_eq : stochRepro paperPersistenceParams ν ε = paperPersistenceParams.basicRepro := by
    rw [stochRepro_def, paperPhi_def, jumpLogDrift_def]
    simp [ε]
  have hx₀_pos : x₀ ∈ posOrthant3 :=
    SIRParams.endemicEquil_mem_posOrthant3 paperPersistenceParams_isPos hpsi_gt
  have hx₀_nn : x₀ ∈ nonnegOrthant3 := posOrthant3_subset_nonnegOrthant3 hx₀_pos
  have heff : effRate paperPersistenceParams ν ε = paperPersistenceParams.ξ := by
    simp [effRate_def, ε]
  have hflow_const : ∀ t ≥ (0 : ℝ),
      sirFlowWith paperPersistenceParams (effRate paperPersistenceParams ν ε) x₀ t = x₀ := by
    have huniq := sirFlowWith_unique (effRate paperPersistenceParams ν ε)
      paperPersistenceParams_isPos.θ_pos.le paperPersistenceParams_isPos.η_pos
      paperPersistenceParams_isPos.γ_pos.le paperPersistenceParams_isPos.ρ_pos.le
      hx₀_nn (y := fun _ ↦ x₀) rfl (fun s _ ↦ by
        rw [heff]
        have heq0 : sirField paperPersistenceParams x₀ = 0 :=
          SIRParams.sirField_endemicEquil_eq_zero
            paperPersistenceParams_isPos.ξ_pos.ne' paperPersistenceParams_isPos.η_pos.ne'
            (by norm_num) (by norm_num)
        rw [← sirField_def, heq0]
        exact hasDerivWithinAt_const s (Ici 0) x₀)
    exact fun t ht ↦ (huniq ht).symm
  have hseq_const : ∀ (μ : Measure (ℝ≥0 × ℝ)) (k : ℕ),
      jumpStateSeq paperPersistenceParams ν ε x₀ μ k = x₀ := by
    intro μ k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [jumpStateSeq_succ, ih]
      have hsf : safeFlow paperPersistenceParams (effRate paperPersistenceParams ν ε) x₀
          (jumpTime μ k - prevJumpTime μ k) = x₀ := by
        classical
        change (if x₀ ∈ nonnegOrthant3 then
          sirFlowWith paperPersistenceParams (effRate paperPersistenceParams ν ε) x₀
            (max (jumpTime μ k - prevJumpTime μ k) 0) else x₀) = x₀
        rw [ite_eq_left hx₀_nn, hflow_const _ (le_max_right _ _)]
      rw [hsf]
      cases jumpMark μ k with
      | none => rfl
      | some u =>
        ext i; fin_cases i <;> simp [jumpUpdate_zero, jumpUpdate_one, jumpUpdate_two, ε]
  refine ⟨by rw [hpsi_eq]; exact hpsi_gt, hx₀_pos, ?_, ?_⟩
  · intro μ t ht
    have hsol_const : ∀ s : ℝ, sirJumpSol paperPersistenceParams ν ε μ x₀ s = x₀ := by
      intro s
      rw [sirJumpSol_def]
      dsimp only
      rw [hseq_const]
      classical
      change (if x₀ ∈ nonnegOrthant3 then
        sirFlowWith paperPersistenceParams (effRate paperPersistenceParams ν ε) x₀
          (max (s - prevJumpTime μ (jumpCount μ s.toNNReal)) 0) else x₀) = x₀
      rw [ite_eq_left hx₀_nn, hflow_const _ (le_max_right _ _)]
    simp only [timeAvg_def, hsol_const, intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    field_simp [ht.ne']
    rfl
  · rw [hpsi_eq, SIRParams.endemicEquil_one, paperIStar_def, paperPersistenceParams_basicRepro]
    norm_num

/-- **Non-monotonicity of the subcritical log-drift integrand (`main.tex:480-482`)**: with
`p.IsPos`, `ν` supported strictly on `(0, ∞)` (`ν = 500 • (δ₁ + δ₂)`), `IsPaperAssumption1 ν ε`,
`HasJumpPositivityBound ε (p.θ / p.η)`, `paperPhi p ν ε ≤ -20`, and `stochRepro p ν ε < 1`, the
concave log-drift integrand `s ↦ p.ξ * s - (p.η + p.γ) + jumpLogDrift ν ε s` is not globally
monotone on `[0, p.θ / p.η]`: at `s = 2 ∈ [0, 10]`, its value exceeds `2 > 0`, showing why Theorem
6 (`ae_tendsto_log_infected_div_of_stochRepro_lt_one`) requires Markovian basin attraction rather
than the naive pointwise substitution `S_t = θ / η` in `main.tex:480-482`. -/
theorem subcritical_jumpLogDrift_not_monotone :
    let p : SIRParams := ⟨1 / 2, 2, 1 / 20, 19 / 20, 1 / 10⟩
    let ν : Measure ℝ := (500 : ℝ≥0) • (Measure.dirac 1 + Measure.dirac 2)
    let ε : ℝ → ℝ := fun u ↦ if u ≤ 1 then 1 / 50 else -(1 / 50)
    p.IsPos ∧ ν (Set.Iic 0) = 0 ∧ IsPaperAssumption1 ν ε ∧
      HasJumpPositivityBound ε (p.θ / p.η) ∧ paperPhi p ν ε ≤ -20 ∧
      stochRepro p ν ε < 1 ∧ (2 : ℝ) ∈ Icc 0 (p.θ / p.η) ∧
      2 < p.ξ * 2 - (p.η + p.γ) + jumpLogDrift ν ε 2 := by
  intro p ν ε
  have hp : p.IsPos := by rw [SIRParams.isPos_iff]; norm_num [p]
  have hν0 : ν (Set.Iic 0) = 0 := by
    simp [ν, Measure.dirac_apply']
  have hε_meas : Measurable ε :=
    Measurable.ite measurableSet_Iic measurable_const measurable_const
  have hε_bd : ∀ u : ℝ, |ε u| ≤ 1 / 50 := fun u ↦ by
    dsimp only [ε]; split_ifs <;> norm_num
  have hass1 : IsPaperAssumption1 ν ε := by
    refine ⟨hε_meas, ⟨1 / 50, hε_bd⟩, fun u ↦ ?_, 1, zero_lt_one, ?_, ?_⟩
    · have h1 := (abs_le.mp (hε_bd u)).1
      linarith
    · dsimp only [ν]
      exact ((integrable_dirac (by simp)).add_measure (integrable_dirac (by simp))).smul_measure
        ENNReal.coe_ne_top
    · dsimp only [ν]
      rw [integral_smul_nnreal_measure, integral_add_measure
        (integrable_dirac (by simp)) (integrable_dirac (by simp)),
        integral_dirac, integral_dirac]
      simp only [NNReal.smul_def, smul_eq_mul, ε]
      norm_num
      have h1 : |Real.log (51 / 50 : ℝ)| ≤ 1 / 50 := by
        rw [abs_of_pos (Real.log_pos (by norm_num))]
        have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 51 / 50)
        linarith
      have h2 : |Real.log (49 / 50 : ℝ)| ≤ 1 / 49 := by
        rw [abs_of_neg (Real.log_neg (by norm_num) (by norm_num))]
        have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 50 / 49)
        have hinv : Real.log (50 / 49 : ℝ) = -Real.log (49 / 50 : ℝ) := by
          rw [← Real.log_inv]; norm_num
        linarith
      have hsq1 : (Real.log (51 / 50 : ℝ)) ^ 2 ≤ (1 / 50 : ℝ) ^ 2 := by
        rw [← sq_abs]
        nlinarith [abs_nonneg (Real.log (51 / 50 : ℝ))]
      have hsq2 : (Real.log (49 / 50 : ℝ)) ^ 2 ≤ (1 / 49 : ℝ) ^ 2 := by
        rw [← sq_abs]
        nlinarith [abs_nonneg (Real.log (49 / 50 : ℝ))]
      linarith
  have hbound : HasJumpPositivityBound ε (p.θ / p.η) := by
    rw [hasJumpPositivityBound_iff]
    refine ⟨hε_meas, 1 / 50, by norm_num, by norm_num [p], hε_bd⟩
  have hθ_η : p.θ / p.η = 10 := by norm_num [p]
  have hphi_le : paperPhi p ν ε ≤ -20 := by
    rw [paperPhi_def, jumpLogDrift_def, hθ_η]
    dsimp only [ν]
    rw [integral_smul_nnreal_measure, integral_add_measure
      (integrable_dirac (by simp)) (integrable_dirac (by simp)),
      integral_dirac, integral_dirac]
    simp only [NNReal.smul_def, smul_eq_mul, ε]
    norm_num
    have hsum : (Real.log (6 / 5 : ℝ) - 1 / 5) + (Real.log (4 / 5 : ℝ) + 1 / 5) =
        Real.log (24 / 25 : ℝ) := by
      have hmul : Real.log (6 / 5 : ℝ) + Real.log (4 / 5 : ℝ) = Real.log (24 / 25 : ℝ) := by
        rw [← Real.log_mul (by norm_num) (by norm_num)]
        norm_num
      linarith
    have hlog_le : Real.log (24 / 25 : ℝ) ≤ -1 / 25 := by
      have h1 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 24 / 25)
      linarith
    linarith
  have hstoch : stochRepro p ν ε < 1 := by
    rw [stochRepro_def, SIRParams.basicRepro_def]
    have hbase : p.ξ * p.θ / (p.η * (p.η + p.γ)) = 20 := by norm_num [p]
    have hηγ : p.η + p.γ = 1 := by norm_num [p]
    rw [hbase, hηγ, div_one]
    linarith
  have hpos2 : 2 < p.ξ * 2 - (p.η + p.γ) + jumpLogDrift ν ε 2 := by
    rw [jumpLogDrift_def]
    dsimp only [ν]
    rw [integral_smul_nnreal_measure, integral_add_measure
      (integrable_dirac (by simp)) (integrable_dirac (by simp)),
      integral_dirac, integral_dirac]
    simp only [NNReal.smul_def, smul_eq_mul, ε]
    norm_num [p]
    have hsum : (Real.log (26 / 25 : ℝ) - 1 / 25) + (Real.log (24 / 25 : ℝ) + 1 / 25) =
        Real.log (624 / 625 : ℝ) := by
      have hmul : Real.log (26 / 25 : ℝ) + Real.log (24 / 25 : ℝ) = Real.log (624 / 625 : ℝ) := by
        rw [← Real.log_mul (by norm_num) (by norm_num)]
        norm_num
      linarith
    have hlog_ge : -(1 / 624 : ℝ) ≤ Real.log (624 / 625 : ℝ) := by
      have h1 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 625 / 624)
      have hinv : Real.log (625 / 624 : ℝ) = -Real.log (624 / 625 : ℝ) := by
        rw [← Real.log_inv]; norm_num
      linarith
    linarith
  refine ⟨hp, hν0, hass1, hbound, hphi_le, hstoch, ?_, hpos2⟩
  rw [hθ_η]
  norm_num

end Papers.arxiv_2112_14876
