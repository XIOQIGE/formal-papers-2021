module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Nan Chen, Quanling Deng, and Samuel N. Stechmann, "Superfloe Parameterization with Physics
Constraints for Uncertainty Quantification of Sea Ice Floes", arXiv:2105.13569 (2021),
https://arxiv.org/abs/2105.13569. Original paper copyright (c) 2021 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical models,
algorithms, identities, and errata analyses formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2105_13569.Defs
public import PaperLib.Probability.StochasticPartialDifferentialEquation.DiscreteOrnsteinUhlenbeck
public import PaperLib.Probability.StochasticDifferentialEquation.EulerMaruyama

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-!
# Ornstein–Uhlenbeck Ocean Modal Dynamics and Discretization (`arXiv:2105.13569`)

Formalizes the stochastic complex Ornstein–Uhlenbeck (OU) ocean modal covariance theory, the
complex-to-$2 \times 2$ real drift isomorphism, affine deterministic forcing equilibria, the
exponential-sampling and rotating $2 \times 2$ Euler–Maruyama modal variance bridges, and the
block-diagonal multi-mode ocean spectrum system from Chen, Deng, and Stechmann, *Superfloe
Parameterization with Physics Constraints for Uncertainty Quantification of Sea Ice Floes*
(`arXiv:2105.13569`).

## Main declarations

* `Papers.arxiv_2105_13569.ouRealDriftNeg`,
  `Papers.arxiv_2105_13569.neg_ouRealDriftNeg_mulVec_re_im`,
  `Papers.arxiv_2105_13569.stationaryModalVar`,
  `Papers.arxiv_2105_13569.stationaryModalCov`,
  `Papers.arxiv_2105_13569.posDef_ouRealDriftNeg_add_transpose`,
  `Papers.arxiv_2105_13569.generalLyapunovMap_ouRealDriftNeg_stationaryModalCov`,
  `Papers.arxiv_2105_13569.existsUnique_generalLyapunovMap_ouRealDriftNeg`,
  `Papers.arxiv_2105_13569.generalLyapunovMap_ouRealDriftNeg_eq_iff`,
  `Papers.arxiv_2105_13569.tendsto_duhamelCov_ouRealDriftNeg`,
  `Papers.arxiv_2105_13569.tendsto_duhamelCov_mode`: real $2 \times 2$ OU drift matrix,
  complex-to-$2 \times 2$ drift action, stationary modal variance/covariance, coercivity,
  Lyapunov uniqueness, and Duhamel covariance convergence.
* `Papers.arxiv_2105_13569.modeExpMultiplier`,
  `Papers.arxiv_2105_13569.scalarDiscreteOUVar_modeExpSampling`,
  `Papers.arxiv_2105_13569.eulerMaruyamaStep_modalDrift`,
  `Papers.arxiv_2105_13569.variance_eulerMaruyamaGrid_mode_eq_scalarDiscreteOUVar`,
  `Papers.arxiv_2105_13569.tendsto_variance_eulerMaruyamaGrid_mode`,
  `Papers.arxiv_2105_13569.modeEulerMaruyamaFactor`,
  `Papers.arxiv_2105_13569.norm_sq_modeEulerMaruyamaFactor`,
  `Papers.arxiv_2105_13569.norm_modeEulerMaruyamaFactor_lt_one_iff`,
  `Papers.arxiv_2105_13569.exists_pos_step_norm_modeEulerMaruyamaFactor_lt_one`: exact
  exponential sampling and Euler–Maruyama modal variance bridges with rotating stability threshold.
* `Papers.arxiv_2105_13569.modeEulerMaruyamaMatrix`,
  `Papers.arxiv_2105_13569.modeEulerMaruyamaMatrix_mul_transpose`,
  `Papers.arxiv_2105_13569.modeEulerMaruyamaMatrix_pow_mul_transpose`,
  `Papers.arxiv_2105_13569.discreteOUCov_modeEulerMaruyamaMatrix`,
  `Papers.arxiv_2105_13569.tendsto_discreteOUCov_modeEulerMaruyamaMatrix`,
  `Papers.arxiv_2105_13569.existsUnique_stein_modeEulerMaruyamaMatrix`,
  `Papers.arxiv_2105_13569.stein_modeEulerMaruyamaMatrix_eq_iff`: rotating $2 \times 2$
  Euler–Maruyama transition matrix, discrete OU covariance, and discrete Stein uniqueness.
* `Papers.arxiv_2105_13569.complexOUStationaryMean`,
  `Papers.arxiv_2105_13569.complexOU_equilibrium`,
  `Papers.arxiv_2105_13569.complexOU_equilibrium_iff`,
  `Papers.arxiv_2105_13569.table2PeriodicForcing`,
  `Papers.arxiv_2105_13569.norm_table2PeriodicForcing`,
  `Papers.arxiv_2105_13569.table2PeriodicForcing_periodic`,
  `Papers.arxiv_2105_13569.norm_complexOUStationaryMean_table2PeriodicForcing`,
  `Papers.arxiv_2105_13569.integral_eulerMaruyamaGrid_mode_affine_succ`,
  `Papers.arxiv_2105_13569.integral_eulerMaruyamaGrid_mode_affine_uniform`,
  `Papers.arxiv_2105_13569.tendsto_integral_eulerMaruyamaGrid_mode_affine`: affine forcing
  complex equilibrium, Table 2 periodic GB forcing, and Euler–Maruyama expectation recurrence.
* `Papers.arxiv_2105_13569.oceanSystemDriftNeg`,
  `Papers.arxiv_2105_13569.oceanSystemNoiseCov`,
  `Papers.arxiv_2105_13569.stationaryOceanSystemCov`,
  `Papers.arxiv_2105_13569.posDef_oceanSystemDriftNeg_add_transpose`,
  `Papers.arxiv_2105_13569.generalLyapunovMap_oceanSystemDriftNeg_stationary`,
  `Papers.arxiv_2105_13569.existsUnique_generalLyapunovMap_oceanSystemDriftNeg`,
  `Papers.arxiv_2105_13569.generalLyapunovMap_oceanSystemDriftNeg_eq_iff`,
  `Papers.arxiv_2105_13569.tendsto_duhamelCov_oceanSystem`: block-diagonal multi-mode ocean
  spectrum drift/noise/covariance matrices, Lyapunov uniqueness, and Duhamel convergence.

## Source correspondence

In `superfloe_arXiv.tex`:
* Section 2.3 (`\eqref{eq:ofm}`, `\eqref{eq:ofmv}`, lines 300–315):
  `Papers.arxiv_2105_13569.ouRealDriftNeg`,
  `Papers.arxiv_2105_13569.neg_ouRealDriftNeg_mulVec_re_im`,
  `Papers.arxiv_2105_13569.stationaryModalVar`,
  `Papers.arxiv_2105_13569.stationaryModalCov`,
  `Papers.arxiv_2105_13569.generalLyapunovMap_ouRealDriftNeg_eq_iff`,
  `Papers.arxiv_2105_13569.tendsto_duhamelCov_ouRealDriftNeg`,
  `Papers.arxiv_2105_13569.complexOUStationaryMean`,
  `Papers.arxiv_2105_13569.complexOU_equilibrium`,
  `Papers.arxiv_2105_13569.oceanSystemDriftNeg`,
  `Papers.arxiv_2105_13569.oceanSystemNoiseCov`,
  `Papers.arxiv_2105_13569.stationaryOceanSystemCov`,
  `Papers.arxiv_2105_13569.posDef_oceanSystemDriftNeg_add_transpose`,
  `Papers.arxiv_2105_13569.generalLyapunovMap_oceanSystemDriftNeg_stationary`,
  `Papers.arxiv_2105_13569.existsUnique_generalLyapunovMap_oceanSystemDriftNeg`,
  `Papers.arxiv_2105_13569.tendsto_duhamelCov_oceanSystem`.
* Section 4 (``, line 526): `Papers.arxiv_2105_13569.modeExpMultiplier`,
  `Papers.arxiv_2105_13569.scalarDiscreteOUVar_modeExpSampling`,
  `Papers.arxiv_2105_13569.variance_eulerMaruyamaGrid_mode_eq_scalarDiscreteOUVar`,
  `Papers.arxiv_2105_13569.tendsto_variance_eulerMaruyamaGrid_mode`,
  `Papers.arxiv_2105_13569.modeEulerMaruyamaFactor`,
  `Papers.arxiv_2105_13569.norm_modeEulerMaruyamaFactor_lt_one_iff`,
  `Papers.arxiv_2105_13569.exists_pos_step_norm_modeEulerMaruyamaFactor_lt_one`,
  `Papers.arxiv_2105_13569.modeEulerMaruyamaMatrix`,
  `Papers.arxiv_2105_13569.discreteOUCov_modeEulerMaruyamaMatrix`,
  `Papers.arxiv_2105_13569.tendsto_discreteOUCov_modeEulerMaruyamaMatrix`,
  `Papers.arxiv_2105_13569.existsUnique_stein_modeEulerMaruyamaMatrix`,
  `Papers.arxiv_2105_13569.integral_eulerMaruyamaGrid_mode_affine_succ`,
  `Papers.arxiv_2105_13569.tendsto_integral_eulerMaruyamaGrid_mode_affine`.
* Appendix A Table 2 (``, line 860):
  `Papers.arxiv_2105_13569.table2PeriodicForcing`,
  `Papers.arxiv_2105_13569.norm_table2PeriodicForcing`,
  `Papers.arxiv_2105_13569.table2PeriodicForcing_periodic`,
  `Papers.arxiv_2105_13569.norm_complexOUStationaryMean_table2PeriodicForcing`.
-/

@[expose] public section

namespace Papers.arxiv_2105_13569

open Filter MeasureTheory TauCeti.Probability
open scoped Matrix NNReal RealInnerProductSpace Topology

/-! ### 1. Complex Ornstein–Uhlenbeck Modes and Real 2×2 Lyapunov Theory -/

/-- Negated real $2 \times 2$ OU drift matrix `[[d, φ], [-φ, d]]` for eigenvalue `-d + iφ`. -/
def ouRealDriftNeg (d φ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with | 0, 0 => d | 0, 1 => φ | 1, 0 => -φ | 1, 1 => d

/-- Definitional unfolding of `Papers.arxiv_2105_13569.ouRealDriftNeg`. -/
theorem ouRealDriftNeg_def (d φ : ℝ) :
    ouRealDriftNeg d φ =
      Matrix.of fun i j ↦ match i, j with | 0, 0 => d | 0, 1 => φ | 1, 0 => -φ | 1, 1 => d :=
  rfl

@[simp, grind =] theorem ouRealDriftNeg_00 (d φ : ℝ) : ouRealDriftNeg d φ 0 0 = d := rfl
@[simp, grind =] theorem ouRealDriftNeg_01 (d φ : ℝ) : ouRealDriftNeg d φ 0 1 = φ := rfl
@[simp, grind =] theorem ouRealDriftNeg_10 (d φ : ℝ) : ouRealDriftNeg d φ 1 0 = -φ := rfl
@[simp, grind =] theorem ouRealDriftNeg_11 (d φ : ℝ) : ouRealDriftNeg d φ 1 1 = d := rfl

/-- Complex-to-$2 \times 2$ real drift isomorphism bridging `(-d + iφ) z` in `\eqref{eq:ofm}`
to the real matrix action `-Papers.arxiv_2105_13569.ouRealDriftNeg d φ`. -/
theorem neg_ouRealDriftNeg_mulVec_re_im (d φ : ℝ) (z : ℂ) :
    (-ouRealDriftNeg d φ) *ᵥ ![z.re, z.im] =
      ![(((-d : ℝ) + Complex.I * φ) * z).re, (((-d : ℝ) + Complex.I * φ) * z).im] := by
  ext i
  fin_cases i
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private def ouSkewPart (φ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with | 0, 0 => 0 | 0, 1 => φ | 1, 0 => -φ | 1, 1 => 0

private lemma ouSkewPart_transpose_eq_neg (φ : ℝ) : (ouSkewPart φ)ᵀ = -ouSkewPart φ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [ouSkewPart]

private lemma ouRealDriftNeg_eq_skew_add_smul_one (d φ : ℝ) :
    ouRealDriftNeg d φ = ouSkewPart φ + d • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [ouSkewPart]

/-- Symmetric part of `Papers.arxiv_2105_13569.ouRealDriftNeg d φ`:
`L + Lᵀ = (2 * d) • 1`. -/
theorem ouRealDriftNeg_add_transpose (d φ : ℝ) :
    ouRealDriftNeg d φ + (ouRealDriftNeg d φ)ᵀ = (2 * d) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [two_mul]

/-- Stationary scalar modal variance `σ² / (2 * d)` of an Ornstein–Uhlenbeck mode. -/
noncomputable def stationaryModalVar (d σ : ℝ) : ℝ := σ ^ 2 / (2 * d)

/-- Definitional unfolding of `Papers.arxiv_2105_13569.stationaryModalVar`. -/
theorem stationaryModalVar_def (d σ : ℝ) : stationaryModalVar d σ = σ ^ 2 / (2 * d) := rfl

/-- Nonnegativity of `Papers.arxiv_2105_13569.stationaryModalVar` whenever `0 ≤ d`. -/
theorem stationaryModalVar_nonneg {d : ℝ} (hd : 0 ≤ d) (σ : ℝ) :
    0 ≤ stationaryModalVar d σ := by rw [stationaryModalVar_def]; positivity

/-- Stationary real $2 \times 2$ modal covariance matrix `(σ² / (2 * d)) • 1`. -/
noncomputable def stationaryModalCov (d σ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (stationaryModalVar d σ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)

/-- Definitional unfolding of `Papers.arxiv_2105_13569.stationaryModalCov`. -/
theorem stationaryModalCov_def (d σ : ℝ) :
    stationaryModalCov d σ = (stationaryModalVar d σ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := rfl

/-- Positive definiteness of `ouRealDriftNeg d φ + (ouRealDriftNeg d φ)ᵀ` for `0 < d`. -/
theorem posDef_ouRealDriftNeg_add_transpose {d : ℝ} (hd : 0 < d) (φ : ℝ) :
    (ouRealDriftNeg d φ + (ouRealDriftNeg d φ)ᵀ).PosDef := by
  rw [ouRealDriftNeg_add_transpose]; exact Matrix.PosDef.one.smul (by linarith)

/-- Exact continuous-time Lyapunov equation satisfied by
`Papers.arxiv_2105_13569.stationaryModalCov` for any `d ≠ 0` and `φ : ℝ`. -/
theorem generalLyapunovMap_ouRealDriftNeg_stationaryModalCov {d : ℝ} (hd : d ≠ 0) (φ σ : ℝ) :
    Matrix.generalLyapunovMap (ouRealDriftNeg d φ) (stationaryModalCov d σ) =
      (σ ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  rw [stationaryModalCov_def, ouRealDriftNeg_eq_skew_add_smul_one,
    Matrix.generalLyapunovMap_add_smul_one_of_skew (ouSkewPart_transpose_eq_neg φ)]
  simp only [Matrix.generalLyapunovMap_apply, Matrix.transpose_smul, Matrix.transpose_one,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, ← add_smul, stationaryModalVar_def]
  congr 1; field_simp [hd]; ring

/-- Existence and uniqueness of solutions to
`Matrix.generalLyapunovMap (ouRealDriftNeg d φ) S = Q` for `0 < d`. -/
theorem existsUnique_generalLyapunovMap_ouRealDriftNeg {d : ℝ} (hd : 0 < d) (φ : ℝ)
    (Q : Matrix (Fin 2) (Fin 2) ℝ) :
    ∃! S : Matrix (Fin 2) (Fin 2) ℝ, Matrix.generalLyapunovMap (ouRealDriftNeg d φ) S = Q :=
  Matrix.existsUnique_generalLyapunovMap_of_posDef_add_transpose
    (posDef_ouRealDriftNeg_add_transpose hd φ) Q

/-- Uniqueness characterization of `Papers.arxiv_2105_13569.stationaryModalCov` via
`Matrix.generalLyapunovMap` for `0 < d` and any `φ : ℝ`. -/
theorem generalLyapunovMap_ouRealDriftNeg_eq_iff {d : ℝ} (hd : 0 < d) (φ σ : ℝ)
    (S : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix.generalLyapunovMap (ouRealDriftNeg d φ) S =
      (σ ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ↔ S = stationaryModalCov d σ := by
  have hS0 := generalLyapunovMap_ouRealDriftNeg_stationaryModalCov hd.ne' φ σ
  have hExp := Matrix.tendsto_exp_neg_smul_atTop_of_posDef_add_transpose
    (posDef_ouRealDriftNeg_add_transpose hd φ)
  exact ⟨fun hS ↦ Matrix.eq_of_generalLyapunovMap_eq_of_tendsto_exp hS hS0 hExp,
    fun hS ↦ hS ▸ hS0⟩

/-- Exponential convergence of `Matrix.duhamelCov` to
`Papers.arxiv_2105_13569.stationaryModalCov d σ` as `t → ∞` whenever `0 < d`. -/
theorem tendsto_duhamelCov_ouRealDriftNeg {d : ℝ} (hd : 0 < d) (φ σ : ℝ) :
    Tendsto (Matrix.duhamelCov (ouRealDriftNeg d φ) ((σ ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)))
      atTop (𝓝 (stationaryModalCov d σ)) :=
  Matrix.tendsto_duhamelCov_of_generalLyapunovMap_eq
    (generalLyapunovMap_ouRealDriftNeg_stationaryModalCov hd.ne' φ σ)
    (Matrix.tendsto_exp_neg_smul_atTop_of_posDef_add_transpose
      (posDef_ouRealDriftNeg_add_transpose hd φ))

/-- Convergence of `Matrix.duhamelCov` for any `Papers.arxiv_2105_13569.IsDampedOceanMode`
to its stationary covariance. -/
theorem tendsto_duhamelCov_mode (m : OceanModeSpec) [hm : IsDampedOceanMode m] :
    Tendsto (Matrix.duhamelCov (ouRealDriftNeg m.damping m.phaseSpeed)
      ((m.noiseAmp ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)))
      atTop (𝓝 (stationaryModalCov m.damping m.noiseAmp)) :=
  tendsto_duhamelCov_ouRealDriftNeg hm.damping_pos m.phaseSpeed m.noiseAmp

/-! ### 2. Discrete-Time Exponential Sampling and Euler–Maruyama Modal Variance Bridges -/

/-- Complex exact-sampling multiplier `exp ((-d + iφ) * Δt)` over step size `Δt ≥ 0`. -/
noncomputable def modeExpMultiplier (m : OceanModeSpec) (Δt : ℝ≥0) : ℂ :=
  Complex.exp ((((-m.damping : ℝ) : ℂ) + Complex.I * (m.phaseSpeed : ℂ)) * (Δt : ℝ))

/-- Definitional unfolding of `Papers.arxiv_2105_13569.modeExpMultiplier`. -/
theorem modeExpMultiplier_def (m : OceanModeSpec) (Δt : ℝ≥0) :
    modeExpMultiplier m Δt =
      Complex.exp ((((-m.damping : ℝ) : ℂ) + Complex.I * (m.phaseSpeed : ℂ)) * (Δt : ℝ)) := rfl

/-- Exact modulus `exp (-m.damping * Δt)` of `Papers.arxiv_2105_13569.modeExpMultiplier`. -/
@[simp, grind =]
theorem norm_modeExpMultiplier (m : OceanModeSpec) (Δt : ℝ≥0) :
    ‖modeExpMultiplier m Δt‖ = Real.exp (-m.damping * (Δt : ℝ)) := by
  rw [modeExpMultiplier_def, Complex.norm_exp]; congr 1
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, sub_zero, zero_mul, add_zero]

/-- Strict contraction `‖modeExpMultiplier m Δt‖ < 1` for a damped ocean mode and `0 < Δt`. -/
theorem norm_modeExpMultiplier_lt_one (m : OceanModeSpec) [hm : IsDampedOceanMode m]
    {Δt : ℝ≥0} (hΔt : 0 < Δt) : ‖modeExpMultiplier m Δt‖ < 1 := by
  rw [norm_modeExpMultiplier, Real.exp_lt_one_iff]
  exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr hm.damping_pos) hΔt

/-- **Exact exponential-sampling modal bridge**: sampling a damped mode at period `Δt > 0` yields
`ProbabilityTheory.scalarDiscreteOUVar` matching `ProbabilityTheory.ouCovarianceOp` at `n • Δt`
and converging to `Papers.arxiv_2105_13569.stationaryModalVar m.damping m.noiseAmp`. -/
theorem scalarDiscreteOUVar_modeExpSampling (m : OceanModeSpec) [hm : IsDampedOceanMode m]
    {Δt : ℝ≥0} (hΔt : 0 < Δt) (n : ℕ) :
    let T := (TauCeti.Semigroups.StronglyContinuousSemigroup.id ℝ).expShift m.damping
    let R := (m.noiseAmp ^ 2) • ContinuousLinearMap.id ℝ ℝ
    let g : ℂ := modeExpMultiplier m Δt
    let σsq : ℝ := ProbabilityTheory.ouCovarianceOp T R Δt 1
    ProbabilityTheory.scalarDiscreteOUVar g σsq n =
      ProbabilityTheory.ouCovarianceOp T R (n • Δt) 1 ∧
      σsq / (1 - ‖g‖ ^ 2) = stationaryModalVar m.damping m.noiseAmp ∧
      Tendsto (ProbabilityTheory.scalarDiscreteOUVar g σsq) atTop
        (𝓝 (stationaryModalVar m.damping m.noiseAmp)) := by
  intro T R g σsq
  have hbridge := ProbabilityTheory.scalarDiscreteOUVar_exp_sampling_eq_ouCovarianceOp
    hm.damping_pos m.noiseAmp hΔt n
  have hg_real : ‖g‖ = ‖(Real.exp (-m.damping * (Δt : ℝ)) : ℂ)‖ := by
    rw [norm_modeExpMultiplier, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
  have hvar_eq : ProbabilityTheory.scalarDiscreteOUVar g σsq n =
      ProbabilityTheory.scalarDiscreteOUVar (Real.exp (-m.damping * (Δt : ℝ)) : ℂ) σsq n := by
    simp only [ProbabilityTheory.scalarDiscreteOUVar_def, hg_real]
  have hstat_eq : ProbabilityTheory.stationaryOUCovarianceOp T R 1 =
      stationaryModalVar m.damping m.noiseAmp := by
    dsimp [T, R]
    rw [ProbabilityTheory.stationaryOUCovarianceOp_expShift_id_real hm.damping_pos m.noiseAmp,
      smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, mul_one, stationaryModalVar_def]
  have hlim_ratio : σsq / (1 - ‖g‖ ^ 2) = stationaryModalVar m.damping m.noiseAmp := by
    rw [hg_real, hbridge.2, hstat_eq]
  have htend := ProbabilityTheory.tendsto_scalarDiscreteOUVar_atTop
    (norm_modeExpMultiplier_lt_one m hΔt) σsq
  rw [hlim_ratio] at htend
  exact ⟨hvar_eq.trans hbridge.1, hlim_ratio, htend⟩

/-- Single Euler–Maruyama update for linear damping `-d` and constant volatility `σ`. -/
theorem eulerMaruyamaStep_modalDrift (d σ x dt dw : ℝ) :
    ProbabilityTheory.eulerMaruyamaStep (fun y ↦ -d * y) (fun _ ↦ σ) x dt dw =
      (1 - d * dt) * x + σ * dw := by rw [ProbabilityTheory.eulerMaruyamaStep_apply]; ring

/-- **Euler–Maruyama modal variance decomposition**: on a uniform grid `k ↦ k • h` (`h > 0`,
`m.damping * h ≠ 2`), the Euler–Maruyama variance splits into the decaying initial variance plus
`ProbabilityTheory.scalarDiscreteOUVar` with multiplier `1 - m.damping * h`. -/
theorem variance_eulerMaruyamaGrid_mode_eq_scalarDiscreteOUVar {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {ξ : Ω → ℝ}
    (m : OceanModeSpec) [hm : IsDampedOceanMode m] {h : ℝ≥0} (hh : 0 < h)
    (hstab : m.damping * (h : ℝ) ≠ 2) (hW : IsFilteredPreBrownianReal ℱ W P)
    (hξm : StronglyMeasurable[ℱ 0] ξ) (hξ₂ : MemLp ξ 2 P) (n : ℕ) :
    ProbabilityTheory.variance (ProbabilityTheory.eulerMaruyamaGrid (fun y ↦ -m.damping * y)
      (fun _ ↦ m.noiseAmp) (fun k ↦ k • h) W ξ n) P =
      (1 - m.damping * (h : ℝ)) ^ (2 * n) * ProbabilityTheory.variance ξ P +
        ProbabilityTheory.scalarDiscreteOUVar ((1 - m.damping * (h : ℝ) : ℝ) : ℂ)
          (m.noiseAmp ^ 2 * (h : ℝ)) n := by
  have hγ : m.damping ≠ 0 := hm.damping_pos.ne'
  have hh_pos : (0 : ℝ) < (h : ℝ) := NNReal.coe_pos.mpr hh
  have hgnorm : ‖((1 - m.damping * (h : ℝ) : ℝ) : ℂ)‖ = |1 - m.damping * (h : ℝ)| := by
    rw [Complex.norm_real, Real.norm_eq_abs]
  have hne : ‖((1 - m.damping * (h : ℝ) : ℝ) : ℂ)‖ ≠ 1 := by
    rw [hgnorm]; intro habs
    rcases (abs_eq zero_le_one).mp habs with h1 | hm1
    · exact (mul_eq_zero.mp (by linarith : m.damping * (h : ℝ) = 0)).elim hγ hh_pos.ne'
    · exact hstab (by linarith)
  rw [ProbabilityTheory.variance_eulerMaruyamaGrid_linear_uniform
      m.noiseAmp hh hγ hstab hW hξm hξ₂ n,
    ProbabilityTheory.scalarDiscreteOUVar_eq hne, hgnorm, sq_abs, pow_mul, pow_mul, sq_abs]

/-- **Euler–Maruyama asymptotic modal variance and discretization inflation**: for `0 < h` and
`m.damping * h < 2`, the Euler–Maruyama variance converges to `σ² / (2d - d² h)`, dominating
`Papers.arxiv_2105_13569.stationaryModalVar d σ`. -/
theorem tendsto_variance_eulerMaruyamaGrid_mode {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {ξ : Ω → ℝ}
    (m : OceanModeSpec) [hm : IsDampedOceanMode m] {h : ℝ≥0} (hh : 0 < h)
    (hgh_lt : m.damping * (h : ℝ) < 2) (hW : IsFilteredPreBrownianReal ℱ W P)
    (hξm : StronglyMeasurable[ℱ 0] ξ) (hξ₂ : MemLp ξ 2 P) :
    Tendsto (fun n ↦ ProbabilityTheory.variance (ProbabilityTheory.eulerMaruyamaGrid
      (fun y ↦ -m.damping * y) (fun _ ↦ m.noiseAmp) (fun k ↦ k • h) W ξ n) P) atTop
      (𝓝 (m.noiseAmp ^ 2 / (2 * m.damping - m.damping ^ 2 * (h : ℝ)))) ∧
      stationaryModalVar m.damping m.noiseAmp ≤
        m.noiseAmp ^ 2 / (2 * m.damping - m.damping ^ 2 * (h : ℝ)) := by
  have hh_pos : (0 : ℝ) < (h : ℝ) := NNReal.coe_pos.mpr hh
  have hconv := ProbabilityTheory.tendsto_variance_eulerMaruyamaGrid_linear_uniform
    m.noiseAmp hh (mul_pos hm.damping_pos hh_pos) hgh_lt hW hξm hξ₂
  have hden_em : 0 < 2 * m.damping - m.damping ^ 2 * (h : ℝ) := by
    nlinarith [mul_pos hm.damping_pos (sub_pos.mpr hgh_lt)]
  have hle_den : 2 * m.damping - m.damping ^ 2 * (h : ℝ) ≤ 2 * m.damping := by
    nlinarith [mul_nonneg (sq_nonneg m.damping) hh_pos.le]
  rw [stationaryModalVar_def]
  exact ⟨hconv, div_le_div_of_nonneg_left (sq_nonneg m.noiseAmp) hden_em hle_den⟩

/-- Complex one-step Euler–Maruyama factor `1 + (-d + iφ) * h` for a rotating ocean mode. -/
noncomputable def modeEulerMaruyamaFactor (m : OceanModeSpec) (h : ℝ) : ℂ :=
  1 + ((((-m.damping : ℝ) : ℂ) + Complex.I * (m.phaseSpeed : ℂ)) * (h : ℂ))

/-- Definitional unfolding of `Papers.arxiv_2105_13569.modeEulerMaruyamaFactor`. -/
theorem modeEulerMaruyamaFactor_def (m : OceanModeSpec) (h : ℝ) :
    modeEulerMaruyamaFactor m h =
      1 + ((((-m.damping : ℝ) : ℂ) + Complex.I * (m.phaseSpeed : ℂ)) * (h : ℂ)) := rfl

/-- Exact squared modulus `(1 - d * h)² + (φ * h)²` of
`Papers.arxiv_2105_13569.modeEulerMaruyamaFactor`. -/
theorem norm_sq_modeEulerMaruyamaFactor (m : OceanModeSpec) (h : ℝ) :
    ‖modeEulerMaruyamaFactor m h‖ ^ 2 = (1 - m.damping * h) ^ 2 + (m.phaseSpeed * h) ^ 2 := by
  rw [modeEulerMaruyamaFactor_def, Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, Complex.add_im, Complex.one_im, Complex.mul_im]
  ring

/-- **Rotating Euler–Maruyama stability threshold**: for any `h > 0`, `‖1 + (-d + iφ)h‖ < 1` if
and only if `(d² + φ²) h < 2d`. -/
theorem norm_modeEulerMaruyamaFactor_lt_one_iff (m : OceanModeSpec) {h : ℝ} (hh : 0 < h) :
    ‖modeEulerMaruyamaFactor m h‖ < 1 ↔
      (m.damping ^ 2 + m.phaseSpeed ^ 2) * h < 2 * m.damping := by
  have hsq : ‖modeEulerMaruyamaFactor m h‖ < 1 ↔ ‖modeEulerMaruyamaFactor m h‖ ^ 2 < 1 :=
    ⟨fun _ ↦ by nlinarith [norm_nonneg (modeEulerMaruyamaFactor m h)],
      fun _ ↦ by nlinarith [norm_nonneg (modeEulerMaruyamaFactor m h)]⟩
  rw [hsq, norm_sq_modeEulerMaruyamaFactor]
  have hid : (1 - m.damping * h) ^ 2 + (m.phaseSpeed * h) ^ 2 - 1 =
      h * ((m.damping ^ 2 + m.phaseSpeed ^ 2) * h - 2 * m.damping) := by ring
  constructor
  · intro hlt
    have hsub := (mul_neg_iff.mp (by linarith :
      h * ((m.damping ^ 2 + m.phaseSpeed ^ 2) * h - 2 * m.damping) < 0)).elim
      (fun ⟨_, h2⟩ ↦ h2) (fun ⟨h1, _⟩ ↦ absurd hh (not_lt.mpr h1.le))
    linarith
  · intro hlt; have hneg := mul_neg_of_pos_of_neg hh (sub_neg.mpr hlt); linarith

/-- Every damped ocean mode admits a positive Euler–Maruyama contractive step `0 < h`. -/
theorem exists_pos_step_norm_modeEulerMaruyamaFactor_lt_one (m : OceanModeSpec)
    [hm : IsDampedOceanMode m] :
    ∃ h : ℝ, 0 < h ∧ ∀ h' : ℝ, 0 < h' → h' ≤ h → ‖modeEulerMaruyamaFactor m h'‖ < 1 := by
  have hd : 0 < m.damping := hm.damping_pos
  have hden : 0 < m.damping ^ 2 + m.phaseSpeed ^ 2 := by positivity
  refine ⟨m.damping / (m.damping ^ 2 + m.phaseSpeed ^ 2), div_pos hd hden,
    fun h' hh' hle ↦ (norm_modeEulerMaruyamaFactor_lt_one_iff m hh').mpr ?_⟩
  have hle' := mul_le_mul_of_nonneg_left hle hden.le
  rw [mul_div_cancel₀ m.damping hden.ne'] at hle'
  linarith

/-! ### 3. Rotating 2×2 Euler–Maruyama Transition Matrix and Discrete Stein Theory -/

/-- Real $2 \times 2$ Euler–Maruyama one-step transition matrix
`I - h • ouRealDriftNeg m.damping m.phaseSpeed` representing complex multiplication by
`modeEulerMaruyamaFactor m h` in `\eqref{eq:ofm}`. -/
def modeEulerMaruyamaMatrix (m : OceanModeSpec) (h : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (1 : Matrix (Fin 2) (Fin 2) ℝ) - h • ouRealDriftNeg m.damping m.phaseSpeed

/-- Definitional unfolding of `Papers.arxiv_2105_13569.modeEulerMaruyamaMatrix`. -/
theorem modeEulerMaruyamaMatrix_def (m : OceanModeSpec) (h : ℝ) :
    modeEulerMaruyamaMatrix m h =
      (1 : Matrix (Fin 2) (Fin 2) ℝ) - h • ouRealDriftNeg m.damping m.phaseSpeed := rfl

private lemma modeEulerMaruyamaMatrix_transpose_mul (m : OceanModeSpec) (h : ℝ) :
    (modeEulerMaruyamaMatrix m h)ᵀ * modeEulerMaruyamaMatrix m h =
      (‖modeEulerMaruyamaFactor m h‖ ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  rw [norm_sq_modeEulerMaruyamaFactor]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [modeEulerMaruyamaMatrix_def, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- Gram identity `G * Gᵀ = ‖modeEulerMaruyamaFactor m h‖² • 1` for the rotating $2 \times 2$
Euler–Maruyama matrix `G = modeEulerMaruyamaMatrix m h`. -/
theorem modeEulerMaruyamaMatrix_mul_transpose (m : OceanModeSpec) (h : ℝ) :
    modeEulerMaruyamaMatrix m h * (modeEulerMaruyamaMatrix m h)ᵀ =
      (‖modeEulerMaruyamaFactor m h‖ ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  rw [norm_sq_modeEulerMaruyamaFactor]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [modeEulerMaruyamaMatrix_def, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- Power Gram identity `G ^ k * (G ^ k)ᵀ = ‖modeEulerMaruyamaFactor m h‖ ^ (2 * k) • 1` for
the rotating $2 \times 2$ Euler–Maruyama transition matrix. -/
theorem modeEulerMaruyamaMatrix_pow_mul_transpose (m : OceanModeSpec) (h : ℝ) (k : ℕ) :
    modeEulerMaruyamaMatrix m h ^ k * (modeEulerMaruyamaMatrix m h ^ k)ᵀ =
      (‖modeEulerMaruyamaFactor m h‖ ^ (2 * k)) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Matrix.transpose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc (modeEulerMaruyamaMatrix m h),
      modeEulerMaruyamaMatrix_mul_transpose, Matrix.smul_mul, Matrix.one_mul,
      Matrix.mul_smul, ih, smul_smul, Nat.mul_succ, pow_add,
      mul_comm (‖modeEulerMaruyamaFactor m h‖ ^ 2)]

/-- Exact diagonal identity for the $n$-step discrete OU covariance of the rotating $2 \times 2$
Euler–Maruyama transition matrix `modeEulerMaruyamaMatrix m h`. -/
theorem discreteOUCov_modeEulerMaruyamaMatrix (m : OceanModeSpec) (h : ℝ) (n : ℕ) :
    Matrix.discreteOUCov (modeEulerMaruyamaMatrix m h)
        ((h * m.noiseAmp ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) n =
      (ProbabilityTheory.scalarDiscreteOUVar (modeEulerMaruyamaFactor m h)
        (h * m.noiseAmp ^ 2) n) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  rw [Matrix.discreteOUCov_def, ProbabilityTheory.scalarDiscreteOUVar_def, Finset.sum_smul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_smul, Matrix.mul_one,
    Matrix.smul_mul, modeEulerMaruyamaMatrix_pow_mul_transpose, smul_smul, mul_comm]

/-- Convergence of the discrete OU covariance matrix of the rotating $2 \times 2$ Euler–Maruyama
scheme under the rotating stability threshold `(d² + φ²) h < 2 d`. -/
theorem tendsto_discreteOUCov_modeEulerMaruyamaMatrix (m : OceanModeSpec)
    [hm : IsDampedOceanMode m] {h : ℝ} (hh : 0 < h)
    (hstab : (m.damping ^ 2 + m.phaseSpeed ^ 2) * h < 2 * m.damping) :
    Tendsto (Matrix.discreteOUCov (modeEulerMaruyamaMatrix m h)
        ((h * m.noiseAmp ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ))) atTop
      (𝓝 ((m.noiseAmp ^ 2 / (2 * m.damping - (m.damping ^ 2 + m.phaseSpeed ^ 2) * h)) •
        (1 : Matrix (Fin 2) (Fin 2) ℝ))) := by
  have _ := hm.damping_pos
  have hg_lt : ‖modeEulerMaruyamaFactor m h‖ < 1 :=
    (norm_modeEulerMaruyamaFactor_lt_one_iff m hh).mpr hstab
  have htend := ProbabilityTheory.tendsto_scalarDiscreteOUVar_atTop hg_lt (h * m.noiseAmp ^ 2)
  have hden_pos : 0 < 2 * m.damping - (m.damping ^ 2 + m.phaseSpeed ^ 2) * h :=
    sub_pos.mpr hstab
  have hlim_eq : h * m.noiseAmp ^ 2 / (1 - ‖modeEulerMaruyamaFactor m h‖ ^ 2) =
      m.noiseAmp ^ 2 / (2 * m.damping - (m.damping ^ 2 + m.phaseSpeed ^ 2) * h) := by
    rw [norm_sq_modeEulerMaruyamaFactor]
    have hfac : 1 - ((1 - m.damping * h) ^ 2 + (m.phaseSpeed * h) ^ 2) =
        h * (2 * m.damping - (m.damping ^ 2 + m.phaseSpeed ^ 2) * h) := by ring
    rw [hfac]
    field_simp [hh.ne', hden_pos.ne']
  rw [hlim_eq] at htend
  exact (htend.smul tendsto_const_nhds).congr fun n ↦
    (discreteOUCov_modeEulerMaruyamaMatrix m h n).symm

section RotatingStein

open scoped Matrix.Norms.L2Operator

private lemma norm_modeEulerMaruyamaMatrix_le (m : OceanModeSpec) (h : ℝ) :
    ‖modeEulerMaruyamaMatrix m h‖ ≤ ‖modeEulerMaruyamaFactor m h‖ := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
  have hnorm_eq : ∀ y : EuclideanSpace ℝ (Fin 2), ‖y‖ ^ 2 = y.ofLp ⬝ᵥ y.ofLp := fun y ↦ by
    rw [EuclideanSpace.norm_sq_eq, dotProduct]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs, sq]
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp ?_
  rw [hnorm_eq, Matrix.ofLp_toEuclideanCLM, mul_pow, hnorm_eq, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, modeEulerMaruyamaMatrix_transpose_mul,
    Matrix.smul_mulVec, Matrix.one_mulVec, smul_dotProduct, smul_eq_mul]

/-- Existence and uniqueness for the discrete Stein equation of the rotating $2 \times 2$
Euler–Maruyama matrix under `(d² + φ²) h < 2 d`. -/
theorem existsUnique_stein_modeEulerMaruyamaMatrix (m : OceanModeSpec)
    [hm : IsDampedOceanMode m] {h : ℝ} (hh : 0 < h)
    (hstab : (m.damping ^ 2 + m.phaseSpeed ^ 2) * h < 2 * m.damping) :
    ∃! S : Matrix (Fin 2) (Fin 2) ℝ,
      S - modeEulerMaruyamaMatrix m h * S * (modeEulerMaruyamaMatrix m h)ᵀ =
        (h * m.noiseAmp ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  have _ := hm.damping_pos
  have hG_lt : ‖modeEulerMaruyamaMatrix m h‖ < 1 :=
    (norm_modeEulerMaruyamaMatrix_le m h).trans_lt
      ((norm_modeEulerMaruyamaFactor_lt_one_iff m hh).mpr hstab)
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.existsUnique_stein_eq_of_norm_lt_one
      ((h * m.noiseAmp ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) hG_lt

/-- Explicit closed-form characterization of the unique discrete Stein solution for the rotating
$2 \times 2$ Euler–Maruyama matrix under `(d² + φ²) h < 2 d`. -/
theorem stein_modeEulerMaruyamaMatrix_eq_iff (m : OceanModeSpec)
    [hm : IsDampedOceanMode m] {h : ℝ} (hh : 0 < h)
    (hstab : (m.damping ^ 2 + m.phaseSpeed ^ 2) * h < 2 * m.damping)
    (S : Matrix (Fin 2) (Fin 2) ℝ) :
    S - modeEulerMaruyamaMatrix m h * S * (modeEulerMaruyamaMatrix m h)ᵀ =
        (h * m.noiseAmp ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ↔
      S = (m.noiseAmp ^ 2 / (2 * m.damping - (m.damping ^ 2 + m.phaseSpeed ^ 2) * h)) •
        (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  set S₀ : Matrix (Fin 2) (Fin 2) ℝ :=
    (m.noiseAmp ^ 2 / (2 * m.damping - (m.damping ^ 2 + m.phaseSpeed ^ 2) * h)) •
      (1 : Matrix (Fin 2) (Fin 2) ℝ)
  have hden_pos : 0 < 2 * m.damping - (m.damping ^ 2 + m.phaseSpeed ^ 2) * h :=
    sub_pos.mpr hstab
  have hS₀ : S₀ - modeEulerMaruyamaMatrix m h * S₀ * (modeEulerMaruyamaMatrix m h)ᵀ =
      (h * m.noiseAmp ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    dsimp [S₀]
    rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, modeEulerMaruyamaMatrix_mul_transpose,
      smul_smul, ← sub_smul, norm_sq_modeEulerMaruyamaFactor]
    congr 1
    field_simp [hden_pos.ne']
    ring
  obtain ⟨_, _, huniq⟩ := existsUnique_stein_modeEulerMaruyamaMatrix m hh hstab
  exact ⟨fun hS ↦ (huniq S hS).trans (huniq S₀ hS₀).symm, fun hS ↦ hS ▸ hS₀⟩

end RotatingStein

/-! ### 4. Affine Deterministic Forcing Equilibrium and Euler–Maruyama Mean Convergence -/

/-- Stationary complex equilibrium mean `f / (d - i φ)` of the forced ocean mode
`d û = ((-d + i φ) û + f) dt + σ dW` in `\eqref{eq:ofm}`. -/
noncomputable def complexOUStationaryMean (d φ : ℝ) (f : ℂ) : ℂ :=
  f / ((d : ℂ) - Complex.I * (φ : ℂ))

/-- Definitional unfolding of `Papers.arxiv_2105_13569.complexOUStationaryMean`. -/
theorem complexOUStationaryMean_def (d φ : ℝ) (f : ℂ) :
    complexOUStationaryMean d φ f = f / ((d : ℂ) - Complex.I * (φ : ℂ)) := rfl

private lemma complexOU_denom_ne_zero {d : ℝ} (hd : 0 < d) (φ : ℝ) :
    (d : ℂ) - Complex.I * (φ : ℂ) ≠ 0 := fun h ↦ by
  have hre := congrArg Complex.re h
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_im, zero_mul, mul_zero, sub_self, sub_zero, Complex.zero_re] at hre
  exact hd.ne' hre

/-- Deterministic equilibrium identity `((-d + i φ) * complexOUStationaryMean d φ f + f = 0)`
for `\eqref{eq:ofm}` whenever `0 < d`. -/
theorem complexOU_equilibrium {d : ℝ} (hd : 0 < d) (φ : ℝ) (f : ℂ) :
    (((-d : ℝ) : ℂ) + Complex.I * (φ : ℂ)) * complexOUStationaryMean d φ f + f = 0 := by
  have hden := complexOU_denom_ne_zero hd φ
  have hneg : ((-d : ℝ) : ℂ) + Complex.I * (φ : ℂ) = -((d : ℂ) - Complex.I * (φ : ℂ)) := by
    push_cast; ring
  rw [complexOUStationaryMean_def, hneg, neg_mul, mul_div_cancel₀ _ hden, neg_add_cancel]

/-- Uniqueness characterization of `Papers.arxiv_2105_13569.complexOUStationaryMean` as the
unique zero of the affine complex drift `((-d + i φ) * z + f = 0)` for `0 < d`. -/
theorem complexOU_equilibrium_iff {d : ℝ} (hd : 0 < d) (φ : ℝ) (f z : ℂ) :
    (((-d : ℝ) : ℂ) + Complex.I * (φ : ℂ)) * z + f = 0 ↔
      z = complexOUStationaryMean d φ f := by
  have hden := complexOU_denom_ne_zero hd φ
  have hneg : ((-d : ℝ) : ℂ) + Complex.I * (φ : ℂ) = -((d : ℂ) - Complex.I * (φ : ℂ)) := by
    push_cast; ring
  rw [complexOUStationaryMean_def, hneg, neg_mul, neg_add_eq_zero, eq_div_iff hden, mul_comm,
    eq_comm]

/-- Table 2 time-periodic deterministic geophysically balanced (GB) ocean forcing
$f_{\mathbf{k},\zeta}(t) = 0.1 \exp(i \frac{2\pi}{14} t)$ (Appendix A, line 860). -/
noncomputable def table2PeriodicForcing (t : ℝ) : ℂ :=
  ((1 / 10 : ℝ) : ℂ) * Complex.exp (Complex.I * (((2 * Real.pi / 14 : ℝ) * t : ℝ) : ℂ))

/-- Definitional unfolding of `Papers.arxiv_2105_13569.table2PeriodicForcing`. -/
theorem table2PeriodicForcing_def (t : ℝ) :
    table2PeriodicForcing t =
      ((1 / 10 : ℝ) : ℂ) * Complex.exp (Complex.I * (((2 * Real.pi / 14 : ℝ) * t : ℝ) : ℂ)) :=
  rfl

/-- Constant modulus `‖table2PeriodicForcing t‖ = 1 / 10` for all `t : ℝ`. -/
@[simp, grind =]
theorem norm_table2PeriodicForcing (t : ℝ) : ‖table2PeriodicForcing t‖ = 1 / 10 := by
  rw [table2PeriodicForcing_def, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by norm_num),
    mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]

/-- Exact period `14` of `Papers.arxiv_2105_13569.table2PeriodicForcing`. -/
theorem table2PeriodicForcing_periodic (t : ℝ) :
    table2PeriodicForcing (t + 14) = table2PeriodicForcing t := by
  rw [table2PeriodicForcing_def, table2PeriodicForcing_def]
  have hshift :
      Complex.I * (((2 * Real.pi / 14 : ℝ) * (t + 14) : ℝ) : ℂ) =
        Complex.I * (((2 * Real.pi / 14 : ℝ) * t : ℝ) : ℂ) +
          2 * (Real.pi : ℂ) * Complex.I := by
    push_cast; ring
  rw [hshift, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

/-- Exact instantaneous quasi-stationary equilibrium amplitude
`(1 / 10) / √(d² + φ²)` for `Papers.arxiv_2105_13569.table2PeriodicForcing t`
under `0 < d`. -/
theorem norm_complexOUStationaryMean_table2PeriodicForcing {d : ℝ} (hd : 0 < d) (φ t : ℝ) :
    ‖complexOUStationaryMean d φ (table2PeriodicForcing t)‖ =
      (1 / 10) / Real.sqrt (d ^ 2 + φ ^ 2) := by
  have hden_ne : ‖(d : ℂ) - Complex.I * (φ : ℂ)‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (complexOU_denom_ne_zero hd φ)
  have hden : ‖(d : ℂ) - Complex.I * (φ : ℂ)‖ = Real.sqrt (d ^ 2 + φ ^ 2) := by
    rw [Complex.norm_eq_sqrt_sq_add_sq]
    congr 1
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, zero_mul, mul_zero, sub_self, sub_zero, Complex.sub_im, Complex.mul_im,
      one_mul, zero_sub]
    ring
  rw [complexOUStationaryMean_def, Complex.norm_div, norm_table2PeriodicForcing]
  exact div_eq_div_iff hden_ne (hden ▸ hden_ne) |>.mpr (by rw [hden])

/-- One-step Euler–Maruyama mean recurrence for an ocean mode with affine forcing
`x ↦ -m.damping * x + c` on a nondecreasing time grid `τ`. -/
theorem integral_eulerMaruyamaGrid_mode_affine_succ {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {τ : ℕ → ℝ≥0} {N n : ℕ}
    {ξ : Ω → ℝ} (m : OceanModeSpec) (c : ℝ) (hτ : MonotoneOn τ (Set.Iic N))
    (hW : IsFilteredPreBrownianReal ℱ W P) (hξm : StronglyMeasurable[ℱ (τ 0)] ξ)
    (hξ₂ : MemLp ξ 2 P) (hn : n < N) :
    ∫ ω, ProbabilityTheory.eulerMaruyamaGrid (fun x ↦ -m.damping * x + c)
        (fun _ ↦ m.noiseAmp) τ W ξ (n + 1) ω ∂P =
      (1 - m.damping * ((τ (n + 1) : ℝ) - τ n)) *
          (∫ ω, ProbabilityTheory.eulerMaruyamaGrid (fun x ↦ -m.damping * x + c)
            (fun _ ↦ m.noiseAmp) τ W ξ n ω ∂P) +
        c * ((τ (n + 1) : ℝ) - τ n) :=
  ProbabilityTheory.integral_eulerMaruyamaGrid_affine_succ m.damping c m.noiseAmp
    hτ hW hξm hξ₂ hn

/-- Closed-form Euler–Maruyama expectation formula on the uniform grid `k ↦ k • h` for an
ocean mode with affine forcing `x ↦ -m.damping * x + c`. -/
theorem integral_eulerMaruyamaGrid_mode_affine_uniform {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {ξ : Ω → ℝ}
    (m : OceanModeSpec) [hm : IsDampedOceanMode m] (c : ℝ) (h : ℝ≥0)
    (hW : IsFilteredPreBrownianReal ℱ W P) (hξm : StronglyMeasurable[ℱ 0] ξ)
    (hξ₂ : MemLp ξ 2 P) (n : ℕ) :
    ∫ ω, ProbabilityTheory.eulerMaruyamaGrid (fun x ↦ -m.damping * x + c)
        (fun _ ↦ m.noiseAmp) (fun k ↦ k • h) W ξ n ω ∂P =
      c / m.damping + (1 - m.damping * (h : ℝ)) ^ n *
        (∫ ω, ξ ω ∂P - c / m.damping) := by
  have hd : m.damping ≠ 0 := hm.damping_pos.ne'
  induction n with
  | zero => simp
  | succ k ih =>
    have hrec := integral_eulerMaruyamaGrid_mode_affine_succ (τ := fun j ↦ j • h)
      (N := k + 1) (n := k) m c (fun _ _ _ _ hij ↦ nsmul_le_nsmul_left h.coe_nonneg hij)
      hW (zero_nsmul h ▸ hξm) hξ₂ (Nat.lt_succ_self k)
    rw [hrec, ih]
    have hdt : (((k + 1) • h : ℝ≥0) : ℝ) - ((k • h : ℝ≥0) : ℝ) = (h : ℝ) := by
      simp only [NNReal.coe_nsmul]; ring
    rw [hdt, pow_succ']
    field_simp [hd]
    ring

/-- Convergence of the Euler–Maruyama mean to `c / m.damping` for an ocean mode with affine
forcing `x ↦ -m.damping * x + c` whenever `0 < m.damping * h < 2`. -/
theorem tendsto_integral_eulerMaruyamaGrid_mode_affine {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {ξ : Ω → ℝ}
    (m : OceanModeSpec) [hm : IsDampedOceanMode m] (c : ℝ) {h : ℝ≥0} (hh : 0 < h)
    (hgh_lt : m.damping * (h : ℝ) < 2) (hW : IsFilteredPreBrownianReal ℱ W P)
    (hξm : StronglyMeasurable[ℱ 0] ξ) (hξ₂ : MemLp ξ 2 P) :
    Tendsto (fun n ↦ ∫ ω, ProbabilityTheory.eulerMaruyamaGrid
        (fun x ↦ -m.damping * x + c) (fun _ ↦ m.noiseAmp) (fun k ↦ k • h) W ξ n ω ∂P)
      atTop (𝓝 (c / m.damping)) := by
  have hgh_pos : 0 < m.damping * (h : ℝ) := mul_pos hm.damping_pos (NNReal.coe_pos.mpr hh)
  have habs : |1 - m.damping * (h : ℝ)| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
  have hpow := tendsto_pow_atTop_nhds_zero_of_abs_lt_one habs
  have hlim : Tendsto (fun n ↦ c / m.damping + (1 - m.damping * (h : ℝ)) ^ n *
      (∫ ω, ξ ω ∂P - c / m.damping)) atTop (𝓝 (c / m.damping)) := by
    simpa only [zero_mul, add_zero] using
      tendsto_const_nhds.add (hpow.mul_const (∫ ω, ξ ω ∂P - c / m.damping))
  exact hlim.congr fun n ↦ (integral_eulerMaruyamaGrid_mode_affine_uniform m c h hW hξm hξ₂ n).symm

/-! ### 5. Vector Multi-Mode Coupled Ocean Spectrum (`\eqref{eq:ofmv}`) -/

/-- Block-diagonal negated multi-mode drift matrix `-L_u` representing the coupled ocean
spectrum system `d û_o = (L_u û_o + F_u) dt + Σ_u dW_u` (`\eqref{eq:ofmv}`) over modes `κ`. -/
def oceanSystemDriftNeg {κ : Type*} [DecidableEq κ] (modes : κ → OceanModeSpec) :
    Matrix ((_ : κ) × Fin 2) ((_ : κ) × Fin 2) ℝ :=
  Matrix.blockDiagonal' fun k ↦ ouRealDriftNeg (modes k).damping (modes k).phaseSpeed

/-- Definitional unfolding of `Papers.arxiv_2105_13569.oceanSystemDriftNeg`. -/
theorem oceanSystemDriftNeg_def {κ : Type*} [DecidableEq κ] (modes : κ → OceanModeSpec) :
    oceanSystemDriftNeg modes =
      Matrix.blockDiagonal' fun k ↦ ouRealDriftNeg (modes k).damping (modes k).phaseSpeed := rfl

/-- Block-diagonal multi-mode noise covariance matrix `Σ_u Σ_uᵀ` in `\eqref{eq:ofmv}`. -/
def oceanSystemNoiseCov {κ : Type*} [DecidableEq κ] (modes : κ → OceanModeSpec) :
    Matrix ((_ : κ) × Fin 2) ((_ : κ) × Fin 2) ℝ :=
  Matrix.blockDiagonal' fun k ↦ ((modes k).noiseAmp ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)

/-- Definitional unfolding of `Papers.arxiv_2105_13569.oceanSystemNoiseCov`. -/
theorem oceanSystemNoiseCov_def {κ : Type*} [DecidableEq κ] (modes : κ → OceanModeSpec) :
    oceanSystemNoiseCov modes =
      Matrix.blockDiagonal' fun k ↦ ((modes k).noiseAmp ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) :=
  rfl

/-- Block-diagonal stationary covariance matrix of the multi-mode ocean spectrum system
`\eqref{eq:ofmv}`. -/
noncomputable def stationaryOceanSystemCov {κ : Type*} [DecidableEq κ]
    (modes : κ → OceanModeSpec) : Matrix ((_ : κ) × Fin 2) ((_ : κ) × Fin 2) ℝ :=
  Matrix.blockDiagonal' fun k ↦ stationaryModalCov (modes k).damping (modes k).noiseAmp

/-- Definitional unfolding of `Papers.arxiv_2105_13569.stationaryOceanSystemCov`. -/
theorem stationaryOceanSystemCov_def {κ : Type*} [DecidableEq κ] (modes : κ → OceanModeSpec) :
    stationaryOceanSystemCov modes =
      Matrix.blockDiagonal' fun k ↦ stationaryModalCov (modes k).damping (modes k).noiseAmp :=
  rfl

/-- Positive definiteness of the symmetric part `(-L_u) + (-L_u)ᵀ` for any family of damped
ocean modes. -/
theorem posDef_oceanSystemDriftNeg_add_transpose {κ : Type*} [DecidableEq κ]
    (modes : κ → OceanModeSpec) (hm : ∀ k, IsDampedOceanMode (modes k)) :
    (oceanSystemDriftNeg modes + (oceanSystemDriftNeg modes)ᵀ).PosDef := by
  have hdiag : oceanSystemDriftNeg modes + (oceanSystemDriftNeg modes)ᵀ =
      Matrix.diagonal fun ik : (_ : κ) × Fin 2 ↦ 2 * (modes ik.1).damping := by
    rw [oceanSystemDriftNeg_def, Matrix.blockDiagonal'_transpose, ← Matrix.blockDiagonal'_add]
    have hblocks : ((fun k ↦ ouRealDriftNeg (modes k).damping (modes k).phaseSpeed) +
        fun k ↦ (ouRealDriftNeg (modes k).damping (modes k).phaseSpeed)ᵀ) =
        fun k ↦ Matrix.diagonal fun _ : Fin 2 ↦ 2 * (modes k).damping := funext fun k ↦ by
      change ouRealDriftNeg (modes k).damping (modes k).phaseSpeed +
        (ouRealDriftNeg (modes k).damping (modes k).phaseSpeed)ᵀ = _
      rw [ouRealDriftNeg_add_transpose, Matrix.smul_one_eq_diagonal]
    rw [hblocks, Matrix.blockDiagonal'_diagonal]
  rw [hdiag]
  exact Matrix.PosDef.diagonal fun ik ↦ by linarith [(hm ik.1).damping_pos]

/-- Exact continuous-time Lyapunov equation satisfied by
`Papers.arxiv_2105_13569.stationaryOceanSystemCov` for the multi-mode drift
`Papers.arxiv_2105_13569.oceanSystemDriftNeg`. -/
theorem generalLyapunovMap_oceanSystemDriftNeg_stationary {κ : Type*} [Fintype κ] [DecidableEq κ]
    (modes : κ → OceanModeSpec) (hm : ∀ k, IsDampedOceanMode (modes k)) :
    Matrix.generalLyapunovMap (oceanSystemDriftNeg modes) (stationaryOceanSystemCov modes) =
      oceanSystemNoiseCov modes := by
  rw [Matrix.generalLyapunovMap_apply, oceanSystemDriftNeg_def, stationaryOceanSystemCov_def,
    oceanSystemNoiseCov_def, Matrix.blockDiagonal'_transpose, ← Matrix.blockDiagonal'_mul,
    ← Matrix.blockDiagonal'_mul, ← Matrix.blockDiagonal'_add]
  congr 1
  ext k i j
  have hk := generalLyapunovMap_ouRealDriftNeg_stationaryModalCov
    (hm k).damping_pos.ne' (modes k).phaseSpeed (modes k).noiseAmp
  rw [Matrix.generalLyapunovMap_apply] at hk
  exact congrFun (congrFun hk i) j

/-- Existence and uniqueness for the multi-mode continuous-time Lyapunov equation
`Matrix.generalLyapunovMap (oceanSystemDriftNeg modes) S = Q` for damped ocean modes. -/
theorem existsUnique_generalLyapunovMap_oceanSystemDriftNeg {κ : Type*} [Fintype κ] [DecidableEq κ]
    (modes : κ → OceanModeSpec) (hm : ∀ k, IsDampedOceanMode (modes k))
    (Q : Matrix ((_ : κ) × Fin 2) ((_ : κ) × Fin 2) ℝ) :
    ∃! S : Matrix ((_ : κ) × Fin 2) ((_ : κ) × Fin 2) ℝ,
      Matrix.generalLyapunovMap (oceanSystemDriftNeg modes) S = Q :=
  Matrix.existsUnique_generalLyapunovMap_of_posDef_add_transpose
    (posDef_oceanSystemDriftNeg_add_transpose modes hm) Q

/-- Uniqueness characterization of `Papers.arxiv_2105_13569.stationaryOceanSystemCov` via
`Matrix.generalLyapunovMap` for any family of damped ocean modes. -/
theorem generalLyapunovMap_oceanSystemDriftNeg_eq_iff {κ : Type*} [Fintype κ] [DecidableEq κ]
    (modes : κ → OceanModeSpec) (hm : ∀ k, IsDampedOceanMode (modes k))
    (S : Matrix ((_ : κ) × Fin 2) ((_ : κ) × Fin 2) ℝ) :
    Matrix.generalLyapunovMap (oceanSystemDriftNeg modes) S = oceanSystemNoiseCov modes ↔
      S = stationaryOceanSystemCov modes := by
  have hS0 := generalLyapunovMap_oceanSystemDriftNeg_stationary modes hm
  have hExp := Matrix.tendsto_exp_neg_smul_atTop_of_posDef_add_transpose
    (posDef_oceanSystemDriftNeg_add_transpose modes hm)
  exact ⟨fun hS ↦ Matrix.eq_of_generalLyapunovMap_eq_of_tendsto_exp hS hS0 hExp,
    fun hS ↦ hS ▸ hS0⟩

/-- Exponential convergence of the multi-mode Duhamel covariance integral
`Matrix.duhamelCov (oceanSystemDriftNeg modes) (oceanSystemNoiseCov modes)` to
`Papers.arxiv_2105_13569.stationaryOceanSystemCov modes` as `t → ∞`. -/
theorem tendsto_duhamelCov_oceanSystem {κ : Type*} [Fintype κ] [DecidableEq κ]
    (modes : κ → OceanModeSpec) (hm : ∀ k, IsDampedOceanMode (modes k)) :
    Tendsto (Matrix.duhamelCov (oceanSystemDriftNeg modes) (oceanSystemNoiseCov modes))
      atTop (𝓝 (stationaryOceanSystemCov modes)) :=
  Matrix.tendsto_duhamelCov_of_generalLyapunovMap_eq
    (generalLyapunovMap_oceanSystemDriftNeg_stationary modes hm)
    (Matrix.tendsto_exp_neg_smul_atTop_of_posDef_add_transpose
      (posDef_oceanSystemDriftNeg_add_transpose modes hm))

end Papers.arxiv_2105_13569

end
