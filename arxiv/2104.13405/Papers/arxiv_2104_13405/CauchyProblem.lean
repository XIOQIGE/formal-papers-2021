module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Byung-Hoon Hwang, Ho Lee, Seok-Bae Yun,
   "Relativistic BGK model for massless particles in the FLRW spacetime", arXiv:2104.13405,
   https://arxiv.org/abs/2104.13405. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_13405.JuttnerFrame

import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Cauchy Problem and Explicit Relaxation Solutions for the FLRW Relativistic BGK Model

This module formalizes Sections 1.2 and 3 and the main theorem of Byung-Hoon Hwang, Ho Lee, and
Seok-Bae Yun, *Relativistic BGK model for massless particles in the FLRW spacetime*
(`arXiv:2104.13405`), under standard Lean axioms.

In covariant three-momentum coordinates `v = R(t)² p`, the global equilibria are
`J⁰(v) = exp(-‖v‖)` (Maxwell–Boltzmann) and `J⁰(v) = (exp(1 + ‖v‖) - 1)⁻¹` (Bose–Einstein).
For every nonnegative initial distribution `F₀` sharing the zeroth and first radial moments of
`J⁰`, the explicit relaxation flow
`F(t, v) = exp(-t) * F₀(v) + (1 - exp(-t)) * J⁰(v)` solves the Anderson–Witting Cauchy problem
(including the coupled Bose–Einstein `(c, γ)` system) globally for `t ≥ 0`, induces the unique
covariant-cancellation Jüttner frame `(U_E, μ_E, T_E)` with `U_E = landauLifshitzVelocity`, and is
unique among locally `L¹₁`-dominated solutions via moment conservation and a connectedness
bootstrap for the Bose–Einstein Apéry ratio threshold.

## Main declarations

* **Global equilibria and collision target**:
  `Papers.arxiv_2104_13405.mbGlobalEquilibrium`,
  `Papers.arxiv_2104_13405.boseGlobalEquilibrium`,
  `Papers.arxiv_2104_13405.globalEquilibrium`,
  `Papers.arxiv_2104_13405.juttnerCollisionTarget`,
  `Papers.arxiv_2104_13405.juttnerCollisionTarget_def`.
* **Explicit relaxation solution and coupled Bose–Einstein existence (Theorem ``)**:
  `Papers.arxiv_2104_13405.bgkRelaxationSolution`,
  `Papers.arxiv_2104_13405.bgkRelaxationSolution_moments`,
  `Papers.arxiv_2104_13405.juttnerCollisionTarget_bgkRelaxationSolution`,
  `Papers.arxiv_2104_13405.bgkRelaxationSolution_solves_cauchy`,
  `Papers.arxiv_2104_13405.bgkRelaxationSolution_solves_boseEinstein_coupled`,
  `Papers.arxiv_2104_13405.bgkRelaxationSolution_cancellation`.
* **Geometric Jüttner frame bridge**:
  `Papers.arxiv_2104_13405.juttnerCollisionTarget_eq_unique_maxwellJuttner`,
  `Papers.arxiv_2104_13405.juttnerCollisionTarget_eq_unique_boseJuttner`,
  `Papers.arxiv_2104_13405.bgkRelaxationSolution_unique_juttner_frame`.
* **Moment conservation and uniqueness**:
  `Papers.arxiv_2104_13405.mbEquilibrium_moment_conservation`,
  `Papers.arxiv_2104_13405.boseEquilibrium_moment_conservation`,
  `Papers.arxiv_2104_13405.hasDerivAt_moments_of_solution`,
  `Papers.arxiv_2104_13405.bgk_unique_of_target_eq`,
  `Papers.arxiv_2104_13405.relativisticBGK_maxwellBoltzmann_unique`,
  `Papers.arxiv_2104_13405.relativisticBGK_boseEinstein_unique`,
  `Papers.arxiv_2104_13405.relativisticBGK_maxwellBoltzmann_juttner_unique`,
  `Papers.arxiv_2104_13405.relativisticBGK_boseEinstein_juttner_unique`.

## Source correspondence

From Byung-Hoon Hwang, Ho Lee, and Seok-Bae Yun, *Relativistic BGK model for massless particles
in the FLRW spacetime* (`arXiv:2104.13405`, Sections 1.2 and 3):

* `` (lines 178–183): `mbGlobalEquilibrium`,
  `boseGlobalEquilibrium`, `globalEquilibrium`.
* ``, coupled Bose–Einstein system (lines 147–168), ``, and
  Theorem `` (lines 185–195):
  `bgkRelaxationSolution`, `bgkRelaxationSolution_solves_cauchy`,
  `bgkRelaxationSolution_solves_boseEinstein_coupled`, `bgkRelaxationSolution_cancellation`,
  `bgkRelaxationSolution_unique_juttner_frame`.
* `` and `` (lines 420–426):
  `mbEquilibrium_moment_conservation`, `boseEquilibrium_moment_conservation`,
  `hasDerivAt_moments_of_solution`, `relativisticBGK_maxwellBoltzmann_unique`,
  `relativisticBGK_boseEinstein_unique`, `relativisticBGK_maxwellBoltzmann_juttner_unique`,
  `relativisticBGK_boseEinstein_juttner_unique`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2104_13405

open Filter MeasureTheory
open scoped Topology

/-! ### Global Equilibria and Collision Target -/

/-- Global equilibrium `J⁰(v) = exp(-‖v‖)` for relativistic Maxwell–Boltzmann statistics. -/
@[expose]
noncomputable def mbGlobalEquilibrium (v : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  Real.exp (-‖v‖)

/-- Function-level definitional unfolding of `mbGlobalEquilibrium`. -/
theorem mbGlobalEquilibrium_def :
    mbGlobalEquilibrium = fun v : EuclideanSpace ℝ (Fin 3) ↦ Real.exp (-‖v‖) := rfl

/-- Pointwise evaluation of `mbGlobalEquilibrium`. -/
@[simp, grind =]
theorem mbGlobalEquilibrium_apply (v : EuclideanSpace ℝ (Fin 3)) :
    mbGlobalEquilibrium v = Real.exp (-‖v‖) := rfl

/-- Strict positivity of `mbGlobalEquilibrium v`. -/
theorem mbGlobalEquilibrium_pos (v : EuclideanSpace ℝ (Fin 3)) : 0 < mbGlobalEquilibrium v :=
  Real.exp_pos (-‖v‖)

/-- Nonnegativity of `mbGlobalEquilibrium v`. -/
theorem mbGlobalEquilibrium_nonneg (v : EuclideanSpace ℝ (Fin 3)) : 0 ≤ mbGlobalEquilibrium v :=
  (mbGlobalEquilibrium_pos v).le

/-- Radial isotropy of `mbGlobalEquilibrium`. -/
theorem isIsotropicDist_mbGlobalEquilibrium : IsIsotropicDist mbGlobalEquilibrium :=
  IsIsotropicDist.of_radial (fun r ↦ Real.exp (-r))

/-- Integrability of `mbGlobalEquilibrium` on `EuclideanSpace ℝ (Fin 3)`. -/
theorem integrable_mbGlobalEquilibrium : Integrable mbGlobalEquilibrium := by
  simpa [mbGlobalEquilibrium_def] using integrable_exp_neg_norm_div zero_lt_one

/-- Integrability of `v ↦ ‖v‖ * mbGlobalEquilibrium v` on `EuclideanSpace ℝ (Fin 3)`. -/
theorem integrable_norm_mul_mbGlobalEquilibrium :
    Integrable (fun v : EuclideanSpace ℝ (Fin 3) ↦ ‖v‖ * mbGlobalEquilibrium v) := by
  simpa [mbGlobalEquilibrium_def] using integrable_norm_mul_exp_neg_norm_div zero_lt_one

/-- Zeroth moment identity `distDensity mbGlobalEquilibrium = 8 * π`. -/
theorem distDensity_mbGlobalEquilibrium : distDensity mbGlobalEquilibrium = 8 * Real.pi := by
  rw [distDensity_def]
  exact integral_exp_neg_norm

/-- First moment identity `∫ v, ‖v‖ * mbGlobalEquilibrium v = 24 * π`. -/
theorem integral_norm_mul_mbGlobalEquilibrium :
    (∫ v : EuclideanSpace ℝ (Fin 3), ‖v‖ * mbGlobalEquilibrium v) = 24 * Real.pi :=
  integral_norm_mul_exp_neg_norm

/-- Temperature moment identity `distTemp mbGlobalEquilibrium = 1`. -/
theorem distTemp_mbGlobalEquilibrium : distTemp mbGlobalEquilibrium = 1 := by
  have hm0 : (∫ v : EuclideanSpace ℝ (Fin 3), mbGlobalEquilibrium v) = 8 * Real.pi := by
    rw [← distDensity_def, distDensity_mbGlobalEquilibrium]
  rw [distTemp_def, hm0, integral_norm_mul_mbGlobalEquilibrium]
  field_simp [Real.pi_ne_zero]
  norm_num

/-- Characterization of `mbGlobalEquilibrium` as `mbEquilibrium (8 * π) 1`. -/
theorem mbGlobalEquilibrium_eq_mbEquilibrium :
    mbGlobalEquilibrium = mbEquilibrium (8 * Real.pi) 1 := by
  ext v
  rw [mbGlobalEquilibrium_apply, mbEquilibrium_apply]
  have hpi : 8 * Real.pi ≠ 0 := by positivity
  simp [hpi]

/-- Global equilibrium `J⁰(v) = (exp(1 + ‖v‖) - 1)⁻¹` for relativistic Bose–Einstein
statistics. -/
@[expose]
noncomputable def boseGlobalEquilibrium (v : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  1 / (Real.exp (1 + ‖v‖) - 1)

/-- Function-level definitional unfolding of `boseGlobalEquilibrium`. -/
theorem boseGlobalEquilibrium_def :
    boseGlobalEquilibrium = fun v : EuclideanSpace ℝ (Fin 3) ↦ 1 / (Real.exp (1 + ‖v‖) - 1) :=
  rfl

/-- Pointwise evaluation of `boseGlobalEquilibrium`. -/
@[simp, grind =]
theorem boseGlobalEquilibrium_apply (v : EuclideanSpace ℝ (Fin 3)) :
    boseGlobalEquilibrium v = 1 / (Real.exp (1 + ‖v‖) - 1) := rfl

/-- Equality between `boseGlobalEquilibrium` and `boseProfile 1 1`. -/
theorem boseGlobalEquilibrium_eq_boseProfile : boseGlobalEquilibrium = boseProfile 1 1 := by
  ext v
  rw [boseGlobalEquilibrium_apply, boseProfile_apply, one_mul]

/-- Strict positivity of `boseGlobalEquilibrium v`. -/
theorem boseGlobalEquilibrium_pos (v : EuclideanSpace ℝ (Fin 3)) :
    0 < boseGlobalEquilibrium v := by
  rw [boseGlobalEquilibrium_eq_boseProfile]
  exact boseProfile_pos zero_lt_one zero_le_one v

/-- Nonnegativity of `boseGlobalEquilibrium v`. -/
theorem boseGlobalEquilibrium_nonneg (v : EuclideanSpace ℝ (Fin 3)) :
    0 ≤ boseGlobalEquilibrium v :=
  (boseGlobalEquilibrium_pos v).le

/-- Radial isotropy of `boseGlobalEquilibrium`. -/
theorem isIsotropicDist_boseGlobalEquilibrium : IsIsotropicDist boseGlobalEquilibrium := by
  rw [boseGlobalEquilibrium_eq_boseProfile]
  exact isIsotropicDist_boseProfile 1 1

/-- Integrability of `boseGlobalEquilibrium` on `EuclideanSpace ℝ (Fin 3)`. -/
theorem integrable_boseGlobalEquilibrium : Integrable boseGlobalEquilibrium := by
  rw [boseGlobalEquilibrium_eq_boseProfile]
  exact integrable_boseProfile zero_lt_one zero_lt_one

/-- Integrability of `v ↦ ‖v‖ * boseGlobalEquilibrium v` on `EuclideanSpace ℝ (Fin 3)`. -/
theorem integrable_norm_mul_boseGlobalEquilibrium :
    Integrable (fun v : EuclideanSpace ℝ (Fin 3) ↦ ‖v‖ * boseGlobalEquilibrium v) := by
  rw [boseGlobalEquilibrium_eq_boseProfile]
  exact integrable_norm_mul_boseProfile zero_lt_one zero_lt_one

/-- Zeroth moment identity `distDensity boseGlobalEquilibrium = boseDensityIntegral 1`. -/
theorem distDensity_boseGlobalEquilibrium :
    distDensity boseGlobalEquilibrium = boseDensityIntegral 1 := by
  rw [distDensity_def, boseGlobalEquilibrium_eq_boseProfile, integral_boseProfile zero_lt_one
    zero_lt_one]
  simp

/-- Strict positivity of `distDensity boseGlobalEquilibrium`. -/
theorem distDensity_boseGlobalEquilibrium_pos : 0 < distDensity boseGlobalEquilibrium := by
  rw [distDensity_boseGlobalEquilibrium]
  exact boseDensityIntegral_pos zero_lt_one

/-- First moment identity `∫ v, ‖v‖ * boseGlobalEquilibrium v = boseEnergyIntegral 1`. -/
theorem integral_norm_mul_boseGlobalEquilibrium :
    (∫ v : EuclideanSpace ℝ (Fin 3), ‖v‖ * boseGlobalEquilibrium v) = boseEnergyIntegral 1 := by
  rw [boseGlobalEquilibrium_eq_boseProfile, integral_norm_mul_boseProfile zero_lt_one zero_lt_one]
  simp

/-- Strict positivity of `distTemp boseGlobalEquilibrium`. -/
theorem distTemp_boseGlobalEquilibrium_pos : 0 < distTemp boseGlobalEquilibrium := by
  have hm0 : (∫ v : EuclideanSpace ℝ (Fin 3), boseGlobalEquilibrium v) =
      boseDensityIntegral 1 := by
    rw [← distDensity_def, distDensity_boseGlobalEquilibrium]
  rw [distTemp_def, hm0, integral_norm_mul_boseGlobalEquilibrium]
  exact div_pos (boseEnergyIntegral_pos zero_lt_one) (mul_pos three_pos
    (boseDensityIntegral_pos zero_lt_one))

/-- Equilibrium ratio identity
`distDensity boseGlobalEquilibrium / (3 * distTemp boseGlobalEquilibrium) ^ 3 = boseBeta 1`. -/
theorem boseRatio_boseGlobalEquilibrium :
    distDensity boseGlobalEquilibrium / (3 * distTemp boseGlobalEquilibrium) ^ 3 = boseBeta 1 := by
  have hρ_ne : distDensity boseGlobalEquilibrium ≠ 0 := distDensity_boseGlobalEquilibrium_pos.ne'
  rw [three_mul_distTemp_eq hρ_ne, distDensity_boseGlobalEquilibrium,
    integral_norm_mul_boseGlobalEquilibrium, boseBeta_def]
  have hd : boseDensityIntegral 1 ≠ 0 := (boseDensityIntegral_pos zero_lt_one).ne'
  have he : boseEnergyIntegral 1 ≠ 0 := (boseEnergyIntegral_pos zero_lt_one).ne'
  field_simp [hd, he]

/-- Apéry ratio bound for `boseGlobalEquilibrium`. -/
theorem boseRatio_boseGlobalEquilibrium_lt_apery :
    distDensity boseGlobalEquilibrium / (3 * distTemp boseGlobalEquilibrium) ^ 3 <
      aperyRatioBound := by
  rw [boseRatio_boseGlobalEquilibrium]
  exact (boseBeta_mem_Ioo zero_lt_one).2

/-- Fugacity parameter `c = 1` for `boseGlobalEquilibrium`. -/
theorem boseParamC_boseGlobalEquilibrium :
    boseParamC (distDensity boseGlobalEquilibrium) (distTemp boseGlobalEquilibrium) = 1 :=
  boseParamC_eq zero_lt_one boseRatio_boseGlobalEquilibrium.symm

/-- Scale parameter `γ = 1` for `boseGlobalEquilibrium`. -/
theorem boseParamGamma_boseGlobalEquilibrium :
    boseParamGamma (distDensity boseGlobalEquilibrium) (distTemp boseGlobalEquilibrium) = 1 := by
  refine boseParamGamma_eq zero_lt_one ?_
  rw [← boseProfile_moments_iff zero_lt_one zero_lt_one distDensity_boseGlobalEquilibrium_pos
    distTemp_boseGlobalEquilibrium_pos, ← boseGlobalEquilibrium_eq_boseProfile,
    ← distDensity_def, ← three_mul_distDensity_mul_distTemp
      distDensity_boseGlobalEquilibrium_pos.ne']
  exact ⟨rfl, rfl⟩

/-- Characterization of `boseGlobalEquilibrium` as the canonical Bose equilibrium at its own
moments. -/
theorem boseGlobalEquilibrium_eq_boseEquilibrium :
    boseGlobalEquilibrium =
      boseEquilibrium (distDensity boseGlobalEquilibrium) (distTemp boseGlobalEquilibrium) := by
  rw [boseEquilibrium_def, boseParamC_boseGlobalEquilibrium,
    boseParamGamma_boseGlobalEquilibrium, boseGlobalEquilibrium_eq_boseProfile]

/-- Unified global equilibrium `J⁰` selected by `stat : RelativisticStatistics`. -/
@[expose]
noncomputable def globalEquilibrium (stat : RelativisticStatistics)
    (v : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  match stat with
  | .maxwellBoltzmann => mbGlobalEquilibrium v
  | .boseEinstein => boseGlobalEquilibrium v

/-- Definitional evaluation of `globalEquilibrium .maxwellBoltzmann`. -/
@[simp, grind =]
theorem globalEquilibrium_maxwellBoltzmann (v : EuclideanSpace ℝ (Fin 3)) :
    globalEquilibrium .maxwellBoltzmann v = mbGlobalEquilibrium v := rfl

/-- Definitional evaluation of `globalEquilibrium .boseEinstein`. -/
@[simp, grind =]
theorem globalEquilibrium_boseEinstein (v : EuclideanSpace ℝ (Fin 3)) :
    globalEquilibrium .boseEinstein v = boseGlobalEquilibrium v := rfl

/-- Function-level evaluation of `globalEquilibrium .maxwellBoltzmann`. -/
theorem globalEquilibrium_maxwellBoltzmann_eq :
    globalEquilibrium .maxwellBoltzmann = mbGlobalEquilibrium := rfl

/-- Function-level evaluation of `globalEquilibrium .boseEinstein`. -/
theorem globalEquilibrium_boseEinstein_eq :
    globalEquilibrium .boseEinstein = boseGlobalEquilibrium := rfl

/-- Strict positivity of `globalEquilibrium stat v`. -/
theorem globalEquilibrium_pos (stat : RelativisticStatistics) (v : EuclideanSpace ℝ (Fin 3)) :
    0 < globalEquilibrium stat v := by
  cases stat with
  | maxwellBoltzmann => exact mbGlobalEquilibrium_pos v
  | boseEinstein => exact boseGlobalEquilibrium_pos v

/-- Nonnegativity of `globalEquilibrium stat v`. -/
theorem globalEquilibrium_nonneg (stat : RelativisticStatistics) (v : EuclideanSpace ℝ (Fin 3)) :
    0 ≤ globalEquilibrium stat v :=
  (globalEquilibrium_pos stat v).le

/-- Radial isotropy of `globalEquilibrium stat`. -/
theorem isIsotropicDist_globalEquilibrium (stat : RelativisticStatistics) :
    IsIsotropicDist (globalEquilibrium stat) := by
  cases stat with
  | maxwellBoltzmann => exact isIsotropicDist_mbGlobalEquilibrium
  | boseEinstein => exact isIsotropicDist_boseGlobalEquilibrium

/-- Integrability of `globalEquilibrium stat` on `EuclideanSpace ℝ (Fin 3)`. -/
theorem integrable_globalEquilibrium (stat : RelativisticStatistics) :
    Integrable (globalEquilibrium stat) := by
  cases stat with
  | maxwellBoltzmann => exact integrable_mbGlobalEquilibrium
  | boseEinstein => exact integrable_boseGlobalEquilibrium

/-- Integrability of `v ↦ ‖v‖ * globalEquilibrium stat v` on `EuclideanSpace ℝ (Fin 3)`. -/
theorem integrable_norm_mul_globalEquilibrium (stat : RelativisticStatistics) :
    Integrable (fun v : EuclideanSpace ℝ (Fin 3) ↦ ‖v‖ * globalEquilibrium stat v) := by
  cases stat with
  | maxwellBoltzmann => exact integrable_norm_mul_mbGlobalEquilibrium
  | boseEinstein => exact integrable_norm_mul_boseGlobalEquilibrium

/-- Strict positivity of `∫ v, globalEquilibrium stat v`. -/
theorem integral_globalEquilibrium_pos (stat : RelativisticStatistics) :
    0 < ∫ v : EuclideanSpace ℝ (Fin 3), globalEquilibrium stat v := by
  cases stat with
  | maxwellBoltzmann =>
      rw [globalEquilibrium_maxwellBoltzmann_eq, ← distDensity_def,
        distDensity_mbGlobalEquilibrium]
      positivity
  | boseEinstein =>
      rw [globalEquilibrium_boseEinstein_eq, ← distDensity_def]
      exact distDensity_boseGlobalEquilibrium_pos

/-- Strict positivity of `∫ v, ‖v‖ * globalEquilibrium stat v`. -/
theorem integral_norm_mul_globalEquilibrium_pos (stat : RelativisticStatistics) :
    0 < ∫ v : EuclideanSpace ℝ (Fin 3), ‖v‖ * globalEquilibrium stat v := by
  cases stat with
  | maxwellBoltzmann =>
      rw [globalEquilibrium_maxwellBoltzmann_eq, integral_norm_mul_mbGlobalEquilibrium]
      positivity
  | boseEinstein =>
      rw [globalEquilibrium_boseEinstein_eq, integral_norm_mul_boseGlobalEquilibrium]
      exact boseEnergyIntegral_pos zero_lt_one

/-- Strict positivity of `distTemp (globalEquilibrium stat)`. -/
theorem distTemp_globalEquilibrium_pos (stat : RelativisticStatistics) :
    0 < distTemp (globalEquilibrium stat) := by
  cases stat with
  | maxwellBoltzmann =>
      rw [globalEquilibrium_maxwellBoltzmann_eq, distTemp_mbGlobalEquilibrium]
      exact zero_lt_one
  | boseEinstein =>
      rw [globalEquilibrium_boseEinstein_eq]
      exact distTemp_boseGlobalEquilibrium_pos

/-- Macroscopic Jüttner collision target `J(f)` determined by `distDensity f` and `distTemp f`
for `stat : RelativisticStatistics`. -/
@[expose]
noncomputable def juttnerCollisionTarget (stat : RelativisticStatistics)
    (f : EuclideanSpace ℝ (Fin 3) → ℝ) : EuclideanSpace ℝ (Fin 3) → ℝ :=
  match stat with
  | .maxwellBoltzmann => mbEquilibrium (distDensity f) (distTemp f)
  | .boseEinstein => boseEquilibrium (distDensity f) (distTemp f)

/-- Function-level definitional unfolding of `juttnerCollisionTarget`. -/
theorem juttnerCollisionTarget_def (stat : RelativisticStatistics)
    (f : EuclideanSpace ℝ (Fin 3) → ℝ) :
    juttnerCollisionTarget stat f = match stat with
      | .maxwellBoltzmann => mbEquilibrium (distDensity f) (distTemp f)
      | .boseEinstein => boseEquilibrium (distDensity f) (distTemp f) := rfl

/-- Evaluation of `juttnerCollisionTarget .maxwellBoltzmann`. -/
@[simp, grind =]
theorem juttnerCollisionTarget_maxwellBoltzmann (f : EuclideanSpace ℝ (Fin 3) → ℝ) :
    juttnerCollisionTarget .maxwellBoltzmann f = mbEquilibrium (distDensity f) (distTemp f) :=
  rfl

/-- Evaluation of `juttnerCollisionTarget .boseEinstein`. -/
@[simp, grind =]
theorem juttnerCollisionTarget_boseEinstein (f : EuclideanSpace ℝ (Fin 3) → ℝ) :
    juttnerCollisionTarget .boseEinstein f = boseEquilibrium (distDensity f) (distTemp f) :=
  rfl

/-- Fixed-point identity `juttnerCollisionTarget stat (globalEquilibrium stat) =
globalEquilibrium stat`. -/
@[simp]
theorem juttnerCollisionTarget_globalEquilibrium (stat : RelativisticStatistics) :
    juttnerCollisionTarget stat (globalEquilibrium stat) = globalEquilibrium stat := by
  cases stat with
  | maxwellBoltzmann =>
      rw [juttnerCollisionTarget_maxwellBoltzmann, globalEquilibrium_maxwellBoltzmann_eq,
        distDensity_mbGlobalEquilibrium, distTemp_mbGlobalEquilibrium,
        ← mbGlobalEquilibrium_eq_mbEquilibrium]
  | boseEinstein =>
      rw [juttnerCollisionTarget_boseEinstein, globalEquilibrium_boseEinstein_eq,
        ← boseGlobalEquilibrium_eq_boseEquilibrium]

/-- If `f` shares the zeroth and first radial moments of `globalEquilibrium stat`, then
`juttnerCollisionTarget stat f = globalEquilibrium stat`. -/
theorem juttnerCollisionTarget_eq_globalEquilibrium_of_moments
    {stat : RelativisticStatistics} {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    (h_num : (∫ v : EuclideanSpace ℝ (Fin 3), f v) =
      ∫ v : EuclideanSpace ℝ (Fin 3), globalEquilibrium stat v)
    (h_eng : (∫ v : EuclideanSpace ℝ (Fin 3), ‖v‖ * f v) =
      ∫ v : EuclideanSpace ℝ (Fin 3), ‖v‖ * globalEquilibrium stat v) :
    juttnerCollisionTarget stat f = globalEquilibrium stat := by
  have hρ : distDensity f = distDensity (globalEquilibrium stat) := by
    rw [distDensity_def, distDensity_def, h_num]
  have hT : distTemp f = distTemp (globalEquilibrium stat) := by
    rw [distTemp_def, distTemp_def, h_num, h_eng]
  cases stat with
  | maxwellBoltzmann =>
      rw [juttnerCollisionTarget_maxwellBoltzmann, hρ, hT]
      exact juttnerCollisionTarget_globalEquilibrium .maxwellBoltzmann
  | boseEinstein =>
      rw [juttnerCollisionTarget_boseEinstein, hρ, hT]
      exact juttnerCollisionTarget_globalEquilibrium .boseEinstein

/-! ### Explicit Relaxation Solution (Theorem ``) -/

/-- Explicit relaxation-time solution `F(t, v) = exp(-t) * F₀(v) + (1 - exp(-t)) * J⁰(v)` of
the covariant FLRW Anderson–Witting Cauchy problem. -/
@[expose]
noncomputable def bgkRelaxationSolution (stat : RelativisticStatistics)
    (F₀ : EuclideanSpace ℝ (Fin 3) → ℝ) (t : ℝ) (v : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  Real.exp (-t) * F₀ v + (1 - Real.exp (-t)) * globalEquilibrium stat v

/-- Function-level definitional unfolding of `bgkRelaxationSolution`. -/
theorem bgkRelaxationSolution_def (stat : RelativisticStatistics)
    (F₀ : EuclideanSpace ℝ (Fin 3) → ℝ) (t : ℝ) :
    bgkRelaxationSolution stat F₀ t = fun v : EuclideanSpace ℝ (Fin 3) ↦
      Real.exp (-t) * F₀ v + (1 - Real.exp (-t)) * globalEquilibrium stat v := rfl

/-- Pointwise evaluation of `bgkRelaxationSolution`. -/
@[simp, grind =]
theorem bgkRelaxationSolution_apply (stat : RelativisticStatistics)
    (F₀ : EuclideanSpace ℝ (Fin 3) → ℝ) (t : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    bgkRelaxationSolution stat F₀ t v =
      Real.exp (-t) * F₀ v + (1 - Real.exp (-t)) * globalEquilibrium stat v := rfl

/-- Initial condition `bgkRelaxationSolution stat F₀ 0 = F₀`. -/
@[simp]
theorem bgkRelaxationSolution_zero (stat : RelativisticStatistics)
    (F₀ : EuclideanSpace ℝ (Fin 3) → ℝ) :
    bgkRelaxationSolution stat F₀ 0 = F₀ := by
  ext v
  simp [bgkRelaxationSolution_apply]

/-- Nonnegativity of `bgkRelaxationSolution stat F₀ t v` for `0 ≤ t` when `F₀` is
nonnegative. -/
theorem bgkRelaxationSolution_nonneg {stat : RelativisticStatistics}
    {F₀ : EuclideanSpace ℝ (Fin 3) → ℝ} (hF₀_nonneg : ∀ v, 0 ≤ F₀ v) {t : ℝ} (ht : 0 ≤ t)
    (v : EuclideanSpace ℝ (Fin 3)) :
    0 ≤ bgkRelaxationSolution stat F₀ t v := by
  have hexp_le : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)
  rw [bgkRelaxationSolution_apply]
  exact add_nonneg (mul_nonneg (Real.exp_pos (-t)).le (hF₀_nonneg v))
    (mul_nonneg (sub_nonneg.mpr hexp_le) (globalEquilibrium_nonneg stat v))

/-- Isotropy propagation: if `F₀` is isotropic, then `bgkRelaxationSolution stat F₀ t` is
isotropic for every `t`. -/
theorem isIsotropicDist_bgkRelaxationSolution {stat : RelativisticStatistics}
    {F₀ : EuclideanSpace ℝ (Fin 3) → ℝ} (hF₀_iso : IsIsotropicDist F₀) (t : ℝ) :
    IsIsotropicDist (bgkRelaxationSolution stat F₀ t) := by
  rw [isIsotropicDist_iff]
  intro U v
  rw [bgkRelaxationSolution_apply, bgkRelaxationSolution_apply,
    (isIsotropicDist_iff F₀).mp hF₀_iso U v,
    (isIsotropicDist_iff (globalEquilibrium stat)).mp (isIsotropicDist_globalEquilibrium stat) U v]

/-- Automatic `L¹₁` integrability of `F₀` deduced from the initial moment equations
`\eqref{initial}` via `MeasureTheory.integral_undef`. -/
theorem integrable_of_eq_moments {stat : RelativisticStatistics}
    {F₀ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (h_num : (∫ v : EuclideanSpace ℝ (Fin 3), F₀ v) =
      ∫ v : EuclideanSpace ℝ (Fin 3), globalEquilibrium stat v)
    (h_eng : (∫ v : EuclideanSpace ℝ (Fin 3), ‖v‖ * F₀ v) =
      ∫ v : EuclideanSpace ℝ (Fin 3), ‖v‖ * globalEquilibrium stat v) :
    Integrable F₀ ∧ Integrable (fun v : EuclideanSpace ℝ (Fin 3) ↦ ‖v‖ * F₀ v) := by
  refine ⟨?_, ?_⟩
  · by_contra hnot
    have hzero : (∫ v : EuclideanSpace ℝ (Fin 3), F₀ v) = 0 := integral_undef hnot
    rw [hzero] at h_num
    exact (integral_globalEquilibrium_pos stat).ne h_num
  · by_contra hnot
    have hzero : (∫ v : EuclideanSpace ℝ (Fin 3), ‖v‖ * F₀ v) = 0 := integral_undef hnot
    rw [hzero] at h_eng
    exact (integral_norm_mul_globalEquilibrium_pos stat).ne h_eng

/-- Integrability of `bgkRelaxationSolution stat F₀ t` and its radial first moment when
`F₀` satisfies the initial moment conditions `\eqref{initial}`. -/
theorem bgkRelaxationSolution_integrable {stat : RelativisticStatistics}
    {F₀ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (h_num : (∫ v : EuclideanSpace ℝ (Fin 3), F₀ v) =
      ∫ v : EuclideanSpace ℝ (Fin 3), globalEquilibrium stat v)
    (h_eng : (∫ v : EuclideanSpace ℝ (Fin 3), ‖v‖ * F₀ v) =
      ∫ v : EuclideanSpace ℝ (Fin 3), ‖v‖ * globalEquilibrium stat v) (t : ℝ) :
    Integrable (bgkRelaxationSolution stat F₀ t) ∧
      Integrable (fun v : EuclideanSpace ℝ (Fin 3) ↦
        ‖v‖ * bgkRelaxationSolution stat F₀ t v) := by
  obtain ⟨hF₀_int, hF₀v_int⟩ := integrable_of_eq_moments h_num h_eng
  refine ⟨?_, ?_⟩
  · rw [bgkRelaxationSolution_def]
    exact (hF₀_int.const_mul (Real.exp (-t))).add
      ((integrable_globalEquilibrium stat).const_mul (1 - Real.exp (-t)))
  · have heq : (fun v : EuclideanSpace ℝ (Fin 3) ↦
        ‖v‖ * bgkRelaxationSolution stat F₀ t v) =
        fun v ↦ Real.exp (-t) * (‖v‖ * F₀ v) +
          (1 - Real.exp (-t)) * (‖v‖ * globalEquilibrium stat v) := by
      ext v
      rw [bgkRelaxationSolution_apply]
      ring
    rw [heq]
    exact (hF₀v_int.const_mul (Real.exp (-t))).add
      ((integrable_norm_mul_globalEquilibrium stat).const_mul (1 - Real.exp (-t)))

/-- Conservation of zeroth and first radial moments along `bgkRelaxationSolution stat F₀ t`. -/
theorem bgkRelaxationSolution_moments {stat : RelativisticStatistics}
    {F₀ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (h_num : (∫ v : EuclideanSpace ℝ (Fin 3), F₀ v) =
      ∫ v : EuclideanSpace ℝ (Fin 3), globalEquilibrium stat v)
    (h_eng : (∫ v : EuclideanSpace ℝ (Fin 3), ‖v‖ * F₀ v) =
      ∫ v : EuclideanSpace ℝ (Fin 3), ‖v‖ * globalEquilibrium stat v) (t : ℝ) :
    (∫ v : EuclideanSpace ℝ (Fin 3), bgkRelaxationSolution stat F₀ t v) =
        (∫ v : EuclideanSpace ℝ (Fin 3), globalEquilibrium stat v) ∧
      (∫ v : EuclideanSpace ℝ (Fin 3), ‖v‖ * bgkRelaxationSolution stat F₀ t v) =
        (∫ v : EuclideanSpace ℝ (Fin 3), ‖v‖ * globalEquilibrium stat v) := by
  obtain ⟨hF₀_int, hF₀v_int⟩ := integrable_of_eq_moments h_num h_eng
  refine ⟨?_, ?_⟩
  · rw [bgkRelaxationSolution_def,
      integral_add (hF₀_int.const_mul _) ((integrable_globalEquilibrium stat).const_mul _),
      integral_const_mul, integral_const_mul, h_num]
    ring
  · have heq : (fun v : EuclideanSpace ℝ (Fin 3) ↦
        ‖v‖ * bgkRelaxationSolution stat F₀ t v) =
        fun v ↦ Real.exp (-t) * (‖v‖ * F₀ v) +
          (1 - Real.exp (-t)) * (‖v‖ * globalEquilibrium stat v) := by
      ext v
      rw [bgkRelaxationSolution_apply]
      ring
    rw [heq,
      integral_add (hF₀v_int.const_mul _)
        ((integrable_norm_mul_globalEquilibrium stat).const_mul _),
      integral_const_mul, integral_const_mul, h_eng]
    ring

/-- Along `bgkRelaxationSolution stat F₀ t`, the Jüttner collision target remains fixed at
`globalEquilibrium stat`. -/
theorem juttnerCollisionTarget_bgkRelaxationSolution {stat : RelativisticStatistics}
    {F₀ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (h_num : (∫ v : EuclideanSpace ℝ (Fin 3), F₀ v) =
      ∫ v : EuclideanSpace ℝ (Fin 3), globalEquilibrium stat v)
    (h_eng : (∫ v : EuclideanSpace ℝ (Fin 3), ‖v‖ * F₀ v) =
      ∫ v : EuclideanSpace ℝ (Fin 3), ‖v‖ * globalEquilibrium stat v) (t : ℝ) :
    juttnerCollisionTarget stat (bgkRelaxationSolution stat F₀ t) = globalEquilibrium stat :=
  juttnerCollisionTarget_eq_globalEquilibrium_of_moments
    (bgkRelaxationSolution_moments h_num h_eng t).1
    (bgkRelaxationSolution_moments h_num h_eng t).2

/-- Main existence and explicit solution theorem (``): if `F₀` is nonnegative and
shares the zeroth and first radial moments of `globalEquilibrium stat`, then
`F(t, v) = bgkRelaxationSolution stat F₀ t v` satisfies `F 0 = F₀`, remains nonnegative for
`0 ≤ t`, and solves `∂_t F(t, v) = juttnerCollisionTarget stat (F t) v - F t v` everywhere. -/
theorem bgkRelaxationSolution_solves_cauchy {stat : RelativisticStatistics}
    {F₀ : EuclideanSpace ℝ (Fin 3) → ℝ} (hF₀_nonneg : ∀ v, 0 ≤ F₀ v)
    (h_num : (∫ v : EuclideanSpace ℝ (Fin 3), F₀ v) =
      ∫ v : EuclideanSpace ℝ (Fin 3), globalEquilibrium stat v)
    (h_eng : (∫ v : EuclideanSpace ℝ (Fin 3), ‖v‖ * F₀ v) =
      ∫ v : EuclideanSpace ℝ (Fin 3), ‖v‖ * globalEquilibrium stat v) :
    let F := bgkRelaxationSolution stat F₀
    F 0 = F₀ ∧
      (∀ t : ℝ, 0 ≤ t → ∀ v : EuclideanSpace ℝ (Fin 3), 0 ≤ F t v) ∧
      (∀ t : ℝ, ∀ v : EuclideanSpace ℝ (Fin 3),
        HasDerivAt (fun s ↦ F s v) (juttnerCollisionTarget stat (F t) v - F t v) t) := by
  intro F
  refine ⟨bgkRelaxationSolution_zero stat F₀,
    fun t ht v ↦ bgkRelaxationSolution_nonneg hF₀_nonneg ht v, fun t v ↦ ?_⟩
  have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
    simpa [Function.comp_def] using (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_id t).neg
  have hcomb : HasDerivAt
      (fun s : ℝ ↦ Real.exp (-s) * F₀ v + (1 - Real.exp (-s)) * globalEquilibrium stat v)
      ((-Real.exp (-t)) * F₀ v + (0 - (-Real.exp (-t))) * globalEquilibrium stat v) t :=
    (hexp.mul_const (F₀ v)).add (((hasDerivAt_const t (1 : ℝ)).sub hexp).mul_const
      (globalEquilibrium stat v))
  have hderiv_eq :
      (-Real.exp (-t)) * F₀ v + (0 - (-Real.exp (-t))) * globalEquilibrium stat v =
        juttnerCollisionTarget stat (F t) v - F t v := by
    rw [show F t = bgkRelaxationSolution stat F₀ t from rfl,
      juttnerCollisionTarget_bgkRelaxationSolution h_num h_eng t, bgkRelaxationSolution_apply]
    ring
  rw [hderiv_eq] at hcomb
  exact hcomb

/-- Under the standing isotropy assumption on `F₀` (`0 < R`), the collision target along
`bgkRelaxationSolution stat F₀ t` satisfies the full 4-component covariant cancellation
conditions. -/
theorem bgkRelaxationSolution_cancellation {stat : RelativisticStatistics} {R : ℝ} (hR : 0 < R)
    {F₀ : EuclideanSpace ℝ (Fin 3) → ℝ} (hF₀_iso : IsIsotropicDist F₀)
    (h_num : (∫ v : EuclideanSpace ℝ (Fin 3), F₀ v) =
      ∫ v : EuclideanSpace ℝ (Fin 3), globalEquilibrium stat v)
    (h_eng : (∫ v : EuclideanSpace ℝ (Fin 3), ‖v‖ * F₀ v) =
      ∫ v : EuclideanSpace ℝ (Fin 3), ‖v‖ * globalEquilibrium stat v) (t : ℝ) :
    SatisfiesCovariantCancellation R
      (juttnerCollisionTarget stat (bgkRelaxationSolution stat F₀ t))
      (bgkRelaxationSolution stat F₀ t) := by
  let Ft := bgkRelaxationSolution stat F₀ t
  obtain ⟨hFt_int, hFtv_int⟩ := bgkRelaxationSolution_integrable h_num h_eng t
  have hFt_iso := isIsotropicDist_bgkRelaxationSolution (stat := stat) hF₀_iso t
  have hmom := bgkRelaxationSolution_moments h_num h_eng t
  have hρ_eq : distDensity Ft = distDensity (globalEquilibrium stat) := by
    rw [distDensity_def, distDensity_def, hmom.1]
  have hT_eq : distTemp Ft = distTemp (globalEquilibrium stat) := by
    rw [distTemp_def, distTemp_def, hmom.1, hmom.2]
  cases stat with
  | maxwellBoltzmann =>
      rw [juttnerCollisionTarget_maxwellBoltzmann]
      exact satisfiesCovariantCancellation_mbEquilibrium hR
        (by rw [hρ_eq, globalEquilibrium_maxwellBoltzmann_eq, distDensity_mbGlobalEquilibrium]
            positivity)
        (by rw [hT_eq, globalEquilibrium_maxwellBoltzmann_eq, distTemp_mbGlobalEquilibrium]
            exact zero_lt_one)
        hFt_iso hFt_int hFtv_int rfl rfl
  | boseEinstein =>
      rw [juttnerCollisionTarget_boseEinstein]
      have hρ_pos : 0 < distDensity Ft := by
        rw [hρ_eq, globalEquilibrium_boseEinstein_eq]
        exact distDensity_boseGlobalEquilibrium_pos
      have hT_pos : 0 < distTemp Ft := by
        rw [hT_eq, globalEquilibrium_boseEinstein_eq]
        exact distTemp_boseGlobalEquilibrium_pos
      have h_hi : distDensity Ft / (3 * distTemp Ft) ^ 3 < aperyRatioBound := by
        rw [hρ_eq, hT_eq, globalEquilibrium_boseEinstein_eq]
        exact boseRatio_boseGlobalEquilibrium_lt_apery
      exact satisfiesCovariantCancellation_boseEquilibrium hR hρ_pos hT_pos h_hi
        hFt_iso hFt_int hFtv_int rfl rfl

/-! ### Moment Conservation and Uniqueness -/

/-- Maxwell–Boltzmann moment conservation (``): for `0 < distDensity F`,
`0 < distTemp F`, `Integrable F`, and `Integrable (fun v ↦ ‖v‖ * F v)`, the Maxwell–Boltzmann
target `mbEquilibrium (distDensity F) (distTemp F)` matches the zeroth and first moments of
`F`. -/
theorem mbEquilibrium_moment_conservation {F : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hρ : 0 < distDensity F) (hT : 0 < distTemp F)
    (hF_int : Integrable F) (hFv_int : Integrable (fun v ↦ ‖v‖ * F v)) :
    (∫ v : EuclideanSpace ℝ (Fin 3),
        mbEquilibrium (distDensity F) (distTemp F) v - F v) = 0 ∧
      (∫ v : EuclideanSpace ℝ (Fin 3),
        ‖v‖ * (mbEquilibrium (distDensity F) (distTemp F) v - F v)) = 0 := by
  have hJ_int := integrable_mbEquilibrium (distDensity F) hT
  have hJv_int := integrable_norm_mul_mbEquilibrium (distDensity F) hT
  have hm0 : (∫ v, mbEquilibrium (distDensity F) (distTemp F) v) = ∫ v, F v := by
    rw [← distDensity_def, distDensity_mbEquilibrium (distDensity F) hT, distDensity_def]
  have hm1 : (∫ v, ‖v‖ * mbEquilibrium (distDensity F) (distTemp F) v) = ∫ v, ‖v‖ * F v := by
    have h1 := three_mul_distDensity_mul_distTemp
      (F := mbEquilibrium (distDensity F) (distTemp F))
      (by rw [distDensity_mbEquilibrium _ hT]; exact hρ.ne')
    rw [distDensity_mbEquilibrium _ hT, distTemp_mbEquilibrium hρ hT] at h1
    rw [← h1, three_mul_distDensity_mul_distTemp hρ.ne']
  have heq : (fun v : EuclideanSpace ℝ (Fin 3) ↦
      ‖v‖ * (mbEquilibrium (distDensity F) (distTemp F) v - F v)) =
      fun v ↦ ‖v‖ * mbEquilibrium (distDensity F) (distTemp F) v - ‖v‖ * F v := by
    ext v; ring
  refine ⟨?_, ?_⟩
  · rw [integral_sub hJ_int hF_int, hm0, sub_self]
  · rw [heq, integral_sub hJv_int hFv_int, hm1, sub_self]

/-- Bose–Einstein moment conservation (``): for `0 < distDensity F`,
`0 < distTemp F`, `distDensity F / (3 * distTemp F) ^ 3 < aperyRatioBound`, `Integrable F`, and
`Integrable (fun v ↦ ‖v‖ * F v)`, the Bose–Einstein target
`boseEquilibrium (distDensity F) (distTemp F)` matches the zeroth and first moments of `F`. -/
theorem boseEquilibrium_moment_conservation {F : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hρ : 0 < distDensity F) (hT : 0 < distTemp F)
    (h_hi : distDensity F / (3 * distTemp F) ^ 3 < aperyRatioBound)
    (hF_int : Integrable F) (hFv_int : Integrable (fun v ↦ ‖v‖ * F v)) :
    (∫ v : EuclideanSpace ℝ (Fin 3),
        boseEquilibrium (distDensity F) (distTemp F) v - F v) = 0 ∧
      (∫ v : EuclideanSpace ℝ (Fin 3),
        ‖v‖ * (boseEquilibrium (distDensity F) (distTemp F) v - F v)) = 0 := by
  have hJ_int := integrable_boseEquilibrium hρ hT h_hi
  have hJv_int := integrable_norm_mul_boseEquilibrium hρ hT h_hi
  have hm0 : (∫ v, boseEquilibrium (distDensity F) (distTemp F) v) = ∫ v, F v := by
    rw [← distDensity_def, distDensity_boseEquilibrium hρ hT h_hi, distDensity_def]
  have hm1 : (∫ v, ‖v‖ * boseEquilibrium (distDensity F) (distTemp F) v) = ∫ v, ‖v‖ * F v := by
    have h1 := three_mul_distDensity_mul_distTemp
      (F := boseEquilibrium (distDensity F) (distTemp F))
      (by rw [distDensity_boseEquilibrium hρ hT h_hi]; exact hρ.ne')
    rw [distDensity_boseEquilibrium hρ hT h_hi, distTemp_boseEquilibrium hρ hT h_hi] at h1
    rw [← h1, three_mul_distDensity_mul_distTemp hρ.ne']
  have heq : (fun v : EuclideanSpace ℝ (Fin 3) ↦
      ‖v‖ * (boseEquilibrium (distDensity F) (distTemp F) v - F v)) =
      fun v ↦ ‖v‖ * boseEquilibrium (distDensity F) (distTemp F) v - ‖v‖ * F v := by
    ext v; ring
  refine ⟨?_, ?_⟩
  · rw [integral_sub hJ_int hF_int, hm0, sub_self]
  · rw [heq, integral_sub hJv_int hFv_int, hm1, sub_self]

private lemma aestronglyMeasurable_deriv_of_slice
    {F J : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ} {s : Set ℝ} {t₀ : ℝ}
    (hs : s ∈ 𝓝 t₀) (hF_int : ∀ τ ∈ s, Integrable (F τ))
    (h_ode : ∀ τ ∈ s, ∀ v, HasDerivAt (fun x ↦ F x v) (J τ v - F τ v) τ) :
    AEStronglyMeasurable (fun v : EuclideanSpace ℝ (Fin 3) ↦ J t₀ v - F t₀ v) volume := by
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hs
  have ht₀ : t₀ ∈ s := mem_of_mem_nhds hs
  let step : ℕ → ℝ := fun n ↦ r / ((n : ℝ) + 2)
  have hstep_pos : ∀ n : ℕ, 0 < step n := fun n ↦ div_pos hr_pos (by positivity)
  have hstep_mem : ∀ n : ℕ, t₀ + step n ∈ s := fun n ↦ hr_sub <| by
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (hstep_pos n)]
    exact div_lt_self hr_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hslope_meas : ∀ n : ℕ,
      AEStronglyMeasurable (fun v : EuclideanSpace ℝ (Fin 3) ↦
        slope (fun x ↦ F x v) t₀ (t₀ + step n)) volume := fun n ↦ by
    have hfun : (fun v : EuclideanSpace ℝ (Fin 3) ↦
        slope (fun x ↦ F x v) t₀ (t₀ + step n)) =
        fun v ↦ (step n)⁻¹ * (F (t₀ + step n) v - F t₀ v) := by
      ext v; simp [slope, vsub_eq_sub, add_sub_cancel_left, smul_eq_mul]
    rw [hfun]
    exact (((hF_int _ (hstep_mem n)).aestronglyMeasurable).sub
      (hF_int t₀ ht₀).aestronglyMeasurable).const_smul (step n)⁻¹
  have hstep_lim : Tendsto step atTop (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Filter.Eventually.of_forall hstep_pos⟩
    have hlim_zero : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [step, div_eq_mul_inv] using hlim_zero.const_mul r
  have hlim_all : ∀ v : EuclideanSpace ℝ (Fin 3),
      Tendsto (fun n ↦ slope (fun x ↦ F x v) t₀ (t₀ + step n)) atTop
        (𝓝 (J t₀ v - F t₀ v)) := fun v ↦ by
    simpa [Function.comp_def, slope_def_module, vsub_eq_sub] using
      (h_ode t₀ ht₀ v).tendsto_slope_zero_right.comp hstep_lim
  exact aestronglyMeasurable_of_tendsto_ae atTop hslope_meas (Filter.Eventually.of_forall hlim_all)

/-- Differentiation under the integral sign (``): for a locally `L¹₁`-dominated
solution of `∂_t F(t, v) = J(t, v) - F(t, v)` on a neighborhood `s ∈ 𝓝 t₀` satisfying zeroth and
first moment cancellation at `t₀`, both macroscopic moment integrals have time derivative `0` at
`t₀`. -/
theorem hasDerivAt_moments_of_solution {F J : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ}
    {bound : EuclideanSpace ℝ (Fin 3) → ℝ} {s : Set ℝ} {t₀ : ℝ}
    (hs : s ∈ 𝓝 t₀)
    (hF_int : ∀ τ ∈ s, Integrable (F τ))
    (hFv_int : Integrable (fun v ↦ ‖v‖ * F t₀ v))
    (hbound_int : Integrable bound) (hboundv_int : Integrable (fun v ↦ ‖v‖ * bound v))
    (h_ode : ∀ τ ∈ s, ∀ v, HasDerivAt (fun x ↦ F x v) (J τ v - F τ v) τ)
    (h_bound : ∀ τ ∈ s, ∀ v, |J τ v - F τ v| ≤ bound v)
    (hcons0 : (∫ v : EuclideanSpace ℝ (Fin 3), J t₀ v - F t₀ v) = 0)
    (hcons1 : (∫ v : EuclideanSpace ℝ (Fin 3), ‖v‖ * (J t₀ v - F t₀ v)) = 0) :
    HasDerivAt (fun τ ↦ ∫ v : EuclideanSpace ℝ (Fin 3), F τ v) 0 t₀ ∧
      HasDerivAt (fun τ ↦ ∫ v : EuclideanSpace ℝ (Fin 3), ‖v‖ * F τ v) 0 t₀ := by
  have ht₀ : t₀ ∈ s := mem_of_mem_nhds hs
  have hF_meas : ∀ᶠ τ in 𝓝 t₀, AEStronglyMeasurable (F τ) volume :=
    Filter.eventually_of_mem hs fun τ hτ ↦ (hF_int τ hτ).aestronglyMeasurable
  have hF'_meas : AEStronglyMeasurable (fun v ↦ J t₀ v - F t₀ v) volume :=
    aestronglyMeasurable_deriv_of_slice hs hF_int h_ode
  have h0 := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := F) (F' := fun τ v ↦ J τ v - F τ v) (bound := bound)
    hs hF_meas (hF_int t₀ ht₀) hF'_meas
    (Filter.Eventually.of_forall fun v τ hτ ↦ by rw [Real.norm_eq_abs]; exact h_bound τ hτ v)
    hbound_int (Filter.Eventually.of_forall fun v τ hτ ↦ h_ode τ hτ v)
  have hFv_meas : ∀ᶠ τ in 𝓝 t₀, AEStronglyMeasurable (fun v ↦ ‖v‖ * F τ v) volume :=
    Filter.eventually_of_mem hs fun τ hτ ↦
      continuous_norm.aestronglyMeasurable.mul (hF_int τ hτ).aestronglyMeasurable
  have h1 := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun τ v ↦ ‖v‖ * F τ v) (F' := fun τ v ↦ ‖v‖ * (J τ v - F τ v))
    (bound := fun v ↦ ‖v‖ * bound v)
    hs hFv_meas hFv_int (continuous_norm.aestronglyMeasurable.mul hF'_meas)
    (Filter.Eventually.of_forall fun v τ hτ ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_norm]
      exact mul_le_mul_of_nonneg_left (h_bound τ hτ v) (norm_nonneg v))
    hboundv_int (Filter.Eventually.of_forall fun v τ hτ ↦ (h_ode τ hτ v).const_mul ‖v‖)
  exact ⟨by simpa [hcons0] using h0.2, by simpa [hcons1] using h1.2⟩

private lemma continuousWithinAt_moments_of_domination
    {F : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ} {J : (EuclideanSpace ℝ (Fin 3) → ℝ) →
      EuclideanSpace ℝ (Fin 3) → ℝ}
    (hF_int : ∀ t : ℝ, 0 ≤ t → Integrable (F t))
    (hFv_int : ∀ t : ℝ, 0 ≤ t → Integrable (fun v ↦ ‖v‖ * F t v))
    (h_ode : ∀ t : ℝ, 0 ≤ t → ∀ v,
      HasDerivWithinAt (fun x ↦ F x v) (J (F t) v - F t v) (Set.Ici 0) t)
    (h_dom : ∀ t : ℝ, 0 ≤ t → ∃ δ > 0, ∃ bound : EuclideanSpace ℝ (Fin 3) → ℝ,
      Integrable bound ∧ Integrable (fun v ↦ ‖v‖ * bound v) ∧
      ∀ τ ∈ Set.Ici (0 : ℝ) ∩ Set.Ioo (t - δ) (t + δ), ∀ v, |J (F τ) v - F τ v| ≤ bound v)
    {t : ℝ} (ht : 0 ≤ t) :
    ContinuousWithinAt (fun τ ↦ ∫ v : EuclideanSpace ℝ (Fin 3), F τ v) (Set.Ici 0) t ∧
      ContinuousWithinAt (fun τ ↦ ∫ v : EuclideanSpace ℝ (Fin 3), ‖v‖ * F τ v) (Set.Ici 0) t := by
  obtain ⟨δ, hδ_pos, bound, hbound_int, hboundv_int, h_bound⟩ := h_dom t ht
  let U : Set ℝ := Set.Ici (0 : ℝ) ∩ Set.Ioo (t - δ) (t + δ)
  have hU_convex : Convex ℝ U := (convex_Ici 0).inter (convex_Ioo _ _)
  have ht_mem : t ∈ U := ⟨ht, sub_lt_self t hδ_pos, lt_add_of_pos_right t hδ_pos⟩
  have hU_nhds : U ∈ nhdsWithin t (Set.Ici 0) :=
    inter_mem_nhdsWithin _ (isOpen_Ioo.mem_nhds ⟨sub_lt_self t hδ_pos,
      lt_add_of_pos_right t hδ_pos⟩)
  have hmvt : ∀ τ ∈ U, ∀ v : EuclideanSpace ℝ (Fin 3), ‖F τ v - F t v‖ ≤ δ * bound v := by
    intro τ hτ v
    have hdiff : ∀ x ∈ U, HasDerivWithinAt (fun s ↦ F s v) (J (F x) v - F x v) U x :=
      fun x hx ↦ (h_ode x hx.1 v).mono Set.inter_subset_left
    have hle := hU_convex.norm_image_sub_le_of_norm_hasDerivWithin_le hdiff
      (fun x hx ↦ by rw [Real.norm_eq_abs]; exact h_bound x hx v) ht_mem hτ
    have hdist : ‖τ - t‖ ≤ δ := by
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [hτ.2.1], by linarith [hτ.2.2]⟩
    calc ‖F τ v - F t v‖ ≤ bound v * ‖τ - t‖ := hle
      _ ≤ bound v * δ := mul_le_mul_of_nonneg_left hdist ((abs_nonneg _).trans (h_bound t ht_mem v))
      _ = δ * bound v := mul_comm _ _
  have hF_meas : ∀ᶠ τ in nhdsWithin t (Set.Ici 0), AEStronglyMeasurable (F τ) volume :=
    Filter.eventually_of_mem self_mem_nhdsWithin fun τ (hτ : 0 ≤ τ) ↦
      (hF_int τ hτ).aestronglyMeasurable
  have hF_lim : ∀ v : EuclideanSpace ℝ (Fin 3),
      Tendsto (fun τ ↦ F τ v) (nhdsWithin t (Set.Ici 0)) (𝓝 (F t v)) :=
    fun v ↦ (h_ode t ht v).continuousWithinAt
  have hbound_F : ∀ᶠ τ in nhdsWithin t (Set.Ici 0),
      ∀ᵐ v ∂volume, ‖F τ v‖ ≤ ‖F t v‖ + δ * bound v := by
    filter_upwards [hU_nhds] with τ hτ
    refine Filter.Eventually.of_forall fun v ↦ ?_
    have htri : ‖F τ v‖ ≤ ‖F t v‖ + ‖F τ v - F t v‖ := by
      calc ‖F τ v‖ = ‖F t v + (F τ v - F t v)‖ := by congr 1; ring
        _ ≤ ‖F t v‖ + ‖F τ v - F t v‖ := norm_add_le _ _
    linarith [hmvt τ hτ v]
  have hcont0 : ContinuousWithinAt (fun τ ↦ ∫ v, F τ v) (Set.Ici 0) t :=
    tendsto_integral_filter_of_dominated_convergence
      (fun v ↦ ‖F t v‖ + δ * bound v)
      hF_meas hbound_F ((hF_int t ht).norm.add (hbound_int.const_mul δ))
      (Filter.Eventually.of_forall hF_lim)
  have hFv_meas : ∀ᶠ τ in nhdsWithin t (Set.Ici 0),
      AEStronglyMeasurable (fun v ↦ ‖v‖ * F τ v) volume :=
    Filter.eventually_of_mem self_mem_nhdsWithin fun τ (hτ : 0 ≤ τ) ↦
      continuous_norm.aestronglyMeasurable.mul (hF_int τ hτ).aestronglyMeasurable
  have hbound_Fv : ∀ᶠ τ in nhdsWithin t (Set.Ici 0),
      ∀ᵐ v ∂volume, ‖‖v‖ * F τ v‖ ≤ ‖‖v‖ * F t v‖ + δ * (‖v‖ * bound v) := by
    filter_upwards [hU_nhds] with τ hτ
    refine Filter.Eventually.of_forall fun v ↦ ?_
    have htri : ‖‖v‖ * F τ v‖ ≤ ‖‖v‖ * F t v‖ + ‖‖v‖ * (F τ v - F t v)‖ := by
      calc ‖‖v‖ * F τ v‖ = ‖‖v‖ * F t v + ‖v‖ * (F τ v - F t v)‖ := by congr 1; ring
        _ ≤ ‖‖v‖ * F t v‖ + ‖‖v‖ * (F τ v - F t v)‖ := norm_add_le _ _
    have hmul : ‖‖v‖ * (F τ v - F t v)‖ ≤ δ * (‖v‖ * bound v) := by
      rw [norm_mul, norm_norm]
      linarith [mul_le_mul_of_nonneg_left (hmvt τ hτ v) (norm_nonneg v)]
    linarith
  have hcont1 : ContinuousWithinAt (fun τ ↦ ∫ v, ‖v‖ * F τ v) (Set.Ici 0) t :=
    tendsto_integral_filter_of_dominated_convergence
      (fun v ↦ ‖‖v‖ * F t v‖ + δ * (‖v‖ * bound v))
      hFv_meas hbound_Fv ((hFv_int t ht).norm.add (hboundv_int.const_mul δ))
      (Filter.Eventually.of_forall fun v ↦ tendsto_const_nhds.mul (hF_lim v))
  exact ⟨hcont0, hcont1⟩

private lemma moments_local_const_on_Ici
    {F : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ} {J : (EuclideanSpace ℝ (Fin 3) → ℝ) →
      EuclideanSpace ℝ (Fin 3) → ℝ}
    (hF_int : ∀ t : ℝ, 0 ≤ t → Integrable (F t))
    (hFv_int : ∀ t : ℝ, 0 ≤ t → Integrable (fun v ↦ ‖v‖ * F t v))
    (h_ode : ∀ t : ℝ, 0 ≤ t → ∀ v,
      HasDerivWithinAt (fun x ↦ F x v) (J (F t) v - F t v) (Set.Ici 0) t)
    (h_dom : ∀ t : ℝ, 0 ≤ t → ∃ δ > 0, ∃ bound : EuclideanSpace ℝ (Fin 3) → ℝ,
      Integrable bound ∧ Integrable (fun v ↦ ‖v‖ * bound v) ∧
      ∀ τ ∈ Set.Ici (0 : ℝ) ∩ Set.Ioo (t - δ) (t + δ), ∀ v, |J (F τ) v - F τ v| ≤ bound v)
    {t : ℝ} (ht : 0 ≤ t) {ε : ℝ} (hε : 0 < ε)
    (hcons : ∀ τ ∈ Set.Ici (0 : ℝ) ∩ Set.Ioo (t - ε) (t + ε),
      (∫ v : EuclideanSpace ℝ (Fin 3), J (F τ) v - F τ v) = 0 ∧
        (∫ v : EuclideanSpace ℝ (Fin 3), ‖v‖ * (J (F τ) v - F τ v)) = 0) :
    ∃ r > 0, ∀ τ ∈ Set.Ici (0 : ℝ) ∩ Set.Ioo (t - r) (t + r),
      (∫ v : EuclideanSpace ℝ (Fin 3), F τ v) = (∫ v : EuclideanSpace ℝ (Fin 3), F t v) ∧
        (∫ v : EuclideanSpace ℝ (Fin 3), ‖v‖ * F τ v) =
          (∫ v : EuclideanSpace ℝ (Fin 3), ‖v‖ * F t v) := by
  obtain ⟨δ, hδ_pos, bound, hbound_int, hboundv_int, h_bound⟩ := h_dom t ht
  let r : ℝ := min δ ε
  have hr_pos : 0 < r := lt_min hδ_pos hε
  let W : Set ℝ := Set.Ioi (0 : ℝ) ∩ Set.Ioo (t - r) (t + r)
  have hW_open : IsOpen W := isOpen_Ioi.inter isOpen_Ioo
  have hW_conn : IsPreconnected W := ((convex_Ioi 0).inter (convex_Ioo _ _)).isPreconnected
  have hW_sub_dom : W ⊆ Set.Ici (0 : ℝ) ∩ Set.Ioo (t - δ) (t + δ) := fun τ hτ ↦
    ⟨hτ.1.le, lt_of_le_of_lt (by linarith [min_le_left δ ε]) hτ.2.1,
      lt_of_lt_of_le hτ.2.2 (by linarith [min_le_left δ ε])⟩
  have hW_sub_cons : W ⊆ Set.Ici (0 : ℝ) ∩ Set.Ioo (t - ε) (t + ε) := fun τ hτ ↦
    ⟨hτ.1.le, lt_of_le_of_lt (by linarith [min_le_right δ ε]) hτ.2.1,
      lt_of_lt_of_le hτ.2.2 (by linarith [min_le_right δ ε])⟩
  have hderiv_W : ∀ τ ∈ W,
      HasDerivAt (fun x ↦ ∫ v : EuclideanSpace ℝ (Fin 3), F x v) 0 τ ∧
        HasDerivAt (fun x ↦ ∫ v : EuclideanSpace ℝ (Fin 3), ‖v‖ * F x v) 0 τ := fun τ hτ ↦ by
    have h_ode_W : ∀ x ∈ W, ∀ v, HasDerivAt (fun s ↦ F s v) (J (F x) v - F x v) x := fun x hx v ↦
      (h_ode x hx.1.le v).hasDerivAt (mem_of_superset (isOpen_Ioi.mem_nhds hx.1)
        Set.Ioi_subset_Ici_self)
    exact hasDerivAt_moments_of_solution (hW_open.mem_nhds hτ)
      (fun x hx ↦ hF_int x hx.1.le) (hFv_int τ hτ.1.le) hbound_int hboundv_int h_ode_W
      (fun x hx v ↦ h_bound x (hW_sub_dom hx) v)
      (hcons τ (hW_sub_cons hτ)).1 (hcons τ (hW_sub_cons hτ)).2
  have hconst0 : ∀ x ∈ W, ∀ y ∈ W,
      (∫ v : EuclideanSpace ℝ (Fin 3), F x v) = ∫ v : EuclideanSpace ℝ (Fin 3), F y v :=
    fun x hx y hy ↦ hW_open.is_const_of_deriv_eq_zero hW_conn
      (fun z hz ↦ (hderiv_W z hz).1.differentiableAt.differentiableWithinAt)
      (fun z hz ↦ (hderiv_W z hz).1.deriv) hx hy
  have hconst1 : ∀ x ∈ W, ∀ y ∈ W,
      (∫ v : EuclideanSpace ℝ (Fin 3), ‖v‖ * F x v) =
        ∫ v : EuclideanSpace ℝ (Fin 3), ‖v‖ * F y v :=
    fun x hx y hy ↦ hW_open.is_const_of_deriv_eq_zero hW_conn
      (fun z hz ↦ (hderiv_W z hz).2.differentiableAt.differentiableWithinAt)
      (fun z hz ↦ (hderiv_W z hz).2.deriv) hx hy
  have hW_at_zero : (0 : ℝ) ∈ Set.Ioi (t - r) →
      ∃ c0 c1 : ℝ, (∀ x ∈ W, (∫ v, F x v) = c0 ∧ (∫ v, ‖v‖ * F x v) = c1) ∧
        (∫ v, F 0 v) = c0 ∧ (∫ v, ‖v‖ * F 0 v) = c1 := by
    intro h0_gt
    have h0_mem : ∀ s : ℝ, 0 < s → s < min (t + r) 1 → s ∈ W := fun s hs0 hs1 ↦
      ⟨hs0, lt_trans h0_gt hs0, lt_of_lt_of_le hs1 (min_le_left _ _)⟩
    have htop_pos : 0 < min (t + r) 1 := lt_min (by linarith) zero_lt_one
    let p : ℝ := min (t + r) 1 / 2
    have hpW : p ∈ W := h0_mem p (half_pos htop_pos) (half_lt_self htop_pos)
    refine ⟨∫ v, F p v, ∫ v, ‖v‖ * F p v,
      fun x hx ↦ ⟨hconst0 x hx p hpW, hconst1 x hx p hpW⟩, ?_, ?_⟩
    · have htend := (continuousWithinAt_moments_of_domination hF_int hFv_int h_ode h_dom le_rfl).1
        |>.mono_left (nhdsWithin_mono 0 Set.Ioi_subset_Ici_self)
      have h_ev : ∀ᶠ s in nhdsWithin (0 : ℝ) (Set.Ioi 0), (∫ v, F s v) = ∫ v, F p v := by
        filter_upwards [inter_mem_nhdsWithin (Set.Ioi 0) (isOpen_Iio.mem_nhds htop_pos)] with s hs
        exact hconst0 s (h0_mem s hs.1 hs.2) p hpW
      exact tendsto_nhds_unique (Tendsto.congr' h_ev htend) tendsto_const_nhds
    · have htend := (continuousWithinAt_moments_of_domination hF_int hFv_int h_ode h_dom le_rfl).2
        |>.mono_left (nhdsWithin_mono 0 Set.Ioi_subset_Ici_self)
      have h_ev : ∀ᶠ s in nhdsWithin (0 : ℝ) (Set.Ioi 0),
          (∫ v, ‖v‖ * F s v) = ∫ v, ‖v‖ * F p v := by
        filter_upwards [inter_mem_nhdsWithin (Set.Ioi 0) (isOpen_Iio.mem_nhds htop_pos)] with s hs
        exact hconst1 s (h0_mem s hs.1 hs.2) p hpW
      exact tendsto_nhds_unique (Tendsto.congr' h_ev htend) tendsto_const_nhds
  refine ⟨r, hr_pos, fun τ hτ ↦ ?_⟩
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · obtain ⟨c0, c1, hcW, hc0, hc1⟩ := hW_at_zero (by simpa using hr_pos)
    rcases eq_or_lt_of_le hτ.1 with rfl | hτ_pos
    · exact ⟨rfl, rfl⟩
    · exact ⟨(hcW τ ⟨hτ_pos, hτ.2⟩).1.trans hc0.symm, (hcW τ ⟨hτ_pos, hτ.2⟩).2.trans hc1.symm⟩
  · have htW : t ∈ W := ⟨ht_pos, sub_lt_self t hr_pos, lt_add_of_pos_right t hr_pos⟩
    rcases eq_or_lt_of_le hτ.1 with rfl | hτ_pos
    · obtain ⟨c0, c1, hcW, hc0, hc1⟩ := hW_at_zero hτ.2.1
      exact ⟨hc0.trans (hcW t htW).1.symm, hc1.trans (hcW t htW).2.symm⟩
    · exact ⟨hconst0 τ ⟨hτ_pos, hτ.2⟩ t htW, hconst1 τ ⟨hτ_pos, hτ.2⟩ t htW⟩

/-- Integrating-factor uniqueness on `[0, ∞)`: any solution of `∂_t F(t, v) = J⁰(v) - F(t, v)`
with `F 0 = F₀` equals `bgkRelaxationSolution stat F₀ t v` for all `0 ≤ t`. -/
theorem bgk_unique_of_target_eq
    {stat : RelativisticStatistics} {F₀ : EuclideanSpace ℝ (Fin 3) → ℝ}
    {F : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ}
    (hF_init : F 0 = F₀)
    (h_ode : ∀ t : ℝ, 0 ≤ t → ∀ v,
      HasDerivWithinAt (fun x ↦ F x v) (globalEquilibrium stat v - F t v) (Set.Ici 0) t)
    {t : ℝ} (ht : 0 ≤ t) (v : EuclideanSpace ℝ (Fin 3)) :
    F t v = bgkRelaxationSolution stat F₀ t v := by
  let g : ℝ → ℝ := fun s ↦ Real.exp s * (F s v - globalEquilibrium stat v)
  have hg_zero : ∀ s ∈ Set.Ici (0 : ℝ), HasDerivWithinAt g 0 (Set.Ici 0) s := fun s hs ↦
    ((Real.hasDerivAt_exp s).hasDerivWithinAt.mul
      ((h_ode s hs v).sub_const (globalEquilibrium stat v))).congr_deriv (by ring)
  have hnorm := (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0)
    hg_zero (fun _ _ ↦ by norm_num) (le_rfl : (0 : ℝ) ∈ Set.Ici 0) ht
  have hg_eq : g t = g 0 := sub_eq_zero.mp (norm_le_zero_iff.mp (by simpa using hnorm))
  dsimp only [g] at hg_eq
  rw [Real.exp_zero, one_mul, hF_init] at hg_eq
  have hdiff : F t v - globalEquilibrium stat v =
      Real.exp (-t) * (F₀ v - globalEquilibrium stat v) := by
    calc F t v - globalEquilibrium stat v
        = Real.exp (-t) * (Real.exp t * (F t v - globalEquilibrium stat v)) := by
          rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
      _ = Real.exp (-t) * (F₀ v - globalEquilibrium stat v) := by rw [hg_eq]
  rw [bgkRelaxationSolution_apply]
  linarith

private lemma bgk_unique_of_local_conservation_Ici
    {stat : RelativisticStatistics} {F₀ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (h_num : (∫ v : EuclideanSpace ℝ (Fin 3), F₀ v) =
      ∫ v : EuclideanSpace ℝ (Fin 3), globalEquilibrium stat v)
    (h_eng : (∫ v : EuclideanSpace ℝ (Fin 3), ‖v‖ * F₀ v) =
      ∫ v : EuclideanSpace ℝ (Fin 3), ‖v‖ * globalEquilibrium stat v)
    {F : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ}
    (hF_init : F 0 = F₀)
    (hF_int : ∀ t : ℝ, 0 ≤ t → Integrable (F t))
    (hFv_int : ∀ t : ℝ, 0 ≤ t → Integrable (fun v ↦ ‖v‖ * F t v))
    (h_ode : ∀ t : ℝ, 0 ≤ t → ∀ v,
      HasDerivWithinAt (fun x ↦ F x v) (juttnerCollisionTarget stat (F t) v - F t v)
        (Set.Ici 0) t)
    (h_dom : ∀ t : ℝ, 0 ≤ t → ∃ δ > 0, ∃ bound : EuclideanSpace ℝ (Fin 3) → ℝ,
      Integrable bound ∧ Integrable (fun v ↦ ‖v‖ * bound v) ∧
      ∀ τ ∈ Set.Ici (0 : ℝ) ∩ Set.Ioo (t - δ) (t + δ), ∀ v,
        |juttnerCollisionTarget stat (F τ) v - F τ v| ≤ bound v)
    (h_local_cons : ∀ f : EuclideanSpace ℝ (Fin 3) → ℝ,
      (∫ v, f v) = (∫ v, globalEquilibrium stat v) →
      (∫ v, ‖v‖ * f v) = (∫ v, ‖v‖ * globalEquilibrium stat v) →
      ∃ ε : ℝ, 0 < ε ∧ ∀ (g : EuclideanSpace ℝ (Fin 3) → ℝ),
        Integrable g → Integrable (fun v ↦ ‖v‖ * g v) →
        |(∫ v, g v) - (∫ v, f v)| < ε → |(∫ v, ‖v‖ * g v) - (∫ v, ‖v‖ * f v)| < ε →
        (∫ v, juttnerCollisionTarget stat g v - g v) = 0 ∧
          (∫ v, ‖v‖ * (juttnerCollisionTarget stat g v - g v)) = 0)
    {t : ℝ} (ht : 0 ≤ t) (v : EuclideanSpace ℝ (Fin 3)) :
    F t v = bgkRelaxationSolution stat F₀ t v := by
  let M0 : ℝ := ∫ v, globalEquilibrium stat v
  let M1 : ℝ := ∫ v, ‖v‖ * globalEquilibrium stat v
  let T : Set (Set.Ici (0 : ℝ)) := {x | (∫ v, F x.1 v) = M0 ∧ (∫ v, ‖v‖ * F x.1 v) = M1}
  have hcont0 : Continuous (fun x : Set.Ici (0 : ℝ) ↦ ∫ v, F x.1 v) :=
    continuousOn_iff_continuous_domRestrict.mp fun s hs ↦
      (continuousWithinAt_moments_of_domination hF_int hFv_int h_ode h_dom hs).1
  have hcont1 : Continuous (fun x : Set.Ici (0 : ℝ) ↦ ∫ v, ‖v‖ * F x.1 v) :=
    continuousOn_iff_continuous_domRestrict.mp fun s hs ↦
      (continuousWithinAt_moments_of_domination hF_int hFv_int h_ode h_dom hs).2
  have hT_closed : IsClosed T :=
    (isClosed_eq hcont0 continuous_const).inter (isClosed_eq hcont1 continuous_const)
  have hT_open : IsOpen T := by
    rw [isOpen_iff_mem_nhds]
    intro x hx
    obtain ⟨η, hη_pos, hη_cons⟩ := h_local_cons (F x.1) hx.1 hx.2
    have h_ev : ∀ᶠ τ : Set.Ici (0 : ℝ) in 𝓝 x,
        |(∫ w, F τ.1 w) - (∫ w, F x.1 w)| < η ∧
          |(∫ w, ‖w‖ * F τ.1 w) - (∫ w, ‖w‖ * F x.1 w)| < η := by
      have h0 : ContinuousAt (fun τ : Set.Ici (0 : ℝ) ↦ |(∫ w, F τ.1 w) - (∫ w, F x.1 w)|) x :=
        (hcont0.continuousAt.sub continuousAt_const).abs
      have h1 : ContinuousAt (fun τ : Set.Ici (0 : ℝ) ↦
          |(∫ w, ‖w‖ * F τ.1 w) - (∫ w, ‖w‖ * F x.1 w)|) x :=
        (hcont1.continuousAt.sub continuousAt_const).abs
      exact (h0.eventually (gt_mem_nhds (by simpa using hη_pos))).and
        (h1.eventually (gt_mem_nhds (by simpa using hη_pos)))
    obtain ⟨ε, hε_pos, hε_ball⟩ := Metric.eventually_nhds_iff.mp h_ev
    have hcons : ∀ τ ∈ Set.Ici (0 : ℝ) ∩ Set.Ioo (x.1 - ε) (x.1 + ε),
        (∫ w, juttnerCollisionTarget stat (F τ) w - F τ w) = 0 ∧
          (∫ w, ‖w‖ * (juttnerCollisionTarget stat (F τ) w - F τ w)) = 0 := by
      intro τ hτ
      have hdist : dist (⟨τ, hτ.1⟩ : Set.Ici (0 : ℝ)) x < ε := by
        change |τ - x.1| < ε
        rw [abs_sub_lt_iff]
        exact ⟨by linarith [hτ.2.2], by linarith [hτ.2.1]⟩
      have hclose := hε_ball hdist
      exact hη_cons (F τ) (hF_int τ hτ.1) (hFv_int τ hτ.1) hclose.1 hclose.2
    obtain ⟨r, hr_pos, hconst⟩ := moments_local_const_on_Ici
      hF_int hFv_int h_ode h_dom x.2 hε_pos hcons
    refine mem_nhds_iff.mpr ⟨{y : Set.Ici (0 : ℝ) | y.1 ∈ Set.Ioo (x.1 - r) (x.1 + r)}, ?_,
      isOpen_Ioo.preimage continuous_subtype_val, ⟨sub_lt_self x.1 hr_pos,
        lt_add_of_pos_right x.1 hr_pos⟩⟩
    intro y hy
    have heq := hconst y.1 ⟨y.2, hy⟩
    exact ⟨heq.1.trans hx.1, heq.2.trans hx.2⟩
  have hT_nonempty : T.Nonempty := by
    refine ⟨⟨0, le_rfl⟩, ?_⟩
    change (∫ w, F 0 w) = M0 ∧ (∫ w, ‖w‖ * F 0 w) = M1
    rw [hF_init]
    exact ⟨h_num, h_eng⟩
  have hIci_preconn : PreconnectedSpace (Set.Ici (0 : ℝ)) :=
    Subtype.preconnectedSpace isPreconnected_Ici
  have hT_univ : T = Set.univ := (isClopen_iff.mp ⟨hT_closed, hT_open⟩).resolve_left
    hT_nonempty.ne_empty
  have hmoments : ∀ s : ℝ, 0 ≤ s →
      (∫ w, F s w) = M0 ∧ (∫ w, ‖w‖ * F s w) = M1 := fun s hs ↦ by
    have hsT : (⟨s, hs⟩ : Set.Ici (0 : ℝ)) ∈ T := by rw [hT_univ]; trivial
    exact hsT
  refine bgk_unique_of_target_eq hF_init (fun s hs w ↦ ?_) ht v
  have hm := hmoments s hs
  rw [← juttnerCollisionTarget_eq_globalEquilibrium_of_moments hm.1 hm.2]
  exact h_ode s hs w

/-- Uniqueness for the Maxwell–Boltzmann Cauchy problem (``): every locally
`L¹₁`-dominated solution `F` on `[0, ∞)` with `F 0 = F₀` satisfying `\eqref{initial}` coincides
with `bgkRelaxationSolution .maxwellBoltzmann F₀`. -/
theorem relativisticBGK_maxwellBoltzmann_unique
    {F₀ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (h_num : (∫ v : EuclideanSpace ℝ (Fin 3), F₀ v) =
      ∫ v : EuclideanSpace ℝ (Fin 3), globalEquilibrium .maxwellBoltzmann v)
    (h_eng : (∫ v : EuclideanSpace ℝ (Fin 3), ‖v‖ * F₀ v) =
      ∫ v : EuclideanSpace ℝ (Fin 3), ‖v‖ * globalEquilibrium .maxwellBoltzmann v)
    {F : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ}
    (hF_init : F 0 = F₀)
    (hF_int : ∀ t : ℝ, 0 ≤ t → Integrable (F t))
    (hFv_int : ∀ t : ℝ, 0 ≤ t → Integrable (fun v ↦ ‖v‖ * F t v))
    (h_ode : ∀ t : ℝ, 0 ≤ t → ∀ v,
      HasDerivWithinAt (fun x ↦ F x v)
        (juttnerCollisionTarget .maxwellBoltzmann (F t) v - F t v) (Set.Ici 0) t)
    (h_dom : ∀ t : ℝ, 0 ≤ t → ∃ δ > 0, ∃ bound : EuclideanSpace ℝ (Fin 3) → ℝ,
      Integrable bound ∧ Integrable (fun v ↦ ‖v‖ * bound v) ∧
      ∀ τ ∈ Set.Ici (0 : ℝ) ∩ Set.Ioo (t - δ) (t + δ), ∀ v,
        |juttnerCollisionTarget .maxwellBoltzmann (F τ) v - F τ v| ≤ bound v)
    {t : ℝ} (ht : 0 ≤ t) (v : EuclideanSpace ℝ (Fin 3)) :
    F t v = bgkRelaxationSolution .maxwellBoltzmann F₀ t v := by
  refine bgk_unique_of_local_conservation_Ici h_num h_eng hF_init hF_int hFv_int h_ode h_dom
    ?_ ht v
  intro f hf0 hf1
  have hρ_eq : distDensity f = 8 * Real.pi := by
    rw [distDensity_def, hf0, globalEquilibrium_maxwellBoltzmann_eq, ← distDensity_def,
      distDensity_mbGlobalEquilibrium]
  have hE_eq : (∫ v, ‖v‖ * f v) = 24 * Real.pi := by
    rw [hf1, globalEquilibrium_maxwellBoltzmann_eq, integral_norm_mul_mbGlobalEquilibrium]
  refine ⟨Real.pi, Real.pi_pos, fun g hg_int hgv_int hg0 hg1 ↦ ?_⟩
  have hg_m0 : Real.pi < ∫ v, g v := by
    rw [abs_sub_lt_iff] at hg0
    linarith [hρ_eq, distDensity_def f]
  have hg_m1 : Real.pi < ∫ v, ‖v‖ * g v := by
    rw [abs_sub_lt_iff] at hg1
    linarith [hE_eq, Real.pi_pos]
  have hρg : 0 < distDensity g := by
    rw [distDensity_def]
    linarith [Real.pi_pos]
  have hTg : 0 < distTemp g := by
    rw [distTemp_def]
    exact div_pos (by linarith [Real.pi_pos]) (mul_pos three_pos (by linarith [Real.pi_pos]))
  simpa [juttnerCollisionTarget_maxwellBoltzmann] using
    mbEquilibrium_moment_conservation hρg hTg hg_int hgv_int

/-- Uniqueness for the Bose–Einstein Cauchy problem (``): every locally
`L¹₁`-dominated solution `F` on `[0, ∞)` with `F 0 = F₀` satisfying `\eqref{initial}` stays
strictly below the Apéry ratio threshold by connectedness of `[0, ∞)` and coincides with
`bgkRelaxationSolution .boseEinstein F₀`. -/
theorem relativisticBGK_boseEinstein_unique
    {F₀ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (h_num : (∫ v : EuclideanSpace ℝ (Fin 3), F₀ v) =
      ∫ v : EuclideanSpace ℝ (Fin 3), globalEquilibrium .boseEinstein v)
    (h_eng : (∫ v : EuclideanSpace ℝ (Fin 3), ‖v‖ * F₀ v) =
      ∫ v : EuclideanSpace ℝ (Fin 3), ‖v‖ * globalEquilibrium .boseEinstein v)
    {F : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ}
    (hF_init : F 0 = F₀)
    (hF_int : ∀ t : ℝ, 0 ≤ t → Integrable (F t))
    (hFv_int : ∀ t : ℝ, 0 ≤ t → Integrable (fun v ↦ ‖v‖ * F t v))
    (h_ode : ∀ t : ℝ, 0 ≤ t → ∀ v,
      HasDerivWithinAt (fun x ↦ F x v)
        (juttnerCollisionTarget .boseEinstein (F t) v - F t v) (Set.Ici 0) t)
    (h_dom : ∀ t : ℝ, 0 ≤ t → ∃ δ > 0, ∃ bound : EuclideanSpace ℝ (Fin 3) → ℝ,
      Integrable bound ∧ Integrable (fun v ↦ ‖v‖ * bound v) ∧
      ∀ τ ∈ Set.Ici (0 : ℝ) ∩ Set.Ioo (t - δ) (t + δ), ∀ v,
        |juttnerCollisionTarget .boseEinstein (F τ) v - F τ v| ≤ bound v)
    {t : ℝ} (ht : 0 ≤ t) (v : EuclideanSpace ℝ (Fin 3)) :
    F t v = bgkRelaxationSolution .boseEinstein F₀ t v := by
  refine bgk_unique_of_local_conservation_Ici h_num h_eng hF_init hF_int hFv_int h_ode h_dom
    ?_ ht v
  intro f hf0 hf1
  have hρf : 0 < distDensity f := by
    rw [distDensity_def, hf0]
    exact integral_globalEquilibrium_pos .boseEinstein
  have hTf : 0 < distTemp f := by
    have hpos := distTemp_globalEquilibrium_pos .boseEinstein
    rw [distTemp_def] at hpos ⊢
    rw [hf0, hf1]
    exact hpos
  have hApx : distDensity f / (3 * distTemp f) ^ 3 < aperyRatioBound := by
    have hρ_eq : distDensity f = distDensity boseGlobalEquilibrium := by
      rw [distDensity_def, distDensity_def, hf0, globalEquilibrium_boseEinstein_eq]
    have hT_eq : distTemp f = distTemp boseGlobalEquilibrium := by
      rw [distTemp_def, distTemp_def, hf0, hf1, globalEquilibrium_boseEinstein_eq]
    rw [hρ_eq, hT_eq]
    exact boseRatio_boseGlobalEquilibrium_lt_apery
  let Φ : ℝ × ℝ → ℝ := fun p ↦ p.1 ^ 4 / p.2 ^ 3
  have hΦ_cont : ContinuousAt Φ (∫ v, f v, ∫ v, ‖v‖ * f v) :=
    ContinuousAt.div (continuousAt_fst.pow 4) (continuousAt_snd.pow 3)
      (pow_ne_zero 3 (by
        have hm1 := three_mul_distDensity_mul_distTemp hρf.ne'
        have hpos : 0 < 3 * distDensity f * distTemp f := mul_pos (mul_pos three_pos hρf) hTf
        linarith))
  have hΦ_val : Φ (∫ v, f v, ∫ v, ‖v‖ * f v) = distDensity f / (3 * distTemp f) ^ 3 := by
    dsimp only [Φ]
    have h1 := three_mul_distDensity_mul_distTemp hρf.ne'
    rw [← distDensity_def f, ← h1]
    field_simp [hρf.ne', hTf.ne']
  have h_ev : ∀ᶠ p : ℝ × ℝ in 𝓝 (∫ v, f v, ∫ v, ‖v‖ * f v),
      0 < p.1 ∧ 0 < p.2 ∧ Φ p < aperyRatioBound :=
    (continuousAt_fst.eventually (lt_mem_nhds (by rw [← distDensity_def]; exact hρf))).and
      ((continuousAt_snd.eventually (lt_mem_nhds (by
          rw [← three_mul_distDensity_mul_distTemp hρf.ne']
          exact mul_pos (mul_pos three_pos hρf) hTf))).and
        (hΦ_cont.eventually (gt_mem_nhds (by rw [hΦ_val]; exact hApx))))
  obtain ⟨ε, hε_pos, hε_ball⟩ := Metric.eventually_nhds_iff.mp h_ev
  refine ⟨ε, hε_pos, fun g hg_int hgv_int hg0 hg1 ↦ ?_⟩
  have hdist : dist ((∫ v, g v), (∫ v, ‖v‖ * g v)) ((∫ v, f v), (∫ v, ‖v‖ * f v)) < ε := by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    exact max_lt hg0 hg1
  obtain ⟨hg_m0, hg_m1, hΦ_lt⟩ := hε_ball hdist
  have hρg : 0 < distDensity g := by rw [distDensity_def]; exact hg_m0
  have hTg : 0 < distTemp g := by
    rw [distTemp_def]
    exact div_pos hg_m1 (mul_pos three_pos hg_m0)
  have hApg : distDensity g / (3 * distTemp g) ^ 3 < aperyRatioBound := by
    have h1 := three_mul_distDensity_mul_distTemp hρg.ne'
    have hΦ_g : distDensity g / (3 * distTemp g) ^ 3 = Φ (∫ v, g v, ∫ v, ‖v‖ * g v) := by
      dsimp only [Φ]
      rw [← distDensity_def g, ← h1]
      field_simp [hρg.ne', hTg.ne']
    rwa [hΦ_g]
  simpa [juttnerCollisionTarget_boseEinstein] using
    boseEquilibrium_moment_conservation hρg hTg hApg hg_int hgv_int

/-! ### Coupled Bose–Einstein Existence and Geometric Jüttner Frame Bridge -/

/-- Existence for the coupled Bose–Einstein `(c, γ)` Cauchy system (`main.tex:162–168`):
when `F₀` is nonnegative and shares the zeroth and first radial moments of `J⁰`, taking
`F := bgkRelaxationSolution .boseEinstein F₀` and `c := γ := fun _ ↦ 1` yields a global
nonnegative solution satisfying `0 < c t`, `0 < γ t`, `BoseParamEqs`, the coupled ODE, and
`F 0 = F₀`. -/
theorem bgkRelaxationSolution_solves_boseEinstein_coupled
    {F₀ : EuclideanSpace ℝ (Fin 3) → ℝ} (hF₀_nonneg : ∀ v, 0 ≤ F₀ v)
    (h_num : (∫ v : EuclideanSpace ℝ (Fin 3), F₀ v) =
      ∫ v : EuclideanSpace ℝ (Fin 3), globalEquilibrium .boseEinstein v)
    (h_eng : (∫ v : EuclideanSpace ℝ (Fin 3), ‖v‖ * F₀ v) =
      ∫ v : EuclideanSpace ℝ (Fin 3), ‖v‖ * globalEquilibrium .boseEinstein v) :
    let F := bgkRelaxationSolution .boseEinstein F₀
    let c : ℝ → ℝ := fun _ ↦ 1
    let γ : ℝ → ℝ := fun _ ↦ 1
    F 0 = F₀ ∧
      (∀ t : ℝ, 0 ≤ t → ∀ v : EuclideanSpace ℝ (Fin 3), 0 ≤ F t v) ∧
      (∀ t : ℝ, 0 < c t ∧ 0 < γ t) ∧
      (∀ t : ℝ, BoseParamEqs (c t) (γ t) (distDensity (F t)) (distTemp (F t))) ∧
      (∀ t : ℝ, ∀ v : EuclideanSpace ℝ (Fin 3),
        HasDerivAt (fun s ↦ F s v) (boseProfile (c t) (γ t) v - F t v) t) := by
  intro F c γ
  have hsol := bgkRelaxationSolution_solves_cauchy hF₀_nonneg h_num h_eng
  refine ⟨hsol.1, hsol.2.1, fun _ ↦ ⟨zero_lt_one, zero_lt_one⟩, fun t ↦ ?_, fun t v ↦ ?_⟩
  · have hmom := bgkRelaxationSolution_moments h_num h_eng t
    have hρ_eq : distDensity (F t) = distDensity boseGlobalEquilibrium := by
      rw [distDensity_def, distDensity_def, hmom.1, globalEquilibrium_boseEinstein_eq]
    have hT_eq : distTemp (F t) = distTemp boseGlobalEquilibrium := by
      rw [distTemp_def, distTemp_def, hmom.1, hmom.2, globalEquilibrium_boseEinstein_eq]
    rw [hρ_eq, hT_eq, ← boseProfile_moments_iff zero_lt_one zero_lt_one
      distDensity_boseGlobalEquilibrium_pos distTemp_boseGlobalEquilibrium_pos,
      ← boseGlobalEquilibrium_eq_boseProfile, ← distDensity_def,
      ← three_mul_distDensity_mul_distTemp distDensity_boseGlobalEquilibrium_pos.ne']
    exact ⟨rfl, rfl⟩
  · have hderiv := hsol.2.2 t v
    have htarget : juttnerCollisionTarget .boseEinstein (F t) v = boseProfile (c t) (γ t) v := by
      rw [show F t = bgkRelaxationSolution .boseEinstein F₀ t from rfl,
        juttnerCollisionTarget_bgkRelaxationSolution h_num h_eng t,
        globalEquilibrium_boseEinstein_eq, boseGlobalEquilibrium_eq_boseProfile]
    rw [htarget] at hderiv
    exact hderiv

/-- For `0 < R` and an isotropic `L¹₁`-integrable distribution `F` with `0 < distDensity F` and
`0 < distTemp F`, there exists a unique future-directed unit timelike four-velocity `U_E`,
chemical potential `μ_E`, and temperature `0 < T_E` satisfying `SatisfiesCovariantCancellation R
(maxwellJuttner μ_E T_E R U_E) F`, and every such Jüttner distribution equals
`juttnerCollisionTarget .maxwellBoltzmann F`. -/
theorem juttnerCollisionTarget_eq_unique_maxwellJuttner {R : ℝ}
    {F : EuclideanSpace ℝ (Fin 3) → ℝ} (hR : 0 < R)
    (hF_iso : IsIsotropicDist F) (hF_int : Integrable F)
    (hFv_int : Integrable (fun v ↦ ‖v‖ * F v))
    (hρ : 0 < distDensity F) (hT : 0 < distTemp F) :
    (∃! q : EuclideanSpace ℝ (Fin 4) × ℝ × ℝ,
      flrwMetric (fun _ ↦ R) 0 q.1 q.1 = -1 ∧ 0 < q.1 0 ∧ 0 < q.2.2 ∧
        SatisfiesCovariantCancellation R (maxwellJuttner q.2.1 q.2.2 R q.1) F) ∧
      ∀ (U_E : EuclideanSpace ℝ (Fin 4)) (μ_E T_E : ℝ),
        flrwMetric (fun _ ↦ R) 0 U_E U_E = -1 → 0 < U_E 0 → 0 < T_E →
        SatisfiesCovariantCancellation R (maxwellJuttner μ_E T_E R U_E) F →
        maxwellJuttner μ_E T_E R U_E = juttnerCollisionTarget .maxwellBoltzmann F := by
  refine ⟨existsUnique_maxwellJuttner_frame_of_cancellation hR hF_iso hF_int hFv_int hρ hT, ?_⟩
  intro U_E μ_E T_E hU hU0 hTE hcancel
  rw [juttnerCollisionTarget_maxwellBoltzmann]
  exact maxwellJuttner_eq_mbEquilibrium_of_frame_cancellation hR hTE hU hU0 hF_iso hF_int hFv_int
    hρ hT hcancel

/-- For `0 < R` and an isotropic `L¹₁`-integrable distribution `F` with `0 < distDensity F`,
`0 < distTemp F`, and `distDensity F / (3 * distTemp F) ^ 3 < aperyRatioBound`, there exists a
unique future-directed unit timelike four-velocity `U_E`, chemical potential `μ_E < 0`, and
temperature `0 < T_E` satisfying `SatisfiesCovariantCancellation R (boseJuttner μ_E T_E R U_E) F`,
and every such Jüttner distribution equals `juttnerCollisionTarget .boseEinstein F`. -/
theorem juttnerCollisionTarget_eq_unique_boseJuttner {R : ℝ}
    {F : EuclideanSpace ℝ (Fin 3) → ℝ} (hR : 0 < R)
    (hF_iso : IsIsotropicDist F) (hF_int : Integrable F)
    (hFv_int : Integrable (fun v ↦ ‖v‖ * F v))
    (hρ : 0 < distDensity F) (hT : 0 < distTemp F)
    (h_hi : distDensity F / (3 * distTemp F) ^ 3 < aperyRatioBound) :
    (∃! q : EuclideanSpace ℝ (Fin 4) × ℝ × ℝ,
      flrwMetric (fun _ ↦ R) 0 q.1 q.1 = -1 ∧ 0 < q.1 0 ∧ q.2.1 < 0 ∧ 0 < q.2.2 ∧
        SatisfiesCovariantCancellation R (boseJuttner q.2.1 q.2.2 R q.1) F) ∧
      ∀ (U_E : EuclideanSpace ℝ (Fin 4)) (μ_E T_E : ℝ),
        flrwMetric (fun _ ↦ R) 0 U_E U_E = -1 → 0 < U_E 0 → μ_E < 0 → 0 < T_E →
        SatisfiesCovariantCancellation R (boseJuttner μ_E T_E R U_E) F →
        boseJuttner μ_E T_E R U_E = juttnerCollisionTarget .boseEinstein F := by
  refine ⟨existsUnique_boseJuttner_frame_of_cancellation hR hF_iso hF_int hFv_int hρ hT h_hi, ?_⟩
  intro U_E μ_E T_E hU hU0 hμ hTE hcancel
  rw [juttnerCollisionTarget_boseEinstein]
  exact boseJuttner_eq_boseEquilibrium_of_frame_cancellation hμ hTE hR hU hU0 hF_iso hF_int hFv_int
    hρ hT hcancel

/-- Along `F = bgkRelaxationSolution stat F₀` (under `\eqref{initial}` and isotropic `F₀`), for
every `t : ℝ` and `0 < R`, there exists a unique future-directed unit timelike Jüttner frame
`(U_E, μ_E, T_E)` satisfying `SatisfiesCovariantCancellation R J (F t)`, and its Jüttner
distribution equals `globalEquilibrium stat`. -/
theorem bgkRelaxationSolution_unique_juttner_frame {stat : RelativisticStatistics} {R : ℝ}
    (hR : 0 < R) {F₀ : EuclideanSpace ℝ (Fin 3) → ℝ} (hF₀_iso : IsIsotropicDist F₀)
    (h_num : (∫ v : EuclideanSpace ℝ (Fin 3), F₀ v) =
      ∫ v : EuclideanSpace ℝ (Fin 3), globalEquilibrium stat v)
    (h_eng : (∫ v : EuclideanSpace ℝ (Fin 3), ‖v‖ * F₀ v) =
      ∫ v : EuclideanSpace ℝ (Fin 3), ‖v‖ * globalEquilibrium stat v) (t : ℝ) :
    let F := bgkRelaxationSolution stat F₀
    match stat with
    | .maxwellBoltzmann =>
        (∃! q : EuclideanSpace ℝ (Fin 4) × ℝ × ℝ,
          flrwMetric (fun _ ↦ R) 0 q.1 q.1 = -1 ∧ 0 < q.1 0 ∧ 0 < q.2.2 ∧
            SatisfiesCovariantCancellation R (maxwellJuttner q.2.1 q.2.2 R q.1) (F t)) ∧
          ∀ (U_E : EuclideanSpace ℝ (Fin 4)) (μ_E T_E : ℝ),
            flrwMetric (fun _ ↦ R) 0 U_E U_E = -1 → 0 < U_E 0 → 0 < T_E →
            SatisfiesCovariantCancellation R (maxwellJuttner μ_E T_E R U_E) (F t) →
            maxwellJuttner μ_E T_E R U_E = globalEquilibrium .maxwellBoltzmann
    | .boseEinstein =>
        (∃! q : EuclideanSpace ℝ (Fin 4) × ℝ × ℝ,
          flrwMetric (fun _ ↦ R) 0 q.1 q.1 = -1 ∧ 0 < q.1 0 ∧ q.2.1 < 0 ∧ 0 < q.2.2 ∧
            SatisfiesCovariantCancellation R (boseJuttner q.2.1 q.2.2 R q.1) (F t)) ∧
          ∀ (U_E : EuclideanSpace ℝ (Fin 4)) (μ_E T_E : ℝ),
            flrwMetric (fun _ ↦ R) 0 U_E U_E = -1 → 0 < U_E 0 → μ_E < 0 → 0 < T_E →
            SatisfiesCovariantCancellation R (boseJuttner μ_E T_E R U_E) (F t) →
            boseJuttner μ_E T_E R U_E = globalEquilibrium .boseEinstein := by
  intro F
  obtain ⟨hFt_int, hFtv_int⟩ := bgkRelaxationSolution_integrable h_num h_eng t
  have hFt_iso := isIsotropicDist_bgkRelaxationSolution (stat := stat) hF₀_iso t
  have hmom := bgkRelaxationSolution_moments h_num h_eng t
  have hρ_eq : distDensity (F t) = distDensity (globalEquilibrium stat) := by
    rw [distDensity_def, distDensity_def, hmom.1]
  have hT_eq : distTemp (F t) = distTemp (globalEquilibrium stat) := by
    rw [distTemp_def, distTemp_def, hmom.1, hmom.2]
  have hρ_pos : 0 < distDensity (F t) := by
    rw [hρ_eq, distDensity_def]; exact integral_globalEquilibrium_pos stat
  have hT_pos : 0 < distTemp (F t) := by rw [hT_eq]; exact distTemp_globalEquilibrium_pos stat
  cases stat with
  | maxwellBoltzmann =>
      have hbr := juttnerCollisionTarget_eq_unique_maxwellJuttner hR hFt_iso hFt_int hFtv_int
        hρ_pos hT_pos
      exact ⟨hbr.1, fun U_E μ_E T_E hU hU0 hTE hc ↦ by
        rw [hbr.2 U_E μ_E T_E hU hU0 hTE hc,
          juttnerCollisionTarget_bgkRelaxationSolution h_num h_eng t]⟩
  | boseEinstein =>
      have h_hi : distDensity (F t) / (3 * distTemp (F t)) ^ 3 < aperyRatioBound := by
        rw [hρ_eq, hT_eq, globalEquilibrium_boseEinstein_eq]
        exact boseRatio_boseGlobalEquilibrium_lt_apery
      have hbr := juttnerCollisionTarget_eq_unique_boseJuttner hR hFt_iso hFt_int hFtv_int
        hρ_pos hT_pos h_hi
      exact ⟨hbr.1, fun U_E μ_E T_E hU hU0 hμ hTE hc ↦ by
        rw [hbr.2 U_E μ_E T_E hU hU0 hμ hTE hc,
          juttnerCollisionTarget_bgkRelaxationSolution h_num h_eng t]⟩

private lemma distDensity_distTemp_pos_of_integral_pos {J F : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hJ_int : Integrable J) (hJv_int : Integrable (fun v ↦ ‖v‖ * J v))
    (hJ_pos : ∀ v, 0 < J v)
    (hm0 : (∫ v, J v) = ∫ v, F v) (hm1 : (∫ v, ‖v‖ * J v) = ∫ v, ‖v‖ * F v) :
    0 < distDensity F ∧ 0 < distTemp F := by
  have hJ_int_pos : 0 < ∫ v : EuclideanSpace ℝ (Fin 3), J v := by
    rw [integral_pos_iff_support_of_nonneg (fun v ↦ (hJ_pos v).le) hJ_int]
    have hsup : Function.support J = Set.univ := Set.eq_univ_of_forall fun v ↦ (hJ_pos v).ne'
    rw [hsup, Measure.measure_univ_pos]
    exact NeZero.ne volume
  have hJv_int_pos : 0 < ∫ v : EuclideanSpace ℝ (Fin 3), ‖v‖ * J v := by
    rw [integral_pos_iff_support_of_nonneg
      (fun v ↦ mul_nonneg (norm_nonneg v) (hJ_pos v).le) hJv_int]
    have hball_sub : Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 2 \
        {(0 : EuclideanSpace ℝ (Fin 3))} ⊆
        Function.support (fun v ↦ ‖v‖ * J v) := fun v hv ↦
      mul_ne_zero (norm_ne_zero_iff.mpr (by simpa using hv.2)) (hJ_pos v).ne'
    have hzero : (volume : Measure (EuclideanSpace ℝ (Fin 3)))
        {(0 : EuclideanSpace ℝ (Fin 3))} = 0 := by
      simp
    have hm_pos : 0 < (volume : Measure (EuclideanSpace ℝ (Fin 3)))
        (Metric.ball 0 2 \ {(0 : EuclideanSpace ℝ (Fin 3))}) := by
      rw [measure_sdiff_null hzero]
      exact Metric.isOpen_ball.measure_pos volume ⟨0, Metric.mem_ball_self zero_lt_two⟩
    exact lt_of_lt_of_le hm_pos (measure_mono hball_sub)
  have hρ : 0 < distDensity F := by rw [distDensity_def, ← hm0]; exact hJ_int_pos
  have hT : 0 < distTemp F := by
    rw [distTemp_def, ← hm0, ← hm1]
    exact div_pos hJv_int_pos (mul_pos three_pos hJ_int_pos)
  exact ⟨hρ, hT⟩

/-- Geometric uniqueness for the Maxwell–Boltzmann Cauchy problem: any locally `L¹₁`-dominated
isotropic solution `F` on `[0, ∞)` solving
`∂_t F(t, v) = maxwellJuttner (μ t) (T_E t) R (U_E t) v - F t v` with future-directed unit
timelike `U_E t`, `0 < T_E t`, and covariant cancellation at each `t ≥ 0` coincides with
`bgkRelaxationSolution .maxwellBoltzmann F₀`. -/
theorem relativisticBGK_maxwellBoltzmann_juttner_unique {R : ℝ} (hR : 0 < R)
    {F₀ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (h_num : (∫ v : EuclideanSpace ℝ (Fin 3), F₀ v) =
      ∫ v : EuclideanSpace ℝ (Fin 3), globalEquilibrium .maxwellBoltzmann v)
    (h_eng : (∫ v : EuclideanSpace ℝ (Fin 3), ‖v‖ * F₀ v) =
      ∫ v : EuclideanSpace ℝ (Fin 3), ‖v‖ * globalEquilibrium .maxwellBoltzmann v)
    {F : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ} {U_E : ℝ → EuclideanSpace ℝ (Fin 4)}
    {μ T_E : ℝ → ℝ}
    (hF_init : F 0 = F₀)
    (hF_iso : ∀ t : ℝ, 0 ≤ t → IsIsotropicDist (F t))
    (hF_int : ∀ t : ℝ, 0 ≤ t → Integrable (F t))
    (hFv_int : ∀ t : ℝ, 0 ≤ t → Integrable (fun v ↦ ‖v‖ * F t v))
    (hU : ∀ t : ℝ, 0 ≤ t → flrwMetric (fun _ ↦ R) 0 (U_E t) (U_E t) = -1)
    (hU0 : ∀ t : ℝ, 0 ≤ t → 0 < U_E t 0)
    (hTE : ∀ t : ℝ, 0 ≤ t → 0 < T_E t)
    (hcancel : ∀ t : ℝ, 0 ≤ t →
      SatisfiesCovariantCancellation R (maxwellJuttner (μ t) (T_E t) R (U_E t)) (F t))
    (h_ode : ∀ t : ℝ, 0 ≤ t → ∀ v,
      HasDerivWithinAt (fun x ↦ F x v)
        (maxwellJuttner (μ t) (T_E t) R (U_E t) v - F t v) (Set.Ici 0) t)
    (h_dom : ∀ t : ℝ, 0 ≤ t → ∃ δ > 0, ∃ bound : EuclideanSpace ℝ (Fin 3) → ℝ,
      Integrable bound ∧ Integrable (fun v ↦ ‖v‖ * bound v) ∧
      ∀ τ ∈ Set.Ici (0 : ℝ) ∩ Set.Ioo (t - δ) (t + δ), ∀ v,
        |maxwellJuttner (μ τ) (T_E τ) R (U_E τ) v - F τ v| ≤ bound v)
    {t : ℝ} (ht : 0 ≤ t) (v : EuclideanSpace ℝ (Fin 3)) :
    F t v = bgkRelaxationSolution .maxwellBoltzmann F₀ t v := by
  have hJ_eq : ∀ s : ℝ, 0 ≤ s →
      maxwellJuttner (μ s) (T_E s) R (U_E s) =
        juttnerCollisionTarget .maxwellBoltzmann (F s) := fun s hs ↦ by
    have hU_eq : U_E s = landauLifshitzVelocity :=
      maxwellJuttner_velocity_eq_landauLifshitz hR (hTE s hs) (hU s hs) (hU0 s hs)
        (hF_iso s hs) (hFv_int s hs) (hcancel s hs)
    have hJ_int := integrable_maxwellJuttner (μ_E := μ s) hR (hTE s hs) (hU s hs) (hU0 s hs)
    have hJv_int :=
      integrable_norm_mul_maxwellJuttner (μ_E := μ s) hR (hTE s hs) (hU s hs) (hU0 s hs)
    have hJ_iso : IsIsotropicDist (maxwellJuttner (μ s) (T_E s) R (U_E s)) := by
      rw [hU_eq, show maxwellJuttner (μ s) (T_E s) R landauLifshitzVelocity = fun w ↦
          Real.exp (μ s / T_E s - ‖w‖ / (R * T_E s)) from
        funext (maxwellJuttner_landauLifshitz hR.ne')]
      exact IsIsotropicDist.of_radial fun r ↦ Real.exp (μ s / T_E s - r / (R * T_E s))
    have hmom := (satisfiesCovariantCancellation_eq_moments_iff hR hJ_iso (hF_iso s hs)
      hJ_int (hF_int s hs) hJv_int (hFv_int s hs)).mp (hcancel s hs)
    have ⟨hρ, hT⟩ := distDensity_distTemp_pos_of_integral_pos hJ_int hJv_int
      (fun w ↦ by rw [maxwellJuttner_apply]; exact Real.exp_pos _) hmom.1 hmom.2
    rw [juttnerCollisionTarget_maxwellBoltzmann]
    exact maxwellJuttner_eq_mbEquilibrium_of_frame_cancellation hR (hTE s hs) (hU s hs)
      (hU0 s hs) (hF_iso s hs) (hF_int s hs) (hFv_int s hs) hρ hT (hcancel s hs)
  refine relativisticBGK_maxwellBoltzmann_unique h_num h_eng hF_init hF_int hFv_int
    (fun s hs w ↦ by rw [← hJ_eq s hs]; exact h_ode s hs w) (fun s hs ↦ ?_) ht v
  obtain ⟨δ, hδ, bound, hb0, hb1, hbd⟩ := h_dom s hs
  exact ⟨δ, hδ, bound, hb0, hb1, fun τ hτ w ↦ by rw [← hJ_eq τ hτ.1]; exact hbd τ hτ w⟩

/-- Geometric uniqueness for the Bose–Einstein Cauchy problem: any locally `L¹₁`-dominated
isotropic solution `F` on `[0, ∞)` solving
`∂_t F(t, v) = boseJuttner (μ t) (T_E t) R (U_E t) v - F t v` with future-directed unit
timelike `U_E t`, `μ t < 0`, `0 < T_E t`, and covariant cancellation at each `t ≥ 0` coincides
with `bgkRelaxationSolution .boseEinstein F₀`. -/
theorem relativisticBGK_boseEinstein_juttner_unique {R : ℝ} (hR : 0 < R)
    {F₀ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (h_num : (∫ v : EuclideanSpace ℝ (Fin 3), F₀ v) =
      ∫ v : EuclideanSpace ℝ (Fin 3), globalEquilibrium .boseEinstein v)
    (h_eng : (∫ v : EuclideanSpace ℝ (Fin 3), ‖v‖ * F₀ v) =
      ∫ v : EuclideanSpace ℝ (Fin 3), ‖v‖ * globalEquilibrium .boseEinstein v)
    {F : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ} {U_E : ℝ → EuclideanSpace ℝ (Fin 4)}
    {μ T_E : ℝ → ℝ}
    (hF_init : F 0 = F₀)
    (hF_iso : ∀ t : ℝ, 0 ≤ t → IsIsotropicDist (F t))
    (hF_int : ∀ t : ℝ, 0 ≤ t → Integrable (F t))
    (hFv_int : ∀ t : ℝ, 0 ≤ t → Integrable (fun v ↦ ‖v‖ * F t v))
    (hU : ∀ t : ℝ, 0 ≤ t → flrwMetric (fun _ ↦ R) 0 (U_E t) (U_E t) = -1)
    (hU0 : ∀ t : ℝ, 0 ≤ t → 0 < U_E t 0)
    (hμ : ∀ t : ℝ, 0 ≤ t → μ t < 0)
    (hTE : ∀ t : ℝ, 0 ≤ t → 0 < T_E t)
    (hcancel : ∀ t : ℝ, 0 ≤ t →
      SatisfiesCovariantCancellation R (boseJuttner (μ t) (T_E t) R (U_E t)) (F t))
    (h_ode : ∀ t : ℝ, 0 ≤ t → ∀ v,
      HasDerivWithinAt (fun x ↦ F x v)
        (boseJuttner (μ t) (T_E t) R (U_E t) v - F t v) (Set.Ici 0) t)
    (h_dom : ∀ t : ℝ, 0 ≤ t → ∃ δ > 0, ∃ bound : EuclideanSpace ℝ (Fin 3) → ℝ,
      Integrable bound ∧ Integrable (fun v ↦ ‖v‖ * bound v) ∧
      ∀ τ ∈ Set.Ici (0 : ℝ) ∩ Set.Ioo (t - δ) (t + δ), ∀ v,
        |boseJuttner (μ τ) (T_E τ) R (U_E τ) v - F τ v| ≤ bound v)
    {t : ℝ} (ht : 0 ≤ t) (v : EuclideanSpace ℝ (Fin 3)) :
    F t v = bgkRelaxationSolution .boseEinstein F₀ t v := by
  have hJ_eq : ∀ s : ℝ, 0 ≤ s →
      boseJuttner (μ s) (T_E s) R (U_E s) =
        juttnerCollisionTarget .boseEinstein (F s) := fun s hs ↦ by
    have hU_eq : U_E s = landauLifshitzVelocity :=
      boseJuttner_velocity_eq_landauLifshitz (hμ s hs) (hTE s hs) hR (hU s hs) (hU0 s hs)
        (hF_iso s hs) (hFv_int s hs) (hcancel s hs)
    have hJ_int := integrable_boseJuttner (hμ s hs) (hTE s hs) hR (hU s hs) (hU0 s hs)
    have hJv_int :=
      integrable_norm_mul_boseJuttner (hμ s hs) (hTE s hs) hR (hU s hs) (hU0 s hs)
    have hJ_iso : IsIsotropicDist (boseJuttner (μ s) (T_E s) R (U_E s)) := by
      rw [hU_eq, funext (boseJuttner_landauLifshitz hR.ne')]
      exact isIsotropicDist_boseProfile _ _
    have hmom := (satisfiesCovariantCancellation_eq_moments_iff hR hJ_iso (hF_iso s hs)
      hJ_int (hF_int s hs) hJv_int (hFv_int s hs)).mp (hcancel s hs)
    have ⟨hρ, hT⟩ := distDensity_distTemp_pos_of_integral_pos hJ_int hJv_int
      (boseJuttner_pos (hμ s hs) (hTE s hs) hR (hU s hs) (hU0 s hs)) hmom.1 hmom.2
    rw [juttnerCollisionTarget_boseEinstein]
    exact boseJuttner_eq_boseEquilibrium_of_frame_cancellation (hμ s hs) (hTE s hs) hR
      (hU s hs) (hU0 s hs) (hF_iso s hs) (hF_int s hs) (hFv_int s hs) hρ hT (hcancel s hs)
  refine relativisticBGK_boseEinstein_unique h_num h_eng hF_init hF_int hFv_int
    (fun s hs w ↦ by rw [← hJ_eq s hs]; exact h_ode s hs w) (fun s hs ↦ ?_) ht v
  obtain ⟨δ, hδ, bound, hb0, hb1, hbd⟩ := h_dom s hs
  exact ⟨δ, hδ, bound, hb0, hb1, fun τ hτ w ↦ by rw [← hJ_eq τ hτ.1]; exact hbd τ hτ w⟩

end Papers.arxiv_2104_13405

end
