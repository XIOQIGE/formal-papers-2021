module

/- Source paper attribution (adapted work):
   Title: On self-gravitating polytropic elastic balls
   Author: Simone Calogero
   Source: https://arxiv.org/abs/2104.11126 (arXiv:2104.11126; DOI 10.1007/s00023-022-01205-w)
   Copyright: Copyright (c) 2021 Simone Calogero (retained under license)
   License: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/)
   Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
   Warranty disclaimer: Provided "as-is" without warranties (CC BY 4.0 Section 5).
   Adapted work: AI-generated Lean 4 formalization adapted from the source preprint.
   Non-endorsement: No endorsement by the original author is implied. -/

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Papers.arxiv_2104_11126.Constitutive

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.ParametricFDeriv

/-!
# Lagrangian Kinematics, Nonlinear Wave Equation, and Constant Boundary Shear Boundary Condition

Formalization of Section 2.3 (`\label{lagsec}`, lines 801–931) and the Lagrangian CBS boundary
remark in Section 2.5 (`\label{BC}`, lines 1200–1204) of Simone Calogero,
*On self-gravitating polytropic elastic balls* (`arXiv:2104.11126`).

## Main declarations

* **Eulerian-to-Lagrangian configuration map**:
  - `lagRefRadius`: reference radius `Z = (3 M / (4 π K)) ^ (1 / 3)` (`\label{Q}`, line 818).
  - `lagConfigMap`: radial configuration map `φ_t(r) = (η(t, r) r³) ^ (1 / 3)` (`line 818`),
    with `lagConfigMap_zero`, `lagConfigMap_boundary`, `hasDerivAt_lagConfigMap`,
    `strictMonoOn_lagConfigMap`, `hasDerivWithinAt_lagConfigMap_zero`, and
    `lagConfigMap_advection_eq`.
* **3D deformation gradient, Cauchy–Green tensor, and Jacobian (`lines 838–866, 924–930`)**:
  - `lagDeformation`, `lagDeformationGrad`, `lagCauchyGreen`, `lagJacobian`, `eulerStretches`:
    the 3D radial deformation `Ψ_t(X) = (ψ_t(|X|) / |X|) X`, deformation gradient matrix `F(X)`,
    right Cauchy–Green tensor `C(X) = F(X)ᵀ F(X)` (`lagCauchyGreen_eq_transpose_mul`),
    determinant identity `det_lagDeformationGrad` (`det F(X) = ψ_t'(|X|) (ψ_t(|X|) / |X|)²`),
    and Eulerian principal stretches `λ₁ = η^(2/3) / δ`, `λ₂ = η^(-1/3)`.
* **Lagrangian-to-Eulerian reconstruction & nonlinear wave equation**:
  - `eulerVelOfLag`, `eulerDeltaOfLag`, `eulerEtaOfLag`: Eulerian fields `(u, δ, η)` defined via
    a radial configuration map `ψ(t, z)` and its spatial inverse `φ(t, ·)`.
  - `eulerOfLag_continuity_and_eqseta`: `(u, δ, η)` solves the Eulerian continuity equation
    `\eqref{continuityeq}` and the three `η`-identities `\eqref{eqseta}`, and satisfies the
    comoving boundary condition `u(t, R(t)) = ∂_t R(t)` (`line 911`).
  - `lagNLWCoeffA`, `lagNLWCoeffB`, `IsLagNLWSol`: the coefficients `A(z, ψ, ∂_z ψ)` and
    `B(z, ψ, ∂_z ψ)` and the nonlinear wave equation
    `K ∂_t² ψ - A(z, ψ, ∂_z ψ) ∂_z² ψ + B(z, ψ, ∂_z ψ) / ψ = 0` (`\label{NLW}`, line 884).
  - `eulerMomentum_iff_lagNLW`: equivalence between `IsLagNLWSol` and the force-free Eulerian
    momentum balance `\eqref{equ}_{f ≡ 0}`, with non-vacuity witness
    `eulerMomentum_lagNLW_nonvacuous`.
  - `lagBoundaryShear_iff_bc`: equivalence `δ(t, R(t)) / η(t, R(t)) = y_b ↔
    ψ(t, Z) - y_b Z ∂_z ψ(t, Z) = 0` (`\label{BC}`, line 1202).
* **Source discrepancy counterexample**:
  - `lagConfigMap_deriv_zero_ne_one_counterexample`: refutation of `φ_t'(0) = 1` / `ψ_t'(0) = 1`
    (lines 821, 836) when `δ(t, 0) ≠ 1`.

## Source correspondence

* `Polytropic_prestressed12.tex` §2.3 (`\label{lagsec}`, lines 801–931) and §2.5 (`\label{BC}`,
  lines 1200–1204).

## Formalization Notes

* In `\label{configurationmap}` (`Polytropic_prestressed12.tex`, lines 821 and 836), the center
  derivatives of `φ_t(r) = (η(t, r) r³)^(1/3)` and `ψ_t = φ_t⁻¹` are printed as `φ_t'(0) = 1`
  and `ψ_t'(0) = 1`, whereas `φ_t'(0) = δ(t, 0)^(1/3)` and `ψ_t'(0) = δ(t, 0)^(-1/3)`
  (`lagConfigMap_deriv_zero_ne_one_counterexample`, `hasDerivWithinAt_lagConfigMap_zero`).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology ContDiff

namespace Papers.arxiv_2104_11126

/-! ### 1. Eulerian-to-Lagrangian Configuration Map -/

section ConfigMap

/-- Reference configuration radius `Z = (3 M / (4 π K)) ^ (1 / 3)` (`\label{Q}`, line 818). -/
def lagRefRadius (K M : ℝ) : ℝ := (3 * M / (4 * Real.pi * K)) ^ ((1 : ℝ) / 3)

/-- Defining equation for `lagRefRadius`. -/
theorem lagRefRadius_def (K M : ℝ) :
    lagRefRadius K M = (3 * M / (4 * Real.pi * K)) ^ ((1 : ℝ) / 3) := rfl

/-- Radial configuration map `φ_t(r) = r * η(t, r) ^ (1 / 3)` (`\label{configurationmap}`,
line 818: `(η(t, r) r³) ^ (1 / 3)` for `r ≥ 0` and `η ≥ 0`). -/
def lagConfigMap (K : ℝ) (rho : ℝ → ℝ → ℝ) (t r : ℝ) : ℝ :=
  if r = 0 then 0 else r * avgDensity K rho t r ^ ((1 : ℝ) / 3)

/-- Defining equation for `lagConfigMap`. -/
theorem lagConfigMap_def (K : ℝ) (rho : ℝ → ℝ → ℝ) (t r : ℝ) :
    lagConfigMap K rho t r =
      if r = 0 then 0 else r * avgDensity K rho t r ^ ((1 : ℝ) / 3) := rfl

/-- Cube-root formula `lagConfigMap K rho t r = (avgDensity K rho t r * r ^ 3) ^ (1 / 3)` for
`r ≥ 0` and `avgDensity K rho t r ≥ 0` (`\label{Q}`, line 818). -/
theorem lagConfigMap_eq_cubeRoot {K : ℝ} {rho : ℝ → ℝ → ℝ} {t r : ℝ}
    (hr : 0 ≤ r) (hη : 0 ≤ avgDensity K rho t r) :
    lagConfigMap K rho t r = (avgDensity K rho t r * r ^ 3) ^ ((1 : ℝ) / 3) := by
  rcases eq_or_lt_of_le hr with rfl | hpos
  · simp [lagConfigMap_def]
  · rw [lagConfigMap_def, ite_eq_right hpos.ne', Real.mul_rpow hη (pow_nonneg hr 3),
      ← Real.rpow_natCast r 3, ← Real.rpow_mul hr]
    norm_num; ring

/-- At the center `r = 0`, `φ_t(0) = 0` (line 821). -/
@[simp]
theorem lagConfigMap_zero (K : ℝ) (rho : ℝ → ℝ → ℝ) (t : ℝ) :
    lagConfigMap K rho t 0 = 0 := by
  simp [lagConfigMap_def]

/-- At the boundary `r = R(t) > 0`, `φ_t(R(t)) = Z` where `M = m(t, R(t))` is the enclosed total
mass (`\label{Q}`, line 821). -/
theorem lagConfigMap_boundary {K : ℝ} {rho : ℝ → ℝ → ℝ} {t R : ℝ}
    (hK : 0 < K) (hR : 0 < R) (hm : 0 ≤ enclosedMass rho t R) :
    lagConfigMap K rho t R = lagRefRadius K (enclosedMass rho t R) := by
  have hpi := Real.pi_pos
  have hη : avgDensity K rho t R = 3 * enclosedMass rho t R / (4 * Real.pi * K * R ^ 3) := by
    rw [avgDensity_def]; field_simp
  have hq_nn : 0 ≤ 3 * enclosedMass rho t R / (4 * Real.pi * K) := by positivity
  rw [lagConfigMap_def, ite_eq_right hR.ne', hη, lagRefRadius_def,
    show 3 * enclosedMass rho t R / (4 * Real.pi * K * R ^ 3) =
      (3 * enclosedMass rho t R / (4 * Real.pi * K)) * (R ^ 3)⁻¹ by field_simp,
    Real.mul_rpow hq_nn (inv_nonneg.mpr (pow_nonneg hR.le 3)),
    Real.inv_rpow (pow_nonneg hR.le 3), ← Real.rpow_natCast R 3, ← Real.rpow_mul hR.le]
  norm_num; field_simp

/-- Radial derivative `φ_t'(r) = (ρ(t, r) / K) / η(t, r) ^ (2 / 3) = δ(t, r) / η(t, r) ^ (2 / 3)`
for `r ∈ (0, R(t))` (line 856). -/
theorem hasDerivAt_lagConfigMap {K T : ℝ} {R : ℝ → ℝ} {rho pRad pTan u : ℝ → ℝ → ℝ}
    (hball : IsStronglyRegularBallWith T R rho pRad pTan u) (hK : 0 < K)
    {t : ℝ} (ht : t ∈ Icc 0 T) {r : ℝ} (hr : r ∈ Ioo 0 (R t)) :
    HasDerivAt (lagConfigMap K rho t)
      ((rho t r / K) / avgDensity K rho t r ^ ((2 : ℝ) / 3)) r := by
  have hη_pos : 0 < avgDensity K rho t r := hball.avgDensity_pos hK ht ⟨hr.1, hr.2.le⟩
  have heta := hasDerivAt_avgDensity hball hK ht hr
  have hrpow : HasDerivAt (fun s ↦ avgDensity K rho t s ^ ((1 : ℝ) / 3))
      (-(3 / r) * (avgDensity K rho t r - rho t r / K) * ((1 : ℝ) / 3) *
        avgDensity K rho t r ^ ((1 : ℝ) / 3 - 1)) r :=
    heta.rpow_const (Or.inl hη_pos.ne')
  have hev : lagConfigMap K rho t =ᶠ[𝓝 r] fun s ↦ s * avgDensity K rho t s ^ ((1 : ℝ) / 3) := by
    filter_upwards [Ioo_mem_nhds hr.1 hr.2] with s hs
    simp [lagConfigMap_def, hs.1.ne']
  refine (((hasDerivAt_id r).mul hrpow).congr_of_eventuallyEq hev).congr_deriv ?_
  have hpow : avgDensity K rho t r ^ ((1 : ℝ) / 3 - 1) =
      (avgDensity K rho t r ^ ((2 : ℝ) / 3))⁻¹ := by
    rw [show (1 : ℝ) / 3 - 1 = -((2 : ℝ) / 3) by norm_num, Real.rpow_neg hη_pos.le]
  have hmul : avgDensity K rho t r ^ ((1 : ℝ) / 3) * avgDensity K rho t r ^ ((2 : ℝ) / 3) =
      avgDensity K rho t r := by
    rw [← Real.rpow_add hη_pos]; norm_num
  have hrne := hr.1.ne'
  have hKne := hK.ne'
  have hη2 : avgDensity K rho t r ^ ((2 : ℝ) / 3) ≠ 0 := (Real.rpow_pos_of_pos hη_pos _).ne'
  have h13 : avgDensity K rho t r ^ ((1 : ℝ) / 3) =
      avgDensity K rho t r / avgDensity K rho t r ^ ((2 : ℝ) / 3) := by
    field_simp [hη2]; exact hmul
  dsimp only [id_eq]
  rw [hpow, h13]; field_simp [hrne, hKne, hη2]; ring

/-- Continuity of `lagConfigMap K rho t` on `[0, R(t)]` for a strongly regular ball. -/
theorem continuousOn_lagConfigMap {K T : ℝ} {R : ℝ → ℝ} {rho pRad pTan u : ℝ → ℝ → ℝ}
    (hball : IsStronglyRegularBallWith T R rho pRad pTan u) (hK : 0 < K)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    ContinuousOn (lagConfigMap K rho t) (Icc 0 (R t)) := by
  intro r hr
  rcases eq_or_lt_of_le hr.1 with rfl | hrpos
  · rw [ContinuousWithinAt, lagConfigMap_zero]
    have hlim_η : Tendsto (fun s ↦ if s = 0 then rho t 0 / K else avgDensity K rho t s)
        (𝓝[Icc 0 (R t)] 0) (𝓝 (rho t 0 / K)) := by
      rw [Metric.tendsto_nhdsWithin_nhds]
      intro ε hε
      obtain ⟨δ₁, hδ₁, hclose⟩ :=
        Metric.tendsto_nhdsWithin_nhds.1 (hball.tendsto_avgDensity_zero hK ht) ε hε
      refine ⟨δ₁, hδ₁, fun s hs hdist ↦ ?_⟩
      rcases eq_or_lt_of_le hs.1 with rfl | hspos
      · simp [hε]
      · simpa [hspos.ne'] using hclose hspos hdist
    have hpow := ((Real.continuous_rpow_const (by positivity : (0 : ℝ) ≤ 1 / 3)).tendsto
      (rho t 0 / K)).comp hlim_η
    have hprod : Tendsto
        (fun s ↦ s * (if s = 0 then rho t 0 / K else avgDensity K rho t s) ^ ((1 : ℝ) / 3))
        (𝓝[Icc 0 (R t)] 0) (𝓝 0) := by
      simpa using (tendsto_id.mono_left (nhdsWithin_le_nhds (s := Icc 0 (R t)) (a := (0 : ℝ)))).mul
        hpow
    refine hprod.congr' (Eventually.of_forall fun s ↦ ?_)
    by_cases hs0 : s = 0 <;> simp [lagConfigMap_def, hs0]
  · have hslice : ContinuousOn (rho t) (Icc 0 (R t)) :=
      hball.2.2.2.2.1.1.comp (continuous_const.prodMk continuous_id).continuousOn
        fun _ hs ↦ ⟨ht, hs⟩
    have hf : ContinuousOn (fun τ ↦ rho t τ * τ ^ 2) (Icc 0 (R t)) :=
      hslice.mul (continuous_id.pow 2).continuousOn
    have huIcc : Set.uIcc 0 (R t) = Icc 0 (R t) := Set.uIcc_of_le (hball.2.1 t ht).le
    have hint_all : ContinuousOn (fun x ↦ ∫ τ in (0 : ℝ)..x, rho t τ * τ ^ 2) (Icc 0 (R t)) := by
      rw [← huIcc]
      exact intervalIntegral.continuousOn_primitive_interval
        (huIcc.symm ▸ hf.integrableOn_Icc)
    have hη_cont : ContinuousOn (avgDensity K rho t) (Ioc 0 (R t)) := by
      intro s hs
      have hdiv_cont : ContinuousWithinAt (fun x ↦ 3 / (K * x ^ 3)) (Ioc 0 (R t)) s :=
        (continuousAt_const.div ((continuousAt_id.pow 3).const_mul K)
          (mul_ne_zero hK.ne' (pow_ne_zero 3 hs.1.ne'))).continuousWithinAt
      exact (hdiv_cont.mul ((hint_all s ⟨hs.1.le, hs.2⟩).mono Ioc_subset_Icc_self)).congr
        (fun x hx ↦ avgDensity_eq_integral hK.ne' rho t hx.1.ne')
        (avgDensity_eq_integral hK.ne' rho t hs.1.ne')
    have hnhds : Ioc 0 (R t) ∈ 𝓝[Icc 0 (R t)] r :=
      Filter.mem_of_superset
        (Filter.inter_mem (mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hrpos)) self_mem_nhdsWithin)
        fun _ hx ↦ ⟨hx.1, hx.2.2⟩
    have hc : ContinuousWithinAt (fun s ↦ s * avgDensity K rho t s ^ ((1 : ℝ) / 3))
        (Ioc 0 (R t)) r :=
      continuousWithinAt_id.mul
        ((Real.continuous_rpow_const (by positivity)).continuousAt.comp_continuousWithinAt
          (hη_cont r ⟨hrpos, hr.2⟩))
    exact (hc.congr (fun s hs ↦ by simp [lagConfigMap_def, hs.1.ne'])
      (by simp [lagConfigMap_def, hrpos.ne'])).mono_of_mem_nhdsWithin hnhds

/-- Strict monotonicity of `φ_t` on `[0, R(t)]` (`\label{configurationmap}`, line 821). -/
theorem strictMonoOn_lagConfigMap {K T : ℝ} {R : ℝ → ℝ} {rho pRad pTan u : ℝ → ℝ → ℝ}
    (hball : IsStronglyRegularBallWith T R rho pRad pTan u) (hK : 0 < K)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    StrictMonoOn (lagConfigMap K rho t) (Icc 0 (R t)) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 (R t)) (continuousOn_lagConfigMap hball hK ht) ?_
  intro r hr
  rw [interior_Icc] at hr
  rw [(hasDerivAt_lagConfigMap hball hK ht hr).deriv]
  have hρ : 0 < rho t r := (hball.2.2.2.1 t ht r ⟨hr.1.le, hr.2⟩).1
  have hη : 0 < avgDensity K rho t r := hball.avgDensity_pos hK ht ⟨hr.1, hr.2.le⟩
  exact div_pos (div_pos hρ hK) (Real.rpow_pos_of_pos hη _)

/-- Right-hand center derivative `φ_t'(0) = (ρ(t, 0) / K) ^ (1 / 3) = δ(t, 0) ^ (1 / 3)` for any
strongly regular ball (repairing `φ_t'(0) = 1` printed on line 821). -/
theorem hasDerivWithinAt_lagConfigMap_zero {K T : ℝ} {R : ℝ → ℝ}
    {rho pRad pTan u : ℝ → ℝ → ℝ}
    (hball : IsStronglyRegularBallWith T R rho pRad pTan u) (hK : 0 < K)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (lagConfigMap K rho t) ((rho t 0 / K) ^ ((1 : ℝ) / 3)) (Ici 0) 0 := by
  have hnhds : 𝓝[>] (0 : ℝ) = 𝓝[Ici 0 \ {0}] 0 := by
    ext s; simp only [mem_nhdsWithin_iff_exists_mem_nhds_inter]
    constructor <;> rintro ⟨U, hU, hsub⟩ <;> refine ⟨U, hU, fun x hx ↦ hsub ?_⟩
    · exact ⟨hx.1, lt_of_le_of_ne hx.2.1 (Ne.symm hx.2.2)⟩
    · exact ⟨hx.1, hx.2.le, hx.2.ne'⟩
  rw [hasDerivWithinAt_iff_tendsto_slope, ← hnhds]
  have hlim := ((Real.continuous_rpow_const (by positivity : (0 : ℝ) ≤ 1 / 3)).tendsto
    (rho t 0 / K)).comp (hball.tendsto_avgDensity_zero hK ht)
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  simp [slope_def_field, lagConfigMap_def, hr.ne', mul_div_cancel_left₀ _ hr.ne']

/-- Material advection equation `∂_t φ_t(r) + u(t, r) ∂_r φ_t(r) = 0` on `(0, R(t))` (line 823). -/
theorem lagConfigMap_advection_eq {K T : ℝ} {R : ℝ → ℝ} {rho pRad pTan u f : ℝ → ℝ → ℝ}
    (hball : IsStronglyRegularBallWith T R rho pRad pTan u)
    (hmot : IsBallMotionEq T R rho pRad pTan u f)
    (hK : 0 < K) {t : ℝ} (ht : t ∈ Icc 0 T) {r : ℝ} (hr : r ∈ Ioo 0 (R t)) :
    derivWithin (fun τ ↦ lagConfigMap K rho τ r) (Icc 0 T) t +
      u t r * deriv (lagConfigMap K rho t) r = 0 := by
  have hT : 0 < T := hball.1
  have hη_pos : 0 < avgDensity K rho t r := hball.avgDensity_pos hK ht ⟨hr.1, hr.2.le⟩
  have hdt_η := avgDensity_timeDeriv_eq hball hmot hK ht hr
  have hdt_φ : HasDerivWithinAt (fun τ ↦ lagConfigMap K rho τ r)
      (-(u t r * (rho t r / K) / avgDensity K rho t r ^ ((2 : ℝ) / 3))) (Icc 0 T) t := by
    have hrpow := hdt_η.rpow_const (p := (1 : ℝ) / 3) (Or.inl hη_pos.ne')
    have hmul := hrpow.const_mul r
    have hfn : (fun τ ↦ r * avgDensity K rho τ r ^ ((1 : ℝ) / 3)) =
        fun τ ↦ lagConfigMap K rho τ r := by ext τ; simp [lagConfigMap_def, hr.1.ne']
    rw [hfn] at hmul
    refine hmul.congr_deriv ?_
    have hpow : avgDensity K rho t r ^ ((1 : ℝ) / 3 - 1) =
        (avgDensity K rho t r ^ ((2 : ℝ) / 3))⁻¹ := by
      rw [show (1 : ℝ) / 3 - 1 = -((2 : ℝ) / 3) by norm_num, Real.rpow_neg hη_pos.le]
    have hrne := hr.1.ne'
    have hη2 : avgDensity K rho t r ^ ((2 : ℝ) / 3) ≠ 0 := (Real.rpow_pos_of_pos hη_pos _).ne'
    rw [hpow]; field_simp
  rw [hdt_φ.derivWithin (uniqueDiffOn_Icc hT t ht),
    (hasDerivAt_lagConfigMap hball hK ht hr).deriv]
  ring

/-- Counterexample to the printed center normalizations `φ_t'(0) = 1` and `ψ_t'(0) = 1`
(`\label{configurationmap}`, lines 821 and 836): for the homogeneous strongly regular ball with
`ρ = 8` (`δ ≡ 8`) on `[0, 1]` and `K = 1`, `φ_0(r) = 2 r` on `[0, 1]` and its inverse on `[0, 2]`
is `ψ_0(z) = z / 2`, so `φ_0'(0) = 2 ≠ 1` and `ψ_0'(0) = 1 / 2 ≠ 1`. -/
theorem lagConfigMap_deriv_zero_ne_one_counterexample :
    let rho : ℝ → ℝ → ℝ := fun _ r ↦ if r ≤ 1 then 8 else 0
    let pRad : ℝ → ℝ → ℝ := fun _ r ↦ if r ≤ 1 then 1 - r ^ 2 else 0
    let u : ℝ → ℝ → ℝ := fun _ _ ↦ 0
    let ψ₀ : ℝ → ℝ := fun z ↦ z / 2
    IsStronglyRegularBallWith 1 (fun _ ↦ 1) rho pRad pRad u ∧
    (∀ r ∈ Icc (0 : ℝ) 1, lagConfigMap 1 rho 0 r = 2 * r) ∧
    (∀ z ∈ Icc (0 : ℝ) 2, lagConfigMap 1 rho 0 (ψ₀ z) = z) ∧
    HasDerivWithinAt (lagConfigMap 1 rho 0) 2 (Ici 0) 0 ∧
    derivWithin (lagConfigMap 1 rho 0) (Ici 0) 0 ≠ 1 ∧
    derivWithin ψ₀ (Ici 0) 0 ≠ 1 := by
  dsimp only
  let rho : ℝ → ℝ → ℝ := fun _ r ↦ if r ≤ 1 then 8 else 0
  let pRad : ℝ → ℝ → ℝ := fun _ r ↦ if r ≤ 1 then 1 - r ^ 2 else 0
  let u : ℝ → ℝ → ℝ := fun _ _ ↦ 0
  have hreg : ballRegionClosed 1 (fun _ ↦ 1) = Icc 0 1 ×ˢ Icc 0 1 := by
    ext ⟨t, r⟩; simp [mem_ballRegionClosed]; tauto
  have hregO : ballRegionOpen 1 (fun _ ↦ 1) = Icc 0 1 ×ˢ Ico 0 1 := by
    ext ⟨t, r⟩; simp [mem_ballRegionOpen]
  have hrho_eq : Set.EqOn (Function.uncurry rho) (fun _ ↦ (8 : ℝ))
      (ballRegionClosed 1 (fun _ ↦ 1)) := by
    intro ⟨t, r⟩ hp; rw [hreg] at hp; simp [rho, hp.2.2]
  have hp_eq : Set.EqOn (Function.uncurry pRad) (fun q : ℝ × ℝ ↦ 1 - q.2 ^ 2)
      (ballRegionClosed 1 (fun _ ↦ 1)) := by
    intro ⟨t, r⟩ hp; rw [hreg] at hp; simp [pRad, hp.2.2]
  have hball : IsStronglyRegularBallWith 1 (fun _ ↦ 1) rho pRad pRad u := by
    rw [isStronglyRegularBallWith_def]
    refine ⟨zero_lt_one, fun _ _ ↦ zero_lt_one, contDiffOn_const, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_⟩
    · intro t _ r hr
      have hle : r ≤ 1 := hr.2.le
      have hlt : r ^ 2 < 1 := by nlinarith [hr.1, hr.2]
      refine ⟨by simp [rho, hle], ?_, ?_⟩ <;> (simp only [pRad, hle, ↓reduceIte]; linarith)
    · exact ⟨continuousOn_const.congr hrho_eq,
        contDiffOn_const.congr (hrho_eq.mono fun p hp ↦ by
          rw [hregO] at hp; rw [hreg]; exact ⟨hp.1, hp.2.1, hp.2.2.le⟩)⟩
    · have hc1 : ContDiff ℝ 1 (fun q : ℝ × ℝ ↦ 1 - q.2 ^ 2) := by fun_prop
      exact ⟨hc1.continuous.continuousOn.congr hp_eq,
        hc1.contDiffOn.congr (hp_eq.mono fun p hp ↦ by
          rw [hregO] at hp; rw [hreg]; exact ⟨hp.1, hp.2.1, hp.2.2.le⟩)⟩
    · have hc1 : ContDiff ℝ 1 (fun q : ℝ × ℝ ↦ 1 - q.2 ^ 2) := by fun_prop
      exact ⟨hc1.continuous.continuousOn.congr hp_eq,
        hc1.contDiffOn.congr (hp_eq.mono fun p hp ↦ by
          rw [hregO] at hp; rw [hreg]; exact ⟨hp.1, hp.2.1, hp.2.2.le⟩)⟩
    · exact ⟨continuousOn_const, contDiffOn_const⟩
    · intro t _ r _ hgt
      have hn : ¬ (r ≤ 1) := not_le.mpr hgt
      simp [rho, pRad, u, hn]
    · intro t _; simp [pRad, u]
    · intro t _
      have hrho_ev : (fun r ↦ deriv (rho t) r) =ᶠ[𝓝[>] (0 : ℝ)] fun _ ↦ 0 := by
        filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r hr
        have hev : rho t =ᶠ[𝓝 r] fun _ ↦ 8 := by
          filter_upwards [Iio_mem_nhds hr.2] with s (hs : s < 1); simp [rho, hs.le]
        rw [hev.deriv_eq, deriv_const]
      have hp_ev : (fun r ↦ deriv (pRad t) r) =ᶠ[𝓝[>] (0 : ℝ)] fun r ↦ -(2 * r) := by
        filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r hr
        have hev : pRad t =ᶠ[𝓝 r] fun s ↦ 1 - s ^ 2 := by
          filter_upwards [Iio_mem_nhds hr.2] with s (hs : s < 1); simp [pRad, hs.le]
        rw [hev.deriv_eq, ((hasDerivAt_const r (1 : ℝ)).fun_sub (hasDerivAt_pow 2 r)).deriv]; ring
      have hp_lim : Tendsto (fun r ↦ deriv (pRad t) r) (𝓝[>] 0) (𝓝 0) := by
        have h0 : Tendsto (fun r : ℝ ↦ -(2 * r)) (𝓝[>] 0) (𝓝 0) := by
          simpa using
            (((continuous_const_mul (2 : ℝ)).fun_neg).tendsto 0).mono_left nhdsWithin_le_nhds
        exact h0.congr' hp_ev.symm
      exact ⟨tendsto_const_nhds.congr' hrho_ev.symm, hp_lim, hp_lim⟩
    · refine ⟨fun _ ↦ 0, continuousOn_const, fun t _ ↦ ?_⟩
      simp [u]
  have h8 : (8 : ℝ) ^ ((1 : ℝ) / 3) = 2 := by
    rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, ← Real.rpow_natCast 2 3,
      ← Real.rpow_mul zero_le_two]
    norm_num
  have hφ_eq : ∀ r ∈ Icc (0 : ℝ) 1, lagConfigMap 1 rho 0 r = 2 * r := by
    intro r hr
    rcases eq_or_lt_of_le hr.1 with rfl | hrpos
    · simp
    · have hint : ∫ s in (0 : ℝ)..r, rho 0 s * s ^ 2 = 8 * (r ^ 3 / 3) := by
        have hcongr : ∫ s in (0 : ℝ)..r, rho 0 s * s ^ 2 = ∫ s in (0 : ℝ)..r, 8 * s ^ 2 :=
          intervalIntegral.integral_congr fun s hs ↦ by
            rw [Set.uIcc_of_le hr.1] at hs; simp [rho, hs.2.trans hr.2]
        rw [hcongr, intervalIntegral.integral_const_mul, integral_pow]; ring
      have hη : avgDensity 1 rho 0 r = 8 := by
        rw [avgDensity_eq_integral one_ne_zero rho 0 hrpos.ne', hint]
        have := hrpos.ne'; field_simp
      rw [lagConfigMap_def, ite_eq_right hrpos.ne', hη, h8]; ring
  have hder0 : HasDerivWithinAt (lagConfigMap 1 rho 0) 2 (Ici 0) 0 := by
    have hraw := hasDerivWithinAt_lagConfigMap_zero hball zero_lt_one
      (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Icc 0 1)
    have hval : (rho 0 0 / 1) ^ ((1 : ℝ) / 3) = 2 := by simpa [rho] using h8
    rwa [hval] at hraw
  have hψ_der : HasDerivWithinAt (fun z : ℝ ↦ z / 2) (1 / 2) (Ici 0) 0 :=
    ((hasDerivAt_id (0 : ℝ)).div_const 2).hasDerivWithinAt
  refine ⟨hball, hφ_eq, fun z hz ↦ by
      rw [hφ_eq (z / 2) ⟨by linarith [hz.1], by linarith [hz.2]⟩]; ring,
    hder0, ?_, ?_⟩
  · rw [hder0.derivWithin (uniqueDiffOn_Ici 0 0 le_rfl)]; norm_num
  · rw [hψ_der.derivWithin (uniqueDiffOn_Ici 0 0 le_rfl)]; norm_num

end ConfigMap

/-! ### 2. 3D Deformation Gradient, Cauchy–Green Tensor, and Principal Stretches -/

section DeformationTensor

/-- 3D radial deformation `Ψ_t(X) = (ψ_t(|X|) / |X|) • X` (`\label{configurationmap}`, line 842,
expressed at radial coordinate `z = |X| > 0`). -/
def lagDeformation (ψ : ℝ → ℝ) (z : ℝ) (X : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun i ↦ (ψ z / z) * X i

/-- Defining equation for `lagDeformation`. -/
theorem lagDeformation_def (ψ : ℝ → ℝ) (z : ℝ) (X : Fin 3 → ℝ) (i : Fin 3) :
    lagDeformation ψ z X i = (ψ z / z) * X i := rfl

/-- 3D deformation gradient matrix
`F_{ij}(X) = ψ'(z) X_i X_j / z² + (ψ(z) / z) (δ_{ij} - X_i X_j / z²)`
(`\label{configurationmap}`, line 850). -/
def lagDeformationGrad (ψVal ψDeriv z : ℝ) (X : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    ψDeriv * (X i * X j / z ^ 2) +
      (ψVal / z) * ((if i = j then 1 else 0) - X i * X j / z ^ 2)

/-- Defining equation for `lagDeformationGrad`. -/
theorem lagDeformationGrad_def (ψVal ψDeriv z : ℝ) (X : Fin 3 → ℝ) (i j : Fin 3) :
    lagDeformationGrad ψVal ψDeriv z X i j =
      ψDeriv * (X i * X j / z ^ 2) +
        (ψVal / z) * ((if i = j then 1 else 0) - X i * X j / z ^ 2) := rfl

/-- Right Cauchy–Green tensor
`C_{ij}(X) = ψ'(z)² X_i X_j / z² + (ψ(z) / z)² (δ_{ij} - X_i X_j / z²)` (line 925). -/
def lagCauchyGreen (ψVal ψDeriv z : ℝ) (X : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    ψDeriv ^ 2 * (X i * X j / z ^ 2) +
      (ψVal / z) ^ 2 * ((if i = j then 1 else 0) - X i * X j / z ^ 2)

/-- Defining equation for `lagCauchyGreen`. -/
theorem lagCauchyGreen_def (ψVal ψDeriv z : ℝ) (X : Fin 3 → ℝ) (i j : Fin 3) :
    lagCauchyGreen ψVal ψDeriv z X i j =
      ψDeriv ^ 2 * (X i * X j / z ^ 2) +
        (ψVal / z) ^ 2 * ((if i = j then 1 else 0) - X i * X j / z ^ 2) := rfl

/-- Jacobian `J_t(z) = ψ_t'(z) * (ψ_t(z) / z) ^ 2` (`\label{configurationmap}`, line 854). -/
def lagJacobian (ψVal ψDeriv z : ℝ) : ℝ := ψDeriv * (ψVal / z) ^ 2

/-- Defining equation for `lagJacobian`. -/
theorem lagJacobian_def (ψVal ψDeriv z : ℝ) :
    lagJacobian ψVal ψDeriv z = ψDeriv * (ψVal / z) ^ 2 := rfl

/-- For `z ≠ 0` with `X₀² + X₁² + X₂² = z²`, `C(X) = F(X)ᵀ * F(X)` (lines 922–925). -/
theorem lagCauchyGreen_eq_transpose_mul {ψVal ψDeriv z : ℝ} {X : Fin 3 → ℝ}
    (hz : z ≠ 0) (hX : X 0 ^ 2 + X 1 ^ 2 + X 2 ^ 2 = z ^ 2) :
    (lagDeformationGrad ψVal ψDeriv z X).transpose * lagDeformationGrad ψVal ψDeriv z X =
      lagCauchyGreen ψVal ψDeriv z X := by
  have hz2 : z ^ 2 ≠ 0 := pow_ne_zero 2 hz
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;>
    (change (lagDeformationGrad ψVal ψDeriv z X).transpose _ _ * _ + _ + _ =
        lagCauchyGreen ψVal ψDeriv z X _ _;
     simp only [Matrix.transpose_apply, lagDeformationGrad_def, lagCauchyGreen_def,
       Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, ↓reduceIte];
     field_simp)
  · linear_combination (ψDeriv ^ 2 * z ^ 2 - 2 * ψDeriv * ψVal * z + ψVal ^ 2) * X 0 ^ 2 * hX
  · linear_combination (ψDeriv ^ 2 * z ^ 2 - 2 * ψDeriv * ψVal * z + ψVal ^ 2) *
      (X 0 * X 1) * hX
  · linear_combination (ψDeriv ^ 2 * z ^ 2 - 2 * ψDeriv * ψVal * z + ψVal ^ 2) *
      (X 0 * X 2) * hX
  · linear_combination (ψDeriv ^ 2 * z ^ 2 - 2 * ψDeriv * ψVal * z + ψVal ^ 2) *
      (X 1 * X 0) * hX
  · linear_combination (ψDeriv ^ 2 * z ^ 2 - 2 * ψDeriv * ψVal * z + ψVal ^ 2) * X 1 ^ 2 * hX
  · linear_combination (ψDeriv ^ 2 * z ^ 2 - 2 * ψDeriv * ψVal * z + ψVal ^ 2) *
      (X 1 * X 2) * hX
  · linear_combination (ψDeriv ^ 2 * z ^ 2 - 2 * ψDeriv * ψVal * z + ψVal ^ 2) *
      (X 2 * X 0) * hX
  · linear_combination (ψDeriv ^ 2 * z ^ 2 - 2 * ψDeriv * ψVal * z + ψVal ^ 2) *
      (X 2 * X 1) * hX
  · linear_combination (ψDeriv ^ 2 * z ^ 2 - 2 * ψDeriv * ψVal * z + ψVal ^ 2) * X 2 ^ 2 * hX

/-- Determinant formula `det(F(X)) = ψ'(z) (ψ(z) / z)² = J_t(z)` for `X₀² + X₁² + X₂² = z²`
(`\label{configurationmap}`, line 854). -/
theorem det_lagDeformationGrad {ψVal ψDeriv z : ℝ} {X : Fin 3 → ℝ}
    (hz : z ≠ 0) (hX : X 0 ^ 2 + X 1 ^ 2 + X 2 ^ 2 = z ^ 2) :
    (lagDeformationGrad ψVal ψDeriv z X).det = lagJacobian ψVal ψDeriv z := by
  have hz2 : z ^ 2 ≠ 0 := pow_ne_zero 2 hz
  rw [Matrix.det_fin_three]
  simp only [lagDeformationGrad_def, lagJacobian_def, Fin.isValue, Fin.reduceEq, ↓reduceIte]
  field_simp
  linear_combination (ψVal ^ 2 * z ^ 4 * (ψDeriv * z - ψVal)) * hX

/-- Eulerian principal stretches `λ₁ = η^(2/3) / δ` and `λ₂ = λ₃ = η^(-1/3)` (line 929). -/
def eulerStretches (δ η : ℝ) : ℝ × ℝ :=
  (η ^ ((2 : ℝ) / 3) / δ, η ^ (-(1 : ℝ) / 3))

/-- Defining equation for `eulerStretches`. -/
theorem eulerStretches_def (δ η : ℝ) :
    eulerStretches δ η = (η ^ ((2 : ℝ) / 3) / δ, η ^ (-(1 : ℝ) / 3)) := rfl

/-- Shear identity `δ / η = λ₂ / λ₁` in terms of the Eulerian principal stretches (line 931). -/
theorem eulerStretches_shear_ratio {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) :
    (eulerStretches δ η).2 / (eulerStretches δ η).1 = δ / η := by
  rw [eulerStretches_def]
  have h1 : η ^ (-(1 : ℝ) / 3) = (η ^ ((1 : ℝ) / 3))⁻¹ := by
    rw [show -(1 : ℝ) / 3 = -((1 : ℝ) / 3) by ring, Real.rpow_neg hη.le]
  have hmul : η ^ ((1 : ℝ) / 3) * η ^ ((2 : ℝ) / 3) = η := by
    rw [← Real.rpow_add hη]; norm_num
  have := hδ.ne'; have := hη.ne'
  have := (Real.rpow_pos_of_pos hη ((1 : ℝ) / 3)).ne'
  have := (Real.rpow_pos_of_pos hη ((2 : ℝ) / 3)).ne'
  rw [h1]; field_simp; rw [hmul]

end DeformationTensor

/-! ### 3. Lagrangian-to-Eulerian Reconstruction and Nonlinear Wave Equation -/

section NonlinearWave

/-- Reconstructed Eulerian radial velocity `u(t, r) = ∂_t ψ(t, φ(t, r))` (`\label{functions}`,
line 873). -/
def eulerVelOfLag (ψ φ : ℝ → ℝ → ℝ) (t r : ℝ) : ℝ :=
  deriv (fun τ ↦ ψ τ (φ t r)) t

/-- Defining equation for `eulerVelOfLag`. -/
theorem eulerVelOfLag_def (ψ φ : ℝ → ℝ → ℝ) (t r : ℝ) :
    eulerVelOfLag ψ φ t r = deriv (fun τ ↦ ψ τ (φ t r)) t := rfl

/-- Reconstructed Eulerian dimensionless density `δ(t, r) = z² / (ψ(t, z)² ∂_z ψ(t, z))` at
`z = φ(t, r)` (`\label{functions}`, line 873). -/
def eulerDeltaOfLag (ψ φ : ℝ → ℝ → ℝ) (t r : ℝ) : ℝ :=
  let z := φ t r
  z ^ 2 / (ψ t z ^ 2 * deriv (ψ t) z)

/-- Defining equation for `eulerDeltaOfLag`. -/
theorem eulerDeltaOfLag_def (ψ φ : ℝ → ℝ → ℝ) (t r : ℝ) :
    eulerDeltaOfLag ψ φ t r =
      (φ t r) ^ 2 / (ψ t (φ t r) ^ 2 * deriv (ψ t) (φ t r)) := rfl

/-- Reconstructed Eulerian average density `η(t, r) = (z / ψ(t, z))³` at `z = φ(t, r)`
(`\label{functions}`, line 873). -/
def eulerEtaOfLag (ψ φ : ℝ → ℝ → ℝ) (t r : ℝ) : ℝ :=
  (φ t r / ψ t (φ t r)) ^ 3

/-- Defining equation for `eulerEtaOfLag`. -/
theorem eulerEtaOfLag_def (ψ φ : ℝ → ℝ → ℝ) (t r : ℝ) :
    eulerEtaOfLag ψ φ t r = (φ t r / ψ t (φ t r)) ^ 3 := rfl

/-- Coefficient `A(z, ψ, ∂_z ψ) = aHat(z² / (ψ² ∂_z ψ), (z / ψ)³) / (∂_z ψ)²` in the Lagrangian
nonlinear wave equation (`\label{NLW}`, line 889). -/
def lagNLWCoeffA (pRadHat : ℝ → ℝ → ℝ) (z ψVal ψDeriv : ℝ) : ℝ :=
  let δ := z ^ 2 / (ψVal ^ 2 * ψDeriv)
  let η := (z / ψVal) ^ 3
  aHat pRadHat δ η / ψDeriv ^ 2

/-- Defining equation for `lagNLWCoeffA`. -/
theorem lagNLWCoeffA_def (pRadHat : ℝ → ℝ → ℝ) (z ψVal ψDeriv : ℝ) :
    lagNLWCoeffA pRadHat z ψVal ψDeriv =
      aHat pRadHat (z ^ 2 / (ψVal ^ 2 * ψDeriv)) ((z / ψVal) ^ 3) / ψDeriv ^ 2 := rfl

/-- Coefficient `B(z, ψ, ∂_z ψ) = (δ - η) (2 aHat / η + bHat / δ)` evaluated at
`δ = z² / (ψ² ∂_z ψ)` and `η = (z / ψ)³` (`\label{NLW}`, line 890). -/
def lagNLWCoeffB (pRadHat pTanHat : ℝ → ℝ → ℝ) (z ψVal ψDeriv : ℝ) : ℝ :=
  let δ := z ^ 2 / (ψVal ^ 2 * ψDeriv)
  let η := (z / ψVal) ^ 3
  (δ - η) * (2 * aHat pRadHat δ η / η + bHat pRadHat pTanHat δ η / δ)

/-- Defining equation for `lagNLWCoeffB`. -/
theorem lagNLWCoeffB_def (pRadHat pTanHat : ℝ → ℝ → ℝ) (z ψVal ψDeriv : ℝ) :
    lagNLWCoeffB pRadHat pTanHat z ψVal ψDeriv =
      let δ := z ^ 2 / (ψVal ^ 2 * ψDeriv)
      let η := (z / ψVal) ^ 3
      (δ - η) * (2 * aHat pRadHat δ η / η + bHat pRadHat pTanHat δ η / δ) := rfl

/-- Force-free Lagrangian nonlinear wave equation `\label{NLW}` (lines 884–891):
`K ∂_t² ψ(t, z) - A(z, ψ, ∂_z ψ) ∂_z² ψ(t, z) + B(z, ψ, ∂_z ψ) / ψ(t, z) = 0`. -/
def IsLagNLWSol (K Z : ℝ) (pRadHat pTanHat ψ : ℝ → ℝ → ℝ) : Prop :=
  ∀ t > 0, ∀ z ∈ Ioo 0 Z,
    K * deriv (fun τ ↦ deriv (fun s ↦ ψ s z) τ) t -
      lagNLWCoeffA pRadHat z (ψ t z) (deriv (ψ t) z) * deriv (deriv (ψ t)) z +
      lagNLWCoeffB pRadHat pTanHat z (ψ t z) (deriv (ψ t) z) / ψ t z = 0

/-- Defining equation for `IsLagNLWSol`. -/
theorem isLagNLWSol_def (K Z : ℝ) (pRadHat pTanHat ψ : ℝ → ℝ → ℝ) :
    IsLagNLWSol K Z pRadHat pTanHat ψ ↔
      ∀ t > 0, ∀ z ∈ Ioo 0 Z,
        K * deriv (fun τ ↦ deriv (fun s ↦ ψ s z) τ) t -
          lagNLWCoeffA pRadHat z (ψ t z) (deriv (ψ t) z) * deriv (deriv (ψ t)) z +
          lagNLWCoeffB pRadHat pTanHat z (ψ t z) (deriv (ψ t) z) / ψ t z = 0 := Iff.rfl

/-- Constant boundary shear condition in Lagrangian coordinates (`\label{BC}`, line 1202):
for `Z > 0`, `ψ(t, Z) > 0`, and `∂_z ψ(t, Z) > 0`, the boundary shear ratio
`δ(t, R(t)) / η(t, R(t))` defined by `\eqref{functions}` at `r = R(t) = ψ(t, Z)` (`φ(t, R(t)) = Z`)
equals `y_b` if and only if `ψ(t, Z) - y_b Z ∂_z ψ(t, Z) = 0`. -/
theorem lagBoundaryShear_iff_bc {ψ φ : ℝ → ℝ → ℝ} {t Z y_b : ℝ}
    (hZ : 0 < Z) (hψ : 0 < ψ t Z) (hdψ : 0 < deriv (ψ t) Z)
    (hφR : φ t (ψ t Z) = Z) :
    eulerDeltaOfLag ψ φ t (ψ t Z) / eulerEtaOfLag ψ φ t (ψ t Z) = y_b ↔
      ψ t Z - y_b * Z * deriv (ψ t) Z = 0 := by
  rw [eulerDeltaOfLag_def, eulerEtaOfLag_def, hφR]
  have hZne := hZ.ne'; have hψne := hψ.ne'; have hdne := hdψ.ne'
  have hratio : Z ^ 2 / (ψ t Z ^ 2 * deriv (ψ t) Z) / (Z / ψ t Z) ^ 3 =
      ψ t Z / (Z * deriv (ψ t) Z) := by field_simp
  rw [hratio, div_eq_iff (mul_ne_zero hZne hdne)]
  exact ⟨fun h ↦ by linear_combination h, fun h ↦ by linear_combination h⟩

/-- Comoving boundary identity `u(t, R(t)) = \dot{R}(t)` (`line 911`): when `R(t) = ψ(t, Z)` and
`φ(t, R(t)) = Z`, the velocity reconstructed by `\eqref{functions}` satisfies
`eulerVelOfLag ψ φ t (R t) = deriv R t`. -/
theorem eulerVelOfLag_boundary_eq_deriv {ψ φ : ℝ → ℝ → ℝ} {R : ℝ → ℝ} {t Z : ℝ}
    (hR : ∀ τ, R τ = ψ τ Z) (hφR : φ t (R t) = Z) :
    eulerVelOfLag ψ φ t (R t) = deriv R t := by
  rw [eulerVelOfLag_def, hφR, show (fun τ ↦ ψ τ Z) = R by ext τ; exact (hR τ).symm]

/-- Chain rule helper for composing `F : ℝ × ℝ → ℝ` with `(g₁, g₂) : ℝ → ℝ × ℝ`. -/
private lemma hasDerivAt_prod_comp {F : ℝ × ℝ → ℝ} {g₁ g₂ : ℝ → ℝ} {x a b : ℝ}
    (hF : DifferentiableAt ℝ F (g₁ x, g₂ x))
    (h₁ : HasDerivAt g₁ a x) (h₂ : HasDerivAt g₂ b x) :
    HasDerivAt (fun s ↦ F (g₁ s, g₂ s))
      (a * deriv (fun s ↦ F (s, g₂ x)) (g₁ x) + b * deriv (fun s ↦ F (g₁ x, s)) (g₂ x)) x := by
  have hcur : HasDerivAt (fun s ↦ (g₁ s, g₂ s)) (a, b) x := h₁.prodMk h₂
  have hp1 := TauCeti.hasDerivAt_parameterCurve_uncurry (u := Function.curry F) hF
  have hp2 := TauCeti.hasDerivAt_timeSlice_uncurry (u := Function.curry F) hF
  simp only [Function.uncurry_curry] at hp1 hp2
  refine (hF.hasFDerivAt.comp_hasDerivAt (f := fun s ↦ (g₁ s, g₂ s)) x hcur).congr_deriv ?_
  have hv : (a, b) = a • ((1 : ℝ), (0 : ℝ)) + b • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
  rw [hv, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, ← hp1.deriv, ← hp2.deriv]
  rfl

/-- Differentiating `ψ(τ, φ(τ, r)) = r` in `r` and `τ` yields `∂_r φ = 1 / ∂_z ψ` and
`∂_t φ = - u / ∂_z ψ`. -/
private lemma hasDerivAt_inv_psi {ψ φ : ℝ → ℝ → ℝ} {t r Z : ℝ}
    (hψ_diff : DifferentiableAt ℝ (Function.uncurry ψ) (t, φ t r))
    (hφ_t : DifferentiableAt ℝ (fun τ ↦ φ τ r) t)
    (hφ_r : DifferentiableAt ℝ (φ t) r)
    (hdψ_pos : 0 < deriv (ψ t) (φ t r))
    (hinv_r : φ t r ∈ Ioo 0 Z ∧ ((fun s ↦ ψ t (φ t s)) =ᶠ[𝓝 r] id))
    (hinv_t : (fun τ ↦ ψ τ (φ τ r)) =ᶠ[𝓝 t] fun _ ↦ r) :
    HasDerivAt (φ t) (deriv (ψ t) (φ t r))⁻¹ r ∧
    HasDerivAt (fun τ ↦ φ τ r) (-eulerVelOfLag ψ φ t r / deriv (ψ t) (φ t r)) t := by
  let z := φ t r
  have hdne := hdψ_pos.ne'
  have hcomp_r : HasDerivAt (fun s ↦ ψ t (φ t s)) (deriv (ψ t) z * deriv (φ t) r) r :=
    (hasDerivAt_prod_comp (F := Function.uncurry ψ) hψ_diff
      (hasDerivAt_const r t) hφ_r.hasDerivAt).congr_deriv (by
        change 0 * _ + deriv (φ t) r * deriv (ψ t) z = _; ring)
  have hdr_one : deriv (ψ t) z * deriv (φ t) r = 1 := by
    rw [← hcomp_r.deriv, hinv_r.2.deriv_eq, deriv_id]
  have hdr_φ : HasDerivAt (φ t) (deriv (ψ t) z)⁻¹ r := by
    convert hφ_r.hasDerivAt using 1
    exact (eq_inv_of_mul_eq_one_right hdr_one).symm
  have hcomp_t : HasDerivAt (fun τ ↦ ψ τ (φ τ r))
      (eulerVelOfLag ψ φ t r + deriv (ψ t) z * deriv (fun τ ↦ φ τ r) t) t :=
    (hasDerivAt_prod_comp (F := Function.uncurry ψ) hψ_diff
      (hasDerivAt_id t) hφ_t.hasDerivAt).congr_deriv (by
        change 1 * eulerVelOfLag ψ φ t r + deriv (fun τ ↦ φ τ r) t * deriv (ψ t) z = _; ring)
  have hdt_zero : eulerVelOfLag ψ φ t r + deriv (ψ t) z * deriv (fun τ ↦ φ τ r) t = 0 := by
    rw [← hcomp_t.deriv, hinv_t.deriv_eq, deriv_const]
  have hdt_φ : HasDerivAt (fun τ ↦ φ τ r) (-eulerVelOfLag ψ φ t r / deriv (ψ t) z) t := by
    convert hφ_t.hasDerivAt using 1
    dsimp only [z] at hdt_zero ⊢
    field_simp; linarith
  exact ⟨hdr_φ, hdt_φ⟩

/-- **Lagrangian-to-Eulerian kinematics (`\label{functions}`, lines 868–875)**:
for any `C²` configuration map `ψ` with spatial inverse `φ(t, ·)` (`ψ(t, φ(t, r)) = r`,
`z = φ(t, r) ∈ (0, Z)`, `r > 0`, `∂_z ψ(t, z) > 0`), the fields `(u, δ, η)` defined by
`\eqref{functions}` satisfy the three `η`-equations `\eqref{eqseta}` and the Eulerian continuity
equation `\eqref{continuityeq}`. -/
theorem eulerOfLag_continuity_and_eqseta {ψ φ : ℝ → ℝ → ℝ} {t r Z : ℝ}
    (hψ_c2 : ContDiff ℝ 2 (Function.uncurry ψ))
    (hφ_c1 : ContDiffAt ℝ 1 (Function.uncurry φ) (t, r))
    (hr : 0 < r) (hz : φ t r ∈ Ioo 0 Z) (hdψ : 0 < deriv (ψ t) (φ t r))
    (hinv : ∀ᶠ p : ℝ × ℝ in 𝓝 (t, r),
      0 < p.2 ∧ 0 < φ p.1 p.2 ∧ 0 < deriv (ψ p.1) (φ p.1 p.2) ∧ ψ p.1 (φ p.1 p.2) = p.2) :
    let u := eulerVelOfLag ψ φ
    let δ := eulerDeltaOfLag ψ φ
    let η := eulerEtaOfLag ψ φ
    deriv (η t) r = -(3 / r) * (η t r - δ t r) ∧
    deriv (fun τ ↦ η τ r) t = -3 * (u t r / r) * δ t r ∧
    deriv (fun τ ↦ η τ r) t + u t r * deriv (η t) r = -3 * (u t r / r) * η t r ∧
    deriv (fun τ ↦ δ τ r) t + (1 / r ^ 2) * deriv (fun s ↦ s ^ 2 * δ t s * u t s) r = 0 := by
  dsimp only
  let z := φ t r
  have hrne := hr.ne'; have hzne := hz.1.ne'; have hdne := hdψ.ne'
  have hψ_diff : ∀ p, DifferentiableAt ℝ (Function.uncurry ψ) p :=
    fun p ↦ (hψ_c2.differentiable (by norm_num)).differentiableAt
  have hφ_diff : DifferentiableAt ℝ (Function.uncurry φ) (t, r) :=
    hφ_c1.differentiableAt one_ne_zero
  have hφ_r_at : DifferentiableAt ℝ (φ t) r :=
    (TauCeti.hasDerivAt_timeSlice_uncurry hφ_diff).differentiableAt
  have hφ_t_at : DifferentiableAt ℝ (fun τ ↦ φ τ r) t :=
    (TauCeti.hasDerivAt_parameterCurve_uncurry hφ_diff).differentiableAt
  have hinv_r : ∀ᶠ s in 𝓝 r, 0 < s ∧ 0 < φ t s ∧ 0 < deriv (ψ t) (φ t s) ∧ ψ t (φ t s) = s :=
    (continuousAt_const.prodMk continuousAt_id).eventually hinv
  have hinv_t : ∀ᶠ τ in 𝓝 t, 0 < r ∧ 0 < φ τ r ∧ 0 < deriv (ψ τ) (φ τ r) ∧ ψ τ (φ τ r) = r :=
    (continuousAt_id.prodMk continuousAt_const).eventually hinv
  have hψtz : ψ t z = r := hinv.self_of_nhds.2.2.2
  obtain ⟨hdr_φ, hdt_φ⟩ := hasDerivAt_inv_psi (Z := Z) (hψ_diff (t, z)) hφ_t_at hφ_r_at hdψ
    ⟨hz, hinv_r.mono fun _ h ↦ h.2.2.2⟩ (hinv_t.mono fun _ h ↦ h.2.2.2)
  have hη_ev_r : eulerEtaOfLag ψ φ t =ᶠ[𝓝 r] fun s ↦ φ t s ^ 3 / s ^ 3 := by
    filter_upwards [hinv_r] with s hs
    rw [eulerEtaOfLag_def, hs.2.2.2, div_pow]
  have hη_ev_t : (fun τ ↦ eulerEtaOfLag ψ φ τ r) =ᶠ[𝓝 t] fun τ ↦ φ τ r ^ 3 / r ^ 3 := by
    filter_upwards [hinv_t] with τ hτ
    rw [eulerEtaOfLag_def, hτ.2.2.2, div_pow]
  have hdr_η : deriv (eulerEtaOfLag ψ φ t) r =
      -(3 / r) * (eulerEtaOfLag ψ φ t r - eulerDeltaOfLag ψ φ t r) := by
    have hd : HasDerivAt (fun s ↦ φ t s ^ 3 / s ^ 3) _ r :=
      (hdr_φ.pow 3).div (hasDerivAt_pow 3 r) (pow_ne_zero 3 hrne)
    rw [hη_ev_r.deriv_eq, hd.deriv, eulerEtaOfLag_def, eulerDeltaOfLag_def, hψtz]
    dsimp only [Pi.pow_apply]
    field_simp; ring
  have hdt_η : deriv (fun τ ↦ eulerEtaOfLag ψ φ τ r) t =
      -3 * (eulerVelOfLag ψ φ t r / r) * eulerDeltaOfLag ψ φ t r := by
    have hd : HasDerivAt (fun τ ↦ φ τ r ^ 3 / r ^ 3) _ t :=
      (hdt_φ.pow 3).div_const (r ^ 3)
    rw [hη_ev_t.deriv_eq, hd.deriv, eulerDeltaOfLag_def, hψtz]
    field_simp; ring
  have hadv_η : deriv (fun τ ↦ eulerEtaOfLag ψ φ τ r) t +
      eulerVelOfLag ψ φ t r * deriv (eulerEtaOfLag ψ φ t) r =
      -3 * (eulerVelOfLag ψ φ t r / r) * eulerEtaOfLag ψ φ t r := by
    rw [hdt_η, hdr_η]; ring
  let ψ_t : ℝ × ℝ → ℝ := fun p ↦ deriv (fun τ ↦ ψ τ p.2) p.1
  let ψ_z : ℝ × ℝ → ℝ := fun p ↦ deriv (ψ p.1) p.2
  have hψ_t_c1 : ContDiff ℝ 1 ψ_t := by
    have heq : ψ_t = fun p ↦ fderiv ℝ (Function.uncurry ψ) p (1, 0) := by
      ext ⟨τ, ζ⟩; exact (TauCeti.hasDerivAt_parameterCurve_uncurry (hψ_diff (τ, ζ))).deriv
    rw [heq]
    exact (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).contDiff.comp
      (hψ_c2.fderiv_right (m := 1) (by norm_num))
  have hψ_z_c1 : ContDiff ℝ 1 ψ_z := by
    have heq : ψ_z = fun p ↦ fderiv ℝ (Function.uncurry ψ) p (0, 1) := by
      ext ⟨τ, ζ⟩; exact (TauCeti.hasDerivAt_timeSlice_uncurry (hψ_diff (τ, ζ))).deriv
    rw [heq]
    exact (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).contDiff.comp
      (hψ_c2.fderiv_right (m := 1) (by norm_num))
  have hschwarz : deriv (fun ζ ↦ ψ_t (t, ζ)) z = deriv (fun τ ↦ ψ_z (τ, z)) t := by
    have hshift := partialEta_partialDelta_eq_partialDelta_partialEta
      (f := fun τ ζ ↦ ψ (τ + (t - 1)) ζ)
      ((hψ_c2.comp (by fun_prop : ContDiff ℝ 2 fun p : ℝ × ℝ ↦ (p.1 + (t - 1), p.2))).contDiffOn)
      zero_lt_one hz.1
    have hp1 : partialEta (partialDelta (fun τ ζ ↦ ψ (τ + (t - 1)) ζ)) 1 z =
        deriv (fun ζ ↦ ψ_t (t, ζ)) z := by
      rw [partialEta_def]
      congr 1; ext ζ
      rw [partialDelta_def, deriv_comp_add_const (f := fun s ↦ ψ s ζ), add_sub_cancel]
    have hp2 : partialDelta (partialEta (fun τ ζ ↦ ψ (τ + (t - 1)) ζ)) 1 z =
        deriv (fun τ ↦ ψ_z (τ, z)) t := by
      rw [partialDelta_def]
      have hfn : (fun s ↦ partialEta (fun τ ζ ↦ ψ (τ + (t - 1)) ζ) s z) =
          fun s ↦ ψ_z (s + (t - 1), z) := rfl
      rw [hfn, deriv_comp_add_const (f := fun s ↦ ψ_z (s, z)), add_sub_cancel]
    linarith [hshift]
  have hδ_ev_t : (fun τ ↦ eulerDeltaOfLag ψ φ τ r) =ᶠ[𝓝 t]
      fun τ ↦ φ τ r ^ 2 / (r ^ 2 * ψ_z (τ, φ τ r)) := by
    filter_upwards [hinv_t] with τ hτ
    rw [eulerDeltaOfLag_def, hτ.2.2.2]
  have hflux_ev_r : (fun s ↦ s ^ 2 * eulerDeltaOfLag ψ φ t s * eulerVelOfLag ψ φ t s) =ᶠ[𝓝 r]
      fun s ↦ φ t s ^ 2 * ψ_t (t, φ t s) / ψ_z (t, φ t s) := by
    filter_upwards [hinv_r] with s hs
    have hsne := hs.1.ne'; have hd_s := hs.2.2.1.ne'
    rw [eulerDeltaOfLag_def, eulerVelOfLag_def, hs.2.2.2]
    change s ^ 2 * (φ t s ^ 2 / (s ^ 2 * ψ_z (t, φ t s))) * ψ_t (t, φ t s) = _
    field_simp
  have hψz_diff := (hψ_z_c1.differentiable one_ne_zero).differentiableAt (x := (t, z))
  have hψt_diff := (hψ_t_c1.differentiable one_ne_zero).differentiableAt (x := (t, z))
  have hdt_ψz : HasDerivAt (fun τ ↦ ψ_z (τ, φ τ r))
      (deriv (fun τ ↦ ψ_z (τ, z)) t +
        deriv (deriv (ψ t)) z * (-eulerVelOfLag ψ φ t r / deriv (ψ t) z)) t :=
    (hasDerivAt_prod_comp hψz_diff (hasDerivAt_id t) hdt_φ).congr_deriv (by
      change 1 * deriv (fun τ ↦ ψ_z (τ, z)) t +
        (-eulerVelOfLag ψ φ t r / deriv (ψ t) z) * deriv (deriv (ψ t)) z = _; ring)
  have hdr_ψz : HasDerivAt (fun s ↦ ψ_z (t, φ t s))
      (deriv (deriv (ψ t)) z * (deriv (ψ t) z)⁻¹) r :=
    (hasDerivAt_prod_comp hψz_diff (hasDerivAt_const r t) hdr_φ).congr_deriv (by
      change 0 * _ + (deriv (ψ t) z)⁻¹ * deriv (deriv (ψ t)) z = _; ring)
  have hdr_ψt : HasDerivAt (fun s ↦ ψ_t (t, φ t s))
      (deriv (fun ζ ↦ ψ_t (t, ζ)) z * (deriv (ψ t) z)⁻¹) r :=
    (hasDerivAt_prod_comp hψt_diff (hasDerivAt_const r t) hdr_φ).congr_deriv (by
      change 0 * _ + (deriv (ψ t) z)⁻¹ * deriv (fun ζ ↦ ψ_t (t, ζ)) z = _; ring)
  have hdt_δ : HasDerivAt (fun τ ↦ φ τ r ^ 2 / (r ^ 2 * ψ_z (τ, φ τ r))) _ t :=
    (hdt_φ.pow 2).div (hdt_ψz.const_mul (r ^ 2)) (mul_ne_zero (pow_ne_zero 2 hrne) hdne)
  have hdr_flux : HasDerivAt (fun s ↦ φ t s ^ 2 * ψ_t (t, φ t s) / ψ_z (t, φ t s)) _ r :=
    ((hdr_φ.pow 2).mul hdr_ψt).div hdr_ψz hdne
  refine ⟨hdr_η, hdt_η, hadv_η, ?_⟩
  rw [hδ_ev_t.deriv_eq, hflux_ev_r.deriv_eq, hdt_δ.deriv, hdr_flux.deriv, hschwarz]
  dsimp only [Pi.pow_apply, Pi.mul_apply]
  have hψt_val : ψ_t (t, z) = eulerVelOfLag ψ φ t r := rfl
  have hψz_val : ψ_z (t, z) = deriv (ψ t) z := rfl
  rw [hψt_val, hψz_val]
  dsimp only [z]
  field_simp; ring

/-- **Equivalence of Lagrangian nonlinear wave equation and Eulerian momentum balance
(`\label{NLW}`, lines 877–893)**: under the hypotheses of `eulerOfLag_continuity_and_eqseta`,
`(u, δ, η)` defined by `\eqref{functions}` satisfies the force-free Eulerian momentum balance
`\eqref{equ}_{f ≡ 0}` at `(t, r)` if and only if `ψ` satisfies the nonlinear wave equation
`K ∂_t² ψ(t, z) - A(z, ψ, ∂_z ψ) ∂_z² ψ(t, z) + B(z, ψ, ∂_z ψ) / ψ(t, z) = 0` at `z = φ(t, r)`. -/
theorem eulerMomentum_iff_lagNLW {K : ℝ} {pRadHat pTanHat ψ φ : ℝ → ℝ → ℝ} {t r Z : ℝ}
    (hψ_c2 : ContDiff ℝ 2 (Function.uncurry ψ))
    (hφ_c1 : ContDiffAt ℝ 1 (Function.uncurry φ) (t, r))
    (hr : 0 < r) (hz : φ t r ∈ Ioo 0 Z) (hdψ : 0 < deriv (ψ t) (φ t r))
    (hinv : ∀ᶠ p : ℝ × ℝ in 𝓝 (t, r),
      0 < p.2 ∧ 0 < φ p.1 p.2 ∧ 0 < deriv (ψ p.1) (φ p.1 p.2) ∧ ψ p.1 (φ p.1 p.2) = p.2) :
    let u := eulerVelOfLag ψ φ
    let δ := eulerDeltaOfLag ψ φ
    let η := eulerEtaOfLag ψ φ
    let z := φ t r
    (K * δ t r * (deriv (fun τ ↦ u τ r) t + u t r * deriv (u t) r) =
      -aHat pRadHat (δ t r) (η t r) * deriv (δ t) r +
        bHat pRadHat pTanHat (δ t r) (η t r) * ((η t r - δ t r) / r)) ↔
    (K * deriv (fun τ ↦ deriv (fun s ↦ ψ s z) τ) t -
      lagNLWCoeffA pRadHat z (ψ t z) (deriv (ψ t) z) * deriv (deriv (ψ t)) z +
      lagNLWCoeffB pRadHat pTanHat z (ψ t z) (deriv (ψ t) z) / ψ t z = 0) := by
  dsimp only
  let z := φ t r
  have hrne := hr.ne'; have hzne := hz.1.ne'; have hdne := hdψ.ne'
  have hψtz : ψ t z = r := hinv.self_of_nhds.2.2.2
  have hψ_diff : ∀ p, DifferentiableAt ℝ (Function.uncurry ψ) p :=
    fun p ↦ (hψ_c2.differentiable (by norm_num)).differentiableAt
  have hφ_diff : DifferentiableAt ℝ (Function.uncurry φ) (t, r) :=
    hφ_c1.differentiableAt one_ne_zero
  have hφ_r_at : DifferentiableAt ℝ (φ t) r :=
    (TauCeti.hasDerivAt_timeSlice_uncurry hφ_diff).differentiableAt
  have hφ_t_at : DifferentiableAt ℝ (fun τ ↦ φ τ r) t :=
    (TauCeti.hasDerivAt_parameterCurve_uncurry hφ_diff).differentiableAt
  have hinv_r : ∀ᶠ s in 𝓝 r, 0 < s ∧ 0 < φ t s ∧ 0 < deriv (ψ t) (φ t s) ∧ ψ t (φ t s) = s :=
    (continuousAt_const.prodMk continuousAt_id).eventually hinv
  have hinv_t : ∀ᶠ τ in 𝓝 t, 0 < r ∧ 0 < φ τ r ∧ 0 < deriv (ψ τ) (φ τ r) ∧ ψ τ (φ τ r) = r :=
    (continuousAt_id.prodMk continuousAt_const).eventually hinv
  obtain ⟨hdr_φ, hdt_φ⟩ := hasDerivAt_inv_psi (Z := Z) (hψ_diff (t, z)) hφ_t_at hφ_r_at hdψ
    ⟨hz, hinv_r.mono fun _ h ↦ h.2.2.2⟩ (hinv_t.mono fun _ h ↦ h.2.2.2)
  let ψ_t : ℝ × ℝ → ℝ := fun p ↦ deriv (fun τ ↦ ψ τ p.2) p.1
  let ψ_z : ℝ × ℝ → ℝ := fun p ↦ deriv (ψ p.1) p.2
  have hψ_t_c1 : ContDiff ℝ 1 ψ_t := by
    have heq : ψ_t = fun p ↦ fderiv ℝ (Function.uncurry ψ) p (1, 0) := by
      ext ⟨τ, ζ⟩; exact (TauCeti.hasDerivAt_parameterCurve_uncurry (hψ_diff (τ, ζ))).deriv
    rw [heq]
    exact (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).contDiff.comp
      (hψ_c2.fderiv_right (m := 1) (by norm_num))
  have hψ_z_c1 : ContDiff ℝ 1 ψ_z := by
    have heq : ψ_z = fun p ↦ fderiv ℝ (Function.uncurry ψ) p (0, 1) := by
      ext ⟨τ, ζ⟩; exact (TauCeti.hasDerivAt_timeSlice_uncurry (hψ_diff (τ, ζ))).deriv
    rw [heq]
    exact (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).contDiff.comp
      (hψ_c2.fderiv_right (m := 1) (by norm_num))
  have hψt_diff := (hψ_t_c1.differentiable one_ne_zero).differentiableAt (x := (t, z))
  have hψz_diff := (hψ_z_c1.differentiable one_ne_zero).differentiableAt (x := (t, z))
  have hdt_u : HasDerivAt (fun τ ↦ eulerVelOfLag ψ φ τ r)
      (deriv (fun τ ↦ deriv (fun s ↦ ψ s z) τ) t +
        deriv (fun ζ ↦ ψ_t (t, ζ)) z * (-eulerVelOfLag ψ φ t r / deriv (ψ t) z)) t :=
    (hasDerivAt_prod_comp hψt_diff (hasDerivAt_id t) hdt_φ).congr_deriv (by
      change 1 * deriv (fun τ ↦ deriv (fun s ↦ ψ s z) τ) t +
        (-eulerVelOfLag ψ φ t r / deriv (ψ t) z) * deriv (fun ζ ↦ ψ_t (t, ζ)) z = _; ring)
  have hdr_u : HasDerivAt (eulerVelOfLag ψ φ t)
      (deriv (fun ζ ↦ ψ_t (t, ζ)) z * (deriv (ψ t) z)⁻¹) r :=
    (hasDerivAt_prod_comp hψt_diff (hasDerivAt_const r t) hdr_φ).congr_deriv (by
      change 0 * _ + (deriv (ψ t) z)⁻¹ * deriv (fun ζ ↦ ψ_t (t, ζ)) z = _; ring)
  have haccel : deriv (fun τ ↦ eulerVelOfLag ψ φ τ r) t +
      eulerVelOfLag ψ φ t r * deriv (eulerVelOfLag ψ φ t) r =
      deriv (fun τ ↦ deriv (fun s ↦ ψ s z) τ) t := by
    rw [hdt_u.deriv, hdr_u.deriv]; field_simp; ring
  have hδ_ev_r : eulerDeltaOfLag ψ φ t =ᶠ[𝓝 r]
      fun s ↦ φ t s ^ 2 / (s ^ 2 * ψ_z (t, φ t s)) := by
    filter_upwards [hinv_r] with s hs
    rw [eulerDeltaOfLag_def, hs.2.2.2]
  have hdr_ψz : HasDerivAt (fun s ↦ ψ_z (t, φ t s))
      (deriv (deriv (ψ t)) z * (deriv (ψ t) z)⁻¹) r :=
    (hasDerivAt_prod_comp hψz_diff (hasDerivAt_const r t) hdr_φ).congr_deriv (by
      change 0 * _ + (deriv (ψ t) z)⁻¹ * deriv (deriv (ψ t)) z = _; ring)
  have hdr_φ_sq : HasDerivAt (fun s ↦ φ t s ^ 2) (2 * φ t r * (deriv (ψ t) z)⁻¹) r :=
    ((hasDerivAt_pow 2 (φ t r)).comp r hdr_φ).congr_deriv (by dsimp only [z]; norm_num)
  have hdr_r_sq : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * r) r := by
    simpa using hasDerivAt_pow 2 r
  have hdr_δ_raw : HasDerivAt (fun s ↦ φ t s ^ 2 / (s ^ 2 * ψ_z (t, φ t s))) _ r :=
    hdr_φ_sq.div (hdr_r_sq.mul hdr_ψz) (mul_ne_zero (pow_ne_zero 2 hrne) hdne)
  have hδ_pos : 0 < eulerDeltaOfLag ψ φ t r := by
    rw [eulerDeltaOfLag_def, hψtz]
    exact div_pos (sq_pos_of_pos hz.1) (mul_pos (sq_pos_of_pos hr) hdψ)
  have hδ_ne := hδ_pos.ne'
  have hη_pos : 0 < eulerEtaOfLag ψ φ t r := by
    rw [eulerEtaOfLag_def, hψtz]; exact pow_pos (div_pos hz.1 hr) 3
  have hη_ne := hη_pos.ne'
  rw [haccel, hδ_ev_r.deriv_eq, hdr_δ_raw.deriv, lagNLWCoeffA_def, lagNLWCoeffB_def, hψtz]
  dsimp only [Pi.pow_apply, Pi.mul_apply]
  have hψz_val : ψ_z (t, z) = deriv (ψ t) z := rfl
  rw [hψz_val, eulerDeltaOfLag_def, eulerEtaOfLag_def, hψtz]
  dsimp only [z] at hzne hdne ⊢
  constructor <;> intro h
  · field_simp at h ⊢
    linear_combination h
  · field_simp at h ⊢
    linear_combination h

/-- **Intended-domain non-vacuity of `eulerOfLag_continuity_and_eqseta` and
`eulerMomentum_iff_lagNLW`** on the SVK hyperelastic constitutive model (`κ = 1, ν = 0`, `K = 1`):
exhibits a non-stationary `C²` configuration map `ψ` with spatial inverse `φ` near `(t, r) = (1, 2)`
(`z = φ(1, 2) = 1`, `δ = 1 / 2 ≠ 1 / 8 = η`) simultaneously satisfying `\eqref{NLW}`, the Eulerian
continuity equation `\eqref{continuityeq}`, `\eqref{eqseta}`, and `\eqref{equ}_{f ≡ 0}`. -/
theorem eulerMomentum_lagNLW_nonvacuous :
    let pRad := svkPRad 1 0
    let pTan := svkPTan 1 0
    IsElasticConstitutive 1 0 pRad pTan ∧
    IsHyperelastic pRad pTan ∧
    ∃ (ψ φ : ℝ → ℝ → ℝ),
      ContDiff ℝ 2 (Function.uncurry ψ) ∧
      ContDiffAt ℝ 1 (Function.uncurry φ) (1, 2) ∧
      φ 1 2 ∈ Ioo (0 : ℝ) 2 ∧
      0 < deriv (ψ 1) (φ 1 2) ∧
      eulerDeltaOfLag ψ φ 1 2 ≠ eulerEtaOfLag ψ φ 1 2 ∧
      (∀ᶠ p : ℝ × ℝ in 𝓝 (1, 2),
        0 < p.2 ∧ 0 < φ p.1 p.2 ∧ 0 < deriv (ψ p.1) (φ p.1 p.2) ∧ ψ p.1 (φ p.1 p.2) = p.2) ∧
      deriv (fun τ ↦ eulerDeltaOfLag ψ φ τ 2) 1 +
        (1 / 2 ^ 2) * deriv (fun s ↦ s ^ 2 * eulerDeltaOfLag ψ φ 1 s * eulerVelOfLag ψ φ 1 s) 2 =
          0 ∧
      (1 * eulerDeltaOfLag ψ φ 1 2 *
          (deriv (fun τ ↦ eulerVelOfLag ψ φ τ 2) 1 +
            eulerVelOfLag ψ φ 1 2 * deriv (eulerVelOfLag ψ φ 1) 2) =
        -aHat pRad (eulerDeltaOfLag ψ φ 1 2) (eulerEtaOfLag ψ φ 1 2) *
            deriv (eulerDeltaOfLag ψ φ 1) 2 +
          bHat pRad pTan (eulerDeltaOfLag ψ φ 1 2) (eulerEtaOfLag ψ φ 1 2) *
            ((eulerEtaOfLag ψ φ 1 2 - eulerDeltaOfLag ψ φ 1 2) / 2)) ∧
      (let z := φ 1 2
       1 * deriv (fun τ ↦ deriv (fun s ↦ ψ s z) τ) 1 -
         lagNLWCoeffA pRad z (ψ 1 z) (deriv (ψ 1) z) * deriv (deriv (ψ 1)) z +
         lagNLWCoeffB pRad pTan z (ψ 1 z) (deriv (ψ 1) z) / ψ 1 z = 0) := by
  dsimp only
  let pRad := svkPRad 1 0
  let pTan := svkPTan 1 0
  have hel := isElasticConstitutive_svk (κ := 1) (ν := 0) zero_lt_one (by norm_num) (by norm_num)
  have hhyp : IsHyperelastic pRad pTan := ⟨svkStoredEnergy 1 0,
    isHyperelasticWith_svk (κ := 1) (ν := 0) (by norm_num)⟩
  let B₀ : ℝ := lagNLWCoeffB pRad pTan 1 2 (1 / 2)
  let c : ℝ := -(B₀ / 2)
  let ψ : ℝ → ℝ → ℝ := fun t z ↦ (3 / 2 : ℝ) + (c / 2) * (t - 1) ^ 2 + (1 / 2) * z
  let φ : ℝ → ℝ → ℝ := fun t r ↦ 2 * (r - (3 / 2 : ℝ) - (c / 2) * (t - 1) ^ 2)
  have hψ_c2 : ContDiff ℝ 2 (Function.uncurry ψ) := by
    change ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ (3 / 2 : ℝ) + (c / 2) * (p.1 - 1) ^ 2 + (1 / 2) * p.2)
    fun_prop
  have hφ_c1 : ContDiffAt ℝ 1 (Function.uncurry φ) (1, 2) := by
    change ContDiffAt ℝ 1
      (fun p : ℝ × ℝ ↦ 2 * (p.2 - (3 / 2 : ℝ) - (c / 2) * (p.1 - 1) ^ 2)) (1, 2)
    fun_prop
  have hdψ_all : ∀ t z, deriv (ψ t) z = 1 / 2 := fun t z ↦ by
    have hd : HasDerivAt (ψ t) (1 / 2) z := by
      change HasDerivAt (fun s ↦ ((3 / 2 : ℝ) + (c / 2) * (t - 1) ^ 2) + (1 / 2) * s) (1 / 2) z
      exact (((hasDerivAt_id z).const_mul (1 / 2 : ℝ)).const_add
        ((3 / 2 : ℝ) + (c / 2) * (t - 1) ^ 2)).congr_deriv (mul_one _)
    exact hd.deriv
  have hddψ_1 : deriv (deriv (ψ 1)) 1 = 0 := by
    have heq : deriv (ψ 1) = fun _ ↦ (1 / 2 : ℝ) := by ext z; exact hdψ_all 1 z
    rw [heq, deriv_const]
  have hdttψ_1 : deriv (fun τ ↦ deriv (fun s ↦ ψ s 1) τ) 1 = c := by
    have hd1 : ∀ τ, deriv (fun s ↦ ψ s 1) τ = c * (τ - 1) := fun τ ↦ by
      have hd : HasDerivAt (fun s ↦ ψ s 1) (c * (τ - 1)) τ := by
        have hsub : HasDerivAt (fun s : ℝ ↦ s - 1) 1 τ := (hasDerivAt_id τ).sub_const 1
        have hsq := ((hsub.pow 2).const_mul (c / 2)).const_add (3 / 2 : ℝ)
          |>.add_const ((1 / 2 : ℝ) * 1)
        exact hsq.congr_deriv (by ring)
      exact hd.deriv
    have heq : (fun τ ↦ deriv (fun s ↦ ψ s 1) τ) = fun τ ↦ c * (τ - 1) := funext hd1
    rw [heq]
    exact (((hasDerivAt_id (1 : ℝ)).sub_const 1).const_mul c |>.congr_deriv (mul_one c)).deriv
  have hφ12 : φ 1 2 = 1 := by simp [φ]; norm_num
  have hψ11 : ψ 1 1 = 2 := by simp [ψ]; norm_num
  have hopen : IsOpen {p : ℝ × ℝ | 0 < p.2 ∧ 0 < φ p.1 p.2} :=
    (isOpen_Ioi.preimage continuous_snd).inter
      (isOpen_Ioi.preimage (f := fun p : ℝ × ℝ ↦ φ p.1 p.2) (by dsimp [φ]; fun_prop))
  have hev : ∀ᶠ p : ℝ × ℝ in 𝓝 (1, 2),
      0 < p.2 ∧ 0 < φ p.1 p.2 ∧ 0 < deriv (ψ p.1) (φ p.1 p.2) ∧ ψ p.1 (φ p.1 p.2) = p.2 := by
    filter_upwards [hopen.mem_nhds ⟨by norm_num, by rw [hφ12]; norm_num⟩] with p hp
    exact ⟨hp.1, hp.2, by rw [hdψ_all]; norm_num, by dsimp [ψ, φ]; ring⟩
  have hnlw : 1 * deriv (fun τ ↦ deriv (fun s ↦ ψ s (φ 1 2)) τ) 1 -
      lagNLWCoeffA pRad (φ 1 2) (ψ 1 (φ 1 2)) (deriv (ψ 1) (φ 1 2)) *
        deriv (deriv (ψ 1)) (φ 1 2) +
      lagNLWCoeffB pRad pTan (φ 1 2) (ψ 1 (φ 1 2)) (deriv (ψ 1) (φ 1 2)) /
        ψ 1 (φ 1 2) = 0 := by
    rw [hφ12, hψ11, hdψ_all, hddψ_1, hdttψ_1]
    dsimp [c, B₀]; ring
  have hcont := (eulerOfLag_continuity_and_eqseta (Z := 2) hψ_c2 hφ_c1 (by norm_num)
    (by rw [hφ12]; constructor <;> norm_num) (by rw [hφ12, hdψ_all]; norm_num) hev).2.2.2
  have hmom := (eulerMomentum_iff_lagNLW (K := 1) (pRadHat := pRad) (pTanHat := pTan) (Z := 2)
    hψ_c2 hφ_c1 (by norm_num) (by rw [hφ12]; constructor <;> norm_num)
    (by rw [hφ12, hdψ_all]; norm_num) hev).mpr hnlw
  refine ⟨hel, hhyp, ψ, φ, hψ_c2, hφ_c1, by rw [hφ12]; constructor <;> norm_num,
    by rw [hφ12, hdψ_all]; norm_num, ?_, hev, hcont, hmom, hnlw⟩
  rw [eulerDeltaOfLag_def, eulerEtaOfLag_def, hφ12, hψ11, hdψ_all]; norm_num

end NonlinearWave

end Papers.arxiv_2104_11126
