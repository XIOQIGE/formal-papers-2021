module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shivani Sickotra, "Solitons: Kinks,
   Collisions and Breathers", arXiv:2103.12916 (v1), https://arxiv.org/abs/2103.12916. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2103_12916.Defs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Papers.arxiv_2103_12916.Basic
import TauCeti.Analysis.Calculus.ParametricFDeriv
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Conservation Laws, Static Kink First Integral, and Lorentz Invariance

This module formalizes energy and momentum conservation for nonlinear Klein–Gordon fields, the
first-integral reduction for static kink/antikink ODEs, and Lorentz invariance of the
Klein–Gordon equation together with relativistic energy-momentum relations and low-velocity
expansion for boosted static kinks in *Solitons: Kinks, Collisions and Breathers*
(`arXiv:2103.12916v1`).

## Main declarations

* `Papers.arxiv_2103_12916.hasDerivAt_energyDensity_t_eq_deriv_flux_x`,
  `Papers.arxiv_2103_12916.hasDerivAt_momentumDensity_t_eq_deriv_flux_x`: pointwise flux
  divergence identities for energy and momentum densities.
* `Papers.arxiv_2103_12916.hasDerivAt_totalEnergy_zero`,
  `Papers.arxiv_2103_12916.totalEnergy_eq_of_isKleinGordonSol`,
  `Papers.arxiv_2103_12916.hasDerivAt_totalMomentum_zero`,
  `Papers.arxiv_2103_12916.totalMomentum_eq_of_isKleinGordonSol`: conservation of `E` and `P`.
* `Papers.arxiv_2103_12916.isKleinGordonSol_static_iff`,
  `Papers.arxiv_2103_12916.static_first_integral`: static ODE and first-integral reduction.
* `Papers.arxiv_2103_12916.lorentzBoostField_neg_cancel`,
  `Papers.arxiv_2103_12916.contDiff_lorentzBoostField`,
  `Papers.arxiv_2103_12916.isKleinGordonSol_lorentzBoost_iff`: Lorentz boost PDE invariance.
* `Papers.arxiv_2103_12916.integrable_energyDensity_lorentzBoost_static`,
  `Papers.arxiv_2103_12916.integrable_momentumDensity_lorentzBoost_static`,
  `Papers.arxiv_2103_12916.totalEnergy_lorentzBoost_static`,
  `Papers.arxiv_2103_12916.totalMomentum_lorentzBoost_static`,
  `Papers.arxiv_2103_12916.energy_sq_sub_momentum_sq_lorentzBoost_static`,
  `Papers.arxiv_2103_12916.lorentzBoost_static_phi4_witness`: boosted `E`, `P`,
  `E² - P² = M²`, and static `φ⁴` witness.
* `Papers.arxiv_2103_12916.lorentzGamma_sub_quad_nonneg`,
  `Papers.arxiv_2103_12916.lorentzGamma_sub_quad_le`: low-velocity expansion bounds.

## Source correspondence

* `solitons_project_sickotra_arXiv.tex`, Section 4.2 (`\label{s:consvlaw}`), Section 4.3
  (\eqref{static}, \eqref{static1st}, \eqref{engdstatic}), and Section 4.5 (`\label{s:s: lorentz}`,
  \eqref{lortrans}, \eqref{boostengstatic}, \eqref{boostmomstatic}, \eqref{engboostexp}).
-/

public section

noncomputable section

namespace Papers.arxiv_2103_12916

open Filter MeasureTheory Set
open scoped ContDiff Topology

/-! ### Partial Derivative Helpers for Smooth Space-Time Fields -/

section PartialHelpers

private theorem contDiff_ux {u : ℝ → ℝ → ℝ} (hu : ContDiff ℝ 2 (Function.uncurry u)) :
    ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ deriv (fun z ↦ u z p.2) p.1) := by
  have heq : (fun p : ℝ × ℝ ↦ deriv (fun z ↦ u z p.2) p.1) =
      fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry u) p (1, 0) := by
    ext ⟨y, s⟩
    exact (TauCeti.hasDerivAt_parameterCurve_uncurry
      (hu.differentiable (by norm_num) (y, s))).deriv
  rw [heq, contDiff_iff_contDiffAt]
  exact fun _ ↦ (hu.contDiffAt.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const

private theorem contDiff_ut {u : ℝ → ℝ → ℝ} (hu : ContDiff ℝ 2 (Function.uncurry u)) :
    ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ deriv (fun s ↦ u p.1 s) p.2) := by
  have heq : (fun p : ℝ × ℝ ↦ deriv (fun s ↦ u p.1 s) p.2) =
      fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry u) p (0, 1) := by
    ext ⟨y, s⟩
    exact (TauCeti.hasDerivAt_timeSlice_uncurry
      (hu.differentiable (by norm_num) (y, s))).deriv
  rw [heq, contDiff_iff_contDiffAt]
  exact fun _ ↦ (hu.contDiffAt.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const

private theorem deriv_ux_comm {u : ℝ → ℝ → ℝ} (hu : ContDiff ℝ 2 (Function.uncurry u))
    (x t : ℝ) :
    deriv (fun s ↦ deriv (fun z ↦ u z s) x) t =
      deriv (fun y ↦ deriv (fun s ↦ u y s) t) x := by
  have hswap : ContDiffAt ℝ (minSmoothness ℝ 2) (fun q : ℝ × ℝ ↦ u q.2 q.1) (t, x) := by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact (hu.comp (contDiff_snd.prodMk contDiff_fst)).contDiffAt
  exact deriv_deriv_comm hswap

private theorem differentiableAt_ux_t {u : ℝ → ℝ → ℝ} (hu : ContDiff ℝ 2 (Function.uncurry u))
    (x t : ℝ) : DifferentiableAt ℝ (fun s ↦ deriv (fun z ↦ u z s) x) t := by
  have h1 : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ deriv (fun z ↦ u z p.2) p.1) (x, t) :=
    (contDiff_ux hu).differentiable one_ne_zero (x, t)
  have h2 : DifferentiableAt ℝ (fun s : ℝ ↦ (x, s)) t :=
    (differentiableAt_const x).prodMk differentiableAt_id
  exact h1.comp t h2

private theorem differentiableAt_ut_x {u : ℝ → ℝ → ℝ} (hu : ContDiff ℝ 2 (Function.uncurry u))
    (x t : ℝ) : DifferentiableAt ℝ (fun y ↦ deriv (fun s ↦ u y s) t) x := by
  have h1 : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ deriv (fun s ↦ u p.1 s) p.2) (x, t) :=
    (contDiff_ut hu).differentiable one_ne_zero (x, t)
  have h2 : DifferentiableAt ℝ (fun y : ℝ ↦ (y, t)) x :=
    differentiableAt_id.prodMk (differentiableAt_const t)
  exact h1.comp x h2

private theorem hasDerivAt_affine_x (γ v x t : ℝ) :
    HasDerivAt (fun y : ℝ ↦ γ * (y - v * t)) γ x := by
  simpa [mul_one] using ((hasDerivAt_id' x).sub_const (v * t)).const_mul γ

private theorem hasDerivAt_affine_t (γ v x t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ γ * (x - v * s)) (-(γ * v)) t :=
  (((hasDerivAt_const t x).sub ((hasDerivAt_id' t).const_mul v)).const_mul γ).congr_deriv (by ring)

private theorem hasDerivAt_comp_pair {F : ℝ × ℝ → ℝ} {c : ℝ → ℝ × ℝ} {a b s : ℝ}
    (hc : HasDerivAt c (a, b) s) (hF : DifferentiableAt ℝ F (c s)) :
    HasDerivAt (fun r ↦ F (c r))
      (a * deriv (fun y ↦ F (y, (c s).2)) (c s).1 +
        b * deriv (fun r ↦ F ((c s).1, r)) (c s).2) s := by
  have hF' : DifferentiableAt ℝ (Function.uncurry fun y r ↦ F (y, r)) ((c s).1, (c s).2) := hF
  have hsplit : ((a, b) : ℝ × ℝ) = a • ((1 : ℝ), (0 : ℝ)) + b • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  refine (hF.hasFDerivAt.comp_hasDerivAt s hc).congr_deriv ?_
  change fderiv ℝ (Function.uncurry fun y r ↦ F (y, r)) ((c s).1, (c s).2) (a, b) = _
  rw [hsplit, map_add, map_smul, map_smul,
    ← (TauCeti.hasDerivAt_parameterCurve_uncurry hF').deriv,
    ← (TauCeti.hasDerivAt_timeSlice_uncurry hF').deriv, smul_eq_mul, smul_eq_mul]

end PartialHelpers

/-! ### Conservation Laws -/

section ConservationLaws

/-- Pointwise local energy conservation identity: along any `C²` classical solution of
`u_tt - u_xx + V'(u) = 0`, `∂_t ℰ(x, t) = ∂_x (u_t(x, t) u_x(x, t))`. -/
theorem hasDerivAt_energyDensity_t_eq_deriv_flux_x {V : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hu : ContDiff ℝ 2 (Function.uncurry u)) (hV : ContDiff ℝ 1 V)
    (hsol : IsKleinGordonSol V u) (x t : ℝ) :
    HasDerivAt (fun s ↦ energyDensity V u x s)
      (deriv (fun y ↦ deriv (fun s ↦ u y s) t * deriv (fun z ↦ u z t) y) x) t := by
  obtain ⟨_, huxx_diff, hut_diff, hutt_diff, _, hpde⟩ :=
    (isKleinGordonSol_iff V u).mp hsol x t
  have hVu_diff : DifferentiableAt ℝ V (u x t) := hV.differentiable one_ne_zero (u x t)
  have h1 : HasDerivAt (fun s ↦ (1 / 2 : ℝ) * (deriv (fun r ↦ u x r) s) ^ 2)
      (deriv (fun r ↦ u x r) t * deriv (fun s ↦ deriv (fun r ↦ u x r) s) t) t :=
    ((hutt_diff.hasDerivAt.pow 2).const_mul (1 / 2 : ℝ)).congr_deriv (by ring)
  have h2 : HasDerivAt (fun s ↦ (1 / 2 : ℝ) * (deriv (fun y ↦ u y s) x) ^ 2)
      (deriv (fun y ↦ u y t) x * deriv (fun s ↦ deriv (fun z ↦ u z s) x) t) t :=
    (((differentiableAt_ux_t hu x t).hasDerivAt.pow 2).const_mul (1 / 2 : ℝ)).congr_deriv (by ring)
  have h3 : HasDerivAt (fun s ↦ V (u x s))
      (deriv V (u x t) * deriv (fun s ↦ u x s) t) t :=
    hVu_diff.hasDerivAt.comp t hut_diff.hasDerivAt
  have hflux : HasDerivAt (fun y ↦ deriv (fun s ↦ u y s) t * deriv (fun z ↦ u z t) y)
      (deriv (fun y ↦ deriv (fun s ↦ u y s) t) x * deriv (fun z ↦ u z t) x +
        deriv (fun s ↦ u x s) t * deriv (fun y ↦ deriv (fun z ↦ u z t) y) x) x :=
    (differentiableAt_ut_x hu x t).hasDerivAt.mul huxx_diff.hasDerivAt
  rw [funext fun s ↦ energyDensity_def V u x s, hflux.deriv]
  refine ((h1.add h2).add h3).congr_deriv ?_
  rw [deriv_ux_comm hu x t]
  linear_combination deriv (fun s ↦ u x s) t * hpde

/-- Pointwise local momentum conservation identity: along any `C²` classical solution of
`u_tt - u_xx + V'(u) = 0`, `∂_t (-u_t u_x) = -∂_x (u_x² / 2 + u_t² / 2 - V(u))`. -/
theorem hasDerivAt_momentumDensity_t_eq_deriv_flux_x {V : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hu : ContDiff ℝ 2 (Function.uncurry u)) (hV : ContDiff ℝ 1 V)
    (hsol : IsKleinGordonSol V u) (x t : ℝ) :
    HasDerivAt (fun s ↦ momentumDensity u x s)
      (-deriv (fun y ↦ (1 / 2 : ℝ) * deriv (fun z ↦ u z t) y ^ 2 +
        (1 / 2 : ℝ) * deriv (fun s ↦ u y s) t ^ 2 - V (u y t)) x) t := by
  obtain ⟨hux_diff, huxx_diff, _, hutt_diff, _, hpde⟩ :=
    (isKleinGordonSol_iff V u).mp hsol x t
  have hVu_diff : DifferentiableAt ℝ V (u x t) := hV.differentiable one_ne_zero (u x t)
  have hlhs : HasDerivAt (fun s ↦ -(deriv (fun r ↦ u x r) s * deriv (fun y ↦ u y s) x))
      (-(deriv (fun s ↦ deriv (fun r ↦ u x r) s) t * deriv (fun y ↦ u y t) x +
        deriv (fun r ↦ u x r) t * deriv (fun s ↦ deriv (fun z ↦ u z s) x) t)) t :=
    (hutt_diff.hasDerivAt.mul (differentiableAt_ux_t hu x t).hasDerivAt).neg
  have hf1 : HasDerivAt (fun y ↦ (1 / 2 : ℝ) * deriv (fun z ↦ u z t) y ^ 2)
      (deriv (fun z ↦ u z t) x * deriv (fun y ↦ deriv (fun z ↦ u z t) y) x) x :=
    ((huxx_diff.hasDerivAt.pow 2).const_mul (1 / 2 : ℝ)).congr_deriv (by ring)
  have hf2 : HasDerivAt (fun y ↦ (1 / 2 : ℝ) * deriv (fun s ↦ u y s) t ^ 2)
      (deriv (fun s ↦ u x s) t * deriv (fun y ↦ deriv (fun s ↦ u y s) t) x) x :=
    (((differentiableAt_ut_x hu x t).hasDerivAt.pow 2).const_mul (1 / 2 : ℝ)).congr_deriv (by ring)
  have hf3 : HasDerivAt (fun y ↦ V (u y t))
      (deriv V (u x t) * deriv (fun y ↦ u y t) x) x :=
    hVu_diff.hasDerivAt.comp x hux_diff.hasDerivAt
  have hflux : HasDerivAt
      (fun y ↦ (1 / 2 : ℝ) * deriv (fun z ↦ u z t) y ^ 2 +
        (1 / 2 : ℝ) * deriv (fun s ↦ u y s) t ^ 2 - V (u y t))
      (deriv (fun z ↦ u z t) x * deriv (fun y ↦ deriv (fun z ↦ u z t) y) x +
        deriv (fun s ↦ u x s) t * deriv (fun y ↦ deriv (fun s ↦ u y s) t) x -
        deriv V (u x t) * deriv (fun y ↦ u y t) x) x :=
    (hf1.add hf2).sub hf3
  rw [funext fun s ↦ momentumDensity_def u x s, hflux.deriv]
  refine hlhs.congr_deriv ?_
  rw [deriv_ux_comm hu x t]
  linear_combination -deriv (fun y ↦ u y t) x * hpde

/-- Instantaneous vanishing of `dE/dt`: differentiating under the integral sign and integrating
`∂_x (u_t u_x)` with vanishing asymptotic boundary flux yields `dE/dt (t₀) = 0`. -/
theorem hasDerivAt_totalEnergy_zero {V : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {t₀ δ : ℝ} {bound : ℝ → ℝ}
    (hu : ContDiff ℝ 2 (Function.uncurry u)) (hV : ContDiff ℝ 1 V)
    (hsol : IsKleinGordonSol V u) (hδ : 0 < δ)
    (hE_int : Integrable (fun x ↦ energyDensity V u x t₀))
    (hbound_int : Integrable bound)
    (hbound : ∀ x, ∀ t ∈ Metric.ball t₀ δ,
      |deriv (fun y ↦ deriv (fun s ↦ u y s) t * deriv (fun z ↦ u z t) y) x| ≤ bound x)
    (hflux_bot : Tendsto (fun x ↦ deriv (fun s ↦ u x s) t₀ * deriv (fun y ↦ u y t₀) x)
      atBot (nhds 0))
    (hflux_top : Tendsto (fun x ↦ deriv (fun s ↦ u x s) t₀ * deriv (fun y ↦ u y t₀) x)
      atTop (nhds 0)) :
    HasDerivAt (totalEnergy V u) 0 t₀ := by
  let F' : ℝ → ℝ → ℝ := fun t x ↦
    deriv (fun y ↦ deriv (fun s ↦ u y s) t * deriv (fun z ↦ u z t) y) x
  have hEd_cont : ∀ t, Continuous (fun x ↦ energyDensity V u x t) := fun t ↦ by
    have hux : Continuous (fun x ↦ deriv (fun y ↦ u y t) x) :=
      (contDiff_ux hu).continuous.comp (continuous_id.prodMk continuous_const)
    have hut : Continuous (fun x ↦ deriv (fun s ↦ u x s) t) :=
      (contDiff_ut hu).continuous.comp (continuous_id.prodMk continuous_const)
    have hu_x : Continuous (fun x ↦ u x t) :=
      hu.continuous.comp (continuous_id.prodMk continuous_const)
    rw [funext fun x ↦ energyDensity_def V u x t]
    exact ((continuous_const.mul (hut.pow 2)).add
      (continuous_const.mul (hux.pow 2))).add (hV.continuous.comp hu_x)
  obtain ⟨hF'_int, hderiv⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun t x ↦ energyDensity V u x t) (F' := F') (bound := bound)
    (Metric.ball_mem_nhds t₀ hδ)
    (Filter.Eventually.of_forall fun t ↦ (hEd_cont t).aestronglyMeasurable)
    hE_int (aemeasurable_deriv _ volume).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x t ht ↦ by
      simpa only [Real.norm_eq_abs, F'] using hbound x t ht)
    hbound_int
    (Filter.Eventually.of_forall fun x t _ ↦
      hasDerivAt_energyDensity_t_eq_deriv_flux_x hu hV hsol x t)
  have hflux_diff : ∀ x, HasDerivAt
      (fun y ↦ deriv (fun s ↦ u y s) t₀ * deriv (fun z ↦ u z t₀) y) (F' t₀ x) x := fun x ↦
    ((differentiableAt_ut_x hu x t₀).mul ((isKleinGordonSol_iff V u).mp hsol x t₀).2.1).hasDerivAt
  have hint_zero : ∫ x, F' t₀ x = 0 := by
    have h := MeasureTheory.integral_of_hasDerivAt_of_tendsto hflux_diff hF'_int hflux_bot hflux_top
    linarith
  rw [funext (totalEnergy_def V u), ← hint_zero]
  exact hderiv

/-- Global conservation of total energy: `E(t₁) = E(t₂)` for all `t₁, t₂ ∈ ℝ`. -/
theorem totalEnergy_eq_of_isKleinGordonSol {V : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hu : ContDiff ℝ 2 (Function.uncurry u)) (hV : ContDiff ℝ 1 V)
    (hsol : IsKleinGordonSol V u)
    (hE_int : ∀ t, Integrable (fun x ↦ energyDensity V u x t))
    (hdom : ∀ t₀, ∃ δ > 0, ∃ bound : ℝ → ℝ, Integrable bound ∧
      ∀ x, ∀ t ∈ Metric.ball t₀ δ,
        |deriv (fun y ↦ deriv (fun s ↦ u y s) t * deriv (fun z ↦ u z t) y) x| ≤ bound x)
    (hflux : ∀ t,
      Tendsto (fun x ↦ deriv (fun s ↦ u x s) t * deriv (fun y ↦ u y t) x) atBot (nhds 0) ∧
      Tendsto (fun x ↦ deriv (fun s ↦ u x s) t * deriv (fun y ↦ u y t) x) atTop (nhds 0))
    (t₁ t₂ : ℝ) :
    totalEnergy V u t₁ = totalEnergy V u t₂ := by
  have hd : ∀ t, HasDerivAt (totalEnergy V u) 0 t := fun t ↦ by
    obtain ⟨δ, hδ, bound, hb_int, hb⟩ := hdom t
    exact hasDerivAt_totalEnergy_zero hu hV hsol hδ (hE_int t) hb_int hb (hflux t).1 (hflux t).2
  exact is_const_of_deriv_eq_zero (fun t ↦ (hd t).differentiableAt) (fun t ↦ (hd t).deriv) t₁ t₂

/-- Instantaneous vanishing of `dP/dt`: differentiating under the integral sign and integrating the
spatial momentum flux derivative yields `dP/dt (t₀) = 0`. -/
theorem hasDerivAt_totalMomentum_zero {V : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {t₀ δ : ℝ} {bound : ℝ → ℝ}
    (hu : ContDiff ℝ 2 (Function.uncurry u)) (hV : ContDiff ℝ 1 V)
    (hsol : IsKleinGordonSol V u) (hδ : 0 < δ)
    (hP_int : Integrable (fun x ↦ momentumDensity u x t₀))
    (hbound_int : Integrable bound)
    (hbound : ∀ x, ∀ t ∈ Metric.ball t₀ δ,
      |deriv (fun y ↦ (1 / 2 : ℝ) * deriv (fun z ↦ u z t) y ^ 2 +
        (1 / 2 : ℝ) * deriv (fun s ↦ u y s) t ^ 2 - V (u y t)) x| ≤ bound x)
    (hflux_bot : Tendsto (fun x ↦ (1 / 2 : ℝ) * deriv (fun z ↦ u z t₀) x ^ 2 +
      (1 / 2 : ℝ) * deriv (fun s ↦ u x s) t₀ ^ 2 - V (u x t₀)) atBot (nhds 0))
    (hflux_top : Tendsto (fun x ↦ (1 / 2 : ℝ) * deriv (fun z ↦ u z t₀) x ^ 2 +
      (1 / 2 : ℝ) * deriv (fun s ↦ u x s) t₀ ^ 2 - V (u x t₀)) atTop (nhds 0)) :
    HasDerivAt (totalMomentum u) 0 t₀ := by
  let flux : ℝ → ℝ → ℝ := fun t y ↦
    (1 / 2 : ℝ) * deriv (fun z ↦ u z t) y ^ 2 +
      (1 / 2 : ℝ) * deriv (fun s ↦ u y s) t ^ 2 - V (u y t)
  let F' : ℝ → ℝ → ℝ := fun t x ↦ -deriv (flux t) x
  have hMd_cont : ∀ t, Continuous (fun x ↦ momentumDensity u x t) := fun t ↦ by
    rw [funext fun x ↦ momentumDensity_def u x t]
    exact (((contDiff_ut hu).continuous.comp (continuous_id.prodMk continuous_const)).mul
      ((contDiff_ux hu).continuous.comp (continuous_id.prodMk continuous_const))).neg
  obtain ⟨hF'_int, hderiv⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun t x ↦ momentumDensity u x t) (F' := F') (bound := bound)
    (Metric.ball_mem_nhds t₀ hδ)
    (Filter.Eventually.of_forall fun t ↦ (hMd_cont t).aestronglyMeasurable)
    hP_int (aemeasurable_deriv (flux t₀) volume).aestronglyMeasurable.neg
    (Filter.Eventually.of_forall fun x t ht ↦ by
      simpa only [Real.norm_eq_abs, F', abs_neg] using hbound x t ht)
    hbound_int
    (Filter.Eventually.of_forall fun x t _ ↦
      hasDerivAt_momentumDensity_t_eq_deriv_flux_x hu hV hsol x t)
  have hflux_diff : ∀ x, HasDerivAt (fun y ↦ -flux t₀ y) (F' t₀ x) x := fun x ↦ by
    obtain ⟨hux_diff, huxx_diff, _, _, _, _⟩ := (isKleinGordonSol_iff V u).mp hsol x t₀
    have hVu_diff : DifferentiableAt ℝ V (u x t₀) := hV.differentiable one_ne_zero (u x t₀)
    exact ((((differentiableAt_const (1 / 2 : ℝ)).mul (huxx_diff.pow 2)).add
      ((differentiableAt_const (1 / 2 : ℝ)).mul
        ((differentiableAt_ut_x hu x t₀).pow 2))).sub
      (hVu_diff.comp x hux_diff)).hasDerivAt.neg
  have hint_zero : ∫ x, F' t₀ x = 0 := by
    linarith [MeasureTheory.integral_of_hasDerivAt_of_tendsto hflux_diff hF'_int
      (Filter.Tendsto.neg hflux_bot) (Filter.Tendsto.neg hflux_top)]
  rw [funext (totalMomentum_def u), ← hint_zero]
  exact hderiv

/-- Global conservation of total momentum: `P(t₁) = P(t₂)` for all `t₁, t₂ ∈ ℝ`. -/
theorem totalMomentum_eq_of_isKleinGordonSol {V : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hu : ContDiff ℝ 2 (Function.uncurry u)) (hV : ContDiff ℝ 1 V)
    (hsol : IsKleinGordonSol V u)
    (hP_int : ∀ t, Integrable (fun x ↦ momentumDensity u x t))
    (hdom : ∀ t₀, ∃ δ > 0, ∃ bound : ℝ → ℝ, Integrable bound ∧
      ∀ x, ∀ t ∈ Metric.ball t₀ δ,
        |deriv (fun y ↦ (1 / 2 : ℝ) * deriv (fun z ↦ u z t) y ^ 2 +
          (1 / 2 : ℝ) * deriv (fun s ↦ u y s) t ^ 2 - V (u y t)) x| ≤ bound x)
    (hflux : ∀ t,
      Tendsto (fun x ↦ (1 / 2 : ℝ) * deriv (fun z ↦ u z t) x ^ 2 +
        (1 / 2 : ℝ) * deriv (fun s ↦ u x s) t ^ 2 - V (u x t)) atBot (nhds 0) ∧
      Tendsto (fun x ↦ (1 / 2 : ℝ) * deriv (fun z ↦ u z t) x ^ 2 +
        (1 / 2 : ℝ) * deriv (fun s ↦ u x s) t ^ 2 - V (u x t)) atTop (nhds 0))
    (t₁ t₂ : ℝ) :
    totalMomentum u t₁ = totalMomentum u t₂ := by
  have hd : ∀ t, HasDerivAt (totalMomentum u) 0 t := fun t ↦ by
    obtain ⟨δ, hδ, bound, hb_int, hb⟩ := hdom t
    exact hasDerivAt_totalMomentum_zero hu hV hsol hδ (hP_int t) hb_int hb (hflux t).1 (hflux t).2
  exact is_const_of_deriv_eq_zero (fun t ↦ (hd t).differentiableAt) (fun t ↦ (hd t).deriv) t₁ t₂

end ConservationLaws

/-! ### Static ODE and First-Integral Reduction -/

section StaticFirstIntegral

/-- Static Klein–Gordon ODE characterization: a time-independent field `u(x, t) = f(x)` solves
`u_tt - u_xx + V'(u) = 0` if and only if `f''(x) = V'(f(x))` everywhere. -/
theorem isKleinGordonSol_static_iff {V f : ℝ → ℝ} :
    IsKleinGordonSol V (fun x _ ↦ f x) ↔
      ∀ x, DifferentiableAt ℝ f x ∧ DifferentiableAt ℝ (deriv f) x ∧
        DifferentiableAt ℝ V (f x) ∧ deriv (deriv f) x = deriv V (f x) := by
  rw [isKleinGordonSol_iff]
  constructor
  · intro h x
    obtain ⟨hx1, hx2, _, _, hV, hpde⟩ := h x 0
    have ht0 : (fun s : ℝ ↦ deriv (fun _ : ℝ ↦ f x) s) = fun _ ↦ 0 := by ext; simp
    rw [ht0, deriv_const] at hpde
    exact ⟨hx1, hx2, hV, by linarith⟩
  · intro h x t
    obtain ⟨hx1, hx2, hV, hode⟩ := h x
    have ht0 : (fun s : ℝ ↦ deriv (fun _ : ℝ ↦ f x) s) = fun _ ↦ 0 := by ext; simp
    refine ⟨hx1, hx2, differentiableAt_const (f x), ?_, hV, ?_⟩
    · rw [ht0]; exact differentiableAt_const 0
    · rw [ht0, deriv_const]; linarith

/-- **First-integral reduction for static solutions**: if a `C²` static solution `f` of the
Klein–Gordon equation approaches a vacuum `u₀` (`V(u₀) = 0`) with `f'(x) → 0` as `x → -∞`, then
`(1 / 2) * (f'(x))² = V(f(x))`, `f'(x) = ±√(2 V(f(x)))`, and `ℰ(x, 0) = (f'(x))²` everywhere. -/
theorem static_first_integral {V f : ℝ → ℝ} {u₀ : ℝ}
    (hf : ContDiff ℝ 2 f) (hV : ContDiff ℝ 1 V)
    (hsol : IsKleinGordonSol V (fun x _ ↦ f x))
    (hf_bot : Tendsto f atBot (nhds u₀)) (hvac : V u₀ = 0)
    (hf'_bot : Tendsto (deriv f) atBot (nhds 0)) (x : ℝ) :
    (1 / 2 : ℝ) * (deriv f x) ^ 2 = V (f x) ∧
      (deriv f x = Real.sqrt (2 * V (f x)) ∨ deriv f x = -Real.sqrt (2 * V (f x))) ∧
      energyDensity V (fun y _ ↦ f y) x 0 = (deriv f x) ^ 2 := by
  have hode := isKleinGordonSol_static_iff.mp hsol
  let G : ℝ → ℝ := fun y ↦ (1 / 2 : ℝ) * (deriv f y) ^ 2 - V (f y)
  have hG_deriv : ∀ y, HasDerivAt G 0 y := fun y ↦ by
    have hy1 : DifferentiableAt ℝ f y := hf.differentiable (by norm_num) y
    have hy2 : DifferentiableAt ℝ (deriv f) y := (hode y).2.1
    have hyV : DifferentiableAt ℝ V (f y) := hV.differentiable one_ne_zero (f y)
    have h1 : HasDerivAt (fun z ↦ (1 / 2 : ℝ) * (deriv f z) ^ 2)
        (deriv f y * deriv (deriv f) y) y :=
      ((hy2.hasDerivAt.pow 2).const_mul (1 / 2 : ℝ)).congr_deriv (by ring)
    have h2 := hyV.hasDerivAt.comp y hy1.hasDerivAt
    refine (h1.sub h2).congr_deriv ?_
    rw [(hode y).2.2.2]
    ring
  have hG_const : ∀ y z, G y = G z :=
    is_const_of_deriv_eq_zero (fun y ↦ (hG_deriv y).differentiableAt)
      (fun y ↦ (hG_deriv y).deriv)
  have hG_bot : Tendsto G atBot (nhds 0) := by
    have h1 := (hf'_bot.pow 2).const_mul (1 / 2 : ℝ)
    have h2 : Tendsto (fun y ↦ V (f y)) atBot (nhds 0) := by
      rw [← hvac]
      exact hV.continuous.continuousAt.tendsto.comp hf_bot
    convert h1.sub h2 using 2
    norm_num
  have hfirst : (1 / 2 : ℝ) * (deriv f x) ^ 2 = V (f x) :=
    sub_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds (hG_bot.congr fun y ↦ hG_const y x))
  have hsq : (deriv f x) ^ 2 = 2 * V (f x) := by linarith
  have hpm : deriv f x = Real.sqrt (2 * V (f x)) ∨ deriv f x = -Real.sqrt (2 * V (f x)) := by
    refine sq_eq_sq_iff_eq_or_eq_neg.mp ?_
    rw [hsq, Real.sq_sqrt (by rw [← hsq]; exact sq_nonneg _)]
  have hed : energyDensity V (fun y _ ↦ f y) x 0 = (deriv f x) ^ 2 := by
    rw [energyDensity_apply, deriv_const 0 (f x), ← hfirst]
    ring
  exact ⟨hfirst, hpm, hed⟩

end StaticFirstIntegral

/-! ### Lorentz Invariance and Relativistic Boost Relations -/

section LorentzInvariance

/-- Inverting a Lorentz boost with velocity `v ∈ (-1, 1)` by boosting with velocity `-v`
recovers the original field. -/
theorem lorentzBoostField_neg_cancel {v : ℝ} (hv : v ∈ Set.Ioo (-1) 1) (u : ℝ → ℝ → ℝ) :
    lorentzBoostField (-v) (lorentzBoostField v u) = u := by
  have hγ : lorentzGamma v ^ 2 * (1 - v ^ 2) = 1 := lorentzGamma_sq_mul hv
  ext x t
  simp only [lorentzBoostField_apply, lorentzGamma_neg]
  rw [show lorentzGamma v * (lorentzGamma v * (x - -v * t) - v * (lorentzGamma v * (t - -v * x)))
        = x by linear_combination x * hγ,
      show lorentzGamma v * (lorentzGamma v * (t - -v * x) - v * (lorentzGamma v * (x - -v * t)))
        = t by linear_combination t * hγ]

/-- Lorentz boosting preserves `C²` regularity on `ℝ × ℝ`. -/
theorem contDiff_lorentzBoostField {v : ℝ} {u : ℝ → ℝ → ℝ}
    (hu : ContDiff ℝ 2 (Function.uncurry u)) :
    ContDiff ℝ 2 (Function.uncurry (lorentzBoostField v u)) := by
  have heq : Function.uncurry (lorentzBoostField v u) =
      (Function.uncurry u) ∘ fun p : ℝ × ℝ ↦
        (lorentzGamma v * (p.1 - v * p.2), lorentzGamma v * (p.2 - v * p.1)) := by
    ext ⟨x, t⟩; simp [lorentzBoostField_apply]
  rw [heq]
  exact hu.comp (by fun_prop)

private theorem hasDerivAt_lorentzBoost_x (v : ℝ) {u : ℝ → ℝ → ℝ}
    (hu : ContDiff ℝ 2 (Function.uncurry u)) (x t : ℝ) :
    HasDerivAt (fun y ↦ lorentzBoostField v u y t)
      (lorentzGamma v *
          deriv (fun z ↦ u z (lorentzGamma v * (t - v * x))) (lorentzGamma v * (x - v * t)) -
        lorentzGamma v * v *
          deriv (fun s ↦ u (lorentzGamma v * (x - v * t)) s) (lorentzGamma v * (t - v * x))) x := by
  rw [funext fun y ↦ lorentzBoostField_def v u y t]
  refine (hasDerivAt_comp_pair
    ((hasDerivAt_affine_x (lorentzGamma v) v x t).prodMk
      (hasDerivAt_affine_t (lorentzGamma v) v t x))
    (hu.differentiable (by norm_num) _)).congr_deriv ?_
  simp only [Function.uncurry_apply_pair]; ring

private theorem hasDerivAt_lorentzBoost_t (v : ℝ) {u : ℝ → ℝ → ℝ}
    (hu : ContDiff ℝ 2 (Function.uncurry u)) (x t : ℝ) :
    HasDerivAt (fun s ↦ lorentzBoostField v u x s)
      (-(lorentzGamma v * v) *
          deriv (fun z ↦ u z (lorentzGamma v * (t - v * x))) (lorentzGamma v * (x - v * t)) +
        lorentzGamma v *
          deriv (fun s ↦ u (lorentzGamma v * (x - v * t)) s) (lorentzGamma v * (t - v * x))) t := by
  rw [funext fun s ↦ lorentzBoostField_def v u x s]
  refine (hasDerivAt_comp_pair
    ((hasDerivAt_affine_t (lorentzGamma v) v x t).prodMk
      (hasDerivAt_affine_x (lorentzGamma v) v t x))
    (hu.differentiable (by norm_num) _)).congr_deriv ?_
  simp only [Function.uncurry_apply_pair]

/-- **Lorentz invariance of the nonlinear Klein–Gordon equation**: for any `C²` field `u` and
`v ∈ (-1, 1)`, `ū(x, t) = u(γ(x - v t), γ(t - v x))` solves `ū_tt - ū_xx + V'(ū) = 0` if and
only if `u` solves `u_tt - u_xx + V'(u) = 0`. -/
theorem isKleinGordonSol_lorentzBoost_iff {V : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {v : ℝ}
    (hu : ContDiff ℝ 2 (Function.uncurry u)) (hv : v ∈ Set.Ioo (-1) 1) :
    IsKleinGordonSol V (lorentzBoostField v u) ↔ IsKleinGordonSol V u := by
  suffices hfwd : ∀ (w : ℝ → ℝ → ℝ) (wvel : ℝ),
      ContDiff ℝ 2 (Function.uncurry w) → wvel ∈ Set.Ioo (-1) 1 →
      IsKleinGordonSol V w → IsKleinGordonSol V (lorentzBoostField wvel w) by
    refine ⟨fun hboost ↦ ?_, hfwd u v hu hv⟩
    have hinv : -v ∈ Set.Ioo (-1) 1 := ⟨by linarith [hv.2], by linarith [hv.1]⟩
    simpa [lorentzBoostField_neg_cancel hv u] using
      hfwd (lorentzBoostField v u) (-v) (contDiff_lorentzBoostField hu) hinv hboost
  intro w wvel hw hwvel hsol
  rw [isKleinGordonSol_iff] at hsol ⊢
  intro x t
  let xbar : ℝ → ℝ → ℝ := fun y s ↦ lorentzGamma wvel * (y - wvel * s)
  let tbar : ℝ → ℝ → ℝ := fun y s ↦ lorentzGamma wvel * (s - wvel * y)
  let wx : ℝ × ℝ → ℝ := fun p ↦ deriv (fun z ↦ w z p.2) p.1
  let wt : ℝ × ℝ → ℝ := fun p ↦ deriv (fun s ↦ w p.1 s) p.2
  have h1_x := fun y ↦ hasDerivAt_lorentzBoost_x wvel hw y t
  have h1_t := fun s ↦ hasDerivAt_lorentzBoost_t wvel hw x s
  have hcurve_x : HasDerivAt (fun y : ℝ ↦ (xbar y t, tbar y t))
      (lorentzGamma wvel, -(lorentzGamma wvel * wvel)) x :=
    (hasDerivAt_affine_x (lorentzGamma wvel) wvel x t).prodMk
      (hasDerivAt_affine_t (lorentzGamma wvel) wvel t x)
  have hcurve_t : HasDerivAt (fun s : ℝ ↦ (xbar x s, tbar x s))
      (-(lorentzGamma wvel * wvel), lorentzGamma wvel) t :=
    (hasDerivAt_affine_t (lorentzGamma wvel) wvel x t).prodMk
      (hasDerivAt_affine_x (lorentzGamma wvel) wvel t x)
  let xb := xbar x t
  let tb := tbar x t
  have hwx_diff : DifferentiableAt ℝ wx (xb, tb) :=
    (contDiff_ux hw).differentiable one_ne_zero (xb, tb)
  have hwt_diff : DifferentiableAt ℝ wt (xb, tb) :=
    (contDiff_ut hw).differentiable one_ne_zero (xb, tb)
  have h2_x : HasDerivAt (fun y ↦ deriv (fun z ↦ lorentzBoostField wvel w z t) y)
      (lorentzGamma wvel *
          (lorentzGamma wvel * deriv (fun y ↦ wx (y, tb)) xb +
            (-(lorentzGamma wvel * wvel)) * deriv (fun r ↦ wx (xb, r)) tb) -
        lorentzGamma wvel * wvel *
          (lorentzGamma wvel * deriv (fun y ↦ wt (y, tb)) xb +
            (-(lorentzGamma wvel * wvel)) * deriv (fun r ↦ wt (xb, r)) tb)) x := by
    rw [funext fun y ↦ (h1_x y).deriv]
    exact ((hasDerivAt_comp_pair hcurve_x hwx_diff).const_mul (lorentzGamma wvel)).sub
      ((hasDerivAt_comp_pair hcurve_x hwt_diff).const_mul (lorentzGamma wvel * wvel))
  have h2_t : HasDerivAt (fun s ↦ deriv (fun r ↦ lorentzBoostField wvel w x r) s)
      (-(lorentzGamma wvel * wvel) *
          ((-(lorentzGamma wvel * wvel)) * deriv (fun y ↦ wx (y, tb)) xb +
            lorentzGamma wvel * deriv (fun r ↦ wx (xb, r)) tb) +
        lorentzGamma wvel *
          ((-(lorentzGamma wvel * wvel)) * deriv (fun y ↦ wt (y, tb)) xb +
            lorentzGamma wvel * deriv (fun r ↦ wt (xb, r)) tb)) t := by
    rw [funext fun s ↦ (h1_t s).deriv]
    exact ((hasDerivAt_comp_pair hcurve_t hwx_diff).const_mul (-(lorentzGamma wvel * wvel))).add
      ((hasDerivAt_comp_pair hcurve_t hwt_diff).const_mul (lorentzGamma wvel))
  obtain ⟨_, _, _, _, hVw, hpde_w⟩ := hsol xb tb
  refine ⟨(h1_x x).differentiableAt, h2_x.differentiableAt,
    (h1_t t).differentiableAt, h2_t.differentiableAt, ?_, ?_⟩
  · simpa [lorentzBoostField_apply] using hVw
  · rw [h2_t.deriv, h2_x.deriv, lorentzBoostField_apply]
    have hcomm : deriv (fun r ↦ wx (xb, r)) tb = deriv (fun y ↦ wt (y, tb)) xb :=
      deriv_ux_comm hw xb tb
    have hpde_xb : deriv (fun r ↦ wt (xb, r)) tb - deriv (fun y ↦ wx (y, tb)) xb +
        deriv V (w xb tb) = 0 := hpde_w
    change _ + deriv V (w xb tb) = 0
    rw [hcomm]
    linear_combination hpde_xb +
      (deriv (fun r ↦ wt (xb, r)) tb - deriv (fun y ↦ wx (y, tb)) xb) *
        lorentzGamma_sq_mul hwvel

private theorem hasDerivAt_static_boost_x {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (v x t : ℝ) :
    HasDerivAt (fun y ↦ lorentzBoostField v (fun z _ ↦ f z) y t)
      (lorentzGamma v * deriv f (lorentzGamma v * (x - v * t))) x := by
  rw [funext fun y ↦ lorentzBoostField_def v (fun z _ ↦ f z) y t]
  exact ((hf.differentiable (by norm_num) _).hasDerivAt.comp x
    (hasDerivAt_affine_x (lorentzGamma v) v x t)).congr_deriv (by ring)

private theorem hasDerivAt_static_boost_t {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (v x t : ℝ) :
    HasDerivAt (fun s ↦ lorentzBoostField v (fun z _ ↦ f z) x s)
      (-(lorentzGamma v * v) * deriv f (lorentzGamma v * (x - v * t))) t := by
  rw [funext fun s ↦ lorentzBoostField_def v (fun z _ ↦ f z) x s]
  exact ((hf.differentiable (by norm_num) _).hasDerivAt.comp t
    (hasDerivAt_affine_t (lorentzGamma v) v x t)).congr_deriv (by ring)

private theorem energyDensity_lorentzBoost_static_eq {V f : ℝ → ℝ} {u₀ v : ℝ}
    (hf : ContDiff ℝ 2 f) (hV : ContDiff ℝ 1 V)
    (hsol : IsKleinGordonSol V (fun x _ ↦ f x))
    (hf_bot : Tendsto f atBot (nhds u₀)) (hvac : V u₀ = 0)
    (hf'_bot : Tendsto (deriv f) atBot (nhds 0))
    (hv : v ∈ Set.Ioo (-1) 1) (x t : ℝ) :
    energyDensity V (lorentzBoostField v (fun y _ ↦ f y)) x t =
      lorentzGamma v ^ 2 *
        energyDensity V (fun y _ ↦ f y) (lorentzGamma v * x + (-lorentzGamma v * v * t)) 0 := by
  let xb := lorentzGamma v * (x - v * t)
  have hxb : xb = lorentzGamma v * x + (-lorentzGamma v * v * t) := by ring
  obtain ⟨hfirst, _, hed0⟩ := static_first_integral hf hV hsol hf_bot hvac hf'_bot xb
  rw [energyDensity_apply, (hasDerivAt_static_boost_x hf v x t).deriv,
    (hasDerivAt_static_boost_t hf v x t).deriv, lorentzBoostField_apply, ← hxb, hed0, ← hfirst]
  linear_combination -(1 / 2 : ℝ) * (deriv f xb) ^ 2 * lorentzGamma_sq_mul hv

private theorem momentumDensity_lorentzBoost_static_eq {V f : ℝ → ℝ} {u₀ : ℝ}
    (hf : ContDiff ℝ 2 f) (hV : ContDiff ℝ 1 V)
    (hsol : IsKleinGordonSol V (fun x _ ↦ f x))
    (hf_bot : Tendsto f atBot (nhds u₀)) (hvac : V u₀ = 0)
    (hf'_bot : Tendsto (deriv f) atBot (nhds 0)) (v x t : ℝ) :
    momentumDensity (lorentzBoostField v (fun y _ ↦ f y)) x t =
      (lorentzGamma v ^ 2 * v) *
        energyDensity V (fun y _ ↦ f y)
          (lorentzGamma v * x + (-lorentzGamma v * v * t)) 0 := by
  let xb := lorentzGamma v * (x - v * t)
  have hxb : xb = lorentzGamma v * x + (-lorentzGamma v * v * t) := by ring
  obtain ⟨_, _, hed0⟩ := static_first_integral hf hV hsol hf_bot hvac hf'_bot xb
  rw [momentumDensity_apply, (hasDerivAt_static_boost_x hf v x t).deriv,
    (hasDerivAt_static_boost_t hf v x t).deriv, ← hxb, hed0]
  ring

/-- Integrability of the boosted static energy density on `ℝ` for `v ∈ (-1, 1)`. -/
theorem integrable_energyDensity_lorentzBoost_static {V f : ℝ → ℝ} {u₀ v : ℝ}
    (hf : ContDiff ℝ 2 f) (hV : ContDiff ℝ 1 V)
    (hsol : IsKleinGordonSol V (fun x _ ↦ f x))
    (hf_bot : Tendsto f atBot (nhds u₀)) (hvac : V u₀ = 0)
    (hf'_bot : Tendsto (deriv f) atBot (nhds 0))
    (hint : Integrable (fun x ↦ energyDensity V (fun y _ ↦ f y) x 0))
    (hv : v ∈ Set.Ioo (-1) 1) (t : ℝ) :
    Integrable (fun x ↦ energyDensity V (lorentzBoostField v (fun y _ ↦ f y)) x t) := by
  have hcomp : Integrable (fun x ↦
      energyDensity V (fun y _ ↦ f y) (lorentzGamma v * x + (-lorentzGamma v * v * t)) 0) :=
    (integrable_comp_affine_iff (lorentzGamma_ne_zero hv) (-lorentzGamma v * v * t)).mpr hint
  exact (hcomp.const_mul (lorentzGamma v ^ 2)).congr (Filter.Eventually.of_forall fun x ↦
    (energyDensity_lorentzBoost_static_eq hf hV hsol hf_bot hvac hf'_bot hv x t).symm)

/-- Integrability of the boosted static momentum density on `ℝ` for `v ∈ (-1, 1)`. -/
theorem integrable_momentumDensity_lorentzBoost_static {V f : ℝ → ℝ} {u₀ v : ℝ}
    (hf : ContDiff ℝ 2 f) (hV : ContDiff ℝ 1 V)
    (hsol : IsKleinGordonSol V (fun x _ ↦ f x))
    (hf_bot : Tendsto f atBot (nhds u₀)) (hvac : V u₀ = 0)
    (hf'_bot : Tendsto (deriv f) atBot (nhds 0))
    (hint : Integrable (fun x ↦ energyDensity V (fun y _ ↦ f y) x 0))
    (hv : v ∈ Set.Ioo (-1) 1) (t : ℝ) :
    Integrable (fun x ↦ momentumDensity (lorentzBoostField v (fun y _ ↦ f y)) x t) := by
  have hcomp : Integrable (fun x ↦
      energyDensity V (fun y _ ↦ f y) (lorentzGamma v * x + (-lorentzGamma v * v * t)) 0) :=
    (integrable_comp_affine_iff (lorentzGamma_ne_zero hv) (-lorentzGamma v * v * t)).mpr hint
  exact (hcomp.const_mul (lorentzGamma v ^ 2 * v)).congr (Filter.Eventually.of_forall fun x ↦
    (momentumDensity_lorentzBoost_static_eq hf hV hsol hf_bot hvac hf'_bot v x t).symm)

/-- **Boosted static kink energy**: for a `C²` static solution `f` approaching a vacuum `u₀` as
`x → -∞` with `f'(x) → 0` and finite rest energy, `ū(x, t) = f(γ(x - v t))` has total energy
`E = γ M`. -/
theorem totalEnergy_lorentzBoost_static {V f : ℝ → ℝ} {u₀ v : ℝ}
    (hf : ContDiff ℝ 2 f) (hV : ContDiff ℝ 1 V)
    (hsol : IsKleinGordonSol V (fun x _ ↦ f x))
    (hf_bot : Tendsto f atBot (nhds u₀)) (hvac : V u₀ = 0)
    (hf'_bot : Tendsto (deriv f) atBot (nhds 0))
    (hint : Integrable (fun x ↦ energyDensity V (fun y _ ↦ f y) x 0))
    (hv : v ∈ Set.Ioo (-1) 1) (t : ℝ) :
    totalEnergy V (lorentzBoostField v (fun x _ ↦ f x)) t =
      lorentzGamma v * totalEnergy V (fun x _ ↦ f x) 0 := by
  have hγ_pos : 0 < lorentzGamma v := lorentzGamma_pos hv
  let u : ℝ → ℝ → ℝ := lorentzBoostField v (fun y _ ↦ f y)
  let E₀ : ℝ → ℝ := fun y ↦ energyDensity V (fun z _ ↦ f z) y 0
  let b : ℝ := -lorentzGamma v * v * t
  have hcomp : Integrable (fun x ↦ E₀ (lorentzGamma v * x + b)) :=
    (integrable_comp_affine_iff (lorentzGamma_ne_zero hv) b).mpr hint
  have hkin_eq : ∀ x, (1 / 2 : ℝ) * deriv (fun s ↦ u x s) t ^ 2 =
      ((1 / 2 : ℝ) * (lorentzGamma v * v) ^ 2) * E₀ (lorentzGamma v * x + b) := by
    intro x
    let xb := lorentzGamma v * (x - v * t)
    have hxb : xb = lorentzGamma v * x + b := by dsimp [b]; ring
    obtain ⟨_, _, hed0⟩ := static_first_integral hf hV hsol hf_bot hvac hf'_bot xb
    dsimp [u, E₀]
    rw [(hasDerivAt_static_boost_t hf v x t).deriv, ← hxb, hed0]
    ring
  have hgrad_eq : ∀ x, (1 / 2 : ℝ) * deriv (fun y ↦ u y t) x ^ 2 =
      ((1 / 2 : ℝ) * lorentzGamma v ^ 2) * E₀ (lorentzGamma v * x + b) := by
    intro x
    let xb := lorentzGamma v * (x - v * t)
    have hxb : xb = lorentzGamma v * x + b := by dsimp [b]; ring
    obtain ⟨_, _, hed0⟩ := static_first_integral hf hV hsol hf_bot hvac hf'_bot xb
    dsimp [u, E₀]
    rw [(hasDerivAt_static_boost_x hf v x t).deriv, ← hxb, hed0]
    ring
  have hpot_eq : ∀ x, V (u x t) = (1 / 2 : ℝ) * E₀ (lorentzGamma v * x + b) := by
    intro x
    let xb := lorentzGamma v * (x - v * t)
    have hxb : xb = lorentzGamma v * x + b := by dsimp [b]; ring
    obtain ⟨hfirst, _, hed0⟩ := static_first_integral hf hV hsol hf_bot hvac hf'_bot xb
    dsimp [u, E₀]
    rw [lorentzBoostField_apply, ← hxb, ← hfirst, hed0]
  have hkin_int : Integrable (fun x ↦ (1 / 2 : ℝ) * deriv (fun s ↦ u x s) t ^ 2) :=
    (hcomp.const_mul _).congr (Filter.Eventually.of_forall fun x ↦ (hkin_eq x).symm)
  have hgrad_int : Integrable (fun x ↦ (1 / 2 : ℝ) * deriv (fun y ↦ u y t) x ^ 2) :=
    (hcomp.const_mul _).congr (Filter.Eventually.of_forall fun x ↦ (hgrad_eq x).symm)
  have hpot_int : Integrable (fun x ↦ V (u x t)) :=
    (hcomp.const_mul _).congr (Filter.Eventually.of_forall fun x ↦ (hpot_eq x).symm)
  have hkg_int : Integrable (fun x ↦ (1 / 2 : ℝ) * deriv (fun s ↦ u x s) t ^ 2 +
      (1 / 2 : ℝ) * deriv (fun y ↦ u y t) x ^ 2) :=
    hkin_int.add hgrad_int
  have hI : (∫ x, E₀ (lorentzGamma v * x + b)) =
      (lorentzGamma v)⁻¹ * totalEnergy V (fun x _ ↦ f x) 0 := by
    rw [integral_comp_affine E₀ (lorentzGamma v) b, abs_of_pos hγ_pos, totalEnergy_def]
  change totalEnergy V u t = lorentzGamma v * totalEnergy V (fun x _ ↦ f x) 0
  rw [totalEnergy_def]
  simp_rw [energyDensity_apply]
  rw [MeasureTheory.integral_add hkg_int hpot_int,
    MeasureTheory.integral_add hkin_int hgrad_int]
  simp_rw [hkin_eq, hgrad_eq, hpot_eq, MeasureTheory.integral_const_mul, hI]
  have hcoeff : (1 / 2 : ℝ) * (lorentzGamma v * v) ^ 2 +
      (1 / 2 : ℝ) * lorentzGamma v ^ 2 + 1 / 2 = lorentzGamma v ^ 2 := by
    linear_combination -(1 / 2 : ℝ) * lorentzGamma_sq_sub_mul_sq hv
  have hγ_inv : lorentzGamma v ^ 2 * (lorentzGamma v)⁻¹ = lorentzGamma v := by
    rw [sq, mul_assoc, mul_inv_cancel₀ hγ_pos.ne', mul_one]
  calc ((1 / 2 : ℝ) * (lorentzGamma v * v) ^ 2) *
          ((lorentzGamma v)⁻¹ * totalEnergy V (fun x _ ↦ f x) 0) +
        ((1 / 2 : ℝ) * lorentzGamma v ^ 2) *
          ((lorentzGamma v)⁻¹ * totalEnergy V (fun x _ ↦ f x) 0) +
        (1 / 2 : ℝ) * ((lorentzGamma v)⁻¹ * totalEnergy V (fun x _ ↦ f x) 0)
      = ((1 / 2 : ℝ) * (lorentzGamma v * v) ^ 2 + (1 / 2 : ℝ) * lorentzGamma v ^ 2 + 1 / 2) *
          ((lorentzGamma v)⁻¹ * totalEnergy V (fun x _ ↦ f x) 0) := by ring
    _ = lorentzGamma v ^ 2 * ((lorentzGamma v)⁻¹ * totalEnergy V (fun x _ ↦ f x) 0) := by
          rw [hcoeff]
    _ = (lorentzGamma v ^ 2 * (lorentzGamma v)⁻¹) * totalEnergy V (fun x _ ↦ f x) 0 := by ring
    _ = lorentzGamma v * totalEnergy V (fun x _ ↦ f x) 0 := by rw [hγ_inv]

/-- **Boosted static kink momentum**: for a finite-rest-energy `C²` static solution `f`,
`ū(x, t) = f(γ(x - v t))` has total momentum `P = γ v M` at every time `t`. -/
theorem totalMomentum_lorentzBoost_static {V f : ℝ → ℝ} {u₀ v : ℝ}
    (hf : ContDiff ℝ 2 f) (hV : ContDiff ℝ 1 V)
    (hsol : IsKleinGordonSol V (fun x _ ↦ f x))
    (hf_bot : Tendsto f atBot (nhds u₀)) (hvac : V u₀ = 0)
    (hf'_bot : Tendsto (deriv f) atBot (nhds 0))
    (hint : Integrable (fun x ↦ energyDensity V (fun y _ ↦ f y) x 0))
    (hv : v ∈ Set.Ioo (-1) 1) (t : ℝ) :
    totalMomentum (lorentzBoostField v (fun x _ ↦ f x)) t =
      lorentzGamma v * v * totalEnergy V (fun x _ ↦ f x) 0 := by
  have hmd_eq : ∀ x, momentumDensity (lorentzBoostField v (fun y _ ↦ f y)) x t =
      v * energyDensity V (lorentzBoostField v (fun y _ ↦ f y)) x t := fun x ↦ by
    rw [momentumDensity_lorentzBoost_static_eq hf hV hsol hf_bot hvac hf'_bot v x t,
      energyDensity_lorentzBoost_static_eq hf hV hsol hf_bot hvac hf'_bot hv x t]
    ring
  rw [totalMomentum_def]
  simp_rw [hmd_eq]
  rw [MeasureTheory.integral_const_mul, ← totalEnergy_def,
    totalEnergy_lorentzBoost_static hf hV hsol hf_bot hvac hf'_bot hint hv t]
  ring

/-- **Relativistic energy–momentum invariant mass relation**: `E² - P² = M²` for all
`v ∈ (-1, 1)`. -/
theorem energy_sq_sub_momentum_sq_lorentzBoost_static {V f : ℝ → ℝ} {u₀ v : ℝ}
    (hf : ContDiff ℝ 2 f) (hV : ContDiff ℝ 1 V)
    (hsol : IsKleinGordonSol V (fun x _ ↦ f x))
    (hf_bot : Tendsto f atBot (nhds u₀)) (hvac : V u₀ = 0)
    (hf'_bot : Tendsto (deriv f) atBot (nhds 0))
    (hint : Integrable (fun x ↦ energyDensity V (fun y _ ↦ f y) x 0))
    (hv : v ∈ Set.Ioo (-1) 1) (t : ℝ) :
    totalEnergy V (lorentzBoostField v (fun x _ ↦ f x)) t ^ 2 -
        totalMomentum (lorentzBoostField v (fun x _ ↦ f x)) t ^ 2 =
      totalEnergy V (fun x _ ↦ f x) 0 ^ 2 := by
  rw [totalEnergy_lorentzBoost_static hf hV hsol hf_bot hvac hf'_bot hint hv t,
    totalMomentum_lorentzBoost_static hf hV hsol hf_bot hvac hf'_bot hint hv t]
  linear_combination (totalEnergy V (fun x _ ↦ f x) 0) ^ 2 * lorentzGamma_sq_sub_mul_sq hv

/-- Non-vacuity witness: `f = Real.tanh`, `V = phi4Potential`, `u₀ = -1`, and `v = 1 / 2`
satisfy all hypotheses of `totalEnergy_lorentzBoost_static`, `totalMomentum_lorentzBoost_static`,
and `energy_sq_sub_momentum_sq_lorentzBoost_static`. -/
theorem lorentzBoost_static_phi4_witness :
    ContDiff ℝ 2 Real.tanh ∧
      ContDiff ℝ 1 phi4Potential ∧
      IsKleinGordonSol phi4Potential (fun x _ ↦ Real.tanh x) ∧
      Tendsto Real.tanh atBot (nhds (-1 : ℝ)) ∧
      phi4Potential (-1) = 0 ∧
      Tendsto (deriv Real.tanh) atBot (nhds 0) ∧
      Integrable (fun x ↦ energyDensity phi4Potential (fun y _ ↦ Real.tanh y) x 0) ∧
      (1 / 2 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 := by
  have htanh_d : ∀ x : ℝ, HasDerivAt Real.tanh (1 - Real.tanh x ^ 2) x := fun x ↦
    (Real.hasDerivAt_tanh x).congr_deriv (Real.one_sub_tanh_sq x).symm
  have hderiv_tanh_eq : deriv Real.tanh = fun x : ℝ ↦ 1 - Real.tanh x ^ 2 :=
    funext fun x ↦ (htanh_d x).deriv
  have htanh_dd : ∀ x : ℝ,
      HasDerivAt (deriv Real.tanh) (-2 * Real.tanh x * (1 - Real.tanh x ^ 2)) x := by
    intro x
    rw [hderiv_tanh_eq]
    exact ((hasDerivAt_const x (1 : ℝ)).sub ((htanh_d x).pow 2)).congr_deriv (by ring)
  have hsol : IsKleinGordonSol phi4Potential (fun x _ ↦ Real.tanh x) := by
    rw [isKleinGordonSol_static_iff]
    intro x
    refine ⟨(htanh_d x).differentiableAt, (htanh_dd x).differentiableAt,
      (hasDerivAt_phi4Potential (Real.tanh x)).differentiableAt, ?_⟩
    rw [(htanh_dd x).deriv, deriv_phi4Potential]
  have hf'_bot : Tendsto (deriv Real.tanh) atBot (nhds 0) := by
    rw [hderiv_tanh_eq, show (0 : ℝ) = 1 - (-1 : ℝ) ^ 2 by norm_num]
    exact tendsto_const_nhds.sub (Real.tendsto_tanh_atBot.pow 2)
  have hint : Integrable (fun x ↦ energyDensity phi4Potential (fun y _ ↦ Real.tanh y) x 0) := by
    have hed_eq : (fun x ↦ energyDensity phi4Potential (fun y _ ↦ Real.tanh y) x 0) =
        fun x ↦ (Real.cosh x)⁻¹ ^ 4 := by
      ext x
      rw [energyDensity_apply, deriv_const 0 (Real.tanh x), Real.deriv_tanh,
        phi4Potential_apply, Real.one_sub_tanh_sq, one_div, inv_pow]
      ring
    rw [hed_eq]
    exact integrable_inv_cosh_pow_four
  refine ⟨Real.contDiff_tanh, contDiff_phi4Potential, hsol, Real.tendsto_tanh_atBot,
    phi4Potential_eq_zero_iff.mpr (Or.inl rfl), hf'_bot, hint, ⟨by norm_num, by norm_num⟩⟩

/-- Lower bound in the low-velocity quadratic expansion: `γ(v) ≥ 1 + v² / 2` for `v ∈ (-1, 1)`. -/
theorem lorentzGamma_sub_quad_nonneg {v : ℝ} (hv : v ∈ Set.Ioo (-1) 1) :
    0 ≤ lorentzGamma v - (1 + v ^ 2 / 2) := by
  have hγ_pos : 0 < lorentzGamma v := lorentzGamma_pos hv
  have h1_pos : 0 < 1 - v ^ 2 := by nlinarith [hv.1, hv.2]
  have hdiff_sq : (1 + v ^ 2 / 2) ^ 2 * (1 - v ^ 2) ≤ lorentzGamma v ^ 2 * (1 - v ^ 2) := by
    rw [lorentzGamma_sq_mul hv]
    have hident : 1 - (1 + v ^ 2 / 2) ^ 2 * (1 - v ^ 2) = v ^ 4 * (3 / 4 + v ^ 2 / 4) := by ring
    linarith [show 0 ≤ v ^ 4 * (3 / 4 + v ^ 2 / 4) by positivity]
  have hsq_le : (1 + v ^ 2 / 2) ^ 2 ≤ lorentzGamma v ^ 2 :=
    le_of_mul_le_mul_right hdiff_sq h1_pos
  have hquad_pos : 0 < 1 + v ^ 2 / 2 := by positivity
  nlinarith

/-- Quartic remainder upper bound for the low-velocity quadratic approximation:
`γ(v) - (1 + v² / 2) ≤ (7 / 6) v⁴` for `|v| ≤ 1 / 2`. -/
theorem lorentzGamma_sub_quad_le {v : ℝ} (hv : |v| ≤ 1 / 2) :
    lorentzGamma v - (1 + v ^ 2 / 2) ≤ (7 / 6 : ℝ) * v ^ 4 := by
  have habs := abs_le.mp hv
  have hv_sq : v ^ 2 ≤ 1 / 4 := by nlinarith [habs.1, habs.2]
  have hv_mem : v ∈ Set.Ioo (-1) 1 := ⟨by linarith [habs.1], by linarith [habs.2]⟩
  have hγ_pos : 0 < lorentzGamma v := lorentzGamma_pos hv_mem
  have h1_pos : 0 < 1 - v ^ 2 := by linarith
  let B := 1 + v ^ 2 / 2 + (7 / 6 : ℝ) * v ^ 4
  have hB_pos : 0 < B := by positivity
  have hprod : lorentzGamma v ^ 2 * (1 - v ^ 2) ≤ B ^ 2 * (1 - v ^ 2) := by
    rw [lorentzGamma_sq_mul hv_mem]
    have hident : B ^ 2 * (1 - v ^ 2) - 1 = v ^ 4 * (19 / 12 - (17 / 12 : ℝ) * v ^ 2 +
        (7 / 36 : ℝ) * v ^ 4 - (49 / 36 : ℝ) * v ^ 6) := by dsimp [B]; ring
    have hv4 : 0 ≤ v ^ 4 := by positivity
    have hv6_le : v ^ 6 ≤ 1 / 64 := by
      rw [show v ^ 6 = v ^ 4 * v ^ 2 by ring]
      nlinarith [sq_nonneg v, show v ^ 4 ≤ 1 / 16 by nlinarith]
    linarith [mul_nonneg hv4 (show 0 ≤ 19 / 12 - (17 / 12 : ℝ) * v ^ 2 +
      (7 / 36 : ℝ) * v ^ 4 - (49 / 36 : ℝ) * v ^ 6 by linarith)]
  have hsq_le : lorentzGamma v ^ 2 ≤ B ^ 2 := le_of_mul_le_mul_right hprod h1_pos
  have hle : lorentzGamma v ≤ B := by nlinarith
  dsimp [B] at hle; linarith

end LorentzInvariance

end Papers.arxiv_2103_12916
