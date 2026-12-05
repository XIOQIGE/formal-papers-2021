module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Janel Chua, Vaibhav Agrawal, Timothy
   Breitzman, George Gazonas, Kaushik Dayal, "Phase-Field Modeling and Peridynamics for Defect
   Dynamics, and an Augmented Phase-Field Model with Viscous Stresses", arXiv:2111.11648,
   https://arxiv.org/abs/2111.11648, DOI: https://doi.org/10.1016/j.jmps.2021.104716. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2111_11648.SupersonicObstruction

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Augmented Dynamic Phase-Field Model for Microstructure Evolution with Inertia

Formalization of Section `` ("Augmented Dynamic Phase-Field Model for
Microstructure Evolution with Inertia") of `arXiv:2111.11648`
(`manuscript.tex`), using standard Lean axioms and covering:

1. **Augmented driving force `G(ε, φ)` (Subsection 6.1, ``)**: the
   midpoint transition strain `midTransitionStrain`, the local augmented driving force
   `augmentedDrivingForce` (``), its simplified difference form
   `augmentedDrivingForce_eq_sub`, odd reflection symmetry around `(ε̄_m, 1 / 2)`, exact sign
   characterizations across the four quadrants of the `(ε, φ)` energy landscape (driving `φ`
   downward in the unphysical northwest region and upward in the unphysical southeast region),
   sharp-interface limits as `l → 0⁺`, and the inertia-free quasistatic evolution predicates
   `IsAugmentedSPFMQuasistatic` and `IsAugmentedDPFMQuasistatic`.
2. **Viscous dissipative stress in momentum balance (Subsection 6.2,
   ``)**: the regularized momentum balance PDE `IsViscousPFMomentum`
   (`ρ ∂_{tt} u = ∂_x σ + ν ρ ∂_{xxt} u`), the traveling-wave ODE `IsViscousPFMomentumTW` and
   PDE-to-ODE equivalence `viscousPFMomentum_tw_iff` for `C^3` profiles, the integrated first
   integral `IsViscousPFFirstIntegral` and first-integral equivalence
   `isViscousPFMomentumTW_iff_exists_firstIntegral`, and the supersonic sonic-crossing singularity
   resolution `viscousPF_secondDeriv_at_sonic` (`ν ρ sdot U''(x*) = C`).
3. **Augmented SPFM and DPFM characterization (Subsection 6.3,
   ``, ``)**: the coupled PDE
   systems `IsAugmentedSPFMSolution` (``),
   `IsAugmentedDPFMSolution`, and `IsAugmentedDPFMLinearSolution`
   (``), necessity of both mechanisms (`ν = 0` preserves the
   unregularized supersonic obstruction, while `G₀ = 0` prevents homogeneous nucleation in DPFM),
   traveling-wave ODE systems `IsAugmentedSPFMTW` and `IsAugmentedDPFMLinearTW`, coupled squared
   $L^2$ residual functionals `augmentedSPFMResidual` and `augmentedDPFMResidual`, and
   non-vacuity benchmark witnesses at `(E₁, E₂, ε₁m, ε₂m, ρ) = (5, 1, 1, 2, 1)`.

## Main declarations

* `Papers.arxiv_2111_11648.midTransitionStrain`,
  `Papers.arxiv_2111_11648.midTransitionStrain_def`,
  `Papers.arxiv_2111_11648.augmentedDrivingForce`,
  `Papers.arxiv_2111_11648.augmentedDrivingForce_def`,
  `Papers.arxiv_2111_11648.augmentedDrivingForce_eq_sub`,
  `Papers.arxiv_2111_11648.augmentedDrivingForce_zero_left`,
  `Papers.arxiv_2111_11648.augmentedDrivingForce_reflect`,
  `Papers.arxiv_2111_11648.augmentedDrivingForce_mem_Ioo`,
  `Papers.arxiv_2111_11648.augmentedDrivingForce_pos_iff`,
  `Papers.arxiv_2111_11648.augmentedDrivingForce_neg_iff`,
  `Papers.arxiv_2111_11648.augmentedDrivingForce_eq_zero_iff`,
  `Papers.arxiv_2111_11648.augmentedDrivingForce_neg_of_northwest`,
  `Papers.arxiv_2111_11648.augmentedDrivingForce_pos_of_southeast`,
  `Papers.arxiv_2111_11648.tendsto_augmentedDrivingForce_southwest`,
  `Papers.arxiv_2111_11648.tendsto_augmentedDrivingForce_northeast`,
  `Papers.arxiv_2111_11648.tendsto_augmentedDrivingForce_northwest`,
  `Papers.arxiv_2111_11648.tendsto_augmentedDrivingForce_southeast`,
  `Papers.arxiv_2111_11648.IsAugmentedSPFMQuasistatic`,
  `Papers.arxiv_2111_11648.isAugmentedSPFMQuasistatic_def`,
  `Papers.arxiv_2111_11648.IsAugmentedDPFMQuasistatic`,
  `Papers.arxiv_2111_11648.isAugmentedDPFMQuasistatic_def`,
  `Papers.arxiv_2111_11648.isAugmentedDPFMQuasistatic_deriv_phi_eq_zero_of_const`,
  `Papers.arxiv_2111_11648.midTransitionStrain_benchmark`.
* `Papers.arxiv_2111_11648.IsViscousPFMomentum`,
  `Papers.arxiv_2111_11648.isViscousPFMomentum_def`,
  `Papers.arxiv_2111_11648.IsViscousPFMomentumTW`,
  `Papers.arxiv_2111_11648.isViscousPFMomentumTW_def`,
  `Papers.arxiv_2111_11648.isViscousPFMomentumTW_of_nu_zero`,
  `Papers.arxiv_2111_11648.viscousPFMomentum_tw_iff`,
  `Papers.arxiv_2111_11648.IsViscousPFFirstIntegral`,
  `Papers.arxiv_2111_11648.isViscousPFFirstIntegral_def`,
  `Papers.arxiv_2111_11648.isViscousPFMomentumTW_iff_exists_firstIntegral`,
  `Papers.arxiv_2111_11648.viscousPF_secondDeriv_at_sonic`,
  `Papers.arxiv_2111_11648.viscousPF_const_eq_zero_of_nu_zero_sonic`.
* `Papers.arxiv_2111_11648.IsAugmentedSPFMSolution`,
  `Papers.arxiv_2111_11648.isAugmentedSPFMSolution_def`,
  `Papers.arxiv_2111_11648.IsAugmentedDPFMSolution`,
  `Papers.arxiv_2111_11648.isAugmentedDPFMSolution_def`,
  `Papers.arxiv_2111_11648.IsAugmentedDPFMLinearSolution`,
  `Papers.arxiv_2111_11648.isAugmentedDPFMLinearSolution_def`,
  `Papers.arxiv_2111_11648.isAugmentedDPFMLinearSolution_iff`,
  `Papers.arxiv_2111_11648.isAugmentedSPFMSolution_imp_unregularizedMomentumTW_of_nu_zero`,
  `Papers.arxiv_2111_11648.augmentedSPFM_no_nontrivial_supersonic_tw_of_nu_zero`,
  `Papers.arxiv_2111_11648.augmentedSPFM_no_nontrivial_small_scale_supersonic_tw_of_nu_zero`,
  `Papers.arxiv_2111_11648.isAugmentedDPFMSolution_imp_unregularizedMomentumTW_of_nu_zero`,
  `Papers.arxiv_2111_11648.augmentedDPFM_no_nontrivial_supersonic_tw_of_nu_zero`,
  `Papers.arxiv_2111_11648.augmentedDPFM_no_nontrivial_small_scale_supersonic_tw_of_nu_zero`,
  `Papers.arxiv_2111_11648.augmentedDPFM_deriv_phi_eq_zero_of_const_phi_G₀_zero`,
  `Papers.arxiv_2111_11648.augmentedDPFMLinear_deriv_phi_eq_zero_of_const_phi_G₀_zero`.
* `Papers.arxiv_2111_11648.IsAugmentedSPFMTW`,
  `Papers.arxiv_2111_11648.isAugmentedSPFMTW_def`,
  `Papers.arxiv_2111_11648.augmentedSPFM_tw_iff`,
  `Papers.arxiv_2111_11648.IsAugmentedDPFMLinearTW`,
  `Papers.arxiv_2111_11648.isAugmentedDPFMLinearTW_def`,
  `Papers.arxiv_2111_11648.augmentedDPFMLinear_tw_iff`,
  `Papers.arxiv_2111_11648.augmentedSPFMMomentumResidual`,
  `Papers.arxiv_2111_11648.augmentedSPFMMomentumResidual_def`,
  `Papers.arxiv_2111_11648.augmentedSPFMPhaseResidual`,
  `Papers.arxiv_2111_11648.augmentedSPFMPhaseResidual_def`,
  `Papers.arxiv_2111_11648.augmentedSPFMResidual`,
  `Papers.arxiv_2111_11648.augmentedSPFMResidual_def`,
  `Papers.arxiv_2111_11648.augmentedDPFMPhaseResidual`,
  `Papers.arxiv_2111_11648.augmentedDPFMPhaseResidual_def`,
  `Papers.arxiv_2111_11648.augmentedDPFMResidual`,
  `Papers.arxiv_2111_11648.augmentedDPFMResidual_def`,
  `Papers.arxiv_2111_11648.augmentedSPFMResidual_nonneg`,
  `Papers.arxiv_2111_11648.augmentedSPFMResidual_eq_zero_iff`,
  `Papers.arxiv_2111_11648.augmentedDPFMResidual_nonneg`,
  `Papers.arxiv_2111_11648.augmentedDPFMResidual_eq_zero_iff`,
  `Papers.arxiv_2111_11648.augmented_supersonic_viscous_flux_witness`,
  `Papers.arxiv_2111_11648.augmentedDPFMLinear_benchmark_witness`,
  `Papers.arxiv_2111_11648.augmentedSPFM_benchmark_witness`.

## Source correspondence

In `manuscript.tex`:
- Section ``:
  - Subsection `` (``): `midTransitionStrain`,
    `augmentedDrivingForce`, `augmentedDrivingForce_eq_sub`,
    `augmentedDrivingForce_neg_of_northwest`, `augmentedDrivingForce_pos_of_southeast`,
    sharp-interface limits as `l → 0⁺`, `IsAugmentedSPFMQuasistatic`, and
    `IsAugmentedDPFMQuasistatic`.
  - Subsection ``: `IsViscousPFMomentum`, `IsViscousPFMomentumTW`,
    `viscousPFMomentum_tw_iff`, `IsViscousPFFirstIntegral`,
    `isViscousPFMomentumTW_iff_exists_firstIntegral`, and `viscousPF_secondDeriv_at_sonic`.
  - Subsections `` and ``
    (``, ``):
    `IsAugmentedSPFMSolution`, `IsAugmentedDPFMSolution`, `IsAugmentedDPFMLinearSolution`,
    essential-mechanism theorems for `ν = 0` and `G₀ = 0`, traveling-wave systems
    `IsAugmentedSPFMTW` and `IsAugmentedDPFMLinearTW`, coupled squared residuals
    `augmentedSPFMResidual` and `augmentedDPFMResidual`, and benchmark parameter witnesses.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Interval Topology

namespace Papers.arxiv_2111_11648

/-! ### Subsection 6.1: Augmented driving force `G(ε, φ)` and quasistatic evolution -/

/-- Midpoint spinodal transition strain `ε̄_m = (ε₁m + ε₂m) / 2` separating the phase-1 and
phase-2 strain regimes in the augmented driving force `G(ε, φ)`. -/
@[expose] def midTransitionStrain (ε₁m ε₂m : ℝ) : ℝ :=
  (ε₁m + ε₂m) / 2

/-- Definitional formula for `Papers.arxiv_2111_11648.midTransitionStrain`. -/
theorem midTransitionStrain_def (ε₁m ε₂m : ℝ) :
    midTransitionStrain ε₁m ε₂m = (ε₁m + ε₂m) / 2 := rfl

/-- Local augmented driving force `G(ε, φ)` driving the phase field away from unphysical
quadrants of the `(ε, φ)` energy landscape:
`G(ε, φ) = G₀ * (H_l(φ - 1 / 2) * (H_l(ε - ε̄_m) - 1) + (1 - H_l(φ - 1 / 2)) * H_l(ε - ε̄_m))`. -/
@[expose] def augmentedDrivingForce (G₀ ε₁m ε₂m l ε φ : ℝ) : ℝ :=
  G₀ * (regHeaviside l (φ - 1 / 2) * (regHeaviside l (ε - midTransitionStrain ε₁m ε₂m) - 1) +
    (1 - regHeaviside l (φ - 1 / 2)) * regHeaviside l (ε - midTransitionStrain ε₁m ε₂m))

/-- Definitional formula for `Papers.arxiv_2111_11648.augmentedDrivingForce`. -/
theorem augmentedDrivingForce_def (G₀ ε₁m ε₂m l ε φ : ℝ) :
    augmentedDrivingForce G₀ ε₁m ε₂m l ε φ =
      G₀ * (regHeaviside l (φ - 1 / 2) *
          (regHeaviside l (ε - midTransitionStrain ε₁m ε₂m) - 1) +
        (1 - regHeaviside l (φ - 1 / 2)) *
          regHeaviside l (ε - midTransitionStrain ε₁m ε₂m)) := rfl

/-- Algebraic simplification of `augmentedDrivingForce` to a difference of regularized Heaviside
terms: `G(ε, φ) = G₀ * (H_l(ε - ε̄_m) - H_l(φ - 1 / 2))`. -/
theorem augmentedDrivingForce_eq_sub (G₀ ε₁m ε₂m l ε φ : ℝ) :
    augmentedDrivingForce G₀ ε₁m ε₂m l ε φ =
      G₀ * (regHeaviside l (ε - midTransitionStrain ε₁m ε₂m) - regHeaviside l (φ - 1 / 2)) := by
  rw [augmentedDrivingForce_def]
  ring

/-- When `G₀ = 0`, the augmented driving force vanishes identically. -/
@[simp]
theorem augmentedDrivingForce_zero_left (ε₁m ε₂m l ε φ : ℝ) :
    augmentedDrivingForce 0 ε₁m ε₂m l ε φ = 0 := by
  rw [augmentedDrivingForce_def, zero_mul]

/-- Odd reflection symmetry of `augmentedDrivingForce` across
`(midTransitionStrain ε₁m ε₂m, 1 / 2)`: `G(2 ε̄_m - ε, 1 - φ) = -G(ε, φ)`. -/
theorem augmentedDrivingForce_reflect (G₀ ε₁m ε₂m l ε φ : ℝ) :
    augmentedDrivingForce G₀ ε₁m ε₂m l (2 * midTransitionStrain ε₁m ε₂m - ε) (1 - φ) =
      -augmentedDrivingForce G₀ ε₁m ε₂m l ε φ := by
  rw [augmentedDrivingForce_eq_sub, augmentedDrivingForce_eq_sub]
  have hε : 2 * midTransitionStrain ε₁m ε₂m - ε - midTransitionStrain ε₁m ε₂m =
      -(ε - midTransitionStrain ε₁m ε₂m) := by ring
  have hφ : 1 - φ - 1 / 2 = -(φ - 1 / 2) := by ring
  rw [hε, hφ, regHeaviside_neg, regHeaviside_neg]
  ring

/-- For `0 < G₀`, `augmentedDrivingForce G₀ ε₁m ε₂m l ε φ` lies strictly in `(-G₀, G₀)`. -/
theorem augmentedDrivingForce_mem_Ioo {G₀ : ℝ} (hG₀ : 0 < G₀) (ε₁m ε₂m l ε φ : ℝ) :
    augmentedDrivingForce G₀ ε₁m ε₂m l ε φ ∈ Ioo (-G₀) G₀ := by
  rw [augmentedDrivingForce_eq_sub]
  have hε := regHeaviside_mem_Ioo l (ε - midTransitionStrain ε₁m ε₂m)
  have hφ := regHeaviside_mem_Ioo l (φ - 1 / 2)
  exact ⟨by nlinarith [hε.1, hφ.2], by nlinarith [hε.2, hφ.1]⟩

/-- For `0 < G₀` and `0 < l`, `augmentedDrivingForce` is strictly positive if and only if
`φ - 1 / 2 < ε - midTransitionStrain ε₁m ε₂m`. -/
theorem augmentedDrivingForce_pos_iff {G₀ ε₁m ε₂m l ε φ : ℝ}
    (hG₀ : 0 < G₀) (hl : 0 < l) :
    0 < augmentedDrivingForce G₀ ε₁m ε₂m l ε φ ↔
      φ - 1 / 2 < ε - midTransitionStrain ε₁m ε₂m := by
  rw [augmentedDrivingForce_eq_sub, mul_pos_iff_of_pos_left hG₀, sub_pos,
    (regHeaviside_strictMono hl).lt_iff_lt]

/-- For `0 < G₀` and `0 < l`, `augmentedDrivingForce` is strictly negative if and only if
`ε - midTransitionStrain ε₁m ε₂m < φ - 1 / 2`. -/
theorem augmentedDrivingForce_neg_iff {G₀ ε₁m ε₂m l ε φ : ℝ}
    (hG₀ : 0 < G₀) (hl : 0 < l) :
    augmentedDrivingForce G₀ ε₁m ε₂m l ε φ < 0 ↔
      ε - midTransitionStrain ε₁m ε₂m < φ - 1 / 2 := by
  have hneg : augmentedDrivingForce G₀ ε₁m ε₂m l ε φ < 0 ↔
      0 < augmentedDrivingForce G₀ ε₁m ε₂m l (2 * midTransitionStrain ε₁m ε₂m - ε) (1 - φ) := by
    rw [augmentedDrivingForce_reflect]
    exact neg_pos.symm
  rw [hneg, augmentedDrivingForce_pos_iff hG₀ hl]
  constructor <;> intro h <;> linarith

/-- For `0 < G₀` and `0 < l`, `augmentedDrivingForce` vanishes if and only if
`ε - midTransitionStrain ε₁m ε₂m = φ - 1 / 2`. -/
theorem augmentedDrivingForce_eq_zero_iff {G₀ ε₁m ε₂m l ε φ : ℝ}
    (hG₀ : 0 < G₀) (hl : 0 < l) :
    augmentedDrivingForce G₀ ε₁m ε₂m l ε φ = 0 ↔
      ε - midTransitionStrain ε₁m ε₂m = φ - 1 / 2 := by
  rw [augmentedDrivingForce_eq_sub, mul_eq_zero, or_iff_right hG₀.ne', sub_eq_zero,
    (regHeaviside_strictMono hl).injective.eq_iff]

/-- Northwest quadrant (`ε < ε̄_m` and `1 / 2 < φ`): for `0 < G₀` and `0 < l`,
`augmentedDrivingForce` is strictly negative, driving `φ` downward toward phase 1. -/
theorem augmentedDrivingForce_neg_of_northwest {G₀ ε₁m ε₂m l ε φ : ℝ}
    (hG₀ : 0 < G₀) (hl : 0 < l)
    (hε : ε < midTransitionStrain ε₁m ε₂m) (hφ : 1 / 2 < φ) :
    augmentedDrivingForce G₀ ε₁m ε₂m l ε φ < 0 :=
  (augmentedDrivingForce_neg_iff hG₀ hl).mpr (by linarith)

/-- Southeast quadrant (`ε̄_m < ε` and `φ < 1 / 2`): for `0 < G₀` and `0 < l`,
`augmentedDrivingForce` is strictly positive, driving `φ` upward toward phase 2. -/
theorem augmentedDrivingForce_pos_of_southeast {G₀ ε₁m ε₂m l ε φ : ℝ}
    (hG₀ : 0 < G₀) (hl : 0 < l)
    (hε : midTransitionStrain ε₁m ε₂m < ε) (hφ : φ < 1 / 2) :
    0 < augmentedDrivingForce G₀ ε₁m ε₂m l ε φ :=
  (augmentedDrivingForce_pos_iff hG₀ hl).mpr (by linarith)

/-- Sharp-interface limit in the physical southwest quadrant (`ε < ε̄_m`, `φ < 1 / 2`):
`augmentedDrivingForce G₀ ε₁m ε₂m l ε φ → 0` as `l → 0⁺`. -/
theorem tendsto_augmentedDrivingForce_southwest {G₀ ε₁m ε₂m ε φ : ℝ}
    (hε : ε < midTransitionStrain ε₁m ε₂m) (hφ : φ < 1 / 2) :
    Tendsto (fun l ↦ augmentedDrivingForce G₀ ε₁m ε₂m l ε φ) (𝓝[>] 0) (𝓝 0) := by
  have heq : (fun l ↦ augmentedDrivingForce G₀ ε₁m ε₂m l ε φ) =
      fun l ↦ G₀ * (regHeaviside l (ε - midTransitionStrain ε₁m ε₂m) -
        regHeaviside l (φ - 1 / 2)) :=
    funext fun l ↦ augmentedDrivingForce_eq_sub G₀ ε₁m ε₂m l ε φ
  rw [heq]
  have h1 := tendsto_regHeaviside_nhdsWithin_zero_of_neg (sub_neg.mpr hε)
  have h2 := tendsto_regHeaviside_nhdsWithin_zero_of_neg (sub_neg.mpr hφ)
  simpa using (h1.sub h2).const_mul G₀

/-- Sharp-interface limit in the physical northeast quadrant (`ε̄_m < ε`, `1 / 2 < φ`):
`augmentedDrivingForce G₀ ε₁m ε₂m l ε φ → 0` as `l → 0⁺`. -/
theorem tendsto_augmentedDrivingForce_northeast {G₀ ε₁m ε₂m ε φ : ℝ}
    (hε : midTransitionStrain ε₁m ε₂m < ε) (hφ : 1 / 2 < φ) :
    Tendsto (fun l ↦ augmentedDrivingForce G₀ ε₁m ε₂m l ε φ) (𝓝[>] 0) (𝓝 0) := by
  have heq : (fun l ↦ augmentedDrivingForce G₀ ε₁m ε₂m l ε φ) =
      fun l ↦ G₀ * (regHeaviside l (ε - midTransitionStrain ε₁m ε₂m) -
        regHeaviside l (φ - 1 / 2)) :=
    funext fun l ↦ augmentedDrivingForce_eq_sub G₀ ε₁m ε₂m l ε φ
  rw [heq]
  have h1 := tendsto_regHeaviside_nhdsWithin_zero_of_pos (sub_pos.mpr hε)
  have h2 := tendsto_regHeaviside_nhdsWithin_zero_of_pos (sub_pos.mpr hφ)
  simpa using (h1.sub h2).const_mul G₀

/-- Sharp-interface limit in the unphysical northwest quadrant (`ε < ε̄_m`, `1 / 2 < φ`):
`augmentedDrivingForce G₀ ε₁m ε₂m l ε φ → -G₀` as `l → 0⁺`. -/
theorem tendsto_augmentedDrivingForce_northwest {G₀ ε₁m ε₂m ε φ : ℝ}
    (hε : ε < midTransitionStrain ε₁m ε₂m) (hφ : 1 / 2 < φ) :
    Tendsto (fun l ↦ augmentedDrivingForce G₀ ε₁m ε₂m l ε φ) (𝓝[>] 0) (𝓝 (-G₀)) := by
  have heq : (fun l ↦ augmentedDrivingForce G₀ ε₁m ε₂m l ε φ) =
      fun l ↦ G₀ * (regHeaviside l (ε - midTransitionStrain ε₁m ε₂m) -
        regHeaviside l (φ - 1 / 2)) :=
    funext fun l ↦ augmentedDrivingForce_eq_sub G₀ ε₁m ε₂m l ε φ
  rw [heq]
  have h1 := tendsto_regHeaviside_nhdsWithin_zero_of_neg (sub_neg.mpr hε)
  have h2 := tendsto_regHeaviside_nhdsWithin_zero_of_pos (sub_pos.mpr hφ)
  simpa using (h1.sub h2).const_mul G₀

/-- Sharp-interface limit in the unphysical southeast quadrant (`ε̄_m < ε`, `φ < 1 / 2`):
`augmentedDrivingForce G₀ ε₁m ε₂m l ε φ → G₀` as `l → 0⁺`. -/
theorem tendsto_augmentedDrivingForce_southeast {G₀ ε₁m ε₂m ε φ : ℝ}
    (hε : midTransitionStrain ε₁m ε₂m < ε) (hφ : φ < 1 / 2) :
    Tendsto (fun l ↦ augmentedDrivingForce G₀ ε₁m ε₂m l ε φ) (𝓝[>] 0) (𝓝 G₀) := by
  have heq : (fun l ↦ augmentedDrivingForce G₀ ε₁m ε₂m l ε φ) =
      fun l ↦ G₀ * (regHeaviside l (ε - midTransitionStrain ε₁m ε₂m) -
        regHeaviside l (φ - 1 / 2)) :=
    funext fun l ↦ augmentedDrivingForce_eq_sub G₀ ε₁m ε₂m l ε φ
  rw [heq]
  have h1 := tendsto_regHeaviside_nhdsWithin_zero_of_pos (sub_pos.mpr hε)
  have h2 := tendsto_regHeaviside_nhdsWithin_zero_of_neg (sub_neg.mpr hφ)
  simpa using (h1.sub h2).const_mul G₀

/-- Quasistatic (inertia-free) augmented standard phase-field system at `(x, t)`:
`∂_x σ = 0` and `μ ∂_t φ = κ f + G(∂_x u, φ)`. -/
@[expose] def IsAugmentedSPFMQuasistatic
    (mu kappa alpha Theta dPsi G₀ ε₁m ε₂m E₁ E₂ l : ℝ)
    (u phi : ℝ → ℝ → ℝ) (x t : ℝ) : Prop :=
  deriv (fun y ↦ pfStress E₁ E₂ l (fun z ↦ u z t) (fun z ↦ phi z t) y) x = 0 ∧
    mu * deriv (fun τ ↦ phi x τ) t =
      kappa * spfmDrivingForce alpha Theta dPsi E₁ E₂ l (fun z ↦ u z t) (fun z ↦ phi z t) x +
        augmentedDrivingForce G₀ ε₁m ε₂m l (deriv (fun z ↦ u z t) x) (phi x t)

/-- Definitional formula for `Papers.arxiv_2111_11648.IsAugmentedSPFMQuasistatic`. -/
theorem isAugmentedSPFMQuasistatic_def
    (mu kappa alpha Theta dPsi G₀ ε₁m ε₂m E₁ E₂ l : ℝ)
    (u phi : ℝ → ℝ → ℝ) (x t : ℝ) :
    IsAugmentedSPFMQuasistatic mu kappa alpha Theta dPsi G₀ ε₁m ε₂m E₁ E₂ l u phi x t =
      (deriv (fun y ↦ pfStress E₁ E₂ l (fun z ↦ u z t) (fun z ↦ phi z t) y) x = 0 ∧
        mu * deriv (fun τ ↦ phi x τ) t =
          kappa * spfmDrivingForce alpha Theta dPsi E₁ E₂ l (fun z ↦ u z t) (fun z ↦ phi z t) x +
            augmentedDrivingForce G₀ ε₁m ε₂m l (deriv (fun z ↦ u z t) x) (phi x t)) := rfl

/-- Quasistatic (inertia-free) augmented dynamic phase-field system at `(x, t)`:
`∂_x σ = 0` and `∂_t φ = |∂_x φ| (κ f) + G(∂_x u, φ)`. -/
@[expose] def IsAugmentedDPFMQuasistatic
    (kappa alpha dPsi G₀ ε₁m ε₂m E₁ E₂ l : ℝ)
    (u phi : ℝ → ℝ → ℝ) (x t : ℝ) : Prop :=
  deriv (fun y ↦ pfStress E₁ E₂ l (fun z ↦ u z t) (fun z ↦ phi z t) y) x = 0 ∧
    deriv (fun τ ↦ phi x τ) t =
      |deriv (fun z ↦ phi z t) x| *
          (kappa * dpfmDrivingForce alpha dPsi E₁ E₂ l (fun z ↦ u z t) (fun z ↦ phi z t) x) +
        augmentedDrivingForce G₀ ε₁m ε₂m l (deriv (fun z ↦ u z t) x) (phi x t)

/-- Definitional formula for `Papers.arxiv_2111_11648.IsAugmentedDPFMQuasistatic`. -/
theorem isAugmentedDPFMQuasistatic_def
    (kappa alpha dPsi G₀ ε₁m ε₂m E₁ E₂ l : ℝ)
    (u phi : ℝ → ℝ → ℝ) (x t : ℝ) :
    IsAugmentedDPFMQuasistatic kappa alpha dPsi G₀ ε₁m ε₂m E₁ E₂ l u phi x t =
      (deriv (fun y ↦ pfStress E₁ E₂ l (fun z ↦ u z t) (fun z ↦ phi z t) y) x = 0 ∧
        deriv (fun τ ↦ phi x τ) t =
          |deriv (fun z ↦ phi z t) x| *
              (kappa *
                dpfmDrivingForce alpha dPsi E₁ E₂ l (fun z ↦ u z t) (fun z ↦ phi z t) x) +
            augmentedDrivingForce G₀ ε₁m ε₂m l (deriv (fun z ↦ u z t) x) (phi x t)) := rfl

/-- Without `G` (`G₀ = 0`), a spatially homogeneous phase state `φ(·, t) ≡ φ₀` in the quasistatic
dynamic phase-field model undergoes zero phase evolution (`∂_t φ = 0`). -/
theorem isAugmentedDPFMQuasistatic_deriv_phi_eq_zero_of_const
    {kappa alpha dPsi ε₁m ε₂m E₁ E₂ l phi₀ : ℝ} {u phi : ℝ → ℝ → ℝ} {x t : ℝ}
    (hconst : ∀ y, phi y t = phi₀)
    (hsol : IsAugmentedDPFMQuasistatic kappa alpha dPsi 0 ε₁m ε₂m E₁ E₂ l u phi x t) :
    deriv (fun τ ↦ phi x τ) t = 0 := by
  rw [isAugmentedDPFMQuasistatic_def] at hsol
  have hfun : (fun z ↦ phi z t) = fun _ ↦ phi₀ := funext hconst
  have hdx : deriv (fun z ↦ phi z t) x = 0 := by rw [hfun, deriv_const]
  rw [hsol.2, hdx, abs_zero, zero_mul, augmentedDrivingForce_zero_left, add_zero]

/-- Benchmark transition strain midpoint `midTransitionStrain 1 2 = 3 / 2`. -/
theorem midTransitionStrain_benchmark : midTransitionStrain 1 2 = 3 / 2 := by
  rw [midTransitionStrain_def]
  norm_num

/-! ### Subsection 6.2: Viscous dissipative stress and supersonic regularization -/

private lemma deriv_sub_mul_time_local {f : ℝ → ℝ} (hf : Differentiable ℝ f) (x sdot t : ℝ) :
    deriv (fun τ ↦ f (x - sdot * τ)) t = -sdot * deriv f (x - sdot * t) := by
  have hlin : HasDerivAt (fun τ : ℝ ↦ x - sdot * τ) (-sdot) t := by
    simpa [mul_one] using ((hasDerivAt_id t).const_mul sdot).const_sub x
  have hd := (hf (x - sdot * t)).hasDerivAt.comp t hlin
  simpa [Function.comp_def, mul_comm] using hd.deriv

private lemma deriv2_sub_mul_time_local {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (x sdot t : ℝ) :
    deriv^[2] (fun τ ↦ f (x - sdot * τ)) t = sdot ^ 2 * deriv^[2] f (x - sdot * t) := by
  have hf0 : Differentiable ℝ f := hf.differentiable two_ne_zero
  have hf1 : Differentiable ℝ (deriv f) := hf.differentiable_deriv_two
  change deriv (deriv (fun τ ↦ f (x - sdot * τ))) t = sdot ^ 2 * deriv^[2] f (x - sdot * t)
  rw [show deriv (fun τ ↦ f (x - sdot * τ)) = fun τ ↦ -sdot * deriv f (x - sdot * τ) from
    funext (deriv_sub_mul_time_local hf0 x sdot)]
  have hlin : HasDerivAt (fun τ : ℝ ↦ x - sdot * τ) (-sdot) t := by
    simpa [mul_one] using ((hasDerivAt_id t).const_mul sdot).const_sub x
  have hd := ((hf1 (x - sdot * t)).hasDerivAt.comp t hlin).const_mul (-sdot)
  have hd' : deriv (fun τ ↦ -sdot * deriv f (x - sdot * τ)) t =
      -sdot * (deriv (deriv f) (x - sdot * t) * -sdot) := by
    simpa [Function.comp_def] using hd.deriv
  rw [hd']
  change -sdot * (deriv^[2] f (x - sdot * t) * -sdot) = sdot ^ 2 * deriv^[2] f (x - sdot * t)
  ring

private lemma deriv2_deriv_time_tw {U : ℝ → ℝ} (hU : ContDiff ℝ 3 U) (x sdot t : ℝ) :
    deriv^[2] (fun y ↦ deriv (fun τ ↦ U (y - sdot * τ)) t) x =
      -sdot * deriv^[3] U (x - sdot * t) := by
  have hU0 : Differentiable ℝ U := hU.differentiable (by norm_num)
  have hU1 : ContDiff ℝ 2 (deriv U) := hU.deriv' (n := 2)
  have hU' : Differentiable ℝ (deriv U) := hU1.differentiable two_ne_zero
  have hU'' : Differentiable ℝ (deriv (deriv U)) := hU1.differentiable_deriv_two
  have h1 : (fun y ↦ deriv (fun τ ↦ U (y - sdot * τ)) t) =
      fun y ↦ -sdot * deriv U (y - sdot * t) :=
    funext fun y ↦ deriv_sub_mul_time_local hU0 y sdot t
  have h2 : deriv (fun y ↦ -sdot * deriv U (y - sdot * t)) =
      fun y ↦ -sdot * deriv (deriv U) (y - sdot * t) := by
    ext y
    have hd := ((hU' (y - sdot * t)).hasDerivAt.comp y
      ((hasDerivAt_id y).sub_const _)).const_mul (-sdot)
    simpa [Function.comp_def] using hd.deriv
  have hd3 := ((hU'' (x - sdot * t)).hasDerivAt.comp x
    ((hasDerivAt_id x).sub_const _)).const_mul (-sdot)
  change deriv (deriv (fun y ↦ deriv (fun τ ↦ U (y - sdot * τ)) t)) x =
    -sdot * deriv (deriv (deriv U)) (x - sdot * t)
  rw [h1, h2]
  simpa [Function.comp_def] using hd3.deriv

private lemma deriv_pfStress_tw {E₁ E₂ l sdot : ℝ} {U Phi : ℝ → ℝ} (x t : ℝ) :
    deriv (fun y ↦ pfStress E₁ E₂ l (fun z ↦ U (z - sdot * t))
      (fun z ↦ Phi (z - sdot * t)) y) x =
    deriv (fun y ↦ pfStress E₁ E₂ l U Phi y) (x - sdot * t) := by
  have hstress_eq :
      (fun y ↦ pfStress E₁ E₂ l (fun z ↦ U (z - sdot * t)) (fun z ↦ Phi (z - sdot * t)) y) =
        fun y ↦ pfStress E₁ E₂ l U Phi (y - sdot * t) := by
    ext y
    rw [pfStress_def, pfStress_def, deriv_comp_sub_const U (sdot * t) y]
  rw [hstress_eq, deriv_comp_sub_const (pfStress E₁ E₂ l U Phi) (sdot * t) x]

/-- Viscous-regularized phase-field momentum balance PDE at `(x, t)`:
`ρ ∂_{tt} u = ∂_x σ + ν ρ ∂_{xxt} u`. -/
@[expose] def IsViscousPFMomentum (rho nu E₁ E₂ l : ℝ)
    (u phi : ℝ → ℝ → ℝ) (x t : ℝ) : Prop :=
  rho * deriv^[2] (fun τ ↦ u x τ) t =
    deriv (fun y ↦ pfStress E₁ E₂ l (fun z ↦ u z t) (fun z ↦ phi z t) y) x +
      nu * rho * deriv^[2] (fun y ↦ deriv (fun τ ↦ u y τ) t) x

/-- Definitional formula for `Papers.arxiv_2111_11648.IsViscousPFMomentum`. -/
theorem isViscousPFMomentum_def (rho nu E₁ E₂ l : ℝ)
    (u phi : ℝ → ℝ → ℝ) (x t : ℝ) :
    IsViscousPFMomentum rho nu E₁ E₂ l u phi x t =
      (rho * deriv^[2] (fun τ ↦ u x τ) t =
        deriv (fun y ↦ pfStress E₁ E₂ l (fun z ↦ u z t) (fun z ↦ phi z t) y) x +
          nu * rho * deriv^[2] (fun y ↦ deriv (fun τ ↦ u y τ) t) x) := rfl

/-- Traveling-wave viscous momentum balance ODE
`sdot² ρ U''(x) = (E(Φ(x)) U'(x))' - ν ρ sdot U'''(x)` in moving coordinate `x̃ = x - sdot * t`. -/
@[expose] def IsViscousPFMomentumTW (rho nu E₁ E₂ l sdot : ℝ)
    (U Phi : ℝ → ℝ) (x : ℝ) : Prop :=
  sdot ^ 2 * rho * deriv^[2] U x =
    deriv (fun y ↦ pfStress E₁ E₂ l U Phi y) x -
      nu * rho * sdot * deriv^[3] U x

/-- Definitional formula for `Papers.arxiv_2111_11648.IsViscousPFMomentumTW`. -/
theorem isViscousPFMomentumTW_def (rho nu E₁ E₂ l sdot : ℝ)
    (U Phi : ℝ → ℝ) (x : ℝ) :
    IsViscousPFMomentumTW rho nu E₁ E₂ l sdot U Phi x =
      (sdot ^ 2 * rho * deriv^[2] U x =
        deriv (fun y ↦ pfStress E₁ E₂ l U Phi y) x -
          nu * rho * sdot * deriv^[3] U x) := rfl

/-- When `nu = 0`, `IsViscousPFMomentumTW` reduces identically to `IsUnregularizedPFMomentumTW`. -/
theorem isViscousPFMomentumTW_of_nu_zero (rho E₁ E₂ l sdot : ℝ)
    (U Phi : ℝ → ℝ) (x : ℝ) :
    IsViscousPFMomentumTW rho 0 E₁ E₂ l sdot U Phi x ↔
      IsUnregularizedPFMomentumTW E₁ E₂ l rho sdot U Phi x := by
  rw [isViscousPFMomentumTW_def, isUnregularizedPFMomentumTW_def]
  simp only [zero_mul, sub_zero]

/-- PDE-to-traveling-wave equivalence for the viscous phase-field momentum equation: for
`U ∈ C^3(ℝ)` and `u(x, t) = U(x - sdot * t)`, `φ(x, t) = Φ(x - sdot * t)`, `IsViscousPFMomentum`
holds at `(x, t)` if and only if `IsViscousPFMomentumTW` holds at `x - sdot * t`. -/
theorem viscousPFMomentum_tw_iff {rho nu E₁ E₂ l sdot : ℝ} {U Phi : ℝ → ℝ}
    (hU : ContDiff ℝ 3 U) (x t : ℝ) :
    IsViscousPFMomentum rho nu E₁ E₂ l
        (fun y τ ↦ U (y - sdot * τ)) (fun y τ ↦ Phi (y - sdot * τ)) x t ↔
      IsViscousPFMomentumTW rho nu E₁ E₂ l sdot U Phi (x - sdot * t) := by
  rw [isViscousPFMomentum_def, isViscousPFMomentumTW_def,
    deriv2_sub_mul_time_local (hU.of_le (by norm_num)) x sdot t,
    deriv_pfStress_tw x t, deriv2_deriv_time_tw hU x sdot t]
  constructor <;> intro h <;> linarith

/-- Integrated first-integral form `(ρ sdot² - E(Φ(x))) U'(x) + ν ρ sdot U''(x) = C` of the
viscous phase-field traveling-wave momentum equation. -/
@[expose] def IsViscousPFFirstIntegral (rho nu E₁ E₂ l sdot C : ℝ)
    (U Phi : ℝ → ℝ) (x : ℝ) : Prop :=
  (rho * sdot ^ 2 - modulatedModulus E₁ E₂ l (Phi x)) * deriv U x +
    nu * rho * sdot * deriv^[2] U x = C

/-- Definitional formula for `Papers.arxiv_2111_11648.IsViscousPFFirstIntegral`. -/
theorem isViscousPFFirstIntegral_def (rho nu E₁ E₂ l sdot C : ℝ)
    (U Phi : ℝ → ℝ) (x : ℝ) :
    IsViscousPFFirstIntegral rho nu E₁ E₂ l sdot C U Phi x =
      ((rho * sdot ^ 2 - modulatedModulus E₁ E₂ l (Phi x)) * deriv U x +
        nu * rho * sdot * deriv^[2] U x = C) := rfl

/-- First-integral equivalence for the viscous traveling-wave momentum equation: for `U ∈ C^3(ℝ)`
and `Phi ∈ C^1(ℝ)`, `IsViscousPFMomentumTW` holds everywhere on `ℝ` if and only if there exists a
constant `C` satisfying `(ρ sdot² - E(Φ(x))) U'(x) + ν ρ sdot U''(x) = C` everywhere on `ℝ`. -/
theorem isViscousPFMomentumTW_iff_exists_firstIntegral {rho nu E₁ E₂ l sdot : ℝ}
    {U Phi : ℝ → ℝ} (hU : ContDiff ℝ 3 U) (hPhi : ContDiff ℝ 1 Phi) :
    (∀ x, IsViscousPFMomentumTW rho nu E₁ E₂ l sdot U Phi x) ↔
      ∃ C : ℝ, ∀ x, IsViscousPFFirstIntegral rho nu E₁ E₂ l sdot C U Phi x := by
  let F : ℝ → ℝ := fun x ↦
    (rho * sdot ^ 2 - modulatedModulus E₁ E₂ l (Phi x)) * deriv U x +
      nu * rho * sdot * deriv^[2] U x
  have hFeq : F = fun x ↦
      rho * sdot ^ 2 * deriv U x - pfStress E₁ E₂ l U Phi x + nu * rho * sdot * deriv^[2] U x :=
    funext fun x ↦ by dsimp only [F]; rw [pfStress_def]; ring
  have hU1 : ContDiff ℝ 2 (deriv U) := hU.deriv' (n := 2)
  have hU'd : Differentiable ℝ (deriv U) := hU1.differentiable two_ne_zero
  have hU''d : Differentiable ℝ (deriv (deriv U)) := hU1.differentiable_deriv_two
  have hσd : Differentiable ℝ (pfStress E₁ E₂ l U Phi) :=
    (contDiff_pfStress (hU.of_le (by norm_num)) hPhi).differentiable one_ne_zero
  have hFd : Differentiable ℝ F := by
    rw [hFeq]
    exact ((hU'd.const_mul (rho * sdot ^ 2)).sub hσd).add
      (hU''d.const_mul (nu * rho * sdot))
  have hFderiv : ∀ x, deriv F x =
      sdot ^ 2 * rho * deriv^[2] U x -
        (deriv (fun y ↦ pfStress E₁ E₂ l U Phi y) x - nu * rho * sdot * deriv^[3] U x) := by
    intro x
    rw [hFeq]
    have hd := ((((hU'd x).hasDerivAt.const_mul (rho * sdot ^ 2)).sub
      (hσd x).hasDerivAt).add ((hU''d x).hasDerivAt.const_mul (nu * rho * sdot))).deriv
    have hd' : deriv (fun y ↦ rho * sdot ^ 2 * deriv U y - pfStress E₁ E₂ l U Phi y +
        nu * rho * sdot * deriv^[2] U y) x =
      rho * sdot ^ 2 * deriv^[2] U x - deriv (fun y ↦ pfStress E₁ E₂ l U Phi y) x +
        nu * rho * sdot * deriv^[3] U x := hd
    rw [hd']
    ring
  have hmom_iff : ∀ x, IsViscousPFMomentumTW rho nu E₁ E₂ l sdot U Phi x ↔ deriv F x = 0 :=
    fun x ↦ by rw [isViscousPFMomentumTW_def, hFderiv x, sub_eq_zero]
  constructor
  · intro hmom
    refine ⟨F 0, fun x ↦ ?_⟩
    rw [isViscousPFFirstIntegral_def]
    exact is_const_of_deriv_eq_zero hFd (fun y ↦ (hmom_iff y).mp (hmom y)) x 0
  · rintro ⟨C, hfi⟩ x
    have hFconst : F = fun _ ↦ C := funext fun y ↦
      (isViscousPFFirstIntegral_def rho nu E₁ E₂ l sdot C U Phi y).mp (hfi y)
    refine (hmom_iff x).mpr ?_
    rw [hFconst, deriv_const]

/-- Supersonic sonic-crossing singularity resolution: at any sonic crossing
`modulatedModulus E₁ E₂ l (Phi xs) = ρ sdot²`, the viscous first integral reduces to
`ν ρ sdot U''(xs) = C`, and when `ν ≠ 0`, `ρ ≠ 0`, `sdot ≠ 0`, it pins down the finite curvature
`U''(xs) = C / (ν ρ sdot)` even when `C ≠ 0`. -/
theorem viscousPF_secondDeriv_at_sonic {rho nu E₁ E₂ l sdot C xs : ℝ} {U Phi : ℝ → ℝ}
    (hsonic : modulatedModulus E₁ E₂ l (Phi xs) = rho * sdot ^ 2)
    (hfi : IsViscousPFFirstIntegral rho nu E₁ E₂ l sdot C U Phi xs) :
    nu * rho * sdot * deriv^[2] U xs = C ∧
      (nu ≠ 0 → rho ≠ 0 → sdot ≠ 0 → deriv^[2] U xs = C / (nu * rho * sdot)) := by
  rw [isViscousPFFirstIntegral_def, hsonic, sub_self, zero_mul, zero_add] at hfi
  refine ⟨hfi, fun hnu hrho hsdot ↦ ?_⟩
  have hne : nu * rho * sdot ≠ 0 := mul_ne_zero (mul_ne_zero hnu hrho) hsdot
  exact (eq_div_iff hne).mpr (by linarith)

/-- Contrast when `ν = 0`: at any sonic crossing, the integration constant must vanish (`C = 0`). -/
theorem viscousPF_const_eq_zero_of_nu_zero_sonic {rho E₁ E₂ l sdot C xs : ℝ} {U Phi : ℝ → ℝ}
    (hsonic : modulatedModulus E₁ E₂ l (Phi xs) = rho * sdot ^ 2)
    (hfi : IsViscousPFFirstIntegral rho 0 E₁ E₂ l sdot C U Phi xs) : C = 0 := by
  have h := (viscousPF_secondDeriv_at_sonic hsonic hfi).1
  simpa using h.symm

/-! ### Subsection 6.3: Augmented SPFM and DPFM evolution, necessity, and residuals -/

/-- Coupled evolution PDEs for the augmented standard phase-field model (SPFM) at `(x, t)`:
viscous momentum balance `ρ ∂_{tt} u = ∂_x σ + ν ρ ∂_{xxt} u` and phase evolution
`μ ∂_t φ = f + G(∂_x u, φ)`. -/
@[expose] def IsAugmentedSPFMSolution
    (rho nu mu alpha Theta dPsi G₀ ε₁m ε₂m E₁ E₂ l : ℝ)
    (u phi : ℝ → ℝ → ℝ) (x t : ℝ) : Prop :=
  IsViscousPFMomentum rho nu E₁ E₂ l u phi x t ∧
    mu * deriv (fun τ ↦ phi x τ) t =
      spfmDrivingForce alpha Theta dPsi E₁ E₂ l (fun z ↦ u z t) (fun z ↦ phi z t) x +
        augmentedDrivingForce G₀ ε₁m ε₂m l (deriv (fun z ↦ u z t) x) (phi x t)

/-- Definitional formula for `Papers.arxiv_2111_11648.IsAugmentedSPFMSolution`. -/
theorem isAugmentedSPFMSolution_def
    (rho nu mu alpha Theta dPsi G₀ ε₁m ε₂m E₁ E₂ l : ℝ)
    (u phi : ℝ → ℝ → ℝ) (x t : ℝ) :
    IsAugmentedSPFMSolution rho nu mu alpha Theta dPsi G₀ ε₁m ε₂m E₁ E₂ l u phi x t =
      (IsViscousPFMomentum rho nu E₁ E₂ l u phi x t ∧
        mu * deriv (fun τ ↦ phi x τ) t =
          spfmDrivingForce alpha Theta dPsi E₁ E₂ l (fun z ↦ u z t) (fun z ↦ phi z t) x +
            augmentedDrivingForce G₀ ε₁m ε₂m l (deriv (fun z ↦ u z t) x) (phi x t)) := rfl

/-- Coupled evolution PDEs for the augmented dynamic phase-field model (DPFM) at `(x, t)`:
viscous momentum balance `ρ ∂_{tt} u = ∂_x σ + ν ρ ∂_{xxt} u` and phase evolution
`∂_t φ = |∂_x φ| vHat(f, σ, ∂_x u) + G(∂_x u, φ)`. -/
@[expose] def IsAugmentedDPFMSolution
    (rho nu : ℝ) (vHat : ℝ → ℝ → ℝ → ℝ)
    (alpha dPsi G₀ ε₁m ε₂m E₁ E₂ l : ℝ)
    (u phi : ℝ → ℝ → ℝ) (x t : ℝ) : Prop :=
  IsViscousPFMomentum rho nu E₁ E₂ l u phi x t ∧
    deriv (fun τ ↦ phi x τ) t =
      |deriv (fun z ↦ phi z t) x| *
          vHat (dpfmDrivingForce alpha dPsi E₁ E₂ l (fun z ↦ u z t) (fun z ↦ phi z t) x)
            (pfStress E₁ E₂ l (fun z ↦ u z t) (fun z ↦ phi z t) x)
            (deriv (fun z ↦ u z t) x) +
        augmentedDrivingForce G₀ ε₁m ε₂m l (deriv (fun z ↦ u z t) x) (phi x t)

/-- Definitional formula for `Papers.arxiv_2111_11648.IsAugmentedDPFMSolution`. -/
theorem isAugmentedDPFMSolution_def
    (rho nu : ℝ) (vHat : ℝ → ℝ → ℝ → ℝ)
    (alpha dPsi G₀ ε₁m ε₂m E₁ E₂ l : ℝ)
    (u phi : ℝ → ℝ → ℝ) (x t : ℝ) :
    IsAugmentedDPFMSolution rho nu vHat alpha dPsi G₀ ε₁m ε₂m E₁ E₂ l u phi x t =
      (IsViscousPFMomentum rho nu E₁ E₂ l u phi x t ∧
        deriv (fun τ ↦ phi x τ) t =
          |deriv (fun z ↦ phi z t) x| *
              vHat (dpfmDrivingForce alpha dPsi E₁ E₂ l (fun z ↦ u z t) (fun z ↦ phi z t) x)
                (pfStress E₁ E₂ l (fun z ↦ u z t) (fun z ↦ phi z t) x)
                (deriv (fun z ↦ u z t) x) +
            augmentedDrivingForce G₀ ε₁m ε₂m l (deriv (fun z ↦ u z t) x) (phi x t)) := rfl

/-- Specialization of `IsAugmentedDPFMSolution` to linear kinetics `vHat(f, σ, ε) = κ f`. -/
@[expose] def IsAugmentedDPFMLinearSolution
    (rho nu kappa alpha dPsi G₀ ε₁m ε₂m E₁ E₂ l : ℝ)
    (u phi : ℝ → ℝ → ℝ) (x t : ℝ) : Prop :=
  IsAugmentedDPFMSolution rho nu (fun f _ _ ↦ kappa * f)
    alpha dPsi G₀ ε₁m ε₂m E₁ E₂ l u phi x t

/-- Definitional formula for `Papers.arxiv_2111_11648.IsAugmentedDPFMLinearSolution`. -/
theorem isAugmentedDPFMLinearSolution_def
    (rho nu kappa alpha dPsi G₀ ε₁m ε₂m E₁ E₂ l : ℝ)
    (u phi : ℝ → ℝ → ℝ) (x t : ℝ) :
    IsAugmentedDPFMLinearSolution rho nu kappa alpha dPsi G₀ ε₁m ε₂m E₁ E₂ l u phi x t =
      IsAugmentedDPFMSolution rho nu (fun f _ _ ↦ kappa * f)
        alpha dPsi G₀ ε₁m ε₂m E₁ E₂ l u phi x t := rfl

/-- Expanded PDE characterization of `IsAugmentedDPFMLinearSolution`. -/
theorem isAugmentedDPFMLinearSolution_iff
    (rho nu kappa alpha dPsi G₀ ε₁m ε₂m E₁ E₂ l : ℝ)
    (u phi : ℝ → ℝ → ℝ) (x t : ℝ) :
    IsAugmentedDPFMLinearSolution rho nu kappa alpha dPsi G₀ ε₁m ε₂m E₁ E₂ l u phi x t ↔
      IsViscousPFMomentum rho nu E₁ E₂ l u phi x t ∧
        deriv (fun τ ↦ phi x τ) t =
          |deriv (fun z ↦ phi z t) x| *
              (kappa *
                dpfmDrivingForce alpha dPsi E₁ E₂ l (fun z ↦ u z t) (fun z ↦ phi z t) x) +
            augmentedDrivingForce G₀ ε₁m ε₂m l (deriv (fun z ↦ u z t) x) (phi x t) :=
  Iff.rfl

/-- Necessity of viscous stress in SPFM: when `ν = 0` (only `G`, no viscous damping), any `C^2`
traveling wave solving `IsAugmentedSPFMSolution` still satisfies the unregularized traveling-wave
momentum ODE `IsUnregularizedPFMomentumTW`. -/
theorem isAugmentedSPFMSolution_imp_unregularizedMomentumTW_of_nu_zero
    {rho mu alpha Theta dPsi G₀ ε₁m ε₂m E₁ E₂ l sdot : ℝ}
    {U Phi : ℝ → ℝ} (hU : ContDiff ℝ 2 U) {x t : ℝ}
    (hsol : IsAugmentedSPFMSolution rho 0 mu alpha Theta dPsi G₀ ε₁m ε₂m E₁ E₂ l
      (fun y τ ↦ U (y - sdot * τ)) (fun y τ ↦ Phi (y - sdot * τ)) x t) :
    IsUnregularizedPFMomentumTW E₁ E₂ l rho sdot U Phi (x - sdot * t) := by
  rw [isAugmentedSPFMSolution_def, isViscousPFMomentum_def, zero_mul, zero_mul, add_zero] at hsol
  exact (unregularizedPFMomentum_tw_iff hU x t).mp hsol.1

/-- Fixed-`l` impossibility of nontrivial supersonic traveling waves in `IsAugmentedSPFMSolution`
when `ν = 0` (demonstrating that `G` alone cannot sustain supersonic traveling waves). -/
theorem augmentedSPFM_no_nontrivial_supersonic_tw_of_nu_zero
    {rho mu alpha Theta dPsi G₀ ε₁m ε₂m E₁ E₂ l sdot a₀ b₀ : ℝ}
    {U Phi : ℝ → ℝ} (hU : ContDiff ℝ 2 U) (hPhi : ContDiff ℝ 1 Phi)
    (hl : 0 < l) (hE : E₂ < E₁) (hS : StrictMono Phi)
    (ha : Tendsto Phi atBot (𝓝 a₀)) (hb : Tendsto Phi atTop (𝓝 b₀))
    (hbr : (modulatedModulus E₁ E₂ l a₀ < rho * sdot ^ 2 ∧
        rho * sdot ^ 2 < modulatedModulus E₁ E₂ l b₀) ∨
      (modulatedModulus E₁ E₂ l b₀ < rho * sdot ^ 2 ∧
        rho * sdot ^ 2 < modulatedModulus E₁ E₂ l a₀))
    (hsol : ∀ x t, IsAugmentedSPFMSolution rho 0 mu alpha Theta dPsi G₀ ε₁m ε₂m E₁ E₂ l
      (fun y τ ↦ U (y - sdot * τ)) (fun y τ ↦ Phi (y - sdot * τ)) x t) :
    (∀ x y, U x = U y) ∧ (∀ x, deriv U x = 0) :=
  unregularizedPF_no_nontrivial_supersonic_tw hU hPhi hl hE hS ha hb hbr fun x ↦ by
    simpa only [mul_zero, sub_zero] using
      isAugmentedSPFMSolution_imp_unregularizedMomentumTW_of_nu_zero hU (hsol x 0)

/-- Small-scale impossibility of nontrivial supersonic traveling waves in
`IsAugmentedSPFMSolution` when `ν = 0`. -/
theorem augmentedSPFM_no_nontrivial_small_scale_supersonic_tw_of_nu_zero
    {rho mu alpha Theta dPsi G₀ ε₁m ε₂m E₁ E₂ sdot a₀ b₀ : ℝ}
    {Phi : ℝ → ℝ} (hE₂ : 0 ≤ E₂) (hE : E₂ < E₁) (hρ : 0 < rho)
    (hsup : IsSupersonicSpeed E₁ E₂ rho sdot) (hPhi : ContDiff ℝ 1 Phi)
    (hS : StrictMono Phi) (ha : Tendsto Phi atBot (𝓝 a₀)) (ha₀ : a₀ < 1 / 2)
    (hb : Tendsto Phi atTop (𝓝 b₀)) (hb₀ : 1 / 2 < b₀) :
    ∃ l₀ > 0, ∀ l ∈ Ioo 0 l₀, ∀ U : ℝ → ℝ, ContDiff ℝ 2 U →
      (∀ x t, IsAugmentedSPFMSolution rho 0 mu alpha Theta dPsi G₀ ε₁m ε₂m E₁ E₂ l
        (fun y τ ↦ U (y - sdot * τ)) (fun y τ ↦ Phi (y - sdot * τ)) x t) →
      (∀ x y, U x = U y) ∧ (∀ x, deriv U x = 0) := by
  obtain ⟨l₀, hl₀, hno⟩ := unregularizedPF_no_nontrivial_small_scale_supersonic_tw
    hE₂ hE hρ hsup hPhi hS ha ha₀ hb hb₀
  exact ⟨l₀, hl₀, fun l hl U hU hsol ↦ hno l hl U hU fun x ↦ by
    simpa only [mul_zero, sub_zero] using
      isAugmentedSPFMSolution_imp_unregularizedMomentumTW_of_nu_zero hU (hsol x 0)⟩

/-- Necessity of viscous stress in DPFM: when `ν = 0` (only `G`, no viscous damping), any `C^2`
traveling wave solving `IsAugmentedDPFMSolution` still satisfies the unregularized traveling-wave
momentum ODE `IsUnregularizedPFMomentumTW`. -/
theorem isAugmentedDPFMSolution_imp_unregularizedMomentumTW_of_nu_zero
    {rho : ℝ} {vHat : ℝ → ℝ → ℝ → ℝ} {alpha dPsi G₀ ε₁m ε₂m E₁ E₂ l sdot : ℝ}
    {U Phi : ℝ → ℝ} (hU : ContDiff ℝ 2 U) {x t : ℝ}
    (hsol : IsAugmentedDPFMSolution rho 0 vHat alpha dPsi G₀ ε₁m ε₂m E₁ E₂ l
      (fun y τ ↦ U (y - sdot * τ)) (fun y τ ↦ Phi (y - sdot * τ)) x t) :
    IsUnregularizedPFMomentumTW E₁ E₂ l rho sdot U Phi (x - sdot * t) := by
  rw [isAugmentedDPFMSolution_def, isViscousPFMomentum_def, zero_mul, zero_mul, add_zero] at hsol
  exact (unregularizedPFMomentum_tw_iff hU x t).mp hsol.1

/-- Fixed-`l` impossibility of nontrivial supersonic traveling waves in `IsAugmentedDPFMSolution`
when `ν = 0` (demonstrating that `G` alone cannot sustain supersonic traveling waves). -/
theorem augmentedDPFM_no_nontrivial_supersonic_tw_of_nu_zero
    {rho : ℝ} {vHat : ℝ → ℝ → ℝ → ℝ} {alpha dPsi G₀ ε₁m ε₂m E₁ E₂ l sdot a₀ b₀ : ℝ}
    {U Phi : ℝ → ℝ} (hU : ContDiff ℝ 2 U) (hPhi : ContDiff ℝ 1 Phi)
    (hl : 0 < l) (hE : E₂ < E₁) (hS : StrictMono Phi)
    (ha : Tendsto Phi atBot (𝓝 a₀)) (hb : Tendsto Phi atTop (𝓝 b₀))
    (hbr : (modulatedModulus E₁ E₂ l a₀ < rho * sdot ^ 2 ∧
        rho * sdot ^ 2 < modulatedModulus E₁ E₂ l b₀) ∨
      (modulatedModulus E₁ E₂ l b₀ < rho * sdot ^ 2 ∧
        rho * sdot ^ 2 < modulatedModulus E₁ E₂ l a₀))
    (hsol : ∀ x t, IsAugmentedDPFMSolution rho 0 vHat alpha dPsi G₀ ε₁m ε₂m E₁ E₂ l
      (fun y τ ↦ U (y - sdot * τ)) (fun y τ ↦ Phi (y - sdot * τ)) x t) :
    (∀ x y, U x = U y) ∧ (∀ x, deriv U x = 0) :=
  unregularizedPF_no_nontrivial_supersonic_tw hU hPhi hl hE hS ha hb hbr fun x ↦ by
    simpa only [mul_zero, sub_zero] using
      isAugmentedDPFMSolution_imp_unregularizedMomentumTW_of_nu_zero hU (hsol x 0)

/-- Small-scale impossibility of nontrivial supersonic traveling waves in
`IsAugmentedDPFMSolution` when `ν = 0`. -/
theorem augmentedDPFM_no_nontrivial_small_scale_supersonic_tw_of_nu_zero
    {rho : ℝ} {vHat : ℝ → ℝ → ℝ → ℝ} {alpha dPsi G₀ ε₁m ε₂m E₁ E₂ sdot a₀ b₀ : ℝ}
    {Phi : ℝ → ℝ} (hE₂ : 0 ≤ E₂) (hE : E₂ < E₁) (hρ : 0 < rho)
    (hsup : IsSupersonicSpeed E₁ E₂ rho sdot) (hPhi : ContDiff ℝ 1 Phi)
    (hS : StrictMono Phi) (ha : Tendsto Phi atBot (𝓝 a₀)) (ha₀ : a₀ < 1 / 2)
    (hb : Tendsto Phi atTop (𝓝 b₀)) (hb₀ : 1 / 2 < b₀) :
    ∃ l₀ > 0, ∀ l ∈ Ioo 0 l₀, ∀ U : ℝ → ℝ, ContDiff ℝ 2 U →
      (∀ x t, IsAugmentedDPFMSolution rho 0 vHat alpha dPsi G₀ ε₁m ε₂m E₁ E₂ l
        (fun y τ ↦ U (y - sdot * τ)) (fun y τ ↦ Phi (y - sdot * τ)) x t) →
      (∀ x y, U x = U y) ∧ (∀ x, deriv U x = 0) := by
  obtain ⟨l₀, hl₀, hno⟩ := unregularizedPF_no_nontrivial_small_scale_supersonic_tw
    hE₂ hE hρ hsup hPhi hS ha ha₀ hb hb₀
  exact ⟨l₀, hl₀, fun l hl U hU hsol ↦ hno l hl U hU fun x ↦ by
    simpa only [mul_zero, sub_zero] using
      isAugmentedDPFMSolution_imp_unregularizedMomentumTW_of_nu_zero hU (hsol x 0)⟩

/-- Necessity of `G` in DPFM: when `G₀ = 0` (only viscous stress, no `G`), any spatially constant
phase slice `φ(·, t) ≡ φ₀` has `∂_t φ = 0`, preventing nucleation from a pure phase. -/
theorem augmentedDPFM_deriv_phi_eq_zero_of_const_phi_G₀_zero
    {rho nu : ℝ} {vHat : ℝ → ℝ → ℝ → ℝ} {alpha dPsi ε₁m ε₂m E₁ E₂ l phi₀ : ℝ}
    {u phi : ℝ → ℝ → ℝ} {x t : ℝ}
    (hconst : ∀ y, phi y t = phi₀)
    (hsol : IsAugmentedDPFMSolution rho nu vHat alpha dPsi 0 ε₁m ε₂m E₁ E₂ l u phi x t) :
    deriv (fun τ ↦ phi x τ) t = 0 := by
  rw [isAugmentedDPFMSolution_def] at hsol
  have hfun : (fun z ↦ phi z t) = fun _ ↦ phi₀ := funext hconst
  have hdx : deriv (fun z ↦ phi z t) x = 0 := by rw [hfun, deriv_const]
  rw [hsol.2, hdx, abs_zero, zero_mul, augmentedDrivingForce_zero_left, add_zero]

/-- Specialization of `augmentedDPFM_deriv_phi_eq_zero_of_const_phi_G₀_zero` to
`IsAugmentedDPFMLinearSolution`. -/
theorem augmentedDPFMLinear_deriv_phi_eq_zero_of_const_phi_G₀_zero
    {rho nu kappa alpha dPsi ε₁m ε₂m E₁ E₂ l phi₀ : ℝ}
    {u phi : ℝ → ℝ → ℝ} {x t : ℝ}
    (hconst : ∀ y, phi y t = phi₀)
    (hsol : IsAugmentedDPFMLinearSolution rho nu kappa alpha dPsi 0 ε₁m ε₂m E₁ E₂ l u phi x t) :
    deriv (fun τ ↦ phi x τ) t = 0 :=
  augmentedDPFM_deriv_phi_eq_zero_of_const_phi_G₀_zero hconst hsol

private lemma spfmDrivingForce_tw {alpha Theta dPsi E₁ E₂ l sdot : ℝ}
    {U Phi : ℝ → ℝ} (x t : ℝ) :
    spfmDrivingForce alpha Theta dPsi E₁ E₂ l
        (fun z ↦ U (z - sdot * t)) (fun z ↦ Phi (z - sdot * t)) x =
      spfmDrivingForce alpha Theta dPsi E₁ E₂ l U Phi (x - sdot * t) := by
  have hd1 : (fun z ↦ deriv (fun y ↦ Phi (y - sdot * t)) z) =
      fun z ↦ deriv Phi (z - sdot * t) :=
    funext fun z ↦ deriv_comp_sub_const Phi (sdot * t) z
  have hd2 : deriv^[2] (fun y ↦ Phi (y - sdot * t)) x = deriv^[2] Phi (x - sdot * t) := by
    change deriv (fun z ↦ deriv (fun y ↦ Phi (y - sdot * t)) z) x = deriv (deriv Phi) (x - sdot * t)
    rw [hd1, deriv_comp_sub_const (deriv Phi) (sdot * t) x]
  rw [spfmDrivingForce_eq, spfmDrivingForce_eq, hd2, deriv_comp_sub_const U (sdot * t) x]

private lemma dpfmDrivingForce_tw {alpha dPsi E₁ E₂ l sdot : ℝ}
    {U Phi : ℝ → ℝ} (x t : ℝ) :
    dpfmDrivingForce alpha dPsi E₁ E₂ l
        (fun z ↦ U (z - sdot * t)) (fun z ↦ Phi (z - sdot * t)) x =
      dpfmDrivingForce alpha dPsi E₁ E₂ l U Phi (x - sdot * t) := by
  have hd1 : (fun z ↦ deriv (fun y ↦ Phi (y - sdot * t)) z) =
      fun z ↦ deriv Phi (z - sdot * t) :=
    funext fun z ↦ deriv_comp_sub_const Phi (sdot * t) z
  have hd2 : deriv^[2] (fun y ↦ Phi (y - sdot * t)) x = deriv^[2] Phi (x - sdot * t) := by
    change deriv (fun z ↦ deriv (fun y ↦ Phi (y - sdot * t)) z) x = deriv (deriv Phi) (x - sdot * t)
    rw [hd1, deriv_comp_sub_const (deriv Phi) (sdot * t) x]
  rw [dpfmDrivingForce_eq, dpfmDrivingForce_eq, hd2, deriv_comp_sub_const U (sdot * t) x]

/-- Coupled traveling-wave ODE system for the augmented standard phase-field model in moving
coordinate `x̃ = x - sdot * t`. -/
@[expose] def IsAugmentedSPFMTW
    (rho nu mu alpha Theta dPsi G₀ ε₁m ε₂m E₁ E₂ l sdot : ℝ)
    (U Phi : ℝ → ℝ) (x : ℝ) : Prop :=
  IsViscousPFMomentumTW rho nu E₁ E₂ l sdot U Phi x ∧
    -mu * sdot * deriv Phi x =
      spfmDrivingForce alpha Theta dPsi E₁ E₂ l U Phi x +
        augmentedDrivingForce G₀ ε₁m ε₂m l (deriv U x) (Phi x)

/-- Definitional formula for `Papers.arxiv_2111_11648.IsAugmentedSPFMTW`. -/
theorem isAugmentedSPFMTW_def
    (rho nu mu alpha Theta dPsi G₀ ε₁m ε₂m E₁ E₂ l sdot : ℝ)
    (U Phi : ℝ → ℝ) (x : ℝ) :
    IsAugmentedSPFMTW rho nu mu alpha Theta dPsi G₀ ε₁m ε₂m E₁ E₂ l sdot U Phi x =
      (IsViscousPFMomentumTW rho nu E₁ E₂ l sdot U Phi x ∧
        -mu * sdot * deriv Phi x =
          spfmDrivingForce alpha Theta dPsi E₁ E₂ l U Phi x +
            augmentedDrivingForce G₀ ε₁m ε₂m l (deriv U x) (Phi x)) := rfl

/-- PDE-to-traveling-wave equivalence for `IsAugmentedSPFMSolution`: for `U ∈ C^3(ℝ)` and
`Phi ∈ C^1(ℝ)`, `u(x, t) = U(x - sdot * t)`, `φ(x, t) = Φ(x - sdot * t)` solves the augmented
SPFM PDEs at `(x, t)` if and only if `IsAugmentedSPFMTW` holds at `x - sdot * t`. -/
theorem augmentedSPFM_tw_iff
    {rho nu mu alpha Theta dPsi G₀ ε₁m ε₂m E₁ E₂ l sdot : ℝ}
    {U Phi : ℝ → ℝ} (hU : ContDiff ℝ 3 U) (hPhi : ContDiff ℝ 1 Phi) (x t : ℝ) :
    IsAugmentedSPFMSolution rho nu mu alpha Theta dPsi G₀ ε₁m ε₂m E₁ E₂ l
        (fun y τ ↦ U (y - sdot * τ)) (fun y τ ↦ Phi (y - sdot * τ)) x t ↔
      IsAugmentedSPFMTW rho nu mu alpha Theta dPsi G₀ ε₁m ε₂m E₁ E₂ l sdot
        U Phi (x - sdot * t) := by
  have hPhi0 : Differentiable ℝ Phi := hPhi.differentiable one_ne_zero
  rw [isAugmentedSPFMSolution_def, isAugmentedSPFMTW_def, viscousPFMomentum_tw_iff hU x t,
    deriv_sub_mul_time_local hPhi0 x sdot t, spfmDrivingForce_tw x t,
    deriv_comp_sub_const U (sdot * t) x]
  have hmul : mu * (-sdot * deriv Phi (x - sdot * t)) =
      -mu * sdot * deriv Phi (x - sdot * t) := by
    ring
  rw [hmul]

/-- Coupled traveling-wave ODE system for the augmented dynamic phase-field model with linear
kinetics `vHat(f, σ, ε) = κ f` in moving coordinate `x̃ = x - sdot * t`. -/
@[expose] def IsAugmentedDPFMLinearTW
    (rho nu kappa alpha dPsi G₀ ε₁m ε₂m E₁ E₂ l sdot : ℝ)
    (U Phi : ℝ → ℝ) (x : ℝ) : Prop :=
  IsViscousPFMomentumTW rho nu E₁ E₂ l sdot U Phi x ∧
    -sdot * deriv Phi x =
      |deriv Phi x| * (kappa * dpfmDrivingForce alpha dPsi E₁ E₂ l U Phi x) +
        augmentedDrivingForce G₀ ε₁m ε₂m l (deriv U x) (Phi x)

/-- Definitional formula for `Papers.arxiv_2111_11648.IsAugmentedDPFMLinearTW`. -/
theorem isAugmentedDPFMLinearTW_def
    (rho nu kappa alpha dPsi G₀ ε₁m ε₂m E₁ E₂ l sdot : ℝ)
    (U Phi : ℝ → ℝ) (x : ℝ) :
    IsAugmentedDPFMLinearTW rho nu kappa alpha dPsi G₀ ε₁m ε₂m E₁ E₂ l sdot U Phi x =
      (IsViscousPFMomentumTW rho nu E₁ E₂ l sdot U Phi x ∧
        -sdot * deriv Phi x =
          |deriv Phi x| * (kappa * dpfmDrivingForce alpha dPsi E₁ E₂ l U Phi x) +
            augmentedDrivingForce G₀ ε₁m ε₂m l (deriv U x) (Phi x)) := rfl

/-- PDE-to-traveling-wave equivalence for `IsAugmentedDPFMLinearSolution`: for `U ∈ C^3(ℝ)` and
`Phi ∈ C^1(ℝ)`, `u(x, t) = U(x - sdot * t)`, `φ(x, t) = Φ(x - sdot * t)` solves the linear
augmented DPFM PDEs at `(x, t)` if and only if `IsAugmentedDPFMLinearTW` holds at `x - sdot * t`. -/
theorem augmentedDPFMLinear_tw_iff
    {rho nu kappa alpha dPsi G₀ ε₁m ε₂m E₁ E₂ l sdot : ℝ}
    {U Phi : ℝ → ℝ} (hU : ContDiff ℝ 3 U) (hPhi : ContDiff ℝ 1 Phi) (x t : ℝ) :
    IsAugmentedDPFMLinearSolution rho nu kappa alpha dPsi G₀ ε₁m ε₂m E₁ E₂ l
        (fun y τ ↦ U (y - sdot * τ)) (fun y τ ↦ Phi (y - sdot * τ)) x t ↔
      IsAugmentedDPFMLinearTW rho nu kappa alpha dPsi G₀ ε₁m ε₂m E₁ E₂ l sdot
        U Phi (x - sdot * t) := by
  have hPhi0 : Differentiable ℝ Phi := hPhi.differentiable one_ne_zero
  rw [isAugmentedDPFMLinearSolution_iff, isAugmentedDPFMLinearTW_def,
    viscousPFMomentum_tw_iff hU x t, deriv_sub_mul_time_local hPhi0 x sdot t,
    deriv_comp_sub_const Phi (sdot * t) x, dpfmDrivingForce_tw x t,
    deriv_comp_sub_const U (sdot * t) x]

/-- Pointwise traveling-wave viscous momentum residual. -/
@[expose] def augmentedSPFMMomentumResidual
    (rho nu E₁ E₂ l sdot : ℝ) (U Phi : ℝ → ℝ) (x : ℝ) : ℝ :=
  sdot ^ 2 * rho * deriv^[2] U x -
    (deriv (fun y ↦ pfStress E₁ E₂ l U Phi y) x - nu * rho * sdot * deriv^[3] U x)

/-- Definitional formula for `Papers.arxiv_2111_11648.augmentedSPFMMomentumResidual`. -/
theorem augmentedSPFMMomentumResidual_def
    (rho nu E₁ E₂ l sdot : ℝ) (U Phi : ℝ → ℝ) (x : ℝ) :
    augmentedSPFMMomentumResidual rho nu E₁ E₂ l sdot U Phi x =
      sdot ^ 2 * rho * deriv^[2] U x -
        (deriv (fun y ↦ pfStress E₁ E₂ l U Phi y) x - nu * rho * sdot * deriv^[3] U x) := rfl

/-- Pointwise traveling-wave augmented SPFM phase-evolution residual. -/
@[expose] def augmentedSPFMPhaseResidual
    (mu alpha Theta dPsi G₀ ε₁m ε₂m E₁ E₂ l sdot : ℝ)
    (U Phi : ℝ → ℝ) (x : ℝ) : ℝ :=
  -mu * sdot * deriv Phi x -
    (spfmDrivingForce alpha Theta dPsi E₁ E₂ l U Phi x +
      augmentedDrivingForce G₀ ε₁m ε₂m l (deriv U x) (Phi x))

/-- Definitional formula for `Papers.arxiv_2111_11648.augmentedSPFMPhaseResidual`. -/
theorem augmentedSPFMPhaseResidual_def
    (mu alpha Theta dPsi G₀ ε₁m ε₂m E₁ E₂ l sdot : ℝ)
    (U Phi : ℝ → ℝ) (x : ℝ) :
    augmentedSPFMPhaseResidual mu alpha Theta dPsi G₀ ε₁m ε₂m E₁ E₂ l sdot U Phi x =
      -mu * sdot * deriv Phi x -
        (spfmDrivingForce alpha Theta dPsi E₁ E₂ l U Phi x +
          augmentedDrivingForce G₀ ε₁m ε₂m l (deriv U x) (Phi x)) := rfl

/-- Coupled squared $L^2$ traveling-wave residual functional for the augmented SPFM system over
`[a, b]`: `∫_a^b (R_mom(x)² + R_phase(x)²) dx`. -/
@[expose] def augmentedSPFMResidual
    (rho nu mu alpha Theta dPsi G₀ ε₁m ε₂m E₁ E₂ l sdot : ℝ)
    (U Phi : ℝ → ℝ) (a b : ℝ) : ℝ :=
  ∫ x in a..b,
    (augmentedSPFMMomentumResidual rho nu E₁ E₂ l sdot U Phi x) ^ 2 +
      (augmentedSPFMPhaseResidual mu alpha Theta dPsi G₀ ε₁m ε₂m E₁ E₂ l sdot U Phi x) ^ 2

/-- Definitional formula for `Papers.arxiv_2111_11648.augmentedSPFMResidual`. -/
theorem augmentedSPFMResidual_def
    (rho nu mu alpha Theta dPsi G₀ ε₁m ε₂m E₁ E₂ l sdot : ℝ)
    (U Phi : ℝ → ℝ) (a b : ℝ) :
    augmentedSPFMResidual rho nu mu alpha Theta dPsi G₀ ε₁m ε₂m E₁ E₂ l sdot U Phi a b =
      ∫ x in a..b,
        (augmentedSPFMMomentumResidual rho nu E₁ E₂ l sdot U Phi x) ^ 2 +
          (augmentedSPFMPhaseResidual mu alpha Theta dPsi G₀ ε₁m ε₂m E₁ E₂ l sdot U Phi x) ^ 2 :=
  rfl

/-- Pointwise traveling-wave augmented linear DPFM phase-evolution residual. -/
@[expose] def augmentedDPFMPhaseResidual
    (kappa alpha dPsi G₀ ε₁m ε₂m E₁ E₂ l sdot : ℝ)
    (U Phi : ℝ → ℝ) (x : ℝ) : ℝ :=
  -sdot * deriv Phi x -
    (|deriv Phi x| * (kappa * dpfmDrivingForce alpha dPsi E₁ E₂ l U Phi x) +
      augmentedDrivingForce G₀ ε₁m ε₂m l (deriv U x) (Phi x))

/-- Definitional formula for `Papers.arxiv_2111_11648.augmentedDPFMPhaseResidual`. -/
theorem augmentedDPFMPhaseResidual_def
    (kappa alpha dPsi G₀ ε₁m ε₂m E₁ E₂ l sdot : ℝ)
    (U Phi : ℝ → ℝ) (x : ℝ) :
    augmentedDPFMPhaseResidual kappa alpha dPsi G₀ ε₁m ε₂m E₁ E₂ l sdot U Phi x =
      -sdot * deriv Phi x -
        (|deriv Phi x| * (kappa * dpfmDrivingForce alpha dPsi E₁ E₂ l U Phi x) +
          augmentedDrivingForce G₀ ε₁m ε₂m l (deriv U x) (Phi x)) := rfl

/-- Coupled squared $L^2$ traveling-wave residual functional for the augmented linear DPFM system
over `[a, b]`: `∫_a^b (R_mom(x)² + R_phase(x)²) dx`. -/
@[expose] def augmentedDPFMResidual
    (rho nu kappa alpha dPsi G₀ ε₁m ε₂m E₁ E₂ l sdot : ℝ)
    (U Phi : ℝ → ℝ) (a b : ℝ) : ℝ :=
  ∫ x in a..b,
    (augmentedSPFMMomentumResidual rho nu E₁ E₂ l sdot U Phi x) ^ 2 +
      (augmentedDPFMPhaseResidual kappa alpha dPsi G₀ ε₁m ε₂m E₁ E₂ l sdot U Phi x) ^ 2

/-- Definitional formula for `Papers.arxiv_2111_11648.augmentedDPFMResidual`. -/
theorem augmentedDPFMResidual_def
    (rho nu kappa alpha dPsi G₀ ε₁m ε₂m E₁ E₂ l sdot : ℝ)
    (U Phi : ℝ → ℝ) (a b : ℝ) :
    augmentedDPFMResidual rho nu kappa alpha dPsi G₀ ε₁m ε₂m E₁ E₂ l sdot U Phi a b =
      ∫ x in a..b,
        (augmentedSPFMMomentumResidual rho nu E₁ E₂ l sdot U Phi x) ^ 2 +
          (augmentedDPFMPhaseResidual kappa alpha dPsi G₀ ε₁m ε₂m E₁ E₂ l sdot U Phi x) ^ 2 :=
  rfl

private lemma continuous_augmentedSPFMMomentumResidual
    (rho nu E₁ E₂ l sdot : ℝ) {U Phi : ℝ → ℝ}
    (hU : ContDiff ℝ 3 U) (hPhi : ContDiff ℝ 2 Phi) :
    Continuous (augmentedSPFMMomentumResidual rho nu E₁ E₂ l sdot U Phi) := by
  have hU1 : ContDiff ℝ 2 (deriv U) := hU.deriv' (n := 2)
  have hU2 : Continuous (deriv^[2] U) := (hU1.of_le one_le_two).continuous_deriv_one
  have hU3 : Continuous (deriv^[3] U) := (hU1.deriv' (n := 1)).continuous_deriv_one
  have hσ1 : ContDiff ℝ 1 (pfStress E₁ E₂ l U Phi) :=
    contDiff_pfStress (hU.of_le (by norm_num)) (hPhi.of_le one_le_two)
  have hσ' : Continuous (deriv (fun y ↦ pfStress E₁ E₂ l U Phi y)) := hσ1.continuous_deriv_one
  have heq : augmentedSPFMMomentumResidual rho nu E₁ E₂ l sdot U Phi = fun x ↦
      sdot ^ 2 * rho * deriv^[2] U x -
        (deriv (fun y ↦ pfStress E₁ E₂ l U Phi y) x - nu * rho * sdot * deriv^[3] U x) :=
    funext (augmentedSPFMMomentumResidual_def rho nu E₁ E₂ l sdot U Phi)
  rw [heq]
  exact (continuous_const.mul hU2).sub (hσ'.sub (continuous_const.mul hU3))

private lemma continuous_augmentedDrivingForce_comp
    (G₀ ε₁m ε₂m l : ℝ) {U Phi : ℝ → ℝ}
    (hU1 : Continuous (deriv U)) (hPhi0 : Continuous Phi) :
    Continuous (fun x ↦ augmentedDrivingForce G₀ ε₁m ε₂m l (deriv U x) (Phi x)) := by
  have heq : (fun x ↦ augmentedDrivingForce G₀ ε₁m ε₂m l (deriv U x) (Phi x)) = fun x ↦
      G₀ * (regHeaviside l (deriv U x - midTransitionStrain ε₁m ε₂m) -
        regHeaviside l (Phi x - 1 / 2)) :=
    funext fun x ↦ augmentedDrivingForce_eq_sub G₀ ε₁m ε₂m l (deriv U x) (Phi x)
  rw [heq]
  have hH : Continuous (regHeaviside l) := (contDiff_regHeaviside l (n := 0)).continuous
  exact continuous_const.mul
    ((hH.comp (hU1.sub continuous_const)).sub (hH.comp (hPhi0.sub continuous_const)))

private lemma continuous_augmentedSPFMPhaseResidual
    (mu alpha Theta dPsi G₀ ε₁m ε₂m E₁ E₂ l sdot : ℝ) {U Phi : ℝ → ℝ}
    (hU : ContDiff ℝ 3 U) (hPhi : ContDiff ℝ 2 Phi) :
    Continuous (augmentedSPFMPhaseResidual mu alpha Theta dPsi G₀ ε₁m ε₂m E₁ E₂ l sdot U Phi) := by
  have hU1 : Continuous (deriv U) := (hU.of_le (by norm_num)).continuous_deriv_one
  have hPhi0 : Continuous Phi := hPhi.continuous
  have hPhi1 : Continuous (deriv Phi) := (hPhi.of_le one_le_two).continuous_deriv_one
  have hPhi2 : Continuous (deriv^[2] Phi) := (hPhi.deriv' (n := 1)).continuous_deriv_one
  have hH' : Continuous (deriv (regHeaviside l)) :=
    (contDiff_regHeaviside l (n := 1)).continuous_deriv_one
  have hf : Continuous (spfmDrivingForce alpha Theta dPsi E₁ E₂ l U Phi) := by
    have hfeq : spfmDrivingForce alpha Theta dPsi E₁ E₂ l U Phi = fun x ↦
        alpha * deriv^[2] Phi x -
          (Theta * (2 * Phi x * (1 - Phi x) * (1 - 2 * Phi x)) + dPsi +
            (1 / 2 : ℝ) * (E₂ - E₁) * deriv (regHeaviside l) (Phi x - 1 / 2) *
              (deriv U x) ^ 2) :=
      funext (spfmDrivingForce_eq alpha Theta dPsi E₁ E₂ l U Phi)
    rw [hfeq]
    have hwell : Continuous (fun x ↦
        Theta * (2 * Phi x * (1 - Phi x) * (1 - 2 * Phi x)) + dPsi) :=
      (continuous_const.mul
        ((((continuous_const.mul hPhi0).mul (continuous_const.sub hPhi0)).mul
          (continuous_const.sub (continuous_const.mul hPhi0))))).add continuous_const
    have hmod : Continuous (fun x ↦
        (1 / 2 : ℝ) * (E₂ - E₁) * deriv (regHeaviside l) (Phi x - 1 / 2) * (deriv U x) ^ 2) :=
      (continuous_const.mul (hH'.comp (hPhi0.sub continuous_const))).mul (hU1.pow 2)
    exact (continuous_const.mul hPhi2).sub (hwell.add hmod)
  have hG := continuous_augmentedDrivingForce_comp G₀ ε₁m ε₂m l hU1 hPhi0
  have heq : augmentedSPFMPhaseResidual mu alpha Theta dPsi G₀ ε₁m ε₂m E₁ E₂ l sdot U Phi = fun x ↦
      -mu * sdot * deriv Phi x -
        (spfmDrivingForce alpha Theta dPsi E₁ E₂ l U Phi x +
          augmentedDrivingForce G₀ ε₁m ε₂m l (deriv U x) (Phi x)) :=
    funext (augmentedSPFMPhaseResidual_def mu alpha Theta dPsi G₀ ε₁m ε₂m E₁ E₂ l sdot U Phi)
  rw [heq]
  exact (continuous_const.mul hPhi1).sub (hf.add hG)

private lemma continuous_augmentedDPFMPhaseResidual
    (kappa alpha dPsi G₀ ε₁m ε₂m E₁ E₂ l sdot : ℝ) {U Phi : ℝ → ℝ}
    (hU : ContDiff ℝ 3 U) (hPhi : ContDiff ℝ 2 Phi) :
    Continuous (augmentedDPFMPhaseResidual kappa alpha dPsi G₀ ε₁m ε₂m E₁ E₂ l sdot U Phi) := by
  have hU1 : Continuous (deriv U) := (hU.of_le (by norm_num)).continuous_deriv_one
  have hPhi0 : Continuous Phi := hPhi.continuous
  have hPhi1 : Continuous (deriv Phi) := (hPhi.of_le one_le_two).continuous_deriv_one
  have hPhi2 : Continuous (deriv^[2] Phi) := (hPhi.deriv' (n := 1)).continuous_deriv_one
  have hH' : Continuous (deriv (regHeaviside l)) :=
    (contDiff_regHeaviside l (n := 1)).continuous_deriv_one
  have hf : Continuous (dpfmDrivingForce alpha dPsi E₁ E₂ l U Phi) := by
    have hfeq : dpfmDrivingForce alpha dPsi E₁ E₂ l U Phi = fun x ↦
        alpha * deriv^[2] Phi x -
          ((1 / 2 : ℝ) * (E₂ - E₁) * (deriv U x) ^ 2 + dPsi) *
            deriv (regHeaviside l) (Phi x - 1 / 2) :=
      funext (dpfmDrivingForce_eq alpha dPsi E₁ E₂ l U Phi)
    rw [hfeq]
    exact (continuous_const.mul hPhi2).sub
      (((continuous_const.mul (hU1.pow 2)).add continuous_const).mul
        (hH'.comp (hPhi0.sub continuous_const)))
  have hG := continuous_augmentedDrivingForce_comp G₀ ε₁m ε₂m l hU1 hPhi0
  have heq : augmentedDPFMPhaseResidual kappa alpha dPsi G₀ ε₁m ε₂m E₁ E₂ l sdot U Phi = fun x ↦
      -sdot * deriv Phi x -
        (|deriv Phi x| * (kappa * dpfmDrivingForce alpha dPsi E₁ E₂ l U Phi x) +
          augmentedDrivingForce G₀ ε₁m ε₂m l (deriv U x) (Phi x)) :=
    funext (augmentedDPFMPhaseResidual_def kappa alpha dPsi G₀ ε₁m ε₂m E₁ E₂ l sdot U Phi)
  rw [heq]
  exact (continuous_const.mul hPhi1).sub ((hPhi1.abs.mul (continuous_const.mul hf)).add hG)

private lemma eq_zero_on_Icc_of_intervalIntegral_eq_zero {g : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hg : Continuous g) (hnn : ∀ x, 0 ≤ g x)
    (hint : ∫ x in a..b, g x = 0) :
    ∀ x ∈ Icc a b, g x = 0 := by
  have hae : ∀ᵐ x ∂volume.restrict (Ioc a b), g x = 0 := by
    have h1 := (intervalIntegral.integral_eq_zero_iff_of_nonneg_ae
      (Eventually.of_forall hnn) (hg.intervalIntegrable a b)).mp hint
    rwa [Ioc_eq_empty (not_lt.mpr hab.le), union_empty] at h1
  have hnull : volume ({x | g x ≠ 0} ∩ Ioc a b) = 0 := by
    rw [ae_restrict_iff' measurableSet_Ioc, ae_iff] at hae
    have hset : {x | ¬(x ∈ Ioc a b → g x = 0)} = {x | g x ≠ 0} ∩ Ioc a b := by
      ext x
      simp [and_assoc, and_comm]
    rwa [← hset]
  intro x hx
  by_contra hne
  have hpos : 0 < g x := lt_of_le_of_ne (hnn x) (Ne.symm hne)
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hg.continuousAt (g x) hpos
  let c : ℝ := max a (x - δ / 2)
  let d : ℝ := min b (x + δ / 2)
  have hcd : c < d := by
    dsimp only [c, d]
    refine max_lt (lt_min hab (by linarith [hx.1])) (lt_min (by linarith [hx.2]) (by linarith))
  have hsub : Ioo c d ⊆ {y | g y ≠ 0} ∩ Ioc a b := by
    intro y hy
    have hyc : c < y := hy.1
    have hyd : y < d := hy.2
    have hya : a < y := (le_max_left a (x - δ / 2)).trans_lt hyc
    have hyb : y ≤ b := (hyd.trans_le (min_le_left b (x + δ / 2))).le
    have hy_low : x - δ < y := by
      have : x - δ < x - δ / 2 := by linarith
      exact this.trans ((le_max_right a (x - δ / 2)).trans_lt hyc)
    have hy_high : y < x + δ := by
      have : x + δ / 2 < x + δ := by linarith
      exact (hyd.trans_le (min_le_right b (x + δ / 2))).trans this
    have hdist : dist y x < δ := by
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith, by linarith⟩
    have hgy : 0 < g y := by
      have habs := hball hdist
      rw [Real.dist_eq, abs_lt] at habs
      linarith [habs.1]
    exact ⟨hgy.ne', hya, hyb⟩
  have hzero : volume (Ioo c d) = 0 := measure_mono_null hsub hnull
  rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at hzero
  linarith

/-- The coupled augmented SPFM squared residual over `[a, b]` is nonnegative whenever `a ≤ b`. -/
theorem augmentedSPFMResidual_nonneg
    (rho nu mu alpha Theta dPsi G₀ ε₁m ε₂m E₁ E₂ l sdot : ℝ)
    (U Phi : ℝ → ℝ) {a b : ℝ} (hab : a ≤ b) :
    0 ≤ augmentedSPFMResidual rho nu mu alpha Theta dPsi G₀ ε₁m ε₂m E₁ E₂ l sdot U Phi a b := by
  rw [augmentedSPFMResidual_def]
  exact intervalIntegral.integral_nonneg hab fun x _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)

/-- For `a < b`, `U ∈ C^3(ℝ)`, and `Phi ∈ C^2(ℝ)`, the coupled augmented SPFM squared residual over
`[a, b]` vanishes if and only if `(U, Phi)` satisfies `IsAugmentedSPFMTW` everywhere on `[a, b]`. -/
theorem augmentedSPFMResidual_eq_zero_iff
    {rho nu mu alpha Theta dPsi G₀ ε₁m ε₂m E₁ E₂ l sdot a b : ℝ}
    {U Phi : ℝ → ℝ} (hab : a < b) (hU : ContDiff ℝ 3 U) (hPhi : ContDiff ℝ 2 Phi) :
    augmentedSPFMResidual rho nu mu alpha Theta dPsi G₀ ε₁m ε₂m E₁ E₂ l sdot U Phi a b = 0 ↔
      ∀ x ∈ Icc a b,
        IsAugmentedSPFMTW rho nu mu alpha Theta dPsi G₀ ε₁m ε₂m E₁ E₂ l sdot U Phi x := by
  have hcont : Continuous fun x ↦
      (augmentedSPFMMomentumResidual rho nu E₁ E₂ l sdot U Phi x) ^ 2 +
        (augmentedSPFMPhaseResidual mu alpha Theta dPsi G₀ ε₁m ε₂m E₁ E₂ l sdot U Phi x) ^ 2 :=
    ((continuous_augmentedSPFMMomentumResidual rho nu E₁ E₂ l sdot hU hPhi).pow 2).add
      ((continuous_augmentedSPFMPhaseResidual mu alpha Theta dPsi G₀ ε₁m ε₂m E₁ E₂ l sdot
        hU hPhi).pow 2)
  have hiff_pt : ∀ x,
      (augmentedSPFMMomentumResidual rho nu E₁ E₂ l sdot U Phi x) ^ 2 +
        (augmentedSPFMPhaseResidual mu alpha Theta dPsi G₀ ε₁m ε₂m E₁ E₂ l sdot U Phi x) ^ 2 = 0 ↔
      IsAugmentedSPFMTW rho nu mu alpha Theta dPsi G₀ ε₁m ε₂m E₁ E₂ l sdot U Phi x := by
    intro x
    rw [add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _), sq_eq_zero_iff, sq_eq_zero_iff,
      augmentedSPFMMomentumResidual_def, augmentedSPFMPhaseResidual_def,
      isAugmentedSPFMTW_def, isViscousPFMomentumTW_def, sub_eq_zero, sub_eq_zero]
  constructor
  · intro hint x hx
    rw [augmentedSPFMResidual_def] at hint
    have h0 := eq_zero_on_Icc_of_intervalIntegral_eq_zero hab hcont
      (fun y ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)) hint x hx
    exact (hiff_pt x).mp h0
  · intro hode
    rw [augmentedSPFMResidual_def]
    have hcongr : EqOn
        (fun x ↦ (augmentedSPFMMomentumResidual rho nu E₁ E₂ l sdot U Phi x) ^ 2 +
          (augmentedSPFMPhaseResidual mu alpha Theta dPsi G₀ ε₁m ε₂m E₁ E₂ l sdot U Phi x) ^ 2)
        (fun _ ↦ 0) (uIcc a b) := by
      rw [uIcc_of_le hab.le]
      intro x hx
      exact (hiff_pt x).mpr (hode x hx)
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero]

/-- The coupled augmented DPFM squared residual over `[a, b]` is nonnegative whenever `a ≤ b`. -/
theorem augmentedDPFMResidual_nonneg
    (rho nu kappa alpha dPsi G₀ ε₁m ε₂m E₁ E₂ l sdot : ℝ)
    (U Phi : ℝ → ℝ) {a b : ℝ} (hab : a ≤ b) :
    0 ≤ augmentedDPFMResidual rho nu kappa alpha dPsi G₀ ε₁m ε₂m E₁ E₂ l sdot U Phi a b := by
  rw [augmentedDPFMResidual_def]
  exact intervalIntegral.integral_nonneg hab fun x _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)

/-- For `a < b`, `U ∈ C^3(ℝ)`, and `Phi ∈ C^2(ℝ)`, the coupled augmented DPFM squared residual over
`[a, b]` vanishes if and only if `(U, Phi)` satisfies `IsAugmentedDPFMLinearTW` on `[a, b]`. -/
theorem augmentedDPFMResidual_eq_zero_iff
    {rho nu kappa alpha dPsi G₀ ε₁m ε₂m E₁ E₂ l sdot a b : ℝ}
    {U Phi : ℝ → ℝ} (hab : a < b) (hU : ContDiff ℝ 3 U) (hPhi : ContDiff ℝ 2 Phi) :
    augmentedDPFMResidual rho nu kappa alpha dPsi G₀ ε₁m ε₂m E₁ E₂ l sdot U Phi a b = 0 ↔
      ∀ x ∈ Icc a b,
        IsAugmentedDPFMLinearTW rho nu kappa alpha dPsi G₀ ε₁m ε₂m E₁ E₂ l sdot U Phi x := by
  have hcont : Continuous fun x ↦
      (augmentedSPFMMomentumResidual rho nu E₁ E₂ l sdot U Phi x) ^ 2 +
        (augmentedDPFMPhaseResidual kappa alpha dPsi G₀ ε₁m ε₂m E₁ E₂ l sdot U Phi x) ^ 2 :=
    ((continuous_augmentedSPFMMomentumResidual rho nu E₁ E₂ l sdot hU hPhi).pow 2).add
      ((continuous_augmentedDPFMPhaseResidual kappa alpha dPsi G₀ ε₁m ε₂m E₁ E₂ l sdot
        hU hPhi).pow 2)
  have hiff_pt : ∀ x,
      (augmentedSPFMMomentumResidual rho nu E₁ E₂ l sdot U Phi x) ^ 2 +
        (augmentedDPFMPhaseResidual kappa alpha dPsi G₀ ε₁m ε₂m E₁ E₂ l sdot U Phi x) ^ 2 = 0 ↔
      IsAugmentedDPFMLinearTW rho nu kappa alpha dPsi G₀ ε₁m ε₂m E₁ E₂ l sdot U Phi x := by
    intro x
    rw [add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _), sq_eq_zero_iff, sq_eq_zero_iff,
      augmentedSPFMMomentumResidual_def, augmentedDPFMPhaseResidual_def,
      isAugmentedDPFMLinearTW_def, isViscousPFMomentumTW_def, sub_eq_zero, sub_eq_zero]
  constructor
  · intro hint x hx
    rw [augmentedDPFMResidual_def] at hint
    have h0 := eq_zero_on_Icc_of_intervalIntegral_eq_zero hab hcont
      (fun y ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)) hint x hx
    exact (hiff_pt x).mp h0
  · intro hode
    rw [augmentedDPFMResidual_def]
    have hcongr : EqOn
        (fun x ↦ (augmentedSPFMMomentumResidual rho nu E₁ E₂ l sdot U Phi x) ^ 2 +
          (augmentedDPFMPhaseResidual kappa alpha dPsi G₀ ε₁m ε₂m E₁ E₂ l sdot U Phi x) ^ 2)
        (fun _ ↦ 0) (uIcc a b) := by
      rw [uIcc_of_le hab.le]
      intro x hx
      exact (hiff_pt x).mpr (hode x hx)
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero]

/-! ### Non-vacuity benchmark witnesses at `(E₁, E₂, ε₁m, ε₂m, ρ) = (5, 1, 1, 2, 1)` -/

/-- Supersonic viscous momentum witness at `(E₁, E₂, ε₁m, ε₂m, ρ) = (5, 1, 1, 2, 1)` and
`sdot = √3`: for any `ν ≠ 0` (including the paper's benchmark values `ν = 0.02` and `ν = 0.2`),
the `C^∞` quadratic displacement profile `U(z) = z² / (2 ν √3)` at the sonic phase `Φ(z) = 1 / 2`
solves `IsViscousPFMomentum`, `IsViscousPFMomentumTW`, and `IsViscousPFFirstIntegral` with
nonzero flux `C = 1 ≠ 0` and finite sonic curvature `U''(x) = 1 / (ν √3) ≠ 0`. -/
theorem augmented_supersonic_viscous_flux_witness {nu : ℝ} (hnu : nu ≠ 0) (l : ℝ) :
    let sdot : ℝ := Real.sqrt 3
    let U : ℝ → ℝ := fun z ↦ z ^ 2 / (2 * nu * sdot)
    let Phi : ℝ → ℝ := fun _ ↦ 1 / 2
    IsSupersonicSpeed 5 1 1 sdot ∧
      (∀ x, modulatedModulus 5 1 l (Phi x) = 1 * sdot ^ 2) ∧
      (∀ x t, IsViscousPFMomentum 1 nu 5 1 l
        (fun y τ ↦ U (y - sdot * τ)) (fun y τ ↦ Phi (y - sdot * τ)) x t) ∧
      (∀ x, IsViscousPFFirstIntegral 1 nu 5 1 l sdot 1 U Phi x) ∧
      (∀ x, deriv^[2] U x = 1 / (nu * sdot) ∧ deriv^[2] U x ≠ 0) := by
  intro sdot U Phi
  have hsdot_pos : 0 < sdot := Real.sqrt_pos.mpr (by norm_num)
  have hsdot_ne : sdot ≠ 0 := hsdot_pos.ne'
  have hden : 2 * nu * sdot ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hnu) hsdot_ne
  have hden1 : nu * sdot ≠ 0 := mul_ne_zero hnu hsdot_ne
  have hsup : IsSupersonicSpeed 5 1 1 sdot := by
    rw [isSupersonicSpeed_iff_sq (by norm_num) (by norm_num) one_pos hsdot_pos.le,
      Real.sq_sqrt (by norm_num)]
    exact ⟨by norm_num, by norm_num⟩
  have hsonic : ∀ x, modulatedModulus 5 1 l (Phi x) = 1 * sdot ^ 2 := by
    intro x
    dsimp only [Phi]
    rw [modulatedModulus_half, Real.sq_sqrt (by norm_num)]
    norm_num
  have hU1 : deriv U = fun z ↦ z / (nu * sdot) := by
    ext z
    have hmul : HasDerivAt (fun y : ℝ ↦ y * y) (1 * z + z * 1) z :=
      (hasDerivAt_id z).mul (hasDerivAt_id z)
    have hsq : U = fun y : ℝ ↦ (y * y) / (2 * nu * sdot) :=
      funext fun y ↦ by dsimp only [U]; rw [sq]
    rw [hsq, (hmul.div_const (2 * nu * sdot)).deriv]
    field_simp [hnu, hsdot_ne]
    ring
  have hU2 : deriv^[2] U = fun _ ↦ 1 / (nu * sdot) := by
    change deriv (deriv U) = fun _ ↦ 1 / (nu * sdot)
    rw [hU1]
    ext z
    simp
  have hfi : ∀ x, IsViscousPFFirstIntegral 1 nu 5 1 l sdot 1 U Phi x := by
    intro x
    rw [isViscousPFFirstIntegral_def, hsonic x, sub_self, zero_mul, zero_add, hU2]
    field_simp [hnu, hsdot_ne]
  have hU_cd : ContDiff ℝ 3 U := (contDiff_id.pow 2).div_const (2 * nu * sdot)
  have hmomTW : ∀ x, IsViscousPFMomentumTW 1 nu 5 1 l sdot U Phi x :=
    (isViscousPFMomentumTW_iff_exists_firstIntegral hU_cd contDiff_const).mpr ⟨1, hfi⟩
  have hmom : ∀ x t, IsViscousPFMomentum 1 nu 5 1 l
      (fun y τ ↦ U (y - sdot * τ)) (fun y τ ↦ Phi (y - sdot * τ)) x t :=
    fun x t ↦ (viscousPFMomentum_tw_iff hU_cd x t).mpr (hmomTW (x - sdot * t))
  have hd2 : ∀ x, deriv^[2] U x = 1 / (nu * sdot) ∧ deriv^[2] U x ≠ 0 := by
    intro x
    rw [hU2]
    exact ⟨rfl, div_ne_zero one_ne_zero hden1⟩
  exact ⟨hsup, hsonic, hmom, hfi, hd2⟩

/-- Non-vacuity benchmark witness for `IsAugmentedDPFMLinearSolution` at
`(E₁, E₂, ε₁m, ε₂m, ρ, ν, G₀, α) = (5, 1, 1, 2, 1, 0.2, 1, 20)`: the homogeneous phase-2 state
`u(x, t) = 2 * x`, `φ(x, t) = 1` solves the augmented DPFM PDEs everywhere with zero augmented
driving force and zero coupled traveling-wave residual. -/
theorem augmentedDPFMLinear_benchmark_witness (kappa l a b x t : ℝ) :
    let u : ℝ → ℝ → ℝ := fun y _ ↦ 2 * y
    let phi : ℝ → ℝ → ℝ := fun _ _ ↦ 1
    IsAugmentedDPFMLinearSolution 1 (1 / 5) kappa 20 (deltaPsi 5 1 1 2) 1 1 2 5 1 l u phi x t ∧
      augmentedDrivingForce 1 1 2 l 2 1 = 0 ∧
      augmentedDPFMResidual 1 (1 / 5) kappa 20 (deltaPsi 5 1 1 2) 1 1 2 5 1 l 0
        (fun y ↦ 2 * y) (fun _ ↦ 1) a b = 0 := by
  intro u phi
  have hG : augmentedDrivingForce 1 1 2 l 2 1 = 0 := by
    rw [augmentedDrivingForce_eq_sub, midTransitionStrain_def]
    norm_num
  have hσ : ∀ z, deriv (fun y ↦ pfStress 5 1 l (fun w ↦ 2 * w) (fun _ ↦ 1) y) z = 0 := by
    intro z
    have hconst : (fun y ↦ pfStress 5 1 l (fun w ↦ 2 * w) (fun _ ↦ 1) y) =
        fun _ ↦ modulatedModulus 5 1 l 1 * 2 := by
      ext y
      rw [pfStress_def, deriv_const_mul_id]
    rw [hconst, deriv_const]
  have hsol : IsAugmentedDPFMLinearSolution 1 (1 / 5) kappa 20 (deltaPsi 5 1 1 2) 1 1 2 5 1 l
      u phi x t := by
    rw [isAugmentedDPFMLinearSolution_iff, isViscousPFMomentum_def]
    have hutt : deriv^[2] (fun _ : ℝ ↦ (2 * x : ℝ)) t = 0 := by simp [Function.iterate_succ]
    have huxt : deriv^[2] (fun y ↦ deriv (fun _ : ℝ ↦ (2 * y : ℝ)) t) x = 0 := by
      have h0 : (fun y ↦ deriv (fun _ : ℝ ↦ (2 * y : ℝ)) t) = fun _ ↦ 0 :=
        funext fun y ↦ deriv_const t (2 * y : ℝ)
      rw [h0]
      simp [Function.iterate_succ]
    have hphit : deriv (fun _ : ℝ ↦ (1 : ℝ)) t = 0 := deriv_const t 1
    have hphix : deriv (fun _ : ℝ ↦ (1 : ℝ)) x = 0 := deriv_const x 1
    have hux : deriv (fun z : ℝ ↦ 2 * z) x = 2 := deriv_const_mul_id 2
    refine ⟨?_, ?_⟩
    · dsimp only [u, phi]
      rw [hutt, hσ x, huxt]
      ring
    · dsimp only [u, phi]
      rw [hphit, hphix, abs_zero, zero_mul, zero_add, hux, hG]
  have hres : augmentedDPFMResidual 1 (1 / 5) kappa 20 (deltaPsi 5 1 1 2) 1 1 2 5 1 l 0
      (fun y ↦ 2 * y) (fun _ ↦ 1) a b = 0 := by
    rw [augmentedDPFMResidual_def]
    have h0 : (fun z ↦
        (augmentedSPFMMomentumResidual 1 (1 / 5) 5 1 l 0 (fun y ↦ 2 * y) (fun _ ↦ 1) z) ^ 2 +
          (augmentedDPFMPhaseResidual kappa 20 (deltaPsi 5 1 1 2) 1 1 2 5 1 l 0
            (fun y ↦ 2 * y) (fun _ ↦ 1) z) ^ 2) = fun _ ↦ 0 := by
      ext z
      have hd2 : deriv^[2] (fun y : ℝ ↦ 2 * y) z = 0 := by
        change deriv (deriv (fun y : ℝ ↦ 2 * y)) z = 0
        have hd1 : deriv (fun y : ℝ ↦ 2 * y) = fun _ ↦ 2 := funext fun _ ↦ deriv_const_mul_id 2
        rw [hd1, deriv_const]
      have hd3 : deriv^[3] (fun y : ℝ ↦ 2 * y) z = 0 := by
        change deriv (deriv^[2] (fun y : ℝ ↦ 2 * y)) z = 0
        have hd2' : deriv^[2] (fun y : ℝ ↦ 2 * y) = fun _ ↦ 0 := by
          ext w
          change deriv (deriv (fun y : ℝ ↦ 2 * y)) w = 0
          have hd1 : deriv (fun y : ℝ ↦ 2 * y) = fun _ ↦ 2 :=
            funext fun _ ↦ deriv_const_mul_id 2
          rw [hd1, deriv_const]
        rw [hd2', deriv_const]
      have hphix : deriv (fun _ : ℝ ↦ (1 : ℝ)) z = 0 := deriv_const z 1
      have hux : deriv (fun y : ℝ ↦ 2 * y) z = 2 := deriv_const_mul_id 2
      rw [augmentedSPFMMomentumResidual_def, augmentedDPFMPhaseResidual_def, hd2, hd3, hσ z,
        hphix, abs_zero, zero_mul, zero_add, hux, hG]
      ring
    rw [h0, intervalIntegral.integral_zero]
  exact ⟨hsol, hG, hres⟩

/-- Non-vacuity benchmark witness for `IsAugmentedSPFMSolution` at
`(E₁, E₂, ε₁m, ε₂m, ρ, ν, G₀, α) = (5, 1, 1, 2, 1, 0.02, 1, 10)`: for any `Theta : ℝ` and `0 < l`,
there exists an equilibrium phase-1 strain `ε₀ > 0` where the SPFM driving force and augmented
driving force `G` balance, yielding a homogeneous steady-state solution `u(x, t) = ε₀ * x`,
`φ(x, t) = 0` of `IsAugmentedSPFMSolution` everywhere. -/
theorem augmentedSPFM_benchmark_witness (Theta : ℝ) {l : ℝ} (hl : 0 < l) :
    ∃ ε₀ > 0, ∀ x t : ℝ,
      IsAugmentedSPFMSolution 1 (1 / 50) 1 10 Theta (deltaPsi 5 1 1 2) 1 1 2 5 1 l
        (fun y _ ↦ ε₀ * y) (fun _ _ ↦ 0) x t := by
  let g : ℝ → ℝ := fun ε ↦
    -4 + 2 * deriv (regHeaviside l) (-1 / 2) * ε ^ 2 +
      (regHeaviside l (ε - 3 / 2) - regHeaviside l (-1 / 2))
  have hg_cont : Continuous g := by
    have hH : Continuous (regHeaviside l) := (contDiff_regHeaviside l (n := 0)).continuous
    exact (continuous_const.add (continuous_const.mul (continuous_id.pow 2))).add
      ((hH.comp (continuous_id.sub continuous_const)).sub continuous_const)
  have hg0 : g 0 < 0 := by
    dsimp only [g]
    have hlt : regHeaviside l (0 - 3 / 2) < regHeaviside l (-1 / 2) :=
      regHeaviside_strictMono hl (by norm_num)
    linarith
  have hd_pos : 0 < deriv (regHeaviside l) (-1 / 2) := deriv_regHeaviside_pos hl (-1 / 2)
  let ε₁ : ℝ := Real.sqrt (3 / deriv (regHeaviside l) (-1 / 2))
  have hε₁_pos : 0 < ε₁ := Real.sqrt_pos.mpr (div_pos (by norm_num) hd_pos)
  have hε₁_sq : ε₁ ^ 2 = 3 / deriv (regHeaviside l) (-1 / 2) :=
    Real.sq_sqrt (div_nonneg (by norm_num) hd_pos.le)
  have hg1 : 0 < g ε₁ := by
    dsimp only [g]
    have hcancel : deriv (regHeaviside l) (-1 / 2) * ε₁ ^ 2 = 3 := by
      rw [hε₁_sq, mul_div_cancel₀ 3 hd_pos.ne']
    have hH1 : 0 < regHeaviside l (ε₁ - 3 / 2) := regHeaviside_pos l _
    have hH2 : regHeaviside l (-1 / 2) < 1 := regHeaviside_lt_one l _
    linarith
  obtain ⟨ε₀, hε₀_mem, hε₀_eq⟩ :=
    intermediate_value_Ioo hε₁_pos.le hg_cont.continuousOn ⟨hg0, hg1⟩
  refine ⟨ε₀, hε₀_mem.1, fun x t ↦ ?_⟩
  rw [isAugmentedSPFMSolution_def, isViscousPFMomentum_def]
  have hutt : deriv^[2] (fun _ : ℝ ↦ (ε₀ * x : ℝ)) t = 0 := by simp [Function.iterate_succ]
  have huxt : deriv^[2] (fun y ↦ deriv (fun _ : ℝ ↦ (ε₀ * y : ℝ)) t) x = 0 := by
    have h0 : (fun y ↦ deriv (fun _ : ℝ ↦ (ε₀ * y : ℝ)) t) = fun _ ↦ 0 :=
      funext fun y ↦ deriv_const t (ε₀ * y : ℝ)
    rw [h0]
    simp [Function.iterate_succ]
  have hσ : deriv (fun y ↦ pfStress 5 1 l (fun z ↦ ε₀ * z) (fun _ ↦ 0) y) x = 0 := by
    have hconst : (fun y ↦ pfStress 5 1 l (fun z ↦ ε₀ * z) (fun _ ↦ 0) y) =
        fun _ ↦ modulatedModulus 5 1 l 0 * ε₀ := by
      ext y
      rw [pfStress_def, deriv_const_mul_id]
    rw [hconst, deriv_const]
  have hphit : deriv (fun _ : ℝ ↦ (0 : ℝ)) t = 0 := deriv_const t 0
  have hux : deriv (fun z : ℝ ↦ ε₀ * z) x = ε₀ := deriv_const_mul_id ε₀
  have hd2 : deriv^[2] (fun _ : ℝ ↦ (0 : ℝ)) x = 0 := by simp [Function.iterate_succ]
  have hdelta : deltaPsi 5 1 1 2 = 4 := deltaPsi_benchmark
  have hbal : spfmDrivingForce 10 Theta (deltaPsi 5 1 1 2) 5 1 l (fun z ↦ ε₀ * z) (fun _ ↦ 0) x +
      augmentedDrivingForce 1 1 2 l (deriv (fun z ↦ ε₀ * z) x) 0 = 0 := by
    rw [spfmDrivingForce_eq, augmentedDrivingForce_eq_sub, midTransitionStrain_benchmark, hdelta,
      hux, hd2]
    have heq_g : 10 * 0 -
        (Theta * (2 * 0 * (1 - 0) * (1 - 2 * 0)) + 4 +
          1 / 2 * (1 - 5) * deriv (regHeaviside l) (0 - 1 / 2) * ε₀ ^ 2) +
        1 * (regHeaviside l (ε₀ - 3 / 2) - regHeaviside l (0 - 1 / 2)) = g ε₀ := by
      dsimp only [g]
      ring
    rw [heq_g, hε₀_eq]
  refine ⟨?_, ?_⟩
  · rw [hutt, hσ, huxt]
    ring
  · rw [hphit, mul_zero, hbal]

end Papers.arxiv_2111_11648
