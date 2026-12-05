module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cameron Davies, Tongseok Lim, Robert J.
   McCann, "Classifying Minimum Energy States for Interacting Particles: Spherical Shells",
   arXiv:2107.11718, https://arxiv.org/abs/2107.11718, DOI: https://doi.org/10.1137/21m1455309.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_11718.DiscreteRingApproximation

import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Topology.Order.IntermediateValue
import Papers.arxiv_2107_11718.Existence
import Papers.arxiv_2107_11718.PotentialRegularity
import Papers.arxiv_2107_11718.SphericalIntegrals

/-!
# Steady-State Discrete Rings Near Spherical Shells and Non-Minimality

Formalizes the 2D radial force calculation `g(r)`, the construction of steady-state discrete
rings `discreteRing k R_star` arbitrarily `$d_p$`-close (`1 ≤ p ≤ ∞`) to any 2D steady-state
spherical shell `sphericalShell 2 R` (`1 < β < α`), and their non-minimality in the strict
convexity regime `2 ≤ α ≤ 4`, `0 < β ≤ 2`, `(α, β) ≠ (4, 2), (2, 2)`
(`main.tex`, `arXiv:2107.11718`).

## Main declarations

* Radial force of `σ_R` in `n = 2`:
  `Papers.arxiv_2107_11718.radialForceCoeff`,
  `Papers.arxiv_2107_11718.radialForceCoeff_pos`,
  `Papers.arxiv_2107_11718.fderiv_potentialConv_sphericalShell_apply`,
  `Papers.arxiv_2107_11718.isSteadyState_sphericalShell_fin_two_iff`,
  `Papers.arxiv_2107_11718.exists_pos_isSteadyState_sphericalShell_fin_two`.
* Steady-state periodic rings near spherical shells:
  `Papers.arxiv_2107_11718.radialForceCoeffDiscrete`,
  `Papers.arxiv_2107_11718.tendsto_radialForceCoeffDiscrete`,
  `Papers.arxiv_2107_11718.fderiv_potentialConv_discreteRing_apply`,
  `Papers.arxiv_2107_11718.isSteadyState_discreteRing_iff`,
  `Papers.arxiv_2107_11718.exists_discreteRing_isSteadyState_near_sphericalShell`.
* Non-minimality of discrete rings:
  `Papers.arxiv_2107_11718.not_isSphericallySymmetric_translate_discreteRing`,
  `Papers.arxiv_2107_11718.not_isWInftyLocalMinimizer_discreteRing`,
  `Papers.arxiv_2107_11718.not_isGlobalMinimizer_discreteRing`,
  `Papers.arxiv_2107_11718.exists_discreteRing_isSteadyState_near_globalMinimizer`,
  `Papers.arxiv_2107_11718.exists_discreteRing_isSteadyState_near_wInftyLocalMinimizer_shell`.

## Source correspondence

* `main.tex` (lines 963–1006):
  Example 4.1, Eq. (4.1), and Remark 4.2.

## Formalization notes

* Note: `discreteRing 1 r` is a single Dirac mass whose translate by `-r • e₀` is
  `Measure.dirac 0`, which is spherically symmetric; hence
  `not_isSphericallySymmetric_translate_discreteRing` requires `2 ≤ k` and `r ≠ 0`, while
  `not_isWInftyLocalMinimizer_discreteRing` and `not_isGlobalMinimizer_discreteRing` hold for
  all `k : ℕ` and `r : ℝ`.
-/

public section

noncomputable section

open MeasureTheory Metric Set Filter TauCeti TauCeti.Probability
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2107_11718

/-! ### Section 1: Radial force of `σ_R` in dimension 2 -/

section RadialForce

private lemma norm_single_zero_fin2 :
    ‖(EuclideanSpace.single (0 : Fin 2) (1 : ℝ) : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
  simp [PiLp.norm_single]

private lemma norm_sub_single_zero_sphere_sq (y : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    ‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ) - (y : EuclideanSpace ℝ (Fin 2))‖ ^ 2 =
      2 * (1 - (y : EuclideanSpace ℝ (Fin 2)) 0) := by
  have hin : ⟪EuclideanSpace.single (0 : Fin 2) (1 : ℝ), (y : EuclideanSpace ℝ (Fin 2))⟫ =
      (y : EuclideanSpace ℝ (Fin 2)) 0 := by
    simp [EuclideanSpace.inner_single_left]
  rw [norm_sub_sq_real, norm_single_zero_fin2, one_pow, norm_eq_of_mem_sphere y, one_pow, hin]
  ring

private lemma one_sub_coord_zero_eq_half_norm_sq
    (y : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    1 - (y : EuclideanSpace ℝ (Fin 2)) 0 =
      (1 / 2 : ℝ) *
        ‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ) - (y : EuclideanSpace ℝ (Fin 2))‖ ^ 2 := by
  linarith [norm_sub_single_zero_sphere_sq y]

private lemma radial_integrand_identity {γ : ℝ} (hγ : 0 < γ)
    (y : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    ‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ) - (y : EuclideanSpace ℝ (Fin 2))‖ ^ (γ - 2) *
        (1 - (y : EuclideanSpace ℝ (Fin 2)) 0) =
      (1 / 2 : ℝ) *
        ‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ) - (y : EuclideanSpace ℝ (Fin 2))‖ ^ γ := by
  set d := ‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ) - (y : EuclideanSpace ℝ (Fin 2))‖
  rw [one_sub_coord_zero_eq_half_norm_sq y]
  change d ^ (γ - 2) * ((1 / 2 : ℝ) * d ^ 2) = (1 / 2 : ℝ) * d ^ γ
  rcases (show 0 ≤ d from norm_nonneg _).eq_or_lt with hd0 | hd_pos
  · rw [← hd0, zero_pow two_ne_zero, Real.zero_rpow hγ.ne']; ring
  · calc d ^ (γ - 2) * ((1 / 2 : ℝ) * d ^ 2)
        = (1 / 2 : ℝ) * (d ^ (γ - 2) * d ^ (2 : ℝ)) := by rw [Real.rpow_two]; ring
      _ = (1 / 2 : ℝ) * d ^ γ := by rw [← Real.rpow_add hd_pos]; ring_nf

private lemma radial_scaled_integrand_identity {γ r : ℝ} (_hγ : 0 < γ) (hr : 0 < r)
    (y : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    ‖r • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) -
          r • (y : EuclideanSpace ℝ (Fin 2))‖ ^ (γ - 2) *
        ⟪r • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) - r • (y : EuclideanSpace ℝ (Fin 2)),
          EuclideanSpace.single (0 : Fin 2) (1 : ℝ)⟫ =
      r ^ (γ - 1) *
        (‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ) - (y : EuclideanSpace ℝ (Fin 2))‖ ^ (γ - 2) *
          (1 - (y : EuclideanSpace ℝ (Fin 2)) 0)) := by
  set u := EuclideanSpace.single (0 : Fin 2) (1 : ℝ) - (y : EuclideanSpace ℝ (Fin 2))
  have hsub : r • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) -
      r • (y : EuclideanSpace ℝ (Fin 2)) = r • u := by rw [smul_sub]
  have hin : ⟪r • u, EuclideanSpace.single (0 : Fin 2) (1 : ℝ)⟫ =
      r * (1 - (y : EuclideanSpace ℝ (Fin 2)) 0) := by
    rw [inner_smul_left, starRingEnd_apply, star_trivial, real_inner_comm]
    simp [u, inner_sub_right, EuclideanSpace.inner_single_left]
  rw [hsub, hin, norm_smul, Real.norm_of_nonneg hr.le, Real.mul_rpow hr.le (norm_nonneg u)]
  calc (r ^ (γ - 2) * ‖u‖ ^ (γ - 2)) * (r * (1 - (y : EuclideanSpace ℝ (Fin 2)) 0))
      = (r ^ (γ - 2) * r) * (‖u‖ ^ (γ - 2) * (1 - (y : EuclideanSpace ℝ (Fin 2)) 0)) := by ring
    _ = r ^ (γ - 1) * (‖u‖ ^ (γ - 2) * (1 - (y : EuclideanSpace ℝ (Fin 2)) 0)) := by
        rw [← Real.rpow_add_one hr.ne', show (γ - 2) + 1 = γ - 1 by ring]

/-- Radial force coefficient `c_γ = ∫_{S¹} ‖e₀ - y‖^{γ - 2} (1 - y₀) dσ₁(y)` in `ℝ²`. -/
def radialForceCoeff (γ : ℝ) : ℝ :=
  ∫ y : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
    ‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ) - (y : EuclideanSpace ℝ (Fin 2))‖ ^ (γ - 2) *
      (1 - (y : EuclideanSpace ℝ (Fin 2)) 0)
    ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))

theorem radialForceCoeff_def (γ : ℝ) :
    radialForceCoeff γ =
      ∫ y : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        ‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ) - (y : EuclideanSpace ℝ (Fin 2))‖ ^ (γ - 2) *
          (1 - (y : EuclideanSpace ℝ (Fin 2)) 0)
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2)) := by
  rw [radialForceCoeff]

theorem radialForceCoeff_eq_half_integral_norm_rpow {γ : ℝ} (hγ : 0 < γ) :
    radialForceCoeff γ =
      (1 / 2 : ℝ) * ∫ y : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        ‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ) - (y : EuclideanSpace ℝ (Fin 2))‖ ^ γ
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2)) := by
  rw [radialForceCoeff_def, ← integral_const_mul]
  exact integral_congr_ae (.of_forall (radial_integrand_identity hγ))

private lemma continuous_half_norm_sub_single_rpow {γ : ℝ} (hγ : 0 < γ) :
    Continuous (fun y : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
      (1 / 2 : ℝ) *
        ‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ) - (y : EuclideanSpace ℝ (Fin 2))‖ ^ γ) :=
  continuous_const.mul ((continuous_const.sub continuous_subtype_val).norm.rpow_const
    fun _ ↦ Or.inr hγ.le)

private lemma integrable_radialForceCoeff_integrand {γ : ℝ} (hγ : 0 < γ) :
    Integrable (fun y : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
      ‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ) - (y : EuclideanSpace ℝ (Fin 2))‖ ^ (γ - 2) *
        (1 - (y : EuclideanSpace ℝ (Fin 2)) 0))
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))) := by
  have hcont : Integrable (fun y : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
      (1 / 2 : ℝ) *
        ‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ) - (y : EuclideanSpace ℝ (Fin 2))‖ ^ γ)
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))) :=
    (continuous_half_norm_sub_single_rpow hγ).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  exact hcont.congr (.of_forall fun y ↦ (radial_integrand_identity hγ y).symm)

/-- Positivity of `radialForceCoeff γ` for `0 < γ`. -/
theorem radialForceCoeff_pos {γ : ℝ} (hγ : 0 < γ) : 0 < radialForceCoeff γ := by
  rw [radialForceCoeff_eq_half_integral_norm_rpow hγ]
  refine mul_pos (by norm_num) ?_
  have hint : Integrable (fun y : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
      ‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ) - (y : EuclideanSpace ℝ (Fin 2))‖ ^ γ)
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))) :=
    ((continuous_const.sub continuous_subtype_val).norm.rpow_const
      fun _ ↦ Or.inr hγ.le).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hnonneg : ∀ y : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      0 ≤ ‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ) - (y : EuclideanSpace ℝ (Fin 2))‖ ^ γ :=
    fun y ↦ Real.rpow_nonneg (norm_nonneg _) γ
  refine lt_of_le_of_ne (integral_nonneg hnonneg) (fun hzero ↦ ?_)
  have hae0 := (integral_eq_zero_iff_of_nonneg_ae (.of_forall hnonneg) hint).mp hzero.symm
  have hae_lt := ae_abs_coord_zero_lt_one (n := 2) (by norm_num)
  obtain ⟨y, hy0, hy1⟩ := (hae0.and hae_lt).exists
  have hpos_sq : 0 <
      ‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ) - (y : EuclideanSpace ℝ (Fin 2))‖ ^ 2 := by
    rw [norm_sub_single_zero_sphere_sq]
    linarith [(abs_lt.mp hy1).2]
  have hpos_n : 0 < ‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ) -
      (y : EuclideanSpace ℝ (Fin 2))‖ := by
    rcases (norm_nonneg (EuclideanSpace.single (0 : Fin 2) (1 : ℝ) -
        (y : EuclideanSpace ℝ (Fin 2)))).eq_or_lt with hd | hd
    · simp [← hd] at hpos_sq
    · exact hd
  exact (Real.rpow_pos_of_pos hpos_n γ).ne' hy0

/-- Radial directional derivative `g(r) = ∇V_{σ_r}(r e₀) · e₀` of the 2D spherical shell
potential for `1 < β < α` and `r > 0`. -/
theorem fderiv_potentialConv_sphericalShell_apply {α β r : ℝ} (hβ : 1 < β) (hβα : β < α)
    (hr : 0 < r) :
    fderiv ℝ (potentialConv (interactionKernel α β) (sphericalShell 2 r))
        (r • EuclideanSpace.single (0 : Fin 2) 1) (EuclideanSpace.single (0 : Fin 2) 1) =
      radialForceCoeff α * r ^ (α - 1) - radialForceCoeff β * r ^ (β - 1) := by
  have hα : 1 < α := hβ.trans hβα
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hβ0 : 0 < β := zero_lt_one.trans hβ
  have hsupp := hasCompactSupportMeasure_sphericalShell 2 r
  have hsub_meas : Measurable (fun y : EuclideanSpace ℝ (Fin 2) ↦
      r • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) - y) :=
    (continuous_const.sub continuous_id).measurable
  have hm : Measurable (fun y : EuclideanSpace ℝ (Fin 2) ↦
      (‖r • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) - y‖ ^ (α - 2) -
        ‖r • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) - y‖ ^ (β - 2)) *
        ⟪r • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) - y,
          EuclideanSpace.single (0 : Fin 2) (1 : ℝ)⟫) :=
    ((hsub_meas.norm.pow_const _).sub (hsub_meas.norm.pow_const _)).mul
      ((continuous_const.sub continuous_id).inner continuous_const).measurable
  rw [fderiv_potentialConv_interactionKernel_apply hβ hβα (hsupp.integrable_norm_rpow hα0.le),
    integral_sphericalShell r hm.aestronglyMeasurable]
  simp_rw [sub_mul, radial_scaled_integrand_identity hα0 hr,
    radial_scaled_integrand_identity hβ0 hr]
  rw [integral_sub ((integrable_radialForceCoeff_integrand hα0).const_mul _)
      ((integrable_radialForceCoeff_integrand hβ0).const_mul _),
    integral_const_mul, integral_const_mul, ← radialForceCoeff_def, ← radialForceCoeff_def]
  ring

/-- Characterization of steady-state 2D spherical shells `sphericalShell 2 r` (`r > 0`) for
`1 < β < α`. -/
theorem isSteadyState_sphericalShell_fin_two_iff {α β r : ℝ} (hβ : 1 < β) (hβα : β < α)
    (hr : 0 < r) :
    IsSteadyState 2 α β (sphericalShell 2 r) ↔
      radialForceCoeff α * r ^ (α - 1) - radialForceCoeff β * r ^ (β - 1) = 0 := by
  constructor
  · intro hss
    have hx_mem : r • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ∈ (sphericalShell 2 r).support := by
      rw [support_sphericalShell 2 hr.le, mem_sphere_zero_iff_norm, norm_smul,
        Real.norm_of_nonneg hr.le, norm_single_zero_fin2, mul_one]
    have hfd := isSteadyState_iff.mp hss _ hx_mem
    rw [← fderiv_potentialConv_sphericalShell_apply hβ hβα hr, hfd, zero_apply]
  · intro hzero
    rw [isSteadyState_iff]
    intro x hx
    rw [support_sphericalShell 2 hr.le, mem_sphere_zero_iff_norm] at hx
    have hsupp := hasCompactSupportMeasure_sphericalShell 2 r
    have hss := isSphericallySymmetric_sphericalShell 2 r
    have hfd0 : fderiv ℝ (potentialConv (interactionKernel α β) (sphericalShell 2 r))
        (r • EuclideanSpace.single (0 : Fin 2) 1) = 0 :=
      fderiv_potentialConv_eq_zero_of_apply_single_zero hβ hβα hsupp
        (hss.map_eq planarReflectFinTwo)
        ((fderiv_potentialConv_sphericalShell_apply hβ hβα hr).trans hzero)
    let x₀ : EuclideanSpace ℝ (Fin 2) := r • EuclideanSpace.single (0 : Fin 2) 1
    have hx₀_norm : ‖x₀‖ = r := by
      rw [norm_smul, Real.norm_of_nonneg hr.le, norm_single_zero_fin2, mul_one]
    let U : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) := (ℝ ∙ (x₀ - x))ᗮ.reflection
    have hUx₀ : U x₀ = x := Submodule.reflection_sub (hx₀_norm.trans hx.symm)
    have hα0 : 0 < α := zero_lt_one.trans (hβ.trans hβα)
    let V := potentialConv (interactionKernel α β) (sphericalShell 2 r)
    have hVU : V ∘ U = V := by
      ext z; simp only [Function.comp_apply, V]
      have hinv := potentialConv_map_linearIsometryEquiv (measurable_interactionKernel α β) U
        (interactionKernel_apply_linearIsometryEquiv α β U) (sphericalShell 2 r) z
      rwa [hss.map_eq U] at hinv
    have hdiffU : DifferentiableAt ℝ V (U x₀) :=
      differentiable_potentialConv_interactionKernel hβ hβα
        (hsupp.integrable_norm_rpow hα0.le) (U x₀)
    have hcomp : HasFDerivAt (V ∘ U) ((fderiv ℝ V (U x₀)).comp U.toContinuousLinearMap) x₀ :=
      hdiffU.hasFDerivAt.comp x₀ U.toContinuousLinearMap.hasFDerivAt
    rw [hVU] at hcomp
    have hfd_comp : (fderiv ℝ V (U x₀)).comp U.toContinuousLinearMap = 0 := by
      rw [← hcomp.fderiv, hfd0]
    rw [hUx₀] at hfd_comp
    ext v
    have happ := congrArg (fun L : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) ↦ L (U.symm v)) hfd_comp
    change fderiv ℝ V x (U (U.symm v)) = 0 at happ
    rw [U.apply_symm_apply] at happ
    exact happ

/-- Existence of a positive steady-state radius `R > 0` for `sphericalShell 2 R` when
`1 < β < α`. -/
theorem exists_pos_isSteadyState_sphericalShell_fin_two {α β : ℝ} (hβ : 1 < β) (hβα : β < α) :
    ∃ R : ℝ, 0 < R ∧ IsSteadyState 2 α β (sphericalShell 2 R) := by
  have hcα : 0 < radialForceCoeff α := radialForceCoeff_pos (zero_lt_one.trans (hβ.trans hβα))
  have hcβ : 0 < radialForceCoeff β := radialForceCoeff_pos (zero_lt_one.trans hβ)
  let R : ℝ := (radialForceCoeff β / radialForceCoeff α) ^ (1 / (α - β))
  have hR : 0 < R := Real.rpow_pos_of_pos (div_pos hcβ hcα) _
  refine ⟨R, hR, (isSteadyState_sphericalShell_fin_two_iff hβ hβα hR).mpr ?_⟩
  have hpow : R ^ (α - β) = radialForceCoeff β / radialForceCoeff α := by
    dsimp only [R]
    rw [← Real.rpow_mul (div_pos hcβ hcα).le, one_div_mul_cancel (sub_pos.mpr hβα).ne',
      Real.rpow_one]
  have hα_split : R ^ (α - 1) = R ^ (β - 1) * R ^ (α - β) := by
    rw [← Real.rpow_add hR]; ring_nf
  rw [hα_split, hpow]
  field_simp [hcα.ne']
  ring

end RadialForce

/-! ### Section 2: Steady-state discrete rings near spherical shells -/

section ExampleSteadyStateRings

/-- Discrete ring radial force coefficient for `k` vertices and exponent `γ`. -/
def radialForceCoeffDiscrete (k : ℕ) (γ : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (k : ℝ)⁻¹ * ∑ m : Fin k,
    ‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ) -
      WithLp.toLp 2 ![Real.cos (2 * Real.pi * (m : ℝ) / k),
        Real.sin (2 * Real.pi * (m : ℝ) / k)]‖ ^ γ

theorem radialForceCoeffDiscrete_def (k : ℕ) (γ : ℝ) :
    radialForceCoeffDiscrete k γ =
      (1 / 2 : ℝ) * (k : ℝ)⁻¹ * ∑ m : Fin k,
        ‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ) -
          WithLp.toLp 2 ![Real.cos (2 * Real.pi * (m : ℝ) / k),
            Real.sin (2 * Real.pi * (m : ℝ) / k)]‖ ^ γ := by
  rw [radialForceCoeffDiscrete]

/-- Convergence of the discrete radial force coefficient `radialForceCoeffDiscrete k γ` to
`radialForceCoeff γ` as `k → ∞` for `0 < γ`. -/
theorem tendsto_radialForceCoeffDiscrete {γ : ℝ} (hγ : 0 < γ) :
    Filter.Tendsto (fun k ↦ radialForceCoeffDiscrete k γ) Filter.atTop
      (𝓝 (radialForceCoeff γ)) := by
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦
    (1 / 2 : ℝ) * ‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ) - x‖ ^ γ
  have hf_cont : Continuous f :=
    continuous_const.mul ((continuous_const.sub continuous_id).norm.rpow_const
      fun _ ↦ Or.inr hγ.le)
  have hshell : ∫ x, f x ∂sphericalShell 2 1 = radialForceCoeff γ := by
    rw [integral_sphericalShell_of_continuous 1 hf_cont,
      radialForceCoeff_eq_half_integral_norm_rpow hγ, ← integral_const_mul]
    simp [f, one_smul]
  have hdisc : ∀ᶠ k : ℕ in Filter.atTop,
      ∫ x, f x ∂discreteRing k 1 = radialForceCoeffDiscrete k γ :=
    (eventually_ge_atTop 1).mono fun k hk ↦ by
      rw [integral_discreteRing (by omega : k ≠ 0) 1 f, smul_eq_mul, radialForceCoeffDiscrete_def]
      simp only [f, discreteRingPoint_def, one_mul]
      rw [← Finset.mul_sum]
      ring
  exact hshell ▸ (tendsto_integral_discreteRing_one hf_cont).congr' hdisc

/-- Directional radial derivative of `potentialConv (interactionKernel α β) (discreteRing k r)`
at `r • e₀` along `e₀` for `k ≠ 0`, `1 < β < α`, and `r > 0`. -/
theorem fderiv_potentialConv_discreteRing_apply {k : ℕ} (hk : k ≠ 0) {α β r : ℝ}
    (hβ : 1 < β) (hβα : β < α) (hr : 0 < r) :
    fderiv ℝ (potentialConv (interactionKernel α β) (discreteRing k r))
        (r • EuclideanSpace.single (0 : Fin 2) 1) (EuclideanSpace.single (0 : Fin 2) 1) =
      radialForceCoeffDiscrete k α * r ^ (α - 1) -
        radialForceCoeffDiscrete k β * r ^ (β - 1) := by
  have hα : 1 < α := hβ.trans hβα
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hβ0 : 0 < β := zero_lt_one.trans hβ
  have hsupp := hasCompactSupportMeasure_discreteRing k r
  rw [fderiv_potentialConv_interactionKernel_apply hβ hβα (hsupp.integrable_norm_rpow hα0.le),
    integral_discreteRing hk r]
  let u : Fin k → sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := fun m ↦
    ⟨WithLp.toLp 2 ![Real.cos (2 * Real.pi * (m : ℝ) / k),
      Real.sin (2 * Real.pi * (m : ℝ) / k)], by
      rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow,
        EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      simp [Real.cos_sq_add_sin_sq]⟩
  have hpt : ∀ m : Fin k, discreteRingPoint k r m = r • (u m : EuclideanSpace ℝ (Fin 2)) :=
    fun m ↦ by ext i; fin_cases i <;> simp [u]
  simp_rw [hpt, sub_mul, radial_scaled_integrand_identity hα0 hr,
    radial_scaled_integrand_identity hβ0 hr, radial_integrand_identity hα0,
    radial_integrand_identity hβ0]
  rw [Finset.sum_sub_distrib, smul_eq_mul, mul_sub, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum, ← Finset.mul_sum]
  simp only [radialForceCoeffDiscrete_def, u]
  ring

/-- Characterization of steady-state discrete rings `discreteRing k r` (`k ≠ 0`, `r > 0`) for
`1 < β < α`. -/
theorem isSteadyState_discreteRing_iff {k : ℕ} (hk : k ≠ 0) {α β r : ℝ}
    (hβ : 1 < β) (hβα : β < α) (hr : 0 < r) :
    IsSteadyState 2 α β (discreteRing k r) ↔
      radialForceCoeffDiscrete k α * r ^ (α - 1) -
        radialForceCoeffDiscrete k β * r ^ (β - 1) = 0 := by
  constructor
  · intro hss
    have hx_mem : r • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ∈ (discreteRing k r).support := by
      rw [support_discreteRing hk, ← discreteRingPoint_zero_eq_smul hk r]
      exact Set.mem_range_self _
    have hfd := isSteadyState_iff.mp hss _ hx_mem
    rw [← fderiv_potentialConv_discreteRing_apply hk hβ hβα hr, hfd, zero_apply]
  · intro hzero
    rw [isSteadyState_iff]
    intro x hx
    rw [support_discreteRing hk] at hx
    obtain ⟨m, rfl⟩ := hx
    have hsupp := hasCompactSupportMeasure_discreteRing k r
    have hfd0 : fderiv ℝ (potentialConv (interactionKernel α β) (discreteRing k r))
        (r • EuclideanSpace.single (0 : Fin 2) 1) = 0 :=
      fderiv_potentialConv_eq_zero_of_apply_single_zero hβ hβα hsupp
        (discreteRing_map_reflect k r)
        ((fderiv_potentialConv_discreteRing_apply hk hβ hβα hr).trans hzero)
    let rot := planarRotFinTwo (2 * Real.pi / k)
    let x₀ : EuclideanSpace ℝ (Fin 2) := r • EuclideanSpace.single (0 : Fin 2) 1
    have hα0 : 0 < α := zero_lt_one.trans (hβ.trans hβα)
    let V := potentialConv (interactionKernel α β) (discreteRing k r)
    have hrot_inv : ∀ z, V (rot z) = V z := fun z ↦ by
      have hinv := potentialConv_map_linearIsometryEquiv (measurable_interactionKernel α β) rot
        (interactionKernel_apply_linearIsometryEquiv α β rot) (discreteRing k r) z
      rwa [discreteRing_map_rot k r] at hinv
    have hind : ∀ j : ℕ, fderiv ℝ V (rot^[j] x₀) = 0 := fun j ↦ by
      induction j with
      | zero => simpa using hfd0
      | succ j ih =>
        rw [Function.iterate_succ_apply']
        have hVU : V ∘ rot = V := funext hrot_inv
        have hdiff : DifferentiableAt ℝ V (rot (rot^[j] x₀)) :=
          differentiable_potentialConv_interactionKernel hβ hβα
            (hsupp.integrable_norm_rpow hα0.le) _
        have hcomp : HasFDerivAt (V ∘ rot)
            ((fderiv ℝ V (rot (rot^[j] x₀))).comp rot.toContinuousLinearMap) (rot^[j] x₀) :=
          hdiff.hasFDerivAt.comp (rot^[j] x₀) rot.toContinuousLinearMap.hasFDerivAt
        rw [hVU] at hcomp
        have hfd_comp :
            (fderiv ℝ V (rot (rot^[j] x₀))).comp rot.toContinuousLinearMap = 0 := by
          rw [← hcomp.fderiv, ih]
        ext v
        have happ := congrArg (fun L : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) ↦
          L (rot.symm v)) hfd_comp
        change fderiv ℝ V (rot (rot^[j] x₀)) (rot (rot.symm v)) = 0 at happ
        rw [rot.apply_symm_apply] at happ
        exact happ
    have hpt_eq : rot^[m] x₀ = discreteRingPoint k r m := by
      have hiter : ∀ j : ℕ, rot^[j] x₀ =
          discreteRingPoint k r ⟨j % k, Nat.mod_lt j (Nat.pos_of_ne_zero hk)⟩ := fun j ↦ by
        induction j with
        | zero =>
          simp only [Function.iterate_zero, id_eq, Nat.zero_mod]
          exact (discreteRingPoint_zero_eq_smul hk r).symm
        | succ j ihj =>
          rw [Function.iterate_succ_apply', ihj, planarRotFinTwo_discreteRingPoint hk]
          congr 1; ext
          simp
      simpa [Nat.mod_eq_of_lt m.isLt] using hiter (m : ℕ)
    rw [← hpt_eq]
    exact hind (m : ℕ)

/-- Steady-state periodic rings of many point masses: for `1 < β < α`, if
`sphericalShell 2 R` (`R > 0`) is a steady state, then for every `ε > 0` there exist `k ≥ 2` and
`R_star > 0` (`|R_star - R| < ε / 2`) such that `discreteRing k R_star` is a steady state and
satisfies `d_p(ω_{k, R_star}, σ_R) < ε` for all `1 ≤ p ≤ ∞`. -/
theorem exists_discreteRing_isSteadyState_near_sphericalShell {α β R ε : ℝ}
    (hβ : 1 < β) (hβα : β < α) (hR : 0 < R)
    (hss : IsSteadyState 2 α β (sphericalShell 2 R)) (hε : 0 < ε) :
    ∃ k : ℕ, 2 ≤ k ∧ ∃ R_star : ℝ, 0 < R_star ∧ |R_star - R| < ε / 2 ∧
      IsSteadyState 2 α β (discreteRing k R_star) ∧
      ∀ p : ℝ≥0∞, 1 ≤ p →
        TauCeti.wassersteinEDist p (discreteRing k R_star) (sphericalShell 2 R) <
          ENNReal.ofReal ε := by
  have hcα : 0 < radialForceCoeff α := radialForceCoeff_pos (zero_lt_one.trans (hβ.trans hβα))
  have hcβ : 0 < radialForceCoeff β := radialForceCoeff_pos (zero_lt_one.trans hβ)
  have hshell_zero : radialForceCoeff α * R ^ (α - 1) - radialForceCoeff β * R ^ (β - 1) = 0 :=
    (isSteadyState_sphericalShell_fin_two_iff hβ hβα hR).mp hss
  have hshell_eq : radialForceCoeff α * R ^ (α - β) = radialForceCoeff β := by
    have hsplit : R ^ (α - 1) = R ^ (β - 1) * R ^ (α - β) := by
      rw [← Real.rpow_add hR]; ring_nf
    rw [hsplit] at hshell_zero
    have hfac : R ^ (β - 1) * (radialForceCoeff α * R ^ (α - β) - radialForceCoeff β) = 0 := by
      linarith
    rcases mul_eq_zero.mp hfac with hr0 | hdiff0
    · exact False.elim ((Real.rpow_pos_of_pos hR (β - 1)).ne' hr0)
    · linarith
  let η : ℝ := min (R / 2) (ε / 4)
  have hη_pos : 0 < η := lt_min (half_pos hR) (by positivity)
  have hη_lt_R : η < R := (min_le_left _ _).trans_lt (half_lt_self hR)
  have hη_lt_half : η < ε / 2 := (min_le_right _ _).trans_lt (by linarith)
  let R_minus : ℝ := R - η
  let R_plus : ℝ := R + η
  have hR_minus_pos : 0 < R_minus := sub_pos.mpr hη_lt_R
  have hR_plus_pos : 0 < R_plus := add_pos hR hη_pos
  have hg_minus :
      radialForceCoeff α * R_minus ^ (α - 1) - radialForceCoeff β * R_minus ^ (β - 1) < 0 := by
    have hlt : R_minus ^ (α - β) < R ^ (α - β) :=
      Real.rpow_lt_rpow hR_minus_pos.le (by linarith) (sub_pos.mpr hβα)
    have hsplit : R_minus ^ (α - 1) = R_minus ^ (β - 1) * R_minus ^ (α - β) := by
      rw [← Real.rpow_add hR_minus_pos]; ring_nf
    rw [hsplit]
    have h1 : radialForceCoeff α * R_minus ^ (α - β) - radialForceCoeff β < 0 := by
      nlinarith
    nlinarith [Real.rpow_pos_of_pos hR_minus_pos (β - 1)]
  have hg_plus :
      0 < radialForceCoeff α * R_plus ^ (α - 1) - radialForceCoeff β * R_plus ^ (β - 1) := by
    have hlt : R ^ (α - β) < R_plus ^ (α - β) :=
      Real.rpow_lt_rpow hR.le (by linarith) (sub_pos.mpr hβα)
    have hsplit : R_plus ^ (α - 1) = R_plus ^ (β - 1) * R_plus ^ (α - β) := by
      rw [← Real.rpow_add hR_plus_pos]; ring_nf
    rw [hsplit]
    have h1 : 0 < radialForceCoeff α * R_plus ^ (α - β) - radialForceCoeff β := by
      nlinarith
    nlinarith [Real.rpow_pos_of_pos hR_plus_pos (β - 1)]
  have htend_neg : Filter.Tendsto (fun k : ℕ ↦
      radialForceCoeffDiscrete k α * R_minus ^ (α - 1) -
        radialForceCoeffDiscrete k β * R_minus ^ (β - 1))
      Filter.atTop
      (𝓝 (radialForceCoeff α * R_minus ^ (α - 1) - radialForceCoeff β * R_minus ^ (β - 1))) :=
    ((tendsto_radialForceCoeffDiscrete (zero_lt_one.trans (hβ.trans hβα))).mul_const _).sub
      ((tendsto_radialForceCoeffDiscrete (zero_lt_one.trans hβ)).mul_const _)
  have htend_pos : Filter.Tendsto (fun k : ℕ ↦
      radialForceCoeffDiscrete k α * R_plus ^ (α - 1) -
        radialForceCoeffDiscrete k β * R_plus ^ (β - 1))
      Filter.atTop
      (𝓝 (radialForceCoeff α * R_plus ^ (α - 1) - radialForceCoeff β * R_plus ^ (β - 1))) :=
    ((tendsto_radialForceCoeffDiscrete (zero_lt_one.trans (hβ.trans hβα))).mul_const _).sub
      ((tendsto_radialForceCoeffDiscrete (zero_lt_one.trans hβ)).mul_const _)
  have hev_minus : ∀ᶠ k in Filter.atTop,
      radialForceCoeffDiscrete k α * R_minus ^ (α - 1) -
        radialForceCoeffDiscrete k β * R_minus ^ (β - 1) < 0 :=
    htend_neg.eventually (Iio_mem_nhds hg_minus)
  have hev_plus : ∀ᶠ k in Filter.atTop,
      0 < radialForceCoeffDiscrete k α * R_plus ^ (α - 1) -
        radialForceCoeffDiscrete k β * R_plus ^ (β - 1) :=
    htend_pos.eventually (Ioi_mem_nhds hg_plus)
  obtain ⟨K_dist, hK_dist⟩ := exists_nat_gt (2 * Real.pi * R_plus / (ε / 2))
  have hev_k : ∀ᶠ k : ℕ in Filter.atTop, 2 ≤ k ∧ max 2 K_dist ≤ k :=
    (eventually_ge_atTop 2).and (eventually_ge_atTop (max 2 K_dist))
  obtain ⟨k, ⟨hk2, hk_dist⟩, hk_minus, hk_plus⟩ :=
    (hev_k.and (hev_minus.and hev_plus)).exists
  have hk_ne : k ≠ 0 := by omega
  have hk_cast : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  let F : ℝ → ℝ := fun r ↦
    radialForceCoeffDiscrete k α * r ^ (α - 1) - radialForceCoeffDiscrete k β * r ^ (β - 1)
  have hF_cont : ContinuousOn F (Set.Icc R_minus R_plus) := by
    have hcont_pow : ∀ γ : ℝ, ContinuousOn (fun r : ℝ ↦ r ^ (γ - 1)) (Set.Icc R_minus R_plus) :=
      fun γ r hr ↦ (Real.continuousAt_rpow_const r (γ - 1)
        (Or.inl (lt_of_lt_of_le hR_minus_pos hr.1).ne')).continuousWithinAt
    exact (continuousOn_const.mul (hcont_pow α)).sub (continuousOn_const.mul (hcont_pow β))
  have hR_le : R_minus ≤ R_plus := by linarith
  obtain ⟨R_star, hR_star_mem, hF_zero⟩ :=
    intermediate_value_Icc hR_le hF_cont ⟨hk_minus.le, hk_plus.le⟩
  have hR_star_pos : 0 < R_star := lt_of_lt_of_le hR_minus_pos hR_star_mem.1
  have hdiff_lt : |R_star - R| < ε / 2 := by
    have hle : |R_star - R| ≤ η :=
      abs_le.mpr ⟨by linarith [hR_star_mem.1], by linarith [hR_star_mem.2]⟩
    exact hle.trans_lt hη_lt_half
  refine ⟨k, hk2, R_star, hR_star_pos, hdiff_lt,
    (isSteadyState_discreteRing_iff hk_ne hβ hβα hR_star_pos).mpr hF_zero, fun p _ ↦ ?_⟩
  have hstep_lt : 2 * Real.pi * R_star / k < ε / 2 := by
    have hk_ge : (K_dist : ℝ) ≤ k := by exact_mod_cast (le_trans (le_max_right 2 K_dist) hk_dist)
    have hK' := (div_lt_iff₀ (half_pos hε)).mp hK_dist
    rw [div_lt_iff₀ hk_cast]
    nlinarith [hR_star_mem.2, Real.two_pi_pos]
  have htop_lt : TauCeti.wassersteinEDist ⊤ (discreteRing k R_star) (sphericalShell 2 R) <
      ENNReal.ofReal ε := by
    have htri := TauCeti.wassersteinEDist_triangle (X := EuclideanSpace ℝ (Fin 2))
      measurable_edist (le_top : (1 : ℝ≥0∞) ≤ ⊤)
      (discreteRing k R_star) (sphericalShell 2 R_star) (sphericalShell 2 R)
    have h1 := wassersteinEDist_top_discreteRing_sphericalShell_le (by omega : 1 ≤ k)
      hR_star_pos.le
    have h2 := wassersteinEDist_top_sphericalShell_le 2 R_star R
    have hsum_lt : 2 * Real.pi * R_star / k + |R_star - R| < ε := by linarith
    calc TauCeti.wassersteinEDist ⊤ (discreteRing k R_star) (sphericalShell 2 R)
        ≤ TauCeti.wassersteinEDist ⊤ (discreteRing k R_star) (sphericalShell 2 R_star) +
            TauCeti.wassersteinEDist ⊤ (sphericalShell 2 R_star) (sphericalShell 2 R) := htri
      _ ≤ ENNReal.ofReal (2 * Real.pi * R_star / k) + ENNReal.ofReal |R_star - R| :=
          add_le_add h1 h2
      _ = ENNReal.ofReal (2 * Real.pi * R_star / k + |R_star - R|) :=
          (ENNReal.ofReal_add (by positivity) (abs_nonneg _)).symm
      _ < ENNReal.ofReal ε := (ENNReal.ofReal_lt_ofReal_iff hε).mpr hsum_lt
  exact (TauCeti.wassersteinEDist_mono_exponent le_top (discreteRing k R_star)
    (sphericalShell 2 R)).trans_lt htop_lt

end ExampleSteadyStateRings

/-! ### Section 3: Non-minimality of discrete rings -/

section NonMinimality

/-- No translate `(discreteRing k r).map (· - a)` is spherically symmetric when `2 ≤ k` and
`r ≠ 0`. -/
theorem not_isSphericallySymmetric_translate_discreteRing {k : ℕ} (hk : 2 ≤ k)
    {r : ℝ} (hr : r ≠ 0) (a : EuclideanSpace ℝ (Fin 2)) :
    ¬ IsSphericallySymmetric ((discreteRing k r).map (· - a)) := by
  intro hss
  have hk_ne : k ≠ 0 := by omega
  let μ' := (discreteRing k r).map (· - a)
  have hfin_supp : μ'.support.Finite := by
    let S : Set (EuclideanSpace ℝ (Fin 2)) :=
      Set.range (fun m : Fin k ↦ discreteRingPoint k r m - a)
    have hsub : μ'.support ⊆ S := by
      refine Measure.support_subset_of_isClosed (Set.finite_range _).isClosed ?_
      rw [mem_ae_iff, Measure.map_apply (measurable_sub_const a)
        (Set.finite_range _).isClosed.measurableSet.compl]
      have hpre : (fun x ↦ x - a) ⁻¹' Sᶜ ⊆ (discreteRing k r).supportᶜ := by
        intro x hx hx_supp
        rw [support_discreteRing hk_ne] at hx_supp
        obtain ⟨m, rfl⟩ := hx_supp
        exact hx ⟨m, rfl⟩
      exact measure_mono_null hpre Measure.measure_compl_support
    exact (Set.finite_range _).subset hsub
  let p₀ := discreteRingPoint k r ⟨0, by omega⟩
  let p₁ := discreteRingPoint k r ⟨1, by omega⟩
  have hp₀_supp : p₀ ∈ (discreteRing k r).support := by
    rw [support_discreteRing hk_ne]; exact Set.mem_range_self _
  have hp₁_supp : p₁ ∈ (discreteRing k r).support := by
    rw [support_discreteRing hk_ne]; exact Set.mem_range_self _
  have hp_ne : p₀ ≠ p₁ := by
    intro heq
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq
    simp only [p₀, p₁, discreteRingPoint_apply_zero, Nat.cast_zero, mul_zero,
      zero_div, Real.cos_zero, mul_one, Nat.cast_one] at h0
    have hcos_eq : Real.cos (2 * Real.pi / k) = 1 :=
      mul_left_cancel₀ hr (by simpa using h0.symm)
    have hθ_pos : 0 < 2 * Real.pi / k := by positivity
    have hθ_le : 2 * Real.pi / k ≤ Real.pi := by
      rw [div_le_iff₀ (by positivity)]
      have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
      nlinarith [Real.pi_pos]
    have hcos_lt : Real.cos (2 * Real.pi / k) < 1 := by
      rw [← Real.cos_zero]
      exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hθ_pos.le, hθ_le⟩ hθ_pos
    exact hcos_lt.ne hcos_eq
  have hsub_supp : ∀ x ∈ (discreteRing k r).support, x - a ∈ μ'.support := by
    intro x hx
    rw [Measure.mem_support_iff_forall]
    intro U hU
    obtain ⟨V, hVU, hVopen, hVx⟩ := _root_.mem_nhds_iff.mp hU
    refine lt_of_lt_of_le ?_ (measure_mono hVU)
    rw [Measure.map_apply (measurable_sub_const a) hVopen.measurableSet]
    exact (Measure.mem_support_iff_forall x).mp hx _
      ((hVopen.preimage (continuous_id.sub continuous_const)).mem_nhds hVx)
  have hz_exists : ∃ z ∈ μ'.support, z ≠ 0 := by
    by_cases h0 : p₀ - a = 0
    · refine ⟨p₁ - a, hsub_supp p₁ hp₁_supp, fun h1 ↦ hp_ne ?_⟩
      exact sub_left_injective (h0.trans h1.symm)
    · exact ⟨p₀ - a, hsub_supp p₀ hp₀_supp, h0⟩
  obtain ⟨z, hz_supp, hz_ne⟩ := hz_exists
  have hrot_mem : ∀ θ : ℝ, planarRotFinTwo θ z ∈ μ'.support := by
    intro θ
    let R := planarRotFinTwo θ
    have hmap : μ'.map R = μ' := hss.map_eq R
    rw [← hmap, Measure.mem_support_iff_forall]
    intro U hU
    obtain ⟨V, hVU, hVopen, hVR⟩ := _root_.mem_nhds_iff.mp hU
    refine lt_of_lt_of_le ?_ (measure_mono hVU)
    rw [Measure.map_apply R.continuous.measurable hVopen.measurableSet]
    exact (Measure.mem_support_iff_forall z).mp hz_supp _
      ((hVopen.preimage R.continuous).mem_nhds hVR)
  have hinj : Set.InjOn (fun θ : ℝ ↦ planarRotFinTwo θ z) (Set.Icc 0 Real.pi) := by
    intro θ₁ hθ₁ θ₂ hθ₂ heq
    dsimp only at heq
    have hinner : ⟪planarRotFinTwo θ₁ z, z⟫ = ⟪planarRotFinTwo θ₂ z, z⟫ := by rw [heq]
    have hformula : ∀ θ : ℝ, ⟪planarRotFinTwo θ z, z⟫ = Real.cos θ * ‖z‖ ^ 2 := fun θ ↦ by
      rw [planarRotFinTwo_apply, EuclideanSpace.inner_eq_star_dotProduct,
        EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      simp only [dotProduct, Pi.star_apply, star_trivial, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      ring
    rw [hformula θ₁, hformula θ₂] at hinner
    have hz_sq : ‖z‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hz_ne)
    exact Real.strictAntiOn_cos.injOn hθ₁ hθ₂ (mul_right_cancel₀ hz_sq hinner)
  have hinf : ((fun θ : ℝ ↦ planarRotFinTwo θ z) '' Set.Icc 0 Real.pi).Infinite :=
    (Set.Icc_infinite Real.pi_pos).image hinj
  exact hinf (hfin_supp.subset (Set.image_subset_iff.mpr fun θ _ ↦ hrot_mem θ))

private lemma mem_support_dirac {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] (p : E) :
    p ∈ (Measure.dirac p).support :=
  (Measure.mem_support_iff_forall p).mpr fun _ hU ↦ by
    obtain ⟨V, hVU, hVo, hVp⟩ := _root_.mem_nhds_iff.mp hU
    refine lt_of_lt_of_le zero_lt_one ?_
    refine le_trans ?_ (measure_mono hVU)
    rw [Measure.dirac_apply' _ hVo.measurableSet, Set.indicator_of_mem hVp, Pi.one_apply]

private lemma not_isLocalMin_potentialConv_dirac {n : ℕ} [NeZero n] {α β : ℝ}
    (hβ : 0 < β) (hβα : β < α) (p : EuclideanSpace ℝ (Fin n)) :
    ¬ IsLocalMin (potentialConv (interactionKernel α β) (Measure.dirac p)) p := by
  intro hloc
  rw [IsLocalMin, IsMinFilter, eventually_iff_exists_mem] at hloc
  obtain ⟨U, hU, hle⟩ := hloc
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
  let t : ℝ := min (1 / 2) (ε / 2)
  have ht_pos : 0 < t := lt_min (by norm_num) (half_pos hε)
  have ht_lt : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
  let e₀ : EuclideanSpace ℝ (Fin n) :=
    EuclideanSpace.single ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩ 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  have hmem : p + t • e₀ ∈ U := by
    apply hball
    rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht_pos.le,
      he₀, mul_one]
    exact (min_le_right _ _).trans_lt (half_lt_self hε)
  have h0 := hle (p + t • e₀) hmem
  have hval : ∀ z : EuclideanSpace ℝ (Fin n),
      potentialConv (interactionKernel α β) (Measure.dirac p) z =
        ‖z - p‖ ^ α / α - ‖z - p‖ ^ β / β := fun z ↦ by
    rw [potentialConv_apply, integral_dirac]
    simp [interactionKernel_apply, powerKernel_apply]
  have hα : 0 < α := hβ.trans hβα
  rw [hval, hval, sub_self, norm_zero, Real.zero_rpow hα.ne', Real.zero_rpow hβ.ne',
    zero_div, zero_div, sub_zero, add_sub_cancel_left, norm_smul,
    Real.norm_of_nonneg ht_pos.le, he₀, mul_one] at h0
  have hpow_lt : t ^ (α - β) < 1 := Real.rpow_lt_one ht_pos.le ht_lt (sub_pos.mpr hβα)
  have hsplit : t ^ α = t ^ β * t ^ (α - β) := by rw [← Real.rpow_add ht_pos]; ring_nf
  have hlt : t ^ α / α < t ^ β / β := by
    rw [hsplit]
    have hdiv_lt : t ^ (α - β) / α < 1 / β :=
      (div_lt_div_iff_of_pos_right hα).mpr hpow_lt |>.trans (one_div_lt_one_div_of_lt hβ hβα)
    calc t ^ β * t ^ (α - β) / α = t ^ β * (t ^ (α - β) / α) := by ring
      _ < t ^ β * (1 / β) := mul_lt_mul_of_pos_left hdiv_lt (Real.rpow_pos_of_pos ht_pos β)
      _ = t ^ β / β := by ring
  linarith

/-- No discrete ring `discreteRing k r` is a `$d_\infty$`-local minimizer on `\cP_c(\mathbb{R}^2)`
when `2 ≤ α ≤ 4`, `0 < β ≤ 2`, `(α, β) ≠ (4, 2)`, `(α, β) ≠ (2, 2)`. -/
theorem not_isWInftyLocalMinimizer_discreteRing (k : ℕ) (r : ℝ) {α β : ℝ}
    (hα2 : 2 ≤ α) (hα4 : α ≤ 4) (hβ0 : 0 < β) (hβ2 : β ≤ 2)
    (hne42 : (α, β) ≠ (4, 2)) (hne22 : (α, β) ≠ (2, 2)) :
    ¬ IsWInftyLocalMinimizer (interactionKernel α β) {ν | HasCompactSupportMeasure ν}
      (discreteRing k r) := by
  have hβα : β < α := lt_of_le_of_ne (hβ2.trans hα2) fun h ↦
    hne22 (Prod.ext (le_antisymm (h ▸ hβ2) hα2) (le_antisymm hβ2 (h ▸ hα2)))
  intro hmin
  by_cases hr0 : r = 0
  · subst hr0
    rw [discreteRing_zero_radius] at hmin
    exact not_isLocalMin_potentialConv_dirac hβ0 hβα 0
      (hmin.isLocalMin_potentialConv hβ0 hβα 0 (mem_support_dirac 0))
  · by_cases hk2 : 2 ≤ k
    · exact not_isSphericallySymmetric_translate_discreteRing hk2 hr0 _
        (isSphericallySymmetric_centered_of_isWInftyLocalMinimizer (n := 2) (by norm_num)
          hα2 hα4 hβ0 hβ2 hne42 hne22 hmin)
    · have hk_cases : k = 0 ∨ k = 1 := by omega
      rcases hk_cases with rfl | rfl
      · rw [discreteRing_zero] at hmin
        exact not_isLocalMin_potentialConv_dirac hβ0 hβα 0
          (hmin.isLocalMin_potentialConv hβ0 hβα 0 (mem_support_dirac 0))
      · have hdir : discreteRing 1 r = Measure.dirac (discreteRingPoint 1 r 0) := by
          rw [discreteRing_of_ne_zero one_ne_zero]
          simp
        rw [hdir] at hmin
        exact not_isLocalMin_potentialConv_dirac hβ0 hβα (discreteRingPoint 1 r 0)
          (hmin.isLocalMin_potentialConv hβ0 hβα _ (mem_support_dirac _))

/-- No discrete ring `discreteRing k r` is a global minimizer over probability measures on `ℝ²`
when `2 ≤ α ≤ 4`, `0 < β ≤ 2`, `(α, β) ≠ (4, 2)`, `(α, β) ≠ (2, 2)`. -/
theorem not_isGlobalMinimizer_discreteRing (k : ℕ) (r : ℝ) {α β : ℝ}
    (hα2 : 2 ≤ α) (hα4 : α ≤ 4) (hβ0 : 0 < β) (hβ2 : β ≤ 2)
    (hne42 : (α, β) ≠ (4, 2)) (hne22 : (α, β) ≠ (2, 2)) :
    ¬ IsGlobalMinimizer (interactionKernel α β) {ν | IsProbabilityMeasure ν}
      (discreteRing k r) := fun hmin ↦
  not_isWInftyLocalMinimizer_discreteRing k r hα2 hα4 hβ0 hβ2 hne42 hne22
    ((hmin.mono (S' := {ν | HasCompactSupportMeasure ν}) (fun _ hc ↦ hc.isProbabilityMeasure)
      (hasCompactSupportMeasure_discreteRing k r)).isWInftyLocalMinimizer)

/-- Non-minimizing steady states near a steady-state shell: for `2 ≤ α ≤ 4`, `1 < β ≤ 2`
with `(α, β) ≠ (4, 2)` and `(α, β) ≠ (2, 2)`, whenever `sphericalShell 2 R` (`R > 0`) is a steady
state, discrete rings provide non-minimizing steady states arbitrarily `d_p`-close (`1 ≤ p ≤ ∞`)
to `sphericalShell 2 R`. -/
theorem exists_discreteRing_isSteadyState_near_globalMinimizer {α β R ε : ℝ}
    (hα2 : 2 ≤ α) (hα4 : α ≤ 4) (hβ1 : 1 < β) (hβ2 : β ≤ 2)
    (hne42 : (α, β) ≠ (4, 2)) (hne22 : (α, β) ≠ (2, 2))
    (hR : 0 < R) (hss : IsSteadyState 2 α β (sphericalShell 2 R)) (hε : 0 < ε) :
    ∃ k : ℕ, 2 ≤ k ∧ ∃ R_star : ℝ, 0 < R_star ∧ |R_star - R| < ε / 2 ∧
      IsSteadyState 2 α β (discreteRing k R_star) ∧
      ¬ IsWInftyLocalMinimizer (interactionKernel α β) {ν | HasCompactSupportMeasure ν}
          (discreteRing k R_star) ∧
      ¬ IsGlobalMinimizer (interactionKernel α β) {ν | IsProbabilityMeasure ν}
          (discreteRing k R_star) ∧
      ∀ p : ℝ≥0∞, 1 ≤ p →
        TauCeti.wassersteinEDist p (discreteRing k R_star) (sphericalShell 2 R) <
          ENNReal.ofReal ε := by
  have hβ0 : 0 < β := zero_lt_one.trans hβ1
  have hβα : β < α := lt_of_le_of_ne (hβ2.trans hα2) fun h ↦
    hne22 (Prod.ext (le_antisymm (h ▸ hβ2) hα2) (le_antisymm hβ2 (h ▸ hα2)))
  obtain ⟨k, hk, R_star, hR_star, hdiff, hss_ring, hdist⟩ :=
    exists_discreteRing_isSteadyState_near_sphericalShell hβ1 hβα hR hss hε
  exact ⟨k, hk, R_star, hR_star, hdiff, hss_ring,
    not_isWInftyLocalMinimizer_discreteRing k R_star hα2 hα4 hβ0 hβ2 hne42 hne22,
    not_isGlobalMinimizer_discreteRing k R_star hα2 hα4 hβ0 hβ2 hne42 hne22, hdist⟩

/-- Non-minimizing steady states near any `$d_\infty$`-local minimizing spherical shell:
whenever `sphericalShell 2 R` (`R > 0`) is a `$d_\infty$`-local minimizer on `\cP_c(\mathbb{R}^2)`
for `2 ≤ α ≤ 4`, `1 < β ≤ 2`, `(α, β) ≠ (4, 2), (2, 2)`, there exist non-minimizing discrete-ring
steady states arbitrarily `d_p`-close (`1 ≤ p ≤ ∞`) to `sphericalShell 2 R`. -/
theorem exists_discreteRing_isSteadyState_near_wInftyLocalMinimizer_shell {α β R ε : ℝ}
    (hα2 : 2 ≤ α) (hα4 : α ≤ 4) (hβ1 : 1 < β) (hβ2 : β ≤ 2)
    (hne42 : (α, β) ≠ (4, 2)) (hne22 : (α, β) ≠ (2, 2))
    (hR : 0 < R)
    (hmin : IsWInftyLocalMinimizer (interactionKernel α β) {ν | HasCompactSupportMeasure ν}
      (sphericalShell 2 R))
    (hε : 0 < ε) :
    ∃ k : ℕ, 2 ≤ k ∧ ∃ R_star : ℝ, 0 < R_star ∧ |R_star - R| < ε / 2 ∧
      IsSteadyState 2 α β (discreteRing k R_star) ∧
      ¬ IsWInftyLocalMinimizer (interactionKernel α β) {ν | HasCompactSupportMeasure ν}
          (discreteRing k R_star) ∧
      ¬ IsGlobalMinimizer (interactionKernel α β) {ν | IsProbabilityMeasure ν}
          (discreteRing k R_star) ∧
      ∀ p : ℝ≥0∞, 1 ≤ p →
        TauCeti.wassersteinEDist p (discreteRing k R_star) (sphericalShell 2 R) <
          ENNReal.ofReal ε := by
  have hβα : β < α := lt_of_le_of_ne (hβ2.trans hα2) fun h ↦
    hne22 (Prod.ext (le_antisymm (h ▸ hβ2) hα2) (le_antisymm hβ2 (h ▸ hα2)))
  exact exists_discreteRing_isSteadyState_near_globalMinimizer hα2 hα4 hβ1 hβ2 hne42 hne22
    hR (hmin.isSteadyState hβ1 hβα) hε

end NonMinimality

end Papers.arxiv_2107_11718
