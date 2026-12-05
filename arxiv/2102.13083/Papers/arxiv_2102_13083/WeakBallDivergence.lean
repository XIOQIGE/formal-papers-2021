module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Lahoucine Hobbad, Éric Marchand, and Idir Ouassou, "On shrinkage estimation of a spherically
symmetric distribution for balanced loss functions", arXiv:2102.13083,
https://arxiv.org/abs/2102.13083. Original paper copyright (c) 2021 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2102_13083.BallDivergence
public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Distribution.DuBoisReymond
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence
import TauCeti.Analysis.Sobolev.WeakDeriv.Translation
import TauCeti.MeasureTheory.Constructions.HaarToSphere
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Weak Ball Divergence Theorem (Lemma A.3)

This module formalizes the Sobolev / weak-derivative ball divergence theorem and Lemma A.3
(`` from Fourdrinier, Strawderman, and Wells 2018) for weakly differentiable vector
fields `g : E → E` with weak derivative `G : E → E →L[ℝ] E` on a finite-dimensional real inner
product space `E`.

## Main declarations

* `Papers.arxiv_2102_13083.ae_eq_sphereAverage_inner_eq_ballAverage_weakDiv`: for a.e. `r > 0`,
  the spherical average of `⟪r • u, g (θ + r • u)⟫` equals `(r ^ 2 / dim_ℝ E)` times the uniform
  ball average of `tr (G y)` on `ball θ r`.
* `Papers.arxiv_2102_13083.integral_inner_sub_eq_radial_ballAverage_weakDiv`: Lemma A.3
  (``) for weakly differentiable vector fields `g : E → E`.

## Source correspondence

* `manuscrit.tex`: `` (Appendix Lemma A.3,
  lines 574–581).

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2102_13083

open ProbabilityTheory

open InnerProductSpace MeasureTheory Metric Set Filter Topology TopologicalSpace
open scoped ContDiff Distributions Gradient RealInnerProductSpace

section WeakBallDivergence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [MeasurableSpace E] [BorelSpace E] in
/-- Radial test function `x ↦ φ ‖x‖` for a smooth `φ` compactly supported in `(0, R)` is
smooth and compactly supported on `E`. -/
private lemma radial_bump_contDiff_and_compactSupport {R : ℝ} {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hφs : tsupport φ ⊆ Ioo 0 R) :
    ContDiff ℝ ∞ (fun x : E ↦ φ ‖x‖) ∧ HasCompactSupport (fun x : E ↦ φ ‖x‖) ∧
      ∀ x : E, x ≠ 0 → ∇ (fun y : E ↦ φ ‖y‖) x = (deriv φ ‖x‖ / ‖x‖) • x := by
  have hφ0 : φ =ᶠ[𝓝 0] 0 := notMem_tsupport_iff_eventuallyEq.mp fun h ↦ (hφs h).1.ne rfl
  have hχ_cd : ContDiff ℝ ∞ (fun x : E ↦ φ ‖x‖) := by
    rw [contDiff_iff_contDiffAt]
    intro x
    rcases eq_or_ne x 0 with rfl | hx
    · exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
        ((continuous_norm.tendsto' 0 0 norm_zero).eventually hφ0)
    · exact hφ.contDiffAt.comp x (contDiffAt_norm ℝ hx)
  have hχ_supp : HasCompactSupport (fun x : E ↦ φ ‖x‖) := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E) (max R 0)) ?_
    intro x hx
    rw [mem_closedBall_zero_iff]
    exact (hφs (subset_tsupport φ (Function.mem_support.mp hx))).2.le.trans (le_max_left R 0)
  have hgrad : ∀ x : E, x ≠ 0 → ∇ (fun y : E ↦ φ ‖y‖) x = (deriv φ ‖x‖ / ‖x‖) • x := by
    intro x hx
    have hnorm_sq : HasFDerivAt (fun y : E ↦ √(‖y‖ ^ 2)) (‖x‖⁻¹ • innerSL ℝ x) x := by
      have hs := ((hasStrictFDerivAt_norm_sq x).hasFDerivAt).sqrt
        (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx))
      refine hs.congr_fderiv ?_
      ext y
      simp only [Real.sqrt_sq (norm_nonneg x), smul_apply, innerSL_apply_apply,
        nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul, one_div, mul_inv_rev]
      field_simp [norm_ne_zero_iff.mpr hx]
    rw [show (fun y : E ↦ √(‖y‖ ^ 2)) = (norm : E → ℝ) from
      funext fun y ↦ Real.sqrt_sq (norm_nonneg y)] at hnorm_sq
    have hcomp := (hφ.differentiable (by simp) ‖x‖).hasDerivAt.comp_hasFDerivAt x hnorm_sq
    change HasFDerivAt (fun y : E ↦ φ ‖y‖) (deriv φ ‖x‖ • ‖x‖⁻¹ • innerSL ℝ x) x at hcomp
    apply ext_inner_right ℝ; intro y
    rw [inner_gradient_left, hcomp.fderiv, smul_apply, smul_apply, innerSL_apply_apply,
      real_inner_smul_left, smul_eq_mul, smul_eq_mul, div_eq_mul_inv, mul_assoc]
  exact ⟨hχ_cd, hχ_supp, hgrad⟩

omit [MeasurableSpace E] [BorelSpace E] in
/-- Integral of `s ^ (dim_ℝ E - 1)` over `(0, r)` equals `r ^ dim_ℝ E / dim_ℝ E`. -/
private lemma integral_Ioo_pow_finrank_sub_one' [Nontrivial E] {r : ℝ} (hr : 0 < r) :
    ∫ s in Ioo (0 : ℝ) r, s ^ (Module.finrank ℝ E - 1) =
      r ^ Module.finrank ℝ E / Module.finrank ℝ E := by
  set d := Module.finrank ℝ E
  have hd : 1 ≤ d := Module.finrank_pos
  have hd_cast : ((d - 1 : ℕ) : ℝ) + 1 = d := by exact_mod_cast Nat.sub_add_cancel hd
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hr.le, integral_pow,
    zero_pow (Nat.succ_ne_zero _), sub_zero, Nat.sub_add_cancel hd, hd_cast]

omit [MeasurableSpace E] [BorelSpace E] in
/-- Trace of a continuous linear endomorphism `L : E →L[ℝ] E` expressed as a finite sum in the
standard orthonormal basis. -/
private lemma trace_clm_eq_sum_stdOrthonormalBasis (L : E →L[ℝ] E) :
    LinearMap.trace ℝ E (L : E →ₗ[ℝ] E) =
      ∑ i, ⟪(L : E →ₗ[ℝ] E) (stdOrthonormalBasis ℝ E i), stdOrthonormalBasis ℝ E i⟫_ℝ := by
  rw [LinearMap.trace_eq_sum_inner (L : E →ₗ[ℝ] E) (stdOrthonormalBasis ℝ E)]
  exact Finset.sum_congr rfl fun i _ ↦ real_inner_comm _ _

/-- Pairing a locally integrable vector field with a continuous compactly supported vector field
is integrable. -/
private lemma integrable_inner_of_continuous_hasCompactSupport
    {g v : E → E} (hg : LocallyIntegrable g (volume : Measure E))
    (hv : Continuous v) (hvc : HasCompactSupport v) :
    Integrable (fun x ↦ ⟪v x, g x⟫_ℝ) (volume : Measure E) := by
  classical
  let K := tsupport v
  have hK : IsCompact K := hvc
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hv.continuousOn
  have hgK : Integrable (K.indicator fun x ↦ C * ‖g x‖) (volume : Measure E) := by
    rw [integrable_indicator_iff hK.measurableSet]
    exact (hg.integrableOn_isCompact hK).norm.const_mul C
  refine hgK.mono' (hv.aestronglyMeasurable.inner hg.aestronglyMeasurable) (ae_of_all _ fun x ↦ ?_)
  by_cases hx : x ∈ K
  · rw [indicator_of_mem hx, Real.norm_eq_abs]
    exact (abs_real_inner_le_norm (v x) (g x)).trans
      (mul_le_mul_of_nonneg_right (hC x hx) (norm_nonneg _))
  · have h0 : v x = 0 := image_eq_zero_of_notMem_tsupport hx
    rw [indicator_of_notMem hx, h0, inner_zero_left, norm_zero]

/-- **Weak Ball Divergence Theorem (a.e. radius form, ``)**: for a weakly
differentiable vector field `g : E → E` with weak derivative `G : E → E →L[ℝ] E` on `E` and any
center `θ : E`, for Lebesgue-almost every `r > 0`, the spherical average of `⟪r • u, g (θ + r • u)⟫`
equals `(r ^ 2 / dim_ℝ E)` times the uniform ball average of `tr (G y)` on `ball θ r`. -/
theorem ae_eq_sphereAverage_inner_eq_ballAverage_weakDiv [Nontrivial E]
    {g : E → E} {G : E → E →L[ℝ] E} (hg : TauCeti.HasWeakFDerivOn (volume : Measure E) ⊤ g G)
    (θ : E) :
    ∀ᵐ r ∂(volume : Measure ℝ).restrict (Ioi 0),
      ∫ u : sphere (0 : E) 1, ⟪r • (u : E), g (θ + r • (u : E))⟫_ℝ
          ∂TauCeti.Probability.uniformSphereMeasure E =
        (r ^ 2 / (Module.finrank ℝ E : ℝ)) *
          ∫ y, LinearMap.trace ℝ E (G y : E →ₗ[ℝ] E)
            ∂TauCeti.Probability.uniformBallMeasure θ r := by
  classical
  suffices h0 : ∀ (g' : E → E) (G' : E → E →L[ℝ] E),
      TauCeti.HasWeakFDerivOn (volume : Measure E) ⊤ g' G' →
      ∀ᵐ r ∂(volume : Measure ℝ).restrict (Ioi 0),
        ∫ u : sphere (0 : E) 1, ⟪r • (u : E), g' (r • (u : E))⟫_ℝ
            ∂TauCeti.Probability.uniformSphereMeasure E =
          (r ^ 2 / (Module.finrank ℝ E : ℝ)) *
            ∫ y, LinearMap.trace ℝ E (G' y : E →ₗ[ℝ] E)
              ∂TauCeti.Probability.uniformBallMeasure 0 r by
    have htr : TauCeti.HasWeakFDerivOn (volume : Measure E) ⊤
        (fun y ↦ g (θ + y)) (fun y ↦ G (θ + y)) := by
      have hcomp := hg.comp_add_right (V := (⊤ : Opens E)) (h := θ) (fun _ _ ↦ mem_univ _)
      simpa only [add_comm _ θ] using hcomp
    filter_upwards [h0 (fun y ↦ g (θ + y)) (fun y ↦ G (θ + y)) htr,
      ae_restrict_mem measurableSet_Ioi] with r hr (hr_pos : 0 < r)
    rw [hr]
    congr 1
    have hloc_G : LocallyIntegrable G (volume : Measure E) := by
      simpa only [Opens.coe_top, locallyIntegrableOn_univ] using hg.locallyIntegrableOn_deriv
    have htr_meas : AEStronglyMeasurable
        (fun y : E ↦ LinearMap.trace ℝ E (G y : E →ₗ[ℝ] E)) (volume : Measure E) := by
      simp_rw [trace_clm_eq_sum_stdOrthonormalBasis]
      refine Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦ ?_
      have hGi : AEStronglyMeasurable (fun y : E ↦ G y (stdOrthonormalBasis ℝ E i))
          (volume : Measure E) :=
        ((ContinuousLinearMap.apply ℝ E (stdOrthonormalBasis ℝ E i)).continuous
          |>.comp_aestronglyMeasurable hloc_G.aestronglyMeasurable)
      exact hGi.inner aestronglyMeasurable_const
    have htr_meas_ball : AEStronglyMeasurable
        (fun y : E ↦ LinearMap.trace ℝ E (G y : E →ₗ[ℝ] E))
        (TauCeti.Probability.uniformBallMeasure θ r) :=
      htr_meas.mono_ac (TauCeti.Probability.uniformBallMeasure_absolutelyContinuous hr_pos.ne')
    rw [TauCeti.Probability.uniformBallMeasure_eq_map_const_add θ r] at htr_meas_ball ⊢
    exact (integral_map (by fun_prop : Continuous fun x : E ↦ θ + x).aemeasurable
      htr_meas_ball).symm
  clear g G hg θ
  intro g G hg
  set d := Module.finrank ℝ E
  have hd_pos : 1 ≤ d := Module.finrank_pos
  have hd_real : (0 : ℝ) < d := Nat.cast_pos.mpr hd_pos
  have hsph_pos : (volume : Measure E).toSphere.real univ ≠ 0 := by
    have : NeZero (volume : Measure E).toSphere := ⟨(volume : Measure E).toSphere_ne_zero⟩
    exact measureReal_univ_ne_zero
  have hg_loc : LocallyIntegrable g (volume : Measure E) := by
    simpa only [Opens.coe_top, locallyIntegrableOn_univ] using hg.locallyIntegrableOn
  have hG_loc : LocallyIntegrable G (volume : Measure E) := by
    simpa only [Opens.coe_top, locallyIntegrableOn_univ] using hg.locallyIntegrableOn_deriv
  have htr_loc : LocallyIntegrable
      (fun x : E ↦ LinearMap.trace ℝ E (G x : E →ₗ[ℝ] E)) (volume : Measure E) := by
    simp_rw [trace_clm_eq_sum_stdOrthonormalBasis]
    refine locallyIntegrable_finsetSum Finset.univ fun i _ ↦ ?_
    have hGi_loc : LocallyIntegrable (fun x : E ↦ G x (stdOrthonormalBasis ℝ E i))
        (volume : Measure E) :=
      locallyIntegrableOn_univ.mp
        ((ContinuousLinearMap.apply ℝ E (stdOrthonormalBasis ℝ E i)).locallyIntegrableOn_comp
          (hG_loc.locallyIntegrableOn univ))
    exact hGi_loc.inner_const _
  set F : ℝ → ℝ := fun s ↦ s ^ (d - 1) *
    ∫ u : sphere (0 : E) 1, ⟪(u : E), g (s • (u : E))⟫_ℝ ∂(volume : Measure E).toSphere
  set h : ℝ → ℝ := fun s ↦ s ^ (d - 1) *
    ∫ u : sphere (0 : E) 1, LinearMap.trace ℝ E (G (s • (u : E)) : E →ₗ[ℝ] E)
      ∂(volume : Measure E).toSphere
  set H : ℝ → ℝ := fun s ↦ ∫ t in (0 : ℝ)..s, h t
  have hball_tr : ∀ R : ℝ,
      IntegrableOn (fun x : E ↦ LinearMap.trace ℝ E (G x : E →ₗ[ℝ] E))
        (ball (0 : E) R) volume := fun R ↦
    (htr_loc.integrableOn_isCompact (isCompact_closedBall 0 R)).mono_set ball_subset_closedBall
  have hball_g : ∀ R : ℝ, IntegrableOn g (ball (0 : E) R) volume := fun R ↦
    (hg_loc.integrableOn_isCompact (isCompact_closedBall 0 R)).mono_set ball_subset_closedBall
  have hh_int : ∀ R : ℝ, IntegrableOn h (Ioc 0 R) volume := by
    intro R
    have heq : EqOn h (fun s : ℝ ↦ s ^ (d - 1) •
        ∫ u : sphere (0 : E) 1,
          LinearMap.trace ℝ E (G (s • (u : E)) : E →ₗ[ℝ] E)
          ∂(volume : Measure E).toSphere) (Ioo 0 R) := fun s _ ↦ rfl
    have hset : IntegrableOn (fun s : ℝ ↦ s ^ (d - 1) •
        ∫ u : sphere (0 : E) 1,
          LinearMap.trace ℝ E (G (s • (u : E)) : E →ₗ[ℝ] E)
          ∂(volume : Measure E).toSphere) (Ioo 0 R) volume := by
      have hprod := (TauCeti.integrable_and_integral_eq_integral_prod_toSphere
        ((ball (0 : E) R).indicator fun x : E ↦ LinearMap.trace ℝ E (G x : E →ₗ[ℝ] E))
        ((hball_tr R).integrable_indicator measurableSet_ball)).1
      have hleft := hprod.swap.integral_prod_left
      rw [Measure.volumeIoiPow, integrable_withDensity_iff (by fun_prop)
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at hleft
      have hsub : Integrable (fun s : Ioi (0 : ℝ) ↦
          ((s : ℝ) ^ (d - 1)) • ∫ u : sphere (0 : E) 1,
            ((ball (0 : E) R).indicator fun x : E ↦ LinearMap.trace ℝ E (G x : E →ₗ[ℝ] E))
              ((s : ℝ) • (u : E)) ∂(volume : Measure E).toSphere)
          (Measure.comap Subtype.val volume) := by
        refine hleft.congr (ae_of_all _ fun s ↦ ?_)
        have hs0 : 0 ≤ (s : ℝ) := s.2.le
        dsimp only [Function.comp_def, Prod.swap]
        rw [smul_eq_mul, ENNReal.toReal_ofReal (pow_nonneg hs0 _), mul_comm]
      have hsub' : IntegrableOn (fun s : ℝ ↦
          s ^ (d - 1) • ∫ u : sphere (0 : E) 1,
            ((ball (0 : E) R).indicator fun x : E ↦ LinearMap.trace ℝ E (G x : E →ₗ[ℝ] E))
              (s • (u : E)) ∂(volume : Measure E).toSphere) (Ioi 0) volume :=
        (integrableOn_iff_comap_subtypeVal measurableSet_Ioi).mpr hsub
      refine (hsub'.mono_set Ioo_subset_Ioi_self).congr_fun (fun s hs ↦ ?_) measurableSet_Ioo
      have hmem : ∀ u : sphere (0 : E) 1, s • (u : E) ∈ ball (0 : E) R := fun u ↦ by
        rw [mem_ball_zero_iff, norm_smul, norm_eq_of_mem_sphere u, mul_one,
          Real.norm_of_nonneg hs.1.le]
        exact hs.2
      simp_rw [indicator_of_mem (hmem _)]
    rw [integrableOn_Ioc_iff_integrableOn_Ioo]
    exact hset.congr_fun (fun s hs ↦ (heq hs).symm) measurableSet_Ioo
  have hF_int : ∀ R : ℝ, IntegrableOn F (Ioo 0 R) volume := by
    intro R
    have hball_inner : IntegrableOn (fun x : E ↦
        ⟪if x = 0 then (0 : E) else ‖x‖⁻¹ • x, g x⟫_ℝ) (ball (0 : E) R) volume := by
      refine Integrable.mono'
        (show Integrable (fun x ↦ ‖g x‖) (volume.restrict (ball (0 : E) R)) from
          (hball_g R).norm)
        ?_ (ae_of_all _ fun x ↦ ?_)
      · refine ((Measurable.ite (measurableSet_singleton 0) measurable_const
          (measurable_norm.inv.smul measurable_id)).aestronglyMeasurable).inner
          (hball_g R).aestronglyMeasurable
      · rcases eq_or_ne x 0 with rfl | hx
        · simp
        · have hnorm_dir : ‖‖x‖⁻¹ • x‖ = 1 := by
            rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hx]
          simpa using (abs_real_inner_le_norm (‖x‖⁻¹ • x) (g x)).trans
            (by rw [hnorm_dir, one_mul])
    have hprod := (TauCeti.integrable_and_integral_eq_integral_prod_toSphere
      ((ball (0 : E) R).indicator fun x : E ↦
        ⟪if x = 0 then (0 : E) else ‖x‖⁻¹ • x, g x⟫_ℝ)
      (hball_inner.integrable_indicator measurableSet_ball)).1
    have hleft := hprod.swap.integral_prod_left
    rw [Measure.volumeIoiPow, integrable_withDensity_iff (by fun_prop)
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at hleft
    have hsub : Integrable (fun s : Ioi (0 : ℝ) ↦
        ((s : ℝ) ^ (d - 1)) * ∫ u : sphere (0 : E) 1,
          ((ball (0 : E) R).indicator fun x : E ↦
            ⟪if x = 0 then (0 : E) else ‖x‖⁻¹ • x, g x⟫_ℝ)
            ((s : ℝ) • (u : E)) ∂(volume : Measure E).toSphere)
        (Measure.comap Subtype.val volume) := by
      refine hleft.congr (ae_of_all _ fun s ↦ ?_)
      have hs0 : 0 ≤ (s : ℝ) := s.2.le
      dsimp only [Function.comp_def, Prod.swap]
      rw [ENNReal.toReal_ofReal (pow_nonneg hs0 _), mul_comm]
    have hsub' : IntegrableOn (fun s : ℝ ↦
        s ^ (d - 1) * ∫ u : sphere (0 : E) 1,
          ((ball (0 : E) R).indicator fun x : E ↦
            ⟪if x = 0 then (0 : E) else ‖x‖⁻¹ • x, g x⟫_ℝ)
            (s • (u : E)) ∂(volume : Measure E).toSphere) (Ioi 0) volume :=
      (integrableOn_iff_comap_subtypeVal measurableSet_Ioi).mpr hsub
    refine (hsub'.mono_set Ioo_subset_Ioi_self).congr_fun (fun s hs ↦ ?_) measurableSet_Ioo
    have hmem : ∀ u : sphere (0 : E) 1, s • (u : E) ∈ ball (0 : E) R := fun u ↦ by
      rw [mem_ball_zero_iff, norm_smul, norm_eq_of_mem_sphere u, mul_one,
        Real.norm_of_nonneg hs.1.le]
      exact hs.2
    have hdir : ∀ u : sphere (0 : E) 1,
        (if s • (u : E) = 0 then (0 : E) else ‖s • (u : E)‖⁻¹ • (s • (u : E))) = (u : E) := by
      intro u
      have hne : s • (u : E) ≠ 0 := smul_ne_zero hs.1.ne' (ne_zero_of_mem_sphere one_ne_zero u)
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne), norm_smul, norm_eq_of_mem_sphere u, mul_one,
        Real.norm_of_nonneg hs.1.le, inv_smul_smul₀ hs.1.ne']
    simp_rw [indicator_of_mem (hmem _), hdir]
    rfl
  have hH_contOn : ∀ R : ℝ, 0 < R → ContinuousOn H (Icc 0 R) := by
    intro R hR
    have hint_Icc : IntegrableOn h (Icc 0 R) volume :=
      (integrableOn_Icc_iff_integrableOn_Ioc).mpr (hh_int R)
    have hprim := intervalIntegral.continuousOn_primitive_interval
      (uIcc_of_le hR.le ▸ hint_Icc)
    simpa only [H, uIcc_of_le hR.le] using hprim
  have hconst_Ioo : ∀ R : ℝ, 0 < R → ∀ φ : ℝ → ℝ,
      ContDiff ℝ ∞ φ → tsupport φ ⊆ Ioo 0 R →
      ∫ s, deriv φ s • (F s - H s) = 0 := by
    intro R hR φ hφ hφs
    obtain ⟨hχ_cd, hχ_supp, hχ_grad⟩ :=
      radial_bump_contDiff_and_compactSupport (E := E) hφ hφs
    set χ : E → ℝ := fun x ↦ φ ‖x‖
    let ψ_test : 𝓓((⊤ : Opens E), ℝ) := ⟨χ, hχ_cd, hχ_supp, fun _ _ ↦ mem_univ _⟩
    have hibp_weak := hg.integral_inner_gradient_eq_neg_integral_smul_trace ψ_test
    change ∫ x, ⟪∇ χ x, g x⟫_ℝ =
        -∫ x, χ x * LinearMap.trace ℝ E (G x : E →ₗ[ℝ] E) at hibp_weak
    have hi1 : Integrable (fun x ↦ χ x * LinearMap.trace ℝ E (G x : E →ₗ[ℝ] E)) volume :=
      (ψ_test.integrable_smul (htr_loc.locallyIntegrableOn _)).congr
        (ae_of_all _ fun _ ↦ smul_eq_mul _ _)
    have hgrad_cont : Continuous (∇ χ) :=
      (InnerProductSpace.toDual ℝ E).symm.continuous.comp (hχ_cd.continuous_fderiv (by simp))
    have hgrad_supp : HasCompactSupport (∇ χ) := (hχ_supp.fderiv ℝ).comp_left (map_zero _)
    have hi2 : Integrable (fun x ↦ ⟪∇ χ x, g x⟫_ℝ) volume :=
      integrable_inner_of_continuous_hasCompactSupport hg_loc hgrad_cont hgrad_supp
    have hp1 : ∫ x, χ x * LinearMap.trace ℝ E (G x : E →ₗ[ℝ] E) =
        ∫ s in Ioo 0 R, φ s * h s := by
      rw [TauCeti.integral_eq_integral_Ioi_integral_toSphere _ hi1]
      have hinner : ∀ s ∈ Ioi (0 : ℝ), s ^ (d - 1) • ∫ u : sphere (0 : E) 1,
          χ (s • (u : E)) * LinearMap.trace ℝ E (G (s • (u : E)) : E →ₗ[ℝ] E)
          ∂(volume : Measure E).toSphere =
          (Ioo 0 R).indicator (fun s ↦ φ s * h s) s := by
        intro s (hs : 0 < s)
        have hnorm : ∀ u : sphere (0 : E) 1, ‖s • (u : E)‖ = s := fun u ↦ by
          rw [norm_smul, norm_eq_of_mem_sphere u, mul_one, Real.norm_of_nonneg hs.le]
        by_cases hsR : s < R
        · rw [indicator_of_mem (⟨hs, hsR⟩ : s ∈ Ioo 0 R)]
          simp_rw [χ, hnorm, integral_const_mul, smul_eq_mul, h]
          ring
        · rw [indicator_of_notMem (fun h' : s ∈ Ioo 0 R ↦ hsR h'.2)]
          have hφ0 : φ s = 0 := image_eq_zero_of_notMem_tsupport fun h' ↦ hsR (hφs h').2
          simp [χ, hnorm, hφ0]
      rw [setIntegral_congr_fun measurableSet_Ioi hinner,
        setIntegral_indicator measurableSet_Ioo, Ioi_inter_Ioo, max_self]
    have hp2 : ∫ x, ⟪∇ χ x, g x⟫_ℝ = ∫ s in Ioo 0 R, deriv φ s * F s := by
      rw [TauCeti.integral_eq_integral_Ioi_integral_toSphere _ hi2]
      have hinner : ∀ s ∈ Ioi (0 : ℝ), s ^ (d - 1) • ∫ u : sphere (0 : E) 1,
          ⟪∇ χ (s • (u : E)), g (s • (u : E))⟫_ℝ ∂(volume : Measure E).toSphere =
          (Ioo 0 R).indicator (fun s ↦ deriv φ s * F s) s := by
        intro s (hs : 0 < s)
        have hnorm : ∀ u : sphere (0 : E) 1, ‖s • (u : E)‖ = s := fun u ↦ by
          rw [norm_smul, norm_eq_of_mem_sphere u, mul_one, Real.norm_of_nonneg hs.le]
        by_cases hsR : s < R
        · rw [indicator_of_mem (⟨hs, hsR⟩ : s ∈ Ioo 0 R)]
          have hgr : ∀ u : sphere (0 : E) 1,
              ⟪∇ χ (s • (u : E)), g (s • (u : E))⟫_ℝ =
                deriv φ s * ⟪(u : E), g (s • (u : E))⟫_ℝ := fun u ↦ by
            rw [hχ_grad _ (smul_ne_zero hs.ne' (ne_zero_of_mem_sphere one_ne_zero u)), hnorm u,
              smul_smul, div_mul_cancel₀ _ hs.ne', real_inner_smul_left]
          simp_rw [hgr, integral_const_mul, smul_eq_mul, F]
          ring
        · rw [indicator_of_notMem (fun h' : s ∈ Ioo 0 R ↦ hsR h'.2)]
          have hφ'0 : deriv φ s = 0 :=
            image_eq_zero_of_notMem_tsupport fun h' ↦ hsR (hφs (tsupport_deriv_subset h')).2
          have hgr0 : ∀ u : sphere (0 : E) 1, ∇ χ (s • (u : E)) = 0 := fun u ↦ by
            rw [hχ_grad _ (smul_ne_zero hs.ne' (ne_zero_of_mem_sphere one_ne_zero u)), hnorm u,
              hφ'0, zero_div, zero_smul]
          simp [hgr0]
      rw [setIntegral_congr_fun measurableSet_Ioi hinner,
        setIntegral_indicator measurableSet_Ioo, Ioi_inter_Ioo, max_self]
    have hibp_fubini : ∫ s in Ioo 0 R, deriv φ s * H s = -∫ s in Ioo 0 R, φ s * h s := by
      let A : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 < p.1}
      have hA_meas : MeasurableSet A := measurableSet_lt measurable_snd measurable_fst
      let K : ℝ × ℝ → ℝ := A.indicator fun p ↦ deriv φ p.1 * h p.2
      have hK_int : IntegrableOn K (Ioo 0 R ×ˢ Ioo 0 R) (volume.prod volume) := by
        have h1 : IntegrableOn (deriv φ) (Ioo 0 R) volume :=
          (hφ.continuous_deriv (by simp)).continuousOn.integrableOn_Icc.mono_set
            Ioo_subset_Icc_self
        have h2 : IntegrableOn h (Ioo 0 R) volume :=
          (integrableOn_Ioc_iff_integrableOn_Ioo).mp (hh_int R)
        have hmul : IntegrableOn (fun p : ℝ × ℝ ↦ deriv φ p.1 * h p.2)
            (Ioo 0 R ×ˢ Ioo 0 R) (volume.prod volume) := by
          have hm := h1.integrable.mul_prod h2.integrable
          rwa [Measure.prod_restrict] at hm
        exact hmul.indicator hA_meas
      have hLHS_fub : ∫ s in Ioo 0 R, deriv φ s * H s =
          ∫ z in Ioo 0 R ×ˢ Ioo 0 R, K z ∂(volume.prod volume) := by
        rw [setIntegral_prod K hK_int]
        refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
        have hHs : H s = ∫ t in Ioo 0 s, h t := by
          dsimp only [H]
          rw [intervalIntegral.integral_of_le hs.1.le, integral_Ioc_eq_integral_Ioo]
        have hinner_eq : ∫ t in Ioo 0 R, K (s, t) =
            ∫ t in Ioo 0 s, deriv φ s * h t := by
          have hsub : Ioo 0 s ⊆ Ioo 0 R := Ioo_subset_Ioo_right hs.2.le
          have hind : EqOn (fun t ↦ K (s, t))
              ((Ioo 0 s).indicator fun t ↦ deriv φ s * h t) (Ioo 0 R) := by
            intro t ht
            dsimp only
            by_cases hts : t < s
            · rw [show K (s, t) = deriv φ s * h t from indicator_of_mem (s := A) hts _,
                indicator_of_mem (⟨ht.1, hts⟩ : t ∈ Ioo 0 s)]
            · rw [show K (s, t) = 0 from indicator_of_notMem (s := A) hts _,
                indicator_of_notMem (fun h' : t ∈ Ioo 0 s ↦ hts h'.2)]
          rw [setIntegral_congr_fun measurableSet_Ioo hind,
            setIntegral_indicator measurableSet_Ioo, inter_eq_self_of_subset_right hsub]
        rw [hinner_eq, integral_const_mul, hHs]
      have hRHS_fub : -∫ t in Ioo 0 R, φ t * h t =
          ∫ z in Ioo 0 R ×ˢ Ioo 0 R, K z ∂(volume.prod volume) := by
        rw [← Measure.prod_restrict, integral_prod_symm K (by rwa [Measure.prod_restrict])]
        have houter_eq : ∫ t in Ioo 0 R, ∫ s in Ioo 0 R, K (s, t) =
            ∫ t in Ioo 0 R, -(φ t * h t) := by
          refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
          have hsub : Ioo t R ⊆ Ioo 0 R := Ioo_subset_Ioo_left ht.1.le
          have hind : EqOn (fun s ↦ K (s, t))
              ((Ioo t R).indicator fun s ↦ deriv φ s * h t) (Ioo 0 R) := by
            intro s hs
            dsimp only
            by_cases hts : t < s
            · rw [show K (s, t) = deriv φ s * h t from indicator_of_mem (s := A) hts _,
                indicator_of_mem (⟨hts, hs.2⟩ : s ∈ Ioo t R)]
            · rw [show K (s, t) = 0 from indicator_of_notMem (s := A) hts _,
                indicator_of_notMem (fun h' : s ∈ Ioo t R ↦ hts h'.1)]
          rw [setIntegral_congr_fun measurableSet_Ioo hind,
            setIntegral_indicator measurableSet_Ioo, inter_eq_self_of_subset_right hsub,
            integral_mul_const, ← integral_Ioc_eq_integral_Ioo,
            ← intervalIntegral.integral_of_le ht.2.le,
            intervalIntegral.integral_deriv_eq_sub
              (fun x _ ↦ hφ.differentiable (by simp) x)
              ((hφ.continuous_deriv (by simp)).intervalIntegrable t R)]
          have hφR : φ R = 0 := image_eq_zero_of_notMem_tsupport fun h' ↦ (hφs h').2.ne rfl
          rw [hφR, zero_sub, neg_mul]
        rw [houter_eq, integral_neg]
      exact hLHS_fub.trans hRHS_fub.symm
    have hsupp_zero : ∫ s, deriv φ s • (F s - H s) =
        ∫ s in Ioo 0 R, deriv φ s * (F s - H s) := by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero]
      · refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ smul_eq_mul _ _
      · intro s hs
        have hφ'0 : deriv φ s = 0 :=
          image_eq_zero_of_notMem_tsupport fun h' ↦ hs (hφs (tsupport_deriv_subset h'))
        simp [hφ'0]
    have hiF : IntegrableOn (fun s ↦ deriv φ s * F s) (Ioo 0 R) volume := by
      obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
        (hφ.continuous_deriv (by simp)).continuousOn
      refine Integrable.mono'
        ((show Integrable F (volume.restrict (Ioo 0 R)) from hF_int R).norm.const_mul C)
        (((hφ.continuous_deriv (by simp)).aestronglyMeasurable).mul
          (hF_int R).aestronglyMeasurable)
        ((ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ fun s hs ↦ ?_))
      exact (norm_mul _ _).trans_le
        (mul_le_mul_of_nonneg_right (hC s (Ioo_subset_Icc_self hs)) (norm_nonneg _))
    have hiH : IntegrableOn (fun s ↦ deriv φ s * H s) (Ioo 0 R) volume := by
      have hi_Icc : IntegrableOn (fun s ↦ deriv φ s * H s) (Icc 0 R) volume :=
        ((hφ.continuous_deriv (by simp)).continuousOn.mul (hH_contOn R hR)).integrableOn_Icc
      exact hi_Icc.mono_set Ioo_subset_Icc_self
    rw [hsupp_zero]
    simp_rw [mul_sub]
    rw [integral_sub hiF hiH, hibp_fubini, ← hp1, ← hp2, hibp_weak]
    ring
  have hae_on_R : ∀ R : ℝ, 0 < R →
      ∀ᵐ r ∂volume.restrict (Ioo 0 R),
        ∫ u : sphere (0 : E) 1, ⟪r • (u : E), g (r • (u : E))⟫_ℝ
            ∂TauCeti.Probability.uniformSphereMeasure E =
          (r ^ 2 / (d : ℝ)) *
            ∫ y, LinearMap.trace ℝ E (G y : E →ₗ[ℝ] E)
              ∂TauCeti.Probability.uniformBallMeasure 0 r := by
    intro R hR
    have hFH_loc : LocallyIntegrableOn (fun s ↦ F s - H s) (Ioo 0 R) volume := by
      have hiF : IntegrableOn F (Ioo 0 R) volume := hF_int R
      have hiH : IntegrableOn H (Ioo 0 R) volume :=
        ((hH_contOn R hR).integrableOn_Icc).mono_set Ioo_subset_Icc_self
      exact (hiF.sub hiH).locallyIntegrableOn
    obtain ⟨c, hc⟩ :=
      hFH_loc.exists_ae_eq_const_Ioo_of_integral_deriv_smul_eq_zero (hconst_Ioo R hR)
    have hc0 : c = 0 := by
      let φ : ℝ → ℝ := fun s ↦ Real.smoothTransition ((R - s) / (R / 2))
      have hφ : ContDiff ℝ ∞ φ :=
        Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _)
      have hφ_one : ∀ s ≤ R / 2, φ s = 1 := fun s hs ↦ by
        refine Real.smoothTransition.one_of_one_le ?_
        rw [le_div_iff₀ (half_pos hR)]
        linarith
      have hφ_zero : ∀ s ≥ R, φ s = 0 := fun s hs ↦ by
        refine Real.smoothTransition.zero_of_nonpos ?_
        exact div_nonpos_of_nonpos_of_nonneg (by linarith) (half_pos hR).le
      let χ : E → ℝ := fun x ↦ φ ‖x‖
      have hχ_cd : ContDiff ℝ ∞ χ := by
        rw [contDiff_iff_contDiffAt]
        intro x
        rcases lt_or_ge ‖x‖ (R / 2) with hx | hx
        · have hev : χ =ᶠ[𝓝 x] 1 := by
            refine Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hx))
              fun y hy ↦ hφ_one ‖y‖ (mem_ball_zero_iff.mp hy).le
          exact contDiffAt_const.congr_of_eventuallyEq hev
        · have hx0 : x ≠ 0 := norm_ne_zero_iff.mp (by linarith [half_pos hR])
          exact hφ.contDiffAt.comp x (contDiffAt_norm ℝ hx0)
      have hχ_supp : HasCompactSupport χ := by
        refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E) R)
          fun x hx ↦ ?_
        rw [mem_closedBall_zero_iff]
        by_contra! hgt
        exact hx (hφ_zero ‖x‖ hgt.le)
      have hχ_grad : ∀ x : E, x ≠ 0 → ∇ χ x = (deriv φ ‖x‖ / ‖x‖) • x := by
        intro x hx
        have hnorm_sq : HasFDerivAt (fun y : E ↦ √(‖y‖ ^ 2)) (‖x‖⁻¹ • innerSL ℝ x) x := by
          have hs := ((hasStrictFDerivAt_norm_sq x).hasFDerivAt).sqrt
            (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx))
          refine hs.congr_fderiv ?_
          ext y
          simp only [Real.sqrt_sq (norm_nonneg x), smul_apply, innerSL_apply_apply,
            nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul, one_div, mul_inv_rev]
          field_simp [norm_ne_zero_iff.mpr hx]
        rw [show (fun y : E ↦ √(‖y‖ ^ 2)) = (norm : E → ℝ) from
          funext fun y ↦ Real.sqrt_sq (norm_nonneg y)] at hnorm_sq
        have hcomp := (hφ.differentiable (by simp) ‖x‖).hasDerivAt.comp_hasFDerivAt x hnorm_sq
        change HasFDerivAt χ (deriv φ ‖x‖ • ‖x‖⁻¹ • innerSL ℝ x) x at hcomp
        apply ext_inner_right ℝ; intro y
        rw [inner_gradient_left, hcomp.fderiv, smul_apply, smul_apply, innerSL_apply_apply,
          real_inner_smul_left, smul_eq_mul, smul_eq_mul, div_eq_mul_inv, mul_assoc]
      let ψ : 𝓓((⊤ : Opens E), ℝ) := ⟨χ, hχ_cd, hχ_supp, fun _ _ ↦ mem_univ _⟩
      have hibp := hg.integral_inner_gradient_eq_neg_integral_smul_trace ψ
      change ∫ x, ⟪∇ χ x, g x⟫_ℝ =
          -∫ x, χ x * LinearMap.trace ℝ E (G x : E →ₗ[ℝ] E) at hibp
      have hi1 : Integrable (fun x ↦ χ x * LinearMap.trace ℝ E (G x : E →ₗ[ℝ] E)) volume :=
        (ψ.integrable_smul (htr_loc.locallyIntegrableOn _)).congr
          (ae_of_all _ fun _ ↦ smul_eq_mul _ _)
      have hgrad_cont : Continuous (∇ χ) :=
        (InnerProductSpace.toDual ℝ E).symm.continuous.comp (hχ_cd.continuous_fderiv (by simp))
      have hgrad_supp : HasCompactSupport (∇ χ) := (hχ_supp.fderiv ℝ).comp_left (map_zero _)
      have hi2 : Integrable (fun x ↦ ⟪∇ χ x, g x⟫_ℝ) volume :=
        integrable_inner_of_continuous_hasCompactSupport hg_loc hgrad_cont hgrad_supp
      have hp1 : ∫ x, χ x * LinearMap.trace ℝ E (G x : E →ₗ[ℝ] E) =
          ∫ s in Ioo 0 R, φ s * h s := by
        rw [TauCeti.integral_eq_integral_Ioi_integral_toSphere _ hi1]
        have hinner : ∀ s ∈ Ioi (0 : ℝ), s ^ (d - 1) • ∫ u : sphere (0 : E) 1,
            χ (s • (u : E)) * LinearMap.trace ℝ E (G (s • (u : E)) : E →ₗ[ℝ] E)
            ∂(volume : Measure E).toSphere =
            (Ioo 0 R).indicator (fun s ↦ φ s * h s) s := by
          intro s (hs : 0 < s)
          have hnorm : ∀ u : sphere (0 : E) 1, ‖s • (u : E)‖ = s := fun u ↦ by
            rw [norm_smul, norm_eq_of_mem_sphere u, mul_one, Real.norm_of_nonneg hs.le]
          by_cases hsR : s < R
          · rw [indicator_of_mem (⟨hs, hsR⟩ : s ∈ Ioo 0 R)]
            simp_rw [χ, hnorm, integral_const_mul, smul_eq_mul, h]
            ring
          · rw [indicator_of_notMem (fun h' : s ∈ Ioo 0 R ↦ hsR h'.2)]
            simp [χ, hnorm, hφ_zero s (not_lt.mp hsR)]
        rw [setIntegral_congr_fun measurableSet_Ioi hinner,
          setIntegral_indicator measurableSet_Ioo, Ioi_inter_Ioo, max_self]
      have hp2 : ∫ x, ⟪∇ χ x, g x⟫_ℝ = ∫ s in Ioo 0 R, deriv φ s * F s := by
        rw [TauCeti.integral_eq_integral_Ioi_integral_toSphere _ hi2]
        have hinner : ∀ s ∈ Ioi (0 : ℝ), s ^ (d - 1) • ∫ u : sphere (0 : E) 1,
            ⟪∇ χ (s • (u : E)), g (s • (u : E))⟫_ℝ ∂(volume : Measure E).toSphere =
            (Ioo 0 R).indicator (fun s ↦ deriv φ s * F s) s := by
          intro s (hs : 0 < s)
          have hnorm : ∀ u : sphere (0 : E) 1, ‖s • (u : E)‖ = s := fun u ↦ by
            rw [norm_smul, norm_eq_of_mem_sphere u, mul_one, Real.norm_of_nonneg hs.le]
          by_cases hsR : s < R
          · rw [indicator_of_mem (⟨hs, hsR⟩ : s ∈ Ioo 0 R)]
            have hgr : ∀ u : sphere (0 : E) 1,
                ⟪∇ χ (s • (u : E)), g (s • (u : E))⟫_ℝ =
                  deriv φ s * ⟪(u : E), g (s • (u : E))⟫_ℝ := fun u ↦ by
              rw [hχ_grad _ (smul_ne_zero hs.ne' (ne_zero_of_mem_sphere one_ne_zero u)), hnorm u,
                smul_smul, div_mul_cancel₀ _ hs.ne', real_inner_smul_left]
            simp_rw [hgr, integral_const_mul, smul_eq_mul, F]
            ring
          · rw [indicator_of_notMem (fun h' : s ∈ Ioo 0 R ↦ hsR h'.2)]
            have hφ'0 : deriv φ s = 0 := by
              rcases lt_or_eq_of_le (not_lt.mp hsR) with hgt | hEq
              · have hev : φ =ᶠ[𝓝 s] 0 := Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hgt)
                  fun y hy ↦ hφ_zero y (le_of_lt hy)
                simp [hev.deriv_eq]
              · subst hEq
                have hderiv_at : HasDerivAt φ
                    (deriv Real.smoothTransition 0 * (-1 / (R / 2))) R := by
                  have hlin : HasDerivAt (fun t : ℝ ↦ (R - t) / (R / 2)) (-1 / (R / 2)) R := by
                    simpa [sub_self, zero_div] using
                      ((hasDerivAt_const R R).sub (hasDerivAt_id R)).div_const (R / 2)
                  have hsm_d : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition 0)
                      ((R - R) / (R / 2)) := by
                    simpa [sub_self, zero_div] using
                      ((Real.smoothTransition.contDiff (n := 1)).differentiable
                        one_ne_zero 0).hasDerivAt
                  exact hsm_d.comp R hlin
                have hsm0 : deriv Real.smoothTransition 0 = 0 := by
                  have hev : Real.smoothTransition =ᶠ[𝓝[≤] 0] 0 :=
                    Filter.eventuallyEq_of_mem self_mem_nhdsWithin fun y hy ↦
                      Real.smoothTransition.zero_of_nonpos hy
                  have hdw := ((Real.smoothTransition.contDiff (n := 1)).differentiable
                    one_ne_zero 0).hasDerivAt.hasDerivWithinAt.derivWithin
                    (uniqueDiffWithinAt_Iic 0)
                  rw [← hdw, hev.derivWithin_eq_of_mem (le_rfl : (0 : ℝ) ∈ Iic 0)]
                  simp
                rw [hderiv_at.deriv, hsm0, zero_mul]
            have hgr0 : ∀ u : sphere (0 : E) 1, ∇ χ (s • (u : E)) = 0 := fun u ↦ by
              rw [hχ_grad _ (smul_ne_zero hs.ne' (ne_zero_of_mem_sphere one_ne_zero u)), hnorm u,
                hφ'0, zero_div, zero_smul]
            simp [hgr0]
        rw [setIntegral_congr_fun measurableSet_Ioi hinner,
          setIntegral_indicator measurableSet_Ioo, Ioi_inter_Ioo, max_self]
      have hibp_fubini : ∫ s in Ioo 0 R, deriv φ s * H s = -∫ s in Ioo 0 R, φ s * h s := by
        let A : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 < p.1}
        have hA_meas : MeasurableSet A := measurableSet_lt measurable_snd measurable_fst
        let K : ℝ × ℝ → ℝ := A.indicator fun p ↦ deriv φ p.1 * h p.2
        have hK_int : IntegrableOn K (Ioo 0 R ×ˢ Ioo 0 R) (volume.prod volume) := by
          have h1 : IntegrableOn (deriv φ) (Ioo 0 R) volume :=
            (hφ.continuous_deriv (by simp)).continuousOn.integrableOn_Icc.mono_set
              Ioo_subset_Icc_self
          have h2 : IntegrableOn h (Ioo 0 R) volume :=
            (integrableOn_Ioc_iff_integrableOn_Ioo).mp (hh_int R)
          have hmul : IntegrableOn (fun p : ℝ × ℝ ↦ deriv φ p.1 * h p.2)
              (Ioo 0 R ×ˢ Ioo 0 R) (volume.prod volume) := by
            have hm := h1.integrable.mul_prod h2.integrable
            rwa [Measure.prod_restrict] at hm
          exact hmul.indicator hA_meas
        have hLHS_fub : ∫ s in Ioo 0 R, deriv φ s * H s =
            ∫ z in Ioo 0 R ×ˢ Ioo 0 R, K z ∂(volume.prod volume) := by
          rw [setIntegral_prod K hK_int]
          refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
          have hHs : H s = ∫ t in Ioo 0 s, h t := by
            dsimp only [H]
            rw [intervalIntegral.integral_of_le hs.1.le, integral_Ioc_eq_integral_Ioo]
          have hinner_eq : ∫ t in Ioo 0 R, K (s, t) =
              ∫ t in Ioo 0 s, deriv φ s * h t := by
            have hsub : Ioo 0 s ⊆ Ioo 0 R := Ioo_subset_Ioo_right hs.2.le
            have hind : EqOn (fun t ↦ K (s, t))
                ((Ioo 0 s).indicator fun t ↦ deriv φ s * h t) (Ioo 0 R) := by
              intro t ht
              dsimp only
              by_cases hts : t < s
              · rw [show K (s, t) = deriv φ s * h t from indicator_of_mem (s := A) hts _,
                  indicator_of_mem (⟨ht.1, hts⟩ : t ∈ Ioo 0 s)]
              · rw [show K (s, t) = 0 from indicator_of_notMem (s := A) hts _,
                  indicator_of_notMem (fun h' : t ∈ Ioo 0 s ↦ hts h'.2)]
            rw [setIntegral_congr_fun measurableSet_Ioo hind,
              setIntegral_indicator measurableSet_Ioo, inter_eq_self_of_subset_right hsub]
          rw [hinner_eq, integral_const_mul, hHs]
        have hRHS_fub : -∫ t in Ioo 0 R, φ t * h t =
            ∫ z in Ioo 0 R ×ˢ Ioo 0 R, K z ∂(volume.prod volume) := by
          rw [← Measure.prod_restrict, integral_prod_symm K (by rwa [Measure.prod_restrict])]
          have houter_eq : ∫ t in Ioo 0 R, ∫ s in Ioo 0 R, K (s, t) =
              ∫ t in Ioo 0 R, -(φ t * h t) := by
            refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
            have hsub : Ioo t R ⊆ Ioo 0 R := Ioo_subset_Ioo_left ht.1.le
            have hind : EqOn (fun s ↦ K (s, t))
                ((Ioo t R).indicator fun s ↦ deriv φ s * h t) (Ioo 0 R) := by
              intro s hs
              dsimp only
              by_cases hts : t < s
              · rw [show K (s, t) = deriv φ s * h t from indicator_of_mem (s := A) hts _,
                  indicator_of_mem (⟨hts, hs.2⟩ : s ∈ Ioo t R)]
              · rw [show K (s, t) = 0 from indicator_of_notMem (s := A) hts _,
                  indicator_of_notMem (fun h' : s ∈ Ioo t R ↦ hts h'.1)]
            rw [setIntegral_congr_fun measurableSet_Ioo hind,
              setIntegral_indicator measurableSet_Ioo, inter_eq_self_of_subset_right hsub,
              integral_mul_const, ← integral_Ioc_eq_integral_Ioo,
              ← intervalIntegral.integral_of_le ht.2.le,
              intervalIntegral.integral_deriv_eq_sub
                (fun x _ ↦ hφ.differentiable (by simp) x)
                ((hφ.continuous_deriv (by simp)).intervalIntegrable t R)]
            rw [hφ_zero R le_rfl, zero_sub, neg_mul]
          rw [houter_eq, integral_neg]
        exact hLHS_fub.trans hRHS_fub.symm
      have hiF_φ : IntegrableOn (fun s ↦ deriv φ s * F s) (Ioo 0 R) volume := by
        obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
          (hφ.continuous_deriv (by simp)).continuousOn
        refine Integrable.mono'
          ((show Integrable F (volume.restrict (Ioo 0 R)) from hF_int R).norm.const_mul C)
          (((hφ.continuous_deriv (by simp)).aestronglyMeasurable).mul
            (hF_int R).aestronglyMeasurable)
          ((ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ fun s hs ↦ ?_))
        exact (norm_mul _ _).trans_le
          (mul_le_mul_of_nonneg_right (hC s (Ioo_subset_Icc_self hs)) (norm_nonneg _))
      have hiH_φ : IntegrableOn (fun s ↦ deriv φ s * H s) (Ioo 0 R) volume :=
        (((hφ.continuous_deriv (by simp)).continuousOn.mul
          (hH_contOn R hR)).integrableOn_Icc).mono_set Ioo_subset_Icc_self
      have h_int_eq : ∫ s in Ioo 0 R, deriv φ s * (F s - H s) = 0 := by
        simp_rw [mul_sub]
        rw [integral_sub hiF_φ hiH_φ, hibp_fubini, ← hp1, ← hp2, hibp]
        ring
      have h_int_c : ∫ s in Ioo 0 R, deriv φ s * (F s - H s) =
          ∫ s in Ioo 0 R, deriv φ s * c := by
        refine setIntegral_congr_ae measurableSet_Ioo ?_
        filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp hc] with s hs hs_mem
        rw [hs hs_mem]
      have h_deriv_c : ∫ s in Ioo 0 R, deriv φ s * c = -c := by
        rw [integral_mul_const, ← integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le hR.le,
          intervalIntegral.integral_deriv_eq_sub
            (fun x _ ↦ hφ.differentiable (by simp) x)
            ((hφ.continuous_deriv (by simp)).intervalIntegrable 0 R),
          hφ_zero R le_rfl, hφ_one 0 (by positivity), zero_sub, neg_one_mul]
      linarith
    have hFH_ae : ∀ᵐ r ∂volume.restrict (Ioo 0 R), F r = H r := by
      filter_upwards [hc] with r hr
      exact sub_eq_zero.mp (hc0 ▸ hr)
    filter_upwards [hFH_ae, ae_restrict_mem measurableSet_Ioo] with r hFr hr
    have hLHS : ∫ u : sphere (0 : E) 1, ⟪r • (u : E), g (r • (u : E))⟫_ℝ
          ∂TauCeti.Probability.uniformSphereMeasure E =
        (r / (r ^ (d - 1) * (volume : Measure E).toSphere.real univ)) * F r := by
      rw [TauCeti.Probability.uniformSphereMeasure_def, integral_smul_measure, ENNReal.toReal_inv,
        Measure.real, smul_eq_mul]
      have hnorm : ∫ u : sphere (0 : E) 1, ⟪r • (u : E), g (r • (u : E))⟫_ℝ
            ∂(volume : Measure E).toSphere =
          r * ∫ u : sphere (0 : E) 1, ⟪(u : E), g (r • (u : E))⟫_ℝ
            ∂(volume : Measure E).toSphere := by
        simp_rw [real_inner_smul_left, integral_const_mul]
      rw [hnorm]
      have hrpow : r ^ (d - 1) ≠ 0 := pow_ne_zero _ hr.1.ne'
      dsimp only [F]
      rw [Measure.real] at hsph_pos
      field_simp [hsph_pos, hrpow]
    have hRHS : H r = (r ^ d / d) * (volume : Measure E).toSphere.real univ *
        ∫ y, LinearMap.trace ℝ E (G y : E →ₗ[ℝ] E)
          ∂TauCeti.Probability.uniformBallMeasure 0 r := by
      have hH_eq : H r = ∫ x in ball (0 : E) r,
          LinearMap.trace ℝ E (G x : E →ₗ[ℝ] E) ∂volume := by
        dsimp only [H, h]
        rw [intervalIntegral.integral_of_le hr.1.le, integral_Ioc_eq_integral_Ioo]
        simpa [d, smul_eq_mul] using
          (TauCeti.setIntegral_ball_zero_eq_integral_Ioo (hball_tr r)).symm
      have hvol_eq : (volume : Measure E).real (ball (0 : E) r) =
          (r ^ d / d) * (volume : Measure E).toSphere.real univ := by
        rw [← TauCeti.integral_Ioo_pow_mul_toSphere_real_univ,
          integral_Ioo_pow_finrank_sub_one' hr.1]
      rw [hH_eq, TauCeti.Probability.uniformBallMeasure_of_ne_zero hr.1.ne', ProbabilityTheory.cond,
        integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul, ← Measure.real, hvol_eq]
      field_simp [hr.1.ne', hd_real.ne', hsph_pos]
    rw [hLHS, hFr, hRHS, show r ^ d = r ^ (d - 1) * r by rw [← pow_succ, Nat.sub_add_cancel hd_pos]]
    have hrpow_ne : r ^ (d - 1) ≠ 0 := pow_ne_zero _ hr.1.ne'
    field_simp [hsph_pos, hrpow_ne, hd_real.ne']
  have hIoi_eq : Ioi (0 : ℝ) = ⋃ n : ℕ, Ioo (0 : ℝ) ((n : ℝ) + 1) := by
    ext r
    simp only [mem_Ioi, mem_iUnion, mem_Ioo]
    constructor
    · intro hr
      obtain ⟨n, hn⟩ := exists_nat_gt r
      exact ⟨n, hr, by linarith⟩
    · rintro ⟨n, hr, _⟩
      exact hr
  rw [hIoi_eq, ae_restrict_iUnion_iff]
  intro n
  exact hae_on_R ((n : ℝ) + 1) (by positivity)

/-- **Weak Lemma A.3 (``)**: for a weakly differentiable vector field `g : E → E`
with weak derivative `G : E → E →L[ℝ] E` on `E` and a radial density `x ↦ f (‖x - θ‖ ^ 2)`
against Lebesgue measure on a nontrivial space `E`, `∫ x, ⟪x - θ, g x⟫ ∂μ` equals the radial
integral of `(r ^ 2 / dim_ℝ E) * ∫ y, tr (G y) ∂uniformBallMeasure θ r`. -/
theorem integral_inner_sub_eq_radial_ballAverage_weakDiv [Nontrivial E]
    {f : ℝ → ℝ} (hf_meas : Measurable f) (hf_nn : ∀ t ≥ 0, 0 ≤ f t)
    {g : E → E} {G : E → E →L[ℝ] E} (hg : TauCeti.HasWeakFDerivOn (volume : Measure E) ⊤ g G)
    (θ : E)
    (hint : Integrable (fun x ↦ ⟪x - θ, g x⟫_ℝ)
      ((volume : Measure E).withDensity fun x ↦ ENNReal.ofReal (f (‖x - θ‖ ^ 2)))) :
    ∫ x, ⟪x - θ, g x⟫_ℝ
        ∂((volume : Measure E).withDensity fun x ↦ ENNReal.ofReal (f (‖x - θ‖ ^ 2))) =
      ∫ r in Ioi (0 : ℝ),
        ((volume : Measure E).toSphere.real univ * r ^ (Module.finrank ℝ E - 1) * f (r ^ 2)) *
          ((r ^ 2 / (Module.finrank ℝ E : ℝ)) *
            ∫ y, LinearMap.trace ℝ E (G y : E →ₗ[ℝ] E)
              ∂TauCeti.Probability.uniformBallMeasure θ r) := by
  rw [integral_withDensity_norm_sq_eq_integral_Ioi_sphereAverage hf_meas hf_nn θ hint]
  refine setIntegral_congr_ae measurableSet_Ioi ?_
  filter_upwards [(ae_restrict_iff' measurableSet_Ioi).mp
    (ae_eq_sphereAverage_inner_eq_ballAverage_weakDiv hg θ)] with r hr hr_mem
  simp_rw [add_sub_cancel_left]
  rw [hr hr_mem]

end WeakBallDivergence

end Papers.arxiv_2102_13083
