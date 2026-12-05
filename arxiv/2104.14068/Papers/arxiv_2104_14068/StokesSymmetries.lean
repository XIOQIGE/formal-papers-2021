module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryan Kohl, Eduardo Corona, Vani Cheruvu,
   Shravan Veerapaneni, "Fast and accurate solvers for simulating Janus particle suspensions in
   Stokes flow", arXiv:2104.14068 (v1), https://arxiv.org/abs/2104.14068. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_14068.PhoreticBIE

import PaperLib.Analysis.MvPolynomial.FunkHecke
import PaperLib.Analysis.MvPolynomial.ReflectionSubspace
import Papers.arxiv_2104_14068.SurfaceJumps

/-!
# Stokes Double-Layer Symmetries, Integrability, and Additivity

Defines the single-sphere Stokes double-layer potential `sphereStokesDL`, establishes translation,
dilation, and orthogonal invariance (`sphereStokesDL_translate`, `sphereStokesDL_scaling`,
`sphereStokesDL_eq_unit`, `sphereStokesDL_linearIsometryEquiv`), and proves Bochner integrability
on `S²` (`integrable_unitStokesDL_of_continuous`) and additivity (`sphereStokesDL_add`) for every
continuous surface density (`arXiv:2104.14068v1`, Section 6.2).
-/

public section

noncomputable section

namespace Papers.arxiv_2104_14068

open Filter InnerProductSpace MeasureTheory Metric Set TauCeti TauCeti.PDE
open scoped ContDiff Real RealInnerProductSpace Topology

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "S²" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

private lemma integrable_toSphere_of_continuous {F : Type*} [NormedAddCommGroup F]
    {f : S² → F} (hf : Continuous f) : Integrable f (volume : Measure ℝ³).toSphere :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma continuous_particleNormal_unit :
    Continuous fun y : S² ↦ particleNormal 0 1 (y : ℝ³) := by
  have heq : (fun y : S² ↦ particleNormal 0 1 (y : ℝ³)) = fun y : S² ↦ (y : ℝ³) :=
    funext fun y ↦ by rw [particleNormal_def, sub_zero, inv_one, one_smul]
  rw [heq]; exact continuous_subtype_val

/-! ### Single-Sphere Stokes Double-Layer Potential & Symmetries -/

section StokesDLBasic

/-- Single-sphere Stokes double-layer potential `D^{c,r}[μ](x)`. -/
def sphereStokesDL (c : ℝ³) (r : ℝ) (μ : ℝ³ → ℝ³) (x : ℝ³) : ℝ³ :=
  sphereIntegral c r (fun y ↦ stressletKernel x y (particleNormal c r y) (μ y))

theorem sphereStokesDL_def (c : ℝ³) (r : ℝ) (μ : ℝ³ → ℝ³) (x : ℝ³) :
    sphereStokesDL c r μ x =
      sphereIntegral c r (fun y ↦ stressletKernel x y (particleNormal c r y) (μ y)) := by
  rw [sphereStokesDL]

theorem shellStokesDL_eq_sphereStokesDL (RInf : ℝ) (μInf : ℝ³ → ℝ³) (x : ℝ³) :
    shellStokesDL RInf μInf x = sphereStokesDL 0 RInf μInf x := by
  simp only [shellStokesDL_def, sphereStokesDL_def, particleNormal_def, sub_zero]

theorem stokesDL_eq_sum_sphereStokesDL {M : ℕ} (c : Fin M → ℝ³) (r : Fin M → ℝ)
    (μ : ℝ³ → ℝ³) (x : ℝ³) :
    stokesDL c r μ x = ∑ i : Fin M, sphereStokesDL (c i) (r i) μ x := by
  simp only [stokesDL_def, sphereStokesDL_def]

theorem stressletKernel_smul (r : ℝ) (hr : 0 < r) (a b u v : ℝ³) :
    stressletKernel (r • a) (r • b) u v = (r ^ 2)⁻¹ • stressletKernel a b u v := by
  have hrp : r ^ (-5 : ℝ) = (r ^ 5)⁻¹ := by rw [Real.rpow_neg hr.le]; norm_cast
  rw [stressletKernel_def, stressletKernel_def, ← smul_sub, norm_smul,
    Real.norm_of_nonneg hr.le, Real.mul_rpow hr.le (norm_nonneg _), real_inner_smul_left,
    real_inner_smul_left, hrp, smul_smul, smul_smul]
  congr 1; field_simp [hr.ne']

theorem stressletKernel_linearIsometryEquiv (U : ℝ³ ≃ₗᵢ[ℝ] ℝ³) (x y a b : ℝ³) :
    U (stressletKernel x y a b) = stressletKernel (U x) (U y) (U a) (U b) := by
  rw [stressletKernel_def, stressletKernel_def, map_smul, ← map_sub U x y, U.norm_map,
    U.inner_map_map, U.inner_map_map]

theorem sphereStokesDL_translate (c₀ v : ℝ³) (r₀ : ℝ) (μ : ℝ³ → ℝ³) (x : ℝ³) :
    sphereStokesDL (c₀ + v) r₀ μ (x + v) = sphereStokesDL c₀ r₀ (fun z ↦ μ (z + v)) x := by
  simp only [sphereStokesDL_def, sphereIntegral_def]; congr 1
  refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
  have h1 : (x + v) - (c₀ + v + r₀ • (z : ℝ³)) = x - (c₀ + r₀ • (z : ℝ³)) := by abel
  have h2 : c₀ + v + r₀ • (z : ℝ³) = c₀ + r₀ • (z : ℝ³) + v := by abel
  have hn : particleNormal (c₀ + v) r₀ (c₀ + v + r₀ • (z : ℝ³)) =
      particleNormal c₀ r₀ (c₀ + r₀ • (z : ℝ³)) := by
    simp only [particleNormal_def, add_sub_cancel_left]
  dsimp only
  rw [hn, stressletKernel_def, stressletKernel_def, h1, h2]

theorem sphereStokesDL_scaling {r₀ : ℝ} (hr₀ : 0 < r₀) (μ : ℝ³ → ℝ³) (x : ℝ³) :
    sphereStokesDL 0 r₀ μ x = sphereStokesDL 0 1 (fun z ↦ μ (r₀ • z)) (r₀⁻¹ • x) := by
  simp only [sphereStokesDL_def, sphereIntegral_def, zero_add, one_pow, one_smul]
  have hpt : ∀ z : S², stressletKernel x (r₀ • (z : ℝ³))
      (particleNormal 0 r₀ (r₀ • (z : ℝ³))) (μ (r₀ • (z : ℝ³))) = (r₀ ^ 2)⁻¹ •
        stressletKernel (r₀⁻¹ • x) (z : ℝ³) (particleNormal 0 1 (z : ℝ³))
          (μ (r₀ • (z : ℝ³))) := fun z ↦ by
    have hn1 : particleNormal 0 r₀ (r₀ • (z : ℝ³)) = particleNormal 0 1 (z : ℝ³) := by
      rw [particleNormal_def, particleNormal_def, sub_zero, sub_zero, smul_smul,
        inv_mul_cancel₀ hr₀.ne', one_smul, inv_one, one_smul]
    have hx : x = r₀ • (r₀⁻¹ • x) := by rw [smul_smul, mul_inv_cancel₀ hr₀.ne', one_smul]
    conv_lhs => rw [hx, hn1, stressletKernel_smul r₀ hr₀ (r₀⁻¹ • x) (z : ℝ³)]
  simp_rw [hpt, integral_smul, smul_smul, mul_inv_cancel₀ (pow_ne_zero 2 hr₀.ne'), one_smul]

theorem sphereStokesDL_eq_unit (c₀ : ℝ³) {r₀ : ℝ} (hr₀ : 0 < r₀) (μ : ℝ³ → ℝ³) (x : ℝ³) :
    sphereStokesDL c₀ r₀ μ x =
      sphereStokesDL 0 1 (fun z ↦ μ (c₀ + r₀ • z)) (r₀⁻¹ • (x - c₀)) := by
  have h := sphereStokesDL_translate 0 c₀ r₀ μ (x - c₀)
  rw [zero_add, sub_add_cancel] at h
  rw [h, sphereStokesDL_scaling hr₀]
  congr 2; ext z; rw [add_comm c₀ (r₀ • z)]

lemma measurePreserving_unitSphereEquiv_toSphere (U : ℝ³ ≃ₗᵢ[ℝ] ℝ³) :
    MeasurePreserving U.unitSphereEquiv
      (volume : Measure ℝ³).toSphere (volume : Measure ℝ³).toSphere := by
  have hmp := MvPolynomial.measurePreserving_unitSphereEquiv U
  refine ⟨U.isometry_unitSphereEquiv.continuous.measurable, ?_⟩
  rw [MvPolynomial.toSphere_volume_fin_three_eq_smul_uniformSphereMeasure,
    Measure.map_smul _ U.isometry_unitSphereEquiv.continuous.measurable.aemeasurable, hmp.map_eq]

private lemma measurableEmbedding_unitSphereEquiv_sym (U : ℝ³ ≃ₗᵢ[ℝ] ℝ³) :
    MeasurableEmbedding (LinearIsometryEquiv.unitSphereEquiv U) := by
  have h : ⇑U.unitSphereIsometryEquiv.toHomeomorph = LinearIsometryEquiv.unitSphereEquiv U :=
    funext fun x ↦ Subtype.ext (by simp)
  exact h ▸ U.unitSphereIsometryEquiv.toHomeomorph.measurableEmbedding

lemma exists_linearIsometryEquiv_apply_northPole (u : S²) :
    ∃ U : ℝ³ ≃ₗᵢ[ℝ] ℝ³, U (u : ℝ³) = EuclideanSpace.single (2 : Fin 3) 1 := by
  by_cases hu : (u : ℝ³) = EuclideanSpace.single (2 : Fin 3) 1
  · exact ⟨LinearIsometryEquiv.refl ℝ ℝ³, hu⟩
  · let S := (ℝ ∙ ((u : ℝ³) - EuclideanSpace.single (2 : Fin 3) 1))ᗮ
    exact ⟨S.reflection,
      Submodule.reflection_sub ((norm_eq_of_mem_sphere u).trans (by simp))⟩

theorem sphereStokesDL_linearIsometryEquiv (U : ℝ³ ≃ₗᵢ[ℝ] ℝ³) (μ : ℝ³ → ℝ³) (x : ℝ³) :
    U (sphereStokesDL 0 1 μ x) =
      sphereStokesDL 0 1 (fun z ↦ U (μ (U.symm z))) (U x) := by
  rw [sphereStokesDL_def, sphereStokesDL_def, sphereIntegral_def, sphereIntegral_def]
  simp only [zero_add, one_pow, one_smul]
  let f : S² → ℝ³ := fun z ↦ stressletKernel x (z : ℝ³) (particleNormal 0 1 (z : ℝ³)) (μ (z : ℝ³))
  have hcomm : U (∫ z : S², f z ∂(volume : Measure ℝ³).toSphere) =
      ∫ z : S², U (f z) ∂(volume : Measure ℝ³).toSphere :=
    (U.toLinearIsometry.integral_comp_comm f).symm
  have hmp := measurePreserving_unitSphereEquiv_toSphere U.symm
  have hchg : ∫ z : S², U (f z) ∂(volume : Measure ℝ³).toSphere =
      ∫ z : S², U (f (U.symm.unitSphereEquiv z)) ∂(volume : Measure ℝ³).toSphere :=
    (hmp.integral_comp (measurableEmbedding_unitSphereEquiv_sym U.symm)
      (fun z ↦ U (f z))).symm
  rw [hcomm, hchg]
  refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
  dsimp only [f]
  rw [stressletKernel_linearIsometryEquiv, LinearIsometryEquiv.coe_unitSphereEquiv_apply,
    U.apply_symm_apply, particleNormal_def, particleNormal_def, sub_zero, sub_zero, inv_one,
    one_smul, one_smul, U.apply_symm_apply]

end StokesDLBasic

/-! ### Integrability and Additivity of Stokes Double-Layer Potentials -/

section IntegrabilityAndLinearity

lemma integrable_stresslet_unit_e2 {s : ℝ} (hs : 0 ≤ s) {μ : ℝ³ → ℝ³}
    (hμ : ContinuousOn μ (Metric.sphere (0 : ℝ³) 1)) :
    Integrable (fun y : S² ↦
      stressletKernel (s • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) (y : ℝ³)
        (particleNormal 0 1 (y : ℝ³)) (μ (y : ℝ³)))
      (volume : Measure ℝ³).toSphere := by
  let e2 : ℝ³ := EuclideanSpace.single (2 : Fin 3) 1
  have he2 : ‖e2‖ = 1 := by simp [e2]
  have hμc : Continuous fun y : S² ↦ μ (y : ℝ³) :=
    continuousOn_iff_continuous_domRestrict.mp hμ
  by_cases hs1 : s = 1
  · subst hs1
    rw [one_smul]
    let np : S² := ⟨e2, by simp [e2]⟩
    obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hμc.continuousOn
    have hm : Measurable fun y : S² ↦
        stressletKernel e2 (y : ℝ³) (particleNormal 0 1 (y : ℝ³)) (μ (y : ℝ³)) := by
      have hd : Measurable fun y : S² ↦ ‖e2 - (y : ℝ³)‖ :=
        (continuous_const.sub continuous_subtype_val).norm.measurable
      have ha : Measurable fun y : S² ↦
          ⟪e2 - (y : ℝ³), particleNormal 0 1 (y : ℝ³)⟫_ℝ :=
        ((continuous_const.sub continuous_subtype_val).inner
          continuous_particleNormal_unit).measurable
      have hb : Measurable fun y : S² ↦ ⟪e2 - (y : ℝ³), μ (y : ℝ³)⟫_ℝ :=
        ((continuous_const.sub continuous_subtype_val).inner hμc).measurable
      have hvec : Measurable fun y : S² ↦ e2 - (y : ℝ³) :=
        (continuous_const.sub continuous_subtype_val).measurable
      have heq : (fun y : S² ↦
          stressletKernel e2 (y : ℝ³) (particleNormal 0 1 (y : ℝ³)) (μ (y : ℝ³))) =
          fun y : S² ↦ (-(3 / (4 * Real.pi)) * ‖e2 - (y : ℝ³)‖ ^ (-5 : ℝ) *
            ⟪e2 - (y : ℝ³), particleNormal 0 1 (y : ℝ³)⟫_ℝ * ⟪e2 - (y : ℝ³), μ (y : ℝ³)⟫_ℝ) •
            (e2 - (y : ℝ³)) := funext fun y ↦ stressletKernel_def _ _ _ _
      rw [heq]
      exact ((((measurable_const.mul (hd.pow_const (-5 : ℝ))).mul ha).mul hb).smul hvec)
    refine ((MvPolynomial.integrable_toSphere_inv_norm_sub np).const_mul
      ((3 / (8 * Real.pi)) * max B 0)).mono' hm.aestronglyMeasurable ?_
    filter_upwards [ae_ne_toSphere np] with y hy
    have hd_pos : 0 < ‖e2 - (y : ℝ³)‖ :=
      norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ hy (Subtype.ext h.symm))
    have hin_y : |⟪e2 - (y : ℝ³), (y : ℝ³)⟫_ℝ| = (1 / 2 : ℝ) * ‖e2 - (y : ℝ³)‖ ^ 2 := by
      have hq := norm_sub_sq_real e2 (y : ℝ³)
      rw [he2, norm_eq_of_mem_sphere y] at hq
      have hiy : ⟪e2 - (y : ℝ³), (y : ℝ³)⟫_ℝ = -(1 / 2 : ℝ) * ‖e2 - (y : ℝ³)‖ ^ 2 := by
        rw [inner_sub_left, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere y]; linarith
      rw [hiy, abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), abs_pow, abs_norm]
    have hμy : ‖μ (y : ℝ³)‖ ≤ max B 0 := (hB y (mem_univ y)).trans (le_max_left _ _)
    have hin_μ : |⟪e2 - (y : ℝ³), μ (y : ℝ³)⟫_ℝ| ≤ ‖e2 - (y : ℝ³)‖ * max B 0 :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hμy (norm_nonneg _))
    rw [stressletKernel_def, particleNormal_def, sub_zero, inv_one, one_smul, norm_smul,
      Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_neg,
      abs_of_pos (by positivity : (0 : ℝ) < 3 / (4 * Real.pi)),
      abs_of_pos (Real.rpow_pos_of_pos hd_pos (-5 : ℝ)), hin_y]
    have hrp : ‖e2 - (y : ℝ³)‖ ^ (-5 : ℝ) * ‖e2 - (y : ℝ³)‖ ^ 2 * ‖e2 - (y : ℝ³)‖ *
        ‖e2 - (y : ℝ³)‖ = ‖e2 - (y : ℝ³)‖⁻¹ := by
      rw [Real.rpow_neg hd_pos.le, Real.rpow_ofNat]; field_simp [hd_pos.ne']
    calc (3 / (4 * Real.pi)) * ‖e2 - (y : ℝ³)‖ ^ (-5 : ℝ) * ((1 / 2 : ℝ) * ‖e2 - (y : ℝ³)‖ ^ 2) *
          |⟪e2 - (y : ℝ³), μ (y : ℝ³)⟫_ℝ| * ‖e2 - (y : ℝ³)‖
        ≤ (3 / (4 * Real.pi)) * ‖e2 - (y : ℝ³)‖ ^ (-5 : ℝ) * ((1 / 2 : ℝ) * ‖e2 - (y : ℝ³)‖ ^ 2) *
            (‖e2 - (y : ℝ³)‖ * max B 0) * ‖e2 - (y : ℝ³)‖ := by gcongr
      _ = (3 / (8 * Real.pi)) * max B 0 *
            (‖e2 - (y : ℝ³)‖ ^ (-5 : ℝ) * ‖e2 - (y : ℝ³)‖ ^ 2 * ‖e2 - (y : ℝ³)‖ *
              ‖e2 - (y : ℝ³)‖) := by ring
      _ = (3 / (8 * Real.pi)) * max B 0 * ‖(np : ℝ³) - (y : ℝ³)‖⁻¹ := by rw [hrp]
  · have hnz : ∀ y : S², ‖s • e2 - (y : ℝ³)‖ ≠ 0 := fun y hy ↦ by
      have hn : ‖s • e2‖ = ‖(y : ℝ³)‖ := congrArg norm (sub_eq_zero.mp (norm_eq_zero.mp hy))
      rw [norm_smul, Real.norm_of_nonneg hs, he2, mul_one, norm_eq_of_mem_sphere y] at hn
      exact hs1 hn
    have hcont : Continuous fun y : S² ↦
        stressletKernel (s • e2) (y : ℝ³) (particleNormal 0 1 (y : ℝ³)) (μ (y : ℝ³)) := by
      simp_rw [stressletKernel_def, particleNormal_def, sub_zero, inv_one, one_smul]
      exact ((((continuous_const.mul ((continuous_const.sub continuous_subtype_val).norm.rpow_const
        fun y ↦ Or.inl (hnz y))).mul ((continuous_const.sub continuous_subtype_val).inner
        continuous_subtype_val)).mul ((continuous_const.sub continuous_subtype_val).inner
        hμc)).smul (continuous_const.sub continuous_subtype_val))
    exact integrable_toSphere_of_continuous hcont

/-- Integrability on `S²` of the unit-sphere stresslet kernel against any continuous density. -/
theorem integrable_unitStokesDL_of_continuous {μ : ℝ³ → ℝ³}
    (hμ : ContinuousOn μ (Metric.sphere (0 : ℝ³) 1)) (x : ℝ³) :
    Integrable (fun y : S² ↦
      stressletKernel x (y : ℝ³) (particleNormal 0 1 (y : ℝ³)) (μ (y : ℝ³)))
      (volume : Measure ℝ³).toSphere := by
  by_cases hx0 : x = 0
  · subst hx0
    have heq : (fun y : S² ↦
        stressletKernel 0 (y : ℝ³) (particleNormal 0 1 (y : ℝ³)) (μ (y : ℝ³))) =
        fun y : S² ↦ stressletKernel ((0 : ℝ) • EuclideanSpace.single (2 : Fin 3) 1)
          (y : ℝ³) (particleNormal 0 1 (y : ℝ³)) (μ (y : ℝ³)) := by simp
    rw [heq]
    exact integrable_stresslet_unit_e2 le_rfl hμ
  · have hnpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    let u : S² := ⟨‖x‖⁻¹ • x, by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hnpos.le), inv_mul_cancel₀ hnpos.ne']⟩
    obtain ⟨U, hU⟩ := exists_linearIsometryEquiv_apply_northPole u
    have hUx : U x = ‖x‖ • EuclideanSpace.single (2 : Fin 3) 1 := by
      have hxu : x = ‖x‖ • (u : ℝ³) := by simp [u, smul_smul, mul_inv_cancel₀ hnpos.ne']
      conv_lhs => rw [hxu, map_smul, hU]
    have hμU : ContinuousOn (fun z ↦ U (μ (U.symm z))) (Metric.sphere (0 : ℝ³) 1) :=
      U.continuous.comp_continuousOn (hμ.comp U.symm.continuous.continuousOn fun z hz ↦ by
        simpa [Metric.mem_sphere, dist_zero_right] using hz)
    have hint := integrable_stresslet_unit_e2 hnpos.le hμU
    have hmp := measurePreserving_unitSphereEquiv_toSphere U
    have hinv : Integrable (fun y : S² ↦ U.symm
        (stressletKernel (‖x‖ • EuclideanSpace.single (2 : Fin 3) 1)
          (U.unitSphereEquiv y : ℝ³) (particleNormal 0 1 (U.unitSphereEquiv y : ℝ³))
          (U (μ (U.symm (U.unitSphereEquiv y : ℝ³))))))
        (volume : Measure ℝ³).toSphere :=
      U.symm.toContinuousLinearMap.integrable_comp
        ((hmp.integrable_comp_emb (measurableEmbedding_unitSphereEquiv_sym U)).mpr hint)
    refine hinv.congr (Eventually.of_forall fun y ↦ ?_)
    dsimp only
    have hcoe : (U.unitSphereEquiv y : ℝ³) = U (y : ℝ³) :=
      LinearIsometryEquiv.coe_unitSphereEquiv_apply U y
    have hpn : particleNormal 0 1 (U (y : ℝ³)) = U (particleNormal 0 1 (y : ℝ³)) := by
      simp [particleNormal_def]
    rw [hcoe, U.symm_apply_apply, ← hUx, hpn,
      ← stressletKernel_linearIsometryEquiv U x (y : ℝ³)
        (particleNormal 0 1 (y : ℝ³)) (μ (y : ℝ³)),
      U.symm_apply_apply]

/-- Additivity of `sphereStokesDL` for continuous densities everywhere in `ℝ³`. -/
theorem sphereStokesDL_add (c : ℝ³) {r : ℝ} (hr : 0 < r) {μ₁ μ₂ : ℝ³ → ℝ³}
    (h₁ : ContinuousOn μ₁ (Metric.sphere c r)) (h₂ : ContinuousOn μ₂ (Metric.sphere c r))
    (x : ℝ³) :
    sphereStokesDL c r (fun y ↦ μ₁ y + μ₂ y) x =
      sphereStokesDL c r μ₁ x + sphereStokesDL c r μ₂ x := by
  have hres (μ : ℝ³ → ℝ³) (hμ : ContinuousOn μ (Metric.sphere c r)) :
      ContinuousOn (fun z : ℝ³ ↦ μ (c + r • z)) (Metric.sphere (0 : ℝ³) 1) :=
    hμ.comp (continuous_const.add (continuous_id.const_smul r)).continuousOn fun z hz ↦ by
      rw [Metric.mem_sphere, dist_zero_right] at hz
      rw [Metric.mem_sphere, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg hr.le, hz, mul_one]
  rw [sphereStokesDL_eq_unit c hr, sphereStokesDL_eq_unit c hr, sphereStokesDL_eq_unit c hr,
    sphereStokesDL_def, sphereStokesDL_def, sphereStokesDL_def, sphereIntegral_def,
    sphereIntegral_def, sphereIntegral_def]
  simp only [zero_add, one_pow, one_smul]
  rw [← integral_add (integrable_unitStokesDL_of_continuous (hres μ₁ h₁) _)
    (integrable_unitStokesDL_of_continuous (hres μ₂ h₂) _)]
  refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
  simp [stressletKernel_def, inner_add_right, mul_add, add_smul]

end IntegrabilityAndLinearity

end Papers.arxiv_2104_14068

end
