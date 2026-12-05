module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guo-Dong Hong, Chun-Yen Shen, "The Group
   Action Method and Radial Projection", arXiv:2111.12327, https://arxiv.org/abs/2111.12327.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_12327.Basic
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.Analysis.Convolution

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.Jacobian
import TauCeti.Analysis.Fourier.Continuous
import TauCeti.Analysis.Fourier.LpSpace

/-!
# Radial Radon Transform and Spherical Plancherel Identity

Formalization of the radial Radon transform and the spherical $L^2$ Plancherel identity for
homogeneous weights from Section 3.1 of Guo-Dong Hong and Chun-Yen Shen,
*The Group Action Method and Radial Projection* (`arXiv:2111.12327`, lines 365–517):

1. **Radial Radon transform (`radialRadonTransform`)**: for a real Schwartz function
   $g \in \mathcal{S}(\mathbb{R}^d)$, basepoint $x \in \mathbb{R}^d$, and unit direction
   $\omega \in \mathbb{S}^{d-1}$, the weighted ray integral
   $\int_0^\infty g(x - t\omega) t^{d-1} \, dt$.
2. **Spherical Plancherel identity (`spatial_weight_eq_spherical_plancherel`)**: for $1 \le d$,
   $g \in \mathcal{S}(\mathbb{R}^d)$, $x \in \mathbb{R}^d$, and a continuous weight $W$
   homogeneous of degree $d/2$ with polynomial growth and $O(t^{-d})$ Fourier decay on
   $y \mapsto g(x - y) W(y)$,
   $$\int_{\mathbb{R}^d} g(x - y) W(y)^2 \Bigl(\int_0^\infty g(x - uy) u^{d-1} \, du\Bigr) \, dy
     = \int_{\mathbb{S}^{d-1}} \Bigl\Vert\int_0^\infty
       \widehat{g_x(\cdot) W(\cdot)}(t\omega) \, t^{d/2 - 1} \, dt\Bigr\Vert^2 \, d\omega.$$

## Main declarations

- `Papers.arxiv_2111_12327.radialRadonTransform`: weighted ray integral
  $\int_0^\infty g(x - t\omega) t^{d-1} \, dt$ for `g : 𝓢(EuclideanSpace ℝ (Fin d), ℝ)`.
- `Papers.arxiv_2111_12327.spatial_weight_eq_spherical_plancherel`: spherical $L^2$ Plancherel
  identity for spatial weights homogeneous of degree $d / 2$.

## Source correspondence

- `main.tex` (Section 3.1, lines 389–395):
  `radialRadonTransform`.
- `main.tex` (Section 3.1, Proposition 3.1, lines 400–517):
  `spatial_weight_eq_spherical_plancherel`.
-/

public section

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Real FourierTransform RealInnerProductSpace Convolution SchwartzMap

namespace Papers.arxiv_2111_12327

section RadialRadon

variable {d : ℕ}

/-- The weighted radial ray integral `∫ t in Ioi 0, g (x - t • ω) * t ^ (d - 1)` for a real
Schwartz function `g : 𝓢(EuclideanSpace ℝ (Fin d), ℝ)`, basepoint `x`, and unit direction `ω`. -/
@[expose] noncomputable def radialRadonTransform (g : 𝓢(EuclideanSpace ℝ (Fin d), ℝ))
    (x : EuclideanSpace ℝ (Fin d)) (ω : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) : ℝ :=
  ∫ t in Ioi (0 : ℝ), g (x - t • (ω : EuclideanSpace ℝ (Fin d))) * t ^ (d - 1)

lemma radialRadonTransform_def (g : 𝓢(EuclideanSpace ℝ (Fin d), ℝ))
    (x : EuclideanSpace ℝ (Fin d)) (ω : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    radialRadonTransform g x ω =
      ∫ t in Ioi (0 : ℝ), g (x - t • (ω : EuclideanSpace ℝ (Fin d))) * t ^ (d - 1) :=
  rfl

private noncomputable def radialLineSchwartz (g : 𝓢(EuclideanSpace ℝ (Fin d), ℝ))
    (x : EuclideanSpace ℝ (Fin d)) (ω : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) : 𝓢(ℝ, ℝ) :=
  have hω : ‖(ω : EuclideanSpace ℝ (Fin d))‖ = 1 := mem_sphere_zero_iff_norm.mp ω.2
  have hanti : AntilipschitzWith 1 (fun t : ℝ ↦ x - t • (ω : EuclideanSpace ℝ (Fin d))) := by
    intro t₁ t₂
    rw [ENNReal.coe_one, one_mul, edist_dist, edist_dist, Real.dist_eq]
    dsimp only
    rw [dist_eq_norm]
    have hdiff : (x - t₁ • (ω : EuclideanSpace ℝ (Fin d))) -
        (x - t₂ • (ω : EuclideanSpace ℝ (Fin d))) =
        (t₂ - t₁) • (ω : EuclideanSpace ℝ (Fin d)) := by
      rw [sub_smul]
      abel
    rw [hdiff, norm_smul, Real.norm_eq_abs, hω, mul_one, abs_sub_comm]
  have htemp : Function.HasTemperateGrowth (fun t : ℝ ↦ x - t • (ω : EuclideanSpace ℝ (Fin d))) :=
    (Function.HasTemperateGrowth.const x).sub
      ((ContinuousLinearMap.id ℝ ℝ).smulRight (ω : EuclideanSpace ℝ (Fin d))).hasTemperateGrowth
  SchwartzMap.compCLMOfAntilipschitz ℝ htemp hanti g

private lemma radialLineSchwartz_apply (g : 𝓢(EuclideanSpace ℝ (Fin d), ℝ))
    (x : EuclideanSpace ℝ (Fin d)) (ω : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) (t : ℝ) :
    radialLineSchwartz g x ω t = g (x - t • (ω : EuclideanSpace ℝ (Fin d))) :=
  rfl

private lemma integrable_radialLine_pow (g : 𝓢(EuclideanSpace ℝ (Fin d), ℝ))
    (x : EuclideanSpace ℝ (Fin d)) (ω : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) (m : ℕ) :
    Integrable (fun t : ℝ ↦ g (x - t • (ω : EuclideanSpace ℝ (Fin d))) * t ^ m) := by
  have hpow : Function.HasTemperateGrowth (fun t : ℝ ↦ t ^ m) :=
    Function.HasTemperateGrowth.pow (ContinuousLinearMap.id ℝ ℝ).hasTemperateGrowth m
  let h : 𝓢(ℝ, ℝ) := SchwartzMap.smulLeftCLM ℝ (fun t : ℝ ↦ t ^ m) (radialLineSchwartz g x ω)
  have heq : (fun t : ℝ ↦ g (x - t • (ω : EuclideanSpace ℝ (Fin d))) * t ^ m) = ⇑h := by
    ext t
    rw [mul_comm, ← smul_eq_mul, ← radialLineSchwartz_apply,
      ← SchwartzMap.smulLeftCLM_apply_apply (𝕜 := ℝ) hpow]
  rw [heq]
  exact h.integrable

@[simp]
lemma radialRadonTransform_zero (x : EuclideanSpace ℝ (Fin d))
    (ω : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    radialRadonTransform (0 : 𝓢(EuclideanSpace ℝ (Fin d), ℝ)) x ω = 0 := by
  simp [radialRadonTransform_def]

@[simp]
lemma radialRadonTransform_neg (g : 𝓢(EuclideanSpace ℝ (Fin d), ℝ))
    (x : EuclideanSpace ℝ (Fin d)) (ω : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    radialRadonTransform (-g) x ω = -radialRadonTransform g x ω := by
  simp [radialRadonTransform_def, neg_mul, integral_neg]

@[simp]
lemma radialRadonTransform_smul (c : ℝ) (g : 𝓢(EuclideanSpace ℝ (Fin d), ℝ))
    (x : EuclideanSpace ℝ (Fin d)) (ω : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    radialRadonTransform (c • g) x ω = c * radialRadonTransform g x ω := by
  simp only [radialRadonTransform_def, smul_apply, smul_eq_mul, mul_assoc]
  exact integral_const_mul c _

@[simp]
lemma radialRadonTransform_add (g₁ g₂ : 𝓢(EuclideanSpace ℝ (Fin d), ℝ))
    (x : EuclideanSpace ℝ (Fin d)) (ω : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    radialRadonTransform (g₁ + g₂) x ω =
      radialRadonTransform g₁ x ω + radialRadonTransform g₂ x ω := by
  simp only [radialRadonTransform_def, add_apply, add_mul]
  exact integral_add (integrable_radialLine_pow g₁ x ω (d - 1)).integrableOn
    (integrable_radialLine_pow g₂ x ω (d - 1)).integrableOn

end RadialRadon

section PolarAndChangeOfVariables

private lemma integrable_polar_unitSphereProd {d : ℕ} (hd : 1 ≤ d) {F : Type*}
    [NormedAddCommGroup F] {f : EuclideanSpace ℝ (Fin d) → F}
    (hf : Integrable f) :
    Integrable
      (fun p : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × Ioi (0 : ℝ) ↦
        f (p.2.1 • (p.1 : EuclideanSpace ℝ (Fin d))))
      ((volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere.prod
        (Measure.volumeIoiPow (d - 1))) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    ⟨⟨EuclideanSpace.single ⟨0, hd⟩ 1, 0, by simp⟩⟩
  let μ : Measure (EuclideanSpace ℝ (Fin d)) := volume
  have hcomp : Integrable (fun y : ({(0 : EuclideanSpace ℝ (Fin d))}ᶜ : Set _) ↦ f y.1)
      (μ.comap (↑)) :=
    (integrableOn_iff_comap_subtypeVal (measurableSet_singleton _).compl).mp hf.integrableOn
  have hmp := μ.measurePreserving_homeomorphUnitSphereProd
  have hiff := hmp.integrable_comp_emb (Homeomorph.measurableEmbedding _)
    (g := fun p : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × Ioi (0 : ℝ) ↦
      f (p.2.1 • (p.1 : EuclideanSpace ℝ (Fin d))))
  have heq : ((fun p : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × Ioi (0 : ℝ) ↦
      f (p.2.1 • (p.1 : EuclideanSpace ℝ (Fin d)))) ∘
      homeomorphUnitSphereProd (EuclideanSpace ℝ (Fin d))) =
      fun y : ({(0 : EuclideanSpace ℝ (Fin d))}ᶜ : Set _) ↦ f y.1 := by
    ext y
    have hy0 : (y : EuclideanSpace ℝ (Fin d)) ≠ 0 := y.2
    simp [smul_inv_smul₀ (norm_ne_zero_iff.mpr hy0)]
  rw [heq] at hiff
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := finrank_euclideanSpace_fin
  rw [hfin] at hiff
  exact hiff.mp hcomp

private lemma integrable_polar_sections {d : ℕ} (hd : 1 ≤ d) {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : EuclideanSpace ℝ (Fin d) → F}
    (hf : Integrable f) :
    (∀ᵐ ω : sphere (0 : EuclideanSpace ℝ (Fin d)) 1
      ∂(volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere,
      IntegrableOn (fun t : ℝ ↦ t ^ (d - 1) • f (t • (ω : EuclideanSpace ℝ (Fin d)))) (Ioi 0)) ∧
    Integrable
      (fun ω : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
        ∫ t in Ioi (0 : ℝ), t ^ (d - 1) * ‖f (t • (ω : EuclideanSpace ℝ (Fin d)))‖)
      (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    ⟨⟨EuclideanSpace.single ⟨0, hd⟩ 1, 0, by simp⟩⟩
  have hprod := integrable_polar_unitSphereProd hd hf
  rw [MeasureTheory.integrable_prod_iff hprod.aestronglyMeasurable] at hprod
  refine ⟨?_, ?_⟩
  · filter_upwards [hprod.1] with ω hω
    simp only [Measure.volumeIoiPow, ENNReal.ofReal] at hω
    rw [integrable_withDensity_iff_integrable_smul] at hω
    · rw [integrableOn_iff_comap_subtypeVal measurableSet_Ioi]
      refine hω.congr (ae_of_all _ fun t ↦ ?_)
      simp [NNReal.smul_def, Real.coe_toNNReal _ (pow_nonneg t.2.out.le _)]
    · exact (measurable_subtype_coe.pow_const _).real_toNNReal
  · refine hprod.2.congr (ae_of_all _ fun ω ↦ ?_)
    simp only [Measure.volumeIoiPow, ENNReal.ofReal]
    rw [integral_withDensity_eq_integral_smul (μ := (volume : Measure ℝ).comap Subtype.val),
      integral_subtype_comap (α := ℝ) (s := Ioi (0 : ℝ)) (μ := volume) measurableSet_Ioi
        fun a : ℝ ↦ Real.toNNReal (a ^ (d - 1)) • ‖f (a • (ω : EuclideanSpace ℝ (Fin d)))‖,
      setIntegral_congr_fun (E := ℝ) (s := Ioi (0 : ℝ)) (μ := volume) measurableSet_Ioi
        fun t ht ↦ ?_]
    · rw [NNReal.smul_def, Real.coe_toNNReal _ (pow_nonneg ht.out.le _), smul_eq_mul]
    · exact (measurable_subtype_coe.pow_const _).real_toNNReal

private lemma integral_polar_toSphere {d : ℕ} (hd : 1 ≤ d) {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : EuclideanSpace ℝ (Fin d) → F}
    (hf : Integrable f) :
    ∫ y : EuclideanSpace ℝ (Fin d), f y =
      ∫ ω : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        (∫ t in Ioi (0 : ℝ), t ^ (d - 1) • f (t • (ω : EuclideanSpace ℝ (Fin d))))
          ∂volume.toSphere := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    ⟨⟨EuclideanSpace.single ⟨0, hd⟩ 1, 0, by simp⟩⟩
  let μ : Measure (EuclideanSpace ℝ (Fin d)) := volume
  have h1 : ∫ y : EuclideanSpace ℝ (Fin d), f y =
      ∫ y : ({(0 : EuclideanSpace ℝ (Fin d))}ᶜ : Set _), f y.1 ∂(μ.comap (↑)) := by
    rw [integral_subtype_comap (measurableSet_singleton _).compl f, restrict_compl_singleton]
  have h2 := μ.measurePreserving_homeomorphUnitSphereProd.integral_comp
    (Homeomorph.measurableEmbedding _) (fun p ↦ f ((homeomorphUnitSphereProd _).symm p).1)
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := finrank_euclideanSpace_fin
  simp only [Homeomorph.symm_apply_apply, homeomorphUnitSphereProd_symm_apply_coe, hfin] at h2
  have hprod := integrable_polar_unitSphereProd hd hf
  rw [h1, h2, MeasureTheory.integral_prod _ hprod]
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  simp only [Measure.volumeIoiPow, ENNReal.ofReal]
  rw [integral_withDensity_eq_integral_smul (μ := (volume : Measure ℝ).comap Subtype.val),
    integral_subtype_comap (α := ℝ) (s := Ioi (0 : ℝ)) (μ := volume) measurableSet_Ioi
      fun a : ℝ ↦ Real.toNNReal (a ^ (d - 1)) • f (a • (ω : EuclideanSpace ℝ (Fin d)))]
  · refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    rw [NNReal.smul_def, Real.coe_toNNReal _ (pow_nonneg ht.out.le _)]
  · exact (measurable_subtype_coe.pow_const _).real_toNNReal

private lemma integral_Ioi_mul_right {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {t : ℝ} (ht : 0 < t) (h : ℝ → F) :
    ∫ s in Ioi (0 : ℝ), h s = ∫ u in Ioi (0 : ℝ), t • h (u * t) := by
  have himg : (fun u : ℝ ↦ u * t) '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
    ext s
    simp only [mem_image, mem_Ioi]
    constructor
    · rintro ⟨u, hu, rfl⟩; exact mul_pos hu ht
    · intro hs; exact ⟨s / t, div_pos hs ht, div_mul_cancel₀ s ht.ne'⟩
  have hderiv : ∀ u ∈ Ioi (0 : ℝ),
      HasFDerivWithinAt (fun u : ℝ ↦ u * t) (ContinuousLinearMap.toSpanSingleton ℝ t) (Ioi 0) u :=
    fun u _ ↦ (by simpa using (hasDerivAt_id u).mul_const t :
      HasDerivAt _ t u).hasFDerivAt.hasFDerivWithinAt
  have hinj : InjOn (fun u : ℝ ↦ u * t) (Ioi (0 : ℝ)) := fun _ _ _ _ h_eq ↦
    mul_right_cancel₀ ht.ne' h_eq
  calc
    ∫ s in Ioi (0 : ℝ), h s = ∫ s in (fun u : ℝ ↦ u * t) '' Ioi (0 : ℝ), h s := by rw [himg]
    _ = ∫ u in Ioi (0 : ℝ), |(ContinuousLinearMap.toSpanSingleton ℝ t).det| • h (u * t) :=
        MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul
          volume measurableSet_Ioi hderiv hinj h
    _ = ∫ u in Ioi (0 : ℝ), t • h (u * t) := by
        simp [abs_of_pos ht]

private lemma integrableOn_Ioi_mul_right_iff {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {t : ℝ} (ht : 0 < t) (h : ℝ → F) :
    IntegrableOn h (Ioi 0) ↔ IntegrableOn (fun u : ℝ ↦ t • h (u * t)) (Ioi 0) := by
  have himg : (fun u : ℝ ↦ u * t) '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
    ext s
    simp only [mem_image, mem_Ioi]
    constructor
    · rintro ⟨u, hu, rfl⟩; exact mul_pos hu ht
    · intro hs; exact ⟨s / t, div_pos hs ht, div_mul_cancel₀ s ht.ne'⟩
  have hderiv : ∀ u ∈ Ioi (0 : ℝ),
      HasFDerivWithinAt (fun u : ℝ ↦ u * t) (ContinuousLinearMap.toSpanSingleton ℝ t) (Ioi 0) u :=
    fun u _ ↦ (by simpa using (hasDerivAt_id u).mul_const t :
      HasDerivAt _ t u).hasFDerivAt.hasFDerivWithinAt
  have hinj : InjOn (fun u : ℝ ↦ u * t) (Ioi (0 : ℝ)) := fun _ _ _ _ h_eq ↦
    mul_right_cancel₀ ht.ne' h_eq
  calc
    IntegrableOn h (Ioi 0) ↔ IntegrableOn h ((fun u : ℝ ↦ u * t) '' Ioi 0) := by rw [himg]
    _ ↔ IntegrableOn (fun u : ℝ ↦ |(ContinuousLinearMap.toSpanSingleton ℝ t).det| • h (u * t))
          (Ioi 0) :=
        MeasureTheory.integrableOn_image_iff_integrableOn_abs_det_fderiv_smul
          volume measurableSet_Ioi hderiv hinj h
    _ ↔ IntegrableOn (fun u : ℝ ↦ t • h (u * t)) (Ioi 0) := by
        simp [abs_of_pos ht]

private lemma integral_Ioi_inv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (h : ℝ → F) :
    ∫ u in Ioi (0 : ℝ), h u = ∫ s in Ioi (0 : ℝ), (s ^ 2)⁻¹ • h s⁻¹ := by
  have himg : Inv.inv '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
    ext u
    simp only [mem_image, mem_Ioi]
    constructor
    · rintro ⟨s, hs, rfl⟩; exact inv_pos.mpr hs
    · intro hu; exact ⟨u⁻¹, inv_pos.mpr hu, inv_inv u⟩
  have hderiv : ∀ s ∈ Ioi (0 : ℝ),
      HasFDerivWithinAt (Inv.inv : ℝ → ℝ)
        (ContinuousLinearMap.toSpanSingleton ℝ (-(s ^ 2)⁻¹)) (Ioi 0) s :=
    fun s (hs : 0 < s) ↦ (hasDerivAt_inv hs.ne').hasFDerivAt.hasFDerivWithinAt
  have hinj : InjOn (Inv.inv : ℝ → ℝ) (Ioi (0 : ℝ)) := fun _ _ _ _ h_eq ↦ inv_injective h_eq
  calc
    ∫ u in Ioi (0 : ℝ), h u = ∫ u in Inv.inv '' Ioi (0 : ℝ), h u := by rw [himg]
    _ = ∫ s in Ioi (0 : ℝ),
          |(ContinuousLinearMap.toSpanSingleton ℝ (-(s ^ 2)⁻¹)).det| • h s⁻¹ :=
        MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul
          volume measurableSet_Ioi hderiv hinj h
    _ = ∫ s in Ioi (0 : ℝ), (s ^ 2)⁻¹ • h s⁻¹ := by
        refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
        simp [abs_neg, abs_inv, abs_of_nonneg (sq_nonneg s)]

private lemma integrableOn_Ioi_inv_iff {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (h : ℝ → F) :
    IntegrableOn h (Ioi 0) ↔ IntegrableOn (fun s : ℝ ↦ (s ^ 2)⁻¹ • h s⁻¹) (Ioi 0) := by
  have himg : Inv.inv '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
    ext u
    simp only [mem_image, mem_Ioi]
    constructor
    · rintro ⟨s, hs, rfl⟩; exact inv_pos.mpr hs
    · intro hu; exact ⟨u⁻¹, inv_pos.mpr hu, inv_inv u⟩
  have hderiv : ∀ s ∈ Ioi (0 : ℝ),
      HasFDerivWithinAt (Inv.inv : ℝ → ℝ)
        (ContinuousLinearMap.toSpanSingleton ℝ (-(s ^ 2)⁻¹)) (Ioi 0) s :=
    fun s (hs : 0 < s) ↦ (hasDerivAt_inv hs.ne').hasFDerivAt.hasFDerivWithinAt
  have hinj : InjOn (Inv.inv : ℝ → ℝ) (Ioi (0 : ℝ)) := fun _ _ _ _ h_eq ↦ inv_injective h_eq
  calc
    IntegrableOn h (Ioi 0) ↔ IntegrableOn h (Inv.inv '' Ioi 0) := by rw [himg]
    _ ↔ IntegrableOn (fun s : ℝ ↦
          |(ContinuousLinearMap.toSpanSingleton ℝ (-(s ^ 2)⁻¹)).det| • h s⁻¹) (Ioi 0) :=
        MeasureTheory.integrableOn_image_iff_integrableOn_abs_det_fderiv_smul
          volume measurableSet_Ioi hderiv hinj h
    _ ↔ IntegrableOn (fun s : ℝ ↦ (s ^ 2)⁻¹ • h s⁻¹) (Ioi 0) := by
        refine integrableOn_congr_fun (fun s _ ↦ ?_) measurableSet_Ioi
        simp [abs_neg, abs_inv, abs_of_nonneg (sq_nonneg s)]

private lemma fourier_comp_smul {d : ℕ} {u : ℝ} (hu : u ≠ 0)
    (f : EuclideanSpace ℝ (Fin d) → ℂ) (ξ : EuclideanSpace ℝ (Fin d)) :
    𝓕 (fun y : EuclideanSpace ℝ (Fin d) ↦ f (u • y)) ξ =
      ((|u| ^ d)⁻¹ : ℂ) * 𝓕 f (u⁻¹ • ξ) := by
  let E := EuclideanSpace ℝ (Fin d)
  have himg : (fun y : E ↦ u • y) '' univ = univ := by
    ext z
    simp only [mem_image, mem_univ]
    exact iff_true_intro ⟨u⁻¹ • z, trivial, smul_inv_smul₀ hu z⟩
  have hderiv : ∀ y ∈ (univ : Set E),
      HasFDerivWithinAt (fun y : E ↦ u • y) (u • ContinuousLinearMap.id ℝ E) univ y :=
    fun y _ ↦ ((hasFDerivAt_id y).const_smul u).hasFDerivWithinAt
  have hinj : InjOn (fun y : E ↦ u • y) univ := fun _ _ _ _ h_eq ↦ smul_right_injective E hu h_eq
  have hdet : |(u • ContinuousLinearMap.id ℝ E).det| = |u| ^ d := by
    rw [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_smul, ContinuousLinearMap.coe_id,
      LinearMap.det_smul, LinearMap.det_id, mul_one, finrank_euclideanSpace_fin, abs_pow]
  rw [Real.fourier_eq, Real.fourier_eq]
  have hsub : ∫ z : E, 𝐞 (-⟪z, u⁻¹ • ξ⟫) • f z =
      ∫ y : E, (|u| ^ d) • (𝐞 (-⟪u • y, u⁻¹ • ξ⟫) • f (u • y)) := by
    calc
      ∫ z : E, 𝐞 (-⟪z, u⁻¹ • ξ⟫) • f z =
          ∫ z in (fun y : E ↦ u • y) '' univ, 𝐞 (-⟪z, u⁻¹ • ξ⟫) • f z := by
        rw [himg, setIntegral_univ]
      _ = ∫ y in univ, |(u • ContinuousLinearMap.id ℝ E).det| •
            (𝐞 (-⟪u • y, u⁻¹ • ξ⟫) • f (u • y)) :=
        MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul
          volume MeasurableSet.univ hderiv hinj _
      _ = ∫ y : E, (|u| ^ d) • (𝐞 (-⟪u • y, u⁻¹ • ξ⟫) • f (u • y)) := by
        rw [setIntegral_univ, hdet]
  rw [hsub, integral_smul]
  have hinner : ∀ y : E, ⟪u • y, u⁻¹ • ξ⟫ = ⟪y, ξ⟫ := by
    intro y
    rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    ring_nf
    simp [hu]
  simp only [hinner]
  rw [← smul_eq_mul, Complex.real_smul, Complex.ofReal_pow]
  simp only [smul_eq_mul]
  rw [← mul_assoc,
    inv_mul_cancel₀ (pow_ne_zero d (Complex.ofReal_ne_zero.mpr (abs_ne_zero.mpr hu))), one_mul]

private lemma integral_mul_star_fourier {d : ℕ} {f₁ f₂ : EuclideanSpace ℝ (Fin d) → ℂ}
    (hf₁ : Integrable f₁) (hf₁₂ : MemLp f₁ 2) (hf₂ : Integrable f₂) (hf₂₂ : MemLp f₂ 2) :
    ∫ y : EuclideanSpace ℝ (Fin d), f₁ y * star (f₂ y) =
      ∫ ξ : EuclideanSpace ℝ (Fin d), 𝓕 f₁ ξ * star (𝓕 f₂ ξ) := by
  have hpl := MeasureTheory.Lp.inner_fourier_eq (hf₂₂.toLp f₂) (hf₁₂.toLp f₁)
  have h1 : inner ℂ (hf₂₂.toLp f₂) (hf₁₂.toLp f₁) =
      ∫ y : EuclideanSpace ℝ (Fin d), f₁ y * star (f₂ y) := by
    rw [MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hf₂₂.coeFn_toLp, hf₁₂.coeFn_toLp] with y hy₂ hy₁
    rw [hy₂, hy₁, RCLike.inner_apply, starRingEnd_apply]
  have h2 : inner ℂ (𝓕 (hf₂₂.toLp f₂)) (𝓕 (hf₁₂.toLp f₁)) =
      ∫ ξ : EuclideanSpace ℝ (Fin d), 𝓕 f₁ ξ * star (𝓕 f₂ ξ) := by
    rw [MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hf₂.coeFn_fourier_toLp hf₂₂, hf₁.coeFn_fourier_toLp hf₁₂] with ξ hξ₂ hξ₁
    rw [hξ₂, hξ₁, RCLike.inner_apply, starRingEnd_apply]
  rw [← h1, ← h2, hpl]

end PolarAndChangeOfVariables

section RadialWeightDecay

private lemma integrable_of_rapidDecay {d : ℕ} (hd : 1 ≤ d) {f : EuclideanSpace ℝ (Fin d) → ℂ}
    (hf_cont : Continuous f)
    (hf_dec : ∀ k : ℕ, ∃ C : ℝ, ∀ y : EuclideanSpace ℝ (Fin d),
      (1 + ‖y‖) ^ k * ‖f y‖ ≤ C) :
    Integrable f := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    ⟨⟨EuclideanSpace.single ⟨0, hd⟩ 1, 0, by simp⟩⟩
  obtain ⟨C, hC⟩ := hf_dec (d + 1)
  have hC0 : 0 ≤ C := le_trans (by positivity) (hC 0)
  have hrad : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ C * (1 + ‖y‖) ^ (-(d + 1 : ℝ))) := by
    rw [integrable_fun_norm_addHaar (μ := volume)
      (f := fun r : ℝ ↦ C * (1 + r) ^ (-(d + 1 : ℝ)))]
    have hdom : IntegrableOn (fun r : ℝ ↦ C * (1 + r) ^ (-2 : ℝ)) (Ioi 0) := by
      have hint : IntegrableOn (fun r : ℝ ↦ (1 + r) ^ (-2 : ℝ)) (Ioi 0) := by
        have h1 := integrableOn_Ioi_rpow_of_lt (show (-2 : ℝ) < -1 by norm_num) zero_lt_one
        have himg : (fun r : ℝ ↦ 1 + r) '' Ioi (0 : ℝ) = Ioi (1 : ℝ) := by
          ext u
          simp only [mem_image, mem_Ioi]
          constructor
          · rintro ⟨r, hr, rfl⟩; linarith
          · intro hu; exact ⟨u - 1, by linarith, add_sub_cancel 1 u⟩
        have hderiv : ∀ r ∈ Ioi (0 : ℝ),
            HasFDerivWithinAt (fun r : ℝ ↦ 1 + r)
              (ContinuousLinearMap.toSpanSingleton ℝ 1) (Ioi 0) r :=
          fun r _ ↦ by
            simpa using ((hasDerivAt_id r).const_add (1 : ℝ)).hasFDerivAt.hasFDerivWithinAt
        have hinj : InjOn (fun r : ℝ ↦ 1 + r) (Ioi (0 : ℝ)) := fun _ _ _ _ h_eq ↦
          add_left_cancel h_eq
        rw [← himg, MeasureTheory.integrableOn_image_iff_integrableOn_abs_det_fderiv_smul
          volume measurableSet_Ioi hderiv hinj] at h1
        simpa using h1
      exact hint.const_mul C
    refine hdom.mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : 0 < r)
    have hr1 : 1 ≤ 1 + r := by linarith
    simp only [finrank_euclideanSpace_fin, smul_eq_mul]
    rw [Real.norm_of_nonneg (by positivity)]
    have hpow_le : r ^ (d - 1) * (1 + r) ^ (-(d + 1 : ℝ)) ≤ (1 + r) ^ (-2 : ℝ) := by
      calc
        r ^ (d - 1) * (1 + r) ^ (-(d + 1 : ℝ))
            ≤ (1 + r) ^ (d - 1) * (1 + r) ^ (-(d + 1 : ℝ)) := by
              gcongr
              linarith
        _ = (1 + r) ^ ((d - 1 : ℕ) : ℝ) * (1 + r) ^ (-(d + 1 : ℝ)) := by
              rw [Real.rpow_natCast]
        _ = (1 + r) ^ (((d - 1 : ℕ) : ℝ) + -(d + 1 : ℝ)) := by
              rw [← Real.rpow_add (by linarith)]
        _ ≤ (1 + r) ^ (-2 : ℝ) := by
              refine Real.rpow_le_rpow_of_exponent_le hr1 ?_
              have hd_cast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
                simpa using Nat.cast_sub (R := ℝ) hd
              linarith
    calc
      r ^ (d - 1) * (C * (1 + r) ^ (-(d + 1 : ℝ)))
          = C * (r ^ (d - 1) * (1 + r) ^ (-(d + 1 : ℝ))) := by ring
      _ ≤ C * (1 + r) ^ (-2 : ℝ) := mul_le_mul_of_nonneg_left hpow_le hC0
  refine hrad.mono' hf_cont.aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
  have hy1 : 0 < 1 + ‖y‖ := by positivity
  have hzy : ‖f y‖ ≤ C * (1 + ‖y‖) ^ (-(d + 1 : ℝ)) := by
    have h1 := hC y
    rw [← Real.rpow_natCast, Nat.cast_add, Nat.cast_one] at h1
    rw [Real.rpow_neg hy1.le, inv_eq_one_div, mul_one_div, le_div_iff₀ (by positivity)]
    linarith
  exact hzy

private lemma memLp_two_of_rapidDecay {d : ℕ} (hd : 1 ≤ d) {f : EuclideanSpace ℝ (Fin d) → ℂ}
    (hf_cont : Continuous f)
    (hf_dec : ∀ k : ℕ, ∃ C : ℝ, ∀ y : EuclideanSpace ℝ (Fin d),
      (1 + ‖y‖) ^ k * ‖f y‖ ≤ C) :
    MemLp f 2 := by
  have hf_sq_dec : ∀ k : ℕ, ∃ C : ℝ, ∀ y : EuclideanSpace ℝ (Fin d),
      (1 + ‖y‖) ^ k * ‖((‖f y‖ ^ 2 : ℝ) : ℂ)‖ ≤ C := by
    intro k
    obtain ⟨C, hC⟩ := hf_dec k
    have hC0 : 0 ≤ C := le_trans (by positivity) (hC 0)
    refine ⟨C ^ 2, fun y ↦ ?_⟩
    rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
    have h1 : 1 ≤ (1 + ‖y‖) ^ k := one_le_pow₀ (by linarith [norm_nonneg y])
    calc
      (1 + ‖y‖) ^ k * ‖f y‖ ^ 2 ≤ ((1 + ‖y‖) ^ k * ‖f y‖) ^ 2 := by
        nlinarith [norm_nonneg (f y), sq_nonneg (‖f y‖)]
      _ ≤ C ^ 2 := pow_le_pow_left₀ (by positivity) (hC y) 2
  have hint2 := integrable_of_rapidDecay hd (by fun_prop) hf_sq_dec
  rw [memLp_two_iff_integrable_sq_norm hf_cont.aestronglyMeasurable]
  exact (Complex.reCLM.integrable_comp hint2).congr
    (ae_of_all _ fun y ↦ Complex.ofReal_re (‖f y‖ ^ 2))

private lemma schwartz_translate_reflect_rapidDecay {d : ℕ}
    (g : 𝓢(EuclideanSpace ℝ (Fin d), ℝ)) (x : EuclideanSpace ℝ (Fin d))
    (W : EuclideanSpace ℝ (Fin d) → ℝ)
    (hW_growth : ∃ (m : ℕ) (C : ℝ), ∀ y : EuclideanSpace ℝ (Fin d), |W y| ≤ C * (1 + ‖y‖) ^ m) :
    ∀ k : ℕ, ∃ C : ℝ, ∀ y : EuclideanSpace ℝ (Fin d),
      (1 + ‖y‖) ^ k * ‖((g (x - y) * W y : ℝ) : ℂ)‖ ≤ C := by
  obtain ⟨m, CW, hCW⟩ := hW_growth
  have hCW0 : 0 ≤ CW := le_trans (abs_nonneg _) (by simpa using hCW 0)
  intro k
  obtain ⟨Cg, hCg_pos, hCg⟩ := g.decay (k + m) 0
  let C₀ : ℝ := max Cg (SchwartzMap.seminorm ℝ 0 0 g)
  have hC₀_pos : 0 < C₀ := lt_of_lt_of_le hCg_pos (le_max_left _ _)
  refine ⟨(1 + ‖x‖) ^ (k + m) * (2 ^ (k + m) * (2 * C₀)) * CW, fun y ↦ ?_⟩
  simp only [Complex.norm_real, Real.norm_eq_abs, abs_mul]
  have h1y : 1 + ‖y‖ ≤ (1 + ‖x‖) * (1 + ‖x - y‖) := by
    have hny : ‖y‖ ≤ ‖x‖ + ‖x - y‖ := by
      calc
        ‖y‖ = ‖x - (x - y)‖ := by abel_nf
        _ ≤ ‖x‖ + ‖x - y‖ := norm_sub_le _ _
    nlinarith [norm_nonneg x, norm_nonneg (x - y)]
  have h_one_add : (1 + ‖x - y‖) ^ (k + m) * |g (x - y)| ≤ 2 ^ (k + m) * (2 * C₀) := by
    have hsup := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ)
      (m := (k + m, 0)) (le_refl _) (le_refl _) g (x - y)
    simp only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at hsup
    refine hsup.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [Seminorm.finset_sup_apply, ← NNReal.coe_mk (2 * C₀) (by positivity), NNReal.coe_le_coe,
      Finset.sup_le_iff]
    rintro ⟨a, b⟩ hab
    rw [Finset.mem_Iic, Prod.mk_le_mk, Nat.le_zero] at hab
    rcases hab with ⟨ha, rfl⟩
    refine SchwartzMap.seminorm_le_bound ℝ a 0 g (mul_nonneg zero_le_two hC₀_pos.le) fun z ↦ ?_
    have hz : ‖z‖ ^ (k + m) * |g z| ≤ C₀ := by
      have h1 : ‖z‖ ^ (k + m) * ‖iteratedFDeriv ℝ 0 (⇑g) z‖ ≤ C₀ :=
        (hCg z).trans (le_max_left Cg _)
      simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using h1
    have hz0 : |g z| ≤ C₀ := by
      have h1 : ‖g z‖ ≤ C₀ := (g.norm_le_seminorm ℝ z).trans (le_max_right Cg _)
      simpa [Real.norm_eq_abs] using h1
    simp only [norm_iteratedFDeriv_zero, Real.norm_eq_abs]
    have hza : ‖z‖ ^ a ≤ 1 + ‖z‖ ^ (k + m) := by
      rcases le_or_gt ‖z‖ 1 with hz1 | hz1
      · exact (pow_le_one₀ (norm_nonneg z) hz1).trans
          (by linarith [pow_nonneg (norm_nonneg z) (k + m)])
      · exact (pow_le_pow_right₀ hz1.le ha).trans (by linarith)
    calc
      ‖z‖ ^ a * |g z| ≤ (1 + ‖z‖ ^ (k + m)) * |g z| :=
        mul_le_mul_of_nonneg_right hza (abs_nonneg _)
      _ = |g z| + ‖z‖ ^ (k + m) * |g z| := by ring
      _ ≤ C₀ + C₀ := add_le_add hz0 hz
      _ = 2 * C₀ := by ring
  have h_rearrange : (1 + ‖y‖) ^ (k + m) * |g (x - y)| ≤
      (1 + ‖x‖) ^ (k + m) * (2 ^ (k + m) * (2 * C₀)) := by
    calc
      (1 + ‖y‖) ^ (k + m) * |g (x - y)|
          ≤ ((1 + ‖x‖) * (1 + ‖x - y‖)) ^ (k + m) * |g (x - y)| := by gcongr
      _ = (1 + ‖x‖) ^ (k + m) * ((1 + ‖x - y‖) ^ (k + m) * |g (x - y)|) := by
          rw [mul_pow, mul_assoc]
      _ ≤ (1 + ‖x‖) ^ (k + m) * (2 ^ (k + m) * (2 * C₀)) := by gcongr
  calc
    (1 + ‖y‖) ^ k * (|g (x - y)| * |W y|)
        ≤ (1 + ‖y‖) ^ k * (|g (x - y)| * (CW * (1 + ‖y‖) ^ m)) := by
          gcongr
          exact hCW y
    _ = ((1 + ‖y‖) ^ (k + m) * |g (x - y)|) * CW := by
          rw [pow_add]
          ring
    _ ≤ ((1 + ‖x‖) ^ (k + m) * (2 ^ (k + m) * (2 * C₀))) * CW := by
          gcongr

end RadialWeightDecay

section SphericalPlancherel

section SmoothNormRpow

open scoped ContDiff

/-- Smoothness of `y ↦ ‖y‖ ^ p` away from `0`. -/
lemma contDiffOn_norm_rpow_compl_zero {d : ℕ} (p : ℝ) :
    ContDiffOn ℝ ∞ (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ p)
      ({(0 : EuclideanSpace ℝ (Fin d))}ᶜ) := by
  let E := EuclideanSpace ℝ (Fin d)
  have hsq : ContDiff ℝ ∞ (fun y : E ↦ ⟪y, y⟫) := ContDiff.inner ℝ contDiff_id contDiff_id
  have h1 : ContDiffOn ℝ ∞ (fun y : E ↦ ⟪y, y⟫ ^ (p / 2)) ({(0 : E)}ᶜ) := by
    refine hsq.contDiffOn.rpow_const_of_ne fun y (hy : y ≠ 0) ↦ ?_
    rw [real_inner_self_eq_norm_sq]
    exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hy)
  refine h1.congr fun y _ ↦ ?_
  rw [real_inner_self_eq_norm_sq, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg y)]
  congr 1
  ring

/-- Homogeneous derivative bound `‖D^j (‖·‖ ^ p) y‖ ≤ M * ‖y‖ ^ (p - j)` for `y ≠ 0`. -/
lemma norm_iteratedFDeriv_norm_rpow_le {d : ℕ} (p : ℝ) (j : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ y : EuclideanSpace ℝ (Fin d), y ≠ 0 →
      ‖iteratedFDeriv ℝ j (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖ ^ p) y‖ ≤
        M * ‖y‖ ^ (p - j) := by
  let E := EuclideanSpace ℝ (Fin d)
  let h : E → ℝ := fun z ↦ ‖z‖ ^ p
  let S : Set E := {(0 : E)}ᶜ
  have hS_open : IsOpen S := isOpen_compl_singleton
  have hh_smooth : ContDiffOn ℝ ∞ h S := contDiffOn_norm_rpow_compl_zero p
  have hcont_on : ContinuousOn (fun u : E ↦ ‖iteratedFDeriv ℝ j h u‖) (sphere (0 : E) 1) := by
    have hcontS : ContinuousOn (fun u : E ↦ ‖iteratedFDerivWithin ℝ j h S u‖) S :=
      (hh_smooth.continuousOn_iteratedFDerivWithin (by simp) hS_open.uniqueDiffOn).norm
    refine (hcontS.congr fun u hu ↦ ?_).mono fun u hu h0 ↦ by
      rw [mem_sphere_zero_iff_norm] at hu
      simp [mem_singleton_iff.mp h0] at hu
    rw [iteratedFDerivWithin_of_isOpen j hS_open hu]
  obtain ⟨M, hM⟩ := isCompact_sphere (0 : E) 1 |>.exists_bound_of_continuousOn hcont_on
  refine ⟨max M 0, le_max_right _ _, fun y hy ↦ ?_⟩
  set r : ℝ := ‖y‖
  have hr : 0 < r := norm_pos_iff.mpr hy
  set u : E := r⁻¹ • y
  have hu_mem : u ∈ sphere (0 : E) 1 := by
    simp [u, r, norm_smul, inv_mul_cancel₀ hr.ne']
  have huS : u ∈ S := by
    intro h0
    simp [mem_singleton_iff.mp h0] at hu_mem
  have hy_eq : r • u = y := smul_inv_smul₀ hr.ne' y
  let e : E ≃L[ℝ] E :=
    { toFun := fun z ↦ r • z
      invFun := fun z ↦ r⁻¹ • z
      left_inv := fun z ↦ inv_smul_smul₀ hr.ne' z
      right_inv := fun z ↦ smul_inv_smul₀ hr.ne' z
      map_add' := fun z₁ z₂ ↦ smul_add r z₁ z₂
      map_smul' := fun c z ↦ smul_comm r c z
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have he_apply : ∀ z : E, e z = r • z := fun _ ↦ rfl
  have hyS : y ∈ S := hy
  have he_pre : e ⁻¹' S = S := by
    ext z
    simp [S, he_apply, hr.ne']
  have hscale_eq : EqOn (h ∘ e) (fun z : E ↦ r ^ p * h z) S := by
    intro z _
    simp [h, he_apply, norm_smul, abs_of_pos hr, Real.mul_rpow hr.le (norm_nonneg z)]
  have hderiv_eq : iteratedFDerivWithin ℝ j (h ∘ e) S u =
      iteratedFDerivWithin ℝ j (fun z : E ↦ r ^ p * h z) S u :=
    iteratedFDerivWithin_congr hscale_eq huS j
  have hleft : iteratedFDerivWithin ℝ j (h ∘ e) S u =
      (iteratedFDeriv ℝ j h y).compContinuousLinearMap (fun _ ↦ (e : E →L[ℝ] E)) := by
    have heu : e u ∈ S := by
      simpa [he_apply, hy_eq] using hyS
    have hcomp := e.iteratedFDerivWithin_comp_right h hS_open.uniqueDiffOn heu j
    rw [he_pre, iteratedFDerivWithin_of_isOpen j hS_open huS,
      iteratedFDerivWithin_of_isOpen j hS_open heu] at hcomp
    simp only [he_apply, hy_eq, iteratedFDerivWithin_of_isOpen j hS_open huS] at hcomp ⊢
    exact hcomp
  have hright : iteratedFDerivWithin ℝ j (fun z : E ↦ r ^ p * h z) S u =
      r ^ p • iteratedFDeriv ℝ j h u := by
    rw [iteratedFDerivWithin_of_isOpen j hS_open huS]
    have hconst := iteratedFDeriv_const_smul_apply (i := j)
      (hf := (hh_smooth.contDiffAt (hS_open.mem_nhds huS)).of_le (by simp)) (a := r ^ p)
    exact hconst
  have hbound_u : ‖iteratedFDeriv ℝ j h u‖ ≤ max M 0 :=
    (le_abs_self _).trans ((hM u hu_mem).trans (le_max_left M 0))
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun m ↦ ?_
  have hm_eq : iteratedFDeriv ℝ j h y m =
      (r ^ p • iteratedFDeriv ℝ j h u) (fun i ↦ r⁻¹ • m i) := by
    rw [← hright, ← hderiv_eq, hleft, ContinuousMultilinearMap.compContinuousLinearMap_apply]
    congr 1
    ext i : 1
    rw [ContinuousLinearEquiv.coe_coe, he_apply, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  rw [hm_eq, smul_apply, norm_smul,
    Real.norm_of_nonneg (Real.rpow_nonneg hr.le p)]
  calc
    r ^ p * ‖iteratedFDeriv ℝ j h u (fun i ↦ r⁻¹ • m i)‖
        ≤ r ^ p * (‖iteratedFDeriv ℝ j h u‖ * ∏ i, ‖r⁻¹ • m i‖) := by
          gcongr
          exact ContinuousMultilinearMap.le_opNorm _ _
    _ = r ^ p * (‖iteratedFDeriv ℝ j h u‖ * (r⁻¹ ^ j * ∏ i, ‖m i‖)) := by
          simp [norm_smul, abs_of_pos hr, Finset.prod_mul_distrib]
    _ = ‖iteratedFDeriv ℝ j h u‖ * (r ^ p / r ^ (j : ℝ)) * ∏ i, ‖m i‖ := by
          rw [inv_pow, Real.rpow_natCast, div_eq_mul_inv]
          ring
    _ = ‖iteratedFDeriv ℝ j h u‖ * r ^ (p - j) * ∏ i, ‖m i‖ := by
          rw [← Real.rpow_sub hr]
    _ ≤ max M 0 * r ^ (p - j) * ∏ i, ‖m i‖ := by
          gcongr

end SmoothNormRpow

private lemma integrableOn_Ioc_zero_one_rpow {a : ℝ} (ha : -1 < a) :
    IntegrableOn (fun t : ℝ ↦ t ^ a) (Ioc 0 1) := by
  have himg : Inv.inv '' Ioi (1 : ℝ) = Ioo (0 : ℝ) 1 := by
    ext t
    simp only [mem_image, mem_Ioi, mem_Ioo]
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact ⟨inv_pos.mpr (zero_lt_one.trans hs), inv_lt_one_of_one_lt₀ hs⟩
    · rintro ⟨ht0, ht1⟩
      exact ⟨t⁻¹, one_lt_inv₀ ht0 |>.mpr ht1, inv_inv t⟩
  have hderiv : ∀ s ∈ Ioi (1 : ℝ),
      HasFDerivWithinAt (Inv.inv : ℝ → ℝ)
        (ContinuousLinearMap.toSpanSingleton ℝ (-(s ^ 2)⁻¹)) (Ioi 1) s :=
    fun s (hs : 1 < s) ↦ (hasDerivAt_inv (zero_lt_one.trans hs).ne').hasFDerivAt.hasFDerivWithinAt
  have hinj : InjOn (Inv.inv : ℝ → ℝ) (Ioi (1 : ℝ)) := fun _ _ _ _ h_eq ↦ inv_injective h_eq
  have h1 : IntegrableOn (fun s : ℝ ↦ s ^ (-a - 2)) (Ioi 1) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
  have h2 : IntegrableOn
      (fun s : ℝ ↦ |(ContinuousLinearMap.toSpanSingleton ℝ (-(s ^ 2)⁻¹)).det| • s⁻¹ ^ a)
      (Ioi 1) := by
    refine h1.congr_fun (fun s (hs : 1 < s) ↦ ?_) measurableSet_Ioi
    have hs0 : 0 < s := zero_lt_one.trans hs
    simp only [ContinuousLinearMap.det_toSpanSingleton, abs_neg, abs_inv,
      abs_of_nonneg (sq_nonneg s), smul_eq_mul]
    rw [Real.inv_rpow hs0.le, ← Real.rpow_natCast s 2, ← Real.rpow_neg hs0.le,
      ← Real.rpow_neg hs0.le, ← Real.rpow_add hs0]
    congr 1
    ring
  have h2_img : IntegrableOn (fun t : ℝ ↦ t ^ a) (Inv.inv '' Ioi (1 : ℝ)) :=
    (MeasureTheory.integrableOn_image_iff_integrableOn_abs_det_fderiv_smul
      volume measurableSet_Ioi hderiv hinj (fun t : ℝ ↦ t ^ a)).mpr h2
  rw [himg] at h2_img
  exact h2_img.congr_set_ae Ioo_ae_eq_Ioc.symm

private lemma integrableOn_Ioi_fourier_weight {d : ℕ} (hd : 1 ≤ d)
    {Φ : EuclideanSpace ℝ (Fin d) → ℂ} (hΦ_cont : Continuous Φ)
    {C₀ C₁ : ℝ}
    (hΦ_bdd : ∀ ξ, ‖Φ ξ‖ ≤ C₀)
    (hΦ_dec : ∀ (ω : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) (t : ℝ), 1 ≤ t →
      ‖Φ (t • (ω : EuclideanSpace ℝ (Fin d)))‖ ≤ C₁ * t ^ (-(d : ℝ)))
    (ω : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    IntegrableOn
      (fun t : ℝ ↦ Φ (t • (ω : EuclideanSpace ℝ (Fin d))) *
        ((t ^ ((d : ℝ) / 2 - 1) : ℝ) : ℂ))
      (Ioi 0) := by
  have hsplit : (Ioi (0 : ℝ)) = Ioc (0 : ℝ) 1 ∪ Ioi (1 : ℝ) :=
    (Ioc_union_Ioi_eq_Ioi zero_le_one).symm
  rw [hsplit]
  refine IntegrableOn.union ?_ ?_
  · have hmeas : AEStronglyMeasurable
        (fun t : ℝ ↦ Φ (t • (ω : EuclideanSpace ℝ (Fin d))) *
          ((t ^ ((d : ℝ) / 2 - 1) : ℝ) : ℂ))
        (volume.restrict (Ioc 0 1)) := by
      refine (hΦ_cont.comp (continuous_id.smul continuous_const)).aestronglyMeasurable.mul ?_
      refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioc
      refine Complex.continuous_ofReal.comp_continuousOn ?_
      exact ContinuousOn.rpow_const continuousOn_id fun t ht ↦ Or.inl ht.1.ne'
    have hdom : IntegrableOn (fun t : ℝ ↦ C₀ * t ^ ((d : ℝ) / 2 - 1)) (Ioc 0 1) :=
      (integrableOn_Ioc_zero_one_rpow (by
        have : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd
        linarith)).const_mul C₀
    refine hdom.mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg ht.1.le _)]
    exact mul_le_mul_of_nonneg_right (hΦ_bdd _) (Real.rpow_nonneg ht.1.le _)
  · have hmeas : AEStronglyMeasurable
        (fun t : ℝ ↦ Φ (t • (ω : EuclideanSpace ℝ (Fin d))) *
          ((t ^ ((d : ℝ) / 2 - 1) : ℝ) : ℂ))
        (volume.restrict (Ioi 1)) := by
      refine (hΦ_cont.comp (continuous_id.smul continuous_const)).aestronglyMeasurable.mul ?_
      refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      refine Complex.continuous_ofReal.comp_continuousOn ?_
      exact ContinuousOn.rpow_const continuousOn_id fun t ht ↦ Or.inl (zero_lt_one.trans ht).ne'
    have hdom : IntegrableOn (fun t : ℝ ↦ C₁ * t ^ (-(d : ℝ) / 2 - 1)) (Ioi 1) := by
      refine (integrableOn_Ioi_rpow_of_lt (show (-(d : ℝ) / 2 - 1 : ℝ) < -1 by
        have : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd
        linarith) zero_lt_one).const_mul C₁
    refine hdom.mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 1 < t)
    have ht0 : 0 < t := zero_lt_one.trans ht
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg ht0.le _)]
    calc
      ‖Φ (t • (ω : EuclideanSpace ℝ (Fin d)))‖ * t ^ ((d : ℝ) / 2 - 1)
          ≤ (C₁ * t ^ (-(d : ℝ))) * t ^ ((d : ℝ) / 2 - 1) :=
            mul_le_mul_of_nonneg_right (hΦ_dec ω t ht.le) (Real.rpow_nonneg ht0.le _)
      _ = C₁ * (t ^ (-(d : ℝ)) * t ^ ((d : ℝ) / 2 - 1)) := by ring
      _ = C₁ * t ^ (-(d : ℝ) / 2 - 1) := by
            rw [← Real.rpow_add ht0]
            congr 2
            ring

/-- Spherical Plancherel identity for spatial weights homogeneous of degree `d / 2`. -/
lemma spatial_weight_eq_spherical_plancherel {d : ℕ} (hd : 1 ≤ d)
    (g : 𝓢(EuclideanSpace ℝ (Fin d), ℝ)) (x : EuclideanSpace ℝ (Fin d))
    (W : EuclideanSpace ℝ (Fin d) → ℝ) (hW_cont : Continuous W)
    (hW_hom : ∀ (u : ℝ) (y : EuclideanSpace ℝ (Fin d)), 0 < u →
      W (u • y) = u ^ ((d : ℝ) / 2) * W y)
    (hW_growth : ∃ (m : ℕ) (C : ℝ), ∀ y : EuclideanSpace ℝ (Fin d), |W y| ≤ C * (1 + ‖y‖) ^ m)
    (hW_fourier_dec : ∃ C : ℝ, 0 ≤ C ∧ ∀ (ω : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) (t : ℝ),
      1 ≤ t →
        ‖𝓕 (fun y : EuclideanSpace ℝ (Fin d) ↦ ((g (x - y) * W y : ℝ) : ℂ))
          (t • (ω : EuclideanSpace ℝ (Fin d)))‖ ≤ C * t ^ (-(d : ℝ))) :
    ∫ y : EuclideanSpace ℝ (Fin d),
      g (x - y) * (W y) ^ 2 *
        (∫ u in Ioi (0 : ℝ), g (x - u • y) * u ^ (d - 1)) =
      ∫ ω : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        ‖∫ t in Ioi (0 : ℝ),
          𝓕 (fun y : EuclideanSpace ℝ (Fin d) ↦ ((g (x - y) * W y : ℝ) : ℂ))
            (t • (ω : EuclideanSpace ℝ (Fin d))) *
          ((t ^ ((d : ℝ) / 2 - 1) : ℝ) : ℂ)‖ ^ 2 ∂volume.toSphere := by
  let E := EuclideanSpace ℝ (Fin d)
  let φ : E → ℂ := fun y ↦ ((g (x - y) * W y : ℝ) : ℂ)
  have hφ_cont : Continuous φ :=
    Complex.continuous_ofReal.comp
      ((g.continuous.comp (continuous_const.sub continuous_id)).mul hW_cont)
  have hφ_dec := schwartz_translate_reflect_rapidDecay g x W hW_growth
  have hφ_int : Integrable φ := integrable_of_rapidDecay hd hφ_cont hφ_dec
  have hφ_memLp2 : MemLp φ 2 := memLp_two_of_rapidDecay hd hφ_cont hφ_dec
  have hW0 : W 0 = 0 := by
    have h2 := hW_hom 2 0 zero_lt_two
    rw [smul_zero] at h2
    have hne : (2 : ℝ) ^ ((d : ℝ) / 2) - 1 ≠ 0 := by
      have hgt : (1 : ℝ) < (2 : ℝ) ^ ((d : ℝ) / 2) :=
        Real.one_lt_rpow one_lt_two (by have : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd; linarith)
      exact sub_ne_zero.mpr hgt.ne'
    have hprod : ((2 : ℝ) ^ ((d : ℝ) / 2) - 1) * W 0 = 0 := by linear_combination -h2
    exact (mul_eq_zero.mp hprod).resolve_left hne
  have hW_sq_growth : ∃ (m : ℕ) (C : ℝ), ∀ y : E, |(W y) ^ 2| ≤ C * (1 + ‖y‖) ^ m := by
    obtain ⟨m, C, hC⟩ := hW_growth
    have hC0 : 0 ≤ C := le_trans (abs_nonneg _) (by simpa using hC 0)
    refine ⟨2 * m, C ^ 2, fun y ↦ ?_⟩
    rw [abs_pow]
    calc
      |W y| ^ 2 ≤ (C * (1 + ‖y‖) ^ m) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hC y) 2
      _ = C ^ 2 * (1 + ‖y‖) ^ (2 * m) := by rw [mul_pow, ← pow_mul]; ring
  have hray_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ (ω : sphere (0 : E) 1),
      ∫ u in Ioi (0 : ℝ), |g (x - u • (ω : E))| * u ^ (d - 1) ≤ M := by
    obtain ⟨C₁, hC₁⟩ := schwartz_translate_reflect_rapidDecay g x (fun _ ↦ (1 : ℝ))
      ⟨0, 1, fun _ ↦ by simp⟩ (d + 1)
    have hC₁0 : 0 ≤ C₁ := le_trans (by positivity) (hC₁ 0)
    have hdom_int : IntegrableOn (fun u : ℝ ↦ C₁ * (1 + u) ^ (-2 : ℝ)) (Ioi 0) := by
      have hint : IntegrableOn (fun u : ℝ ↦ (1 + u) ^ (-2 : ℝ)) (Ioi 0) := by
        have h1 := integrableOn_Ioi_rpow_of_lt (show (-2 : ℝ) < -1 by norm_num) zero_lt_one
        have himg : (fun u : ℝ ↦ 1 + u) '' Ioi (0 : ℝ) = Ioi (1 : ℝ) := by
          ext v
          simp only [mem_image, mem_Ioi]
          constructor
          · rintro ⟨u, hu, rfl⟩; linarith
          · intro hv; exact ⟨v - 1, by linarith, add_sub_cancel 1 v⟩
        have hderiv : ∀ u ∈ Ioi (0 : ℝ),
            HasFDerivWithinAt (fun u : ℝ ↦ 1 + u)
              (ContinuousLinearMap.toSpanSingleton ℝ 1) (Ioi 0) u :=
          fun u _ ↦ by
            simpa using ((hasDerivAt_id u).const_add (1 : ℝ)).hasFDerivAt.hasFDerivWithinAt
        have hinj : InjOn (fun u : ℝ ↦ 1 + u) (Ioi (0 : ℝ)) := fun _ _ _ _ h_eq ↦
          add_left_cancel h_eq
        rw [← himg, MeasureTheory.integrableOn_image_iff_integrableOn_abs_det_fderiv_smul
          volume measurableSet_Ioi hderiv hinj] at h1
        simpa using h1
      exact hint.const_mul C₁
    refine ⟨max (∫ u in Ioi (0 : ℝ), C₁ * (1 + u) ^ (-2 : ℝ)) 0, le_max_right _ _, fun ω ↦ ?_⟩
    have hline_abs : IntegrableOn (fun u : ℝ ↦ |g (x - u • (ω : E))| * u ^ (d - 1)) (Ioi 0) := by
      refine (integrable_radialLine_pow g x ω (d - 1)).abs.integrableOn.congr_fun
        (fun u (hu : 0 < u) ↦ ?_) measurableSet_Ioi
      dsimp only
      rw [abs_mul, abs_of_pos (pow_pos hu _)]
    refine (setIntegral_mono_on hline_abs hdom_int
      measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_).trans (le_max_left _ _)
    have hω_norm : ‖(ω : E)‖ = 1 := mem_sphere_zero_iff_norm.mp ω.2
    have hu_norm : ‖u • (ω : E)‖ = u := by
      rw [norm_smul, Real.norm_of_nonneg hu.le, hω_norm, mul_one]
    have hpt : (1 + u) ^ (d + 1) * |g (x - u • (ω : E))| ≤ C₁ := by
      have h1 := hC₁ (u • (ω : E))
      simpa [hu_norm, Complex.norm_real, Real.norm_eq_abs] using h1
    have hu1 : 0 < 1 + u := by linarith
    have hg_le : |g (x - u • (ω : E))| ≤ C₁ * (1 + u) ^ (-(d + 1 : ℝ)) := by
      have h1 := hpt
      rw [← Real.rpow_natCast, Nat.cast_add, Nat.cast_one] at h1
      rw [Real.rpow_neg hu1.le, inv_eq_one_div, mul_one_div, le_div_iff₀ (by positivity)]
      linarith
    calc
      |g (x - u • (ω : E))| * u ^ (d - 1)
          ≤ C₁ * (1 + u) ^ (-(d + 1 : ℝ)) * u ^ (d - 1) :=
            mul_le_mul_of_nonneg_right hg_le (pow_nonneg hu.le _)
      _ = C₁ * (u ^ (d - 1) * (1 + u) ^ (-(d + 1 : ℝ))) := by ring
      _ ≤ C₁ * (1 + u) ^ (-2 : ℝ) := by
            refine mul_le_mul_of_nonneg_left ?_ hC₁0
            calc
              u ^ (d - 1) * (1 + u) ^ (-(d + 1 : ℝ))
                  ≤ (1 + u) ^ (d - 1) * (1 + u) ^ (-(d + 1 : ℝ)) := by
                    gcongr
                    linarith
              _ = (1 + u) ^ (((d - 1 : ℕ) : ℝ) + -(d + 1 : ℝ)) := by
                    rw [← Real.rpow_natCast, ← Real.rpow_add hu1]
              _ ≤ (1 + u) ^ (-2 : ℝ) := by
                    refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
                    have hd_cast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
                      simpa using Nat.cast_sub (R := ℝ) hd
                    linarith
  obtain ⟨M_ray, hM_ray_pos, hM_ray⟩ := hray_bdd
  have hW_sph_bdd : ∃ M_W : ℝ, 0 ≤ M_W ∧ ∀ (ω : sphere (0 : E) 1), |W ω| ≤ M_W := by
    obtain ⟨M, hM⟩ :=
      isCompact_sphere (0 : E) 1 |>.exists_bound_of_continuousOn hW_cont.continuousOn
    refine ⟨max M 0, le_max_right _ _, fun ω ↦ ?_⟩
    have h1 : |W ω| ≤ M := by simpa [Real.norm_eq_abs] using hM ω ω.2
    exact h1.trans (le_max_left M 0)
  obtain ⟨M_W, hM_W_pos, hM_W⟩ := hW_sph_bdd
  -- Step 1: Fubini swap between y ∈ ℝ^d and u ∈ (0, ∞), then Plancherel in y
  have h_joint1 : Integrable
      (fun p : E × ℝ ↦ g (x - p.1) * (W p.1) ^ 2 * (g (x - p.2 • p.1) * p.2 ^ (d - 1)))
      (volume.prod (volume.restrict (Ioi 0))) := by
    have hmeas : AEStronglyMeasurable
        (fun p : E × ℝ ↦ g (x - p.1) * (W p.1) ^ 2 * (g (x - p.2 • p.1) * p.2 ^ (d - 1)))
        (volume.prod (volume.restrict (Ioi 0))) := by
      fun_prop
    rw [MeasureTheory.integrable_prod_iff hmeas]
    refine ⟨ae_of_all _ fun y ↦ ?_, ?_⟩
    · by_cases hy0 : y = 0
      · subst hy0
        simp [hW0]
      · have hr : 0 < ‖y‖ := norm_pos_iff.mpr hy0
        let ωy : sphere (0 : E) 1 :=
          ⟨‖y‖⁻¹ • y, by simp [norm_smul, inv_mul_cancel₀ hr.ne']⟩
        have h_eq : ∀ u : ℝ, g (x - u • y) * u ^ (d - 1) =
            ‖y‖ ^ (-(d - 1 : ℕ) : ℤ) * (g (x - (u * ‖y‖) • (ωy : E)) * (u * ‖y‖) ^ (d - 1)) := by
          intro u
          have huy : u • y = (u * ‖y‖) • (ωy : E) := by
            simp [ωy, smul_smul, mul_assoc, mul_inv_cancel₀ hr.ne']
          rw [huy, mul_pow, zpow_neg, zpow_natCast]
          have : ‖y‖ ^ (d - 1) ≠ 0 := pow_ne_zero _ hr.ne'
          field_simp
        have hint_u : IntegrableOn
            (fun u : ℝ ↦ g (x - (u * ‖y‖) • (ωy : E)) * (u * ‖y‖) ^ (d - 1)) (Ioi 0) := by
          have h0 : IntegrableOn
              (fun t : ℝ ↦ g (x - t • (ωy : E)) * t ^ (d - 1)) (Ioi 0) :=
            (integrable_radialLine_pow g x ωy (d - 1)).integrableOn
          rw [integrableOn_Ioi_mul_right_iff hr] at h0
          have hcm : IntegrableOn
              (fun u : ℝ ↦ ‖y‖⁻¹ * (‖y‖ • (g (x - (u * ‖y‖) • (ωy : E)) * (u * ‖y‖) ^ (d - 1))))
              (Ioi 0) := h0.const_mul ‖y‖⁻¹
          refine hcm.congr_fun (fun u _ ↦ ?_) measurableSet_Ioi
          simp [smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hr.ne']
        have hint_u2 : IntegrableOn (fun u : ℝ ↦ g (x - u • y) * u ^ (d - 1)) (Ioi 0) := by
          have hcm : IntegrableOn
              (fun u : ℝ ↦ ‖y‖ ^ (-(d - 1 : ℕ) : ℤ) *
                (g (x - (u * ‖y‖) • (ωy : E)) * (u * ‖y‖) ^ (d - 1))) (Ioi 0) :=
            hint_u.const_mul _
          exact hcm.congr_fun (fun u _ ↦ (h_eq u).symm) measurableSet_Ioi
        exact hint_u2.const_mul (g (x - y) * (W y) ^ 2)
    · have hg_ref : Integrable (fun y : E ↦ (M_W ^ 2 * M_ray) * |g (x - y)|) := by
        have hcomp : Integrable (fun y : E ↦ g (x - y)) := by
          have := (g.integrable (μ := volume)).comp_sub_left x
          simpa [sub_eq_add_neg] using this
        exact hcomp.abs.const_mul (M_W ^ 2 * M_ray)
      refine hg_ref.mono' hmeas.norm.integral_prod_right' (ae_of_all _ fun y ↦ ?_)
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      by_cases hy0 : y = 0
      · subst hy0
        simp only [sub_zero, hW0, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          mul_zero, smul_zero, zero_mul, norm_zero, integral_zero]
        positivity
      · have hr : 0 < ‖y‖ := norm_pos_iff.mpr hy0
        let ωy : sphere (0 : E) 1 :=
          ⟨‖y‖⁻¹ • y, by simp [norm_smul, inv_mul_cancel₀ hr.ne']⟩
        have hy_eq : ‖y‖ • (ωy : E) = y := smul_inv_smul₀ hr.ne' y
        have hWy : (W y) ^ 2 = ‖y‖ ^ d * (W ωy) ^ 2 := by
          conv_lhs => rw [← hy_eq]
          rw [hW_hom ‖y‖ ωy hr, mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul hr.le,
            Nat.cast_ofNat, div_mul_cancel₀ (d : ℝ) two_ne_zero, Real.rpow_natCast]
        have h_inner : ∫ u in Ioi (0 : ℝ), ‖g (x - y) * (W y) ^ 2 *
            (g (x - u • y) * u ^ (d - 1))‖ =
            |g (x - y)| * (W ωy) ^ 2 *
              ∫ s in Ioi (0 : ℝ), |g (x - s • (ωy : E))| * s ^ (d - 1) := by
          simp only [Real.norm_eq_abs, abs_mul, abs_pow, sq_abs]
          rw [integral_const_mul]
          have hsub := integral_Ioi_mul_right hr
            (fun s : ℝ ↦ |g (x - s • (ωy : E))| * |s| ^ (d - 1))
          have h_eq2 : ∀ u : ℝ, |g (x - u • y)| * |u| ^ (d - 1) =
              ‖y‖ ^ (-(d : ℤ)) *
                (‖y‖ • (|g (x - (u * ‖y‖) • (ωy : E))| * |u * ‖y‖| ^ (d - 1))) := by
            intro u
            have huy : u • y = (u * ‖y‖) • (ωy : E) := by
              simp [ωy, smul_smul, mul_assoc, mul_inv_cancel₀ hr.ne']
            rw [huy, abs_mul, abs_of_pos hr, mul_pow, smul_eq_mul, zpow_neg, zpow_natCast]
            have : ‖y‖ ^ d ≠ 0 := pow_ne_zero d hr.ne'
            have hd_split : ‖y‖ ^ d = ‖y‖ * ‖y‖ ^ (d - 1) := by
              cases d with
              | zero => omega
              | succ k => simp [pow_succ']
            rw [hd_split]
            field_simp
          rw [setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ h_eq2 u, integral_const_mul,
            ← hsub, hWy]
          have h_nonneg_s : ∀ s ∈ Ioi (0 : ℝ),
              |g (x - s • (ωy : E))| * |s| ^ (d - 1) = |g (x - s • (ωy : E))| * s ^ (d - 1) :=
            fun s (hs : 0 < s) ↦ by rw [abs_of_pos hs]
          rw [setIntegral_congr_fun measurableSet_Ioi h_nonneg_s]
          have : ‖y‖ ^ d ≠ 0 := pow_ne_zero d hr.ne'
          rw [zpow_neg, zpow_natCast]
          field_simp
        rw [h_inner]
        have hWω_sq : (W ωy) ^ 2 ≤ M_W ^ 2 := by
          have hsq : |W ωy| ^ 2 ≤ M_W ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) (hM_W ωy) 2
          rwa [sq_abs] at hsq
        have hint_nonneg : 0 ≤ ∫ s in Ioi (0 : ℝ), |g (x - s • (ωy : E))| * s ^ (d - 1) :=
          setIntegral_nonneg measurableSet_Ioi fun s hs ↦
            mul_nonneg (abs_nonneg _) (pow_nonneg hs.le _)
        calc
          |g (x - y)| * (W ωy) ^ 2 * ∫ s in Ioi (0 : ℝ), |g (x - s • (ωy : E))| * s ^ (d - 1)
              ≤ |g (x - y)| * M_W ^ 2 * M_ray :=
                mul_le_mul (mul_le_mul_of_nonneg_left hWω_sq (abs_nonneg _)) (hM_ray ωy)
                  hint_nonneg (by positivity)
          _ = (M_W ^ 2 * M_ray) * |g (x - y)| := by ring
  -- Lift spatial integral to ℂ and apply Fubini + Plancherel + scaling
  have h_step1 : ((∫ y : E, g (x - y) * (W y) ^ 2 *
      (∫ u in Ioi (0 : ℝ), g (x - u • y) * u ^ (d - 1)) : ℝ) : ℂ) =
      ∫ u in Ioi (0 : ℝ), ((u ^ (-((d : ℝ) / 2) - 1) : ℝ) : ℂ) *
        ∫ ξ : E, 𝓕 φ ξ * star (𝓕 φ (u⁻¹ • ξ)) := by
    have h_fub : ∫ y : E, g (x - y) * (W y) ^ 2 *
        (∫ u in Ioi (0 : ℝ), g (x - u • y) * u ^ (d - 1)) =
        ∫ u in Ioi (0 : ℝ), u ^ (d - 1) *
          ∫ y : E, (g (x - y) * W y) * (g (x - u • y) * W y) := by
      have h1 : ∀ y : E, g (x - y) * (W y) ^ 2 *
          (∫ u in Ioi (0 : ℝ), g (x - u • y) * u ^ (d - 1)) =
          ∫ u in Ioi (0 : ℝ), g (x - y) * (W y) ^ 2 * (g (x - u • y) * u ^ (d - 1)) :=
        fun y ↦ (integral_const_mul _ _).symm
      simp_rw [h1]
      rw [MeasureTheory.integral_integral_swap h_joint1]
      refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
      have h2 : ∀ y : E, g (x - y) * (W y) ^ 2 * (g (x - u • y) * u ^ (d - 1)) =
          u ^ (d - 1) * ((g (x - y) * W y) * (g (x - u • y) * W y)) := fun y ↦ by ring
      simp_rw [h2]
      exact integral_const_mul _ _
    have h_lift : ((∫ u in Ioi (0 : ℝ), u ^ (d - 1) *
        ∫ y : E, (g (x - y) * W y) * (g (x - u • y) * W y) : ℝ) : ℂ) =
        ∫ u in Ioi (0 : ℝ), ((u ^ (d - 1) *
          ∫ y : E, (g (x - y) * W y) * (g (x - u • y) * W y) : ℝ) : ℂ) :=
      (integral_ofReal (μ := volume.restrict (Ioi (0 : ℝ)))).symm
    rw [h_fub, h_lift]
    refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_
    have h_lift2 : ((∫ y : E, (g (x - y) * W y) * (g (x - u • y) * W y) : ℝ) : ℂ) =
        ∫ y : E, (((g (x - y) * W y) * (g (x - u • y) * W y) : ℝ) : ℂ) :=
      integral_ofReal.symm
    rw [Complex.ofReal_mul, Complex.ofReal_pow, h_lift2]
    have h_y_eq : ∀ y : E, (((g (x - y) * W y) * (g (x - u • y) * W y) : ℝ) : ℂ) =
        ((u ^ (-((d : ℝ) / 2)) : ℝ) : ℂ) * (φ y * star (φ (u • y))) := by
      intro y
      have hWy : W y = u ^ (-((d : ℝ) / 2)) * W (u • y) := by
        rw [hW_hom u y hu, ← mul_assoc, ← Real.rpow_add hu, neg_add_cancel, Real.rpow_zero,
          one_mul]
      simp only [φ, Complex.star_def, Complex.conj_ofReal]
      push_cast
      rw [hWy]
      push_cast
      ring
    simp_rw [h_y_eq]
    rw [integral_const_mul]
    have hφu_cont : Continuous (fun y : E ↦ φ (u • y)) := by fun_prop
    have hφu_dec : ∀ k : ℕ, ∃ C : ℝ, ∀ y : E, (1 + ‖y‖) ^ k * ‖φ (u • y)‖ ≤ C := by
      intro k
      obtain ⟨C, hC⟩ := hφ_dec k
      let c : ℝ := max 1 u⁻¹
      refine ⟨c ^ k * C, fun y ↦ ?_⟩
      have h1 : 1 + ‖y‖ ≤ c * (1 + ‖u • y‖) := by
        rw [norm_smul, Real.norm_of_nonneg hu.le]
        have hc1 : 1 ≤ c := le_max_left _ _
        have hcu : 1 ≤ c * u := by
          calc
            1 = u⁻¹ * u := (inv_mul_cancel₀ hu.ne').symm
            _ ≤ c * u := mul_le_mul_of_nonneg_right (le_max_right _ _) hu.le
        nlinarith [norm_nonneg y]
      calc
        (1 + ‖y‖) ^ k * ‖φ (u • y)‖
            ≤ (c * (1 + ‖u • y‖)) ^ k * ‖φ (u • y)‖ := by gcongr
        _ = c ^ k * ((1 + ‖u • y‖) ^ k * ‖φ (u • y)‖) := by rw [mul_pow, mul_assoc]
        _ ≤ c ^ k * C := mul_le_mul_of_nonneg_left (hC (u • y)) (by positivity)
    rw [integral_mul_star_fourier hφ_int hφ_memLp2
      (integrable_of_rapidDecay hd hφu_cont hφu_dec)
      (memLp_two_of_rapidDecay hd hφu_cont hφu_dec)]
    have h_fscale : ∀ ξ : E, 𝓕 φ ξ * star (𝓕 (fun y : E ↦ φ (u • y)) ξ) =
        ((u ^ d : ℝ) : ℂ)⁻¹ * (𝓕 φ ξ * star (𝓕 φ (u⁻¹ • ξ))) := by
      intro ξ
      rw [fourier_comp_smul hu.ne' φ, star_mul, abs_of_pos hu, ← Complex.ofReal_pow,
        ← Complex.ofReal_inv, Complex.star_def, Complex.conj_ofReal]
      ring
    simp_rw [h_fscale]
    rw [integral_const_mul]
    rw [← mul_assoc, ← mul_assoc]
    congr 1
    have h_pow : (u : ℂ) ^ (d - 1) * ((u ^ (-((d : ℝ) / 2)) : ℝ) : ℂ) * ((u ^ d : ℝ) : ℂ)⁻¹ =
        ((u ^ (-((d : ℝ) / 2) - 1) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_pow, ← Complex.ofReal_inv, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
      congr 1
      have hd_cast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
        simpa using Nat.cast_sub (R := ℝ) hd
      rw [← Real.rpow_natCast u (d - 1), ← Real.rpow_natCast u d, hd_cast,
        ← Real.rpow_neg hu.le, ← Real.rpow_add hu, ← Real.rpow_add hu]
      congr 1
      ring
    exact h_pow
  -- Step 2: Change of variables u = s⁻¹ on (0, ∞)
  have h_step2 : (∫ u in Ioi (0 : ℝ), ((u ^ (-((d : ℝ) / 2) - 1) : ℝ) : ℂ) *
      ∫ ξ : E, 𝓕 φ ξ * star (𝓕 φ (u⁻¹ • ξ))) =
      ∫ s in Ioi (0 : ℝ), ((s ^ ((d : ℝ) / 2 - 1) : ℝ) : ℂ) *
        ∫ ξ : E, 𝓕 φ ξ * star (𝓕 φ (s • ξ)) := by
    rw [integral_Ioi_inv]
    refine setIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) ↦ ?_
    rw [inv_inv, Complex.real_smul, ← mul_assoc]
    congr 1
    rw [← Complex.ofReal_mul]
    congr 1
    rw [← Real.rpow_natCast s 2, ← Real.rpow_neg hs.le, inv_eq_one_div,
      Real.div_rpow zero_le_one hs.le, Real.one_rpow, one_div, ← Real.rpow_neg hs.le,
      ← Real.rpow_add hs]
    congr 1
    ring
  -- Step 3 & 4: Polar coordinates ξ = t • ω, Fubini swap, and r = s * t scaling
  obtain ⟨C_dec, _, hC_dec⟩ := hW_fourier_dec
  let C_sup : ℝ := ∫ y : E, ‖φ y‖
  have h𝓕_bdd : ∀ ξ : E, ‖𝓕 φ ξ‖ ≤ C_sup := fun ξ ↦ Real.norm_fourier_le_integral_norm φ ξ
  have h𝓕_int_omega : ∀ ω : sphere (0 : E) 1,
      IntegrableOn
        (fun t : ℝ ↦ 𝓕 φ (t • (ω : E)) * ((t ^ ((d : ℝ) / 2 - 1) : ℝ) : ℂ)) (Ioi 0) :=
    integrableOn_Ioi_fourier_weight hd (hφ_int.continuous_fourier) h𝓕_bdd hC_dec
  have h_norm_unif : ∃ C_rad : ℝ, 0 ≤ C_rad ∧ ∀ ω : sphere (0 : E) 1,
      ∫ t in Ioi (0 : ℝ), ‖𝓕 φ (t • (ω : E))‖ * t ^ ((d : ℝ) / 2 - 1) ≤ C_rad := by
    let g_dom : ℝ → ℝ := fun t ↦ if t ≤ 1 then C_sup * t ^ ((d : ℝ) / 2 - 1)
      else C_dec * t ^ (-(d : ℝ) / 2 - 1)
    have hg_dom_int : IntegrableOn g_dom (Ioi 0) := by
      rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
      refine IntegrableOn.union ?_ ?_
      · have h0 : IntegrableOn (fun t : ℝ ↦ C_sup * t ^ ((d : ℝ) / 2 - 1)) (Ioc 0 1) :=
          (integrableOn_Ioc_zero_one_rpow (by
            have : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd
            linarith)).const_mul C_sup
        exact h0.congr_fun (fun t ht ↦ by simp [g_dom, ht.2]) measurableSet_Ioc
      · have h1 : IntegrableOn (fun t : ℝ ↦ C_dec * t ^ (-(d : ℝ) / 2 - 1)) (Ioi 1) :=
          (integrableOn_Ioi_rpow_of_lt (show (-(d : ℝ) / 2 - 1 : ℝ) < -1 by
            have : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd
            linarith) zero_lt_one).const_mul C_dec
        exact h1.congr_fun (fun t (ht : 1 < t) ↦ by simp [g_dom, not_le.mpr ht]) measurableSet_Ioi
    refine ⟨max (∫ t in Ioi (0 : ℝ), g_dom t) 0, le_max_right _ _, fun ω ↦ ?_⟩
    have hnorm_on : IntegrableOn
        (fun t : ℝ ↦ ‖𝓕 φ (t • (ω : E)) * ((t ^ ((d : ℝ) / 2 - 1) : ℝ) : ℂ)‖) (Ioi 0) :=
      (h𝓕_int_omega ω).norm
    have hnorm_eq : IntegrableOn
        (fun t : ℝ ↦ ‖𝓕 φ (t • (ω : E))‖ * t ^ ((d : ℝ) / 2 - 1)) (Ioi 0) := by
      refine hnorm_on.congr_fun (fun t (ht : 0 < t) ↦ ?_) measurableSet_Ioi
      dsimp only
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg ht.le _)]
    refine (setIntegral_mono_on hnorm_eq hg_dom_int measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_).trans
      (le_max_left _ _)
    dsimp [g_dom]
    split_ifs with ht1
    · exact mul_le_mul_of_nonneg_right (h𝓕_bdd _) (Real.rpow_nonneg ht.le _)
    · push Not at ht1
      calc
        ‖𝓕 φ (t • (ω : E))‖ * t ^ ((d : ℝ) / 2 - 1)
            ≤ (C_dec * t ^ (-(d : ℝ))) * t ^ ((d : ℝ) / 2 - 1) :=
              mul_le_mul_of_nonneg_right (hC_dec ω t ht1.le) (Real.rpow_nonneg ht.le _)
        _ = C_dec * t ^ (-(d : ℝ) / 2 - 1) := by
              rw [mul_assoc, ← Real.rpow_add ht]
              congr 2
              ring
  obtain ⟨C_rad, hC_rad0, hC_rad⟩ := h_norm_unif
  -- Joint integrability over (s, (ω, t)) for Fubini
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    ⟨⟨EuclideanSpace.single ⟨0, hd⟩ 1, 0, by simp⟩⟩
  let μ_prod := ((volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere).prod
    (Measure.volumeIoiPow (d - 1))
  have h_joint2 : Integrable
      (fun q : ℝ × (sphere (0 : E) 1 × Ioi (0 : ℝ)) ↦
        ((q.1 ^ ((d : ℝ) / 2 - 1) : ℝ) : ℂ) *
          (𝓕 φ (q.2.2.1 • (q.2.1 : E)) * star (𝓕 φ ((q.1 * q.2.2.1) • (q.2.1 : E)))))
      ((volume.restrict (Ioi 0)).prod μ_prod) := by
    have hmeas : AEStronglyMeasurable
        (fun q : ℝ × (sphere (0 : E) 1 × Ioi (0 : ℝ)) ↦
          ((q.1 ^ ((d : ℝ) / 2 - 1) : ℝ) : ℂ) *
            (𝓕 φ (q.2.2.1 • (q.2.1 : E)) * star (𝓕 φ ((q.1 * q.2.2.1) • (q.2.1 : E)))))
        ((volume.restrict (Ioi 0)).prod μ_prod) := by
      refine AEStronglyMeasurable.mul ?_ ?_
      · exact (Complex.continuous_ofReal.measurable.comp
          (measurable_fst.pow_const ((d : ℝ) / 2 - 1))).aestronglyMeasurable
      · exact ((hφ_int.continuous_fourier.comp (by fun_prop)).mul
          (continuous_star.comp (hφ_int.continuous_fourier.comp
            (by fun_prop)))).aestronglyMeasurable
    rw [MeasureTheory.integrable_prod_iff' hmeas]
    refine ⟨ae_of_all _ fun p ↦ ?_, ?_⟩
    · have ht : 0 < p.2.1 := p.2.2
      have h_sub := integrableOn_Ioi_mul_right_iff ht
        (fun r : ℝ ↦ ((r ^ ((d : ℝ) / 2 - 1) : ℝ) : ℂ) * star (𝓕 φ (r • (p.1 : E))))
      have h_int_r : IntegrableOn
          (fun r : ℝ ↦ ((r ^ ((d : ℝ) / 2 - 1) : ℝ) : ℂ) * star (𝓕 φ (r • (p.1 : E)))) (Ioi 0) := by
        refine (h𝓕_int_omega p.1).norm.mono' ?_ (ae_of_all _ fun r ↦ ?_)
        · refine (Complex.continuous_ofReal.comp_continuousOn
            (ContinuousOn.rpow_const continuousOn_id
              fun r hr ↦ Or.inl hr.out.ne')).aestronglyMeasurable
              measurableSet_Ioi |>.mul ?_
          exact (continuous_star.comp (hφ_int.continuous_fourier.comp
            (continuous_id.smul continuous_const))).aestronglyMeasurable
        · simp [mul_comm]
      rw [h_sub] at h_int_r
      have h_scale : IntegrableOn
          (fun s : ℝ ↦ ((s ^ ((d : ℝ) / 2 - 1) : ℝ) : ℂ) *
            (𝓕 φ (p.2.1 • (p.1 : E)) * star (𝓕 φ ((s * p.2.1) • (p.1 : E))))) (Ioi 0) := by
        have hcm := h_int_r.const_mul (𝓕 φ (p.2.1 • (p.1 : E)) *
          ((p.2.1 ^ ((d : ℝ) / 2) : ℝ) : ℂ)⁻¹)
        refine hcm.congr ((ae_restrict_mem measurableSet_Ioi).mono fun s (hs : 0 < s) ↦ ?_)
        dsimp only
        simp only [Complex.real_smul, Real.mul_rpow hs.le ht.le, Complex.ofReal_mul]
        have hp2 : ((p.2.1 ^ ((d : ℝ) / 2) : ℝ) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos ht _).ne'
        have ht_split : (p.2.1 : ℂ) * ((p.2.1 ^ ((d : ℝ) / 2 - 1) : ℝ) : ℂ) =
            ((p.2.1 ^ ((d : ℝ) / 2) : ℝ) : ℂ) := by
          rw [← Complex.ofReal_mul, ← Real.rpow_one_add' ht.le (by
            have : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd; linarith)]
          congr 2
          ring
        calc
          (𝓕 φ (p.2.1 • (p.1 : E)) * ((p.2.1 ^ ((d : ℝ) / 2) : ℝ) : ℂ)⁻¹) *
              ((p.2.1 : ℂ) * ((((s ^ ((d : ℝ) / 2 - 1) : ℝ) : ℂ) *
                ((p.2.1 ^ ((d : ℝ) / 2 - 1) : ℝ) : ℂ)) *
                star (𝓕 φ ((s * p.2.1) • (p.1 : E)))))
              = ((s ^ ((d : ℝ) / 2 - 1) : ℝ) : ℂ) *
                  (𝓕 φ (p.2.1 • (p.1 : E)) * star (𝓕 φ ((s * p.2.1) • (p.1 : E)))) *
                  (((p.2.1 : ℂ) * ((p.2.1 ^ ((d : ℝ) / 2 - 1) : ℝ) : ℂ)) *
                    ((p.2.1 ^ ((d : ℝ) / 2) : ℝ) : ℂ)⁻¹) := by ring
          _ = ((s ^ ((d : ℝ) / 2 - 1) : ℝ) : ℂ) *
                (𝓕 φ (p.2.1 • (p.1 : E)) * star (𝓕 φ ((s * p.2.1) • (p.1 : E)))) := by
                rw [ht_split, mul_inv_cancel₀ hp2, mul_one]
      exact h_scale
    · have h_outer_dom : Integrable
          (fun p : sphere (0 : E) 1 × Ioi (0 : ℝ) ↦
            C_rad * (p.2.1 ^ (-((d : ℝ) / 2)) * ‖𝓕 φ (p.2.1 • (p.1 : E))‖)) μ_prod := by
        have h_prod_int : Integrable
            (fun p : sphere (0 : E) 1 × Ioi (0 : ℝ) ↦
              p.2.1 ^ (-((d : ℝ) / 2)) * ‖𝓕 φ (p.2.1 • (p.1 : E))‖) μ_prod := by
          have hcont_prod : Continuous
              (fun p : sphere (0 : E) 1 × Ioi (0 : ℝ) ↦
                p.2.1 ^ (-((d : ℝ) / 2)) * ‖𝓕 φ (p.2.1 • (p.1 : E))‖) :=
            ((continuous_subtype_val.comp continuous_snd).rpow_const
              fun p ↦ Or.inl p.2.2.out.ne').mul
              (hφ_int.continuous_fourier.norm.comp (by fun_prop))
          rw [MeasureTheory.integrable_prod_iff hcont_prod.aestronglyMeasurable]
          refine ⟨ae_of_all _ fun ω ↦ ?_, ?_⟩
          · simp only [Measure.volumeIoiPow, ENNReal.ofReal]
            rw [integrable_withDensity_iff_integrable_smul
              (measurable_subtype_coe.pow_const _).real_toNNReal]
            change Integrable
              ((fun t : ℝ ↦ Real.toNNReal (t ^ (d - 1)) •
                (t ^ (-((d : ℝ) / 2)) * ‖𝓕 φ (t • (ω : E))‖)) ∘ Subtype.val)
              (Measure.comap Subtype.val volume)
            rw [← integrableOn_iff_comap_subtypeVal measurableSet_Ioi]
            refine (h𝓕_int_omega ω).norm.congr
              ((ae_restrict_mem measurableSet_Ioi).mono fun t (ht : 0 < t) ↦ ?_)
            dsimp only
            rw [NNReal.smul_def, Real.coe_toNNReal _ (pow_nonneg ht.le _), smul_eq_mul,
              norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg ht.le _)]
            have hd_cast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
              simpa using Nat.cast_sub (R := ℝ) hd
            rw [← Real.rpow_natCast t (d - 1), hd_cast]
            calc
              ‖𝓕 φ (t • (ω : E))‖ * t ^ ((d : ℝ) / 2 - 1)
                  = t ^ ((d : ℝ) / 2 - 1) * ‖𝓕 φ (t • (ω : E))‖ := mul_comm _ _
              _ = t ^ (((d : ℝ) - 1) + -((d : ℝ) / 2)) * ‖𝓕 φ (t • (ω : E))‖ := by
                    congr 2; ring
              _ = (t ^ ((d : ℝ) - 1) * t ^ (-((d : ℝ) / 2))) * ‖𝓕 φ (t • (ω : E))‖ := by
                    rw [Real.rpow_add ht]
              _ = t ^ ((d : ℝ) - 1) * (t ^ (-((d : ℝ) / 2)) * ‖𝓕 φ (t • (ω : E))‖) := by ring
          · have h_const_int : Integrable (fun _ : sphere (0 : E) 1 ↦ C_rad) volume.toSphere :=
              integrable_const C_rad
            refine h_const_int.mono' (hcont_prod.norm.aestronglyMeasurable.integral_prod_right')
              (ae_of_all _ fun ω ↦ ?_)
            rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
            simp only [Measure.volumeIoiPow, ENNReal.ofReal]
            rw [integral_withDensity_eq_integral_smul (μ := (volume : Measure ℝ).comap Subtype.val)
              (measurable_subtype_coe.pow_const _).real_toNNReal,
              integral_subtype_comap (α := ℝ) (s := Ioi (0 : ℝ)) (μ := volume) measurableSet_Ioi
                (fun r : ℝ ↦ Real.toNNReal (r ^ (d - 1)) •
                  ‖r ^ (-((d : ℝ) / 2)) * ‖𝓕 φ (r • (ω : E))‖‖)]
            have h_eq3 : ∀ t ∈ Ioi (0 : ℝ),
                ‖Real.toNNReal (t ^ (d - 1)) •
                  (t ^ (-((d : ℝ) / 2)) * ‖𝓕 φ (t • (ω : E))‖)‖ =
                ‖𝓕 φ (t • (ω : E))‖ * t ^ ((d : ℝ) / 2 - 1) := by
              intro t (ht : 0 < t)
              rw [NNReal.smul_def, Real.coe_toNNReal _ (pow_nonneg ht.le _), smul_eq_mul,
                Real.norm_of_nonneg (by positivity)]
              have hd_cast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
                simpa using Nat.cast_sub (R := ℝ) hd
              rw [← Real.rpow_natCast t (d - 1), hd_cast]
              calc
                t ^ ((d : ℝ) - 1) * (t ^ (-((d : ℝ) / 2)) * ‖𝓕 φ (t • (ω : E))‖)
                    = (t ^ ((d : ℝ) - 1) * t ^ (-((d : ℝ) / 2))) * ‖𝓕 φ (t • (ω : E))‖ := by ring
                _ = t ^ (((d : ℝ) - 1) + -((d : ℝ) / 2)) * ‖𝓕 φ (t • (ω : E))‖ := by
                      rw [← Real.rpow_add ht]
                _ = t ^ ((d : ℝ) / 2 - 1) * ‖𝓕 φ (t • (ω : E))‖ := by
                      congr 2; ring
                _ = ‖𝓕 φ (t • (ω : E))‖ * t ^ ((d : ℝ) / 2 - 1) := mul_comm _ _
            have h_eq3' : ∀ t ∈ Ioi (0 : ℝ),
                Real.toNNReal (t ^ (d - 1)) •
                  ‖t ^ (-((d : ℝ) / 2)) * ‖𝓕 φ (t • (ω : E))‖‖ =
                ‖𝓕 φ (t • (ω : E))‖ * t ^ ((d : ℝ) / 2 - 1) := by
              intro t (ht : 0 < t)
              have h1 := h_eq3 t ht
              have hpos : 0 ≤ (t ^ (d - 1)).toNNReal •
                  (t ^ (-((d : ℝ) / 2)) * ‖𝓕 φ (t • (ω : E))‖) :=
                smul_nonneg (NNReal.coe_nonneg _)
                  (mul_nonneg (Real.rpow_nonneg ht.le _) (norm_nonneg _))
              rw [Real.norm_eq_abs, abs_of_nonneg hpos] at h1
              simpa [Real.norm_of_nonneg (Real.rpow_nonneg ht.le _)] using h1
            rw [setIntegral_congr_fun measurableSet_Ioi h_eq3']
            exact hC_rad ω
        exact h_prod_int.const_mul C_rad
      have hmeas_norm_prod : StronglyMeasurable
          (fun q : ℝ × (sphere (0 : E) 1 × Ioi (0 : ℝ)) ↦
            ‖((q.1 ^ ((d : ℝ) / 2 - 1) : ℝ) : ℂ) *
              (𝓕 φ (q.2.2.1 • (q.2.1 : E)) * star (𝓕 φ ((q.1 * q.2.2.1) • (q.2.1 : E))))‖) := by
        refine Measurable.stronglyMeasurable ?_
        have h1 : Measurable (fun q : ℝ × (sphere (0 : E) 1 × Ioi (0 : ℝ)) ↦
            ((q.1 ^ ((d : ℝ) / 2 - 1) : ℝ) : ℂ)) :=
          Complex.continuous_ofReal.measurable.comp
            (measurable_fst.pow_const ((d : ℝ) / 2 - 1))
        have h2 : Continuous (fun q : ℝ × (sphere (0 : E) 1 × Ioi (0 : ℝ)) ↦
            𝓕 φ (q.2.2.1 • (q.2.1 : E)) * star (𝓕 φ ((q.1 * q.2.2.1) • (q.2.1 : E)))) :=
          (hφ_int.continuous_fourier.comp (by fun_prop)).mul
            (continuous_star.comp (hφ_int.continuous_fourier.comp (by fun_prop)))
        exact (h1.mul h2.measurable).norm
      refine h_outer_dom.mono'
        (hmeas_norm_prod.integral_prod_left.aestronglyMeasurable)
        (ae_of_all _ fun p ↦ ?_)
      have ht : 0 < p.2.1 := p.2.2
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      have h_sub := integral_Ioi_mul_right ht
        (fun r : ℝ ↦ r ^ ((d : ℝ) / 2 - 1) * ‖𝓕 φ (r • (p.1 : E))‖)
      have h_eq4 : ∀ s ∈ Ioi (0 : ℝ),
          ‖((s ^ ((d : ℝ) / 2 - 1) : ℝ) : ℂ) *
            (𝓕 φ (p.2.1 • (p.1 : E)) * star (𝓕 φ ((s * p.2.1) • (p.1 : E))))‖ =
          (p.2.1 ^ (-((d : ℝ) / 2)) * ‖𝓕 φ (p.2.1 • (p.1 : E))‖) *
            (p.2.1 • ((s * p.2.1) ^ ((d : ℝ) / 2 - 1) * ‖𝓕 φ ((s * p.2.1) • (p.1 : E))‖)) := by
        intro s (hs : 0 < s)
        rw [norm_mul, norm_mul, norm_star, Complex.norm_real,
          Real.norm_of_nonneg (Real.rpow_nonneg hs.le _), Real.mul_rpow hs.le ht.le, smul_eq_mul]
        have hp2 : p.2.1 ^ ((d : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos ht _).ne'
        have ht_split : p.2.1 * p.2.1 ^ ((d : ℝ) / 2 - 1) = p.2.1 ^ ((d : ℝ) / 2) := by
          rw [← Real.rpow_one_add' ht.le (by
            have : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd; linarith)]
          congr 2
          ring
        rw [Real.rpow_neg ht.le]
        calc
          s ^ ((d : ℝ) / 2 - 1) * (‖𝓕 φ (p.2.1 • (p.1 : E))‖ * ‖𝓕 φ ((s * p.2.1) • (p.1 : E))‖)
              = (s ^ ((d : ℝ) / 2 - 1) * (‖𝓕 φ (p.2.1 • (p.1 : E))‖ *
                  ‖𝓕 φ ((s * p.2.1) • (p.1 : E))‖)) *
                  ((p.2.1 * p.2.1 ^ ((d : ℝ) / 2 - 1)) * (p.2.1 ^ ((d : ℝ) / 2))⁻¹) := by
                rw [ht_split, mul_inv_cancel₀ hp2, mul_one]
          _ = (p.2.1 ^ ((d : ℝ) / 2))⁻¹ * ‖𝓕 φ (p.2.1 • (p.1 : E))‖ *
                (p.2.1 * (s ^ ((d : ℝ) / 2 - 1) * p.2.1 ^ ((d : ℝ) / 2 - 1) *
                  ‖𝓕 φ ((s * p.2.1) • (p.1 : E))‖)) := by ring
      rw [setIntegral_congr_fun measurableSet_Ioi h_eq4, integral_const_mul, ← h_sub, mul_comm]
      have hC_rad' : ∫ s in Ioi (0 : ℝ), s ^ ((d : ℝ) / 2 - 1) * ‖𝓕 φ (s • (p.1 : E))‖ ≤ C_rad := by
        simpa only [mul_comm] using hC_rad p.1
      exact mul_le_mul_of_nonneg_right hC_rad' (by positivity)
  have h_step3 : (∫ s in Ioi (0 : ℝ), ((s ^ ((d : ℝ) / 2 - 1) : ℝ) : ℂ) *
      ∫ ξ : E, 𝓕 φ ξ * star (𝓕 φ (s • ξ))) =
      ∫ ω : sphere (0 : E) 1,
        ‖∫ t in Ioi (0 : ℝ),
          𝓕 φ (t • (ω : E)) * ((t ^ ((d : ℝ) / 2 - 1) : ℝ) : ℂ)‖ ^ 2 ∂volume.toSphere := by
    have h_pol : ∀ s ∈ Ioi (0 : ℝ),
        ((s ^ ((d : ℝ) / 2 - 1) : ℝ) : ℂ) * ∫ ξ : E, 𝓕 φ ξ * star (𝓕 φ (s • ξ)) =
        ∫ p : sphere (0 : E) 1 × Ioi (0 : ℝ),
          ((s ^ ((d : ℝ) / 2 - 1) : ℝ) : ℂ) *
            (𝓕 φ (p.2.1 • (p.1 : E)) * star (𝓕 φ ((s * p.2.1) • (p.1 : E)))) ∂μ_prod := by
      intro s (hs : 0 < s)
      have hfs : Integrable (fun ξ : E ↦ 𝓕 φ ξ * star (𝓕 φ (s • ξ))) := by
        have h𝓕2 : MemLp (𝓕 φ) 2 := hφ_int.memLp_fourier_two hφ_memLp2
        have h𝓕_sq : Integrable (fun ξ : E ↦ ‖𝓕 φ ξ‖ ^ 2) :=
          (memLp_two_iff_integrable_sq_norm hφ_int.continuous_fourier.aestronglyMeasurable).mp h𝓕2
        have h𝓕s2 : MemLp (fun ξ : E ↦ star (𝓕 φ (s • ξ))) 2 := by
          have hcont_s : Continuous (fun ξ : E ↦ star (𝓕 φ (s • ξ))) :=
            continuous_star.comp (hφ_int.continuous_fourier.comp (continuous_const_smul s))
          rw [memLp_two_iff_integrable_sq_norm hcont_s.aestronglyMeasurable]
          have himg : (fun ξ : E ↦ s • ξ) '' univ = univ := by
            ext z
            simp only [mem_image, mem_univ]
            exact iff_true_intro ⟨s⁻¹ • z, trivial, smul_inv_smul₀ hs.ne' z⟩
          have hderiv : ∀ ξ ∈ (univ : Set E),
              HasFDerivWithinAt (fun ξ : E ↦ s • ξ) (s • ContinuousLinearMap.id ℝ E) univ ξ :=
            fun ξ _ ↦ ((hasFDerivAt_id ξ).const_smul s).hasFDerivWithinAt
          have hinj : InjOn (fun ξ : E ↦ s • ξ) univ :=
            fun _ _ _ _ h_eq ↦ smul_right_injective E hs.ne' h_eq
          have hdet : |(s • ContinuousLinearMap.id ℝ E).det| = |s| ^ d := by
            rw [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_smul,
              ContinuousLinearMap.coe_id, LinearMap.det_smul, LinearMap.det_id, mul_one,
              finrank_euclideanSpace_fin, abs_pow]
          have hint_scaled : Integrable (fun ξ : E ↦ (|s| ^ d) • ‖𝓕 φ (s • ξ)‖ ^ 2) := by
            have h𝓕_sq_on : IntegrableOn (fun ξ : E ↦ ‖𝓕 φ ξ‖ ^ 2) univ := h𝓕_sq.integrableOn
            rw [← himg, MeasureTheory.integrableOn_image_iff_integrableOn_abs_det_fderiv_smul
              volume MeasurableSet.univ hderiv hinj, IntegrableOn, Measure.restrict_univ]
              at h𝓕_sq_on
            simpa [hdet] using h𝓕_sq_on
          have hc_ne : (|s| ^ d) ≠ 0 := pow_ne_zero d (abs_ne_zero.mpr hs.ne')
          refine (hint_scaled.smul ((|s| ^ d)⁻¹)).congr (ae_of_all _ fun ξ ↦ ?_)
          simp only [Pi.smul_apply, smul_eq_mul, norm_star, ← mul_assoc, inv_mul_cancel₀ hc_ne,
            one_mul]
        exact h𝓕2.integrable_mul h𝓕s2
      have hfs_prod : Integrable
          (fun p : sphere (0 : E) 1 × Ioi (0 : ℝ) ↦
            𝓕 φ (p.2.1 • (p.1 : E)) * star (𝓕 φ ((s * p.2.1) • (p.1 : E)))) μ_prod :=
        (integrable_polar_unitSphereProd hd hfs).congr
          (ae_of_all _ fun p ↦ by simp only [smul_smul])
      dsimp only [μ_prod]
      rw [integral_polar_toSphere hd hfs, ← integral_const_mul,
        MeasureTheory.integral_prod _ (hfs_prod.const_mul _)]
      refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
      dsimp only
      rw [← integral_const_mul]
      simp only [Measure.volumeIoiPow, ENNReal.ofReal]
      rw [integral_withDensity_eq_integral_smul (μ := (volume : Measure ℝ).comap Subtype.val)
        (measurable_subtype_coe.pow_const _).real_toNNReal,
        integral_subtype_comap (α := ℝ) (s := Ioi (0 : ℝ)) (μ := volume) measurableSet_Ioi
          (fun r : ℝ ↦ Real.toNNReal (r ^ (d - 1)) •
            (((s ^ ((d : ℝ) / 2 - 1) : ℝ) : ℂ) *
              (𝓕 φ (r • (ω : E)) * star (𝓕 φ ((s * r) • (ω : E))))))]
      refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
      rw [NNReal.smul_def, Real.coe_toNNReal _ (pow_nonneg ht.le _), Complex.real_smul,
        Complex.real_smul, mul_left_comm, smul_smul, mul_comm s t]
    rw [setIntegral_congr_fun measurableSet_Ioi h_pol,
      MeasureTheory.integral_integral_swap h_joint2]
    have h_inner_s : ∀ p : sphere (0 : E) 1 × Ioi (0 : ℝ),
        (∫ s in Ioi (0 : ℝ), ((s ^ ((d : ℝ) / 2 - 1) : ℝ) : ℂ) *
          (𝓕 φ (p.2.1 • (p.1 : E)) * star (𝓕 φ ((s * p.2.1) • (p.1 : E))))) =
        (((p.2.1 ^ (-((d : ℝ) / 2)) : ℝ) : ℂ) * 𝓕 φ (p.2.1 • (p.1 : E))) *
          ∫ r in Ioi (0 : ℝ),
            ((r ^ ((d : ℝ) / 2 - 1) : ℝ) : ℂ) * star (𝓕 φ (r • (p.1 : E))) := by
      intro p
      have ht : 0 < p.2.1 := p.2.2
      rw [integral_Ioi_mul_right ht
        (fun r : ℝ ↦ ((r ^ ((d : ℝ) / 2 - 1) : ℝ) : ℂ) * star (𝓕 φ (r • (p.1 : E))))]
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) ↦ ?_
      rw [Complex.real_smul, Real.mul_rpow hs.le ht.le, Complex.ofReal_mul]
      have hp2 : ((p.2.1 ^ ((d : ℝ) / 2) : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos ht _).ne'
      have ht_split : (p.2.1 : ℂ) * ((p.2.1 ^ ((d : ℝ) / 2 - 1) : ℝ) : ℂ) =
          ((p.2.1 ^ ((d : ℝ) / 2) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, ← Real.rpow_one_add' ht.le (by
          have : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd; linarith)]
        congr 2
        ring
      rw [Real.rpow_neg ht.le, Complex.ofReal_inv]
      calc
        ((s ^ ((d : ℝ) / 2 - 1) : ℝ) : ℂ) *
            (𝓕 φ (p.2.1 • (p.1 : E)) * star (𝓕 φ ((s * p.2.1) • (p.1 : E))))
            = (((s ^ ((d : ℝ) / 2 - 1) : ℝ) : ℂ) *
                (𝓕 φ (p.2.1 • (p.1 : E)) * star (𝓕 φ ((s * p.2.1) • (p.1 : E))))) *
                (((p.2.1 : ℂ) * ((p.2.1 ^ ((d : ℝ) / 2 - 1) : ℝ) : ℂ)) *
                  ((p.2.1 ^ ((d : ℝ) / 2) : ℝ) : ℂ)⁻¹) := by
              rw [ht_split, mul_inv_cancel₀ hp2, mul_one]
        _ = ((p.2.1 ^ ((d : ℝ) / 2) : ℝ) : ℂ)⁻¹ * 𝓕 φ (p.2.1 • (p.1 : E)) *
              ((p.2.1 : ℂ) * ((((s ^ ((d : ℝ) / 2 - 1) : ℝ) : ℂ) *
                ((p.2.1 ^ ((d : ℝ) / 2 - 1) : ℝ) : ℂ)) *
                star (𝓕 φ ((s * p.2.1) • (p.1 : E))))) := by ring
    have hrhs_ofReal : ((∫ ω : sphere (0 : E) 1,
        ‖∫ t in Ioi (0 : ℝ),
          𝓕 φ (t • (ω : E)) * ((t ^ ((d : ℝ) / 2 - 1) : ℝ) : ℂ)‖ ^ 2
        ∂volume.toSphere : ℝ) : ℂ) =
        ∫ ω : sphere (0 : E) 1,
          ((‖∫ t in Ioi (0 : ℝ),
            𝓕 φ (t • (ω : E)) * ((t ^ ((d : ℝ) / 2 - 1) : ℝ) : ℂ)‖ ^ 2 : ℝ) : ℂ)
        ∂volume.toSphere :=
      integral_ofReal.symm
    dsimp only [μ_prod]
    rw [MeasureTheory.integral_prod _ h_joint2.integral_prod_right, hrhs_ofReal]
    simp_rw [fun ω t ↦ h_inner_s (ω, t)]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    simp only [Measure.volumeIoiPow, ENNReal.ofReal]
    rw [integral_withDensity_eq_integral_smul (μ := (volume : Measure ℝ).comap Subtype.val)
      (measurable_subtype_coe.pow_const _).real_toNNReal,
      integral_subtype_comap (α := ℝ) (s := Ioi (0 : ℝ)) (μ := volume) measurableSet_Ioi
        (fun t : ℝ ↦ Real.toNNReal (t ^ (d - 1)) •
          ((((t ^ (-((d : ℝ) / 2)) : ℝ) : ℂ) * 𝓕 φ (t • (ω : E))) *
            ∫ r in Ioi (0 : ℝ), ((r ^ ((d : ℝ) / 2 - 1) : ℝ) : ℂ) * star (𝓕 φ (r • (ω : E)))))]
    have h_t_eq : ∀ t ∈ Ioi (0 : ℝ),
        Real.toNNReal (t ^ (d - 1)) •
          ((((t ^ (-((d : ℝ) / 2)) : ℝ) : ℂ) * 𝓕 φ (t • (ω : E))) *
            ∫ r in Ioi (0 : ℝ), ((r ^ ((d : ℝ) / 2 - 1) : ℝ) : ℂ) * star (𝓕 φ (r • (ω : E)))) =
        (𝓕 φ (t • (ω : E)) * ((t ^ ((d : ℝ) / 2 - 1) : ℝ) : ℂ)) *
          ∫ r in Ioi (0 : ℝ), ((r ^ ((d : ℝ) / 2 - 1) : ℝ) : ℂ) * star (𝓕 φ (r • (ω : E))) := by
      intro t (ht : 0 < t)
      rw [NNReal.smul_def, Real.coe_toNNReal _ (pow_nonneg ht.le _), Complex.real_smul,
        ← mul_assoc, ← mul_assoc, mul_comm _ (𝓕 φ (t • (ω : E)))]
      congr 2
      rw [← Complex.ofReal_mul]
      congr 1
      have hd_cast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
        simpa using Nat.cast_sub (R := ℝ) hd
      rw [← Real.rpow_natCast t (d - 1), hd_cast, ← Real.rpow_add ht]
      congr 1
      ring
    rw [setIntegral_congr_fun measurableSet_Ioi h_t_eq, integral_mul_const]
    have h_conj : (∫ r in Ioi (0 : ℝ),
        ((r ^ ((d : ℝ) / 2 - 1) : ℝ) : ℂ) * star (𝓕 φ (r • (ω : E)))) =
        star (∫ r in Ioi (0 : ℝ), 𝓕 φ (r • (ω : E)) * ((r ^ ((d : ℝ) / 2 - 1) : ℝ) : ℂ)) := by
      have h1 : (fun r : ℝ ↦ ((r ^ ((d : ℝ) / 2 - 1) : ℝ) : ℂ) * star (𝓕 φ (r • (ω : E)))) =
          fun r : ℝ ↦ star (𝓕 φ (r • (ω : E)) * ((r ^ ((d : ℝ) / 2 - 1) : ℝ) : ℂ)) := by
        ext r
        simp [mul_comm, Complex.conj_ofReal]
      rw [h1]
      exact integral_conj
    rw [h_conj, ← starRingEnd_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      Complex.ofReal_pow]
  rw [← Complex.ofReal_inj, h_step1, h_step2, h_step3]

end SphericalPlancherel

end Papers.arxiv_2111_12327
