module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuan Xu, "Fourier orthogonal series on a
   paraboloid", arXiv:2108.00247, https://arxiv.org/abs/2108.00247. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2108_00247.SurfaceKernels
public import Papers.arxiv_2108_00247.IndexRaisingBound

import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.MeasureTheory.Integral.SchurTest
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Beta.Basic
import TauCeti.Probability.Distributions.Uniform.Sphere.Coordinate

/-!
# Translation Boundedness and Pseudo-Convolution Bounds on the Paraboloid Surface

This module formalizes Propositions 3.6 and 3.8 (`main.tex:811--964`) of Yuan Xu,
*Fourier orthogonal series on a paraboloid* (`arXiv:2108.00247v1`), proved under standard Lean
axioms:

* `map_surfaceProjCoord_paraboloidSurfaceMeasure_neg_half`: pushforward of the boundary measure
  `paraboloidSurfaceMeasure d (-1 / 2) γ` to `ParabolicBiangle.parabolicMeasure`.
* Proposition 3.6 (`integral_abs_surfaceTransOp_neg_half_eq`, `surfaceTransOp_l1_bdd`,
  `surfaceTransOp_raw_l1_bdd`): exact $L^1$ isometry of `surfaceTransOp` at `β = -1 / 2` and
  uniform $L^1$ boundedness for all `β ≥ -1 / 2` and `γ > -1`.
* Proposition 3.8 (`surfacePseudoConv_l1_le`, `surfacePseudoConv_eLpNorm_le_of_symm`,
  `surfacePseudoConv_uniform_le_of_symm`) and asymmetric counterexample
  (`exists_asymmetric_surfacePseudoConv_unbounded`).

## Formalization Notes

* `main.tex:947--964` (Proposition 3.8) omits kernel symmetry of `surfaceTransOp d hd β γ g` in
  its $L^p$ (`1 < p < ∞`) and $C(\mathbb{V}_0^{d+1})$ statements; see
  `exists_asymmetric_surfacePseudoConv_unbounded` for an explicit counterexample on
  `paraboloidSurface 2` at `β = -1 / 2`, `γ = 0`.
-/

public section

noncomputable section

namespace Papers.arxiv_2108_00247

open Finset MeasureTheory Metric Set TauCeti TauCeti.Probability
open scoped ENNReal Nat Polynomial RealInnerProductSpace Topology

/-! ## 1. Spherical Zonal Measure Bridge and Proposition 3.6 -/

/-- Second coordinate of `paraboloidSurfaceMk d ξ t ht` equals `t`. -/
theorem paraboloidSurfaceMk_snd {d : ℕ} (ξ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (paraboloidSurfaceMk d ξ t ht).1.2 = t :=
  (congrArg Prod.snd ((coe_paraboloidSurfaceMk d ξ t ht).trans
    (paraboloidSurfaceMap_apply d ξ t))).trans rfl

private lemma sphereZonalNormConst_eq_gegenbauerWeightConst {d : ℕ} (hd : 2 ≤ d) :
    sphereZonalNormConst d = Polynomial.gegenbauerWeightConst (((d : ℝ) - 2) / 2) := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  rw [sphereZonalNormConst_def, Polynomial.gegenbauerWeightConst_def, Real.Gamma_one_half_eq,
    show ((d : ℝ) - 2) / 2 + 1 = (d : ℝ) / 2 by ring,
    show ((d : ℝ) - 2) / 2 + 1 / 2 = ((d : ℝ) - 1) / 2 by ring]

private lemma sphereZonalNormConst_mul_two {d : ℕ} (hd : 2 ≤ d) :
    sphereZonalNormConst d * 2 =
      (ProbabilityTheory.beta (((d : ℝ) - 1) / 2) (((d : ℝ) - 1) / 2))⁻¹ *
        (2 : ℝ) ^ (2 - 2 * (((d : ℝ) - 1) / 2)) := by
  have hd_cast : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have h2split : (2 : ℝ) ^ (2 - 2 * (((d : ℝ) - 1) / 2)) =
      (2 : ℝ) ^ (1 - 2 * (((d : ℝ) - 1) / 2)) * 2 := by
    conv_rhs => rhs; rw [← Real.rpow_one (2 : ℝ)]
    rw [← Real.rpow_add two_pos]; congr 1; ring
  rw [sphereZonalNormConst_eq_gegenbauerWeightConst hd,
    Polynomial.gegenbauerWeightConst_eq_jacobiWeightNormConst (by linarith),
    Polynomial.jacobiWeightNormConst_def, Polynomial.jacobiBetaConst_def, ProbabilityTheory.beta,
    show (((d : ℝ) - 2) / 2 - 1 / 2) + 1 = ((d : ℝ) - 1) / 2 by ring,
    show (((d : ℝ) - 2) / 2 - 1 / 2) + (((d : ℝ) - 2) / 2 - 1 / 2) + 2 =
      ((d : ℝ) - 1) / 2 + ((d : ℝ) - 1) / 2 by ring,
    show -((((d : ℝ) - 2) / 2 - 1 / 2) + (((d : ℝ) - 2) / 2 - 1 / 2) + 1) =
      1 - 2 * (((d : ℝ) - 1) / 2) by ring, h2split, inv_div]
  ring

private lemma beta_jacobi_rpow_sub_eq {a x : ℝ} (hx0 : 0 < x) (hx1 : 0 < 1 - x) :
    (1 - (2 * x + (-1 : ℝ)) ^ 2) ^ (a - 1) =
      (2 : ℝ) ^ (2 * a - 2) * (x ^ (a - 1) * (1 - x) ^ (a - 1)) := by
  rw [show 1 - (2 * x + (-1 : ℝ)) ^ 2 = 4 * (x * (1 - x)) by ring,
    Real.mul_rpow (by positivity) (mul_pos hx0 hx1).le, Real.mul_rpow hx0.le hx1.le,
    show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul two_pos.le,
    show (2 : ℝ) * (a - 1) = 2 * a - 2 by ring]

private lemma setLIntegral_Ioo_mul_add {c : ℝ} (hc : 0 < c) (d a b : ℝ) (f : ℝ → ℝ≥0∞) :
    ∫⁻ t in Set.Ioo a b, f (c * t + d) =
      ENNReal.ofReal c⁻¹ * ∫⁻ s in Set.Ioo (c * a + d) (c * b + d), f s := by
  let ψ : ℝ ≃ₜ ℝ := (Homeomorph.mulLeft₀ c hc.ne').trans (Homeomorph.addRight d)
  have hmap : Measure.map ψ (volume : Measure ℝ) = ENNReal.ofReal c⁻¹ • volume := by
    rw [show (ψ : ℝ → ℝ) = (fun x ↦ x + d) ∘ (fun x ↦ c * x) from rfl,
      ← Measure.map_map (by fun_prop) (by fun_prop), Real.map_volume_mul_left hc.ne',
      Measure.map_smul, map_add_right_eq_self, abs_of_pos (inv_pos.mpr hc)]
    exact (by fun_prop : Measurable fun x : ℝ ↦ x + d).aemeasurable
  have himg : ψ '' Set.Ioo a b = Set.Ioo (c * a + d) (c * b + d) := by
    ext s; simp only [Set.mem_image, Set.mem_Ioo, ψ, Homeomorph.trans_apply,
      Homeomorph.coe_mulLeft₀, Homeomorph.coe_addRight]
    exact ⟨by rintro ⟨t, ⟨h1, h2⟩, rfl⟩; exact ⟨by nlinarith, by nlinarith⟩,
      fun ⟨h1, h2⟩ ↦ ⟨(s - d) / c, ⟨(lt_div_iff₀ hc).mpr (by linarith),
        (div_lt_iff₀ hc).mpr (by linarith)⟩, by field_simp [hc.ne']; ring⟩⟩
  have hm := ψ.measurableEmbedding.measurableSet_image.mpr (measurableSet_Ioo (a := a) (b := b))
  have hl := ψ.measurableEmbedding.lintegral_map (μ := volume) ((ψ '' Set.Ioo a b).indicator f)
  have hcomp : (fun x ↦ (ψ '' Set.Ioo a b).indicator f (ψ x)) =
      (Set.Ioo a b).indicator (fun x ↦ f (c * x + d)) := by
    ext x; by_cases hx : x ∈ Set.Ioo a b
    · rw [Set.indicator_of_mem (Set.mem_image_of_mem _ hx), Set.indicator_of_mem hx]; rfl
    · rw [Set.indicator_of_notMem (by rwa [ψ.injective.mem_set_image]), Set.indicator_of_notMem hx]
  rw [hcomp, lintegral_indicator measurableSet_Ioo, hmap, lintegral_smul_measure, smul_eq_mul,
    lintegral_indicator hm, himg] at hl
  exact hl.symm

private lemma integral_zonal_uniformSphereMeasure_eq_Ioo {d : ℕ} (hd : 2 ≤ d)
    (ξ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) {g : ℝ → ℝ}
    (hg : AEStronglyMeasurable g ((uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).map
      (fun η : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
        ⟪(ξ : EuclideanSpace ℝ (Fin d)), (η : EuclideanSpace ℝ (Fin d))⟫))) :
    ∫ η : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        g ⟪(ξ : EuclideanSpace ℝ (Fin d)), (η : EuclideanSpace ℝ (Fin d))⟫
      ∂(uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) =
      sphereZonalNormConst d *
        ∫ u in (-1 : ℝ)..1, g u * (1 - u ^ 2) ^ ((((d : ℝ) - 2) / 2) - 1 / 2) := by
  let E := EuclideanSpace ℝ (Fin d); let a : ℝ := ((d : ℝ) - 1) / 2
  have hd_cast : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have ha : 0 < a := by dsimp only [a]; linarith
  have hmap := map_inner_uniformSphereMeasure (E := E) (by simpa [E] using hd) (ξ : E)
  simp only [E, finrank_euclideanSpace_fin, norm_eq_of_mem_sphere ξ, one_mul] at hmap
  rw [← integral_map (by fun_prop : Measurable fun η : sphere (0 : E) 1 ↦
        ⟪(ξ : E), (η : E)⟫).aemeasurable hg, hmap,
    integral_map (by fun_prop : Measurable fun x : ℝ ↦ (-1 : ℝ) + 2 * x).aemeasurable
      (hmap ▸ hg),
    TauCeti.Probability.integral_betaMeasure_eq_one_div_beta_smul ha ha, smul_eq_mul,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  simp_rw [smul_eq_mul]
  rw [one_div (ProbabilityTheory.beta a a)]
  have hsub := intervalIntegral.integral_comp_mul_add (a := (0 : ℝ)) (b := 1)
    (f := fun u : ℝ ↦ g u * (1 - u ^ 2) ^ ((((d : ℝ) - 2) / 2) - 1 / 2))
    two_ne_zero (-1 : ℝ)
  simp only [mul_zero, mul_one, show (2 : ℝ) + (-1 : ℝ) = 1 by norm_num,
    show (0 : ℝ) + (-1 : ℝ) = -1 by norm_num, smul_eq_mul] at hsub
  have hcongr : ∫ x in (0 : ℝ)..1, (x ^ (a - 1) * (1 - x) ^ (a - 1)) * g (-1 + 2 * x) =
      (2 : ℝ) ^ (2 - 2 * a) * ∫ x in (0 : ℝ)..1, g (2 * x + (-1 : ℝ)) *
        (1 - (2 * x + (-1 : ℝ)) ^ 2) ^ ((((d : ℝ) - 2) / 2) - 1 / 2) := by
    rw [← intervalIntegral.integral_const_mul]; refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [(volume : Measure ℝ).ae_ne 1] with x hx_ne hx
    rw [Set.uIoc_of_le zero_le_one] at hx
    have hpow := beta_jacobi_rpow_sub_eq (a := a) hx.1 (sub_pos.mpr (lt_of_le_of_ne hx.2 hx_ne))
    have h2c : (2 : ℝ) ^ (2 - 2 * a) * (2 : ℝ) ^ (2 * a - 2) = 1 := by
      rw [← Real.rpow_add two_pos, show (2 - 2 * a) + (2 * a - 2) = 0 by ring, Real.rpow_zero]
    rw [show (((d : ℝ) - 2) / 2) - 1 / 2 = a - 1 by dsimp only [a]; ring, hpow,
      show 2 * x + (-1 : ℝ) = -1 + 2 * x by ring]
    linear_combination -(g (-1 + 2 * x) * (x ^ (a - 1) * (1 - x) ^ (a - 1))) * h2c
  rw [hcongr, show ∫ u in (-1 : ℝ)..1, g u * (1 - u ^ 2) ^ ((((d : ℝ) - 2) / 2) - 1 / 2) =
      2 * ∫ x in (0 : ℝ)..1, g (2 * x + (-1 : ℝ)) *
        (1 - (2 * x + (-1 : ℝ)) ^ 2) ^ ((((d : ℝ) - 2) / 2) - 1 / 2) by rw [hsub]; ring]
  linear_combination (sphereZonalNormConst_mul_two hd).symm *
    (∫ x in (0 : ℝ)..1, g (2 * x + (-1 : ℝ)) *
      (1 - (2 * x + (-1 : ℝ)) ^ 2) ^ ((((d : ℝ) - 2) / 2) - 1 / 2))

private lemma lintegral_zonal_uniformSphereMeasure_eq_Ioo {d : ℕ} (hd : 2 ≤ d)
    (ξ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) {F : ℝ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ η : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        F ⟪(ξ : EuclideanSpace ℝ (Fin d)), (η : EuclideanSpace ℝ (Fin d))⟫
      ∂(uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) =
      ENNReal.ofReal (sphereZonalNormConst d) *
        ∫⁻ u in Set.Ioo (-1 : ℝ) 1,
          F u * ENNReal.ofReal ((1 - u ^ 2) ^ ((((d : ℝ) - 2) / 2) - 1 / 2)) := by
  let E := EuclideanSpace ℝ (Fin d); let a : ℝ := ((d : ℝ) - 1) / 2
  have hd_cast : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have ha : 0 < a := by dsimp only [a]; linarith
  have hmap := map_inner_uniformSphereMeasure (E := E) (by simpa [E] using hd) (ξ : E)
  simp only [E, finrank_euclideanSpace_fin, norm_eq_of_mem_sphere ξ, one_mul] at hmap
  rw [← lintegral_map hF (by fun_prop : Measurable fun η : sphere (0 : E) 1 ↦ ⟪(ξ : E), (η : E)⟫),
    hmap, lintegral_map hF (by fun_prop : Measurable fun x : ℝ ↦ (-1 : ℝ) + 2 * x),
    TauCeti.Probability.betaMeasure_eq_withDensity_ofReal]
  change (∫⁻ x : ℝ, F (-1 + 2 * x) ∂volume.withDensity fun x ↦
    ENNReal.ofReal (ProbabilityTheory.betaPDFReal a a x)) = _
  rw [lintegral_withDensity_eq_lintegral_mul _
      (by fun_prop : Measurable fun x ↦ ENNReal.ofReal (ProbabilityTheory.betaPDFReal a a x))
      (by fun_prop : Measurable fun x ↦ F (-1 + 2 * x))]
  have hbeta_pos := ProbabilityTheory.beta_pos ha ha
  have hpdf_eq : (fun x : ℝ ↦ ENNReal.ofReal (ProbabilityTheory.betaPDFReal a a x) *
        F (-1 + 2 * x)) =
      (Set.Ioo (0 : ℝ) 1).indicator (fun x : ℝ ↦
        ENNReal.ofReal ((ProbabilityTheory.beta a a)⁻¹ * (2 : ℝ) ^ (2 - 2 * a)) *
          (F (2 * x + (-1 : ℝ)) * ENNReal.ofReal
            ((1 - (2 * x + (-1 : ℝ)) ^ 2) ^ ((((d : ℝ) - 2) / 2) - 1 / 2)))) := by
    ext x; by_cases hx : x ∈ Set.Ioo (0 : ℝ) 1
    · simp only [Set.indicator_of_mem hx, ProbabilityTheory.betaPDFReal,
        Set.mem_Ioo.mp hx, and_self, ↓reduceIte]
      have hpow := beta_jacobi_rpow_sub_eq (a := a) hx.1 (sub_pos.mpr hx.2)
      have h2c : (2 : ℝ) ^ (2 - 2 * a) * (2 : ℝ) ^ (2 * a - 2) = 1 := by
        rw [← Real.rpow_add two_pos, show (2 - 2 * a) + (2 * a - 2) = 0 by ring, Real.rpow_zero]
      rw [show (-1 : ℝ) + 2 * x = 2 * x + (-1 : ℝ) by ring, mul_comm _ (F (2 * x + (-1 : ℝ))),
        mul_left_comm (ENNReal.ofReal ((ProbabilityTheory.beta a a)⁻¹ * (2 : ℝ) ^ (2 - 2 * a))),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 2; rw [show (((d : ℝ) - 2) / 2) - 1 / 2 = a - 1 by dsimp only [a]; ring, hpow]
      calc 1 / ProbabilityTheory.beta a a * x ^ (a - 1) * (1 - x) ^ (a - 1)
          = (ProbabilityTheory.beta a a)⁻¹ * 1 * (x ^ (a - 1) * (1 - x) ^ (a - 1)) := by ring
        _ = (ProbabilityTheory.beta a a)⁻¹ * (2 : ℝ) ^ (2 - 2 * a) *
              ((2 : ℝ) ^ (2 * a - 2) * (x ^ (a - 1) * (1 - x) ^ (a - 1))) := by
            rw [← h2c]; ring
    · simp only [Set.indicator_of_notMem hx, ProbabilityTheory.betaPDFReal,
        show ¬(0 < x ∧ x < 1) from hx, ↓reduceIte, ENNReal.ofReal_zero, zero_mul]
  have hm_int : Measurable (fun x : ℝ ↦ F (2 * x + (-1 : ℝ)) *
      ENNReal.ofReal ((1 - (2 * x + (-1 : ℝ)) ^ 2) ^ ((((d : ℝ) - 2) / 2) - 1 / 2))) :=
    (hF.comp (by fun_prop)).mul (ENNReal.measurable_ofReal.comp (by fun_prop))
  simp only [Pi.mul_apply]
  rw [hpdf_eq, lintegral_indicator measurableSet_Ioo, lintegral_const_mul _ hm_int,
    setLIntegral_Ioo_mul_add two_pos (-1) 0 1
      (fun u ↦ F u * ENNReal.ofReal ((1 - u ^ 2) ^ ((((d : ℝ) - 2) / 2) - 1 / 2))),
    show (2 : ℝ) * 0 + (-1 : ℝ) = -1 by norm_num, show (2 : ℝ) * 1 + (-1 : ℝ) = 1 by norm_num,
    ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  congr 2; rw [← sphereZonalNormConst_mul_two hd]; ring

/-- Pushforward of `paraboloidSurfaceMeasure d (-1 / 2) γ` under the projected parabolic
coordinate `q ↦ (⟪surfaceUnitDir d _ p, q.1.1⟫, q.1.2)` is `ParabolicBiangle.parabolicMeasure γ
(((d : ℝ) - 2) / 2)`. -/
theorem map_surfaceProjCoord_paraboloidSurfaceMeasure_neg_half {d : ℕ} (hd : 2 ≤ d) {γ : ℝ}
    (hγ : -1 < γ) (p : paraboloidSurface d) :
    Measure.map (fun q : paraboloidSurface d ↦
        (⟪(surfaceUnitDir d (by omega) p : EuclideanSpace ℝ (Fin d)), q.1.1⟫, q.1.2))
      (paraboloidSurfaceMeasure d (-1 / 2) γ) =
      ParabolicBiangle.parabolicMeasure γ (((d : ℝ) - 2) / 2) := by
  have hd_cast : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hβ : -(((d : ℝ) + 1) / 2) < (-1 / 2 : ℝ) := by linarith
  have hb : -1 / 2 < (((d : ℝ) - 2) / 2) := by linarith
  let coord : paraboloidSurface d → ℝ × ℝ := fun q ↦
    (⟪(surfaceUnitDir d (by omega) p : EuclideanSpace ℝ (Fin d)), q.1.1⟫, q.1.2)
  have hcoord_cont : Continuous coord :=
    (continuous_const.inner (continuous_fst.comp continuous_subtype_val)).prodMk
      (continuous_snd.comp continuous_subtype_val)
  have := isProbabilityMeasure_paraboloidSurfaceMeasure hd hβ hγ
  have := ParabolicBiangle.isProbabilityMeasure_parabolicMeasure hγ hb
  have := Measure.isFiniteMeasure_map (paraboloidSurfaceMeasure d (-1 / 2) γ) coord
  refine MeasureTheory.ext_of_forall_integral_eq_of_IsFiniteMeasure fun f ↦ ?_
  rw [MeasureTheory.integral_map hcoord_cont.measurable.aemeasurable
    f.continuous.aestronglyMeasurable]
  let fc : C(paraboloidSurface d, ℝ) := ⟨fun q ↦ f (coord q), f.continuous.comp hcoord_cont⟩
  change ∫ q, fc q ∂(paraboloidSurfaceMeasure d (-1 / 2) γ) =
    ∫ z, f z ∂(ParabolicBiangle.parabolicMeasure γ (((d : ℝ) - 2) / 2))
  rw [integral_paraboloidSurfaceMeasure_continuous hβ hγ fc,
    ParabolicBiangle.integral_parabolicMeasure_eq hγ hb,
    ParabolicBiangle.integral_parabolicBiangle_eq
      (ParabolicBiangle.integrableOn_mul_parabolicWeight hγ hb f.continuous.continuousOn),
    show (-1 / 2 : ℝ) + ((d : ℝ) - 1) / 2 = ((d : ℝ) - 2) / 2 by ring,
    ParabolicBiangle.parabolicNormConst_def, ← sphereZonalNormConst_eq_gegenbauerWeightConst hd,
    mul_comm (sphereZonalNormConst d), mul_assoc]
  congr 1; rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [(volume : Measure ℝ).ae_ne 0] with t _ ht
  rw [Set.uIoc_of_le zero_le_one] at ht
  have ht_pos : 0 < t := ht.1
  have ht_icc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht_pos.le, ht.2⟩
  have hsph : (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
      fc (paraboloidSurfaceClamp d ξ t)) = fun ξ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
      f (Real.sqrt t * ⟪(surfaceUnitDir d (by omega) p : EuclideanSpace ℝ (Fin d)),
        (ξ : EuclideanSpace ℝ (Fin d))⟫, t) := by
    ext ξ; dsimp only [fc, coord, ContinuousMap.coe_mk]
    rw [paraboloidSurfaceClamp_of_mem_Icc d ξ ht_icc, coe_paraboloidSurfaceMk,
      paraboloidSurfaceMap_apply, inner_smul_right]
  rw [hsph]
  change t ^ (((d : ℝ) - 2) / 2) * (1 - t) ^ γ *
      ∫ ξ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1, (fun u : ℝ ↦ f (Real.sqrt t * u, t))
          ⟪(surfaceUnitDir d (by omega) p : EuclideanSpace ℝ (Fin d)),
            (ξ : EuclideanSpace ℝ (Fin d))⟫
        ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) = _
  rw [integral_zonal_uniformSphereMeasure_eq_Ioo hd (surfaceUnitDir d (by omega) p)
    (g := fun u : ℝ ↦ f (Real.sqrt t * u, t))
    ((f.continuous.comp ((continuous_const.mul continuous_id).prodMk
      continuous_const)).aestronglyMeasurable), mul_left_comm]
  congr 1; rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun u hu ↦ ?_
  rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hu
  have hpw : ParabolicBiangle.parabolicWeight γ (((d : ℝ) - 2) / 2) (u * Real.sqrt t, t) *
      Real.sqrt t = (t ^ (((d : ℝ) - 2) / 2) * (1 - t) ^ γ) *
      (1 - u ^ 2) ^ ((((d : ℝ) - 2) / 2) - 1 / 2) := by
    rw [ParabolicBiangle.parabolicWeight_def, mul_pow, Real.sq_sqrt ht_pos.le,
      show t - u ^ 2 * t = t * (1 - u ^ 2) by ring,
      Real.mul_rpow ht_pos.le (by nlinarith [hu.1, hu.2]), Real.sqrt_eq_rpow]
    have hpow : t ^ ((((d : ℝ) - 2) / 2) - 1 / 2) * t ^ (1 / 2 : ℝ) = t ^ (((d : ℝ) - 2) / 2) :=
      by rw [← Real.rpow_add ht_pos]; congr 1; ring
    rw [← hpow]; ring
  rw [mul_comm (Real.sqrt t) u, mul_assoc (f (u * Real.sqrt t, t)), hpw]; ring

/-- Exact $L^1$ isometry of `surfaceTransOp` at `β = -1 / 2` (Proposition 3.6, boundary case). -/
theorem integral_abs_surfaceTransOp_neg_half_eq {d : ℕ} (hd : 2 ≤ d) {γ : ℝ} (hγ : -1 < γ)
    (p : paraboloidSurface d) (g : (ℝ × ℝ) → (ℝ × ℝ) → ℝ)
    (hg : Integrable (g (Real.sqrt p.1.2, p.1.2))
      (ParabolicBiangle.parabolicMeasure γ (((d : ℝ) - 2) / 2))) :
    Integrable (fun q ↦ surfaceTransOp d hd (-1 / 2) γ g p q)
        (paraboloidSurfaceMeasure d (-1 / 2) γ) ∧
      ∫ q, |surfaceTransOp d hd (-1 / 2) γ g p q| ∂(paraboloidSurfaceMeasure d (-1 / 2) γ) =
        ∫ z, |g (Real.sqrt p.1.2, p.1.2) z|
          ∂(ParabolicBiangle.parabolicMeasure γ (((d : ℝ) - 2) / 2)) := by
  let coord : paraboloidSurface d → ℝ × ℝ := fun q ↦
    (⟪(surfaceUnitDir d (by omega) p : EuclideanSpace ℝ (Fin d)), q.1.1⟫, q.1.2)
  have hcoord_m : Measurable coord :=
    ((continuous_const.inner (continuous_fst.comp continuous_subtype_val)).prodMk
      (continuous_snd.comp continuous_subtype_val)).measurable
  have hmap := map_surfaceProjCoord_paraboloidSurfaceMeasure_neg_half hd hγ p
  have hg_int : Integrable (fun q ↦ surfaceTransOp d hd (-1 / 2) γ g p q)
      (paraboloidSurfaceMeasure d (-1 / 2) γ) := by
    rw [show (fun q ↦ surfaceTransOp d hd (-1 / 2) γ g p q) =
      g (Real.sqrt p.1.2, p.1.2) ∘ coord from funext (surfaceTransOp_neg_half d hd γ g p)]
    exact (integrable_map_measure (hmap.symm ▸ hg.aestronglyMeasurable) hcoord_m.aemeasurable).mp
      (hmap.symm ▸ hg)
  refine ⟨hg_int, ?_⟩
  have him := integral_map hcoord_m.aemeasurable (hmap.symm ▸ hg.abs.aestronglyMeasurable)
  dsimp only [coord] at him; rw [hmap] at him
  simpa only [surfaceTransOp_neg_half] using him.symm

private lemma measurable_lintegral_parabolicSlice (b : ℝ) {F : ℝ × ℝ → ℝ} (hF : Measurable F) :
    Measurable fun s : ℝ ↦ ∫⁻ y in Set.Ioo (-1 : ℝ) 1,
      ENNReal.ofReal (|F (Real.sqrt s * y, s)| * (1 - y ^ 2) ^ (b - 1 / 2)) :=
  (ENNReal.measurable_ofReal.comp (((continuous_abs.measurable.comp hF).comp
    ((measurable_fst.sqrt.mul measurable_snd).prodMk measurable_fst)).mul
    ((measurable_const.sub (measurable_snd.pow_const 2)).pow_const
      (b - 1 / 2)))).lintegral_prod_right' (ν := volume.restrict (Set.Ioo (-1 : ℝ) 1))

private lemma lintegral_enorm_parabolicMeasure_eq {γ b : ℝ} (hγ : -1 < γ) (hb : -1 / 2 < b)
    {G : ℝ × ℝ → ℝ} (hG : Measurable G) :
    ∫⁻ z, ‖G z‖ₑ ∂(ParabolicBiangle.parabolicMeasure γ b) =
      ENNReal.ofReal (ParabolicBiangle.parabolicNormConst γ b) *
        ∫⁻ s in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (s ^ b * (1 - s) ^ γ) *
          ∫⁻ y in Set.Ioo (-1 : ℝ) 1,
            ENNReal.ofReal (|G (Real.sqrt s * y, s)| * (1 - y ^ 2) ^ (b - 1 / 2)) := by
  have hc_pos := ParabolicBiangle.parabolicNormConst_pos hγ hb
  let w : ℝ × ℝ → ℝ≥0∞ := fun z ↦ ENNReal.ofReal
    (ParabolicBiangle.parabolicNormConst γ b * ParabolicBiangle.parabolicWeight γ b z)
  have hw : Measurable w :=
    ENNReal.measurable_ofReal.comp ((ParabolicBiangle.measurable_parabolicWeight γ b).const_mul _)
  rw [ParabolicBiangle.parabolicMeasure_def, lintegral_withDensity_eq_lintegral_mul _ hw hG.eNorm,
    show (fun z : ℝ × ℝ ↦ ‖G z‖ₑ) = fun z ↦ ENNReal.ofReal |G z| from
      funext fun z ↦ Real.eNorm_eq_ofReal_abs _]
  let H : ℝ × ℝ → ℝ≥0∞ := ParabolicBiangle.parabolicBiangle.indicator
    fun z ↦ ENNReal.ofReal (|G z| * ParabolicBiangle.parabolicWeight γ b z)
  have hH_meas : Measurable H :=
    (ENNReal.measurable_ofReal.comp ((continuous_abs.measurable.comp hG).mul
      (ParabolicBiangle.measurable_parabolicWeight γ b))).indicator
      ParabolicBiangle.measurableSet_parabolicBiangle
  have hstep1 : ∫⁻ z in ParabolicBiangle.parabolicBiangle, w z * ENNReal.ofReal |G z| =
      ENNReal.ofReal (ParabolicBiangle.parabolicNormConst γ b) * ∫⁻ z, H z := by
    rw [← lintegral_indicator ParabolicBiangle.measurableSet_parabolicBiangle,
      ← lintegral_const_mul _ hH_meas]
    refine lintegral_congr fun z ↦ ?_
    by_cases hz : z ∈ ParabolicBiangle.parabolicBiangle
    · simp only [H, Set.indicator_of_mem hz, w]
      rw [← ENNReal.ofReal_mul (mul_nonneg hc_pos.le
          (ParabolicBiangle.parabolicWeight_nonneg γ b hz)), ← ENNReal.ofReal_mul hc_pos.le]
      congr 1; ring
    · simp [H, hz]
  simp only [Pi.mul_apply]; rw [hstep1]; congr 1
  rw [Measure.volume_eq_prod, lintegral_prod_symm _ hH_meas.aemeasurable]
  have hout : ∫⁻ s : ℝ, ∫⁻ x₁ : ℝ, H (x₁, s) =
      ∫⁻ s in Set.Ioo (0 : ℝ) 1, ∫⁻ x₁ : ℝ, H (x₁, s) := by
    rw [← lintegral_indicator measurableSet_Ioo]; refine lintegral_congr_ae ?_
    filter_upwards [(volume : Measure ℝ).ae_ne 0, (volume : Measure ℝ).ae_ne 1] with s hs0 hs1
    by_cases hs : s ∈ Set.Ioo (0 : ℝ) 1
    · rw [Set.indicator_of_mem hs]
    · rw [Set.indicator_of_notMem hs]
      have hm_in : Measurable fun x₁ : ℝ ↦ H (x₁, s) :=
        hH_meas.comp (measurable_id.prodMk measurable_const)
      refine (lintegral_eq_zero_iff hm_in).mpr ?_
      filter_upwards with x₁
      exact Set.indicator_of_notMem (fun hx ↦ hs ⟨lt_of_le_of_ne
        (ParabolicBiangle.snd_mem_Icc_of_mem_parabolicBiangle hx).1 (Ne.symm hs0),
        lt_of_le_of_ne (ParabolicBiangle.snd_mem_Icc_of_mem_parabolicBiangle hx).2 hs1⟩) _
  rw [hout]; refine setLIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
  have hsqrt_pos : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs.1
  let hs_fn : ℝ → ℝ≥0∞ := fun x₁ ↦
    ENNReal.ofReal (|G (x₁, s)| * ParabolicBiangle.parabolicWeight γ b (x₁, s))
  have hin : (∫⁻ x₁ : ℝ, H (x₁, s)) =
      ∫⁻ x₁ in Set.Ioo (-Real.sqrt s) (Real.sqrt s), hs_fn x₁ := by
    rw [← lintegral_indicator measurableSet_Ioo]; refine lintegral_congr_ae ?_
    filter_upwards [(volume : Measure ℝ).ae_ne (-Real.sqrt s),
      (volume : Measure ℝ).ae_ne (Real.sqrt s)] with x₁ hxm hxp
    by_cases hx₁ : x₁ ∈ Set.Ioo (-Real.sqrt s) (Real.sqrt s)
    · have hmem : (x₁, s) ∈ ParabolicBiangle.parabolicBiangle :=
        ParabolicBiangle.mem_parabolicBiangle_iff.mpr ⟨(sq_abs x₁).symm.trans_le
          ((pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ⟨hx₁.1.le, hx₁.2.le⟩) 2).trans_eq
            (Real.sq_sqrt hs.1.le)), hs.2.le⟩
      simp [H, hs_fn, hx₁, hmem]
    · rw [Set.indicator_of_notMem hx₁]; refine Set.indicator_of_notMem (fun hx ↦ hx₁ ?_) _
      have hsq : |x₁| ≤ Real.sqrt s := by
        simpa [Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt
          (ParabolicBiangle.mem_parabolicBiangle_iff.mp hx).1
      exact ⟨lt_of_le_of_ne (abs_le.mp hsq).1 (Ne.symm hxm), lt_of_le_of_ne (abs_le.mp hsq).2 hxp⟩
  have hsub := setLIntegral_Ioo_mul_add hsqrt_pos 0 (-1) 1 hs_fn
  simp only [add_zero, mul_neg_one, mul_one] at hsub
  have hin_eq : ∫⁻ x₁ in Set.Ioo (-Real.sqrt s) (Real.sqrt s), hs_fn x₁ =
      ENNReal.ofReal (Real.sqrt s) * ∫⁻ y in Set.Ioo (-1 : ℝ) 1, hs_fn (Real.sqrt s * y) := by
    rw [hsub, ← mul_assoc, ← ENNReal.ofReal_mul hsqrt_pos.le, mul_inv_cancel₀ hsqrt_pos.ne',
      ENNReal.ofReal_one, one_mul]
  have hm_hs : Measurable (fun y : ℝ ↦ hs_fn (Real.sqrt s * y)) :=
    ENNReal.measurable_ofReal.comp (((continuous_abs.measurable.comp hG).comp
      ((measurable_const.mul measurable_id).prodMk measurable_const)).mul
      ((ParabolicBiangle.measurable_parabolicWeight γ b).comp
        ((measurable_const.mul measurable_id).prodMk measurable_const)))
  have hm_rhs : Measurable (fun y : ℝ ↦
      ENNReal.ofReal (|G (Real.sqrt s * y, s)| * (1 - y ^ 2) ^ (b - 1 / 2))) :=
    ENNReal.measurable_ofReal.comp (((continuous_abs.measurable.comp hG).comp
      ((measurable_const.mul measurable_id).prodMk measurable_const)).mul
      ((measurable_const.sub (measurable_id.pow_const 2)).pow_const (b - 1 / 2)))
  rw [hin, hin_eq, ← lintegral_const_mul _ hm_hs, ← lintegral_const_mul _ hm_rhs]
  refine setLIntegral_congr_fun measurableSet_Ioo fun y hy ↦ ?_
  have hs_nn : 0 ≤ s ^ b * (1 - s) ^ γ :=
    mul_nonneg (Real.rpow_nonneg hs.1.le _) (Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _)
  rw [← ENNReal.ofReal_mul hsqrt_pos.le, ← ENNReal.ofReal_mul hs_nn]
  congr 1
  rw [ParabolicBiangle.parabolicWeight_def, mul_pow, Real.sq_sqrt hs.1.le,
    show s - s * y ^ 2 = s * (1 - y ^ 2) by ring,
    Real.mul_rpow hs.1.le (by nlinarith [hy.1, hy.2])]
  have hpow : Real.sqrt s * s ^ (b - 1 / 2) = s ^ b := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hs.1]; congr 1; ring
  calc Real.sqrt s * (|G (Real.sqrt s * y, s)| * ((1 - s) ^ γ * (s ^ (b - 1 / 2) *
          (1 - y ^ 2) ^ (b - 1 / 2))))
      = (Real.sqrt s * s ^ (b - 1 / 2)) * (1 - s) ^ γ *
          (|G (Real.sqrt s * y, s)| * (1 - y ^ 2) ^ (b - 1 / 2)) := by ring
    _ = _ := by rw [hpow]

private lemma measurable_surfaceUnitDir (d : ℕ) (hd : 1 ≤ d) :
    Measurable (surfaceUnitDir d hd) := by
  refine Measurable.subtype_mk ?_
  rw [show (fun p : paraboloidSurface d ↦ (surfaceUnitDir d hd p : EuclideanSpace ℝ (Fin d))) =
    fun p ↦ if p.1.2 = 0 then EuclideanSpace.single ⟨0, by omega⟩ 1
    else (Real.sqrt p.1.2)⁻¹ • p.1.1 from funext (surfaceUnitDir_def d hd)]
  exact Measurable.ite ((measurableSet_singleton (0 : ℝ)).preimage
    (measurable_snd.comp measurable_subtype_coe)) measurable_const (by fun_prop)

private lemma stronglyMeasurable_uncurry_surfaceTransOp {d : ℕ} (hd : 2 ≤ d) (β γ : ℝ)
    {g : (ℝ × ℝ) → (ℝ × ℝ) → ℝ} (hg : Measurable (Function.uncurry g)) :
    StronglyMeasurable (Function.uncurry (surfaceTransOp d hd β γ g)) := by
  have hm_dir : Measurable fun p : paraboloidSurface d ↦
      (surfaceUnitDir d (by omega) p : EuclideanSpace ℝ (Fin d)) :=
    measurable_subtype_coe.comp (measurable_surfaceUnitDir d (by omega))
  by_cases hβ : β = -1 / 2
  · subst hβ
    rw [show Function.uncurry (surfaceTransOp d hd (-1 / 2) γ g) =
      fun pq : paraboloidSurface d × paraboloidSurface d ↦
        Function.uncurry g ((Real.sqrt pq.1.1.2, pq.1.1.2),
          (⟪(surfaceUnitDir d (by omega) pq.1 : EuclideanSpace ℝ (Fin d)), pq.2.1.1⟫, pq.2.1.2))
      from funext fun pq ↦ surfaceTransOp_neg_half d hd γ g pq.1 pq.2]
    have hm1 : Measurable fun pq : paraboloidSurface d × paraboloidSurface d ↦ pq.1.1.2 :=
      measurable_snd.comp (measurable_subtype_coe.comp measurable_fst)
    have hm_inn : Measurable fun pq : paraboloidSurface d × paraboloidSurface d ↦
        ⟪(surfaceUnitDir d (by omega) pq.1 : EuclideanSpace ℝ (Fin d)), pq.2.1.1⟫ :=
      (continuous_fst.inner continuous_snd).measurable.comp ((hm_dir.comp measurable_fst).prodMk
        (measurable_fst.comp (measurable_subtype_coe.comp measurable_snd)))
    have hm_snd2 : Measurable fun pq : paraboloidSurface d × paraboloidSurface d ↦ pq.2.1.2 :=
      measurable_snd.comp (measurable_subtype_coe.comp measurable_snd)
    exact (hg.comp ((hm1.sqrt.prodMk hm1).prodMk (hm_inn.prodMk hm_snd2))).stronglyMeasurable
  · rw [show Function.uncurry (surfaceTransOp d hd β γ g) =
      fun pq : paraboloidSurface d × paraboloidSurface d ↦
        Polynomial.jacobiWeightNormConst (((d : ℝ) - 2) / 2) (β - 1 / 2) *
          Polynomial.gegenbauerWeightConst (β + 1 / 2) * ∫ z₁ in (-1 : ℝ)..1, ∫ z₂ in (-1 : ℝ)..1,
            Function.uncurry g ((Real.sqrt pq.1.1.2, pq.1.1.2),
              (Real.sqrt pq.2.1.2 * ((1 - z₁) / 2 *
                ⟪(surfaceUnitDir d (by omega) pq.1 : EuclideanSpace ℝ (Fin d)),
                  (surfaceUnitDir d (by omega) pq.2 : EuclideanSpace ℝ (Fin d))⟫ +
                (1 + z₁) / 2 * z₂), pq.2.1.2)) *
              (1 - z₁) ^ (((d : ℝ) - 2) / 2) * (1 + z₁) ^ (β - 1 / 2) * (1 - z₂ ^ 2) ^ β
      from funext fun pq ↦ surfaceTransOp_of_ne d hd hβ γ g pq.1 pq.2]
    refine StronglyMeasurable.const_mul ?_ _
    simp_rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    let μI : Measure ℝ := volume.restrict (Set.Ioc (-1 : ℝ) 1)
    let T := ((paraboloidSurface d × paraboloidSurface d) × ℝ) × ℝ
    have hm_pq1 : Measurable fun x : T ↦ x.1.1.1 :=
      measurable_fst.comp (measurable_fst.comp measurable_fst)
    have hm_pq2 : Measurable fun x : T ↦ x.1.1.2 :=
      measurable_snd.comp (measurable_fst.comp measurable_fst)
    have hm_t1 : Measurable fun x : T ↦ x.1.1.1.1.2 :=
      (measurable_snd.comp measurable_subtype_coe).comp hm_pq1
    have hm_t2 : Measurable fun x : T ↦ x.1.1.2.1.2 :=
      (measurable_snd.comp measurable_subtype_coe).comp hm_pq2
    have hm_inn : Measurable fun x : T ↦
        ⟪(surfaceUnitDir d (by omega) x.1.1.1 : EuclideanSpace ℝ (Fin d)),
          (surfaceUnitDir d (by omega) x.1.1.2 : EuclideanSpace ℝ (Fin d))⟫ :=
      (continuous_fst.inner continuous_snd).measurable.comp
        ((hm_dir.comp hm_pq1).prodMk (hm_dir.comp hm_pq2))
    have hm_z1 : Measurable fun x : T ↦ x.1.2 := measurable_snd.comp measurable_fst
    have hm2 : Measurable fun x : T ↦
        (Real.sqrt x.1.1.2.1.2 * ((1 - x.1.2) / 2 *
          ⟪(surfaceUnitDir d (by omega) x.1.1.1 : EuclideanSpace ℝ (Fin d)),
            (surfaceUnitDir d (by omega) x.1.1.2 : EuclideanSpace ℝ (Fin d))⟫ +
          (1 + x.1.2) / 2 * x.2), x.1.1.2.1.2) :=
      (hm_t2.sqrt.mul ((((measurable_const.sub hm_z1).div_const 2).mul hm_inn).add
        (((measurable_const.add hm_z1).div_const 2).mul measurable_snd))).prodMk hm_t2
    have hsm : StronglyMeasurable fun x : T ↦
        Function.uncurry g ((Real.sqrt x.1.1.1.1.2, x.1.1.1.1.2),
          (Real.sqrt x.1.1.2.1.2 * ((1 - x.1.2) / 2 *
            ⟪(surfaceUnitDir d (by omega) x.1.1.1 : EuclideanSpace ℝ (Fin d)),
              (surfaceUnitDir d (by omega) x.1.1.2 : EuclideanSpace ℝ (Fin d))⟫ +
            (1 + x.1.2) / 2 * x.2), x.1.1.2.1.2)) *
          (1 - x.1.2) ^ (((d : ℝ) - 2) / 2) * (1 + x.1.2) ^ (β - 1 / 2) * (1 - x.2 ^ 2) ^ β :=
      ((((hg.comp ((hm_t1.sqrt.prodMk hm_t1).prodMk hm2)).mul (by fun_prop)).mul
        (by fun_prop)).mul (by fun_prop)).stronglyMeasurable
    exact (hsm.integral_prod_right' (ν := μI)).integral_prod_right' (ν := μI)

private lemma ae_snd_paraboloidSurfaceMeasure {d : ℕ} (hd : 2 ≤ d) {β γ : ℝ} (hβ : -1 / 2 < β)
    {P : ℝ → Prop} (hPm : MeasurableSet {s : ℝ | P s})
    (hP : ∀ᵐ s ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)), P s) :
    ∀ᵐ q : paraboloidSurface d ∂(paraboloidSurfaceMeasure d β γ),
      q.1.2 ∈ Set.Ioo (0 : ℝ) 1 ∧ P q.1.2 := by
  have hd_cast : (2 : ℝ) ≤ d := by exact_mod_cast hd
  let b : ℝ := β + ((d : ℝ) - 1) / 2
  have hb : -1 / 2 < b := by dsimp only [b]; linarith
  let ν := ((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1)).withDensity fun t ↦
    ENNReal.ofReal (Polynomial.jacobiBetaConst b γ * (t ^ b * (1 - t) ^ γ))
  let Φ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × ℝ → paraboloidSurface d :=
    fun x ↦ paraboloidSurfaceClamp d x.1 x.2
  have hν_ac : ν ≪ volume.restrict (Set.Ioo (0 : ℝ) 1) := withDensity_absolutelyContinuous _ _
  have hs_ν : ∀ᵐ s ∂ν, s ∈ Set.Ioo (0 : ℝ) 1 ∧ P s :=
    (ae_iff.mpr (hν_ac (ae_iff.mp (ae_restrict_mem measurableSet_Ioo)))).and
      (ae_iff.mpr (hν_ac (ae_iff.mp hP)))
  have hprod_ae : ∀ᵐ x ∂((uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).prod ν),
      (Φ x).1.2 ∈ Set.Ioo (0 : ℝ) 1 ∧ P (Φ x).1.2 := by
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae hs_ν] with x hx
    have hΦs : (Φ x).1.2 = x.2 := by
      dsimp only [Φ]; rw [paraboloidSurfaceClamp_of_mem_Icc d x.1 (Set.Ioo_subset_Icc_self hx.1),
        paraboloidSurfaceMk_snd]
    rwa [hΦs]
  have hset_q : MeasurableSet {q : paraboloidSurface d | q.1.2 ∈ Set.Ioo (0 : ℝ) 1 ∧ P q.1.2} :=
    (measurableSet_Ioo.preimage (measurable_snd.comp measurable_subtype_coe)).inter
      (hPm.preimage (measurable_snd.comp measurable_subtype_coe))
  rw [paraboloidSurfaceMeasure_def]
  exact (ae_map_iff (continuous_paraboloidSurfaceClamp d).measurable.aemeasurable hset_q).mpr
    (by simpa [ν, b, Φ] using hprod_ae)

private lemma ae_surfaceTransOp_eq_mk_of_integrable {d : ℕ} (hd : 2 ≤ d) {β γ : ℝ}
    (hβ_gt : -1 / 2 < β) (hγ : -1 < γ) (p : paraboloidSurface d) (g : (ℝ × ℝ) → (ℝ × ℝ) → ℝ)
    (hg : Integrable (g (Real.sqrt p.1.2, p.1.2))
      (ParabolicBiangle.parabolicMeasure γ (β + ((d : ℝ) - 1) / 2))) :
    (fun q ↦ surfaceTransOp d hd β γ g p q) =ᵐ[paraboloidSurfaceMeasure d β γ]
      fun q ↦ surfaceTransOp d hd β γ
        (fun _ ↦ hg.aestronglyMeasurable.mk (g (Real.sqrt p.1.2, p.1.2))) p q := by
  have hd_cast : (2 : ℝ) ≤ d := by exact_mod_cast hd
  let b : ℝ := β + ((d : ℝ) - 1) / 2
  have hb : -1 / 2 < b := by dsimp only [b]; linarith
  let G : ℝ × ℝ → ℝ := g (Real.sqrt p.1.2, p.1.2)
  let G' : ℝ × ℝ → ℝ := hg.aestronglyMeasurable.mk G
  have hae_G : G =ᵐ[ParabolicBiangle.parabolicMeasure γ b] G' := hg.aestronglyMeasurable.ae_eq_mk
  let B : Set (ℝ × ℝ) := toMeasurable (ParabolicBiangle.parabolicMeasure γ b) {z | G z ≠ G' z}
  have hB_meas : MeasurableSet B := measurableSet_toMeasurable _ _
  have hB_sub : {z | G z ≠ G' z} ⊆ B := subset_toMeasurable _ _
  have hmB : Measurable (B.indicator fun _ : ℝ × ℝ ↦ (1 : ℝ)) :=
    measurable_const.indicator hB_meas
  have hB_slice_eq : ∫⁻ s in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (s ^ b * (1 - s) ^ γ) *
      ∫⁻ y in Set.Ioo (-1 : ℝ) 1,
        ENNReal.ofReal (|B.indicator (fun _ ↦ (1 : ℝ)) (Real.sqrt s * y, s)| *
          (1 - y ^ 2) ^ (b - 1 / 2)) = 0 := by
    have hl := lintegral_enorm_parabolicMeasure_eq hγ hb hmB
    have hl0 : ∫⁻ z, ‖B.indicator (fun _ ↦ (1 : ℝ)) z‖ₑ
        ∂(ParabolicBiangle.parabolicMeasure γ b) = 0 := by
      have hlen : (fun z : ℝ × ℝ ↦ ‖B.indicator (fun _ ↦ (1 : ℝ)) z‖ₑ) =
          B.indicator (fun _ ↦ 1) := by ext z; by_cases hz : z ∈ B <;> simp [hz]
      rw [hlen, lintegral_indicator hB_meas, setLIntegral_one, measure_toMeasurable]
      exact ae_iff.mp hae_G
    rw [hl0] at hl
    exact (mul_eq_zero.mp hl.symm).resolve_left
      (ENNReal.ofReal_pos.mpr (ParabolicBiangle.parabolicNormConst_pos hγ hb)).ne'
  have hm_slice : Measurable fun s : ℝ ↦ ENNReal.ofReal (s ^ b * (1 - s) ^ γ) *
      ∫⁻ y in Set.Ioo (-1 : ℝ) 1,
        ENNReal.ofReal (|B.indicator (fun _ ↦ (1 : ℝ)) (Real.sqrt s * y, s)| *
          (1 - y ^ 2) ^ (b - 1 / 2)) :=
    (ENNReal.measurable_ofReal.comp (by fun_prop)).mul (measurable_lintegral_parabolicSlice b hmB)
  have hs_null : ∀ᵐ s ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)),
      ∫⁻ y in Set.Ioo (-1 : ℝ) 1,
        ENNReal.ofReal (|B.indicator (fun _ ↦ (1 : ℝ)) (Real.sqrt s * y, s)| *
          (1 - y ^ 2) ^ (b - 1 / 2)) = 0 := by
    filter_upwards [(lintegral_eq_zero_iff hm_slice).mp hB_slice_eq,
      ae_restrict_mem measurableSet_Ioo] with s hs_eq hs_mem
    have hs_pos : 0 < s ^ b * (1 - s) ^ γ := mul_pos
      (Real.rpow_pos_of_pos hs_mem.1 _) (Real.rpow_pos_of_pos (sub_pos.mpr hs_mem.2) _)
    exact (mul_eq_zero.mp hs_eq).resolve_left (ENNReal.ofReal_pos.mpr hs_pos).ne'
  have hq_ae_good := ae_snd_paraboloidSurfaceMeasure hd (γ := γ) hβ_gt
    ((measurableSet_singleton (0 : ℝ≥0∞)).preimage (measurable_lintegral_parabolicSlice b hmB))
    hs_null
  filter_upwards [hq_ae_good] with q ⟨_, hq_null⟩
  rw [surfaceTransOp_of_ne d hd hβ_gt.ne', surfaceTransOp_of_ne d hd hβ_gt.ne']
  congr 1; refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [(volume : Measure ℝ).ae_ne 1] with z₁ hz₁_ne hz₁
  rw [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hz₁
  have hz₁_lt : z₁ < 1 := lt_of_le_of_ne hz₁.2 hz₁_ne
  have hc_pos : 0 < (1 + z₁) / 2 := by linarith [hz₁.1]
  let u : ℝ := ⟪(surfaceUnitDir d (by omega) p : EuclideanSpace ℝ (Fin d)),
    (surfaceUnitDir d (by omega) q : EuclideanSpace ℝ (Fin d))⟫
  have hu_Icc : u ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mp <| by
    have hcs := abs_real_inner_le_norm
      (surfaceUnitDir d (by omega) p : EuclideanSpace ℝ (Fin d))
      (surfaceUnitDir d (by omega) q : EuclideanSpace ℝ (Fin d))
    rwa [norm_eq_of_mem_sphere, norm_eq_of_mem_sphere, mul_one] at hcs
  let I_B : ℝ → ℝ≥0∞ := fun y ↦ (B.indicator (fun _ ↦ (1 : ℝ≥0∞))) (Real.sqrt q.1.2 * y, q.1.2)
  have hm_IB : Measurable I_B :=
    (measurable_const.indicator hB_meas).comp ((measurable_const.mul measurable_id).prodMk
      measurable_const)
  have hIB_zero : ∫⁻ y in Set.Ioo (-1 : ℝ) 1, I_B y = 0 := by
    have hm_y : Measurable fun y : ℝ ↦
        ENNReal.ofReal (|B.indicator (fun _ ↦ (1 : ℝ)) (Real.sqrt q.1.2 * y, q.1.2)| *
          (1 - y ^ 2) ^ (b - 1 / 2)) :=
      ENNReal.measurable_ofReal.comp (((continuous_abs.measurable.comp hmB).comp
        ((measurable_const.mul measurable_id).prodMk measurable_const)).mul
        ((measurable_const.sub (measurable_id.pow_const 2)).pow_const (b - 1 / 2)))
    refine lintegral_eq_zero_iff hm_IB |>.mpr ?_
    filter_upwards [(lintegral_eq_zero_iff hm_y).mp hq_null,
      ae_restrict_mem measurableSet_Ioo] with y hy0 hy_mem
    by_cases hyB : (Real.sqrt q.1.2 * y, q.1.2) ∈ B
    · have h1y : 0 < (1 - y ^ 2) ^ (b - 1 / 2) :=
        Real.rpow_pos_of_pos (by nlinarith [hy_mem.1, hy_mem.2]) _
      simp only [Set.indicator_of_mem hyB, abs_one, one_mul, Pi.zero_apply,
        ENNReal.ofReal_eq_zero] at hy0
      linarith
    · simp [I_B, Set.indicator_of_notMem hyB]
  have hz₂_sub : Set.Ioo ((1 + z₁) / 2 * (-1) + (1 - z₁) / 2 * u)
      ((1 + z₁) / 2 * 1 + (1 - z₁) / 2 * u) ⊆ Set.Ioo (-1 : ℝ) 1 := fun y hy ↦
    ⟨by nlinarith [hz₁.1, hz₁_lt, hu_Icc.1, hu_Icc.2, hy.1],
      by nlinarith [hz₁.1, hz₁_lt, hu_Icc.1, hu_Icc.2, hy.2]⟩
  have h_sub_lint :
      ∫⁻ z₂ in Set.Ioo (-1 : ℝ) 1, I_B ((1 + z₁) / 2 * z₂ + (1 - z₁) / 2 * u) = 0 :=
    le_antisymm (by
      rw [setLIntegral_Ioo_mul_add hc_pos ((1 - z₁) / 2 * u) (-1) 1 I_B]
      calc ENNReal.ofReal ((1 + z₁) / 2)⁻¹ * ∫⁻ y in Set.Ioo _ _, I_B y
          ≤ ENNReal.ofReal ((1 + z₁) / 2)⁻¹ * ∫⁻ y in Set.Ioo (-1 : ℝ) 1, I_B y :=
            mul_le_mul' le_rfl (lintegral_mono' (Measure.restrict_mono hz₂_sub le_rfl) le_rfl)
        _ = 0 := by rw [hIB_zero, mul_zero]) bot_le
  have hm_IB_z₂ : Measurable fun z₂ ↦ I_B ((1 + z₁) / 2 * z₂ + (1 - z₁) / 2 * u) :=
    hm_IB.comp ((measurable_const.mul measurable_id).add measurable_const)
  have hz₂_ae : ∀ᵐ z₂ ∂(volume.restrict (Set.Ioc (-1 : ℝ) 1)),
      (Real.sqrt q.1.2 * ((1 - z₁) / 2 * u + (1 + z₁) / 2 * z₂), q.1.2) ∉ B := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    filter_upwards [(lintegral_eq_zero_iff hm_IB_z₂).mp h_sub_lint] with z₂ hz₂ hmem
    simp only [I_B, add_comm ((1 + z₁) / 2 * z₂), Set.indicator_of_mem hmem,
      Pi.zero_apply, one_ne_zero] at hz₂
  refine intervalIntegral.integral_congr_ae ?_
  rw [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  filter_upwards [(ae_restrict_iff' measurableSet_Ioc).mp hz₂_ae] with z₂ hz₂_imp hz₂_mem
  have hGeq : G (Real.sqrt q.1.2 * ((1 - z₁) / 2 * u + (1 + z₁) / 2 * z₂), q.1.2) =
      G' (Real.sqrt q.1.2 * ((1 - z₁) / 2 * u + (1 + z₁) / 2 * z₂), q.1.2) := by
    by_contra hne; exact (hz₂_imp hz₂_mem) (hB_sub hne)
  change G (Real.sqrt q.1.2 * ((1 - z₁) / 2 * u + (1 + z₁) / 2 * z₂), q.1.2) *
      (1 - z₁) ^ (((d : ℝ) - 2) / 2) * (1 + z₁) ^ (β - 1 / 2) * (1 - z₂ ^ 2) ^ β = _
  rw [hGeq]

private lemma lintegral_surfaceTransOp_slice_le {d : ℕ} (hd : 2 ≤ d) {β γ s : ℝ}
    (hβ_gt : -1 / 2 < β) (hs_mem : s ∈ Set.Ioo (0 : ℝ) 1) (p : paraboloidSurface d)
    {G' : ℝ × ℝ → ℝ} (hG'_meas : Measurable G') :
    ∫⁻ ξ, ‖surfaceTransOp d hd β γ (fun _ ↦ G') p (paraboloidSurfaceClamp d ξ s)‖ₑ
        ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) ≤
      ENNReal.ofReal (sphereZonalNormConst d *
          (Polynomial.jacobiWeightNormConst (((d : ℝ) - 2) / 2) (β - 1 / 2) *
            Polynomial.gegenbauerWeightConst (β + 1 / 2)) *
          tripleIntegralBoundConst (((d : ℝ) - 2) / 2) (β + 1 / 2)) *
        ∫⁻ y in Set.Ioo (-1 : ℝ) 1,
          ENNReal.ofReal (|G' (Real.sqrt s * y, s)| *
            (1 - y ^ 2) ^ (β + ((d : ℝ) - 1) / 2 - 1 / 2)) := by
  have hd_cast : (2 : ℝ) ≤ d := by exact_mod_cast hd
  let lam : ℝ := ((d : ℝ) - 2) / 2; let σ : ℝ := β + 1 / 2; let b : ℝ := β + ((d : ℝ) - 1) / 2
  have hlam : 0 ≤ lam := by dsimp only [lam]; linarith
  have hσ : 0 < σ := by dsimp only [σ]; linarith
  let Cβ : ℝ := Polynomial.jacobiWeightNormConst lam (β - 1 / 2) *
    Polynomial.gegenbauerWeightConst (β + 1 / 2)
  have hCβ_pos : 0 < Cβ := mul_pos
    (Polynomial.jacobiWeightNormConst_pos (by linarith) (by linarith))
    (Polynomial.gegenbauerWeightConst_pos (by linarith))
  let H : ℝ → ℝ := fun y ↦ G' (Real.sqrt s * y, s)
  let hs_u : ℝ → ℝ := fun u ↦ Cβ * ∫ z₁ in (-1 : ℝ)..1, ∫ z₂ in (-1 : ℝ)..1,
    H ((1 - z₁) / 2 * u + (1 + z₁) / 2 * z₂) *
      (1 - z₁) ^ lam * (1 + z₁) ^ (β - 1 / 2) * (1 - z₂ ^ 2) ^ β
  have hH_meas : Measurable H :=
    hG'_meas.comp ((measurable_const.mul measurable_id).prodMk measurable_const)
  have hsu_sm : StronglyMeasurable hs_u := by
    refine StronglyMeasurable.const_mul ?_ _
    simp_rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    let μI := volume.restrict (Set.Ioc (-1 : ℝ) 1)
    have hm1 : Measurable fun q : (ℝ × ℝ) × ℝ ↦ (1 - q.1.2) ^ lam :=
      (measurable_const.sub (measurable_snd.comp measurable_fst)).pow_const lam
    have hm2 : Measurable fun q : (ℝ × ℝ) × ℝ ↦ (1 + q.1.2) ^ (β - 1 / 2) :=
      (measurable_const.add (measurable_snd.comp measurable_fst)).pow_const (β - 1 / 2)
    have hm3 : Measurable fun q : (ℝ × ℝ) × ℝ ↦ (1 - q.2 ^ 2) ^ β :=
      (measurable_const.sub (measurable_snd.pow_const 2)).pow_const β
    exact (((((hH_meas.comp (by fun_prop : Measurable fun q : (ℝ × ℝ) × ℝ ↦
      (1 - q.1.2) / 2 * q.1.1 + (1 + q.1.2) / 2 * q.2)).mul hm1).mul hm2).mul
      hm3).stronglyMeasurable.integral_prod_right' (ν := μI)).integral_prod_right' (ν := μI)
  have hT_eq : ∀ ξ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      surfaceTransOp d hd β γ (fun _ ↦ G') p (paraboloidSurfaceClamp d ξ s) =
        hs_u ⟪(surfaceUnitDir d (by omega) p : EuclideanSpace ℝ (Fin d)),
          (ξ : EuclideanSpace ℝ (Fin d))⟫ := fun ξ ↦ by
    rw [surfaceTransOp_of_ne d hd hβ_gt.ne',
      paraboloidSurfaceClamp_of_mem_Icc d ξ (Set.Ioo_subset_Icc_self hs_mem),
      coe_paraboloidSurfaceMk, paraboloidSurfaceMap_apply,
      surfaceUnitDir_paraboloidSurfaceMk d (by omega) ξ (Set.Ioo_subset_Icc_self hs_mem) hs_mem.1]
  have hsph_eq : ∫⁻ ξ, ‖surfaceTransOp d hd β γ (fun _ ↦ G') p (paraboloidSurfaceClamp d ξ s)‖ₑ
        ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) =
      ENNReal.ofReal (sphereZonalNormConst d) *
        ∫⁻ u in Set.Ioo (-1 : ℝ) 1, ENNReal.ofReal |hs_u u| *
          ENNReal.ofReal ((1 - u ^ 2) ^ (lam - 1 / 2)) := by
    simp_rw [hT_eq, Real.eNorm_eq_ofReal_abs]
    exact lintegral_zonal_uniformSphereMeasure_eq_Ioo hd (surfaceUnitDir d (by omega) p)
      (ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp hsu_sm.measurable))
  have hm_Gabs : Measurable fun y ↦ ENNReal.ofReal |H y| :=
    ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp hH_meas)
  have hm_in (u z₁ : ℝ) : Measurable fun z₂ : ℝ ↦
      ENNReal.ofReal |H ((1 - z₁) / 2 * u + (1 + z₁) / 2 * z₂)| *
        ENNReal.ofReal ((1 - z₁) ^ lam * (1 + z₁) ^ (σ - 1) * (1 - z₂ ^ 2) ^ (σ - 1 / 2)) :=
    (hm_Gabs.comp (by fun_prop)).mul (ENNReal.measurable_ofReal.comp
      ((((measurable_const.sub measurable_const).pow_const lam).mul
        ((measurable_const.add measurable_const).pow_const (σ - 1))).mul
        ((measurable_const.sub (measurable_id.pow_const 2)).pow_const (σ - 1 / 2))))
  have hm_out (u : ℝ) : Measurable fun z₁ : ℝ ↦ ∫⁻ z₂ in Set.Ioo (-1 : ℝ) 1,
      ENNReal.ofReal |H ((1 - z₁) / 2 * u + (1 + z₁) / 2 * z₂)| *
        ENNReal.ofReal ((1 - z₁) ^ lam * (1 + z₁) ^ (σ - 1) * (1 - z₂ ^ 2) ^ (σ - 1 / 2)) :=
    ((hm_Gabs.comp (by fun_prop : Measurable fun q : ℝ × ℝ ↦
      (1 - q.1) / 2 * u + (1 + q.1) / 2 * q.2)).mul (ENNReal.measurable_ofReal.comp
      ((((measurable_const.sub measurable_fst).pow_const lam).mul
        ((measurable_const.add measurable_fst).pow_const (σ - 1))).mul
        ((measurable_const.sub (measurable_snd.pow_const 2)).pow_const
          (σ - 1 / 2))))).lintegral_prod_right'
  have hpt_u : ∀ u ∈ Set.Ioo (-1 : ℝ) 1,
      ENNReal.ofReal |hs_u u| * ENNReal.ofReal ((1 - u ^ 2) ^ (lam - 1 / 2)) ≤
        ENNReal.ofReal Cβ * ∫⁻ z₁ in Set.Ioo (-1 : ℝ) 1, ∫⁻ z₂ in Set.Ioo (-1 : ℝ) 1,
          ENNReal.ofReal |H ((1 - z₁) / 2 * u + (1 + z₁) / 2 * z₂)| *
            ENNReal.ofReal ((1 - z₁) ^ lam * (1 + z₁) ^ (σ - 1) *
              (1 - z₂ ^ 2) ^ (σ - 1 / 2) * (1 - u ^ 2) ^ (lam - 1 / 2)) := fun u _ ↦ by
    have hI_le : ‖∫ z₁ in (-1 : ℝ)..1, ∫ z₂ in (-1 : ℝ)..1,
          H ((1 - z₁) / 2 * u + (1 + z₁) / 2 * z₂) *
            (1 - z₁) ^ lam * (1 + z₁) ^ (β - 1 / 2) * (1 - z₂ ^ 2) ^ β‖ₑ ≤
        ∫⁻ z₁ in Set.Ioo (-1 : ℝ) 1, ∫⁻ z₂ in Set.Ioo (-1 : ℝ) 1,
          ENNReal.ofReal |H ((1 - z₁) / 2 * u + (1 + z₁) / 2 * z₂)| *
            ENNReal.ofReal ((1 - z₁) ^ lam * (1 + z₁) ^ (σ - 1) *
              (1 - z₂ ^ 2) ^ (σ - 1 / 2)) := by
      simp_rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
        ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      refine (eNorm_integral_le_lintegral_eNorm _).trans
        (lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioo).mono fun z₁ hz₁ ↦ ?_))
      refine (eNorm_integral_le_lintegral_eNorm _).trans
        (lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioo).mono fun z₂ hz₂ ↦ ?_))
      have hw_nn : 0 ≤ (1 - z₁) ^ lam * (1 + z₁) ^ (σ - 1) * (1 - z₂ ^ 2) ^ (σ - 1 / 2) :=
        mul_nonneg (mul_nonneg (Real.rpow_nonneg (by linarith [hz₁.2]) _)
          (Real.rpow_nonneg (by linarith [hz₁.1]) _))
          (Real.rpow_nonneg (by nlinarith [hz₂.1, hz₂.2]) _)
      rw [Real.eNorm_eq_ofReal_abs, show H ((1 - z₁) / 2 * u + (1 + z₁) / 2 * z₂) *
          (1 - z₁) ^ lam * (1 + z₁) ^ (β - 1 / 2) * (1 - z₂ ^ 2) ^ β =
          H ((1 - z₁) / 2 * u + (1 + z₁) / 2 * z₂) *
            ((1 - z₁) ^ lam * (1 + z₁) ^ (σ - 1) * (1 - z₂ ^ 2) ^ (σ - 1 / 2)) from by
          rw [show σ - 1 = β - 1 / 2 by dsimp only [σ]; ring,
            show σ - 1 / 2 = β by dsimp only [σ]; ring]; ring,
        abs_mul, abs_of_nonneg hw_nn, ENNReal.ofReal_mul (abs_nonneg _)]
    rw [← Real.eNorm_eq_ofReal_abs, show hs_u u = Cβ * ∫ z₁ in (-1 : ℝ)..1, ∫ z₂ in (-1 : ℝ)..1,
        H ((1 - z₁) / 2 * u + (1 + z₁) / 2 * z₂) *
          (1 - z₁) ^ lam * (1 + z₁) ^ (β - 1 / 2) * (1 - z₂ ^ 2) ^ β from rfl,
      eNorm_mul, Real.eNorm_eq_ofReal_abs, abs_of_pos hCβ_pos, mul_assoc]
    refine mul_le_mul' le_rfl ((mul_le_mul' hI_le le_rfl).trans_eq ?_)
    rw [← lintegral_mul_const _ (hm_out u)]
    refine setLIntegral_congr_fun measurableSet_Ioo fun z₁ hz₁ ↦ ?_
    rw [← lintegral_mul_const _ (hm_in u z₁)]
    refine setLIntegral_congr_fun measurableSet_Ioo fun z₂ hz₂ ↦ ?_
    have hw_nn : 0 ≤ (1 - z₁) ^ lam * (1 + z₁) ^ (σ - 1) * (1 - z₂ ^ 2) ^ (σ - 1 / 2) :=
      mul_nonneg (mul_nonneg (Real.rpow_nonneg (by linarith [hz₁.2]) _)
        (Real.rpow_nonneg (by linarith [hz₁.1]) _))
        (Real.rpow_nonneg (by nlinarith [hz₂.1, hz₂.2]) _)
    rw [mul_assoc, ← ENNReal.ofReal_mul hw_nn]
  have hm_trip : Measurable fun u : ℝ ↦ ∫⁻ z₁ in Set.Ioo (-1 : ℝ) 1,
      ∫⁻ z₂ in Set.Ioo (-1 : ℝ) 1,
        ENNReal.ofReal |H ((1 - z₁) / 2 * u + (1 + z₁) / 2 * z₂)| *
          ENNReal.ofReal ((1 - z₁) ^ lam * (1 + z₁) ^ (σ - 1) *
            (1 - z₂ ^ 2) ^ (σ - 1 / 2) * (1 - u ^ 2) ^ (lam - 1 / 2)) := by
    have hm_all : Measurable fun q : (ℝ × ℝ) × ℝ ↦
        ENNReal.ofReal |H ((1 - q.1.2) / 2 * q.1.1 + (1 + q.1.2) / 2 * q.2)| *
          ENNReal.ofReal ((1 - q.1.2) ^ lam * (1 + q.1.2) ^ (σ - 1) *
            (1 - q.2 ^ 2) ^ (σ - 1 / 2) * (1 - q.1.1 ^ 2) ^ (lam - 1 / 2)) :=
      (hm_Gabs.comp (by fun_prop : Measurable fun q : (ℝ × ℝ) × ℝ ↦
        (1 - q.1.2) / 2 * q.1.1 + (1 + q.1.2) / 2 * q.2)).mul (ENNReal.measurable_ofReal.comp
        (((((measurable_const.sub (measurable_snd.comp measurable_fst)).pow_const lam).mul
          ((measurable_const.add (measurable_snd.comp measurable_fst)).pow_const (σ - 1))).mul
          ((measurable_const.sub (measurable_snd.pow_const 2)).pow_const (σ - 1 / 2))).mul
          ((measurable_const.sub ((measurable_fst.comp measurable_fst).pow_const 2)).pow_const
            (lam - 1 / 2))))
    exact (hm_all.lintegral_prod_right' (ν := volume.restrict (Set.Ioo (-1 : ℝ) 1)))
      |>.lintegral_prod_right' (ν := volume.restrict (Set.Ioo (-1 : ℝ) 1))
  have hu_lint : (∫⁻ u in Set.Ioo (-1 : ℝ) 1,
        ENNReal.ofReal |hs_u u| * ENNReal.ofReal ((1 - u ^ 2) ^ (lam - 1 / 2))) ≤
      ENNReal.ofReal (Cβ * tripleIntegralBoundConst lam σ) *
        ∫⁻ y in Set.Ioo (-1 : ℝ) 1, ENNReal.ofReal (|H y| * (1 - y ^ 2) ^ (b - 1 / 2)) := by
    calc ∫⁻ u in Set.Ioo (-1 : ℝ) 1,
          ENNReal.ofReal |hs_u u| * ENNReal.ofReal ((1 - u ^ 2) ^ (lam - 1 / 2))
        ≤ ∫⁻ u in Set.Ioo (-1 : ℝ) 1, ENNReal.ofReal Cβ * ∫⁻ z₁ in Set.Ioo (-1 : ℝ) 1,
            ∫⁻ z₂ in Set.Ioo (-1 : ℝ) 1,
              ENNReal.ofReal |H ((1 - z₁) / 2 * u + (1 + z₁) / 2 * z₂)| *
                ENNReal.ofReal ((1 - z₁) ^ lam * (1 + z₁) ^ (σ - 1) *
                  (1 - z₂ ^ 2) ^ (σ - 1 / 2) * (1 - u ^ 2) ^ (lam - 1 / 2)) :=
          lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioo).mono hpt_u)
      _ = ENNReal.ofReal Cβ * ∫⁻ u in Set.Ioo (-1 : ℝ) 1, ∫⁻ z₁ in Set.Ioo (-1 : ℝ) 1,
            ∫⁻ z₂ in Set.Ioo (-1 : ℝ) 1,
              ENNReal.ofReal |H ((1 - z₁) / 2 * u + (1 + z₁) / 2 * z₂)| *
                ENNReal.ofReal ((1 - z₁) ^ lam * (1 + z₁) ^ (σ - 1) *
                  (1 - z₂ ^ 2) ^ (σ - 1 / 2) * (1 - u ^ 2) ^ (lam - 1 / 2)) :=
          lintegral_const_mul _ hm_trip
      _ ≤ ENNReal.ofReal Cβ * (ENNReal.ofReal (tripleIntegralBoundConst lam σ) *
            ∫⁻ y in Set.Ioo (-1 : ℝ) 1,
              ENNReal.ofReal |H y| * ENNReal.ofReal ((1 - y ^ 2) ^ (lam + σ - 1 / 2))) :=
          mul_le_mul' le_rfl (lintegral_triple_convex_comb_le hlam hσ hm_Gabs)
      _ = ENNReal.ofReal (Cβ * tripleIntegralBoundConst lam σ) *
            ∫⁻ y in Set.Ioo (-1 : ℝ) 1, ENNReal.ofReal (|H y| * (1 - y ^ 2) ^ (b - 1 / 2)) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul hCβ_pos.le]; congr 1
          refine setLIntegral_congr_fun measurableSet_Ioo fun y _ ↦ ?_
          rw [← ENNReal.ofReal_mul (abs_nonneg _),
            show lam + σ - 1 / 2 = b - 1 / 2 by dsimp only [lam, σ, b]; ring]
  rw [hsph_eq]
  exact (mul_le_mul' le_rfl hu_lint).trans_eq (by
    rw [← mul_assoc, ← ENNReal.ofReal_mul (sphereZonalNormConst_pos hd).le]; congr 2
    dsimp only [Cβ, lam, σ]; ring)

/-- Uniform $L^1$ boundedness of `surfaceTransOp d hd β γ` for all `2 ≤ d`, `-1 / 2 ≤ β`, and
`-1 < γ`, requiring only `Integrable (g (Real.sqrt p.1.2, p.1.2))` (Proposition 3.6, `(3.15)`). -/
theorem surfaceTransOp_l1_bdd {d : ℕ} (hd : 2 ≤ d) {β γ : ℝ} (hβ : -1 / 2 ≤ β) (hγ : -1 < γ) :
    ∃ C > (0 : ℝ), ∀ (p : paraboloidSurface d) (g : (ℝ × ℝ) → (ℝ × ℝ) → ℝ),
      Integrable (g (Real.sqrt p.1.2, p.1.2))
        (ParabolicBiangle.parabolicMeasure γ (β + ((d : ℝ) - 1) / 2)) →
      Integrable (fun q ↦ surfaceTransOp d hd β γ g p q) (paraboloidSurfaceMeasure d β γ) ∧
        ∫ q, |surfaceTransOp d hd β γ g p q| ∂(paraboloidSurfaceMeasure d β γ) ≤
          C * ∫ z, |g (Real.sqrt p.1.2, p.1.2) z|
            ∂(ParabolicBiangle.parabolicMeasure γ (β + ((d : ℝ) - 1) / 2)) := by
  rcases eq_or_lt_of_le hβ with rfl | hβ_gt
  · refine ⟨1, one_pos, fun p g hg ↦ ?_⟩
    rw [show (-1 / 2 : ℝ) + ((d : ℝ) - 1) / 2 = ((d : ℝ) - 2) / 2 by ring] at hg ⊢
    obtain ⟨h1, h2⟩ := integral_abs_surfaceTransOp_neg_half_eq hd hγ p g hg
    exact ⟨h1, by rw [one_mul]; exact h2.le⟩
  · have hd_cast : (2 : ℝ) ≤ d := by exact_mod_cast hd
    let lam : ℝ := ((d : ℝ) - 2) / 2; let σ : ℝ := β + 1 / 2; let b : ℝ := β + ((d : ℝ) - 1) / 2
    have hlam : 0 ≤ lam := by dsimp only [lam]; linarith
    have hσ : 0 < σ := by dsimp only [σ]; linarith
    have hb : -1 / 2 < b := by dsimp only [b]; linarith
    let Cβ : ℝ := Polynomial.jacobiWeightNormConst lam (β - 1 / 2) *
      Polynomial.gegenbauerWeightConst (β + 1 / 2)
    have hCβ_pos : 0 < Cβ := mul_pos
      (Polynomial.jacobiWeightNormConst_pos (by linarith) (by linarith))
      (Polynomial.gegenbauerWeightConst_pos (by linarith))
    let C : ℝ := sphereZonalNormConst d * Cβ * tripleIntegralBoundConst lam σ /
      Polynomial.gegenbauerWeightConst b
    have hC_pos : 0 < C := div_pos (mul_pos (mul_pos (sphereZonalNormConst_pos hd) hCβ_pos)
      (tripleIntegralBoundConst_pos hlam hσ)) (Polynomial.gegenbauerWeightConst_pos hb)
    refine ⟨C, hC_pos, fun p g hg ↦ ?_⟩
    let G : ℝ × ℝ → ℝ := g (Real.sqrt p.1.2, p.1.2)
    let G' : ℝ × ℝ → ℝ := hg.aestronglyMeasurable.mk G
    have hG'_meas : Measurable G' := hg.aestronglyMeasurable.stronglyMeasurable_mk.measurable
    have hae_G : G =ᵐ[ParabolicBiangle.parabolicMeasure γ b] G' := hg.aestronglyMeasurable.ae_eq_mk
    have hg' : Integrable G' (ParabolicBiangle.parabolicMeasure γ b) := hg.congr hae_G
    have hg'_lin := lintegral_enorm_parabolicMeasure_eq hγ hb hG'_meas
    let T' := fun q ↦ surfaceTransOp d hd β γ (fun _ ↦ G') p q
    have hT'_sm : StronglyMeasurable T' :=
      (stronglyMeasurable_uncurry_surfaceTransOp hd β γ (g := fun _ ↦ G')
        (hG'_meas.comp measurable_snd)).comp_measurable (measurable_const.prodMk measurable_id)
    have hT'_lint : ∫⁻ q, ‖T' q‖ₑ ∂(paraboloidSurfaceMeasure d β γ) ≤
        ENNReal.ofReal (C * ∫ z, |G z| ∂(ParabolicBiangle.parabolicMeasure γ b)) := by
      let ν := ((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1)).withDensity fun t ↦
        ENNReal.ofReal (Polynomial.jacobiBetaConst b γ * (t ^ b * (1 - t) ^ γ))
      let Φ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × ℝ → paraboloidSurface d :=
        fun x ↦ paraboloidSurfaceClamp d x.1 x.2
      have hΦ_meas : Measurable Φ := (continuous_paraboloidSurfaceClamp d).measurable
      have hm_prod : Measurable fun x : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × ℝ ↦
          ‖T' (Φ x)‖ₑ := hT'_sm.measurable.eNorm.comp hΦ_meas
      rw [paraboloidSurfaceMeasure_def, lintegral_map hT'_sm.measurable.eNorm hΦ_meas,
        lintegral_prod_symm (fun x ↦ ‖T' (Φ x)‖ₑ) hm_prod.aemeasurable]
      change (∫⁻ y : ℝ, ∫⁻ x : sphere (0 : EuclideanSpace ℝ (Fin d)) 1, ‖T' (Φ (x, y))‖ₑ
          ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) ∂ν) ≤ _
      rw [lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hm_prod.lintegral_prod_left']
      have hconst_nn : 0 ≤ Polynomial.jacobiBetaConst b γ :=
        (Polynomial.jacobiBetaConst_pos (by linarith) hγ).le
      have hm_rhs_s : Measurable fun s : ℝ ↦ ENNReal.ofReal (s ^ b * (1 - s) ^ γ) *
          ∫⁻ y in Set.Ioo (-1 : ℝ) 1,
            ENNReal.ofReal (|G' (Real.sqrt s * y, s)| * (1 - y ^ 2) ^ (b - 1 / 2)) :=
        (ENNReal.measurable_ofReal.comp (by fun_prop)).mul
          (measurable_lintegral_parabolicSlice b hG'_meas)
      have hsplit_s : (∫⁻ s in Set.Ioo (0 : ℝ) 1,
          ENNReal.ofReal (Polynomial.jacobiBetaConst b γ * (s ^ b * (1 - s) ^ γ)) *
            ∫⁻ ξ, ‖T' (Φ (ξ, s))‖ₑ ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) ≤
          ENNReal.ofReal (Polynomial.jacobiBetaConst b γ *
            (sphereZonalNormConst d * Cβ * tripleIntegralBoundConst lam σ)) *
          ∫⁻ s in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (s ^ b * (1 - s) ^ γ) *
            ∫⁻ y in Set.Ioo (-1 : ℝ) 1,
              ENNReal.ofReal (|G' (Real.sqrt s * y, s)| * (1 - y ^ 2) ^ (b - 1 / 2)) :=
        calc _ ≤ ∫⁻ s in Set.Ioo (0 : ℝ) 1,
              ENNReal.ofReal (Polynomial.jacobiBetaConst b γ *
                (sphereZonalNormConst d * Cβ * tripleIntegralBoundConst lam σ)) *
                (ENNReal.ofReal (s ^ b * (1 - s) ^ γ) * ∫⁻ y in Set.Ioo (-1 : ℝ) 1,
                  ENNReal.ofReal (|G' (Real.sqrt s * y, s)| * (1 - y ^ 2) ^ (b - 1 / 2))) := by
              refine lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ ?_)
              rw [ENNReal.ofReal_mul hconst_nn, ENNReal.ofReal_mul hconst_nn, mul_assoc, mul_assoc]
              refine mul_le_mul' le_rfl ?_
              rw [mul_left_comm]
              exact mul_le_mul' le_rfl (lintegral_surfaceTransOp_slice_le hd hβ_gt hs p hG'_meas)
          _ = _ := lintegral_const_mul _ hm_rhs_s
      refine hsplit_s.trans_eq ?_
      have hrhs_eq : ∫ z, |G z| ∂(ParabolicBiangle.parabolicMeasure γ b) =
          ∫ z, |G' z| ∂(ParabolicBiangle.parabolicMeasure γ b) :=
        integral_congr_ae (hae_G.mono fun _ hz ↦ by dsimp only; rw [hz])
      have hg'_abs_lint : ∫⁻ z, ‖G' z‖ₑ ∂(ParabolicBiangle.parabolicMeasure γ b) =
          ENNReal.ofReal (∫ z, |G' z| ∂(ParabolicBiangle.parabolicMeasure γ b)) := by
        rw [← ofReal_integral_norm_eq_lintegral_eNorm hg']; simp [Real.norm_eq_abs]
      rw [hrhs_eq, ENNReal.ofReal_mul hC_pos.le, ← hg'_abs_lint, hg'_lin,
        ← mul_assoc (ENNReal.ofReal C), ← ENNReal.ofReal_mul hC_pos.le,
        ParabolicBiangle.parabolicNormConst_def]
      congr 2
      have hjb_ne := (Polynomial.jacobiBetaConst_pos (α := b) (by linarith) hγ).ne'
      have hgw_ne := (Polynomial.gegenbauerWeightConst_pos hb).ne'
      dsimp only [C]; field_simp [hjb_ne, hgw_ne]
    have hT'_int : Integrable T' (paraboloidSurfaceMeasure d β γ) :=
      ⟨hT'_sm.aestronglyMeasurable, lt_of_le_of_lt hT'_lint ENNReal.ofReal_lt_top⟩
    have hae_T := ae_surfaceTransOp_eq_mk_of_integrable hd hβ_gt hγ p g hg
    refine ⟨hT'_int.congr hae_T.symm, ?_⟩
    have hT_eq_T' : ∫ q, |surfaceTransOp d hd β γ g p q| ∂(paraboloidSurfaceMeasure d β γ) =
        ∫ q, |T' q| ∂(paraboloidSurfaceMeasure d β γ) :=
      integral_congr_ae (hae_T.mono fun _ hq ↦ by dsimp only at hq ⊢; rw [hq])
    have hT'_ofReal : ENNReal.ofReal (∫ q, |T' q| ∂(paraboloidSurfaceMeasure d β γ)) =
        ∫⁻ q, ‖T' q‖ₑ ∂(paraboloidSurfaceMeasure d β γ) := by
      rw [← ofReal_integral_norm_eq_lintegral_eNorm hT'_int]; simp [Real.norm_eq_abs]
    rw [hT_eq_T', ← ENNReal.ofReal_le_ofReal_iff
      (mul_nonneg hC_pos.le (integral_nonneg fun _ ↦ abs_nonneg _)), hT'_ofReal]
    exact hT'_lint

/-- Raw-weight `(3.15)` form of Proposition 3.6 on `paraboloidSurfaceRawMeasure d`. -/
theorem surfaceTransOp_raw_l1_bdd {d : ℕ} (hd : 2 ≤ d) {β γ : ℝ} (hβ : -1 / 2 ≤ β)
    (hγ : -1 < γ) :
    ∃ C > (0 : ℝ), ∀ (p : paraboloidSurface d) (g : (ℝ × ℝ) → (ℝ × ℝ) → ℝ),
      IntegrableOn (fun z ↦ g (Real.sqrt p.1.2, p.1.2) z *
          ParabolicBiangle.parabolicWeight γ (β + ((d : ℝ) - 1) / 2) z)
        ParabolicBiangle.parabolicBiangle volume →
      ∫ q, |surfaceTransOp d hd β γ g p q| * paraboloidSurfaceWeight β γ q.1.2
          ∂(paraboloidSurfaceRawMeasure d) ≤
        C * ∫ z in ParabolicBiangle.parabolicBiangle,
          |g (Real.sqrt p.1.2, p.1.2) z| *
            ParabolicBiangle.parabolicWeight γ (β + ((d : ℝ) - 1) / 2) z := by
  have hd_cast : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hβ_surf : -(((d : ℝ) + 1) / 2) < β := by linarith
  let b : ℝ := β + ((d : ℝ) - 1) / 2
  have hb : -1 / 2 < b := by dsimp only [b]; linarith
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := surfaceTransOp_l1_bdd hd hβ hγ
  have hsn_pos := paraboloidSurfaceNormConst_pos (by omega : 1 ≤ d) hβ_surf hγ
  have hpn_pos := ParabolicBiangle.parabolicNormConst_pos hγ hb
  refine ⟨C₀ * (ParabolicBiangle.parabolicNormConst γ b / paraboloidSurfaceNormConst d β γ),
    by positivity, fun p g hg_on ↦ ?_⟩
  have hg_meas_eq : Integrable (g (Real.sqrt p.1.2, p.1.2))
      (ParabolicBiangle.parabolicMeasure γ b) := by
    rw [ParabolicBiangle.parabolicMeasure_def,
      TauCeti.Probability.integrable_withDensity_ofReal_iff
        ((ParabolicBiangle.measurable_parabolicWeight γ b).const_mul _).aemeasurable
        ((ae_restrict_mem ParabolicBiangle.measurableSet_parabolicBiangle).mono fun z hz ↦
          mul_nonneg hpn_pos.le (ParabolicBiangle.parabolicWeight_nonneg γ b hz))]
    exact IntegrableOn.congr_fun (hg_on.const_mul _) (fun z _ ↦ by simp [smul_eq_mul]; ring)
      ParabolicBiangle.measurableSet_parabolicBiangle
  have hbound := (hC₀ p g hg_meas_eq).2
  rw [integral_paraboloidSurfaceMeasure_eq_rawMeasure (by omega) hβ_surf hγ,
    ParabolicBiangle.integral_parabolicMeasure_eq hγ hb, ← le_div_iff₀' hsn_pos] at hbound
  exact hbound.trans_eq (by ring)

/-! ## 2. Pseudo-Convolution Bounds (Proposition 3.8) and Asymmetric Counterexample -/

/-- Unconditional $L^1$ boundedness of `surfacePseudoConv` for all jointly measurable,
slice-integrable kernels `g` (`Proposition 3.8`, `p = 1`). -/
theorem surfacePseudoConv_l1_le {d : ℕ} (hd : 2 ≤ d) {β γ : ℝ} (hβ : -1 / 2 ≤ β)
    (hγ : -1 < γ) :
    ∃ C > (0 : ℝ), ∀ (f : paraboloidSurface d → ℝ),
      Integrable f (paraboloidSurfaceMeasure d β γ) →
      ∀ (g : (ℝ × ℝ) → (ℝ × ℝ) → ℝ), Measurable (Function.uncurry g) →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, Integrable (g (Real.sqrt t, t))
        (ParabolicBiangle.parabolicMeasure γ (β + ((d : ℝ) - 1) / 2))) →
      ∀ (M : ℝ), (∀ t ∈ Set.Icc (0 : ℝ) 1, ∫ z, |g (Real.sqrt t, t) z|
        ∂(ParabolicBiangle.parabolicMeasure γ (β + ((d : ℝ) - 1) / 2)) ≤ M) →
      Integrable (surfacePseudoConv d hd β γ f g) (paraboloidSurfaceMeasure d β γ) ∧
        ∫ p, |surfacePseudoConv d hd β γ f g p| ∂(paraboloidSurfaceMeasure d β γ) ≤
          C * M * ∫ q, |f q| ∂(paraboloidSurfaceMeasure d β γ) := by
  have hd_cast : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have := isProbabilityMeasure_paraboloidSurfaceMeasure hd
    (by linarith : -(((d : ℝ) + 1) / 2) < β) hγ
  obtain ⟨C, hC_pos, hC⟩ := surfaceTransOp_l1_bdd hd hβ hγ
  refine ⟨C, hC_pos, fun f hf g hg_meas hg_int M hM ↦ ?_⟩
  let μ := paraboloidSurfaceMeasure d β γ
  have hK_sm := stronglyMeasurable_uncurry_surfaceTransOp hd β γ hg_meas
  have hF_sm : AEStronglyMeasurable (fun qp : paraboloidSurface d × paraboloidSurface d ↦
      f qp.1 * surfaceTransOp d hd β γ g qp.1 qp.2) (μ.prod μ) :=
    (hf.aestronglyMeasurable.comp_quasiMeasurePreserving
      Measure.quasiMeasurePreserving_fst).mul hK_sm.aestronglyMeasurable
  have hslice_le : ∀ q : paraboloidSurface d,
      ∫ p, |surfaceTransOp d hd β γ g q p| ∂μ ≤ C * M := fun q ↦
    (hC q g (hg_int q.1.2 (paraboloidSurface_snd_mem_Icc d q))).2.trans
      (mul_le_mul_of_nonneg_left (hM q.1.2 (paraboloidSurface_snd_mem_Icc d q)) hC_pos.le)
  have hF_fin : ∫⁻ qp : paraboloidSurface d × paraboloidSurface d,
      ‖f qp.1 * surfaceTransOp d hd β γ g qp.1 qp.2‖ₑ ∂(μ.prod μ) < ⊤ := by
    have hprod_en : AEMeasurable (fun qp : paraboloidSurface d × paraboloidSurface d ↦
        ‖f qp.1‖ₑ * ‖surfaceTransOp d hd β γ g qp.1 qp.2‖ₑ) (μ.prod μ) :=
      (hf.aestronglyMeasurable.comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_fst).eNorm.mul hK_sm.measurable.eNorm.aemeasurable
    simp_rw [eNorm_mul]; rw [lintegral_prod _ hprod_en]
    calc ∫⁻ q, ∫⁻ p, ‖f q‖ₑ * ‖surfaceTransOp d hd β γ g q p‖ₑ ∂μ ∂μ
        = ∫⁻ q, ‖f q‖ₑ * ∫⁻ p, ‖surfaceTransOp d hd β γ g q p‖ₑ ∂μ ∂μ :=
          lintegral_congr fun q ↦
            lintegral_const_mul _ (hK_sm.measurable.comp measurable_prodMk_left).eNorm
      _ ≤ ∫⁻ q, ‖f q‖ₑ * ENNReal.ofReal (C * M) ∂μ := lintegral_mono fun q ↦ by
          have hqi := (hC q g (hg_int q.1.2 (paraboloidSurface_snd_mem_Icc d q))).1
          have hle : ∫⁻ p, ‖surfaceTransOp d hd β γ g q p‖ₑ ∂μ ≤ ENNReal.ofReal (C * M) := by
            rw [← ofReal_integral_norm_eq_lintegral_eNorm hqi]
            simpa only [Real.norm_eq_abs] using ENNReal.ofReal_le_ofReal (hslice_le q)
          gcongr
      _ = (∫⁻ q, ‖f q‖ₑ ∂μ) * ENNReal.ofReal (C * M) :=
          lintegral_mul_const'' _ hf.aestronglyMeasurable.eNorm
      _ < ⊤ := ENNReal.mul_lt_top hf.2 ENNReal.ofReal_lt_top
  have hF_int : Integrable (fun qp : paraboloidSurface d × paraboloidSurface d ↦
      f qp.1 * surfaceTransOp d hd β γ g qp.1 qp.2) (μ.prod μ) := ⟨hF_sm, hF_fin⟩
  have hconv_int : Integrable (surfacePseudoConv d hd β γ f g) μ := by
    rw [show surfacePseudoConv d hd β γ f g = fun p ↦ ∫ q, f q * surfaceTransOp d hd β γ g q p ∂μ
      from funext (surfacePseudoConv_def d hd β γ f g)]
    exact hF_int.integral_prod_right
  refine ⟨hconv_int, ?_⟩
  calc ∫ p, |surfacePseudoConv d hd β γ f g p| ∂μ
      ≤ ∫ p, ∫ q, |f q * surfaceTransOp d hd β γ g q p| ∂μ ∂μ :=
        integral_mono hconv_int.abs hF_int.abs.integral_prod_right fun p ↦ by
          rw [surfacePseudoConv_def]; exact abs_integral_le_integral_abs
    _ = ∫ q, ∫ p, |f q * surfaceTransOp d hd β γ g q p| ∂μ ∂μ :=
        (integral_prod_symm _ hF_int.abs).symm.trans (integral_prod _ hF_int.abs)
    _ ≤ ∫ q, |f q| * (C * M) ∂μ := by
        refine integral_mono hF_int.abs.integral_prod_left (hf.abs.mul_const (C * M)) fun q ↦ ?_
        simp_rw [abs_mul, integral_const_mul]
        exact mul_le_mul_of_nonneg_left (hslice_le q) (abs_nonneg _)
    _ = C * M * ∫ q, |f q| ∂μ := by rw [integral_mul_const, mul_comm]

/-- Repaired $L^p$ (`1 ≤ p ≤ ∞`) boundedness of `surfacePseudoConv` under kernel symmetry
(`Proposition 3.8`). -/
theorem surfacePseudoConv_eLpNorm_le_of_symm {d : ℕ} (hd : 2 ≤ d) {β γ : ℝ} (hβ : -1 / 2 ≤ β)
    (hγ : -1 < γ) :
    ∃ C > (0 : ℝ), ∀ {p : ℝ≥0∞}, 1 ≤ p → ∀ (f : paraboloidSurface d → ℝ),
      MemLp f p (paraboloidSurfaceMeasure d β γ) →
      ∀ (g : (ℝ × ℝ) → (ℝ × ℝ) → ℝ), Measurable (Function.uncurry g) →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, Integrable (g (Real.sqrt t, t))
        (ParabolicBiangle.parabolicMeasure γ (β + ((d : ℝ) - 1) / 2))) →
      (∀ x y, surfaceTransOp d hd β γ g x y = surfaceTransOp d hd β γ g y x) →
      ∀ (M : ℝ), (∀ t ∈ Set.Icc (0 : ℝ) 1, ∫ z, |g (Real.sqrt t, t) z|
        ∂(ParabolicBiangle.parabolicMeasure γ (β + ((d : ℝ) - 1) / 2)) ≤ M) →
      MemLp (surfacePseudoConv d hd β γ f g) p (paraboloidSurfaceMeasure d β γ) ∧
        eLpNorm (surfacePseudoConv d hd β γ f g) p (paraboloidSurfaceMeasure d β γ) ≤
          ENNReal.ofReal (C * M) * eLpNorm f p (paraboloidSurfaceMeasure d β γ) := by
  have hd_cast : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have := isProbabilityMeasure_paraboloidSurfaceMeasure hd
    (by linarith : -(((d : ℝ) + 1) / 2) < β) hγ
  obtain ⟨_, _, hL1⟩ := surfacePseudoConv_l1_le hd hβ hγ
  obtain ⟨C, hC_pos, hC⟩ := surfaceTransOp_l1_bdd hd hβ hγ
  refine ⟨C, hC_pos, fun {p} hp f hf g hg_meas hg_int hsymm M hM ↦ ?_⟩
  let μ := paraboloidSurfaceMeasure d β γ
  have hconv_sm : AEStronglyMeasurable (surfacePseudoConv d hd β γ f g) μ :=
    (hL1 f (hf.integrable hp) g hg_meas hg_int M hM).1.aestronglyMeasurable
  have hk_meas : Measurable (Function.uncurry fun q r : paraboloidSurface d ↦
      ‖surfaceTransOp d hd β γ g r q‖ₑ) :=
    (stronglyMeasurable_uncurry_surfaceTransOp hd β γ
      hg_meas).measurable.eNorm.comp measurable_swap
  have hslice : ∀ x : paraboloidSurface d,
      ∫⁻ y, ‖surfaceTransOp d hd β γ g y x‖ₑ ∂μ ≤ ENNReal.ofReal (C * M) := fun x ↦ by
    have hxi := hC x g (hg_int x.1.2 (paraboloidSurface_snd_mem_Icc d x))
    simp_rw [hsymm _ x]; rw [← ofReal_integral_norm_eq_lintegral_eNorm hxi.1]
    simpa only [Real.norm_eq_abs] using ENNReal.ofReal_le_ofReal (hxi.2.trans
      (mul_le_mul_of_nonneg_left (hM x.1.2 (paraboloidSurface_snd_mem_Icc d x)) hC_pos.le))
  have hcol : ∀ y : paraboloidSurface d,
      ∫⁻ x, ‖surfaceTransOp d hd β γ g y x‖ₑ ∂μ ≤ ENNReal.ofReal (C * M) := fun y ↦ by
    simpa only [hsymm y] using hslice y
  have hpt : ∀ x, ‖surfacePseudoConv d hd β γ f g x‖ₑ ≤
      ∫⁻ y, ‖surfaceTransOp d hd β γ g y x‖ₑ * ‖f y‖ₑ ∂μ := fun x ↦ by
    rw [surfacePseudoConv_def]; dsimp only [μ]
    refine (eNorm_integral_le_lintegral_eNorm _).trans_eq ?_; simp_rw [eNorm_mul, mul_comm]
  have hschur := TauCeti.eLpNorm_lintegral_mul_le (μ := μ) (ν := μ) hk_meas.aemeasurable
    hf.aestronglyMeasurable.eNorm hp (Filter.Eventually.of_forall hslice)
    (Filter.Eventually.of_forall hcol)
  have h0 : 0 ≤ 1 - p.toReal⁻¹ := by
    rcases eq_or_ne p ⊤ with rfl | hpt
    · simp
    · exact sub_nonneg.mpr (inv_le_one_of_one_le₀ (by simpa using ENNReal.toReal_mono hpt hp))
  have hle : eLpNorm (surfacePseudoConv d hd β γ f g) p μ ≤
      ENNReal.ofReal (C * M) * eLpNorm f p μ := by
    refine (eLpNorm_mono_eNorm hconv_sm hpt).trans (hschur.trans_eq ?_)
    rw [← ENNReal.rpow_add_of_nonneg _ _ h0 (by positivity), sub_add_cancel, ENNReal.rpow_one,
      eLpNorm_eNorm f hf.aestronglyMeasurable]
  exact ⟨hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.eLpNorm_lt_top), hle⟩

/-- Repaired uniform (`C(paraboloidSurface d, ℝ)`) boundedness of `surfacePseudoConv` under kernel
symmetry (`Proposition 3.8`, `p = ∞`). -/
theorem surfacePseudoConv_uniform_le_of_symm {d : ℕ} (hd : 2 ≤ d) {β γ : ℝ} (hβ : -1 / 2 ≤ β)
    (hγ : -1 < γ) :
    ∃ C > (0 : ℝ), ∀ (f : C(paraboloidSurface d, ℝ)) (g : (ℝ × ℝ) → (ℝ × ℝ) → ℝ),
      (∀ t ∈ Set.Icc (0 : ℝ) 1, Integrable (g (Real.sqrt t, t))
        (ParabolicBiangle.parabolicMeasure γ (β + ((d : ℝ) - 1) / 2))) →
      (∀ x y, surfaceTransOp d hd β γ g x y = surfaceTransOp d hd β γ g y x) →
      ∀ (M : ℝ), (∀ t ∈ Set.Icc (0 : ℝ) 1, ∫ z, |g (Real.sqrt t, t) z|
        ∂(ParabolicBiangle.parabolicMeasure γ (β + ((d : ℝ) - 1) / 2)) ≤ M) →
      ∀ p : paraboloidSurface d, |surfacePseudoConv d hd β γ f g p| ≤ C * M * ‖f‖ := by
  obtain ⟨C, hC_pos, hC⟩ := surfaceTransOp_l1_bdd hd hβ hγ
  refine ⟨C, hC_pos, fun f g hg_int hsymm M hM p ↦ ?_⟩
  let μ := paraboloidSurfaceMeasure d β γ
  obtain ⟨hKp_int, hKp_le⟩ := hC p g (hg_int p.1.2 (paraboloidSurface_snd_mem_Icc d p))
  have hfK_int : Integrable (fun q ↦ f q * surfaceTransOp d hd β γ g q p) μ :=
    (hKp_int.bdd_mul f.continuous.aestronglyMeasurable
      (Filter.Eventually.of_forall fun q ↦ f.norm_coe_le_norm q)).congr
      (Filter.Eventually.of_forall fun q ↦ by dsimp only; rw [hsymm q p])
  rw [surfacePseudoConv_def]
  calc |∫ q, f q * surfaceTransOp d hd β γ g q p ∂μ|
      ≤ ∫ q, |f q * surfaceTransOp d hd β γ g q p| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ q, ‖f‖ * |surfaceTransOp d hd β γ g p q| ∂μ := by
        refine integral_mono hfK_int.abs (hKp_int.abs.const_mul ‖f‖) fun q ↦ ?_
        rw [abs_mul, hsymm q p]
        exact mul_le_mul_of_nonneg_right (f.norm_coe_le_norm q) (abs_nonneg _)
    _ = ‖f‖ * ∫ q, |surfaceTransOp d hd β γ g p q| ∂μ := integral_const_mul _ _
    _ ≤ ‖f‖ * (C * M) := mul_le_mul_of_nonneg_left (hKp_le.trans
        (mul_le_mul_of_nonneg_left (hM p.1.2 (paraboloidSurface_snd_mem_Icc d p)) hC_pos.le))
        (norm_nonneg _)
    _ = C * M * ‖f‖ := by ring

/-- Explicit counterexample on `paraboloidSurface 2` at `β = -1 / 2`, `γ = 0` showing that
without kernel symmetry of `surfaceTransOp`, Proposition 3.8 fails in both `L^∞` and `L²`. -/
theorem exists_asymmetric_surfacePseudoConv_unbounded :
    let hd : 2 ≤ 2 := le_rfl
    let f : C(paraboloidSurface 2, ℝ) := 1
    let g : (ℝ × ℝ) → (ℝ × ℝ) → ℝ :=
      fun _ z ↦ if z.2 < 1 then (1 - z.2) ^ (-(3 / 4 : ℝ)) else 0
    ∃ M > (0 : ℝ), Measurable (Function.uncurry g) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        Integrable (g (Real.sqrt t, t))
          (ParabolicBiangle.parabolicMeasure 0 (-1 / 2 + ((2 : ℕ) - 1 : ℝ) / 2)) ∧
          ∫ z, |g (Real.sqrt t, t) z|
            ∂(ParabolicBiangle.parabolicMeasure 0 (-1 / 2 + ((2 : ℕ) - 1 : ℝ) / 2)) = M) ∧
      Integrable (f : paraboloidSurface 2 → ℝ) (paraboloidSurfaceMeasure 2 (-1 / 2) 0) ∧
      (∀ C : ℝ, ∃ p : paraboloidSurface 2, C < |surfacePseudoConv 2 hd (-1 / 2) 0 f g p|) ∧
      ¬ MemLp (surfacePseudoConv 2 hd (-1 / 2) 0 f g) 2 (paraboloidSurfaceMeasure 2 (-1 / 2) 0) ∧
      ¬ MemLp (surfacePseudoConv 2 hd (-1 / 2) 0 f g) ⊤
        (paraboloidSurfaceMeasure 2 (-1 / 2) 0) := by
  intro hd f g
  let G₀ : ℝ × ℝ → ℝ := fun z ↦ if z.2 < 1 then (1 - z.2) ^ (-(3 / 4 : ℝ)) else 0
  let c₁ : ℝ := ParabolicBiangle.parabolicNormConst 0 0
  let c₂ : ℝ := ParabolicBiangle.parabolicNormConst (-(3 / 4)) 0
  let M : ℝ := c₁ / c₂
  have hc₁_pos : 0 < c₁ := ParabolicBiangle.parabolicNormConst_pos (by norm_num) (by norm_num)
  have hc₂_pos : 0 < c₂ := ParabolicBiangle.parabolicNormConst_pos (by norm_num) (by norm_num)
  have hG₀_meas : Measurable G₀ := Measurable.ite (measurableSet_Iio.preimage measurable_snd)
    ((measurable_const.sub measurable_snd).pow_const _) measurable_const
  have hG₀_nn : ∀ z, 0 ≤ G₀ z := fun z ↦ by
    dsimp only [G₀]; split_ifs with h
    · exact Real.rpow_nonneg (sub_nonneg.mpr h.le) _
    · exact le_rfl
  have hG₀_wt : ∀ z ∈ ParabolicBiangle.parabolicBiangle,
      G₀ z * ParabolicBiangle.parabolicWeight 0 0 z =
        ParabolicBiangle.parabolicWeight (-(3 / 4)) 0 z := fun z hz ↦ by
    have hz' := ParabolicBiangle.mem_parabolicBiangle_iff.mp hz
    dsimp only [G₀]
    rw [ParabolicBiangle.parabolicWeight_def, ParabolicBiangle.parabolicWeight_def]
    split_ifs with h
    · rw [Real.rpow_zero, one_mul]
    · have hz1 : z.2 = 1 := le_antisymm hz'.2 (not_lt.mp h)
      rw [hz1, sub_self, Real.zero_rpow (by norm_num : (-(3 / 4 : ℝ)) ≠ 0), zero_mul, zero_mul]
  have hG₀_int : Integrable G₀ (ParabolicBiangle.parabolicMeasure 0 0) := by
    rw [ParabolicBiangle.parabolicMeasure_def,
      TauCeti.Probability.integrable_withDensity_ofReal_iff
        ((ParabolicBiangle.measurable_parabolicWeight 0 0).const_mul _).aemeasurable
        ((ae_restrict_mem ParabolicBiangle.measurableSet_parabolicBiangle).mono fun z hz ↦
          mul_nonneg hc₁_pos.le (ParabolicBiangle.parabolicWeight_nonneg 0 0 hz))]
    exact IntegrableOn.congr_fun ((ParabolicBiangle.integrableOn_parabolicWeight (a := -(3 / 4))
      (b := 0) (by norm_num) (by norm_num)).const_mul c₁) (fun z hz ↦ by
      rw [smul_eq_mul, mul_assoc, mul_comm (ParabolicBiangle.parabolicWeight 0 0 z), hG₀_wt z hz])
      ParabolicBiangle.measurableSet_parabolicBiangle
  have hG₀_abs : ∫ z, |G₀ z| ∂(ParabolicBiangle.parabolicMeasure 0 0) = M := by
    rw [ParabolicBiangle.integral_parabolicMeasure_eq (by norm_num) (by norm_num),
      setIntegral_congr_fun ParabolicBiangle.measurableSet_parabolicBiangle fun z hz ↦ by
        rw [abs_of_nonneg (hG₀_nn z), hG₀_wt z hz],
      ParabolicBiangle.integral_parabolicBiangle_parabolicWeight (by norm_num) (by norm_num)]
    simp only [M, c₁, c₂, div_eq_mul_inv]
  have := isProbabilityMeasure_paraboloidSurfaceMeasure hd
    (by norm_num : -(((2 : ℝ) + 1) / 2) < -1 / 2) (by norm_num : -1 < (0 : ℝ))
  have hconv_eq (p : paraboloidSurface 2) :
      surfacePseudoConv 2 hd (-1 / 2) 0 f g p =
        if p.1.2 < 1 then (1 - p.1.2) ^ (-(3 / 4 : ℝ)) else 0 := by
    rw [surfacePseudoConv_def]
    simp only [f, ContinuousMap.coe_one, Pi.one_apply, one_mul, surfaceTransOp_neg_half, g]
    rw [integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, one_smul]
  have hnot2 : ¬ MemLp (surfacePseudoConv 2 hd (-1 / 2) 0 f g) 2
      (paraboloidSurfaceMeasure 2 (-1 / 2) 0) := by
    intro hmem2
    have hlt : ∫⁻ q, ‖surfacePseudoConv 2 hd (-1 / 2) 0 f g q‖ₑ ^ (2 : ℝ)
        ∂(paraboloidSurfaceMeasure 2 (-1 / 2) 0) < ⊤ := by
      have htop := hmem2.eLpNorm_lt_top
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
        hmem2.aestronglyMeasurable] at htop
      simp only [ENNReal.toReal_ofNat, one_div] at htop
      by_contra hinf; rw [not_lt, top_le_iff] at hinf
      rw [hinf, ENNReal.top_rpow_of_pos (by norm_num)] at htop; exact lt_irrefl ⊤ htop
    have hconv_m : Measurable fun q : paraboloidSurface 2 ↦
        ‖surfacePseudoConv 2 hd (-1 / 2) 0 f g q‖ₑ ^ (2 : ℝ) := by
      rw [show surfacePseudoConv 2 hd (-1 / 2) 0 f g = fun q ↦
          if q.1.2 < 1 then (1 - q.1.2) ^ (-(3 / 4 : ℝ)) else 0 from funext hconv_eq]
      exact (Measurable.ite
        (measurableSet_Iio.preimage (measurable_snd.comp measurable_subtype_coe))
        ((measurable_const.sub (measurable_snd.comp measurable_subtype_coe)).pow_const _)
        measurable_const).eNorm.pow_const _
    let Φ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × ℝ → paraboloidSurface 2 :=
      fun x ↦ paraboloidSurfaceClamp 2 x.1 x.2
    have hΦ : Measurable Φ := (continuous_paraboloidSurfaceClamp 2).measurable
    let w : ℝ → ℝ≥0∞ := fun t ↦ ENNReal.ofReal
      (Polynomial.jacobiBetaConst (-1 / 2 + ((2 : ℕ) - 1 : ℝ) / 2) 0 *
        (t ^ (-1 / 2 + ((2 : ℕ) - 1 : ℝ) / 2) * (1 - t) ^ (0 : ℝ)))
    have hw_meas : Measurable w := ENNReal.measurable_ofReal.comp (by fun_prop)
    have hm_comp : Measurable fun x : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × ℝ ↦
        ‖surfacePseudoConv 2 hd (-1 / 2) 0 f g (Φ x)‖ₑ ^ (2 : ℝ) := hconv_m.comp hΦ
    rw [paraboloidSurfaceMeasure_def, lintegral_map hconv_m hΦ] at hlt
    rw [lintegral_prod_symm (fun x : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × ℝ ↦
        ‖surfacePseudoConv 2 hd (-1 / 2) 0 f g (Φ x)‖ₑ ^ (2 : ℝ))
      hm_comp.aemeasurable] at hlt
    have hlin := lintegral_withDensity_eq_lintegral_mul (volume.restrict (Set.Ioo (0 : ℝ) 1))
      hw_meas (hm_comp.lintegral_prod_left' (μ := uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))))
    change (∫⁻ y : ℝ, ∫⁻ x : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        ‖surfacePseudoConv 2 hd (-1 / 2) 0 f g (Φ (x, y))‖ₑ ^ (2 : ℝ)
          ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))
        ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)).withDensity w) < ⊤ at hlt
    rw [hlin] at hlt
    simp only [Pi.mul_apply] at hlt
    have hb_pos : 0 < Polynomial.jacobiBetaConst (-1 / 2 + ((2 : ℕ) - 1 : ℝ) / 2) 0 :=
      Polynomial.jacobiBetaConst_pos (by norm_num) (by norm_num)
    have : Nonempty (Fin 2) := ⟨0⟩
    have : Nontrivial (EuclideanSpace ℝ (Fin 2)) := inferInstance
    have hsplit : (∫⁻ s in Set.Ioo (0 : ℝ) 1,
        w s * ∫⁻ ξ, ‖surfacePseudoConv 2 hd (-1 / 2) 0 f g (Φ (ξ, s))‖ₑ ^ (2 : ℝ)
            ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))) =
        ENNReal.ofReal (Polynomial.jacobiBetaConst (-1 / 2 + ((2 : ℕ) - 1 : ℝ) / 2) 0) *
          ∫⁻ s in Set.Ioo (0 : ℝ) 1,
            ENNReal.ofReal (s ^ ((1 : ℝ) - 1) * (1 - s) ^ (-(1 / 2 : ℝ) - 1)) := by
      rw [← lintegral_const_mul _ (by fun_prop : Measurable fun s : ℝ ↦
        ENNReal.ofReal (s ^ ((1 : ℝ) - 1) * (1 - s) ^ (-(1 / 2 : ℝ) - 1)))]
      refine setLIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
      have h1s_nn : 0 ≤ (1 - s) ^ (-(3 / 4 : ℝ)) := Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _
      have hsph : ∫⁻ ξ, ‖surfacePseudoConv 2 hd (-1 / 2) 0 f g (Φ (ξ, s))‖ₑ ^ (2 : ℝ)
            ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin 2)) =
          ENNReal.ofReal ((1 - s) ^ (-(3 / 2 : ℝ))) := by
        rw [show (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
            ‖surfacePseudoConv 2 hd (-1 / 2) 0 f g (Φ (ξ, s))‖ₑ ^ (2 : ℝ)) =
            fun _ ↦ ENNReal.ofReal ((1 - s) ^ (-(3 / 2 : ℝ))) from funext fun ξ ↦ by
          have hs_icc : s ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hs
          have hΦs : (Φ (ξ, s)).1.2 = s := by
            dsimp only [Φ]
            rw [paraboloidSurfaceClamp_of_mem_Icc 2 ξ hs_icc, paraboloidSurfaceMk_snd]
          rw [hconv_eq, hΦs, ite_eq_left_iff.mpr (fun h ↦ (h hs.2).elim),
            Real.eNorm_eq_ofReal_abs, abs_of_nonneg h1s_nn,
            ENNReal.ofReal_rpow_of_nonneg h1s_nn (by norm_num : (0 : ℝ) ≤ 2),
            ← Real.rpow_mul (sub_pos.mpr hs.2).le]; congr 2; norm_num]
        rw [lintegral_const, measure_univ, mul_one]
      dsimp only [w]
      rw [hsph, show -1 / 2 + ((2 : ℕ) - 1 : ℝ) / 2 = 0 by norm_num, Real.rpow_zero,
        Real.rpow_zero, mul_one, mul_one, show (1 : ℝ) - 1 = 0 by ring, Real.rpow_zero, one_mul,
        show -(1 / 2 : ℝ) - 1 = -(3 / 2 : ℝ) by norm_num]
    rw [hsplit] at hlt
    have hsub_lt : ∫⁻ s in Set.Ioo (0 : ℝ) 1,
        ENNReal.ofReal (s ^ ((1 : ℝ) - 1) * (1 - s) ^ (-(1 / 2 : ℝ) - 1)) < ⊤ := by
      by_contra hinf; rw [not_lt, top_le_iff] at hinf
      rw [hinf, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hb_pos).ne'] at hlt
      exact lt_irrefl ⊤ hlt
    have hint_on : IntegrableOn
        (fun s : ℝ ↦ s ^ ((1 : ℝ) - 1) * (1 - s) ^ (-(1 / 2 : ℝ) - 1)) (Set.Ioo 0 1) volume :=
      ⟨(by fun_prop : Measurable fun s : ℝ ↦
        s ^ ((1 : ℝ) - 1) * (1 - s) ^ (-(1 / 2 : ℝ) - 1)).aestronglyMeasurable, by
        rw [hasFiniteIntegral_iff_ofReal ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦
          mul_nonneg (Real.rpow_nonneg hs.1.le _) (Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _))]
        exact hsub_lt⟩
    have hbad := (TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.mp hint_on).2
    norm_num at hbad
  refine ⟨M, div_pos hc₁_pos hc₂_pos, hG₀_meas.comp measurable_snd, fun t _ ↦ ?_,
    integrable_const 1, fun C ↦ ?_, hnot2, fun htop ↦ hnot2 (htop.mono_exponent le_top)⟩
  · simpa only [show -1 / 2 + ((2 : ℕ) - 1 : ℝ) / 2 = 0 by norm_num] using ⟨hG₀_int, hG₀_abs⟩
  · let K : ℝ := max C 1 + 1
    have hK1 : 1 < K := by dsimp only [K]; linarith [le_max_right C 1]
    have hK_pos : 0 < K := zero_lt_one.trans hK1
    have hK_inv : K ^ (-4 : ℝ) < 1 := by
      rw [Real.rpow_neg hK_pos.le]
      exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow hK1 (by norm_num))
    have hK_p : 0 < K ^ (-4 : ℝ) := Real.rpow_pos_of_pos hK_pos _
    let t : ℝ := 1 - K ^ (-4 : ℝ)
    have ht_icc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hK_inv.le, sub_le_self 1 hK_p.le⟩
    let ξ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
    refine ⟨paraboloidSurfaceMk 2 ξ t ht_icc, ?_⟩
    rw [hconv_eq, paraboloidSurfaceMk_snd,
      ite_eq_left_iff.mpr (fun h ↦ (h (sub_lt_self 1 hK_p)).elim),
      show 1 - t = K ^ (-4 : ℝ) by dsimp only [t]; ring, ← Real.rpow_mul hK_pos.le,
      show (-4 : ℝ) * -(3 / 4 : ℝ) = 3 by norm_num, abs_of_nonneg (Real.rpow_nonneg hK_pos.le _)]
    exact (by dsimp only [K]; linarith [le_max_left C 1] : C < K).trans_le
      (by simpa using Real.rpow_le_rpow_of_exponent_le hK1.le (by norm_num : (1 : ℝ) ≤ 3))

end Papers.arxiv_2108_00247
