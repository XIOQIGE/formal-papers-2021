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

public import Papers.arxiv_2111_12327.Conv1DBound
public import Papers.arxiv_2111_12327.RieszEnergyBound
public import Papers.arxiv_2111_12327.SalemMultiplierDecay
public import Papers.arxiv_2111_12327.PlanarRadialSlice

import PaperLib.MeasureTheory.Geometric.FrostmanLemma
import PaperLib.MeasureTheory.RadialProjection.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Geometry.Euclidean.Volume.Measure
import TauCeti.Geometry.Euclidean.Volume.Sphere

/-!
# Planar Radial Projections of Salem Sets (Theorem 1.5)

Formalization of Theorem 1.5 and its corollary from Guo-Dong Hong and Chun-Yen Shen,
*The Group Action Method and Radial Projection* (`arXiv:2111.12327`, Section 1, lines 229–236,
and Section 3.2, lines 725–845).

## Main declarations

- `Papers.arxiv_2111_12327.theorem_1_5`: Hausdorff dimension upper bound `4 - 2 * α` for the
  planar radial-projection exceptional set of a Salem set `E ⊆ ℝ²` with `ENNReal.ofReal α < dimH E`
  in terms of `EuclideanSpace.radialProjSet x E`.
- `Papers.arxiv_2111_12327.theorem_1_5_image`: equivalent ambient-image form using
  `EuclideanSpace.radialProj x '' E`.
- `Papers.arxiv_2111_12327.theorem_1_5_corollary`,
  `Papers.arxiv_2111_12327.theorem_1_5_corollary_image`: existence of a center `x ∈ E` with
  `0 < μH[1] (EuclideanSpace.radialProjSet x E)` when `ENNReal.ofReal (4 / 3) < dimH E`.
- `Papers.arxiv_2111_12327.theorem_1_5_nonvacuous`: concrete `ℝ²` closed-disk non-vacuity
  witness for `theorem_1_5` and `theorem_1_5_corollary`.

## Source correspondence

- `main.tex` (Section 1, Theorem 1.5, lines 229–236, and
  Section 3.2, lines 725–845): `theorem_1_5`, `theorem_1_5_image`, `theorem_1_5_corollary`,
  `theorem_1_5_corollary_image`, `theorem_1_5_nonvacuous`.

## Formalization Notes

None (the convolution bound `integral_conv1d_sq_mul_rpow_le` covers `0 < s < 2` with
`2 * α + s > 4`, avoiding the exponent-range gaps in `main.tex` lines 795–809; see
`README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2111_12327

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Real FourierTransform RealInnerProductSpace SchwartzMap Topology

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "𝕊¹" => sphere (0 : EuclideanSpace ℝ (Fin 2)) 1

local instance instIsFiniteMeasureToSphereTwo :
    IsFiniteMeasure (volume : Measure ℝ²).toSphere :=
  ⟨by rw [TauCeti.toSphere_volume_apply_univ]; exact ENNReal.ofReal_lt_top⟩

section PolarAndSphereHelpers

private lemma integrable_polar_unitSphereProd_two {F : Type*} [NormedAddCommGroup F]
    {f : ℝ² → F} (hf : Integrable f) :
    Integrable (fun p : 𝕊¹ × Ioi (0 : ℝ) ↦ f (p.2.1 • (p.1 : ℝ²)))
      ((volume : Measure ℝ²).toSphere.prod (Measure.volumeIoiPow 1)) := by
  have : Nontrivial ℝ² := Module.nontrivial_of_finrank_pos (R := ℝ) (by simp)
  have hiff := (volume : Measure ℝ²).measurePreserving_homeomorphUnitSphereProd.integrable_comp_emb
    (Homeomorph.measurableEmbedding _) (g := fun p : 𝕊¹ × Ioi (0 : ℝ) ↦ f (p.2.1 • (p.1 : ℝ²)))
  rw [show (fun p : 𝕊¹ × Ioi (0 : ℝ) ↦ f (p.2.1 • (p.1 : ℝ²))) ∘ homeomorphUnitSphereProd ℝ² =
      fun y : ({(0 : ℝ²)}ᶜ : Set ℝ²) ↦ f y.1 from funext fun y ↦ by
        simp [smul_inv_smul₀ (norm_ne_zero_iff.mpr y.2)], finrank_euclideanSpace_fin] at hiff
  exact hiff.mp ((integrableOn_iff_comap_subtypeVal (measurableSet_singleton _).compl).mp
    hf.integrableOn)

private lemma integral_polar_toSphere_two {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ² → F} (hf : Integrable f) :
    ∫ y : ℝ², f y = ∫ ω : 𝕊¹, (∫ t in Ioi (0 : ℝ), t • f (t • (ω : ℝ²))) ∂volume.toSphere := by
  have : Nontrivial ℝ² := Module.nontrivial_of_finrank_pos (R := ℝ) (by simp)
  have h1 : ∫ y : ℝ², f y =
      ∫ y : ({(0 : ℝ²)}ᶜ : Set ℝ²), f y.1 ∂((volume : Measure ℝ²).comap Subtype.val) := by
    rw [integral_subtype_comap (measurableSet_singleton _).compl f, restrict_compl_singleton]
  have h2 := (volume : Measure ℝ²).measurePreserving_homeomorphUnitSphereProd.integral_comp
    (Homeomorph.measurableEmbedding _) (fun p ↦ f ((homeomorphUnitSphereProd ℝ²).symm p).1)
  simp only [Homeomorph.symm_apply_apply, homeomorphUnitSphereProd_symm_apply_coe,
    finrank_euclideanSpace_fin] at h2
  rw [h1, h2, MeasureTheory.integral_prod _ (integrable_polar_unitSphereProd_two hf)]
  congr 1 with ω; simp only [Measure.volumeIoiPow, ENNReal.ofReal, pow_one]
  rw [integral_withDensity_eq_integral_smul (μ := (volume : Measure ℝ).comap Subtype.val)
      measurable_subtype_coe.real_toNNReal, integral_subtype_comap (α := ℝ) (s := Ioi 0)
      measurableSet_Ioi fun a : ℝ ↦ Real.toNNReal a • f (a • (ω : ℝ²))]
  exact setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by
    rw [NNReal.smul_def, Real.coe_toNNReal _ ht.out.le]

private lemma integrableOn_Ioi_one_add_neg_rpow {p : ℝ} (hp : 1 < p) :
    IntegrableOn (fun t : ℝ ↦ (1 + t) ^ (-p)) (Ioi 0) := by
  have hmp := (MeasureTheory.measurePreserving_add_left (volume : Measure ℝ)
    1).integrableOn_comp_preimage (MeasurableEquiv.addLeft (1 : ℝ)).measurableEmbedding
    (f := fun v : ℝ ↦ v ^ (-p)) (s := Ioi 1)
  simpa [Function.comp_def, show (fun t : ℝ ↦ 1 + t) ⁻¹' Ioi (1 : ℝ) = Ioi 0 from by ext; simp]
    using hmp.mpr (integrableOn_Ioi_rpow_of_lt (show -p < -1 by linarith) zero_lt_one)

private lemma integrable_one_add_abs_neg_rpow {p : ℝ} (hp : 1 < p) :
    Integrable (fun t : ℝ ↦ (1 + |t|) ^ (-p)) := by
  have hIoi : IntegrableOn (fun t : ℝ ↦ (1 + |t|) ^ (-p)) (Ioi 0) :=
    (integrableOn_Ioi_one_add_neg_rpow hp).congr_fun
      (fun _ ht ↦ by dsimp only; rw [abs_of_pos ht.out]) measurableSet_Ioi
  have hIio : IntegrableOn (fun t : ℝ ↦ (1 + |t|) ^ (-p)) (Iio 0) := by
    have hmp := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (MeasurableEquiv.neg ℝ).measurableEmbedding (f := fun t : ℝ ↦ (1 + |t|) ^ (-p)) (s := Ioi 0)
    simpa [Function.comp_def, show (Neg.neg : ℝ → ℝ) ⁻¹' Ioi 0 = Iio 0 from by ext; simp, abs_neg]
      using hmp.mpr hIoi
  exact integrableOn_univ.mp ((hIio.union hIoi).congr_set_ae (by
    rw [show Iio (0 : ℝ) ∪ Ioi 0 = ({0} : Set ℝ)ᶜ from by ext; simp]
    exact (by rw [ae_eq_univ]; simp : ({0} : Set ℝ)ᶜ =ᵐ[volume] univ).symm))

private lemma schwartz_radialLine_dom (g : 𝓢(ℝ², ℝ)) (x₀ : ℝ²) :
    ∃ B ≥ 0, ∀ x ∈ Metric.ball x₀ 1, ∀ (ω : 𝕊¹) (t : ℝ),
      0 < t → |g (x - t • (ω : ℝ²)) * t| ≤ B * (1 + t) ^ (-2 : ℝ) := by
  obtain ⟨Cg, _, hCg⟩ := g.decay 3 0; let C₀ : ℝ := SchwartzMap.seminorm ℝ 0 0 g + Cg
  refine ⟨8 * C₀ * (2 + ‖x₀‖) ^ 3,
    by have := apply_nonneg (SchwartzMap.seminorm ℝ 0 0) g; positivity, fun x hx ω t ht ↦ ?_⟩
  have hω : ‖(ω : ℝ²)‖ = 1 := mem_sphere_zero_iff_norm.mp ω.2
  have h1 := dist_eq_norm x x₀ ▸ mem_ball.mp hx; set z := x - t • (ω : ℝ²)
  have htri : 1 + t ≤ (2 + ‖x₀‖) * (1 + ‖z‖) := by
    have : t ≤ ‖x‖ + ‖z‖ := by
      simpa [norm_smul, Real.norm_of_nonneg ht.le, hω, z] using norm_sub_le x z
    nlinarith [norm_sub_norm_le x x₀, norm_nonneg x₀, norm_nonneg z]
  have h1z : (1 + ‖z‖) ^ 3 ≤ 8 * (1 + ‖z‖ ^ 3) := by
    nlinarith [mul_nonneg (by positivity : 0 ≤ 1 + ‖z‖) (sq_nonneg (7 * ‖z‖ - 5)), norm_nonneg z]
  have hg_dec : (1 + ‖z‖) ^ 3 * |g z| ≤ 8 * C₀ := by
    have hz0 : |g z| ≤ SchwartzMap.seminorm ℝ 0 0 g := by simpa using g.norm_le_seminorm ℝ z
    have hz3 : ‖z‖ ^ 3 * |g z| ≤ Cg := by simpa [norm_iteratedFDeriv_zero] using hCg z
    nlinarith [abs_nonneg (g z), show C₀ = SchwartzMap.seminorm ℝ 0 0 g + Cg from rfl]
  have hg_bound : (1 + t) ^ 3 * |g z| ≤ 8 * C₀ * (2 + ‖x₀‖) ^ 3 :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) htri 3) (abs_nonneg _)).trans
      (by rw [mul_pow, mul_assoc]
          exact (mul_le_mul_of_nonneg_left hg_dec (by positivity)).trans_eq (mul_comm _ _))
  rw [abs_mul, abs_of_pos ht, show (-2 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg (by linarith),
    Real.rpow_natCast, inv_eq_one_div, mul_one_div, le_div_iff₀ (by positivity)]
  nlinarith [abs_nonneg (g z), sq_nonneg (1 + t)]

private lemma radialRadonTransform_line_integrableOn (g : 𝓢(ℝ², ℝ)) (x : ℝ²) (ω : 𝕊¹) :
    IntegrableOn (fun t : ℝ ↦ g (x - t • (ω : ℝ²)) * t) (Ioi 0) := by
  obtain ⟨B, _, hB⟩ := schwartz_radialLine_dom g x
  exact ((integrableOn_Ioi_one_add_neg_rpow (p := 2) (by norm_num)).const_mul B).mono' (by fun_prop)
    ((ae_restrict_mem measurableSet_Ioi).mono fun t (ht : 0 < t) ↦ by
      simpa [Real.norm_eq_abs] using hB x (Metric.mem_ball_self zero_lt_one) ω t ht)

private lemma continuous_radialRadonTransform (g : 𝓢(ℝ², ℝ)) (ω : 𝕊¹) :
    Continuous (fun x : ℝ² ↦ radialRadonTransform g x ω) := by
  rw [continuous_iff_continuousAt]; intro x₀; obtain ⟨B, _, hB⟩ := schwartz_radialLine_dom g x₀
  simp_rw [radialRadonTransform_def, Nat.reduceSub, pow_one]
  exact continuousAt_of_dominated (bound := fun t : ℝ ↦ B * (1 + t) ^ (-2 : ℝ))
    (Eventually.of_forall fun _ ↦ by fun_prop) (Filter.Eventually.mono
      (Metric.ball_mem_nhds x₀ zero_lt_one) fun x hx ↦ (ae_restrict_mem measurableSet_Ioi).mono
        fun t (ht : 0 < t) ↦ by simpa [Real.norm_eq_abs] using hB x hx ω t ht)
    ((integrableOn_Ioi_one_add_neg_rpow (p := 2) (by norm_num)).const_mul B)
    (ae_of_all _ fun _ ↦ by fun_prop)

private lemma radialRadonTransform_ball_bound (g : 𝓢(ℝ², ℝ)) (x₀ : ℝ²) :
    ∃ M ≥ 0, ∀ x ∈ Metric.ball x₀ 1, ∀ ω : 𝕊¹, |radialRadonTransform g x ω| ≤ M := by
  obtain ⟨B, hB0, hB⟩ := schwartz_radialLine_dom g x₀
  refine ⟨∫ t in Ioi (0 : ℝ), B * (1 + t) ^ (-2 : ℝ), setIntegral_nonneg measurableSet_Ioi
    fun t ht ↦ mul_nonneg hB0 (Real.rpow_nonneg (by linarith [ht.out]) _), fun x hx ω ↦ ?_⟩
  simp only [radialRadonTransform_def, Nat.reduceSub, pow_one]
  exact abs_integral_le_integral_abs.trans <| setIntegral_mono_on
    (radialRadonTransform_line_integrableOn g x ω).abs ((integrableOn_Ioi_one_add_neg_rpow
      (p := 2) (by norm_num)).const_mul B) measurableSet_Ioi fun t (ht : 0 < t) ↦ hB x hx ω t ht

private lemma continuous_radialRadonTransform_omega (g : 𝓢(ℝ², ℝ)) (x : ℝ²) :
    Continuous (fun ω : 𝕊¹ ↦ radialRadonTransform g x ω) := by
  obtain ⟨B, _, hB⟩ := schwartz_radialLine_dom g x
  simp_rw [radialRadonTransform_def, Nat.reduceSub, pow_one]
  exact continuous_of_dominated (bound := fun t : ℝ ↦ B * (1 + t) ^ (-2 : ℝ)) (fun _ ↦ by fun_prop)
    (fun ω ↦ (ae_restrict_mem measurableSet_Ioi).mono fun t (ht : 0 < t) ↦ by
      simpa [Real.norm_eq_abs] using hB x (Metric.mem_ball_self zero_lt_one) ω t ht)
    ((integrableOn_Ioi_one_add_neg_rpow (p := 2) (by norm_num)).const_mul B)
    (ae_of_all _ fun _ ↦ by fun_prop)

private lemma continuous_integral_radialRadonTransform_sq (g : 𝓢(ℝ², ℝ)) :
    Continuous (fun x : ℝ² ↦ ∫ ω : 𝕊¹, (radialRadonTransform g x ω) ^ 2 ∂volume.toSphere) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  obtain ⟨M, _, hM⟩ := radialRadonTransform_ball_bound g x₀
  exact continuousAt_of_dominated (bound := fun _ ↦ M ^ 2)
    (Eventually.of_forall fun x ↦
      ((continuous_radialRadonTransform_omega g x).pow 2).aestronglyMeasurable)
    (Filter.Eventually.mono (Metric.ball_mem_nhds x₀ zero_lt_one) fun x hx ↦ ae_of_all _ fun ω ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact sq_le_sq' (by linarith [abs_le.mp (hM x hx ω)]) (abs_le.mp (hM x hx ω)).2)
    (integrable_const _)
    (ae_of_all _ fun ω ↦ ((continuous_radialRadonTransform g ω).pow 2).continuousAt)

private lemma integral_radialRadonTransform_toSphere_eq (g : 𝓢(ℝ², ℝ)) (x : ℝ²) :
    ∫ ω : 𝕊¹, radialRadonTransform g x ω ∂volume.toSphere = ∫ y : ℝ², g y := by
  have hpol := integral_polar_toSphere_two (g.integrable.comp_sub_left x)
  rw [integral_sub_left_eq_self (⇑g) volume x] at hpol; rw [hpol]; congr 1 with ω
  rw [radialRadonTransform_def]; simp only [Nat.reduceSub, pow_one]
  exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by rw [smul_eq_mul, mul_comm]

private lemma integral_rescale_sub_two (F : ℝ² → ℝ) (y : ℝ²) {ε : ℝ} (hε : 0 < ε) :
    ∫ x : ℝ², ε ^ (-2 : ℝ) * F (x - y) = ∫ u : ℝ², F (ε • u) := by
  have hdet : ε ^ (-2 : ℝ) = |(ε ^ 2)⁻¹| := by
    rw [abs_of_pos (by positivity), show (-2 : ℝ) = -(2 : ℕ) by norm_num,
      Real.rpow_neg hε.le, Real.rpow_natCast]
  have hsmul := (volume : Measure ℝ²).integral_comp_smul F ε
  rw [finrank_euclideanSpace_fin, smul_eq_mul, ← hdet] at hsmul
  rw [integral_const_mul, integral_sub_right_eq_self (μ := volume) F y, hsmul]

private lemma integrable_mollifiedMeasureDensity_prod_two (μ : Measure ℝ²) [IsFiniteMeasure μ]
    (ψ : 𝓢(ℝ², ℝ)) {ε : ℝ} (hε : 0 < ε) :
    Integrable (fun p : ℝ² × ℝ² ↦ ε ^ (-2 : ℝ) * ψ (ε⁻¹ • (p.1 - p.2))) (volume.prod μ) := by
  rw [integrable_prod_iff' (by fun_prop : Continuous fun p : ℝ² × ℝ² ↦
      ε ^ (-2 : ℝ) * ψ (ε⁻¹ • (p.1 - p.2))).aestronglyMeasurable]
  refine ⟨ae_of_all _ fun y ↦ ((ψ.integrable.comp_smul (μ := volume)
    (inv_ne_zero hε.ne')).comp_sub_right y).const_mul _, ?_⟩
  have hconst : (fun y : ℝ² ↦ ∫ x : ℝ², ‖ε ^ (-2 : ℝ) * ψ (ε⁻¹ • (x - y))‖) =
      fun _ ↦ ∫ u : ℝ², |ψ u| := funext fun y ↦ by
    simp_rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg hε.le _),
      integral_rescale_sub_two (fun z : ℝ² ↦ |ψ (ε⁻¹ • z)|) y hε,
      smul_smul, inv_mul_cancel₀ hε.ne', one_smul]
  exact hconst ▸ integrable_const _

private lemma integral_mollifiedMeasureDensity_eq_two (μ : Measure ℝ²) [IsFiniteMeasure μ]
    (ψ : 𝓢(ℝ², ℝ)) (hψ₁ : ∫ u : ℝ², ψ u = 1) {ε : ℝ} (hε : 0 < ε) :
    ∫ x : ℝ², mollifiedMeasureDensity μ ψ ε x = μ.real univ := by
  have hinner : (fun y : ℝ² ↦ ∫ x : ℝ², ε ^ (-2 : ℝ) * ψ (ε⁻¹ • (x - y))) = fun _ ↦ 1 :=
    funext fun y ↦ by
      rw [integral_rescale_sub_two (fun z : ℝ² ↦ ψ (ε⁻¹ • z)) y hε]
      simpa [smul_smul, inv_mul_cancel₀ hε.ne'] using hψ₁
  rw [show (∫ x : ℝ², mollifiedMeasureDensity μ ψ ε x) =
      ∫ x : ℝ², ∫ y : ℝ², ε ^ (-2 : ℝ) * ψ (ε⁻¹ • (x - y)) ∂μ from by
    congr 1 with x; rw [mollifiedMeasureDensity_def, integral_const_mul]; simp,
    integral_integral_swap (integrable_mollifiedMeasureDensity_prod_two μ ψ hε),
    hinner, integral_const, smul_eq_mul, mul_one]

private lemma exists_radius_toSphere_lt_two (K : Set ℝ²) (hK : IsCompact K) (hK_ne : K.Nonempty)
    (hH0 : μH[1] K = 0) {η : ℝ} (hη : 0 < η) :
    ∃ r₀ > 0, (volume : Measure ℝ²).toSphere
      {ω : 𝕊¹ | Metric.infDist (ω : ℝ²) K < r₀} < ENNReal.ofReal η := by
  have hHE0 : μHE[Module.finrank ℝ ℝ² - 1] K = 0 := by
    rw [finrank_euclideanSpace_fin, show (2 - 1 : ℕ) = 1 from rfl,
      Measure.euclideanHausdorffMeasure_eq_zero_iff]; simpa using hH0
  have hS0 : (volume : Measure ℝ²).toSphere (Subtype.val ⁻¹' K) = 0 := by
    have hmap : ((volume : Measure ℝ²).toSphere.map Subtype.val) K = 0 := by
      rw [← TauCeti.euclideanHausdorffMeasure_restrict_sphere, Measure.restrict_apply'
        isClosed_sphere.measurableSet]; exact measure_mono_null inter_subset_left hHE0
    rwa [Measure.map_apply measurable_subtype_coe hK.measurableSet] at hmap
  let U : ℕ → Set 𝕊¹ := fun n ↦ {ω : 𝕊¹ | Metric.infDist (ω : ℝ²) K < 1 / ((n : ℝ) + 1)}
  have hU_inter : (⋂ n : ℕ, U n) = Subtype.val ⁻¹' K := by
    ext ω; simp only [mem_iInter, mem_ofPred_eq, mem_preimage, U]
    refine ⟨fun h ↦ (hK.isClosed.mem_iff_infDist_zero hK_ne).mpr (le_antisymm
      (le_of_forall_pos_le_add fun δ hδ ↦ ?_) Metric.infDist_nonneg), fun hω n ↦ ?_⟩
    · obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ; linarith [h n]
    · rw [(hK.isClosed.mem_iff_infDist_zero hK_ne).mp hω]; positivity
  have ht := MeasureTheory.tendsto_measure_iInter_atTop (s := U)
    (fun _ ↦ (isOpen_lt (Metric.continuous_infDist_pt K |>.comp continuous_subtype_val)
      continuous_const).measurableSet.nullMeasurableSet)
    (fun m _ hmn _ hω ↦ lt_of_lt_of_le hω (one_div_le_one_div_of_le
      (by positivity : (0 : ℝ) < (m : ℝ) + 1) (by exact_mod_cast Nat.add_le_add_right hmn 1)))
    ⟨0, measure_ne_top ((volume : Measure ℝ²).toSphere) (U 0)⟩
  rw [hU_inter, hS0] at ht
  obtain ⟨n, hn⟩ := ((tendsto_order.mp ht).2 (ENNReal.ofReal η) (ENNReal.ofReal_pos.mpr hη)).exists
  exact ⟨1 / ((n : ℝ) + 1), by positivity, hn⟩

private lemma integral_mul_sq_le_mul {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {f h : α → ℝ} (hf2 : Integrable (fun x ↦ f x ^ 2) μ)
    (hh2 : Integrable (fun x ↦ h x ^ 2) μ) (hfh : Integrable (fun x ↦ f x * h x) μ) :
    (∫ x, f x * h x ∂μ) ^ 2 ≤ (∫ x, f x ^ 2 ∂μ) * (∫ x, h x ^ 2 ∂μ) := by
  let A : ℝ := ∫ x, f x ^ 2 ∂μ; let B : ℝ := ∫ x, h x ^ 2 ∂μ; let C : ℝ := ∫ x, f x * h x ∂μ
  have hA : 0 ≤ A := integral_nonneg fun _ ↦ sq_nonneg _
  have hq (t : ℝ) : 0 ≤ A * t ^ 2 - 2 * C * t + B := by
    have h0 : 0 ≤ ∫ x, (t * f x - h x) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
    have hsub : Integrable (fun x ↦ t ^ 2 * f x ^ 2 - 2 * t * (f x * h x)) μ :=
      (hf2.const_mul _).sub (hfh.const_mul _)
    rw [show (fun x ↦ (t * f x - h x) ^ 2) =
        fun x ↦ (t ^ 2 * f x ^ 2 - 2 * t * (f x * h x)) + h x ^ 2 from by ext; ring,
      integral_add hsub hh2, integral_sub (hf2.const_mul _) (hfh.const_mul _),
      integral_const_mul, integral_const_mul] at h0
    dsimp only [A, B, C] at h0 ⊢; linarith
  by_cases hA0 : A = 0
  · have hC0 : C = 0 := by_contra fun hC ↦ by
      have hbad := hq ((B + 1) / (2 * C))
      rw [hA0, zero_mul, zero_sub, show 2 * C * ((B + 1) / (2 * C)) = B + 1 by field_simp] at hbad
      linarith
    rw [show (∫ x, f x * h x ∂μ) = 0 from hC0, zero_pow two_ne_zero]
    exact mul_nonneg hA (integral_nonneg fun _ ↦ sq_nonneg _)
  · have hmul := mul_le_mul_of_nonneg_left (hq (C / A)) (lt_of_le_of_ne hA (Ne.symm hA0)).le
    rw [show A * (A * (C / A) ^ 2 - 2 * C * (C / A) + B) = A * B - C ^ 2 by field_simp; ring]
      at hmul
    change C ^ 2 ≤ A * B; linarith

private lemma cauchy_schwarz_restrict {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (U : Set α) (hU : μ U < ⊤) {f : α → ℝ}
    (hf_sq : Integrable (fun x ↦ f x ^ 2) (μ.restrict U)) (hf_int : Integrable f (μ.restrict U)) :
    (∫ x in U, f x ∂μ) ^ 2 ≤ μ.real U * ∫ x in U, f x ^ 2 ∂μ := by
  have : IsFiniteMeasure (μ.restrict U) := ⟨by simpa using hU⟩
  simpa [Measure.real, Measure.restrict_apply_univ] using integral_mul_sq_le_mul (μ.restrict U)
    (f := fun _ ↦ (1 : ℝ)) (h := f) (integrable_const _) hf_sq (by simpa using hf_int)

private lemma exists_pos_closedBall_of_ne_zero (μ : Measure ℝ²) (hμ_ne : μ ≠ 0) :
    ∃ R_n : ℕ, 0 < μ (closedBall 0 ((R_n : ℝ) + 1)) := by
  by_contra! hzero
  have huniv : (univ : Set ℝ²) = ⋃ R_n : ℕ, closedBall 0 ((R_n : ℝ) + 1) := by
    ext y; simp only [mem_univ, mem_iUnion, mem_closedBall, dist_zero_right, true_iff]
    exact ⟨Nat.ceil ‖y‖, by linarith [Nat.le_ceil ‖y‖]⟩
  exact hμ_ne (Measure.measure_univ_eq_zero.mp (huniv ▸ measure_iUnion_null fun R_n ↦
    le_antisymm (hzero R_n) zero_le))

private lemma mollifiedMeasureDensity_supp_dist_two {E : Set ℝ²} (μ : Measure ℝ²)
    (hμ_supp : μ Eᶜ = 0) (ψ : 𝓢(ℝ², ℝ)) (hψ_ball : ∀ u, 1 < ‖u‖ → ψ u = 0)
    {ε : ℝ} (hε : 0 < ε) {x : ℝ²} (hx : mollifiedMeasureDensity μ ψ ε x ≠ 0) :
    ∃ x₀ ∈ E, ‖x - x₀‖ ≤ ε := by
  rw [mollifiedMeasureDensity_def] at hx; by_contra! hno
  refine right_ne_zero_of_mul hx (integral_eq_zero_of_ae ?_)
  filter_upwards [ae_iff.mpr hμ_supp] with y hy; refine hψ_ball _ ?_
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hε.le), ← inv_mul_cancel₀ hε.ne']
  exact mul_lt_mul_of_pos_left (hno y hy) (inv_pos.mpr hε)

end PolarAndSphereHelpers

section SalemTruncationAndBorelExceptional

private lemma exp_neg_pi_mul_le_one {a : ℝ} (ha : 0 ≤ a) : Real.exp (-Real.pi * a) ≤ 1 :=
  Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr Real.pi_pos.le) ha)

private lemma salem_compact_submeasure_and_no_atoms {E_set : Set ℝ²} (hE : IsSalemSet E_set)
    {α' : ℝ} (hα'1 : 1 < α') (hdim : ENNReal.ofReal α' < dimH E_set) :
    ∃ (ν : Measure ℝ²) (R₁ C_ν : ℝ) (K₀ : Set ℝ²),
      IsFiniteMeasure ν ∧ 0 < R₁ ∧ ν (closedBall 0 (R₁ + 1))ᶜ = 0 ∧
      ν E_setᶜ = 0 ∧ 0 < C_ν ∧
      (∀ ξ : ℝ², ‖MeasureTheory.fourierMeasure ν ξ‖ ≤ C_ν * (1 + ‖ξ‖) ^ (-α' / 2)) ∧
      IsCompact K₀ ∧ K₀ ⊆ E_set ∧ 0 < ν K₀ ∧ (∀ x : ℝ², ν {x} = 0) := by
  obtain ⟨μ, C, _, hμ_ne, hμ_supp, hC_pos, hμ_dec⟩ := hE α' (by linarith) hdim
  obtain ⟨R_n, hRn_pos⟩ := exists_pos_closedBall_of_ne_zero μ hμ_ne
  let R₁ : ℝ := (R_n : ℝ) + 1; have hR₁ : 0 < R₁ := by positivity
  let b₀ : ContDiffBump (0 : ℝ²) := ⟨R₁, R₁ + 1, hR₁, by linarith⟩
  let χ₀ : 𝓢(ℝ², ℝ) := b₀.hasCompactSupport.toSchwartzMap b₀.contDiff
  let ν : Measure ℝ² := μ.withDensity (fun y ↦ ENNReal.ofReal (χ₀ y))
  have hν_ball : ν (closedBall (0 : ℝ²) (R₁ + 1))ᶜ = 0 := by
    rw [withDensity_apply _ measurableSet_closedBall.compl,
      setLIntegral_congr_fun (g := fun _ ↦ 0) measurableSet_closedBall.compl fun y hy ↦ by
        simp only [mem_compl_iff, mem_closedBall, dist_zero_right, not_le] at hy
        exact show ENNReal.ofReal (b₀ y) = 0 by
          rw [b₀.zero_of_le_dist (by simpa [b₀, dist_zero_right] using hy.le), ENNReal.ofReal_zero]]
    simp
  have hν_supp : ν E_setᶜ = 0 := withDensity_absolutelyContinuous μ _ hμ_supp
  have hν_pos : 0 < ν univ := hRn_pos.trans_le ((by
    rw [withDensity_apply _ measurableSet_closedBall, setLIntegral_congr_fun (g := fun _ ↦ 1)
      measurableSet_closedBall fun y hy ↦ show ENNReal.ofReal (χ₀ y) = 1 by
        rw [show χ₀ y = b₀ y from rfl, b₀.one_of_mem_closedBall (by simpa [b₀] using hy),
          ENNReal.ofReal_one]]; simp : μ (closedBall (0 : ℝ²) R₁) ≤ ν (closedBall (0 : ℝ²) R₁)
    ).trans (measure_mono (subset_univ _)))
  obtain ⟨hν_fin, C_ν, hCν_pos, hν_dec⟩ := salemDecay_withDensity_schwartz (by linarith : 0 < α')
    hC_pos.le hμ_dec χ₀ (fun _ ↦ b₀.nonneg)
  obtain ⟨N, hEN, hN_meas, hN_zero⟩ := exists_measurable_superset_of_null hν_supp
  have hν_Nc_eq : ν Nᶜ = ν univ := by
    simpa [compl_compl, hN_zero] using measure_add_measure_compl (μ := ν) hN_meas.compl
  obtain ⟨K₀, hK₀_sub0, hK₀_comp, hK₀_lt⟩ := hN_meas.compl.exists_isCompact_lt_add
    (measure_ne_top ν Nᶜ) (ENNReal.half_pos (hν_Nc_eq.symm ▸ hν_pos).ne').ne'
  have hK₀_pos : 0 < ν K₀ := by
    by_contra h0; rw [nonpos_iff_eq_zero.mp (not_lt.mp h0), zero_add] at hK₀_lt
    exact not_lt_of_ge ENNReal.half_le_self hK₀_lt
  have hno_atoms : ∀ x : ℝ², ν {x} = 0 := fun x ↦ by
    have hgauss_one {t : ℝ} (ht : 0 < t) : ∫ ξ : ℝ², Real.exp (-Real.pi * t * ‖ξ‖ ^ 2) = t⁻¹ := by
      simpa [MeasureTheory.fourierMeasure_dirac] using
        integral_norm_fourierMeasure_sq_mul_gaussian_eq (Measure.dirac (0 : ℝ²)) ht
    have hgauss_int {t : ℝ} (ht : 0 < t) :
        Integrable (fun ξ : ℝ² ↦ Real.exp (-Real.pi * t * ‖ξ‖ ^ 2)) := by
      by_contra hnot; exact (inv_pos.mpr ht).ne' (hgauss_one ht ▸ integral_undef hnot)
    have hFν_cont : Continuous (MeasureTheory.fourierMeasure ν) :=
      MeasureTheory.continuous_fourierMeasure ν
    let C_vol : ℝ := (volume (ball (0 : ℝ²) 1) / 2 ^ 2).toReal * 4
    have hbound_k (k : ℕ) : (ν.real {x}) ^ 2 ≤
        (ν.real univ) ^ 2 * C_vol * (((k : ℝ) + 2)⁻¹) ^ (1 / 2 : ℝ) +
          C_ν ^ 2 * (((k : ℝ) + 2)⁻¹) ^ (α' / 4) := by
      let t : ℝ := ((k : ℝ) + 2)⁻¹; have ht : 0 < t := by positivity
      have hexp_div (z y : ℝ²) : Real.exp (-Real.pi * ‖z - y‖ ^ 2 / t) ≤ 1 :=
        mul_div_assoc (-Real.pi) _ t ▸ exp_neg_pi_mul_le_one (div_nonneg (sq_nonneg _) ht.le)
      have hlow : (ν.real {x}) ^ 2 * t⁻¹ ≤
          ∫ ξ : ℝ², ‖MeasureTheory.fourierMeasure ν ξ‖ ^ 2 *
            Real.exp (-Real.pi * t * ‖ξ‖ ^ 2) := by
        rw [integral_norm_fourierMeasure_sq_mul_gaussian_eq ν ht, mul_comm ((ν.real {x}) ^ 2) t⁻¹]
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr ht.le)
        let Φ_t : ℝ² → ℝ := fun z ↦ ∫ y : ℝ², Real.exp (-Real.pi * ‖z - y‖ ^ 2 / t) ∂ν
        have hint_y : Integrable (fun y : ℝ² ↦ Real.exp (-Real.pi * ‖x - y‖ ^ 2 / t)) ν :=
          (integrable_const (1 : ℝ)).mono' (by fun_prop) (ae_of_all _ fun y ↦
            (Real.norm_of_nonneg (Real.exp_pos _).le).symm ▸ hexp_div x y)
        have hinner_pt : ν.real {x} ≤ Φ_t x := (by
          rw [setIntegral_congr_fun (g := fun _ ↦ (1 : ℝ)) (measurableSet_singleton x) fun y hy ↦ by
            simp [mem_singleton_iff.mp hy]]; simp [Measure.real] :
            ν.real {x} = ∫ y in ({x} : Set ℝ²), Real.exp (-Real.pi * ‖x - y‖ ^ 2 / t) ∂ν) ▸
          setIntegral_le_integral hint_y (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
        have hint_z : Integrable Φ_t ν := (integrable_const (ν.real univ)).mono'
          (StronglyMeasurable.integral_prod_right (by fun_prop : Continuous fun p : ℝ² × ℝ² ↦
            Real.exp (-Real.pi * ‖p.1 - p.2‖ ^ 2 / t)).stronglyMeasurable).aestronglyMeasurable
          (ae_of_all _ fun z ↦ (Real.norm_of_nonneg (integral_nonneg fun _ ↦
            (Real.exp_pos _).le)).symm ▸ (integral_mono_of_nonneg (ae_of_all _ fun _ ↦
              (Real.exp_pos _).le) (integrable_const _) (ae_of_all _ fun y ↦
                hexp_div z y)).trans_eq (by simp [smul_eq_mul]))
        exact ((setIntegral_mono_on (f := fun _ ↦ ν.real {x})
          (integrableOn_const (measure_ne_top ν _)) hint_z.integrableOn (measurableSet_singleton x)
          fun z hz ↦ (mem_singleton_iff.mp hz).symm ▸ hinner_pt).trans
          (setIntegral_le_integral hint_z (ae_of_all _ fun _ ↦ integral_nonneg fun _ ↦
            (Real.exp_pos _).le))).trans_eq' (by simp [Measure.real, sq])
      let R_t : ℝ := t ^ (-1 / 4 : ℝ); have hRt_pos : 0 < R_t := Real.rpow_pos_of_pos ht _
      have hfn_le (ξ : ℝ²) : ‖MeasureTheory.fourierMeasure ν ξ‖ ^ 2 ≤ (ν.real univ) ^ 2 :=
        sq_le_sq.mpr (by rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg measureReal_nonneg]
                         exact MeasureTheory.norm_fourierMeasure_le ν ξ)
      have hint_all : Integrable (fun ξ : ℝ² ↦
          ‖MeasureTheory.fourierMeasure ν ξ‖ ^ 2 * Real.exp (-Real.pi * t * ‖ξ‖ ^ 2)) :=
        ((hgauss_int ht).const_mul ((ν.real univ) ^ 2)).mono'
          (((hFν_cont.norm.pow 2).mul (by fun_prop)).aestronglyMeasurable) (ae_of_all _ fun ξ ↦ by
            rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)]
            exact mul_le_mul_of_nonneg_right (hfn_le ξ) (Real.exp_pos _).le)
      have hball_le : ∫ ξ in closedBall (0 : ℝ²) R_t,
          ‖MeasureTheory.fourierMeasure ν ξ‖ ^ 2 * Real.exp (-Real.pi * t * ‖ξ‖ ^ 2) ≤
          (ν.real univ) ^ 2 * C_vol * t ^ (-1 / 2 : ℝ) := by
        have hvol_eq : volume.real (closedBall (0 : ℝ²) R_t) = C_vol * t ^ (-1 / 2 : ℝ) := by
          have hv := EuclideanSpace.volume_closedBall_eq_div_mul (0 : ℝ²) hRt_pos.le
          have hRt_sq : R_t ^ 2 = t ^ (-1 / 2 : ℝ) := by
            dsimp only [R_t]; rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul ht.le]; congr 1; norm_num
          rw [ENNReal.rpow_natCast, ← ENNReal.ofReal_pow (by positivity),
            show (2 * R_t) ^ 2 = 4 * R_t ^ 2 by ring] at hv
          change (volume (closedBall (0 : ℝ²) R_t)).toReal = _
          rw [hv, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), hRt_sq]
          dsimp only [C_vol]; ring
        exact (setIntegral_mono_on (g := fun _ ↦ (ν.real univ) ^ 2) hint_all.integrableOn
          (integrableOn_const measure_closedBall_lt_top.ne) measurableSet_closedBall fun ξ _ ↦ by
            rw [mul_assoc]; exact (mul_le_mul (hfn_le ξ) (exp_neg_pi_mul_le_one (by positivity))
              (Real.exp_pos _).le (sq_nonneg _)).trans_eq (mul_one _)).trans_eq
          (by simp [smul_eq_mul, hvol_eq]; ring)
      have hcompl_le : ∫ ξ in (closedBall (0 : ℝ²) R_t)ᶜ,
          ‖MeasureTheory.fourierMeasure ν ξ‖ ^ 2 * Real.exp (-Real.pi * t * ‖ξ‖ ^ 2) ≤
          C_ν ^ 2 * t ^ (α' / 4) * t⁻¹ := by
        refine (setIntegral_mono_on hint_all.integrableOn
          ((hgauss_int ht).integrableOn.const_mul (C_ν ^ 2 * t ^ (α' / 4)))
          measurableSet_closedBall.compl fun ξ hξ ↦ mul_le_mul_of_nonneg_right ?_
          (Real.exp_pos _).le).trans ?_
        · simp only [mem_compl_iff, mem_closedBall, dist_zero_right, not_le] at hξ
          have hRt_pow : R_t ^ (-α' / 2) = t ^ (α' / 8) := by
            dsimp only [R_t]; rw [← Real.rpow_mul ht.le]; congr 1; ring
          have hf_le : ‖MeasureTheory.fourierMeasure ν ξ‖ ≤ C_ν * t ^ (α' / 8) := (hν_dec ξ).trans
            (mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow_of_nonpos hRt_pos (by linarith)
              (by linarith)).trans_eq hRt_pow) hCν_pos.le)
          exact (pow_le_pow_left₀ (norm_nonneg _) hf_le 2).trans_eq (by
            rw [mul_pow, ← Real.rpow_natCast (t ^ (α' / 8)) 2, ← Real.rpow_mul ht.le]
            congr 2; ring)
        · rw [integral_const_mul, ← hgauss_one ht]
          exact mul_le_mul_of_nonneg_left (setIntegral_le_integral (hgauss_int ht)
            (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)) (by positivity)
      have hmul := (mul_le_mul_of_nonneg_right (hlow.trans
        ((integral_add_compl measurableSet_closedBall hint_all).symm ▸
          add_le_add hball_le hcompl_le)) ht.le).trans_eq'
        (by rw [mul_assoc, inv_mul_cancel₀ ht.ne', mul_one])
      rwa [add_mul, mul_assoc _ (t ^ (-1 / 2 : ℝ)), show t ^ (-1 / 2 : ℝ) * t = t ^ (1 / 2 : ℝ) by
        rw [show (1 / 2 : ℝ) = -1 / 2 + 1 by norm_num, Real.rpow_add ht, Real.rpow_one],
        mul_assoc _ t⁻¹, inv_mul_cancel₀ ht.ne', mul_one] at hmul
    have htend_pow {p : ℝ} (hp : 0 < p) :
        Tendsto (fun k : ℕ ↦ (((k : ℝ) + 2)⁻¹) ^ p) atTop (𝓝 (0 : ℝ)) := by
      simpa [Function.comp_def, Real.zero_rpow hp.ne'] using
        (Real.continuous_rpow_const hp.le).continuousAt.tendsto.comp
          (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    have htend0 : Tendsto (fun k : ℕ ↦ (ν.real univ) ^ 2 * C_vol * (((k : ℝ) + 2)⁻¹) ^ (1 / 2 : ℝ) +
        C_ν ^ 2 * (((k : ℝ) + 2)⁻¹) ^ (α' / 4)) atTop (𝓝 0) := by
      simpa using ((htend_pow (by norm_num)).const_mul _).add
        ((htend_pow (by linarith)).const_mul _)
    have hreal0 : ν.real {x} = 0 := sq_eq_zero_iff.mp
      (le_antisymm (ge_of_tendsto htend0 (Eventually.of_forall hbound_k)) (sq_nonneg _))
    rwa [Measure.real, ENNReal.toReal_eq_zero_iff, or_iff_left (measure_ne_top ν _)] at hreal0
  exact ⟨ν, R₁, C_ν, K₀, hν_fin, hR₁, hν_ball, hν_supp, hCν_pos, hν_dec,
    hK₀_comp, hK₀_sub0.trans (compl_subset_comm.mp hEN), hK₀_pos, hno_atoms⟩

private lemma exceptional_subset_sBad {E_set : Set ℝ²} (ν : Measure ℝ²) [IsFiniteMeasure ν]
    {R₁ : ℝ} (hν_ball : ν (closedBall 0 (R₁ + 1))ᶜ = 0)
    {K₀ : Set ℝ²} (hK₀_comp : IsCompact K₀) (hK₀_sub : K₀ ⊆ E_set) (hK₀_pos : 0 < ν K₀)
    (hno_atoms : ∀ x : ℝ², ν {x} = 0)
    (ψ₀ : 𝓢(ℝ², ℝ)) (hψ₀_cs : HasCompactSupport (ψ₀ : _ → ℝ))
    (hψ₀_ball : ∀ u, 1 < ‖u‖ → ψ₀ u = 0) (hψ₀_nonneg : ∀ u, 0 ≤ ψ₀ u)
    (hψ₀_int : ∫ u : ℝ², ψ₀ u = 1) :
    let F : ℕ → ℝ² → ℝ := fun n x ↦
      ∫ ω : 𝕊¹, (radialRadonTransform (mollifiedSchwartz ν hν_ball ψ₀ hψ₀_cs
        (div_pos zero_lt_one (by positivity : (0 : ℝ) < (n : ℝ) + 1))) x ω) ^ 2 ∂volume.toSphere
    let S_bad : Set ℝ² := {x | ∀ M : ℕ, ∃ N : ℕ, ∀ n ≥ N, (M : ℝ) ≤ F n x}
    (∀ n : ℕ, Continuous (F n)) ∧ MeasurableSet S_bad ∧
    {x : ℝ² | μH[1] (EuclideanSpace.radialProj x '' E_set) = 0} ⊆ S_bad := by
  intro F S_bad
  have hF_cont (n : ℕ) : Continuous (F n) := continuous_integral_radialRadonTransform_sq _
  have hS_meas : MeasurableSet S_bad := by
    rw [show S_bad = ⋂ M : ℕ, ⋃ N : ℕ, ⋂ n : ℕ, ⋂ (_ : N ≤ n), {x : ℝ² | (M : ℝ) ≤ F n x} by
      ext; simp [S_bad]]
    exact .iInter fun _ ↦ .iUnion fun _ ↦ .iInter fun n ↦ .iInter fun _ ↦
      (isClosed_le continuous_const (hF_cont n)).measurableSet
  refine ⟨hF_cont, hS_meas, fun x hxB M ↦ ?_⟩
  simp only [mem_ofPred_eq] at hxB
  let B_m : ℕ → Set ℝ² := fun m ↦ K₀ ∩ ball x (1 / ((m : ℝ) + 1))
  have hBm_inter : (⋂ m : ℕ, B_m m) = K₀ ∩ {x} := by
    ext y; simp only [mem_iInter, mem_inter_iff, mem_ball, mem_singleton_iff, B_m]
    refine ⟨fun hy ↦ ⟨(hy 0).1, dist_le_zero.mp (le_of_forall_pos_le_add fun δ hδ ↦ ?_)⟩,
      fun ⟨hyK, hxy⟩ _ ↦ ⟨hyK, by simpa [hxy] using by positivity⟩⟩
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ; linarith [(hy m).2]
  have hBm_tendsto : Tendsto (fun m ↦ ν (B_m m)) atTop (𝓝 0) := by
    have ht := MeasureTheory.tendsto_measure_iInter_atTop (s := B_m)
      (fun _ ↦ (hK₀_comp.measurableSet.inter isOpen_ball.measurableSet).nullMeasurableSet)
      (fun _ _ hm _ hy ↦ ⟨hy.1, mem_ball.mpr ((mem_ball.mp hy.2).trans_le (by gcongr))⟩)
      ⟨0, measure_ne_top ν (B_m 0)⟩
    rwa [hBm_inter, measure_mono_null inter_subset_right (hno_atoms x)] at ht
  obtain ⟨m, hm_lt⟩ := ((tendsto_order.mp hBm_tendsto).2 (ν K₀) hK₀_pos).exists
  let r : ℝ := 1 / ((m : ℝ) + 1); have hr : 0 < r := by positivity
  let K_x : Set ℝ² := K₀ \ ball x r
  have hKx_comp : IsCompact K_x := hK₀_comp.diff isOpen_ball
  have hKx_sep (y : ℝ²) (hy : y ∈ K_x) : r ≤ dist x y := by simpa [dist_comm, not_lt] using hy.2
  have hKx_pos : 0 < ν K_x := by
    have hle : ν K₀ ≤ ν K_x + ν (B_m m) := (measure_mono fun y hy ↦ by
      by_cases hyb : y ∈ ball x r <;> [exact Or.inr ⟨hy, hyb⟩; exact Or.inl ⟨hy, hyb⟩]).trans
      (measure_union_le _ _)
    by_contra! h0; rw [le_zero_iff.mp h0, zero_add] at hle; exact (hle.trans_lt hm_lt).false
  have hKx_real_pos : 0 < ν.real K_x := ENNReal.toReal_pos hKx_pos.ne' (measure_ne_top ν K_x)
  have hKx_ne : K_x.Nonempty := by
    by_contra hemp; simp [not_nonempty_iff_eq_empty.mp hemp] at hKx_pos
  let K_proj : Set ℝ² := Neg.neg '' (EuclideanSpace.radialProj x '' K_x)
  have hKproj_comp : IsCompact K_proj := (hKx_comp.image_of_continuousOn fun y hy ↦
    (((continuous_id.sub continuous_const).norm.continuousAt.inv₀ (norm_ne_zero_iff.mpr
      (sub_ne_zero.mpr fun heq ↦ by
        have hyx : y = x := heq
        have := hKx_sep y hy; rw [hyx, dist_self] at this; linarith))).smul
      (continuous_id.sub continuous_const).continuousAt).continuousWithinAt).image continuous_neg
  have hKproj_H0 : μH[1] K_proj = 0 := by
    rw [show K_proj = Neg.neg '' (EuclideanSpace.radialProj x '' K_x) from rfl,
      isometry_neg.hausdorffMeasure_image (Or.inl zero_le_one)]
    exact le_antisymm
      ((measure_mono (image_mono (sdiff_subset.trans hK₀_sub))).trans_eq hxB) zero_le
  let η : ℝ := (ν.real K_x) ^ 2 / (2 * ((M : ℝ) + 1))
  have hη : 0 < η := div_pos (sq_pos_of_pos hKx_real_pos) (by positivity)
  obtain ⟨r₀, hr₀_pos, hr₀_lt⟩ :=
    exists_radius_toSphere_lt_two K_proj hKproj_comp ((hKx_ne.image _).image _) hKproj_H0 hη
  let U : Set 𝕊¹ := {ω : 𝕊¹ | Metric.infDist (ω : ℝ²) K_proj < r₀}
  have hU_meas : MeasurableSet U :=
    (isOpen_lt (Metric.continuous_infDist_pt K_proj |>.comp continuous_subtype_val)
      continuous_const).measurableSet
  obtain ⟨N, hN_lt⟩ := exists_nat_one_div_lt (lt_min (half_pos hr) (by positivity : 0 < r * r₀ / 8))
  refine ⟨N, fun n hn ↦ ?_⟩
  let ε : ℝ := 1 / ((n : ℝ) + 1); have hε_pos : 0 < ε := by positivity
  have hε_le : ε ≤ min (r / 2) (r * r₀ / 8) :=
    (show ε ≤ 1 / ((N : ℝ) + 1) by dsimp only [ε]; gcongr).trans hN_lt.le
  let ν_K : Measure ℝ² := ν.restrict K_x
  have hνK_ball : ν_K (closedBall (0 : ℝ²) (R₁ + 1))ᶜ = 0 :=
    le_antisymm ((Measure.restrict_apply_le K_x _).trans_eq hν_ball) zero_le
  have hνK_supp : ν_K K_xᶜ = 0 := by
    rw [Measure.restrict_apply hKx_comp.measurableSet.compl, compl_inter_self, measure_empty]
  let g_K : 𝓢(ℝ², ℝ) := mollifiedSchwartz ν_K hνK_ball ψ₀ hψ₀_cs hε_pos
  let g_all : 𝓢(ℝ², ℝ) := mollifiedSchwartz ν hν_ball ψ₀ hψ₀_cs
    (div_pos zero_lt_one (by positivity : (0 : ℝ) < (n : ℝ) + 1))
  have hgK_nonneg (y : ℝ²) : 0 ≤ g_K y := by
    rw [mollifiedSchwartz_apply, mollifiedMeasureDensity_def]
    exact mul_nonneg (Real.rpow_nonneg hε_pos.le _) (integral_nonneg fun _ ↦ hψ₀_nonneg _)
  have hgK_le (y : ℝ²) : g_K y ≤ g_all y := by
    rw [mollifiedSchwartz_apply, show g_all y = mollifiedMeasureDensity ν ψ₀ ε y from by
      simpa [one_div] using mollifiedSchwartz_apply ..,
      mollifiedMeasureDensity_def, mollifiedMeasureDensity_def]
    exact mul_le_mul_of_nonneg_left (integral_mono_measure Measure.restrict_le_self
      (ae_of_all _ fun _ ↦ hψ₀_nonneg _)
      ((integrable_const (SchwartzMap.seminorm ℝ 0 0 ψ₀)).mono' (by fun_prop)
        (ae_of_all _ fun z ↦ by simpa using ψ₀.norm_le_seminorm ℝ (ε⁻¹ • (y - z)))))
      (Real.rpow_nonneg hε_pos.le _)
  have hrad_le (ω : 𝕊¹) : 0 ≤ radialRadonTransform g_K x ω ∧
      radialRadonTransform g_K x ω ≤ radialRadonTransform g_all x ω := by
    rw [radialRadonTransform_def, radialRadonTransform_def]; simp only [Nat.reduceSub, pow_one]
    exact ⟨setIntegral_nonneg measurableSet_Ioi
        fun t (ht : 0 < t) ↦ mul_nonneg (hgK_nonneg _) ht.le,
      setIntegral_mono_on (radialRadonTransform_line_integrableOn g_K x ω)
        (radialRadonTransform_line_integrableOn g_all x ω) measurableSet_Ioi
        fun t (ht : 0 < t) ↦ mul_le_mul_of_nonneg_right (hgK_le _) ht.le⟩
  have hgK_zero (ω : 𝕊¹) (hω : ω ∉ U) : radialRadonTransform g_K x ω = 0 := by
    rw [radialRadonTransform_def]; simp only [Nat.reduceSub, pow_one]
    refine setIntegral_eq_zero_of_forall_eq_zero fun t (ht : 0 < t) ↦ ?_
    by_cases hgt0 : g_K (x - t • (ω : ℝ²)) = 0
    · simp [hgt0]
    · exfalso
      have hmd : mollifiedMeasureDensity ν_K ψ₀ ε (x - t • (ω : ℝ²)) ≠ 0 := by
        rwa [← mollifiedSchwartz_apply ν_K hνK_ball ψ₀ hψ₀_cs hε_pos]
      obtain ⟨y₀, hy₀K, hy₀_dist⟩ :=
        mollifiedMeasureDensity_supp_dist_two ν_K hνK_supp ψ₀ hψ₀_ball hε_pos hmd
      let y : ℝ² := x - t • (ω : ℝ²)
      have h0 : r ≤ ‖y₀ - x‖ := by simpa [dist_eq_norm, norm_sub_rev] using hKx_sep y₀ hy₀K
      have hy_sep : r / 2 ≤ ‖y - x‖ := by
        have htri : ‖y₀ - x‖ ≤ ‖y₀ - y‖ + ‖y - x‖ := by
          simpa [sub_add_sub_cancel] using norm_add_le (y₀ - y) (y - x)
        have hε_r : ε ≤ r / 2 := hε_le.trans (min_le_left _ _)
        rw [norm_sub_rev y₀ y] at htri; linarith
      have hrad_y : EuclideanSpace.radialProj x y = -(ω : ℝ²) := by
        have hsub : y - x = -(t • (ω : ℝ²)) := by simp [y]
        have hnorm : ‖y - x‖ = t := by
          rw [hsub, norm_neg, norm_smul, Real.norm_of_nonneg ht.le,
            mem_sphere_zero_iff_norm.mp ω.2, mul_one]
        rw [EuclideanSpace.radialProj_def, hnorm, hsub, smul_neg, smul_smul,
          inv_mul_cancel₀ ht.ne', one_smul]
      have hdist_lt : dist (ω : ℝ²) (-EuclideanSpace.radialProj x y₀) < r₀ := by
        rw [dist_eq_norm, show (ω : ℝ²) - (-EuclideanSpace.radialProj x y₀) =
            EuclideanSpace.radialProj x y₀ - EuclideanSpace.radialProj x y by rw [hrad_y]; abel,
          norm_sub_rev]
        have h1 := norm_radialProj_sub_radialProj_le (x := x) (y := y) (x' := x) (y' := y₀)
          (half_pos hr) hy_sep (by linarith)
        have h2 : (2 / (r / 2)) * (‖x - x‖ + ‖y - y₀‖) ≤ (4 / r) * (r * r₀ / 8) := by
          rw [show (2 / (r / 2) : ℝ) = 4 / r by ring, sub_self, norm_zero, zero_add]
          exact mul_le_mul_of_nonneg_left (hy₀_dist.trans (hε_le.trans (min_le_right _ _)))
            (by positivity)
        have h3 : (4 / r) * (r * r₀ / 8) = r₀ / 2 := by field_simp; ring
        linarith
      have hmem : -EuclideanSpace.radialProj x y₀ ∈ K_proj :=
        ⟨EuclideanSpace.radialProj x y₀, ⟨y₀, hy₀K, rfl⟩, rfl⟩
      exact hω ((Metric.infDist_le_dist_of_mem hmem).trans_lt hdist_lt)
  have hgK_int_sph : Integrable (fun ω : 𝕊¹ ↦ radialRadonTransform g_K x ω) volume.toSphere :=
    (continuous_radialRadonTransform_omega g_K x).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hgK_sq_sph : Integrable (fun ω : 𝕊¹ ↦ (radialRadonTransform g_K x ω) ^ 2) volume.toSphere :=
    ((continuous_radialRadonTransform_omega g_K x).pow 2).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hU_mass : ∫ ω in U, radialRadonTransform g_K x ω ∂volume.toSphere = ν.real K_x := by
    have hsplit := integral_add_compl hU_meas hgK_int_sph
    have hUc : ∫ ω in Uᶜ, radialRadonTransform g_K x ω ∂volume.toSphere = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero hgK_zero
    rw [hUc, add_zero] at hsplit
    rw [hsplit, integral_radialRadonTransform_toSphere_eq g_K x,
      show (fun y : ℝ² ↦ g_K y) = mollifiedMeasureDensity ν_K ψ₀ ε from funext fun y ↦
        mollifiedSchwartz_apply .., integral_mollifiedMeasureDensity_eq_two ν_K ψ₀ hψ₀_int hε_pos]
    simp [ν_K, Measure.real]
  have hcs := cauchy_schwarz_restrict volume.toSphere U (measure_lt_top _ _)
    hgK_sq_sph.integrableOn hgK_int_sph.integrableOn
  rw [hU_mass] at hcs
  have hU_real : (volume : Measure ℝ²).toSphere.real U ≤ η := by
    rw [Measure.real, ← ENNReal.toReal_ofReal hη.le]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hr₀_lt.le
  have hL2_le : ∫ ω in U, (radialRadonTransform g_K x ω) ^ 2 ∂volume.toSphere ≤ F n x :=
    (setIntegral_le_integral hgK_sq_sph (ae_of_all _ fun _ ↦ sq_nonneg _)).trans
      (integral_mono hgK_sq_sph (((continuous_radialRadonTransform_omega g_all x).pow 2
        ).integrable_of_hasCompactSupport (.of_compactSpace _)) fun ω ↦ sq_le_sq'
        (by linarith [(hrad_le ω).1, (hrad_le ω).2]) (hrad_le ω).2)
  have hprod_le : (ν.real K_x) ^ 2 ≤ η * F n x := hcs.trans (mul_le_mul hU_real hL2_le
    (setIntegral_nonneg hU_meas fun _ _ ↦ sq_nonneg _) hη.le)
  by_contra! hlt
  have hM_lt : η * F n x < (ν.real K_x) ^ 2 := (mul_le_mul_of_nonneg_left hlt.le hη.le).trans_lt (by
    dsimp only [η]; rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith [sq_pos_of_pos hKx_real_pos])
  linarith

end SalemTruncationAndBorelExceptional

section UniformLineFourierBound

private lemma continuous_fourier_ofReal (g : 𝓢(ℝ², ℝ)) :
    Continuous (𝓕 fun x : ℝ² ↦ (g x : ℂ)) :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (innerSL ℝ).continuous₂ (g.postcompCLM Complex.ofRealCLM).integrable

private lemma continuous_one_add_abs_rpow (p : ℝ) : Continuous (fun t : ℝ ↦ (1 + |t|) ^ p) :=
  (continuous_const.add continuous_abs).rpow_const fun t ↦
    Or.inl (ne_of_gt (by positivity : (0 : ℝ) < 1 + |t|))

private lemma schwartz_line_abs_dom (Φ : 𝓢(ℝ², ℂ)) :
    ∃ B ≥ 0, ∀ (ω : 𝕊¹) (t : ℝ), ‖Φ (t • (ω : ℝ²))‖ ≤ B * (1 + |t|) ^ (-2 : ℝ) := by
  obtain ⟨C₂, _, hC₂⟩ := Φ.decay 2 0
  refine ⟨2 * (SchwartzMap.seminorm ℝ 0 0 Φ + C₂), by positivity, fun ω t ↦ ?_⟩
  set z := t • (ω : ℝ²)
  have hz_norm : ‖z‖ = |t| := by
    rw [norm_smul, Real.norm_eq_abs, mem_sphere_zero_iff_norm.mp ω.2, mul_one]
  have hz0 := Φ.norm_le_seminorm ℝ z
  have hz2 : ‖z‖ ^ 2 * ‖Φ z‖ ≤ C₂ := by simpa [norm_iteratedFDeriv_zero] using hC₂ z
  have h1z : (1 + |t|) ^ 2 ≤ 2 * (1 + ‖z‖ ^ 2) := by rw [hz_norm]; nlinarith [sq_nonneg (|t| - 1)]
  rw [show (-2 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg (by positivity), Real.rpow_natCast,
    inv_eq_one_div, mul_one_div, le_div_iff₀ (by positivity)]
  nlinarith [norm_nonneg (Φ z)]

private noncomputable def lineFourierIntegral (Φ : 𝓢(ℝ², ℂ)) (x : ℝ²) (ω : 𝕊¹) : ℂ :=
  ∫ t in Ioi (0 : ℝ), (𝐞 (-⟪x, t • (ω : ℝ²)⟫) : ℂ) * Φ (t • (ω : ℝ²))

private noncomputable def lineFourierEnergy (Φ : 𝓢(ℝ², ℂ)) (x : ℝ²) : ℝ :=
  ∫ ω : 𝕊¹, ‖lineFourierIntegral Φ x ω‖ ^ 2 ∂volume.toSphere

private lemma integrableOn_lineFourier (Φ : 𝓢(ℝ², ℂ)) (x : ℝ²) (ω : 𝕊¹) :
    IntegrableOn (fun t : ℝ ↦ (𝐞 (-⟪x, t • (ω : ℝ²)⟫) : ℂ) * Φ (t • (ω : ℝ²))) (Ioi 0) := by
  obtain ⟨B, _, hB⟩ := schwartz_line_abs_dom Φ
  exact ((integrable_one_add_abs_neg_rpow (p := 2) (by norm_num)).const_mul B).integrableOn.mono'
    (by fun_prop) ((ae_restrict_mem measurableSet_Ioi).mono fun t _ ↦ by
      rw [norm_mul, Circle.norm_coe, one_mul]; exact hB ω t)

private lemma integrable_of_continuous_closedBall {μ : Measure ℝ²} [IsFiniteMeasure μ]
    {R : ℝ} (hsupp : μ (closedBall (0 : ℝ²) R)ᶜ = 0) {f : ℝ² → ℝ} (hf : Continuous f) :
    Integrable f μ := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℝ²) R).exists_bound_of_continuousOn hf.continuousOn
  exact (integrable_const M).mono' hf.aestronglyMeasurable ((ae_iff.mpr hsupp).mono fun x ↦ hM x)

private lemma lineFourierIntegral_continuous_and_bounded (Φ : 𝓢(ℝ², ℂ)) :
    Continuous (fun p : ℝ² × 𝕊¹ ↦ lineFourierIntegral Φ p.1 p.2) ∧
    ∃ M₀ ≥ 0, ∀ x ω, ‖lineFourierIntegral Φ x ω‖ ≤ M₀ := by
  obtain ⟨B, hB0, hB⟩ := schwartz_line_abs_dom Φ
  have hdom : Integrable (fun t : ℝ ↦ B * (1 + |t|) ^ (-2 : ℝ)) :=
    (integrable_one_add_abs_neg_rpow (p := 2) (by norm_num)).const_mul B
  refine ⟨continuous_of_dominated (bound := fun t : ℝ ↦ B * (1 + |t|) ^ (-2 : ℝ))
      (fun p ↦ (by fun_prop : Continuous fun t : ℝ ↦
        (𝐞 (-⟪p.1, t • (p.2 : ℝ²)⟫) : ℂ) * Φ (t • (p.2 : ℝ²))).aestronglyMeasurable)
      (fun p ↦ (ae_restrict_mem measurableSet_Ioi).mono fun t _ ↦ by
        rw [norm_mul, Circle.norm_coe, one_mul]; exact hB p.2 t)
      hdom.integrableOn (ae_of_all _ fun _ ↦ by fun_prop),
    ∫ t : ℝ, B * (1 + |t|) ^ (-2 : ℝ),
    integral_nonneg fun _ ↦ mul_nonneg hB0 (Real.rpow_nonneg (by positivity) _), fun x ω ↦
      (norm_integral_le_integral_norm _).trans ((setIntegral_mono_on
        (integrableOn_lineFourier Φ x ω).norm hdom.integrableOn measurableSet_Ioi fun t _ ↦ by
          rw [norm_mul, Circle.norm_coe, one_mul]; exact hB ω t).trans (setIntegral_le_integral
        hdom (ae_of_all _ fun _ ↦ mul_nonneg hB0 (Real.rpow_nonneg (by positivity) _))))⟩

private lemma continuous_and_bounded_lineFourierEnergy (Φ : 𝓢(ℝ², ℂ)) :
    Continuous (lineFourierEnergy Φ) ∧ ∃ M ≥ 0, ∀ x : ℝ², lineFourierEnergy Φ x ≤ M := by
  obtain ⟨hH, M₀, _, hHb⟩ := lineFourierIntegral_continuous_and_bounded Φ
  refine ⟨continuous_of_dominated (bound := fun _ ↦ M₀ ^ 2)
      (fun _ ↦ ((hH.comp (continuous_const.prodMk continuous_id)).norm.pow 2).aestronglyMeasurable)
      (fun x ↦ ae_of_all _ fun ω ↦ (Real.norm_of_nonneg (sq_nonneg _)).symm ▸
        pow_le_pow_left₀ (norm_nonneg _) (hHb x ω) 2) (integrable_const _)
      (ae_of_all _ fun _ ↦ (hH.comp (continuous_id.prodMk continuous_const)).norm.pow 2),
    M₀ ^ 2 * (volume : Measure ℝ²).toSphere.real univ, by positivity, fun x ↦
      (integral_mono_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _) (integrable_const _)
        (ae_of_all _ fun ω ↦ pow_le_pow_left₀ (norm_nonneg _) (hHb x ω) 2)).trans_eq
        (by simp [smul_eq_mul, mul_comm])⟩

private lemma integrable_lineFourierEnergy (Φ : 𝓢(ℝ², ℂ)) (μ : Measure ℝ²) [IsFiniteMeasure μ] :
    Integrable (lineFourierEnergy Φ) μ := by
  obtain ⟨hc, M, _, hM⟩ := continuous_and_bounded_lineFourierEnergy Φ
  exact (integrable_const M).mono' hc.aestronglyMeasurable (ae_of_all _ fun x ↦
    (Real.norm_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)).symm ▸ hM x)

private lemma integrable_sphere_lineFourierIntegral_sq (Φ : 𝓢(ℝ², ℂ)) (x : ℝ²) :
    Integrable (fun ω : 𝕊¹ ↦ ‖lineFourierIntegral Φ x ω‖ ^ 2) volume.toSphere := by
  obtain ⟨hc, M, _, hM⟩ := lineFourierIntegral_continuous_and_bounded Φ
  exact (integrable_const (M ^ 2)).mono'
    ((hc.comp (continuous_const.prodMk continuous_id)).norm.pow 2).aestronglyMeasurable
    (ae_of_all _ fun ω ↦ (Real.norm_of_nonneg (sq_nonneg _)).symm ▸
      pow_le_pow_left₀ (norm_nonneg _) (hM x ω) 2)

private lemma integral_mollified_limit_le (μ : Measure ℝ²) [IsFiniteMeasure μ] (ψ₀ : 𝓢(ℝ², ℝ))
    (hψ₀_nonneg : ∀ u, 0 ≤ ψ₀ u) (hψ₀_int : ∫ u : ℝ², ψ₀ u = 1)
    {I : ℝ² → ℝ} (hI_cont : Continuous I) {M_I : ℝ} (hI_nonneg : ∀ x, 0 ≤ I x)
    (hI_bdd : ∀ x, I x ≤ M_I) {M : ℝ}
    (hbound : ∀ δ ∈ Ioc (0 : ℝ) 1, ∫ x : ℝ², I x * mollifiedMeasureDensity μ ψ₀ δ x ≤ M) :
    ∫ x : ℝ², I x ∂μ ≤ M := by
  let δ : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  have hrew (k : ℕ) : ∫ x : ℝ², I x * mollifiedMeasureDensity μ ψ₀ (δ k) x =
      ∫ y : ℝ², (∫ u : ℝ², ψ₀ u * I (y + δ k • u)) ∂μ := by
    have hδ : 0 < δ k := by positivity
    have hprod_I : Integrable (Function.uncurry fun x y : ℝ² ↦
        I x * ((δ k) ^ (-2 : ℝ) * ψ₀ ((δ k)⁻¹ • (x - y)))) (volume.prod μ) :=
      ((integrable_mollifiedMeasureDensity_prod_two μ ψ₀ hδ).norm.const_mul M_I).mono' (by fun_prop)
        (ae_of_all _ fun p ↦ by
          dsimp only [Function.uncurry]; rw [norm_mul, Real.norm_of_nonneg (hI_nonneg p.1)]
          exact mul_le_mul_of_nonneg_right (hI_bdd p.1) (norm_nonneg _))
    rw [show (∫ x : ℝ², I x * mollifiedMeasureDensity μ ψ₀ (δ k) x) =
        ∫ x : ℝ², ∫ y : ℝ², I x * ((δ k) ^ (-2 : ℝ) * ψ₀ ((δ k)⁻¹ • (x - y))) ∂μ from by
      congr 1 with x; rw [mollifiedMeasureDensity_def, ← integral_const_mul, ← integral_const_mul]
      congr 1 with y, integral_integral_swap hprod_I]
    congr 1 with y
    rw [show (fun x : ℝ² ↦ I x * ((δ k) ^ (-2 : ℝ) * ψ₀ ((δ k)⁻¹ • (x - y)))) =
        fun x ↦ (δ k) ^ (-2 : ℝ) * (I ((x - y) + y) * ψ₀ ((δ k)⁻¹ • (x - y))) from funext fun x ↦
          by rw [sub_add_cancel]; ring,
      integral_rescale_sub_two (fun z : ℝ² ↦ I (z + y) * ψ₀ ((δ k)⁻¹ • z)) y hδ]
    congr 1 with u; rw [smul_smul, inv_mul_cancel₀ hδ.ne', one_smul, add_comm, mul_comm]
  have hinner (y : ℝ²) :
      Tendsto (fun k : ℕ ↦ ∫ u : ℝ², ψ₀ u * I (y + δ k • u)) atTop (𝓝 (I y)) := by
    rw [show I y = ∫ u : ℝ², ψ₀ u * I y by rw [integral_mul_const, hψ₀_int, one_mul]]
    exact tendsto_integral_of_dominated_convergence (bound := fun u : ℝ² ↦ ψ₀ u * M_I)
      (fun k ↦ (by fun_prop : Continuous fun u : ℝ² ↦ ψ₀ u * I (y + δ k • u)).aestronglyMeasurable)
      (ψ₀.integrable.mul_const M_I) (fun k ↦ ae_of_all _ fun u ↦
        (Real.norm_of_nonneg (mul_nonneg (hψ₀_nonneg u) (hI_nonneg _))).symm ▸
          mul_le_mul_of_nonneg_left (hI_bdd _) (hψ₀_nonneg u))
      (ae_of_all _ fun u ↦ tendsto_const_nhds.mul (hI_cont.continuousAt.tendsto.comp (by
        simpa [δ] using (tendsto_const_nhds (x := y)).add
          ((tendsto_one_div_add_atTop_nhds_zero_nat : Tendsto δ atTop (𝓝 0)).smul_const u))))
  have houter : Tendsto (fun k : ℕ ↦ ∫ y : ℝ², (∫ u : ℝ², ψ₀ u * I (y + δ k • u)) ∂μ) atTop
      (𝓝 (∫ y : ℝ², I y ∂μ)) :=
    tendsto_integral_of_dominated_convergence (bound := fun _ : ℝ² ↦ M_I)
      (fun k ↦ (StronglyMeasurable.integral_prod_right (by fun_prop : Continuous fun p : ℝ² × ℝ² ↦
        ψ₀ p.2 * I (p.1 + δ k • p.2)).stronglyMeasurable).aestronglyMeasurable)
      (integrable_const M_I)
      (fun k ↦ ae_of_all _ fun y ↦ (Real.norm_of_nonneg (integral_nonneg fun u ↦
        mul_nonneg (hψ₀_nonneg u) (hI_nonneg _))).symm ▸ (integral_mono_of_nonneg
          (ae_of_all _ fun u ↦ mul_nonneg (hψ₀_nonneg u) (hI_nonneg _))
          (ψ₀.integrable.mul_const M_I) (ae_of_all _ fun u ↦
            mul_le_mul_of_nonneg_left (hI_bdd _) (hψ₀_nonneg u))).trans_eq
          (by rw [integral_mul_const, hψ₀_int, one_mul]))
      (ae_of_all _ hinner)
  exact le_of_tendsto houter (Eventually.of_forall fun k ↦ (hrew k).symm ▸
    hbound (δ k) ⟨by positivity, div_le_one_of_le₀ (by linarith) (by positivity)⟩)

private lemma integral_norm_fourier_mollified_line_sq {s s' : ℝ} (hs : 0 < s) (hss' : s < s')
    (hs' : s' < 2) {μ : Measure ℝ²} [IsFiniteMeasure μ] {C : ℝ≥0∞} (hF : IsFrostmanMeasure μ s' C ⊤)
    {R : ℝ} (hsupp : μ (closedBall (0 : ℝ²) R)ᶜ = 0)
    (ψ₀ : 𝓢(ℝ², ℝ)) (hψ₀_cs : HasCompactSupport (ψ₀ : _ → ℝ))
    (hψ₀_nonneg : ∀ u, 0 ≤ ψ₀ u) (hψ₀_int : ∫ u, ψ₀ u = 1) {δ : ℝ} (hδ : 0 < δ) :
    let g := mollifiedSchwartz μ hsupp ψ₀ hψ₀_cs hδ
    let G : 𝕊¹ × ℝ → ℝ := fun p ↦ ‖𝓕 (fun x ↦ (g x : ℂ)) (p.2 • (p.1 : ℝ²))‖ ^ 2 * |p.2| ^ (s - 1)
    Integrable G (volume.toSphere.prod volume) ∧
    ∫ p : 𝕊¹ × ℝ, G p ∂(volume.toSphere.prod volume) ≤
      2 * ∫ ξ : ℝ², ‖MeasureTheory.fourierMeasure μ ξ‖ ^ 2 * ‖ξ‖ ^ (s - 2) := by
  intro g G
  have hg_eq (x : ℝ²) : (g x : ℂ) = (mollifiedMeasureDensity μ ψ₀ δ x : ℂ) :=
    congrArg _ (mollifiedSchwartz_apply ..)
  obtain ⟨hRiesz_int, hRiesz_le⟩ := integral_norm_fourier_mollified_sq_mul_rpow_le
    hs hss' hs' hF ψ₀ hψ₀_nonneg hψ₀_int hδ
  let F_r : ℝ² → ℝ := fun ξ ↦
    ‖𝓕 (fun x : ℝ² ↦ (mollifiedMeasureDensity μ ψ₀ δ x : ℂ)) ξ‖ ^ 2 * ‖ξ‖ ^ (s - 2)
  have hpol_prod := integrable_polar_unitSphereProd_two hRiesz_int
  have hpol_eq := integral_polar_toSphere_two hRiesz_int
  have hG_pos_eq (ω : 𝕊¹) (u : ℝ) (hu : 0 < u) : G (ω, u) = u * F_r (u • (ω : ℝ²)) := by
    dsimp only [G, F_r]; simp_rw [hg_eq]
    rw [abs_of_pos hu, norm_smul, Real.norm_of_nonneg hu.le, mem_sphere_zero_iff_norm.mp ω.2,
      mul_one, show u ^ (s - 1) = u * u ^ (s - 2) by
        conv_lhs => rw [show s - 1 = 1 + (s - 2) by ring, Real.rpow_add hu, Real.rpow_one]]; ring
  have hG_meas : Measurable G :=
    (((continuous_fourier_ofReal g).comp (continuous_snd.smul
      (continuous_subtype_val.comp continuous_fst))).norm.pow 2).measurable.mul
      ((continuous_abs.comp continuous_snd).measurable.pow_const (s - 1))
  have hprod_rest : ((volume : Measure ℝ²).toSphere.prod volume).restrict (univ ×ˢ Ioi (0 : ℝ)) =
      volume.toSphere.prod (volume.restrict (Ioi 0)) := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  have hIoi_int : IntegrableOn G (univ ×ˢ Ioi (0 : ℝ)) (volume.toSphere.prod volume) := by
    rw [IntegrableOn, hprod_rest, MeasureTheory.integrable_prod_iff hG_meas.aestronglyMeasurable]
    rw [MeasureTheory.integrable_prod_iff hpol_prod.aestronglyMeasurable] at hpol_prod
    refine ⟨?_, hpol_prod.2.congr (ae_of_all _ fun ω ↦ ?_)⟩
    · filter_upwards [hpol_prod.1] with ω hω
      simp only [Measure.volumeIoiPow, ENNReal.ofReal, pow_one] at hω
      rw [integrable_withDensity_iff_integrable_smul measurable_subtype_coe.real_toNNReal] at hω
      exact (integrableOn_iff_comap_subtypeVal measurableSet_Ioi).mpr (hω.congr
        (ae_of_all _ fun u ↦ by dsimp only [Function.comp_def]; rw [NNReal.smul_def,
          Real.coe_toNNReal _ u.2.out.le, smul_eq_mul, hG_pos_eq ω u.1 u.2.out]))
    · simp only [Measure.volumeIoiPow, ENNReal.ofReal, pow_one]
      rw [integral_withDensity_eq_integral_smul (μ := (volume : Measure ℝ).comap Subtype.val)
          measurable_subtype_coe.real_toNNReal,
        integral_subtype_comap (α := ℝ) (s := Ioi (0 : ℝ)) (μ := volume) measurableSet_Ioi
          fun a : ℝ ↦ Real.toNNReal a • ‖F_r (a • (ω : ℝ²))‖,
        setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ by
          rw [NNReal.smul_def, Real.coe_toNNReal _ hu.out.le, smul_eq_mul,
            Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _)),
            ← hG_pos_eq ω u hu.out]]
      exact (setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ Real.norm_of_nonneg
        (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (abs_nonneg u) _))).symm
  let neg2 : 𝕊¹ × ℝ ≃ₜ 𝕊¹ × ℝ := (Homeomorph.refl _).prodCongr (Homeomorph.neg ℝ)
  have hmp : MeasurePreserving neg2 (volume.toSphere.prod volume) (volume.toSphere.prod volume) :=
    (MeasurePreserving.id _).prod
      (by simpa [Homeomorph.neg] using Measure.measurePreserving_neg (volume : Measure ℝ))
  have hpre : neg2 ⁻¹' (univ ×ˢ Iio (0 : ℝ)) = univ ×ˢ Ioi (0 : ℝ) := by ext ⟨_, _⟩; simp [neg2]
  have hG_comp (p : 𝕊¹ × ℝ) : G (neg2 p) = G p := by
    rcases p with ⟨ω, u⟩
    have hneg : 𝓕 (fun x : ℝ² ↦ (g x : ℂ)) ((-u) • (ω : ℝ²)) =
        star (𝓕 (fun x : ℝ² ↦ (g x : ℂ)) (u • (ω : ℝ²))) := by
      rw [neg_smul, Real.fourier_eq, Real.fourier_eq, Complex.star_def, ← integral_conj]
      congr 1 with x
      rw [Circle.smul_def, Circle.smul_def, smul_eq_mul, smul_eq_mul, map_mul, Complex.conj_ofReal,
        inner_neg_right, neg_neg, ← Circle.coe_inv_eq_conj, Real.fourierChar.map_neg_eq_inv,
        inv_inv]
    change ‖𝓕 (fun x : ℝ² ↦ (g x : ℂ)) ((-u) • (ω : ℝ²))‖ ^ 2 * |-u| ^ (s - 1) =
      ‖𝓕 (fun x : ℝ² ↦ (g x : ℂ)) (u • (ω : ℝ²))‖ ^ 2 * |u| ^ (s - 1)
    rw [hneg, norm_star, abs_neg]
  have hIio_int : IntegrableOn G (univ ×ˢ Iio (0 : ℝ)) (volume.toSphere.prod volume) := by
    have heqv := hmp.integrableOn_comp_preimage neg2.measurableEmbedding
      (f := G) (s := univ ×ˢ Iio (0 : ℝ))
    rw [hpre, show G ∘ neg2 = G from funext hG_comp] at heqv; exact heqv.mp hIoi_int
  have hIoi_val : ∫ p in univ ×ˢ Ioi (0 : ℝ), G p ∂(volume.toSphere.prod volume) =
      ∫ ξ : ℝ², F_r ξ := by
    rw [hprod_rest, MeasureTheory.integral_prod _ (hprod_rest ▸ hIoi_int), hpol_eq]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ setIntegral_congr_fun measurableSet_Ioi
      fun u hu ↦ by rw [hG_pos_eq ω u hu.out, smul_eq_mul])
  have hIio_val : ∫ p in univ ×ˢ Iio (0 : ℝ), G p ∂(volume.toSphere.prod volume) =
      ∫ ξ : ℝ², F_r ξ := by
    have hcomp := (hmp.restrict_preimage_emb neg2.measurableEmbedding
      (univ ×ˢ Iio (0 : ℝ))).integral_comp neg2.measurableEmbedding G
    simp_rw [hpre, hG_comp] at hcomp; rw [← hcomp, hIoi_val]
  have huniv_ae : ((univ : Set 𝕊¹) ×ˢ Iio (0 : ℝ)) ∪ ((univ : Set 𝕊¹) ×ˢ Ioi (0 : ℝ)) =ᵐ[
      (volume : Measure ℝ²).toSphere.prod volume] univ := by
    rw [show ((univ : Set 𝕊¹) ×ˢ Iio (0 : ℝ)) ∪ ((univ : Set 𝕊¹) ×ˢ Ioi (0 : ℝ)) =
        ((univ : Set 𝕊¹) ×ˢ ({0} : Set ℝ))ᶜ by ext ⟨_, _⟩; simp [lt_or_lt_iff_ne], ae_eq_univ]
    simp [Measure.prod_prod]
  refine ⟨integrableOn_univ.mp ((hIio_int.union hIoi_int).congr_set_ae huniv_ae.symm), ?_⟩
  rw [← setIntegral_univ, ← setIntegral_congr_set huniv_ae,
    setIntegral_union (disjoint_left.mpr fun ⟨_, _⟩ h1 h2 ↦ (lt_trans h1.2 h2.2).false)
      (MeasurableSet.univ.prod measurableSet_Ioi) hIio_int hIoi_int, hIio_val, hIoi_val, ← two_mul]
  exact mul_le_mul_of_nonneg_left hRiesz_le zero_le_two

private lemma lineFourier_mollified_omega_le {α' C' Bg_bdd K_conv : ℝ} (hα'1 : 1 < α')
    (hC' : 0 ≤ C') {g : 𝓢(ℝ², ℝ)} (hg_nonneg : ∀ x, 0 ≤ g x)
    (hFg_bdd : ∀ ξ : ℝ², ‖𝓕 (fun x ↦ (g x : ℂ)) ξ‖ ≤ Bg_bdd) {Φ : 𝓢(ℝ², ℂ)}
    (hΦ_dec : ∀ ξ : ℝ², ‖Φ ξ‖ ≤ C' * (1 + ‖ξ‖) ^ (-α' / 2))
    {C₀ : ℝ → ℝ} (hC₀_meas : StronglyMeasurable C₀) (hC₀_pt : ∀ u, C₀ u ≤ K_conv)
    (hC₀_eq : ∀ u : ℝ,
      C₀ u = ∫ v : ℝ, (C' * (1 + |v|) ^ (-α' / 2)) * (C' * (1 + |u - v|) ^ (-α' / 2)))
    (ω : 𝕊¹) :
    ∫ x : ℝ², ‖lineFourierIntegral Φ x ω‖ ^ 2 * g x ≤
      ∫ u : ℝ, ‖𝓕 (fun x : ℝ² ↦ (g x : ℂ)) (u • (ω : ℝ²))‖ * C₀ u := by
  let g_ℂ : ℝ² → ℂ := fun x ↦ (g x : ℂ)
  have hFg_cont : Continuous (𝓕 g_ℂ) := continuous_fourier_ofReal g
  have hL_int : Integrable (fun t : ℝ ↦ Φ (t • (ω : ℝ²))) := by
    obtain ⟨B, _, hB⟩ := schwartz_line_abs_dom Φ
    exact ((integrable_one_add_abs_neg_rpow (p := 2) (by norm_num)).const_mul B).mono'
      (by fun_prop) (ae_of_all _ fun t ↦ hB ω t)
  let μ₂ : Measure (ℝ × ℝ) := (volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))
  let K_ω : ℝ² → ℝ × ℝ → ℂ := fun x p ↦ (g x : ℂ) *
    ((𝐞 (-⟪x, (p.1 - p.2) • (ω : ℝ²)⟫) : ℂ) * (Φ (p.1 • (ω : ℝ²)) * star (Φ (p.2 • (ω : ℝ²)))))
  have hK_int : Integrable (Function.uncurry K_ω) (volume.prod μ₂) :=
    (g.integrable.abs.mul_prod (hL_int.norm.integrableOn.mul_prod hL_int.norm.integrableOn)).mono'
      (by fun_prop) (ae_of_all _ fun ⟨x, p⟩ ↦ by
        simp only [Function.uncurry_apply_pair, K_ω, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          Circle.norm_coe, one_mul, norm_star]; rfl)
  have hC_eq : ((∫ x : ℝ², ‖lineFourierIntegral Φ x ω‖ ^ 2 * g x : ℝ) : ℂ) =
      ∫ p : ℝ × ℝ, 𝓕 g_ℂ ((p.1 - p.2) • (ω : ℝ²)) *
        (Φ (p.1 • (ω : ℝ²)) * star (Φ (p.2 • (ω : ℝ²)))) ∂μ₂ := by
    have hid2 (x : ℝ²) :
        (g x : ℂ) * (lineFourierIntegral Φ x ω * star (lineFourierIntegral Φ x ω)) =
          ∫ p : ℝ × ℝ, K_ω x p ∂μ₂ := by
      have hconj : star (lineFourierIntegral Φ x ω) =
          ∫ t₂ in Ioi (0 : ℝ), (𝐞 (⟪x, t₂ • (ω : ℝ²)⟫) : ℂ) * star (Φ (t₂ • (ω : ℝ²))) := by
        rw [lineFourierIntegral, Complex.star_def, ← integral_conj]; congr 1 with t₂
        rw [map_mul, ← Circle.coe_inv_eq_conj, Real.fourierChar.map_neg_eq_inv, inv_inv]
      rw [hconj, lineFourierIntegral, ← MeasureTheory.integral_prod_mul, ← integral_const_mul]
      congr 1 with p
      have hchar : (𝐞 (-⟪x, p.1 • (ω : ℝ²)⟫) : ℂ) * (𝐞 (⟪x, p.2 • (ω : ℝ²)⟫) : ℂ) =
          (𝐞 (-⟪x, (p.1 - p.2) • (ω : ℝ²)⟫) : ℂ) := by
        rw [← Circle.coe_mul, ← Real.fourierChar.map_add_eq_mul,
          show -⟪x, p.1 • (ω : ℝ²)⟫ + ⟪x, p.2 • (ω : ℝ²)⟫ = -⟪x, (p.1 - p.2) • (ω : ℝ²)⟫ by
            rw [sub_smul, inner_sub_right]; ring]
      dsimp only [K_ω]; rw [← hchar]; ring
    rw [show ((∫ x : ℝ², ‖lineFourierIntegral Φ x ω‖ ^ 2 * g x : ℝ) : ℂ) =
        ∫ x : ℝ², (g x : ℂ) * (lineFourierIntegral Φ x ω * star (lineFourierIntegral Φ x ω)) from by
      rw [← integral_complex_ofReal]; congr 1 with x
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_mul,
        Complex.ofReal_pow, mul_comm], funext hid2, integral_integral_swap hK_int]
    congr 1 with p
    rw [Real.fourier_eq, ← integral_mul_const]
    congr 1 with x
    rw [Circle.smul_def, smul_eq_mul]; dsimp only [K_ω, g_ℂ]; ring
  have hnorm_le : ∫ x : ℝ², ‖lineFourierIntegral Φ x ω‖ ^ 2 * g x ≤
      ∫ p : ℝ × ℝ, ‖𝓕 g_ℂ ((p.1 - p.2) • (ω : ℝ²))‖ *
        (‖Φ (p.1 • (ω : ℝ²))‖ * ‖Φ (p.2 • (ω : ℝ²))‖) ∂μ₂ := by
    rw [← Real.norm_of_nonneg (integral_nonneg fun x ↦ mul_nonneg (sq_nonneg _) (hg_nonneg x)),
      ← Complex.norm_real, hC_eq]
    exact (norm_integral_le_integral_norm _).trans_eq
      (by congr 1 with p; rw [norm_mul, norm_mul, norm_star])
  have hQ_int : Integrable (fun p : ℝ × ℝ ↦
      ‖𝓕 g_ℂ ((p.1 - p.2) • (ω : ℝ²))‖ * (‖Φ (p.1 • (ω : ℝ²))‖ * ‖Φ (p.2 • (ω : ℝ²))‖))
      (volume.prod volume) :=
    ((hL_int.norm.mul_prod hL_int.norm).const_mul Bg_bdd).mono' (by fun_prop)
      (ae_of_all _ fun p ↦ by
        rw [Real.norm_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_right (hFg_bdd _) (by positivity))
  have hfull_le : ∫ p : ℝ × ℝ, ‖𝓕 g_ℂ ((p.1 - p.2) • (ω : ℝ²))‖ *
        (‖Φ (p.1 • (ω : ℝ²))‖ * ‖Φ (p.2 • (ω : ℝ²))‖) ∂μ₂ ≤
      ∫ p : ℝ × ℝ, ‖𝓕 g_ℂ ((p.1 - p.2) • (ω : ℝ²))‖ *
        (‖Φ (p.1 • (ω : ℝ²))‖ * ‖Φ (p.2 • (ω : ℝ²))‖) := by
    rw [show μ₂ = (volume.prod volume).restrict (Ioi 0 ×ˢ Ioi 0) from Measure.prod_restrict _ _]
    exact setIntegral_le_integral hQ_int (ae_of_all _ fun _ ↦ by positivity)
  have hshear : ∫ p : ℝ × ℝ, ‖𝓕 g_ℂ ((p.1 - p.2) • (ω : ℝ²))‖ *
        (‖Φ (p.1 • (ω : ℝ²))‖ * ‖Φ (p.2 • (ω : ℝ²))‖) =
      ∫ u : ℝ, ‖𝓕 g_ℂ (u • (ω : ℝ²))‖ *
        (∫ v : ℝ, ‖Φ (v • (ω : ℝ²))‖ * ‖Φ ((v - u) • (ω : ℝ²))‖) := by
    have hP : Integrable (fun p : ℝ × ℝ ↦
        ‖Φ (p.1 • (ω : ℝ²))‖ * ‖Φ ((p.1 - p.2) • (ω : ℝ²))‖) (volume.prod volume) := by
      rw [integrable_prod_iff (by fun_prop)]
      refine ⟨ae_of_all _ fun v ↦ by simpa using (hL_int.norm.comp_sub_left v).const_mul _, ?_⟩
      rw [show (fun v : ℝ ↦ ∫ t₂ : ℝ, ‖‖Φ (v • (ω : ℝ²))‖ * ‖Φ ((v - t₂) • (ω : ℝ²))‖‖) =
          fun v ↦ ‖Φ (v • (ω : ℝ²))‖ * ∫ t : ℝ, ‖Φ (t • (ω : ℝ²))‖ from funext fun v ↦ by
        simp_rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)),
          integral_const_mul, integral_sub_left_eq_self (fun t : ℝ ↦ ‖Φ (t • (ω : ℝ²))‖) volume v]]
      exact hL_int.norm.mul_const _
    have hswap_uv : Integrable (fun p : ℝ × ℝ ↦ ‖𝓕 g_ℂ (p.2 • (ω : ℝ²))‖ *
        (‖Φ (p.1 • (ω : ℝ²))‖ * ‖Φ ((p.1 - p.2) • (ω : ℝ²))‖)) (volume.prod volume) :=
      (hP.const_mul Bg_bdd).mono' (by fun_prop) (ae_of_all _ fun p ↦ by
        rw [Real.norm_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_right (hFg_bdd _) (by positivity))
    rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl,
      MeasureTheory.integral_prod _ hQ_int,
      show (∫ v : ℝ, ∫ t₂ : ℝ, ‖𝓕 g_ℂ ((v - t₂) • (ω : ℝ²))‖ *
          (‖Φ (v • (ω : ℝ²))‖ * ‖Φ (t₂ • (ω : ℝ²))‖)) =
        ∫ v : ℝ, ∫ u : ℝ, ‖𝓕 g_ℂ (u • (ω : ℝ²))‖ *
          (‖Φ (v • (ω : ℝ²))‖ * ‖Φ ((v - u) • (ω : ℝ²))‖) from by
        congr 1 with v
        simpa [sub_sub_cancel] using (integral_sub_left_eq_self (fun t₂ : ℝ ↦
          ‖𝓕 g_ℂ ((v - t₂) • (ω : ℝ²))‖ *
            (‖Φ (v • (ω : ℝ²))‖ * ‖Φ (t₂ • (ω : ℝ²))‖)) volume v).symm,
      integral_integral_swap hswap_uv]
    congr 1 with u; rw [integral_const_mul]
  obtain ⟨Bg, hBg0, hBg⟩ := schwartz_line_abs_dom (𝓕 (g.postcompCLM Complex.ofRealCLM))
  have hC₀_nn (u : ℝ) : 0 ≤ C₀ u := (hC₀_eq u).symm ▸ integral_nonneg fun _ ↦ by positivity
  have hC₀_dom (u : ℝ) : ∫ v : ℝ, ‖Φ (v • (ω : ℝ²))‖ * ‖Φ ((v - u) • (ω : ℝ²))‖ ≤ C₀ u := by
    rw [hC₀_eq u]; have hω : ‖(ω : ℝ²)‖ = 1 := mem_sphere_zero_iff_norm.mp ω.2
    have hf0_prod : Integrable (fun v : ℝ ↦
        (C' * (1 + |v|) ^ (-α' / 2)) * (C' * (1 + |u - v|) ^ (-α' / 2))) := by
      have hcp : Continuous (fun v : ℝ ↦
          (C' * (1 + |v|) ^ (-α' / 2)) * (C' * (1 + |u - v|) ^ (-α' / 2))) :=
        (continuous_const.mul (continuous_one_add_abs_rpow _)).mul
          (continuous_const.mul ((continuous_one_add_abs_rpow _).comp
            (continuous_const.sub continuous_id)))
      refine (((integrable_one_add_abs_neg_rpow hα'1).add
        ((integrable_one_add_abs_neg_rpow hα'1).comp_sub_left u)).const_mul (C' ^ 2 / 2)).mono'
        hcp.aestronglyMeasurable (ae_of_all _ fun v ↦ ?_)
      rw [Real.norm_of_nonneg (by positivity)]
      have hsq (t : ℝ) : ((1 + |t|) ^ (-α' / 2)) ^ 2 = (1 + |t|) ^ (-α') := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]; congr 1; ring
      have ham := two_mul_le_add_sq ((1 + |v|) ^ (-α' / 2)) ((1 + |u - v|) ^ (-α' / 2))
      rw [hsq v, hsq (u - v)] at ham
      exact (show (C' * (1 + |v|) ^ (-α' / 2)) * (C' * (1 + |u - v|) ^ (-α' / 2)) =
        C' ^ 2 / 2 * (2 * (1 + |v|) ^ (-α' / 2) * (1 + |u - v|) ^ (-α' / 2)) by ring).trans_le
        (mul_le_mul_of_nonneg_left ham (by positivity))
    have hLHS_v : Integrable (fun v : ℝ ↦ ‖Φ (v • (ω : ℝ²))‖ * ‖Φ ((v - u) • (ω : ℝ²))‖) :=
      (hL_int.norm.mul_const (SchwartzMap.seminorm ℝ 0 0 Φ)).mono' (by fun_prop)
        (ae_of_all _ fun v ↦ by
          rw [Real.norm_of_nonneg (by positivity)]
          exact mul_le_mul_of_nonneg_left (Φ.norm_le_seminorm ℝ _) (norm_nonneg _))
    exact integral_mono hLHS_v hf0_prod fun v ↦ mul_le_mul
      ((hΦ_dec _).trans_eq (by simp [norm_smul, hω]))
      ((hΦ_dec _).trans_eq (by simp [norm_smul, hω, abs_sub_comm])) (norm_nonneg _) (by positivity)
  have hint_rhs : Integrable (fun u : ℝ ↦ ‖𝓕 g_ℂ (u • (ω : ℝ²))‖ * C₀ u) :=
    ((integrable_one_add_abs_neg_rpow (p := 2) (by norm_num)).const_mul (Bg * K_conv)).mono'
      ((hFg_cont.comp (continuous_id.smul continuous_const)).norm.aestronglyMeasurable.mul
        hC₀_meas.aestronglyMeasurable)
      (ae_of_all _ fun u ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (hC₀_nn u))]
        exact (mul_le_mul (hBg ω u) (hC₀_pt u) (hC₀_nn u)
          (mul_nonneg hBg0 (Real.rpow_nonneg (by positivity) _))).trans_eq (by ring))
  have hint_lhs : Integrable (fun u : ℝ ↦ ‖𝓕 g_ℂ (u • (ω : ℝ²))‖ *
      (∫ v : ℝ, ‖Φ (v • (ω : ℝ²))‖ * ‖Φ ((v - u) • (ω : ℝ²))‖)) :=
    hint_rhs.mono'
      ((hFg_cont.comp (continuous_id.smul continuous_const)).norm.aestronglyMeasurable.mul
        (StronglyMeasurable.integral_prod_right (by fun_prop)).aestronglyMeasurable)
      (ae_of_all _ fun u ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _)
          (integral_nonneg fun _ ↦ by positivity))]
        exact mul_le_mul_of_nonneg_left (hC₀_dom u) (norm_nonneg _))
  exact hnorm_le.trans (hfull_le.trans (hshear ▸ integral_mono hint_lhs hint_rhs fun u ↦
    mul_le_mul_of_nonneg_left (hC₀_dom u) (norm_nonneg _)))

private lemma uniform_salem_line_fourier_bound {α' s s' C' : ℝ} (hα'1 : 1 < α') (hα'2 : α' < 2)
    (hs0 : 0 < s) (hss' : s < s') (hs'2 : s' < 2) (hα's : 4 < 2 * α' + s) (hC' : 0 ≤ C')
    (μ : Measure ℝ²) [IsFiniteMeasure μ] {C_μ : ℝ≥0∞} (hF : IsFrostmanMeasure μ s' C_μ ⊤)
    {R : ℝ} (hsupp : μ (closedBall (0 : ℝ²) R)ᶜ = 0)
    (ψ₀ : 𝓢(ℝ², ℝ)) (hψ₀_cs : HasCompactSupport (ψ₀ : _ → ℝ))
    (hψ₀_nonneg : ∀ u, 0 ≤ ψ₀ u) (hψ₀_int : ∫ u, ψ₀ u = 1) :
    ∃ M ≥ 0, ∀ (Φ : 𝓢(ℝ², ℂ)), (∀ ξ : ℝ², ‖Φ ξ‖ ≤ C' * (1 + ‖ξ‖) ^ (-α' / 2)) →
      ∫ x : ℝ², lineFourierEnergy Φ x ∂μ ≤ M := by
  obtain ⟨M_conv, _, hM_conv⟩ :=
    integral_conv1d_sq_mul_rpow_le hα'1 hα'2 hs0 (lt_trans hss' hs'2) hα's hC'
  obtain ⟨K_conv, hK_conv0, hK_conv⟩ := norm_conv1d_le_of_decay hα'1 hα'2 hC'
  let f₀ : ℝ → ℂ := fun t ↦ ((C' * (1 + |t|) ^ (-α' / 2) : ℝ) : ℂ)
  let C₀ : ℝ → ℝ := fun u ↦ ‖∫ v : ℝ, f₀ v * f₀ (u - v)‖
  have hf₀_cont : Continuous f₀ :=
    Complex.continuous_ofReal.comp (continuous_const.mul (continuous_one_add_abs_rpow _))
  have hf₀_dec (t : ℝ) : ‖f₀ t‖ ≤ C' * (1 + |t|) ^ (-α' / 2) := by
    dsimp only [f₀]
    rw [Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg hC' (Real.rpow_nonneg (by positivity) _))]
  obtain ⟨hC₀_int, hC₀_le⟩ := hM_conv f₀ f₀ hf₀_cont hf₀_cont hf₀_dec hf₀_dec
  have hC₀_pt (u : ℝ) : C₀ u ≤ K_conv :=
    (hK_conv f₀ f₀ hf₀_cont hf₀_cont hf₀_dec hf₀_dec u).trans
      ((mul_le_mul_of_nonneg_left (Real.rpow_le_one_of_one_le_of_nonpos
        (by linarith [abs_nonneg u]) (by linarith)) hK_conv0).trans_eq (mul_one _))
  have hC₀_meas : StronglyMeasurable C₀ :=
    (StronglyMeasurable.integral_prod_right ((hf₀_cont.comp continuous_snd).mul
      (hf₀_cont.comp (continuous_fst.sub continuous_snd))).stronglyMeasurable).norm
  have hC₀_eq (u : ℝ) :
      C₀ u = ∫ v : ℝ, (C' * (1 + |v|) ^ (-α' / 2)) * (C' * (1 + |u - v|) ^ (-α' / 2)) := by
    dsimp only [C₀]
    rw [show (fun v : ℝ ↦ f₀ v * f₀ (u - v)) = fun v : ℝ ↦
        (((C' * (1 + |v|) ^ (-α' / 2)) * (C' * (1 + |u - v|) ^ (-α' / 2)) : ℝ) : ℂ) from by
      ext v; simp [f₀, Complex.ofReal_mul], integral_complex_ofReal, Complex.norm_real,
      Real.norm_of_nonneg (integral_nonneg fun _ ↦ by positivity)]
  let E_riesz : ℝ := ∫ ξ : ℝ², ‖MeasureTheory.fourierMeasure μ ξ‖ ^ 2 * ‖ξ‖ ^ (s - 2)
  have hE_riesz : 0 ≤ E_riesz := integral_nonneg fun _ ↦
    mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _)
  let M_unif : ℝ := Real.sqrt ((2 * E_riesz) * ((volume : Measure ℝ²).toSphere.real univ * M_conv))
  refine ⟨M_unif, Real.sqrt_nonneg _, fun Φ hΦ_dec ↦ ?_⟩
  obtain ⟨hE_cont, _, _, hI_bdd⟩ := continuous_and_bounded_lineFourierEnergy Φ
  obtain ⟨_, M₀, _, hH_bdd⟩ := lineFourierIntegral_continuous_and_bounded Φ
  refine integral_mollified_limit_le μ ψ₀ hψ₀_nonneg hψ₀_int hE_cont
    (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) hI_bdd fun δ hδ ↦ ?_
  let g := mollifiedSchwartz μ hsupp ψ₀ hψ₀_cs hδ.1
  let g_ℂ : ℝ² → ℂ := fun x ↦ (g x : ℂ)
  have hg_eq (x : ℝ²) : mollifiedMeasureDensity μ ψ₀ δ x = g x :=
    (mollifiedSchwartz_apply μ hsupp ψ₀ hψ₀_cs hδ.1 x).symm
  have hg_nonneg (x : ℝ²) : 0 ≤ g x := by
    rw [← hg_eq x, mollifiedMeasureDensity_def]
    exact mul_nonneg (Real.rpow_nonneg hδ.1.le _) (integral_nonneg fun _ ↦ hψ₀_nonneg _)
  have hFg_cont : Continuous (𝓕 g_ℂ) := continuous_fourier_ofReal g
  have hFg_bdd (ξ : ℝ²) : ‖𝓕 g_ℂ ξ‖ ≤ μ.real univ := by
    rw [show g_ℂ = fun x ↦ (mollifiedMeasureDensity μ ψ₀ δ x : ℂ) from
      funext fun x ↦ by rw [hg_eq x]]
    exact (norm_fourier_mollifiedMeasureDensity_le μ ψ₀ hψ₀_nonneg hψ₀_int hδ.1 ξ).trans
      (MeasureTheory.norm_fourierMeasure_le μ ξ)
  have hprod_int : Integrable (fun p : ℝ² × 𝕊¹ ↦
      ‖lineFourierIntegral Φ p.1 p.2‖ ^ 2 * g p.1) (volume.prod volume.toSphere) :=
    ((g.integrable.norm.const_mul (M₀ ^ 2)).mul_prod (integrable_const (1 : ℝ))).mono'
      (by fun_prop) (ae_of_all _ fun p ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hg_nonneg _)),
          Real.norm_of_nonneg (hg_nonneg p.1), mul_one]
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (norm_nonneg _) (hH_bdd p.1 p.2) 2) (hg_nonneg p.1))
  have hswap_ω : ∫ x : ℝ², lineFourierEnergy Φ x * mollifiedMeasureDensity μ ψ₀ δ x =
      ∫ ω : 𝕊¹, (∫ x : ℝ², ‖lineFourierIntegral Φ x ω‖ ^ 2 * g x) ∂volume.toSphere := by
    rw [show ∫ x : ℝ², lineFourierEnergy Φ x * mollifiedMeasureDensity μ ψ₀ δ x =
        ∫ x : ℝ², ∫ ω : 𝕊¹, ‖lineFourierIntegral Φ x ω‖ ^ 2 * g x ∂volume.toSphere by
      congr 1 with x; rw [hg_eq x, lineFourierEnergy, ← integral_mul_const],
      integral_integral_swap hprod_int]
  have hω_bound :=
    lineFourier_mollified_omega_le hα'1 hC' hg_nonneg hFg_bdd hΦ_dec hC₀_meas hC₀_pt hC₀_eq
  let f_cs : 𝕊¹ × ℝ → ℝ := fun p ↦ ‖𝓕 g_ℂ (p.2 • (p.1 : ℝ²))‖ * |p.2| ^ ((s - 1) / 2)
  let h_cs : 𝕊¹ × ℝ → ℝ := fun p ↦ C₀ p.2 * |p.2| ^ ((1 - s) / 2)
  obtain ⟨hf2_int, hf2_le⟩ := integral_norm_fourier_mollified_line_sq
    hs0 hss' hs'2 hF hsupp ψ₀ hψ₀_cs hψ₀_nonneg hψ₀_int hδ.1
  have hf2_eq : (fun p : 𝕊¹ × ℝ ↦ f_cs p ^ 2) =
      fun p ↦ ‖𝓕 g_ℂ (p.2 • (p.1 : ℝ²))‖ ^ 2 * |p.2| ^ (s - 1) := funext fun p ↦ by
    dsimp only [f_cs]
    rw [mul_pow, ← Real.rpow_natCast (|p.2| ^ ((s - 1) / 2)) 2, ← Real.rpow_mul (abs_nonneg _)]
    congr 2; ring
  have hh2_eq : (fun p : 𝕊¹ × ℝ ↦ h_cs p ^ 2) = fun p ↦ C₀ p.2 ^ 2 * |p.2| ^ (1 - s) :=
    funext fun p ↦ by
      dsimp only [h_cs]
      rw [mul_pow, ← Real.rpow_natCast (|p.2| ^ ((1 - s) / 2)) 2, ← Real.rpow_mul (abs_nonneg _)]
      congr 2; ring
  have hh2_int : Integrable (fun p : 𝕊¹ × ℝ ↦ h_cs p ^ 2) (volume.toSphere.prod volume) := by
    rw [hh2_eq]; simpa only [one_mul] using (integrable_const (1 : ℝ)).mul_prod hC₀_int
  have hh2_le : ∫ p : 𝕊¹ × ℝ, h_cs p ^ 2 ∂(volume.toSphere.prod volume) ≤
      (volume : Measure ℝ²).toSphere.real univ * M_conv := by
    rw [hh2_eq, show ∫ p : 𝕊¹ × ℝ, C₀ p.2 ^ 2 * |p.2| ^ (1 - s) ∂(volume.toSphere.prod volume) =
        (volume : Measure ℝ²).toSphere.real univ * ∫ u : ℝ, C₀ u ^ 2 * |u| ^ (1 - s) from by
      simpa only [integral_const, smul_eq_mul, mul_one, one_mul] using
        MeasureTheory.integral_prod_mul (μ := (volume : Measure ℝ²).toSphere)
          (ν := (volume : Measure ℝ)) (fun _ ↦ (1 : ℝ)) (fun u ↦ C₀ u ^ 2 * |u| ^ (1 - s))]
    exact mul_le_mul_of_nonneg_left hC₀_le measureReal_nonneg
  have hf2_int' : Integrable (fun p : 𝕊¹ × ℝ ↦ f_cs p ^ 2) (volume.toSphere.prod volume) :=
    hf2_eq ▸ hf2_int
  have hfh_int : Integrable (fun p : 𝕊¹ × ℝ ↦ f_cs p * h_cs p) (volume.toSphere.prod volume) :=
    ((hf2_int'.add hh2_int).div_const 2).mono'
      (((((hFg_cont.comp (continuous_snd.smul
        (continuous_subtype_val.comp continuous_fst))).norm.measurable).mul
        ((continuous_abs.comp continuous_snd).measurable.pow_const _)).mul
        ((hC₀_meas.measurable.comp measurable_snd).mul
          ((continuous_abs.comp continuous_snd).measurable.pow_const _))).aestronglyMeasurable)
      (ae_of_all _ fun p ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (norm_nonneg _)
          (Real.rpow_nonneg (abs_nonneg _) _)) (mul_nonneg (norm_nonneg _)
          (Real.rpow_nonneg (abs_nonneg _) _)))]
        dsimp only [Pi.add_apply]; linarith [two_mul_le_add_sq (f_cs p) (h_cs p)])
  have hae : ∀ᵐ p : 𝕊¹ × ℝ ∂(volume.toSphere.prod volume),
      f_cs p * h_cs p = ‖𝓕 g_ℂ (p.2 • (p.1 : ℝ²))‖ * C₀ p.2 := by
    have hne0 : ∀ᵐ p : 𝕊¹ × ℝ ∂((volume : Measure ℝ²).toSphere.prod volume), p.2 ≠ 0 := by
      rw [ae_iff, show {x : 𝕊¹ × ℝ | ¬x.2 ≠ 0} = (univ : Set 𝕊¹) ×ˢ ({0} : Set ℝ) by
        ext ⟨_, _⟩; simp]
      simp [Measure.prod_prod]
    filter_upwards [hne0] with p hp
    dsimp only [f_cs, h_cs]; rw [mul_mul_mul_comm, ← Real.rpow_add (abs_pos.mpr hp),
      show (s - 1) / 2 + (1 - s) / 2 = 0 by ring, Real.rpow_zero, mul_one]
  have hint_RHS : Integrable (fun p : 𝕊¹ × ℝ ↦ ‖𝓕 g_ℂ (p.2 • (p.1 : ℝ²))‖ * C₀ p.2)
      (volume.toSphere.prod volume) := hfh_int.congr hae
  have hprod_le : (∫ ω : 𝕊¹, (∫ u : ℝ, ‖𝓕 g_ℂ (u • (ω : ℝ²))‖ * C₀ u) ∂volume.toSphere) ^ 2 ≤
      (2 * E_riesz) * ((volume : Measure ℝ²).toSphere.real univ * M_conv) := by
    rw [← MeasureTheory.integral_prod _ hint_RHS, ← integral_congr_ae hae]
    exact (integral_mul_sq_le_mul (volume.toSphere.prod volume) hf2_int' hh2_int hfh_int).trans
      (mul_le_mul (hf2_eq ▸ hf2_le) hh2_le (integral_nonneg fun _ ↦ sq_nonneg _)
        (mul_nonneg zero_le_two hE_riesz))
  rw [hswap_ω]
  exact (integral_mono hprod_int.integral_prod_right hint_RHS.integral_prod_left hω_bound).trans
    ((Real.sqrt_sq (integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ by positivity)).symm.trans_le
      (Real.sqrt_le_sqrt hprod_le))

end UniformLineFourierBound

section MainTheorems

private noncomputable def negFourierSchwartz (h : 𝓢(ℝ², ℝ)) : 𝓢(ℝ², ℂ) :=
  SchwartzMap.compCLMOfAntilipschitz ℝ (-ContinuousLinearMap.id ℝ ℝ²).hasTemperateGrowth
    (fun x y ↦ by rw [ENNReal.coe_one, one_mul]; simp [edist_neg_neg])
    (𝓕 (h.postcompCLM Complex.ofRealCLM))

private lemma negFourierSchwartz_apply (h : 𝓢(ℝ², ℝ)) (ξ : ℝ²) :
    negFourierSchwartz h ξ = 𝓕 (fun z : ℝ² ↦ (h z : ℂ)) (-ξ) := rfl

private lemma fourier_reflectTranslate_eq (h : 𝓢(ℝ², ℝ)) (x ξ : ℝ²) :
    𝓕 (fun y : ℝ² ↦ (h (x - y) : ℂ)) ξ = (𝐞 (-⟪x, ξ⟫) : ℂ) * negFourierSchwartz h ξ := by
  rw [Real.fourier_eq, negFourierSchwartz_apply, Real.fourier_eq, ← integral_const_mul,
    ← integral_sub_left_eq_self (fun z : ℝ² ↦
      (𝐞 (-⟪x, ξ⟫) : ℂ) * (𝐞 (-⟪z, -ξ⟫) • (h z : ℂ))) volume x]
  congr 1 with y
  rw [Circle.smul_def, Circle.smul_def, smul_eq_mul, smul_eq_mul, show -⟪y, ξ⟫ =
    -⟪x, ξ⟫ + -⟪x - y, -ξ⟫ by rw [inner_neg_right, inner_sub_left, neg_neg]; ring,
    Real.fourierChar.map_add_eq_mul, Circle.coe_mul]; ring

private lemma coord_fourier_slice_bound (g_n : 𝓢(ℝ², ℝ)) {R₀ : ℝ} {x : ℝ²}
    (hx : x ∈ closedBall (0 : ℝ²) R₀) :
    let Φ₀ : 𝓢(ℝ², ℂ) := negFourierSchwartz g_n
    let h_j : Fin 2 → 𝓢(ℝ², ℝ) := fun j ↦
      SchwartzMap.smulLeftCLM ℝ (fun z : ℝ² ↦ ⟪z, EuclideanSpace.single j 1⟫) g_n
    let Φ₁ : Fin 2 → 𝓢(ℝ², ℂ) := fun j ↦ negFourierSchwartz (h_j j)
    ∫ ω : 𝕊¹, (radialRadonTransform g_n x ω) ^ 2 ∂volume.toSphere ≤
      ∑ j : Fin 2, (2 * R₀ ^ 2 * lineFourierEnergy Φ₀ x + 2 * lineFourierEnergy (Φ₁ j) x) := by
  intro Φ₀ h_j Φ₁
  simp only [mem_closedBall, dist_zero_right] at hx
  rw [planar_radialRadonTransform_sq_eq_sum_coord g_n x]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hj_eq (y : ℝ²) : ((g_n (x - y) * y j : ℝ) : ℂ) =
      (x j : ℂ) * (g_n (x - y) : ℂ) - ((h_j j (x - y) : ℝ) : ℂ) := by
    have ht : Function.HasTemperateGrowth (fun z : ℝ² ↦ ⟪z, EuclideanSpace.single j 1⟫) :=
      ((innerSL ℝ).flip (EuclideanSpace.single j 1)).hasTemperateGrowth
    have hi : ⟪x - y, EuclideanSpace.single j 1⟫ = x j - y j := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct]
    dsimp only [h_j]; rw [SchwartzMap.smulLeftCLM_apply_apply ht, smul_eq_mul, hi]; push_cast; ring
  have hfour_j (ξ : ℝ²) : 𝓕 (fun y : ℝ² ↦ ((g_n (x - y) * y j : ℝ) : ℂ)) ξ =
      (x j : ℂ) * ((𝐞 (-⟪x, ξ⟫) : ℂ) * Φ₀ ξ) - (𝐞 (-⟪x, ξ⟫) : ℂ) * Φ₁ j ξ := by
    rw [funext hj_eq, show (x j : ℂ) * ((𝐞 (-⟪x, ξ⟫) : ℂ) * Φ₀ ξ) =
        (x j : ℂ) * ((𝐞 (-⟪x, ξ⟫) : ℂ) * negFourierSchwartz g_n ξ) from rfl,
      show (𝐞 (-⟪x, ξ⟫) : ℂ) * Φ₁ j ξ =
        (𝐞 (-⟪x, ξ⟫) : ℂ) * negFourierSchwartz (h_j j) ξ from rfl,
      ← fourier_reflectTranslate_eq g_n x ξ, ← fourier_reflectTranslate_eq (h_j j) x ξ,
      Real.fourier_eq, Real.fourier_eq, Real.fourier_eq,
      show (fun y : ℝ² ↦ 𝐞 (-⟪y, ξ⟫) • ((x j : ℂ) * (g_n (x - y) : ℂ) - (h_j j (x - y) : ℂ))) =
        fun y ↦ (x j : ℂ) * (𝐞 (-⟪y, ξ⟫) • (g_n (x - y) : ℂ)) -
          𝐞 (-⟪y, ξ⟫) • (h_j j (x - y) : ℂ) from funext fun _ ↦ by
        simp only [Circle.smul_def, smul_eq_mul]; ring,
      integral_sub (((g_n.integrable.comp_sub_left x).norm.const_mul |x j|).mono' (by fun_prop)
        (ae_of_all _ fun _ ↦ by simp [Circle.smul_def, Complex.norm_real]))
        (((h_j j).integrable.comp_sub_left x).norm.mono' (by fun_prop)
          (ae_of_all _ fun _ ↦ by simp [Circle.smul_def, Complex.norm_real])), integral_const_mul]
  have hslice_eq (ω : 𝕊¹) :
      ∫ t in Ioi (0 : ℝ), 𝓕 (fun y : ℝ² ↦ ((g_n (x - y) * y j : ℝ) : ℂ)) (t • (ω : ℝ²)) =
        (x j : ℂ) * lineFourierIntegral Φ₀ x ω - lineFourierIntegral (Φ₁ j) x ω := by
    simp_rw [hfour_j]
    rw [integral_sub ((integrableOn_lineFourier Φ₀ x ω).const_mul _)
      (integrableOn_lineFourier (Φ₁ j) x ω), integral_const_mul]; rfl
  have hline_j (ω : 𝕊¹) :
      ‖∫ t in Ioi (0 : ℝ), 𝓕 (fun y : ℝ² ↦ ((g_n (x - y) * y j : ℝ) : ℂ)) (t • (ω : ℝ²))‖ ^ 2 ≤
        2 * R₀ ^ 2 * ‖lineFourierIntegral Φ₀ x ω‖ ^ 2 +
          2 * ‖lineFourierIntegral (Φ₁ j) x ω‖ ^ 2 := by
    rw [hslice_eq ω]
    have hxj : ‖(x j : ℂ)‖ ≤ R₀ := by
      rw [Complex.norm_real, Real.norm_eq_abs]; exact (PiLp.norm_apply_le x j).trans hx
    have h1 : ‖(x j : ℂ) * lineFourierIntegral Φ₀ x ω‖ ≤ R₀ * ‖lineFourierIntegral Φ₀ x ω‖ := by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_right hxj (norm_nonneg _)
    nlinarith [norm_sub_le ((x j : ℂ) * lineFourierIntegral Φ₀ x ω)
      (lineFourierIntegral (Φ₁ j) x ω), sq_nonneg (‖(x j : ℂ) * lineFourierIntegral Φ₀ x ω‖ -
      ‖lineFourierIntegral (Φ₁ j) x ω‖), norm_nonneg ((x j : ℂ) * lineFourierIntegral Φ₀ x ω -
      lineFourierIntegral (Φ₁ j) x ω), norm_nonneg ((x j : ℂ) * lineFourierIntegral Φ₀ x ω),
      norm_nonneg (lineFourierIntegral (Φ₁ j) x ω), pow_le_pow_left₀ (norm_nonneg _) h1 2,
      show (R₀ * ‖lineFourierIntegral Φ₀ x ω‖) ^ 2 = R₀ ^ 2 * ‖lineFourierIntegral Φ₀ x ω‖ ^ 2 by
        ring]
  have hLHS : Integrable (fun ω : 𝕊¹ ↦ ‖∫ t in Ioi (0 : ℝ),
      𝓕 (fun y : ℝ² ↦ ((g_n (x - y) * y j : ℝ) : ℂ)) (t • (ω : ℝ²))‖ ^ 2) volume.toSphere := by
    simp_rw [hslice_eq]
    exact (((continuous_const.mul ((lineFourierIntegral_continuous_and_bounded Φ₀).1.comp
      ((continuous_const (y := x)).prodMk continuous_id))).sub
      ((lineFourierIntegral_continuous_and_bounded (Φ₁ j)).1.comp
        ((continuous_const (y := x)).prodMk continuous_id))).norm.pow 2
      ).integrable_of_hasCompactSupport (.of_compactSpace _)
  have h0 := integrable_sphere_lineFourierIntegral_sq Φ₀ x
  have h1 := integrable_sphere_lineFourierIntegral_sq (Φ₁ j) x
  have hRHS : Integrable (fun ω : 𝕊¹ ↦
      2 * R₀ ^ 2 * ‖lineFourierIntegral Φ₀ x ω‖ ^ 2 + 2 * ‖lineFourierIntegral (Φ₁ j) x ω‖ ^ 2)
      volume.toSphere := (h0.const_mul _).add (h1.const_mul _)
  exact (integral_mono hLHS hRHS hline_j).trans_eq (by
    rw [integral_add (h0.const_mul _) (h1.const_mul _),
      integral_const_mul, integral_const_mul]; rfl)

private lemma hausdorffMeasure_radialProjSet_eq_image {d : ℕ} (x : EuclideanSpace ℝ (Fin d))
    (E : Set (EuclideanSpace ℝ (Fin d))) :
    μH[1] (EuclideanSpace.radialProjSet x E) = μH[1] (EuclideanSpace.radialProj x '' E) := by
  rw [← MeasureTheory.hausdorffMeasure_image_coe_radialProjSet zero_le_one x E,
    EuclideanSpace.image_coe_radialProjSet]
  refine le_antisymm (measure_mono (image_mono sdiff_subset)) ?_
  have hsub : EuclideanSpace.radialProj x '' E ⊆
      EuclideanSpace.radialProj x '' (E \ {x}) ∪ {0} := by
    rintro _ ⟨y, hy, rfl⟩
    exact if hyx : y = x then Or.inr (by simp [hyx]) else Or.inl ⟨y, ⟨hy, hyx⟩, rfl⟩
  have h0 : μH[1] ({0} : Set (EuclideanSpace ℝ (Fin d))) = 0 :=
    (Measure.nullSingletonClass_hausdorff _ zero_lt_one).measure_singleton 0
  exact (measure_mono hsub).trans ((measure_union_le _ _).trans (by rw [h0, add_zero]))

/-- **Planar Salem radial-projection theorem (`arXiv:2111.12327`, Theorem 1.5, lines 229–236),
ambient-image form**: for any planar Salem set `E ⊆ ℝ²` and `α : ℝ` with
`ENNReal.ofReal α < dimH E`, the exceptional set
`{x ∈ ℝ² | μH[1] (EuclideanSpace.radialProj x '' E) = 0}` has Hausdorff dimension at most
`4 - 2 * α`. -/
theorem theorem_1_5_image {E : Set (EuclideanSpace ℝ (Fin 2))}
    (hE : IsSalemSet E) {α : ℝ} (hdim : ENNReal.ofReal α < dimH E) :
    dimH {x : EuclideanSpace ℝ (Fin 2) | μH[1] (EuclideanSpace.radialProj x '' E) = 0} ≤
      ENNReal.ofReal (4 - 2 * α) := by
  rcases le_or_gt α 1 with hα1 | hα1
  · exact (dimH_euclidean_le _).trans (by
      simpa using ENNReal.ofReal_le_ofReal (show (2 : ℝ) ≤ 4 - 2 * α by linarith))
  obtain ⟨α', _, hαα', hα'E⟩ := ENNReal.lt_iff_exists_real_btwn.mp hdim
  have hα_lt_α' : α < α' := (ENNReal.ofReal_lt_ofReal_iff'.mp hαα').1
  have hα'1 : 1 < α' := by linarith
  have hα'2 : α' < 2 := (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mp
    (by simpa using hα'E.trans_le (dimH_euclidean_le E))
  obtain ⟨ν, R₁, C_ν, _, _, _, hν_ball, _, hCν_pos, hν_dec, hK₀_comp, hK₀_sub, hK₀_pos,
    hno_atoms⟩ := salem_compact_submeasure_and_no_atoms hE hα'1 hα'E
  obtain ⟨ψ₀, hψ₀_cs, hψ₀_ball, hψ₀_nonneg, hψ₀_int⟩ := exists_compactSupport_mollifier 2
  let F : ℕ → ℝ² → ℝ := fun n x ↦ ∫ ω : 𝕊¹, (radialRadonTransform (mollifiedSchwartz ν hν_ball
    ψ₀ hψ₀_cs (div_pos zero_lt_one (by positivity : (0 : ℝ) < (n : ℝ) + 1))) x ω) ^ 2
    ∂volume.toSphere
  let S_bad : Set ℝ² := {x | ∀ M : ℕ, ∃ N : ℕ, ∀ n ≥ N, (M : ℝ) ≤ F n x}
  obtain ⟨hF_cont, hS_meas, hB_sub⟩ := exceptional_subset_sBad ν hν_ball hK₀_comp hK₀_sub
    hK₀_pos hno_atoms ψ₀ hψ₀_cs hψ₀_ball hψ₀_nonneg hψ₀_int
  by_contra! hlt
  obtain ⟨s', _, hs'_low, hs'_high⟩ :=
    ENNReal.lt_iff_exists_real_btwn.mp (hlt.trans_le (dimH_mono hB_sub))
  have hs'_gt : 4 - 2 * α < s' := (ENNReal.ofReal_lt_ofReal_iff'.mp hs'_low).1
  have hs'_pos : 0 < s' := by linarith
  have hs'_lt2 : s' < 2 := (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mp
    (by simpa using hs'_high.trans_le (dimH_euclidean_le S_bad))
  have hHs'_pos : 0 < μH[s'] S_bad := by
    rw [pos_iff_ne_zero]; intro h0
    have hd' : μH[s'.toNNReal] S_bad ≠ ∞ := by
      rw [Real.coe_toNNReal s' hs'_pos.le, h0]; exact ENNReal.zero_ne_top
    exact not_lt_of_ge (by simpa [ENNReal.ofReal] using dimH_le_of_hausdorffMeasure_ne_top hd' :
      dimH S_bad ≤ ENNReal.ofReal s') hs'_high
  obtain ⟨lam₀, _, _, hlam₀_supp, hlam₀_pos, hlam₀_frost⟩ :=
    exists_frostmanMeasure_of_measurableSet hs'_pos.le hS_meas hHs'_pos
  obtain ⟨R_n, hRn_pos⟩ := exists_pos_closedBall_of_ne_zero lam₀ (fun h ↦ by simp [h] at hlam₀_pos)
  let R₀ : ℝ := (R_n : ℝ) + 1; let lam : Measure ℝ² := lam₀.restrict (closedBall (0 : ℝ²) R₀)
  have hlam_ball : lam (closedBall (0 : ℝ²) R₀)ᶜ = 0 := by
    rw [Measure.restrict_apply measurableSet_closedBall.compl, compl_inter_self, measure_empty]
  have hlam_supp : lam S_badᶜ = 0 :=
    le_antisymm ((Measure.restrict_apply_le _ _).trans_eq hlam₀_supp) zero_le
  have hlam_pos : 0 < lam univ := by simpa [lam, Measure.restrict_apply_univ] using hRn_pos
  have hν_dec' : ∀ ξ : ℝ², ξ ≠ 0 →
      ‖MeasureTheory.fourierMeasure ν ξ‖ ≤ C_ν * ‖ξ‖ ^ (-α' / 2) := fun ξ hξ ↦
    (hν_dec ξ).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos
      (norm_pos_iff.mpr hξ) (by linarith) (by linarith)) hCν_pos.le)
  obtain ⟨C'₀, hC'₀_pos, hC'₀⟩ := uniform_salemDecay_mollified_and_coord
    (by positivity : 0 < R₁ + 1) hν_ball (by linarith : 0 < α') hCν_pos.le hν_dec' ψ₀
    hψ₀_nonneg hψ₀_int (EuclideanSpace.single 0 1)
  obtain ⟨C'₁, _, hC'₁⟩ := uniform_salemDecay_mollified_and_coord
    (by positivity : 0 < R₁ + 1) hν_ball (by linarith : 0 < α') hCν_pos.le hν_dec' ψ₀
    hψ₀_nonneg hψ₀_int (EuclideanSpace.single 1 1)
  let s : ℝ := (4 - 2 * α + s') / 2; let C' : ℝ := max C'₀ C'₁
  obtain ⟨M_unif, _, hM_unif⟩ := uniform_salem_line_fourier_bound (s := s) (C' := C') hα'1 hα'2
    (by dsimp only [s]; linarith) (by dsimp only [s]; linarith) hs'_lt2
    (by dsimp only [s]; linarith) (lt_of_lt_of_le hC'₀_pos (le_max_left _ _)).le lam
    (hlam₀_frost.restrict _) hlam_ball ψ₀ hψ₀_cs hψ₀_nonneg hψ₀_int
  let M_bound : ℝ := 2 * (2 * R₀ ^ 2 * M_unif + 2 * M_unif)
  have hF_unif (n : ℕ) : ∫ x : ℝ², F n x ∂lam ≤ M_bound := by
    let ε_n : ℝ := 1 / ((n : ℝ) + 1); have hε_pos : 0 < ε_n := by positivity
    have hε_mem : ε_n ∈ Ioc (0 : ℝ) 1 := ⟨hε_pos, div_le_one_of_le₀ (by linarith) (by positivity)⟩
    let g_n := mollifiedSchwartz ν hν_ball ψ₀ hψ₀_cs hε_pos
    let Φ₀ : 𝓢(ℝ², ℂ) := negFourierSchwartz g_n
    let h_j : Fin 2 → 𝓢(ℝ², ℝ) := fun j ↦
      SchwartzMap.smulLeftCLM ℝ (fun z : ℝ² ↦ ⟪z, EuclideanSpace.single j 1⟫) g_n
    let Φ₁ : Fin 2 → 𝓢(ℝ², ℂ) := fun j ↦ negFourierSchwartz (h_j j)
    have hΦ₀_dec (ξ : ℝ²) : ‖Φ₀ ξ‖ ≤ C' * (1 + ‖ξ‖) ^ (-α' / 2) := by
      rw [negFourierSchwartz_apply, show (fun z : ℝ² ↦ (g_n z : ℂ)) =
        fun y ↦ (mollifiedMeasureDensity ν ψ₀ ε_n y : ℂ) from funext fun _ ↦
          congrArg _ (mollifiedSchwartz_apply ..)]
      exact (hC'₀ ε_n hε_mem (-ξ)).1.trans (by
        rw [norm_neg]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    have hΦ₁_dec (j : Fin 2) (ξ : ℝ²) : ‖Φ₁ j ξ‖ ≤ C' * (1 + ‖ξ‖) ^ (-α' / 2) := by
      have ht : Function.HasTemperateGrowth (fun z : ℝ² ↦ ⟪z, EuclideanSpace.single j 1⟫) :=
        ((innerSL ℝ).flip (EuclideanSpace.single j 1)).hasTemperateGrowth
      rw [negFourierSchwartz_apply, show (fun z : ℝ² ↦ (h_j j z : ℂ)) = fun y ↦
        ((mollifiedMeasureDensity ν ψ₀ ε_n y * ⟪y, EuclideanSpace.single j 1⟫ : ℝ) : ℂ) from
        funext fun y ↦ by dsimp only [h_j]; rw [SchwartzMap.smulLeftCLM_apply_apply ht,
          smul_eq_mul, mollifiedSchwartz_apply, mul_comm]]
      fin_cases j <;> [exact (hC'₀ ε_n hε_mem (-ξ)).2.trans (by
          rw [norm_neg]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity));
        exact (hC'₁ ε_n hε_mem (-ξ)).2.trans (by
          rw [norm_neg]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))]
    have hI0 := integrable_lineFourierEnergy Φ₀ lam
    have hI1 (j : Fin 2) := integrable_lineFourierEnergy (Φ₁ j) lam
    have htm (j : Fin 2) : Integrable (fun x : ℝ² ↦
        2 * R₀ ^ 2 * lineFourierEnergy Φ₀ x + 2 * lineFourierEnergy (Φ₁ j) x) lam :=
      (hI0.const_mul (2 * R₀ ^ 2)).add ((hI1 j).const_mul 2)
    have hsum_int : Integrable (fun x : ℝ² ↦ ∑ j : Fin 2,
        (2 * R₀ ^ 2 * lineFourierEnergy Φ₀ x + 2 * lineFourierEnergy (Φ₁ j) x)) lam := by
      simp only [Fin.sum_univ_two]; exact (htm 0).add (htm 1)
    calc ∫ x : ℝ², F n x ∂lam
        ≤ ∫ x : ℝ², ∑ j : Fin 2,
            (2 * R₀ ^ 2 * lineFourierEnergy Φ₀ x + 2 * lineFourierEnergy (Φ₁ j) x) ∂lam :=
          integral_mono_ae (integrable_of_continuous_closedBall hlam_ball (hF_cont n)) hsum_int
            ((ae_iff.mpr hlam_ball).mono fun x hx ↦ coord_fourier_slice_bound g_n hx)
      _ = ∑ j : Fin 2, (2 * R₀ ^ 2 * ∫ x, lineFourierEnergy Φ₀ x ∂lam +
            2 * ∫ x, lineFourierEnergy (Φ₁ j) x ∂lam) := by
          simp only [Fin.sum_univ_two]
          rw [integral_add (htm 0) (htm 1), integral_add (hI0.const_mul _) ((hI1 0).const_mul _),
            integral_add (hI0.const_mul _) ((hI1 1).const_mul _)]; simp_rw [integral_const_mul]
      _ ≤ ∑ j : Fin 2, (2 * R₀ ^ 2 * M_unif + 2 * M_unif) := Finset.sum_le_sum fun j _ ↦
          add_le_add (mul_le_mul_of_nonneg_left (hM_unif Φ₀ hΦ₀_dec) (by positivity))
            (mul_le_mul_of_nonneg_left (hM_unif (Φ₁ j) (hΦ₁_dec j)) (by positivity))
      _ = M_bound := by simp [M_bound]; ring
  have hlam_real_pos : 0 < lam.real univ := ENNReal.toReal_pos hlam_pos.ne' (measure_ne_top lam _)
  obtain ⟨M, hM⟩ := exists_nat_gt (M_bound / (lam.real univ / 2))
  let G : ℕ → Set ℝ² := fun N ↦ S_bad ∩ {x | ∀ n ≥ N, (M : ℝ) ≤ F n x}
  have hG_meas (N : ℕ) : MeasurableSet (G N) := by
    rw [show G N = S_bad ∩ ⋂ n : ℕ, ⋂ (_ : N ≤ n), {x | (M : ℝ) ≤ F n x} by ext; simp [G]]
    exact hS_meas.inter (.iInter fun n ↦ .iInter fun _ ↦
      (isClosed_le continuous_const (hF_cont n)).measurableSet)
  have htend := MeasureTheory.tendsto_measure_iUnion_atTop (μ := lam) (s := G)
    (fun _ _ hN _ hx ↦ ⟨hx.1, fun n hn ↦ hx.2 n (hN.trans hn)⟩)
  rw [show (⋃ N : ℕ, G N) = S_bad from by
    ext x; simp only [G, mem_iUnion, mem_inter_iff]
    exact ⟨fun ⟨_, hxS, _⟩ ↦ hxS, fun hxS ↦ let ⟨N, hN⟩ := hxS M; ⟨N, hxS, hN⟩⟩] at htend
  have hhalf_lt : lam univ / 2 < lam S_bad := by
    have hsum := measure_add_measure_compl (μ := lam) hS_meas
    rw [hlam_supp, add_zero] at hsum
    rw [hsum]; exact ENNReal.half_lt_self hlam_pos.ne' (measure_ne_top lam univ)
  obtain ⟨N, hN_lt⟩ := ((tendsto_order.mp htend).1 (lam univ / 2) hhalf_lt).exists
  have hGN_real : lam.real univ / 2 ≤ lam.real (G N) := by
    rw [Measure.real, Measure.real, ← ENNReal.toReal_ofNat (2 : ℕ), ← ENNReal.toReal_div]
    exact ENNReal.toReal_mono (measure_ne_top lam (G N)) hN_lt.le
  have hFN_int := integrable_of_continuous_closedBall hlam_ball (hF_cont N)
  have hlow : (M : ℝ) * (lam.real univ / 2) ≤ M_bound :=
    ((mul_le_mul_of_nonneg_left hGN_real (Nat.cast_nonneg _)).trans_eq (by
      simp [Measure.real, smul_eq_mul, mul_comm])).trans ((setIntegral_mono_on
      (integrableOn_const (measure_ne_top lam _)) hFN_int.integrableOn (hG_meas N)
      fun x hx ↦ hx.2 N le_rfl).trans ((setIntegral_le_integral hFN_int
      (ae_of_all _ fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)).trans (hF_unif N)))
  have hgt : M_bound < (M : ℝ) * (lam.real univ / 2) := (div_lt_iff₀ (half_pos hlam_real_pos)).mp hM
  linarith

/-- **Planar Salem radial-projection theorem (`arXiv:2111.12327`, Theorem 1.5, lines 229–236)**:
for any planar Salem set `E ⊆ ℝ²` and `α : ℝ` with `ENNReal.ofReal α < dimH E`, the exceptional set
`{x ∈ ℝ² | μH[1] (EuclideanSpace.radialProjSet x E) = 0}` has Hausdorff dimension at most
`4 - 2 * α`. -/
theorem theorem_1_5 {E : Set (EuclideanSpace ℝ (Fin 2))}
    (hE : IsSalemSet E) {α : ℝ} (hdim : ENNReal.ofReal α < dimH E) :
    dimH {x : EuclideanSpace ℝ (Fin 2) | μH[1] (EuclideanSpace.radialProjSet x E) = 0} ≤
      ENNReal.ofReal (4 - 2 * α) := by
  simpa [hausdorffMeasure_radialProjSet_eq_image] using theorem_1_5_image hE hdim

/-- **Corollary of Theorem 1.5 (`arXiv:2111.12327`, line 235)**: if `E ⊆ ℝ²` is a Salem set with
`ENNReal.ofReal (4 / 3) < dimH E`, then there exists a center `x ∈ E` whose radial projection
`EuclideanSpace.radialProjSet x E` has positive `1`-dimensional Hausdorff measure. -/
theorem theorem_1_5_corollary {E : Set (EuclideanSpace ℝ (Fin 2))}
    (hE : IsSalemSet E) (hdim : ENNReal.ofReal (4 / 3) < dimH E) :
    ∃ x ∈ E, 0 < μH[1] (EuclideanSpace.radialProjSet x E) := by
  by_contra! hzero
  have hle : dimH E ≤ ENNReal.ofReal (4 - 2 * (4 / 3 : ℝ)) :=
    (dimH_mono fun x hx ↦ nonpos_iff_eq_zero.mp (hzero x hx)).trans (theorem_1_5 hE hdim)
  rw [show (4 - 2 * (4 / 3 : ℝ)) = 4 / 3 by norm_num] at hle
  exact not_lt_of_ge hle hdim

/-- Ambient-image form of `theorem_1_5_corollary`. -/
theorem theorem_1_5_corollary_image {E : Set (EuclideanSpace ℝ (Fin 2))}
    (hE : IsSalemSet E) (hdim : ENNReal.ofReal (4 / 3) < dimH E) :
    ∃ x ∈ E, 0 < μH[1] (EuclideanSpace.radialProj x '' E) := by
  obtain ⟨x, hxE, hpos⟩ := theorem_1_5_corollary hE hdim
  exact ⟨x, hxE, hausdorffMeasure_radialProjSet_eq_image x E ▸ hpos⟩

/-- Intended-domain non-vacuity witness: the closed unit disk in `ℝ²` satisfies every hypothesis
and both conclusions of `theorem_1_5` and `theorem_1_5_corollary`. -/
theorem theorem_1_5_nonvacuous :
    let E : Set (EuclideanSpace ℝ (Fin 2)) := closedBall 0 1
    IsSalemSet E ∧ ENNReal.ofReal (4 / 3) < dimH E ∧
      dimH {x : EuclideanSpace ℝ (Fin 2) | μH[1] (EuclideanSpace.radialProjSet x E) = 0} ≤
        ENNReal.ofReal (4 - 2 * (4 / 3 : ℝ)) ∧
      ∃ x ∈ E, 0 < μH[1] (EuclideanSpace.radialProjSet x E) := by
  intro E
  have hE : IsSalemSet E := isSalemSet_closedBall (0 : EuclideanSpace ℝ (Fin 2)) zero_lt_one
  have hdim : ENNReal.ofReal (4 / 3) < dimH E :=
    (show ENNReal.ofReal (4 / 3) < 2 by
      rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
        ENNReal.ofReal_lt_ofReal_iff (by norm_num)]
      norm_num).trans_le
      (by simpa using le_dimH_closedBall (0 : EuclideanSpace ℝ (Fin 2)) zero_lt_one)
  exact ⟨hE, hdim, theorem_1_5 hE hdim, theorem_1_5_corollary hE hdim⟩

end MainTheorems

end Papers.arxiv_2111_12327
