module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siddharth Gavhale, Karel Svadlenka,
   "Dewetting dynamics of anisotropic particles -- a level set numerical approach",
   arXiv:2105.13171, https://arxiv.org/abs/2105.13171. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convolution
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.Sets.Opens
public import Papers.arxiv_2105_13171.BMO
public import Papers.arxiv_2105_13171.Kernels
public import Papers.arxiv_2105_13171.Obstacle
public import TauCeti.Analysis.BoundedVariation.Space

import Mathlib.Analysis.Convex.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import TauCeti.Analysis.BoundedVariation.Convex
import TauCeti.Analysis.BoundedVariation.Perimeter
import TauCeti.Analysis.Convolution.Young

/-!
# Algorithm 2, Lemma 4.2, Unconditional Stability (Theorem 4.3), and Extensions

This module formalizes the remaining results of Section 4 of Siddharth Gavhale and Karel
Svadlenka, *Dewetting dynamics of anisotropic particles -- a level set numerical approach*
(`arXiv:2105.13171`) under standard Lean axioms:

- **Linearized functional, thresholding potential, and Lemma 4.2 (`\label{lemma_2_algorithm}`)**:
  `obstacleLinearized`, `obstaclePotential`, `obstacleLinearized_eq_integral_mul_potential`,
  `obstacleThresholdSet`, `obstacleStep`, `lemma_4_2_threshold_minimizes`, and
  `lemma_4_2_threshold_minimizes_bvRelaxedSet`.
- **Unconditional energy stability (`Theorem 4.3`, `\label{thm_stability}`)**:
  `theorem_4_3_energy_stability`, `theorem_4_3_algorithm2_step`, and
  `theorem_4_3_algorithm2_iterate`.
- **Discrete sorting rule, Algorithm 3, patterned substrates, and 2D benchmark (§4.2)**:
  `discreteThresholdSet`, `card_discreteThresholdSet`, `sum_discreteThresholdSet_le`,
  `TimeHalvingIterate`, `alg3Step`, `alg3Step_dt_le`, `alg3Step_energy_le`,
  `patternedEnergy`, `patternedPotential`, `patternedLinearized`,
  `patternedEnergy_eq_obstacleEnergy_of_const`, `patternedEnergy_stability`,
  `splitSubstrateTension`, `mergeSubstrateTension`, `twoFoldAnisotropy`,
  `squareParticle0_mem_bvIndicatorSet`, and `theorem_4_3_squareParticle0_benchmark`.

## Main declarations

- `Papers.«arxiv-2105.13171».obstacleLinearized`, `Papers.«arxiv-2105.13171».obstaclePotential`,
  `Papers.«arxiv-2105.13171».obstacleThresholdSet`, `Papers.«arxiv-2105.13171».obstacleStep`,
  `Papers.«arxiv-2105.13171».lemma_4_2_threshold_minimizes`,
  `Papers.«arxiv-2105.13171».theorem_4_3_energy_stability`,
  `Papers.«arxiv-2105.13171».theorem_4_3_algorithm2_step`,
  `Papers.«arxiv-2105.13171».theorem_4_3_algorithm2_iterate`,
  `Papers.«arxiv-2105.13171».discreteThresholdSet`, `Papers.«arxiv-2105.13171».alg3Step`,
  `Papers.«arxiv-2105.13171».patternedEnergy_stability`,
  `Papers.«arxiv-2105.13171».squareParticle0_mem_bvIndicatorSet`,
  `Papers.«arxiv-2105.13171».theorem_4_3_squareParticle0_benchmark`.

## Source correspondence

- Section 4.1 (`\label{eq_lindf}`, `\label{lemma_2_algorithm}`, Algorithm 2,
  `\label{thm_stability}`) and Section 4.2 (Algorithm 3, discrete sorting rule, patterned
  substrates, 2D benchmark) of `arXiv:2105.13171`.

## Formalization notes

- None (`README.md#formalization-notes`).
-/

@[expose] public section

open Complex MeasureTheory Metric Set Real
open scoped BigOperators Convolution ENNReal InnerProductSpace RealInnerProductSpace Topology

namespace Papers.arxiv_2105_13171

local notation "Euc[" d "]" => EuclideanSpace ℝ (Fin d)

/-! ### 1. Linearized Functional, Potential, and Lemma 4.2 -/

/-- Linearized obstacle functional `ℒ(v, u^k)` from Section 4.1 (`\label{eq_lindf}`). -/
noncomputable def obstacleLinearized {d : ℕ} (Ω_up : TopologicalSpace.Opens (Euc[d]))
    (S : Set (Euc[d])) (K : Euc[d] → ℝ) (γSP γSV δt : ℝ)
    (v u_k : Euc[d] → ℝ) : ℝ :=
  (Real.sqrt δt)⁻¹ * (∫ x in (Ω_up : Set (Euc[d])),
      v x * ((kernelRescale d K δt ⋆[ContinuousLinearMap.mul ℝ ℝ]
        ((Ω_up : Set (Euc[d])).indicator (1 - u_k))) x +
        γSP * (kernelRescale d (isotropicGaussian d) δt ⋆[ContinuousLinearMap.mul ℝ ℝ]
          S.indicator 1) x)) -
    (Real.sqrt δt)⁻¹ * (∫ x in (Ω_up : Set (Euc[d])),
      v x * ((kernelRescale d K δt ⋆[ContinuousLinearMap.mul ℝ ℝ]
        ((Ω_up : Set (Euc[d])).indicator u_k)) x +
        γSV * (kernelRescale d (isotropicGaussian d) δt ⋆[ContinuousLinearMap.mul ℝ ℝ]
          S.indicator 1) x))

/-- Thresholding potential `ϕ^k(x)` from Lemma 4.2 (`\label{lemma_2_algorithm}`). -/
noncomputable def obstaclePotential {d : ℕ} (Ω_up : TopologicalSpace.Opens (Euc[d]))
    (S : Set (Euc[d])) (K : Euc[d] → ℝ) (γSP γSV δt : ℝ)
    (u_k : Euc[d] → ℝ) (x : Euc[d]) : ℝ :=
  (Real.sqrt δt)⁻¹ *
    ((kernelRescale d K δt ⋆[ContinuousLinearMap.mul ℝ ℝ]
      ((Ω_up : Set (Euc[d])).indicator (1 - 2 • u_k))) x +
      (γSP - γSV) * (kernelRescale d (isotropicGaussian d) δt ⋆[ContinuousLinearMap.mul ℝ ℝ]
        S.indicator 1) x)

/-- Definitional unfolding of `obstaclePotential`. -/
theorem obstaclePotential_def {d : ℕ} (Ω_up : TopologicalSpace.Opens (Euc[d]))
    (S : Set (Euc[d])) (K : Euc[d] → ℝ) (γSP γSV δt : ℝ)
    (u_k : Euc[d] → ℝ) (x : Euc[d]) :
    obstaclePotential Ω_up S K γSP γSV δt u_k x =
      (Real.sqrt δt)⁻¹ *
        ((kernelRescale d K δt ⋆[ContinuousLinearMap.mul ℝ ℝ]
          ((Ω_up : Set (Euc[d])).indicator (1 - 2 • u_k))) x +
          (γSP - γSV) * (kernelRescale d (isotropicGaussian d) δt ⋆[ContinuousLinearMap.mul ℝ ℝ]
            S.indicator 1) x) := rfl

private lemma one_sub_ae_abs_le_one {d : ℕ} {Ω : Set (Euc[d])} {u : Euc[d] → ℝ}
    (hu01 : ∀ᵐ x ∂(volume.restrict Ω), u x ∈ Set.Icc (0 : ℝ) 1) :
    ∀ᵐ x ∂(volume.restrict Ω), |(1 - u) x| ≤ 1 :=
  hu01.mono fun _ hx ↦ by
    simp only [Pi.sub_apply, Pi.one_apply]
    exact abs_le.mpr ⟨by linarith [hx.2], by linarith [hx.1]⟩

private lemma ae_abs_le_one_of_Icc {d : ℕ} {Ω : Set (Euc[d])} {u : Euc[d] → ℝ}
    (hu01 : ∀ᵐ x ∂(volume.restrict Ω), u x ∈ Set.Icc (0 : ℝ) 1) :
    ∀ᵐ x ∂(volume.restrict Ω), |u x| ≤ 1 :=
  hu01.mono fun _ hx ↦ abs_le.mpr ⟨by linarith [hx.1], hx.2⟩

private lemma memLp_two_conv {d : ℕ} {K g : Euc[d] → ℝ} (hK : Integrable K volume)
    (hg_int : Integrable g volume) (hg2 : MemLp g 2 volume) :
    MemLp (K ⋆[ContinuousLinearMap.mul ℝ ℝ] g) 2 volume := by
  refine memLp_iff.2 ?_
  have hy := eLpNorm_convolution_le (ContinuousLinearMap.mul ℝ ℝ)
    hK.aestronglyMeasurable hg_int.aestronglyMeasurable (p := 2) (by norm_num)
  exact hy.trans_lt (ENNReal.mul_lt_top (ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr eNorm_ne_top)
    (memLp_one_iff_integrable.2 hK).eLpNorm_lt_top) hg2.eLpNorm_lt_top)

private lemma conv_one_sub_two_ae {d : ℕ} {Ω_up : TopologicalSpace.Opens (Euc[d])}
    (hΩ_fin : volume (Ω_up : Set (Euc[d])) < ∞) {K : Euc[d] → ℝ} (hK : Integrable K volume)
    {δt : ℝ} (hδt : 0 < δt) {u_k : Euc[d] → ℝ}
    (hu_m : AEStronglyMeasurable u_k (volume.restrict (Ω_up : Set (Euc[d]))))
    (hu01 : ∀ᵐ x ∂(volume.restrict (Ω_up : Set (Euc[d]))), u_k x ∈ Set.Icc (0 : ℝ) 1) :
    (kernelRescale d K δt ⋆[ContinuousLinearMap.mul ℝ ℝ]
        ((Ω_up : Set (Euc[d])).indicator (1 - 2 • u_k))) =ᵐ[volume]
      fun x ↦ (kernelRescale d K δt ⋆[ContinuousLinearMap.mul ℝ ℝ]
        ((Ω_up : Set (Euc[d])).indicator (1 - u_k))) x -
        (kernelRescale d K δt ⋆[ContinuousLinearMap.mul ℝ ℝ]
          ((Ω_up : Set (Euc[d])).indicator u_k)) x := by
  have hΩ_m : MeasurableSet (Ω_up : Set (Euc[d])) := Ω_up.isOpen.measurableSet
  have hKδ : Integrable (kernelRescale d K δt) volume := integrable_kernelRescale hK hδt
  have h1u_m : AEStronglyMeasurable (1 - u_k) (volume.restrict (Ω_up : Set (Euc[d]))) :=
    aestronglyMeasurable_const.sub hu_m
  have i1 := integrable_bounded_on hΩ_m hΩ_fin h1u_m (one_sub_ae_abs_le_one hu01)
  have i2 := integrable_bounded_on hΩ_m hΩ_fin hu_m (ae_abs_le_one_of_Icc hu01)
  have hae1 := hKδ.ae_convolution_exists (ContinuousLinearMap.mul ℝ ℝ) i1
  have hae2 := hKδ.ae_convolution_exists (ContinuousLinearMap.mul ℝ ℝ) i2
  filter_upwards [hae1, hae2] with x hx1 hx2
  have hind : (Ω_up : Set (Euc[d])).indicator (1 - 2 • u_k) =
      (Ω_up : Set (Euc[d])).indicator (1 - u_k) - (Ω_up : Set (Euc[d])).indicator u_k := by
    ext y
    by_cases hy : y ∈ (Ω_up : Set (Euc[d])) <;> simp [hy]; ring
  change ∫ y, kernelRescale d K δt y *
      ((Ω_up : Set (Euc[d])).indicator (1 - 2 • u_k)) (x - y) =
    (∫ y, kernelRescale d K δt y * ((Ω_up : Set (Euc[d])).indicator (1 - u_k)) (x - y)) -
      (∫ y, kernelRescale d K δt y * ((Ω_up : Set (Euc[d])).indicator u_k) (x - y))
  have hsplit : ∀ y, kernelRescale d K δt y *
        ((Ω_up : Set (Euc[d])).indicator (1 - 2 • u_k)) (x - y) =
      kernelRescale d K δt y * ((Ω_up : Set (Euc[d])).indicator (1 - u_k)) (x - y) -
        kernelRescale d K δt y * ((Ω_up : Set (Euc[d])).indicator u_k) (x - y) := fun y ↦ by
    have hy := congrFun hind (x - y)
    simp only [Pi.sub_apply] at hy
    rw [hy]; ring
  simp_rw [hsplit]
  have hx1' : Integrable (fun y ↦ kernelRescale d K δt y *
      ((Ω_up : Set (Euc[d])).indicator (1 - u_k)) (x - y)) := by
    simpa [ContinuousLinearMap.mul_apply'] using hx1.integrable
  have hx2' : Integrable (fun y ↦ kernelRescale d K δt y *
      ((Ω_up : Set (Euc[d])).indicator u_k) (x - y)) := by
    simpa [ContinuousLinearMap.mul_apply'] using hx2.integrable
  exact integral_sub hx1' hx2'

private lemma integrableOn_mul_obstaclePotential {d : ℕ}
    {Ω_up : TopologicalSpace.Opens (Euc[d])} (hΩ_fin : volume (Ω_up : Set (Euc[d])) < ∞)
    {S : Set (Euc[d])} (hSm : MeasurableSet S) (hS_fin : volume S < ∞)
    {K : Euc[d] → ℝ} (hK : Integrable K volume) (γSP γSV : ℝ) {δt : ℝ} (hδt : 0 < δt)
    {v u_k : Euc[d] → ℝ}
    (hv_m : AEStronglyMeasurable v (volume.restrict (Ω_up : Set (Euc[d]))))
    (hv01 : ∀ᵐ x ∂(volume.restrict (Ω_up : Set (Euc[d]))), v x ∈ Set.Icc (0 : ℝ) 1)
    (hu_m : AEStronglyMeasurable u_k (volume.restrict (Ω_up : Set (Euc[d]))))
    (hu01 : ∀ᵐ x ∂(volume.restrict (Ω_up : Set (Euc[d]))), u_k x ∈ Set.Icc (0 : ℝ) 1) :
    IntegrableOn (fun x ↦ v x * obstaclePotential Ω_up S K γSP γSV δt u_k x)
      (Ω_up : Set (Euc[d])) volume := by
  have hΩ_m : MeasurableSet (Ω_up : Set (Euc[d])) := Ω_up.isOpen.measurableSet
  have hKδ : Integrable (kernelRescale d K δt) volume := integrable_kernelRescale hK hδt
  have hGδ : Integrable (kernelRescale d (isotropicGaussian d) δt) volume :=
    integrable_kernelRescale (integrable_isotropicGaussian d) hδt
  have hv_b := ae_abs_le_one_of_Icc hv01
  have hu_b := ae_abs_le_one_of_Icc hu01
  have h1u_m : AEStronglyMeasurable (1 - u_k) (volume.restrict (Ω_up : Set (Euc[d]))) :=
    aestronglyMeasurable_const.sub hu_m
  have h1u_b := one_sub_ae_abs_le_one hu01
  have ha := integrable_mul_conv_on hΩ_m hΩ_fin hKδ hv_m hv_b h1u_m h1u_b
  have hb := integrable_mul_conv_on hΩ_m hΩ_fin hKδ hv_m hv_b hu_m hu_b
  have hGS_2 : MemLp (kernelRescale d (isotropicGaussian d) δt ⋆[ContinuousLinearMap.mul ℝ ℝ]
      S.indicator 1) 2 volume :=
    memLp_two_conv hGδ (integrable_indicator_one_euc hSm hS_fin)
      (memLp_two_indicator_one_euc hSm hS_fin)
  have hc : IntegrableOn (fun x ↦ (γSP - γSV) * (v x *
      (kernelRescale d (isotropicGaussian d) δt ⋆[ContinuousLinearMap.mul ℝ ℝ]
        S.indicator 1) x)) (Ω_up : Set (Euc[d])) volume :=
    ((indicator_ae_memLp_two hΩ_m hΩ_fin hv_m hv_b).integrable_mul hGS_2).const_mul (γSP - γSV)
      |>.integrableOn.congr_fun (fun x hx ↦ by
        simp only [Pi.mul_apply, Set.indicator_of_mem hx]) hΩ_m
  have htot := ((ha.sub hb).add hc).const_mul (Real.sqrt δt)⁻¹
  refine htot.congr ?_
  filter_upwards [ae_mono Measure.restrict_le_self
    (conv_one_sub_two_ae hΩ_fin hK hδt hu_m hu01)] with x hx
  simp only [Pi.add_apply, Pi.sub_apply]
  rw [obstaclePotential_def, hx]
  ring

/-- Exact potential representation `ℒ(v, u^k) = ∫_{Ω_up} v(x) ϕ^k(x) dx` (Lemma 4.2). -/
theorem obstacleLinearized_eq_integral_mul_potential {d : ℕ}
    {Ω_up : TopologicalSpace.Opens (Euc[d])} (hΩ_fin : volume (Ω_up : Set (Euc[d])) < ∞)
    {S : Set (Euc[d])} (hSm : MeasurableSet S) (hS_fin : volume S < ∞)
    {K : Euc[d] → ℝ} (hK : Integrable K volume) (γSP γSV : ℝ) {δt : ℝ} (hδt : 0 < δt)
    {v u_k : Euc[d] → ℝ}
    (hv_m : AEStronglyMeasurable v (volume.restrict (Ω_up : Set (Euc[d]))))
    (hv01 : ∀ᵐ x ∂(volume.restrict (Ω_up : Set (Euc[d]))), v x ∈ Set.Icc (0 : ℝ) 1)
    (hu_m : AEStronglyMeasurable u_k (volume.restrict (Ω_up : Set (Euc[d]))))
    (hu01 : ∀ᵐ x ∂(volume.restrict (Ω_up : Set (Euc[d]))), u_k x ∈ Set.Icc (0 : ℝ) 1) :
    obstacleLinearized Ω_up S K γSP γSV δt v u_k =
      ∫ x in (Ω_up : Set (Euc[d])), v x * obstaclePotential Ω_up S K γSP γSV δt u_k x := by
  have hΩ_m : MeasurableSet (Ω_up : Set (Euc[d])) := Ω_up.isOpen.measurableSet
  have hKδ : Integrable (kernelRescale d K δt) volume := integrable_kernelRescale hK hδt
  have hGδ : Integrable (kernelRescale d (isotropicGaussian d) δt) volume :=
    integrable_kernelRescale (integrable_isotropicGaussian d) hδt
  have hv_b := ae_abs_le_one_of_Icc hv01
  have hu_b := ae_abs_le_one_of_Icc hu01
  have h1u_m : AEStronglyMeasurable (1 - u_k) (volume.restrict (Ω_up : Set (Euc[d]))) :=
    aestronglyMeasurable_const.sub hu_m
  have h1u_b := one_sub_ae_abs_le_one hu01
  have hGS_2 : MemLp (kernelRescale d (isotropicGaussian d) δt ⋆[ContinuousLinearMap.mul ℝ ℝ]
      S.indicator 1) 2 volume :=
    memLp_two_conv hGδ (integrable_indicator_one_euc hSm hS_fin)
      (memLp_two_indicator_one_euc hSm hS_fin)
  have h1 : IntegrableOn (fun x ↦ v x *
      ((kernelRescale d K δt ⋆[ContinuousLinearMap.mul ℝ ℝ]
        ((Ω_up : Set (Euc[d])).indicator (1 - u_k))) x +
        γSP * (kernelRescale d (isotropicGaussian d) δt ⋆[ContinuousLinearMap.mul ℝ ℝ]
          S.indicator 1) x)) (Ω_up : Set (Euc[d])) volume := by
    have ha := integrable_mul_conv_on hΩ_m hΩ_fin hKδ hv_m hv_b h1u_m h1u_b
    have hb : IntegrableOn (fun x ↦ v x * (γSP *
        (kernelRescale d (isotropicGaussian d) δt ⋆[ContinuousLinearMap.mul ℝ ℝ]
          S.indicator 1) x)) (Ω_up : Set (Euc[d])) volume :=
      ((indicator_ae_memLp_two hΩ_m hΩ_fin hv_m hv_b).integrable_mul hGS_2).const_mul γSP
        |>.integrableOn.congr_fun (fun x hx ↦ by
          simp only [Pi.mul_apply, Set.indicator_of_mem hx]; ring) hΩ_m
    refine (ha.add hb).congr_fun (fun x _ ↦ by simp only [Pi.add_apply]; ring) hΩ_m
  have h2 : IntegrableOn (fun x ↦ v x *
      ((kernelRescale d K δt ⋆[ContinuousLinearMap.mul ℝ ℝ]
        ((Ω_up : Set (Euc[d])).indicator u_k)) x +
        γSV * (kernelRescale d (isotropicGaussian d) δt ⋆[ContinuousLinearMap.mul ℝ ℝ]
          S.indicator 1) x)) (Ω_up : Set (Euc[d])) volume := by
    have ha := integrable_mul_conv_on hΩ_m hΩ_fin hKδ hv_m hv_b hu_m hu_b
    have hb : IntegrableOn (fun x ↦ v x * (γSV *
        (kernelRescale d (isotropicGaussian d) δt ⋆[ContinuousLinearMap.mul ℝ ℝ]
          S.indicator 1) x)) (Ω_up : Set (Euc[d])) volume :=
      ((indicator_ae_memLp_two hΩ_m hΩ_fin hv_m hv_b).integrable_mul hGS_2).const_mul γSV
        |>.integrableOn.congr_fun (fun x hx ↦ by
          simp only [Pi.mul_apply, Set.indicator_of_mem hx]; ring) hΩ_m
    refine (ha.add hb).congr_fun (fun x _ ↦ by simp only [Pi.add_apply]; ring) hΩ_m
  rw [obstacleLinearized, ← mul_sub, ← integral_sub h1 h2, ← integral_const_mul]
  refine setIntegral_congr_ae hΩ_m ?_
  filter_upwards [conv_one_sub_two_ae hΩ_fin hK hδt hu_m hu01] with x hx _
  rw [obstaclePotential_def, hx]
  ring

/-- Thresholding update `P^{k+1} = {x ∈ Ω_up | ϕ^k(x) < δ^k}` (Algorithm 2). -/
def obstacleThresholdSet {d : ℕ} (Ω_up : TopologicalSpace.Opens (Euc[d]))
    (S : Set (Euc[d])) (K : Euc[d] → ℝ) (γSP γSV δt δk : ℝ) (u_k : Euc[d] → ℝ) :
    Set (Euc[d]) :=
  {x ∈ (Ω_up : Set (Euc[d])) | obstaclePotential Ω_up S K γSP γSV δt u_k x < δk}

/-- Definitional unfolding of `obstacleThresholdSet`. -/
theorem obstacleThresholdSet_def {d : ℕ} (Ω_up : TopologicalSpace.Opens (Euc[d]))
    (S : Set (Euc[d])) (K : Euc[d] → ℝ) (γSP γSV δt δk : ℝ) (u_k : Euc[d] → ℝ) :
    obstacleThresholdSet Ω_up S K γSP γSV δt δk u_k =
      {x ∈ (Ω_up : Set (Euc[d])) | obstaclePotential Ω_up S K γSP γSV δt u_k x < δk} := rfl

/-- Full time step of Algorithm 2 given a threshold `δ^k`. -/
noncomputable def obstacleStep {d : ℕ} (Ω_up : TopologicalSpace.Opens (Euc[d]))
    (S : Set (Euc[d])) (K : Euc[d] → ℝ) (γSP γSV δt δk : ℝ) (P_k : Set (Euc[d])) :
    Set (Euc[d]) :=
  obstacleThresholdSet Ω_up S K γSP γSV δt δk (P_k.indicator 1)

/-- **Exact Linearized Optimality (`Lemma 4.2`, `\label{lemma_2_algorithm}`)**:
For any threshold `δ^k` preserving area `volume.real P^{k+1} = A`, the indicator
`u^{k+1} = 1_{P^{k+1}}` minimizes `obstacleLinearized Ω_up S K γSP γSV δt (·) u^k` over all
`[0, 1]`-valued integrable functions on `Ω_up` of integral `A` (in particular over `𝒦` and `ℬ`). -/
theorem lemma_4_2_threshold_minimizes {d : ℕ}
    {Ω_up : TopologicalSpace.Opens (Euc[d])} (hΩ_fin : volume (Ω_up : Set (Euc[d])) < ∞)
    {S : Set (Euc[d])} (hSm : MeasurableSet S) (hS_fin : volume S < ∞)
    {K : Euc[d] → ℝ} (hK : Integrable K volume) (γSP γSV A : ℝ) {δt δk : ℝ} (hδt : 0 < δt)
    {u_k : Euc[d] → ℝ}
    (hu_m : AEStronglyMeasurable u_k (volume.restrict (Ω_up : Set (Euc[d]))))
    (hu01 : ∀ᵐ x ∂(volume.restrict (Ω_up : Set (Euc[d]))), u_k x ∈ Set.Icc (0 : ℝ) 1)
    (hPm : MeasurableSet (obstacleThresholdSet Ω_up S K γSP γSV δt δk u_k))
    (harea : volume.real (obstacleThresholdSet Ω_up S K γSP γSV δt δk u_k) = A) :
    ∀ u : Euc[d] → ℝ,
      AEStronglyMeasurable u (volume.restrict (Ω_up : Set (Euc[d]))) →
      (∀ᵐ x ∂(volume.restrict (Ω_up : Set (Euc[d]))), u x ∈ Set.Icc (0 : ℝ) 1) →
      (∫ x in (Ω_up : Set (Euc[d])), u x = A) →
      obstacleLinearized Ω_up S K γSP γSV δt
        ((obstacleThresholdSet Ω_up S K γSP γSV δt δk u_k).indicator 1) u_k ≤
        obstacleLinearized Ω_up S K γSP γSV δt u u_k := by
  let P' := obstacleThresholdSet Ω_up S K γSP γSV δt δk u_k
  let u' := P'.indicator (1 : Euc[d] → ℝ)
  have hΩ_m : MeasurableSet (Ω_up : Set (Euc[d])) := Ω_up.isOpen.measurableSet
  have hP'_sub : P' ⊆ (Ω_up : Set (Euc[d])) := fun _ hx ↦ hx.1
  have hu'_m : AEStronglyMeasurable u' (volume.restrict (Ω_up : Set (Euc[d]))) :=
    aestronglyMeasurable_const.indicator hPm
  have hu'_01 : ∀ᵐ x ∂(volume.restrict (Ω_up : Set (Euc[d]))), u' x ∈ Set.Icc (0 : ℝ) 1 :=
    Filter.Eventually.of_forall fun x ↦ by by_cases hx : x ∈ P' <;> simp [u', hx]
  have hu'_fin : volume P' < ∞ := lt_of_le_of_lt (measure_mono hP'_sub) hΩ_fin
  have hi_u' : IntegrableOn u' (Ω_up : Set (Euc[d])) volume :=
    (integrable_indicator_one_euc hPm hu'_fin).integrableOn
  have hu'_int_eq : ∫ x in (Ω_up : Set (Euc[d])), u' x = A := by
    rw [setIntegral_indicator hPm, Set.inter_eq_right.mpr hP'_sub]
    simp only [Pi.one_apply, setIntegral_const, smul_eq_mul, mul_one]
    exact harea
  intro u hum hu_01 huint
  have hi_u : IntegrableOn u (Ω_up : Set (Euc[d])) volume :=
    (integrable_bounded_on hΩ_m hΩ_fin hum (ae_abs_le_one_of_Icc hu_01)).integrableOn.congr_fun
      (fun x hx ↦ by simp [hx]) hΩ_m
  let φ := obstaclePotential Ω_up S K γSP γSV δt u_k
  have hi_u'φ : IntegrableOn (fun x ↦ u' x * φ x) (Ω_up : Set (Euc[d])) volume :=
    integrableOn_mul_obstaclePotential hΩ_fin hSm hS_fin hK γSP γSV hδt hu'_m hu'_01 hu_m hu01
  have hi_uφ : IntegrableOn (fun x ↦ u x * φ x) (Ω_up : Set (Euc[d])) volume :=
    integrableOn_mul_obstaclePotential hΩ_fin hSm hS_fin hK γSP γSV hδt hum hu_01 hu_m hu01
  rw [obstacleLinearized_eq_integral_mul_potential hΩ_fin hSm hS_fin hK γSP γSV hδt
      hu'_m hu'_01 hu_m hu01,
    obstacleLinearized_eq_integral_mul_potential hΩ_fin hSm hS_fin hK γSP γSV hδt
      hum hu_01 hu_m hu01,
    ← sub_nonpos, ← integral_sub hi_u'φ hi_uφ]
  have hsub_eq : (fun x ↦ u' x * φ x - u x * φ x) =
      fun x ↦ (u' x - u x) * (φ x - δk) + δk * (u' x - u x) := by
    ext x; ring
  have h1 : IntegrableOn (fun x ↦ (u' x - u x) * (φ x - δk)) (Ω_up : Set (Euc[d])) volume := by
    have heq : (fun x ↦ (u' x - u x) * (φ x - δk)) =
        fun x ↦ (u' x * φ x - u x * φ x) - δk * (u' x - u x) := by
      ext x; ring
    rw [heq]
    exact (hi_u'φ.sub hi_uφ).sub ((hi_u'.sub hi_u).const_mul δk)
  have h2 : IntegrableOn (fun x ↦ δk * (u' x - u x)) (Ω_up : Set (Euc[d])) volume :=
    (hi_u'.sub hi_u).const_mul δk
  have hnonpos : ∫ x in (Ω_up : Set (Euc[d])), (u' x - u x) * (φ x - δk) ≤ 0 := by
    refine integral_nonpos_of_ae ?_
    have hae : ∀ᵐ x ∂(volume.restrict (Ω_up : Set (Euc[d]))), x ∈ (Ω_up : Set (Euc[d])) :=
      ae_restrict_mem hΩ_m
    filter_upwards [hae, hu_01] with x hxΩ hx01
    by_cases hlt : φ x < δk
    · have hxP' : x ∈ P' := ⟨hxΩ, hlt⟩
      have hu'x : u' x = 1 := by simp [u', hxP']
      rw [hu'x]
      exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hx01.2) (sub_nonpos.mpr hlt.le)
    · have hxP' : x ∉ P' := fun h ↦ hlt h.2
      have hu'x : u' x = 0 := by simp [u', hxP']
      rw [hu'x, zero_sub]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hx01.1)
        (sub_nonneg.mpr (not_lt.mp hlt))
  have hzero : ∫ x in (Ω_up : Set (Euc[d])), δk * (u' x - u x) = 0 := by
    rw [integral_const_mul, integral_sub hi_u' hi_u, hu'_int_eq, huint, sub_self, mul_zero]
  rw [hsub_eq, integral_add h1 h2, hzero, add_zero]
  exact hnonpos

/-- Corollary of Lemma 4.2 over the relaxed convex BV set `𝒦` (`bvRelaxedSet Ω_up A`). -/
theorem lemma_4_2_threshold_minimizes_bvRelaxedSet {d : ℕ}
    {Ω_up : TopologicalSpace.Opens (Euc[d])} (hΩ_fin : volume (Ω_up : Set (Euc[d])) < ∞)
    {S : Set (Euc[d])} (hSm : MeasurableSet S) (hS_fin : volume S < ∞)
    {K : Euc[d] → ℝ} (hK : Integrable K volume) (γSP γSV A : ℝ) {δt δk : ℝ} (hδt : 0 < δt)
    {u_k : Euc[d] → ℝ}
    (hu_m : AEStronglyMeasurable u_k (volume.restrict (Ω_up : Set (Euc[d]))))
    (hu01 : ∀ᵐ x ∂(volume.restrict (Ω_up : Set (Euc[d]))), u_k x ∈ Set.Icc (0 : ℝ) 1)
    (hPm : MeasurableSet (obstacleThresholdSet Ω_up S K γSP γSV δt δk u_k))
    (harea : volume.real (obstacleThresholdSet Ω_up S K γSP γSV δt δk u_k) = A) :
    ∀ u ∈ bvRelaxedSet Ω_up A,
      obstacleLinearized Ω_up S K γSP γSV δt
        ((obstacleThresholdSet Ω_up S K γSP γSV δt δk u_k).indicator 1) u_k ≤
        obstacleLinearized Ω_up S K γSP γSV δt u u_k :=
  fun u ⟨hubv, hu01', huint⟩ ↦
    lemma_4_2_threshold_minimizes hΩ_fin hSm hS_fin hK γSP γSV A hδt hu_m hu01 hPm harea
      u hubv.integrableOn.aestronglyMeasurable hu01' huint

/-! ### 2. Unconditional Energy Stability (`Theorem 4.3`, `\label{thm_stability}`) -/

/-- **Unconditional Energy Stability (`Theorem 4.3`, `\label{thm_stability}`)**:
If `K` is even, integrable, and Fourier-nonnegative (`0 ≤ (fourierKernel K ξ).re`), and
`u_k, u_next` satisfy `0 ≤ u ≤ 1` a.e. on `Ω_up` with `ℒ(u_next, u_k) ≤ ℒ(u_k, u_k)`, then
`E_{δt}(u_next) ≤ E_{δt}(u_k)`. -/
theorem theorem_4_3_energy_stability {d : ℕ}
    {Ω_up : TopologicalSpace.Opens (Euc[d])} (hΩ_fin : volume (Ω_up : Set (Euc[d])) < ∞)
    {S : Set (Euc[d])} (hSm : MeasurableSet S) (hS_fin : volume S < ∞)
    {K : Euc[d] → ℝ} (hKi : Integrable K volume) (heven : ∀ x, K (-x) = K x)
    (hK_hat : ∀ ξ : Euc[d], 0 ≤ (fourierKernel K ξ).re) (γSP γSV : ℝ) {δt : ℝ} (hδt : 0 < δt)
    {u_k u_next : Euc[d] → ℝ}
    (huk_m : AEStronglyMeasurable u_k (volume.restrict (Ω_up : Set (Euc[d]))))
    (huk01 : ∀ᵐ x ∂(volume.restrict (Ω_up : Set (Euc[d]))), u_k x ∈ Set.Icc (0 : ℝ) 1)
    (hun_m : AEStronglyMeasurable u_next (volume.restrict (Ω_up : Set (Euc[d]))))
    (hun01 : ∀ᵐ x ∂(volume.restrict (Ω_up : Set (Euc[d]))), u_next x ∈ Set.Icc (0 : ℝ) 1)
    (hlin : obstacleLinearized Ω_up S K γSP γSV δt u_next u_k ≤
      obstacleLinearized Ω_up S K γSP γSV δt u_k u_k) :
    obstacleEnergy Ω_up S K γSP γSV δt u_next ≤ obstacleEnergy Ω_up S K γSP γSV δt u_k := by
  have huk_b := ae_abs_le_one_of_Icc huk01
  have hun_b := ae_abs_le_one_of_Icc hun01
  have hΩ_m : MeasurableSet (Ω_up : Set (Euc[d])) := Ω_up.isOpen.measurableSet
  have hKδ : Integrable (kernelRescale d K δt) volume := integrable_kernelRescale hKi hδt
  have hKδ_even : ∀ x, kernelRescale d K δt (-x) = kernelRescale d K δt x :=
    kernelRescale_neg heven δt
  have hKδ_hat : ∀ ξ, 0 ≤ (fourierKernel (kernelRescale d K δt) ξ).re := fun ξ ↦ by
    rw [fourierKernel_kernelRescale K hδt ξ]
    exact hK_hat (Real.sqrt δt • ξ)
  let ukE := (Ω_up : Set (Euc[d])).indicator u_k
  let unE := (Ω_up : Set (Euc[d])).indicator u_next
  let w := unE - ukE
  have huk_int : Integrable ukE volume := integrable_bounded_on hΩ_m hΩ_fin huk_m huk_b
  have hun_int : Integrable unE volume := integrable_bounded_on hΩ_m hΩ_fin hun_m hun_b
  have huk_2 : MemLp ukE 2 volume := indicator_ae_memLp_two hΩ_m hΩ_fin huk_m huk_b
  have hun_2 : MemLp unE 2 volume := indicator_ae_memLp_two hΩ_m hΩ_fin hun_m hun_b
  have hquad : 0 ≤ ∫ x : Euc[d], w x * (kernelRescale d K δt ⋆[ContinuousLinearMap.mul ℝ ℝ] w) x :=
    integral_mul_convolution_nonneg_of_fourier_nonneg hKδ hKδ_even hKδ_hat
      (hun_int.sub huk_int) (hun_2.sub huk_2)
  have hcomm : ∫ x : Euc[d], ukE x * (kernelRescale d K δt ⋆[ContinuousLinearMap.mul ℝ ℝ] unE) x =
      ∫ x : Euc[d], unE x * (kernelRescale d K δt ⋆[ContinuousLinearMap.mul ℝ ℝ] ukE) x :=
    integral_mul_convolution_comm hKδ hKδ_even huk_int huk_2 hun_int hun_2
  let K1 := kernelRescale d K δt ⋆[ContinuousLinearMap.mul ℝ ℝ]
    ((Ω_up : Set (Euc[d])).indicator 1)
  let Kuk := kernelRescale d K δt ⋆[ContinuousLinearMap.mul ℝ ℝ] ukE
  let Kun := kernelRescale d K δt ⋆[ContinuousLinearMap.mul ℝ ℝ] unE
  let GS := kernelRescale d (isotropicGaussian d) δt ⋆[ContinuousLinearMap.mul ℝ ℝ] S.indicator 1
  have hconv_sub : ∀ a b : Euc[d] → ℝ,
      AEStronglyMeasurable a (volume.restrict (Ω_up : Set (Euc[d]))) →
      (∀ᵐ x ∂(volume.restrict (Ω_up : Set (Euc[d]))), |a x| ≤ 1) →
      AEStronglyMeasurable b (volume.restrict (Ω_up : Set (Euc[d]))) →
      (∀ᵐ x ∂(volume.restrict (Ω_up : Set (Euc[d]))), |b x| ≤ 1) →
      (kernelRescale d K δt ⋆[ContinuousLinearMap.mul ℝ ℝ]
        ((Ω_up : Set (Euc[d])).indicator (a - b))) =ᵐ[volume]
      fun x ↦ (kernelRescale d K δt ⋆[ContinuousLinearMap.mul ℝ ℝ]
        ((Ω_up : Set (Euc[d])).indicator a)) x -
        (kernelRescale d K δt ⋆[ContinuousLinearMap.mul ℝ ℝ]
          ((Ω_up : Set (Euc[d])).indicator b)) x := by
    intro a b ha_m ha_b hb_m hb_b
    have ia := integrable_bounded_on hΩ_m hΩ_fin ha_m ha_b
    have ib := integrable_bounded_on hΩ_m hΩ_fin hb_m hb_b
    have hae1 := hKδ.ae_convolution_exists (ContinuousLinearMap.mul ℝ ℝ) ia
    have hae2 := hKδ.ae_convolution_exists (ContinuousLinearMap.mul ℝ ℝ) ib
    filter_upwards [hae1, hae2] with x hx1 hx2
    have hind : (Ω_up : Set (Euc[d])).indicator (a - b) =
        (Ω_up : Set (Euc[d])).indicator a - (Ω_up : Set (Euc[d])).indicator b := by
      ext y; by_cases hy : y ∈ (Ω_up : Set (Euc[d])) <;> simp [hy]
    change ∫ y, kernelRescale d K δt y * ((Ω_up : Set (Euc[d])).indicator (a - b)) (x - y) =
      (∫ y, kernelRescale d K δt y * ((Ω_up : Set (Euc[d])).indicator a) (x - y)) -
        (∫ y, kernelRescale d K δt y * ((Ω_up : Set (Euc[d])).indicator b) (x - y))
    have hsplit : ∀ y, kernelRescale d K δt y * ((Ω_up : Set (Euc[d])).indicator (a - b)) (x - y) =
        kernelRescale d K δt y * ((Ω_up : Set (Euc[d])).indicator a) (x - y) -
          kernelRescale d K δt y * ((Ω_up : Set (Euc[d])).indicator b) (x - y) := fun y ↦ by
      have hy := congrFun hind (x - y); simp only [Pi.sub_apply] at hy; rw [hy]; ring
    simp_rw [hsplit]
    have hx1' : Integrable (fun y ↦ kernelRescale d K δt y *
        ((Ω_up : Set (Euc[d])).indicator a) (x - y)) := by
      simpa [ContinuousLinearMap.mul_apply'] using hx1.integrable
    have hx2' : Integrable (fun y ↦ kernelRescale d K δt y *
        ((Ω_up : Set (Euc[d])).indicator b) (x - y)) := by
      simpa [ContinuousLinearMap.mul_apply'] using hx2.integrable
    exact integral_sub hx1' hx2'
  have h1_m : AEStronglyMeasurable (1 : Euc[d] → ℝ) (volume.restrict (Ω_up : Set (Euc[d]))) :=
    aestronglyMeasurable_const
  have h1_b : ∀ᵐ x ∂(volume.restrict (Ω_up : Set (Euc[d]))), |(1 : Euc[d] → ℝ) x| ≤ 1 :=
    Filter.Eventually.of_forall fun _ ↦ by norm_num
  have hGδ : Integrable (kernelRescale d (isotropicGaussian d) δt) volume :=
    integrable_kernelRescale (integrable_isotropicGaussian d) hδt
  have hGS_2 : MemLp GS 2 volume :=
    memLp_two_conv hGδ (integrable_indicator_one_euc hSm hS_fin)
      (memLp_two_indicator_one_euc hSm hS_fin)
  have hE_expand (v : Euc[d] → ℝ)
      (hv_m : AEStronglyMeasurable v (volume.restrict (Ω_up : Set (Euc[d]))))
      (hv01 : ∀ᵐ x ∂(volume.restrict (Ω_up : Set (Euc[d]))), v x ∈ Set.Icc (0 : ℝ) 1) :
      obstacleEnergy Ω_up S K γSP γSV δt v =
        (Real.sqrt δt)⁻¹ *
          ((∫ x in (Ω_up : Set (Euc[d])), v x * K1 x) -
            (∫ x in (Ω_up : Set (Euc[d])), v x *
              (kernelRescale d K δt ⋆[ContinuousLinearMap.mul ℝ ℝ]
                ((Ω_up : Set (Euc[d])).indicator v)) x) +
            (γSP - γSV) * (∫ x in (Ω_up : Set (Euc[d])), v x * GS x) +
            γSV * ∫ x in (Ω_up : Set (Euc[d])), GS x) := by
    have hv_b := ae_abs_le_one_of_Icc hv01
    have hv1_m : AEStronglyMeasurable (1 - v) (volume.restrict (Ω_up : Set (Euc[d]))) :=
      aestronglyMeasurable_const.sub hv_m
    have hv1_b := one_sub_ae_abs_le_one hv01
    have hcs := hconv_sub 1 v h1_m h1_b hv_m hv_b
    have i_vK1 := integrable_mul_conv_on hΩ_m hΩ_fin hKδ hv_m hv_b h1_m h1_b
    have i_vKv := integrable_mul_conv_on hΩ_m hΩ_fin hKδ hv_m hv_b hv_m hv_b
    have i_vGS : IntegrableOn (fun x ↦ v x * GS x) (Ω_up : Set (Euc[d])) volume :=
      ((indicator_ae_memLp_two hΩ_m hΩ_fin hv_m hv_b).integrable_mul hGS_2).integrableOn
        |>.congr_fun (fun x hx ↦ by simp [hx]) hΩ_m
    have i_GS : IntegrableOn GS (Ω_up : Set (Euc[d])) volume :=
      ((indicator_ae_memLp_two hΩ_m hΩ_fin h1_m h1_b).integrable_mul hGS_2).integrableOn
        |>.congr_fun (fun x hx ↦ by simp [hx]) hΩ_m
    rw [obstacleEnergy_def]
    congr 1
    have hae : (fun x ↦ v x * (kernelRescale d K δt ⋆[ContinuousLinearMap.mul ℝ ℝ]
          ((Ω_up : Set (Euc[d])).indicator (1 - v))) x +
          γSP * v x * GS x + γSV * (1 - v x) * GS x) =ᵐ[volume.restrict (Ω_up : Set (Euc[d]))]
        fun x ↦ v x * K1 x - v x * (kernelRescale d K δt ⋆[ContinuousLinearMap.mul ℝ ℝ]
          ((Ω_up : Set (Euc[d])).indicator v)) x + (γSP - γSV) * (v x * GS x) + γSV * GS x := by
      filter_upwards [ae_mono Measure.restrict_le_self hcs] with x hx
      rw [hx]; ring
    have i_vK1' : IntegrableOn (fun x ↦ v x * K1 x) (Ω_up : Set (Euc[d])) volume := i_vK1
    have i_vKv' : IntegrableOn (fun x ↦ v x * (kernelRescale d K δt ⋆[ContinuousLinearMap.mul ℝ ℝ]
        ((Ω_up : Set (Euc[d])).indicator v)) x) (Ω_up : Set (Euc[d])) volume := i_vKv
    have i_sub : IntegrableOn (fun x ↦ v x * K1 x - v x * (kernelRescale d K δt ⋆[
        ContinuousLinearMap.mul ℝ ℝ] ((Ω_up : Set (Euc[d])).indicator v)) x)
        (Ω_up : Set (Euc[d])) volume := i_vK1'.sub i_vKv'
    have i_vGS' : IntegrableOn (fun x ↦ (γSP - γSV) * (v x * GS x))
        (Ω_up : Set (Euc[d])) volume := i_vGS.const_mul (γSP - γSV)
    have i_GS' : IntegrableOn (fun x ↦ γSV * GS x) (Ω_up : Set (Euc[d])) volume :=
      i_GS.const_mul γSV
    have i_lhs : IntegrableOn (fun x ↦ v x * K1 x - v x * (kernelRescale d K δt ⋆[
          ContinuousLinearMap.mul ℝ ℝ] ((Ω_up : Set (Euc[d])).indicator v)) x +
        (γSP - γSV) * (v x * GS x)) (Ω_up : Set (Euc[d])) volume := i_sub.add i_vGS'
    rw [integral_congr_ae hae, integral_add i_lhs i_GS', integral_add i_sub i_vGS',
      integral_sub i_vK1' i_vKv', integral_const_mul, integral_const_mul]
  have hL_expand (v : Euc[d] → ℝ)
      (hv_m : AEStronglyMeasurable v (volume.restrict (Ω_up : Set (Euc[d]))))
      (hv01 : ∀ᵐ x ∂(volume.restrict (Ω_up : Set (Euc[d]))), v x ∈ Set.Icc (0 : ℝ) 1) :
      obstacleLinearized Ω_up S K γSP γSV δt v u_k =
        (Real.sqrt δt)⁻¹ *
          ((∫ x in (Ω_up : Set (Euc[d])), v x * K1 x) -
            2 * (∫ x in (Ω_up : Set (Euc[d])), v x * Kuk x) +
            (γSP - γSV) * (∫ x in (Ω_up : Set (Euc[d])), v x * GS x)) := by
    have hv_b := ae_abs_le_one_of_Icc hv01
    have hu1_m : AEStronglyMeasurable (1 - u_k) (volume.restrict (Ω_up : Set (Euc[d]))) :=
      aestronglyMeasurable_const.sub huk_m
    have hu1_b := one_sub_ae_abs_le_one huk01
    have hcs := hconv_sub 1 u_k h1_m h1_b huk_m huk_b
    have i_vK1 := integrable_mul_conv_on hΩ_m hΩ_fin hKδ hv_m hv_b h1_m h1_b
    have i_vKuk := integrable_mul_conv_on hΩ_m hΩ_fin hKδ hv_m hv_b huk_m huk_b
    have i_vGS : IntegrableOn (fun x ↦ v x * GS x) (Ω_up : Set (Euc[d])) volume :=
      ((indicator_ae_memLp_two hΩ_m hΩ_fin hv_m hv_b).integrable_mul hGS_2).integrableOn
        |>.congr_fun (fun x hx ↦ by simp [hx]) hΩ_m
    have h1 : (∫ x in (Ω_up : Set (Euc[d])), v x *
        ((kernelRescale d K δt ⋆[ContinuousLinearMap.mul ℝ ℝ]
          ((Ω_up : Set (Euc[d])).indicator (1 - u_k))) x + γSP * GS x)) =
        (∫ x in (Ω_up : Set (Euc[d])), v x * K1 x) -
          (∫ x in (Ω_up : Set (Euc[d])), v x * Kuk x) +
          γSP * ∫ x in (Ω_up : Set (Euc[d])), v x * GS x := by
      have hae : (fun x ↦ v x * ((kernelRescale d K δt ⋆[ContinuousLinearMap.mul ℝ ℝ]
            ((Ω_up : Set (Euc[d])).indicator (1 - u_k))) x + γSP * GS x)) =ᵐ[
          volume.restrict (Ω_up : Set (Euc[d]))]
          fun x ↦ v x * K1 x - v x * Kuk x + γSP * (v x * GS x) := by
        filter_upwards [ae_mono Measure.restrict_le_self hcs] with x hx
        rw [hx]; change v x * (K1 x - Kuk x + γSP * GS x) = _; ring
      have i_vK1' : IntegrableOn (fun x ↦ v x * K1 x) (Ω_up : Set (Euc[d])) volume := i_vK1
      have i_vKuk' : IntegrableOn (fun x ↦ v x * Kuk x) (Ω_up : Set (Euc[d])) volume := i_vKuk
      have i_sub1 : IntegrableOn (fun x ↦ v x * K1 x - v x * Kuk x)
          (Ω_up : Set (Euc[d])) volume := i_vK1'.sub i_vKuk'
      rw [integral_congr_ae hae, integral_add i_sub1 (i_vGS.const_mul γSP),
        integral_sub i_vK1' i_vKuk', integral_const_mul]
    have h2 : (∫ x in (Ω_up : Set (Euc[d])), v x * (Kuk x + γSV * GS x)) =
        (∫ x in (Ω_up : Set (Euc[d])), v x * Kuk x) +
          γSV * ∫ x in (Ω_up : Set (Euc[d])), v x * GS x := by
      have heq : (fun x ↦ v x * (Kuk x + γSV * GS x)) =
          fun x ↦ v x * Kuk x + γSV * (v x * GS x) := by ext x; ring
      rw [heq, integral_add i_vKuk (i_vGS.const_mul γSV), integral_const_mul]
    rw [obstacleLinearized, ← mul_sub, h1, h2]
    congr 1; ring
  have hquad_exp : 0 ≤ (∫ x in (Ω_up : Set (Euc[d])), unE x * Kun x) -
      2 * (∫ x in (Ω_up : Set (Euc[d])), unE x * Kuk x) +
      (∫ x in (Ω_up : Set (Euc[d])), ukE x * Kuk x) := by
    have hKuk_2 : MemLp Kuk 2 volume := memLp_two_conv hKδ huk_int huk_2
    have hKun_2 : MemLp Kun 2 volume := memLp_two_conv hKδ hun_int hun_2
    have hconv_w : (kernelRescale d K δt ⋆[ContinuousLinearMap.mul ℝ ℝ] w) =ᵐ[volume]
        fun x ↦ Kun x - Kuk x := by
      have hae1 := hKδ.ae_convolution_exists (ContinuousLinearMap.mul ℝ ℝ) hun_int
      have hae2 := hKδ.ae_convolution_exists (ContinuousLinearMap.mul ℝ ℝ) huk_int
      filter_upwards [hae1, hae2] with x hx1 hx2
      change ∫ t, kernelRescale d K δt t * (unE (x - t) - ukE (x - t)) =
        (∫ t, kernelRescale d K δt t * unE (x - t)) - (∫ t, kernelRescale d K δt t * ukE (x - t))
      simp_rw [mul_sub]
      have hx1' : Integrable (fun t ↦ kernelRescale d K δt t * unE (x - t)) := by
        simpa [ContinuousLinearMap.mul_apply'] using hx1.integrable
      have hx2' : Integrable (fun t ↦ kernelRescale d K δt t * ukE (x - t)) := by
        simpa [ContinuousLinearMap.mul_apply'] using hx2.integrable
      exact integral_sub hx1' hx2'
    have hsplit : (fun x ↦ w x *
          (kernelRescale d K δt ⋆[ContinuousLinearMap.mul ℝ ℝ] w) x) =ᵐ[volume]
        fun x ↦ (unE x * Kun x - unE x * Kuk x) - (ukE x * Kun x - ukE x * Kuk x) := by
      filter_upwards [hconv_w] with x hx
      rw [hx]; dsimp [w]; ring
    have i1 := hun_2.integrable_mul hKun_2
    have i2 := hun_2.integrable_mul hKuk_2
    have i3 := huk_2.integrable_mul hKun_2
    have i4 := huk_2.integrable_mul hKuk_2
    have hquad' : 0 ≤ ∫ x, (unE x * Kun x - unE x * Kuk x) - (ukE x * Kun x - ukE x * Kuk x) :=
      (integral_congr_ae hsplit).symm ▸ hquad
    have hsub := integral_sub (i1.sub i2) (i3.sub i4)
    have hsub1 := integral_sub i1 i2
    have hsub2 := integral_sub i3 i4
    simp only [Pi.sub_apply, Pi.mul_apply] at hsub hsub1 hsub2
    rw [hsub, hsub1, hsub2] at hquad'
    have hrest (a b : Euc[d] → ℝ) :
        (∫ x in (Ω_up : Set (Euc[d])), (Ω_up : Set (Euc[d])).indicator a x * b x) =
        ∫ x : Euc[d], (Ω_up : Set (Euc[d])).indicator a x * b x := by
      rw [← integral_indicator hΩ_m]
      congr 1 with x
      by_cases hx : x ∈ (Ω_up : Set (Euc[d])) <;> simp [hx]
    rw [hrest u_next Kun, hrest u_next Kuk, hrest u_k Kuk]
    linarith [hquad', hcomm]
  have h1 : (∫ x in (Ω_up : Set (Euc[d])), u_next x * Kun x) =
      ∫ x in (Ω_up : Set (Euc[d])), unE x * Kun x :=
    setIntegral_congr_fun hΩ_m fun x hx ↦ by simp [unE, hx]
  have h2 : (∫ x in (Ω_up : Set (Euc[d])), u_next x * Kuk x) =
      ∫ x in (Ω_up : Set (Euc[d])), unE x * Kuk x :=
    setIntegral_congr_fun hΩ_m fun x hx ↦ by simp [unE, hx]
  have h3 : (∫ x in (Ω_up : Set (Euc[d])), u_k x * Kuk x) =
      ∫ x in (Ω_up : Set (Euc[d])), ukE x * Kuk x :=
    setIntegral_congr_fun hΩ_m fun x hx ↦ by simp [ukE, hx]
  rw [hE_expand u_next hun_m hun01, hE_expand u_k huk_m huk01]
  rw [hL_expand u_next hun_m hun01, hL_expand u_k huk_m huk01] at hlin
  have hsqrt_pos : 0 < (Real.sqrt δt)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr hδt)
  have hcore_lin :
      (∫ x in (Ω_up : Set (Euc[d])), u_next x * K1 x) -
        2 * (∫ x in (Ω_up : Set (Euc[d])), u_next x * Kuk x) +
        (γSP - γSV) * (∫ x in (Ω_up : Set (Euc[d])), u_next x * GS x) ≤
      (∫ x in (Ω_up : Set (Euc[d])), u_k x * K1 x) -
        2 * (∫ x in (Ω_up : Set (Euc[d])), u_k x * Kuk x) +
        (γSP - γSV) * (∫ x in (Ω_up : Set (Euc[d])), u_k x * GS x) :=
    (mul_le_mul_iff_right₀ hsqrt_pos).mp (by simpa [mul_comm] using hlin)
  change (Real.sqrt δt)⁻¹ *
      ((∫ x in (Ω_up : Set (Euc[d])), u_next x * K1 x) -
        (∫ x in (Ω_up : Set (Euc[d])), u_next x * Kun x) +
        (γSP - γSV) * (∫ x in (Ω_up : Set (Euc[d])), u_next x * GS x) +
        γSV * ∫ x in (Ω_up : Set (Euc[d])), GS x) ≤
    (Real.sqrt δt)⁻¹ *
      ((∫ x in (Ω_up : Set (Euc[d])), u_k x * K1 x) -
        (∫ x in (Ω_up : Set (Euc[d])), u_k x * Kuk x) +
        (γSP - γSV) * (∫ x in (Ω_up : Set (Euc[d])), u_k x * GS x) +
        γSV * ∫ x in (Ω_up : Set (Euc[d])), GS x)
  refine mul_le_mul_of_nonneg_left ?_ hsqrt_pos.le
  rw [h2, h3] at hcore_lin
  rw [h1, h3]
  linarith [hquad_exp, hcore_lin]

/-- Single-step energy stability for Algorithm 2 (`obstacleStep`): if `P_k ⊆ Ω_up` is measurable
and `P_{k+1} = obstacleStep Ω_up S K γSP γSV δt δk P_k` is measurable with the same area `A`, then
`E_{δt}(1_{P_{k+1}}) ≤ E_{δt}(1_{P_k})`. -/
theorem theorem_4_3_algorithm2_step {d : ℕ}
    {Ω_up : TopologicalSpace.Opens (Euc[d])} (hΩ_fin : volume (Ω_up : Set (Euc[d])) < ∞)
    {S : Set (Euc[d])} (hSm : MeasurableSet S) (hS_fin : volume S < ∞)
    {K : Euc[d] → ℝ} (hKi : Integrable K volume) (heven : ∀ x, K (-x) = K x)
    (hK_hat : ∀ ξ : Euc[d], 0 ≤ (fourierKernel K ξ).re) (γSP γSV A : ℝ) {δt δk : ℝ} (hδt : 0 < δt)
    {P_k : Set (Euc[d])} (hPm : MeasurableSet P_k) (hP_sub : P_k ⊆ (Ω_up : Set (Euc[d])))
    (hP_area : volume.real P_k = A)
    (hnext_m : MeasurableSet (obstacleStep Ω_up S K γSP γSV δt δk P_k))
    (hnext_area : volume.real (obstacleStep Ω_up S K γSP γSV δt δk P_k) = A) :
    obstacleEnergy Ω_up S K γSP γSV δt ((obstacleStep Ω_up S K γSP γSV δt δk P_k).indicator 1) ≤
      obstacleEnergy Ω_up S K γSP γSV δt (P_k.indicator 1) := by
  have huk_m : AEStronglyMeasurable (P_k.indicator (1 : Euc[d] → ℝ))
      (volume.restrict (Ω_up : Set (Euc[d]))) := aestronglyMeasurable_const.indicator hPm
  have huk01 : ∀ᵐ x ∂(volume.restrict (Ω_up : Set (Euc[d]))),
      P_k.indicator (1 : Euc[d] → ℝ) x ∈ Set.Icc (0 : ℝ) 1 :=
    Filter.Eventually.of_forall fun x ↦ by by_cases hx : x ∈ P_k <;> simp [hx]
  have hun_m : AEStronglyMeasurable ((obstacleStep Ω_up S K γSP γSV δt δk P_k).indicator
      (1 : Euc[d] → ℝ)) (volume.restrict (Ω_up : Set (Euc[d]))) :=
    aestronglyMeasurable_const.indicator hnext_m
  have hun01 : ∀ᵐ x ∂(volume.restrict (Ω_up : Set (Euc[d]))),
      (obstacleStep Ω_up S K γSP γSV δt δk P_k).indicator (1 : Euc[d] → ℝ) x ∈
        Set.Icc (0 : ℝ) 1 :=
    Filter.Eventually.of_forall fun x ↦ by
      by_cases hx : x ∈ obstacleStep Ω_up S K γSP γSV δt δk P_k <;> simp [hx]
  have hlin : obstacleLinearized Ω_up S K γSP γSV δt
      ((obstacleStep Ω_up S K γSP γSV δt δk P_k).indicator 1) (P_k.indicator 1) ≤
      obstacleLinearized Ω_up S K γSP γSV δt (P_k.indicator 1) (P_k.indicator 1) := by
    refine lemma_4_2_threshold_minimizes hΩ_fin hSm hS_fin hKi γSP γSV A hδt huk_m huk01
      hnext_m hnext_area _ huk_m huk01 ?_
    rw [setIntegral_indicator hPm, Set.inter_eq_right.mpr hP_sub]
    simp only [Pi.one_apply, setIntegral_const, smul_eq_mul, mul_one]
    exact hP_area
  exact theorem_4_3_energy_stability hΩ_fin hSm hS_fin hKi heven hK_hat γSP γSV hδt
    huk_m huk01 hun_m hun01 hlin

/-- Iterated Algorithm 2 energy monotonicity (`Theorem 4.3` over all `k : ℕ`):
for any area-preserving trajectory `P (k + 1) = obstacleStep Ω_up S K γSP γSV δt (δ k) (P k)`
in `Ω_up`, `E_{δt}(1_{P k}) ≤ E_{δt}(1_{P 0})`. -/
theorem theorem_4_3_algorithm2_iterate {d : ℕ}
    {Ω_up : TopologicalSpace.Opens (Euc[d])} (hΩ_fin : volume (Ω_up : Set (Euc[d])) < ∞)
    {S : Set (Euc[d])} (hSm : MeasurableSet S) (hS_fin : volume S < ∞)
    {K : Euc[d] → ℝ} (hKi : Integrable K volume) (heven : ∀ x, K (-x) = K x)
    (hK_hat : ∀ ξ : Euc[d], 0 ≤ (fourierKernel K ξ).re) (γSP γSV A δt : ℝ) (hδt : 0 < δt)
    (P : ℕ → Set (Euc[d])) (δ : ℕ → ℝ)
    (hstep : ∀ k, P (k + 1) = obstacleStep Ω_up S K γSP γSV δt (δ k) (P k))
    (hPm : ∀ k, MeasurableSet (P k)) (hP_sub : ∀ k, P k ⊆ (Ω_up : Set (Euc[d])))
    (hP_area : ∀ k, volume.real (P k) = A) (k : ℕ) :
    obstacleEnergy Ω_up S K γSP γSV δt ((P k).indicator 1) ≤
      obstacleEnergy Ω_up S K γSP γSV δt ((P 0).indicator 1) := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    have hs := theorem_4_3_algorithm2_step hΩ_fin hSm hS_fin hKi heven hK_hat γSP γSV A hδt
      (hPm k) (hP_sub k) (hP_area k)
      (by rw [← hstep k]; exact hPm (k + 1)) (by rw [← hstep k]; exact hP_area (k + 1))
    rw [← hstep k] at hs
    exact hs.trans ih

/-! ### 3. Discrete Sorting Rule, Algorithm 3, Patterned Substrates, and 2D Benchmark -/

/-- Discrete area-preserving thresholding rule from Section 4.2.1: given a finite grid of `N`
points, an ordered permutation `σ : Equiv.Perm (Fin N)` sorting `φ` in nondecreasing order,
and target count `M ≤ N`, accept the first `M` sorted grid points. -/
def discreteThresholdSet {N : ℕ} (σ : Equiv.Perm (Fin N)) (M : ℕ) : Finset (Fin N) :=
  Finset.univ.filter fun i ↦ (σ.symm i : ℕ) < M

/-- The discrete sorting thresholding rule preserves exact grid-point count `M` when `M ≤ N`. -/
theorem card_discreteThresholdSet {N M : ℕ} (σ : Equiv.Perm (Fin N)) (hM : M ≤ N) :
    (discreteThresholdSet σ M).card = M := by
  have him : discreteThresholdSet σ M =
      Finset.image σ (Finset.univ.filter fun j : Fin N ↦ (j : ℕ) < M) := by
    ext i
    simp only [discreteThresholdSet, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_image]
    exact ⟨fun h ↦ ⟨σ.symm i, h, by simp⟩, fun ⟨j, hj, hij⟩ ↦ by rw [← hij]; simpa using hj⟩
  rw [him, Finset.card_image_of_injective _ σ.injective]
  have hbij : (Finset.univ.filter fun j : Fin N ↦ (j : ℕ) < M) =
      Finset.image (Fin.castLE hM) (Finset.univ : Finset (Fin M)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    exact ⟨fun h ↦ ⟨⟨j, h⟩, Fin.ext rfl⟩, fun ⟨k, hk⟩ ↦ by rw [← hk]; exact k.2⟩
  rw [hbij, Finset.card_image_of_injective _ (Fin.castLE_injective hM), Finset.card_fin]

/-- Discrete thresholding optimality on a finite grid: accepting the first `M` points in
`φ`-sorted order minimizes `∑ i ∈ S, φ i` among all subsets `S` of cardinality `M`. -/
theorem sum_discreteThresholdSet_le {N M : ℕ} {φ : Fin N → ℝ} (σ : Equiv.Perm (Fin N))
    (hsort : ∀ j k : Fin N, j ≤ k → φ (σ j) ≤ φ (σ k)) (hM : M ≤ N)
    {S : Finset (Fin N)} (hS : S.card = M) :
    ∑ i ∈ discreteThresholdSet σ M, φ i ≤ ∑ i ∈ S, φ i := by
  let P := discreteThresholdSet σ M
  have hP : P.card = M := card_discreteThresholdSet σ hM
  let D₁ := P \ S
  let D₂ := S \ P
  have hD_card : D₁.card = D₂.card := by
    have h1 := Finset.card_sdiff_add_card_inter P S
    have h2 := Finset.card_sdiff_add_card_inter S P
    rw [Finset.inter_comm S P] at h2
    linarith [hP, hS]
  rcases D₁.eq_empty_or_nonempty with hD₁ | hD₁
  · have hPS : P = S := by
      have hsub : P ⊆ S := Finset.sdiff_eq_empty_iff_subset.mp hD₁
      exact Finset.eq_of_subset_of_card_le hsub (by rw [hP, hS])
    change ∑ i ∈ P, φ i ≤ ∑ i ∈ S, φ i
    rw [hPS]
  · have hD₂ : D₂.Nonempty := Finset.card_pos.mp (hD_card ▸ Finset.card_pos.mpr hD₁)
    obtain ⟨k₀, hk₀⟩ := D₂.exists_min_image (fun i ↦ (σ.symm i : ℕ)) hD₂
    have hbound : ∀ a ∈ D₁, ∀ b ∈ D₂, φ a ≤ φ b := fun a ha b hb ↦ by
      have ha_lt : (σ.symm a : ℕ) < M :=
        (Finset.mem_filter.mp (Finset.mem_sdiff.mp ha).1).2
      have hb_ge : M ≤ (σ.symm b : ℕ) := by
        have hnot := (Finset.mem_sdiff.mp hb).2
        simpa [P, discreteThresholdSet] using hnot
      have hle : σ.symm a ≤ σ.symm b := Fin.mk_le_mk.mpr (le_trans ha_lt.le hb_ge)
      simpa using hsort (σ.symm a) (σ.symm b) hle
    have hsep : ∀ a ∈ D₁, φ a ≤ φ k₀ := fun a ha ↦ hbound a ha k₀ hk₀.1
    have hsep2 : ∀ b ∈ D₂, φ k₀ ≤ φ b := fun b hb ↦ by
      have hle : σ.symm k₀ ≤ σ.symm b := Fin.mk_le_mk.mpr (hk₀.2 b hb)
      simpa using hsort (σ.symm k₀) (σ.symm b) hle
    have hD₁_le : ∑ a ∈ D₁, φ a ≤ (D₁.card : ℝ) * φ k₀ := by
      calc ∑ a ∈ D₁, φ a ≤ ∑ _a ∈ D₁, φ k₀ := Finset.sum_le_sum hsep
        _ = (D₁.card : ℝ) * φ k₀ := by simp
    have hD₂_ge : (D₂.card : ℝ) * φ k₀ ≤ ∑ b ∈ D₂, φ b := by
      calc (D₂.card : ℝ) * φ k₀ = ∑ _b ∈ D₂, φ k₀ := by simp
        _ ≤ ∑ b ∈ D₂, φ b := Finset.sum_le_sum hsep2
    have hsum₁ := Finset.sum_inter_add_sum_sdiff P S φ
    have hsum₂ := Finset.sum_inter_add_sum_sdiff S P φ
    change ∑ i ∈ P, φ i ≤ ∑ i ∈ S, φ i
    rw [Finset.inter_comm S P] at hsum₂
    rw [hD_card] at hD₁_le
    linarith

/-- State of Algorithm 3 (time-step halving scheme for contact angle accuracy, §4.2.2). -/
@[ext]
structure TimeHalvingIterate (d : ℕ) where
  /-- Current particle region `P^k`. -/
  current : Set (Euc[d])
  /-- Last reference particle region `P^*` at the most recent time-step halving. -/
  anchor : Set (Euc[d])
  /-- Current time step `δt^k > 0`. -/
  dt : ℝ
  /-- Termination flag. -/
  terminated : Bool

/-- One iteration of Algorithm 3 given an area-preserving threshold `δk` and tolerance `τ > 0`.
Here `|P - P'|` in Algorithm 3 denotes the area `volume.real (symmDiff P P')` of the symmetric
difference (Section 4.2.2). -/
noncomputable def alg3Step {d : ℕ} (Ω_up : TopologicalSpace.Opens (Euc[d]))
    (S : Set (Euc[d])) (K : Euc[d] → ℝ) (γSP γSV τ δk : ℝ) (st : TimeHalvingIterate d) :
    TimeHalvingIterate d :=
  if st.terminated then st
  else
    let next := obstacleStep Ω_up S K γSP γSV st.dt δk st.current
    if τ < volume.real (symmDiff st.current next) then
      ⟨next, st.anchor, st.dt, false⟩
    else if τ ≤ volume.real (symmDiff st.anchor next) then
      ⟨next, next, st.dt / 2, false⟩
    else
      ⟨next, st.anchor, st.dt, true⟩

/-- Time steps in Algorithm 3 are monotonically nonincreasing (`δt^{k+1} ≤ δt^k`). -/
theorem alg3Step_dt_le {d : ℕ} (Ω_up : TopologicalSpace.Opens (Euc[d]))
    (S : Set (Euc[d])) (K : Euc[d] → ℝ) (γSP γSV τ δk : ℝ) {st : TimeHalvingIterate d}
    (hdt : 0 ≤ st.dt) :
    (alg3Step Ω_up S K γSP γSV τ δk st).dt ≤ st.dt := by
  dsimp [alg3Step]
  split_ifs <;> linarith

/-- Energy stability along every active step of Algorithm 3 (`E_{δt^k}(1_{P^{k+1}}) ≤
E_{δt^k}(1_{P^k})`). -/
theorem alg3Step_energy_le {d : ℕ}
    {Ω_up : TopologicalSpace.Opens (Euc[d])} (hΩ_fin : volume (Ω_up : Set (Euc[d])) < ∞)
    {S : Set (Euc[d])} (hSm : MeasurableSet S) (hS_fin : volume S < ∞)
    {K : Euc[d] → ℝ} (hKi : Integrable K volume) (heven : ∀ x, K (-x) = K x)
    (hK_hat : ∀ ξ : Euc[d], 0 ≤ (fourierKernel K ξ).re) (γSP γSV τ A δk : ℝ)
    {st : TimeHalvingIterate d} (hdt : 0 < st.dt) (hterm : st.terminated = false)
    (hPm : MeasurableSet st.current) (hP_sub : st.current ⊆ (Ω_up : Set (Euc[d])))
    (hP_area : volume.real st.current = A)
    (hnext_m : MeasurableSet (obstacleStep Ω_up S K γSP γSV st.dt δk st.current))
    (hnext_area : volume.real (obstacleStep Ω_up S K γSP γSV st.dt δk st.current) = A) :
    obstacleEnergy Ω_up S K γSP γSV st.dt
        ((alg3Step Ω_up S K γSP γSV τ δk st).current.indicator 1) ≤
      obstacleEnergy Ω_up S K γSP γSV st.dt (st.current.indicator 1) := by
  have hcur_eq : (alg3Step Ω_up S K γSP γSV τ δk st).current =
      obstacleStep Ω_up S K γSP γSV st.dt δk st.current := by
    dsimp [alg3Step]
    simp only [hterm, Bool.false_eq_true, ↓reduceIte]
    split_ifs <;> rfl
  rw [hcur_eq]
  exact theorem_4_3_algorithm2_step hΩ_fin hSm hS_fin hKi heven hK_hat γSP γSV A hdt
    hPm hP_sub hP_area hnext_m hnext_area

/-- Patterned-substrate three-phase energy (`§4.2.3`): replaces `(γSP - γSV) G_{δt}*1_S` with
`γS₁ G_{δt}*1_{S₁} + γS₂ G_{δt}*1_{S₂}` on two substrate regions `S₁, S₂` (plus the constant
`γSV` baseline offset when comparing with uniform substrates). -/
noncomputable def patternedEnergy {d : ℕ} (Ω_up : TopologicalSpace.Opens (Euc[d]))
    (S₁ S₂ : Set (Euc[d])) (K : Euc[d] → ℝ) (γS₁ γS₂ δt : ℝ) (u : Euc[d] → ℝ) : ℝ :=
  (Real.sqrt δt)⁻¹ * ∫ x in (Ω_up : Set (Euc[d])),
    u x * (kernelRescale d K δt ⋆[ContinuousLinearMap.mul ℝ ℝ]
      ((Ω_up : Set (Euc[d])).indicator (1 - u))) x +
    u x * (γS₁ * (kernelRescale d (isotropicGaussian d) δt ⋆[ContinuousLinearMap.mul ℝ ℝ]
      S₁.indicator 1) x +
      γS₂ * (kernelRescale d (isotropicGaussian d) δt ⋆[ContinuousLinearMap.mul ℝ ℝ]
        S₂.indicator 1) x)

/-- Patterned-substrate thresholding potential `ϕ^k_{\mathrm{pat}}(x)` (`§4.2.3`). -/
noncomputable def patternedPotential {d : ℕ} (Ω_up : TopologicalSpace.Opens (Euc[d]))
    (S₁ S₂ : Set (Euc[d])) (K : Euc[d] → ℝ) (γS₁ γS₂ δt : ℝ)
    (u_k : Euc[d] → ℝ) (x : Euc[d]) : ℝ :=
  (Real.sqrt δt)⁻¹ *
    ((kernelRescale d K δt ⋆[ContinuousLinearMap.mul ℝ ℝ]
      ((Ω_up : Set (Euc[d])).indicator (1 - 2 • u_k))) x +
      γS₁ * (kernelRescale d (isotropicGaussian d) δt ⋆[ContinuousLinearMap.mul ℝ ℝ]
        S₁.indicator 1) x +
      γS₂ * (kernelRescale d (isotropicGaussian d) δt ⋆[ContinuousLinearMap.mul ℝ ℝ]
        S₂.indicator 1) x)

/-- Patterned-substrate linearized functional `∫_{Ω_up} v(x) ϕ^k_{\mathrm{pat}}(x) dx`. -/
noncomputable def patternedLinearized {d : ℕ} (Ω_up : TopologicalSpace.Opens (Euc[d]))
    (S₁ S₂ : Set (Euc[d])) (K : Euc[d] → ℝ) (γS₁ γS₂ δt : ℝ)
    (v u_k : Euc[d] → ℝ) : ℝ :=
  ∫ x in (Ω_up : Set (Euc[d])), v x * patternedPotential Ω_up S₁ S₂ K γS₁ γS₂ δt u_k x

/-- Consistency of `patternedEnergy` with `obstacleEnergy` when `S₁ ⊔ S₂ = S` and
`γS₁ = γS₂ = γSP - γSV` (modulo the `u`-independent substrate baseline `γSV ∫ G_{δt}*1_S`). -/
theorem patternedEnergy_eq_obstacleEnergy_of_const {d : ℕ}
    {Ω_up : TopologicalSpace.Opens (Euc[d])} (hΩ_fin : volume (Ω_up : Set (Euc[d])) < ∞)
    {S₁ S₂ : Set (Euc[d])} (hS₁m : MeasurableSet S₁) (hS₂m : MeasurableSet S₂)
    (hS₁_fin : volume S₁ < ∞) (hS₂_fin : volume S₂ < ∞) (hdisj : Disjoint S₁ S₂)
    {K : Euc[d] → ℝ} (hK : Integrable K volume) (γSP γSV : ℝ) {δt : ℝ} (hδt : 0 < δt)
    {u : Euc[d] → ℝ}
    (hu_m : AEStronglyMeasurable u (volume.restrict (Ω_up : Set (Euc[d]))))
    (hu01 : ∀ᵐ x ∂(volume.restrict (Ω_up : Set (Euc[d]))), u x ∈ Set.Icc (0 : ℝ) 1) :
    patternedEnergy Ω_up S₁ S₂ K (γSP - γSV) (γSP - γSV) δt u +
      (Real.sqrt δt)⁻¹ * γSV * ∫ x in (Ω_up : Set (Euc[d])),
        (kernelRescale d (isotropicGaussian d) δt ⋆[ContinuousLinearMap.mul ℝ ℝ]
          (S₁ ∪ S₂).indicator 1) x =
      obstacleEnergy Ω_up (S₁ ∪ S₂) K γSP γSV δt u := by
  have hΩ_m : MeasurableSet (Ω_up : Set (Euc[d])) := Ω_up.isOpen.measurableSet
  have hKδ : Integrable (kernelRescale d K δt) volume := integrable_kernelRescale hK hδt
  have hGδ : Integrable (kernelRescale d (isotropicGaussian d) δt) volume :=
    integrable_kernelRescale (integrable_isotropicGaussian d) hδt
  have hS₁_int := integrable_indicator_one_euc hS₁m hS₁_fin
  have hS₂_int := integrable_indicator_one_euc hS₂m hS₂_fin
  have hconv_union : (kernelRescale d (isotropicGaussian d) δt ⋆[ContinuousLinearMap.mul ℝ ℝ]
        (S₁ ∪ S₂).indicator 1) =ᵐ[volume]
      fun x ↦ (kernelRescale d (isotropicGaussian d) δt ⋆[ContinuousLinearMap.mul ℝ ℝ]
        S₁.indicator 1) x +
        (kernelRescale d (isotropicGaussian d) δt ⋆[ContinuousLinearMap.mul ℝ ℝ]
          S₂.indicator 1) x := by
    have hae1 := hGδ.ae_convolution_exists (ContinuousLinearMap.mul ℝ ℝ) hS₁_int
    have hae2 := hGδ.ae_convolution_exists (ContinuousLinearMap.mul ℝ ℝ) hS₂_int
    filter_upwards [hae1, hae2] with x hx1 hx2
    have hind : (S₁ ∪ S₂).indicator (1 : Euc[d] → ℝ) = S₁.indicator 1 + S₂.indicator 1 := by
      ext y
      by_cases h1 : y ∈ S₁
      · have h2 : y ∉ S₂ := Set.disjoint_left.mp hdisj h1
        simp [h1, h2]
      · by_cases h2 : y ∈ S₂ <;> simp [h1, h2]
    change ∫ y, kernelRescale d (isotropicGaussian d) δt y *
        ((S₁ ∪ S₂).indicator (1 : Euc[d] → ℝ)) (x - y) =
      (∫ y, kernelRescale d (isotropicGaussian d) δt y * S₁.indicator (1 : Euc[d] → ℝ) (x - y)) +
        (∫ y, kernelRescale d (isotropicGaussian d) δt y * S₂.indicator (1 : Euc[d] → ℝ) (x - y))
    have hsplit : ∀ y, kernelRescale d (isotropicGaussian d) δt y *
          ((S₁ ∪ S₂).indicator (1 : Euc[d] → ℝ)) (x - y) =
        kernelRescale d (isotropicGaussian d) δt y * S₁.indicator (1 : Euc[d] → ℝ) (x - y) +
          kernelRescale d (isotropicGaussian d) δt y * S₂.indicator (1 : Euc[d] → ℝ) (x - y) :=
      fun y ↦ by
        have hy := congrFun hind (x - y); simp only [Pi.add_apply] at hy; rw [hy]; ring
    simp_rw [hsplit]
    have hx1' : Integrable (fun y ↦ kernelRescale d (isotropicGaussian d) δt y *
        S₁.indicator (1 : Euc[d] → ℝ) (x - y)) := by
      simpa [ContinuousLinearMap.mul_apply'] using hx1.integrable
    have hx2' : Integrable (fun y ↦ kernelRescale d (isotropicGaussian d) δt y *
        S₂.indicator (1 : Euc[d] → ℝ) (x - y)) := by
      simpa [ContinuousLinearMap.mul_apply'] using hx2.integrable
    exact integral_add hx1' hx2'
  let GS := kernelRescale d (isotropicGaussian d) δt ⋆[ContinuousLinearMap.mul ℝ ℝ]
    (S₁ ∪ S₂).indicator 1
  have hS_fin : volume (S₁ ∪ S₂) < ∞ :=
    lt_of_le_of_lt (measure_union_le S₁ S₂) (ENNReal.add_lt_top.mpr ⟨hS₁_fin, hS₂_fin⟩)
  have hGS_2 : MemLp GS 2 volume :=
    memLp_two_conv hGδ (integrable_indicator_one_euc (hS₁m.union hS₂m) hS_fin)
      (memLp_two_indicator_one_euc (hS₁m.union hS₂m) hS_fin)
  have hu_b := ae_abs_le_one_of_Icc hu01
  have h1u_m : AEStronglyMeasurable (1 - u) (volume.restrict (Ω_up : Set (Euc[d]))) :=
    aestronglyMeasurable_const.sub hu_m
  have h1u_b := one_sub_ae_abs_le_one hu01
  have i_uK1u := integrable_mul_conv_on hΩ_m hΩ_fin hKδ hu_m hu_b h1u_m h1u_b
  have i_uGS : IntegrableOn (fun x ↦ (γSP - γSV) * (u x * GS x)) (Ω_up : Set (Euc[d])) volume :=
    ((indicator_ae_memLp_two hΩ_m hΩ_fin hu_m hu_b).integrable_mul hGS_2).const_mul (γSP - γSV)
      |>.integrableOn.congr_fun (fun x hx ↦ by simp [hx]) hΩ_m
  have h1_m : AEStronglyMeasurable (1 : Euc[d] → ℝ) (volume.restrict (Ω_up : Set (Euc[d]))) :=
    aestronglyMeasurable_const
  have h1_b : ∀ᵐ x ∂(volume.restrict (Ω_up : Set (Euc[d]))), |(1 : Euc[d] → ℝ) x| ≤ 1 :=
    Filter.Eventually.of_forall fun _ ↦ by norm_num
  have i_GS : IntegrableOn GS (Ω_up : Set (Euc[d])) volume :=
    ((indicator_ae_memLp_two hΩ_m hΩ_fin h1_m h1_b).integrable_mul hGS_2).integrableOn
      |>.congr_fun (fun x hx ↦ by simp [hx]) hΩ_m
  have hE_pat : patternedEnergy Ω_up S₁ S₂ K (γSP - γSV) (γSP - γSV) δt u =
      (Real.sqrt δt)⁻¹ * ∫ x in (Ω_up : Set (Euc[d])),
        u x * (kernelRescale d K δt ⋆[ContinuousLinearMap.mul ℝ ℝ]
          ((Ω_up : Set (Euc[d])).indicator (1 - u))) x +
        (γSP - γSV) * (u x * GS x) := by
    rw [patternedEnergy]
    congr 1
    refine setIntegral_congr_ae hΩ_m ?_
    filter_upwards [hconv_union] with x hx _
    dsimp [GS] at hx ⊢
    rw [hx]; ring
  have hi_uK1u_add : IntegrableOn (fun x ↦ u x * (kernelRescale d K δt ⋆[
        ContinuousLinearMap.mul ℝ ℝ] ((Ω_up : Set (Euc[d])).indicator (1 - u))) x +
        (γSP - γSV) * (u x * GS x)) (Ω_up : Set (Euc[d])) volume := i_uK1u.add i_uGS
  have hi_GS_mul : IntegrableOn (fun x ↦ γSV * GS x) (Ω_up : Set (Euc[d])) volume :=
    i_GS.const_mul γSV
  rw [hE_pat, obstacleEnergy_def, mul_assoc ((Real.sqrt δt)⁻¹) γSV, ← integral_const_mul γSV,
    ← mul_add, ← integral_add hi_uK1u_add hi_GS_mul]
  congr 1
  refine setIntegral_congr_fun hΩ_m fun x _ ↦ ?_
  dsimp [GS]; ring

/-- Energy stability for patterned substrates (`§4.2.3`): if `K` is even, integrable, and
Fourier-nonnegative and `patternedLinearized ... u_next u_k ≤ patternedLinearized ... u_k u_k`,
then `patternedEnergy ... u_next ≤ patternedEnergy ... u_k`. -/
theorem patternedEnergy_stability {d : ℕ}
    {Ω_up : TopologicalSpace.Opens (Euc[d])} (hΩ_fin : volume (Ω_up : Set (Euc[d])) < ∞)
    {S₁ S₂ : Set (Euc[d])} (hS₁m : MeasurableSet S₁) (hS₂m : MeasurableSet S₂)
    (hS₁_fin : volume S₁ < ∞) (hS₂_fin : volume S₂ < ∞)
    {K : Euc[d] → ℝ} (hKi : Integrable K volume) (heven : ∀ x, K (-x) = K x)
    (hK_hat : ∀ ξ : Euc[d], 0 ≤ (fourierKernel K ξ).re) (γS₁ γS₂ : ℝ) {δt : ℝ} (hδt : 0 < δt)
    {u_k u_next : Euc[d] → ℝ}
    (huk_m : AEStronglyMeasurable u_k (volume.restrict (Ω_up : Set (Euc[d]))))
    (huk01 : ∀ᵐ x ∂(volume.restrict (Ω_up : Set (Euc[d]))), u_k x ∈ Set.Icc (0 : ℝ) 1)
    (hun_m : AEStronglyMeasurable u_next (volume.restrict (Ω_up : Set (Euc[d]))))
    (hun01 : ∀ᵐ x ∂(volume.restrict (Ω_up : Set (Euc[d]))), u_next x ∈ Set.Icc (0 : ℝ) 1)
    (hlin : patternedLinearized Ω_up S₁ S₂ K γS₁ γS₂ δt u_next u_k ≤
      patternedLinearized Ω_up S₁ S₂ K γS₁ γS₂ δt u_k u_k) :
    patternedEnergy Ω_up S₁ S₂ K γS₁ γS₂ δt u_next ≤
      patternedEnergy Ω_up S₁ S₂ K γS₁ γS₂ δt u_k := by
  have huk_b := ae_abs_le_one_of_Icc huk01
  have hun_b := ae_abs_le_one_of_Icc hun01
  have hΩ_m : MeasurableSet (Ω_up : Set (Euc[d])) := Ω_up.isOpen.measurableSet
  have hKδ : Integrable (kernelRescale d K δt) volume := integrable_kernelRescale hKi hδt
  have hGδ : Integrable (kernelRescale d (isotropicGaussian d) δt) volume :=
    integrable_kernelRescale (integrable_isotropicGaussian d) hδt
  have hKδ_even : ∀ x, kernelRescale d K δt (-x) = kernelRescale d K δt x :=
    kernelRescale_neg heven δt
  have hKδ_hat : ∀ ξ, 0 ≤ (fourierKernel (kernelRescale d K δt) ξ).re := fun ξ ↦ by
    rw [fourierKernel_kernelRescale K hδt ξ]
    exact hK_hat (Real.sqrt δt • ξ)
  let ukE := (Ω_up : Set (Euc[d])).indicator u_k
  let unE := (Ω_up : Set (Euc[d])).indicator u_next
  let w := unE - ukE
  have huk_int : Integrable ukE volume := integrable_bounded_on hΩ_m hΩ_fin huk_m huk_b
  have hun_int : Integrable unE volume := integrable_bounded_on hΩ_m hΩ_fin hun_m hun_b
  have huk_2 : MemLp ukE 2 volume := indicator_ae_memLp_two hΩ_m hΩ_fin huk_m huk_b
  have hun_2 : MemLp unE 2 volume := indicator_ae_memLp_two hΩ_m hΩ_fin hun_m hun_b
  have hquad : 0 ≤ ∫ x : Euc[d], w x * (kernelRescale d K δt ⋆[ContinuousLinearMap.mul ℝ ℝ] w) x :=
    integral_mul_convolution_nonneg_of_fourier_nonneg hKδ hKδ_even hKδ_hat
      (hun_int.sub huk_int) (hun_2.sub huk_2)
  have hcomm : ∫ x : Euc[d], ukE x * (kernelRescale d K δt ⋆[ContinuousLinearMap.mul ℝ ℝ] unE) x =
      ∫ x : Euc[d], unE x * (kernelRescale d K δt ⋆[ContinuousLinearMap.mul ℝ ℝ] ukE) x :=
    integral_mul_convolution_comm hKδ hKδ_even huk_int huk_2 hun_int hun_2
  let K1 := kernelRescale d K δt ⋆[ContinuousLinearMap.mul ℝ ℝ]
    ((Ω_up : Set (Euc[d])).indicator 1)
  let Kuk := kernelRescale d K δt ⋆[ContinuousLinearMap.mul ℝ ℝ] ukE
  let Kun := kernelRescale d K δt ⋆[ContinuousLinearMap.mul ℝ ℝ] unE
  let GS₁ := kernelRescale d (isotropicGaussian d) δt ⋆[ContinuousLinearMap.mul ℝ ℝ] S₁.indicator 1
  let GS₂ := kernelRescale d (isotropicGaussian d) δt ⋆[ContinuousLinearMap.mul ℝ ℝ] S₂.indicator 1
  have hGS₁_2 : MemLp GS₁ 2 volume :=
    memLp_two_conv hGδ (integrable_indicator_one_euc hS₁m hS₁_fin)
      (memLp_two_indicator_one_euc hS₁m hS₁_fin)
  have hGS₂_2 : MemLp GS₂ 2 volume :=
    memLp_two_conv hGδ (integrable_indicator_one_euc hS₂m hS₂_fin)
      (memLp_two_indicator_one_euc hS₂m hS₂_fin)
  have h1_m : AEStronglyMeasurable (1 : Euc[d] → ℝ) (volume.restrict (Ω_up : Set (Euc[d]))) :=
    aestronglyMeasurable_const
  have h1_b : ∀ᵐ x ∂(volume.restrict (Ω_up : Set (Euc[d]))), |(1 : Euc[d] → ℝ) x| ≤ 1 :=
    Filter.Eventually.of_forall fun _ ↦ by norm_num
  have hE_exp (v : Euc[d] → ℝ)
      (hv_m : AEStronglyMeasurable v (volume.restrict (Ω_up : Set (Euc[d]))))
      (hv01 : ∀ᵐ x ∂(volume.restrict (Ω_up : Set (Euc[d]))), v x ∈ Set.Icc (0 : ℝ) 1) :
      patternedEnergy Ω_up S₁ S₂ K γS₁ γS₂ δt v =
        (Real.sqrt δt)⁻¹ *
          ((∫ x in (Ω_up : Set (Euc[d])), v x * K1 x) -
            (∫ x in (Ω_up : Set (Euc[d])), v x *
              (kernelRescale d K δt ⋆[ContinuousLinearMap.mul ℝ ℝ]
                ((Ω_up : Set (Euc[d])).indicator v)) x) +
            γS₁ * (∫ x in (Ω_up : Set (Euc[d])), v x * GS₁ x) +
            γS₂ * (∫ x in (Ω_up : Set (Euc[d])), v x * GS₂ x)) := by
    have hv_b := ae_abs_le_one_of_Icc hv01
    have hv1_m : AEStronglyMeasurable (1 - v) (volume.restrict (Ω_up : Set (Euc[d]))) :=
      aestronglyMeasurable_const.sub hv_m
    have hv1_b := one_sub_ae_abs_le_one hv01
    have hcs : (kernelRescale d K δt ⋆[ContinuousLinearMap.mul ℝ ℝ]
          ((Ω_up : Set (Euc[d])).indicator (1 - v))) =ᵐ[volume]
        fun x ↦ K1 x - (kernelRescale d K δt ⋆[ContinuousLinearMap.mul ℝ ℝ]
          ((Ω_up : Set (Euc[d])).indicator v)) x := by
      have hae1 := hKδ.ae_convolution_exists (ContinuousLinearMap.mul ℝ ℝ)
        (integrable_bounded_on hΩ_m hΩ_fin h1_m h1_b)
      have hae2 := hKδ.ae_convolution_exists (ContinuousLinearMap.mul ℝ ℝ)
        (integrable_bounded_on hΩ_m hΩ_fin hv_m hv_b)
      filter_upwards [hae1, hae2] with x hx1 hx2
      have hind : (Ω_up : Set (Euc[d])).indicator (1 - v) =
          (Ω_up : Set (Euc[d])).indicator 1 - (Ω_up : Set (Euc[d])).indicator v := by
        ext y; by_cases hy : y ∈ (Ω_up : Set (Euc[d])) <;> simp [hy]
      change ∫ y, kernelRescale d K δt y * ((Ω_up : Set (Euc[d])).indicator (1 - v)) (x - y) =
        (∫ y, kernelRescale d K δt y * ((Ω_up : Set (Euc[d])).indicator 1) (x - y)) -
          (∫ y, kernelRescale d K δt y * ((Ω_up : Set (Euc[d])).indicator v) (x - y))
      have hsplit : ∀ y,
            kernelRescale d K δt y * ((Ω_up : Set (Euc[d])).indicator (1 - v)) (x - y) =
          kernelRescale d K δt y * ((Ω_up : Set (Euc[d])).indicator 1) (x - y) -
            kernelRescale d K δt y * ((Ω_up : Set (Euc[d])).indicator v) (x - y) := fun y ↦ by
        have hy := congrFun hind (x - y); simp only [Pi.sub_apply] at hy; rw [hy]; ring
      simp_rw [hsplit]
      have hx1' : Integrable (fun y ↦ kernelRescale d K δt y *
          ((Ω_up : Set (Euc[d])).indicator (1 : Euc[d] → ℝ)) (x - y)) := by
        simpa [ContinuousLinearMap.mul_apply'] using hx1.integrable
      have hx2' : Integrable (fun y ↦ kernelRescale d K δt y *
          ((Ω_up : Set (Euc[d])).indicator v) (x - y)) := by
        simpa [ContinuousLinearMap.mul_apply'] using hx2.integrable
      exact integral_sub hx1' hx2'
    have i_vK1 := integrable_mul_conv_on hΩ_m hΩ_fin hKδ hv_m hv_b h1_m h1_b
    have i_vKv := integrable_mul_conv_on hΩ_m hΩ_fin hKδ hv_m hv_b hv_m hv_b
    have i_vG1 : IntegrableOn (fun x ↦ v x * GS₁ x) (Ω_up : Set (Euc[d])) volume :=
      ((indicator_ae_memLp_two hΩ_m hΩ_fin hv_m hv_b).integrable_mul hGS₁_2).integrableOn
        |>.congr_fun (fun x hx ↦ by simp [hx]) hΩ_m
    have i_vG2 : IntegrableOn (fun x ↦ v x * GS₂ x) (Ω_up : Set (Euc[d])) volume :=
      ((indicator_ae_memLp_two hΩ_m hΩ_fin hv_m hv_b).integrable_mul hGS₂_2).integrableOn
        |>.congr_fun (fun x hx ↦ by simp [hx]) hΩ_m
    rw [patternedEnergy]
    congr 1
    have hae : (fun x ↦ v x * (kernelRescale d K δt ⋆[ContinuousLinearMap.mul ℝ ℝ]
          ((Ω_up : Set (Euc[d])).indicator (1 - v))) x +
          v x * (γS₁ * GS₁ x + γS₂ * GS₂ x)) =ᵐ[volume.restrict (Ω_up : Set (Euc[d]))]
        fun x ↦ v x * K1 x - v x * (kernelRescale d K δt ⋆[ContinuousLinearMap.mul ℝ ℝ]
          ((Ω_up : Set (Euc[d])).indicator v)) x +
          γS₁ * (v x * GS₁ x) + γS₂ * (v x * GS₂ x) := by
      filter_upwards [ae_mono Measure.restrict_le_self hcs] with x hx
      rw [hx]; ring
    have i_vK1' : IntegrableOn (fun x ↦ v x * K1 x) (Ω_up : Set (Euc[d])) volume := i_vK1
    have i_vKv' : IntegrableOn (fun x ↦ v x * (kernelRescale d K δt ⋆[ContinuousLinearMap.mul ℝ ℝ]
        ((Ω_up : Set (Euc[d])).indicator v)) x) (Ω_up : Set (Euc[d])) volume := i_vKv
    have i_sub : IntegrableOn (fun x ↦ v x * K1 x - v x * (kernelRescale d K δt ⋆[
        ContinuousLinearMap.mul ℝ ℝ] ((Ω_up : Set (Euc[d])).indicator v)) x)
        (Ω_up : Set (Euc[d])) volume := i_vK1'.sub i_vKv'
    have i_vG1' : IntegrableOn (fun x ↦ γS₁ * (v x * GS₁ x)) (Ω_up : Set (Euc[d])) volume :=
      i_vG1.const_mul γS₁
    have i_vG2' : IntegrableOn (fun x ↦ γS₂ * (v x * GS₂ x)) (Ω_up : Set (Euc[d])) volume :=
      i_vG2.const_mul γS₂
    have i_lhs : IntegrableOn (fun x ↦ v x * K1 x - v x * (kernelRescale d K δt ⋆[
          ContinuousLinearMap.mul ℝ ℝ] ((Ω_up : Set (Euc[d])).indicator v)) x +
        γS₁ * (v x * GS₁ x)) (Ω_up : Set (Euc[d])) volume := i_sub.add i_vG1'
    rw [integral_congr_ae hae, integral_add i_lhs i_vG2', integral_add i_sub i_vG1',
      integral_sub i_vK1' i_vKv', integral_const_mul, integral_const_mul]
  have hL_exp (v : Euc[d] → ℝ)
      (hv_m : AEStronglyMeasurable v (volume.restrict (Ω_up : Set (Euc[d]))))
      (hv01 : ∀ᵐ x ∂(volume.restrict (Ω_up : Set (Euc[d]))), v x ∈ Set.Icc (0 : ℝ) 1) :
      patternedLinearized Ω_up S₁ S₂ K γS₁ γS₂ δt v u_k =
        (Real.sqrt δt)⁻¹ *
          ((∫ x in (Ω_up : Set (Euc[d])), v x * K1 x) -
            2 * (∫ x in (Ω_up : Set (Euc[d])), v x * Kuk x) +
            γS₁ * (∫ x in (Ω_up : Set (Euc[d])), v x * GS₁ x) +
            γS₂ * (∫ x in (Ω_up : Set (Euc[d])), v x * GS₂ x)) := by
    have hv_b := ae_abs_le_one_of_Icc hv01
    have hcs : (kernelRescale d K δt ⋆[ContinuousLinearMap.mul ℝ ℝ]
          ((Ω_up : Set (Euc[d])).indicator (1 - 2 • u_k))) =ᵐ[volume]
        fun x ↦ K1 x - 2 * Kuk x := by
      have hae1 := hKδ.ae_convolution_exists (ContinuousLinearMap.mul ℝ ℝ)
        (integrable_bounded_on hΩ_m hΩ_fin h1_m h1_b)
      have hae2 := hKδ.ae_convolution_exists (ContinuousLinearMap.mul ℝ ℝ) huk_int
      filter_upwards [hae1, hae2] with x hx1 hx2
      have hind : (Ω_up : Set (Euc[d])).indicator ((1 : Euc[d] → ℝ) - 2 • u_k) =
          (Ω_up : Set (Euc[d])).indicator (1 : Euc[d] → ℝ) - (2 : ℝ) • ukE := by
        ext y
        by_cases hy : y ∈ (Ω_up : Set (Euc[d]))
        · simp [ukE, hy, two_smul]
        · simp [ukE, hy]
      change ∫ y, kernelRescale d K δt y *
          ((Ω_up : Set (Euc[d])).indicator ((1 : Euc[d] → ℝ) - 2 • u_k)) (x - y) =
        (∫ y, kernelRescale d K δt y * ((Ω_up : Set (Euc[d])).indicator 1) (x - y)) -
          2 * (∫ y, kernelRescale d K δt y * ukE (x - y))
      have hsplit : ∀ y, kernelRescale d K δt y *
            ((Ω_up : Set (Euc[d])).indicator ((1 : Euc[d] → ℝ) - 2 • u_k)) (x - y) =
          kernelRescale d K δt y * ((Ω_up : Set (Euc[d])).indicator 1) (x - y) -
            2 * (kernelRescale d K δt y * ukE (x - y)) := fun y ↦ by
        have hy := congrFun hind (x - y)
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hy
        rw [hy]; ring
      simp_rw [hsplit]
      have hx1' : Integrable (fun y ↦ kernelRescale d K δt y *
          ((Ω_up : Set (Euc[d])).indicator (1 : Euc[d] → ℝ)) (x - y)) := by
        simpa [ContinuousLinearMap.mul_apply'] using hx1.integrable
      have hx2' : Integrable (fun y ↦ kernelRescale d K δt y * ukE (x - y)) := by
        simpa [ContinuousLinearMap.mul_apply'] using hx2.integrable
      rw [integral_sub hx1' (hx2'.const_mul 2), integral_const_mul]
    have i_vK1 := integrable_mul_conv_on hΩ_m hΩ_fin hKδ hv_m hv_b h1_m h1_b
    have i_vKuk := integrable_mul_conv_on hΩ_m hΩ_fin hKδ hv_m hv_b huk_m huk_b
    have i_vG1 : IntegrableOn (fun x ↦ v x * GS₁ x) (Ω_up : Set (Euc[d])) volume :=
      ((indicator_ae_memLp_two hΩ_m hΩ_fin hv_m hv_b).integrable_mul hGS₁_2).integrableOn
        |>.congr_fun (fun x hx ↦ by simp [hx]) hΩ_m
    have i_vG2 : IntegrableOn (fun x ↦ v x * GS₂ x) (Ω_up : Set (Euc[d])) volume :=
      ((indicator_ae_memLp_two hΩ_m hΩ_fin hv_m hv_b).integrable_mul hGS₂_2).integrableOn
        |>.congr_fun (fun x hx ↦ by simp [hx]) hΩ_m
    rw [patternedLinearized]
    have hae : (fun x ↦ v x * patternedPotential Ω_up S₁ S₂ K γS₁ γS₂ δt u_k x) =ᵐ[
        volume.restrict (Ω_up : Set (Euc[d]))]
        fun x ↦ (Real.sqrt δt)⁻¹ * ((v x * K1 x - 2 * (v x * Kuk x)) +
          γS₁ * (v x * GS₁ x) + γS₂ * (v x * GS₂ x)) := by
      filter_upwards [ae_mono Measure.restrict_le_self hcs] with x hx
      rw [patternedPotential, hx]; ring
    have i_vK1' : IntegrableOn (fun x ↦ v x * K1 x) (Ω_up : Set (Euc[d])) volume := i_vK1
    have i_2vKuk : IntegrableOn (fun x ↦ 2 * (v x * Kuk x)) (Ω_up : Set (Euc[d])) volume :=
      i_vKuk.const_mul 2
    have i_sub : IntegrableOn (fun x ↦ v x * K1 x - 2 * (v x * Kuk x))
        (Ω_up : Set (Euc[d])) volume := i_vK1'.sub i_2vKuk
    have i_vG1' : IntegrableOn (fun x ↦ γS₁ * (v x * GS₁ x)) (Ω_up : Set (Euc[d])) volume :=
      i_vG1.const_mul γS₁
    have i_vG2' : IntegrableOn (fun x ↦ γS₂ * (v x * GS₂ x)) (Ω_up : Set (Euc[d])) volume :=
      i_vG2.const_mul γS₂
    have i_lhs : IntegrableOn (fun x ↦ v x * K1 x - 2 * (v x * Kuk x) + γS₁ * (v x * GS₁ x))
        (Ω_up : Set (Euc[d])) volume := i_sub.add i_vG1'
    rw [integral_congr_ae hae, integral_const_mul, integral_add i_lhs i_vG2',
      integral_add i_sub i_vG1', integral_sub i_vK1' i_2vKuk,
      integral_const_mul, integral_const_mul, integral_const_mul]
  have hquad_exp : 0 ≤ (∫ x in (Ω_up : Set (Euc[d])), unE x * Kun x) -
      2 * (∫ x in (Ω_up : Set (Euc[d])), unE x * Kuk x) +
      (∫ x in (Ω_up : Set (Euc[d])), ukE x * Kuk x) := by
    have hKuk_2 : MemLp Kuk 2 volume := memLp_two_conv hKδ huk_int huk_2
    have hKun_2 : MemLp Kun 2 volume := memLp_two_conv hKδ hun_int hun_2
    have hconv_w : (kernelRescale d K δt ⋆[ContinuousLinearMap.mul ℝ ℝ] w) =ᵐ[volume]
        fun x ↦ Kun x - Kuk x := by
      have hae1 := hKδ.ae_convolution_exists (ContinuousLinearMap.mul ℝ ℝ) hun_int
      have hae2 := hKδ.ae_convolution_exists (ContinuousLinearMap.mul ℝ ℝ) huk_int
      filter_upwards [hae1, hae2] with x hx1 hx2
      change ∫ t, kernelRescale d K δt t * (unE (x - t) - ukE (x - t)) =
        (∫ t, kernelRescale d K δt t * unE (x - t)) - (∫ t, kernelRescale d K δt t * ukE (x - t))
      simp_rw [mul_sub]
      have hx1' : Integrable (fun t ↦ kernelRescale d K δt t * unE (x - t)) := by
        simpa [ContinuousLinearMap.mul_apply'] using hx1.integrable
      have hx2' : Integrable (fun t ↦ kernelRescale d K δt t * ukE (x - t)) := by
        simpa [ContinuousLinearMap.mul_apply'] using hx2.integrable
      exact integral_sub hx1' hx2'
    have hsplit : (fun x ↦ w x *
          (kernelRescale d K δt ⋆[ContinuousLinearMap.mul ℝ ℝ] w) x) =ᵐ[volume]
        fun x ↦ (unE x * Kun x - unE x * Kuk x) - (ukE x * Kun x - ukE x * Kuk x) := by
      filter_upwards [hconv_w] with x hx
      rw [hx]; dsimp [w]; ring
    have i1 := hun_2.integrable_mul hKun_2
    have i2 := hun_2.integrable_mul hKuk_2
    have i3 := huk_2.integrable_mul hKun_2
    have i4 := huk_2.integrable_mul hKuk_2
    have hquad' : 0 ≤ ∫ x, (unE x * Kun x - unE x * Kuk x) - (ukE x * Kun x - ukE x * Kuk x) :=
      (integral_congr_ae hsplit).symm ▸ hquad
    have hsub := integral_sub (i1.sub i2) (i3.sub i4)
    have hsub1 := integral_sub i1 i2
    have hsub2 := integral_sub i3 i4
    simp only [Pi.sub_apply, Pi.mul_apply] at hsub hsub1 hsub2
    rw [hsub, hsub1, hsub2] at hquad'
    have hrest (a b : Euc[d] → ℝ) :
        (∫ x in (Ω_up : Set (Euc[d])), (Ω_up : Set (Euc[d])).indicator a x * b x) =
        ∫ x : Euc[d], (Ω_up : Set (Euc[d])).indicator a x * b x := by
      rw [← integral_indicator hΩ_m]
      congr 1 with x
      by_cases hx : x ∈ (Ω_up : Set (Euc[d])) <;> simp [hx]
    rw [hrest u_next Kun, hrest u_next Kuk, hrest u_k Kuk]
    linarith [hquad', hcomm]
  have h1 : (∫ x in (Ω_up : Set (Euc[d])), u_next x * Kun x) =
      ∫ x in (Ω_up : Set (Euc[d])), unE x * Kun x :=
    setIntegral_congr_fun hΩ_m fun x hx ↦ by simp [unE, hx]
  have h2 : (∫ x in (Ω_up : Set (Euc[d])), u_next x * Kuk x) =
      ∫ x in (Ω_up : Set (Euc[d])), unE x * Kuk x :=
    setIntegral_congr_fun hΩ_m fun x hx ↦ by simp [unE, hx]
  have h3 : (∫ x in (Ω_up : Set (Euc[d])), u_k x * Kuk x) =
      ∫ x in (Ω_up : Set (Euc[d])), ukE x * Kuk x :=
    setIntegral_congr_fun hΩ_m fun x hx ↦ by simp [ukE, hx]
  rw [hE_exp u_next hun_m hun01, hE_exp u_k huk_m huk01]
  rw [hL_exp u_next hun_m hun01, hL_exp u_k huk_m huk01] at hlin
  have hsqrt_pos : 0 < (Real.sqrt δt)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr hδt)
  have hcore_lin :
      (∫ x in (Ω_up : Set (Euc[d])), u_next x * K1 x) -
        2 * (∫ x in (Ω_up : Set (Euc[d])), u_next x * Kuk x) +
        γS₁ * (∫ x in (Ω_up : Set (Euc[d])), u_next x * GS₁ x) +
        γS₂ * (∫ x in (Ω_up : Set (Euc[d])), u_next x * GS₂ x) ≤
      (∫ x in (Ω_up : Set (Euc[d])), u_k x * K1 x) -
        2 * (∫ x in (Ω_up : Set (Euc[d])), u_k x * Kuk x) +
        γS₁ * (∫ x in (Ω_up : Set (Euc[d])), u_k x * GS₁ x) +
        γS₂ * (∫ x in (Ω_up : Set (Euc[d])), u_k x * GS₂ x) :=
    (mul_le_mul_iff_right₀ hsqrt_pos).mp (by simpa [mul_comm] using hlin)
  change (Real.sqrt δt)⁻¹ *
      ((∫ x in (Ω_up : Set (Euc[d])), u_next x * K1 x) -
        (∫ x in (Ω_up : Set (Euc[d])), u_next x * Kun x) +
        γS₁ * (∫ x in (Ω_up : Set (Euc[d])), u_next x * GS₁ x) +
        γS₂ * (∫ x in (Ω_up : Set (Euc[d])), u_next x * GS₂ x)) ≤
    (Real.sqrt δt)⁻¹ *
      ((∫ x in (Ω_up : Set (Euc[d])), u_k x * K1 x) -
        (∫ x in (Ω_up : Set (Euc[d])), u_k x * Kuk x) +
        γS₁ * (∫ x in (Ω_up : Set (Euc[d])), u_k x * GS₁ x) +
        γS₂ * (∫ x in (Ω_up : Set (Euc[d])), u_k x * GS₂ x))
  refine mul_le_mul_of_nonneg_left ?_ hsqrt_pos.le
  rw [h2, h3] at hcore_lin
  rw [h1, h3]
  linarith [hquad_exp, hcore_lin]

/-- Patterned effective substrate tension for the splitting simulation (`§4.2.3`):
`γ_S = 2` on `(-0.5, 0.5)`, `0` elsewhere. -/
noncomputable def splitSubstrateTension (x : ℝ) : ℝ :=
  if -0.5 < x ∧ x < 0.5 then 2 else 0

/-- Patterned effective substrate tension for the merging simulation (`§4.2.3`):
`γ_S = -0.1` on `(-0.5, 0.5)`, `0` elsewhere. -/
noncomputable def mergeSubstrateTension (x : ℝ) : ℝ :=
  if -0.5 < x ∧ x < 0.5 then -0.1 else 0

/-- Two-fold anisotropy used in the splitting and merging experiments (`§4.2.3`):
`γ(θ) = 1 + 0.3 cos(2θ + π)`. -/
noncomputable def twoFoldAnisotropy (θ : ℝ) : ℝ :=
  1 + 0.3 * Real.cos (2 * θ + Real.pi)

/-- `squareParticle0 ⊆ rectUp2D`. -/
theorem squareParticle0_subset_rectUp2D : squareParticle0 ⊆ (rectUp2D : Set (Euc[2])) := by
  intro x ⟨h1, h2, h3, h4⟩
  exact ⟨by linarith, by linarith, h3, by linarith⟩

/-- The indicator of the initial square particle `squareParticle0` has bounded variation
on `rectUp2D` (`TauCeti.MemBV volume rectUp2D (squareParticle0.indicator 1)`). -/
theorem memBV_squareParticle0 : TauCeti.MemBV volume rectUp2D (squareParticle0.indicator 1) := by
  have hconv : Convex ℝ squareParticle0 := by
    intro x hx y hy a b ha hb hab
    rw [mem_squareParticle0] at hx hy ⊢
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rcases eq_or_lt_of_le ha with rfl | ha'
    · have hb1 : b = 1 := by linarith
      subst hb1
      simp only [zero_mul, one_mul, zero_add]
      exact hy
    · rcases eq_or_lt_of_le hb with rfl | hb'
      · have ha1 : a = 1 := by linarith
        subst ha1
        simp only [one_mul, zero_mul, add_zero]
        exact hx
      · exact ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
  have hbd : Bornology.IsBounded squareParticle0 :=
    isBounded_rectUp2D.subset squareParticle0_subset_rectUp2D
  have hper : TauCeti.perimeter volume rectUp2D squareParticle0 < ∞ :=
    (TauCeti.perimeter_mono le_top).trans_lt (hconv.perimeter_lt_top hbd)
  have hfin : volume squareParticle0 < ∞ :=
    lt_of_le_of_lt (measure_mono squareParticle0_subset_rectUp2D) isBounded_rectUp2D.measure_lt_top
  refine TauCeti.memBV_iff.mpr
    ⟨(integrable_indicator_one_euc measurableSet_squareParticle0 hfin).integrableOn, ?_⟩
  rwa [← TauCeti.perimeter_def]

/-- Genuine intended-domain non-vacuity witness: the initial square particle indicator
`squareParticle0.indicator 1` belongs to `bvIndicatorSet rectUp2D (25 / 4)` (and `𝒦`). -/
theorem squareParticle0_mem_bvIndicatorSet :
    squareParticle0.indicator (1 : Euc[2] → ℝ) ∈ bvIndicatorSet rectUp2D (25 / 4) := by
  refine ⟨memBV_squareParticle0, Filter.Eventually.of_forall fun x ↦ ?_, ?_⟩
  · by_cases hx : x ∈ squareParticle0 <;> simp [hx]
  · rw [setIntegral_indicator measurableSet_squareParticle0,
      Set.inter_eq_right.mpr squareParticle0_subset_rectUp2D]
    simp only [Pi.one_apply, setIntegral_const, smul_eq_mul, mul_one]
    exact volume_real_squareParticle0

/-- Concrete 2D benchmark theorem (`§4.2.1`, Theorem 4.3): on the computational domain
`rectUp2D = (-5, 5) × (0, 5)`, substrate `rectSubstrate2D = (-5, 5) × (-5, 0]`, initial square
particle `squareParticle0`, and 2D elliptic/isotropic BBC kernel `K = bbcEllipticKernel 1 1`
(with `γSP = 1.5, γSV = 1`), any area-preserving Algorithm 2 step `P¹` strictly preserves energy
monotonicity `E_{δt}(1_{P¹}) ≤ E_{δt}(1_{P⁰})`. -/
theorem theorem_4_3_squareParticle0_benchmark {δt δ₀ : ℝ} (hδt : 0 < δt)
    (hnext_m : MeasurableSet (obstacleStep rectUp2D rectSubstrate2D (bbcEllipticKernel 1 1)
      (3 / 2) 1 δt δ₀ squareParticle0))
    (hnext_area : volume.real (obstacleStep rectUp2D rectSubstrate2D (bbcEllipticKernel 1 1)
      (3 / 2) 1 δt δ₀ squareParticle0) = 25 / 4) :
    obstacleEnergy rectUp2D rectSubstrate2D (bbcEllipticKernel 1 1) (3 / 2) 1 δt
        ((obstacleStep rectUp2D rectSubstrate2D (bbcEllipticKernel 1 1)
          (3 / 2) 1 δt δ₀ squareParticle0).indicator 1) ≤
      obstacleEnergy rectUp2D rectSubstrate2D (bbcEllipticKernel 1 1) (3 / 2) 1 δt
        (squareParticle0.indicator 1) := by
  have heven : ∀ x : Euc[2], bbcEllipticKernel 1 1 (-x) = bbcEllipticKernel 1 1 x := fun x ↦ by
    simp [bbcEllipticKernel_def]
  have hK_hat : ∀ ξ : Euc[2], 0 ≤ (fourierKernel (bbcEllipticKernel 1 1) ξ).re := fun ξ ↦ by
    rw [fourierKernel_def, fourier_bbcEllipticKernel_eq_bbcFourierSymbol one_pos one_pos ξ,
      Complex.ofReal_re]
    exact (bbcFourierSymbol_pos _ ξ).le
  exact theorem_4_3_algorithm2_step isBounded_rectUp2D.measure_lt_top
    measurableSet_rectSubstrate2D volume_rectSubstrate2D_lt_top
    (integrable_bbcEllipticKernel one_pos one_pos) heven hK_hat (3 / 2) 1 (25 / 4) hδt
    measurableSet_squareParticle0 squareParticle0_subset_rectUp2D volume_real_squareParticle0
    hnext_m hnext_area

end Papers.arxiv_2105_13171
