module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ru-Han Chen, Longguang Li, Jian Zhang,
   Wenyi Zhang, Jing Zhou, "On the Capacity of MISO Optical Intensity Channels With Per-Antenna
   Intensity Constraints", arXiv:2111.11637, https://arxiv.org/abs/2111.11637, DOI:
   https://doi.org/10.1109/tit.2022.3150856. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2111_11637.UpperBounds

import PaperLib.InformationTheory.KullbackLeibler.GreedyMixture
public import PaperLib.Probability.GaussianTail.MillsRatio
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Duality Capacity Upper Bounds for MISO Optical Intensity Channels

This module formalizes the duality capacity upper bounds (`ubd:ecc`, `ubd:bcc`) in Section V-B.3
and Appendix C (`app:dual`) of:
Ru-Han Chen, Longguang Li, Jian Zhang, Wenyi Zhang, and Jing Zhou,
*On the Capacity of MISO Optical Intensity Channels With Per-Antenna Intensity Constraints*
(`arXiv:2111.11637v2`).

## Main declarations

* `dualAuxBeta`, `dualAuxPDF`, `dualAuxMeasure`: the three-piece auxiliary output density `R(y)`
  and probability measure on `ℝ` (`app:dual`).
* `ecCapacity_le_duality_nonneg`: duality upper bound for the EC-OIC when `0 ≤ λ_i` for all `i`
  (Theorem 7, `eq1:ubd_ecmc`).
* `ecCapacity_le_duality_nonpos`: duality upper bound for the EC-OIC when `λ₀ ≤ 0` and
  `0 ≤ λ_i` for `i ≥ 1` (Theorem 7, `eq2:ubd_ecmc`).
* `bcCapacity_le_duality`: duality upper bound for the BC-OIC when `0 ≤ λ_i` for all `i`
  (Theorem 8, `BCMC:duality`).

## Source correspondence

* Section V-B.3 (Theorems 7 and 8) of `revised_version_black.tex` (`arXiv:2111.11637v2`).
* Appendix C (`app:dual`) of `revised_version_black.tex`.
-/

public section

namespace Papers.arxiv_2111_11637

open MeasureTheory ProbabilityTheory InformationTheory Set Filter
open scoped ENNReal NNReal Topology

/-! ### Auxiliary Duality Density and Normalization (`app:dual`) -/

/-- Tail weight parameter `β = √(2πe) σ / (P + √(2πe) σ)` in the auxiliary duality density. -/
noncomputable def dualAuxBeta {n : ℕ} (h lam : Fin n → ℝ) (σ δ : ℝ) : ℝ :=
  Real.sqrt (2 * Real.pi * Real.exp 1) * σ /
    (dualNormConst h lam δ + Real.sqrt (2 * Real.pi * Real.exp 1) * σ)

lemma dualAuxBeta_def {n : ℕ} (h lam : Fin n → ℝ) (σ δ : ℝ) :
    dualAuxBeta h lam σ δ =
      Real.sqrt (2 * Real.pi * Real.exp 1) * σ /
        (dualNormConst h lam δ + Real.sqrt (2 * Real.pi * Real.exp 1) * σ) := by
  rfl

/-- Three-piece auxiliary duality density `R(y)` on `ℝ` (`app:dual`,
`revised_version_black.tex:1813-1824`). -/
noncomputable def dualAuxPDF {n : ℕ} (h lam : Fin n → ℝ) (σ δ y : ℝ) : ℝ :=
  if y < 0 then
    dualAuxBeta h lam σ δ * gaussianPDFReal 0 (σ ^ 2).toNNReal y
  else if y ≤ 1 + δ then
    (1 - dualAuxBeta h lam σ δ) / dualNormConst h lam δ *
      Real.exp (-((if hn : 0 < n then lam ⟨0, hn⟩ else 0) * y) -
        ∑ i : Fin n, if 1 ≤ (i : ℕ) then lam i * max (y - partialGainSum h i) 0 else 0)
  else
    dualAuxBeta h lam σ δ * gaussianPDFReal (1 + δ) (σ ^ 2).toNNReal y

lemma dualAuxPDF_def {n : ℕ} (h lam : Fin n → ℝ) (σ δ : ℝ) :
    dualAuxPDF h lam σ δ = fun y ↦
      if y < 0 then
        dualAuxBeta h lam σ δ * gaussianPDFReal 0 (σ ^ 2).toNNReal y
      else if y ≤ 1 + δ then
        (1 - dualAuxBeta h lam σ δ) / dualNormConst h lam δ *
          Real.exp (-((if hn : 0 < n then lam ⟨0, hn⟩ else 0) * y) -
            ∑ i : Fin n,
              if 1 ≤ (i : ℕ) then lam i * max (y - partialGainSum h i) 0 else 0)
      else
        dualAuxBeta h lam σ δ * gaussianPDFReal (1 + δ) (σ ^ 2).toNNReal y := by
  rfl

@[simp]
lemma dualAuxPDF_apply {n : ℕ} (h lam : Fin n → ℝ) (σ δ y : ℝ) :
    dualAuxPDF h lam σ δ y =
      if y < 0 then
        dualAuxBeta h lam σ δ * gaussianPDFReal 0 (σ ^ 2).toNNReal y
      else if y ≤ 1 + δ then
        (1 - dualAuxBeta h lam σ δ) / dualNormConst h lam δ *
          Real.exp (-((if hn : 0 < n then lam ⟨0, hn⟩ else 0) * y) -
            ∑ i : Fin n,
              if 1 ≤ (i : ℕ) then lam i * max (y - partialGainSum h i) 0 else 0)
      else
        dualAuxBeta h lam σ δ * gaussianPDFReal (1 + δ) (σ ^ 2).toNNReal y := by
  rfl

/-- Auxiliary duality probability measure `dualAuxMeasure h lam σ δ` on `ℝ` with density
`dualAuxPDF h lam σ δ`. -/
noncomputable def dualAuxMeasure {n : ℕ} (h lam : Fin n → ℝ) (σ δ : ℝ) : Measure ℝ :=
  volume.withDensity fun y ↦ ENNReal.ofReal (dualAuxPDF h lam σ δ y)

lemma dualAuxMeasure_def {n : ℕ} (h lam : Fin n → ℝ) (σ δ : ℝ) :
    dualAuxMeasure h lam σ δ =
      volume.withDensity fun y ↦ ENNReal.ofReal (dualAuxPDF h lam σ δ y) := by
  rfl

lemma dualAuxMeasure_apply {n : ℕ} (h lam : Fin n → ℝ) (σ δ : ℝ) (s : Set ℝ) :
    dualAuxMeasure h lam σ δ s = ∫⁻ y in s, ENNReal.ofReal (dualAuxPDF h lam σ δ y) := by
  rw [dualAuxMeasure_def, withDensity_apply']

private lemma continuous_sum_univ {α ι : Type*} [TopologicalSpace α] [Fintype ι]
    {f : ι → α → ℝ} (hf : ∀ i, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i : ι, f i x) := by
  classical
  have h : ∀ s : Finset ι, Continuous (fun x ↦ ∑ i ∈ s, f i x) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp [continuous_const]
    | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      have h1 := hf a
      fun_prop
  exact h Finset.univ

private lemma continuous_dualAuxExp {n : ℕ} (h lam : Fin n → ℝ) :
    Continuous (fun y : ℝ ↦
      -((if hn : 0 < n then lam ⟨0, hn⟩ else 0) * y) -
        ∑ i : Fin n, if 1 ≤ (i : ℕ) then lam i * max (y - partialGainSum h i) 0 else 0) := by
  refine (Continuous.neg ?_).sub (continuous_sum_univ fun i ↦ ?_)
  · split_ifs <;> fun_prop
  · split_ifs <;> fun_prop

/-- Strict positivity of `dualNormConst h lam δ` for `δ > 0`. -/
theorem dualNormConst_pos {n : ℕ} (h lam : Fin n → ℝ) {δ : ℝ} (hδ : 0 < δ) :
    0 < dualNormConst h lam δ := by
  rw [dualNormConst_def, intervalIntegral.integral_of_le (by positivity)]
  refine (setIntegral_pos_iff_support_of_nonneg_ae (μ := (volume : Measure ℝ))
    (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
    (Real.continuous_exp.comp (continuous_dualAuxExp h lam)).integrableOn_Ioc).mpr ?_
  have hsupp : Function.support (fun y : ℝ ↦ Real.exp
      (-((if hn : 0 < n then lam ⟨0, hn⟩ else 0) * y) -
        ∑ i : Fin n, if 1 ≤ (i : ℕ) then lam i * max (y - partialGainSum h i) 0 else 0)) ∩
      Set.Ioc 0 (1 + δ) = Set.Ioc 0 (1 + δ) := by
    ext y; simp [(Real.exp_pos _).ne']
  rw [hsupp, Real.volume_Ioc]
  simp only [sub_zero, ENNReal.ofReal_pos]
  positivity

theorem dualAuxBeta_pos {n : ℕ} (h lam : Fin n → ℝ) {σ δ : ℝ} (hσ : 0 < σ) (hδ : 0 < δ) :
    0 < dualAuxBeta h lam σ δ := by
  have hP := dualNormConst_pos h lam hδ
  rw [dualAuxBeta_def]
  positivity

theorem dualAuxBeta_lt_one {n : ℕ} (h lam : Fin n → ℝ) {σ δ : ℝ} (hσ : 0 < σ) (hδ : 0 < δ) :
    dualAuxBeta h lam σ δ < 1 := by
  have hP := dualNormConst_pos h lam hδ
  have hc : 0 < Real.sqrt (2 * Real.pi * Real.exp 1) * σ := by positivity
  rw [dualAuxBeta_def, div_lt_one (by positivity)]
  exact lt_add_of_pos_left _ hP

theorem one_sub_dualAuxBeta {n : ℕ} (h lam : Fin n → ℝ) {σ δ : ℝ} (hσ : 0 < σ) (hδ : 0 < δ) :
    1 - dualAuxBeta h lam σ δ =
      dualNormConst h lam δ /
        (dualNormConst h lam δ + Real.sqrt (2 * Real.pi * Real.exp 1) * σ) := by
  have hP := dualNormConst_pos h lam hδ
  have hden : dualNormConst h lam δ + Real.sqrt (2 * Real.pi * Real.exp 1) * σ ≠ 0 := by
    positivity
  rw [dualAuxBeta_def, one_sub_div hden]
  ring

theorem dualAuxBeta_div_eq {n : ℕ} (h lam : Fin n → ℝ) {σ δ : ℝ} (hσ : 0 < σ) (hδ : 0 < δ) :
    dualAuxBeta h lam σ δ / (Real.sqrt (2 * Real.pi * Real.exp 1) * σ) =
      (1 - dualAuxBeta h lam σ δ) / dualNormConst h lam δ := by
  have hP := (dualNormConst_pos h lam hδ).ne'
  have hc : Real.sqrt (2 * Real.pi * Real.exp 1) * σ ≠ 0 := by positivity
  rw [one_sub_dualAuxBeta h lam hσ hδ, dualAuxBeta_def]
  field_simp

theorem dualAuxBeta_div_eq_inv {n : ℕ} (h lam : Fin n → ℝ) {σ δ : ℝ}
    (hσ : 0 < σ) (hδ : 0 < δ) :
    dualAuxBeta h lam σ δ / (Real.sqrt (2 * Real.pi * Real.exp 1) * σ) =
      (dualNormConst h lam δ + Real.sqrt (2 * Real.pi * Real.exp 1) * σ)⁻¹ := by
  have hP := dualNormConst_pos h lam hδ
  have hc : Real.sqrt (2 * Real.pi * Real.exp 1) * σ ≠ 0 := by positivity
  have hden : dualNormConst h lam δ + Real.sqrt (2 * Real.pi * Real.exp 1) * σ ≠ 0 := by
    positivity
  rw [dualAuxBeta_def]
  field_simp

theorem dualAuxPDF_pos {n : ℕ} (h lam : Fin n → ℝ) {σ δ : ℝ} (hσ : 0 < σ) (hδ : 0 < δ)
    (y : ℝ) : 0 < dualAuxPDF h lam σ δ y := by
  have hv : (σ ^ 2).toNNReal ≠ 0 := (Real.toNNReal_pos.mpr (sq_pos_of_pos hσ)).ne'
  have hβ0 := dualAuxBeta_pos h lam hσ hδ
  have hβ1 := dualAuxBeta_lt_one h lam hσ hδ
  have hP := dualNormConst_pos h lam hδ
  rw [dualAuxPDF_apply]
  by_cases hlt : y < 0
  · simp only [hlt, ↓reduceIte]
    exact mul_pos hβ0 (gaussianPDFReal_pos 0 _ y hv)
  · by_cases hle : y ≤ 1 + δ
    · simp only [hlt, hle, ↓reduceIte]
      exact mul_pos (div_pos (sub_pos.mpr hβ1) hP) (Real.exp_pos _)
    · simp only [hlt, hle, ↓reduceIte]
      exact mul_pos hβ0 (gaussianPDFReal_pos (1 + δ) _ y hv)

theorem measurable_dualAuxPDF {n : ℕ} (h lam : Fin n → ℝ) (σ δ : ℝ) :
    Measurable (dualAuxPDF h lam σ δ) := by
  rw [dualAuxPDF_def]
  refine Measurable.ite measurableSet_Iio ?_ (Measurable.ite measurableSet_Iic ?_ ?_)
  · exact (measurable_gaussianPDFReal 0 _).const_mul _
  · exact (Real.continuous_exp.comp (continuous_dualAuxExp h lam)).measurable.const_mul _
  · exact (measurable_gaussianPDFReal (1 + δ) _).const_mul _

private lemma sigma_sq_toNNReal_ne_zero {σ : ℝ} (hσ : 0 < σ) : (σ ^ 2).toNNReal ≠ 0 :=
  (Real.toNNReal_pos.mpr (sq_pos_of_pos hσ)).ne'

private lemma coe_sigma_sq_toNNReal (σ : ℝ) :
    (((σ ^ 2).toNNReal : ℝ≥0) : ℝ) = σ ^ 2 :=
  Real.coe_toNNReal _ (sq_nonneg σ)

private lemma sqrt_sigma_sq_toNNReal {σ : ℝ} (hσ : 0 < σ) :
    Real.sqrt (((σ ^ 2).toNNReal : ℝ≥0) : ℝ) = σ := by
  rw [coe_sigma_sq_toNNReal σ, Real.sqrt_sq hσ.le]

private lemma integral_Iio_zero_gaussianPDFReal (s σ : ℝ) (hσ : 0 < σ) :
    ∫ y in Set.Iio (0 : ℝ), gaussianPDFReal s (σ ^ 2).toNNReal y = gaussianQ (s / σ) := by
  have hv := sigma_sq_toNNReal_ne_zero hσ
  rw [Measure.restrict_congr_set Iio_ae_eq_Iic,
    TauCeti.Probability.integral_Iic_gaussianPDFReal s hv 0,
    ← TauCeti.Probability.cdf_gaussianReal_eq s hv 0,
    TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one s hv 0,
    sqrt_sigma_sq_toNNReal hσ, zero_sub, neg_div,
    TauCeti.Probability.cdf_gaussianReal_zero_one_neg, ← gaussianQ_eq_one_sub_cdf]

private lemma integral_Ioi_gaussianPDFReal (c s σ : ℝ) (hσ : 0 < σ) :
    ∫ y in Set.Ioi c, gaussianPDFReal s (σ ^ 2).toNNReal y = gaussianQ ((c - s) / σ) := by
  have hv := sigma_sq_toNNReal_ne_zero hσ
  rw [TauCeti.Probability.integral_Ioi_gaussianPDFReal_eq_cdf s hv c,
    sqrt_sigma_sq_toNNReal hσ, show (s - c) / σ = -((c - s) / σ) by ring,
    ← gaussianQ_eq_cdf_neg]

private lemma dualAuxPDF_eq_sum_indicators {n : ℕ} (h lam : Fin n → ℝ) (σ : ℝ) {δ : ℝ}
    (hδ : 0 < δ) :
    dualAuxPDF h lam σ δ = fun y ↦
      (Set.Iio 0).indicator
          (fun z ↦ dualAuxBeta h lam σ δ * gaussianPDFReal 0 (σ ^ 2).toNNReal z) y +
        (Set.Icc 0 (1 + δ)).indicator (fun z ↦
          (1 - dualAuxBeta h lam σ δ) / dualNormConst h lam δ *
            Real.exp (-((if hn : 0 < n then lam ⟨0, hn⟩ else 0) * z) -
              ∑ i : Fin n,
                if 1 ≤ (i : ℕ) then lam i * max (z - partialGainSum h i) 0 else 0)) y +
        (Set.Ioi (1 + δ)).indicator (fun z ↦
          dualAuxBeta h lam σ δ * gaussianPDFReal (1 + δ) (σ ^ 2).toNNReal z) y := by
  ext y
  rw [dualAuxPDF_apply]
  by_cases hlt : y < 0
  · have h1m : y ∈ Set.Iio (0 : ℝ) := hlt
    have h2m : y ∉ Set.Icc (0 : ℝ) (1 + δ) := fun hy ↦ hlt.not_ge hy.1
    have h3m : y ∉ Set.Ioi (1 + δ) := fun hy ↦
      hlt.not_gt ((by positivity : (0 : ℝ) < 1 + δ).trans (mem_Ioi.mp hy))
    simp only [hlt, ↓reduceIte]
    rw [Set.indicator_of_mem h1m, Set.indicator_of_notMem h2m, Set.indicator_of_notMem h3m,
      add_zero, add_zero]
  · by_cases hle : y ≤ 1 + δ
    · have h1m : y ∉ Set.Iio (0 : ℝ) := hlt
      have h2m : y ∈ Set.Icc (0 : ℝ) (1 + δ) := ⟨not_lt.mp hlt, hle⟩
      have h3m : y ∉ Set.Ioi (1 + δ) := not_lt.mpr hle
      simp only [hlt, hle, ↓reduceIte]
      rw [Set.indicator_of_notMem h1m, Set.indicator_of_mem h2m, Set.indicator_of_notMem h3m,
        zero_add, add_zero]
    · have h1m : y ∉ Set.Iio (0 : ℝ) := hlt
      have h2m : y ∉ Set.Icc (0 : ℝ) (1 + δ) := fun hy ↦ hle hy.2
      have h3m : y ∈ Set.Ioi (1 + δ) := not_le.mp hle
      simp only [hlt, hle, ↓reduceIte]
      rw [Set.indicator_of_notMem h1m, Set.indicator_of_notMem h2m, Set.indicator_of_mem h3m,
        zero_add, zero_add]

theorem integrable_dualAuxPDF {n : ℕ} (h lam : Fin n → ℝ) (σ : ℝ) {δ : ℝ}
    (hδ : 0 < δ) : Integrable (dualAuxPDF h lam σ δ) := by
  let v := (σ ^ 2).toNNReal
  let β := dualAuxBeta h lam σ δ
  let P := dualNormConst h lam δ
  have h1 : Integrable ((Set.Iio 0).indicator fun z ↦ β * gaussianPDFReal 0 v z) :=
    ((integrable_gaussianPDFReal 0 v).const_mul β).indicator measurableSet_Iio
  have h2 : Integrable ((Set.Icc 0 (1 + δ)).indicator fun z ↦
      (1 - β) / P * Real.exp (-((if hn : 0 < n then lam ⟨0, hn⟩ else 0) * z) -
        ∑ i : Fin n, if 1 ≤ (i : ℕ) then lam i * max (z - partialGainSum h i) 0 else 0)) :=
    (integrable_indicator_iff measurableSet_Icc).mpr
      ((Real.continuous_exp.comp
        (continuous_dualAuxExp h lam)).const_mul _).continuousOn.integrableOn_Icc
  have h3 : Integrable ((Set.Ioi (1 + δ)).indicator fun z ↦ β * gaussianPDFReal (1 + δ) v z) :=
    ((integrable_gaussianPDFReal (1 + δ) v).const_mul β).indicator measurableSet_Ioi
  have hsum := dualAuxPDF_eq_sum_indicators h lam σ hδ
  exact hsum ▸ ((h1.add h2).add h3)

theorem integral_dualAuxPDF_eq_one {n : ℕ} (h lam : Fin n → ℝ) {σ δ : ℝ}
    (hσ : 0 < σ) (hδ : 0 < δ) : ∫ y, dualAuxPDF h lam σ δ y = 1 := by
  let v := (σ ^ 2).toNNReal
  let β := dualAuxBeta h lam σ δ
  let P := dualNormConst h lam δ
  let f1 : ℝ → ℝ := fun z ↦ β * gaussianPDFReal 0 v z
  let f2 : ℝ → ℝ := fun z ↦ (1 - β) / P *
    Real.exp (-((if hn : 0 < n then lam ⟨0, hn⟩ else 0) * z) -
      ∑ i : Fin n, if 1 ≤ (i : ℕ) then lam i * max (z - partialGainSum h i) 0 else 0)
  let f3 : ℝ → ℝ := fun z ↦ β * gaussianPDFReal (1 + δ) v z
  have h1 : Integrable ((Set.Iio 0).indicator f1) :=
    ((integrable_gaussianPDFReal 0 v).const_mul β).indicator measurableSet_Iio
  have h2 : Integrable ((Set.Icc 0 (1 + δ)).indicator f2) :=
    (integrable_indicator_iff measurableSet_Icc).mpr
      ((Real.continuous_exp.comp
        (continuous_dualAuxExp h lam)).const_mul _).continuousOn.integrableOn_Icc
  have h3 : Integrable ((Set.Ioi (1 + δ)).indicator f3) :=
    ((integrable_gaussianPDFReal (1 + δ) v).const_mul β).indicator measurableSet_Ioi
  have hi1 : ∫ y, (Set.Iio 0).indicator f1 y = β * (1 / 2) := by
    rw [integral_indicator measurableSet_Iio]
    dsimp only [f1, v]
    rw [integral_const_mul, integral_Iio_zero_gaussianPDFReal 0 σ hσ, zero_div, gaussianQ_zero]
  have hi2 : ∫ y, (Set.Icc 0 (1 + δ)).indicator f2 y = 1 - β := by
    rw [integral_indicator measurableSet_Icc,
      Measure.restrict_congr_set Ioc_ae_eq_Icc.symm,
      ← intervalIntegral.integral_of_le (by positivity)]
    dsimp only [f2, P]
    rw [intervalIntegral.integral_const_mul, ← dualNormConst_def,
      div_mul_cancel₀ _ (dualNormConst_pos h lam hδ).ne']
  have hi3 : ∫ y, (Set.Ioi (1 + δ)).indicator f3 y = β * (1 / 2) := by
    rw [integral_indicator measurableSet_Ioi]
    dsimp only [f3, v]
    rw [integral_const_mul, integral_Ioi_gaussianPDFReal (1 + δ) (1 + δ) σ hσ,
      sub_self, zero_div, gaussianQ_zero]
  have hint12 : Integrable (fun y ↦ (Set.Iio 0).indicator f1 y +
      (Set.Icc 0 (1 + δ)).indicator f2 y) := h1.add h2
  rw [dualAuxPDF_eq_sum_indicators h lam σ hδ]
  change ∫ y, ((Set.Iio 0).indicator f1 y + (Set.Icc 0 (1 + δ)).indicator f2 y) +
      (Set.Ioi (1 + δ)).indicator f3 y = 1
  rw [integral_add hint12 h3, integral_add h1 h2, hi1, hi2, hi3]
  ring

theorem isProbabilityMeasure_dualAuxMeasure {n : ℕ} (h lam : Fin n → ℝ) {σ δ : ℝ}
    (hσ : 0 < σ) (hδ : 0 < δ) : IsProbabilityMeasure (dualAuxMeasure h lam σ δ) := by
  refine ⟨?_⟩
  rw [dualAuxMeasure_apply, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_dualAuxPDF h lam σ hδ)
      (ae_of_all _ fun y ↦ (dualAuxPDF_pos h lam hσ hδ y).le),
    integral_dualAuxPDF_eq_one h lam hσ hδ, ENNReal.ofReal_one]

/-! ### Gaussian Partial Moments and Antiderivatives -/

private lemma tendsto_gaussianPDFReal_atBot (s σ : ℝ) (hσ : 0 < σ) :
    Tendsto (fun y ↦ gaussianPDFReal s (σ ^ 2).toNNReal y) atBot (𝓝 0) := by
  have hu : Tendsto (fun y : ℝ ↦ (y - s) / σ) atBot atBot :=
    Tendsto.atBot_div_const hσ (tendsto_atBot_add_const_right _ (-s) tendsto_id)
  have hexp : Tendsto (fun y : ℝ ↦ Real.exp (-((y - s) / σ) ^ 2 / 2)) atBot (𝓝 0) := by
    refine Real.tendsto_exp_atBot.comp ?_
    have hsq : Tendsto (fun u : ℝ ↦ u ^ 2 / 2) atBot atTop := by
      simpa [sq_abs] using ((tendsto_pow_atTop (two_ne_zero : (2 : ℕ) ≠ 0)).comp
        tendsto_abs_atBot_atTop).atTop_div_const (two_pos : (0 : ℝ) < 2)
    have hneg : (fun y ↦ -((y - s) / σ) ^ 2 / 2) = fun y ↦ -(((y - s) / σ) ^ 2 / 2) :=
      funext fun _ ↦ by ring
    rw [hneg]
    exact tendsto_neg_atTop_atBot.comp (hsq.comp hu)
  have hpdf : (fun y ↦ gaussianPDFReal s (σ ^ 2).toNNReal y) =
      fun y ↦ (Real.sqrt (2 * Real.pi) * σ)⁻¹ * Real.exp (-((y - s) / σ) ^ 2 / 2) := by
    ext y
    rw [TauCeti.Probability.gaussianPDFReal_eq_gaussianPDFReal_zero_one,
      sqrt_sigma_sq_toNNReal hσ, TauCeti.Probability.gaussianPDFReal_zero_one,
      show -(((y - s) / σ) ^ 2 / 2) = -((y - s) / σ) ^ 2 / 2 by ring]
    ring
  rw [hpdf]
  simpa using hexp.const_mul (Real.sqrt (2 * Real.pi) * σ)⁻¹

private lemma tendsto_add_mul_gaussianPDFReal_atBot (s σ : ℝ) (hσ : 0 < σ) :
    Tendsto (fun y ↦ (y + s) * gaussianPDFReal s (σ ^ 2).toNNReal y) atBot (𝓝 0) := by
  have hu_atBot : Tendsto (fun y : ℝ ↦ (y - s) / σ) atBot atBot :=
    Tendsto.atBot_div_const hσ (tendsto_atBot_add_const_right _ (-s) tendsto_id)
  have hu_cocomp : Tendsto (fun y : ℝ ↦ (y - s) / σ) atBot (cocompact ℝ) :=
    hu_atBot.mono_right atBot_le_cocompact
  have ht1 : Tendsto (fun y : ℝ ↦ ((y - s) / σ) * gaussianPDFReal 0 1 ((y - s) / σ)) atBot
      (𝓝 0) :=
    TauCeti.Probability.tendsto_mul_gaussianPDFReal_zero_one_cocompact.comp hu_cocomp
  have ht2 : Tendsto (fun y : ℝ ↦ (2 * s) * gaussianPDFReal s (σ ^ 2).toNNReal y) atBot
      (𝓝 0) := by
    simpa using (tendsto_gaussianPDFReal_atBot s σ hσ).const_mul (2 * s)
  have heq : (fun y ↦ (y + s) * gaussianPDFReal s (σ ^ 2).toNNReal y) =
      fun y ↦ ((y - s) / σ) * gaussianPDFReal 0 1 ((y - s) / σ) +
        (2 * s) * gaussianPDFReal s (σ ^ 2).toNNReal y := by
    ext y
    rw [TauCeti.Probability.gaussianPDFReal_eq_gaussianPDFReal_zero_one,
      sqrt_sigma_sq_toNNReal hσ]
    field_simp [hσ.ne']
    ring
  rw [heq]
  simpa using ht1.add ht2

private lemma integrable_sub_sq_mul_gaussianPDFReal (c s σ : ℝ) (hσ : 0 < σ) :
    Integrable (fun y ↦ (y - c) ^ 2 * gaussianPDFReal s (σ ^ 2).toNNReal y) := by
  have hv := sigma_sq_toNNReal_ne_zero hσ
  have hint : Integrable (fun y : ℝ ↦ (y - c) ^ 2) (gaussianReal s (σ ^ 2).toNNReal) :=
    ((memLp_id_gaussianReal 2).sub (memLp_const c)).integrable_sq
  rw [TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul hv] at hint
  simpa [smul_eq_mul, mul_comm] using hint

private lemma integral_Iio_zero_sq_mul_gaussianPDFReal (s σ : ℝ) (hσ : 0 < σ) :
    ∫ y in Set.Iio (0 : ℝ), y ^ 2 * gaussianPDFReal s (σ ^ 2).toNNReal y =
      (σ ^ 2 + s ^ 2) * gaussianQ (s / σ) - σ * s * gaussianPDFReal 0 1 (s / σ) := by
  let v := (σ ^ 2).toNNReal
  have hv_coe : (v : ℝ) = σ ^ 2 := coe_sigma_sq_toNNReal σ
  let G : ℝ → ℝ := fun y ↦ -σ ^ 2 * (y + s) * gaussianPDFReal s v y
  have hG_deriv : ∀ y,
      HasDerivAt G ((y ^ 2 - (σ ^ 2 + s ^ 2)) * gaussianPDFReal s v y) y := by
    intro y
    have h1 : HasDerivAt (fun x : ℝ ↦ -σ ^ 2 * (x + s)) (-σ ^ 2) y := by
      simpa using ((hasDerivAt_id y).add_const s).const_mul (-σ ^ 2)
    have h2 := TauCeti.Probability.hasDerivAt_gaussianPDFReal s v y
    rw [hv_coe] at h2
    refine (h1.mul h2).congr_deriv ?_
    field_simp [hσ.ne']
    ring
  have hint_diff :
      Integrable (fun y ↦ (y ^ 2 - (σ ^ 2 + s ^ 2)) * gaussianPDFReal s v y) := by
    have h1 := integrable_sub_sq_mul_gaussianPDFReal 0 s σ hσ
    simp only [sub_zero] at h1
    have h2 := (integrable_gaussianPDFReal s v).const_mul (σ ^ 2 + s ^ 2)
    exact (h1.sub h2).congr (ae_of_all _ fun y ↦ by dsimp only [Pi.sub_apply, v]; ring)
  have hG_bot : Tendsto G atBot (𝓝 0) := by
    simpa [G, mul_assoc] using (tendsto_add_mul_gaussianPDFReal_atBot s σ hσ).const_mul (-σ ^ 2)
  have hftc := integral_Iic_of_hasDerivAt_of_tendsto'
    (fun (y : ℝ) (_ : y ≤ 0) ↦ hG_deriv y)
    (hint_diff.integrableOn : IntegrableOn _ (Set.Iic (0 : ℝ))) hG_bot
  have hG0 : G 0 = -(σ * s * gaussianPDFReal 0 1 (s / σ)) := by
    dsimp [G]
    rw [TauCeti.Probability.gaussianPDFReal_eq_gaussianPDFReal_zero_one,
      sqrt_sigma_sq_toNNReal hσ, zero_sub, neg_div, TauCeti.Probability.gaussianPDFReal_zero_neg]
    field_simp [hσ.ne']
    ring
  rw [hG0, sub_zero] at hftc
  have hi1 : IntegrableOn (fun y ↦ y ^ 2 * gaussianPDFReal s v y) (Set.Iic 0) := by
    simpa only [sub_zero] using (integrable_sub_sq_mul_gaussianPDFReal 0 s σ hσ).integrableOn
  have hi2 : IntegrableOn (fun y ↦ (σ ^ 2 + s ^ 2) * gaussianPDFReal s v y) (Set.Iic 0) :=
    ((integrable_gaussianPDFReal s v).const_mul _).integrableOn
  have hsplit : ∫ y in Set.Iic (0 : ℝ), (y ^ 2 - (σ ^ 2 + s ^ 2)) * gaussianPDFReal s v y =
      (∫ y in Set.Iic (0 : ℝ), y ^ 2 * gaussianPDFReal s v y) -
        (σ ^ 2 + s ^ 2) * ∫ y in Set.Iic (0 : ℝ), gaussianPDFReal s v y := by
    have hsub_fn : (fun y ↦ (y ^ 2 - (σ ^ 2 + s ^ 2)) * gaussianPDFReal s v y) =
        fun y ↦ y ^ 2 * gaussianPDFReal s v y -
          (σ ^ 2 + s ^ 2) * gaussianPDFReal s v y := funext fun y ↦ by ring
    rw [hsub_fn, integral_sub hi1 hi2, integral_const_mul]
  rw [hsplit, ← Measure.restrict_congr_set Iio_ae_eq_Iic] at hftc
  rw [integral_Iio_zero_gaussianPDFReal s σ hσ] at hftc
  dsimp only [v] at hftc
  calc ∫ y in Set.Iio (0 : ℝ), y ^ 2 * gaussianPDFReal s (σ ^ 2).toNNReal y
      = ((∫ y in Set.Iio (0 : ℝ), y ^ 2 * gaussianPDFReal s (σ ^ 2).toNNReal y) -
          (σ ^ 2 + s ^ 2) * gaussianQ (s / σ)) + (σ ^ 2 + s ^ 2) * gaussianQ (s / σ) := by ring
    _ = (σ ^ 2 + s ^ 2) * gaussianQ (s / σ) - σ * s * gaussianPDFReal 0 1 (s / σ) := by
        rw [hftc]; ring

private lemma integral_Ioi_sub_sq_mul_gaussianPDFReal (c s σ : ℝ) (hσ : 0 < σ) :
    ∫ y in Set.Ioi c, (y - c) ^ 2 * gaussianPDFReal s (σ ^ 2).toNNReal y =
      (σ ^ 2 + (c - s) ^ 2) * gaussianQ ((c - s) / σ) -
        σ * (c - s) * gaussianPDFReal 0 1 ((c - s) / σ) := by
  let v := (σ ^ 2).toNNReal
  let f : ℝ → ℝ := fun y ↦ (y - c) ^ 2 * gaussianPDFReal s v y
  have hrefl : ∫ y in Set.Ioi c, f y =
      ∫ u in Set.Iio (0 : ℝ), u ^ 2 * gaussianPDFReal (c - s) v u := by
    have heq_neg : ∫ y, (Set.Ioi c).indicator f y =
        ∫ u, (Set.Ioi c).indicator f (c - u) := by
      calc ∫ y, (Set.Ioi c).indicator f y
          = ∫ y, (Set.Ioi c).indicator f (y + c) := (integral_add_right_eq_self _ c).symm
        _ = ∫ u, (Set.Ioi c).indicator f (-u + c) :=
            (integral_neg_eq_self (fun u ↦ (Set.Ioi c).indicator f (u + c)) volume).symm
        _ = ∫ u, (Set.Ioi c).indicator f (c - u) := by
            refine integral_congr_ae (ae_of_all _ fun u ↦ ?_); ring_nf
    rw [← integral_indicator measurableSet_Ioi, heq_neg, ← integral_indicator measurableSet_Iio]
    refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
    dsimp only
    by_cases hu : u < 0
    · have hcu : c - u ∈ Set.Ioi c := mem_Ioi.mpr (by linarith only [hu])
      rw [Set.indicator_of_mem hcu, Set.indicator_of_mem (mem_Iio.mpr hu)]
      dsimp only [f]
      rw [show (c - u - c) ^ 2 = u ^ 2 by ring]
      congr 1
      simp [gaussianPDFReal, show (c - u - s) ^ 2 = (u - (c - s)) ^ 2 by ring]
    · have hcu : c - u ∉ Set.Ioi c := fun h ↦ hu (by linarith only [mem_Ioi.mp h])
      have hu_not : u ∉ Set.Iio (0 : ℝ) := hu
      rw [Set.indicator_of_notMem hcu, Set.indicator_of_notMem hu_not]
  rw [hrefl]
  exact integral_Iio_zero_sq_mul_gaussianPDFReal (c - s) σ hσ

private lemma integral_Icc_gaussianPDFReal (c s σ : ℝ) (hc : 0 ≤ c) (hσ : 0 < σ) :
    ∫ y in Set.Icc (0 : ℝ) c, gaussianPDFReal s (σ ^ 2).toNNReal y =
      1 - gaussianQ (s / σ) - gaussianQ ((c - s) / σ) := by
  let v := (σ ^ 2).toNNReal
  have hv := sigma_sq_toNNReal_ne_zero hσ
  have hint := integrable_gaussianPDFReal s v
  have huni : Set.Iio (0 : ℝ) ∪ Set.Icc (0 : ℝ) c ∪ Set.Ioi c = Set.univ := by
    ext y; simp only [mem_union, mem_Iio, mem_Icc, mem_Ioi, mem_univ, iff_true]
    rcases lt_or_ge y 0 with hy | hy
    · exact Or.inl (Or.inl hy)
    · rcases le_or_gt y c with hyc | hyc
      · exact Or.inl (Or.inr ⟨hy, hyc⟩)
      · exact Or.inr hyc
  have hdisj1 : Disjoint (Set.Iio (0 : ℝ)) (Set.Icc (0 : ℝ) c) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ (not_le.mpr h1) h2.1
  have hdisj2 : Disjoint (Set.Iio (0 : ℝ) ∪ Set.Icc (0 : ℝ) c) (Set.Ioi c) := by
    rw [Set.disjoint_union_left]
    exact ⟨Set.disjoint_left.mpr fun _ h1 h2 ↦
        by linarith only [mem_Iio.mp h1, mem_Ioi.mp h2, hc],
      Set.disjoint_left.mpr fun _ h1 h2 ↦ (not_lt.mpr h1.2) h2⟩
  have hsplit : ∫ y, gaussianPDFReal s v y =
      (∫ y in Set.Iio (0 : ℝ), gaussianPDFReal s v y) +
        (∫ y in Set.Icc (0 : ℝ) c, gaussianPDFReal s v y) +
        (∫ y in Set.Ioi c, gaussianPDFReal s v y) := by
    rw [← setIntegral_univ, ← huni,
      setIntegral_union hdisj2 measurableSet_Ioi
        (hint.integrableOn.union hint.integrableOn) hint.integrableOn,
      setIntegral_union hdisj1 measurableSet_Icc hint.integrableOn hint.integrableOn]
  rw [integral_gaussianPDFReal_eq_one s hv, integral_Iio_zero_gaussianPDFReal s σ hσ,
    integral_Ioi_gaussianPDFReal c s σ hσ] at hsplit
  dsimp only [v] at hsplit
  linarith only [hsplit]

private lemma intervalIntegral_sub_mul_gaussianPDFReal (a b s σ : ℝ) (hσ : 0 < σ) :
    ∫ y in a..b, (y - a) * gaussianPDFReal s (σ ^ 2).toNNReal y =
      σ * (gaussianPDFReal 0 1 ((s - a) / σ) - gaussianPDFReal 0 1 ((b - s) / σ)) +
        (s - a) * (1 - gaussianQ ((s - a) / σ) - gaussianQ ((b - s) / σ)) := by
  let v := (σ ^ 2).toNNReal
  have hv := sigma_sq_toNNReal_ne_zero hσ
  have hv_coe : (v : ℝ) = σ ^ 2 := coe_sigma_sq_toNNReal σ
  let H : ℝ → ℝ := fun y ↦ -σ ^ 2 * gaussianPDFReal s v y + (s - a) * cdf (gaussianReal s v) y
  have hH_deriv : ∀ y ∈ Set.uIcc a b,
      HasDerivAt H ((y - a) * gaussianPDFReal s v y) y := fun y _ ↦ by
    have h1 := (TauCeti.Probability.hasDerivAt_gaussianPDFReal s v y).const_mul (-σ ^ 2)
    have h2 := (TauCeti.Probability.hasDerivAt_cdf_gaussianReal s hv y).const_mul (s - a)
    rw [hv_coe] at h1
    refine (h1.add h2).congr_deriv ?_
    field_simp [hσ.ne']
    ring
  have hint : IntervalIntegrable (fun y ↦ (y - a) * gaussianPDFReal s v y) volume a b :=
    ((continuous_id.sub continuous_const).mul
      (TauCeti.Probability.contDiff_gaussianPDFReal (n := 1) s v).continuous).intervalIntegrable
      a b
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hH_deriv hint]
  have hpdf_eq : ∀ y : ℝ, σ ^ 2 * gaussianPDFReal s v y =
      σ * gaussianPDFReal 0 1 ((y - s) / σ) := fun y ↦ by
    rw [TauCeti.Probability.gaussianPDFReal_eq_gaussianPDFReal_zero_one,
      sqrt_sigma_sq_toNNReal hσ]
    field_simp [hσ.ne']
  have hcdf_eq : ∀ y : ℝ, cdf (gaussianReal s v) y = 1 - gaussianQ ((y - s) / σ) := fun y ↦ by
    rw [TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one s hv y,
      sqrt_sigma_sq_toNNReal hσ, gaussianQ_eq_one_sub_cdf]
    ring
  dsimp only [H]
  rw [hcdf_eq b, hcdf_eq a,
    show -σ ^ 2 * gaussianPDFReal s v b + (s - a) * (1 - gaussianQ ((b - s) / σ)) -
        (-σ ^ 2 * gaussianPDFReal s v a + (s - a) * (1 - gaussianQ ((a - s) / σ))) =
      (σ ^ 2 * gaussianPDFReal s v a - σ ^ 2 * gaussianPDFReal s v b) +
        (s - a) * ((1 - gaussianQ ((b - s) / σ)) - (1 - gaussianQ ((a - s) / σ))) by ring,
    hpdf_eq a, hpdf_eq b,
    show (a - s) / σ = -((s - a) / σ) by ring,
    TauCeti.Probability.gaussianPDFReal_zero_neg, gaussianQ_neg]
  ring

private lemma integral_Icc_max_sub_mul_gaussianPDFReal {a c : ℝ} (ha0 : 0 ≤ a) (hac : a ≤ c)
    (s σ : ℝ) (hσ : 0 < σ) :
    ∫ y in Set.Icc (0 : ℝ) c, max (y - a) 0 * gaussianPDFReal s (σ ^ 2).toNNReal y =
      σ * (gaussianPDFReal 0 1 ((s - a) / σ) - gaussianPDFReal 0 1 ((c - s) / σ)) +
        (s - a) * (1 - gaussianQ ((s - a) / σ) - gaussianQ ((c - s) / σ)) := by
  let v := (σ ^ 2).toNNReal
  have hc0 : 0 ≤ c := ha0.trans hac
  have hint : Continuous (fun y : ℝ ↦ max (y - a) 0 * gaussianPDFReal s v y) :=
    ((continuous_id.sub continuous_const).max continuous_const).mul
      (TauCeti.Probability.contDiff_gaussianPDFReal (n := 1) s v).continuous
  rw [Measure.restrict_congr_set Ioc_ae_eq_Icc.symm,
    ← intervalIntegral.integral_of_le hc0,
    ← intervalIntegral.integral_add_adjacent_intervals
      (hint.intervalIntegrable 0 a) (hint.intervalIntegrable a c)]
  have hzero : ∫ y in (0 : ℝ)..a, max (y - a) 0 * gaussianPDFReal s v y = 0 := by
    rw [intervalIntegral.integral_of_le ha0]
    refine setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ ?_
    rw [max_eq_right (sub_nonpos.mpr hy.2), zero_mul]
  have hpos : ∫ y in a..c, max (y - a) 0 * gaussianPDFReal s v y =
      ∫ y in a..c, (y - a) * gaussianPDFReal s v y := by
    refine intervalIntegral.integral_congr fun y hy ↦ ?_
    rw [Set.uIcc_of_le hac] at hy
    rw [max_eq_left (sub_nonneg.mpr hy.1)]
  rw [hzero, zero_add, hpos]
  exact intervalIntegral_sub_mul_gaussianPDFReal a c s σ hσ

/-! ### KL Divergence Evaluation and Monotonicity Bound (`app:dual`) -/

private lemma integral_gaussianPDFReal_mul_log_gaussianPDFReal (s σ : ℝ) (hσ : 0 < σ) :
    let v := (σ ^ 2).toNNReal
    Integrable (fun y ↦ gaussianPDFReal s v y * Real.log (gaussianPDFReal s v y)) ∧
      ∫ y, gaussianPDFReal s v y * Real.log (gaussianPDFReal s v y) =
        -Real.log (Real.sqrt (2 * Real.pi * Real.exp 1) * σ) := by
  intro v
  have hv := sigma_sq_toNNReal_ne_zero hσ
  have hv_coe : (v : ℝ) = σ ^ 2 := coe_sigma_sq_toNNReal σ
  have heq : (fun y ↦ gaussianPDFReal s v y * Real.log (gaussianPDFReal s v y)) =
      fun y ↦ (-2⁻¹ * Real.log (2 * Real.pi * σ ^ 2)) * gaussianPDFReal s v y -
        ((2 * σ ^ 2)⁻¹ * ((y - s) ^ 2 * gaussianPDFReal s v y)) := by
    ext y
    rw [gaussianPDFReal, hv_coe, Real.log_mul (inv_ne_zero (by positivity)) (Real.exp_pos _).ne',
      Real.log_inv, Real.log_sqrt (by positivity), Real.log_exp]
    ring
  have hi1 : Integrable (fun y ↦
      (-2⁻¹ * Real.log (2 * Real.pi * σ ^ 2)) * gaussianPDFReal s v y) :=
    (integrable_gaussianPDFReal s v).const_mul _
  have hi2 : Integrable (fun y ↦ (2 * σ ^ 2)⁻¹ * ((y - s) ^ 2 * gaussianPDFReal s v y)) :=
    (integrable_sub_sq_mul_gaussianPDFReal s s σ hσ).const_mul _
  refine ⟨heq ▸ hi1.sub hi2, ?_⟩
  rw [heq, integral_sub hi1 hi2, integral_const_mul, integral_const_mul,
    integral_gaussianPDFReal_eq_one s hv]
  have hvar : ∫ y, (y - s) ^ 2 * gaussianPDFReal s v y = σ ^ 2 := by
    have hsmul : ∫ y, (y - s) ^ 2 * gaussianPDFReal s v y =
        ∫ y, (y - s) ^ 2 ∂(gaussianReal s v) := by
      dsimp only [v]
      rw [integral_gaussianReal_eq_integral_smul hv]
      exact integral_congr_ae (ae_of_all _ fun y ↦ by simp [smul_eq_mul, mul_comm])
    have hv_eq := variance_eq_integral (μ := gaussianReal s v) aemeasurable_id
    simp only [id_eq] at hv_eq
    rw [variance_id_gaussianReal, integral_id_gaussianReal, hv_coe] at hv_eq
    exact hsmul.trans hv_eq.symm
  rw [hvar, mul_one]
  have hlog : Real.log (Real.sqrt (2 * Real.pi * Real.exp 1) * σ) =
      2⁻¹ * Real.log (2 * Real.pi * σ ^ 2) + 2⁻¹ := by
    have hsq : Real.sqrt (2 * Real.pi * Real.exp 1) * σ =
        Real.sqrt (2 * Real.pi * Real.exp 1 * σ ^ 2) := by
      rw [Real.sqrt_mul (by positivity) (σ ^ 2), Real.sqrt_sq hσ.le]
    rw [hsq, Real.log_sqrt (by positivity),
      show 2 * Real.pi * Real.exp 1 * σ ^ 2 = (2 * Real.pi * σ ^ 2) * Real.exp 1 by ring,
      Real.log_mul (by positivity) (Real.exp_pos 1).ne', Real.log_exp]
    ring
  rw [hlog]
  field_simp [hσ.ne']
  ring

private lemma integral_gaussianPDFReal_mul_log_dualAuxPDF {n : ℕ} (h lam : Fin n → ℝ)
    {σ δ : ℝ} (hσ : 0 < σ) (hδ : 0 < δ) (s : ℝ) :
    Integrable (fun y ↦
      gaussianPDFReal s (σ ^ 2).toNNReal y * Real.log (dualAuxPDF h lam σ δ y)) ∧
      ∫ y, gaussianPDFReal s (σ ^ 2).toNNReal y * Real.log (dualAuxPDF h lam σ δ y) =
        (∫ y in Set.Iio (0 : ℝ), gaussianPDFReal s (σ ^ 2).toNNReal y *
          (Real.log (dualAuxBeta h lam σ δ / (Real.sqrt (2 * Real.pi) * σ)) -
            y ^ 2 / (2 * σ ^ 2))) +
        (∫ y in Set.Icc (0 : ℝ) (1 + δ), gaussianPDFReal s (σ ^ 2).toNNReal y *
          (Real.log ((1 - dualAuxBeta h lam σ δ) / dualNormConst h lam δ) +
            (-((if hn : 0 < n then lam ⟨0, hn⟩ else 0) * y) -
              ∑ i : Fin n,
                if 1 ≤ (i : ℕ) then lam i * max (y - partialGainSum h i) 0 else 0))) +
        ∫ y in Set.Ioi (1 + δ), gaussianPDFReal s (σ ^ 2).toNNReal y *
          (Real.log (dualAuxBeta h lam σ δ / (Real.sqrt (2 * Real.pi) * σ)) -
            (y - (1 + δ)) ^ 2 / (2 * σ ^ 2)) := by
  let v := (σ ^ 2).toNNReal
  let f := gaussianPDFReal s v
  let β := dualAuxBeta h lam σ δ
  let P := dualNormConst h lam δ
  have hβ0 := dualAuxBeta_pos h lam hσ hδ
  have hβ1 := dualAuxBeta_lt_one h lam hσ hδ
  have hP0 := dualNormConst_pos h lam hδ
  let c0 := Real.log (β / (Real.sqrt (2 * Real.pi) * σ))
  let c1 := Real.log ((1 - β) / P)
  let F1 : ℝ → ℝ := fun y ↦ f y * (c0 - y ^ 2 / (2 * σ ^ 2))
  let F2 : ℝ → ℝ := fun y ↦ f y * (c1 +
    (-((if hn : 0 < n then lam ⟨0, hn⟩ else 0) * y) -
      ∑ i : Fin n, if 1 ≤ (i : ℕ) then lam i * max (y - partialGainSum h i) 0 else 0))
  let F3 : ℝ → ℝ := fun y ↦ f y * (c0 - (y - (1 + δ)) ^ 2 / (2 * σ ^ 2))
  have hi1 : Integrable ((Set.Iio 0).indicator F1) := by
    refine Integrable.indicator ?_ measurableSet_Iio
    have ha : Integrable (fun y ↦ c0 * f y) := (integrable_gaussianPDFReal s v).const_mul c0
    have hb : Integrable (fun y ↦ (2 * σ ^ 2)⁻¹ * ((y - 0) ^ 2 * f y)) :=
      (integrable_sub_sq_mul_gaussianPDFReal 0 s σ hσ).const_mul _
    exact (ha.sub hb).congr (ae_of_all _ fun y ↦ by dsimp only [Pi.sub_apply, F1]; ring)
  have hi2 : Integrable ((Set.Icc 0 (1 + δ)).indicator F2) := by
    refine (integrable_indicator_iff measurableSet_Icc).mpr ?_
    have hc : Continuous F2 :=
      (TauCeti.Probability.contDiff_gaussianPDFReal (n := 1) s v).continuous.mul
        (continuous_const.add (continuous_dualAuxExp h lam))
    exact hc.continuousOn.integrableOn_Icc
  have hi3 : Integrable ((Set.Ioi (1 + δ)).indicator F3) := by
    refine Integrable.indicator ?_ measurableSet_Ioi
    have ha : Integrable (fun y ↦ c0 * f y) := (integrable_gaussianPDFReal s v).const_mul c0
    have hb : Integrable (fun y ↦ (2 * σ ^ 2)⁻¹ * ((y - (1 + δ)) ^ 2 * f y)) :=
      (integrable_sub_sq_mul_gaussianPDFReal (1 + δ) s σ hσ).const_mul _
    exact (ha.sub hb).congr (ae_of_all _ fun y ↦ by dsimp only [Pi.sub_apply, F3]; ring)
  have hlog_eq : (fun y ↦ f y * Real.log (dualAuxPDF h lam σ δ y)) = fun y ↦
      (Set.Iio 0).indicator F1 y + (Set.Icc 0 (1 + δ)).indicator F2 y +
        (Set.Ioi (1 + δ)).indicator F3 y := by
    ext y
    have hlog_gauss : ∀ m : ℝ, Real.log (β * gaussianPDFReal m v y) =
        c0 - (y - m) ^ 2 / (2 * σ ^ 2) := fun m ↦ by
      rw [TauCeti.Probability.gaussianPDFReal_eq_gaussianPDFReal_zero_one,
        sqrt_sigma_sq_toNNReal hσ, TauCeti.Probability.gaussianPDFReal_zero_one,
        show β * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(((y - m) / σ) ^ 2 / 2)) / σ) =
          (β / (Real.sqrt (2 * Real.pi) * σ)) * Real.exp (-(y - m) ^ 2 / (2 * σ ^ 2)) by
          have he : -(((y - m) / σ) ^ 2 / 2) = -(y - m) ^ 2 / (2 * σ ^ 2) := by
            field_simp [hσ.ne']
          rw [he]; ring,
        Real.log_mul (div_pos hβ0 (by positivity)).ne' (Real.exp_pos _).ne', Real.log_exp]
      dsimp [c0]; ring
    rw [dualAuxPDF_apply]
    by_cases hlt : y < 0
    · have h1m : y ∈ Set.Iio (0 : ℝ) := hlt
      have h2m : y ∉ Set.Icc (0 : ℝ) (1 + δ) := fun hy ↦ hlt.not_ge hy.1
      have h3m : y ∉ Set.Ioi (1 + δ) := fun hy ↦
        hlt.not_gt ((by positivity : (0 : ℝ) < 1 + δ).trans (mem_Ioi.mp hy))
      simp only [hlt, ↓reduceIte]
      rw [Set.indicator_of_mem h1m, Set.indicator_of_notMem h2m, Set.indicator_of_notMem h3m,
        add_zero, add_zero, hlog_gauss 0, sub_zero]
    · by_cases hle : y ≤ 1 + δ
      · have h1m : y ∉ Set.Iio (0 : ℝ) := hlt
        have h2m : y ∈ Set.Icc (0 : ℝ) (1 + δ) := ⟨not_lt.mp hlt, hle⟩
        have h3m : y ∉ Set.Ioi (1 + δ) := not_lt.mpr hle
        simp only [hlt, hle, ↓reduceIte]
        rw [Set.indicator_of_notMem h1m, Set.indicator_of_mem h2m, Set.indicator_of_notMem h3m,
          zero_add, add_zero,
          Real.log_mul (div_pos (sub_pos.mpr hβ1) hP0).ne' (Real.exp_pos _).ne', Real.log_exp]
      · have h1m : y ∉ Set.Iio (0 : ℝ) := hlt
        have h2m : y ∉ Set.Icc (0 : ℝ) (1 + δ) := fun hy ↦ hle hy.2
        have h3m : y ∈ Set.Ioi (1 + δ) := not_le.mp hle
        simp only [hlt, hle, ↓reduceIte]
        rw [Set.indicator_of_notMem h1m, Set.indicator_of_notMem h2m, Set.indicator_of_mem h3m,
          zero_add, zero_add, hlog_gauss (1 + δ)]
  refine ⟨hlog_eq ▸ ((hi1.add hi2).add hi3), ?_⟩
  have hint12 : Integrable (fun y ↦ (Set.Iio 0).indicator F1 y +
      (Set.Icc 0 (1 + δ)).indicator F2 y) := hi1.add hi2
  change ∫ y, f y * Real.log (dualAuxPDF h lam σ δ y) =
    (∫ y in Set.Iio (0 : ℝ), F1 y) + (∫ y in Set.Icc (0 : ℝ) (1 + δ), F2 y) +
      ∫ y in Set.Ioi (1 + δ), F3 y
  rw [hlog_eq]
  rw [integral_add hint12 hi3, integral_add hi1 hi2,
    integral_indicator measurableSet_Iio, integral_indicator measurableSet_Icc,
    integral_indicator measurableSet_Ioi]

private lemma toReal_klDiv_gaussianReal_dualAuxMeasure {n : ℕ} (h lam : Fin n → ℝ)
    {σ δ : ℝ} (hσ : 0 < σ) (hδ : 0 < δ) (s : ℝ) :
    let v := (σ ^ 2).toNNReal
    klDiv (gaussianReal s v) (dualAuxMeasure h lam σ δ) ≠ ⊤ ∧
      (klDiv (gaussianReal s v) (dualAuxMeasure h lam σ δ)).toReal =
        -Real.log (Real.sqrt (2 * Real.pi * Real.exp 1) * σ) -
          ∫ y, gaussianPDFReal s v y * Real.log (dualAuxPDF h lam σ δ y) := by
  intro v
  have hv := sigma_sq_toNNReal_ne_zero hσ
  let f := gaussianPDFReal s v
  let g := dualAuxPDF h lam σ δ
  have hf_meas : Measurable f := measurable_gaussianPDFReal s v
  have hg_meas : Measurable g := measurable_dualAuxPDF h lam σ δ
  have hf0 : ∀ y, 0 ≤ f y := gaussianPDFReal_nonneg s v
  have hg0 : ∀ y, 0 < g y := dualAuxPDF_pos h lam hσ hδ
  have hgauss_eq : gaussianReal s v = volume.withDensity fun y ↦ ENNReal.ofReal (f y) := by
    rw [gaussianReal_of_var_ne_zero s hv, gaussianPDF_def]
  have haux_eq : dualAuxMeasure h lam σ δ = volume.withDensity fun y ↦ ENNReal.ofReal (g y) :=
    dualAuxMeasure_def h lam σ δ
  have hprob_f : IsProbabilityMeasure (volume.withDensity fun y ↦ ENNReal.ofReal (f y)) := by
    rw [← hgauss_eq]; infer_instance
  have hprob_g : IsProbabilityMeasure (volume.withDensity fun y ↦ ENNReal.ofReal (g y)) := by
    rw [← haux_eq]; exact isProbabilityMeasure_dualAuxMeasure h lam hσ hδ
  have hlogf := integral_gaussianPDFReal_mul_log_gaussianPDFReal s σ hσ
  have hlogg_int : Integrable (fun y ↦ f y * Real.log (g y)) :=
    (integral_gaussianPDFReal_mul_log_dualAuxPDF h lam hσ hδ s).1
  have hkl_int : Integrable (fun y ↦ f y * Real.log (f y / g y)) := by
    have heq : (fun y ↦ f y * Real.log (f y / g y)) =
        fun y ↦ f y * Real.log (f y) - f y * Real.log (g y) := by
      ext y
      rw [Real.log_div (gaussianPDFReal_pos s v y hv).ne' (hg0 y).ne']
      ring
    rw [heq]; exact hlogf.1.sub hlogg_int
  refine ⟨?_, ?_⟩
  · rw [hgauss_eq, haux_eq]
    exact klDiv_withDensity_ne_top hf_meas hg_meas hf0 hg0 hkl_int
  · rw [hgauss_eq, haux_eq,
      toReal_klDiv_withDensity_eq_densityKLDiv hf_meas hg_meas hf0 hg0 hkl_int,
      densityKLDiv_def,
      show (fun y ↦ f y * Real.log (f y / g y)) =
        fun y ↦ f y * Real.log (f y) - f y * Real.log (g y) from funext fun y ↦ by
        rw [Real.log_div (gaussianPDFReal_pos s v y hv).ne' (hg0 y).ne']; ring,
      integral_sub hlogf.1 hlogg_int, hlogf.2]

/-- Auxiliary function `g(s) = σ (φ(s/σ) - φ((1+δ-s)/σ)) - s (Q(s/σ) + Q((1+δ-s)/σ))`
(`app:dual`, `revised_version_black.tex:1959-1960`). -/
private noncomputable def dualTailShift (σ δ s : ℝ) : ℝ :=
  σ * (gaussianPDFReal 0 1 (s / σ) - gaussianPDFReal 0 1 ((1 + δ - s) / σ)) -
    s * (gaussianQ (s / σ) + gaussianQ ((1 + δ - s) / σ))

private lemma hasDerivAt_dualTailShift {σ δ : ℝ} (hσ : 0 < σ) (s : ℝ) :
    HasDerivAt (dualTailShift σ δ)
      (-(gaussianQ (s / σ) + gaussianQ ((1 + δ - s) / σ)) -
        ((1 + δ) / σ) * gaussianPDFReal 0 1 ((1 + δ - s) / σ)) s := by
  have hu1 : HasDerivAt (fun x : ℝ ↦ x / σ) (1 / σ) s := by
    simpa using (hasDerivAt_id s).div_const σ
  have hu2 : HasDerivAt (fun x : ℝ ↦ (1 + δ - x) / σ) (-1 / σ) s := by
    simpa using ((hasDerivAt_id s).const_sub (1 + δ)).div_const σ
  have hp1 := (TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 1 (s / σ)).comp s hu1
  have hp2 :=
    (TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 1 ((1 + δ - s) / σ)).comp s hu2
  have hq1 := (hasDerivAt_gaussianQ (s / σ)).comp s hu1
  have hq2 := (hasDerivAt_gaussianQ ((1 + δ - s) / σ)).comp s hu2
  have hterm1 := (hp1.sub hp2).const_mul σ
  have hterm2 := (hasDerivAt_id s).mul (hq1.add hq2)
  refine (hterm1.sub hterm2).congr_deriv ?_
  simp only [sub_zero, NNReal.coe_one, div_one, id_eq, Pi.add_apply, Function.comp_apply]
  field_simp [hσ.ne']
  ring

private lemma antitoneOn_dualTailShift {σ δ : ℝ} (hσ : 0 < σ) (hδ : 0 < δ) :
    AntitoneOn (dualTailShift σ δ) (Set.Icc (0 : ℝ) 1) := by
  refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
    (fun s _ ↦ (hasDerivAt_dualTailShift hσ s).continuousAt.continuousWithinAt)
    (fun s _ ↦ (hasDerivAt_dualTailShift hσ s).differentiableAt.differentiableWithinAt) ?_
  intro s _
  rw [(hasDerivAt_dualTailShift hσ s).deriv]
  have hq1 := gaussianQ_nonneg (s / σ)
  have hq2 := gaussianQ_nonneg ((1 + δ - s) / σ)
  have hp2 := gaussianPDFReal_nonneg 0 1 ((1 + δ - s) / σ)
  have h1δ : 0 ≤ (1 + δ) / σ := div_nonneg (by positivity) hσ.le
  exact sub_nonpos.mpr ((neg_nonpos.mpr (add_nonneg hq1 hq2)).trans (mul_nonneg h1δ hp2))

private lemma dualTailShift_zero (σ δ : ℝ) :
    dualTailShift σ δ 0 =
      σ / Real.sqrt (2 * Real.pi) * (1 - Real.exp (-(1 + δ) ^ 2 / (2 * σ ^ 2))) := by
  rw [dualTailShift, zero_div, zero_mul, sub_zero, sub_zero,
    TauCeti.Probability.gaussianPDFReal_zero_one, TauCeti.Probability.gaussianPDFReal_zero_one]
  simp only [zero_pow two_ne_zero, zero_div, neg_zero, Real.exp_zero, mul_one]
  rw [show -(((1 + δ) / σ) ^ 2 / 2) = -(1 + δ) ^ 2 / (2 * σ ^ 2) by ring]
  ring

private lemma dualTailShift_one (σ δ : ℝ) :
    dualTailShift σ δ 1 =
      σ * (gaussianPDFReal 0 1 (1 / σ) - gaussianPDFReal 0 1 (δ / σ)) -
        (gaussianQ (1 / σ) + gaussianQ (δ / σ)) := by
  simp only [dualTailShift, one_mul, add_sub_cancel_left]

private lemma integral_Icc_max_sub_le {a s σ δ : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (hs : s ∈ Set.Icc (0 : ℝ) 1) (hσ : 0 < σ) (hδ : 0 < δ) :
    ∫ y in Set.Icc (0 : ℝ) (1 + δ), max (y - a) 0 * gaussianPDFReal s (σ ^ 2).toNNReal y ≤
      max (s - a) 0 +
        σ / Real.sqrt (2 * Real.pi) * (1 - Real.exp (-(1 + δ) ^ 2 / (2 * σ ^ 2))) := by
  rw [integral_Icc_max_sub_mul_gaussianPDFReal ha.1 (ha.2.trans (le_add_of_nonneg_right hδ.le))
    s σ hσ]
  have hphi_le : gaussianPDFReal 0 1 ((s - a) / σ) ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by
    rw [TauCeti.Probability.gaussianPDFReal_zero_one]
    exact mul_le_of_le_one_right (by positivity)
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
  have hphi_ge : (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 + δ) ^ 2 / (2 * σ ^ 2)) ≤
      gaussianPDFReal 0 1 ((1 + δ - s) / σ) := by
    rw [TauCeti.Probability.gaussianPDFReal_zero_one]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    have h0 : 0 ≤ (1 + δ - s) / σ :=
      div_nonneg (sub_nonneg.mpr (hs.2.trans (le_add_of_nonneg_right hδ.le))) hσ.le
    have hle : (1 + δ - s) / σ ≤ (1 + δ) / σ :=
      div_le_div_of_nonneg_right (sub_le_self (1 + δ) hs.1) hσ.le
    have hsq : ((1 + δ - s) / σ) ^ 2 ≤ ((1 + δ) / σ) ^ 2 := pow_le_pow_left₀ h0 hle 2
    rw [show -(1 + δ) ^ 2 / (2 * σ ^ 2) = -(((1 + δ) / σ) ^ 2 / 2) by field_simp [hσ.ne']]
    exact neg_le_neg (div_le_div_of_nonneg_right hsq zero_le_two)
  have h1 : σ * (gaussianPDFReal 0 1 ((s - a) / σ) - gaussianPDFReal 0 1 ((1 + δ - s) / σ)) ≤
      σ / Real.sqrt (2 * Real.pi) * (1 - Real.exp (-(1 + δ) ^ 2 / (2 * σ ^ 2))) := by
    have hdiff : gaussianPDFReal 0 1 ((s - a) / σ) - gaussianPDFReal 0 1 ((1 + δ - s) / σ) ≤
        (Real.sqrt (2 * Real.pi))⁻¹ * (1 - Real.exp (-(1 + δ) ^ 2 / (2 * σ ^ 2))) :=
      (sub_le_sub hphi_le hphi_ge).trans_eq (by ring)
    exact (mul_le_mul_of_nonneg_left hdiff hσ.le).trans_eq (by ring)
  have h2 : (s - a) * (1 - gaussianQ ((s - a) / σ) - gaussianQ ((1 + δ - s) / σ)) ≤
      max (s - a) 0 := by
    rcases le_or_gt a s with has | hsa
    · have hq_le : 1 - gaussianQ ((s - a) / σ) - gaussianQ ((1 + δ - s) / σ) ≤ 1 :=
        (sub_le_self _ (gaussianQ_nonneg _)).trans (sub_le_self _ (gaussianQ_nonneg _))
      rw [max_eq_left (sub_nonneg.mpr has)]
      exact mul_le_of_le_one_right (sub_nonneg.mpr has) hq_le
    · have hq1 : gaussianQ ((s - a) / σ) ≤ gaussianQ ((s - 1) / σ) :=
        antitone_gaussianQ (div_le_div_of_nonneg_right (sub_le_sub_left ha.2 s) hσ.le)
      have hq2 : gaussianQ ((1 + δ - s) / σ) ≤ gaussianQ (-((s - 1) / σ)) :=
        antitone_gaussianQ (by
          rw [← neg_div, neg_sub]
          exact div_le_div_of_nonneg_right (sub_le_sub_right (le_add_of_nonneg_right hδ.le) s)
            hσ.le)
      rw [gaussianQ_neg] at hq2
      have hq_nn : 0 ≤ 1 - gaussianQ ((s - a) / σ) - gaussianQ ((1 + δ - s) / σ) := by
        linarith only [hq1, hq2]
      rw [max_eq_right (sub_nonpos.mpr hsa.le)]
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hsa.le) hq_nn
  exact (add_le_add h1 h2).trans_eq (add_comm _ _)

private lemma dualTail_middle_piece_bound {n : ℕ} {h lam : Fin n → ℝ} (hh : IsGainVector h)
    {σ δ s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (hσ : 0 < σ) (hδ : 0 < δ)
    (hlam_pos : ∀ i : Fin n, 0 < (i : ℕ) → 0 ≤ lam i) :
    -∫ y in Set.Icc (0 : ℝ) (1 + δ),
        gaussianPDFReal s (σ ^ 2).toNNReal y *
          (Real.log ((1 - dualAuxBeta h lam σ δ) / dualNormConst h lam δ) +
            (-((if hn : 0 < n then lam ⟨0, hn⟩ else 0) * y) -
              ∑ i : Fin n,
                if 1 ≤ (i : ℕ) then lam i * max (y - partialGainSum h i) 0 else 0)) ≤
      -Real.log ((1 - dualAuxBeta h lam σ δ) / dualNormConst h lam δ) *
          (1 - gaussianQ (s / σ) - gaussianQ ((1 + δ - s) / σ)) +
        lam ⟨0, hh.pos_dim⟩ * s + lam ⟨0, hh.pos_dim⟩ * dualTailShift σ δ s +
        ∑ i : Fin n, if 1 ≤ (i : ℕ) then
          lam i * max (s - partialGainSum h i) 0 +
            lam i * σ / Real.sqrt (2 * Real.pi) * (1 - Real.exp (-(1 + δ) ^ 2 / (2 * σ ^ 2)))
        else 0 := by
  let v := (σ ^ 2).toNNReal
  let f := gaussianPDFReal s v
  let c1 := Real.log ((1 - dualAuxBeta h lam σ δ) / dualNormConst h lam δ)
  have hc0 : (0 : ℝ) ≤ 1 + δ := by positivity
  have hi_f : IntegrableOn f (Set.Icc 0 (1 + δ)) := (integrable_gaussianPDFReal s v).integrableOn
  have hi_c1 : IntegrableOn (fun y ↦ c1 * f y) (Set.Icc 0 (1 + δ)) := hi_f.const_mul c1
  have hi_max : ∀ a : ℝ, IntegrableOn (fun y ↦ max (y - a) 0 * f y) (Set.Icc 0 (1 + δ)) :=
    fun a ↦ (((continuous_id.sub continuous_const).max continuous_const).mul
      (TauCeti.Probability.contDiff_gaussianPDFReal (n := 1) s
        v).continuous).continuousOn.integrableOn_Icc
  have hi_0 : IntegrableOn (fun y ↦ lam ⟨0, hh.pos_dim⟩ * (max (y - 0) 0 * f y))
      (Set.Icc 0 (1 + δ)) := (hi_max 0).const_mul _
  have hi_piece : ∀ i : Fin n, IntegrableOn (fun y ↦
      if 1 ≤ (i : ℕ) then lam i * (max (y - partialGainSum h i) 0 * f y) else 0)
      (Set.Icc 0 (1 + δ)) := fun i ↦ by
    split_ifs
    · exact (hi_max _).const_mul (lam i)
    · exact integrableOn_zero
  have hi_sum : IntegrableOn (fun y ↦ ∑ i : Fin n,
      if 1 ≤ (i : ℕ) then lam i * (max (y - partialGainSum h i) 0 * f y) else 0)
      (Set.Icc 0 (1 + δ)) :=
    integrable_finsetSum _ fun i _ ↦ hi_piece i
  have hcongr : ∫ y in Set.Icc (0 : ℝ) (1 + δ), f y * (c1 +
      (-((if hn : 0 < n then lam ⟨0, hn⟩ else 0) * y) -
        ∑ i : Fin n, if 1 ≤ (i : ℕ) then lam i * max (y - partialGainSum h i) 0 else 0)) =
      ∫ y in Set.Icc (0 : ℝ) (1 + δ), (c1 * f y - lam ⟨0, hh.pos_dim⟩ * (max (y - 0) 0 * f y) -
        ∑ i : Fin n,
          if 1 ≤ (i : ℕ) then lam i * (max (y - partialGainSum h i) 0 * f y) else 0) := by
    refine setIntegral_congr_fun measurableSet_Icc fun y hy ↦ ?_
    rw [dite_eq_left hh.pos_dim, sub_zero, max_eq_left hy.1]
    have hsum : f y * ∑ i : Fin n,
        (if 1 ≤ (i : ℕ) then lam i * max (y - partialGainSum h i) 0 else 0) =
        ∑ i : Fin n,
          if 1 ≤ (i : ℕ) then lam i * (max (y - partialGainSum h i) 0 * f y) else 0 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> ring
    rw [mul_add, mul_sub, hsum]
    ring
  have hsplit : ∫ y in Set.Icc (0 : ℝ) (1 + δ), (c1 * f y -
      lam ⟨0, hh.pos_dim⟩ * (max (y - 0) 0 * f y) -
      ∑ i : Fin n,
        if 1 ≤ (i : ℕ) then lam i * (max (y - partialGainSum h i) 0 * f y) else 0) =
      c1 * (∫ y in Set.Icc (0 : ℝ) (1 + δ), f y) -
        lam ⟨0, hh.pos_dim⟩ * (∫ y in Set.Icc (0 : ℝ) (1 + δ), max (y - 0) 0 * f y) -
        ∑ i : Fin n, if 1 ≤ (i : ℕ) then
          lam i * ∫ y in Set.Icc (0 : ℝ) (1 + δ), max (y - partialGainSum h i) 0 * f y
        else 0 := by
    have hsub1 : IntegrableOn (fun y ↦ c1 * f y - lam ⟨0, hh.pos_dim⟩ * (max (y - 0) 0 * f y))
        (Set.Icc 0 (1 + δ)) := hi_c1.sub hi_0
    rw [integral_sub hsub1 hi_sum, integral_sub hi_c1 hi_0, integral_const_mul,
      integral_const_mul, integral_finsetSum _ fun i _ ↦ hi_piece i]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs
    · rw [integral_const_mul]
    · simp
  have h0_eq : ∫ y in Set.Icc (0 : ℝ) (1 + δ), max (y - 0) 0 * f y =
      s + dualTailShift σ δ s := by
    dsimp only [f, v]
    rw [integral_Icc_max_sub_mul_gaussianPDFReal le_rfl hc0 s σ hσ]
    dsimp only [dualTailShift]
    simp only [sub_zero]
    ring
  have hsum_le : ∑ i : Fin n, (if 1 ≤ (i : ℕ) then
        lam i * ∫ y in Set.Icc (0 : ℝ) (1 + δ), max (y - partialGainSum h i) 0 * f y else 0) ≤
      ∑ i : Fin n, if 1 ≤ (i : ℕ) then
        lam i * max (s - partialGainSum h i) 0 +
          lam i * σ / Real.sqrt (2 * Real.pi) * (1 - Real.exp (-(1 + δ) ^ 2 / (2 * σ ^ 2)))
      else 0 := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    split_ifs with hi
    · have hle_i := integral_Icc_max_sub_le (partialGainSum_mem_Icc hh i) hs hσ hδ
      calc lam i * ∫ y in Set.Icc (0 : ℝ) (1 + δ), max (y - partialGainSum h i) 0 * f y
          ≤ lam i * (max (s - partialGainSum h i) 0 +
              σ / Real.sqrt (2 * Real.pi) * (1 - Real.exp (-(1 + δ) ^ 2 / (2 * σ ^ 2)))) :=
            mul_le_mul_of_nonneg_left hle_i (hlam_pos i hi)
        _ = _ := by ring
    · exact le_rfl
  dsimp only [f, v, c1] at hcongr hsplit h0_eq hsum_le ⊢
  calc -∫ y in Set.Icc (0 : ℝ) (1 + δ),
        gaussianPDFReal s (σ ^ 2).toNNReal y *
          (Real.log ((1 - dualAuxBeta h lam σ δ) / dualNormConst h lam δ) +
            (-((if hn : 0 < n then lam ⟨0, hn⟩ else 0) * y) -
              ∑ i : Fin n,
                if 1 ≤ (i : ℕ) then lam i * max (y - partialGainSum h i) 0 else 0))
      = -(Real.log ((1 - dualAuxBeta h lam σ δ) / dualNormConst h lam δ) *
            (1 - gaussianQ (s / σ) - gaussianQ ((1 + δ - s) / σ)) -
          lam ⟨0, hh.pos_dim⟩ * (s + dualTailShift σ δ s) -
          ∑ i : Fin n, if 1 ≤ (i : ℕ) then
            lam i * ∫ y in Set.Icc (0 : ℝ) (1 + δ),
              max (y - partialGainSum h i) 0 * gaussianPDFReal s (σ ^ 2).toNNReal y
          else 0) := by
        rw [hcongr, hsplit, integral_Icc_gaussianPDFReal (1 + δ) s σ hc0 hσ, h0_eq]
    _ = -Real.log ((1 - dualAuxBeta h lam σ δ) / dualNormConst h lam δ) *
            (1 - gaussianQ (s / σ) - gaussianQ ((1 + δ - s) / σ)) +
          lam ⟨0, hh.pos_dim⟩ * s + lam ⟨0, hh.pos_dim⟩ * dualTailShift σ δ s +
          ∑ i : Fin n, if 1 ≤ (i : ℕ) then
            lam i * ∫ y in Set.Icc (0 : ℝ) (1 + δ),
              max (y - partialGainSum h i) 0 * gaussianPDFReal s (σ ^ 2).toNNReal y
          else 0 := by ring
    _ ≤ _ := add_le_add_right hsum_le _

private lemma toReal_klDiv_dualAuxMeasure_le_tailShift {n : ℕ} {h lam : Fin n → ℝ}
    (hh : IsGainVector h) (hlam_pos : ∀ i : Fin n, 0 < (i : ℕ) → 0 ≤ lam i)
    {σ δ s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (hσ : 0 < σ) (hδ : 0 < δ) :
    (klDiv (gaussianReal s (σ ^ 2).toNNReal) (dualAuxMeasure h lam σ δ)).toReal ≤
      Real.log (1 + dualNormConst h lam δ / (Real.sqrt (2 * Real.pi * Real.exp 1) * σ)) +
        lam ⟨0, hh.pos_dim⟩ * s + lam ⟨0, hh.pos_dim⟩ * dualTailShift σ δ s +
        ∑ i : Fin n, if 1 ≤ (i : ℕ) then
          lam i * max (s - partialGainSum h i) 0 +
            lam i * σ / Real.sqrt (2 * Real.pi) * (1 - Real.exp (-(1 + δ) ^ 2 / (2 * σ ^ 2)))
        else 0 := by
  let v := (σ ^ 2).toNNReal
  let f := gaussianPDFReal s v
  let β := dualAuxBeta h lam σ δ
  let P := dualNormConst h lam δ
  let K := Real.sqrt (2 * Real.pi * Real.exp 1) * σ
  have hβ0 := dualAuxBeta_pos h lam hσ hδ
  have hβ1 := dualAuxBeta_lt_one h lam hσ hδ
  have hP0 := dualNormConst_pos h lam hδ
  have hK0 : 0 < K := by positivity
  let c0 := Real.log (β / (Real.sqrt (2 * Real.pi) * σ))
  let c1 := Real.log ((1 - β) / P)
  let F1 : ℝ → ℝ := fun y ↦ f y * (c0 - y ^ 2 / (2 * σ ^ 2))
  let F2 : ℝ → ℝ := fun y ↦ f y * (c1 +
    (-((if hn : 0 < n then lam ⟨0, hn⟩ else 0) * y) -
      ∑ i : Fin n, if 1 ≤ (i : ℕ) then lam i * max (y - partialGainSum h i) 0 else 0))
  let F3 : ℝ → ℝ := fun y ↦ f y * (c0 - (y - (1 + δ)) ^ 2 / (2 * σ ^ 2))
  have hc0_eq : -c0 + 2⁻¹ = Real.log (P + K) := by
    have hK_fac : K = Real.sqrt (2 * Real.pi) * σ * Real.sqrt (Real.exp 1) := by
      dsimp only [K]
      rw [Real.sqrt_mul (by positivity) (Real.exp 1)]
      ring
    have hlog_inv : Real.log (β / K) = -Real.log (P + K) := by
      rw [show β / K = (P + K)⁻¹ from dualAuxBeta_div_eq_inv h lam hσ hδ, Real.log_inv]
    have hlog_sqrt_e : Real.log (Real.sqrt (Real.exp 1)) = 2⁻¹ := by
      rw [Real.log_sqrt (Real.exp_pos 1).le, Real.log_exp, one_div]
    have hlog_split : Real.log (β / K) = c0 - Real.log (Real.sqrt (Real.exp 1)) := by
      rw [hK_fac, show β / (Real.sqrt (2 * Real.pi) * σ * Real.sqrt (Real.exp 1)) =
        (β / (Real.sqrt (2 * Real.pi) * σ)) / Real.sqrt (Real.exp 1) by ring,
        Real.log_div (div_pos hβ0 (by positivity)).ne' (Real.sqrt_pos.mpr (Real.exp_pos 1)).ne']
    calc -c0 + 2⁻¹
        = -(c0 - Real.log (Real.sqrt (Real.exp 1))) := by rw [hlog_sqrt_e]; ring
      _ = -Real.log (β / K) := by rw [← hlog_split]
      _ = Real.log (P + K) := by rw [hlog_inv, neg_neg]
  have hc1_eq : -c1 = Real.log (P + K) := by
    dsimp only [c1]
    rw [← dualAuxBeta_div_eq h lam hσ hδ, dualAuxBeta_div_eq_inv h lam hσ hδ,
      Real.log_inv, neg_neg]
  have hI1 : -∫ y in Set.Iio (0 : ℝ), F1 y ≤ Real.log (P + K) * gaussianQ (s / σ) := by
    have h1 : IntegrableOn (fun y ↦ c0 * f y) (Set.Iio 0) :=
      ((integrable_gaussianPDFReal s v).const_mul c0).integrableOn
    have h2 : IntegrableOn (fun y ↦ (2 * σ ^ 2)⁻¹ * (y ^ 2 * f y)) (Set.Iio 0) := by
      simpa only [sub_zero] using
        ((integrable_sub_sq_mul_gaussianPDFReal 0 s σ hσ).const_mul (2 * σ ^ 2)⁻¹).integrableOn
    have heq : ∫ y in Set.Iio (0 : ℝ), F1 y =
        c0 * (∫ y in Set.Iio (0 : ℝ), f y) -
          (2 * σ ^ 2)⁻¹ * ∫ y in Set.Iio (0 : ℝ), y ^ 2 * f y := by
      have hF1 : F1 = fun y ↦ c0 * f y - (2 * σ ^ 2)⁻¹ * (y ^ 2 * f y) :=
        funext fun y ↦ by dsimp only [F1]; ring
      rw [hF1, integral_sub h1 h2, integral_const_mul, integral_const_mul]
    dsimp only [f, v] at heq
    rw [heq, integral_Iio_zero_gaussianPDFReal s σ hσ,
      integral_Iio_zero_sq_mul_gaussianPDFReal s σ hσ]
    have halg : -(c0 * gaussianQ (s / σ) - (2 * σ ^ 2)⁻¹ *
          ((σ ^ 2 + s ^ 2) * gaussianQ (s / σ) - σ * s * gaussianPDFReal 0 1 (s / σ))) =
        (-c0 + 2⁻¹) * gaussianQ (s / σ) +
          2⁻¹ * (s / σ) * ((s / σ) * gaussianQ (s / σ) - gaussianPDFReal 0 1 (s / σ)) := by
      field_simp [hσ.ne']; ring
    have htail := mul_gaussianQ_lt_gaussianPDFReal (s / σ)
    have hnonpos : 2⁻¹ * (s / σ) *
        ((s / σ) * gaussianQ (s / σ) - gaussianPDFReal 0 1 (s / σ)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by positivity) (div_nonneg hs.1 hσ.le))
        (sub_nonpos.mpr htail.le)
    rw [halg, hc0_eq]
    exact add_le_of_nonpos_right hnonpos
  have hI3 : -∫ y in Set.Ioi (1 + δ), F3 y ≤
      Real.log (P + K) * gaussianQ ((1 + δ - s) / σ) := by
    have h1 : IntegrableOn (fun y ↦ c0 * f y) (Set.Ioi (1 + δ)) :=
      ((integrable_gaussianPDFReal s v).const_mul c0).integrableOn
    have h2 : IntegrableOn (fun y ↦ (2 * σ ^ 2)⁻¹ * ((y - (1 + δ)) ^ 2 * f y))
        (Set.Ioi (1 + δ)) :=
      ((integrable_sub_sq_mul_gaussianPDFReal (1 + δ) s σ hσ).const_mul
        (2 * σ ^ 2)⁻¹).integrableOn
    have heq : ∫ y in Set.Ioi (1 + δ), F3 y =
        c0 * (∫ y in Set.Ioi (1 + δ), f y) -
          (2 * σ ^ 2)⁻¹ * ∫ y in Set.Ioi (1 + δ), (y - (1 + δ)) ^ 2 * f y := by
      have hF3 : F3 = fun y ↦ c0 * f y - (2 * σ ^ 2)⁻¹ * ((y - (1 + δ)) ^ 2 * f y) :=
        funext fun y ↦ by dsimp only [F3]; ring
      rw [hF3, integral_sub h1 h2, integral_const_mul, integral_const_mul]
    dsimp only [f, v] at heq
    rw [heq, integral_Ioi_gaussianPDFReal (1 + δ) s σ hσ,
      integral_Ioi_sub_sq_mul_gaussianPDFReal (1 + δ) s σ hσ]
    have halg : -(c0 * gaussianQ ((1 + δ - s) / σ) - (2 * σ ^ 2)⁻¹ *
          ((σ ^ 2 + (1 + δ - s) ^ 2) * gaussianQ ((1 + δ - s) / σ) -
            σ * (1 + δ - s) * gaussianPDFReal 0 1 ((1 + δ - s) / σ))) =
        (-c0 + 2⁻¹) * gaussianQ ((1 + δ - s) / σ) +
          2⁻¹ * ((1 + δ - s) / σ) *
            (((1 + δ - s) / σ) * gaussianQ ((1 + δ - s) / σ) -
              gaussianPDFReal 0 1 ((1 + δ - s) / σ)) := by
      field_simp [hσ.ne']; ring
    have htail := mul_gaussianQ_lt_gaussianPDFReal ((1 + δ - s) / σ)
    have hnonpos : 2⁻¹ * ((1 + δ - s) / σ) *
        (((1 + δ - s) / σ) * gaussianQ ((1 + δ - s) / σ) -
          gaussianPDFReal 0 1 ((1 + δ - s) / σ)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg (by positivity)
          (div_nonneg (sub_nonneg.mpr (hs.2.trans (le_add_of_nonneg_right hδ.le))) hσ.le))
        (sub_nonpos.mpr htail.le)
    rw [halg, hc0_eq]
    exact add_le_of_nonpos_right hnonpos
  have hI2 := dualTail_middle_piece_bound hh hs hσ hδ hlam_pos
  have hsum_int : ∫ y, f y * Real.log (dualAuxPDF h lam σ δ y) =
      (∫ y in Set.Iio (0 : ℝ), F1 y) + (∫ y in Set.Icc (0 : ℝ) (1 + δ), F2 y) +
        ∫ y in Set.Ioi (1 + δ), F3 y :=
    (integral_gaussianPDFReal_mul_log_dualAuxPDF h lam hσ hδ s).2
  have hlog_comb : -Real.log K + Real.log (P + K) * gaussianQ (s / σ) +
      Real.log (P + K) * gaussianQ ((1 + δ - s) / σ) +
      Real.log (P + K) * (1 - gaussianQ (s / σ) - gaussianQ ((1 + δ - s) / σ)) =
      Real.log (1 + P / K) := by
    have hsum_q : Real.log (P + K) * gaussianQ (s / σ) +
        Real.log (P + K) * gaussianQ ((1 + δ - s) / σ) +
        Real.log (P + K) * (1 - gaussianQ (s / σ) - gaussianQ ((1 + δ - s) / σ)) =
        Real.log (P + K) := by ring
    have hdiv : (P + K) / K = 1 + P / K := by field_simp [hK0.ne']; ring
    calc -Real.log K + Real.log (P + K) * gaussianQ (s / σ) +
          Real.log (P + K) * gaussianQ ((1 + δ - s) / σ) +
          Real.log (P + K) * (1 - gaussianQ (s / σ) - gaussianQ ((1 + δ - s) / σ))
        = -Real.log K + (Real.log (P + K) * gaussianQ (s / σ) +
            Real.log (P + K) * gaussianQ ((1 + δ - s) / σ) +
            Real.log (P + K) * (1 - gaussianQ (s / σ) - gaussianQ ((1 + δ - s) / σ))) := by
          ring
      _ = Real.log (P + K) - Real.log K := by rw [hsum_q]; ring
      _ = Real.log (1 + P / K) := by rw [← Real.log_div (by positivity) hK0.ne', hdiv]
  dsimp only [c1, β, P] at hc1_eq
  rw [hc1_eq] at hI2
  have hI2' : -∫ y in Set.Icc (0 : ℝ) (1 + δ), F2 y ≤
      Real.log (P + K) * (1 - gaussianQ (s / σ) - gaussianQ ((1 + δ - s) / σ)) +
        lam ⟨0, hh.pos_dim⟩ * s + lam ⟨0, hh.pos_dim⟩ * dualTailShift σ δ s +
        ∑ i : Fin n, if 1 ≤ (i : ℕ) then
          lam i * max (s - partialGainSum h i) 0 +
            lam i * σ / Real.sqrt (2 * Real.pi) * (1 - Real.exp (-(1 + δ) ^ 2 / (2 * σ ^ 2)))
        else 0 := hI2
  have hI_sum : (-Real.log K) + (-∫ y in Set.Iio (0 : ℝ), F1 y) +
      (-∫ y in Set.Ioi (1 + δ), F3 y) + (-∫ y in Set.Icc (0 : ℝ) (1 + δ), F2 y) ≤
      Real.log (1 + P / K) +
        lam ⟨0, hh.pos_dim⟩ * s + lam ⟨0, hh.pos_dim⟩ * dualTailShift σ δ s +
        ∑ i : Fin n, if 1 ≤ (i : ℕ) then
          lam i * max (s - partialGainSum h i) 0 +
            lam i * σ / Real.sqrt (2 * Real.pi) * (1 - Real.exp (-(1 + δ) ^ 2 / (2 * σ ^ 2)))
        else 0 := by
    calc (-Real.log K) + (-∫ y in Set.Iio (0 : ℝ), F1 y) +
          (-∫ y in Set.Ioi (1 + δ), F3 y) + (-∫ y in Set.Icc (0 : ℝ) (1 + δ), F2 y)
        ≤ (-Real.log K) + Real.log (P + K) * gaussianQ (s / σ) +
            Real.log (P + K) * gaussianQ ((1 + δ - s) / σ) +
            (Real.log (P + K) * (1 - gaussianQ (s / σ) - gaussianQ ((1 + δ - s) / σ)) +
              lam ⟨0, hh.pos_dim⟩ * s + lam ⟨0, hh.pos_dim⟩ * dualTailShift σ δ s +
              ∑ i : Fin n, if 1 ≤ (i : ℕ) then
                lam i * max (s - partialGainSum h i) 0 +
                  lam i * σ / Real.sqrt (2 * Real.pi) *
                    (1 - Real.exp (-(1 + δ) ^ 2 / (2 * σ ^ 2)))
              else 0) :=
          add_le_add (add_le_add (add_le_add_right hI1 _) hI3) hI2'
      _ = (-Real.log K + Real.log (P + K) * gaussianQ (s / σ) +
              Real.log (P + K) * gaussianQ ((1 + δ - s) / σ) +
              Real.log (P + K) * (1 - gaussianQ (s / σ) - gaussianQ ((1 + δ - s) / σ))) +
            lam ⟨0, hh.pos_dim⟩ * s + lam ⟨0, hh.pos_dim⟩ * dualTailShift σ δ s +
            ∑ i : Fin n, if 1 ≤ (i : ℕ) then
              lam i * max (s - partialGainSum h i) 0 +
                lam i * σ / Real.sqrt (2 * Real.pi) *
                  (1 - Real.exp (-(1 + δ) ^ 2 / (2 * σ ^ 2)))
            else 0 := by ring
      _ = _ := by rw [hlog_comb]
  rw [(toReal_klDiv_gaussianReal_dualAuxMeasure h lam hσ hδ s).2]
  dsimp only [f, v] at hsum_int
  calc -Real.log (Real.sqrt (2 * Real.pi * Real.exp 1) * σ) -
        ∫ y, gaussianPDFReal s (σ ^ 2).toNNReal y * Real.log (dualAuxPDF h lam σ δ y)
      = (-Real.log K) + (-∫ y in Set.Iio (0 : ℝ), F1 y) +
          (-∫ y in Set.Ioi (1 + δ), F3 y) + (-∫ y in Set.Icc (0 : ℝ) (1 + δ), F2 y) := by
        rw [hsum_int]; dsimp only [K]; ring
    _ ≤ _ := hI_sum

private lemma fin_zero_add_sum_pos {n : ℕ} (hn : 0 < n) (f : Fin n → ℝ) :
    f ⟨0, hn⟩ + ∑ i : Fin n, (if 1 ≤ (i : ℕ) then f i else 0) = ∑ i : Fin n, f i := by
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ (⟨0, hn⟩ : Fin n))]
  congr 1
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext i
  simp [Fin.ext_iff]
  omega

private lemma toReal_klDiv_dualAuxMeasure_le_nonneg {n : ℕ} {h lam : Fin n → ℝ}
    (hh : IsGainVector h) (hlam : ∀ i, 0 ≤ lam i) {σ δ s : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) (hσ : 0 < σ) (hδ : 0 < δ) :
    (klDiv (gaussianReal s (σ ^ 2).toNNReal) (dualAuxMeasure h lam σ δ)).toReal ≤
      Real.log (1 + dualNormConst h lam δ / (Real.sqrt (2 * Real.pi * Real.exp 1) * σ)) +
        (∑ i : Fin n, lam i * σ / Real.sqrt (2 * Real.pi) *
          (1 - Real.exp (-(1 + δ) ^ 2 / (2 * σ ^ 2)))) +
        ∑ i : Fin n, lam i * max (s - partialGainSum h i) 0 := by
  have hbase := toReal_klDiv_dualAuxMeasure_le_tailShift hh (fun i _ ↦ hlam i) hs hσ hδ
  have hshift : dualTailShift σ δ s ≤ dualTailShift σ δ 0 :=
    antitoneOn_dualTailShift hσ hδ ⟨le_rfl, zero_le_one⟩ hs hs.1
  have h0_le : lam ⟨0, hh.pos_dim⟩ * dualTailShift σ δ s ≤
      lam ⟨0, hh.pos_dim⟩ * σ / Real.sqrt (2 * Real.pi) *
        (1 - Real.exp (-(1 + δ) ^ 2 / (2 * σ ^ 2))) := by
    calc lam ⟨0, hh.pos_dim⟩ * dualTailShift σ δ s
        ≤ lam ⟨0, hh.pos_dim⟩ * dualTailShift σ δ 0 :=
          mul_le_mul_of_nonneg_left hshift (hlam ⟨0, hh.pos_dim⟩)
      _ = _ := by rw [dualTailShift_zero]; ring
  have hsplit_sum : ∑ i : Fin n, (if 1 ≤ (i : ℕ) then
        lam i * max (s - partialGainSum h i) 0 +
          lam i * σ / Real.sqrt (2 * Real.pi) * (1 - Real.exp (-(1 + δ) ^ 2 / (2 * σ ^ 2)))
      else 0) =
      (∑ i : Fin n, if 1 ≤ (i : ℕ) then lam i * max (s - partialGainSum h i) 0 else 0) +
        ∑ i : Fin n, if 1 ≤ (i : ℕ) then
          lam i * σ / Real.sqrt (2 * Real.pi) * (1 - Real.exp (-(1 + δ) ^ 2 / (2 * σ ^ 2)))
        else 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp
  have hsum1 := fin_zero_add_sum_pos hh.pos_dim (fun i ↦ lam i * max (s - partialGainSum h i) 0)
  dsimp only at hsum1
  rw [partialGainSum_zero, sub_zero, max_eq_left hs.1] at hsum1
  have hsum2 := fin_zero_add_sum_pos hh.pos_dim
    (fun i ↦ lam i * σ / Real.sqrt (2 * Real.pi) * (1 - Real.exp (-(1 + δ) ^ 2 / (2 * σ ^ 2))))
  rw [hsplit_sum] at hbase
  calc (klDiv (gaussianReal s (σ ^ 2).toNNReal) (dualAuxMeasure h lam σ δ)).toReal
      ≤ Real.log (1 + dualNormConst h lam δ / (Real.sqrt (2 * Real.pi * Real.exp 1) * σ)) +
          lam ⟨0, hh.pos_dim⟩ * s + lam ⟨0, hh.pos_dim⟩ * dualTailShift σ δ s +
          ((∑ i : Fin n, if 1 ≤ (i : ℕ) then lam i * max (s - partialGainSum h i) 0 else 0) +
            ∑ i : Fin n, if 1 ≤ (i : ℕ) then
              lam i * σ / Real.sqrt (2 * Real.pi) * (1 - Real.exp (-(1 + δ) ^ 2 / (2 * σ ^ 2)))
            else 0) := hbase
    _ ≤ Real.log (1 + dualNormConst h lam δ / (Real.sqrt (2 * Real.pi * Real.exp 1) * σ)) +
          lam ⟨0, hh.pos_dim⟩ * s +
          lam ⟨0, hh.pos_dim⟩ * σ / Real.sqrt (2 * Real.pi) *
            (1 - Real.exp (-(1 + δ) ^ 2 / (2 * σ ^ 2))) +
          ((∑ i : Fin n, if 1 ≤ (i : ℕ) then lam i * max (s - partialGainSum h i) 0 else 0) +
            ∑ i : Fin n, if 1 ≤ (i : ℕ) then
              lam i * σ / Real.sqrt (2 * Real.pi) * (1 - Real.exp (-(1 + δ) ^ 2 / (2 * σ ^ 2)))
            else 0) := add_le_add_left (add_le_add_right h0_le _) _
    _ = Real.log (1 + dualNormConst h lam δ / (Real.sqrt (2 * Real.pi * Real.exp 1) * σ)) +
          (lam ⟨0, hh.pos_dim⟩ * σ / Real.sqrt (2 * Real.pi) *
            (1 - Real.exp (-(1 + δ) ^ 2 / (2 * σ ^ 2))) +
            ∑ i : Fin n, if 1 ≤ (i : ℕ) then
              lam i * σ / Real.sqrt (2 * Real.pi) * (1 - Real.exp (-(1 + δ) ^ 2 / (2 * σ ^ 2)))
            else 0) +
          (lam ⟨0, hh.pos_dim⟩ * s +
            ∑ i : Fin n, if 1 ≤ (i : ℕ) then lam i * max (s - partialGainSum h i) 0 else 0) := by
        ring
    _ = _ := by rw [hsum1, hsum2]

private lemma toReal_klDiv_dualAuxMeasure_le_nonpos {n : ℕ} {h lam : Fin n → ℝ}
    (hh : IsGainVector h) (hlam0 : lam ⟨0, hh.pos_dim⟩ ≤ 0)
    (hlam_pos : ∀ i : Fin n, 0 < (i : ℕ) → 0 ≤ lam i) {σ δ s : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) (hσ : 0 < σ) (hδ : 0 < δ) :
    (klDiv (gaussianReal s (σ ^ 2).toNNReal) (dualAuxMeasure h lam σ δ)).toReal ≤
      Real.log (1 + dualNormConst h lam δ / (Real.sqrt (2 * Real.pi * Real.exp 1) * σ)) +
        (∑ i : Fin n, if 1 ≤ (i : ℕ) then
          lam i * σ / Real.sqrt (2 * Real.pi) * (1 - Real.exp (-(1 + δ) ^ 2 / (2 * σ ^ 2)))
        else 0) +
        lam ⟨0, hh.pos_dim⟩ * σ * (gaussianPDFReal 0 1 (1 / σ) - gaussianPDFReal 0 1 (δ / σ)) -
        lam ⟨0, hh.pos_dim⟩ * (gaussianQ (1 / σ) + gaussianQ (δ / σ)) +
        ∑ i : Fin n, lam i * max (s - partialGainSum h i) 0 := by
  have hbase := toReal_klDiv_dualAuxMeasure_le_tailShift hh hlam_pos hs hσ hδ
  have hshift : dualTailShift σ δ 1 ≤ dualTailShift σ δ s :=
    antitoneOn_dualTailShift hσ hδ hs ⟨zero_le_one, le_rfl⟩ hs.2
  have h0_le : lam ⟨0, hh.pos_dim⟩ * dualTailShift σ δ s ≤
      lam ⟨0, hh.pos_dim⟩ * σ * (gaussianPDFReal 0 1 (1 / σ) - gaussianPDFReal 0 1 (δ / σ)) -
        lam ⟨0, hh.pos_dim⟩ * (gaussianQ (1 / σ) + gaussianQ (δ / σ)) := by
    calc lam ⟨0, hh.pos_dim⟩ * dualTailShift σ δ s
        ≤ lam ⟨0, hh.pos_dim⟩ * dualTailShift σ δ 1 :=
          mul_le_mul_of_nonpos_left hshift hlam0
      _ = _ := by rw [dualTailShift_one]; ring
  have hsplit_sum : ∑ i : Fin n, (if 1 ≤ (i : ℕ) then
        lam i * max (s - partialGainSum h i) 0 +
          lam i * σ / Real.sqrt (2 * Real.pi) * (1 - Real.exp (-(1 + δ) ^ 2 / (2 * σ ^ 2)))
      else 0) =
      (∑ i : Fin n, if 1 ≤ (i : ℕ) then lam i * max (s - partialGainSum h i) 0 else 0) +
        ∑ i : Fin n, if 1 ≤ (i : ℕ) then
          lam i * σ / Real.sqrt (2 * Real.pi) * (1 - Real.exp (-(1 + δ) ^ 2 / (2 * σ ^ 2)))
        else 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp
  have hsum1 := fin_zero_add_sum_pos hh.pos_dim (fun i ↦ lam i * max (s - partialGainSum h i) 0)
  dsimp only at hsum1
  rw [partialGainSum_zero, sub_zero, max_eq_left hs.1] at hsum1
  rw [hsplit_sum] at hbase
  calc (klDiv (gaussianReal s (σ ^ 2).toNNReal) (dualAuxMeasure h lam σ δ)).toReal
      ≤ Real.log (1 + dualNormConst h lam δ / (Real.sqrt (2 * Real.pi * Real.exp 1) * σ)) +
          lam ⟨0, hh.pos_dim⟩ * s + lam ⟨0, hh.pos_dim⟩ * dualTailShift σ δ s +
          ((∑ i : Fin n, if 1 ≤ (i : ℕ) then lam i * max (s - partialGainSum h i) 0 else 0) +
            ∑ i : Fin n, if 1 ≤ (i : ℕ) then
              lam i * σ / Real.sqrt (2 * Real.pi) * (1 - Real.exp (-(1 + δ) ^ 2 / (2 * σ ^ 2)))
            else 0) := hbase
    _ ≤ Real.log (1 + dualNormConst h lam δ / (Real.sqrt (2 * Real.pi * Real.exp 1) * σ)) +
          lam ⟨0, hh.pos_dim⟩ * s +
          (lam ⟨0, hh.pos_dim⟩ * σ *
              (gaussianPDFReal 0 1 (1 / σ) - gaussianPDFReal 0 1 (δ / σ)) -
            lam ⟨0, hh.pos_dim⟩ * (gaussianQ (1 / σ) + gaussianQ (δ / σ))) +
          ((∑ i : Fin n, if 1 ≤ (i : ℕ) then lam i * max (s - partialGainSum h i) 0 else 0) +
            ∑ i : Fin n, if 1 ≤ (i : ℕ) then
              lam i * σ / Real.sqrt (2 * Real.pi) * (1 - Real.exp (-(1 + δ) ^ 2 / (2 * σ ^ 2)))
            else 0) := add_le_add_left (add_le_add_right h0_le _) _
    _ = Real.log (1 + dualNormConst h lam δ / (Real.sqrt (2 * Real.pi * Real.exp 1) * σ)) +
          (∑ i : Fin n, if 1 ≤ (i : ℕ) then
            lam i * σ / Real.sqrt (2 * Real.pi) * (1 - Real.exp (-(1 + δ) ^ 2 / (2 * σ ^ 2)))
          else 0) +
          lam ⟨0, hh.pos_dim⟩ * σ *
            (gaussianPDFReal 0 1 (1 / σ) - gaussianPDFReal 0 1 (δ / σ)) -
          lam ⟨0, hh.pos_dim⟩ * (gaussianQ (1 / σ) + gaussianQ (δ / σ)) +
          (lam ⟨0, hh.pos_dim⟩ * s +
            ∑ i : Fin n, if 1 ≤ (i : ℕ) then lam i * max (s - partialGainSum h i) 0 else 0) := by
        ring
    _ = _ := by rw [hsum1]

/-! ### Duality Capacity Upper Bounds (`ubd:ecc`, `ubd:bcc`) -/

private lemma channelMutualInfo_siso_le_duality_aux {n : ℕ} {h lam : Fin n → ℝ}
    (hh : IsGainVector h) {ν : Measure ℝ} (hν : IsUnitSupportLaw ν)
    {σ δ C : ℝ} (hσ : 0 < σ) (hδ : 0 < δ)
    (hpt : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      (klDiv (gaussianReal s (σ ^ 2).toNNReal) (dualAuxMeasure h lam σ δ)).toReal ≤
        C + ∑ i : Fin n, lam i * max (s - partialGainSum h i) 0) :
    (channelMutualInfo ν (sisoAwgnKernel σ)).toReal ≤
      C + ∑ i : Fin n, lam i * stopLossIntegral ν (partialGainSum h i) := by
  have : IsProbabilityMeasure ν := hν.isProbabilityMeasure
  have : IsProbabilityMeasure (dualAuxMeasure h lam σ δ) :=
    isProbabilityMeasure_dualAuxMeasure h lam hσ hδ
  let g : ℝ → ℝ := fun s ↦ C + ∑ i : Fin n, lam i * max (s - partialGainSum h i) 0
  have hint_pos : ∀ a : ℝ, Integrable (fun s : ℝ ↦ max (s - a) 0) ν := fun a ↦
    Integrable.of_bound
      ((continuous_id.sub continuous_const).max continuous_const).aestronglyMeasurable
      (1 + |a|) (by
        filter_upwards [hν.ae_mem_Icc] with s hs
        rw [Real.norm_of_nonneg (le_max_right _ _)]
        exact max_le (by linarith only [hs.2, neg_abs_le a]) (by positivity))
  have hg_int : Integrable g ν :=
    (integrable_const C).add (integrable_finsetSum _ fun i _ ↦ (hint_pos _).const_mul (lam i))
  have hg_nn : ∀ᵐ s ∂ν, 0 ≤ g s := by
    filter_upwards [hν.ae_mem_Icc] with s hs
    exact ENNReal.toReal_nonneg.trans (hpt s hs)
  have hle_kl := channelMutualInfo_le_lintegral_klDiv ν (sisoAwgnKernel σ)
    (dualAuxMeasure h lam σ δ)
  have hmono : ∫⁻ s, klDiv (sisoAwgnKernel σ s) (dualAuxMeasure h lam σ δ) ∂ν ≤
      ∫⁻ s, ENNReal.ofReal (g s) ∂ν := by
    refine lintegral_mono_ae ?_
    filter_upwards [hν.ae_mem_Icc] with s hs
    rw [sisoAwgnKernel_apply,
      ← ENNReal.ofReal_toReal (toReal_klDiv_gaussianReal_dualAuxMeasure h lam hσ hδ s).1]
    exact ENNReal.ofReal_le_ofReal (hpt s hs)
  have hofReal : ∫⁻ s, ENNReal.ofReal (g s) ∂ν = ENNReal.ofReal (∫ s, g s ∂ν) :=
    (ofReal_integral_eq_lintegral_ofReal hg_int hg_nn).symm
  have hg_integral : ∫ s, g s ∂ν =
      C + ∑ i : Fin n, lam i * stopLossIntegral ν (partialGainSum h i) := by
    dsimp only [g]
    rw [integral_add (integrable_const C)
        (integrable_finsetSum _ fun i _ ↦ (hint_pos _).const_mul (lam i)),
      integral_const, probReal_univ, smul_eq_mul, one_mul,
      integral_finsetSum _ fun i _ ↦ (hint_pos _).const_mul (lam i)]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_const_mul, stopLossIntegral_eq_integral_posPart hν (partialGainSum_le_one hh i)]
  have hres := ENNReal.toReal_le_of_le_ofReal (integral_nonneg_of_ae hg_nn)
    ((hle_kl.trans hmono).trans_eq hofReal)
  exact hres.trans_eq hg_integral

/-- Duality capacity upper bound for the EC-OIC with nonnegative multipliers
(`ubd:ecc`, `eq1:ubd_ecmc`, `revised_version_black.tex:1009-1015`): for `λ_0, ..., λ_{n-1} ≥ 0` and
`δ > 0`, `C_E(h, α, σ) ≤ log (1 + P / (√(2πe) σ)) + ∑ i, λ_i (1 - H_{[i]}) ᾱ_i +
∑ i, (λ_i σ / √(2π)) (1 - exp (-(1 + δ)² / (2 σ²)))`. -/
theorem ecCapacity_le_duality_nonneg {n : ℕ} {h α : Fin n → ℝ} (hh : IsGainVector h)
    (hα : IsOrderedIntensity α) {lam : Fin n → ℝ} (hlam : ∀ i, 0 ≤ lam i)
    {σ δ : ℝ} (hσ : 0 < σ) (hδ : 0 < δ) :
    ecCapacity h α σ ≤
      Real.log (1 + dualNormConst h lam δ / (Real.sqrt (2 * Real.pi * Real.exp 1) * σ)) +
        ∑ i : Fin n, lam i * ((1 - partialGainSum h i) * residualMean h α i) +
        ∑ i : Fin n, lam i * σ / Real.sqrt (2 * Real.pi) *
          (1 - Real.exp (-(1 + δ) ^ 2 / (2 * σ ^ 2))) := by
  rw [corollary_ecc hh hα σ]
  have hmc_unit := isUnitSupportLaw_maxConvexMeasure hh hα
  have hmc_mean := integral_id_maxConvexMeasure hh hα
  have hmc_slt := ((thm_main hh hα hmc_unit hmc_mean).out 4 2).mp (prop_mcd hh hα)
  refine csSup_le ⟨_, ⟨maxConvexMeasure h α, ⟨hmc_unit, hmc_mean, hmc_slt⟩, rfl⟩⟩ ?_
  rintro _ ⟨ν, ⟨hν, hmean, hslt⟩, rfl⟩
  have hduality := channelMutualInfo_siso_le_duality_aux hh hν hσ hδ
    (fun s hs ↦ toReal_klDiv_dualAuxMeasure_le_nonneg hh hlam hs hσ hδ)
  have hsum_le : ∑ i : Fin n, lam i * stopLossIntegral ν (partialGainSum h i) ≤
      ∑ i : Fin n, lam i * ((1 - partialGainSum h i) * residualMean h α i) := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rcases Nat.eq_zero_or_pos (i : ℕ) with hi0 | hi_pos
    · rw [hi0, partialGainSum_zero, stopLossIntegral_zero hν, hmean, sub_zero, one_mul,
        residualMean_zero hh α]
    · exact mul_le_mul_of_nonneg_left (hslt i.1 hi_pos i.isLt) (hlam i)
  calc (channelMutualInfo ν (sisoAwgnKernel σ)).toReal
      ≤ _ := hduality
    _ ≤ _ := add_le_add_right hsum_le _
    _ = _ := by ring

/-- Duality capacity upper bound for the EC-OIC when `λ₀ ≤ 0` and `λ₁, ..., λ_{n-1} ≥ 0`
(`ubd:ecc`, `eq2:ubd_ecmc`, `revised_version_black.tex:1017-1026`). -/
theorem ecCapacity_le_duality_nonpos {n : ℕ} {h α : Fin n → ℝ} (hh : IsGainVector h)
    (hα : IsOrderedIntensity α) {lam : Fin n → ℝ} (hlam0 : lam ⟨0, hh.pos_dim⟩ ≤ 0)
    (hlam_pos : ∀ i : Fin n, 0 < (i : ℕ) → 0 ≤ lam i) {σ δ : ℝ} (hσ : 0 < σ) (hδ : 0 < δ) :
    ecCapacity h α σ ≤
      Real.log (1 + dualNormConst h lam δ / (Real.sqrt (2 * Real.pi * Real.exp 1) * σ)) +
        ∑ i : Fin n, lam i * ((1 - partialGainSum h i) * residualMean h α i) +
        (∑ i : Fin n, if 1 ≤ (i : ℕ) then
          lam i * σ / Real.sqrt (2 * Real.pi) * (1 - Real.exp (-(1 + δ) ^ 2 / (2 * σ ^ 2)))
        else 0) +
        lam ⟨0, hh.pos_dim⟩ * σ * (gaussianPDFReal 0 1 (1 / σ) - gaussianPDFReal 0 1 (δ / σ)) -
        lam ⟨0, hh.pos_dim⟩ * (gaussianQ (1 / σ) + gaussianQ (δ / σ)) := by
  rw [corollary_ecc hh hα σ]
  have hmc_unit := isUnitSupportLaw_maxConvexMeasure hh hα
  have hmc_mean := integral_id_maxConvexMeasure hh hα
  have hmc_slt := ((thm_main hh hα hmc_unit hmc_mean).out 4 2).mp (prop_mcd hh hα)
  refine csSup_le ⟨_, ⟨maxConvexMeasure h α, ⟨hmc_unit, hmc_mean, hmc_slt⟩, rfl⟩⟩ ?_
  rintro _ ⟨ν, ⟨hν, hmean, hslt⟩, rfl⟩
  have hduality := channelMutualInfo_siso_le_duality_aux hh hν hσ hδ
    (fun s hs ↦ toReal_klDiv_dualAuxMeasure_le_nonpos hh hlam0 hlam_pos hs hσ hδ)
  have hsum_le : ∑ i : Fin n, lam i * stopLossIntegral ν (partialGainSum h i) ≤
      ∑ i : Fin n, lam i * ((1 - partialGainSum h i) * residualMean h α i) := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rcases Nat.eq_zero_or_pos (i : ℕ) with hi0 | hi_pos
    · rw [hi0, partialGainSum_zero, stopLossIntegral_zero hν, hmean, sub_zero, one_mul,
        residualMean_zero hh α]
    · exact mul_le_mul_of_nonneg_left (hslt i.1 hi_pos i.isLt) (hlam_pos i hi_pos)
  calc (channelMutualInfo ν (sisoAwgnKernel σ)).toReal
      ≤ _ := hduality
    _ ≤ _ := add_le_add_right hsum_le _
    _ = _ := by ring

/-- Duality capacity upper bound for the BC-OIC (`ubd:bcc`, `BCMC:duality`,
`revised_version_black.tex:1046-1054`): for `λ_0, ..., λ_{n-1} ≥ 0` and `δ > 0`,
`C_B(h, α, σ) ≤ log (1 + P / (√(2πe) σ)) + ∑ i, λ_i (1 - H_{[i]}) ᾱ_i +
∑ i, (λ_i σ / √(2π)) (1 - exp (-(1 + δ)² / (2 σ²)))`. -/
theorem bcCapacity_le_duality {n : ℕ} {h α : Fin n → ℝ} (hh : IsGainVector h)
    (hα : IsOrderedIntensity α) {lam : Fin n → ℝ} (hlam : ∀ i, 0 ≤ lam i)
    {σ δ : ℝ} (hσ : 0 < σ) (hδ : 0 < δ) :
    bcCapacity h α σ ≤
      Real.log (1 + dualNormConst h lam δ / (Real.sqrt (2 * Real.pi * Real.exp 1) * σ)) +
        ∑ i : Fin n, lam i * ((1 - partialGainSum h i) * residualMean h α i) +
        ∑ i : Fin n, lam i * σ / Real.sqrt (2 * Real.pi) *
          (1 - Real.exp (-(1 + δ) ^ 2 / (2 * σ ^ 2))) := by
  rw [corollary_bcmc hh hα σ]
  have hmc_unit := isUnitSupportLaw_maxConvexMeasure hh hα
  have hmc_mean := integral_id_maxConvexMeasure hh hα
  have hmc_slt_pos := ((thm_main hh hα hmc_unit hmc_mean).out 4 2).mp (prop_mcd hh hα)
  have hmc_slt : ∀ k : ℕ, k < n → stopLossIntegral (maxConvexMeasure h α) (partialGainSum h k) ≤
      (1 - partialGainSum h k) * residualMean h α k := fun k hk ↦ by
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · rw [partialGainSum_zero, stopLossIntegral_zero hmc_unit, hmc_mean, sub_zero, one_mul,
        residualMean_zero hh α]
    · exact hmc_slt_pos k hk0 hk
  refine csSup_le ⟨_, ⟨maxConvexMeasure h α, ⟨hmc_unit, hmc_slt⟩, rfl⟩⟩ ?_
  rintro _ ⟨ν, ⟨hν, hslt⟩, rfl⟩
  have hduality := channelMutualInfo_siso_le_duality_aux hh hν hσ hδ
    (fun s hs ↦ toReal_klDiv_dualAuxMeasure_le_nonneg hh hlam hs hσ hδ)
  have hsum_le : ∑ i : Fin n, lam i * stopLossIntegral ν (partialGainSum h i) ≤
      ∑ i : Fin n, lam i * ((1 - partialGainSum h i) * residualMean h α i) :=
    Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hslt i.1 i.isLt) (hlam i)
  calc (channelMutualInfo ν (sisoAwgnKernel σ)).toReal
      ≤ _ := hduality
    _ ≤ _ := add_le_add_right hsum_le _
    _ = _ := by ring

end Papers.arxiv_2111_11637

end
