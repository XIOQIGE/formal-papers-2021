module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gennaro Auricchio, "On the Pythagorean
   Structure of the Optimal Transport for Separable Cost Functions", arXiv:2105.07278,
   https://arxiv.org/abs/2105.07278, DOI: https://doi.org/10.4171/rlm/1026. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.OptimalTransport.ConvexMonotonePlan
public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Papers.arxiv_2105_07278.ConditionalIndependence
public import Papers.arxiv_2105_07278.PivotDecomposition

import Mathlib.Analysis.Convex.Continuous

/-!
# Cardinal Flows in Euclidean Space and the Planar Line Reduction

This module formalizes Section 3.3.2 (*Cardinal Flow in the Euclidean Space*, `corpe.tex`, lines
605–699) of Gennaro Auricchio, *On the Pythagorean Structure of the Optimal Transport for Separable
Cost Functions* (`arXiv:2105.07278`), together with the affine-line rigid-motion repair and
counterexamples documented in `README.md#formalization-notes`.

## Main definitions

* `Papers.arxiv_2105_07278.axisOptimalFlow₁` and `Papers.arxiv_2105_07278.axisOptimalFlow₂`:
  explicit co-monotone quantile cardinal flow `(f^(1), f^(2))` when `μ` is concentrated on
  `{x₂ = 0}`.
* `Papers.arxiv_2105_07278.knotheRosenblattPlan`: the Knothe–Rosenblatt optimal transport plan
  obtained by conditionally independent gluing of `(axisOptimalFlow₁ μ ν, axisOptimalFlow₂ ν)`.
* `Papers.arxiv_2105_07278.planeIsometryEquiv`: measurable equivalence on `ℝ × ℝ` induced by an
  isometry equivalence `O : WithLp 2 (ℝ × ℝ) ≃ᵢ WithLp 2 (ℝ × ℝ)`.

## Main statements

* `Papers.arxiv_2105_07278.transportCost_eq_quantile_of_isPivotMeasure`,
  `Papers.arxiv_2105_07278.integral_transportCost_eq_quantile_of_isPivotMeasure`,
  `Papers.arxiv_2105_07278.wassersteinEDist_one_real_prod_eq_cdf_of_isPivotMeasure`, and
  `Papers.arxiv_2105_07278.integral_transportCost_one_eq_cdf_of_isPivotMeasure`: quantile and
  `L¹` CDF decompositions on `ℝ × ℝ` (`Theorem thm:euclideanopt`).
* `Papers.arxiv_2105_07278.isOptimalCardinalFlow_axisOptimalFlow`,
  `Papers.arxiv_2105_07278.isOptimalCardinalFlow_of_snd_eq_dirac`,
  `Papers.arxiv_2105_07278.transportCost_eq_of_snd_eq_dirac_zero`,
  `Papers.arxiv_2105_07278.integral_transportCost_eq_of_snd_eq_dirac_zero`,
  `Papers.arxiv_2105_07278.unique_axisOptimalCardinalFlow_of_strictConvex`, and
  `Papers.arxiv_2105_07278.knotheRosenblattPlan_isOptimalCoupling`: explicit optimal cardinal
  flow, cost evaluation, uniqueness under strict convexity, and Knothe–Rosenblatt optimal plan
  on `{x₂ = 0}` (`Theorem thm:last`).
* `Papers.arxiv_2105_07278.no_linearMap_image_axis_eq_shiftedLine`,
  `Papers.arxiv_2105_07278.no_isometry_image_axis_eq_univ`,
  `Papers.arxiv_2105_07278.exists_isometryEquiv_image_axis_eq_line`, and
  `Papers.arxiv_2105_07278.isOptimalCoupling_map_isometryEquiv_of_supported_on_line`: affine-line
  rigid-motion reduction and counterexamples for the squared Euclidean cost on `ℝ × ℝ`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

namespace Papers.arxiv_2105_07278

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

/-! ### Section 3.3.2: Quantile and `L¹` CDF Decompositions (`Theorem thm:euclideanopt`) -/

section EuclideanPlanarTransport

private lemma continuousWithinAt_Ici_zero_of_convex {h : ℝ → ℝ}
    (hh_conv : ConvexOn ℝ (Set.Ici (0 : ℝ)) h) (hh0 : h 0 = 0)
    (hh_nonneg : ∀ t ≥ 0, 0 ≤ h t) :
    ContinuousWithinAt h (Set.Ici (0 : ℝ)) 0 := by
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  set M : ℝ := max (h 1) 1
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨min 1 (ε / (2 * M)), lt_min zero_lt_one (div_pos hε (by positivity)), ?_⟩
  intro s hs hdist
  have hs0 : 0 ≤ s := hs
  rw [Real.dist_eq, hh0, sub_zero, abs_of_nonneg (hh_nonneg s hs0)]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hs0] at hdist
  have hs1 : s ≤ 1 := (lt_of_lt_of_le hdist (min_le_left _ _)).le
  have hsε : s < ε / (2 * M) := lt_of_lt_of_le hdist (min_le_right _ _)
  have hcomb : (1 - s) • (0 : ℝ) + s • (1 : ℝ) = s := by simp
  have hsec := hh_conv.2 (le_rfl : (0 : ℝ) ∈ Set.Ici 0) (zero_le_one : (1 : ℝ) ∈ Set.Ici 0)
    (sub_nonneg.mpr hs1) hs0 (sub_add_cancel 1 s)
  rw [hcomb, hh0, smul_eq_mul, smul_eq_mul, mul_zero, zero_add] at hsec
  calc h s ≤ s * h 1 := hsec
    _ ≤ s * M := mul_le_mul_of_nonneg_left (le_max_left _ _) hs0
    _ < (ε / (2 * M)) * M := mul_lt_mul_of_pos_right hsε hM
    _ = ε / 2 := by field_simp
    _ < ε := half_lt_self hε

private lemma continuous_convex_abs_sub {h : ℝ → ℝ}
    (hh_conv : ConvexOn ℝ (Set.Ici (0 : ℝ)) h) (hh0 : h 0 = 0)
    (hh_nonneg : ∀ t ≥ 0, 0 ≤ h t) :
    Continuous fun p : ℝ × ℝ ↦ h |p.1 - p.2| := by
  have hcont_Ioi : ContinuousOn h (Set.Ioi (0 : ℝ)) := by
    simpa [interior_Ici] using hh_conv.continuousOn_interior
  have hcont_Ici : ContinuousOn h (Set.Ici (0 : ℝ)) := by
    intro x hx
    rcases eq_or_lt_of_le hx with rfl | hxpos
    · exact continuousWithinAt_Ici_zero_of_convex hh_conv hh0 hh_nonneg
    · exact ((hcont_Ioi x hxpos).continuousAt (isOpen_Ioi.mem_nhds hxpos)).continuousWithinAt
  exact hcont_Ici.comp_continuous (continuous_abs.comp (continuous_fst.sub continuous_snd))
    fun _ ↦ abs_nonneg _

/-- **Theorem `thm:euclideanopt` (part 1, `corpe.tex`, lines 613–620)**: on `ℝ × ℝ`, for a convex
radial cost `c_i(x, y) = h(|x_i - y_i|)` and any pivot measure `ζ`, the minimal transport cost
decomposes as an iterated quantile integral along `μ.snd` and `ν.fst`. -/
theorem transportCost_eq_quantile_of_isPivotMeasure
    (μ ν : Measure (ℝ × ℝ)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {h : ℝ → ℝ} (hh_conv : ConvexOn ℝ (Set.Ici (0 : ℝ)) h) (hh0 : h 0 = 0)
    (hh_nonneg : ∀ t ≥ 0, 0 ≤ h t)
    {ζ : Measure (ℝ × ℝ)} [IsProbabilityMeasure ζ]
    (hζ : IsPivotMeasure (fun p : ℝ × ℝ ↦ ENNReal.ofReal (h |p.1 - p.2|))
      (fun q : ℝ × ℝ ↦ ENNReal.ofReal (h |q.1 - q.2|)) ζ μ ν) :
    TauCeti.transportCost (separableCostOfReal (fun p : ℝ × ℝ ↦ h |p.1 - p.2|)
        (fun q : ℝ × ℝ ↦ h |q.1 - q.2|)) μ ν =
      (∫⁻ x₂, (∫⁻ s in Set.Ioo (0 : ℝ) 1,
        ENNReal.ofReal (h |(condLawSnd μ x₂).quantile s - (condLawSnd ζ x₂).quantile s|)) ∂μ.snd) +
      (∫⁻ y₁, (∫⁻ t in Set.Ioo (0 : ℝ) 1,
        ENNReal.ofReal
          (h |(condLawFst ζ y₁).quantile t - (condLawFst ν y₁).quantile t|)) ∂ν.fst) := by
  have hc₁_lsc : LowerSemicontinuous (fun p : ℝ × ℝ ↦ ENNReal.ofReal (h |p.1 - p.2|)) :=
    (ENNReal.continuous_ofReal.comp
      (continuous_convex_abs_sub hh_conv hh0 hh_nonneg)).lowerSemicontinuous
  rw [transportCost_eq_pivotingFunctional_of_isPivotMeasure
      (isSeparableCost_separableCostOfReal _ _) hc₁_lsc hc₁_lsc hζ, pivotingFunctional_apply]
  congr 1
  · refine lintegral_congr_ae (Filter.Eventually.of_forall fun x₂ ↦ ?_)
    exact MeasureTheory.Measure.transportCost_convex_abs_eq_lintegral_quantile
      (condLawSnd μ x₂) (condLawSnd ζ x₂) hh_conv hh0 hh_nonneg
  · refine lintegral_congr_ae (Filter.Eventually.of_forall fun y₁ ↦ ?_)
    exact MeasureTheory.Measure.transportCost_convex_abs_eq_lintegral_quantile
      (condLawFst ζ y₁) (condLawFst ν y₁) hh_conv hh0 hh_nonneg

/-- Finite Bochner-integral version of `transportCost_eq_quantile_of_isPivotMeasure`. -/
theorem integral_transportCost_eq_quantile_of_isPivotMeasure
    (μ ν : Measure (ℝ × ℝ)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {h : ℝ → ℝ} (hh_conv : ConvexOn ℝ (Set.Ici (0 : ℝ)) h) (hh0 : h 0 = 0)
    (hh_nonneg : ∀ t ≥ 0, 0 ≤ h t)
    {ζ : Measure (ℝ × ℝ)} [IsProbabilityMeasure ζ]
    (hζ : IsPivotMeasure (fun p : ℝ × ℝ ↦ ENNReal.ofReal (h |p.1 - p.2|))
      (fun q : ℝ × ℝ ↦ ENNReal.ofReal (h |q.1 - q.2|)) ζ μ ν)
    (hfin : TauCeti.transportCost (separableCostOfReal (fun p : ℝ × ℝ ↦ h |p.1 - p.2|)
      (fun q : ℝ × ℝ ↦ h |q.1 - q.2|)) μ ν ≠ ⊤) :
    (TauCeti.transportCost (separableCostOfReal (fun p : ℝ × ℝ ↦ h |p.1 - p.2|)
        (fun q : ℝ × ℝ ↦ h |q.1 - q.2|)) μ ν).toReal =
      (∫ x₂, (∫⁻ s in Set.Ioo (0 : ℝ) 1,
        ENNReal.ofReal
          (h |(condLawSnd μ x₂).quantile s - (condLawSnd ζ x₂).quantile s|)).toReal ∂μ.snd) +
      (∫ y₁, (∫⁻ t in Set.Ioo (0 : ℝ) 1,
        ENNReal.ofReal
          (h |(condLawFst ζ y₁).quantile t - (condLawFst ν y₁).quantile t|)).toReal ∂ν.fst) := by
  let f₁ : ℝ × ℝ → ℝ := fun p ↦ h |p.1 - p.2|
  let f : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun z ↦ f₁ (z.1.1, z.2.1) + f₁ (z.1.2, z.2.2)
  have hf_eq : (fun z ↦ ENNReal.ofReal (f z)) = separableCostOfReal f₁ f₁ := by
    ext z
    rw [separableCostOfReal_def]
    exact ENNReal.ofReal_add (hh_nonneg _ (abs_nonneg _)) (hh_nonneg _ (abs_nonneg _))
  have hf_sep : IsSeparableRealCost f f₁ f₁ := isSeparableRealCost_iff.mpr fun _ _ _ _ ↦ rfl
  have hreal := integral_transportCost_eq_of_isPivotMeasure hf_sep
    (continuous_convex_abs_sub hh_conv hh0 hh_nonneg)
    (continuous_convex_abs_sub hh_conv hh0 hh_nonneg)
    (fun _ ↦ hh_nonneg _ (abs_nonneg _)) (fun _ ↦ hh_nonneg _ (abs_nonneg _))
    hζ (by rwa [hf_eq])
  rw [hf_eq] at hreal
  rw [hreal]
  congr 1
  · refine integral_congr_ae (Filter.Eventually.of_forall fun x₂ ↦ ?_)
    dsimp only [f₁]
    rw [MeasureTheory.Measure.transportCost_convex_abs_eq_lintegral_quantile
      (condLawSnd μ x₂) (condLawSnd ζ x₂) hh_conv hh0 hh_nonneg]
  · refine integral_congr_ae (Filter.Eventually.of_forall fun y₁ ↦ ?_)
    dsimp only [f₁]
    rw [MeasureTheory.Measure.transportCost_convex_abs_eq_lintegral_quantile
      (condLawFst ζ y₁) (condLawFst ν y₁) hh_conv hh0 hh_nonneg]

/-- **Theorem `thm:euclideanopt` (part 2, `corpe.tex`, lines 620–624)**: for `h(t) = t` (`p = 1`)
on `ℝ × ℝ`, the `1`-Wasserstein cost decomposes as the `L¹` distance between conditional
cumulative distribution functions along any pivot measure `ζ`. -/
theorem wassersteinEDist_one_real_prod_eq_cdf_of_isPivotMeasure
    (μ ν : Measure (ℝ × ℝ)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {ζ : Measure (ℝ × ℝ)} [IsProbabilityMeasure ζ]
    (hζ : IsPivotMeasure (fun p : ℝ × ℝ ↦ edist p.1 p.2)
      (fun q : ℝ × ℝ ↦ edist q.1 q.2) ζ μ ν) :
    TauCeti.transportCost
        (fun z : (ℝ × ℝ) × (ℝ × ℝ) ↦ edist z.1.1 z.2.1 + edist z.1.2 z.2.2) μ ν =
      (∫⁻ x₂, (∫⁻ s : ℝ, edist (ProbabilityTheory.cdf (condLawSnd μ x₂) s)
        (ProbabilityTheory.cdf (condLawSnd ζ x₂) s)) ∂μ.snd) +
      (∫⁻ y₁, (∫⁻ t : ℝ, edist (ProbabilityTheory.cdf (condLawFst ζ y₁) t)
        (ProbabilityTheory.cdf (condLawFst ν y₁) t)) ∂ν.fst) := by
  rw [transportCost_eq_pivotingFunctional_of_isPivotMeasure
        (isSeparableCost_iff.mpr fun _ _ _ _ ↦ rfl)
        continuous_edist.lowerSemicontinuous continuous_edist.lowerSemicontinuous hζ,
      pivotingFunctional_apply]
  congr 1
  · refine lintegral_congr_ae (Filter.Eventually.of_forall fun x₂ ↦ ?_)
    dsimp only
    rw [← TauCeti.wassersteinEDist_one_eq_transportCost measurable_edist,
      MeasureTheory.Measure.wassersteinEDist_one_eq_lintegral_edist_cdf]
  · refine lintegral_congr_ae (Filter.Eventually.of_forall fun y₁ ↦ ?_)
    dsimp only
    rw [← TauCeti.wassersteinEDist_one_eq_transportCost measurable_edist,
      MeasureTheory.Measure.wassersteinEDist_one_eq_lintegral_edist_cdf]

private lemma measurable_transportCost_one_kernel (κ₁ κ₂ : Kernel ℝ ℝ)
    [IsMarkovKernel κ₁] [IsMarkovKernel κ₂] :
    Measurable fun ω : ℝ ↦
      TauCeti.transportCost (fun p : ℝ × ℝ ↦ edist p.1 p.2) (κ₁ ω) (κ₂ ω) := by
  have heq : (fun ω : ℝ ↦
      TauCeti.transportCost (fun p : ℝ × ℝ ↦ edist p.1 p.2) (κ₁ ω) (κ₂ ω)) =
      fun ω : ℝ ↦ ∫⁻ z, edist z.1 z.2 ∂(MeasureTheory.Measure.quantileCouplingKernel κ₁ κ₂ ω) := by
    ext ω
    rw [MeasureTheory.Measure.quantileCouplingKernel_apply,
      ← TauCeti.wassersteinEDist_one_eq_transportCost measurable_edist,
      TauCeti.wassersteinEDist_eq_eLpNorm_quantile_sub le_rfl,
      ← TauCeti.eLpNorm_edist_quantileCoupling 1,
      eLpNorm_one_eq_lintegral_eNorm measurable_edist.aestronglyMeasurable]
    simp only [eNorm_eq_self]
  rw [heq]
  have h1 : Measurable (Function.uncurry fun _ : ℝ ↦ fun z : ℝ × ℝ ↦ edist z.1 z.2) :=
    measurable_edist.comp measurable_snd
  exact h1.lintegral_kernel_prod_right

/-- Finite Bochner-integral version of `wassersteinEDist_one_real_prod_eq_cdf_of_isPivotMeasure`. -/
theorem integral_transportCost_one_eq_cdf_of_isPivotMeasure
    (μ ν : Measure (ℝ × ℝ)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {ζ : Measure (ℝ × ℝ)} [IsProbabilityMeasure ζ]
    (hζ : IsPivotMeasure (fun p : ℝ × ℝ ↦ edist p.1 p.2)
      (fun q : ℝ × ℝ ↦ edist q.1 q.2) ζ μ ν)
    (hfin : TauCeti.transportCost
      (fun z : (ℝ × ℝ) × (ℝ × ℝ) ↦ edist z.1.1 z.2.1 + edist z.1.2 z.2.2) μ ν ≠ ⊤) :
    (TauCeti.transportCost
        (fun z : (ℝ × ℝ) × (ℝ × ℝ) ↦ edist z.1.1 z.2.1 + edist z.1.2 z.2.2) μ ν).toReal =
      (∫ x₂, (∫ s : ℝ,
        |ProbabilityTheory.cdf (condLawSnd μ x₂) s -
          ProbabilityTheory.cdf (condLawSnd ζ x₂) s|) ∂μ.snd) +
      (∫ y₁, (∫ t : ℝ,
        |ProbabilityTheory.cdf (condLawFst ζ y₁) t -
          ProbabilityTheory.cdf (condLawFst ν y₁) t|) ∂ν.fst) := by
  let d : (ℝ × ℝ) × (ℝ × ℝ) → ℝ≥0∞ := fun z ↦ edist z.1.1 z.2.1 + edist z.1.2 z.2.2
  have hdecomp := transportCost_eq_pivotingFunctional_of_isPivotMeasure
    (c := d) (isSeparableCost_iff.mpr fun _ _ _ _ ↦ rfl)
    continuous_edist.lowerSemicontinuous continuous_edist.lowerSemicontinuous hζ
  rw [pivotingFunctional_apply] at hdecomp
  set I₁ : ℝ≥0∞ :=
    ∫⁻ x₂, TauCeti.transportCost (fun p : ℝ × ℝ ↦ edist p.1 p.2)
      (condLawSnd μ x₂) (condLawSnd ζ x₂) ∂μ.snd
  set I₂ : ℝ≥0∞ :=
    ∫⁻ y₁, TauCeti.transportCost (fun q : ℝ × ℝ ↦ edist q.1 q.2)
      (condLawFst ζ y₁) (condLawFst ν y₁) ∂ν.fst
  have hsum : I₁ + I₂ ≠ ⊤ := by rwa [← hdecomp]
  have hI₁_top : I₁ ≠ ⊤ := (ENNReal.add_ne_top.mp hsum).1
  have hI₂_top : I₂ ≠ ⊤ := (ENNReal.add_ne_top.mp hsum).2
  have hf₁_meas := measurable_transportCost_one_kernel (condLawSnd μ) (condLawSnd ζ)
  have hf₂_meas := measurable_transportCost_one_kernel (condLawFst ζ) (condLawFst ν)
  have hint₁ :
      (∫ x₂, (TauCeti.transportCost (fun p : ℝ × ℝ ↦ edist p.1 p.2)
        (condLawSnd μ x₂) (condLawSnd ζ x₂)).toReal ∂μ.snd) = I₁.toReal :=
    integral_toReal hf₁_meas.aemeasurable (ae_lt_top hf₁_meas hI₁_top)
  have hint₂ :
      (∫ y₁, (TauCeti.transportCost (fun q : ℝ × ℝ ↦ edist q.1 q.2)
        (condLawFst ζ y₁) (condLawFst ν y₁)).toReal ∂ν.fst) = I₂.toReal :=
    integral_toReal hf₂_meas.aemeasurable (ae_lt_top hf₂_meas hI₂_top)
  have hae_cdf : ∀ (α β : Measure ℝ) [IsProbabilityMeasure α] [IsProbabilityMeasure β],
      TauCeti.transportCost (fun p : ℝ × ℝ ↦ edist p.1 p.2) α β ≠ ⊤ →
      (TauCeti.transportCost (fun p : ℝ × ℝ ↦ edist p.1 p.2) α β).toReal =
        ∫ s : ℝ, |ProbabilityTheory.cdf α s - ProbabilityTheory.cdf β s| := by
    intro α β _ _ hfin_ab
    rw [← TauCeti.wassersteinEDist_one_eq_transportCost measurable_edist] at hfin_ab ⊢
    rw [MeasureTheory.Measure.wassersteinEDist_one_eq_ofReal_integral_abs_cdf _ _ hfin_ab,
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ abs_nonneg _)]
  change (TauCeti.transportCost d μ ν).toReal = _
  rw [hdecomp, ENNReal.toReal_add hI₁_top hI₂_top, ← hint₁, ← hint₂]
  congr 1
  · refine integral_congr_ae ((ae_lt_top hf₁_meas hI₁_top).mono fun x₂ hx ↦ ?_)
    exact hae_cdf _ _ hx.ne
  · refine integral_congr_ae ((ae_lt_top hf₂_meas hI₂_top).mono fun y₁ hy ↦ ?_)
    exact hae_cdf _ _ hy.ne

/-! ### Theorem `thm:last` and Knothe–Rosenblatt Rearrangement (`corpe.tex`, lines 629–664) -/

/-- First component `f^(1) = ((F^{[-1]}_{μ₁}, F^{[-1]}_{ν₁})_# Leb_{|[0,1]}) ⊗ δ_0` of the
explicit optimal cardinal flow when `μ` is concentrated on `{x₂ = 0}` (`\eqref{eq:KR}`). -/
def axisOptimalFlow₁ (μ ν : Measure (ℝ × ℝ)) : Measure ((ℝ × ℝ) × ℝ) :=
  ((μ.fst.quantileCoupling ν.fst).prod (Measure.dirac (0 : ℝ))).map
    (fun w ↦ ((w.1.1, w.2), w.1.2))

/-- Unfolding identity for `axisOptimalFlow₁`. -/
theorem axisOptimalFlow₁_def (μ ν : Measure (ℝ × ℝ)) :
    axisOptimalFlow₁ μ ν =
      ((μ.fst.quantileCoupling ν.fst).prod (Measure.dirac (0 : ℝ))).map
        (fun w ↦ ((w.1.1, w.2), w.1.2)) := by
  unfold axisOptimalFlow₁; rfl

/-- Second component `f^(2) = (δ_0 ⊗ (F^{[-1]}_{ν_{|y₁}})_# Leb_{|[0,1]}) ⊗ ν₁` of the explicit
optimal cardinal flow when `μ` is concentrated on `{x₂ = 0}` (`\eqref{eq:KR}`). -/
def axisOptimalFlow₂ (ν : Measure (ℝ × ℝ)) [IsFiniteMeasure ν] : Measure (ℝ × (ℝ × ℝ)) :=
  (ν.fst ⊗ₘ MeasureTheory.Measure.quantileCouplingKernel
      (ProbabilityTheory.Kernel.const ℝ (Measure.dirac (0 : ℝ))) (condLawFst ν)).map
    (fun w ↦ (w.2.1, (w.1, w.2.2)))

/-- Unfolding identity for `axisOptimalFlow₂`. -/
theorem axisOptimalFlow₂_def (ν : Measure (ℝ × ℝ)) [IsFiniteMeasure ν] :
    axisOptimalFlow₂ ν =
      (ν.fst ⊗ₘ MeasureTheory.Measure.quantileCouplingKernel
          (ProbabilityTheory.Kernel.const ℝ (Measure.dirac (0 : ℝ))) (condLawFst ν)).map
        (fun w ↦ (w.2.1, (w.1, w.2.2))) := by
  unfold axisOptimalFlow₂; rfl

private def axisSwap₁ (w : (ℝ × ℝ) × ℝ) : (ℝ × ℝ) × ℝ := ((w.1.1, w.2), w.1.2)
private def axisSwap₂ (w : ℝ × (ℝ × ℝ)) : ℝ × (ℝ × ℝ) := (w.2.1, (w.1, w.2.2))

private lemma measurable_axisSwap₁ : Measurable axisSwap₁ :=
  ((measurable_fst.comp measurable_fst).prodMk measurable_snd).prodMk
    (measurable_snd.comp measurable_fst)

private lemma measurable_axisSwap₂ : Measurable axisSwap₂ :=
  (measurable_fst.comp measurable_snd).prodMk
    (measurable_fst.prodMk (measurable_snd.comp measurable_snd))

private lemma measurable_midFst : Measurable (fun w : (ℝ × ℝ) × ℝ ↦ (w.2, w.1.2)) :=
  measurable_snd.prodMk (measurable_snd.comp measurable_fst)

private lemma measurable_midSnd : Measurable (fun w : ℝ × (ℝ × ℝ) ↦ (w.2.1, w.1)) :=
  (measurable_fst.comp measurable_snd).prodMk measurable_fst

instance instIsProbabilityMeasureAxisOptimalFlow₁ (μ ν : Measure (ℝ × ℝ)) :
    IsProbabilityMeasure (axisOptimalFlow₁ μ ν) := by
  rw [axisOptimalFlow₁_def]
  change IsProbabilityMeasure
    (((μ.fst.quantileCoupling ν.fst).prod (Measure.dirac (0 : ℝ))).map axisSwap₁)
  exact ⟨by rw [Measure.map_apply measurable_axisSwap₁ MeasurableSet.univ]; exact measure_univ⟩

instance instIsProbabilityMeasureAxisOptimalFlow₂ (ν : Measure (ℝ × ℝ))
    [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (axisOptimalFlow₂ ν) := by
  rw [axisOptimalFlow₂_def]
  change IsProbabilityMeasure
    ((ν.fst ⊗ₘ MeasureTheory.Measure.quantileCouplingKernel
      (ProbabilityTheory.Kernel.const ℝ (Measure.dirac (0 : ℝ))) (condLawFst ν)).map axisSwap₂)
  exact ⟨by rw [Measure.map_apply measurable_axisSwap₂ MeasurableSet.univ]; exact measure_univ⟩

/-- The Knothe–Rosenblatt transport plan obtained by gluing `axisOptimalFlow₁ μ ν` and
`axisOptimalFlow₂ ν` conditionally independently over `ν.fst ⊗ δ_0` (`Remark`,
`corpe.tex`, lines 662–664). -/
def knotheRosenblattPlan (μ ν : Measure (ℝ × ℝ))
    [IsProbabilityMeasure ν] : Measure ((ℝ × ℝ) × (ℝ × ℝ)) :=
  indepCondPlan (axisOptimalFlow₁ μ ν) (axisOptimalFlow₂ ν)

/-- Unfolding identity for `knotheRosenblattPlan`. -/
theorem knotheRosenblattPlan_def (μ ν : Measure (ℝ × ℝ))
    [IsProbabilityMeasure ν] :
    knotheRosenblattPlan μ ν = indepCondPlan (axisOptimalFlow₁ μ ν) (axisOptimalFlow₂ ν) := by
  unfold knotheRosenblattPlan; rfl

private lemma snd_eq_dirac_zero_iff_measure_eq_one (μ : Measure (ℝ × ℝ))
    [IsProbabilityMeasure μ] :
    μ.snd = Measure.dirac (0 : ℝ) ↔ μ {p : ℝ × ℝ | p.2 = 0} = 1 := by
  have hset : {p : ℝ × ℝ | p.2 = (0 : ℝ)} = Prod.snd ⁻¹' {(0 : ℝ)} := rfl
  rw [hset, ← Measure.map_apply measurable_snd (measurableSet_singleton _)]
  change μ.snd = Measure.dirac (0 : ℝ) ↔ μ.snd {(0 : ℝ)} = 1
  constructor
  · intro h; rw [h]; simp
  · intro h0
    ext s hs
    by_cases hmem : (0 : ℝ) ∈ s
    · rw [Measure.dirac_apply' _ hs, Set.indicator_of_mem hmem]
      refine le_antisymm ?_ ?_
      · calc μ.snd s ≤ μ.snd Set.univ := measure_mono (Set.subset_univ s)
          _ = 1 := measure_univ
      · calc (1 : ℝ≥0∞) = μ.snd {(0 : ℝ)} := h0.symm
          _ ≤ μ.snd s := measure_mono (Set.singleton_subset_iff.mpr hmem)
    · rw [Measure.dirac_apply' _ hs, Set.indicator_of_notMem hmem]
      have hcompl : μ.snd {(0 : ℝ)}ᶜ = 0 := by
        rw [measure_compl (measurableSet_singleton _) (measure_ne_top _ _), measure_univ, h0,
          tsub_self]
      exact measure_mono_null (Set.subset_compl_singleton_iff.mpr hmem) hcompl

private lemma eq_prod_dirac_of_snd_eq_dirac {μ : Measure (ℝ × ℝ)}
    {x₂₀ : ℝ} (hμ : μ.snd = Measure.dirac x₂₀) :
    μ = μ.fst.prod (Measure.dirac x₂₀) := by
  have hc : TauCeti.IsCoupling (μ.map Prod.swap) (Measure.dirac x₂₀) μ.fst :=
    ⟨by rw [Measure.fst_map_swap, hμ], Measure.snd_map_swap⟩
  have hswap : (μ.map Prod.swap).map Prod.swap = μ := by
    rw [Measure.map_map measurable_swap measurable_swap]
    have hid : (Prod.swap : ℝ × ℝ → ℝ × ℝ) ∘ Prod.swap = id := by ext ⟨x, y⟩ <;> rfl
    rw [hid, Measure.map_id]
  conv_lhs => rw [← hswap, hc.eq_map_prodMk, Measure.map_map measurable_swap measurable_prodMk_left]
  ext s hs
  rw [Measure.map_apply (measurable_swap.comp measurable_prodMk_left) hs, Measure.prod_apply hs]
  simp_rw [Measure.dirac_apply' x₂₀ (hs.preimage measurable_prodMk_left)]
  exact (lintegral_indicator_one (μ := μ.fst)
    ((measurable_swap.comp (measurable_prodMk_left (x := x₂₀))) hs)).symm

private lemma condLawSnd_ae_eq_const_of_prod_dirac (α : Measure ℝ) [IsProbabilityMeasure α]
    (x₂₀ : ℝ) :
    condLawSnd (α.prod (Measure.dirac x₂₀)) =ᵐ[Measure.dirac x₂₀] Kernel.const ℝ α := by
  let π : Measure (ℝ × ℝ) := (α.prod (Measure.dirac x₂₀)).map Prod.swap
  have hcoup : TauCeti.IsCoupling π π.fst α :=
    ⟨rfl, by simp [π, Measure.snd_map_swap, Measure.fst_prod]⟩
  have hfst_eq : π.fst = Measure.dirac x₂₀ := by
    simp [π, Measure.fst_map_swap, Measure.snd_prod]
  have hcond : (Kernel.const ℝ α : Kernel ℝ ℝ) =ᵐ[π.fst] π.condKernel := by
    refine (hcoup.ae_eq_condKernel_iff_compProd_eq (Kernel.const ℝ α)).mpr ?_
    rw [hfst_eq]
    ext s hs
    rw [Measure.compProd_apply hs, Measure.map_apply measurable_swap hs,
      Measure.prod_apply_symm (hs.preimage measurable_swap)]
    simp only [lintegral_dirac, Kernel.const_apply]; rfl
  rw [hfst_eq] at hcond
  rw [condLawSnd_def]
  exact hcond.symm

private lemma condLawFst_ae_eq_const_of_prod_dirac (α : Measure ℝ) [IsProbabilityMeasure α]
    (x₂₀ : ℝ) :
    condLawFst (α.prod (Measure.dirac x₂₀)) =ᵐ[α] Kernel.const ℝ (Measure.dirac x₂₀) := by
  let π : Measure (ℝ × ℝ) := α.prod (Measure.dirac x₂₀)
  have hcoup : TauCeti.IsCoupling π π.fst (Measure.dirac x₂₀) :=
    ⟨rfl, Measure.snd_prod⟩
  have hfst_eq : π.fst = α := Measure.fst_prod
  have hcond : (Kernel.const ℝ (Measure.dirac x₂₀) : Kernel ℝ ℝ) =ᵐ[π.fst] π.condKernel := by
    refine (hcoup.ae_eq_condKernel_iff_compProd_eq (Kernel.const ℝ (Measure.dirac x₂₀))).mpr ?_
    rw [hfst_eq]
    ext s hs
    rw [Measure.compProd_apply hs, Measure.prod_apply hs]; rfl
  rw [hfst_eq] at hcond
  rw [condLawFst_def]
  exact hcond.symm

private lemma compProd_condLawFst_map (ρ : Measure (ℝ × (ℝ × ℝ))) [IsProbabilityMeasure ρ]
    {f : ℝ × ℝ → ℝ} (hf : Measurable f) :
    ρ.fst ⊗ₘ ((condLawFst ρ).map f) = ρ.map (Prod.map id f) := by
  have hm : Measurable (Prod.map (id : ℝ → ℝ) f) := measurable_id.prodMap hf
  have hdis := disintegration_fst ρ
  ext s hs
  rw [Measure.compProd_apply hs, Measure.map_apply hm hs]
  conv_rhs => rw [← hdis, Measure.compProd_apply (hm hs)]
  refine lintegral_congr fun x ↦ ?_
  rw [Kernel.map_apply' _ hf _ (hs.preimage measurable_prodMk_left)]; rfl

private lemma axisOptimalFlow_gluesOn
    (μ ν : Measure (ℝ × ℝ)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : μ.snd = Measure.dirac (0 : ℝ)) :
    CardinalFlowGluesOn (axisOptimalFlow₁ μ ν) (axisOptimalFlow₂ ν) μ ν
      (ν.fst.prod (Measure.dirac (0 : ℝ))) := by
  have hf₁_fst : (axisOptimalFlow₁ μ ν).fst = μ := by
    rw [axisOptimalFlow₁_def]
    change (((μ.fst.quantileCoupling ν.fst).prod (Measure.dirac (0 : ℝ))).map axisSwap₁).fst = μ
    rw [Measure.fst, Measure.map_map measurable_fst measurable_axisSwap₁]
    have hproj : ((μ.fst.quantileCoupling ν.fst).prod (Measure.dirac (0 : ℝ))).map
        (Prod.fst ∘ axisSwap₁) = μ.fst.prod (Measure.dirac (0 : ℝ)) := by
      ext s hs
      rw [Measure.map_apply (measurable_fst.comp measurable_axisSwap₁) hs, Measure.prod_apply hs,
        Measure.prod_apply ((measurable_fst.comp measurable_axisSwap₁) hs)]
      have hlhs : (∫⁻ x : ℝ × ℝ, (Measure.dirac (0 : ℝ))
          (Prod.mk x ⁻¹' (Prod.fst ∘ axisSwap₁) ⁻¹' s) ∂(μ.fst.quantileCoupling ν.fst)) =
          ∫⁻ x : ℝ × ℝ, (Measure.dirac (0 : ℝ))
            (Prod.mk x.1 ⁻¹' s) ∂(μ.fst.quantileCoupling ν.fst) := rfl
      rw [hlhs]
      have hm_ind : Measurable (fun x : ℝ ↦ (Measure.dirac (0 : ℝ)) (Prod.mk x ⁻¹' s)) := by
        simp_rw [Measure.dirac_apply' _ (hs.preimage measurable_prodMk_left)]
        exact (measurable_indicator_const_iff 1).mpr
          ((measurable_prodMk_right (y := (0 : ℝ))) hs)
      rw [← lintegral_map (f := fun x : ℝ ↦ (Measure.dirac (0 : ℝ)) (Prod.mk x ⁻¹' s))
        hm_ind measurable_fst, ← Measure.fst, (μ.fst.isCoupling_quantileCoupling ν.fst).fst_eq]
    change ((μ.fst.quantileCoupling ν.fst).prod (Measure.dirac (0 : ℝ))).map
      (Prod.fst ∘ axisSwap₁) = μ
    rw [hproj, ← eq_prod_dirac_of_snd_eq_dirac hμ]
  have hf₁_mid : (axisOptimalFlow₁ μ ν).map (fun w ↦ (w.2, w.1.2)) =
      ν.fst.prod (Measure.dirac (0 : ℝ)) := by
    rw [axisOptimalFlow₁_def]
    change (((μ.fst.quantileCoupling ν.fst).prod (Measure.dirac (0 : ℝ))).map axisSwap₁).map
      (fun w ↦ (w.2, w.1.2)) = ν.fst.prod (Measure.dirac (0 : ℝ))
    rw [Measure.map_map measurable_midFst measurable_axisSwap₁]
    ext s hs
    rw [Measure.map_apply (measurable_midFst.comp measurable_axisSwap₁) hs, Measure.prod_apply hs,
      Measure.prod_apply ((measurable_midFst.comp measurable_axisSwap₁) hs)]
    have hlhs : (∫⁻ x : ℝ × ℝ, (Measure.dirac (0 : ℝ))
        (Prod.mk x ⁻¹' ((fun w ↦ (w.2, w.1.2)) ∘ axisSwap₁) ⁻¹' s)
        ∂(μ.fst.quantileCoupling ν.fst)) =
        ∫⁻ x : ℝ × ℝ, (Measure.dirac (0 : ℝ))
          (Prod.mk x.2 ⁻¹' s) ∂(μ.fst.quantileCoupling ν.fst) := rfl
    rw [hlhs]
    have hm_ind : Measurable (fun x : ℝ ↦ (Measure.dirac (0 : ℝ)) (Prod.mk x ⁻¹' s)) := by
      simp_rw [Measure.dirac_apply' _ (hs.preimage measurable_prodMk_left)]
      exact (measurable_indicator_const_iff 1).mpr
        ((measurable_prodMk_right (y := (0 : ℝ))) hs)
    rw [← lintegral_map (f := fun x : ℝ ↦ (Measure.dirac (0 : ℝ)) (Prod.mk x ⁻¹' s))
      hm_ind measurable_snd, ← Measure.snd, (μ.fst.isCoupling_quantileCoupling ν.fst).snd_eq]
  let κ₂ := MeasureTheory.Measure.quantileCouplingKernel
    (ProbabilityTheory.Kernel.const ℝ (Measure.dirac (0 : ℝ))) (condLawFst ν)
  have hκ₂_fst : κ₂.map Prod.fst = Kernel.const ℝ (Measure.dirac (0 : ℝ)) := by
    ext y₁ s hs
    rw [Kernel.map_apply' _ measurable_fst _ hs, ← Measure.fst_apply hs,
      MeasureTheory.Measure.quantileCouplingKernel_apply, Kernel.const_apply,
      ((Measure.dirac (0 : ℝ)).isCoupling_quantileCoupling (condLawFst ν y₁)).fst_eq]
  have hκ₂_snd : κ₂.map Prod.snd = condLawFst ν := by
    ext y₁ s hs
    rw [Kernel.map_apply' _ measurable_snd _ hs, ← Measure.snd_apply hs,
      MeasureTheory.Measure.quantileCouplingKernel_apply, Kernel.const_apply,
      ((Measure.dirac (0 : ℝ)).isCoupling_quantileCoupling (condLawFst ν y₁)).snd_eq]
  have hcompProd_map : ∀ {f : ℝ × ℝ → ℝ} (hf : Measurable f),
      (ν.fst ⊗ₘ κ₂).map (Prod.map id f) = ν.fst ⊗ₘ (κ₂.map f) := by
    intro f hf
    ext s hs
    have hmap : Measurable (Prod.map (id : ℝ → ℝ) f) := measurable_id.prodMap hf
    rw [Measure.map_apply hmap hs, Measure.compProd_apply (hmap hs), Measure.compProd_apply hs]
    refine lintegral_congr fun y₁ ↦ ?_
    rw [Kernel.map_apply' _ hf _ (hs.preimage measurable_prodMk_left)]; rfl
  have hf₂_snd : (axisOptimalFlow₂ ν).snd = ν := by
    rw [axisOptimalFlow₂_def]
    change ((ν.fst ⊗ₘ κ₂).map axisSwap₂).snd = ν
    rw [Measure.snd, Measure.map_map measurable_snd measurable_axisSwap₂]
    change (ν.fst ⊗ₘ κ₂).map (Prod.map id Prod.snd) = ν
    rw [hcompProd_map measurable_snd, hκ₂_snd, disintegration_fst ν]
  have hf₂_mid : (axisOptimalFlow₂ ν).map (fun w ↦ (w.2.1, w.1)) =
      ν.fst.prod (Measure.dirac (0 : ℝ)) := by
    rw [axisOptimalFlow₂_def]
    change ((ν.fst ⊗ₘ κ₂).map axisSwap₂).map (fun w ↦ (w.2.1, w.1)) = _
    rw [Measure.map_map measurable_midSnd measurable_axisSwap₂]
    change (ν.fst ⊗ₘ κ₂).map (Prod.map id Prod.fst) = _
    rw [hcompProd_map measurable_fst, hκ₂_fst]
    ext s hs; rw [Measure.compProd_apply hs, Measure.prod_apply hs]; rfl
  exact ⟨⟨inferInstance, inferInstance, hf₁_fst, hf₂_snd, hf₁_mid.trans hf₂_mid.symm⟩,
    hf₁_mid, hf₂_mid⟩

private lemma axisOptimalFlow_cost_eq_pivotingFunctional
    (μ ν : Measure (ℝ × ℝ)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : μ.snd = Measure.dirac (0 : ℝ))
    {h : ℝ → ℝ} (hh_conv : ConvexOn ℝ (Set.Ici (0 : ℝ)) h) (hh0 : h 0 = 0)
    (hh_nonneg : ∀ t ≥ 0, 0 ≤ h t) :
    let c₁ : ℝ × ℝ → ℝ≥0∞ := fun p ↦ ENNReal.ofReal (h |p.1 - p.2|)
    cardinalFlowCost c₁ c₁ (axisOptimalFlow₁ μ ν) (axisOptimalFlow₂ ν) =
      TauCeti.transportCost c₁ μ.fst ν.fst +
        (∫⁻ y₁, TauCeti.transportCost c₁ (Measure.dirac (0 : ℝ)) (condLawFst ν y₁) ∂ν.fst) ∧
    pivotingFunctional c₁ c₁ μ ν (ν.fst.prod (Measure.dirac (0 : ℝ))) =
      TauCeti.transportCost c₁ μ.fst ν.fst +
        (∫⁻ y₁, TauCeti.transportCost c₁ (Measure.dirac (0 : ℝ)) (condLawFst ν y₁) ∂ν.fst) := by
  intro c₁
  have hc₁_cont : Continuous c₁ :=
    ENNReal.continuous_ofReal.comp (continuous_convex_abs_sub hh_conv hh0 hh_nonneg)
  have hc1_flow : cardinalFlowCost₁ c₁ (axisOptimalFlow₁ μ ν) =
      TauCeti.transportCost c₁ μ.fst ν.fst := by
    rw [cardinalFlowCost₁_apply, axisOptimalFlow₁_def]
    change ∫⁻ w, c₁ (w.1.1, w.2) ∂(((μ.fst.quantileCoupling ν.fst).prod (Measure.dirac (0 : ℝ))).map
      axisSwap₁) = _
    have hm_c1 : Measurable fun w : (ℝ × ℝ) × ℝ ↦ c₁ (w.1.1, w.2) :=
      hc₁_cont.measurable.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
    rw [lintegral_map hm_c1 measurable_axisSwap₁]
    have hcomp : (fun w : (ℝ × ℝ) × ℝ ↦ c₁ ((axisSwap₁ w).1.1, (axisSwap₁ w).2)) =
        fun w ↦ c₁ w.1 := rfl
    rw [hcomp]
    have hprod := lintegral_prod (μ := μ.fst.quantileCoupling ν.fst)
      (ν := Measure.dirac (0 : ℝ)) (fun w : (ℝ × ℝ) × ℝ ↦ c₁ w.1)
      (hc₁_cont.measurable.comp measurable_fst).aemeasurable
    rw [hprod]
    simp only [lintegral_dirac]
    exact (MeasureTheory.Measure.isOptimalCoupling_quantileCoupling_of_convex
      μ.fst ν.fst hh_conv hh0 hh_nonneg).lintegral_eq
  have hc2_flow : cardinalFlowCost₂ c₁ (axisOptimalFlow₂ ν) =
      ∫⁻ y₁, TauCeti.transportCost c₁ (Measure.dirac (0 : ℝ)) (condLawFst ν y₁) ∂ν.fst := by
    rw [cardinalFlowCost₂_apply, axisOptimalFlow₂_def]
    change ∫⁻ w, c₁ (w.1, w.2.2) ∂((ν.fst ⊗ₘ MeasureTheory.Measure.quantileCouplingKernel
      (ProbabilityTheory.Kernel.const ℝ (Measure.dirac (0 : ℝ))) (condLawFst ν)).map
      axisSwap₂) = _
    have hm_c2 : Measurable fun w : ℝ × (ℝ × ℝ) ↦ c₁ (w.1, w.2.2) :=
      hc₁_cont.measurable.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
    rw [lintegral_map hm_c2 measurable_axisSwap₂]
    have hcomp : (fun w : ℝ × (ℝ × ℝ) ↦ c₁ ((axisSwap₂ w).1, (axisSwap₂ w).2.2)) =
        fun w ↦ c₁ w.2 := rfl
    have hcompProd := Measure.lintegral_compProd (μ := ν.fst)
      (κ := MeasureTheory.Measure.quantileCouplingKernel
        (ProbabilityTheory.Kernel.const ℝ (Measure.dirac (0 : ℝ))) (condLawFst ν))
      (f := fun w : ℝ × (ℝ × ℝ) ↦ c₁ w.2) (hc₁_cont.measurable.comp measurable_snd)
    rw [hcomp, hcompProd]
    refine lintegral_congr fun y₁ ↦ ?_
    rw [MeasureTheory.Measure.quantileCouplingKernel_apply, Kernel.const_apply,
      (MeasureTheory.Measure.isOptimalCoupling_quantileCoupling_of_convex
        (Measure.dirac (0 : ℝ)) (condLawFst ν y₁) hh_conv hh0 hh_nonneg).lintegral_eq]
  have hpiv1 :
      (∫⁻ x₂, TauCeti.transportCost c₁ (condLawSnd μ x₂)
        (condLawSnd (ν.fst.prod (Measure.dirac (0 : ℝ))) x₂) ∂μ.snd) =
      TauCeti.transportCost c₁ μ.fst ν.fst := by
    have hae1 : condLawSnd μ =ᵐ[μ.snd] Kernel.const ℝ μ.fst := by
      have h0 := condLawSnd_ae_eq_const_of_prod_dirac μ.fst (0 : ℝ)
      have h1 := eq_prod_dirac_of_snd_eq_dirac hμ
      rw [hμ]
      simpa [← h1] using h0
    have hae2 : condLawSnd (ν.fst.prod (Measure.dirac (0 : ℝ))) =ᵐ[μ.snd]
        Kernel.const ℝ ν.fst := by
      rw [hμ]; exact condLawSnd_ae_eq_const_of_prod_dirac ν.fst (0 : ℝ)
    have hcongr :
        (∫⁻ x₂, TauCeti.transportCost c₁ (condLawSnd μ x₂)
          (condLawSnd (ν.fst.prod (Measure.dirac (0 : ℝ))) x₂) ∂μ.snd) =
        ∫⁻ _ : ℝ, TauCeti.transportCost c₁ μ.fst ν.fst ∂μ.snd := by
      refine lintegral_congr_ae ?_
      filter_upwards [hae1, hae2] with x₂ h1 h2
      rw [h1, h2, Kernel.const_apply, Kernel.const_apply]
    rw [hcongr, lintegral_const, measure_univ, mul_one]
  have hpiv2 :
      (∫⁻ y₁, TauCeti.transportCost c₁ (condLawFst (ν.fst.prod (Measure.dirac (0 : ℝ))) y₁)
        (condLawFst ν y₁) ∂ν.fst) =
      ∫⁻ y₁, TauCeti.transportCost c₁ (Measure.dirac (0 : ℝ)) (condLawFst ν y₁) ∂ν.fst := by
    refine lintegral_congr_ae ?_
    filter_upwards [condLawFst_ae_eq_const_of_prod_dirac ν.fst (0 : ℝ)] with y₁ h1
    rw [h1, Kernel.const_apply]
  refine ⟨?_, ?_⟩
  · rw [cardinalFlowCost_apply, hc1_flow, hc2_flow]
  · rw [pivotingFunctional_apply, hpiv1, hpiv2]

/-- **Theorem `thm:last` (optimality of `(axisOptimalFlow₁, axisOptimalFlow₂)`, `corpe.tex`,
lines 629–640)**: when `μ.snd = Measure.dirac 0` and `h` is convex on `[0, ∞)` with `h(0) = 0`,
`(axisOptimalFlow₁ μ ν, axisOptimalFlow₂ ν)` is an optimal cardinal flow between `μ` and `ν`. -/
theorem isOptimalCardinalFlow_axisOptimalFlow
    (μ ν : Measure (ℝ × ℝ)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : μ.snd = Measure.dirac (0 : ℝ))
    {h : ℝ → ℝ} (hh_conv : ConvexOn ℝ (Set.Ici (0 : ℝ)) h) (hh0 : h 0 = 0)
    (hh_nonneg : ∀ t ≥ 0, 0 ≤ h t) :
    IsOptimalCardinalFlow
      (fun p : ℝ × ℝ ↦ ENNReal.ofReal (h |p.1 - p.2|))
      (fun q : ℝ × ℝ ↦ ENNReal.ofReal (h |q.1 - q.2|))
      (axisOptimalFlow₁ μ ν) (axisOptimalFlow₂ ν) μ ν := by
  let c₁ : ℝ × ℝ → ℝ≥0∞ := fun p ↦ ENNReal.ofReal (h |p.1 - p.2|)
  have hc₁_cont : Continuous c₁ :=
    ENNReal.continuous_ofReal.comp (continuous_convex_abs_sub hh_conv hh0 hh_nonneg)
  have hglues := axisOptimalFlow_gluesOn μ ν hμ
  obtain ⟨hcost_flow, hcost_piv⟩ :=
    axisOptimalFlow_cost_eq_pivotingFunctional μ ν hμ hh_conv hh0 hh_nonneg
  refine ⟨hglues.toIsCardinalFlow,
    le_antisymm ?_ (optimalCardinalFlowCost_le hglues.toIsCardinalFlow)⟩
  refine le_optimalCardinalFlowCost fun g₁ g₂ hg ↦ ?_
  have hmid := cardinalFlow_middle_eq_prod_dirac_of_snd_eq_dirac hμ hg
  have hg_glues : CardinalFlowGluesOn g₁ g₂ μ ν (ν.fst.prod (Measure.dirac (0 : ℝ))) :=
    ⟨hg, hmid.1, hmid.2⟩
  calc cardinalFlowCost c₁ c₁ (axisOptimalFlow₁ μ ν) (axisOptimalFlow₂ ν)
      = pivotingFunctional c₁ c₁ μ ν (ν.fst.prod (Measure.dirac (0 : ℝ))) :=
        hcost_flow.trans hcost_piv.symm
    _ ≤ cardinalFlowCost c₁ c₁ g₁ g₂ :=
        pivotingFunctional_le_cardinalFlowCost_of_gluesOn
          hc₁_cont.measurable hc₁_cont.measurable hg_glues

/-- Set-concentration formulation of `isOptimalCardinalFlow_axisOptimalFlow`: when
`μ {p : ℝ × ℝ | p.2 = 0} = 1`, `(axisOptimalFlow₁ μ ν, axisOptimalFlow₂ ν)` is an optimal
cardinal flow between `μ` and `ν`. -/
theorem isOptimalCardinalFlow_of_snd_eq_dirac
    (μ ν : Measure (ℝ × ℝ)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : μ {p : ℝ × ℝ | p.2 = 0} = 1)
    {h : ℝ → ℝ} (hh_conv : ConvexOn ℝ (Set.Ici (0 : ℝ)) h) (hh0 : h 0 = 0)
    (hh_nonneg : ∀ t ≥ 0, 0 ≤ h t) :
    IsOptimalCardinalFlow
      (fun p : ℝ × ℝ ↦ ENNReal.ofReal (h |p.1 - p.2|))
      (fun q : ℝ × ℝ ↦ ENNReal.ofReal (h |q.1 - q.2|))
      (axisOptimalFlow₁ μ ν) (axisOptimalFlow₂ ν) μ ν :=
  isOptimalCardinalFlow_axisOptimalFlow μ ν
    ((snd_eq_dirac_zero_iff_measure_eq_one μ).mpr hμ) hh_conv hh0 hh_nonneg

/-- **Theorem `thm:last` (cost evaluation `\eqref{eq:evalutation}`, `corpe.tex`, lines 640–645)**:
when `μ.snd = Measure.dirac 0`, the minimal transport cost splits as the one-dimensional
transport cost `W_{c₁}(μ₁, ν₁)` plus the `ν₁`-average of `W_{c₂}(δ_0, ν_{|y₁})`. -/
theorem transportCost_eq_of_snd_eq_dirac_zero
    (μ ν : Measure (ℝ × ℝ)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : μ.snd = Measure.dirac (0 : ℝ))
    {h : ℝ → ℝ} (hh_conv : ConvexOn ℝ (Set.Ici (0 : ℝ)) h) (hh0 : h 0 = 0)
    (hh_nonneg : ∀ t ≥ 0, 0 ≤ h t) :
    let c₁ : ℝ × ℝ → ℝ≥0∞ := fun p ↦ ENNReal.ofReal (h |p.1 - p.2|)
    TauCeti.transportCost (separableCostOfReal (fun p : ℝ × ℝ ↦ h |p.1 - p.2|)
        (fun q : ℝ × ℝ ↦ h |q.1 - q.2|)) μ ν =
      TauCeti.transportCost c₁ μ.fst ν.fst +
        ∫⁻ y₁, TauCeti.transportCost c₁ (Measure.dirac (0 : ℝ)) (condLawFst ν y₁) ∂ν.fst := by
  intro c₁
  have hc₁_cont : Continuous c₁ :=
    ENNReal.continuous_ofReal.comp (continuous_convex_abs_sub hh_conv hh0 hh_nonneg)
  have hc_sep := isSeparableCost_separableCostOfReal
    (fun p : ℝ × ℝ ↦ h |p.1 - p.2|) (fun q : ℝ × ℝ ↦ h |q.1 - q.2|)
  have hopt := isOptimalCardinalFlow_axisOptimalFlow μ ν hμ hh_conv hh0 hh_nonneg
  obtain ⟨hcost_flow, _⟩ :=
    axisOptimalFlow_cost_eq_pivotingFunctional μ ν hμ hh_conv hh0 hh_nonneg
  rw [transportCost_eq_iInf_cardinalFlowCost hc_sep hc₁_cont.measurable hc₁_cont.measurable,
    ← hopt.cost_eq, hcost_flow]

/-- Finite Bochner-integral version of `transportCost_eq_of_snd_eq_dirac_zero`. -/
theorem integral_transportCost_eq_of_snd_eq_dirac_zero
    (μ ν : Measure (ℝ × ℝ)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : μ.snd = Measure.dirac (0 : ℝ))
    {h : ℝ → ℝ} (hh_conv : ConvexOn ℝ (Set.Ici (0 : ℝ)) h) (hh0 : h 0 = 0)
    (hh_nonneg : ∀ t ≥ 0, 0 ≤ h t)
    (hfin : TauCeti.transportCost (separableCostOfReal (fun p : ℝ × ℝ ↦ h |p.1 - p.2|)
      (fun q : ℝ × ℝ ↦ h |q.1 - q.2|)) μ ν ≠ ⊤) :
    let c₁ : ℝ × ℝ → ℝ≥0∞ := fun p ↦ ENNReal.ofReal (h |p.1 - p.2|)
    (TauCeti.transportCost (separableCostOfReal (fun p : ℝ × ℝ ↦ h |p.1 - p.2|)
        (fun q : ℝ × ℝ ↦ h |q.1 - q.2|)) μ ν).toReal =
      (TauCeti.transportCost c₁ μ.fst ν.fst).toReal +
        ∫ y₁, (TauCeti.transportCost c₁ (Measure.dirac (0 : ℝ)) (condLawFst ν y₁)).toReal
          ∂ν.fst := by
  intro c₁
  have hc₁_cont : Continuous c₁ :=
    ENNReal.continuous_ofReal.comp (continuous_convex_abs_sub hh_conv hh0 hh_nonneg)
  have heq := transportCost_eq_of_snd_eq_dirac_zero μ ν hμ hh_conv hh0 hh_nonneg
  have hsum : TauCeti.transportCost c₁ μ.fst ν.fst +
      (∫⁻ y₁, TauCeti.transportCost c₁ (Measure.dirac (0 : ℝ)) (condLawFst ν y₁) ∂ν.fst) ≠ ⊤ := by
    rwa [← heq]
  have h1_top : TauCeti.transportCost c₁ μ.fst ν.fst ≠ ⊤ := (ENNReal.add_ne_top.mp hsum).1
  have h2_top : (∫⁻ y₁, TauCeti.transportCost c₁ (Measure.dirac (0 : ℝ))
      (condLawFst ν y₁) ∂ν.fst) ≠ ⊤ := (ENNReal.add_ne_top.mp hsum).2
  have hf_meas : Measurable fun y₁ : ℝ ↦
      TauCeti.transportCost c₁ (Measure.dirac (0 : ℝ)) (condLawFst ν y₁) := by
    have hq : (fun y₁ : ℝ ↦
        TauCeti.transportCost c₁ (Measure.dirac (0 : ℝ)) (condLawFst ν y₁)) =
        fun y₁ : ℝ ↦ ∫⁻ z, c₁ z ∂(MeasureTheory.Measure.quantileCouplingKernel
          (ProbabilityTheory.Kernel.const ℝ (Measure.dirac (0 : ℝ))) (condLawFst ν) y₁) := by
      ext y₁
      rw [MeasureTheory.Measure.quantileCouplingKernel_apply, Kernel.const_apply,
        (MeasureTheory.Measure.isOptimalCoupling_quantileCoupling_of_convex
          (Measure.dirac (0 : ℝ)) (condLawFst ν y₁) hh_conv hh0 hh_nonneg).lintegral_eq]
    rw [hq]
    have h2 : Measurable (Function.uncurry fun _ : ℝ ↦ c₁) :=
      hc₁_cont.measurable.comp measurable_snd
    exact h2.lintegral_kernel_prod_right
  have hint :
      (∫ y₁, (TauCeti.transportCost c₁ (Measure.dirac (0 : ℝ)) (condLawFst ν y₁)).toReal ∂ν.fst) =
        (∫⁻ y₁, TauCeti.transportCost c₁ (Measure.dirac (0 : ℝ))
          (condLawFst ν y₁) ∂ν.fst).toReal :=
    integral_toReal hf_meas.aemeasurable (ae_lt_top hf_meas h2_top)
  rw [heq, ENNReal.toReal_add h1_top h2_top, hint]

/-- **Uniqueness of `(axisOptimalFlow₁, axisOptimalFlow₂)` under strict convexity**: when `h` is
strictly convex on `[0, ∞)` with `h(0) = 0`, `μ.snd = Measure.dirac 0`, and the minimal transport
cost is finite, `(axisOptimalFlow₁ μ ν, axisOptimalFlow₂ ν)` is the unique optimal cardinal flow
between `μ` and `ν`. -/
theorem unique_axisOptimalCardinalFlow_of_strictConvex
    (μ ν : Measure (ℝ × ℝ)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : μ.snd = Measure.dirac (0 : ℝ))
    {h : ℝ → ℝ} (hh_strict : StrictConvexOn ℝ (Set.Ici (0 : ℝ)) h) (hh0 : h 0 = 0)
    (hh_nonneg : ∀ t ≥ 0, 0 ≤ h t)
    (hfin : TauCeti.transportCost (separableCostOfReal (fun p : ℝ × ℝ ↦ h |p.1 - p.2|)
      (fun q : ℝ × ℝ ↦ h |q.1 - q.2|)) μ ν ≠ ⊤)
    {g₁ : Measure ((ℝ × ℝ) × ℝ)} {g₂ : Measure (ℝ × (ℝ × ℝ))}
    (hg : IsOptimalCardinalFlow
      (fun p : ℝ × ℝ ↦ ENNReal.ofReal (h |p.1 - p.2|))
      (fun q : ℝ × ℝ ↦ ENNReal.ofReal (h |q.1 - q.2|))
      g₁ g₂ μ ν) :
    g₁ = axisOptimalFlow₁ μ ν ∧ g₂ = axisOptimalFlow₂ ν := by
  let c₁ : ℝ × ℝ → ℝ≥0∞ := fun p ↦ ENNReal.ofReal (h |p.1 - p.2|)
  have hc₁_cont : Continuous c₁ :=
    ENNReal.continuous_ofReal.comp (continuous_convex_abs_sub hh_strict.convexOn hh0 hh_nonneg)
  have hc_sep := isSeparableCost_separableCostOfReal
    (fun p : ℝ × ℝ ↦ h |p.1 - p.2|) (fun q : ℝ × ℝ ↦ h |q.1 - q.2|)
  have _ := hg.isProbabilityMeasure_fst
  have _ := hg.isProbabilityMeasure_snd
  have hmid := cardinalFlow_middle_eq_prod_dirac_of_snd_eq_dirac hμ hg.toIsCardinalFlow
  have hopt_tot : cardinalFlowCost c₁ c₁ g₁ g₂ =
      TauCeti.transportCost c₁ μ.fst ν.fst +
        (∫⁻ y₁, TauCeti.transportCost c₁ (Measure.dirac (0 : ℝ)) (condLawFst ν y₁) ∂ν.fst) := by
    rw [hg.cost_eq,
      ← transportCost_eq_iInf_cardinalFlowCost hc_sep hc₁_cont.measurable hc₁_cont.measurable,
      transportCost_eq_of_snd_eq_dirac_zero μ ν hμ hh_strict.convexOn hh0 hh_nonneg]
  have hsum_top : TauCeti.transportCost c₁ μ.fst ν.fst +
      (∫⁻ y₁, TauCeti.transportCost c₁ (Measure.dirac (0 : ℝ)) (condLawFst ν y₁) ∂ν.fst) ≠ ⊤ := by
    rw [← hopt_tot, hg.cost_eq,
      ← transportCost_eq_iInf_cardinalFlowCost hc_sep hc₁_cont.measurable hc₁_cont.measurable]
    exact hfin
  have h1_top : TauCeti.transportCost c₁ μ.fst ν.fst ≠ ⊤ := (ENNReal.add_ne_top.mp hsum_top).1
  have h2_top : (∫⁻ y₁, TauCeti.transportCost c₁ (Measure.dirac (0 : ℝ))
      (condLawFst ν y₁) ∂ν.fst) ≠ ⊤ := (ENNReal.add_ne_top.mp hsum_top).2
  let e₁ : (ℝ × (ℝ × ℝ)) ≃ᵐ ((ℝ × ℝ) × ℝ) :=
    { toFun := fun w ↦ ((w.2.1, w.1), w.2.2), invFun := fun w ↦ (w.1.2, (w.1.1, w.2)),
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
      measurable_toFun :=
        ((measurable_fst.comp measurable_snd).prodMk measurable_fst).prodMk
          (measurable_snd.comp measurable_snd),
      measurable_invFun := (measurable_snd.comp measurable_fst).prodMk
        ((measurable_fst.comp measurable_fst).prodMk measurable_snd) }
  let e₂ : (ℝ × (ℝ × ℝ)) ≃ᵐ (ℝ × (ℝ × ℝ)) :=
    { toFun := axisSwap₂, invFun := axisSwap₂, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
      measurable_toFun := measurable_axisSwap₂, measurable_invFun := measurable_axisSwap₂ }
  let ρ₁ : Measure (ℝ × (ℝ × ℝ)) := g₁.map e₁.symm
  have _ : IsProbabilityMeasure ρ₁ :=
    ⟨by rw [Measure.map_apply e₁.symm.measurable MeasurableSet.univ]; exact measure_univ⟩
  have hρ₁_fst : ρ₁.fst = μ.snd := by
    rw [Measure.fst, Measure.map_map measurable_fst e₁.symm.measurable]
    change g₁.map (Prod.snd ∘ Prod.fst) = μ.snd
    rw [← Measure.map_map measurable_snd measurable_fst, ← Measure.fst, hg.fst_eq]; rfl
  let ψ : Kernel ℝ (ℝ × ℝ) := condLawFst ρ₁
  have hdis₁ : μ.snd ⊗ₘ ψ = ρ₁ := by rw [← hρ₁_fst]; exact disintegration_fst ρ₁
  have hψ_fst : ψ.map Prod.fst =ᵐ[μ.snd] condLawSnd μ := by
    rw [condLawSnd_def]
    refine (({ fst_eq := Measure.fst_map_swap, snd_eq := Measure.snd_map_swap } :
        TauCeti.IsCoupling (μ.map Prod.swap) μ.snd μ.fst).ae_eq_condKernel_iff_compProd_eq
      (ψ.map Prod.fst)).mpr ?_
    have hcomp := compProd_condLawFst_map ρ₁ measurable_fst
    rw [hρ₁_fst] at hcomp; rw [hcomp]; dsimp [ρ₁]
    rw [Measure.map_map (measurable_id.prodMap measurable_fst) e₁.symm.measurable]
    change g₁.map (Prod.swap ∘ Prod.fst) = μ.map Prod.swap
    rw [← Measure.map_map measurable_swap measurable_fst, ← Measure.fst, hg.fst_eq]
  have hψ_snd : ψ.map Prod.snd =ᵐ[μ.snd] condLawSnd (ν.fst.prod (Measure.dirac (0 : ℝ))) := by
    rw [condLawSnd_def]
    have hcoupζ : TauCeti.IsCoupling ((ν.fst.prod (Measure.dirac (0 : ℝ))).map Prod.swap)
        μ.snd (ν.fst.prod (Measure.dirac (0 : ℝ))).fst :=
      ⟨by rw [Measure.fst_map_swap, Measure.snd_prod, hμ], Measure.snd_map_swap⟩
    refine (hcoupζ.ae_eq_condKernel_iff_compProd_eq (ψ.map Prod.snd)).mpr ?_
    have hcomp := compProd_condLawFst_map ρ₁ measurable_snd
    rw [hρ₁_fst] at hcomp; rw [hcomp]; dsimp [ρ₁]
    rw [Measure.map_map (measurable_id.prodMap measurable_snd) e₁.symm.measurable]
    change g₁.map (Prod.swap ∘ fun w : (ℝ × ℝ) × ℝ ↦ (w.2, w.1.2)) =
      (ν.fst.prod (Measure.dirac (0 : ℝ))).map Prod.swap
    rw [← Measure.map_map measurable_swap measurable_midFst, hmid.1]
  have hψ_coup : ∀ᵐ x₂ ∂μ.snd, TauCeti.IsCoupling (ψ x₂) μ.fst ν.fst := by
    have hae_m1 : condLawSnd μ =ᵐ[μ.snd] Kernel.const ℝ μ.fst := by
      have h0 := condLawSnd_ae_eq_const_of_prod_dirac μ.fst (0 : ℝ)
      have h1 := eq_prod_dirac_of_snd_eq_dirac hμ
      rw [hμ]
      simpa [← h1] using h0
    have hae_m2 : condLawSnd (ν.fst.prod (Measure.dirac (0 : ℝ))) =ᵐ[μ.snd]
        Kernel.const ℝ ν.fst := by
      rw [hμ]; exact condLawSnd_ae_eq_const_of_prod_dirac ν.fst (0 : ℝ)
    filter_upwards [hψ_fst, hψ_snd, hae_m1, hae_m2] with x₂ h1 h2 h3 h4
    refine ⟨?_, ?_⟩
    · ext s hs; rw [Measure.fst_apply hs, ← Kernel.map_apply' _ measurable_fst _ hs, h1, h3]; rfl
    · ext s hs; rw [Measure.snd_apply hs, ← Kernel.map_apply' _ measurable_snd _ hs, h2, h4]; rfl
  have hbound₁ : TauCeti.transportCost c₁ μ.fst ν.fst ≤ cardinalFlowCost₁ c₁ g₁ := by
    calc TauCeti.transportCost c₁ μ.fst ν.fst
        = ∫⁻ _ : ℝ, TauCeti.transportCost c₁ μ.fst ν.fst ∂μ.snd := by
          rw [lintegral_const, measure_univ, mul_one]
      _ ≤ ∫⁻ x₂, ∫⁻ z, c₁ z ∂(ψ x₂) ∂μ.snd :=
          lintegral_mono_ae (hψ_coup.mono fun _ hc ↦ TauCeti.transportCost_le_lintegral hc c₁)
      _ = ∫⁻ p, c₁ p.2 ∂(μ.snd ⊗ₘ ψ) :=
          (Measure.lintegral_compProd (hc₁_cont.measurable.comp measurable_snd)).symm
      _ = cardinalFlowCost₁ c₁ g₁ := by
          rw [hdis₁]; dsimp [ρ₁]
          rw [lintegral_map (f := fun p : ℝ × (ℝ × ℝ) ↦ c₁ p.2)
            (hc₁_cont.measurable.comp measurable_snd) e₁.symm.measurable,
            cardinalFlowCost₁_apply]; rfl
  let ρ₂ : Measure (ℝ × (ℝ × ℝ)) := g₂.map e₂.symm
  have _ : IsProbabilityMeasure ρ₂ :=
    ⟨by rw [Measure.map_apply e₂.symm.measurable MeasurableSet.univ]; exact measure_univ⟩
  have hρ₂_fst : ρ₂.fst = ν.fst := by
    rw [Measure.fst, Measure.map_map measurable_fst e₂.symm.measurable]
    change g₂.map (Prod.fst ∘ Prod.snd) = ν.fst
    rw [← Measure.map_map measurable_fst measurable_snd, ← Measure.snd, hg.snd_eq]; rfl
  let φ : Kernel ℝ (ℝ × ℝ) := condLawFst ρ₂
  have hdis₂ : ν.fst ⊗ₘ φ = ρ₂ := by rw [← hρ₂_fst]; exact disintegration_fst ρ₂
  have hφ_fst : φ.map Prod.fst =ᵐ[ν.fst] Kernel.const ℝ (Measure.dirac (0 : ℝ)) := by
    have hcomp := compProd_condLawFst_map ρ₂ measurable_fst
    rw [hρ₂_fst] at hcomp
    have hprod_eq : ν.fst ⊗ₘ (φ.map Prod.fst) = ν.fst.prod (Measure.dirac (0 : ℝ)) := by
      rw [hcomp]; dsimp [ρ₂]
      rw [Measure.map_map (measurable_id.prodMap measurable_fst) e₂.symm.measurable]
      exact hmid.2
    have hae_const : (ν.fst.prod (Measure.dirac (0 : ℝ))).condKernel =ᵐ[ν.fst]
        Kernel.const ℝ (Measure.dirac (0 : ℝ)) := by
      rw [← condLawFst_def]; exact condLawFst_ae_eq_const_of_prod_dirac ν.fst (0 : ℝ)
    have hae_cond : φ.map Prod.fst =ᵐ[ν.fst]
        (ν.fst.prod (Measure.dirac (0 : ℝ))).condKernel := by
      let π₀ : Measure (ℝ × ℝ) := ν.fst.prod (Measure.dirac (0 : ℝ))
      have hc₀ : TauCeti.IsCoupling π₀ π₀.fst (Measure.dirac (0 : ℝ)) := ⟨rfl, Measure.snd_prod⟩
      have hf₀ : π₀.fst = ν.fst := Measure.fst_prod
      have hiff := hc₀.ae_eq_condKernel_iff_compProd_eq (φ.map Prod.fst)
      rw [hf₀] at hiff
      exact hiff.mpr hprod_eq
    exact hae_cond.trans hae_const
  have hφ_snd : φ.map Prod.snd =ᵐ[ν.fst] condLawFst ν := by
    rw [condLawFst_def]
    refine (({ fst_eq := rfl, snd_eq := rfl } :
        TauCeti.IsCoupling ν ν.fst ν.snd).ae_eq_condKernel_iff_compProd_eq
      (φ.map Prod.snd)).mpr ?_
    have hcomp := compProd_condLawFst_map ρ₂ measurable_snd
    rw [hρ₂_fst] at hcomp; rw [hcomp]; dsimp [ρ₂]
    rw [Measure.map_map (measurable_id.prodMap measurable_snd) e₂.symm.measurable]
    change g₂.map Prod.snd = ν
    rw [← Measure.snd, hg.snd_eq]
  have hae_φ : φ =ᵐ[ν.fst] MeasureTheory.Measure.quantileCouplingKernel
      (ProbabilityTheory.Kernel.const ℝ (Measure.dirac (0 : ℝ))) (condLawFst ν) := by
    filter_upwards [hφ_fst, hφ_snd] with y₁ h1 h2
    have hcoup : TauCeti.IsCoupling (φ y₁) (Measure.dirac (0 : ℝ)) (condLawFst ν y₁) :=
      ⟨by ext s hs; rw [Measure.fst_apply hs, ← Kernel.map_apply' _ measurable_fst _ hs, h1]; rfl,
       by ext s hs; rw [Measure.snd_apply hs, ← Kernel.map_apply' _ measurable_snd _ hs, h2]⟩
    rw [MeasureTheory.Measure.quantileCouplingKernel_apply, Kernel.const_apply,
      hcoup.eq_map_prodMk,
      ((Measure.dirac (0 : ℝ)).isCoupling_quantileCoupling (condLawFst ν y₁)).eq_map_prodMk]
  have hbound₂ :
      (∫⁻ y₁, TauCeti.transportCost c₁ (Measure.dirac (0 : ℝ)) (condLawFst ν y₁) ∂ν.fst) ≤
        cardinalFlowCost₂ c₁ g₂ := by
    have hae : ∀ᵐ y₁ ∂ν.fst,
        TauCeti.transportCost c₁ (Measure.dirac (0 : ℝ)) (condLawFst ν y₁) ≤
          ∫⁻ z, c₁ z ∂(φ y₁) := by
      filter_upwards [hae_φ] with y₁ hy₁
      rw [hy₁, MeasureTheory.Measure.quantileCouplingKernel_apply, Kernel.const_apply,
        (MeasureTheory.Measure.isOptimalCoupling_quantileCoupling_of_convex
          (Measure.dirac (0 : ℝ)) (condLawFst ν y₁) hh_strict.convexOn hh0 hh_nonneg).lintegral_eq]
    calc (∫⁻ y₁, TauCeti.transportCost c₁ (Measure.dirac (0 : ℝ)) (condLawFst ν y₁) ∂ν.fst)
        ≤ ∫⁻ y₁, ∫⁻ z, c₁ z ∂(φ y₁) ∂ν.fst := lintegral_mono_ae hae
      _ = ∫⁻ p, c₁ p.2 ∂(ν.fst ⊗ₘ φ) :=
          (Measure.lintegral_compProd (hc₁_cont.measurable.comp measurable_snd)).symm
      _ = cardinalFlowCost₂ c₁ g₂ := by
          rw [hdis₂]; dsimp [ρ₂]
          rw [lintegral_map (f := fun p : ℝ × (ℝ × ℝ) ↦ c₁ p.2)
            (hc₁_cont.measurable.comp measurable_snd) e₂.symm.measurable,
            cardinalFlowCost₂_apply]; rfl
  have hc1_eq : cardinalFlowCost₁ c₁ g₁ = TauCeti.transportCost c₁ μ.fst ν.fst := by
    refine le_antisymm ?_ hbound₁
    have hle : cardinalFlowCost₁ c₁ g₁ +
        (∫⁻ y₁, TauCeti.transportCost c₁ (Measure.dirac (0 : ℝ)) (condLawFst ν y₁) ∂ν.fst) ≤
        TauCeti.transportCost c₁ μ.fst ν.fst +
        (∫⁻ y₁, TauCeti.transportCost c₁ (Measure.dirac (0 : ℝ)) (condLawFst ν y₁) ∂ν.fst) := by
      calc cardinalFlowCost₁ c₁ g₁ +
              (∫⁻ y₁, TauCeti.transportCost c₁ (Measure.dirac (0 : ℝ)) (condLawFst ν y₁) ∂ν.fst)
          ≤ cardinalFlowCost₁ c₁ g₁ + cardinalFlowCost₂ c₁ g₂ := add_le_add_right hbound₂ _
        _ = cardinalFlowCost c₁ c₁ g₁ g₂ := (cardinalFlowCost_apply _ _ _ _).symm
        _ = TauCeti.transportCost c₁ μ.fst ν.fst +
              (∫⁻ y₁, TauCeti.transportCost c₁ (Measure.dirac (0 : ℝ)) (condLawFst ν y₁) ∂ν.fst) :=
            hopt_tot
    exact (ENNReal.add_le_add_iff_right h2_top).mp hle
  have hψ_ae_opt : ∀ᵐ x₂ ∂μ.snd, ψ x₂ = μ.fst.quantileCoupling ν.fst := by
    have hmeas_psi : Measurable fun x₂ : ℝ ↦ ∫⁻ z, c₁ z ∂(ψ x₂) := by
      have h1 : Measurable (Function.uncurry fun _ : ℝ ↦ c₁) :=
        hc₁_cont.measurable.comp measurable_snd
      exact h1.lintegral_kernel_prod_right
    have hint_eq : (∫⁻ x₂, ∫⁻ z, c₁ z ∂(ψ x₂) ∂μ.snd) =
        ∫⁻ _ : ℝ, TauCeti.transportCost c₁ μ.fst ν.fst ∂μ.snd := by
      calc (∫⁻ x₂, ∫⁻ z, c₁ z ∂(ψ x₂) ∂μ.snd)
          = ∫⁻ p, c₁ p.2 ∂(μ.snd ⊗ₘ ψ) :=
            (Measure.lintegral_compProd (hc₁_cont.measurable.comp measurable_snd)).symm
        _ = cardinalFlowCost₁ c₁ g₁ := by
            rw [hdis₁]; dsimp [ρ₁]
            rw [lintegral_map (f := fun p : ℝ × (ℝ × ℝ) ↦ c₁ p.2)
              (hc₁_cont.measurable.comp measurable_snd) e₁.symm.measurable,
              cardinalFlowCost₁_apply]; rfl
        _ = TauCeti.transportCost c₁ μ.fst ν.fst := hc1_eq
        _ = ∫⁻ _ : ℝ, TauCeti.transportCost c₁ μ.fst ν.fst ∂μ.snd := by
            rw [lintegral_const, measure_univ, mul_one]
    have hae_le : ∀ᵐ x₂ ∂μ.snd, TauCeti.transportCost c₁ μ.fst ν.fst ≤ ∫⁻ z, c₁ z ∂(ψ x₂) :=
      hψ_coup.mono fun _ hc ↦ TauCeti.transportCost_le_lintegral hc c₁
    have hdiff_zero :
        (∫⁻ x₂, (∫⁻ z, c₁ z ∂(ψ x₂) - TauCeti.transportCost c₁ μ.fst ν.fst) ∂μ.snd) = 0 := by
      rw [lintegral_sub measurable_const
          (by rw [lintegral_const, measure_univ, mul_one]; exact h1_top) hae_le,
        hint_eq, tsub_self]
    filter_upwards [(lintegral_eq_zero_iff (hmeas_psi.sub measurable_const)).mp hdiff_zero,
      hae_le, hψ_coup] with x₂ hsub hge hcoup
    exact MeasureTheory.Measure.eq_quantileCoupling_of_isOptimalCoupling_of_strictConvex
      hh_strict hh0 hh_nonneg h1_top ⟨hcoup, le_antisymm (tsub_eq_zero_iff_le.mp hsub) hge⟩
  have hg₁_eq : g₁ = axisOptimalFlow₁ μ ν := by
    have hcomp_eq : ρ₁ = μ.snd ⊗ₘ Kernel.const ℝ (μ.fst.quantileCoupling ν.fst) := by
      rw [← hdis₁]; exact Measure.compProd_congr hψ_ae_opt
    have hmap := congrArg (Measure.map e₁) hcomp_eq
    dsimp [ρ₁] at hmap
    rw [Measure.map_map e₁.measurable e₁.symm.measurable] at hmap
    simp only [MeasurableEquiv.self_comp_symm, Measure.map_id] at hmap
    have hprod_eq : (Measure.dirac (0 : ℝ)) ⊗ₘ Kernel.const ℝ (μ.fst.quantileCoupling ν.fst) =
        ((μ.fst.quantileCoupling ν.fst).prod (Measure.dirac (0 : ℝ))).map Prod.swap := by
      ext s hs
      rw [Measure.compProd_apply hs, Measure.map_apply measurable_swap hs,
        Measure.prod_apply_symm (hs.preimage measurable_swap)]
      simp only [lintegral_dirac, Kernel.const_apply]; rfl
    rw [hmap, hμ, hprod_eq, axisOptimalFlow₁_def, Measure.map_map e₁.measurable measurable_swap]
    rfl
  have hg₂_eq : g₂ = axisOptimalFlow₂ ν := by
    have hcomp_eq : ρ₂ = ν.fst ⊗ₘ MeasureTheory.Measure.quantileCouplingKernel
        (ProbabilityTheory.Kernel.const ℝ (Measure.dirac (0 : ℝ))) (condLawFst ν) := by
      rw [← hdis₂]; exact Measure.compProd_congr hae_φ
    have hmap := congrArg (Measure.map e₂) hcomp_eq
    dsimp [ρ₂] at hmap
    rw [Measure.map_map e₂.measurable e₂.symm.measurable] at hmap
    simp only [MeasurableEquiv.self_comp_symm, Measure.map_id] at hmap
    rw [axisOptimalFlow₂_def]
    exact hmap
  exact ⟨hg₁_eq, hg₂_eq⟩

/-- **Remark (`corpe.tex`, lines 662–664)**: when `μ.snd = Measure.dirac 0` and `h` is convex on
`[0, ∞)` with `h(0) = 0`, the Knothe–Rosenblatt plan `knotheRosenblattPlan μ ν` is an optimal
transport plan between `μ` and `ν` whose cardinal flow is
`(axisOptimalFlow₁ μ ν, axisOptimalFlow₂ ν)`. -/
theorem knotheRosenblattPlan_isOptimalCoupling
    (μ ν : Measure (ℝ × ℝ)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : μ.snd = Measure.dirac (0 : ℝ))
    {h : ℝ → ℝ} (hh_conv : ConvexOn ℝ (Set.Ici (0 : ℝ)) h) (hh0 : h 0 = 0)
    (hh_nonneg : ∀ t ≥ 0, 0 ≤ h t) :
    TauCeti.IsCoupling (knotheRosenblattPlan μ ν) μ ν ∧
      toCardinalFlow (knotheRosenblattPlan μ ν) =
        (axisOptimalFlow₁ μ ν, axisOptimalFlow₂ ν) ∧
      TauCeti.IsOptimalCoupling
        (separableCostOfReal (fun p : ℝ × ℝ ↦ h |p.1 - p.2|)
          (fun q : ℝ × ℝ ↦ h |q.1 - q.2|))
        (knotheRosenblattPlan μ ν) μ ν := by
  have hc_sep := isSeparableCost_separableCostOfReal
    (fun p : ℝ × ℝ ↦ h |p.1 - p.2|) (fun q : ℝ × ℝ ↦ h |q.1 - q.2|)
  have hc₁_cont : Continuous (fun p : ℝ × ℝ ↦ ENNReal.ofReal (h |p.1 - p.2|)) :=
    ENNReal.continuous_ofReal.comp (continuous_convex_abs_sub hh_conv hh0 hh_nonneg)
  have hopt := isOptimalCardinalFlow_axisOptimalFlow μ ν hμ hh_conv hh0 hh_nonneg
  rw [knotheRosenblattPlan_def]
  exact isOptimalCoupling_indepCondPlan hc_sep hc₁_cont.measurable hc₁_cont.measurable hopt

/-! ### Planar Quadratic-Cost Line Corollary and Rigid-Motion Repair
(`README.md#formalization-notes` §1) -/

/-- Measurable equivalence on `ℝ × ℝ` induced by an Euclidean plane isometry equivalence
`O : WithLp 2 (ℝ × ℝ) ≃ᵢ WithLp 2 (ℝ × ℝ)`. -/
def planeIsometryEquiv (O : WithLp 2 (ℝ × ℝ) ≃ᵢ WithLp 2 (ℝ × ℝ)) :
    (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) :=
  (((WithLp.homeomorphProd 2 ℝ ℝ).symm.trans O.toHomeomorph).trans
    (WithLp.homeomorphProd 2 ℝ ℝ)).toMeasurableEquiv

/-- Pointwise evaluation of `planeIsometryEquiv`. -/
@[simp, grind =]
theorem planeIsometryEquiv_apply (O : WithLp 2 (ℝ × ℝ) ≃ᵢ WithLp 2 (ℝ × ℝ)) (p : ℝ × ℝ) :
    planeIsometryEquiv O p = WithLp.ofLp (O (WithLp.toLp 2 p)) := by
  unfold planeIsometryEquiv; rfl

/-- Inverse evaluation of `planeIsometryEquiv`. -/
@[simp, grind =]
theorem planeIsometryEquiv_symm_apply (O : WithLp 2 (ℝ × ℝ) ≃ᵢ WithLp 2 (ℝ × ℝ)) (p : ℝ × ℝ) :
    (planeIsometryEquiv O).symm p = WithLp.ofLp (O.symm (WithLp.toLp 2 p)) := by
  unfold planeIsometryEquiv; rfl

/-- Squared Euclidean distance invariance under `planeIsometryEquiv`. -/
theorem planeIsometryEquiv_dist_sq_eq (O : WithLp 2 (ℝ × ℝ) ≃ᵢ WithLp 2 (ℝ × ℝ))
    (x y : ℝ × ℝ) :
    ((planeIsometryEquiv O x).1 - (planeIsometryEquiv O y).1) ^ 2 +
        ((planeIsometryEquiv O x).2 - (planeIsometryEquiv O y).2) ^ 2 =
      (x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2 := by
  have hdist := O.dist_eq (WithLp.toLp 2 x) (WithLp.toLp 2 y)
  rw [WithLp.prod_dist_eq_of_L2, WithLp.prod_dist_eq_of_L2] at hdist
  have hsq := congrArg (fun t : ℝ ↦ t ^ 2) hdist
  dsimp at hsq
  rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)] at hsq
  simpa [Real.dist_eq, sq_abs] using hsq

/-- **Counterexample 1 (`README.md#formalization-notes`, Section 1)**: no linear map (and hence no
linear rotation)
on `ℝ × ℝ` maps `{x₂ = 0}` onto the shifted line `{0 * x₁ + 1 * x₂ = 1}`. -/
theorem no_linearMap_image_axis_eq_shiftedLine :
    ¬ ∃ T : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ),
      T '' {p : ℝ × ℝ | p.2 = 0} = {p : ℝ × ℝ | 0 * p.1 + 1 * p.2 = 1} := by
  rintro ⟨T, hT⟩
  have hmem : ((0 : ℝ), (0 : ℝ)) ∈ {p : ℝ × ℝ | 0 * p.1 + 1 * p.2 = 1} := by
    rw [← hT]
    refine ⟨((0 : ℝ), (0 : ℝ)), rfl, ?_⟩
    exact map_zero T
  have hzero : 0 * (0 : ℝ) + 1 * (0 : ℝ) = 1 := hmem
  norm_num at hzero

/-- **Counterexample 2 (`README.md#formalization-notes`, Section 1)**: for `(a, b, q) = (0, 0, 0)`,
no Euclidean
plane isometry maps `{x₂ = 0}` onto `{0 * x₁ + 0 * x₂ = 0} = ℝ²`. -/
theorem no_isometry_image_axis_eq_univ :
    ¬ ∃ O : WithLp 2 (ℝ × ℝ) ≃ᵢ WithLp 2 (ℝ × ℝ),
      (fun p : ℝ × ℝ ↦ WithLp.ofLp (O (WithLp.toLp 2 p))) '' {p : ℝ × ℝ | p.2 = 0} =
        {p : ℝ × ℝ | 0 * p.1 + 0 * p.2 = 0} := by
  rintro ⟨O, hO⟩
  have hmem : WithLp.ofLp (O (WithLp.toLp 2 ((0 : ℝ), (1 : ℝ)))) ∈
      {p : ℝ × ℝ | 0 * p.1 + 0 * p.2 = 0} := by simp
  rw [← hO] at hmem
  obtain ⟨p, hp0, hp_eq⟩ := hmem
  have hp_pair : p = ((0 : ℝ), (1 : ℝ)) :=
    congrArg WithLp.ofLp (O.injective (congrArg (WithLp.toLp 2) hp_eq))
  rw [hp_pair] at hp0; norm_num at hp0

/-- **Rigid-motion existence (`README.md#formalization-notes`, Section 1)**: for every
non-degenerate normal vector
`(a, b) ≠ (0, 0)` and offset `q : ℝ`, there exists an orientation-preserving Euclidean isometry
`O : WithLp 2 (ℝ × ℝ) ≃ᵢ WithLp 2 (ℝ × ℝ)` mapping `{x₂ = 0}` onto `{a * x₁ + b * x₂ = q}`. -/
theorem exists_isometryEquiv_image_axis_eq_line {a b q : ℝ} (hab : (a, b) ≠ (0, 0)) :
    ∃ O : WithLp 2 (ℝ × ℝ) ≃ᵢ WithLp 2 (ℝ × ℝ),
      (fun p : ℝ × ℝ ↦ WithLp.ofLp (O (WithLp.toLp 2 p))) '' {p : ℝ × ℝ | p.2 = 0} =
        {p : ℝ × ℝ | a * p.1 + b * p.2 = q} := by
  have hab_sq : 0 < a ^ 2 + b ^ 2 := by
    by_cases ha : a = 0
    · have hb : b ≠ 0 := fun hb ↦ hab (Prod.ext ha hb); positivity
    · positivity
  set r : ℝ := Real.sqrt (a ^ 2 + b ^ 2)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hab_sq
  have hr_ne : r ≠ 0 := hr_pos.ne'
  have hr_sq : r ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt hab_sq.le
  let fwd : ℝ × ℝ → ℝ × ℝ := fun u ↦
    ((q * a / r - b * u.1 - a * u.2) / r, (q * b / r + a * u.1 - b * u.2) / r)
  let inv : ℝ × ℝ → ℝ × ℝ := fun x ↦
    ((a * x.2 - b * x.1) / r, (q - (a * x.1 + b * x.2)) / r)
  have hleft : ∀ u : ℝ × ℝ, inv (fwd u) = u := by
    rintro ⟨u₁, u₂⟩
    dsimp [fwd, inv]
    ext
    · field_simp
      calc a * (q * b + a * r * u₁ - b * r * u₂) - b * (a * q - b * r * u₁ - a * r * u₂)
          = (a ^ 2 + b ^ 2) * r * u₁ := by ring
        _ = r ^ 2 * r * u₁ := by rw [hr_sq]
        _ = r ^ 3 * u₁ := by ring
    · field_simp
      calc q * r ^ 2 - (a * (q * a - r * b * u₁ - a * r * u₂) +
              b * (q * b + a * r * u₁ - r * b * u₂))
          = q * r ^ 2 - q * (a ^ 2 + b ^ 2) + (a ^ 2 + b ^ 2) * r * u₂ := by ring
        _ = q * r ^ 2 - q * r ^ 2 + r ^ 2 * r * u₂ := by rw [hr_sq]
        _ = r ^ 3 * u₂ := by ring
  have hright : ∀ x : ℝ × ℝ, fwd (inv x) = x := by
    rintro ⟨x₁, x₂⟩
    dsimp [fwd, inv]
    ext
    · field_simp
      calc q * a - b * (a * x₂ - b * x₁) - a * (q - (a * x₁ + b * x₂))
          = (a ^ 2 + b ^ 2) * x₁ := by ring
        _ = r ^ 2 * x₁ := by rw [hr_sq]
    · field_simp
      calc q * b + a * (a * x₂ - b * x₁) - b * (q - (a * x₁ + b * x₂))
          = (a ^ 2 + b ^ 2) * x₂ := by ring
        _ = r ^ 2 * x₂ := by rw [hr_sq]
  let O_equiv : WithLp 2 (ℝ × ℝ) ≃ WithLp 2 (ℝ × ℝ) :=
    { toFun := fun u ↦ WithLp.toLp 2 (fwd (WithLp.ofLp u))
      invFun := fun x ↦ WithLp.toLp 2 (inv (WithLp.ofLp x))
      left_inv := fun u ↦ congrArg (WithLp.toLp 2) (hleft (WithLp.ofLp u))
      right_inv := fun x ↦ congrArg (WithLp.toLp 2) (hright (WithLp.ofLp x)) }
  have hdist : ∀ u v : WithLp 2 (ℝ × ℝ), dist (O_equiv u) (O_equiv v) = dist u v := by
    intro u v
    rw [WithLp.prod_dist_eq_of_L2, WithLp.prod_dist_eq_of_L2]
    congr 1
    simp only [Real.dist_eq, sq_abs]
    change ((fwd (WithLp.ofLp u)).1 - (fwd (WithLp.ofLp v)).1) ^ 2 +
        ((fwd (WithLp.ofLp u)).2 - (fwd (WithLp.ofLp v)).2) ^ 2 =
      ((WithLp.ofLp u).1 - (WithLp.ofLp v).1) ^ 2 +
        ((WithLp.ofLp u).2 - (WithLp.ofLp v).2) ^ 2
    dsimp [fwd]; field_simp
    nlinarith [hr_sq]
  let O : WithLp 2 (ℝ × ℝ) ≃ᵢ WithLp 2 (ℝ × ℝ) :=
    { O_equiv with isometry_toFun := Isometry.of_dist_eq hdist }
  refine ⟨O, ?_⟩
  ext ⟨x₁, x₂⟩
  simp only [Set.mem_image, Set.mem_ofPred_eq, O, O_equiv]
  constructor
  · rintro ⟨⟨u₁, u₂⟩, rfl : u₂ = 0, heq⟩
    have hx₁ : (fwd (u₁, 0)).1 = x₁ := congrArg Prod.fst heq
    have hx₂ : (fwd (u₁, 0)).2 = x₂ := congrArg Prod.snd heq
    rw [← hx₁, ← hx₂]
    dsimp [fwd]; field_simp
    calc a * (a * q - r * b * u₁ - a * r * 0) + b * (q * b + a * r * u₁ - r * b * 0)
        = q * (a ^ 2 + b ^ 2) := by ring
      _ = q * r ^ 2 := by rw [hr_sq]
  · intro hline
    refine ⟨inv (x₁, x₂), ?_, hright (x₁, x₂)⟩
    dsimp [inv]; rw [hline, sub_self, zero_div]

/-- **Sharp Affine-Line Corollary (`corpe.tex`, lines 681–687, `README.md#formalization-notes`,
Section 1)**: if
`μ` is concentrated on an affine line `{a * x₁ + b * x₂ = q}` with `(a, b) ≠ (0, 0)` and
`O : WithLp 2 (ℝ × ℝ) ≃ᵢ WithLp 2 (ℝ × ℝ)` sends `{x₂ = 0}` onto `{a * x₁ + b * x₂ = q}`, then
for the squared Euclidean cost `cSq((x₁, x₂), (y₁, y₂)) = (x₁ - y₁)² + (x₂ - y₂)²`:
1. `(μ.map (planeIsometryEquiv O).symm)` is concentrated on `{x₂ = 0}`;
2. `W_{cSq}((O⁻¹)_# μ, (O⁻¹)_# ν) = W_{cSq}(μ, ν)`;
3. pushing forward any optimal coupling `π` of `(O⁻¹)_# μ` and `(O⁻¹)_# ν` under `(O, O)` gives
   an optimal coupling of `μ` and `ν`;
4. in particular, `(knotheRosenblattPlan ((O⁻¹)_# μ) ((O⁻¹)_# ν)).map (Prod.map O O)` is an
   optimal coupling of `μ` and `ν` for `cSq`. -/
theorem isOptimalCoupling_map_isometryEquiv_of_supported_on_line
    (μ ν : Measure (ℝ × ℝ)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {a b q : ℝ} (hab : (a, b) ≠ (0, 0))
    (hμ : μ {p : ℝ × ℝ | a * p.1 + b * p.2 = q} = 1)
    (O : WithLp 2 (ℝ × ℝ) ≃ᵢ WithLp 2 (ℝ × ℝ))
    (hO : (fun p : ℝ × ℝ ↦ WithLp.ofLp (O (WithLp.toLp 2 p))) '' {p : ℝ × ℝ | p.2 = 0} =
      {p : ℝ × ℝ | a * p.1 + b * p.2 = q}) :
    let O₀ := planeIsometryEquiv O
    let cSq : (ℝ × ℝ) × (ℝ × ℝ) → ℝ≥0∞ :=
      fun z ↦ ENNReal.ofReal ((z.1.1 - z.2.1) ^ 2 + (z.1.2 - z.2.2) ^ 2)
    (μ.map O₀.symm) {p : ℝ × ℝ | p.2 = 0} = 1 ∧
      TauCeti.transportCost cSq (μ.map O₀.symm) (ν.map O₀.symm) =
        TauCeti.transportCost cSq μ ν ∧
      (∀ π : Measure ((ℝ × ℝ) × (ℝ × ℝ)),
        TauCeti.IsOptimalCoupling cSq π (μ.map O₀.symm) (ν.map O₀.symm) →
          TauCeti.IsOptimalCoupling cSq (π.map (Prod.map O₀ O₀)) μ ν) ∧
      TauCeti.IsOptimalCoupling cSq
        ((knotheRosenblattPlan (μ.map O₀.symm) (ν.map O₀.symm)).map (Prod.map O₀ O₀)) μ ν := by
  have _ := hab
  intro O₀ cSq
  have hpre : O₀.symm ⁻¹' {p : ℝ × ℝ | p.2 = 0} = {p : ℝ × ℝ | a * p.1 + b * p.2 = q} := by
    rw [← hO]; ext p; simp only [Set.mem_preimage, Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · intro hp; exact ⟨O₀.symm p, hp, O₀.apply_symm_apply p⟩
    · rintro ⟨u, hu, rfl⟩; rw [← planeIsometryEquiv_apply, O₀.symm_apply_apply]; exact hu
  have haxis : (μ.map O₀.symm) {p : ℝ × ℝ | p.2 = 0} = 1 := by
    rw [Measure.map_apply O₀.symm.measurable (measurableSet_eq_fun measurable_snd measurable_const),
      hpre, hμ]
  have hinv_symm : ∀ z : (ℝ × ℝ) × (ℝ × ℝ), cSq (O₀.symm z.1, O₀.symm z.2) = cSq z := by
    intro z; dsimp [cSq]; congr 1
    have h1 := planeIsometryEquiv_dist_sq_eq O (O₀.symm z.1) (O₀.symm z.2)
    simpa [O₀] using h1.symm
  have hinv_fwd : ∀ z : (ℝ × ℝ) × (ℝ × ℝ), cSq (O₀ z.1, O₀ z.2) = cSq z := by
    intro z; dsimp [cSq]; congr 1; exact planeIsometryEquiv_dist_sq_eq O z.1 z.2
  have hcost_eq : TauCeti.transportCost cSq (μ.map O₀.symm) (ν.map O₀.symm) =
      TauCeti.transportCost cSq μ ν := by
    rw [← TauCeti.transportCost_comp_prodMap O₀.symm O₀.symm μ ν]; congr 1; exact funext hinv_symm
  have hpush_opt : ∀ π : Measure ((ℝ × ℝ) × (ℝ × ℝ)),
      TauCeti.IsOptimalCoupling cSq π (μ.map O₀.symm) (ν.map O₀.symm) →
        TauCeti.IsOptimalCoupling cSq (π.map (Prod.map O₀ O₀)) μ ν := by
    intro π hπ
    have hπ' : TauCeti.IsOptimalCoupling (fun z ↦ cSq (O₀ z.1, O₀ z.2)) π
        (μ.map O₀.symm) (ν.map O₀.symm) := by
      have hfun : (fun z : (ℝ × ℝ) × (ℝ × ℝ) ↦ cSq (O₀ z.1, O₀ z.2)) = cSq := funext hinv_fwd
      rwa [hfun]
    have hm := hπ'.map O₀ O₀
    have hμ_back : (μ.map O₀.symm).map O₀ = μ := by
      rw [Measure.map_map O₀.measurable O₀.symm.measurable]; simp
    have hν_back : (ν.map O₀.symm).map O₀ = ν := by
      rw [Measure.map_map O₀.measurable O₀.symm.measurable]; simp
    rwa [hμ_back, hν_back] at hm
  have _ : IsProbabilityMeasure (μ.map O₀.symm) :=
    ⟨by rw [Measure.map_apply O₀.symm.measurable MeasurableSet.univ]; exact measure_univ⟩
  have _ : IsProbabilityMeasure (ν.map O₀.symm) :=
    ⟨by rw [Measure.map_apply O₀.symm.measurable MeasurableSet.univ]; exact measure_univ⟩
  have hcSq_sep : cSq = separableCostOfReal
      (fun p : ℝ × ℝ ↦ (|p.1 - p.2|) ^ 2) (fun q : ℝ × ℝ ↦ (|q.1 - q.2|) ^ 2) := by
    ext z
    rw [separableCostOfReal_def]
    dsimp [cSq]
    rw [ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _), ← sq_abs (z.1.1 - z.2.1),
      ← sq_abs (z.1.2 - z.2.2)]
  have hkr := (knotheRosenblattPlan_isOptimalCoupling (μ.map O₀.symm) (ν.map O₀.symm)
    ((snd_eq_dirac_zero_iff_measure_eq_one (μ.map O₀.symm)).mpr haxis)
    (convexOn_pow 2) (by norm_num) (fun t _ ↦ sq_nonneg t)).2.2
  rw [← hcSq_sep] at hkr
  exact ⟨haxis, hcost_eq, hpush_opt, hpush_opt _ hkr⟩

end EuclideanPlanarTransport

end Papers.arxiv_2105_07278
