module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Bokalo, O. Sus, "Optimal Control
   Problems for Evolutionary Variational Inequalities with Volterra type Operators",
   arXiv:2105.08249, https://arxiv.org/abs/2105.08249. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Module.DoubleDual
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Papers.arxiv_2105_08249.Defs

import PaperLib.Analysis.Variational.DirectMethod
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Analysis.Normed.Lp.Diagonal.Basic
import TauCeti.Probability.Density

/-!
# Weighted Control Space API and Infinite-Dimensional Evolution Triple Realization

Establishes the analytic properties of the weighted control Hilbert space
`U = L^2_ω(0, T; H*)` from Section 4 of M. Bokalo and O. Sus, *Optimal Control Problems for
Evolutionary Variational Inequalities with Volterra type Operators* (`arXiv:2105.08249`), and
constructs a concrete infinite-dimensional separable reflexive evolution triple `ℓ²(ℕ) ↪ ℓ²(ℕ)`
together with a proper coercive convex obstacle potential for every exponent `p ≥ 2`, all proved
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2105_08249.weightedControlMeasure_absolutelyContinuous`,
  `Papers.arxiv_2105_08249.volume_restrict_absolutelyContinuous_weightedControlMeasure`,
  `Papers.arxiv_2105_08249.aestronglyMeasurable_weightedControlMeasure_iff`,
  `Papers.arxiv_2105_08249.ae_eq_weightedControlMeasure_iff`: mutual absolute continuity of the
  weighted control measure `ω(t) dt` and Lebesgue measure on `(0, T)`.
* `Papers.arxiv_2105_08249.weightedControlSpace_integrableOn_inner`,
  `Papers.arxiv_2105_08249.weightedControlSpace_integrableOn_norm_sq`,
  `Papers.arxiv_2105_08249.weightedControlSpace_inner_eq_integral`,
  `Papers.arxiv_2105_08249.weightedControlSpace_norm_sq_eq_integral`,
  `Papers.arxiv_2105_08249.weightedControlSpace_norm_eq_sqrt_integral`: weighted integral
  formulas for the inner product and norm on `WeightedControlSpace H_ctrl T ω`.
* `Papers.arxiv_2105_08249.memLp_compact_subset_of_memLp_weightedControlMeasure`,
  `Papers.arxiv_2105_08249.weightedControlSpace_memLp_compact_subset`,
  `Papers.arxiv_2105_08249.memLp_weightedControlMeasure_iff`,
  `Papers.arxiv_2105_08249.memLp_weightedControlMeasure_iff_integrableOn`,
  `Papers.arxiv_2105_08249.memLp_weightedControlMeasure_iff_locallyMemLp`: local `L^2`
  regularity and exact membership characterization of `U`.
* `Papers.arxiv_2105_08249.diagCompactEmbedding`,
  `Papers.arxiv_2105_08249.isEvolutionTriple_diagCompactEmbedding`,
  `Papers.arxiv_2105_08249.separableSpace_lpTwoNat`,
  `Papers.arxiv_2105_08249.surjective_inclusionInDoubleDual_lpTwoNat`,
  `Papers.arxiv_2105_08249.not_finiteDimensional_lpTwoNat`: infinite-dimensional separable
  reflexive Hilbert evolution triple `(ℓ²(ℕ), ℓ²(ℕ), diagCompactEmbedding)`.
* `Papers.arxiv_2105_08249.lpTwoNonnegCone`,
  `Papers.arxiv_2105_08249.lpTwoObstaclePotential`,
  `Papers.arxiv_2105_08249.isConvexPotential_lpTwoObstaclePotential`,
  `Papers.arxiv_2105_08249.isLscPotential_lpTwoObstaclePotential`,
  `Papers.arxiv_2105_08249.isCoercivePotential_lpTwoObstaclePotential`: proper coercive convex
  lower semicontinuous obstacle potential on `ℓ²(ℕ)` for every `p ≥ 2`.

## Source correspondence

* Section 4 (`U`, `(u₁, u₂)_U`, `‖u‖_U`): `weightedControlSpace_inner_eq_integral`,
  `weightedControlSpace_norm_sq_eq_integral`, `weightedControlSpace_norm_eq_sqrt_integral`,
  `weightedControlSpace_memLp_compact_subset`, `memLp_weightedControlMeasure_iff_locallyMemLp`.
* Sections 2–3 (`\label{8I_vhv}`, `(𝒜₁)`–`(𝒜₃)`): `isEvolutionTriple_diagCompactEmbedding`,
  `not_finiteDimensional_lpTwoNat`, `isConvexPotential_lpTwoObstaclePotential`,
  `isLscPotential_lpTwoObstaclePotential`, `isCoercivePotential_lpTwoObstaclePotential`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace Topology
open scoped ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2105_08249

/-! ### Part 1: Weighted Control Hilbert Space API -/

section WeightedControlMeasure

/-- The weighted control measure `ω(t) dt` on `(0, T)` is absolutely continuous with respect to
Lebesgue measure restricted to `(0, T)`. -/
theorem weightedControlMeasure_absolutelyContinuous (T : ℝ) (ω : ℝ → ℝ) :
    weightedControlMeasure T ω ≪ volume.restrict (Ioo (0 : ℝ) T) := by
  rw [weightedControlMeasure_def]
  exact withDensity_absolutelyContinuous _ _

/-- When `ω` is continuous and strictly positive on `(0, T)`, Lebesgue measure restricted to
`(0, T)` is absolutely continuous with respect to the weighted control measure `ω(t) dt`. -/
theorem volume_restrict_absolutelyContinuous_weightedControlMeasure {T : ℝ} {ω : ℝ → ℝ}
    (hω_cont : ContinuousOn ω (Ioo (0 : ℝ) T))
    (hω_pos : ∀ t ∈ Ioo (0 : ℝ) T, 0 < ω t) :
    volume.restrict (Ioo (0 : ℝ) T) ≪ weightedControlMeasure T ω := by
  refine Measure.AbsolutelyContinuous.mk fun s hs hs0 ↦ ?_
  rw [weightedControlMeasure_def, withDensity_apply _ hs] at hs0
  have hf_ae : AEMeasurable (fun t ↦ ENNReal.ofReal (ω t))
      ((volume.restrict (Ioo (0 : ℝ) T)).restrict s) :=
    (hω_cont.aemeasurable measurableSet_Ioo).ennreal_ofReal.restrict
  have hzero : (fun t ↦ ENNReal.ofReal (ω t)) =ᵐ[(volume.restrict (Ioo (0 : ℝ) T)).restrict s]
      0 :=
    (lintegral_eq_zero_iff' hf_ae).mp hs0
  have hpos : ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) T)).restrict s,
      ENNReal.ofReal (ω t) ≠ 0 := by
    filter_upwards [ae_restrict_of_ae (ae_restrict_mem measurableSet_Ioo)] with t ht
    exact (ENNReal.ofReal_pos.mpr (hω_pos t ht)).ne'
  have hfalse : ∀ᵐ _t ∂(volume.restrict (Ioo (0 : ℝ) T)).restrict s, False := by
    filter_upwards [hzero, hpos] with t ht0 htne
    exact htne ht0
  have hzero_univ : ((volume.restrict (Ioo (0 : ℝ) T)).restrict s) univ = 0 := by
    simpa only [ae_iff, not_false_eq_true, ofPred_true] using hfalse
  rwa [Measure.restrict_apply_univ] at hzero_univ

/-- For a continuous strictly positive weight `ω` on `(0, T)`, a.e. strong measurability with
respect to `weightedControlMeasure T ω` is equivalent to a.e. strong measurability with respect to
Lebesgue measure on `(0, T)`. -/
theorem aestronglyMeasurable_weightedControlMeasure_iff {E : Type*} [TopologicalSpace E]
    {T : ℝ} {ω : ℝ → ℝ} (hω_cont : ContinuousOn ω (Ioo (0 : ℝ) T))
    (hω_pos : ∀ t ∈ Ioo (0 : ℝ) T, 0 < ω t) {u : ℝ → E} :
    AEStronglyMeasurable u (weightedControlMeasure T ω) ↔
      AEStronglyMeasurable u (volume.restrict (Ioo (0 : ℝ) T)) :=
  ⟨fun h ↦ h.mono_ac (volume_restrict_absolutelyContinuous_weightedControlMeasure hω_cont hω_pos),
    fun h ↦ h.mono_ac (weightedControlMeasure_absolutelyContinuous T ω)⟩

/-- For a continuous strictly positive weight `ω` on `(0, T)`, a.e. equality with respect to
`weightedControlMeasure T ω` coincides with a.e. equality with respect to Lebesgue measure on
`(0, T)`. -/
theorem ae_eq_weightedControlMeasure_iff {E : Type*} {T : ℝ} {ω : ℝ → ℝ}
    (hω_cont : ContinuousOn ω (Ioo (0 : ℝ) T))
    (hω_pos : ∀ t ∈ Ioo (0 : ℝ) T, 0 < ω t) {u₁ u₂ : ℝ → E} :
    u₁ =ᵐ[weightedControlMeasure T ω] u₂ ↔
      u₁ =ᵐ[volume.restrict (Ioo (0 : ℝ) T)] u₂ :=
  ⟨fun h ↦ (volume_restrict_absolutelyContinuous_weightedControlMeasure hω_cont hω_pos).ae_eq h,
    fun h ↦ (weightedControlMeasure_absolutelyContinuous T ω).ae_eq h⟩

end WeightedControlMeasure

section WeightedControlIntegrals

private lemma lp_two_norm_sq_eq_integral {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] (u : Lp E 2 μ) :
    ‖u‖ ^ 2 = ∫ a, ‖u a‖ ^ 2 ∂μ := by
  have h_two : (2 : ℝ≥0∞).toReal = 2 := by simp
  have h1 : ‖u‖ ^ 2 = ENNReal.toReal (∫⁻ a, ‖u a‖ₑ ^ (2 : ℝ) ∂μ) := by
    rw [Lp.norm_def, ← ENNReal.toReal_pow,
      ENNReal.toReal_eq_toReal_iff' (ENNReal.pow_ne_top (Lp.eLpNorm_ne_top u)) _]
    · rw [← ENNReal.rpow_natCast,
        eLpNorm_eq_eLpNorm' two_ne_zero ENNReal.ofNat_ne_top (Lp.aestronglyMeasurable u),
        eLpNorm', ← ENNReal.rpow_mul, one_div, h_two]
      norm_num
    · have hlt : eLpNorm u 2 μ < ⊤ := Lp.eLpNorm_lt_top u
      rw [eLpNorm_eq_eLpNorm' two_ne_zero ENNReal.ofNat_ne_top (Lp.aestronglyMeasurable u),
        eLpNorm', h_two] at hlt
      exact (ENNReal.rpow_lt_top_iff_of_pos (by norm_num : (0 : ℝ) < 1 / 2)).mp hlt |>.ne
  rw [h1, integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _)
    (((Lp.aestronglyMeasurable u).norm.pow 2))]
  congr 1
  refine lintegral_congr fun a ↦ ?_
  rw [← Real.rpow_natCast _ 2, ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num),
    ofReal_norm]
  norm_cast

private lemma omega_ae_nonneg {T : ℝ} {ω : ℝ → ℝ}
    (hω_nn : ∀ t ∈ Ioo (0 : ℝ) T, 0 ≤ ω t) :
    0 ≤ᵐ[volume.restrict (Ioo (0 : ℝ) T)] ω :=
  (ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ hω_nn t ht

/-- For any two controls in `WeightedControlSpace H_ctrl T ω` with continuous nonnegative weight
`ω` on `(0, T)`, the weighted pointwise inner product `t ↦ ω t * ⟪u₁ t, u₂ t⟫_ℝ` is integrable on
`(0, T)`. -/
theorem weightedControlSpace_integrableOn_inner {H_ctrl : Type*}
    [NormedAddCommGroup H_ctrl] [InnerProductSpace ℝ H_ctrl]
    {T : ℝ} {ω : ℝ → ℝ} (hω_cont : ContinuousOn ω (Ioo (0 : ℝ) T))
    (hω_nn : ∀ t ∈ Ioo (0 : ℝ) T, 0 ≤ ω t)
    (u₁ u₂ : WeightedControlSpace H_ctrl T ω) :
    IntegrableOn (fun t ↦ ω t * ⟪u₁ t, u₂ t⟫_ℝ) (Ioo (0 : ℝ) T) volume := by
  let f : ℝ → ℝ := fun t ↦ ⟪u₁ t, u₂ t⟫_ℝ
  have hint : Integrable f (weightedControlMeasure T ω) := L2.integrable_inner u₁ u₂
  rw [weightedControlMeasure_def,
    TauCeti.Probability.integrable_withDensity_ofReal_iff
      (hω_cont.aemeasurable measurableSet_Ioo) (omega_ae_nonneg hω_nn)] at hint
  simpa only [IntegrableOn, f, smul_eq_mul] using hint

/-- For any control in `WeightedControlSpace H_ctrl T ω` with continuous nonnegative weight `ω` on
`(0, T)`, the weighted squared norm `t ↦ ω t * ‖u t‖ ^ 2` is integrable on `(0, T)`. -/
theorem weightedControlSpace_integrableOn_norm_sq {H_ctrl : Type*}
    [NormedAddCommGroup H_ctrl] {T : ℝ} {ω : ℝ → ℝ}
    (hω_cont : ContinuousOn ω (Ioo (0 : ℝ) T))
    (hω_nn : ∀ t ∈ Ioo (0 : ℝ) T, 0 ≤ ω t)
    (u : WeightedControlSpace H_ctrl T ω) :
    IntegrableOn (fun t ↦ ω t * ‖u t‖ ^ 2) (Ioo (0 : ℝ) T) volume := by
  let f : ℝ → ℝ := fun t ↦ ‖u t‖ ^ 2
  have hint : Integrable f (weightedControlMeasure T ω) := by
    have h2 := (Lp.memLp u).integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
    simpa [f] using h2
  rw [weightedControlMeasure_def,
    TauCeti.Probability.integrable_withDensity_ofReal_iff
      (hω_cont.aemeasurable measurableSet_Ioo) (omega_ae_nonneg hω_nn)] at hint
  simpa only [IntegrableOn, f, smul_eq_mul] using hint

/-- The Hilbert inner product on `WeightedControlSpace H_ctrl T ω` equals the weighted Bochner
integral `∫ t in Ioo 0 T, ω t * ⟪u₁ t, u₂ t⟫_ℝ` for any continuous nonnegative weight `ω` on
`(0, T)`. -/
theorem weightedControlSpace_inner_eq_integral {H_ctrl : Type*}
    [NormedAddCommGroup H_ctrl] [InnerProductSpace ℝ H_ctrl]
    {T : ℝ} {ω : ℝ → ℝ} (hω_cont : ContinuousOn ω (Ioo (0 : ℝ) T))
    (hω_nn : ∀ t ∈ Ioo (0 : ℝ) T, 0 ≤ ω t)
    (u₁ u₂ : WeightedControlSpace H_ctrl T ω) :
    ⟪u₁, u₂⟫_ℝ = ∫ t in Ioo (0 : ℝ) T, ω t * ⟪u₁ t, u₂ t⟫_ℝ := by
  let f : ℝ → ℝ := fun t ↦ ⟪u₁ t, u₂ t⟫_ℝ
  calc ⟪u₁, u₂⟫_ℝ
      = ∫ t, f t ∂weightedControlMeasure T ω := L2.inner_def u₁ u₂
    _ = ∫ t in Ioo (0 : ℝ) T, ω t * f t := by
        rw [weightedControlMeasure_def,
          TauCeti.Probability.integral_withDensity_ofReal
            (hω_cont.aemeasurable measurableSet_Ioo) (omega_ae_nonneg hω_nn)]
        simp only [smul_eq_mul]

/-- The squared norm on `WeightedControlSpace H_ctrl T ω` equals the weighted integral
`∫ t in Ioo 0 T, ω t * ‖u t‖ ^ 2` for any continuous nonnegative weight `ω` on `(0, T)`. -/
theorem weightedControlSpace_norm_sq_eq_integral {H_ctrl : Type*}
    [NormedAddCommGroup H_ctrl] {T : ℝ} {ω : ℝ → ℝ}
    (hω_cont : ContinuousOn ω (Ioo (0 : ℝ) T))
    (hω_nn : ∀ t ∈ Ioo (0 : ℝ) T, 0 ≤ ω t)
    (u : WeightedControlSpace H_ctrl T ω) :
    ‖u‖ ^ 2 = ∫ t in Ioo (0 : ℝ) T, ω t * ‖u t‖ ^ 2 := by
  let f : ℝ → ℝ := fun t ↦ ‖u t‖ ^ 2
  calc ‖u‖ ^ 2
      = ∫ t, f t ∂weightedControlMeasure T ω := lp_two_norm_sq_eq_integral u
    _ = ∫ t in Ioo (0 : ℝ) T, ω t * f t := by
        rw [weightedControlMeasure_def,
          TauCeti.Probability.integral_withDensity_ofReal
            (hω_cont.aemeasurable measurableSet_Ioo) (omega_ae_nonneg hω_nn)]
        simp only [smul_eq_mul]

/-- The norm on `WeightedControlSpace H_ctrl T ω` equals the square root of the weighted integral
`∫ t in Ioo 0 T, ω t * ‖u t‖ ^ 2` for any continuous nonnegative weight `ω` on `(0, T)`. -/
theorem weightedControlSpace_norm_eq_sqrt_integral {H_ctrl : Type*}
    [NormedAddCommGroup H_ctrl] {T : ℝ} {ω : ℝ → ℝ}
    (hω_cont : ContinuousOn ω (Ioo (0 : ℝ) T))
    (hω_nn : ∀ t ∈ Ioo (0 : ℝ) T, 0 ≤ ω t)
    (u : WeightedControlSpace H_ctrl T ω) :
    ‖u‖ = Real.sqrt (∫ t in Ioo (0 : ℝ) T, ω t * ‖u t‖ ^ 2) := by
  rw [← weightedControlSpace_norm_sq_eq_integral hω_cont hω_nn u, Real.sqrt_sq (norm_nonneg u)]

end WeightedControlIntegrals

section WeightedControlLocalLp

/-- Any function in `L^2(weightedControlMeasure T ω)` for a continuous strictly positive weight
`ω` on `(0, T)` belongs to `L^2` on every compact subset `K ⊆ (0, T)`. -/
theorem memLp_compact_subset_of_memLp_weightedControlMeasure {H_ctrl : Type*}
    [NormedAddCommGroup H_ctrl] {T : ℝ} {ω : ℝ → ℝ}
    (hω_cont : ContinuousOn ω (Ioo (0 : ℝ) T))
    (hω_pos : ∀ t ∈ Ioo (0 : ℝ) T, 0 < ω t)
    {K : Set ℝ} (hK : IsCompact K) (hK_sub : K ⊆ Ioo (0 : ℝ) T)
    {u : ℝ → H_ctrl} (hu : MemLp u 2 (weightedControlMeasure T ω)) :
    MemLp u 2 (volume.restrict K) := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · change eLpNorm u 2 (volume.restrict ∅) < ⊤
    rw [Measure.restrict_empty, eLpNorm_measure_zero]
    exact ENNReal.zero_lt_top
  · obtain ⟨t₀, ht₀K, hmin⟩ := hK.exists_isMinOn hKne (hω_cont.mono hK_sub)
    have hc : 0 < ω t₀ := hω_pos t₀ (hK_sub ht₀K)
    have hle : volume.restrict K ≤ (ENNReal.ofReal (ω t₀))⁻¹ • weightedControlMeasure T ω := by
      have hc0 : ENNReal.ofReal (ω t₀) ≠ 0 := (ENNReal.ofReal_pos.mpr hc).ne'
      have hctop : ENNReal.ofReal (ω t₀) ≠ ⊤ := ENNReal.ofReal_ne_top
      refine Measure.le_iff.mpr fun s hs ↦ ?_
      rw [smul_apply, smul_eq_mul, weightedControlMeasure_def, withDensity_apply _ hs,
        ← ENNReal.mul_le_iff_le_inv hc0 hctop]
      calc ENNReal.ofReal (ω t₀) * (volume.restrict K) s
          = ∫⁻ _t in s, ENNReal.ofReal (ω t₀) ∂(volume.restrict K) := by
            rw [setLIntegral_const]
        _ = ∫⁻ _t in s ∩ K, ENNReal.ofReal (ω t₀) ∂volume := by
            rw [Measure.restrict_restrict hs]
        _ ≤ ∫⁻ t in s ∩ K, ENNReal.ofReal (ω t) ∂volume :=
            setLIntegral_mono_ae (hω_cont.mono hK_sub |>.aemeasurable hK.measurableSet
              |>.ennreal_ofReal.mono_set inter_subset_right)
              (Eventually.of_forall fun t ht ↦ ENNReal.ofReal_le_ofReal (hmin ht.2))
        _ ≤ ∫⁻ t in s ∩ Ioo (0 : ℝ) T, ENNReal.ofReal (ω t) ∂volume :=
            lintegral_mono_set (inter_subset_inter_right s hK_sub)
        _ = ∫⁻ t in s, ENNReal.ofReal (ω t) ∂(volume.restrict (Ioo (0 : ℝ) T)) := by
            rw [Measure.restrict_restrict hs]
    have hCtop : (ENNReal.ofReal (ω t₀))⁻¹ ≠ ⊤ :=
      ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hc).ne'
    exact (hu.smul_measure hCtop).mono_measure hle

/-- Every control in `WeightedControlSpace H_ctrl T ω` lies in `L^2([a, b]; H_ctrl)` for every
compact subinterval `[a, b] ⊆ (0, T)`. -/
theorem weightedControlSpace_memLp_compact_subset {H_ctrl : Type*}
    [NormedAddCommGroup H_ctrl] {T : ℝ} {ω : ℝ → ℝ}
    (hω_cont : ContinuousOn ω (Ioo (0 : ℝ) T))
    (hω_pos : ∀ t ∈ Ioo (0 : ℝ) T, 0 < ω t)
    {a b : ℝ} (ha : 0 < a) (hb : b < T)
    (u : WeightedControlSpace H_ctrl T ω) :
    MemLp (u : ℝ → H_ctrl) 2 (volume.restrict (Icc a b)) :=
  memLp_compact_subset_of_memLp_weightedControlMeasure hω_cont hω_pos isCompact_Icc
    (fun _ ht ↦ ⟨ha.trans_le ht.1, ht.2.trans_lt hb⟩) (Lp.memLp u)

/-- Characterization of `MemLp u 2 (weightedControlMeasure T ω)` via Lebesgue a.e. strong
measurability and finiteness of the weighted `L^2` Lebesgue integral. -/
theorem memLp_weightedControlMeasure_iff {H_ctrl : Type*} [NormedAddCommGroup H_ctrl]
    {T : ℝ} {ω : ℝ → ℝ} (hω_cont : ContinuousOn ω (Ioo (0 : ℝ) T))
    (hω_pos : ∀ t ∈ Ioo (0 : ℝ) T, 0 < ω t) {u : ℝ → H_ctrl} :
    MemLp u 2 (weightedControlMeasure T ω) ↔
      AEStronglyMeasurable u (volume.restrict (Ioo (0 : ℝ) T)) ∧
        ∫⁻ t in Ioo (0 : ℝ) T, ENNReal.ofReal (ω t) * ‖u t‖ₑ ^ 2 < ⊤ := by
  have hmeas_iff := aestronglyMeasurable_weightedControlMeasure_iff (E := H_ctrl) hω_cont hω_pos
    (u := u)
  constructor
  · intro hu
    have hsm : AEStronglyMeasurable u (volume.restrict (Ioo (0 : ℝ) T)) :=
      hmeas_iff.mp hu.aestronglyMeasurable
    refine ⟨hsm, ?_⟩
    have hlt : eLpNorm u 2 (weightedControlMeasure T ω) < ⊤ := hu.eLpNorm_lt_top
    rw [eLpNorm_eq_eLpNorm' two_ne_zero ENNReal.ofNat_ne_top hu.aestronglyMeasurable,
      eLpNorm'] at hlt
    have h2 : (2 : ℝ≥0∞).toReal = 2 := by simp
    rw [h2, ENNReal.rpow_lt_top_iff_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at hlt
    rw [weightedControlMeasure_def,
      lintegral_withDensity_eq_lintegral_mul₀
        (hω_cont.aemeasurable measurableSet_Ioo).ennreal_ofReal
        (hsm.eNorm.pow_const (2 : ℝ))] at hlt
    simpa only [Pi.mul_apply, ENNReal.rpow_two] using hlt
  · rintro ⟨hsm, hfin⟩
    change eLpNorm u 2 (weightedControlMeasure T ω) < ⊤
    rw [eLpNorm_eq_eLpNorm' two_ne_zero ENNReal.ofNat_ne_top (hmeas_iff.mpr hsm), eLpNorm']
    have h2 : (2 : ℝ≥0∞).toReal = 2 := by simp
    rw [h2, ENNReal.rpow_lt_top_iff_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
      weightedControlMeasure_def,
      lintegral_withDensity_eq_lintegral_mul₀
        (hω_cont.aemeasurable measurableSet_Ioo).ennreal_ofReal
        (hsm.eNorm.pow_const (2 : ℝ))]
    simpa only [Pi.mul_apply, ENNReal.rpow_two] using hfin

/-- Characterization of `MemLp u 2 (weightedControlMeasure T ω)` via Lebesgue a.e. strong
measurability and integrability of `t ↦ ω t * ‖u t‖ ^ 2` on `(0, T)`. -/
theorem memLp_weightedControlMeasure_iff_integrableOn {H_ctrl : Type*}
    [NormedAddCommGroup H_ctrl] {T : ℝ} {ω : ℝ → ℝ}
    (hω_cont : ContinuousOn ω (Ioo (0 : ℝ) T))
    (hω_pos : ∀ t ∈ Ioo (0 : ℝ) T, 0 < ω t) {u : ℝ → H_ctrl} :
    MemLp u 2 (weightedControlMeasure T ω) ↔
      AEStronglyMeasurable u (volume.restrict (Ioo (0 : ℝ) T)) ∧
        IntegrableOn (fun t ↦ ω t * ‖u t‖ ^ 2) (Ioo (0 : ℝ) T) volume := by
  rw [memLp_weightedControlMeasure_iff hω_cont hω_pos]
  refine and_congr_right fun hsm ↦ ?_
  have hmul_sm : AEStronglyMeasurable (fun t ↦ ω t * ‖u t‖ ^ 2)
      (volume.restrict (Ioo (0 : ℝ) T)) :=
    (hω_cont.aestronglyMeasurable measurableSet_Ioo).mul (hsm.norm.pow 2)
  have hlin :
      ∫⁻ t in Ioo (0 : ℝ) T, ‖ω t * ‖u t‖ ^ 2‖ₑ =
        ∫⁻ t in Ioo (0 : ℝ) T, ENNReal.ofReal (ω t) * ‖u t‖ₑ ^ 2 := by
    refine setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    rw [← ofReal_norm, Real.norm_of_nonneg (mul_nonneg (hω_pos t ht).le (sq_nonneg _)),
      ENNReal.ofReal_mul (hω_pos t ht).le, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  constructor
  · intro hfin
    exact ⟨hmul_sm, by rw [HasFiniteIntegral, hlin]; exact hfin⟩
  · intro hint
    have hfin := hint.hasFiniteIntegral
    rw [HasFiniteIntegral, hlin] at hfin
    exact hfin

/-- Exact local `L^2` characterization of `WeightedControlSpace H_ctrl T ω`: for a continuous
strictly positive weight `ω` on `(0, T)`, `u` lies in `L^2(weightedControlMeasure T ω)` if and only
if `u ∈ L^2([a, b]; H_ctrl)` for every compact subinterval `[a, b] ⊆ (0, T)` and
`t ↦ ω t * ‖u t‖ ^ 2` is integrable on `(0, T)`. -/
theorem memLp_weightedControlMeasure_iff_locallyMemLp {H_ctrl : Type*}
    [NormedAddCommGroup H_ctrl] {T : ℝ} {ω : ℝ → ℝ}
    (hω_cont : ContinuousOn ω (Ioo (0 : ℝ) T))
    (hω_pos : ∀ t ∈ Ioo (0 : ℝ) T, 0 < ω t) {u : ℝ → H_ctrl} :
    MemLp u 2 (weightedControlMeasure T ω) ↔
      (∀ a b : ℝ, 0 < a → b < T → MemLp u 2 (volume.restrict (Icc a b))) ∧
        IntegrableOn (fun t ↦ ω t * ‖u t‖ ^ 2) (Ioo (0 : ℝ) T) volume := by
  constructor
  · intro hu
    refine ⟨fun a b ha hb ↦ memLp_compact_subset_of_memLp_weightedControlMeasure
      hω_cont hω_pos isCompact_Icc (fun _ ht ↦ ⟨ha.trans_le ht.1, ht.2.trans_lt hb⟩) hu,
      ((memLp_weightedControlMeasure_iff_integrableOn hω_cont hω_pos).mp hu).2⟩
  · rintro ⟨hloc, hint⟩
    rw [memLp_weightedControlMeasure_iff_integrableOn hω_cont hω_pos]
    refine ⟨?_, hint⟩
    rcases le_or_gt T 0 with hT | hT
    · have hempty : Ioo (0 : ℝ) T = ∅ := Ioo_eq_empty (not_lt.mpr hT)
      rw [hempty, Measure.restrict_empty]
      exact aestronglyMeasurable_zero_measure u
    · let K : ℕ → Set ℝ := fun n ↦ Icc (T / ((n : ℝ) + 3)) (T - T / ((n : ℝ) + 3))
      have hU : Ioo (0 : ℝ) T = ⋃ n : ℕ, K n := by
        ext t
        simp only [mem_Ioo, mem_iUnion, mem_Icc, K]
        constructor
        · rintro ⟨ht0, htT⟩
          have hδ : 0 < min t (T - t) := lt_min ht0 (sub_pos.mpr htT)
          obtain ⟨n, hn⟩ := exists_nat_gt (T / min t (T - t))
          have h1 : T / ((n : ℝ) + 3) ≤ min t (T - t) := by
            rw [div_le_iff₀ (by positivity)]
            have h2 : T < (n : ℝ) * min t (T - t) := (div_lt_iff₀ hδ).mp hn
            nlinarith
          exact ⟨n, h1.trans (min_le_left _ _), by linarith [h1.trans (min_le_right _ _)]⟩
        · rintro ⟨n, h1, h2⟩
          have hpos : 0 < T / ((n : ℝ) + 3) := by positivity
          exact ⟨hpos.trans_le h1, by linarith⟩
      rw [hU]
      refine AEStronglyMeasurable.iUnion fun n ↦ ?_
      have hpos : 0 < T / ((n : ℝ) + 3) := by positivity
      exact (hloc (T / ((n : ℝ) + 3)) (T - T / ((n : ℝ) + 3))
        hpos (by linarith)).aestronglyMeasurable

end WeightedControlLocalLp

/-! ### Part 2: Concrete Infinite-Dimensional Evolution Triple and Obstacle Potential -/

section InfiniteDimEvolutionTriple

private def diagCompactWeights : lp (fun _ : ℕ ↦ ℝ) ⊤ :=
  lp.ofAntitone ℝ (c := fun n : ℕ ↦ ⟨((n : ℝ) + 1)⁻¹, by positivity⟩)
    (fun m n hmn ↦ by
      change ((n : ℝ) + 1)⁻¹ ≤ ((m : ℝ) + 1)⁻¹
      exact inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1))

private lemma diagCompactWeights_apply (n : ℕ) :
    diagCompactWeights n = ((n : ℝ) + 1)⁻¹ :=
  lp.ofAntitone_apply ℝ _ n

/-- Diagonal compact embedding `ι : ℓ²(ℕ) →L[ℝ] ℓ²(ℕ)` defined coordinatewise by
`(ι x)_n = (n + 1)⁻¹ x_n`. Under the unitary identification `h¹(ℕ) ≃ ℓ²(ℕ)` via
`(x_n) ↦ ((n + 1) x_n)`, this realizes the weighted Sobolev evolution triple
`h¹(ℕ) ↪ ℓ²(ℕ) ↪ h⁻¹(ℕ)`. -/
def diagCompactEmbedding : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 :=
  lp.diagonalCLM (p := 2) diagCompactWeights

/-- Coordinatewise action of `diagCompactEmbedding`. -/
@[simp]
theorem diagCompactEmbedding_apply (x : lp (fun _ : ℕ ↦ ℝ) 2) (n : ℕ) :
    diagCompactEmbedding x n = ((n : ℝ) + 1)⁻¹ * x n := by
  rw [diagCompactEmbedding, lp.diagonalCLM_apply, diagCompactWeights_apply]

/-- Action of `diagCompactEmbedding` on standard coordinate basis vectors `lp.single 2 n a`. -/
@[simp]
theorem diagCompactEmbedding_single (n : ℕ) (a : ℝ) :
    diagCompactEmbedding (lp.single 2 n a) = lp.single 2 n (((n : ℝ) + 1)⁻¹ * a) := by
  rw [diagCompactEmbedding, lp.diagonalCLM_single, diagCompactWeights_apply]

/-- The sequence Hilbert space `ℓ²(ℕ, ℝ)` is separable. -/
theorem separableSpace_lpTwoNat : SeparableSpace (lp (fun _ : ℕ ↦ ℝ) 2) :=
  lp.separableSpace (E := fun _ : ℕ ↦ ℝ) (p := 2) ENNReal.ofNat_ne_top

/-- The sequence Hilbert space `ℓ²(ℕ, ℝ)` is reflexive (its canonical embedding into the bidual is
surjective). -/
theorem surjective_inclusionInDoubleDual_lpTwoNat :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) :=
  TauCeti.surjective_inclusionInDoubleDual_of_innerProductSpace

/-- The sequence Hilbert space `ℓ²(ℕ, ℝ)` is infinite-dimensional over `ℝ`. -/
theorem not_finiteDimensional_lpTwoNat : ¬ FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 2) := by
  intro hfin
  have hli : LinearIndependent ℝ (fun n : ℕ ↦ lp.single (E := fun _ : ℕ ↦ ℝ) 2 n (1 : ℝ)) :=
    lp.linearIndependent_single_one
  have hcard : Cardinal.aleph0 ≤ Module.rank ℝ (lp (fun _ : ℕ ↦ ℝ) 2) := by
    simpa only [Cardinal.mk_nat] using hli.cardinal_le_rank
  exact hcard.not_gt (Module.rank_lt_aleph0 ℝ (lp (fun _ : ℕ ↦ ℝ) 2))

/-- `diagCompactEmbedding` is injective. -/
theorem diagCompactEmbedding_injective : Function.Injective diagCompactEmbedding := by
  intro x y hxy
  ext n
  have hn : diagCompactEmbedding x n = diagCompactEmbedding y n := congrArg (fun z ↦ z n) hxy
  rw [diagCompactEmbedding_apply, diagCompactEmbedding_apply] at hn
  exact mul_left_cancel₀ (inv_ne_zero (by positivity)) hn

/-- `diagCompactEmbedding` has dense range in `ℓ²(ℕ, ℝ)`. -/
theorem diagCompactEmbedding_denseRange : DenseRange diagCompactEmbedding := by
  intro y
  refine mem_closure_of_tendsto (lp.hasSum_single (p := 2) ENNReal.ofNat_ne_top y)
    (Eventually.of_forall fun s ↦ ?_)
  refine ⟨∑ n ∈ s, lp.single (E := fun _ : ℕ ↦ ℝ) 2 n (((n : ℝ) + 1) * y n), ?_⟩
  rw [map_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [diagCompactEmbedding_single, inv_mul_cancel_left₀ (by positivity)]

/-- `diagCompactEmbedding` is a compact linear operator on `ℓ²(ℕ, ℝ)`. -/
theorem diagCompactEmbedding_isCompactOperator : IsCompactOperator diagCompactEmbedding := by
  refine lp.isCompactOperator_diagonalCLM (p := 2) diagCompactWeights ?_
  rw [Nat.cofinite_eq_atTop]
  have hlim : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  refine hlim.congr fun n ↦ ?_
  rw [diagCompactWeights_apply, Real.norm_eq_abs, abs_of_pos (by positivity), one_div]

/-- `diagCompactEmbedding : ℓ²(ℕ) →L[ℝ] ℓ²(ℕ)` forms a genuine infinite-dimensional evolution
triple. -/
theorem isEvolutionTriple_diagCompactEmbedding : IsEvolutionTriple diagCompactEmbedding :=
  ⟨diagCompactEmbedding_injective, diagCompactEmbedding_denseRange,
    diagCompactEmbedding_isCompactOperator⟩

end InfiniteDimEvolutionTriple

section ObstaclePotential

/-- The closed convex nonnegative orthant cone `{v ∈ ℓ²(ℕ) | ∀ n, 0 ≤ v n}` in `ℓ²(ℕ, ℝ)`. -/
def lpTwoNonnegCone : Set (lp (fun _ : ℕ ↦ ℝ) 2) :=
  {v | ∀ n : ℕ, 0 ≤ v n}

/-- Unfolding identity for `lpTwoNonnegCone`. -/
theorem lpTwoNonnegCone_def :
    lpTwoNonnegCone = {v : lp (fun _ : ℕ ↦ ℝ) 2 | ∀ n : ℕ, 0 ≤ v n} := by
  rfl

/-- Membership characterization for `lpTwoNonnegCone`. -/
@[simp]
theorem mem_lpTwoNonnegCone_iff {v : lp (fun _ : ℕ ↦ ℝ) 2} :
    v ∈ lpTwoNonnegCone ↔ ∀ n : ℕ, 0 ≤ v n := by
  rfl

/-- `0` lies in the nonnegative orthant cone `lpTwoNonnegCone`. -/
theorem zero_mem_lpTwoNonnegCone : (0 : lp (fun _ : ℕ ↦ ℝ) 2) ∈ lpTwoNonnegCone := by
  intro _
  exact le_rfl

/-- The nonnegative orthant cone `lpTwoNonnegCone` is closed in `ℓ²(ℕ, ℝ)`. -/
theorem isClosed_lpTwoNonnegCone : IsClosed lpTwoNonnegCone := by
  have heq : lpTwoNonnegCone =
      ⋂ n : ℕ, (lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 2 n) ⁻¹' Ici (0 : ℝ) := by
    ext v
    simp only [mem_lpTwoNonnegCone_iff, mem_iInter, mem_preimage, mem_Ici, lp.evalCLM_apply]
  rw [heq]
  exact isClosed_iInter fun n ↦ isClosed_Ici.preimage (lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 2 n).continuous

/-- The nonnegative orthant cone `lpTwoNonnegCone` is convex in `ℓ²(ℕ, ℝ)`. -/
theorem convex_lpTwoNonnegCone : Convex ℝ lpTwoNonnegCone := by
  intro u hu v hv a b ha hb _ n
  simpa only [lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using
    add_nonneg (mul_nonneg ha (hu n)) (mul_nonneg hb (hv n))

/-- The first standard basis vector `e₀ = lp.single 2 0 1` belongs to `lpTwoNonnegCone`. -/
theorem single_zero_mem_lpTwoNonnegCone :
    lp.single (E := fun _ : ℕ ↦ ℝ) 2 0 (1 : ℝ) ∈ lpTwoNonnegCone := by
  intro n
  by_cases hn : n = 0
  · subst hn
    rw [lp.single_apply_self]
    exact zero_le_one
  · rw [lp.single_apply_ne _ _ _ hn]

/-- The negated first basis vector `-lp.single 2 0 1` lies outside `lpTwoNonnegCone`. -/
theorem neg_single_zero_notMem_lpTwoNonnegCone :
    -lp.single (E := fun _ : ℕ ↦ ℝ) 2 0 (1 : ℝ) ∉ lpTwoNonnegCone := by
  intro hmem
  have h0 := hmem 0
  rw [lp.coeFn_neg, Pi.neg_apply, lp.single_apply_self] at h0
  linarith

/-- Coercive obstacle potential `Φ_p(v) = ‖v‖^p` on `lpTwoNonnegCone` and `+∞` outside it,
for exponent `p : ℝ`. -/
def lpTwoObstaclePotential (p : ℝ) (v : lp (fun _ : ℕ ↦ ℝ) 2) : EReal :=
  by classical exact if v ∈ lpTwoNonnegCone then ((‖v‖ ^ p : ℝ) : EReal) else ⊤

/-- Unfolding identity for `lpTwoObstaclePotential`. -/
theorem lpTwoObstaclePotential_def (p : ℝ) (v : lp (fun _ : ℕ ↦ ℝ) 2) :
    lpTwoObstaclePotential p v =
      by classical exact if v ∈ lpTwoNonnegCone then ((‖v‖ ^ p : ℝ) : EReal) else ⊤ := by
  rfl

/-- Evaluation of `lpTwoObstaclePotential p` on vectors in `lpTwoNonnegCone`. -/
theorem lpTwoObstaclePotential_of_mem {p : ℝ} {v : lp (fun _ : ℕ ↦ ℝ) 2}
    (hv : v ∈ lpTwoNonnegCone) :
    lpTwoObstaclePotential p v = ((‖v‖ ^ p : ℝ) : EReal) := by
  classical
  simp only [lpTwoObstaclePotential_def, hv, ↓reduceIte]

/-- `lpTwoObstaclePotential p` equals `⊤` outside `lpTwoNonnegCone`. -/
theorem lpTwoObstaclePotential_of_notMem {p : ℝ} {v : lp (fun _ : ℕ ↦ ℝ) 2}
    (hv : v ∉ lpTwoNonnegCone) :
    lpTwoObstaclePotential p v = ⊤ := by
  classical
  simp only [lpTwoObstaclePotential_def, hv, ↓reduceIte]

/-- The effective domain of `lpTwoObstaclePotential p` is precisely `lpTwoNonnegCone`. -/
@[simp]
theorem effDomain_lpTwoObstaclePotential (p : ℝ) :
    effDomain (lpTwoObstaclePotential p) = lpTwoNonnegCone := by
  ext v
  rw [mem_effDomain_iff]
  by_cases hv : v ∈ lpTwoNonnegCone
  · simp [lpTwoObstaclePotential_of_mem hv, hv]
  · simp [lpTwoObstaclePotential_of_notMem hv, hv]

/-- `lpTwoObstaclePotential p` satisfies convexity condition `(𝒜₁)` for every exponent `p ≥ 1`. -/
theorem isConvexPotential_lpTwoObstaclePotential {p : ℝ} (hp : 1 ≤ p) :
    IsConvexPotential (lpTwoObstaclePotential p) := by
  rw [isConvexPotential_iff]
  rintro ⟨u, r₁⟩ hu ⟨v, r₂⟩ hv a b ha hb hab
  have hu_cone : u ∈ lpTwoNonnegCone := by
    by_contra hnot
    have hle : lpTwoObstaclePotential p u ≤ r₁ := hu
    rw [lpTwoObstaclePotential_of_notMem hnot] at hle
    exact (lt_top_iff_ne_top.mpr (EReal.coe_ne_top r₁)).not_ge hle
  have hv_cone : v ∈ lpTwoNonnegCone := by
    by_contra hnot
    have hle : lpTwoObstaclePotential p v ≤ r₂ := hv
    rw [lpTwoObstaclePotential_of_notMem hnot] at hle
    exact (lt_top_iff_ne_top.mpr (EReal.coe_ne_top r₂)).not_ge hle
  have hu_le : ‖u‖ ^ p ≤ r₁ := by
    have hle : lpTwoObstaclePotential p u ≤ r₁ := hu
    rw [lpTwoObstaclePotential_of_mem hu_cone] at hle
    exact EReal.coe_le_coe_iff.mp hle
  have hv_le : ‖v‖ ^ p ≤ r₂ := by
    have hle : lpTwoObstaclePotential p v ≤ r₂ := hv
    rw [lpTwoObstaclePotential_of_mem hv_cone] at hle
    exact EReal.coe_le_coe_iff.mp hle
  have hcomb_cone : a • u + b • v ∈ lpTwoNonnegCone :=
    convex_lpTwoNonnegCone hu_cone hv_cone ha hb hab
  have hnorm_le : ‖a • u + b • v‖ ≤ a * ‖u‖ + b * ‖v‖ := by
    calc ‖a • u + b • v‖ ≤ ‖a • u‖ + ‖b • v‖ := norm_add_le _ _
      _ = a * ‖u‖ + b * ‖v‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  have hrpow_le : ‖a • u + b • v‖ ^ p ≤ a * r₁ + b * r₂ := by
    calc ‖a • u + b • v‖ ^ p
        ≤ (a * ‖u‖ + b * ‖v‖) ^ p :=
          Real.rpow_le_rpow (norm_nonneg _) hnorm_le (by linarith)
      _ ≤ a * ‖u‖ ^ p + b * ‖v‖ ^ p := by
          simpa only [smul_eq_mul] using
            (convexOn_rpow hp).2 (norm_nonneg u) (norm_nonneg v) ha hb hab
      _ ≤ a * r₁ + b * r₂ :=
          add_le_add (mul_le_mul_of_nonneg_left hu_le ha) (mul_le_mul_of_nonneg_left hv_le hb)
  simpa only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mem_ofPred_eq,
    lpTwoObstaclePotential_of_mem hcomb_cone, EReal.coe_le_coe_iff] using hrpow_le

/-- `lpTwoObstaclePotential p` satisfies lower semicontinuity condition `(𝒜₂)` for every `p ≥ 0`. -/
theorem isLscPotential_lpTwoObstaclePotential {p : ℝ} (hp : 0 ≤ p) :
    IsLscPotential (lpTwoObstaclePotential p) := by
  rw [isLscPotential_iff, lowerSemicontinuous_iff_isClosed_preimage]
  intro a
  induction a with
  | top =>
    exact (show lpTwoObstaclePotential p ⁻¹' Iic ⊤ = univ by ext; simp) ▸ isClosed_univ
  | bot =>
    have hempty : lpTwoObstaclePotential p ⁻¹' Iic ⊥ = ∅ := by
      ext v
      simp only [mem_preimage, mem_Iic, le_bot_iff, mem_empty_iff_false, iff_false]
      by_cases hv : v ∈ lpTwoNonnegCone
      · rw [lpTwoObstaclePotential_of_mem hv]; exact EReal.coe_ne_bot _
      · rw [lpTwoObstaclePotential_of_notMem hv]; exact top_ne_bot
    exact hempty ▸ isClosed_empty
  | coe r =>
    have heq : lpTwoObstaclePotential p ⁻¹' Iic (r : EReal) =
        lpTwoNonnegCone ∩ (fun v : lp (fun _ : ℕ ↦ ℝ) 2 ↦ ‖v‖ ^ p) ⁻¹' Iic r := by
      ext v
      simp only [mem_preimage, mem_Iic, mem_inter_iff]
      by_cases hv : v ∈ lpTwoNonnegCone
      · simp [lpTwoObstaclePotential_of_mem hv, hv]
      · simp [lpTwoObstaclePotential_of_notMem hv, hv, EReal.coe_ne_top]
    rw [heq]
    exact isClosed_lpTwoNonnegCone.inter
      (isClosed_Iic.preimage (continuous_norm.rpow_const fun _ ↦ Or.inr hp))

/-- `lpTwoObstaclePotential p` satisfies coercivity condition `(𝒜₃)` with coercivity constant
`K = 1` for every exponent `p ≥ 2`. -/
theorem isCoercivePotential_lpTwoObstaclePotential {p : ℝ} (hp : 2 ≤ p) :
    IsCoercivePotential (lpTwoObstaclePotential p) p 1 := by
  rw [isCoercivePotential_iff]
  refine ⟨fun v ↦ ?_, hp, zero_lt_one, ?_, fun v hv ↦ ?_⟩
  · by_cases hmem : v ∈ lpTwoNonnegCone
    · rw [lpTwoObstaclePotential_of_mem hmem]; exact EReal.coe_ne_bot _
    · rw [lpTwoObstaclePotential_of_notMem hmem]; exact top_ne_bot
  · rw [lpTwoObstaclePotential_of_mem zero_mem_lpTwoNonnegCone, norm_zero,
      Real.zero_rpow (by linarith)]
    rfl
  · have hmem : v ∈ lpTwoNonnegCone := by
      rw [← effDomain_lpTwoObstaclePotential p, mem_effDomain_iff]
      exact hv
    rw [lpTwoObstaclePotential_of_mem hmem, one_mul]

/-- The effective domain of `lpTwoObstaclePotential p` contains a nonzero element of `ℓ²(ℕ, ℝ)`. -/
theorem exists_nonzero_mem_effDomain_lpTwoObstaclePotential (p : ℝ) :
    ∃ v : lp (fun _ : ℕ ↦ ℝ) 2, v ∈ effDomain (lpTwoObstaclePotential p) ∧ v ≠ 0 := by
  refine ⟨lp.single 2 0 (1 : ℝ), ?_, ?_⟩
  · rw [effDomain_lpTwoObstaclePotential]
    exact single_zero_mem_lpTwoNonnegCone
  · intro h0
    have hval := congrArg (fun z : lp (fun _ : ℕ ↦ ℝ) 2 ↦ z 0) h0
    rw [lp.single_apply_self, lp.coeFn_zero, Pi.zero_apply] at hval
    exact one_ne_zero hval

/-- `lpTwoObstaclePotential p` genuinely takes `+∞` outside its effective domain. -/
theorem exists_notMem_effDomain_lpTwoObstaclePotential (p : ℝ) :
    ∃ v : lp (fun _ : ℕ ↦ ℝ) 2, v ∉ effDomain (lpTwoObstaclePotential p) :=
  ⟨-lp.single 2 0 (1 : ℝ), by
    rw [effDomain_lpTwoObstaclePotential]
    exact neg_single_zero_notMem_lpTwoNonnegCone⟩

/-- `0` lies in the subdifferential domain `subdiffDomain (lpTwoObstaclePotential p)` for
`p ≥ 2`. -/
theorem zero_mem_subdiffDomain_lpTwoObstaclePotential {p : ℝ} (hp : 2 ≤ p) :
    (0 : lp (fun _ : ℕ ↦ ℝ) 2) ∈ subdiffDomain (lpTwoObstaclePotential p) := by
  rw [mem_subdiffDomain_iff]
  refine ⟨0, ?_⟩
  rw [TauCeti.mem_subdifferential_iff]
  have h0 : lpTwoObstaclePotential p 0 = 0 :=
    (isCoercivePotential_iff.mp (isCoercivePotential_lpTwoObstaclePotential hp)).2.2.2.1
  refine ⟨by rw [h0]; exact EReal.zero_ne_bot, by rw [h0]; exact EReal.zero_ne_top, fun w ↦ ?_⟩
  rw [h0, LinearMap.flip_apply, topDualPairing_apply, zero_apply, EReal.coe_zero, add_zero]
  by_cases hw : w ∈ lpTwoNonnegCone
  · rw [lpTwoObstaclePotential_of_mem hw]
    exact EReal.coe_nonneg.mpr (Real.rpow_nonneg (norm_nonneg w) p)
  · rw [lpTwoObstaclePotential_of_notMem hw]
    exact le_top

end ObstaclePotential

end Papers.arxiv_2105_08249
