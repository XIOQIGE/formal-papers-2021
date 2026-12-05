module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Alicja Dembczak-Kołodziejczyk and Anna Lytova,
"On the empirical spectral distribution for certain models related to sample covariance matrices
with different correlations", arXiv:2103.03204 (v1), https://arxiv.org/abs/2103.03204. Original
paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2103_03204.PasturStieltjesCore
public import TauCeti.Probability.Distributions.MarchenkoPastur.Basic
public import TauCeti.Probability.Distributions.Semicircle.LocationScale

import PaperLib.Probability.SpikedSampleCovariance.GeneralizedMarchenkoPastur
import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure
import TauCeti.MeasureTheory.Measure.Dirac
import TauCeti.Probability.Distributions.Affine
import TauCeti.Probability.Distributions.MarchenkoPastur.ResolventTransform
import TauCeti.Probability.Distributions.Semicircle.ResolventTransform

/-!
# Signed-Weight Pastur–Stieltjes Equations and Closed-Form Spectral Laws

Signed-weight solvability and uniqueness, sign-consistency sharpness counterexample, and closed-form
limiting spectral distributions for `arXiv:2103.03204v1`, building on
`Papers/arxiv-2103.03204/PasturStieltjesCore.lean`.

## Main declarations

- `Papers.«arxiv-2103.03204».IsSignedWeightLimitMeasure`,
  `Papers.«arxiv-2103.03204».mul_complexIntegral_inv_one_add_mul_resolventTransform`,
  `Papers.«arxiv-2103.03204».eq_weightedSampleStieltjesMeasure_of_signedWeight_on_strip`,
  `Papers.«arxiv-2103.03204».existsUnique_stieltjes_signedWeight`,
  `Papers.«arxiv-2103.03204».not_exists_stieltjes_neg_dirac_one`: signed-weight solvability, strip
  uniqueness, and sign-consistency sharpness counterexample.
- `Papers.«arxiv-2103.03204».scaledMarchenkoPasturMeasure`,
  `Papers.«arxiv-2103.03204».resolventTransform_scaledMarchenkoPasturMeasure_quadratic_eq_zero`,
  `Papers.«arxiv-2103.03204».scaledMarchenkoPasturMeasure_eq_withDensity`,
  `Papers.«arxiv-2103.03204».scaledMarchenkoPasturMeasure_singleton_zero`: scaled Marchenko–Pastur
  specialization and origin-atom decomposition.
- `Papers.«arxiv-2103.03204».semicircleReal_eq_weightedSampleStieltjesMeasure`,
  `Papers.«arxiv-2103.03204».existsUnique_semicircleReal_quadratic`,
  `Papers.«arxiv-2103.03204».not_exists_resolventTransform_semicircle_flipped_sign`: shifted
  semicircle characterization and flipped-sign non-existence witness.
- `Papers.«arxiv-2103.03204».effectiveMediumMeasure`,
  `Papers.«arxiv-2103.03204».resolventTransform_effectiveMediumMeasure_cubic_eq_zero`,
  `Papers.«arxiv-2103.03204».existsUnique_effectiveMediumMeasure_cubic`,
  `Papers.«arxiv-2103.03204».existsUnique_stieltjes_symmetric_signedWeight`: effective medium cubic
  and general symmetric signed-weight Stieltjes equations.

## Source correspondence

- `main.tex`: `\label{eq:I}`, `\label{l:solv}`, `\label{fAfL}`,
  `\label{cr}`, `\label{ex1}`, `\label{r:R}`, `\label{eq:A}`, `\label{r:A}`.

## Formalization notes

- Statement discrepancy / formalization notes:
  1. Weak limits of `(m / n) ξ dσ_n(ξ)` (`σ_n ≥ 0`) satisfy sign consistency on `(0, ∞)` and
     `(-∞, 0)` (`Papers.«arxiv-2103.03204».IsSignedWeightLimitMeasure`); `ws = -δ₁` satisfies all
     moment bounds yet admits no Stieltjes solution
     (`Papers.«arxiv-2103.03204».not_exists_stieltjes_neg_dirac_one`).
  2. In `\eqref{ex1}` for `0 ≤ c₁ < b`, the probability law carries the origin atom
     `(1 - c₁ / b) δ₀` (`Papers.«arxiv-2103.03204».scaledMarchenkoPasturMeasure_eq_withDensity`).
  3. Rearranging `z f = -1 + c₁ f - c₂ f²` yields `c₂ f² + (z - c₁) f + 1 = 0` (matching
     `\eqref{cr}`), whereas `c₂ f² + (c₁ - z) f + 1 = 0` admits no finite-measure solution
     (`Papers.«arxiv-2103.03204».not_exists_resolventTransform_semicircle_flipped_sign`).
-/

public section

open Complex Filter MeasureTheory Set Topology
open scoped ComplexConjugate ENNReal NNReal Real

namespace Papers.arxiv_2103_03204

section SignedWeightSolvability

/-- Sign-consistency and absolute-moment conditions (`p ∈ {1, 2, 3}`) for signed-weight limits. -/
def IsSignedWeightLimitMeasure (ws : SignedMeasure ℝ) : Prop :=
  (∀ E : Set ℝ, MeasurableSet E → E ⊆ Set.Ioi 0 → 0 ≤ ws E) ∧
  (∀ E : Set ℝ, MeasurableSet E → E ⊆ Set.Iio 0 → ws E ≤ 0) ∧
  (∀ p ∈ ({1, 2, 3} : Finset ℕ), Integrable (fun ξ : ℝ ↦ |ξ| ^ p) ws.totalVariation)

/-- Definitional formula for `IsSignedWeightLimitMeasure`. -/
theorem isSignedWeightLimitMeasure_def (ws : SignedMeasure ℝ) :
    IsSignedWeightLimitMeasure ws =
      ((∀ E : Set ℝ, MeasurableSet E → E ⊆ Set.Ioi 0 → 0 ≤ ws E) ∧
      (∀ E : Set ℝ, MeasurableSet E → E ⊆ Set.Iio 0 → ws E ≤ 0) ∧
      (∀ p ∈ ({1, 2, 3} : Finset ℕ), Integrable (fun ξ : ℝ ↦ |ξ| ^ p) ws.totalVariation)) :=
  (rfl)

@[simp, grind =] theorem isSignedWeightLimitMeasure_iff {ws : SignedMeasure ℝ} :
    IsSignedWeightLimitMeasure ws ↔
      (∀ E : Set ℝ, MeasurableSet E → E ⊆ Set.Ioi 0 → 0 ≤ ws E) ∧
      (∀ E : Set ℝ, MeasurableSet E → E ⊆ Set.Iio 0 → ws E ≤ 0) ∧
      (∀ p ∈ ({1, 2, 3} : Finset ℕ), Integrable (fun ξ : ℝ ↦ |ξ| ^ p) ws.totalVariation) :=
  Iff.rfl

/-- Positive non-vacuity witness: the zero signed measure satisfies `IsSignedWeightLimitMeasure`. -/
theorem isSignedWeightLimitMeasure_zero : IsSignedWeightLimitMeasure 0 := by
  rw [isSignedWeightLimitMeasure_iff]
  refine ⟨fun _ _ _ ↦ by simp, fun _ _ _ ↦ by simp, fun _ _ ↦ ?_⟩
  rw [SignedMeasure.totalVariation_zero]; exact integrable_zero_measure

private lemma negPart_Ioi_eq_zero {ws : SignedMeasure ℝ} (hws : IsSignedWeightLimitMeasure ws) :
    ws.toJordanDecomposition.negPart (Set.Ioi 0) = 0 := by
  obtain ⟨S, hS, _, _, hP_S, hM_Sc⟩ := ws.toJordanDecomposition.exists_compl_positive_negative
  have hm : MeasurableSet (S ∩ Set.Ioi 0) := hS.inter measurableSet_Ioi
  have hnn := hws.1 (S ∩ Set.Ioi 0) hm Set.inter_subset_right
  rw [ws.apply_eq_posPart_real_sub_negPart_real hm, measureReal_def,
    measure_mono_null (Set.inter_subset_left (t := Set.Ioi 0)) hP_S, ENNReal.toReal_zero,
    zero_sub] at hnn
  have hM_S : ws.toJordanDecomposition.negPart (S ∩ Set.Ioi 0) = 0 :=
    (measureReal_eq_zero_iff (measure_ne_top _ _)).mp (le_antisymm (by linarith) measureReal_nonneg)
  rw [← Set.inter_union_compl (Set.Ioi 0) S, Set.inter_comm (Set.Ioi 0) S,
    Set.inter_comm (Set.Ioi 0) Sᶜ]
  exact measure_union_null hM_S (measure_mono_null Set.inter_subset_left hM_Sc)

private lemma posPart_Iio_eq_zero {ws : SignedMeasure ℝ} (hws : IsSignedWeightLimitMeasure ws) :
    ws.toJordanDecomposition.posPart (Set.Iio 0) = 0 := by
  obtain ⟨S, hS, _, _, hP_S, hM_Sc⟩ := ws.toJordanDecomposition.exists_compl_positive_negative
  have hm : MeasurableSet (Sᶜ ∩ Set.Iio 0) := hS.compl.inter measurableSet_Iio
  have hnp := hws.2.1 (Sᶜ ∩ Set.Iio 0) hm Set.inter_subset_right
  rw [ws.apply_eq_posPart_real_sub_negPart_real hm,
    measureReal_def (μ := ws.toJordanDecomposition.negPart),
    measure_mono_null (Set.inter_subset_left (t := Set.Iio 0)) hM_Sc, ENNReal.toReal_zero,
    sub_zero] at hnp
  have hP_Sc : ws.toJordanDecomposition.posPart (Sᶜ ∩ Set.Iio 0) = 0 :=
    (measureReal_eq_zero_iff (measure_ne_top _ _)).mp (le_antisymm hnp measureReal_nonneg)
  rw [← Set.inter_union_compl (Set.Iio 0) S, Set.inter_comm (Set.Iio 0) S,
    Set.inter_comm (Set.Iio 0) Sᶜ]
  exact measure_union_null (measure_mono_null Set.inter_subset_left hP_S) hP_Sc

private lemma isFiniteMeasure_withDensity_abs {ws : SignedMeasure ℝ}
    (hws : IsSignedWeightLimitMeasure ws) :
    IsFiniteMeasure (ws.totalVariation.withDensity (fun ξ ↦ ENNReal.ofReal |ξ|)) := by
  have hi1 : Integrable (fun ξ : ℝ ↦ |ξ|) ws.totalVariation := by simpa using hws.2.2 1 (by simp)
  exact ⟨by rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hi1 (ae_of_all _ fun _ ↦ abs_nonneg _)]
            exact ENNReal.ofReal_lt_top⟩

private lemma integrable_sq_withDensity_abs {ws : SignedMeasure ℝ}
    (hws : IsSignedWeightLimitMeasure ws) :
    Integrable (fun ξ : ℝ ↦ ξ ^ 2)
      (ws.totalVariation.withDensity (fun ξ ↦ ENNReal.ofReal |ξ|)) := by
  rw [integrable_withDensity_iff (by fun_prop) (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  exact (hws.2.2 3 (by simp)).congr (ae_of_all _ fun ξ ↦ by
    simp only [ENNReal.toReal_ofReal (abs_nonneg ξ), ← sq_abs ξ]; ring)

private lemma complexIntegral_mul_eq_integral_withDensity_abs {ws : SignedMeasure ℝ}
    (hws : IsSignedWeightLimitMeasure ws) {h : ℝ → ℂ}
    (hh : Integrable (fun ξ : ℝ ↦ ((|ξ| : ℝ) : ℂ) * h ξ) ws.totalVariation) :
    SignedMeasure.complexIntegral ws (fun ξ ↦ (ξ : ℂ) * h ξ) =
      ∫ ξ : ℝ, h ξ ∂ws.totalVariation.withDensity (fun ξ ↦ ENNReal.ofReal |ξ|) := by
  have hae_pos : ∀ᵐ ξ : ℝ ∂ws.toJordanDecomposition.posPart, 0 ≤ ξ := by
    rw [ae_iff, show {ξ : ℝ | ¬ 0 ≤ ξ} = Set.Iio 0 by ext ξ; simp]; exact posPart_Iio_eq_zero hws
  have hae_neg : ∀ᵐ ξ : ℝ ∂ws.toJordanDecomposition.negPart, ξ ≤ 0 := by
    rw [ae_iff, show {ξ : ℝ | ¬ ξ ≤ 0} = Set.Ioi 0 by ext ξ; simp]; exact negPart_Ioi_eq_zero hws
  have hP : ∫ ξ : ℝ, (ξ : ℂ) * h ξ ∂ws.toJordanDecomposition.posPart =
      ∫ ξ : ℝ, ((|ξ| : ℝ) : ℂ) * h ξ ∂ws.toJordanDecomposition.posPart :=
    integral_congr_ae <| hae_pos.mono fun ξ hξ ↦ by dsimp only; rw [abs_of_nonneg hξ]
  have hM : ∫ ξ : ℝ, (ξ : ℂ) * h ξ ∂ws.toJordanDecomposition.negPart =
      -∫ ξ : ℝ, ((|ξ| : ℝ) : ℂ) * h ξ ∂ws.toJordanDecomposition.negPart := by
    rw [← integral_neg]; exact integral_congr_ae <| hae_neg.mono fun ξ hξ ↦ by
      dsimp only; rw [abs_of_nonpos hξ, ofReal_neg, neg_mul, neg_neg]
  have hh_add : Integrable (fun ξ : ℝ ↦ ((|ξ| : ℝ) : ℂ) * h ξ)
      (ws.toJordanDecomposition.posPart + ws.toJordanDecomposition.negPart) := by
    rwa [← SignedMeasure.totalVariation]
  rw [SignedMeasure.complexIntegral_def, hP, hM, sub_neg_eq_add,
    ← integral_add_measure hh_add.left_of_add_measure hh_add.right_of_add_measure,
    ← SignedMeasure.totalVariation,
    integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (ae_of_all _ fun ξ ↦ by
    dsimp only; rw [ENNReal.toReal_ofReal (abs_nonneg ξ), real_smul])

private lemma integrable_abs_mul_of_bound {ws : SignedMeasure ℝ}
    (hws : IsSignedWeightLimitMeasure ws) {h : ℝ → ℂ} (hh_cont : Continuous h)
    {C : ℝ} (hh_le : ∀ ξ : ℝ, ‖h ξ‖ ≤ C) :
    Integrable (fun ξ : ℝ ↦ ((|ξ| : ℝ) : ℂ) * h ξ) ws.totalVariation := by
  have hi1 : Integrable (fun ξ : ℝ ↦ |ξ|) ws.totalVariation := by simpa using hws.2.2 1 (by simp)
  refine (hi1.mul_const C).mono'
    ((Complex.continuous_ofReal.comp continuous_abs).mul hh_cont).aestronglyMeasurable
    (ae_of_all _ fun ξ ↦ ?_)
  rw [norm_mul, norm_real, Real.norm_eq_abs, abs_abs]
  exact mul_le_mul_of_nonneg_left (hh_le ξ) (abs_nonneg ξ)

private lemma isFiniteMeasure_ofReal_smul (r : ℝ) (μ : Measure ℝ) [IsFiniteMeasure μ] :
    IsFiniteMeasure (ENNReal.ofReal r • μ) :=
  ⟨by simp [ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top μ Set.univ)]⟩

private lemma tendsto_resolventTransform_mul_I_zero (N : Measure ℝ) [IsFiniteMeasure N] :
    Tendsto (fun y : ℝ ↦ resolventTransform N ((y : ℂ) * I)) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (g := fun y : ℝ ↦ y⁻¹ * N.real Set.univ) ?_
    (by simpa using tendsto_inv_atTop_zero.mul_const (N.real Set.univ))
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
  simpa [abs_of_pos hy] using norm_resolventTransform_le (μ := N) (z := (y : ℂ) * I)
    (by simpa using hy.ne')

private lemma inv_mul_mul_left {a b : ℂ} (ha : a ≠ 0) : a⁻¹ * (a * b) = b := by
  rw [← mul_assoc, inv_mul_cancel₀ ha, one_mul]

private lemma inv_mul_mul_right {a b : ℂ} (hb : b ≠ 0) : b⁻¹ * (a * b) = a := by
  rw [mul_comm a b, inv_mul_mul_left hb]

/-- Algebraic rewrite of the signed-weight Stieltjes integral into the induced measure
`ws.totalVariation.withDensity (fun ξ ↦ ENNReal.ofReal |ξ|)`. -/
theorem mul_complexIntegral_inv_one_add_mul_resolventTransform
    {ws : SignedMeasure ℝ} (hws : IsSignedWeightLimitMeasure ws)
    (N : Measure ℝ) [IsFiniteMeasure N] {z : ℂ} (hz : z.im ≠ 0) :
    resolventTransform N z *
        SignedMeasure.complexIntegral ws (fun ξ ↦ (1 + (ξ : ℂ) * resolventTransform N z)⁻¹) =
      (ws Set.univ : ℂ) * resolventTransform N z - resolventTransform N z ^ 2 *
        ∫ ξ : ℝ, (1 + (ξ : ℂ) * resolventTransform N z)⁻¹
          ∂ws.totalVariation.withDensity (fun ξ ↦ ENNReal.ofReal |ξ|) := by
  set fz := resolventTransform N z
  have hi_inv := integrable_inv_one_add_mul_resolventTransform ws.totalVariation N hz
  have hi_one : Integrable (fun _ : ℝ ↦ (1 : ℂ)) ws.totalVariation := integrable_const 1
  have hw := resolventTransform_eq_zero_or_im_ne_zero N hz
  have hi_abs : Integrable (fun ξ : ℝ ↦ ((|ξ| : ℝ) : ℂ) * (1 + (ξ : ℂ) * fz)⁻¹)
      ws.totalVariation :=
    integrable_abs_mul_of_bound hws
      ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).inv₀
        fun ξ ↦ (norm_inv_one_add_mul_le_const hw ξ).2)
      fun ξ ↦ (norm_inv_one_add_mul_le_const hw ξ).1
  have hsplit : (fun ξ : ℝ ↦ (1 + (ξ : ℂ) * fz)⁻¹) =
      fun ξ : ℝ ↦ (1 : ℂ) - fz * ((ξ : ℂ) * (1 + (ξ : ℂ) * fz)⁻¹) := by
    ext ξ; have hne := one_add_mul_resolventTransform_ne_zero N ξ hz
    apply mul_right_cancel₀ hne; rw [inv_mul_cancel₀ hne, sub_mul, one_mul, mul_assoc fz,
      mul_assoc (ξ : ℂ), inv_mul_cancel₀ hne, mul_one]; ring
  have hi_rem : Integrable (fun ξ : ℝ ↦ fz * ((ξ : ℂ) * (1 + (ξ : ℂ) * fz)⁻¹))
      ws.totalVariation := by
    rw [show (fun ξ : ℝ ↦ fz * ((ξ : ℂ) * (1 + (ξ : ℂ) * fz)⁻¹)) =
        fun ξ : ℝ ↦ (1 : ℂ) - (1 + (ξ : ℂ) * fz)⁻¹ from
      funext fun ξ ↦ by have := congrFun hsplit ξ; linear_combination this]
    exact hi_one.sub hi_inv
  have hci_eq : SignedMeasure.complexIntegral ws (fun ξ ↦ (1 + (ξ : ℂ) * fz)⁻¹) =
      (ws Set.univ : ℂ) - fz * ∫ ξ : ℝ, (1 + (ξ : ℂ) * fz)⁻¹
        ∂ws.totalVariation.withDensity (fun ξ ↦ ENNReal.ofReal |ξ|) := by
    conv_lhs => rw [hsplit]
    rw [SignedMeasure.complexIntegral_sub ws hi_one hi_rem, SignedMeasure.complexIntegral_const,
      mul_one, SignedMeasure.complexIntegral_const_mul,
      complexIntegral_mul_eq_integral_withDensity_abs hws hi_abs]
  rw [hci_eq]; ring

/-- Strip uniqueness and automatic probability normalization for the signed-weight equation. -/
theorem eq_weightedSampleStieltjesMeasure_of_signedWeight_on_strip
    {ws : SignedMeasure ℝ} (hws : IsSignedWeightLimitMeasure ws) {η₀ : ℝ} (hη₀ : 0 < η₀)
    {N : Measure ℝ} [IsFiniteMeasure N]
    (hN : ∀ z : ℂ, η₀ ≤ z.im → z * resolventTransform N z =
      -1 + resolventTransform N z *
        SignedMeasure.complexIntegral ws
          (fun ξ ↦ (1 + (ξ : ℂ) * resolventTransform N z)⁻¹)) :
    N = weightedSampleStieltjesMeasure (ws Set.univ)
          (ws.totalVariation.withDensity (fun ξ ↦ ENNReal.ofReal |ξ|)) ∧
      IsProbabilityMeasure N ∧
      Tendsto (fun η : ℝ ↦ η * ‖resolventTransform N ((η : ℂ) * I)‖) atTop (𝓝 1) := by
  have := isFiniteMeasure_withDensity_abs hws; have hsq := integrable_sq_withDensity_abs hws
  have heq : N = weightedSampleStieltjesMeasure (ws Set.univ)
      (ws.totalVariation.withDensity (fun ξ ↦ ENNReal.ofReal |ξ|)) :=
    eq_weightedSampleStieltjesMeasure_of_strip hsq hη₀ fun z hz ↦ by
      have hrew := mul_complexIntegral_inv_one_add_mul_resolventTransform hws N
        (hη₀.trans_le hz).ne'
      linear_combination hN z hz + hrew
  exact ⟨heq, heq ▸ inferInstance,
    heq ▸ tendsto_mul_norm_resolventTransform_weightedSampleStieltjesMeasure_atTop _ _⟩

/-- Unique solvability of
`z * f z = -1 + f z * SignedMeasure.complexIntegral ws (fun ξ ↦ (1 + ξ * f z)⁻¹)` off `ℝ`
across all finite Borel measures on `ℝ`. -/
theorem existsUnique_stieltjes_signedWeight {ws : SignedMeasure ℝ}
    (hws : IsSignedWeightLimitMeasure ws) :
    ∃! N : Measure ℝ, ∃ _ : IsFiniteMeasure N, ∀ z : ℂ, z.im ≠ 0 →
      z * resolventTransform N z = -1 + resolventTransform N z *
        SignedMeasure.complexIntegral ws
          (fun ξ ↦ (1 + (ξ : ℂ) * resolventTransform N z)⁻¹) := by
  have := isFiniteMeasure_withDensity_abs hws; have hsq := integrable_sq_withDensity_abs hws
  let N₀ := weightedSampleStieltjesMeasure (ws Set.univ)
    (ws.totalVariation.withDensity (fun ξ ↦ ENNReal.ofReal |ξ|))
  refine ⟨N₀, ⟨inferInstance, fun z hz ↦ ?_⟩, fun N ⟨hfin, hN⟩ ↦ ?_⟩
  · have h1 := resolventTransform_weightedSampleStieltjesMeasure_eq (ws Set.univ) hsq hz
    have h2 := mul_complexIntegral_inv_one_add_mul_resolventTransform hws N₀ hz
    dsimp only [N₀] at h2 ⊢; linear_combination h1 - h2
  · exact (@eq_weightedSampleStieltjesMeasure_of_signedWeight_on_strip ws hws 1 zero_lt_one N hfin
      fun z hz ↦ hN z (zero_lt_one.trans_le hz).ne').1

/-- Negative witness: `-(Measure.dirac 1).toSignedMeasure` violates `IsSignedWeightLimitMeasure`. -/
theorem not_isSignedWeightLimitMeasure_neg_dirac_one :
    ¬ IsSignedWeightLimitMeasure (-(Measure.dirac (1 : ℝ)).toSignedMeasure) := fun h ↦ by
  have hnn := h.1 {1} (measurableSet_singleton 1) (Set.singleton_subset_iff.mpr zero_lt_one)
  simp [Measure.toSignedMeasure_apply] at hnn; linarith

/-- Moment witness for `ws = -(Measure.dirac 1).toSignedMeasure`: all absolute moments hold. -/
theorem integrable_abs_pow_totalVariation_neg_dirac_one :
    ∀ p ∈ ({1, 2, 3} : Finset ℕ),
      Integrable (fun ξ : ℝ ↦ |ξ| ^ p) (-(Measure.dirac (1 : ℝ)).toSignedMeasure).totalVariation :=
  fun _ _ ↦ by
    rw [SignedMeasure.totalVariation_neg, SignedMeasure.totalVariation_toSignedMeasure]
    exact integrable_dirac (by simp)

/-- Sharpness counterexample for sign consistency: `ws = -(Measure.dirac 1).toSignedMeasure`
satisfies all moment bounds, yet admits no finite Borel measure Stieltjes solution off `ℝ`. -/
theorem not_exists_stieltjes_neg_dirac_one :
    ¬ ∃ N : Measure ℝ, ∃ _ : IsFiniteMeasure N, ∀ z : ℂ, z.im ≠ 0 →
      z * resolventTransform N z = -1 + resolventTransform N z *
        SignedMeasure.complexIntegral (-(Measure.dirac (1 : ℝ)).toSignedMeasure)
          (fun ξ ↦ (1 + (ξ : ℂ) * resolventTransform N z)⁻¹) := by
  rintro ⟨N, hfin, hN⟩
  have h_eq : ∀ z : ℂ, z.im ≠ 0 → z * resolventTransform N z =
      -1 - resolventTransform N z * (1 + resolventTransform N z)⁻¹ := fun z hz ↦ by
    have h := hN z hz; simp only [SignedMeasure.complexIntegral_neg_left,
      SignedMeasure.complexIntegral_toSignedMeasure_dirac, ofReal_one, one_mul] at h
    linear_combination h
  have hfy0 := tendsto_resolventTransform_mul_I_zero N
  have hmass : N.real Set.univ = 1 := by
    have hrem0 : Tendsto (fun y : ℝ ↦ resolventTransform N ((y : ℂ) * I) *
        (1 + resolventTransform N ((y : ℂ) * I))⁻¹) atTop (𝓝 0) := by
      simpa using hfy0.mul ((tendsto_const_nhds.add hfy0).inv₀ (by norm_num : (1 : ℂ) + 0 ≠ 0))
    have hlim_rhs : Tendsto (fun y : ℝ ↦ (y : ℂ) * I * resolventTransform N ((y : ℂ) * I))
        atTop (𝓝 (-1)) := by
      refine (by simpa using tendsto_const_nhds.sub hrem0 :
          Tendsto (fun y : ℝ ↦ (-1 : ℂ) - resolventTransform N ((y : ℂ) * I) *
            (1 + resolventTransform N ((y : ℂ) * I))⁻¹) atTop (𝓝 (-1))).congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
      exact (h_eq ((y : ℂ) * I) (by simpa using hy.ne')).symm
    exact ofReal_inj.mp (neg_inj.mp
      (tendsto_nhds_unique (tendsto_mul_I_mul_resolventTransform (μ := N)) hlim_rhs))
  have hz2 : (2 * I : ℂ).im ≠ 0 := by simp
  set w := resolventTransform N (2 * I)
  have h1w : 1 + w ≠ 0 := by simpa using one_add_mul_resolventTransform_ne_zero N 1 hz2
  have hquad : 2 * I * w * (1 + w) + (1 + w) + w = 0 := by
    have hm := congrArg (· * (1 + w)) (h_eq (2 * I) hz2)
    rw [sub_mul, mul_assoc w, inv_mul_cancel₀ h1w, mul_one] at hm; linear_combination hm
  have hsq : 2 * I * (w - (-1 / 2 + I / 2)) ^ 2 = 0 := by
    have hid : 2 * I * (w - (-1 / 2 + I / 2)) ^ 2 =
        (2 * I * w * (1 + w) + (1 + w) + w) + (I / 2 - 2 * w - 1) * (I ^ 2 + 1) := by ring
    rw [hid, hquad, I_sq]; norm_num
  have hw_eq : w = -1 / 2 + I / 2 := sub_eq_zero.mp <| sq_eq_zero_iff.mp <|
    (mul_eq_zero.mp hsq).resolve_left (mul_ne_zero two_ne_zero I_ne_zero)
  have hnorm_sq : Complex.normSq w = 1 / 2 := by rw [hw_eq, Complex.normSq_apply]; simp; norm_num
  have hbound : ‖w‖ ≤ 1 / 2 := by simpa [hmass] using norm_resolventTransform_le (μ := N) hz2
  have hle_sq : Complex.normSq w ≤ 1 / 4 := by
    rw [Complex.normSq_eq_norm_sq]
    exact (pow_le_pow_left₀ (norm_nonneg w) hbound 2).trans_eq (by norm_num)
  linarith

end SignedWeightSolvability

section ClosedFormSpecializations

/-- Scaled Marchenko–Pastur probability measure on `ℝ` with scale `b` and mean parameter `c₁`:
`Measure.dirac c₁` when `b ≤ 0`, `Measure.dirac 0` when `0 < b` and `c₁ ≤ 0`, and
`(TauCeti.Probability.marchenkoPastur (b / c₁)).map (c₁ * ·)` when `0 < b` and `0 < c₁`. -/
noncomputable def scaledMarchenkoPasturMeasure (b c₁ : ℝ) : Measure ℝ :=
  if hb : 0 < b then
    if hc₁ : 0 < c₁ then
      (TauCeti.Probability.marchenkoPastur ⟨b / c₁, div_nonneg hb.le hc₁.le⟩).map
        (fun x : ℝ ↦ c₁ * x)
    else Measure.dirac 0
  else Measure.dirac c₁

/-- Definitional expansion of `scaledMarchenkoPasturMeasure`. -/
theorem scaledMarchenkoPasturMeasure_def (b c₁ : ℝ) :
    scaledMarchenkoPasturMeasure b c₁ =
      if hb : 0 < b then
        if hc₁ : 0 < c₁ then
          (TauCeti.Probability.marchenkoPastur ⟨b / c₁, div_nonneg hb.le hc₁.le⟩).map
            (fun x : ℝ ↦ c₁ * x)
        else Measure.dirac 0
      else Measure.dirac c₁ := (rfl)

@[simp, grind =] theorem scaledMarchenkoPasturMeasure_zero_left (c₁ : ℝ) :
    scaledMarchenkoPasturMeasure 0 c₁ = Measure.dirac c₁ := by
  simp [scaledMarchenkoPasturMeasure_def]

@[simp, grind =] theorem scaledMarchenkoPasturMeasure_zero_right (b : ℝ) :
    scaledMarchenkoPasturMeasure b 0 = Measure.dirac 0 := by
  by_cases hb : 0 < b <;> simp [scaledMarchenkoPasturMeasure_def, hb]

/-- Positive-parameter formula for `scaledMarchenkoPasturMeasure`. -/
theorem scaledMarchenkoPasturMeasure_of_pos {b c₁ : ℝ} (hb : 0 < b) (hc₁ : 0 < c₁) :
    scaledMarchenkoPasturMeasure b c₁ =
      (TauCeti.Probability.marchenkoPastur ⟨b / c₁, div_nonneg hb.le hc₁.le⟩).map
        (fun x : ℝ ↦ c₁ * x) := by simp [scaledMarchenkoPasturMeasure_def, hb, hc₁]

/-- Every `scaledMarchenkoPasturMeasure b c₁` is a Borel probability measure. -/
instance isProbabilityMeasure_scaledMarchenkoPasturMeasure (b c₁ : ℝ) :
    IsProbabilityMeasure (scaledMarchenkoPasturMeasure b c₁) := by
  rw [scaledMarchenkoPasturMeasure_def]; split_ifs with hb hc₁
  · have := TauCeti.Probability.isProbabilityMeasure_marchenkoPastur
      ⟨b / c₁, div_nonneg hb.le hc₁.le⟩
    exact ⟨by rw [Measure.map_apply (by fun_prop) MeasurableSet.univ, preimage_univ, measure_univ]⟩
  · infer_instance
  · infer_instance

/-- Off `ℝ`, `f := resolventTransform (scaledMarchenkoPasturMeasure b c₁)` (`0 ≤ b`, `0 ≤ c₁`)
solves `(b : ℂ) * z * f z ^ 2 + (z + b - c₁) * f z + 1 = 0`. -/
theorem resolventTransform_scaledMarchenkoPasturMeasure_quadratic_eq_zero
    {b c₁ : ℝ} (hb : 0 ≤ b) (hc₁ : 0 ≤ c₁) {z : ℂ} (hz : z.im ≠ 0) :
    (b : ℂ) * z * resolventTransform (scaledMarchenkoPasturMeasure b c₁) z ^ 2 +
      (z + (b : ℂ) - (c₁ : ℂ)) * resolventTransform (scaledMarchenkoPasturMeasure b c₁) z + 1 =
      0 := by
  have hz0 : z ≠ 0 := fun h ↦ hz (by simp [h])
  rcases hb.eq_or_lt with rfl | hb_pos
  · rw [scaledMarchenkoPasturMeasure_zero_left, resolventTransform_dirac]
    have hcz : (c₁ : ℂ) - z ≠ 0 := fun h ↦ hz (by simpa using (congrArg Complex.im h).symm)
    simp only [resolvent, Ring.inverse_eq_inv', Complex.coe_algebraMap, ofReal_zero, zero_mul,
      zero_add]; field_simp [hcz]; ring
  · rcases hc₁.eq_or_lt with rfl | hc₁_pos
    · rw [scaledMarchenkoPasturMeasure_zero_right, resolventTransform_dirac]
      simp only [resolvent, Ring.inverse_eq_inv', Complex.coe_algebraMap, ofReal_zero, zero_sub,
        sub_zero, inv_neg]; field_simp [hz0]; ring
    · rw [scaledMarchenkoPasturMeasure_of_pos hb_pos hc₁_pos]
      let y : ℝ≥0 := ⟨b / c₁, div_nonneg hb_pos.le hc₁_pos.le⟩
      have haff : resolventTransform ((TauCeti.Probability.marchenkoPastur y).map
          (fun x : ℝ ↦ c₁ * x)) z =
          (c₁ : ℂ)⁻¹ * resolventTransform (TauCeti.Probability.marchenkoPastur y) (z / c₁) := by
        simpa [zero_add, sub_zero] using MeasureTheory.resolventTransform_map_affine
          (μ := TauCeti.Probability.marchenkoPastur y) 0 c₁ hc₁_pos.ne' z
      have hw_im : (z / (c₁ : ℂ)).im ≠ 0 := by
        rw [div_ofReal_im]; exact div_ne_zero hz hc₁_pos.ne'
      have hq := TauCeti.Probability.resolventTransform_marchenkoPastur_quadratic_eq_zero
        (y := y) (z := z / (c₁ : ℂ)) fun ⟨x, _, hx⟩ ↦
          hw_im (by simpa using (congrArg Complex.im hx).symm)
      rw [haff]; set m := resolventTransform (TauCeti.Probability.marchenkoPastur y) (z / (c₁ : ℂ))
      have hc₁_ne : (c₁ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hc₁_pos.ne'
      have hy_coe : ((y : ℝ) : ℂ) = (b : ℂ) / (c₁ : ℂ) := by
        have h : (y : ℝ) = b / c₁ := rfl; rw [h, ofReal_div]
      rw [hy_coe] at hq; field_simp [hc₁_ne] at hq ⊢; linear_combination hq

private lemma scaledMP_quadratic_iff_pasturStieltjes {b c₁ : ℝ} (hb : 0 ≤ b) (hc₁ : 0 ≤ c₁)
    (N : Measure ℝ) [IsFiniteMeasure N] {z : ℂ} (hz : z.im ≠ 0) :
    (b : ℂ) * z * resolventTransform N z ^ 2 +
        (z + (b : ℂ) - (c₁ : ℂ)) * resolventTransform N z + 1 = 0 ↔
      z * resolventTransform N z = -1 + (c₁ : ℂ) * resolventTransform N z -
        resolventTransform N z ^ 2 * ∫ ξ : ℝ, (1 + (ξ : ℂ) * resolventTransform N z)⁻¹
          ∂(ENNReal.ofReal (c₁ * b) • Measure.dirac b) := by
  set f := resolventTransform N z
  have h1bf : 1 + (b : ℂ) * f ≠ 0 := one_add_mul_resolventTransform_ne_zero N b hz
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (mul_nonneg hc₁ hb),
    real_smul, ofReal_mul]
  refine ⟨fun h ↦ mul_right_cancel₀ h1bf ?_, fun h ↦ ?_⟩
  · rw [sub_mul, mul_assoc (f ^ 2), mul_assoc ((c₁ : ℂ) * (b : ℂ)), inv_mul_cancel₀ h1bf]
    linear_combination h
  · have hm := congrArg (· * (1 + (b : ℂ) * f)) h
    rw [sub_mul, mul_assoc (f ^ 2), mul_assoc ((c₁ : ℂ) * (b : ℂ)), inv_mul_cancel₀ h1bf] at hm
    linear_combination hm

/-- Agreement of `scaledMarchenkoPasturMeasure b c₁` (`0 ≤ b`, `0 ≤ c₁`) with
`weightedSampleStieltjesMeasure c₁ (ENNReal.ofReal (c₁ * b) • Measure.dirac b)`. -/
theorem scaledMarchenkoPasturMeasure_eq_weightedSampleStieltjesMeasure
    {b c₁ : ℝ} (hb : 0 ≤ b) (hc₁ : 0 ≤ c₁) :
    scaledMarchenkoPasturMeasure b c₁ =
      weightedSampleStieltjesMeasure c₁ (ENNReal.ofReal (c₁ * b) • Measure.dirac b) := by
  have := isFiniteMeasure_ofReal_smul (c₁ * b) (Measure.dirac b)
  exact eq_weightedSampleStieltjesMeasure_of_strip
    ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top) zero_lt_one fun _ hz ↦
    (scaledMP_quadratic_iff_pasturStieltjes hb hc₁ _ (zero_lt_one.trans_le hz).ne').mp
      (resolventTransform_scaledMarchenkoPasturMeasure_quadratic_eq_zero hb hc₁
        (zero_lt_one.trans_le hz).ne')

/-- Strip uniqueness among all finite Borel measures on `ℝ` for the scaled MP quadratic equation. -/
theorem eq_scaledMarchenkoPasturMeasure_of_quadratic_on_strip
    {b c₁ : ℝ} (hb : 0 ≤ b) (hc₁ : 0 ≤ c₁) {η₀ : ℝ} (hη₀ : 0 < η₀)
    {N : Measure ℝ} [IsFiniteMeasure N]
    (hN : ∀ z : ℂ, η₀ ≤ z.im → (b : ℂ) * z * resolventTransform N z ^ 2 +
      (z + (b : ℂ) - (c₁ : ℂ)) * resolventTransform N z + 1 = 0) :
    N = scaledMarchenkoPasturMeasure b c₁ := by
  have := isFiniteMeasure_ofReal_smul (c₁ * b) (Measure.dirac b)
  rw [scaledMarchenkoPasturMeasure_eq_weightedSampleStieltjesMeasure hb hc₁]
  exact eq_weightedSampleStieltjesMeasure_of_strip
    ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top) hη₀ fun z hz ↦
    (scaledMP_quadratic_iff_pasturStieltjes hb hc₁ N (hη₀.trans_le hz).ne').mp (hN z hz)

/-- Unique characterization of `scaledMarchenkoPasturMeasure b c₁` (`0 ≤ b`, `0 ≤ c₁`) off `ℝ`. -/
theorem existsUnique_scaledMarchenkoPasturMeasure_quadratic
    {b c₁ : ℝ} (hb : 0 ≤ b) (hc₁ : 0 ≤ c₁) :
    ∃! N : Measure ℝ, ∃ _ : IsFiniteMeasure N, ∀ z : ℂ, z.im ≠ 0 →
      (b : ℂ) * z * resolventTransform N z ^ 2 +
        (z + (b : ℂ) - (c₁ : ℂ)) * resolventTransform N z + 1 = 0 :=
  ⟨scaledMarchenkoPasturMeasure b c₁,
    ⟨inferInstance, fun _ hz ↦
      resolventTransform_scaledMarchenkoPasturMeasure_quadratic_eq_zero hb hc₁ hz⟩,
    fun N ⟨hfin, hN⟩ ↦ @eq_scaledMarchenkoPasturMeasure_of_quadratic_on_strip b c₁ hb hc₁ 1
      zero_lt_one N hfin fun z hz ↦ hN z (zero_lt_one.trans_le hz).ne'⟩

/-- Explicit origin atom plus Lebesgue density decomposition of `scaledMarchenkoPasturMeasure b c₁`
for `0 < b` and `0 ≤ c₁`. -/
theorem scaledMarchenkoPasturMeasure_eq_withDensity {b c₁ : ℝ} (hb : 0 < b) (hc₁ : 0 ≤ c₁) :
    scaledMarchenkoPasturMeasure b c₁ =
      ENNReal.ofReal (max 0 (1 - c₁ / b)) • Measure.dirac 0 +
        volume.withDensity (fun x ↦ ENNReal.ofReal
          (Real.sqrt (((Real.sqrt b + Real.sqrt c₁) ^ 2 - x) *
            (x - (Real.sqrt b - Real.sqrt c₁) ^ 2)) / (2 * Real.pi * b * x))) := by
  rcases hc₁.eq_or_lt with rfl | hc₁_pos
  · rw [scaledMarchenkoPasturMeasure_zero_right]
    have hdens : (fun x : ℝ ↦ ENNReal.ofReal
        (Real.sqrt (((Real.sqrt b + Real.sqrt 0) ^ 2 - x) *
          (x - (Real.sqrt b - Real.sqrt 0) ^ 2)) / (2 * Real.pi * b * x))) = 0 := by
      ext x
      have hnp : ((Real.sqrt b + Real.sqrt 0) ^ 2 - x) *
          (x - (Real.sqrt b - Real.sqrt 0) ^ 2) ≤ 0 := by
        rw [Real.sqrt_zero, add_zero, sub_zero, Real.sq_sqrt hb.le]; nlinarith [sq_nonneg (x - b)]
      rw [Pi.zero_apply, Real.sqrt_eq_zero_of_nonpos hnp, zero_div, ENNReal.ofReal_zero]
    rw [hdens, withDensity_zero]; simp
  · rw [scaledMarchenkoPasturMeasure_of_pos hb hc₁_pos]
    let y : ℝ≥0 := ⟨b / c₁, div_nonneg hb.le hc₁_pos.le⟩
    have hy : 0 < y := NNReal.coe_pos.mp (div_pos hb hc₁_pos)
    have hmeas : Measurable (fun x : ℝ ↦ 0 + c₁ * x) := by fun_prop
    have hmap_fn : (fun x : ℝ ↦ c₁ * x) = fun x : ℝ ↦ 0 + c₁ * x := by ext x; simp
    rw [TauCeti.Probability.marchenkoPastur_eq_withDensity hy, hmap_fn,
      Measure.map_add _ _ hmeas, Measure.map_smul _ hmeas.aemeasurable,
      Measure.map_dirac' hmeas, mul_zero, zero_add,
      TauCeti.Probability.map_affine_withDensity_volume _ hc₁_pos.ne']
    congr 1
    · congr 1
      have hrat : ((y : ℝ) - 1) / y = 1 - c₁ / b := by
        rw [show (y : ℝ) = b / c₁ from rfl]; field_simp [hb.ne', hc₁_pos.ne']
      rw [hrat]; rcases le_or_gt 0 (1 - c₁ / b) with hnn | hneg
      · rw [max_eq_right hnn]
      · rw [max_eq_left hneg.le, ENNReal.ofReal_of_nonpos hneg.le, ENNReal.ofReal_zero]
    · refine withDensity_congr_ae (ae_of_all _ fun x ↦ ?_)
      simp only [TauCeti.Probability.affineDensity_apply, abs_of_pos hc₁_pos, sub_zero]
      rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hc₁_pos.le)]; congr 1
      rcases eq_or_ne x 0 with rfl | hx
      · simp
      · have hsc := Real.sq_sqrt hc₁_pos.le
        have hsy : Real.sqrt (y : ℝ) = Real.sqrt b / Real.sqrt c₁ := Real.sqrt_div hb.le c₁
        have hsc_ne : Real.sqrt c₁ ≠ 0 := (Real.sqrt_pos.mpr hc₁_pos).ne'
        have hp : 1 + Real.sqrt (y : ℝ) = (Real.sqrt b + Real.sqrt c₁) / Real.sqrt c₁ := by
          rw [hsy]; field_simp [hsc_ne]; ring
        have hm : 1 - Real.sqrt (y : ℝ) = (Real.sqrt c₁ - Real.sqrt b) / Real.sqrt c₁ := by
          rw [hsy]; field_simp [hsc_ne]
        have hrad : ((1 + Real.sqrt (y : ℝ)) ^ 2 - x / c₁) *
            (x / c₁ - (1 - Real.sqrt (y : ℝ)) ^ 2) =
            (((Real.sqrt b + Real.sqrt c₁) ^ 2 - x) *
              (x - (Real.sqrt b - Real.sqrt c₁) ^ 2)) / c₁ ^ 2 := by
          rw [hp, hm, div_pow, div_pow, hsc]; field_simp [hc₁_pos.ne']; ring
        rw [hrad, Real.sqrt_div' _ (sq_nonneg c₁), Real.sqrt_sq hc₁_pos.le,
          show (y : ℝ) = b / c₁ from rfl]
        field_simp [hc₁_pos.ne', hb.ne', hx]

/-- Origin atom mass of `scaledMarchenkoPasturMeasure b c₁` for `0 < b` and `0 ≤ c₁`. -/
@[simp, grind =] theorem scaledMarchenkoPasturMeasure_singleton_zero {b c₁ : ℝ}
    (hb : 0 < b) (hc₁ : 0 ≤ c₁) :
    scaledMarchenkoPasturMeasure b c₁ {0} = ENNReal.ofReal (max 0 (1 - c₁ / b)) := by
  rw [scaledMarchenkoPasturMeasure_eq_withDensity hb hc₁]
  have hvol0 : (volume.withDensity fun x ↦ ENNReal.ofReal
      (Real.sqrt (((Real.sqrt b + Real.sqrt c₁) ^ 2 - x) *
        (x - (Real.sqrt b - Real.sqrt c₁) ^ 2)) / (2 * Real.pi * b * x))) {0} = 0 := by
    rw [withDensity_apply _ (measurableSet_singleton 0),
      Measure.restrict_eq_zero.mpr (measure_singleton 0), lintegral_zero_measure]
  simp [hvol0]

/-- Agreement of `TauCeti.Probability.semicircleReal c₁ ⟨c₂, hc₂⟩` with
`weightedSampleStieltjesMeasure c₁ (ENNReal.ofReal c₂ • Measure.dirac 0)`. -/
theorem semicircleReal_eq_weightedSampleStieltjesMeasure (c₁ : ℝ) {c₂ : ℝ} (hc₂ : 0 ≤ c₂) :
    TauCeti.Probability.semicircleReal c₁ ⟨c₂, hc₂⟩ =
      weightedSampleStieltjesMeasure c₁ (ENNReal.ofReal c₂ • Measure.dirac 0) := by
  have := TauCeti.Probability.isProbabilityMeasure_semicircleReal c₁ ⟨c₂, hc₂⟩
  have := isFiniteMeasure_ofReal_smul c₂ (Measure.dirac 0)
  refine eq_weightedSampleStieltjesMeasure_of_strip
    ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top) zero_lt_one fun z hz ↦ ?_
  have hz_ne : z.im ≠ 0 := (zero_lt_one.trans_le hz).ne'
  have hq := TauCeti.Probability.resolventTransform_semicircleReal_quadratic_eq_zero
    (a := c₁) (v := ⟨c₂, hc₂⟩) (z := z)
    fun ⟨x, _, hx⟩ ↦ hz_ne (by simpa using (congrArg Complex.im hx).symm)
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal hc₂, ofReal_zero, zero_mul,
    add_zero, inv_one, real_smul, mul_one]
  set f := resolventTransform (TauCeti.Probability.semicircleReal c₁ ⟨c₂, hc₂⟩) z
  change (c₂ : ℂ) * (f * f) + (z - (c₁ : ℂ)) * f + 1 = 0 at hq; linear_combination hq

/-- Strip uniqueness among all finite Borel measures on `ℝ` for the shifted-semicircle quadratic. -/
theorem eq_semicircleReal_of_quadratic_on_strip {c₁ c₂ : ℝ} (hc₂ : 0 ≤ c₂)
    {η₀ : ℝ} (hη₀ : 0 < η₀) {N : Measure ℝ} [IsFiniteMeasure N]
    (hN : ∀ z : ℂ, η₀ ≤ z.im →
      (c₂ : ℂ) * resolventTransform N z ^ 2 + (z - (c₁ : ℂ)) * resolventTransform N z + 1 = 0) :
    N = TauCeti.Probability.semicircleReal c₁ ⟨c₂, hc₂⟩ := by
  have := isFiniteMeasure_ofReal_smul c₂ (Measure.dirac 0)
  rw [semicircleReal_eq_weightedSampleStieltjesMeasure c₁ hc₂]
  refine eq_weightedSampleStieltjesMeasure_of_strip
    ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top) hη₀ fun z hz ↦ ?_
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal hc₂, ofReal_zero, zero_mul,
    add_zero, inv_one, real_smul, mul_one]; linear_combination hN z hz

/-- Unique characterization of `TauCeti.Probability.semicircleReal c₁ ⟨c₂, hc₂⟩` off `ℝ`. -/
theorem existsUnique_semicircleReal_quadratic (c₁ : ℝ) {c₂ : ℝ} (hc₂ : 0 ≤ c₂) :
    ∃! N : Measure ℝ, ∃ _ : IsFiniteMeasure N, ∀ z : ℂ, z.im ≠ 0 →
      (c₂ : ℂ) * resolventTransform N z ^ 2 + (z - (c₁ : ℂ)) * resolventTransform N z + 1 = 0 := by
  have := TauCeti.Probability.isProbabilityMeasure_semicircleReal c₁ ⟨c₂, hc₂⟩
  refine ⟨TauCeti.Probability.semicircleReal c₁ ⟨c₂, hc₂⟩, ⟨inferInstance, fun z hz ↦ ?_⟩,
    fun N ⟨hfin, hN⟩ ↦ @eq_semicircleReal_of_quadratic_on_strip c₁ c₂ hc₂ 1 zero_lt_one N hfin
      fun z hz ↦ hN z (zero_lt_one.trans_le hz).ne'⟩
  have hq := TauCeti.Probability.resolventTransform_semicircleReal_quadratic_eq_zero
    (a := c₁) (v := ⟨c₂, hc₂⟩) (z := z)
    fun ⟨x, _, hx⟩ ↦ hz (by simpa using (congrArg Complex.im hx).symm)
  set f := resolventTransform (TauCeti.Probability.semicircleReal c₁ ⟨c₂, hc₂⟩) z
  change (c₂ : ℂ) * (f * f) + (z - (c₁ : ℂ)) * f + 1 = 0 at hq; linear_combination hq

/-- Non-existence witness for `(c₂ : ℂ) * f z ^ 2 + (c₁ - z) * f z + 1 = 0`. -/
theorem not_exists_resolventTransform_semicircle_flipped_sign (c₁ c₂ : ℝ) :
    ¬ ∃ N : Measure ℝ, ∃ _ : IsFiniteMeasure N, ∀ z : ℂ, z.im ≠ 0 →
      (c₂ : ℂ) * resolventTransform N z ^ 2 + ((c₁ : ℂ) - z) * resolventTransform N z + 1 = 0 := by
  rintro ⟨N, hfin, hN⟩; have hfy0 := tendsto_resolventTransform_mul_I_zero N
  have hlim1 : Tendsto (fun y : ℝ ↦
      (c₂ : ℂ) * resolventTransform N ((y : ℂ) * I) ^ 2 +
        ((c₁ : ℂ) - (y : ℂ) * I) * resolventTransform N ((y : ℂ) * I) + 1)
      atTop (𝓝 ((N.real Set.univ : ℂ) + 1)) := by
    have ht1 : Tendsto (fun y : ℝ ↦ (c₂ : ℂ) * resolventTransform N ((y : ℂ) * I) ^ 2 +
        (c₁ : ℂ) * resolventTransform N ((y : ℂ) * I)) atTop (𝓝 0) := by
      simpa using ((hfy0.pow 2).const_mul (c₂ : ℂ)).add (hfy0.const_mul (c₁ : ℂ))
    have ht2 : Tendsto (fun y : ℝ ↦ -((y : ℂ) * I * resolventTransform N ((y : ℂ) * I)))
        atTop (𝓝 (N.real Set.univ : ℂ)) := by
      simpa using (tendsto_mul_I_mul_resolventTransform (μ := N)).neg
    exact (by simpa using (ht1.add ht2).add (tendsto_const_nhds (x := (1 : ℂ))) :
      Tendsto (fun y : ℝ ↦ ((c₂ : ℂ) * resolventTransform N ((y : ℂ) * I) ^ 2 +
        (c₁ : ℂ) * resolventTransform N ((y : ℂ) * I)) +
        -((y : ℂ) * I * resolventTransform N ((y : ℂ) * I)) + 1)
        atTop (𝓝 ((N.real Set.univ : ℂ) + 1))).congr fun _ ↦ by ring
  have hlim0 : Tendsto (fun y : ℝ ↦
      (c₂ : ℂ) * resolventTransform N ((y : ℂ) * I) ^ 2 +
        ((c₁ : ℂ) - (y : ℂ) * I) * resolventTransform N ((y : ℂ) * I) + 1) atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
    exact (hN ((y : ℂ) * I) (by simpa using hy.ne')).symm
  have heq : N.real Set.univ + 1 = 0 :=
    ofReal_inj.mp (by simpa using tendsto_nhds_unique hlim1 hlim0)
  linarith [@measureReal_nonneg _ _ N Set.univ]

/-- Effective medium spectral probability distribution for parameter `c`, defined via the master
Pastur–Stieltjes solution at `(c / 2) (δ₁ + δ_{-1})`. -/
noncomputable def effectiveMediumMeasure (c : ℝ) : Measure ℝ :=
  weightedSampleStieltjesMeasure 0
    (ENNReal.ofReal (c / 2) • (Measure.dirac 1 + Measure.dirac (-1)))

/-- Definitional formula for `effectiveMediumMeasure`. -/
theorem effectiveMediumMeasure_def (c : ℝ) :
    effectiveMediumMeasure c = weightedSampleStieltjesMeasure 0
      (ENNReal.ofReal (c / 2) • (Measure.dirac 1 + Measure.dirac (-1))) := (rfl)

/-- Every `effectiveMediumMeasure c` is a Borel probability measure. -/
instance isProbabilityMeasure_effectiveMediumMeasure (c : ℝ) :
    IsProbabilityMeasure (effectiveMediumMeasure c) := by
  rw [effectiveMediumMeasure_def]; infer_instance

private lemma one_sub_resolventTransform_sq_ne_zero (N : Measure ℝ) [IsFiniteMeasure N]
    {z : ℂ} (hz : z.im ≠ 0) : 1 - resolventTransform N z ^ 2 ≠ 0 := by
  rw [show 1 - resolventTransform N z ^ 2 =
    (1 + resolventTransform N z) * (1 - resolventTransform N z) by ring]
  exact mul_ne_zero (by simpa using one_add_mul_resolventTransform_ne_zero N 1 hz)
    (by simpa [sub_eq_add_neg] using one_add_mul_resolventTransform_ne_zero N (-1) hz)

private lemma effectiveMedium_eqns_equiv {c : ℝ} (hc : 0 ≤ c) (N : Measure ℝ) [IsFiniteMeasure N]
    {z : ℂ} (hz : z.im ≠ 0) :
    (z * resolventTransform N z = -1 + (0 : ℂ) * resolventTransform N z -
        resolventTransform N z ^ 2 * ∫ ξ : ℝ, (1 + (ξ : ℂ) * resolventTransform N z)⁻¹
          ∂(ENNReal.ofReal (c / 2) • (Measure.dirac 1 + Measure.dirac (-1))) ↔
      z * resolventTransform N z + 1 =
        -(c : ℂ) * resolventTransform N z ^ 2 / (1 - resolventTransform N z ^ 2)) ∧
    (z * resolventTransform N z + 1 =
        -(c : ℂ) * resolventTransform N z ^ 2 / (1 - resolventTransform N z ^ 2) ↔
      z * resolventTransform N z ^ 3 + (1 - (c : ℂ)) * resolventTransform N z ^ 2 -
        z * resolventTransform N z - 1 = 0) := by
  set f := resolventTransform N z
  have h1 : 1 + f ≠ 0 := by simpa using one_add_mul_resolventTransform_ne_zero N 1 hz
  have h2 : 1 - f ≠ 0 := by
    simpa [sub_eq_add_neg] using one_add_mul_resolventTransform_ne_zero N (-1) hz
  have h12 : 1 - f ^ 2 ≠ 0 := one_sub_resolventTransform_sq_ne_zero N hz
  have hint : ∫ ξ : ℝ, (1 + (ξ : ℂ) * f)⁻¹
      ∂(ENNReal.ofReal (c / 2) • (Measure.dirac 1 + Measure.dirac (-1))) =
      (c : ℂ) / (1 - f ^ 2) := by
    rw [integral_smul_measure,
      integral_add_measure (integrable_dirac (by simp)) (integrable_dirac (by simp)),
      integral_dirac, integral_dirac, ENNReal.toReal_ofReal (div_nonneg hc zero_le_two), real_smul]
    simp only [ofReal_div, ofReal_ofNat, ofReal_one, one_mul, ofReal_neg, neg_mul, ← sub_eq_add_neg]
    apply mul_right_cancel₀ h12
    rw [div_mul_cancel₀ _ h12, show 1 - f ^ 2 = (1 + f) * (1 - f) by ring, mul_assoc, add_mul,
      inv_mul_mul_left h1, inv_mul_mul_right h2]; ring
  rw [hint, zero_mul, add_zero]
  refine ⟨⟨fun h ↦ by
      apply mul_right_cancel₀ h12; rw [div_mul_cancel₀ _ h12]
      have hm := congrArg (· * (1 - f ^ 2)) h
      rw [sub_mul, mul_assoc (f ^ 2), div_mul_cancel₀ _ h12] at hm; linear_combination hm,
    fun h ↦ by
      have hm := congrArg (· * (1 - f ^ 2)) h; rw [div_mul_cancel₀ _ h12] at hm
      apply mul_right_cancel₀ h12; rw [sub_mul, mul_assoc (f ^ 2), div_mul_cancel₀ _ h12]
      linear_combination hm⟩,
    ⟨fun h ↦ by
      have hm := congrArg (· * (1 - f ^ 2)) h; rw [div_mul_cancel₀ _ h12] at hm
      linear_combination -hm,
    fun h ↦ by apply mul_right_cancel₀ h12; rw [div_mul_cancel₀ _ h12]; linear_combination -h⟩⟩

/-- Rational Stieltjes equation `z * f z + 1 = -c * f z ^ 2 / (1 - f z ^ 2)` off `ℝ`. -/
theorem resolventTransform_effectiveMediumMeasure_rational_eq {c : ℝ} (hc : 0 ≤ c)
    {z : ℂ} (hz : z.im ≠ 0) :
    z * resolventTransform (effectiveMediumMeasure c) z + 1 =
      -(c : ℂ) * resolventTransform (effectiveMediumMeasure c) z ^ 2 /
        (1 - resolventTransform (effectiveMediumMeasure c) z ^ 2) := by
  have := isFiniteMeasure_ofReal_smul (c / 2) (Measure.dirac 1 + Measure.dirac (-1))
  rw [effectiveMediumMeasure_def]
  exact (effectiveMedium_eqns_equiv hc _ hz).1.mp
    (resolventTransform_weightedSampleStieltjesMeasure_eq 0
      (((integrable_dirac (by simp)).add_measure (integrable_dirac (by simp))).smul_measure
        ENNReal.ofReal_ne_top) hz)

/-- Cubic Stieltjes equation `z * f z ^ 3 + (1 - c) * f z ^ 2 - z * f z - 1 = 0` off `ℝ`. -/
theorem resolventTransform_effectiveMediumMeasure_cubic_eq_zero {c : ℝ} (hc : 0 ≤ c)
    {z : ℂ} (hz : z.im ≠ 0) :
    z * resolventTransform (effectiveMediumMeasure c) z ^ 3 +
      (1 - (c : ℂ)) * resolventTransform (effectiveMediumMeasure c) z ^ 2 -
      z * resolventTransform (effectiveMediumMeasure c) z - 1 = 0 :=
  (effectiveMedium_eqns_equiv hc _ hz).2.mp
    (resolventTransform_effectiveMediumMeasure_rational_eq hc hz)

/-- Strip uniqueness among finite Borel measures on `ℝ` for the effective-medium rational eqn. -/
theorem eq_effectiveMediumMeasure_of_rational_on_strip {c : ℝ} (hc : 0 ≤ c)
    {η₀ : ℝ} (hη₀ : 0 < η₀) {N : Measure ℝ} [IsFiniteMeasure N]
    (hN : ∀ z : ℂ, η₀ ≤ z.im → z * resolventTransform N z + 1 =
      -(c : ℂ) * resolventTransform N z ^ 2 / (1 - resolventTransform N z ^ 2)) :
    N = effectiveMediumMeasure c := by
  have := isFiniteMeasure_ofReal_smul (c / 2) (Measure.dirac 1 + Measure.dirac (-1))
  rw [effectiveMediumMeasure_def]
  exact eq_weightedSampleStieltjesMeasure_of_strip
    (((integrable_dirac (by simp)).add_measure (integrable_dirac (by simp))).smul_measure
      ENNReal.ofReal_ne_top) hη₀ fun z hz ↦
    (effectiveMedium_eqns_equiv hc N (hη₀.trans_le hz).ne').1.mpr (hN z hz)

/-- Strip uniqueness among all finite Borel measures on `ℝ` for the effective-medium cubic eqn. -/
theorem eq_effectiveMediumMeasure_of_cubic_on_strip {c : ℝ} (hc : 0 ≤ c)
    {η₀ : ℝ} (hη₀ : 0 < η₀) {N : Measure ℝ} [IsFiniteMeasure N]
    (hN : ∀ z : ℂ, η₀ ≤ z.im → z * resolventTransform N z ^ 3 +
      (1 - (c : ℂ)) * resolventTransform N z ^ 2 - z * resolventTransform N z - 1 = 0) :
    N = effectiveMediumMeasure c :=
  eq_effectiveMediumMeasure_of_rational_on_strip hc hη₀ fun z hz ↦
    (effectiveMedium_eqns_equiv hc N (hη₀.trans_le hz).ne').2.mpr (hN z hz)

/-- Unique characterization of `effectiveMediumMeasure c` (`0 ≤ c`) across finite Borel measures. -/
theorem existsUnique_effectiveMediumMeasure_cubic {c : ℝ} (hc : 0 ≤ c) :
    ∃! N : Measure ℝ, ∃ _ : IsFiniteMeasure N, ∀ z : ℂ, z.im ≠ 0 →
      z * resolventTransform N z ^ 3 + (1 - (c : ℂ)) * resolventTransform N z ^ 2 -
        z * resolventTransform N z - 1 = 0 :=
  ⟨effectiveMediumMeasure c,
    ⟨inferInstance, fun _ hz ↦ resolventTransform_effectiveMediumMeasure_cubic_eq_zero hc hz⟩,
    fun N ⟨hfin, hN⟩ ↦ @eq_effectiveMediumMeasure_of_cubic_on_strip c hc 1 zero_lt_one N hfin
      fun z hz ↦ hN z (zero_lt_one.trans_le hz).ne'⟩

@[simp, grind =] theorem effectiveMediumMeasure_zero : effectiveMediumMeasure 0 = Measure.dirac 0 :=
  (eq_effectiveMediumMeasure_of_cubic_on_strip le_rfl zero_lt_one fun z hz ↦ by
    have hz0 : z ≠ 0 := fun h ↦ (zero_lt_one.trans_le hz).ne' (by simp [h])
    rw [resolventTransform_dirac]
    simp only [resolvent, Ring.inverse_eq_inv', Complex.coe_algebraMap, ofReal_zero, zero_sub,
      sub_zero, inv_neg, one_mul]; field_simp [hz0]; ring).symm

private lemma two_mul_complexIntegral_div_one_sub_sq {ws : SignedMeasure ℝ}
    (hws : IsSignedWeightLimitMeasure ws) (N : Measure ℝ) [IsFiniteMeasure N]
    {z : ℂ} (hz : z.im ≠ 0) :
    let μ₀ := ws.totalVariation.withDensity (fun ξ ↦ ENNReal.ofReal |ξ|)
    2 * SignedMeasure.complexIntegral ws
          (fun ξ ↦ (ξ : ℂ) / (1 - (ξ : ℂ) ^ 2 * resolventTransform N z ^ 2)) =
      ∫ ξ : ℝ, (1 + (ξ : ℂ) * resolventTransform N z)⁻¹ ∂(μ₀ + μ₀.map Neg.neg) := by
  intro μ₀; have := isFiniteMeasure_withDensity_abs hws
  have : IsFiniteMeasure (μ₀.map Neg.neg) := Measure.isFiniteMeasure_map μ₀ Neg.neg
  set f := resolventTransform N z
  have h1 : ∀ ξ : ℝ, 1 + (ξ : ℂ) * f ≠ 0 :=
    fun ξ ↦ one_add_mul_resolventTransform_ne_zero N ξ hz
  have h2 : ∀ ξ : ℝ, 1 - (ξ : ℂ) * f ≠ 0 := fun ξ ↦ by
    simpa [sub_eq_add_neg] using one_add_mul_resolventTransform_ne_zero N (-ξ) hz
  have hpf : (fun ξ : ℝ ↦ (2 : ℂ) * ((ξ : ℂ) / (1 - (ξ : ℂ) ^ 2 * f ^ 2))) =
      fun ξ : ℝ ↦ (ξ : ℂ) * ((1 + (ξ : ℂ) * f)⁻¹ + (1 - (ξ : ℂ) * f)⁻¹) := by
    ext ξ
    have h12 : 1 - (ξ : ℂ) ^ 2 * f ^ 2 = (1 + (ξ : ℂ) * f) * (1 - (ξ : ℂ) * f) := by ring
    have h12_ne : 1 - (ξ : ℂ) ^ 2 * f ^ 2 ≠ 0 := h12 ▸ mul_ne_zero (h1 ξ) (h2 ξ)
    apply mul_right_cancel₀ h12_ne
    rw [mul_assoc (2 : ℂ), div_mul_cancel₀ _ h12_ne, h12, mul_assoc (ξ : ℂ), add_mul,
      inv_mul_mul_left (h1 ξ), inv_mul_mul_right (h2 ξ)]; ring
  have hw := resolventTransform_eq_zero_or_im_ne_zero N hz
  have hi_abs : Integrable (fun ξ : ℝ ↦ ((|ξ| : ℝ) : ℂ) * ((1 + (ξ : ℂ) * f)⁻¹ +
      (1 - (ξ : ℂ) * f)⁻¹)) ws.totalVariation :=
    integrable_abs_mul_of_bound hws
      (((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).inv₀ h1).add
        ((continuous_const.sub (Complex.continuous_ofReal.mul continuous_const)).inv₀ h2))
      (C := 2 * max 2 (2 * ‖f‖ / |f.im|)) fun ξ ↦ (norm_add_le _ _).trans <| by
        have hb_pos : ‖(1 + (ξ : ℂ) * f)⁻¹‖ ≤ max 2 (2 * ‖f‖ / |f.im|) :=
          (norm_inv_one_add_mul_le_const hw ξ).1
        have hb_neg : ‖(1 - (ξ : ℂ) * f)⁻¹‖ ≤ max 2 (2 * ‖f‖ / |f.im|) := by
          simpa [sub_eq_add_neg] using (norm_inv_one_add_mul_le_const hw (-ξ)).1
        linarith
  rw [← SignedMeasure.complexIntegral_const_mul, hpf,
    complexIntegral_mul_eq_integral_withDensity_abs hws hi_abs]
  have hi_pos := integrable_inv_one_add_mul_resolventTransform μ₀ N hz
  have hi_map := integrable_inv_one_add_mul_resolventTransform (μ₀.map Neg.neg) N hz
  have hi_neg : Integrable (fun ξ : ℝ ↦ (1 - (ξ : ℂ) * f)⁻¹) μ₀ :=
    (hi_map.comp_measurable measurable_neg).congr (ae_of_all _ fun _ ↦ by simp [f, sub_eq_add_neg])
  rw [integral_add hi_pos hi_neg, integral_add_measure hi_pos hi_map,
    integral_map measurable_neg.aemeasurable hi_map.aestronglyMeasurable]
  congr 1; exact integral_congr_ae (ae_of_all _ fun _ ↦ by simp [f, sub_eq_add_neg])

/-- Strip uniqueness and probability normalization for the symmetric signed-weight equation. -/
theorem eq_weightedSampleStieltjesMeasure_of_symmetric_signedWeight_on_strip
    {ws : SignedMeasure ℝ} (hws : IsSignedWeightLimitMeasure ws) {η₀ : ℝ} (hη₀ : 0 < η₀)
    {N : Measure ℝ} [IsFiniteMeasure N]
    (hN : ∀ z : ℂ, η₀ ≤ z.im → z * resolventTransform N z =
      -1 - 2 * resolventTransform N z ^ 2 *
        SignedMeasure.complexIntegral ws
          (fun ξ ↦ (ξ : ℂ) / (1 - (ξ : ℂ) ^ 2 * resolventTransform N z ^ 2))) :
    let μ₀ := ws.totalVariation.withDensity (fun ξ ↦ ENNReal.ofReal |ξ|)
    N = weightedSampleStieltjesMeasure 0 (μ₀ + μ₀.map Neg.neg) ∧
      IsProbabilityMeasure N ∧
      Tendsto (fun η : ℝ ↦ η * ‖resolventTransform N ((η : ℂ) * I)‖) atTop (𝓝 1) := by
  intro μ₀; have := isFiniteMeasure_withDensity_abs hws
  have : IsFiniteMeasure (μ₀.map Neg.neg) := Measure.isFiniteMeasure_map μ₀ Neg.neg
  have hsq0 := integrable_sq_withDensity_abs hws
  have hsq_sym : Integrable (fun ξ : ℝ ↦ ξ ^ 2) (μ₀ + μ₀.map Neg.neg) :=
    hsq0.add_measure ((integrable_map_measure (by fun_prop) measurable_neg.aemeasurable).mpr
      (hsq0.congr (ae_of_all _ fun _ ↦ by simp)))
  have heq : N = weightedSampleStieltjesMeasure 0 (μ₀ + μ₀.map Neg.neg) :=
    eq_weightedSampleStieltjesMeasure_of_strip hsq_sym hη₀ fun z hz ↦ by
      have hrew := two_mul_complexIntegral_div_one_sub_sq hws N (hη₀.trans_le hz).ne'
      dsimp only at hrew; rw [ofReal_zero, zero_mul, add_zero]
      linear_combination hN z hz - resolventTransform N z ^ 2 * hrew
  exact ⟨heq, heq ▸ inferInstance,
    heq ▸ tendsto_mul_norm_resolventTransform_weightedSampleStieltjesMeasure_atTop _ _⟩

/-- Unique solvability across finite Borel measures of the symmetric signed-weight equation. -/
theorem existsUnique_stieltjes_symmetric_signedWeight {ws : SignedMeasure ℝ}
    (hws : IsSignedWeightLimitMeasure ws) :
    ∃! N : Measure ℝ, ∃ _ : IsFiniteMeasure N, ∀ z : ℂ, z.im ≠ 0 →
      z * resolventTransform N z = -1 - 2 * resolventTransform N z ^ 2 *
        SignedMeasure.complexIntegral ws
          (fun ξ ↦ (ξ : ℂ) / (1 - (ξ : ℂ) ^ 2 * resolventTransform N z ^ 2)) := by
  let μ₀ := ws.totalVariation.withDensity (fun ξ ↦ ENNReal.ofReal |ξ|)
  have := isFiniteMeasure_withDensity_abs hws
  have : IsFiniteMeasure (μ₀.map Neg.neg) := Measure.isFiniteMeasure_map μ₀ Neg.neg
  have hsq0 := integrable_sq_withDensity_abs hws
  have hsq_sym : Integrable (fun ξ : ℝ ↦ ξ ^ 2) (μ₀ + μ₀.map Neg.neg) :=
    hsq0.add_measure ((integrable_map_measure (by fun_prop) measurable_neg.aemeasurable).mpr
      (hsq0.congr (ae_of_all _ fun _ ↦ by simp)))
  let N₀ := weightedSampleStieltjesMeasure 0 (μ₀ + μ₀.map Neg.neg)
  refine ⟨N₀, ⟨inferInstance, fun z hz ↦ ?_⟩, fun N ⟨hfin, hN⟩ ↦ ?_⟩
  · have h1 := resolventTransform_weightedSampleStieltjesMeasure_eq 0 hsq_sym hz
    have h2 := two_mul_complexIntegral_div_one_sub_sq hws N₀ hz
    dsimp only [N₀, μ₀] at h1 h2 ⊢; rw [ofReal_zero, zero_mul, add_zero] at h1
    linear_combination h1 + resolventTransform N₀ z ^ 2 * h2
  · exact (@eq_weightedSampleStieltjesMeasure_of_symmetric_signedWeight_on_strip ws hws 1
      zero_lt_one N hfin fun z hz ↦ hN z (zero_lt_one.trans_le hz).ne').1

end ClosedFormSpecializations


end Papers.arxiv_2103_03204
