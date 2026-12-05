module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hugo Aimar, Ivana Gómez, "Approximating the
   identity of convolution with random mean and random variance", arXiv:2101.07867v1 (2021),
   https://arxiv.org/abs/2101.07867 (published 2022, DOI:
   https://doi.org/10.1016/j.jmaa.2021.125701). Original preprint copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2101_07867.Defs

import Papers.arxiv_2101_07867.MaximalKernelOperator
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Random Variance Weak Type `(1, 1)` Estimates

Weak type `(1, 1)` bounds for the randomized maximal operator `𝓜` in the random-variance-only
regime (`y_j ≡ 0`) when the radial profile `φ : (0, ∞) → [0, ∞)` is `C¹` with
`∫₀^∞ ρ^(n-1) φ(ρ) dρ < ∞` and `|φ'(ρ)| ≤ B / ρ^(n+1)` (`arXiv:2101.07867v1`, Section 3,
Theorems 3.2 and 3.3). All results are proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main results

- `weakTypeOneOne_randomMaximalOperator_selfSimilar`: Theorem 3.2 — weak type `(1, 1)` when the
  scale laws `ν_j` of `ε_j` are self-similar (`ν_j(E) = ν_1(j E)`).
- `weakTypeOneOne_randomMaximalOperator_noSelfSimilarity`: Theorem 3.3 — weak type `(1, 1)` for
  arbitrary positive random variances `ε_j` without self-similarity, via mean-value gradient
  estimates and Zó's maximal convolution theorem (`zo_maximalConvolution_weakTypeOneOne`).

## Source correspondence

- `main.tex`, Section 3 (lines 306–362).
-/

public section

namespace Papers.arxiv_2101_07867

open MeasureTheory Metric Set Filter
open scoped ENNReal NNReal Topology

section RandomVarianceKernels

/-- Pointwise decay `ρ^n φ(ρ) ≤ B + ∫₀^∞ t^(n-1) φ(t) dt` on `(0, ∞)` for a nonnegative radial
profile with `|φ'(ρ)| ≤ B / ρ^(n+1)` and `∫₀^∞ t^(n-1) φ(t) dt < ∞`. -/
private lemma pow_mul_profile_le_of_deriv_bound
    {n : ℕ} [NeZero n]
    {φ φ' : ℝ → ℝ} (hφ_nonneg : ∀ ρ > 0, 0 ≤ φ ρ)
    (hφ_deriv : ∀ ρ > 0, HasDerivAt φ (φ' ρ) ρ)
    {B : ℝ} (hB : 0 ≤ B) (hφ'_bound : ∀ ρ > 0, |φ' ρ| ≤ B / ρ ^ (n + 1))
    (hφ_int : IntegrableOn (fun ρ : ℝ ↦ ρ ^ (n - 1) * φ ρ) (Set.Ioi 0))
    {ρ : ℝ} (hρ : 0 < ρ) :
    ρ ^ n * φ ρ ≤ B + ∫ t in Set.Ioi (0 : ℝ), t ^ (n - 1) * φ t := by
  have hsub_int : Set.Ioc ρ (2 * ρ) ⊆ Set.Ioi (0 : ℝ) := fun t ht ↦ hρ.trans ht.1
  have hint_ioc : IntegrableOn (fun t : ℝ ↦ t ^ (n - 1) * φ t) (Set.Ioc ρ (2 * ρ)) :=
    hφ_int.mono_set hsub_int
  have hconst_int : IntegrableOn
      (fun _ : ℝ ↦ ρ ^ (n - 1) * (φ ρ - B / ρ ^ n)) (Set.Ioc ρ (2 * ρ)) :=
    integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
  have hpt : ∀ t ∈ Set.Ioc ρ (2 * ρ),
      ρ ^ (n - 1) * (φ ρ - B / ρ ^ n) ≤ t ^ (n - 1) * φ t := by
    intro t ht
    have ht_pos : 0 < t := hρ.trans ht.1
    have hdiff_le : |φ t - φ ρ| ≤ B / ρ ^ n := by
      have hconv : Convex ℝ (Set.Icc ρ t) := convex_Icc ρ t
      have hderiv_within : ∀ u ∈ Set.Icc ρ t, HasDerivWithinAt φ (φ' u) (Set.Icc ρ t) u :=
        fun u hu ↦ (hφ_deriv u (hρ.trans_le hu.1)).hasDerivWithinAt
      have hbound_within : ∀ u ∈ Set.Icc ρ t, ‖φ' u‖ ≤ B / ρ ^ (n + 1) := by
        intro u hu
        have hu_pos : 0 < u := hρ.trans_le hu.1
        rw [Real.norm_eq_abs]
        refine (hφ'_bound u hu_pos).trans ?_
        exact div_le_div_of_nonneg_left hB (pow_pos hρ (n + 1))
          (pow_le_pow_left₀ hρ.le hu.1 (n + 1))
      have hmvt := hconv.norm_image_sub_le_of_norm_hasDerivWithin_le
        hderiv_within hbound_within (Set.left_mem_Icc.mpr ht.1.le) (Set.right_mem_Icc.mpr ht.1.le)
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht.1.le)] at hmvt
      refine hmvt.trans ?_
      have ht_sub : t - ρ ≤ ρ := by linarith [ht.2]
      calc
        B / ρ ^ (n + 1) * (t - ρ) ≤ B / ρ ^ (n + 1) * ρ := by gcongr
        _ = B / (ρ ^ n * ρ) * ρ := by rw [pow_succ]
        _ = B / ρ ^ n := by field_simp [hρ.ne']
    have hφ_ge : φ ρ - B / ρ ^ n ≤ φ t := by
      have h1 : φ ρ - φ t ≤ B / ρ ^ n :=
        (le_abs_self _).trans (by simpa [abs_sub_comm] using hdiff_le)
      linarith
    have hpow_le : ρ ^ (n - 1) ≤ t ^ (n - 1) := pow_le_pow_left₀ hρ.le ht.1.le (n - 1)
    calc
      ρ ^ (n - 1) * (φ ρ - B / ρ ^ n) ≤ ρ ^ (n - 1) * φ t :=
        mul_le_mul_of_nonneg_left hφ_ge (pow_nonneg hρ.le (n - 1))
      _ ≤ t ^ (n - 1) * φ t :=
        mul_le_mul_of_nonneg_right hpow_le (hφ_nonneg t ht_pos)
  have hint_le := setIntegral_mono_on hconst_int hint_ioc measurableSet_Ioc hpt
  rw [setIntegral_const, Measure.real, Real.volume_Ioc,
    ENNReal.toReal_ofReal (by linarith), smul_eq_mul] at hint_le
  have hmono_set : ∫ t in Set.Ioc ρ (2 * ρ), t ^ (n - 1) * φ t ≤
      ∫ t in Set.Ioi (0 : ℝ), t ^ (n - 1) * φ t := by
    refine setIntegral_mono_set hφ_int ?_ hsub_int.eventuallySubset
    rw [EventuallyLE, ae_restrict_iff' measurableSet_Ioi]
    exact Filter.Eventually.of_forall fun t ht ↦
      mul_nonneg (pow_nonneg ht.le (n - 1)) (hφ_nonneg t ht)
  have hn1 : 1 ≤ n := NeZero.pos n
  have hexp : (n - 1) + 1 = n := Nat.sub_add_cancel hn1
  have hmul_lhs : (2 * ρ - ρ) * (ρ ^ (n - 1) * (φ ρ - B / ρ ^ n)) = ρ ^ n * φ ρ - B := by
    have h2ρ : 2 * ρ - ρ = ρ := by ring
    rw [h2ρ, ← mul_assoc, mul_comm ρ (ρ ^ (n - 1)), ← pow_succ, hexp, mul_sub,
      mul_div_cancel₀ B (pow_ne_zero n hρ.ne')]
  linarith [hint_le.trans hmono_set]

/-- Uniform bound in `s > 0` for `dilateRadialKernel n φ s x` at a fixed nonzero `x ∈ ℝⁿ`. -/
private lemma dilateRadialKernel_le_const_div_norm_pow
    {n : ℕ} [NeZero n]
    {φ φ' : ℝ → ℝ} (hφ_nonneg : ∀ ρ > 0, 0 ≤ φ ρ)
    (hφ_deriv : ∀ ρ > 0, HasDerivAt φ (φ' ρ) ρ)
    {B : ℝ} (hB : 0 ≤ B) (hφ'_bound : ∀ ρ > 0, |φ' ρ| ≤ B / ρ ^ (n + 1))
    (hφ_int : IntegrableOn (fun ρ : ℝ ↦ ρ ^ (n - 1) * φ ρ) (Set.Ioi 0))
    {s : ℝ} (hs : 0 < s) {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    dilateRadialKernel n φ s x ≤
      (B + ∫ t in Set.Ioi (0 : ℝ), t ^ (n - 1) * φ t) / ‖x‖ ^ n := by
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hρ_pos : 0 < ‖x‖ / s := div_pos hx_pos hs
  have hbound := pow_mul_profile_le_of_deriv_bound hφ_nonneg hφ_deriv hB hφ'_bound hφ_int hρ_pos
  rw [dilateRadialKernel_def, le_div_iff₀ (pow_pos hx_pos n)]
  calc
    (s⁻¹) ^ n * φ (‖x‖ / s) * ‖x‖ ^ n = (‖x‖ / s) ^ n * φ (‖x‖ / s) := by
      rw [div_eq_mul_inv, mul_pow, inv_pow]
      ring
    _ ≤ B + ∫ t in Set.Ioi (0 : ℝ), t ^ (n - 1) * φ t := hbound

/-- Averaged radial convolution kernel `K_ν(x) = ∫_ℝ s⁻ⁿ φ(‖x‖ / s) dν(s)` in the
random-variance-only regime (`y_j ≡ 0`). -/
private noncomputable def varianceKernel (n : ℕ) (φ : ℝ → ℝ)
    (ν : Measure ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∫ s, dilateRadialKernel n φ s x ∂ν

private lemma varianceKernel_nonneg {n : ℕ} {φ : ℝ → ℝ}
    (hφ_nonneg : ∀ ρ > 0, 0 ≤ φ ρ) (hφ_zero : ∀ ρ ≤ 0, φ ρ = 0)
    (ν : Measure ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ varianceKernel n φ ν x := by
  refine integral_nonneg fun s ↦ ?_
  rcases le_or_gt s 0 with hs0 | hs_pos
  · simp [hφ_zero (‖x‖ / s) (div_nonpos_of_nonneg_of_nonpos (norm_nonneg x) hs0)]
  · exact dilateRadialKernel_nonneg hφ_nonneg hφ_zero hs_pos x

private lemma integrable_dilateRadialKernel_of_deriv_bound
    {n : ℕ} [NeZero n]
    {φ φ' : ℝ → ℝ} (hφ_meas : Measurable φ)
    (hφ_nonneg : ∀ ρ > 0, 0 ≤ φ ρ) (hφ_zero : ∀ ρ ≤ 0, φ ρ = 0)
    (hφ_deriv : ∀ ρ > 0, HasDerivAt φ (φ' ρ) ρ)
    {B : ℝ} (hB : 0 ≤ B) (hφ'_bound : ∀ ρ > 0, |φ' ρ| ≤ B / ρ ^ (n + 1))
    (hφ_int : IntegrableOn (fun ρ : ℝ ↦ ρ ^ (n - 1) * φ ρ) (Set.Ioi 0))
    (ν : Measure ℝ) [IsFiniteMeasure ν]
    (x : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun s : ℝ ↦ dilateRadialKernel n φ s x) ν := by
  have hmeas : Measurable (fun s : ℝ ↦ dilateRadialKernel n φ s x) := by
    simp only [dilateRadialKernel_apply]
    exact (measurable_id.inv.pow_const n).mul (hφ_meas.comp (measurable_const.div measurable_id))
  by_cases hx : x = 0
  · subst hx
    have hzero : (fun s : ℝ ↦ dilateRadialKernel n φ s 0) = 0 := by
      ext s
      simp [hφ_zero 0 le_rfl]
    rw [hzero]
    exact integrable_zero ℝ ℝ ν
  · let C := (B + ∫ t in Set.Ioi (0 : ℝ), t ^ (n - 1) * φ t) / ‖x‖ ^ n
    refine Integrable.mono' (integrable_const C) hmeas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun s ↦ ?_)
    rw [Real.norm_eq_abs]
    rcases le_or_gt s 0 with hs0 | hs_pos
    · have h0 : dilateRadialKernel n φ s x = 0 := by
        simp [hφ_zero (‖x‖ / s) (div_nonpos_of_nonneg_of_nonpos (norm_nonneg x) hs0)]
      rw [h0, abs_zero]
      have hint_nonneg : 0 ≤ ∫ t in Set.Ioi (0 : ℝ), t ^ (n - 1) * φ t :=
        setIntegral_nonneg measurableSet_Ioi fun t ht ↦
          mul_nonneg (pow_nonneg ht.le (n - 1)) (hφ_nonneg t ht)
      exact div_nonneg (add_nonneg hB hint_nonneg) (pow_nonneg (norm_nonneg x) n)
    · rw [abs_of_nonneg (dilateRadialKernel_nonneg hφ_nonneg hφ_zero hs_pos x)]
      exact dilateRadialKernel_le_const_div_norm_pow
        hφ_nonneg hφ_deriv hB hφ'_bound hφ_int hs_pos hx

private lemma measurable_varianceKernel
    {n : ℕ} {φ : ℝ → ℝ} (hφ_meas : Measurable φ) (ν : Measure ℝ) [SFinite ν] :
    Measurable (varianceKernel n φ ν) := by
  have hmeas_pair : Measurable (Function.uncurry fun (x : EuclideanSpace ℝ (Fin n)) (s : ℝ) ↦
      dilateRadialKernel n φ s x) := by
    simp only [dilateRadialKernel_apply]
    refine (measurable_snd.inv.pow_const n).mul ?_
    exact hφ_meas.comp (measurable_fst.norm.div measurable_snd)
  exact (hmeas_pair.stronglyMeasurable.integral_prod_right').measurable

private lemma ennreal_varianceKernel_eq_lintegral
    {n : ℕ} [NeZero n]
    {φ φ' : ℝ → ℝ} (hφ_meas : Measurable φ)
    (hφ_nonneg : ∀ ρ > 0, 0 ≤ φ ρ) (hφ_zero : ∀ ρ ≤ 0, φ ρ = 0)
    (hφ_deriv : ∀ ρ > 0, HasDerivAt φ (φ' ρ) ρ)
    {B : ℝ} (hB : 0 ≤ B) (hφ'_bound : ∀ ρ > 0, |φ' ρ| ≤ B / ρ ^ (n + 1))
    (hφ_int : IntegrableOn (fun ρ : ℝ ↦ ρ ^ (n - 1) * φ ρ) (Set.Ioi 0))
    (ν : Measure ℝ) [IsFiniteMeasure ν]
    (x : EuclideanSpace ℝ (Fin n)) :
    ENNReal.ofReal (varianceKernel n φ ν x) =
      ∫⁻ s, ENNReal.ofReal (dilateRadialKernel n φ s x) ∂ν := by
  rw [varianceKernel, ofReal_integral_eq_lintegral_ofReal
    (integrable_dilateRadialKernel_of_deriv_bound hφ_meas hφ_nonneg hφ_zero hφ_deriv
      hB hφ'_bound hφ_int ν x)
    (Filter.Eventually.of_forall fun s ↦ by
      rcases le_or_gt s 0 with hs0 | hs_pos
      · simp [hφ_zero (‖x‖ / s) (div_nonpos_of_nonneg_of_nonpos (norm_nonneg x) hs0)]
      · exact dilateRadialKernel_nonneg hφ_nonneg hφ_zero hs_pos x)]

private lemma meanOperatorENNReal_eq_lintegral_varianceKernel
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} [NeZero n]
    {φ φ' : ℝ → ℝ} (hφ_meas : Measurable φ)
    (hφ_nonneg : ∀ ρ > 0, 0 ≤ φ ρ) (hφ_zero : ∀ ρ ≤ 0, φ ρ = 0)
    (hφ_deriv : ∀ ρ > 0, HasDerivAt φ (φ' ρ) ρ)
    {B : ℝ} (hB : 0 ≤ B) (hφ'_bound : ∀ ρ > 0, |φ' ρ| ≤ B / ρ ^ (n + 1))
    (hφ_int : IntegrableOn (fun ρ : ℝ ↦ ρ ^ (n - 1) * φ ρ) (Set.Ioi 0))
    {ε : Ω → ℝ} (hε : Measurable ε)
    {y : Ω → EuclideanSpace ℝ (Fin n)} (hy_zero : ∀ ω, y ω = 0)
    (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : Measurable f)
    (x : EuclideanSpace ℝ (Fin n)) :
    meanOperatorENNReal φ ε y ℙ (fun z ↦ ‖f z‖ₑ) x =
      ∫⁻ z, ENNReal.ofReal (varianceKernel n φ (scaleLaw ℙ ε hε : Measure ℝ) (x - z)) *
        ‖f z‖ₑ := by
  rw [meanOperatorENNReal_def]
  have hmeas_prod : Measurable (fun q : Ω × EuclideanSpace ℝ (Fin n) ↦
      ENNReal.ofReal (dilateRadialKernel n φ (ε q.1) (x - q.2)) * ‖f q.2‖ₑ) := by
    simp only [dilateRadialKernel_apply]
    refine (ENNReal.measurable_ofReal.comp ?_).mul (hf.eNorm.comp measurable_snd)
    exact ((hε.comp measurable_fst).inv.pow_const n).mul
      (hφ_meas.comp (((measurable_const.sub measurable_snd).norm).div (hε.comp measurable_fst)))
  have hrew : (∫⁻ ω, ∫⁻ z,
      ENNReal.ofReal (dilateRadialKernel n φ (ε ω) (x - y ω - z)) * ‖f z‖ₑ ∂volume ∂ℙ) =
      ∫⁻ ω, ∫⁻ z,
        ENNReal.ofReal (dilateRadialKernel n φ (ε ω) (x - z)) * ‖f z‖ₑ ∂volume ∂ℙ := by
    congr 1 with ω
    simp only [hy_zero ω, sub_zero]
  rw [hrew, ← lintegral_prod _ hmeas_prod.aemeasurable,
    lintegral_prod_symm _ hmeas_prod.aemeasurable]
  congr 1 with z
  dsimp only
  have hmeas_s : Measurable (fun s : ℝ ↦
      ENNReal.ofReal (dilateRadialKernel n φ s (x - z))) := by
    simp only [dilateRadialKernel_apply]
    exact ENNReal.measurable_ofReal.comp
      ((measurable_id.inv.pow_const n).mul (hφ_meas.comp (measurable_const.div measurable_id)))
  have hmeas_ω : Measurable (fun ω : Ω ↦
      ENNReal.ofReal (dilateRadialKernel n φ (ε ω) (x - z))) := hmeas_s.comp hε
  rw [lintegral_mul_const _ hmeas_ω]
  congr 1
  rw [ennreal_varianceKernel_eq_lintegral hφ_meas hφ_nonneg hφ_zero hφ_deriv hB hφ'_bound hφ_int,
    scaleLaw_coe]
  exact (lintegral_map hmeas_s hε).symm

private lemma integrable_and_integral_varianceKernel
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} [NeZero n]
    {φ φ' : ℝ → ℝ} (hφ : IsIntegrableRadialProfile n φ)
    (hφ_deriv : ∀ ρ > 0, HasDerivAt φ (φ' ρ) ρ)
    {B : ℝ} (hB : 0 ≤ B) (hφ'_bound : ∀ ρ > 0, |φ' ρ| ≤ B / ρ ^ (n + 1))
    {ε : Ω → ℝ} (hε : Measurable ε) (hε_pos : ∀ ω, 0 < ε ω)
    (ℙ : Measure Ω) [IsProbabilityMeasure ℙ] :
    Integrable (varianceKernel n φ (scaleLaw ℙ ε hε : Measure ℝ)) ∧
      ∫ x, varianceKernel n φ (scaleLaw ℙ ε hε : Measure ℝ) x =
        unitSphereMeasure n * ∫ ρ in Set.Ioi (0 : ℝ), ρ ^ (n - 1) * φ ρ := by
  let ν : Measure ℝ := (scaleLaw ℙ ε hε : Measure ℝ)
  have hK_meas : Measurable (varianceKernel n φ ν) :=
    measurable_varianceKernel hφ.measurable ν
  have hK_nonneg : ∀ x, 0 ≤ varianceKernel n φ ν x :=
    varianceKernel_nonneg hφ.nonneg hφ.zero_nonpos ν
  have hmeas_prod : Measurable (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
      ENNReal.ofReal (dilateRadialKernel n φ p.2 p.1)) := by
    simp only [dilateRadialKernel_apply]
    refine ENNReal.measurable_ofReal.comp ?_
    exact ((measurable_snd.inv.pow_const n).mul
      (hφ.measurable.comp (measurable_fst.norm.div measurable_snd)))
  have hrad_int : Integrable (radialKernel φ : EuclideanSpace ℝ (Fin n) → ℝ) :=
    hφ.integrable_radialKernel
  have hrad_nonneg : ∀ w : EuclideanSpace ℝ (Fin n), 0 ≤ radialKernel φ w :=
    radialKernel_nonneg hφ.nonneg hφ.zero_nonpos
  have hlint_eq : ∫⁻ x, ENNReal.ofReal (varianceKernel n φ ν x) =
      ENNReal.ofReal (unitSphereMeasure n * ∫ ρ in Set.Ioi (0 : ℝ), ρ ^ (n - 1) * φ ρ) := by
    calc
      ∫⁻ x, ENNReal.ofReal (varianceKernel n φ ν x)
        = ∫⁻ x, ∫⁻ s, ENNReal.ofReal (dilateRadialKernel n φ s x) ∂ν ∂volume := by
            congr 1 with x
            exact ennreal_varianceKernel_eq_lintegral
              hφ.measurable hφ.nonneg hφ.zero_nonpos hφ_deriv hB hφ'_bound hφ.integrableOn ν x
      _ = ∫⁻ s, ∫⁻ x, ENNReal.ofReal (dilateRadialKernel n φ s x) ∂volume ∂ν := by
            rw [← lintegral_prod _ hmeas_prod.aemeasurable,
              lintegral_prod_symm _ hmeas_prod.aemeasurable]
      _ = ∫⁻ s, ∫⁻ w : EuclideanSpace ℝ (Fin n), ENNReal.ofReal (radialKernel φ w) ∂volume ∂ν := by
            dsimp only [ν]
            rw [scaleLaw_coe, lintegral_map (Measurable.lintegral_prod_left' hmeas_prod) hε,
              lintegral_map measurable_const hε]
            refine lintegral_congr fun ω ↦ ?_
            simpa using lintegral_dilateRadialKernel_mul (f := fun _ ↦ (1 : ℝ≥0∞))
              hφ.measurable (hε_pos ω) 0 0 measurable_const
      _ = ∫⁻ w, ENNReal.ofReal (radialKernel φ w) ∂volume := by
            rw [lintegral_const, measure_univ, mul_one]
      _ = ENNReal.ofReal (∫ w, radialKernel φ w) :=
            (ofReal_integral_eq_lintegral_ofReal hrad_int
              (Filter.Eventually.of_forall hrad_nonneg)).symm
      _ = ENNReal.ofReal (unitSphereMeasure n * ∫ ρ in Set.Ioi (0 : ℝ), ρ ^ (n - 1) * φ ρ) := by
            rw [integral_radialKernel_eq_unitSphereMeasure_mul]
  have hint_K : Integrable (varianceKernel n φ ν) := by
    refine ⟨hK_meas.aestronglyMeasurable, ?_⟩
    dsimp only [HasFiniteIntegral]
    have hnorm : (∫⁻ x, ‖varianceKernel n φ ν x‖ₑ) =
        ∫⁻ x, ENNReal.ofReal (varianceKernel n φ ν x) := by
      congr 1 with x
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hK_nonneg x)]
    rw [hnorm, hlint_eq]
    exact ENNReal.ofReal_lt_top
  refine ⟨hint_K, ?_⟩
  have hof := ofReal_integral_eq_lintegral_ofReal hint_K (Filter.Eventually.of_forall hK_nonneg)
  rw [hlint_eq] at hof
  have hint_nonneg : 0 ≤ unitSphereMeasure n * ∫ ρ in Set.Ioi (0 : ℝ), ρ ^ (n - 1) * φ ρ := by
    rw [← integral_radialKernel_eq_unitSphereMeasure_mul]
    exact integral_nonneg hrad_nonneg
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hK_nonneg) hint_nonneg).mp hof

/-- Hörmander-type gradient difference estimate for `varianceKernel`: for `z ≠ 0` and
`‖x‖ ≥ 2 ‖z‖`, `|K_j(x - z) - K_j(x)| ≤ 2^(n+1) B ‖z‖ / ‖x‖^(n+1)`. -/
private lemma abs_varianceKernel_sub_le
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} [NeZero n]
    {φ φ' : ℝ → ℝ} (hφ : IsIntegrableRadialProfile n φ)
    (hφ_deriv : ∀ ρ > 0, HasDerivAt φ (φ' ρ) ρ)
    {B : ℝ} (hB : 0 ≤ B) (hφ'_bound : ∀ ρ > 0, |φ' ρ| ≤ B / ρ ^ (n + 1))
    {ε : Ω → ℝ} (hε : Measurable ε) (hε_pos : ∀ ω, 0 < ε ω)
    (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
    {z x : EuclideanSpace ℝ (Fin n)} (hz : z ≠ 0) (hx : 2 * ‖z‖ ≤ ‖x‖) :
    |varianceKernel n φ (scaleLaw ℙ ε hε : Measure ℝ) (x - z) -
        varianceKernel n φ (scaleLaw ℙ ε hε : Measure ℝ) x| ≤
      (2 : ℝ) ^ (n + 1) * B * ‖z‖ / ‖x‖ ^ (n + 1) := by
  let ν : Measure ℝ := (scaleLaw ℙ ε hε : Measure ℝ)
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hx_pos : 0 < ‖x‖ := by linarith
  have hxz_ge : ‖x‖ / 2 ≤ ‖x - z‖ := by
    have htri : ‖x‖ ≤ ‖x - z‖ + ‖z‖ := by
      simpa [sub_add_cancel] using norm_add_le (x - z) z
    linarith
  have hpt : ∀ s > 0,
      |dilateRadialKernel n φ s (x - z) - dilateRadialKernel n φ s x| ≤
        (2 : ℝ) ^ (n + 1) * B * ‖z‖ / ‖x‖ ^ (n + 1) := by
    intro s hs
    let a := ‖x - z‖ / s
    let b := ‖x‖ / s
    have ha_ge : ‖x‖ / (2 * s) ≤ a := by
      dsimp only [a]
      rw [div_mul_eq_div_div]
      exact div_le_div_of_nonneg_right hxz_ge hs.le
    have hb_ge : ‖x‖ / (2 * s) ≤ b := by
      dsimp only [b]
      rw [div_mul_eq_div_div]
      exact div_le_div_of_nonneg_right (by linarith) hs.le
    have hlow_pos : 0 < ‖x‖ / (2 * s) := div_pos hx_pos (mul_pos zero_lt_two hs)
    have hconv : Convex ℝ (Set.Icc (min a b) (max a b)) := convex_Icc _ _
    have hderiv_within : ∀ u ∈ Set.Icc (min a b) (max a b),
        HasDerivWithinAt φ (φ' u) (Set.Icc (min a b) (max a b)) u := by
      intro u hu
      have hu_pos : 0 < u := hlow_pos.trans_le ((le_min ha_ge hb_ge).trans hu.1)
      exact (hφ_deriv u hu_pos).hasDerivWithinAt
    have hbound_within : ∀ u ∈ Set.Icc (min a b) (max a b),
        ‖φ' u‖ ≤ B / (‖x‖ / (2 * s)) ^ (n + 1) := by
      intro u hu
      have hu_ge : ‖x‖ / (2 * s) ≤ u := (le_min ha_ge hb_ge).trans hu.1
      have hu_pos : 0 < u := hlow_pos.trans_le hu_ge
      rw [Real.norm_eq_abs]
      refine (hφ'_bound u hu_pos).trans ?_
      exact div_le_div_of_nonneg_left hB (pow_pos hlow_pos (n + 1))
        (pow_le_pow_left₀ hlow_pos.le hu_ge (n + 1))
    have hmvt := hconv.norm_image_sub_le_of_norm_hasDerivWithin_le
      hderiv_within hbound_within (Set.left_mem_Icc.mpr min_le_max)
      (Set.right_mem_Icc.mpr (min_le_max (a := a) (b := b)))
    have hmvt_ab : |φ a - φ b| ≤ B / (‖x‖ / (2 * s)) ^ (n + 1) * |a - b| := by
      rcases le_total a b with hab | hba
      · rw [min_eq_left hab, max_eq_right hab] at hmvt
        simpa [Real.norm_eq_abs, abs_sub_comm] using hmvt
      · rw [min_eq_right hba, max_eq_left hba] at hmvt
        simpa [Real.norm_eq_abs] using hmvt
    have hab_diff : |a - b| ≤ ‖z‖ / s := by
      dsimp only [a, b]
      rw [← sub_div, abs_div, abs_of_pos hs]
      refine div_le_div_of_nonneg_right ?_ hs.le
      simpa [sub_sub_cancel_left, norm_neg] using abs_norm_sub_norm_le (x - z) x
    rw [dilateRadialKernel_def, dilateRadialKernel_def, ← mul_sub, abs_mul,
      abs_of_nonneg (pow_nonneg (inv_nonneg.mpr hs.le) n)]
    calc
      (s⁻¹) ^ n * |φ a - φ b|
        ≤ (s⁻¹) ^ n * (B / (‖x‖ / (2 * s)) ^ (n + 1) * (‖z‖ / s)) :=
            mul_le_mul_of_nonneg_left
              (hmvt_ab.trans (mul_le_mul_of_nonneg_left hab_diff (by positivity)))
              (pow_nonneg (inv_nonneg.mpr hs.le) n)
      _ = (2 : ℝ) ^ (n + 1) * B * ‖z‖ / ‖x‖ ^ (n + 1) *
            ((s⁻¹) ^ n * s ^ (n + 1) / s) := by
            rw [div_pow, mul_pow, div_div_eq_mul_div]
            ring
      _ = (2 : ℝ) ^ (n + 1) * B * ‖z‖ / ‖x‖ ^ (n + 1) := by
            have hs_ne : s ≠ 0 := hs.ne'
            have hcancel : (s⁻¹) ^ n * s ^ (n + 1) / s = 1 := by
              rw [pow_succ, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hs_ne, one_pow, one_mul,
                div_self hs_ne]
            rw [hcancel, mul_one]
  let C := (2 : ℝ) ^ (n + 1) * B * ‖z‖ / ‖x‖ ^ (n + 1)
  have hint_xz : Integrable (fun s : ℝ ↦ dilateRadialKernel n φ s (x - z)) ν :=
    integrable_dilateRadialKernel_of_deriv_bound hφ.measurable hφ.nonneg hφ.zero_nonpos hφ_deriv
      hB hφ'_bound hφ.integrableOn ν (x - z)
  have hint_x : Integrable (fun s : ℝ ↦ dilateRadialKernel n φ s x) ν :=
    integrable_dilateRadialKernel_of_deriv_bound hφ.measurable hφ.nonneg hφ.zero_nonpos hφ_deriv
      hB hφ'_bound hφ.integrableOn ν x
  have hae_pos : ∀ᵐ s ∂ν, 0 < s := by
    have hmeas_nonpos : MeasurableSet ({a : ℝ | ¬0 < a}) :=
      (measurableSet_lt measurable_const measurable_id).compl
    dsimp only [ν]
    rw [ae_iff, scaleLaw_coe, Measure.map_apply hε hmeas_nonpos]
    have hempty : ε ⁻¹' {a | ¬0 < a} = ∅ := by
      ext ω
      simp [hε_pos ω]
    rw [hempty, measure_empty]
  have hae_bound : ∀ᵐ s ∂ν,
      ‖dilateRadialKernel n φ s (x - z) - dilateRadialKernel n φ s x‖ ≤ C := by
    filter_upwards [hae_pos] with s hs
    rw [Real.norm_eq_abs]
    exact hpt s hs
  rw [varianceKernel, varianceKernel, ← integral_sub hint_xz hint_x]
  calc
    |∫ s, (dilateRadialKernel n φ s (x - z) - dilateRadialKernel n φ s x) ∂ν|
      = ‖∫ s, (dilateRadialKernel n φ s (x - z) - dilateRadialKernel n φ s x) ∂ν‖ :=
          (Real.norm_eq_abs _).symm
    _ ≤ C * ν.real Set.univ :=
          norm_integral_le_of_norm_le_const hae_bound
    _ = C := by
          rw [probReal_univ, mul_one]

/-- Polar-coordinate integral of the radial Hörmander majorant `2^(n+1) B ‖z‖ / ‖x‖^(n+1)` over
`{x ∈ ℝⁿ : ‖x‖ ≥ 2 ‖z‖}` equals `2^n B ω_n`. -/
private lemma lintegral_radial_hormander_majorant
    {n : ℕ} [NeZero n] {B : ℝ} (hB : 0 ≤ B)
    {z : EuclideanSpace ℝ (Fin n)} (hz : z ≠ 0) :
    ∫⁻ x in {x : EuclideanSpace ℝ (Fin n) | 2 * ‖z‖ ≤ ‖x‖},
        ENNReal.ofReal ((2 : ℝ) ^ (n + 1) * B * ‖z‖ / ‖x‖ ^ (n + 1)) =
      ENNReal.ofReal ((2 : ℝ) ^ n * B * unitSphereMeasure n) := by
  let c : ℝ := 2 * ‖z‖
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hc_pos : 0 < c := by dsimp only [c]; linarith
  let g : ℝ → ℝ := Set.indicator (Set.Ici c)
    (fun ρ : ℝ ↦ (2 : ℝ) ^ (n + 1) * B * ‖z‖ / ρ ^ (n + 1))
  have hg_rad_eq : ∀ ρ ∈ Set.Ioi (0 : ℝ),
      ρ ^ (n - 1) * g ρ =
        Set.indicator (Set.Ici c) (fun ρ : ℝ ↦ ((2 : ℝ) ^ (n + 1) * B * ‖z‖) * ρ ^ (-2 : ℝ)) ρ := by
    intro ρ hρ
    by_cases hρc : ρ ∈ Set.Ici c
    · dsimp only [g]
      rw [Set.indicator_of_mem hρc, Set.indicator_of_mem hρc]
      have hn1 : 1 ≤ n := NeZero.pos n
      have hexp : (n - 1) + 2 = n + 1 := by omega
      have hρ_ne : ρ ≠ 0 := hρ.ne'
      have hpow_ne : ρ ^ (n - 1) ≠ 0 := pow_ne_zero _ hρ_ne
      calc
        ρ ^ (n - 1) * ((2 : ℝ) ^ (n + 1) * B * ‖z‖ / ρ ^ (n + 1))
          = ((2 : ℝ) ^ (n + 1) * B * ‖z‖) * (ρ ^ (n - 1) / (ρ ^ (n - 1) * ρ ^ 2)) := by
              rw [← hexp, pow_add]
              ring
        _ = ((2 : ℝ) ^ (n + 1) * B * ‖z‖) * ρ ^ (-2 : ℝ) := by
              congr 1
              rw [Real.rpow_neg hρ.le, Real.rpow_two]
              field_simp [hpow_ne]
    · dsimp only [g]
      rw [Set.indicator_of_notMem hρc, Set.indicator_of_notMem hρc, mul_zero]
  have hint_rpow_Ioi : IntegrableOn (fun ρ : ℝ ↦ ρ ^ (-2 : ℝ)) (Set.Ioi c) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hc_pos
  have hint_rpow_Ici : IntegrableOn (fun ρ : ℝ ↦ ρ ^ (-2 : ℝ)) (Set.Ici c) := by
    rwa [integrableOn_Ici_iff_integrableOn_Ioi]
  have hint_ind : IntegrableOn
      (Set.indicator (Set.Ici c) (fun ρ : ℝ ↦ ((2 : ℝ) ^ (n + 1) * B * ‖z‖) * ρ ^ (-2 : ℝ)))
      (Set.Ioi 0) :=
    (IntegrableOn.integrable_indicator
      (hint_rpow_Ici.const_mul ((2 : ℝ) ^ (n + 1) * B * ‖z‖)) measurableSet_Ici).integrableOn
  have hrad_int : IntegrableOn (fun ρ : ℝ ↦ ρ ^ (n - 1) * g ρ) (Set.Ioi 0) :=
    hint_ind.congr_fun (fun ρ hρ ↦ (hg_rad_eq ρ hρ).symm) measurableSet_Ioi
  have hfun_int : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ g ‖x‖) := by
    rw [integrable_fun_norm_addHaar, finrank_euclideanSpace_fin]
    simpa only [smul_eq_mul] using hrad_int
  have hfun_nonneg : ∀ x : EuclideanSpace ℝ (Fin n), 0 ≤ g ‖x‖ := fun _ ↦
    Set.indicator_nonneg (fun ρ _ ↦ div_nonneg
      (mul_nonneg (mul_nonneg (pow_nonneg zero_le_two _) hB) (norm_nonneg z))
      (pow_nonneg (norm_nonneg _) _)) _
  have hind_x : ∀ x : EuclideanSpace ℝ (Fin n),
      Set.indicator {x : EuclideanSpace ℝ (Fin n) | 2 * ‖z‖ ≤ ‖x‖}
        (fun x ↦ ENNReal.ofReal ((2 : ℝ) ^ (n + 1) * B * ‖z‖ / ‖x‖ ^ (n + 1))) x =
      ENNReal.ofReal (g ‖x‖) := by
    intro x
    by_cases hx : 2 * ‖z‖ ≤ ‖x‖
    · have hxc : ‖x‖ ∈ Set.Ici c := hx
      rw [Set.indicator_of_mem hx]
      dsimp only [g]
      rw [Set.indicator_of_mem hxc]
    · have hxc : ‖x‖ ∉ Set.Ici c := hx
      rw [Set.indicator_of_notMem hx]
      dsimp only [g]
      rw [Set.indicator_of_notMem hxc, ENNReal.ofReal_zero]
  have hmeas_dom : MeasurableSet {x : EuclideanSpace ℝ (Fin n) | 2 * ‖z‖ ≤ ‖x‖} :=
    measurableSet_le measurable_const continuous_norm.measurable
  rw [← lintegral_indicator hmeas_dom]
  simp_rw [hind_x]
  rw [← ofReal_integral_eq_lintegral_ofReal hfun_int (Filter.Eventually.of_forall hfun_nonneg)]
  congr 1
  have hpolar := integral_fun_norm_addHaar (μ := (volume : Measure (EuclideanSpace ℝ (Fin n)))) g
  rw [finrank_euclideanSpace_fin] at hpolar
  rw [hpolar, unitSphereMeasure_eq_nat_mul_unitBallVolume, unitBallVolume_def]
  simp only [nsmul_eq_mul, smul_eq_mul]
  have hinter : Set.Ioi (0 : ℝ) ∩ Set.Ici c = Set.Ici c :=
    Set.inter_eq_right.mpr (fun ρ hρ ↦ hc_pos.trans_le hρ)
  rw [← mul_assoc,
    setIntegral_congr_fun measurableSet_Ioi hg_rad_eq,
    setIntegral_indicator measurableSet_Ici,
    hinter,
    integral_Ici_eq_integral_Ioi,
    integral_const_mul,
    integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hc_pos]
  have hc_ne : c ≠ 0 := hc_pos.ne'
  have hval : -c ^ (-2 + 1 : ℝ) / (-2 + 1 : ℝ) = c⁻¹ := by
    norm_num [Real.rpow_neg_one]
  rw [hval]
  dsimp only [c]
  have hz_ne : ‖z‖ ≠ 0 := hz_pos.ne'
  calc
    (n : ℝ) * (volume : Measure (EuclideanSpace ℝ (Fin n))).real (Metric.ball 0 1) *
        ((2 : ℝ) ^ (n + 1) * B * ‖z‖ * (2 * ‖z‖)⁻¹)
      = (2 : ℝ) ^ n * B * ((n : ℝ) *
          (volume : Measure (EuclideanSpace ℝ (Fin n))).real (Metric.ball 0 1)) *
          ((2 * ‖z‖) * (2 * ‖z‖)⁻¹) := by
          rw [pow_succ]
          ring
    _ = (2 : ℝ) ^ n * B * ((n : ℝ) *
          (volume : Measure (EuclideanSpace ℝ (Fin n))).real (Metric.ball 0 1)) := by
          rw [mul_inv_cancel₀ (mul_ne_zero two_ne_zero hz_ne), mul_one]

/-- For an integrable radial profile `φ` differentiable on `(0, ∞)` with derivative `φ'` satisfying
`|φ'(ρ)| ≤ B / ρ^(n+1)` (`B > 0`), in the random-variance-only regime (`y_j ≡ 0`, `ε_j > 0`),
the randomized maximal operator `𝓜` is of weak type `(1, 1)` without assuming self-similarity of
the scale distributions `ν_j`. -/
theorem weakTypeOneOne_randomMaximalOperator_noSelfSimilarity
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} [NeZero n]
    {φ φ' : ℝ → ℝ} (hφ : IsIntegrableRadialProfile n φ)
    (hφ_deriv : ∀ ρ > 0, HasDerivAt φ (φ' ρ) ρ)
    {B : ℝ} (hB : 0 < B) (hφ'_bound : ∀ ρ > 0, |φ' ρ| ≤ B / ρ ^ (n + 1))
    {ε : ℕ → Ω → ℝ} (hε : ∀ j, Measurable (ε j)) (hε_pos : ∀ j ω, 0 < ε j ω)
    {y : ℕ → Ω → EuclideanSpace ℝ (Fin n)} (hy_zero : ∀ j ω, y j ω = 0)
    (ℙ : Measure Ω) [IsProbabilityMeasure ℙ] :
    IsWeakTypeOneOne (randomMaximalOperator φ ε y ℙ) := by
  let K : ℕ → EuclideanSpace ℝ (Fin n) → ℝ := fun j ↦
    varianceKernel n φ (scaleLaw ℙ (ε j) (hε j) : Measure ℝ)
  have hK_meas : ∀ j, Measurable (K j) := fun j ↦
    measurable_varianceKernel hφ.measurable _
  have hK_nonneg : ∀ j x, 0 ≤ K j x := fun j x ↦
    varianceKernel_nonneg hφ.nonneg hφ.zero_nonpos _ x
  have hK_prop : ∀ j, Integrable (K j) ∧
      ∫ x, K j x = unitSphereMeasure n * ∫ ρ in Set.Ioi (0 : ℝ), ρ ^ (n - 1) * φ ρ := fun j ↦
    integrable_and_integral_varianceKernel hφ hφ_deriv hB.le hφ'_bound (hε j) (hε_pos j) ℙ
  let C₁ : ℝ := unitSphereMeasure n * (∫ ρ in Set.Ioi (0 : ℝ), ρ ^ (n - 1) * φ ρ) + 1
  have hC₁_pos : 0 < C₁ := by
    have hnonneg : 0 ≤ unitSphereMeasure n * ∫ ρ in Set.Ioi (0 : ℝ), ρ ^ (n - 1) * φ ρ := by
      rw [← (hK_prop 0).2]
      exact integral_nonneg (hK_nonneg 0)
    dsimp only [C₁]
    linarith
  let C₂ : ℝ := (2 : ℝ) ^ n * B * unitSphereMeasure n
  have hC₂_pos : 0 < C₂ := mul_pos (mul_pos (pow_pos (by norm_num) n) hB) (unitSphereMeasure_pos n)
  have hzo := zo_maximalConvolution_weakTypeOneOne (K := K)
    hK_meas hK_nonneg (fun j ↦ (hK_prop j).1)
    ⟨C₁, hC₁_pos, fun j ↦ by rw [(hK_prop j).2]; dsimp only [C₁]; linarith⟩
    ⟨C₂, hC₂_pos, fun z hz ↦ by
      have hsup_le : ∀ x ∈ {x : EuclideanSpace ℝ (Fin n) | 2 * ‖z‖ ≤ ‖x‖},
          (⨆ j : ℕ, ENNReal.ofReal |K j (x - z) - K j x|) ≤
            ENNReal.ofReal ((2 : ℝ) ^ (n + 1) * B * ‖z‖ / ‖x‖ ^ (n + 1)) := by
        intro x hx
        refine iSup_le fun j ↦ ENNReal.ofReal_le_ofReal ?_
        exact abs_varianceKernel_sub_le hφ hφ_deriv hB.le hφ'_bound
          (hε j) (hε_pos j) ℙ hz hx
      have hmeas_dom : MeasurableSet {x : EuclideanSpace ℝ (Fin n) | 2 * ‖z‖ ≤ ‖x‖} :=
        measurableSet_le measurable_const continuous_norm.measurable
      exact (setLIntegral_mono' hmeas_dom hsup_le).trans_eq
        (lintegral_radial_hormander_majorant hB.le hz)⟩
  obtain ⟨A, hA_pos, hA_bound⟩ := isWeakTypeOneOne_iff.mp hzo
  rw [isWeakTypeOneOne_iff]
  refine ⟨A, hA_pos, fun f hf lam hlam ↦ ?_⟩
  have heq : ∀ x, randomMaximalOperator φ ε y ℙ f x ≤
      ⨆ j : ℕ, ∫⁻ z, ENNReal.ofReal (K j (x - z)) * ‖f z‖ₑ := fun x ↦ by
    rw [randomMaximalOperator_def]
    refine iSup₂_le fun j _ ↦ ?_
    rw [meanOperatorENNReal_eq_lintegral_varianceKernel
      hφ.measurable hφ.nonneg hφ.zero_nonpos hφ_deriv hB.le hφ'_bound hφ.integrableOn
      (hε j) (hy_zero j) ℙ hf x]
    exact le_iSup (fun j ↦ ∫⁻ z, ENNReal.ofReal (K j (x - z)) * ‖f z‖ₑ) j
  refine (measure_mono (fun x hx ↦ ?_)).trans (hA_bound f hf lam hlam)
  exact lt_of_lt_of_le hx (heq x)

private lemma varianceKernel_selfSimilar {n : ℕ} {φ : ℝ → ℝ} (hφ : Measurable φ)
    {ν ν₁ : Measure ℝ} {j : ℕ} (hj : 1 ≤ j)
    (hsim : ν = ν₁.map (fun s : ℝ ↦ (j : ℝ)⁻¹ * s))
    (x : EuclideanSpace ℝ (Fin n)) :
    varianceKernel n φ ν x = (j : ℝ) ^ n * varianceKernel n φ ν₁ ((j : ℝ) • x) := by
  have hj_pos : (0 : ℝ) < j := Nat.cast_pos.mpr (by omega)
  have hmeas_s : Measurable (fun s : ℝ ↦ dilateRadialKernel n φ s x) := by
    simp only [dilateRadialKernel_apply]
    exact (measurable_id.inv.pow_const n).mul (hφ.comp (measurable_const.div measurable_id))
  rw [varianceKernel, hsim,
    integral_map (measurable_const_mul (j : ℝ)⁻¹).aemeasurable hmeas_s.aestronglyMeasurable,
    varianceKernel, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_)
  dsimp only
  rw [dilateRadialKernel_def, dilateRadialKernel_def, mul_inv, inv_inv, mul_pow,
    norm_smul, Real.norm_of_nonneg hj_pos.le,
    show ‖x‖ / ((j : ℝ)⁻¹ * s) = (j : ℝ) * ‖x‖ / s by
      rw [div_eq_mul_inv, mul_inv, inv_inv]; ring]
  ring

/-- For an integrable radial profile `φ` differentiable on `(0, ∞)` with derivative `φ'` satisfying
`|φ'(ρ)| ≤ B / ρ^(n+1)` (`B > 0`), in the random-variance-only regime (`y_j ≡ 0`, `ε_j > 0`) with
self-similar scale laws `ν_j(E) = ν_1(j E)` (`1 ≤ j`), the randomized maximal operator `𝓜` is of
weak type `(1, 1)`. -/
theorem weakTypeOneOne_randomMaximalOperator_selfSimilar
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} [NeZero n]
    {φ φ' : ℝ → ℝ} (hφ : IsIntegrableRadialProfile n φ)
    (hφ_deriv : ∀ ρ > 0, HasDerivAt φ (φ' ρ) ρ)
    {B : ℝ} (hB : 0 < B) (hφ'_bound : ∀ ρ > 0, |φ' ρ| ≤ B / ρ ^ (n + 1))
    {ε : ℕ → Ω → ℝ} (hε : ∀ j, Measurable (ε j)) (hε_pos : ∀ j ω, 0 < ε j ω)
    {y : ℕ → Ω → EuclideanSpace ℝ (Fin n)} (hy_zero : ∀ j ω, y j ω = 0)
    (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
    (hself : ∀ j : ℕ, 1 ≤ j →
      (scaleLaw ℙ (ε j) (hε j) : Measure ℝ) =
        (scaleLaw ℙ (ε 1) (hε 1) : Measure ℝ).map (fun s : ℝ ↦ (j : ℝ)⁻¹ * s)) :
    IsWeakTypeOneOne (randomMaximalOperator φ ε y ℙ) := by
  let K₁ : EuclideanSpace ℝ (Fin n) → ℝ :=
    varianceKernel n φ (scaleLaw ℙ (ε 1) (hε 1) : Measure ℝ)
  let K : ℕ → EuclideanSpace ℝ (Fin n) → ℝ := fun j x ↦
    if 1 ≤ j then (j : ℝ) ^ n * K₁ ((j : ℝ) • x) else K₁ x
  have hK₁_meas : Measurable K₁ := measurable_varianceKernel hφ.measurable _
  have hK₁_nonneg : ∀ x, 0 ≤ K₁ x := varianceKernel_nonneg hφ.nonneg hφ.zero_nonpos _
  have hK₁_prop :=
    integrable_and_integral_varianceKernel hφ hφ_deriv hB.le hφ'_bound (hε 1) (hε_pos 1) ℙ
  have hK_meas : ∀ j, Measurable (K j) := fun j ↦ by
    dsimp only [K]
    split_ifs
    · exact measurable_const.mul (hK₁_meas.comp (measurable_const_smul (j : ℝ)))
    · exact hK₁_meas
  have hK_nonneg : ∀ j x, 0 ≤ K j x := fun j x ↦ by
    dsimp only [K]
    split_ifs
    · exact mul_nonneg (pow_nonneg (Nat.cast_nonneg j) n) (hK₁_nonneg _)
    · exact hK₁_nonneg x
  have hK_int_prop : ∀ j, Integrable (K j) ∧
      ∫ x, K j x = unitSphereMeasure n * ∫ ρ in Set.Ioi (0 : ℝ), ρ ^ (n - 1) * φ ρ := by
    intro j
    dsimp only [K]
    split_ifs with hj
    · have hj_pos : (0 : ℝ) < j := Nat.cast_pos.mpr (by omega)
      have hj_ne : ((j : ℝ) ^ n) ≠ 0 := pow_ne_zero n hj_pos.ne'
      have hcomp_int : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ K₁ ((j : ℝ) • x)) := by
        simpa using hK₁_prop.1.comp_smul hj_pos.ne'
      have hscale := Measure.integral_comp_smul_of_nonneg
        (μ := (volume : Measure (EuclideanSpace ℝ (Fin n)))) K₁ (R := (j : ℝ)) (hR := hj_pos.le)
      rw [finrank_euclideanSpace_fin, smul_eq_mul, hK₁_prop.2] at hscale
      refine ⟨hcomp_int.const_mul _, ?_⟩
      rw [integral_const_mul, hscale]
      field_simp [hj_ne]
    · exact hK₁_prop
  let C₁ : ℝ := unitSphereMeasure n * (∫ ρ in Set.Ioi (0 : ℝ), ρ ^ (n - 1) * φ ρ) + 1
  have hC₁_pos : 0 < C₁ := by
    have hnonneg : 0 ≤ unitSphereMeasure n * ∫ ρ in Set.Ioi (0 : ℝ), ρ ^ (n - 1) * φ ρ := by
      rw [← hK₁_prop.2]
      exact integral_nonneg hK₁_nonneg
    dsimp only [C₁]
    linarith
  let C₂ : ℝ := (2 : ℝ) ^ n * B * unitSphereMeasure n
  have hC₂_pos : 0 < C₂ := mul_pos (mul_pos (pow_pos (by norm_num) n) hB) (unitSphereMeasure_pos n)
  have hzo := zo_maximalConvolution_weakTypeOneOne (K := K)
    hK_meas hK_nonneg (fun j ↦ (hK_int_prop j).1)
    ⟨C₁, hC₁_pos, fun j ↦ by rw [(hK_int_prop j).2]; dsimp only [C₁]; linarith⟩
    ⟨C₂, hC₂_pos, fun z hz ↦ by
      have hsup_le : ∀ x ∈ {x : EuclideanSpace ℝ (Fin n) | 2 * ‖z‖ ≤ ‖x‖},
          (⨆ j : ℕ, ENNReal.ofReal |K j (x - z) - K j x|) ≤
            ENNReal.ofReal ((2 : ℝ) ^ (n + 1) * B * ‖z‖ / ‖x‖ ^ (n + 1)) := by
        intro x hx
        refine iSup_le fun j ↦ ENNReal.ofReal_le_ofReal ?_
        dsimp only [K]
        split_ifs with hj
        · have hj_pos : (0 : ℝ) < j := Nat.cast_pos.mpr (by omega)
          have hjz : (j : ℝ) • z ≠ 0 := smul_ne_zero hj_pos.ne' hz
          have hjx : 2 * ‖(j : ℝ) • z‖ ≤ ‖(j : ℝ) • x‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg hj_pos.le]
            calc
              2 * ((j : ℝ) * ‖z‖) = (j : ℝ) * (2 * ‖z‖) := by ring
              _ ≤ (j : ℝ) * ‖x‖ := mul_le_mul_of_nonneg_left hx hj_pos.le
          have hsub1 := abs_varianceKernel_sub_le hφ hφ_deriv hB.le hφ'_bound
            (hε 1) (hε_pos 1) ℙ hjz hjx
          rw [← mul_sub, abs_mul, abs_of_nonneg (pow_nonneg hj_pos.le n), smul_sub]
          calc
            (j : ℝ) ^ n * |K₁ ((j : ℝ) • x - (j : ℝ) • z) - K₁ ((j : ℝ) • x)|
              ≤ (j : ℝ) ^ n *
                  ((2 : ℝ) ^ (n + 1) * B * ‖(j : ℝ) • z‖ / ‖(j : ℝ) • x‖ ^ (n + 1)) :=
                mul_le_mul_of_nonneg_left hsub1 (pow_nonneg hj_pos.le n)
            _ = (2 : ℝ) ^ (n + 1) * B * ‖z‖ / ‖x‖ ^ (n + 1) := by
                rw [norm_smul, norm_smul, Real.norm_of_nonneg hj_pos.le, mul_pow]
                have hj_ne : (j : ℝ) ≠ 0 := hj_pos.ne'
                field_simp [hj_ne]
                ring
        · exact abs_varianceKernel_sub_le hφ hφ_deriv hB.le hφ'_bound
            (hε 1) (hε_pos 1) ℙ hz hx
      have hmeas_dom : MeasurableSet {x : EuclideanSpace ℝ (Fin n) | 2 * ‖z‖ ≤ ‖x‖} :=
        measurableSet_le measurable_const continuous_norm.measurable
      exact (setLIntegral_mono' hmeas_dom hsup_le).trans_eq
        (lintegral_radial_hormander_majorant hB.le hz)⟩
  obtain ⟨A, hA_pos, hA_bound⟩ := isWeakTypeOneOne_iff.mp hzo
  rw [isWeakTypeOneOne_iff]
  refine ⟨A, hA_pos, fun f hf lam hlam ↦ ?_⟩
  have heq : ∀ x, randomMaximalOperator φ ε y ℙ f x ≤
      ⨆ j : ℕ, ∫⁻ z, ENNReal.ofReal (K j (x - z)) * ‖f z‖ₑ := fun x ↦ by
    rw [randomMaximalOperator_def]
    refine iSup₂_le fun j hj ↦ ?_
    rw [meanOperatorENNReal_eq_lintegral_varianceKernel
      hφ.measurable hφ.nonneg hφ.zero_nonpos hφ_deriv hB.le hφ'_bound hφ.integrableOn
      (hε j) (hy_zero j) ℙ hf x]
    have hK_eq : ∀ u, varianceKernel n φ (scaleLaw ℙ (ε j) (hε j) : Measure ℝ) u = K j u := by
      intro u
      dsimp only [K]
      simp only [hj, ↓reduceIte]
      exact varianceKernel_selfSimilar hφ.measurable hj (hself j hj) u
    simp_rw [hK_eq]
    exact le_iSup (fun j ↦ ∫⁻ z, ENNReal.ofReal (K j (x - z)) * ‖f z‖ₑ) j
  exact (measure_mono (fun x hx ↦ lt_of_lt_of_le hx (heq x))).trans (hA_bound f hf lam hlam)

end RandomVarianceKernels

end Papers.arxiv_2101_07867
