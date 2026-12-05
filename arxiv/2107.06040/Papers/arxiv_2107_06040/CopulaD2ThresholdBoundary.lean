module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingya Long, Zhengbang Li, Wei Zhang,
   Qizhai Li, "The Cauchy Combination Test under Arbitrary Dependence Structures",
   arXiv:2107.06040 (v4), https://arxiv.org/abs/2107.06040. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Probability.Copula.Measure
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2107_06040.CopulaD2Boundary

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Probability.CDF
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Condition (D2) Sharp Thresholds for Cuadras–Augé and Normal Copulas

Formal counterexamples demonstrating sharpness of the Condition (D2) parameter and exponent bounds
for the Cuadras–Augé and Normal copula families (`TSA-MAIN-With-Details-With_supp.tex:250–279`,
Theorem 4 in v4):

1. **Comonotonic Cuadras–Augé (`θ = 1`) across `0 < γ ≤ 1`**: Condition (D2) fails for every
   `γ ∈ (0, 1]` under equal weights, with an inhabited witness on `(ℝ, unitUniformMeasure)`.
2. **Sharp Cuadras–Augé thresholds (`0 ≤ θ < 1`)**: Condition (D2) fails at the sharp equal-weight
   threshold `γ = 1 - θ` (which holds regardless of `m(t)` since `ω_i m = 1`) and at
   `γ = 2(1 - θ) / (4 - θ)` when `m(t) = max 2 ⌊t^{γ/2}⌋₊ = Θ(t^{γ/2})` (under v4's
   `m = o(t^{γ/2})` rate, general-weight failure occurs for `γ > 2(1 - θ) / (4 - θ)`).
3. **Normal copula (`0 ≤ ρ < 1`) above threshold**: Condition (D2) fails for
   `(1 - ρ) / (1 + ρ) < γ ≤ 1` under equal weights and `(1 - ρ) / (2 + ρ) < γ ≤ 1` under
   general weights `ω_t = ![1/2, 1/2, 0, ...]`, with inhabited equicorrelated Gaussian witnesses for
   every `ρ ∈ [0, 1)`.

## Main declarations

- `Papers.arxiv_2107_06040.cuadrasAugeCopula_one_not_satisfiesCondD2`
- `Papers.arxiv_2107_06040.cuadrasAugeCopula_one_counterexample`
- `Papers.arxiv_2107_06040.cuadrasAugeCopula_uniformWeights_threshold_not_satisfiesCondD2`
- `Papers.arxiv_2107_06040.cuadrasAugeCopula_generalWeights_threshold_not_satisfiesCondD2`
- `Papers.arxiv_2107_06040.normalCopula_not_satisfiesCondD2_uniform_above`
- `Papers.arxiv_2107_06040.normalCopula_generalWeights_not_satisfiesCondD2_above`
- `Papers.arxiv_2107_06040.normalCopula_equicorrelated_uniform_counterexample`
- `Papers.arxiv_2107_06040.normalCopula_equicorrelated_generalWeights_counterexample`

## Source correspondence

- `TSA-MAIN-With-Details-With_supp.tex` (`arXiv:2107.06040v4`), Section 2.2 (lines 250–279) and
  Supplementary Materials.

## Formalization notes

- Refutes the unrestricted claim (`TSA-MAIN-With-Details-With_supp.tex:277–279`) that Condition
  (D2) holds for all `0 < γ ≤ 1`, arbitrary `IsCctWeights` weights, and boundary `θ = 1`.
-/

public section

noncomputable section

namespace Papers.arxiv_2107_06040

open Filter MeasureTheory ProbabilityTheory Real Set Asymptotics TauCeti.Probability
open scoped ENNReal NNReal Topology

/-! ### 1. Comonotonic & Sharp Threshold Counterexamples for Cuadras–Augé -/

private lemma uniformWeights_quadrant_args_eq {m : ℕ} (hm : 2 ≤ m) {t δ : ℝ}
    (ht : 0 < t) (hδ : 0 < δ) (ht_div : 1 / (δ * t) ≤ 1) :
    (uniformCctWeights m ⟨0, by omega⟩ / π) * ((m : ℝ) / t) = 1 / (π * t) ∧
    min ((uniformCctWeights m ⟨1, by omega⟩ / π) * ((m : ℝ) / (δ * t))) 1 =
      1 / (π * (δ * t)) := by
  have hm_ne : (m : ℝ) ≠ 0 := by positivity
  have ha_eq : (uniformCctWeights m ⟨0, by omega⟩ / π) * ((m : ℝ) / t) = 1 / (π * t) := by
    simp [uniformCctWeights_apply]; field_simp [hm_ne, pi_ne_zero, ht.ne']
  have hb_eq : (uniformCctWeights m ⟨1, by omega⟩ / π) * ((m : ℝ) / (δ * t)) =
      1 / (π * (δ * t)) := by
    simp [uniformCctWeights_apply]; field_simp [hm_ne, pi_ne_zero, hδ.ne', ht.ne']
  have hdt1 : 1 ≤ δ * t := (div_le_one (mul_pos hδ ht)).mp ht_div
  have hpi1 : (1 : ℝ) ≤ π := by linarith [Real.pi_gt_three]
  have hb_le1 : (uniformCctWeights m ⟨1, by omega⟩ / π) * ((m : ℝ) / (δ * t)) ≤ 1 := by
    rw [hb_eq]; exact div_le_one_of_le₀ (by nlinarith) (by positivity)
  exact ⟨ha_eq, (min_eq_left hb_le1).trans hb_eq⟩

/-- **Failure of (D2) at `θ = 1` for Cuadras–Augé** for all `0 < γ ≤ 1` and equal weights. -/
theorem cuadrasAugeCopula_one_not_satisfiesCondD2 {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {p : ∀ t : ℝ, Fin (max 2 ⌊t ^ (γ / 2)⌋₊) → Ω → ℝ}
    (hC : ∀ᶠ t in atTop, HasPairwiseCopulas P (p t)
      (fun _ _ ↦ cuadrasAugeCopula 1 ⟨zero_le_one, le_rfl⟩)) :
    let m : ℝ → ℕ := fun t ↦ max 2 ⌊t ^ (γ / 2)⌋₊
    ¬ SatisfiesCondD2 P γ m (fun t ↦ uniformCctWeights (m t)) p := by
  intro m
  have hm2 : ∀ᶠ t in atTop, 2 ≤ m t := Eventually.of_forall fun t ↦ le_max_left _ _
  refine condD2_refute_from_quadrant_event hm2 hC (eventually_uniformCctWeights_max_two m hm2)
    (tendsto_max_two_floor_div_t hγ0 hγ1) (hc := zero_lt_one)
    fun δ hδ_pos hδ_zero hδt ↦ ?_
  have hrpow_gt : ∀ᶠ t : ℝ in atTop, π < t ^ γ :=
    (tendsto_rpow_atTop hγ0).eventually (eventually_gt_atTop π)
  filter_upwards [eventually_gt_atTop (1 : ℝ), hrpow_gt,
    ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hδt).eventually
      (Iic_mem_nhds zero_lt_one)] with
    t ht1 hpow ht_div ht hδ hδ1 hmt ha _ hb'
  obtain ⟨ha_eq, hb'_eq⟩ := uniformWeights_quadrant_args_eq hmt ht hδ ht_div
  left
  rw [cuadrasAugeCopula_apply 1 ⟨zero_le_one, le_rfl⟩]; dsimp only
  rw [ha_eq, hb'_eq]
  have hle : 1 / (π * t) ≤ 1 / (π * (δ t * t)) :=
    div_le_div_of_nonneg_left zero_le_one (by positivity)
      (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left ht.le hδ1) pi_pos.le)
  rw [min_eq_left hle, Real.rpow_one, sub_self, Real.rpow_zero, mul_one]
  rw [one_mul, Real.rpow_add ht, Real.rpow_one]
  have heq : 1 / (t * t ^ γ) < 1 / (π * t) ↔ π * t < t * t ^ γ :=
    div_lt_div_iff₀ (mul_pos ht (Real.rpow_pos_of_pos ht _)) (by positivity) |>.trans (by simp)
  exact heq.mpr ((mul_lt_mul_of_pos_right hpow ht).trans_eq (mul_comm _ _))

/-- **Inhabited counterexample for Cuadras–Augé (D2) at `θ = 1`**: on `(ℝ, unitUniformMeasure)`,
identical coordinates `p t i u = u` realize `HasPairwiseCopulas ... (cuadrasAugeCopula 1)` and
refute `(D2)` for every `γ ∈ (0, 1]`. -/
theorem cuadrasAugeCopula_one_counterexample {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    let h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    let m : ℝ → ℕ := fun t ↦ max 2 ⌊t ^ (γ / 2)⌋₊
    let p : ∀ t, Fin (m t) → ℝ → ℝ := fun _ _ u ↦ u
    (fun t : ℝ ↦ (m t : ℝ)) =O[atTop] (fun t : ℝ ↦ t ^ (γ / 2)) ∧
      (∀ᶠ t in atTop, IsCctWeights (uniformCctWeights (m t))) ∧
      (∀ t, HasPairwiseCopulas unitUniformMeasure (p t)
        (fun _ _ ↦ cuadrasAugeCopula 1 h1)) ∧
      ¬ SatisfiesCondD2 unitUniformMeasure γ m (fun t ↦ uniformCctWeights (m t)) p := by
  intro h1 m p
  have hm2 : ∀ᶠ t in atTop, 2 ≤ m t := Eventually.of_forall fun t ↦ le_max_left _ _
  have hC : ∀ t, HasPairwiseCopulas unitUniformMeasure (p t)
      (fun _ _ ↦ cuadrasAugeCopula 1 h1) := fun t ↦ by
    have hpid : p t = fun _ ↦ id := rfl
    rw [hpid, hasPairwiseCopulas_iff_jointCdf (fun _ ↦ aemeasurable_id)]
    refine ⟨fun _ ↦ HasLaw.id, fun _ _ _ u v ↦ ?_⟩
    have hpre : {ω : ℝ | id ω ≤ u ∧ id ω ≤ v} = Iic (min u v) := by
      ext ω; simp [le_min_iff]
    rw [hpre, ← cdf_eq_real, cdf_unitUniformMeasure, cuadrasAugeCopula_one, Copula.cdf_def,
      Copula.frechetUpper_apply]
    simp only [Set.coe_projIcc, min_comm 1 u, min_comm 1 v]
    rcases le_total u v with huv | hvu
    · simp only [min_eq_left huv]
      have : max 0 (min u 1) ≤ max 0 (min v 1) := max_le_max_left 0 (min_le_min huv le_rfl)
      exact (min_eq_left this).symm
    · simp only [min_eq_right hvu]
      have : max 0 (min v 1) ≤ max 0 (min u 1) := max_le_max_left 0 (min_le_min hvu le_rfl)
      exact (min_eq_right this).symm
  exact ⟨max_two_floor_rpow_isBigO hγ0, eventually_uniformCctWeights_max_two m hm2, hC,
    cuadrasAugeCopula_one_not_satisfiesCondD2 hγ0 hγ1 (Eventually.of_forall hC)⟩

/-- **Sharp equal-weight threshold failure of (D2) for Cuadras–Augé (`0 ≤ θ < 1`) at
`γ = 1 - θ`**, showing that `0 < γ < 1 - θ` in `cuadrasAugeCopula_uniformWeights_satisfiesCondD2`
is sharp. -/
theorem cuadrasAugeCopula_uniformWeights_threshold_not_satisfiesCondD2
    {θ : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ < 1)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {p : ∀ t : ℝ, Fin (max 2 ⌊t ^ ((1 - θ) / 2)⌋₊) → Ω → ℝ}
    (hC : ∀ᶠ t in atTop, HasPairwiseCopulas P (p t)
      (fun _ _ ↦ cuadrasAugeCopula θ ⟨hθ₀, hθ₁.le⟩)) :
    let m : ℝ → ℕ := fun t ↦ max 2 ⌊t ^ ((1 - θ) / 2)⌋₊
    ¬ SatisfiesCondD2 P (1 - θ) m (fun t ↦ uniformCctWeights (m t)) p := by
  intro m
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ₁
  have hm2 : ∀ᶠ t in atTop, 2 ≤ m t := Eventually.of_forall fun t ↦ le_max_left _ _
  refine condD2_refute_from_quadrant_event hm2 hC (eventually_uniformCctWeights_max_two m hm2)
    (tendsto_max_two_floor_div_t h1θ (by linarith)) (hc := zero_lt_one)
    fun δ hδ_pos hδ_zero hδt ↦ ?_
  have hδ_pow_zero : Tendsto (fun t ↦ δ t ^ (1 - θ)) atTop (𝓝 0) := by
    have h0 : (0 : ℝ) ^ (1 - θ) = 0 := Real.zero_rpow h1θ.ne'
    exact (((Real.continuous_rpow_const h1θ.le).tendsto 0).comp hδ_zero).congr
      (fun _ ↦ rfl) |>.trans (by rw [h0])
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hδt).eventually
      (Iic_mem_nhds zero_lt_one),
    hδ_pow_zero.eventually (Iio_mem_nhds (by positivity : 0 < 1 / π ^ (2 - θ)))] with
    t ht1 ht_div hδ_pow_lt ht hδ hδ1 hmt ha _ hb'
  obtain ⟨ha_eq, hb'_eq⟩ := uniformWeights_quadrant_args_eq hmt ht hδ ht_div
  left
  rw [cuadrasAugeCopula_apply θ ⟨hθ₀, hθ₁.le⟩]; dsimp only
  rw [ha_eq, hb'_eq]
  have hle : 1 / (π * t) ≤ 1 / (π * (δ t * t)) :=
    div_le_div_of_nonneg_left zero_le_one (by positivity)
      (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left ht.le hδ1) pi_pos.le)
  rw [min_eq_left hle, Real.mul_rpow (by positivity) (by positivity), ← mul_assoc,
    ← Real.rpow_add_of_nonneg (by positivity) hθ₀ h1θ.le, show θ + (1 - θ) = 1 by ring,
    Real.rpow_one]
  have h_id : (1 / (π * t)) * (1 / (π * (δ t * t))) ^ (1 - θ) =
      (1 / (π ^ (2 - θ) * δ t ^ (1 - θ))) * (1 / t ^ (1 + (1 - θ))) := by
    simp only [one_div]
    rw [Real.inv_rpow (by positivity), Real.mul_rpow pi_pos.le (mul_pos hδ ht).le,
      Real.mul_rpow hδ.le ht.le]
    have hpi_pow : π * π ^ (1 - θ) = π ^ (2 - θ) := by
      conv_lhs => lhs; rw [← Real.rpow_one π]
      rw [← Real.rpow_add pi_pos]; congr 1; ring
    have ht_pow : t * t ^ (1 - θ) = t ^ (1 + (1 - θ)) := by
      conv_lhs => lhs; rw [← Real.rpow_one t]
      rw [← Real.rpow_add ht]
    calc (π * t)⁻¹ * (π ^ (1 - θ) * (δ t ^ (1 - θ) * t ^ (1 - θ)))⁻¹
        = (π * π ^ (1 - θ) * δ t ^ (1 - θ))⁻¹ * (t * t ^ (1 - θ))⁻¹ := by ring
      _ = (π ^ (2 - θ) * δ t ^ (1 - θ))⁻¹ * (t ^ (1 + (1 - θ)))⁻¹ := by rw [hpi_pow, ht_pow]
  rw [h_id, one_mul]
  have hcoeff_gt : 1 < 1 / (π ^ (2 - θ) * δ t ^ (1 - θ)) := by
    rw [one_lt_div (by positivity)]
    have := mul_lt_mul_of_pos_left hδ_pow_lt (Real.rpow_pos_of_pos pi_pos (2 - θ))
    rwa [mul_div_cancel₀ _ (Real.rpow_pos_of_pos pi_pos (2 - θ)).ne'] at this
  simpa only [one_mul] using
    mul_lt_mul_of_pos_right hcoeff_gt (one_div_pos.mpr (Real.rpow_pos_of_pos ht (1 + (1 - θ))))

/-- **Sharp general-weight threshold failure of (D2) for Cuadras–Augé (`0 ≤ θ < 1`) at
`γ = 2 (1 - θ) / (4 - θ)`** under `ω_t = ![1/2, 1/2, 0, ...]`. -/
theorem cuadrasAugeCopula_generalWeights_threshold_not_satisfiesCondD2
    {θ : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ < 1)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {p : ∀ t : ℝ, Fin (max 2 ⌊t ^ ((2 * (1 - θ) / (4 - θ)) / 2)⌋₊) → Ω → ℝ}
    (hC : ∀ᶠ t in atTop, HasPairwiseCopulas P (p t)
      (fun _ _ ↦ cuadrasAugeCopula θ ⟨hθ₀, hθ₁.le⟩)) :
    let γ : ℝ := 2 * (1 - θ) / (4 - θ)
    let m : ℝ → ℕ := fun t ↦ max 2 ⌊t ^ (γ / 2)⌋₊
    let ω : ∀ t, Fin (m t) → ℝ := fun _ j ↦ if (j : ℕ) < 2 then 1 / 2 else 0
    ¬ SatisfiesCondD2 P γ m ω p := by
  intro γ m ω
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ₁
  have h4θ : 0 < 4 - θ := by linarith
  have hγ0 : 0 < γ := div_pos (mul_pos zero_lt_two h1θ) h4θ
  have hγ1 : γ ≤ 1 := (div_le_one h4θ).mpr (by linarith)
  have hm2 : ∀ᶠ t in atTop, 2 ≤ m t := Eventually.of_forall fun t ↦ le_max_left _ _
  refine condD2_refute_from_quadrant_event hm2 hC
    (Eventually.of_forall fun t ↦ isCctWeights_two_support (le_max_left 2 _))
    (tendsto_max_two_floor_div_t hγ0 hγ1) (hc := zero_lt_one)
    fun δ hδ_pos hδ_zero hδt ↦ ?_
  have hδ_pow_zero : Tendsto (fun t ↦ δ t ^ (1 - θ)) atTop (𝓝 0) := by
    have h0 : (0 : ℝ) ^ (1 - θ) = 0 := Real.zero_rpow h1θ.ne'
    exact (((Real.continuous_rpow_const h1θ.le).tendsto 0).comp hδ_zero).congr
      (fun _ ↦ rfl) |>.trans (by rw [h0])
  have h_gap_top : ∀ᶠ t : ℝ in atTop, 4 * π < t ^ ((3 / 2 : ℝ) * γ) :=
    (tendsto_rpow_atTop (by positivity : 0 < (3 / 2 : ℝ) * γ)).eventually
      (eventually_gt_atTop (4 * π))
  filter_upwards [eventually_gt_atTop (1 : ℝ), half_rpow_le_max_two_floor hγ0, h_gap_top,
    hδ_pow_zero.eventually (Iio_mem_nhds (by positivity : 0 < 1 / (4 * π) ^ (2 - θ)))] with
    t ht1 hm_lo hpow_gt hδ_pow_lt ht hδ hδ1 hmt ha _ hb'
  have hω0 : ω t ⟨0, by omega⟩ = 1 / 2 := by dsimp only [ω]; norm_num
  have hω1 : ω t ⟨1, by omega⟩ = 1 / 2 := by dsimp only [ω]; norm_num
  have h_pow_diff : t ^ (γ / 2 - 1) = t ^ (γ / 2) / t := by
    rw [Real.rpow_sub ht, Real.rpow_one]
  have ha_ge : (1 / (4 * π)) * t ^ (γ / 2 - 1) ≤
      (ω t ⟨0, by omega⟩ / π) * ((m t : ℝ) / t) := by
    rw [hω0, h_pow_diff]
    calc (1 / (4 * π)) * (t ^ (γ / 2) / t) = (1 / 2 / π) * (((1 / 2 : ℝ) * t ^ (γ / 2)) / t) := by
          ring
      _ ≤ (1 / 2 / π) * ((m t : ℝ) / t) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hm_lo ht.le) (by positivity)
  have hb_ge : (1 / (4 * π)) * (δ t)⁻¹ * t ^ (γ / 2 - 1) ≤
      (ω t ⟨1, by omega⟩ / π) * ((m t : ℝ) / (δ t * t)) := by
    rw [hω1, h_pow_diff]
    calc (1 / (4 * π)) * (δ t)⁻¹ * (t ^ (γ / 2) / t) =
          (1 / 2 / π) * (((1 / 2 : ℝ) * t ^ (γ / 2)) / (δ t * t)) := by
          field_simp [pi_ne_zero, hδ.ne', ht.ne']; ring
      _ ≤ (1 / 2 / π) * ((m t : ℝ) / (δ t * t)) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hm_lo (by positivity))
            (by positivity)
  left
  rw [cuadrasAugeCopula_apply θ ⟨hθ₀, hθ₁.le⟩]; dsimp only
  set a := (ω t ⟨0, by omega⟩ / π) * ((m t : ℝ) / t)
  set b' := min ((ω t ⟨1, by omega⟩ / π) * ((m t : ℝ) / (δ t * t))) 1
  have ha_le_b' : a ≤ b' := by
    refine le_min ?_ ha.2
    dsimp only [a]; rw [hω0, hω1]
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (mul_pos hδ ht)
        (mul_le_of_le_one_left ht.le hδ1)) (by positivity)
  rw [min_eq_left ha_le_b', Real.mul_rpow ha.1 hb'.1, ← mul_assoc,
    ← Real.rpow_add_of_nonneg ha.1 hθ₀ h1θ.le, show θ + (1 - θ) = 1 by ring, Real.rpow_one]
  by_cases hb1 : 1 ≤ (ω t ⟨1, by omega⟩ / π) * ((m t : ℝ) / (δ t * t))
  · have hb'1 : b' = 1 := min_eq_right hb1
    rw [hb'1, Real.one_rpow, mul_one]
    have hlt_inv : 1 * (1 / t ^ (1 + γ)) < (1 / (4 * π)) * t ^ (γ / 2 - 1) := by
      rw [one_mul, one_div, ← Real.rpow_neg ht.le]
      have hsplit : -(1 + γ) = (γ / 2 - 1) - (3 / 2 : ℝ) * γ := by ring
      rw [show t ^ (-(1 + γ)) = t ^ (γ / 2 - 1) / t ^ ((3 / 2 : ℝ) * γ) by
        rw [hsplit, Real.rpow_sub ht]]
      rw [div_lt_iff₀ (Real.rpow_pos_of_pos ht _)]
      have h1_lt : 1 < (1 / (4 * π)) * t ^ ((3 / 2 : ℝ) * γ) := by
        rw [one_div_mul_eq_div, one_lt_div (by positivity)]
        exact hpow_gt
      calc t ^ (γ / 2 - 1) < t ^ (γ / 2 - 1) * ((1 / (4 * π)) * t ^ ((3 / 2 : ℝ) * γ)) :=
            lt_mul_of_one_lt_right (Real.rpow_pos_of_pos ht _) h1_lt
        _ = (1 / (4 * π)) * t ^ (γ / 2 - 1) * t ^ ((3 / 2 : ℝ) * γ) := by ring
    exact hlt_inv.trans_le ha_ge
  · have hb'_eq : b' = (ω t ⟨1, by omega⟩ / π) * ((m t : ℝ) / (δ t * t)) :=
      min_eq_left (le_of_not_ge hb1)
    have hb'_rpow : ((1 / (4 * π)) * (δ t)⁻¹ * t ^ (γ / 2 - 1)) ^ (1 - θ) ≤ b' ^ (1 - θ) := by
      rw [hb'_eq]
      exact Real.rpow_le_rpow (by positivity) hb_ge h1θ.le
    have hexp_eq : (γ / 2 - 1) + (γ / 2 - 1) * (1 - θ) = -(1 + γ) := by
      have hγ_mul : γ * (4 - θ) = 2 * (1 - θ) := by
        dsimp only [γ]; field_simp [h4θ.ne']
      linarith
    have h_prod_id :
        ((1 / (4 * π)) * t ^ (γ / 2 - 1)) *
          ((1 / (4 * π)) * (δ t)⁻¹ * t ^ (γ / 2 - 1)) ^ (1 - θ) =
        (1 / ((4 * π) ^ (2 - θ) * δ t ^ (1 - θ))) * (1 / t ^ (1 + γ)) := by
      rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg ht.le _),
        Real.mul_rpow (by positivity) (inv_nonneg.mpr hδ.le),
        Real.inv_rpow hδ.le, ← Real.rpow_mul ht.le]
      have hpi_pow : (1 / (4 * π)) * (1 / (4 * π)) ^ (1 - θ) = 1 / (4 * π) ^ (2 - θ) := by
        rw [one_div (4 * π), one_div ((4 * π) ^ (2 - θ)), Real.inv_rpow (by positivity), ← mul_inv]
        congr 1
        conv_lhs => lhs; rw [← Real.rpow_one (4 * π)]
        rw [← Real.rpow_add (by positivity : 0 < 4 * π)]
        congr 1; ring
      have ht_pow : t ^ (γ / 2 - 1) * t ^ ((γ / 2 - 1) * (1 - θ)) = 1 / t ^ (1 + γ) := by
        rw [← Real.rpow_add ht, hexp_eq, one_div, Real.rpow_neg ht.le]
      calc (1 / (4 * π)) * t ^ (γ / 2 - 1) *
            ((1 / (4 * π)) ^ (1 - θ) * (δ t ^ (1 - θ))⁻¹ * t ^ ((γ / 2 - 1) * (1 - θ)))
          = ((1 / (4 * π)) * (1 / (4 * π)) ^ (1 - θ)) * (δ t ^ (1 - θ))⁻¹ *
              (t ^ (γ / 2 - 1) * t ^ ((γ / 2 - 1) * (1 - θ))) := by ring
        _ = (1 / (4 * π) ^ (2 - θ)) * (δ t ^ (1 - θ))⁻¹ * (1 / t ^ (1 + γ)) := by
            rw [hpi_pow, ht_pow]
        _ = (1 / ((4 * π) ^ (2 - θ) * δ t ^ (1 - θ))) * (1 / t ^ (1 + γ)) := by ring
    have hcoeff_gt : 1 < 1 / ((4 * π) ^ (2 - θ) * δ t ^ (1 - θ)) := by
      rw [one_lt_div (by positivity)]
      have := mul_lt_mul_of_pos_left hδ_pow_lt (Real.rpow_pos_of_pos (by positivity : 0 < 4 * π)
        (2 - θ))
      rwa [mul_div_cancel₀ _ (Real.rpow_pos_of_pos (by positivity : 0 < 4 * π)
        (2 - θ)).ne'] at this
    have hlt_lhs : 1 * (1 / t ^ (1 + γ)) <
        ((1 / (4 * π)) * t ^ (γ / 2 - 1)) *
          ((1 / (4 * π)) * (δ t)⁻¹ * t ^ (γ / 2 - 1)) ^ (1 - θ) := by
      rw [h_prod_id]
      exact mul_lt_mul_of_pos_right hcoeff_gt (one_div_pos.mpr (Real.rpow_pos_of_pos ht _))
    exact hlt_lhs.trans_le (mul_le_mul ha_ge hb'_rpow (by positivity) ha.1)

/-! ### 2. Above-Threshold Counterexamples for Normal Copula (`0 ≤ ρ < 1`) -/

private lemma log_div_rpow_tendsto_zero {a : ℝ} (ha : 0 < a) :
    Tendsto (fun t : ℝ ↦ Real.log t / t ^ a) atTop (𝓝 0) := by
  have h1 : Tendsto (fun y : ℝ ↦ Real.log y / y) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have h2 : (fun t : ℝ ↦ Real.log t / t ^ a) =ᶠ[atTop]
      (fun t : ℝ ↦ (Real.log (t ^ a) / t ^ a) / a) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [Real.log_rpow ht]
    field_simp [ha.ne']
  rw [← zero_div a]
  exact ((h1.comp (tendsto_rpow_atTop ha)).div_const a).congr' h2.symm

private lemma normalCopula_diag_lower_bound {ρ y₀ C₀ c₀ δb u t γ K' : ℝ}
    (hρ₁ : ρ < 1) (h1ρ : 0 < 1 + ρ) (hδb_mem : ρ ∈ Icc (-δb) δb) (hc₀_def : c₀ = max 1 C₀)
    (hhsand : ∀ y ∈ Ioo 0 y₀,
      (gaussianReal 0 1).quantile (1 - y) ≤ Real.sqrt (Real.log (1 / y ^ 2)))
    (hC₀ : ∀ c ≥ C₀,
      ∀ {Ω' : Type} [MeasurableSpace Ω'] {P' : Measure Ω'} {X Y : Ω' → ℝ} {ρ' : ℝ},
        ρ' ∈ Icc (-δb) δb →
        HasLaw (fun ω ↦ WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then X ω else Y ω))
          (multivariateGaussian 0 (bivariateCovMatrix 1 1 ρ')) P' →
        dist (P'.real {ω | c < X ω ∧ c < Y ω} / bivariateNormalTailAsymp ρ' c) 1 < 1 / 2)
    (hu_pos : 0 < u) (hu_y₀ : u < y₀) (hu_exp : u < Real.exp (-c₀ ^ 2 / 2)) (hu_lt1 : u < 1)
    (ht_pos : 0 < t)
    (hlog_u_pos : 0 < Real.log (1 / u))
    (hK'_eq : (1 / 2 : ℝ) * bivariateNormalTailAsymp ρ (Real.sqrt (Real.log (1 / u ^ 2))) =
      (K' / 4) * (Real.log (1 / u))⁻¹ * u ^ (2 / (1 + ρ)))
    (h_u_gt : 1 / t ^ (1 + γ) < (K' / 4) * (Real.log (1 / u))⁻¹ * u ^ (2 / (1 + ρ))) :
    1 * (1 / t ^ (1 + γ)) <
      normalCopula ρ ⟨by linarith, hρ₁⟩ ⟨u, ⟨hu_pos.le, hu_lt1.le⟩⟩
        ⟨u, ⟨hu_pos.le, hu_lt1.le⟩⟩ := by
  rw [← Copula.cdf_of_mem_Icc _ ⟨hu_pos.le, hu_lt1.le⟩ ⟨hu_pos.le, hu_lt1.le⟩,
    normalCopula_cdf_apply ⟨by linarith, hρ₁⟩ ⟨hu_pos, hu_lt1⟩ ⟨hu_pos, hu_lt1⟩]
  set ca : ℝ := Real.sqrt (Real.log (1 / u ^ 2))
  have hlog_sq : Real.log (1 / u ^ 2) = 2 * Real.log (1 / u) := by
    rw [one_div, one_div, Real.log_inv, Real.log_inv, Real.log_pow]; ring
  have hca_sq : ca ^ 2 = 2 * Real.log (1 / u) := by
    rw [← hlog_sq]; exact Real.sq_sqrt (by rw [hlog_sq]; linarith)
  have hca_ge : c₀ ≤ ca := by
    have hl : Real.log u < -c₀ ^ 2 / 2 := (Real.log_lt_iff_lt_exp hu_pos).mpr hu_exp
    have hinv : Real.log (1 / u) = -Real.log u := by rw [one_div, Real.log_inv]
    have hsq_lt : c₀ ^ 2 < ca ^ 2 := by rw [hca_sq, hinv]; linarith
    have hc0_nn : 0 ≤ c₀ := hc₀_def ▸ le_trans zero_le_one (le_max_left _ _)
    nlinarith [Real.sqrt_nonneg (Real.log (1 / u ^ 2))]
  have hca_ge_C₀ : C₀ ≤ ca := (hc₀_def ▸ le_max_right 1 C₀).trans hca_ge
  have hq_le : (gaussianReal 0 1).quantile (1 - u) ≤ ca := hhsand u ⟨hu_pos, hu_y₀⟩
  have hsub_ca : {z : EuclideanSpace ℝ (Fin 2) | ca < z 0 ∧ ca < z 1} ⊆
      {z : EuclideanSpace ℝ (Fin 2) |
        (gaussianReal 0 1).quantile (1 - u) < z 0 ∧
        (gaussianReal 0 1).quantile (1 - u) < z 1} :=
    fun _ hz ↦ ⟨hq_le.trans_lt hz.1, hq_le.trans_lt hz.2⟩
  have h_prob_mono :
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) (bivariateCovMatrix 1 1 ρ)).real
        {z : EuclideanSpace ℝ (Fin 2) | ca < z 0 ∧ ca < z 1} ≤
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) (bivariateCovMatrix 1 1 ρ)).real
        {z : EuclideanSpace ℝ (Fin 2) |
          (gaussianReal 0 1).quantile (1 - u) < z 0 ∧
          (gaussianReal 0 1).quantile (1 - u) < z 1} :=
    measureReal_mono hsub_ca (measure_ne_top _ _)
  have hlaw_id :
      HasLaw (fun z : EuclideanSpace ℝ (Fin 2) ↦
          WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then z 0 else z 1))
        (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) (bivariateCovMatrix 1 1 ρ))
        (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) (bivariateCovMatrix 1 1 ρ)) := by
    have hfn : (fun z : EuclideanSpace ℝ (Fin 2) ↦
        WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then z 0 else z 1)) = id := by
      ext z i; fin_cases i <;> simp
    rw [hfn]; exact HasLaw.id
  have hdist := hC₀ ca hca_ge_C₀ hδb_mem hlaw_id
  have h1ρ' : 0 < 1 - ρ := sub_pos.mpr hρ₁
  have hca_pos : 0 < ca := lt_of_lt_of_le (hc₀_def ▸ lt_of_lt_of_le zero_lt_one (le_max_left _ _))
    hca_ge
  have h_asymp_pos : 0 < bivariateNormalTailAsymp ρ ca := by
    rw [bivariateNormalTailAsymp_def]; positivity
  rw [Real.dist_eq, abs_lt] at hdist
  have h_half_asymp : (1 / 2 : ℝ) * bivariateNormalTailAsymp ρ ca <
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) (bivariateCovMatrix 1 1 ρ)).real
        {z : EuclideanSpace ℝ (Fin 2) | ca < z 0 ∧ ca < z 1} := by
    have hdiv := (lt_div_iff₀ h_asymp_pos).mp (by linarith [hdist.1] :
      (1 / 2 : ℝ) <
        (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) (bivariateCovMatrix 1 1 ρ)).real
          {z : EuclideanSpace ℝ (Fin 2) | ca < z 0 ∧ ca < z 1} /
          bivariateNormalTailAsymp ρ ca)
    simpa [mul_comm] using hdiv
  have _ := h1ρ
  have _ := ht_pos
  have _ := hlog_u_pos
  linarith [hK'_eq, h_u_gt, h_prob_mono]

/-- **Above-threshold failure of (D2) for the Normal copula (`0 ≤ ρ < 1`) under equal weights**:
whenever `(1 - ρ) / (1 + ρ) < γ ≤ 1` (in particular, at `γ = 1` for every `ρ ∈ [0, 1)`), any
pairwise Normal copula family with constant nonnegative correlation `ρ` fails `(D2)` with
`m(t) = max 2 ⌊t^{γ/2}⌋₊` and `ω_i = 1 / m(t)`. -/
theorem normalCopula_not_satisfiesCondD2_uniform_above
    {ρ γ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1)
    (hγ_lb : (1 - ρ) / (1 + ρ) < γ) (hγ1 : γ ≤ 1)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {p : ∀ t : ℝ, Fin (max 2 ⌊t ^ (γ / 2)⌋₊) → Ω → ℝ}
    (hC : ∀ᶠ t in atTop, HasPairwiseCopulas P (p t)
      (fun _ _ ↦ normalCopula ρ ⟨by linarith, hρ₁⟩)) :
    let m : ℝ → ℕ := fun t ↦ max 2 ⌊t ^ (γ / 2)⌋₊
    ¬ SatisfiesCondD2 P γ m (fun t ↦ uniformCctWeights (m t)) p := by
  intro m
  have h1ρ : 0 < 1 + ρ := by linarith
  have hγ0 : 0 < γ := lt_of_le_of_lt (div_nonneg (sub_nonneg.mpr hρ₁.le) h1ρ.le) hγ_lb
  have hm2 : ∀ᶠ t in atTop, 2 ≤ m t := Eventually.of_forall fun t ↦ le_max_left _ _
  let δb : ℝ := max ρ (1 / 2)
  have hδb0 : 0 < δb := by positivity
  have hδb1 : δb < 1 := max_lt hρ₁ (by norm_num)
  have hρ_mem_b : ρ ∈ Icc (-δb) δb := ⟨by linarith [le_max_left ρ (1 / 2)], le_max_left _ _⟩
  obtain ⟨y₀, hy₀, hsand⟩ := lemma2_ii_upper_exists
  obtain ⟨C₀, hC₀⟩ := proposition1_berman_bivariate_normal_tail hδb0 hδb1 (1 / 2) (by norm_num)
  let c₀ : ℝ := max 1 C₀
  let K : ℝ := (2 * π * Real.sqrt (1 - ρ))⁻¹ * (1 + ρ) ^ ((3 : ℝ) / 2)
  have hK0 : 0 < K := by positivity
  have hexp_gap : 0 < (1 + γ) - 2 / (1 + ρ) := by
    rw [sub_pos, div_lt_iff₀ h1ρ]; rw [div_lt_iff₀ h1ρ] at hγ_lb; linarith
  have h_log_lim : Tendsto (fun t : ℝ ↦ Real.log (π * t) / t ^ ((1 + γ) - 2 / (1 + ρ)))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ ↦ Real.log π / t ^ ((1 + γ) - 2 / (1 + ρ))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_rpow_atTop hexp_gap)
    have h2 := h1.add (log_div_rpow_tendsto_zero hexp_gap)
    rw [add_zero] at h2
    refine h2.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun t ht ↦ ?_)
    dsimp only
    rw [← add_div, ← Real.log_mul pi_ne_zero ht.ne']
  refine condD2_refute_from_quadrant_event hm2 hC (eventually_uniformCctWeights_max_two m hm2)
    (tendsto_max_two_floor_div_t hγ0 hγ1) (hc := zero_lt_one)
    fun δ hδ_pos hδ_zero hδt ↦ ?_
  have h_a_small : ∀ᶠ t : ℝ in atTop, 1 / (π * t) < min y₀ (min (Real.exp (-c₀ ^ 2 / 2)) 1) :=
    ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
      (tendsto_id.const_mul_atTop pi_pos)).eventually
      (Iio_mem_nhds (lt_min hy₀ (lt_min (Real.exp_pos _) zero_lt_one)))
  filter_upwards [eventually_gt_atTop (1 : ℝ), h_a_small,
    h_log_lim.eventually (Iio_mem_nhds (by positivity : 0 < K * π ^ (-(2 / (1 + ρ))) / 4)),
    ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hδt).eventually
      (Iic_mem_nhds zero_lt_one)] with
    t ht1 ha_sm h_log_bd ht_div ht hδ hδ1 hmt ha _ hb'
  obtain ⟨ha_eq, hb'_eq⟩ := uniformWeights_quadrant_args_eq hmt ht hδ ht_div
  left
  set u := 1 / (π * t)
  have hu_pos : 0 < u := by positivity
  have hu_y₀ : u < y₀ := ha_sm.trans_le (min_le_left _ _)
  have hu_exp : u < Real.exp (-c₀ ^ 2 / 2) :=
    ha_sm.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hu_lt1 : u < 1 := ha_sm.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hu_le_b' : u ≤ min ((uniformCctWeights (m t) ⟨1, by omega⟩ / π) *
      ((m t : ℝ) / (δ t * t))) 1 := by
    rw [hb'_eq]
    exact div_le_div_of_nonneg_left zero_le_one (by positivity)
      (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left ht.le hδ1) pi_pos.le)
  have hC_mono : normalCopula ρ ⟨by linarith, hρ₁⟩ ⟨u, ⟨hu_pos.le, hu_lt1.le⟩⟩
      ⟨u, ⟨hu_pos.le, hu_lt1.le⟩⟩ ≤ normalCopula ρ ⟨by linarith, hρ₁⟩ ⟨_, ha⟩ ⟨_, hb'⟩ :=
    ((normalCopula ρ ⟨by linarith, hρ₁⟩).mono_left (Subtype.mk_le_mk.mpr ha_eq.ge) _).trans
      ((normalCopula ρ ⟨by linarith, hρ₁⟩).mono_right _ (Subtype.mk_le_mk.mpr hu_le_b'))
  have hlog_u : 1 / u = π * t := by dsimp only [u]; rw [one_div_one_div]
  have hlog_pos : 0 < Real.log (1 / u) := by
    rw [hlog_u]; exact Real.log_pos (by nlinarith [Real.pi_gt_three, ht1])
  have h_asymp_eq :
      (1 / 2 : ℝ) * bivariateNormalTailAsymp ρ (Real.sqrt (Real.log (1 / u ^ 2))) =
        (K / 4) * (Real.log (1 / u))⁻¹ * u ^ (2 / (1 + ρ)) := by
    have hlog_sq : Real.log (1 / u ^ 2) = 2 * Real.log (1 / u) := by
      rw [one_div, one_div, Real.log_inv, Real.log_inv, Real.log_pow]; ring
    have hsq_ca : Real.sqrt (Real.log (1 / u ^ 2)) ^ 2 = 2 * Real.log (1 / u) := by
      rw [← hlog_sq]; exact Real.sq_sqrt (by rw [hlog_sq]; linarith)
    rw [bivariateNormalTailAsymp_def, hsq_ca]
    have hexp_eq : Real.exp (-(2 * Real.log (1 / u)) / (1 + ρ)) = u ^ (2 / (1 + ρ)) := by
      have harg : -(2 * Real.log (1 / u)) / (1 + ρ) = Real.log u * (2 / (1 + ρ)) := by
        rw [one_div, Real.log_inv]; ring
      rw [harg, ← Real.rpow_def_of_pos hu_pos]
    rw [hexp_eq]
    dsimp only [K]
    field_simp [hlog_pos.ne', (Real.sqrt_pos.mpr (by linarith : 0 < 1 - ρ)).ne', pi_ne_zero]
    ring
  have h_gt_inv : 1 / t ^ (1 + γ) < (K / 4) * (Real.log (1 / u))⁻¹ * u ^ (2 / (1 + ρ)) := by
    rw [hlog_u]
    have hu_pow : u ^ (2 / (1 + ρ)) = π ^ (-(2 / (1 + ρ))) * t ^ (-(2 / (1 + ρ))) := by
      dsimp only [u]
      rw [one_div, Real.inv_rpow (mul_pos pi_pos ht).le, Real.mul_rpow pi_pos.le ht.le,
        Real.rpow_neg pi_pos.le, Real.rpow_neg ht.le]; ring
    have hlt_mul : Real.log (π * t) <
        (K * π ^ (-(2 / (1 + ρ))) / 4) * t ^ ((1 + γ) - 2 / (1 + ρ)) :=
      (div_lt_iff₀ (Real.rpow_pos_of_pos ht _)).mp h_log_bd
    have hgt1 : 1 < (K * π ^ (-(2 / (1 + ρ))) / 4) * t ^ ((1 + γ) - 2 / (1 + ρ)) /
        Real.log (π * t) :=
      (one_lt_div (by rwa [← hlog_u])).mpr hlt_mul
    have hexp_split : t ^ (-(2 / (1 + ρ))) =
        t ^ ((1 + γ) - 2 / (1 + ρ)) * (t ^ (1 + γ))⁻¹ := by
      rw [← Real.rpow_neg ht.le, ← Real.rpow_add ht]; congr 1; ring
    have h1 := mul_lt_mul_of_pos_right hgt1 (inv_pos.mpr (Real.rpow_pos_of_pos ht (1 + γ)))
    rw [one_mul, ← one_div] at h1
    refine h1.trans_eq ?_
    rw [hu_pow, hexp_split]; ring
  exact (normalCopula_diag_lower_bound hρ₁ h1ρ hρ_mem_b rfl hsand
    (fun c hc {_} _ {_} {_} {_} {ρ'} hρ' hlaw ↦ hC₀ c hc hρ' hlaw)
    hu_pos hu_y₀ hu_exp hu_lt1 ht hlog_pos h_asymp_eq h_gt_inv).trans_le hC_mono

/-- **Above-threshold failure of (D2) for the Normal copula (`0 ≤ ρ < 1`) under general weights**:
whenever `(1 - ρ) / (2 + ρ) < γ ≤ 1`, any pairwise Normal copula family with correlation `ρ`
fails `(D2)` with `m(t) = max 2 ⌊t^{γ/2}⌋₊` and `ω_t = ![1/2, 1/2, 0, ...]`. -/
theorem normalCopula_generalWeights_not_satisfiesCondD2_above
    {ρ γ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1)
    (hγ_lb : (1 - ρ) / (2 + ρ) < γ) (hγ1 : γ ≤ 1)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {p : ∀ t : ℝ, Fin (max 2 ⌊t ^ (γ / 2)⌋₊) → Ω → ℝ}
    (hC : ∀ᶠ t in atTop, HasPairwiseCopulas P (p t)
      (fun _ _ ↦ normalCopula ρ ⟨by linarith, hρ₁⟩)) :
    let m : ℝ → ℕ := fun t ↦ max 2 ⌊t ^ (γ / 2)⌋₊
    let ω : ∀ t, Fin (m t) → ℝ := fun _ j ↦ if (j : ℕ) < 2 then 1 / 2 else 0
    ¬ SatisfiesCondD2 P γ m ω p := by
  intro m ω
  have h1ρ : 0 < 1 + ρ := by linarith
  have h2ρ : 0 < 2 + ρ := by linarith
  have hγ0 : 0 < γ := lt_of_le_of_lt (div_nonneg (sub_nonneg.mpr hρ₁.le) h2ρ.le) hγ_lb
  have hm2 : ∀ᶠ t in atTop, 2 ≤ m t := Eventually.of_forall fun t ↦ le_max_left _ _
  let δb : ℝ := max ρ (1 / 2)
  have hδb0 : 0 < δb := by positivity
  have hδb1 : δb < 1 := max_lt hρ₁ (by norm_num)
  have hρ_mem_b : ρ ∈ Icc (-δb) δb := ⟨by linarith [le_max_left ρ (1 / 2)], le_max_left _ _⟩
  obtain ⟨y₀, hy₀, hsand⟩ := lemma2_ii_upper_exists
  obtain ⟨C₀, hC₀⟩ := proposition1_berman_bivariate_normal_tail hδb0 hδb1 (1 / 2) (by norm_num)
  let c₀ : ℝ := max 1 C₀
  let K : ℝ := (2 * π * Real.sqrt (1 - ρ))⁻¹ * (1 + ρ) ^ ((3 : ℝ) / 2)
  let Kcoeff : ℝ := K * (4 * π) ^ (-(2 / (1 + ρ)))
  have hKcoeff0 : 0 < Kcoeff := by positivity
  have hexp_gap : 0 < (1 + γ) - (2 - γ) / (1 + ρ) := by
    rw [sub_pos, div_lt_iff₀ h1ρ]; rw [div_lt_iff₀ h2ρ] at hγ_lb; linarith
  have h_log_lim : Tendsto (fun t : ℝ ↦
      Real.log (4 * π * t ^ (1 - γ / 2)) / t ^ ((1 + γ) - (2 - γ) / (1 + ρ)))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ ↦ Real.log (4 * π) / t ^ ((1 + γ) - (2 - γ) / (1 + ρ)))
        atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_rpow_atTop hexp_gap)
    have h2 := h1.add ((log_div_rpow_tendsto_zero hexp_gap).const_mul (1 - γ / 2))
    rw [mul_zero, add_zero] at h2
    refine h2.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun t ht ↦ ?_)
    dsimp only
    rw [mul_div_assoc', ← Real.log_rpow ht, ← add_div,
      ← Real.log_mul (by positivity) (Real.rpow_pos_of_pos ht _).ne']
  refine condD2_refute_from_quadrant_event hm2 hC
    (Eventually.of_forall fun t ↦ isCctWeights_two_support (le_max_left 2 _))
    (tendsto_max_two_floor_div_t hγ0 hγ1) (hc := zero_lt_one)
    fun δ hδ_pos hδ_zero hδt ↦ ?_
  have h_u_lim : Tendsto (fun t : ℝ ↦ (1 / (4 * π)) * t ^ (γ / 2 - 1)) atTop (𝓝 0) := by
    have h0 := (tendsto_rpow_neg_atTop (by linarith : 0 < 1 - γ / 2)).const_mul (1 / (4 * π))
    rw [mul_zero] at h0
    refine h0.congr fun t ↦ ?_
    rw [show -(1 - γ / 2) = γ / 2 - 1 by ring]
  have h_u_small : ∀ᶠ t : ℝ in atTop,
      (1 / (4 * π)) * t ^ (γ / 2 - 1) < min y₀ (min (Real.exp (-c₀ ^ 2 / 2)) 1) :=
    h_u_lim.eventually (Iio_mem_nhds (lt_min hy₀ (lt_min (Real.exp_pos _) zero_lt_one)))
  filter_upwards [eventually_gt_atTop (1 : ℝ), half_rpow_le_max_two_floor hγ0, h_u_small,
    h_log_lim.eventually (Iio_mem_nhds (by positivity : 0 < Kcoeff / 4)),
    ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hδt).eventually
      (Iic_mem_nhds zero_lt_one)] with
    t ht1 hm_lo hu_sm h_log_bd _ ht hδ hδ1 hmt ha _ hb'
  have hω0 : ω t ⟨0, by omega⟩ = 1 / 2 := by dsimp only [ω]; norm_num
  have hω1 : ω t ⟨1, by omega⟩ = 1 / 2 := by dsimp only [ω]; norm_num
  set u := (1 / (4 * π)) * t ^ (γ / 2 - 1)
  have hu_pos : 0 < u := by positivity
  have hu_y₀ : u < y₀ := hu_sm.trans_le (min_le_left _ _)
  have hu_exp : u < Real.exp (-c₀ ^ 2 / 2) :=
    hu_sm.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hu_lt1 : u < 1 := hu_sm.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hu_le_a : u ≤ (ω t ⟨0, by omega⟩ / π) * ((m t : ℝ) / t) := by
    have hdiff : t ^ (γ / 2 - 1) = t ^ (γ / 2) / t := by rw [Real.rpow_sub ht, Real.rpow_one]
    rw [hω0]; dsimp only [u]; rw [hdiff]
    calc (1 / (4 * π)) * (t ^ (γ / 2) / t)
        = (1 / 2 / π) * (((1 / 2 : ℝ) * t ^ (γ / 2)) / t) := by ring
      _ ≤ (1 / 2 / π) * ((m t : ℝ) / t) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hm_lo ht.le) (by positivity)
  have ha_le_b' : (ω t ⟨0, by omega⟩ / π) * ((m t : ℝ) / t) ≤
      min ((ω t ⟨1, by omega⟩ / π) * ((m t : ℝ) / (δ t * t))) 1 := by
    refine le_min ?_ ha.2
    rw [hω0, hω1]
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (mul_pos hδ ht)
        (mul_le_of_le_one_left ht.le hδ1)) (by positivity)
  have hC_mono : normalCopula ρ ⟨by linarith, hρ₁⟩ ⟨u, ⟨hu_pos.le, hu_lt1.le⟩⟩
      ⟨u, ⟨hu_pos.le, hu_lt1.le⟩⟩ ≤ normalCopula ρ ⟨by linarith, hρ₁⟩ ⟨_, ha⟩ ⟨_, hb'⟩ :=
    ((normalCopula ρ ⟨by linarith, hρ₁⟩).mono_left (Subtype.mk_le_mk.mpr hu_le_a) _).trans
      ((normalCopula ρ ⟨by linarith, hρ₁⟩).mono_right _
        (Subtype.mk_le_mk.mpr (hu_le_a.trans ha_le_b')))
  left
  have hinv_u : 1 / u = 4 * π * t ^ (1 - γ / 2) := by
    dsimp only [u]
    rw [one_div, mul_inv, one_div, inv_inv, ← Real.rpow_neg ht.le,
      show -(γ / 2 - 1) = 1 - γ / 2 by ring]
  have hlog_pos : 0 < Real.log (1 / u) := by
    rw [hinv_u]
    have hrp : 1 ≤ t ^ (1 - γ / 2) := Real.one_le_rpow ht1.le (by linarith)
    exact Real.log_pos (by nlinarith [Real.pi_gt_three])
  have h_asymp_eq :
      (1 / 2 : ℝ) * bivariateNormalTailAsymp ρ (Real.sqrt (Real.log (1 / u ^ 2))) =
        (K / 4) * (Real.log (1 / u))⁻¹ * u ^ (2 / (1 + ρ)) := by
    have hlog_sq : Real.log (1 / u ^ 2) = 2 * Real.log (1 / u) := by
      rw [one_div, one_div, Real.log_inv, Real.log_inv, Real.log_pow]; ring
    have hsq_ca : Real.sqrt (Real.log (1 / u ^ 2)) ^ 2 = 2 * Real.log (1 / u) := by
      rw [← hlog_sq]; exact Real.sq_sqrt (by rw [hlog_sq]; linarith)
    rw [bivariateNormalTailAsymp_def, hsq_ca]
    have hexp_eq : Real.exp (-(2 * Real.log (1 / u)) / (1 + ρ)) = u ^ (2 / (1 + ρ)) := by
      have harg : -(2 * Real.log (1 / u)) / (1 + ρ) = Real.log u * (2 / (1 + ρ)) := by
        rw [one_div, Real.log_inv]; ring
      rw [harg, ← Real.rpow_def_of_pos hu_pos]
    rw [hexp_eq]
    dsimp only [K]
    field_simp [hlog_pos.ne', (Real.sqrt_pos.mpr (by linarith : 0 < 1 - ρ)).ne', pi_ne_zero]
    ring
  have h_gt_inv : 1 / t ^ (1 + γ) < (K / 4) * (Real.log (1 / u))⁻¹ * u ^ (2 / (1 + ρ)) := by
    rw [hinv_u]
    have hu_pow : u ^ (2 / (1 + ρ)) =
        (4 * π) ^ (-(2 / (1 + ρ))) * t ^ (-((2 - γ) / (1 + ρ))) := by
      dsimp only [u]
      rw [one_div, Real.mul_rpow (inv_nonneg.mpr (by positivity)) (Real.rpow_nonneg ht.le _),
        Real.inv_rpow (by positivity), ← Real.rpow_mul ht.le, Real.rpow_neg (by positivity)]
      congr 2; ring
    have hlt_mul : Real.log (4 * π * t ^ (1 - γ / 2)) <
        (Kcoeff / 4) * t ^ ((1 + γ) - (2 - γ) / (1 + ρ)) :=
      (div_lt_iff₀ (Real.rpow_pos_of_pos ht _)).mp h_log_bd
    have hgt1 : 1 < (Kcoeff / 4) * t ^ ((1 + γ) - (2 - γ) / (1 + ρ)) /
        Real.log (4 * π * t ^ (1 - γ / 2)) :=
      (one_lt_div (by rwa [← hinv_u])).mpr hlt_mul
    have hexp_split : t ^ (-((2 - γ) / (1 + ρ))) =
        t ^ ((1 + γ) - (2 - γ) / (1 + ρ)) * (t ^ (1 + γ))⁻¹ := by
      rw [← Real.rpow_neg ht.le, ← Real.rpow_add ht]; congr 1; ring
    have h1 := mul_lt_mul_of_pos_right hgt1 (inv_pos.mpr (Real.rpow_pos_of_pos ht (1 + γ)))
    rw [one_mul, ← one_div] at h1
    refine h1.trans_eq ?_
    dsimp only [Kcoeff]
    rw [hu_pow, hexp_split]; ring
  exact (normalCopula_diag_lower_bound hρ₁ h1ρ hρ_mem_b rfl hsand
    (fun c hc {_} _ {_} {_} {_} {ρ'} hρ' hlaw ↦ hC₀ c hc hρ' hlaw)
    hu_pos hu_y₀ hu_exp hu_lt1 ht hlog_pos h_asymp_eq h_gt_inv).trans_le hC_mono

/-! ### 3. Inhabited Equicorrelated Gaussian Witnesses (`0 ≤ ρ < 1`) -/

private lemma integral_gaussianReal_cexp (t : ℝ) :
    ∫ y : ℝ, Complex.exp (((t * y : ℝ) : ℂ) * Complex.I) ∂gaussianReal 0 1 =
      Complex.exp (-((t ^ 2 : ℝ) : ℂ) / 2) := by
  have hcf := ProbabilityTheory.charFun_gaussianReal (μ := 0) (v := 1) t
  rw [MeasureTheory.charFun_apply_real] at hcf
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub, NNReal.coe_one,
    Complex.ofReal_one, one_mul] at hcf
  simpa [Complex.ofReal_mul, Complex.ofReal_pow, neg_div] using hcf

private lemma integral_prod_infinitePi_cexp (a b c : ℝ) {i j : ℕ} (hij : i ≠ j) :
    let μ₀ : Measure ℝ := gaussianReal 0 1
    let μInf : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ ↦ gaussianReal 0 1)
    ∫ x : ℝ × (ℕ → ℝ),
        Complex.exp (((a * x.1 + b * x.2 i + c * x.2 j : ℝ) : ℂ) * Complex.I) ∂(μ₀.prod μInf) =
      Complex.exp (-(((a ^ 2 + b ^ 2 + c ^ 2 : ℝ) : ℂ) / 2)) := by
  intro μ₀ μInf
  have hint_prod : Integrable (fun x : ℝ × (ℕ → ℝ) ↦
      Complex.exp (((a * x.1 + b * x.2 i + c * x.2 j : ℝ) : ℂ) * Complex.I)) (μ₀.prod μInf) :=
    Integrable.of_bound (by fun_prop) 1
      (ae_of_all _ fun x ↦ (Complex.norm_exp_ofReal_mul_I _).le)
  have hint_pair : Integrable (fun y : ℝ × ℝ ↦
      Complex.exp (((b * y.1 + c * y.2 : ℝ) : ℂ) * Complex.I)) (μ₀.prod μ₀) :=
    Integrable.of_bound (by fun_prop) 1
      (ae_of_all _ fun y ↦ (Complex.norm_exp_ofReal_mul_I _).le)
  have h1 : (fun x : ℝ × (ℕ → ℝ) ↦
      Complex.exp (((a * x.1 + b * x.2 i + c * x.2 j : ℝ) : ℂ) * Complex.I)) =
      fun x ↦ Complex.exp (((a * x.1 : ℝ) : ℂ) * Complex.I) *
        Complex.exp (((b * x.2 i + c * x.2 j : ℝ) : ℂ) * Complex.I) := by
    ext x; rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [h1, MeasureTheory.integral_prod _ (h1 ▸ hint_prod)]
  simp_rw [MeasureTheory.integral_const_mul]
  rw [MeasureTheory.integral_mul_const]
  have hpair_map : μInf.map (fun e : ℕ → ℝ ↦ (e i, e j)) = μ₀.prod μ₀ :=
    Measure.infinitePi_map_eval_prod hij
  have h_e : ∫ e : ℕ → ℝ, Complex.exp (((b * e i + c * e j : ℝ) : ℂ) * Complex.I) ∂μInf =
      ∫ y : ℝ × ℝ, Complex.exp (((b * y.1 + c * y.2 : ℝ) : ℂ) * Complex.I) ∂(μ₀.prod μ₀) := by
    rw [← hpair_map, MeasureTheory.integral_map (by fun_prop) (by fun_prop)]
  rw [h_e]
  have h2 : (fun y : ℝ × ℝ ↦ Complex.exp (((b * y.1 + c * y.2 : ℝ) : ℂ) * Complex.I)) =
      fun y ↦ Complex.exp (((b * y.1 : ℝ) : ℂ) * Complex.I) *
        Complex.exp (((c * y.2 : ℝ) : ℂ) * Complex.I) := by
    ext y; rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [h2, MeasureTheory.integral_prod _ (h2 ▸ hint_pair)]
  simp_rw [MeasureTheory.integral_const_mul]
  rw [MeasureTheory.integral_mul_const, integral_gaussianReal_cexp a,
    integral_gaussianReal_cexp b, integral_gaussianReal_cexp c,
    ← Complex.exp_add, ← Complex.exp_add]
  congr 1; push_cast; ring

private lemma hasPairwiseCopulas_equicorrelatedNormal {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1)
    (m : ℕ) :
    let P : Measure (ℝ × (ℕ → ℝ)) :=
      (gaussianReal 0 1).prod (Measure.infinitePi (fun _ : ℕ ↦ gaussianReal 0 1))
    let Z : ℕ → ℝ × (ℕ → ℝ) → ℝ := fun i x ↦
      Real.sqrt ρ * x.1 + Real.sqrt (1 - ρ) * x.2 i
    let p : Fin m → ℝ × (ℕ → ℝ) → ℝ := fun i x ↦ cdf (gaussianReal 0 1) (Z (i : ℕ) x)
    HasPairwiseCopulas P p (fun _ _ ↦ normalCopula ρ ⟨by linarith, hρ₁⟩) := by
  intro P Z p
  let μ₀ : Measure ℝ := gaussianReal 0 1
  let μInf : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ ↦ gaussianReal 0 1)
  have h1ρ_nn : 0 ≤ 1 - ρ := by linarith
  have h_Z_law : ∀ k : ℕ, HasLaw (Z k) μ₀ P := fun k ↦ by
    have hm : Measurable (Z k) := by dsimp only [Z]; fun_prop
    refine ⟨hm.aemeasurable, Measure.ext_of_charFun (funext fun t ↦ ?_)⟩
    rw [MeasureTheory.charFun_apply_real,
      MeasureTheory.integral_map hm.aemeasurable (by fun_prop)]
    have hnorm : ∀ x : ℝ × (ℕ → ℝ),
        ‖Complex.exp ((t : ℂ) * (Z k x : ℂ) * Complex.I)‖ ≤ (1 : ℝ) := fun x ↦ by
      rw [show (t : ℂ) * (Z k x : ℂ) * Complex.I = (((t * Z k x : ℝ) : ℂ) * Complex.I) by
        push_cast; ring]
      exact (Complex.norm_exp_ofReal_mul_I _).le
    have hint : Integrable (fun x : ℝ × (ℕ → ℝ) ↦
        Complex.exp ((t : ℂ) * (Z k x : ℂ) * Complex.I)) P :=
      Integrable.of_bound (by fun_prop) 1 (ae_of_all _ hnorm)
    have hsplit : (fun x : ℝ × (ℕ → ℝ) ↦ Complex.exp ((t : ℂ) * (Z k x : ℂ) * Complex.I)) =
        fun x ↦ Complex.exp (((t * Real.sqrt ρ * x.1 : ℝ) : ℂ) * Complex.I) *
          Complex.exp (((t * Real.sqrt (1 - ρ) * x.2 k : ℝ) : ℂ) * Complex.I) := by
      ext x; rw [← Complex.exp_add]; dsimp only [Z]; congr 1; push_cast; ring
    rw [hsplit, show P = μ₀.prod μInf from rfl, MeasureTheory.integral_prod _ (by rwa [← hsplit])]
    simp_rw [MeasureTheory.integral_const_mul]
    rw [MeasureTheory.integral_mul_const]
    have h_e : ∫ e : ℕ → ℝ, Complex.exp (((t * Real.sqrt (1 - ρ) * e k : ℝ) : ℂ) * Complex.I)
        ∂μInf = ∫ y : ℝ, Complex.exp (((t * Real.sqrt (1 - ρ) * y : ℝ) : ℂ) * Complex.I) ∂μ₀ := by
      rw [← Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ μ₀) k,
        MeasureTheory.integral_map (measurable_pi_apply k).aemeasurable (by fun_prop)]
    rw [h_e, integral_gaussianReal_cexp (t * Real.sqrt ρ),
      integral_gaussianReal_cexp (t * Real.sqrt (1 - ρ)), ← Complex.exp_add,
      ProbabilityTheory.charFun_gaussianReal]
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub, NNReal.coe_one,
      Complex.ofReal_one, one_mul]
    congr 1
    have hsq1 : Real.sqrt ρ ^ 2 = ρ := Real.sq_sqrt hρ₀
    have hsq2 : Real.sqrt (1 - ρ) ^ 2 = 1 - ρ := Real.sq_sqrt h1ρ_nn
    have hsum : (t * Real.sqrt ρ) ^ 2 + (t * Real.sqrt (1 - ρ)) ^ 2 = t ^ 2 := by
      calc (t * Real.sqrt ρ) ^ 2 + (t * Real.sqrt (1 - ρ)) ^ 2
          = t ^ 2 * (Real.sqrt ρ ^ 2 + Real.sqrt (1 - ρ) ^ 2) := by ring
        _ = t ^ 2 * (ρ + (1 - ρ)) := by rw [hsq1, hsq2]
        _ = t ^ 2 := by ring
    calc -(((t * Real.sqrt ρ) ^ 2 : ℝ) : ℂ) / 2 + -(((t * Real.sqrt (1 - ρ)) ^ 2 : ℝ) : ℂ) / 2
        = -(((t * Real.sqrt ρ) ^ 2 + (t * Real.sqrt (1 - ρ)) ^ 2 : ℝ) : ℂ) / 2 := by
            push_cast; ring
      _ = -(t : ℂ) ^ 2 / 2 := by rw [hsum]; push_cast; ring
      _ = -((t : ℂ) ^ 2 / 2) := by ring
  have hp_meas : ∀ i : Fin m, Measurable (p i) := fun i ↦
    (TauCeti.Probability.contDiff_cdf_gaussianReal 0 one_ne_zero (n := 1)).continuous
      |>.measurable.comp (by dsimp only [Z]; fun_prop)
  have h_cdf_cont : Continuous (cdf μ₀) :=
    (TauCeti.Probability.contDiff_cdf_gaussianReal 0 one_ne_zero (n := 1)).continuous
  have h_p_law : ∀ i : Fin m, HasLaw (p i) unitUniformMeasure P := fun i ↦ by
    refine ⟨(hp_meas i).aemeasurable, ?_⟩
    have : IsProbabilityMeasure (P.map (p i)) :=
      (Measure.isProbabilityMeasure_map_iff (hp_meas i).aemeasurable).mpr inferInstance
    refine Measure.eq_of_cdf (P.map (p i)) unitUniformMeasure (StieltjesFunction.ext fun x ↦ ?_)
    rw [cdf_eq_real, map_measureReal_apply (hp_meas i) measurableSet_Iic,
      cdf_unitUniformMeasure]
    rcases le_or_gt x 0 with hx0 | hx0
    · have h_empty : p i ⁻¹' Iic x = ∅ := by
        ext ω; simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false, not_le]
        exact hx0.trans_lt (TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero _)
      rw [h_empty, measureReal_empty, max_eq_left (min_le_of_left_le hx0)]
    · rcases le_or_gt 1 x with hx1 | hx1
      · have h_univ : p i ⁻¹' Iic x = univ := by
          ext ω; simp only [mem_preimage, mem_Iic, mem_univ, iff_true]
          exact (TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero _).le.trans hx1
        rw [h_univ, probReal_univ, min_eq_right hx1, max_eq_right zero_le_one]
      · have hq : cdf μ₀ (μ₀.quantile x) = x := Measure.cdf_quantile μ₀ h_cdf_cont hx0 hx1
        have h_pre : p i ⁻¹' Iic x = Z (i : ℕ) ⁻¹' Iic (μ₀.quantile x) := by
          ext ω
          simp only [mem_preimage, mem_Iic, p]
          rw [← hq, (TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).le_iff_le, hq]
        rw [h_pre, ← map_measureReal_apply (by dsimp only [Z]; fun_prop) measurableSet_Iic,
          (h_Z_law (i : ℕ)).map_eq, ← cdf_eq_real, hq,
          min_eq_left hx1.le, max_eq_right hx0.le]
  rw [hasPairwiseCopulas_iff_jointCdf (fun i ↦ (h_p_law i).aemeasurable)]
  refine ⟨h_p_law, fun i j hij u v ↦ ?_⟩
  have hne : (i : ℕ) ≠ (j : ℕ) := Fin.val_ne_of_ne hij
  have h_neg_pair_law :
      P.map (fun x : ℝ × (ℕ → ℝ) ↦ WithLp.toLp 2 (fun k : Fin 2 ↦
        if k = 0 then -(Z (i : ℕ) x) else -(Z (j : ℕ) x))) =
      multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) (bivariateCovMatrix 1 1 ρ) := by
    let Φ : ℝ × (ℕ → ℝ) → EuclideanSpace ℝ (Fin 2) := fun x ↦
      WithLp.toLp 2 (fun k : Fin 2 ↦ if k = 0 then -(Z (i : ℕ) x) else -(Z (j : ℕ) x))
    have hΦ_meas : Measurable Φ :=
      (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).measurable.comp
        (measurable_pi_iff.mpr fun k ↦ by fin_cases k <;> dsimp only [Z] <;> fun_prop)
    refine Measure.ext_of_charFunDual (funext fun L ↦ ?_)
    rw [charFunDual_apply, MeasureTheory.integral_map hΦ_meas.aemeasurable (by fun_prop)]
    let e0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let e1 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    set t1 : ℝ := L e0
    set t2 : ℝ := L e1
    have hL_eval : ∀ z : EuclideanSpace ℝ (Fin 2), L z = t1 * z 0 + t2 * z 1 := fun z ↦ by
      have hz : z = z 0 • e0 + z 1 • e1 := by
        ext k; fin_cases k <;> simp [e0, e1]
      conv_lhs => rw [hz, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      ring
    have h_lhs : (∫ x : ℝ × (ℕ → ℝ), Complex.exp ((L (Φ x) : ℂ) * Complex.I) ∂P) =
        Complex.exp (-(((t1 ^ 2 + 2 * ρ * t1 * t2 + t2 ^ 2 : ℝ) : ℂ) / 2)) := by
      have h_eq : (fun x : ℝ × (ℕ → ℝ) ↦ Complex.exp ((L (Φ x) : ℂ) * Complex.I)) =
          fun x ↦ Complex.exp (((-(t1 + t2) * Real.sqrt ρ * x.1 +
            (-t1 * Real.sqrt (1 - ρ)) * x.2 (i : ℕ) +
            (-t2 * Real.sqrt (1 - ρ)) * x.2 (j : ℕ) : ℝ) : ℂ) * Complex.I) := by
        ext x; congr 1
        rw [hL_eval (Φ x)]
        have h0 : Φ x 0 = -(Z (i : ℕ) x) := rfl
        have h1 : Φ x 1 = -(Z (j : ℕ) x) := rfl
        rw [h0, h1]; dsimp only [Z]; push_cast; ring
      rw [h_eq, show P = μ₀.prod μInf from rfl,
        integral_prod_infinitePi_cexp (-(t1 + t2) * Real.sqrt ρ)
          (-t1 * Real.sqrt (1 - ρ)) (-t2 * Real.sqrt (1 - ρ)) hne]
      congr 1; congr 1; congr 1; congr 1
      have hsq1 : Real.sqrt ρ ^ 2 = ρ := Real.sq_sqrt hρ₀
      have hsq2 : Real.sqrt (1 - ρ) ^ 2 = 1 - ρ := Real.sq_sqrt h1ρ_nn
      calc (-(t1 + t2) * Real.sqrt ρ) ^ 2 + (-t1 * Real.sqrt (1 - ρ)) ^ 2 +
            (-t2 * Real.sqrt (1 - ρ)) ^ 2
          = (t1 + t2) ^ 2 * Real.sqrt ρ ^ 2 + (t1 ^ 2 + t2 ^ 2) * Real.sqrt (1 - ρ) ^ 2 := by
              ring
        _ = (t1 + t2) ^ 2 * ρ + (t1 ^ 2 + t2 ^ 2) * (1 - ρ) := by rw [hsq1, hsq2]
        _ = t1 ^ 2 + 2 * ρ * t1 * t2 + t2 ^ 2 := by ring
    let μG := multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) (bivariateCovMatrix 1 1 ρ)
    have hS : (bivariateCovMatrix 1 1 ρ).PosSemidef :=
      posSemidef_bivariateCovMatrix zero_lt_one (by nlinarith)
    have h_rhs : charFunDual μG L =
        Complex.exp (-(((t1 ^ 2 + 2 * ρ * t1 * t2 + t2 ^ 2 : ℝ) : ℂ) / 2)) := by
      rw [IsGaussian.charFunDual_eq, integral_complex_ofReal]
      have hid1 : Integrable (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) μG :=
        (ProbabilityTheory.IsGaussian.memLp_id μG 1 (by simp)).integrable le_rfl
      have hmean : ∫ z : EuclideanSpace ℝ (Fin 2), L z ∂μG = 0 := by
        have hcomm : ∫ z : EuclideanSpace ℝ (Fin 2), L z ∂μG = L (∫ z, z ∂μG) := by
          simpa only [id_eq] using L.integral_comp_comm hid1
        rw [hcomm, integral_id_multivariateGaussian, map_zero]
      have hvar : Var[L; μG] = t1 ^ 2 + 2 * ρ * t1 * t2 + t2 ^ 2 := by
        have hid : MemLp (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) 2 μG :=
          ProbabilityTheory.IsGaussian.memLp_id μG 2 (by simp)
        have h0 : MemLp (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) 2 μG :=
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp_memLp' hid
        have h1 : MemLp (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) 2 μG :=
          (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).comp_memLp' hid
        have hLeq : (L : EuclideanSpace ℝ (Fin 2) → ℝ) =
            (fun z ↦ t1 * z 0) + (fun z ↦ t2 * z 1) := by ext z; exact hL_eval z
        rw [hLeq, variance_add (h0.const_mul t1) (h1.const_mul t2),
          variance_const_mul, variance_const_mul, covariance_const_mul_left,
          covariance_const_mul_right, ← covariance_self h0.aemeasurable,
          ← covariance_self h1.aemeasurable]
        have hc00 : cov[fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0,
            fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0; μG] = 1 := by
          simpa [μG] using covariance_eval_multivariateGaussian (μ := 0) hS 0 0
        have hc11 : cov[fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1,
            fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1; μG] = 1 := by
          simpa [μG] using covariance_eval_multivariateGaussian (μ := 0) hS 1 1
        have hc01 : cov[fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0,
            fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1; μG] = ρ := by
          simpa [μG] using covariance_eval_multivariateGaussian (μ := 0) hS 0 1
        rw [hc00, hc11, hc01]; ring
      rw [hmean, hvar]; simp [div_eq_mul_inv, mul_comm]
    rw [h_lhs, h_rhs]
  set C := normalCopula ρ ⟨by linarith, hρ₁⟩
  rcases le_or_gt u 0 with hu0 | hu0
  · have h_empty : {ω : ℝ × (ℕ → ℝ) | p i ω ≤ u ∧ p j ω ≤ v} = ∅ := by
      ext ω; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and, not_le]
      intro hpi; exact absurd hpi (not_le.mpr (hu0.trans_lt
        (TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero _)))
    have hproj : Set.projIcc (0 : ℝ) 1 zero_le_one u = 0 :=
      Set.projIcc_of_le_left zero_le_one hu0
    rw [h_empty, measureReal_empty, Copula.cdf_def, hproj, Copula.zero_left]
  · rcases le_or_gt v 0 with hv0 | hv0
    · have h_empty : {ω : ℝ × (ℕ → ℝ) | p i ω ≤ u ∧ p j ω ≤ v} = ∅ := by
        ext ω; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and, not_le]
        intro _; exact hv0.trans_lt (TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero _)
      have hproj : Set.projIcc (0 : ℝ) 1 zero_le_one v = 0 :=
        Set.projIcc_of_le_left zero_le_one hv0
      rw [h_empty, measureReal_empty, Copula.cdf_def, hproj, Copula.zero_right]
    · rcases le_or_gt 1 u with hu1 | hu1
      · have hsub_eq : {ω : ℝ × (ℕ → ℝ) | p i ω ≤ u ∧ p j ω ≤ v} = {ω | p j ω ≤ v} := by
          ext ω; simp only [mem_ofPred_eq, and_iff_right_iff_imp]
          intro _; exact (TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero _).le.trans hu1
        have hproj : Set.projIcc (0 : ℝ) 1 zero_le_one u = 1 :=
          Set.projIcc_of_right_le zero_le_one hu1
        rw [hsub_eq, show {ω : ℝ × (ℕ → ℝ) | p j ω ≤ v} = p j ⁻¹' Iic v from rfl,
          ← map_measureReal_apply (hp_meas j) measurableSet_Iic, (h_p_law j).map_eq,
          ← cdf_eq_real, cdf_unitUniformMeasure, Copula.cdf_def, hproj, Copula.one_left,
          Set.coe_projIcc, min_comm 1 v]
      · rcases le_or_gt 1 v with hv1 | hv1
        · have hsub_eq : {ω : ℝ × (ℕ → ℝ) | p i ω ≤ u ∧ p j ω ≤ v} = {ω | p i ω ≤ u} := by
            ext ω; simp only [mem_ofPred_eq, and_iff_left_iff_imp]
            intro _; exact (TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero _).le.trans
              hv1
          have hproj : Set.projIcc (0 : ℝ) 1 zero_le_one v = 1 :=
            Set.projIcc_of_right_le zero_le_one hv1
          rw [hsub_eq, show {ω : ℝ × (ℕ → ℝ) | p i ω ≤ u} = p i ⁻¹' Iic u from rfl,
            ← map_measureReal_apply (hp_meas i) measurableSet_Iic, (h_p_law i).map_eq,
            ← cdf_eq_real, cdf_unitUniformMeasure, Copula.cdf_def, hproj, Copula.one_right,
            Set.coe_projIcc, min_comm 1 u]
        · rw [normalCopula_cdf_apply ⟨by linarith, hρ₁⟩ ⟨hu0, hu1⟩ ⟨hv0, hv1⟩]
          set q1u : ℝ := μ₀.quantile (1 - u)
          set q1v : ℝ := μ₀.quantile (1 - v)
          have hq1u_cdf : cdf μ₀ (-q1u) = u := by
            dsimp only [q1u]
            rw [TauCeti.Probability.cdf_gaussianReal_zero_one_neg,
              Measure.cdf_quantile μ₀ h_cdf_cont (by linarith) (by linarith)]; ring
          have hq1v_cdf : cdf μ₀ (-q1v) = v := by
            dsimp only [q1v]
            rw [TauCeti.Probability.cdf_gaussianReal_zero_one_neg,
              Measure.cdf_quantile μ₀ h_cdf_cont (by linarith) (by linarith)]; ring
          have h_pre : {ω : ℝ × (ℕ → ℝ) | p i ω ≤ u ∧ p j ω ≤ v} =
              (fun x : ℝ × (ℕ → ℝ) ↦ WithLp.toLp 2 (fun k : Fin 2 ↦
                if k = 0 then -(Z (i : ℕ) x) else -(Z (j : ℕ) x))) ⁻¹'
                {z : EuclideanSpace ℝ (Fin 2) | q1u ≤ z 0 ∧ q1v ≤ z 1} := by
            ext ω
            simp only [mem_ofPred_eq, mem_preimage, p]
            have h1 : cdf μ₀ (Z (i : ℕ) ω) ≤ u ↔ q1u ≤ -(Z (i : ℕ) ω) := by
              rw [← hq1u_cdf,
                (TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).le_iff_le]
              constructor <;> intro h <;> linarith
            have h2 : cdf μ₀ (Z (j : ℕ) ω) ≤ v ↔ q1v ≤ -(Z (j : ℕ) ω) := by
              rw [← hq1v_cdf,
                (TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).le_iff_le]
              constructor <;> intro h <;> linarith
            exact and_congr h1 h2
          let μG := multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) (bivariateCovMatrix 1 1 ρ)
          have hS : (bivariateCovMatrix 1 1 ρ).PosSemidef :=
            posSemidef_bivariateCovMatrix zero_lt_one (by nlinarith)
          have hae : {z : EuclideanSpace ℝ (Fin 2) | q1u ≤ z 0 ∧ q1v ≤ z 1} =ᵐ[μG]
              {z : EuclideanSpace ℝ (Fin 2) | q1u < z 0 ∧ q1v < z 1} := by
            have hsub : {z : EuclideanSpace ℝ (Fin 2) | q1u ≤ z 0 ∧ q1v ≤ z 1} \
                  {z : EuclideanSpace ℝ (Fin 2) | q1u < z 0 ∧ q1v < z 1} ⊆
                {z : EuclideanSpace ℝ (Fin 2) | z 0 = q1u} ∪
                  {z : EuclideanSpace ℝ (Fin 2) | z 1 = q1v} := by
              rintro z ⟨⟨hz0, hz1⟩, hnot⟩
              by_cases h0 : z 0 = q1u; · exact Or.inl h0
              exact Or.inr (le_antisymm (not_lt.mp fun h1 ↦ hnot
                ⟨lt_of_le_of_ne hz0 (Ne.symm h0), h1⟩) hz1)
            have hnull : ∀ (k : Fin 2) (q : ℝ),
                μG {z : EuclideanSpace ℝ (Fin 2) | z k = q} = 0 := fun k q ↦ by
              have hmp := ProbabilityTheory.measurePreserving_eval_multivariateGaussian
                (μ := (0 : EuclideanSpace ℝ (Fin 2))) hS (i := k)
              have hdiag : (bivariateCovMatrix 1 1 ρ k k).toNNReal = 1 := by
                fin_cases k <;>
                  simp [ProbabilityTheory.bivariateCovMatrix_00,
                    ProbabilityTheory.bivariateCovMatrix_11]
              have hns : NullSingletonClass (gaussianReal 0 1) :=
                ProbabilityTheory.nullSingletonClass_gaussianReal one_ne_zero
              rw [show {z : EuclideanSpace ℝ (Fin 2) | z k = q} =
                  (fun z : EuclideanSpace ℝ (Fin 2) ↦ z k) ⁻¹' {q} from rfl,
                hmp.measure_preimage (measurableSet_singleton q).nullMeasurableSet]
              simp [hdiag]
            have hsub2 : {z : EuclideanSpace ℝ (Fin 2) | q1u < z 0 ∧ q1v < z 1} \
                {z : EuclideanSpace ℝ (Fin 2) | q1u ≤ z 0 ∧ q1v ≤ z 1} = ∅ :=
              Set.sdiff_eq_empty.mpr (fun _ ⟨h1, h2⟩ ↦ ⟨h1.le, h2.le⟩)
            exact ae_eq_set.mpr ⟨measure_mono_null hsub (by simp [hnull 0 q1u, hnull 1 q1v]),
              measure_mono_null hsub2.le (by simp)⟩
          have hmeas_Ici :
              MeasurableSet {z : EuclideanSpace ℝ (Fin 2) | q1u ≤ z 0 ∧ q1v ≤ z 1} :=
            ((isClosed_le continuous_const (PiLp.continuous_apply 2 _ (0 : Fin 2))).inter
              (isClosed_le continuous_const
                (PiLp.continuous_apply 2 _ (1 : Fin 2)))).measurableSet
          have hΦ_meas : Measurable (fun x : ℝ × (ℕ → ℝ) ↦ WithLp.toLp 2 (fun k : Fin 2 ↦
              if k = 0 then -(Z (i : ℕ) x) else -(Z (j : ℕ) x))) :=
            (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).measurable.comp
              (measurable_pi_iff.mpr fun k ↦ by fin_cases k <;> dsimp only [Z] <;> fun_prop)
          rw [h_pre, ← map_measureReal_apply hΦ_meas hmeas_Ici, h_neg_pair_law,
            measureReal_congr hae]

/-- **Inhabited equal-weight above-threshold counterexample for the Normal copula (`0 ≤ ρ < 1`)**:
for any `ρ ∈ [0, 1)` and `(1 - ρ) / (1 + ρ) < γ ≤ 1`, the equicorrelated Gaussian probability
integral transform provides an explicit inhabited `HasPairwiseCopulas` family refuting
`SatisfiesCondD2` under equal weights. -/
theorem normalCopula_equicorrelated_uniform_counterexample
    {ρ γ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) (hγ_lb : (1 - ρ) / (1 + ρ) < γ) (hγ1 : γ ≤ 1) :
    let P : Measure (ℝ × (ℕ → ℝ)) :=
      (gaussianReal 0 1).prod (Measure.infinitePi (fun _ : ℕ ↦ gaussianReal 0 1))
    let m : ℝ → ℕ := fun t ↦ max 2 ⌊t ^ (γ / 2)⌋₊
    let p : ∀ t, Fin (m t) → ℝ × (ℕ → ℝ) → ℝ := fun _ i x ↦
      cdf (gaussianReal 0 1) (Real.sqrt ρ * x.1 + Real.sqrt (1 - ρ) * x.2 (i : ℕ))
    (fun t : ℝ ↦ (m t : ℝ)) =O[atTop] (fun t : ℝ ↦ t ^ (γ / 2)) ∧
      (∀ᶠ t in atTop, IsCctWeights (uniformCctWeights (m t))) ∧
      (∀ t, HasPairwiseCopulas P (p t) (fun _ _ ↦ normalCopula ρ ⟨by linarith, hρ₁⟩)) ∧
      ¬ SatisfiesCondD2 P γ m (fun t ↦ uniformCctWeights (m t)) p := by
  intro P m p
  have h1ρ : 0 < 1 + ρ := by linarith
  have hγ0 : 0 < γ := lt_of_le_of_lt (div_nonneg (sub_nonneg.mpr hρ₁.le) h1ρ.le) hγ_lb
  have hm2 : ∀ᶠ t in atTop, 2 ≤ m t := Eventually.of_forall fun t ↦ le_max_left _ _
  have hC : ∀ t, HasPairwiseCopulas P (p t) (fun _ _ ↦ normalCopula ρ ⟨by linarith, hρ₁⟩) :=
    fun t ↦ hasPairwiseCopulas_equicorrelatedNormal hρ₀ hρ₁ (m t)
  exact ⟨max_two_floor_rpow_isBigO hγ0, eventually_uniformCctWeights_max_two m hm2, hC,
    normalCopula_not_satisfiesCondD2_uniform_above hρ₀ hρ₁ hγ_lb hγ1 (Eventually.of_forall hC)⟩

/-- **Inhabited general-weight above-threshold counterexample for the Normal copula (`0 ≤ ρ < 1`)**:
for any `ρ ∈ [0, 1)` and `(1 - ρ) / (2 + ρ) < γ ≤ 1`, the equicorrelated Gaussian probability
integral transform with `ω_t = ![1/2, 1/2, 0, ...]` refutes `SatisfiesCondD2`. -/
theorem normalCopula_equicorrelated_generalWeights_counterexample
    {ρ γ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) (hγ_lb : (1 - ρ) / (2 + ρ) < γ) (hγ1 : γ ≤ 1) :
    let P : Measure (ℝ × (ℕ → ℝ)) :=
      (gaussianReal 0 1).prod (Measure.infinitePi (fun _ : ℕ ↦ gaussianReal 0 1))
    let m : ℝ → ℕ := fun t ↦ max 2 ⌊t ^ (γ / 2)⌋₊
    let ω : ∀ t, Fin (m t) → ℝ := fun _ j ↦ if (j : ℕ) < 2 then 1 / 2 else 0
    let p : ∀ t, Fin (m t) → ℝ × (ℕ → ℝ) → ℝ := fun _ i x ↦
      cdf (gaussianReal 0 1) (Real.sqrt ρ * x.1 + Real.sqrt (1 - ρ) * x.2 (i : ℕ))
    (fun t : ℝ ↦ (m t : ℝ)) =O[atTop] (fun t : ℝ ↦ t ^ (γ / 2)) ∧
      (∀ t, IsCctWeights (ω t)) ∧
      (∀ t, HasPairwiseCopulas P (p t) (fun _ _ ↦ normalCopula ρ ⟨by linarith, hρ₁⟩)) ∧
      ¬ SatisfiesCondD2 P γ m ω p := by
  intro P m ω p
  have h2ρ : 0 < 2 + ρ := by linarith
  have hγ0 : 0 < γ := lt_of_le_of_lt (div_nonneg (sub_nonneg.mpr hρ₁.le) h2ρ.le) hγ_lb
  have hC : ∀ t, HasPairwiseCopulas P (p t) (fun _ _ ↦ normalCopula ρ ⟨by linarith, hρ₁⟩) :=
    fun t ↦ hasPairwiseCopulas_equicorrelatedNormal hρ₀ hρ₁ (m t)
  exact ⟨max_two_floor_rpow_isBigO hγ0, fun _ ↦ isCctWeights_two_support (le_max_left 2 _), hC,
    normalCopula_generalWeights_not_satisfiesCondD2_above hρ₀ hρ₁ hγ_lb hγ1
      (Eventually.of_forall hC)⟩

end Papers.arxiv_2107_06040
