module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sven Klaassen, "A Note on High-Dimensional Confidence Regions", arXiv:2105.09028 (2021-05-19,
manuscript version August 2020), https://arxiv.org/abs/2105.09028. Original paper copyright (c)
2021 Sven Klaassen, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Probability.GaussianTail.MillsRatio
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Probability.Quantile

import PaperLib.Probability.LogSobolev.Gaussian
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Gaussian Bivariate Tail and Supremum Quantile Lower Bounds

This module develops bivariate Gaussian upper-tail estimates and Paley–Zygmund / Lipschitz
concentration lower bounds for the quantiles of maxima of weakly correlated Gaussian linear forms,
proved under standard Lean axioms:

* For unit vectors `u, v` with `|⟪u, v⟫| ≤ ρ ≤ 1 / 2` and threshold `θ ≥ 1`, Gordon's Mills-ratio
  bound yields a bivariate upper-tail estimate in terms of `gaussianQ θ ^ 2`.
* Combining the second-moment (Paley–Zygmund) inequality for the exceedance count with Gaussian
  Lipschitz concentration yields an explicit lower bound on the `(1 - α)`-quantile of
  `sup_{j ∈ T} |⟪u j, Z⟫|` under `Z ~ stdGaussian E`.

## Main declarations

* `Papers.arxiv_2105_09028.stdGaussian_pair_inner_gt_le`: bivariate Gaussian upper-tail bound
  for weakly correlated unit vectors.
* `Papers.arxiv_2105_09028.stdGaussian_sup_inner_quantile_ge`: Paley–Zygmund and
  Lipschitz-concentration lower bound for the `(1 - α)`-quantile of `sup_{j ∈ T} |⟪u j, Z⟫|`.

## Source correspondence

Supporting Gaussian extreme-value tools for Theorem 1 (``) in
`HDCR/main_section.tex` (`arXiv:2105.09028`, publication date
`2021-05-19`, manuscript version `August 2020`).

## Source notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2105_09028

open Filter MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace Topology

private lemma map_inner_stdGaussian {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (w : E) :
    (stdGaussian E).map (fun z ↦ ⟪w, z⟫) =
      gaussianReal 0 ⟨‖w‖ ^ 2, sq_nonneg _⟩ := by
  have hmean : (stdGaussian E)[innerSL ℝ w] = 0 := integral_strongDual_stdGaussian (innerSL ℝ w)
  have hvar : Var[innerSL ℝ w; stdGaussian E] = ‖w‖ ^ 2 := by
    rw [variance_dual_stdGaussian]
    simp
  have hmap := IsGaussian.map_eq_gaussianReal (μ := stdGaussian E) (innerSL ℝ w)
  change (stdGaussian E).map (fun z ↦ ⟪w, z⟫) = _ at hmap
  rw [hmean, hvar] at hmap
  rw [hmap]
  congr 2
  exact NNReal.eq (Real.coe_toNNReal _ (sq_nonneg _))

/-- Bivariate Gaussian upper-tail bound for unit vectors `u, v` with `|⟪u, v⟫| ≤ ρ ≤ 1 / 2` and
threshold `θ ≥ 1`. -/
theorem stdGaussian_pair_inner_gt_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {u v : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    {ρ θ : ℝ} (huv : |⟪u, v⟫| ≤ ρ) (hρ : ρ ≤ 1 / 2) (hθ : 1 ≤ θ) :
    (stdGaussian E).real {z | θ < ⟪u, z⟫ ∧ θ < ⟪v, z⟫} ≤
      8 * Real.sqrt Real.pi * ((θ ^ 2 + 1) ^ 2 / θ ^ 3) * Real.exp (ρ * θ ^ 2) *
        gaussianQ θ ^ 2 := by
  let r : ℝ := ⟪u, v⟫
  have hr_abs : |r| ≤ 1 / 2 := huv.trans hρ
  have hρ_nonneg : 0 ≤ ρ := (abs_nonneg r).trans huv
  have hr_lo : 1 / 2 ≤ 1 + r := by linarith [(abs_le.mp hr_abs).1]
  have hr_hi : 1 + r ≤ 3 / 2 := by linarith [(abs_le.mp hr_abs).2]
  have hnorm_sq : ‖u + v‖ ^ 2 = 2 * (1 + r) := by
    rw [norm_add_sq_real, hu, hv]
    dsimp [r]; ring
  have hnorm_pos : 0 < ‖u + v‖ := norm_pos_iff.mpr fun h ↦ by
    simp [h] at hnorm_sq
    linarith
  have hsub : {z : E | θ < ⟪u, z⟫ ∧ θ < ⟪v, z⟫} ⊆ {z : E | 2 * θ < ⟪u + v, z⟫} := fun z hz ↦ by
    rw [Set.mem_ofPred_eq] at hz ⊢
    rw [inner_add_left]
    linarith [hz.1, hz.2]
  have hmeas_sum : (stdGaussian E).real {z : E | 2 * θ < ⟪u + v, z⟫} =
      gaussianQ (2 * θ / ‖u + v‖) := by
    let v_nn : NNReal := ⟨‖u + v‖ ^ 2, sq_nonneg _⟩
    have hv_ne : v_nn ≠ 0 := by
      rw [← NNReal.coe_ne_zero]
      exact (sq_pos_of_pos hnorm_pos).ne'
    have hmap := map_inner_stdGaussian (u + v)
    have hcont : Continuous (fun z : E ↦ ⟪u + v, z⟫) := continuous_const.inner continuous_id
    calc (stdGaussian E).real {z : E | 2 * θ < ⟪u + v, z⟫}
        = ((stdGaussian E).map (fun z ↦ ⟪u + v, z⟫)).real (Set.Ioi (2 * θ)) := by
          rw [map_measureReal_apply hcont.measurable measurableSet_Ioi]; rfl
      _ = (gaussianReal 0 v_nn).real (Set.Ioi (2 * θ)) := by rw [hmap]
      _ = TauCeti.Real.erfc (2 * θ / Real.sqrt (2 * ‖u + v‖ ^ 2)) / 2 := by
          rw [TauCeti.Probability.measureReal_Ioi_gaussianReal 0 hv_ne (2 * θ),
            show (v_nn : ℝ) = ‖u + v‖ ^ 2 from rfl]
          simp [Real.sqrt_sq hnorm_pos.le]
      _ = gaussianQ (2 * θ / ‖u + v‖) := by
          rw [gaussianQ_eq_erfc_div_two, Real.sqrt_mul zero_le_two, Real.sqrt_sq hnorm_pos.le,
            div_div, mul_comm (Real.sqrt 2)]
  let t : ℝ := 2 * θ / ‖u + v‖
  have ht_pos : 0 < t := div_pos (by linarith) hnorm_pos
  have hgordon : gaussianQ t < gaussianPDFReal 0 1 t / t := by
    have h := mul_gaussianQ_lt_gaussianPDFReal t
    exact (lt_div_iff₀ ht_pos).mpr (by linarith)
  have ht_sq_half : t ^ 2 / 2 = θ ^ 2 / (1 + r) := by
    dsimp [t]
    rw [div_pow, hnorm_sq]
    field_simp
  have hinv_ge : 1 - ρ ≤ 1 / (1 + r) := by
    rcases le_or_gt r 0 with hr0 | hr0
    · have h1 : 1 ≤ 1 / (1 + r) := one_le_div (by linarith) |>.mpr (by linarith)
      linarith
    · have hr_le : r ≤ ρ := (le_abs_self r).trans huv
      rw [le_div_iff₀ (by linarith)]
      have : (1 - ρ) * (1 + r) ≤ (1 - r) * (1 + r) :=
        mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      nlinarith [sq_nonneg r]
  have hexp_le : Real.exp (-t ^ 2 / 2) ≤ Real.exp (ρ * θ ^ 2) * Real.exp (-θ ^ 2) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    have hneg : -t ^ 2 / 2 = -(t ^ 2 / 2) := by ring
    rw [hneg, ht_sq_half]
    have hmul := mul_le_mul_of_nonneg_right hinv_ge (sq_nonneg θ)
    linarith [show (1 - ρ) * θ ^ 2 = θ ^ 2 - ρ * θ ^ 2 by ring,
      show 1 / (1 + r) * θ ^ 2 = θ ^ 2 / (1 + r) by ring]
  have hmills : θ / (θ ^ 2 + 1) < millsRatio θ := div_add_one_lt_millsRatio θ
  have hpdf_lt : Real.exp (-θ ^ 2 / 2) / Real.sqrt (2 * Real.pi) <
      ((θ ^ 2 + 1) / θ) * gaussianQ θ := by
    have hφ : 0 < gaussianPDFReal 0 1 θ := gaussianPDFReal_pos 0 1 θ one_ne_zero
    rw [millsRatio_def, lt_div_iff₀ hφ, TauCeti.Probability.gaussianPDFReal_zero_one] at hmills
    have hθ_pos : 0 < θ := by linarith
    calc Real.exp (-θ ^ 2 / 2) / Real.sqrt (2 * Real.pi)
        = ((θ ^ 2 + 1) / θ) *
            (θ / (θ ^ 2 + 1) * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(θ ^ 2 / 2)))) := by
          rw [show -θ ^ 2 / 2 = -(θ ^ 2 / 2) by ring]
          field_simp [hθ_pos.ne']
      _ < ((θ ^ 2 + 1) / θ) * gaussianQ θ := mul_lt_mul_of_pos_left hmills (by positivity)
  have hexp_theta : Real.exp (-θ ^ 2) <
      2 * Real.pi * ((θ ^ 2 + 1) ^ 2 / θ ^ 2) * gaussianQ θ ^ 2 := by
    have hsq : (Real.exp (-θ ^ 2 / 2) / Real.sqrt (2 * Real.pi)) ^ 2 <
        (((θ ^ 2 + 1) / θ) * gaussianQ θ) ^ 2 :=
      pow_lt_pow_left₀ hpdf_lt (by positivity) (by decide : 2 ≠ 0)
    rw [div_pow, Real.sq_sqrt (by positivity), ← Real.exp_nat_mul, mul_pow, div_pow] at hsq
    have h2e : ((2 : ℕ) : ℝ) * (-θ ^ 2 / 2) = -θ ^ 2 := by norm_num; ring
    rw [h2e] at hsq
    have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
    rw [div_lt_iff₀ h2pi] at hsq
    linarith
  have hpdf_t_eq : gaussianPDFReal 0 1 t / t =
      Real.sqrt (1 + r) / (2 * Real.sqrt Real.pi * θ) * Real.exp (-t ^ 2 / 2) := by
    rw [TauCeti.Probability.gaussianPDFReal_zero_one]
    have hnorm_eq : ‖u + v‖ = Real.sqrt 2 * Real.sqrt (1 + r) := by
      rw [← Real.sqrt_mul zero_le_two, ← hnorm_sq, Real.sqrt_sq hnorm_pos.le]
    have hsqrt2 : Real.sqrt (2 * Real.pi) = Real.sqrt 2 * Real.sqrt Real.pi :=
      Real.sqrt_mul zero_le_two Real.pi
    dsimp [t]
    rw [hnorm_eq, hsqrt2]
    have hne : Real.sqrt 2 * Real.sqrt Real.pi * θ ≠ 0 := by positivity
    have he_eq : Real.exp (-(2 * θ / (Real.sqrt 2 * Real.sqrt (1 + r))) ^ 2 / 2) =
        Real.exp (-((2 * θ / (Real.sqrt 2 * Real.sqrt (1 + r))) ^ 2 / 2)) := by
      congr 1; ring
    rw [← he_eq]
    field_simp [hne]
  have hbound : gaussianQ t <
      8 * Real.sqrt Real.pi * ((θ ^ 2 + 1) ^ 2 / θ ^ 3) * Real.exp (ρ * θ ^ 2) *
        gaussianQ θ ^ 2 := by
    have h1 : Real.sqrt (1 + r) ≤ 8 := by
      rw [Real.sqrt_le_left (by norm_num)]; linarith
    have hfac_pos : 0 < Real.sqrt (1 + r) / (2 * Real.sqrt Real.pi * θ) *
        Real.exp (ρ * θ ^ 2) := by positivity
    calc gaussianQ t
        < gaussianPDFReal 0 1 t / t := hgordon
      _ = Real.sqrt (1 + r) / (2 * Real.sqrt Real.pi * θ) * Real.exp (-t ^ 2 / 2) := hpdf_t_eq
      _ ≤ Real.sqrt (1 + r) / (2 * Real.sqrt Real.pi * θ) *
            (Real.exp (ρ * θ ^ 2) * Real.exp (-θ ^ 2)) :=
          mul_le_mul_of_nonneg_left hexp_le (by positivity)
      _ = (Real.sqrt (1 + r) / (2 * Real.sqrt Real.pi * θ) * Real.exp (ρ * θ ^ 2)) *
            Real.exp (-θ ^ 2) := by ring
      _ < (Real.sqrt (1 + r) / (2 * Real.sqrt Real.pi * θ) * Real.exp (ρ * θ ^ 2)) *
            (2 * Real.pi * ((θ ^ 2 + 1) ^ 2 / θ ^ 2) * gaussianQ θ ^ 2) :=
          mul_lt_mul_of_pos_left hexp_theta hfac_pos
      _ = Real.sqrt (1 + r) * Real.sqrt Real.pi * ((θ ^ 2 + 1) ^ 2 / θ ^ 3) *
            Real.exp (ρ * θ ^ 2) * gaussianQ θ ^ 2 := by
          have hpi : Real.pi = Real.sqrt Real.pi * Real.sqrt Real.pi :=
            (Real.mul_self_sqrt Real.pi_pos.le).symm
          nth_rw 2 [hpi]
          have hne : Real.sqrt Real.pi * θ ^ 3 ≠ 0 := by positivity
          field_simp [hne]
      _ ≤ 8 * Real.sqrt Real.pi * ((θ ^ 2 + 1) ^ 2 / θ ^ 3) * Real.exp (ρ * θ ^ 2) *
            gaussianQ θ ^ 2 := by gcongr
  exact (measureReal_mono hsub).trans (hmeas_sum.le.trans hbound.le)

private lemma lipschitzWith_sup_abs_inner {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {T : Finset ι} (hT : T.Nonempty) (u : ι → E)
    (hu : ∀ j ∈ T, ‖u j‖ = 1) :
    LipschitzWith 1 (fun z : E ↦ T.sup' hT fun j ↦ |⟪u j, z⟫|) := by
  let M : E → ℝ := fun z ↦ T.sup' hT fun j ↦ |⟪u j, z⟫|
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  rw [NNReal.coe_one, one_mul, Real.dist_eq, abs_le]
  have hle (a b : E) : M a - M b ≤ dist a b := by
    rw [sub_le_iff_le_add]
    refine Finset.sup'_le hT _ fun j hj ↦ ?_
    have h1 : |⟪u j, a⟫| - |⟪u j, b⟫| ≤ |⟪u j, a - b⟫| := by
      simpa only [inner_sub_right] using abs_sub_abs_le_abs_sub ⟪u j, a⟫ ⟪u j, b⟫
    have h2 : |⟪u j, a - b⟫| ≤ dist a b := by
      calc |⟪u j, a - b⟫| ≤ ‖u j‖ * ‖a - b‖ := abs_real_inner_le_norm (u j) (a - b)
        _ = dist a b := by rw [hu j hj, one_mul, dist_eq_norm]
    have h3 : |⟪u j, b⟫| ≤ M b := Finset.le_sup' (fun k ↦ |⟪u k, b⟫|) hj
    linarith
  exact ⟨by linarith [hle y x, dist_comm x y], hle x y⟩

private def countInnerGt {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (T : Finset ι) (u : ι → E) (θ : ℝ) (z : E) : ℝ :=
  let _ := Classical.propDecidable
  ∑ j ∈ T, if θ < ⟪u j, z⟫ then (1 : ℝ) else 0

private lemma stdGaussian_inner_gt_prob {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {v : E} (hv : ‖v‖ = 1) (θ : ℝ) :
    (stdGaussian E).real {z : E | θ < ⟪v, z⟫} = gaussianQ θ := by
  have hmap : (stdGaussian E).map (fun z ↦ ⟪v, z⟫) = gaussianReal 0 1 := by
    rw [map_inner_stdGaussian (E := E) v]
    congr 1
    exact NNReal.eq (by simp [hv]; rfl)
  have hcont : Continuous (fun z : E ↦ ⟪v, z⟫) := continuous_const.inner continuous_id
  calc (stdGaussian E).real {z | θ < ⟪v, z⟫}
      = ((stdGaussian E).map (fun z ↦ ⟪v, z⟫)).real (Set.Ioi θ) := by
        rw [map_measureReal_apply hcont.measurable measurableSet_Ioi]; rfl
    _ = (gaussianReal 0 1).real (Set.Ioi θ) := by rw [hmap]
    _ = gaussianQ θ := (gaussianQ_eq_measureReal_Ioi θ).symm

private lemma measurable_countInnerGt {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    (T : Finset ι) (u : ι → E) (θ : ℝ) :
    Measurable (countInnerGt T u θ) := by
  classical
  refine Finset.measurable_sum T fun j _ ↦ Measurable.ite ?_ measurable_const measurable_const
  exact measurableSet_lt measurable_const (continuous_const.inner continuous_id).measurable

private lemma integral_countInnerGt_stdGaussian {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {T : Finset ι} (u : ι → E) (hu : ∀ j ∈ T, ‖u j‖ = 1) (θ : ℝ) :
    ∫ z, countInnerGt T u θ z ∂(stdGaussian E) = (T.card : ℝ) * gaussianQ θ := by
  classical
  let γ : Measure E := stdGaussian E
  let f : ι → E → ℝ := fun j z ↦ if θ < ⟪u j, z⟫ then (1 : ℝ) else 0
  have hf_meas (j : ι) : Measurable (f j) :=
    Measurable.ite (measurableSet_lt measurable_const
      (continuous_const.inner continuous_id).measurable) measurable_const measurable_const
  have hf_int (j : ι) : Integrable (f j) γ :=
    Integrable.of_bound (hf_meas j).aestronglyMeasurable 1 (.of_forall fun z ↦ by
      dsimp [f]; split_ifs <;> norm_num)
  have hterm (j : ι) (hj : j ∈ T) : ∫ z, f j z ∂γ = gaussianQ θ := by
    have hmeas : MeasurableSet {z : E | θ < ⟪u j, z⟫} :=
      measurableSet_lt measurable_const (continuous_const.inner continuous_id).measurable
    have hind : f j = ({z : E | θ < ⟪u j, z⟫} : Set E).indicator fun _ ↦ (1 : ℝ) := by
      ext z; simp [f, Set.indicator]
    rw [hind, integral_indicator hmeas, setIntegral_const, smul_eq_mul, mul_one,
      stdGaussian_inner_gt_prob (hu j hj) θ]
  have hcongr : countInnerGt T u θ = fun z ↦ ∑ j ∈ T, f j z := by
    ext z
    simp [countInnerGt, f]
  rw [hcongr, integral_finsetSum T fun j _ ↦ hf_int j, Finset.sum_congr rfl hterm]
  simp

private lemma integral_sq_countInnerGt_le {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {T : Finset ι} (u : ι → E) (hu : ∀ j ∈ T, ‖u j‖ = 1)
    {ρ θ K : ℝ} (hρ : ρ ≤ 1 / 2)
    (hpair : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → |⟪u i, u j⟫| ≤ ρ)
    (hθ : 1 ≤ θ) (hK0 : 0 ≤ K) (hN : 1 ≤ (T.card : ℝ) * gaussianQ θ)
    (hK : 8 * Real.sqrt Real.pi * ((θ ^ 2 + 1) ^ 2 / θ ^ 3) * Real.exp (ρ * θ ^ 2) ≤ K) :
    ∫ z, countInnerGt T u θ z ^ 2 ∂(stdGaussian E) ≤
      (1 + K) * (∫ z, countInnerGt T u θ z ∂(stdGaussian E)) ^ 2 := by
  classical
  let γ : Measure E := stdGaussian E
  let g : ι → ι → E → ℝ := fun i j z ↦ if θ < ⟪u i, z⟫ ∧ θ < ⟪u j, z⟫ then (1 : ℝ) else 0
  have hmeas_gt (j : ι) : MeasurableSet {z : E | θ < ⟪u j, z⟫} :=
    measurableSet_lt measurable_const (continuous_const.inner continuous_id).measurable
  have hmeas_inter (i j : ι) : MeasurableSet {z : E | θ < ⟪u i, z⟫ ∧ θ < ⟪u j, z⟫} := by
    rw [Set.ofPred_and]; exact (hmeas_gt i).inter (hmeas_gt j)
  have hg_meas (i j : ι) : Measurable (g i j) :=
    Measurable.ite (hmeas_inter i j) measurable_const measurable_const
  have hg_int (i j : ι) : Integrable (g i j) γ :=
    Integrable.of_bound (hg_meas i j).aestronglyMeasurable 1 (.of_forall fun z ↦ by
      dsimp [g]; split_ifs <;> norm_num)
  have hsum_int (i : ι) : Integrable (fun z ↦ ∑ j ∈ T, g i j z) γ :=
    integrable_finsetSum T fun j _ ↦ hg_int i j
  have hsq_eq (z : E) : countInnerGt T u θ z ^ 2 = ∑ i ∈ T, ∑ j ∈ T, g i j z := by
    dsimp [countInnerGt, g]
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> simp_all
  simp_rw [hsq_eq]
  rw [integral_finsetSum T fun i _ ↦ hsum_int i]
  have hsplit : ∑ i ∈ T, ∫ z, ∑ j ∈ T, g i j z ∂γ =
      (∑ i ∈ T, ∫ z, g i i z ∂γ) + ∑ i ∈ T, ∑ j ∈ T.erase i, ∫ z, g i j z ∂γ := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [integral_finsetSum T fun j _ ↦ hg_int i j, ← Finset.add_sum_erase T _ hi]
  have hEN : ∫ z, countInnerGt T u θ z ∂γ = (T.card : ℝ) * gaussianQ θ :=
    integral_countInnerGt_stdGaussian u hu θ
  have hdiag : ∑ i ∈ T, ∫ z, g i i z ∂γ = ∫ z, countInnerGt T u θ z ∂γ := by
    have hterm (i : ι) (hi : i ∈ T) : ∫ z, g i i z ∂γ = gaussianQ θ := by
      have hind : g i i = ({z : E | θ < ⟪u i, z⟫} : Set E).indicator fun _ ↦ (1 : ℝ) := by
        ext z; simp [g, Set.indicator]
      rw [hind, integral_indicator (hmeas_gt i), setIntegral_const, smul_eq_mul, mul_one,
        stdGaussian_inner_gt_prob (hu i hi) θ]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, hEN]
  have hoff : ∑ i ∈ T, ∑ j ∈ T.erase i, ∫ z, g i j z ∂γ ≤
      K * (∫ z, countInnerGt T u θ z ∂γ) ^ 2 := by
    have hterm (i : ι) (hi : i ∈ T) (j : ι) (hj : j ∈ T.erase i) :
        ∫ z, g i j z ∂γ ≤ K * gaussianQ θ ^ 2 := by
      have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
      have hjT : j ∈ T := (Finset.mem_erase.mp hj).2
      have hind : g i j =
          ({z : E | θ < ⟪u i, z⟫ ∧ θ < ⟪u j, z⟫} : Set E).indicator fun _ ↦ (1 : ℝ) := by
        ext z; simp [g, Set.indicator]
      rw [hind, integral_indicator (hmeas_inter i j), setIntegral_const, smul_eq_mul, mul_one]
      have hp_le := stdGaussian_pair_inner_gt_le (E := E) (hu i hi) (hu j hjT)
        (hpair i hi j hjT hij) hρ hθ
      exact hp_le.trans (mul_le_mul_of_nonneg_right hK (sq_nonneg _))
    calc ∑ i ∈ T, ∑ j ∈ T.erase i, ∫ z, g i j z ∂γ
        ≤ ∑ i ∈ T, ∑ _j ∈ T.erase i, (K * gaussianQ θ ^ 2) :=
          Finset.sum_le_sum fun i hi ↦ Finset.sum_le_sum fun j hj ↦ hterm i hi j hj
      _ ≤ ∑ i ∈ T, ∑ _j ∈ T, (K * gaussianQ θ ^ 2) :=
          Finset.sum_le_sum fun i _ ↦
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset i T)
              fun _ _ _ ↦ mul_nonneg hK0 (sq_nonneg _)
      _ = K * ((T.card : ℝ) * gaussianQ θ) ^ 2 := by
          simp [Finset.sum_const, nsmul_eq_mul]; ring
      _ = K * (∫ z, countInnerGt T u θ z ∂γ) ^ 2 := by rw [hEN]
  have hEN_ge : 1 ≤ ∫ z, countInnerGt T u θ z ∂γ := hEN ▸ hN
  have hEN_le_sq : ∫ z, countInnerGt T u θ z ∂γ ≤ (∫ z, countInnerGt T u θ z ∂γ) ^ 2 := by
    nlinarith
  rw [hsplit]
  linarith

private lemma stdGaussian_sup_inner_pz_lower {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {T : Finset ι} (hT : T.Nonempty) (u : ι → E) (hu : ∀ j ∈ T, ‖u j‖ = 1)
    {ρ θ K : ℝ} (hρ : ρ ≤ 1 / 2)
    (hpair : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → |⟪u i, u j⟫| ≤ ρ)
    (hθ : 1 ≤ θ) (hK0 : 0 ≤ K) (hN : 1 ≤ (T.card : ℝ) * gaussianQ θ)
    (hK : 8 * Real.sqrt Real.pi * ((θ ^ 2 + 1) ^ 2 / θ ^ 3) * Real.exp (ρ * θ ^ 2) ≤ K) :
    1 / (1 + K) ≤ (stdGaussian E).real {z : E | θ < T.sup' hT fun j ↦ |⟪u j, z⟫|} := by
  classical
  let γ : Measure E := stdGaussian E
  let N : E → ℝ := countInnerGt T u θ
  let M : E → ℝ := fun z ↦ T.sup' hT fun j ↦ |⟪u j, z⟫|
  have hN_meas : Measurable N := measurable_countInnerGt T u θ
  have hN_nonneg (z : E) : 0 ≤ N z := by
    refine Finset.sum_nonneg fun j _ ↦ ?_
    split_ifs <;> norm_num
  have hN_memLp : MemLp N 2 γ :=
    MemLp.of_bound hN_meas.aestronglyMeasurable (T.card : ℝ) (.of_forall fun z ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hN_nonneg z)]
      calc N z ≤ ∑ _j ∈ T, (1 : ℝ) :=
            Finset.sum_le_sum fun j _ ↦ by split_ifs <;> norm_num
        _ = (T.card : ℝ) := by simp)
  have hEN : ∫ z, N z ∂γ = (T.card : ℝ) * gaussianQ θ :=
    integral_countInnerGt_stdGaussian u hu θ
  have hEN2 : ∫ z, N z ^ 2 ∂γ ≤ (1 + K) * (∫ z, N z ∂γ) ^ 2 :=
    integral_sq_countInnerGt_le u hu hρ hpair hθ hK0 hN hK
  let A : Set E := {z | 0 < N z}
  have hA_meas : MeasurableSet A := measurableSet_lt measurable_const hN_meas
  have hA_sub : A ⊆ {z | θ < M z} := fun z hz ↦ by
    rw [Set.mem_ofPred_eq] at hz ⊢
    have hex : ∃ j ∈ T, 0 < (if θ < ⟪u j, z⟫ then (1 : ℝ) else 0) := by
      by_contra hall
      push Not at hall
      have h0 : N z ≤ 0 := by
        refine Finset.sum_nonpos fun j hj ↦ ?_
        simpa using hall j hj
      linarith
    obtain ⟨j, hjT, hjpos⟩ := hex
    have hθj : θ < ⟪u j, z⟫ := by
      split_ifs at hjpos with h
      · exact h
      · linarith
    exact hθj.trans_le (le_trans (le_abs_self _) (Finset.le_sup' (fun k ↦ |⟪u k, z⟫|) hjT))
  have hN_eq (z : E) : N z = N z * A.indicator 1 z := by
    by_cases hz : 0 < N z
    · have hzA : z ∈ A := hz
      simp [hzA]
    · have hz0 : N z = 0 := le_antisymm (not_lt.mp hz) (hN_nonneg z)
      simp [hz0]
  have hind_memLp : MemLp (A.indicator (1 : E → ℝ)) 2 γ :=
    MemLp.of_bound ((measurable_const.indicator hA_meas).aestronglyMeasurable) 1
      (.of_forall fun z ↦ by rw [Real.norm_eq_abs]; by_cases hz : z ∈ A <;> simp [hz])
  have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hN_memLp hind_memLp
  have hlhs : (∫ z, N z * A.indicator 1 z ∂γ) ^ 2 = (∫ z, N z ∂γ) ^ 2 := by
    congr 1; exact integral_congr_ae (.of_forall fun z ↦ (hN_eq z).symm)
  have hrhs2 : ∫ z, (A.indicator (1 : E → ℝ) z) ^ 2 ∂γ = γ.real A := by
    have hsq : (fun z ↦ (A.indicator (1 : E → ℝ) z) ^ 2) = A.indicator 1 := by
      ext z; by_cases hz : z ∈ A <;> simp [hz]
    rw [hsq, integral_indicator_one hA_meas]
  rw [hlhs, hrhs2] at hcs
  have h1K : 0 < 1 + K := by linarith
  have hcs' : (∫ z, N z ∂γ) ^ 2 ≤ ((1 + K) * (∫ z, N z ∂γ) ^ 2) * γ.real A :=
    hcs.trans (mul_le_mul_of_nonneg_right hEN2 measureReal_nonneg)
  have hA_ge : 1 / (1 + K) ≤ γ.real A := by
    rw [div_le_iff₀ h1K]
    nlinarith [mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ (∫ z, N z ∂γ) ^ 2 by
      have : 1 ≤ ∫ z, N z ∂γ := hEN ▸ hN
      nlinarith) h1K.le]
  exact hA_ge.trans (measureReal_mono hA_sub)

private lemma stdGaussian_mean_ge_of_lipschitz_tail {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {M : E → ℝ} (hM_lip : LipschitzWith 1 M) {θ K : ℝ} (hK0 : 0 ≤ K)
    (hPZ : 1 / (1 + K) ≤ (stdGaussian E).real {z | θ < M z}) :
    θ - Real.sqrt (2 * Real.log (2 * (1 + K))) ≤ ∫ z, M z ∂(stdGaussian E) := by
  let ε : ℝ := Real.sqrt (2 * Real.log (2 * (1 + K)))
  have hlog_pos : 0 < 2 * Real.log (2 * (1 + K)) :=
    mul_pos two_pos (Real.log_pos (by linarith))
  have hε_nonneg : 0 ≤ ε := Real.sqrt_nonneg _
  by_contra hlt
  rw [not_le] at hlt
  have hsub : {z | θ < M z} ⊆ {z | ε ≤ M z - ∫ y, M y ∂(stdGaussian E)} := fun z hz ↦ by
    rw [Set.mem_ofPred_eq] at hz ⊢; linarith
  have hconc := measureReal_stdGaussian_sub_integral_ge_le_of_lipschitzWith hM_lip hε_nonneg
  have hexp_eq : Real.exp (-ε ^ 2 / (2 * ((1 : NNReal) : ℝ) ^ 2)) = 1 / (2 * (1 + K)) := by
    dsimp [ε]
    rw [Real.sq_sqrt hlog_pos.le,
      show -(2 * Real.log (2 * (1 + K))) / (2 * 1 ^ 2) = -Real.log (2 * (1 + K)) by ring,
      Real.exp_neg, Real.exp_log (by linarith), one_div]
  have hbad : 1 / (1 + K) ≤ 1 / (2 * (1 + K)) :=
    hPZ.trans ((measureReal_mono hsub).trans (hconc.trans_eq hexp_eq))
  have h1K : 0 < 1 + K := by linarith
  rw [div_le_div_iff₀ h1K (by linarith)] at hbad
  linarith

private lemma stdGaussian_quantile_ge_sub_mean {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {M : E → ℝ} (hM_lip : LipschitzWith 1 M) {α : ℝ} (hα : α ∈ Set.Ioo 0 (1 / 2)) :
    ∫ z, M z ∂(stdGaussian E) - Real.sqrt (2 * Real.log 4) ≤
      ((stdGaussian E).map M).quantile (1 - α) := by
  let γ : Measure E := stdGaussian E
  let q : ℝ := (γ.map M).quantile (1 - α)
  let δ : ℝ := Real.sqrt (2 * Real.log 4)
  have hlog4 : 0 < 2 * Real.log 4 := mul_pos two_pos (Real.log_pos (by norm_num))
  have hδ_nonneg : 0 ≤ δ := Real.sqrt_nonneg _
  have hprob : 1 - α ≤ γ.real {z | M z ≤ q} := by
    have h1 : 1 - α ≤ cdf (γ.map M) q :=
      Measure.le_cdf_quantile (γ.map M) (by linarith [hα.1])
    rw [cdf_eq_real, map_measureReal_apply hM_lip.continuous.measurable measurableSet_Iic] at h1
    exact h1
  by_contra hlt
  rw [not_le] at hlt
  have hsub : {z | M z ≤ q} ⊆ {z | δ ≤ (-M) z - ∫ y, (-M) y ∂γ} := fun z hz ↦ by
    rw [Set.mem_ofPred_eq] at hz ⊢
    have hint_neg : ∫ y, (-M) y ∂γ = -∫ y, M y ∂γ := integral_neg M
    rw [Pi.neg_apply, hint_neg]
    linarith
  have hneg_lip : LipschitzWith 1 (fun z ↦ -M z) := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro x y
    rw [NNReal.coe_one, one_mul, Real.dist_eq, show -M x - -M y = -(M x - M y) by ring,
      abs_neg, ← Real.dist_eq]
    have hM1 := hM_lip.dist_le_mul x y
    rwa [NNReal.coe_one, one_mul] at hM1
  have hconc := measureReal_stdGaussian_sub_integral_ge_le_of_lipschitzWith hneg_lip hδ_nonneg
  have hexp_eq : Real.exp (-δ ^ 2 / (2 * ((1 : NNReal) : ℝ) ^ 2)) = 1 / 4 := by
    dsimp [δ]
    rw [Real.sq_sqrt hlog4.le,
      show -(2 * Real.log 4) / (2 * 1 ^ 2) = -Real.log 4 by ring,
      Real.exp_neg, Real.exp_log (by norm_num), one_div]
  have hbad : 1 / 2 < (1 / 4 : ℝ) :=
    (by linarith [hα.2] : 1 / 2 < 1 - α).trans_le
      (hprob.trans ((measureReal_mono hsub).trans (hconc.trans_eq hexp_eq)))
  norm_num at hbad

/-- Paley–Zygmund and Gaussian Lipschitz-concentration lower bound for the `(1 - α)`-quantile of
`sup_{j ∈ T} |⟪u j, Z⟫|` under `Z ~ stdGaussian E`. -/
theorem stdGaussian_sup_inner_quantile_ge {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {T : Finset ι} (hT : T.Nonempty) (u : ι → E) (hu : ∀ j ∈ T, ‖u j‖ = 1)
    {ρ θ α : ℝ} (hρ : ρ ≤ 1 / 2)
    (hpair : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → |⟪u i, u j⟫| ≤ ρ)
    (hθ : 1 ≤ θ) (hN : 1 ≤ (T.card : ℝ) * gaussianQ θ)
    (hα : α ∈ Set.Ioo 0 (1 / 2)) :
    θ - Real.sqrt (2 * Real.log (2 * (1 +
          8 * Real.sqrt Real.pi * ((θ ^ 2 + 1) ^ 2 / θ ^ 3) * Real.exp (ρ * θ ^ 2)))) -
        Real.sqrt (2 * Real.log 4) ≤
      ((stdGaussian E).map (fun z ↦ T.sup' hT (fun j ↦ |⟪u j, z⟫|))).quantile (1 - α) := by
  classical
  let K : ℝ := 8 * Real.sqrt Real.pi * ((θ ^ 2 + 1) ^ 2 / θ ^ 3) * Real.exp (ρ * θ ^ 2)
  have hθ_pos : 0 < θ := by linarith
  have hK0 : 0 ≤ K := by dsimp [K]; positivity
  let M : E → ℝ := fun z ↦ T.sup' hT fun j ↦ |⟪u j, z⟫|
  have hM_lip : LipschitzWith 1 M := lipschitzWith_sup_abs_inner hT u hu
  have hPZ : 1 / (1 + K) ≤ (stdGaussian E).real {z | θ < M z} :=
    stdGaussian_sup_inner_pz_lower hT u hu hρ hpair hθ hK0 hN le_rfl
  have hmean := stdGaussian_mean_ge_of_lipschitz_tail hM_lip hK0 hPZ
  have hquant := stdGaussian_quantile_ge_sub_mean hM_lip hα
  linarith

end Papers.arxiv_2105_09028

end
