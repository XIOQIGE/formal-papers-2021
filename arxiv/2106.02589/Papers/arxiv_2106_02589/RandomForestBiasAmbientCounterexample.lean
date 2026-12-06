module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maya Ramchandran, Rajarshi Mukherjee, "On
   Ensembling vs Merging: Least Squares and Random Forests under Covariate Shift",
   arXiv:2106.02589, https://arxiv.org/abs/2106.02589. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2106_02589.RandomForestBiasCounterexamples

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Theorem 5 Ambient Merged Counterexample on Separated Clusters (`arXiv:2106.02589`)

Formalization of `theorem5_ambient_merged_counterexample`:

* For `K = 2` separated `1/2`-width clusters `[0, 1/2]` and `[100, 100.5]`, `p = 1`, `r = 1`,
  `ω = 1/2`, and `k_n = 2 + n^(1/2)`, the naive ambient Merged forest `rfSpanMergedWeight` over
  `[0, 100.5]` produces dyadic cells of width `100.5 * 2^(-L)` instead of `0.5 * 2^(-L)`, forcing
  both `rfNonemptySquaredBias` and `rfSquaredBias` to strictly exceed the Theorem 5 rate
  `4^(r - 1) * ω^2 * S * k_n ^ logb 2 (1 - 3 * p_n / 4) * (1 + ε(n))` eventually.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal unitInterval

namespace Papers.arxiv_2106_02589

open scoped Papers.arxiv_2106_02589

/-! ### Section 1: Separated Clusters and Ambient Cell Geometry -/

section AmbientCounterexample

/-- Left endpoints `![0, 100]` for the separated two-cluster counterexample to ambient merging. -/
@[nolint defsWithUnderscore]
def sepClusterA : Fin 2 → ℝ := ![0, 100]

/-- Right endpoints `![1/2, 201/2]` for the separated two-cluster counterexample. -/
@[nolint defsWithUnderscore]
def sepClusterB : Fin 2 → ℝ := ![1 / 2, 201 / 2]

lemma sepClusterA_def : sepClusterA = ![0, 100] := by rfl
lemma sepClusterB_def : sepClusterB = ![1 / 2, 201 / 2] := by rfl

private lemma sepCluster_width (t : Fin 2) : sepClusterB t - sepClusterA t = 1 / 2 := by
  fin_cases t <;> norm_num [sepClusterA_def, sepClusterB_def]

private lemma sepCluster_lt (t : Fin 2) : sepClusterA t < sepClusterB t := by
  linarith [sepCluster_width t]

private lemma integral_sq_centered_interval {ℓ u : ℝ} :
    ∫ y in ℓ..u, ((ℓ + u) / 2 - y) ^ 2 = (u - ℓ) ^ 3 / 12 := by
  have hfun : (fun y : ℝ ↦ ((ℓ + u) / 2 - y) ^ 2) =
      fun y ↦ ((ℓ + u) / 2) ^ 2 - 2 * ((ℓ + u) / 2) * y + y ^ 2 := by
    ext y; ring
  have h1 : IntervalIntegrable (fun _ : ℝ ↦ ((ℓ + u) / 2) ^ 2) volume ℓ u :=
    intervalIntegrable_const
  have h2 : IntervalIntegrable (fun y : ℝ ↦ 2 * ((ℓ + u) / 2) * y) volume ℓ u :=
    (continuous_const.mul continuous_id).intervalIntegrable ℓ u
  have h3 : IntervalIntegrable (fun y : ℝ ↦ y ^ 2) volume ℓ u :=
    (continuous_id.pow 2).intervalIntegrable ℓ u
  rw [hfun, intervalIntegral.integral_add (h1.sub h2) h3,
    intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_const, smul_eq_mul,
    intervalIntegral.integral_const_mul, integral_id, integral_pow]
  ring

private lemma ambient_cell_interval_eq_of_mem_Ioo {L m : ℕ} {w x : ℝ}
    (hw : w = (201 / 2 : ℝ) * (2 : ℝ) ^ (-(L : ℤ)))
    (hm : ((m : ℝ) + 1) * w ≤ 1 / 4)
    (hx : x ∈ Set.Ioo ((m : ℝ) * w) (((m : ℝ) + 1) * w)) :
    dyadicLeftEndpoint 0 (201 / 2) L (x / (201 / 2)) = (m : ℝ) * w ∧
      dyadicRightEndpoint 0 (201 / 2) L (x / (201 / 2)) = ((m : ℝ) + 1) * w := by
  have hw_pos : 0 < w := by rw [hw]; positivity
  have hw_pow : (201 / 2 : ℝ) / (2 : ℝ) ^ L = w := by
    rw [hw, zpow_neg, zpow_natCast, div_eq_mul_inv]
  have hx_mul : (x / (201 / 2)) * (2 : ℝ) ^ L = x / w := by
    rw [← hw_pow]
    field_simp
  have hx_lo : (m : ℝ) < x / w := (lt_div_iff₀ hw_pos).mpr hx.1
  have hx_hi : x / w < (m : ℝ) + 1 := (div_lt_iff₀ hw_pos).mpr hx.2
  have hm_nn : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
  have hfl : Nat.floor ((x / (201 / 2)) * (2 : ℝ) ^ L) = m := by
    rw [hx_mul]
    exact Nat.floor_eq_iff (div_nonneg (by nlinarith [hx.1]) hw_pos.le) |>.mpr ⟨hx_lo.le, hx_hi⟩
  have hm_lt_pow : m < 2 ^ L := by
    have hm_le : ((m : ℝ) + 1) * w < (201 / 2 : ℝ) := hm.trans_lt (by norm_num)
    have hpow_eq : ((2 ^ L : ℕ) : ℝ) * w = (201 / 2 : ℝ) := by
      rw [hw, zpow_neg, zpow_natCast, Nat.cast_pow, Nat.cast_ofNat]
      field_simp
    have hmR : ((m : ℝ) + 1) * w < ((2 ^ L : ℕ) : ℝ) * w := hm_le.trans_eq hpow_eq.symm
    have hm_ltR : (m : ℝ) < ((2 ^ L : ℕ) : ℝ) := by
      have : (m : ℝ) + 1 < ((2 ^ L : ℕ) : ℝ) := (mul_lt_mul_iff_left₀ hw_pos).mp hmR
      linarith
    exact_mod_cast hm_ltR
  have hidx : dyadicIndex L (x / (201 / 2)) = m := by
    rw [dyadicIndex_def, hfl]
    exact min_eq_right (Nat.le_pred_of_lt hm_lt_pow)
  rw [dyadicLeftEndpoint_def, dyadicRightEndpoint_def, hidx, zero_add, zero_add]
  refine ⟨?_, ?_⟩
  · calc
      (201 / 2 : ℝ) * ((m : ℝ) / (2 : ℝ) ^ L) = (m : ℝ) * ((201 / 2 : ℝ) / (2 : ℝ) ^ L) := by ring
      _ = (m : ℝ) * w := by rw [hw_pow]
  · calc
      (201 / 2 : ℝ) * (((m : ℝ) + 1) / (2 : ℝ) ^ L)
          = ((m : ℝ) + 1) * ((201 / 2 : ℝ) / (2 : ℝ) ^ L) := by ring
      _ = ((m : ℝ) + 1) * w := by rw [hw_pow]

private lemma jensen_sq_le_integral_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {g : Ω → ℝ} (hg : Integrable g P)
    (hg2 : Integrable (fun ω ↦ g ω ^ 2) P) :
    (∫ ω, g ω ∂P) ^ 2 ≤ ∫ ω, g ω ^ 2 ∂P := by
  set c : ℝ := ∫ ω, g ω ∂P
  have hfun : (fun ω ↦ (g ω - c) ^ 2) = fun ω ↦ g ω ^ 2 - (2 * c * g ω - c ^ 2) := by
    ext ω; ring
  have hint_sub : Integrable (fun ω ↦ 2 * c * g ω - c ^ 2) P :=
    (hg.const_mul (2 * c)).sub (integrable_const (c ^ 2))
  have h0 : 0 ≤ ∫ ω, (g ω - c) ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
  rw [hfun, integral_sub hg2 hint_sub, integral_sub (hg.const_mul (2 * c)) (integrable_const _),
    integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul] at h0
  change 0 ≤ (∫ ω, g ω ^ 2 ∂P) - (2 * c * c - c ^ 2) at h0
  linarith

private lemma integral_pi_fin_one_eq {μ : Measure ℝ} (f : ℝ → ℝ) :
    ∫ x : Fin 1 → ℝ, f (x 0) ∂(Measure.pi fun _ : Fin 1 ↦ μ) = ∫ y : ℝ, f y ∂μ := by
  let e : (Fin 1 → ℝ) ≃ᵐ ℝ := MeasurableEquiv.piUnique (fun _ : Fin 1 ↦ ℝ)
  have hmp : MeasurePreserving e (Measure.pi fun _ : Fin 1 ↦ μ) μ := by
    convert measurePreserving_piUnique (fun _ : Fin 1 ↦ μ)
  rw [← hmp.integral_comp' (g := f)]
  rfl

private lemma ambient_cell_geom {L : ℕ} {w : ℝ}
    (hw : w = (201 / 2 : ℝ) * (2 : ℝ) ^ (-(L : ℤ))) (hw_le : w ≤ 1 / 4)
    (zStar : Fin 2 × (Fin 1 → ℝ)) (hz2 : zStar.2 0 ∈ Set.Ioo 0 (1 / 4)) :
    let ℓ := dyadicLeftEndpoint 0 (201 / 2) L (zStar.2 0 / (201 / 2))
    let u := dyadicRightEndpoint 0 (201 / 2) L (zStar.2 0 / (201 / 2))
    u - ℓ = w ∧ zStar.2 0 ∈ Set.Icc ℓ u ∧ ℓ < u ∧ Set.Ioc ℓ u ⊆ Set.Ioc 0 (1 / 2) := by
  intro ℓ u
  have hw_pos : 0 < w := by rw [hw]; positivity
  have hdiff : u - ℓ = w := by dsimp only [ℓ, u]; rw [dyadicRightEndpoint_sub_left, hw]
  have hℓ0 : 0 ≤ ℓ := dyadicLeftEndpoint_ge (a := 0) (ω := 201 / 2) (by norm_num) L _
  have hz_big : zStar.2 0 ∈ Set.Icc (0 : ℝ) (0 + 201 / 2) := ⟨hz2.1.le, by linarith [hz2.2]⟩
  have hz_lu' := mem_Icc_dyadicEndpoints_of_mem_Icc (a := 0) (ω := 201 / 2) (by norm_num) L hz_big
  rw [sub_zero] at hz_lu'
  have hz_lu : zStar.2 0 ∈ Set.Icc ℓ u := hz_lu'
  have hu_le : u ≤ 1 / 2 := by linarith [hdiff, hz_lu.1, hz2.2, hw_le]
  have hlu_lt : ℓ < u := by linarith
  have hsub : Set.Ioc ℓ u ⊆ Set.Ioc 0 (1 / 2) := fun y hy ↦ ⟨hℓ0.trans_lt hy.1, hy.2.trans hu_le⟩
  exact ⟨hdiff, hz_lu, hlu_lt, hsub⟩

private lemma ambient_cell_real_eq {ℓ u w : ℝ} (hw_pos : 0 < w) (hdiff : u - ℓ = w)
    (hlu_lt : ℓ < u) (hsub : Set.Ioc ℓ u ⊆ Set.Ioc 0 (1 / 2)) :
    (clusterPointMeasure 2 1 sepClusterA sepClusterB).real
        {z : Fin 2 × (Fin 1 → ℝ) | z.2 0 ∈ Set.Ioc ℓ u} = w := by
  have hE_meas : MeasurableSet {z : Fin 2 × (Fin 1 → ℝ) | z.2 0 ∈ Set.Ioc ℓ u} :=
    measurableSet_Ioc.preimage ((measurable_pi_apply 0).comp measurable_snd)
  have hpi0 : (Measure.pi fun _ : Fin 1 ↦
      TauCeti.Probability.uniformMeasure (sepClusterA 0) (sepClusterB 0)).real
        {x : Fin 1 → ℝ | ((0 : Fin 2), x) ∈
          {z : Fin 2 × (Fin 1 → ℝ) | z.2 0 ∈ Set.Ioc ℓ u}} = 2 * w := by
    have : IsProbabilityMeasure
        (TauCeti.Probability.uniformMeasure (sepClusterA 0) (sepClusterB 0)) :=
      TauCeti.Probability.isProbabilityMeasure_uniformMeasure (sepCluster_lt 0)
    have hset : {x : Fin 1 → ℝ | ((0 : Fin 2), x) ∈
          {z : Fin 2 × (Fin 1 → ℝ) | z.2 0 ∈ Set.Ioc ℓ u}} =
        Set.univ.pi fun _ : Fin 1 ↦ Set.Ioc ℓ u := by
      ext x; simp
    have ha0 : sepClusterA 0 = 0 := by simp [sepClusterA_def]
    have hb0 : sepClusterB 0 = 1 / 2 := by norm_num [sepClusterB_def]
    rw [hset, Measure.real, Measure.pi_pi, ENNReal.toReal_prod, Fintype.prod_unique,
      TauCeti.Probability.uniformMeasure_apply, ha0, hb0, Set.inter_eq_left.mpr hsub,
      Real.volume_Ioc, hdiff, ENNReal.toReal_mul, ENNReal.toReal_inv,
      show (1 / 2 : ℝ) - 0 = 1 / 2 by norm_num, ENNReal.toReal_ofReal (by norm_num),
      ENNReal.toReal_ofReal hw_pos.le]
    ring
  have hpi1 : (Measure.pi fun _ : Fin 1 ↦
      TauCeti.Probability.uniformMeasure (sepClusterA 1) (sepClusterB 1)).real
        {x : Fin 1 → ℝ | ((1 : Fin 2), x) ∈
          {z : Fin 2 × (Fin 1 → ℝ) | z.2 0 ∈ Set.Ioc ℓ u}} = 0 := by
    have : IsProbabilityMeasure
        (TauCeti.Probability.uniformMeasure (sepClusterA 1) (sepClusterB 1)) :=
      TauCeti.Probability.isProbabilityMeasure_uniformMeasure (sepCluster_lt 1)
    have hset : {x : Fin 1 → ℝ | ((1 : Fin 2), x) ∈
          {z : Fin 2 × (Fin 1 → ℝ) | z.2 0 ∈ Set.Ioc ℓ u}} =
        Set.univ.pi fun _ : Fin 1 ↦ Set.Ioc ℓ u := by
      ext x; simp
    have ha1 : sepClusterA 1 = 100 := by norm_num [sepClusterA_def]
    have hb1 : sepClusterB 1 = 201 / 2 := by norm_num [sepClusterB_def]
    have hu_le : u ≤ 1 / 2 := (hsub ⟨hlu_lt, le_rfl⟩).2
    have hinter : Set.Ioc ℓ u ∩ Set.Ioc (100 : ℝ) (201 / 2) = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      intro y hy
      linarith [hy.1.2, hy.2.1, hu_le]
    rw [hset, Measure.real, Measure.pi_pi, ENNReal.toReal_prod, Fintype.prod_unique,
      TauCeti.Probability.uniformMeasure_apply, ha1, hb1, hinter, measure_empty, mul_zero,
      ENNReal.toReal_zero]
  rw [clusterPointMeasure_real_eq sepCluster_lt hE_meas, Fin.sum_univ_two, hpi0, hpi1]
  ring

private lemma ambient_cell_moment_eq {ℓ u w z0 : ℝ} (hw_pos : 0 < w) (hdiff : u - ℓ = w)
    (hz_lu : z0 ∈ Set.Icc ℓ u) (hlu_lt : ℓ < u) (hsub : Set.Ioc ℓ u ⊆ Set.Ioc 0 (1 / 2)) :
    ∫ z : Fin 2 × (Fin 1 → ℝ), (if z.2 0 ∈ Set.Ioc ℓ u then z.2 0 - z0 else 0)
        ∂clusterPointMeasure 2 1 sepClusterA sepClusterB =
      w * ((ℓ + u) / 2 - z0) := by
  let F1 : ℝ → ℝ := (Set.Ioc ℓ u).indicator (fun y ↦ y - z0)
  have hF1_meas : Measurable F1 :=
    (continuous_id.sub continuous_const).measurable.indicator measurableSet_Ioc
  have hpi_int : ∀ t : Fin 2, Integrable (fun x : Fin 1 → ℝ ↦ F1 (x 0))
      (Measure.pi fun _ : Fin 1 ↦
        TauCeti.Probability.uniformMeasure (sepClusterA t) (sepClusterB t)) := fun t ↦ by
    have : IsProbabilityMeasure
        (TauCeti.Probability.uniformMeasure (sepClusterA t) (sepClusterB t)) :=
      TauCeti.Probability.isProbabilityMeasure_uniformMeasure (sepCluster_lt t)
    refine Integrable.of_bound (hF1_meas.comp (measurable_pi_apply 0)).aestronglyMeasurable w
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs]
    dsimp only [F1]
    by_cases hx : x 0 ∈ Set.Ioc ℓ u
    · rw [Set.indicator_of_mem hx, abs_le]
      constructor <;> linarith [hx.1, hx.2, hz_lu.1, hz_lu.2, hdiff]
    · rw [Set.indicator_of_notMem hx, abs_zero]
      exact hw_pos.le
  have heq_F1 : (fun z : Fin 2 × (Fin 1 → ℝ) ↦ if z.2 0 ∈ Set.Ioc ℓ u then z.2 0 - z0 else 0) =
      fun z ↦ F1 (z.2 0) := by
    ext z; simp [F1, Set.indicator]
  have h0 : (∫ x : Fin 1 → ℝ, F1 (x 0)
        ∂(Measure.pi fun _ : Fin 1 ↦
          TauCeti.Probability.uniformMeasure (sepClusterA 0) (sepClusterB 0))) =
      2 * (w * ((ℓ + u) / 2 - z0)) := by
    have : IsProbabilityMeasure
        (TauCeti.Probability.uniformMeasure (sepClusterA 0) (sepClusterB 0)) :=
      TauCeti.Probability.isProbabilityMeasure_uniformMeasure (sepCluster_lt 0)
    have ha0 : sepClusterA 0 = 0 := by simp [sepClusterA_def]
    have hb0 : sepClusterB 0 = 1 / 2 := by norm_num [sepClusterB_def]
    rw [integral_pi_fin_one_eq, ha0, hb0, TauCeti.Probability.uniformMeasure_eq_smul,
      integral_smul_measure]
    dsimp only [F1]
    rw [setIntegral_indicator measurableSet_Ioc, Set.inter_eq_right.mpr hsub,
      ← intervalIntegral.integral_of_le hlu_lt.le]
    have hint_lin : ∫ y in ℓ..u, (y - z0) = (u ^ 2 - ℓ ^ 2) / 2 - (u - ℓ) * z0 := by
      have hid : IntervalIntegrable (fun y : ℝ ↦ y) volume ℓ u :=
        continuous_id.intervalIntegrable ℓ u
      rw [intervalIntegral.integral_sub hid intervalIntegrable_const, integral_id,
        intervalIntegral.integral_const, smul_eq_mul]
    have hlin : (u ^ 2 - ℓ ^ 2) / 2 - (u - ℓ) * z0 = w * ((ℓ + u) / 2 - z0) := by
      rw [← hdiff]; ring
    have hinv2 : (ENNReal.ofReal ((1 / 2 : ℝ) - 0))⁻¹.toReal = 2 := by
      rw [ENNReal.toReal_inv, show (1 / 2 : ℝ) - 0 = 1 / 2 by norm_num,
        ENNReal.toReal_ofReal (by norm_num)]
      norm_num
    rw [hint_lin, hlin, smul_eq_mul, hinv2]
  have h1 : (∫ x : Fin 1 → ℝ, F1 (x 0)
        ∂(Measure.pi fun _ : Fin 1 ↦
          TauCeti.Probability.uniformMeasure (sepClusterA 1) (sepClusterB 1))) = 0 := by
    have : IsProbabilityMeasure
        (TauCeti.Probability.uniformMeasure (sepClusterA 1) (sepClusterB 1)) :=
      TauCeti.Probability.isProbabilityMeasure_uniformMeasure (sepCluster_lt 1)
    rw [integral_pi_fin_one_eq]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [ae_mem_Ioo_uniformMeasure (a := sepClusterA 1) (b := sepClusterB 1)]
      with y hy
    have hy100 : (100 : ℝ) < y := by
      have : sepClusterA 1 = 100 := by norm_num [sepClusterA_def]
      linarith [hy.1]
    have hnot : y ∉ Set.Ioc ℓ u := fun hmem ↦ by linarith [(hsub hmem).2]
    exact Set.indicator_of_notMem hnot _
  rw [heq_F1, integral_clusterPointMeasure sepCluster_lt _ hpi_int, Fin.sum_univ_two, h0, h1]
  ring

private lemma ambient_cell_measure_and_moment {L : ℕ} {w : ℝ}
    (hw : w = (201 / 2 : ℝ) * (2 : ℝ) ^ (-(L : ℤ))) (hw_le : w ≤ 1 / 4)
    (zStar : Fin 2 × (Fin 1 → ℝ)) (_hz1 : zStar.1 = 0) (hz2 : zStar.2 0 ∈ Set.Ioo 0 (1 / 4)) :
    let ℓ := dyadicLeftEndpoint 0 (201 / 2) L (zStar.2 0 / (201 / 2))
    let u := dyadicRightEndpoint 0 (201 / 2) L (zStar.2 0 / (201 / 2))
    let ZMeas := clusterPointMeasure 2 1 sepClusterA sepClusterB
    let E_z : (Fin 2 × (Fin 1 → ℝ)) → Prop := fun z ↦ z.2 0 ∈ Set.Ioc ℓ u
    MeasurableSet {z | E_z z} ∧
      Set.Ioc ℓ u ⊆ Set.Ioc 0 (1 / 2) ∧
      ZMeas.real {z | E_z z} = w ∧
      ∫ z, (if E_z z then z.2 0 - zStar.2 0 else 0) ∂ZMeas =
        w * ((ℓ + u) / 2 - zStar.2 0) := by
  intro ℓ u ZMeas E_z
  have hw_pos : 0 < w := by rw [hw]; positivity
  rcases ambient_cell_geom hw hw_le zStar hz2 with ⟨hdiff, hz_lu, hlu_lt, hsub⟩
  have hE_meas : MeasurableSet {z : Fin 2 × (Fin 1 → ℝ) | E_z z} :=
    measurableSet_Ioc.preimage ((measurable_pi_apply 0).comp measurable_snd)
  exact ⟨hE_meas, hsub, ambient_cell_real_eq hw_pos hdiff hlu_lt hsub,
    ambient_cell_moment_eq hw_pos hdiff hz_lu hlu_lt hsub⟩

private lemma ambient_pointwise_lower_of_mem_Ioo {n L : ℕ}
    {w : ℝ} (hw : w = (201 / 2 : ℝ) * (2 : ℝ) ^ (-(L : ℤ))) (hw_le : w ≤ 1 / 4)
    (hnw : 4 ≤ (n : ℝ) * w) (zStar : Fin 2 × (Fin 1 → ℝ))
    (hz1 : zStar.1 = 0) (hz2 : zStar.2 0 ∈ Set.Ioo 0 (1 / 4)) :
    let ℓ := dyadicLeftEndpoint 0 (201 / 2) L (zStar.2 0 / (201 / 2))
    let u := dyadicRightEndpoint 0 (201 / 2) L (zStar.2 0 / (201 / 2))
    let Pθ := forestSplitMeasure L (fun _ : Fin 1 ↦ 1)
    let DMeas := trainingDataMeasure 2 n 1 sepClusterA sepClusterB
    (3 / 8 : ℝ) * ((ℓ + u) / 2 - zStar.2 0) ^ 2 ≤
      ∫ D : Fin n → Fin 2 × (Fin 1 → ℝ),
        (∑ i : Fin n,
          (∫ θ, rfSpanMergedWeight 2 n 1 L 0 (201 / 2) zStar D θ i ∂Pθ) *
            ((D i).2 0 - zStar.2 0)) ^ 2 ∂DMeas := by
  classical
  intro ℓ u Pθ DMeas
  let ZMeas := clusterPointMeasure 2 1 sepClusterA sepClusterB
  have : IsProbabilityMeasure ZMeas := isProbabilityMeasure_clusterPointMeasure 2 1 sepCluster_lt
  have : IsProbabilityMeasure DMeas := isProbabilityMeasure_trainingDataMeasure 2 n 1 sepCluster_lt
  have hprob : ∑ _j : Fin 1, ((1 : unitInterval) : ℝ) = 1 := by simp
  have : IsProbabilityMeasure Pθ := isProbabilityMeasure_forestSplitMeasure L _ hprob
  let E_z : (Fin 2 × (Fin 1 → ℝ)) → Prop := fun z ↦ z.2 0 ∈ Set.Ioc ℓ u
  rcases ambient_cell_measure_and_moment hw hw_le zStar hz1 hz2 with
    ⟨hE_meas, _, hZ_real, hint_Z⟩
  have hw_pos : 0 < w := by rw [hw]; positivity
  rcases ambient_cell_geom hw hw_le zStar hz2 with ⟨hdiff, hz_lu, _, _⟩
  have hW_eq : ∀ D i,
      (∫ θ, rfSpanMergedWeight 2 n 1 L 0 (201 / 2) zStar D θ i ∂Pθ) =
        rfIndicatorCellWeight E_z D i := fun D i ↦ by
    have hconst : (fun θ : Fin L → Fin 1 ↦ rfSpanMergedWeight 2 n 1 L 0 (201 / 2) zStar D θ i) =
        fun _ ↦ rfIndicatorCellWeight E_z D i := funext fun θ ↦ by
      have hsc : splitCount θ = fun _ : Fin 1 ↦ L := funext fun j ↦ by
        rw [Fin.eq_zero j, splitCount_def]; simp [Fin.eq_zero]
      rw [rfSpanMergedWeight_def, rfMergedWeight_def, rfCellCount_def, hsc,
        rfIndicatorCellWeight_eq_ite E_z D i]
      simp only [dyadicCell_def, Set.mem_univ_pi, Fin.forall_fin_one, Set.mem_Ioc, sub_zero,
        E_z, ℓ, u]
    rw [hconst, integral_const, probReal_univ, one_smul]
  let F : (Fin 2 × (Fin 1 → ℝ)) → ℝ := fun z ↦ if E_z z then z.2 0 - zStar.2 0 else 0
  let H : (Fin 2 × (Fin 1 → ℝ)) → ℝ := fun z ↦ if E_z z then 1 else 0
  let G : Fin n → (Fin n → Fin 2 × (Fin 1 → ℝ)) → ℝ := fun i D ↦
    (1 + ((Finset.univ.filter fun k : Fin n ↦ k ≠ i ∧ E_z (D k)).card : ℝ))⁻¹
  have hF_meas : Measurable F :=
    Measurable.ite hE_meas (((measurable_pi_apply 0).comp measurable_snd).sub_const _)
      measurable_const
  have hH_meas : Measurable H := Measurable.ite hE_meas measurable_const measurable_const
  have hF_int : Integrable F ZMeas := by
    refine Integrable.of_bound hF_meas.aestronglyMeasurable w (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_eq_abs]
    dsimp only [F]
    by_cases hz : E_z z
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hz h), abs_le]
      dsimp only [E_z, ℓ, u] at hz
      constructor <;> linarith [hz.1, hz.2, hz_lu.1, hz_lu.2, hdiff]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hz), abs_zero]; exact hw_pos.le
  have hH_int : Integrable H ZMeas :=
    Integrable.of_bound hH_meas.aestronglyMeasurable 1 (ae_of_all _ fun z ↦ by
      dsimp only [H]; split_ifs <;> norm_num)
  have hG_meas : ∀ i : Fin n, Measurable (G i) := fun i ↦ by
    have heq : G i = fun D ↦ (1 + ∑ k ∈ Finset.univ.erase i, if E_z (D k) then (1 : ℝ) else 0)⁻¹ :=
      funext fun D ↦ by
        dsimp only [G]
        congr 2
        rw [Finset.card_filter, Nat.cast_sum,
          ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
        simp only [ne_eq, not_true_eq_false, false_and, ite_false, Nat.cast_zero, zero_add]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hki : k ≠ i := Finset.ne_of_mem_erase hk
        by_cases hDk : E_z (D k) <;> simp [hki, hDk]
    rw [heq]
    refine (measurable_const.add (Finset.measurable_sum _ fun k _ ↦ ?_)).inv
    exact Measurable.ite (hE_meas.preimage (measurable_pi_apply k)) measurable_const
      measurable_const
  have hG_bd : ∀ i D, 0 ≤ G i D ∧ G i D ≤ 1 := fun i D ↦ by
    dsimp only [G]
    have hcard_nn :
        (0 : ℝ) ≤ ((Finset.univ.filter fun k : Fin n ↦ k ≠ i ∧ E_z (D k)).card : ℝ) :=
      Nat.cast_nonneg _
    refine ⟨by positivity, inv_le_one_of_one_le₀ (by linarith)⟩
  have hG_int : ∀ i : Fin n, Integrable (G i) DMeas := fun i ↦
    Integrable.of_bound (hG_meas i).aestronglyMeasurable 1 (ae_of_all _ fun D ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hG_bd i D).1]; exact (hG_bd i D).2)
  have hG_indep : ∀ i : Fin n, ∀ D D' : Fin n → Fin 2 × (Fin 1 → ℝ),
      (∀ k ≠ i, D k = D' k) → G i D = G i D' := fun i D D' hDD' ↦ by
    dsimp only [G]
    have hflt : (Finset.univ.filter fun k : Fin n ↦ k ≠ i ∧ E_z (D k)) =
        Finset.univ.filter fun k : Fin n ↦ k ≠ i ∧ E_z (D' k) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hki, hkE⟩; exact ⟨hki, by rwa [← hDD' k hki]⟩
      · rintro ⟨hki, hkE⟩; exact ⟨hki, by rwa [hDD' k hki]⟩
    rw [hflt]
  have hW_fac : ∀ i D, rfIndicatorCellWeight E_z D i = H (D i) * G i D := fun i D ↦ by
    rw [rfIndicatorCellWeight_eq_ite E_z D i]
    dsimp only [H, G]
    by_cases h : E_z (D i)
    · rw [ite_eq_left_iff.mpr (fun h' ↦ absurd h h'), ite_eq_left_iff.mpr (fun h' ↦ absurd h h'),
        one_mul]
      congr 1
      have hsub : insert i (Finset.univ.filter fun k : Fin n ↦ k ≠ i ∧ E_z (D k)) =
          Finset.univ.filter fun k : Fin n ↦ E_z (D k) := by
        ext k
        simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro (rfl | ⟨_, hk⟩) <;> assumption
        · intro hk; by_cases hki : k = i
          · exact Or.inl hki
          · exact Or.inr ⟨hki, hk⟩
      have hnot : i ∉ Finset.univ.filter fun k : Fin n ↦ k ≠ i ∧ E_z (D k) := by simp
      rw [← hsub, Finset.card_insert_of_notMem hnot, Nat.cast_add, Nat.cast_one, add_comm]
    · simp [h]
  have hW_meas : ∀ i : Fin n, Measurable fun D : Fin n → Fin 2 × (Fin 1 → ℝ) ↦
      rfIndicatorCellWeight E_z D i := fun i ↦ by
    have heq : (fun D : Fin n → Fin 2 × (Fin 1 → ℝ) ↦ rfIndicatorCellWeight E_z D i) =
        fun D ↦ H (D i) * G i D := funext fun D ↦ hW_fac i D
    rw [heq]
    exact (hH_meas.comp (measurable_pi_apply i)).mul (hG_meas i)
  let Y : (Fin n → Fin 2 × (Fin 1 → ℝ)) → ℝ := fun D ↦
    ∑ i : Fin n, (∫ θ, rfSpanMergedWeight 2 n 1 L 0 (201 / 2) zStar D θ i ∂Pθ) *
      ((D i).2 0 - zStar.2 0)
  have hY_meas : Measurable Y := by
    have heq : Y = fun D ↦ ∑ i : Fin n, rfIndicatorCellWeight E_z D i * ((D i).2 0 - zStar.2 0) :=
      funext fun D ↦ Finset.sum_congr rfl fun i _ ↦ by rw [hW_eq D i]
    rw [heq]
    exact Finset.measurable_sum Finset.univ fun i _ ↦
      (hW_meas i).mul (((measurable_pi_apply 0).comp (measurable_snd.comp
        (measurable_pi_apply i))).sub_const _)
  have hY_bd : ∀ᵐ D ∂DMeas, |Y D| ≤ 201 := by
    filter_upwards [trainingDataMeasure_ae_mem_Ioo (K := 2) (n := n) (p := 1) sepCluster_lt]
      with D hD
    have hle1 : ∑ i : Fin n, rfIndicatorCellWeight E_z D i ≤ 1 :=
      weight_sum_le_one_of_eq (fun k ↦ rfIndicatorCellWeight_eq_ite E_z D k)
    have hnn : ∀ i : Fin n, 0 ≤ rfIndicatorCellWeight E_z D i := fun i ↦
      weight_nonneg_of_eq (fun k ↦ rfIndicatorCellWeight_eq_ite E_z D k) i
    dsimp only [Y]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      ∑ i : Fin n, |(∫ θ, rfSpanMergedWeight 2 n 1 L 0 (201 / 2) zStar D θ i ∂Pθ) *
          ((D i).2 0 - zStar.2 0)|
          = ∑ i : Fin n, rfIndicatorCellWeight E_z D i * |(D i).2 0 - zStar.2 0| := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [hW_eq D i, abs_mul, abs_of_nonneg (hnn i)]
      _ ≤ ∑ i : Fin n, rfIndicatorCellWeight E_z D i * 201 := by
            refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (hnn i)
            have hDi := hD i 0
            have ha : 0 ≤ (D i).2 0 := by
              by_cases h0 : (D i).1 = 0
              · rw [h0] at hDi; norm_num [sepClusterA_def] at hDi; linarith
              · have h1 : (D i).1 = 1 :=
                  Fin.ext (by have := (D i).1.isLt; have := Fin.val_ne_of_ne h0; omega)
                rw [h1] at hDi; norm_num [sepClusterA_def] at hDi; linarith
            have hb : (D i).2 0 ≤ 201 / 2 := by
              by_cases h0 : (D i).1 = 0
              · rw [h0] at hDi; norm_num [sepClusterB_def] at hDi; linarith
              · have h1 : (D i).1 = 1 :=
                  Fin.ext (by have := (D i).1.isLt; have := Fin.val_ne_of_ne h0; omega)
                rw [h1] at hDi; norm_num [sepClusterB_def] at hDi; linarith
            rw [abs_le]
            constructor <;> linarith [hz2.1, hz2.2]
      _ = (∑ i : Fin n, rfIndicatorCellWeight E_z D i) * 201 := (Finset.sum_mul ..).symm
      _ ≤ 1 * 201 := mul_le_mul_of_nonneg_right hle1 (by norm_num)
      _ = 201 := one_mul _
  have hY_int : Integrable Y DMeas :=
    Integrable.of_bound hY_meas.aestronglyMeasurable 201
      (hY_bd.mono fun D hD ↦ by simpa only [Real.norm_eq_abs] using hD)
  have hY2_int : Integrable (fun D ↦ Y D ^ 2) DMeas :=
    Integrable.of_bound (hY_meas.pow_const 2).aestronglyMeasurable (201 ^ 2)
      (hY_bd.mono fun D hD ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hD 2)
  have hWF_fac : ∀ i D, rfIndicatorCellWeight E_z D i * ((D i).2 0 - zStar.2 0) =
      F (D i) * G i D := fun i D ↦ by
    rw [hW_fac i D]
    dsimp only [F, H]
    split_ifs <;> ring
  have hFG_int : ∀ i : Fin n, Integrable (fun D ↦ F (D i) * G i D) DMeas := fun i ↦
    Integrable.of_bound
      (((hF_meas.comp (measurable_pi_apply i)).mul (hG_meas i)).aestronglyMeasurable) w
      (ae_of_all _ fun D ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hG_bd i D).1]
        have hFbd : |F (D i)| ≤ w := by
          dsimp only [F]
          by_cases hz : E_z (D i)
          · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hz h), abs_le]
            dsimp only [E_z, ℓ, u] at hz
            constructor <;> linarith [hz.1, hz.2, hz_lu.1, hz_lu.2, hdiff]
          · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hz), abs_zero]; exact hw_pos.le
        exact (mul_le_mul hFbd (hG_bd i D).2 (hG_bd i D).1 hw_pos.le).trans_eq (mul_one w))
  have hHG_int : ∀ i : Fin n, Integrable (fun D ↦ H (D i) * G i D) DMeas := fun i ↦
    Integrable.of_bound
      (((hH_meas.comp (measurable_pi_apply i)).mul (hG_meas i)).aestronglyMeasurable) 1
      (ae_of_all _ fun D ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hG_bd i D).1]
        have hHbd : |H (D i)| ≤ 1 := by dsimp only [H]; split_ifs <;> norm_num
        exact (mul_le_mul hHbd (hG_bd i D).2 (hG_bd i D).1 zero_le_one).trans_eq (mul_one 1))
  have hsum_G : w * (∑ i : Fin n, ∫ D, G i D ∂DMeas) = 1 - (1 - w) ^ n := by
    have hsplit : ∀ i : Fin n,
        ∫ D, rfIndicatorCellWeight E_z D i ∂DMeas = w * ∫ D, G i D ∂DMeas := fun i ↦ by
      simp_rw [hW_fac i]
      have hDMeas : DMeas = Measure.pi fun _ : Fin n ↦ ZMeas :=
        trainingDataMeasure_def 2 n 1 sepClusterA sepClusterB
      have hGi : Integrable (G i) (Measure.pi fun _ : Fin n ↦ ZMeas) := by
        simpa only [← hDMeas] using hG_int i
      rw [hDMeas]
      have h1 := integral_pi_splitOne ZMeas i H (G i) (hG_indep i) hH_int hGi
      have hH_eq : ∫ z, H z ∂ZMeas = w := by
        have : H = {z | E_z z}.indicator (1 : (Fin 2 × (Fin 1 → ℝ)) → ℝ) := by
          ext z; simp [H, Set.indicator]
        rw [this, integral_indicator_one hE_meas, hZ_real]
      exact h1.trans (by rw [hH_eq])
    rw [Finset.mul_sum]
    simp_rw [← hsplit]
    rw [← integral_finsetSum _ (fun i _ ↦ by simpa only [hW_fac i] using hHG_int i)]
    have hsum_eq : (fun D : Fin n → Fin 2 × (Fin 1 → ℝ) ↦
          ∑ i : Fin n, rfIndicatorCellWeight E_z D i) =
        fun D ↦ 1 - (Set.univ.pi fun _ : Fin n ↦ {z | ¬ E_z z}).indicator
          (1 : (Fin n → Fin 2 × (Fin 1 → ℝ)) → ℝ) D := by
      ext D
      have h1 := one_sub_weight_sum_of_eq (fun k ↦ rfIndicatorCellWeight_eq_ite E_z D k)
      by_cases hex : ∀ i : Fin n, ¬ E_z (D i)
      · have hmem : D ∈ Set.univ.pi fun _ : Fin n ↦ {z | ¬ E_z z} := by
          rw [Set.mem_univ_pi]; exact hex
        rw [Set.indicator_of_mem hmem, Pi.one_apply, sub_self]
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hex h)] at h1
        linarith
      · have hnot : D ∉ Set.univ.pi fun _ : Fin n ↦ {z | ¬ E_z z} := by
          rw [Set.mem_univ_pi]; exact hex
        rw [Set.indicator_of_notMem hnot, sub_zero]
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hex)] at h1
        linarith
    have hG_meas' : MeasurableSet (Set.univ.pi fun _ : Fin n ↦ {z | ¬ E_z z}) :=
      MeasurableSet.univ_pi fun _ ↦ hE_meas.compl
    have h1_int : Integrable (fun _ : Fin n → Fin 2 × (Fin 1 → ℝ) ↦ (1 : ℝ)) DMeas :=
      integrable_const (1 : ℝ)
    have hind_int : Integrable (fun D : Fin n → Fin 2 × (Fin 1 → ℝ) ↦
        (Set.univ.pi fun _ : Fin n ↦ {z | ¬ E_z z}).indicator
          (1 : (Fin n → Fin 2 × (Fin 1 → ℝ)) → ℝ) D) DMeas :=
      (integrable_const (1 : ℝ)).indicator hG_meas'
    rw [hsum_eq, integral_sub h1_int hind_int, integral_const, probReal_univ, smul_eq_mul,
      mul_one,
      show (fun D ↦ (Set.univ.pi fun _ : Fin n ↦ {z | ¬ E_z z}).indicator
          (1 : (Fin n → Fin 2 × (Fin 1 → ℝ)) → ℝ) D) =
        (Set.univ.pi fun _ : Fin n ↦ {z | ¬ E_z z}).indicator 1 from rfl,
      integral_indicator_one hG_meas']
    congr 1
    dsimp only [DMeas]
    rw [trainingDataMeasure_def, Measure.real, Measure.pi_pi, ENNReal.toReal_prod,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 1
    rw [show {z | ¬ E_z z} = {z | E_z z}ᶜ from rfl, ← measureReal_def,
      measureReal_compl hE_meas, probReal_univ, hZ_real]
  have hEY : ∫ D, Y D ∂DMeas = (1 - (1 - w) ^ n) * ((ℓ + u) / 2 - zStar.2 0) := by
    have hY_eq : Y = fun D ↦ ∑ i : Fin n, F (D i) * G i D :=
      funext fun D ↦ Finset.sum_congr rfl fun i _ ↦ by rw [hW_eq D i, hWF_fac i D]
    rw [hY_eq, integral_finsetSum _ (fun i _ ↦ hFG_int i)]
    have hsplit : ∀ i : Fin n,
        ∫ D, F (D i) * G i D ∂DMeas =
          (w * ((ℓ + u) / 2 - zStar.2 0)) * ∫ D, G i D ∂DMeas := fun i ↦ by
      have hDMeas : DMeas = Measure.pi fun _ : Fin n ↦ ZMeas :=
        trainingDataMeasure_def 2 n 1 sepClusterA sepClusterB
      have hGi : Integrable (G i) (Measure.pi fun _ : Fin n ↦ ZMeas) := by
        simpa only [← hDMeas] using hG_int i
      rw [hDMeas]
      have h1 := integral_pi_splitOne ZMeas i F (G i) (hG_indep i) hF_int hGi
      exact h1.trans (by rw [hint_Z])
    simp_rw [hsplit, ← Finset.mul_sum]
    calc
      w * ((ℓ + u) / 2 - zStar.2 0) * ∑ i : Fin n, ∫ D, G i D ∂DMeas
          = (w * ∑ i : Fin n, ∫ D, G i D ∂DMeas) * ((ℓ + u) / 2 - zStar.2 0) := by ring
      _ = (1 - (1 - w) ^ n) * ((ℓ + u) / 2 - zStar.2 0) := by rw [hsum_G]
  have h1m_pow : (1 - w) ^ n ≤ 1 / 4 := by
    have h1w_nn : 0 ≤ 1 - w := by linarith
    have hexp1 : 1 - w ≤ Real.exp (-w) := by linarith [Real.add_one_le_exp (-w)]
    have hexp_n : (1 - w) ^ n ≤ Real.exp (-(n : ℝ) * w) := by
      have hpow := pow_le_pow_left₀ h1w_nn hexp1 n
      rwa [← Real.exp_nat_mul, show (n : ℝ) * (-w) = -(n : ℝ) * w by ring] at hpow
    have hexp4 : Real.exp (-(n : ℝ) * w) ≤ Real.exp (-4) := Real.exp_le_exp.mpr (by linarith)
    have hexp_ge2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hexp4_ge : (16 : ℝ) ≤ Real.exp 4 := by
      calc
        (16 : ℝ) = (2 : ℝ) ^ 4 := by norm_num
        _ ≤ (Real.exp 1) ^ 4 := pow_le_pow_left₀ zero_le_two hexp_ge2 4
        _ = Real.exp ((4 : ℕ) * (1 : ℝ)) := (Real.exp_nat_mul 1 4).symm
        _ = Real.exp 4 := by norm_num
    have hexp_neg4 : Real.exp (-4) ≤ 1 / 16 := by
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (by norm_num) hexp4_ge
    linarith [hexp_n, hexp4, hexp_neg4]
  have hcoeff_ge : (3 / 8 : ℝ) ≤ (1 - (1 - w) ^ n) ^ 2 := by
    have h1 : 3 / 4 ≤ 1 - (1 - w) ^ n := by linarith
    nlinarith
  have hjensen := jensen_sq_le_integral_sq hY_int hY2_int
  rw [hEY, mul_pow] at hjensen
  calc
    (3 / 8 : ℝ) * ((ℓ + u) / 2 - zStar.2 0) ^ 2
        ≤ (1 - (1 - w) ^ n) ^ 2 * ((ℓ + u) / 2 - zStar.2 0) ^ 2 :=
          mul_le_mul_of_nonneg_right hcoeff_ge (sq_nonneg _)
    _ ≤ ∫ D, Y D ^ 2 ∂DMeas := hjensen

private lemma ambient_merged_lower_of_large {n L : ℕ}
    {w : ℝ} (hw : w = (201 / 2 : ℝ) * (2 : ℝ) ^ (-(L : ℤ))) (hw_le : w ≤ 1 / 8)
    (hnw : 4 ≤ (n : ℝ) * w) :
    let prob : Fin 1 → unitInterval := fun _ ↦ 1
    let S : Finset (Fin 1) := Finset.univ
    w ^ 2 / 256 ≤
      rfNonemptySquaredBias 2 n 1 L sepClusterA sepClusterB prob S
        (rfSpanMergedWeight 2 n 1 L 0 (201 / 2)) ∧
      rfNonemptySquaredBias 2 n 1 L sepClusterA sepClusterB prob S
        (rfSpanMergedWeight 2 n 1 L 0 (201 / 2)) ≤
      rfSquaredBias 2 n 1 L sepClusterA sepClusterB prob S
        (rfSpanMergedWeight 2 n 1 L 0 (201 / 2)) := by
  classical
  intro prob S
  have hprob : ∑ j : Fin 1, (prob j : ℝ) = 1 := by simp [prob]
  let ZMeas := clusterPointMeasure 2 1 sepClusterA sepClusterB
  let DMeas := trainingDataMeasure 2 n 1 sepClusterA sepClusterB
  let Pθ := forestSplitMeasure L prob
  have : IsProbabilityMeasure ZMeas := isProbabilityMeasure_clusterPointMeasure 2 1 sepCluster_lt
  have : IsProbabilityMeasure DMeas := isProbabilityMeasure_trainingDataMeasure 2 n 1 sepCluster_lt
  have : IsProbabilityMeasure Pθ := isProbabilityMeasure_forestSplitMeasure L prob hprob
  let W := rfSpanMergedWeight 2 n 1 L 0 (201 / 2)
  have hW_meas : ∀ θ i, Measurable fun q : (Fin 2 × (Fin 1 → ℝ)) × (Fin n → Fin 2 × (Fin 1 → ℝ)) ↦
      W q.1 q.2 θ i := fun θ i ↦ measurable_rfSpanMergedWeight 0 (201 / 2) θ i
  have hW_sum : ∀ zStar D θ, (∀ i, 0 ≤ W zStar D θ i) ∧ ∑ i : Fin n, W zStar D θ i ≤ 1 :=
    fun zStar D θ ↦ by
      dsimp only [W]
      refine ⟨fun i ↦ by rw [rfSpanMergedWeight_def]; exact (bdd_rfMergedWeight _ _ i).1, ?_⟩
      simp_rw [rfSpanMergedWeight_def, rfMergedWeight_def, rfCellCount_def]
      exact weight_sum_le_one_of_eq (fun _ ↦ rfl)
  have hint := p1_integrable_of_ae_bound sepCluster_lt prob hprob W hW_meas hW_sum
  have hle_full : rfNonemptySquaredBias 2 n 1 L sepClusterA sepClusterB prob S W ≤
      rfSquaredBias 2 n 1 L sepClusterA sepClusterB prob S W := by
    rw [rfNonemptySquaredBias_p1_eq, rfSquaredBias_p1_eq]
    refine integral_mono_ae hint.2.1 hint.2.2 ?_
    filter_upwards [clusterPointMeasure_ae_mem_Ioo (K := 2) (p := 1) sepCluster_lt]
      with zStar hzStar
    refine integral_mono (hint.1 zStar hzStar).1 (hint.1 zStar hzStar).2 fun D ↦ ?_
    let θ₀ : Fin L → Fin 1 := fun _ ↦ 0
    have havg : ∀ i, ∫ θ, W zStar D θ i ∂forestSplitMeasure L prob = W zStar D θ₀ i := fun i ↦ by
      have hfn : (fun θ : Fin L → Fin 1 ↦ W zStar D θ i) = fun _ ↦ W zStar D θ₀ i :=
        funext fun θ ↦ by rw [Subsingleton.elim θ θ₀]
      rw [hfn, integral_const, probReal_univ, one_smul]
    simp_rw [havg]
    dsimp only [W]
    simp_rw [rfSpanMergedWeight_def, rfMergedWeight_def, rfCellCount_def]
    by_cases hnon : ∃ i : Fin n,
        (D i).2 ∈ dyadicCell (fun _ ↦ 0) (fun _ ↦ 201 / 2) (splitCount θ₀) zStar.2
    · rcases hnon with ⟨i₀, hi₀⟩
      have h1 : 1 - ∑ i : Fin n,
          (if (D i).2 ∈ dyadicCell (fun _ ↦ 0) (fun _ ↦ 201 / 2) (splitCount θ₀) zStar.2
           then ((Finset.univ.filter fun k : Fin n ↦ (D k).2 ∈
             dyadicCell (fun _ ↦ 0) (fun _ ↦ 201 / 2) (splitCount θ₀) zStar.2).card : ℝ)⁻¹
           else 0) = 0 := by
        rw [one_sub_weight_sum_of_eq (fun _ ↦ rfl)]
        exact ite_eq_right_iff.mpr fun hall ↦ absurd hi₀ (hall i₀)
      rw [h1, zero_mul, sub_zero]
    · push Not at hnon
      have h0 : ∀ i : Fin n,
          (if (D i).2 ∈ dyadicCell (fun _ ↦ 0) (fun _ ↦ 201 / 2) (splitCount θ₀) zStar.2
           then ((Finset.univ.filter fun k : Fin n ↦ (D k).2 ∈
             dyadicCell (fun _ ↦ 0) (fun _ ↦ 201 / 2) (splitCount θ₀) zStar.2).card : ℝ)⁻¹
           else 0) = 0 := fun i ↦ ite_eq_right_iff.mpr fun hi ↦ absurd hi (hnon i)
      simp_rw [h0]
      norm_num
      exact sq_nonneg _
  refine ⟨?_, hle_full⟩
  rw [rfNonemptySquaredBias_p1_eq]
  have hw_pos : 0 < w := by rw [hw]; positivity
  have hw_le4 : w ≤ 1 / 4 := hw_le.trans (by norm_num)
  let M : ℕ := Nat.floor ((1 / 4 : ℝ) / w)
  have hM_ge : 1 / 8 ≤ (M : ℝ) * w := by
    have hlt : (1 / 4 : ℝ) / w < (M : ℝ) + 1 := Nat.lt_floor_add_one _
    have hmul : (1 / 4 : ℝ) < ((M : ℝ) + 1) * w := (div_lt_iff₀ hw_pos).mp hlt
    linarith
  let U_m : ℕ → Set (Fin 2 × (Fin 1 → ℝ)) := fun m ↦
    {z | z.1 = 0 ∧ z.2 0 ∈ Set.Ioo ((m : ℝ) * w) (((m : ℝ) + 1) * w)}
  have hU_meas : ∀ m : ℕ, MeasurableSet (U_m m) := fun m ↦
    ((measurableSet_singleton (0 : Fin 2)).preimage measurable_fst).inter
      (measurableSet_Ioo.preimage ((measurable_pi_apply 0).comp measurable_snd))
  have hU_disj : Pairwise fun m₁ m₂ : ℕ ↦ Disjoint (U_m m₁) (U_m m₂) := by
    intro m₁ m₂ hne
    rw [Set.disjoint_left]
    intro z hz1 hz2
    dsimp only [U_m] at hz1 hz2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hm : (m₁ : ℝ) + 1 ≤ (m₂ : ℝ) := by exact_mod_cast hlt
      nlinarith [hz1.2.2, hz2.2.1]
    · have hm : (m₂ : ℝ) + 1 ≤ (m₁ : ℝ) := by exact_mod_cast hgt
      nlinarith [hz1.2.1, hz2.2.2]
  let F_ne : (Fin 2 × (Fin 1 → ℝ)) → (Fin n → Fin 2 × (Fin 1 → ℝ)) → ℝ := fun zStar D ↦
    (∑ i : Fin n, (∫ θ, W zStar D θ i ∂Pθ) * ((D i).2 0 - zStar.2 0)) ^ 2
  let g_out : (Fin 2 × (Fin 1 → ℝ)) → ℝ := fun zStar ↦ ∫ D, F_ne zStar D ∂DMeas
  have hg_nn : ∀ zStar, 0 ≤ g_out zStar := fun zStar ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hm_bd : ∀ m ∈ Finset.range M, ((m : ℝ) + 1) * w ≤ 1 / 4 := fun m hm ↦ by
    have hm_lt : m < M := Finset.mem_range.mp hm
    have hm1 : (m : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast hm_lt
    have hM_le : (M : ℝ) ≤ (1 / 4 : ℝ) / w := Nat.floor_le (div_nonneg (by norm_num) hw_pos.le)
    have hMw : (M : ℝ) * w ≤ 1 / 4 := (le_div_iff₀ hw_pos).mp hM_le
    nlinarith
  have hm_term : ∀ m ∈ Finset.range M,
      (3 / 8 : ℝ) * (w ^ 3 / 12) ≤ ∫ zStar in U_m m, g_out zStar ∂ZMeas := fun m hm ↦ by
    have hm' : ((m : ℝ) + 1) * w ≤ 1 / 4 := hm_bd m hm
    let term : (Fin 2 × (Fin 1 → ℝ)) → ℝ := fun zStar ↦
      (3 / 8 : ℝ) * (((m : ℝ) + 1 / 2) * w - zStar.2 0) ^ 2
    have hpt : ∀ zStar ∈ U_m m, term zStar ≤ g_out zStar := fun zStar hz ↦ by
      have hz2 : zStar.2 0 ∈ Set.Ioo (0 : ℝ) (1 / 4) := by
        have hm0 : (0 : ℝ) ≤ (m : ℝ) * w := by positivity
        exact ⟨hm0.trans_lt hz.2.1, hz.2.2.trans_le hm'⟩
      have hcell := ambient_cell_interval_eq_of_mem_Ioo hw hm' hz.2
      have hlow := ambient_pointwise_lower_of_mem_Ioo hw hw_le4 hnw zStar hz.1 hz2
      have hmid : (dyadicLeftEndpoint 0 (201 / 2) L (zStar.2 0 / (201 / 2)) +
          dyadicRightEndpoint 0 (201 / 2) L (zStar.2 0 / (201 / 2))) / 2 =
          ((m : ℝ) + 1 / 2) * w := by
        rw [hcell.1, hcell.2]; ring
      dsimp only [term, g_out, F_ne]
      rw [← hmid]
      exact hlow
    have hterm_cont : Continuous term :=
      continuous_const.mul ((continuous_const.sub ((continuous_apply 0).comp
        continuous_snd)).pow 2)
    have hterm_int : Integrable term ZMeas := by
      let M_t : ℝ := (3 / 8 : ℝ) * (|((m : ℝ) + 1 / 2) * w| + 201 / 2) ^ 2
      refine Integrable.of_bound hterm_cont.measurable.aestronglyMeasurable M_t ?_
      filter_upwards [clusterPointMeasure_ae_mem_Ioo (K := 2) (p := 1) sepCluster_lt]
        with zStar hzStar
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))]
      have hz_bd : |zStar.2 0| ≤ 201 / 2 := by
        have h0 := hzStar 0
        by_cases h0t : zStar.1 = 0
        · rw [h0t] at h0; norm_num [sepClusterA_def, sepClusterB_def] at h0
          rw [abs_le]; constructor <;> linarith [h0.1, h0.2]
        · have h1t : zStar.1 = 1 :=
            Fin.ext (by have := zStar.1.isLt; have := Fin.val_ne_of_ne h0t; omega)
          rw [h1t] at h0; norm_num [sepClusterA_def, sepClusterB_def] at h0
          rw [abs_le]; constructor <;> linarith [h0.1, h0.2]
      have hdiff_bd : |((m : ℝ) + 1 / 2) * w - zStar.2 0| ≤ |((m : ℝ) + 1 / 2) * w| + 201 / 2 :=
        (abs_sub _ _).trans (by linarith [hz_bd])
      have hsq : (((m : ℝ) + 1 / 2) * w - zStar.2 0) ^ 2 ≤
          (|((m : ℝ) + 1 / 2) * w| + 201 / 2) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hdiff_bd 2
      exact mul_le_mul_of_nonneg_left hsq (by norm_num)
    have hmono : ∫ zStar in U_m m, term zStar ∂ZMeas ≤ ∫ zStar in U_m m, g_out zStar ∂ZMeas := by
      refine setIntegral_mono_on (hterm_int.integrableOn) (hint.2.1.integrableOn) (hU_meas m)
        hpt
    have hterm_val : ∫ zStar in U_m m, term zStar ∂ZMeas = (3 / 8 : ℝ) * (w ^ 3 / 12) := by
      rw [← integral_indicator (hU_meas m)]
      let f0 : ℝ → ℝ := fun y ↦
        (Set.Ioo ((m : ℝ) * w) (((m : ℝ) + 1) * w)).indicator
          (fun y ↦ (3 / 8 : ℝ) * (((m : ℝ) + 1 / 2) * w - y) ^ 2) y
      have hf0_meas : Measurable f0 :=
        ((measurable_const.sub measurable_id).pow_const 2 |>.const_mul _).indicator
          measurableSet_Ioo
      have hpi_int0 : Integrable (fun x : Fin 1 → ℝ ↦ f0 (x 0))
          (Measure.pi fun _ : Fin 1 ↦
            TauCeti.Probability.uniformMeasure (sepClusterA 0) (sepClusterB 0)) := by
        have : IsProbabilityMeasure
            (TauCeti.Probability.uniformMeasure (sepClusterA 0) (sepClusterB 0)) :=
          TauCeti.Probability.isProbabilityMeasure_uniformMeasure (sepCluster_lt 0)
        refine Integrable.of_bound (hf0_meas.comp (measurable_pi_apply 0)).aestronglyMeasurable
          ((3 / 8 : ℝ) * (w / 2) ^ 2) (ae_of_all _ fun x ↦ ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (Set.indicator_nonneg
          (fun _ _ ↦ mul_nonneg (by norm_num) (sq_nonneg _)) _)]
        dsimp only [f0]
        by_cases hx : x 0 ∈ Set.Ioo ((m : ℝ) * w) (((m : ℝ) + 1) * w)
        · rw [Set.indicator_of_mem hx]
          have hsub : |((m : ℝ) + 1 / 2) * w - x 0| ≤ w / 2 := by
            rw [abs_le]; constructor <;> linarith [hx.1, hx.2]
          have hsq : (((m : ℝ) + 1 / 2) * w - x 0) ^ 2 ≤ (w / 2) ^ 2 := by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hsub 2
          exact mul_le_mul_of_nonneg_left hsq (by norm_num)
        · rw [Set.indicator_of_notMem hx]; positivity
      have hind_eq : (fun zStar : Fin 2 × (Fin 1 → ℝ) ↦ (U_m m).indicator term zStar) =
          fun zStar ↦ if zStar.1 = 0 then f0 (zStar.2 0) else 0 := by
        ext zStar
        by_cases hz : zStar ∈ U_m m
        · have hz' : zStar.1 = 0 ∧ zStar.2 0 ∈ Set.Ioo ((m : ℝ) * w) (((m : ℝ) + 1) * w) := hz
          rw [Set.indicator_of_mem hz, ite_eq_left_iff.mpr (fun h ↦ absurd hz'.1 h)]
          dsimp only [f0, term]
          rw [Set.indicator_of_mem hz'.2]
        · rw [Set.indicator_of_notMem hz]
          by_cases hz0 : zStar.1 = 0
          · have hnot : zStar.2 0 ∉ Set.Ioo ((m : ℝ) * w) (((m : ℝ) + 1) * w) :=
              fun hx ↦ hz ⟨hz0, hx⟩
            rw [ite_eq_left_iff.mpr (fun h ↦ absurd hz0 h)]
            dsimp only [f0]
            rw [Set.indicator_of_notMem hnot]
          · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hz0)]
      have hpi_int_all : ∀ t : Fin 2,
          Integrable (fun x : Fin 1 → ℝ ↦ if t = 0 then f0 (x 0) else 0)
            (Measure.pi fun _ : Fin 1 ↦
              TauCeti.Probability.uniformMeasure (sepClusterA t) (sepClusterB t)) := fun t ↦ by
        fin_cases t
        · simpa using hpi_int0
        · exact (integrable_zero _ _ _).congr (ae_of_all _ fun _ ↦ by simp)
      have h0_fn : (fun x : Fin 1 → ℝ ↦ if ((0 : Fin 2), x).1 = 0 then f0 (((0 : Fin 2), x).2 0)
          else 0) = fun x ↦ f0 (x 0) :=
        funext fun x ↦ by dsimp only; exact ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)
      have h1_fn : (fun x : Fin 1 → ℝ ↦ if ((1 : Fin 2), x).1 = 0 then f0 (((1 : Fin 2), x).2 0)
          else 0) = fun _ ↦ 0 :=
        funext fun x ↦ by dsimp only; exact ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide))
      rw [hind_eq, integral_clusterPointMeasure sepCluster_lt _ hpi_int_all, Fin.sum_univ_two,
        h0_fn, h1_fn, integral_zero, add_zero]
      have : IsProbabilityMeasure
          (TauCeti.Probability.uniformMeasure (sepClusterA 0) (sepClusterB 0)) :=
        TauCeti.Probability.isProbabilityMeasure_uniformMeasure (sepCluster_lt 0)
      rw [integral_pi_fin_one_eq f0]
      have ha0 : sepClusterA 0 = 0 := by simp [sepClusterA_def]
      have hb0 : sepClusterB 0 = 1 / 2 := by norm_num [sepClusterB_def]
      have hIoo_sub : Set.Ioo ((m : ℝ) * w) (((m : ℝ) + 1) * w) ⊆ Set.Ioc 0 (1 / 2) := fun y hy ↦
        ⟨by nlinarith [hy.1], by linarith [hy.2, hm']⟩
      have hm_le : (m : ℝ) * w ≤ ((m : ℝ) + 1) * w := by nlinarith
      rw [ha0, hb0, TauCeti.Probability.uniformMeasure_eq_smul, integral_smul_measure]
      dsimp only [f0]
      rw [setIntegral_indicator measurableSet_Ioo, Set.inter_eq_right.mpr hIoo_sub,
        setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hm_le,
        intervalIntegral.integral_const_mul]
      have hint_sq : ∫ y in ((m : ℝ) * w)..(((m : ℝ) + 1) * w),
          (((m : ℝ) + 1 / 2) * w - y) ^ 2 = w ^ 3 / 12 := by
        have h_eq : (((m : ℝ) * w + ((m : ℝ) + 1) * w) / 2) = ((m : ℝ) + 1 / 2) * w := by ring
        rw [← h_eq, integral_sq_centered_interval]
        ring
      have hinv2 : (ENNReal.ofReal ((1 / 2 : ℝ) - 0))⁻¹.toReal = 2 := by
        rw [ENNReal.toReal_inv, show (1 / 2 : ℝ) - 0 = 1 / 2 by norm_num,
          ENNReal.toReal_ofReal (by norm_num)]
        norm_num
      rw [hint_sq, smul_eq_mul, hinv2]
      ring
    exact hterm_val.symm.trans_le hmono
  have hsum_le_g : ∀ zStar, ∑ m ∈ Finset.range M, (U_m m).indicator g_out zStar ≤ g_out zStar := by
    intro zStar
    by_cases hex : ∃ m ∈ Finset.range M, zStar ∈ U_m m
    · rcases hex with ⟨m₀, hm₀, hz₀⟩
      rw [Finset.sum_eq_single m₀]
      · rw [Set.indicator_of_mem hz₀]
      · intro m _ hm_ne
        have hnot : zStar ∉ U_m m := fun hzm ↦ (Set.disjoint_left.mp (hU_disj hm_ne)) hzm hz₀
        rw [Set.indicator_of_notMem hnot]
      · intro hnot; exact absurd hm₀ hnot
    · push Not at hex
      rw [Finset.sum_eq_zero fun m hm ↦ Set.indicator_of_notMem (hex m hm) g_out]
      exact hg_nn zStar
  have hsum_int : Integrable (fun zStar ↦ ∑ m ∈ Finset.range M, (U_m m).indicator g_out zStar)
      ZMeas := integrable_finsetSum _ fun m _ ↦ hint.2.1.indicator (hU_meas m)
  have hsum_low : ∑ m ∈ Finset.range M, (3 / 8 : ℝ) * (w ^ 3 / 12) ≤
      ∫ zStar, g_out zStar ∂ZMeas := by
    calc
      ∑ m ∈ Finset.range M, (3 / 8 : ℝ) * (w ^ 3 / 12)
          ≤ ∑ m ∈ Finset.range M, ∫ zStar in U_m m, g_out zStar ∂ZMeas :=
            Finset.sum_le_sum fun m hm ↦ hm_term m hm
      _ = ∑ m ∈ Finset.range M, ∫ zStar, (U_m m).indicator g_out zStar ∂ZMeas := by
            refine Finset.sum_congr rfl fun m _ ↦ (integral_indicator (hU_meas m)).symm
      _ = ∫ zStar, (∑ m ∈ Finset.range M, (U_m m).indicator g_out zStar) ∂ZMeas :=
            (integral_finsetSum _ fun m _ ↦ hint.2.1.indicator (hU_meas m)).symm
      _ ≤ ∫ zStar, g_out zStar ∂ZMeas := integral_mono hsum_int hint.2.1 hsum_le_g
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum_low
  have hfinal_alg : w ^ 2 / 256 ≤ (M : ℝ) * ((3 / 8 : ℝ) * (w ^ 3 / 12)) := by
    calc
      w ^ 2 / 256 = (1 / 8 : ℝ) * ((3 / 8 : ℝ) * (w ^ 2 / 12)) := by ring
      _ ≤ ((M : ℝ) * w) * ((3 / 8 : ℝ) * (w ^ 2 / 12)) :=
            mul_le_mul_of_nonneg_right hM_ge (by positivity)
      _ = (M : ℝ) * ((3 / 8 : ℝ) * (w ^ 3 / 12)) := by ring
  exact hfinal_alg.trans hsum_low

/-- **Theorem 5 Ambient Merged Counterexample**: for `K = 2` separated `1/2`-width clusters
`[0, 1/2]` and `[100, 100.5]` (`r = 1`, `ω = 1/2`, `p = 1`) and `k_n = 2 + n^(1/2)`, all
Theorem 5 hypotheses hold (`1 < k_n n`, `k_n * log k_n / n → 0`, `p_{nj} log k_n → ∞`), while the
ambient Merged forest `rfSpanMergedWeight` over `[0, 100.5]` produces leaf width
`100.5 * 2^(-L) > (201/4) / k_n` and forces both `rfNonemptySquaredBias` and `rfSquaredBias` to
strictly exceed the Theorem 5 rate `4^(r - 1) * ω^2 * S * k_n ^ logb 2 (1 - 3 * p_n / 4) *
(1 + ε n)` eventually. -/
theorem theorem5_ambient_merged_counterexample :
    let k_n : ℕ → ℝ := fun n ↦ 2 + (n : ℝ) ^ (1 / 2 : ℝ)
    let prob : Fin 1 → unitInterval := fun _ ↦ 1
    let S : Finset (Fin 1) := Finset.univ
    let p_n : ℕ → ℝ := fun _ ↦ 1
    (∀ n, 1 < k_n n) ∧
    Tendsto (fun n : ℕ ↦ k_n n * Real.log (k_n n) / (n : ℝ)) atTop (nhds 0) ∧
    Tendsto (fun n : ℕ ↦ (prob 0 : ℝ) * Real.log (k_n n)) atTop atTop ∧
    (∀ n, (201 / 4 : ℝ) * (k_n n)⁻¹ < (201 / 2 : ℝ) * (2 : ℝ) ^ (-(treeDepth (k_n n) : ℤ))) ∧
    (∀ᶠ n in atTop,
      ((201 / 2 : ℝ) * (2 : ℝ) ^ (-(treeDepth (k_n n) : ℤ))) ^ 2 / 256 ≤
        rfNonemptySquaredBias 2 n 1 (treeDepth (k_n n)) sepClusterA sepClusterB prob S
          (rfSpanMergedWeight 2 n 1 (treeDepth (k_n n)) 0 (201 / 2)) ∧
      rfNonemptySquaredBias 2 n 1 (treeDepth (k_n n)) sepClusterA sepClusterB prob S
          (rfSpanMergedWeight 2 n 1 (treeDepth (k_n n)) 0 (201 / 2)) ≤
        rfSquaredBias 2 n 1 (treeDepth (k_n n)) sepClusterA sepClusterB prob S
          (rfSpanMergedWeight 2 n 1 (treeDepth (k_n n)) 0 (201 / 2))) ∧
    (∀ ε : ℕ → ℝ, Tendsto ε atTop (nhds 0) →
      ∀ᶠ n in atTop,
        (4 : ℝ) ^ ((1 : ℤ) - 1) * (1 / 2 : ℝ) ^ 2 * (S.card : ℝ) *
            k_n n ^ Real.logb 2 (1 - 3 * p_n n / 4) * (1 + ε n) <
          rfNonemptySquaredBias 2 n 1 (treeDepth (k_n n)) sepClusterA sepClusterB prob S
            (rfSpanMergedWeight 2 n 1 (treeDepth (k_n n)) 0 (201 / 2)) ∧
        (4 : ℝ) ^ ((1 : ℤ) - 1) * (1 / 2 : ℝ) ^ 2 * (S.card : ℝ) *
            k_n n ^ Real.logb 2 (1 - 3 * p_n n / 4) * (1 + ε n) <
          rfSquaredBias 2 n 1 (treeDepth (k_n n)) sepClusterA sepClusterB prob S
            (rfSpanMergedWeight 2 n 1 (treeDepth (k_n n)) 0 (201 / 2))) := by
  intro k_n prob S p_n
  have hk : ∀ n, 1 < k_n n := fun n ↦ by
    have hnn : (0 : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg n) _
    dsimp only [k_n]; linarith
  have hk_top : Tendsto k_n atTop atTop := by
    have h12 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 / 2 : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
    exact tendsto_atTop_mono (fun n ↦ by dsimp only [k_n]; linarith) h12
  have hlogk : Tendsto (fun n : ℕ ↦ (prob 0 : ℝ) * Real.log (k_n n)) atTop atTop :=
    (Real.tendsto_log_atTop.comp hk_top).congr fun n ↦ by simp [prob]
  have hlim : Tendsto (fun n : ℕ ↦ k_n n * Real.log (k_n n) / (n : ℝ)) atTop (nhds 0) := by
    have hupp : Tendsto (fun n : ℕ ↦ 16 * (2 : ℝ) ^ (5 / 4 : ℝ) * (n : ℝ) ^ (-(3 / 8 : ℝ)))
        atTop (nhds 0) := by
      have hr : Tendsto (fun x : ℝ ↦ x ^ (-(3 / 8 : ℝ))) atTop (nhds 0) :=
        tendsto_rpow_neg_atTop (by norm_num)
      simpa using (hr.comp tendsto_natCast_atTop_atTop).const_mul (16 * (2 : ℝ) ^ (5 / 4 : ℝ))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupp
      (Eventually.of_forall fun n ↦ div_nonneg (mul_nonneg (zero_lt_one.trans (hk n)).le
        (Real.log_nonneg (hk n).le)) (Nat.cast_nonneg n))
      ((eventually_ge_atTop (4 : ℕ)).mono fun n hn ↦ ?_)
    have hn4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
    have hk_pos : 0 < k_n n := zero_lt_one.trans (hk n)
    have hsqrt_ge : (2 : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) := by
      have h1 : (4 : ℝ) ^ (1 / 2 : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow (by norm_num) hn4 (by norm_num)
      have h4 : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast,
          ← Real.rpow_mul zero_le_two]
        norm_num
      linarith
    have hk_le : k_n n ≤ 2 * (n : ℝ) ^ (1 / 2 : ℝ) := by dsimp only [k_n]; linarith
    have hlog_le : Real.log (k_n n) ≤ 4 * (k_n n) ^ (1 / 4 : ℝ) := by
      have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hk_pos (1 / 4 : ℝ))
      rw [Real.log_rpow hk_pos] at h1
      linarith
    have hmul_le : k_n n * Real.log (k_n n) ≤ 4 * (k_n n) ^ (5 / 4 : ℝ) := by
      calc
        k_n n * Real.log (k_n n) ≤ k_n n * (4 * (k_n n) ^ (1 / 4 : ℝ)) :=
          mul_le_mul_of_nonneg_left hlog_le hk_pos.le
        _ = 4 * ((k_n n) ^ (1 : ℝ) * (k_n n) ^ (1 / 4 : ℝ)) := by rw [Real.rpow_one]; ring
        _ = 4 * (k_n n) ^ (5 / 4 : ℝ) := by rw [← Real.rpow_add hk_pos]; norm_num
    have hpow_le : (k_n n) ^ (5 / 4 : ℝ) ≤ (2 * (n : ℝ) ^ (1 / 2 : ℝ)) ^ (5 / 4 : ℝ) :=
      Real.rpow_le_rpow hk_pos.le hk_le (by norm_num)
    have hpow_eq : (2 * (n : ℝ) ^ (1 / 2 : ℝ)) ^ (5 / 4 : ℝ) =
        (2 : ℝ) ^ (5 / 4 : ℝ) * (n : ℝ) ^ (5 / 8 : ℝ) := by
      rw [Real.mul_rpow zero_le_two (Real.rpow_nonneg hn_pos.le _),
        ← Real.rpow_mul hn_pos.le]
      norm_num
    have hdiv_eq : (n : ℝ) ^ (5 / 8 : ℝ) / (n : ℝ) = (n : ℝ) ^ (-(3 / 8 : ℝ)) := by
      calc
        (n : ℝ) ^ (5 / 8 : ℝ) / (n : ℝ)
            = (n : ℝ) ^ (5 / 8 : ℝ) / (n : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = (n : ℝ) ^ ((5 / 8 : ℝ) - 1) := (Real.rpow_sub hn_pos _ _).symm
        _ = (n : ℝ) ^ (-(3 / 8 : ℝ)) := by norm_num
    calc
      k_n n * Real.log (k_n n) / (n : ℝ)
          ≤ (4 * (2 : ℝ) ^ (5 / 4 : ℝ) * (n : ℝ) ^ (5 / 8 : ℝ)) / (n : ℝ) :=
            div_le_div_of_nonneg_right (hmul_le.trans (by
              calc 4 * (k_n n) ^ (5 / 4 : ℝ) ≤ 4 * (2 * (n : ℝ) ^ (1 / 2 : ℝ)) ^ (5 / 4 : ℝ) :=
                    mul_le_mul_of_nonneg_left hpow_le (by norm_num)
                _ = 4 * (2 : ℝ) ^ (5 / 4 : ℝ) * (n : ℝ) ^ (5 / 8 : ℝ) := by rw [hpow_eq]; ring))
              hn_pos.le
      _ = 4 * (2 : ℝ) ^ (5 / 4 : ℝ) * ((n : ℝ) ^ (5 / 8 : ℝ) / (n : ℝ)) := by ring
      _ = 4 * (2 : ℝ) ^ (5 / 4 : ℝ) * (n : ℝ) ^ (-(3 / 8 : ℝ)) := by rw [hdiv_eq]
      _ ≤ 16 * (2 : ℝ) ^ (5 / 4 : ℝ) * (n : ℝ) ^ (-(3 / 8 : ℝ)) := by
            have h2p : 0 ≤ (2 : ℝ) ^ (5 / 4 : ℝ) := by positivity
            have hnp : 0 ≤ (n : ℝ) ^ (-(3 / 8 : ℝ)) := Real.rpow_nonneg hn_pos.le _
            nlinarith
  have hw_gt : ∀ n, (201 / 4 : ℝ) * (k_n n)⁻¹ <
      (201 / 2 : ℝ) * (2 : ℝ) ^ (-(treeDepth (k_n n) : ℤ)) := fun n ↦ by
    have hk_pos : 0 < k_n n := zero_lt_one.trans (hk n)
    have hceil_lt : (treeDepth (k_n n) : ℝ) < Real.logb 2 (k_n n) + 1 := by
      rw [treeDepth_def]
      exact Nat.ceil_lt_add_one (Real.logb_nonneg one_lt_two (hk n).le)
    have hpow_lt : (2 : ℝ) ^ (treeDepth (k_n n) : ℤ) < 2 * k_n n := by
      have h1 : (2 : ℝ) ^ (treeDepth (k_n n) : ℝ) < (2 : ℝ) ^ (Real.logb 2 (k_n n) + 1) :=
        Real.rpow_lt_rpow_of_exponent_lt one_lt_two hceil_lt
      have h2 : (2 : ℝ) ^ (Real.logb 2 (k_n n) + 1) = 2 * k_n n := by
        rw [Real.rpow_add zero_lt_two, Real.rpow_one,
          Real.rpow_logb zero_lt_two one_lt_two.ne' hk_pos]
        ring
      rw [← Real.rpow_intCast, Int.cast_natCast]
      exact h1.trans_eq h2
    have hinv : (2 * k_n n)⁻¹ < (2 : ℝ) ^ (-(treeDepth (k_n n) : ℤ)) := by
      rw [zpow_neg]
      exact inv_strictAnti₀ (by positivity) hpow_lt
    calc
      (201 / 4 : ℝ) * (k_n n)⁻¹ = (201 / 2 : ℝ) * (2 * k_n n)⁻¹ := by rw [mul_inv_rev]; ring
      _ < (201 / 2 : ℝ) * (2 : ℝ) ^ (-(treeDepth (k_n n) : ℤ)) :=
            mul_lt_mul_of_pos_left hinv (by norm_num)
  have hev_lb : ∀ᶠ n : ℕ in atTop,
      ((201 / 2 : ℝ) * (2 : ℝ) ^ (-(treeDepth (k_n n) : ℤ))) ^ 2 / 256 ≤
        rfNonemptySquaredBias 2 n 1 (treeDepth (k_n n)) sepClusterA sepClusterB prob S
          (rfSpanMergedWeight 2 n 1 (treeDepth (k_n n)) 0 (201 / 2)) ∧
      rfNonemptySquaredBias 2 n 1 (treeDepth (k_n n)) sepClusterA sepClusterB prob S
          (rfSpanMergedWeight 2 n 1 (treeDepth (k_n n)) 0 (201 / 2)) ≤
        rfSquaredBias 2 n 1 (treeDepth (k_n n)) sepClusterA sepClusterB prob S
          (rfSpanMergedWeight 2 n 1 (treeDepth (k_n n)) 0 (201 / 2)) := by
    have hev_k804 : ∀ᶠ n : ℕ in atTop, 804 ≤ k_n n := hk_top.eventually_ge_atTop 804
    have hev_nw : ∀ᶠ n : ℕ in atTop, 4 ≤ (n : ℝ) * ((201 / 4 : ℝ) * (k_n n)⁻¹) := by
      have hdiv_top : Tendsto (fun n : ℕ ↦ (n : ℝ) * ((201 / 4 : ℝ) * (k_n n)⁻¹)) atTop atTop := by
        have hsqrt_top : Tendsto (fun n : ℕ ↦ (201 / 8 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ))
            atTop atTop :=
          ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
            tendsto_natCast_atTop_atTop).const_mul_atTop (by norm_num)
        refine tendsto_atTop_mono' atTop ?_ hsqrt_top
        refine (eventually_ge_atTop (4 : ℕ)).mono fun n hn ↦ ?_
        have hn4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
        have hr_pos : 0 < (n : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hn_pos _
        have hsqrt_ge : (2 : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) := by
          have h1 : (4 : ℝ) ^ (1 / 2 : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow (by norm_num) hn4 (by norm_num)
          have h4 : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
            rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast,
              ← Real.rpow_mul zero_le_two]
            norm_num
          linarith
        have hk_le : k_n n ≤ 2 * (n : ℝ) ^ (1 / 2 : ℝ) := by dsimp only [k_n]; linarith
        have hinv_le : (2 * (n : ℝ) ^ (1 / 2 : ℝ))⁻¹ ≤ (k_n n)⁻¹ :=
          inv_anti₀ (zero_lt_one.trans (hk n)) hk_le
        have hsq : (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) = (n : ℝ) := by
          rw [← Real.rpow_add hn_pos]; norm_num
        calc
          (201 / 8 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ)
              = ((n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ)) *
                  ((201 / 4 : ℝ) * (2 * (n : ℝ) ^ (1 / 2 : ℝ))⁻¹) := by
                field_simp [hr_pos.ne']; ring
          _ = (n : ℝ) * ((201 / 4 : ℝ) * (2 * (n : ℝ) ^ (1 / 2 : ℝ))⁻¹) := by rw [hsq]
          _ ≤ (n : ℝ) * ((201 / 4 : ℝ) * (k_n n)⁻¹) := by gcongr
      exact hdiv_top.eventually_ge_atTop 4
    filter_upwards [hev_k804, hev_nw] with n hk804 hnw4
    have hk_pos : 0 < k_n n := zero_lt_one.trans (hk n)
    have hL_ge : Real.logb 2 (k_n n) ≤ (treeDepth (k_n n) : ℝ) := by
      rw [treeDepth_def]; exact Nat.le_ceil _
    have h2L : k_n n ≤ (2 : ℝ) ^ (treeDepth (k_n n) : ℤ) := by
      have h1 : (2 : ℝ) ^ Real.logb 2 (k_n n) = k_n n :=
        Real.rpow_logb zero_lt_two one_lt_two.ne' hk_pos
      rw [← Real.rpow_intCast, Int.cast_natCast]
      exact h1.symm.trans_le (Real.rpow_le_rpow_of_exponent_le one_le_two hL_ge)
    have hw_le : (201 / 2 : ℝ) * (2 : ℝ) ^ (-(treeDepth (k_n n) : ℤ)) ≤ 1 / 8 := by
      have hinv : (2 : ℝ) ^ (-(treeDepth (k_n n) : ℤ)) ≤ (804 : ℝ)⁻¹ := by
        rw [zpow_neg]
        exact inv_anti₀ (by norm_num) (by linarith)
      nlinarith
    have hnw : 4 ≤ (n : ℝ) * ((201 / 2 : ℝ) * (2 : ℝ) ^ (-(treeDepth (k_n n) : ℤ))) :=
      hnw4.trans (mul_le_mul_of_nonneg_left (hw_gt n).le (Nat.cast_nonneg n))
    exact ambient_merged_lower_of_large rfl hw_le hnw
  refine ⟨hk, hlim, hlogk, hw_gt, hev_lb, fun ε hε ↦ ?_⟩
  have hε_bd : ∀ᶠ n : ℕ in atTop, 1 + ε n < 2 :=
    (hε.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))).mono fun n hn ↦ by linarith
  filter_upwards [hev_lb, hε_bd] with n ⟨hlb1, hlb2⟩ h1ε
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogb : Real.logb 2 (1 - 3 * p_n n / 4) = (-2 : ℝ) := by
    dsimp only [p_n]
    rw [show (1 - 3 * (1 : ℝ) / 4) = (2 : ℝ) ^ (-2 : ℤ) by norm_num, Real.logb,
      Real.log_zpow, Int.cast_neg, Int.cast_ofNat]
    field_simp [hlog2.ne']
  have hkn_neg2 : k_n n ^ Real.logb 2 (1 - 3 * p_n n / 4) = ((k_n n)⁻¹) ^ 2 := by
    rw [hlogb, show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_cast, Real.rpow_intCast, zpow_neg,
      show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, zpow_natCast, inv_pow]
  have hS1 : (S.card : ℝ) = 1 := by simp [S]
  have hw_sq : ((201 / 4 : ℝ) * (k_n n)⁻¹) ^ 2 <
      ((201 / 2 : ℝ) * (2 : ℝ) ^ (-(treeDepth (k_n n) : ℤ))) ^ 2 := by
    have h0 : 0 ≤ (201 / 4 : ℝ) * (k_n n)⁻¹ := by positivity
    exact pow_lt_pow_left₀ (hw_gt n) h0 (by norm_num)
  have hrate : (4 : ℝ) ^ ((1 : ℤ) - 1) * (1 / 2 : ℝ) ^ 2 * (S.card : ℝ) *
      k_n n ^ Real.logb 2 (1 - 3 * p_n n / 4) * (1 + ε n) <
      ((201 / 2 : ℝ) * (2 : ℝ) ^ (-(treeDepth (k_n n) : ℤ))) ^ 2 / 256 := by
    rw [hS1, hkn_neg2]
    have h40 : (4 : ℝ) ^ ((1 : ℤ) - 1) = 1 := by norm_num
    rw [h40]
    have h1 : (1 / 4 : ℝ) * ((k_n n)⁻¹) ^ 2 * (1 + ε n) < (1 / 2 : ℝ) * ((k_n n)⁻¹) ^ 2 := by
      have hsq_pos : 0 < ((k_n n)⁻¹) ^ 2 := by positivity
      nlinarith
    have h2 : (1 / 2 : ℝ) * ((k_n n)⁻¹) ^ 2 < ((201 / 4 : ℝ) * (k_n n)⁻¹) ^ 2 / 256 := by
      have hsq_pos : 0 < ((k_n n)⁻¹) ^ 2 := by positivity
      calc
        (1 / 2 : ℝ) * ((k_n n)⁻¹) ^ 2 < (40401 / 4096 : ℝ) * ((k_n n)⁻¹) ^ 2 := by nlinarith
        _ = ((201 / 4 : ℝ) * (k_n n)⁻¹) ^ 2 / 256 := by ring
    have h3 : ((201 / 4 : ℝ) * (k_n n)⁻¹) ^ 2 / 256 <
        ((201 / 2 : ℝ) * (2 : ℝ) ^ (-(treeDepth (k_n n) : ℤ))) ^ 2 / 256 :=
      div_lt_div_of_pos_right hw_sq (by norm_num)
    linarith
  exact ⟨hrate.trans_le hlb1, (hrate.trans_le hlb1).trans_le hlb2⟩

end AmbientCounterexample

end Papers.arxiv_2106_02589
