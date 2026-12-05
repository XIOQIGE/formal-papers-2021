module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sudeep Salgia, Qing Zhao, Lang Tong, "As
   Easy as ABC: Adaptive Binning Coincidence Test for Uniformity Testing", arXiv:2110.06325,
   https://arxiv.org/abs/2110.06325. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Papers.arxiv_2110_06325.DiscreteDefs
public import Papers.arxiv_2110_06325.ContinuousDefs
public import Papers.arxiv_2110_06325.CoincidenceMGF
public import Papers.arxiv_2110_06325.CalculusBounds

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Adaptive Binning Coincidence (ABC) Test: Discretization and Sample Complexity

Formalization of Lemma 1 (`\label{lemma:l1_distance}`), its sharp `L / (4m)` discretization
refinement, epoch-wise Chernoff/MGF rejection bounds, and Theorem 2
(`\label{thm:abc_samp_complexity}`) for the Adaptive Binning Coincidence (ABC) test under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2110_06325.tvDist_binnedPMF_ge_sub_div_four`,
  `Papers.arxiv_2110_06325.lemma_l1_distance`,
  `Papers.arxiv_2110_06325.tvDist_binnedPMF_ge_half`: sharp `γ - L / (4m)` and `γ - L / m`
  discretization `ℓ₁` bounds for `L`-Lipschitz densities on `[0, 1]`.
- `Papers.arxiv_2110_06325.abc_epoch_false_alarm_le`,
  `Papers.arxiv_2110_06325.abc_epoch_miss_detection_le`: per-epoch Type I and Type II
  rejection tail bounds for ABC.
- `Papers.arxiv_2110_06325.abc_false_alarm_le`,
  `Papers.arxiv_2110_06325.abc_miss_detection_le`,
  `Papers.arxiv_2110_06325.abc_expected_samples_h0`,
  `Papers.arxiv_2110_06325.abc_expected_samples_h1`,
  `Papers.arxiv_2110_06325.abc_sample_complexity`: Theorem 2 (`\label{thm:abc_samp_complexity}`)
  under the sharp repair `c₀ ≥ max 28212 (2 * L)`.

## Source correspondence

- `continuous_distributions.tex` (`\label{alg:ABC}`, `\label{thm:abc_samp_complexity}`) and
  `appendix.tex` (`\label{lemma:l1_distance}`, lines 361--433) of `arXiv:2110.06325v1`.

## Formalization notes

See `README.md#formalization-notes`: `continuous_distributions.tex:53` states
`c₀ ≥ max {28212, m₀, 2L}` with `m₀ = m₀(ε, δ)` from Theorem 1, which breaks the `ε`- and
`δ`-asymptotics of Theorem 2; here we formalize the sharp repair `c₀ ≥ max {28212, 2L}`.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2110_06325

/-! ### Discretization `ℓ₁` Distance Bound (Lemma 1) -/

private def betweenInd (x y z : ℝ) : ℝ≥0∞ :=
  if (x < z ∧ z < y) ∨ (y < z ∧ z < x) then 1 else 0

private lemma measurable_betweenInd :
    Measurable (fun p : ℝ × ℝ × ℝ ↦ betweenInd p.1 p.2.1 p.2.2) := by
  have h1 : MeasurableSet {p : ℝ × ℝ × ℝ | p.1 < p.2.2 ∧ p.2.2 < p.2.1} :=
    (isOpen_lt continuous_fst continuous_snd.snd).measurableSet.inter
      (isOpen_lt continuous_snd.snd continuous_snd.fst).measurableSet
  have h2 : MeasurableSet {p : ℝ × ℝ × ℝ | p.2.1 < p.2.2 ∧ p.2.2 < p.1} :=
    (isOpen_lt continuous_snd.fst continuous_snd.snd).measurableSet.inter
      (isOpen_lt continuous_snd.snd continuous_fst).measurableSet
  exact Measurable.ite (h1.union h2) measurable_const measurable_const

private lemma betweenInd_sum_eq_one {x y z : ℝ} (hxy : x ≠ y) (hzx : z ≠ x) (hzy : z ≠ y) :
    betweenInd x y z + betweenInd x z y + betweenInd y z x = 1 := by
  dsimp [betweenInd]
  rcases lt_or_gt_of_ne hxy with h1 | h1 <;>
    rcases lt_or_gt_of_ne hzx with h2 | h2 <;>
    rcases lt_or_gt_of_ne hzy with h3 | h3 <;>
    simp [h1, h2, h3, h1.not_gt, h2.not_gt, h3.not_gt] <;> linarith

private lemma integrable_prod_abs_sub {a b : ℝ} {S T : Set ℝ}
    (hS : MeasurableSet S) (hT : MeasurableSet T)
    (hS_sub : S ⊆ Set.Icc a b) (hT_sub : T ⊆ Set.Icc a b) :
    Integrable (fun p : ℝ × ℝ ↦ |p.1 - p.2|) ((volume.restrict S).prod (volume.restrict T)) := by
  have hfinIcc : volume (Set.Icc a b) < ⊤ := by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top
  have : IsFiniteMeasure (volume.restrict S) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact lt_of_le_of_lt (measure_mono hS_sub) hfinIcc⟩
  have : IsFiniteMeasure (volume.restrict T) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact lt_of_le_of_lt (measure_mono hT_sub) hfinIcc⟩
  refine Integrable.of_bound ((continuous_fst.sub continuous_snd).abs.aestronglyMeasurable)
    (b - a) ?_
  have hae : ∀ᵐ p : ℝ × ℝ ∂((volume.restrict S).prod (volume.restrict T)), p ∈ S ×ˢ T :=
    (Measure.ae_prod_mem_iff_ae_ae_mem (hS.prod hT)).mpr
      ((ae_restrict_mem hS).mono fun _ hx ↦ (ae_restrict_mem hT).mono fun _ hy ↦ ⟨hx, hy⟩)
  filter_upwards [hae] with p hp
  have hp1 := hS_sub hp.1; have hp2 := hT_sub hp.2
  rw [Real.norm_of_nonneg (abs_nonneg _), abs_le]
  exact ⟨by linarith [hp1.1, hp2.2], by linarith [hp1.2, hp2.1]⟩

private lemma double_integral_abs_sub_ge_cube_div_three {a b : ℝ} {S : Set ℝ}
    (hS_meas : MeasurableSet S) (hS_sub : S ⊆ Set.Icc a b) :
    (volume.real S) ^ 3 / 3 ≤ ∫ x in S, ∫ y in S, |x - y| := by
  let μ : Measure ℝ := volume.restrict S
  have : NullSingletonClass μ := ⟨fun x ↦ measure_mono_null (fun _ hx ↦ hx) (by simp)⟩
  have hS_lt_top : volume S < ⊤ :=
    lt_of_le_of_lt (measure_mono hS_sub) (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)
  have : IsFiniteMeasure μ := ⟨by simpa [μ] using hS_lt_top⟩
  have hI_meas1 : ∀ x : ℝ, Measurable (fun p : ℝ × ℝ ↦ betweenInd x p.1 p.2) := fun x ↦
    measurable_betweenInd.comp (measurable_const.prodMk measurable_id)
  have hI_meas2 : Measurable (fun p : ℝ × ℝ ↦ ∫⁻ z : ℝ, betweenInd p.1 z p.2 ∂μ) :=
    (measurable_betweenInd.comp ((measurable_fst.comp measurable_fst).prodMk
      (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))).lintegral_prod_right'
  have hI_meas12 : Measurable (fun q : (ℝ × ℝ) × ℝ ↦
      betweenInd q.1.1 q.1.2 q.2 + betweenInd q.1.1 q.2 q.1.2) :=
    (measurable_betweenInd.comp ((measurable_fst.comp measurable_fst).prodMk
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd))).add
      (measurable_betweenInd.comp ((measurable_fst.comp measurable_fst).prodMk
        (measurable_snd.prodMk (measurable_snd.comp measurable_fst))))
  let T : ℝ≥0∞ := ∫⁻ x, ∫⁻ y, ∫⁻ z, betweenInd x y z ∂μ ∂μ ∂μ
  have hT1 : T = ∫⁻ x, ∫⁻ y, ∫⁻ z, betweenInd x z y ∂μ ∂μ ∂μ :=
    lintegral_congr fun x ↦ lintegral_lintegral_swap (hI_meas1 x).aemeasurable
  have hT2 : T = ∫⁻ x, ∫⁻ y, ∫⁻ z, betweenInd y z x ∂μ ∂μ ∂μ := by
    rw [hT1]; exact lintegral_lintegral_swap hI_meas2.aemeasurable
  have h12 : T + T =
      ∫⁻ x, ∫⁻ y, ∫⁻ z, (betweenInd x y z + betweenInd x z y) ∂μ ∂μ ∂μ := by
    conv_lhs => rhs; rw [hT1]
    dsimp only [T]
    have h_yz : Measurable (fun q : (ℝ × ℝ) × ℝ ↦ betweenInd q.1.1 q.1.2 q.2) :=
      measurable_betweenInd.comp ((measurable_fst.comp measurable_fst).prodMk
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
    have h_x : Measurable (fun x : ℝ ↦ ∫⁻ y, ∫⁻ z, betweenInd x y z ∂μ ∂μ) :=
      h_yz.lintegral_prod_right'.lintegral_prod_right'
    rw [← lintegral_add_left h_x]
    refine lintegral_congr fun x ↦ ?_
    rw [← lintegral_add_left (hI_meas1 x).lintegral_prod_right']
    refine lintegral_congr fun y ↦ ?_
    exact (lintegral_add_left (measurable_betweenInd.comp
      (measurable_const.prodMk (measurable_const.prodMk measurable_id))) _).symm
  have h3T : 3 * T =
      ∫⁻ x, ∫⁻ y, ∫⁻ z, (betweenInd x y z + betweenInd x z y + betweenInd y z x) ∂μ ∂μ ∂μ := by
    calc (3 : ℝ≥0∞) * T
        = (T + T) + T := by rw [show (3 : ℝ≥0∞) = 2 + 1 by norm_num, add_mul, one_mul, two_mul]
      _ = (∫⁻ x, ∫⁻ y, ∫⁻ z, (betweenInd x y z + betweenInd x z y) ∂μ ∂μ ∂μ) +
            ∫⁻ x, ∫⁻ y, ∫⁻ z, betweenInd y z x ∂μ ∂μ ∂μ := by rw [h12, hT2]
      _ = ∫⁻ x, ∫⁻ y, ∫⁻ z, (betweenInd x y z + betweenInd x z y + betweenInd y z x)
            ∂μ ∂μ ∂μ := by
          rw [← lintegral_add_left (hI_meas12.lintegral_prod_right').lintegral_prod_right']
          refine lintegral_congr fun x ↦ ?_
          have hm : Measurable (fun p : ℝ × ℝ ↦ betweenInd x p.1 p.2 + betweenInd x p.2 p.1) :=
            (hI_meas1 x).add ((hI_meas1 x).comp measurable_swap)
          rw [← lintegral_add_left hm.lintegral_prod_right']
          refine lintegral_congr fun y ↦ ?_
          exact (lintegral_add_left ((measurable_betweenInd.comp (measurable_const.prodMk
            (measurable_const.prodMk measurable_id))).add (measurable_betweenInd.comp
            (measurable_const.prodMk (measurable_id.prodMk measurable_const)))) _).symm
  have hsum_eq :
      ∫⁻ x, ∫⁻ y, ∫⁻ z, (betweenInd x y z + betweenInd x z y + betweenInd y z x) ∂μ ∂μ ∂μ =
        (μ Set.univ) ^ 3 := by
    have hinner : ∀ x y : ℝ, x ≠ y →
        ∫⁻ z, (betweenInd x y z + betweenInd x z y + betweenInd y z x) ∂μ = μ Set.univ :=
      fun x y hxy ↦ by
        have hae : ∀ᵐ z ∂μ, betweenInd x y z + betweenInd x z y + betweenInd y z x = 1 := by
          rw [ae_iff]
          refine measure_mono_null (fun z hz ↦ ?_)
            (by rw [Set.insert_eq, measure_union_null (measure_singleton x) (measure_singleton y)] :
              μ ({x, y} : Set ℝ) = 0)
          by_contra hnot
          simp only [mem_insert_iff, mem_singleton_iff, not_or] at hnot
          exact hz (betweenInd_sum_eq_one hxy hnot.1 hnot.2)
        rw [lintegral_congr_ae hae, lintegral_one]
    have hmid : ∀ x : ℝ, ∫⁻ y, ∫⁻ z, (betweenInd x y z + betweenInd x z y + betweenInd y z x)
        ∂μ ∂μ = (μ Set.univ) * (μ Set.univ) := fun x ↦ by
      have hae : ∀ᵐ y ∂μ, ∫⁻ z, (betweenInd x y z + betweenInd x z y + betweenInd y z x) ∂μ =
          μ Set.univ := by
        rw [ae_iff]
        exact measure_mono_null (fun y hy ↦ by
          by_contra hnot; exact hy (hinner x y (Ne.symm hnot))) (measure_singleton x)
      rw [lintegral_congr_ae hae, lintegral_const, mul_comm]
    simp_rw [hmid, lintegral_const]; ring
  have hT_le : T ≤ ∫⁻ x, ∫⁻ y, ENNReal.ofReal |x - y| ∂μ ∂μ := by
    refine lintegral_mono fun x ↦ lintegral_mono fun y ↦ ?_
    have hind : (fun z ↦ betweenInd x y z) =
        (Set.Ioo (min x y) (max x y)).indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
      ext z; simp only [betweenInd, indicator_apply, mem_Ioo, min_lt_iff, lt_max_iff]
      by_cases h1 : (x < z ∧ z < y) ∨ (y < z ∧ z < x)
      · rcases h1 with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> simp [ha, hb, ha.not_gt, hb.not_gt]
      · have h2 : ¬ ((x < z ∨ y < z) ∧ (z < x ∨ z < y)) := fun ⟨ha, hb⟩ ↦ by
          rcases ha with ha | ha <;> rcases hb with hb | hb <;>
            first | exact lt_asymm ha hb | exact h1 (.inl ⟨ha, hb⟩) | exact h1 (.inr ⟨ha, hb⟩)
        simp [h1, h2]
    rw [hind, lintegral_indicator measurableSet_Ioo, lintegral_one, Measure.restrict_apply_univ]
    calc μ (Set.Ioo (min x y) (max x y))
        ≤ volume (Set.Ioo (min x y) (max x y)) := Measure.restrict_le_self _
      _ = ENNReal.ofReal (max x y - min x y) := Real.volume_Ioo
      _ = ENNReal.ofReal |x - y| := by rw [max_sub_min_eq_abs, abs_sub_comm]
  have henn : (μ Set.univ) ^ 3 ≤ 3 * ∫⁻ x, ∫⁻ y, ENNReal.ofReal |x - y| ∂μ ∂μ := by
    calc (μ Set.univ) ^ 3 = 3 * T := by rw [h3T, hsum_eq]
      _ ≤ 3 * ∫⁻ x, ∫⁻ y, ENNReal.ofReal |x - y| ∂μ ∂μ := mul_le_mul_of_nonneg_left hT_le (by simp)
  have hint_prod := integrable_prod_abs_sub hS_meas hS_meas hS_sub hS_sub
  have hint_inner : ∀ x : ℝ, Integrable (fun y ↦ |x - y|) μ := fun x ↦
    Integrable.of_bound ((continuous_const.sub continuous_id).abs.aestronglyMeasurable)
      (max |x - a| |x - b|) (by
        filter_upwards [ae_restrict_mem hS_meas] with y hy
        have hyab := hS_sub hy
        rw [Real.norm_of_nonneg (abs_nonneg _), abs_le]
        exact ⟨by linarith only [hyab.2, le_abs_self (b - x), abs_sub_comm b x,
            le_max_right |x - a| |x - b|],
          by linarith only [hyab.1, le_abs_self (x - a), le_max_left |x - a| |x - b|]⟩)
  have hl_eq : ∫⁻ x, ∫⁻ y, ENNReal.ofReal |x - y| ∂μ ∂μ =
      ENNReal.ofReal (∫ x, ∫ y, |x - y| ∂μ ∂μ) := by
    have h1 : ∀ x : ℝ, ∫⁻ y, ENNReal.ofReal |x - y| ∂μ = ENNReal.ofReal (∫ y, |x - y| ∂μ) :=
      fun x ↦ (ofReal_integral_eq_lintegral_ofReal (hint_inner x)
        (ae_of_all _ fun _ ↦ abs_nonneg _)).symm
    simp_rw [h1]
    exact (ofReal_integral_eq_lintegral_ofReal hint_prod.integral_prod_left
      (ae_of_all _ fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _)).symm
  rw [hl_eq] at henn
  have hμ_univ : μ Set.univ = ENNReal.ofReal (volume.real S) := by
    rw [Measure.restrict_apply_univ, Measure.real_def, ENNReal.ofReal_toReal hS_lt_top.ne]
  rw [hμ_univ, ← ENNReal.ofReal_pow (by positivity),
    show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by norm_num, ← ENNReal.ofReal_mul (by norm_num)] at henn
  have hreal := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp henn
  change (volume.real S) ^ 3 ≤ 3 * ∫ x in S, ∫ y in S, |x - y| at hreal
  linarith

private lemma double_integral_Icc_abs_sub {a b : ℝ} (hab : a ≤ b) :
    ∫ x in Set.Icc a b, ∫ y in Set.Icc a b, |x - y| = (b - a) ^ 3 / 3 := by
  have hinner : ∀ x ∈ Set.Icc a b,
      ∫ y in Set.Icc a b, |x - y| = (x - a) ^ 2 / 2 + (b - x) ^ 2 / 2 := fun x hx ↦ by
    rw [Measure.restrict_congr_set Ioc_ae_eq_Icc.symm, ← intervalIntegral.integral_of_le hab]
    have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (Continuous.intervalIntegrable (by fun_prop : Continuous fun y : ℝ ↦ |x - y|) a x)
      (Continuous.intervalIntegrable (by fun_prop : Continuous fun y : ℝ ↦ |x - y|) x b)
    have h1 : ∫ y in a..x, |x - y| = (x - a) ^ 2 / 2 := by
      have hcon : ∫ y in a..x, |x - y| = ∫ y in a..x, (x - y) :=
        intervalIntegral.integral_congr fun y hy ↦
          abs_of_nonneg (sub_nonneg.mpr (by rw [Set.uIcc_of_le hx.1] at hy; exact hy.2))
      rw [hcon, intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun y ↦ -(x - y) ^ 2 / 2)
        (fun y _ ↦ ((((hasDerivAt_id' y).const_sub x).pow 2).neg.div_const 2).congr_deriv
          (by ring))
        (Continuous.intervalIntegrable (by fun_prop : Continuous fun y : ℝ ↦ x - y) a x)]
      ring
    have h2 : ∫ y in x..b, |x - y| = (b - x) ^ 2 / 2 := by
      have hcon : ∫ y in x..b, |x - y| = ∫ y in x..b, (y - x) :=
        intervalIntegral.integral_congr fun y hy ↦ (abs_sub_comm x y).trans
          (abs_of_nonneg (sub_nonneg.mpr (by rw [Set.uIcc_of_le hx.2] at hy; exact hy.1)))
      rw [hcon, intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun y ↦ (y - x) ^ 2 / 2)
        (fun y _ ↦ ((((hasDerivAt_id' y).sub_const x).pow 2).div_const 2).congr_deriv (by ring))
        (Continuous.intervalIntegrable (by fun_prop : Continuous fun y : ℝ ↦ y - x) x b)]
      ring
    linarith [hsplit, h1, h2]
  rw [setIntegral_congr_fun measurableSet_Icc hinner,
    Measure.restrict_congr_set Ioc_ae_eq_Icc.symm, ← intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x ↦ (x - a) ^ 3 / 6 - (b - x) ^ 3 / 6)
      (fun x _ ↦ (((((hasDerivAt_id' x).sub_const a).pow 3).div_const 6).sub
        ((((hasDerivAt_id' x).const_sub b).pow 3).div_const 6)).congr_deriv (by ring))
      (Continuous.intervalIntegrable (by fun_prop) a b)]
  ring

private lemma bin_lip_abs_sub_mean_le {L : ℝ≥0} {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : LipschitzOnWith L f (Set.Icc a b)) :
    ∫ x in Set.Icc a b, |f x - (∫ y in Set.Icc a b, f y) / (b - a)| ≤
      (L : ℝ) * (b - a) ^ 2 / 4 := by
  let h : ℝ := b - a; have hh : 0 < h := sub_pos.mpr hab
  let c : ℝ := (∫ y in Set.Icc a b, f y) / h
  let A : Set ℝ := {x ∈ Set.Icc a b | c ≤ f x}
  let B : Set ℝ := {x ∈ Set.Icc a b | f x < c}
  have hcont : ContinuousOn f (Set.Icc a b) := hf.continuousOn
  have hA_meas : MeasurableSet A :=
    (hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici).measurableSet
  have hB_meas : MeasurableSet B := by
    rw [show B = Set.Icc a b \ A by
      ext x; simp only [B, A, mem_sdiff, mem_ofPred_eq, not_and, not_le]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun _ ↦ h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2 h1⟩⟩]
    exact measurableSet_Icc.diff hA_meas
  have hA_sub : A ⊆ Set.Icc a b := fun _ hx ↦ hx.1
  have hB_sub : B ⊆ Set.Icc a b := fun _ hx ↦ hx.1
  have hAB_union : A ∪ B = Set.Icc a b := by
    ext x; simp only [A, B, mem_union, mem_ofPred_eq]
    exact ⟨fun h ↦ h.elim And.left And.left,
      fun hx ↦ (le_or_gt c (f x)).elim (fun hc ↦ Or.inl ⟨hx, hc⟩) (fun hc ↦ Or.inr ⟨hx, hc⟩)⟩
  have hAB_disj : Disjoint A B := Set.disjoint_left.mpr fun _ hA hB ↦ not_lt_of_ge hA.2 hB.2
  have hfinIcc : volume (Set.Icc a b) < ⊤ := by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top
  have hA_fin : volume A ≠ ⊤ := (lt_of_le_of_lt (measure_mono hA_sub) hfinIcc).ne
  have hB_fin : volume B ≠ ⊤ := (lt_of_le_of_lt (measure_mono hB_sub) hfinIcc).ne
  have : IsFiniteMeasure (volume.restrict (Set.Icc a b)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hfinIcc⟩
  have : IsFiniteMeasure (volume.restrict A) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hA_fin.lt_top⟩
  have : IsFiniteMeasure (volume.restrict B) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hB_fin.lt_top⟩
  have hf_int : IntegrableOn f (Set.Icc a b) := hcont.integrableOn_Icc
  have hfc_int : IntegrableOn (fun x ↦ f x - c) (Set.Icc a b) := hf_int.sub (integrable_const _)
  have hvol_Icc : volume.real (Set.Icc a b) = h := by
    rw [Measure.real_def, Real.volume_Icc, ENNReal.toReal_ofReal hh.le]
  have hvol_sum : volume.real A + volume.real B = h := by
    rw [← measureReal_union hAB_disj hB_meas hA_fin hB_fin, hAB_union, hvol_Icc]
  let α : ℝ := volume.real A; let β : ℝ := volume.real B
  have hI_split : ∫ x in Set.Icc a b, (f x - c) = 0 := by
    rw [integral_sub hf_int (integrable_const _), setIntegral_const, smul_eq_mul, hvol_Icc]
    dsimp [c]; field_simp [hh.ne']; ring
  have hD_eq : ∫ x in A, (f x - c) = ∫ y in B, (c - f y) := by
    have h1 :=
      setIntegral_union hAB_disj hB_meas (hfc_int.mono_set hA_sub) (hfc_int.mono_set hB_sub)
    rw [hAB_union, hI_split] at h1
    have h2 : ∫ y in B, (c - f y) = -(∫ y in B, (f y - c)) := by
      rw [← integral_neg]; exact setIntegral_congr_fun hB_meas fun y _ ↦ by ring
    linarith
  let D : ℝ := ∫ x in A, (f x - c)
  have h_abs_eq : ∫ x in Set.Icc a b, |f x - c| = 2 * D := by
    have hB_abs : ∫ y in B, |f y - c| = ∫ y in B, (c - f y) :=
      setIntegral_congr_fun hB_meas fun y hy ↦ by rw [abs_of_neg (sub_neg.mpr hy.2)]; ring
    rw [← hAB_union, setIntegral_union hAB_disj hB_meas (hfc_int.mono_set hA_sub).abs
        (hfc_int.mono_set hB_sub).abs,
      setIntegral_congr_fun hA_meas (fun x hx ↦ abs_of_nonneg (sub_nonneg.mpr hx.2)),
      hB_abs, ← hD_eq]; ring
  have hinner_f : ∀ x : ℝ, ∫ y in B, (f x - f y) = (f x - c) * β + D := fun x ↦ by
    have hcf : IntegrableOn (fun y ↦ c - f y) B := (integrable_const c).sub (hf_int.mono_set hB_sub)
    rw [integral_congr_ae (ae_of_all _ fun y ↦ show f x - f y = (f x - c) + (c - f y) by ring),
      integral_add (integrable_const (f x - c)) hcf, setIntegral_const, smul_eq_mul,
      mul_comm β (f x - c), ← hD_eq]
  have h_double_f : ∫ x in A, ∫ y in B, (f x - f y) = h * D := by
    simp_rw [hinner_f]
    rw [integral_add ((hfc_int.mono_set hA_sub).mul_const β) (integrable_const _),
      integral_mul_const, setIntegral_const, smul_eq_mul]
    dsimp [D, α, β]
    rw [show D * volume.real B + volume.real A * D = (volume.real A + volume.real B) * D by ring,
      hvol_sum]
  have h_double_lip : ∫ x in A, ∫ y in B, (f x - f y) ≤
      (L : ℝ) * ∫ x in A, ∫ y in B, |x - y| := by
    rw [← integral_const_mul]
    have hA_lhs : IntegrableOn (fun x ↦ ∫ y in B, (f x - f y)) A := by
      simp_rw [hinner_f]
      exact ((hfc_int.mono_set hA_sub).mul_const β).add (integrable_const _)
    have hA_rhs : IntegrableOn (fun x ↦ (L : ℝ) * ∫ y in B, |x - y|) A :=
      (integrable_prod_abs_sub hA_meas hB_meas hA_sub hB_sub).integral_prod_left.const_mul (L : ℝ)
    refine setIntegral_mono_on hA_lhs hA_rhs hA_meas fun x hx ↦ ?_
    rw [← integral_const_mul]
    have hB_rhs : IntegrableOn (fun y ↦ (L : ℝ) * |x - y|) B :=
      Integrable.of_bound
        ((continuous_const.mul (continuous_const.sub continuous_id).abs).aestronglyMeasurable)
        ((L : ℝ) * h) (by
          filter_upwards [ae_restrict_mem hB_meas] with y hy
          have hyab := hB_sub hy; have hxab := hA_sub hx
          rw [Real.norm_of_nonneg (mul_nonneg L.coe_nonneg (abs_nonneg _))]
          exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith [hxab.1, hyab.2],
            by linarith [hxab.2, hyab.1]⟩) L.coe_nonneg)
    refine setIntegral_mono_on ((integrable_const _).sub (hf_int.mono_set hB_sub)) hB_rhs hB_meas
      fun y hy ↦ (le_abs_self _).trans (by
        simpa [Real.dist_eq] using hf.dist_le_mul x (hA_sub hx) y (hB_sub hy))
  have hIcc_split : ∫ x in Set.Icc a b, ∫ y in Set.Icc a b, |x - y| =
      (∫ x in A, ∫ y in A, |x - y|) + (∫ x in B, ∫ y in B, |x - y|) +
        2 * ∫ x in A, ∫ y in B, |x - y| := by
    have h_inner_split : ∀ x : ℝ, ∫ y in Set.Icc a b, |x - y| =
        (∫ y in A, |x - y|) + ∫ y in B, |x - y| := fun x ↦ by
      have hi : IntegrableOn (fun y ↦ |x - y|) (Set.Icc a b) :=
        (continuous_const.sub continuous_id).abs.continuousOn.integrableOn_Icc
      rw [← hAB_union, setIntegral_union hAB_disj hB_meas (hi.mono_set hA_sub) (hi.mono_set hB_sub)]
    have hA_int : IntegrableOn (fun x ↦ ∫ y in A, |x - y|) (Set.Icc a b) :=
      (integrable_prod_abs_sub measurableSet_Icc hA_meas Subset.rfl hA_sub).integral_prod_left
    have hB_int : IntegrableOn (fun x ↦ ∫ y in B, |x - y|) (Set.Icc a b) :=
      (integrable_prod_abs_sub measurableSet_Icc hB_meas Subset.rfl hB_sub).integral_prod_left
    have h_abA : IntegrableOn (fun x ↦ (∫ y in A, |x - y|) + ∫ y in B, |x - y|) A :=
      (hA_int.mono_set hA_sub).add (hB_int.mono_set hA_sub)
    have h_abB : IntegrableOn (fun x ↦ (∫ y in A, |x - y|) + ∫ y in B, |x - y|) B :=
      (hA_int.mono_set hB_sub).add (hB_int.mono_set hB_sub)
    simp_rw [h_inner_split]
    rw [← hAB_union, setIntegral_union hAB_disj hB_meas h_abA h_abB,
      integral_add (hA_int.mono_set hA_sub) (hB_int.mono_set hA_sub),
      integral_add (hA_int.mono_set hB_sub) (hB_int.mono_set hB_sub)]
    have hswap : ∫ x in B, ∫ y in A, |x - y| = ∫ x in A, ∫ y in B, |x - y| := by
      rw [integral_integral_swap (integrable_prod_abs_sub hB_meas hA_meas hB_sub hA_sub)]
      simp_rw [abs_sub_comm]
    linarith only [hswap]
  have hAA := double_integral_abs_sub_ge_cube_div_three hA_meas hA_sub
  have hBB := double_integral_abs_sub_ge_cube_div_three hB_meas hB_sub
  have hII := double_integral_Icc_abs_sub hab.le
  have hAB_ub : 2 * ∫ x in A, ∫ y in B, |x - y| ≤ α * β * h := by
    have h3 : (h ^ 3 - α ^ 3 - β ^ 3) / 3 = α * β * h := by
      rw [show h = α + β from hvol_sum.symm]; ring
    linarith only [hIcc_split, hAA, hBB, hII, h3]
  have h_prod_le : α * β ≤ h ^ 2 / 4 := by
    have hsq : 0 ≤ (α - β) ^ 2 := sq_nonneg _
    have hid : 4 * (α * β) = (α + β) ^ 2 - (α - β) ^ 2 := by ring
    have hsum : α + β = h := hvol_sum
    rw [hsum] at hid; linarith only [hsq, hid]
  have h_final : h * ∫ x in Set.Icc a b, |f x - c| ≤ h * ((L : ℝ) * h ^ 2 / 4) := by
    calc h * ∫ x in Set.Icc a b, |f x - c|
        = 2 * (h * D) := by rw [h_abs_eq]; ring
      _ ≤ 2 * ((L : ℝ) * ∫ x in A, ∫ y in B, |x - y|) :=
          mul_le_mul_of_nonneg_left (h_double_f ▸ h_double_lip) (by norm_num)
      _ = (L : ℝ) * (2 * ∫ x in A, ∫ y in B, |x - y|) := by ring
      _ ≤ (L : ℝ) * (α * β * h) := mul_le_mul_of_nonneg_left hAB_ub L.coe_nonneg
      _ = h * ((L : ℝ) * (α * β)) := by ring
      _ ≤ h * ((L : ℝ) * (h ^ 2 / 4)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h_prod_le L.coe_nonneg) hh.le
      _ = h * ((L : ℝ) * h ^ 2 / 4) := by ring
  exact le_of_mul_le_mul_left h_final hh

/-- Sharp discretization `ℓ₁` bound (`\label{lemma:l1_distance}` strengthened): for any
`L`-Lipschitz density `f` on `[0, 1]` and `m ≥ 1` uniform bins,
`[γ]_m ≥ γ - L / (4 m)`. -/
theorem tvDist_binnedPMF_ge_sub_div_four {L : ℝ≥0} {f : ℝ → ℝ}
    (hf : IsUnitIntervalLipDensity L f) [IsProbabilityMeasure (densityMeasureOnUnit f)]
    (m : ℕ) [NeZero m] :
    tvDist (densityMeasureOnUnit f) continuousUniformMeasure - (L : ℝ) / (4 * (m : ℝ)) ≤
      tvDist (binnedPMF (densityMeasureOnUnit f) m).toMeasure
        (PMF.uniformFintype (Fin m)).toMeasure := by
  obtain ⟨hlip, _, _⟩ := isUnitIntervalLipDensity_iff.mp hf
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
  have hcont : ContinuousOn f (Set.Icc 0 1) := hlip.continuousOn
  have hint_all : IntegrableOn (fun x ↦ |f x - 1|) (Set.Icc 0 1) :=
    (hcont.sub continuousOn_const).abs.integrableOn_Icc
  have hbin : ∀ i : Fin m,
      ∫ x in Set.Icc ((i : ℝ) / m) (((i : ℕ) + 1 : ℝ) / m), |f x - 1| ≤
        (L : ℝ) / (4 * (m : ℝ) ^ 2) +
          |(binnedPMF (densityMeasureOnUnit f) m i).toReal - (m : ℝ)⁻¹| := fun i ↦ by
    let a : ℝ := (i : ℝ) / m; let b : ℝ := ((i : ℕ) + 1 : ℝ) / m
    have hab : a < b := by dsimp [a, b]; rw [div_lt_div_iff_of_pos_right hm_pos]; linarith
    have hsub : Set.Icc a b ⊆ Set.Icc (0 : ℝ) 1 := fun x hx ↦ by
      have hi : ((i : ℕ) + 1 : ℝ) ≤ m := by exact_mod_cast i.2
      exact ⟨le_trans (by positivity) hx.1, hx.2.trans ((div_le_one hm_pos).mpr hi)⟩
    have hba : b - a = (m : ℝ)⁻¹ := by dsimp [a, b]; field_simp; ring
    let p_i : ℝ := (binnedPMF (densityMeasureOnUnit f) m i).toReal
    let c : ℝ := (∫ x in Set.Icc a b, f x) / (b - a)
    have hc_eq : c = (m : ℝ) * p_i := by
      dsimp [c]
      rw [(binnedPMF_densityMeasureOnUnit_apply hf m i).symm, hba, div_inv_eq_mul, mul_comm]
    have : IsFiniteMeasure (volume.restrict (Set.Icc a b)) :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; exact ENNReal.ofReal_lt_top⟩
    have hint_fc : IntegrableOn (fun x ↦ |f x - c|) (Set.Icc a b) :=
      ((hcont.mono hsub).sub continuousOn_const).abs.integrableOn_Icc
    have hint_rhs : IntegrableOn (fun x ↦ |f x - c| + |c - 1|) (Set.Icc a b) :=
      hint_fc.add (integrable_const _)
    have hmono := setIntegral_mono_on (hint_all.mono_set hsub)
      hint_rhs measurableSet_Icc fun x _ ↦ abs_sub_le (f x) c 1
    rw [integral_add hint_fc (integrable_const _), setIntegral_const, smul_eq_mul,
      Measure.real_def, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab.le),
      hba] at hmono
    have hmean' : ∫ x in Set.Icc a b, |f x - c| ≤ (L : ℝ) / (4 * (m : ℝ) ^ 2) := by
      refine (bin_lip_abs_sub_mean_le hab (hlip.mono hsub)).trans_eq ?_; rw [hba]; field_simp
    have hconst : (m : ℝ)⁻¹ * |c - 1| = |p_i - (m : ℝ)⁻¹| := by
      rw [hc_eq, ← abs_of_pos (inv_pos.mpr hm_pos), ← abs_mul, abs_of_pos (inv_pos.mpr hm_pos)]
      congr 1; field_simp
    linarith only [hmono, hmean', hconst]
  have hsum_int :
      ∫ x in Set.Icc (0 : ℝ) 1, |f x - 1| =
        ∑ i : Fin m, ∫ x in Set.Icc ((i : ℝ) / m) (((i : ℕ) + 1 : ℝ) / m), |f x - 1| := by
    have h01 : ∫ x in Set.Icc (0 : ℝ) 1, |f x - 1| = ∫ x in (0 : ℝ)..1, |f x - 1| := by
      rw [Measure.restrict_congr_set Ioc_ae_eq_Icc.symm,
        ← intervalIntegral.integral_of_le zero_le_one]
    have hi_eq : ∀ k : ℕ,
        ∫ x in Set.Icc ((k : ℝ) / m) (((k : ℝ) + 1) / m), |f x - 1| =
          ∫ x in ((k : ℝ) / m)..(((k + 1 : ℕ) : ℝ) / m), |f x - 1| := fun k ↦ by
      rw [Measure.restrict_congr_set Ioc_ae_eq_Icc.symm, Nat.cast_succ,
        ← intervalIntegral.integral_of_le (by gcongr; linarith)]
    rw [h01, Fin.sum_univ_eq_sum_range (fun k : ℕ ↦
      ∫ x in Set.Icc ((k : ℝ) / m) (((k : ℝ) + 1) / m), |f x - 1|),
      Finset.sum_congr rfl fun k _ ↦ hi_eq k]
    have hsplit := intervalIntegral.sum_integral_adjacent_intervals
      (a := fun k : ℕ ↦ (k : ℝ) / m) (f := fun x ↦ |f x - 1|) (n := m) fun k hk ↦ by
        have hsub : Set.Icc ((k : ℝ) / m) (((k + 1 : ℕ) : ℝ) / m) ⊆ Set.Icc (0 : ℝ) 1 := by
          intro x hx; have hk1 : ((k + 1 : ℕ) : ℝ) ≤ m := by exact_mod_cast hk
          exact ⟨le_trans (by positivity) hx.1, hx.2.trans ((div_le_one hm_pos).mpr hk1)⟩
        exact (intervalIntegrable_iff_integrableOn_Icc_of_le
          (by gcongr; exact Nat.le_succ k)).mpr (hint_all.mono_set hsub)
    simp only [Nat.cast_zero, zero_div, div_self hm_ne] at hsplit
    exact hsplit.symm
  rw [tvDist_densityMeasureOnUnit_uniform hf, tvDist_pmf_uniform_eq_sum, hsum_int]
  have hsum_le := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hbin i
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hsum_le
  have hconst_sum : (m : ℝ) * ((L : ℝ) / (4 * (m : ℝ) ^ 2)) = (L : ℝ) / (4 * (m : ℝ)) := by
    field_simp
  linarith only [hsum_le, hconst_sum]

/-- **Lemma 1 (`\label{lemma:l1_distance}`):** uniform `m`-bin discretization preserves `ℓ₁`
distance to within `L / m`. -/
theorem lemma_l1_distance {L : ℝ≥0} {f : ℝ → ℝ} (hf : IsUnitIntervalLipDensity L f)
    [IsProbabilityMeasure (densityMeasureOnUnit f)] (m : ℕ) [NeZero m] :
    tvDist (densityMeasureOnUnit f) continuousUniformMeasure - (L : ℝ) / (m : ℝ) ≤
      tvDist (binnedPMF (densityMeasureOnUnit f) m).toMeasure
        (PMF.uniformFintype (Fin m)).toMeasure := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  have hdiv : (L : ℝ) / (4 * (m : ℝ)) ≤ (L : ℝ) / (m : ℝ) := by gcongr; linarith
  linarith only [tvDist_binnedPMF_ge_sub_div_four hf m, hdiv]

/-- Corollary of Lemma 1 (`appendix.tex:385`): if `m ≥ L / (2 γ)`, then `[γ]_m ≥ γ / 2`. -/
theorem tvDist_binnedPMF_ge_half {L : ℝ≥0} {f : ℝ → ℝ} (hf : IsUnitIntervalLipDensity L f)
    [IsProbabilityMeasure (densityMeasureOnUnit f)] (m : ℕ) [NeZero m]
    (hm : (L : ℝ) / (2 * tvDist (densityMeasureOnUnit f) continuousUniformMeasure) ≤ m) :
    tvDist (densityMeasureOnUnit f) continuousUniformMeasure / 2 ≤
      tvDist (binnedPMF (densityMeasureOnUnit f) m).toMeasure
        (PMF.uniformFintype (Fin m)).toMeasure := by
  set γ := tvDist (densityMeasureOnUnit f) continuousUniformMeasure
  rcases eq_or_lt_of_le (tvDist_nonneg (μ := densityMeasureOnUnit f)
      (ν := continuousUniformMeasure)) with h0 | hpos
  · have hγ0 : γ = 0 := h0.symm
    rw [hγ0, zero_div]; exact tvDist_nonneg
  · have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
    have hL : (L : ℝ) ≤ (m : ℝ) * (2 * γ) := (div_le_iff₀ (by positivity)).mp hm
    have h4 : (L : ℝ) / (4 * (m : ℝ)) ≤ γ / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hL]
    linarith only [tvDist_binnedPMF_ge_sub_div_four hf m, h4]

/-! ### Epoch-wise Type I and Type II Rejection Bounds -/

private lemma exp_one_twelfth_le_two : Real.exp (1 / 12 : ℝ) ≤ 2 := by
  have h1 : (11 / 12 : ℝ) ≤ Real.exp (-(1 / 12 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 12 : ℝ))]
  rw [← neg_neg (1 / 12 : ℝ), Real.exp_neg]
  exact (inv_anti₀ (by norm_num) h1).trans (by norm_num)

private lemma exp_one_div_twelve_mul_le_two {n : ℕ} (hn : 1 ≤ n) :
    Real.exp (1 / (12 * (n : ℝ))) ≤ 2 :=
  (Real.exp_le_exp.mpr (by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    rw [div_le_iff₀ (by positivity)]; linarith)).trans exp_one_twelfth_le_two

private lemma exp_point_four_le_one_five : Real.exp (0.4 : ℝ) ≤ 1.5 := by
  have h := Real.exp_lt_two_add_div_two_sub (x := (0.4 : ℝ)) (by norm_num) (by norm_num)
  linarith only [h]

private lemma sqrt_pi_mul_div_two_le (n : ℕ) :
    Real.sqrt (Real.pi * (n : ℝ) / 2) ≤ 2 * (n : ℝ) ^ (0.5 : ℝ) := by
  have hpi : Real.sqrt (Real.pi / 2) ≤ 2 := by
    rw [Real.sqrt_le_iff]; exact ⟨by norm_num, by linarith only [Real.pi_lt_d2]⟩
  rw [show Real.pi * (n : ℝ) / 2 = (Real.pi / 2) * (n : ℝ) by ring, Real.sqrt_mul (by positivity)]
  calc Real.sqrt (Real.pi / 2) * Real.sqrt n
      ≤ 2 * Real.sqrt n := mul_le_mul_of_nonneg_right hpi (Real.sqrt_nonneg _)
    _ = 2 * (n : ℝ) ^ (0.5 : ℝ) := by rw [Real.sqrt_eq_rpow]; norm_num

private lemma log_add_two_div_gt_one {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) {k : ℕ}
    (hk : 1 ≤ k) : (1 : ℝ) < Real.log ((k : ℝ) + 2 / δ) := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h2δ : 2 < 2 / δ := by rw [lt_div_iff₀ hδ0]; linarith
  exact (Real.lt_log_iff_exp_lt (by positivity)).mpr
    (by linarith only [Real.exp_one_lt_d9, hk1, h2δ])

private lemma abcEpochSamples_ub {c₀ δ : ℝ} (hc₀ : 28212 ≤ c₀) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {k : ℕ} (hk : 1 ≤ k) :
    (abcEpochSamples c₀ δ k : ℝ) ≤
      1.006 * Real.sqrt c₀ * (k : ℝ) ^ 3 * Real.log ((k : ℝ) + 2 / δ) := by
  rw [abcEpochSamples_def]
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hlog := log_add_two_div_gt_one hδ0 hδ1 hk
  have hsqc : 167.9 ≤ Real.sqrt c₀ := by rw [Real.le_sqrt' (by norm_num)]; linarith
  have hk3 : (1 : ℝ) ≤ (k : ℝ) ^ 3 := one_le_pow₀ hk1
  have hc3 : 167.9 ≤ Real.sqrt c₀ * (k : ℝ) ^ 3 := by nlinarith only [hsqc, hk3]
  have hx : 167.9 ≤ Real.sqrt c₀ * (k : ℝ) ^ 3 * Real.log ((k : ℝ) + 2 / δ) := by
    nlinarith only [hc3, hlog]
  have hceil := (Nat.ceil_lt_add_one
    (a := Real.sqrt c₀ * (k : ℝ) ^ 3 * Real.log ((k : ℝ) + 2 / δ)) (by linarith only [hx])).le
  linarith only [hx, hceil]

private lemma abc_tau_and_ratio_eq {c₀ δ : ℝ} {k m n : ℕ} (hm : 0 < m)
    (hA : 0 < Real.log ((k : ℝ) + 2 / δ)) (hm_eq : m = abcNumBins c₀ δ k)
    (hn_eq : n = abcEpochSamples c₀ δ k) :
    (n : ℝ) ^ 2 / m =
        ((n : ℝ) / Real.sqrt ((m : ℝ) * Real.log ((k : ℝ) + 2 / δ))) ^ 2 *
          Real.log ((k : ℝ) + 2 / δ) ∧
      abcThreshold c₀ δ k =
        9 * ((n : ℝ) / Real.sqrt ((m : ℝ) * Real.log ((k : ℝ) + 2 / δ))) *
          Real.log ((k : ℝ) + 2 / δ) := by
  set A := Real.log ((k : ℝ) + 2 / δ)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hsm_pos : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm_pos
  have hsA_pos : 0 < Real.sqrt A := Real.sqrt_pos.mpr hA
  refine ⟨?_, ?_⟩
  · rw [div_pow, Real.sq_sqrt (by positivity)]; field_simp [hm_pos.ne', hA.ne']
  · rw [abcThreshold_def, ← hm_eq, ← hn_eq, Real.sqrt_div hA.le m]
    calc 9 * (n : ℝ) * (Real.sqrt A / Real.sqrt m)
        = 9 * ((n : ℝ) / (Real.sqrt m * Real.sqrt A)) * (Real.sqrt A * Real.sqrt A) := by
          field_simp [hsm_pos.ne', hsA_pos.ne']
      _ = 9 * ((n : ℝ) / Real.sqrt ((m : ℝ) * A)) * A := by
          rw [← Real.sqrt_mul hm_pos.le A, Real.mul_self_sqrt hA.le]

private lemma abc_chernoff_mgf_combine {m n : ℕ} (p : PMF (Fin m)) (hn1 : 1 ≤ n)
    {θ τ c_u : ℝ} (hθ : |θ| ≤ 0.4)
    (hreg : 0 ≤ θ ∨ ∀ j : Fin m, (n : ℝ) * Real.exp (-θ) * (p j).toReal ≤ 0.1)
    {E : Set (Fin n → Fin m)}
    (hE : ∀ S ∈ E,
      Real.exp (θ * (c_u - n - τ)) ≤ Real.exp (θ * ((coincidenceCount S : ℝ) - n))) :
    (discreteSampleMeasure p n).real E ≤
      Real.exp (1 / (12 * (n : ℝ))) *
        (2 * Real.exp (mgfPeakSum p n θ - n + θ * (n - c_u) + θ * τ) +
          Real.sqrt (Real.pi * n / 2) *
            Real.exp (-0.5 * n + θ * (n - c_u) + θ * τ)) := by
  let g : (Fin n → Fin m) → ℝ := fun S ↦ Real.exp (θ * ((coincidenceCount S : ℝ) - n))
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := discreteSampleMeasure p n) (f := g)
    (ae_of_all _ fun _ ↦ (Real.exp_pos _).le) Integrable.of_finite (Real.exp (θ * (c_u - n - τ)))
  have hprob : Real.exp (θ * (c_u - n - τ)) * (discreteSampleMeasure p n).real E ≤
      ∫ S, g S ∂(discreteSampleMeasure p n) :=
    (mul_le_mul_of_nonneg_left (measureReal_mono fun S hS ↦ hE S hS)
      (Real.exp_pos _).le).trans hmarkov
  have hmk : (discreteSampleMeasure p n).real E ≤
      Real.exp (-(θ * (c_u - n - τ))) * ∫ S, g S ∂(discreteSampleMeasure p n) := by
    rw [Real.exp_neg, inv_mul_eq_div, le_div_iff₀ (Real.exp_pos _)]; linarith only [hprob]
  have hmgf := integral_exp_coincidenceCount_sub_le p hn1 hθ hreg
  have hexp1 : Real.exp (-(θ * (c_u - n - τ))) * Real.exp (mgfPeakSum p n θ - n) =
      Real.exp (mgfPeakSum p n θ - n + θ * (n - c_u) + θ * τ) := by
    rw [← Real.exp_add]; congr 1; ring
  have hexp2 : Real.exp (-(θ * (c_u - n - τ))) * Real.exp (-0.5 * n) =
      Real.exp (-0.5 * n + θ * (n - c_u) + θ * τ) := by
    rw [← Real.exp_add]; congr 1; ring
  refine hmk.trans ((mul_le_mul_of_nonneg_left hmgf (Real.exp_pos _).le).trans_eq ?_)
  linear_combination 2 * Real.exp (1 / (12 * (n : ℝ))) * hexp1 +
    Real.exp (1 / (12 * (n : ℝ))) * Real.sqrt (Real.pi * n / 2) * hexp2

private lemma continuousStream_binEvent_real {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (m n : ℕ) [NeZero m] (E : Set (Fin n → Fin m)) :
    (continuousStreamMeasure μ).real {ω | (fun i : Fin n ↦ binIndex m (ω i.1)) ∈ E} =
      (discreteSampleMeasure (binnedPMF μ m) n).real E := by
  have hmeas : Measurable (fun ω : ℕ → ℝ ↦ fun i : Fin n ↦ binIndex m (ω i.1)) :=
    Measurable.of_eval fun i ↦ (measurable_binIndex m).comp (measurable_pi_apply i.1)
  rw [Measure.real_def, Measure.real_def, ← continuousStreamMeasure_map_binPrefix μ m n,
    Measure.map_apply hmeas MeasurableSet.of_discrete]
  rfl

/-- Epoch-`k` false-alarm probability tail bound for ABC under `H₀`. -/
theorem abc_epoch_false_alarm_le {c₀ δ : ℝ} (hc₀ : 28212 ≤ c₀) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {k : ℕ} (hk : 1 ≤ k) :
    (continuousStreamMeasure continuousUniformMeasure).real {ω | abcRejectsAt c₀ δ k ω} ≤
      Real.exp (1 / (12 * (abcEpochSamples c₀ δ k : ℝ))) *
        (2 * ((k : ℝ) + 2 / δ) ^ (-3 : ℝ) +
          Real.sqrt (Real.pi * (abcEpochSamples c₀ δ k : ℝ) / 2) *
            Real.exp (-0.25 * (abcEpochSamples c₀ δ k : ℝ))) := by
  have hm_ge := (abcNumBins_ge_and_mono hc₀ hδ0 hδ1 hk).1
  have hm_pos : 0 < abcNumBins c₀ δ k := by omega
  have : NeZero (abcNumBins c₀ δ k) := ⟨hm_pos.ne'⟩
  let m := abcNumBins c₀ δ k; let n := abcEpochSamples c₀ δ k; let τ := abcThreshold c₀ δ k
  have hn_bounds := abcEpochSamples_bounds hc₀ hδ0 hδ1 hk
  have hn_div := abcEpochSamples_div_le hc₀ hδ0 hδ1 hk
  have hn1 : 1 ≤ n := hn_div.1; have hnm : (n : ℝ) / m ≤ 0.015 := hn_div.2.1
  let A : ℝ := Real.log ((k : ℝ) + 2 / δ)
  have hA_gt1 : 1 < A := log_add_two_div_gt_one hδ0 hδ1 hk
  have hA_pos : 0 < A := by linarith only [hA_gt1]
  have hτ_nn : 0 ≤ τ := by dsimp [τ]; rw [abcThreshold_def]; positivity
  obtain ⟨θ, ⟨hθ0, hθ1⟩, hq_le, hq_ge⟩ :=
    quad_neg_min_le (by positivity : 0 < (n : ℝ) ^ 2 / m) hτ_nn
  let u : PMF (Fin m) := PMF.uniformFintype (Fin m)
  have hreg : 0 ≤ θ ∨ ∀ j : Fin m, (n : ℝ) * Real.exp (-θ) * (u j).toReal ≤ 0.1 :=
    Or.inr fun j ↦ by
      rw [show (u j).toReal = (m : ℝ)⁻¹ by simp [u, PMF.uniformFintype_apply, ENNReal.toReal_inv],
        ← div_eq_mul_inv, show (n : ℝ) * Real.exp (-θ) / m = ((n : ℝ) / m) * Real.exp (-θ) by ring]
      have hexp : Real.exp (-θ) ≤ 1.5 :=
        (Real.exp_le_exp.mpr (by linarith only [hθ0])).trans exp_point_four_le_one_five
      nlinarith only [hnm, hexp, show (0 : ℝ) ≤ (n : ℝ) / m by positivity]
  let c_u := expectedUniformCoincidence m n
  let E : Set (Fin n → Fin m) := {S | τ < c_u - (coincidenceCount S : ℝ)}
  have h_event : (continuousStreamMeasure continuousUniformMeasure).real
      {ω | abcRejectsAt c₀ δ k ω} = (discreteSampleMeasure u n).real E := by
    have hset : {ω : ℕ → ℝ | abcRejectsAt c₀ δ k ω} =
        {ω | (fun i : Fin n ↦ binIndex m (ω i.1)) ∈ E} := by
      ext ω; exact abcRejectsAt_iff_of_pos hm_pos ω
    rw [hset, continuousStream_binEvent_real m n E, binnedPMF_continuousUniform m]
  have hchernoff := abc_chernoff_mgf_combine u hn1 (abs_le.mpr ⟨hθ0, by linarith⟩) hreg
    (E := E) (c_u := c_u) (τ := τ) fun S hS ↦ Real.exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left (by linarith only [mem_ofPred_eq.mp hS]) hθ1)
  have hcu_le := expectedUniformCoincidence_le_sub m n
  have h_sec_exp : -0.5 * n + θ * (n - c_u) + θ * τ ≤ -0.25 * n := by
    have h1 : θ * (n - c_u) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hθ1 (by linarith only [hcu_le.1])
    have h2 : θ * τ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hθ1 hτ_nn
    linarith only [h1, h2, show (0 : ℝ) ≤ n by positivity]
  have h0_exp := h0_exponent_bound_pmf (m := m) (n := n) hn1 hθ0 hθ1 hnm
  rw [← expectedUniformCoincidence_eq m n, ← mgfPeakSum_def u n θ] at h0_exp
  let r : ℝ := (n : ℝ) / Real.sqrt ((m : ℝ) * A)
  obtain ⟨hA₀_eq, hτ_eq⟩ := abc_tau_and_ratio_eq (c₀ := c₀) (δ := δ) hm_pos hA_pos rfl rfl
  change (n : ℝ) ^ 2 / m = r ^ 2 * A at hA₀_eq
  change τ = 9 * r * A at hτ_eq
  have hsqrt_mA_pos : 0 < Real.sqrt ((m : ℝ) * A) := Real.sqrt_pos.mpr (by positivity)
  have hr_ge : 0.999 ≤ r := (le_div_iff₀ hsqrt_mA_pos).mpr <| by
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    exact (by nlinarith only [hk1, hsqrt_mA_pos] :
      0.999 * Real.sqrt ((m : ℝ) * A) ≤ 0.999 * (k : ℝ) * Real.sqrt ((m : ℝ) * A)).trans
      hn_bounds.2.2.2.1
  have h_quad_le : 2.6 * ((n : ℝ) ^ 2 / m) * θ ^ 2 + τ * θ ≤ -3.1 * A := by
    by_cases hcmp : τ ≤ 2.08 * ((n : ℝ) ^ 2 / m)
    · have hratio : -τ ^ 2 / (10.4 * ((n : ℝ) ^ 2 / m)) = -(81 / 10.4) * A := by
        rw [hτ_eq, hA₀_eq]; have hr_ne : r ≠ 0 := by linarith only [hr_ge]
        field_simp [hA_pos.ne', hr_ne]; ring
      linarith only [hq_le hcmp, hratio, hA_pos]
    · push Not at hcmp
      have hr_ub : 2.08 * r ≤ 9 := by
        rw [hτ_eq, hA₀_eq] at hcmp
        have hrA_pos : 0 < r * A := mul_pos (by linarith only [hr_ge]) hA_pos
        nlinarith only [hcmp, hrA_pos, show 2.08 * (r ^ 2 * A) = 2.08 * r * (r * A) by ring]
      have hfac : (r - 0.999) * (0.416 * r - 3.18) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by linarith only [hr_ge]) (by linarith only [hr_ub])
      have hquad_r : 0.416 * r ^ 2 - 3.6 * r ≤ -3.17 := by
        linarith only [hfac, show 0.416 * r ^ 2 - 3.6 * r =
          (r - 0.999) * (0.416 * r - 3.18) - 0.004416 * r - 3.17682 by ring, hr_ge]
      have hq := hq_ge hcmp.le
      rw [hA₀_eq, hτ_eq] at hq ⊢
      nlinarith only [hq, hquad_r, hA_pos]
  have h_first_exp : mgfPeakSum u n θ - n + θ * (n - c_u) + θ * τ ≤ -3 * A := by
    have hrem : 2 * (-θ) * ((n : ℝ) / m) ≤ 0.012 := by
      nlinarith only [hθ0, hθ1, hnm, show (0 : ℝ) ≤ (n : ℝ) / m by positivity]
    linarith only [h0_exp, hrem, h_quad_le, hA_gt1,
      show 2.6 * (n : ℝ) ^ 2 * θ ^ 2 / m + θ * τ = 2.6 * ((n : ℝ) ^ 2 / m) * θ ^ 2 + τ * θ by ring]
  have h_rpow : Real.exp (-3 * A) = ((k : ℝ) + 2 / δ) ^ (-3 : ℝ) := by
    rw [Real.rpow_def_of_pos (by positivity)]; congr 1; dsimp [A]; ring
  refine h_event ▸
    hchernoff.trans (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (Real.exp_pos _).le)
  · rw [← h_rpow]; exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h_first_exp) (by norm_num)
  · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h_sec_exp) (Real.sqrt_nonneg _)

private lemma tvDist_continuous_le_two {L : ℝ≥0} {f : ℝ → ℝ}
    (hf : IsUnitIntervalLipDensity L f) :
    tvDist (densityMeasureOnUnit f) continuousUniformMeasure ≤ 2 := by
  obtain ⟨hlip, hnn, hint1⟩ := isUnitIntervalLipDensity_iff.mp hf
  rw [tvDist_densityMeasureOnUnit_uniform hf]
  have hcont : ContinuousOn f (Set.Icc 0 1) := hlip.continuousOn
  have : IsFiniteMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; exact ENNReal.ofReal_lt_top⟩
  have hint1' : IntegrableOn (fun x ↦ |f x - 1|) (Set.Icc (0 : ℝ) 1) :=
    (hcont.sub continuousOn_const).abs.integrableOn_Icc
  have hint2' : IntegrableOn (fun x ↦ f x + 1) (Set.Icc (0 : ℝ) 1) :=
    hcont.integrableOn_Icc.add (integrable_const _)
  have hmono := setIntegral_mono_on hint1' hint2' measurableSet_Icc fun x hx ↦ by
    rw [abs_le]; constructor <;> linarith only [hnn x hx]
  rw [integral_add hcont.integrableOn_Icc (integrable_const _),
    hint1, setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc, sub_zero,
    ENNReal.toReal_ofReal zero_le_one] at hmono
  linarith only [hmono]

/-- Epoch-`k` missed-detection probability tail bound for ABC under `H₁` when
`k ≥ 572 / γ²`. -/
theorem abc_epoch_miss_detection_le {L : ℝ≥0} {c₀ ε δ : ℝ}
    (hc₀ : max 28212 (2 * (L : ℝ)) ≤ c₀) (hε0 : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {μ : Measure ℝ} (hμ : μ ∈ continuousAltSet L ε) {k : ℕ} (hk1 : 1 ≤ k)
    (hkγ : 572 / (tvDist μ continuousUniformMeasure) ^ 2 ≤ (k : ℝ)) :
    (continuousStreamMeasure μ).real {ω | ¬ abcRejectsAt c₀ δ k ω} ≤
      Real.exp (1 / (12 * (abcEpochSamples c₀ δ k : ℝ))) *
        (2 * ((k : ℝ) + 2 / δ) ^ (-4.5 : ℝ) +
          Real.sqrt (Real.pi * (abcEpochSamples c₀ δ k : ℝ) / 2) *
            Real.exp (-0.25 * (abcEpochSamples c₀ δ k : ℝ))) := by
  rw [mem_continuousAltSet_iff] at hμ
  rcases hμ with ⟨⟨f, hf, rfl⟩, hεγ⟩
  have : IsProbabilityMeasure (densityMeasureOnUnit f) :=
    isProbabilityMeasure_densityMeasureOnUnit hf
  have hc₀_28 : 28212 ≤ c₀ := (le_max_left _ _).trans hc₀
  have hc₀_2L : 2 * (L : ℝ) ≤ c₀ := (le_max_right _ _).trans hc₀
  set γ := tvDist (densityMeasureOnUnit f) continuousUniformMeasure
  have hγ_pos : 0 < γ := lt_trans hε0 hεγ
  have hγ_le2 : γ ≤ 2 := tvDist_continuous_le_two hf
  have hk143 : (143 : ℝ) ≤ k := by
    have h1 : (572 / 4 : ℝ) ≤ 572 / γ ^ 2 :=
      div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos hγ_pos)
        (by nlinarith only [hγ_pos, hγ_le2])
    linarith only [hkγ, h1]
  have hm_ge := (abcNumBins_ge_and_mono hc₀_28 hδ0 hδ1 hk1).1
  have hm_pos : 0 < abcNumBins c₀ δ k := by omega
  have : NeZero (abcNumBins c₀ δ k) := ⟨hm_pos.ne'⟩
  let m := abcNumBins c₀ δ k; let n := abcEpochSamples c₀ δ k; let τ := abcThreshold c₀ δ k
  have hn_bounds := abcEpochSamples_bounds hc₀_28 hδ0 hδ1 hk1
  have hn_div := abcEpochSamples_div_le hc₀_28 hδ0 hδ1 hk1
  have hn1 : 1 ≤ n := hn_div.1; have hnm : (n : ℝ) / m ≤ 0.015 := hn_div.2.1
  have hm_real_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
  let A : ℝ := Real.log ((k : ℝ) + 2 / δ)
  have hA_gt1 : 1 < A := log_add_two_div_gt_one hδ0 hδ1 hk1
  have hA_pos : 0 < A := by linarith only [hA_gt1]
  let p := binnedPMF (densityMeasureOnUnit f) m
  let γ_k := tvDist p.toMeasure (PMF.uniformFintype (Fin m)).toMeasure
  have hm_ge_L_div : (L : ℝ) / (2 * γ) ≤ m := by
    have hk4 : (k : ℝ) ≤ (k : ℝ) ^ 4 := by
      have hk1' : (1 : ℝ) ≤ k := by exact_mod_cast hk1
      calc (k : ℝ) = (k : ℝ) * 1 := (mul_one _).symm
        _ ≤ (k : ℝ) * (k : ℝ) ^ 3 := mul_le_mul_of_nonneg_left (one_le_pow₀ hk1') (by positivity)
        _ = (k : ℝ) ^ 4 := by ring
    have hm_lb : c₀ * (k : ℝ) ^ 4 * A ≤ m := by
      dsimp [m]; rw [abcNumBins_def]; exact Nat.le_ceil _
    have h2Lk : 2 * (L : ℝ) * (k : ℝ) ≤ m := by
      calc 2 * (L : ℝ) * (k : ℝ) ≤ c₀ * (k : ℝ) * 1 := by nlinarith only [hc₀_2L, hk143]
        _ ≤ c₀ * (k : ℝ) ^ 4 * A :=
          mul_le_mul (mul_le_mul_of_nonneg_left hk4 (by positivity)) hA_gt1.le (by norm_num)
            (by positivity)
        _ ≤ m := hm_lb
    have hkγ_prod : 1 ≤ 4 * γ * (k : ℝ) := by
      have : 572 ≤ (k : ℝ) * γ ^ 2 := (div_le_iff₀ (sq_pos_of_pos hγ_pos)).mp hkγ
      nlinarith only [this, hγ_pos, hγ_le2]
    rw [div_le_iff₀ (by positivity)]
    calc (L : ℝ) = (L : ℝ) * 1 := (mul_one _).symm
      _ ≤ (L : ℝ) * (4 * γ * (k : ℝ)) := mul_le_mul_of_nonneg_left hkγ_prod L.coe_nonneg
      _ = (2 * (L : ℝ) * (k : ℝ)) * (2 * γ) := by ring
      _ ≤ (m : ℝ) * (2 * γ) := mul_le_mul_of_nonneg_right h2Lk (by positivity)
  have hγ_k_ge : γ / 2 ≤ γ_k := tvDist_binnedPMF_ge_half hf m hm_ge_L_div
  have hkγk : 143 ≤ (k : ℝ) * γ_k ^ 2 := by
    have h1 : 572 ≤ (k : ℝ) * γ ^ 2 := (div_le_iff₀ (sq_pos_of_pos hγ_pos)).mp hkγ
    have h2 : γ ^ 2 ≤ 4 * γ_k ^ 2 := by nlinarith only [hγ_pos, hγ_k_ge]
    nlinarith only [h1, h2, hk143]
  let r : ℝ := (n : ℝ) / Real.sqrt ((m : ℝ) * A)
  obtain ⟨hA₁_eq, hτ_eq⟩ := abc_tau_and_ratio_eq (c₀ := c₀) (δ := δ) hm_pos hA_pos rfl rfl
  change (n : ℝ) ^ 2 / m = r ^ 2 * A at hA₁_eq
  change τ = 9 * r * A at hτ_eq
  have hr_ge_k : 0.999 * (k : ℝ) ≤ r :=
    (le_div_iff₀ (Real.sqrt_pos.mpr (by positivity))).mpr hn_bounds.2.2.2.1
  have hr_ge : 142.8 ≤ r := by nlinarith only [hr_ge_k, hk143]
  let B₁ : ℝ := 0.12 * (n : ℝ) ^ 2 * γ_k ^ 2 / m - τ - 0.01 * ((n : ℝ) / m)
  have hB₁_lb : 8.14 * r * A ≤ B₁ := by
    have hrγ : 142.857 ≤ r * γ_k ^ 2 := by
      have h1 : 142.857 ≤ (0.999 * (k : ℝ)) * γ_k ^ 2 := by nlinarith only [hkγk]
      exact h1.trans (mul_le_mul_of_nonneg_right hr_ge_k (sq_nonneg _))
    have hrem : 0.01 * ((n : ℝ) / m) ≤ 0.00015 * r * A := by
      have h1 : 1 ≤ r * A := by nlinarith only [hr_ge, hA_gt1]
      nlinarith only [hnm, h1]
    have hmain : 0.12 * (n : ℝ) ^ 2 * γ_k ^ 2 / m = (0.12 * r * γ_k ^ 2) * r * A := by
      rw [show 0.12 * (n : ℝ) ^ 2 * γ_k ^ 2 / m = 0.12 * ((n : ℝ) ^ 2 / m) * γ_k ^ 2 by ring,
        hA₁_eq]; ring
    have h1' : 17.14284 ≤ 0.12 * (r * γ_k ^ 2) := by linarith only [hrγ]
    have hrA_nn : 0 ≤ r * A := by positivity
    have h1 := mul_le_mul_of_nonneg_right h1' hrA_nn
    have hrem' : 0.01 * ((n : ℝ) / m) ≤ 0.00015 * (r * A) := by
      linarith only [hrem, show 0.00015 * r * A = 0.00015 * (r * A) by ring]
    have h814 : 8.14 * (r * A) ≤ 8.14269 * (r * A) :=
      mul_le_mul_of_nonneg_right (by norm_num) hrA_nn
    dsimp [B₁]; rw [hmain, hτ_eq]
    calc 8.14 * r * A = 8.14 * (r * A) := by ring
      _ ≤ 17.14284 * (r * A) - 9 * (r * A) - 0.00015 * (r * A) := by
          linarith only [h814, show 8.14269 * (r * A) =
            17.14284 * (r * A) - 9 * (r * A) - 0.00015 * (r * A) by ring]
      _ ≤ (0.12 * (r * γ_k ^ 2)) * (r * A) - 9 * (r * A) - 0.01 * ((n : ℝ) / m) := by
          linarith only [h1, hrem']
      _ = (0.12 * r * γ_k ^ 2) * r * A - 9 * r * A - 0.01 * ((n : ℝ) / m) := by ring
  obtain ⟨θ, ⟨hθ0, hθ1⟩, hq_le, hq_ge⟩ :=
    quad_pos_min_le (by positivity : 0 < (n : ℝ) ^ 2 / m) (le_trans (by positivity) hB₁_lb)
  let c_u := expectedUniformCoincidence m n
  let E : Set (Fin n → Fin m) := {S | c_u - τ ≤ (coincidenceCount S : ℝ)}
  have h_event : (continuousStreamMeasure (densityMeasureOnUnit f)).real
      {ω | ¬ abcRejectsAt c₀ δ k ω} = (discreteSampleMeasure p n).real E := by
    have hset : {ω : ℕ → ℝ | ¬ abcRejectsAt c₀ δ k ω} =
        {ω | (fun i : Fin n ↦ binIndex m (ω i.1)) ∈ E} := by
      ext ω; simp only [mem_ofPred_eq, abcRejectsAt_iff_of_pos hm_pos, not_lt, E]
      exact ⟨fun h ↦ by linarith only [h], fun h ↦ by linarith only [h]⟩
    rw [hset, continuousStream_binEvent_real m n E]
  have hchernoff := abc_chernoff_mgf_combine p hn1 (abs_le.mpr ⟨by linarith, by linarith⟩)
    (Or.inl hθ0) (E := E) (c_u := c_u) (τ := τ) fun S hS ↦ Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (by linarith only [mem_ofPred_eq.mp hS]) hθ0)
  have hcu_le := expectedUniformCoincidence_le_sub m n
  have h_sec_exp : -0.5 * n + θ * (n - c_u) + θ * τ ≤ -0.25 * n := by
    have hm_A : 28212 * A ≤ m := by
      have hm_lb : c₀ * (k : ℝ) ^ 4 * A ≤ m := by
        dsimp [m]; rw [abcNumBins_def]; exact Nat.le_ceil _
      have hk4 : (1 : ℝ) ≤ (k : ℝ) ^ 4 := one_le_pow₀ (by exact_mod_cast hk1)
      have hc₀k : 28212 ≤ c₀ * (k : ℝ) ^ 4 := by nlinarith only [hc₀_28, hk4]
      nlinarith only [hc₀k, hm_lb, hA_pos]
    have hτ_ub : τ ≤ 0.1 * n := by
      dsimp [τ]; rw [abcThreshold_def]
      have hsq : Real.sqrt (A / m) ≤ 1 / 100 := by
        rw [Real.sqrt_le_iff]; refine ⟨by norm_num, ?_⟩
        rw [div_le_iff₀ hm_real_pos]; linarith only [hm_A]
      nlinarith only [hsq, show (0 : ℝ) ≤ (n : ℝ) by positivity]
    have hnc_ub : n - c_u ≤ 0.015 * n := by
      have h1 : (n : ℝ) ^ 2 / m ≤ 0.015 * n := by
        rw [show (n : ℝ) ^ 2 / m = ((n : ℝ) / m) * n by ring]
        exact mul_le_mul_of_nonneg_right hnm (by positivity)
      linarith only [hcu_le.2, h1]
    nlinarith only [hθ0, hθ1, hτ_ub, hnc_ub, show (0 : ℝ) ≤ (n : ℝ) by positivity]
  have h1_exp := h1_exponent_bound (m := m) (n := n) p hn1 hθ0 hθ1 hnm
  rw [← expectedUniformCoincidence_eq m n, ← mgfPeakSum_def p n θ,
    ← tvDist_pmf_uniform_eq_sum p] at h1_exp
  change mgfPeakSum p n θ - (n : ℝ) + θ * ((n : ℝ) - c_u) ≤
    -0.12 * θ * (n : ℝ) ^ 2 * γ_k ^ 2 / m + 1.5 * θ ^ 2 * (n : ℝ) ^ 2 / m +
      0.01 * θ * ((n : ℝ) / m) at h1_exp
  have h_quad_le : 1.5 * ((n : ℝ) ^ 2 / m) * θ ^ 2 - B₁ * θ ≤ -4.5 * A := by
    by_cases hcmp : B₁ ≤ 0.15 * ((n : ℝ) ^ 2 / m)
    · have hsq : (8.14 * r * A) ^ 2 ≤ B₁ ^ 2 := pow_le_pow_left₀ (by positivity) hB₁_lb 2
      have hdiv_le : (8.14 * r * A) ^ 2 / (6 * (r ^ 2 * A)) ≤
          B₁ ^ 2 / (6 * ((n : ℝ) ^ 2 / m)) := by
        rw [hA₁_eq]; exact div_le_div_of_nonneg_right hsq (by positivity)
      have hval : 4.5 * A ≤ (8.14 * r * A) ^ 2 / (6 * (r ^ 2 * A)) := by
        have hr_ne : r ≠ 0 := by linarith only [hr_ge]
        rw [show (8.14 * r * A) ^ 2 / (6 * (r ^ 2 * A)) = (8.14 ^ 2 / 6) * A by
          field_simp [hr_ne, hA_pos.ne']]
        nlinarith only [hA_pos]
      linarith only [hq_le hcmp, hdiv_le, hval,
        show -(B₁ ^ 2 / (6 * ((n : ℝ) ^ 2 / m))) = -B₁ ^ 2 / (6 * ((n : ℝ) ^ 2 / m)) by ring]
    · push Not at hcmp
      have h3 : 4.5 * A ≤ 0.025 * B₁ := by nlinarith only [hB₁_lb, hA_pos, hr_ge]
      linarith only [hq_ge hcmp.le, hcmp, h3]
  have h_first_exp : mgfPeakSum p n θ - n + θ * (n - c_u) + θ * τ ≤ -4.5 * A := by
    linarith only [h1_exp, h_quad_le,
      show 1.5 * ((n : ℝ) ^ 2 / m) * θ ^ 2 - B₁ * θ =
        -0.12 * θ * (n : ℝ) ^ 2 * γ_k ^ 2 / m + 1.5 * θ ^ 2 * (n : ℝ) ^ 2 / m +
          0.01 * θ * ((n : ℝ) / m) + θ * τ by dsimp [B₁]; ring]
  have h_rpow : Real.exp (-4.5 * A) = ((k : ℝ) + 2 / δ) ^ (-4.5 : ℝ) := by
    rw [Real.rpow_def_of_pos (by positivity)]; congr 1; dsimp [A]; ring
  refine h_event ▸
    hchernoff.trans (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (Real.exp_pos _).le)
  · rw [← h_rpow]; exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h_first_exp) (by norm_num)
  · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h_sec_exp) (Real.sqrt_nonneg _)

/-! ### Theorem 2: Error Probabilities and Adaptive Sample Complexity -/

private lemma abcEpochSamples_mono {c₀ δ : ℝ} (hδ0 : 0 < δ) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    abcEpochSamples c₀ δ k₁ ≤ abcEpochSamples c₀ δ k₂ := by
  rw [abcEpochSamples_def, abcEpochSamples_def]; refine Nat.ceil_mono ?_
  rcases Nat.eq_zero_or_pos k₁ with rfl | hk1
  · simp only [CharP.cast_eq_zero]
    rw [zero_pow (by norm_num), mul_zero, zero_mul]
    rcases Nat.eq_zero_or_pos k₂ with rfl | hk2
    · simp
    · have : 1 ≤ (k₂ : ℝ) + 2 / δ := by
        have : (1 : ℝ) ≤ k₂ := by exact_mod_cast hk2
        linarith only [this, show (0 : ℝ) < 2 / δ by positivity]
      exact mul_nonneg (by positivity) (Real.log_nonneg this)
  · have harg1 : 1 ≤ (k₁ : ℝ) + 2 / δ := by
      have : (1 : ℝ) ≤ k₁ := by exact_mod_cast hk1
      linarith only [this, show (0 : ℝ) < 2 / δ by positivity]
    have hlog_le := Real.log_le_log (by linarith) (by gcongr : (k₁ : ℝ) + 2 / δ ≤ k₂ + 2 / δ)
    have hlog_nn := Real.log_nonneg harg1
    gcongr

private lemma abc_first_tail_le {c₀ δ : ℝ} (hc₀ : 28212 ≤ c₀) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    (abcEpochSamples c₀ δ 1 : ℝ) ^ (0.5 : ℝ) *
        Real.exp (-0.25 * (abcEpochSamples c₀ δ 1 : ℝ)) ≤
      δ / 1024 := by
  let n₁ := abcEpochSamples c₀ δ 1
  have hn₁_ge : 180 ≤ n₁ := (abcEpochSamples_bounds hc₀ hδ0 hδ1 (k := 1) le_rfl).1
  have hn₁_pos : (0 : ℝ) < n₁ := by positivity
  have h1 : (n₁ : ℝ) ^ (0.5 : ℝ) * Real.exp (-0.125 * (n₁ : ℝ)) ≤ 1 := by
    have hrpow : (n₁ : ℝ) ^ (0.5 : ℝ) ≤ (n₁ : ℝ) :=
      (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n₁))
        (by norm_num : (0.5 : ℝ) ≤ 1)).trans_eq (Real.rpow_one _)
    have hexp := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ 0.125 * (n₁ : ℝ)) 3
    have hsum : ∑ i ∈ Finset.range 3, (0.125 * (n₁ : ℝ)) ^ i / (i.factorial : ℝ) =
        1 + 0.125 * (n₁ : ℝ) + (0.125 * (n₁ : ℝ)) ^ 2 / 2 := by
      simp [Finset.sum_range_succ, Nat.factorial]
    rw [hsum] at hexp
    have hlb : (n₁ : ℝ) ^ 2 / 128 ≤ Real.exp (0.125 * (n₁ : ℝ)) := by nlinarith only [hexp]
    have hinv : Real.exp (-0.125 * (n₁ : ℝ)) ≤ 128 / (n₁ : ℝ) ^ 2 := by
      rw [show (-0.125 : ℝ) * (n₁ : ℝ) = -(0.125 * (n₁ : ℝ)) by ring, Real.exp_neg]
      exact (inv_anti₀ (by positivity) hlb).trans_eq (by ring)
    calc (n₁ : ℝ) ^ (0.5 : ℝ) * Real.exp (-0.125 * (n₁ : ℝ))
        ≤ (n₁ : ℝ) * (128 / (n₁ : ℝ) ^ 2) :=
          mul_le_mul hrpow hinv (Real.exp_nonneg _) hn₁_pos.le
      _ = 128 / (n₁ : ℝ) := by field_simp
      _ ≤ 1 := by rw [div_le_one hn₁_pos]; exact_mod_cast (by omega : 128 ≤ n₁)
  have h2 : Real.exp (-0.125 * (n₁ : ℝ)) ≤ δ / 1024 := by
    have hsqc : 167.9 ≤ Real.sqrt c₀ := by rw [Real.le_sqrt' (by norm_num)]; linarith
    have hlog : Real.log (2 / δ) ≤ Real.log ((1 : ℝ) + 2 / δ) :=
      Real.log_le_log (by positivity) (by linarith)
    have hlog_nn : 0 ≤ Real.log (2 / δ) := Real.log_nonneg (by rw [le_div_iff₀ hδ0]; linarith)
    have hceil : Real.sqrt c₀ * Real.log ((1 : ℝ) + 2 / δ) ≤ n₁ := by
      dsimp [n₁]; rw [abcEpochSamples_def]
      have hc := Nat.le_ceil
        (Real.sqrt c₀ * ((1 : ℕ) : ℝ) ^ 3 * Real.log (((1 : ℕ) : ℝ) + 2 / δ))
      simpa using hc
    have hn₁_lb : 167.9 * Real.log (2 / δ) ≤ (n₁ : ℝ) := by
      nlinarith only [hsqc, hlog, hlog_nn, hceil]
    calc Real.exp (-0.125 * (n₁ : ℝ))
        ≤ Real.exp (-(10 : ℕ) * Real.log (2 / δ)) :=
          Real.exp_le_exp.mpr (by push_cast; nlinarith only [hn₁_lb, hlog_nn])
      _ = (δ / 2) ^ 10 := by
          rw [show (-(10 : ℕ) : ℝ) * Real.log (2 / δ) = Real.log (δ / 2) * ((10 : ℕ) : ℝ) by
            rw [show δ / 2 = (2 / δ)⁻¹ by rw [inv_div], Real.log_inv]; ring,
            ← Real.rpow_def_of_pos (by positivity : 0 < δ / 2), Real.rpow_natCast]
      _ = δ * δ ^ 9 / 1024 := by ring
      _ ≤ δ * 1 / 1024 := by
          have : δ ^ 9 ≤ 1 := pow_le_one₀ hδ0.le hδ1.le
          nlinarith only [this, hδ0]
      _ = δ / 1024 := by ring
  calc (n₁ : ℝ) ^ (0.5 : ℝ) * Real.exp (-0.25 * (n₁ : ℝ))
      = ((n₁ : ℝ) ^ (0.5 : ℝ) * Real.exp (-0.125 * (n₁ : ℝ))) * Real.exp (-0.125 * (n₁ : ℝ)) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    _ ≤ 1 * (δ / 1024) := mul_le_mul h1 h2 (Real.exp_nonneg _) (by positivity)
    _ = δ / 1024 := one_mul _

private lemma abc_k0_spec {L : ℝ≥0} {ε : ℝ} (hε0 : 0 < ε) {μ : Measure ℝ}
    (hμ : μ ∈ continuousAltSet L ε) :
    let γ := tvDist μ continuousUniformMeasure
    let k₀ := Nat.ceil (572 / γ ^ 2)
    0 < γ ∧ γ ≤ 2 ∧ 572 / γ ^ 2 ≤ (k₀ : ℝ) ∧ 143 ≤ k₀ ∧ 1 ≤ k₀ ∧
      (k₀ : ℝ) ≤ 576 / γ ^ 2 ∧ k₀ ≤ abcMaxEpoch ε := by
  have hμ' := mem_continuousAltSet_iff.mp hμ
  rcases hμ' with ⟨⟨f, hf, hμ_eq⟩, hεγ⟩
  set γ := tvDist μ continuousUniformMeasure
  have hγ_le2 : γ ≤ 2 := by dsimp [γ]; rw [hμ_eq]; exact tvDist_continuous_le_two hf
  have hγ_pos : 0 < γ := lt_trans hε0 hεγ
  let k₀ : ℕ := Nat.ceil (572 / γ ^ 2)
  have hk₀_ge : 572 / γ ^ 2 ≤ (k₀ : ℝ) := Nat.le_ceil _
  have hk₀_143 : 143 ≤ k₀ := by
    have : (143 : ℝ) ≤ 572 / γ ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos hγ_pos)]; nlinarith only [hγ_pos, hγ_le2]
    exact_mod_cast this.trans hk₀_ge
  have hk₀_lt : (k₀ : ℝ) < 572 / γ ^ 2 + 1 := Nat.ceil_lt_add_one (by positivity)
  have hk₀_le : (k₀ : ℝ) ≤ 576 / γ ^ 2 := by
    have h1 : (1 : ℝ) ≤ 4 / γ ^ 2 := by
      rw [one_le_div (sq_pos_of_pos hγ_pos)]; nlinarith only [hγ_pos, hγ_le2]
    linarith only [hk₀_lt, h1, show 576 / γ ^ 2 = 572 / γ ^ 2 + 4 / γ ^ 2 by ring]
  have hk₀_κ : k₀ ≤ abcMaxEpoch ε := by
    rw [abcMaxEpoch_def, Nat.le_floor_iff (by positivity)]
    have h1 : 572 / γ ^ 2 < 572 / ε ^ 2 :=
      div_lt_div_of_pos_left (by norm_num) (sq_pos_of_pos hε0) (by nlinarith only [hε0, hεγ])
    have h2 : (1 : ℝ) < 4 / ε ^ 2 := by
      rw [one_lt_div (sq_pos_of_pos hε0)]; nlinarith only [hε0, hεγ, hγ_le2]
    linarith only [hk₀_lt, h1, h2, show 576 / ε ^ 2 = 572 / ε ^ 2 + 4 / ε ^ 2 by ring]
  exact ⟨hγ_pos, hγ_le2, hk₀_ge, hk₀_143, by omega, hk₀_le, hk₀_κ⟩

/-- **Theorem 2 (Type I error):** ABC controls false alarm probability below `δ` for all
`c₀ ≥ 28212` and `δ ∈ (0, 1)`. -/
theorem abc_false_alarm_le {c₀ ε δ : ℝ} (hc₀ : 28212 ≤ c₀) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    (continuousStreamMeasure continuousUniformMeasure).real
      {ω | abcDecision c₀ ε δ ω = true} ≤ δ := by
  let κ := abcMaxEpoch ε; let P := continuousStreamMeasure continuousUniformMeasure
  have hset : {ω | abcDecision c₀ ε δ ω = true} =
      ⋃ k ∈ Finset.Icc 1 κ, {ω | abcRejectsAt c₀ δ k ω} := by
    ext ω
    simp only [mem_ofPred_eq, abcDecision_eq_true_iff, mem_iUnion, Finset.mem_Icc, exists_prop, κ]
  rw [hset]
  have hunion : P.real (⋃ k ∈ Finset.Icc 1 κ, {ω | abcRejectsAt c₀ δ k ω}) ≤
      ∑ k ∈ Finset.Icc 1 κ, P.real {ω | abcRejectsAt c₀ δ k ω} :=
    measureReal_biUnion_finset_le _ _
  by_cases hκ : κ = 0
  · have hzero : P.real (⋃ k ∈ Finset.Icc 1 κ, {ω | abcRejectsAt c₀ δ k ω}) = 0 := by
      rw [hκ]; simp
    linarith only [hzero, hδ0]
  · have hsum_ub : ∑ k ∈ Finset.Icc 1 κ, P.real {ω | abcRejectsAt c₀ δ k ω} ≤
        2 * (∑ k ∈ Finset.Icc 1 κ, 2 * ((k : ℝ) + 2 / δ) ^ (-3 : ℝ) +
          2 * ∑ k ∈ Finset.Icc 1 κ,
            (abcEpochSamples c₀ δ k : ℝ) ^ (0.5 : ℝ) *
              Real.exp (-0.25 * (abcEpochSamples c₀ δ k : ℝ))) := by
      calc ∑ k ∈ Finset.Icc 1 κ, P.real {ω | abcRejectsAt c₀ δ k ω}
          ≤ ∑ k ∈ Finset.Icc 1 κ, (2 * (2 * ((k : ℝ) + 2 / δ) ^ (-3 : ℝ) +
              2 * (abcEpochSamples c₀ δ k : ℝ) ^ (0.5 : ℝ) *
                Real.exp (-0.25 * (abcEpochSamples c₀ δ k : ℝ)))) := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
            have hn_ge := (abcEpochSamples_bounds hc₀ hδ0 hδ1 hk1).1
            have he_le := exp_one_div_twelve_mul_le_two (n := abcEpochSamples c₀ δ k) (by omega)
            have hsqrt_le := sqrt_pi_mul_div_two_le (abcEpochSamples c₀ δ k)
            have hinner : 2 * ((k : ℝ) + 2 / δ) ^ (-3 : ℝ) +
                Real.sqrt (Real.pi * (abcEpochSamples c₀ δ k : ℝ) / 2) *
                  Real.exp (-0.25 * (abcEpochSamples c₀ δ k : ℝ)) ≤
                2 * ((k : ℝ) + 2 / δ) ^ (-3 : ℝ) +
                  2 * (abcEpochSamples c₀ δ k : ℝ) ^ (0.5 : ℝ) *
                    Real.exp (-0.25 * (abcEpochSamples c₀ δ k : ℝ)) := by gcongr
            exact (abc_epoch_false_alarm_le hc₀ hδ0 hδ1 hk1).trans
              (mul_le_mul he_le hinner (by positivity) (by norm_num))
        _ = _ := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib]; congr 2
            simp_rw [mul_assoc, ← Finset.mul_sum]
    have hsum1 : ∑ k ∈ Finset.Icc 1 κ, 2 * ((k : ℝ) + 2 / δ) ^ (-3 : ℝ) ≤ δ / 4 := by
      rw [← Finset.mul_sum]
      have hcube := sum_inv_add_cube_le κ (a := 2 / δ) (by rw [le_div_iff₀ hδ0]; linarith)
      have h1 : 1 / (2 * (2 / δ) ^ 2) = δ ^ 2 / 8 := by field_simp; ring
      nlinarith only [hcube, h1, hδ0, hδ1]
    have hsum2 : ∑ k ∈ Finset.Icc 1 κ, (abcEpochSamples c₀ δ k : ℝ) ^ (0.5 : ℝ) *
          Real.exp (-0.25 * (abcEpochSamples c₀ δ k : ℝ)) ≤ 9 * δ / 1024 := by
      have hcomp := sum_comp_le_sum_Icc_of_strictMono
        (f := abcEpochSamples c₀ δ)
        (g := fun n : ℕ ↦ (n : ℝ) ^ (0.5 : ℝ) * Real.exp (-0.25 * (n : ℝ)))
        (k₀ := 1) (N := κ) (fun k hk ↦ (abcEpochSamples_bounds hc₀ hδ0 hδ1 hk).2.1)
        (fun n ↦ mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _) (Real.exp_nonneg _))
      have htail := sum_rpow_exp_neg_quarter_le (p := 0.5) (by norm_num) (by norm_num)
        (n₀ := abcEpochSamples c₀ δ 1)
        (by have := (abcEpochSamples_bounds hc₀ hδ0 hδ1 (k := 1) le_rfl).1; omega)
        (abcEpochSamples c₀ δ κ)
      linarith only [hcomp, htail, abc_first_tail_le hc₀ hδ0 hδ1]
    dsimp only [P] at hunion hsum_ub
    linarith only [hunion, hsum_ub, hsum1, hsum2, hδ0]

/-- **Theorem 2 (Type II error):** under the sharp repair `c₀ ≥ max 28212 (2 * L)`, ABC controls
missed-detection probability below `δ` uniformly over `μ ∈ continuousAltSet L ε`. -/
theorem abc_miss_detection_le {L : ℝ≥0} {c₀ ε δ : ℝ}
    (hc₀ : max 28212 (2 * (L : ℝ)) ≤ c₀) (hε0 : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {μ : Measure ℝ} (hμ : μ ∈ continuousAltSet L ε) :
    (continuousStreamMeasure μ).real {ω | abcDecision c₀ ε δ ω = false} ≤ δ := by
  have hprob : IsProbabilityMeasure μ := by
    rcases (mem_continuousAltSet_iff.mp hμ).1 with ⟨f, hf, rfl⟩
    exact isProbabilityMeasure_densityMeasureOnUnit hf
  have hc₀_28 : 28212 ≤ c₀ := (le_max_left _ _).trans hc₀
  set γ := tvDist μ continuousUniformMeasure
  let k₀ := Nat.ceil (572 / γ ^ 2)
  obtain ⟨_, _, hk₀_ge, hk₀_143, hk₀_ge1, _, hk₀_κ⟩ := abc_k0_spec hε0 hμ
  have hsub : {ω | abcDecision c₀ ε δ ω = false} ⊆ {ω | ¬ abcRejectsAt c₀ δ k₀ ω} := by
    intro ω hω hrej; rw [mem_ofPred_eq] at hω
    have htrue : abcDecision c₀ ε δ ω = true :=
      abcDecision_eq_true_iff.mpr ⟨k₀, Finset.mem_Icc.mpr ⟨hk₀_ge1, hk₀_κ⟩, hrej⟩
    rw [hω] at htrue; exact Bool.false_ne_true htrue
  have hepoch := abc_epoch_miss_detection_le hc₀ hε0 hδ0 hδ1 hμ hk₀_ge1 hk₀_ge
  let n := abcEpochSamples c₀ δ k₀
  have hn_bounds := abcEpochSamples_bounds hc₀_28 hδ0 hδ1 hk₀_ge1
  have he_le := exp_one_div_twelve_mul_le_two (n := n) (Nat.le_trans (by norm_num) hn_bounds.1)
  have hterm1 : ((k₀ : ℝ) + 2 / δ) ^ (-4.5 : ℝ) ≤ δ / 8 := by
    have hx_ge : 2 / δ ≤ (k₀ : ℝ) + 2 / δ := by linarith [show (0 : ℝ) ≤ k₀ by positivity]
    have hx_gt2 : 2 < (k₀ : ℝ) + 2 / δ := by
      have : 2 < 2 / δ := by rw [lt_div_iff₀ hδ0]; linarith
      linarith
    have hrpow : ((k₀ : ℝ) + 2 / δ) ^ (-4.5 : ℝ) ≤ ((k₀ : ℝ) + 2 / δ) ^ (-3 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have hpow3 : ((k₀ : ℝ) + 2 / δ) ^ (-3 : ℝ) ≤ (2 / δ) ^ (-3 : ℝ) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hx_ge (by norm_num)
    have hval : (2 / δ) ^ (-3 : ℝ) = δ ^ 3 / 8 := by
      rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by positivity),
        Real.rpow_natCast]; field_simp; ring
    have hδ3 : δ ^ 3 ≤ δ := by nlinarith only [sq_nonneg δ, hδ0, hδ1]
    linarith only [hrpow, hpow3, hval, hδ3]
  have hterm2 : Real.sqrt (Real.pi * (n : ℝ) / 2) * Real.exp (-0.25 * (n : ℝ)) ≤ 2 * δ / 1024 := by
    have hn1_ge8 : 8 ≤ abcEpochSamples c₀ δ 1 := by
      have := (abcEpochSamples_bounds hc₀_28 hδ0 hδ1 (k := 1) le_rfl).1; omega
    have hn_ge8 : 8 ≤ n := Nat.le_trans (by norm_num) hn_bounds.1
    have hanti := rpow_exp_neg_quarter_antitone (p := 0.5) (by norm_num)
      (Set.mem_Ici.mpr (by exact_mod_cast hn1_ge8))
      (Set.mem_Ici.mpr (by exact_mod_cast hn_ge8))
      (show (abcEpochSamples c₀ δ 1 : ℝ) ≤ n from
        Nat.cast_le.mpr (abcEpochSamples_mono hδ0 hk₀_ge1))
    have h1 : (n : ℝ) ^ (0.5 : ℝ) * Real.exp (-0.25 * (n : ℝ)) ≤ δ / 1024 :=
      hanti.trans (abc_first_tail_le hc₀_28 hδ0 hδ1)
    have hmul := mul_le_mul (sqrt_pi_mul_div_two_le n) (le_refl (Real.exp (-0.25 * (n : ℝ))))
      (Real.exp_nonneg _) (by positivity)
    nlinarith only [hmul, h1]
  have hprod := mul_le_mul he_le (by linarith only [hterm1, hterm2] :
    2 * ((k₀ : ℝ) + 2 / δ) ^ (-4.5 : ℝ) +
      Real.sqrt (Real.pi * (n : ℝ) / 2) * Real.exp (-0.25 * (n : ℝ)) ≤ δ / 4 + 2 * δ / 1024)
    (by positivity) (by norm_num)
  have hm_le := measureReal_mono (μ := continuousStreamMeasure μ) hsub
  have hepoch' : (continuousStreamMeasure μ).real {ω | ¬ abcRejectsAt c₀ δ k₀ ω} ≤
      Real.exp (1 / (12 * (n : ℝ))) * (2 * ((k₀ : ℝ) + 2 / δ) ^ (-4.5 : ℝ) +
        Real.sqrt (Real.pi * (n : ℝ) / 2) * Real.exp (-0.25 * (n : ℝ))) := hepoch
  linarith only [hm_le, hepoch', hprod, hδ0]

private lemma log_add_two_div_le_mul_log {x t δ : ℝ} (hx_pos : 0 < x)
    (hx_ub : x ≤ 576 / t ^ 2) (ht0 : 0 < t) (ht2 : t ≤ 2) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    Real.log (x + 2 / δ) ≤ 18 * Real.log (1 / t + 1 / δ) := by
  let X : ℝ := 1 / t + 1 / δ
  have hX_ge : (3 / 2 : ℝ) ≤ X := by
    have h1 : (1 / 2 : ℝ) ≤ 1 / t := (div_le_div_iff₀ (by norm_num) ht0).mpr (by linarith)
    have h2 : (1 : ℝ) ≤ 1 / δ := (one_le_div hδ0).mpr hδ1.le
    dsimp [X]; linarith only [h1, h2]
  have htX : 1 / t ≤ X := by dsimp [X]; linarith [show (0 : ℝ) < 1 / δ by positivity]
  have hδX : 1 / δ ≤ X := by dsimp [X]; linarith [show (0 : ℝ) < 1 / t by positivity]
  have hpow16 : (578 : ℝ) ≤ X ^ 16 :=
    (by norm_num : (578 : ℝ) ≤ (3 / 2 : ℝ) ^ 16).trans (pow_le_pow_left₀ (by norm_num) hX_ge 16)
  have hbound : x + 2 / δ ≤ X ^ 18 := by
    have h576 : 576 / t ^ 2 ≤ 576 * X ^ 2 := by
      rw [show 576 / t ^ 2 = 576 * (1 / t) ^ 2 by ring]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) htX 2) (by norm_num)
    have h2δ : 2 / δ ≤ 2 * X ^ 2 := by
      have : 1 / δ ≤ X ^ 2 := hδX.trans (by nlinarith only [hX_ge])
      linarith only [this, show 2 / δ = 2 * (1 / δ) by ring]
    calc x + 2 / δ ≤ 576 * X ^ 2 + 2 * X ^ 2 := by linarith only [hx_ub, h576, h2δ]
      _ = 578 * X ^ 2 := by ring
      _ ≤ X ^ 16 * X ^ 2 := mul_le_mul_of_nonneg_right hpow16 (sq_nonneg _)
      _ = X ^ 18 := by ring
  calc Real.log (x + 2 / δ) ≤ Real.log (X ^ 18) := Real.log_le_log (by positivity) hbound
    _ = 18 * Real.log X := by rw [Real.log_pow]; norm_num

private lemma one_le_three_mul_log {t δ : ℝ} (ht0 : 0 < t) (ht2 : t ≤ 2) (hδ0 : 0 < δ)
    (hδ1 : δ < 1) : 1 ≤ 3 * Real.log (1 / t + 1 / δ) := by
  have hX_ge : (3 / 2 : ℝ) ≤ 1 / t + 1 / δ := by
    have h1 : (1 / 2 : ℝ) ≤ 1 / t := (div_le_div_iff₀ (by norm_num) ht0).mpr (by linarith)
    have h2 : (1 : ℝ) ≤ 1 / δ := (one_le_div hδ0).mpr hδ1.le
    linarith only [h1, h2]
  have hlog : 1 ≤ Real.log ((3 / 2 : ℝ) ^ 3) :=
    (Real.le_log_iff_exp_le (by norm_num)).mpr
      (by linarith only [Real.exp_one_lt_d9, show (3 : ℝ) ≤ (3 / 2 : ℝ) ^ 3 by norm_num])
  rw [Real.log_pow] at hlog
  linarith only [hlog, Real.log_le_log (by norm_num) hX_ge]

/-- **Theorem 2 (`H₀` sample complexity):** expected sample complexity under `H₀` is at most
`3.5e9 * √c₀ * ε⁻⁶ * log(1/ε + 1/δ)`. -/
theorem abc_expected_samples_h0 {c₀ ε δ : ℝ} (hc₀ : 28212 ≤ c₀) (hε0 : 0 < ε) (hε2 : ε ≤ 2)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∫ ω, (abcSampleCount c₀ ε δ ω : ℝ) ∂(continuousStreamMeasure continuousUniformMeasure) ≤
      3500000000 * Real.sqrt c₀ * (1 / ε ^ 6) * Real.log (1 / ε + 1 / δ) := by
  let κ := abcMaxEpoch ε
  have hκ_pos : 1 ≤ κ := by
    dsimp [κ]; rw [abcMaxEpoch_def, Nat.one_le_floor_iff, one_le_div (sq_pos_of_pos hε0)]
    nlinarith only [hε0, hε2]
  have hκ_le : (κ : ℝ) ≤ 576 / ε ^ 2 := by
    dsimp [κ]; rw [abcMaxEpoch_def]; exact Nat.floor_le (by positivity)
  have hpt : ∀ ω : ℕ → ℝ, (abcSampleCount c₀ ε δ ω : ℝ) ≤ (abcEpochSamples c₀ δ κ : ℝ) := fun ω ↦ by
    rw [abcSampleCount_def]; split_ifs with h
    · exact_mod_cast abcEpochSamples_mono hδ0 h
    · exact le_rfl
  have hint : Integrable (fun ω ↦ (abcSampleCount c₀ ε δ ω : ℝ))
      (continuousStreamMeasure continuousUniformMeasure) :=
    Integrable.of_bound
      ((measurable_from_top.comp (measurable_abcSampleCount c₀ ε δ)).aestronglyMeasurable)
      (abcEpochSamples c₀ δ κ : ℝ) (ae_of_all _ fun ω ↦ by
        rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]; exact hpt ω)
  have hint_le : ∫ ω, (abcSampleCount c₀ ε δ ω : ℝ)
      ∂(continuousStreamMeasure continuousUniformMeasure) ≤ (abcEpochSamples c₀ δ κ : ℝ) :=
    (integral_mono hint (integrable_const _) hpt).trans_eq (by simp)
  have hn_ub := abcEpochSamples_ub hc₀ hδ0 hδ1 hκ_pos
  have hlog_le := log_add_two_div_le_mul_log (by exact_mod_cast hκ_pos) hκ_le hε0 hε2 hδ0 hδ1
  have hκ3 : (κ : ℝ) ^ 3 ≤ 576 ^ 3 * (1 / ε ^ 6) :=
    (pow_le_pow_left₀ (Nat.cast_nonneg _) hκ_le 3).trans_eq (by ring)
  have hlog_nn : 0 ≤ Real.log ((κ : ℝ) + 2 / δ) :=
    (log_add_two_div_gt_one hδ0 hδ1 hκ_pos).le.trans' (by norm_num)
  have hprod : 1.006 * Real.sqrt c₀ * (κ : ℝ) ^ 3 * Real.log ((κ : ℝ) + 2 / δ) ≤
      1.006 * 576 ^ 3 * 18 * Real.sqrt c₀ * (1 / ε ^ 6) * Real.log (1 / ε + 1 / δ) := by
    calc 1.006 * Real.sqrt c₀ * (κ : ℝ) ^ 3 * Real.log ((κ : ℝ) + 2 / δ)
        ≤ 1.006 * Real.sqrt c₀ * (576 ^ 3 * (1 / ε ^ 6)) * (18 * Real.log (1 / ε + 1 / δ)) := by
          gcongr
      _ = _ := by ring
  have hlog1 := one_le_three_mul_log hε0 hε2 hδ0 hδ1
  have hnonneg : 0 ≤ Real.sqrt c₀ * (1 / ε ^ 6) * Real.log (1 / ε + 1 / δ) :=
    mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (by positivity)) (by linarith only [hlog1])
  linarith only [hint_le, hn_ub, hprod,
    mul_le_mul_of_nonneg_right (by norm_num : (1.006 * 576 ^ 3 * 18 : ℝ) ≤ 3500000000) hnonneg]

/-- **Theorem 2 (`H₁` sample complexity):** under the sharp repair `c₀ ≥ max 28212 (2 * L)`,
expected sample complexity under any `μ ∈ continuousAltSet L ε` at distance
`γ = tvDist μ continuousUniformMeasure` is at most `3.5e9 * √c₀ * γ⁻⁶ * log(1/γ + 1/δ)`. -/
theorem abc_expected_samples_h1 {L : ℝ≥0} {c₀ ε δ : ℝ}
    (hc₀ : max 28212 (2 * (L : ℝ)) ≤ c₀) (hε0 : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {μ : Measure ℝ} (hμ : μ ∈ continuousAltSet L ε) :
    ∫ ω, (abcSampleCount c₀ ε δ ω : ℝ) ∂(continuousStreamMeasure μ) ≤
      3500000000 * Real.sqrt c₀ * (1 / (tvDist μ continuousUniformMeasure) ^ 6) *
        Real.log (1 / tvDist μ continuousUniformMeasure + 1 / δ) := by
  have hμ' := mem_continuousAltSet_iff.mp hμ
  rcases hμ' with ⟨⟨f, hf, hμ_eq⟩, _⟩
  have hprob : IsProbabilityMeasure μ := by
    rw [hμ_eq]; exact isProbabilityMeasure_densityMeasureOnUnit hf
  have hc₀_28 : 28212 ≤ c₀ := (le_max_left _ _).trans hc₀
  set γ := tvDist μ continuousUniformMeasure
  let κ := abcMaxEpoch ε; let k₀ := Nat.ceil (572 / γ ^ 2)
  obtain ⟨hγ_pos, hγ_le2, hk₀_ge, hk₀_143, hk₀_ge1, hk₀_le, hk₀_κ⟩ := abc_k0_spec hε0 hμ
  let P := continuousStreamMeasure μ
  have hpt : ∀ ω : ℕ → ℝ, (abcSampleCount c₀ ε δ ω : ℝ) ≤
      (abcEpochSamples c₀ δ k₀ : ℝ) +
        ∑ k ∈ Finset.Icc k₀ κ, (abcEpochSamples c₀ δ (k + 1) : ℝ) *
          ({ω' | ¬ abcRejectsAt c₀ δ k ω'}.indicator (fun _ ↦ (1 : ℝ)) ω) := fun ω ↦ by
    have hsum_nn : ∀ k ∈ Finset.Icc k₀ κ, 0 ≤ (abcEpochSamples c₀ δ (k + 1) : ℝ) *
        ({ω' | ¬ abcRejectsAt c₀ δ k ω'}.indicator (fun _ ↦ (1 : ℝ)) ω) := fun k _ ↦
      mul_nonneg (Nat.cast_nonneg _) (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω)
    rw [abcSampleCount_def]; split_ifs with hstop
    · by_cases hle_k₀ : abcStopEpoch c₀ ε δ ω ≤ k₀
      · have h1 : (abcEpochSamples c₀ δ (abcStopEpoch c₀ ε δ ω) : ℝ) ≤ abcEpochSamples c₀ δ k₀ := by
          exact_mod_cast abcEpochSamples_mono hδ0 hle_k₀
        linarith only [h1, Finset.sum_nonneg hsum_nn]
      · push Not at hle_k₀
        let k_prev := abcStopEpoch c₀ ε δ ω - 1
        have hk_mem : k_prev ∈ Finset.Icc k₀ κ := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        have hk_ge1 : 1 ≤ k_prev := by have : 1 ≤ k₀ := hk₀_ge1; omega
        have hk_leκ : k_prev ≤ abcMaxEpoch ε := by dsimp [k_prev, κ]; omega
        have hnot : ¬ abcRejectsAt c₀ δ k_prev ω := fun hrej ↦ by
          have hle := abcStopEpoch_le_of_rejectsAt (ε := ε) hk_ge1 hk_leκ hrej
          dsimp [k_prev] at hle; omega
        have hsingle := Finset.single_le_sum hsum_nn hk_mem
        rw [indicator_of_mem hnot, mul_one,
          show k_prev + 1 = abcStopEpoch c₀ ε δ ω by omega] at hsingle
        linarith only [hsingle, show (0 : ℝ) ≤ abcEpochSamples c₀ δ k₀ from Nat.cast_nonneg _]
    · have hk_mem : κ ∈ Finset.Icc k₀ κ := Finset.mem_Icc.mpr ⟨hk₀_κ, le_rfl⟩
      have hnot : ¬ abcRejectsAt c₀ δ κ ω := fun hrej ↦
        hstop (abcStopEpoch_le_of_rejectsAt (by omega) le_rfl hrej)
      have hsingle := Finset.single_le_sum hsum_nn hk_mem
      rw [indicator_of_mem hnot, mul_one] at hsingle
      have hmono_κ : (abcEpochSamples c₀ δ κ : ℝ) ≤ abcEpochSamples c₀ δ (κ + 1) := by
        exact_mod_cast abcEpochSamples_mono hδ0 (Nat.le_succ κ)
      linarith only [hsingle, hmono_κ,
        show (0 : ℝ) ≤ abcEpochSamples c₀ δ k₀ from Nat.cast_nonneg _]
  have hint_lhs : Integrable (fun ω ↦ (abcSampleCount c₀ ε δ ω : ℝ)) P :=
    Integrable.of_bound
      ((measurable_from_top.comp (measurable_abcSampleCount c₀ ε δ)).aestronglyMeasurable)
      (abcEpochSamples c₀ δ κ : ℝ) (ae_of_all _ fun ω ↦ by
        rw [Real.norm_of_nonneg (Nat.cast_nonneg _), abcSampleCount_def]
        split_ifs with h
        · exact_mod_cast abcEpochSamples_mono hδ0 h
        · exact le_rfl)
  have hint_term : ∀ k ∈ Finset.Icc k₀ κ,
      Integrable (fun ω ↦ (abcEpochSamples c₀ δ (k + 1) : ℝ) *
        ({ω' | ¬ abcRejectsAt c₀ δ k ω'}.indicator (fun _ ↦ (1 : ℝ)) ω)) P := fun k _ ↦
    ((integrable_indicator_iff (measurable_abcRejectsAt c₀ δ k).compl).mpr
      (integrableOn_const (hs := measure_ne_top P _))).const_mul _
  have hint_le : ∫ ω, (abcSampleCount c₀ ε δ ω : ℝ) ∂P ≤
      (abcEpochSamples c₀ δ k₀ : ℝ) +
        ∑ k ∈ Finset.Icc k₀ κ, (abcEpochSamples c₀ δ (k + 1) : ℝ) *
          P.real {ω | ¬ abcRejectsAt c₀ δ k ω} := by
    have hint_rhs : Integrable (fun ω ↦ (abcEpochSamples c₀ δ k₀ : ℝ) +
        ∑ k ∈ Finset.Icc k₀ κ, (abcEpochSamples c₀ δ (k + 1) : ℝ) *
          ({ω' | ¬ abcRejectsAt c₀ δ k ω'}.indicator (fun _ ↦ (1 : ℝ)) ω)) P :=
      (integrable_const _).add (integrable_finsetSum _ hint_term)
    refine (integral_mono hint_lhs hint_rhs hpt).trans_eq ?_
    rw [integral_add (integrable_const _) (integrable_finsetSum _ hint_term), integral_const,
      smul_eq_mul, probReal_univ, one_mul, integral_finsetSum _ hint_term]
    congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_const_mul]; congr 1
    exact integral_indicator_one (measurable_abcRejectsAt c₀ δ k).compl
  have hlog_nn0 : 0 ≤ Real.log ((k₀ : ℝ) + 2 / δ) :=
    (log_add_two_div_gt_one hδ0 hδ1 hk₀_ge1).le.trans' (by norm_num)
  have hterm0 : (abcEpochSamples c₀ δ k₀ : ℝ) ≤
      1.006 * 576 ^ 3 * 18 * Real.sqrt c₀ * (1 / γ ^ 6) * Real.log (1 / γ + 1 / δ) := by
    have hn_ub := abcEpochSamples_ub hc₀_28 hδ0 hδ1 hk₀_ge1
    have hlog := log_add_two_div_le_mul_log (by exact_mod_cast hk₀_ge1)
      hk₀_le hγ_pos hγ_le2 hδ0 hδ1
    have hk3 : (k₀ : ℝ) ^ 3 ≤ 576 ^ 3 * (1 / γ ^ 6) :=
      (pow_le_pow_left₀ (Nat.cast_nonneg _) hk₀_le 3).trans_eq (by ring)
    calc (abcEpochSamples c₀ δ k₀ : ℝ)
        ≤ 1.006 * Real.sqrt c₀ * (k₀ : ℝ) ^ 3 * Real.log ((k₀ : ℝ) + 2 / δ) := hn_ub
      _ ≤ 1.006 * Real.sqrt c₀ * (576 ^ 3 * (1 / γ ^ 6)) * (18 * Real.log (1 / γ + 1 / δ)) := by
          gcongr
      _ = _ := by ring
  have htail_sum : ∑ k ∈ Finset.Icc k₀ κ, (abcEpochSamples c₀ δ (k + 1) : ℝ) *
      P.real {ω | ¬ abcRejectsAt c₀ δ k ω} ≤
      57 * Real.sqrt c₀ * ∑ k ∈ Finset.Icc k₀ κ,
          Real.log ((k : ℝ) + 2 / δ) / ((k : ℝ) + 2 / δ) ^ (1.5 : ℝ) +
        56 * ∑ k ∈ Finset.Icc k₀ κ,
          (abcEpochSamples c₀ δ k : ℝ) ^ (1.5 : ℝ) *
            Real.exp (-0.25 * (abcEpochSamples c₀ δ k : ℝ)) := by
    have hle : ∀ k ∈ Finset.Icc k₀ κ,
        (abcEpochSamples c₀ δ (k + 1) : ℝ) * P.real {ω | ¬ abcRejectsAt c₀ δ k ω} ≤
          57 * Real.sqrt c₀ * (Real.log ((k : ℝ) + 2 / δ) / ((k : ℝ) + 2 / δ) ^ (1.5 : ℝ)) +
            56 * ((abcEpochSamples c₀ δ k : ℝ) ^ (1.5 : ℝ) *
              Real.exp (-0.25 * (abcEpochSamples c₀ δ k : ℝ))) := fun k hk ↦ by
      have hk_ge : k₀ ≤ k := (Finset.mem_Icc.mp hk).1
      have hk1 : 1 ≤ k := hk₀_ge1.trans hk_ge
      have hb := abcEpochSamples_bounds hc₀_28 hδ0 hδ1 hk1
      have h14 : (abcEpochSamples c₀ δ (k + 1) : ℝ) ≤ 14 * (abcEpochSamples c₀ δ k : ℝ) := by
        exact_mod_cast hb.2.2.1
      have he_le := exp_one_div_twelve_mul_le_two (n := abcEpochSamples c₀ δ k) (by omega)
      have hn_ub := abcEpochSamples_ub hc₀_28 hδ0 hδ1 hk1
      have hlog_pos := log_add_two_div_gt_one hδ0 hδ1 hk1
      have hx_pos : 0 < (k : ℝ) + 2 / δ := by positivity
      have hrpow_eq : (k : ℝ) ^ 3 * ((k : ℝ) + 2 / δ) ^ (-4.5 : ℝ) ≤
          1 / ((k : ℝ) + 2 / δ) ^ (1.5 : ℝ) := by
        have hk3 : (k : ℝ) ^ 3 ≤ ((k : ℝ) + 2 / δ) ^ (3 : ℝ) := by
          rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          exact pow_le_pow_left₀ (Nat.cast_nonneg _)
            (by linarith [show (0 : ℝ) < 2 / δ by positivity]) 3
        calc (k : ℝ) ^ 3 * ((k : ℝ) + 2 / δ) ^ (-4.5 : ℝ)
            ≤ ((k : ℝ) + 2 / δ) ^ (3 : ℝ) * ((k : ℝ) + 2 / δ) ^ (-4.5 : ℝ) :=
              mul_le_mul_of_nonneg_right hk3 (Real.rpow_nonneg hx_pos.le _)
          _ = ((k : ℝ) + 2 / δ) ^ (-(1.5 : ℝ)) := by
              rw [← Real.rpow_add hx_pos]; congr 1; norm_num
          _ = 1 / ((k : ℝ) + 2 / δ) ^ (1.5 : ℝ) := by rw [Real.rpow_neg hx_pos.le, one_div]
      have ht1 : 2 * 14 * (abcEpochSamples c₀ δ k : ℝ) * (2 * ((k : ℝ) + 2 / δ) ^ (-4.5 : ℝ)) ≤
          57 * Real.sqrt c₀ * (Real.log ((k : ℝ) + 2 / δ) / ((k : ℝ) + 2 / δ) ^ (1.5 : ℝ)) := by
        have h1 : 2 * 14 * (abcEpochSamples c₀ δ k : ℝ) *
              (2 * ((k : ℝ) + 2 / δ) ^ (-4.5 : ℝ)) ≤
            56.336 * Real.sqrt c₀ * Real.log ((k : ℝ) + 2 / δ) *
              ((k : ℝ) ^ 3 * ((k : ℝ) + 2 / δ) ^ (-4.5 : ℝ)) := by
          have := Real.rpow_nonneg hx_pos.le (-4.5 : ℝ)
          nlinarith only [hn_ub, this]
        have h2 : 56.336 * Real.sqrt c₀ * Real.log ((k : ℝ) + 2 / δ) *
              ((k : ℝ) ^ 3 * ((k : ℝ) + 2 / δ) ^ (-4.5 : ℝ)) ≤
            56.336 * Real.sqrt c₀ *
              (Real.log ((k : ℝ) + 2 / δ) / ((k : ℝ) + 2 / δ) ^ (1.5 : ℝ)) :=
          (mul_le_mul_of_nonneg_left hrpow_eq
            (mul_nonneg (by positivity) (zero_le_one.trans hlog_pos.le))).trans_eq (by ring)
        have h3 : 0 ≤ Real.sqrt c₀ *
            (Real.log ((k : ℝ) + 2 / δ) / ((k : ℝ) + 2 / δ) ^ (1.5 : ℝ)) := by positivity
        linarith only [h1, h2, h3]
      have ht2 : 2 * 14 * (abcEpochSamples c₀ δ k : ℝ) *
          (Real.sqrt (Real.pi * (abcEpochSamples c₀ δ k : ℝ) / 2) *
            Real.exp (-0.25 * (abcEpochSamples c₀ δ k : ℝ))) ≤
          56 * ((abcEpochSamples c₀ δ k : ℝ) ^ (1.5 : ℝ) *
            Real.exp (-0.25 * (abcEpochSamples c₀ δ k : ℝ))) := by
        let n_k := abcEpochSamples c₀ δ k
        have hn_pos : (0 : ℝ) < n_k := by exact_mod_cast (by omega : 0 < n_k)
        have hpow15 : (n_k : ℝ) * (n_k : ℝ) ^ (0.5 : ℝ) = (n_k : ℝ) ^ (1.5 : ℝ) := by
          rw [show (1.5 : ℝ) = 1 + 0.5 by norm_num, Real.rpow_add hn_pos, Real.rpow_one]
        calc 2 * 14 * (n_k : ℝ) * (Real.sqrt (Real.pi * n_k / 2) * Real.exp (-0.25 * n_k))
            ≤ 2 * 14 * (n_k : ℝ) * (2 * (n_k : ℝ) ^ (0.5 : ℝ) * Real.exp (-0.25 * n_k)) := by
              gcongr; exact sqrt_pi_mul_div_two_le _
          _ = 56 * ((n_k : ℝ) ^ (1.5 : ℝ) * Real.exp (-0.25 * n_k)) := by rw [← hpow15]; ring
      have hepoch := abc_epoch_miss_detection_le hc₀ hε0 hδ0 hδ1 hμ hk1
        (hk₀_ge.trans (by exact_mod_cast hk_ge))
      have hprod_e := mul_le_mul h14
        (hepoch.trans (mul_le_mul_of_nonneg_right he_le (by positivity)))
        measureReal_nonneg (by positivity)
      linarith only [hprod_e, ht1, ht2]
    calc ∑ k ∈ Finset.Icc k₀ κ, (abcEpochSamples c₀ δ (k + 1) : ℝ) *
            P.real {ω | ¬ abcRejectsAt c₀ δ k ω}
        ≤ ∑ k ∈ Finset.Icc k₀ κ,
            (57 * Real.sqrt c₀ * (Real.log ((k : ℝ) + 2 / δ) / ((k : ℝ) + 2 / δ) ^ (1.5 : ℝ)) +
              56 * ((abcEpochSamples c₀ δ k : ℝ) ^ (1.5 : ℝ) *
                Real.exp (-0.25 * (abcEpochSamples c₀ δ k : ℝ)))) := Finset.sum_le_sum hle
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hγ6 : (1 : ℝ) ≤ 64 * (1 / γ ^ 6) := by
    rw [mul_one_div, one_le_div (pow_pos hγ_pos 6)]
    have : γ ^ 6 ≤ 2 ^ 6 := pow_le_pow_left₀ hγ_pos.le hγ_le2 6
    norm_num at this ⊢; linarith only [this]
  have hlog1 : 1 ≤ 3 * Real.log (1 / γ + 1 / δ) := one_le_three_mul_log hγ_pos hγ_le2 hδ0 hδ1
  have hlog_nn : 0 ≤ Real.log (1 / γ + 1 / δ) := by linarith only [hlog1]
  have hprod_pos : 0 ≤ Real.sqrt c₀ * (1 / γ ^ 6) * Real.log (1 / γ + 1 / δ) :=
    mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (by positivity)) hlog_nn
  have hlog_sum : 57 * Real.sqrt c₀ * ∑ k ∈ Finset.Icc k₀ κ,
      Real.log ((k : ℝ) + 2 / δ) / ((k : ℝ) + 2 / δ) ^ (1.5 : ℝ) ≤
      1500000 * Real.sqrt c₀ * (1 / γ ^ 6) * Real.log (1 / γ + 1 / δ) := by
    have hlog_int := sum_log_div_pow_le (a := 2 / δ) (by rw [le_div_iff₀ hδ0]; linarith) hk₀_ge1 κ
    have hx0 : 1 ≤ (k₀ : ℝ) - 1 + 2 / δ := by
      have hk1 : (1 : ℝ) ≤ k₀ := by exact_mod_cast hk₀_ge1
      have h2 : 2 < 2 / δ := by rw [lt_div_iff₀ hδ0]; linarith
      linarith only [hk1, h2]
    have hsq_ge1 : 1 ≤ Real.sqrt ((k₀ : ℝ) - 1 + 2 / δ) :=
      (Real.le_sqrt' (by norm_num)).mpr (by linarith only [hx0])
    have hlog_cmp : Real.log ((k₀ : ℝ) - 1 + 2 / δ) ≤ Real.log ((k₀ : ℝ) + 2 / δ) :=
      Real.log_le_log (by linarith only [hx0]) (by linarith)
    have hlog_k0 := log_add_two_div_le_mul_log (by exact_mod_cast hk₀_ge1)
      hk₀_le hγ_pos hγ_le2 hδ0 hδ1
    have h1 : 2 * (Real.log ((k₀ : ℝ) - 1 + 2 / δ) + 2) / Real.sqrt ((k₀ : ℝ) - 1 + 2 / δ) ≤
        2 * (Real.log ((k₀ : ℝ) - 1 + 2 / δ) + 2) :=
      div_le_self (by linarith only [Real.log_nonneg hx0]) hsq_ge1
    have hsum_le : ∑ k ∈ Finset.Icc k₀ κ,
        Real.log ((k : ℝ) + 2 / δ) / ((k : ℝ) + 2 / δ) ^ (1.5 : ℝ) ≤
        48 * Real.log (1 / γ + 1 / δ) := by
      linarith only [hlog_int, h1, hlog_cmp, hlog_k0, hlog1]
    calc 57 * Real.sqrt c₀ * ∑ k ∈ Finset.Icc k₀ κ,
          Real.log ((k : ℝ) + 2 / δ) / ((k : ℝ) + 2 / δ) ^ (1.5 : ℝ)
        ≤ 57 * Real.sqrt c₀ * (48 * Real.log (1 / γ + 1 / δ)) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = 2736 * Real.sqrt c₀ * 1 * Real.log (1 / γ + 1 / δ) := by ring
      _ ≤ 2736 * Real.sqrt c₀ * (64 * (1 / γ ^ 6)) * Real.log (1 / γ + 1 / δ) :=
          mul_le_mul_of_nonneg_right (by gcongr) hlog_nn
      _ ≤ 1500000 * Real.sqrt c₀ * (1 / γ ^ 6) * Real.log (1 / γ + 1 / δ) := by
          linarith only [hprod_pos]
  have hexp_sum : 56 * ∑ k ∈ Finset.Icc k₀ κ,
      (abcEpochSamples c₀ δ k : ℝ) ^ (1.5 : ℝ) *
        Real.exp (-0.25 * (abcEpochSamples c₀ δ k : ℝ)) ≤
      1500000 * Real.sqrt c₀ * (1 / γ ^ 6) * Real.log (1 / γ + 1 / δ) := by
    have hcomp := sum_comp_le_sum_Icc_of_strictMono
      (f := abcEpochSamples c₀ δ)
      (g := fun n : ℕ ↦ (n : ℝ) ^ (1.5 : ℝ) * Real.exp (-0.25 * (n : ℝ)))
      (k₀ := k₀) (N := κ)
      (fun k hk ↦ (abcEpochSamples_bounds hc₀_28 hδ0 hδ1 (hk₀_ge1.trans hk)).2.1)
      (fun n ↦ mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _) (Real.exp_nonneg _))
    let n₀ := abcEpochSamples c₀ δ k₀
    have hn₀_180 : 180 ≤ n₀ := (abcEpochSamples_bounds hc₀_28 hδ0 hδ1 hk₀_ge1).1
    have htail := sum_rpow_exp_neg_quarter_le (p := 1.5) (by norm_num) (by norm_num)
      (n₀ := n₀) (by omega) (abcEpochSamples c₀ δ κ)
    have hrpow_le : (n₀ : ℝ) ^ (1.5 : ℝ) ≤ (n₀ : ℝ) ^ 2 := by
      rw [← Real.rpow_natCast (n₀ : ℝ) 2]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n₀)) (by norm_num)
    have hexp_lb := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ 0.25 * (n₀ : ℝ)) 3
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hexp_lb
    norm_num at hexp_lb
    have hlb : (n₀ : ℝ) ^ 2 / 32 ≤ Real.exp (0.25 * (n₀ : ℝ)) := by
      rw [show (0.25 : ℝ) = 1 / 4 by norm_num]; nlinarith only [hexp_lb]
    have hinv : Real.exp (-0.25 * (n₀ : ℝ)) ≤ 32 / (n₀ : ℝ) ^ 2 := by
      rw [show (-0.25 : ℝ) * (n₀ : ℝ) = -(0.25 * (n₀ : ℝ)) by ring, Real.exp_neg]
      exact (inv_anti₀ (by positivity) hlb).trans_eq (by rw [inv_div])
    have hfirst_le : (n₀ : ℝ) ^ (1.5 : ℝ) * Real.exp (-0.25 * (n₀ : ℝ)) ≤ 32 :=
      (mul_le_mul hrpow_le hinv (Real.exp_nonneg _) (by positivity)).trans_eq
        (by have hpos : (0 : ℝ) < n₀ := Nat.cast_pos.mpr (by omega); field_simp)
    have hsqc : 167.9 ≤ Real.sqrt c₀ := by rw [Real.le_sqrt' (by norm_num)]; linarith
    have h12 : 167.9 ≤ Real.sqrt c₀ * (64 * (1 / γ ^ 6)) := by nlinarith only [hsqc, hγ6]
    have hprod1 : 167.9 ≤ Real.sqrt c₀ * (64 * (1 / γ ^ 6)) * (3 * Real.log (1 / γ + 1 / δ)) := by
      nlinarith only [h12, hlog1]
    nlinarith only [hcomp, htail, hfirst_le, hprod1]
  linarith only [hint_le, hterm0, htail_sum, hlog_sum, hexp_sum,
    mul_le_mul_of_nonneg_right
      (by norm_num : (1.006 * 576 ^ 3 * 18 + 1500000 + 1500000 : ℝ) ≤ 3500000000) hprod_pos]

/-- **Theorem 2 (`\label{thm:abc_samp_complexity}`):** Under the sharp repair
`c₀ ≥ max 28212 (2 * L)`, the Adaptive Binning Coincidence (ABC) test achieves Type I and Type II
error probabilities at most `δ`, `H₀` expected sample complexity
`O_L(ε⁻⁶ log(1/ε + 1/δ))`, and adaptive `H₁` expected sample complexity
`O_L(γ⁻⁶ log(1/γ + 1/δ))` for every `μ ∈ continuousAltSet L ε` with
`γ = tvDist μ continuousUniformMeasure`. -/
theorem abc_sample_complexity {L : ℝ≥0} {c₀ ε δ : ℝ}
    (hc₀ : max 28212 (2 * (L : ℝ)) ≤ c₀) (hε0 : 0 < ε) (hε2 : ε ≤ 2)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    (continuousStreamMeasure continuousUniformMeasure).real
        {ω | abcDecision c₀ ε δ ω = true} ≤ δ ∧
      (∀ μ ∈ continuousAltSet L ε,
        (continuousStreamMeasure μ).real {ω | abcDecision c₀ ε δ ω = false} ≤ δ) ∧
      ∫ ω, (abcSampleCount c₀ ε δ ω : ℝ) ∂(continuousStreamMeasure continuousUniformMeasure) ≤
        3500000000 * Real.sqrt c₀ * (1 / ε ^ 6) * Real.log (1 / ε + 1 / δ) ∧
      (∀ μ ∈ continuousAltSet L ε,
        ∫ ω, (abcSampleCount c₀ ε δ ω : ℝ) ∂(continuousStreamMeasure μ) ≤
          3500000000 * Real.sqrt c₀ * (1 / (tvDist μ continuousUniformMeasure) ^ 6) *
            Real.log (1 / tvDist μ continuousUniformMeasure + 1 / δ)) :=
  ⟨abc_false_alarm_le ((le_max_left _ _).trans hc₀) hδ0 hδ1,
   fun _ hμ ↦ abc_miss_detection_le hc₀ hε0 hδ0 hδ1 hμ,
   abc_expected_samples_h0 ((le_max_left _ _).trans hc₀) hε0 hε2 hδ0 hδ1,
   fun _ hμ ↦ abc_expected_samples_h1 hc₀ hε0 hδ0 hδ1 hμ⟩

end Papers.arxiv_2110_06325
