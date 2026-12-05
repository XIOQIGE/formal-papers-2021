module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael B. Marcus, Jay Rosen, "Local and
   uniform moduli of continuity of chi--square processes", arXiv:2106.00542,
   https://arxiv.org/abs/2106.00542, DOI: https://doi.org/10.1214/22-ecp471. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_00542.LocalModulus

import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Probability.BorelCantelli
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Infinite-Dimensional Non-Vacuity Witness for Theorem 1.1 (`localModulus_chiSquare`)

This module constructs an explicit centered continuous-path Gaussian process on `[0, 1]` from a
Faber–Schauder dyadic tent series with i.i.d. standard Gaussian coefficients, verifies that it
satisfies all hypotheses of Theorem 1.1 (`theo-1.3m`) with `U(0, 0) = 1 > 0` and local modulus `1`
almost surely, and inhabits `localModulus_chiSquare` on `k = 2` independent copies
(`localModulus_chiSquare_nonvacuity`).
-/

public section

namespace Papers.arxiv_2106_00542

open Filter MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal ProbabilityTheory Topology

private lemma witness_ereal_le_of_forall_add_pos {x : EReal} {L : ℝ}
    (h : ∀ ε > 0, x ≤ ((L + ε : ℝ) : EReal)) : x ≤ (L : EReal) := by
  cases x with
  | bot => exact bot_le
  | top => exact absurd (top_le_iff.mp (h 1 zero_lt_one)) (EReal.coe_ne_top _)
  | coe r =>
    rw [EReal.coe_le_coe_iff]
    exact le_of_forall_pos_le_add fun ε hε ↦ EReal.coe_le_coe_iff.mp (h ε hε)

private lemma witness_ereal_ge_of_forall_sub_pos {x : EReal} {L : ℝ}
    (h : ∀ ε > 0, ((L - ε : ℝ) : EReal) ≤ x) : (L : EReal) ≤ x := by
  cases x with
  | bot => exact absurd (le_bot_iff.mp (h 1 zero_lt_one)) (EReal.coe_ne_bot _)
  | top => exact le_top
  | coe r =>
    rw [EReal.coe_le_coe_iff]
    exact le_of_forall_pos_le_add fun ε hε ↦ by linarith [EReal.coe_le_coe_iff.mp (h ε hε)]

private noncomputable def dyadicWeight (m : ℕ) : ℝ := (1 / 2 : ℝ) ^ (m + 1)

private noncomputable def dyadicMidpoint (m : ℕ) : ℝ := (3 / 2 : ℝ) * dyadicWeight m

private noncomputable def dyadicTent (m : ℕ) (t : ℝ) : ℝ :=
  max 0 (1 - |t - dyadicMidpoint m| / (dyadicWeight m / 2))

private lemma dyadicWeight_pos (m : ℕ) : 0 < dyadicWeight m := by
  dsimp [dyadicWeight]; positivity

private lemma dyadicTent_nonneg (m : ℕ) (t : ℝ) : 0 ≤ dyadicTent m t := le_max_left _ _

private lemma dyadicTent_le_one (m : ℕ) (t : ℝ) : dyadicTent m t ≤ 1 :=
  max_le zero_le_one (sub_le_self _ (div_nonneg (abs_nonneg _) (half_pos (dyadicWeight_pos m)).le))

private lemma dyadicWeight_strictAnti : StrictAnti dyadicWeight := fun _ _ h ↦
  pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) (Nat.succ_lt_succ h)

private lemma two_mul_dyadicWeight (m : ℕ) : 2 * dyadicWeight m = (1 / 2 : ℝ) ^ m := by
  dsimp [dyadicWeight]; rw [pow_succ]; ring

private lemma exists_dyadicWeight_lt {t : ℝ} (ht : 0 < t) : ∃ m : ℕ, dyadicWeight m < t :=
  (((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
    (tendsto_add_atTop_nat 1)).eventually (Iio_mem_nhds ht)).exists

private noncomputable def dyadicIdx (t : ℝ) : ℕ :=
  if ht : t ∈ Set.Ioc (0 : ℝ) 1 then Nat.find (exists_dyadicWeight_lt ht.1) else 0

private lemma dyadicIdx_mem_Ioc {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) 1) :
    dyadicWeight (dyadicIdx t) < t ∧ t ≤ 2 * dyadicWeight (dyadicIdx t) := by
  rw [dyadicIdx, dite_eq_left ht]
  refine ⟨Nat.find_spec (exists_dyadicWeight_lt ht.1), ?_⟩
  rcases Nat.eq_zero_or_pos (Nat.find (exists_dyadicWeight_lt ht.1)) with h0 | hpos
  · rw [h0, two_mul_dyadicWeight, pow_zero]; exact ht.2
  · have hle := not_lt.mp (Nat.find_min (exists_dyadicWeight_lt ht.1) (Nat.sub_lt hpos Nat.one_pos))
    exact hle.trans_eq (by rw [two_mul_dyadicWeight, dyadicWeight, Nat.sub_add_cancel hpos])

private lemma dyadicTent_eq_zero_of_notMem {m : ℕ} {t : ℝ}
    (ht : t ∉ Set.Ioo (dyadicWeight m) (2 * dyadicWeight m)) : dyadicTent m t = 0 := by
  have hpos := dyadicWeight_pos m
  simp only [Set.mem_Ioo, not_and_or, not_lt] at ht
  have hge : dyadicWeight m / 2 ≤ |t - dyadicMidpoint m| := by
    rcases ht with h | h
    · exact le_trans (by dsimp [dyadicMidpoint]; linarith) (neg_le_abs _)
    · exact le_trans (by dsimp [dyadicMidpoint]; linarith) (le_abs_self _)
  exact max_eq_left (sub_nonpos.mpr ((one_le_div (half_pos hpos)).mpr hge))

private lemma dyadicTent_eq_zero_of_ne {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) 1) {k : ℕ}
    (hk : k ≠ dyadicIdx t) : dyadicTent k t = 0 := by
  refine dyadicTent_eq_zero_of_notMem fun hmem ↦ ?_
  have hm := dyadicIdx_mem_Ioc ht
  rcases lt_or_gt_of_ne hk with hlt | hgt
  · have hpow : 2 * dyadicWeight (dyadicIdx t) ≤ dyadicWeight k := by
      rw [two_mul_dyadicWeight, dyadicWeight]
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hlt
    linarith [hm.2, hmem.1]
  · have hpow : 2 * dyadicWeight k ≤ dyadicWeight (dyadicIdx t) := by
      rw [two_mul_dyadicWeight, dyadicWeight]
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hgt
    linarith [hm.1, hmem.2]

private lemma dyadicMidpoint_mem_Ioc (m : ℕ) : dyadicMidpoint m ∈ Set.Ioc (0 : ℝ) 1 := by
  have hpos := dyadicWeight_pos m
  have h12 : (1 / 2 : ℝ) ^ (m + 1) ≤ (1 / 2 : ℝ) ^ 1 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_add_left 1 m)
  have hle : dyadicWeight m ≤ 1 / 2 := by simpa [dyadicWeight] using h12
  exact ⟨by dsimp [dyadicMidpoint]; positivity, by dsimp [dyadicMidpoint]; linarith⟩

private lemma dyadicIdx_midpoint (m : ℕ) : dyadicIdx (dyadicMidpoint m) = m := by
  by_contra hne
  have h0 := dyadicTent_eq_zero_of_ne (dyadicMidpoint_mem_Ioc m) (Ne.symm hne)
  simp [dyadicTent] at h0

private lemma tendsto_dyadicIdx : Tendsto dyadicIdx (nhdsWithin 0 (Set.Ioi 0)) atTop := by
  rw [tendsto_atTop]
  intro M
  filter_upwards [Ioo_mem_nhdsGT (dyadicWeight_pos M)] with t ht
  have ht1 : t ∈ Set.Ioc (0 : ℝ) 1 := ⟨ht.1, ht.2.le.trans (by
    dsimp [dyadicWeight]; exact pow_le_one₀ (by norm_num) (by norm_num))⟩
  exact (dyadicWeight_strictAnti.lt_iff_gt.mp ((dyadicIdx_mem_Ioc ht1).1.trans ht.2)).le

private lemma witness_raw_eq (t : ℝ) (ω : ℕ → ℝ) :
    ω 0 + ∑' m : ℕ, dyadicWeight m * dyadicTent m t * ω (m + 1) =
      ω 0 + dyadicWeight (dyadicIdx t) * dyadicTent (dyadicIdx t) t * ω (dyadicIdx t + 1) := by
  congr 1
  by_cases ht : t ∈ Set.Ioc (0 : ℝ) 1
  · exact tsum_eq_single (dyadicIdx t) fun m hm ↦ by
      rw [dyadicTent_eq_zero_of_ne ht hm, mul_zero, zero_mul]
  · have hzero : ∀ m : ℕ, dyadicTent m t = 0 := fun m ↦ dyadicTent_eq_zero_of_notMem fun hmem ↦
      ht ⟨(dyadicWeight_pos m).trans hmem.1, hmem.2.le.trans (by
        rw [two_mul_dyadicWeight]; exact pow_le_one₀ (by norm_num) (by norm_num))⟩
    simp [hzero]

private lemma ae_summable_dyadicWeight_mul_abs :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ gaussianReal 0 1),
      Summable fun m : ℕ ↦ dyadicWeight m * |ω (m + 1)| := by
  let P₀ : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ gaussianReal 0 1
  let f : ℕ → (ℕ → ℝ) → ℝ≥0∞ := fun m ω ↦ ENNReal.ofReal (dyadicWeight m * |ω (m + 1)|)
  have hf_meas : ∀ m, Measurable (f m) := fun m ↦
    ENNReal.measurable_ofReal.comp
      (measurable_const.mul (continuous_abs.measurable.comp (measurable_pi_apply (m + 1))))
  let M : ℝ := ∫ x, |x| ∂(gaussianReal 0 1)
  have hM_int : Integrable (fun x : ℝ ↦ |x|) (gaussianReal 0 1) :=
    TauCeti.Probability.integrable_abs_gaussianReal 0 1
  have hlin_m : ∀ m : ℕ, ∫⁻ ω, f m ω ∂P₀ = ENNReal.ofReal (dyadicWeight m * M) := fun m ↦ by
    have hmap : P₀.map (fun ω : ℕ → ℝ ↦ ω (m + 1)) = gaussianReal 0 1 :=
      Measure.infinitePi_map_eval (fun _ : ℕ ↦ gaussianReal 0 1) (m + 1)
    have hm_g : Measurable (fun x : ℝ ↦ ENNReal.ofReal (dyadicWeight m * |x|)) :=
      ENNReal.measurable_ofReal.comp (measurable_const.mul continuous_abs.measurable)
    have heq :
        ∫⁻ ω, f m ω ∂P₀ = ∫⁻ x, ENNReal.ofReal (dyadicWeight m * |x|) ∂(gaussianReal 0 1) := by
      rw [← hmap, lintegral_map hm_g (measurable_pi_apply (m + 1))]
    rw [heq, ← ofReal_integral_eq_lintegral_ofReal (hM_int.const_mul _)
      (Filter.Eventually.of_forall fun x ↦ mul_nonneg (dyadicWeight_pos m).le (abs_nonneg x)),
      integral_const_mul]
  have hlin_sum : ∫⁻ ω, ∑' m, f m ω ∂P₀ ≠ ∞ := by
    rw [lintegral_tsum fun m ↦ (hf_meas m).aemeasurable]
    simp_rw [hlin_m]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun m ↦ mul_nonneg (dyadicWeight_pos m).le
      (integral_nonneg fun _ ↦ abs_nonneg _))
      ((summable_geometric_two.comp_injective Nat.succ_injective).mul_right M)]
    exact ENNReal.ofReal_ne_top
  have hmeas_sum : Measurable (fun ω ↦ ∑' m, f m ω) := by
    simp_rw [tsum_eq_iSup_sum]
    exact Measurable.iSup fun s ↦ Finset.measurable_sum s fun m _ ↦ hf_meas m
  filter_upwards [ae_lt_top hmeas_sum hlin_sum] with ω hω
  let g : ℕ → ℝ≥0 := fun m ↦ ⟨dyadicWeight m * |ω (m + 1)|,
    mul_nonneg (dyadicWeight_pos m).le (abs_nonneg _)⟩
  have hcoe : (∑' m, (g m : ℝ≥0∞)) = ∑' m, f m ω :=
    tsum_congr fun m ↦ (ENNReal.ofReal_coe_nnreal).symm
  exact ENNReal.tsum_coe_ne_top_iff_summable_coe.mp (hcoe ▸ hω.ne)

private lemma ae_eventually_div_sqrt_log_lt {c : ℝ} (hc : 1 < c) :
    let P₀ : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ gaussianReal 0 1
    ∀ᵐ ω ∂P₀, ∀ᶠ m : ℕ in atTop,
      ω (m + 1) / Real.sqrt (2 * Real.log ((m : ℝ) + 2)) < c := by
  intro P₀
  let b : ℕ → ℝ := fun m ↦ Real.sqrt (2 * Real.log ((m : ℝ) + 2))
  have hb_pos : ∀ m : ℕ, 0 < b m := fun m ↦ Real.sqrt_pos.mpr
    (mul_pos two_pos (Real.log_pos (by linarith : (1 : ℝ) < (m : ℝ) + 2)))
  let s : ℕ → Set (ℕ → ℝ) := fun m ↦ {ω | c * b m ≤ ω (m + 1)}
  have hlaw : ∀ m : ℕ, HasLaw (fun ω : ℕ → ℝ ↦ ω (m + 1)) (gaussianReal 0 1) P₀ := fun m ↦
    ⟨(measurable_pi_apply (m + 1)).aemeasurable,
      Measure.infinitePi_map_eval (fun _ : ℕ ↦ gaussianReal 0 1) (m + 1)⟩
  have hbd : ∀ m : ℕ, P₀.real (s m) ≤ ((m : ℝ) + 2) ^ (-(c ^ 2)) := fun m ↦ by
    let t := c * b m
    have hint : Integrable (fun ω : ℕ → ℝ ↦ Real.exp (t * ω (m + 1))) P₀ := by
      have hi : Integrable (fun x : ℝ ↦ Real.exp (t * x)) (P₀.map fun ω : ℕ → ℝ ↦ ω (m + 1)) :=
        (Measure.infinitePi_map_eval (fun _ : ℕ ↦ gaussianReal 0 1) (m + 1)).symm ▸
          integrable_exp_mul_gaussianReal t
      exact (integrable_map_measure (μ := P₀)
        (by fun_prop : Measurable fun x : ℝ ↦ Real.exp (t * x)).aestronglyMeasurable
        (measurable_pi_apply (m + 1)).aemeasurable).mp hi
    have hch := measure_ge_le_exp_mul_mgf (c * b m) (by positivity : 0 ≤ t) hint
    rw [mgf_gaussianReal (hlaw m) t] at hch
    have hexp_eq : Real.exp (-t * (c * b m)) * Real.exp (0 * t + (1 : ℝ≥0) * t ^ 2 / 2) =
        ((m : ℝ) + 2) ^ (-(c ^ 2)) := by
      have hbsq : b m ^ 2 = 2 * Real.log ((m : ℝ) + 2) :=
        Real.sq_sqrt (mul_nonneg two_pos.le (Real.log_nonneg (by linarith)))
      rw [← Real.exp_add, Real.rpow_def_of_pos (by linarith : (0 : ℝ) < (m : ℝ) + 2)]
      congr 1
      have htsq : -t * (c * b m) + (0 * t + ((1 : ℝ≥0) : ℝ) * t ^ 2 / 2) =
          -(c ^ 2) * (b m ^ 2 / 2) := by dsimp [t]; norm_num; ring
      rw [htsq, hbsq]; ring
    exact hch.trans_eq hexp_eq
  have hsum_rpow : Summable (fun m : ℕ ↦ ((m : ℝ) + 2) ^ (-(c ^ 2))) := by
    have hs := Real.summable_nat_rpow.mpr (by nlinarith : -(c ^ 2) < -1)
    rw [← summable_nat_add_iff 2] at hs
    exact hs.congr fun m ↦ by push_cast; ring_nf
  have hsum_P : (∑' m : ℕ, P₀ (s m)) ≠ ∞ := by
    let g : ℕ → ℝ≥0 := fun m ↦ ⟨P₀.real (s m), measureReal_nonneg⟩
    have hsum_g : Summable fun m ↦ (g m : ℝ) :=
      Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg) hbd hsum_rpow
    have hcoe : (∑' m : ℕ, P₀ (s m)) = ∑' m, (g m : ℝ≥0∞) := tsum_congr fun m ↦ by
      rw [← ofReal_measureReal, show P₀.real (s m) = (g m : ℝ) from rfl, ENNReal.ofReal_coe_nnreal]
    rw [hcoe]
    exact ENNReal.tsum_coe_ne_top_iff_summable_coe.mpr hsum_g
  filter_upwards [ae_eventually_notMem hsum_P] with ω hω
  exact hω.mono fun m hm ↦ (div_lt_iff₀ (hb_pos m)).mpr (lt_of_not_ge hm)

private lemma ae_frequently_lt_div_sqrt_log {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    let P₀ : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ gaussianReal 0 1
    ∀ᵐ ω ∂P₀, ∃ᶠ m : ℕ in atTop,
      c < ω (m + 1) / Real.sqrt (2 * Real.log ((m : ℝ) + 2)) := by
  intro P₀
  let b : ℕ → ℝ := fun m ↦ Real.sqrt (2 * Real.log ((m : ℝ) + 2))
  have hb_pos : ∀ m : ℕ, 0 < b m := fun m ↦ Real.sqrt_pos.mpr
    (mul_pos two_pos (Real.log_pos (by linarith : (1 : ℝ) < (m : ℝ) + 2)))
  let s : ℕ → Set (ℕ → ℝ) := fun m ↦ {ω | c * b m < ω (m + 1)}
  have hsm : ∀ m : ℕ, MeasurableSet (s m) := fun m ↦
    measurableSet_Ioi.preimage (measurable_pi_apply (m + 1))
  have hind : iIndepSet s P₀ := by
    have hfun : iIndepFun (fun m (ω : ℕ → ℝ) ↦ ω (m + 1)) P₀ :=
      (iIndepFun_infinitePi fun _ ↦ measurable_id).precomp Nat.succ_injective
    refine hfun.iIndepSets'.iIndepSet_of_mem (fun m ↦ ?_) hsm
    exact ⟨Set.Ioi (c * b m), measurableSet_Ioi, rfl⟩
  have hc2 : c ^ 2 < 1 := (sq_lt_one_iff_abs_lt_one c).mpr (abs_lt.mpr ⟨by linarith, hc1⟩)
  let δ : ℝ := (1 - c ^ 2) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let C₀ : ℝ := (Real.sqrt (2 * π))⁻¹ *
    Real.exp (-(c + 1 / (4 * Real.log 2))) * Real.sqrt δ
  have hC₀ : 0 < C₀ := by positivity
  have hlow : ∀ m : ℕ, C₀ * ((m : ℝ) + 2) ^ (-(c ^ 2 + δ)) ≤ P₀.real (s m) := fun m ↦ by
    have hm2 : (2 : ℝ) ≤ (m : ℝ) + 2 := by linarith
    have hbsq : b m ^ 2 = 2 * Real.log ((m : ℝ) + 2) :=
      Real.sq_sqrt (mul_nonneg two_pos.le (Real.log_nonneg (by linarith)))
    have hlog_ge : 2 * Real.log 2 ≤ b m ^ 2 := by rw [hbsq]; gcongr
    have hmills := TauCeti.Probability.mul_gaussianPDFReal_add_le_measureReal_Ioi_gaussianReal
      (m := 0) (s := c * b m) (t := 1 / b m) 1 (mul_nonneg hc0.le (hb_pos m).le)
    have hPs : (gaussianReal 0 1).real (Set.Ioi (c * b m)) = P₀.real (s m) := by
      have hmap := Measure.infinitePi_map_eval (fun _ : ℕ ↦ gaussianReal 0 1) (m + 1)
      rw [Measure.real_def, ← hmap,
        Measure.map_apply (measurable_pi_apply (m + 1)) measurableSet_Ioi]
      rfl
    rw [hPs] at hmills
    have hpdf : (Real.sqrt (2 * π))⁻¹ * Real.exp (-(c + 1 / (4 * Real.log 2))) *
        ((m : ℝ) + 2) ^ (-(c ^ 2)) ≤ gaussianPDFReal 0 1 (c * b m + 1 / b m) := by
      rw [TauCeti.Probability.gaussianPDFReal_zero_one,
        Real.rpow_def_of_pos (by linarith : (0 : ℝ) < (m : ℝ) + 2), mul_assoc, ← Real.exp_add]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
      have hdiv_le : 1 / (2 * b m ^ 2) ≤ 1 / (4 * Real.log 2) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      have hsq_exp : -((c * b m + 1 / b m) ^ 2 / 2) =
          -(c ^ 2) * (b m ^ 2 / 2) - c - 1 / (2 * b m ^ 2) := by
        have hbn := (hb_pos m).ne'; field_simp [hbn]; ring
      have hpow_eq : -(c ^ 2) * (b m ^ 2 / 2) = Real.log ((m : ℝ) + 2) * -(c ^ 2) := by
        rw [hbsq]; ring
      rw [hsq_exp]; linarith
    have hb_le : b m ≤ ((m : ℝ) + 2) ^ δ / Real.sqrt δ := by
      have hlog_bd : Real.log (((m : ℝ) + 2) ^ (2 * δ)) ≤ ((m : ℝ) + 2) ^ (2 * δ) :=
        (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
      rw [Real.log_rpow (by linarith : (0 : ℝ) < (m : ℝ) + 2)] at hlog_bd
      have hsq_le : b m ^ 2 ≤ (((m : ℝ) + 2) ^ δ / Real.sqrt δ) ^ 2 := by
        rw [hbsq, div_pow, Real.sq_sqrt hδ.le, ← Real.rpow_natCast,
          ← Real.rpow_mul (by positivity), Nat.cast_ofNat, mul_comm δ 2, le_div_iff₀ hδ]
        linarith
      exact le_of_sq_le_sq hsq_le (by positivity)
    have hinv_b : Real.sqrt δ * ((m : ℝ) + 2) ^ (-δ) ≤ 1 / b m := by
      rw [Real.rpow_neg (by positivity), le_div_iff₀ (hb_pos m)]
      calc Real.sqrt δ * (((m : ℝ) + 2) ^ δ)⁻¹ * b m
          ≤ Real.sqrt δ * (((m : ℝ) + 2) ^ δ)⁻¹ * (((m : ℝ) + 2) ^ δ / Real.sqrt δ) :=
            mul_le_mul_of_nonneg_left hb_le (by positivity)
        _ = 1 := by
            field_simp [(Real.sqrt_pos.mpr hδ).ne', (Real.rpow_pos_of_pos (by positivity) δ).ne']
    have hrpow_split : ((m : ℝ) + 2) ^ (-(c ^ 2 + δ)) =
        ((m : ℝ) + 2) ^ (-(c ^ 2)) * ((m : ℝ) + 2) ^ (-δ) := by
      rw [← Real.rpow_add (by positivity)]; ring_nf
    refine le_trans ?_ hmills
    calc C₀ * ((m : ℝ) + 2) ^ (-(c ^ 2 + δ))
        = (Real.sqrt δ * ((m : ℝ) + 2) ^ (-δ)) *
            ((Real.sqrt (2 * π))⁻¹ * Real.exp (-(c + 1 / (4 * Real.log 2))) *
              ((m : ℝ) + 2) ^ (-(c ^ 2))) := by dsimp [C₀]; rw [hrpow_split]; ring
      _ ≤ (1 / b m) * gaussianPDFReal 0 1 (c * b m + 1 / b m) :=
            mul_le_mul hinv_b hpdf (by positivity) (by positivity)
  have hdiv_sum : ∑' m : ℕ, P₀ (s m) = ∞ := by
    by_contra hne
    let g : ℕ → ℝ≥0 := fun m ↦ ⟨P₀.real (s m), measureReal_nonneg⟩
    have hcoe : (∑' m : ℕ, (g m : ℝ≥0∞)) ≠ ∞ := by
      convert hne using 2; ext m
      rw [← ofReal_measureReal, show P₀.real (s m) = (g m : ℝ) from rfl, ENNReal.ofReal_coe_nnreal]
    have hsum_real : Summable (fun m ↦ P₀.real (s m)) :=
      ENNReal.tsum_coe_ne_top_iff_summable_coe.mp hcoe
    have hsum_rpow : Summable (fun m : ℕ ↦ ((m : ℝ) + 2) ^ (-(c ^ 2 + δ))) := by
      have hs := Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun m ↦
        div_le_div_of_nonneg_right (hlow m) hC₀.le) (hsum_real.div_const C₀)
      simpa [mul_div_cancel_left₀ _ hC₀.ne'] using hs
    have hcongr : (fun m : ℕ ↦ ((m : ℝ) + 2) ^ (-(c ^ 2 + δ))) =
        fun m : ℕ ↦ ((m + 2 : ℕ) : ℝ) ^ (-(c ^ 2 + δ)) := by
      ext m; push_cast; rfl
    rw [hcongr, summable_nat_add_iff 2 (f := fun n : ℕ ↦ (n : ℝ) ^ (-(c ^ 2 + δ))),
      Real.summable_nat_rpow] at hsum_rpow
    dsimp [δ] at hsum_rpow; linarith
  have hlimsup := measure_limsup_eq_one hsm hind hdiv_sum
  have hmeas : MeasurableSet (Filter.limsup s atTop) := by
    rw [Filter.limsup_eq_iInf_iSup_of_nat]
    simp only [Set.iInf_eq_iInter, Set.iSup_eq_iUnion]
    exact MeasurableSet.iInter fun n ↦ MeasurableSet.biUnion (Set.to_countable _) fun m _ ↦ hsm m
  have hae : ∀ᵐ ω ∂P₀, ω ∈ Filter.limsup s atTop := ae_iff.mpr (by
    rw [show {a | a ∉ Filter.limsup s atTop} = (Filter.limsup s atTop)ᶜ from rfl,
      measure_compl hmeas (measure_ne_top _ _), hlimsup, measure_univ, tsub_self])
  filter_upwards [hae] with ω hω
  rw [Filter.mem_limsup_iff_frequently_mem] at hω
  exact hω.mono fun m hm ↦ (lt_div_iff₀ (hb_pos m)).mpr hm

/-- Genuine infinite-dimensional non-vacuity witness for Theorem 1.1 (`localModulus_chiSquare`)
with `k = 2` independent copies built from a Faber–Schauder dyadic tent series with i.i.d.
standard normal coefficients. -/
theorem localModulus_chiSquare_nonvacuity :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (η₀ : ℝ → Ω → ℝ) (η : Fin 2 → ℝ → Ω → ℝ) (φ : ℝ → ℝ),
      IsProbabilityMeasure P ∧
      IsGaussianProcess (fun t : Set.Icc (0 : ℝ) 1 ↦ η₀ t) P ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∫ ω, η₀ t ω ∂P = 0) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, Measurable (η₀ t)) ∧
      (∀ ω, ContinuousOn (fun t ↦ η₀ t ω) (Set.Icc (0 : ℝ) 1)) ∧
      0 < covKernel η₀ P 0 0 ∧
      (∀ t ∈ Set.Ioc (0 : ℝ) 1, 0 < φ t) ∧
      AreIndependentCopiesOnIcc P 2 η₀ η ∧
      (∀ᵐ ω ∂P,
        Filter.limsup (fun t ↦ (((η₀ t ω - η₀ 0 ω) / φ t : ℝ) : EReal))
          (nhdsWithin 0 (Set.Ioi 0)) = 1) ∧
      (∀ᵐ ω ∂P,
        Filter.limsup
          (fun t ↦ (((chiSquareProcess 2 η t ω - chiSquareProcess 2 η 0 ω) / φ t : ℝ) : EReal))
          (nhdsWithin 0 (Set.Ioi 0)) =
          (((2 * Real.sqrt (chiSquareProcess 2 η 0 ω) : ℝ) : EReal))) := by
  classical
  let Ω₀ := ℕ → ℝ
  let P₀ : Measure Ω₀ := Measure.infinitePi fun _ : ℕ ↦ gaussianReal 0 1
  let S_dom : Set Ω₀ := ⋃ C : ℕ, ⋂ n : ℕ,
    {ω : Ω₀ | ∑ m ∈ Finset.range n, dyadicWeight m * |ω (m + 1)| ≤ (C : ℝ)}
  have hS_meas : MeasurableSet S_dom :=
    MeasurableSet.iUnion fun C ↦ MeasurableSet.iInter fun n ↦ by
      have hm : Measurable (fun ω : Ω₀ ↦ ∑ m ∈ Finset.range n, dyadicWeight m * |ω (m + 1)|) :=
        Finset.measurable_sum (Finset.range n) fun m _ ↦
          measurable_const.mul (continuous_abs.measurable.comp (measurable_pi_apply (m + 1)))
      exact hm measurableSet_Iic
  have hS_ae : ∀ᵐ ω ∂P₀, ω ∈ S_dom := by
    filter_upwards [ae_summable_dyadicWeight_mul_abs] with ω hω
    refine Set.mem_iUnion.mpr ⟨Nat.ceil (∑' m, dyadicWeight m * |ω (m + 1)|),
      Set.mem_iInter.mpr fun n ↦ ?_⟩
    exact (hω.sum_le_tsum (Finset.range n) fun m _ ↦
      mul_nonneg (dyadicWeight_pos m).le (abs_nonneg _)).trans (Nat.le_ceil _)
  let W_raw : ℝ → Ω₀ → ℝ :=
    fun t ω ↦ ω 0 + ∑' m : ℕ, dyadicWeight m * dyadicTent m t * ω (m + 1)
  let W_loc : ℝ → Ω₀ → ℝ := fun t ω ↦ if ω ∈ S_dom then W_raw t ω else 0
  let φ_loc : ℝ → ℝ := fun t ↦ if t ∈ Set.Ioc (0 : ℝ) 1 then
    dyadicWeight (dyadicIdx t) * Real.sqrt (2 * Real.log ((dyadicIdx t : ℝ) + 2)) else 1
  have hW_ae : ∀ t : ℝ, W_loc t =ᵐ[P₀] W_raw t := fun t ↦ by
    filter_upwards [hS_ae] with ω hω; simp only [W_loc, hω, ↓reduceIte]
  have hW_meas : ∀ t ∈ Set.Icc (0 : ℝ) 1, Measurable (W_loc t) := fun t _ ↦ by
    have hm : Measurable (W_raw t) := by
      simp_rw [W_raw, witness_raw_eq]
      exact (measurable_pi_apply 0).add
        (measurable_const.mul (measurable_pi_apply (dyadicIdx t + 1)))
    exact Measurable.ite hS_meas hm measurable_const
  have hW_cont : ∀ ω, ContinuousOn (fun t ↦ W_loc t ω) (Set.Icc (0 : ℝ) 1) := fun ω ↦ by
    by_cases hω : ω ∈ S_dom
    · simp only [W_loc, hω, ↓reduceIte, W_raw]
      obtain ⟨C, hC⟩ := Set.mem_iUnion.mp hω
      have hsum : Summable fun m : ℕ ↦ dyadicWeight m * |ω (m + 1)| :=
        summable_of_sum_range_le (fun m ↦ mul_nonneg (dyadicWeight_pos m).le (abs_nonneg _))
          fun n ↦ Set.mem_iInter.mp hC n
      have hcont_tsum : Continuous fun t : ℝ ↦
          ∑' m : ℕ, dyadicWeight m * dyadicTent m t * ω (m + 1) := by
        refine continuous_tsum (fun m ↦ (continuous_const.mul ?_).mul continuous_const) hsum
          fun m t ↦ ?_
        · exact continuous_const.max (continuous_const.sub
            (((continuous_id.sub continuous_const).abs).div_const _))
        · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (dyadicWeight_pos m),
            abs_of_nonneg (dyadicTent_nonneg m t)]
          have hmul := mul_le_mul_of_nonneg_left (dyadicTent_le_one m t) (dyadicWeight_pos m).le
          rw [mul_one] at hmul
          exact mul_le_mul_of_nonneg_right hmul (abs_nonneg _)
      exact (continuous_const.add hcont_tsum).continuousOn
    · simp only [W_loc, hω, ↓reduceIte]; exact continuousOn_const
  have hcoord_law : ∀ n : ℕ, HasLaw (fun ω : Ω₀ ↦ ω n) (gaussianReal 0 1) P₀ := fun n ↦
    ⟨(measurable_pi_apply n).aemeasurable,
      Measure.infinitePi_map_eval (fun _ : ℕ ↦ gaussianReal 0 1) n⟩
  have hcoord_gauss : ∀ n : ℕ, HasGaussianLaw (fun ω : Ω₀ ↦ ω n) P₀ := fun n ↦
    (hcoord_law n).hasGaussianLaw
  have hcoord_gp : IsGaussianProcess (fun (n : ℕ) (ω : Ω₀) ↦ ω n) P₀ := ⟨fun I ↦
    ((iIndepFun_infinitePi fun (_ : ℕ) ↦
      measurable_id).precomp Subtype.coe_injective).hasGaussianLaw
      fun i : I ↦ hcoord_gauss i.1⟩
  have hW_raw_gauss : IsGaussianProcess (fun t : Set.Icc (0 : ℝ) 1 ↦ W_raw t.1) P₀ :=
    hcoord_gp.of_isGaussianProcess fun t ↦ ⟨{0, dyadicIdx t.1 + 1},
      { toFun := fun x ↦ x ⟨0, by simp⟩ +
            dyadicWeight (dyadicIdx t.1) * dyadicTent (dyadicIdx t.1) t.1 *
              x ⟨dyadicIdx t.1 + 1, by simp⟩
        map_add' := fun x y ↦ by simp; ring
        map_smul' := fun c x ↦ by simp; ring },
      fun ω ↦ witness_raw_eq t.1 ω⟩
  have hW_gauss : IsGaussianProcess (fun t : Set.Icc (0 : ℝ) 1 ↦ W_loc t) P₀ :=
    hW_raw_gauss.congr fun t ↦ (hW_ae t.1).symm
  have hcoord_int : ∀ n : ℕ, ∫ ω : Ω₀, ω n ∂P₀ = 0 := fun n ↦ by
    have hm_ev : Measurable fun ω : Ω₀ ↦ ω n := measurable_pi_apply n
    have heq : ∫ ω : Ω₀, ω n ∂P₀ = ∫ x : ℝ, x ∂(P₀.map fun ω : Ω₀ ↦ ω n) :=
      (integral_map (μ := P₀) hm_ev.aemeasurable
        (measurable_id (α := ℝ)).aestronglyMeasurable).symm
    rw [heq, Measure.infinitePi_map_eval (fun _ : ℕ ↦ gaussianReal 0 1) n,
      integral_id_gaussianReal]
  have hW_mean : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∫ ω, W_loc t ω ∂P₀ = 0 := fun t _ ↦ by
    have hae : W_loc t =ᵐ[P₀] fun ω ↦ ω 0 +
        dyadicWeight (dyadicIdx t) * dyadicTent (dyadicIdx t) t * ω (dyadicIdx t + 1) :=
      (hW_ae t).trans (Filter.Eventually.of_forall (witness_raw_eq t))
    rw [integral_congr_ae hae, integral_add (hcoord_gauss 0).integrable
        ((hcoord_gauss (dyadicIdx t + 1)).integrable.const_mul _),
      integral_const_mul, hcoord_int 0, hcoord_int (dyadicIdx t + 1), mul_zero, add_zero]
  have hW0_ae : W_loc 0 =ᵐ[P₀] fun ω ↦ ω 0 := by
    filter_upwards [hW_ae 0] with ω hω
    have h0 : dyadicTent (dyadicIdx 0) 0 = 0 := dyadicTent_eq_zero_of_notMem fun hmem ↦
      lt_irrefl (0 : ℝ) ((dyadicWeight_pos _).trans hmem.1)
    rw [hω]; dsimp only [W_raw]; rw [witness_raw_eq, h0, mul_zero, zero_mul, add_zero]
  have hW_cov0 : covKernel W_loc P₀ 0 0 = 1 := by
    have hcov_eq : cov[W_loc 0, W_loc 0; P₀] = cov[fun ω : Ω₀ ↦ ω 0, fun ω : Ω₀ ↦ ω 0; P₀] := by
      have hint : ∫ ω, W_loc 0 ω ∂P₀ = ∫ ω, ω 0 ∂P₀ := integral_congr_ae hW0_ae
      refine integral_congr_ae ?_
      filter_upwards [hW0_ae] with ω hω
      rw [hω, hint]
    have hm0 : Measurable fun ω : Ω₀ ↦ ω 0 := measurable_pi_apply 0
    rw [covKernel_apply, hcov_eq, covariance_self hm0.aemeasurable,
      ← variance_id_map hm0.aemeasurable,
      Measure.infinitePi_map_eval (fun _ : ℕ ↦ gaussianReal 0 1) 0, variance_id_gaussianReal]
    rfl
  have hφ_pos : ∀ t ∈ Set.Ioc (0 : ℝ) 1, 0 < φ_loc t := fun t ht ↦ by
    dsimp only [φ_loc]; split_ifs
    exact mul_pos (dyadicWeight_pos _) (Real.sqrt_pos.mpr
      (mul_pos two_pos (Real.log_pos (by linarith : (1 : ℝ) < (dyadicIdx t : ℝ) + 2))))
  have h_ev : ∀ᵐ ω ∂P₀, ∀ q : ℕ, ∀ᶠ m : ℕ in atTop,
      ω (m + 1) / Real.sqrt (2 * Real.log ((m : ℝ) + 2)) < 1 + 1 / ((q : ℝ) + 2) :=
    ae_all_iff.mpr fun q ↦ ae_eventually_div_sqrt_log_lt (lt_add_of_pos_right 1 (by positivity))
  have h_fr : ∀ᵐ ω ∂P₀, ∀ q : ℕ, ∃ᶠ m : ℕ in atTop,
      1 - 1 / ((q : ℝ) + 2) < ω (m + 1) / Real.sqrt (2 * Real.log ((m : ℝ) + 2)) :=
    ae_all_iff.mpr fun q ↦ ae_frequently_lt_div_sqrt_log
      (by have : (1 : ℝ) / ((q : ℝ) + 2) ≤ 1 / 2 :=
            one_div_le_one_div_of_le (by norm_num) (by linarith)
          linarith)
      (by linarith [show (0 : ℝ) < 1 / ((q : ℝ) + 2) by positivity])
  have hW_loc : ∀ᵐ ω ∂P₀,
      Filter.limsup (fun t ↦ (((W_loc t ω - W_loc 0 ω) / φ_loc t : ℝ) : EReal))
        (nhdsWithin 0 (Set.Ioi 0)) = 1 := by
    filter_upwards [hS_ae, h_ev, h_fr] with ω hωS hω_ev hω_fr
    have hratio : ∀ {t : ℝ}, t ∈ Set.Ioc (0 : ℝ) 1 →
        (W_loc t ω - W_loc 0 ω) / φ_loc t = dyadicTent (dyadicIdx t) t *
          (ω (dyadicIdx t + 1) / Real.sqrt (2 * Real.log ((dyadicIdx t : ℝ) + 2))) := by
      intro t ht
      have h0 : dyadicTent (dyadicIdx 0) 0 = 0 := dyadicTent_eq_zero_of_notMem fun hmem ↦
        lt_irrefl (0 : ℝ) ((dyadicWeight_pos _).trans hmem.1)
      have hWt : W_loc t ω = ω 0 +
          dyadicWeight (dyadicIdx t) * dyadicTent (dyadicIdx t) t * ω (dyadicIdx t + 1) := by
        simp only [W_loc, hωS, ↓reduceIte, W_raw, witness_raw_eq]
      have hW0 : W_loc 0 ω = ω 0 := by
        simp only [W_loc, hωS, ↓reduceIte, W_raw, witness_raw_eq, h0, mul_zero, zero_mul, add_zero]
      have hφt : φ_loc t =
          dyadicWeight (dyadicIdx t) * Real.sqrt (2 * Real.log ((dyadicIdx t : ℝ) + 2)) := by
        dsimp only [φ_loc]; split_ifs; rfl
      rw [hWt, hW0, hφt]
      field_simp [(dyadicWeight_pos (dyadicIdx t)).ne']; ring
    refine le_antisymm (witness_ereal_le_of_forall_add_pos fun ε hε ↦ ?_)
      (witness_ereal_ge_of_forall_sub_pos fun ε hε ↦ ?_)
    · obtain ⟨q, hq⟩ := exists_nat_one_div_lt hε
      have hq1 : (1 : ℝ) / ((q : ℝ) + 2) ≤ 1 / ((q : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      have hq2 : 1 / ((q : ℝ) + 2) < ε := hq1.trans_lt (by simpa [one_div] using hq)
      refine Filter.limsup_le_of_le (by isBoundedDefault) ?_
      filter_upwards [Ioc_mem_nhdsGT zero_lt_one, tendsto_dyadicIdx.eventually (hω_ev q)] with
        t ht hlt
      rw [EReal.coe_le_coe_iff, hratio ht]
      have htent0 := dyadicTent_nonneg (dyadicIdx t) t
      have htent1 := dyadicTent_le_one (dyadicIdx t) t
      rcases le_total (ω (dyadicIdx t + 1) / Real.sqrt (2 * Real.log ((dyadicIdx t : ℝ) + 2))) 0
        with hz | hz
      · exact (mul_nonpos_of_nonneg_of_nonpos htent0 hz).trans (by linarith)
      · exact (mul_le_of_le_one_left hz htent1).trans (by linarith)
    · obtain ⟨q, hq⟩ := exists_nat_one_div_lt hε
      have hq1 : (1 : ℝ) / ((q : ℝ) + 2) ≤ 1 / ((q : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      have hq2 : 1 / ((q : ℝ) + 2) < ε := hq1.trans_lt (by simpa [one_div] using hq)
      have htend_mid : Tendsto dyadicMidpoint atTop (nhdsWithin 0 (Set.Ioi 0)) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
          (Filter.Eventually.of_forall fun m ↦ (dyadicMidpoint_mem_Ioc m).1)
        have hpow := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
          (by norm_num) (by norm_num)).comp (tendsto_add_atTop_nat 1)
        change Tendsto (fun m : ℕ ↦ (3 / 2 : ℝ) * (1 / 2 : ℝ) ^ (m + 1)) atTop (𝓝 0)
        simpa only [mul_zero, Function.comp_def] using
          (tendsto_const_nhds (x := (3 / 2 : ℝ))).mul hpow
      refine Filter.le_limsup_of_frequently_le ?_ (by isBoundedDefault)
      by_contra hnot
      rw [Filter.not_frequently] at hnot
      obtain ⟨m, hm_fr, hm_not⟩ := ((hω_fr q).and_eventually (htend_mid.eventually hnot)).exists
      apply hm_not
      rw [EReal.coe_le_coe_iff, hratio (dyadicMidpoint_mem_Ioc m), dyadicIdx_midpoint]
      have htent_mid : dyadicTent m (dyadicMidpoint m) = 1 := by simp [dyadicTent]
      rw [htent_mid, one_mul]
      linarith
  have hex := exists_areIndependentCopiesOnIcc hW_gauss hW_meas hW_cont 2
  let Ω := Fin 3 → Ω₀
  let P : Measure Ω := Measure.pi fun _ ↦ P₀
  let η₀' : ℝ → Ω → ℝ := fun t ω ↦ W_loc t (ω 0)
  let η : Fin 2 → ℝ → Ω → ℝ := fun i t ω ↦ W_loc t (ω i.succ)
  obtain ⟨hη₀'_gauss, hη₀'_meas, hη₀'_cont, h_copies, h_law0⟩ := hex
  have hη₀'_mean : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∫ ω, η₀' t ω ∂P = 0 := fun t ht ↦ by
    let ev : (Set.Icc (0 : ℝ) 1 → ℝ) → ℝ := fun f ↦ f ⟨t, ht⟩
    have hev : Measurable ev := measurable_pi_apply (⟨t, ht⟩ : Set.Icc (0 : ℝ) 1)
    have hm₀' : Measurable (fun ω (r : Set.Icc (0 : ℝ) 1) ↦ η₀' r.1 ω) :=
      measurable_pi_iff.mpr fun r ↦ hη₀'_meas r.1 r.2
    have hm₀ : Measurable (fun ω (r : Set.Icc (0 : ℝ) 1) ↦ W_loc r.1 ω) :=
      measurable_pi_iff.mpr fun r ↦ hW_meas r.1 r.2
    have h1 := (integral_map (μ := P) hm₀'.aemeasurable hev.aestronglyMeasurable).symm
    have h0 := (integral_map (μ := P₀) hm₀.aemeasurable hev.aestronglyMeasurable).symm
    change ∫ ω, η₀' t ω ∂P = _ at h1
    change ∫ ω, W_loc t ω ∂P₀ = _ at h0
    rw [h1, h_law0, ← h0, hW_mean t ht]
  have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := Set.left_mem_Icc.mpr zero_le_one
  have hη₀'_cov0 : 0 < covKernel η₀' P 0 0 := by
    let ev : (Set.Icc (0 : ℝ) 1 → ℝ) → ℝ := fun f ↦ f ⟨0, h0_mem⟩
    have hev : Measurable ev := measurable_pi_apply (⟨0, h0_mem⟩ : Set.Icc (0 : ℝ) 1)
    have hm₀' : Measurable (fun ω (r : Set.Icc (0 : ℝ) 1) ↦ η₀' r.1 ω) :=
      measurable_pi_iff.mpr fun r ↦ hη₀'_meas r.1 r.2
    have hm₀ : Measurable (fun ω (r : Set.Icc (0 : ℝ) 1) ↦ W_loc r.1 ω) :=
      measurable_pi_iff.mpr fun r ↦ hW_meas r.1 r.2
    have h1 := (covariance_map (μ := P) hev.aestronglyMeasurable hev.aestronglyMeasurable
      hm₀'.aemeasurable).symm
    have h0 := (covariance_map (μ := P₀) hev.aestronglyMeasurable hev.aestronglyMeasurable
      hm₀.aemeasurable).symm
    change cov[η₀' 0, η₀' 0; P] = _ at h1
    change cov[W_loc 0, W_loc 0; P₀] = _ at h0
    rw [covKernel_apply, h1, h_law0, ← h0, ← covKernel_apply, hW_cov0]
    exact zero_lt_one
  have hη₀'_loc : ∀ᵐ ω ∂P,
      Filter.limsup (fun t ↦ (((η₀' t ω - η₀' 0 ω) / φ_loc t : ℝ) : EReal))
        (nhdsWithin 0 (Set.Ioi 0)) = 1 :=
    ae_localModulus_eq_one_of_path_map_eq zero_lt_one hφ_pos hη₀'_meas hW_meas hη₀'_cont hW_cont
      h_law0 hW_loc
  exact ⟨Ω, inferInstance, P, η₀', η, φ_loc, inferInstance, hη₀'_gauss, hη₀'_mean, hη₀'_meas,
    hη₀'_cont, hη₀'_cov0, hφ_pos, h_copies, hη₀'_loc,
    localModulus_chiSquare (by norm_num) hη₀'_gauss hη₀'_mean hη₀'_meas hη₀'_cont hη₀'_cov0
      zero_lt_one hφ_pos h_copies hη₀'_loc⟩

end Papers.arxiv_2106_00542
