module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Amouch, Otmane Benchiheb, "On
   super-recurrent operators", arXiv:2102.12170v1, https://arxiv.org/abs/2102.12170v1. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Operator.Banach
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2102_12170.NonSeparablePhaseEstimates

import Mathlib.Data.Nat.Pairing
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

/-!
# Dyadic Drift Vectors and Block Schedule for the Non-Separable Counterexample

This module provides the dyadic $L^2([0, 1))$ norm bridge, the block schedule
`(nsN k, nsS k, nsB k)` along a dense rational complex sequence `denseRatComplexSeq`, the index
map `nsM0`, and the drift vectors `vVec`, `y01Vec`, `y02Vec` in `K0Space` (`main.tex` L671–710;
see `NonSeparableCounterexample.lean`).
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal Topology

namespace Papers.arxiv_2102_12170

section L2DyadicBridge

/-- Piecewise constant complex function equal to `a m` on `dyadicInterval m` and `0` elsewhere.
-/
noncomputable def dyadicStepFun (a : ℕ → ℂ) (x : ℝ) : ℂ :=
  ∑' m : ℕ, (dyadicInterval m).indicator (fun _ ↦ a m) x

private lemma dyadicStepFun_term_eq_zero_of_ne {a : ℕ → ℂ} {m m' : ℕ} (hne : m' ≠ m) {x : ℝ}
    (hx : x ∈ dyadicInterval m) : (dyadicInterval m').indicator (fun _ ↦ a m') x = 0 := by
  have hnot : x ∉ dyadicInterval m' :=
    Set.disjoint_left.mp (dyadicInterval_pairwiseDisjoint hne.symm) hx
  simp [hnot]

lemma dyadicStepFun_of_mem {a : ℕ → ℂ} {m : ℕ} {x : ℝ} (hx : x ∈ dyadicInterval m) :
    dyadicStepFun a x = a m := by
  dsimp [dyadicStepFun]
  rw [tsum_eq_single m fun m' hne ↦ dyadicStepFun_term_eq_zero_of_ne hne hx]
  simp [hx]

lemma dyadicStepFun_of_not_mem {a : ℕ → ℂ} {x : ℝ} (hx : x ∉ ⋃ m : ℕ, dyadicInterval m) :
    dyadicStepFun a x = 0 := by
  dsimp [dyadicStepFun]
  have hzero : ∀ m : ℕ, (dyadicInterval m).indicator (fun _ ↦ a m) x = 0 := fun m ↦ by
    have hnot : x ∉ dyadicInterval m := fun hm ↦ hx (Set.mem_iUnion.mpr ⟨m, hm⟩)
    simp [hnot]
  simp only [hzero, tsum_zero]

lemma dyadicStepFun_add (a b : ℕ → ℂ) (x : ℝ) :
    dyadicStepFun (fun m ↦ a m + b m) x = dyadicStepFun a x + dyadicStepFun b x := by
  by_cases hx : ∃ m : ℕ, x ∈ dyadicInterval m
  · obtain ⟨m, hm⟩ := hx
    rw [dyadicStepFun_of_mem hm, dyadicStepFun_of_mem hm, dyadicStepFun_of_mem hm]
  · have hnot : x ∉ ⋃ m : ℕ, dyadicInterval m := by simpa using hx
    rw [dyadicStepFun_of_not_mem hnot, dyadicStepFun_of_not_mem hnot,
      dyadicStepFun_of_not_mem hnot, add_zero]

lemma dyadicStepFun_smul (c : ℂ) (a : ℕ → ℂ) (x : ℝ) :
    dyadicStepFun (fun m ↦ c * a m) x = c * dyadicStepFun a x := by
  by_cases hx : ∃ m : ℕ, x ∈ dyadicInterval m
  · obtain ⟨m, hm⟩ := hx
    rw [dyadicStepFun_of_mem hm, dyadicStepFun_of_mem hm]
  · have hnot : x ∉ ⋃ m : ℕ, dyadicInterval m := by simpa using hx
    rw [dyadicStepFun_of_not_mem hnot, dyadicStepFun_of_not_mem hnot, mul_zero]

lemma measurable_dyadicStepFun (a : ℕ → ℂ) : Measurable (dyadicStepFun a) := by
  let S : ℕ → ℝ → ℂ := fun N x ↦ ∑ m ∈ Finset.range N, (dyadicInterval m).indicator (fun _ ↦ a m) x
  have hmeas : ∀ N : ℕ, Measurable (S N) := fun N ↦
    Finset.measurable_sum (Finset.range N) fun m _ ↦
      measurable_const.indicator (measurableSet_dyadicInterval m)
  have hlim : Tendsto S atTop (𝓝 (dyadicStepFun a)) := by
    rw [tendsto_pi_nhds]
    intro x
    by_cases hx : ∃ m : ℕ, x ∈ dyadicInterval m
    · obtain ⟨m₀, hm₀⟩ := hx
      have hval : dyadicStepFun a x = a m₀ := dyadicStepFun_of_mem hm₀
      have hev : ∀ᶠ N in atTop, S N x = dyadicStepFun a x := by
        rw [eventually_atTop]
        refine ⟨m₀ + 1, fun N hN ↦ ?_⟩
        rw [hval]
        dsimp [S]
        rw [Finset.sum_eq_single m₀
          (fun m' _ hne ↦ dyadicStepFun_term_eq_zero_of_ne hne hm₀)
          (fun hnot ↦ False.elim (hnot (Finset.mem_range.mpr (by omega))))]
        simp [hm₀]
      exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
    · have hnot : x ∉ ⋃ m : ℕ, dyadicInterval m := by simpa using hx
      have hval : dyadicStepFun a x = 0 := dyadicStepFun_of_not_mem hnot
      have hev : ∀ N : ℕ, S N x = dyadicStepFun a x := fun N ↦ by
        rw [hval]
        dsimp [S]
        exact Finset.sum_eq_zero fun m _ ↦ by
          have hm : x ∉ dyadicInterval m := fun hmem ↦ hx ⟨m, hmem⟩
          simp [hm]
      exact tendsto_const_nhds.congr fun N ↦ (hev N).symm
  exact measurable_of_tendsto_metrizable hmeas hlim

private lemma lintegral_enorm_sq_eq_tsum {g : ℝ → ℂ} (_hg : AEStronglyMeasurable g k0Measure) :
    ∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ) ∂k0Measure =
      ∑' m : ℕ, ∫⁻ x in dyadicInterval m, ‖g x‖ₑ ^ (2 : ℝ) ∂k0Measure := by
  have hae_mem : ∀ᵐ x ∂k0Measure, x ∈ ⋃ m : ℕ, dyadicInterval m := by
    rw [ae_iff]
    exact k0Measure_compl_iUnion_dyadicInterval
  have hcongr : (fun x ↦ ‖g x‖ₑ ^ (2 : ℝ)) =ᵐ[k0Measure]
      (⋃ m : ℕ, dyadicInterval m).indicator fun x ↦ ‖g x‖ₑ ^ (2 : ℝ) := by
    filter_upwards [hae_mem] with x hx
    simp [hx]
  rw [lintegral_congr_ae hcongr,
    lintegral_indicator (MeasurableSet.iUnion measurableSet_dyadicInterval),
    lintegral_iUnion measurableSet_dyadicInterval dyadicInterval_pairwiseDisjoint]

lemma norm_sq_k0Space (h : K0Space) :
    ‖h‖ ^ 2 = (∫⁻ x, ‖h x‖ₑ ^ (2 : ℝ) ∂k0Measure).toReal := by
  have hae := (MeasureTheory.Lp.memLp h).aestronglyMeasurable
  have h1 : eLpNorm (h : ℝ → ℂ) 2 k0Measure =
      (∫⁻ x, ‖h x‖ₑ ^ (2 : ℝ) ∂k0Measure) ^ (1 / 2 : ℝ) := by
    simpa [ENNReal.toReal_ofNat] using
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (p := 2) (by norm_num) (by norm_num) hae
  have h2 : (eLpNorm (h : ℝ → ℂ) 2 k0Measure) ^ (2 : ℝ) =
      ∫⁻ x, ‖h x‖ₑ ^ (2 : ℝ) ∂k0Measure := by
    rw [h1, ← ENNReal.rpow_mul]
    norm_num
  calc ‖h‖ ^ 2 = (eLpNorm (h : ℝ → ℂ) 2 k0Measure).toReal ^ (2 : ℝ) := by
        rw [MeasureTheory.Lp.norm_def, Real.rpow_two]
    _ = ((eLpNorm (h : ℝ → ℂ) 2 k0Measure) ^ (2 : ℝ)).toReal := ENNReal.toReal_rpow _ _
    _ = (∫⁻ x, ‖h x‖ₑ ^ (2 : ℝ) ∂k0Measure).toReal := by rw [h2]

lemma memLp_two_of_dyadic_bound {f : ℝ → ℂ} (hf : Measurable f) {c : ℕ → ℝ}
    (hc0 : ∀ m, 0 ≤ c m) (hbd : ∀ m x, x ∈ dyadicInterval m → ‖f x‖ ^ 2 ≤ c m)
    (hs : Summable fun m ↦ c m * (1 / 2 : ℝ) ^ (m + 1)) :
    MemLp f 2 k0Measure := by
  rw [MeasureTheory.memLp_iff,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (p := 2) (by norm_num) (by norm_num)
      hf.aestronglyMeasurable,
    ENNReal.toReal_ofNat, lintegral_enorm_sq_eq_tsum hf.aestronglyMeasurable]
  have htsum : (∑' m : ℕ, ∫⁻ x in dyadicInterval m, ‖f x‖ₑ ^ (2 : ℝ) ∂k0Measure) ≤
      ENNReal.ofReal (∑' m : ℕ, c m * (1 / 2 : ℝ) ^ (m + 1)) := by
    have hterm : ∀ m : ℕ, ∫⁻ x in dyadicInterval m, ‖f x‖ₑ ^ (2 : ℝ) ∂k0Measure ≤
        ENNReal.ofReal (c m * (1 / 2 : ℝ) ^ (m + 1)) := fun m ↦ by
      have hle : ∫⁻ x in dyadicInterval m, ‖f x‖ₑ ^ (2 : ℝ) ∂k0Measure ≤
          ∫⁻ _ in dyadicInterval m, ENNReal.ofReal (c m) ∂k0Measure := by
        refine setLIntegral_mono_ae' (measurableSet_dyadicInterval m)
          (Eventually.of_forall fun x hx ↦ ?_)
        rw [show (‖f x‖ₑ : ℝ≥0∞) ^ (2 : ℝ) = (‖f x‖ₑ ^ 2) by norm_cast,
          ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (hbd m x hx)
      refine hle.trans_eq ?_
      rw [setLIntegral_const, k0Measure_dyadicInterval, ← ENNReal.ofReal_mul (hc0 m)]
    calc ∑' m : ℕ, ∫⁻ x in dyadicInterval m, ‖f x‖ₑ ^ (2 : ℝ) ∂k0Measure
        ≤ ∑' m : ℕ, ENNReal.ofReal (c m * (1 / 2 : ℝ) ^ (m + 1)) := tsum_le_tsum hterm
      _ = ENNReal.ofReal (∑' m : ℕ, c m * (1 / 2 : ℝ) ^ (m + 1)) := by
          rw [ENNReal.ofReal_tsum_of_nonneg (fun m ↦ mul_nonneg (hc0 m) (by positivity)) hs]
  refine lt_of_le_of_lt (ENNReal.rpow_le_rpow htsum (by norm_num)) ?_
  exact (ENNReal.rpow_lt_top_iff_of_pos (by norm_num)).mpr ENNReal.ofReal_lt_top

lemma norm_sq_le_of_ae_dyadic_bound {h : K0Space} {f : ℝ → ℂ} (hae : (h : ℝ → ℂ) =ᵐ[k0Measure] f)
    {c : ℕ → ℝ} (hc0 : ∀ m, 0 ≤ c m) (hbd : ∀ m x, x ∈ dyadicInterval m → ‖f x‖ ^ 2 ≤ c m)
    (hs : Summable fun m ↦ c m * (1 / 2 : ℝ) ^ (m + 1)) :
    ‖h‖ ^ 2 ≤ ∑' m : ℕ, c m * (1 / 2 : ℝ) ^ (m + 1) := by
  rw [norm_sq_k0Space, lintegral_enorm_sq_eq_tsum (MeasureTheory.Lp.memLp h).aestronglyMeasurable]
  have hle : (∑' m : ℕ, ∫⁻ x in dyadicInterval m, ‖h x‖ₑ ^ (2 : ℝ) ∂k0Measure) ≤
      ENNReal.ofReal (∑' m : ℕ, c m * (1 / 2 : ℝ) ^ (m + 1)) := by
    have hterm : ∀ m : ℕ, ∫⁻ x in dyadicInterval m, ‖h x‖ₑ ^ (2 : ℝ) ∂k0Measure ≤
        ENNReal.ofReal (c m * (1 / 2 : ℝ) ^ (m + 1)) := fun m ↦ by
      have hmon : ∫⁻ x in dyadicInterval m, ‖h x‖ₑ ^ (2 : ℝ) ∂k0Measure ≤
          ∫⁻ _ in dyadicInterval m, ENNReal.ofReal (c m) ∂k0Measure := by
        refine setLIntegral_mono_ae' (measurableSet_dyadicInterval m) ?_
        filter_upwards [hae] with x hx hxm
        rw [hx, show (‖f x‖ₑ : ℝ≥0∞) ^ (2 : ℝ) = (‖f x‖ₑ ^ 2) by norm_cast,
          ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (hbd m x hxm)
      refine hmon.trans_eq ?_
      rw [setLIntegral_const, k0Measure_dyadicInterval, ← ENNReal.ofReal_mul (hc0 m)]
    calc ∑' m : ℕ, ∫⁻ x in dyadicInterval m, ‖h x‖ₑ ^ (2 : ℝ) ∂k0Measure
        ≤ ∑' m : ℕ, ENNReal.ofReal (c m * (1 / 2 : ℝ) ^ (m + 1)) := tsum_le_tsum hterm
      _ = ENNReal.ofReal (∑' m : ℕ, c m * (1 / 2 : ℝ) ^ (m + 1)) := by
          rw [ENNReal.ofReal_tsum_of_nonneg (fun m ↦ mul_nonneg (hc0 m) (by positivity)) hs]
  have hsum_nn : 0 ≤ ∑' m : ℕ, c m * (1 / 2 : ℝ) ^ (m + 1) :=
    tsum_nonneg fun m ↦ mul_nonneg (hc0 m) (by positivity)
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq (ENNReal.toReal_ofReal hsum_nn)

lemma norm_sq_ge_of_ae_dyadicInterval {h : K0Space} {m : ℕ} {L : ℝ} (hL : 0 ≤ L)
    (hae : ∀ᵐ x ∂k0Measure, x ∈ dyadicInterval m → L ≤ ‖h x‖) :
    L ^ 2 * (1 / 2 : ℝ) ^ (m + 1) ≤ ‖h‖ ^ 2 := by
  rw [norm_sq_k0Space, lintegral_enorm_sq_eq_tsum (MeasureTheory.Lp.memLp h).aestronglyMeasurable]
  have hlin_ne : (∑' k : ℕ, ∫⁻ x in dyadicInterval k, ‖h x‖ₑ ^ (2 : ℝ) ∂k0Measure) ≠ ⊤ := by
    rw [← lintegral_enorm_sq_eq_tsum (MeasureTheory.Lp.memLp h).aestronglyMeasurable]
    have hel : eLpNorm (h : ℝ → ℂ) 2 k0Measure < ⊤ := (MeasureTheory.Lp.memLp h).eLpNorm_lt_top
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
      (MeasureTheory.Lp.memLp h).aestronglyMeasurable, ENNReal.toReal_ofNat] at hel
    by_contra htop
    rw [htop, ENNReal.top_rpow_of_pos (by norm_num)] at hel
    exact hel.false
  have hle : ENNReal.ofReal (L ^ 2 * (1 / 2 : ℝ) ^ (m + 1)) ≤
      ∑' k : ℕ, ∫⁻ x in dyadicInterval k, ‖h x‖ₑ ^ (2 : ℝ) ∂k0Measure := by
    have hsingle : ENNReal.ofReal (L ^ 2 * (1 / 2 : ℝ) ^ (m + 1)) ≤
        ∫⁻ x in dyadicInterval m, ‖h x‖ₑ ^ (2 : ℝ) ∂k0Measure := by
      have hconst : ENNReal.ofReal (L ^ 2 * (1 / 2 : ℝ) ^ (m + 1)) =
          ∫⁻ _ in dyadicInterval m, ENNReal.ofReal (L ^ 2) ∂k0Measure := by
        rw [setLIntegral_const, k0Measure_dyadicInterval, ← ENNReal.ofReal_mul (sq_nonneg L)]
      rw [hconst]
      refine setLIntegral_mono_ae' (measurableSet_dyadicInterval m) ?_
      filter_upwards [hae] with x hx hxm
      rw [show (‖h x‖ₑ : ℝ≥0∞) ^ (2 : ℝ) = (‖h x‖ₑ ^ 2) by norm_cast,
        ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (sq_le_sq' (by linarith [hx hxm]) (hx hxm))
    exact hsingle.trans (le_tsum (fun k ↦ ∫⁻ x in dyadicInterval k, ‖h x‖ₑ ^ (2 : ℝ) ∂k0Measure) m)
  calc L ^ 2 * (1 / 2 : ℝ) ^ (m + 1)
      = (ENNReal.ofReal (L ^ 2 * (1 / 2 : ℝ) ^ (m + 1))).toReal :=
        (ENNReal.toReal_ofReal (mul_nonneg (sq_nonneg L) (by positivity))).symm
    _ ≤ (∑' k : ℕ, ∫⁻ x in dyadicInterval k, ‖h x‖ₑ ^ (2 : ℝ) ∂k0Measure).toReal :=
        ENNReal.toReal_mono hlin_ne hle

end L2DyadicBridge

section ScaleAndSchedule

/-- Dyadic weight `scalePow m = 2^(m/2 + 1) / (m + 1)` with `scalePow m ^ 2 * 2^(-(m+1)) ∈ [1, 2]`.
-/
noncomputable def scalePow (m : ℕ) : ℝ :=
  (2 : ℝ) ^ (m / 2 + 1) / ((m : ℝ) + 1)

lemma scalePow_nonneg (m : ℕ) : 0 ≤ scalePow m := by
  dsimp [scalePow]; positivity

lemma scalePow_sq_mul_half_pow_ge (m : ℕ) :
    1 / ((m : ℝ) + 1) ^ 2 ≤ (scalePow m) ^ 2 * (1 / 2 : ℝ) ^ (m + 1) := by
  dsimp [scalePow]
  have h1 : m + 1 ≤ 2 * (m / 2 + 1) := by omega
  have h2 : (2 : ℝ) ^ (m + 1) ≤ ((2 : ℝ) ^ (m / 2 + 1)) ^ 2 := by
    rw [← pow_mul, mul_comm (m / 2 + 1) 2]
    exact pow_le_pow_right₀ (by norm_num) h1
  have hpow : 1 ≤ ((2 : ℝ) ^ (m / 2 + 1)) ^ 2 * (1 / 2 : ℝ) ^ (m + 1) := by
    calc (1 : ℝ) = (2 : ℝ) ^ (m + 1) * (1 / 2 : ℝ) ^ (m + 1) := by rw [← mul_pow]; norm_num
      _ ≤ ((2 : ℝ) ^ (m / 2 + 1)) ^ 2 * (1 / 2 : ℝ) ^ (m + 1) :=
          mul_le_mul_of_nonneg_right h2 (by positivity)
  rw [div_pow, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right hpow (by positivity)

lemma scalePow_sq_mul_half_pow_le (m : ℕ) :
    (scalePow m) ^ 2 * (1 / 2 : ℝ) ^ (m + 1) ≤ 2 / ((m : ℝ) + 1) ^ 2 := by
  dsimp [scalePow]
  have h1 : 2 * (m / 2 + 1) ≤ m + 2 := by omega
  have h2 : ((2 : ℝ) ^ (m / 2 + 1)) ^ 2 ≤ (2 : ℝ) ^ (m + 2) := by
    rw [← pow_mul, mul_comm (m / 2 + 1) 2]
    exact pow_le_pow_right₀ (by norm_num) h1
  have hpow : ((2 : ℝ) ^ (m / 2 + 1)) ^ 2 * (1 / 2 : ℝ) ^ (m + 1) ≤ 2 := by
    calc ((2 : ℝ) ^ (m / 2 + 1)) ^ 2 * (1 / 2 : ℝ) ^ (m + 1)
        ≤ (2 : ℝ) ^ (m + 2) * (1 / 2 : ℝ) ^ (m + 1) :=
          mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = 2 * ((2 : ℝ) ^ (m + 1) * (1 / 2 : ℝ) ^ (m + 1)) := by
          rw [pow_succ']; ring
      _ = 2 := by rw [← mul_pow]; norm_num
  rw [div_pow, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right hpow (by positivity)

private lemma sum_Ico_inv_sq_le_bound (N K : ℕ) (hN : 1 ≤ N) :
    ∑ m ∈ Finset.Ico N (N + K), 1 / ((m : ℝ) + 1) ^ 2 ≤ (N : ℝ)⁻¹ - ((N + K : ℕ) : ℝ)⁻¹ := by
  induction K with
  | zero => simp
  | succ k ih =>
    rw [← add_assoc, Finset.sum_Ico_succ_top (by omega)]
    have hstep : 1 / (((N + k : ℕ) : ℝ) + 1) ^ 2 ≤
        ((N + k : ℕ) : ℝ)⁻¹ - (((N + k + 1 : ℕ) : ℝ))⁻¹ := by
      have hpos1 : (0 : ℝ) < ((N + k : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N + k)
      have hpos2 : (0 : ℝ) < ((N + k : ℕ) : ℝ) + 1 := by linarith
      have hid : ((N + k : ℕ) : ℝ)⁻¹ - (((N + k + 1 : ℕ) : ℝ))⁻¹ =
          (((N + k : ℕ) : ℝ) * (((N + k : ℕ) : ℝ) + 1))⁻¹ := by
        push_cast; field_simp; ring
      rw [one_div, hid, inv_le_inv₀ (by positivity) (by positivity)]
      nlinarith
    calc (∑ m ∈ Finset.Ico N (N + k), 1 / ((m : ℝ) + 1) ^ 2) + 1 / (((N + k : ℕ) : ℝ) + 1) ^ 2
        ≤ ((N : ℝ)⁻¹ - ((N + k : ℕ) : ℝ)⁻¹) +
            (((N + k : ℕ) : ℝ)⁻¹ - (((N + k + 1 : ℕ) : ℝ))⁻¹) := add_le_add ih hstep
      _ = (N : ℝ)⁻¹ - ((N + (k + 1) : ℕ) : ℝ)⁻¹ := by push_cast; ring

lemma summable_inv_sq : Summable fun m : ℕ ↦ 1 / ((m : ℝ) + 1) ^ 2 := by
  refine summable_of_sum_range_le (c := 2) (fun _ ↦ by positivity) fun L ↦ ?_
  rcases L with _ | L
  · simp
  · rw [Finset.sum_range_succ']
    have h0 : 1 / (((0 : ℕ) : ℝ) + 1) ^ 2 = 1 := by norm_num
    have hrest : (∑ k ∈ Finset.range L, 1 / (((k + 1 : ℕ) : ℝ) + 1) ^ 2) ≤ 1 := by
      have heq : (∑ k ∈ Finset.range L, 1 / (((k + 1 : ℕ) : ℝ) + 1) ^ 2) =
          ∑ m ∈ Finset.Ico 1 (1 + L), 1 / ((m : ℝ) + 1) ^ 2 := by
        rw [show Finset.Ico 1 (1 + L) = Finset.Ico (0 + 1) (L + 1) by simp [Nat.add_comm],
          ← Finset.sum_Ico_add' (fun m : ℕ ↦ 1 / ((m : ℝ) + 1) ^ 2) 0 L 1, Nat.Ico_zero_eq_range]
      rw [heq]
      have h1 := sum_Ico_inv_sq_le_bound 1 L le_rfl
      have hpos : (0 : ℝ) ≤ ((1 + L : ℕ) : ℝ)⁻¹ := by positivity
      rw [Nat.cast_one, inv_one] at h1
      linarith
    linarith

lemma tsum_inv_sq_le_two : (∑' m : ℕ, 1 / ((m : ℝ) + 1) ^ 2) ≤ 2 := by
  refine summable_inv_sq.tsum_le_of_sum_range_le fun L ↦ ?_
  rcases L with _ | L
  · simp
  · rw [Finset.sum_range_succ']
    have h0 : 1 / (((0 : ℕ) : ℝ) + 1) ^ 2 = 1 := by norm_num
    have hrest : (∑ k ∈ Finset.range L, 1 / (((k + 1 : ℕ) : ℝ) + 1) ^ 2) ≤ 1 := by
      have heq : (∑ k ∈ Finset.range L, 1 / (((k + 1 : ℕ) : ℝ) + 1) ^ 2) =
          ∑ m ∈ Finset.Ico 1 (1 + L), 1 / ((m : ℝ) + 1) ^ 2 := by
        rw [show Finset.Ico 1 (1 + L) = Finset.Ico (0 + 1) (L + 1) by simp [Nat.add_comm],
          ← Finset.sum_Ico_add' (fun m : ℕ ↦ 1 / ((m : ℝ) + 1) ^ 2) 0 L 1, Nat.Ico_zero_eq_range]
      rw [heq]
      have h1 := sum_Ico_inv_sq_le_bound 1 L le_rfl
      have hpos : (0 : ℝ) ≤ ((1 + L : ℕ) : ℝ)⁻¹ := by positivity
      rw [Nat.cast_one, inv_one] at h1
      linarith
    linarith

lemma tsum_inv_sq_Ico_le {N B : ℕ} (hN : 1 ≤ N) :
    (∑' m : ℕ, if N ≤ m ∧ m < B then 1 / ((m : ℝ) + 1) ^ 2 else 0) ≤ (N : ℝ)⁻¹ := by
  have hs : Summable fun m : ℕ ↦ if N ≤ m ∧ m < B then 1 / ((m : ℝ) + 1) ^ 2 else 0 :=
    Summable.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
      (fun m ↦ by split_ifs <;> [exact le_rfl; positivity]) summable_inv_sq
  refine hs.tsum_le_of_sum_range_le fun L ↦ ?_
  by_cases hNL : N ≤ L
  · obtain ⟨K, rfl⟩ := Nat.exists_eq_add_of_le hNL
    have hsub : (Finset.range (N + K)).filter (fun m ↦ N ≤ m ∧ m < B) ⊆ Finset.Ico N (N + K) := by
      intro m hm; rw [Finset.mem_filter, Finset.mem_range] at hm
      exact Finset.mem_Ico.mpr ⟨hm.2.1, hm.1⟩
    rw [← Finset.sum_filter]
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity).trans ?_
    have h1 := sum_Ico_inv_sq_le_bound N K hN
    have hpos : (0 : ℝ) ≤ ((N + K : ℕ) : ℝ)⁻¹ := by positivity
    linarith
  · rw [Finset.sum_eq_zero]
    · positivity
    · intro m hm
      rw [Finset.mem_range] at hm
      have : ¬ (N ≤ m ∧ m < B) := by omega
      simp [this]

lemma tsum_inv_sq_ge_le {N : ℕ} (hN : 1 ≤ N) :
    (∑' m : ℕ, if N ≤ m then 1 / ((m : ℝ) + 1) ^ 2 else 0) ≤ (N : ℝ)⁻¹ := by
  have hs : Summable fun m : ℕ ↦ if N ≤ m then 1 / ((m : ℝ) + 1) ^ 2 else 0 :=
    Summable.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
      (fun m ↦ by split_ifs <;> [exact le_rfl; positivity]) summable_inv_sq
  refine hs.tsum_le_of_sum_range_le fun L ↦ ?_
  by_cases hNL : N ≤ L
  · obtain ⟨K, rfl⟩ := Nat.exists_eq_add_of_le hNL
    have hsub : (Finset.range (N + K)).filter (fun m ↦ N ≤ m) ⊆ Finset.Ico N (N + K) := by
      intro m hm; rw [Finset.mem_filter, Finset.mem_range] at hm
      exact Finset.mem_Ico.mpr ⟨hm.2, hm.1⟩
    rw [← Finset.sum_filter]
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity).trans ?_
    have h1 := sum_Ico_inv_sq_le_bound N K hN
    have hpos : (0 : ℝ) ≤ ((N + K : ℕ) : ℝ)⁻¹ := by positivity
    linarith
  · rw [Finset.sum_eq_zero]
    · positivity
    · intro m hm
      rw [Finset.mem_range] at hm
      have : ¬ N ≤ m := by omega
      simp [this]

/-- Dense sequence of Gaussian rationals where each rational pair repeats infinitely often along
`Nat.pair r₀ K`. -/
noncomputable def denseRatComplexSeq : ℕ → ℂ :=
  let hsurj := exists_surjective_nat (ℚ × ℚ)
  let q₀ : ℕ → ℚ × ℚ := Classical.choose hsurj
  fun k ↦ ((q₀ (Nat.unpair k).1).1 : ℂ) + ((q₀ (Nat.unpair k).1).2 : ℂ) * Complex.I

lemma denseRatComplexSeq_avoid_finset (z : ℂ) {ε : ℝ} (hε : 0 < ε) (F : Finset ℂ) :
    ∃ r₀ : ℕ, ‖denseRatComplexSeq (Nat.pair r₀ 0) - z‖ < ε ∧
      denseRatComplexSeq (Nat.pair r₀ 0) ∉ F ∧
      ∀ K : ℕ, denseRatComplexSeq (Nat.pair r₀ K) = denseRatComplexSeq (Nat.pair r₀ 0) := by
  let M : ℕ := F.card + 1
  have hM : (0 : ℝ) < M := by positivity
  let center : ℕ → ℂ := fun j ↦ z + ((((j : ℝ) / (2 * (M : ℝ))) * ε : ℝ) : ℂ)
  let δ : ℝ := ε / (6 * (M : ℝ))
  have hδ : 0 < δ := by positivity
  have hdisj : ∀ i j : ℕ, i < M → j < M → i ≠ j →
      Disjoint (Metric.ball (center i) δ) (Metric.ball (center j) δ) := by
    intro i j _ _ hij
    rw [Set.disjoint_left]
    intro w hwi hwj
    rw [Metric.mem_ball] at hwi hwj
    have hij_abs : (1 : ℝ) ≤ |(i : ℝ) - (j : ℝ)| := by
      have : i < j ∨ j < i := lt_or_gt_of_ne hij
      rcases this with hlt | hlt
      · have : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hlt
        rw [abs_of_neg (by linarith)]; linarith
      · have : (j : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast hlt
        rw [abs_of_pos (by linarith)]; linarith
    have hdist : dist (center i) (center j) =
        |(i : ℝ) - (j : ℝ)| * (ε / (2 * (M : ℝ))) := by
      rw [dist_eq_norm]
      dsimp [center]
      have heq : (z + ((((i : ℝ) / (2 * (M : ℝ))) * ε : ℝ) : ℂ)) -
            (z + ((((j : ℝ) / (2 * (M : ℝ))) * ε : ℝ) : ℂ)) =
          (((((i : ℝ) - (j : ℝ)) * (ε / (2 * (M : ℝ))) : ℝ) : ℂ)) := by
        push_cast; ring
      rw [heq, Complex.norm_real, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (by positivity : 0 ≤ ε / (2 * (M : ℝ)))]
    have h1 : ε / (2 * (M : ℝ)) ≤ |(i : ℝ) - (j : ℝ)| * (ε / (2 * (M : ℝ))) :=
      le_mul_of_one_le_left (by positivity) hij_abs
    have h2 : δ + δ ≤ ε / (2 * (M : ℝ)) := by
      dsimp [δ]
      have : (2 : ℝ) * (ε / (6 * (M : ℝ))) = ε / (3 * (M : ℝ)) := by ring
      linarith [div_le_div_of_nonneg_left hε.le (by positivity : (0 : ℝ) < 2 * (M : ℝ))
        (by linarith : (2 : ℝ) * (M : ℝ) ≤ 3 * (M : ℝ))]
    have htri : dist (center i) (center j) < δ + δ := by
      rw [dist_comm w (center j)] at hwj
      calc dist (center i) (center j) ≤ dist (center i) w + dist w (center j) :=
            dist_triangle _ _ _
        _ = dist w (center i) + dist (center j) w := by
            rw [dist_comm (center i) w, dist_comm w (center j)]
        _ < δ + δ := add_lt_add hwi hwj
    linarith
  have hsub : ∃ j ∈ Finset.range M, ∀ f ∈ F, f ∉ Metric.ball (center j) δ := by
    by_contra hall
    push Not at hall
    choose f hfF hfin using fun (j : ℕ) (hj : j ∈ Finset.range M) ↦ hall j hj
    let g : Fin M → F :=
      fun ⟨j, hj⟩ ↦ ⟨f j (Finset.mem_range.mpr hj), hfF j (Finset.mem_range.mpr hj)⟩
    have hinj : Function.Injective g := by
      rintro ⟨i, hi⟩ ⟨j, hj⟩ hij
      by_contra hne
      have hij' : i ≠ j := fun h ↦ hne (Fin.ext h)
      have heq : f i (Finset.mem_range.mpr hi) = f j (Finset.mem_range.mpr hj) :=
        congrArg Subtype.val hij
      have hmi := hfin i (Finset.mem_range.mpr hi)
      have hmj := hfin j (Finset.mem_range.mpr hj)
      rw [heq] at hmi
      exact Set.disjoint_left.mp (hdisj i j hi hj hij') hmi hmj
    have hcard := Fintype.card_le_of_injective g hinj
    simp [M] at hcard
  obtain ⟨j₀, hj₀, hmiss⟩ := hsub
  have hj₀_lt : j₀ < M := Finset.mem_range.mp hj₀
  let w₀ : ℂ := center j₀
  obtain ⟨a, ha⟩ := Rat.denseRange_cast.exists_dist_lt w₀.re (half_pos hδ)
  obtain ⟨b, hb⟩ := Rat.denseRange_cast.exists_dist_lt w₀.im (half_pos hδ)
  have hsurj := Classical.choose_spec (exists_surjective_nat (ℚ × ℚ))
  obtain ⟨r₀, hr₀⟩ := hsurj (a, b)
  have hq0 : denseRatComplexSeq (Nat.pair r₀ 0) = (a : ℂ) + (b : ℂ) * Complex.I := by
    dsimp [denseRatComplexSeq]; rw [Nat.unpair_pair, hr₀]
  have hdist_w₀ : ‖denseRatComplexSeq (Nat.pair r₀ 0) - w₀‖ < δ := by
    rw [hq0]
    have hdiff : ((a : ℂ) + (b : ℂ) * Complex.I) - w₀ =
        (((a : ℝ) - w₀.re : ℝ) : ℂ) + (((b : ℝ) - w₀.im : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext <;> simp
    rw [hdiff]
    calc ‖(((a : ℝ) - w₀.re : ℝ) : ℂ) + (((b : ℝ) - w₀.im : ℝ) : ℂ) * Complex.I‖
        ≤ ‖(((a : ℝ) - w₀.re : ℝ) : ℂ)‖ + ‖(((b : ℝ) - w₀.im : ℝ) : ℂ) * Complex.I‖ :=
          norm_add_le _ _
      _ = |(a : ℝ) - w₀.re| + |(b : ℝ) - w₀.im| := by
          rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
            Real.norm_eq_abs, Real.norm_eq_abs]
      _ = |w₀.re - (a : ℝ)| + |w₀.im - (b : ℝ)| := by rw [abs_sub_comm, abs_sub_comm (b : ℝ)]
      _ < δ / 2 + δ / 2 := add_lt_add (by simpa [Real.dist_eq] using ha)
          (by simpa [Real.dist_eq] using hb)
      _ = δ := add_halves δ
  refine ⟨r₀, ?_, ?_, fun K ↦ ?_⟩
  · have hw₀_z : ‖w₀ - z‖ ≤ ε / 2 := by
      dsimp [w₀, center]
      rw [add_sub_cancel_left, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
      have hj_le : (j₀ : ℝ) ≤ M := by exact_mod_cast hj₀_lt.le
      calc ((j₀ : ℝ) / (2 * (M : ℝ))) * ε ≤ ((M : ℝ) / (2 * (M : ℝ))) * ε :=
            mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hj_le (by positivity)) hε.le
        _ = ε / 2 := by field_simp [hM.ne']
    have hδ_le : δ ≤ ε / 2 := by
      dsimp [δ]
      refine div_le_div_of_nonneg_left hε.le (by norm_num) ?_
      have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast (by omega : 1 ≤ M)
      linarith
    calc ‖denseRatComplexSeq (Nat.pair r₀ 0) - z‖
        = ‖(denseRatComplexSeq (Nat.pair r₀ 0) - w₀) + (w₀ - z)‖ := by ring_nf
      _ ≤ ‖denseRatComplexSeq (Nat.pair r₀ 0) - w₀‖ + ‖w₀ - z‖ := norm_add_le _ _
      _ < δ + ε / 2 := add_lt_add_of_lt_of_le hdist_w₀ hw₀_z
      _ ≤ ε / 2 + ε / 2 := by linarith
      _ = ε := add_halves ε
  · intro hF
    exact hmiss _ hF (by simpa [Metric.mem_ball, dist_eq_norm] using hdist_w₀)
  · dsimp [denseRatComplexSeq]; rw [Nat.unpair_pair, Nat.unpair_pair]

private noncomputable def nsStep (k : ℕ) (prevS prevB : ℕ) : ℕ × ℕ × ℕ :=
  let N := max (max 10 (prevB + 1))
    (2 ^ (3 * k + 12) * (Nat.ceil (‖denseRatComplexSeq k‖ ^ 2) + 1) * (cantorDenom prevS) ^ 2)
  let S := max (N + 1) (2 ^ (k + 4) * cantorDenom N * (Nat.ceil ‖denseRatComplexSeq k‖ + 1))
  let B := max (S + 2)
    (2 * (Nat.ceil (‖denseRatComplexSeq k‖ ^ 2) + 1) * (cantorDenom S) ^ 2 * 2 ^ (2 * k + 10))
  (N, S, B)

private lemma nsStep_spec (k prevS prevB : ℕ) :
    10 ≤ (nsStep k prevS prevB).1 ∧
      prevB < (nsStep k prevS prevB).1 ∧
      2 ^ (3 * k + 12) * (Nat.ceil (‖denseRatComplexSeq k‖ ^ 2) + 1) * (cantorDenom prevS) ^ 2 ≤
        (nsStep k prevS prevB).1 ∧
      (nsStep k prevS prevB).1 < (nsStep k prevS prevB).2.1 ∧
      2 ^ (k + 4) * cantorDenom (nsStep k prevS prevB).1 * (Nat.ceil ‖denseRatComplexSeq k‖ + 1) ≤
        (nsStep k prevS prevB).2.1 ∧
      (nsStep k prevS prevB).2.1 + 1 < (nsStep k prevS prevB).2.2 ∧
      2 * (Nat.ceil (‖denseRatComplexSeq k‖ ^ 2) + 1) *
          (cantorDenom (nsStep k prevS prevB).2.1) ^ 2 * 2 ^ (2 * k + 10) ≤
        (nsStep k prevS prevB).2.2 := by
  dsimp only [nsStep]
  set N := max (max 10 (prevB + 1))
    (2 ^ (3 * k + 12) * (Nat.ceil (‖denseRatComplexSeq k‖ ^ 2) + 1) * (cantorDenom prevS) ^ 2)
  set S := max (N + 1) (2 ^ (k + 4) * cantorDenom N * (Nat.ceil ‖denseRatComplexSeq k‖ + 1))
  set B := max (S + 2)
    (2 * (Nat.ceil (‖denseRatComplexSeq k‖ ^ 2) + 1) * (cantorDenom S) ^ 2 * 2 ^ (2 * k + 10))
  refine ⟨le_trans (le_max_left _ _) (le_max_left _ _),
    Nat.lt_of_succ_le (le_trans (le_max_right _ _) (le_max_left _ _)),
    le_max_right _ _,
    Nat.lt_of_succ_le (le_max_left _ _),
    le_max_right _ _,
    Nat.lt_of_succ_le (le_max_left _ _),
    le_max_right _ _⟩

private noncomputable def nsTriple : ℕ → ℕ × ℕ × ℕ
  | 0 => nsStep 0 0 0
  | k + 1 =>
    let prev := nsTriple k
    nsStep (k + 1) prev.2.1 prev.2.2

/-- Lower block endpoint $N_k$ for the $k$-th rational complex approximation block. -/
noncomputable def nsN (k : ℕ) : ℕ := (nsTriple k).1

/-- Return exponent index $s_k \in (N_k, B_k - 1)$ with $n_k = D_{s_k}$. -/
noncomputable def nsS (k : ℕ) : ℕ := (nsTriple k).2.1

/-- Upper block endpoint $B_k$ for the $k$-th block. -/
noncomputable def nsB (k : ℕ) : ℕ := (nsTriple k).2.2

/-- $k$-th return time $D_{s_k}$. -/
noncomputable def nsExp (k : ℕ) : ℕ := cantorDenom (nsS k)

lemma nsExp_eq (k : ℕ) : nsExp k = cantorDenom (nsS k) := by dsimp [nsExp]

lemma nsExp_pos (k : ℕ) : 0 < nsExp k := cantorDenom_pos (nsS k)

private lemma nsTriple_zero_eq : nsTriple 0 = nsStep 0 0 0 := by
  rw [nsTriple]

private lemma nsTriple_succ_eq (k : ℕ) : nsTriple (k + 1) = nsStep (k + 1) (nsS k) (nsB k) := by
  dsimp only [nsS, nsB]
  rw [nsTriple]

lemma nsN_ge_ten (k : ℕ) : 10 ≤ nsN k := by
  dsimp only [nsN]
  cases k with
  | zero => rw [nsTriple_zero_eq]; exact (nsStep_spec 0 0 0).1
  | succ k => rw [nsTriple_succ_eq]; exact (nsStep_spec (k + 1) (nsS k) (nsB k)).1

lemma nsN_lt_nsS (k : ℕ) : nsN k < nsS k := by
  dsimp only [nsN, nsS]
  cases k with
  | zero => rw [nsTriple_zero_eq]; exact (nsStep_spec 0 0 0).2.2.2.1
  | succ k => rw [nsTriple_succ_eq]; exact (nsStep_spec (k + 1) (nsS k) (nsB k)).2.2.2.1

lemma nsS_add_one_lt_nsB (k : ℕ) : nsS k + 1 < nsB k := by
  dsimp only [nsS, nsB]
  cases k with
  | zero => rw [nsTriple_zero_eq]; exact (nsStep_spec 0 0 0).2.2.2.2.2.1
  | succ k => rw [nsTriple_succ_eq]; exact (nsStep_spec (k + 1) (nsS k) (nsB k)).2.2.2.2.2.1

lemma nsB_lt_nsN_succ (k : ℕ) : nsB k < nsN (k + 1) := by
  dsimp only [nsN]
  rw [nsTriple_succ_eq]
  exact (nsStep_spec (k + 1) (nsS k) (nsB k)).2.1

lemma nsN_strictMono : StrictMono nsN :=
  strictMono_nat_of_lt_succ fun k ↦
    (nsN_lt_nsS k).trans ((Nat.lt_of_succ_lt (nsS_add_one_lt_nsB k)).trans (nsB_lt_nsN_succ k))

lemma nsS_strictMono : StrictMono nsS :=
  strictMono_nat_of_lt_succ fun k ↦
    (Nat.lt_of_succ_lt (nsS_add_one_lt_nsB k)).trans
      ((nsB_lt_nsN_succ k).trans (nsN_lt_nsS (k + 1)))

lemma nsB_strictMono : StrictMono nsB :=
  strictMono_nat_of_lt_succ fun k ↦
    (nsB_lt_nsN_succ k).trans
      ((nsN_lt_nsS (k + 1)).trans (Nat.lt_of_succ_lt (nsS_add_one_lt_nsB (k + 1))))

lemma nsN_ge_succ (k : ℕ) : k + 10 ≤ nsN k := by
  induction k with
  | zero => simpa using nsN_ge_ten 0
  | succ k ih =>
    exact Nat.succ_le_of_lt (ih.trans_lt (nsN_strictMono (Nat.lt_succ_self k)))

lemma nsB_lt_nsN_of_lt {j k : ℕ} (hjk : j < k) : nsB j < nsN k := by
  have h1 : nsB j ≤ nsB (k - 1) := nsB_strictMono.monotone (by omega)
  have h2 := nsB_lt_nsN_succ (k - 1)
  rw [Nat.sub_add_cancel (by omega)] at h2
  exact h1.trans_lt h2

lemma ns_block_disjoint {j k m : ℕ} (hj : nsN j ≤ m ∧ m < nsB j) (hk : nsN k ≤ m ∧ m < nsB k) :
    j = k := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have := nsB_lt_nsN_of_lt hlt; omega
  · have := nsB_lt_nsN_of_lt hlt; omega

lemma nsN_succ_bound (k : ℕ) :
    2 ^ (3 * (k + 1) + 12) * (Nat.ceil (‖denseRatComplexSeq (k + 1)‖ ^ 2) + 1) *
      (nsExp k) ^ 2 ≤ nsN (k + 1) := by
  dsimp only [nsN, nsExp]
  rw [nsTriple_succ_eq]
  exact (nsStep_spec (k + 1) (nsS k) (nsB k)).2.2.1

lemma nsN_zero_bound :
    2 ^ 12 * (Nat.ceil (‖denseRatComplexSeq 0‖ ^ 2) + 1) ≤ nsN 0 := by
  dsimp only [nsN]
  rw [nsTriple_zero_eq]
  have h := (nsStep_spec 0 0 0).2.2.1
  have hpos : 0 < (cantorDenom 0) ^ 2 := pow_pos (cantorDenom_pos 0) 2
  have hmul : 2 ^ 12 * (Nat.ceil (‖denseRatComplexSeq 0‖ ^ 2) + 1) ≤
      2 ^ 12 * (Nat.ceil (‖denseRatComplexSeq 0‖ ^ 2) + 1) * (cantorDenom 0) ^ 2 :=
    Nat.le_mul_of_pos_right _ hpos
  exact hmul.trans (by simpa using h)

lemma nsS_bound (k : ℕ) :
    2 ^ (k + 4) * cantorDenom (nsN k) * (Nat.ceil ‖denseRatComplexSeq k‖ + 1) ≤ nsS k := by
  dsimp only [nsN, nsS]
  cases k with
  | zero => rw [nsTriple_zero_eq]; exact (nsStep_spec 0 0 0).2.2.2.2.1
  | succ k => rw [nsTriple_succ_eq]; exact (nsStep_spec (k + 1) (nsS k) (nsB k)).2.2.2.2.1

lemma nsB_bound (k : ℕ) :
    2 * (Nat.ceil (‖denseRatComplexSeq k‖ ^ 2) + 1) * (nsExp k) ^ 2 * 2 ^ (2 * k + 10) ≤
      nsB k := by
  dsimp only [nsS, nsB, nsExp]
  cases k with
  | zero => rw [nsTriple_zero_eq]; exact (nsStep_spec 0 0 0).2.2.2.2.2.2
  | succ k => rw [nsTriple_succ_eq]; exact (nsStep_spec (k + 1) (nsS k) (nsB k)).2.2.2.2.2.2

private lemma exists_cantorDenom_ge_twelve (n : ℕ) : ∃ m : ℕ, 12 * n ≤ cantorDenom m := by
  refine ⟨n, ?_⟩
  have h1 : 12 * n < 2 ^ (12 * (n + 1)) := by
    have hlt := Nat.lt_two_pow_self (n := 12 * n)
    have hle : (2 : ℕ) ^ (12 * n) ≤ 2 ^ (12 * (n + 1)) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have h2 : (2 : ℝ) ^ (12 * (n + 1)) ≤ (cantorDenom n : ℝ) := by
    have hge := cantorDenom_ge_pow_sq n
    have hpow : (2 : ℝ) ^ (12 * (n + 1)) ≤ (2 : ℝ) ^ (n * (n + 1) / 2 + 12 * (n + 1)) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    exact hpow.trans hge
  have h2nat : 2 ^ (12 * (n + 1)) ≤ cantorDenom n := by exact_mod_cast h2
  omega

/-- Index $m_0(n)$ equal to the smallest $m$ such that $12n \le D_m$. -/
noncomputable def nsM0 (n : ℕ) : ℕ := by
  classical
  exact Nat.find (exists_cantorDenom_ge_twelve n)

lemma twelve_mul_le_cantorDenom_nsM0 (n : ℕ) : 12 * n ≤ cantorDenom (nsM0 n) := by
  classical
  exact Nat.find_spec (exists_cantorDenom_ge_twelve n)

lemma cantorDenom_pred_lt_of_nsM0_pos {n : ℕ} (hm : 0 < nsM0 n) :
    cantorDenom (nsM0 n - 1) < 12 * n := by
  classical
  exact lt_of_not_ge (Nat.find_min (exists_cantorDenom_ge_twelve n) (Nat.sub_lt hm zero_lt_one))

lemma nsM0_nsExp_add {k m : ℕ} (hm : m ≤ nsExp k) : nsM0 (nsExp k + m) = nsS k + 1 := by
  classical
  refine le_antisymm ?_ ?_
  · refine Nat.find_min' (exists_cantorDenom_ge_twelve (nsExp k + m)) ?_
    rw [cantorDenom_succ]
    have hpow : 24 ≤ 2 ^ (nsS k + 13) := by
      have : 2 ^ 5 ≤ 2 ^ (nsS k + 13) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    dsimp only [nsExp] at hm ⊢
    nlinarith
  · by_contra hlt
    have hle : nsM0 (nsExp k + m) ≤ nsS k := Nat.lt_succ_iff.mp (not_le.mp hlt)
    have h12 := twelve_mul_le_cantorDenom_nsM0 (nsExp k + m)
    have hd := Nat.le_of_dvd (cantorDenom_pos (nsS k)) (cantorDenom_dvd hle)
    have hpos := cantorDenom_pos (nsS k)
    dsimp only [nsExp] at h12 hd
    omega

end ScaleAndSchedule

end Papers.arxiv_2102_12170
