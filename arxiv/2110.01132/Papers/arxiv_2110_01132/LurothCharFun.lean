module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jayadev S. Athreya, Krishna B. Athreya,
   "Extrema of Luroth Digits and a zeta function limit relation", arXiv:2110.01132,
   https://arxiv.org/abs/2110.01132. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_01132.LurothMap
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

import PaperLib.Analysis.SpecialFunctions.SineIntegral
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.NumberTheory.Harmonic.EulerMascheroni

/-!
# Characteristic Function Asymptotics of the Lüroth Distribution

Small-argument real and imaginary asymptotics of the characteristic function of the real
pushforward `lurothRealMeasure` of the Lüroth distribution (`arXiv:2110.01132v1`, Section 3a),
proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

namespace Papers.arxiv_2110_01132

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

/-! ### 1. Characteristic Function of `lurothMeasure` and Small-`u` Asymptotics -/

section CharacteristicFunction

/-- Real pushforward of `lurothMeasure` along `Nat.cast : ℕ → ℝ`. -/
def lurothRealMeasure : Measure ℝ :=
  lurothMeasure.map (Nat.cast : ℕ → ℝ)

/-- Definitional unfolding of `lurothRealMeasure`. -/
theorem lurothRealMeasure_def :
    lurothRealMeasure = lurothMeasure.map (Nat.cast : ℕ → ℝ) := by rfl

/-- `lurothRealMeasure` is a probability measure on `ℝ`. -/
instance instIsProbabilityMeasureLurothRealMeasure :
    IsProbabilityMeasure lurothRealMeasure := by
  rw [lurothRealMeasure_def]; infer_instance

private lemma lurothReal_tsum_eq_one : ∑' n : ℕ, lurothMeasure.real {n} = 1 := by
  rw [show (1 : ℝ) = ∫ _ : ℕ, (1 : ℝ) ∂lurothMeasure by simp,
    integral_countable (integrable_const (1 : ℝ))]
  simp only [smul_eq_mul, mul_one]

private lemma summable_inv_sq_nat : Summable fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 2 := by simp

private lemma summable_lurothReal_singleton : Summable fun n : ℕ ↦ lurothMeasure.real {n} := by
  refine summable_inv_sq_nat.of_nonneg_of_le (fun _ ↦ measureReal_nonneg) fun n ↦ ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp [measureReal_def, lurothMeasure_singleton_zero]
  · rw [lurothMeasure_real_singleton (Nat.pos_of_ne_zero hn)]
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    gcongr; rw [sq]; exact mul_le_mul_of_nonneg_left (by linarith) hn_pos.le

private lemma integrable_exp_lurothMeasure (u : ℝ) :
    Integrable (fun n : ℕ ↦ Complex.exp ((u : ℂ) * (n : ℝ) * Complex.I)) lurothMeasure :=
  Integrable.of_bound (Measurable.aestronglyMeasurable (by fun_prop)) 1
    (Eventually.of_forall fun n ↦ by
      rw [show (u : ℂ) * (n : ℝ) * Complex.I = ((u * (n : ℝ) : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.norm_exp_ofReal_mul_I])

private lemma charFun_lurothRealMeasure_eq_integral (u : ℝ) :
    charFun lurothRealMeasure u =
      ∫ n : ℕ, Complex.exp ((u : ℂ) * (n : ℝ) * Complex.I) ∂lurothMeasure := by
  rw [lurothRealMeasure_def, charFun_apply_real,
    integral_map measurable_from_top.aemeasurable (by fun_prop)]

/-- Fourier series expansion of the characteristic function of `lurothRealMeasure`. -/
theorem charFun_lurothRealMeasure_eq_tsum (u : ℝ) :
    charFun lurothRealMeasure u =
      ∑' n : ℕ, (lurothMeasure.real {n} : ℂ) * Complex.exp ((u : ℂ) * (n : ℝ) * Complex.I) := by
  rw [charFun_lurothRealMeasure_eq_integral, integral_countable (integrable_exp_lurothMeasure u)]
  simp [Complex.real_smul]

/-- Exact cosine series for `Re(1 - charFun lurothRealMeasure u)`. -/
theorem one_sub_charFun_lurothRealMeasure_re (u : ℝ) :
    (1 - charFun lurothRealMeasure u).re =
      ∑' n : ℕ, lurothMeasure.real {n} * (1 - Real.cos (u * (n : ℝ))) := by
  have hcos : Integrable (fun n : ℕ ↦ Real.cos (u * (n : ℝ))) lurothMeasure :=
    Integrable.of_bound .of_discrete 1
      (Eventually.of_forall fun _ ↦ (Real.norm_eq_abs _).trans_le (Real.abs_cos_le_one _))
  have hre : (charFun lurothRealMeasure u).re =
      ∫ n : ℕ, Real.cos (u * (n : ℝ)) ∂lurothMeasure := by
    rw [charFun_lurothRealMeasure_eq_integral, ← Complex.reCLM_apply,
      ← Complex.reCLM.integral_comp_comm (integrable_exp_lurothMeasure u)]
    exact integral_congr_ae (Eventually.of_forall fun n ↦ by
      dsimp only
      rw [Complex.reCLM_apply, ← Complex.ofReal_mul, Complex.exp_ofReal_mul_I_re])
  have h1 : (1 : ℝ) - (charFun lurothRealMeasure u).re =
      ∫ n : ℕ, (1 - Real.cos (u * (n : ℝ))) ∂lurothMeasure := by
    rw [hre, integral_sub (integrable_const (1 : ℝ)) hcos, integral_const]; simp
  rw [Complex.sub_re, Complex.one_re, h1]
  exact (integral_countable ((integrable_const (1 : ℝ)).sub hcos)).trans (by simp [smul_eq_mul])

/-- Exact sine series for `Im(charFun lurothRealMeasure u)`. -/
theorem charFun_lurothRealMeasure_im (u : ℝ) :
    (charFun lurothRealMeasure u).im =
      ∑' n : ℕ, lurothMeasure.real {n} * Real.sin (u * (n : ℝ)) := by
  have hsin : Integrable (fun n : ℕ ↦ Real.sin (u * (n : ℝ))) lurothMeasure :=
    Integrable.of_bound .of_discrete 1
      (Eventually.of_forall fun _ ↦ (Real.norm_eq_abs _).trans_le (Real.abs_sin_le_one _))
  have him : (charFun lurothRealMeasure u).im =
      ∫ n : ℕ, Real.sin (u * (n : ℝ)) ∂lurothMeasure := by
    rw [charFun_lurothRealMeasure_eq_integral, ← Complex.imCLM_apply,
      ← Complex.imCLM.integral_comp_comm (integrable_exp_lurothMeasure u)]
    exact integral_congr_ae (Eventually.of_forall fun n ↦ by
      dsimp only
      rw [Complex.imCLM_apply, ← Complex.ofReal_mul, Complex.exp_ofReal_mul_I_im])
  rw [him, integral_countable hsin]; simp [smul_eq_mul]

private lemma lurothMeasure_real_singleton_eq_sub (n : ℕ) :
    lurothMeasure.real {n} =
      (if n = 0 then (0 : ℝ) else 1 / (n : ℝ) ^ 2) -
        (if n = 0 then (0 : ℝ) else 1 / ((n : ℝ) ^ 2 * ((n : ℝ) + 1))) := by
  rcases n with _ | n
  · simp [measureReal_def, lurothMeasure_singleton_zero]
  · rw [lurothMeasure_real_singleton (Nat.succ_pos n)]
    have hn0 : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    have hn1 : ((n + 1 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
    simp only [Nat.succ_ne_zero, ↓reduceIte]; field_simp; ring

private lemma one_sub_cos_le_abs (x : ℝ) : 1 - Real.cos x ≤ |x| := by
  have h2 := Real.cos_two_mul' (x / 2)
  rw [show 2 * (x / 2) = x by ring, Real.cos_sq'] at h2
  have hs := mul_le_mul (Real.abs_sin_le_abs (x := x / 2)) (Real.abs_sin_le_one (x / 2))
    (abs_nonneg _) (abs_nonneg _)
  rw [mul_one, abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2), ← abs_mul, ← sq,
    abs_of_nonneg (sq_nonneg _)] at hs
  linarith

private lemma one_sub_cos_le_sq_div_two (x : ℝ) : 1 - Real.cos x ≤ x ^ 2 / 2 := by
  linarith [Real.one_sub_sq_div_two_le_cos (x := x)]

private lemma harmonic_cast_eq_sum_Icc (M : ℕ) :
    (harmonic M : ℝ) = ∑ n ∈ Finset.Icc 1 M, (1 : ℝ) / (n : ℝ) := by
  induction M with
  | zero => simp [harmonic_zero]
  | succ M ih =>
    rw [harmonic_succ, Rat.cast_add, ih, Finset.sum_Icc_succ_top (Nat.succ_pos M)]
    push_cast; simp [one_div]

private lemma harmonic_cast_nonneg (M : ℕ) : 0 ≤ (harmonic M : ℝ) := by
  rw [harmonic_cast_eq_sum_Icc]; exact Finset.sum_nonneg fun _ _ ↦ by positivity

private lemma tendsto_floor_inv_atTop : Tendsto (fun u : ℝ ↦ ⌊u⁻¹⌋₊) (𝓝[>] 0) atTop :=
  tendsto_nat_floor_atTop.comp
    (tendsto_inv_nhdsGT_zero : Tendsto (fun u : ℝ ↦ u⁻¹) (𝓝[>] 0) atTop)

private lemma tsum_tail_inv_sq_eq (M : ℕ) :
    (∑' k : ℕ, (1 : ℝ) / ((M + 1 + k : ℕ) : ℝ) ^ 2) =
      ∑' n : ℕ, if M < n then (1 : ℝ) / (n : ℝ) ^ 2 else 0 := by
  have hs : Summable fun n : ℕ ↦ if M < n then (1 : ℝ) / (n : ℝ) ^ 2 else 0 :=
    summable_inv_sq_nat.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
      (fun _ ↦ by split_ifs <;> [exact le_rfl; positivity])
  have hsplit := hs.sum_add_tsum_nat_add (M + 1)
  rw [Finset.sum_eq_zero fun i hi ↦ ite_eq_right_iff.mpr fun h ↦
    absurd h (by have := Finset.mem_range.mp hi; omega), zero_add] at hsplit
  rw [← hsplit]; congr with k
  simp [show M + 1 + k = k + (M + 1) by omega, show M < k + (M + 1) by omega]

private lemma tendsto_tail_inv_sq :
    Tendsto (fun M : ℕ ↦ ∑' n : ℕ, if M < n then (1 : ℝ) / (n : ℝ) ^ 2 else 0)
      atTop (𝓝 0) := by
  have hshift : ∀ M : ℕ, (∑' n : ℕ, if M < n then (1 : ℝ) / (n : ℝ) ^ 2 else 0) =
      (∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ 2) -
        ∑ n ∈ Finset.range (M + 1), (1 : ℝ) / (n : ℝ) ^ 2 := fun M ↦ by
    have h2 := summable_inv_sq_nat.sum_add_tsum_nat_add (M + 1)
    rw [← tsum_tail_inv_sq_eq M]
    have hc : ∑' k : ℕ, (1 : ℝ) / ((M + 1 + k : ℕ) : ℝ) ^ 2 =
        ∑' k : ℕ, (1 : ℝ) / ((k + (M + 1) : ℕ) : ℝ) ^ 2 := by congr with k; simp [Nat.add_comm]
    linarith
  simp_rw [hshift]; rw [← sub_self (∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ 2)]
  exact tendsto_const_nhds.sub
    (summable_inv_sq_nat.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1))

private lemma intervalIntegrable_div_sq {f : ℝ → ℝ} (hf : Continuous f) {a b : ℝ} (ha : 0 < a)
    (hab : a ≤ b) : IntervalIntegrable (fun y : ℝ ↦ f y / y ^ 2) volume a b :=
  (hf.continuousOn.div (continuous_pow 2).continuousOn fun _ hy ↦
    pow_ne_zero 2 (lt_of_lt_of_le ha (Set.uIcc_of_le hab ▸ hy).1).ne').intervalIntegrable

private lemma abs_const_mul_sub_integral_le {f : ℝ → ℝ} {a b C : ℝ} (hab : a ≤ b)
    (hf : IntervalIntegrable f volume a b) (hbd : ∀ y ∈ Set.Icc a b, |f a - f y| ≤ C) :
    |f a * (b - a) - ∫ y in a..b, f y| ≤ C * (b - a) := by
  rw [mul_comm (f a) (b - a), ← smul_eq_mul,
    ← intervalIntegral.integral_const (a := a) (b := b) (c := f a),
    ← intervalIntegral.integral_sub intervalIntegrable_const hf, ← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_integral_norm hab).trans ?_
  have hm := intervalIntegral.integral_mono_on hab (intervalIntegrable_const.sub hf).norm
    intervalIntegrable_const fun y hy ↦ by rw [Real.norm_eq_abs]; exact hbd y hy
  rwa [intervalIntegral.integral_const, smul_eq_mul, mul_comm (b - a) C] at hm

private lemma abs_sub_le_of_hasDerivAt_Icc {f f' : ℝ → ℝ} {a b C : ℝ} (hab : a ≤ b)
    (hd : ∀ y ∈ Set.Icc a b, HasDerivAt f (f' y) y) (hbd : ∀ y ∈ Set.Icc a b, |f' y| ≤ C) :
    |f a - f b| ≤ C * (b - a) := by
  have hm := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ) (f := f) (s := Set.Icc a b)
    (C := C) (fun y hy ↦ (hd y hy).differentiableAt)
    (fun y hy ↦ by rw [(hd y hy).deriv, Real.norm_eq_abs]; exact hbd y hy)
    (convex_Icc a b) ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩
  rwa [norm_sub_rev, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr hab)] at hm

private lemma norm_sub_integral_step_le {φ φ' : ℝ → ℝ} {a u C : ℝ} (hu : 0 < u) (hC : 0 ≤ C)
    (hi : IntervalIntegrable φ volume a (a + u))
    (hd : ∀ y ∈ Set.Icc a (a + u), HasDerivAt φ (φ' y) y)
    (hbd : ∀ y ∈ Set.Icc a (a + u), |φ' y| ≤ C) :
    ‖φ a * u - ∫ y in a..a + u, φ y‖ ≤ C * u ^ 2 := by
  have hpt : ∀ y ∈ Set.Icc a (a + u), |φ a - φ y| ≤ C * u := fun y hy ↦
    (abs_sub_le_of_hasDerivAt_Icc hy.1
      (fun z hz ↦ hd z ⟨hz.1, hz.2.trans hy.2⟩)
      (fun z hz ↦ hbd z ⟨hz.1, hz.2.trans hy.2⟩)).trans
      (mul_le_mul_of_nonneg_left (by linarith [hy.2]) hC)
  have h := abs_const_mul_sub_integral_le (a := a) (b := a + u) (by linarith) hi hpt
  rw [show a + u - a = u by ring] at h
  rw [Real.norm_eq_abs]; exact h.trans_eq (by ring)

private lemma integral_one_sub_cos_div_sq {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ y in a..b, (1 - Real.cos y) / y ^ 2 =
      (Real.sineIntegral b - (1 - Real.cos b) / b) -
        (Real.sineIntegral a - (1 - Real.cos a) / a) := by
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun z : ℝ ↦ Real.sineIntegral z - (1 - Real.cos z) / z) (fun y hy ↦ ?_)
    (intervalIntegrable_div_sq (continuous_const.sub Real.continuous_cos) ha hab)
  have hy_pos : 0 < y := lt_of_lt_of_le ha (Set.uIcc_of_le hab ▸ hy).1
  have hsi := Real.hasDerivAt_sineIntegral y
  rw [Real.sinc_of_ne_zero hy_pos.ne'] at hsi
  refine (hsi.sub (((hasDerivAt_const y (1 : ℝ)).sub (Real.hasDerivAt_cos y)).div
    (hasDerivAt_id y) hy_pos.ne')).congr_deriv ?_
  simp only [Pi.sub_apply, id_eq]; field_simp [hy_pos.ne']; ring

private lemma summable_integral_one_sub_cos_div_sq {u : ℝ} (hu : 0 < u) :
    Summable fun n : ℕ ↦ if n = 0 then (0 : ℝ) else
      ∫ y in (n : ℝ) * u..((n : ℝ) + 1) * u, (1 - Real.cos y) / y ^ 2 := by
  refine Summable.of_nonneg_of_le (fun n ↦ ?_) (fun n ↦ ?_) (summable_inv_sq_nat.mul_left (2 / u))
  · split_ifs; · exact le_rfl
    exact intervalIntegral.integral_nonneg (by nlinarith) fun y _ ↦
      div_nonneg (sub_nonneg.mpr (Real.cos_le_one y)) (sq_nonneg y)
  · split_ifs with hn; · positivity
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hle : (n : ℝ) * u ≤ ((n : ℝ) + 1) * u := by nlinarith
    have hbd := intervalIntegral.integral_mono_on hle
      (intervalIntegrable_div_sq (continuous_const.sub Real.continuous_cos)
        (mul_pos hn_pos hu) hle)
      intervalIntegrable_const fun y hy ↦ (div_le_div_of_nonneg_right
        (by linarith [Real.neg_one_le_cos y] : 1 - Real.cos y ≤ 2) (sq_nonneg y)).trans
        (div_le_div_of_nonneg_left (by norm_num) (by positivity)
          (sq_le_sq' (by nlinarith [hy.1]) hy.1))
    rw [intervalIntegral.integral_const, smul_eq_mul] at hbd
    exact hbd.trans_eq (by field_simp [hu.ne', hn_pos.ne']; ring)

private lemma tsum_integral_one_sub_cos_div_sq {u : ℝ} (hu : 0 < u) :
    (∑' n : ℕ, if n = 0 then (0 : ℝ) else
        ∫ y in (n : ℝ) * u..((n : ℝ) + 1) * u, (1 - Real.cos y) / y ^ 2) =
      Real.pi / 2 - Real.sineIntegral u + (1 - Real.cos u) / u := by
  let f : ℕ → ℝ := fun n ↦
    if n = 0 then 0 else ∫ y in (n : ℝ) * u..((n : ℝ) + 1) * u, (1 - Real.cos y) / y ^ 2
  have ht1 := (summable_integral_one_sub_cos_div_sq hu).hasSum.tendsto_sum_nat.comp
    (tendsto_add_atTop_nat 2)
  have hsum : ∀ N : ℕ, ∑ n ∈ Finset.range (N + 2), f n =
      (Real.sineIntegral (((N + 2 : ℕ) : ℝ) * u) -
        (1 - Real.cos (((N + 2 : ℕ) : ℝ) * u)) / (((N + 2 : ℕ) : ℝ) * u)) -
        (Real.sineIntegral u - (1 - Real.cos u) / u) := fun N ↦ by
    rw [Finset.sum_range_succ']; simp only [f, ↓reduceIte, add_zero]
    have hadj := intervalIntegral.sum_integral_adjacent_intervals
      (f := fun y : ℝ ↦ (1 - Real.cos y) / y ^ 2) (μ := volume)
      (a := fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) * u) (n := N + 1) fun k _ ↦
        intervalIntegrable_div_sq (continuous_const.sub Real.continuous_cos)
          (mul_pos (Nat.cast_pos.mpr (Nat.succ_pos k)) hu)
          (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ (k + 1)) hu.le)
    simp only [zero_add, Nat.cast_one, one_mul, show N + 1 + 1 = N + 2 from rfl] at hadj
    rw [show (∑ k ∈ Finset.range (N + 1), f (k + 1)) =
          ∑ k ∈ Finset.range (N + 1),
            ∫ y in ((k + 1 : ℕ) : ℝ) * u..((k + 1 + 1 : ℕ) : ℝ) * u,
              (1 - Real.cos y) / y ^ 2
        from Finset.sum_congr rfl fun k _ ↦ by
          simp only [f, Nat.succ_ne_zero, ↓reduceIte]; congr 1; push_cast; ring, hadj]
    exact integral_one_sub_cos_div_sq hu
      (le_mul_of_one_le_left hu.le (by exact_mod_cast Nat.succ_pos (N + 1)))
  have harg : Tendsto (fun N : ℕ ↦ ((N + 2 : ℕ) : ℝ) * u) atTop atTop :=
    (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)).atTop_mul_const hu
  have hrem : Tendsto (fun N : ℕ ↦ (1 - Real.cos (((N + 2 : ℕ) : ℝ) * u)) /
      (((N + 2 : ℕ) : ℝ) * u)) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ by
      have hp : 0 < ((N + 2 : ℕ) : ℝ) * u := mul_pos (Nat.cast_pos.mpr (Nat.succ_pos _)) hu
      rw [Real.norm_eq_abs, abs_div, abs_of_pos hp,
        abs_of_nonneg (sub_nonneg.mpr (Real.cos_le_one _))]
      exact div_le_div_of_nonneg_right
        (by linarith [Real.neg_one_le_cos (((N + 2 : ℕ) : ℝ) * u)]) hp.le)
      ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop harg))
  have ht2 : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range (N + 2), f n) atTop
      (𝓝 (Real.pi / 2 - 0 - (Real.sineIntegral u - (1 - Real.cos u) / u))) := by
    simp_rw [hsum]
    exact ((Real.tendsto_sineIntegral_atTop.comp harg).sub hrem).sub tendsto_const_nhds
  rw [sub_zero] at ht2; exact (tendsto_nhds_unique ht1 ht2).trans (by ring)

private lemma tendsto_mul_harmonic_floor_inv :
    Tendsto (fun u : ℝ ↦ u * (harmonic ⌊u⁻¹⌋₊ : ℝ)) (𝓝[>] 0) (𝓝 0) := by
  have hlog : Tendsto (fun u : ℝ ↦ u * Real.log (u⁻¹)) (𝓝[>] 0) (𝓝 0) :=
    ((isLittleO_log_rpow_atTop zero_lt_one).tendsto_div_nhds_zero.comp
      tendsto_inv_nhdsGT_zero).congr' (eventually_nhdsWithin_of_forall fun _ _ ↦ by
        rw [Function.comp_apply, Real.rpow_one, div_eq_mul_inv, inv_inv, mul_comm])
  have hid : Tendsto (fun u : ℝ ↦ u) (𝓝[>] 0) (𝓝 (0 : ℝ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi (0 : ℝ)) continuousAt_id
  have hharm : Tendsto (fun u : ℝ ↦ u * ((harmonic ⌊u⁻¹⌋₊ : ℝ) - Real.log ⌊u⁻¹⌋₊))
      (𝓝[>] 0) (𝓝 0) := by
    simpa only [Function.comp_apply, zero_mul] using
      hid.mul (Real.tendsto_harmonic_sub_log.comp tendsto_floor_inv_atTop)
  refine squeeze_zero' (eventually_nhdsWithin_of_forall fun _ hu ↦
    mul_nonneg hu.le (harmonic_cast_nonneg _)) ?_ (by simpa only [add_zero] using hharm.add hlog)
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with u hu
  have hM_pos : (0 : ℝ) < (⌊u⁻¹⌋₊ : ℝ) :=
    Nat.cast_pos.mpr (Nat.le_floor (by simpa using (one_le_inv₀ hu.1).mpr hu.2.le))
  nlinarith [Real.log_le_log hM_pos (Nat.floor_le (inv_nonneg.mpr hu.1.le)), hu.1]

private lemma tendsto_one_sub_cos_div_nhdsGT :
    Tendsto (fun u : ℝ ↦ (1 - Real.cos u) / u) (𝓝[>] 0) (𝓝 0) := by
  have hid2 : Tendsto (fun u : ℝ ↦ u / (2 : ℝ)) (𝓝[>] 0) (𝓝 (0 : ℝ)) := by
    simpa only [id_eq, zero_div] using tendsto_nhdsWithin_of_tendsto_nhds
      (s := Set.Ioi (0 : ℝ)) ((continuousAt_id (x := (0 : ℝ))).div_const (2 : ℝ))
  refine squeeze_zero' (eventually_nhdsWithin_of_forall fun u hu ↦
    div_nonneg (sub_nonneg.mpr (Real.cos_le_one u)) hu.le) ?_ hid2
  filter_upwards [self_mem_nhdsWithin] with u hu
  exact (div_le_div_of_nonneg_right (one_sub_cos_le_sq_div_two u) hu.le).trans_eq
    (by field_simp [hu.ne'])

private lemma abs_one_sub_cos_le_two (x : ℝ) : |1 - Real.cos x| ≤ 2 := by
  rw [abs_of_nonneg (sub_nonneg.mpr (Real.cos_le_one x))]; linarith [Real.neg_one_le_cos x]

private lemma summable_div_mul_sq {F : ℝ → ℝ} {u C : ℝ} (hu : 0 < u)
    (hFbd : ∀ x : ℝ, |F x| ≤ C) :
    Summable fun n : ℕ ↦ if n = 0 then (0 : ℝ) else F (u * (n : ℝ)) / (u * (n : ℝ) ^ 2) := by
  refine (summable_inv_sq_nat.mul_left (C / u)).of_norm_bounded fun n ↦ ?_
  rcases eq_or_ne n 0 with rfl | hn; · simp
  simp only [hn, ↓reduceIte, Real.norm_eq_abs, abs_div,
    abs_of_pos (by positivity : 0 < u * (n : ℝ) ^ 2)]
  exact (div_le_div_of_nonneg_right (hFbd _) (by positivity)).trans_eq (by ring)

private lemma norm_div_mul_sq_succ_le {F : ℝ → ℝ} {u : ℝ} (hu : 0 < u)
    (hFbd : ∀ x : ℝ, 0 < x → |F x| ≤ x) (n : ℕ) :
    ‖if n = 0 then (0 : ℝ) else F (u * (n : ℝ)) / (u * (n : ℝ) ^ 2 * ((n : ℝ) + 1))‖ ≤
      lurothMeasure.real {n} := by
  rcases eq_or_ne n 0 with rfl | hn; · simp [measureReal_nonneg]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  simp only [hn, ↓reduceIte, Real.norm_eq_abs, abs_div,
    abs_of_pos (by positivity : 0 < u * (n : ℝ) ^ 2 * ((n : ℝ) + 1)),
    lurothMeasure_real_singleton (Nat.pos_of_ne_zero hn)]
  exact (div_le_div_of_nonneg_right (hFbd _ (mul_pos hu hn_pos)) (by positivity)).trans_eq
    (by field_simp [hu.ne', hn_pos.ne'])

private lemma summable_div_mul_sq_succ {F : ℝ → ℝ} {u : ℝ} (hu : 0 < u)
    (hFbd : ∀ x : ℝ, 0 < x → |F x| ≤ x) :
    Summable fun n : ℕ ↦ if n = 0 then (0 : ℝ) else
      F (u * (n : ℝ)) / (u * (n : ℝ) ^ 2 * ((n : ℝ) + 1)) :=
  summable_lurothReal_singleton.of_norm_bounded (norm_div_mul_sq_succ_le hu hFbd)

private lemma tendsto_inv_sq_mul_succ_rem {F : ℝ → ℝ} {c : ℝ}
    (hFbd : ∀ x : ℝ, 0 < x → |F x| ≤ x)
    (hF0 : Tendsto (fun x : ℝ ↦ F x / x) (𝓝[>] 0) (𝓝 c)) :
    Tendsto (fun u : ℝ ↦ ∑' n : ℕ, if n = 0 then (0 : ℝ) else
      F (u * (n : ℝ)) / (u * (n : ℝ) ^ 2 * ((n : ℝ) + 1))) (𝓝[>] 0) (𝓝 c) := by
  let f : ℝ → ℕ → ℝ := fun u n ↦ if 0 < u then
    if n = 0 then 0 else F (u * (n : ℝ)) / (u * (n : ℝ) ^ 2 * ((n : ℝ) + 1)) else 0
  have hdom : Tendsto (fun u : ℝ ↦ ∑' n : ℕ, f u n) (𝓝[>] 0)
      (𝓝 (∑' n : ℕ, c * lurothMeasure.real {n})) := by
    refine tendsto_tsum_of_dominated_convergence summable_lurothReal_singleton
      (fun n ↦ ?_) (Eventually.of_forall fun u n ↦ ?_)
    · rcases eq_or_ne n 0 with rfl | hn
      · exact tendsto_const_nhds.congr fun u ↦ by
          simp [f, measureReal_def, lurothMeasure_singleton_zero]
      · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
        have hid : Tendsto (fun u : ℝ ↦ u * (n : ℝ)) (𝓝[>] 0) (𝓝 0) := by
          simpa only [id_eq, zero_mul] using
            ((continuousAt_id (x := (0 : ℝ))).mul_const (n : ℝ)).tendsto.mono_left
              (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
        have hun : Tendsto (fun u : ℝ ↦ u * (n : ℝ)) (𝓝[>] 0) (𝓝[>] 0) :=
          tendsto_nhdsWithin_iff.mpr
            ⟨hid, eventually_nhdsWithin_of_forall fun _ hu ↦ mul_pos hu hn_pos⟩
        refine ((hF0.comp hun).mul_const (lurothMeasure.real {n})).congr'
          (eventually_nhdsWithin_of_forall fun u hu ↦ ?_)
        have hu_pos : 0 < u := hu
        dsimp only [Function.comp_apply, f]; simp only [hu_pos, hn, ↓reduceIte]
        rw [lurothMeasure_real_singleton (Nat.pos_of_ne_zero hn)]
        field_simp [hu_pos.ne', hn_pos.ne']
    · by_cases hu : 0 < u
      · simpa only [f, hu, ↓reduceIte] using norm_div_mul_sq_succ_le hu hFbd n
      · simp [f, hu, measureReal_nonneg]
  rw [tsum_mul_left, lurothReal_tsum_eq_one, mul_one] at hdom
  exact hdom.congr' (eventually_nhdsWithin_of_forall fun u hu ↦ by
    have hu_pos : 0 < u := hu; congr with n; simp [f, hu_pos])

private lemma hasDerivAt_one_sub_cos_div_sq {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun z : ℝ ↦ (1 - Real.cos z) / z ^ 2)
      ((y * Real.sin y - 2 * (1 - Real.cos y)) / y ^ 3) y := by
  refine (((hasDerivAt_const y (1 : ℝ)).sub (Real.hasDerivAt_cos y)).div
    ((hasDerivAt_id y).pow 2) (pow_ne_zero 2 hy.ne')).congr_deriv ?_
  simp only [Pi.sub_apply, Pi.pow_apply, id_eq]; field_simp [hy.ne']; ring

private lemma abs_deriv_one_sub_cos_div_sq_le {y : ℝ} (hy : 0 < y) :
    |(y * Real.sin y - 2 * (1 - Real.cos y)) / y ^ 3| ≤ 2 / y ∧
      (1 < y → |(y * Real.sin y - 2 * (1 - Real.cos y)) / y ^ 3| ≤ 5 / y ^ 2) := by
  have habs :
      |y * Real.sin y - 2 * (1 - Real.cos y)| ≤ y * |Real.sin y| + 2 * (1 - Real.cos y) := by
    simpa only [abs_mul, abs_of_pos hy, abs_of_pos (two_pos : (0 : ℝ) < 2),
      abs_of_nonneg (sub_nonneg.mpr (Real.cos_le_one y))] using
      abs_sub (y * Real.sin y) (2 * (1 - Real.cos y))
  rw [abs_div, abs_of_pos (pow_pos hy 3)]
  refine ⟨?_, fun _ ↦ ?_⟩
  · have hs := (Real.abs_sin_le_abs (x := y)).trans_eq (abs_of_pos hy)
    have hnum : |y * Real.sin y - 2 * (1 - Real.cos y)| ≤ 2 * y ^ 2 :=
      habs.trans (by nlinarith [one_sub_cos_le_sq_div_two y])
    exact (div_le_div_of_nonneg_right hnum (by positivity)).trans_eq (by field_simp [hy.ne'])
  · have hnum : |y * Real.sin y - 2 * (1 - Real.cos y)| ≤ 5 * y :=
      habs.trans (by nlinarith [Real.abs_sin_le_one y, Real.neg_one_le_cos y])
    exact (div_le_div_of_nonneg_right hnum (by positivity)).trans_eq (by field_simp [hy.ne'])

private lemma tendsto_inv_sq_main_re :
    Tendsto (fun u : ℝ ↦
        ∑' n : ℕ, if n = 0 then (0 : ℝ) else (1 - Real.cos (u * (n : ℝ))) / (u * (n : ℝ) ^ 2))
      (𝓝[>] 0) (𝓝 (Real.pi / 2)) := by
  let g : ℝ → ℕ → ℝ := fun u n ↦
    if n = 0 then 0 else (1 - Real.cos (u * (n : ℝ))) / (u * (n : ℝ) ^ 2)
  let h : ℝ → ℕ → ℝ := fun u n ↦
    if n = 0 then 0 else ∫ y in (n : ℝ) * u..((n : ℝ) + 1) * u, (1 - Real.cos y) / y ^ 2
  have hlim_int : Tendsto (fun u : ℝ ↦ ∑' n : ℕ, h u n) (𝓝[>] 0) (𝓝 (Real.pi / 2)) := by
    have hsi0 : Tendsto Real.sineIntegral (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
      simpa only [Real.sineIntegral_zero] using tendsto_nhdsWithin_of_tendsto_nhds
        (s := Set.Ioi (0 : ℝ)) (Real.continuous_sineIntegral.continuousAt (x := (0 : ℝ)))
    have h0 := ((tendsto_const_nhds (x := Real.pi / 2)).sub hsi0).add
      tendsto_one_sub_cos_div_nhdsGT
    rw [sub_zero, add_zero] at h0
    exact h0.congr' (eventually_nhdsWithin_of_forall fun u hu ↦
      (tsum_integral_one_sub_cos_div_sq hu).symm)
  suffices hdiff : Tendsto (fun u : ℝ ↦ ∑' n : ℕ, (g u n - h u n)) (𝓝[>] 0) (𝓝 0) by
    have hsum := hlim_int.add hdiff; rw [add_zero] at hsum
    refine hsum.congr' (eventually_nhdsWithin_of_forall fun u hu ↦ ?_)
    have hs_g : Summable (g u) :=
      summable_div_mul_sq (F := fun x : ℝ ↦ 1 - Real.cos x) (C := 2) hu abs_one_sub_cos_le_two
    have hs_h := summable_integral_one_sub_cos_div_sq hu
    rw [← hs_h.tsum_add (hs_g.sub hs_h)]; exact tsum_congr fun n ↦ add_sub_cancel _ _
  have herr_bd : ∀ u ∈ Set.Ioo (0 : ℝ) 1, |(∑' n : ℕ, (g u n - h u n))| ≤
      2 * (u * (harmonic ⌊u⁻¹⌋₊ : ℝ)) +
        5 * ∑' n : ℕ, if ⌊u⁻¹⌋₊ < n then (1 : ℝ) / (n : ℝ) ^ 2 else 0 := fun u hu ↦ by
    have hu_pos : 0 < u := hu.1; set M : ℕ := ⌊u⁻¹⌋₊
    let B₁ : ℕ → ℝ := fun n ↦ if n = 0 then 0 else if n ≤ M then 2 * u / (n : ℝ) else 0
    let B₂ : ℕ → ℝ := fun n ↦ if M < n then 5 / (n : ℝ) ^ 2 else 0
    have hterm : ∀ n : ℕ, ‖g u n - h u n‖ ≤ B₁ n + B₂ n := fun n ↦ by
      rcases eq_or_ne n 0 with rfl | hn0; · simp [g, h, B₁, B₂]
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
      have hplus : (n : ℝ) * u + u = ((n : ℝ) + 1) * u := by ring
      have hi : IntervalIntegrable (fun y ↦ (1 - Real.cos y) / y ^ 2) volume
          ((n : ℝ) * u) ((n : ℝ) * u + u) := by
        rw [hplus]; exact intervalIntegrable_div_sq (continuous_const.sub Real.continuous_cos)
          (mul_pos hn_pos hu_pos) (by nlinarith)
      have hdv : ∀ y ∈ Set.Icc ((n : ℝ) * u) ((n : ℝ) * u + u),
          HasDerivAt (fun z : ℝ ↦ (1 - Real.cos z) / z ^ 2)
            ((y * Real.sin y - 2 * (1 - Real.cos y)) / y ^ 3) y := fun y hy ↦
        hasDerivAt_one_sub_cos_div_sq (lt_of_lt_of_le (mul_pos hn_pos hu_pos) hy.1)
      rw [show g u n - h u n = (1 - Real.cos ((n : ℝ) * u)) / ((n : ℝ) * u) ^ 2 * u -
          ∫ y in (n : ℝ) * u..(n : ℝ) * u + u, (1 - Real.cos y) / y ^ 2 by
        simp only [g, h, hn0, ↓reduceIte, hplus]; congr 2; field_simp [hu_pos.ne', hn_pos.ne']]
      by_cases hnM : n ≤ M
      · refine (norm_sub_integral_step_le (φ := fun y ↦ (1 - Real.cos y) / y ^ 2)
          (C := 2 / ((n : ℝ) * u)) hu_pos (by positivity) hi hdv
          (fun y hy ↦ (abs_deriv_one_sub_cos_div_sq_le
            (lt_of_lt_of_le (mul_pos hn_pos hu_pos) hy.1)).1.trans
            (div_le_div_of_nonneg_left (by norm_num) (mul_pos hn_pos hu_pos) hy.1))).trans_eq ?_
        simp only [B₁, B₂, hn0, hnM, not_lt.mpr hnM, ↓reduceIte, add_zero]
        field_simp [hu_pos.ne', hn_pos.ne']
      · refine (norm_sub_integral_step_le (φ := fun y ↦ (1 - Real.cos y) / y ^ 2)
          (C := 5 / ((n : ℝ) * u) ^ 2) hu_pos (by positivity) hi hdv
          (fun y hy ↦ by
            have hgt : 1 < (n : ℝ) * u := by
              simpa [hu_pos.ne'] using mul_lt_mul_of_pos_right
                ((Nat.floor_lt (inv_nonneg.mpr hu_pos.le)).mp (not_le.mp hnM)) hu_pos
            exact ((abs_deriv_one_sub_cos_div_sq_le
              (lt_of_lt_of_le (mul_pos hn_pos hu_pos) hy.1)).2 (lt_of_lt_of_le hgt hy.1)).trans
              (div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos (mul_pos hn_pos hu_pos))
                (sq_le_sq' (by nlinarith [hy.1, hn_pos, hu_pos]) hy.1)))).trans_eq ?_
        simp only [B₁, B₂, hn0, hnM, Nat.lt_of_not_le hnM, ↓reduceIte, zero_add]
        field_simp [hu_pos.ne', hn_pos.ne']
    have hB₁0 : ∀ n ∉ Finset.Icc 1 M, B₁ n = 0 := fun n hn ↦ by
      simp only [Finset.mem_Icc, not_and_or, not_le] at hn; dsimp [B₁]
      rcases hn with _ | h <;> [simp [show n = 0 by omega]; simp [not_le.mpr h]]
    have hsB₁ : Summable B₁ := summable_of_ne_finset_zero hB₁0
    have hsB₂ : Summable B₂ := (summable_inv_sq_nat.mul_left 5).of_nonneg_of_le
      (fun n ↦ by dsimp [B₂]; split_ifs <;> positivity)
      (fun n ↦ by dsimp [B₂]; by_cases hn : M < n <;> simp [hn, div_eq_mul_inv, mul_comm])
    have hB₁_eq : ∑' n : ℕ, B₁ n = 2 * (u * (harmonic M : ℝ)) := by
      rw [tsum_eq_sum hB₁0, harmonic_cast_eq_sum_Icc, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      have h1 : n ≠ 0 := by have := (Finset.mem_Icc.mp hn).1; omega
      simp [B₁, h1, (Finset.mem_Icc.mp hn).2]; ring
    have hB₂_eq : ∑' n : ℕ, B₂ n =
        5 * ∑' n : ℕ, if M < n then (1 : ℝ) / (n : ℝ) ^ 2 else 0 := by
      rw [← tsum_mul_left]; congr with n; dsimp [B₂]; split_ifs <;> ring
    have hs_norm : Summable fun n : ℕ ↦ ‖g u n - h u n‖ :=
      (hsB₁.add hsB₂).of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm
    rw [← Real.norm_eq_abs, ← hB₁_eq, ← hB₂_eq, ← hsB₁.tsum_add hsB₂]
    exact (norm_tsum_le_tsum_norm hs_norm).trans (hs_norm.tsum_le_tsum hterm (hsB₁.add hsB₂))
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ (by
      simpa only [Function.comp_apply, mul_zero, add_zero] using
        (tendsto_mul_harmonic_floor_inv.const_mul 2).add
          ((tendsto_tail_inv_sq.comp tendsto_floor_inv_atTop).const_mul 5)))
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with u hu
  rw [Real.norm_eq_abs]; exact herr_bd u hu

private lemma tendsto_nhdsNE_of_even_gt {f : ℝ → ℝ} {L : ℝ} (heven : ∀ u : ℝ, f (-u) = f u)
    (hgt : Tendsto f (𝓝[>] 0) (𝓝 L)) : Tendsto f (𝓝[≠] 0) (𝓝 L) := by
  have hneg : Tendsto (fun u : ℝ ↦ -u) (𝓝[<] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa using
      (continuous_neg.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun _ hx ↦ neg_pos.mpr hx⟩
  rw [← nhdsLT_sup_nhdsGT]
  exact ((hgt.comp hneg).congr fun u ↦ by simp only [Function.comp_apply, heven]).sup hgt

private lemma tsum_lurothReal_mul_div_eq_sub {F : ℝ → ℝ} {u : ℝ} (hu : 0 < u)
    (hs1 : Summable fun n : ℕ ↦
      if n = 0 then (0 : ℝ) else F (u * (n : ℝ)) / (u * (n : ℝ) ^ 2))
    (hs2 : Summable fun n : ℕ ↦
      if n = 0 then (0 : ℝ) else F (u * (n : ℝ)) / (u * (n : ℝ) ^ 2 * ((n : ℝ) + 1))) :
    (∑' n : ℕ, lurothMeasure.real {n} * F (u * (n : ℝ))) / u =
      (∑' n : ℕ, if n = 0 then (0 : ℝ) else F (u * (n : ℝ)) / (u * (n : ℝ) ^ 2)) -
        (∑' n : ℕ, if n = 0 then (0 : ℝ) else
          F (u * (n : ℝ)) / (u * (n : ℝ) ^ 2 * ((n : ℝ) + 1))) := by
  rw [← tsum_div_const, ← hs1.tsum_sub hs2]
  congr with n; rw [lurothMeasure_real_singleton_eq_sub]
  rcases eq_or_ne n 0 with rfl | hn; · simp
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  simp only [hn, ↓reduceIte]; field_simp [hu.ne', hn_pos.ne']

/-- Small-`u` real-part asymptotic of the Lüroth characteristic function:
$\mathrm{Re}(1 - \varphi(u)) / |u| \to \pi / 2$ as $u \to 0$ ($u \ne 0$). -/
theorem tendsto_one_sub_charFun_lurothRealMeasure_re_div_abs :
    Tendsto (fun u : ℝ ↦ (1 - charFun lurothRealMeasure u).re / |u|)
      (𝓝[≠] 0) (𝓝 (Real.pi / 2)) := by
  refine tendsto_nhdsNE_of_even_gt (fun u ↦ by
    simp_rw [one_sub_charFun_lurothRealMeasure_re, neg_mul, Real.cos_neg, abs_neg]) ?_
  have hrem := tendsto_inv_sq_mul_succ_rem (F := fun x ↦ 1 - Real.cos x) (c := 0)
    (fun x hx ↦ by
      rw [abs_of_nonneg (sub_nonneg.mpr (Real.cos_le_one x))]
      exact (one_sub_cos_le_abs x).trans_eq (abs_of_pos hx))
    tendsto_one_sub_cos_div_nhdsGT
  have hdiff := tendsto_inv_sq_main_re.sub hrem
  rw [sub_zero] at hdiff; refine hdiff.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  have hu_pos : 0 < u := hu
  have hs1 := summable_div_mul_sq (F := fun x : ℝ ↦ 1 - Real.cos x) (C := 2) hu_pos
    abs_one_sub_cos_le_two
  have hs2 := summable_div_mul_sq_succ (F := fun x : ℝ ↦ 1 - Real.cos x) hu_pos fun x hx ↦ by
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.cos_le_one x))]
    exact (one_sub_cos_le_abs x).trans_eq (abs_of_pos hx)
  rw [one_sub_charFun_lurothRealMeasure_re, abs_of_pos hu_pos,
    tsum_lurothReal_mul_div_eq_sub (F := fun x : ℝ ↦ 1 - Real.cos x) hu_pos hs1 hs2]

private lemma sum_Icc_one_eq_sum_range (g : ℕ → ℝ) (M : ℕ) :
    ∑ n ∈ Finset.Icc 1 M, g n = ∑ k ∈ Finset.range M, g (k + 1) := by
  induction M with
  | zero => simp
  | succ M ih => rw [Finset.sum_Icc_succ_top (Nat.succ_pos M), ih, Finset.sum_range_succ]

private lemma integral_sin_sub_id_div_sq {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ y in a..b, (Real.sin y - y) / y ^ 2 =
      (-Real.sin b / b - Real.modifiedCosineIntegral b) -
        (-Real.sin a / a - Real.modifiedCosineIntegral a) := by
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun z : ℝ ↦ -Real.sin z / z - Real.modifiedCosineIntegral z) (fun y hy ↦ ?_)
    (intervalIntegrable_div_sq (Real.continuous_sin.sub continuous_id) ha hab)
  have hy_pos : 0 < y := lt_of_lt_of_le ha (Set.uIcc_of_le hab ▸ hy).1
  refine (((Real.hasDerivAt_sin y).neg.div (hasDerivAt_id y) hy_pos.ne').sub
    (Real.hasDerivAt_modifiedCosineIntegral y)).congr_deriv ?_
  simp only [Pi.neg_apply, id_eq]; field_simp [hy_pos.ne']; ring

private lemma integral_sin_div_sq {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ y in a..b, Real.sin y / y ^ 2 =
      (Real.cosineIntegral b - Real.sin b / b) - (Real.cosineIntegral a - Real.sin a / a) := by
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun z : ℝ ↦ Real.cosineIntegral z - Real.sin z / z) (fun y hy ↦ ?_)
    (intervalIntegrable_div_sq Real.continuous_sin ha hab)
  have hy_pos : 0 < y := lt_of_lt_of_le ha (Set.uIcc_of_le hab ▸ hy).1
  refine ((Real.hasDerivAt_cosineIntegral hy_pos.ne').sub
    ((Real.hasDerivAt_sin y).div (hasDerivAt_id y) hy_pos.ne')).congr_deriv ?_
  simp only [id_eq]; field_simp [hy_pos.ne']; ring

private lemma high_sin_div_sq_err_le {u : ℝ} (hu : 0 < u) :
    |∑' k : ℕ, Real.sin (u * ((⌊u⁻¹⌋₊ + 1 + k : ℕ) : ℝ)) /
          (u * ((⌊u⁻¹⌋₊ + 1 + k : ℕ) : ℝ) ^ 2) -
        (Real.sin (((⌊u⁻¹⌋₊ + 1 : ℕ) : ℝ) * u) / (((⌊u⁻¹⌋₊ + 1 : ℕ) : ℝ) * u) -
          Real.cosineIntegral (((⌊u⁻¹⌋₊ + 1 : ℕ) : ℝ) * u))| ≤
      3 * ∑' n : ℕ, if ⌊u⁻¹⌋₊ < n then (1 : ℝ) / (n : ℝ) ^ 2 else 0 := by
  set M : ℕ := ⌊u⁻¹⌋₊
  let a : ℕ → ℝ := fun k ↦ ((M + 1 + k : ℕ) : ℝ) * u
  have ha_pos : ∀ k : ℕ, 1 < a k := fun k ↦ by
    simpa [a, hu.ne'] using mul_lt_mul_of_pos_right (lt_of_lt_of_le (Nat.lt_floor_add_one u⁻¹)
      (by exact_mod_cast Nat.le_add_right (M + 1) k)) hu
  let f : ℕ → ℝ := fun k ↦
    Real.sin (u * ((M + 1 + k : ℕ) : ℝ)) / (u * ((M + 1 + k : ℕ) : ℝ) ^ 2)
  let h : ℕ → ℝ := fun k ↦ ∫ y in a k..a (k + 1), Real.sin y / y ^ 2
  have hi_sin : ∀ k : ℕ, IntervalIntegrable (fun y : ℝ ↦ Real.sin y / y ^ 2) volume
      (a k) (a (k + 1)) := fun k ↦ intervalIntegrable_div_sq Real.continuous_sin
    (lt_trans zero_lt_one (ha_pos k))
    (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ _) hu.le)
  have hsf : Summable f := ((summable_div_mul_sq hu Real.abs_sin_le_one).comp_injective
    (fun k₁ k₂ (hk : M + 1 + k₁ = M + 1 + k₂) ↦ by omega)).congr fun k ↦ by simp [f]
  have hdiff_bd : ∀ k : ℕ, ‖f k - h k‖ ≤ 3 / ((M + 1 + k : ℕ) : ℝ) ^ 2 := fun k ↦ by
    have hk_pos : (0 : ℝ) < ((M + 1 + k : ℕ) : ℝ) := by positivity
    have hplus : a k + u = a (k + 1) := by dsimp [a]; push_cast; ring
    rw [show f k - h k = Real.sin (a k) / (a k) ^ 2 * u -
        ∫ y in a k..a k + u, Real.sin y / y ^ 2 by
      dsimp [f, h]; rw [hplus]; congr 2; dsimp [a]; push_cast
      field_simp [hu.ne', hk_pos.ne']]
    refine (norm_sub_integral_step_le (φ := fun y ↦ Real.sin y / y ^ 2)
      (φ' := fun z ↦ (Real.cos z * z - 2 * Real.sin z) / z ^ 3)
      (C := 3 / (a k) ^ 2) hu (by positivity) (hplus ▸ hi_sin k)
      (fun z hz ↦ by
        have hz0 : 0 < z := lt_trans zero_lt_one (lt_of_lt_of_le (ha_pos k) hz.1)
        refine ((Real.hasDerivAt_sin z).div ((hasDerivAt_id z).pow 2)
          (pow_ne_zero 2 hz0.ne')).congr_deriv ?_
        simp only [Pi.pow_apply, id_eq]; field_simp [hz0.ne']; ring)
      (fun z hz ↦ by
        have hz0 : 0 < z := lt_trans zero_lt_one (lt_of_lt_of_le (ha_pos k) hz.1)
        rw [abs_div, abs_of_pos (pow_pos hz0 3)]
        have hnum : |Real.cos z * z - 2 * Real.sin z| ≤ 3 * z := (abs_sub _ _).trans (by
          rw [abs_mul, abs_of_pos hz0, abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)]
          linarith [mul_le_of_le_one_left hz0.le (Real.abs_cos_le_one z),
            Real.abs_sin_le_one z, ha_pos k, hz.1])
        exact ((div_le_div_of_nonneg_right hnum (by positivity)).trans_eq
          (by field_simp [hz0.ne'])).trans (div_le_div_of_nonneg_left (by norm_num)
            (by positivity) (sq_le_sq' (by linarith [ha_pos k, hz.1]) hz.1)))).trans_eq ?_
    dsimp [a]; field_simp [hu.ne', hk_pos.ne']
  have hs_tail : Summable fun k : ℕ ↦ (3 : ℝ) / ((M + 1 + k : ℕ) : ℝ) ^ 2 :=
    ((summable_inv_sq_nat.comp_injective
      (fun k₁ k₂ (hk : M + 1 + k₁ = M + 1 + k₂) ↦ by omega))).mul_left 3 |>.congr fun k ↦ by
      simp [div_eq_mul_inv]
  have hs_norm : Summable fun k : ℕ ↦ ‖f k - h k‖ :=
    hs_tail.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hdiff_bd
  have hsh : Summable h := (hsf.sub hs_norm.of_norm).congr fun k ↦ by ring
  have hsum_h : ∑' k : ℕ, h k = Real.sin (a 0) / a 0 - Real.cosineIntegral (a 0) := by
    have ha_top : Tendsto a atTop atTop :=
      ((tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat (M + 1))).congr fun k ↦ by
        dsimp [Function.comp_apply]; congr 1; omega).atTop_mul_const hu
    have hsin : Tendsto (fun N : ℕ ↦ Real.sin (a N) / a N) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ by
        have hp := lt_trans zero_lt_one (ha_pos N)
        rw [Real.norm_eq_abs, abs_div, abs_of_pos hp]
        exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) hp.le)
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop ha_top))
    have ht2 : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, h k) atTop
        (𝓝 ((0 - 0) - (Real.cosineIntegral (a 0) - Real.sin (a 0) / a 0))) := by
      simp_rw [fun N ↦ show ∑ k ∈ Finset.range N, h k =
          (Real.cosineIntegral (a N) - Real.sin (a N) / a N) -
            (Real.cosineIntegral (a 0) - Real.sin (a 0) / a 0) from
        (intervalIntegral.sum_integral_adjacent_intervals fun k _ ↦ hi_sin k).trans
          (integral_sin_div_sq (lt_trans zero_lt_one (ha_pos 0))
            (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_add_right _ N) hu.le))]
      exact ((Real.tendsto_cosineIntegral_atTop.comp ha_top).sub hsin).sub tendsto_const_nhds
    exact (tendsto_nhds_unique hsh.hasSum.tendsto_sum_nat ht2).trans (by ring)
  have htail_eq : ∑' k : ℕ, (3 : ℝ) / ((M + 1 + k : ℕ) : ℝ) ^ 2 =
      3 * ∑' n : ℕ, if M < n then (1 : ℝ) / (n : ℝ) ^ 2 else 0 := by
    rw [← tsum_tail_inv_sq_eq M, ← tsum_mul_left]; congr with k; ring
  rw [← hsum_h, ← hsf.tsum_sub hsh, ← Real.norm_eq_abs, ← htail_eq]
  exact (norm_tsum_le_tsum_norm hs_norm).trans (hs_norm.tsum_le_tsum hdiff_bd hs_tail)

private lemma tendsto_high_sin_div_sq_err :
    Tendsto (fun u : ℝ ↦
        ∑' k : ℕ, Real.sin (u * ((⌊u⁻¹⌋₊ + 1 + k : ℕ) : ℝ)) /
            (u * ((⌊u⁻¹⌋₊ + 1 + k : ℕ) : ℝ) ^ 2) -
          (Real.sin (((⌊u⁻¹⌋₊ + 1 : ℕ) : ℝ) * u) / (((⌊u⁻¹⌋₊ + 1 : ℕ) : ℝ) * u) -
            Real.cosineIntegral (((⌊u⁻¹⌋₊ + 1 : ℕ) : ℝ) * u)))
      (𝓝[>] 0) (𝓝 0) := by
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ (by
      simpa only [Function.comp_apply, mul_zero] using
        (tendsto_tail_inv_sq.comp tendsto_floor_inv_atTop).const_mul 3))
  filter_upwards [self_mem_nhdsWithin] with u hu
  rw [Real.norm_eq_abs]; exact high_sin_div_sq_err_le hu

private lemma abs_sin_sub_id_deriv_num_le {y : ℝ} (hy : 0 ≤ y) :
    |y * Real.cos y + y - 2 * Real.sin y| ≤ (3 / 2 : ℝ) * y ^ 3 := by
  have hm := abs_sub_le_of_hasDerivAt_Icc
    (f := fun z : ℝ ↦ z * Real.cos z + z - 2 * Real.sin z)
    (f' := fun t ↦ 1 - Real.cos t - t * Real.sin t) (C := (3 / 2 : ℝ) * y ^ 2) hy
    (fun t _ ↦ (((hasDerivAt_id t).mul (Real.hasDerivAt_cos t)).add (hasDerivAt_id t) |>.sub
      ((Real.hasDerivAt_sin t).const_mul (2 : ℝ))).congr_deriv (by simp; ring))
    fun t ht ↦ by
      have htsq : t ^ 2 ≤ y ^ 2 := by nlinarith [ht.1, ht.2]
      have h1 : |1 - Real.cos t| ≤ t ^ 2 / 2 := (abs_of_nonneg (sub_nonneg.mpr
        (Real.cos_le_one t))).trans_le (one_sub_cos_le_sq_div_two t)
      have h2 : |t * Real.sin t| ≤ t * t := by
        rw [abs_mul, abs_of_nonneg ht.1]
        exact mul_le_mul_of_nonneg_left
          ((Real.abs_sin_le_abs (x := t)).trans_eq (abs_of_nonneg ht.1)) ht.1
      exact (abs_sub _ _).trans (by linarith)
  simp only [zero_mul, zero_add, Real.sin_zero, mul_zero, sub_zero, zero_sub, abs_neg] at hm
  linarith [show ((3 / 2 : ℝ) * y ^ 2) * y = (3 / 2 : ℝ) * y ^ 3 by ring]

private lemma tendsto_sinc_nhdsGT : Tendsto Real.sinc (𝓝[>] 0) (𝓝 1) := by
  simpa only [Real.sinc_zero] using (Real.continuous_sinc.continuousAt (x := (0 : ℝ))).tendsto
    |>.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))

private lemma tendsto_inv_sq_main_im_add_log :
    Tendsto (fun u : ℝ ↦
        (∑' n : ℕ, if n = 0 then (0 : ℝ) else Real.sin (u * (n : ℝ)) / (u * (n : ℝ) ^ 2)) +
          Real.log u)
      (𝓝[>] 0) (𝓝 1) := by
  have hid0 : Tendsto (fun u : ℝ ↦ u) (𝓝[>] 0) (𝓝 (0 : ℝ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi (0 : ℝ)) continuousAt_id
  have hM_mul : Tendsto (fun u : ℝ ↦ (⌊u⁻¹⌋₊ : ℝ) * u) (𝓝[>] 0) (𝓝 1) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun u : ℝ ↦ 1 - u)
      (by simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hid0)
      tendsto_const_nhds
      (eventually_nhdsWithin_of_forall fun u hu ↦ by
        have hm := mul_lt_mul_of_pos_right
          (by linarith [Nat.lt_floor_add_one u⁻¹] : u⁻¹ - 1 < (⌊u⁻¹⌋₊ : ℝ)) hu
        rw [sub_mul, inv_mul_cancel₀ hu.ne', one_mul] at hm; exact hm.le)
      (eventually_nhdsWithin_of_forall fun u hu ↦ by
        have hm := mul_le_mul_of_nonneg_right (Nat.floor_le (inv_nonneg.mpr hu.le)) hu.le
        rwa [inv_mul_cancel₀ hu.ne'] at hm)
  have hM1_mul : Tendsto (fun u : ℝ ↦ ((⌊u⁻¹⌋₊ + 1 : ℕ) : ℝ) * u) (𝓝[>] 0) (𝓝 1) := by
    simpa only [add_zero] using (hM_mul.add hid0).congr fun u ↦ by push_cast; ring
  have hlow_err : Tendsto (fun u : ℝ ↦
      ∑ n ∈ Finset.Icc 1 ⌊u⁻¹⌋₊, Real.sin (u * (n : ℝ)) / (u * (n : ℝ) ^ 2) -
        ((harmonic ⌊u⁻¹⌋₊ : ℝ) +
          ((-Real.sin (((⌊u⁻¹⌋₊ + 1 : ℕ) : ℝ) * u) / (((⌊u⁻¹⌋₊ + 1 : ℕ) : ℝ) * u) -
              Real.modifiedCosineIntegral (((⌊u⁻¹⌋₊ + 1 : ℕ) : ℝ) * u)) -
            (-Real.sin u / u - Real.modifiedCosineIntegral u)))) (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      (by simpa only [mul_zero] using hid0.const_mul (3 / 2 : ℝ)))
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with u hu
    have hu_pos : 0 < u := hu.1; set M : ℕ := ⌊u⁻¹⌋₊
    have hadj := intervalIntegral.sum_integral_adjacent_intervals
      (f := fun y : ℝ ↦ (Real.sin y - y) / y ^ 2) (μ := volume)
      (a := fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) * u) (n := M) fun k _ ↦
        intervalIntegrable_div_sq (Real.continuous_sin.sub continuous_id)
          (mul_pos (Nat.cast_pos.mpr (Nat.succ_pos k)) hu_pos)
          (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ (k + 1)) hu_pos.le)
    simp only [zero_add, Nat.cast_one, one_mul] at hadj
    rw [← integral_sin_sub_id_div_sq hu_pos
        (le_mul_of_one_le_left hu_pos.le (by exact_mod_cast Nat.succ_pos M)),
      ← hadj, harmonic_cast_eq_sum_Icc, sum_Icc_one_eq_sum_range, sum_Icc_one_eq_sum_range,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans
      ((Finset.sum_le_sum (g := fun _ ↦ (3 / 2 : ℝ) * u ^ 2) fun k _ ↦ ?_).trans ?_)
    · have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k)
      have hplus : ((k + 1 : ℕ) : ℝ) * u + u = ((k + 1 + 1 : ℕ) : ℝ) * u := by push_cast; ring
      rw [show Real.sin (u * ((k + 1 : ℕ) : ℝ)) / (u * ((k + 1 : ℕ) : ℝ) ^ 2) -
            ((1 : ℝ) / ((k + 1 : ℕ) : ℝ) +
              ∫ y in ((k + 1 : ℕ) : ℝ) * u..((k + 1 + 1 : ℕ) : ℝ) * u,
                (Real.sin y - y) / y ^ 2) =
          (Real.sin (((k + 1 : ℕ) : ℝ) * u) - ((k + 1 : ℕ) : ℝ) * u) /
              (((k + 1 : ℕ) : ℝ) * u) ^ 2 * u -
            ∫ y in ((k + 1 : ℕ) : ℝ) * u..((k + 1 : ℕ) : ℝ) * u + u,
              (Real.sin y - y) / y ^ 2 by
        rw [hplus]; field_simp [hu_pos.ne', hk_pos.ne']; ring]
      exact norm_sub_integral_step_le (φ := fun y ↦ (Real.sin y - y) / y ^ 2)
        (φ' := fun y ↦ (y * Real.cos y + y - 2 * Real.sin y) / y ^ 3)
        (C := (3 / 2 : ℝ)) hu_pos (by norm_num)
        (hplus ▸ intervalIntegrable_div_sq (Real.continuous_sin.sub continuous_id)
          (mul_pos hk_pos hu_pos) (by nlinarith))
        (fun y hy ↦ by
          have hy0 : 0 < y := lt_of_lt_of_le (mul_pos hk_pos hu_pos) hy.1
          refine (((Real.hasDerivAt_sin y).sub (hasDerivAt_id y)).div
            ((hasDerivAt_id y).pow 2) (pow_ne_zero 2 hy0.ne')).congr_deriv ?_
          simp only [Pi.sub_apply, Pi.pow_apply, id_eq]; field_simp [hy0.ne']; ring)
        (fun y hy ↦ by
          have hy0 : 0 < y := lt_of_lt_of_le (mul_pos hk_pos hu_pos) hy.1
          rw [abs_div, abs_of_pos (pow_pos hy0 3)]
          exact (div_le_div_of_nonneg_right (abs_sin_sub_id_deriv_num_le hy0.le)
            (by positivity)).trans_eq (by field_simp [hy0.ne']))
    · simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hle := mul_le_mul_of_nonneg_right (Nat.floor_le (inv_nonneg.mpr hu_pos.le)) hu_pos.le
      rw [inv_mul_cancel₀ hu_pos.ne'] at hle; nlinarith
  have hlogM : Tendsto (fun u : ℝ ↦ Real.log ((⌊u⁻¹⌋₊ : ℝ) * u)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Function.comp_def, Real.log_one] using
      (Real.continuousAt_log one_ne_zero).tendsto.comp hM_mul
  have hlogM1 : Tendsto (fun u : ℝ ↦ Real.log (((⌊u⁻¹⌋₊ + 1 : ℕ) : ℝ) * u)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Function.comp_def, Real.log_one] using
      (Real.continuousAt_log one_ne_zero).tendsto.comp hM1_mul
  have hcin : Tendsto Real.modifiedCosineIntegral (𝓝[>] 0) (𝓝 0) := by
    simpa only [Real.modifiedCosineIntegral_zero] using
      (Real.continuous_modifiedCosineIntegral.continuousAt (x := 0)).tendsto.mono_left
        nhdsWithin_le_nhds
  have hcomb := (((((hlow_err.add tendsto_high_sin_div_sq_err).add
    (Real.tendsto_harmonic_sub_log.comp tendsto_floor_inv_atTop)).sub_const
      Real.eulerMascheroniConstant).add hlogM).sub hlogM1).add (tendsto_sinc_nhdsGT.add hcin)
  rw [show (0 : ℝ) + 0 + Real.eulerMascheroniConstant - Real.eulerMascheroniConstant + 0 - 0 +
    (1 + 0) = 1 by ring] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with u hu
  have hu_pos : 0 < u := hu.1; set M : ℕ := ⌊u⁻¹⌋₊
  have hM_pos : (0 : ℝ) < M :=
    Nat.cast_pos.mpr (Nat.le_floor (by simpa using (one_le_inv₀ hu_pos).mpr hu.2.le))
  have hsplit := (summable_div_mul_sq hu_pos Real.abs_sin_le_one).sum_add_tsum_nat_add (M + 1)
  rw [show ∑ i ∈ Finset.range (M + 1),
      (if i = 0 then (0 : ℝ) else Real.sin (u * (i : ℝ)) / (u * (i : ℝ) ^ 2)) =
      ∑ n ∈ Finset.Icc 1 M, Real.sin (u * (n : ℝ)) / (u * (n : ℝ) ^ 2) from by
        rw [Finset.sum_range_succ', sum_Icc_one_eq_sum_range]; simp [Nat.add_eq_zero_iff],
    show ∑' k : ℕ, (if k + (M + 1) = 0 then (0 : ℝ) else
        Real.sin (u * ((k + (M + 1) : ℕ) : ℝ)) / (u * ((k + (M + 1) : ℕ) : ℝ) ^ 2)) =
      ∑' k : ℕ, Real.sin (u * ((M + 1 + k : ℕ) : ℝ)) / (u * ((M + 1 + k : ℕ) : ℝ) ^ 2) from
        tsum_congr fun k ↦ by simp [show k + (M + 1) = M + 1 + k by omega]] at hsplit
  dsimp only [Function.comp_apply]; conv_rhs => rw [← hsplit]
  rw [Real.cosineIntegral_of_pos (by positivity : 0 < ((M + 1 : ℕ) : ℝ) * u),
    Real.log_mul hM_pos.ne' hu_pos.ne', Real.sinc_of_ne_zero hu_pos.ne']; ring

/-- Small-`u` imaginary-part asymptotic of the Lüroth characteristic function:
$\mathrm{Im}(\varphi(u)) / u + \log |u| \to 0$ as $u \to 0$ ($u \ne 0$). -/
theorem tendsto_charFun_lurothRealMeasure_im_div_add_log_abs :
    Tendsto (fun u : ℝ ↦ (charFun lurothRealMeasure u).im / u + Real.log |u|)
      (𝓝[≠] 0) (𝓝 0) := by
  refine tendsto_nhdsNE_of_even_gt (fun u ↦ by
    have him : (charFun lurothRealMeasure (-u)).im = -(charFun lurothRealMeasure u).im := by
      simp_rw [charFun_lurothRealMeasure_im, neg_mul, Real.sin_neg, mul_neg, tsum_neg]
    rw [him, neg_div_neg_eq, abs_neg]) ?_
  have hsinc : Tendsto (fun x : ℝ ↦ Real.sin x / x) (𝓝[>] 0) (𝓝 1) :=
    tendsto_sinc_nhdsGT.congr'
      (eventually_nhdsWithin_of_forall fun _ hx ↦ Real.sinc_of_ne_zero hx.ne')
  have hrem := tendsto_inv_sq_mul_succ_rem (F := Real.sin) (c := 1)
    (fun x hx ↦ (Real.abs_sin_le_abs (x := x)).trans_eq (abs_of_pos hx)) hsinc
  have hdiff := tendsto_inv_sq_main_im_add_log.sub hrem
  rw [sub_self] at hdiff; refine hdiff.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  have hu_pos : 0 < u := hu
  have hs1 := summable_div_mul_sq (F := Real.sin) (C := 1) hu_pos Real.abs_sin_le_one
  have hs2 := summable_div_mul_sq_succ (F := Real.sin) hu_pos fun x hx ↦
    (Real.abs_sin_le_abs (x := x)).trans_eq (abs_of_pos hx)
  rw [charFun_lurothRealMeasure_im, abs_of_pos hu_pos,
    tsum_lurothReal_mul_div_eq_sub (F := Real.sin) hu_pos hs1 hs2, add_sub_right_comm]

end CharacteristicFunction

end Papers.arxiv_2110_01132
