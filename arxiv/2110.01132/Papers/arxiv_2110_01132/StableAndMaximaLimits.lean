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

public import PaperLib.Probability.Distributions.Frechet
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Probability.Distributions.Cauchy
public import Papers.arxiv_2110_01132.LurothCharFun
public import Papers.arxiv_2110_01132.LurothMap
public import TauCeti.Probability.Distributions.Stable.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Probability.Independence.CharacteristicFunction
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Cdf
import TauCeti.Probability.Distributions.Cauchy.Basic
import TauCeti.Probability.Distributions.Stable.Exponent

/-!
# Stable Limit, Cauchy Disproof, Weak Laws, and Fréchet Maxima for Lüroth Digits

Formalization of Section 3a of Athreya and Athreya, *Extrema of Luroth Digits and a zeta
function limit relation* (`arXiv:2110.01132v1`), proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) with zero `megatheorem`s or additional axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2110_01132

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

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


private lemma abs_sub_le_of_hasDerivAt_Icc {f f' : ℝ → ℝ} {a b C : ℝ} (hab : a ≤ b)
    (hd : ∀ y ∈ Set.Icc a b, HasDerivAt f (f' y) y) (hbd : ∀ y ∈ Set.Icc a b, |f' y| ≤ C) :
    |f a - f b| ≤ C * (b - a) := by
  have hm := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ) (f := f) (s := Set.Icc a b)
    (C := C) (fun y hy ↦ (hd y hy).differentiableAt)
    (fun y hy ↦ by rw [(hd y hy).deriv, Real.norm_eq_abs]; exact hbd y hy)
    (convex_Icc a b) ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩
  rwa [norm_sub_rev, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr hab)] at hm


/-! ### 2. Exact 1-Stable Limit for `(S_k - k log k) / k` -/

section StableLimit

/-- Exact 1-stable limit measure (`α = 1`, `β = 1`, scale `s = π / 2`, `S₀`-location
`m₀ = log (π / 2)`) of `(S_k - k log k) / k` for i.i.d. Lüroth digits. -/
def lurothStableLimitMeasure : Measure ℝ :=
  TauCeti.Probability.stableMeasure 1 1 ⟨Real.pi / 2, by positivity⟩ (Real.log (Real.pi / 2))

/-- Definitional unfolding of `lurothStableLimitMeasure`. -/
theorem lurothStableLimitMeasure_def :
    lurothStableLimitMeasure =
      TauCeti.Probability.stableMeasure 1 1 ⟨Real.pi / 2, by positivity⟩
        (Real.log (Real.pi / 2)) := by rfl

/-- `lurothStableLimitMeasure` is a probability measure on `ℝ`. -/
instance instIsProbabilityMeasureLurothStableLimitMeasure :
    IsProbabilityMeasure lurothStableLimitMeasure := by
  rw [lurothStableLimitMeasure_def]
  exact TauCeti.Probability.isProbabilityMeasure_stableMeasure ⟨zero_lt_one, by norm_num⟩
    (by norm_num) _ _

/-- Exact characteristic function of `lurothStableLimitMeasure`:
$\exp(-(\pi/2)|t| - i t \log |t|)$. -/
theorem charFun_lurothStableLimitMeasure (t : ℝ) :
    charFun lurothStableLimitMeasure t =
      Complex.exp (-(Real.pi / 2) * |t| - ((t * Real.log |t| : ℝ) : ℂ) * Complex.I) := by
  let s : ℝ≥0 := ⟨Real.pi / 2, Real.pi_div_two_pos.le⟩
  rw [lurothStableLimitMeasure_def]
  refine (TauCeti.Probability.charFun_stableMeasure ⟨zero_lt_one, by norm_num⟩ (by norm_num)
    s (Real.log (Real.pi / 2)) t).trans ?_
  rw [TauCeti.Probability.stableCharacteristicExponent_add_location_eq_s1_one,
    TauCeti.Probability.stableS1Location_one]
  have hcoe : (s : ℝ) = Real.pi / 2 := rfl
  have h1 : Real.log (Real.pi / 2) - 2 / Real.pi * 1 * (Real.pi / 2) * Real.log (Real.pi / 2) =
      0 := by field_simp [Real.pi_ne_zero]; ring
  have h2 : 2 / Real.pi * 1 * (Real.pi / 2) = 1 := by field_simp [Real.pi_ne_zero]
  simp_rw [hcoe]
  rw [abs_mul, abs_of_pos Real.pi_div_two_pos, h1, zero_mul, zero_sub, h2, one_mul]
  congr 1; push_cast; ring

private lemma charFun_map_sampleSum_mul {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : ℕ → Ω → ℕ} (hX : ProbabilityTheory.IsIIDSample X lurothMeasure μ) (k : ℕ) (r t : ℝ) :
    charFun (μ.map (fun ω ↦ r * sampleSum X k ω)) t =
      (charFun lurothRealMeasure (r * t)) ^ k := by
  have := hX.isProbabilityMeasure_left
  let Y : ℕ → Ω → ℝ := fun i ω ↦ (X i ω : ℝ)
  have hY : ProbabilityTheory.IsIIDSample Y lurothRealMeasure μ := by
    rw [lurothRealMeasure_def]
    exact hX.comp_measurable (measurable_from_top : Measurable (Nat.cast : ℕ → ℝ))
  have hcf := congr_fun ((hY.iIndepFun.restrict (Finset.range k)).charFun_map_fun_finsetSum_eq_prod
    (fun i _ ↦ (hY.measurable i).aemeasurable)) (r * t)
  rw [show (fun ω ↦ ∑ i ∈ Finset.range k, Y i ω) = sampleSum X k from by
        ext ω; rw [sampleSum_apply],
    Finset.prod_apply] at hcf
  simp_rw [hY.map_eq, Finset.prod_const, Finset.card_range] at hcf
  rw [charFun_map_mul_comp (measurable_sampleSum hX.measurable k).aemeasurable, hcf]

/-- Exact characteristic function of `(S_k - k log k) / k` at `t : ℝ`. -/
theorem charFun_map_sampleSum_sub_mul_log_div {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : ℕ → Ω → ℕ} (hX : ProbabilityTheory.IsIIDSample X lurothMeasure μ) (k : ℕ) (t : ℝ) :
    charFun (μ.map (fun ω ↦ (sampleSum X k ω - (k : ℝ) * Real.log k) / k)) t =
      (charFun lurothRealMeasure (t / k)) ^ k *
        Complex.exp (-(((t * Real.log k : ℝ) : ℂ) * Complex.I)) := by
  have := hX.isProbabilityMeasure_left
  rcases eq_or_ne k 0 with rfl | hk
  · rw [show (fun ω ↦ (sampleSum X 0 ω - ((0 : ℕ) : ℝ) * Real.log ((0 : ℕ) : ℝ)) /
        ((0 : ℕ) : ℝ)) = fun _ ↦ (0 : ℝ) by ext ω; simp,
      Measure.map_const, measure_univ, one_smul, charFun_dirac]
    simp
  · have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk
    have hsplit : (fun ω ↦ (sampleSum X k ω - (k : ℝ) * Real.log k) / k) =
        (fun x ↦ x + (-Real.log k)) ∘ (fun ω ↦ (k : ℝ)⁻¹ * sampleSum X k ω) := by
      ext ω; simp only [Function.comp_apply]; field_simp [hk0]; ring
    rw [hsplit, ← Measure.map_map (measurable_add_const _)
        ((measurable_sampleSum hX.measurable k).const_mul (k : ℝ)⁻¹), charFun_map_add_const,
      charFun_map_sampleSum_mul hX k (k : ℝ)⁻¹ t, inv_mul_eq_div]
    congr 2; rw [Real.inner_apply]; push_cast; ring

private lemma norm_complex_le_abs_re_add_abs_im (z : ℂ) : ‖z‖ ≤ |z.re| + |z.im| := by
  calc ‖z‖ = ‖(z.re : ℂ) + (z.im : ℂ) * Complex.I‖ := by rw [Complex.re_add_im]
    _ ≤ ‖(z.re : ℂ)‖ + ‖(z.im : ℂ) * Complex.I‖ := norm_add_le _ _
    _ = |z.re| + |z.im| := by simp

private lemma abs_sin_sub_id_le_sq (x : ℝ) : |Real.sin x - x| ≤ x ^ 2 := by
  wlog hx : 0 ≤ x
  · have h := this (-x) (by linarith)
    rwa [show Real.sin (-x) - -x = -(Real.sin x - x) by rw [Real.sin_neg]; ring,
      abs_neg, neg_sq] at h
  simpa [sq, abs_sub_comm] using abs_sub_le_of_hasDerivAt_Icc (f := fun z : ℝ ↦ Real.sin z - z)
    (f' := fun t ↦ Real.cos t - 1) (C := x) hx
    (fun t _ ↦ (Real.hasDerivAt_sin t).sub (hasDerivAt_id t)) fun t ht ↦ by
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Real.cos_le_one t))]
      exact (one_sub_cos_le_abs t).trans (by rw [abs_of_nonneg ht.1]; exact ht.2)

private lemma norm_exp_mul_I_sub_one_le (θ : ℝ) :
    ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ≤ 2 * |θ| := by
  refine (norm_complex_le_abs_re_add_abs_im _).trans ?_
  simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, sub_zero,
    abs_sub_comm (Real.cos θ) 1, abs_of_nonneg (sub_nonneg.mpr (Real.cos_le_one θ))]
  linarith [one_sub_cos_le_abs θ, Real.abs_sin_le_abs (x := θ)]

private lemma norm_exp_mul_I_sub_one_sub_le (θ : ℝ) :
    ‖Complex.exp ((θ : ℂ) * Complex.I) - 1 - (θ : ℂ) * Complex.I‖ ≤ (3 / 2 : ℝ) * θ ^ 2 := by
  refine (norm_complex_le_abs_re_add_abs_im _).trans ?_
  simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re,
    mul_zero, Complex.ofReal_im, Complex.I_im, sub_self, sub_zero, Complex.sub_im,
    Complex.one_im, Complex.mul_im, mul_one, add_zero, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im, abs_sub_comm (Real.cos θ) 1,
    abs_of_nonneg (sub_nonneg.mpr (Real.cos_le_one θ))]
  linarith [one_sub_cos_le_sq_div_two θ, abs_sin_sub_id_le_sq θ]

private lemma tendsto_log_sq_div_nat :
    Tendsto (fun k : ℕ ↦ (Real.log k) ^ 2 / (k : ℝ)) atTop (𝓝 0) := by
  have h := (((isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero
    |>.comp tendsto_natCast_atTop_atTop).pow 2)
  rw [zero_pow two_ne_zero] at h
  refine h.congr' (eventually_atTop.mpr ⟨1, fun k hk ↦ ?_⟩)
  dsimp only [Function.comp_apply]
  rw [div_pow, ← Real.rpow_natCast ((k : ℝ) ^ (1 / 2 : ℝ)) 2, Nat.cast_ofNat,
    ← Real.rpow_mul (Nat.cast_nonneg k)]
  norm_num

private lemma tendsto_mul_charFun_lurothReal_sub_one {a : ℕ → ℝ} (ha : Tendsto a atTop atTop)
    {t : ℝ} (ht : t ≠ 0) :
    Tendsto (fun k : ℕ ↦ (a k : ℂ) * (charFun lurothRealMeasure (t / a k) - 1) -
        ((t * Real.log (a k) : ℝ) : ℂ) * Complex.I)
      atTop (𝓝 (-(Real.pi / 2) * |t| - ((t * Real.log |t| : ℝ) : ℂ) * Complex.I)) := by
  have ha_pos : ∀ᶠ k : ℕ in atTop, 0 < a k := ha (eventually_gt_atTop 0)
  have hu : Tendsto (fun k : ℕ ↦ t / a k) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.div_atTop ha,
      ha_pos.mono fun _ hk ↦ div_ne_zero ht hk.ne'⟩
  have hre : Tendsto (fun k : ℕ ↦ a k * (charFun lurothRealMeasure (t / a k) - 1).re)
      atTop (𝓝 (-(Real.pi / 2) * |t|)) := by
    have hc := (tendsto_one_sub_charFun_lurothRealMeasure_re_div_abs.comp hu).const_mul (-|t|)
    rw [neg_mul, mul_comm |t| (Real.pi / 2), ← neg_mul] at hc
    refine hc.congr' (ha_pos.mono fun k hk ↦ ?_)
    dsimp only [Function.comp_apply]; rw [abs_div, abs_of_pos hk]
    simp only [Complex.sub_re, Complex.one_re]; field_simp [hk.ne', abs_ne_zero.mpr ht]; ring
  have him : Tendsto (fun k : ℕ ↦
      a k * (charFun lurothRealMeasure (t / a k)).im - t * Real.log (a k))
      atTop (𝓝 (-(t * Real.log |t|))) := by
    have hc := ((tendsto_charFun_lurothRealMeasure_im_div_add_log_abs.comp hu).const_mul
      t).sub_const (t * Real.log |t|)
    rw [mul_zero, zero_sub] at hc
    refine hc.congr' (ha_pos.mono fun k hk ↦ ?_)
    dsimp only [Function.comp_apply]
    rw [abs_div, abs_of_pos hk, Real.log_div (abs_ne_zero.mpr ht) hk.ne']
    field_simp [hk.ne', ht]; ring
  have hconv := (Complex.continuous_ofReal.continuousAt.tendsto.comp hre).add
    ((Complex.continuous_ofReal.continuousAt.tendsto.comp him).mul_const Complex.I)
  rw [show ((-(Real.pi / 2) * |t| : ℝ) : ℂ) + ((-(t * Real.log |t|) : ℝ) : ℂ) * Complex.I =
      -(Real.pi / 2) * |t| - ((t * Real.log |t| : ℝ) : ℂ) * Complex.I by push_cast; ring] at hconv
  exact hconv.congr fun _ ↦ by dsimp only [Function.comp_apply]; apply Complex.ext <;> simp

/-- Pointwise convergence of characteristic functions of `(S_k - k log k) / k` to
`charFun lurothStableLimitMeasure`. -/
theorem tendsto_charFun_sampleSum_sub_mul_log_div {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : ℕ → Ω → ℕ} (hX : ProbabilityTheory.IsIIDSample X lurothMeasure μ) (t : ℝ) :
    Tendsto (fun k : ℕ ↦
        charFun (μ.map (fun ω ↦ (sampleSum X k ω - (k : ℝ) * Real.log k) / k)) t)
      atTop (𝓝 (charFun lurothStableLimitMeasure t)) := by
  rcases eq_or_ne t 0 with rfl | ht
  · have := hX.isProbabilityMeasure_left; simp [charFun_zero]
  rw [charFun_lurothStableLimitMeasure t]
  let θ : ℕ → ℝ := fun k ↦ -(t / (k : ℝ) * Real.log k)
  let e : ℕ → ℂ := fun k ↦ Complex.exp ((θ k : ℂ) * Complex.I)
  let g : ℕ → ℂ := fun k ↦ charFun lurothRealMeasure (t / k) * e k - 1
  have hrewrite : ∀ᶠ k : ℕ in atTop,
      charFun (μ.map (fun ω ↦ (sampleSum X k ω - (k : ℝ) * Real.log k) / k)) t =
        (1 + g k) ^ k := by
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [charFun_map_sampleSum_sub_mul_log_div hX k t]
    have hexp : Complex.exp (-(((t * Real.log k : ℝ) : ℂ) * Complex.I)) = e k ^ k := by
      dsimp only [e, θ]; rw [← Complex.exp_nat_mul]; congr 1
      rw [← mul_assoc, ← Complex.ofReal_natCast, ← Complex.ofReal_mul,
        show (k : ℝ) * -(t / (k : ℝ) * Real.log k) = -(t * Real.log k) by field_simp [hk0],
        Complex.ofReal_neg]; ring
    rw [hexp, ← mul_pow]; congr 2; dsimp only [g]; ring
  have hmain : Tendsto (fun k : ℕ ↦ (k : ℂ) * (charFun lurothRealMeasure (t / k) - 1) -
        ((t * Real.log k : ℝ) : ℂ) * Complex.I)
      atTop (𝓝 (-(Real.pi / 2) * |t| - ((t * Real.log |t| : ℝ) : ℂ) * Complex.I)) := by
    simpa only [Complex.ofReal_natCast] using
      tendsto_mul_charFun_lurothReal_sub_one tendsto_natCast_atTop_atTop ht
  have hθ : Tendsto θ atTop (𝓝 0) := by
    simpa only [Function.comp_apply, mul_zero] using
      (((isLittleO_log_rpow_atTop zero_lt_one).tendsto_div_nhds_zero.comp
        tendsto_natCast_atTop_atTop).const_mul (-t)).congr fun k ↦ by
          dsimp only [Function.comp_apply, θ]; rw [Real.rpow_one]; ring
  have he1 : Tendsto e atTop (𝓝 1) := by
    simpa only [Function.comp_def, Complex.ofReal_zero, zero_mul, Complex.exp_zero] using
      Complex.continuous_exp.continuousAt.tendsto.comp
        ((Complex.continuous_ofReal.continuousAt.tendsto.comp hθ).mul_const Complex.I)
  have ht2 : Tendsto (fun k : ℕ ↦ (k : ℂ) * (e k - 1) + ((t * Real.log k : ℝ) : ℂ) * Complex.I)
      atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun k ↦ ?_)
      (by simpa only [mul_zero] using tendsto_log_sq_div_nat.const_mul ((3 / 2 : ℝ) * t ^ 2)))
    rcases eq_or_ne k 0 with rfl | hk; · simp
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
    rw [show (k : ℂ) * (e k - 1) + ((t * Real.log k : ℝ) : ℂ) * Complex.I =
        (k : ℂ) * (e k - 1 - (θ k : ℂ) * Complex.I) by
      rw [mul_sub, mul_sub, mul_one, ← mul_assoc, ← Complex.ofReal_natCast, ← Complex.ofReal_mul,
        show (k : ℝ) * θ k = -(t * Real.log k) by dsimp only [θ]; field_simp [hk_pos.ne']]
      push_cast; ring, norm_mul, Complex.norm_natCast]
    refine (mul_le_mul_of_nonneg_left (norm_exp_mul_I_sub_one_sub_le (θ k)) hk_pos.le).trans_eq ?_
    dsimp only [θ]; field_simp [hk_pos.ne']
  have ht3 : Tendsto (fun k : ℕ ↦ ((t * Real.log k : ℝ) : ℂ) * Complex.I * (e k - 1))
      atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun k ↦ ?_) (by simpa only [mul_zero] using tendsto_log_sq_div_nat.const_mul (2 * t ^ 2)))
    rcases eq_or_ne k 0 with rfl | hk; · simp
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]
    refine (mul_le_mul_of_nonneg_left
      (norm_exp_mul_I_sub_one_le (θ k)) (abs_nonneg _)).trans_eq ?_
    dsimp only [θ]
    rw [abs_neg, abs_mul, abs_mul, abs_div, abs_of_pos hk_pos, ← sq_abs t, ← sq_abs (Real.log k)]
    field_simp [hk_pos.ne']
  have hkg : Tendsto (fun k : ℕ ↦ (k : ℂ) * g k) atTop
      (𝓝 (-(Real.pi / 2) * |t| - ((t * Real.log |t| : ℝ) : ℂ) * Complex.I)) := by
    simpa only [mul_one, add_zero] using
      (((hmain.mul he1).add ht2).add ht3).congr fun k ↦ by dsimp only [g]; ring
  exact (Complex.tendsto_one_add_pow_exp_of_tendsto hkg).congr' (hrewrite.mono fun k hk ↦ hk.symm)

/-- Convergence in distribution `(S_k - k log k) / k →_d lurothStableLimitMeasure` for any
i.i.d. sequence with law `lurothMeasure`. -/
theorem tendstoInDistribution_sampleSum_sub_mul_log_div {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : ℕ → Ω → ℕ}
    (hX : ProbabilityTheory.IsIIDSample X lurothMeasure μ) :
    @MeasureTheory.TendstoInDistribution ℕ ℝ ℝ (fun _ ↦ Ω) _ _ _ _ _
      (fun k ω ↦ (sampleSum X k ω - (k : ℝ) * Real.log k) / k) atTop id (fun _ ↦ μ)
      (fun _ ↦ hX.isProbabilityMeasure_left) lurothStableLimitMeasure
      instIsProbabilityMeasureLurothStableLimitMeasure := by
  have := hX.isProbabilityMeasure_left
  exact MeasureTheory.TendstoInDistribution.of_tendsto_charFun
    (fun k ↦ ((measurable_sampleSum hX.measurable k).sub_const _ |>.div_const _).aemeasurable)
    aemeasurable_id fun t ↦ by
      rw [Measure.map_id]; exact tendsto_charFun_sampleSum_sub_mul_log_div hX t

/-- Convergence in `ProbabilityMeasure ℝ` of the laws of `(S_k - k log k) / k` to
`lurothStableLimitMeasure`. -/
theorem tendsto_sampleSum_sub_mul_log_div_probabilityMeasure {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : ℕ → Ω → ℕ}
    (hX : ProbabilityTheory.IsIIDSample X lurothMeasure μ) :
    Tendsto (fun k : ℕ ↦
        @Measure.toProbabilityMeasure ℝ _
          (μ.map (fun ω ↦ (sampleSum X k ω - (k : ℝ) * Real.log k) / k))
          ((Measure.isProbabilityMeasure_map_iff
            ((measurable_sampleSum hX.measurable k).sub_const _ |>.div_const _).aemeasurable
            ).mpr hX.isProbabilityMeasure_left))
      atTop (𝓝 lurothStableLimitMeasure.toProbabilityMeasure) := by
  have := hX.isProbabilityMeasure_left
  have h := (tendstoInDistribution_sampleSum_sub_mul_log_div hX).tendsto
  simp only [Measure.map_id] at h; exact h

/-- Convergence in distribution `(S_k - k log k) / k →_d lurothStableLimitMeasure` for the
canonical Lüroth digit sequence under `lurothUnitMeasure`. -/
theorem tendstoInDistribution_lurothDigitSeq_sampleSum_sub_mul_log_div :
    MeasureTheory.TendstoInDistribution
      (fun k x ↦ (sampleSum lurothDigitSeq k x - (k : ℝ) * Real.log k) / k) atTop id
      (fun _ ↦ lurothUnitMeasure) lurothStableLimitMeasure :=
  tendstoInDistribution_sampleSum_sub_mul_log_div isIIDSample_lurothDigitSeq

end StableLimit

/-! ### 3. Erratum Disproof: Non-Convergence to Any Symmetric Cauchy Law -/

section CauchyErratum

/-- Erratum disproof (`arXiv:2110.01132v1`, Section 3a, line 172): for every location `x₀ : ℝ`
and scale `γ : ℝ≥0`, `(S_k - k log k) / k` does not converge in distribution to
`cauchyMeasure x₀ γ`. Unlike the symmetric Cauchy family `cauchyMeasure x₀ γ`, the true
1-stable limit `lurothStableLimitMeasure` is totally skewed (`β = 1`) with non-linear
characteristic phase `-i t log |t|`. -/
theorem not_tendstoInDistribution_cauchyMeasure {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : ℕ → Ω → ℕ} (hX : ProbabilityTheory.IsIIDSample X lurothMeasure μ)
    (x₀ : ℝ) (γ : ℝ≥0) {Ω' : Type*} [MeasurableSpace Ω'] {μ' : Measure Ω'}
    [IsProbabilityMeasure μ'] {Z : Ω' → ℝ}
    (hZ : μ'.map Z = ProbabilityTheory.cauchyMeasure x₀ γ) :
    ¬ @MeasureTheory.TendstoInDistribution ℕ ℝ Ω' (fun _ ↦ Ω) _ _ _ _ _
      (fun k ω ↦ (sampleSum X k ω - (k : ℝ) * Real.log k) / k) atTop Z (fun _ ↦ μ)
      (fun _ ↦ hX.isProbabilityMeasure_left) μ' inferInstance := by
  intro hdist; have := hX.isProbabilityMeasure_left
  have hcf : ∀ t : ℝ, charFun lurothStableLimitMeasure t =
      charFun (ProbabilityTheory.cauchyMeasure x₀ γ) t := fun t ↦
    tendsto_nhds_unique (tendsto_charFun_sampleSum_sub_mul_log_div hX t)
      (by simpa [hZ] using hdist.tendsto_charFun t)
  have h1 := hcf 1
  rw [charFun_lurothStableLimitMeasure, TauCeti.Probability.charFun_cauchyMeasure] at h1
  simp only [abs_one, mul_one, Real.log_one, mul_zero, Complex.ofReal_zero, zero_mul, sub_zero,
    Complex.ofReal_one, one_mul] at h1
  have hγ : (γ : ℝ) = Real.pi / 2 := by
    have hnorm := congrArg norm h1
    simp only [Complex.norm_exp, Complex.neg_re, Complex.div_ofNat_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.sub_re, Complex.mul_re, Complex.I_re, mul_zero, Complex.I_im,
      Real.exp_eq_exp] at hnorm
    linarith
  have hexp1 : Complex.exp ((x₀ : ℂ) * Complex.I) = 1 := by
    refine (mul_right_cancel₀ (Complex.exp_ne_zero (-(Real.pi / 2 : ℂ))) ?_).symm
    rw [one_mul, ← Complex.exp_add]; convert h1 using 2; rw [hγ]; push_cast; ring
  have h2' := hcf 2
  rw [charFun_lurothStableLimitMeasure, TauCeti.Probability.charFun_cauchyMeasure,
    show |(2 : ℝ)| = 2 by norm_num, hγ] at h2'
  have hunit : Complex.exp (-((2 * Real.log 2 : ℝ) : ℂ) * Complex.I) = 1 := by
    have hexp2 : Complex.exp (((2 : ℝ) : ℂ) * x₀ * Complex.I) = 1 := by
      rw [show ((2 : ℝ) : ℂ) * x₀ * Complex.I = (2 : ℕ) * ((x₀ : ℂ) * Complex.I) by
        push_cast; ring, Complex.exp_nat_mul, hexp1, one_pow]
    refine mul_right_cancel₀ (Complex.exp_ne_zero (-(Real.pi : ℂ))) ?_
    calc _ = Complex.exp (-(Real.pi / 2) * 2 - ((2 * Real.log 2 : ℝ) : ℂ) * Complex.I) := by
            rw [← Complex.exp_add]; congr 1; push_cast; ring
      _ = Complex.exp (((2 : ℝ) : ℂ) * x₀ * Complex.I - ((Real.pi / 2 : ℝ) : ℂ) * 2) := h2'
      _ = 1 * Complex.exp (-(Real.pi : ℂ)) := by
            rw [sub_eq_add_neg, Complex.exp_add, hexp2]; congr 2; push_cast; ring
  have him := congrArg Complex.im hunit
  rw [show -((2 * Real.log 2 : ℝ) : ℂ) * Complex.I = ((-(2 * Real.log 2) : ℝ) : ℂ) * Complex.I
    by push_cast; ring, Complex.exp_ofReal_mul_I_im, Real.sin_neg, Complex.one_im] at him
  have hlog2 : Real.log 2 < 1 := by
    simpa only [Real.log_exp] using Real.log_lt_log zero_lt_two
      (by linarith [Real.add_one_lt_exp one_ne_zero] : (2 : ℝ) < Real.exp 1)
  exact (Real.sin_pos_of_pos_of_lt_pi
    (mul_pos two_pos (Real.log_pos (by norm_num : (1 : ℝ) < 2)))
    (by linarith [Real.two_le_pi, hlog2])).ne' (by linarith)

/-- Erratum disproof (`arXiv:2110.01132v1`, line 172) for `lurothDigitSeq` under
`lurothUnitMeasure`. -/
theorem not_tendstoInDistribution_lurothDigitSeq_cauchyMeasure
    (x₀ : ℝ) (γ : ℝ≥0) {Ω' : Type*} [MeasurableSpace Ω'] {μ' : Measure Ω'}
    [IsProbabilityMeasure μ'] {Z : Ω' → ℝ}
    (hZ : μ'.map Z = ProbabilityTheory.cauchyMeasure x₀ γ) :
    ¬ MeasureTheory.TendstoInDistribution
      (fun k x ↦ (sampleSum lurothDigitSeq k x - (k : ℝ) * Real.log k) / k)
      atTop Z (fun _ ↦ lurothUnitMeasure) μ' :=
  not_tendstoInDistribution_cauchyMeasure isIIDSample_lurothDigitSeq x₀ γ hZ

end CauchyErratum

/-! ### 4. Weak Laws, Fréchet Limit of Sample Maxima, and Trimmed Weak Laws -/

section WeakLawsAndFrechet

private lemma tendstoInMeasure_of_tendstoInDistribution_dirac {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ} (hX : ∀ k : ℕ, Measurable (X k))
    {c : ℝ}
    (hdist : MeasureTheory.TendstoInDistribution X atTop id (fun _ ↦ μ) (Measure.dirac c)) :
    MeasureTheory.TendstoInMeasure μ X atTop (fun _ ↦ c) := by
  rw [tendstoInMeasure_iff_dist]; intro ε hε
  let F : Set ℝ := {x : ℝ | ε ≤ dist x c}
  have hF : IsClosed F := isClosed_le continuous_const (continuous_id.dist continuous_const)
  have hlim := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hdist.tendsto hF
  simp_rw [ProbabilityMeasure.coe_mk, Measure.map_id,
    Measure.map_apply (hX _) hF.measurableSet] at hlim
  have hlim0 : atTop.limsup (fun k : ℕ ↦ μ {ω | ε ≤ dist (X k ω) c}) ≤ 0 :=
    hlim.trans_eq (by rw [Measure.dirac_apply' _ hF.measurableSet]; simp [F, not_le.mpr hε])
  rw [ENNReal.tendsto_nhds_zero]
  exact fun δ hδ ↦ (eventually_lt_of_limsup_lt (hlim0.trans_lt hδ)).mono fun _ hk ↦ hk.le

private lemma tendstoInDistribution_dirac_of_tendstoInMeasure {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ} (hX : ∀ k : ℕ, Measurable (X k))
    {c : ℝ} (hm : MeasureTheory.TendstoInMeasure μ X atTop (fun _ ↦ c)) :
    MeasureTheory.TendstoInDistribution X atTop id (fun _ ↦ μ) (Measure.dirac c) := by
  have ht := hm.tendstoInDistribution fun k ↦ (hX k).aemeasurable
  refine ⟨ht.forall_aemeasurable, aemeasurable_id, ?_⟩
  convert ht.tendsto using 2; congr 1; exact Subtype.ext (by simp [Measure.map_const])

/-- Pointwise convergence of characteristic functions of `S_k / (k log k)` to `exp(i t)`. -/
theorem tendsto_charFun_sampleSum_div_mul_log {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : ℕ → Ω → ℕ} (hX : ProbabilityTheory.IsIIDSample X lurothMeasure μ) (t : ℝ) :
    Tendsto (fun k : ℕ ↦
        charFun (μ.map (fun ω ↦ sampleSum X k ω / ((k : ℝ) * Real.log k))) t)
      atTop (𝓝 (charFun (Measure.dirac (1 : ℝ)) t)) := by
  rcases eq_or_ne t 0 with rfl | ht
  · have := hX.isProbabilityMeasure_left; simp [charFun_zero]
  rw [charFun_dirac, Real.inner_apply, one_mul]
  let a : ℕ → ℝ := fun k ↦ (k : ℝ) * Real.log k
  let g : ℕ → ℂ := fun k ↦ charFun lurothRealMeasure (t / a k) - 1
  have hlog_top : Tendsto (fun k : ℕ ↦ Real.log k) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hmain := tendsto_mul_charFun_lurothReal_sub_one
    (tendsto_natCast_atTop_atTop.atTop_mul_atTop₀ hlog_top) ht
  have hpart1 : Tendsto (fun k : ℕ ↦ ((Real.log k)⁻¹ : ℂ) * ((a k : ℂ) * g k -
      ((t * Real.log (a k) : ℝ) : ℂ) * Complex.I)) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, Complex.ofReal_zero, zero_mul, Complex.ofReal_inv] using
      (Complex.continuous_ofReal.continuousAt.tendsto.comp
        (tendsto_inv_atTop_zero.comp hlog_top)).mul hmain
  have hll : Tendsto (fun k : ℕ ↦ Real.log (Real.log k) / Real.log k) atTop (𝓝 0) :=
    ((isLittleO_log_rpow_atTop zero_lt_one).tendsto_div_nhds_zero.comp hlog_top).congr'
      (eventually_atTop.mpr ⟨2, fun _ _ ↦ by dsimp only [Function.comp_apply]; rw [Real.rpow_one]⟩)
  have hpart2 : Tendsto (fun k : ℕ ↦
      ((t * (1 + Real.log (Real.log k) / Real.log k) : ℝ) : ℂ) * Complex.I)
      atTop (𝓝 ((t : ℂ) * Complex.I)) := by
    simpa only [Function.comp_apply, add_zero, mul_one] using
      (Complex.continuous_ofReal.continuousAt.tendsto.comp
        (((tendsto_const_nhds (x := (1 : ℝ))).add hll).const_mul t)).mul_const Complex.I
  have hkg : Tendsto (fun k : ℕ ↦ (k : ℂ) * g k) atTop (𝓝 ((t : ℂ) * Complex.I)) := by
    have hsum : Tendsto (fun k : ℕ ↦
        ((Real.log k)⁻¹ : ℂ) * ((a k : ℂ) * g k - ((t * Real.log (a k) : ℝ) : ℂ) * Complex.I) +
          ((t * (1 + Real.log (Real.log k) / Real.log k) : ℝ) : ℂ) * Complex.I)
        atTop (𝓝 ((t : ℂ) * Complex.I)) := by
      simpa only [zero_add] using hpart1.add hpart2
    refine hsum.congr' (eventually_atTop.mpr ⟨2, fun k hk ↦ ?_⟩)
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
    have hlog_pos : 0 < Real.log k := Real.log_pos (by exact_mod_cast (by omega : 1 < k))
    have hlc : (Real.log k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlog_pos.ne'
    dsimp only [a]; rw [Real.log_mul hk_pos.ne' hlog_pos.ne']
    simp only [Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_div, Complex.ofReal_one,
      Complex.ofReal_natCast]
    field_simp [hlc]; ring
  refine (Complex.tendsto_one_add_pow_exp_of_tendsto hkg).congr'
    (eventually_atTop.mpr ⟨2, fun k _ ↦ ?_⟩)
  have hcf := charFun_map_sampleSum_mul hX k (((k : ℝ) * Real.log k)⁻¹) t
  simp_rw [inv_mul_eq_div] at hcf
  dsimp only; rw [hcf]; dsimp only [g, a]; ring

/-- Weak law in distribution: `S_k / (k log k) →_d 1`. -/
theorem tendstoInDistribution_sampleSum_div_mul_log {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : ℕ → Ω → ℕ}
    (hX : ProbabilityTheory.IsIIDSample X lurothMeasure μ) :
    @MeasureTheory.TendstoInDistribution ℕ ℝ ℝ (fun _ ↦ Ω) _ _ _ _ _
      (fun k ω ↦ sampleSum X k ω / ((k : ℝ) * Real.log k)) atTop id (fun _ ↦ μ)
      (fun _ ↦ hX.isProbabilityMeasure_left) (Measure.dirac (1 : ℝ)) inferInstance := by
  have := hX.isProbabilityMeasure_left
  exact MeasureTheory.TendstoInDistribution.of_tendsto_charFun
    (fun k ↦ ((measurable_sampleSum hX.measurable k).div_const _).aemeasurable) aemeasurable_id
    fun t ↦ by rw [Measure.map_id]; exact tendsto_charFun_sampleSum_div_mul_log hX t

/-- Weak law in probability: `S_k / (k log k) →_P 1`. -/
theorem tendstoInMeasure_sampleSum_div_mul_log {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : ℕ → Ω → ℕ}
    (hX : ProbabilityTheory.IsIIDSample X lurothMeasure μ) :
    MeasureTheory.TendstoInMeasure μ
      (fun k ω ↦ sampleSum X k ω / ((k : ℝ) * Real.log k)) atTop (fun _ ↦ (1 : ℝ)) :=
  have := hX.isProbabilityMeasure_left
  tendstoInMeasure_of_tendstoInDistribution_dirac
    (fun k ↦ (measurable_sampleSum hX.measurable k).div_const _)
    (tendstoInDistribution_sampleSum_div_mul_log hX)

private lemma tendsto_nat_mul_inv_seq {c : ℝ} (hc : 0 < c) {m : ℕ → ℕ}
    (hm : ∀ᶠ k : ℕ in atTop, c * (k : ℝ) ≤ m k ∧ (m k : ℝ) ≤ c * (k : ℝ) + 1) :
    Tendsto (fun k : ℕ ↦ (k : ℝ) * (1 / (m k : ℝ))) atTop (𝓝 (1 / c)) := by
  have hden : Tendsto (fun k : ℕ ↦ c + (k : ℝ)⁻¹) atTop (𝓝 c) := by
    simpa only [Function.comp_apply, add_zero] using (tendsto_const_nhds (x := c)).add
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_const_nhds.div hden hc.ne')
    tendsto_const_nhds ?_ ?_ <;>
    filter_upwards [eventually_ge_atTop 1, hm] with k hk hmk <;>
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk <;>
    have hm_pos : (0 : ℝ) < m k := lt_of_lt_of_le (mul_pos hc hk_pos) hmk.1
  · rw [Pi.div_apply, mul_one_div, div_le_div_iff₀ (by positivity) hm_pos, one_mul, mul_comm]
    exact hmk.2.trans_eq (by field_simp [hk_pos.ne'])
  · rw [mul_one_div, div_le_div_iff₀ hm_pos hc, one_mul, mul_comm]; exact hmk.1

/-- Fréchet tail limit `P(M_k / k < c) → exp(-1 / c)` for every `c > 0` (`arXiv:2110.01132v1`,
line 175). -/
theorem tendsto_prob_sampleMax_div_lt {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : ℕ → Ω → ℕ} (hX : ProbabilityTheory.IsIIDSample X lurothMeasure μ) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun k : ℕ ↦ μ.real {ω | (sampleMax X k ω : ℝ) / k < c})
      atTop (𝓝 (Real.exp (-1 / c))) := by
  rw [show (-1 / c : ℝ) = -(1 / c) by ring]
  refine (ProbabilityTheory.tendsto_one_sub_pow_of_tendsto_mul_tail
    (p := fun k : ℕ ↦ 1 / (⌈c * (k : ℝ)⌉₊ : ℝ)) (N := id) tendsto_id
    (tendsto_nat_mul_inv_seq hc (eventually_atTop.mpr ⟨1, fun k _ ↦
      ⟨Nat.le_ceil _, (Nat.ceil_lt_add_one (by positivity)).le⟩⟩))).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hset : {ω | (sampleMax X k ω : ℝ) / k < c} =
      ⋂ i < k, X i ⁻¹' (Set.Ici ⌈c * (k : ℝ)⌉₊)ᶜ := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage, Set.mem_compl_iff,
      Set.mem_Ici, not_le]
    rw [div_lt_iff₀ hk_pos, ← Nat.lt_ceil, sampleMax_lt_iff X hk]
  rw [id_eq, hset, hX.measureReal_iInter_preimage_compl_eq measurableSet_Ici k,
    lurothMeasure_real_Ici (Nat.ceil_pos.mpr (mul_pos hc hk_pos))]

/-- Fréchet CDF limit `P(M_k / k ≤ c) → exp(-1 / c)` for every `c > 0`. -/
theorem tendsto_prob_sampleMax_div_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : ℕ → Ω → ℕ} (hX : ProbabilityTheory.IsIIDSample X lurothMeasure μ) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun k : ℕ ↦ μ.real {ω | (sampleMax X k ω : ℝ) / k ≤ c})
      atTop (𝓝 (Real.exp (-1 / c))) := by
  rw [show (-1 / c : ℝ) = -(1 / c) by ring]
  refine (ProbabilityTheory.tendsto_one_sub_pow_of_tendsto_mul_tail
    (p := fun k : ℕ ↦ 1 / ((⌊c * (k : ℝ)⌋₊ + 1 : ℕ) : ℝ)) (N := id) tendsto_id
    (tendsto_nat_mul_inv_seq hc (eventually_atTop.mpr ⟨1, fun k _ ↦ by
      push_cast; exact ⟨(Nat.lt_floor_add_one _).le,
        by linarith [Nat.floor_le (by positivity : 0 ≤ c * (k : ℝ))]⟩⟩))).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hset : {ω | (sampleMax X k ω : ℝ) / k ≤ c} =
      ⋂ i < k, X i ⁻¹' (Set.Ioi ⌊c * (k : ℝ)⌋₊)ᶜ := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage, Set.mem_compl_iff,
      Set.mem_Ioi, not_lt]
    rw [div_le_iff₀ hk_pos, ← Nat.le_floor_iff (by positivity), sampleMax_le_iff]
  rw [id_eq, hset, hX.measureReal_iInter_preimage_compl_eq measurableSet_Ioi k,
    show Set.Ioi ⌊c * (k : ℝ)⌋₊ = {n : ℕ | ⌊c * (k : ℝ)⌋₊ < n} from rfl,
    lurothMeasure_real_Ioi_natCast]
  push_cast; rfl

/-- Fréchet convergence in distribution `M_k / k →_d frechetScaleMeasure 1 1`. -/
theorem tendstoInDistribution_sampleMax_div {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : ℕ → Ω → ℕ}
    (hX : ProbabilityTheory.IsIIDSample X lurothMeasure μ) :
    @MeasureTheory.TendstoInDistribution ℕ ℝ ℝ (fun _ ↦ Ω) _ _ _ _ _
      (fun k ω ↦ (sampleMax X k ω : ℝ) / k) atTop id (fun _ ↦ μ)
      (fun _ ↦ hX.isProbabilityMeasure_left) (ProbabilityTheory.frechetScaleMeasure 1 1)
      (ProbabilityTheory.isProbabilityMeasure_frechetScaleMeasure zero_lt_one zero_lt_one) := by
  have := hX.isProbabilityMeasure_left
  have : IsProbabilityMeasure (ProbabilityTheory.frechetScaleMeasure 1 1) :=
    ProbabilityTheory.isProbabilityMeasure_frechetScaleMeasure zero_lt_one zero_lt_one
  refine MeasureTheory.TendstoInDistribution.of_tendsto_cdf
    (fun k ↦ (measurable_from_top.comp (measurable_sampleMax hX.measurable k) |>.div_const _
      ).aemeasurable) aemeasurable_id fun c ↦ ?_
  have hcdf_k : ∀ k : ℕ, cdf (μ.map (fun ω ↦ (sampleMax X k ω : ℝ) / k)) c =
      μ.real {ω | (sampleMax X k ω : ℝ) / k ≤ c} := fun k ↦ by
    have hm : Measurable (fun ω ↦ (sampleMax X k ω : ℝ) / (k : ℝ)) :=
      (measurable_from_top.comp (measurable_sampleMax hX.measurable k)).div_const _
    rw [ProbabilityTheory.cdf_eq_real, measureReal_def, Measure.map_apply hm measurableSet_Iic,
      ← measureReal_def]; rfl
  simp_rw [hcdf_k, Measure.map_id]
  rcases le_or_gt c 0 with hc | hc
  · rw [ProbabilityTheory.cdf_frechetScaleMeasure_of_nonpos zero_lt_one zero_lt_one hc]
    refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨1, fun k hk ↦ ?_⟩)
    have hsub : {ω | (sampleMax X k ω : ℝ) / k ≤ c} ⊆ X 0 ⁻¹' {0} := fun ω hω ↦ by
      have hω' : (sampleMax X k ω : ℝ) / k ≤ c := hω
      have h0 : (sampleMax X k ω : ℝ) ≤ 0 := by
        nlinarith [(div_le_iff₀ (Nat.cast_pos.mpr hk)).mp hω']
      have h0_eq : sampleMax X k ω = 0 := by
        exact_mod_cast le_antisymm h0 (Nat.cast_nonneg _)
      exact Nat.eq_zero_of_le_zero ((sampleMax_le_iff X k ω 0).mp h0_eq.le 0 hk)
    have hnull : μ.real (X 0 ⁻¹' {0}) = 0 := by
      rw [measureReal_def, ← Measure.map_apply (hX.measurable 0) (measurableSet_singleton 0),
        hX.map_eq 0, lurothMeasure_singleton_zero, ENNReal.toReal_zero]
    exact (le_antisymm ((measureReal_mono hsub (measure_ne_top μ _)).trans_eq hnull)
      measureReal_nonneg).symm
  · rw [ProbabilityTheory.cdf_frechetScaleMeasure_of_pos zero_lt_one zero_lt_one hc, div_one,
      show -(c ^ (-1 : ℝ)) = -1 / c by rw [Real.rpow_neg_one]; ring]
    exact tendsto_prob_sampleMax_div_le hX hc

/-- Negligibility of the sample maximum at scale `k log k`: `M_k / (k log k) →_P 0`. -/
theorem tendstoInMeasure_sampleMax_div_mul_log {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : ℕ → Ω → ℕ}
    (hX : ProbabilityTheory.IsIIDSample X lurothMeasure μ) :
    MeasureTheory.TendstoInMeasure μ
      (fun k ω ↦ (sampleMax X k ω : ℝ) / ((k : ℝ) * Real.log k)) atTop (fun _ ↦ (0 : ℝ)) := by
  have := hX.isProbabilityMeasure_left
  rw [tendstoInMeasure_iff_measureReal_dist]; intro ε hε
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
      ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop hε))
  filter_upwards [eventually_ge_atTop 2] with k hk
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hlog_pos : 0 < Real.log k := Real.log_pos (by exact_mod_cast (by omega : 1 < k))
  have hden_pos : 0 < (k : ℝ) * Real.log k := mul_pos hk_pos hlog_pos
  let N : ℕ := ⌈ε * ((k : ℝ) * Real.log k)⌉₊
  have hsub : {ω | ε ≤ dist ((sampleMax X k ω : ℝ) / ((k : ℝ) * Real.log k)) 0} ⊆
      ⋃ i ∈ Finset.range k, X i ⁻¹' Set.Ici N := by
    intro ω hω; by_contra hnot
    rw [Set.mem_ofPred_eq, Real.dist_eq, sub_zero,
      abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hden_pos.le), le_div_iff₀ hden_pos] at hω
    simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_Ici, Finset.mem_range, not_exists,
      not_le] at hnot
    linarith [Nat.lt_ceil.mp ((sampleMax_lt_iff X (by omega) ω N).mpr hnot)]
  calc μ.real {ω | ε ≤ dist ((sampleMax X k ω : ℝ) / ((k : ℝ) * Real.log k)) 0}
      ≤ μ.real (⋃ i ∈ Finset.range k, X i ⁻¹' Set.Ici N) :=
          measureReal_mono hsub (measure_ne_top μ _)
    _ ≤ ∑ i ∈ Finset.range k, μ.real (X i ⁻¹' Set.Ici N) := measureReal_biUnion_finset_le _ _
    _ = (k : ℝ) / (N : ℝ) := by
        have hci : lurothMeasure.real (Set.Ici N) = 1 / (N : ℝ) :=
          lurothMeasure_real_Ici (Nat.ceil_pos.mpr (mul_pos hε hden_pos))
        have hterm : ∀ i : ℕ, μ.real (X i ⁻¹' Set.Ici N) = 1 / (N : ℝ) := fun i ↦ by
          rw [measureReal_def, ← Measure.map_apply (hX.measurable i) measurableSet_Ici,
            hX.map_eq i, ← measureReal_def, hci]
        simp_rw [hterm]
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one_div]
    _ ≤ (k : ℝ) / (ε * ((k : ℝ) * Real.log k)) :=
        div_le_div_of_nonneg_left hk_pos.le (mul_pos hε hden_pos) (Nat.le_ceil _)
    _ = 1 / (ε * Real.log k) := by field_simp [hk_pos.ne', hlog_pos.ne', hε.ne']

/-- Negligibility in distribution: `M_k / (k log k) →_d 0`. -/
theorem tendstoInDistribution_sampleMax_div_mul_log {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : ℕ → Ω → ℕ}
    (hX : ProbabilityTheory.IsIIDSample X lurothMeasure μ) :
    @MeasureTheory.TendstoInDistribution ℕ ℝ ℝ (fun _ ↦ Ω) _ _ _ _ _
      (fun k ω ↦ (sampleMax X k ω : ℝ) / ((k : ℝ) * Real.log k)) atTop id (fun _ ↦ μ)
      (fun _ ↦ hX.isProbabilityMeasure_left) (Measure.dirac (0 : ℝ)) inferInstance :=
  have := hX.isProbabilityMeasure_left
  tendstoInDistribution_dirac_of_tendstoInMeasure
    (fun k ↦ (measurable_from_top.comp (measurable_sampleMax hX.measurable k)).div_const _)
    (tendstoInMeasure_sampleMax_div_mul_log hX)

/-- Trimmed weak law in probability (`arXiv:2110.01132v1`, line 177):
`(S_k - M_k) / (k log k) →_P 1`. -/
theorem tendstoInMeasure_trimmedSampleSum_div_mul_log {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : ℕ → Ω → ℕ}
    (hX : ProbabilityTheory.IsIIDSample X lurothMeasure μ) :
    MeasureTheory.TendstoInMeasure μ
      (fun k ω ↦ (sampleSum X k ω - (sampleMax X k ω : ℝ)) / ((k : ℝ) * Real.log k))
      atTop (fun _ ↦ (1 : ℝ)) := by
  have := hX.isProbabilityMeasure_left
  rw [tendstoInMeasure_iff_measureReal_dist]; intro ε hε
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun k ↦ ?_) (by
    simpa only [add_zero] using
      ((tendstoInMeasure_iff_measureReal_dist.mp (tendstoInMeasure_sampleSum_div_mul_log hX))
        (ε / 2) (half_pos hε)).add ((tendstoInMeasure_iff_measureReal_dist.mp
          (tendstoInMeasure_sampleMax_div_mul_log hX)) (ε / 2) (half_pos hε)))
  have hsub : {ω | ε ≤ dist ((sampleSum X k ω - (sampleMax X k ω : ℝ)) /
        ((k : ℝ) * Real.log k)) 1} ⊆
      {ω | ε / 2 ≤ dist (sampleSum X k ω / ((k : ℝ) * Real.log k)) 1} ∪
        {ω | ε / 2 ≤ dist ((sampleMax X k ω : ℝ) / ((k : ℝ) * Real.log k)) 0} := by
    intro ω hω; by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le, Real.dist_eq, sub_zero] at hnot
    rw [Set.mem_ofPred_eq, Real.dist_eq, sub_div, sub_right_comm] at hω
    linarith [hω.trans (abs_sub (sampleSum X k ω / ((k : ℝ) * Real.log k) - 1)
      ((sampleMax X k ω : ℝ) / ((k : ℝ) * Real.log k)))]
  exact (measureReal_mono hsub (measure_ne_top μ _)).trans (measureReal_union_le _ _)

/-- Trimmed weak law in distribution (`arXiv:2110.01132v1`, line 177):
`(S_k - M_k) / (k log k) →_d 1`. -/
theorem tendstoInDistribution_trimmedSampleSum_div_mul_log {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : ℕ → Ω → ℕ}
    (hX : ProbabilityTheory.IsIIDSample X lurothMeasure μ) :
    @MeasureTheory.TendstoInDistribution ℕ ℝ ℝ (fun _ ↦ Ω) _ _ _ _ _
      (fun k ω ↦ (sampleSum X k ω - (sampleMax X k ω : ℝ)) / ((k : ℝ) * Real.log k))
      atTop id (fun _ ↦ μ) (fun _ ↦ hX.isProbabilityMeasure_left)
      (Measure.dirac (1 : ℝ)) inferInstance :=
  have := hX.isProbabilityMeasure_left
  tendstoInDistribution_dirac_of_tendstoInMeasure
    (fun k ↦ ((measurable_sampleSum hX.measurable k).sub
      (measurable_from_top.comp (measurable_sampleMax hX.measurable k))).div_const _)
    (tendstoInMeasure_trimmedSampleSum_div_mul_log hX)

/-- Weak law in distribution for `lurothDigitSeq` under `lurothUnitMeasure`. -/
theorem tendstoInDistribution_lurothDigitSeq_sampleSum_div_mul_log :
    MeasureTheory.TendstoInDistribution
      (fun k x ↦ sampleSum lurothDigitSeq k x / ((k : ℝ) * Real.log k)) atTop id
      (fun _ ↦ lurothUnitMeasure) (Measure.dirac (1 : ℝ)) :=
  tendstoInDistribution_sampleSum_div_mul_log isIIDSample_lurothDigitSeq

/-- Weak law in probability for `lurothDigitSeq` under `lurothUnitMeasure`. -/
theorem tendstoInMeasure_lurothDigitSeq_sampleSum_div_mul_log :
    MeasureTheory.TendstoInMeasure lurothUnitMeasure
      (fun k x ↦ sampleSum lurothDigitSeq k x / ((k : ℝ) * Real.log k)) atTop (fun _ ↦ (1 : ℝ)) :=
  tendstoInMeasure_sampleSum_div_mul_log isIIDSample_lurothDigitSeq

/-- Fréchet tail limit `P(M_k / k < c) → exp(-1 / c)` for `lurothDigitSeq`. -/
theorem tendsto_prob_lurothDigitSeq_sampleMax_div_lt {c : ℝ} (hc : 0 < c) :
    Tendsto (fun k : ℕ ↦ lurothUnitMeasure.real {x | (sampleMax lurothDigitSeq k x : ℝ) / k < c})
      atTop (𝓝 (Real.exp (-1 / c))) :=
  tendsto_prob_sampleMax_div_lt isIIDSample_lurothDigitSeq hc

/-- Fréchet convergence in distribution `M_k / k →_d frechetScaleMeasure 1 1` for
`lurothDigitSeq`. -/
theorem tendstoInDistribution_lurothDigitSeq_sampleMax_div :
    @MeasureTheory.TendstoInDistribution ℕ ℝ ℝ (fun _ ↦ ℝ) _ _ _ _ _
      (fun k x ↦ (sampleMax lurothDigitSeq k x : ℝ) / k) atTop id (fun _ ↦ lurothUnitMeasure)
      (fun _ ↦ instIsProbabilityMeasureLurothUnitMeasure)
      (ProbabilityTheory.frechetScaleMeasure 1 1)
      (ProbabilityTheory.isProbabilityMeasure_frechetScaleMeasure zero_lt_one zero_lt_one) :=
  tendstoInDistribution_sampleMax_div isIIDSample_lurothDigitSeq

/-- Negligibility in probability `M_k / (k log k) →_P 0` for `lurothDigitSeq`. -/
theorem tendstoInMeasure_lurothDigitSeq_sampleMax_div_mul_log :
    MeasureTheory.TendstoInMeasure lurothUnitMeasure
      (fun k x ↦ (sampleMax lurothDigitSeq k x : ℝ) / ((k : ℝ) * Real.log k))
      atTop (fun _ ↦ (0 : ℝ)) :=
  tendstoInMeasure_sampleMax_div_mul_log isIIDSample_lurothDigitSeq

/-- Negligibility in distribution `M_k / (k log k) →_d 0` for `lurothDigitSeq`. -/
theorem tendstoInDistribution_lurothDigitSeq_sampleMax_div_mul_log :
    MeasureTheory.TendstoInDistribution
      (fun k x ↦ (sampleMax lurothDigitSeq k x : ℝ) / ((k : ℝ) * Real.log k)) atTop id
      (fun _ ↦ lurothUnitMeasure) (Measure.dirac (0 : ℝ)) :=
  tendstoInDistribution_sampleMax_div_mul_log isIIDSample_lurothDigitSeq

/-- Trimmed weak law in probability `(S_k - M_k) / (k log k) →_P 1` for `lurothDigitSeq`. -/
theorem tendstoInMeasure_lurothDigitSeq_trimmedSampleSum_div_mul_log :
    MeasureTheory.TendstoInMeasure lurothUnitMeasure
      (fun k x ↦ (sampleSum lurothDigitSeq k x - (sampleMax lurothDigitSeq k x : ℝ)) /
        ((k : ℝ) * Real.log k)) atTop (fun _ ↦ (1 : ℝ)) :=
  tendstoInMeasure_trimmedSampleSum_div_mul_log isIIDSample_lurothDigitSeq

/-- Trimmed weak law in distribution `(S_k - M_k) / (k log k) →_d 1` for `lurothDigitSeq`. -/
theorem tendstoInDistribution_lurothDigitSeq_trimmedSampleSum_div_mul_log :
    MeasureTheory.TendstoInDistribution
      (fun k x ↦ (sampleSum lurothDigitSeq k x - (sampleMax lurothDigitSeq k x : ℝ)) /
        ((k : ℝ) * Real.log k)) atTop id (fun _ ↦ lurothUnitMeasure) (Measure.dirac (1 : ℝ)) :=
  tendstoInDistribution_trimmedSampleSum_div_mul_log isIIDSample_lurothDigitSeq

end WeakLawsAndFrechet

end Papers.arxiv_2110_01132
