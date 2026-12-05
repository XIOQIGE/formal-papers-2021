module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Boscaggin, Walter Dambrosio, Duccio
   Papini, "Unbounded solutions to a system of coupled asymmetric oscillators at resonance",
   arXiv:2103.06699 (v1), https://arxiv.org/abs/2103.06699, DOI:
   https://doi.org/10.1007/s10884-022-10200-y. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Papers.arxiv_2103_06699.AsymmetricCosine

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Group
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Fourier Expansion of the Asymmetric Cosine and Resonance Cosine Orthogonality

Formalizes under standard Lean axioms the closed-form Fourier cosine coefficients
(`\label{eq-coeffCi}`), the pointwise Fourier cosine expansion (`\label{eq-serieCi}`), the
resonance cosine orthogonality identities (`\label{eq-cosenoFnullo}`, `\label{eq-radicedia}`), and
the symmetric linear Fourier-mode characterization (`\label{eq-pr102}`, `\label{rem-lineare}`)
from Sections 2.1 and 4 of A. Boscaggin, W. Dambrosio, and D. Papini, *Unbounded solutions to a
system of coupled asymmetric oscillators at resonance* (`arXiv:2103.06699v1`).

## Main declarations

- **Closed-form Fourier coefficients (`\label{eq-coeffCi}`)**:
  `asymmetricCosineFourierCoeff_zero`, `asymmetricCosineFourierCoeff_zero_eq_div`,
  `asymmetricCosineFourierCoeff_eq_integral_half_period`, `asymmetricCosineFourierCoeff_ne`,
  `asymmetricCosineFourierCoeff_eq_a`, `asymmetricCosineFourierCoeff_eq_b_sqrt`,
  `asymmetricCosineFourierCoeff_eq_b`, `isResonantPair_counterexample_coeffCi`,
  `asymmetricCosineFourierCoeff_symm_one`, `asymmetricCosineFourierCoeff_symm_ne`.
- **Fourier cosine series expansion (`\label{eq-serieCi}`)**:
  `summable_abs_asymmetricCosineFourierCoeff`, `hasSum_asymmetricCosine_fourier`.
- **Resonance cosine orthogonality and symmetric linear reduction**:
  `scalarResonanceFun_cos`, `asymmetricCosineFourierCoeff_eq_zero_of_sqrt_eq`,
  `scalarResonanceFun_cos_eq_zero_of_sqrt_eq`, `asymmetricGamma_sq_half_eq_inv_sqrt_two_mul`,
  `scalarResonanceFun_symm_eq_re_fourierMode`, `exists_phase_scalarResonanceFun_symm`,
  `scalarResonanceFun_symm_eq_zero_iff_fourierMode_eq_zero`,
  `exists_simple_zero_scalarResonanceFun_symm_iff`.

## Formalization notes

In Equation (2.4) (`\label{eq-coeffCi}`), the literal "otherwise" branch `c_{h,i} = 1 / (2h)` is
false when `a_i ≠ b_i` and `b_i = h^2 n^2` (`h ≥ 2`): the true value is
`(-1)^{h+1} √(a_i / b_i) / (2h) = (-1)^{h+1} / (2h (2h - 1))`, proved in
`asymmetricCosineFourierCoeff_eq_b_sqrt` and `asymmetricCosineFourierCoeff_eq_b` and witnessed by
`isResonantPair_counterexample_coeffCi`. In Equation (4.9) (`\label{eq-radicedia}`), vanishing
of `c_{s,i}` requires `k ≥ 1` and `s > k + 1` so that `a_i ≠ s^2 n^2` and `b_i ≠ s^2 n^2`.
-/

public section

namespace Papers.arxiv_2103_06699

/-! ### 1. Closed-form Fourier cosine coefficients (`\label{eq-coeffCi}`) -/

private theorem hasDerivAt_sin_div {ω : ℝ} (hω : ω ≠ 0) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.sin (ω * s) / ω) (Real.cos (ω * t)) t := by
  have harg : HasDerivAt (fun s : ℝ ↦ ω * s) ω t := by
    simpa using (hasDerivAt_id t).const_mul ω
  refine (harg.sin.div_const ω).congr_deriv ?_
  field_simp [hω]

private theorem hasDerivAt_neg_cos_div {ω : ℝ} (hω : ω ≠ 0) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ -Real.cos (ω * s) / ω) (Real.sin (ω * t)) t := by
  have harg : HasDerivAt (fun s : ℝ ↦ ω * s) ω t := by
    simpa using (hasDerivAt_id t).const_mul ω
  refine (harg.cos.neg.div_const ω).congr_deriv ?_
  field_simp [hω]

private theorem cos_mul_nat_periodic {n : ℕ} (hn : 0 < n) (h : ℕ) :
    Function.Periodic (fun t : ℝ ↦ Real.cos ((h : ℝ) * (n : ℝ) * t)) (asymmetricPeriod n) :=
  fun t ↦ by
    dsimp only
    rw [mul_add, mul_assoc (h : ℝ) (n : ℝ) (asymmetricPeriod n),
      asymmetricPeriod_nsmul_eq hn]
    exact Real.cos_add_nat_mul_two_pi ((h : ℝ) * (n : ℝ) * t) h

private theorem intervalIntegral_two_pi_eq_zero_of_odd {g : ℝ → ℝ}
    (hper : Function.Periodic g (2 * Real.pi)) (hodd : ∀ t : ℝ, g (-t) = -g t) :
    ∫ t in (0 : ℝ)..(2 * Real.pi), g t = 0 := by
  have hshift := hper.intervalIntegral_add_eq 0 (-Real.pi)
  rw [zero_add, show -Real.pi + 2 * Real.pi = Real.pi by ring] at hshift
  have hneg : ∫ t in (-Real.pi)..Real.pi, g t = -(∫ t in (-Real.pi)..Real.pi, g t) := by
    calc
      ∫ t in (-Real.pi)..Real.pi, g t
          = ∫ t in (-Real.pi)..Real.pi, -g (-t) :=
        intervalIntegral.integral_congr fun t _ ↦ by rw [hodd t, neg_neg]
      _ = -(∫ t in (-Real.pi)..Real.pi, g (-t)) := intervalIntegral.integral_neg
      _ = -(∫ t in (-Real.pi)..Real.pi, g t) := by
        rw [intervalIntegral.integral_comp_neg, neg_neg]
  linarith

private theorem period_div_two_mul_nat {n : ℕ} (hn : 0 < n) (h : ℕ) :
    (h : ℝ) * (n : ℝ) * (asymmetricPeriod n / 2) = (h : ℝ) * Real.pi := by
  rw [asymmetricPeriod_def]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  field_simp

theorem asymmetricCosineFourierCoeff_zero {n : ℕ} {a b : ℝ} (h : IsResonantPair n a b) :
    asymmetricCosineFourierCoeff n a b 0 = (n : ℝ) / Real.pi * asymmetricAlpha a b := by
  rw [asymmetricCosineFourierCoeff_def, ite_eq_left_iff.mpr fun hn ↦ (hn rfl).elim,
    integral_asymmetricCosine_two_pi h]
  have hpi : (2 : ℝ) * Real.pi ≠ 0 := by positivity
  field_simp

theorem asymmetricCosineFourierCoeff_zero_eq_div {n : ℕ} {a b : ℝ} (h : IsResonantPair n a b) :
    asymmetricCosineFourierCoeff n a b 0 =
      (2 / asymmetricPeriod n) * ((b - a) / (b * Real.sqrt a)) := by
  rw [asymmetricCosineFourierCoeff_zero h, h.asymmetricAlpha_eq_div, asymmetricPeriod_def]
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h.n_pos.ne'
  field_simp [hn, Real.pi_pos.ne']

theorem asymmetricCosineFourierCoeff_eq_integral_half_period {n h : ℕ} {a b : ℝ}
    (hp : IsResonantPair n a b) (hh : 0 < h) :
    asymmetricCosineFourierCoeff n a b h =
      (4 / asymmetricPeriod n) *
        ∫ t in (0 : ℝ)..(asymmetricPeriod n / 2),
          asymmetricCosine n a b t * Real.cos ((h : ℝ) * (n : ℝ) * t) := by
  set τ := asymmetricPeriod n
  let f : ℝ → ℝ := fun t ↦ asymmetricCosine n a b t * Real.cos ((h : ℝ) * (n : ℝ) * t)
  have hf_per : Function.Periodic f τ :=
    (asymmetricCosine_periodic n a b).mul (cos_mul_nat_periodic hp.n_pos h)
  have hf_cont : Continuous f := (continuous_asymmetricCosine hp).mul
    (Real.continuous_cos.comp (continuous_const.mul continuous_id))
  have hf_even : ∀ t : ℝ, f (-t) = f t := fun t ↦ by
    simp only [f, asymmetricCosine_even hp.n_pos, mul_neg, Real.cos_neg]
  have h2pi : ∫ t in (0 : ℝ)..(2 * Real.pi), f t = (n : ℝ) * ∫ t in (0 : ℝ)..τ, f t := by
    have hz := hf_per.intervalIntegral_add_zsmul_eq (n : ℤ) 0
      fun t₁ t₂ ↦ hf_cont.intervalIntegrable t₁ t₂
    simp only [zero_add, zsmul_eq_mul, Int.cast_natCast] at hz
    rwa [asymmetricPeriod_nsmul_eq hp.n_pos] at hz
  have hsymm : ∫ t in (0 : ℝ)..τ, f t = ∫ t in (-(τ / 2))..(τ / 2), f t := by
    have hs := hf_per.intervalIntegral_add_eq (-(τ / 2)) 0
    rw [zero_add, show -(τ / 2) + τ = τ / 2 by ring] at hs
    exact hs.symm
  have hleft : ∫ t in (-(τ / 2))..(0 : ℝ), f t = ∫ t in (0 : ℝ)..(τ / 2), f t := by
    calc
      ∫ t in (-(τ / 2))..(0 : ℝ), f t
          = ∫ t in (-(τ / 2))..(0 : ℝ), f (-t) :=
        intervalIntegral.integral_congr fun t _ ↦ (hf_even t).symm
      _ = ∫ t in (0 : ℝ)..(τ / 2), f t := by
        rw [intervalIntegral.integral_comp_neg, neg_zero, neg_neg]
  have hhalf : ∫ t in (-(τ / 2))..(τ / 2), f t = 2 * ∫ t in (0 : ℝ)..(τ / 2), f t := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hf_cont.intervalIntegrable (-(τ / 2)) 0) (hf_cont.intervalIntegrable 0 (τ / 2)), hleft]
    ring
  rw [asymmetricCosineFourierCoeff_def, ite_eq_right_iff.mpr fun h0 ↦ (hh.ne' h0).elim]
  change (1 / Real.pi) * ∫ t in (0 : ℝ)..(2 * Real.pi), f t =
    (4 / τ) * ∫ t in (0 : ℝ)..(τ / 2), f t
  rw [h2pi, hsymm, hhalf]
  dsimp [τ]; rw [asymmetricPeriod_def]
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.n_pos.ne'
  field_simp [hn, Real.pi_pos.ne']
  ring

private theorem half_period_ibp_relation {n h : ℕ} {a b : ℝ}
    (hp : IsResonantPair n a b) (hh : 0 < h) :
    (b - ((h : ℝ) * (n : ℝ)) ^ 2) *
        (∫ t in (0 : ℝ)..(asymmetricPeriod n / 2),
          asymmetricCosine n a b t * Real.cos ((h : ℝ) * (n : ℝ) * t)) =
      (b - a) * ∫ t in (0 : ℝ)..(Real.pi / (2 * Real.sqrt a)),
        Real.cos (Real.sqrt a * t) * Real.cos ((h : ℝ) * (n : ℝ) * t) := by
  set τ := asymmetricPeriod n
  set t₀ := Real.pi / (2 * Real.sqrt a)
  set ω : ℝ := (h : ℝ) * (n : ℝ)
  have hω_pos : 0 < ω := mul_pos (Nat.cast_pos.mpr hh) (Nat.cast_pos.mpr hp.n_pos)
  have hω : ω ≠ 0 := hω_pos.ne'
  have ht₀_pos : 0 < t₀ := div_pos Real.pi_pos (mul_pos two_pos hp.sqrt_a_pos)
  have ht₀_lt : t₀ < τ / 2 := hp.half_pos_lt_half_period
  have hsin_end : Real.sin (ω * (τ / 2)) = 0 := by
    change Real.sin ((h : ℝ) * (n : ℝ) * (τ / 2)) = 0
    rw [period_div_two_mul_nat hp.n_pos h]
    exact Real.sin_nat_mul_pi h
  have hibp₁ :
      ∫ t in (0 : ℝ)..(τ / 2), asymmetricCosine n a b t * Real.cos (ω * t) =
        -(1 / ω) * ∫ t in (0 : ℝ)..(τ / 2), asymmetricSine n a b t * Real.sin (ω * t) := by
    have h :
        ∫ t in (0 : ℝ)..(τ / 2), asymmetricCosine n a b t * Real.cos (ω * t) =
          asymmetricCosine n a b (τ / 2) * (Real.sin (ω * (τ / 2)) / ω) -
            asymmetricCosine n a b 0 * (Real.sin (ω * 0) / ω) -
            ∫ t in (0 : ℝ)..(τ / 2), asymmetricSine n a b t * (Real.sin (ω * t) / ω) :=
      intervalIntegral.integral_mul_deriv_eq_deriv_mul
        (fun t _ ↦ hasDerivAt_asymmetricCosine hp t) (fun t _ ↦ hasDerivAt_sin_div hω t)
        ((continuous_asymmetricSine hp).intervalIntegrable _ _)
        ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)
    rw [hsin_end, zero_div, mul_zero, mul_zero, Real.sin_zero, zero_div, mul_zero, sub_self,
      zero_sub] at h
    rw [h, show (∫ t in (0 : ℝ)..(τ / 2),
        asymmetricSine n a b t * (Real.sin (ω * t) / ω)) =
      (1 / ω) * ∫ t in (0 : ℝ)..(τ / 2), asymmetricSine n a b t * Real.sin (ω * t) by
      rw [← intervalIntegral.integral_const_mul]; congr 1; ext t; ring]
    ring
  have hibp₂ :
      ∫ t in (0 : ℝ)..(τ / 2), asymmetricSine n a b t * Real.sin (ω * t) =
        (1 / ω) * ∫ t in (0 : ℝ)..(τ / 2),
          (-a * max (asymmetricCosine n a b t) 0 + b * max (-asymmetricCosine n a b t) 0) *
            Real.cos (ω * t) := by
    have hc_cont := continuous_asymmetricCosine hp
    have hd_cont : Continuous (fun t ↦
        -a * max (asymmetricCosine n a b t) 0 + b * max (-asymmetricCosine n a b t) 0) :=
      (continuous_const.mul (hc_cont.max continuous_const)).add
        (continuous_const.mul (hc_cont.neg.max continuous_const))
    have h :
        ∫ t in (0 : ℝ)..(τ / 2), asymmetricSine n a b t * Real.sin (ω * t) =
          asymmetricSine n a b (τ / 2) * (-Real.cos (ω * (τ / 2)) / ω) -
            asymmetricSine n a b 0 * (-Real.cos (ω * 0) / ω) -
            ∫ t in (0 : ℝ)..(τ / 2),
              (-a * max (asymmetricCosine n a b t) 0 + b * max (-asymmetricCosine n a b t) 0) *
                (-Real.cos (ω * t) / ω) :=
      intervalIntegral.integral_mul_deriv_eq_deriv_mul
        (fun t _ ↦ hasDerivAt_asymmetricSine hp t) (fun t _ ↦ hasDerivAt_neg_cos_div hω t)
        (hd_cont.intervalIntegrable _ _)
        ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)
    rw [asymmetricSine_half_period hp, asymmetricSine_zero hp, zero_mul, zero_mul, sub_self,
      zero_sub] at h
    rw [h, show (∫ t in (0 : ℝ)..(τ / 2),
        (-a * max (asymmetricCosine n a b t) 0 + b * max (-asymmetricCosine n a b t) 0) *
          (-Real.cos (ω * t) / ω)) =
      -(1 / ω) * ∫ t in (0 : ℝ)..(τ / 2),
        (-a * max (asymmetricCosine n a b t) 0 + b * max (-asymmetricCosine n a b t) 0) *
          Real.cos (ω * t) by
      rw [← intervalIntegral.integral_const_mul]; congr 1; ext t; ring]
    ring
  let g : ℝ → ℝ := fun t ↦
    (a * max (asymmetricCosine n a b t) 0 - b * max (-asymmetricCosine n a b t) 0) *
      Real.cos (ω * t)
  have hg_cont : Continuous g := by
    have hc := continuous_asymmetricCosine hp
    exact ((continuous_const.mul (hc.max continuous_const)).sub
      (continuous_const.mul (hc.neg.max continuous_const))).mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id))
  have hf_cont : Continuous (fun t ↦ asymmetricCosine n a b t * Real.cos (ω * t)) :=
    (continuous_asymmetricCosine hp).mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id))
  have hω_sq :
      ω ^ 2 * ∫ t in (0 : ℝ)..(τ / 2), asymmetricCosine n a b t * Real.cos (ω * t) =
        (∫ t in (0 : ℝ)..t₀, g t) + ∫ t in t₀..(τ / 2), g t := by
    have hsplit_g := (intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable (μ := MeasureTheory.volume) 0 t₀)
      (hg_cont.intervalIntegrable (μ := MeasureTheory.volume) t₀ (τ / 2))).symm
    rw [← hsplit_g, hibp₁, hibp₂]
    have hneg : ∫ t in (0 : ℝ)..(τ / 2), g t =
        -(∫ t in (0 : ℝ)..(τ / 2),
          (-a * max (asymmetricCosine n a b t) 0 + b * max (-asymmetricCosine n a b t) 0) *
            Real.cos (ω * t)) := by
      rw [← intervalIntegral.integral_neg]
      congr 1; ext t; dsimp [g]; ring
    rw [hneg]
    field_simp [hω]
  have hsplit_f := (intervalIntegral.integral_add_adjacent_intervals
    (hf_cont.intervalIntegrable (μ := MeasureTheory.volume) 0 t₀)
    (hf_cont.intervalIntegrable (μ := MeasureTheory.volume) t₀ (τ / 2))).symm
  have hI1_eq :
      ∫ t in (0 : ℝ)..t₀, asymmetricCosine n a b t * Real.cos (ω * t) =
        ∫ t in (0 : ℝ)..t₀, Real.cos (Real.sqrt a * t) * Real.cos (ω * t) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le ht₀_pos.le, Set.mem_Icc] at ht
    rw [asymmetricCosine_eq_cos hp (abs_le.mpr ⟨by linarith [ht.1], ht.2⟩)]
  have hg1 :
      ∫ t in (0 : ℝ)..t₀, g t =
        a * ∫ t in (0 : ℝ)..t₀, Real.cos (Real.sqrt a * t) * Real.cos (ω * t) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le ht₀_pos.le, Set.mem_Icc] at ht
    have hnn : 0 ≤ asymmetricCosine n a b t := by
      rw [asymmetricCosine_eq_cos hp (abs_le.mpr ⟨by linarith [ht.1], ht.2⟩)]
      refine Real.cos_nonneg_of_mem_Icc ⟨?_, ?_⟩
      · have := mul_nonneg hp.sqrt_a_pos.le ht.1; linarith [Real.pi_pos]
      · calc
          Real.sqrt a * t ≤ Real.sqrt a * t₀ := mul_le_mul_of_nonneg_left ht.2 hp.sqrt_a_pos.le
          _ = Real.pi / 2 := by dsimp [t₀]; field_simp [hp.sqrt_a_pos.ne']
    dsimp [g]
    rw [max_eq_left hnn, max_eq_right (neg_nonpos.mpr hnn),
      asymmetricCosine_eq_cos hp (abs_le.mpr ⟨by linarith [ht.1], ht.2⟩)]
    ring
  have hg2 :
      ∫ t in t₀..(τ / 2), g t =
        b * ∫ t in t₀..(τ / 2), asymmetricCosine n a b t * Real.cos (ω * t) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le ht₀_lt.le, Set.mem_Icc] at ht
    have ht_nn : 0 ≤ t := ht₀_pos.le.trans ht.1
    have hnp : asymmetricCosine n a b t ≤ 0 := by
      rw [asymmetricCosine_eq_neg_sin hp (by rw [abs_of_nonneg ht_nn]; exact ht.1)
        (by rw [abs_of_nonneg ht_nn]; exact ht.2), abs_of_nonneg ht_nn]
      refine mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Real.sqrt_nonneg _))
        (Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg hp.sqrt_b_pos.le (sub_nonneg.mpr ht.1))
          ?_)
      have harg : Real.sqrt b * (t - t₀) ≤ Real.pi / 2 := by
        calc
          Real.sqrt b * (t - t₀) ≤ Real.sqrt b * (τ / 2 - t₀) :=
            mul_le_mul_of_nonneg_left (by linarith [ht.2]) hp.sqrt_b_pos.le
          _ = Real.sqrt b * (Real.pi / (2 * Real.sqrt b)) := by
            congr 1; dsimp [τ, t₀]; linarith [hp.half_period_split]
          _ = Real.pi / 2 := by field_simp [hp.sqrt_b_pos.ne']
      linarith [Real.pi_pos]
    dsimp [g]
    rw [max_eq_right hnp, max_eq_left (neg_nonneg.mpr hnp)]
    ring
  rw [hg1, hg2] at hω_sq
  rw [hI1_eq] at hsplit_f
  set I := ∫ t in (0 : ℝ)..(τ / 2), asymmetricCosine n a b t * Real.cos (ω * t)
  set I₁ := ∫ t in (0 : ℝ)..t₀, Real.cos (Real.sqrt a * t) * Real.cos (ω * t)
  set I₂ := ∫ t in t₀..(τ / 2), asymmetricCosine n a b t * Real.cos (ω * t)
  have hI2 : I₂ = I - I₁ := by linarith
  rw [hI2] at hω_sq
  linarith

private theorem cos_half_period_integral_relation {a ω : ℝ} (ha : 0 < a) (hω : ω ≠ 0) :
    (a - ω ^ 2) *
        (∫ t in (0 : ℝ)..(Real.pi / (2 * Real.sqrt a)),
          Real.cos (Real.sqrt a * t) * Real.cos (ω * t)) =
      Real.sqrt a * Real.cos (ω * (Real.pi / (2 * Real.sqrt a))) := by
  set s := Real.sqrt a
  set t₀ := Real.pi / (2 * s)
  have hs : 0 < s := Real.sqrt_pos.mpr ha
  have hst₀ : s * t₀ = Real.pi / 2 := by dsimp [t₀]; field_simp [hs.ne']
  have hdu₁ : ∀ t : ℝ, HasDerivAt (fun x : ℝ ↦ Real.cos (s * x)) (-s * Real.sin (s * t)) t :=
    fun t ↦ ((by simpa using (hasDerivAt_id t).const_mul s :
      HasDerivAt (fun x : ℝ ↦ s * x) s t).cos).congr_deriv (by ring)
  have hdu₂ : ∀ t : ℝ, HasDerivAt (fun x : ℝ ↦ Real.sin (s * x)) (s * Real.cos (s * t)) t :=
    fun t ↦ ((by simpa using (hasDerivAt_id t).const_mul s :
      HasDerivAt (fun x : ℝ ↦ s * x) s t).sin).congr_deriv (by ring)
  have hibp₁ :
      ∫ t in (0 : ℝ)..t₀, Real.cos (s * t) * Real.cos (ω * t) =
        (s / ω) * ∫ t in (0 : ℝ)..t₀, Real.sin (s * t) * Real.sin (ω * t) := by
    have h :
        ∫ t in (0 : ℝ)..t₀, Real.cos (s * t) * Real.cos (ω * t) =
          Real.cos (s * t₀) * (Real.sin (ω * t₀) / ω) -
            Real.cos (s * 0) * (Real.sin (ω * 0) / ω) -
            ∫ t in (0 : ℝ)..t₀, (-s * Real.sin (s * t)) * (Real.sin (ω * t) / ω) :=
      intervalIntegral.integral_mul_deriv_eq_deriv_mul
        (fun t _ ↦ hdu₁ t) (fun t _ ↦ hasDerivAt_sin_div hω t)
        ((continuous_const.mul
          (Real.continuous_sin.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _)
        ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)
    simp only [hst₀, Real.cos_pi_div_two, zero_mul, mul_zero, Real.sin_zero, zero_div, sub_self,
      zero_sub] at h
    rw [h, show (∫ t in (0 : ℝ)..t₀, (-s * Real.sin (s * t)) * (Real.sin (ω * t) / ω)) =
      -(s / ω) * ∫ t in (0 : ℝ)..t₀, Real.sin (s * t) * Real.sin (ω * t) by
      rw [← intervalIntegral.integral_const_mul]; congr 1; ext t; ring]
    ring
  have hibp₂ :
      ∫ t in (0 : ℝ)..t₀, Real.sin (s * t) * Real.sin (ω * t) =
        -Real.cos (ω * t₀) / ω +
          (s / ω) * ∫ t in (0 : ℝ)..t₀, Real.cos (s * t) * Real.cos (ω * t) := by
    have h :
        ∫ t in (0 : ℝ)..t₀, Real.sin (s * t) * Real.sin (ω * t) =
          Real.sin (s * t₀) * (-Real.cos (ω * t₀) / ω) -
            Real.sin (s * 0) * (-Real.cos (ω * 0) / ω) -
            ∫ t in (0 : ℝ)..t₀, (s * Real.cos (s * t)) * (-Real.cos (ω * t) / ω) :=
      intervalIntegral.integral_mul_deriv_eq_deriv_mul
        (fun t _ ↦ hdu₂ t) (fun t _ ↦ hasDerivAt_neg_cos_div hω t)
        ((continuous_const.mul
          (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _)
        ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)
    simp only [hst₀, Real.sin_pi_div_two, one_mul, mul_zero, Real.sin_zero, zero_mul,
      sub_zero] at h
    rw [h, show (∫ t in (0 : ℝ)..t₀, (s * Real.cos (s * t)) * (-Real.cos (ω * t) / ω)) =
      -(s / ω) * ∫ t in (0 : ℝ)..t₀, Real.cos (s * t) * Real.cos (ω * t) by
      rw [← intervalIntegral.integral_const_mul]; congr 1; ext t; ring]
    ring
  rw [hibp₂] at hibp₁
  have hmul : ω ^ 2 * ∫ t in (0 : ℝ)..t₀, Real.cos (s * t) * Real.cos (ω * t) =
      -s * Real.cos (ω * t₀) +
        s ^ 2 * ∫ t in (0 : ℝ)..t₀, Real.cos (s * t) * Real.cos (ω * t) := by
    calc
      ω ^ 2 * ∫ t in (0 : ℝ)..t₀, Real.cos (s * t) * Real.cos (ω * t)
          = ω ^ 2 * ((s / ω) * (-Real.cos (ω * t₀) / ω +
              (s / ω) * ∫ t in (0 : ℝ)..t₀, Real.cos (s * t) * Real.cos (ω * t))) :=
        congrArg (ω ^ 2 * ·) hibp₁
      _ = -s * Real.cos (ω * t₀) +
            s ^ 2 * ∫ t in (0 : ℝ)..t₀, Real.cos (s * t) * Real.cos (ω * t) := by
        field_simp [hω]
  rw [Real.sq_sqrt ha.le] at hmul
  linarith

theorem asymmetricCosineFourierCoeff_ne {n h : ℕ} {a b : ℝ} (hp : IsResonantPair n a b)
    (hh : 0 < h) (ha : a ≠ ((h : ℝ) * (n : ℝ)) ^ 2) (hb : b ≠ ((h : ℝ) * (n : ℝ)) ^ 2) :
    asymmetricCosineFourierCoeff n a b h =
      (4 / asymmetricPeriod n) *
        ((b - a) / (b - ((h : ℝ) * (n : ℝ)) ^ 2)) *
        (Real.sqrt a / (a - ((h : ℝ) * (n : ℝ)) ^ 2)) *
        Real.cos ((h : ℝ) * (n : ℝ) * Real.pi / (2 * Real.sqrt a)) := by
  set ω : ℝ := (h : ℝ) * (n : ℝ)
  have hω : ω ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr hh.ne') (Nat.cast_ne_zero.mpr hp.n_pos.ne')
  have ha' : a - ω ^ 2 ≠ 0 := sub_ne_zero.mpr ha
  have hb' : b - ω ^ 2 ≠ 0 := sub_ne_zero.mpr hb
  have hI1 :
      ∫ t in (0 : ℝ)..(Real.pi / (2 * Real.sqrt a)),
          Real.cos (Real.sqrt a * t) * Real.cos (ω * t) =
        (Real.sqrt a / (a - ω ^ 2)) * Real.cos (ω * (Real.pi / (2 * Real.sqrt a))) := by
    have hrel := cos_half_period_integral_relation hp.a_pos hω
    field_simp [ha'] at hrel ⊢
    linarith
  have hrel := half_period_ibp_relation hp hh
  rw [hI1] at hrel
  have hI :
      ∫ t in (0 : ℝ)..(asymmetricPeriod n / 2),
          asymmetricCosine n a b t * Real.cos (ω * t) =
        ((b - a) / (b - ω ^ 2)) * (Real.sqrt a / (a - ω ^ 2)) *
          Real.cos (ω * (Real.pi / (2 * Real.sqrt a))) := by
    field_simp [hb', ha'] at hrel ⊢
    linarith
  rw [asymmetricCosineFourierCoeff_eq_integral_half_period hp hh]
  change (4 / asymmetricPeriod n) *
      ∫ t in (0 : ℝ)..(asymmetricPeriod n / 2),
        asymmetricCosine n a b t * Real.cos (ω * t) = _
  rw [hI, show ω * (Real.pi / (2 * Real.sqrt a)) = ω * Real.pi / (2 * Real.sqrt a) by ring]
  ring

private theorem integral_cos_sq_half_pi_div {ω : ℝ} (hω : 0 < ω) :
    ∫ t in (0 : ℝ)..(Real.pi / (2 * ω)), Real.cos (ω * t) * Real.cos (ω * t) =
      Real.pi / (4 * ω) := by
  have hderiv : ∀ t : ℝ,
      HasDerivAt (fun x : ℝ ↦ x / 2 + Real.sin (2 * ω * x) / (4 * ω))
        (Real.cos (ω * t) * Real.cos (ω * t)) t := fun t ↦ by
    have harg : HasDerivAt (fun x : ℝ ↦ 2 * ω * x) (2 * ω) t := by
      simpa using (hasDerivAt_id t).const_mul (2 * ω)
    refine (((hasDerivAt_id t).div_const 2).add ((harg.sin).div_const (4 * ω))).congr_deriv ?_
    have hcos2 : Real.cos (2 * ω * t) = 2 * (Real.cos (ω * t) * Real.cos (ω * t)) - 1 := by
      rw [show 2 * ω * t = 2 * (ω * t) by ring, Real.cos_two_mul, sq]
    field_simp [hω.ne']; linarith
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hderiv t)
    (((Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _)]
  have harg : 2 * ω * (Real.pi / (2 * ω)) = Real.pi := by field_simp [hω.ne']
  rw [harg, Real.sin_pi, mul_zero, Real.sin_zero]
  field_simp [hω.ne']; ring

private theorem integral_sin_sq_half_pi_div {ω : ℝ} (hω : 0 < ω) :
    ∫ t in (0 : ℝ)..(Real.pi / (2 * ω)), Real.sin (ω * t) * Real.sin (ω * t) =
      Real.pi / (4 * ω) := by
  have hderiv : ∀ t : ℝ,
      HasDerivAt (fun x : ℝ ↦ x / 2 - Real.sin (2 * ω * x) / (4 * ω))
        (Real.sin (ω * t) * Real.sin (ω * t)) t := fun t ↦ by
    have harg : HasDerivAt (fun x : ℝ ↦ 2 * ω * x) (2 * ω) t := by
      simpa using (hasDerivAt_id t).const_mul (2 * ω)
    refine (((hasDerivAt_id t).div_const 2).sub ((harg.sin).div_const (4 * ω))).congr_deriv ?_
    have hcos2 : Real.cos (2 * ω * t) = 1 - 2 * (Real.sin (ω * t) * Real.sin (ω * t)) := by
      rw [show 2 * ω * t = 2 * (ω * t) by ring, Real.cos_two_mul]
      linarith [Real.sin_sq_add_cos_sq (ω * t)]
    field_simp [hω.ne']; linarith
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hderiv t)
    (((Real.continuous_sin.comp (continuous_const.mul continuous_id)).mul
      (Real.continuous_sin.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _)]
  have harg : 2 * ω * (Real.pi / (2 * ω)) = Real.pi := by field_simp [hω.ne']
  rw [harg, Real.sin_pi, mul_zero, Real.sin_zero]
  field_simp [hω.ne']; ring

theorem asymmetricCosineFourierCoeff_eq_a {n h : ℕ} {a b : ℝ} (hp : IsResonantPair n a b)
    (hh : 0 < h) (hab : a ≠ b) (ha : a = ((h : ℝ) * (n : ℝ)) ^ 2) :
    asymmetricCosineFourierCoeff n a b h = 1 / (2 * (h : ℝ)) := by
  set ω : ℝ := (h : ℝ) * (n : ℝ)
  have hω_pos : 0 < ω := mul_pos (Nat.cast_pos.mpr hh) (Nat.cast_pos.mpr hp.n_pos)
  have hsa : Real.sqrt a = ω := by rw [ha, Real.sqrt_sq hω_pos.le]
  have hb_ne : b - ω ^ 2 ≠ 0 := by rw [← ha]; exact sub_ne_zero.mpr hab.symm
  have hrel := half_period_ibp_relation hp hh
  rw [hsa, integral_cos_sq_half_pi_div hω_pos] at hrel
  have hI :
      ∫ t in (0 : ℝ)..(asymmetricPeriod n / 2),
          asymmetricCosine n a b t * Real.cos (ω * t) = Real.pi / (4 * ω) := by
    rw [show b - a = b - ω ^ 2 by rw [ha]] at hrel
    exact mul_left_cancel₀ hb_ne hrel
  rw [asymmetricCosineFourierCoeff_eq_integral_half_period hp hh]
  change (4 / asymmetricPeriod n) *
      ∫ t in (0 : ℝ)..(asymmetricPeriod n / 2),
        asymmetricCosine n a b t * Real.cos (ω * t) = _
  rw [hI, asymmetricPeriod_def]
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.n_pos.ne'
  have hh_ne : (h : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hh.ne'
  dsimp [ω]; field_simp [hn, hh_ne, Real.pi_pos.ne']

theorem asymmetricCosineFourierCoeff_eq_b_sqrt {n h : ℕ} {a b : ℝ} (hp : IsResonantPair n a b)
    (hh : 0 < h) (hab : a ≠ b) (hb : b = ((h : ℝ) * (n : ℝ)) ^ 2) :
    asymmetricCosineFourierCoeff n a b h =
      (-1 : ℝ) ^ (h + 1) * Real.sqrt (a / b) / (2 * (h : ℝ)) := by
  set ω : ℝ := (h : ℝ) * (n : ℝ)
  set τ := asymmetricPeriod n
  set t₀ := Real.pi / (2 * Real.sqrt a)
  have hω_pos : 0 < ω := mul_pos (Nat.cast_pos.mpr hh) (Nat.cast_pos.mpr hp.n_pos)
  have hsb : Real.sqrt b = ω := by rw [hb, Real.sqrt_sq hω_pos.le]
  have hh2 : 2 ≤ h := by
    by_contra hlt
    have hh1 : h = 1 := by omega
    subst hh1
    have hb1 : b = (n : ℝ) ^ 2 := by dsimp [ω] at hb; simpa using hb
    exact hab (hp.symm.eq_of_a_eq_sq hb1).symm
  have hinv_a : 1 / Real.sqrt a = (2 * (h : ℝ) - 1) / ω := by
    have hadd := hp.inv_sqrt_add
    rw [hsb] at hadd
    have hh_ne : (h : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hh.ne'
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.n_pos.ne'
    dsimp [ω] at hadd ⊢
    linarith [show 2 / (n : ℝ) - 1 / ((h : ℝ) * (n : ℝ)) =
      (2 * (h : ℝ) - 1) / ((h : ℝ) * (n : ℝ)) by field_simp [hh_ne, hn_ne]]
  have h2h_gt : (1 : ℝ) < 2 * (h : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh2
    linarith
  have hsa : Real.sqrt a = ω / (2 * (h : ℝ) - 1) := by
    rw [show Real.sqrt a = (1 / Real.sqrt a)⁻¹ by simp, hinv_a, inv_div]
  have ha_lt : a < ω ^ 2 := by
    have hlt : Real.sqrt a < ω := by rw [hsa]; exact div_lt_self hω_pos h2h_gt
    have hsq := sq_lt_sq' (by linarith [hp.sqrt_a_pos]) hlt
    rwa [Real.sq_sqrt hp.a_pos.le] at hsq
  have hωt₀ : ω * t₀ = (h : ℝ) * Real.pi - Real.pi / 2 := by
    dsimp [t₀]; rw [hsa]
    have h2h_ne : 2 * (h : ℝ) - 1 ≠ 0 := by linarith
    field_simp [hω_pos.ne', h2h_ne]
  have hcos_t₀ : Real.cos (ω * t₀) = 0 := by
    rw [hωt₀, show (h : ℝ) * Real.pi - Real.pi / 2 = -(Real.pi / 2) + (h : ℝ) * Real.pi by ring,
      Real.cos_add_nat_mul_pi, Real.cos_neg, Real.cos_pi_div_two, mul_zero]
  have ht₀_pos : 0 < t₀ := div_pos Real.pi_pos (mul_pos two_pos hp.sqrt_a_pos)
  have ht₀_lt : t₀ < τ / 2 := hp.half_pos_lt_half_period
  have hI1 : ∫ t in (0 : ℝ)..t₀, asymmetricCosine n a b t * Real.cos (ω * t) = 0 := by
    have heq : ∫ t in (0 : ℝ)..t₀, asymmetricCosine n a b t * Real.cos (ω * t) =
        ∫ t in (0 : ℝ)..t₀, Real.cos (Real.sqrt a * t) * Real.cos (ω * t) := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [Set.uIcc_of_le ht₀_pos.le, Set.mem_Icc] at ht
      rw [asymmetricCosine_eq_cos hp (abs_le.mpr ⟨by linarith [ht.1], ht.2⟩)]
    have hrel := cos_half_period_integral_relation hp.a_pos hω_pos.ne'
    rw [hcos_t₀, mul_zero] at hrel
    rw [heq]
    exact (mul_eq_zero.mp hrel).resolve_left (sub_ne_zero.mpr ha_lt.ne)
  have hI2 :
      ∫ t in t₀..(τ / 2), asymmetricCosine n a b t * Real.cos (ω * t) =
        (-1 : ℝ) ^ (h + 1) * Real.sqrt (a / b) * (Real.pi / (4 * ω)) := by
    have heq :
        ∫ t in t₀..(τ / 2), asymmetricCosine n a b t * Real.cos (ω * t) =
          ∫ t in t₀..(τ / 2),
            (-Real.sqrt (a / b) * Real.sin (ω * (t - t₀))) * Real.cos (ω * t) := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [Set.uIcc_of_le ht₀_lt.le, Set.mem_Icc] at ht
      have ht_nn : 0 ≤ t := ht₀_pos.le.trans ht.1
      rw [asymmetricCosine_eq_neg_sin hp (by rw [abs_of_nonneg ht_nn]; exact ht.1)
        (by rw [abs_of_nonneg ht_nn]; exact ht.2), abs_of_nonneg ht_nn, hsb]
    have hτ_eq : τ / 2 = Real.pi / (2 * ω) + t₀ := by
      dsimp [τ, t₀]; rw [← hsb]; linarith [hp.half_period_split]
    have hshift := (intervalIntegral.integral_comp_add_right
      (fun t ↦ (-Real.sqrt (a / b) * Real.sin (ω * (t - t₀))) * Real.cos (ω * t)) t₀
      (a := 0) (b := Real.pi / (2 * ω))).symm
    rw [zero_add, ← hτ_eq] at hshift
    rw [heq, hshift]
    have htrig : ∀ u : ℝ,
        (-Real.sqrt (a / b) * Real.sin (ω * (u + t₀ - t₀))) * Real.cos (ω * (u + t₀)) =
          (-1 : ℝ) ^ (h + 1) * Real.sqrt (a / b) * (Real.sin (ω * u) * Real.sin (ω * u)) :=
      fun u ↦ by
        rw [add_sub_cancel_right, mul_add, hωt₀,
          show ω * u + ((h : ℝ) * Real.pi - Real.pi / 2) =
            (ω * u - Real.pi / 2) + (h : ℝ) * Real.pi by ring,
          Real.cos_add_nat_mul_pi, Real.cos_sub_pi_div_two, pow_succ]
        ring
    simp_rw [htrig]
    rw [intervalIntegral.integral_const_mul, integral_sin_sq_half_pi_div hω_pos]
  have hf_cont : Continuous (fun t ↦ asymmetricCosine n a b t * Real.cos (ω * t)) :=
    (continuous_asymmetricCosine hp).mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id))
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals
    (hf_cont.intervalIntegrable (μ := MeasureTheory.volume) 0 t₀)
    (hf_cont.intervalIntegrable (μ := MeasureTheory.volume) t₀ (τ / 2))).symm
  rw [asymmetricCosineFourierCoeff_eq_integral_half_period hp hh]
  change (4 / τ) * ∫ t in (0 : ℝ)..(τ / 2), asymmetricCosine n a b t * Real.cos (ω * t) = _
  rw [hsplit, hI1, hI2, zero_add]
  dsimp [τ, ω]; rw [asymmetricPeriod_def]
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.n_pos.ne'
  have hh_ne : (h : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hh.ne'
  field_simp [hn, hh_ne, Real.pi_pos.ne']

theorem asymmetricCosineFourierCoeff_eq_b {n h : ℕ} {a b : ℝ} (hp : IsResonantPair n a b)
    (hh : 0 < h) (hab : a ≠ b) (hb : b = ((h : ℝ) * (n : ℝ)) ^ 2) :
    asymmetricCosineFourierCoeff n a b h =
      (-1 : ℝ) ^ (h + 1) / (2 * (h : ℝ) * (2 * (h : ℝ) - 1)) := by
  have hh2 : 2 ≤ h := by
    by_contra hlt
    have hh1 : h = 1 := by omega
    subst hh1
    exact hab (hp.symm.eq_of_a_eq_sq (by simpa using hb)).symm
  have hω_pos : 0 < (h : ℝ) * (n : ℝ) :=
    mul_pos (Nat.cast_pos.mpr hh) (Nat.cast_pos.mpr hp.n_pos)
  have hsb : Real.sqrt b = (h : ℝ) * (n : ℝ) := by rw [hb, Real.sqrt_sq hω_pos.le]
  have hinv_a : 1 / Real.sqrt a = (2 * (h : ℝ) - 1) / ((h : ℝ) * (n : ℝ)) := by
    have hadd := hp.inv_sqrt_add
    rw [hsb] at hadd
    have hh_ne : (h : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hh.ne'
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.n_pos.ne'
    linarith [show 2 / (n : ℝ) - 1 / ((h : ℝ) * (n : ℝ)) =
      (2 * (h : ℝ) - 1) / ((h : ℝ) * (n : ℝ)) by field_simp [hh_ne, hn_ne]]
  have h2h : 2 * (h : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh2
    linarith
  have hratio : Real.sqrt (a / b) = 1 / (2 * (h : ℝ) - 1) := by
    rw [Real.sqrt_div hp.a_pos.le, hsb, show Real.sqrt a = (1 / Real.sqrt a)⁻¹ by simp,
      hinv_a, inv_div]
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.n_pos.ne'
    have hh_ne : (h : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hh.ne'
    field_simp [hn_ne, hh_ne, h2h]
  rw [asymmetricCosineFourierCoeff_eq_b_sqrt hp hh hab hb, hratio]
  have hh_ne : (h : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hh.ne'
  field_simp [hh_ne, h2h]

theorem isResonantPair_counterexample_coeffCi :
    IsResonantPair 1 (4 / 9) 4 ∧ (4 / 9 : ℝ) ≠ 4 ∧
      (4 : ℝ) = ((2 : ℕ) : ℝ) ^ 2 * ((1 : ℕ) : ℝ) ^ 2 ∧
      asymmetricCosineFourierCoeff 1 (4 / 9) 4 2 = -(1 / 12 : ℝ) ∧
      asymmetricCosineFourierCoeff 1 (4 / 9) 4 2 ≠ 1 / (2 * (2 : ℝ)) := by
  have hsa : Real.sqrt (4 / 9 : ℝ) = 2 / 3 := by
    rw [show (4 / 9 : ℝ) = (2 / 3) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsb : Real.sqrt (4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hp : IsResonantPair 1 (4 / 9) 4 := by
    refine isResonantPair_iff.mpr ⟨one_pos, by norm_num, by norm_num, ?_⟩
    rw [hsa, hsb]; norm_num
  have hcoeff : asymmetricCosineFourierCoeff 1 (4 / 9) 4 2 = -(1 / 12 : ℝ) := by
    rw [asymmetricCosineFourierCoeff_eq_b hp (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  exact ⟨hp, by norm_num, by norm_num, hcoeff, by rw [hcoeff]; norm_num⟩

theorem asymmetricCosineFourierCoeff_symm_one {n : ℕ} (hn : 0 < n) :
    asymmetricCosineFourierCoeff n ((n : ℝ) ^ 2) ((n : ℝ) ^ 2) 1 = 1 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hderiv : ∀ t : ℝ,
      HasDerivAt (fun x : ℝ ↦ x / 2 + Real.sin (2 * (n : ℝ) * x) / (4 * (n : ℝ)))
        (Real.cos ((n : ℝ) * t) * Real.cos ((n : ℝ) * t)) t := fun t ↦ by
    have harg : HasDerivAt (fun x : ℝ ↦ 2 * (n : ℝ) * x) (2 * (n : ℝ)) t := by
      simpa using (hasDerivAt_id t).const_mul (2 * (n : ℝ))
    refine (((hasDerivAt_id t).div_const 2).add
      ((harg.sin).div_const (4 * (n : ℝ)))).congr_deriv ?_
    have hcos2 : Real.cos (2 * (n : ℝ) * t) =
        2 * (Real.cos ((n : ℝ) * t) * Real.cos ((n : ℝ) * t)) - 1 := by
      rw [show 2 * (n : ℝ) * t = 2 * ((n : ℝ) * t) by ring, Real.cos_two_mul, sq]
    field_simp [hn_pos.ne']; linarith
  have hI :
      ∫ t in (0 : ℝ)..(2 * Real.pi),
          asymmetricCosine n ((n : ℝ) ^ 2) ((n : ℝ) ^ 2) t * Real.cos ((1 : ℕ) * (n : ℝ) * t) =
        Real.pi := by
    rw [intervalIntegral.integral_congr
      (g := fun t ↦ Real.cos ((n : ℝ) * t) * Real.cos ((n : ℝ) * t)) fun t _ ↦ by
        rw [asymmetricCosine_symm_eq_cos hn, Nat.cast_one, one_mul],
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hderiv t)
        (((Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul
          (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable
          _ _)]
    have hsin : Real.sin (2 * (n : ℝ) * (2 * Real.pi)) = 0 := by
      rw [show 2 * (n : ℝ) * (2 * Real.pi) = ((4 * n : ℕ) : ℝ) * Real.pi by push_cast; ring]
      exact Real.sin_nat_mul_pi _
    rw [hsin, zero_div, add_zero, zero_div, mul_zero, Real.sin_zero, zero_div, add_zero, sub_zero]
    ring
  rw [asymmetricCosineFourierCoeff_def, ite_eq_right_iff.mpr fun h ↦ by contradiction, hI]
  field_simp [Real.pi_pos.ne']

theorem asymmetricCosineFourierCoeff_symm_ne {n h : ℕ} (hn : 0 < n) (hh : h ≠ 1) :
    asymmetricCosineFourierCoeff n ((n : ℝ) ^ 2) ((n : ℝ) ^ 2) h = 0 := by
  have hp := isResonantPair_sq_self hn
  by_cases h0 : h = 0
  · subst h0
    rw [asymmetricCosineFourierCoeff_zero hp, asymmetricAlpha_self, mul_zero]
  · have hh_ge : 2 ≤ h := by omega
    have hcos_zero : ∀ k : ℕ, 0 < k →
        ∫ t in (0 : ℝ)..(2 * Real.pi), Real.cos ((k : ℝ) * t) = 0 := fun k hk ↦ by
      have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hasDerivAt_sin_div hk_ne t)
        ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)]
      rw [show (k : ℝ) * (2 * Real.pi) = ((2 * k : ℕ) : ℝ) * Real.pi by push_cast; ring,
        Real.sin_nat_mul_pi, mul_zero, Real.sin_zero, zero_div, sub_self]
    have hI :
        ∫ t in (0 : ℝ)..(2 * Real.pi),
            asymmetricCosine n ((n : ℝ) ^ 2) ((n : ℝ) ^ 2) t * Real.cos ((h : ℝ) * (n : ℝ) * t) =
          0 := by
      have hprod : ∀ t : ℝ,
          asymmetricCosine n ((n : ℝ) ^ 2) ((n : ℝ) ^ 2) t * Real.cos ((h : ℝ) * (n : ℝ) * t) =
            (1 / 2 : ℝ) * Real.cos ((((h - 1) * n : ℕ) : ℝ) * t) +
              (1 / 2 : ℝ) * Real.cos ((((h + 1) * n : ℕ) : ℝ) * t) := fun t ↦ by
        rw [asymmetricCosine_symm_eq_cos hn]
        have hsub : (((h - 1) * n : ℕ) : ℝ) * t = (h : ℝ) * (n : ℝ) * t - (n : ℝ) * t := by
          rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one]; ring
        have hadd : (((h + 1) * n : ℕ) : ℝ) * t = (h : ℝ) * (n : ℝ) * t + (n : ℝ) * t := by
          push_cast; ring
        rw [hsub, hadd, Real.cos_sub, Real.cos_add]
        ring
      have h1 : IntervalIntegrable (fun t ↦ (1 / 2 : ℝ) * Real.cos ((((h - 1) * n : ℕ) : ℝ) * t))
          MeasureTheory.volume 0 (2 * Real.pi) :=
        (continuous_const.mul
          (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _
      have h2 : IntervalIntegrable (fun t ↦ (1 / 2 : ℝ) * Real.cos ((((h + 1) * n : ℕ) : ℝ) * t))
          MeasureTheory.volume 0 (2 * Real.pi) :=
        (continuous_const.mul
          (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _
      rw [intervalIntegral.integral_congr fun t _ ↦ hprod t, intervalIntegral.integral_add h1 h2,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        hcos_zero ((h - 1) * n) (mul_pos (by omega) hn),
        hcos_zero ((h + 1) * n) (mul_pos (by omega) hn)]
      ring
    rw [asymmetricCosineFourierCoeff_def, ite_eq_right_iff.mpr fun hc ↦ (h0 hc).elim,
      hI, mul_zero]

/-! ### 2. Fourier cosine series expansion (`\label{eq-serieCi}`) -/

theorem summable_abs_asymmetricCosineFourierCoeff {n : ℕ} {a b : ℝ}
    (hp : IsResonantPair n a b) :
    Summable (fun h : ℕ ↦ |asymmetricCosineFourierCoeff n a b h|) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hp.n_pos
  obtain ⟨H, hH⟩ := exists_nat_gt (Real.sqrt (2 * max a b) / (n : ℝ) + 1)
  have hH_pos : 1 ≤ H := by
    have hdiv : 0 ≤ Real.sqrt (2 * max a b) / (n : ℝ) :=
      div_nonneg (Real.sqrt_nonneg _) hn_pos.le
    exact_mod_cast (show (1 : ℝ) ≤ (H : ℝ) by linarith)
  let C : ℝ := (16 / asymmetricPeriod n) * |b - a| * Real.sqrt a / (n : ℝ) ^ 4
  have hbase : Summable (fun m : ℕ ↦ C * (1 / (m : ℝ) ^ 4)) :=
    (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 4)).mul_left C
  have hshift : Summable (fun m : ℕ ↦ C * (1 / ((m + H : ℕ) : ℝ) ^ 4)) :=
    (summable_nat_add_iff H).mpr hbase
  have hbound : ∀ m : ℕ, |asymmetricCosineFourierCoeff n a b (m + H)| ≤
      C * (1 / ((m + H : ℕ) : ℝ) ^ 4) := fun m ↦ by
    set k : ℕ := m + H
    have hk_ge : H ≤ k := Nat.le_add_left H m
    have hk_pos : 0 < k := lt_of_lt_of_le hH_pos hk_ge
    have hsqrt_lt : Real.sqrt (2 * max a b) < (k : ℝ) * (n : ℝ) := by
      have hk_gt : Real.sqrt (2 * max a b) / (n : ℝ) < (k : ℝ) := by
        have : (H : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge
        linarith
      exact (div_lt_iff₀ hn_pos).mp hk_gt
    have hmax_lt : 2 * max a b < ((k : ℝ) * (n : ℝ)) ^ 2 := by
      have hsq := sq_lt_sq' (by linarith [Real.sqrt_nonneg (2 * max a b)]) hsqrt_lt
      rwa [Real.sq_sqrt (mul_nonneg zero_le_two (le_max_of_le_left hp.a_pos.le))] at hsq
    have h2a : 2 * a < ((k : ℝ) * (n : ℝ)) ^ 2 :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left (le_max_left a b) zero_le_two) hmax_lt
    have h2b : 2 * b < ((k : ℝ) * (n : ℝ)) ^ 2 :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left (le_max_right a b) zero_le_two) hmax_lt
    have ha_ne : a ≠ ((k : ℝ) * (n : ℝ)) ^ 2 := by linarith [hp.a_pos]
    have hb_ne : b ≠ ((k : ℝ) * (n : ℝ)) ^ 2 := by linarith [hp.b_pos]
    have ha_gap : ((k : ℝ) * (n : ℝ)) ^ 2 / 2 ≤ |a - ((k : ℝ) * (n : ℝ)) ^ 2| := by
      rw [abs_of_neg (by linarith [hp.a_pos])]; linarith
    have hb_gap : ((k : ℝ) * (n : ℝ)) ^ 2 / 2 ≤ |b - ((k : ℝ) * (n : ℝ)) ^ 2| := by
      rw [abs_of_neg (by linarith [hp.b_pos])]; linarith
    have hτ_pos : 0 < asymmetricPeriod n := asymmetricPeriod_pos hp.n_pos
    rw [asymmetricCosineFourierCoeff_ne hp hk_pos ha_ne hb_ne, abs_mul, abs_mul, abs_mul,
      abs_div, abs_div, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 4),
      abs_of_pos hτ_pos, abs_of_pos hp.sqrt_a_pos]
    calc
      (4 / asymmetricPeriod n) * (|b - a| / |b - ((k : ℝ) * (n : ℝ)) ^ 2|) *
          (Real.sqrt a / |a - ((k : ℝ) * (n : ℝ)) ^ 2|) *
          |Real.cos ((k : ℝ) * (n : ℝ) * Real.pi / (2 * Real.sqrt a))|
          ≤ (4 / asymmetricPeriod n) *
              (|b - a| / (((k : ℝ) * (n : ℝ)) ^ 2 / 2)) *
              (Real.sqrt a / (((k : ℝ) * (n : ℝ)) ^ 2 / 2)) * 1 := by
        gcongr
        exact Real.abs_cos_le_one _
      _ = C * (1 / ((k : ℝ) ^ 4)) := by
        dsimp [C]
        have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk_pos.ne'
        field_simp [hτ_pos.ne', hk_ne, hn_pos.ne']; ring
  exact (summable_nat_add_iff H).mp
    (Summable.of_nonneg_of_le (fun m ↦ abs_nonneg _) hbound hshift)

section AddCircleFourier

local instance instFactTwoPi : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

private noncomputable def asymmetricCosineCircle {n : ℕ} {a b : ℝ}
    (hp : IsResonantPair n a b) : C(AddCircle (2 * Real.pi), ℂ) where
  toFun := Function.Periodic.lift
    (show Function.Periodic (fun t : ℝ ↦ (asymmetricCosine n a b t : ℂ)) (2 * Real.pi) from
      fun t ↦ by dsimp only; rw [asymmetricCosine_periodic_two_pi n hp.n_pos a b t])
  continuous_toFun :=
    (Complex.continuous_ofReal.comp (continuous_asymmetricCosine hp)).quotient_liftOn' _

private theorem asymmetricCosineCircle_apply_coe {n : ℕ} {a b : ℝ}
    (hp : IsResonantPair n a b) (t : ℝ) :
    asymmetricCosineCircle hp (t : AddCircle (2 * Real.pi)) = (asymmetricCosine n a b t : ℂ) :=
  rfl

private theorem complex_exp_ofReal_mul_I (r : ℝ) :
    Complex.exp ((r : ℂ) * Complex.I) =
      (Real.cos r : ℂ) + (Real.sin r : ℂ) * Complex.I := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

private theorem fourierCoeff_asymmetricCosineCircle_eq_int {n : ℕ} {a b : ℝ}
    (hp : IsResonantPair n a b) (k : ℤ) :
    fourierCoeff (asymmetricCosineCircle hp) k =
      ((1 / (2 * Real.pi) *
        ∫ t in (0 : ℝ)..(2 * Real.pi),
          asymmetricCosine n a b t * Real.cos ((k : ℝ) * t) : ℝ) : ℂ) := by
  rw [fourierCoeff_eq_intervalIntegral _ k 0, zero_add]
  have heq :
      ∫ x in (0 : ℝ)..(2 * Real.pi),
          @fourier (2 * Real.pi) (-k) (x : AddCircle (2 * Real.pi)) •
            asymmetricCosineCircle hp (x : AddCircle (2 * Real.pi)) =
        ∫ x in (0 : ℝ)..(2 * Real.pi),
          ((asymmetricCosine n a b x * Real.cos ((k : ℝ) * x) : ℝ) : ℂ) -
            Complex.I * ((asymmetricCosine n a b x * Real.sin ((k : ℝ) * x) : ℝ) : ℂ) := by
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    rw [smul_eq_mul, asymmetricCosineCircle_apply_coe, fourier_coe_apply]
    have hexp :
        Complex.exp (2 * Real.pi * Complex.I * ((-k : ℤ) : ℂ) * (x : ℂ) /
            ((2 * Real.pi : ℝ) : ℂ)) =
          Complex.exp (((-(k : ℝ) * x : ℝ) : ℂ) * Complex.I) := by
      congr 1; push_cast; field_simp [Real.pi_pos.ne']
    rw [hexp, complex_exp_ofReal_mul_I, neg_mul, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  have hcos_cont : Continuous (fun x : ℝ ↦
      ((asymmetricCosine n a b x * Real.cos ((k : ℝ) * x) : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp ((continuous_asymmetricCosine hp).mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id)))
  have hsin_cont : Continuous (fun x : ℝ ↦
      Complex.I * ((asymmetricCosine n a b x * Real.sin ((k : ℝ) * x) : ℝ) : ℂ)) :=
    continuous_const.mul (Complex.continuous_ofReal.comp ((continuous_asymmetricCosine hp).mul
      (Real.continuous_sin.comp (continuous_const.mul continuous_id))))
  have hsin_zero :
      ∫ x in (0 : ℝ)..(2 * Real.pi), asymmetricCosine n a b x * Real.sin ((k : ℝ) * x) = 0 := by
    refine intervalIntegral_two_pi_eq_zero_of_odd ?_ ?_
    · refine (asymmetricCosine_periodic_two_pi n hp.n_pos a b).mul fun t ↦ ?_
      rcases le_or_gt 0 k with hk | hk
      · have hk' : (k : ℝ) = (k.natAbs : ℝ) := by
          rw [← Int.cast_natCast (R := ℝ), Int.natAbs_of_nonneg hk]
        rw [mul_add, hk']
        exact Real.sin_add_nat_mul_two_pi ((k.natAbs : ℝ) * t) k.natAbs
      · have hk_int : k = -((k.natAbs : ℤ)) := by omega
        have hk' : (k : ℝ) = -(k.natAbs : ℝ) := by
          conv_lhs => rw [hk_int]
          rw [Int.cast_neg, Int.cast_natCast]
        rw [mul_add, hk', neg_mul, neg_mul, ← neg_add, Real.sin_neg, Real.sin_neg]
        congr 1
        exact Real.sin_add_nat_mul_two_pi ((k.natAbs : ℝ) * t) k.natAbs
    · intro t; rw [asymmetricCosine_even hp.n_pos, mul_neg, Real.sin_neg, mul_neg]
  rw [heq, intervalIntegral.integral_sub (hcos_cont.intervalIntegrable _ _)
    (hsin_cont.intervalIntegrable _ _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal, hsin_zero,
    Complex.ofReal_zero, mul_zero, sub_zero, Complex.real_smul]
  push_cast; ring

private theorem fourierCoeff_asymmetricCosineCircle_zero {n : ℕ} {a b : ℝ}
    (hp : IsResonantPair n a b) :
    fourierCoeff (asymmetricCosineCircle hp) 0 = (asymmetricCosineFourierCoeff n a b 0 : ℂ) := by
  rw [fourierCoeff_asymmetricCosineCircle_eq_int hp 0, asymmetricCosineFourierCoeff_def,
    ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
  simp

private theorem fourierCoeff_asymmetricCosineCircle_neg {n : ℕ} {a b : ℝ}
    (hp : IsResonantPair n a b) (k : ℤ) :
    fourierCoeff (asymmetricCosineCircle hp) (-k) =
      fourierCoeff (asymmetricCosineCircle hp) k := by
  rw [fourierCoeff_asymmetricCosineCircle_eq_int hp (-k),
    fourierCoeff_asymmetricCosineCircle_eq_int hp k]
  simp [Real.cos_neg]

private theorem fourierCoeff_asymmetricCosineCircle_mul_nat {n h : ℕ} {a b : ℝ}
    (hp : IsResonantPair n a b) (hh : 0 < h) :
    fourierCoeff (asymmetricCosineCircle hp) ((h * n : ℕ) : ℤ) =
      (((1 / 2 : ℝ) * asymmetricCosineFourierCoeff n a b h : ℝ) : ℂ) := by
  rw [fourierCoeff_asymmetricCosineCircle_eq_int hp ((h * n : ℕ) : ℤ),
    asymmetricCosineFourierCoeff_def, ite_eq_right_iff.mpr fun h0 ↦ (hh.ne' h0).elim]
  push_cast; ring_nf

private theorem fourierCoeff_asymmetricCosineCircle_of_not_dvd {n : ℕ} {a b : ℝ}
    (hp : IsResonantPair n a b) {k : ℤ} (hk : ¬ n ∣ k.natAbs) :
    fourierCoeff (asymmetricCosineCircle hp) k = 0 := by
  set τ := asymmetricPeriod n
  let g : ℝ → ℂ := fun t ↦
    (asymmetricCosine n a b t : ℂ) * Complex.exp (-Complex.I * (k : ℂ) * (t : ℂ))
  have hg_per : Function.Periodic g (2 * Real.pi) := fun t ↦ by
    dsimp [g]
    rw [asymmetricCosine_periodic_two_pi n hp.n_pos a b t, Complex.ofReal_add, mul_add,
      Complex.exp_add, show -Complex.I * (k : ℂ) * (2 * Real.pi : ℝ) =
        (-k : ℤ) * (2 * Real.pi * Complex.I) by push_cast; ring,
      Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hshift := hg_per.intervalIntegral_add_eq 0 τ
  rw [zero_add] at hshift
  have hcomp : ∫ t in (0 + τ)..((2 * Real.pi) + τ), g t =
      Complex.exp (-Complex.I * (k : ℂ) * (τ : ℂ)) * ∫ t in (0 : ℝ)..(2 * Real.pi), g t := by
    rw [← intervalIntegral.integral_comp_add_right g τ, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    dsimp [g]
    rw [asymmetricCosine_periodic n a b t, Complex.ofReal_add, mul_add, Complex.exp_add]
    ring
  rw [zero_add, add_comm (2 * Real.pi) τ] at hcomp
  have hI_eq : ∫ t in (0 : ℝ)..(2 * Real.pi), g t =
      Complex.exp (-Complex.I * (k : ℂ) * (τ : ℂ)) * ∫ t in (0 : ℝ)..(2 * Real.pi), g t :=
    hshift.trans hcomp
  have hexp_ne : Complex.exp (-Complex.I * (k : ℂ) * (τ : ℂ)) ≠ 1 := by
    intro hexp
    obtain ⟨q, hq⟩ := Complex.exp_eq_one_iff.mp hexp
    have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.n_pos.ne'
    have hτ_eq : (τ : ℂ) = (2 * Real.pi : ℂ) / (n : ℂ) := by
      dsimp [τ]; rw [asymmetricPeriod_def]; push_cast; rfl
    rw [hτ_eq] at hq
    have hk_eq : -(k : ℂ) = (q * (n : ℤ) : ℂ) := by
      have hmul := congrArg (fun z : ℂ ↦ z * (n : ℂ) / (2 * Real.pi * Complex.I)) hq
      have hl : (-Complex.I * (k : ℂ) * ((2 * Real.pi : ℂ) / (n : ℂ))) * (n : ℂ) /
          (2 * Real.pi * Complex.I) = -(k : ℂ) := by
        field_simp [Real.pi_pos.ne', Complex.I_ne_zero, hn_ne]
      have hr : ((q : ℂ) * (2 * Real.pi * Complex.I)) * (n : ℂ) / (2 * Real.pi * Complex.I) =
          (q * (n : ℤ) : ℂ) := by
        push_cast; field_simp [Real.pi_pos.ne', Complex.I_ne_zero]
      rwa [hl, hr] at hmul
    have hk_int : -k = q * (n : ℤ) := by exact_mod_cast hk_eq
    exact hk (Int.natCast_dvd.mp ⟨-q, by linarith⟩)
  have hprod_zero :
      (1 - Complex.exp (-Complex.I * (k : ℂ) * (τ : ℂ))) *
        ∫ t in (0 : ℝ)..(2 * Real.pi), g t = 0 := by
    calc
      (1 - Complex.exp (-Complex.I * (k : ℂ) * (τ : ℂ))) *
          ∫ t in (0 : ℝ)..(2 * Real.pi), g t
          = (∫ t in (0 : ℝ)..(2 * Real.pi), g t) -
              Complex.exp (-Complex.I * (k : ℂ) * (τ : ℂ)) *
                ∫ t in (0 : ℝ)..(2 * Real.pi), g t := by ring
      _ = 0 := sub_eq_zero.mpr hI_eq
  have hI_zero : ∫ t in (0 : ℝ)..(2 * Real.pi), g t = 0 :=
    (mul_eq_zero.mp hprod_zero).resolve_left (sub_ne_zero.mpr hexp_ne.symm)
  rw [fourierCoeff_eq_intervalIntegral _ k 0, zero_add]
  have hfc :
      ∫ x in (0 : ℝ)..(2 * Real.pi),
          @fourier (2 * Real.pi) (-k) (x : AddCircle (2 * Real.pi)) •
            asymmetricCosineCircle hp (x : AddCircle (2 * Real.pi)) =
        ∫ x in (0 : ℝ)..(2 * Real.pi), g x := by
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    rw [smul_eq_mul, asymmetricCosineCircle_apply_coe, fourier_coe_apply]
    dsimp [g]
    rw [mul_comm (asymmetricCosine n a b x : ℂ)]
    congr 2; push_cast; field_simp [Real.pi_pos.ne']
  rw [hfc, hI_zero, smul_zero]

private theorem mem_support_fourierCoeff_asymmetricCosineCircle {n : ℕ} {a b : ℝ}
    (hp : IsResonantPair n a b) {k : ℤ}
    (hne : fourierCoeff (asymmetricCosineCircle hp) k ≠ 0) :
    k ∈ Set.range (fun h : ℕ ↦ ((h * n : ℕ) : ℤ)) ∪
      Set.range (fun h : ℕ ↦ -(((h + 1) * n : ℕ) : ℤ)) := by
  have hdvd : n ∣ k.natAbs := by
    by_contra hndvd
    exact hne (fourierCoeff_asymmetricCosineCircle_of_not_dvd hp hndvd)
  obtain ⟨h, hh⟩ := hdvd
  rw [mul_comm] at hh
  rcases le_or_gt 0 k with hk | hk
  · left
    refine ⟨h, ?_⟩
    have : ((k.natAbs : ℕ) : ℤ) = k := Int.natAbs_of_nonneg hk
    rw [← this, hh]
  · right
    have hk_ne : k.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hk.ne
    have hh_ne : h ≠ 0 := by intro h0; rw [h0, zero_mul] at hh; exact hk_ne hh
    refine ⟨h - 1, ?_⟩
    have : -((k.natAbs : ℤ)) = k := by omega
    dsimp only
    rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero hh_ne), ← hh, this]

private theorem summable_fourierCoeff_asymmetricCosineCircle {n : ℕ} {a b : ℝ}
    (hp : IsResonantPair n a b) :
    Summable (fourierCoeff (asymmetricCosineCircle hp)) := by
  let F := asymmetricCosineCircle hp
  let s₁ : Set ℤ := Set.range (fun h : ℕ ↦ ((h * n : ℕ) : ℤ))
  let s₂ : Set ℤ := Set.range (fun h : ℕ ↦ -(((h + 1) * n : ℕ) : ℤ))
  have hsum_abs := summable_abs_asymmetricCosineFourierCoeff hp
  have hinj₁ : Function.Injective (fun h : ℕ ↦ ((h * n : ℕ) : ℤ)) := fun h₁ h₂ heq ↦ by
    dsimp only at heq
    have hnat : h₁ * n = h₂ * n := by exact_mod_cast heq
    exact mul_right_cancel₀ hp.n_pos.ne' hnat
  have hinj₂ : Function.Injective (fun h : ℕ ↦ -(((h + 1) * n : ℕ) : ℤ)) := fun h₁ h₂ heq ↦ by
    dsimp only at heq
    have hnat : (h₁ + 1) * n = (h₂ + 1) * n := by exact_mod_cast neg_inj.mp heq
    have := mul_right_cancel₀ hp.n_pos.ne' hnat
    omega
  have hs₁_sum : Summable (fun h : ℕ ↦ fourierCoeff F ((h * n : ℕ) : ℤ)) := by
    refine Summable.of_norm_bounded hsum_abs fun h ↦ ?_
    by_cases h0 : h = 0
    · subst h0
      rw [zero_mul, Nat.cast_zero, fourierCoeff_asymmetricCosineCircle_zero hp,
        Complex.norm_real, Real.norm_eq_abs]
    · have hh : 0 < h := Nat.pos_of_ne_zero h0
      rw [fourierCoeff_asymmetricCosineCircle_mul_nat hp hh, Complex.norm_real,
        Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      linarith [abs_nonneg (asymmetricCosineFourierCoeff n a b h)]
  have hs₂_sum : Summable (fun h : ℕ ↦ fourierCoeff F (-(((h + 1) * n : ℕ) : ℤ))) := by
    refine Summable.of_norm_bounded ((summable_nat_add_iff 1).mpr hsum_abs) fun h ↦ ?_
    rw [fourierCoeff_asymmetricCosineCircle_neg hp,
      fourierCoeff_asymmetricCosineCircle_mul_nat hp (Nat.succ_pos h),
      Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith [abs_nonneg (asymmetricCosineFourierCoeff n a b (h + 1))]
  have hsub₁ : Summable (fourierCoeff F ∘ (↑) : s₁ → ℂ) :=
    (Equiv.ofInjective _ hinj₁).summable_iff.mp hs₁_sum
  have hsub₂ : Summable (fourierCoeff F ∘ (↑) : s₂ → ℂ) :=
    (Equiv.ofInjective _ hinj₂).summable_iff.mp hs₂_sum
  have hdisj : Disjoint s₁ s₂ := Set.disjoint_left.mpr fun k hk₁ hk₂ ↦ by
    obtain ⟨h₁, rfl⟩ := hk₁
    obtain ⟨h₂, hk₂⟩ := hk₂
    have h1 : (0 : ℤ) ≤ ((h₁ * n : ℕ) : ℤ) := Nat.cast_nonneg _
    have h2 : (0 : ℤ) < (((h₂ + 1) * n : ℕ) : ℤ) :=
      Nat.cast_pos.mpr (mul_pos (Nat.succ_pos h₂) hp.n_pos)
    linarith
  have hsub₁₂ : Summable (fourierCoeff F ∘ (↑) : ↑(s₁ ∪ s₂) → ℂ) :=
    (hsub₁.hasSum.add_disjoint hdisj hsub₂.hasSum).summable
  obtain ⟨S, hS⟩ := hsub₁₂
  exact ((hasSum_subtype_iff_of_support_subset fun k hk ↦
    mem_support_fourierCoeff_asymmetricCosineCircle hp
      (Function.mem_support.mp hk)).mp hS).summable

theorem hasSum_asymmetricCosine_fourier {n : ℕ} {a b : ℝ} (hp : IsResonantPair n a b)
    (t : ℝ) :
    HasSum (fun h : ℕ ↦ asymmetricCosineFourierCoeff n a b h * Real.cos ((h : ℝ) * (n : ℝ) * t))
      (asymmetricCosine n a b t) := by
  let F := asymmetricCosineCircle hp
  have hF_sum := has_pointwise_sum_fourier_series_of_summable
    (summable_fourierCoeff_asymmetricCosineCircle hp) (t : AddCircle (2 * Real.pi))
  rw [asymmetricCosineCircle_apply_coe] at hF_sum
  let G : ℤ → ℂ := fun k ↦ fourierCoeff F k • fourier k (t : AddCircle (2 * Real.pi))
  have hG_supp : Function.support G ⊆ Set.range (fun h : ℕ ↦ ((h * n : ℕ) : ℤ)) ∪
      Set.range (fun h : ℕ ↦ -(((h + 1) * n : ℕ) : ℤ)) := fun k hk ↦ by
    apply mem_support_fourierCoeff_asymmetricCosineCircle hp
    intro h0
    apply Function.mem_support.mp hk
    have hG_def : G k = fourierCoeff (asymmetricCosineCircle hp) k •
        fourier k (t : AddCircle (2 * Real.pi)) := rfl
    rw [hG_def, h0, zero_smul]
  let s₁ : Set ℤ := Set.range (fun h : ℕ ↦ ((h * n : ℕ) : ℤ))
  let s₂ : Set ℤ := Set.range (fun h : ℕ ↦ -(((h + 1) * n : ℕ) : ℤ))
  have hinj₁ : Function.Injective (fun h : ℕ ↦ ((h * n : ℕ) : ℤ)) := fun h₁ h₂ heq ↦ by
    dsimp only at heq
    have hnat : h₁ * n = h₂ * n := by exact_mod_cast heq
    exact mul_right_cancel₀ hp.n_pos.ne' hnat
  have hinj₂ : Function.Injective (fun h : ℕ ↦ -(((h + 1) * n : ℕ) : ℤ)) := fun h₁ h₂ heq ↦ by
    dsimp only at heq
    have hnat : (h₁ + 1) * n = (h₂ + 1) * n := by exact_mod_cast neg_inj.mp heq
    have := mul_right_cancel₀ hp.n_pos.ne' hnat
    omega
  have hdisj : Disjoint s₁ s₂ := Set.disjoint_left.mpr fun k hk₁ hk₂ ↦ by
    obtain ⟨h₁, rfl⟩ := hk₁
    obtain ⟨h₂, hk₂⟩ := hk₂
    have h1 : (0 : ℤ) ≤ ((h₁ * n : ℕ) : ℤ) := Nat.cast_nonneg _
    have h2 : (0 : ℤ) < (((h₂ + 1) * n : ℕ) : ℤ) :=
      Nat.cast_pos.mpr (mul_pos (Nat.succ_pos h₂) hp.n_pos)
    linarith
  have hG_sub : HasSum (G ∘ (↑) : ↑(s₁ ∪ s₂) → ℂ) (asymmetricCosine n a b t : ℂ) :=
    (hasSum_subtype_iff_of_support_subset hG_supp).mpr hF_sum
  have hG_sum : Summable G := hF_sum.summable
  have hs₁ : Summable (G ∘ (↑) : s₁ → ℂ) := hG_sum.subtype _
  have hs₂ : Summable (G ∘ (↑) : s₂ → ℂ) := hG_sum.subtype _
  have hS_eq : (∑' k : s₁, G k) + (∑' k : s₂, G k) = (asymmetricCosine n a b t : ℂ) :=
    (hs₁.hasSum.add_disjoint hdisj hs₂.hasSum).unique hG_sub
  have hpos : HasSum (fun h : ℕ ↦ G ((h * n : ℕ) : ℤ)) (∑' k : s₁, G k) :=
    ((Equiv.ofInjective _ hinj₁).hasSum_iff).mpr hs₁.hasSum
  have hneg_shift :
      HasSum (fun h : ℕ ↦ G (-(((h + 1) * n : ℕ) : ℤ))) (∑' k : s₂, G k) :=
    ((Equiv.ofInjective _ hinj₂).hasSum_iff).mpr hs₂.hasSum
  let aneg : ℕ → ℂ := fun h ↦ if h = 0 then 0 else G (-((h * n : ℕ) : ℤ))
  have hneg : HasSum aneg (∑' k : s₂, G k) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.sum_range_one, aneg, ite_true, sub_zero, Nat.add_eq_zero_iff,
      one_ne_zero, and_false, ite_false]
    exact hneg_shift
  have hcomb : HasSum (fun h : ℕ ↦ G ((h * n : ℕ) : ℤ) + aneg h)
      (asymmetricCosine n a b t : ℂ) := by
    rw [← hS_eq]; exact hpos.add hneg
  have hterm : ∀ h : ℕ,
      ((asymmetricCosineFourierCoeff n a b h * Real.cos ((h : ℝ) * (n : ℝ) * t) : ℝ) : ℂ) =
        G ((h * n : ℕ) : ℤ) + aneg h := fun h ↦ by
    by_cases h0 : h = 0
    · subst h0
      have hG0 : G 0 = fourierCoeff (asymmetricCosineCircle hp) 0 •
          fourier 0 (t : AddCircle (2 * Real.pi)) := rfl
      have ha0 : aneg 0 = 0 := rfl
      rw [Nat.zero_mul, Int.natCast_zero, hG0, ha0, add_zero, smul_eq_mul,
        fourierCoeff_asymmetricCosineCircle_zero hp, fourier_zero, mul_one,
        Nat.cast_zero, zero_mul, zero_mul, Real.cos_zero, mul_one]
    · have hh : 0 < h := Nat.pos_of_ne_zero h0
      have hGp : G ((h * n : ℕ) : ℤ) =
          fourierCoeff (asymmetricCosineCircle hp) ((h * n : ℕ) : ℤ) •
            fourier ((h * n : ℕ) : ℤ) (t : AddCircle (2 * Real.pi)) := rfl
      have hGn : aneg h =
          fourierCoeff (asymmetricCosineCircle hp) (-((h * n : ℕ) : ℤ)) •
            fourier (-((h * n : ℕ) : ℤ)) (t : AddCircle (2 * Real.pi)) :=
        ite_eq_right_iff.mpr fun hc ↦ (h0 hc).elim
      rw [hGp, hGn, smul_eq_mul, smul_eq_mul,
        fourierCoeff_asymmetricCosineCircle_neg hp,
        fourierCoeff_asymmetricCosineCircle_mul_nat hp hh, fourier_coe_apply, fourier_coe_apply]
      have hexp1 :
          Complex.exp (2 * Real.pi * Complex.I * (((h * n : ℕ) : ℤ) : ℂ) * (t : ℂ) /
              ((2 * Real.pi : ℝ) : ℂ)) =
            Complex.exp ((((h : ℝ) * (n : ℝ) * t : ℝ) : ℂ) * Complex.I) := by
        congr 1; push_cast; field_simp [Real.pi_pos.ne']
      have hexp2 :
          Complex.exp (2 * Real.pi * Complex.I * ((-(((h * n : ℕ) : ℤ)) : ℤ) : ℂ) * (t : ℂ) /
              ((2 * Real.pi : ℝ) : ℂ)) =
            Complex.exp (((-((h : ℝ) * (n : ℝ) * t) : ℝ) : ℂ) * Complex.I) := by
        congr 1; push_cast; field_simp [Real.pi_pos.ne']
      have hcos_exp :
          Complex.exp ((((h : ℝ) * (n : ℝ) * t : ℝ) : ℂ) * Complex.I) +
              Complex.exp (((-((h : ℝ) * (n : ℝ) * t) : ℝ) : ℂ) * Complex.I) =
            ((2 * Real.cos ((h : ℝ) * (n : ℝ) * t) : ℝ) : ℂ) := by
        rw [complex_exp_ofReal_mul_I, complex_exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
        push_cast; ring
      rw [hexp1, hexp2, ← mul_add, hcos_exp]
      push_cast; ring
  have hreal :
      HasSum (fun h : ℕ ↦
          ((asymmetricCosineFourierCoeff n a b h * Real.cos ((h : ℝ) * (n : ℝ) * t) : ℝ) : ℂ))
        (asymmetricCosine n a b t : ℂ) :=
    hcomb.congr_fun hterm
  simpa only [Function.comp_def, Complex.reCLM_apply, Complex.ofReal_re] using
    hreal.map Complex.reCLM Complex.reCLM.continuous

end AddCircleFourier

/-! ### 3. Resonance cosine orthogonality and symmetric linear reduction -/

theorem scalarResonanceFun_cos {n r : ℕ} {a b : ℝ} (h : IsResonantPair n a b)
    (hr : 0 < r) (μ θ : ℝ) :
    scalarResonanceFun n a b (fun t ↦ μ * Real.cos ((r : ℝ) * (n : ℝ) * t)) θ =
      -(asymmetricGamma n a / 2) * Real.pi * μ *
        asymmetricCosineFourierCoeff n a b r * Real.cos ((r : ℝ) * θ) := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h.n_pos.ne'
  rw [scalarResonanceFun_def]
  have hconst :
      ∫ t in (0 : ℝ)..(2 * Real.pi),
          asymmetricCosine n a b (θ / (n : ℝ) + t) * (μ * Real.cos ((r : ℝ) * (n : ℝ) * t)) =
        μ * ∫ t in (0 : ℝ)..(2 * Real.pi),
          asymmetricCosine n a b (θ / (n : ℝ) + t) * Real.cos ((r : ℝ) * (n : ℝ) * t) := by
    rw [← intervalIntegral.integral_const_mul]; congr 1; ext t; ring
  have hcomp :
      ∫ t in (0 : ℝ)..(2 * Real.pi),
          asymmetricCosine n a b (θ / (n : ℝ) + t) * Real.cos ((r : ℝ) * (n : ℝ) * t) =
        ∫ u in (θ / (n : ℝ))..(θ / (n : ℝ) + 2 * Real.pi),
          asymmetricCosine n a b u * Real.cos ((r : ℝ) * (n : ℝ) * (u - θ / (n : ℝ))) := by
    have hc := intervalIntegral.integral_comp_add_left
      (fun u ↦ asymmetricCosine n a b u * Real.cos ((r : ℝ) * (n : ℝ) * (u - θ / (n : ℝ))))
      (θ / (n : ℝ)) (a := 0) (b := 2 * Real.pi)
    simp only [add_zero, add_sub_cancel_left] at hc
    exact hc
  have hper : Function.Periodic
      (fun u : ℝ ↦ asymmetricCosine n a b u * Real.cos ((r : ℝ) * (n : ℝ) * (u - θ / (n : ℝ))))
      (2 * Real.pi) :=
    (asymmetricCosine_periodic_two_pi n h.n_pos a b).mul fun u ↦ by
      rw [show (r : ℝ) * (n : ℝ) * (u + 2 * Real.pi - θ / (n : ℝ)) =
        (r : ℝ) * (n : ℝ) * (u - θ / (n : ℝ)) + ((r * n : ℕ) : ℝ) * (2 * Real.pi) by
        push_cast; ring]
      simpa [nsmul_eq_mul] using Real.cos_add_nat_mul_two_pi
        ((r : ℝ) * (n : ℝ) * (u - θ / (n : ℝ))) (r * n)
  have hshift := hper.intervalIntegral_add_eq (θ / (n : ℝ)) 0
  rw [zero_add] at hshift
  have hexpand : ∀ u : ℝ,
      asymmetricCosine n a b u * Real.cos ((r : ℝ) * (n : ℝ) * (u - θ / (n : ℝ))) =
        Real.cos ((r : ℝ) * θ) * (asymmetricCosine n a b u * Real.cos ((r : ℝ) * (n : ℝ) * u)) +
          Real.sin ((r : ℝ) * θ) *
            (asymmetricCosine n a b u * Real.sin ((r : ℝ) * (n : ℝ) * u)) := fun u ↦ by
    have harg : (r : ℝ) * (n : ℝ) * (u - θ / (n : ℝ)) =
        (r : ℝ) * (n : ℝ) * u - (r : ℝ) * θ := by field_simp [hn_ne]
    rw [harg, Real.cos_sub]; ring
  have hcos_int : IntervalIntegrable
      (fun u ↦ asymmetricCosine n a b u * Real.cos ((r : ℝ) * (n : ℝ) * u))
      MeasureTheory.volume 0 (2 * Real.pi) :=
    ((continuous_asymmetricCosine h).mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _
  have hsin_int : IntervalIntegrable
      (fun u ↦ asymmetricCosine n a b u * Real.sin ((r : ℝ) * (n : ℝ) * u))
      MeasureTheory.volume 0 (2 * Real.pi) :=
    ((continuous_asymmetricCosine h).mul
      (Real.continuous_sin.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _
  have hsin_zero :
      ∫ u in (0 : ℝ)..(2 * Real.pi),
          asymmetricCosine n a b u * Real.sin ((r : ℝ) * (n : ℝ) * u) = 0 := by
    refine intervalIntegral_two_pi_eq_zero_of_odd ?_ ?_
    · refine (asymmetricCosine_periodic_two_pi n h.n_pos a b).mul fun u ↦ ?_
      rw [show (r : ℝ) * (n : ℝ) * (u + 2 * Real.pi) =
        (r : ℝ) * (n : ℝ) * u + ((r * n : ℕ) : ℝ) * (2 * Real.pi) by push_cast; ring]
      simpa [nsmul_eq_mul] using Real.sin_add_nat_mul_two_pi ((r : ℝ) * (n : ℝ) * u) (r * n)
    · intro u; rw [asymmetricCosine_even h.n_pos, mul_neg, Real.sin_neg, mul_neg]
  have hcos_val :
      ∫ u in (0 : ℝ)..(2 * Real.pi),
          asymmetricCosine n a b u * Real.cos ((r : ℝ) * (n : ℝ) * u) =
        Real.pi * asymmetricCosineFourierCoeff n a b r := by
    rw [asymmetricCosineFourierCoeff_def, ite_eq_right_iff.mpr fun h0 ↦ (hr.ne' h0).elim]
    field_simp [Real.pi_pos.ne']
  rw [hconst, hcomp, hshift, intervalIntegral.integral_congr fun u _ ↦ hexpand u,
    intervalIntegral.integral_add (hcos_int.const_mul _) (hsin_int.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hsin_zero,
    mul_zero, add_zero, hcos_val]
  ring

/-- Under `1 ≤ k`, `k + 1 < s`, and `√a / n = s / (1 + 2k)`, the `s`-th Fourier cosine
coefficient `c_{s,i}` vanishes. Note that `k = 0` would give `a = s^2 n^2` (`c_{s} = 1 / (2s)`),
while `s = k + 1` would give `b = s^2 n^2` (`c_{s} = (-1)^{s+1} / (2s(2s - 1))`). -/
theorem asymmetricCosineFourierCoeff_eq_zero_of_sqrt_eq {n k s : ℕ} {a b : ℝ}
    (h : IsResonantPair n a b) (hk : 1 ≤ k) (hs : k + 1 < s)
    (hsqrt : Real.sqrt a / (n : ℝ) = (s : ℝ) / (1 + 2 * (k : ℝ))) :
    asymmetricCosineFourierCoeff n a b s = 0 := by
  have hs_pos : 0 < s := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr h.n_pos
  have hk_cast : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hs_cast : (k : ℝ) + 1 < (s : ℝ) := by exact_mod_cast hs
  have h1_2k : (1 : ℝ) < 1 + 2 * (k : ℝ) := by linarith
  have hsa : Real.sqrt a = (s : ℝ) * (n : ℝ) / (1 + 2 * (k : ℝ)) := by
    rw [← div_mul_cancel₀ (Real.sqrt a) hn_pos.ne', hsqrt]; ring
  have hsa_lt : Real.sqrt a < (s : ℝ) * (n : ℝ) := by
    rw [hsa]; exact div_lt_self (mul_pos (Nat.cast_pos.mpr hs_pos) hn_pos) h1_2k
  have ha_lt : a < ((s : ℝ) * (n : ℝ)) ^ 2 := by
    have hsq := sq_lt_sq' (by linarith [h.sqrt_a_pos]) hsa_lt
    rwa [Real.sq_sqrt h.a_pos.le] at hsq
  have h2s_gt : (1 : ℝ) < 2 * (s : ℝ) - 1 - 2 * (k : ℝ) := by linarith
  have hinv_b : 1 / Real.sqrt b =
      (2 * (s : ℝ) - 1 - 2 * (k : ℝ)) / ((s : ℝ) * (n : ℝ)) := by
    have hadd := h.inv_sqrt_add
    have hs_ne : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs_pos.ne'
    have hinv_a : 1 / Real.sqrt a = (1 + 2 * (k : ℝ)) / ((s : ℝ) * (n : ℝ)) := by
      rw [hsa, one_div, inv_div]
    rw [hinv_a] at hadd
    linarith [show 2 / (n : ℝ) - (1 + 2 * (k : ℝ)) / ((s : ℝ) * (n : ℝ)) =
      (2 * (s : ℝ) - 1 - 2 * (k : ℝ)) / ((s : ℝ) * (n : ℝ)) by
      field_simp [hs_ne, hn_pos.ne']; ring]
  have hsb : Real.sqrt b = (s : ℝ) * (n : ℝ) / (2 * (s : ℝ) - 1 - 2 * (k : ℝ)) := by
    rw [show Real.sqrt b = (1 / Real.sqrt b)⁻¹ by simp, hinv_b, inv_div]
  have hsb_lt : Real.sqrt b < (s : ℝ) * (n : ℝ) := by
    rw [hsb]; exact div_lt_self (mul_pos (Nat.cast_pos.mpr hs_pos) hn_pos) h2s_gt
  have hb_lt : b < ((s : ℝ) * (n : ℝ)) ^ 2 := by
    have hsq := sq_lt_sq' (by linarith [h.sqrt_b_pos]) hsb_lt
    rwa [Real.sq_sqrt h.b_pos.le] at hsq
  rw [asymmetricCosineFourierCoeff_ne h hs_pos ha_lt.ne hb_lt.ne]
  have harg : (s : ℝ) * (n : ℝ) * Real.pi / (2 * Real.sqrt a) =
      Real.pi / 2 + (k : ℝ) * Real.pi := by
    rw [hsa]
    have hs_ne : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs_pos.ne'
    field_simp [hs_ne, hn_pos.ne']
  rw [harg, Real.cos_add_nat_mul_pi, Real.cos_pi_div_two, mul_zero, mul_zero]

theorem scalarResonanceFun_cos_eq_zero_of_sqrt_eq {n k s : ℕ} {a b : ℝ}
    (h : IsResonantPair n a b) (hk : 1 ≤ k) (hs : k + 1 < s)
    (hsqrt : Real.sqrt a / (n : ℝ) = (s : ℝ) / (1 + 2 * (k : ℝ))) (θ : ℝ) :
    scalarResonanceFun n a b (fun t ↦ Real.cos ((s : ℝ) * (n : ℝ) * t)) θ = 0 := by
  have hs_pos : 0 < s := by omega
  have hcos := scalarResonanceFun_cos h hs_pos 1 θ
  simp only [one_mul, mul_one] at hcos
  rw [hcos, asymmetricCosineFourierCoeff_eq_zero_of_sqrt_eq h hk hs hsqrt, mul_zero, zero_mul]

theorem asymmetricGamma_sq_half_eq_inv_sqrt_two_mul {n : ℕ} (hn : 0 < n) :
    asymmetricGamma n ((n : ℝ) ^ 2) / 2 = 1 / Real.sqrt (2 * (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h1 : 0 ≤ asymmetricGamma n ((n : ℝ) ^ 2) / 2 :=
    div_nonneg (asymmetricGamma_pos hn (by positivity)).le zero_le_two
  have h2 : 0 ≤ 1 / Real.sqrt (2 * (n : ℝ)) := by positivity
  refine (sq_eq_sq₀ h1 h2).mp ?_
  rw [div_pow, asymmetricGamma_sq (by positivity), div_pow, one_pow, Real.sq_sqrt (by positivity)]
  field_simp [hn_pos.ne']

theorem scalarResonanceFun_symm_eq_re_fourierMode {n : ℕ} (hn : 0 < n)
    {p : ℝ → ℝ} (hp : Continuous p) (θ : ℝ) :
    scalarResonanceFun n ((n : ℝ) ^ 2) ((n : ℝ) ^ 2) p θ =
      -(1 / Real.sqrt (2 * (n : ℝ))) *
        (Complex.exp (Complex.I * (θ : ℂ)) * fourierMode n p).re := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hint_c : IntervalIntegrable (fun t : ℝ ↦
      (p t : ℂ) * Complex.exp (Complex.I * (n : ℝ) * (t : ℂ))) MeasureTheory.volume
      0 (2 * Real.pi) :=
    ((Complex.continuous_ofReal.comp hp).mul
      (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal))).intervalIntegrable _ _
  have hre :
      (Complex.exp (Complex.I * (θ : ℂ)) * fourierMode n p).re =
        ∫ t in (0 : ℝ)..(2 * Real.pi),
          asymmetricCosine n ((n : ℝ) ^ 2) ((n : ℝ) ^ 2) (θ / (n : ℝ) + t) * p t := by
    rw [fourierMode_def, ← intervalIntegral.integral_const_mul]
    change Complex.reCLM (∫ t in (0 : ℝ)..(2 * Real.pi),
      Complex.exp (Complex.I * (θ : ℂ)) *
        ((p t : ℂ) * Complex.exp (Complex.I * (n : ℝ) * (t : ℂ)))) = _
    rw [← Complex.reCLM.intervalIntegral_comp_comm (hint_c.const_mul _)]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [asymmetricCosine_symm_eq_cos hn, show (n : ℝ) * (θ / (n : ℝ) + t) = θ + (n : ℝ) * t by
      field_simp [hn_ne]]
    change (Complex.exp (Complex.I * (θ : ℂ)) *
        ((p t : ℂ) * Complex.exp (Complex.I * (n : ℝ) * (t : ℂ)))).re = _
    have hmul :
        Complex.exp (Complex.I * (θ : ℂ)) *
            ((p t : ℂ) * Complex.exp (Complex.I * (n : ℝ) * (t : ℂ))) =
          (p t : ℂ) * Complex.exp (((θ + (n : ℝ) * t : ℝ) : ℂ) * Complex.I) := by
      rw [mul_left_comm, ← Complex.exp_add]; congr 2; push_cast; ring
    rw [hmul, complex_exp_ofReal_mul_I, Complex.mul_re, Complex.add_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    ring
  rw [scalarResonanceFun_def, hre, asymmetricGamma_sq_half_eq_inv_sqrt_two_mul hn]

theorem exists_phase_scalarResonanceFun_symm {n : ℕ} (hn : 0 < n)
    {p : ℝ → ℝ} (hp : Continuous p) :
    ∃ ψ : ℝ, ∀ θ : ℝ,
      scalarResonanceFun n ((n : ℝ) ^ 2) ((n : ℝ) ^ 2) p θ =
        -(1 / Real.sqrt (2 * (n : ℝ))) * ‖fourierMode n p‖ * Real.cos (θ + ψ) := by
  refine ⟨Complex.arg (fourierMode n p), fun θ ↦ ?_⟩
  rw [scalarResonanceFun_symm_eq_re_fourierMode hn hp θ]
  have hpolar := Complex.norm_mul_exp_arg_mul_I (fourierMode n p)
  have hmul :
      Complex.exp (Complex.I * (θ : ℂ)) * fourierMode n p =
        (‖fourierMode n p‖ : ℂ) *
          Complex.exp (((θ + Complex.arg (fourierMode n p) : ℝ) : ℂ) * Complex.I) := by
    conv_lhs => rw [← hpolar]
    rw [mul_left_comm, ← Complex.exp_add]; congr 2; push_cast; ring
  rw [hmul, complex_exp_ofReal_mul_I, Complex.mul_re, Complex.add_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]
  ring

theorem scalarResonanceFun_symm_eq_zero_iff_fourierMode_eq_zero {n : ℕ} (hn : 0 < n)
    {p : ℝ → ℝ} (hp : Continuous p) :
    (∀ θ : ℝ, scalarResonanceFun n ((n : ℝ) ^ 2) ((n : ℝ) ^ 2) p θ = 0) ↔
      fourierMode n p = 0 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hgamma : -(1 / Real.sqrt (2 * (n : ℝ))) ≠ 0 := neg_ne_zero.mpr (by positivity)
  constructor
  · intro hzero
    have h0 := hzero 0
    have hpi := hzero (-(Real.pi / 2))
    rw [scalarResonanceFun_symm_eq_re_fourierMode hn hp 0, mul_eq_zero,
      or_iff_right hgamma] at h0
    rw [scalarResonanceFun_symm_eq_re_fourierMode hn hp (-(Real.pi / 2)), mul_eq_zero,
      or_iff_right hgamma] at hpi
    have hre : (fourierMode n p).re = 0 := by simpa using h0
    have him : (fourierMode n p).im = 0 := by
      have hexp : Complex.exp (Complex.I * ((-(Real.pi / 2) : ℝ) : ℂ)) = -Complex.I := by
        rw [show Complex.I * ((-(Real.pi / 2) : ℝ) : ℂ) =
          ((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I by ring, complex_exp_ofReal_mul_I,
          Real.cos_neg, Real.cos_pi_div_two, Real.sin_neg, Real.sin_pi_div_two]
        simp
      rw [hexp] at hpi
      simpa using hpi
    exact Complex.ext hre him
  · intro hmode θ
    rw [scalarResonanceFun_symm_eq_re_fourierMode hn hp θ, hmode, mul_zero, Complex.zero_re,
      mul_zero]

theorem exists_simple_zero_scalarResonanceFun_symm_iff {n : ℕ} (hn : 0 < n)
    {p : ℝ → ℝ} (hp : Continuous p) :
    (∃ θ : ℝ, scalarResonanceFun n ((n : ℝ) ^ 2) ((n : ℝ) ^ 2) p θ = 0 ∧
        deriv (scalarResonanceFun n ((n : ℝ) ^ 2) ((n : ℝ) ^ 2) p) θ < 0) ↔
      fourierMode n p ≠ 0 := by
  constructor
  · rintro ⟨θ, -, hderiv⟩ hzero
    have hfun : scalarResonanceFun n ((n : ℝ) ^ 2) ((n : ℝ) ^ 2) p = 0 :=
      funext ((scalarResonanceFun_symm_eq_zero_iff_fourierMode_eq_zero hn hp).mpr hzero)
    rw [hfun] at hderiv
    simp at hderiv
  · intro hne
    obtain ⟨ψ, hψ⟩ := exists_phase_scalarResonanceFun_symm hn hp
    let c : ℝ := -(1 / Real.sqrt (2 * (n : ℝ))) * ‖fourierMode n p‖
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hc_neg : c < 0 :=
      mul_neg_of_neg_of_pos (neg_neg_iff_pos.mpr (by positivity)) (norm_pos_iff.mpr hne)
    refine ⟨-Real.pi / 2 - ψ, ?_, ?_⟩
    · rw [hψ, show -Real.pi / 2 - ψ + ψ = -(Real.pi / 2) by ring, Real.cos_neg,
        Real.cos_pi_div_two, mul_zero]
    · have hfun : scalarResonanceFun n ((n : ℝ) ^ 2) ((n : ℝ) ^ 2) p =
          fun θ ↦ c * Real.cos (θ + ψ) := funext hψ
      have harg : HasDerivAt (fun θ : ℝ ↦ θ + ψ) 1 (-Real.pi / 2 - ψ) :=
        (hasDerivAt_id (-Real.pi / 2 - ψ)).add_const ψ
      have hd : HasDerivAt (fun θ : ℝ ↦ c * Real.cos (θ + ψ))
          (c * (-Real.sin (-Real.pi / 2 - ψ + ψ) * 1)) (-Real.pi / 2 - ψ) :=
        harg.cos.const_mul c
      rw [hfun, hd.deriv, show -Real.pi / 2 - ψ + ψ = -(Real.pi / 2) by ring, Real.sin_neg,
        Real.sin_pi_div_two]
      linarith

end Papers.arxiv_2103_06699

end
