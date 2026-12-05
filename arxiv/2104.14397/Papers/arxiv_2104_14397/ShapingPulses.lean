module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: Barbara Ripani, Andrea Modenini, Roberto Garello, Gabriel
Maiolini Capez, Guido Montorsi, "On the use of PN Ranging with High-rate
Spectrally-efficient Modulations", arXiv:2104.14397 (v1),
https://arxiv.org/abs/2104.14397. Original paper copyright (c) 2021 the
author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See
README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Piecewise

/-!
# Shaping Pulses and PSK/APSK Constellations for PN Ranging

This module defines and analyzes the pulse-shaping filters and complex symbol
constellations from Section 2 of `arXiv:2104.14397v1`:

* `sinChipPulse`: the CCSDS sinusoidal chip shaping pulse
  $h(t) = \sin(\pi t / T_c)$ supported on $[0, T_c]$, together with global
  continuity and exact chip-interval energy $\int_0^{T_c} h(t)^2\,\mathrm{d}t = T_c / 2$.
* `srrcPulse`: the Square-Root Raised Cosine (SRRC) telemetry shaping pulse
  $p(t)$ with roll-off $\beta$ and symbol period $T$, including its continuous
  extensions at $t = 0$ and $1 - (4 \beta t / T)^2 = 0$, proof of global
  continuity, quadratic tail decay $O(1 / (1 + (t / T)^2))$, and strict
  positivity and finiteness of its $L^2(\mathbb{R})$ energy.
* `IsPSKConstellation` and `IsAPSKConstellation`: unit-circle PSK and
  multi-ring APSK complex symbol constellations.

## Source correspondence

* Section 2, Equation (1): `srrcPulse`, `IsPSKConstellation`, `IsAPSKConstellation`.
* Section 2, Equation (2) (``): `sinChipPulse`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2104_14397

open MeasureTheory Set Filter
open scoped Topology

/-! ### Sinusoidal chip shaping pulse -/

/-- The sinusoidal chip shaping pulse $h(t) = \sin(\pi t / T_c)$ on $[0, T_c]$
and $0$ outside $[0, T_c]$. -/
noncomputable def sinChipPulse (T_c t : ℝ) : ℝ :=
  if t ∈ Set.Icc 0 T_c then Real.sin (Real.pi * t / T_c) else 0

/-- Definitional expansion of `sinChipPulse`. -/
theorem sinChipPulse_def (T_c t : ℝ) :
    sinChipPulse T_c t = if t ∈ Set.Icc 0 T_c then Real.sin (Real.pi * t / T_c) else 0 := by
  rw [sinChipPulse]

/-- Evaluation of `sinChipPulse` inside the chip interval $[0, T_c]$. -/
theorem sinChipPulse_of_mem_Icc {T_c t : ℝ} (ht : t ∈ Set.Icc 0 T_c) :
    sinChipPulse T_c t = Real.sin (Real.pi * t / T_c) := by
  simp [sinChipPulse, ht]

/-- Evaluation of `sinChipPulse` outside the chip interval $[0, T_c]$. -/
theorem sinChipPulse_of_notMem_Icc {T_c t : ℝ} (ht : t ∉ Set.Icc 0 T_c) :
    sinChipPulse T_c t = 0 := by
  simp [sinChipPulse, ht]

@[simp, grind =]
theorem sinChipPulse_zero (T_c : ℝ) : sinChipPulse T_c 0 = 0 := by
  by_cases h : (0 : ℝ) ∈ Set.Icc 0 T_c
  · rw [sinChipPulse_of_mem_Icc h, mul_zero, zero_div, Real.sin_zero]
  · exact sinChipPulse_of_notMem_Icc h

@[simp, grind =]
theorem sinChipPulse_self (T_c : ℝ) : sinChipPulse T_c T_c = 0 := by
  by_cases h : T_c ∈ Set.Icc 0 T_c
  · rw [sinChipPulse_of_mem_Icc h]
    rcases eq_or_ne T_c 0 with rfl | hne
    · simp
    · rw [mul_div_cancel_right₀ _ hne, Real.sin_pi]
  · exact sinChipPulse_of_notMem_Icc h

/-- Equivalence between `[0, T_c]` and `(0, T_c)` indicator forms of `sinChipPulse`
because `sinChipPulse` vanishes at both endpoints `0` and `T_c`. -/
theorem sinChipPulse_eq_if_mem_Ioo (T_c t : ℝ) :
    sinChipPulse T_c t = if t ∈ Set.Ioo 0 T_c then Real.sin (Real.pi * t / T_c) else 0 := by
  by_cases h0 : t = 0
  · subst h0; simp [sinChipPulse_zero]
  by_cases hT : t = T_c
  · subst hT; simp [sinChipPulse_self]
  rw [sinChipPulse_def]
  by_cases h1 : t ∈ Set.Icc 0 T_c
  · have h2 : t ∈ Set.Ioo 0 T_c := ⟨lt_of_le_of_ne h1.1 (Ne.symm h0), lt_of_le_of_ne h1.2 hT⟩
    simp [h1, h2]
  · have h2 : t ∉ Set.Ioo 0 T_c := fun h ↦ h1 ⟨h.1.le, h.2.le⟩
    simp [h1, h2]

/-- Evaluation of `sinChipPulse` at the chip midpoint $t = T_c / 2$ for $T_c > 0$. -/
@[simp, grind =]
theorem sinChipPulse_half {T_c : ℝ} (hT : 0 < T_c) :
    sinChipPulse T_c (T_c / 2) = 1 := by
  rw [sinChipPulse_of_mem_Icc ⟨by positivity, half_le_self hT.le⟩]
  have harg : Real.pi * (T_c / 2) / T_c = Real.pi / 2 := by
    field_simp [hT.ne']
  rw [harg, Real.sin_pi_div_two]

/-- The sinusoidal chip shaping pulse `sinChipPulse` is everywhere nonnegative. -/
theorem sinChipPulse_nonneg (T_c t : ℝ) : 0 ≤ sinChipPulse T_c t := by
  by_cases h : t ∈ Set.Icc 0 T_c
  · rw [sinChipPulse_of_mem_Icc h]
    rcases h with ⟨ht0, htT⟩
    have hT0 : 0 ≤ T_c := le_trans ht0 htT
    rcases eq_or_lt_of_le hT0 with hTeq | hTpos
    · subst hTeq; simp
    · apply Real.sin_nonneg_of_nonneg_of_le_pi
      · positivity
      · rw [div_le_iff₀ hTpos]
        exact mul_le_mul_of_nonneg_left htT Real.pi_pos.le
  · rw [sinChipPulse_of_notMem_Icc h]

/-- The sinusoidal chip shaping pulse `sinChipPulse` is bounded above by $1$. -/
theorem sinChipPulse_le_one (T_c t : ℝ) : sinChipPulse T_c t ≤ 1 := by
  by_cases h : t ∈ Set.Icc 0 T_c
  · rw [sinChipPulse_of_mem_Icc h]
    exact Real.sin_le_one _
  · rw [sinChipPulse_of_notMem_Icc h]
    exact zero_le_one

/-- Pointwise absolute-value bound $|h(t)| \le 1$ for `sinChipPulse`. -/
theorem abs_sinChipPulse_le_one (T_c t : ℝ) : |sinChipPulse T_c t| ≤ 1 := by
  rw [abs_of_nonneg (sinChipPulse_nonneg T_c t)]
  exact sinChipPulse_le_one T_c t

/-- Global continuity of the sinusoidal chip shaping pulse `sinChipPulse T_c` for
$T_c > 0$. -/
theorem continuous_sinChipPulse {T_c : ℝ} (hT : 0 < T_c) :
    Continuous (sinChipPulse T_c) := by
  have h_eq : sinChipPulse T_c = fun t ↦ if t ∈ Set.Icc 0 T_c then
      Real.sin (Real.pi * t / T_c) else 0 :=
    funext (sinChipPulse_def T_c)
  rw [h_eq]
  refine continuousOn_univ.mp (ContinuousOn.if (fun t ht ↦ ?_) ?_ continuousOn_const)
  · have hfr : t ∈ frontier (Set.Icc (0 : ℝ) T_c) := ht.2
    rw [frontier_Icc hT.le] at hfr
    rcases hfr with rfl | rfl
    · simp
    · simp [mul_div_cancel_right₀ _ hT.ne']
  · exact (Real.continuous_sin.comp ((continuous_const.mul continuous_id).div_const _)).continuousOn

/-- Exact chip-interval energy $\int_0^{T_c} h(t)^2\,\mathrm{d}t = T_c / 2$ of the
sinusoidal chip shaping pulse for $T_c > 0$. -/
theorem intervalIntegral_sinChipPulse_sq {T_c : ℝ} (hT : 0 < T_c) :
    (∫ t in (0 : ℝ)..T_c, sinChipPulse T_c t ^ 2) = T_c / 2 := by
  have hcongr : ∀ t ∈ Set.uIcc 0 T_c,
      sinChipPulse T_c t ^ 2 = Real.sin (Real.pi * t / T_c) ^ 2 := by
    intro t ht
    rw [Set.uIcc_of_le hT.le] at ht
    rw [sinChipPulse_of_mem_Icc ht]
  rw [intervalIntegral.integral_congr hcongr]
  have hsub : (∫ t in (0 : ℝ)..T_c, Real.sin ((Real.pi / T_c) * t) ^ 2) =
      (Real.pi / T_c)⁻¹ * ∫ u in ((Real.pi / T_c) * 0)..((Real.pi / T_c) * T_c),
        Real.sin u ^ 2 := by
    rw [← intervalIntegral.mul_integral_comp_mul_left (f := fun u ↦ Real.sin u ^ 2)
      (a := 0) (b := T_c) (Real.pi / T_c)]
    have hc : Real.pi / T_c ≠ 0 := div_ne_zero Real.pi_ne_zero hT.ne'
    rw [inv_mul_cancel_left₀ hc]
  have hrw : (fun t : ℝ ↦ Real.sin (Real.pi * t / T_c) ^ 2) =
      fun t : ℝ ↦ Real.sin ((Real.pi / T_c) * t) ^ 2 := by
    ext t; ring_nf
  rw [hrw, hsub, mul_zero, div_mul_cancel₀ _ hT.ne', integral_sin_sq]
  simp only [Real.sin_zero, Real.sin_pi, zero_mul, sub_self]
  field_simp [Real.pi_ne_zero]
  ring

/-! ### Square-Root Raised Cosine (SRRC) shaping pulse -/

/-- The Square-Root Raised Cosine (SRRC) shaping pulse $p(t)$ with roll-off
factor $\beta$ and symbol period $T$, including its continuous limiting values
at $t = 0$ and $1 - (4 \beta t / T)^2 = 0$. -/
noncomputable def srrcPulse (β T t : ℝ) : ℝ :=
  if t = 0 then
    (1 - β + 4 * β / Real.pi) / Real.sqrt T
  else if 1 - (4 * β * t / T) ^ 2 = 0 then
    β / Real.sqrt (2 * T) *
      ((1 + 2 / Real.pi) * Real.sin (Real.pi / (4 * β)) +
        (1 - 2 / Real.pi) * Real.cos (Real.pi / (4 * β)))
  else
    (Real.sin (Real.pi * (t / T) * (1 - β)) +
        4 * β * (t / T) * Real.cos (Real.pi * (t / T) * (1 + β))) /
      (Real.sqrt T * (Real.pi * (t / T) * (1 - (4 * β * (t / T)) ^ 2)))

/-- Definitional expansion of `srrcPulse`. -/
theorem srrcPulse_def (β T t : ℝ) :
    srrcPulse β T t =
      if t = 0 then
        (1 - β + 4 * β / Real.pi) / Real.sqrt T
      else if 1 - (4 * β * t / T) ^ 2 = 0 then
        β / Real.sqrt (2 * T) *
          ((1 + 2 / Real.pi) * Real.sin (Real.pi / (4 * β)) +
            (1 - 2 / Real.pi) * Real.cos (Real.pi / (4 * β)))
      else
        (Real.sin (Real.pi * (t / T) * (1 - β)) +
            4 * β * (t / T) * Real.cos (Real.pi * (t / T) * (1 + β))) /
          (Real.sqrt T * (Real.pi * (t / T) * (1 - (4 * β * (t / T)) ^ 2))) := by
  rw [srrcPulse]

@[simp, grind =]
theorem srrcPulse_zero (β T : ℝ) :
    srrcPulse β T 0 = (1 - β + 4 * β / Real.pi) / Real.sqrt T := by
  simp [srrcPulse]

/-- At $t = 0$, for every $\beta \ge 0$ and $T > 0$, `srrcPulse β T 0` is strictly positive. -/
theorem srrcPulse_zero_pos {β T : ℝ} (hβ : 0 ≤ β) (hT : 0 < T) :
    0 < srrcPulse β T 0 := by
  rw [srrcPulse_zero]
  have hpi : Real.pi < 4 := Real.pi_lt_four
  have hcoef : 0 ≤ β * (4 / Real.pi - 1) := by
    have h4pi : (1 : ℝ) ≤ 4 / Real.pi := by
      rw [le_div_iff₀ Real.pi_pos]
      linarith
    exact mul_nonneg hβ (sub_nonneg.mpr h4pi)
  have hnum : 0 < 1 - β + 4 * β / Real.pi := by
    have heq : 1 - β + 4 * β / Real.pi = 1 + β * (4 / Real.pi - 1) := by ring
    linarith
  exact div_pos hnum (Real.sqrt_pos.mpr hT)

/-- The Square-Root Raised Cosine shaping pulse is an even function of time:
$p(-t) = p(t)$. -/
@[simp, grind =]
theorem srrcPulse_neg (β T t : ℝ) : srrcPulse β T (-t) = srrcPulse β T t := by
  rw [srrcPulse_def, srrcPulse_def]
  have hsq1 : (4 * β * -t / T) ^ 2 = (4 * β * t / T) ^ 2 := by ring
  have hsq2 : (4 * β * (-t / T)) ^ 2 = (4 * β * (t / T)) ^ 2 := by ring
  simp only [neg_eq_zero, hsq1, hsq2]
  split_ifs with h0 h1
  · rfl
  · rfl
  · have hsin : Real.sin (Real.pi * (-t / T) * (1 - β)) =
        -Real.sin (Real.pi * (t / T) * (1 - β)) := by
      have : Real.pi * (-t / T) * (1 - β) = -(Real.pi * (t / T) * (1 - β)) := by ring
      rw [this, Real.sin_neg]
    have hcos : Real.cos (Real.pi * (-t / T) * (1 + β)) =
        Real.cos (Real.pi * (t / T) * (1 + β)) := by
      have : Real.pi * (-t / T) * (1 + β) = -(Real.pi * (t / T) * (1 + β)) := by ring
      rw [this, Real.cos_neg]
    rw [hsin, hcos]
    have hnum : -Real.sin (Real.pi * (t / T) * (1 - β)) +
        4 * β * (-t / T) * Real.cos (Real.pi * (t / T) * (1 + β)) =
        -(Real.sin (Real.pi * (t / T) * (1 - β)) +
          4 * β * (t / T) * Real.cos (Real.pi * (t / T) * (1 + β))) := by ring
    have hden : Real.sqrt T * (Real.pi * (-t / T) * (1 - (4 * β * (t / T)) ^ 2)) =
        -(Real.sqrt T * (Real.pi * (t / T) * (1 - (4 * β * (t / T)) ^ 2))) := by ring
    rw [hnum, hden, neg_div_neg_eq]

/-- Symbol-period scaling of `srrcPulse`: for $T > 0$,
$p_{\beta, T}(t) = T^{-1/2} p_{\beta, 1}(t / T)$. -/
theorem srrcPulse_eq_inv_sqrt_mul {β T t : ℝ} (hT : 0 < T) :
    srrcPulse β T t = (Real.sqrt T)⁻¹ * srrcPulse β 1 (t / T) := by
  rw [srrcPulse_def, srrcPulse_def]
  have ht0 : (t / T = 0) ↔ (t = 0) :=
    div_eq_zero_iff.trans (or_iff_left hT.ne')
  have h1 : (1 - (4 * β * (t / T)) ^ 2 = 0) ↔ (1 - (4 * β * t / T) ^ 2 = 0) := by
    rw [mul_div_assoc]
  simp only [div_one, mul_one, Real.sqrt_one, one_mul, ht0, h1]
  split_ifs with h0 hc
  · rw [div_eq_inv_mul, mul_comm]
  · have hrt : Real.sqrt (2 * T) = Real.sqrt 2 * Real.sqrt T := Real.sqrt_mul (by norm_num) T
    rw [hrt]
    simp only [div_eq_mul_inv, mul_inv]
    ring
  · simp only [div_eq_mul_inv, mul_inv]
    ring

private noncomputable def srrcNum (β u : ℝ) : ℝ :=
  Real.sin (Real.pi * u * (1 - β)) + 4 * β * u * Real.cos (Real.pi * u * (1 + β))

private noncomputable def srrcDen (β u : ℝ) : ℝ :=
  Real.pi * u * (1 - (4 * β * u) ^ 2)

private lemma srrcPulse_one_of_ne {β u : ℝ} (hu0 : u ≠ 0) (hu1 : 1 - (4 * β * u) ^ 2 ≠ 0) :
    srrcPulse β 1 u = srrcNum β u / srrcDen β u := by
  rw [srrcPulse_def]
  split_ifs with h0 h1
  · exact absurd h0 hu0
  · simp only [div_one] at h1
    exact absurd h1 hu1
  · simp [srrcNum, srrcDen]

private lemma tendsto_div_of_hasDerivAt_zero {f g : ℝ → ℝ} {u₀ f' g' : ℝ}
    (hf0 : f u₀ = 0) (hg0 : g u₀ = 0)
    (hf : HasDerivAt f f' u₀) (hg : HasDerivAt g g' u₀) (hg' : g' ≠ 0) :
    Tendsto (fun u ↦ f u / g u) (𝓝[≠] u₀) (𝓝 (f' / g')) := by
  have hsf := hasDerivAt_iff_tendsto_slope.mp hf
  have hsg := hasDerivAt_iff_tendsto_slope.mp hg
  have hdiv : Tendsto (fun u ↦ slope f u₀ u / slope g u₀ u) (𝓝[≠] u₀) (𝓝 (f' / g')) :=
    hsf.div hsg hg'
  refine hdiv.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  have hsub : u - u₀ ≠ 0 := sub_ne_zero.mpr hu
  simp only [slope_def_field, hf0, hg0, sub_zero]
  rw [div_div_div_cancel_right₀ hsub]

private lemma hasDerivAt_srrcNum (β u : ℝ) :
    HasDerivAt (srrcNum β)
      (Real.pi * (1 - β) * Real.cos (Real.pi * u * (1 - β)) +
        4 * β * Real.cos (Real.pi * u * (1 + β)) -
        4 * β * u * (Real.pi * (1 + β) * Real.sin (Real.pi * u * (1 + β)))) u := by
  have h1 : HasDerivAt (fun x ↦ Real.pi * x * (1 - β)) (Real.pi * (1 - β)) u := by
    have h := (hasDerivAt_id u).const_mul (Real.pi * (1 - β))
    convert h using 1
    · ext x; simp only [id_eq]; ring
    · ring
  have hsin : HasDerivAt (fun x ↦ Real.sin (Real.pi * x * (1 - β)))
      (Real.cos (Real.pi * u * (1 - β)) * (Real.pi * (1 - β))) u :=
    (Real.hasDerivAt_sin _).comp u h1
  have h2 : HasDerivAt (fun x ↦ Real.pi * x * (1 + β)) (Real.pi * (1 + β)) u := by
    have h := (hasDerivAt_id u).const_mul (Real.pi * (1 + β))
    convert h using 1
    · ext x; simp only [id_eq]; ring
    · ring
  have hcos : HasDerivAt (fun x ↦ Real.cos (Real.pi * x * (1 + β)))
      ((-Real.sin (Real.pi * u * (1 + β))) * (Real.pi * (1 + β))) u :=
    (Real.hasDerivAt_cos _).comp u h2
  have hlin : HasDerivAt (fun x ↦ 4 * β * x) (4 * β) u := by
    simpa [mul_assoc] using (hasDerivAt_id u).const_mul (4 * β)
  have hmul := hlin.mul hcos
  have hadd : HasDerivAt (srrcNum β)
      (Real.cos (Real.pi * u * (1 - β)) * (Real.pi * (1 - β)) +
        (4 * β * Real.cos (Real.pi * u * (1 + β)) +
          4 * β * u * (-Real.sin (Real.pi * u * (1 + β)) * (Real.pi * (1 + β))))) u :=
    hsin.add hmul
  refine hadd.congr_deriv ?_
  ring

private lemma hasDerivAt_srrcDen (β u : ℝ) :
    HasDerivAt (srrcDen β) (Real.pi - 48 * Real.pi * β ^ 2 * u ^ 2) u := by
  have heq : (srrcDen β) = fun x ↦ Real.pi * x - 16 * Real.pi * β ^ 2 * x ^ 3 := by
    ext x
    rw [srrcDen]
    ring
  rw [heq]
  have h1 : HasDerivAt (fun x ↦ Real.pi * x) Real.pi u := by
    simpa using (hasDerivAt_id u).const_mul Real.pi
  have h2 : HasDerivAt (fun x ↦ 16 * Real.pi * β ^ 2 * x ^ 3)
      (16 * Real.pi * β ^ 2 * (3 * u ^ 2)) u :=
    (hasDerivAt_pow 3 u).const_mul (16 * Real.pi * β ^ 2)
  convert h1.sub h2 using 1
  ring

private lemma continuousAt_srrcPulse_one_zero {β : ℝ} (hβ : 0 < β) :
    ContinuousAt (srrcPulse β 1) 0 := by
  have hf0 : srrcNum β 0 = 0 := by simp [srrcNum]
  have hg0 : srrcDen β 0 = 0 := by simp [srrcDen]
  have hlim := tendsto_div_of_hasDerivAt_zero hf0 hg0
    (by simpa using hasDerivAt_srrcNum β 0)
    (by simpa using hasDerivAt_srrcDen β 0) Real.pi_ne_zero
  have hval : (Real.pi * (1 - β) + 4 * β) / Real.pi = srrcPulse β 1 0 := by
    rw [srrcPulse_zero, Real.sqrt_one, div_one]
    field_simp [Real.pi_ne_zero]
  rw [hval] at hlim
  have hev : (fun u ↦ srrcNum β u / srrcDen β u) =ᶠ[𝓝[≠] 0] srrcPulse β 1 := by
    have hmem : Set.Ioo (-(1 / (4 * β))) (1 / (4 * β)) ∈ 𝓝 (0 : ℝ) :=
      Ioo_mem_nhds (neg_lt_zero.mpr (by positivity)) (by positivity)
    filter_upwards [nhdsWithin_le_nhds hmem, self_mem_nhdsWithin] with u hu hu0
    have habs : |4 * β * u| < 1 := by
      have habs_u : |u| < 1 / (4 * β) := abs_lt.mpr hu
      calc |4 * β * u|
          = 4 * β * |u| := by
            rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_of_pos hβ]
        _ < 4 * β * (1 / (4 * β)) := mul_lt_mul_of_pos_left habs_u (by positivity)
        _ = 1 := by field_simp [hβ.ne']
    have hsq_ne : 1 - (4 * β * u) ^ 2 ≠ 0 := by
      have hlt1 : (4 * β * u) ^ 2 < 1 := by
        nlinarith [sq_abs (4 * β * u), abs_nonneg (4 * β * u)]
      linarith
    exact (srrcPulse_one_of_ne hu0 hsq_ne).symm
  exact continuousWithinAt_compl_self.mp (hlim.congr' hev)

private lemma continuousAt_srrcPulse_one_node {β : ℝ} (hβ : 0 < β) :
    ContinuousAt (srrcPulse β 1) (1 / (4 * β)) := by
  set u₀ : ℝ := 1 / (4 * β)
  set A : ℝ := Real.pi / (4 * β)
  have hu₀_pos : 0 < u₀ := by positivity
  have hu₀_ne : u₀ ≠ 0 := hu₀_pos.ne'
  have h4u₀ : 4 * β * u₀ = 1 := by dsimp [u₀]; field_simp [hβ.ne']
  have harg1 : Real.pi * u₀ * (1 - β) = A - Real.pi / 4 := by
    dsimp [u₀, A]; field_simp [hβ.ne']
  have harg2 : Real.pi * u₀ * (1 + β) = A + Real.pi / 4 := by
    dsimp [u₀, A]; field_simp [hβ.ne']
  have hf0 : srrcNum β u₀ = 0 := by
    rw [srrcNum, harg1, harg2, h4u₀, one_mul]
    rw [Real.sin_sub, Real.cos_add, Real.sin_pi_div_four, Real.cos_pi_div_four]
    ring
  have hg0 : srrcDen β u₀ = 0 := by
    rw [srrcDen, h4u₀]
    ring
  have hderD : Real.pi - 48 * Real.pi * β ^ 2 * u₀ ^ 2 = -(2 * Real.pi) := by
    dsimp [u₀]
    field_simp [hβ.ne']
    ring
  have hderD_ne : -(2 * Real.pi) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero two_ne_zero Real.pi_ne_zero)
  have hg : HasDerivAt (srrcDen β) (-(2 * Real.pi)) u₀ := by
    rw [← hderD]
    exact hasDerivAt_srrcDen β u₀
  have hf := hasDerivAt_srrcNum β u₀
  have hlim := tendsto_div_of_hasDerivAt_zero hf0 hg0 hf hg hderD_ne
  have hval : (Real.pi * (1 - β) * Real.cos (Real.pi * u₀ * (1 - β)) +
        4 * β * Real.cos (Real.pi * u₀ * (1 + β)) -
        4 * β * u₀ * (Real.pi * (1 + β) * Real.sin (Real.pi * u₀ * (1 + β)))) /
      (-(2 * Real.pi)) = srrcPulse β 1 u₀ := by
    rw [srrcPulse_def]
    split_ifs with h0 h1
    · exact absurd h0 hu₀_ne
    · rw [mul_one, harg1, harg2, h4u₀, one_mul]
      rw [Real.cos_sub, Real.cos_add, Real.sin_add, Real.sin_pi_div_four, Real.cos_pi_div_four]
      have hA : Real.pi / (4 * β) = A := rfl
      have hrt : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      rw [hA]
      field_simp [Real.pi_ne_zero, Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)]
      rw [hrt]
      ring
    · exfalso
      apply h1
      rw [div_one, h4u₀]
      norm_num
  rw [hval] at hlim
  have hev : (fun u ↦ srrcNum β u / srrcDen β u) =ᶠ[𝓝[≠] u₀] srrcPulse β 1 := by
    have hmem : Set.Ioo 0 (1 / (2 * β)) ∈ 𝓝 u₀ := Ioo_mem_nhds hu₀_pos (by
      dsimp [u₀]
      have : 0 < 4 * β := by positivity
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      linarith)
    filter_upwards [nhdsWithin_le_nhds hmem, self_mem_nhdsWithin] with u hu hu_ne
    have hu_pos : u ≠ 0 := hu.1.ne'
    have h4u_ne : 4 * β * u ≠ 1 := by
      intro h
      apply hu_ne
      rw [Set.mem_singleton_iff]
      dsimp [u₀]
      rw [eq_div_iff (by positivity)]
      linarith
    have hsq_ne : 1 - (4 * β * u) ^ 2 ≠ 0 := by
      intro h
      have : (4 * β * u - 1) * (4 * β * u + 1) = 0 := by linarith
      rcases mul_eq_zero.mp this with hsub | hadd
      · exact h4u_ne (sub_eq_zero.mp hsub)
      · have h4u_pos : 0 < 4 * β * u := mul_pos (by positivity) hu.1
        linarith
    exact (srrcPulse_one_of_ne hu_pos hsq_ne).symm
  exact continuousWithinAt_compl_self.mp (hlim.congr' hev)

private lemma continuous_srrcPulse_one {β : ℝ} (hβ : 0 < β) :
    Continuous (srrcPulse β 1) := by
  rw [continuous_iff_continuousAt]
  intro u
  by_cases hu0 : u = 0
  · subst hu0; exact continuousAt_srrcPulse_one_zero hβ
  by_cases hu1 : 1 - (4 * β * u) ^ 2 = 0
  · have hmul : (1 - 4 * β * u) * (1 + 4 * β * u) = 0 := by linarith
    rcases mul_eq_zero.mp hmul with hp | hm
    · have hueq : u = 1 / (4 * β) := by
        field_simp [hβ.ne']
        linarith
      rw [hueq]
      exact continuousAt_srrcPulse_one_node hβ
    · have hueq : -u = 1 / (4 * β) := by
        field_simp [hβ.ne']
        linarith
      have hcomp : ContinuousAt (fun x ↦ srrcPulse β 1 (-x)) u :=
        (by rw [hueq]; exact continuousAt_srrcPulse_one_node hβ :
          ContinuousAt (srrcPulse β 1) (-u)).comp continuousAt_neg
      simpa only [srrcPulse_neg] using hcomp
  · have hopen : IsOpen {x : ℝ | x ≠ 0 ∧ 1 - (4 * β * x) ^ 2 ≠ 0} :=
      isOpen_ne.inter (isClosed_eq (by fun_prop) continuous_const).isOpen_compl
    have hev : (fun x ↦ srrcNum β x / srrcDen β x) =ᶠ[𝓝 u] srrcPulse β 1 := by
      filter_upwards [hopen.mem_nhds ⟨hu0, hu1⟩] with x hx
      exact (srrcPulse_one_of_ne hx.1 hx.2).symm
    have hden : srrcDen β u ≠ 0 := by
      rw [srrcDen]
      exact mul_ne_zero (mul_ne_zero Real.pi_ne_zero hu0) hu1
    have hc : ContinuousAt (fun x ↦ srrcNum β x / srrcDen β x) u := by
      refine ContinuousAt.div ?_ ?_ hden <;> [unfold srrcNum; unfold srrcDen] <;> fun_prop
    exact hc.congr hev

/-- Global continuity of the SRRC shaping pulse `srrcPulse β T` for $\beta > 0$
and $T > 0$. -/
theorem continuous_srrcPulse {β T : ℝ} (hβ : 0 < β) (hT : 0 < T) :
    Continuous (srrcPulse β T) := by
  have heq : srrcPulse β T = fun t ↦ (Real.sqrt T)⁻¹ * srrcPulse β 1 (t / T) :=
    funext fun t ↦ srrcPulse_eq_inv_sqrt_mul hT
  rw [heq]
  exact continuous_const.mul ((continuous_srrcPulse_one hβ).comp (continuous_id.div_const T))

/-- Quadratic tail bound for `srrcPulse`: for every $\beta > 0$ and $T > 0$, there exists
$C \ge 0$ such that $|p(t)| \le C / (1 + (t / T)^2)$ for all $t \in \mathbb{R}$. -/
theorem exists_bound_abs_srrcPulse {β T : ℝ} (hβ : 0 < β) (hT : 0 < T) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, |srrcPulse β T t| ≤ C / (1 + (t / T) ^ 2) := by
  set R : ℝ := 1 / (2 * β)
  have hR : 0 < R := by positivity
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc (a := -R) (b := R)).exists_bound_of_continuousOn
    (continuous_srrcPulse_one hβ).continuousOn
  set C₀ : ℝ := max (max M₀ 0 * (1 + R ^ 2)) ((1 + 4 * β ^ 2) / (2 * Real.pi * β))
  have hC₀ : 0 ≤ C₀ := le_trans (by positivity) (le_max_left _ _)
  have hbound1 : ∀ u : ℝ, |srrcPulse β 1 u| ≤ C₀ / (1 + u ^ 2) := by
    intro u
    have hpos1 : 0 < 1 + u ^ 2 := by positivity
    rw [le_div_iff₀ hpos1]
    by_cases hu : |u| ≤ R
    · have hmem : u ∈ Set.Icc (-R) R := abs_le.mp hu
      have hM : ‖srrcPulse β 1 u‖ ≤ M₀ := hM₀ u hmem
      rw [Real.norm_eq_abs] at hM
      have hM' : |srrcPulse β 1 u| ≤ max M₀ 0 := le_trans hM (le_max_left _ _)
      have hsq : 1 + u ^ 2 ≤ 1 + R ^ 2 := by
        have : u ^ 2 ≤ R ^ 2 := by nlinarith [sq_abs u, abs_nonneg u]
        linarith
      calc |srrcPulse β 1 u| * (1 + u ^ 2)
          ≤ max M₀ 0 * (1 + R ^ 2) := by gcongr
        _ ≤ C₀ := le_max_left _ _
    · push Not at hu
      have h4u : 2 ≤ 4 * β * |u| := by
        have : 1 / (2 * β) < |u| := hu
        have := mul_lt_mul_of_pos_left this (by positivity : 0 < 4 * β)
        field_simp [hβ.ne'] at this
        linarith
      have h4sq : 4 ≤ (4 * β * u) ^ 2 := by
        have hsq : (4 * β * |u|) ^ 2 = (4 * β * u) ^ 2 := by
          rw [mul_pow, sq_abs]; ring
        nlinarith
      have hu0 : u ≠ 0 := by
        intro h; rw [h, abs_zero] at hu; linarith
      have h1_ne : 1 - (4 * β * u) ^ 2 ≠ 0 := by linarith
      rw [srrcPulse_one_of_ne hu0 h1_ne, abs_div]
      have hnum : |srrcNum β u| ≤ 6 * β * |u| := by
        rw [srrcNum]
        have htri := abs_add_le (Real.sin (Real.pi * u * (1 - β)))
          (4 * β * u * Real.cos (Real.pi * u * (1 + β)))
        have hsin : |Real.sin (Real.pi * u * (1 - β))| ≤ 1 := Real.abs_sin_le_one _
        have hcos : |4 * β * u * Real.cos (Real.pi * u * (1 + β))| ≤ 4 * β * |u| := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4),
            abs_of_pos hβ]
          calc 4 * β * |u| * |Real.cos (Real.pi * u * (1 + β))|
              ≤ 4 * β * |u| * 1 := by
                gcongr; exact Real.abs_cos_le_one _
            _ = 4 * β * |u| := mul_one _
        have h1_le : 1 ≤ 2 * β * |u| := by linarith
        linarith
      have hden_ge : 12 * Real.pi * β ^ 2 * |u| ^ 3 ≤ |srrcDen β u| := by
        rw [srrcDen, abs_mul, abs_mul, abs_of_pos Real.pi_pos]
        have h1_neg : |1 - (4 * β * u) ^ 2| = (4 * β * u) ^ 2 - 1 := by
          rw [abs_of_nonpos (by linarith)]
          ring
        have hdiff : 12 * β ^ 2 * |u| ^ 2 ≤ (4 * β * u) ^ 2 - 1 := by
          have : 3 / 4 * (4 * β * u) ^ 2 ≤ (4 * β * u) ^ 2 - 1 := by linarith
          calc 12 * β ^ 2 * |u| ^ 2
              = 3 / 4 * (4 * β * u) ^ 2 := by rw [sq_abs]; ring
            _ ≤ (4 * β * u) ^ 2 - 1 := this
        rw [h1_neg]
        calc 12 * Real.pi * β ^ 2 * |u| ^ 3
            = Real.pi * |u| * (12 * β ^ 2 * |u| ^ 2) := by ring
          _ ≤ Real.pi * |u| * ((4 * β * u) ^ 2 - 1) := by gcongr
      have hden_pos : 0 < 12 * Real.pi * β ^ 2 * |u| ^ 3 := by
        have : 0 < |u| := lt_trans hR hu
        positivity
      have hratio : |srrcNum β u| / |srrcDen β u| ≤ 1 / (2 * Real.pi * β * u ^ 2) := by
        calc |srrcNum β u| / |srrcDen β u|
            ≤ (6 * β * |u|) / (12 * Real.pi * β ^ 2 * |u| ^ 3) :=
              div_le_div₀ (by positivity) hnum hden_pos hden_ge
          _ = 1 / (2 * Real.pi * β * u ^ 2) := by
              rw [← sq_abs u]
              have hau : |u| ≠ 0 := (lt_trans hR hu).ne'
              field_simp [hβ.ne', Real.pi_ne_zero, hau]
              ring
      have h1u : 1 + u ^ 2 ≤ (1 + 4 * β ^ 2) * u ^ 2 := by
        have h4b : 1 ≤ 4 * β ^ 2 * u ^ 2 := by
          have : 4 ≤ 16 * β ^ 2 * u ^ 2 := by nlinarith [sq_abs u]
          linarith
        linarith
      calc (|srrcNum β u| / |srrcDen β u|) * (1 + u ^ 2)
          ≤ (1 / (2 * Real.pi * β * u ^ 2)) * ((1 + 4 * β ^ 2) * u ^ 2) := by
            gcongr
        _ = (1 + 4 * β ^ 2) / (2 * Real.pi * β) := by
            field_simp [hu0, hβ.ne', Real.pi_ne_zero]
        _ ≤ C₀ := le_max_right _ _
  refine ⟨C₀ / Real.sqrt T, by positivity, fun t ↦ ?_⟩
  rw [srrcPulse_eq_inv_sqrt_mul hT, abs_mul, abs_inv, abs_of_pos (Real.sqrt_pos.mpr hT)]
  calc (Real.sqrt T)⁻¹ * |srrcPulse β 1 (t / T)|
      ≤ (Real.sqrt T)⁻¹ * (C₀ / (1 + (t / T) ^ 2)) := by
        gcongr; exact hbound1 (t / T)
    _ = (C₀ / Real.sqrt T) / (1 + (t / T) ^ 2) := by ring

/-- The squared SRRC shaping pulse `t ↦ srrcPulse β T t ^ 2` is integrable over
$\mathbb{R}$ for every $\beta > 0$ and $T > 0$. -/
theorem integrable_srrcPulse_sq {β T : ℝ} (hβ : 0 < β) (hT : 0 < T) :
    Integrable (fun t : ℝ ↦ srrcPulse β T t ^ 2) volume := by
  obtain ⟨C, hC0, hC⟩ := exists_bound_abs_srrcPulse hβ hT
  have hbase : Integrable (fun t : ℝ ↦ C ^ 2 * (1 + (t / T) ^ 2)⁻¹) volume := by
    have hcomp := (integrable_inv_one_add_sq.comp_div hT.ne')
    exact hcomp.const_mul (C ^ 2)
  refine hbase.mono ((continuous_srrcPulse hβ hT).pow 2).aestronglyMeasurable ?_
  filter_upwards with t
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _),
    abs_of_nonneg (by positivity)]
  have h1 : |srrcPulse β T t| ^ 2 ≤ (C / (1 + (t / T) ^ 2)) ^ 2 := by
    gcongr
    exact hC t
  have hden : 1 ≤ 1 + (t / T) ^ 2 := by linarith [sq_nonneg (t / T)]
  have h2 : (1 + (t / T) ^ 2) ^ (-2 : ℤ) ≤ (1 + (t / T) ^ 2)⁻¹ := by
    rw [zpow_neg, zpow_two, inv_le_inv₀ (by positivity) (by positivity)]
    nlinarith
  calc srrcPulse β T t ^ 2 = |srrcPulse β T t| ^ 2 := (sq_abs _).symm
    _ ≤ (C / (1 + (t / T) ^ 2)) ^ 2 := h1
    _ = C ^ 2 * ((1 + (t / T) ^ 2) ^ 2)⁻¹ := by rw [div_pow, div_eq_mul_inv]
    _ ≤ C ^ 2 * (1 + (t / T) ^ 2)⁻¹ := by
        gcongr
        nlinarith

/-- The total $L^2(\mathbb{R})$ energy $\int_{\mathbb{R}} p(t)^2\,\mathrm{d}t$ of
the SRRC shaping pulse is strictly positive for $\beta > 0$ and $T > 0$. -/
theorem integral_srrcPulse_sq_pos {β T : ℝ} (hβ : 0 < β) (hT : 0 < T) :
    0 < ∫ t : ℝ, srrcPulse β T t ^ 2 := by
  have hf0 : 0 < srrcPulse β T 0 ^ 2 := sq_pos_of_pos (srrcPulse_zero_pos hβ.le hT)
  have hcont : Continuous (fun t : ℝ ↦ srrcPulse β T t ^ 2) :=
    (continuous_srrcPulse hβ hT).pow 2
  have hnhds : {t : ℝ | srrcPulse β T 0 ^ 2 / 2 < srrcPulse β T t ^ 2} ∈ 𝓝 (0 : ℝ) :=
    hcont.continuousAt.preimage_mem_nhds (Ioi_mem_nhds (half_lt_self hf0))
  obtain ⟨δ, hδpos, hδ⟩ := Metric.mem_nhds_iff.mp hnhds
  have hint := integrable_srrcPulse_sq hβ hT
  have hset_le : ∫ t in Set.Ioo (-δ) δ, srrcPulse β T t ^ 2 ≤
      ∫ t : ℝ, srrcPulse β T t ^ 2 :=
    setIntegral_le_integral hint (ae_of_all _ fun _ ↦ sq_nonneg _)
  have hlow : δ * (srrcPulse β T 0 ^ 2 / 2) ≤
      ∫ t in Set.Ioo (-δ) δ, srrcPulse β T t ^ 2 := by
    have hc : Set.Ioo (-δ) δ ⊆ {t : ℝ | srrcPulse β T 0 ^ 2 / 2 < srrcPulse β T t ^ 2} := by
      intro t ht
      apply hδ
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
      exact ht
    have hmono : ∫ _ in Set.Ioo (-δ) δ, srrcPulse β T 0 ^ 2 / 2 ≤
        ∫ t in Set.Ioo (-δ) δ, srrcPulse β T t ^ 2 := by
      apply setIntegral_mono_on (integrableOn_const (hs := measure_Ioo_lt_top.ne))
        hint.integrableOn measurableSet_Ioo
      intro t ht
      exact (hc ht).le
    have hval : ∫ _ in Set.Ioo (-δ) δ, srrcPulse β T 0 ^ 2 / 2 =
        (2 * δ) * (srrcPulse β T 0 ^ 2 / 2) := by
      rw [setIntegral_const, Real.volume_real_Ioo_of_le (by linarith), smul_eq_mul]
      ring
    nlinarith [hδpos, hf0]
  have hpos_low : 0 < δ * (srrcPulse β T 0 ^ 2 / 2) := by positivity
  linarith

/-! ### PSK and APSK constellations -/

/-- A Phase-Shift Keying (PSK) constellation is a nonempty set of complex symbols
lying on the unit circle. -/
def IsPSKConstellation (Ω_c : Set ℂ) : Prop :=
  Ω_c.Nonempty ∧ ∀ z ∈ Ω_c, ‖z‖ = 1

/-- Definitional expansion of `IsPSKConstellation`. -/
theorem isPSKConstellation_def (Ω_c : Set ℂ) :
    IsPSKConstellation Ω_c = (Ω_c.Nonempty ∧ ∀ z ∈ Ω_c, ‖z‖ = 1) := by
  rw [IsPSKConstellation]

@[simp, grind =]
theorem isPSKConstellation_iff (Ω_c : Set ℂ) :
    IsPSKConstellation Ω_c ↔ Ω_c.Nonempty ∧ ∀ z ∈ Ω_c, ‖z‖ = 1 :=
  Iff.rfl

/-- An Amplitude Phase-Shift Keying (APSK) constellation with ring radii `radii`
is a nonempty set of complex symbols whose norms belong to a finite set of
strictly positive radii. -/
def IsAPSKConstellation (radii : Finset ℝ) (Ω_c : Set ℂ) : Prop :=
  Ω_c.Nonempty ∧ (∀ r ∈ radii, 0 < r) ∧ ∀ z ∈ Ω_c, ‖z‖ ∈ (radii : Set ℝ)

/-- Definitional expansion of `IsAPSKConstellation`. -/
theorem isAPSKConstellation_def (radii : Finset ℝ) (Ω_c : Set ℂ) :
    IsAPSKConstellation radii Ω_c =
      (Ω_c.Nonempty ∧ (∀ r ∈ radii, 0 < r) ∧ ∀ z ∈ Ω_c, ‖z‖ ∈ (radii : Set ℝ)) := by
  rw [IsAPSKConstellation]

@[simp, grind =]
theorem isAPSKConstellation_iff (radii : Finset ℝ) (Ω_c : Set ℂ) :
    IsAPSKConstellation radii Ω_c ↔
      Ω_c.Nonempty ∧ (∀ r ∈ radii, 0 < r) ∧ ∀ z ∈ Ω_c, ‖z‖ ∈ (radii : Set ℝ) :=
  Iff.rfl

/-- Every PSK constellation is a single-ring APSK constellation with unit radius. -/
theorem isAPSKConstellation_singleton_one_of_isPSKConstellation {Ω_c : Set ℂ}
    (h : IsPSKConstellation Ω_c) : IsAPSKConstellation {1} Ω_c := by
  refine ⟨h.1, ?_, ?_⟩
  · intro r hr
    rw [Finset.mem_singleton] at hr
    subst hr
    exact zero_lt_one
  · intro z hz
    simp [h.2 z hz]

end Papers.arxiv_2104_14397
