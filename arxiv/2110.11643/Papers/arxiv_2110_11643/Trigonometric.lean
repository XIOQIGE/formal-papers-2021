module

public import PaperLib.Analysis.SpecialFunctions.CosineIntegral.Basic
public import PaperLib.Analysis.SpecialFunctions.SineIntegral
public import Papers.arxiv_2110_11643.MainLemma

import PaperLib.Analysis.SpecialFunctions.LogGammaBernoulli
import PaperLib.Analysis.SpecialFunctions.LogGammaFourier
import Mathlib.Analysis.SpecialFunctions.Integrability.Log

/-!
# Fractional Moments for Trigonometric Functions

This module formalizes Section 3 of Óscar Ciaurri, *Fractional moments* (`arXiv:2110.11643`),
evaluating the $\log \Gamma(x + 1)$ Fourier integrals against $\sin(2\pi x)$ and $\cos(2\pi x)$
in terms of the cosine and sine integrals $\mathrm{Ci}(2\pi)$ and $\mathrm{Si}(2\pi)$, and
deriving closed forms for the fractional moments
$$\mathcal{S}_k = \int_0^1 x^k \sin\bigl(2\pi\{1/x\}\bigr)\,dx, \qquad
  \mathcal{C}_k = \int_0^1 x^k \cos\bigl(2\pi\{1/x\}\bigr)\,dx$$
for all even and odd indices $k \in \mathbb{N}$.

## Main declarations

- `Papers.«arxiv-2110.11643».integral_sin_two_pi_mul_log_Gamma_add_one`,
  `Papers.«arxiv-2110.11643».integral_cos_two_pi_mul_log_Gamma_add_one`: evaluation of
  $\int_0^1 \sin(2\pi x)\log\Gamma(x + 1)\,dx = \mathrm{Ci}(2\pi)/(2\pi)$ and
  $\int_0^1 \cos(2\pi x)\log\Gamma(x + 1)\,dx = 1/4 - \mathrm{Si}(2\pi)/(2\pi)$.
- `Papers.«arxiv-2110.11643».iteratedDeriv_sin_two_pi_even`,
  `Papers.«arxiv-2110.11643».iteratedDeriv_sin_two_pi_odd`,
  `Papers.«arxiv-2110.11643».iteratedDeriv_cos_two_pi_even`,
  `Papers.«arxiv-2110.11643».iteratedDeriv_cos_two_pi_odd`: iterated derivatives of
  $x \mapsto \sin(2\pi x)$ and $x \mapsto \cos(2\pi x)$.
- `Papers.«arxiv-2110.11643».sinFractionalMoment`,
  `Papers.«arxiv-2110.11643».sinFractionalMoment_def`,
  `Papers.«arxiv-2110.11643».cosFractionalMoment`,
  `Papers.«arxiv-2110.11643».cosFractionalMoment_def`: the trigonometric fractional moments
  $\mathcal{S}_k$ and $\mathcal{C}_k$.
- `Papers.«arxiv-2110.11643».sinFractionalMoment_even`,
  `Papers.«arxiv-2110.11643».sinFractionalMoment_odd`,
  `Papers.«arxiv-2110.11643».cosFractionalMoment_even`,
  `Papers.«arxiv-2110.11643».cosFractionalMoment_odd`: closed-form evaluations of
  $\mathcal{S}_{2n}$, $\mathcal{S}_{2n+1}$, $\mathcal{C}_{2n}$, and $\mathcal{C}_{2n+1}$.

## Source correspondence

- `main.tex`, Section 3 (lines 136–236):
  - `\label{Lem:trig-log}` (lines 147–157): `integral_sin_two_pi_mul_log_Gamma_add_one`,
    `integral_cos_two_pi_mul_log_Gamma_add_one`.
  - Lines 199–204: `iteratedDeriv_sin_two_pi_even`, `iteratedDeriv_sin_two_pi_odd`,
    `iteratedDeriv_cos_two_pi_even`, `iteratedDeriv_cos_two_pi_odd`.
  - Lines 208–209 ($\mathcal{S}_k, \mathcal{C}_k$): `sinFractionalMoment`,
    `sinFractionalMoment_def`, `cosFractionalMoment`, `cosFractionalMoment_def`.
  - Theorem on lines 213–232: `sinFractionalMoment_even`, `sinFractionalMoment_odd`,
    `cosFractionalMoment_even`, `cosFractionalMoment_odd`.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped Nat

namespace Papers.arxiv_2110_11643

/-! ### Auxiliary right-endpoint limit and logarithmic trigonometric integrals -/

private lemma tendsto_intervalIntegral_eps_one {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 1) :
    Tendsto (fun ε : ℝ ↦ ∫ x in ε..1, f x) (𝓝[>] 0) (𝓝 (∫ x in (0 : ℝ)..1, f x)) := by
  have hP0 : ContinuousOn (fun a : ℝ ↦ ∫ x in (0 : ℝ)..a, f x) (Icc 0 1) := by
    simpa only [uIcc_of_le zero_le_one] using
      intervalIntegral.continuousOn_primitive_interval' hf left_mem_uIcc
  have ht0 : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] (0 : ℝ)) (𝓝[Icc 0 1] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_nhdsWithin_of_tendsto_nhds tendsto_id,
      eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) fun _ h ↦ ⟨h.1.le, h.2.le⟩⟩
  have hsub : Tendsto (fun ε : ℝ ↦ (∫ x in (0 : ℝ)..1, f x) - ∫ x in (0 : ℝ)..ε, f x)
      (𝓝[>] 0) (𝓝 ((∫ x in (0 : ℝ)..1, f x) - ∫ x in (0 : ℝ)..0, f x)) :=
    tendsto_const_nhds.sub ((hP0 0 (left_mem_Icc.mpr zero_le_one)).tendsto.comp ht0)
  simp only [intervalIntegral.integral_same, sub_zero] at hsub
  refine hsub.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε ⟨hε0, hε1⟩
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    (hf.mono_set (by
      rw [uIcc_of_le hε0.le, uIcc_of_le zero_le_one]; exact Icc_subset_Icc le_rfl hε1.le))
    (hf.mono_set (by
      rw [uIcc_of_le hε1.le, uIcc_of_le zero_le_one]; exact Icc_subset_Icc hε0.le le_rfl))
  linarith

private lemma tendsto_eps_mul_log_nhdsGT_zero :
    Tendsto (fun ε : ℝ ↦ ε * Real.log ε) (𝓝[>] 0) (𝓝 0) := by
  simpa [Real.rpow_one, mul_comm] using _root_.tendsto_log_mul_rpow_nhdsGT_zero zero_lt_one

private lemma integral_sin_two_pi_mul_log_zero_one :
    ∫ x in (0 : ℝ)..1, Real.sin (2 * Real.pi * x) * Real.log x =
      (Real.cosineIntegral (2 * Real.pi) - Real.eulerMascheroniConstant -
        Real.log (2 * Real.pi)) / (2 * Real.pi) := by
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  let f : ℝ → ℝ := fun x ↦ Real.sin (2 * Real.pi * x) * Real.log x
  have hf_ii : IntervalIntegrable f volume 0 1 :=
    intervalIntegral.intervalIntegrable_log'.continuousOn_mul (by fun_prop)
  let g : ℝ → ℝ := fun x ↦ (Real.cos (2 * Real.pi * x) - 1) / (2 * Real.pi * x)
  have hg_cont : Continuous g := by
    rw [continuous_iff_continuousAt]
    intro x
    rcases eq_or_ne x 0 with rfl | hx
    · have hd : HasDerivAt (fun t : ℝ ↦ Real.cos (2 * Real.pi * t)) 0 0 := by
        simpa using (((hasDerivAt_id (0 : ℝ)).const_mul (2 * Real.pi)).cos)
      have hsl := hd.tendsto_slope_zero
      rw [← continuousWithinAt_compl_self]
      change Tendsto g (𝓝[≠] 0) (𝓝 (g 0))
      have h0 : g 0 = 0 := by simp [g]
      rw [h0]
      have hsl' := hsl.div_const (2 * Real.pi)
      rw [zero_div] at hsl'
      refine hsl'.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
      dsimp [g]
      simp only [zero_add, mul_zero, Real.cos_zero]
      field_simp [ht, hpi.ne']
    · have hden : 2 * Real.pi * x ≠ 0 := mul_ne_zero hpi.ne' hx
      exact ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).sub
        continuous_const).continuousAt.div (continuous_const.mul continuous_id).continuousAt hden
  let F : ℝ → ℝ := fun x ↦ -(Real.cos (2 * Real.pi * x) - 1) / (2 * Real.pi) * Real.log x
  have hibp : ∀ ε ∈ Ioo (0 : ℝ) 1,
      ∫ x in ε..1, f x = -F ε + ∫ x in ε..1, g x := by
    intro ε ⟨hε0, hε1⟩
    have hderiv : ∀ x ∈ uIcc ε 1, HasDerivAt F (f x - g x) x := fun x hx ↦ by
      rw [uIcc_of_le hε1.le] at hx
      have hx0 : 0 < x := lt_of_lt_of_le hε0 hx.1
      have hd1 : HasDerivAt (fun t : ℝ ↦ -(Real.cos (2 * Real.pi * t) - 1) / (2 * Real.pi))
          (Real.sin (2 * Real.pi * x)) x := by
        have hcos := (((hasDerivAt_id x).const_mul (2 * Real.pi)).cos.sub_const 1).neg.div_const
          (2 * Real.pi)
        refine hcos.congr_deriv ?_
        simp only [id_eq]; field_simp [hpi.ne']
      have hd2 : HasDerivAt Real.log x⁻¹ x := Real.hasDerivAt_log hx0.ne'
      refine (hd1.mul hd2).congr_deriv ?_
      dsimp [f, g]
      field_simp [hpi.ne', hx0.ne']; ring
    have hfg_ii : IntervalIntegrable (fun x ↦ f x - g x) volume ε 1 :=
      (hf_ii.mono_set (by
        rw [uIcc_of_le hε1.le, uIcc_of_le zero_le_one]; exact Icc_subset_Icc hε0.le le_rfl)).sub
        (hg_cont.intervalIntegrable ε 1)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hfg_ii
    rw [intervalIntegral.integral_sub
      (hf_ii.mono_set (by
        rw [uIcc_of_le hε1.le, uIcc_of_le zero_le_one]; exact Icc_subset_Icc hε0.le le_rfl))
      (hg_cont.intervalIntegrable ε 1)] at hftc
    have hF1 : F 1 = 0 := by simp [F]
    linarith
  have hF_lim : Tendsto (fun ε : ℝ ↦ -F ε) (𝓝[>] 0) (𝓝 0) := by
    have hq : Tendsto (fun ε : ℝ ↦ (Real.cos (2 * Real.pi * ε) - 1) / (2 * Real.pi * ε))
        (𝓝[>] 0) (𝓝 0) :=
      (hg_cont.tendsto 0).mono_left nhdsWithin_le_nhds |>.trans (by simp [g])
    have hprod := hq.mul tendsto_eps_mul_log_nhdsGT_zero
    rw [mul_zero] at hprod
    refine hprod.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    dsimp [F]
    field_simp [hpi.ne', hε.ne']
  have hg_int : ∫ x in (0 : ℝ)..1, g x =
      (Real.cosineIntegral (2 * Real.pi) - Real.eulerMascheroniConstant -
        Real.log (2 * Real.pi)) / (2 * Real.pi) := by
    have hsub := intervalIntegral.integral_comp_mul_left
      (fun t : ℝ ↦ (Real.cos t - 1) / t) hpi.ne' (a := (0 : ℝ)) (b := 1)
    rw [mul_zero, mul_one, smul_eq_mul, inv_eq_one_div] at hsub
    have hcongr : ∫ x in (0 : ℝ)..1, g x =
        ∫ x in (0 : ℝ)..1, (Real.cos (2 * Real.pi * x) - 1) / (2 * Real.pi * x) := rfl
    rw [hcongr, hsub, Real.cosineIntegral_eq_gamma_add_log_add_integral hpi]
    ring
  have hlim_lhs := tendsto_intervalIntegral_eps_one hf_ii
  have hlim_rhs : Tendsto (fun ε : ℝ ↦ -F ε + ∫ x in ε..1, g x) (𝓝[>] 0)
      (𝓝 ((Real.cosineIntegral (2 * Real.pi) - Real.eulerMascheroniConstant -
        Real.log (2 * Real.pi)) / (2 * Real.pi))) := by
    simpa [hg_int] using
      hF_lim.add (tendsto_intervalIntegral_eps_one (hg_cont.intervalIntegrable 0 1))
  exact tendsto_nhds_unique hlim_lhs
    (hlim_rhs.congr' (eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) fun ε hε ↦ (hibp ε hε).symm))

private lemma integral_cos_two_pi_mul_log_zero_one :
    ∫ x in (0 : ℝ)..1, Real.cos (2 * Real.pi * x) * Real.log x =
      -Real.sineIntegral (2 * Real.pi) / (2 * Real.pi) := by
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  let f : ℝ → ℝ := fun x ↦ Real.cos (2 * Real.pi * x) * Real.log x
  have hf_ii : IntervalIntegrable f volume 0 1 :=
    intervalIntegral.intervalIntegrable_log'.continuousOn_mul (by fun_prop)
  let g : ℝ → ℝ := fun x ↦ Real.sinc (2 * Real.pi * x)
  have hg_cont : Continuous g := Real.continuous_sinc.comp (continuous_const.mul continuous_id)
  let F : ℝ → ℝ := fun x ↦ Real.sin (2 * Real.pi * x) / (2 * Real.pi) * Real.log x
  have hibp : ∀ ε ∈ Ioo (0 : ℝ) 1,
      ∫ x in ε..1, f x = -F ε - ∫ x in ε..1, g x := by
    intro ε ⟨hε0, hε1⟩
    have hderiv : ∀ x ∈ uIcc ε 1, HasDerivAt F (f x + g x) x := fun x hx ↦ by
      rw [uIcc_of_le hε1.le] at hx
      have hx0 : 0 < x := lt_of_lt_of_le hε0 hx.1
      have hd1 : HasDerivAt (fun t : ℝ ↦ Real.sin (2 * Real.pi * t) / (2 * Real.pi))
          (Real.cos (2 * Real.pi * x)) x := by
        have hsin := (((hasDerivAt_id x).const_mul (2 * Real.pi)).sin).div_const (2 * Real.pi)
        refine hsin.congr_deriv ?_
        simp only [id_eq]; field_simp [hpi.ne']
      have hd2 : HasDerivAt Real.log x⁻¹ x := Real.hasDerivAt_log hx0.ne'
      refine (hd1.mul hd2).congr_deriv ?_
      dsimp [f, g]
      rw [Real.sinc_of_ne_zero (mul_ne_zero hpi.ne' hx0.ne')]
      field_simp [hpi.ne', hx0.ne']
    have hfg_ii : IntervalIntegrable (fun x ↦ f x + g x) volume ε 1 :=
      (hf_ii.mono_set (by
        rw [uIcc_of_le hε1.le, uIcc_of_le zero_le_one]; exact Icc_subset_Icc hε0.le le_rfl)).add
        (hg_cont.intervalIntegrable ε 1)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hfg_ii
    rw [intervalIntegral.integral_add
      (hf_ii.mono_set (by
        rw [uIcc_of_le hε1.le, uIcc_of_le zero_le_one]; exact Icc_subset_Icc hε0.le le_rfl))
      (hg_cont.intervalIntegrable ε 1)] at hftc
    have hF1 : F 1 = 0 := by simp [F]
    linarith
  have hF_lim : Tendsto (fun ε : ℝ ↦ -F ε) (𝓝[>] 0) (𝓝 0) := by
    have hq : Tendsto (fun ε : ℝ ↦ Real.sinc (2 * Real.pi * ε)) (𝓝[>] 0) (𝓝 1) :=
      (hg_cont.tendsto 0).mono_left nhdsWithin_le_nhds |>.trans (by simp [g])
    have hprod := (hq.neg).mul tendsto_eps_mul_log_nhdsGT_zero
    rw [mul_zero] at hprod
    refine hprod.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    dsimp [F]
    rw [Real.sinc_of_ne_zero (mul_ne_zero hpi.ne' hε.ne')]
    field_simp [hpi.ne', hε.ne']
  have hg_int : ∫ x in (0 : ℝ)..1, g x = Real.sineIntegral (2 * Real.pi) / (2 * Real.pi) := by
    have hsub := intervalIntegral.integral_comp_mul_left Real.sinc hpi.ne' (a := (0 : ℝ)) (b := 1)
    rw [mul_zero, mul_one, smul_eq_mul, inv_eq_one_div, ← Real.sineIntegral_def,
      one_div_mul_eq_div] at hsub
    exact hsub
  have hlim_lhs := tendsto_intervalIntegral_eps_one hf_ii
  have hlim_rhs : Tendsto (fun ε : ℝ ↦ -F ε - ∫ x in ε..1, g x) (𝓝[>] 0)
      (𝓝 (-Real.sineIntegral (2 * Real.pi) / (2 * Real.pi))) := by
    simpa [hg_int, neg_div] using
      hF_lim.sub (tendsto_intervalIntegral_eps_one (hg_cont.intervalIntegrable 0 1))
  exact tendsto_nhds_unique hlim_lhs
    (hlim_rhs.congr' (eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) fun ε hε ↦ (hibp ε hε).symm))

/-! ### Section 3: Logarithmic-Gamma trigonometric integrals and fractional moments -/

/-- Evaluation of
$\int_0^1 \sin(2\pi x)\log\Gamma(x + 1)\,dx = \frac{\mathrm{Ci}(2\pi)}{2\pi}$. -/
theorem integral_sin_two_pi_mul_log_Gamma_add_one :
    ∫ x in (0 : ℝ)..1, Real.sin (2 * Real.pi * x) * Real.log (Real.Gamma (x + 1)) =
      Real.cosineIntegral (2 * Real.pi) / (2 * Real.pi) := by
  have hii1 : IntervalIntegrable
      (fun x : ℝ ↦ Real.sin (2 * Real.pi * x) * Real.log (Real.Gamma x)) volume 0 1 := by
    simpa using Real.intervalIntegrable_sin_mul_log_Gamma 1
  have hii2 : IntervalIntegrable
      (fun x : ℝ ↦ Real.sin (2 * Real.pi * x) * Real.log x) volume 0 1 :=
    intervalIntegral.intervalIntegrable_log'.continuousOn_mul (by fun_prop)
  have hsplit : (∫ x in (0 : ℝ)..1, Real.sin (2 * Real.pi * x) * Real.log (Real.Gamma (x + 1))) =
      (∫ x in (0 : ℝ)..1, Real.sin (2 * Real.pi * x) * Real.log (Real.Gamma x)) +
        ∫ x in (0 : ℝ)..1, Real.sin (2 * Real.pi * x) * Real.log x := by
    rw [← intervalIntegral.integral_add hii1 hii2,
      intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun x ⟨hx0, _⟩ ↦ ?_
    rw [Real.Gamma_add_one hx0.ne',
      Real.log_mul hx0.ne' (Real.Gamma_pos_of_pos hx0).ne', mul_add, add_comm]
  have hkum : (∫ x in (0 : ℝ)..1, Real.sin (2 * Real.pi * x) * Real.log (Real.Gamma x)) =
      (Real.eulerMascheroniConstant + Real.log (2 * Real.pi)) / (2 * Real.pi) := by
    simpa using Real.integral_sin_two_pi_mul_log_Gamma le_rfl
  rw [hsplit, hkum, integral_sin_two_pi_mul_log_zero_one]
  ring

/-- Evaluation of
$\int_0^1 \cos(2\pi x)\log\Gamma(x + 1)\,dx = \frac{1}{4} - \frac{\mathrm{Si}(2\pi)}{2\pi}$. -/
theorem integral_cos_two_pi_mul_log_Gamma_add_one :
    ∫ x in (0 : ℝ)..1, Real.cos (2 * Real.pi * x) * Real.log (Real.Gamma (x + 1)) =
      1 / 4 - Real.sineIntegral (2 * Real.pi) / (2 * Real.pi) := by
  have hii1 : IntervalIntegrable
      (fun x : ℝ ↦ Real.cos (2 * Real.pi * x) * Real.log (Real.Gamma x)) volume 0 1 := by
    simpa using Real.intervalIntegrable_cos_mul_log_Gamma 1
  have hii2 : IntervalIntegrable
      (fun x : ℝ ↦ Real.cos (2 * Real.pi * x) * Real.log x) volume 0 1 :=
    intervalIntegral.intervalIntegrable_log'.continuousOn_mul (by fun_prop)
  have hsplit : (∫ x in (0 : ℝ)..1, Real.cos (2 * Real.pi * x) * Real.log (Real.Gamma (x + 1))) =
      (∫ x in (0 : ℝ)..1, Real.cos (2 * Real.pi * x) * Real.log (Real.Gamma x)) +
        ∫ x in (0 : ℝ)..1, Real.cos (2 * Real.pi * x) * Real.log x := by
    rw [← intervalIntegral.integral_add hii1 hii2,
      intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun x ⟨hx0, _⟩ ↦ ?_
    rw [Real.Gamma_add_one hx0.ne',
      Real.log_mul hx0.ne' (Real.Gamma_pos_of_pos hx0).ne', mul_add, add_comm]
  rw [hsplit, Real.integral_cos_two_pi_mul_log_Gamma_one, integral_cos_two_pi_mul_log_zero_one]
  ring

private lemma deriv_sin_two_pi :
    deriv (fun x : ℝ ↦ Real.sin (2 * Real.pi * x)) =
      fun x : ℝ ↦ 2 * Real.pi * Real.cos (2 * Real.pi * x) := by
  ext x
  exact (((hasDerivAt_id x).const_mul (2 * Real.pi)).sin).congr_deriv
    (by simp only [id_eq]; ring) |>.deriv

private lemma deriv_cos_two_pi :
    deriv (fun x : ℝ ↦ Real.cos (2 * Real.pi * x)) =
      fun x : ℝ ↦ -(2 * Real.pi) * Real.sin (2 * Real.pi * x) := by
  ext x
  exact (((hasDerivAt_id x).const_mul (2 * Real.pi)).cos).congr_deriv
    (by simp only [id_eq]; ring) |>.deriv

/-- Even-order iterated derivative of $x \mapsto \sin(2\pi x)$:
$f_s^{(2j)}(x) = (-1)^j (2\pi)^{2j} \sin(2\pi x)$. -/
theorem iteratedDeriv_sin_two_pi_even (j : ℕ) (x : ℝ) :
    iteratedDeriv (2 * j) (fun y : ℝ ↦ Real.sin (2 * Real.pi * y)) x =
      (-1 : ℝ) ^ j * (2 * Real.pi) ^ (2 * j) * Real.sin (2 * Real.pi * x) := by
  induction j generalizing x with
  | zero => simp
  | succ j ih =>
    have h1 : iteratedDeriv (2 * j + 1) (fun y : ℝ ↦ Real.sin (2 * Real.pi * y)) =
        fun y : ℝ ↦ (-1 : ℝ) ^ j * (2 * Real.pi) ^ (2 * j + 1) * Real.cos (2 * Real.pi * y) := by
      ext y
      rw [iteratedDeriv_succ,
        show iteratedDeriv (2 * j) (fun z : ℝ ↦ Real.sin (2 * Real.pi * z)) =
          fun z : ℝ ↦ (-1 : ℝ) ^ j * (2 * Real.pi) ^ (2 * j) * Real.sin (2 * Real.pi * z) from
            funext ih,
        deriv_const_mul _ (by fun_prop), deriv_sin_two_pi, pow_succ]
      ring
    rw [show 2 * (j + 1) = (2 * j + 1) + 1 by omega, iteratedDeriv_succ, h1,
      deriv_const_mul _ (by fun_prop), deriv_cos_two_pi, pow_succ (-1 : ℝ) j,
      pow_succ _ (2 * j + 1)]
    ring

/-- Odd-order iterated derivative of $x \mapsto \sin(2\pi x)$:
$f_s^{(2j+1)}(x) = (-1)^j (2\pi)^{2j+1} \cos(2\pi x)$. -/
theorem iteratedDeriv_sin_two_pi_odd (j : ℕ) (x : ℝ) :
    iteratedDeriv (2 * j + 1) (fun y : ℝ ↦ Real.sin (2 * Real.pi * y)) x =
      (-1 : ℝ) ^ j * (2 * Real.pi) ^ (2 * j + 1) * Real.cos (2 * Real.pi * x) := by
  rw [iteratedDeriv_succ, show iteratedDeriv (2 * j) (fun z : ℝ ↦ Real.sin (2 * Real.pi * z)) =
    fun z : ℝ ↦ (-1 : ℝ) ^ j * (2 * Real.pi) ^ (2 * j) * Real.sin (2 * Real.pi * z) from
      funext (iteratedDeriv_sin_two_pi_even j), deriv_const_mul _ (by fun_prop), deriv_sin_two_pi,
    pow_succ]
  ring

/-- Even-order iterated derivative of $x \mapsto \cos(2\pi x)$:
$f_c^{(2j)}(x) = (-1)^j (2\pi)^{2j} \cos(2\pi x)$. -/
theorem iteratedDeriv_cos_two_pi_even (j : ℕ) (x : ℝ) :
    iteratedDeriv (2 * j) (fun y : ℝ ↦ Real.cos (2 * Real.pi * y)) x =
      (-1 : ℝ) ^ j * (2 * Real.pi) ^ (2 * j) * Real.cos (2 * Real.pi * x) := by
  induction j generalizing x with
  | zero => simp
  | succ j ih =>
    have h1 : iteratedDeriv (2 * j + 1) (fun y : ℝ ↦ Real.cos (2 * Real.pi * y)) =
        fun y : ℝ ↦
          (-1 : ℝ) ^ (j + 1) * (2 * Real.pi) ^ (2 * j + 1) * Real.sin (2 * Real.pi * y) := by
      ext y
      rw [iteratedDeriv_succ,
        show iteratedDeriv (2 * j) (fun z : ℝ ↦ Real.cos (2 * Real.pi * z)) =
          fun z : ℝ ↦ (-1 : ℝ) ^ j * (2 * Real.pi) ^ (2 * j) * Real.cos (2 * Real.pi * z) from
            funext ih,
        deriv_const_mul _ (by fun_prop), deriv_cos_two_pi, pow_succ (-1 : ℝ) j,
        pow_succ _ (2 * j)]
      ring
    rw [show 2 * (j + 1) = (2 * j + 1) + 1 by omega, iteratedDeriv_succ, h1,
      deriv_const_mul _ (by fun_prop), deriv_sin_two_pi, pow_succ _ (2 * j + 1)]
    ring

/-- Odd-order iterated derivative of $x \mapsto \cos(2\pi x)$:
$f_c^{(2j+1)}(x) = (-1)^{j+1} (2\pi)^{2j+1} \sin(2\pi x)$. -/
theorem iteratedDeriv_cos_two_pi_odd (j : ℕ) (x : ℝ) :
    iteratedDeriv (2 * j + 1) (fun y : ℝ ↦ Real.cos (2 * Real.pi * y)) x =
      (-1 : ℝ) ^ (j + 1) * (2 * Real.pi) ^ (2 * j + 1) * Real.sin (2 * Real.pi * x) := by
  rw [iteratedDeriv_succ, show iteratedDeriv (2 * j) (fun z : ℝ ↦ Real.cos (2 * Real.pi * z)) =
    fun z : ℝ ↦ (-1 : ℝ) ^ j * (2 * Real.pi) ^ (2 * j) * Real.cos (2 * Real.pi * z) from
      funext (iteratedDeriv_cos_two_pi_even j), deriv_const_mul _ (by fun_prop), deriv_cos_two_pi,
    pow_succ (-1 : ℝ) j, pow_succ _ (2 * j)]
  ring

/-- The $k$-th sine fractional moment $\mathcal{S}_k = \int_0^1 x^k \sin(2\pi\{1/x\})\,dx$. -/
noncomputable def sinFractionalMoment (k : ℕ) : ℝ :=
  fractionalMoment k (fun x : ℝ ↦ Real.sin (2 * Real.pi * x))

/-- Definitional unfolding of `sinFractionalMoment`. -/
theorem sinFractionalMoment_def (k : ℕ) :
    sinFractionalMoment k = fractionalMoment k (fun x : ℝ ↦ Real.sin (2 * Real.pi * x)) := rfl

/-- The $k$-th cosine fractional moment $\mathcal{C}_k = \int_0^1 x^k \cos(2\pi\{1/x\})\,dx$. -/
noncomputable def cosFractionalMoment (k : ℕ) : ℝ :=
  fractionalMoment k (fun x : ℝ ↦ Real.cos (2 * Real.pi * x))

/-- Definitional unfolding of `cosFractionalMoment`. -/
theorem cosFractionalMoment_def (k : ℕ) :
    cosFractionalMoment k = fractionalMoment k (fun x : ℝ ↦ Real.cos (2 * Real.pi * x)) := rfl

private lemma sin_two_pi_one : Real.sin (2 * Real.pi * 1) = 0 := by simp

private lemma cos_two_pi_one : Real.cos (2 * Real.pi * 1) = 1 := by simp

private lemma sum_range_two_mul_add_one (m : ℕ) (g : ℕ → ℝ) :
    ∑ j ∈ Finset.range (2 * m + 1), g j =
      (∑ r ∈ Finset.range (m + 1), g (2 * r)) + ∑ r ∈ Finset.range m, g (2 * r + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 1 + 1 by omega,
      Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ (fun r ↦ g (2 * r)) (m + 1),
      Finset.sum_range_succ (fun r ↦ g (2 * r + 1)) m,
      show 2 * (m + 1) = 2 * m + 1 + 1 by omega]
    ring

private lemma sum_range_two_mul_add_two (m : ℕ) (g : ℕ → ℝ) :
    ∑ j ∈ Finset.range (2 * m + 2), g j =
      (∑ r ∈ Finset.range (m + 1), g (2 * r)) + ∑ r ∈ Finset.range (m + 1), g (2 * r + 1) := by
  rw [Finset.sum_range_succ, sum_range_two_mul_add_one,
    Finset.sum_range_succ (fun r ↦ g (2 * r + 1)) m]
  ring

private lemma neg_one_pow_reflect {a b c k : ℕ} (h : a + b + c = 2 * k) :
    (-1 : ℝ) ^ c = (-1 : ℝ) ^ a * (-1 : ℝ) ^ b := by
  have h1 : (-1 : ℝ) ^ a * (-1 : ℝ) ^ b * (-1 : ℝ) ^ c = 1 := by
    rw [← pow_add, ← pow_add, h, pow_mul]; norm_num
  have h2 : ((-1 : ℝ) ^ a * (-1 : ℝ) ^ b) * ((-1 : ℝ) ^ a * (-1 : ℝ) ^ b) = 1 := by
    rw [← pow_add, ← pow_add, show (a + b) + (a + b) = 2 * (a + b) by ring, pow_mul]; norm_num
  calc (-1 : ℝ) ^ c
      = ((-1 : ℝ) ^ a * (-1 : ℝ) ^ b) * (((-1 : ℝ) ^ a * (-1 : ℝ) ^ b) * (-1 : ℝ) ^ c) := by
        rw [← mul_assoc, h2, one_mul]
    _ = (-1 : ℝ) ^ a * (-1 : ℝ) ^ b := by rw [h1, mul_one]

/-- Closed form for even-index sine fractional moments $\mathcal{S}_{2n}$ ($n \in \mathbb{N}$):
$$\mathcal{S}_{2n} = \frac{(-1)^{n+1}(2\pi)^{2n+1}}{(2n+1)!}
  \left(\sum_{j=0}^{n-1}\frac{(-1)^j(2j+1)!}{(2\pi)^{2j+2}} + \mathrm{Ci}(2\pi)\right).$$ -/
theorem sinFractionalMoment_even (n : ℕ) :
    sinFractionalMoment (2 * n) =
      (-1 : ℝ) ^ (n + 1) * (2 * Real.pi) ^ (2 * n + 1) / ((2 * n + 1).factorial : ℝ) *
        ((∑ j ∈ Finset.range n,
          (-1 : ℝ) ^ j * ((2 * j + 1).factorial : ℝ) / (2 * Real.pi) ^ (2 * j + 2)) +
          Real.cosineIntegral (2 * Real.pi)) := by
  rw [sinFractionalMoment_def, fractionalMoment_eq_of_contDiff (2 * n) (by fun_prop)]
  have hpi : 2 * Real.pi ≠ 0 := by positivity
  have hsum_even_odd :
      (∑ j ∈ Finset.range (2 * n + 1),
        ((2 * n - j).factorial : ℝ) *
          (iteratedDeriv j (fun y : ℝ ↦ Real.sin (2 * Real.pi * y)) 0 * alphaSeq (2 * n - j) -
            iteratedDeriv j (fun y : ℝ ↦ Real.sin (2 * Real.pi * y)) 1 *
              (alphaSeq (2 * n - j) - 1))) =
      ∑ r ∈ Finset.range n,
        ((2 * n - (2 * r + 1)).factorial : ℝ) *
          ((-1 : ℝ) ^ r * (2 * Real.pi) ^ (2 * r + 1)) := by
    rw [sum_range_two_mul_add_one]
    have h0 : ∑ r ∈ Finset.range (n + 1),
        ((2 * n - 2 * r).factorial : ℝ) *
          (iteratedDeriv (2 * r) (fun y : ℝ ↦ Real.sin (2 * Real.pi * y)) 0 *
              alphaSeq (2 * n - 2 * r) -
            iteratedDeriv (2 * r) (fun y : ℝ ↦ Real.sin (2 * Real.pi * y)) 1 *
              (alphaSeq (2 * n - 2 * r) - 1)) = 0 := by
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      rw [iteratedDeriv_sin_two_pi_even, iteratedDeriv_sin_two_pi_even, sin_two_pi_one]
      simp
    have h1 : ∑ r ∈ Finset.range n,
        ((2 * n - (2 * r + 1)).factorial : ℝ) *
          (iteratedDeriv (2 * r + 1) (fun y : ℝ ↦ Real.sin (2 * Real.pi * y)) 0 *
              alphaSeq (2 * n - (2 * r + 1)) -
            iteratedDeriv (2 * r + 1) (fun y : ℝ ↦ Real.sin (2 * Real.pi * y)) 1 *
              (alphaSeq (2 * n - (2 * r + 1)) - 1)) =
        ∑ r ∈ Finset.range n,
          ((2 * n - (2 * r + 1)).factorial : ℝ) *
            ((-1 : ℝ) ^ r * (2 * Real.pi) ^ (2 * r + 1)) := by
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [iteratedDeriv_sin_two_pi_odd, iteratedDeriv_sin_two_pi_odd, cos_two_pi_one]
      simp only [mul_zero, Real.cos_zero, mul_one]
      ring
    rw [h0, h1, zero_add]
  have hrefl : (∑ r ∈ Finset.range n,
      ((2 * n - (2 * r + 1)).factorial : ℝ) * ((-1 : ℝ) ^ r * (2 * Real.pi) ^ (2 * r + 1))) =
      (-1 : ℝ) ^ (n + 1) * (2 * Real.pi) ^ (2 * n + 1) *
        ∑ j ∈ Finset.range n,
          (-1 : ℝ) ^ j * ((2 * j + 1).factorial : ℝ) / (2 * Real.pi) ^ (2 * j + 2) := by
    rw [← Finset.sum_range_reflect _ n, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    have hidx : 2 * n - (2 * (n - 1 - j) + 1) = 2 * j + 1 := by omega
    have hpow_exp : 2 * (n - 1 - j) + 1 + (2 * j + 2) = 2 * n + 1 := by omega
    have hsign_exp : (n + 1) + j + (n - 1 - j) = 2 * n := by omega
    rw [hidx, neg_one_pow_reflect hsign_exp,
      show (2 * Real.pi) ^ (2 * n + 1) =
        (2 * Real.pi) ^ (2 * (n - 1 - j) + 1) * (2 * Real.pi) ^ (2 * j + 2) by
        rw [← pow_add, hpow_exp]]
    field_simp [pow_ne_zero (2 * j + 2) hpi]
  have hint : (∫ x in (0 : ℝ)..1,
      iteratedDeriv (2 * n + 2) (fun y : ℝ ↦ Real.sin (2 * Real.pi * y)) x *
        Real.log (Real.Gamma (x + 1))) =
      (-1 : ℝ) ^ (n + 1) * (2 * Real.pi) ^ (2 * n + 1) * Real.cosineIntegral (2 * Real.pi) := by
    have hderiv_eq : ∀ x : ℝ,
        iteratedDeriv (2 * n + 2) (fun y : ℝ ↦ Real.sin (2 * Real.pi * y)) x *
            Real.log (Real.Gamma (x + 1)) =
          ((-1 : ℝ) ^ (n + 1) * (2 * Real.pi) ^ (2 * n + 2)) *
            (Real.sin (2 * Real.pi * x) * Real.log (Real.Gamma (x + 1))) := by
      intro x
      rw [show 2 * n + 2 = 2 * (n + 1) by omega, iteratedDeriv_sin_two_pi_even]
      ring
    simp_rw [hderiv_eq]
    rw [intervalIntegral.integral_const_mul, integral_sin_two_pi_mul_log_Gamma_add_one,
      pow_succ (2 * Real.pi) (2 * n + 1)]
    field_simp [hpi]
  rw [hsum_even_odd, hrefl, hint, div_eq_mul_inv]
  ring

/-- Closed form for odd-index sine fractional moments $\mathcal{S}_{2n+1}$ ($n \in \mathbb{N}$):
$$\mathcal{S}_{2n+1} = \frac{(-1)^n(2\pi)^{2n+2}}{(2n+2)!}
  \left(\sum_{j=0}^{n}\frac{(-1)^j(2j)!}{(2\pi)^{2j+1}} - \frac{\pi}{2} +
    \mathrm{Si}(2\pi)\right).$$ -/
theorem sinFractionalMoment_odd (n : ℕ) :
    sinFractionalMoment (2 * n + 1) =
      (-1 : ℝ) ^ n * (2 * Real.pi) ^ (2 * n + 2) / ((2 * n + 2).factorial : ℝ) *
        ((∑ j ∈ Finset.range (n + 1),
          (-1 : ℝ) ^ j * ((2 * j).factorial : ℝ) / (2 * Real.pi) ^ (2 * j + 1)) -
          Real.pi / 2 + Real.sineIntegral (2 * Real.pi)) := by
  rw [sinFractionalMoment_def, fractionalMoment_eq_of_contDiff (2 * n + 1) (by fun_prop)]
  have hpi : 2 * Real.pi ≠ 0 := by positivity
  have hsum_even_odd :
      (∑ j ∈ Finset.range (2 * n + 1 + 1),
        ((2 * n + 1 - j).factorial : ℝ) *
          (iteratedDeriv j (fun y : ℝ ↦ Real.sin (2 * Real.pi * y)) 0 * alphaSeq (2 * n + 1 - j) -
            iteratedDeriv j (fun y : ℝ ↦ Real.sin (2 * Real.pi * y)) 1 *
              (alphaSeq (2 * n + 1 - j) - 1))) =
      ∑ r ∈ Finset.range (n + 1),
        ((2 * n + 1 - (2 * r + 1)).factorial : ℝ) *
          ((-1 : ℝ) ^ r * (2 * Real.pi) ^ (2 * r + 1)) := by
    rw [show 2 * n + 1 + 1 = 2 * n + 2 by omega, sum_range_two_mul_add_two]
    have h0 : ∑ r ∈ Finset.range (n + 1),
        ((2 * n + 1 - 2 * r).factorial : ℝ) *
          (iteratedDeriv (2 * r) (fun y : ℝ ↦ Real.sin (2 * Real.pi * y)) 0 *
              alphaSeq (2 * n + 1 - 2 * r) -
            iteratedDeriv (2 * r) (fun y : ℝ ↦ Real.sin (2 * Real.pi * y)) 1 *
              (alphaSeq (2 * n + 1 - 2 * r) - 1)) = 0 := by
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      rw [iteratedDeriv_sin_two_pi_even, iteratedDeriv_sin_two_pi_even, sin_two_pi_one]
      simp
    have h1 : ∑ r ∈ Finset.range (n + 1),
        ((2 * n + 1 - (2 * r + 1)).factorial : ℝ) *
          (iteratedDeriv (2 * r + 1) (fun y : ℝ ↦ Real.sin (2 * Real.pi * y)) 0 *
              alphaSeq (2 * n + 1 - (2 * r + 1)) -
            iteratedDeriv (2 * r + 1) (fun y : ℝ ↦ Real.sin (2 * Real.pi * y)) 1 *
              (alphaSeq (2 * n + 1 - (2 * r + 1)) - 1)) =
        ∑ r ∈ Finset.range (n + 1),
          ((2 * n + 1 - (2 * r + 1)).factorial : ℝ) *
            ((-1 : ℝ) ^ r * (2 * Real.pi) ^ (2 * r + 1)) := by
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [iteratedDeriv_sin_two_pi_odd, iteratedDeriv_sin_two_pi_odd, cos_two_pi_one]
      simp only [mul_zero, Real.cos_zero, mul_one]
      ring
    rw [h0, h1, zero_add]
  have hrefl : (∑ r ∈ Finset.range (n + 1),
      ((2 * n + 1 - (2 * r + 1)).factorial : ℝ) * ((-1 : ℝ) ^ r * (2 * Real.pi) ^ (2 * r + 1))) =
      (-1 : ℝ) ^ n * (2 * Real.pi) ^ (2 * n + 2) *
        ∑ j ∈ Finset.range (n + 1),
          (-1 : ℝ) ^ j * ((2 * j).factorial : ℝ) / (2 * Real.pi) ^ (2 * j + 1) := by
    rw [← Finset.sum_range_reflect _ (n + 1), Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    have hidx : 2 * n + 1 - (2 * (n + 1 - 1 - j) + 1) = 2 * j := by omega
    have hpow_exp : 2 * (n + 1 - 1 - j) + 1 + (2 * j + 1) = 2 * n + 2 := by omega
    have hsign_exp : n + j + (n + 1 - 1 - j) = 2 * n := by omega
    rw [hidx, neg_one_pow_reflect hsign_exp,
      show (2 * Real.pi) ^ (2 * n + 2) =
        (2 * Real.pi) ^ (2 * (n + 1 - 1 - j) + 1) * (2 * Real.pi) ^ (2 * j + 1) by
        rw [← pow_add, hpow_exp]]
    field_simp [pow_ne_zero (2 * j + 1) hpi]
  have hint : (∫ x in (0 : ℝ)..1,
      iteratedDeriv (2 * n + 1 + 2) (fun y : ℝ ↦ Real.sin (2 * Real.pi * y)) x *
        Real.log (Real.Gamma (x + 1))) =
      (-1 : ℝ) ^ n * (2 * Real.pi) ^ (2 * n + 2) *
        (-Real.pi / 2 + Real.sineIntegral (2 * Real.pi)) := by
    have hderiv_eq : ∀ x : ℝ,
        iteratedDeriv (2 * n + 1 + 2) (fun y : ℝ ↦ Real.sin (2 * Real.pi * y)) x *
            Real.log (Real.Gamma (x + 1)) =
          ((-1 : ℝ) ^ (n + 1) * (2 * Real.pi) ^ (2 * n + 3)) *
            (Real.cos (2 * Real.pi * x) * Real.log (Real.Gamma (x + 1))) := by
      intro x
      rw [show 2 * n + 1 + 2 = 2 * (n + 1) + 1 by omega, iteratedDeriv_sin_two_pi_odd]
      ring
    simp_rw [hderiv_eq]
    rw [intervalIntegral.integral_const_mul, integral_cos_two_pi_mul_log_Gamma_add_one,
      pow_succ (-1 : ℝ) n, pow_succ (2 * Real.pi) (2 * n + 2)]
    field_simp [hpi]; ring
  rw [hsum_even_odd, hrefl, hint, show 2 * n + 1 + 1 = 2 * n + 2 by omega, div_eq_mul_inv]
  ring

/-- Closed form for even-index cosine fractional moments $\mathcal{C}_{2n}$ ($n \in \mathbb{N}$):
$$\mathcal{C}_{2n} = \frac{(-1)^n(2\pi)^{2n+1}}{(2n+1)!}
  \left(\sum_{j=0}^{n}\frac{(-1)^j(2j)!}{(2\pi)^{2j+1}} - \frac{\pi}{2} +
    \mathrm{Si}(2\pi)\right).$$ -/
theorem cosFractionalMoment_even (n : ℕ) :
    cosFractionalMoment (2 * n) =
      (-1 : ℝ) ^ n * (2 * Real.pi) ^ (2 * n + 1) / ((2 * n + 1).factorial : ℝ) *
        ((∑ j ∈ Finset.range (n + 1),
          (-1 : ℝ) ^ j * ((2 * j).factorial : ℝ) / (2 * Real.pi) ^ (2 * j + 1)) -
          Real.pi / 2 + Real.sineIntegral (2 * Real.pi)) := by
  rw [cosFractionalMoment_def, fractionalMoment_eq_of_contDiff (2 * n) (by fun_prop)]
  have hpi : 2 * Real.pi ≠ 0 := by positivity
  have hsum_even_odd :
      (∑ j ∈ Finset.range (2 * n + 1),
        ((2 * n - j).factorial : ℝ) *
          (iteratedDeriv j (fun y : ℝ ↦ Real.cos (2 * Real.pi * y)) 0 * alphaSeq (2 * n - j) -
            iteratedDeriv j (fun y : ℝ ↦ Real.cos (2 * Real.pi * y)) 1 *
              (alphaSeq (2 * n - j) - 1))) =
      ∑ r ∈ Finset.range (n + 1),
        ((2 * n - 2 * r).factorial : ℝ) *
          ((-1 : ℝ) ^ r * (2 * Real.pi) ^ (2 * r)) := by
    rw [sum_range_two_mul_add_one]
    have h0 : ∑ r ∈ Finset.range (n + 1),
        ((2 * n - 2 * r).factorial : ℝ) *
          (iteratedDeriv (2 * r) (fun y : ℝ ↦ Real.cos (2 * Real.pi * y)) 0 *
              alphaSeq (2 * n - 2 * r) -
            iteratedDeriv (2 * r) (fun y : ℝ ↦ Real.cos (2 * Real.pi * y)) 1 *
              (alphaSeq (2 * n - 2 * r) - 1)) =
        ∑ r ∈ Finset.range (n + 1),
          ((2 * n - 2 * r).factorial : ℝ) *
            ((-1 : ℝ) ^ r * (2 * Real.pi) ^ (2 * r)) := by
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [iteratedDeriv_cos_two_pi_even, iteratedDeriv_cos_two_pi_even, cos_two_pi_one]
      simp only [mul_zero, Real.cos_zero, mul_one]
      ring
    have h1 : ∑ r ∈ Finset.range n,
        ((2 * n - (2 * r + 1)).factorial : ℝ) *
          (iteratedDeriv (2 * r + 1) (fun y : ℝ ↦ Real.cos (2 * Real.pi * y)) 0 *
              alphaSeq (2 * n - (2 * r + 1)) -
            iteratedDeriv (2 * r + 1) (fun y : ℝ ↦ Real.cos (2 * Real.pi * y)) 1 *
              (alphaSeq (2 * n - (2 * r + 1)) - 1)) = 0 := by
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      rw [iteratedDeriv_cos_two_pi_odd, iteratedDeriv_cos_two_pi_odd, sin_two_pi_one]
      simp
    rw [h0, h1, add_zero]
  have hrefl : (∑ r ∈ Finset.range (n + 1),
      ((2 * n - 2 * r).factorial : ℝ) * ((-1 : ℝ) ^ r * (2 * Real.pi) ^ (2 * r))) =
      (-1 : ℝ) ^ n * (2 * Real.pi) ^ (2 * n + 1) *
        ∑ j ∈ Finset.range (n + 1),
          (-1 : ℝ) ^ j * ((2 * j).factorial : ℝ) / (2 * Real.pi) ^ (2 * j + 1) := by
    rw [← Finset.sum_range_reflect _ (n + 1), Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    have hidx : 2 * n - 2 * (n + 1 - 1 - j) = 2 * j := by omega
    have hpow_exp : 2 * (n + 1 - 1 - j) + (2 * j + 1) = 2 * n + 1 := by omega
    have hsign_exp : n + j + (n + 1 - 1 - j) = 2 * n := by omega
    rw [hidx, neg_one_pow_reflect hsign_exp,
      show (2 * Real.pi) ^ (2 * n + 1) =
        (2 * Real.pi) ^ (2 * (n + 1 - 1 - j)) * (2 * Real.pi) ^ (2 * j + 1) by
        rw [← pow_add, hpow_exp]]
    field_simp [pow_ne_zero (2 * j + 1) hpi]
  have hint : (∫ x in (0 : ℝ)..1,
      iteratedDeriv (2 * n + 2) (fun y : ℝ ↦ Real.cos (2 * Real.pi * y)) x *
        Real.log (Real.Gamma (x + 1))) =
      (-1 : ℝ) ^ n * (2 * Real.pi) ^ (2 * n + 1) *
        (-Real.pi / 2 + Real.sineIntegral (2 * Real.pi)) := by
    have hderiv_eq : ∀ x : ℝ,
        iteratedDeriv (2 * n + 2) (fun y : ℝ ↦ Real.cos (2 * Real.pi * y)) x *
            Real.log (Real.Gamma (x + 1)) =
          ((-1 : ℝ) ^ (n + 1) * (2 * Real.pi) ^ (2 * n + 2)) *
            (Real.cos (2 * Real.pi * x) * Real.log (Real.Gamma (x + 1))) := by
      intro x
      rw [show 2 * n + 2 = 2 * (n + 1) by omega, iteratedDeriv_cos_two_pi_even]
      ring
    simp_rw [hderiv_eq]
    rw [intervalIntegral.integral_const_mul, integral_cos_two_pi_mul_log_Gamma_add_one,
      pow_succ (-1 : ℝ) n, pow_succ (2 * Real.pi) (2 * n + 1)]
    field_simp [hpi]; ring
  rw [hsum_even_odd, hrefl, hint, div_eq_mul_inv]
  ring

/-- Closed form for odd-index cosine fractional moments $\mathcal{C}_{2n+1}$ ($n \in \mathbb{N}$):
$$\mathcal{C}_{2n+1} = \frac{(-1)^n(2\pi)^{2n+2}}{(2n+2)!}
  \left(\sum_{j=0}^{n}\frac{(-1)^j(2j+1)!}{(2\pi)^{2j+2}} + \mathrm{Ci}(2\pi)\right).$$ -/
theorem cosFractionalMoment_odd (n : ℕ) :
    cosFractionalMoment (2 * n + 1) =
      (-1 : ℝ) ^ n * (2 * Real.pi) ^ (2 * n + 2) / ((2 * n + 2).factorial : ℝ) *
        ((∑ j ∈ Finset.range (n + 1),
          (-1 : ℝ) ^ j * ((2 * j + 1).factorial : ℝ) / (2 * Real.pi) ^ (2 * j + 2)) +
          Real.cosineIntegral (2 * Real.pi)) := by
  rw [cosFractionalMoment_def, fractionalMoment_eq_of_contDiff (2 * n + 1) (by fun_prop)]
  have hpi : 2 * Real.pi ≠ 0 := by positivity
  have hsum_even_odd :
      (∑ j ∈ Finset.range (2 * n + 1 + 1),
        ((2 * n + 1 - j).factorial : ℝ) *
          (iteratedDeriv j (fun y : ℝ ↦ Real.cos (2 * Real.pi * y)) 0 * alphaSeq (2 * n + 1 - j) -
            iteratedDeriv j (fun y : ℝ ↦ Real.cos (2 * Real.pi * y)) 1 *
              (alphaSeq (2 * n + 1 - j) - 1))) =
      ∑ r ∈ Finset.range (n + 1),
        ((2 * n + 1 - 2 * r).factorial : ℝ) *
          ((-1 : ℝ) ^ r * (2 * Real.pi) ^ (2 * r)) := by
    rw [show 2 * n + 1 + 1 = 2 * n + 2 by omega, sum_range_two_mul_add_two]
    have h0 : ∑ r ∈ Finset.range (n + 1),
        ((2 * n + 1 - 2 * r).factorial : ℝ) *
          (iteratedDeriv (2 * r) (fun y : ℝ ↦ Real.cos (2 * Real.pi * y)) 0 *
              alphaSeq (2 * n + 1 - 2 * r) -
            iteratedDeriv (2 * r) (fun y : ℝ ↦ Real.cos (2 * Real.pi * y)) 1 *
              (alphaSeq (2 * n + 1 - 2 * r) - 1)) =
        ∑ r ∈ Finset.range (n + 1),
          ((2 * n + 1 - 2 * r).factorial : ℝ) *
            ((-1 : ℝ) ^ r * (2 * Real.pi) ^ (2 * r)) := by
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [iteratedDeriv_cos_two_pi_even, iteratedDeriv_cos_two_pi_even, cos_two_pi_one]
      simp only [mul_zero, Real.cos_zero, mul_one]
      ring
    have h1 : ∑ r ∈ Finset.range (n + 1),
        ((2 * n + 1 - (2 * r + 1)).factorial : ℝ) *
          (iteratedDeriv (2 * r + 1) (fun y : ℝ ↦ Real.cos (2 * Real.pi * y)) 0 *
              alphaSeq (2 * n + 1 - (2 * r + 1)) -
            iteratedDeriv (2 * r + 1) (fun y : ℝ ↦ Real.cos (2 * Real.pi * y)) 1 *
              (alphaSeq (2 * n + 1 - (2 * r + 1)) - 1)) = 0 := by
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      rw [iteratedDeriv_cos_two_pi_odd, iteratedDeriv_cos_two_pi_odd, sin_two_pi_one]
      simp
    rw [h0, h1, add_zero]
  have hrefl : (∑ r ∈ Finset.range (n + 1),
      ((2 * n + 1 - 2 * r).factorial : ℝ) * ((-1 : ℝ) ^ r * (2 * Real.pi) ^ (2 * r))) =
      (-1 : ℝ) ^ n * (2 * Real.pi) ^ (2 * n + 2) *
        ∑ j ∈ Finset.range (n + 1),
          (-1 : ℝ) ^ j * ((2 * j + 1).factorial : ℝ) / (2 * Real.pi) ^ (2 * j + 2) := by
    rw [← Finset.sum_range_reflect _ (n + 1), Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    have hidx : 2 * n + 1 - 2 * (n + 1 - 1 - j) = 2 * j + 1 := by omega
    have hpow_exp : 2 * (n + 1 - 1 - j) + (2 * j + 2) = 2 * n + 2 := by omega
    have hsign_exp : n + j + (n + 1 - 1 - j) = 2 * n := by omega
    rw [hidx, neg_one_pow_reflect hsign_exp,
      show (2 * Real.pi) ^ (2 * n + 2) =
        (2 * Real.pi) ^ (2 * (n + 1 - 1 - j)) * (2 * Real.pi) ^ (2 * j + 2) by
        rw [← pow_add, hpow_exp]]
    field_simp [pow_ne_zero (2 * j + 2) hpi]
  have hint : (∫ x in (0 : ℝ)..1,
      iteratedDeriv (2 * n + 1 + 2) (fun y : ℝ ↦ Real.cos (2 * Real.pi * y)) x *
        Real.log (Real.Gamma (x + 1))) =
      (-1 : ℝ) ^ n * (2 * Real.pi) ^ (2 * n + 2) * Real.cosineIntegral (2 * Real.pi) := by
    have hderiv_eq : ∀ x : ℝ,
        iteratedDeriv (2 * n + 1 + 2) (fun y : ℝ ↦ Real.cos (2 * Real.pi * y)) x *
            Real.log (Real.Gamma (x + 1)) =
          ((-1 : ℝ) ^ (n + 2) * (2 * Real.pi) ^ (2 * n + 3)) *
            (Real.sin (2 * Real.pi * x) * Real.log (Real.Gamma (x + 1))) := by
      intro x
      rw [show 2 * n + 1 + 2 = 2 * (n + 1) + 1 by omega, iteratedDeriv_cos_two_pi_odd]
      ring
    simp_rw [hderiv_eq]
    rw [intervalIntegral.integral_const_mul, integral_sin_two_pi_mul_log_Gamma_add_one,
      show (-1 : ℝ) ^ (n + 2) = (-1 : ℝ) ^ n by rw [pow_add]; norm_num,
      pow_succ (2 * Real.pi) (2 * n + 2)]
    field_simp [hpi]
  rw [hsum_even_odd, hrefl, hint, show 2 * n + 1 + 1 = 2 * n + 2 by omega, div_eq_mul_inv]
  ring

end Papers.arxiv_2110_11643
