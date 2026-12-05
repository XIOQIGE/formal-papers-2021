module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryan Kohl, Eduardo Corona, Vani Cheruvu,
   Shravan Veerapaneni, "Fast and accurate solvers for simulating Janus particle suspensions in
   Stokes flow", arXiv:2104.14068 (v1), https://arxiv.org/abs/2104.14068. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_14068.LayerEigenvalues

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Exact `λ = 0` Radial Eigenvalues and Radial Jump Relations at `r = 1`

Derives exact `λ = 0` radial eigenvalues (`slRad_zero_*`, `dlRad_zero_*`), uniform kernel
difference bounds (`abs_slRadialKernel_sub_zero_le`, `abs_dlRadialKernel_sub_zero_le`,
`abs_dlDiffDerivKernel_le`), and dominated-convergence radial jump limits at `r = 1`
(`[slRad] = 0`, `[dlRad] = 1`, `[deriv (slRad)] = -1`, `[deriv (dlRad)] = 0`).

## Source correspondence

* `Appendix.tex` (``, ``, lines 35–122):
  jump conditions at `r = 1` for `slRad`, `dlRad`, and their radial derivatives.
-/

public section

noncomputable section

namespace Papers.arxiv_2104_14068

open Filter InnerProductSpace MeasureTheory Metric Set TauCeti
open scoped ContDiff Real RealInnerProductSpace Topology

/-! ### Exact `λ = 0` Radial Values and Jumps -/

section ZeroLambda

private lemma quad_pos_of_lt_one {r t : ℝ} (hr : 0 ≤ r) (hr1 : r < 1)
    (ht : t ∈ Set.Icc (-1 : ℝ) 1) : 0 < 1 - 2 * r * t + r ^ 2 := by
  have hid : 1 - 2 * r * t + r ^ 2 = (r - 1) ^ 2 + 2 * r * (1 - t) := by ring
  have h1 : 0 < (r - 1) ^ 2 := sq_pos_of_ne_zero (by linarith)
  have h2 : 0 ≤ 2 * r * (1 - t) := by nlinarith [ht.2]
  linarith

private lemma quad_ge_one_sub {r t : ℝ} (hr : 1 / 2 ≤ r) (ht : t ≤ 1) :
    1 - t ≤ 1 - 2 * r * t + r ^ 2 := by
  have hid : 1 - 2 * r * t + r ^ 2 = (r - 1) ^ 2 + 2 * r * (1 - t) := by ring
  have h1 : 0 ≤ (r - 1) ^ 2 := sq_nonneg _
  have h2 : 1 - t ≤ 2 * r * (1 - t) := by nlinarith
  linarith

private lemma quad_pos_of_ge_half_lt_one {r t : ℝ} (hr : 1 / 2 ≤ r) (ht : t < 1) :
    0 < 1 - 2 * r * t + r ^ 2 :=
  lt_of_lt_of_le (sub_pos.mpr ht) (quad_ge_one_sub hr ht.le)

private lemma intervalIntegrable_inv_sqrt_one_sub :
    IntervalIntegrable (fun t : ℝ ↦ (Real.sqrt (1 - t))⁻¹) volume (-1) 1 := by
  have h2 : IntervalIntegrable (fun t : ℝ ↦ (1 - t) ^ (-(1 / 2 : ℝ))) volume (-1) 1 := by
    have hcomp := ((intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := 2)
      (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ))).comp_sub_left 1).symm
    rwa [show (1 : ℝ) - 2 = -1 by norm_num, sub_zero] at hcomp
  refine h2.congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
  rw [uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at ht
  rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (sub_nonneg.mpr ht.2)]

private lemma ae_Ioo_of_Ioc :
    ∀ᵐ t ∂(volume.restrict (Set.Ioc (-1 : ℝ) 1)), t ∈ Set.Ioo (-1 : ℝ) 1 := by
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  exact ae_restrict_mem measurableSet_Ioo

private lemma ae_ne_one : ∀ᵐ t : ℝ ∂volume, t ≠ 1 := by
  rw [ae_iff]
  simp

private lemma tendsto_nhds_of_nhdsGT_nhdsLT {f : ℝ → ℝ} {a L : ℝ}
    (hGT : Tendsto f (𝓝[>] a) (𝓝 L)) (hLT : Tendsto f (𝓝[<] a) (𝓝 L))
    (ha : f a = L) : Tendsto f (𝓝 a) (𝓝 L) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ₁, hδ₁, h1⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (hGT (Metric.ball_mem_nhds L hε))
  obtain ⟨δ₂, hδ₂, h2⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp
    (hLT (Metric.ball_mem_nhds L hε))
  refine Metric.eventually_nhds_iff.mpr
    ⟨min (δ₁ - a) (a - δ₂), lt_min (sub_pos.mpr hδ₁) (sub_pos.mpr hδ₂), fun x hx ↦ ?_⟩
  rw [Real.dist_eq] at hx ⊢
  rcases lt_trichotomy x a with hlt | rfl | hgt
  · exact h2 ⟨by linarith [min_le_right (δ₁ - a) (a - δ₂), (abs_lt.mp hx).1], hlt⟩
  · simpa [ha] using hε
  · exact h1 ⟨hgt, by linarith [min_le_left (δ₁ - a) (a - δ₂), (abs_lt.mp hx).2]⟩

/-- Exact `λ = 0` interior radial eigenvalue `slRad n 0 r = r^n / (2n + 1)` for `0 ≤ r < 1`. -/
theorem slRad_zero_lt_one (n : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    slRad n 0 r = r ^ n / (2 * (n : ℝ) + 1) := by
  have habs : |r| < 1 := abs_lt.mpr ⟨by linarith, hr1⟩
  have hgen := MvPolynomial.integral_legendre_inv_sqrt_gen n habs
  have hfun : (fun t : ℝ ↦ (Polynomial.legendre n).eval t * slRadialKernel 0 r t) =
      fun t ↦ (4 * Real.pi)⁻¹ *
        ((Polynomial.legendre n).eval t / Real.sqrt (1 - 2 * r * t + r ^ 2)) := by
    ext t
    rw [slRadialKernel_def, neg_zero, zero_mul, Real.exp_zero]
    ring
  rw [slRad_def, MvPolynomial.funkHeckeEigenvalue_def, hfun,
    intervalIntegral.integral_const_mul, hgen]
  field_simp [Real.pi_ne_zero]
  ring

/-- Exact `λ = 0` exterior radial eigenvalue `slRad n 0 r = r⁻¹^(n+1) / (2n + 1)` for `1 < r`. -/
theorem slRad_zero_gt_one (n : ℕ) {r : ℝ} (hr1 : 1 < r) :
    slRad n 0 r = r⁻¹ ^ (n + 1) / (2 * (n : ℝ) + 1) := by
  have hr0 : 0 < r := zero_lt_one.trans hr1
  have hfun : (fun t : ℝ ↦ (Polynomial.legendre n).eval t * slRadialKernel 0 r t) =
      fun t ↦ r⁻¹ * ((Polynomial.legendre n).eval t * slRadialKernel 0 r⁻¹ t) := by
    ext t
    have hq : 1 - 2 * r * t + r ^ 2 = r ^ 2 * (1 - 2 * r⁻¹ * t + r⁻¹ ^ 2) := by
      field_simp [hr0.ne']; ring
    have hsq : Real.sqrt (1 - 2 * r * t + r ^ 2) =
        r * Real.sqrt (1 - 2 * r⁻¹ * t + r⁻¹ ^ 2) := by
      rw [hq, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr0.le]
    rw [slRadialKernel_def, slRadialKernel_def, hsq]
    simp only [neg_zero, zero_mul, Real.exp_zero]
    field_simp [hr0.ne']
  rw [slRad_def, MvPolynomial.funkHeckeEigenvalue_def, hfun,
    intervalIntegral.integral_const_mul, mul_left_comm (2 * Real.pi) r⁻¹,
    ← MvPolynomial.funkHeckeEigenvalue_def, ← slRad_def,
    slRad_zero_lt_one n (inv_nonneg.mpr hr0.le) (inv_lt_one_of_one_lt₀ hr1), pow_succ']
  ring

/-- Exact `λ = 0` surface radial eigenvalue `slRad n 0 1 = 1 / (2n + 1)`. -/
theorem slRad_zero_one (n : ℕ) : slRad n 0 1 = 1 / (2 * (n : ℝ) + 1) := by
  have hfk := MvPolynomial.funkHeckeEigenvalue_inv_sqrt_two_sub n
  have hfun : (fun t : ℝ ↦ (Polynomial.legendre n).eval t * slRadialKernel 0 1 t) =
      fun t ↦ (4 * Real.pi)⁻¹ *
        ((Polynomial.legendre n).eval t * (Real.sqrt (2 * (1 - t)))⁻¹) := by
    ext t
    rw [slRadialKernel_def, neg_zero, zero_mul, Real.exp_zero,
      show 1 - 2 * 1 * t + (1 : ℝ) ^ 2 = 2 * (1 - t) by ring]
    ring
  rw [slRad_def, MvPolynomial.funkHeckeEigenvalue_def, hfun,
    intervalIntegral.integral_const_mul]
  rw [MvPolynomial.funkHeckeEigenvalue_def] at hfk
  have hfk' : ∫ t in (-1 : ℝ)..1, (Polynomial.legendre n).eval t *
      (Real.sqrt (2 * (1 - t)))⁻¹ = 2 / (2 * (n : ℝ) + 1) := by
    field_simp [Real.pi_ne_zero] at hfk ⊢; linarith
  rw [hfk']
  field_simp [Real.pi_ne_zero]
  ring

/-- Continuity of `slRad n 0` at `r = 1`. -/
theorem tendsto_slRad_zero_nhds (n : ℕ) :
    Tendsto (slRad n 0) (𝓝 1) (𝓝 (slRad n 0 1)) := by
  have hGT : Tendsto (slRad n 0) (𝓝[>] 1) (𝓝 (slRad n 0 1)) := by
    rw [slRad_zero_one]
    have hlim : Tendsto (fun r : ℝ ↦ r⁻¹ ^ (n + 1) / (2 * (n : ℝ) + 1)) (𝓝[>] 1)
        (𝓝 (1 / (2 * (n : ℝ) + 1))) := by
      have hi : Tendsto (fun r : ℝ ↦ r⁻¹) (𝓝[>] (1 : ℝ)) (𝓝 (1 : ℝ)⁻¹) :=
        (continuousAt_inv₀ one_ne_zero).tendsto.mono_left nhdsWithin_le_nhds
      simpa using ((hi.pow (n + 1)).div_const (2 * (n : ℝ) + 1))
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r (hr : 1 < r)
    exact (slRad_zero_gt_one n hr).symm
  have hLT : Tendsto (slRad n 0) (𝓝[<] 1) (𝓝 (slRad n 0 1)) := by
    rw [slRad_zero_one]
    have hlim : Tendsto (fun r : ℝ ↦ r ^ n / (2 * (n : ℝ) + 1)) (𝓝[<] 1)
        (𝓝 (1 / (2 * (n : ℝ) + 1))) := by
      have h0 : Tendsto (fun r : ℝ ↦ r ^ n / (2 * (n : ℝ) + 1)) (𝓝 (1 : ℝ))
          (𝓝 ((1 : ℝ) ^ n / (2 * (n : ℝ) + 1))) :=
        ((continuous_pow n).continuousAt.tendsto).div_const (2 * (n : ℝ) + 1)
      rw [one_pow] at h0
      exact h0.mono_left nhdsWithin_le_nhds
    refine hlim.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
    exact (slRad_zero_lt_one n hr.1.le hr.2).symm
  exact tendsto_nhds_of_nhdsGT_nhdsLT hGT hLT rfl

/-- Exact `λ = 0` interior double-layer eigenvalue `dlRad n 0 r = -(n+1) r^n / (2n + 1)`. -/
theorem dlRad_zero_lt_one (n : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    dlRad n 0 r = -(((n : ℝ) + 1) * r ^ n / (2 * (n : ℝ) + 1)) := by
  have habs : |r| < 1 := abs_lt.mpr ⟨by linarith, hr1⟩
  have hgen := MvPolynomial.integral_legendre_outer_inner_kernel n habs
  have hcon : ∫ t in (-1 : ℝ)..1, (Polynomial.legendre n).eval t * dlRadialKernel 0 r t =
      -(4 * Real.pi)⁻¹ * ∫ t in (-1 : ℝ)..1,
        (Polynomial.legendre n).eval t * (1 - r * t) / (1 - 2 * r * t + r ^ 2) ^ ((3 : ℝ) / 2) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at ht
    have hq : 0 < 1 - 2 * r * t + r ^ 2 := quad_pos_of_lt_one hr0 hr1 ht
    have hrpow : (1 - 2 * r * t + r ^ 2) ^ ((3 : ℝ) / 2) =
        Real.sqrt (1 - 2 * r * t + r ^ 2) * (1 - 2 * r * t + r ^ 2) := by
      rw [show (3 : ℝ) / 2 = 1 / 2 + 1 by norm_num, Real.rpow_add hq, Real.rpow_one,
        Real.sqrt_eq_rpow]
    rw [dlRadialKernel_def, hrpow]
    simp only [neg_zero, zero_mul, Real.exp_zero, one_mul, zero_div, zero_add]
    field_simp [Real.pi_ne_zero, hq.ne', (Real.sqrt_pos.mpr hq).ne']
    ring
  rw [dlRad_def, MvPolynomial.funkHeckeEigenvalue_def, hcon, hgen]
  field_simp [Real.pi_ne_zero]
  ring

/-- Exact `λ = 0` exterior double-layer eigenvalue `dlRad n 0 r = n r⁻¹^(n+1) / (2n + 1)`. -/
theorem dlRad_zero_gt_one (n : ℕ) {r : ℝ} (hr1 : 1 < r) :
    dlRad n 0 r = (n : ℝ) * r⁻¹ ^ (n + 1) / (2 * (n : ℝ) + 1) := by
  have hr0 : 0 < r := zero_lt_one.trans hr1
  have hs_abs : |r⁻¹| < 1 := abs_lt.mpr ⟨by linarith [inv_pos.mpr hr0], inv_lt_one_of_one_lt₀ hr1⟩
  have hgen := MvPolynomial.integral_legendre_inner_outer_kernel n hs_abs
  have hcon : ∫ t in (-1 : ℝ)..1, (Polynomial.legendre n).eval t * dlRadialKernel 0 r t =
      -(4 * Real.pi * r ^ 2)⁻¹ * ∫ t in (-1 : ℝ)..1,
        (Polynomial.legendre n).eval t * (r⁻¹ - t) /
          (1 - 2 * r⁻¹ * t + r⁻¹ ^ 2) ^ ((3 : ℝ) / 2) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at ht
    have hq : 0 < 1 - 2 * r⁻¹ * t + r⁻¹ ^ 2 :=
      quad_pos_of_lt_one (inv_nonneg.mpr hr0.le) (inv_lt_one_of_one_lt₀ hr1) ht
    have hqr : 1 - 2 * r * t + r ^ 2 = r ^ 2 * (1 - 2 * r⁻¹ * t + r⁻¹ ^ 2) := by
      field_simp [hr0.ne']; ring
    have hsq : Real.sqrt (1 - 2 * r * t + r ^ 2) =
        r * Real.sqrt (1 - 2 * r⁻¹ * t + r⁻¹ ^ 2) := by
      rw [hqr, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr0.le]
    have hrpow : (1 - 2 * r⁻¹ * t + r⁻¹ ^ 2) ^ ((3 : ℝ) / 2) =
        Real.sqrt (1 - 2 * r⁻¹ * t + r⁻¹ ^ 2) * (1 - 2 * r⁻¹ * t + r⁻¹ ^ 2) := by
      rw [show (3 : ℝ) / 2 = 1 / 2 + 1 by norm_num, Real.rpow_add hq, Real.rpow_one,
        Real.sqrt_eq_rpow]
    rw [dlRadialKernel_def, hsq, hqr, hrpow]
    simp only [neg_zero, zero_mul, Real.exp_zero, one_mul, zero_div, zero_add]
    field_simp [Real.pi_ne_zero, hr0.ne', hq.ne', (Real.sqrt_pos.mpr hq).ne']
    ring
  rw [dlRad_def, MvPolynomial.funkHeckeEigenvalue_def, hcon, hgen]
  rcases n with _ | m
  · simp
  · simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    have hpow : r⁻¹ ^ (m + 1 + 1) = r⁻¹ ^ m * r⁻¹ ^ 2 := by ring
    rw [hpow]
    push_cast
    field_simp [Real.pi_ne_zero, hr0.ne']
    ring

/-- Exact `λ = 0` surface double-layer eigenvalue `dlRad n 0 1 = -1 / (2 * (2n + 1))`. -/
theorem dlRad_zero_one (n : ℕ) : dlRad n 0 1 = -1 / (2 * (2 * (n : ℝ) + 1)) := by
  have hfk := MvPolynomial.funkHeckeEigenvalue_inv_sqrt_two_sub n
  rw [MvPolynomial.funkHeckeEigenvalue_def] at hfk
  have hfk' : ∫ t in (-1 : ℝ)..1, (Polynomial.legendre n).eval t *
      (Real.sqrt (2 * (1 - t)))⁻¹ = 2 / (2 * (n : ℝ) + 1) := by
    field_simp [Real.pi_ne_zero] at hfk ⊢; linarith
  have hcon : ∫ t in (-1 : ℝ)..1, (Polynomial.legendre n).eval t * dlRadialKernel 0 1 t =
      -(8 * Real.pi)⁻¹ * ∫ t in (-1 : ℝ)..1,
        (Polynomial.legendre n).eval t * (Real.sqrt (2 * (1 - t)))⁻¹ := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [ae_ne_one] with t ht1 hmem
    rw [uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hmem
    have hlt : t < 1 := lt_of_le_of_ne hmem.2 ht1
    have hpos : 0 < 2 * (1 - t) := by linarith
    have hsq : Real.sqrt (2 * (1 - t)) * Real.sqrt (2 * (1 - t)) = 2 * (1 - t) :=
      Real.mul_self_sqrt hpos.le
    rw [dlRadialKernel_def, show 1 - 2 * 1 * t + (1 : ℝ) ^ 2 = 2 * (1 - t) by ring]
    simp only [neg_zero, zero_mul, Real.exp_zero, one_mul, zero_div, zero_add]
    field_simp [Real.pi_ne_zero, hpos.ne', (Real.sqrt_pos.mpr hpos).ne']
    ring
  rw [dlRad_def, MvPolynomial.funkHeckeEigenvalue_def, hcon, hfk']
  field_simp [Real.pi_ne_zero]
  ring

/-- Exterior jump limit of `dlRad n 0` at `r → 1⁺`. -/
theorem tendsto_dlRad_zero_nhdsGT (n : ℕ) :
    Tendsto (dlRad n 0) (𝓝[>] 1) (𝓝 (dlRad n 0 1 + 1 / 2)) := by
  have hval : dlRad n 0 1 + 1 / 2 = (n : ℝ) / (2 * (n : ℝ) + 1) := by
    rw [dlRad_zero_one]
    field_simp [show (2 * (n : ℝ) + 1) ≠ 0 by positivity]
    ring
  rw [hval]
  have hlim : Tendsto (fun r : ℝ ↦ (n : ℝ) * r⁻¹ ^ (n + 1) / (2 * (n : ℝ) + 1)) (𝓝[>] 1)
      (𝓝 ((n : ℝ) / (2 * (n : ℝ) + 1))) := by
    have hi : Tendsto (fun r : ℝ ↦ r⁻¹) (𝓝[>] (1 : ℝ)) (𝓝 (1 : ℝ)⁻¹) :=
      (continuousAt_inv₀ one_ne_zero).tendsto.mono_left nhdsWithin_le_nhds
    simpa using (((hi.pow (n + 1)).const_mul (n : ℝ)).div_const (2 * (n : ℝ) + 1))
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r (hr : 1 < r)
  exact (dlRad_zero_gt_one n hr).symm

/-- Interior jump limit of `dlRad n 0` at `r → 1⁻`. -/
theorem tendsto_dlRad_zero_nhdsLT (n : ℕ) :
    Tendsto (dlRad n 0) (𝓝[<] 1) (𝓝 (dlRad n 0 1 - 1 / 2)) := by
  have hval : dlRad n 0 1 - 1 / 2 = -(((n : ℝ) + 1) / (2 * (n : ℝ) + 1)) := by
    rw [dlRad_zero_one]
    field_simp [show (2 * (n : ℝ) + 1) ≠ 0 by positivity]
    ring
  rw [hval]
  have hlim : Tendsto (fun r : ℝ ↦ -(((n : ℝ) + 1) * r ^ n / (2 * (n : ℝ) + 1))) (𝓝[<] 1)
      (𝓝 (-(((n : ℝ) + 1) / (2 * (n : ℝ) + 1)))) := by
    have h0 : Tendsto (fun r : ℝ ↦ -(((n : ℝ) + 1) * r ^ n / (2 * (n : ℝ) + 1))) (𝓝 (1 : ℝ))
        (𝓝 (-(((n : ℝ) + 1) * (1 : ℝ) ^ n / (2 * (n : ℝ) + 1)))) :=
      ((((continuous_pow n).continuousAt.tendsto).const_mul ((n : ℝ) + 1)).div_const
        (2 * (n : ℝ) + 1)).neg
    rw [one_pow, mul_one] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
  exact (dlRad_zero_lt_one n hr.1.le hr.2).symm

private lemma tendsto_deriv_dlRad_zero_nhdsGT (n : ℕ) :
    Tendsto (deriv (dlRad n 0)) (𝓝[>] 1)
      (𝓝 (-((n : ℝ) * ((n : ℝ) + 1) / (2 * (n : ℝ) + 1)))) := by
  have hev : deriv (dlRad n 0) =ᶠ[𝓝[>] (1 : ℝ)]
      fun r ↦ -((n : ℝ) * ((n : ℝ) + 1) * r⁻¹ ^ (n + 2) / (2 * (n : ℝ) + 1)) := by
    filter_upwards [self_mem_nhdsWithin] with r (hr : 1 < r)
    have hI : (fun x : ℝ ↦ (n : ℝ) * x⁻¹ ^ (n + 1) / (2 * (n : ℝ) + 1)) =ᶠ[𝓝 r] dlRad n 0 := by
      filter_upwards [eventually_gt_nhds hr] with x hx
      exact (dlRad_zero_gt_one n hx).symm
    have hpow : HasDerivAt (fun x : ℝ ↦ x⁻¹ ^ (n + 1))
        (((n + 1 : ℕ) : ℝ) * (r⁻¹) ^ n * (-(r ^ 2)⁻¹)) r :=
      ((hasDerivAt_pow (n + 1) r⁻¹).comp r (hasDerivAt_inv (zero_lt_one.trans hr).ne')).congr_deriv
        (by simp)
    have hd :=
      ((hpow.const_mul (n : ℝ)).div_const (2 * (n : ℝ) + 1)).congr_of_eventuallyEq hI.symm
    rw [hd.deriv]
    have hr0 : r ≠ 0 := (zero_lt_one.trans hr).ne'
    rw [pow_add _ n 2, inv_pow]
    push_cast
    field_simp [hr0]
  have hi : Tendsto (fun r : ℝ ↦ r⁻¹) (𝓝[>] (1 : ℝ)) (𝓝 (1 : ℝ)⁻¹) :=
    (continuousAt_inv₀ one_ne_zero).tendsto.mono_left nhdsWithin_le_nhds
  have hlim : Tendsto (fun r : ℝ ↦ -((n : ℝ) * ((n : ℝ) + 1) * r⁻¹ ^ (n + 2) /
      (2 * (n : ℝ) + 1))) (𝓝[>] 1) (𝓝 (-((n : ℝ) * ((n : ℝ) + 1) / (2 * (n : ℝ) + 1)))) := by
    simpa using ((((hi.pow (n + 2)).const_mul ((n : ℝ) * ((n : ℝ) + 1))).div_const
      (2 * (n : ℝ) + 1)).neg)
  exact hlim.congr' hev.symm

private lemma tendsto_deriv_dlRad_zero_nhdsLT (n : ℕ) :
    Tendsto (deriv (dlRad n 0)) (𝓝[<] 1)
      (𝓝 (-((n : ℝ) * ((n : ℝ) + 1) / (2 * (n : ℝ) + 1)))) := by
  have hev : deriv (dlRad n 0) =ᶠ[𝓝[<] (1 : ℝ)]
      fun r ↦ -((n : ℝ) * ((n : ℝ) + 1) * r ^ (n - 1) / (2 * (n : ℝ) + 1)) := by
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
    have hI : (fun x : ℝ ↦ -(((n : ℝ) + 1) * x ^ n / (2 * (n : ℝ) + 1))) =ᶠ[𝓝 r] dlRad n 0 := by
      filter_upwards [Ioo_mem_nhds hr.1 hr.2] with x hx
      exact (dlRad_zero_lt_one n hx.1.le hx.2).symm
    have hd := ((((hasDerivAt_pow n r).const_mul ((n : ℝ) + 1)).div_const
      (2 * (n : ℝ) + 1)).fun_neg).congr_of_eventuallyEq hI.symm
    rw [hd.deriv]
    rcases n with _ | m
    · simp
    · simp only [Nat.add_sub_cancel]; push_cast; ring
  have hlim : Tendsto (fun r : ℝ ↦ -((n : ℝ) * ((n : ℝ) + 1) * r ^ (n - 1) /
      (2 * (n : ℝ) + 1))) (𝓝[<] 1) (𝓝 (-((n : ℝ) * ((n : ℝ) + 1) / (2 * (n : ℝ) + 1)))) := by
    have h0 : Tendsto (fun r : ℝ ↦ -((n : ℝ) * ((n : ℝ) + 1) * r ^ (n - 1) / (2 * (n : ℝ) + 1)))
        (𝓝 (1 : ℝ)) (𝓝 (-((n : ℝ) * ((n : ℝ) + 1) * (1 : ℝ) ^ (n - 1) / (2 * (n : ℝ) + 1)))) :=
      ((((continuous_pow (n - 1)).continuousAt.tendsto).const_mul
        ((n : ℝ) * ((n : ℝ) + 1))).div_const (2 * (n : ℝ) + 1)).neg
    rw [one_pow, mul_one] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  exact hlim.congr' hev.symm

end ZeroLambda

/-! ### Exponential & Kernel Bounds and Radial Jump Relations for `0 ≤ λ` -/

section RadialJumps

private lemma one_sub_exp_neg_nonneg {u : ℝ} (hu : 0 ≤ u) : 0 ≤ 1 - Real.exp (-u) :=
  sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu))

private lemma one_sub_exp_neg_le (u : ℝ) : 1 - Real.exp (-u) ≤ u := by
  have := Real.add_one_le_exp (-u)
  linarith

private lemma one_sub_exp_neg_mul_one_add_nonneg {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ 1 - Real.exp (-u) * (1 + u) := by
  let f : ℝ → ℝ := fun x ↦ 1 - Real.exp (-x) * (1 + x)
  have hf (x : ℝ) : HasDerivAt f (x * Real.exp (-x)) x := by
    have h1 : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-x)) x := by
      simpa using (hasDerivAt_id x).neg.exp
    have h2 : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 x := (hasDerivAt_id x).const_add (1 : ℝ)
    exact ((hasDerivAt_const x (1 : ℝ)).sub (h1.mul h2)).congr_deriv (by ring)
  have hmono : MonotoneOn f (Set.Ici 0) := monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (fun x _ ↦ (hf x).continuousAt.continuousWithinAt)
    (fun x _ ↦ (hf x).differentiableAt.differentiableWithinAt)
    (fun x hx ↦ by
      rw [(hf x).deriv]
      rw [interior_Ici] at hx
      exact mul_nonneg hx.le (Real.exp_pos _).le)
  have hf0 : f 0 = 0 := by simp [f]
  exact hf0 ▸ hmono (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) hu hu

private lemma one_sub_exp_neg_mul_one_add_le {u : ℝ} (hu : 0 ≤ u) :
    1 - Real.exp (-u) * (1 + u) ≤ u ^ 2 / 2 := by
  let g : ℝ → ℝ := fun x ↦ x ^ 2 / 2 - (1 - Real.exp (-x) * (1 + x))
  have hg (x : ℝ) : HasDerivAt g (x * (1 - Real.exp (-x))) x := by
    have h1 : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-x)) x := by
      simpa using (hasDerivAt_id x).neg.exp
    have h2 : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 x := (hasDerivAt_id x).const_add (1 : ℝ)
    have h3 := (hasDerivAt_const x (1 : ℝ)).sub (h1.mul h2)
    exact (((hasDerivAt_pow 2 x).div_const 2).sub h3).congr_deriv (by ring)
  have hmono : MonotoneOn g (Set.Ici 0) := monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (fun x _ ↦ (hg x).continuousAt.continuousWithinAt)
    (fun x _ ↦ (hg x).differentiableAt.differentiableWithinAt)
    (fun x hx ↦ by
      rw [(hg x).deriv]
      rw [interior_Ici] at hx
      exact mul_nonneg hx.le (one_sub_exp_neg_nonneg hx.le))
  have hle := hmono (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) hu hu
  dsimp only [g] at hle
  norm_num [Real.exp_zero] at hle
  linarith

private lemma abs_mul_sub_one_le_sqrt_quad (r : ℝ) {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    |r * t - 1| ≤ Real.sqrt (1 - 2 * r * t + r ^ 2) := by
  have hid : (r * t - 1) ^ 2 + r ^ 2 * (1 - t ^ 2) = 1 - 2 * r * t + r ^ 2 := by ring
  have h1 : 0 ≤ r ^ 2 * (1 - t ^ 2) := mul_nonneg (sq_nonneg r) (by nlinarith [ht.1, ht.2])
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by linarith)

private lemma abs_sub_le_sqrt_quad (r : ℝ) {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    |r - t| ≤ Real.sqrt (1 - 2 * r * t + r ^ 2) := by
  have hid : (r - t) ^ 2 + (1 - t ^ 2) = 1 - 2 * r * t + r ^ 2 := by ring
  have h1 : 0 ≤ 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by linarith)

private lemma abs_slRadialKernel_sub_zero_le {lam : ℝ} (hlam : 0 ≤ lam) {r t : ℝ}
    (hr : 1 / 2 ≤ r) (ht : t ∈ Set.Ioo (-1 : ℝ) 1) :
    |slRadialKernel lam r t - slRadialKernel 0 r t| ≤ lam / (4 * Real.pi) := by
  set D : ℝ := Real.sqrt (1 - 2 * r * t + r ^ 2)
  have hD : 0 < D := Real.sqrt_pos.mpr (quad_pos_of_ge_half_lt_one hr ht.2)
  have h1 : 0 ≤ 1 - Real.exp (-lam * D) := by
    rw [neg_mul]; exact one_sub_exp_neg_nonneg (mul_nonneg hlam hD.le)
  have h2 : 1 - Real.exp (-lam * D) ≤ lam * D := by
    rw [neg_mul]; exact one_sub_exp_neg_le _
  rw [slRadialKernel_def, slRadialKernel_def, neg_zero, zero_mul, Real.exp_zero,
    ← sub_div, abs_div, abs_of_pos (by positivity : 0 < 4 * Real.pi * D),
    abs_sub_comm, abs_of_nonneg h1]
  calc (1 - Real.exp (-lam * D)) / (4 * Real.pi * D)
      ≤ (lam * D) / (4 * Real.pi * D) := by gcongr
    _ = lam / (4 * Real.pi) := by field_simp [Real.pi_ne_zero, hD.ne']

private lemma abs_dlRadialKernel_sub_zero_le {lam : ℝ} (hlam : 0 ≤ lam) {r t : ℝ}
    (hr : 1 / 2 ≤ r) (ht : t ∈ Set.Ioo (-1 : ℝ) 1) :
    |dlRadialKernel lam r t - dlRadialKernel 0 r t| ≤ lam ^ 2 / (8 * Real.pi) := by
  set D : ℝ := Real.sqrt (1 - 2 * r * t + r ^ 2)
  have hD : 0 < D := Real.sqrt_pos.mpr (quad_pos_of_ge_half_lt_one hr ht.2)
  have hD2 : D ^ 2 = 1 - 2 * r * t + r ^ 2 := Real.sq_sqrt (quad_pos_of_ge_half_lt_one hr ht.2).le
  have hdiff : dlRadialKernel lam r t - dlRadialKernel 0 r t =
      ((r * t - 1) / (4 * Real.pi * D ^ 3)) * (Real.exp (-lam * D) * (1 + lam * D) - 1) := by
    have hD_def : Real.sqrt (1 - 2 * r * t + r ^ 2) = D := rfl
    rw [dlRadialKernel_def, dlRadialKernel_def]
    simp only [neg_zero, zero_mul, Real.exp_zero, one_mul, zero_div, zero_add, hD_def]
    rw [← hD2]
    field_simp [Real.pi_ne_zero, hD.ne']
    ring
  have h1 : 0 ≤ 1 - Real.exp (-lam * D) * (1 + lam * D) := by
    rw [neg_mul]; exact one_sub_exp_neg_mul_one_add_nonneg (mul_nonneg hlam hD.le)
  have h2 : 1 - Real.exp (-lam * D) * (1 + lam * D) ≤ (lam * D) ^ 2 / 2 := by
    rw [neg_mul]; exact one_sub_exp_neg_mul_one_add_le (mul_nonneg hlam hD.le)
  have hrt : |r * t - 1| ≤ D := abs_mul_sub_one_le_sqrt_quad r (Set.Ioo_subset_Icc_self ht)
  rw [hdiff, abs_mul, abs_div, abs_of_pos (by positivity : 0 < 4 * Real.pi * D ^ 3),
    abs_sub_comm (Real.exp (-lam * D) * (1 + lam * D)) 1, abs_of_nonneg h1]
  calc |r * t - 1| / (4 * Real.pi * D ^ 3) * (1 - Real.exp (-lam * D) * (1 + lam * D))
      ≤ (D / (4 * Real.pi * D ^ 3)) * ((lam * D) ^ 2 / 2) := by gcongr
    _ = lam ^ 2 / (8 * Real.pi) := by field_simp [Real.pi_ne_zero, hD.ne']; ring

private lemma intervalIntegrable_inv_sqrt_two_sub :
    IntervalIntegrable (fun t : ℝ ↦ (Real.sqrt (2 * (1 - t)))⁻¹) volume (-1) 1 := by
  refine (intervalIntegrable_inv_sqrt_one_sub.const_mul (Real.sqrt 2)⁻¹).congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
  rw [uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at ht
  rw [Real.sqrt_mul (by norm_num), mul_inv]

private lemma intervalIntegrable_slRadialKernel_one {lam : ℝ} (hlam : 0 ≤ lam) :
    IntervalIntegrable (slRadialKernel lam 1) volume (-1) 1 := by
  have hI0 : IntervalIntegrable (fun t : ℝ ↦ (4 * Real.pi)⁻¹ * (Real.sqrt (2 * (1 - t)))⁻¹)
      volume (-1) 1 := intervalIntegrable_inv_sqrt_two_sub.const_mul (4 * Real.pi)⁻¹
  have hsm : ContinuousOn (slRadialKernel lam 1) (Set.Ioo (-1 : ℝ) 1) := by
    have heq : slRadialKernel lam 1 = fun t ↦
        Real.exp (-lam * Real.sqrt (2 * (1 - t))) / (4 * Real.pi * Real.sqrt (2 * (1 - t))) :=
      funext fun t ↦ by
        rw [slRadialKernel_def, show 1 - 2 * 1 * t + (1 : ℝ) ^ 2 = 2 * (1 - t) by ring]
    rw [heq]
    have hsq : Continuous (fun t : ℝ ↦ Real.sqrt (2 * (1 - t))) :=
      Real.continuous_sqrt.comp (by fun_prop)
    exact (Real.continuous_exp.comp (continuous_const.mul hsq)).continuousOn.div
      (continuous_const.mul hsq).continuousOn fun t ht ↦ by
        have := Real.sqrt_pos.mpr (by linarith [ht.2] : 0 < 2 * (1 - t)); positivity
  refine hI0.mono_fun' ?_ ?_
  · rw [uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1), ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact hsm.aestronglyMeasurable measurableSet_Ioo
  · rw [uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    filter_upwards [ae_Ioo_of_Ioc] with t ht
    rw [slRadialKernel_def, show 1 - 2 * 1 * t + (1 : ℝ) ^ 2 = 2 * (1 - t) by ring,
      Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hexp : Real.exp (-lam * Real.sqrt (2 * (1 - t))) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [Real.sqrt_nonneg (2 * (1 - t))])
    calc Real.exp (-lam * Real.sqrt (2 * (1 - t))) / (4 * Real.pi * Real.sqrt (2 * (1 - t)))
        ≤ 1 / (4 * Real.pi * Real.sqrt (2 * (1 - t))) := by gcongr
      _ = (4 * Real.pi)⁻¹ * (Real.sqrt (2 * (1 - t)))⁻¹ := by ring

private lemma intervalIntegrable_dlRadialKernel_one {lam : ℝ} (hlam : 0 ≤ lam) :
    IntervalIntegrable (dlRadialKernel lam 1) volume (-1) 1 := by
  have hI0 : IntervalIntegrable
      (fun t : ℝ ↦ (8 * Real.pi)⁻¹ * (2 * lam + 1) * (Real.sqrt (2 * (1 - t)))⁻¹)
      volume (-1) 1 := intervalIntegrable_inv_sqrt_two_sub.const_mul _
  have hsm : ContinuousOn (dlRadialKernel lam 1) (Set.Ioo (-1 : ℝ) 1) := by
    have heq : dlRadialKernel lam 1 = fun t ↦
        Real.exp (-lam * Real.sqrt (2 * (1 - t))) * (1 * t - 1) /
            (4 * Real.pi * Real.sqrt (2 * (1 - t))) *
          (lam / Real.sqrt (2 * (1 - t)) + 1 / (2 * (1 - t))) :=
      funext fun t ↦ by
        rw [dlRadialKernel_def, show 1 - 2 * 1 * t + (1 : ℝ) ^ 2 = 2 * (1 - t) by ring]
    rw [heq]
    have hsq : Continuous (fun t : ℝ ↦ Real.sqrt (2 * (1 - t))) :=
      Real.continuous_sqrt.comp (by fun_prop)
    refine ContinuousOn.mul ?_ ?_
    · exact ((Real.continuous_exp.comp (continuous_const.mul hsq)).mul
        (by fun_prop)).continuousOn.div (continuous_const.mul hsq).continuousOn fun t ht ↦ by
          have := Real.sqrt_pos.mpr (by linarith [ht.2] : 0 < 2 * (1 - t)); positivity
    · exact (continuousOn_const.div hsq.continuousOn fun t ht ↦
        (Real.sqrt_pos.mpr (by linarith [ht.2] : 0 < 2 * (1 - t))).ne').add
        (continuousOn_const.div (by fun_prop : Continuous fun t : ℝ ↦ 2 * (1 - t)).continuousOn
          fun t ht ↦ by linarith [ht.2])
  refine hI0.mono_fun' ?_ ?_
  · rw [uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1), ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact hsm.aestronglyMeasurable measurableSet_Ioo
  · rw [uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    filter_upwards [ae_Ioo_of_Ioc] with t ht
    set D : ℝ := Real.sqrt (2 * (1 - t))
    have hD : 0 < D := Real.sqrt_pos.mpr (by linarith [ht.2])
    have hD2 : D ^ 2 = 2 * (1 - t) := Real.sq_sqrt (by linarith [ht.2])
    have hD_le : D ≤ 2 := by
      calc D ≤ Real.sqrt (2 ^ 2) := Real.sqrt_le_sqrt (by linarith [ht.1])
        _ = 2 := Real.sqrt_sq (by norm_num)
    have hsimp : dlRadialKernel lam 1 t =
        -(Real.exp (-lam * D) * (lam * D + 1)) / (8 * Real.pi * D) := by
      have hD_def : Real.sqrt (2 * (1 - t)) = D := rfl
      rw [dlRadialKernel_def, show 1 - 2 * 1 * t + (1 : ℝ) ^ 2 = 2 * (1 - t) by ring]
      simp only [hD_def]
      rw [← hD2]
      field_simp [Real.pi_ne_zero, hD.ne']
      rw [hD2]
      ring
    have hexp : Real.exp (-lam * D) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    rw [hsimp, Real.norm_eq_abs, abs_div, abs_neg,
      abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (by positivity)),
      abs_of_pos (by positivity : 0 < 8 * Real.pi * D)]
    calc Real.exp (-lam * D) * (lam * D + 1) / (8 * Real.pi * D)
        ≤ 1 * (lam * 2 + 1) / (8 * Real.pi * D) := by gcongr
      _ = (8 * Real.pi)⁻¹ * (2 * lam + 1) * D⁻¹ := by ring

private lemma slRad_sub_zero_tendsto_nhds (n : ℕ) {lam : ℝ} (hlam : 0 ≤ lam) :
    Tendsto (fun r : ℝ ↦ slRad n lam r - slRad n 0 r) (𝓝 1)
      (𝓝 (slRad n lam 1 - slRad n 0 1)) := by
  let F (r t : ℝ) := (Polynomial.legendre n).eval t *
    (slRadialKernel lam r t - slRadialKernel 0 r t)
  have hcont : ContinuousOn (Function.uncurry F) (Set.Icc (1 / 2 : ℝ) 2 ×ˢ Set.Ioo (-1 : ℝ) 1) := by
    have hq_pos : ∀ p ∈ Set.Icc (1 / 2 : ℝ) 2 ×ˢ Set.Ioo (-1 : ℝ) 1,
        0 < 1 - 2 * p.1 * p.2 + p.1 ^ 2 := fun p hp ↦
      quad_pos_of_ge_half_lt_one hp.1.1 hp.2.2
    have hD_cont : Continuous (fun p : ℝ × ℝ ↦ Real.sqrt (1 - 2 * p.1 * p.2 + p.1 ^ 2)) :=
      Real.continuous_sqrt.comp (by fun_prop)
    have hSL_cont (μ : ℝ) : ContinuousOn (fun p : ℝ × ℝ ↦ slRadialKernel μ p.1 p.2)
        (Set.Icc (1 / 2 : ℝ) 2 ×ˢ Set.Ioo (-1 : ℝ) 1) := by
      have heq : (fun p : ℝ × ℝ ↦ slRadialKernel μ p.1 p.2) = fun p ↦
          Real.exp (-μ * Real.sqrt (1 - 2 * p.1 * p.2 + p.1 ^ 2)) /
            (4 * Real.pi * Real.sqrt (1 - 2 * p.1 * p.2 + p.1 ^ 2)) :=
        funext fun p ↦ slRadialKernel_def μ p.1 p.2
      rw [heq]
      exact (Real.continuous_exp.comp (continuous_const.mul hD_cont)).continuousOn.div
        (continuous_const.mul hD_cont).continuousOn fun p hp ↦ by
          have := Real.sqrt_pos.mpr (hq_pos p hp); positivity
    exact ((Polynomial.legendre n).continuous.comp continuous_snd).continuousOn.mul
      ((hSL_cont lam).sub (hSL_cont 0))
  have hdom : Tendsto (fun r : ℝ ↦ ∫ t in Set.Ioc (-1 : ℝ) 1, F r t) (𝓝 1)
      (𝓝 (∫ t in Set.Ioc (-1 : ℝ) 1, F 1 t)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (bound := fun _ ↦ lam / (4 * Real.pi)) ?_ ?_ (integrable_const _) ?_
    · filter_upwards [Ioo_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2)]
        with r hr
      rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      exact (hcont.comp (continuousOn_const.prodMk continuousOn_id)
        (fun t ht ↦ ⟨Set.Ioo_subset_Icc_self hr, ht⟩)).aestronglyMeasurable measurableSet_Ioo
    · filter_upwards [Ioo_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2)]
        with r hr
      filter_upwards [ae_Ioo_of_Ioc] with t ht
      dsimp only [F]
      rw [Real.norm_eq_abs, abs_mul]
      exact (mul_le_mul (legendre_abs_le_one n (Set.Ioo_subset_Icc_self ht))
        (abs_slRadialKernel_sub_zero_le hlam hr.1.le ht) (abs_nonneg _) zero_le_one).trans_eq
        (one_mul _)
    · filter_upwards [ae_Ioo_of_Ioc] with t ht
      exact ((hcont.comp (continuousOn_id.prodMk continuousOn_const)
        (fun _ hr ↦ ⟨hr, ht⟩)).continuousAt (Icc_mem_nhds (by norm_num) (by norm_num))).tendsto
  have hP : ContinuousOn (fun t : ℝ ↦ (Polynomial.legendre n).eval t) (Set.uIcc (-1) 1) :=
    (Polynomial.legendre n).continuous.continuousOn
  have heq_r : ∀ r : ℝ, 1 / 2 ≤ r →
      slRad n lam r - slRad n 0 r = 2 * Real.pi * ∫ t in Set.Ioc (-1 : ℝ) 1, F r t := by
    intro r hr
    have h1 : IntervalIntegrable (slRadialKernel lam r) volume (-1) 1 := by
      by_cases hr1 : r = 1
      · subst hr1; exact intervalIntegrable_slRadialKernel_one hlam
      · exact intervalIntegrable_slRadialKernel lam (by linarith) hr1
    have h2 : IntervalIntegrable (slRadialKernel 0 r) volume (-1) 1 := by
      by_cases hr1 : r = 1
      · subst hr1; exact intervalIntegrable_slRadialKernel_one le_rfl
      · exact intervalIntegrable_slRadialKernel 0 (by linarith) hr1
    rw [slRad_def, slRad_def, MvPolynomial.funkHeckeEigenvalue_def,
      MvPolynomial.funkHeckeEigenvalue_def, ← mul_sub,
      ← intervalIntegral.integral_sub (h1.continuousOn_mul hP) (h2.continuousOn_mul hP),
      intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    congr 1; refine setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ ?_; dsimp [F]; ring
  rw [heq_r 1 (by norm_num)]
  refine (hdom.const_mul (2 * Real.pi)).congr' ?_
  filter_upwards [Ioo_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2)]
    with r hr
  exact (heq_r r hr.1.le).symm

/-- Continuity of `slRad n lam` at `r = 1` (`[SL_λ] = 0`). -/
theorem tendsto_slRad_nhds (n : ℕ) {lam : ℝ} (hlam : 0 ≤ lam) :
    Tendsto (slRad n lam) (𝓝 1) (𝓝 (slRad n lam 1)) := by
  simpa using (slRad_sub_zero_tendsto_nhds n hlam).add (tendsto_slRad_zero_nhds n)

private lemma dlRad_sub_zero_tendsto_nhds (n : ℕ) {lam : ℝ} (hlam : 0 ≤ lam) :
    Tendsto (fun r : ℝ ↦ dlRad n lam r - dlRad n 0 r) (𝓝 1)
      (𝓝 (dlRad n lam 1 - dlRad n 0 1)) := by
  let F (r t : ℝ) := (Polynomial.legendre n).eval t *
    (dlRadialKernel lam r t - dlRadialKernel 0 r t)
  have hcont : ContinuousOn (Function.uncurry F) (Set.Icc (1 / 2 : ℝ) 2 ×ˢ Set.Ioo (-1 : ℝ) 1) := by
    have hq_pos : ∀ p ∈ Set.Icc (1 / 2 : ℝ) 2 ×ˢ Set.Ioo (-1 : ℝ) 1,
        0 < 1 - 2 * p.1 * p.2 + p.1 ^ 2 := fun p hp ↦
      quad_pos_of_ge_half_lt_one hp.1.1 hp.2.2
    have hq_cont : Continuous (fun p : ℝ × ℝ ↦ 1 - 2 * p.1 * p.2 + p.1 ^ 2) := by fun_prop
    have hD_cont : Continuous (fun p : ℝ × ℝ ↦ Real.sqrt (1 - 2 * p.1 * p.2 + p.1 ^ 2)) :=
      Real.continuous_sqrt.comp hq_cont
    have hDL_cont (μ : ℝ) : ContinuousOn (fun p : ℝ × ℝ ↦ dlRadialKernel μ p.1 p.2)
        (Set.Icc (1 / 2 : ℝ) 2 ×ˢ Set.Ioo (-1 : ℝ) 1) := by
      have heq : (fun p : ℝ × ℝ ↦ dlRadialKernel μ p.1 p.2) = fun p ↦
          Real.exp (-μ * Real.sqrt (1 - 2 * p.1 * p.2 + p.1 ^ 2)) * (p.1 * p.2 - 1) /
              (4 * Real.pi * Real.sqrt (1 - 2 * p.1 * p.2 + p.1 ^ 2)) *
            (μ / Real.sqrt (1 - 2 * p.1 * p.2 + p.1 ^ 2) +
              1 / (1 - 2 * p.1 * p.2 + p.1 ^ 2)) :=
        funext fun p ↦ dlRadialKernel_def μ p.1 p.2
      rw [heq]
      refine ContinuousOn.mul ?_ ?_
      · exact ((Real.continuous_exp.comp (continuous_const.mul hD_cont)).mul
          (by fun_prop)).continuousOn.div (continuous_const.mul hD_cont).continuousOn
          fun p hp ↦ by have := Real.sqrt_pos.mpr (hq_pos p hp); positivity
      · exact (continuousOn_const.div hD_cont.continuousOn fun p hp ↦
          (Real.sqrt_pos.mpr (hq_pos p hp)).ne').add
          (continuousOn_const.div hq_cont.continuousOn fun p hp ↦ (hq_pos p hp).ne')
    exact ((Polynomial.legendre n).continuous.comp continuous_snd).continuousOn.mul
      ((hDL_cont lam).sub (hDL_cont 0))
  have hdom : Tendsto (fun r : ℝ ↦ ∫ t in Set.Ioc (-1 : ℝ) 1, F r t) (𝓝 1)
      (𝓝 (∫ t in Set.Ioc (-1 : ℝ) 1, F 1 t)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (bound := fun _ ↦ lam ^ 2 / (8 * Real.pi)) ?_ ?_ (integrable_const _) ?_
    · filter_upwards [Ioo_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2)]
        with r hr
      rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      exact (hcont.comp (continuousOn_const.prodMk continuousOn_id)
        (fun t ht ↦ ⟨Set.Ioo_subset_Icc_self hr, ht⟩)).aestronglyMeasurable measurableSet_Ioo
    · filter_upwards [Ioo_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2)]
        with r hr
      filter_upwards [ae_Ioo_of_Ioc] with t ht
      dsimp only [F]
      rw [Real.norm_eq_abs, abs_mul]
      exact (mul_le_mul (legendre_abs_le_one n (Set.Ioo_subset_Icc_self ht))
        (abs_dlRadialKernel_sub_zero_le hlam hr.1.le ht) (abs_nonneg _) zero_le_one).trans_eq
        (one_mul _)
    · filter_upwards [ae_Ioo_of_Ioc] with t ht
      exact ((hcont.comp (continuousOn_id.prodMk continuousOn_const)
        (fun _ hr ↦ ⟨hr, ht⟩)).continuousAt (Icc_mem_nhds (by norm_num) (by norm_num))).tendsto
  have hP : ContinuousOn (fun t : ℝ ↦ (Polynomial.legendre n).eval t) (Set.uIcc (-1) 1) :=
    (Polynomial.legendre n).continuous.continuousOn
  have heq_r : ∀ r : ℝ, 1 / 2 ≤ r →
      dlRad n lam r - dlRad n 0 r = 2 * Real.pi * ∫ t in Set.Ioc (-1 : ℝ) 1, F r t := by
    intro r hr
    have h1 : IntervalIntegrable (dlRadialKernel lam r) volume (-1) 1 := by
      by_cases hr1 : r = 1
      · subst hr1; exact intervalIntegrable_dlRadialKernel_one hlam
      · exact intervalIntegrable_dlRadialKernel lam (by linarith) hr1
    have h2 : IntervalIntegrable (dlRadialKernel 0 r) volume (-1) 1 := by
      by_cases hr1 : r = 1
      · subst hr1; exact intervalIntegrable_dlRadialKernel_one le_rfl
      · exact intervalIntegrable_dlRadialKernel 0 (by linarith) hr1
    rw [dlRad_def, dlRad_def, MvPolynomial.funkHeckeEigenvalue_def,
      MvPolynomial.funkHeckeEigenvalue_def, ← mul_sub,
      ← intervalIntegral.integral_sub (h1.continuousOn_mul hP) (h2.continuousOn_mul hP),
      intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    congr 1; refine setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ ?_; dsimp [F]; ring
  rw [heq_r 1 (by norm_num)]
  refine (hdom.const_mul (2 * Real.pi)).congr' ?_
  filter_upwards [Ioo_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2)]
    with r hr
  exact (heq_r r hr.1.le).symm

/-- Exterior jump limit of `dlRad n lam` at `r → 1⁺` (`dlRad n lam 1 + 1 / 2`). -/
theorem tendsto_dlRad_nhdsGT (n : ℕ) {lam : ℝ} (hlam : 0 ≤ lam) :
    Tendsto (dlRad n lam) (𝓝[>] 1) (𝓝 (dlRad n lam 1 + 1 / 2)) := by
  have h1 := (dlRad_sub_zero_tendsto_nhds n hlam).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 1))
  have h2 := h1.add (tendsto_dlRad_zero_nhdsGT n)
  simp only [sub_add_cancel] at h2
  rwa [← add_assoc, sub_add_cancel] at h2

/-- Interior jump limit of `dlRad n lam` at `r → 1⁻` (`dlRad n lam 1 - 1 / 2`). -/
theorem tendsto_dlRad_nhdsLT (n : ℕ) {lam : ℝ} (hlam : 0 ≤ lam) :
    Tendsto (dlRad n lam) (𝓝[<] 1) (𝓝 (dlRad n lam 1 - 1 / 2)) := by
  have h1 := (dlRad_sub_zero_tendsto_nhds n hlam).mono_left (nhdsWithin_le_nhds (s := Set.Iio 1))
  have h2 := h1.add (tendsto_dlRad_zero_nhdsLT n)
  simp only [sub_add_cancel, sub_add_sub_cancel] at h2
  exact h2

private lemma hasDerivAt_slRadialKernel (lam : ℝ) {r t : ℝ}
    (hq : 0 < 1 - 2 * r * t + r ^ 2) :
    let D := Real.sqrt (1 - 2 * r * t + r ^ 2)
    HasDerivAt (fun x ↦ slRadialKernel lam x t)
      (-(r - t) / (4 * Real.pi * D) * Real.exp (-lam * D) * (lam / D + 1 / D ^ 2)) r := by
  set D : ℝ := Real.sqrt (1 - 2 * r * t + r ^ 2)
  have hD : 0 < D := Real.sqrt_pos.mpr hq
  have hD2 : D ^ 2 = 1 - 2 * r * t + r ^ 2 := Real.sq_sqrt hq.le
  have hbase : HasDerivAt (fun x : ℝ ↦ 1 - 2 * x * t + x ^ 2) (2 * (r - t)) r := by
    have := ((hasDerivAt_const r (1 : ℝ)).sub (((hasDerivAt_id r).const_mul 2).mul_const t)).add
      (hasDerivAt_pow 2 r)
    exact this.congr_deriv (by simp; ring)
  have hsqrt : HasDerivAt (fun x ↦ Real.sqrt (1 - 2 * x * t + x ^ 2)) ((r - t) / D) r := by
    refine (hbase.sqrt hq.ne').congr_deriv ?_
    change (2 * (r - t)) / (2 * D) = (r - t) / D
    field_simp [hD.ne']
  have hexp : HasDerivAt (fun x ↦ Real.exp (-lam * Real.sqrt (1 - 2 * x * t + x ^ 2)))
      (Real.exp (-lam * D) * (-lam * (r - t) / D)) r := by
    refine (hsqrt.const_mul (-lam)).exp.congr_deriv ?_; ring
  have hden : HasDerivAt (fun x ↦ 4 * Real.pi * Real.sqrt (1 - 2 * x * t + x ^ 2))
      (4 * Real.pi * ((r - t) / D)) r := hsqrt.const_mul _
  have hdiv := hexp.div hden (by positivity)
  have hev : (fun x ↦ slRadialKernel lam x t) =ᶠ[𝓝 r]
      (fun x ↦ Real.exp (-lam * Real.sqrt (1 - 2 * x * t + x ^ 2))) /
        (fun x ↦ 4 * Real.pi * Real.sqrt (1 - 2 * x * t + x ^ 2)) :=
    Eventually.of_forall fun x ↦ by
      simp only [Pi.div_apply]
      exact slRadialKernel_def lam x t
  refine (hdiv.congr_of_eventuallyEq hev).congr_deriv ?_
  change (Real.exp (-lam * D) * (-lam * (r - t) / D) * (4 * Real.pi * D) -
      Real.exp (-lam * D) * (4 * Real.pi * ((r - t) / D))) / (4 * Real.pi * D) ^ 2 =
    -(r - t) / (4 * Real.pi * D) * Real.exp (-lam * D) * (lam / D + 1 / D ^ 2)
  field_simp [Real.pi_ne_zero, hD.ne']
  ring

/-- Radial derivative identity coupling `deriv (slRad n lam)`, `dlRad n lam`, and `slRad n lam`
away from `r = 1`. -/
theorem radialDeriv_slRad_identity (n : ℕ) (lam : ℝ) {r : ℝ} (hr : 0 < r) (hr1 : r ≠ 1) :
    r * deriv (slRad n lam) r + dlRad n lam r + slRad n lam r =
      -(lam / 2) * ∫ t in (-1 : ℝ)..1,
        (Polynomial.legendre n).eval t * Real.exp (-lam * Real.sqrt (1 - 2 * r * t + r ^ 2)) := by
  let δ : ℝ := min (r / 2) (|r - 1| / 2)
  have hδ : 0 < δ := lt_min (half_pos hr) (half_pos (abs_pos.mpr (sub_ne_zero.mpr hr1)))
  have hs_pos : ∀ x ∈ Metric.closedBall r δ, 0 ≤ x ∧ x ≠ 1 := fun x hx ↦ by
    have hd : |x - r| ≤ δ := by simpa [Real.dist_eq] using Metric.mem_closedBall.mp hx
    constructor
    · linarith [(abs_le.mp (hd.trans (min_le_left _ _))).1]
    · intro hEq
      have := hd.trans (min_le_right _ _)
      rw [hEq, abs_sub_comm] at this
      linarith [abs_pos.mpr (sub_ne_zero.mpr hr1)]
  let F (x t : ℝ) := (Polynomial.legendre n).eval t * slRadialKernel lam x t
  let F' (x t : ℝ) := (Polynomial.legendre n).eval t *
    (-(x - t) / (4 * Real.pi * Real.sqrt (1 - 2 * x * t + x ^ 2)) *
      Real.exp (-lam * Real.sqrt (1 - 2 * x * t + x ^ 2)) *
      (lam / Real.sqrt (1 - 2 * x * t + x ^ 2) + 1 / (1 - 2 * x * t + x ^ 2)))
  have hq_pos : ∀ p ∈ Metric.closedBall r δ ×ˢ Set.Icc (-1 : ℝ) 1,
      0 < 1 - 2 * p.1 * p.2 + p.1 ^ 2 := fun p hp ↦ by
    have hxs := hs_pos p.1 hp.1
    have hid : 1 - 2 * p.1 * p.2 + p.1 ^ 2 = (p.1 - 1) ^ 2 + 2 * p.1 * (1 - p.2) := by ring
    have hsq : 0 < (p.1 - 1) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hxs.2)
    have h2 : 0 ≤ 2 * p.1 * (1 - p.2) := by nlinarith [hxs.1, hp.2.2]
    linarith
  have hF_cont :
      ContinuousOn (Function.uncurry F) (Metric.closedBall r δ ×ˢ Set.Icc (-1 : ℝ) 1) := by
    have hD : Continuous (fun p : ℝ × ℝ ↦ Real.sqrt (1 - 2 * p.1 * p.2 + p.1 ^ 2)) :=
      Real.continuous_sqrt.comp (by fun_prop)
    have hSL : ContinuousOn (fun p : ℝ × ℝ ↦ slRadialKernel lam p.1 p.2)
        (Metric.closedBall r δ ×ˢ Set.Icc (-1 : ℝ) 1) := by
      have heq : (fun p : ℝ × ℝ ↦ slRadialKernel lam p.1 p.2) = fun p ↦
          Real.exp (-lam * Real.sqrt (1 - 2 * p.1 * p.2 + p.1 ^ 2)) /
            (4 * Real.pi * Real.sqrt (1 - 2 * p.1 * p.2 + p.1 ^ 2)) :=
        funext fun p ↦ slRadialKernel_def lam p.1 p.2
      rw [heq]
      exact (Real.continuous_exp.comp (continuous_const.mul hD)).continuousOn.div
        (continuous_const.mul hD).continuousOn fun p hp ↦ by
          have := Real.sqrt_pos.mpr (hq_pos p hp); positivity
    exact ((Polynomial.legendre n).continuous.comp continuous_snd).continuousOn.mul hSL
  have hF'_cont : ContinuousOn (Function.uncurry F')
      (Metric.closedBall r δ ×ˢ Set.Icc (-1 : ℝ) 1) := by
    have hq : Continuous (fun p : ℝ × ℝ ↦ 1 - 2 * p.1 * p.2 + p.1 ^ 2) := by fun_prop
    have hD : Continuous (fun p : ℝ × ℝ ↦ Real.sqrt (1 - 2 * p.1 * p.2 + p.1 ^ 2)) :=
      Real.continuous_sqrt.comp hq
    refine ((Polynomial.legendre n).continuous.comp continuous_snd).continuousOn.mul
      (ContinuousOn.mul ?_ ?_)
    · exact ((continuousOn_fst.sub continuousOn_snd).neg.div
        ((continuousOn_const (c := 4 * Real.pi)).mul hD.continuousOn) fun p hp ↦ by
          have h := Real.sqrt_pos.mpr (hq_pos p hp)
          exact mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) h.ne').mul
        (Real.continuous_exp.comp (continuous_const.mul hD)).continuousOn
    · exact (continuousOn_const.div hD.continuousOn fun p hp ↦
          (Real.sqrt_pos.mpr (hq_pos p hp)).ne').add
        (continuousOn_const.div hq.continuousOn fun p hp ↦ (hq_pos p hp).ne')
  obtain ⟨C, hC⟩ :=
    ((isCompact_closedBall r δ).prod isCompact_Icc).exists_bound_of_continuousOn hF'_cont
  have hderiv := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (a := (-1 : ℝ)) (b := 1) (x₀ := r) (s := Metric.closedBall r δ) (bound := fun _ ↦ C)
    (Metric.closedBall_mem_nhds r hδ)
    (by
      filter_upwards [Metric.closedBall_mem_nhds r hδ] with x hx
      rw [uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
      exact ((hF_cont.comp (continuousOn_const.prodMk continuousOn_id)
        fun t ht ↦ ⟨hx, ht⟩).mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
    ((intervalIntegrable_slRadialKernel lam hr.le hr1).continuousOn_mul
      (Polynomial.legendre n).continuous.continuousOn)
    (by
      rw [uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
      exact ((hF'_cont.comp (continuousOn_const.prodMk continuousOn_id)
        fun t ht ↦ ⟨Metric.mem_closedBall_self hδ.le, ht⟩).mono
        Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
    (ae_of_all _ fun t ht x hx ↦ by
      rw [uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at ht
      exact hC (x, t) ⟨hx, Set.Ioc_subset_Icc_self ht⟩)
    intervalIntegrable_const
    (ae_of_all _ fun t ht x hx ↦ by
      rw [uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at ht
      have hq : 0 < 1 - 2 * x * t + x ^ 2 := hq_pos (x, t) ⟨hx, Set.Ioc_subset_Icc_self ht⟩
      refine ((hasDerivAt_slRadialKernel lam hq).const_mul
        ((Polynomial.legendre n).eval t)).congr_deriv ?_
      dsimp only [F']; rw [Real.sq_sqrt hq.le])).2
  have hev_sl : slRad n lam = fun x ↦ 2 * Real.pi * ∫ t in (-1 : ℝ)..1, F x t :=
    funext fun x ↦ by rw [slRad_def, MvPolynomial.funkHeckeEigenvalue_def]
  have hd_sl : deriv (slRad n lam) r = 2 * Real.pi * ∫ t in (-1 : ℝ)..1, F' r t := by
    rw [hev_sl]; exact (hderiv.const_mul (2 * Real.pi)).deriv
  have hP : ContinuousOn (fun t : ℝ ↦ (Polynomial.legendre n).eval t) (Set.uIcc (-1) 1) :=
    (Polynomial.legendre n).continuous.continuousOn
  have hI_F' : IntervalIntegrable (F' r) volume (-1) 1 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num : (-1 : ℝ) ≤ 1)).mpr
      ((hF'_cont.comp (continuousOn_const.prodMk continuousOn_id)
        fun t ht ↦ ⟨Metric.mem_closedBall_self hδ.le, ht⟩).integrableOn_Icc)
  have hI_dl := (intervalIntegrable_dlRadialKernel lam hr.le hr1).continuousOn_mul hP
  have hI_sl := (intervalIntegrable_slRadialKernel lam hr.le hr1).continuousOn_mul hP
  rw [hd_sl, dlRad_def, slRad_def, MvPolynomial.funkHeckeEigenvalue_def,
    MvPolynomial.funkHeckeEigenvalue_def, mul_left_comm r (2 * Real.pi), ← mul_add, ← mul_add,
    ← intervalIntegral.integral_const_mul r,
    ← intervalIntegral.integral_add (hI_F'.const_mul r) hI_dl,
    ← intervalIntegral.integral_add ((hI_F'.const_mul r).add hI_dl) hI_sl,
    show -(lam / 2) = 2 * Real.pi * -(lam / (4 * Real.pi)) by field_simp [Real.pi_ne_zero]; ring,
    mul_assoc (2 * Real.pi)]
  congr 1
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at ht
  have hq : 0 < 1 - 2 * r * t + r ^ 2 := hq_pos (r, t) ⟨Metric.mem_closedBall_self hδ.le, ht⟩
  set D : ℝ := Real.sqrt (1 - 2 * r * t + r ^ 2)
  have hD : 0 < D := Real.sqrt_pos.mpr hq
  have hD2 : D ^ 2 = 1 - 2 * r * t + r ^ 2 := Real.sq_sqrt hq.le
  dsimp only [F, F']
  rw [dlRadialKernel_def, slRadialKernel_def]
  change r * ((Polynomial.legendre n).eval t *
      (-(r - t) / (4 * Real.pi * D) * Real.exp (-lam * D) *
        (lam / D + 1 / (1 - 2 * r * t + r ^ 2)))) +
      (Polynomial.legendre n).eval t * (Real.exp (-lam * D) * (r * t - 1) / (4 * Real.pi * D) *
        (lam / D + 1 / (1 - 2 * r * t + r ^ 2))) +
      (Polynomial.legendre n).eval t * (Real.exp (-lam * D) / (4 * Real.pi * D)) =
    -(lam / (4 * Real.pi)) * ((Polynomial.legendre n).eval t * Real.exp (-lam * D))
  rw [← hD2]
  field_simp [Real.pi_ne_zero, hD.ne']
  rw [show D ^ 3 = D * D ^ 2 by ring, hD2]
  ring

private lemma tendsto_exp_chord_integral (n : ℕ) {lam : ℝ} (hlam : 0 ≤ lam) :
    Tendsto (fun r : ℝ ↦ ∫ t in Set.Ioc (-1 : ℝ) 1,
        (Polynomial.legendre n).eval t * Real.exp (-lam * Real.sqrt (1 - 2 * r * t + r ^ 2)))
      (𝓝 1)
      (𝓝 (∫ t in Set.Ioc (-1 : ℝ) 1,
        (Polynomial.legendre n).eval t * Real.exp (-lam * Real.sqrt (1 - 2 * 1 * t + 1 ^ 2)))) := by
  let G (r t : ℝ) := (Polynomial.legendre n).eval t *
    Real.exp (-lam * Real.sqrt (1 - 2 * r * t + r ^ 2))
  have hcont : Continuous (Function.uncurry G) :=
    ((Polynomial.legendre n).continuous.comp continuous_snd).mul
      (Real.continuous_exp.comp (continuous_const.mul
        (Real.continuous_sqrt.comp (by fun_prop))))
  refine tendsto_integral_filter_of_dominated_convergence (bound := fun _ ↦ 1) ?_ ?_
    (integrable_const _) ?_
  · filter_upwards with r
    exact (hcont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · filter_upwards [Ioo_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2)]
      with r _
    filter_upwards [ae_Ioo_of_Ioc] with t ht
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hexp : Real.exp (-lam * Real.sqrt (1 - 2 * r * t + r ^ 2)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [Real.sqrt_nonneg (1 - 2 * r * t + r ^ 2)])
    exact (mul_le_mul (legendre_abs_le_one n (Set.Ioo_subset_Icc_self ht)) hexp
      (Real.exp_pos _).le zero_le_one).trans_eq (mul_one _)
  · filter_upwards [ae_Ioo_of_Ioc] with t _
    exact (hcont.comp (continuous_id.prodMk continuous_const)).continuousAt.tendsto

/-- Exterior radial derivative limit of `slRad n lam` at `r → 1⁺`. -/
theorem tendsto_deriv_slRad_nhdsGT (n : ℕ) {lam : ℝ} (hlam : 0 ≤ lam) :
    Tendsto (deriv (slRad n lam)) (𝓝[>] 1)
      (𝓝 (-(dlRad n lam 1 + 1 / 2) - slRad n lam 1 - (lam / 2) * ∫ t in (-1 : ℝ)..1,
        (Polynomial.legendre n).eval t * Real.exp (-lam * Real.sqrt (1 - 2 * 1 * t + 1 ^ 2)))) := by
  have hev : deriv (slRad n lam) =ᶠ[𝓝[>] (1 : ℝ)] fun r ↦ r⁻¹ * (-(dlRad n lam r) - slRad n lam r -
      (lam / 2) * ∫ t in Set.Ioc (-1 : ℝ) 1,
        (Polynomial.legendre n).eval t * Real.exp (-lam * Real.sqrt (1 - 2 * r * t + r ^ 2))) := by
    filter_upwards [self_mem_nhdsWithin] with r (hr : 1 < r)
    have hr0 : 0 < r := zero_lt_one.trans hr
    have hid := radialDeriv_slRad_identity n lam hr0 hr.ne'
    rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hid
    have hmul : r * deriv (slRad n lam) r = -(dlRad n lam r) - slRad n lam r -
        (lam / 2) * ∫ t in Set.Ioc (-1 : ℝ) 1,
          (Polynomial.legendre n).eval t *
            Real.exp (-lam * Real.sqrt (1 - 2 * r * t + r ^ 2)) := by
      linarith
    rw [← hmul, ← mul_assoc, inv_mul_cancel₀ hr0.ne', one_mul]
  have hi : Tendsto (fun r : ℝ ↦ r⁻¹) (𝓝[>] (1 : ℝ)) (𝓝 (1 : ℝ)⁻¹) :=
    (continuousAt_inv₀ one_ne_zero).tendsto.mono_left nhdsWithin_le_nhds
  have h1 := ((tendsto_dlRad_nhdsGT n hlam).neg.sub
    ((tendsto_slRad_nhds n hlam).mono_left nhdsWithin_le_nhds)).sub
    (((tendsto_exp_chord_integral n hlam).mono_left nhdsWithin_le_nhds).const_mul (lam / 2))
  have hprod := hi.mul h1
  rw [inv_one, one_mul, ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hprod
  simpa [sub_eq_add_neg, add_assoc] using hprod.congr' hev.symm

/-- Interior radial derivative limit of `slRad n lam` at `r → 1⁻`. -/
theorem tendsto_deriv_slRad_nhdsLT (n : ℕ) {lam : ℝ} (hlam : 0 ≤ lam) :
    Tendsto (deriv (slRad n lam)) (𝓝[<] 1)
      (𝓝 (-(dlRad n lam 1 - 1 / 2) - slRad n lam 1 - (lam / 2) * ∫ t in (-1 : ℝ)..1,
        (Polynomial.legendre n).eval t * Real.exp (-lam * Real.sqrt (1 - 2 * 1 * t + 1 ^ 2)))) := by
  have hev : deriv (slRad n lam) =ᶠ[𝓝[<] (1 : ℝ)] fun r ↦ r⁻¹ * (-(dlRad n lam r) - slRad n lam r -
      (lam / 2) * ∫ t in Set.Ioc (-1 : ℝ) 1,
        (Polynomial.legendre n).eval t * Real.exp (-lam * Real.sqrt (1 - 2 * r * t + r ^ 2))) := by
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
    have hid := radialDeriv_slRad_identity n lam hr.1 hr.2.ne
    rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hid
    have hmul : r * deriv (slRad n lam) r = -(dlRad n lam r) - slRad n lam r -
        (lam / 2) * ∫ t in Set.Ioc (-1 : ℝ) 1,
          (Polynomial.legendre n).eval t *
            Real.exp (-lam * Real.sqrt (1 - 2 * r * t + r ^ 2)) := by
      linarith
    rw [← hmul, ← mul_assoc, inv_mul_cancel₀ hr.1.ne', one_mul]
  have hi : Tendsto (fun r : ℝ ↦ r⁻¹) (𝓝[<] (1 : ℝ)) (𝓝 (1 : ℝ)⁻¹) :=
    (continuousAt_inv₀ one_ne_zero).tendsto.mono_left nhdsWithin_le_nhds
  have h1 := ((tendsto_dlRad_nhdsLT n hlam).neg.sub
    ((tendsto_slRad_nhds n hlam).mono_left nhdsWithin_le_nhds)).sub
    (((tendsto_exp_chord_integral n hlam).mono_left nhdsWithin_le_nhds).const_mul (lam / 2))
  have hprod := hi.mul h1
  rw [inv_one, one_mul, ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hprod
  simpa [sub_eq_add_neg, add_assoc] using hprod.congr' hev.symm

private noncomputable def dlDiffDerivKernel (lam r t : ℝ) : ℝ :=
  let q := 1 - 2 * r * t + r ^ 2
  let D := Real.sqrt q
  ((t * q ^ (-(3 / 2 : ℝ)) - 3 * (r * t - 1) * (r - t) * q ^ (-(5 / 2 : ℝ))) *
      (Real.exp (-lam * D) * (1 + lam * D) - 1) +
    (r * t - 1) * q ^ (-(3 / 2 : ℝ)) * (-(lam ^ 2) * (r - t) * Real.exp (-lam * D))) /
      (4 * Real.pi)

private lemma hasDerivAt_dlRadialKernel_sub_zero {lam r t : ℝ} (hq : 0 < 1 - 2 * r * t + r ^ 2) :
    HasDerivAt (fun x ↦ dlRadialKernel lam x t - dlRadialKernel 0 x t)
      (dlDiffDerivKernel lam r t) r := by
  have hev : (fun x ↦ dlRadialKernel lam x t - dlRadialKernel 0 x t) =ᶠ[𝓝 r]
      fun x ↦ (4 * Real.pi)⁻¹ * (((x * t - 1) * (1 - 2 * x * t + x ^ 2) ^ (-(3 / 2 : ℝ))) *
        (Real.exp (-lam * Real.sqrt (1 - 2 * x * t + x ^ 2)) *
          (1 + lam * Real.sqrt (1 - 2 * x * t + x ^ 2)) - 1)) := by
    have hq_open : IsOpen {x : ℝ | 0 < 1 - 2 * x * t + x ^ 2} :=
      isOpen_lt continuous_const (by fun_prop)
    filter_upwards [hq_open.mem_nhds hq] with x (hx : 0 < 1 - 2 * x * t + x ^ 2)
    set D : ℝ := Real.sqrt (1 - 2 * x * t + x ^ 2)
    have hD : 0 < D := Real.sqrt_pos.mpr hx
    have hD_def : Real.sqrt (1 - 2 * x * t + x ^ 2) = D := rfl
    have hq_def : 1 - 2 * x * t + x ^ 2 = D ^ 2 := (Real.sq_sqrt hx.le).symm
    have h32 : (1 - 2 * x * t + x ^ 2) ^ (-(3 / 2 : ℝ)) = (D ^ 3)⁻¹ := by
      rw [hq_def, ← Real.rpow_natCast D 2, ← Real.rpow_mul hD.le,
        show ((2 : ℕ) : ℝ) * (-(3 / 2 : ℝ)) = -((3 : ℕ) : ℝ) by norm_num,
        Real.rpow_neg hD.le, Real.rpow_natCast]
    rw [dlRadialKernel_def, dlRadialKernel_def, h32]
    simp only [neg_zero, zero_mul, Real.exp_zero, one_mul, zero_div, zero_add, hD_def]
    rw [hq_def]
    field_simp [Real.pi_ne_zero, hD.ne']
    ring
  have hbase : HasDerivAt (fun x : ℝ ↦ 1 - 2 * x * t + x ^ 2) (2 * (r - t)) r :=
    (((hasDerivAt_const r (1 : ℝ)).sub (((hasDerivAt_id r).const_mul 2).mul_const t)).add
      (hasDerivAt_pow 2 r)).congr_deriv (by simp; ring)
  set q := 1 - 2 * r * t + r ^ 2
  set D := Real.sqrt q
  have hD : 0 < D := Real.sqrt_pos.mpr hq
  have hqr : HasDerivAt (fun x ↦ (1 - 2 * x * t + x ^ 2) ^ (-(3 / 2 : ℝ)))
      ((-(3 / 2 : ℝ)) * q ^ (-(5 / 2 : ℝ)) * (2 * (r - t))) r :=
    (hbase.rpow_const (p := -(3 / 2 : ℝ)) (Or.inl hq.ne')).congr_deriv
      (by rw [show -(3 / 2 : ℝ) - 1 = -(5 / 2 : ℝ) by norm_num]; ring)
  have hlin : HasDerivAt (fun x : ℝ ↦ x * t - 1) t r :=
    (((hasDerivAt_id' r).mul_const t).sub_const (1 : ℝ)).congr_deriv (one_mul t)
  have hA : HasDerivAt (fun x ↦ (x * t - 1) * (1 - 2 * x * t + x ^ 2) ^ (-(3 / 2 : ℝ)))
      (t * q ^ (-(3 / 2 : ℝ)) - 3 * (r * t - 1) * (r - t) * q ^ (-(5 / 2 : ℝ))) r :=
    (hlin.mul hqr).congr_deriv (by ring)
  have hsqrt : HasDerivAt (fun x ↦ Real.sqrt (1 - 2 * x * t + x ^ 2)) ((r - t) / D) r := by
    refine (hbase.sqrt hq.ne').congr_deriv ?_
    change (2 * (r - t)) / (2 * D) = (r - t) / D
    field_simp [hD.ne']
  have hexp : HasDerivAt (fun x ↦ Real.exp (-lam * Real.sqrt (1 - 2 * x * t + x ^ 2)))
      (Real.exp (-lam * D) * (-lam * (r - t) / D)) r :=
    ((hsqrt.const_mul (-lam)).exp).congr_deriv (by ring)
  have h1u : HasDerivAt (fun x ↦ 1 + lam * Real.sqrt (1 - 2 * x * t + x ^ 2))
      (lam * (r - t) / D) r :=
    ((hsqrt.const_mul lam).const_add (1 : ℝ)).congr_deriv (by ring)
  have hB : HasDerivAt (fun x ↦ Real.exp (-lam * Real.sqrt (1 - 2 * x * t + x ^ 2)) *
        (1 + lam * Real.sqrt (1 - 2 * x * t + x ^ 2)) - 1)
      (-(lam ^ 2) * (r - t) * Real.exp (-lam * D)) r := by
    refine ((hexp.mul h1u).sub_const (1 : ℝ)).congr_deriv ?_
    change Real.exp (-lam * D) * (-lam * (r - t) / D) * (1 + lam * D) +
        Real.exp (-lam * D) * (lam * (r - t) / D) = -(lam ^ 2) * (r - t) * Real.exp (-lam * D)
    field_simp [hD.ne']; ring
  have hev' :
      (fun x ↦ dlRadialKernel lam x t - dlRadialKernel 0 x t) =ᶠ[𝓝 r]
        (4 * Real.pi)⁻¹ •
          ((fun x ↦ (x * t - 1) * (1 - 2 * x * t + x ^ 2) ^ (-(3 / 2 : ℝ))) *
            fun x ↦ Real.exp (-lam * Real.sqrt (1 - 2 * x * t + x ^ 2)) *
              (1 + lam * Real.sqrt (1 - 2 * x * t + x ^ 2)) - 1) := by
    filter_upwards [hev] with x hx
    simpa only [Pi.smul_apply, Pi.mul_apply, smul_eq_mul] using hx
  exact (((hA.mul hB).const_mul (4 * Real.pi)⁻¹).congr_of_eventuallyEq hev').congr_deriv
    (by dsimp [dlDiffDerivKernel]; ring)

private lemma abs_dlDiffDerivKernel_le {lam : ℝ} (hlam : 0 ≤ lam) {r t : ℝ} (hr : 1 / 2 ≤ r)
    (ht : t ∈ Set.Ioo (-1 : ℝ) 1) :
    |dlDiffDerivKernel lam r t| ≤ (3 * lam ^ 2 / (4 * Real.pi)) * (Real.sqrt (1 - t))⁻¹ := by
  have hq : 0 < 1 - 2 * r * t + r ^ 2 := quad_pos_of_ge_half_lt_one hr ht.2
  set q := 1 - 2 * r * t + r ^ 2
  set D := Real.sqrt q
  have hD : 0 < D := Real.sqrt_pos.mpr hq
  have hq_def : q = D ^ 2 := (Real.sq_sqrt hq.le).symm
  have hD_ge : Real.sqrt (1 - t) ≤ D := Real.sqrt_le_sqrt (quad_ge_one_sub hr ht.2.le)
  have hDinv : D⁻¹ ≤ (Real.sqrt (1 - t))⁻¹ :=
    inv_anti₀ (Real.sqrt_pos.mpr (sub_pos.mpr ht.2)) hD_ge
  have h32 : q ^ (-(3 / 2 : ℝ)) = D⁻¹ ^ 3 := by
    rw [hq_def, ← Real.rpow_natCast D 2, ← Real.rpow_mul hD.le,
      show ((2 : ℕ) : ℝ) * (-(3 / 2 : ℝ)) = -((3 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg hD.le, Real.rpow_natCast, inv_pow]
  have h52 : q ^ (-(5 / 2 : ℝ)) = D⁻¹ ^ 5 := by
    rw [hq_def, ← Real.rpow_natCast D 2, ← Real.rpow_mul hD.le,
      show ((2 : ℕ) : ℝ) * (-(5 / 2 : ℝ)) = -((5 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg hD.le, Real.rpow_natCast, inv_pow]
  have hB1 : 0 ≤ 1 - Real.exp (-lam * D) * (1 + lam * D) := by
    rw [neg_mul]; exact one_sub_exp_neg_mul_one_add_nonneg (mul_nonneg hlam hD.le)
  have hB2 : |Real.exp (-lam * D) * (1 + lam * D) - 1| ≤ (lam * D) ^ 2 / 2 := by
    rw [abs_sub_comm, abs_of_nonneg hB1, neg_mul]
    exact one_sub_exp_neg_mul_one_add_le (mul_nonneg hlam hD.le)
  have ht1 : |t| ≤ 1 := abs_le.mpr (Set.Ioo_subset_Icc_self ht)
  have hrt : |r * t - 1| ≤ D := abs_mul_sub_one_le_sqrt_quad r (Set.Ioo_subset_Icc_self ht)
  have hsub : |r - t| ≤ D := abs_sub_le_sqrt_quad r (Set.Ioo_subset_Icc_self ht)
  have hexp : Real.exp (-lam * D) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hterm1 : |t * q ^ (-(3 / 2 : ℝ)) - 3 * (r * t - 1) * (r - t) * q ^ (-(5 / 2 : ℝ))| ≤
      4 * D⁻¹ ^ 3 := by
    rw [h32, h52]
    calc |t * D⁻¹ ^ 3 - 3 * (r * t - 1) * (r - t) * D⁻¹ ^ 5|
        ≤ |t * D⁻¹ ^ 3| + |3 * (r * t - 1) * (r - t) * D⁻¹ ^ 5| := abs_sub _ _
      _ = |t| * D⁻¹ ^ 3 + 3 * |r * t - 1| * |r - t| * D⁻¹ ^ 5 := by
          simp only [abs_mul, abs_pow, abs_of_nonneg (inv_nonneg.mpr hD.le),
            abs_of_pos (by norm_num : (0 : ℝ) < 3)]
      _ ≤ 1 * D⁻¹ ^ 3 + 3 * D * D * D⁻¹ ^ 5 := by gcongr
      _ = 4 * D⁻¹ ^ 3 := by field_simp [hD.ne']; ring
  have hterm2 : |(r * t - 1) * q ^ (-(3 / 2 : ℝ)) * (-(lam ^ 2) * (r - t) * Real.exp (-lam * D))| ≤
      lam ^ 2 * D⁻¹ := by
    rw [h32, abs_mul, abs_mul, abs_mul, abs_mul, abs_neg, abs_of_nonneg (sq_nonneg lam),
      abs_of_pos (Real.exp_pos _), abs_of_nonneg (pow_nonneg (inv_nonneg.mpr hD.le) 3)]
    calc |r * t - 1| * D⁻¹ ^ 3 * (lam ^ 2 * |r - t| * Real.exp (-lam * D))
        ≤ D * D⁻¹ ^ 3 * (lam ^ 2 * D * 1) := by gcongr
      _ = lam ^ 2 * D⁻¹ := by field_simp [hD.ne']
  dsimp only [dlDiffDerivKernel]
  rw [abs_div, abs_of_pos (by positivity : 0 < 4 * Real.pi)]
  calc |(t * q ^ (-(3 / 2 : ℝ)) - 3 * (r * t - 1) * (r - t) * q ^ (-(5 / 2 : ℝ))) *
          (Real.exp (-lam * D) * (1 + lam * D) - 1) +
        (r * t - 1) * q ^ (-(3 / 2 : ℝ)) * (-(lam ^ 2) * (r - t) * Real.exp (-lam * D))| /
        (4 * Real.pi)
      ≤ (4 * D⁻¹ ^ 3 * ((lam * D) ^ 2 / 2) + lam ^ 2 * D⁻¹) / (4 * Real.pi) := by
          gcongr
          exact (abs_add_le _ _).trans (add_le_add
            ((abs_mul _ _).trans_le (mul_le_mul hterm1 hB2 (abs_nonneg _) (by positivity)))
            hterm2)
    _ = (3 * lam ^ 2 / (4 * Real.pi)) * D⁻¹ := by field_simp [Real.pi_ne_zero, hD.ne']; ring
    _ ≤ (3 * lam ^ 2 / (4 * Real.pi)) * (Real.sqrt (1 - t))⁻¹ := by gcongr

/-- Continuity of `deriv (dlRad n lam - dlRad n 0)` at `r = 1`, implying `[∂_r DL_λ] = 0`. -/
theorem tendsto_deriv_dlRad_nhds (n : ℕ) {lam : ℝ} (hlam : 0 ≤ lam) :
    ∃ L : ℝ, Tendsto (deriv (dlRad n lam)) (𝓝[>] 1) (𝓝 L) ∧
      Tendsto (deriv (dlRad n lam)) (𝓝[<] 1) (𝓝 L) := by
  let φ : ℝ → ℝ := fun r ↦ dlRad n lam r - dlRad n 0 r
  let F (r t : ℝ) := (Polynomial.legendre n).eval t *
    (dlRadialKernel lam r t - dlRadialKernel 0 r t)
  let F' (r t : ℝ) := (Polynomial.legendre n).eval t * dlDiffDerivKernel lam r t
  have hP : ContinuousOn (fun t : ℝ ↦ (Polynomial.legendre n).eval t) (Set.uIcc (-1) 1) :=
    (Polynomial.legendre n).continuous.continuousOn
  have hφ_eq (r : ℝ) (hr : 1 / 2 ≤ r) :
      φ r = 2 * Real.pi * ∫ t in (-1 : ℝ)..1, F r t := by
    have h1 : IntervalIntegrable (dlRadialKernel lam r) volume (-1) 1 := by
      by_cases hr1 : r = 1
      · subst hr1; exact intervalIntegrable_dlRadialKernel_one hlam
      · exact intervalIntegrable_dlRadialKernel lam (by linarith) hr1
    have h2 : IntervalIntegrable (dlRadialKernel 0 r) volume (-1) 1 := by
      by_cases hr1 : r = 1
      · subst hr1; exact intervalIntegrable_dlRadialKernel_one le_rfl
      · exact intervalIntegrable_dlRadialKernel 0 (by linarith) hr1
    dsimp only [φ]
    rw [dlRad_def, dlRad_def, MvPolynomial.funkHeckeEigenvalue_def,
      MvPolynomial.funkHeckeEigenvalue_def, ← mul_sub,
      ← intervalIntegral.integral_sub (h1.continuousOn_mul hP) (h2.continuousOn_mul hP)]
    congr 1; refine intervalIntegral.integral_congr fun t _ ↦ ?_; dsimp [F]; ring
  have hF'_cont : ContinuousOn (Function.uncurry F')
      (Set.Icc (1 / 2 : ℝ) 2 ×ˢ Set.Ioo (-1 : ℝ) 1) := by
    have hq_pos : ∀ p ∈ Set.Icc (1 / 2 : ℝ) 2 ×ˢ Set.Ioo (-1 : ℝ) 1,
        0 < 1 - 2 * p.1 * p.2 + p.1 ^ 2 := fun p hp ↦
      quad_pos_of_ge_half_lt_one hp.1.1 hp.2.2
    have hq : Continuous (fun p : ℝ × ℝ ↦ 1 - 2 * p.1 * p.2 + p.1 ^ 2) := by fun_prop
    have hD : Continuous (fun p : ℝ × ℝ ↦ Real.sqrt (1 - 2 * p.1 * p.2 + p.1 ^ 2)) :=
      Real.continuous_sqrt.comp hq
    have h32 : ContinuousOn (fun p : ℝ × ℝ ↦ (1 - 2 * p.1 * p.2 + p.1 ^ 2) ^ (-(3 / 2 : ℝ)))
        (Set.Icc (1 / 2 : ℝ) 2 ×ˢ Set.Ioo (-1 : ℝ) 1) :=
      ContinuousOn.rpow_const hq.continuousOn fun p hp ↦ Or.inl (hq_pos p hp).ne'
    have h52 : ContinuousOn (fun p : ℝ × ℝ ↦ (1 - 2 * p.1 * p.2 + p.1 ^ 2) ^ (-(5 / 2 : ℝ)))
        (Set.Icc (1 / 2 : ℝ) 2 ×ˢ Set.Ioo (-1 : ℝ) 1) :=
      ContinuousOn.rpow_const hq.continuousOn fun p hp ↦ Or.inl (hq_pos p hp).ne'
    have hK' : ContinuousOn (fun p : ℝ × ℝ ↦ dlDiffDerivKernel lam p.1 p.2)
        (Set.Icc (1 / 2 : ℝ) 2 ×ˢ Set.Ioo (-1 : ℝ) 1) := by
      have heq : (fun p : ℝ × ℝ ↦ dlDiffDerivKernel lam p.1 p.2) = fun p ↦
          (((p.2 * (1 - 2 * p.1 * p.2 + p.1 ^ 2) ^ (-(3 / 2 : ℝ)) -
            3 * (p.1 * p.2 - 1) * (p.1 - p.2) * (1 - 2 * p.1 * p.2 + p.1 ^ 2) ^ (-(5 / 2 : ℝ))) *
              (Real.exp (-lam * Real.sqrt (1 - 2 * p.1 * p.2 + p.1 ^ 2)) *
                (1 + lam * Real.sqrt (1 - 2 * p.1 * p.2 + p.1 ^ 2)) - 1)) +
            (p.1 * p.2 - 1) * (1 - 2 * p.1 * p.2 + p.1 ^ 2) ^ (-(3 / 2 : ℝ)) *
              (-(lam ^ 2) * (p.1 - p.2) *
                Real.exp (-lam * Real.sqrt (1 - 2 * p.1 * p.2 + p.1 ^ 2)))) /
            (4 * Real.pi) := rfl
      rw [heq]
      refine ContinuousOn.div_const (ContinuousOn.add ?_ ?_) (4 * Real.pi)
      · exact ((continuousOn_snd.mul h32).sub
          (((continuousOn_const.mul ((continuousOn_fst.mul continuousOn_snd).sub
            continuousOn_const)).mul (continuousOn_fst.sub continuousOn_snd)).mul h52)).mul
          (((Real.continuous_exp.comp (continuous_const.mul hD)).continuousOn.mul
            (continuousOn_const.add (continuous_const.mul hD).continuousOn)).sub continuousOn_const)
      · exact (((continuousOn_fst.mul continuousOn_snd).sub continuousOn_const).mul h32).mul
          ((continuousOn_const.mul (continuousOn_fst.sub continuousOn_snd)).mul
            (Real.continuous_exp.comp (continuous_const.mul hD)).continuousOn)
    exact ((Polynomial.legendre n).continuous.comp continuous_snd).continuousOn.mul hK'
  have hI_bound : IntervalIntegrable
      (fun t : ℝ ↦ (3 * lam ^ 2 / (4 * Real.pi)) * (Real.sqrt (1 - t))⁻¹) volume (-1) 1 :=
    intervalIntegrable_inv_sqrt_one_sub.const_mul _
  have hderiv_at : ∀ r ∈ Set.Ioo (1 / 2 : ℝ) 2,
      HasDerivAt φ (2 * Real.pi * ∫ t in (-1 : ℝ)..1, F' r t) r := fun r hr ↦ by
    let δ : ℝ := min (r - 1 / 2) (2 - r) / 2
    have hδ : 0 < δ := div_pos (lt_min (sub_pos.mpr hr.1) (sub_pos.mpr hr.2)) zero_lt_two
    have hsub : Metric.closedBall r δ ⊆ Set.Icc (1 / 2 : ℝ) 2 := fun x hx ↦ by
      have hd := abs_le.mp (by simpa [Real.dist_eq] using Metric.mem_closedBall.mp hx : |x - r| ≤ δ)
      have h1 : δ ≤ (r - 1 / 2) / 2 := div_le_div_of_nonneg_right (min_le_left _ _) zero_le_two
      have h2 : δ ≤ (2 - r) / 2 := div_le_div_of_nonneg_right (min_le_right _ _) zero_le_two
      exact ⟨by linarith, by linarith⟩
    have hI_F : ∀ x ∈ Metric.closedBall r δ,
        AEStronglyMeasurable (F x) (volume.restrict (Set.uIoc (-1) 1)) := fun x hx ↦ by
      rw [uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
      have h1_int : IntervalIntegrable (dlRadialKernel lam x) volume (-1) 1 := by
        by_cases hx1 : x = 1
        · rw [hx1]; exact intervalIntegrable_dlRadialKernel_one hlam
        · exact intervalIntegrable_dlRadialKernel lam (by linarith [(hsub hx).1]) hx1
      have h2_int : IntervalIntegrable (dlRadialKernel 0 x) volume (-1) 1 := by
        by_cases hx1 : x = 1
        · rw [hx1]; exact intervalIntegrable_dlRadialKernel_one le_rfl
        · exact intervalIntegrable_dlRadialKernel 0 (by linarith [(hsub hx).1]) hx1
      have h1 := ((intervalIntegrable_iff_integrableOn_Ioc_of_le
        (by norm_num : (-1 : ℝ) ≤ 1)).mp (h1_int.continuousOn_mul hP)).1
      have h2 := ((intervalIntegrable_iff_integrableOn_Ioc_of_le
        (by norm_num : (-1 : ℝ) ≤ 1)).mp (h2_int.continuousOn_mul hP)).1
      exact (h1.sub h2).congr (Eventually.of_forall fun t ↦ by
        simp only [Pi.sub_apply, F]
        ring)
    have hInt_r : IntervalIntegrable (F r) volume (-1) 1 := by
      have h1 : IntervalIntegrable (dlRadialKernel lam r) volume (-1) 1 := by
        by_cases hr1 : r = 1
        · rw [hr1]; exact intervalIntegrable_dlRadialKernel_one hlam
        · exact intervalIntegrable_dlRadialKernel lam (by linarith [hr.1]) hr1
      have h2 : IntervalIntegrable (dlRadialKernel 0 r) volume (-1) 1 := by
        by_cases hr1 : r = 1
        · rw [hr1]; exact intervalIntegrable_dlRadialKernel_one le_rfl
        · exact intervalIntegrable_dlRadialKernel 0 (by linarith [hr.1]) hr1
      exact ((h1.sub h2).continuousOn_mul hP).congr_ae (ae_of_all _ fun t ↦ by dsimp only [F])
    have hd := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
      (a := (-1 : ℝ)) (b := 1) (x₀ := r) (s := Metric.closedBall r δ)
      (bound := fun t ↦ (3 * lam ^ 2 / (4 * Real.pi)) * (Real.sqrt (1 - t))⁻¹)
      (Metric.closedBall_mem_nhds r hδ)
      (by
        filter_upwards [Metric.closedBall_mem_nhds r hδ] with x hx
        exact hI_F x hx)
      hInt_r
      (by
        rw [uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1), ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
        exact (hF'_cont.comp (continuousOn_const.prodMk continuousOn_id)
          fun t ht ↦ ⟨Set.Ioo_subset_Icc_self hr, ht⟩).aestronglyMeasurable measurableSet_Ioo)
      (by
        filter_upwards [ae_ne_one] with t ht1 hmem x hx
        rw [uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hmem
        have ht : t ∈ Set.Ioo (-1 : ℝ) 1 := ⟨hmem.1, lt_of_le_of_ne hmem.2 ht1⟩
        dsimp only [F']
        rw [Real.norm_eq_abs, abs_mul]
        exact (mul_le_mul (legendre_abs_le_one n (Set.Ioo_subset_Icc_self ht))
          (abs_dlDiffDerivKernel_le hlam (hsub hx).1 ht) (abs_nonneg _) zero_le_one).trans_eq
          (one_mul _))
      hI_bound
      (by
        filter_upwards [ae_ne_one] with t ht1 hmem x hx
        rw [uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hmem
        have hlt : t < 1 := lt_of_le_of_ne hmem.2 ht1
        have hq := quad_pos_of_ge_half_lt_one (hsub hx).1 hlt
        exact (hasDerivAt_dlRadialKernel_sub_zero hq).const_mul ((Polynomial.legendre n).eval t))).2
    have hφ_ev : φ =ᶠ[𝓝 r] fun x ↦ 2 * Real.pi * ∫ t in (-1 : ℝ)..1, F x t := by
      filter_upwards [Ioo_mem_nhds hr.1 hr.2] with x hx
      exact hφ_eq x hx.1.le
    exact (hd.const_mul (2 * Real.pi)).congr_of_eventuallyEq hφ_ev
  have hderiv_eq : ∀ r ∈ Set.Ioo (1 / 2 : ℝ) 2,
      deriv φ r = 2 * Real.pi * ∫ t in (-1 : ℝ)..1, F' r t := fun r hr ↦ (hderiv_at r hr).deriv
  have hF'_dom : Tendsto (fun r : ℝ ↦ ∫ t in Set.Ioc (-1 : ℝ) 1, F' r t) (𝓝 1)
      (𝓝 (∫ t in Set.Ioc (-1 : ℝ) 1, F' 1 t)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (bound := fun t ↦ (3 * lam ^ 2 / (4 * Real.pi)) * (Real.sqrt (1 - t))⁻¹) ?_ ?_
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (-1 : ℝ) ≤ 1)).mp
        hI_bound) ?_
    · filter_upwards [Ioo_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2)]
        with r hr
      rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      exact (hF'_cont.comp (continuousOn_const.prodMk continuousOn_id)
        fun t ht ↦ ⟨Set.Ioo_subset_Icc_self hr, ht⟩).aestronglyMeasurable measurableSet_Ioo
    · filter_upwards [Ioo_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2)]
        with r hr
      filter_upwards [ae_Ioo_of_Ioc] with t ht
      dsimp only [F']
      rw [Real.norm_eq_abs, abs_mul]
      exact (mul_le_mul (legendre_abs_le_one n (Set.Ioo_subset_Icc_self ht))
        (abs_dlDiffDerivKernel_le hlam hr.1.le ht) (abs_nonneg _) zero_le_one).trans_eq
        (one_mul _)
    · filter_upwards [ae_Ioo_of_Ioc] with t ht
      exact ((hF'_cont.comp (continuousOn_id.prodMk continuousOn_const)
        (fun _ hr ↦ ⟨hr, ht⟩)).continuousAt (Icc_mem_nhds (by norm_num) (by norm_num))).tendsto
  have hderiv_φ_lim : Tendsto (deriv φ) (𝓝 1) (𝓝 (deriv φ 1)) := by
    have h1 := hderiv_eq 1 ⟨by norm_num, by norm_num⟩
    rw [h1, intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    refine (hF'_dom.const_mul (2 * Real.pi)).congr' ?_
    filter_upwards [Ioo_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2)]
      with r hr
    rw [hderiv_eq r hr, intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  have hsplit : ∀ r ∈ Set.Ioo (1 / 2 : ℝ) 2 \ {1},
      deriv (dlRad n lam) r = deriv φ r + deriv (dlRad n 0) r := fun r hr ↦ by
    have hI : IsOpen (Set.Ioi (0 : ℝ) \ {1} : Set ℝ) := isOpen_Ioi.sdiff isClosed_singleton
    have hrI : r ∈ Set.Ioi (0 : ℝ) \ {1} :=
      ⟨(by norm_num : (0 : ℝ) < 1 / 2).trans hr.1.1, hr.2⟩
    have hd_lam : HasDerivAt (dlRad n lam) (deriv (dlRad n lam) r) r :=
      (((contDiffOn_dlRad n lam).contDiffAt (hI.mem_nhds hrI)).differentiableAt
        (by simp)).hasDerivAt
    have hd_0 : HasDerivAt (dlRad n 0) (deriv (dlRad n 0) r) r :=
      (((contDiffOn_dlRad n 0).contDiffAt (hI.mem_nhds hrI)).differentiableAt
        (by simp)).hasDerivAt
    have hd_φ : HasDerivAt φ (deriv φ r) r := by
      have hd := hderiv_at r hr.1
      rwa [← hderiv_eq r hr.1] at hd
    have h1 : HasDerivAt (dlRad n lam) (deriv φ r + deriv (dlRad n 0) r) r :=
      (hd_φ.add hd_0).congr_of_eventuallyEq (Eventually.of_forall fun x ↦ by
        exact (sub_add_cancel (dlRad n lam x) (dlRad n 0 x)).symm)
    exact hd_lam.unique h1
  refine ⟨deriv φ 1 + -((n : ℝ) * ((n : ℝ) + 1) / (2 * (n : ℝ) + 1)), ?_, ?_⟩
  · refine ((hderiv_φ_lim.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 1))).add
      (tendsto_deriv_dlRad_zero_nhdsGT n)).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (1 : ℝ) < 2)] with r hr
    exact (hsplit r ⟨⟨by linarith [hr.1], hr.2⟩, hr.1.ne'⟩).symm
  · refine ((hderiv_φ_lim.mono_left (nhdsWithin_le_nhds (s := Set.Iio 1))).add
      (tendsto_deriv_dlRad_zero_nhdsLT n)).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (1 / 2 : ℝ) < 1)] with r hr
    exact (hsplit r ⟨⟨hr.1, by linarith [hr.2]⟩, hr.2.ne⟩).symm

end RadialJumps

end Papers.arxiv_2104_14068

end
