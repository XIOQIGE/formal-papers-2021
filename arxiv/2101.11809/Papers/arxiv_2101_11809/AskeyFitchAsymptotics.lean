module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: N. H. Bingham, Tasmin L. Symons, "Integral
   Representations of Ultraspherical Polynomials II", arXiv:2101.11809 (v1),
   https://arxiv.org/abs/2101.11809v1. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_11809.BinghamKernels

import PaperLib.Analysis.OrthogonalPolynomials.GegenbauerClassical
import PaperLib.Analysis.OrthogonalPolynomials.GegenbauerLaplace
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Asymptotic Decay and $r = 1$ Summability of the Askey–Fitch Series

Establishes the polynomial-growth bound $\omega_n^\nu = O(n^{2\nu})$ on the ultraspherical
normalization weights and the Laplace-integral decay bound $|W_n^\mu(x)| = O(n^{-\mu})$ for
interior points $x \in (-1, 1)$, proving absolute summability of the boundary $r = 1$
Askey–Fitch series $\sum_{n=0}^\infty \omega_n^\nu W_n^\lambda(x) W_n^\nu(y)$ for $0 < \nu$,
$\nu + 1 < \lambda$, and $x, y \in (-1, 1)$ (Eq. (2.4), Theorem 3.1).

## Main declarations

* `Papers.«arxiv-2101.11809».summable_askeyFitch_series_r_one`: absolute summability of the
  $r = 1$ Askey–Fitch series for $0 < \nu$, $\nu + 1 < \lambda$, and $x, y \in (-1, 1)$.
-/

public section

noncomputable section

open Filter Finset MeasureTheory Polynomial Set
open scoped Nat Topology

namespace Papers.arxiv_2101_11809

private lemma ultrasphericalWeight_eq_prod {ν : ℝ} (hν : 0 < ν) (n : ℕ) :
    ultrasphericalWeight ν n =
      (((n : ℝ) + ν) / ν) * ∏ j ∈ range n, ((j : ℝ) + 2 * ν) / ((j : ℝ) + 1) := by
  rw [ultrasphericalWeight_def]
  congr 1
  induction n with
  | zero =>
    have hGm : Real.Gamma (2 * ν) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    simp [hGm]
  | succ m ih =>
    rw [Finset.prod_range_succ, ← ih, Nat.cast_succ,
      show (m : ℝ) + 1 + 2 * ν = ((m : ℝ) + 2 * ν) + 1 by ring,
      Real.Gamma_add_one (by linarith [Nat.cast_nonneg (α := ℝ) m]), Nat.factorial_succ,
      Nat.cast_mul, Nat.cast_succ]
    have hGm : Real.Gamma (2 * ν) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    have hmf : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
    have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hGm, hmf, hm1]

private lemma harmonic_sum_bounds {n : ℕ} (hn : 1 ≤ n) :
    Real.log (n : ℝ) ≤ ∑ j ∈ range n, (1 : ℝ) / ((j : ℝ) + 1) ∧
      ∑ j ∈ range n, (1 : ℝ) / ((j : ℝ) + 1) ≤ 1 + Real.log (n : ℝ) := by
  have hlow_step : ∀ j : ℕ,
      Real.log ((j : ℝ) + 2) - Real.log ((j : ℝ) + 1) ≤ 1 / ((j : ℝ) + 1) := by
    intro j
    have hj1 : 0 < (j : ℝ) + 1 := by positivity
    have hj2 : 0 < (j : ℝ) + 2 := by positivity
    have hexp := Real.add_one_le_exp (1 / ((j : ℝ) + 1))
    have hrat : ((j : ℝ) + 2) / ((j : ℝ) + 1) ≤ Real.exp (1 / ((j : ℝ) + 1)) := by
      have heq : 1 / ((j : ℝ) + 1) + 1 = ((j : ℝ) + 2) / ((j : ℝ) + 1) := by
        field_simp [hj1.ne']; ring
      rwa [heq] at hexp
    have hlog := Real.log_le_log (div_pos hj2 hj1) hrat
    rw [Real.log_div hj2.ne' hj1.ne', Real.log_exp] at hlog
    linarith
  have hlow : Real.log (n : ℝ) ≤ ∑ j ∈ range n, (1 : ℝ) / ((j : ℝ) + 1) := by
    have hsum := Finset.sum_le_sum fun j (_ : j ∈ range n) ↦ hlow_step j
    have htel : ∑ j ∈ range n, (Real.log ((j : ℝ) + 2) - Real.log ((j : ℝ) + 1)) =
        Real.log ((n : ℝ) + 1) := by
      have h1 := Finset.sum_range_sub (fun k : ℕ ↦ Real.log ((k : ℝ) + 1)) n
      simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, zero_add, Real.log_one, sub_zero,
        add_assoc] at h1
      rw [show (1 : ℝ) + 1 = 2 by norm_num] at h1
      exact h1
    rw [htel] at hsum
    have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    exact (Real.log_le_log hn_pos (by linarith)).trans hsum
  have hup_step : ∀ k : ℕ,
      1 / ((k : ℝ) + 2) ≤ Real.log ((k : ℝ) + 2) - Real.log ((k : ℝ) + 1) := by
    intro k
    have hk1 : 0 < (k : ℝ) + 1 := by positivity
    have hk2 : 0 < (k : ℝ) + 2 := by positivity
    have hexp := Real.add_one_le_exp (-1 / ((k : ℝ) + 2))
    have hrat : ((k : ℝ) + 1) / ((k : ℝ) + 2) ≤ Real.exp (-1 / ((k : ℝ) + 2)) := by
      have heq : -1 / ((k : ℝ) + 2) + 1 = ((k : ℝ) + 1) / ((k : ℝ) + 2) := by
        field_simp [hk2.ne']; ring
      rwa [heq] at hexp
    have hlog := Real.log_le_log (div_pos hk1 hk2) hrat
    rw [Real.log_div hk1.ne' hk2.ne', Real.log_exp] at hlog
    have hneg : -1 / ((k : ℝ) + 2) = -(1 / ((k : ℝ) + 2)) := by ring
    rw [hneg] at hlog
    linarith
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hsum := Finset.sum_le_sum fun k (_ : k ∈ range m) ↦ hup_step k
  have htel : ∑ k ∈ range m, (Real.log ((k : ℝ) + 2) - Real.log ((k : ℝ) + 1)) =
      Real.log (((m + 1 : ℕ) : ℝ)) := by
    have h1 := Finset.sum_range_sub (fun k : ℕ ↦ Real.log ((k : ℝ) + 1)) m
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, zero_add, Real.log_one, sub_zero,
      add_assoc] at h1
    rw [show (1 : ℝ) + 1 = 2 by norm_num] at h1
    have hcast : Real.log ((m : ℝ) + 1) = Real.log (((m + 1 : ℕ) : ℝ)) := by push_cast; ring
    rw [h1, hcast]
  rw [htel] at hsum
  have hlow_rw : Real.log (((m + 1 : ℕ) : ℝ)) ≤
      ∑ k ∈ range m, (1 : ℝ) / ((k : ℝ) + 2) + 1 := by
    have h1 := hlow
    rw [Finset.sum_range_succ'] at h1
    simp only [Nat.cast_zero, zero_add, div_one] at h1
    have hshift : ∑ k ∈ range m, (1 : ℝ) / (((k + 1 : ℕ) : ℝ) + 1) =
        ∑ k ∈ range m, (1 : ℝ) / ((k : ℝ) + 2) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      push_cast; ring
    rwa [hshift] at h1
  rw [Finset.sum_range_succ']
  simp only [Nat.cast_zero, zero_add, div_one]
  have hshift : ∑ k ∈ range m, (1 : ℝ) / (((k + 1 : ℕ) : ℝ) + 1) =
      ∑ k ∈ range m, (1 : ℝ) / ((k : ℝ) + 2) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    push_cast; ring
  rw [hshift]
  exact ⟨hlow_rw, by linarith⟩

private lemma prod_range_le_prod_range {f g : ℕ → ℝ} (n : ℕ)
    (hf : ∀ j, 0 ≤ f j) (hfg : ∀ j, f j ≤ g j) :
    ∏ j ∈ range n, f j ≤ ∏ j ∈ range n, g j := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ]
    exact mul_le_mul ih (hfg m) (hf m)
      (Finset.prod_nonneg fun j _ ↦ (hf j).trans (hfg j))

private lemma ultrasphericalWeight_le_mul_rpow {ν : ℝ} (hν : 0 < ν) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ultrasphericalWeight ν n ≤ C * (n : ℝ) ^ (2 * ν) := by
  refine ⟨((1 + ν) / ν) * max 1 (Real.exp (2 * ν - 1)), by positivity, fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn_ge_one : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  rw [ultrasphericalWeight_eq_prod hν n]
  have hpref : ((n : ℝ) + ν) / ν ≤ ((1 + ν) / ν) * (n : ℝ) := by
    rw [div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ hν.le
    nlinarith
  have hprod_le : ∏ j ∈ range n, ((j : ℝ) + 2 * ν) / ((j : ℝ) + 1) ≤
      Real.exp ((2 * ν - 1) * ∑ j ∈ range n, (1 : ℝ) / ((j : ℝ) + 1)) := by
    calc ∏ j ∈ range n, ((j : ℝ) + 2 * ν) / ((j : ℝ) + 1)
        ≤ ∏ j ∈ range n, Real.exp ((2 * ν - 1) / ((j : ℝ) + 1)) := by
          refine prod_range_le_prod_range n (fun j ↦ by positivity) fun j ↦ ?_
          have hj1 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
          have heq : ((j : ℝ) + 2 * ν) / ((j : ℝ) + 1) = (2 * ν - 1) / ((j : ℝ) + 1) + 1 := by
            field_simp [hj1.ne']; ring
          rw [heq]
          exact Real.add_one_le_exp _
      _ = Real.exp (∑ j ∈ range n, (2 * ν - 1) / ((j : ℝ) + 1)) := by
          rw [Real.exp_sum]
      _ = Real.exp ((2 * ν - 1) * ∑ j ∈ range n, (1 : ℝ) / ((j : ℝ) + 1)) := by
          congr 1; rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
  obtain ⟨hh_low, hh_up⟩ := harmonic_sum_bounds hn
  have hexp_le : Real.exp ((2 * ν - 1) * ∑ j ∈ range n, (1 : ℝ) / ((j : ℝ) + 1)) ≤
      max 1 (Real.exp (2 * ν - 1)) * (n : ℝ) ^ (2 * ν - 1) := by
    by_cases h2ν : 0 ≤ 2 * ν - 1
    · have hmul : (2 * ν - 1) * ∑ j ∈ range n, (1 : ℝ) / ((j : ℝ) + 1) ≤
          (2 * ν - 1) + Real.log (n : ℝ) * (2 * ν - 1) := by
        nlinarith
      calc Real.exp ((2 * ν - 1) * ∑ j ∈ range n, (1 : ℝ) / ((j : ℝ) + 1))
          ≤ Real.exp ((2 * ν - 1) + Real.log (n : ℝ) * (2 * ν - 1)) :=
            Real.exp_le_exp.mpr hmul
        _ = Real.exp (2 * ν - 1) * (n : ℝ) ^ (2 * ν - 1) := by
            rw [Real.exp_add, Real.rpow_def_of_pos hn_pos]
        _ ≤ max 1 (Real.exp (2 * ν - 1)) * (n : ℝ) ^ (2 * ν - 1) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hn_pos.le _)
    · push Not at h2ν
      have hmul : (2 * ν - 1) * ∑ j ∈ range n, (1 : ℝ) / ((j : ℝ) + 1) ≤
          Real.log (n : ℝ) * (2 * ν - 1) := by
        nlinarith
      calc Real.exp ((2 * ν - 1) * ∑ j ∈ range n, (1 : ℝ) / ((j : ℝ) + 1))
          ≤ Real.exp (Real.log (n : ℝ) * (2 * ν - 1)) := Real.exp_le_exp.mpr hmul
        _ = 1 * (n : ℝ) ^ (2 * ν - 1) := by rw [one_mul, Real.rpow_def_of_pos hn_pos]
        _ ≤ max 1 (Real.exp (2 * ν - 1)) * (n : ℝ) ^ (2 * ν - 1) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hn_pos.le _)
  have hprod_nn : 0 ≤ ∏ j ∈ range n, ((j : ℝ) + 2 * ν) / ((j : ℝ) + 1) :=
    Finset.prod_nonneg fun j _ ↦ by positivity
  calc (((n : ℝ) + ν) / ν) * ∏ j ∈ range n, ((j : ℝ) + 2 * ν) / ((j : ℝ) + 1)
      ≤ (((1 + ν) / ν) * (n : ℝ)) *
          (max 1 (Real.exp (2 * ν - 1)) * (n : ℝ) ^ (2 * ν - 1)) :=
        mul_le_mul hpref (hprod_le.trans hexp_le) hprod_nn (by positivity)
    _ = ((1 + ν) / ν) * max 1 (Real.exp (2 * ν - 1)) * ((n : ℝ) * (n : ℝ) ^ (2 * ν - 1)) := by
        ring
    _ = ((1 + ν) / ν) * max 1 (Real.exp (2 * ν - 1)) * (n : ℝ) ^ (2 * ν) := by
        congr 1
        nth_rw 1 [← Real.rpow_one (n : ℝ)]
        rw [← Real.rpow_add hn_pos]
        congr 1; ring

private lemma abs_eval_ultrasphericalW_le_mul_rpow {μ x : ℝ} (hμ : 0 < μ)
    (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → |(ultrasphericalW μ n).eval x| ≤ C * (n : ℝ) ^ (-μ) := by
  set a : ℝ := 1 - x ^ 2
  have ha_pos : 0 < a := by dsimp only [a]; nlinarith [hx.1, hx.2]
  set cμ : ℝ := Real.Gamma (μ - 1 / 2 + 1) / (Real.sqrt Real.pi * Real.Gamma (μ - 1 / 2 + 1 / 2))
  have hcμ_pos : 0 < cμ := by
    dsimp only [cμ]
    have := Real.Gamma_pos_of_pos (by linarith : 0 < μ - 1 / 2 + 1)
    have := Real.Gamma_pos_of_pos (by linarith : 0 < μ - 1 / 2 + 1 / 2)
    have := Real.sqrt_pos.mpr Real.pi_pos
    positivity
  set M : ℝ := max 1 ((2 : ℝ) ^ (μ - 1))
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨2 * cμ * M * (2 / a) ^ μ * Real.Gamma μ,
    by have := Real.Gamma_pos_of_pos hμ; positivity, fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hμv : -1 / 2 < μ - 1 / 2 := by linarith
  have hlap := Polynomial.eval_gegenbauerPoly_div_eval_one_eq_laplace_integral
    hμ n (Ioo_subset_Icc_self hx)
  rw [← eval_ultrasphericalW_eq_div_gegenbauerPoly hμ n x] at hlap
  have hmeas : Measurable (ultrasphericalDensity (μ - 1 / 2)) := by
    have hfun : ultrasphericalDensity (μ - 1 / 2) = fun t ↦ cμ * (1 - t ^ 2) ^ (μ - 1) := by
      ext t; rw [ultrasphericalDensity_def]; dsimp only [cμ]; ring_nf
    rw [hfun]
    exact measurable_const.mul ((continuous_const.sub (continuous_pow 2)).measurable.pow_const _)
  rw [← Real.norm_eq_abs, ← Complex.norm_real, hlap,
    intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    integral_Ioc_eq_integral_Ioo, ← integral_const_mul]
  have hcongr_c : ∫ s in Ioo (-1 : ℝ) 1,
        ((Real.Gamma (μ + 1 / 2) / (Real.sqrt Real.pi * Real.Gamma μ) : ℝ) : ℂ) *
          (((x : ℂ) + Complex.I * (s : ℂ) * (Real.sqrt (1 - x ^ 2) : ℂ)) ^ n *
            (((1 - s ^ 2) ^ (μ - 1) : ℝ) : ℂ)) =
      ∫ s in Ioo (-1 : ℝ) 1,
        ((ultrasphericalDensity (μ - 1 / 2) s : ℝ) : ℂ) *
          ((x : ℂ) + Complex.I * (s : ℂ) * (Real.sqrt a : ℂ)) ^ n := by
    refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
    rw [ultrasphericalDensity_def, show μ - 1 / 2 + 1 = μ + 1 / 2 by ring,
      show μ - 1 / 2 + 1 / 2 = μ by ring, show μ - 1 / 2 - 1 / 2 = μ - 1 by ring,
      Complex.ofReal_mul]
    dsimp only [a]
    ring
  rw [hcongr_c]
  have hdens : IntegrableOn (ultrasphericalDensity (μ - 1 / 2)) (Ioo (-1 : ℝ) 1) volume := by
    have h0 := TauCeti.integrableOn_Ioo_one_sub_sq_rpow (a := μ) hμ
    exact IntegrableOn.congr_fun (h0.const_mul cμ) (fun t _ ↦ by
      rw [ultrasphericalDensity_def]; dsimp only [cμ]; ring_nf) measurableSet_Ioo
  have hnorm_le : ‖∫ s in Ioo (-1 : ℝ) 1,
        ((ultrasphericalDensity (μ - 1 / 2) s : ℝ) : ℂ) *
          ((x : ℂ) + Complex.I * (s : ℂ) * (Real.sqrt a : ℂ)) ^ n‖ ≤
      ∫ s in Ioo (-1 : ℝ) 1,
        ultrasphericalDensity (μ - 1 / 2) s *
          Real.exp (-(a * (n : ℝ) / 2) * (1 - |s|)) := by
    refine (norm_integral_le_integral_norm
      (f := fun s : ℝ ↦ ((ultrasphericalDensity (μ - 1 / 2) s : ℝ) : ℂ) *
        ((x : ℂ) + Complex.I * (s : ℂ) * (Real.sqrt a : ℂ)) ^ n)).trans ?_
    refine setIntegral_mono_on ?_ ?_ measurableSet_Ioo fun s hs ↦ ?_
    · have hint_c : Integrable (fun s : ℝ ↦
          ((ultrasphericalDensity (μ - 1 / 2) s : ℝ) : ℂ) *
            ((x : ℂ) + Complex.I * (s : ℂ) * (Real.sqrt a : ℂ)) ^ n)
          (volume.restrict (Ioo (-1 : ℝ) 1)) := by
        have hcont : ContinuousOn (fun s : ℝ ↦
            ((x : ℂ) + Complex.I * (s : ℂ) * (Real.sqrt a : ℂ)) ^ n) (Icc (-1 : ℝ) 1) :=
          ((continuous_const.add ((continuous_const.mul Complex.continuous_ofReal).mul
            continuous_const)).pow n).continuousOn
        obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
        refine (hdens.mul_const B).mono' ?_ ?_
        · exact (Complex.continuous_ofReal.measurable.comp hmeas).aestronglyMeasurable.mul
            (hcont.aestronglyMeasurable measurableSet_Icc |>.mono_measure
              (Measure.restrict_mono Set.Ioo_subset_Icc_self le_rfl))
        · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (ultrasphericalDensity_nonneg hμv ht)]
          exact mul_le_mul_of_nonneg_left (hB t (Set.Ioo_subset_Icc_self ht))
            (ultrasphericalDensity_nonneg hμv ht)
      exact hint_c.norm
    · refine (hdens.mul_const 1).mono' ?_ ?_
      · exact (hmeas.mul (by fun_prop)).aestronglyMeasurable
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (ultrasphericalDensity_nonneg hμv ht),
          abs_of_pos (Real.exp_pos _)]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr ?_)
          (ultrasphericalDensity_nonneg hμv ht)
        have ht1 : 0 ≤ 1 - |t| := by linarith [abs_lt.mpr ht]
        nlinarith [mul_nonneg ha_pos.le hn_pos.le]
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (ultrasphericalDensity_nonneg hμv hs), norm_pow]
      refine mul_le_mul_of_nonneg_left ?_ (ultrasphericalDensity_nonneg hμv hs)
      have hsq : ‖(x : ℂ) + Complex.I * (s : ℂ) * (Real.sqrt a : ℂ)‖ ^ 2 =
          1 - a * (1 - s ^ 2) := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
          Complex.ofReal_im, Complex.add_im, Complex.mul_im]
        have hsa : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha_pos.le
        dsimp only [a] at hsa ⊢
        nlinarith
      have h1s : 1 - |s| ≤ 1 - s ^ 2 := by
        have hab : |s| ≤ 1 := (abs_lt.mpr hs).le
        nlinarith [sq_abs s, abs_nonneg s]
      have hbase : ‖(x : ℂ) + Complex.I * (s : ℂ) * (Real.sqrt a : ℂ)‖ ^ 2 ≤
          Real.exp (-a * (1 - |s|)) := by
        calc ‖(x : ℂ) + Complex.I * (s : ℂ) * (Real.sqrt a : ℂ)‖ ^ 2
            = 1 - a * (1 - s ^ 2) := hsq
          _ ≤ 1 - a * (1 - |s|) := by nlinarith
          _ = -a * (1 - |s|) + 1 := by ring
          _ ≤ Real.exp (-a * (1 - |s|)) := Real.add_one_le_exp _
      have hpow_le : (‖(x : ℂ) + Complex.I * (s : ℂ) * (Real.sqrt a : ℂ)‖ ^ 2) ^
            ((n : ℝ) / 2) ≤ (Real.exp (-a * (1 - |s|))) ^ ((n : ℝ) / 2) :=
        Real.rpow_le_rpow (sq_nonneg _) hbase (by positivity)
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (norm_nonneg _),
        show ((2 : ℕ) : ℝ) * ((n : ℝ) / 2) = (n : ℝ) by push_cast; ring, Real.rpow_natCast,
        ← Real.exp_mul] at hpow_le
      refine hpow_le.trans_eq ?_
      congr 1; ring
  have hsplit : ∫ s in Ioo (-1 : ℝ) 1,
        ultrasphericalDensity (μ - 1 / 2) s * Real.exp (-(a * (n : ℝ) / 2) * (1 - |s|)) =
      2 * ∫ s in Ioo (0 : ℝ) 1,
        ultrasphericalDensity (μ - 1 / 2) s * Real.exp (-(a * (n : ℝ) / 2) * (1 - s)) := by
    let g : ℝ → ℝ := fun s ↦
      ultrasphericalDensity (μ - 1 / 2) s * Real.exp (-(a * (n : ℝ) / 2) * (1 - |s|))
    have hg_int : IntervalIntegrable g volume (-1) 1 := by
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
      refine (hdens.mul_const 1).mono' ?_ ?_
      · exact (hmeas.mul (by fun_prop)).aestronglyMeasurable
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (ultrasphericalDensity_nonneg hμv ht),
          abs_of_pos (Real.exp_pos _)]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr ?_)
          (ultrasphericalDensity_nonneg hμv ht)
        have ht1 : 0 ≤ 1 - |t| := by linarith [abs_lt.mpr ht]
        nlinarith [mul_nonneg ha_pos.le hn_pos.le]
    have hneg := intervalIntegral.integral_comp_neg g (a := (-1 : ℝ)) (b := 0)
    rw [neg_neg, neg_zero, intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1),
      integral_Ioc_eq_integral_Ioo] at hneg
    have hg_even : ∫ s in (-1 : ℝ)..0, g (-s) = ∫ s in (-1 : ℝ)..0, g s :=
      intervalIntegral.integral_congr fun s _ ↦ by
        dsimp only [g]
        rw [ultrasphericalDensity_def, ultrasphericalDensity_def, neg_sq, abs_neg]
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (hg_int.mono_set (by
        rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 0),
          Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
        exact Set.Icc_subset_Icc_right zero_le_one))
      (hg_int.mono_set (by
        rw [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1),
          Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
        exact Set.Icc_subset_Icc_left (by norm_num)))
    rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      integral_Ioc_eq_integral_Ioo,
      intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1),
      integral_Ioc_eq_integral_Ioo] at hadd
    have hpos_congr : ∫ s in Ioo (0 : ℝ) 1, g s =
        ∫ s in Ioo (0 : ℝ) 1,
          ultrasphericalDensity (μ - 1 / 2) s * Real.exp (-(a * (n : ℝ) / 2) * (1 - s)) :=
      setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by
        dsimp only [g]; rw [abs_of_pos hs.1]
    rw [← hpos_congr]
    change ∫ s in Ioo (-1 : ℝ) 1, g s = 2 * ∫ s in Ioo (0 : ℝ) 1, g s
    linarith
  have h01_le : ∫ s in Ioo (0 : ℝ) 1,
        ultrasphericalDensity (μ - 1 / 2) s * Real.exp (-(a * (n : ℝ) / 2) * (1 - s)) ≤
      cμ * M * ((2 / a) ^ μ * Real.Gamma μ * (n : ℝ) ^ (-μ)) := by
    have h1s_int : IntegrableOn (fun s : ℝ ↦ (1 - s) ^ (μ - 1)) (Ioo (0 : ℝ) 1) volume := by
      have h0 := TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.mpr ⟨zero_lt_one, hμ⟩
      refine IntegrableOn.congr_fun h0 (fun s _ ↦ ?_) measurableSet_Ioo
      simp
    have hpt_le : ∀ t ∈ Ioo (0 : ℝ) 1,
        ultrasphericalDensity (μ - 1 / 2) t * Real.exp (-(a * (n : ℝ) / 2) * (1 - t)) ≤
          (cμ * M) * ((1 - t) ^ (μ - 1) * Real.exp (-(a * (n : ℝ) / 2) * (1 - t))) := by
      intro t ht
      rw [ultrasphericalDensity_def]
      have h1t : 0 < 1 - t := sub_pos.mpr ht.2
      have h1t2 : 1 - t ^ 2 = (1 - t) * (1 + t) := by ring
      have hc_eq : Real.Gamma (μ - 1 / 2 + 1) /
          (Real.sqrt Real.pi * Real.Gamma (μ - 1 / 2 + 1 / 2)) = cμ := rfl
      rw [hc_eq, show μ - 1 / 2 - 1 / 2 = μ - 1 by ring, h1t2,
        Real.mul_rpow h1t.le (by linarith [ht.1])]
      have h1pt_le : (1 + t) ^ (μ - 1) ≤ M := by
        by_cases hμ1 : 0 ≤ μ - 1
        · exact (Real.rpow_le_rpow (by linarith [ht.1]) (by linarith [ht.2]) hμ1).trans
            (le_max_right _ _)
        · push Not at hμ1
          exact (Real.rpow_le_rpow_of_nonpos zero_lt_one (by linarith [ht.1]) hμ1.le).trans_eq
            (Real.one_rpow _) |>.trans (le_max_left _ _)
      have hfac : 0 ≤ cμ * (1 - t) ^ (μ - 1) * Real.exp (-(a * (n : ℝ) / 2) * (1 - t)) :=
        mul_nonneg (mul_nonneg hcμ_pos.le (Real.rpow_nonneg h1t.le _)) (Real.exp_pos _).le
      calc cμ * ((1 - t) ^ (μ - 1) * (1 + t) ^ (μ - 1)) *
            Real.exp (-(a * (n : ℝ) / 2) * (1 - t))
          = (cμ * (1 - t) ^ (μ - 1) * Real.exp (-(a * (n : ℝ) / 2) * (1 - t))) *
              (1 + t) ^ (μ - 1) := by ring
        _ ≤ (cμ * (1 - t) ^ (μ - 1) * Real.exp (-(a * (n : ℝ) / 2) * (1 - t))) * M :=
            mul_le_mul_of_nonneg_left h1pt_le hfac
        _ = (cμ * M) * ((1 - t) ^ (μ - 1) * Real.exp (-(a * (n : ℝ) / 2) * (1 - t))) := by
            ring
    have hrhs_int : IntegrableOn
        (fun s : ℝ ↦ (cμ * M) * ((1 - s) ^ (μ - 1) * Real.exp (-(a * (n : ℝ) / 2) * (1 - s))))
        (Ioo (0 : ℝ) 1) volume := by
      refine (h1s_int.const_mul (cμ * M)).mono' ?_ ?_
      · exact (measurable_const.mul
          (((continuous_const.sub continuous_id).measurable.pow_const _).mul
            (by fun_prop))).aestronglyMeasurable
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos hcμ_pos, abs_of_pos hM_pos,
          abs_of_nonneg (Real.rpow_nonneg (sub_pos.mpr ht.2).le _),
          abs_of_pos (Real.exp_pos _)]
        have hexp1 : Real.exp (-(a * (n : ℝ) / 2) * (1 - t)) ≤ 1 := by
          rw [Real.exp_le_one_iff]
          nlinarith [mul_nonneg ha_pos.le hn_pos.le, sub_pos.mpr ht.2]
        calc cμ * M * ((1 - t) ^ (μ - 1) * Real.exp (-(a * (n : ℝ) / 2) * (1 - t)))
            ≤ cμ * M * ((1 - t) ^ (μ - 1) * 1) := by
              have h1t_nn := Real.rpow_nonneg (sub_pos.mpr ht.2).le (μ - 1)
              have hcm_nn := (mul_pos hcμ_pos hM_pos).le
              exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp1 h1t_nn) hcm_nn
          _ = cμ * M * (1 - t) ^ (μ - 1) := by ring
    have hdom_01 : ∫ s in Ioo (0 : ℝ) 1,
          ultrasphericalDensity (μ - 1 / 2) s * Real.exp (-(a * (n : ℝ) / 2) * (1 - s)) ≤
        ∫ s in Ioo (0 : ℝ) 1,
          (cμ * M) * ((1 - s) ^ (μ - 1) * Real.exp (-(a * (n : ℝ) / 2) * (1 - s))) := by
      refine setIntegral_mono_on ?_ hrhs_int measurableSet_Ioo hpt_le
      refine hrhs_int.mono' ?_ ?_
      · exact (hmeas.mul (by fun_prop)).aestronglyMeasurable
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        have ht_ioo : t ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [ht.1], ht.2⟩
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (ultrasphericalDensity_nonneg hμv ht_ioo),
          abs_of_pos (Real.exp_pos _)]
        exact hpt_le t ht
    rw [MeasureTheory.integral_const_mul] at hdom_01
    refine hdom_01.trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg hcμ_pos.le hM_pos.le))
    have hsub1 : ∫ s in Ioo (0 : ℝ) 1, (1 - s) ^ (μ - 1) * Real.exp (-(a * (n : ℝ) / 2) * (1 - s)) =
        ∫ u in Ioo (0 : ℝ) 1, u ^ (μ - 1) * Real.exp (-(a * (n : ℝ) / 2) * u) := by
      have himg : (fun s : ℝ ↦ 1 - s) '' Ioo (0 : ℝ) 1 = Ioo (0 : ℝ) 1 := by
        ext u; simp only [Set.mem_image, Set.mem_Ioo]
        exact ⟨fun ⟨s, hs, hsu⟩ ↦ ⟨by linarith [hs.2], by linarith [hs.1]⟩,
          fun hu ↦ ⟨1 - u, ⟨by linarith [hu.2], by linarith [hu.1]⟩, by ring⟩⟩
      have hinj : InjOn (fun s : ℝ ↦ 1 - s) (Ioo (0 : ℝ) 1) := fun s _ t _ hst ↦ by linarith
      have h := MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
        (fun s _ ↦ ((hasDerivAt_id s).const_sub 1).hasDerivWithinAt) hinj
        (fun u : ℝ ↦ u ^ (μ - 1) * Real.exp (-(a * (n : ℝ) / 2) * u))
      simp only [id_eq] at h
      rw [himg] at h
      simpa using h.symm
    set k : ℝ := a * (n : ℝ) / 2
    have hk_pos : 0 < k := by dsimp only [k]; positivity
    have hgamma_ioi : ∫ u in Ioi (0 : ℝ), u ^ (μ - 1) * Real.exp (-k * u) =
        (2 / a) ^ μ * Real.Gamma μ * (n : ℝ) ^ (-μ) := by
      have himg : (fun u : ℝ ↦ k * u) '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
        ext w; simp only [Set.mem_image, Set.mem_Ioi]
        exact ⟨fun ⟨u, hu, hwu⟩ ↦ hwu ▸ mul_pos hk_pos hu,
          fun hw ↦ ⟨w / k, div_pos hw hk_pos, mul_div_cancel₀ w hk_pos.ne'⟩⟩
      have hinj : InjOn (fun u : ℝ ↦ k * u) (Ioi (0 : ℝ)) :=
        fun u _ v _ huv ↦ mul_left_cancel₀ hk_pos.ne' huv
      have h := MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
        (fun u _ ↦ ((hasDerivAt_id u).const_mul k).hasDerivWithinAt) hinj
        (fun w : ℝ ↦ Real.exp (-w) * w ^ (μ - 1))
      simp only [id_eq] at h
      rw [himg, ← Real.Gamma_eq_integral hμ] at h
      have hcongr : ∫ u in Ioi (0 : ℝ), |k * 1| • (Real.exp (-(k * u)) * (k * u) ^ (μ - 1)) =
          k ^ μ * ∫ u in Ioi (0 : ℝ), u ^ (μ - 1) * Real.exp (-k * u) := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
        simp only [mul_one, abs_of_pos hk_pos, smul_eq_mul]
        rw [Real.mul_rpow hk_pos.le hu.le]
        have hkμ : k * k ^ (μ - 1) = k ^ μ := by
          nth_rw 1 [← Real.rpow_one k]
          rw [← Real.rpow_add hk_pos]; congr 1; ring
        calc k * (Real.exp (-(k * u)) * (k ^ (μ - 1) * u ^ (μ - 1)))
            = (k * k ^ (μ - 1)) * (u ^ (μ - 1) * Real.exp (-k * u)) := by ring
          _ = k ^ μ * (u ^ (μ - 1) * Real.exp (-k * u)) := by rw [hkμ]
      rw [hcongr] at h
      have hk_ne : k ^ μ ≠ 0 := (Real.rpow_pos_of_pos hk_pos _).ne'
      have heq_int : ∫ u in Ioi (0 : ℝ), u ^ (μ - 1) * Real.exp (-k * u) =
          k ^ (-μ) * Real.Gamma μ := by
        rw [Real.rpow_neg hk_pos.le]
        exact (eq_inv_mul_iff_mul_eq₀ hk_ne).mpr h.symm
      rw [heq_int]
      have hk_pow : k ^ (-μ) = (2 / a) ^ μ * (n : ℝ) ^ (-μ) := by
        dsimp only [k]
        rw [show a * (n : ℝ) / 2 = (a / 2) * (n : ℝ) by ring,
          Real.mul_rpow (by positivity) hn_pos.le, Real.rpow_neg (by positivity),
          ← Real.inv_rpow (by positivity), inv_div]
      rw [hk_pow]; ring
    have hgamma_int : IntegrableOn (fun u : ℝ ↦ u ^ (μ - 1) * Real.exp (-k * u))
        (Ioi (0 : ℝ)) volume := by
      have himg : (fun u : ℝ ↦ k * u) '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
        ext w; simp only [Set.mem_image, Set.mem_Ioi]
        exact ⟨fun ⟨u, hu, hwu⟩ ↦ hwu ▸ mul_pos hk_pos hu,
          fun hw ↦ ⟨w / k, div_pos hw hk_pos, mul_div_cancel₀ w hk_pos.ne'⟩⟩
      have hinj : InjOn (fun u : ℝ ↦ k * u) (Ioi (0 : ℝ)) :=
        fun u _ v _ huv ↦ mul_left_cancel₀ hk_pos.ne' huv
      have hg0 : IntegrableOn (fun w : ℝ ↦ Real.exp (-w) * w ^ (μ - 1))
          ((fun u : ℝ ↦ k * u) '' Ioi (0 : ℝ)) volume := by
        rw [himg]
        exact Real.GammaIntegral_convergent hμ
      have hcomp := (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
        (fun u _ ↦ ((hasDerivAt_id u).const_mul k).hasDerivWithinAt) hinj
        (fun w : ℝ ↦ Real.exp (-w) * w ^ (μ - 1))).mp hg0
      simp only [id_eq] at hcomp
      refine IntegrableOn.congr_fun (hcomp.const_mul (k ^ (-μ))) (fun u hu ↦ ?_) measurableSet_Ioi
      simp only [mul_one, abs_of_pos hk_pos, smul_eq_mul]
      rw [Real.mul_rpow hk_pos.le hu.le]
      have hkμ : k ^ (-μ) * (k * k ^ (μ - 1)) = 1 := by
        nth_rw 2 [← Real.rpow_one k]
        rw [← Real.rpow_add hk_pos, ← Real.rpow_add hk_pos,
          show -μ + (1 + (μ - 1)) = 0 by ring, Real.rpow_zero]
      calc k ^ (-μ) * (k * (Real.exp (-(k * u)) * (k ^ (μ - 1) * u ^ (μ - 1))))
          = (k ^ (-μ) * (k * k ^ (μ - 1))) * (u ^ (μ - 1) * Real.exp (-k * u)) := by ring
        _ = u ^ (μ - 1) * Real.exp (-k * u) := by rw [hkμ, one_mul]
    rw [hsub1, ← hgamma_ioi]
    refine setIntegral_mono_set hgamma_int ?_
      (Eventually.of_forall fun _ hx ↦ Set.Ioo_subset_Ioi_self hx)
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun u hu ↦ ?_
    exact mul_nonneg (Real.rpow_nonneg hu.le _) (Real.exp_pos _).le
  exact hnorm_le.trans
    (hsplit.trans_le ((mul_le_mul_of_nonneg_left h01_le zero_le_two).trans_eq (by ring)))

private lemma askfitch_r_one_term_norm_le {ν lam x y Cw Cx Cy : ℝ} (hν : 0 < ν)
    (hCw : 0 < Cw) (hCx : 0 < Cx)
    (hCw_bd : ∀ n : ℕ, 1 ≤ n → ultrasphericalWeight ν n ≤ Cw * (n : ℝ) ^ (2 * ν))
    (hCx_bd : ∀ n : ℕ, 1 ≤ n → |(ultrasphericalW lam n).eval x| ≤ Cx * (n : ℝ) ^ (-lam))
    (hCy_bd : ∀ n : ℕ, 1 ≤ n → |(ultrasphericalW ν n).eval y| ≤ Cy * (n : ℝ) ^ (-ν))
    (m : ℕ) :
    ‖ultrasphericalWeight ν (m + 1) * (1 : ℝ) ^ (m + 1) *
        (ultrasphericalW lam (m + 1)).eval x * (ultrasphericalW ν (m + 1)).eval y‖ ≤
      (Cw * Cx * Cy) * (((m + 1 : ℕ) : ℝ) ^ (lam - ν))⁻¹ := by
  have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm1 : 1 ≤ m + 1 := by omega
  rw [Real.norm_eq_abs, one_pow, mul_one, abs_mul, abs_mul,
    abs_of_nonneg (ultrasphericalWeight_pos hν (m + 1)).le]
  have h1 := hCw_bd (m + 1) hm1
  have h2 := hCx_bd (m + 1) hm1
  have h3 := hCy_bd (m + 1) hm1
  obtain ⟨z, hz⟩ : ∃ z : ℝ, z = ((m + 1 : ℕ) : ℝ) := ⟨_, rfl⟩
  rw [← hz] at hm_pos h1 h2 h3 ⊢
  have h12 : ultrasphericalWeight ν (m + 1) * |(ultrasphericalW lam (m + 1)).eval x| ≤
      (Cw * z ^ (2 * ν)) * (Cx * z ^ (-lam)) :=
    mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
  have h123 : ultrasphericalWeight ν (m + 1) * |(ultrasphericalW lam (m + 1)).eval x| *
        |(ultrasphericalW ν (m + 1)).eval y| ≤
      ((Cw * z ^ (2 * ν)) * (Cx * z ^ (-lam))) * (Cy * z ^ (-ν)) :=
    mul_le_mul h12 h3 (abs_nonneg _) (by positivity)
  have hrearr : ((Cw * z ^ (2 * ν)) * (Cx * z ^ (-lam))) * (Cy * z ^ (-ν)) =
      (Cw * Cx * Cy) * (z ^ (2 * ν) * z ^ (-lam) * z ^ (-ν)) := by
    simp only [mul_assoc, mul_left_comm, mul_comm]
  have hrpow : z ^ (2 * ν) * z ^ (-lam) * z ^ (-ν) = (z ^ (lam - ν))⁻¹ := by
    rw [← Real.rpow_add hm_pos, ← Real.rpow_add hm_pos,
      show 2 * ν + -lam + -ν = -(lam - ν) by ring, Real.rpow_neg hm_pos.le]
  exact h123.trans_eq (hrearr.trans (by rw [hrpow]))

/-- **Absolute summability of the $r = 1$ Askey–Fitch series** (Eq. (2.4),
Theorem 3.1): for $0 < \nu$, $\nu + 1 < \lambda$, and $x, y \in (-1, 1)$,
$\sum_{n=0}^\infty \omega_n^\nu W_n^\lambda(x) W_n^\nu(y)$ is summable. -/
theorem summable_askeyFitch_series_r_one {ν lam x y : ℝ} (hν : 0 < ν) (hlam : ν + 1 < lam)
    (hx : x ∈ Set.Ioo (-1 : ℝ) 1) (hy : y ∈ Set.Ioo (-1 : ℝ) 1) :
    Summable (fun n : ℕ ↦ ultrasphericalWeight ν n * (1 : ℝ) ^ n *
      (ultrasphericalW lam n).eval x * (ultrasphericalW ν n).eval y) := by
  obtain ⟨Cw, hCw, hCw_bd⟩ := ultrasphericalWeight_le_mul_rpow hν
  obtain ⟨Cx, hCx, hCx_bd⟩ := abs_eval_ultrasphericalW_le_mul_rpow (by linarith : 0 < lam) hx
  obtain ⟨Cy, _, hCy_bd⟩ := abs_eval_ultrasphericalW_le_mul_rpow hν hy
  rw [← summable_nat_add_iff 1]
  have hp : 1 < lam - ν := by linarith
  have h0 : Summable (fun n : ℕ ↦ ((n : ℝ) ^ (lam - ν))⁻¹) := Real.summable_nat_rpow_inv.mpr hp
  have h1 : Summable (fun m : ℕ ↦ (((m + 1 : ℕ) : ℝ) ^ (lam - ν))⁻¹) :=
    (summable_nat_add_iff 1).mpr h0
  have hbase : Summable (fun m : ℕ ↦ (Cw * Cx * Cy) * (((m + 1 : ℕ) : ℝ) ^ (lam - ν))⁻¹) :=
    h1.mul_left (Cw * Cx * Cy)
  exact hbase.of_norm_bounded (askfitch_r_one_term_norm_le hν hCw hCx hCw_bd hCx_bd hCy_bd)

end Papers.arxiv_2101_11809

end

end
