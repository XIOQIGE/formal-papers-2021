/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrián Llinares, "Norms of inclusions
   between some spaces of analytic functions", arXiv:2107.11315,
   https://arxiv.org/abs/2107.11315, DOI: https://doi.org/10.1007/s43037-021-00161-7. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_11315.WeightedBergman

import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Weighted Bergman Parseval Identities for $A_\alpha^2(\mathbb{D})$

Formalizes Lemma 3.6 of Adrián Llinares (`arXiv:2107.11315`) under standard
Lean axioms: the circle-average $L^2$ Parseval identity on concentric circles $r \in [0, 1)$,
the weighted Bergman $A_\alpha^2(\mathbb{D})$ Parseval identities for $f$ and
$(1 - |z|^2) f'(z)$ against `Complex.normalizedWeightedDiskAreaMeasure α`
($\mathrm{d}\mu_\alpha$), and the sharp Poincaré-type norm bound in
`Complex.NormalizedWeightedBergmanSpace 2 α` for functions vanishing to order $k \ge 1$ at the
origin.

## Main declarations

* `Papers.arxiv_2107_11315.diskTaylorCoeff_deriv`:
  Taylor coefficient shift relation $a_n(f') = (n + 1) a_{n+1}(f)$ for
  `Complex.diskTaylorCoeff`.
* `Papers.arxiv_2107_11315.circleAverage_norm_sq_eq_tsum`:
  Parseval's identity on concentric circles $r \in [0, 1)$ for holomorphic functions on
  `Metric.ball (0 : ℂ) 1`.
* `Papers.arxiv_2107_11315.bergmanNorm_two_lintegral_eq_tsum`,
  `Papers.arxiv_2107_11315.weighted_deriv_sq_lintegral_eq_tsum`:
  unconditional $\mathbb{R}_{\ge 0}^\infty$ weighted Bergman Parseval identities for
  $\|f\|_{A_\alpha^2}^2$ and
  $\int_{\mathbb{D}} |f'(z)|^2 (1 - |z|^2)^2\,\mathrm{d}\mu_\alpha(z)$ against
  `Complex.normalizedWeightedDiskAreaMeasure α`.
* `Papers.arxiv_2107_11315.hasSum_weighted_deriv_sq`,
  `Papers.arxiv_2107_11315.lemma_parseval_weighted_deriv`,
  `Papers.arxiv_2107_11315.lemma_parseval_vanishing_bound`:
  Lemma 3.6: exact weighted derivative series identity and sharp vanishing-order
  bound $\|f\|_{A_\alpha^2}^2 \le \frac{k + \alpha + 2}{(\alpha + 1)(\alpha + 2) k}
  \int_{\mathbb{D}} |f'(z)|^2 (1 - |z|^2)^2\,\mathrm{d}\mu_\alpha(z)$ in
  `Complex.NormalizedWeightedBergmanSpace 2 α`.

## Source correspondence

* `NormsOfInclusionsBetweenSomeSpacesOfAnalyticFunctions.tex`
  (`arXiv:2107.11315`), Lemma 3.6 (lines 527--541).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal Real

namespace Papers.arxiv_2107_11315

/-! ### 1. Taylor Coefficients and Circle-Average Parseval Identity -/

section TaylorAndCircleParseval

/-- Taylor coefficient shift under differentiation:
`Complex.diskTaylorCoeff (deriv f) n = ((n + 1 : ℕ) : ℂ) * Complex.diskTaylorCoeff f (n + 1)`.
-/
theorem diskTaylorCoeff_deriv {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (n : ℕ) :
    Complex.diskTaylorCoeff (deriv f) n =
      ((n + 1 : ℕ) : ℂ) * Complex.diskTaylorCoeff f (n + 1) := by
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
  have han : AnalyticAt ℂ f 0 := hf.analyticAt (isOpen_ball.mem_nhds h0)
  have hc : ContDiffAt ℂ (n + 1 : ℕ) f 0 := han.contDiffAt.of_le le_top
  have hdc : ContDiffAt ℂ n (deriv f) 0 := han.deriv.contDiffAt.of_le le_top
  have h1 : iteratedDerivWithin (n + 1) f (ball (0 : ℂ) 1) 0 = iteratedDeriv (n + 1) f 0 :=
    iteratedDerivWithin_eq_iteratedDeriv isOpen_ball.uniqueDiffOn hc h0
  have h2 : iteratedDerivWithin n (deriv f) (ball (0 : ℂ) 1) 0 =
      iteratedDeriv n (deriv f) 0 :=
    iteratedDerivWithin_eq_iteratedDeriv isOpen_ball.uniqueDiffOn hdc h0
  have hdw : Set.EqOn (derivWithin f (ball (0 : ℂ) 1)) (deriv f) (ball (0 : ℂ) 1) :=
    fun _ hz ↦ derivWithin_of_isOpen isOpen_ball hz
  have hid : iteratedDeriv (n + 1) f 0 = iteratedDeriv n (deriv f) 0 := by
    rw [← h1, iteratedDerivWithin_succ', iteratedDerivWithin_congr hdw h0, h2]
  rw [Complex.diskTaylorCoeff_def, Complex.diskTaylorCoeff_def, hid, Nat.factorial_succ,
    Nat.cast_mul]
  have hn1 : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  have hnf : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp [hn1, hnf]

private lemma summable_norm_diskTaylorCoeff_mul_pow {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun n : ℕ ↦ ‖Complex.diskTaylorCoeff f n‖ * r ^ n) := by
  let ρ : ℝ := (r + 1) / 2
  have hρ0 : 0 < ρ := by dsimp [ρ]; linarith
  have hrρ : r < ρ := by dsimp [ρ]; linarith
  have hρ1 : ρ < 1 := by dsimp [ρ]; linarith
  have hmem : (ρ : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_of_nonneg hρ0.le]; exact hρ1
  have hsum : HasSum (fun n : ℕ ↦ Complex.diskTaylorCoeff f n * (ρ : ℂ) ^ n) (f ρ) :=
    (Complex.hasSum_taylorSeries_on_ball hf hmem).congr_fun fun n ↦ by
      rw [sub_zero, smul_eq_mul, smul_eq_mul, Complex.diskTaylorCoeff_def, div_eq_mul_inv]
      ring
  have hlim :
      Tendsto (fun n : ℕ ↦ ‖Complex.diskTaylorCoeff f n * (ρ : ℂ) ^ n‖) atTop (𝓝 0) := by
    simpa using hsum.summable.tendsto_atTop_zero.norm
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim 1 zero_lt_one
  have htail : Summable (fun n : ℕ ↦ (r / ρ) ^ n) :=
    summable_geometric_of_lt_one (div_nonneg hr0 hρ0.le) ((div_lt_one hρ0).mpr hrρ)
  rw [← summable_nat_add_iff N] at htail ⊢
  refine Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (norm_nonneg _) (pow_nonneg hr0 _))
    (fun n ↦ ?_) htail
  have hbd : ‖Complex.diskTaylorCoeff f (n + N)‖ * ρ ^ (n + N) ≤ 1 := by
    have h1 := hN (n + N) (Nat.le_add_left N n)
    rw [dist_zero_right, Real.norm_of_nonneg (norm_nonneg _), norm_mul, norm_pow,
      Complex.norm_of_nonneg hρ0.le] at h1
    exact h1.le
  calc ‖Complex.diskTaylorCoeff f (n + N)‖ * r ^ (n + N)
      = ‖Complex.diskTaylorCoeff f (n + N)‖ * (ρ ^ (n + N) * (r / ρ) ^ (n + N)) := by
        rw [div_pow r ρ, mul_div_cancel₀ _ (pow_ne_zero _ hρ0.ne')]
    _ = (‖Complex.diskTaylorCoeff f (n + N)‖ * ρ ^ (n + N)) * (r / ρ) ^ (n + N) := by ring
    _ ≤ 1 * (r / ρ) ^ (n + N) :=
        mul_le_mul_of_nonneg_right hbd (pow_nonneg (div_nonneg hr0 hρ0.le) _)
    _ = (r / ρ) ^ (n + N) := one_mul _

private lemma intervalIntegral_exp_I_mul_int (k : ℤ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) =
      if k = 0 then (2 * Real.pi : ℂ) else 0 := by
  split_ifs with hk
  · subst hk; simp
  · have hk0 : Complex.I * (k : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hk)
    let F : ℝ → ℂ := fun θ ↦ (Complex.I * (k : ℂ))⁻¹ * Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ))
    have hderiv : ∀ θ ∈ uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt F (Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ))) θ := fun θ _ ↦ by
      have hlin : HasDerivAt (fun t : ℝ ↦ Complex.I * (k : ℂ) * (t : ℂ))
          (Complex.I * (k : ℂ)) θ := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := θ)).const_mul (Complex.I * (k : ℂ))
      convert (hlin.cexp).const_mul (Complex.I * (k : ℂ))⁻¹ using 1
      field_simp [hk0]
    have hcont : Continuous (fun θ : ℝ ↦ Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ))) := by
      fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (hcont.intervalIntegrable 0 (2 * Real.pi))]
    have h2pi : Complex.exp (Complex.I * (k : ℂ) * (2 * (Real.pi : ℂ))) = 1 := by
      rw [show Complex.I * (k : ℂ) * (2 * (Real.pi : ℂ)) =
        (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by ring]
      exact Complex.exp_int_mul_two_pi_mul_I k
    simp [F, h2pi]

private lemma circleAverage_partialSum_norm_sq {f : ℂ → ℂ} (r : ℝ) (N : ℕ) :
    (2 * Real.pi)⁻¹ *
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          ‖∑ n ∈ Finset.range N, Complex.diskTaylorCoeff f n *
              ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ n‖ ^ 2 =
      ∑ n ∈ Finset.range N, ‖Complex.diskTaylorCoeff f n‖ ^ 2 * r ^ (2 * n) := by
  let S : ℝ → ℂ := fun θ ↦ ∑ n ∈ Finset.range N,
    Complex.diskTaylorCoeff f n * ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ n
  have hS_cont : Continuous S := by dsimp [S]; fun_prop
  have hint_c :
      ((∫ θ in (0 : ℝ)..(2 * Real.pi), ‖S θ‖ ^ 2 : ℝ) : ℂ) =
        ∫ θ in (0 : ℝ)..(2 * Real.pi), S θ * star (S θ) := by
    have h1 : ∀ θ : ℝ, ((‖S θ‖ ^ 2 : ℝ) : ℂ) = S θ * star (S θ) := fun θ ↦ by
      rw [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
    simp_rw [← h1]
    exact (Complex.ofRealCLM.intervalIntegral_comp_comm
      ((hS_cont.norm.pow 2).intervalIntegrable 0 (2 * Real.pi))).symm
  have hexpand : ∀ θ : ℝ,
      S θ * star (S θ) =
        ∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N,
          (Complex.diskTaylorCoeff f m * star (Complex.diskTaylorCoeff f n) *
            (r : ℂ) ^ (m + n)) *
            Complex.exp (Complex.I * ((m - n : ℤ) : ℂ) * (θ : ℂ)) := fun θ ↦ by
    dsimp [S]
    change (∑ n ∈ Finset.range N, _) * (starRingEnd ℂ) (∑ n ∈ Finset.range N, _) = _
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hstar :
        (starRingEnd ℂ)
          (Complex.diskTaylorCoeff f n *
            ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ n) =
          star (Complex.diskTaylorCoeff f n) * ((r : ℂ) ^ n *
            Complex.exp (Complex.I * (-(n : ℂ)) * (θ : ℂ))) := by
      rw [map_mul, map_pow, map_mul, mul_pow, Complex.conj_ofReal, ← Complex.exp_conj, map_mul,
        Complex.conj_I, Complex.conj_ofReal, Complex.star_def, ← Complex.exp_nat_mul]
      congr 2; ring
    rw [mul_pow, ← Complex.exp_nat_mul, hstar, Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
    calc Complex.diskTaylorCoeff f m *
          ((r : ℂ) ^ m * Complex.exp ((m : ℂ) * (Complex.I * (θ : ℂ)))) *
          (star (Complex.diskTaylorCoeff f n) * ((r : ℂ) ^ n *
            Complex.exp (Complex.I * (-(n : ℂ)) * (θ : ℂ))))
        = (Complex.diskTaylorCoeff f m * star (Complex.diskTaylorCoeff f n) *
            ((r : ℂ) ^ m * (r : ℂ) ^ n)) *
            (Complex.exp ((m : ℂ) * (Complex.I * (θ : ℂ))) *
              Complex.exp (Complex.I * (-(n : ℂ)) * (θ : ℂ))) := by ring
      _ = _ := by rw [← pow_add, ← Complex.exp_add]; congr 2; ring
  have hint_sum :
      ∫ θ in (0 : ℝ)..(2 * Real.pi), S θ * star (S θ) =
        ((2 * Real.pi : ℝ) : ℂ) *
          ((∑ n ∈ Finset.range N,
            ‖Complex.diskTaylorCoeff f n‖ ^ 2 * r ^ (2 * n) : ℝ) : ℂ) := by
    simp_rw [hexpand]
    rw [intervalIntegral.integral_finsetSum]
    · have hinner : ∀ m ∈ Finset.range N,
          (∫ θ in (0 : ℝ)..(2 * Real.pi), ∑ n ∈ Finset.range N,
              (Complex.diskTaylorCoeff f m * star (Complex.diskTaylorCoeff f n) *
                (r : ℂ) ^ (m + n)) *
                Complex.exp (Complex.I * ((m - n : ℤ) : ℂ) * (θ : ℂ))) =
            ((2 * Real.pi : ℝ) : ℂ) *
              (((‖Complex.diskTaylorCoeff f m‖ ^ 2 * r ^ (2 * m) : ℝ) : ℂ)) :=
          fun m hm ↦ by
        rw [intervalIntegral.integral_finsetSum fun n _ ↦
          Continuous.intervalIntegrable (by fun_prop) 0 (2 * Real.pi)]
        have hcongr : ∀ n : ℕ,
            (∫ θ in (0 : ℝ)..(2 * Real.pi),
              (Complex.diskTaylorCoeff f m * star (Complex.diskTaylorCoeff f n) *
                (r : ℂ) ^ (m + n)) *
                Complex.exp (Complex.I * ((m - n : ℤ) : ℂ) * (θ : ℂ))) =
              if n = m then ((2 * Real.pi : ℝ) : ℂ) *
                (((‖Complex.diskTaylorCoeff f m‖ ^ 2 * r ^ (2 * m) : ℝ) : ℂ))
              else 0 := fun n ↦ by
          rw [intervalIntegral.integral_const_mul, intervalIntegral_exp_I_mul_int (m - n : ℤ)]
          by_cases hmn : n = m
          · subst hmn
            simp only [sub_self, ↓reduceIte, Complex.star_def, Complex.mul_conj',
              Complex.ofReal_pow, Complex.ofReal_mul, two_mul]
            push_cast; ring
          · have hsub : (m : ℤ) - (n : ℤ) ≠ 0 := by omega
            simp [hsub, hmn]
        rw [Finset.sum_congr rfl fun n _ ↦ hcongr n, Finset.sum_ite_eq',
          ite_eq_left_iff.mpr fun h ↦ absurd hm h]
      rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]; push_cast; rfl
    · intro m _; exact Continuous.intervalIntegrable (by fun_prop) 0 (2 * Real.pi)
  have hreal := congrArg Complex.re (hint_c.trans hint_sum)
  simp only [Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, mul_zero, sub_zero] at hreal
  change (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖S θ‖ ^ 2 = _
  rw [hreal, ← mul_assoc, inv_mul_cancel₀ Real.two_pi_pos.ne', one_mul]

/-- Parseval's identity on concentric circles `0 ≤ r < 1` for holomorphic functions on
`Metric.ball (0 : ℂ) 1`. -/
theorem circleAverage_norm_sq_eq_tsum {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    HasSum (fun n : ℕ ↦ ‖Complex.diskTaylorCoeff f n‖ ^ 2 * r ^ (2 * n))
      (Real.circleAverage (fun z ↦ ‖f z‖ ^ 2) 0 r) := by
  have habs := summable_norm_diskTaylorCoeff_mul_pow hf hr0 hr1
  have hsq : Summable (fun n : ℕ ↦ ‖Complex.diskTaylorCoeff f n‖ ^ 2 * r ^ (2 * n)) := by
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp habs.tendsto_atTop_zero 1 zero_lt_one
    rw [← summable_nat_add_iff N] at habs ⊢
    refine Summable.of_nonneg_of_le
      (fun n ↦ mul_nonneg (sq_nonneg _) (pow_nonneg hr0 _)) (fun n ↦ ?_) habs
    have hle : ‖Complex.diskTaylorCoeff f (n + N)‖ * r ^ (n + N) ≤ 1 := by
      have h1 := hN (n + N) (Nat.le_add_left N n)
      rw [dist_zero_right,
        Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (pow_nonneg hr0 _))] at h1
      exact h1.le
    rw [show ‖Complex.diskTaylorCoeff f (n + N)‖ ^ 2 * r ^ (2 * (n + N)) =
        (‖Complex.diskTaylorCoeff f (n + N)‖ * r ^ (n + N)) ^ 2 by
      rw [mul_pow, ← pow_mul, mul_comm _ 2]]
    nlinarith [mul_nonneg (norm_nonneg (Complex.diskTaylorCoeff f (n + N)))
      (pow_nonneg hr0 (n + N))]
  let S : ℕ → ℝ → ℂ := fun N θ ↦ ∑ n ∈ Finset.range N,
    Complex.diskTaylorCoeff f n * ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ n
  let B : ℝ := ∑' n : ℕ, ‖Complex.diskTaylorCoeff f n‖ * r ^ n
  have hS_bound : ∀ (N : ℕ) (θ : ℝ), ‖‖S N θ‖ ^ 2‖ ≤ B ^ 2 := fun N θ ↦ by
    rw [Real.norm_of_nonneg (sq_nonneg _)]; refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    calc ‖S N θ‖
        ≤ ∑ n ∈ Finset.range N,
            ‖Complex.diskTaylorCoeff f n *
              ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ n‖ :=
          norm_sum_le _ _
      _ = ∑ n ∈ Finset.range N, ‖Complex.diskTaylorCoeff f n‖ * r ^ n :=
          Finset.sum_congr rfl fun n _ ↦ by
            rw [norm_mul, norm_pow, norm_mul, Complex.norm_of_nonneg hr0,
              Complex.norm_exp_I_mul_ofReal, mul_one]
      _ ≤ B := habs.sum_le_tsum (Finset.range N) fun _ _ ↦
          mul_nonneg (norm_nonneg _) (pow_nonneg hr0 _)
  have hS_lim : ∀ θ : ℝ, Tendsto (fun N : ℕ ↦ ‖S N θ‖ ^ 2) atTop
        (𝓝 (‖f ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ^ 2)) := fun θ ↦ by
    have hmem : (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hr0,
        Complex.norm_exp_I_mul_ofReal, mul_one]; exact hr1
    exact ((Complex.hasSum_taylorSeries_on_ball hf hmem).congr_fun fun n ↦ by
      rw [sub_zero, smul_eq_mul, smul_eq_mul, Complex.diskTaylorCoeff_def, div_eq_mul_inv]
      ring).tendsto_sum_nat.norm.pow 2
  have havg_tend :
      Tendsto (fun N : ℕ ↦ (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖S N θ‖ ^ 2)
        atTop (𝓝 (Real.circleAverage (fun z ↦ ‖f z‖ ^ 2) 0 r)) := by
    have hcircle : Real.circleAverage (fun z ↦ ‖f z‖ ^ 2) 0 r =
        (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
          ‖f ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ^ 2 := by
      rw [Real.circleAverage_def, smul_eq_mul]; congr 1
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      rw [circleMap_zero, mul_comm (θ : ℂ) Complex.I]
    rw [hcircle]; refine tendsto_const_nhds.mul ?_
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ B ^ 2)
      (Eventually.of_forall fun N ↦
        (by fun_prop : Continuous (fun θ : ℝ ↦ ‖S N θ‖ ^ 2)).aestronglyMeasurable)
      (Eventually.of_forall fun N ↦ Eventually.of_forall fun θ _ ↦ hS_bound N θ)
      intervalIntegrable_const (Eventually.of_forall fun θ _ ↦ hS_lim θ)
  have hsum_eq :
      (fun N : ℕ ↦ ∑ n ∈ Finset.range N, ‖Complex.diskTaylorCoeff f n‖ ^ 2 * r ^ (2 * n)) =
        fun N : ℕ ↦ (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖S N θ‖ ^ 2 :=
    funext fun N ↦ (circleAverage_partialSum_norm_sq r N).symm
  rw [← hsum_eq] at havg_tend
  rw [← tendsto_nhds_unique hsq.hasSum.tendsto_sum_nat havg_tend]; exact hsq.hasSum

end TaylorAndCircleParseval

/-! ### 2. Unconditional $\mathbb{R}_{\ge 0}^\infty$ Weighted Bergman Parseval Identities -/

section LIntegralParseval

private lemma measurable_indicator_of_continuousOn {φ : ℂ → ℝ≥0∞}
    (hcont : ContinuousOn φ (ball (0 : ℂ) 1)) :
    Measurable ((ball (0 : ℂ) 1).indicator φ) := by
  classical
  have hpw : (ball (0 : ℂ) 1).indicator φ = (ball (0 : ℂ) 1).piecewise φ 0 := by
    funext z; simp [Set.indicator, Set.piecewise]
  rw [hpw]; exact hcont.measurable_piecewise continuousOn_const isOpen_ball.measurableSet

private lemma lintegral_normalizedWeightedDiskAreaMeasure_eq {α : ℝ} (hα : -1 < α)
    (φ : ℂ → ℝ≥0∞) :
    ∫⁻ z, φ z ∂Complex.normalizedWeightedDiskAreaMeasure α =
      ENNReal.ofReal (α + 1) * ∫⁻ z, φ z ∂Complex.weightedDiskAreaMeasure α := by
  rw [normalizedWeightedDiskAreaMeasure_eq_smul hα, lintegral_smul_measure, smul_eq_mul]

private lemma setLIntegral_circleMap_norm_sq {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1)) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ∫⁻ θ in Ioo (-Real.pi) Real.pi, ENNReal.ofReal (‖g (circleMap 0 r θ)‖ ^ 2) =
      ENNReal.ofReal (2 * Real.pi * Real.circleAverage (fun z ↦ ‖g z‖ ^ 2) 0 r) := by
  have hcont : Continuous (fun θ : ℝ ↦ ‖g (circleMap 0 r θ)‖ ^ 2) := by
    refine (hg.continuousOn.comp_continuous (continuous_circleMap 0 r) fun θ ↦ ?_).norm.pow 2
    rw [mem_ball_zero_iff, norm_circleMap_zero, abs_of_pos hr0]; exact hr1
  have hint : IntegrableOn (fun θ : ℝ ↦ ‖g (circleMap 0 r θ)‖ ^ 2) (Ioo (-Real.pi) Real.pi)
      volume :=
    (hcont.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ ↦ sq_nonneg _)]
  congr 1
  have hIoo : ∫ θ in Ioo (-Real.pi) Real.pi, ‖g (circleMap 0 r θ)‖ ^ 2 =
      ∫ θ in (-Real.pi)..Real.pi, ‖g (circleMap 0 r θ)‖ ^ 2 := by
    rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
      MeasureTheory.integral_Ioc_eq_integral_Ioo]
  have hper : Function.Periodic (fun θ : ℝ ↦ ‖g (circleMap 0 r θ)‖ ^ 2) (2 * Real.pi) :=
    fun θ ↦ by dsimp only; rw [periodic_circleMap 0 r θ]
  have hshift := hper.intervalIntegral_add_eq (-Real.pi) 0
  rw [show -Real.pi + 2 * Real.pi = Real.pi by ring, zero_add] at hshift
  rw [hIoo, hshift, Real.circleAverage_def, smul_eq_mul]
  field_simp [Real.two_pi_pos.ne']

private lemma setLIntegral_beta_weight_mul_pow {β : ℝ} (hβ : -1 < β) (n : ℕ) :
    ∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal (2 * r * (1 - r ^ 2) ^ β * r ^ (2 * n)) =
      ENNReal.ofReal
        (Real.Gamma ((n : ℝ) + 1) * Real.Gamma (β + 1) / Real.Gamma ((n : ℝ) + β + 2)) := by
  let _ : Fact (1 ≤ (2 : ℝ)) := ⟨by norm_num⟩
  let _ : Fact (-1 < β) := ⟨hβ⟩
  let m := Complex.DiskWeightedBergmanSpace.monomial (2 : ℝ) β n
  have hm_int := Complex.integrableOn_radial_circleAverage_weighted m.integrable_norm_rpow
  have hnorm := Complex.DiskWeightedBergmanSpace.norm_monomial_rpow (p := (2 : ℝ)) (α := β) n
  rw [m.norm_rpow_eq_integral,
    Complex.integral_weightedDiskAreaMeasure_eq_integral_circleAverage_real
      m.integrable_norm_rpow] at hnorm
  have havg : ∀ r ∈ Ioo (0 : ℝ) 1,
      Real.circleAverage (fun z ↦ ‖m z‖ ^ (2 : ℝ)) 0 r = r ^ (2 * n) := by
    intro r ⟨hr0, hr1⟩
    have hcongr : Real.circleAverage (fun z ↦ ‖m z‖ ^ (2 : ℝ)) 0 r =
        Real.circleAverage (fun _ ↦ r ^ (2 * n)) 0 r := by
      refine Real.circleAverage_congr_sphere fun w hw ↦ ?_
      have hwn : ‖w‖ = r := by simpa [mem_sphere_zero_iff_norm, abs_of_pos hr0] using hw
      have hwm : w ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff, hwn]; exact hr1
      rw [Complex.DiskWeightedBergmanSpace.monomial_apply_of_mem 2 β n hwm, norm_pow, hwn,
        Real.rpow_two, ← pow_mul, mul_comm n 2]
    rw [hcongr, Real.circleAverage_const]
  have hint_fn : IntegrableOn (fun r : ℝ ↦ 2 * r * (1 - r ^ 2) ^ β * r ^ (2 * n))
      (Ioo (0 : ℝ) 1) volume :=
    hm_int.congr_fun (fun r hr ↦ by dsimp only; rw [havg r hr]) measurableSet_Ioo
  have heq : ∫ r in Ioo (0 : ℝ) 1, 2 * r * (1 - r ^ 2) ^ β * r ^ (2 * n) =
      Real.Gamma ((n : ℝ) + 1) * Real.Gamma (β + 1) / Real.Gamma ((n : ℝ) + β + 2) := by
    calc ∫ r in Ioo (0 : ℝ) 1, 2 * r * (1 - r ^ 2) ^ β * r ^ (2 * n)
        = ∫ r in Ioo (0 : ℝ) 1,
            2 * r * (1 - r ^ 2) ^ β * Real.circleAverage (fun z ↦ ‖m z‖ ^ (2 : ℝ)) 0 r :=
          setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ by rw [havg r hr]
      _ = Real.Gamma ((n : ℝ) + 1) * Real.Gamma (β + 1) / Real.Gamma ((n : ℝ) + β + 2) := by
          convert hnorm using 3 <;> ring
  have hnn : ∀ᵐ r ∂volume.restrict (Ioo (0 : ℝ) 1),
      0 ≤ 2 * r * (1 - r ^ 2) ^ β * r ^ (2 * n) :=
    ae_restrict_of_forall_mem measurableSet_Ioo fun _ ⟨hr0, hr1⟩ ↦
      mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg (by nlinarith) _))
        (pow_nonneg hr0.le _)
  rw [← heq, ofReal_integral_eq_lintegral_ofReal hint_fn hnn]

private lemma lintegral_norm_sq_weightedDiskAreaMeasure_eq_tsum {β : ℝ} (hβ : -1 < β)
    {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1)) :
    ∫⁻ z, ENNReal.ofReal (‖g z‖ ^ 2) ∂Complex.weightedDiskAreaMeasure β =
      ∑' n : ℕ,
        ENNReal.ofReal
          ((Real.Gamma ((n : ℝ) + 1) * Real.Gamma (β + 1) / Real.Gamma ((n : ℝ) + β + 2)) *
            ‖Complex.diskTaylorCoeff g n‖ ^ 2) := by
  let G : ℂ → ℝ≥0∞ := (ball (0 : ℂ) 1).indicator (fun z ↦ ENNReal.ofReal (‖g z‖ ^ 2))
  have hG_meas : Measurable G := measurable_indicator_of_continuousOn
    (ENNReal.continuous_ofReal.continuousOn.comp
      ((hg.continuousOn.norm).pow 2) fun _ _ ↦ Set.mem_univ _)
  have hG_ae : (fun z ↦ ENNReal.ofReal (‖g z‖ ^ 2)) =ᵐ[Complex.weightedDiskAreaMeasure β] G :=
    (Complex.ae_mem_ball_weightedDiskAreaMeasure β).mono fun z hz ↦ by
      dsimp only [G]; rw [indicator_of_mem hz]
  have hmeas_w : Measurable (fun z : ℂ ↦ ENNReal.ofReal ((1 - ‖z‖ ^ 2) ^ β)) :=
    ((continuous_const.sub (continuous_norm.pow 2)).measurable.pow_const β).ennreal_ofReal
  rw [lintegral_congr_ae hG_ae, Complex.weightedDiskAreaMeasure_def,
    lintegral_withDensity_eq_lintegral_mul _ hmeas_w hG_meas,
    Complex.lintegral_diskAreaMeasure_eq_polar _ (hmeas_w.mul hG_meas)]
  have hterm_meas : ∀ n : ℕ,
      Measurable (fun r : ℝ ↦
        ENNReal.ofReal
          (2 * r * (1 - r ^ 2) ^ β * r ^ (2 * n) * ‖Complex.diskTaylorCoeff g n‖ ^ 2)) :=
    fun n ↦ (((((measurable_const.mul measurable_id).mul
      ((continuous_const.sub (continuous_pow 2)).measurable.pow_const β)).mul
      (measurable_id.pow_const (2 * n))).mul measurable_const)).ennreal_ofReal
  have hcongr :
      ∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal r * ∫⁻ θ in Ioo (-Real.pi) Real.pi,
          ((fun z : ℂ ↦ ENNReal.ofReal ((1 - ‖z‖ ^ 2) ^ β)) * G) (circleMap 0 r θ) =
      ∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal Real.pi * ∑' n : ℕ,
          ENNReal.ofReal
            (2 * r * (1 - r ^ 2) ^ β * r ^ (2 * n) * ‖Complex.diskTaylorCoeff g n‖ ^ 2) := by
    refine setLIntegral_congr_fun measurableSet_Ioo fun r ⟨hr0, hr1⟩ ↦ ?_
    have hnorm : ∀ θ : ℝ, ‖circleMap 0 r θ‖ = r :=
      fun θ ↦ by rw [norm_circleMap_zero, abs_of_pos hr0]
    have hG_cm : ∀ θ : ℝ, G (circleMap 0 r θ) = ENNReal.ofReal (‖g (circleMap 0 r θ)‖ ^ 2) :=
      fun θ ↦ by
        dsimp only [G]; rw [indicator_of_mem (by rw [mem_ball_zero_iff, hnorm]; exact hr1)]
    have hc_avg := circleAverage_norm_sq_eq_tsum hg hr0.le hr1
    have h1 : 0 ≤ (1 - r ^ 2) ^ β := Real.rpow_nonneg (by nlinarith) _
    have hβ_nn : 0 ≤ 2 * r * (1 - r ^ 2) ^ β := mul_nonneg (by positivity) h1
    have htsum_enn :
        ENNReal.ofReal (Real.circleAverage (fun z ↦ ‖g z‖ ^ 2) 0 r) =
          ∑' n : ℕ, ENNReal.ofReal (‖Complex.diskTaylorCoeff g n‖ ^ 2 * r ^ (2 * n)) := by
      rw [← hc_avg.tsum_eq, ENNReal.ofReal_tsum_of_nonneg
        (fun n ↦ mul_nonneg (sq_nonneg _) (pow_nonneg hr0.le _)) hc_avg.summable]
    simp_rw [Pi.mul_apply, hnorm, hG_cm]
    rw [lintegral_const_mul' (ENNReal.ofReal ((1 - r ^ 2) ^ β)) _ ENNReal.ofReal_ne_top,
      setLIntegral_circleMap_norm_sq hg hr0 hr1, ← ENNReal.ofReal_mul h1,
      ← ENNReal.ofReal_mul hr0.le,
      show r * ((1 - r ^ 2) ^ β * (2 * Real.pi * Real.circleAverage (fun z ↦ ‖g z‖ ^ 2) 0 r)) =
        Real.pi * (2 * r * (1 - r ^ 2) ^ β * Real.circleAverage (fun z ↦ ‖g z‖ ^ 2) 0 r) by
        ring,
      ENNReal.ofReal_mul Real.pi_pos.le, ENNReal.ofReal_mul hβ_nn, htsum_enn,
      ← ENNReal.tsum_mul_left]
    congr 1; refine tsum_congr fun n ↦ ?_
    rw [← ENNReal.ofReal_mul hβ_nn]; congr 1; ring
  rw [hcongr, lintegral_const_mul' (ENNReal.ofReal Real.pi) _ ENNReal.ofReal_ne_top, ← mul_assoc,
    ← ENNReal.ofReal_mul (inv_pos.mpr Real.pi_pos).le, inv_mul_cancel₀ Real.pi_pos.ne',
    ENNReal.ofReal_one, one_mul, lintegral_tsum fun n ↦ (hterm_meas n).aemeasurable]
  refine tsum_congr fun n ↦ ?_
  rw [show (fun r : ℝ ↦
        ENNReal.ofReal
          (2 * r * (1 - r ^ 2) ^ β * r ^ (2 * n) * ‖Complex.diskTaylorCoeff g n‖ ^ 2)) =
      fun r : ℝ ↦ ENNReal.ofReal (‖Complex.diskTaylorCoeff g n‖ ^ 2) *
        ENNReal.ofReal (2 * r * (1 - r ^ 2) ^ β * r ^ (2 * n)) from funext fun r ↦ by
      rw [← ENNReal.ofReal_mul (sq_nonneg _), mul_comm (‖Complex.diskTaylorCoeff g n‖ ^ 2)],
    lintegral_const_mul' (ENNReal.ofReal (‖Complex.diskTaylorCoeff g n‖ ^ 2)) _
      ENNReal.ofReal_ne_top,
    setLIntegral_beta_weight_mul_pow hβ n, ← ENNReal.ofReal_mul (sq_nonneg _), mul_comm]

/-- Unconditional $\mathbb{R}_{\ge 0}^\infty$ Parseval identity for $\|f\|_{A_\alpha^2}^2$:
for `-1 < α` and holomorphic `f` on `Metric.ball (0 : ℂ) 1`, the weighted $L^2$ Lebesgue
integral equals
`∑' n, ENNReal.ofReal (Γ(α + 2) * n! / Γ(n + α + 2) * ‖Complex.diskTaylorCoeff f n‖ ^ 2)`. -/
theorem bergmanNorm_two_lintegral_eq_tsum {α : ℝ} (hα : -1 < α) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) :
    ∫⁻ z, ENNReal.ofReal (‖f z‖ ^ 2) ∂Complex.normalizedWeightedDiskAreaMeasure α =
      ∑' n : ℕ, ENNReal.ofReal (Real.Gamma (α + 2) * (n.factorial : ℝ) /
        Real.Gamma ((n : ℝ) + α + 2) * ‖Complex.diskTaylorCoeff f n‖ ^ 2) := by
  have hα1 : 0 < α + 1 := by linarith
  rw [lintegral_normalizedWeightedDiskAreaMeasure_eq hα,
    lintegral_norm_sq_weightedDiskAreaMeasure_eq_tsum hα hf, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  rw [← ENNReal.ofReal_mul hα1.le]
  congr 1
  have hGn : Real.Gamma ((n : ℝ) + 1) = (n.factorial : ℝ) := Real.Gamma_nat_eq_factorial n
  have hGa : Real.Gamma (α + 2) = (α + 1) * Real.Gamma (α + 1) := by
    simpa [add_assoc, one_add_one_eq_two] using Real.Gamma_add_one hα1.ne'
  rw [hGn, hGa]; ring

/-- Unconditional $\mathbb{R}_{\ge 0}^\infty$ Parseval identity for
`∫⁻ z, ENNReal.ofReal (‖deriv f z‖ ^ 2 * (1 - ‖z‖ ^ 2) ^ 2)` against
`Complex.normalizedWeightedDiskAreaMeasure α`. -/
theorem weighted_deriv_sq_lintegral_eq_tsum {α : ℝ} (hα : -1 < α) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) :
    ∫⁻ z, ENNReal.ofReal (‖deriv f z‖ ^ 2 * (1 - ‖z‖ ^ 2) ^ 2)
        ∂Complex.normalizedWeightedDiskAreaMeasure α =
      ∑' n : ℕ,
        ENNReal.ofReal
          ((α + 1) * (α + 2) * ((n : ℝ) / ((n : ℝ) + α + 2)) *
            (Real.Gamma (α + 2) * (n.factorial : ℝ) / Real.Gamma ((n : ℝ) + α + 2)) *
            ‖Complex.diskTaylorCoeff f n‖ ^ 2) := by
  have hα1 : 0 < α + 1 := by linarith
  have hα2 : 0 < α + 2 := by linarith
  have hdf : DifferentiableOn ℂ (deriv f) (ball (0 : ℂ) 1) :=
    (hf.analyticOnNhd isOpen_ball).deriv.differentiableOn
  let H : ℂ → ℝ≥0∞ := (ball (0 : ℂ) 1).indicator
    (fun z ↦ ENNReal.ofReal (‖deriv f z‖ ^ 2 * (1 - ‖z‖ ^ 2) ^ 2))
  let D : ℂ → ℝ≥0∞ := (ball (0 : ℂ) 1).indicator (fun z ↦ ENNReal.ofReal (‖deriv f z‖ ^ 2))
  have hD_meas : Measurable D := measurable_indicator_of_continuousOn
    (ENNReal.continuous_ofReal.continuousOn.comp
      ((hdf.continuousOn.norm).pow 2) fun _ _ ↦ Set.mem_univ _)
  have hH_meas : Measurable H := measurable_indicator_of_continuousOn
    (ENNReal.continuous_ofReal.continuousOn.comp (((hdf.continuousOn.norm).pow 2).mul
      ((continuous_const.sub (continuous_norm.pow 2)).continuousOn.pow 2))
      fun _ _ ↦ Set.mem_univ _)
  have hH_ae : (fun z ↦ ENNReal.ofReal (‖deriv f z‖ ^ 2 * (1 - ‖z‖ ^ 2) ^ 2))
      =ᵐ[Complex.weightedDiskAreaMeasure α] H :=
    (Complex.ae_mem_ball_weightedDiskAreaMeasure α).mono fun z hz ↦ by simp [H, hz]
  have hD_ae : (fun z ↦ ENNReal.ofReal (‖deriv f z‖ ^ 2))
      =ᵐ[Complex.weightedDiskAreaMeasure (α + 2)] D :=
    (Complex.ae_mem_ball_weightedDiskAreaMeasure (α + 2)).mono fun z hz ↦ by simp [D, hz]
  have hmeasure_eq :
      ∫⁻ z, ENNReal.ofReal (‖deriv f z‖ ^ 2 * (1 - ‖z‖ ^ 2) ^ 2)
          ∂Complex.weightedDiskAreaMeasure α =
        ∫⁻ z, ENNReal.ofReal (‖deriv f z‖ ^ 2) ∂Complex.weightedDiskAreaMeasure (α + 2) := by
    have hwα : Measurable (fun z : ℂ ↦ ENNReal.ofReal ((1 - ‖z‖ ^ 2) ^ α)) :=
      ((continuous_const.sub (continuous_norm.pow 2)).measurable.pow_const α).ennreal_ofReal
    have hwα2 : Measurable (fun z : ℂ ↦ ENNReal.ofReal ((1 - ‖z‖ ^ 2) ^ (α + 2))) :=
      ((continuous_const.sub (continuous_norm.pow 2)).measurable.pow_const (α + 2)).ennreal_ofReal
    rw [lintegral_congr_ae hH_ae, lintegral_congr_ae hD_ae,
      Complex.weightedDiskAreaMeasure_def, Complex.weightedDiskAreaMeasure_def,
      lintegral_withDensity_eq_lintegral_mul _ hwα hH_meas,
      lintegral_withDensity_eq_lintegral_mul _ hwα2 hD_meas]
    refine lintegral_congr_ae (Complex.ae_mem_ball_diskAreaMeasure.mono fun z hz ↦ ?_)
    have hz1 : 0 < 1 - ‖z‖ ^ 2 := by
      have hzn := mem_ball_zero_iff.mp hz; nlinarith [norm_nonneg z]
    simp only [Pi.mul_apply, H, D, indicator_of_mem hz]
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hz1.le _),
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hz1.le _)]
    congr 1; rw [Real.rpow_add hz1, Real.rpow_two]; ring
  rw [lintegral_normalizedWeightedDiskAreaMeasure_eq hα, hmeasure_eq,
    lintegral_norm_sq_weightedDiskAreaMeasure_eq_tsum (by linarith : -1 < α + 2) hdf,
    ← ENNReal.tsum_mul_left]
  let F : ℕ → ℝ≥0∞ := fun n ↦
    ENNReal.ofReal
      ((α + 1) * (α + 2) * ((n : ℝ) / ((n : ℝ) + α + 2)) *
        (Real.Gamma (α + 2) * (n.factorial : ℝ) / Real.Gamma ((n : ℝ) + α + 2)) *
        ‖Complex.diskTaylorCoeff f n‖ ^ 2)
  change (∑' m : ℕ, _) = ∑' n : ℕ, F n
  conv_rhs => rw [tsum_eq_zero_add' CompleteLattice.summable]
  have hF0 : F 0 = 0 := by simp [F]
  rw [hF0, zero_add]
  refine tsum_congr fun m ↦ ?_
  rw [← ENNReal.ofReal_mul hα1.le]
  dsimp [F]; congr 1
  rw [diskTaylorCoeff_deriv hf m, norm_mul, Complex.norm_natCast, mul_pow]
  have hmα3_pos : 0 < (m : ℝ) + α + 3 := by linarith [Nat.cast_nonneg (α := ℝ) m]
  have hGa_pos : 0 < Real.Gamma ((m : ℝ) + α + 3) := Real.Gamma_pos_of_pos hmα3_pos
  rw [show (m : ℝ) + (α + 2) + 2 = (m : ℝ) + α + 3 + 1 by ring,
    show ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 by push_cast; ring,
    show (m : ℝ) + 1 + α + 2 = (m : ℝ) + α + 3 by ring,
    Real.Gamma_nat_eq_factorial m, Real.Gamma_add_one hα2.ne',
    Real.Gamma_add_one hmα3_pos.ne', Nat.factorial_succ, Nat.cast_mul]
  push_cast; field_simp [hmα3_pos.ne', hGa_pos.ne']

end LIntegralParseval

/-! ### 3. Lemma 3.6 (`LemParseval`): Weighted Parseval Identity and Vanishing Bound -/

section LemmaParseval

/-- Real `HasSum` version of the weighted derivative Parseval identity (Lemma 3.6) whenever
`z ↦ ‖deriv f z‖ ^ 2 * (1 - ‖z‖ ^ 2) ^ 2` is integrable against
`Complex.normalizedWeightedDiskAreaMeasure α`. -/
theorem hasSum_weighted_deriv_sq {α : ℝ} (hα : -1 < α) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hint : Integrable (fun z ↦ ‖deriv f z‖ ^ 2 * (1 - ‖z‖ ^ 2) ^ 2)
      (Complex.normalizedWeightedDiskAreaMeasure α)) :
    HasSum
      (fun n : ℕ ↦
        (α + 1) * (α + 2) * ((n : ℝ) / ((n : ℝ) + α + 2)) *
          (Real.Gamma (α + 2) * (n.factorial : ℝ) / Real.Gamma ((n : ℝ) + α + 2)) *
          ‖Complex.diskTaylorCoeff f n‖ ^ 2)
      (∫ z, ‖deriv f z‖ ^ 2 * (1 - ‖z‖ ^ 2) ^ 2
        ∂Complex.normalizedWeightedDiskAreaMeasure α) := by
  let c : ℕ → ℝ := fun n ↦
    (α + 1) * (α + 2) * ((n : ℝ) / ((n : ℝ) + α + 2)) *
      (Real.Gamma (α + 2) * (n.factorial : ℝ) / Real.Gamma ((n : ℝ) + α + 2)) *
      ‖Complex.diskTaylorCoeff f n‖ ^ 2
  let I : ℝ :=
    ∫ z, ‖deriv f z‖ ^ 2 * (1 - ‖z‖ ^ 2) ^ 2 ∂Complex.normalizedWeightedDiskAreaMeasure α
  have hα1 : 0 < α + 1 := by linarith
  have hα2 : 0 < α + 2 := by linarith
  have hc_nn : ∀ n : ℕ, 0 ≤ c n := fun n ↦ by
    have hnα2 : 0 < (n : ℝ) + α + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hG1 : 0 < Real.Gamma (α + 2) := Real.Gamma_pos_of_pos hα2
    have hG2 : 0 < Real.Gamma ((n : ℝ) + α + 2) := Real.Gamma_pos_of_pos hnα2
    dsimp [c]; positivity
  have hI_nn : 0 ≤ I := integral_nonneg fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hI_enn : ENNReal.ofReal I = ∑' n : ℕ, ENNReal.ofReal (c n) := by
    rw [← weighted_deriv_sq_lintegral_eq_tsum hα hf]
    exact ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))
  have hsumm : Summable c := summable_of_sum_le hc_nn fun s ↦
    (ENNReal.ofReal_le_ofReal_iff hI_nn).mp
      (by rw [ENNReal.ofReal_sum_of_nonneg fun n _ ↦ hc_nn n, hI_enn]; exact sum_le_tsum s)
  have hI_eq : ∑' n : ℕ, c n = I := (ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg hc_nn) hI_nn).mp
    (by rw [ENNReal.ofReal_tsum_of_nonneg hc_nn hsumm, hI_enn])
  change HasSum c I; rw [← hI_eq]; exact hsumm.hasSum

/-- Lemma 3.6 (`LemParseval`), Part 1: for `-1 < α` and holomorphic `f` on
`Metric.ball (0 : ℂ) 1` with `‖deriv f z‖ ^ 2 * (1 - ‖z‖ ^ 2) ^ 2` integrable against
`Complex.normalizedWeightedDiskAreaMeasure α`,
`(α + 1) * (α + 2) * ∑' n, (n / (n + α + 2)) * (Γ(α + 2) * n! / Γ(n + α + 2)) * |a_n|^2`
equals `∫ z, ‖deriv f z‖ ^ 2 * (1 - ‖z‖ ^ 2) ^ 2 ∂Complex.normalizedWeightedDiskAreaMeasure α`.
-/
theorem lemma_parseval_weighted_deriv {α : ℝ} (hα : -1 < α) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hint : Integrable (fun z ↦ ‖deriv f z‖ ^ 2 * (1 - ‖z‖ ^ 2) ^ 2)
      (Complex.normalizedWeightedDiskAreaMeasure α)) :
    (α + 1) * (α + 2) *
        ∑' n : ℕ,
          ((n : ℝ) / ((n : ℝ) + α + 2)) *
            (Real.Gamma (α + 2) * (n.factorial : ℝ) / Real.Gamma ((n : ℝ) + α + 2)) *
            ‖Complex.diskTaylorCoeff f n‖ ^ 2 =
      ∫ z, ‖deriv f z‖ ^ 2 * (1 - ‖z‖ ^ 2) ^ 2
        ∂Complex.normalizedWeightedDiskAreaMeasure α := by
  rw [← (hasSum_weighted_deriv_sq hα hf hint).tsum_eq, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_; ring

/-- Lemma 3.6 (`LemParseval`), Part 2: if in addition `f(0) = ... = f^{(k-1)}(0) = 0` for
some `1 ≤ k`, then `f` defines an element of `Complex.NormalizedWeightedBergmanSpace 2 α` and
`‖f‖_{A_\alpha^2}^2 ≤ ((k + α + 2) / ((α + 1) * (α + 2) * k)) *
  ∫ z, ‖deriv f z‖ ^ 2 * (1 - ‖z‖ ^ 2) ^ 2 ∂Complex.normalizedWeightedDiskAreaMeasure α`. -/
theorem lemma_parseval_vanishing_bound {α : ℝ} (hα : -1 < α) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hint : Integrable (fun z ↦ ‖deriv f z‖ ^ 2 * (1 - ‖z‖ ^ 2) ^ 2)
      (Complex.normalizedWeightedDiskAreaMeasure α))
    {k : ℕ} (hk : 1 ≤ k) (hvan : ∀ j < k, iteratedDeriv j f 0 = 0) :
    ∃ hl : ∫⁻ z in ball (0 : ℂ) 1, Complex.guardedEnormRpow 2 (f z)
        ∂Complex.normalizedWeightedDiskAreaMeasure α < ⊤,
      ‖Complex.NormalizedWeightedBergmanSpace.mkOfDifferentiableOn 2 α f hf hl‖ ^ 2 ≤
        ((k : ℝ) + α + 2) / ((α + 1) * (α + 2) * (k : ℝ)) *
          ∫ z, ‖deriv f z‖ ^ 2 * (1 - ‖z‖ ^ 2) ^ 2
            ∂Complex.normalizedWeightedDiskAreaMeasure α := by
  have hα1 : 0 < α + 1 := by linarith
  have hα2 : 0 < α + 2 := by linarith
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hkα2_pos : 0 < (k : ℝ) + α + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  let C : ℝ := ((k : ℝ) + α + 2) / ((α + 1) * (α + 2) * (k : ℝ))
  have hC_nn : 0 ≤ C := by dsimp [C]; positivity
  let a : ℕ → ℝ := fun n ↦
    Real.Gamma (α + 2) * (n.factorial : ℝ) / Real.Gamma ((n : ℝ) + α + 2) *
      ‖Complex.diskTaylorCoeff f n‖ ^ 2
  let b : ℕ → ℝ := fun n ↦
    (α + 1) * (α + 2) * ((n : ℝ) / ((n : ℝ) + α + 2)) *
      (Real.Gamma (α + 2) * (n.factorial : ℝ) / Real.Gamma ((n : ℝ) + α + 2)) *
      ‖Complex.diskTaylorCoeff f n‖ ^ 2
  have ha_le : ∀ n : ℕ, a n ≤ C * b n := fun n ↦ by
    by_cases hnk : n < k
    · have hcoeff0 : Complex.diskTaylorCoeff f n = 0 := by
        rw [Complex.diskTaylorCoeff_def, hvan n hnk, zero_div]
      simp [a, b, hcoeff0]
    · have hkn : (k : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (not_lt.mp hnk)
      have hnα2_pos : 0 < (n : ℝ) + α + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have ha_nn : 0 ≤ a n := by
        have hG1 : 0 < Real.Gamma (α + 2) := Real.Gamma_pos_of_pos hα2
        have hG2 : 0 < Real.Gamma ((n : ℝ) + α + 2) := Real.Gamma_pos_of_pos hnα2_pos
        dsimp [a]; positivity
      have hfactor : C * ((α + 1) * (α + 2) * ((n : ℝ) / ((n : ℝ) + α + 2))) =
          (((k : ℝ) + α + 2) / (k : ℝ)) * ((n : ℝ) / ((n : ℝ) + α + 2)) := by
        dsimp [C]; field_simp [hα1.ne', hα2.ne', hk_pos.ne']
      have hone_le : 1 ≤ C * ((α + 1) * (α + 2) * ((n : ℝ) / ((n : ℝ) + α + 2))) := by
        rw [hfactor, div_mul_div_comm, one_le_div (mul_pos hk_pos hnα2_pos)]; nlinarith
      calc a n = 1 * a n := (one_mul _).symm
        _ ≤ C * ((α + 1) * (α + 2) * ((n : ℝ) / ((n : ℝ) + α + 2))) * a n :=
            mul_le_mul_of_nonneg_right hone_le ha_nn
        _ = C * b n := by dsimp [a, b]; ring
  let I : ℝ :=
    ∫ z, ‖deriv f z‖ ^ 2 * (1 - ‖z‖ ^ 2) ^ 2 ∂Complex.normalizedWeightedDiskAreaMeasure α
  have hI_nn : 0 ≤ I := integral_nonneg fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hlint_le :
      ∫⁻ z, ENNReal.ofReal (‖f z‖ ^ 2) ∂Complex.normalizedWeightedDiskAreaMeasure α ≤
        ENNReal.ofReal (C * I) := by
    have hI_enn : ENNReal.ofReal I = ∑' n : ℕ, ENNReal.ofReal (b n) := by
      rw [← weighted_deriv_sq_lintegral_eq_tsum hα hf]
      exact ofReal_integral_eq_lintegral_ofReal hint
        (Eventually.of_forall fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))
    calc ∫⁻ z, ENNReal.ofReal (‖f z‖ ^ 2) ∂Complex.normalizedWeightedDiskAreaMeasure α
        = ∑' n : ℕ, ENNReal.ofReal (a n) := bergmanNorm_two_lintegral_eq_tsum hα hf
      _ ≤ ∑' n : ℕ, ENNReal.ofReal C * ENNReal.ofReal (b n) := tsum_le_tsum fun n ↦ by
          rw [← ENNReal.ofReal_mul hC_nn]; exact ENNReal.ofReal_le_ofReal (ha_le n)
      _ = ENNReal.ofReal (C * I) := by
          rw [ENNReal.tsum_mul_left, ← hI_enn, ← ENNReal.ofReal_mul hC_nn]
  have hl : ∫⁻ z in ball (0 : ℂ) 1, Complex.guardedEnormRpow 2 (f z)
      ∂Complex.normalizedWeightedDiskAreaMeasure α < ⊤ := by
    have hle :
        (∫⁻ z in ball (0 : ℂ) 1, Complex.guardedEnormRpow 2 (f z)
            ∂Complex.normalizedWeightedDiskAreaMeasure α) ≤
          ∫⁻ z, ENNReal.ofReal (‖f z‖ ^ 2) ∂Complex.normalizedWeightedDiskAreaMeasure α := by
      refine (setLIntegral_le_lintegral _ _).trans (lintegral_mono fun z ↦ ?_)
      rw [Complex.guardedEnormRpow_of_pos two_pos, ← ofReal_norm,
        ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) two_pos.le, Real.rpow_two]
    exact (hle.trans hlint_le).trans_lt ENNReal.ofReal_lt_top
  refine ⟨hl, ?_⟩
  let g : Complex.NormalizedWeightedBergmanSpace 2 α :=
    Complex.NormalizedWeightedBergmanSpace.mkOfDifferentiableOn 2 α f hf hl
  have hf_int : Integrable (fun z ↦ ‖f z‖ ^ 2)
      (Complex.normalizedWeightedDiskAreaMeasure α) := by
    refine (integrable_norm_rpow_of_normalizedBergman two_pos g).congr
      ((ae_mem_ball_normalizedWeightedDiskAreaMeasure α).mono fun z hz ↦ ?_)
    dsimp only
    rw [Complex.NormalizedWeightedBergmanSpace.mkOfDifferentiableOn_apply_of_mem 2 α f hf hl hz,
      Real.rpow_two]
  have hnorm_eq : ‖g‖ ^ 2 = ∫ z, ‖f z‖ ^ 2 ∂Complex.normalizedWeightedDiskAreaMeasure α := by
    rw [← Real.rpow_two ‖g‖, norm_normalizedBergman_rpow_eq_integral two_pos g]
    refine integral_congr_ae
      ((ae_mem_ball_normalizedWeightedDiskAreaMeasure α).mono fun z hz ↦ ?_)
    dsimp only
    rw [Complex.NormalizedWeightedBergmanSpace.mkOfDifferentiableOn_apply_of_mem 2 α f hf hl hz,
      Real.rpow_two]
  have hnorm_enn : ENNReal.ofReal (‖g‖ ^ 2) =
      ∫⁻ z, ENNReal.ofReal (‖f z‖ ^ 2) ∂Complex.normalizedWeightedDiskAreaMeasure α := by
    rw [hnorm_eq]
    exact ofReal_integral_eq_lintegral_ofReal hf_int (Eventually.of_forall fun _ ↦ sq_nonneg _)
  rw [← hnorm_enn] at hlint_le
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC_nn hI_nn)).mp hlint_le

end LemmaParseval

end Papers.arxiv_2107_11315
