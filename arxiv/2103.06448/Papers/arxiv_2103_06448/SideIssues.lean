module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dong-Ho Tsai, "Prescribing Oscillation
   Behavior of Solutions to the Heat Equation on $\mathbb{R}^n$ via the Initial Data and its
   Average Integral", arXiv:2103.06448 (v1), https://arxiv.org/abs/2103.06448. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_06448.Defs
public import Papers.arxiv_2103_06448.MellinGaussian

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2103_06448.OscillationTools

/-!
# Symmetry-Breaking Two-Mode Profiles and Spatial Asymptotics as `‖x‖ → ∞`

This module formalizes Section 3 of Dong-Ho Tsai, *Prescribing Oscillation Behavior of Solutions
to the Heat Equation on $\mathbb{R}^n$ via the Initial Data and its Average Integral*
(`arXiv:2103.06448v1`), on a finite-dimensional nontrivial real inner product space `E` under
standard Lean axioms:

1. **Breaking the symmetry condition $p + q = \alpha + \beta$ (`lem_not`)**:
   * `asymmetricCosProfile E m` has origin ball average `cos(m log(τ + 1)) + cos(2m log(τ + 1))`
     (`oscP = -9/8`, `oscQ = 2`, `oscP + oscQ = 7/8`) and `oscAlpha < 0 < oscBeta` for all
     `m > 0`; choosing `m` via `lem_m E` yields `oscP < oscAlpha < oscBeta < oscQ` and
     `oscP + oscQ ≠ oscAlpha + oscBeta` in every dimension `n ≥ 1`.
   * `twoSineSlowProfile E` has `H(τ) = sin(log(τ + 1)) + sin(2 log(τ + 1))`, `oscP + oscQ = 0`,
     four-term `(A, B, C, D)` asymptotic for `u(t, 0)`, and `oscP < oscAlpha < oscBeta < oscQ`.
2. **Spatial behavior as `‖x‖ → ∞` (`u_conv_x`, `space_oscillation_exceeds_average`)**:
   * `spatialOscProfile E` yields `u(t, x) - (sin(log ‖x‖) + (1/n) cos(log ‖x‖)) → 0` as
     `‖x‖ → ∞` (and on `Filter.cocompact E`) for fixed `t > 0`, giving spatial liminf/limsup
     `∓√(1 + 1/n^2)` matching `oscR`/`oscS` and strictly exceeding `oscP = -1` and `oscQ = 1`.
3. **Concrete intended-domain witnesses**: closed-context theorems on `EuclideanSpace ℝ (Fin 3)`
   and `EuclideanSpace ℝ (Fin 1)`.
-/

public section

noncomputable section

namespace Papers.arxiv_2103_06448

open Filter InnerProductSpace MeasureTheory Metric Module Real Set TauCeti
open scoped Topology

/-! ### Trigonometric orthogonality, two-mode bounds, and radial helper lemmas -/

section Helpers

private def twoModeTrig (A₁ B₁ A₂ B₂ x : ℝ) : ℝ :=
  A₁ * Real.cos x + B₁ * Real.sin x + A₂ * Real.cos (2 * x) + B₂ * Real.sin (2 * x)

private lemma twoModeTrig_def (A₁ B₁ A₂ B₂ : ℝ) :
    twoModeTrig A₁ B₁ A₂ B₂ = fun x ↦
      A₁ * Real.cos x + B₁ * Real.sin x + A₂ * Real.cos (2 * x) + B₂ * Real.sin (2 * x) := rfl

private lemma continuous_twoModeTrig (A₁ B₁ A₂ B₂ : ℝ) :
    Continuous (twoModeTrig A₁ B₁ A₂ B₂) := by
  rw [twoModeTrig_def]; fun_prop

private lemma periodic_twoModeTrig (A₁ B₁ A₂ B₂ : ℝ) :
    Function.Periodic (twoModeTrig A₁ B₁ A₂ B₂) (2 * Real.pi) := fun x ↦ by
  simp only [twoModeTrig]
  rw [Real.cos_add_two_pi, Real.sin_add_two_pi,
    show 2 * (x + 2 * Real.pi) = 2 * x + (2 : ℕ) * (2 * Real.pi) by ring,
    Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi]

private lemma abs_twoModeTrig_le (A₁ B₁ A₂ B₂ x : ℝ) :
    |twoModeTrig A₁ B₁ A₂ B₂ x| ≤ |A₁| + |B₁| + |A₂| + |B₂| := by
  dsimp only [twoModeTrig]
  have h1 := abs_add_le
    (A₁ * Real.cos x + B₁ * Real.sin x + A₂ * Real.cos (2 * x)) (B₂ * Real.sin (2 * x))
  have h2 := abs_add_le (A₁ * Real.cos x + B₁ * Real.sin x) (A₂ * Real.cos (2 * x))
  have h3 := abs_add_le (A₁ * Real.cos x) (B₁ * Real.sin x)
  simp only [abs_mul] at h1 h2 h3
  calc _ ≤ |A₁| * |Real.cos x| + |B₁| * |Real.sin x| + |A₂| * |Real.cos (2 * x)| +
          |B₂| * |Real.sin (2 * x)| := by linarith
    _ ≤ |A₁| * 1 + |B₁| * 1 + |A₂| * 1 + |B₂| * 1 := by
        gcongr <;> first | exact Real.abs_cos_le_one _ | exact Real.abs_sin_le_one _
    _ = |A₁| + |B₁| + |A₂| + |B₂| := by ring

private lemma intervalIntegral_twoModeTrig_eq_zero (A₁ B₁ A₂ B₂ : ℝ) :
    ∫ x in (0 : ℝ)..(2 * Real.pi), twoModeTrig A₁ B₁ A₂ B₂ x = 0 := by
  let F : ℝ → ℝ := fun x ↦
    A₁ * Real.sin x - B₁ * Real.cos x +
      ((A₂ / 2) * Real.sin (2 * x) - (B₂ / 2) * Real.cos (2 * x))
  have hd : ∀ x : ℝ, HasDerivAt F (twoModeTrig A₁ B₁ A₂ B₂ x) x := fun x ↦
    ((((Real.hasDerivAt_sin x).const_mul A₁).fun_sub ((Real.hasDerivAt_cos x).const_mul B₁)).fun_add
      ((((hasDerivAt_id' x).const_mul 2).sin.const_mul (A₂ / 2)).fun_sub
        (((hasDerivAt_id' x).const_mul 2).cos.const_mul (B₂ / 2)))).congr_deriv
      (by dsimp only [twoModeTrig]; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := F) (fun x _ ↦ hd x)
    ((continuous_twoModeTrig _ _ _ _).intervalIntegrable _ _)]
  dsimp only [F]
  rw [show 2 * (2 * Real.pi) = 0 + (2 : ℕ) * (2 * Real.pi) by ring,
    Real.sin_two_pi, Real.cos_two_pi, Real.sin_add_nat_mul_two_pi, Real.cos_add_nat_mul_two_pi]
  simp

private lemma intervalIntegral_twoModeTrig_mul_cos (A₁ B₁ A₂ B₂ : ℝ) :
    ∫ x in (0 : ℝ)..(2 * Real.pi), twoModeTrig A₁ B₁ A₂ B₂ x * Real.cos x = Real.pi * A₁ := by
  let F : ℝ → ℝ := fun x ↦
    (A₁ / 2) * x + (A₁ / 2) * (Real.sin x * Real.cos x) + (B₁ / 2) * Real.sin x ^ 2 +
      A₂ * (Real.sin x - (2 / 3 : ℝ) * Real.sin x ^ 3) - (2 / 3 : ℝ) * B₂ * Real.cos x ^ 3
  have hd : ∀ x : ℝ, HasDerivAt F (twoModeTrig A₁ B₁ A₂ B₂ x * Real.cos x) x := fun x ↦ by
    have h1 := ((hasDerivAt_id' x).const_mul (A₁ / 2)).fun_add
      (((Real.hasDerivAt_sin x).fun_mul (Real.hasDerivAt_cos x)).const_mul (A₁ / 2))
    have h2 := ((Real.hasDerivAt_sin x).pow 2).const_mul (B₁ / 2)
    have h3 := ((Real.hasDerivAt_sin x).fun_sub
      (((Real.hasDerivAt_sin x).pow 3).const_mul (2 / 3 : ℝ))).const_mul A₂
    refine (((h1.fun_add h2).fun_add h3).fun_sub
      (((Real.hasDerivAt_cos x).pow 3).const_mul ((2 / 3 : ℝ) * B₂))).congr_deriv ?_
    dsimp only [twoModeTrig]; rw [Real.cos_two_mul', Real.sin_two_mul]; norm_num
    linear_combination -(A₁ / 2 + A₂ * Real.cos x) * Real.sin_sq_add_cos_sq x
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := F) (fun x _ ↦ hd x)
    (((continuous_twoModeTrig _ _ _ _).mul Real.continuous_cos).intervalIntegrable _ _)]
  dsimp only [F]; rw [Real.sin_two_pi, Real.cos_two_pi, Real.sin_zero, Real.cos_zero]; ring

private lemma intervalIntegral_twoModeTrig_mul_sin (A₁ B₁ A₂ B₂ : ℝ) :
    ∫ x in (0 : ℝ)..(2 * Real.pi), twoModeTrig A₁ B₁ A₂ B₂ x * Real.sin x = Real.pi * B₁ := by
  let F : ℝ → ℝ := fun x ↦
    (B₁ / 2) * x - (B₁ / 2) * (Real.sin x * Real.cos x) + (A₁ / 2) * Real.sin x ^ 2 +
      A₂ * (Real.cos x - (2 / 3 : ℝ) * Real.cos x ^ 3) + (2 / 3 : ℝ) * B₂ * Real.sin x ^ 3
  have hd : ∀ x : ℝ, HasDerivAt F (twoModeTrig A₁ B₁ A₂ B₂ x * Real.sin x) x := fun x ↦ by
    have h1 := ((hasDerivAt_id' x).const_mul (B₁ / 2)).fun_sub
      (((Real.hasDerivAt_sin x).fun_mul (Real.hasDerivAt_cos x)).const_mul (B₁ / 2))
    have h2 := ((Real.hasDerivAt_sin x).pow 2).const_mul (A₁ / 2)
    have h3 := ((Real.hasDerivAt_cos x).fun_sub
      (((Real.hasDerivAt_cos x).pow 3).const_mul (2 / 3 : ℝ))).const_mul A₂
    refine (((h1.fun_add h2).fun_add h3).fun_add
      (((Real.hasDerivAt_sin x).pow 3).const_mul ((2 / 3 : ℝ) * B₂))).congr_deriv ?_
    dsimp only [twoModeTrig]; rw [Real.cos_two_mul, Real.sin_two_mul]; norm_num
    linear_combination -(B₁ / 2) * Real.sin_sq_add_cos_sq x
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := F) (fun x _ ↦ hd x)
    (((continuous_twoModeTrig _ _ _ _).mul Real.continuous_sin).intervalIntegrable _ _)]
  dsimp only [F]; rw [Real.sin_two_pi, Real.cos_two_pi, Real.sin_zero, Real.cos_zero]; ring

private lemma continuous_nonneg_eq_zero_of_intervalIntegral_eq_zero {f : ℝ → ℝ}
    (hf_cont : Continuous f) (hf_nonneg : ∀ x ∈ Set.Icc (0 : ℝ) (2 * Real.pi), 0 ≤ f x)
    (hf_int : ∫ x in (0 : ℝ)..(2 * Real.pi), f x = 0)
    {x₀ : ℝ} (hx₀ : x₀ ∈ Set.Icc (0 : ℝ) (2 * Real.pi)) : f x₀ = 0 := by
  by_contra hne
  have hpos : 0 < f x₀ := lt_of_le_of_ne (hf_nonneg x₀ hx₀) (Ne.symm hne)
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    Metric.continuousAt_iff.mp hf_cont.continuousAt (f x₀ / 2) (half_pos hpos)
  set d : ℝ := min (δ / 2) Real.pi
  have hd_pos : 0 < d := lt_min (half_pos hδ_pos) Real.pi_pos
  have hsub : ∃ a b : ℝ, 0 ≤ a ∧ a < b ∧ b ≤ 2 * Real.pi ∧
      ∀ x ∈ Set.Icc a b, f x₀ / 2 ≤ f x := by
    by_cases hle : x₀ ≤ Real.pi
    · refine ⟨x₀, x₀ + d, hx₀.1, by linarith, by linarith [min_le_right (δ / 2) Real.pi],
        fun x hx ↦ ?_⟩
      have hd : dist x x₀ < δ := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hx.1)]
        exact (by linarith [hx.2, min_le_left (δ / 2) Real.pi] : x - x₀ ≤ δ / 2).trans_lt
          (half_lt_self hδ_pos)
      linarith [(abs_lt.mp (by simpa [Real.dist_eq] using hδ hd)).1]
    · push Not at hle
      refine ⟨x₀ - d, x₀, by linarith [min_le_right (δ / 2) Real.pi], by linarith, hx₀.2,
        fun x hx ↦ ?_⟩
      have hd : dist x x₀ < δ := by
        rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hx.2), neg_sub]
        exact (by linarith [hx.1, min_le_left (δ / 2) Real.pi] : x₀ - x ≤ δ / 2).trans_lt
          (half_lt_self hδ_pos)
      linarith [(abs_lt.mp (by simpa [Real.dist_eq] using hδ hd)).1]
  rcases hsub with ⟨a, b, ha0, hab, hb2π, hlow⟩
  have h1 : 0 ≤ ∫ x in (0 : ℝ)..a, f x := intervalIntegral.integral_nonneg ha0 fun x hx ↦
    hf_nonneg x ⟨hx.1, hx.2.trans (hab.le.trans hb2π)⟩
  have h2 : (b - a) * (f x₀ / 2) ≤ ∫ x in a..b, f x := by
    rw [show (b - a) * (f x₀ / 2) = ∫ _ in a..b, f x₀ / 2 by
      simp [intervalIntegral.integral_const, smul_eq_mul, mul_div_assoc]]
    exact intervalIntegral.integral_mono_on hab.le (continuous_const.intervalIntegrable a b)
      (hf_cont.intervalIntegrable a b) hlow
  have h3 : 0 ≤ ∫ x in b..(2 * Real.pi), f x := intervalIntegral.integral_nonneg hb2π fun x hx ↦
    hf_nonneg x ⟨(ha0.trans hab.le).trans hx.1, hx.2⟩
  have hsplit : (∫ x in (0 : ℝ)..a, f x) + (∫ x in a..b, f x) +
      (∫ x in b..(2 * Real.pi), f x) = ∫ x in (0 : ℝ)..(2 * Real.pi), f x := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hf_cont.intervalIntegrable 0 a)
        (hf_cont.intervalIntegrable a b),
      intervalIntegral.integral_add_adjacent_intervals ((hf_cont.intervalIntegrable 0 a).trans
        (hf_cont.intervalIntegrable a b)) (hf_cont.intervalIntegrable b (2 * Real.pi))]
  have hpos_int : 0 < (b - a) * (f x₀ / 2) := mul_pos (sub_pos.mpr hab) (half_pos hpos)
  linarith

private lemma sInf_lt_zero_lt_sSup_twoModeTrig {A₁ B₁ A₂ B₂ : ℝ} (hpos : 0 < A₁ ^ 2 + B₁ ^ 2) :
    sInf (twoModeTrig A₁ B₁ A₂ B₂ '' Set.Icc 0 (2 * Real.pi)) < 0 ∧
      0 < sSup (twoModeTrig A₁ B₁ A₂ B₂ '' Set.Icc 0 (2 * Real.pi)) := by
  let f := twoModeTrig A₁ B₁ A₂ B₂
  have hf_cont : Continuous f := continuous_twoModeTrig A₁ B₁ A₂ B₂
  have hf_int : ∫ x in (0 : ℝ)..(2 * Real.pi), f x = 0 :=
    intervalIntegral_twoModeTrig_eq_zero A₁ B₁ A₂ B₂
  have hex : ∃ x₀ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), f x₀ ≠ 0 := by
    by_contra! hzero
    have hcos : ∫ x in (0 : ℝ)..(2 * Real.pi), f x * Real.cos x = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun x hx ↦ by
        rw [Set.uIcc_of_le Real.two_pi_pos.le] at hx; rw [hzero x hx, zero_mul]]; simp
    have hsin : ∫ x in (0 : ℝ)..(2 * Real.pi), f x * Real.sin x = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun x hx ↦ by
        rw [Set.uIcc_of_le Real.two_pi_pos.le] at hx; rw [hzero x hx, zero_mul]]; simp
    rw [intervalIntegral_twoModeTrig_mul_cos] at hcos
    rw [intervalIntegral_twoModeTrig_mul_sin] at hsin
    have hA : A₁ = 0 := (mul_eq_zero.mp hcos).resolve_left Real.pi_pos.ne'
    have hB : B₁ = 0 := (mul_eq_zero.mp hsin).resolve_left Real.pi_pos.ne'
    rw [hA, hB] at hpos; norm_num at hpos
  obtain ⟨x₀, hx₀, hfx₀⟩ := hex
  have hK : IsCompact (f '' Set.Icc 0 (2 * Real.pi)) :=
    isCompact_Icc.image_of_continuousOn hf_cont.continuousOn
  refine ⟨?_, ?_⟩
  · by_contra! hle
    exact hfx₀ (continuous_nonneg_eq_zero_of_intervalIntegral_eq_zero hf_cont
      (fun x hx ↦ hle.trans (csInf_le hK.bddBelow ⟨x, hx, rfl⟩)) hf_int hx₀)
  · by_contra! hle
    have hf_neg : Continuous (fun x ↦ -f x) := continuous_neg.comp hf_cont
    exact hfx₀ (neg_eq_zero.mp (continuous_nonneg_eq_zero_of_intervalIntegral_eq_zero hf_neg
      (fun x hx ↦ neg_nonneg.mpr ((le_csSup hK.bddAbove ⟨x, hx, rfl⟩).trans hle))
      (by rw [intervalIntegral.integral_neg, hf_int, neg_zero]) hx₀))

private lemma setIntegral_Ioi_pos_of_continuousOn_nonneg {f : ℝ → ℝ}
    (hf_int : IntegrableOn f (Set.Ioi 0)) (hf_cont : ContinuousOn f (Set.Ioi 0))
    (hf_nonneg : ∀ z > 0, 0 ≤ f z) {z₀ : ℝ} (hz₀ : 0 < z₀) (hf_pos : 0 < f z₀) :
    0 < ∫ z in Set.Ioi (0 : ℝ), f z := by
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.continuousAt_iff.mp
    (hf_cont.continuousAt (isOpen_Ioi.mem_nhds hz₀)) (f z₀ / 2) (half_pos hf_pos)
  set δ' : ℝ := min (δ / 2) (z₀ / 2)
  have hδ'_pos : 0 < δ' := lt_min (half_pos hδ_pos) (half_pos hz₀)
  have hsub : Set.Ioc z₀ (z₀ + δ') ⊆ Set.Ioi (0 : ℝ) := fun _ hz ↦ hz₀.trans hz.1
  have hlow : ∀ z ∈ Set.Ioc z₀ (z₀ + δ'), f z₀ / 2 ≤ f z := fun z hz ↦ by
    have hd : dist z z₀ < δ := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hz.1)]
      exact (le_trans (by linarith [hz.2] : z - z₀ ≤ δ') (min_le_left _ _)).trans_lt
        (half_lt_self hδ_pos)
    linarith [(abs_lt.mp (by simpa [Real.dist_eq] using hδ_ball hd)).1]
  have hpos_const : 0 < ∫ _ in Set.Ioc z₀ (z₀ + δ'), f z₀ / 2 := by
    rw [MeasureTheory.setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ioc,
      add_sub_cancel_left, ENNReal.toReal_ofReal hδ'_pos.le]
    exact mul_pos hδ'_pos (half_pos hf_pos)
  exact hpos_const.trans_le ((setIntegral_mono_on (integrableOn_const (hs := by simp))
    (hf_int.mono_set hsub) measurableSet_Ioc hlow).trans (setIntegral_mono_set hf_int
    (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz using hf_nonneg z hz)
    hsub.eventuallySubset))

private lemma phase_mul_log_add_one_aux {m : ℝ} (hm : 0 < m) :
    (∃ t₀, ContinuousOn (fun t : ℝ ↦ m * Real.log (t + 1)) (Set.Ici t₀)) ∧
      Tendsto (fun t : ℝ ↦ m * Real.log (t + 1)) atTop atTop :=
  ⟨⟨0, continuousOn_const.mul ((Real.continuousOn_log.comp
      (continuous_id.add continuous_const).continuousOn)
      fun t ht ↦ (by linarith [Set.mem_Ici.mp ht] : (0 : ℝ) < t + 1).ne')⟩,
    Tendsto.const_mul_atTop hm
      (Real.tendsto_log_atTop.comp (tendsto_id.atTop_add tendsto_const_nhds))⟩

private lemma phase_log_add_one_aux :
    (∃ t₀, ContinuousOn (fun t : ℝ ↦ Real.log (t + 1)) (Set.Ici t₀)) ∧
      Tendsto (fun t : ℝ ↦ Real.log (t + 1)) atTop atTop := by
  simpa only [one_mul] using phase_mul_log_add_one_aux one_pos

private lemma phase_mul_log_sqrt_four_mul_aux {m : ℝ} (hm : 0 < m) :
    (∃ t₀, ContinuousOn (fun t : ℝ ↦ m * Real.log √(4 * t)) (Set.Ici t₀)) ∧
      Tendsto (fun t : ℝ ↦ m * Real.log √(4 * t)) atTop atTop :=
  ⟨⟨1, continuousOn_const.mul (Real.continuousOn_log.comp
      (Real.continuous_sqrt.comp (continuous_const.mul continuous_id)).continuousOn
      fun t ht ↦ (Real.sqrt_pos.mpr (by linarith [Set.mem_Ici.mp ht])).ne')⟩,
    Tendsto.const_mul_atTop hm (Real.tendsto_log_atTop.comp
      (Real.tendsto_sqrt_atTop.comp (Tendsto.const_mul_atTop (by positivity) tendsto_id)))⟩

private lemma integrableOn_exp_neg_sq_mul_pow_finrank (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] :
    IntegrableOn
      (fun z : ℝ ↦ Real.exp (-z ^ 2) * z ^ (Module.finrank ℝ E + 1)) (Set.Ioi 0) := by
  have h0 : (0 : ℝ) ≤ (Module.finrank ℝ E + 1 : ℕ) := Nat.cast_nonneg _
  exact (integrableOn_exp_neg_sq_mul_rpow (by linarith)).congr_fun
    (fun z _ ↦ by dsimp only; rw [Real.rpow_natCast]) measurableSet_Ioi

private lemma integrableOn_exp_neg_sq_mul_pow_bounded {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {f : ℝ → ℝ} {B : ℝ}
    (hf_cont : ContinuousOn f (Set.Ioi 0)) (hf_le : ∀ z > 0, |f z| ≤ B) :
    IntegrableOn
      (fun z : ℝ ↦ Real.exp (-z ^ 2) * z ^ (Module.finrank ℝ E + 1) * f z) (Set.Ioi 0) := by
  refine ((integrableOn_exp_neg_sq_mul_pow_finrank E).mul_const B).mono'
    (((((Real.continuous_exp.comp (continuous_pow 2).neg).mul
      (continuous_pow (Module.finrank ℝ E + 1))).continuousOn).mul hf_cont).aestronglyMeasurable
      measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with z (hz : 0 < z)
  have hw0 : 0 ≤ Real.exp (-z ^ 2) * z ^ (Module.finrank ℝ E + 1) :=
    mul_nonneg (Real.exp_pos _).le (pow_nonneg hz.le _)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hw0]
  exact mul_le_mul_of_nonneg_left (hf_le z hz) hw0

private lemma exp_weighted_sub_pos {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {g : ℝ → ℝ} (hg_cont : Continuous g) {B : ℝ} (hg_le : ∀ y, |g y| ≤ B)
    {c : ℝ} (hc_le : ∀ y, c ≤ g y) (x₀ : ℝ) {z₀ : ℝ} (hz₀ : 0 < z₀)
    (hstrict : c < g (x₀ + Real.log z₀)) :
    0 < (2 * volume.real (Metric.ball (0 : E) 1) /
        Real.pi ^ ((Module.finrank ℝ E : ℝ) / 2)) *
      (∫ z in Set.Ioi (0 : ℝ),
        Real.exp (-z ^ 2) * z ^ (Module.finrank ℝ E + 1) * g (x₀ + Real.log z)) - c := by
  let cₙ : ℝ := 2 * volume.real (Metric.ball (0 : E) 1) /
    Real.pi ^ ((Module.finrank ℝ E : ℝ) / 2)
  have hcₙ_pos : 0 < cₙ := div_pos (mul_pos two_pos PDE.volume_real_unitBall_pos) (by positivity)
  have hlogc : ContinuousOn (fun z : ℝ ↦ g (x₀ + Real.log z)) (Set.Ioi 0) :=
    hg_cont.comp_continuousOn ((continuousOn_const (c := x₀)).add
      (Real.continuousOn_log.mono fun _ hz ↦ (Set.mem_Ioi.mp hz).ne'))
  let diff : ℝ → ℝ := fun z ↦
    Real.exp (-z ^ 2) * z ^ (Module.finrank ℝ E + 1) * (g (x₀ + Real.log z) - c)
  have hdiff_cont : ContinuousOn diff (Set.Ioi 0) :=
    (((Real.continuous_exp.comp (continuous_pow 2).neg).mul
      (continuous_pow (Module.finrank ℝ E + 1))).continuousOn).mul (hlogc.sub continuousOn_const)
  have hdiff_int : IntegrableOn diff (Set.Ioi 0) :=
    integrableOn_exp_neg_sq_mul_pow_bounded (E := E) (B := B + |c|) (hlogc.sub continuousOn_const)
      fun z _ ↦ (abs_sub _ _).trans (add_le_add (hg_le _) le_rfl)
  have hint_pos := setIntegral_Ioi_pos_of_continuousOn_nonneg hdiff_int hdiff_cont
    (fun z hz ↦ mul_nonneg (mul_nonneg (Real.exp_pos _).le (pow_nonneg hz.le _))
      (sub_nonneg.mpr (hc_le _)))
    hz₀ (mul_pos (mul_pos (Real.exp_pos _) (pow_pos hz₀ _)) (sub_pos.mpr hstrict))
  have hint1 : IntegrableOn (fun z : ℝ ↦
      Real.exp (-z ^ 2) * z ^ (Module.finrank ℝ E + 1) * g (x₀ + Real.log z)) (Set.Ioi 0) :=
    integrableOn_exp_neg_sq_mul_pow_bounded (E := E) (B := B) hlogc fun _ _ ↦ hg_le _
  have hcongr : (∫ z in Set.Ioi (0 : ℝ), diff z) =
      (∫ z in Set.Ioi (0 : ℝ),
        Real.exp (-z ^ 2) * z ^ (Module.finrank ℝ E + 1) * g (x₀ + Real.log z)) -
      ∫ z in Set.Ioi (0 : ℝ), Real.exp (-z ^ 2) * z ^ (Module.finrank ℝ E + 1) * c := by
    rw [← integral_sub hint1 ((integrableOn_exp_neg_sq_mul_pow_finrank E).mul_const c)]
    exact setIntegral_congr_fun measurableSet_Ioi fun z _ ↦ by dsimp only [diff]; ring
  have heq : cₙ * ∫ z in Set.Ioi (0 : ℝ), diff z =
      cₙ * (∫ z in Set.Ioi (0 : ℝ),
        Real.exp (-z ^ 2) * z ^ (Module.finrank ℝ E + 1) * g (x₀ + Real.log z)) - c := by
    rw [hcongr, mul_sub, integral_mul_const,
      show cₙ * ((∫ z in Set.Ioi (0 : ℝ), Real.exp (-z ^ 2) * z ^ (Module.finrank ℝ E + 1)) * c) =
        (cₙ * ∫ z in Set.Ioi (0 : ℝ), Real.exp (-z ^ 2) * z ^ (Module.finrank ℝ E + 1)) * c by
          ring,
      PDE.integral_exp_neg_sq_mul_pow_finrank_add_one, one_mul]
  rw [← heq]; exact mul_pos hcₙ_pos hint_pos

private lemma oscAlpha_oscBeta_of_tendsto_twoModeTrig {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {φ : E → ℝ} {m A₁ B₁ A₂ B₂ : ℝ} (hm : 0 < m)
    (hlim : Tendsto (fun t : ℝ ↦
      |TauCeti.heatCauchyPotential φ t 0 -
        twoModeTrig A₁ B₁ A₂ B₂ (m * Real.log √(4 * t))|) atTop (𝓝 0)) :
    oscAlpha φ = sInf (twoModeTrig A₁ B₁ A₂ B₂ '' Set.Icc 0 (2 * Real.pi)) ∧
      oscBeta φ = sSup (twoModeTrig A₁ B₁ A₂ B₂ '' Set.Icc 0 (2 * Real.pi)) := by
  have hbdd : ∃ K : ℝ, ∀ᶠ t in atTop, |twoModeTrig A₁ B₁ A₂ B₂ (m * Real.log √(4 * t))| ≤ K :=
    ⟨|A₁| + |B₁| + |A₂| + |B₂|, Eventually.of_forall fun _ ↦ abs_twoModeTrig_le _ _ _ _ _⟩
  refine ⟨?_, ?_⟩
  · rw [oscAlpha_apply, liminf_eq_of_tendsto_abs_sub_zero hlim hbdd]
    exact liminf_comp_unbounded_periodic Real.two_pi_pos
      (continuous_twoModeTrig _ _ _ _).continuousOn (fun x _ ↦ periodic_twoModeTrig _ _ _ _ x)
      (phase_mul_log_sqrt_four_mul_aux hm).1 (phase_mul_log_sqrt_four_mul_aux hm).2
  · rw [oscBeta_apply, limsup_eq_of_tendsto_abs_sub_zero hlim hbdd]
    exact limsup_comp_unbounded_periodic Real.two_pi_pos
      (continuous_twoModeTrig _ _ _ _).continuousOn (fun x _ ↦ periodic_twoModeTrig _ _ _ _ x)
      (phase_mul_log_sqrt_four_mul_aux hm).1 (phase_mul_log_sqrt_four_mul_aux hm).2

private lemma continuousOn_log_add_one_Ici :
    ContinuousOn (fun τ : ℝ ↦ Real.log (τ + 1)) (Set.Ici 0) :=
  Real.continuousOn_log.comp (continuous_id.add continuous_const).continuousOn
    fun τ hτ ↦ (by linarith [Set.mem_Ici.mp hτ] : (0 : ℝ) < τ + 1).ne'

private lemma continuousOn_div_finrank_add_one {E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] :
    ContinuousOn (fun τ : ℝ ↦ τ / ((Module.finrank ℝ E : ℝ) * (τ + 1))) (Set.Ici 0) :=
  continuousOn_id.div (continuous_const.mul (continuous_id.add continuous_const)).continuousOn
    fun τ hτ ↦ mul_ne_zero (Nat.cast_ne_zero.mpr Module.finrank_pos.ne')
      (by linarith [Set.mem_Ici.mp hτ])

private lemma exists_tendsto_comap_norm_sin_cos_eq {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {n c : ℝ} (e : E) (he : ‖e‖ = 1)
    (hc : ∃ θ₀ : ℝ, Real.sin θ₀ + (1 / n) * Real.cos θ₀ = c) :
    ∃ x_seq : ℕ → E, Tendsto x_seq atTop (Filter.comap norm Filter.atTop) ∧
      ∀ k : ℕ, Real.sin (Real.log ‖x_seq k‖) + (1 / n) * Real.cos (Real.log ‖x_seq k‖) = c := by
  obtain ⟨θ₀, hθ₀⟩ := hc
  refine ⟨fun k ↦ Real.exp (θ₀ + (k : ℝ) * (2 * Real.pi)) • e, ?_, fun k ↦ ?_⟩
  · rw [tendsto_comap_iff]
    have hnorm : (norm ∘ fun k : ℕ ↦ Real.exp (θ₀ + (k : ℝ) * (2 * Real.pi)) • e) =
        fun k : ℕ ↦ Real.exp (θ₀ + (k : ℝ) * (2 * Real.pi)) := by
      ext k; dsimp only [Function.comp_def]
      rw [norm_smul, he, mul_one, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    rw [hnorm]
    exact Real.tendsto_exp_atTop.comp
      (tendsto_const_nhds.add_atTop (tendsto_natCast_atTop_atTop.atTop_mul_const Real.two_pi_pos))
  · have hnorm : ‖Real.exp (θ₀ + (k : ℝ) * (2 * Real.pi)) • e‖ =
        Real.exp (θ₀ + (k : ℝ) * (2 * Real.pi)) := by
      rw [norm_smul, he, mul_one, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    rw [hnorm, Real.log_exp, Real.sin_add_nat_mul_two_pi, Real.cos_add_nat_mul_two_pi, hθ₀]

end Helpers

/-! ### Section 3.1: Radial profiles and breaking the symmetry condition (`lem_not`) -/

section ProfileDefs

variable (E : Type*) [AddCommMonoid E] [Module ℝ E]

/-- Two-mode cosine slow-oscillation radial profile with frequency parameter `m : ℝ` whose
origin ball average on `E` equals `cos(m log(τ + 1)) + cos(2 m log(τ + 1))` for all `τ ≥ 0`. -/
def asymmetricCosProfile (m τ : ℝ) : ℝ :=
  -(m * τ / ((Module.finrank ℝ E : ℝ) * (τ + 1))) *
      (Real.sin (m * Real.log (τ + 1)) + 2 * Real.sin (2 * m * Real.log (τ + 1))) +
    (Real.cos (m * Real.log (τ + 1)) + Real.cos (2 * m * Real.log (τ + 1)))

theorem asymmetricCosProfile_def (m : ℝ) :
    asymmetricCosProfile E m = fun τ ↦
      -(m * τ / ((Module.finrank ℝ E : ℝ) * (τ + 1))) *
          (Real.sin (m * Real.log (τ + 1)) + 2 * Real.sin (2 * m * Real.log (τ + 1))) +
        (Real.cos (m * Real.log (τ + 1)) + Real.cos (2 * m * Real.log (τ + 1))) := by rfl

@[simp, grind =]
theorem asymmetricCosProfile_apply (m τ : ℝ) :
    asymmetricCosProfile E m τ =
      -(m * τ / ((Module.finrank ℝ E : ℝ) * (τ + 1))) *
          (Real.sin (m * Real.log (τ + 1)) + 2 * Real.sin (2 * m * Real.log (τ + 1))) +
        (Real.cos (m * Real.log (τ + 1)) + Real.cos (2 * m * Real.log (τ + 1))) := by rfl

/-- Tsai's two-sine slow-oscillation radial profile whose origin ball average on `E` equals
`sin(log(τ + 1)) + sin(2 log(τ + 1))` for all `τ ≥ 0`. -/
def twoSineSlowProfile (τ : ℝ) : ℝ :=
  Real.sin (Real.log (τ + 1)) + Real.sin (2 * Real.log (τ + 1)) +
    (τ / ((Module.finrank ℝ E : ℝ) * (τ + 1))) *
      (Real.cos (Real.log (τ + 1)) + 2 * Real.cos (2 * Real.log (τ + 1)))

theorem twoSineSlowProfile_def :
    twoSineSlowProfile E = fun τ ↦
      Real.sin (Real.log (τ + 1)) + Real.sin (2 * Real.log (τ + 1)) +
        (τ / ((Module.finrank ℝ E : ℝ) * (τ + 1))) *
          (Real.cos (Real.log (τ + 1)) + 2 * Real.cos (2 * Real.log (τ + 1))) := by rfl

@[simp, grind =]
theorem twoSineSlowProfile_apply (τ : ℝ) :
    twoSineSlowProfile E τ =
      Real.sin (Real.log (τ + 1)) + Real.sin (2 * Real.log (τ + 1)) +
        (τ / ((Module.finrank ℝ E : ℝ) * (τ + 1))) *
          (Real.cos (Real.log (τ + 1)) + 2 * Real.cos (2 * Real.log (τ + 1))) := by rfl

/-- Slow-oscillation radial profile `sin(log(τ + 1)) + (τ / (n(τ + 1))) cos(log(τ + 1))`
for spatial asymptotics as `‖x‖ → ∞` (with `n = Module.finrank ℝ E`). -/
def spatialOscProfile (τ : ℝ) : ℝ :=
  Real.sin (Real.log (τ + 1)) +
    (τ / ((Module.finrank ℝ E : ℝ) * (τ + 1))) * Real.cos (Real.log (τ + 1))

theorem spatialOscProfile_def :
    spatialOscProfile E = fun τ ↦
      Real.sin (Real.log (τ + 1)) +
        (τ / ((Module.finrank ℝ E : ℝ) * (τ + 1))) * Real.cos (Real.log (τ + 1)) := by rfl

@[simp, grind =]
theorem spatialOscProfile_apply (τ : ℝ) :
    spatialOscProfile E τ =
      Real.sin (Real.log (τ + 1)) +
        (τ / ((Module.finrank ℝ E : ℝ) * (τ + 1))) * Real.cos (Real.log (τ + 1)) := by rfl

end ProfileDefs

section ProfileRegularity

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]

private lemma abs_div_finrank_mul_add_one_le {τ : ℝ} (hτ : 0 ≤ τ) :
    |τ / ((Module.finrank ℝ E : ℝ) * (τ + 1))| ≤ 1 := by
  have hn1 : (1 : ℝ) ≤ (Module.finrank ℝ E : ℝ) := Nat.one_le_cast.mpr Module.finrank_pos
  have hτ1 : 0 < τ + 1 := by linarith
  rw [abs_of_nonneg (div_nonneg hτ (mul_nonneg (by positivity) hτ1.le))]
  exact (div_le_one (mul_pos (by positivity) hτ1)).mpr (by nlinarith)

/-- Continuity of `asymmetricCosProfile E m` on `[0, ∞)`. -/
theorem continuousOn_asymmetricCosProfile (m : ℝ) :
    ContinuousOn (asymmetricCosProfile E m) (Set.Ici 0) := by
  rw [asymmetricCosProfile_def]
  have hlog := continuousOn_log_add_one_Ici
  have hfrac : ContinuousOn (fun τ : ℝ ↦ m * τ / ((Module.finrank ℝ E : ℝ) * (τ + 1)))
      (Set.Ici 0) :=
    ((continuousOn_const (c := m)).mul continuousOn_id).div
      ((continuousOn_const (c := (Module.finrank ℝ E : ℝ))).mul
        (continuousOn_id.add continuousOn_const))
      fun τ hτ ↦ mul_ne_zero (Nat.cast_ne_zero.mpr Module.finrank_pos.ne')
        (by linarith [Set.mem_Ici.mp hτ])
  exact ((hfrac.neg).mul ((Real.continuous_sin.comp_continuousOn ((continuousOn_const (c := m)).mul
      hlog)).add ((continuousOn_const (c := (2 : ℝ))).mul (Real.continuous_sin.comp_continuousOn
      ((continuousOn_const (c := 2 * m)).mul hlog))))).add
    ((Real.continuous_cos.comp_continuousOn ((continuousOn_const (c := m)).mul hlog)).add
      (Real.continuous_cos.comp_continuousOn ((continuousOn_const (c := 2 * m)).mul hlog)))

/-- `L^∞([0, ∞))` membership of `asymmetricCosProfile E m`. -/
theorem memLp_asymmetricCosProfile_top (m : ℝ) :
    MemLp (asymmetricCosProfile E m) ⊤ (volume.restrict (Set.Ici 0)) := by
  refine (PDE.memLp_top_Ici_iff_exists_abs_le (continuousOn_asymmetricCosProfile m)).mpr
    ⟨3 * |m| / (Module.finrank ℝ E : ℝ) + 2, by positivity, fun τ hτ ↦ ?_⟩
  rw [asymmetricCosProfile_apply]
  have hn_pos : (0 : ℝ) < (Module.finrank ℝ E : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  have hτ1 : 0 < τ + 1 := by linarith
  have hfrac : |m * τ / ((Module.finrank ℝ E : ℝ) * (τ + 1))| ≤ |m| / (Module.finrank ℝ E : ℝ) := by
    rw [abs_div, abs_mul, abs_mul, abs_of_nonneg hτ, abs_of_pos hn_pos, abs_of_pos hτ1,
      div_eq_mul_inv, mul_inv, mul_comm (Module.finrank ℝ E : ℝ)⁻¹ (τ + 1)⁻¹, ← mul_assoc,
      mul_assoc |m|, ← div_eq_mul_inv]
    calc |m| * (τ / (τ + 1)) * (Module.finrank ℝ E : ℝ)⁻¹
        ≤ |m| * 1 * (Module.finrank ℝ E : ℝ)⁻¹ := by
          gcongr; exact (div_le_one hτ1).mpr (by linarith)
      _ = |m| / (Module.finrank ℝ E : ℝ) := by rw [mul_one, div_eq_mul_inv]
  have hs : |Real.sin (m * Real.log (τ + 1)) + 2 * Real.sin (2 * m * Real.log (τ + 1))| ≤ 3 :=
    (abs_add_le _ _).trans (by
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      linarith [Real.abs_sin_le_one (m * Real.log (τ + 1)),
        Real.abs_sin_le_one (2 * m * Real.log (τ + 1))])
  have hc : |Real.cos (m * Real.log (τ + 1)) + Real.cos (2 * m * Real.log (τ + 1))| ≤ 2 :=
    (abs_add_le _ _).trans (by
      linarith [Real.abs_cos_le_one (m * Real.log (τ + 1)),
        Real.abs_cos_le_one (2 * m * Real.log (τ + 1))])
  have hsum := abs_add_le
    (-(m * τ / ((Module.finrank ℝ E : ℝ) * (τ + 1))) *
      (Real.sin (m * Real.log (τ + 1)) + 2 * Real.sin (2 * m * Real.log (τ + 1))))
    (Real.cos (m * Real.log (τ + 1)) + Real.cos (2 * m * Real.log (τ + 1)))
  rw [abs_mul, abs_neg] at hsum
  calc _ ≤ (|m| / (Module.finrank ℝ E : ℝ)) * 3 + 2 :=
        hsum.trans (add_le_add (mul_le_mul hfrac hs (abs_nonneg _) (by positivity)) hc)
    _ = 3 * |m| / (Module.finrank ℝ E : ℝ) + 2 := by ring

/-- Continuity of `twoSineSlowProfile E` on `[0, ∞)`. -/
theorem continuousOn_twoSineSlowProfile :
    ContinuousOn (twoSineSlowProfile E) (Set.Ici 0) := by
  rw [twoSineSlowProfile_def]
  have hlog := continuousOn_log_add_one_Ici
  exact ((Real.continuous_sin.comp_continuousOn hlog).add
      (Real.continuous_sin.comp_continuousOn ((continuousOn_const (c := (2 : ℝ))).mul hlog))).add
    ((continuousOn_div_finrank_add_one (E := E)).mul
      ((Real.continuous_cos.comp_continuousOn hlog).add
        ((continuousOn_const (c := (2 : ℝ))).mul
          (Real.continuous_cos.comp_continuousOn ((continuousOn_const (c := (2 : ℝ))).mul hlog)))))

/-- `L^∞([0, ∞))` membership of `twoSineSlowProfile E`. -/
theorem memLp_twoSineSlowProfile_top :
    MemLp (twoSineSlowProfile E) ⊤ (volume.restrict (Set.Ici 0)) := by
  refine (PDE.memLp_top_Ici_iff_exists_abs_le continuousOn_twoSineSlowProfile).mpr
    ⟨5, by norm_num, fun τ hτ ↦ ?_⟩
  rw [twoSineSlowProfile_apply]
  have hsin : |Real.sin (Real.log (τ + 1)) + Real.sin (2 * Real.log (τ + 1))| ≤ 2 :=
    (abs_add_le _ _).trans (by
      linarith [Real.abs_sin_le_one (Real.log (τ + 1)),
        Real.abs_sin_le_one (2 * Real.log (τ + 1))])
  have hcos : |Real.cos (Real.log (τ + 1)) + 2 * Real.cos (2 * Real.log (τ + 1))| ≤ 3 :=
    (abs_add_le _ _).trans (by
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      linarith [Real.abs_cos_le_one (Real.log (τ + 1)),
        Real.abs_cos_le_one (2 * Real.log (τ + 1))])
  have hsum := abs_add_le
    (Real.sin (Real.log (τ + 1)) + Real.sin (2 * Real.log (τ + 1)))
    ((τ / ((Module.finrank ℝ E : ℝ) * (τ + 1))) *
      (Real.cos (Real.log (τ + 1)) + 2 * Real.cos (2 * Real.log (τ + 1))))
  rw [abs_mul] at hsum
  calc _ ≤ 2 + 1 * 3 := hsum.trans (add_le_add hsin
        (mul_le_mul (abs_div_finrank_mul_add_one_le (E := E) hτ) hcos (abs_nonneg _) zero_le_one))
    _ = 5 := by norm_num

/-- Continuity of `spatialOscProfile E` on `[0, ∞)`. -/
theorem continuousOn_spatialOscProfile :
    ContinuousOn (spatialOscProfile E) (Set.Ici 0) := by
  rw [spatialOscProfile_def]
  have hlog := continuousOn_log_add_one_Ici
  exact (Real.continuous_sin.comp_continuousOn hlog).add
    ((continuousOn_div_finrank_add_one (E := E)).mul
      (Real.continuous_cos.comp_continuousOn hlog))

/-- Pointwise bound `|spatialOscProfile E τ| ≤ 2` on `[0, ∞)`. -/
theorem abs_spatialOscProfile_le {τ : ℝ} (hτ : 0 ≤ τ) :
    |spatialOscProfile E τ| ≤ 2 := by
  rw [spatialOscProfile_apply]
  have hsum := abs_add_le (Real.sin (Real.log (τ + 1)))
    ((τ / ((Module.finrank ℝ E : ℝ) * (τ + 1))) * Real.cos (Real.log (τ + 1)))
  rw [abs_mul] at hsum
  calc _ ≤ 1 + 1 * 1 := hsum.trans (add_le_add (Real.abs_sin_le_one _) (mul_le_mul
        (abs_div_finrank_mul_add_one_le (E := E) hτ) (Real.abs_cos_le_one _)
        (abs_nonneg _) zero_le_one))
    _ = 2 := by norm_num

/-- `L^∞([0, ∞))` membership of `spatialOscProfile E`. -/
theorem memLp_spatialOscProfile_top :
    MemLp (spatialOscProfile E) ⊤ (volume.restrict (Set.Ici 0)) :=
  (PDE.memLp_top_Ici_iff_exists_abs_le continuousOn_spatialOscProfile).mpr
    ⟨2, by norm_num, fun _ hτ ↦ abs_spatialOscProfile_le hτ⟩

private lemma abs_sin_cos_spatial_le {n : ℝ} (θ : ℝ) :
    |Real.sin θ + (1 / n) * Real.cos θ| ≤ √(1 + 1 / n ^ 2) := by
  refine abs_le.mpr (abs_le_of_sq_le_sq' ?_ (Real.sqrt_nonneg _))
  rw [Real.sq_sqrt (by positivity)]
  calc (Real.sin θ + (1 / n) * Real.cos θ) ^ 2
      ≤ (Real.sin θ + (1 / n) * Real.cos θ) ^ 2 + (Real.cos θ - (1 / n) * Real.sin θ) ^ 2 :=
        le_add_of_nonneg_right (sq_nonneg _)
    _ = (1 + (1 / n) ^ 2) * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by ring
    _ = 1 + 1 / n ^ 2 := by rw [Real.sin_sq_add_cos_sq, mul_one, one_div, inv_pow, ← one_div]

private lemma tendsto_abs_spatialOscProfile_sub :
    Tendsto
      (fun τ : ℝ ↦
        |spatialOscProfile E τ -
          (Real.sin (Real.log (τ + 1)) +
            (1 / (Module.finrank ℝ E : ℝ)) * Real.cos (Real.log (τ + 1)))|)
      atTop (𝓝 0) := by
  let n : ℝ := (Module.finrank ℝ E : ℝ)
  have hn_pos : 0 < n := Nat.cast_pos.mpr Module.finrank_pos
  have hzero : Tendsto (fun τ : ℝ ↦ 1 / (n * (τ + 1))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (Tendsto.const_mul_atTop hn_pos (tendsto_id.atTop_add tendsto_const_nhds))
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ abs_nonneg _) ?_ hzero
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with τ hτ
  have hden : n * (τ + 1) ≠ 0 := mul_ne_zero hn_pos.ne' (by linarith)
  rw [spatialOscProfile_apply,
    show (Real.sin (Real.log (τ + 1)) +
        τ / (n * (τ + 1)) * Real.cos (Real.log (τ + 1))) -
      (Real.sin (Real.log (τ + 1)) + (1 / n) * Real.cos (Real.log (τ + 1))) =
      -(1 / (n * (τ + 1))) * Real.cos (Real.log (τ + 1)) by
      field_simp [hn_pos.ne', hden]; ring,
    abs_mul, abs_neg, abs_of_pos (by positivity)]
  exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)

/-- Radial lower oscillation `oscR (spatialOscProfile E) = -√(1 + 1 / (finrank ℝ E)^2)`. -/
theorem oscR_spatialOscProfile :
    oscR (spatialOscProfile E) = -√(1 + 1 / (Module.finrank ℝ E : ℝ) ^ 2) := by
  let n : ℝ := (Module.finrank ℝ E : ℝ)
  let g : ℝ → ℝ := fun τ ↦ 1 * Real.sin (1 * Real.log (τ + 1)) +
    (1 / n) * Real.cos (1 * Real.log (τ + 1)) + 0
  have hdiff : Tendsto (fun τ : ℝ ↦ |spatialOscProfile E τ - g τ|) atTop (𝓝 0) := by
    simpa only [g, one_mul, add_zero] using tendsto_abs_spatialOscProfile_sub (E := E)
  have hbdd : ∃ M : ℝ, ∀ᶠ τ in atTop, |g τ| ≤ M :=
    ⟨√(1 + 1 / n ^ 2), Eventually.of_forall fun τ ↦ by
      dsimp only [g]; rw [one_mul, one_mul, add_zero]; exact abs_sin_cos_spatial_le _⟩
  rw [oscR_apply, liminf_eq_of_tendsto_abs_sub_zero hdiff hbdd]
  simpa only [g, zero_sub, one_pow, one_div, inv_pow] using
    liminf_sin_cos_mul_log_add_one (m := 1) one_pos 1 (1 / n) 0

/-- Radial upper oscillation `oscS (spatialOscProfile E) = √(1 + 1 / (finrank ℝ E)^2)`. -/
theorem oscS_spatialOscProfile :
    oscS (spatialOscProfile E) = √(1 + 1 / (Module.finrank ℝ E : ℝ) ^ 2) := by
  let n : ℝ := (Module.finrank ℝ E : ℝ)
  let g : ℝ → ℝ := fun τ ↦ 1 * Real.sin (1 * Real.log (τ + 1)) +
    (1 / n) * Real.cos (1 * Real.log (τ + 1)) + 0
  have hdiff : Tendsto (fun τ : ℝ ↦ |spatialOscProfile E τ - g τ|) atTop (𝓝 0) := by
    simpa only [g, one_mul, add_zero] using tendsto_abs_spatialOscProfile_sub (E := E)
  have hbdd : ∃ M : ℝ, ∀ᶠ τ in atTop, |g τ| ≤ M :=
    ⟨√(1 + 1 / n ^ 2), Eventually.of_forall fun τ ↦ by
      dsimp only [g]; rw [one_mul, one_mul, add_zero]; exact abs_sin_cos_spatial_le _⟩
  rw [oscS_apply, limsup_eq_of_tendsto_abs_sub_zero hdiff hbdd]
  simpa only [g, zero_add, one_pow, one_div, inv_pow] using
    limsup_sin_cos_mul_log_add_one (m := 1) one_pos 1 (1 / n) 0

end ProfileRegularity

section Section31

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

/-- Exact origin ball average of `radialInitialData E (asymmetricCosProfile E m)` on `[0, ∞)`. -/
theorem originBallAverage_asymmetricCosProfile (m : ℝ) {τ : ℝ} (hτ : 0 ≤ τ) :
    originBallAverage (radialInitialData E (asymmetricCosProfile E m)) τ =
      Real.cos (m * Real.log (τ + 1)) + Real.cos (2 * m * Real.log (τ + 1)) := by
  let G : ℝ → ℝ := fun r ↦ Real.cos (m * Real.log (r + 1)) + Real.cos (2 * m * Real.log (r + 1))
  have hlog := continuousOn_log_add_one_Ici
  have hG_cont : ContinuousOn G (Set.Ici 0) :=
    (Real.continuous_cos.comp_continuousOn ((continuousOn_const (c := m)).mul hlog)).add
      (Real.continuous_cos.comp_continuousOn ((continuousOn_const (c := 2 * m)).mul hlog))
  have hG_deriv : ∀ r > (0 : ℝ), HasDerivAt G
      (-(m / (r + 1)) * (Real.sin (m * Real.log (r + 1)) +
        2 * Real.sin (2 * m * Real.log (r + 1)))) r := fun r hr ↦ by
    have hlog_d : HasDerivAt (fun s : ℝ ↦ Real.log (s + 1)) (r + 1)⁻¹ r := by
      have h1 : HasDerivAt (fun s : ℝ ↦ s + 1) 1 r := (hasDerivAt_id' r).add_const 1
      simpa using h1.log (by linarith)
    exact ((hlog_d.const_mul m).cos.fun_add (hlog_d.const_mul (2 * m)).cos).congr_deriv (by ring)
  have h0 : asymmetricCosProfile E m 0 = G 0 := by simp [asymmetricCosProfile_apply, G]
  have hode : ∀ r > (0 : ℝ),
      asymmetricCosProfile E m r = (r / (Module.finrank ℝ E : ℝ)) * deriv G r + G r :=
    fun r hr ↦ by
      have hn_ne : (Module.finrank ℝ E : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
      have hr1_ne : r + 1 ≠ 0 := (by linarith : 0 < r + 1).ne'
      rw [(hG_deriv r hr).deriv, asymmetricCosProfile_apply]
      dsimp only [G]; field_simp [hn_ne, hr1_ne]
  exact originBallAverage_radial_eq_of_ode hG_cont (fun r hr ↦ (hG_deriv r hr).differentiableAt)
    (continuousOn_asymmetricCosProfile m) h0 hode hτ

private lemma sInf_cos_add_cos_two_mul_Icc :
    sInf ((fun x : ℝ ↦ Real.cos x + Real.cos (2 * x)) '' Set.Icc 0 (2 * Real.pi)) = -9 / 8 := by
  let x₀ : ℝ := Real.arccos (-1 / 4)
  have hx₀_Icc : x₀ ∈ Set.Icc (0 : ℝ) (2 * Real.pi) :=
    ⟨Real.arccos_nonneg _, (Real.arccos_le_pi _).trans (by linarith [Real.pi_pos])⟩
  have hcos_x₀ : Real.cos x₀ = -1 / 4 := Real.cos_arccos (by norm_num) (by norm_num)
  have hsq_id : ∀ x : ℝ,
      Real.cos x + Real.cos (2 * x) = 2 * (Real.cos x + 1 / 4) ^ 2 - 9 / 8 := fun x ↦ by
    rw [Real.cos_two_mul]; ring
  refine IsLeast.csInf_eq ⟨⟨x₀, hx₀_Icc, ?_⟩, ?_⟩
  · dsimp only; rw [hsq_id, hcos_x₀]; norm_num
  · rintro _ ⟨x, _, rfl⟩; dsimp only; rw [hsq_id]; linarith [sq_nonneg (Real.cos x + 1 / 4)]

private lemma sSup_cos_add_cos_two_mul_Icc :
    sSup ((fun x : ℝ ↦ Real.cos x + Real.cos (2 * x)) '' Set.Icc 0 (2 * Real.pi)) = 2 := by
  refine IsGreatest.csSup_eq ⟨⟨0, ⟨le_rfl, Real.two_pi_pos.le⟩, by norm_num⟩, ?_⟩
  rintro _ ⟨x, _, rfl⟩; linarith [Real.cos_le_one x, Real.cos_le_one (2 * x)]

private lemma continuous_cos_add_cos_two_mul :
    Continuous (fun x : ℝ ↦ Real.cos x + Real.cos (2 * x)) := by fun_prop

private lemma periodic_cos_add_cos_two_mul : ∀ x ≥ (0 : ℝ),
    Real.cos (x + 2 * Real.pi) + Real.cos (2 * (x + 2 * Real.pi)) =
      Real.cos x + Real.cos (2 * x) := fun x _ ↦ by
  rw [Real.cos_add_two_pi, show 2 * (x + 2 * Real.pi) = 2 * x + (2 : ℕ) * (2 * Real.pi) by ring,
    Real.cos_add_nat_mul_two_pi]

/-- Lower ball-average oscillation of `asymmetricCosProfile E m`: `oscP = -9 / 8` for `m > 0`. -/
theorem oscP_asymmetricCosProfile {m : ℝ} (hm : 0 < m) :
    oscP (radialInitialData E (asymmetricCosProfile E m)) = -9 / 8 := by
  rw [oscP_eq_of_eqOn_Ici fun τ hτ ↦ originBallAverage_asymmetricCosProfile m hτ]
  rw [show (fun τ : ℝ ↦ Real.cos (m * Real.log (τ + 1)) + Real.cos (2 * m * Real.log (τ + 1))) =
      fun τ ↦ Real.cos (m * Real.log (τ + 1)) + Real.cos (2 * (m * Real.log (τ + 1))) from
    funext fun τ ↦ by rw [mul_assoc]]
  exact (liminf_comp_unbounded_periodic Real.two_pi_pos continuous_cos_add_cos_two_mul.continuousOn
    periodic_cos_add_cos_two_mul (phase_mul_log_add_one_aux hm).1
    (phase_mul_log_add_one_aux hm).2).trans sInf_cos_add_cos_two_mul_Icc

/-- Upper ball-average oscillation of `asymmetricCosProfile E m`: `oscQ = 2` for `m > 0`. -/
theorem oscQ_asymmetricCosProfile {m : ℝ} (hm : 0 < m) :
    oscQ (radialInitialData E (asymmetricCosProfile E m)) = 2 := by
  rw [oscQ_eq_of_eqOn_Ici fun τ hτ ↦ originBallAverage_asymmetricCosProfile m hτ]
  rw [show (fun τ : ℝ ↦ Real.cos (m * Real.log (τ + 1)) + Real.cos (2 * m * Real.log (τ + 1))) =
      fun τ ↦ Real.cos (m * Real.log (τ + 1)) + Real.cos (2 * (m * Real.log (τ + 1))) from
    funext fun τ ↦ by rw [mul_assoc]]
  exact (limsup_comp_unbounded_periodic Real.two_pi_pos continuous_cos_add_cos_two_mul.continuousOn
    periodic_cos_add_cos_two_mul (phase_mul_log_add_one_aux hm).1
    (phase_mul_log_add_one_aux hm).2).trans sSup_cos_add_cos_two_mul_Icc

/-- Four-term Mellin--Gaussian asymptotic of `u(t, 0)` for `asymmetricCosProfile E m`. -/
theorem tendsto_abs_heatCauchyPotential_asymmetricCosProfile_sub (m : ℝ) :
    Tendsto
      (fun t : ℝ ↦
        |TauCeti.heatCauchyPotential (radialInitialData E (asymmetricCosProfile E m)) t 0 -
          (mellinA E m * Real.cos (m * Real.log √(4 * t)) -
            mellinB E m * Real.sin (m * Real.log √(4 * t)) +
            mellinA E (2 * m) * Real.cos (2 * m * Real.log √(4 * t)) -
            mellinB E (2 * m) * Real.sin (2 * m * Real.log √(4 * t)))|)
      atTop (𝓝 0) := by
  let φ := radialInitialData E (asymmetricCosProfile E m)
  have hφ_cont : Continuous φ := continuous_radialInitialData (continuousOn_asymmetricCosProfile m)
  have hφ_bdd : MemLp φ ⊤ volume :=
    memLp_radialInitialData_top (continuousOn_asymmetricCosProfile m)
      (memLp_asymmetricCosProfile_top m)
  have hsum := (tendsto_abs_integral_cos_log_sqrt_four_mul_sub_mellinA_mellinB E m).add
    (tendsto_abs_integral_cos_log_sqrt_four_mul_sub_mellinA_mellinB E (2 * m))
  rw [add_zero] at hsum
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ abs_nonneg _) ?_ hsum
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  have hs_pos : 0 < √(4 * t) := Real.sqrt_pos.mpr (by positivity)
  rw [fubini_originBallAverage_eq hφ_cont hφ_bdd ht]
  have hcongr :
      (∫ z in Set.Ioi (0 : ℝ),
          Real.exp (-z ^ 2) * z ^ (Module.finrank ℝ E + 1) *
            originBallAverage φ (√(4 * t) * z)) =
        ∫ z in Set.Ioi (0 : ℝ),
          (Real.exp (-z ^ 2) * z ^ (Module.finrank ℝ E + 1) *
              Real.cos (m * Real.log (√(4 * t) * z + 1)) +
            Real.exp (-z ^ 2) * z ^ (Module.finrank ℝ E + 1) *
              Real.cos (2 * m * Real.log (√(4 * t) * z + 1))) :=
    setIntegral_congr_fun measurableSet_Ioi fun z hz ↦ by
      rw [originBallAverage_asymmetricCosProfile m (mul_pos hs_pos (Set.mem_Ioi.mp hz)).le]; ring
  have hint : ∀ μ : ℝ, IntegrableOn (fun z : ℝ ↦ Real.exp (-z ^ 2) * z ^ (Module.finrank ℝ E + 1) *
      Real.cos (μ * Real.log (√(4 * t) * z + 1))) (Set.Ioi 0) := fun μ ↦
    integrableOn_exp_neg_sq_mul_pow_bounded (B := 1)
      (Real.continuous_cos.comp_continuousOn ((continuousOn_const (c := μ)).mul
        (Real.continuousOn_log.comp ((continuousOn_const.mul continuousOn_id).add
          continuousOn_const) fun z hz ↦
          (by linarith [mul_pos hs_pos (Set.mem_Ioi.mp hz)] : (0 : ℝ) < √(4 * t) * z + 1).ne')))
      fun _ _ ↦ Real.abs_cos_le_one _
  rw [hcongr, integral_add (hint m) (hint (2 * m)), mul_add]
  refine le_trans (le_of_eq (congrArg abs ?_)) (abs_add_le _ _)
  ring

/-- For every `m > 0`, `asymmetricCosProfile E m` satisfies `oscAlpha < 0 < oscBeta` with
`oscAlpha, oscBeta` bounded in absolute value by the four Mellin coefficients. -/
theorem oscAlpha_lt_zero_lt_oscBeta_asymmetricCosProfile {m : ℝ} (hm : 0 < m) :
    -(|mellinA E m| + |mellinB E m| + |mellinA E (2 * m)| + |mellinB E (2 * m)|) ≤
        oscAlpha (radialInitialData E (asymmetricCosProfile E m)) ∧
      oscAlpha (radialInitialData E (asymmetricCosProfile E m)) < 0 ∧
      0 < oscBeta (radialInitialData E (asymmetricCosProfile E m)) ∧
      oscBeta (radialInitialData E (asymmetricCosProfile E m)) ≤
        |mellinA E m| + |mellinB E m| + |mellinA E (2 * m)| + |mellinB E (2 * m)| := by
  let A₁ := mellinA E m; let B₁ := -mellinB E m
  let A₂ := mellinA E (2 * m); let B₂ := -mellinB E (2 * m)
  have hlim := tendsto_abs_heatCauchyPotential_asymmetricCosProfile_sub (E := E) m
  have hcomp : ∀ t : ℝ,
      mellinA E m * Real.cos (m * Real.log √(4 * t)) -
          mellinB E m * Real.sin (m * Real.log √(4 * t)) +
          mellinA E (2 * m) * Real.cos (2 * m * Real.log √(4 * t)) -
          mellinB E (2 * m) * Real.sin (2 * m * Real.log √(4 * t)) =
        twoModeTrig A₁ B₁ A₂ B₂ (m * Real.log √(4 * t)) := fun t ↦ by
    dsimp only [A₁, B₁, A₂, B₂, twoModeTrig]; ring
  simp_rw [hcomp] at hlim
  obtain ⟨hα, hβ⟩ := oscAlpha_oscBeta_of_tendsto_twoModeTrig hm hlim
  have hs := sInf_lt_zero_lt_sSup_twoModeTrig (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
    (by dsimp only [A₁, B₁]; simpa only [neg_sq] using mellinA_sq_add_mellinB_sq_pos E m)
  have hne : (twoModeTrig A₁ B₁ A₂ B₂ '' Set.Icc 0 (2 * Real.pi)).Nonempty :=
    (Set.nonempty_Icc.mpr Real.two_pi_pos.le).image _
  have hM : |A₁| + |B₁| + |A₂| + |B₂| =
      |mellinA E m| + |mellinB E m| + |mellinA E (2 * m)| + |mellinB E (2 * m)| := by
    simp only [A₁, B₁, A₂, B₂, abs_neg]
  rw [hα, hβ, ← hM]
  refine ⟨le_csInf hne ?_, hs.1, hs.2, csSup_le hne ?_⟩
  · rintro _ ⟨x, _, rfl⟩; exact (abs_le.mp (abs_twoModeTrig_le A₁ B₁ A₂ B₂ x)).1
  · rintro _ ⟨x, _, rfl⟩; exact (abs_le.mp (abs_twoModeTrig_le A₁ B₁ A₂ B₂ x)).2

/-- **Breaking the symmetry condition (`lem_not`)**: on every nontrivial finite-dimensional
real inner product space `E`, there exists a radial continuous bounded profile `φ₀` on `[0, ∞)`
such that `oscP < oscAlpha < oscBeta < oscQ` and `oscP + oscQ ≠ oscAlpha + oscBeta`. -/
theorem lem_not :
    ∃ φ₀ : ℝ → ℝ,
      ContinuousOn φ₀ (Set.Ici 0) ∧
      MemLp φ₀ ⊤ (volume.restrict (Set.Ici 0)) ∧
      Continuous (radialInitialData E φ₀) ∧
      MemLp (radialInitialData E φ₀) ⊤ volume ∧
      oscP (radialInitialData E φ₀) < oscAlpha (radialInitialData E φ₀) ∧
      oscAlpha (radialInitialData E φ₀) < oscBeta (radialInitialData E φ₀) ∧
      oscBeta (radialInitialData E φ₀) < oscQ (radialInitialData E φ₀) ∧
      oscP (radialInitialData E φ₀) + oscQ (radialInitialData E φ₀) ≠
        oscAlpha (radialInitialData E φ₀) + oscBeta (radialInitialData E φ₀) := by
  obtain ⟨hA_tend, hB_tend⟩ := lem_m E
  have hsum_tend : Tendsto (fun m : ℝ ↦
      |mellinA E m| + |mellinB E m| + |mellinA E (2 * m)| + |mellinB E (2 * m)|)
      atTop (𝓝 0) := by
    have h2 : Tendsto (fun m : ℝ ↦ 2 * m) atTop atTop :=
      Tendsto.const_mul_atTop (by norm_num) tendsto_id
    simpa using (((hA_tend.abs).add (hB_tend.abs)).add
      ((hA_tend.comp h2).abs)).add ((hB_tend.comp h2).abs)
  obtain ⟨m, hm_pos, hm_lt⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    (hsum_tend.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)))).exists
  let φ₀ := asymmetricCosProfile E m
  let φ := radialInitialData E φ₀
  have hφ₀_cont : ContinuousOn φ₀ (Set.Ici 0) := continuousOn_asymmetricCosProfile m
  have hφ₀_bdd : MemLp φ₀ ⊤ (volume.restrict (Set.Ici 0)) := memLp_asymmetricCosProfile_top m
  have hp : oscP φ = -9 / 8 := oscP_asymmetricCosProfile hm_pos
  have hq : oscQ φ = 2 := oscQ_asymmetricCosProfile hm_pos
  obtain ⟨hMα, hα0, h0β, hβM⟩ := oscAlpha_lt_zero_lt_oscBeta_asymmetricCosProfile (E := E) hm_pos
  refine ⟨φ₀, hφ₀_cont, hφ₀_bdd, continuous_radialInitialData hφ₀_cont,
    memLp_radialInitialData_top hφ₀_cont hφ₀_bdd, ?_, hα0.trans h0β, ?_, ?_⟩ <;> linarith

/-! ### Tsai's two-sine profile (`H(τ) = sin(log(τ + 1)) + sin(2 log(τ + 1))`) -/

/-- Exact origin ball average of `radialInitialData E (twoSineSlowProfile E)` on `[0, ∞)`. -/
theorem originBallAverage_twoSineSlowProfile {τ : ℝ} (hτ : 0 ≤ τ) :
    originBallAverage (radialInitialData E (twoSineSlowProfile E)) τ =
      Real.sin (Real.log (τ + 1)) + Real.sin (2 * Real.log (τ + 1)) := by
  let G : ℝ → ℝ := fun r ↦ Real.sin (Real.log (r + 1)) + Real.sin (2 * Real.log (r + 1))
  have hlog := continuousOn_log_add_one_Ici
  have hG_cont : ContinuousOn G (Set.Ici 0) :=
    (Real.continuous_sin.comp_continuousOn hlog).add
      (Real.continuous_sin.comp_continuousOn ((continuousOn_const (c := (2 : ℝ))).mul hlog))
  have hG_deriv : ∀ r > (0 : ℝ), HasDerivAt G
      ((r + 1)⁻¹ * (Real.cos (Real.log (r + 1)) +
        2 * Real.cos (2 * Real.log (r + 1)))) r := fun r hr ↦ by
    have hlog_d : HasDerivAt (fun s : ℝ ↦ Real.log (s + 1)) (r + 1)⁻¹ r := by
      simpa using ((hasDerivAt_id' r).add_const 1).log (by linarith)
    exact (hlog_d.sin.fun_add (hlog_d.const_mul 2).sin).congr_deriv (by ring)
  have h0 : twoSineSlowProfile E 0 = G 0 := by simp [twoSineSlowProfile_apply, G]
  have hode : ∀ r > (0 : ℝ),
      twoSineSlowProfile E r = (r / (Module.finrank ℝ E : ℝ)) * deriv G r + G r :=
    fun r hr ↦ by
      have hn_ne : (Module.finrank ℝ E : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
      have hr1_ne : r + 1 ≠ 0 := (by linarith : 0 < r + 1).ne'
      rw [(hG_deriv r hr).deriv, twoSineSlowProfile_apply]; dsimp only [G]
      field_simp [hn_ne, hr1_ne]; ring
  exact originBallAverage_radial_eq_of_ode hG_cont (fun r hr ↦ (hG_deriv r hr).differentiableAt)
    continuousOn_twoSineSlowProfile h0 hode hτ

private lemma sInf_sSup_sin_add_sin_two_mul_Icc :
    let g₂ : ℝ → ℝ := fun x ↦ Real.sin x + Real.sin (2 * x)
    sInf (g₂ '' Set.Icc 0 (2 * Real.pi)) = -sSup (g₂ '' Set.Icc 0 (2 * Real.pi)) ∧
      sInf (g₂ '' Set.Icc 0 (2 * Real.pi)) ≤ -1 ∧
      1 ≤ sSup (g₂ '' Set.Icc 0 (2 * Real.pi)) := by
  intro g₂
  have hg₂_cont : Continuous g₂ := by dsimp only [g₂]; fun_prop
  have hK : IsCompact (g₂ '' Set.Icc 0 (2 * Real.pi)) :=
    isCompact_Icc.image_of_continuousOn hg₂_cont.continuousOn
  have hne : (g₂ '' Set.Icc 0 (2 * Real.pi)).Nonempty :=
    (Set.nonempty_Icc.mpr Real.two_pi_pos.le).image g₂
  have hsymm : ∀ x : ℝ, g₂ (2 * Real.pi - x) = -g₂ x := fun x ↦ by
    dsimp only [g₂]
    rw [show 2 * Real.pi - x = -x + (1 : ℕ) * (2 * Real.pi) by ring,
      Real.sin_add_nat_mul_two_pi, Real.sin_neg,
      show 2 * (-x + (1 : ℕ) * (2 * Real.pi)) = -(2 * x) + (2 : ℕ) * (2 * Real.pi) by ring,
      Real.sin_add_nat_mul_two_pi, Real.sin_neg]; ring
  set S := sSup (g₂ '' Set.Icc 0 (2 * Real.pi))
  obtain ⟨x₀, hx₀, hx₀_eq⟩ := hK.sSup_mem hne
  have hS_inf : sInf (g₂ '' Set.Icc 0 (2 * Real.pi)) = -S := by
    refine IsLeast.csInf_eq ⟨⟨2 * Real.pi - x₀, ⟨by linarith [hx₀.2], by linarith [hx₀.1]⟩, ?_⟩, ?_⟩
    · rw [hsymm, hx₀_eq]
    · rintro _ ⟨x, hx, rfl⟩
      have hle : g₂ (2 * Real.pi - x) ≤ S :=
        le_csSup hK.bddAbove ⟨2 * Real.pi - x, ⟨by linarith [hx.2], by linarith [hx.1]⟩, rfl⟩
      rw [hsymm] at hle; linarith
  have h1 : 1 ≤ S := by
    have hval : g₂ (Real.pi / 2) = 1 := by
      dsimp only [g₂]
      rw [show 2 * (Real.pi / 2) = Real.pi by ring, Real.sin_pi_div_two, Real.sin_pi, add_zero]
    exact hval ▸ le_csSup hK.bddAbove ⟨Real.pi / 2, ⟨by positivity, by linarith [Real.pi_pos]⟩, rfl⟩
  exact ⟨hS_inf, by linarith, h1⟩

/-- Symmetry `oscP + oscQ = 0` and strict non-degeneracy `oscP < 0 < oscQ` for
`twoSineSlowProfile E`. -/
theorem oscP_add_oscQ_twoSineSlowProfile :
    oscP (radialInitialData E (twoSineSlowProfile E)) < 0 ∧
      0 < oscQ (radialInitialData E (twoSineSlowProfile E)) ∧
      oscP (radialInitialData E (twoSineSlowProfile E)) +
        oscQ (radialInitialData E (twoSineSlowProfile E)) = 0 := by
  let g₂ : ℝ → ℝ := fun x ↦ Real.sin x + Real.sin (2 * x)
  have hg₂_cont : Continuous g₂ := by dsimp only [g₂]; fun_prop
  have hper : ∀ x ≥ (0 : ℝ), g₂ (x + 2 * Real.pi) = g₂ x := fun x _ ↦ by
    dsimp only [g₂]
    rw [Real.sin_add_two_pi, show 2 * (x + 2 * Real.pi) = 2 * x + (2 : ℕ) * (2 * Real.pi) by ring,
      Real.sin_add_nat_mul_two_pi]
  have hp : oscP (radialInitialData E (twoSineSlowProfile E)) =
      sInf (g₂ '' Set.Icc 0 (2 * Real.pi)) := by
    rw [oscP_eq_of_eqOn_Ici fun τ hτ ↦ originBallAverage_twoSineSlowProfile hτ]
    exact liminf_comp_unbounded_periodic Real.two_pi_pos hg₂_cont.continuousOn hper
      phase_log_add_one_aux.1 phase_log_add_one_aux.2
  have hq : oscQ (radialInitialData E (twoSineSlowProfile E)) =
      sSup (g₂ '' Set.Icc 0 (2 * Real.pi)) := by
    rw [oscQ_eq_of_eqOn_Ici fun τ hτ ↦ originBallAverage_twoSineSlowProfile hτ]
    exact limsup_comp_unbounded_periodic Real.two_pi_pos hg₂_cont.continuousOn hper
      phase_log_add_one_aux.1 phase_log_add_one_aux.2
  obtain ⟨hsymm, _, _⟩ := sInf_sSup_sin_add_sin_two_mul_Icc
  rw [hp, hq]; exact ⟨by linarith, by linarith, by linarith⟩

/-- Four-term `(A, B, C, D)` Mellin--Gaussian asymptotic of `u(t, 0)` for `twoSineSlowProfile E`.
-/
theorem tendsto_abs_heatCauchyPotential_twoSineSlowProfile_sub :
    Tendsto
      (fun t : ℝ ↦
        |TauCeti.heatCauchyPotential (radialInitialData E (twoSineSlowProfile E)) t 0 -
          (mellinA E 1 * Real.sin (Real.log √(4 * t)) +
            mellinB E 1 * Real.cos (Real.log √(4 * t)) +
            mellinA E 2 * Real.sin (2 * Real.log √(4 * t)) +
            mellinB E 2 * Real.cos (2 * Real.log √(4 * t)))|)
      atTop (𝓝 0) := by
  let φ := radialInitialData E (twoSineSlowProfile E)
  have hφ_cont : Continuous φ := continuous_radialInitialData continuousOn_twoSineSlowProfile
  have hφ_bdd : MemLp φ ⊤ volume :=
    memLp_radialInitialData_top continuousOn_twoSineSlowProfile memLp_twoSineSlowProfile_top
  have hsum := (tendsto_abs_integral_sin_log_sqrt_four_mul_sub_mellinA_mellinB E 1).add
    (tendsto_abs_integral_sin_log_sqrt_four_mul_sub_mellinA_mellinB E 2)
  rw [add_zero] at hsum
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ abs_nonneg _) ?_ hsum
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  have hs_pos : 0 < √(4 * t) := Real.sqrt_pos.mpr (by positivity)
  rw [fubini_originBallAverage_eq hφ_cont hφ_bdd ht]
  have hcongr :
      (∫ z in Set.Ioi (0 : ℝ),
          Real.exp (-z ^ 2) * z ^ (Module.finrank ℝ E + 1) *
            originBallAverage φ (√(4 * t) * z)) =
        ∫ z in Set.Ioi (0 : ℝ),
          (Real.exp (-z ^ 2) * z ^ (Module.finrank ℝ E + 1) *
              Real.sin (1 * Real.log (√(4 * t) * z + 1)) +
            Real.exp (-z ^ 2) * z ^ (Module.finrank ℝ E + 1) *
              Real.sin (2 * Real.log (√(4 * t) * z + 1))) :=
    setIntegral_congr_fun measurableSet_Ioi fun z hz ↦ by
      rw [originBallAverage_twoSineSlowProfile (mul_pos hs_pos (Set.mem_Ioi.mp hz)).le, one_mul]
      ring
  have hint : ∀ μ : ℝ, IntegrableOn (fun z : ℝ ↦ Real.exp (-z ^ 2) * z ^ (Module.finrank ℝ E + 1) *
      Real.sin (μ * Real.log (√(4 * t) * z + 1))) (Set.Ioi 0) := fun μ ↦
    integrableOn_exp_neg_sq_mul_pow_bounded (B := 1)
      (Real.continuous_sin.comp_continuousOn ((continuousOn_const (c := μ)).mul
        (Real.continuousOn_log.comp ((continuousOn_const.mul continuousOn_id).add
          continuousOn_const) fun z hz ↦
          (by linarith [mul_pos hs_pos (Set.mem_Ioi.mp hz)] : (0 : ℝ) < √(4 * t) * z + 1).ne')))
      fun _ _ ↦ Real.abs_sin_le_one _
  rw [hcongr, integral_add (hint 1) (hint 2), mul_add]
  refine le_trans (le_of_eq (congrArg abs ?_)) (abs_add_le _ _)
  simp only [one_mul]; ring

end Section31

/-- Strict oscillation chain `oscP < oscAlpha < oscBeta < oscQ` and `oscP + oscQ = 0` for
Tsai's two-sine profile `twoSineSlowProfile E` in every dimension `n ≥ 1`. -/
theorem oscillation_twoSineSlowProfile {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E] :
    let φ := radialInitialData E (twoSineSlowProfile E)
    oscP φ < oscAlpha φ ∧ oscAlpha φ < oscBeta φ ∧ oscBeta φ < oscQ φ ∧
      oscP φ + oscQ φ = 0 := by
  intro φ
  let k := twoModeTrig (mellinB E 1) (mellinA E 1) (mellinB E 2) (mellinA E 2)
  let g₂ : ℝ → ℝ := fun x ↦ Real.sin x + Real.sin (2 * x)
  have hcomp : ∀ t : ℝ,
      mellinA E 1 * Real.sin (Real.log √(4 * t)) +
          mellinB E 1 * Real.cos (Real.log √(4 * t)) +
          mellinA E 2 * Real.sin (2 * Real.log √(4 * t)) +
          mellinB E 2 * Real.cos (2 * Real.log √(4 * t)) =
        k (1 * Real.log √(4 * t)) := fun t ↦ by
    dsimp only [k, twoModeTrig]; rw [one_mul]; ring
  have hlim := tendsto_abs_heatCauchyPotential_twoSineSlowProfile_sub (E := E)
  simp_rw [hcomp] at hlim
  obtain ⟨hα, hβ⟩ := oscAlpha_oscBeta_of_tendsto_twoModeTrig one_pos hlim
  have hk_strict := sInf_lt_zero_lt_sSup_twoModeTrig
    (A₁ := mellinB E 1) (B₁ := mellinA E 1) (A₂ := mellinB E 2) (B₂ := mellinA E 2)
    (by rw [add_comm]; exact mellinA_sq_add_mellinB_sq_pos E 1)
  have hαβ : oscAlpha φ < oscBeta φ := by rw [hα, hβ]; exact hk_strict.1.trans hk_strict.2
  have hg₂_cont : Continuous g₂ := by dsimp only [g₂]; fun_prop
  have hg₂_per : Function.Periodic g₂ (2 * Real.pi) := fun x ↦ by
    dsimp only [g₂]
    rw [Real.sin_add_two_pi, show 2 * (x + 2 * Real.pi) = 2 * x + (2 : ℕ) * (2 * Real.pi) by ring,
      Real.sin_add_nat_mul_two_pi]
  have hp_eq : oscP φ = sInf (g₂ '' Set.Icc 0 (2 * Real.pi)) := by
    rw [oscP_eq_of_eqOn_Ici fun τ hτ ↦ originBallAverage_twoSineSlowProfile hτ]
    exact liminf_comp_unbounded_periodic Real.two_pi_pos hg₂_cont.continuousOn
      (fun x _ ↦ hg₂_per x) phase_log_add_one_aux.1 phase_log_add_one_aux.2
  have hq_eq : oscQ φ = sSup (g₂ '' Set.Icc 0 (2 * Real.pi)) := by
    rw [oscQ_eq_of_eqOn_Ici fun τ hτ ↦ originBallAverage_twoSineSlowProfile hτ]
    exact limsup_comp_unbounded_periodic Real.two_pi_pos hg₂_cont.continuousOn
      (fun x _ ↦ hg₂_per x) phase_log_add_one_aux.1 phase_log_add_one_aux.2
  have hK : IsCompact (g₂ '' Set.Icc 0 (2 * Real.pi)) :=
    isCompact_Icc.image_of_continuousOn hg₂_cont.continuousOn
  have hg₂_bds : ∀ y : ℝ, oscP φ ≤ g₂ y ∧ g₂ y ≤ oscQ φ := fun y ↦ by
    have hmem : g₂ y ∈ g₂ '' Set.Icc 0 (2 * Real.pi) := by
      refine ⟨2 * Real.pi * Int.fract (y / (2 * Real.pi)),
        ⟨mul_nonneg Real.two_pi_pos.le (Int.fract_nonneg _),
          mul_le_of_le_one_right Real.two_pi_pos.le (Int.fract_lt_one _).le⟩, ?_⟩
      rw [Int.fract, mul_sub, mul_div_cancel₀ _ Real.two_pi_pos.ne', mul_comm (2 * Real.pi) _,
        hg₂_per.sub_int_mul_eq]
    exact ⟨hp_eq ▸ csInf_le hK.bddBelow hmem, hq_eq ▸ le_csSup hK.bddAbove hmem⟩
  have hlogc : ContinuousOn Real.log (Set.Ioi 0) :=
    Real.continuousOn_log.mono fun _ hz ↦ (Set.mem_Ioi.mp hz).ne'
  have hk_int : ∀ x : ℝ, k x = (2 * volume.real (Metric.ball (0 : E) 1) /
      Real.pi ^ ((Module.finrank ℝ E : ℝ) / 2)) * ∫ z in Set.Ioi (0 : ℝ),
        Real.exp (-z ^ 2) * z ^ (Module.finrank ℝ E + 1) * g₂ (x + Real.log z) := fun x ↦ by
    have hic : ∀ μ : ℝ, IntegrableOn (fun z : ℝ ↦ Real.exp (-z ^ 2) * z ^ (Module.finrank ℝ E + 1) *
        Real.cos (μ * Real.log z)) (Set.Ioi 0) := fun μ ↦
      integrableOn_exp_neg_sq_mul_pow_bounded (B := 1)
        (Real.continuous_cos.comp_continuousOn ((continuousOn_const (c := μ)).mul hlogc))
        fun _ _ ↦ Real.abs_cos_le_one _
    have his : ∀ μ : ℝ, IntegrableOn (fun z : ℝ ↦ Real.exp (-z ^ 2) * z ^ (Module.finrank ℝ E + 1) *
        Real.sin (μ * Real.log z)) (Set.Ioi 0) := fun μ ↦
      integrableOn_exp_neg_sq_mul_pow_bounded (B := 1)
        (Real.continuous_sin.comp_continuousOn ((continuousOn_const (c := μ)).mul hlogc))
        fun _ _ ↦ Real.abs_sin_le_one _
    have hi1c : IntegrableOn (fun z : ℝ ↦ Real.sin x * (Real.exp (-z ^ 2) *
        z ^ (Module.finrank ℝ E + 1) * Real.cos (1 * Real.log z))) (Set.Ioi 0) :=
      (hic 1).const_mul _
    have hi1s : IntegrableOn (fun z : ℝ ↦ Real.cos x * (Real.exp (-z ^ 2) *
        z ^ (Module.finrank ℝ E + 1) * Real.sin (1 * Real.log z))) (Set.Ioi 0) :=
      (his 1).const_mul _
    have hi2c : IntegrableOn (fun z : ℝ ↦ Real.sin (2 * x) * (Real.exp (-z ^ 2) *
        z ^ (Module.finrank ℝ E + 1) * Real.cos (2 * Real.log z))) (Set.Ioi 0) :=
      (hic 2).const_mul _
    have hi2s : IntegrableOn (fun z : ℝ ↦ Real.cos (2 * x) * (Real.exp (-z ^ 2) *
        z ^ (Module.finrank ℝ E + 1) * Real.sin (2 * Real.log z))) (Set.Ioi 0) :=
      (his 2).const_mul _
    have hi1 : IntegrableOn (fun z : ℝ ↦ Real.sin x * (Real.exp (-z ^ 2) *
        z ^ (Module.finrank ℝ E + 1) * Real.cos (1 * Real.log z)) +
        Real.cos x * (Real.exp (-z ^ 2) * z ^ (Module.finrank ℝ E + 1) *
        Real.sin (1 * Real.log z))) (Set.Ioi 0) := hi1c.add hi1s
    have hi2 : IntegrableOn (fun z : ℝ ↦ Real.sin (2 * x) * (Real.exp (-z ^ 2) *
        z ^ (Module.finrank ℝ E + 1) * Real.cos (2 * Real.log z)) +
        Real.cos (2 * x) * (Real.exp (-z ^ 2) * z ^ (Module.finrank ℝ E + 1) *
        Real.sin (2 * Real.log z))) (Set.Ioi 0) := hi2c.add hi2s
    have hcongr :
        (∫ z in Set.Ioi (0 : ℝ),
            Real.exp (-z ^ 2) * z ^ (Module.finrank ℝ E + 1) * g₂ (x + Real.log z)) =
          ∫ z in Set.Ioi (0 : ℝ),
            ((Real.sin x * (Real.exp (-z ^ 2) * z ^ (Module.finrank ℝ E + 1) *
                Real.cos (1 * Real.log z)) +
              Real.cos x * (Real.exp (-z ^ 2) * z ^ (Module.finrank ℝ E + 1) *
                Real.sin (1 * Real.log z))) +
              (Real.sin (2 * x) * (Real.exp (-z ^ 2) * z ^ (Module.finrank ℝ E + 1) *
                Real.cos (2 * Real.log z)) +
              Real.cos (2 * x) * (Real.exp (-z ^ 2) * z ^ (Module.finrank ℝ E + 1) *
                Real.sin (2 * Real.log z)))) :=
      setIntegral_congr_fun measurableSet_Ioi fun z _ ↦ by
        dsimp only [g₂]; rw [Real.sin_add,
          show 2 * (x + Real.log z) = 2 * x + 2 * Real.log z by ring, Real.sin_add, one_mul]; ring
    rw [hcongr, integral_add hi1 hi2, integral_add hi1c hi1s, integral_add hi2c hi2s,
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]
    simp only [k, twoModeTrig, mellinA_apply, mellinB_apply]; ring
  have hk_K : IsCompact (k '' Set.Icc 0 (2 * Real.pi)) :=
    isCompact_Icc.image_of_continuousOn (continuous_twoModeTrig _ _ _ _).continuousOn
  have hk_ne : (k '' Set.Icc 0 (2 * Real.pi)).Nonempty :=
    (Set.nonempty_Icc.mpr Real.two_pi_pos.le).image k
  obtain ⟨x_min, _, hx_min⟩ := hk_K.sInf_mem hk_ne
  obtain ⟨x_max, _, hx_max⟩ := hk_K.sSup_mem hk_ne
  obtain ⟨hp0, hq0, hpq0⟩ := oscP_add_oscQ_twoSineSlowProfile (E := E)
  have hg₂_le : ∀ y : ℝ, |g₂ y| ≤ 2 := fun y ↦ by
    dsimp only [g₂]
    exact (abs_add_le _ _).trans (by linarith [Real.abs_sin_le_one y, Real.abs_sin_le_one (2 * y)])
  have hgπ : g₂ Real.pi = 0 := by simp [g₂]
  have hp_lt_α : oscP φ < oscAlpha φ := by
    have hpos := exp_weighted_sub_pos (E := E) hg₂_cont hg₂_le (fun y ↦ (hg₂_bds y).1) x_min
      (Real.exp_pos (Real.pi - x_min)) (by
        rw [Real.log_exp, show x_min + (Real.pi - x_min) = Real.pi by ring, hgπ]; exact hp0)
    rw [← hk_int x_min, ← hα.trans hx_min.symm] at hpos; linarith
  have hβ_lt_q : oscBeta φ < oscQ φ := by
    have hng₂_cont : Continuous (fun y ↦ -g₂ y) := continuous_neg.comp hg₂_cont
    have hpos := exp_weighted_sub_pos (E := E) hng₂_cont
      (fun y ↦ by rw [abs_neg]; exact hg₂_le y)
      (fun y ↦ neg_le_neg (hg₂_bds y).2) x_max (Real.exp_pos (Real.pi - x_max)) (by
        rw [Real.log_exp, show x_max + (Real.pi - x_max) = Real.pi by ring, hgπ, neg_zero]
        exact neg_lt_zero.mpr hq0)
    have hneg_int : (∫ z in Set.Ioi (0 : ℝ), Real.exp (-z ^ 2) * z ^ (Module.finrank ℝ E + 1) *
        (-g₂ (x_max + Real.log z))) = -∫ z in Set.Ioi (0 : ℝ), Real.exp (-z ^ 2) *
        z ^ (Module.finrank ℝ E + 1) * g₂ (x_max + Real.log z) := by
      simp_rw [mul_neg]; rw [integral_neg]
    rw [hneg_int, mul_neg, ← hk_int x_max, ← hβ.trans hx_max.symm] at hpos; linarith
  exact ⟨hp_lt_α, hαβ, hβ_lt_q, hpq0⟩

/-! ### Section 3.2: Behavior of `u(x, t)` as `‖x‖ → ∞` and Remark 25 -/

section Section32

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

/-- Exact origin ball average of `radialInitialData E (spatialOscProfile E)` on `[0, ∞)`. -/
theorem originBallAverage_spatialOscProfile {τ : ℝ} (hτ : 0 ≤ τ) :
    originBallAverage (radialInitialData E (spatialOscProfile E)) τ =
      Real.sin (Real.log (τ + 1)) := by
  let G : ℝ → ℝ := fun r ↦ Real.sin (Real.log (r + 1))
  have hG_cont : ContinuousOn G (Set.Ici 0) :=
    Real.continuous_sin.comp_continuousOn continuousOn_log_add_one_Ici
  have hG_deriv : ∀ r > (0 : ℝ), HasDerivAt G ((r + 1)⁻¹ * Real.cos (Real.log (r + 1))) r :=
    fun r hr ↦ by
      have hlog_d : HasDerivAt (fun s : ℝ ↦ Real.log (s + 1)) (r + 1)⁻¹ r := by
        have h1 : HasDerivAt (fun s : ℝ ↦ s + 1) 1 r := (hasDerivAt_id' r).add_const 1
        simpa using h1.log (by linarith)
      exact hlog_d.sin.congr_deriv (by ring)
  have h0 : spatialOscProfile E 0 = G 0 := by simp [spatialOscProfile_apply, G]
  have hode : ∀ r > (0 : ℝ),
      spatialOscProfile E r = (r / (Module.finrank ℝ E : ℝ)) * deriv G r + G r :=
    fun r hr ↦ by
      have hn_ne : (Module.finrank ℝ E : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
      have hr1_ne : r + 1 ≠ 0 := (by linarith : 0 < r + 1).ne'
      rw [(hG_deriv r hr).deriv, spatialOscProfile_apply]
      dsimp only [G]; field_simp [hn_ne, hr1_ne]; ring
  exact originBallAverage_radial_eq_of_ode hG_cont (fun r hr ↦ (hG_deriv r hr).differentiableAt)
    continuousOn_spatialOscProfile h0 hode hτ

private lemma abs_sin_cos_add_sub_le (θ δ : ℝ) :
    |Real.sin (θ + δ) - Real.sin θ| ≤ |Real.cos δ - 1| + |Real.sin δ| ∧
      |Real.cos (θ + δ) - Real.cos θ| ≤ |Real.cos δ - 1| + |Real.sin δ| := by
  have hb : ∀ a b : ℝ, |a| ≤ 1 → |b| ≤ 1 →
      |a * (Real.cos δ - 1) + b * Real.sin δ| ≤ |Real.cos δ - 1| + |Real.sin δ| := fun a b ha hb ↦
    (abs_add_le _ _).trans (by
      rw [abs_mul, abs_mul]
      exact add_le_add (mul_le_of_le_one_left (abs_nonneg _) ha)
        (mul_le_of_le_one_left (abs_nonneg _) hb))
  refine ⟨?_, ?_⟩
  · rw [Real.sin_add, show Real.sin θ * Real.cos δ + Real.cos θ * Real.sin δ - Real.sin θ =
      Real.sin θ * (Real.cos δ - 1) + Real.cos θ * Real.sin δ by ring]
    exact hb _ _ (Real.abs_sin_le_one θ) (Real.abs_cos_le_one θ)
  · rw [Real.cos_add, show Real.cos θ * Real.cos δ - Real.sin θ * Real.sin δ - Real.cos θ =
      Real.cos θ * (Real.cos δ - 1) + (-Real.sin θ) * Real.sin δ by ring]
    exact hb _ _ (Real.abs_cos_le_one θ) (by rw [abs_neg]; exact Real.abs_sin_le_one θ)

/-- **Spatial asymptotic as `‖x‖ → ∞` (`u_conv_x`)**: for every fixed `t > 0`, the Cauchy heat
potential of `radialInitialData E (spatialOscProfile E)` satisfies
`u(t, x) - (sin(log ‖x‖) + (1 / finrank ℝ E) cos(log ‖x‖)) → 0` as `‖x‖ → ∞`. -/
theorem u_conv_x {t : ℝ} (ht : 0 < t) :
    Tendsto
      (fun x : E ↦
        |TauCeti.heatCauchyPotential (radialInitialData E (spatialOscProfile E)) t x -
          (Real.sin (Real.log ‖x‖) +
            (1 / (Module.finrank ℝ E : ℝ)) * Real.cos (Real.log ‖x‖))|)
      (Filter.comap norm Filter.atTop) (𝓝 0) := by
  let φ₀ := spatialOscProfile E
  let φ := radialInitialData E φ₀
  let n : ℝ := (Module.finrank ℝ E : ℝ)
  have hn_pos : 0 < n := Nat.cast_pos.mpr Module.finrank_pos
  have hn1 : 1 ≤ n := Nat.one_le_cast.mpr Module.finrank_pos
  let L : E → ℝ := fun x ↦ Real.sin (Real.log ‖x‖) + (1 / n) * Real.cos (Real.log ‖x‖)
  have hL_le : ∀ x : E, |L x| ≤ 2 := fun x ↦ by
    dsimp only [L]
    have h1n : 1 / n ≤ 1 := div_le_one_of_le₀ hn1 hn_pos.le
    have hsum := abs_add_le (Real.sin (Real.log ‖x‖)) ((1 / n) * Real.cos (Real.log ‖x‖))
    rw [abs_mul, abs_of_nonneg (div_nonneg zero_le_one hn_pos.le)] at hsum
    linarith [Real.abs_sin_le_one (Real.log ‖x‖), Real.abs_cos_le_one (Real.log ‖x‖),
      mul_le_mul h1n (Real.abs_cos_le_one (Real.log ‖x‖)) (abs_nonneg _) zero_le_one]
  have hφ_cont : Continuous φ := continuous_radialInitialData continuousOn_spatialOscProfile
  by_contra hnot; rw [Metric.tendsto_nhds] at hnot; push Not at hnot
  obtain ⟨ε, hε, hnot⟩ := hnot
  have hfreq : ∀ k : ℕ, ∃ x : E,
      max (k : ℝ) 1 ≤ ‖x‖ ∧ ε ≤ |TauCeti.heatCauchyPotential φ t x - L x| := fun k ↦ by
    by_contra! hlt
    refine hnot (Filter.mem_of_superset (Filter.mem_comap.mpr
      ⟨Set.Ici (max (k : ℝ) 1), Filter.Ici_mem_atTop _, fun _ h ↦ h⟩) fun x hx ↦ ?_)
    change ¬ε ≤ dist |TauCeti.heatCauchyPotential φ t x - L x| 0
    rw [not_le, Real.dist_eq, sub_zero, abs_of_nonneg (abs_nonneg _)]; exact hlt x hx
  choose x hx_norm hx_eps using hfreq
  have hx1 : ∀ k : ℕ, 1 ≤ ‖x k‖ := fun k ↦ (le_max_right (k : ℝ) 1).trans (hx_norm k)
  have hx_top : Tendsto (fun k : ℕ ↦ ‖x k‖) atTop atTop :=
    tendsto_atTop_mono (fun k ↦ (le_max_left (k : ℝ) 1).trans (hx_norm k))
      tendsto_natCast_atTop_atTop
  have hbound : ∀ k : ℕ, |TauCeti.heatCauchyPotential φ t (x k) - L (x k)| ≤
      ∫ z : E, TauCeti.heatKernel 1 z * |φ₀ ‖x k - √t • z‖ - L (x k)| := fun k ↦ by
    have h1 : Integrable (fun z : E ↦ TauCeti.heatKernel 1 z * φ (x k - √t • z)) := by
      refine ((TauCeti.integrable_heatKernel (E := E) one_pos).mul_const 2).mono'
        (((contDiff_heatKernel (k := 0) 1).continuous.mul (hφ_cont.comp
          (continuous_const.sub (continuous_const.smul continuous_id)))).aestronglyMeasurable)
        (ae_of_all _ fun z ↦ ?_)
      have hk0 : 0 ≤ TauCeti.heatKernel 1 z := (TauCeti.heatKernel_pos one_pos z).le
      dsimp only [φ]; rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hk0, radialInitialData_apply]
      exact mul_le_mul_of_nonneg_left (abs_spatialOscProfile_le (norm_nonneg _)) hk0
    have h2 : Integrable (fun z : E ↦ TauCeti.heatKernel 1 z * L (x k)) :=
      (TauCeti.integrable_heatKernel (E := E) one_pos).mul_const _
    have hsub : TauCeti.heatCauchyPotential φ t (x k) - L (x k) =
        (∫ z : E, TauCeti.heatKernel 1 z * φ (x k - √t • z)) -
          ∫ z : E, TauCeti.heatKernel 1 z * L (x k) := by
      rw [TauCeti.heatCauchyPotential_def]; simp_rw [smul_eq_mul]
      rw [MeasureTheory.integral_mul_const, TauCeti.integral_heatKernel one_pos, one_mul]
    have hsub_int : TauCeti.heatCauchyPotential φ t (x k) - L (x k) =
        ∫ z : E, TauCeti.heatKernel 1 z * (φ₀ ‖x k - √t • z‖ - L (x k)) := by
      rw [hsub, ← MeasureTheory.integral_sub h1 h2]
      exact MeasureTheory.integral_congr_ae (ae_of_all _ fun z ↦ by
        dsimp only [φ]; rw [radialInitialData_apply]; ring)
    rw [hsub_int, ← Real.norm_eq_abs]
    exact (MeasureTheory.norm_integral_le_integral_norm _).trans_eq
      (MeasureTheory.integral_congr_ae (ae_of_all _ fun z ↦ by
        dsimp only
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (TauCeti.heatKernel_pos one_pos z).le]))
  have hpt : ∀ z : E, Tendsto
      (fun k : ℕ ↦ TauCeti.heatKernel 1 z * |φ₀ ‖x k - √t • z‖ - L (x k)|) atTop (𝓝 0) :=
    fun z ↦ by
      have harg_top : Tendsto (fun k : ℕ ↦ ‖x k - √t • z‖) atTop atTop := by
        refine tendsto_atTop_mono (fun k ↦ ?_)
          (hx_top.atTop_add (tendsto_const_nhds (x := -(√t * ‖z‖))))
        have htr := norm_sub_norm_le (x k) (√t • z)
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)] at htr; linarith
      have hratio : Tendsto (fun k : ℕ ↦ (‖x k - √t • z‖ + 1) / ‖x k‖) atTop (𝓝 1) := by
        rw [Metric.tendsto_nhds]; intro η hη
        filter_upwards [(Metric.tendsto_nhds.mp (tendsto_const_nhds.div_atTop hx_top :
          Tendsto (fun k : ℕ ↦ (√t * ‖z‖ + 1) / ‖x k‖) atTop (𝓝 0))) η hη] with k hk
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hk
        have hx_pos : 0 < ‖x k‖ := lt_of_lt_of_le zero_lt_one (hx1 k)
        have htri : |‖x k - √t • z‖ - ‖x k‖| ≤ √t * ‖z‖ := by
          have h1 := abs_norm_sub_norm_le (x k - √t • z) (x k)
          rwa [sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs,
            abs_of_nonneg (Real.sqrt_nonneg _)] at h1
        have hnum : |(‖x k - √t • z‖ + 1) - ‖x k‖| ≤ √t * ‖z‖ + 1 := by
          rw [show (‖x k - √t • z‖ + 1) - ‖x k‖ = (‖x k - √t • z‖ - ‖x k‖) + 1 by ring]
          exact (abs_add_le _ _).trans (by rw [abs_one]; linarith)
        rw [Real.dist_eq, show (‖x k - √t • z‖ + 1) / ‖x k‖ - 1 =
          ((‖x k - √t • z‖ + 1) - ‖x k‖) / ‖x k‖ by field_simp [hx_pos.ne'],
          abs_div, abs_of_pos hx_pos]
        exact (div_le_div_of_nonneg_right hnum hx_pos.le).trans_lt hk
      have hlog_ratio : Tendsto
          (fun k : ℕ ↦ Real.log ((‖x k - √t • z‖ + 1) / ‖x k‖)) atTop (𝓝 0) := by
        simpa only [Real.log_one, Function.comp_def] using
          (Real.continuousAt_log one_ne_zero).tendsto.comp hratio
      have hsin_err : Tendsto (fun k : ℕ ↦
          |Real.cos (Real.log ((‖x k - √t • z‖ + 1) / ‖x k‖)) - 1| +
            |Real.sin (Real.log ((‖x k - √t • z‖ + 1) / ‖x k‖))|) atTop (𝓝 0) := by
        simpa only [Real.cos_zero, sub_self, abs_zero, Real.sin_zero, add_zero,
          Function.comp_def] using ((((Real.continuous_cos.tendsto 0).sub_const 1).abs).comp
            hlog_ratio).add (((Real.continuous_sin.tendsto 0).abs).comp hlog_ratio)
      have hcoef_err : Tendsto (fun k : ℕ ↦
          |‖x k - √t • z‖ / (n * (‖x k - √t • z‖ + 1)) - 1 / n|) atTop (𝓝 0) := by
        refine (tendsto_const_nhds.div_atTop
          (Tendsto.const_mul_atTop hn_pos (harg_top.atTop_add tendsto_const_nhds)) :
            Tendsto (fun k : ℕ ↦ 1 / (n * (‖x k - √t • z‖ + 1))) atTop (𝓝 0)).congr fun k ↦ ?_
        have hden : n * (‖x k - √t • z‖ + 1) ≠ 0 :=
          mul_ne_zero hn_pos.ne' (by linarith [norm_nonneg (x k - √t • z)])
        rw [show ‖x k - √t • z‖ / (n * (‖x k - √t • z‖ + 1)) - 1 / n =
            -(1 / (n * (‖x k - √t • z‖ + 1))) by field_simp [hn_pos.ne', hden]; ring,
          abs_neg, abs_of_pos (by positivity)]
      have hdiff_zero : Tendsto (fun k : ℕ ↦ |φ₀ ‖x k - √t • z‖ - L (x k)|) atTop (𝓝 0) := by
        refine squeeze_zero (fun _ ↦ abs_nonneg _) (fun k ↦ ?_)
          (by simpa only [add_zero, mul_zero] using
            hsin_err.add (hcoef_err.add ((tendsto_const_nhds (x := 1 / n)).mul hsin_err)))
        set θ := Real.log ‖x k‖
        set δ := Real.log ((‖x k - √t • z‖ + 1) / ‖x k‖)
        have hlog_eq : Real.log (‖x k - √t • z‖ + 1) = θ + δ := by
          have hx_pos : 0 < ‖x k‖ := lt_of_lt_of_le zero_lt_one (hx1 k)
          have hden_pos : 0 < (‖x k - √t • z‖ + 1) / ‖x k‖ := by positivity
          dsimp only [θ, δ]
          rw [← Real.log_mul hx_pos.ne' hden_pos.ne', mul_div_cancel₀ _ hx_pos.ne']
        obtain ⟨hsin_diff, hcos_diff⟩ := abs_sin_cos_add_sub_le θ δ
        set ck := ‖x k - √t • z‖ / (n * (‖x k - √t • z‖ + 1))
        have hcos_term : |ck * Real.cos (θ + δ) - (1 / n) * Real.cos θ| ≤
            |ck - 1 / n| + (1 / n) * (|Real.cos δ - 1| + |Real.sin δ|) := by
          rw [show ck * Real.cos (θ + δ) - (1 / n) * Real.cos θ =
            (ck - 1 / n) * Real.cos (θ + δ) + (1 / n) * (Real.cos (θ + δ) - Real.cos θ) by ring]
          have hsum := abs_add_le
            ((ck - 1 / n) * Real.cos (θ + δ)) ((1 / n) * (Real.cos (θ + δ) - Real.cos θ))
          rw [abs_mul, abs_mul, abs_of_nonneg (div_nonneg zero_le_one hn_pos.le)] at hsum
          exact hsum.trans (add_le_add
            (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _))
            (mul_le_mul_of_nonneg_left hcos_diff (div_nonneg zero_le_one hn_pos.le)))
        dsimp only [φ₀, L]; rw [spatialOscProfile_apply, hlog_eq]
        rw [show (Real.sin (θ + δ) + ck * Real.cos (θ + δ)) - (Real.sin θ + (1 / n) * Real.cos θ) =
          (Real.sin (θ + δ) - Real.sin θ) + (ck * Real.cos (θ + δ) - (1 / n) * Real.cos θ) by ring]
        exact (abs_add_le _ _).trans (add_le_add hsin_diff hcos_term)
      simpa only [mul_zero] using tendsto_const_nhds.mul hdiff_zero
  have hint_tend : Tendsto
      (fun k : ℕ ↦ ∫ z : E, TauCeti.heatKernel 1 z * |φ₀ ‖x k - √t • z‖ - L (x k)|)
      atTop (𝓝 0) := by
    rw [show (0 : ℝ) = ∫ _ : E, (0 : ℝ) by simp]
    refine MeasureTheory.tendsto_integral_of_dominated_convergence
      (fun z : E ↦ 4 * TauCeti.heatKernel 1 z) (fun k ↦ ?_)
      ((TauCeti.integrable_heatKernel (E := E) one_pos).const_mul 4) ?_
      (ae_of_all _ fun z ↦ hpt z)
    · exact ((contDiff_heatKernel (k := 0) 1).continuous.mul
        ((continuousOn_spatialOscProfile.comp_continuous
          (continuous_const.sub (continuous_const.smul continuous_id)).norm
          fun z ↦ norm_nonneg _).sub continuous_const).abs).aestronglyMeasurable
    · exact fun k ↦ ae_of_all _ fun z ↦ by
        have hk0 : 0 ≤ TauCeti.heatKernel 1 z := (TauCeti.heatKernel_pos one_pos z).le
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hk0, abs_of_nonneg (abs_nonneg _), mul_comm 4]
        exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (by
          linarith [abs_spatialOscProfile_le (E := E) (norm_nonneg (x k - √t • z)),
            hL_le (x k)])) hk0
  have hle0 : ε ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds hint_tend
    (Eventually.of_forall fun k ↦ (hx_eps k).trans (hbound k))
  linarith

/-- Cocompact spatial asymptotic corollary of `u_conv_x` on `E`. -/
theorem u_conv_x_cocompact {t : ℝ} (ht : 0 < t) :
    Tendsto
      (fun x : E ↦
        |TauCeti.heatCauchyPotential (radialInitialData E (spatialOscProfile E)) t x -
          (Real.sin (Real.log ‖x‖) +
            (1 / (Module.finrank ℝ E : ℝ)) * Real.cos (Real.log ‖x‖))|)
      (Filter.cocompact E) (𝓝 0) :=
  (u_conv_x ht).mono_left (tendsto_iff_comap.mp tendsto_norm_cocompact_atTop)

/-- Lower ball-average oscillation `oscP (radialInitialData E (spatialOscProfile E)) = -1`. -/
theorem oscP_spatialOscProfile :
    oscP (radialInitialData E (spatialOscProfile E)) = -1 := by
  rw [oscP_eq_of_eqOn_Ici (E := E) fun τ hτ ↦ originBallAverage_spatialOscProfile hτ]
  simpa using liminf_sin_cos_mul_log_add_one (m := 1) one_pos 1 0 0

/-- Upper ball-average oscillation `oscQ (radialInitialData E (spatialOscProfile E)) = 1`. -/
theorem oscQ_spatialOscProfile :
    oscQ (radialInitialData E (spatialOscProfile E)) = 1 := by
  rw [oscQ_eq_of_eqOn_Ici (E := E) fun τ hτ ↦ originBallAverage_spatialOscProfile hτ]
  simpa using limsup_sin_cos_mul_log_add_one (m := 1) one_pos 1 0 0

/-- **Remark 25 (`space_oscillation_exceeds_average`)**: for every fixed `t > 0`, the spatial
liminf and limsup of `u(t, x)` as `‖x‖ → ∞` for `radialInitialData E (spatialOscProfile E)` equal
`∓√(1 + 1 / (finrank ℝ E)^2)`, matching `oscR`/`oscS` of `spatialOscProfile E` and strictly
exceeding the origin ball-average oscillation bounds `oscP = -1` and `oscQ = 1`. -/
theorem space_oscillation_exceeds_average {t : ℝ} (ht : 0 < t) :
    let φ := radialInitialData E (spatialOscProfile E)
    let n : ℝ := (Module.finrank ℝ E : ℝ)
    Filter.liminf (fun x : E ↦ TauCeti.heatCauchyPotential φ t x)
        (Filter.comap norm Filter.atTop) = -√(1 + 1 / n ^ 2) ∧
      oscR (spatialOscProfile E) = -√(1 + 1 / n ^ 2) ∧ -√(1 + 1 / n ^ 2) < -1 ∧ oscP φ = -1 ∧
      Filter.limsup (fun x : E ↦ TauCeti.heatCauchyPotential φ t x)
        (Filter.comap norm Filter.atTop) = √(1 + 1 / n ^ 2) ∧
      oscS (spatialOscProfile E) = √(1 + 1 / n ^ 2) ∧ 1 < √(1 + 1 / n ^ 2) ∧ oscQ φ = 1 := by
  intro φ n
  have hn_pos : 0 < n := Nat.cast_pos.mpr Module.finrank_pos
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  let e : E := ‖v‖⁻¹ • v
  have he : ‖e‖ = 1 := by simp [e, norm_smul, norm_ne_zero_iff.mpr hv]
  let l : Filter E := Filter.comap norm Filter.atTop
  have hl_neBot : l.NeBot := (tendsto_comap_iff.mpr (tendsto_id.congr' (by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
    simp [norm_smul, he, abs_of_nonneg hr])) : Tendsto (fun r : ℝ ↦ r • e) atTop l).neBot
  let L : E → ℝ := fun x ↦ Real.sin (Real.log ‖x‖) + (1 / n) * Real.cos (Real.log ‖x‖)
  let R : ℝ := √(1 + 1 / n ^ 2)
  have hL_bdd : ∃ M : ℝ, ∀ᶠ x in l, |L x| ≤ M :=
    ⟨R, Eventually.of_forall fun x ↦ abs_sin_cos_spatial_le (Real.log ‖x‖)⟩
  let g : ℝ → ℝ := fun θ ↦ 1 * Real.sin θ + (1 / n) * Real.cos θ + 0
  have hgK : IsCompact (g '' Set.Icc 0 (2 * Real.pi)) :=
    isCompact_Icc.image_of_continuousOn (by dsimp only [g]; fun_prop : Continuous g).continuousOn
  have hg_ne : (g '' Set.Icc 0 (2 * Real.pi)).Nonempty :=
    (Set.nonempty_Icc.mpr Real.two_pi_pos.le).image g
  have hL_liminf : Filter.liminf L l = -R := by
    refine le_antisymm ?_
      (Filter.le_liminf_of_le (isCoboundedUnder_ge_of_eventually_abs_le hL_bdd)
        (Eventually.of_forall fun x ↦ (abs_le.mp (abs_sin_cos_spatial_le (Real.log ‖x‖))).1))
    obtain ⟨θ₀, _, hθ₀_eq⟩ := hgK.sInf_mem hg_ne
    have h1 := hθ₀_eq.trans (sInf_sin_cos_Icc 1 (1 / n) 0)
    dsimp only [g] at h1; rw [one_mul, add_zero, zero_sub, one_pow, one_div_pow] at h1
    obtain ⟨x_seq, hx_seq, hval⟩ := exists_tendsto_comap_norm_sin_cos_eq e he ⟨θ₀, h1⟩
    by_contra! hlt
    obtain ⟨k, hk⟩ := (hx_seq.eventually (eventually_lt_of_lt_liminf hlt
      (isBoundedUnder_ge_of_eventually_abs_le hL_bdd))).exists
    exact lt_irrefl (-R) (by simpa only [L, hval k] using hk)
  have hL_limsup : Filter.limsup L l = R := by
    refine le_antisymm
      (Filter.limsup_le_of_le (isCoboundedUnder_le_of_eventually_abs_le hL_bdd)
        (Eventually.of_forall fun x ↦ (abs_le.mp (abs_sin_cos_spatial_le (Real.log ‖x‖))).2)) ?_
    obtain ⟨θ₀, _, hθ₀_eq⟩ := hgK.sSup_mem hg_ne
    have h1 := hθ₀_eq.trans (sSup_sin_cos_Icc 1 (1 / n) 0)
    dsimp only [g] at h1; rw [one_mul, add_zero, zero_add, one_pow, one_div_pow] at h1
    obtain ⟨x_seq, hx_seq, hval⟩ := exists_tendsto_comap_norm_sin_cos_eq e he ⟨θ₀, h1⟩
    by_contra! hlt
    obtain ⟨k, hk⟩ := (hx_seq.eventually (eventually_lt_of_limsup_lt hlt
      (isBoundedUnder_le_of_eventually_abs_le hL_bdd))).exists
    exact lt_irrefl R (by simpa only [L, hval k] using hk)
  have h1_lt : 1 < R := Real.lt_sqrt_of_sq_lt (by
    have hsq : 0 < 1 / n ^ 2 := by positivity
    linarith [show (1 : ℝ) ^ 2 = 1 by norm_num])
  refine ⟨?_, oscR_spatialOscProfile, by linarith, oscP_spatialOscProfile,
    ?_, oscS_spatialOscProfile, h1_lt, oscQ_spatialOscProfile⟩
  · rw [liminf_eq_of_tendsto_abs_sub_zero (u_conv_x ht) hL_bdd, hL_liminf]
  · rw [limsup_eq_of_tendsto_abs_sub_zero (u_conv_x ht) hL_bdd, hL_limsup]

end Section32

/-! ### Concrete intended-domain non-vacuity witnesses -/

section ConcreteWitnesses

/-- Concrete closed-context witness for `lem_not` on `EuclideanSpace ℝ (Fin 3)`. -/
theorem lem_not_euclideanSpace_fin_three :
    let E3 := EuclideanSpace ℝ (Fin 3)
    ∃ φ₀ : ℝ → ℝ, ContinuousOn φ₀ (Set.Ici 0) ∧ MemLp φ₀ ⊤ (volume.restrict (Set.Ici 0)) ∧
      Continuous (radialInitialData E3 φ₀) ∧ MemLp (radialInitialData E3 φ₀) ⊤ volume ∧
      oscP (radialInitialData E3 φ₀) < oscAlpha (radialInitialData E3 φ₀) ∧
      oscAlpha (radialInitialData E3 φ₀) < oscBeta (radialInitialData E3 φ₀) ∧
      oscBeta (radialInitialData E3 φ₀) < oscQ (radialInitialData E3 φ₀) ∧
      oscP (radialInitialData E3 φ₀) + oscQ (radialInitialData E3 φ₀) ≠
        oscAlpha (radialInitialData E3 φ₀) + oscBeta (radialInitialData E3 φ₀) :=
  lem_not

/-- Concrete closed-context witness for `lem_not` on `EuclideanSpace ℝ (Fin 1)`. -/
theorem lem_not_euclideanSpace_fin_one :
    let E1 := EuclideanSpace ℝ (Fin 1)
    ∃ φ₀ : ℝ → ℝ, ContinuousOn φ₀ (Set.Ici 0) ∧ MemLp φ₀ ⊤ (volume.restrict (Set.Ici 0)) ∧
      Continuous (radialInitialData E1 φ₀) ∧ MemLp (radialInitialData E1 φ₀) ⊤ volume ∧
      oscP (radialInitialData E1 φ₀) < oscAlpha (radialInitialData E1 φ₀) ∧
      oscAlpha (radialInitialData E1 φ₀) < oscBeta (radialInitialData E1 φ₀) ∧
      oscBeta (radialInitialData E1 φ₀) < oscQ (radialInitialData E1 φ₀) ∧
      oscP (radialInitialData E1 φ₀) + oscQ (radialInitialData E1 φ₀) ≠
        oscAlpha (radialInitialData E1 φ₀) + oscBeta (radialInitialData E1 φ₀) :=
  lem_not

/-- Concrete closed-context witness for `u_conv_x` at `t = 1` on `EuclideanSpace ℝ (Fin 3)`. -/
theorem u_conv_x_euclideanSpace_fin_three :
    let E3 := EuclideanSpace ℝ (Fin 3)
    Tendsto (fun x : E3 ↦
      |TauCeti.heatCauchyPotential (radialInitialData E3 (spatialOscProfile E3)) 1 x -
        (Real.sin (Real.log ‖x‖) + (1 / 3 : ℝ) * Real.cos (Real.log ‖x‖))|)
      (Filter.comap norm Filter.atTop) (𝓝 0) := by
  simpa [finrank_euclideanSpace_fin] using u_conv_x (E := EuclideanSpace ℝ (Fin 3)) one_pos

/-- Concrete closed-context witness for `u_conv_x` at `t = 1` on `EuclideanSpace ℝ (Fin 1)`. -/
theorem u_conv_x_euclideanSpace_fin_one :
    let E1 := EuclideanSpace ℝ (Fin 1)
    Tendsto (fun x : E1 ↦
      |TauCeti.heatCauchyPotential (radialInitialData E1 (spatialOscProfile E1)) 1 x -
        (Real.sin (Real.log ‖x‖) + Real.cos (Real.log ‖x‖))|)
      (Filter.comap norm Filter.atTop) (𝓝 0) := by
  simpa [finrank_euclideanSpace_fin] using u_conv_x (E := EuclideanSpace ℝ (Fin 1)) one_pos

/-- Concrete closed-context witness for `space_oscillation_exceeds_average` at `t = 1` on
`EuclideanSpace ℝ (Fin 3)` (`∓√(10 / 9)` strictly beyond `oscP = -1` and `oscQ = 1`). -/
theorem space_oscillation_exceeds_average_euclideanSpace_fin_three :
    let E3 := EuclideanSpace ℝ (Fin 3)
    let φ := radialInitialData E3 (spatialOscProfile E3)
    Filter.liminf (fun x : E3 ↦ TauCeti.heatCauchyPotential φ 1 x)
        (Filter.comap norm Filter.atTop) = -√(10 / 9) ∧
      oscR (spatialOscProfile E3) = -√(10 / 9) ∧ -√(10 / 9) < -1 ∧ oscP φ = -1 ∧
      Filter.limsup (fun x : E3 ↦ TauCeti.heatCauchyPotential φ 1 x)
        (Filter.comap norm Filter.atTop) = √(10 / 9) ∧
      oscS (spatialOscProfile E3) = √(10 / 9) ∧ 1 < √(10 / 9) ∧ oscQ φ = 1 := by
  have h := space_oscillation_exceeds_average (E := EuclideanSpace ℝ (Fin 3)) one_pos
  dsimp only at h; simp only [finrank_euclideanSpace_fin] at h
  exact (show (1 : ℝ) + 1 / ((3 : ℕ) : ℝ) ^ 2 = 10 / 9 by norm_num) ▸ h

/-- Concrete closed-context witness for `space_oscillation_exceeds_average` at `t = 1` on
`EuclideanSpace ℝ (Fin 1)` (`∓√2` strictly beyond `oscP = -1` and `oscQ = 1`). -/
theorem space_oscillation_exceeds_average_euclideanSpace_fin_one :
    let E1 := EuclideanSpace ℝ (Fin 1)
    let φ := radialInitialData E1 (spatialOscProfile E1)
    Filter.liminf (fun x : E1 ↦ TauCeti.heatCauchyPotential φ 1 x)
        (Filter.comap norm Filter.atTop) = -√2 ∧
      oscR (spatialOscProfile E1) = -√2 ∧ -√2 < -1 ∧ oscP φ = -1 ∧
      Filter.limsup (fun x : E1 ↦ TauCeti.heatCauchyPotential φ 1 x)
        (Filter.comap norm Filter.atTop) = √2 ∧
      oscS (spatialOscProfile E1) = √2 ∧ 1 < √2 ∧ oscQ φ = 1 := by
  have h := space_oscillation_exceeds_average (E := EuclideanSpace ℝ (Fin 1)) one_pos
  dsimp only at h; simp only [finrank_euclideanSpace_fin] at h
  exact (show (1 : ℝ) + 1 / ((1 : ℕ) : ℝ) ^ 2 = 2 by norm_num) ▸ h

end ConcreteWitnesses

end Papers.arxiv_2103_06448

end

end
