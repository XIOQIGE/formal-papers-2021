module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James David Nixon, "A Family of Bounded and
   Analytic Hyper-Operators", arXiv:2106.03935, https://arxiv.org/abs/2106.03935. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.CircleIntegral

import PaperLib.Analysis.SpecialFunctions.VerticalStirling
import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Basic

/-!
# Simple-Pole Residues and Reflection Estimates for `Gamma` (`arXiv:2106.03935v1`)

This module formalizes the simple-pole residue formulas, half-integer vertical recurrence
quotients, and Euler reflection estimates for `Complex.Gamma` used in the contour-shifting proof of
Ramanujan's Master Theorem in Section 2 of James David Nixon, *A Family of Bounded and Analytic
Hyper-Operators* (`arXiv:2106.03935v1`).

## Main declarations

* `Gamma_add_nat_eq_prod_mul_Gamma`: shifted recurrence
  $\Gamma(s + m) = \bigl(\prod_{k=0}^{m-1} (s + k)\bigr) \Gamma(s)$ away from poles.
* `tendsto_add_natCast_mul_Gamma`: simple-pole residue limit
  $\lim_{s \to -n} (s + n)\Gamma(s) = (-1)^n / n!$.
* `circleIntegral_Gamma_mul_eq_of_differentiableOn`, `eventually_circleIntegral_Gamma_mul_eq`,
  `tendsto_circleIntegral_Gamma_mul_sub_neg_nat`: exact small-circle Cauchy residue identities for
  $(2\pi i)^{-1} \oint_{C(-n, r)} \Gamma(s) G(s)\,ds$.
* `Gamma_neg_half_int_div_Gamma_half`, `norm_Gamma_neg_half_int_div_Gamma_half_le`: exact
  half-integer vertical quotient formula and uniform $2 / N!$ decay bound for
  $\Gamma(-(N + 1/2) + i\tau) / \Gamma(1/2 + i\tau)$.
* `exists_norm_Gamma_neg_half_int_le`: uniform reflection–Stirling bound
  $\|\Gamma(-(N + 1/2) + i\tau)\| \le C e^N (N + 1)^{-(N + 1)} e^{-\pi |\tau| / 2}$.
* `norm_Gamma_mul_Gamma_add_one_away_real`: away-from-real reflection bound
  $\|\Gamma(-z)\Gamma(z + 1)\| \le 4\pi e^{-\pi |\mathrm{Im}(z)|}$ for $|\mathrm{Im}(z)| \ge 1$.

## Source correspondence

* `arXiv:2106.03935v1`, Section 2 (`\label{thmRAM}`, `main.tex` lines 195–247, residue and
  contour-shift estimates for Ramanujan's Master Theorem).
-/

public section

namespace Papers.arxiv_2106_03935

open Filter Set Topology
open scoped Real

/-! ### 1. Gamma shifted recurrence and simple-pole residue formulas -/

/-- Shifted factorial recurrence for `Complex.Gamma`:
`Gamma (s + m) = (∏ k ∈ range m, (s + k)) * Gamma s` whenever `s + k ≠ 0` for all `k < m`. -/
theorem Gamma_add_nat_eq_prod_mul_Gamma (m : ℕ) {s : ℂ}
    (hs : ∀ k < m, s + (k : ℂ) ≠ 0) :
    Complex.Gamma (s + (m : ℂ)) =
      (∏ k ∈ Finset.range m, (s + (k : ℂ))) * Complex.Gamma s := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hsm : s + (m : ℂ) ≠ 0 := hs m (Nat.lt_succ_self m)
    have hprev : ∀ k < m, s + (k : ℂ) ≠ 0 := fun k hk ↦ hs k (Nat.lt_succ_of_lt hk)
    rw [Nat.cast_succ, ← add_assoc, Complex.Gamma_add_one (s + (m : ℂ)) hsm,
      ih hprev, Finset.prod_range_succ]
    ring

private lemma prod_neg_natCast_add_range (n : ℕ) :
    (∏ k ∈ Finset.range n, (-(n : ℂ) + (k : ℂ))) = (-1 : ℂ) ^ n * (n.factorial : ℂ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ']
    have hshift : (∏ k ∈ Finset.range n, (-((n + 1 : ℕ) : ℂ) + ((k + 1 : ℕ) : ℂ))) =
        ∏ k ∈ Finset.range n, (-(n : ℂ) + (k : ℂ)) := by
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      push_cast
      ring
    rw [hshift, ih, Nat.factorial_succ]
    push_cast
    ring

private noncomputable def gammaPoleFactor (n : ℕ) (s : ℂ) : ℂ :=
  Complex.Gamma (s + ((n + 1 : ℕ) : ℂ)) / ∏ k ∈ Finset.range n, (s + (k : ℂ))

private lemma gammaPoleFactor_neg_natCast (n : ℕ) :
    gammaPoleFactor n (-(n : ℂ)) = (-1 : ℂ) ^ n / (n.factorial : ℂ) := by
  have htop : -(n : ℂ) + ((n + 1 : ℕ) : ℂ) = 1 := by
    push_cast
    ring
  have hfac : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hsign : (-1 : ℂ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  have hsq : (-1 : ℂ) ^ n * (-1 : ℂ) ^ n = 1 := by
    rw [← mul_pow]
    norm_num
  rw [gammaPoleFactor, htop, Complex.Gamma_one, prod_neg_natCast_add_range,
    div_eq_div_iff (mul_ne_zero hsign hfac) hfac]
  linear_combination -(n.factorial : ℂ) * hsq

private lemma add_natCast_ne_zero_of_mem_ball_neg_nat (n : ℕ) {s : ℂ}
    (hs : s ∈ Metric.ball (-(n : ℂ)) 1) {k : ℕ} (hk : k < n) :
    s + (k : ℂ) ≠ 0 := by
  intro hzero
  have hdist : ‖s + (n : ℂ)‖ < 1 := by
    simpa [Metric.mem_ball, dist_eq_norm, sub_neg_eq_add] using hs
  have heq : s + (n : ℂ) = ((n : ℂ) - (k : ℂ)) := by linear_combination hzero
  rw [heq, ← Nat.cast_sub hk.le, Complex.norm_natCast] at hdist
  have hge : (1 : ℝ) ≤ ((n - k : ℕ) : ℝ) := by
    exact_mod_cast Nat.sub_pos_of_lt hk
  linarith

private lemma differentiableOn_gammaPoleFactor (n : ℕ) :
    DifferentiableOn ℂ (gammaPoleFactor n) (Metric.ball (-(n : ℂ)) 1) := by
  intro s hs
  refine DifferentiableAt.differentiableWithinAt ?_
  have hre : 0 < (s + ((n + 1 : ℕ) : ℂ)).re := by
    have hdist : ‖s + (n : ℂ)‖ < 1 := by
      simpa [Metric.mem_ball, dist_eq_norm, sub_neg_eq_add] using hs
    have habs : |(s + (n : ℂ)).re| < 1 := (Complex.abs_re_le_norm _).trans_lt hdist
    have hlo := (abs_lt.mp habs).1
    have hre_eq : (s + ((n + 1 : ℕ) : ℂ)).re = (s + (n : ℂ)).re + 1 := by
      push_cast
      simp [add_assoc]
    linarith
  have hnum : DifferentiableAt ℂ (fun z : ℂ ↦ Complex.Gamma (z + ((n + 1 : ℕ) : ℂ))) s :=
    (Complex.hasDerivAt_Gamma_of_re_pos hre).differentiableAt.comp s
      (differentiableAt_id.add (differentiableAt_const _))
  have hden : DifferentiableAt ℂ (fun z : ℂ ↦ ∏ k ∈ Finset.range n, (z + (k : ℂ))) s := by
    fun_prop
  have hden_ne : (∏ k ∈ Finset.range n, (s + (k : ℂ))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k hk ↦
      add_natCast_ne_zero_of_mem_ball_neg_nat n hs (Finset.mem_range.mp hk)
  exact hnum.div hden hden_ne

private lemma add_natCast_mul_Gamma_eq_gammaPoleFactor (n : ℕ) {s : ℂ}
    (hs : s ∈ Metric.ball (-(n : ℂ)) 1) (hne : s ≠ -(n : ℂ)) :
    (s + (n : ℂ)) * Complex.Gamma s = gammaPoleFactor n s := by
  have hsn : s + (n : ℂ) ≠ 0 := by
    intro h0
    apply hne
    linear_combination h0
  have hall : ∀ k < n + 1, s + (k : ℂ) ≠ 0 := by
    intro k hk
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hk) with hlt | rfl
    · exact add_natCast_ne_zero_of_mem_ball_neg_nat n hs hlt
    · exact hsn
  have hrec := Gamma_add_nat_eq_prod_mul_Gamma (n + 1) hall
  rw [Finset.prod_range_succ] at hrec
  have hprod_ne : (∏ k ∈ Finset.range n, (s + (k : ℂ))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k hk ↦
      add_natCast_ne_zero_of_mem_ball_neg_nat n hs (Finset.mem_range.mp hk)
  rw [gammaPoleFactor, eq_div_iff hprod_ne, hrec]
  ring

/-- Simple-pole residue of `Complex.Gamma` at `-n` (`n : ℕ`):
`(s + n) * Gamma s → (-1) ^ n / n!` as `s → -n` (`s ≠ -n`). -/
theorem tendsto_add_natCast_mul_Gamma (n : ℕ) :
    Filter.Tendsto (fun s : ℂ ↦ (s + (n : ℂ)) * Complex.Gamma s)
      (𝓝[≠] (-(n : ℂ))) (𝓝 ((-1 : ℂ) ^ n / (n.factorial : ℂ))) := by
  have hcont : ContinuousAt (gammaPoleFactor n) (-(n : ℂ)) :=
    ((differentiableOn_gammaPoleFactor n).differentiableAt
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self one_pos))).continuousAt
  rw [← gammaPoleFactor_neg_natCast n]
  refine (hcont.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards
    [nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self one_pos)),
      self_mem_nhdsWithin] with s hs hne
  exact (add_natCast_mul_Gamma_eq_gammaPoleFactor n hs hne).symm

/-- Exact Cauchy residue formula for `Gamma s * G s` on any circle `C(-n, r)` of radius
`0 < r < 1` on whose closed disc `G` is holomorphic. -/
theorem circleIntegral_Gamma_mul_eq_of_differentiableOn (n : ℕ) {G : ℂ → ℂ} {r : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1)
    (hG : DifferentiableOn ℂ G (Metric.closedBall (-(n : ℂ)) r)) :
    (2 * Real.pi * Complex.I)⁻¹ * (∮ s in C(-(n : ℂ), r), Complex.Gamma s * G s) =
      (-1 : ℂ) ^ n / (n.factorial : ℂ) * G (-(n : ℂ)) := by
  let F : ℂ → ℂ := fun s ↦ gammaPoleFactor n s * G s
  have hF_diff : DifferentiableOn ℂ F (Metric.closedBall (-(n : ℂ)) r) :=
    ((differentiableOn_gammaPoleFactor n).mono (Metric.closedBall_subset_ball hr1)).mul hG
  have hcongr : Set.EqOn (fun s ↦ Complex.Gamma s * G s)
      (fun s ↦ (s - -(n : ℂ))⁻¹ • F s) (Metric.sphere (-(n : ℂ)) r) := by
    intro s hs
    have hs_ball : s ∈ Metric.ball (-(n : ℂ)) 1 := by
      rw [Metric.mem_ball]
      rw [Metric.mem_sphere] at hs
      linarith
    have hs_ne : s ≠ -(n : ℂ) := by
      intro h
      rw [h, Metric.mem_sphere, dist_self] at hs
      linarith
    have hsub_ne : s - -(n : ℂ) ≠ 0 := sub_ne_zero.mpr hs_ne
    have hpole := add_natCast_mul_Gamma_eq_gammaPoleFactor n hs_ball hs_ne
    rw [← sub_neg_eq_add] at hpole
    dsimp only [F]
    rw [smul_eq_mul, ← hpole]
    field_simp [hsub_ne]
  rw [circleIntegral.integral_congr hr0.le hcongr,
    hF_diff.circleIntegral_sub_inv_smul (Metric.mem_ball_self hr0), smul_eq_mul]
  have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  dsimp only [F]
  rw [← mul_assoc, inv_mul_cancel₀ h2piI, one_mul, gammaPoleFactor_neg_natCast]

/-- For every `n : ℕ` and `G : ℂ → ℂ` analytic at `-n`, the small-circle integral
`(2 * π * I)⁻¹ * ∮ s in C(-n, r), Gamma s * G s` equals `((-1) ^ n / n!) * G (-n)` for all
sufficiently small `r > 0`. -/
theorem eventually_circleIntegral_Gamma_mul_eq (n : ℕ) {G : ℂ → ℂ}
    (hG : AnalyticAt ℂ G (-(n : ℂ))) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ),
      (2 * Real.pi * Complex.I)⁻¹ * (∮ s in C(-(n : ℂ), r), Complex.Gamma s * G s) =
        (-1 : ℂ) ^ n / (n.factorial : ℂ) * G (-(n : ℂ)) := by
  obtain ⟨R, hR0, hGd⟩ := Metric.eventually_nhds_iff_ball.mp
    (Complex.analyticAt_iff_eventually_differentiableAt.mp hG)
  filter_upwards [Ioo_mem_nhdsGT (lt_min one_pos hR0)] with r hr
  have hr0 : 0 < r := hr.1
  have hr1 : r < 1 := hr.2.trans_le (min_le_left _ _)
  have hrR : r < R := hr.2.trans_le (min_le_right _ _)
  refine circleIntegral_Gamma_mul_eq_of_differentiableOn n hr0 hr1 (fun z hz ↦ ?_)
  exact (hGd z (Metric.closedBall_subset_ball hrR hz)).differentiableWithinAt

/-- Small-radius residue limit for `Gamma s * G s` around the pole `-n` (`n : ℕ`) when `G` is
analytic at `-n`. -/
theorem tendsto_circleIntegral_Gamma_mul_sub_neg_nat (n : ℕ) {G : ℂ → ℂ}
    (hG : AnalyticAt ℂ G (-(n : ℂ))) :
    Filter.Tendsto
      (fun r : ℝ ↦ (2 * Real.pi * Complex.I)⁻¹ * ∮ s in C(-(n : ℂ), r), Complex.Gamma s * G s)
      (𝓝[>] (0 : ℝ)) (𝓝 ((-1 : ℂ) ^ n / (n.factorial : ℂ) * G (-(n : ℂ)))) :=
  tendsto_const_nhds.congr'
    ((eventually_circleIntegral_Gamma_mul_eq n hG).mono fun _ hr ↦ hr.symm)

/-! ### 2. Half-integer vertical Gamma quotients and Euler reflection bounds -/

/-- Exact recurrence quotient for `Gamma` on half-integer vertical lines:
`Gamma (-(N + 1 / 2) + τ * I) / Gamma (1 / 2 + τ * I) =
  (-1) ^ (N + 1) / ∏ k ∈ range (N + 1), ((k + 1 / 2) - τ * I)`. -/
theorem Gamma_neg_half_int_div_Gamma_half (N : ℕ) (τ : ℝ) :
    Complex.Gamma (-((N : ℂ) + 1 / 2) + (τ : ℂ) * Complex.I) /
      Complex.Gamma ((1 / 2 : ℂ) + (τ : ℂ) * Complex.I) =
      (-1 : ℂ) ^ (N + 1) /
        ∏ k ∈ Finset.range (N + 1), (((k : ℂ) + 1 / 2) - (τ : ℂ) * Complex.I) := by
  set s : ℂ := -((N : ℂ) + 1 / 2) + (τ : ℂ) * Complex.I
  have hall : ∀ k < N + 1, s + (k : ℂ) ≠ 0 := by
    intro k hk hzero
    have hre := congrArg Complex.re hzero
    simp only [s, Complex.add_re, Complex.neg_re, Complex.natCast_re, one_div, Complex.inv_re,
      Complex.re_ofNat, Complex.normSq_ofNat, Complex.mul_re, Complex.ofReal_re, Complex.I_re,
      mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, Complex.zero_re] at hre
    have hkle : (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp hk
    norm_num at hre
    linarith
  have hrec := Gamma_add_nat_eq_prod_mul_Gamma (N + 1) hall
  have hshift : s + ((N + 1 : ℕ) : ℂ) = (1 / 2 : ℂ) + (τ : ℂ) * Complex.I := by
    dsimp only [s]
    push_cast
    ring
  rw [hshift] at hrec
  have hprod : (∏ k ∈ Finset.range (N + 1), (s + (k : ℂ))) =
      (-1 : ℂ) ^ (N + 1) *
        ∏ k ∈ Finset.range (N + 1), (((k : ℂ) + 1 / 2) - (τ : ℂ) * Complex.I) := by
    rw [← Finset.prod_range_reflect (fun k ↦ s + (k : ℂ)) (N + 1)]
    have href : (∏ k ∈ Finset.range (N + 1), (s + ((N + 1 - 1 - k : ℕ) : ℂ))) =
        ∏ k ∈ Finset.range (N + 1), ((-1 : ℂ) * (((k : ℂ) + 1 / 2) - (τ : ℂ) * Complex.I)) := by
      refine Finset.prod_congr rfl fun k hk ↦ ?_
      have hkle : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [show N + 1 - 1 - k = N - k by omega, Nat.cast_sub hkle]
      dsimp only [s]
      ring
    rw [href, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
  have hghalf : Complex.Gamma ((1 / 2 : ℂ) + (τ : ℂ) * Complex.I) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simp)
  have hp_ne : (∏ k ∈ Finset.range (N + 1), (((k : ℂ) + 1 / 2) - (τ : ℂ) * Complex.I)) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun k _ h0 ↦ ?_
    have hre := congrArg Complex.re h0
    simp only [Complex.sub_re, Complex.add_re, Complex.natCast_re, one_div, Complex.inv_re,
      Complex.re_ofNat, Complex.normSq_ofNat, Complex.mul_re, Complex.ofReal_re, Complex.I_re,
      mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, Complex.zero_re] at hre
    have hknn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    norm_num at hre
    linarith
  have hsq : (-1 : ℂ) ^ (N + 1) * (-1 : ℂ) ^ (N + 1) = 1 := by
    rw [← mul_pow]
    norm_num
  rw [div_eq_div_iff hghalf hp_ne, hrec, hprod]
  linear_combination
    -(∏ k ∈ Finset.range (N + 1), (((k : ℂ) + 1 / 2) - (τ : ℂ) * Complex.I)) *
      Complex.Gamma s * hsq

private lemma half_factorial_le_prod_norm_half_sub_mul_I (N : ℕ) (τ : ℝ) :
    (N.factorial : ℝ) / 2 ≤
      ∏ k ∈ Finset.range (N + 1), ‖((k : ℂ) + 1 / 2) - (τ : ℂ) * Complex.I‖ := by
  induction N with
  | zero =>
    simp only [Nat.factorial_zero, Nat.cast_one, zero_add, Finset.range_one,
      Finset.prod_singleton, Nat.cast_zero]
    have hre : (((1 / 2 : ℂ) - (τ : ℂ) * Complex.I)).re = 1 / 2 := by simp
    have h := Complex.abs_re_le_norm ((1 / 2 : ℂ) - (τ : ℂ) * Complex.I)
    rwa [hre, abs_of_pos (by norm_num)] at h
  | succ N ih =>
    rw [Finset.prod_range_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hterm : ((N : ℝ) + 1) ≤ ‖(((N + 1 : ℕ) : ℂ) + 1 / 2) - (τ : ℂ) * Complex.I‖ := by
      have hre : ((((N + 1 : ℕ) : ℂ) + 1 / 2) - (τ : ℂ) * Complex.I).re =
          (N : ℝ) + 1 + 1 / 2 := by
        push_cast
        simp
      have h := Complex.abs_re_le_norm ((((N + 1 : ℕ) : ℂ) + 1 / 2) - (τ : ℂ) * Complex.I)
      rw [hre, abs_of_pos (by positivity)] at h
      linarith
    calc ((N : ℝ) + 1) * (N.factorial : ℝ) / 2
        = ((N.factorial : ℝ) / 2) * ((N : ℝ) + 1) := by ring
      _ ≤ (∏ k ∈ Finset.range (N + 1), ‖((k : ℂ) + 1 / 2) - (τ : ℂ) * Complex.I‖) *
            ‖(((N + 1 : ℕ) : ℂ) + 1 / 2) - (τ : ℂ) * Complex.I‖ :=
          mul_le_mul ih hterm (by positivity) (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)

/-- Uniform factorial decay of the half-integer vertical Gamma quotient:
`‖Gamma (-(N + 1 / 2) + τ * I) / Gamma (1 / 2 + τ * I)‖ ≤ 2 / N!` for all `N : ℕ` and `τ : ℝ`. -/
theorem norm_Gamma_neg_half_int_div_Gamma_half_le (N : ℕ) (τ : ℝ) :
    ‖Complex.Gamma (-((N : ℂ) + 1 / 2) + (τ : ℂ) * Complex.I) /
      Complex.Gamma ((1 / 2 : ℂ) + (τ : ℂ) * Complex.I)‖ ≤
      2 / (N.factorial : ℝ) := by
  rw [Gamma_neg_half_int_div_Gamma_half, norm_div, norm_pow, norm_neg, norm_one, one_pow,
    norm_prod]
  have hfac_pos : (0 : ℝ) < (N.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos N
  have hlo := half_factorial_le_prod_norm_half_sub_mul_I N τ
  calc 1 / ∏ k ∈ Finset.range (N + 1), ‖((k : ℂ) + 1 / 2) - (τ : ℂ) * Complex.I‖
      ≤ 1 / ((N.factorial : ℝ) / 2) :=
        div_le_div_of_nonneg_left zero_le_one (half_pos hfac_pos) hlo
    _ = 2 / (N.factorial : ℝ) := by ring

private lemma norm_sin_sub_natCast_mul_pi (z : ℂ) (N : ℕ) :
    ‖Complex.sin (z - (N : ℂ) * Real.pi)‖ = ‖Complex.sin z‖ := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hrew : z - ((N + 1 : ℕ) : ℂ) * Real.pi = (z - (N : ℂ) * Real.pi) - Real.pi := by
      push_cast
      ring
    rw [hrew, Complex.sin_sub_pi, norm_neg, ih]

private lemma norm_sin_pi_mul_neg_half_int (N : ℕ) (τ : ℝ) :
    ‖Complex.sin ((Real.pi : ℂ) * (-((N : ℂ) + 1 / 2) + (τ : ℂ) * Complex.I))‖ =
      Real.cosh (Real.pi * τ) := by
  have hrew : (Real.pi : ℂ) * (-((N : ℂ) + 1 / 2) + (τ : ℂ) * Complex.I) =
      (((Real.pi * τ : ℝ) : ℂ) * Complex.I - (Real.pi : ℂ) / 2) - (N : ℂ) * Real.pi := by
    push_cast
    ring
  have hsub : ((Real.pi * τ : ℝ) : ℂ) * Complex.I - (Real.pi : ℂ) / 2 =
      -((Real.pi : ℂ) / 2 - ((Real.pi * τ : ℝ) : ℂ) * Complex.I) := by ring
  rw [hrew, norm_sin_sub_natCast_mul_pi, hsub, Complex.sin_neg, norm_neg,
    Complex.sin_pi_div_two_sub, Complex.cos_mul_I, ← Complex.ofReal_cosh, Complex.norm_real,
    Real.norm_of_nonneg (Real.cosh_pos _).le]

/-- Uniform Stirling–reflection bound on half-integer vertical lines in the left half-plane:
there exists `C > 0` such that for all `N : ℕ` and `τ : ℝ`,
`‖Gamma (-(N + 1 / 2) + τ * I)‖ ≤ C * exp N / (N + 1) ^ (N + 1) * exp (-π * |τ| / 2)`. -/
theorem exists_norm_Gamma_neg_half_int_le :
    ∃ C > 0, ∀ (N : ℕ) (τ : ℝ),
      ‖Complex.Gamma (-((N : ℂ) + 1 / 2) + (τ : ℂ) * Complex.I)‖ ≤
        C * Real.exp N / ((N + 1 : ℝ) ^ (N + 1)) * Real.exp (-Real.pi * |τ| / 2) := by
  have hcos_pos : 0 < 1 - Real.cos (Real.pi / 4) := by
    rw [Real.cos_pi_div_four]
    have hsq2 : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' two_pos]; norm_num
    linarith
  set K₀ : ℝ := 2 / (1 - Real.cos (Real.pi / 4)) ^ 3
  set c₀ : ℝ := Real.exp (-3 / 2 + Real.log (2 * Real.pi) / 2 - K₀)
  have hc₀ : 0 < c₀ := Real.exp_pos _
  refine ⟨2 * Real.pi / c₀, by positivity, fun N τ ↦ ?_⟩
  set s : ℂ := -((N : ℂ) + 1 / 2) + (τ : ℂ) * Complex.I
  set a : ℝ := (N : ℝ) + 3 / 2
  set u : ℂ := (a : ℂ) + ((|τ| : ℝ) : ℂ) * Complex.I
  have h1s : 1 - s = (a : ℂ) - (τ : ℂ) * Complex.I := by
    dsimp only [s, a]
    push_cast
    ring
  have hrefl : ‖Complex.Gamma s‖ * ‖Complex.Gamma u‖ =
      Real.pi / Real.cosh (Real.pi * τ) := by
    have hmul := congrArg norm (Complex.Gamma_mul_Gamma_one_sub s)
    rw [norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
      norm_sin_pi_mul_neg_half_int, h1s, Complex.norm_Gamma_sub_mul_I,
      ← Complex.norm_Gamma_add_abs_mul_I] at hmul
    exact hmul
  have hcosh_ge : Real.exp (Real.pi * |τ|) / 2 ≤ Real.cosh (Real.pi * τ) := by
    have habs : Real.cosh (Real.pi * τ) = Real.cosh (Real.pi * |τ|) := by
      rcases le_total 0 τ with hτ | hτ
      · rw [abs_of_nonneg hτ]
      · rw [abs_of_nonpos hτ, mul_neg, Real.cosh_neg]
    rw [habs, Real.cosh_eq]
    linarith [Real.exp_pos (-(Real.pi * |τ|))]
  have hprod_le : ‖Complex.Gamma s‖ * ‖Complex.Gamma u‖ ≤
      2 * Real.pi * Real.exp (-Real.pi * |τ|) := by
    rw [hrefl]
    calc Real.pi / Real.cosh (Real.pi * τ)
        ≤ Real.pi / (Real.exp (Real.pi * |τ|) / 2) :=
          div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) hcosh_ge
      _ = 2 * Real.pi * Real.exp (-Real.pi * |τ|) := by
          rw [show -Real.pi * |τ| = -(Real.pi * |τ|) by ring, Real.exp_neg]
          field_simp
  have hu_re : u.re = a := by simp [u]
  have hu_im : u.im = |τ| := by simp [u]
  have ha_pos : 0 < a := by dsimp only [a]; positivity
  have hu0 : u ≠ 0 := fun h ↦ ha_pos.ne' (by simpa [u] using congrArg Complex.re h)
  have hu_arg_nn : 0 ≤ u.arg :=
    Complex.arg_nonneg_iff.mpr (by rw [hu_im]; exact abs_nonneg τ)
  have hu_arg_le : u.arg ≤ Real.pi / 2 :=
    (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (by rw [hu_re]; exact ha_pos))).le.trans'
      (le_abs_self _)
  have hu_sector : |u.arg| ≤ Real.pi - Real.pi / 4 := by
    rw [abs_of_nonneg hu_arg_nn]
    linarith [Real.pi_pos]
  have hu_norm_ge : (N : ℝ) + 1 ≤ ‖u‖ := by
    have hre_le := Complex.abs_re_le_norm u
    rw [hu_re, abs_of_pos ha_pos] at hre_le
    dsimp only [a] at hre_le
    linarith
  have hu_norm_one : 1 ≤ ‖u‖ :=
    (by linarith [Nat.cast_nonneg (α := ℝ) N] : (1 : ℝ) ≤ (N : ℝ) + 1).trans hu_norm_ge
  have hst := TauCeti.abs_log_norm_Gamma_sub_stirling_le (δ := Real.pi / 4)
    (by positivity) (by linarith [Real.pi_pos]) hu_sector hu0
  have herr_le : 2 / ((1 - Real.cos (Real.pi / 4)) ^ 3 * ‖u‖) ≤ K₀ := by
    rw [← div_div]
    exact div_le_self (by positivity) hu_norm_one
  have hlog_ge_main : ((a - 1 / 2) * Real.log ‖u‖ - |τ| * u.arg - a +
      Real.log (2 * Real.pi) / 2) - K₀ ≤ Real.log ‖Complex.Gamma u‖ := by
    have h1 := (abs_le.mp (hst.trans herr_le)).1
    rw [hu_re, hu_im] at h1
    linarith
  have hlog_ge : ((N : ℝ) + 1) * Real.log ((N : ℝ) + 1) - Real.pi * |τ| / 2 - (N : ℝ) +
      (-3 / 2 + Real.log (2 * Real.pi) / 2 - K₀) ≤ Real.log ‖Complex.Gamma u‖ := by
    have ha_sub : a - 1 / 2 = (N : ℝ) + 1 := by dsimp only [a]; ring
    have hlog_mono : Real.log ((N : ℝ) + 1) ≤ Real.log ‖u‖ :=
      Real.log_le_log (by positivity) hu_norm_ge
    have hmul_log : ((N : ℝ) + 1) * Real.log ((N : ℝ) + 1) ≤ (a - 1 / 2) * Real.log ‖u‖ := by
      rw [ha_sub]
      exact mul_le_mul_of_nonneg_left hlog_mono (by positivity)
    have harg_term : |τ| * u.arg ≤ Real.pi * |τ| / 2 := by
      have h := mul_le_mul_of_nonneg_left hu_arg_le (abs_nonneg τ)
      linarith
    dsimp only [a] at hlog_ge_main hmul_log
    linarith
  have hgu_pos : 0 < ‖Complex.Gamma u‖ :=
    norm_pos_iff.mpr (Complex.Gamma_ne_zero_of_re_pos (by rw [hu_re]; exact ha_pos))
  have hgu_ge : c₀ * ((N + 1 : ℝ) ^ (N + 1)) / Real.exp N *
      Real.exp (-Real.pi * |τ| / 2) ≤ ‖Complex.Gamma u‖ := by
    have hexp := Real.exp_le_exp.mpr hlog_ge
    rw [Real.exp_log hgu_pos] at hexp
    have hpow : Real.exp (((N : ℝ) + 1) * Real.log ((N : ℝ) + 1)) =
        ((N + 1 : ℝ) ^ (N + 1)) := by
      have hpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
      rw [← Real.exp_log (pow_pos hpos (N + 1)), Real.log_pow]
      push_cast
      rfl
    have hlhs : Real.exp (((N : ℝ) + 1) * Real.log ((N : ℝ) + 1) - Real.pi * |τ| / 2 - (N : ℝ) +
        (-3 / 2 + Real.log (2 * Real.pi) / 2 - K₀)) =
        c₀ * ((N + 1 : ℝ) ^ (N + 1)) / Real.exp N * Real.exp (-Real.pi * |τ| / 2) := by
      rw [Real.exp_add, Real.exp_sub, Real.exp_sub, hpow,
        show -Real.pi * |τ| / 2 = -(Real.pi * |τ| / 2) by ring, Real.exp_neg]
      dsimp only [c₀]
      field_simp
    rwa [hlhs] at hexp
  have hden_pos : 0 < c₀ * ((N + 1 : ℝ) ^ (N + 1)) / Real.exp N *
      Real.exp (-Real.pi * |τ| / 2) := by positivity
  calc ‖Complex.Gamma s‖
      = (‖Complex.Gamma s‖ * ‖Complex.Gamma u‖) / ‖Complex.Gamma u‖ := by
        field_simp [hgu_pos.ne']
    _ ≤ (2 * Real.pi * Real.exp (-Real.pi * |τ|)) /
          (c₀ * ((N + 1 : ℝ) ^ (N + 1)) / Real.exp N * Real.exp (-Real.pi * |τ| / 2)) :=
        div_le_div₀ (by positivity) hprod_le hden_pos hgu_ge
    _ = (2 * Real.pi / c₀) * Real.exp N / ((N + 1 : ℝ) ^ (N + 1)) *
          Real.exp (-Real.pi * |τ| / 2) := by
        have hexp_split : Real.exp (-Real.pi * |τ|) =
            Real.exp (-Real.pi * |τ| / 2) * Real.exp (-Real.pi * |τ| / 2) := by
          rw [← Real.exp_add]
          congr 1
          ring
        rw [hexp_split]
        field_simp

private lemma sinh_abs_im_le_norm_sin (w : ℂ) :
    Real.sinh |w.im| ≤ ‖Complex.sin w‖ := by
  have hw : w = (w.re : ℂ) + (w.im : ℂ) * Complex.I := (Complex.re_add_im w).symm
  have hsin : Complex.sin w =
      ((Real.sin w.re * Real.cosh w.im : ℝ) : ℂ) +
        ((Real.cos w.re * Real.sinh w.im : ℝ) : ℂ) * Complex.I := by
    nth_rw 1 [hw]
    rw [Complex.sin_add, ← Complex.ofReal_sin, ← Complex.ofReal_cos, Complex.cos_mul_I,
      Complex.sin_mul_I, ← Complex.ofReal_cosh, ← Complex.ofReal_sinh]
    push_cast
    ring
  have hsq : (Real.sinh |w.im|) ^ 2 ≤ ‖Complex.sin w‖ ^ 2 := by
    rw [hsin, Complex.norm_add_mul_I, Real.sq_sqrt (by positivity)]
    have habs_sq : (Real.sinh |w.im|) ^ 2 = Real.sinh w.im ^ 2 := by
      rcases le_total 0 w.im with him | him
      · rw [abs_of_nonneg him]
      · rw [abs_of_nonpos him, Real.sinh_neg, neg_sq]
    rw [habs_sq]
    have hcsh := Real.cosh_sq_sub_sinh_sq w.im
    have hsc := Real.sin_sq_add_cos_sq w.re
    nlinarith [sq_nonneg (Real.sin w.re)]
  have hnn : 0 ≤ Real.sinh |w.im| := by
    rw [Real.sinh_eq]
    linarith [Real.exp_le_exp.mpr (by linarith [abs_nonneg w.im] : -|w.im| ≤ |w.im|)]
  nlinarith [norm_nonneg (Complex.sin w)]

/-- Away from the real axis (`1 ≤ |z.im|`), Euler's reflection formula bounds
`‖Gamma (-z) * Gamma (z + 1)‖` by `4 * π * exp (-π * |z.im|)`. -/
theorem norm_Gamma_mul_Gamma_add_one_away_real {z : ℂ} (hz : 1 ≤ |z.im|) :
    ‖Complex.Gamma (-z) * Complex.Gamma (z + 1)‖ ≤
      4 * Real.pi * Real.exp (-Real.pi * |z.im|) := by
  have h1z : z + 1 = 1 - -z := by ring
  rw [h1z, Complex.Gamma_mul_Gamma_one_sub (-z), norm_div, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le, mul_neg, Complex.sin_neg, norm_neg]
  set t : ℝ := Real.pi * |z.im|
  have ht_ge_two : 2 ≤ t := by
    dsimp only [t]
    nlinarith [Real.two_le_pi]
  have hsinh_ge : Real.exp t / 4 ≤ Real.sinh t := by
    rw [Real.sinh_eq, show Real.exp (-t) = Real.exp (-2 * t) * Real.exp t by
      rw [← Real.exp_add]; congr 1; ring]
    have hexp_2t : 2 ≤ Real.exp (2 * t) := by
      linarith [Real.add_one_le_exp (2 * t)]
    have hexp_neg : Real.exp (-2 * t) ≤ 1 / 2 := by
      rw [show -2 * t = -(2 * t) by ring, Real.exp_neg]
      simpa [one_div] using inv_anti₀ two_pos hexp_2t
    nlinarith [Real.exp_pos t]
  have hsin_ge : Real.exp t / 4 ≤ ‖Complex.sin ((Real.pi : ℂ) * z)‖ := by
    refine hsinh_ge.trans ?_
    have him : ((Real.pi : ℂ) * z).im = Real.pi * z.im := by simp
    have habs : |((Real.pi : ℂ) * z).im| = t := by
      rw [him, abs_mul, abs_of_pos Real.pi_pos]
    rw [← habs]
    exact sinh_abs_im_le_norm_sin ((Real.pi : ℂ) * z)
  calc Real.pi / ‖Complex.sin ((Real.pi : ℂ) * z)‖
      ≤ Real.pi / (Real.exp t / 4) :=
        div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) hsin_ge
    _ = 4 * Real.pi * Real.exp (-Real.pi * |z.im|) := by
        dsimp only [t]
        rw [show -Real.pi * |z.im| = -(Real.pi * |z.im|) by ring, Real.exp_neg]
        field_simp

end Papers.arxiv_2106_03935
