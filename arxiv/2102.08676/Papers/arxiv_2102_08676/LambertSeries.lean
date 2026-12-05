module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Buzzegoli, "Functional relations for
   hyperbolic cosecant series", arXiv:2102.08676v1, https://arxiv.org/abs/2102.08676. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Real.Sign

import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.NumberTheory.Real.Irrational

/-!
# Lambert Series and Real-Part Sign

This module formalizes the sign function $\sigma = \mathrm{sgn}(\mathrm{Re}(\phi))$ and the
Lambert series $\mathcal{L}_q(s) = \sum_{k=1}^\infty \frac{k^s q^k}{1 - q^k}$ from M. Buzzegoli,
*Functional relations for hyperbolic cosecant series* (`arXiv:2102.08676`, `arXiv:2102.08676v1`),
under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2102.08676».reSign`: sign $\sigma = \mathrm{sgn}(\mathrm{Re}(\phi))$.
* `Papers.«arxiv-2102.08676».lambertSeries`: Lambert series
  $\mathcal{L}_q(s) = \sum_{k=1}^\infty k^s q^k / (1 - q^k)$.
* `Papers.«arxiv-2102.08676».summable_lambertSeries_term`: convergence on $|q| < 1$.
* `Papers.«arxiv-2102.08676».analyticOnNhd_lambertSeries`: complex analyticity on $|q| < 1$.
* `Papers.«arxiv-2102.08676».not_summable_lambertSeries_unit_circle_of_nonneg`,
  `not_summable_lambertSeries_unit_circle_pos`: unit-circle divergence for $s \ge 0$.
* `Papers.«arxiv-2102.08676».summable_lambertSeries_unit_circle_counterexample`: absolute
  convergence at $\theta = 2\pi\sqrt{2}$ and $s = -3$.

## Source correspondence

* `def:Lambertserie` / `eq:Lambertserie`: `lambertSeries`, `summable_lambertSeries_term`.
* `prop:analLamb`: `analyticOnNhd_lambertSeries`.
* Unnumbered unit-circle proposition in Section 2:
  `not_summable_lambertSeries_unit_circle_of_nonneg`, `not_summable_lambertSeries_unit_circle_pos`.

## Formalization notes

* Unit-circle divergence of $\mathcal{L}_{e^{-i\theta}}(s)$ requires $s \ge 0$ in general: at
  $\theta = 2\pi\sqrt{2}$ and $s = -3$, `summable_lambertSeries_unit_circle_counterexample` proves
  absolute convergence.
-/

@[expose] public section

namespace Papers.arxiv_2102_08676

open scoped BigOperators Nat

/-! ### Sign of the real part -/

/-- Sign $\sigma = \mathrm{sgn}(\mathrm{Re}(\phi)) \in \{-1, 0, 1\}$ of the real part of $\phi$. -/
noncomputable def reSign (ϕ : ℂ) : ℝ := Real.sign ϕ.re

lemma reSign_def (ϕ : ℂ) : reSign ϕ = Real.sign ϕ.re := rfl
lemma reSign_of_re_pos {ϕ : ℂ} (h : 0 < ϕ.re) : reSign ϕ = 1 := Real.sign_of_pos h
lemma reSign_of_re_neg {ϕ : ℂ} (h : ϕ.re < 0) : reSign ϕ = -1 := Real.sign_of_neg h
lemma reSign_of_re_eq_zero {ϕ : ℂ} (h : ϕ.re = 0) : reSign ϕ = 0 := by simp [reSign, h]
@[simp] lemma reSign_zero : reSign 0 = 0 := by simp [reSign]
@[simp] lemma reSign_neg (ϕ : ℂ) : reSign (-ϕ) = -reSign ϕ := by simp [reSign, Real.sign_neg]

lemma reSign_sq_of_re_ne_zero {ϕ : ℂ} (h : ϕ.re ≠ 0) : reSign ϕ ^ 2 = 1 := by
  rcases h.lt_or_gt with hneg | hpos <;> simp [reSign_of_re_neg, reSign_of_re_pos, *]

/-- Inversion preserves $\mathrm{sgn}(\mathrm{Re}(\phi))$. -/
@[simp]
lemma reSign_inv (ϕ : ℂ) : reSign ϕ⁻¹ = reSign ϕ := by
  by_cases h0 : ϕ = 0
  · simp [h0]
  · have hns : 0 < Complex.normSq ϕ := Complex.normSq_pos.mpr h0
    rcases lt_trichotomy ϕ.re 0 with hneg | hzero | hpos
    · rw [reSign_of_re_neg hneg, reSign_of_re_neg]
      rw [Complex.inv_re]; exact div_neg_of_neg_of_pos hneg hns
    · simp [reSign, Complex.inv_re, hzero]
    · rw [reSign_of_re_pos hpos, reSign_of_re_pos]
      rw [Complex.inv_re]; exact div_pos hpos hns

/-- Multiplying $\mathrm{Re}(\phi)$ by $\mathrm{sgn}(\mathrm{Re}(\phi))$ yields
$|\mathrm{Re}(\phi)|$. -/
@[simp]
lemma reSign_mul_re (ϕ : ℂ) : reSign ϕ * ϕ.re = |ϕ.re| := by
  rcases lt_trichotomy ϕ.re 0 with hneg | hzero | hpos
  · rw [reSign_of_re_neg hneg, abs_of_neg hneg, neg_one_mul]
  · simp [reSign, hzero]
  · rw [reSign_of_re_pos hpos, abs_of_pos hpos, one_mul]

/-- Multiplying $\phi$ by $\mathrm{sgn}(\mathrm{Re}(\phi))$ yields real part
$|\mathrm{Re}(\phi)|$. -/
lemma re_reSign_mul (ϕ : ℂ) : ((reSign ϕ : ℂ) * ϕ).re = |ϕ.re| := by
  simp [reSign_mul_re]

/-- Whenever $\mathrm{Re}(\phi) \neq 0$, $|e^{-\sigma \phi}| < 1$. -/
lemma norm_exp_neg_reSign_mul_lt_one {ϕ : ℂ} (h : ϕ.re ≠ 0) :
    ‖Complex.exp (-(reSign ϕ : ℂ) * ϕ)‖ < 1 := by
  rw [Complex.norm_exp, neg_mul, Complex.neg_re, re_reSign_mul, Real.exp_lt_one_iff, neg_lt_zero]
  exact abs_pos.mpr h

/-! ### Lambert series -/

/-- The Lambert series $\mathcal{L}_q(s) = \sum_{k=1}^\infty \frac{k^s q^k}{1 - q^k}$. -/
noncomputable def lambertSeries (q : ℂ) (s : ℂ) : ℂ :=
  ∑' k : ℕ, ((k + 1 : ℕ) : ℂ) ^ s * q ^ (k + 1) / (1 - q ^ (k + 1))

lemma lambertSeries_def (q : ℂ) (s : ℂ) :
    lambertSeries q s = ∑' k : ℕ, ((k + 1 : ℕ) : ℂ) ^ s * q ^ (k + 1) / (1 - q ^ (k + 1)) := rfl

@[simp] lemma lambertSeries_zero_left (s : ℂ) : lambertSeries 0 s = 0 := by simp [lambertSeries]

/-- At natural-number exponents $s = n$, $(k+1)^s$ in `lambertSeries` is natural-number power. -/
lemma lambertSeries_natCast (q : ℂ) (n : ℕ) :
    lambertSeries q (n : ℂ) =
      ∑' k : ℕ, ((k + 1 : ℕ) : ℂ) ^ n * q ^ (k + 1) / (1 - q ^ (k + 1)) := by
  simp [lambertSeries, Complex.cpow_natCast]

private lemma norm_lambertSeries_term_le {q : ℂ} {r : ℝ} (hq : ‖q‖ ≤ r) (hr0 : 0 ≤ r)
    (hr1 : r < 1) (s : ℂ) (k : ℕ) :
    ‖((k + 1 : ℕ) : ℂ) ^ s * q ^ (k + 1) / (1 - q ^ (k + 1))‖ ≤
      (1 - r)⁻¹ * r * (((k + 1 : ℕ) : ℝ) ^ Nat.ceil (max s.re 0) * r ^ k) := by
  have hqk : ‖q ^ (k + 1)‖ ≤ r ^ (k + 1) :=
    (norm_pow q _).le.trans (pow_le_pow_left₀ (norm_nonneg q) hq _)
  have hrpow1 : r ^ (k + 1) ≤ r := pow_le_of_le_one hr0 hr1.le (Nat.succ_ne_zero k)
  have hden : 1 - r ≤ ‖1 - q ^ (k + 1)‖ := by
    linarith [show 1 - ‖q ^ (k + 1)‖ ≤ ‖(1 : ℂ) - q ^ (k + 1)‖ by
      simpa using norm_sub_norm_le (1 : ℂ) (q ^ (k + 1))]
  have hcpow : ‖((k + 1 : ℕ) : ℂ) ^ s‖ ≤ ((k + 1 : ℕ) : ℝ) ^ Nat.ceil (max s.re 0) := by
    rw [Complex.norm_natCast_cpow_of_pos (Nat.succ_pos k), ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Nat.succ_pos k)
      ((le_max_left s.re 0).trans (Nat.le_ceil _))
  rw [norm_div, norm_mul, norm_pow]
  calc
    ‖((k + 1 : ℕ) : ℂ) ^ s‖ * ‖q‖ ^ (k + 1) / ‖1 - q ^ (k + 1)‖
        ≤ (((k + 1 : ℕ) : ℝ) ^ Nat.ceil (max s.re 0) * r ^ (k + 1)) / (1 - r) :=
      div_le_div₀ (by positivity)
        (mul_le_mul hcpow (by simpa [norm_pow] using hqk) (by positivity) (by positivity))
        (sub_pos.mpr hr1) hden
    _ = (1 - r)⁻¹ * r * (((k + 1 : ℕ) : ℝ) ^ Nat.ceil (max s.re 0) * r ^ k) := by
      rw [pow_succ', div_eq_inv_mul]; ring

private lemma summable_lambertSeries_majorant {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (N : ℕ) :
    Summable fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) ^ N * r ^ k := by
  have hr_norm : ‖r‖ < 1 := by rwa [Real.norm_of_nonneg hr0]
  have h2 := (summable_nat_add_iff (f := fun k : ℕ ↦ (k : ℝ) ^ N * r ^ k) 1).mpr
    (summable_pow_mul_geometric_of_norm_lt_one N hr_norm)
  by_cases hr_zero : r = 0
  · subst hr_zero
    exact summable_of_ne_finset_zero (s := {0}) fun k hk ↦ by
      simp [zero_pow (by simpa using hk : k ≠ 0)]
  · convert h2.mul_left r⁻¹ using 1
    ext k; rw [pow_succ']; push_cast; field_simp [hr_zero]

/-- For $|q| < 1$ and $s \in \mathbb{C}$, the defining series of `lambertSeries q s` is summable. -/
lemma summable_lambertSeries_term {q : ℂ} (hq : ‖q‖ < 1) (s : ℂ) :
    Summable fun k : ℕ ↦ ((k + 1 : ℕ) : ℂ) ^ s * q ^ (k + 1) / (1 - q ^ (k + 1)) :=
  Summable.of_norm_bounded
    ((summable_lambertSeries_majorant (norm_nonneg q) hq (Nat.ceil (max s.re 0))).mul_left
      ((1 - ‖q‖)⁻¹ * ‖q‖))
    fun k ↦ norm_lambertSeries_term_le le_rfl (norm_nonneg q) hq s k

/-- For every $s \in \mathbb{C}$, $q \mapsto \mathcal{L}_q(s)$ is complex analytic on $|q| < 1$. -/
theorem analyticOnNhd_lambertSeries (s : ℂ) :
    AnalyticOnNhd ℂ (fun q ↦ lambertSeries q s) (Metric.ball 0 1) := by
  rw [Complex.analyticOnNhd_iff_differentiableOn Metric.isOpen_ball]
  intro q₀ hq₀
  rw [Metric.mem_ball, dist_zero_right] at hq₀
  let r : ℝ := (‖q₀‖ + 1) / 2
  have hr0 : 0 ≤ r := by dsimp [r]; positivity
  have hr1 : r < 1 := by dsimp [r]; linarith
  have hq₀_r : q₀ ∈ Metric.ball (0 : ℂ) r := by
    rw [Metric.mem_ball, dist_zero_right]; dsimp [r]; linarith [norm_nonneg q₀]
  have hdiff_ball : DifferentiableOn ℂ (fun q ↦ lambertSeries q s) (Metric.ball 0 r) := by
    refine Complex.differentiableOn_tsum_of_summable_norm
      ((summable_lambertSeries_majorant hr0 hr1 (Nat.ceil (max s.re 0))).mul_left
        ((1 - r)⁻¹ * r))
      (fun k ↦ ?_) Metric.isOpen_ball (fun k q hq ↦ ?_)
    · refine DifferentiableOn.div
        (DifferentiableOn.const_mul (differentiableOn_id.pow (k + 1)) _)
        ((differentiableOn_const (1 : ℂ)).sub (differentiableOn_id.pow (k + 1)))
        fun q hq ↦ sub_ne_zero.mpr fun h1 ↦ ?_
      rw [Metric.mem_ball, dist_zero_right] at hq
      have hpow : ‖q ^ (k + 1)‖ < 1 :=
        (norm_pow q _).le.trans_lt (pow_lt_one₀ (norm_nonneg q) (hq.trans hr1) (Nat.succ_ne_zero k))
      simp [← h1] at hpow
    · rw [Metric.mem_ball, dist_zero_right] at hq
      exact norm_lambertSeries_term_le hq.le hr0 hr1 s k
  exact (hdiff_ball.differentiableAt (Metric.isOpen_ball.mem_nhds hq₀_r)).differentiableWithinAt

private lemma norm_exp_neg_I_mul_ofReal (θ : ℝ) :
    ‖Complex.exp (-Complex.I * (θ : ℂ))‖ = 1 := by
  rw [show -Complex.I * (θ : ℂ) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

/-- Repaired unit-circle divergence of the Lambert series: for $\theta \in \mathbb{R}$ with
$e^{-i\theta} \neq 1$ and $s \ge 0$, the defining series of $\mathcal{L}_{e^{-i\theta}}(s)$
diverges. -/
theorem not_summable_lambertSeries_unit_circle_of_nonneg {θ : ℝ}
    (h1 : Complex.exp (-Complex.I * (θ : ℂ)) ≠ 1) {s : ℝ} (hs : 0 ≤ s) :
    ¬ Summable fun k : ℕ ↦
      ((k + 1 : ℕ) : ℂ) ^ (s : ℂ) * (Complex.exp (-Complex.I * (θ : ℂ))) ^ (k + 1) /
        (1 - (Complex.exp (-Complex.I * (θ : ℂ))) ^ (k + 1)) := by
  set q := Complex.exp (-Complex.I * (θ : ℂ))
  have hq_norm : ‖q‖ = 1 := norm_exp_neg_I_mul_ofReal θ
  intro hsum
  have htend := hsum.tendsto_atTop_zero
  rw [Metric.tendsto_atTop] at htend
  obtain ⟨N, hN⟩ := htend (1 / 2) (by norm_num)
  have hex : ∃ k : ℕ, N ≤ k ∧ q ^ (k + 1) ≠ 1 := by
    by_cases hN1 : q ^ (N + 1) = 1
    · refine ⟨N + 1, Nat.le_succ N, fun hN2 ↦ h1 ?_⟩
      calc
        q = q ^ (N + 1) * q := by rw [hN1, one_mul]
        _ = q ^ (N + 2) := (pow_succ q (N + 1)).symm
        _ = 1 := hN2
    · exact ⟨N, le_rfl, hN1⟩
  obtain ⟨k, hkN, hqk1⟩ := hex
  have hlt := hN k hkN
  rw [dist_zero_right, norm_div, norm_mul, norm_pow, hq_norm, one_pow, mul_one,
    Complex.norm_natCast_cpow_of_pos (Nat.succ_pos k), Complex.ofReal_re] at hlt
  have hnum_ge : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) ^ s :=
    Real.one_le_rpow (by exact_mod_cast Nat.succ_pos k) hs
  have hden_le : ‖1 - q ^ (k + 1)‖ ≤ 2 := by
    calc
      ‖1 - q ^ (k + 1)‖ ≤ ‖(1 : ℂ)‖ + ‖q ^ (k + 1)‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_one, norm_pow, hq_norm, one_pow]; norm_num
  have hden_pos : 0 < ‖1 - q ^ (k + 1)‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hqk1.symm)
  have hge_half : (1 / 2 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) ^ s / ‖1 - q ^ (k + 1)‖ :=
    (one_div_le_one_div_of_le hden_pos hden_le).trans
      (div_le_div_of_nonneg_right hnum_ge hden_pos.le)
  linarith

/-- Positive-angle form of unit-circle Lambert series divergence: for $\theta > 0$ not a positive
multiple of $2\pi$ and $s \ge 0$, the defining series of $\mathcal{L}_{e^{-i\theta}}(s)$
diverges. -/
theorem not_summable_lambertSeries_unit_circle_pos {θ : ℝ} (hθ : 0 < θ)
    (hper : ∀ m : ℕ, θ ≠ 2 * Real.pi * ((m + 1 : ℕ) : ℝ)) {s : ℝ} (hs : 0 ≤ s) :
    ¬ Summable fun k : ℕ ↦
      ((k + 1 : ℕ) : ℂ) ^ (s : ℂ) * (Complex.exp (-Complex.I * (θ : ℂ))) ^ (k + 1) /
        (1 - (Complex.exp (-Complex.I * (θ : ℂ))) ^ (k + 1)) := by
  refine not_summable_lambertSeries_unit_circle_of_nonneg (fun h1 ↦ ?_) hs
  rw [Complex.exp_eq_one_iff] at h1
  obtain ⟨n, hn⟩ := h1
  have him := congrArg Complex.im hn
  simp only [neg_mul, Complex.neg_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im,
    mul_one, mul_zero, add_zero, zero_add] at him
  have hθ_eq : θ = 2 * Real.pi * ((-n : ℤ) : ℝ) := by
    rw [Int.cast_neg]
    have hre : (2 * (Real.pi : ℂ)).re = 2 * Real.pi := by simp
    have hre0 : (2 * (Real.pi : ℂ) * Complex.I).re = 0 := by simp
    rw [hre, hre0, mul_zero, add_zero] at him; linarith
  have hn_pos : (0 : ℤ) < -n := by
    by_contra hle; push Not at hle
    have hnonpos : (2 * Real.pi) * ((-n : ℤ) : ℝ) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (Int.cast_nonpos.mpr hle)
    linarith
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (Int.le_sub_one_of_lt hn_pos)
  apply hper m
  rw [hθ_eq, show (-n : ℤ) = ((m + 1 : ℕ) : ℤ) by omega]; push_cast; rfl

private lemma norm_one_sub_exp_I_eq (α : ℝ) :
    ‖(1 : ℂ) - Complex.exp ((α : ℂ) * Complex.I)‖ = 2 * |Real.sin (α / 2)| := by
  have hsq :
      ‖(1 : ℂ) - Complex.exp ((α : ℂ) * Complex.I)‖ ^ 2 = (2 * |Real.sin (α / 2)|) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.exp_ofReal_mul_I_re, Complex.sub_im,
      Complex.one_im, Complex.exp_ofReal_mul_I_im, zero_sub]
    have hcos : Real.cos α = 1 - 2 * Real.sin (α / 2) ^ 2 := by
      have h2 := Real.cos_two_mul' (α / 2)
      rw [show 2 * (α / 2) = α by ring] at h2
      linarith [Real.sin_sq_add_cos_sq (α / 2)]
    rw [mul_pow, sq_abs]; nlinarith [Real.sin_sq_add_cos_sq α]
  exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq

private lemma diophantine_sqrt_two_norm_ge (n : ℕ) :
    (1 / ((n + 1 : ℕ) : ℝ)) ≤
      ‖(1 : ℂ) - (Complex.exp (-Complex.I * ((2 * Real.pi * Real.sqrt 2 : ℝ) : ℂ))) ^ (n + 1)‖ := by
  set k : ℕ := n + 1
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.succ_pos n
  let m : ℤ := ⌊(k : ℝ) * Real.sqrt 2 + 1 / 2⌋
  have hdelta_abs : |(k : ℝ) * Real.sqrt 2 - (m : ℝ)| ≤ 1 / 2 :=
    abs_le.mpr ⟨by linarith [Int.floor_le ((k : ℝ) * Real.sqrt 2 + 1 / 2)],
      by linarith [Int.sub_one_lt_floor ((k : ℝ) * Real.sqrt 2 + 1 / 2)]⟩
  have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) := by
    exact_mod_cast Int.floor_nonneg.mpr (by positivity : (0 : ℝ) ≤ (k : ℝ) * Real.sqrt 2 + 1 / 2)
  have hsqrt_lt : Real.sqrt 2 < 3 / 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hsum_le : (k : ℝ) * Real.sqrt 2 + (m : ℝ) ≤ 4 * (k : ℝ) := by
    linarith [Int.floor_le ((k : ℝ) * Real.sqrt 2 + 1 / 2),
      mul_lt_mul_of_pos_left hsqrt_lt hk_pos]
  have hsum_pos : 0 < (k : ℝ) * Real.sqrt 2 + (m : ℝ) := by positivity
  have hne_int : 2 * (k : ℤ) ^ 2 - m ^ 2 ≠ 0 := by
    intro h0
    have heq_r : (2 : ℝ) * (k : ℝ) ^ 2 = (m : ℝ) ^ 2 := by
      have h0r : (((2 * (k : ℤ) ^ 2 - m ^ 2 : ℤ) : ℝ)) = 0 := by rw [h0]; simp
      push_cast at h0r; linarith
    have h_abs : |(m : ℝ) / (k : ℝ)| = Real.sqrt 2 := by
      rw [← Real.sqrt_sq_eq_abs, div_pow, ← heq_r,
        mul_div_cancel_right₀ _ (pow_ne_zero 2 hk_pos.ne')]
    rw [abs_of_nonneg (div_nonneg hm_nonneg hk_pos.le)] at h_abs
    exact irrational_sqrt_two ⟨(m : ℚ) / (k : ℚ), by push_cast; exact h_abs⟩
  have habs_ge_one : (1 : ℝ) ≤ |(2 : ℝ) * (k : ℝ) ^ 2 - (m : ℝ) ^ 2| := by
    have h1z : (1 : ℤ) ≤ |2 * (k : ℤ) ^ 2 - m ^ 2| := Int.one_le_abs hne_int
    have hcast : (((|2 * (k : ℤ) ^ 2 - m ^ 2| : ℤ) : ℝ)) =
        |(2 : ℝ) * (k : ℝ) ^ 2 - (m : ℝ) ^ 2| := by rw [Int.cast_abs]; push_cast; rfl
    linarith [show (1 : ℝ) ≤ ((|2 * (k : ℤ) ^ 2 - m ^ 2| : ℤ) : ℝ) by exact_mod_cast h1z]
  have hprod_eq : |(k : ℝ) * Real.sqrt 2 - (m : ℝ)| * ((k : ℝ) * Real.sqrt 2 + (m : ℝ)) =
      |(2 : ℝ) * (k : ℝ) ^ 2 - (m : ℝ) ^ 2| := by
    rw [← abs_of_pos hsum_pos, ← abs_mul]; congr 1
    calc
      ((k : ℝ) * Real.sqrt 2 - (m : ℝ)) * ((k : ℝ) * Real.sqrt 2 + (m : ℝ))
          = (k : ℝ) ^ 2 * Real.sqrt 2 ^ 2 - (m : ℝ) ^ 2 := by ring
      _ = (2 : ℝ) * (k : ℝ) ^ 2 - (m : ℝ) ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; ring
  have hdelta_ge : 1 / (4 * (k : ℝ)) ≤ |(k : ℝ) * Real.sqrt 2 - (m : ℝ)| := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have hexp_shift :
      (Complex.exp (-Complex.I * ((2 * Real.pi * Real.sqrt 2 : ℝ) : ℂ))) ^ k =
        Complex.exp
          (((-2 * Real.pi * ((k : ℝ) * Real.sqrt 2 - (m : ℝ)) : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_nat_mul]
    calc
      Complex.exp ((k : ℂ) * (-Complex.I * ((2 * Real.pi * Real.sqrt 2 : ℝ) : ℂ)))
          = Complex.exp (((-2 * Real.pi * ((k : ℝ) * Real.sqrt 2 - (m : ℝ)) : ℝ) : ℂ) *
              Complex.I + ((-m : ℤ) : ℂ) * (2 * Real.pi * Complex.I)) := by
        congr 1; push_cast; ring
      _ = _ := by rw [Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [hexp_shift, norm_one_sub_exp_I_eq,
    show (-2 * Real.pi * ((k : ℝ) * Real.sqrt 2 - (m : ℝ))) / 2 =
      -(Real.pi * ((k : ℝ) * Real.sqrt 2 - (m : ℝ))) by ring, Real.sin_neg, abs_neg]
  have hpi_le : |Real.pi * ((k : ℝ) * Real.sqrt 2 - (m : ℝ))| ≤ Real.pi / 2 := by
    rw [abs_mul, abs_of_pos Real.pi_pos]; nlinarith [Real.pi_pos]
  have hsin_ge := Real.mul_abs_le_abs_sin hpi_le
  rw [abs_mul, abs_of_pos Real.pi_pos] at hsin_ge
  have hcancel : 2 / Real.pi * (Real.pi * |(k : ℝ) * Real.sqrt 2 - (m : ℝ)|) =
      2 * |(k : ℝ) * Real.sqrt 2 - (m : ℝ)| := by field_simp [Real.pi_pos.ne']
  have h1k : 1 / (k : ℝ) = 4 * (1 / (4 * (k : ℝ))) := by field_simp [hk_pos.ne']
  linarith

/-- Counterexample on the unit circle showing that at $\theta = 2\pi\sqrt{2} > 0$ and $s = -3$,
all denominators $1 - e^{-i(k+1)\theta}$ are nonzero and $\mathcal{L}_{e^{-i\theta}}(s)$ converges
absolutely. -/
theorem summable_lambertSeries_unit_circle_counterexample :
    ∃ θ : ℝ, 0 < θ ∧
      ∃ s : ℝ,
        (∀ k : ℕ, 1 - (Complex.exp (-Complex.I * (θ : ℂ))) ^ (k + 1) ≠ 0) ∧
          Summable fun k : ℕ ↦
            ‖((k + 1 : ℕ) : ℂ) ^ (s : ℂ) * (Complex.exp (-Complex.I * (θ : ℂ))) ^ (k + 1) /
              (1 - (Complex.exp (-Complex.I * (θ : ℂ))) ^ (k + 1))‖ := by
  refine ⟨2 * Real.pi * Real.sqrt 2, by positivity, -3, fun k h0 ↦ ?_, ?_⟩
  · have hge := diophantine_sqrt_two_norm_ge k
    rw [h0, norm_zero] at hge
    linarith [show (0 : ℝ) < 1 / ((k + 1 : ℕ) : ℝ) by positivity]
  · refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      ((summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two))
    rw [norm_div, norm_mul, norm_pow, norm_exp_neg_I_mul_ofReal, one_pow, mul_one,
      Complex.norm_natCast_cpow_of_pos (Nat.succ_pos k), Complex.ofReal_re]
    have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hk_pos.le, Real.rpow_natCast,
      ← one_div]
    exact (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (diophantine_sqrt_two_norm_ge k)).trans_eq (by field_simp [hk_pos.ne'])

end Papers.arxiv_2102_08676
