module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Gerhold, Thomas Simon, "A converse
   to the neo-classical inequality with an application to the Mittag-Leffler function",
   arXiv:2111.02747, https://arxiv.org/abs/2111.02747, DOI:
   https://doi.org/10.1007/s00605-022-01817-8. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_02747.FractionalBinomialDefs

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Unit-Circle Euler Beta Integral and Entire Reciprocal Gamma Function

Analytic prerequisites for the Hara--Hino generalized binomial theorem (`arXiv:2111.02747`, §3):

1. Global complex differentiability (`Differentiable ℂ`) of $s \mapsto \Gamma(s)^{-1}$ via removable
   singularities at the non-positive integers.
2. Cauchy's unit-circle Euler Beta integral
   $$\frac{1}{2\pi} \int_{-\pi}^{\pi} (1 + \mathrm{e}^{i\theta})^a \mathrm{e}^{-i b \theta}\,d\theta
     = \binom{a}{b}$$
   for all $a \ge 0$ and $b \in \mathbb{R}$, proved for $\mathrm{Re}(b) \in (-1, 0)$ via Cauchy's
   rectangle theorem on the log-polar slit unit disk and extended to $\mathbb{C}$ by analytic
   continuation.

## Main declarations

* `integral_one_add_cexp_cpow_mul_cexp_gammaChoose`: unit-circle Beta integral equal to
  `gammaChoose a b` for $a \ge 0$ and $b \in \mathbb{R}$.

## Source correspondence

* `mittag-leffler06.tex`, Section 3 (`\label{se:prelim}`):
  - Used in the proof of Theorem 3.1 (`\label{thm:binom}`, `\eqref{eq:binom}`, Theorem 3.2 of
    Hara--Hino).

## Formalization notes

None.
-/

public section

open Filter MeasureTheory Real Set
open scoped Real Topology

namespace Papers.arxiv_2111_02747

private lemma norm_cpow_ofReal_le_rpow {z : ℂ} {a : ℝ} (ha : 0 ≤ a) {M : ℝ} (hz : ‖z‖ ≤ M) :
    ‖z ^ (a : ℂ)‖ ≤ M ^ a := by
  by_cases h0 : z = 0
  · subst h0
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · simp
    · rw [Complex.zero_cpow (Complex.ofReal_ne_zero.mpr ha_pos.ne'), norm_zero]
      exact Real.rpow_nonneg ((norm_nonneg (0 : ℂ)).trans hz) a
  · rw [Complex.cpow_def_of_ne_zero h0, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero, Complex.log_re,
      ← Real.rpow_def_of_pos (norm_pos_iff.mpr h0)]
    exact Real.rpow_le_rpow (norm_nonneg z) hz ha

private lemma continuousAt_inv_Gamma_neg_nat (m : ℕ) :
    ContinuousAt (fun s : ℂ ↦ (Complex.Gamma s)⁻¹) (-(m : ℂ)) := by
  induction m with
  | zero =>
    rw [Nat.cast_zero, neg_zero, continuousAt_iff_punctured_nhds]
    have hlim : Tendsto (fun z : ℂ ↦ z * (z * Complex.Gamma z)⁻¹) (𝓝[≠] 0) (𝓝 (0 * (1 : ℂ)⁻¹)) :=
      Tendsto.mul continuousAt_id.continuousWithinAt
        (Complex.tendsto_self_mul_Gamma_nhds_zero.inv₀ one_ne_zero)
    have h0_eq : (0 : ℂ) * (1 : ℂ)⁻¹ = (Complex.Gamma 0)⁻¹ := by simp
    rw [h0_eq] at hlim
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ hz, one_mul]
  | succ m ih =>
    rw [continuousAt_iff_punctured_nhds]
    have hshift : Tendsto (fun s : ℂ ↦ s * (Complex.Gamma (s + 1))⁻¹)
        (𝓝[≠] (-((m + 1 : ℕ) : ℂ)))
        (𝓝 (-((m + 1 : ℕ) : ℂ) * (Complex.Gamma (-(m : ℂ)))⁻¹)) := by
      refine Tendsto.mul continuousAt_id.continuousWithinAt ?_
      have heq : (-((m + 1 : ℕ) : ℂ)) + 1 = -(m : ℂ) := by push_cast; ring
      have ih' : ContinuousAt (fun s : ℂ ↦ (Complex.Gamma s)⁻¹)
          ((-((m + 1 : ℕ) : ℂ)) + 1) := by simpa [heq] using ih
      have hcont : ContinuousAt (fun s : ℂ ↦ (Complex.Gamma (s + 1))⁻¹)
          (-((m + 1 : ℕ) : ℂ)) :=
        ih'.comp (f := fun s : ℂ ↦ s + 1) (continuous_add_const (1 : ℂ)).continuousAt
      have ht := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := {(-((m + 1 : ℕ) : ℂ))}ᶜ))
      simpa [heq] using ht
    have hzero : -((m + 1 : ℕ) : ℂ) * (Complex.Gamma (-(m : ℂ)))⁻¹ =
        (Complex.Gamma (-((m + 1 : ℕ) : ℂ)))⁻¹ := by
      rw [Complex.Gamma_neg_nat_eq_zero,
        show -((m + 1 : ℕ) : ℂ) = -(((m + 1 : ℕ) : ℂ)) from rfl,
        Complex.Gamma_neg_nat_eq_zero, inv_zero, mul_zero]
    rw [hzero] at hshift
    refine hshift.congr' ?_
    have hne0 : -((m + 1 : ℕ) : ℂ) ≠ 0 := by
      rw [neg_ne_zero]; exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (isOpen_ne.mem_nhds hne0)] with s _ hs0
    rw [Complex.Gamma_add_one s hs0, mul_inv, ← mul_assoc, mul_inv_cancel₀ hs0, one_mul]

private lemma differentiable_inv_Gamma : Differentiable ℂ (fun s : ℂ ↦ (Complex.Gamma s)⁻¹) := by
  intro s₀
  by_cases hex : ∃ m : ℕ, -(m : ℂ) ∈ Metric.ball s₀ (1 / 2)
  · obtain ⟨m, hm⟩ := hex
    have hdiff_on : DifferentiableOn ℂ (fun s : ℂ ↦ (Complex.Gamma s)⁻¹)
        (Metric.ball s₀ (1 / 2)) := by
      rw [← Complex.differentiableOn_compl_singleton_and_continuousAt_iff
        (Metric.isOpen_ball.mem_nhds hm)]
      refine ⟨fun s hs ↦ ?_, continuousAt_inv_Gamma_neg_nat m⟩
      have hs_ne : ∀ k : ℕ, s ≠ -(k : ℂ) := by
        intro k hk
        have hkm : k ≠ m := fun hkm ↦ hs.2 (by simp [hk, hkm])
        have hdist : dist (-(k : ℂ)) (-(m : ℂ)) < 1 := by
          calc dist (-(k : ℂ)) (-(m : ℂ)) ≤ dist (-(k : ℂ)) s₀ + dist s₀ (-(m : ℂ)) :=
                dist_triangle _ _ _
            _ < 1 / 2 + 1 / 2 := add_lt_add (hk ▸ hs.1) (dist_comm s₀ (-(m : ℂ)) ▸ hm)
            _ = 1 := by norm_num
        rw [Complex.dist_eq, show -(k : ℂ) - -(m : ℂ) = (((m : ℝ) - (k : ℝ) : ℝ) : ℂ) by
          push_cast; ring, Complex.norm_real, Real.norm_eq_abs] at hdist
        have h1 : |(m : ℤ) - (k : ℤ)| < 1 := by exact_mod_cast hdist
        rcases le_or_gt 0 ((m : ℤ) - (k : ℤ)) with h0 | h0
        · rw [abs_of_nonneg h0] at h1; omega
        · rw [abs_of_neg h0] at h1; omega
      exact ((Complex.differentiableAt_Gamma s hs_ne).inv
        (Complex.Gamma_ne_zero hs_ne)).differentiableWithinAt
    exact hdiff_on.differentiableAt
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by norm_num)))
  · push Not at hex
    have hs_ne : ∀ k : ℕ, s₀ ≠ -(k : ℂ) := fun k hk ↦
      hex k (hk ▸ Metric.mem_ball_self (by norm_num))
    exact (Complex.differentiableAt_Gamma s₀ hs_ne).inv (Complex.Gamma_ne_zero hs_ne)

private lemma one_add_cexp_mem_slitPlane {u θ : ℝ} (hθ_lo : -Real.pi < θ) (hθ_hi : θ < Real.pi) :
    (1 : ℂ) + Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I) ∈ Complex.slitPlane := by
  rw [Complex.exp_add, ← Complex.ofReal_exp, Complex.exp_mul_I]
  by_cases hθ0 : θ = 0
  · subst hθ0
    rw [Complex.mem_slitPlane_iff]
    left
    simp only [Complex.ofReal_zero, Complex.cos_zero, Complex.sin_zero, zero_mul, add_zero,
      mul_one, Complex.add_re, Complex.one_re, Complex.ofReal_re]
    linarith [Real.exp_pos u]
  · rw [Complex.mem_slitPlane_iff]
    right
    have him : ((1 : ℂ) + (Real.exp u : ℂ) *
        (Complex.cos (θ : ℂ) + Complex.sin (θ : ℂ) * Complex.I)).im =
          Real.exp u * Real.sin θ := by
      simp [← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.exp_ofReal_re]
    rw [him]
    refine mul_ne_zero (Real.exp_pos u).ne' ?_
    rcases lt_or_gt_of_ne hθ0 with hneg | hpos
    · exact (Real.sin_neg_of_neg_of_neg_pi_lt hneg hθ_lo).ne
    · exact (Real.sin_pos_of_pos_of_lt_pi hpos hθ_hi).ne'

private lemma integral_one_add_cexp_cpow_mul_cexp_of_re_lt_zero {a : ℝ} (ha : 0 ≤ a)
    {b : ℂ} (hb_lo : -1 < b.re) (hb : b.re < 0) :
    (1 / (2 * Real.pi)) *
        ∫ θ in (-Real.pi)..Real.pi,
          ((1 : ℂ) + Complex.exp ((θ : ℂ) * Complex.I)) ^ (a : ℂ) *
            Complex.exp (-b * (θ : ℂ) * Complex.I) =
      Complex.Gamma ((a : ℂ) + 1) * (Complex.Gamma (b + 1))⁻¹ *
        (Complex.Gamma ((a : ℂ) - b + 1))⁻¹ := by
  let f : ℂ → ℂ := fun ζ ↦
    Complex.exp (-b * ζ) * ((1 : ℂ) + Complex.exp ζ) ^ (a : ℂ)
  have hf_diff : ∀ ζ : ℂ, -Real.pi < ζ.im → ζ.im < Real.pi → DifferentiableAt ℂ f ζ := by
    intro ζ hlo hhi
    have hζ : ζ = (ζ.re : ℂ) + (ζ.im : ℂ) * Complex.I := (Complex.re_add_im ζ).symm
    have hslit : (1 : ℂ) + Complex.exp ζ ∈ Complex.slitPlane := by
      rw [hζ]; exact one_add_cexp_mem_slitPlane hlo hhi
    exact ((differentiableAt_id.const_mul (-b)).cexp).mul
      (((differentiableAt_const 1).add differentiableAt_id.cexp).cpow_const hslit)
  have hpi_le : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hrect : ∀ {ε δ : ℝ}, 0 < ε → ε < 1 → 0 < δ → δ < Real.pi / 2 →
      (∫ u in (Real.log ε)..0, f ((u : ℂ) + ((-Real.pi + δ : ℝ) : ℂ) * Complex.I)) -
      (∫ u in (Real.log ε)..0, f ((u : ℂ) + ((Real.pi - δ : ℝ) : ℂ) * Complex.I)) +
      Complex.I • (∫ θ in (-Real.pi + δ)..(Real.pi - δ), f ((0 : ℂ) + (θ : ℂ) * Complex.I)) -
      Complex.I • (∫ θ in (-Real.pi + δ)..(Real.pi - δ),
        f ((Real.log ε : ℂ) + (θ : ℂ) * Complex.I)) = 0 := by
    intro ε δ hε0 hε1 hδ0 hδpi
    have hlog_neg : Real.log ε < 0 := Real.log_neg hε0 hε1
    refine Complex.integral_boundary_rect_eq_zero_of_differentiableOn f
      ⟨Real.log ε, -Real.pi + δ⟩ ⟨0, Real.pi - δ⟩ fun ζ hζ ↦ ?_
    rw [Complex.mem_reProdIm, uIcc_of_le (by dsimp; exact hlog_neg.le),
      uIcc_of_le (by dsimp; linarith [Real.pi_pos])] at hζ
    refine (hf_diff ζ ?_ ?_).differentiableWithinAt <;> linarith [hζ.2.1, hζ.2.2, Real.pi_pos]
  have hdelta_lim : ∀ {ε : ℝ}, 0 < ε → ε < 1 →
      (Complex.exp (b * Real.pi * Complex.I) - Complex.exp (-b * Real.pi * Complex.I)) *
          (∫ u in (Real.log ε)..0,
            (Real.exp u : ℂ) ^ (-b) * ((1 - Real.exp u : ℝ) : ℂ) ^ (a : ℂ)) +
        Complex.I * (∫ θ in (-Real.pi)..Real.pi, f ((θ : ℂ) * Complex.I)) -
        Complex.I * (∫ θ in (-Real.pi)..Real.pi,
          f ((Real.log ε : ℂ) + (θ : ℂ) * Complex.I)) = 0 := by
    intro ε hε0 hε1
    have hlog_neg : Real.log ε < 0 := Real.log_neg hε0 hε1
    have hbot : Tendsto (fun δ : ℝ ↦
        ∫ u in (Real.log ε)..0, f ((u : ℂ) + ((-Real.pi + δ : ℝ) : ℂ) * Complex.I))
        (𝓝[>] 0) (𝓝 (Complex.exp (b * Real.pi * Complex.I) *
          ∫ u in (Real.log ε)..0,
            (Real.exp u : ℂ) ^ (-b) * ((1 - Real.exp u : ℝ) : ℂ) ^ (a : ℂ))) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
        (fun u ↦ Real.exp (-b.re * u + |b.im| * Real.pi) * (2 : ℝ) ^ a) ?_ ?_ ?_ ?_
      · filter_upwards [Ioo_mem_nhdsGT (by linarith [Real.pi_pos] : (0 : ℝ) < Real.pi / 2)] with
          δ hδ
        have hcont_u : Continuous
            (fun u : ℝ ↦ f ((u : ℂ) + ((-Real.pi + δ : ℝ) : ℂ) * Complex.I)) :=
          continuous_iff_continuousAt.mpr fun u ↦
            (hf_diff _ (by simp; linarith [hδ.1])
              (by simp; linarith [hδ.2, Real.pi_pos])).continuousAt.comp
              (Complex.continuous_ofReal.add continuous_const).continuousAt
        exact hcont_u.aestronglyMeasurable
      · filter_upwards [Ioo_mem_nhdsGT (by linarith [Real.pi_pos] : (0 : ℝ) < Real.pi / 2)] with
          δ hδ
        refine ae_of_all _ fun u hu ↦ ?_
        rw [uIoc_of_le hlog_neg.le] at hu
        dsimp only [f]
        rw [norm_mul, Complex.norm_exp]
        have hre_exp : (-b * ((u : ℂ) + ((-Real.pi + δ : ℝ) : ℂ) * Complex.I)).re =
            -b.re * u + b.im * (-Real.pi + δ) := by
          simp [Complex.mul_re]; ring
        have hre_le : -b.re * u + b.im * (-Real.pi + δ) ≤ -b.re * u + |b.im| * Real.pi := by
          have h1 : b.im * (-Real.pi + δ) ≤ |b.im| * |-Real.pi + δ| := by
            rw [← abs_mul]; exact le_abs_self _
          have h2 : |-Real.pi + δ| ≤ Real.pi := by
            rw [abs_le]; constructor <;> linarith [hδ.1, hδ.2, Real.pi_pos]
          nlinarith [abs_nonneg b.im]
        have hnorm_base :
            ‖(1 : ℂ) + Complex.exp ((u : ℂ) + ((-Real.pi + δ : ℝ) : ℂ) * Complex.I)‖ ≤ 2 := by
          calc ‖(1 : ℂ) + Complex.exp ((u : ℂ) + ((-Real.pi + δ : ℝ) : ℂ) * Complex.I)‖
              ≤ ‖(1 : ℂ)‖ + ‖Complex.exp ((u : ℂ) + ((-Real.pi + δ : ℝ) : ℂ) * Complex.I)‖ :=
                norm_add_le _ _
            _ = 1 + Real.exp u := by simp [Complex.norm_exp]
            _ ≤ 2 := by linarith [Real.exp_le_one_iff.mpr hu.2]
        rw [hre_exp]
        exact mul_le_mul (Real.exp_le_exp.mpr hre_le)
          (norm_cpow_ofReal_le_rpow ha hnorm_base) (norm_nonneg _) (Real.exp_pos _).le
      · exact Continuous.intervalIntegrable (by fun_prop) _ _
      · have hae : ∀ᵐ u : ℝ, u ≠ 0 := compl_mem_ae_iff.mpr (measure_singleton 0)
        filter_upwards [hae] with u hu0 hu
        rw [uIoc_of_le hlog_neg.le] at hu
        have heu_pos : 0 < Real.exp u := Real.exp_pos u
        have heu_lt1 : Real.exp u < 1 := Real.exp_lt_one_iff.mpr (lt_of_le_of_ne hu.2 hu0)
        have hlim1 : Tendsto (fun δ : ℝ ↦
            Complex.exp (-b * ((u : ℂ) + ((-Real.pi + δ : ℝ) : ℂ) * Complex.I)))
            (𝓝[>] 0) (𝓝 (Complex.exp (b * Real.pi * Complex.I) * (Real.exp u : ℂ) ^ (-b))) := by
          have hc : ContinuousAt (fun δ : ℝ ↦
              Complex.exp (-b * ((u : ℂ) + ((-Real.pi + δ : ℝ) : ℂ) * Complex.I))) 0 := by
            fun_prop
          have heval : Complex.exp (-b * ((u : ℂ) + ((-Real.pi + (0 : ℝ) : ℝ) : ℂ) * Complex.I)) =
              Complex.exp (b * Real.pi * Complex.I) * (Real.exp u : ℂ) ^ (-b) := by
            rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr heu_pos.ne'),
              ← Complex.ofReal_log heu_pos.le, Real.log_exp, ← Complex.exp_add]
            congr 1; push_cast; ring
          rw [← heval]; exact hc.tendsto.mono_left nhdsWithin_le_nhds
        have hlim2 : Tendsto (fun δ : ℝ ↦
            ((1 : ℂ) + Complex.exp ((u : ℂ) + ((-Real.pi + δ : ℝ) : ℂ) * Complex.I)) ^ (a : ℂ))
            (𝓝[>] 0) (𝓝 (((1 - Real.exp u : ℝ) : ℂ) ^ (a : ℂ))) := by
          have hslit : ((1 - Real.exp u : ℝ) : ℂ) ∈ Complex.slitPlane :=
            Complex.ofReal_mem_slitPlane.mpr (sub_pos.mpr heu_lt1)
          have hlim_val :
              (1 : ℂ) + Complex.exp ((u : ℂ) + ((-Real.pi + (0 : ℝ) : ℝ) : ℂ) * Complex.I) =
              ((1 - Real.exp u : ℝ) : ℂ) := by
            rw [show (u : ℂ) + ((-Real.pi + (0 : ℝ) : ℝ) : ℂ) * Complex.I =
              (u : ℂ) + ((-Real.pi : ℝ) : ℂ) * Complex.I by push_cast; ring,
              Complex.exp_add, ← Complex.ofReal_exp, Complex.exp_mul_I]
            simp; ring
          have hc : ContinuousAt (fun δ : ℝ ↦
              ((1 : ℂ) + Complex.exp ((u : ℂ) + ((-Real.pi + δ : ℝ) : ℂ) * Complex.I)) ^ (a : ℂ))
              0 :=
            (continuousAt_cpow_const (hlim_val ▸ hslit)).comp (by fun_prop)
          have heval :
              ((1 : ℂ) + Complex.exp ((u : ℂ) + ((-Real.pi + (0 : ℝ) : ℝ) : ℂ) * Complex.I)) ^
                (a : ℂ) = ((1 - Real.exp u : ℝ) : ℂ) ^ (a : ℂ) := by rw [hlim_val]
          rw [← heval]; exact hc.tendsto.mono_left nhdsWithin_le_nhds
        simpa only [f, mul_assoc] using hlim1.mul hlim2
    have htop : Tendsto (fun δ : ℝ ↦
        ∫ u in (Real.log ε)..0, f ((u : ℂ) + ((Real.pi - δ : ℝ) : ℂ) * Complex.I))
        (𝓝[>] 0) (𝓝 (Complex.exp (-b * Real.pi * Complex.I) *
          ∫ u in (Real.log ε)..0,
            (Real.exp u : ℂ) ^ (-b) * ((1 - Real.exp u : ℝ) : ℂ) ^ (a : ℂ))) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
        (fun u ↦ Real.exp (-b.re * u + |b.im| * Real.pi) * (2 : ℝ) ^ a) ?_ ?_ ?_ ?_
      · filter_upwards [Ioo_mem_nhdsGT (by linarith [Real.pi_pos] : (0 : ℝ) < Real.pi / 2)] with
          δ hδ
        have hcont_u : Continuous
            (fun u : ℝ ↦ f ((u : ℂ) + ((Real.pi - δ : ℝ) : ℂ) * Complex.I)) :=
          continuous_iff_continuousAt.mpr fun u ↦
            (hf_diff _ (by simp; linarith [hδ.2, Real.pi_pos])
              (by simp; linarith [hδ.1])).continuousAt.comp
              (Complex.continuous_ofReal.add continuous_const).continuousAt
        exact hcont_u.aestronglyMeasurable
      · filter_upwards [Ioo_mem_nhdsGT (by linarith [Real.pi_pos] : (0 : ℝ) < Real.pi / 2)] with
          δ hδ
        refine ae_of_all _ fun u hu ↦ ?_
        rw [uIoc_of_le hlog_neg.le] at hu
        dsimp only [f]
        rw [norm_mul, Complex.norm_exp]
        have hre_exp : (-b * ((u : ℂ) + ((Real.pi - δ : ℝ) : ℂ) * Complex.I)).re =
            -b.re * u + b.im * (Real.pi - δ) := by
          simp [Complex.mul_re]; ring
        have hre_le : -b.re * u + b.im * (Real.pi - δ) ≤ -b.re * u + |b.im| * Real.pi := by
          have h1 : b.im * (Real.pi - δ) ≤ |b.im| * |Real.pi - δ| := by
            rw [← abs_mul]; exact le_abs_self _
          have h2 : |Real.pi - δ| ≤ Real.pi := by
            rw [abs_le]; constructor <;> linarith [hδ.1, hδ.2, Real.pi_pos]
          nlinarith [abs_nonneg b.im]
        have hnorm_base :
            ‖(1 : ℂ) + Complex.exp ((u : ℂ) + ((Real.pi - δ : ℝ) : ℂ) * Complex.I)‖ ≤ 2 := by
          calc ‖(1 : ℂ) + Complex.exp ((u : ℂ) + ((Real.pi - δ : ℝ) : ℂ) * Complex.I)‖
              ≤ ‖(1 : ℂ)‖ + ‖Complex.exp ((u : ℂ) + ((Real.pi - δ : ℝ) : ℂ) * Complex.I)‖ :=
                norm_add_le _ _
            _ = 1 + Real.exp u := by simp [Complex.norm_exp]
            _ ≤ 2 := by linarith [Real.exp_le_one_iff.mpr hu.2]
        rw [hre_exp]
        exact mul_le_mul (Real.exp_le_exp.mpr hre_le)
          (norm_cpow_ofReal_le_rpow ha hnorm_base) (norm_nonneg _) (Real.exp_pos _).le
      · exact Continuous.intervalIntegrable (by fun_prop) _ _
      · have hae : ∀ᵐ u : ℝ, u ≠ 0 := compl_mem_ae_iff.mpr (measure_singleton 0)
        filter_upwards [hae] with u hu0 hu
        rw [uIoc_of_le hlog_neg.le] at hu
        have heu_pos : 0 < Real.exp u := Real.exp_pos u
        have heu_lt1 : Real.exp u < 1 := Real.exp_lt_one_iff.mpr (lt_of_le_of_ne hu.2 hu0)
        have hlim1 : Tendsto (fun δ : ℝ ↦
            Complex.exp (-b * ((u : ℂ) + ((Real.pi - δ : ℝ) : ℂ) * Complex.I)))
            (𝓝[>] 0) (𝓝 (Complex.exp (-b * Real.pi * Complex.I) * (Real.exp u : ℂ) ^ (-b))) := by
          have hc : ContinuousAt (fun δ : ℝ ↦
              Complex.exp (-b * ((u : ℂ) + ((Real.pi - δ : ℝ) : ℂ) * Complex.I))) 0 := by
            fun_prop
          have heval : Complex.exp (-b * ((u : ℂ) + ((Real.pi - (0 : ℝ) : ℝ) : ℂ) * Complex.I)) =
              Complex.exp (-b * Real.pi * Complex.I) * (Real.exp u : ℂ) ^ (-b) := by
            rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr heu_pos.ne'),
              ← Complex.ofReal_log heu_pos.le, Real.log_exp, ← Complex.exp_add]
            congr 1; push_cast; ring
          rw [← heval]; exact hc.tendsto.mono_left nhdsWithin_le_nhds
        have hlim2 : Tendsto (fun δ : ℝ ↦
            ((1 : ℂ) + Complex.exp ((u : ℂ) + ((Real.pi - δ : ℝ) : ℂ) * Complex.I)) ^ (a : ℂ))
            (𝓝[>] 0) (𝓝 (((1 - Real.exp u : ℝ) : ℂ) ^ (a : ℂ))) := by
          have hslit : ((1 - Real.exp u : ℝ) : ℂ) ∈ Complex.slitPlane :=
            Complex.ofReal_mem_slitPlane.mpr (sub_pos.mpr heu_lt1)
          have hlim_val :
              (1 : ℂ) + Complex.exp ((u : ℂ) + ((Real.pi - (0 : ℝ) : ℝ) : ℂ) * Complex.I) =
              ((1 - Real.exp u : ℝ) : ℂ) := by
            rw [show (u : ℂ) + ((Real.pi - (0 : ℝ) : ℝ) : ℂ) * Complex.I =
              (u : ℂ) + (Real.pi : ℂ) * Complex.I by push_cast; ring,
              Complex.exp_add, ← Complex.ofReal_exp, Complex.exp_mul_I]
            simp; ring
          have hc : ContinuousAt (fun δ : ℝ ↦
              ((1 : ℂ) + Complex.exp ((u : ℂ) + ((Real.pi - δ : ℝ) : ℂ) * Complex.I)) ^ (a : ℂ))
              0 :=
            (continuousAt_cpow_const (hlim_val ▸ hslit)).comp (by fun_prop)
          have heval :
              ((1 : ℂ) + Complex.exp ((u : ℂ) + ((Real.pi - (0 : ℝ) : ℝ) : ℂ) * Complex.I)) ^
                (a : ℂ) = ((1 - Real.exp u : ℝ) : ℂ) ^ (a : ℂ) := by rw [hlim_val]
          rw [← heval]; exact hc.tendsto.mono_left nhdsWithin_le_nhds
        simpa only [f, mul_assoc] using hlim1.mul hlim2
    have hvert : ∀ c : ℝ, Tendsto (fun δ : ℝ ↦
        ∫ θ in (-Real.pi + δ)..(Real.pi - δ), f ((c : ℂ) + (θ : ℂ) * Complex.I))
        (𝓝[>] 0) (𝓝 (∫ θ in (-Real.pi)..Real.pi, f ((c : ℂ) + (θ : ℂ) * Complex.I))) := by
      intro c
      let g_c : ℝ → ℂ := fun θ ↦ f ((c : ℂ) + (θ : ℂ) * Complex.I)
      have hcont_on : ContinuousOn g_c (Ioo (-Real.pi) Real.pi) := fun θ hθ ↦
        (hf_diff _ (by simp [hθ.1]) (by simp [hθ.2])).continuousAt.comp
          (continuous_const.add
            (Complex.continuous_ofReal.mul continuous_const)).continuousAt
        |>.continuousWithinAt
      have hM_bound : ∀ θ ∈ Icc (-Real.pi) Real.pi,
          ‖g_c θ‖ ≤ Real.exp (|b.re * c| + |b.im| * Real.pi) * (1 + Real.exp c) ^ a := by
        intro θ hθ
        dsimp only [g_c, f]
        rw [norm_mul, Complex.norm_exp]
        have hre_exp : (-b * ((c : ℂ) + (θ : ℂ) * Complex.I)).re = -b.re * c + b.im * θ := by
          simp [Complex.mul_re]; ring
        have hre_le : -b.re * c + b.im * θ ≤ |b.re * c| + |b.im| * Real.pi := by
          have h1 : -b.re * c ≤ |b.re * c| := by
            rw [show -b.re * c = -(b.re * c) by ring, ← abs_neg]; exact le_abs_self _
          have h2 : b.im * θ ≤ |b.im| * |θ| := by rw [← abs_mul]; exact le_abs_self _
          have h3 : |θ| ≤ Real.pi := abs_le.mpr hθ
          nlinarith [abs_nonneg b.im]
        have hnorm_base :
            ‖(1 : ℂ) + Complex.exp ((c : ℂ) + (θ : ℂ) * Complex.I)‖ ≤ 1 + Real.exp c := by
          calc ‖(1 : ℂ) + Complex.exp ((c : ℂ) + (θ : ℂ) * Complex.I)‖
              ≤ ‖(1 : ℂ)‖ + ‖Complex.exp ((c : ℂ) + (θ : ℂ) * Complex.I)‖ := norm_add_le _ _
            _ = 1 + Real.exp c := by simp [Complex.norm_exp]
        rw [hre_exp]
        exact mul_le_mul (Real.exp_le_exp.mpr hre_le)
          (norm_cpow_ofReal_le_rpow ha hnorm_base) (norm_nonneg _) (Real.exp_pos _).le
      let M : ℝ := Real.exp (|b.re * c| + |b.im| * Real.pi) * (1 + Real.exp c) ^ a
      have hint_g : IntervalIntegrable g_c volume (-Real.pi) Real.pi := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hpi_le, IntegrableOn,
          Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
        refine Integrable.mono'
          (integrableOn_const (C := M) (by simp))
          (hcont_on.aestronglyMeasurable measurableSet_Ioo) ?_
        filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with θ hθ
        exact hM_bound θ (Ioo_subset_Icc_self hθ)
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hbound : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
          ‖(∫ θ in (-Real.pi + δ)..(Real.pi - δ), g_c θ) -
            (∫ θ in (-Real.pi)..Real.pi, g_c θ)‖ ≤ (2 * M) * δ := by
        filter_upwards [Ioo_mem_nhdsGT (by linarith [Real.pi_pos] : (0 : ℝ) < Real.pi / 2)] with
          δ hδ
        have hmem1 : -Real.pi + δ ∈ uIcc (-Real.pi) Real.pi := by
          rw [uIcc_of_le hpi_le]; constructor <;> linarith [hδ.1, hδ.2, Real.pi_pos]
        have hmem2 : Real.pi - δ ∈ uIcc (-Real.pi) Real.pi := by
          rw [uIcc_of_le hpi_le]; constructor <;> linarith [hδ.1, hδ.2, Real.pi_pos]
        have hsplit1 : (∫ θ in (-Real.pi)..(Real.pi - δ), g_c θ) =
            (∫ θ in (-Real.pi)..(-Real.pi + δ), g_c θ) +
              (∫ θ in (-Real.pi + δ)..(Real.pi - δ), g_c θ) :=
          (intervalIntegral.integral_add_adjacent_intervals
            (hint_g.mono_set (uIcc_subset_uIcc_left hmem1))
            (hint_g.mono_set (by
              rw [uIcc_of_le (by linarith [hδ.2, Real.pi_pos]), uIcc_of_le hpi_le]
              exact Icc_subset_Icc (by linarith [hδ.1]) (by linarith [hδ.1])))).symm
        have hsplit2 : (∫ θ in (-Real.pi)..Real.pi, g_c θ) =
            (∫ θ in (-Real.pi)..(Real.pi - δ), g_c θ) +
              (∫ θ in (Real.pi - δ)..Real.pi, g_c θ) :=
          (intervalIntegral.integral_add_adjacent_intervals
            (hint_g.mono_set (uIcc_subset_uIcc_left hmem2))
            (hint_g.mono_set (uIcc_subset_uIcc_right hmem2))).symm
        have hdiff_eq : (∫ θ in (-Real.pi + δ)..(Real.pi - δ), g_c θ) -
            (∫ θ in (-Real.pi)..Real.pi, g_c θ) =
            -((∫ θ in (-Real.pi)..(-Real.pi + δ), g_c θ) +
              (∫ θ in (Real.pi - δ)..Real.pi, g_c θ)) := by
          linear_combination -hsplit1 - hsplit2
        have hnorm1 : ‖∫ θ in (-Real.pi)..(-Real.pi + δ), g_c θ‖ ≤ M * δ := by
          have hb := intervalIntegral.norm_integral_le_of_norm_le_const (C := M)
            (a := -Real.pi) (b := -Real.pi + δ) fun θ hθ ↦ by
              rw [uIoc_of_le (by linarith [hδ.1])] at hθ
              exact hM_bound θ ⟨hθ.1.le, by linarith [hθ.2, hδ.2, Real.pi_pos]⟩
          rwa [show -Real.pi + δ - -Real.pi = δ by ring, abs_of_pos hδ.1] at hb
        have hnorm2 : ‖∫ θ in (Real.pi - δ)..Real.pi, g_c θ‖ ≤ M * δ := by
          have hb := intervalIntegral.norm_integral_le_of_norm_le_const (C := M)
            (a := Real.pi - δ) (b := Real.pi) fun θ hθ ↦ by
              rw [uIoc_of_le (by linarith [hδ.1])] at hθ
              exact hM_bound θ ⟨by linarith [hθ.1, hδ.2, Real.pi_pos], hθ.2⟩
          rwa [show Real.pi - (Real.pi - δ) = δ by ring, abs_of_pos hδ.1] at hb
        rw [hdiff_eq, norm_neg]
        calc ‖(∫ θ in (-Real.pi)..(-Real.pi + δ), g_c θ) +
                (∫ θ in (Real.pi - δ)..Real.pi, g_c θ)‖
            ≤ ‖∫ θ in (-Real.pi)..(-Real.pi + δ), g_c θ‖ +
                ‖∫ θ in (Real.pi - δ)..Real.pi, g_c θ‖ := norm_add_le _ _
          _ ≤ M * δ + M * δ := add_le_add hnorm1 hnorm2
          _ = (2 * M) * δ := by ring
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hbound ?_
      have hid0 : Tendsto (fun δ : ℝ ↦ δ) (𝓝[>] 0) (𝓝 0) :=
        tendsto_id.mono_left (nhdsWithin_le_nhds (a := (0 : ℝ)) (s := Ioi (0 : ℝ)))
      simpa using (tendsto_const_nhds (x := 2 * M)).mul hid0
    have htot := (((hbot.sub htop).add ((hvert 0).const_smul Complex.I)).sub
      ((hvert (Real.log ε)).const_smul Complex.I))
    have hzero_lim : Tendsto (fun δ : ℝ ↦
        (∫ u in (Real.log ε)..0, f ((u : ℂ) + ((-Real.pi + δ : ℝ) : ℂ) * Complex.I)) -
        (∫ u in (Real.log ε)..0, f ((u : ℂ) + ((Real.pi - δ : ℝ) : ℂ) * Complex.I)) +
        Complex.I • (∫ θ in (-Real.pi + δ)..(Real.pi - δ), f ((0 : ℂ) + (θ : ℂ) * Complex.I)) -
        Complex.I • (∫ θ in (-Real.pi + δ)..(Real.pi - δ),
          f ((Real.log ε : ℂ) + (θ : ℂ) * Complex.I))) (𝓝[>] 0) (𝓝 0) := by
      refine tendsto_nhds_of_eventually_eq ?_
      filter_upwards [Ioo_mem_nhdsGT (by linarith [Real.pi_pos] : (0 : ℝ) < Real.pi / 2)] with δ hδ
      exact hrect hε0 hε1 hδ.1 hδ.2
    have huniq := tendsto_nhds_unique htot hzero_lim
    simpa [sub_mul, smul_eq_mul] using huniq
  have hleft_lim : Tendsto (fun ε : ℝ ↦
      ∫ θ in (-Real.pi)..Real.pi, f ((Real.log ε : ℂ) + (θ : ℂ) * Complex.I))
      (𝓝[>] 0) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hbound : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        ‖∫ θ in (-Real.pi)..Real.pi, f ((Real.log ε : ℂ) + (θ : ℂ) * Complex.I)‖ ≤
          (2 * Real.pi * Real.exp (|b.im| * Real.pi) * (2 : ℝ) ^ a) * ε ^ (-b.re) := by
      filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with ε hε
      have hbnd := intervalIntegral.norm_integral_le_of_norm_le_const
        (C := Real.exp (|b.im| * Real.pi) * (2 : ℝ) ^ a * ε ^ (-b.re))
        (a := -Real.pi) (b := Real.pi)
        (f := fun θ : ℝ ↦ f ((Real.log ε : ℂ) + (θ : ℂ) * Complex.I)) fun θ hθ ↦ by
          rw [uIoc_of_le hpi_le] at hθ
          dsimp only [f]
          rw [norm_mul, Complex.norm_exp]
          have hre_exp : (-b * ((Real.log ε : ℂ) + (θ : ℂ) * Complex.I)).re =
              -b.re * Real.log ε + b.im * θ := by simp [Complex.mul_re]; ring
          have hre_le : -b.re * Real.log ε + b.im * θ ≤
              -b.re * Real.log ε + |b.im| * Real.pi := by
            have h1 : b.im * θ ≤ |b.im| * |θ| := by rw [← abs_mul]; exact le_abs_self _
            have h2 : |θ| ≤ Real.pi := abs_le.mpr ⟨hθ.1.le, hθ.2⟩
            nlinarith [abs_nonneg b.im]
          have hexp_eq : Real.exp (-b.re * Real.log ε + |b.im| * Real.pi) =
              Real.exp (|b.im| * Real.pi) * ε ^ (-b.re) := by
            rw [Real.exp_add, mul_comm (-b.re), ← Real.rpow_def_of_pos hε.1, mul_comm]
          have hnorm_base :
              ‖(1 : ℂ) + Complex.exp ((Real.log ε : ℂ) + (θ : ℂ) * Complex.I)‖ ≤ 2 := by
            calc ‖(1 : ℂ) + Complex.exp ((Real.log ε : ℂ) + (θ : ℂ) * Complex.I)‖
                ≤ ‖(1 : ℂ)‖ + ‖Complex.exp ((Real.log ε : ℂ) + (θ : ℂ) * Complex.I)‖ :=
                  norm_add_le _ _
              _ = 1 + ε := by simp [Complex.norm_exp, Real.exp_log hε.1]
              _ ≤ 2 := by linarith [hε.2]
          rw [hre_exp]
          calc Real.exp (-b.re * Real.log ε + b.im * θ) *
                ‖((1 : ℂ) + Complex.exp ((Real.log ε : ℂ) + (θ : ℂ) * Complex.I)) ^ (a : ℂ)‖
              ≤ (Real.exp (|b.im| * Real.pi) * ε ^ (-b.re)) * (2 : ℝ) ^ a :=
                mul_le_mul ((Real.exp_le_exp.mpr hre_le).trans_eq hexp_eq)
                  (norm_cpow_ofReal_le_rpow ha hnorm_base) (norm_nonneg _)
                  (mul_nonneg (Real.exp_nonneg _) (Real.rpow_nonneg hε.1.le _))
            _ = Real.exp (|b.im| * Real.pi) * (2 : ℝ) ^ a * ε ^ (-b.re) := by ring
      rw [show Real.pi - -Real.pi = 2 * Real.pi by ring,
        abs_of_pos (mul_pos two_pos Real.pi_pos)] at hbnd
      calc ‖∫ θ in (-Real.pi)..Real.pi, f ((Real.log ε : ℂ) + (θ : ℂ) * Complex.I)‖
          ≤ Real.exp (|b.im| * Real.pi) * (2 : ℝ) ^ a * ε ^ (-b.re) * (2 * Real.pi) := hbnd
        _ = (2 * Real.pi * Real.exp (|b.im| * Real.pi) * (2 : ℝ) ^ a) * ε ^ (-b.re) := by ring
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hbound ?_
    have hpow_lim : Tendsto (fun ε : ℝ ↦ ε ^ (-b.re)) (𝓝[>] 0) (𝓝 0) := by
      have hinv : Tendsto (fun ε : ℝ ↦ (ε⁻¹ ^ (-b.re))⁻¹) (𝓝[>] 0) (𝓝 0) :=
        tendsto_inv_atTop_zero.comp
          ((tendsto_rpow_atTop (by linarith : 0 < -b.re)).comp tendsto_inv_nhdsGT_zero)
      refine hinv.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε hε
      rw [Real.inv_rpow (le_of_lt hε), inv_inv]
    simpa using
      (tendsto_const_nhds (x := 2 * Real.pi * Real.exp (|b.im| * Real.pi) * (2 : ℝ) ^ a)).mul
        hpow_lim
  let g : ℝ → ℂ := fun t ↦ (t : ℂ) ^ (-b - 1) * ((1 - t : ℝ) : ℂ) ^ (a : ℂ)
  have hg_int : IntegrableOn g (Ioc 0 1) := by
    have hbase : IntegrableOn (fun t : ℝ ↦ t ^ (-b.re - 1)) (Ioc 0 1) := by
      rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
      exact intervalIntegral.intervalIntegrable_rpow' (by linarith)
    have hcont_g : ContinuousOn g (Ioo 0 1) := fun t ht ↦ by
      have hslit1 : (t : ℂ) ∈ Complex.slitPlane := Complex.ofReal_mem_slitPlane.mpr ht.1
      have hslit2 : ((1 - t : ℝ) : ℂ) ∈ Complex.slitPlane :=
        Complex.ofReal_mem_slitPlane.mpr (by linarith [ht.2])
      exact ((continuousAt_cpow_const hslit1).comp Complex.continuous_ofReal.continuousAt).mul
        ((continuousAt_cpow_const hslit2).comp
          (f := fun s : ℝ ↦ ((1 - s : ℝ) : ℂ))
          ((Complex.continuous_ofReal.comp
            (continuous_const.sub continuous_id)).continuousAt)) |>.continuousWithinAt
    have hmeas_g : AEStronglyMeasurable g (volume.restrict (Ioc (0 : ℝ) 1)) := by
      rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
      exact hcont_g.aestronglyMeasurable measurableSet_Ioo
    refine Integrable.mono' hbase hmeas_g ?_
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht
    have ht1_nn : 0 ≤ 1 - t := by linarith [ht.2]
    dsimp only [g]
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht.1, Complex.sub_re, Complex.neg_re,
      Complex.one_re]
    have h2 : ‖((1 - t : ℝ) : ℂ) ^ (a : ℂ)‖ ≤ (1 - t) ^ a :=
      norm_cpow_ofReal_le_rpow ha (M := 1 - t)
        (by rw [Complex.norm_real, Real.norm_of_nonneg ht1_nn])
    exact mul_le_of_le_one_right (Real.rpow_nonneg ht.1.le (-b.re - 1))
      (h2.trans (Real.rpow_le_one ht1_nn (by linarith [ht.1]) ha))
  have hhoriz_eq : ∀ {ε : ℝ}, 0 < ε → ε < 1 →
      (∫ u in (Real.log ε)..0,
          (Real.exp u : ℂ) ^ (-b) * ((1 - Real.exp u : ℝ) : ℂ) ^ (a : ℂ)) =
        ∫ t in ε..1, g t := by
    intro ε hε0 hε1
    have hlog_neg : Real.log ε < 0 := Real.log_neg hε0 hε1
    rw [intervalIntegral.integral_of_le hlog_neg.le, intervalIntegral.integral_of_le hε1.le]
    have himg : Real.exp '' Ioc (Real.log ε) 0 = Ioc ε 1 := by
      ext t; simp only [mem_image, mem_Ioc]
      constructor
      · rintro ⟨u, ⟨hu1, hu2⟩, rfl⟩
        exact ⟨(Real.exp_log hε0).symm.trans_lt (Real.exp_lt_exp.mpr hu1),
          by simpa using Real.exp_le_exp.mpr hu2⟩
      · rintro ⟨ht1, ht2⟩
        have ht0 : 0 < t := hε0.trans ht1
        exact ⟨Real.log t, ⟨Real.log_lt_log hε0 ht1,
          (Real.log_le_iff_le_exp ht0).mpr (by simpa using ht2)⟩, Real.exp_log ht0⟩
    rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioc
      (fun u _ ↦ (Real.hasDerivAt_exp u).hasDerivWithinAt) Real.exp_injective.injOn]
    refine setIntegral_congr_fun measurableSet_Ioc fun u _ ↦ ?_
    have heu : 0 < Real.exp u := Real.exp_pos u
    dsimp only [g]
    rw [abs_of_pos heu, Complex.real_smul,
      show -b - 1 = (-b) + (-1 : ℂ) by ring,
      Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr heu.ne'),
      Complex.cpow_neg_one]
    have hne : (Real.exp u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr heu.ne'
    calc (Real.exp u : ℂ) ^ (-b) * ((1 - Real.exp u : ℝ) : ℂ) ^ (a : ℂ)
        = (Real.exp u : ℂ) ^ (-b) * (((Real.exp u : ℂ)⁻¹) * (Real.exp u : ℂ)) *
            ((1 - Real.exp u : ℝ) : ℂ) ^ (a : ℂ) := by
          rw [inv_mul_cancel₀ hne, mul_one]
      _ = (Real.exp u : ℂ) * ((Real.exp u : ℂ) ^ (-b) * (Real.exp u : ℂ)⁻¹ *
            ((1 - Real.exp u : ℝ) : ℂ) ^ (a : ℂ)) := by ring
  have hhoriz_lim : Tendsto (fun ε : ℝ ↦
      ∫ u in (Real.log ε)..0,
        (Real.exp u : ℂ) ^ (-b) * ((1 - Real.exp u : ℝ) : ℂ) ^ (a : ℂ))
      (𝓝[>] 0) (𝓝 (Complex.betaIntegral (-b) ((a : ℂ) + 1))) := by
    have hbeta : (∫ t in Ioc 0 1, g t) = Complex.betaIntegral (-b) ((a : ℂ) + 1) := by
      rw [Complex.betaIntegral, intervalIntegral.integral_of_le zero_le_one]
      refine setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ ?_
      dsimp only [g]
      rw [Complex.ofReal_sub, Complex.ofReal_one, show (a : ℂ) + 1 - 1 = (a : ℂ) by ring]
    rw [← hbeta]
    have hdom : Tendsto (fun ε : ℝ ↦ ∫ t in Ioc 0 1, (Ioc ε 1).indicator g t)
        (𝓝[>] 0) (𝓝 (∫ t in Ioc 0 1, g t)) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun t ↦ ‖g t‖)
        (Eventually.of_forall fun _ ↦ hg_int.aestronglyMeasurable.indicator measurableSet_Ioc)
        (Eventually.of_forall fun _ ↦ ae_of_all _ fun t ↦ norm_indicator_le_norm_self g t)
        hg_int.norm ?_
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht
      refine tendsto_nhds_of_eventually_eq ?_
      filter_upwards [Ioo_mem_nhdsGT ht.1] with ε hε
      rw [indicator_of_mem (show t ∈ Ioc ε 1 from ⟨hε.2, ht.2⟩)]
    refine hdom.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with ε hε
    rw [hhoriz_eq hε.1 hε.2, intervalIntegral.integral_of_le hε.2.le,
      MeasureTheory.integral_indicator measurableSet_Ioc,
      Measure.restrict_restrict measurableSet_Ioc,
      inter_eq_left.mpr (Ioc_subset_Ioc_left hε.1.le)]
  have htot_eps := (((tendsto_const_nhds (x :=
      Complex.exp (b * Real.pi * Complex.I) - Complex.exp (-b * Real.pi * Complex.I))).mul
      hhoriz_lim).add (tendsto_const_nhds (x :=
        Complex.I * ∫ θ in (-Real.pi)..Real.pi, f ((θ : ℂ) * Complex.I)))).sub
    (hleft_lim.const_mul Complex.I)
  have hzero_eps : Tendsto (fun ε : ℝ ↦
      (Complex.exp (b * Real.pi * Complex.I) - Complex.exp (-b * Real.pi * Complex.I)) *
          (∫ u in (Real.log ε)..0,
            (Real.exp u : ℂ) ^ (-b) * ((1 - Real.exp u : ℝ) : ℂ) ^ (a : ℂ)) +
        Complex.I * (∫ θ in (-Real.pi)..Real.pi, f ((θ : ℂ) * Complex.I)) -
        Complex.I * (∫ θ in (-Real.pi)..Real.pi,
          f ((Real.log ε : ℂ) + (θ : ℂ) * Complex.I))) (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_nhds_of_eventually_eq ?_
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with ε hε
    exact hdelta_lim hε.1 hε.2
  have heq0 := tendsto_nhds_unique htot_eps hzero_eps
  rw [mul_zero, sub_zero] at heq0
  have hb0 : b ≠ 0 := fun hz ↦ by simp [hz] at hb
  have hnegb0 : -b ≠ 0 := neg_ne_zero.mpr hb0
  have hsin_ne : Complex.sin (Real.pi * b) ≠ 0 := by
    intro h0
    obtain ⟨n, hn⟩ := Complex.sin_eq_zero_iff.mp h0
    have hre := congrArg Complex.re hn
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.intCast_re] at hre
    have hmul : (n : ℝ) * Real.pi = Real.pi * b.re := by linarith
    have hn_gt : (-1 : ℝ) < (n : ℝ) := by nlinarith [Real.pi_pos]
    have hn_lt : (n : ℝ) < 0 := by nlinarith [Real.pi_pos]
    have hni1 : (-1 : ℤ) < n := by exact_mod_cast hn_gt
    have hni2 : n < 0 := by exact_mod_cast hn_lt
    omega
  have hexp_sin : Complex.exp (b * Real.pi * Complex.I) - Complex.exp (-b * Real.pi * Complex.I) =
      2 * Complex.I * Complex.sin (Real.pi * b) := by
    rw [Complex.sin, show -((Real.pi : ℂ) * b) * Complex.I = -b * Real.pi * Complex.I by ring,
      show (Real.pi : ℂ) * b * Complex.I = b * Real.pi * Complex.I by ring]
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    linear_combination -(Complex.exp (-b * Real.pi * Complex.I) -
      Complex.exp (b * Real.pi * Complex.I)) * hI2
  have hrefl : Complex.sin (Real.pi * b) * Complex.Gamma (-b) =
      -Real.pi * (Complex.Gamma (b + 1))⁻¹ := by
    have h1 := Complex.Gamma_mul_Gamma_one_sub b
    have h2 : Complex.Gamma (1 - b) = -b * Complex.Gamma (-b) := by
      simpa [sub_eq_add_neg, add_comm] using Complex.Gamma_add_one (-b) hnegb0
    have h3 : Complex.Gamma (b + 1) = b * Complex.Gamma b := Complex.Gamma_add_one b hb0
    rw [h2] at h1
    have h4 : Complex.sin (Real.pi * b) * (b * Complex.Gamma b) * Complex.Gamma (-b) =
        -Real.pi := by
      calc Complex.sin (Real.pi * b) * (b * Complex.Gamma b) * Complex.Gamma (-b)
          = -Complex.sin (Real.pi * b) * (Complex.Gamma b * (-b * Complex.Gamma (-b))) := by ring
        _ = -Complex.sin (Real.pi * b) * (Real.pi / Complex.sin (Real.pi * b)) := by rw [h1]
        _ = -Real.pi := by field_simp [hsin_ne]
    rw [← h3] at h4
    have hGb1 : Complex.Gamma (b + 1) ≠ 0 := by
      rw [h3]; exact mul_ne_zero hb0 (Complex.Gamma_ne_zero fun m hm ↦ by
        have hre := congrArg Complex.re hm
        rw [Complex.neg_re, Complex.natCast_re] at hre
        rw [hre] at hb hb_lo
        have hm_pos : (0 : ℝ) < (m : ℝ) := neg_lt_zero.mp hb
        have hm_lt1 : (m : ℝ) < 1 := by linarith
        have hm_nat_pos : 0 < m := by exact_mod_cast hm_pos
        have hm_nat_lt1 : m < 1 := by exact_mod_cast hm_lt1
        omega)
    field_simp [hGb1] at h4 ⊢
    linear_combination h4
  rw [Complex.betaIntegral_eq_Gamma_mul_div (-b) ((a : ℂ) + 1)
    (by simp; linarith) (by simp; linarith), hexp_sin] at heq0
  have hint_eq : (∫ θ in (-Real.pi)..Real.pi, f ((θ : ℂ) * Complex.I)) =
      ∫ θ in (-Real.pi)..Real.pi,
        ((1 : ℂ) + Complex.exp ((θ : ℂ) * Complex.I)) ^ (a : ℂ) *
          Complex.exp (-b * (θ : ℂ) * Complex.I) := by
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    dsimp only [f]; rw [mul_comm]; congr 2; ring
  rw [hint_eq] at heq0
  have hpi_c : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have h2pi_ne : 2 * (Real.pi : ℂ) ≠ 0 := mul_ne_zero two_ne_zero hpi_c
  rw [div_eq_mul_inv, show -b + ((a : ℂ) + 1) = (a : ℂ) - b + 1 by ring,
    show 2 * Complex.I * Complex.sin (Real.pi * b) *
      (Complex.Gamma (-b) * Complex.Gamma ((a : ℂ) + 1) * (Complex.Gamma ((a : ℂ) - b + 1))⁻¹) =
    2 * Complex.I * (Complex.sin (Real.pi * b) * Complex.Gamma (-b)) *
      Complex.Gamma ((a : ℂ) + 1) * (Complex.Gamma ((a : ℂ) - b + 1))⁻¹ by ring,
    hrefl] at heq0
  apply mul_left_cancel₀ h2pi_ne
  apply mul_left_cancel₀ Complex.I_ne_zero
  rw [← mul_assoc (2 * (Real.pi : ℂ)), mul_one_div_cancel h2pi_ne, one_mul]
  linear_combination heq0

private lemma integral_one_add_cexp_cpow_mul_cexp {a : ℝ} (ha : 0 ≤ a) (b : ℂ) :
    (1 / (2 * Real.pi)) *
        ∫ θ in (-Real.pi)..Real.pi,
          ((1 : ℂ) + Complex.exp ((θ : ℂ) * Complex.I)) ^ (a : ℂ) *
            Complex.exp (-b * (θ : ℂ) * Complex.I) =
      Complex.Gamma ((a : ℂ) + 1) * (Complex.Gamma (b + 1))⁻¹ *
        (Complex.Gamma ((a : ℂ) - b + 1))⁻¹ := by
  let L : ℂ → ℂ := fun z ↦
    (1 / (2 * (Real.pi : ℂ))) *
      ∫ θ in (-Real.pi)..Real.pi,
        ((1 : ℂ) + Complex.exp ((θ : ℂ) * Complex.I)) ^ (a : ℂ) *
          Complex.exp (-z * (θ : ℂ) * Complex.I)
  let R : ℂ → ℂ := fun z ↦
    Complex.Gamma ((a : ℂ) + 1) * (Complex.Gamma (z + 1))⁻¹ *
      (Complex.Gamma ((a : ℂ) - z + 1))⁻¹
  have hpi_le : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hmeas_base : AEStronglyMeasurable
      (fun θ : ℝ ↦ ((1 : ℂ) + Complex.exp ((θ : ℂ) * Complex.I)) ^ (a : ℂ))
      (volume.restrict (uIoc (-Real.pi) Real.pi)) := by
    have hcont_on : ContinuousOn
        (fun θ : ℝ ↦ ((1 : ℂ) + Complex.exp ((θ : ℂ) * Complex.I)) ^ (a : ℂ))
        (Ioo (-Real.pi) Real.pi) := fun θ hθ ↦ by
      have hslit : (1 : ℂ) + Complex.exp ((θ : ℂ) * Complex.I) ∈ Complex.slitPlane := by
        simpa using one_add_cexp_mem_slitPlane (u := 0) hθ.1 hθ.2
      exact ((continuousAt_cpow_const hslit).comp
        (f := fun θ : ℝ ↦ (1 : ℂ) + Complex.exp ((θ : ℂ) * Complex.I))
        ((continuous_const.add
          (Complex.continuous_exp.comp
            (Complex.continuous_ofReal.mul continuous_const))).continuousAt)).continuousWithinAt
    rw [uIoc_of_le hpi_le, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    exact hcont_on.aestronglyMeasurable measurableSet_Ioo
  have hL_diff : Differentiable ℂ L := by
    intro z₀
    have hderiv := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (𝕜 := ℂ) (a := -Real.pi) (b := Real.pi) (x₀ := z₀)
      (F := fun z θ ↦ ((1 : ℂ) + Complex.exp ((θ : ℂ) * Complex.I)) ^ (a : ℂ) *
        Complex.exp (-z * (θ : ℂ) * Complex.I))
      (F' := fun z θ ↦ ((1 : ℂ) + Complex.exp ((θ : ℂ) * Complex.I)) ^ (a : ℂ) *
        (-(θ : ℂ) * Complex.I * Complex.exp (-z * (θ : ℂ) * Complex.I)))
      (s := Metric.ball z₀ 1) (Metric.ball_mem_nhds z₀ zero_lt_one)
      (bound := fun _ ↦ (2 : ℝ) ^ a * (Real.pi * Real.exp ((‖z₀‖ + 1) * Real.pi)))
      (by
        filter_upwards [Metric.ball_mem_nhds z₀ zero_lt_one] with z _
        exact hmeas_base.mul (by fun_prop : Continuous fun θ : ℝ ↦
          Complex.exp (-z * (θ : ℂ) * Complex.I)).aestronglyMeasurable)
      (by
        rw [intervalIntegrable_iff]
        refine Integrable.mono'
          (integrableOn_const (C := (2 : ℝ) ^ a * Real.exp (‖z₀‖ * Real.pi)) (by simp))
          (hmeas_base.mul (by fun_prop : Continuous fun θ : ℝ ↦
            Complex.exp (-z₀ * (θ : ℂ) * Complex.I)).aestronglyMeasurable) ?_
        filter_upwards [ae_restrict_mem (μ := volume) measurableSet_uIoc] with θ hθ
        rw [uIoc_of_le hpi_le] at hθ
        have hnorm_base : ‖(1 : ℂ) + Complex.exp ((θ : ℂ) * Complex.I)‖ ≤ 2 := by
          calc ‖(1 : ℂ) + Complex.exp ((θ : ℂ) * Complex.I)‖
              ≤ ‖(1 : ℂ)‖ + ‖Complex.exp ((θ : ℂ) * Complex.I)‖ := norm_add_le _ _
            _ = 2 := by simp [Complex.norm_exp_ofReal_mul_I]; norm_num
        have hexp_le : ‖Complex.exp (-z₀ * (θ : ℂ) * Complex.I)‖ ≤ Real.exp (‖z₀‖ * Real.pi) := by
          rw [Complex.norm_exp]
          apply Real.exp_le_exp.mpr
          have hre_le : (-z₀ * (θ : ℂ) * Complex.I).re ≤ ‖-z₀ * (θ : ℂ) * Complex.I‖ :=
            Complex.re_le_norm _
          have hnorm_eq : ‖-z₀ * (θ : ℂ) * Complex.I‖ = ‖z₀‖ * |θ| := by
            simp [Complex.norm_real]
          have hθ_abs : |θ| ≤ Real.pi := abs_le.mpr ⟨hθ.1.le, hθ.2⟩
          nlinarith [norm_nonneg z₀, abs_nonneg θ]
        rw [norm_mul]
        exact mul_le_mul (norm_cpow_ofReal_le_rpow ha hnorm_base) hexp_le
          (norm_nonneg _) (by positivity))
      (hmeas_base.mul (by fun_prop : Continuous fun θ : ℝ ↦
        -(θ : ℂ) * Complex.I * Complex.exp (-z₀ * (θ : ℂ) * Complex.I)).aestronglyMeasurable)
      (by
        refine ae_of_all _ fun θ hθ z hz ↦ ?_
        rw [uIoc_of_le hpi_le] at hθ
        have hθ_abs : |θ| ≤ Real.pi := abs_le.mpr ⟨hθ.1.le, hθ.2⟩
        have hz_dist : ‖z - z₀‖ < 1 := by simpa [dist_eq_norm] using Metric.mem_ball.mp hz
        have hz_norm : ‖z‖ ≤ ‖z₀‖ + 1 := by
          calc ‖z‖ = ‖(z - z₀) + z₀‖ := by ring_nf
            _ ≤ ‖z - z₀‖ + ‖z₀‖ := norm_add_le _ _
            _ ≤ 1 + ‖z₀‖ := by linarith
            _ = ‖z₀‖ + 1 := add_comm _ _
        have hnorm_base : ‖(1 : ℂ) + Complex.exp ((θ : ℂ) * Complex.I)‖ ≤ 2 := by
          calc ‖(1 : ℂ) + Complex.exp ((θ : ℂ) * Complex.I)‖
              ≤ ‖(1 : ℂ)‖ + ‖Complex.exp ((θ : ℂ) * Complex.I)‖ := norm_add_le _ _
            _ = 2 := by simp [Complex.norm_exp_ofReal_mul_I]; norm_num
        have hexp_le : ‖Complex.exp (-z * (θ : ℂ) * Complex.I)‖ ≤
            Real.exp ((‖z₀‖ + 1) * Real.pi) := by
          rw [Complex.norm_exp]
          apply Real.exp_le_exp.mpr
          have hre_le : (-z * (θ : ℂ) * Complex.I).re ≤ ‖-z * (θ : ℂ) * Complex.I‖ :=
            Complex.re_le_norm _
          have hnorm_eq : ‖-z * (θ : ℂ) * Complex.I‖ = ‖z‖ * |θ| := by
            simp [Complex.norm_real]
          nlinarith [norm_nonneg z, abs_nonneg θ]
        rw [norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
          Complex.norm_I, mul_one]
        exact mul_le_mul (norm_cpow_ofReal_le_rpow ha hnorm_base)
          (mul_le_mul hθ_abs hexp_le (norm_nonneg _) Real.pi_pos.le)
          (by positivity) (by positivity))
      intervalIntegrable_const
      (by
        refine ae_of_all _ fun θ _ w _ ↦ ?_
        have hd1 : HasDerivAt (fun u : ℂ ↦ -u * (θ : ℂ) * Complex.I)
            (-(θ : ℂ) * Complex.I) w := by
          simpa [mul_assoc] using ((hasDerivAt_id w).neg.mul_const ((θ : ℂ) * Complex.I))
        exact (hd1.cexp.const_mul _).congr_deriv (by ring))
    exact hderiv.2.differentiableAt.const_mul _
  have hR_diff : Differentiable ℂ R := by
    intro z
    have h1 : DifferentiableAt ℂ (fun w : ℂ ↦ (Complex.Gamma (w + 1))⁻¹) z :=
      DifferentiableAt.comp (g := fun w : ℂ ↦ (Complex.Gamma w)⁻¹) (f := fun w : ℂ ↦ w + 1)
        z (differentiable_inv_Gamma (z + 1)) (differentiableAt_id.add_const (1 : ℂ))
    have h2 : DifferentiableAt ℂ (fun w : ℂ ↦ (Complex.Gamma ((a : ℂ) - w + 1))⁻¹) z :=
      DifferentiableAt.comp (g := fun w : ℂ ↦ (Complex.Gamma w)⁻¹)
        (f := fun w : ℂ ↦ (a : ℂ) - w + 1) z
        (differentiable_inv_Gamma ((a : ℂ) - z + 1))
        ((differentiableAt_const _ |>.sub differentiableAt_id).add_const (1 : ℂ))
    exact ((differentiableAt_const _).mul h1).mul h2
  have heq_on : Set.EqOn L R Set.univ := by
    refine AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq
      (fun z _ ↦ hL_diff.analyticAt z) (fun z _ ↦ hR_diff.analyticAt z)
      isPreconnected_univ (Set.mem_univ (-1 / 2 : ℂ)) ?_
    have hopen : IsOpen {z : ℂ | -1 < z.re ∧ z.re < 0} :=
      (isOpen_lt continuous_const Complex.continuous_re).inter
        (isOpen_lt Complex.continuous_re continuous_const)
    have hmem : {z : ℂ | -1 < z.re ∧ z.re < 0} ∈ 𝓝 (-1 / 2 : ℂ) :=
      hopen.mem_nhds (by norm_num)
    refine Filter.Eventually.frequently ?_
    filter_upwards [nhdsWithin_le_nhds hmem] with z hz
    simpa [L, R] using integral_one_add_cexp_cpow_mul_cexp_of_re_lt_zero ha hz.1 hz.2
  simpa [L, R] using heq_on (Set.mem_univ b)

/-- Cauchy's unit-circle Euler Beta integral: for $a \ge 0$ and $b \in \mathbb{R}$,
$$\frac{1}{2\pi} \int_{-\pi}^{\pi} (1 + \mathrm{e}^{i\theta})^a \mathrm{e}^{-i b \theta}\,d\theta
  = \binom{a}{b}.$$ -/
theorem integral_one_add_cexp_cpow_mul_cexp_gammaChoose {a b : ℝ} (ha : 0 ≤ a) :
    (1 / (2 * (Real.pi : ℂ))) *
        ∫ θ in (-Real.pi)..Real.pi,
          ((1 : ℂ) + Complex.exp ((θ : ℂ) * Complex.I)) ^ (a : ℂ) *
            Complex.exp (-((b : ℂ) * (θ : ℂ) * Complex.I)) =
      (gammaChoose a b : ℂ) := by
  have h := integral_one_add_cexp_cpow_mul_cexp ha (b : ℂ)
  have hrew : (∫ θ in (-Real.pi)..Real.pi,
        ((1 : ℂ) + Complex.exp ((θ : ℂ) * Complex.I)) ^ (a : ℂ) *
          Complex.exp (-((b : ℂ) * (θ : ℂ) * Complex.I))) =
      ∫ θ in (-Real.pi)..Real.pi,
        ((1 : ℂ) + Complex.exp ((θ : ℂ) * Complex.I)) ^ (a : ℂ) *
          Complex.exp (-(b : ℂ) * (θ : ℂ) * Complex.I) := by
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    congr 2; ring
  rw [hrew, h, gammaChoose_def]
  push_cast
  rw [← Complex.Gamma_ofReal, ← Complex.Gamma_ofReal, ← Complex.Gamma_ofReal,
    div_eq_mul_inv, mul_inv]
  push_cast; ring

end Papers.arxiv_2111_02747
