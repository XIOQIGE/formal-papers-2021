module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Łukasz Płociniczak, "On a discrete
   composition of the fractional integral and Caputo derivative", arXiv:2107.10489,
   https://arxiv.org/abs/2107.10489, DOI: https://doi.org/10.1016/j.cnsns.2021.106234. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_10489.MainIntegral

import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

/-!
# Euler–Maclaurin Remainder Bound and Convolution Kernel Asymptotics

Bounds the periodic Bernoulli remainder integral $m \int_1^m \tilde{B}_1(x) f'(x)\,dx$ by
$O(m^{-\alpha} + m^{-(1-\alpha)})$ and combines all Euler–Maclaurin terms to prove
$|S_m - \Gamma(1+\alpha)\Gamma(2-\alpha)| \le C(\alpha)\,m^{-\beta}$
($\beta = \min(\alpha, 1-\alpha)$)
for Łukasz Płociniczak's *On a discrete composition of the fractional integral and Caputo
derivative* (`arXiv:2107.10489`; *Commun. Nonlinear Sci. Numer. Simul.* **108** (2022), 106234).

## Main declarations

* `Papers.arxiv_2107_10489.DiscreteFractional.emDerivRemainderConst`,
  `Papers.arxiv_2107_10489.DiscreteFractional.abs_mul_integral_periodicBernoulli_emKernelDeriv_le`:
  $O(m^{-\alpha} + m^{-(1-\alpha)})$ bound for $m \int_1^m \tilde{B}_1(x) f'(x)\,dx$.
* `Papers.arxiv_2107_10489.DiscreteFractional.kernelAsymConst`,
  `Papers.arxiv_2107_10489.DiscreteFractional.kernelAsymConst_pos`:
  explicit positive asymptotic constant depending only on $\alpha \in (0, 1)$.
* `Papers.arxiv_2107_10489.DiscreteFractional.abs_kernelConvSum_sub_gamma_le`,
  `Papers.arxiv_2107_10489.DiscreteFractional.abs_kernelConvSum_div_gamma_sub_one_le`,
  `Papers.arxiv_2107_10489.DiscreteFractional.tendsto_kernelConvSum`: quantitative $O(m^{-\beta})$
  remainder bound and convergence $S_m \to \Gamma(1+\alpha)\Gamma(2-\alpha)$.

## Source correspondence

* `main.tex` (`arXiv:2107.10489`, Section 2):
  * Periodic Bernoulli remainder bound (lines 203–211):
    `Papers.arxiv_2107_10489.DiscreteFractional.emDerivRemainderConst`,
    `DiscreteFractional.abs_mul_integral_periodicBernoulli_emKernelDeriv_le`.
  * Kernel sum convergence and rate $S_m = \Gamma(1+\alpha)\Gamma(2-\alpha) + O(m^{-\beta})$
    (lines 212–215):
    `Papers.arxiv_2107_10489.DiscreteFractional.abs_kernelConvSum_sub_gamma_le`,
    `Papers.arxiv_2107_10489.DiscreteFractional.abs_kernelConvSum_div_gamma_sub_one_le`,
    `Papers.arxiv_2107_10489.DiscreteFractional.tendsto_kernelConvSum`.
-/

@[expose] public section

open Asymptotics Filter MeasureTheory Set Topology intervalIntegral

namespace Papers.arxiv_2107_10489.DiscreteFractional

private lemma integral_mono_Ioo {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : IntervalIntegrable f volume a b) (hg : IntervalIntegrable g volume a b)
    (h : ∀ x ∈ Ioo a b, f x ≤ g x) :
    (∫ x in a..b, f x) ≤ ∫ x in a..b, g x := by
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  exact setIntegral_mono_on ((intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mp hf)
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mp hg) measurableSet_Ioo h

private lemma integral_nonneg_Ioo {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (h : ∀ x ∈ Ioo a b, 0 ≤ f x) :
    0 ≤ ∫ x in a..b, f x := by
  rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]
  exact setIntegral_nonneg measurableSet_Ioo h

private lemma term1_left_bound {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {m : ℕ} (hm : 4 ≤ m) :
    (m : ℝ) * ∫ y in (1 / (m : ℝ))..(1 / 2 : ℝ),
        α * ((1 - y) ^ (α - 1) - (1 - y + 1 / (m : ℝ)) ^ (α - 1)) *
          (y ^ (1 - α) - (y - 1 / (m : ℝ)) ^ (1 - α)) ≤
      α * (1 - α) * (1 / 2 : ℝ) ^ (α - 2) * (m : ℝ) ^ (-α) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
  have hm4 : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have h1m_pos : 0 < 1 / (m : ℝ) := div_pos one_pos hm_pos
  have h1m_half : 1 / (m : ℝ) ≤ 1 / 2 := by rw [div_le_div_iff₀ hm_pos two_pos]; linarith
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  let hfun : ℝ → ℝ := fun y ↦
    α * ((1 - y) ^ (α - 1) - (1 - y + 1 / (m : ℝ)) ^ (α - 1)) *
      (y ^ (1 - α) - (y - 1 / (m : ℝ)) ^ (1 - α))
  have hc1 : ContinuousOn (fun y : ℝ ↦ (1 - y) ^ (α - 1) - (1 - y + 1 / (m : ℝ)) ^ (α - 1))
      (Icc (1 / (m : ℝ)) (1 / 2)) :=
    (ContinuousOn.rpow_const (by fun_prop) fun y hy ↦ Or.inl (by linarith [hy.2])).sub
      (ContinuousOn.rpow_const (by fun_prop) fun y hy ↦ Or.inl (by linarith [hy.2, h1m_pos]))
  have hc2 : ContinuousOn (fun y : ℝ ↦ y ^ (1 - α) - (y - 1 / (m : ℝ)) ^ (1 - α))
      (Icc (1 / (m : ℝ)) (1 / 2)) :=
    (Continuous.rpow_const (by fun_prop) fun _ ↦ Or.inr h1α.le).continuousOn.sub
      (Continuous.rpow_const (by fun_prop) fun _ ↦ Or.inr h1α.le).continuousOn
  have hi_left : IntervalIntegrable hfun volume (1 / (m : ℝ)) (1 / 2) :=
    ((continuousOn_const.mul hc1).mul hc2).intervalIntegrable_of_Icc h1m_half
  have hdom_int : IntervalIntegrable
      (fun y ↦ (α * (1 - α) * (1 / 2 : ℝ) ^ (α - 2) / (m : ℝ)) *
        (y ^ (1 - α) - (y - 1 / (m : ℝ)) ^ (1 - α))) volume (1 / (m : ℝ)) (1 / 2) :=
    (continuousOn_const.mul hc2).intervalIntegrable_of_Icc h1m_half
  have hmono : ∫ y in (1 / (m : ℝ))..(1 / 2 : ℝ), hfun y ≤
      ∫ y in (1 / (m : ℝ))..(1 / 2 : ℝ),
        (α * (1 - α) * (1 / 2 : ℝ) ^ (α - 2) / (m : ℝ)) *
          (y ^ (1 - α) - (y - 1 / (m : ℝ)) ^ (1 - α)) := by
    refine intervalIntegral.integral_mono_on h1m_half hi_left hdom_int fun y hy ↦ ?_
    have hu_ge : (1 / 2 : ℝ) ≤ 1 - y := by linarith [hy.2]
    have hu_pos : 0 < 1 - y := by linarith
    have hcont2 : ContinuousOn (fun t : ℝ ↦ t ^ (α - 1)) (Icc (1 - y) (1 - y + 1 / (m : ℝ))) :=
      continuousOn_id.rpow_const fun t ht ↦ Or.inl (lt_of_lt_of_le hu_pos ht.1).ne'
    have hderiv2 : ∀ t ∈ Ioo (1 - y) (1 - y + 1 / (m : ℝ)),
        HasDerivAt (fun t : ℝ ↦ t ^ (α - 1)) ((α - 1) * t ^ (α - 2)) t := fun t ht ↦ by
      simpa [show α - 1 - 1 = α - 2 by ring] using
        Real.hasDerivAt_rpow_const (p := α - 1) (Or.inl (lt_trans hu_pos ht.1).ne')
    obtain ⟨η, hη, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ (α - 1)) _
      (by linarith [h1m_pos] : 1 - y < 1 - y + 1 / (m : ℝ)) hcont2 hderiv2
    have hη_pow : η ^ (α - 2) ≤ (1 / 2 : ℝ) ^ (α - 2) :=
      Real.rpow_le_rpow_of_nonpos (by norm_num) (le_trans hu_ge hη.1.le) (by linarith)
    have hdiff1 : (1 - y) ^ (α - 1) - (1 - y + 1 / (m : ℝ)) ^ (α - 1) =
        (1 - α) * η ^ (α - 2) / (m : ℝ) := by
      rw [show 1 - y + 1 / (m : ℝ) - (1 - y) = 1 / (m : ℝ) by ring] at hslope
      have hmul := congrArg (· / (m : ℝ)) hslope.symm
      field_simp [hm_pos.ne'] at hmul ⊢
      linarith
    have hfac2_nn : 0 ≤ y ^ (1 - α) - (y - 1 / (m : ℝ)) ^ (1 - α) :=
      sub_nonneg.mpr (Real.rpow_le_rpow (sub_nonneg.mpr hy.1)
        (sub_le_self _ (by positivity)) h1α.le)
    dsimp only [hfun]
    rw [hdiff1]
    have hm1_le : α * ((1 - α) * η ^ (α - 2) / (m : ℝ)) ≤
        α * (1 - α) * (1 / 2 : ℝ) ^ (α - 2) / (m : ℝ) := by
      calc
        α * ((1 - α) * η ^ (α - 2) / (m : ℝ)) ≤
          α * ((1 - α) * (1 / 2 : ℝ) ^ (α - 2) / (m : ℝ)) := by gcongr
        _ = α * (1 - α) * (1 / 2 : ℝ) ^ (α - 2) / (m : ℝ) := by ring
    exact mul_le_mul_of_nonneg_right hm1_le hfac2_nn
  rw [intervalIntegral.integral_const_mul] at hmono
  have hdiff2 := integral_diff2_half_le hα1 hm
  have hm_le : (m : ℝ) ^ (-1 : ℝ) ≤ (m : ℝ) ^ (-α) :=
    Real.rpow_le_rpow_of_exponent_le hm1 (by linarith)
  rw [Real.rpow_neg_one] at hm_le
  calc
    (m : ℝ) * ∫ y in (1 / (m : ℝ))..(1 / 2 : ℝ), hfun y
      ≤ (m : ℝ) * ((α * (1 - α) * (1 / 2 : ℝ) ^ (α - 2) / (m : ℝ)) *
          ∫ y in (1 / (m : ℝ))..(1 / 2 : ℝ),
            (y ^ (1 - α) - (y - 1 / (m : ℝ)) ^ (1 - α))) :=
        mul_le_mul_of_nonneg_left hmono hm_pos.le
    _ = (α * (1 - α) * (1 / 2 : ℝ) ^ (α - 2) / (m : ℝ)) *
          ((m : ℝ) * ∫ y in (1 / (m : ℝ))..(1 / 2 : ℝ),
            (y ^ (1 - α) - (y - 1 / (m : ℝ)) ^ (1 - α))) := by ring
    _ ≤ (α * (1 - α) * (1 / 2 : ℝ) ^ (α - 2) / (m : ℝ)) * 1 := by gcongr
    _ = α * (1 - α) * (1 / 2 : ℝ) ^ (α - 2) * (m : ℝ)⁻¹ := by ring
    _ ≤ α * (1 - α) * (1 / 2 : ℝ) ^ (α - 2) * (m : ℝ) ^ (-α) := by gcongr

private lemma term1_right_bound {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {m : ℕ} (hm : 4 ≤ m) :
    (m : ℝ) * ∫ y in (1 / 2 : ℝ)..1,
        α * ((1 - y) ^ (α - 1) - (1 - y + 1 / (m : ℝ)) ^ (α - 1)) *
          (y ^ (1 - α) - (y - 1 / (m : ℝ)) ^ (1 - α)) ≤
      (1 - α) * (1 / 4 : ℝ) ^ (-α) * (m : ℝ) ^ (-α) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm4 : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have h1m_pos : 0 < 1 / (m : ℝ) := div_pos one_pos hm_pos
  have h1m_half : 1 / (m : ℝ) ≤ 1 / 2 := by rw [div_le_div_iff₀ hm_pos two_pos]; linarith
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  let g_pow : ℝ → ℝ := fun y ↦ (1 - y) ^ (α - 1) - (1 - y + 1 / (m : ℝ)) ^ (α - 1)
  let hfun : ℝ → ℝ := fun y ↦ α * g_pow y * (y ^ (1 - α) - (y - 1 / (m : ℝ)) ^ (1 - α))
  have h0 : IntervalIntegrable (fun u : ℝ ↦ u ^ (α - 1)) volume 0 (1 / 2) :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have hpow1 : IntervalIntegrable (fun y : ℝ ↦ (1 - y) ^ (α - 1)) volume (1 / 2) 1 := by
    have hs := (h0.comp_sub_left 1).symm
    simpa only [sub_zero, show (1 : ℝ) - 1 / 2 = 1 / 2 by ring] using hs
  have hc_add : ContinuousOn (fun y : ℝ ↦ (1 - y + 1 / (m : ℝ)) ^ (α - 1)) (Icc (1 / 2 : ℝ) 1) :=
    ContinuousOn.rpow_const (by fun_prop) fun y hy ↦ Or.inl (by linarith [hy.2, h1m_pos])
  have hg_int : IntervalIntegrable g_pow volume (1 / 2) 1 :=
    hpow1.sub (hc_add.intervalIntegrable_of_Icc (by norm_num))
  have hc_y : ContinuousOn (fun y : ℝ ↦ y ^ (1 - α) - (y - 1 / (m : ℝ)) ^ (1 - α))
      (Icc (1 / 2 : ℝ) 1) :=
    (Continuous.rpow_const (by fun_prop) fun _ ↦ Or.inr h1α.le).continuousOn.sub
      (Continuous.rpow_const (by fun_prop) fun _ ↦ Or.inr h1α.le).continuousOn
  have hi_right : IntervalIntegrable hfun volume (1 / 2) 1 := by
    refine (hg_int.const_mul α).mul_continuousOn ?_
    rw [uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)]; exact hc_y
  have hdom_int : IntervalIntegrable
      (fun y ↦ α * g_pow y * ((1 - α) * (1 / 4 : ℝ) ^ (-α) / (m : ℝ))) volume (1 / 2) 1 :=
    (hg_int.const_mul α).mul_const _
  have hmono : ∫ y in (1 / 2 : ℝ)..1, hfun y ≤
      ∫ y in (1 / 2 : ℝ)..1, α * g_pow y * ((1 - α) * (1 / 4 : ℝ) ^ (-α) / (m : ℝ)) := by
    refine integral_mono_Ioo (by norm_num) hi_right hdom_int fun y hy ↦ ?_
    have hy_sub_ge : (1 / 4 : ℝ) ≤ y - 1 / (m : ℝ) := by
      have : 1 / (m : ℝ) ≤ 1 / 4 := by rw [div_le_div_iff₀ hm_pos (by norm_num)]; linarith
      linarith [hy.1]
    have hy_sub_pos : 0 < y - 1 / (m : ℝ) := by linarith
    have hmvt := mvt_diff_rpow_Ioo h1α (by linarith) hy_sub_pos
      (by linarith [h1m_pos] : y - 1 / (m : ℝ) < y)
    have heq : (y ^ (1 - α) - (y - 1 / (m : ℝ)) ^ (1 - α)) / (y - (y - 1 / (m : ℝ))) =
        (m : ℝ) * (y ^ (1 - α) - (y - 1 / (m : ℝ)) ^ (1 - α)) := by
      field_simp [hm_pos.ne']; ring_nf
    rw [heq, show 1 - α - 1 = -α by ring] at hmvt
    have hpow_le : (y - 1 / (m : ℝ)) ^ (-α) ≤ (1 / 4 : ℝ) ^ (-α) :=
      Real.rpow_le_rpow_of_nonpos (by norm_num) hy_sub_ge (by linarith)
    have hfac2_le : y ^ (1 - α) - (y - 1 / (m : ℝ)) ^ (1 - α) ≤
        (1 - α) * (1 / 4 : ℝ) ^ (-α) / (m : ℝ) := by
      have h1 : (m : ℝ) * (y ^ (1 - α) - (y - 1 / (m : ℝ)) ^ (1 - α)) ≤
          (1 - α) * (1 / 4 : ℝ) ^ (-α) := by
        linarith [hmvt.2, mul_le_mul_of_nonneg_left hpow_le h1α.le]
      rw [le_div_iff₀ hm_pos]; linarith
    have hg_nn : 0 ≤ g_pow y := sub_nonneg.mpr
      (Real.rpow_le_rpow_of_nonpos (sub_pos.mpr hy.2) (by linarith [h1m_pos]) (by linarith))
    exact mul_le_mul_of_nonneg_left hfac2_le (mul_nonneg hα0.le hg_nn)
  have hg_val : ∫ y in (1 / 2 : ℝ)..1, g_pow y ≤ (m : ℝ) ^ (-α) / α := by
    have hs1 : ∫ y in (1 / 2 : ℝ)..1, (1 - y) ^ (α - 1) =
        ∫ u in (0 : ℝ)..(1 / 2 : ℝ), u ^ (α - 1) := by
      have hc := intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ u ^ (α - 1)) 1
        (a := 1 / 2) (b := 1)
      rw [sub_self, show (1 : ℝ) - 1 / 2 = 1 / 2 by ring] at hc; exact hc
    have hs2 : ∫ y in (1 / 2 : ℝ)..1, (1 - y + 1 / (m : ℝ)) ^ (α - 1) =
        ∫ u in (1 / (m : ℝ))..(1 / 2 + 1 / (m : ℝ)), u ^ (α - 1) := by
      have hc := intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ u ^ (α - 1))
        (1 + 1 / (m : ℝ)) (a := 1 / 2) (b := 1)
      rw [show 1 + 1 / (m : ℝ) - 1 = 1 / (m : ℝ) by ring,
        show 1 + 1 / (m : ℝ) - 1 / 2 = 1 / 2 + 1 / (m : ℝ) by ring] at hc
      calc
        ∫ y in (1 / 2 : ℝ)..1, (1 - y + 1 / (m : ℝ)) ^ (α - 1) =
          ∫ y in (1 / 2 : ℝ)..1, (1 + 1 / (m : ℝ) - y) ^ (α - 1) :=
            intervalIntegral.integral_congr fun y _ ↦ by ring_nf
        _ = _ := hc
    have hi0_1m : IntervalIntegrable (fun u : ℝ ↦ u ^ (α - 1)) volume 0 (1 / (m : ℝ)) :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith)
    have hi1m_12 : IntervalIntegrable (fun u : ℝ ↦ u ^ (α - 1)) volume (1 / (m : ℝ)) (1 / 2) :=
      (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1 / 2) (by linarith)).mono_set (by
        rw [uIcc_of_le h1m_half, uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        exact Icc_subset_Icc_left h1m_pos.le)
    have hi12_top : IntervalIntegrable (fun u : ℝ ↦ u ^ (α - 1))
        volume (1 / 2) (1 / 2 + 1 / (m : ℝ)) :=
      (ContinuousOn.rpow_const (by fun_prop) fun u hu ↦
        Or.inl (by linarith [hu.1])).intervalIntegrable_of_Icc (by linarith)
    have hspA : ∫ u in (0 : ℝ)..(1 / 2 : ℝ), u ^ (α - 1) =
        (∫ u in (0 : ℝ)..(1 / (m : ℝ)), u ^ (α - 1)) +
          ∫ u in (1 / (m : ℝ))..(1 / 2 : ℝ), u ^ (α - 1) :=
      (intervalIntegral.integral_add_adjacent_intervals hi0_1m hi1m_12).symm
    have hspB : ∫ u in (1 / (m : ℝ))..(1 / 2 + 1 / (m : ℝ)), u ^ (α - 1) =
        (∫ u in (1 / (m : ℝ))..(1 / 2 : ℝ), u ^ (α - 1)) +
          ∫ u in (1 / 2 : ℝ)..(1 / 2 + 1 / (m : ℝ)), u ^ (α - 1) :=
      (intervalIntegral.integral_add_adjacent_intervals hi1m_12 hi12_top).symm
    have hnonneg_top : 0 ≤ ∫ u in (1 / 2 : ℝ)..(1 / 2 + 1 / (m : ℝ)), u ^ (α - 1) :=
      intervalIntegral.integral_nonneg (by linarith)
        fun u hu ↦ Real.rpow_nonneg (by linarith [hu.1]) _
    have hhead : ∫ u in (0 : ℝ)..(1 / (m : ℝ)), u ^ (α - 1) = (m : ℝ) ^ (-α) / α := by
      rw [integral_rpow (Or.inl (by linarith : -1 < α - 1)), show α - 1 + 1 = α by ring,
        Real.zero_rpow hα0.ne', sub_zero, one_div, Real.inv_rpow hm_pos.le,
        ← Real.rpow_neg hm_pos.le]
    dsimp only [g_pow]
    rw [intervalIntegral.integral_sub hpow1 (hc_add.intervalIntegrable_of_Icc (by norm_num)),
      hs1, hs2, hspA, hspB]
    linarith
  have hg_nn : 0 ≤ ∫ y in (1 / 2 : ℝ)..1, g_pow y :=
    integral_nonneg_Ioo (by norm_num) fun y hy ↦ sub_nonneg.mpr
      (Real.rpow_le_rpow_of_nonpos (sub_pos.mpr hy.2) (by linarith [h1m_pos]) (by linarith))
  rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul] at hmono
  calc
    (m : ℝ) * ∫ y in (1 / 2 : ℝ)..1, hfun y
      ≤ (m : ℝ) * (α * (∫ y in (1 / 2 : ℝ)..1, g_pow y) *
          ((1 - α) * (1 / 4 : ℝ) ^ (-α) / (m : ℝ))) := mul_le_mul_of_nonneg_left hmono hm_pos.le
    _ = (α * (1 - α) * (1 / 4 : ℝ) ^ (-α)) * (∫ y in (1 / 2 : ℝ)..1, g_pow y) := by
        field_simp [hm_pos.ne']
    _ ≤ (α * (1 - α) * (1 / 4 : ℝ) ^ (-α)) * ((m : ℝ) ^ (-α) / α) := by gcongr
    _ = (1 - α) * (1 / 4 : ℝ) ^ (-α) * (m : ℝ) ^ (-α) := by field_simp [hα0.ne']

private lemma integral_emKernelDeriv_term1_bound {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {m : ℕ} (hm : 4 ≤ m) :
    (m : ℝ) * ∫ y in (1 / (m : ℝ))..1,
        α * ((1 - y) ^ (α - 1) - (1 - y + 1 / (m : ℝ)) ^ (α - 1)) *
          (y ^ (1 - α) - (y - 1 / (m : ℝ)) ^ (1 - α)) ≤
      (α * (1 - α) * (1 / 2 : ℝ) ^ (α - 2) + (1 - α) * (1 / 4 : ℝ) ^ (-α)) * (m : ℝ) ^ (-α) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm4 : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have h1m_pos : 0 < 1 / (m : ℝ) := div_pos one_pos hm_pos
  have h1m_half : 1 / (m : ℝ) ≤ 1 / 2 := by rw [div_le_div_iff₀ hm_pos two_pos]; linarith
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  let hfun : ℝ → ℝ := fun y ↦
    α * ((1 - y) ^ (α - 1) - (1 - y + 1 / (m : ℝ)) ^ (α - 1)) *
      (y ^ (1 - α) - (y - 1 / (m : ℝ)) ^ (1 - α))
  have hc1 : ContinuousOn (fun y : ℝ ↦ (1 - y) ^ (α - 1) - (1 - y + 1 / (m : ℝ)) ^ (α - 1))
      (Icc (1 / (m : ℝ)) (1 / 2)) :=
    (ContinuousOn.rpow_const (by fun_prop) fun y hy ↦ Or.inl (by linarith [hy.2])).sub
      (ContinuousOn.rpow_const (by fun_prop) fun y hy ↦ Or.inl (by linarith [hy.2, h1m_pos]))
  have hc2 : ContinuousOn (fun y : ℝ ↦ y ^ (1 - α) - (y - 1 / (m : ℝ)) ^ (1 - α))
      (Icc (1 / (m : ℝ)) 1) :=
    (Continuous.rpow_const (by fun_prop) fun _ ↦ Or.inr h1α.le).continuousOn.sub
      (Continuous.rpow_const (by fun_prop) fun _ ↦ Or.inr h1α.le).continuousOn
  have hi_left : IntervalIntegrable hfun volume (1 / (m : ℝ)) (1 / 2) :=
    ((continuousOn_const.mul hc1).mul
      (hc2.mono (Icc_subset_Icc_right (by norm_num)))).intervalIntegrable_of_Icc h1m_half
  have hi_right : IntervalIntegrable hfun volume (1 / 2) 1 := by
    have h0 : IntervalIntegrable (fun u : ℝ ↦ u ^ (α - 1)) volume 0 (1 / 2) :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith)
    have hpow : IntervalIntegrable (fun y : ℝ ↦ (1 - y) ^ (α - 1)) volume (1 / 2) 1 := by
      have hs := (h0.comp_sub_left 1).symm
      simpa only [sub_zero, show (1 : ℝ) - 1 / 2 = 1 / 2 by ring] using hs
    have hc_add : ContinuousOn (fun y : ℝ ↦ (1 - y + 1 / (m : ℝ)) ^ (α - 1)) (Icc (1 / 2 : ℝ) 1) :=
      ContinuousOn.rpow_const (by fun_prop) fun y hy ↦ Or.inl (by linarith [hy.2, h1m_pos])
    refine ((hpow.sub
      (hc_add.intervalIntegrable_of_Icc (by norm_num))).const_mul α).mul_continuousOn ?_
    rw [uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)]
    exact hc2.mono (Icc_subset_Icc_left h1m_half)
  rw [← intervalIntegral.integral_add_adjacent_intervals hi_left hi_right, mul_add]
  linarith [term1_left_bound hα0 hα1 hm, term1_right_bound hα0 hα1 hm]

/-- Explicit constant for the periodic Bernoulli Euler–Maclaurin remainder bound. -/
noncomputable def emDerivRemainderConst (α : ℝ) : ℝ :=
  let c1 := α * (1 - α) * (1 / 2 : ℝ) ^ (α - 2) + (1 - α) * (1 / 4 : ℝ) ^ (-α)
  let c2 := (1 - α) * α * (1 / 2 : ℝ) ^ ((1 - α) - 2) + α * (1 / 4 : ℝ) ^ (-(1 - α))
  let small := max
    (|(1 : ℝ) * ∫ x in (1 : ℝ)..1, periodicBernoulli 1 x * emKernelDeriv α 1 x|)
    (max (|(2 : ℝ) * ∫ x in (1 : ℝ)..2, periodicBernoulli 1 x * emKernelDeriv α 2 x|)
         (|(3 : ℝ) * ∫ x in (1 : ℝ)..3, periodicBernoulli 1 x * emKernelDeriv α 3 x|))
  max (max (c1 / 2) (c2 / 2)) ((3 / 2 : ℝ) * small)

/-- Definitional unfolding of `DiscreteFractional.emDerivRemainderConst`. -/
lemma emDerivRemainderConst_def (α : ℝ) :
    emDerivRemainderConst α =
      let c1 := α * (1 - α) * (1 / 2 : ℝ) ^ (α - 2) + (1 - α) * (1 / 4 : ℝ) ^ (-α)
      let c2 := (1 - α) * α * (1 / 2 : ℝ) ^ ((1 - α) - 2) + α * (1 / 4 : ℝ) ^ (-(1 - α))
      let small := max
        (|(1 : ℝ) * ∫ x in (1 : ℝ)..1, periodicBernoulli 1 x * emKernelDeriv α 1 x|)
        (max (|(2 : ℝ) * ∫ x in (1 : ℝ)..2, periodicBernoulli 1 x * emKernelDeriv α 2 x|)
             (|(3 : ℝ) * ∫ x in (1 : ℝ)..3, periodicBernoulli 1 x * emKernelDeriv α 3 x|))
      max (max (c1 / 2) (c2 / 2)) ((3 / 2 : ℝ) * small) := rfl

/-- Nonnegativity of `emDerivRemainderConst α` for every `α : ℝ`. -/
lemma emDerivRemainderConst_nonneg (α : ℝ) : 0 ≤ emDerivRemainderConst α :=
  le_trans (mul_nonneg (by norm_num) (le_max_of_le_left (abs_nonneg _))) (le_max_right _ _)

/-- Quantitative bound on the periodic Bernoulli remainder integral ($0 < \alpha < 1$, $m \ge 1$):
$\bigl|m \int_1^m \tilde{B}_1(x) f'(x)\,dx\bigr| \le
\mathrm{emDerivRemainderConst}(\alpha) \bigl(m^{-\alpha} + m^{-(1-\alpha)}\bigr)$. -/
theorem abs_mul_integral_periodicBernoulli_emKernelDeriv_le {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {m : ℕ} (hm : 1 ≤ m) :
    |(m : ℝ) * ∫ x in (1 : ℝ)..(m : ℝ), periodicBernoulli 1 x * emKernelDeriv α m x| ≤
      emDerivRemainderConst α * ((m : ℝ) ^ (-α) + (m : ℝ) ^ (-(1 - α))) := by
  by_cases hm4 : 4 ≤ m
  · have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hm_le : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have h1m_pos : 0 < 1 / (m : ℝ) := div_pos one_pos hm_pos
    have h1α : 0 < 1 - α := sub_pos.mpr hα1
    have hi_deriv := intervalIntegrable_emKernelDeriv hα0 hα1 hm
    have hpb := abs_integral_periodicBernoulli_one_mul_le hm_le hi_deriv
    have hchange : ∫ x in (1 : ℝ)..(m : ℝ), |emKernelDeriv α m x| =
        (m : ℝ) * ∫ y in (1 / (m : ℝ))..1, |emKernelDeriv α m ((m : ℝ) * y)| := by
      have hc := intervalIntegral.integral_comp_div (fun y ↦ |emKernelDeriv α m ((m : ℝ) * y)|)
        hm_pos.ne' (a := (1 : ℝ)) (b := (m : ℝ))
      simp only [div_self hm_pos.ne'] at hc
      have hcongr : ∫ x in (1 : ℝ)..(m : ℝ), |emKernelDeriv α m x| =
          ∫ x in (1 : ℝ)..(m : ℝ), |emKernelDeriv α m ((m : ℝ) * (x / (m : ℝ)))| :=
        intervalIntegral.integral_congr fun x _ ↦ by rw [mul_div_cancel₀ _ hm_pos.ne']
      rw [hcongr, hc, smul_eq_mul]
    let term1 : ℝ → ℝ → ℝ := fun β y ↦
      β * ((1 - y) ^ (β - 1) - (1 - y + 1 / (m : ℝ)) ^ (β - 1)) *
        (y ^ (1 - β) - (y - 1 / (m : ℝ)) ^ (1 - β))
    have hterm_le : ∀ y ∈ Ioo (1 / (m : ℝ)) 1,
        (m : ℝ) * |emKernelDeriv α m ((m : ℝ) * y)| ≤
          term1 α y + term1 (1 - α) (1 - y + 1 / (m : ℝ)) := by
      intro y hy
      rw [emKernelDeriv_def]
      simp only [mul_div_cancel_left₀ _ hm_pos.ne']
      have ha_nn : 0 ≤ y ^ (1 - α) - (y - 1 / (m : ℝ)) ^ (1 - α) :=
        sub_nonneg.mpr (Real.rpow_le_rpow (sub_nonneg.mpr hy.1.le)
          (sub_le_self _ (by positivity)) h1α.le)
      have hc_nn : 0 ≤ (1 - y + 1 / (m : ℝ)) ^ α - (1 - y) ^ α :=
        sub_nonneg.mpr (Real.rpow_le_rpow (sub_nonneg.mpr hy.2.le) (by linarith [h1m_pos]) hα0.le)
      have hb_abs : |(1 - y + 1 / (m : ℝ)) ^ (α - 1) - (1 - y) ^ (α - 1)| =
          (1 - y) ^ (α - 1) - (1 - y + 1 / (m : ℝ)) ^ (α - 1) := by
        have hle : (1 - y + 1 / (m : ℝ)) ^ (α - 1) ≤ (1 - y) ^ (α - 1) :=
          Real.rpow_le_rpow_of_nonpos (sub_pos.mpr hy.2) (by linarith [h1m_pos]) (by linarith)
        rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
      have hd_abs : |y ^ (-α) - (y - 1 / (m : ℝ)) ^ (-α)| =
          (y - 1 / (m : ℝ)) ^ (-α) - y ^ (-α) := by
        have hle : y ^ (-α) ≤ (y - 1 / (m : ℝ)) ^ (-α) :=
          Real.rpow_le_rpow_of_nonpos (sub_pos.mpr hy.1) (sub_le_self _ (by positivity))
            (by linarith)
        rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
      have h1 : |-(α / (m : ℝ)) * (((1 - y + 1 / (m : ℝ)) ^ (α - 1) - (1 - y) ^ (α - 1)) *
            (y ^ (1 - α) - (y - 1 / (m : ℝ)) ^ (1 - α)))| = (1 / (m : ℝ)) * term1 α y := by
        rw [abs_mul, abs_neg, abs_of_nonneg (div_nonneg hα0.le hm_pos.le),
          abs_mul, hb_abs, abs_of_nonneg ha_nn]
        dsimp only [term1]; ring
      have h2 : |((1 - α) / (m : ℝ)) * (((1 - y + 1 / (m : ℝ)) ^ α - (1 - y) ^ α) *
            (y ^ (-α) - (y - 1 / (m : ℝ)) ^ (-α)))| =
          (1 / (m : ℝ)) * term1 (1 - α) (1 - y + 1 / (m : ℝ)) := by
        rw [abs_mul, abs_of_nonneg (div_nonneg h1α.le hm_pos.le),
          abs_mul, abs_of_nonneg hc_nn, hd_abs]
        dsimp only [term1]
        have hr1 : 1 - (1 - y + 1 / (m : ℝ)) = y - 1 / (m : ℝ) := by ring
        have hr2 : 1 - (1 - y + 1 / (m : ℝ)) + 1 / (m : ℝ) = y := by ring
        have hr3 : 1 - y + 1 / (m : ℝ) - 1 / (m : ℝ) = 1 - y := by ring
        rw [hr2, hr1, hr3, show (1 - α) - 1 = -α by ring, show 1 - (1 - α) = α by ring]
        ring
      calc
        (m : ℝ) * |-(α / (m : ℝ)) * (((1 - y + 1 / (m : ℝ)) ^ (α - 1) - (1 - y) ^ (α - 1)) *
              (y ^ (1 - α) - (y - 1 / (m : ℝ)) ^ (1 - α))) +
            ((1 - α) / (m : ℝ)) * (((1 - y + 1 / (m : ℝ)) ^ α - (1 - y) ^ α) *
              (y ^ (-α) - (y - 1 / (m : ℝ)) ^ (-α)))|
          ≤ (m : ℝ) * ((1 / (m : ℝ)) * term1 α y +
              (1 / (m : ℝ)) * term1 (1 - α) (1 - y + 1 / (m : ℝ))) := by
            refine mul_le_mul_of_nonneg_left ?_ hm_pos.le
            simpa only [h1, h2] using abs_add_le
              (-(α / (m : ℝ)) * (((1 - y + 1 / (m : ℝ)) ^ (α - 1) - (1 - y) ^ (α - 1)) *
                (y ^ (1 - α) - (y - 1 / (m : ℝ)) ^ (1 - α))))
              (((1 - α) / (m : ℝ)) * (((1 - y + 1 / (m : ℝ)) ^ α - (1 - y) ^ α) *
                (y ^ (-α) - (y - 1 / (m : ℝ)) ^ (-α))))
        _ = term1 α y + term1 (1 - α) (1 - y + 1 / (m : ℝ)) := by field_simp [hm_pos.ne']
    have h1m_le : 1 / (m : ℝ) ≤ 1 := div_le_one_of_le₀ hm_le hm_pos.le
    have hi_lhs : IntervalIntegrable (fun y ↦ (m : ℝ) * |emKernelDeriv α m ((m : ℝ) * y)|)
        volume (1 / (m : ℝ)) 1 := by
      have hs := (hi_deriv.abs.comp_mul_left (c := (m : ℝ))).const_mul (m : ℝ)
      simpa only [div_self hm_pos.ne'] using hs
    have hi_term1 : ∀ β : ℝ, 0 < β → β < 1 →
        IntervalIntegrable (term1 β) volume (1 / (m : ℝ)) 1 := fun β hβ0 hβ1 ↦ by
      have h1β : 0 ≤ 1 - β := sub_nonneg.mpr hβ1.le
      have h0 : IntervalIntegrable (fun u : ℝ ↦ u ^ (β - 1)) volume 0 (1 - 1 / (m : ℝ)) :=
        intervalIntegral.intervalIntegrable_rpow' (by linarith)
      have hpow : IntervalIntegrable (fun y : ℝ ↦ (1 - y) ^ (β - 1)) volume (1 / (m : ℝ)) 1 := by
        have hs := (h0.comp_sub_left 1).symm
        simpa only [sub_zero, sub_sub_cancel] using hs
      have hc_add : ContinuousOn (fun y : ℝ ↦ (1 - y + 1 / (m : ℝ)) ^ (β - 1))
          (Icc (1 / (m : ℝ)) 1) :=
        ContinuousOn.rpow_const (by fun_prop) fun y hy ↦ Or.inl (by linarith [hy.2, h1m_pos])
      have hc_y : ContinuousOn (fun y : ℝ ↦ y ^ (1 - β) - (y - 1 / (m : ℝ)) ^ (1 - β))
          (Icc (1 / (m : ℝ)) 1) :=
        (Continuous.rpow_const (by fun_prop) fun _ ↦ Or.inr h1β).continuousOn.sub
          (Continuous.rpow_const (by fun_prop) fun _ ↦ Or.inr h1β).continuousOn
      exact ((hpow.sub (hc_add.intervalIntegrable_of_Icc h1m_le)).const_mul β).mul_continuousOn
        (uIcc_of_le h1m_le ▸ hc_y)
    have hi_term2 : IntervalIntegrable (fun y ↦ term1 (1 - α) (1 - y + 1 / (m : ℝ)))
        volume (1 / (m : ℝ)) 1 := by
      have hcomp := (hi_term1 (1 - α) h1α (by linarith)).comp_sub_left (1 + 1 / (m : ℝ))
      rw [show 1 + 1 / (m : ℝ) - 1 = 1 / (m : ℝ) by ring,
        show 1 + 1 / (m : ℝ) - 1 / (m : ℝ) = 1 by ring] at hcomp
      exact hcomp.symm.congr (fun y _ ↦ by ring_nf)
    have hmono := integral_mono_Ioo h1m_le hi_lhs ((hi_term1 α hα0 hα1).add hi_term2) hterm_le
    have hsym_t2 : ∫ y in (1 / (m : ℝ))..1, term1 (1 - α) (1 - y + 1 / (m : ℝ)) =
        ∫ x in (1 / (m : ℝ))..1, term1 (1 - α) x := by
      have hc := intervalIntegral.integral_comp_sub_left (term1 (1 - α))
        (1 + 1 / (m : ℝ)) (a := 1 / (m : ℝ)) (b := 1)
      rw [show 1 + 1 / (m : ℝ) - 1 = 1 / (m : ℝ) by ring,
        show 1 + 1 / (m : ℝ) - 1 / (m : ℝ) = 1 by ring] at hc
      calc
        ∫ y in (1 / (m : ℝ))..1, term1 (1 - α) (1 - y + 1 / (m : ℝ)) =
          ∫ y in (1 / (m : ℝ))..1, term1 (1 - α) (1 + 1 / (m : ℝ) - y) :=
            intervalIntegral.integral_congr fun y _ ↦ by ring_nf
        _ = _ := hc
    rw [intervalIntegral.integral_add (hi_term1 α hα0 hα1) hi_term2, hsym_t2] at hmono
    have hb1 := integral_emKernelDeriv_term1_bound hα0 hα1 hm4
    have hb2 := integral_emKernelDeriv_term1_bound h1α (by linarith) hm4
    rw [show 1 - (1 - α) = α by ring] at hb2
    have hstep1 : (m : ℝ) * |∫ x in (1 : ℝ)..(m : ℝ), periodicBernoulli 1 x * emKernelDeriv α m x| ≤
        (m : ℝ) * ((1 / 2 : ℝ) * ∫ x in (1 : ℝ)..(m : ℝ), |emKernelDeriv α m x|) :=
      mul_le_mul_of_nonneg_left hpb hm_pos.le
    rw [hchange, ← intervalIntegral.integral_const_mul] at hstep1
    have hprod_le :
        (m : ℝ) * |∫ x in (1 : ℝ)..(m : ℝ), periodicBernoulli 1 x * emKernelDeriv α m x| ≤
        (1 / 2 : ℝ) * ((m : ℝ) * (∫ y in (1 / (m : ℝ))..1, term1 α y) +
          (m : ℝ) * (∫ x in (1 / (m : ℝ))..1, term1 (1 - α) x)) := by
      calc
        (m : ℝ) * |∫ x in (1 : ℝ)..(m : ℝ), periodicBernoulli 1 x * emKernelDeriv α m x|
          ≤ (m : ℝ) * ((1 / 2 : ℝ) *
              ∫ y in (1 / (m : ℝ))..1, (m : ℝ) * |emKernelDeriv α m ((m : ℝ) * y)|) := hstep1
        _ = ((1 / 2 : ℝ) * (m : ℝ)) *
              ∫ y in (1 / (m : ℝ))..1, (m : ℝ) * |emKernelDeriv α m ((m : ℝ) * y)| := by ring
        _ ≤ ((1 / 2 : ℝ) * (m : ℝ)) *
              ((∫ y in (1 / (m : ℝ))..1, term1 α y) +
               ∫ x in (1 / (m : ℝ))..1, term1 (1 - α) x) :=
            mul_le_mul_of_nonneg_left hmono (by positivity)
        _ = (1 / 2 : ℝ) * ((m : ℝ) * (∫ y in (1 / (m : ℝ))..1, term1 α y) +
              (m : ℝ) * (∫ x in (1 / (m : ℝ))..1, term1 (1 - α) x)) := by ring
    have heq_abs :
        |(m : ℝ) * ∫ x in (1 : ℝ)..(m : ℝ), periodicBernoulli 1 x * emKernelDeriv α m x| =
        (m : ℝ) * |∫ x in (1 : ℝ)..(m : ℝ), periodicBernoulli 1 x * emKernelDeriv α m x| := by
      rw [abs_mul, abs_of_nonneg hm_pos.le]
    rw [heq_abs]
    have hc1_le : (α * (1 - α) * (1 / 2 : ℝ) ^ (α - 2) + (1 - α) * (1 / 4 : ℝ) ^ (-α)) / 2 ≤
        emDerivRemainderConst α := (le_max_left _ _).trans (le_max_left _ _)
    have hc2_le : ((1 - α) * α * (1 / 2 : ℝ) ^ ((1 - α) - 2) + α * (1 / 4 : ℝ) ^ (-(1 - α))) / 2 ≤
        emDerivRemainderConst α := (le_max_right _ _).trans (le_max_left _ _)
    have hm_nn0 : 0 ≤ (m : ℝ) ^ (-α) := Real.rpow_nonneg hm_pos.le _
    have hm_nn1 : 0 ≤ (m : ℝ) ^ (-(1 - α)) := Real.rpow_nonneg hm_pos.le _
    calc
      (m : ℝ) * |∫ x in (1 : ℝ)..(m : ℝ), periodicBernoulli 1 x * emKernelDeriv α m x|
        ≤ (1 / 2 : ℝ) * ((m : ℝ) * (∫ y in (1 / (m : ℝ))..1, term1 α y) +
            (m : ℝ) * (∫ x in (1 / (m : ℝ))..1, term1 (1 - α) x)) := hprod_le
      _ ≤ (1 / 2 : ℝ) *
            ((α * (1 - α) * (1 / 2 : ℝ) ^ (α - 2) + (1 - α) * (1 / 4 : ℝ) ^ (-α)) * (m : ℝ) ^ (-α) +
             ((1 - α) * α * (1 / 2 : ℝ) ^ ((1 - α) - 2) + α * (1 / 4 : ℝ) ^ (-(1 - α))) *
               (m : ℝ) ^ (-(1 - α))) := mul_le_mul_of_nonneg_left
            (add_le_add hb1 (by simpa only [term1, show 1 - (1 - α) = α by ring] using hb2))
            (by norm_num)
      _ = ((α * (1 - α) * (1 / 2 : ℝ) ^ (α - 2) + (1 - α) * (1 / 4 : ℝ) ^ (-α)) / 2) *
            (m : ℝ) ^ (-α) +
          (((1 - α) * α * (1 / 2 : ℝ) ^ ((1 - α) - 2) + α * (1 / 4 : ℝ) ^ (-(1 - α))) / 2) *
            (m : ℝ) ^ (-(1 - α)) := by ring
      _ ≤ emDerivRemainderConst α * (m : ℝ) ^ (-α) +
            emDerivRemainderConst α * (m : ℝ) ^ (-(1 - α)) := by gcongr
      _ = emDerivRemainderConst α * ((m : ℝ) ^ (-α) + (m : ℝ) ^ (-(1 - α))) := by ring
  · have hm3 : m ≤ 3 := by omega
    have hpow_ge := pow_neg_sum_ge_two_thirds hα0 hα1 hm hm3
    let v := |(m : ℝ) * ∫ x in (1 : ℝ)..(m : ℝ), periodicBernoulli 1 x * emKernelDeriv α m x|
    have hv_le : v ≤ max
        (|(1 : ℝ) * ∫ x in (1 : ℝ)..1, periodicBernoulli 1 x * emKernelDeriv α 1 x|)
        (max (|(2 : ℝ) * ∫ x in (1 : ℝ)..2, periodicBernoulli 1 x * emKernelDeriv α 2 x|)
             (|(3 : ℝ) * ∫ x in (1 : ℝ)..3, periodicBernoulli 1 x * emKernelDeriv α 3 x|)) := by
      rcases (show m = 1 ∨ m = 2 ∨ m = 3 by omega) with rfl | rfl | rfl
      · simp [v]
      · simp [v]
      · simp [v]
    have hc_ge : (3 / 2 : ℝ) * max
        (|(1 : ℝ) * ∫ x in (1 : ℝ)..1, periodicBernoulli 1 x * emKernelDeriv α 1 x|)
        (max (|(2 : ℝ) * ∫ x in (1 : ℝ)..2, periodicBernoulli 1 x * emKernelDeriv α 2 x|)
             (|(3 : ℝ) * ∫ x in (1 : ℝ)..3, periodicBernoulli 1 x * emKernelDeriv α 3 x|)) ≤
        emDerivRemainderConst α := le_max_right _ _
    have hc_nn : 0 ≤ emDerivRemainderConst α :=
      le_trans (mul_nonneg (by norm_num) (le_trans (abs_nonneg _) hv_le)) hc_ge
    change v ≤ _
    calc
      v = (3 / 2 : ℝ) * v * (2 / 3 : ℝ) := by ring
      _ ≤ emDerivRemainderConst α * ((m : ℝ) ^ (-α) + (m : ℝ) ^ (-(1 - α))) :=
          mul_le_mul (le_trans (mul_le_mul_of_nonneg_left hv_le (by norm_num)) hc_ge)
            hpow_ge (by norm_num) hc_nn

/-! ### Combined Kernel Asymptotic Estimate -/

/-- Explicit positive constant for the $O(m^{-\beta})$ ($\beta = \min(\alpha, 1-\alpha)$)
asymptotic estimate of $S_m - \Gamma(1+\alpha)\Gamma(2-\alpha)$. -/
noncomputable def kernelAsymConst (α : ℝ) : ℝ :=
  2 * (mainIntegralConst α + 1 / 2 + emDerivRemainderConst α) + 1

/-- Definitional unfolding of `DiscreteFractional.kernelAsymConst`. -/
lemma kernelAsymConst_def (α : ℝ) :
    kernelAsymConst α = 2 * (mainIntegralConst α + 1 / 2 + emDerivRemainderConst α) + 1 := rfl

/-- Positivity of `kernelAsymConst α` for every $\alpha \in \mathbb{R}$. -/
theorem kernelAsymConst_pos (α : ℝ) : 0 < kernelAsymConst α := by
  have hm_nn : 0 ≤ mainIntegralConst α := mainIntegralConst_nonneg α
  have he_nn : 0 ≤ emDerivRemainderConst α := emDerivRemainderConst_nonneg α
  unfold kernelAsymConst
  linarith

/-- Quantitative asymptotic estimate for the convolution kernel sum ($0 < \alpha < 1$, $m \ge 1$):
$|S_m - \Gamma(1+\alpha)\Gamma(2-\alpha)| \le \mathrm{kernelAsymConst}(\alpha)\, m^{-\beta}$
where $\beta = \min(\alpha, 1-\alpha)$. -/
theorem abs_kernelConvSum_sub_gamma_le {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {m : ℕ} (hm : 1 ≤ m) :
    |kernelConvSum α m - Real.Gamma (1 + α) * Real.Gamma (2 - α)| ≤
      kernelAsymConst α * (m : ℝ) ^ (-min α (1 - α)) := by
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hEM := kernelConvSum_eq_eulerMaclaurin hα0 hα1 hm
  have h1 := abs_mul_integral_emKernel_sub_gamma_le hα0 hα1 hm
  have h2 := abs_emKernel_boundary_avg_le hα0 hα1 hm
  have h3 := abs_mul_integral_periodicBernoulli_emKernelDeriv_le hα0 hα1 hm
  have hpow1 : (m : ℝ) ^ (-α) ≤ (m : ℝ) ^ (-min α (1 - α)) :=
    Real.rpow_le_rpow_of_exponent_le hm1 (neg_le_neg (min_le_left _ _))
  have hpow2 : (m : ℝ) ^ (-(1 - α)) ≤ (m : ℝ) ^ (-min α (1 - α)) :=
    Real.rpow_le_rpow_of_exponent_le hm1 (neg_le_neg (min_le_right _ _))
  have hpow_sum : (m : ℝ) ^ (-α) + (m : ℝ) ^ (-(1 - α)) ≤ 2 * (m : ℝ) ^ (-min α (1 - α)) := by
    linarith
  have hm_nn : 0 ≤ mainIntegralConst α := mainIntegralConst_nonneg α
  have he_nn : 0 ≤ emDerivRemainderConst α := emDerivRemainderConst_nonneg α
  have hsplit : kernelConvSum α m - Real.Gamma (1 + α) * Real.Gamma (2 - α) =
      ((m : ℝ) * (∫ x in (1 : ℝ)..(m : ℝ), emKernel α m x) -
        Real.Gamma (1 + α) * Real.Gamma (2 - α)) +
      ((m : ℝ) / 2) * (emKernel α m 1 + emKernel α m m) +
      (m : ℝ) * (∫ x in (1 : ℝ)..(m : ℝ), periodicBernoulli 1 x * emKernelDeriv α m x) := by
    linarith
  rw [hsplit]
  have htri : |((m : ℝ) * (∫ x in (1 : ℝ)..(m : ℝ), emKernel α m x) -
          Real.Gamma (1 + α) * Real.Gamma (2 - α)) +
        ((m : ℝ) / 2) * (emKernel α m 1 + emKernel α m m) +
        (m : ℝ) * (∫ x in (1 : ℝ)..(m : ℝ), periodicBernoulli 1 x * emKernelDeriv α m x)| ≤
      |(m : ℝ) * (∫ x in (1 : ℝ)..(m : ℝ), emKernel α m x) -
        Real.Gamma (1 + α) * Real.Gamma (2 - α)| +
      |((m : ℝ) / 2) * (emKernel α m 1 + emKernel α m m)| +
      |(m : ℝ) * (∫ x in (1 : ℝ)..(m : ℝ), periodicBernoulli 1 x * emKernelDeriv α m x)| :=
    (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  have hbound :
      (mainIntegralConst α + 1 / 2 + emDerivRemainderConst α) *
          ((m : ℝ) ^ (-α) + (m : ℝ) ^ (-(1 - α))) ≤
        2 * (mainIntegralConst α + 1 / 2 + emDerivRemainderConst α) *
          (m : ℝ) ^ (-min α (1 - α)) := by
    have hfac : 0 ≤ mainIntegralConst α + 1 / 2 + emDerivRemainderConst α := by linarith
    calc
      (mainIntegralConst α + 1 / 2 + emDerivRemainderConst α) *
          ((m : ℝ) ^ (-α) + (m : ℝ) ^ (-(1 - α)))
        ≤ (mainIntegralConst α + 1 / 2 + emDerivRemainderConst α) *
            (2 * (m : ℝ) ^ (-min α (1 - α))) := mul_le_mul_of_nonneg_left hpow_sum hfac
      _ = 2 * (mainIntegralConst α + 1 / 2 + emDerivRemainderConst α) *
            (m : ℝ) ^ (-min α (1 - α)) := by ring
  have hpow_nn : 0 ≤ (m : ℝ) ^ (-min α (1 - α)) := Real.rpow_nonneg hm_pos.le _
  unfold kernelAsymConst
  linarith [htri, h1, h2, h3, hbound]

/-- Normalized kernel ratio estimate ($0 < \alpha < 1$, $m \ge 1$):
$\bigl|\frac{S_m}{\Gamma(1+\alpha)\Gamma(2-\alpha)} - 1\bigr| \le
\frac{\mathrm{kernelAsymConst}(\alpha)}{\Gamma(1+\alpha)\Gamma(2-\alpha)} m^{-\beta}$. -/
theorem abs_kernelConvSum_div_gamma_sub_one_le {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {m : ℕ} (hm : 1 ≤ m) :
    |kernelConvSum α m / (Real.Gamma (1 + α) * Real.Gamma (2 - α)) - 1| ≤
      (kernelAsymConst α / (Real.Gamma (1 + α) * Real.Gamma (2 - α))) *
        (m : ℝ) ^ (-min α (1 - α)) := by
  have hG1 : 0 < Real.Gamma (1 + α) := Real.Gamma_pos_of_pos (by linarith)
  have hG2 : 0 < Real.Gamma (2 - α) := Real.Gamma_pos_of_pos (by linarith)
  have hG : 0 < Real.Gamma (1 + α) * Real.Gamma (2 - α) := mul_pos hG1 hG2
  have heq : kernelConvSum α m / (Real.Gamma (1 + α) * Real.Gamma (2 - α)) - 1 =
      (kernelConvSum α m - Real.Gamma (1 + α) * Real.Gamma (2 - α)) /
        (Real.Gamma (1 + α) * Real.Gamma (2 - α)) := by
    field_simp [hG1.ne', hG2.ne']
  rw [heq, abs_div, abs_of_pos hG, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (abs_kernelConvSum_sub_gamma_le hα0 hα1 hm) hG.le

/-- Limit of the convolution kernel sum: $S_m \to \Gamma(1+\alpha)\Gamma(2-\alpha)$ as
$m \to \infty$ for $\alpha \in (0, 1)$. -/
theorem tendsto_kernelConvSum {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Tendsto (fun m : ℕ ↦ kernelConvSum α m) atTop
      (𝓝 (Real.Gamma (1 + α) * Real.Gamma (2 - α))) := by
  have hβ : 0 < min α (1 - α) := lt_min hα0 (sub_pos.mpr hα1)
  have hlim : Tendsto (fun m : ℕ ↦ kernelAsymConst α * (m : ℝ) ^ (-min α (1 - α)))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using
      ((tendsto_rpow_neg_atTop hβ).comp tendsto_natCast_atTop_atTop).const_mul (kernelAsymConst α)
  rw [Metric.tendsto_atTop] at hlim ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hlim ε hε
  refine ⟨max N 1, fun m hm ↦ ?_⟩
  rw [Real.dist_eq]
  have hbd := abs_kernelConvSum_sub_gamma_le hα0 hα1 (le_trans (le_max_right N 1) hm)
  have hN' := hN m (le_trans (le_max_left N 1) hm)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (le_trans (abs_nonneg _) hbd)] at hN'
  exact hbd.trans_lt hN'

end Papers.arxiv_2107_10489.DiscreteFractional
