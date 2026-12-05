module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luca Cocconi, Guillaume Salbreux, Gunnar
   Pruessner, "Scaling of Entropy Production under Coarse Graining in Active Disordered Media",
   arXiv:2109.05288 (v2), https://arxiv.org/abs/2109.05288, DOI:
   https://doi.org/10.1103/PhysRevE.105.L042601. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2109_05288.SpectralCorrelation
public import Mathlib.Analysis.Asymptotics.Defs

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.ComplexTransform
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.SpecialFunctions.OrdinaryHypergeometric

/-!
# Exact Hypergeometric Interface Correlation, Asymptotics, and Erratum #5

Completes Appendix C.2 (`supp.tex:1369-1398`) of Cocconi, Salbreux, and Pruessner,
*"Scaling of Entropy Production under Coarse Graining in Active Disordered Media"*,
`arXiv:2109.05288v2` (2021), DOI `10.1103/PhysRevE.105.L042601`:

* `integral_Ioo_one_sub_sq_mul_pow_even`, `integral_Ioo_one_sub_sq_mul_pow_odd`,
  `erratum_theta_beta_denom_counterexample`: exact Beta-weighted cosine-moment integrals for
  `eq:theta_int_interm` (Eq. (S68), `supp.tex:1370`) refuting `\Gamma(n + d/2 - 1)`
  in favor of `\Gamma(n + (d - 1)/2)`.
* `regularizedInterfaceCorrIntegral_eq_exact`: closed-form hypergeometric identity (`eq:regul_corr`,
  Eq. (S69), `supp.tex:1372`) relating `regularizedInterfaceCorrIntegral` and
  `regularizedInterfaceCorrExact` for all `3 ≤ d`, `η < d`, `0 < β`.
* `regularizedInterfaceCorrExact_d2_eq`: exact equivalence at `d = 2` (`supp.tex`) between
  `regularizedInterfaceCorrExact 2` and `regularizedInterfaceCorrD2Exact`.
* `regularizedInterfaceCorrAsymptCoeff`, `regularizedInterfaceCorrExact_isBigO_sub`,
  `regularizedInterfaceCorrExact_isBigO`, `regularizedInterfaceCorrExact_eta_one_isBigO`,
  `regularizedInterfaceCorrExact_tendsto_mul_rpow`,
  `erratum_asympt_sign_and_pole`: DLMF 15.8.2 large-separation asymptotics (`eq:asympt_sypergeom`,
  Eq. (S71), `supp.tex:1377-1383`) identifying the `(-z)^{-a}` sign error and the `η = 1`
  Gamma pole / `|r|^{-d}` decay exception (`supp.tex:1414`).
-/

public section

noncomputable section

namespace Papers.arxiv_2109_05288

open MeasureTheory ProbabilityTheory Real Set Filter Asymptotics Polynomial
open scoped BigOperators Topology

/-! ### 1. Beta Moment Integrals and Erratum #5.1 (`eq:theta_int_interm`) -/

section BetaMoments

private lemma integrableOn_Ioo_one_sub_sq_mul_pow (d : ℕ) (hd : 3 ≤ d) (n : ℕ) :
    IntegrableOn (fun u : ℝ ↦ (1 - u ^ 2) ^ (((d : ℝ) - 4) / 2) * u ^ n) (Ioo (-1 : ℝ) 1) := by
  have hd2 : 0 < ((d : ℝ) - 2) / 2 := by linarith [show (3 : ℝ) ≤ d by exact_mod_cast hd]
  refine (TauCeti.integrableOn_Ioo_one_sub_sq_rpow hd2).mono'
    (ContinuousOn.aestronglyMeasurable (by
      refine (ContinuousOn.rpow_const (by fun_prop) fun u hu ↦ Or.inl ?_).mul (by fun_prop)
      nlinarith [hu.1, hu.2]) measurableSet_Ioo)
    (ae_restrict_mem measurableSet_Ioo |>.mono fun u hu ↦ ?_)
  have h1u : 0 ≤ (1 - u ^ 2) ^ (((d : ℝ) - 4) / 2) :=
    Real.rpow_nonneg (by nlinarith [hu.1, hu.2]) _
  have hun : |u ^ n| ≤ 1 := by
    rw [abs_pow]; exact pow_le_one₀ (abs_nonneg u) (abs_le.mpr ⟨hu.1.le, hu.2.le⟩)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h1u, show ((d : ℝ) - 2) / 2 - 1 =
      ((d : ℝ) - 4) / 2 by ring]
  exact mul_le_of_le_one_right h1u hun

/-- Exact odd-moment cancellation on `(-1, 1)`. -/
theorem integral_Ioo_one_sub_sq_mul_pow_odd (d : ℕ) (_hd : 3 ≤ d) (n : ℕ) :
    ∫ u in Ioo (-1 : ℝ) 1, (1 - u ^ 2) ^ (((d : ℝ) - 4) / 2) * u ^ (2 * n + 1) = 0 := by
  let f : ℝ → ℝ := fun u ↦ (1 - u ^ 2) ^ (((d : ℝ) - 4) / 2) * u ^ (2 * n + 1)
  have hneg : ∫ u in Ioo (-1 : ℝ) 1, f (-u) = ∫ u in Ioo (-1 : ℝ) 1, f u := by
    have hpre := (Measure.measurePreserving_neg volume).setIntegral_preimage_emb
      (MeasurableEquiv.neg ℝ).measurableEmbedding f (Ioo (-1 : ℝ) 1)
    rwa [show (Neg.neg ⁻¹' Ioo (-1 : ℝ) 1) = Ioo (-1 : ℝ) 1 by ext x; simp [and_comm]] at hpre
  have hodd : ∫ u in Ioo (-1 : ℝ) 1, f (-u) = -∫ u in Ioo (-1 : ℝ) 1, f u := by
    rw [← integral_neg]; refine setIntegral_congr_fun measurableSet_Ioo fun u _ ↦ ?_
    dsimp [f]; simp only [neg_sq, Odd.neg_pow (Nat.odd_iff.mpr (by omega) : Odd (2 * n + 1))]; ring
  linarith

/-- Exact even-moment Beta integral for `u = cos θ` (`eq:theta_int_interm`, Eq. (S68),
`supp.tex:1370`). -/
theorem integral_Ioo_one_sub_sq_mul_pow_even (d : ℕ) (hd : 3 ≤ d) (n : ℕ) :
    ∫ u in Ioo (-1 : ℝ) 1, (1 - u ^ 2) ^ (((d : ℝ) - 4) / 2) * u ^ (2 * n) =
      Real.Gamma ((d : ℝ) / 2 - 1) * Real.Gamma ((n : ℝ) + 1 / 2) /
        Real.Gamma ((n : ℝ) + ((d : ℝ) - 1) / 2) := by
  let f : ℝ → ℝ := fun u ↦ (1 - u ^ 2) ^ (((d : ℝ) - 4) / 2) * u ^ (2 * n)
  have hf_int := integrableOn_Ioo_one_sub_sq_mul_pow d hd (2 * n)
  have hf_neg : ∫ u in Ioo (-1 : ℝ) 0, f u = ∫ u in Ioo (0 : ℝ) 1, f u := by
    have hpre := (Measure.measurePreserving_neg volume).setIntegral_preimage_emb
      (MeasurableEquiv.neg ℝ).measurableEmbedding f (Ioo (0 : ℝ) 1)
    rw [show (Neg.neg ⁻¹' Ioo (0 : ℝ) 1) = Ioo (-1 : ℝ) 0 by ext x; simp [and_comm]] at hpre
    rw [← hpre]; refine setIntegral_congr_fun measurableSet_Ioo fun u _ ↦ ?_
    dsimp [f]; simp only [neg_sq, Even.neg_pow (even_two_mul n)]
  have hsplit : ∫ u in Ioo (-1 : ℝ) 1, f u = 2 * ∫ u in Ioo (0 : ℝ) 1, f u := by
    have h1 : IntervalIntegrable f volume (-1) 0 :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).mpr
        (hf_int.mono_set (Ioo_subset_Ioo le_rfl (by norm_num)))
    have h2 : IntervalIntegrable f volume 0 1 :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr
        (hf_int.mono_set (Ioo_subset_Ioo (by norm_num) le_rfl))
    rw [← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      ← intervalIntegral.integral_add_adjacent_intervals h1 h2,
      intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 0), integral_Ioc_eq_integral_Ioo,
      intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo, hf_neg, two_mul]
  have hsq_img : ((fun u : ℝ ↦ u ^ 2) '' Ioo (0 : ℝ) 1) = Ioo (0 : ℝ) 1 := by
    ext t; refine ⟨?_, fun ht ↦ ⟨√t, ⟨Real.sqrt_pos.mpr ht.1,
      (Real.sqrt_lt' one_pos).mpr (by simpa using ht.2)⟩, Real.sq_sqrt ht.1.le⟩⟩
    rintro ⟨u, hu, rfl⟩; exact ⟨sq_pos_of_pos hu.1, by nlinarith [hu.1, hu.2]⟩
  have hsq_inj : InjOn (fun u : ℝ ↦ u ^ 2) (Ioo (0 : ℝ) 1) := fun a ha b hb hab ↦ by
    nlinarith [ha.1, hb.1]
  have hsub : ∫ t in Ioo (0 : ℝ) 1, t ^ ((n : ℝ) + 1 / 2 - 1) * (1 - t) ^ (((d : ℝ) / 2 - 1) - 1) =
      2 * ∫ u in Ioo (0 : ℝ) 1, f u := by
    conv_lhs =>
      rw [← hsq_img, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
        (fun u _ ↦ (hasDerivAt_pow 2 u).hasDerivWithinAt) hsq_inj]
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun u (hu : 0 < u ∧ u < 1) ↦ ?_
    dsimp [f]; rw [pow_one, abs_of_pos (mul_pos two_pos hu.1),
      show (u ^ 2) ^ ((n : ℝ) + 1 / 2 - 1) = u ^ (((2 * n : ℕ) : ℝ) - 1) by
        rw [← Real.rpow_natCast u 2, ← Real.rpow_mul hu.1.le, Nat.cast_ofNat]
        congr 1; push_cast; ring,
      show ((d : ℝ) / 2 - 1) - 1 = ((d : ℝ) - 4) / 2 by ring]
    have hpow : u * u ^ (((2 * n : ℕ) : ℝ) - 1) = u ^ (2 * n) := by
      nth_rw 1 [← Real.rpow_one u]; rw [← Real.rpow_add hu.1, add_sub_cancel, Real.rpow_natCast]
    calc 2 * u * (u ^ (((2 * n : ℕ) : ℝ) - 1) * (1 - u ^ 2) ^ (((d : ℝ) - 4) / 2))
        = 2 * ((1 - u ^ 2) ^ (((d : ℝ) - 4) / 2) * (u * u ^ (((2 * n : ℕ) : ℝ) - 1))) := by ring
      _ = 2 * ((1 - u ^ 2) ^ (((d : ℝ) - 4) / 2) * u ^ (2 * n)) := by rw [hpow]
  have hd_pos : 0 < (d : ℝ) / 2 - 1 := by linarith [show (3 : ℝ) ≤ d by exact_mod_cast hd]
  rw [hsplit, ← hsub, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    TauCeti.integral_rpow_mul_one_sub_rpow (by positivity : 0 < (n : ℝ) + 1 / 2) hd_pos,
    ProbabilityTheory.beta, mul_comm (Real.Gamma ((n : ℝ) + 1 / 2)),
    show (n : ℝ) + 1 / 2 + ((d : ℝ) / 2 - 1) = (n : ℝ) + ((d : ℝ) - 1) / 2 by ring]

/-- **Beta denominator repair (`eq:theta_int_interm`, Eq. (S68), `supp.tex:1370`)**: the paper
wrote
`\Gamma(n + d/2 - 1)` instead of `\Gamma(n + (d - 1)/2)` in the Beta denominator. At `d = 4`,
neither the `n = 0` integral nor the `n = 1 / n = 0` ratio (even up to proportionality) matches. -/
theorem erratum_theta_beta_denom_counterexample :
    (∫ u in Ioo (-1 : ℝ) 1, (1 - u ^ 2) ^ ((((4 : ℕ) : ℝ) - 4) / 2) * u ^ (2 * 0)) ≠
      Real.Gamma (((4 : ℕ) : ℝ) / 2 - 1) * Real.Gamma ((0 : ℝ) + 1 / 2) /
        Real.Gamma ((0 : ℝ) + ((4 : ℕ) : ℝ) / 2 - 1) ∧
    ∀ κ : ℝ, ¬ (
      (∫ u in Ioo (-1 : ℝ) 1, (1 - u ^ 2) ^ ((((4 : ℕ) : ℝ) - 4) / 2) * u ^ (2 * 0)) =
        κ * (Real.Gamma (((4 : ℕ) : ℝ) / 2 - 1) * Real.Gamma ((0 : ℝ) + 1 / 2) /
          Real.Gamma ((0 : ℝ) + ((4 : ℕ) : ℝ) / 2 - 1)) ∧
      (∫ u in Ioo (-1 : ℝ) 1, (1 - u ^ 2) ^ ((((4 : ℕ) : ℝ) - 4) / 2) * u ^ (2 * 1)) =
        κ * (Real.Gamma (((4 : ℕ) : ℝ) / 2 - 1) * Real.Gamma ((1 : ℝ) + 1 / 2) /
          Real.Gamma ((1 : ℝ) + ((4 : ℕ) : ℝ) / 2 - 1))) := by
  have hG32 : Real.Gamma (3 / 2 : ℝ) = √Real.pi / 2 := by
    rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]; ring
  have hG52 : Real.Gamma (5 / 2 : ℝ) = 3 * √Real.pi / 4 := by
    rw [show (5 / 2 : ℝ) = 3 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num), hG32]; ring
  have hsq : √Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hi0 : ∫ u in Ioo (-1 : ℝ) 1, (1 - u ^ 2) ^ ((((4 : ℕ) : ℝ) - 4) / 2) * u ^ (2 * 0) = 2 := by
    rw [integral_Ioo_one_sub_sq_mul_pow_even 4 (by omega) 0]
    norm_num; rw [Real.Gamma_one_half_eq, hG32]; field_simp [hsq]
  have hi1 : ∫ u in Ioo (-1 : ℝ) 1, (1 - u ^ 2) ^ ((((4 : ℕ) : ℝ) - 4) / 2) * u ^ (2 * 1) =
      2 / 3 := by
    rw [integral_Ioo_one_sub_sq_mul_pow_even 4 (by omega) 1]
    norm_num; rw [hG32, hG52]; field_simp [hsq]; norm_num
  have hp0 : Real.Gamma (((4 : ℕ) : ℝ) / 2 - 1) * Real.Gamma ((0 : ℝ) + 1 / 2) /
      Real.Gamma ((0 : ℝ) + ((4 : ℕ) : ℝ) / 2 - 1) = √Real.pi := by
    norm_num [Real.Gamma_one_half_eq]
  have hp1 : Real.Gamma (((4 : ℕ) : ℝ) / 2 - 1) * Real.Gamma ((1 : ℝ) + 1 / 2) /
      Real.Gamma ((1 : ℝ) + ((4 : ℕ) : ℝ) / 2 - 1) = √Real.pi / 2 := by
    norm_num; rw [hG32]
  have hpi : (2 : ℝ) ≠ √Real.pi := by
    intro h; have := congrArg (· ^ 2) h; rw [Real.sq_sqrt Real.pi_pos.le] at this
    linarith [Real.pi_lt_four]
  refine ⟨by rw [hi0, hp0]; exact hpi, ?_⟩
  rintro κ ⟨h0, h1⟩; rw [hi0, hp0] at h0; rw [hi1, hp1] at h1; linarith

end BetaMoments

/-! ### 2. Exact Hypergeometric Evaluation (`eq:regul_corr`) and `d = 2` Match -/

section ExactHypergeometric

private lemma ascPochhammer_eval_two_mul {K : Type*} [Field K] [CharZero K] (a : K) (k : ℕ) :
    (ascPochhammer K (2 * k)).eval a =
      (2 : K) ^ (2 * k) * (ascPochhammer K k).eval (a / 2) *
        (ascPochhammer K k).eval ((a + 1) / 2) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, ascPochhammer_succ_eval,
      ascPochhammer_succ_eval, ih, ascPochhammer_succ_eval, ascPochhammer_succ_eval]
    push_cast; field_simp; ring

private lemma ascPochhammer_eval_one (n : ℕ) :
    (ascPochhammer ℝ n).eval 1 = (Nat.factorial n : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_eval, ih, Nat.factorial_succ, Nat.cast_mul]; push_cast; ring

private lemma two_mul_factorial_eq (k : ℕ) :
    (Nat.factorial (2 * k) : ℝ) =
      (2 : ℝ) ^ (2 * k) * (ascPochhammer ℝ k).eval (1 / 2) * (Nat.factorial k : ℝ) := by
  simpa [ascPochhammer_eval_one, one_add_one_eq_two, div_self (two_ne_zero : (2 : ℝ) ≠ 0)] using
    ascPochhammer_eval_two_mul (1 : ℝ) k

private lemma ascPochhammer_eval_pos {a : ℝ} (ha : 0 < a) (k : ℕ) :
    0 < (ascPochhammer ℝ k).eval a := by
  induction k with
  | zero => simp
  | succ k ih => rw [ascPochhammer_succ_eval]; exact mul_pos ih (by positivity)

private lemma ofReal_ascPochhammer_eval (a : ℝ) (n : ℕ) :
    (((ascPochhammer ℝ n).eval a : ℝ) : ℂ) = (ascPochhammer ℂ n).eval (a : ℂ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, Complex.ofReal_mul, Complex.ofReal_add,
      Complex.ofReal_natCast, ih]

private def imagStrip : Set ℂ := {w : ℂ | -1 / 2 < w.im ∧ w.im < 1 / 2}

private lemma isOpen_imagStrip : IsOpen imagStrip :=
  (isOpen_lt continuous_const Complex.continuous_im).inter
    (isOpen_lt Complex.continuous_im continuous_const)

private lemma isPreconnected_imagStrip : IsPreconnected imagStrip := by
  refine Convex.isPreconnected fun x hx y hy a b ha hb hab ↦ ?_
  simp only [imagStrip, mem_ofPred_eq, Complex.add_im, Complex.real_smul, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] at hx hy ⊢
  by_cases ha0 : a = 0
  · subst ha0; rw [zero_add] at hab; subst hab; simpa using hy
  · by_cases hb0 : b = 0
    · subst hb0; rw [add_zero] at hab; subst hab; simpa using hx
    · have hap : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      have hbp : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
      refine ⟨by nlinarith, by nlinarith⟩

private lemma neg_sq_re_lt_half_of_mem {w : ℂ} (hw : w ∈ imagStrip) : (-(w ^ 2)).re < 1 / 2 := by
  simp only [Complex.neg_re, sq, Complex.mul_re]; nlinarith [hw.1, hw.2, sq_nonneg w.re]

private lemma re_one_sub_I_mul_mul_gt_half {w : ℂ} (hw : w ∈ imagStrip) {u : ℝ}
    (hu : u ∈ Ioo (-1 : ℝ) 1) : 1 / 2 < (1 - Complex.I * w * (u : ℂ)).re := by
  simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, zero_sub]
  nlinarith [hw.1, hw.2, hu.1, hu.2]

private lemma re_one_add_I_mul_gt_half {w : ℂ} (hw : w ∈ imagStrip) :
    1 / 2 < (1 + Complex.I * w).re := by
  simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul,
    one_mul, zero_sub]
  linarith [hw.2]

private lemma re_one_sub_I_mul_gt_half {w : ℂ} (hw : w ∈ imagStrip) :
    1 / 2 < (1 - Complex.I * w).re := by
  simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul,
    one_mul, zero_sub]
  linarith [hw.1]

private lemma Ioo_laplace_integral_eq_pfaff (d : ℕ) (hd : 3 ≤ d) {α : ℝ} (hα : 0 < α)
    (y : ℝ) :
    (∫ u in Ioo (-1 : ℝ) 1, (((1 - u ^ 2) ^ (((d : ℝ) - 4) / 2) : ℝ) : ℂ) *
        ((1 - Complex.I * (y : ℂ) * (u : ℂ)) ^ (-(α : ℂ)))) =
      ((√Real.pi * Real.Gamma ((d : ℝ) / 2 - 1) / Real.Gamma (((d : ℝ) - 1) / 2) : ℝ) : ℂ) *
        Complex.ordinaryHypergeometricPfaff (((α / 2 : ℝ) : ℂ)) ((((α + 1) / 2 : ℝ) : ℂ))
          ((((d : ℝ) - 1) / 2 : ℝ) : ℂ) (-((y : ℂ) ^ 2)) := by
  let gR (u : ℝ) : ℝ := (1 - u ^ 2) ^ (((d : ℝ) - 4) / 2)
  let G (w : ℂ) : ℂ := ∫ u in Ioo (-1 : ℝ) 1, (gR u : ℂ) *
    ((1 - Complex.I * w * (u : ℂ)) ^ (-(α : ℂ)))
  let c0 : ℝ := √Real.pi * Real.Gamma ((d : ℝ) / 2 - 1) / Real.Gamma (((d : ℝ) - 1) / 2)
  let H (w : ℂ) : ℂ := (c0 : ℂ) * Complex.ordinaryHypergeometricPfaff (((α / 2 : ℝ) : ℂ))
    ((((α + 1) / 2 : ℝ) : ℂ)) ((((d : ℝ) - 1) / 2 : ℝ) : ℂ) (-(w ^ 2))
  have hd2 : 0 < ((d : ℝ) - 2) / 2 := by linarith [show (3 : ℝ) ≤ d by exact_mod_cast hd]
  have hd_half : 0 < (d : ℝ) / 2 - 1 := by linarith [show (3 : ℝ) ≤ d by exact_mod_cast hd]
  have hc_pos : 0 < ((d : ℝ) - 1) / 2 := by linarith [show (3 : ℝ) ≤ d by exact_mod_cast hd]
  have hc_ne : ∀ n : ℕ, ((((d : ℝ) - 1) / 2 : ℝ) : ℂ) + n ≠ 0 := fun n ↦ by
    exact_mod_cast (by positivity : ((d : ℝ) - 1) / 2 + n ≠ 0)
  have hg_pos (u : ℝ) (hu : u ∈ Ioo (-1 : ℝ) 1) : 0 ≤ gR u :=
    Real.rpow_nonneg (by nlinarith [hu.1, hu.2]) _
  have hg_int : IntegrableOn gR (Ioo (-1 : ℝ) 1) := by
    simpa [gR, show (((d : ℝ) - 4) / 2 : ℝ) = ((d : ℝ) - 2) / 2 - 1 by ring] using
      TauCeti.integrableOn_Ioo_one_sub_sq_rpow hd2
  have hG_ana : AnalyticOnNhd ℂ G imagStrip := by
    refine DifferentiableOn.analyticOnNhd (fun w₀ hw₀ ↦ ?_) isOpen_imagStrip
    let ε : ℝ := min (w₀.im + 1 / 2) (1 / 2 - w₀.im) / 2
    have hε : 0 < ε := half_pos (lt_min (by linarith [hw₀.1]) (by linarith [hw₀.2]))
    have hball_sub : Metric.ball w₀ ε ⊆ imagStrip := fun w hw ↦ by
      have him : |w.im - w₀.im| ≤ ‖w - w₀‖ := by
        simpa [Complex.sub_im] using Complex.abs_im_le_norm (w - w₀)
      have hlt := abs_lt.mp (him.trans_lt (dist_eq_norm w w₀ ▸ Metric.mem_ball.mp hw))
      dsimp only [ε] at hlt
      exact ⟨by linarith [hlt.1, hw₀.1, min_le_left (w₀.im + 1 / 2) (1 / 2 - w₀.im)],
        by linarith [hlt.2, hw₀.2, min_le_right (w₀.im + 1 / 2) (1 / 2 - w₀.im)]⟩
    let F (w : ℂ) (u : ℝ) : ℂ := (gR u : ℂ) * ((1 - Complex.I * w * (u : ℂ)) ^ (-(α : ℂ)))
    let F' (w : ℂ) (u : ℝ) : ℂ := (gR u : ℂ) * ((α : ℂ) * Complex.I * (u : ℂ) *
      ((1 - Complex.I * w * (u : ℂ)) ^ (-(α : ℂ) - 1)))
    have hF_meas (w : ℂ) (hw : w ∈ Metric.ball w₀ ε) :
        AEStronglyMeasurable (F w) (volume.restrict (Ioo (-1 : ℝ) 1)) := by
      refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo
      refine (Complex.continuous_ofReal.continuousOn.comp
        (ContinuousOn.rpow_const (by fun_prop) fun u hu ↦ Or.inl (by nlinarith [hu.1, hu.2]))
        (mapsTo_univ _ _)).mul (ContinuousOn.cpow (by fun_prop) continuousOn_const fun u hu ↦
          Or.inl (by linarith [re_one_sub_I_mul_mul_gt_half (hball_sub hw) hu]))
    have hF_int : Integrable (F w₀) (volume.restrict (Ioo (-1 : ℝ) 1)) := by
      refine (hg_int.const_mul ((1 / 2 : ℝ) ^ (-α))).mono' (hF_meas w₀ (Metric.mem_ball_self hε))
        (ae_restrict_mem measurableSet_Ioo |>.mono fun u hu ↦ ?_)
      have hre := re_one_sub_I_mul_mul_gt_half hw₀ hu
      have hnorm : (1 / 2 : ℝ) ≤ ‖1 - Complex.I * w₀ * (u : ℂ)‖ :=
        hre.le.trans (Complex.re_le_norm _)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hg_pos u hu), mul_comm,
        show -(α : ℂ) = ((-α : ℝ) : ℂ) by simp, Complex.norm_cpow_real]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos (by norm_num) hnorm
        (by linarith)) (hg_pos u hu)
    have hF'_meas : AEStronglyMeasurable (F' w₀) (volume.restrict (Ioo (-1 : ℝ) 1)) := by
      refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo
      have hc1 : ContinuousOn (fun u : ℝ ↦ (gR u : ℂ)) (Ioo (-1 : ℝ) 1) :=
        Complex.continuous_ofReal.continuousOn.comp
          (ContinuousOn.rpow_const (by fun_prop) fun u hu ↦ Or.inl (by nlinarith [hu.1, hu.2]))
          (mapsTo_univ _ _)
      have hc2 : ContinuousOn (fun u : ℝ ↦ (α : ℂ) * Complex.I * (u : ℂ)) (Ioo (-1 : ℝ) 1) :=
        (continuous_const.mul Complex.continuous_ofReal).continuousOn
      have hc3 : ContinuousOn (fun u : ℝ ↦ (1 - Complex.I * w₀ * (u : ℂ)) ^ (-(α : ℂ) - 1))
          (Ioo (-1 : ℝ) 1) :=
        ContinuousOn.cpow (by fun_prop) continuousOn_const fun u hu ↦
          Or.inl (by linarith [re_one_sub_I_mul_mul_gt_half hw₀ hu])
      exact hc1.mul (hc2.mul hc3)
    let bound (u : ℝ) : ℝ := (|α| * (1 / 2 : ℝ) ^ (-(α + 1))) * gR u
    have hbound : ∀ᵐ u ∂volume.restrict (Ioo (-1 : ℝ) 1), ∀ w ∈ Metric.ball w₀ ε,
        ‖F' w u‖ ≤ bound u := by
      refine ae_restrict_mem measurableSet_Ioo |>.mono fun u hu w hw ↦ ?_
      have hre := re_one_sub_I_mul_mul_gt_half (hball_sub hw) hu
      have hnorm : (1 / 2 : ℝ) ≤ ‖1 - Complex.I * w * (u : ℂ)‖ :=
        hre.le.trans (Complex.re_le_norm _)
      have hpow : ‖(1 - Complex.I * w * (u : ℂ)) ^ (-(α : ℂ) - 1)‖ ≤ (1 / 2 : ℝ) ^ (-(α + 1)) := by
        rw [show -(α : ℂ) - 1 = ((-(α + 1) : ℝ) : ℂ) by push_cast; ring, Complex.norm_cpow_real]
        exact Real.rpow_le_rpow_of_nonpos (by norm_num) hnorm (by linarith)
      have hu1 : ‖(u : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_real, Real.norm_eq_abs]; exact (abs_le.mpr ⟨hu.1.le, hu.2.le⟩)
      have hcoef : ‖(α : ℂ) * Complex.I * (u : ℂ)‖ ≤ |α| := by
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]
        exact mul_le_of_le_one_right (abs_nonneg _) hu1
      dsimp only [F', bound]; rw [norm_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (hg_pos u hu), mul_comm (gR u)]
      exact mul_le_mul_of_nonneg_right (mul_le_mul hcoef hpow (norm_nonneg _) (abs_nonneg _))
        (hg_pos u hu)
    have hderiv : ∀ᵐ u ∂volume.restrict (Ioo (-1 : ℝ) 1), ∀ w ∈ Metric.ball w₀ ε,
        HasDerivAt (fun z ↦ F z u) (F' w u) w := by
      refine ae_restrict_mem measurableSet_Ioo |>.mono fun u hu w hw ↦ ?_
      have hlin : HasDerivAt (fun z : ℂ ↦ 1 - Complex.I * z * (u : ℂ))
          (-Complex.I * (u : ℂ)) w := by
        simpa using ((hasDerivAt_id w).const_mul Complex.I |>.mul_const (u : ℂ)).const_sub 1
      have hre := re_one_sub_I_mul_mul_gt_half (hball_sub hw) hu
      have hcp := hlin.cpow_const (c := -(α : ℂ)) (Or.inl (by linarith))
      refine (hcp.const_mul (gR u : ℂ)).congr_deriv ?_; simp only [F']; ring
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds w₀ hε)
      (eventually_of_mem (Metric.ball_mem_nhds w₀ hε) hF_meas)
      hF_int hF'_meas hbound (hg_int.const_mul _) hderiv).2.differentiableAt.differentiableWithinAt
  have hH_ana : AnalyticOnNhd ℂ H imagStrip := fun w hw ↦
    analyticAt_const.mul (AnalyticAt.comp (g := Complex.ordinaryHypergeometricPfaff _ _ _)
      (f := fun z : ℂ ↦ -(z ^ 2)) (Complex.analyticOnNhd_ordinaryHypergeometricPfaff _ _ _
        (-(w ^ 2)) (neg_sq_re_lt_half_of_mem hw)) ((analyticAt_id.pow 2).neg))
  have hev : G =ᶠ[𝓝 (0 : ℂ)] H := by
    refine eventually_of_mem (Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2))
      fun w (hw : w ∈ Metric.ball (0 : ℂ) (1 / 2)) ↦ ?_
    have hw_norm : ‖w‖ < 1 / 2 := by simpa [Metric.mem_ball, dist_zero_right] using hw
    have hw_sq_norm : ‖-(w ^ 2)‖ < 1 := by
      rw [norm_neg, norm_pow]; nlinarith [norm_nonneg w]
    have hw_mem : w ∈ imagStrip := by
      have him := Complex.abs_im_le_norm w
      exact ⟨by linarith [(abs_lt.mp (him.trans_lt hw_norm)).1],
        by linarith [(abs_lt.mp (him.trans_lt hw_norm)).2]⟩
    let term (n : ℕ) (u : ℝ) : ℂ := ((gR u * u ^ n : ℝ) : ℂ) *
      (((ascPochhammer ℝ n).eval α / (Nat.factorial n : ℝ) : ℝ) : ℂ) * (Complex.I * w) ^ n
    have hterm_int (n : ℕ) : Integrable (term n) (volume.restrict (Ioo (-1 : ℝ) 1)) := by
      have hof : Integrable (fun u : ℝ ↦ ((gR u * u ^ n : ℝ) : ℂ))
          (volume.restrict (Ioo (-1 : ℝ) 1)) :=
        Complex.ofRealCLM.integrable_comp (integrableOn_Ioo_one_sub_sq_mul_pow d hd n)
      exact (hof.mul_const _).mul_const _
    have hnorm_sum : Summable (fun n : ℕ ↦
        ((ascPochhammer ℝ n).eval α / (Nat.factorial n : ℝ) * ‖w‖ ^ n)) := by
      have hrad := TauCeti.one_le_radius_ordinaryHypergeometricSeries ℝ α (1 : ℝ) (1 : ℝ)
      have hmem : (‖w‖ : ℝ) ∈
          Metric.eball (0 : ℝ) (ordinaryHypergeometricSeries ℝ α 1 1).radius :=
        Metric.eball_subset_eball hrad (by
          rw [Metric.mem_eball, edist_dist, dist_zero_right, Real.norm_of_nonneg (norm_nonneg w)]
          exact ENNReal.ofReal_lt_one.mpr (by linarith))
      refine ((ordinaryHypergeometricSeries ℝ α (1 : ℝ) (1 : ℝ)).summable_norm_apply hmem).congr
        fun n ↦ ?_
      have hn : (0 : ℝ) < Nat.factorial n := Nat.cast_pos.mpr n.factorial_pos
      have hp : 0 < (ascPochhammer ℝ n).eval α := ascPochhammer_eval_pos hα n
      rw [ordinaryHypergeometricSeries_apply_eq, smul_eq_mul, norm_mul, norm_pow,
        Real.norm_of_nonneg (norm_nonneg w)]
      simp only [Real.norm_eq_abs, ascPochhammer_eval_one,
        abs_mul, abs_inv, abs_of_pos hn, abs_of_pos hp]
      field_simp [hn.ne']
    have hterm_sum : Summable (fun n : ℕ ↦
        ∫ u in Ioo (-1 : ℝ) 1, ‖term n u‖) := by
      refine (hnorm_sum.mul_left (∫ u in Ioo (-1 : ℝ) 1, gR u)).of_nonneg_of_le
        (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun n ↦ ?_
      rw [← integral_mul_const]
      refine integral_mono_ae ((hterm_int n).norm)
        (hg_int.mul_const _) (ae_restrict_mem measurableSet_Ioo |>.mono fun u hu ↦ ?_)
      have hp : 0 < (ascPochhammer ℝ n).eval α := ascPochhammer_eval_pos hα n
      have hun : |u ^ n| ≤ 1 := by
        rw [abs_pow]; exact pow_le_one₀ (abs_nonneg u) (abs_le.mpr ⟨hu.1.le, hu.2.le⟩)
      dsimp only [term]
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_mul, abs_of_nonneg (hg_pos u hu),
        abs_of_nonneg (div_nonneg hp.le (Nat.cast_nonneg _)), norm_pow, norm_mul, Complex.norm_I,
        one_mul]
      calc gR u * |u ^ n| * ((ascPochhammer ℝ n).eval α / (Nat.factorial n : ℝ)) * ‖w‖ ^ n
          ≤ gR u * 1 * ((ascPochhammer ℝ n).eval α / (Nat.factorial n : ℝ)) * ‖w‖ ^ n := by
            gcongr; exact hg_pos u hu
        _ = gR u * ((ascPochhammer ℝ n).eval α / (Nat.factorial n : ℝ) * ‖w‖ ^ n) := by ring
    have hpt (u : ℝ) (hu : u ∈ Ioo (-1 : ℝ) 1) :
        HasSum (fun n ↦ term n u) ((gR u : ℂ) * ((1 - Complex.I * w * (u : ℂ)) ^ (-(α : ℂ)))) := by
      have hnw : ‖Complex.I * w * (u : ℂ)‖ < 1 := by
        rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
        exact (mul_le_of_le_one_right (norm_nonneg w)
          (abs_le.mpr ⟨hu.1.le, hu.2.le⟩)).trans_lt (by linarith)
      refine ((Complex.hasSum_one_sub_cpow_neg (α : ℂ) hnw).mul_left (gR u : ℂ)).congr_fun
        fun n ↦ ?_
      dsimp only [term]; rw [← ofReal_ascPochhammer_eval α n, mul_pow]
      push_cast; ring
    have hG_eq_tsum : G w = ∑' n : ℕ, ∫ u in Ioo (-1 : ℝ) 1, term n u := by
      have hswap := (MeasureTheory.integral_tsum_of_summable_integral_norm hterm_int hterm_sum).symm
      rw [← hswap]
      refine integral_congr_ae (ae_restrict_mem measurableSet_Ioo |>.mono fun u hu ↦ ?_)
      exact (hpt u hu).tsum_eq.symm
    have hsum_int : Summable (fun n : ℕ ↦ ∫ u in Ioo (-1 : ℝ) 1, term n u) :=
      Summable.of_norm (hterm_sum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦
        norm_integral_le_integral_norm _)
    have hodd_zero (n : ℕ) (hn : n ∉ Set.range (fun k : ℕ ↦ 2 * k)) :
        ∫ u in Ioo (-1 : ℝ) 1, term n u = 0 := by
      have hmod : n = 2 * (n / 2) + 1 := by
        rcases Nat.mod_two_eq_zero_or_one n with h0 | h1
        · exact absurd ⟨n / 2, Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h0)⟩ hn
        · omega
      dsimp only [term]
      have hof := Complex.ofRealCLM.integral_comp_comm
        (integrableOn_Ioo_one_sub_sq_mul_pow d hd n)
      rw [integral_mul_const, integral_mul_const,
        show (∫ a in Ioo (-1 : ℝ) 1, ((gR a * a ^ n : ℝ) : ℂ)) =
          ((∫ a in Ioo (-1 : ℝ) 1, gR a * a ^ n : ℝ) : ℂ) from hof,
        hmod, integral_Ioo_one_sub_sq_mul_pow_odd d hd (n / 2)]
      simp
    have hG_even : HasSum (fun k : ℕ ↦ ∫ u in Ioo (-1 : ℝ) 1, term (2 * k) u) (G w) :=
      (Function.Injective.hasSum_iff (f := fun n ↦ ∫ u in Ioo (-1 : ℝ) 1, term n u)
        (fun a b h ↦ by omega) hodd_zero).mpr (hG_eq_tsum ▸ hsum_int.hasSum)
    have hH_sum : HasSum (fun k : ℕ ↦ ∫ u in Ioo (-1 : ℝ) 1, term (2 * k) u) (H w) := by
      have hH_eq : H w = (c0 : ℂ) * ordinaryHypergeometric (((α / 2 : ℝ) : ℂ))
          ((((α + 1) / 2 : ℝ) : ℂ)) ((((d : ℝ) - 1) / 2 : ℝ) : ℂ) (-(w ^ 2)) := by
        dsimp only [H]
        rw [Complex.ordinaryHypergeometricPfaff_eq_of_norm_lt_one _ _ hc_ne hw_sq_norm
          (neg_sq_re_lt_half_of_mem hw_mem)]
      rw [hH_eq]
      refine ((hasSum_ordinaryHypergeometric (((α / 2 : ℝ) : ℂ))
        ((((α + 1) / 2 : ℝ) : ℂ)) ((((d : ℝ) - 1) / 2 : ℝ) : ℂ) hw_sq_norm).mul_left
        (c0 : ℂ)).congr_fun fun k ↦ ?_
      dsimp only [term]
      have hof := Complex.ofRealCLM.integral_comp_comm
        (integrableOn_Ioo_one_sub_sq_mul_pow d hd (2 * k))
      rw [integral_mul_const, integral_mul_const,
        show (∫ a in Ioo (-1 : ℝ) 1, ((gR a * a ^ (2 * k) : ℝ) : ℂ)) =
          ((∫ a in Ioo (-1 : ℝ) 1, gR a * a ^ (2 * k) : ℝ) : ℂ) from hof,
        integral_Ioo_one_sub_sq_mul_pow_even d hd k]
      have hGk_half : Real.Gamma ((k : ℝ) + 1 / 2) =
          (ascPochhammer ℝ k).eval (1 / 2) * Real.Gamma (1 / 2) := by
        rw [add_comm (k : ℝ) (1 / 2 : ℝ)]
        exact (div_eq_iff (Real.Gamma_pos_of_pos (by norm_num)).ne').mp
          (Real.Gamma_add_nat_div_Gamma_eq (n := k) (1 / 2)
            fun m ↦ by linarith [Nat.cast_nonneg (α := ℝ) m])
      have hGk_c : Real.Gamma ((k : ℝ) + ((d : ℝ) - 1) / 2) =
          (ascPochhammer ℝ k).eval (((d : ℝ) - 1) / 2) * Real.Gamma (((d : ℝ) - 1) / 2) := by
        rw [add_comm (k : ℝ) (((d : ℝ) - 1) / 2)]
        exact (div_eq_iff (Real.Gamma_pos_of_pos hc_pos).ne').mp
          (Real.Gamma_add_nat_div_Gamma_eq (n := k) (((d : ℝ) - 1) / 2)
            fun m ↦ by linarith [Nat.cast_nonneg (α := ℝ) m])
      have hreal_coef : (Real.Gamma ((d : ℝ) / 2 - 1) * Real.Gamma ((k : ℝ) + 1 / 2) /
            Real.Gamma ((k : ℝ) + ((d : ℝ) - 1) / 2)) *
            ((ascPochhammer ℝ (2 * k)).eval α / (Nat.factorial (2 * k) : ℝ)) =
          c0 * ordinaryHypergeometricCoefficient (α / 2) ((α + 1) / 2) (((d : ℝ) - 1) / 2) k := by
        dsimp only [c0, ordinaryHypergeometricCoefficient]
        rw [hGk_half, hGk_c, Real.Gamma_one_half_eq, ascPochhammer_eval_two_mul α k,
          two_mul_factorial_eq k]
        have hk_ne : (Nat.factorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
        have hph_half : (ascPochhammer ℝ k).eval (1 / 2) ≠ 0 :=
          (ascPochhammer_eval_pos (by norm_num) k).ne'
        have hph_c : (ascPochhammer ℝ k).eval (((d : ℝ) - 1) / 2) ≠ 0 :=
          (ascPochhammer_eval_pos hc_pos k).ne'
        have hG_c : Real.Gamma (((d : ℝ) - 1) / 2) ≠ 0 := (Real.Gamma_pos_of_pos hc_pos).ne'
        field_simp [hk_ne, hph_half, hph_c, hG_c, pow_ne_zero (2 * k) (two_ne_zero : (2 : ℝ) ≠ 0)]
      have hpow_iw : (Complex.I * w) ^ (2 * k) = (-(w ^ 2)) ^ k := by
        rw [mul_pow, pow_mul Complex.I 2 k, Complex.I_sq, pow_mul w 2 k, ← mul_pow, neg_one_mul]
      have hC : (((c0 * ordinaryHypergeometricCoefficient (α / 2) ((α + 1) / 2)
          (((d : ℝ) - 1) / 2) k : ℝ) : ℂ)) =
        (c0 : ℂ) * ordinaryHypergeometricCoefficient (((α / 2 : ℝ) : ℂ))
          ((((α + 1) / 2 : ℝ) : ℂ)) ((((d : ℝ) - 1) / 2 : ℝ) : ℂ) k := by
        simp only [ordinaryHypergeometricCoefficient, Complex.ofReal_mul, Complex.ofReal_div,
          Complex.ofReal_inv, Complex.ofReal_natCast, ofReal_ascPochhammer_eval]
      rw [hpow_iw, ← Complex.ofReal_mul, hreal_coef, hC]; ring
    exact hG_even.unique hH_sum
  have hy_mem : (y : ℂ) ∈ imagStrip := by simp [imagStrip]; norm_num
  exact hG_ana.eqOn_of_preconnected_of_eventuallyEq hH_ana isPreconnected_imagStrip
    (by simp [imagStrip]; norm_num) hev hy_mem

/-- **Closed-form hypergeometric interface correlation (`eq:regul_corr`, Eq. (S69),
`supp.tex:1372`)** for
all `3 ≤ d`, `η < d`, `0 < β`, and `rTilde : EuclideanSpace ℝ (Fin (d - 1))`. -/
theorem regularizedInterfaceCorrIntegral_eq_exact (d : ℕ) (hd : 3 ≤ d) (lam V η β : ℝ)
    (hη : η < d) (hβ : 0 < β) (rTilde : EuclideanSpace ℝ (Fin (d - 1))) :
    regularizedInterfaceCorrIntegral lam V η β rTilde =
      regularizedInterfaceCorrExact d lam V η β ‖rTilde‖ := by
  have hα : 0 < (d : ℝ) - η := by linarith
  let y : ℝ := ‖rTilde‖ / β
  have hy_arg : -(y ^ 2) = -(‖rTilde‖ ^ 2 / β ^ 2) := by dsimp [y]; ring
  have havg : (∫ u in Ioo (-1 : ℝ) 1, (((1 - u ^ 2) ^ (((d : ℝ) - 4) / 2) : ℝ) : ℂ) *
      (((1 - Complex.I * (y : ℂ) * (u : ℂ)) ^ (-(((d : ℝ) - η) : ℂ)) +
        (1 + Complex.I * (y : ℂ) * (u : ℂ)) ^ (-(((d : ℝ) - η) : ℂ))) / 2)) =
      ∫ u in Ioo (-1 : ℝ) 1, (((1 - u ^ 2) ^ (((d : ℝ) - 4) / 2) : ℝ) : ℂ) *
        ((1 - Complex.I * (y : ℂ) * (u : ℂ)) ^ (-(((d : ℝ) - η) : ℂ))) := by
    let F (u : ℝ) : ℂ := (((1 - u ^ 2) ^ (((d : ℝ) - 4) / 2) : ℝ) : ℂ) *
      ((1 - Complex.I * (y : ℂ) * (u : ℂ)) ^ (-(((d : ℝ) - η) : ℂ)))
    have hF_int : IntegrableOn F (Ioo (-1 : ℝ) 1) := by
      have hd2 : 0 < ((d : ℝ) - 2) / 2 := by linarith [show (3 : ℝ) ≤ d by exact_mod_cast hd]
      refine ((TauCeti.integrableOn_Ioo_one_sub_sq_rpow hd2).const_mul
        ((1 / 2 : ℝ) ^ (-((d : ℝ) - η)))).mono'
        (ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo)
        (ae_restrict_mem measurableSet_Ioo |>.mono fun u hu ↦ ?_)
      · refine (Complex.continuous_ofReal.continuousOn.comp
          (ContinuousOn.rpow_const (by fun_prop) fun u hu ↦ Or.inl (by nlinarith [hu.1, hu.2]))
          (mapsTo_univ _ _)).mul (ContinuousOn.cpow (by fun_prop) continuousOn_const fun u hu ↦
            Or.inl (by simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.I_re,
              Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, mul_zero,
              sub_zero]; norm_num))
      · have h1u : 0 ≤ (1 - u ^ 2) ^ (((d : ℝ) - 4) / 2) :=
          Real.rpow_nonneg (by nlinarith [hu.1, hu.2]) _
        have hre : 1 / 2 ≤ (1 - Complex.I * (y : ℂ) * (u : ℂ)).re := by
          simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.I_re, Complex.I_im,
            Complex.ofReal_re, Complex.ofReal_im, zero_mul, mul_zero, sub_zero]
          norm_num
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h1u, mul_comm,
          show ((d : ℝ) - 2) / 2 - 1 = ((d : ℝ) - 4) / 2 by ring,
          show -(((d : ℝ) - η) : ℂ) = ((-((d : ℝ) - η) : ℝ) : ℂ) by simp, Complex.norm_cpow_real]
        exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos (by norm_num)
          (hre.trans (Complex.re_le_norm _)) (by linarith)) h1u
    have hneg_int : IntegrableOn (fun u ↦ F (-u)) (Ioo (-1 : ℝ) 1) := by
      have hpre := (Measure.measurePreserving_neg volume).integrableOn_comp_preimage
        (MeasurableEquiv.neg ℝ).measurableEmbedding (s := Ioo (-1 : ℝ) 1) (f := F)
      rw [show (Neg.neg ⁻¹' Ioo (-1 : ℝ) 1) = Ioo (-1 : ℝ) 1 by ext x; simp [and_comm]] at hpre
      exact hpre.mpr hF_int
    have hneg_eq : ∫ u in Ioo (-1 : ℝ) 1, F (-u) = ∫ u in Ioo (-1 : ℝ) 1, F u := by
      have hpre := (Measure.measurePreserving_neg volume).setIntegral_preimage_emb
        (MeasurableEquiv.neg ℝ).measurableEmbedding F (Ioo (-1 : ℝ) 1)
      rwa [show (Neg.neg ⁻¹' Ioo (-1 : ℝ) 1) = Ioo (-1 : ℝ) 1 by ext x; simp [and_comm]] at hpre
    calc _ = ∫ u in Ioo (-1 : ℝ) 1, (F u + F (-u)) / 2 := setIntegral_congr_fun measurableSet_Ioo
          fun u _ ↦ by dsimp [F]; simp only [Complex.ofReal_neg, neg_sq, mul_neg,
            sub_neg_eq_add]; ring_nf
      _ = ((∫ u in Ioo (-1 : ℝ) 1, F u) + ∫ u in Ioo (-1 : ℝ) 1, F (-u)) / 2 := by
          rw [integral_div, integral_add hF_int hneg_int]
      _ = ∫ u in Ioo (-1 : ℝ) 1, F u := by rw [hneg_eq]; ring
  have hpf := Ioo_laplace_integral_eq_pfaff d hd hα y
  have hofR : Complex.ordinaryHypergeometricPfaff (((((d : ℝ) - η) / 2 : ℝ) : ℂ))
      ((((((d : ℝ) - η) + 1) / 2 : ℝ) : ℂ)) ((((d : ℝ) - 1) / 2 : ℝ) : ℂ) (-((y : ℂ) ^ 2)) =
      ((Real.ordinaryHypergeometricPfaff (((d : ℝ) - η) / 2) (((d : ℝ) - η + 1) / 2)
        (((d : ℝ) - 1) / 2) (-(y ^ 2)) : ℝ) : ℂ) := by
    rw [show -((y : ℂ) ^ 2) = ((-(y ^ 2) : ℝ) : ℂ) by push_cast; ring]
    exact Real.ordinaryHypergeometricPfaff_ofReal _ _ _ (by nlinarith [sq_nonneg y])
  rw [regularizedInterfaceCorrIntegral_laplace_eq d hd lam V η β hη hβ rTilde]
  simp only [Complex.ofReal_sub, Complex.ofReal_natCast] at havg hpf ⊢
  rw [show (((‖rTilde‖ / β : ℝ) : ℂ)) = (y : ℂ) by rfl, havg, hpf, hofR, ← Complex.ofReal_mul,
    Complex.ofReal_re, hy_arg, interfaceCylPrefactor_def, regularizedInterfaceCorrExact_def]
  have hd_half : Real.Gamma (((d : ℝ) - 2) / 2) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by linarith [show (3 : ℝ) ≤ d by exact_mod_cast hd])).ne'
  have hpi : Real.pi ^ (((d : ℝ) - 2) / 2) * √Real.pi = Real.pi ^ (((d - 1 : ℕ) : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add Real.pi_pos, Nat.cast_sub (by omega : 1 ≤ d),
      Nat.cast_one]; ring_nf
  rw [show ((d : ℝ) / 2 - 1 : ℝ) = ((d : ℝ) - 2) / 2 by ring]
  rw [show (((d - 1 : ℕ) : ℝ) / 2 : ℝ) = ((d : ℝ) - 1) / 2 by
    rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]] at hpi ⊢
  calc interfaceSpectralDensityCoeff lam V η * (2 * Real.pi) ^ (-((d - 1 : ℕ) : ℝ)) *
          (2 * Real.pi ^ (((d : ℝ) - 2) / 2) / Real.Gamma (((d : ℝ) - 2) / 2)) *
          Real.Gamma ((d : ℝ) - η) * β ^ (η - (d : ℝ)) *
          (√Real.pi * Real.Gamma (((d : ℝ) - 2) / 2) / Real.Gamma (((d : ℝ) - 1) / 2) *
            Real.ordinaryHypergeometricPfaff (((d : ℝ) - η) / 2) (((d : ℝ) - η + 1) / 2)
              (((d : ℝ) - 1) / 2) (-(‖rTilde‖ ^ 2 / β ^ 2)))
      = interfaceSpectralDensityCoeff lam V η * (2 * Real.pi) ^ (-((d - 1 : ℕ) : ℝ)) *
          (2 * (Real.pi ^ (((d : ℝ) - 2) / 2) * √Real.pi) / Real.Gamma (((d : ℝ) - 1) / 2)) *
          (Real.Gamma (((d : ℝ) - 2) / 2) / Real.Gamma (((d : ℝ) - 2) / 2)) *
          Real.Gamma ((d : ℝ) - η) * β ^ (η - (d : ℝ)) *
          Real.ordinaryHypergeometricPfaff (((d : ℝ) - η) / 2) (((d : ℝ) - η + 1) / 2)
            (((d : ℝ) - 1) / 2) (-(‖rTilde‖ ^ 2 / β ^ 2)) := by ring
    _ = interfaceSpectralDensityCoeff lam V η * (2 * Real.pi) ^ (-((d - 1 : ℕ) : ℝ)) *
          (2 * Real.pi ^ (((d : ℝ) - 1) / 2) / Real.Gamma (((d : ℝ) - 1) / 2)) *
          Real.Gamma ((d : ℝ) - η) * β ^ (η - (d : ℝ)) *
          Real.ordinaryHypergeometricPfaff (((d : ℝ) - η) / 2) (((d : ℝ) - η + 1) / 2)
            (((d : ℝ) - 1) / 2) (-(‖rTilde‖ ^ 2 / β ^ 2)) := by
        rw [hpi, div_self hd_half, mul_one]

private lemma re_one_sub_I_mul_cpow_local (α y : ℝ) :
    (((1 : ℂ) - Complex.I * (y : ℂ)) ^ (-(α : ℂ))).re =
      (1 + y ^ 2) ^ (-α / 2) * Real.cos (α * Real.arctan |y|) := by
  wlog hy : 0 ≤ y generalizing y
  · have hpos := this (-y) (by linarith); let w : ℂ := (1 : ℂ) - Complex.I * ((-y : ℝ) : ℂ)
    have hc := congrArg Complex.re (Complex.cpow_conj w (-(α : ℂ)) (by
      linarith [Complex.arg_le_pi_div_two_iff.mpr (.inl (by simp [w] : 0 ≤ w.re)), Real.pi_pos]))
    rw [show starRingEnd ℂ (-(α : ℂ)) = -(α : ℂ) by simp, Complex.conj_re, show starRingEnd ℂ w =
        (1 : ℂ) - Complex.I * (y : ℂ) from Complex.ext (by simp [w]) (by simp [w])] at hc
    simpa [abs_neg, neg_sq] using hc.symm.trans hpos
  rw [abs_of_nonneg hy]; let θ := Real.arctan y; let R := √(1 + y ^ 2)
  have hR : 0 < R := Real.sqrt_pos.mpr (by positivity)
  have hexp : (1 : ℂ) - Complex.I * (y : ℂ) =
      Complex.exp ((Real.log R : ℂ) - (θ : ℂ) * Complex.I) := by
    nth_rw 2 [sub_eq_add_neg]; rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hR,
      ← neg_mul, ← Complex.ofReal_neg, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
    apply Complex.ext <;> simp [R, θ, Real.cos_arctan, Real.sin_arctan] <;> field_simp [hR.ne']
  have hlog : Complex.log ((1 : ℂ) - Complex.I * (y : ℂ)) =
      (Real.log R : ℂ) - (θ : ℂ) * Complex.I := by
    rw [hexp]; refine Complex.log_exp ?_ ?_
    · simp; linarith [Real.pi_pos, Real.arctan_lt_pi_div_two y]
    · simp; linarith [Real.pi_pos, Real.arctan_nonneg.mpr hy]
  rw [Complex.cpow_def_of_ne_zero (fun h ↦ by have := congrArg Complex.re h; simp at this), hlog,
    show ((Real.log R : ℂ) - (θ : ℂ) * Complex.I) * -(α : ℂ) = (((-α * Real.log R : ℝ) : ℂ) +
      ((α * θ : ℝ) : ℂ) * Complex.I) by push_cast; ring, Complex.exp_add, ← Complex.ofReal_exp,
    mul_comm (-α), ← Real.rpow_def_of_pos hR, Complex.exp_ofReal_mul_I, Complex.re_ofReal_mul]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero]
  dsimp only [R, θ]; rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 1 + y ^ 2)]
  ring_nf

/-- **Exact `d = 2` equivalence (`supp.tex`)**: the hypergeometric evaluation
`regularizedInterfaceCorrExact 2` matches `regularizedInterfaceCorrD2Exact` identically for all
`r : ℝ` (not only asymptotically). -/
theorem regularizedInterfaceCorrExact_d2_eq (lam V η β r : ℝ) (hβ : 0 < β) :
    regularizedInterfaceCorrExact 2 lam V η β r =
      regularizedInterfaceCorrD2Exact lam V η β r := by
  let α : ℝ := 2 - η
  let y : ℝ := |r| / β
  let f : ℂ → ℂ := fun w ↦ ((1 - Complex.I * w) ^ (-(α : ℂ)) +
    (1 + Complex.I * w) ^ (-(α : ℂ))) / 2
  let h : ℂ → ℂ := fun w ↦ Complex.ordinaryHypergeometricPfaff (((α / 2 : ℝ) : ℂ))
    ((((α + 1) / 2 : ℝ) : ℂ)) ((1 / 2 : ℝ) : ℂ) (-(w ^ 2))
  have hc_ne : ∀ n : ℕ, ((1 / 2 : ℝ) : ℂ) + n ≠ 0 := fun n ↦ by
    exact_mod_cast (by positivity : (1 / 2 : ℝ) + n ≠ 0)
  have hf_ana : AnalyticOnNhd ℂ f imagStrip := fun w hw ↦
    (((_root_.AnalyticAt.cpow (f := fun z : ℂ ↦ 1 - Complex.I * z) (g := fun _ ↦ -(α : ℂ))
      (analyticAt_const.sub (analyticAt_const.mul analyticAt_id)) analyticAt_const
      (Or.inl (by linarith [re_one_sub_I_mul_gt_half hw]))).add
      (_root_.AnalyticAt.cpow (f := fun z : ℂ ↦ 1 + Complex.I * z) (g := fun _ ↦ -(α : ℂ))
        (analyticAt_const.add (analyticAt_const.mul analyticAt_id)) analyticAt_const
        (Or.inl (by linarith [re_one_add_I_mul_gt_half hw])))).div
      analyticAt_const (by norm_num : (2 : ℂ) ≠ 0))
  have hh_ana : AnalyticOnNhd ℂ h imagStrip := fun w hw ↦
    AnalyticAt.comp (g := Complex.ordinaryHypergeometricPfaff _ _ _)
      (f := fun z : ℂ ↦ -(z ^ 2)) (Complex.analyticOnNhd_ordinaryHypergeometricPfaff _ _ _
        (-(w ^ 2)) (neg_sq_re_lt_half_of_mem hw)) ((analyticAt_id.pow 2).neg)
  have hev : f =ᶠ[𝓝 (0 : ℂ)] h := by
    refine eventually_of_mem (Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2))
      fun w (hw : w ∈ Metric.ball (0 : ℂ) (1 / 2)) ↦ ?_
    have hw_norm : ‖w‖ < 1 / 2 := by simpa [Metric.mem_ball, dist_zero_right] using hw
    have hw_iw : ‖Complex.I * w‖ < 1 := by rw [norm_mul, Complex.norm_I, one_mul]; linarith
    have hw_miw : ‖-(Complex.I * w)‖ < 1 := by rwa [norm_neg]
    have hw_sq : ‖-(w ^ 2)‖ < 1 := by rw [norm_neg, norm_pow]; nlinarith [norm_nonneg w]
    have hw_mem : w ∈ imagStrip := by
      have him := Complex.abs_im_le_norm w
      exact ⟨by linarith [(abs_lt.mp (him.trans_lt hw_norm)).1],
        by linarith [(abs_lt.mp (him.trans_lt hw_norm)).2]⟩
    have hs1 := Complex.hasSum_one_sub_cpow_neg (α : ℂ) hw_iw
    have hs2 := Complex.hasSum_one_sub_cpow_neg (α : ℂ) hw_miw
    have havg : HasSum (fun n : ℕ ↦ ((ascPochhammer ℂ n).eval (α : ℂ) / (Nat.factorial n : ℂ)) *
        (((Complex.I * w) ^ n + (-(Complex.I * w)) ^ n) / 2)) (f w) := by
      have hdiv := (hs1.add hs2).div_const 2
      have hf_eq : ((1 - Complex.I * w) ^ (-(α : ℂ)) +
          (1 - -(Complex.I * w)) ^ (-(α : ℂ))) / 2 = f w := by
        dsimp only [f]; rw [sub_neg_eq_add]
      rw [hf_eq] at hdiv
      refine hdiv.congr_fun fun n ↦ ?_
      ring
    have hodd (n : ℕ) (hn : n ∉ Set.range (fun k : ℕ ↦ 2 * k)) :
        ((ascPochhammer ℂ n).eval (α : ℂ) / (Nat.factorial n : ℂ)) *
          (((Complex.I * w) ^ n + (-(Complex.I * w)) ^ n) / 2) = 0 := by
      have hmod : n = 2 * (n / 2) + 1 := by
        rcases Nat.mod_two_eq_zero_or_one n with h0 | h1
        · exact absurd ⟨n / 2, Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h0)⟩ hn
        · omega
      rw [hmod, neg_pow, show (-1 : ℂ) ^ (2 * (n / 2) + 1) = -1 by
        rw [pow_succ, pow_mul, neg_one_sq, one_pow, one_mul]]; ring
    have heven := (Function.Injective.hasSum_iff (fun a b h ↦ by omega) hodd).mpr havg
    have hh_sum : HasSum (fun k : ℕ ↦ ((ascPochhammer ℂ (2 * k)).eval (α : ℂ) /
        (Nat.factorial (2 * k) : ℂ)) *
          (((Complex.I * w) ^ (2 * k) + (-(Complex.I * w)) ^ (2 * k)) / 2)) (h w) := by
      dsimp only [h]
      rw [Complex.ordinaryHypergeometricPfaff_eq_of_norm_lt_one _ _ hc_ne hw_sq
        (neg_sq_re_lt_half_of_mem hw_mem)]
      refine (hasSum_ordinaryHypergeometric (((α / 2 : ℝ) : ℂ))
        ((((α + 1) / 2 : ℝ) : ℂ)) ((1 / 2 : ℝ) : ℂ) hw_sq).congr_fun fun k ↦ ?_
      have hpow : (((Complex.I * w) ^ (2 * k) + (-(Complex.I * w)) ^ (2 * k)) / 2) =
          (-(w ^ 2)) ^ k := by
        rw [neg_pow, show (-1 : ℂ) ^ (2 * k) = 1 by rw [pow_mul, neg_one_sq, one_pow], one_mul,
          mul_pow, pow_mul Complex.I 2 k, Complex.I_sq, pow_mul w 2 k, ← mul_pow, neg_one_mul]
        ring
      rw [hpow]; congr 1
      have htwo := ascPochhammer_eval_two_mul (α : ℂ) k
      have hfac := two_mul_factorial_eq k
      have hfacC : (Nat.factorial (2 * k) : ℂ) = (2 : ℂ) ^ (2 * k) *
          (ascPochhammer ℂ k).eval ((1 / 2 : ℝ) : ℂ) * (Nat.factorial k : ℂ) := by
        have h1 : (((Nat.factorial (2 * k) : ℝ) : ℂ)) =
            (((2 : ℝ) ^ (2 * k) * (ascPochhammer ℝ k).eval (1 / 2) *
              (Nat.factorial k : ℝ) : ℝ) : ℂ) :=
          congrArg ((↑) : ℝ → ℂ) hfac
        simpa [ofReal_ascPochhammer_eval] using h1
      rw [htwo, hfacC]; simp only [ordinaryHypergeometricCoefficient]
      push_cast; field_simp [pow_ne_zero (2 * k) (two_ne_zero : (2 : ℂ) ≠ 0),
        (Nat.cast_ne_zero.mpr k.factorial_ne_zero : (Nat.factorial k : ℂ) ≠ 0)]
    exact heven.unique hh_sum
  have hfy : f (y : ℂ) = h (y : ℂ) := hf_ana.eqOn_of_preconnected_of_eventuallyEq hh_ana
    isPreconnected_imagStrip (by simp [imagStrip]; norm_num) hev
    (by simp [imagStrip]; norm_num)
  have hre_f : (f (y : ℂ)).re = (1 + y ^ 2) ^ ((η - 2) / 2) *
      Real.cos ((2 - η) * Real.arctan (|r| / β)) := by
    have hconj : ((1 + Complex.I * (y : ℂ)) ^ (-(α : ℂ))).re =
        ((1 - Complex.I * (y : ℂ)) ^ (-(α : ℂ))).re := by
      have hc := congrArg Complex.re (Complex.cpow_conj ((1 : ℂ) - Complex.I * (y : ℂ))
        (-(α : ℂ)) (by
          linarith [Complex.arg_le_pi_div_two_iff.mpr (.inl (by simp : 0 ≤ ((1 : ℂ) -
            Complex.I * (y : ℂ)).re)), Real.pi_pos]))
      rw [show starRingEnd ℂ (-(α : ℂ)) = -(α : ℂ) by simp, Complex.conj_re,
        show starRingEnd ℂ ((1 : ℂ) - Complex.I * (y : ℂ)) = (1 : ℂ) + Complex.I * (y : ℂ) from
          Complex.ext (by simp) (by simp)] at hc
      exact hc.symm
    dsimp only [f]; rw [Complex.div_ofNat_re, Complex.add_re, hconj, add_self_div_two,
      re_one_sub_I_mul_cpow_local α y, abs_of_nonneg (div_nonneg (abs_nonneg r) hβ.le)]
    simp only [α, y, show -(2 - η) / 2 = (η - 2) / 2 by ring]
  have hre_h : (h (y : ℂ)).re = Real.ordinaryHypergeometricPfaff (((2 : ℝ) - η) / 2)
      (((2 : ℝ) - η + 1) / 2) (((2 : ℝ) - 1) / 2) (-(r ^ 2 / β ^ 2)) := by
    have hof := Real.ordinaryHypergeometricPfaff_ofReal (α / 2) ((α + 1) / 2) (1 / 2)
      (by nlinarith [sq_nonneg y] : -(y ^ 2) < 1 / 2)
    have h1 : Complex.ordinaryHypergeometricPfaff (((α / 2 : ℝ) : ℂ)) ((((α + 1) / 2 : ℝ) : ℂ))
        ((1 / 2 : ℝ) : ℂ) (-((y : ℂ) ^ 2)) =
        ((Real.ordinaryHypergeometricPfaff (α / 2) ((α + 1) / 2) (1 / 2) (-(y ^ 2)) : ℝ) : ℂ) := by
      rw [show -((y : ℂ) ^ 2) = ((-(y ^ 2) : ℝ) : ℂ) by push_cast; ring]; exact hof
    rw [show h (y : ℂ) = Complex.ordinaryHypergeometricPfaff _ _ _ (-((y : ℂ) ^ 2)) from rfl, h1,
      Complex.ofReal_re]
    simp only [α, y]; congr 1
    · norm_num
    · rw [div_pow, sq_abs]
  have hpre : (2 * Real.pi) ^ (-((2 - 1 : ℕ) : ℝ)) * (2 * Real.pi ^ (((2 - 1 : ℕ) : ℝ) / 2) /
      Real.Gamma (((2 - 1 : ℕ) : ℝ) / 2)) = (Real.pi : ℝ)⁻¹ := by
    norm_num [Real.Gamma_one_half_eq, Real.sqrt_eq_rpow, Real.rpow_neg_one]
    field_simp [Real.pi_ne_zero, (Real.rpow_pos_of_pos Real.pi_pos (1 / 2)).ne']
  have hre := congrArg Complex.re hfy
  rw [hre_f, hre_h] at hre
  rw [regularizedInterfaceCorrExact_def, regularizedInterfaceCorrD2Exact_def]
  simp only [Nat.cast_ofNat]
  rw [show (((2 : ℝ) - 1) / 2) = (1 : ℝ) / 2 by norm_num, mul_assoc _ ((2 * Real.pi) ^ _), hpre,
    show (1 / 2 : ℝ) = (((2 : ℝ) - 1) / 2) by norm_num, ← hre]
  simp only [y, div_pow, sq_abs]; ring

end ExactHypergeometric

/-! ### 3. Large-Separation Asymptotics (`eq:asympt_sypergeom`) and Erratum #5.2 -/

section AsymptoticsAndErratum5

/-- Leading power-law coefficient in `C^R_{xx}(0, r; β) ~ A(d, η; λ̃, V) |r|^{η - d}` as
`|r| / β → ∞` (`eq:regul_corr`–`eq:asympt_sypergeom`, `supp.tex:1372-1383`). Notice `β` cancels
identically at leading order (and `A = 0` when `(η - 1) / 2 ∈ -ℕ`, in particular at `η = 1`). -/
def regularizedInterfaceCorrAsymptCoeff (d : ℕ) (lam V η : ℝ) : ℝ :=
  interfaceSpectralDensityCoeff lam V η * (2 * Real.pi) ^ (-((d - 1 : ℕ) : ℝ)) *
    (2 * Real.pi ^ (((d - 1 : ℕ) : ℝ) / 2) / Real.Gamma (((d - 1 : ℕ) : ℝ) / 2)) *
    Real.Gamma ((d : ℝ) - η) *
    (Real.Gamma (((d : ℝ) - 1) / 2) * √Real.pi /
      (Real.Gamma ((η - 1) / 2) * Real.Gamma (((d : ℝ) + 1 - η) / 2)))

/-- Definitional expansion of `regularizedInterfaceCorrAsymptCoeff`. -/
theorem regularizedInterfaceCorrAsymptCoeff_def (d : ℕ) (lam V η : ℝ) :
    regularizedInterfaceCorrAsymptCoeff d lam V η =
      interfaceSpectralDensityCoeff lam V η * (2 * Real.pi) ^ (-((d - 1 : ℕ) : ℝ)) *
        (2 * Real.pi ^ (((d - 1 : ℕ) : ℝ) / 2) / Real.Gamma (((d - 1 : ℕ) : ℝ) / 2)) *
        Real.Gamma ((d : ℝ) - η) *
        (Real.Gamma (((d : ℝ) - 1) / 2) * √Real.pi /
          (Real.Gamma ((η - 1) / 2) * Real.Gamma (((d : ℝ) + 1 - η) / 2))) := by
  rfl

/-- Positivity of `interfaceSpectralDensityCoeff` on its physical domain `-1 < η`, `0 < lam`,
`V ≠ 0`. -/
theorem interfaceSpectralDensityCoeff_pos {lam V η : ℝ} (hlam : 0 < lam) (hV : V ≠ 0)
    (hη : -1 < η) : 0 < interfaceSpectralDensityCoeff lam V η := by
  rw [interfaceSpectralDensityCoeff_def]
  exact div_pos (mul_pos (mul_pos two_pos hlam) (Real.Gamma_pos_of_pos (by linarith)))
    (mul_pos (mul_pos (sq_pos_of_ne_zero hV) (Real.sqrt_pos.mpr Real.pi_pos))
      (Real.Gamma_pos_of_pos (by linarith)))

/-- Sign of `regularizedInterfaceCorrAsymptCoeff`: strictly negative for `-1 < η < 1`, zero at
`η = 1`, and strictly positive for `1 < η < d`. -/
theorem regularizedInterfaceCorrAsymptCoeff_neg {d : ℕ} (hd : 2 ≤ d) {lam V η : ℝ}
    (hlam : 0 < lam) (hV : V ≠ 0) (hη_lo : -1 < η) (hη_hi : η < 1) :
    regularizedInterfaceCorrAsymptCoeff d lam V η < 0 := by
  have hdR_ge : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd1 : (0 : ℝ) < ((d - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]; linarith
  have hdR : (0 : ℝ) < ((d : ℝ) - 1) / 2 := by linarith
  have hGneg : Real.Gamma ((η - 1) / 2) < 0 := by
    have hrec := Real.Gamma_add_one (show (η - 1) / 2 ≠ 0 by linarith)
    rw [show (η - 1) / 2 + 1 = (η + 1) / 2 by ring] at hrec
    have hpos := Real.Gamma_pos_of_pos (by linarith : 0 < (η + 1) / 2)
    rw [hrec] at hpos; exact neg_of_mul_pos_right hpos (by linarith)
  have hP1 : 0 < interfaceSpectralDensityCoeff lam V η * (2 * Real.pi) ^ (-((d - 1 : ℕ) : ℝ)) *
      (2 * Real.pi ^ (((d - 1 : ℕ) : ℝ) / 2) / Real.Gamma (((d - 1 : ℕ) : ℝ) / 2)) *
      Real.Gamma ((d : ℝ) - η) := by
    refine mul_pos (mul_pos (mul_pos (interfaceSpectralDensityCoeff_pos hlam hV hη_lo)
      (Real.rpow_pos_of_pos (by positivity) _)) (div_pos (mul_pos two_pos
      (Real.rpow_pos_of_pos Real.pi_pos _)) (Real.Gamma_pos_of_pos (by positivity))))
      (Real.Gamma_pos_of_pos (by linarith))
  have hP2 : Real.Gamma (((d : ℝ) - 1) / 2) * √Real.pi /
      (Real.Gamma ((η - 1) / 2) * Real.Gamma (((d : ℝ) + 1 - η) / 2)) < 0 :=
    div_neg_of_pos_of_neg (mul_pos (Real.Gamma_pos_of_pos hdR) (Real.sqrt_pos.mpr Real.pi_pos))
      (mul_neg_of_neg_of_pos hGneg (Real.Gamma_pos_of_pos (by linarith)))
  rw [regularizedInterfaceCorrAsymptCoeff_def]; exact mul_neg_of_pos_of_neg hP1 hP2

/-- Positivity of `regularizedInterfaceCorrAsymptCoeff` for `1 < η < d`. -/
theorem regularizedInterfaceCorrAsymptCoeff_pos {d : ℕ} (hd : 2 ≤ d) {lam V η : ℝ}
    (hlam : 0 < lam) (hV : V ≠ 0) (hη_lo : 1 < η) (hη_hi : η < d) :
    0 < regularizedInterfaceCorrAsymptCoeff d lam V η := by
  have hdR : (0 : ℝ) < ((d : ℝ) - 1) / 2 := by
    linarith [show (2 : ℝ) ≤ d by exact_mod_cast hd]
  rw [regularizedInterfaceCorrAsymptCoeff_def]
  refine mul_pos (mul_pos (mul_pos (mul_pos (interfaceSpectralDensityCoeff_pos hlam hV
    (by linarith)) (Real.rpow_pos_of_pos (by positivity) _)) (div_pos (mul_pos two_pos
    (Real.rpow_pos_of_pos Real.pi_pos _)) (Real.Gamma_pos_of_pos (by
      rw [Nat.cast_sub (by omega), Nat.cast_one]; linarith [show (2 : ℝ) ≤ d by
        exact_mod_cast hd])))) (Real.Gamma_pos_of_pos (by linarith)))
    (div_pos (mul_pos (Real.Gamma_pos_of_pos hdR) (Real.sqrt_pos.mpr Real.pi_pos))
      (mul_pos (Real.Gamma_pos_of_pos (by linarith)) (Real.Gamma_pos_of_pos (by linarith))))

/-- Vanishing of `regularizedInterfaceCorrAsymptCoeff` at `η = 1`. -/
@[simp] theorem regularizedInterfaceCorrAsymptCoeff_eta_one (d : ℕ) (lam V : ℝ) :
    regularizedInterfaceCorrAsymptCoeff d lam V 1 = 0 := by
  simp [regularizedInterfaceCorrAsymptCoeff_def]

/-- **DLMF 15.8.2 asymptotic remainder estimate (`eq:asympt_sypergeom`, Eq. (S71),
`supp.tex:1377-1383`)**:
for all `2 ≤ d`, `η < d`, `0 < β`, `regularizedInterfaceCorrExact d lam V η β rNorm` equals
`regularizedInterfaceCorrAsymptCoeff d lam V η * rNorm ^ (η - d) + O(rNorm ^ (η - d - 1))` as
`rNorm → ∞`. Note that `β` cancels completely at leading order. -/
theorem regularizedInterfaceCorrExact_isBigO_sub (d : ℕ) (hd : 2 ≤ d) (lam V η β : ℝ)
    (_hη : η < d) (hβ : 0 < β) :
    (fun rNorm : ℝ ↦ regularizedInterfaceCorrExact d lam V η β rNorm -
      regularizedInterfaceCorrAsymptCoeff d lam V η * rNorm ^ (η - (d : ℝ))) =O[atTop]
      fun rNorm : ℝ ↦ rNorm ^ (η - (d : ℝ) - 1) := by
  let a : ℝ := ((d : ℝ) - η) / 2
  let b : ℝ := ((d : ℝ) - η + 1) / 2
  let c : ℝ := ((d : ℝ) - 1) / 2
  have hc : ∀ n : ℕ, c + n ≠ 0 := fun n ↦ by
    dsimp [c]; linarith [show (2 : ℝ) ≤ d by exact_mod_cast hd, Nat.cast_nonneg (α := ℝ) n]
  have hba : ∀ k : ℤ, b - a ≠ k := fun k hk ↦ by
    have hkR : (k : ℝ) = 1 / 2 := by dsimp [a, b] at hk; linarith
    have h2Z : (2 : ℤ) * k = 1 := by exact_mod_cast (by linarith : (2 : ℝ) * (k : ℝ) = 1)
    omega
  have hab : a < b := by dsimp [a, b]; linarith
  have hmin : min (1 : ℝ) (b - a) = 1 / 2 := by
    have : b - a = 1 / 2 := by dsimp [a, b]; ring
    rw [this]; norm_num
  have hpf := Real.rpow_mul_ordinaryHypergeometricPfaff_sub_isBigO hc hba hab
  have hca : c - a = (η - 1) / 2 := by dsimp [a, c]; ring
  have hbc_g : Real.Gamma (b - a) = √Real.pi := by
    rw [show b - a = 1 / 2 by dsimp [a, b]; ring, Real.Gamma_one_half_eq]
  have hx_tend : Tendsto (fun r : ℝ ↦ -(r ^ 2 / β ^ 2)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp ((tendsto_pow_atTop two_ne_zero).atTop_div_const (sq_pos_of_pos
      hβ))
  have hcomp := hpf.comp_tendsto hx_tend
  rw [hmin, hca, hbc_g] at hcomp
  let P : ℝ := interfaceSpectralDensityCoeff lam V η * (2 * Real.pi) ^ (-((d - 1 : ℕ) : ℝ)) *
    (2 * Real.pi ^ (((d - 1 : ℕ) : ℝ) / 2) / Real.Gamma (((d - 1 : ℕ) : ℝ) / 2)) *
    Real.Gamma ((d : ℝ) - η)
  let L1 : ℝ := Real.Gamma (((d : ℝ) - 1) / 2) * √Real.pi /
    (Real.Gamma ((η - 1) / 2) * Real.Gamma (((d : ℝ) + 1 - η) / 2))
  have hscale : (fun r : ℝ ↦ P * r ^ (η - (d : ℝ))) =O[atTop] fun r : ℝ ↦ r ^ (η - (d : ℝ)) :=
    (isBigO_refl (fun r : ℝ ↦ r ^ (η - (d : ℝ))) atTop).const_mul_left P
  have hmul := hscale.mul hcomp
  have hlhs : (fun x : ℝ ↦ (P * x ^ (η - (d : ℝ))) *
      (((-( -(x ^ 2 / β ^ 2))) ^ (((d : ℝ) - η) / 2) *
        Real.ordinaryHypergeometricPfaff (((d : ℝ) - η) / 2) (((d : ℝ) - η + 1) / 2)
          (((d : ℝ) - 1) / 2) (-(x ^ 2 / β ^ 2))) - L1)) =ᶠ[atTop]
      fun rNorm : ℝ ↦ regularizedInterfaceCorrExact d lam V η β rNorm -
        regularizedInterfaceCorrAsymptCoeff d lam V η * rNorm ^ (η - (d : ℝ)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    have hrβ : 0 < r / β := div_pos hr hβ
    have hpow_a : (-(-(r ^ 2 / β ^ 2))) ^ a = r ^ ((d : ℝ) - η) * β ^ (η - (d : ℝ)) := by
      rw [neg_neg, show r ^ 2 / β ^ 2 = (r / β) ^ 2 by ring, ← Real.rpow_natCast (r / β) 2,
        ← Real.rpow_mul hrβ.le, Nat.cast_ofNat, show (2 : ℝ) * a = (d : ℝ) - η by dsimp [a]; ring,
        Real.div_rpow hr.le hβ.le, div_eq_mul_inv, ← Real.rpow_neg hβ.le, neg_sub]
    have hpow_c : r ^ (η - (d : ℝ)) * r ^ ((d : ℝ) - η) = 1 := by
      rw [← Real.rpow_add hr, show η - (d : ℝ) + ((d : ℝ) - η) = 0 by ring, Real.rpow_zero]
    change (P * r ^ (η - (d : ℝ))) * ((-(-(r ^ 2 / β ^ 2))) ^ a *
        Real.ordinaryHypergeometricPfaff (((d : ℝ) - η) / 2) (((d : ℝ) - η + 1) / 2)
          (((d : ℝ) - 1) / 2) (-(r ^ 2 / β ^ 2)) - L1) =
      regularizedInterfaceCorrExact d lam V η β r -
        regularizedInterfaceCorrAsymptCoeff d lam V η * r ^ (η - (d : ℝ))
    rw [hpow_a]
    calc (P * r ^ (η - (d : ℝ))) * (r ^ ((d : ℝ) - η) * β ^ (η - (d : ℝ)) *
            Real.ordinaryHypergeometricPfaff (((d : ℝ) - η) / 2) (((d : ℝ) - η + 1) / 2)
              (((d : ℝ) - 1) / 2) (-(r ^ 2 / β ^ 2)) - L1)
        = P * (r ^ (η - (d : ℝ)) * r ^ ((d : ℝ) - η)) * β ^ (η - (d : ℝ)) *
            Real.ordinaryHypergeometricPfaff (((d : ℝ) - η) / 2) (((d : ℝ) - η + 1) / 2)
              (((d : ℝ) - 1) / 2) (-(r ^ 2 / β ^ 2)) -
          P * L1 * r ^ (η - (d : ℝ)) := by ring
      _ = P * β ^ (η - (d : ℝ)) *
            Real.ordinaryHypergeometricPfaff (((d : ℝ) - η) / 2) (((d : ℝ) - η + 1) / 2)
              (((d : ℝ) - 1) / 2) (-(r ^ 2 / β ^ 2)) -
          P * L1 * r ^ (η - (d : ℝ)) := by rw [hpow_c, mul_one]
      _ = regularizedInterfaceCorrExact d lam V η β r -
            regularizedInterfaceCorrAsymptCoeff d lam V η * r ^ (η - (d : ℝ)) := by
          dsimp only [P, L1]
          rw [regularizedInterfaceCorrExact_def, regularizedInterfaceCorrAsymptCoeff_def]
  have hrhs : (fun r : ℝ ↦ r ^ (η - (d : ℝ)) *
      ((-(-(r ^ 2 / β ^ 2))) ^ (-(1 / 2 : ℝ)))) =O[atTop]
      fun rNorm : ℝ ↦ rNorm ^ (η - (d : ℝ) - 1) := by
    refine isBigO_iff.mpr ⟨β, ?_⟩
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    have hrβ : 0 < r / β := div_pos hr hβ
    have hpow_h : (-(-(r ^ 2 / β ^ 2))) ^ (-(1 / 2 : ℝ)) = β * r ^ (-1 : ℝ) := by
      rw [neg_neg, show r ^ 2 / β ^ 2 = (r / β) ^ 2 by ring, ← Real.rpow_natCast (r / β) 2,
        ← Real.rpow_mul hrβ.le, Nat.cast_ofNat, show (2 : ℝ) * -(1 / 2 : ℝ) = -1 by norm_num,
        Real.rpow_neg_one, inv_div, Real.rpow_neg_one, div_eq_mul_inv]
    rw [hpow_h, ← mul_assoc _ β, mul_comm _ β, mul_assoc β, ← Real.rpow_add hr,
      Real.norm_of_nonneg (mul_nonneg hβ.le (Real.rpow_nonneg hr.le _)),
      Real.norm_of_nonneg (Real.rpow_nonneg hr.le _)]
    simp only [sub_eq_add_neg]; exact le_rfl
  have hL1 : Real.Gamma c * √Real.pi / (Real.Gamma ((η - 1) / 2) * Real.Gamma b) = L1 := by
    dsimp only [b, c, L1]
    rw [show ((d : ℝ) - η + 1) / 2 = ((d : ℝ) + 1 - η) / 2 by ring]
  exact (hmul.congr' (by simpa [Function.comp_def, a, hL1] using hlhs)
    EventuallyEq.rfl).trans (by simpa [Function.comp_def] using hrhs)

/-- Leading `O(rNorm ^ (η - d))` asymptotic bound for `regularizedInterfaceCorrExact`. -/
theorem regularizedInterfaceCorrExact_isBigO (d : ℕ) (hd : 2 ≤ d) (lam V η β : ℝ)
    (hη : η < d) (hβ : 0 < β) :
    regularizedInterfaceCorrExact d lam V η β =O[atTop] fun rNorm : ℝ ↦ rNorm ^ (η - (d : ℝ)) := by
  have hsub := regularizedInterfaceCorrExact_isBigO_sub d hd lam V η β hη hβ
  have hrem : (fun rNorm : ℝ ↦ rNorm ^ (η - (d : ℝ) - 1)) =O[atTop]
      fun rNorm : ℝ ↦ rNorm ^ (η - (d : ℝ)) := by
    refine isBigO_iff.mpr ⟨1, ?_⟩
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _),
      Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _), one_mul]
    exact Real.rpow_le_rpow_of_exponent_le hr (by linarith)
  have hmain : (fun rNorm : ℝ ↦
      regularizedInterfaceCorrAsymptCoeff d lam V η * rNorm ^ (η - (d : ℝ))) =O[atTop]
      fun rNorm : ℝ ↦ rNorm ^ (η - (d : ℝ)) :=
    (isBigO_refl _ atTop).const_mul_left _
  simpa using (hsub.trans hrem).add hmain

/-- Faster `O(rNorm ^ (-d))` decay at `η = 1` (contradicting universal `|rNorm|^{η - d}`). -/
theorem regularizedInterfaceCorrExact_eta_one_isBigO (d : ℕ) (hd : 2 ≤ d) (lam V β : ℝ)
    (hβ : 0 < β) :
    regularizedInterfaceCorrExact d lam V 1 β =O[atTop] fun rNorm : ℝ ↦ rNorm ^ (-(d : ℝ)) := by
  have hsub := regularizedInterfaceCorrExact_isBigO_sub d hd lam V 1 β
    (by linarith [show (2 : ℝ) ≤ d by exact_mod_cast hd]) hβ
  simpa [regularizedInterfaceCorrAsymptCoeff_eta_one, show (1 : ℝ) - (d : ℝ) - 1 = -(d : ℝ) by
    ring] using hsub

/-- Scaled limit `rNorm ^ (d - η) * regularizedInterfaceCorrExact → A(d, η)` as `rNorm → ∞`. -/
theorem regularizedInterfaceCorrExact_tendsto_mul_rpow (d : ℕ) (hd : 2 ≤ d) (lam V η β : ℝ)
    (hη : η < d) (hβ : 0 < β) :
    Tendsto (fun rNorm : ℝ ↦ rNorm ^ ((d : ℝ) - η) *
        regularizedInterfaceCorrExact d lam V η β rNorm)
      atTop (𝓝 (regularizedInterfaceCorrAsymptCoeff d lam V η)) := by
  have hsub := (regularizedInterfaceCorrExact_isBigO_sub d hd lam V η β hη hβ).mul
    (isBigO_refl (fun rNorm : ℝ ↦ rNorm ^ ((d : ℝ) - η)) atTop)
  have hzero : Tendsto (fun rNorm : ℝ ↦ rNorm ^ (η - (d : ℝ) - 1) * rNorm ^ ((d : ℝ) - η)) atTop
      (𝓝 0) := by
    have hinv : Tendsto (fun rNorm : ℝ ↦ rNorm ^ (-1 : ℝ)) atTop (𝓝 0) :=
      tendsto_rpow_neg_atTop zero_lt_one
    refine hinv.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    rw [← Real.rpow_add hr, show (-1 : ℝ) = η - (d : ℝ) - 1 + ((d : ℝ) - η) by ring]
  have hlim := hsub.trans_tendsto hzero
  have hcongr : Tendsto (fun rNorm : ℝ ↦ rNorm ^ ((d : ℝ) - η) *
      regularizedInterfaceCorrExact d lam V η β rNorm -
      regularizedInterfaceCorrAsymptCoeff d lam V η) atTop (𝓝 0) := by
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    have h1 : r ^ (η - (d : ℝ)) * r ^ ((d : ℝ) - η) = 1 := by
      rw [← Real.rpow_add hr, show η - (d : ℝ) + ((d : ℝ) - η) = 0 by ring, Real.rpow_zero]
    calc (regularizedInterfaceCorrExact d lam V η β r -
            regularizedInterfaceCorrAsymptCoeff d lam V η * r ^ (η - (d : ℝ))) *
          r ^ ((d : ℝ) - η)
        = r ^ ((d : ℝ) - η) * regularizedInterfaceCorrExact d lam V η β r -
          regularizedInterfaceCorrAsymptCoeff d lam V η *
            (r ^ (η - (d : ℝ)) * r ^ ((d : ℝ) - η)) := by ring
      _ = r ^ ((d : ℝ) - η) * regularizedInterfaceCorrExact d lam V η β r -
          regularizedInterfaceCorrAsymptCoeff d lam V η := by rw [h1, mul_one]
  simpa using hcongr.add_const (regularizedInterfaceCorrAsymptCoeff d lam V η)

/-- Global continuity of `rNorm ↦ regularizedInterfaceCorrExact d lam V η β rNorm` on `ℝ`. -/
theorem continuous_regularizedInterfaceCorrExact (d : ℕ) (lam V η β : ℝ) :
    Continuous (fun rNorm : ℝ ↦ regularizedInterfaceCorrExact d lam V η β rNorm) := by
  simp only [regularizedInterfaceCorrExact_def]
  refine Continuous.mul continuous_const ?_
  have hpf : ContinuousOn (Real.ordinaryHypergeometricPfaff (((d : ℝ) - η) / 2)
      (((d : ℝ) - η + 1) / 2) (((d : ℝ) - 1) / 2)) (Iio (1 / 2 : ℝ)) :=
    (Real.contDiffOn_ordinaryHypergeometricPfaff _ _ _ (n := 0)).continuousOn
  refine hpf.comp_continuous (by fun_prop) fun r ↦ ?_
  rw [Set.mem_Iio]
  linarith [div_nonneg (sq_nonneg r) (sq_nonneg β)]

/-- Global boundedness and power-law upper bound across `[0, ∞)`. -/
theorem regularizedInterfaceCorrExact_bounds (d : ℕ) (hd : 2 ≤ d) (lam V η β : ℝ)
    (hη : η < d) (hβ : 0 < β) :
    (∃ M₀ : ℝ, 0 < M₀ ∧ ∀ rNorm : ℝ, |regularizedInterfaceCorrExact d lam V η β rNorm| ≤ M₀) ∧
    (∃ M₁ : ℝ, 0 < M₁ ∧ ∀ rNorm : ℝ, 0 < rNorm →
      |regularizedInterfaceCorrExact d lam V η β rNorm| ≤ M₁ * rNorm ^ (η - (d : ℝ))) := by
  obtain ⟨R, hR⟩ := eventually_atTop.mp (((regularizedInterfaceCorrExact_tendsto_mul_rpow d hd lam
    V η β hη hβ).norm).eventually (gt_mem_nhds (lt_add_one
    ‖regularizedInterfaceCorrAsymptCoeff d lam V η‖)))
  let R₀ : ℝ := max R 1
  have hR₀_pos : 0 < R₀ := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
  have hcont := (continuous_regularizedInterfaceCorrExact d lam V η β).abs
  obtain ⟨rmax, _, hrmax⟩ := isCompact_Icc.exists_isMaxOn (⟨0, ⟨by linarith, hR₀_pos.le⟩⟩ :
    (Icc (-R₀) R₀).Nonempty) hcont.continuousOn
  let B₀ : ℝ := |regularizedInterfaceCorrExact d lam V η β rmax|
  have hB₀ : 0 ≤ B₀ := abs_nonneg _
  let K : ℝ := ‖regularizedInterfaceCorrAsymptCoeff d lam V η‖ + 1
  have hK : 0 < K := by positivity
  have hfar : ∀ r : ℝ, R₀ ≤ |r| → |regularizedInterfaceCorrExact d lam V η β r| ≤
      K * |r| ^ (η - (d : ℝ)) := fun r hr ↦ by
    have hpos : 0 < |r| := lt_of_lt_of_le hR₀_pos hr
    have hgeR : R ≤ |r| := (le_max_left R 1).trans hr
    have hev : regularizedInterfaceCorrExact d lam V η β (|r|) =
        regularizedInterfaceCorrExact d lam V η β r := by
      simp only [regularizedInterfaceCorrExact_def, sq_abs]
    have hb := hR |r| hgeR
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg hpos.le _), hev] at hb
    calc |regularizedInterfaceCorrExact d lam V η β r|
        = |r| ^ (η - (d : ℝ)) * (|r| ^ ((d : ℝ) - η) *
            |regularizedInterfaceCorrExact d lam V η β r|) := by
            rw [← mul_assoc, ← Real.rpow_add hpos,
              show η - (d : ℝ) + ((d : ℝ) - η) = 0 by ring, Real.rpow_zero, one_mul]
      _ ≤ |r| ^ (η - (d : ℝ)) * K :=
            mul_le_mul_of_nonneg_left hb.le (Real.rpow_nonneg hpos.le _)
      _ = K * |r| ^ (η - (d : ℝ)) := mul_comm _ _
  have hB_near : ∀ r : ℝ, |r| ≤ R₀ → |regularizedInterfaceCorrExact d lam V η β r| ≤ B₀ :=
    fun r hr ↦ hrmax (abs_le.mp hr)
  let M₀ : ℝ := max B₀ (K * R₀ ^ (η - (d : ℝ))) + 1
  let M₁ : ℝ := max K (B₀ * R₀ ^ ((d : ℝ) - η)) + 1
  refine ⟨⟨M₀, by positivity, fun r ↦ ?_⟩, ⟨M₁, by positivity, fun r hr ↦ ?_⟩⟩
  · by_cases hle : |r| ≤ R₀
    · exact (hB_near r hle).trans ((le_max_left _ _).trans (by linarith))
    · have hgt : R₀ ≤ |r| := (lt_of_not_ge hle).le
      have hpow : |r| ^ (η - (d : ℝ)) ≤ R₀ ^ (η - (d : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos hR₀_pos hgt (by linarith)
      exact (hfar r hgt).trans ((mul_le_mul_of_nonneg_left hpow hK.le).trans
        ((le_max_right _ _).trans (by linarith)))
  · by_cases hle : r ≤ R₀
    · have hpow : r ^ ((d : ℝ) - η) ≤ R₀ ^ ((d : ℝ) - η) :=
        Real.rpow_le_rpow hr.le hle (by linarith)
      have h1 : B₀ ≤ B₀ * R₀ ^ ((d : ℝ) - η) * r ^ (η - (d : ℝ)) := by
        calc B₀ = B₀ * (r ^ ((d : ℝ) - η) * r ^ (η - (d : ℝ))) := by
              rw [← Real.rpow_add hr, show (d : ℝ) - η + (η - (d : ℝ)) = 0 by ring,
                Real.rpow_zero, mul_one]
          _ ≤ B₀ * (R₀ ^ ((d : ℝ) - η) * r ^ (η - (d : ℝ))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow
                (Real.rpow_nonneg hr.le _)) hB₀
          _ = B₀ * R₀ ^ ((d : ℝ) - η) * r ^ (η - (d : ℝ)) := by ring
      exact (hB_near r (by rwa [abs_of_pos hr])).trans (h1.trans (mul_le_mul_of_nonneg_right
        ((le_max_right _ _).trans (by linarith)) (Real.rpow_nonneg hr.le _)))
    · have hgt : R₀ ≤ |r| := by rw [abs_of_pos hr]; exact (lt_of_not_ge hle).le
      have hfar' := hfar r hgt
      rw [abs_of_pos hr] at hfar'
      exact hfar'.trans (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (by linarith))
        (Real.rpow_nonneg hr.le _))

/-- **Asymptotic branch sign and `η = 1` pole (`eq:asympt_sypergeom`, Eq. (S71),
`supp.tex:1377-1383, 1414`)**:
1. Writing `z ^ (-a)` directly for `z = -r^2 / β^2 < 0` produces a non-real complex number
   (`Im ≠ 0`), rather than `(-z) ^ (-a)`.
2. The condition `"unless a - b is an integer"` is vacuous (`b - a = 1 / 2 ∉ ℤ`), while at `η = 1`
   (`c - a = (η - 1) / 2 = 0`) `\lambda_1` hits the pole of `\Gamma((η - 1) / 2)` (`= 0` in Lean)
   and `|r|^{d - η} C^R_{xx}(0, r; β) → 0` (`O(|r|^{-d})`), refuting `supp.tex:1414`'s claim
   `C^R_{xx} ~ |r|^{η - d}` at `η = 1`. -/
theorem erratum_asympt_sign_and_pole :
    ((-(4 : ℝ) : ℂ) ^ (-((((3 : ℕ) : ℝ) - (1 / 2 : ℝ)) / 2 : ℝ) : ℂ)).im ≠ 0 ∧
    (∀ k : ℤ, ((((3 : ℝ) - 1 + 1) / 2) - ((3 : ℝ) - 1) / 2) ≠ k) ∧
    (regularizedInterfaceCorrAsymptCoeff 3 1 1 1 = 0 ∧
      Tendsto (fun rNorm : ℝ ↦ rNorm ^ ((3 : ℝ) - 1) *
        regularizedInterfaceCorrExact 3 1 1 1 1 rNorm) atTop (𝓝 0)) := by
  refine ⟨?_, fun k hk ↦ ?_, regularizedInterfaceCorrAsymptCoeff_eta_one 3 1 1, ?_⟩
  · have hne : (-(4 : ℝ) : ℂ) ≠ 0 := by norm_num
    have hlog4 : Complex.log (-(4 : ℝ) : ℂ) = (Real.log 4 : ℂ) + (Real.pi : ℂ) * Complex.I := by
      apply Complex.ext
      · simp [Complex.log_re]
      · simp only [Complex.log_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_im,
          Complex.I_re, Complex.ofReal_re, mul_one, mul_zero, zero_add, add_zero]
        rw [show (-(4 : ℝ) : ℂ) = ((-4 : ℝ) : ℂ) by norm_num,
          Complex.arg_ofReal_of_neg (by norm_num : (-4 : ℝ) < 0)]
    have him : ((-(4 : ℝ) : ℂ) ^ (-((((3 : ℕ) : ℝ) - (1 / 2 : ℝ)) / 2 : ℝ) : ℂ)).im =
        (4 : ℝ) ^ (-5 / 4 : ℝ) * Real.sin (-5 / 4 * Real.pi) := by
      rw [Complex.cpow_def_of_ne_zero hne, hlog4,
        show (-((((3 : ℕ) : ℝ) - (1 / 2 : ℝ)) / 2 : ℝ) : ℂ) = ((-5 / 4 : ℝ) : ℂ) by norm_num,
        add_mul, Complex.exp_add, ← Complex.ofReal_mul, ← Complex.ofReal_exp,
        show (Real.pi : ℂ) * Complex.I * ((-5 / 4 : ℝ) : ℂ) =
          ((-5 / 4 * Real.pi : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_ofReal_mul_I, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, add_zero, ← Real.rpow_def_of_pos (by norm_num)]
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_im, Complex.I_re,
        zero_add, mul_one, mul_zero, add_zero, Complex.ofReal_re]
    rw [him]
    refine mul_ne_zero (Real.rpow_pos_of_pos (by norm_num) _).ne' ?_
    rw [show (-5 / 4 * Real.pi : ℝ) = -(Real.pi / 4 + Real.pi) by ring, Real.sin_neg,
      Real.sin_add_pi, neg_neg, Real.sin_pi_div_four]
    positivity
  · have h2 : (2 : ℤ) * k = 1 := by
      exact_mod_cast (by linarith : (2 : ℝ) * (k : ℝ) = 1)
    omega
  · simpa using regularizedInterfaceCorrExact_tendsto_mul_rpow 3 (by omega) 1 1 1 1
      (by norm_num) one_pos

end AsymptoticsAndErratum5

end Papers.arxiv_2109_05288

end

