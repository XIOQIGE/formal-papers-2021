module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cameron Davies, Tongseok Lim, Robert J.
   McCann, "Classifying Minimum Energy States for Interacting Particles: Spherical Shells",
   arXiv:2107.11718, https://arxiv.org/abs/2107.11718, DOI: https://doi.org/10.1137/21m1455309.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_11718.LopesFourierPrep

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Lopes's Fourier Energy Identity (Appendix A.1)

Formalizes Proposition A.1 from `main.tex` and provides the explicit counterexample disproving the
misstated constant `paperLopesConstant` at `(n, \alpha) = (1, 1)`.

## Main declarations

* `Papers.arxiv_2107_11718.integrable_lopesFourierIntegrand`,
  `Papers.arxiv_2107_11718.lopes_formula`,
  `Papers.arxiv_2107_11718.not_lopes_formula_paperConstant`.

## Source correspondence

* `main.tex`: Appendix A, Proposition A.1 (Eq. (A.4), lines 1107–1147).

## Formalization notes

* `main.tex:1115` states `2^{\alpha + n/2}` instead of
  `\pi^{-\alpha - n/2}` under the `2\pi` Fourier convention (`not_lopes_formula_paperConstant`).
-/

public section

noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal NNReal RealInnerProductSpace FourierTransform Topology ComplexConjugate

namespace Papers.arxiv_2107_11718

private lemma nontrivial_euclideanSpace {n : ℕ} [NeZero n] :
    Nontrivial (EuclideanSpace ℝ (Fin n)) := by
  let i0 : Fin n := ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩
  refine ⟨⟨0, EuclideanSpace.single i0 (1 : ℝ), fun h ↦ ?_⟩⟩
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i0) h
  simp at h0

private lemma gamma_neg_half_neg_of_Ioo {α : ℝ} (hα : α ∈ Ioo 0 2) :
    Real.Gamma (-α / 2) < 0 := by
  have hrec := Real.Gamma_add_one (s := -α / 2) (by linarith [hα.1])
  have hpos : 0 < Real.Gamma (-α / 2 + 1) := Real.Gamma_pos_of_pos (by linarith [hα.2])
  rw [hrec] at hpos
  nlinarith [hα.1]

private lemma gamma_neg_half_pos_of_Ioo {α : ℝ} (hα : α ∈ Ioo 2 4) :
    0 < Real.Gamma (-α / 2) := by
  have h1 := Real.Gamma_add_one (s := -α / 2) (by linarith [hα.1])
  have h2 := Real.Gamma_add_one (s := -α / 2 + 1) (by linarith [hα.1])
  have hpos : 0 < Real.Gamma (-α / 2 + 1 + 1) := Real.Gamma_pos_of_pos (by linarith [hα.2])
  rw [h2, h1] at hpos
  have hcoef : 0 < (-α / 2 + 1) * (-α / 2) :=
    mul_pos_of_neg_of_neg (by linarith [hα.1]) (by linarith [hα.1])
  nlinarith

private lemma integral_exp_neg_pi_norm_sq_div_prod {n : ℕ} {t : ℝ} (ht : 0 < t)
    (μ ν : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    ∫ z, Real.exp (-(Real.pi * ‖z.1 - z.2‖ ^ 2 / t)) ∂(μ.prod ν) =
      t ^ ((n : ℝ) / 2) *
        ∫ ξ : EuclideanSpace ℝ (Fin n),
          Real.exp (-(Real.pi * t * ‖ξ‖ ^ 2)) *
            (measureFourierTransform μ ξ * starRingEnd ℂ (measureFourierTransform ν ξ)).re := by
  have hint_gauss : Integrable (fun ξ : EuclideanSpace ℝ (Fin n) ↦
      Real.exp (-(Real.pi * t * ‖ξ‖ ^ 2))) volume := by
    have hb : 0 < ((Real.pi * t : ℝ) : ℂ).re := by
      rw [Complex.ofReal_re]; exact mul_pos Real.pi_pos ht
    have h := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add hb 0
      (0 : EuclideanSpace ℝ (Fin n))).norm
    refine h.congr (.of_forall fun ξ ↦ ?_)
    dsimp only
    rw [zero_mul, add_zero, show -((Real.pi * t : ℝ) : ℂ) * ↑‖ξ‖ ^ 2 =
        ((-(Real.pi * t * ‖ξ‖ ^ 2) : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_exp, Complex.ofReal_re]
  have hint_prod : Integrable (Function.uncurry fun
      (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) (ξ : EuclideanSpace ℝ (Fin n)) ↦
        Complex.exp ((-(2 * Real.pi * ⟪ξ, z.1 - z.2⟫) : ℝ) * Complex.I) *
          Complex.exp (-(Real.pi * t : ℂ) * ‖ξ‖ ^ 2)) ((μ.prod ν).prod volume) := by
    refine ((integrable_const (1 : ℝ)).mul_prod hint_gauss).mono ?_ ?_
    · exact (by fun_prop : Continuous fun p :
        (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) × EuclideanSpace ℝ (Fin n) ↦
          Complex.exp ((-(2 * Real.pi * ⟪p.2, p.1.1 - p.1.2⟫) : ℝ) * Complex.I) *
            Complex.exp (-(Real.pi * t : ℂ) * ‖p.2‖ ^ 2)).aestronglyMeasurable
    · refine ae_of_all _ fun ⟨z, ξ⟩ ↦ ?_
      have hexp_c : -(↑Real.pi * ↑t : ℂ) * ↑‖ξ‖ ^ 2 = ↑(-(Real.pi * t * ‖ξ‖ ^ 2)) := by
        push_cast; ring
      rw [Function.uncurry_apply_pair, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, one_mul,
        hexp_c, Complex.norm_exp, Complex.ofReal_re, Real.norm_of_nonneg (Real.exp_pos _).le]
  have hswap := integral_integral_swap hint_prod
  have hinner_z (ξ : EuclideanSpace ℝ (Fin n)) :
      ∫ z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
        Complex.exp ((-(2 * Real.pi * ⟪ξ, z.1 - z.2⟫) : ℝ) * Complex.I) *
          Complex.exp (-(Real.pi * t : ℂ) * ‖ξ‖ ^ 2) ∂(μ.prod ν) =
        Complex.exp (-(Real.pi * t : ℂ) * ‖ξ‖ ^ 2) *
          (measureFourierTransform μ ξ * starRingEnd ℂ (measureFourierTransform ν ξ)) := by
    rw [integral_mul_const, mul_comm]
    congr 1
    have hsep : (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        Complex.exp ((-(2 * Real.pi * ⟪ξ, z.1 - z.2⟫) : ℝ) * Complex.I)) =
        fun z ↦ Complex.exp ((-(2 * Real.pi * ⟪ξ, z.1⟫) : ℝ) * Complex.I) *
          starRingEnd ℂ (Complex.exp ((-(2 * Real.pi * ⟪ξ, z.2⟫) : ℝ) * Complex.I)) := by
      ext z
      have hconj : starRingEnd ℂ (Complex.exp ((-(2 * Real.pi * ⟪ξ, z.2⟫) : ℝ) * Complex.I)) =
          Complex.exp (((2 * Real.pi * ⟪ξ, z.2⟫ : ℝ) : ℂ) * Complex.I) := by
        rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]
        congr 1; push_cast; ring
      rw [hconj, ← Complex.exp_add, inner_sub_right]
      congr 1; push_cast; ring
    rw [hsep, integral_prod_mul (μ := μ) (ν := ν)
        (fun x ↦ Complex.exp ((-(2 * Real.pi * ⟪ξ, x⟫) : ℝ) * Complex.I))
        (fun y ↦ starRingEnd ℂ (Complex.exp ((-(2 * Real.pi * ⟪ξ, y⟫) : ℝ) * Complex.I))),
      integral_conj, measureFourierTransform_apply, measureFourierTransform_apply]
  have hint_z_c : Integrable (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      ∫ ξ : EuclideanSpace ℝ (Fin n),
        Complex.exp ((-(2 * Real.pi * ⟪ξ, z.1 - z.2⟫) : ℝ) * Complex.I) *
          Complex.exp (-(Real.pi * t : ℂ) * ‖ξ‖ ^ 2)) (μ.prod ν) :=
    hint_prod.integral_prod_left
  have heq_lhs : ∫ z, Real.exp (-(Real.pi * ‖z.1 - z.2‖ ^ 2 / t)) ∂(μ.prod ν) =
      t ^ ((n : ℝ) / 2) * (∫ z, ∫ ξ : EuclideanSpace ℝ (Fin n),
        Complex.exp ((-(2 * Real.pi * ⟪ξ, z.1 - z.2⟫) : ℝ) * Complex.I) *
          Complex.exp (-(Real.pi * t : ℂ) * ‖ξ‖ ^ 2) ∂volume ∂(μ.prod ν)).re := by
    have hre : ∫ z, Real.exp (-(Real.pi * ‖z.1 - z.2‖ ^ 2 / t)) ∂(μ.prod ν) =
        t ^ ((n : ℝ) / 2) * ∫ z, (∫ ξ : EuclideanSpace ℝ (Fin n),
          Complex.exp ((-(2 * Real.pi * ⟪ξ, z.1 - z.2⟫) : ℝ) * Complex.I) *
            Complex.exp (-(Real.pi * t : ℂ) * ‖ξ‖ ^ 2)).re ∂(μ.prod ν) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (.of_forall fun z ↦ real_exp_neg_pi_norm_sq_div_eq ht (z.1 - z.2))
    have hire : (∫ z, ∫ ξ : EuclideanSpace ℝ (Fin n),
        Complex.exp ((-(2 * Real.pi * ⟪ξ, z.1 - z.2⟫) : ℝ) * Complex.I) *
          Complex.exp (-(Real.pi * t : ℂ) * ‖ξ‖ ^ 2) ∂volume ∂(μ.prod ν)).re =
        ∫ z, (∫ ξ : EuclideanSpace ℝ (Fin n),
          Complex.exp ((-(2 * Real.pi * ⟪ξ, z.1 - z.2⟫) : ℝ) * Complex.I) *
            Complex.exp (-(Real.pi * t : ℂ) * ‖ξ‖ ^ 2)).re ∂(μ.prod ν) := by
      simpa only [RCLike.re_to_complex] using (integral_re hint_z_c).symm
    rw [hre, ← hire]
  rw [heq_lhs, hswap]
  simp_rw [hinner_z]
  have hint_xi : Integrable (fun ξ : EuclideanSpace ℝ (Fin n) ↦
      Complex.exp (-(Real.pi * t : ℂ) * ‖ξ‖ ^ 2) *
        (measureFourierTransform μ ξ * starRingEnd ℂ (measureFourierTransform ν ξ))) volume := by
    refine hint_gauss.mono ?_ ?_
    · exact ((by fun_prop : Continuous fun ξ : EuclideanSpace ℝ (Fin n) ↦
        Complex.exp (-(Real.pi * t : ℂ) * ‖ξ‖ ^ 2)).mul
        ((continuous_measureFourierTransform μ).mul (Complex.continuous_conj.comp
          (continuous_measureFourierTransform ν)))).aestronglyMeasurable
    · refine ae_of_all _ fun ξ ↦ ?_
      have hexp_c : -(↑Real.pi * ↑t : ℂ) * ↑‖ξ‖ ^ 2 = ↑(-(Real.pi * t * ‖ξ‖ ^ 2)) := by
        push_cast; ring
      rw [norm_mul, hexp_c, Complex.norm_exp, Complex.ofReal_re,
        Real.norm_of_nonneg (Real.exp_pos _).le]
      have hbd1 : ‖measureFourierTransform μ ξ‖ ≤ 1 := norm_measureFourierTransform_le_one μ ξ
      have hbd2 : ‖starRingEnd ℂ (measureFourierTransform ν ξ)‖ ≤ 1 := by
        simpa only [RCLike.norm_conj] using norm_measureFourierTransform_le_one ν ξ
      calc Real.exp (-(Real.pi * t * ‖ξ‖ ^ 2)) *
            ‖measureFourierTransform μ ξ * starRingEnd ℂ (measureFourierTransform ν ξ)‖
          = Real.exp (-(Real.pi * t * ‖ξ‖ ^ 2)) *
              (‖measureFourierTransform μ ξ‖ * ‖starRingEnd ℂ (measureFourierTransform ν ξ)‖) := by
            rw [norm_mul]
        _ ≤ Real.exp (-(Real.pi * t * ‖ξ‖ ^ 2)) * (1 * 1) := by gcongr
        _ = Real.exp (-(Real.pi * t * ‖ξ‖ ^ 2)) := by simp only [mul_one]
  have hire2 : (∫ ξ : EuclideanSpace ℝ (Fin n),
      Complex.exp (-(Real.pi * t : ℂ) * ‖ξ‖ ^ 2) *
        (measureFourierTransform μ ξ * starRingEnd ℂ (measureFourierTransform ν ξ))).re =
      ∫ ξ : EuclideanSpace ℝ (Fin n),
        (Complex.exp (-(Real.pi * t : ℂ) * ‖ξ‖ ^ 2) *
          (measureFourierTransform μ ξ * starRingEnd ℂ (measureFourierTransform ν ξ))).re := by
    simpa only [RCLike.re_to_complex] using (integral_re hint_xi).symm
  rw [hire2]
  congr 1
  refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
  dsimp only
  have hexp_c : Complex.exp (-(Real.pi * t : ℂ) * ‖ξ‖ ^ 2) =
      ((Real.exp (-(Real.pi * t * ‖ξ‖ ^ 2)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp]; congr 1; push_cast; ring
  rw [hexp_c, Complex.re_ofReal_mul]

private lemma fourier_integrand_comb_eq {n : ℕ} (t : ℝ) (ht : 0 < t)
    (μ ν : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    ((∫ ξ, Real.exp (-(Real.pi * t * ‖ξ‖ ^ 2)) *
        (measureFourierTransform μ ξ * starRingEnd ℂ (measureFourierTransform μ ξ)).re) -
      2 * (∫ ξ, Real.exp (-(Real.pi * t * ‖ξ‖ ^ 2)) *
        (measureFourierTransform μ ξ * starRingEnd ℂ (measureFourierTransform ν ξ)).re) +
      (∫ ξ, Real.exp (-(Real.pi * t * ‖ξ‖ ^ 2)) *
        (measureFourierTransform ν ξ * starRingEnd ℂ (measureFourierTransform ν ξ)).re)) =
      ∫ ξ, Real.exp (-(Real.pi * t * ‖ξ‖ ^ 2)) * ‖signedFourierDiff μ ν ξ‖ ^ 2 := by
  have hb : 0 < ((Real.pi * t : ℝ) : ℂ).re := by
    rw [Complex.ofReal_re]; exact mul_pos Real.pi_pos ht
  have hint_g : Integrable (fun ξ : EuclideanSpace ℝ (Fin n) ↦
      Real.exp (-(Real.pi * t * ‖ξ‖ ^ 2))) volume :=
    (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add hb 0
      (0 : EuclideanSpace ℝ (Fin n))).norm.congr (.of_forall fun ξ ↦ by
      dsimp only
      rw [zero_mul, add_zero, show -((Real.pi * t : ℝ) : ℂ) * ↑‖ξ‖ ^ 2 =
          ((-(Real.pi * t * ‖ξ‖ ^ 2) : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_exp, Complex.ofReal_re])
  have hint_f (μ₁ μ₂ : Measure (EuclideanSpace ℝ (Fin n)))
      [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] :
      Integrable (fun ξ : EuclideanSpace ℝ (Fin n) ↦
        Real.exp (-(Real.pi * t * ‖ξ‖ ^ 2)) *
          (measureFourierTransform μ₁ ξ * starRingEnd ℂ (measureFourierTransform μ₂ ξ)).re)
        volume := by
    refine hint_g.mono ?_ ?_
    · exact ((by fun_prop : Continuous fun ξ : EuclideanSpace ℝ (Fin n) ↦
        Real.exp (-(Real.pi * t * ‖ξ‖ ^ 2))).mul (Complex.continuous_re.comp
          ((continuous_measureFourierTransform μ₁).mul (Complex.continuous_conj.comp
            (continuous_measureFourierTransform μ₂))))).aestronglyMeasurable
    · refine ae_of_all _ fun ξ ↦ ?_
      rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
      have hre : ‖(measureFourierTransform μ₁ ξ *
          starRingEnd ℂ (measureFourierTransform μ₂ ξ)).re‖ ≤ 1 := by
        calc ‖(measureFourierTransform μ₁ ξ *
              starRingEnd ℂ (measureFourierTransform μ₂ ξ)).re‖
            ≤ ‖measureFourierTransform μ₁ ξ *
                starRingEnd ℂ (measureFourierTransform μ₂ ξ)‖ := Complex.abs_re_le_norm _
          _ = ‖measureFourierTransform μ₁ ξ‖ * ‖measureFourierTransform μ₂ ξ‖ := by
              rw [norm_mul, RCLike.norm_conj]
          _ ≤ 1 * 1 := mul_le_mul (norm_measureFourierTransform_le_one μ₁ ξ)
              (norm_measureFourierTransform_le_one μ₂ ξ) (norm_nonneg _) zero_le_one
          _ = 1 := one_mul 1
      exact mul_le_of_le_one_right (Real.exp_pos _).le hre
  have hsub := integral_sub (hint_f μ μ) ((hint_f μ ν).const_mul 2)
  have hadd := integral_add ((hint_f μ μ).sub ((hint_f μ ν).const_mul 2)) (hint_f ν ν)
  dsimp only [Pi.sub_apply, Pi.add_apply] at hsub hadd
  rw [← integral_const_mul, ← hsub, ← hadd]
  refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
  have hnorm : ‖signedFourierDiff μ ν ξ‖ ^ 2 =
      (measureFourierTransform μ ξ * starRingEnd ℂ (measureFourierTransform μ ξ)).re -
        2 * (measureFourierTransform μ ξ * starRingEnd ℂ (measureFourierTransform ν ξ)).re +
        (measureFourierTransform ν ξ * starRingEnd ℂ (measureFourierTransform ν ξ)).re := by
    have h1 : ‖signedFourierDiff μ ν ξ‖ ^ 2 =
        (signedFourierDiff μ ν ξ * starRingEnd ℂ (signedFourierDiff μ ν ξ)).re := by
      rw [Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
    have hconj_swap :
        (measureFourierTransform ν ξ * starRingEnd ℂ (measureFourierTransform μ ξ)).re =
          (measureFourierTransform μ ξ * starRingEnd ℂ (measureFourierTransform ν ξ)).re := by
      have := Complex.conj_re (measureFourierTransform μ ξ *
        starRingEnd ℂ (measureFourierTransform ν ξ))
      rw [map_mul, Complex.conj_conj, mul_comm] at this
      exact this
    rw [h1, signedFourierDiff_apply, map_sub, mul_sub, sub_mul, sub_mul, Complex.sub_re,
      Complex.sub_re, Complex.sub_re, hconj_swap]
    ring
  dsimp only
  rw [hnorm]; ring

private lemma lopes_time_swap_and_euler {n : ℕ} [NeZero n] {α : ℝ}
    (hα_pos : 0 < α) (hα_lt : α < 4) (hα_ne : α ≠ 2)
    {μ ν : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (ht_int : IntegrableOn (fun t : ℝ ↦
      t ^ ((α + (n : ℝ)) / 2 - 1) * ∫ ξ : EuclideanSpace ℝ (Fin n),
        Real.exp (-(Real.pi * t * ‖ξ‖ ^ 2)) * ‖signedFourierDiff μ ν ξ‖ ^ 2) (Ioi 0))
    (ht_val : ∫ t in Ioi (0 : ℝ), t ^ ((α + (n : ℝ)) / 2 - 1) *
        ∫ ξ : EuclideanSpace ℝ (Fin n),
          Real.exp (-(Real.pi * t * ‖ξ‖ ^ 2)) * ‖signedFourierDiff μ ν ξ‖ ^ 2 =
      Real.pi ^ (α / 2) * Real.Gamma (-α / 2) *
        ((∫ z, ‖z.1 - z.2‖ ^ α ∂(μ.prod μ)) - 2 * (∫ z, ‖z.1 - z.2‖ ^ α ∂(μ.prod ν)) +
          (∫ z, ‖z.1 - z.2‖ ^ α ∂(ν.prod ν)))) :
    Integrable (fun ξ ↦ ‖ξ‖ ^ (-α - (n : ℝ)) * ‖signedFourierDiff μ ν ξ‖ ^ 2) volume ∧
      (∫ z, ‖z.1 - z.2‖ ^ α ∂(μ.prod μ)) - 2 * (∫ z, ‖z.1 - z.2‖ ^ α ∂(μ.prod ν)) +
        (∫ z, ‖z.1 - z.2‖ ^ α ∂(ν.prod ν)) =
        lopesConstant n α *
          ∫ ξ, ‖ξ‖ ^ (-α - (n : ℝ)) * ‖signedFourierDiff μ ν ξ‖ ^ 2 := by
  have hpi_Gamma_ne : Real.pi ^ (α / 2) * Real.Gamma (-α / 2) ≠ 0 := by
    refine mul_ne_zero (Real.rpow_pos_of_pos Real.pi_pos _).ne' (Real.Gamma_ne_zero fun m hm ↦ ?_)
    have hm1 : m = 0 ∨ m = 1 ∨ 2 ≤ m := by omega
    rcases hm1 with rfl | rfl | hm2
    · simp at hm; linarith
    · simp at hm; exact hα_ne (by linarith)
    · have : (2 : ℝ) ≤ m := by exact_mod_cast hm2
      linarith
  have ht_nonneg : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] fun t : ℝ ↦
      t ^ ((α + (n : ℝ)) / 2 - 1) * ∫ ξ : EuclideanSpace ℝ (Fin n),
        Real.exp (-(Real.pi * t * ‖ξ‖ ^ 2)) * ‖signedFourierDiff μ ν ξ‖ ^ 2 :=
    ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦
      mul_nonneg (Real.rpow_nonneg ht.le _)
        (integral_nonneg fun ξ ↦ mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
  have hl_tot : ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ ((α + (n : ℝ)) / 2 - 1) *
        ∫ ξ : EuclideanSpace ℝ (Fin n),
          Real.exp (-(Real.pi * t * ‖ξ‖ ^ 2)) * ‖signedFourierDiff μ ν ξ‖ ^ 2) =
      ENNReal.ofReal (Real.pi ^ (α / 2) * Real.Gamma (-α / 2) *
        ((∫ z, ‖z.1 - z.2‖ ^ α ∂(μ.prod μ)) - 2 * (∫ z, ‖z.1 - z.2‖ ^ α ∂(μ.prod ν)) +
          (∫ z, ‖z.1 - z.2‖ ^ α ∂(ν.prod ν)))) := by
    rw [← ht_val, ofReal_integral_eq_lintegral_ofReal ht_int ht_nonneg]
  set G : ℝ × EuclideanSpace ℝ (Fin n) → ℝ≥0∞ := fun p ↦
    ENNReal.ofReal (p.1 ^ ((α + (n : ℝ)) / 2 - 1) *
      Real.exp (-(Real.pi * p.1 * ‖p.2‖ ^ 2)) * ‖signedFourierDiff μ ν p.2‖ ^ 2)
  have hG_meas : Measurable G := by fun_prop
  have hl_inner (t : ℝ) (ht : 0 < t) :
      ∫⁻ ξ : EuclideanSpace ℝ (Fin n), G (t, ξ) =
        ENNReal.ofReal (t ^ ((α + (n : ℝ)) / 2 - 1) *
          ∫ ξ : EuclideanSpace ℝ (Fin n),
            Real.exp (-(Real.pi * t * ‖ξ‖ ^ 2)) * ‖signedFourierDiff μ ν ξ‖ ^ 2) := by
    have hb : 0 < ((Real.pi * t : ℝ) : ℂ).re := by
      rw [Complex.ofReal_re]; exact mul_pos Real.pi_pos ht
    have hint_g : Integrable (fun ξ : EuclideanSpace ℝ (Fin n) ↦
        Real.exp (-(Real.pi * t * ‖ξ‖ ^ 2))) volume :=
      (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add hb 0
        (0 : EuclideanSpace ℝ (Fin n))).norm.congr (.of_forall fun ξ ↦ by
        dsimp only
        rw [zero_mul, add_zero, show -((Real.pi * t : ℝ) : ℂ) * ↑‖ξ‖ ^ 2 =
            ((-(Real.pi * t * ‖ξ‖ ^ 2) : ℝ) : ℂ) by push_cast; ring,
          Complex.norm_exp, Complex.ofReal_re])
    have hint_xi : Integrable (fun ξ : EuclideanSpace ℝ (Fin n) ↦
        Real.exp (-(Real.pi * t * ‖ξ‖ ^ 2)) * ‖signedFourierDiff μ ν ξ‖ ^ 2) volume := by
      refine (hint_g.const_mul 4).mono ?_ ?_
      · exact ((by fun_prop : Continuous fun ξ : EuclideanSpace ℝ (Fin n) ↦
          Real.exp (-(Real.pi * t * ‖ξ‖ ^ 2))).mul
          ((continuous_signedFourierDiff μ ν).norm.pow 2)).aestronglyMeasurable
      · refine ae_of_all _ fun ξ ↦ ?_
        have hbd : ‖signedFourierDiff μ ν ξ‖ ^ 2 ≤ 4 := by
          have := norm_signedFourierDiff_le_two μ ν ξ
          nlinarith [norm_nonneg (signedFourierDiff μ ν ξ)]
        rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _)),
          Real.norm_of_nonneg (mul_nonneg (by norm_num) (Real.exp_pos _).le)]
        nlinarith [Real.exp_pos (-(Real.pi * t * ‖ξ‖ ^ 2))]
    have hcm := integral_const_mul (μ := volume) (t ^ ((α + (n : ℝ)) / 2 - 1))
      (fun ξ : EuclideanSpace ℝ (Fin n) ↦
        Real.exp (-(Real.pi * t * ‖ξ‖ ^ 2)) * ‖signedFourierDiff μ ν ξ‖ ^ 2)
    rw [← hcm, ofReal_integral_eq_lintegral_ofReal (hint_xi.const_mul _)
      (ae_of_all _ fun ξ ↦ mul_nonneg (Real.rpow_nonneg ht.le _)
        (mul_nonneg (Real.exp_pos _).le (sq_nonneg _)))]
    refine lintegral_congr fun ξ ↦ ?_
    simp only [G, mul_assoc]
  rw [← setLIntegral_congr_fun measurableSet_Ioi hl_inner,
    lintegral_lintegral_swap hG_meas.aemeasurable] at hl_tot
  have han : 0 < (α + (n : ℝ)) / 2 := by positivity
  set K : ℝ := Real.Gamma ((α + (n : ℝ)) / 2) * Real.pi ^ (-((α + (n : ℝ)) / 2))
  have hKpos : 0 < K := mul_pos (Real.Gamma_pos_of_pos han) (Real.rpow_pos_of_pos Real.pi_pos _)
  have hl_xi : ∀ᵐ ξ : EuclideanSpace ℝ (Fin n) ∂volume,
      ∫⁻ t in Ioi (0 : ℝ), G (t, ξ) =
        ENNReal.ofReal K *
          ENNReal.ofReal (‖ξ‖ ^ (-α - (n : ℝ)) * ‖signedFourierDiff μ ν ξ‖ ^ 2) := by
    have h0_null : (volume : Measure (EuclideanSpace ℝ (Fin n))) {0} = 0 := by
      have := nontrivial_euclideanSpace (n := n)
      exact measure_singleton 0
    filter_upwards [compl_mem_ae_iff.mpr h0_null] with ξ hξ
    have hξ0 : ξ ≠ 0 := hξ
    have hnorm_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ0
    have hr_pos : 0 < Real.pi * ‖ξ‖ ^ 2 := mul_pos Real.pi_pos (sq_pos_of_pos hnorm_pos)
    have hint_t : IntegrableOn (fun t : ℝ ↦ t ^ ((α + (n : ℝ)) / 2 - 1) *
        Real.exp (-(Real.pi * ‖ξ‖ ^ 2 * t)) * ‖signedFourierDiff μ ν ξ‖ ^ 2) (Ioi 0) :=
      (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi han hr_pos).mul_const
        (‖signedFourierDiff μ ν ξ‖ ^ 2)
    have hval_t := Real.integral_rpow_mul_exp_neg_mul_Ioi han hr_pos
    have heq_t : ∫ t in Ioi (0 : ℝ), t ^ ((α + (n : ℝ)) / 2 - 1) *
          Real.exp (-(Real.pi * t * ‖ξ‖ ^ 2)) * ‖signedFourierDiff μ ν ξ‖ ^ 2 =
        K * (‖ξ‖ ^ (-α - (n : ℝ)) * ‖signedFourierDiff μ ν ξ‖ ^ 2) := by
      rw [integral_mul_const]
      have hcongr : ∫ t in Ioi (0 : ℝ),
          t ^ ((α + (n : ℝ)) / 2 - 1) * Real.exp (-(Real.pi * t * ‖ξ‖ ^ 2)) =
          ∫ t in Ioi (0 : ℝ),
          t ^ ((α + (n : ℝ)) / 2 - 1) * Real.exp (-(Real.pi * ‖ξ‖ ^ 2 * t)) :=
        setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by rw [mul_right_comm Real.pi t]
      rw [hcongr, hval_t, one_div, Real.inv_rpow hr_pos.le,
        Real.mul_rpow Real.pi_pos.le (sq_nonneg ‖ξ‖), mul_inv,
        ← Real.rpow_neg Real.pi_pos.le, ← Real.rpow_neg (sq_nonneg ‖ξ‖),
        ← Real.rpow_natCast ‖ξ‖ 2, ← Real.rpow_mul hnorm_pos.le]
      have hexp : ((2 : ℕ) : ℝ) * -((α + (n : ℝ)) / 2) = -α - (n : ℝ) := by norm_num; ring
      rw [hexp]; dsimp only [K]; ring
    have hswap_t (t : ℝ) : t ^ ((α + (n : ℝ)) / 2 - 1) *
          Real.exp (-(Real.pi * ‖ξ‖ ^ 2 * t)) * ‖signedFourierDiff μ ν ξ‖ ^ 2 =
        t ^ ((α + (n : ℝ)) / 2 - 1) *
          Real.exp (-(Real.pi * t * ‖ξ‖ ^ 2)) * ‖signedFourierDiff μ ν ξ‖ ^ 2 := by
      rw [mul_right_comm Real.pi (‖ξ‖ ^ 2) t]
    have hof := ofReal_integral_eq_lintegral_ofReal
      (IntegrableOn.congr_fun hint_t (fun t _ ↦ hswap_t t) measurableSet_Ioi)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦
        mul_nonneg (mul_nonneg (Real.rpow_nonneg ht.le _) (Real.exp_pos _).le) (sq_nonneg _))
    rw [heq_t, ENNReal.ofReal_mul hKpos.le] at hof
    exact hof.symm
  rw [lintegral_congr_ae hl_xi] at hl_tot
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at hl_tot
  have hl_fin : ∫⁻ ξ : EuclideanSpace ℝ (Fin n),
      ENNReal.ofReal (‖ξ‖ ^ (-α - (n : ℝ)) * ‖signedFourierDiff μ ν ξ‖ ^ 2) < ⊤ := by
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hKpos).ne'] at hl_tot
    exact ENNReal.top_ne_ofReal hl_tot
  have hint_final : Integrable (fun ξ : EuclideanSpace ℝ (Fin n) ↦
      ‖ξ‖ ^ (-α - (n : ℝ)) * ‖signedFourierDiff μ ν ξ‖ ^ 2) volume := by
    refine ⟨((continuous_norm.measurable.pow_const _).mul
      ((measurable_signedFourierDiff μ ν).norm.pow_const 2)).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun ξ ↦
      mul_nonneg (Real.rpow_nonneg (norm_nonneg ξ) _) (sq_nonneg _))]
    exact hl_fin
  refine ⟨hint_final, ?_⟩
  have hof_final := ofReal_integral_eq_lintegral_ofReal hint_final
    (ae_of_all _ fun ξ ↦ mul_nonneg (Real.rpow_nonneg (norm_nonneg ξ) _) (sq_nonneg _))
  rw [← hof_final, ← ENNReal.ofReal_mul hKpos.le] at hl_tot
  have hreal_eq := (ENNReal.ofReal_eq_ofReal_iff
    (mul_nonneg hKpos.le (integral_nonneg fun ξ ↦
      mul_nonneg (Real.rpow_nonneg (norm_nonneg ξ) _) (sq_nonneg _)))
    ((integral_nonneg_of_ae ht_nonneg).trans_eq ht_val)).mp hl_tot
  have hmul_eq : Real.pi ^ (α / 2) * Real.Gamma (-α / 2) *
      ((∫ z, ‖z.1 - z.2‖ ^ α ∂(μ.prod μ)) - 2 * (∫ z, ‖z.1 - z.2‖ ^ α ∂(μ.prod ν)) +
        (∫ z, ‖z.1 - z.2‖ ^ α ∂(ν.prod ν))) =
      K * ∫ ξ, ‖ξ‖ ^ (-α - (n : ℝ)) * ‖signedFourierDiff μ ν ξ‖ ^ 2 := hreal_eq.symm
  calc (∫ z, ‖z.1 - z.2‖ ^ α ∂(μ.prod μ)) - 2 * (∫ z, ‖z.1 - z.2‖ ^ α ∂(μ.prod ν)) +
        (∫ z, ‖z.1 - z.2‖ ^ α ∂(ν.prod ν))
      = (K / (Real.pi ^ (α / 2) * Real.Gamma (-α / 2))) *
          ∫ ξ, ‖ξ‖ ^ (-α - (n : ℝ)) * ‖signedFourierDiff μ ν ξ‖ ^ 2 := by
        rw [div_mul_eq_mul_div, eq_div_iff hpi_Gamma_ne, ← hmul_eq]; ring
    _ = lopesConstant n α *
          ∫ ξ, ‖ξ‖ ^ (-α - (n : ℝ)) * ‖signedFourierDiff μ ν ξ‖ ^ 2 := by
        congr 1
        rw [lopesConstant_def]
        have hpi_pow : Real.pi ^ (-((α + (n : ℝ)) / 2)) / Real.pi ^ (α / 2) =
            Real.pi ^ (-α - (n : ℝ) / 2) := by
          rw [← Real.rpow_sub Real.pi_pos]; congr 1; ring
        dsimp only [K]
        rw [show (Real.Gamma ((α + (n : ℝ)) / 2) * Real.pi ^ (-((α + (n : ℝ)) / 2))) /
              (Real.pi ^ (α / 2) * Real.Gamma (-α / 2)) =
            (Real.pi ^ (-((α + (n : ℝ)) / 2)) / Real.pi ^ (α / 2)) *
              (Real.Gamma ((α + (n : ℝ)) / 2) / Real.Gamma (-α / 2)) by ring, hpi_pow]

private lemma lopes_formula_Ioo_zero_two {n : ℕ} [NeZero n] {α : ℝ} (hα : α ∈ Ioo 0 2)
    {μ ν : Measure (EuclideanSpace ℝ (Fin n))}
    (hμs : HasCompactSupportMeasure μ) (hνs : HasCompactSupportMeasure ν) :
    Integrable (fun ξ ↦ ‖ξ‖ ^ (-α - (n : ℝ)) * ‖signedFourierDiff μ ν ξ‖ ^ 2) volume ∧
      (∫ z, ‖z.1 - z.2‖ ^ α ∂(μ.prod μ)) - 2 * (∫ z, ‖z.1 - z.2‖ ^ α ∂(μ.prod ν)) +
        (∫ z, ‖z.1 - z.2‖ ^ α ∂(ν.prod ν)) =
        lopesConstant n α *
          ∫ ξ, ‖ξ‖ ^ (-α - (n : ℝ)) * ‖signedFourierDiff μ ν ξ‖ ^ 2 := by
  have := hμs.isProbabilityMeasure
  have := hνs.isProbabilityMeasure
  have hp : α / 2 ∈ Ioo 0 1 := ⟨by linarith [hα.1], by linarith [hα.2]⟩
  set C : ℝ := -Real.Gamma (-α / 2)
  have hCpos : 0 < C := neg_pos.mpr (gamma_neg_half_neg_of_Ioo hα)
  set φ : ℝ → ℝ := fun u ↦ 1 - Real.exp (-u)
  have hkern (μ₁ μ₂ : Measure (EuclideanSpace ℝ (Fin n)))
      (h₁ : HasCompactSupportMeasure μ₁) (h₂ : HasCompactSupportMeasure μ₂) :=
    lopes_hkern_swap (n := n) (α := α) (C := C) hα.1 hCpos (φ := φ) (by fun_prop)
      (fun u hu ↦ sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu)))
      (fun A hA ↦ by
        obtain ⟨hi, hv⟩ := integrableOn_and_integral_one_sub_exp_mul_rpow hp
        rw [← neg_div] at hv
        exact integrableOn_and_integral_scale_div_mul_rpow hp.1 hA (by simp [φ]) hi hv) h₁ h₂
  obtain ⟨hint11, hval11⟩ := hkern μ μ hμs hμs
  obtain ⟨hint12, hval12⟩ := hkern μ ν hμs hνs
  obtain ⟨hint22, hval22⟩ := hkern ν ν hνs hνs
  have hcomb_int := (hint11.sub (hint12.const_mul 2)).add hint22
  have hcomb_val : ∫ t in Ioi (0 : ℝ), ((∫ z, φ (Real.pi * ‖z.1 - z.2‖ ^ 2 / t) *
        t ^ (α / 2 - 1) ∂(μ.prod μ)) -
      2 * (∫ z, φ (Real.pi * ‖z.1 - z.2‖ ^ 2 / t) * t ^ (α / 2 - 1) ∂(μ.prod ν)) +
      (∫ z, φ (Real.pi * ‖z.1 - z.2‖ ^ 2 / t) * t ^ (α / 2 - 1) ∂(ν.prod ν))) =
      C * Real.pi ^ (α / 2) * ((∫ z, ‖z.1 - z.2‖ ^ α ∂(μ.prod μ)) -
        2 * (∫ z, ‖z.1 - z.2‖ ^ α ∂(μ.prod ν)) + (∫ z, ‖z.1 - z.2‖ ^ α ∂(ν.prod ν))) := by
    have hsub := integral_sub hint11 (hint12.const_mul 2)
    have hadd := integral_add (hint11.sub (hint12.const_mul 2)) hint22
    dsimp only [Pi.sub_apply, Pi.add_apply] at hsub hadd
    rw [hsub, integral_const_mul, hval11, hval12] at hadd
    rw [hval22] at hadd
    exact hadd.trans (by ring)
  have heval (t : ℝ) (ht : 0 < t) :
      ((∫ z, φ (Real.pi * ‖z.1 - z.2‖ ^ 2 / t) * t ^ (α / 2 - 1) ∂(μ.prod μ)) -
        2 * (∫ z, φ (Real.pi * ‖z.1 - z.2‖ ^ 2 / t) * t ^ (α / 2 - 1) ∂(μ.prod ν)) +
        (∫ z, φ (Real.pi * ‖z.1 - z.2‖ ^ 2 / t) * t ^ (α / 2 - 1) ∂(ν.prod ν))) =
        -(t ^ ((α + (n : ℝ)) / 2 - 1) * ∫ ξ : EuclideanSpace ℝ (Fin n),
          Real.exp (-(Real.pi * t * ‖ξ‖ ^ 2)) * ‖signedFourierDiff μ ν ξ‖ ^ 2) := by
    have hsplit (μ₁ μ₂ : Measure (EuclideanSpace ℝ (Fin n)))
        [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] :
        ∫ z, φ (Real.pi * ‖z.1 - z.2‖ ^ 2 / t) * t ^ (α / 2 - 1) ∂(μ₁.prod μ₂) =
          t ^ (α / 2 - 1) *
            (1 - ∫ z, Real.exp (-(Real.pi * ‖z.1 - z.2‖ ^ 2 / t)) ∂(μ₁.prod μ₂)) := by
      have hint_e : Integrable (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
          Real.exp (-(Real.pi * ‖z.1 - z.2‖ ^ 2 / t))) (μ₁.prod μ₂) :=
        (integrable_const (1 : ℝ)).mono (by fun_prop)
          (ae_of_all _ fun z ↦ by
            rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg zero_le_one]
            exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg (by positivity) ht.le)))
      rw [integral_mul_const, integral_sub (integrable_const 1) hint_e, integral_const,
        probReal_univ, one_smul, mul_comm]
    rw [hsplit μ μ, hsplit μ ν, hsplit ν ν,
      integral_exp_neg_pi_norm_sq_div_prod ht μ μ,
      integral_exp_neg_pi_norm_sq_div_prod ht μ ν,
      integral_exp_neg_pi_norm_sq_div_prod ht ν ν]
    have hpow : t ^ (α / 2 - 1) * t ^ ((n : ℝ) / 2) = t ^ ((α + (n : ℝ)) / 2 - 1) := by
      rw [← Real.rpow_add ht]; congr 1; ring
    have hfc := fourier_integrand_comb_eq t ht μ ν
    set I00 := ∫ ξ, Real.exp (-(Real.pi * t * ‖ξ‖ ^ 2)) *
      (measureFourierTransform μ ξ * starRingEnd ℂ (measureFourierTransform μ ξ)).re
    set I01 := ∫ ξ, Real.exp (-(Real.pi * t * ‖ξ‖ ^ 2)) *
      (measureFourierTransform μ ξ * starRingEnd ℂ (measureFourierTransform ν ξ)).re
    set I11 := ∫ ξ, Real.exp (-(Real.pi * t * ‖ξ‖ ^ 2)) *
      (measureFourierTransform ν ξ * starRingEnd ℂ (measureFourierTransform ν ξ)).re
    calc t ^ (α / 2 - 1) * (1 - t ^ ((n : ℝ) / 2) * I00) -
          2 * (t ^ (α / 2 - 1) * (1 - t ^ ((n : ℝ) / 2) * I01)) +
          t ^ (α / 2 - 1) * (1 - t ^ ((n : ℝ) / 2) * I11)
        = -(t ^ (α / 2 - 1) * t ^ ((n : ℝ) / 2) * (I00 - 2 * I01 + I11)) := by ring
      _ = -(t ^ ((α + (n : ℝ)) / 2 - 1) *
            ∫ ξ, Real.exp (-(Real.pi * t * ‖ξ‖ ^ 2)) * ‖signedFourierDiff μ ν ξ‖ ^ 2) := by
          rw [hpow, hfc]
  have ht_int' : IntegrableOn (fun t : ℝ ↦
      t ^ ((α + (n : ℝ)) / 2 - 1) * ∫ ξ : EuclideanSpace ℝ (Fin n),
        Real.exp (-(Real.pi * t * ‖ξ‖ ^ 2)) * ‖signedFourierDiff μ ν ξ‖ ^ 2) (Ioi 0) := by
    refine hcomb_int.neg.congr_fun (fun t ht ↦ ?_) measurableSet_Ioi
    dsimp only [Pi.neg_apply, Pi.add_apply, Pi.sub_apply]
    rw [heval t ht, neg_neg]
  have ht_val' : ∫ t in Ioi (0 : ℝ), t ^ ((α + (n : ℝ)) / 2 - 1) *
      ∫ ξ : EuclideanSpace ℝ (Fin n),
        Real.exp (-(Real.pi * t * ‖ξ‖ ^ 2)) * ‖signedFourierDiff μ ν ξ‖ ^ 2 =
      Real.pi ^ (α / 2) * Real.Gamma (-α / 2) *
        ((∫ z, ‖z.1 - z.2‖ ^ α ∂(μ.prod μ)) - 2 * (∫ z, ‖z.1 - z.2‖ ^ α ∂(μ.prod ν)) +
          (∫ z, ‖z.1 - z.2‖ ^ α ∂(ν.prod ν))) := by
    have h1 := congrArg Neg.neg hcomb_val
    rw [← integral_neg] at h1
    have h2 : ∫ t in Ioi (0 : ℝ), -((∫ z, φ (Real.pi * ‖z.1 - z.2‖ ^ 2 / t) *
          t ^ (α / 2 - 1) ∂(μ.prod μ)) -
        2 * (∫ z, φ (Real.pi * ‖z.1 - z.2‖ ^ 2 / t) * t ^ (α / 2 - 1) ∂(μ.prod ν)) +
        (∫ z, φ (Real.pi * ‖z.1 - z.2‖ ^ 2 / t) * t ^ (α / 2 - 1) ∂(ν.prod ν))) =
        ∫ t in Ioi (0 : ℝ), t ^ ((α + (n : ℝ)) / 2 - 1) * ∫ ξ : EuclideanSpace ℝ (Fin n),
          Real.exp (-(Real.pi * t * ‖ξ‖ ^ 2)) * ‖signedFourierDiff μ ν ξ‖ ^ 2 :=
      setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by rw [heval t ht, neg_neg]
    rw [h2] at h1
    rw [h1]; dsimp only [C]; ring
  exact lopes_time_swap_and_euler hα.1 (hα.2.trans (by norm_num)) hα.2.ne ht_int' ht_val'

private lemma lopes_formula_Ioo_two_four {n : ℕ} [NeZero n] {α : ℝ} (hα : α ∈ Ioo 2 4)
    {μ ν : Measure (EuclideanSpace ℝ (Fin n))}
    (hμc : IsCentered μ) (hμs : HasCompactSupportMeasure μ)
    (hνc : IsCentered ν) (hνs : HasCompactSupportMeasure ν) :
    Integrable (fun ξ ↦ ‖ξ‖ ^ (-α - (n : ℝ)) * ‖signedFourierDiff μ ν ξ‖ ^ 2) volume ∧
      (∫ z, ‖z.1 - z.2‖ ^ α ∂(μ.prod μ)) - 2 * (∫ z, ‖z.1 - z.2‖ ^ α ∂(μ.prod ν)) +
        (∫ z, ‖z.1 - z.2‖ ^ α ∂(ν.prod ν)) =
        lopesConstant n α *
          ∫ ξ, ‖ξ‖ ^ (-α - (n : ℝ)) * ‖signedFourierDiff μ ν ξ‖ ^ 2 := by
  have := hμs.isProbabilityMeasure
  have := hνs.isProbabilityMeasure
  have hp : α / 2 ∈ Ioo 1 2 := ⟨by linarith [hα.1], by linarith [hα.2]⟩
  set C : ℝ := Real.Gamma (-α / 2)
  have hCpos : 0 < C := gamma_neg_half_pos_of_Ioo hα
  set φ : ℝ → ℝ := fun u ↦ Real.exp (-u) - 1 + u
  have hkern (μ₁ μ₂ : Measure (EuclideanSpace ℝ (Fin n)))
      (h₁ : HasCompactSupportMeasure μ₁) (h₂ : HasCompactSupportMeasure μ₂) :=
    lopes_hkern_swap (n := n) (α := α) (C := C) (by linarith [hα.1]) hCpos (φ := φ)
      (by fun_prop) (fun u _ ↦ by linarith [Real.add_one_le_exp (-u)])
      (fun A hA ↦ by
        obtain ⟨hi, hv⟩ := integrableOn_and_integral_exp_sub_one_add_mul_rpow hp
        rw [← neg_div] at hv
        exact integrableOn_and_integral_scale_div_mul_rpow (by linarith [hp.1]) hA
          (by simp [φ]) hi hv) h₁ h₂
  obtain ⟨hint11, hval11⟩ := hkern μ μ hμs hμs
  obtain ⟨hint12, hval12⟩ := hkern μ ν hμs hνs
  obtain ⟨hint22, hval22⟩ := hkern ν ν hνs hνs
  have hcomb_int := (hint11.sub (hint12.const_mul 2)).add hint22
  have hcomb_val : ∫ t in Ioi (0 : ℝ), ((∫ z, φ (Real.pi * ‖z.1 - z.2‖ ^ 2 / t) *
        t ^ (α / 2 - 1) ∂(μ.prod μ)) -
      2 * (∫ z, φ (Real.pi * ‖z.1 - z.2‖ ^ 2 / t) * t ^ (α / 2 - 1) ∂(μ.prod ν)) +
      (∫ z, φ (Real.pi * ‖z.1 - z.2‖ ^ 2 / t) * t ^ (α / 2 - 1) ∂(ν.prod ν))) =
      C * Real.pi ^ (α / 2) * ((∫ z, ‖z.1 - z.2‖ ^ α ∂(μ.prod μ)) -
        2 * (∫ z, ‖z.1 - z.2‖ ^ α ∂(μ.prod ν)) + (∫ z, ‖z.1 - z.2‖ ^ α ∂(ν.prod ν))) := by
    have hsub := integral_sub hint11 (hint12.const_mul 2)
    have hadd := integral_add (hint11.sub (hint12.const_mul 2)) hint22
    dsimp only [Pi.sub_apply, Pi.add_apply] at hsub hadd
    rw [hsub, integral_const_mul, hval11, hval12] at hadd
    rw [hval22] at hadd
    exact hadd.trans (by ring)
  have heval (t : ℝ) (ht : 0 < t) :
      ((∫ z, φ (Real.pi * ‖z.1 - z.2‖ ^ 2 / t) * t ^ (α / 2 - 1) ∂(μ.prod μ)) -
        2 * (∫ z, φ (Real.pi * ‖z.1 - z.2‖ ^ 2 / t) * t ^ (α / 2 - 1) ∂(μ.prod ν)) +
        (∫ z, φ (Real.pi * ‖z.1 - z.2‖ ^ 2 / t) * t ^ (α / 2 - 1) ∂(ν.prod ν))) =
        t ^ ((α + (n : ℝ)) / 2 - 1) * ∫ ξ : EuclideanSpace ℝ (Fin n),
          Real.exp (-(Real.pi * t * ‖ξ‖ ^ 2)) * ‖signedFourierDiff μ ν ξ‖ ^ 2 := by
    have hsplit (μ₁ μ₂ : Measure (EuclideanSpace ℝ (Fin n)))
        (h₁c : IsCentered μ₁) (h₁s : HasCompactSupportMeasure μ₁)
        (h₂c : IsCentered μ₂) (h₂s : HasCompactSupportMeasure μ₂) :
        ∫ z, φ (Real.pi * ‖z.1 - z.2‖ ^ 2 / t) * t ^ (α / 2 - 1) ∂(μ₁.prod μ₂) =
          t ^ (α / 2 - 1) *
            ((∫ z, Real.exp (-(Real.pi * ‖z.1 - z.2‖ ^ 2 / t)) ∂(μ₁.prod μ₂)) - 1 +
              (Real.pi / t) * ((∫ x, ‖x‖ ^ 2 ∂μ₁) + (∫ y, ‖y‖ ^ 2 ∂μ₂))) := by
      have := h₁s.isProbabilityMeasure
      have := h₂s.isProbabilityMeasure
      have hint_e : Integrable (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
          Real.exp (-(Real.pi * ‖z.1 - z.2‖ ^ 2 / t))) (μ₁.prod μ₂) :=
        integrable_continuous_prod h₁s h₂s (by fun_prop)
      have hint_sq : Integrable (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
          Real.pi * ‖z.1 - z.2‖ ^ 2 / t) (μ₁.prod μ₂) :=
        integrable_continuous_prod h₁s h₂s (by fun_prop)
      have hsub := integral_sub hint_e (integrable_const (1 : ℝ))
      have hadd := integral_add (hint_e.sub (integrable_const (1 : ℝ))) hint_sq
      dsimp only [Pi.sub_apply, Pi.add_apply] at hsub hadd
      rw [integral_const, probReal_univ, one_smul] at hsub
      rw [hsub] at hadd
      rw [integral_mul_const]
      dsimp only [φ]
      rw [hadd]
      have hsq_eq : (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
          Real.pi * ‖z.1 - z.2‖ ^ 2 / t) = fun z ↦ (Real.pi / t) * ‖z.1 - z.2‖ ^ 2 := by
        ext z; ring
      rw [hsq_eq, integral_const_mul, integral_norm_sub_sq_prod_centered h₁c h₁s h₂c h₂s, mul_comm]
    rw [hsplit μ μ hμc hμs hμc hμs, hsplit μ ν hμc hμs hνc hνs, hsplit ν ν hνc hνs hνc hνs,
      integral_exp_neg_pi_norm_sq_div_prod ht μ μ,
      integral_exp_neg_pi_norm_sq_div_prod ht μ ν,
      integral_exp_neg_pi_norm_sq_div_prod ht ν ν]
    have hpow : t ^ (α / 2 - 1) * t ^ ((n : ℝ) / 2) = t ^ ((α + (n : ℝ)) / 2 - 1) := by
      rw [← Real.rpow_add ht]; congr 1; ring
    have hfc := fourier_integrand_comb_eq t ht μ ν
    calc t ^ (α / 2 - 1) * (t ^ ((n : ℝ) / 2) * (∫ ξ, Real.exp (-(Real.pi * t * ‖ξ‖ ^ 2)) *
            (measureFourierTransform μ ξ * starRingEnd ℂ (measureFourierTransform μ ξ)).re) - 1 +
            Real.pi / t * ((∫ x, ‖x‖ ^ 2 ∂μ) + (∫ y, ‖y‖ ^ 2 ∂μ))) -
          2 * (t ^ (α / 2 - 1) * (t ^ ((n : ℝ) / 2) * (∫ ξ, Real.exp (-(Real.pi * t * ‖ξ‖ ^ 2)) *
            (measureFourierTransform μ ξ * starRingEnd ℂ (measureFourierTransform ν ξ)).re) - 1 +
            Real.pi / t * ((∫ x, ‖x‖ ^ 2 ∂μ) + (∫ y, ‖y‖ ^ 2 ∂ν)))) +
          t ^ (α / 2 - 1) * (t ^ ((n : ℝ) / 2) * (∫ ξ, Real.exp (-(Real.pi * t * ‖ξ‖ ^ 2)) *
            (measureFourierTransform ν ξ * starRingEnd ℂ (measureFourierTransform ν ξ)).re) - 1 +
            Real.pi / t * ((∫ x, ‖x‖ ^ 2 ∂ν) + (∫ y, ‖y‖ ^ 2 ∂ν)))
        = t ^ (α / 2 - 1) * t ^ ((n : ℝ) / 2) *
            ((∫ ξ, Real.exp (-(Real.pi * t * ‖ξ‖ ^ 2)) *
              (measureFourierTransform μ ξ * starRingEnd ℂ (measureFourierTransform μ ξ)).re) -
            2 * (∫ ξ, Real.exp (-(Real.pi * t * ‖ξ‖ ^ 2)) *
              (measureFourierTransform μ ξ * starRingEnd ℂ (measureFourierTransform ν ξ)).re) +
            (∫ ξ, Real.exp (-(Real.pi * t * ‖ξ‖ ^ 2)) *
              (measureFourierTransform ν ξ * starRingEnd ℂ (measureFourierTransform ν ξ)).re)) := by
          ring
      _ = t ^ ((α + (n : ℝ)) / 2 - 1) *
            ∫ ξ, Real.exp (-(Real.pi * t * ‖ξ‖ ^ 2)) * ‖signedFourierDiff μ ν ξ‖ ^ 2 := by
          rw [hpow, hfc]
  have ht_int' : IntegrableOn (fun t : ℝ ↦
      t ^ ((α + (n : ℝ)) / 2 - 1) * ∫ ξ : EuclideanSpace ℝ (Fin n),
        Real.exp (-(Real.pi * t * ‖ξ‖ ^ 2)) * ‖signedFourierDiff μ ν ξ‖ ^ 2) (Ioi 0) :=
    hcomb_int.congr_fun (fun t ht ↦ heval t ht) measurableSet_Ioi
  have ht_val' : ∫ t in Ioi (0 : ℝ), t ^ ((α + (n : ℝ)) / 2 - 1) *
      ∫ ξ : EuclideanSpace ℝ (Fin n),
        Real.exp (-(Real.pi * t * ‖ξ‖ ^ 2)) * ‖signedFourierDiff μ ν ξ‖ ^ 2 =
      Real.pi ^ (α / 2) * Real.Gamma (-α / 2) *
        ((∫ z, ‖z.1 - z.2‖ ^ α ∂(μ.prod μ)) - 2 * (∫ z, ‖z.1 - z.2‖ ^ α ∂(μ.prod ν)) +
          (∫ z, ‖z.1 - z.2‖ ^ α ∂(ν.prod ν))) := by
    rw [← setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ heval t ht, hcomb_val]
    dsimp only [C]; ring
  exact lopes_time_swap_and_euler (by linarith [hα.1]) hα.2 (by linarith [hα.1]) ht_int' ht_val'

/-- **Lopes Fourier integrand integrability.** For `[NeZero n]`,
`\alpha \in (0, 2) \cup (2, 4)`, and centered compactly supported probability measures `\mu, \nu`,
the Fourier energy integrand `\|\xi\|^{-\alpha - n} \|\hat\mu(\xi) - \hat\nu(\xi)\|^2` is
integrable against Lebesgue measure on `\mathbb{R}^n`. -/
theorem integrable_lopesFourierIntegrand {n : ℕ} [NeZero n] {α : ℝ}
    (hα : α ∈ Ioo 0 2 ∪ Ioo 2 4)
    {μ ν : Measure (EuclideanSpace ℝ (Fin n))}
    (hμc : IsCentered μ) (hμs : HasCompactSupportMeasure μ)
    (hνc : IsCentered ν) (hνs : HasCompactSupportMeasure ν) :
    Integrable (fun ξ ↦ ‖ξ‖ ^ (-α - (n : ℝ)) * ‖signedFourierDiff μ ν ξ‖ ^ 2) volume := by
  rcases hα with h02 | h24
  · exact (lopes_formula_Ioo_zero_two h02 hμs hνs).1
  · exact (lopes_formula_Ioo_two_four h24 hμc hμs hνc hνs).1

/-- **Lopes Fourier energy identity (corrected constant).** For `[NeZero n]`,
`\alpha \in (0, 2) \cup (2, 4)`, and centered compactly supported probability measures `\mu, \nu`,
we have both Lebesgue integrability of `\|\xi\|^{-\alpha - n} \|\hat\mu(\xi) - \hat\nu(\xi)\|^2`
and the exact Lopes Fourier representation with `lopesConstant n α`:
$$\iint \|x - y\|^\alpha\,d(\mu - \nu)(x)\,d(\mu - \nu)(y)
  = \pi^{-\alpha - n/2} \frac{\Gamma((\alpha + n)/2)}{\Gamma(-\alpha/2)}
    \int_{\mathbb{R}^n} \|\xi\|^{-\alpha - n} \|\hat\mu(\xi) - \hat\nu(\xi)\|^2\,d\xi.$$ -/
theorem lopes_formula {n : ℕ} [NeZero n] {α : ℝ}
    (hα : α ∈ Ioo 0 2 ∪ Ioo 2 4)
    {μ ν : Measure (EuclideanSpace ℝ (Fin n))}
    (hμc : IsCentered μ) (hμs : HasCompactSupportMeasure μ)
    (hνc : IsCentered ν) (hνs : HasCompactSupportMeasure ν) :
    Integrable (fun ξ ↦ ‖ξ‖ ^ (-α - (n : ℝ)) * ‖signedFourierDiff μ ν ξ‖ ^ 2) volume ∧
      (∫ z, ‖z.1 - z.2‖ ^ α ∂(μ.prod μ)) - 2 * (∫ z, ‖z.1 - z.2‖ ^ α ∂(μ.prod ν)) +
        (∫ z, ‖z.1 - z.2‖ ^ α ∂(ν.prod ν)) =
        lopesConstant n α *
          ∫ ξ, ‖ξ‖ ^ (-α - (n : ℝ)) * ‖signedFourierDiff μ ν ξ‖ ^ 2 := by
  rcases hα with h02 | h24
  · exact lopes_formula_Ioo_zero_two h02 hμs hνs
  · exact lopes_formula_Ioo_two_four h24 hμc hμs hνc hνs

/-- **Counterexample for the alternative constant `paperLopesConstant`.** For `n = 1`,
`\alpha = 1`, `\mu = \frac{1}{2}(\delta_{-e_0} + \delta_{e_0})`, and `\nu = \delta_0`, both
measures are centered and compactly supported, yet `paperLopesConstant 1 1` fails the
Fourier energy identity. -/
theorem not_lopes_formula_paperConstant :
    let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
    let μ : Measure (EuclideanSpace ℝ (Fin 1)) :=
      ENNReal.ofReal (1 / 2) • Measure.dirac (-e₀) + ENNReal.ofReal (1 / 2) • Measure.dirac e₀
    let ν : Measure (EuclideanSpace ℝ (Fin 1)) := Measure.dirac (0 : EuclideanSpace ℝ (Fin 1))
    IsCentered μ ∧ HasCompactSupportMeasure μ ∧ IsCentered ν ∧ HasCompactSupportMeasure ν ∧
      (∫ z, ‖z.1 - z.2‖ ^ (1 : ℝ) ∂(μ.prod μ)) -
        2 * (∫ z, ‖z.1 - z.2‖ ^ (1 : ℝ) ∂(μ.prod ν)) +
        (∫ z, ‖z.1 - z.2‖ ^ (1 : ℝ) ∂(ν.prod ν)) ≠
      paperLopesConstant 1 1 *
        ∫ ξ, ‖ξ‖ ^ (-(1 : ℝ) - (1 : ℝ)) * ‖signedFourierDiff μ ν ξ‖ ^ 2 := by
  intro e₀ μ ν
  have hprob_μ : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    simp only [μ, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  have hμs : HasCompactSupportMeasure μ := by
    rw [hasCompactSupportMeasure_iff_exists_isCompact]
    refine ⟨hprob_μ, {-e₀, e₀}, ({-e₀, e₀} : Set (EuclideanSpace ℝ (Fin 1))).toFinite.isCompact, ?_⟩
    have hclosed : IsClosed ({-e₀, e₀} : Set (EuclideanSpace ℝ (Fin 1))) :=
      ({-e₀, e₀} : Set (EuclideanSpace ℝ (Fin 1))).toFinite.isClosed
    simp [μ, add_apply, smul_apply, Measure.dirac_apply' _ hclosed.measurableSet.compl]
  have hμc : IsCentered μ := by
    rw [isCentered_iff]; refine ⟨hprob_μ, hμs.integrable_norm, ?_⟩
    have hint1 : Integrable (fun x : EuclideanSpace ℝ (Fin 1) ↦ x)
        (ENNReal.ofReal (1 / 2) • Measure.dirac (-e₀)) :=
      (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_lt_top.ne
    have hint2 : Integrable (fun x : EuclideanSpace ℝ (Fin 1) ↦ x)
        (ENNReal.ofReal (1 / 2) • Measure.dirac e₀) :=
      (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_lt_top.ne
    rw [integral_add_measure hint1 hint2, integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac,
      ENNReal.toReal_ofReal (by norm_num), smul_neg, neg_add_cancel]
  have hνc : IsCentered ν := isCentered_dirac_zero 1
  have hνs : HasCompactSupportMeasure ν := hasCompactSupportMeasure_dirac 0
  refine ⟨hμc, hμs, hνc, hνs, ?_⟩
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  have h2e₀_norm : ‖e₀ - -e₀‖ = 2 := by
    rw [sub_neg_eq_add, ← two_smul ℝ e₀, norm_smul, Real.norm_of_nonneg (by norm_num),
      he₀_norm, mul_one]
  have h2e₀_norm' : ‖-e₀ - e₀‖ = 2 := by
    rw [show -e₀ - e₀ = -(e₀ - -e₀) by abel, norm_neg, h2e₀_norm]
  have h11 : ∫ z, ‖z.1 - z.2‖ ^ (1 : ℝ) ∂(μ.prod μ) = 1 := by
    let c : ℝ≥0∞ := ENNReal.ofReal (1 / 2)
    let c2 : ℝ≥0∞ := ENNReal.ofReal (1 / 4)
    have hmul : c * c = c2 := by
      dsimp only [c, c2]; rw [← ENNReal.ofReal_mul (by norm_num)]; norm_num
    have hprod : μ.prod μ = (c2 • Measure.dirac (-e₀, -e₀) + c2 • Measure.dirac (-e₀, e₀)) +
        (c2 • Measure.dirac (e₀, -e₀) + c2 • Measure.dirac (e₀, e₀)) := by
      simp only [μ, Measure.add_prod, Measure.prod_add, Measure.prod_smul_left,
        Measure.prod_smul_right, Measure.dirac_prod_dirac, smul_add, smul_smul]
      simp_rw [show ENNReal.ofReal (1 / 2) * ENNReal.ofReal (1 / 2) = c2 from hmul, add_assoc]
      rw [add_left_comm (c2 • Measure.dirac (e₀, -e₀))]
    have hint_pt (p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :
        Integrable (fun z ↦ ‖z.1 - z.2‖ ^ (1 : ℝ)) (c2 • Measure.dirac p) :=
      (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_lt_top.ne
    rw [hprod, integral_add_measure ((hint_pt _).add_measure (hint_pt _))
        ((hint_pt _).add_measure (hint_pt _)),
      integral_add_measure (hint_pt _) (hint_pt _),
      integral_add_measure (hint_pt _) (hint_pt _),
      integral_smul_measure, integral_smul_measure, integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac, integral_dirac, integral_dirac]
    simp only [Real.rpow_one, sub_self, norm_zero, h2e₀_norm, h2e₀_norm',
      show c2.toReal = 1 / 4 from ENNReal.toReal_ofReal (by norm_num), smul_eq_mul]
    norm_num
  have h12 : ∫ z, ‖z.1 - z.2‖ ^ (1 : ℝ) ∂(μ.prod ν) = 1 := by
    let c : ℝ≥0∞ := ENNReal.ofReal (1 / 2)
    have hprod : μ.prod ν = c • Measure.dirac (-e₀, 0) + c • Measure.dirac (e₀, 0) := by
      simp only [μ, ν, Measure.add_prod, Measure.prod_smul_left, Measure.dirac_prod_dirac, c]
    have hint_pt (p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :
        Integrable (fun z ↦ ‖z.1 - z.2‖ ^ (1 : ℝ)) (c • Measure.dirac p) :=
      (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_lt_top.ne
    rw [hprod, integral_add_measure (hint_pt _) (hint_pt _), integral_smul_measure,
      integral_smul_measure, integral_dirac, integral_dirac]
    simp only [Real.rpow_one, sub_zero, norm_neg, he₀_norm,
      show c.toReal = 1 / 2 from ENNReal.toReal_ofReal (by norm_num), smul_eq_mul]
    norm_num
  have h22 : ∫ z, ‖z.1 - z.2‖ ^ (1 : ℝ) ∂(ν.prod ν) = 0 := by
    simp [ν, Measure.dirac_prod_dirac]
  have htrue := (lopes_formula (n := 1) (α := 1) (Or.inl ⟨zero_lt_one, by norm_num⟩)
    hμc hμs hνc hνs).2
  simp only [Nat.cast_one] at htrue
  rw [h11, h12, h22] at htrue
  have hlhs : (1 : ℝ) - 2 * 1 + 0 = -1 := by norm_num
  rw [hlhs] at htrue
  intro hbad
  rw [h11, h12, h22, hlhs] at hbad
  set I : ℝ := ∫ ξ, ‖ξ‖ ^ (-(1 : ℝ) - (1 : ℝ)) * ‖signedFourierDiff μ ν ξ‖ ^ 2
  have hI_ne : I ≠ 0 := by
    intro hI0
    rw [hI0, mul_zero] at htrue
    linarith
  have hconst_eq : lopesConstant 1 1 = paperLopesConstant 1 1 :=
    mul_right_cancel₀ hI_ne (htrue.symm.trans hbad)
  rw [lopesConstant_def, paperLopesConstant_def] at hconst_eq
  have hGratio_ne : Real.Gamma (((1 : ℝ) + ((1 : ℕ) : ℝ)) / 2) / Real.Gamma (-(1 : ℝ) / 2) ≠ 0 := by
    refine div_ne_zero (Real.Gamma_pos_of_pos (by norm_num)).ne' ?_
    exact (gamma_neg_half_neg_of_Ioo ⟨zero_lt_one, by norm_num⟩).ne
  have hpow_eq := mul_right_cancel₀ hGratio_ne hconst_eq
  have hlt : Real.pi ^ (-(1 : ℝ) - ((1 : ℕ) : ℝ) / 2) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by linarith [Real.two_le_pi]) (by norm_num)
  have hgt : (1 : ℝ) < (2 : ℝ) ^ ((1 : ℝ) + ((1 : ℕ) : ℝ) / 2) :=
    Real.one_lt_rpow one_lt_two (by norm_num)
  linarith

end Papers.arxiv_2107_11718
