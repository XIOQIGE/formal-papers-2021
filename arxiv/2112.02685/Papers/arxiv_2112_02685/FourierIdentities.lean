module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Bogoya, S. M. Grudsky, M. Mazza, S.
   Serra-Capizzano, "On the extreme eigenvalues and asymptotic conditioning of a class of
   Toeplitz matrix-sequences arising from fractional problems", arXiv:2112.02685,
   https://arxiv.org/abs/2112.02685. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.GeneralizedOneTwo
public import PaperLib.Analysis.Toeplitz.Matrix
public import Papers.arxiv_2112_02685.Defs

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.RingTheory.Polynomial.Pochhammer
import Papers.arxiv_2112_02685.Preliminaries

/-!
# Exact Fourier Coefficient Identities for Fractional Power and Quadratic Symbols

This module formalizes the exact Fourier coefficient formulas from Section 4 (`sec:num`) of
Bogoya, Grudsky, Mazza, and Serra-Capizzano (`arXiv:2112.02685`):
- Finite-sum decomposition of the Fourier coefficients of `\hat{F}_n` in terms of `g_j`.
- Cosine integral representation for real even integrable symbols and for `g_j(θ) = |θ|^{2 - jh}`.
- Generalized hypergeometric `₁F₂` (`₁H₂`) series evaluation of the Fourier coefficients of `g_j`.
- Exact closed-form Fourier coefficients of `η(θ) = θ^2`.

All results are proved under standard Lean axioms.
-/

public section

noncomputable section

open Complex MeasureTheory Set
open scoped BigOperators

namespace Papers.arxiv_2112_02685

/-! ### 1. Fourier Coefficients of `\hat{F}_n` -/

/-- Exact decomposition of the `k`-th Fourier coefficient of `\hat{F}_n` in terms of `g_j`
(Section 4). -/
theorem fourierCoeff1D_hatSymbolFn (n : ℕ) [NeZero n] (k : ℤ) :
    MeasureTheory.fourierCoeff1D (fun θ ↦ (hatSymbolFn n θ : ℂ)) k =
      ∑ j : Fin n, ((stepSize n ^ ((j : ℝ) * stepSize n) : ℝ) : ℂ) *
        MeasureTheory.fourierCoeff1D (fun θ ↦ (gSymbol n j θ : ℂ)) k := by
  have hfun : (fun θ ↦ (hatSymbolFn n θ : ℂ)) =
      fun θ ↦ ∑ j : Fin n, ((stepSize n ^ ((j : ℝ) * stepSize n) : ℝ) : ℂ) *
        (gSymbol n j θ : ℂ) := by
    ext θ
    simp [hatSymbolFn_apply, Complex.ofReal_sum, Complex.ofReal_mul]
  rw [hfun, fourierCoeff1D_sum Finset.univ _ fun j _ ↦
    (integrableOn_ofReal_gSymbol n j).const_mul _]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  exact fourierCoeff1D_smul _ _ k

/-! ### 2. Cosine Integral Representation for Real Even Symbols and `g_j` -/

private lemma re_ofReal_mul_exp_neg_I (r : ℝ) (k : ℤ) (θ : ℝ) :
    ((r : ℂ) * Complex.exp (-Complex.I * (k : ℂ) * θ)).re = r * Real.cos ((k : ℝ) * θ) := by
  have harg : -Complex.I * (k : ℂ) * θ = ((-((k : ℝ) * θ) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, Complex.exp_ofReal_mul_I_re, Real.cos_neg]

/-- Cosine integral representation of the `k`-th Fourier coefficient of a real-valued a.e. even
integrable symbol on `[-π, π]`. -/
theorem fourierCoeff1D_ofReal_eq_cos_integral_of_even {f : ℝ → ℝ}
    (hf : IntegrableOn f (Set.Icc (-Real.pi) Real.pi) volume)
    (heven : ∀ᵐ θ ∂volume.restrict (Set.Icc (-Real.pi) Real.pi), f (-θ) = f θ) (k : ℤ) :
    MeasureTheory.fourierCoeff1D (fun θ ↦ (f θ : ℂ)) k =
      ((Real.pi⁻¹ * ∫ θ in (0 : ℝ)..Real.pi, f θ * Real.cos ((k : ℝ) * θ) : ℝ) : ℂ) := by
  have him : (MeasureTheory.fourierCoeff1D (fun θ ↦ (f θ : ℂ)) k).im = 0 :=
    fourierCoeff1D_ofReal_im_eq_zero_of_even heven k
  apply Complex.ext
  · simp only [Complex.ofReal_re]
    rw [MeasureTheory.fourierCoeff1D_def]
    have h2pi : ((2 * (Real.pi : ℂ))⁻¹) = (((2 * Real.pi)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
    rw [h2pi, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    have hint_c : IntegrableOn (fun θ ↦ (f θ : ℂ) * Complex.exp (-Complex.I * (k : ℂ) * θ))
        (Set.Icc (-Real.pi) Real.pi) volume := by
      have hfc : IntegrableOn (fun θ ↦ (f θ : ℂ)) (Set.Icc (-Real.pi) Real.pi) volume :=
        Complex.ofRealCLM.integrableOn_comp hf
      have hcont : Continuous (fun θ : ℝ ↦ Complex.exp (-Complex.I * (k : ℂ) * θ)) :=
        Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
      refine hfc.norm.mono' (hfc.aestronglyMeasurable.mul hcont.aestronglyMeasurable) ?_
      filter_upwards with θ
      have harg : -Complex.I * (k : ℂ) * θ = ((-((k : ℝ) * θ) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [norm_mul, harg, Complex.norm_exp_ofReal_mul_I, mul_one]
    have hre_int :
        (∫ θ in Set.Icc (-Real.pi) Real.pi,
            (f θ : ℂ) * Complex.exp (-Complex.I * (k : ℂ) * θ)).re =
          ∫ θ in Set.Icc (-Real.pi) Real.pi, f θ * Real.cos ((k : ℝ) * θ) := by
      rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint_c]
      refine integral_congr_ae (Filter.Eventually.of_forall fun θ ↦ ?_)
      simpa only [Complex.reCLM_apply] using re_ofReal_mul_exp_neg_I (f θ) k θ
    rw [hre_int, MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
    have hint_r : IntegrableOn (fun θ ↦ f θ * Real.cos ((k : ℝ) * θ))
        (Set.Icc (-Real.pi) Real.pi) volume := by
      have hcont : Continuous (fun θ : ℝ ↦ Real.cos ((k : ℝ) * θ)) :=
        Real.continuous_cos.comp (continuous_const.mul continuous_id)
      refine hf.norm.mono' (hf.aestronglyMeasurable.mul hcont.aestronglyMeasurable) ?_
      filter_upwards with θ
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
    have hint1 : IntervalIntegrable (fun θ ↦ f θ * Real.cos ((k : ℝ) * θ))
        volume (-Real.pi) 0 :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith [Real.pi_pos])).mpr
        (hint_r.mono_set (Set.Icc_subset_Icc_right Real.pi_pos.le))
    have hint2 : IntervalIntegrable (fun θ ↦ f θ * Real.cos ((k : ℝ) * θ))
        volume 0 Real.pi :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le Real.pi_pos.le).mpr
        (hint_r.mono_set (Set.Icc_subset_Icc_left (by linarith [Real.pi_pos])))
    rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
    have hneg : ∫ θ in (-Real.pi)..(0 : ℝ), f θ * Real.cos ((k : ℝ) * θ) =
        ∫ θ in (0 : ℝ)..Real.pi, f θ * Real.cos ((k : ℝ) * θ) := by
      have hsub := intervalIntegral.integral_comp_neg
        (f := fun θ ↦ f θ * Real.cos ((k : ℝ) * θ)) (a := (0 : ℝ)) (b := Real.pi)
      rw [neg_zero] at hsub
      rw [← hsub]
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp heven] with θ hθ_even hθ
      rw [Set.uIoc_of_le Real.pi_pos.le] at hθ
      have hmem : θ ∈ Set.Icc (-Real.pi) Real.pi := ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
      rw [hθ_even hmem, mul_neg, Real.cos_neg]
    rw [hneg]
    ring
  · simpa only [Complex.ofReal_im] using him

/-- Cosine integral representation of the `k`-th Fourier coefficient of `g_j(θ) = |θ|^{2 - jh}`
(Section 4). -/
theorem fourierCoeff1D_gSymbol_eq_cos_integral (n : ℕ) [NeZero n] (j : Fin n) (k : ℤ) :
    MeasureTheory.fourierCoeff1D (fun θ ↦ (gSymbol n j θ : ℂ)) k =
      (((1 / Real.pi) *
        ∫ θ in (0 : ℝ)..Real.pi,
          θ ^ (2 - (j : ℝ) * stepSize n) * Real.cos ((k : ℝ) * θ) : ℝ) : ℂ) := by
  rw [fourierCoeff1D_ofReal_eq_cos_integral_of_even (integrableOn_gSymbol n j)
    (Filter.Eventually.of_forall fun θ ↦ gSymbol_neg n j θ) k, one_div]
  congr 2
  refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
  rw [Set.uIcc_of_le Real.pi_pos.le] at hθ
  simp [gSymbol_apply, abs_of_nonneg hθ.1]

/-! ### 3. Generalized Hypergeometric `₁F₂` Series Formula for `a_k(g_j)` -/

private lemma ascPochhammer_eval_div_succ {a : ℝ} (ha : 0 < a) (m : ℕ) :
    (ascPochhammer ℝ m).eval a / (ascPochhammer ℝ m).eval (a + 1) = a / (a + m) := by
  induction m with
  | zero =>
    simp [ascPochhammer_zero, ha.ne']
  | succ m ih =>
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval]
    have hpos : 0 < a + (m : ℝ) := by positivity
    have hpos1 : 0 < a + 1 + (m : ℝ) := by positivity
    have hne : (ascPochhammer ℝ m).eval (a + 1) ≠ 0 :=
      (ascPochhammer_pos m (a + 1) (by linarith)).ne'
    calc ((ascPochhammer ℝ m).eval a * (a + (m : ℝ))) /
            ((ascPochhammer ℝ m).eval (a + 1) * (a + 1 + (m : ℝ)))
        = ((ascPochhammer ℝ m).eval a / (ascPochhammer ℝ m).eval (a + 1)) *
            ((a + (m : ℝ)) / (a + 1 + (m : ℝ))) := mul_div_mul_comm _ _ _ _
      _ = (a / (a + (m : ℝ))) * ((a + (m : ℝ)) / (a + 1 + (m : ℝ))) := by rw [ih]
      _ = a / (a + ((m + 1 : ℕ) : ℝ)) := by
          push_cast
          field_simp [hpos.ne', hpos1.ne']
          ring

private lemma ascPochhammer_eval_half_mul_factorial (m : ℕ) :
    (ascPochhammer ℝ m).eval (1 / 2) * (m.factorial : ℝ) * 4 ^ m = ((2 * m).factorial : ℝ) := by
  induction m with
  | zero =>
    simp [ascPochhammer_zero]
  | succ m ih =>
    rw [ascPochhammer_succ_eval, Nat.factorial_succ, pow_succ]
    have h2 : 2 * (m + 1) = 2 * m + 1 + 1 := by omega
    rw [h2, Nat.factorial_succ, Nat.factorial_succ]
    push_cast
    calc (ascPochhammer ℝ m).eval (1 / 2) * (1 / 2 + (m : ℝ)) *
            (((m : ℝ) + 1) * (m.factorial : ℝ)) * (4 ^ m * 4)
        = ((ascPochhammer ℝ m).eval (1 / 2) * (m.factorial : ℝ) * 4 ^ m) *
            ((2 * (m : ℝ) + 1) * (2 * (m : ℝ) + 2)) := by ring
      _ = ((2 * m).factorial : ℝ) * ((2 * (m : ℝ) + 1) * (2 * (m : ℝ) + 2)) := by rw [ih]
      _ = ((2 * (m : ℝ) + 1 + 1) * ((2 * (m : ℝ) + 1) * ((2 * m).factorial : ℝ))) := by ring

private lemma rpow_mul_pow_two_mul {p : ℝ} (hp : 0 < p) {θ : ℝ} (hθ : 0 ≤ θ) (m : ℕ) :
    θ ^ p * θ ^ (2 * m) = θ ^ (p + (2 * m : ℕ)) := by
  by_cases h0 : θ = 0
  · subst h0
    have hpm : p + ((2 * m : ℕ) : ℝ) ≠ 0 := by positivity
    rw [Real.zero_rpow hp.ne', zero_mul, Real.zero_rpow hpm]
  · have hpos : 0 < θ := lt_of_le_of_ne hθ (Ne.symm h0)
    rw [← Real.rpow_natCast θ (2 * m), ← Real.rpow_add hpos]

/-- Exact generalized hypergeometric `₁F₂` (`₁H₂`) formula for the `k`-th Fourier coefficient of
`g_j(θ) = |θ|^{2 - jh}` (Section 4), stated on the canonical `Real.hypergeometric1F2`. -/
theorem fourierCoeff1D_gSymbol_eq_hypergeom1F2 (n : ℕ) [NeZero n] (j : Fin n) (k : ℤ) :
    MeasureTheory.fourierCoeff1D (fun θ ↦ (gSymbol n j θ : ℂ)) k =
      (((Real.pi ^ (2 - (j : ℝ) * stepSize n) / (3 - (j : ℝ) * stepSize n)) *
        Real.hypergeometric1F2 ((3 - (j : ℝ) * stepSize n) / 2) (1 / 2)
          ((5 - (j : ℝ) * stepSize n) / 2)
          (-(k : ℝ) ^ 2 * Real.pi ^ 2 / 4) : ℝ) : ℂ) := by
  rw [fourierCoeff1D_gSymbol_eq_cos_integral n j k]
  congr 1
  set s : ℝ := (j : ℝ) * stepSize n
  have h1lt : 1 < 2 - s := one_lt_two_sub_fin_mul_stepSize n j
  have h2s_pos : 0 < 2 - s := by linarith
  have h3s_pos : 0 < 3 - s := by linarith
  let F : ℕ → ℝ → ℝ := fun m θ ↦
    θ ^ (2 - s) * ((-1 : ℝ) ^ m * ((k : ℝ) * θ) ^ (2 * m) / ((2 * m).factorial : ℝ))
  let μ : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) Real.pi)
  have hF_int : ∀ m : ℕ, Integrable (F m) μ := fun m ↦ by
    have hcont : ContinuousOn (F m) (Set.Icc (0 : ℝ) Real.pi) := by
      refine (continuous_id.rpow_const fun _ ↦ Or.inr h2s_pos.le).continuousOn.mul ?_
      exact (((continuous_const.mul continuous_id).pow (2 * m)).const_mul _ |>.div_const
        _).continuousOn
    exact hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hF_sum : Summable (fun m : ℕ ↦ ∫ θ, ‖F m θ‖ ∂μ) := by
    have hcosh : Summable (fun m : ℕ ↦ (|(k : ℝ)| * Real.pi) ^ (2 * m) / ((2 * m).factorial : ℝ)) :=
      (Real.hasSum_cosh (|(k : ℝ)| * Real.pi)).summable
    have hdom : Summable (fun m : ℕ ↦
        (Real.pi * Real.pi ^ (2 - s)) *
          ((|(k : ℝ)| * Real.pi) ^ (2 * m) / ((2 * m).factorial : ℝ))) :=
      hcosh.mul_left _
    refine Summable.of_nonneg_of_le (fun m ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
      hdom
    have hpt : ∀ θ ∈ Set.Ioc (0 : ℝ) Real.pi,
        ‖F m θ‖ ≤ Real.pi ^ (2 - s) *
          ((|(k : ℝ)| * Real.pi) ^ (2 * m) / ((2 * m).factorial : ℝ)) := fun θ hθ ↦ by
      dsimp only [F]
      rw [Real.norm_eq_abs, abs_mul, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
        one_mul, abs_pow, abs_mul, abs_of_nonneg (Real.rpow_nonneg hθ.1.le _),
        abs_of_nonneg hθ.1.le, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((2 * m).factorial : ℝ))]
      have h1 : θ ^ (2 - s) ≤ Real.pi ^ (2 - s) :=
        Real.rpow_le_rpow hθ.1.le hθ.2 h2s_pos.le
      have h2 : (|(k : ℝ)| * θ) ^ (2 * m) ≤ (|(k : ℝ)| * Real.pi) ^ (2 * m) :=
        pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) hθ.1.le)
          (mul_le_mul_of_nonneg_left hθ.2 (abs_nonneg _)) _
      have h3 : (|(k : ℝ)| * θ) ^ (2 * m) / ((2 * m).factorial : ℝ) ≤
          (|(k : ℝ)| * Real.pi) ^ (2 * m) / ((2 * m).factorial : ℝ) :=
        div_le_div_of_nonneg_right h2 (Nat.cast_nonneg _)
      exact mul_le_mul h1 h3
        (div_nonneg (pow_nonneg (mul_nonneg (abs_nonneg _) hθ.1.le) _) (Nat.cast_nonneg _))
        (Real.rpow_nonneg Real.pi_pos.le _)
    have hle : ∫ θ, ‖F m θ‖ ∂μ ≤
        ∫ _ in Set.Ioc (0 : ℝ) Real.pi,
          Real.pi ^ (2 - s) *
            ((|(k : ℝ)| * Real.pi) ^ (2 * m) / ((2 * m).factorial : ℝ)) := by
      refine setIntegral_mono_on (hF_int m).norm (integrableOn_const (by simp))
        measurableSet_Ioc hpt
    rw [setIntegral_const, Measure.real_def, Real.volume_Ioc, sub_zero,
      ENNReal.toReal_ofReal Real.pi_pos.le, smul_eq_mul] at hle
    linarith [hle]
  have htsum_eq :
      ∫ θ in (0 : ℝ)..Real.pi, θ ^ (2 - s) * Real.cos ((k : ℝ) * θ) =
        ∑' m : ℕ, ∫ θ in (0 : ℝ)..Real.pi, F m θ := by
    rw [intervalIntegral.integral_of_le Real.pi_pos.le]
    have hcongr : ∫ θ in Set.Ioc (0 : ℝ) Real.pi, θ ^ (2 - s) * Real.cos ((k : ℝ) * θ) =
        ∫ θ, ∑' m : ℕ, F m θ ∂μ := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun θ ↦ ?_)
      exact ((Real.hasSum_cos ((k : ℝ) * θ)).mul_left (θ ^ (2 - s))).tsum_eq.symm
    rw [hcongr, ← MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_sum]
    refine tsum_congr fun m ↦ ?_
    exact (intervalIntegral.integral_of_le Real.pi_pos.le).symm
  have h1f2 : Real.hypergeometric1F2 ((3 - s) / 2) (1 / 2) ((5 - s) / 2)
      (-(k : ℝ) ^ 2 * Real.pi ^ 2 / 4) =
      ∑' m : ℕ, (ascPochhammer ℝ m).eval ((3 - s) / 2) /
        ((ascPochhammer ℝ m).eval (1 / 2) * (ascPochhammer ℝ m).eval ((5 - s) / 2) *
          (m.factorial : ℝ)) * (-(k : ℝ) ^ 2 * Real.pi ^ 2 / 4) ^ m :=
    (Real.hasSum_hypergeometric1F2 ((3 - s) / 2)
      (fun m ↦ by positivity) (fun m ↦ by linarith [Nat.cast_nonneg (α := ℝ) m])
      (-(k : ℝ) ^ 2 * Real.pi ^ 2 / 4)).tsum_eq.symm
  rw [htsum_eq, h1f2, ← tsum_mul_left, ← tsum_mul_left]
  refine tsum_congr fun m ↦ ?_
  have hterm_int : ∫ θ in (0 : ℝ)..Real.pi, F m θ =
      ((-1 : ℝ) ^ m * (k : ℝ) ^ (2 * m) / ((2 * m).factorial : ℝ)) *
        (Real.pi ^ (2 - s + ((2 * m : ℕ) : ℝ) + 1) / (2 - s + ((2 * m : ℕ) : ℝ) + 1)) := by
    have hrew : ∫ θ in (0 : ℝ)..Real.pi, F m θ =
        ∫ θ in (0 : ℝ)..Real.pi,
          ((-1 : ℝ) ^ m * (k : ℝ) ^ (2 * m) / ((2 * m).factorial : ℝ)) *
            θ ^ (2 - s + ((2 * m : ℕ) : ℝ)) := by
      refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
      rw [Set.uIcc_of_le Real.pi_pos.le] at hθ
      dsimp only [F]
      rw [mul_pow, ← rpow_mul_pow_two_mul h2s_pos hθ.1 m]
      ring
    rw [hrew, intervalIntegral.integral_const_mul]
    congr 1
    have hgt : -1 < 2 - s + ((2 * m : ℕ) : ℝ) := by
      linarith [Nat.cast_nonneg (α := ℝ) (2 * m)]
    rw [integral_rpow (Or.inl hgt)]
    have hpos_exp : 2 - s + ((2 * m : ℕ) : ℝ) + 1 ≠ 0 := by positivity
    rw [Real.zero_rpow hpos_exp, sub_zero]
  rw [hterm_int]
  have hpi_split : Real.pi ^ (2 - s + ((2 * m : ℕ) : ℝ) + 1) =
      Real.pi ^ (2 - s) * Real.pi ^ (2 * m) * Real.pi := by
    rw [Real.rpow_add Real.pi_pos, Real.rpow_add Real.pi_pos,
      Real.rpow_natCast, Real.rpow_one]
  have ha_pos : 0 < (3 - s) / 2 := by linarith
  have h5s : (5 - s) / 2 = (3 - s) / 2 + 1 := by ring
  rw [h5s]
  have hpoch_ratio :
      (ascPochhammer ℝ m).eval ((3 - s) / 2) / (ascPochhammer ℝ m).eval ((3 - s) / 2 + 1) =
        (3 - s) / (3 - s + 2 * (m : ℝ)) := by
    rw [ascPochhammer_eval_div_succ ha_pos m]
    have hd1 : (3 - s) / 2 + (m : ℝ) ≠ 0 := by positivity
    have hd2 : 3 - s + 2 * (m : ℝ) ≠ 0 := by positivity
    field_simp [hd1, hd2]
  have hpoch_half : (ascPochhammer ℝ m).eval (1 / 2) * (m.factorial : ℝ) * 4 ^ m =
      ((2 * m).factorial : ℝ) := ascPochhammer_eval_half_mul_factorial m
  have hhalf_ne : (ascPochhammer ℝ m).eval (1 / 2) ≠ 0 :=
    (ascPochhammer_pos m (1 / 2 : ℝ) (by norm_num)).ne'
  have hfac_ne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have h2fac_ne : ((2 * m).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hdenom_eq : 2 - s + ((2 * m : ℕ) : ℝ) + 1 = 3 - s + 2 * (m : ℝ) := by push_cast; ring
  have hdenom_ne : 3 - s + 2 * (m : ℝ) ≠ 0 := by positivity
  have hpow_z : (-(k : ℝ) ^ 2 * Real.pi ^ 2 / 4) ^ m =
      (-1 : ℝ) ^ m * (k : ℝ) ^ (2 * m) * Real.pi ^ (2 * m) / 4 ^ m := by
    have hrew : -(k : ℝ) ^ 2 * Real.pi ^ 2 / 4 =
        ((-1 : ℝ) * (k : ℝ) ^ 2 * Real.pi ^ 2) / 4 := by ring
    rw [hrew, div_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul]
  rw [hpow_z]
  have hleft :
      1 / Real.pi * (((-1 : ℝ) ^ m * (k : ℝ) ^ (2 * m) / ((2 * m).factorial : ℝ)) *
        (Real.pi ^ (2 - s + ((2 * m : ℕ) : ℝ) + 1) / (2 - s + ((2 * m : ℕ) : ℝ) + 1))) =
      Real.pi ^ (2 - s) * ((-1 : ℝ) ^ m * (k : ℝ) ^ (2 * m) * Real.pi ^ (2 * m)) /
        ((3 - s + 2 * (m : ℝ)) * ((2 * m).factorial : ℝ)) := by
    rw [hpi_split, hdenom_eq]
    field_simp [Real.pi_ne_zero, h2fac_ne, hdenom_ne]
  rw [hleft]
  have hright :
      Real.pi ^ (2 - s) / (3 - s) *
        ((ascPochhammer ℝ m).eval ((3 - s) / 2) /
          ((ascPochhammer ℝ m).eval (1 / 2) * (ascPochhammer ℝ m).eval ((3 - s) / 2 + 1) *
            (m.factorial : ℝ)) *
          ((-1 : ℝ) ^ m * (k : ℝ) ^ (2 * m) * Real.pi ^ (2 * m) / 4 ^ m)) =
      Real.pi ^ (2 - s) / (3 - s) *
        (((ascPochhammer ℝ m).eval ((3 - s) / 2) /
          (ascPochhammer ℝ m).eval ((3 - s) / 2 + 1)) *
          ((-1 : ℝ) ^ m * (k : ℝ) ^ (2 * m) * Real.pi ^ (2 * m) /
            ((ascPochhammer ℝ m).eval (1 / 2) * (m.factorial : ℝ) * 4 ^ m))) := by
    field_simp [hhalf_ne, hfac_ne]
  rw [hright, hpoch_ratio, hpoch_half]
  field_simp [h3s_pos.ne', hdenom_ne, h2fac_ne]

/-! ### 4. Exact Fourier Coefficients of `η(θ) = θ^2` -/

/-- The `0`-th Fourier coefficient of `η(θ) = θ^2` equals `π^2 / 3` (Section 4). -/
theorem fourierCoeff1D_etaSymbol_zero :
    MeasureTheory.fourierCoeff1D (fun θ ↦ (etaSymbol θ : ℂ)) 0 =
      ((Real.pi ^ 2 / 3 : ℝ) : ℂ) := by
  rw [fourierCoeff1D_ofReal_eq_cos_integral_of_even integrableOn_etaSymbol
    (Filter.Eventually.of_forall fun θ ↦ etaSymbol_neg θ) 0]
  congr 1
  simp only [etaSymbol_apply, Int.cast_zero, zero_mul, Real.cos_zero, mul_one, integral_pow,
    zero_pow (by norm_num : 2 + 1 ≠ 0), sub_zero]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi]
  ring

/-- The `k`-th Fourier coefficient of `η(θ) = θ^2` for `k ≠ 0` in the trigonometric form of
Section 4. -/
theorem fourierCoeff1D_etaSymbol_ne_zero {k : ℤ} (hk : k ≠ 0) :
    MeasureTheory.fourierCoeff1D (fun θ ↦ (etaSymbol θ : ℂ)) k =
      ((2 / (k : ℝ) ^ 2 * Real.cos (Real.pi * (k : ℝ)) +
        ((k : ℝ) ^ 2 * Real.pi ^ 2 - 2) / ((k : ℝ) ^ 3 * Real.pi) *
          Real.sin (Real.pi * (k : ℝ)) : ℝ) : ℂ) := by
  rw [fourierCoeff1D_ofReal_eq_cos_integral_of_even integrableOn_etaSymbol
    (Filter.Eventually.of_forall fun θ ↦ etaSymbol_neg θ) k]
  congr 1
  have hkr : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
  let F : ℝ → ℝ := fun θ ↦
    θ ^ 2 * Real.sin ((k : ℝ) * θ) / (k : ℝ) +
      2 * θ * Real.cos ((k : ℝ) * θ) / (k : ℝ) ^ 2 -
      2 * Real.sin ((k : ℝ) * θ) / (k : ℝ) ^ 3
  have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) Real.pi,
      HasDerivAt F (etaSymbol θ * Real.cos ((k : ℝ) * θ)) θ := fun θ _ ↦ by
    have hlin : HasDerivAt (fun t : ℝ ↦ (k : ℝ) * t) (k : ℝ) θ := by
      simpa using (hasDerivAt_id θ).const_mul (k : ℝ)
    have hsin : HasDerivAt (fun t : ℝ ↦ Real.sin ((k : ℝ) * t))
        (Real.cos ((k : ℝ) * θ) * (k : ℝ)) θ :=
      (Real.hasDerivAt_sin ((k : ℝ) * θ)).comp θ hlin
    have hcos : HasDerivAt (fun t : ℝ ↦ Real.cos ((k : ℝ) * t))
        (-Real.sin ((k : ℝ) * θ) * (k : ℝ)) θ :=
      (Real.hasDerivAt_cos ((k : ℝ) * θ)).comp θ hlin
    have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * θ) θ := by
      simpa using hasDerivAt_pow 2 θ
    have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 2 * Real.sin ((k : ℝ) * t) / (k : ℝ))
        ((2 * θ * Real.sin ((k : ℝ) * θ) + θ ^ 2 * (Real.cos ((k : ℝ) * θ) * (k : ℝ))) /
          (k : ℝ)) θ := (hsq.mul hsin).div_const (k : ℝ)
    have h2 : HasDerivAt (fun t : ℝ ↦ 2 * t * Real.cos ((k : ℝ) * t) / (k : ℝ) ^ 2)
        (((2 * 1) * Real.cos ((k : ℝ) * θ) +
          (2 * θ) * (-Real.sin ((k : ℝ) * θ) * (k : ℝ))) / (k : ℝ) ^ 2) θ :=
      (((hasDerivAt_id θ).const_mul 2).mul hcos).div_const ((k : ℝ) ^ 2)
    have h3 : HasDerivAt (fun t : ℝ ↦ 2 * Real.sin ((k : ℝ) * t) / (k : ℝ) ^ 3)
        ((2 * (Real.cos ((k : ℝ) * θ) * (k : ℝ))) / (k : ℝ) ^ 3) θ :=
      (hsin.const_mul 2).div_const ((k : ℝ) ^ 3)
    have hcomb := (h1.add h2).sub h3
    convert hcomb using 1
    rw [etaSymbol_apply]
    field_simp [hkr]
    ring
  have hint : IntervalIntegrable (fun θ ↦ etaSymbol θ * Real.cos ((k : ℝ) * θ))
      volume 0 Real.pi :=
    (continuous_etaSymbol.mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hF0 : F 0 = 0 := by simp [F]
  rw [hF0, sub_zero]
  dsimp only [F]
  rw [mul_comm (k : ℝ) Real.pi]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hkr, hpi]
  ring

/-- Simplified closed form `2 (-1)^k / k^2` for the `k`-th Fourier coefficient of `η(θ) = θ^2`
when `k ≠ 0`. -/
theorem fourierCoeff1D_etaSymbol_ne_zero_simplified {k : ℤ} (hk : k ≠ 0) :
    MeasureTheory.fourierCoeff1D (fun θ ↦ (etaSymbol θ : ℂ)) k =
      ((2 * (-1 : ℝ) ^ k / (k : ℝ) ^ 2 : ℝ) : ℂ) := by
  rw [fourierCoeff1D_etaSymbol_ne_zero hk]
  congr 1
  rw [mul_comm Real.pi (k : ℝ), Real.sin_int_mul_pi, Real.cos_int_mul_pi]
  ring

/-- Complete piecewise formula for the Fourier coefficients of `η(θ) = θ^2` (Section 4). -/
theorem fourierCoeff1D_etaSymbol (k : ℤ) :
    MeasureTheory.fourierCoeff1D (fun θ ↦ (etaSymbol θ : ℂ)) k =
      if k = 0 then ((Real.pi ^ 2 / 3 : ℝ) : ℂ)
      else ((2 / (k : ℝ) ^ 2 * Real.cos (Real.pi * (k : ℝ)) +
        ((k : ℝ) ^ 2 * Real.pi ^ 2 - 2) / ((k : ℝ) ^ 3 * Real.pi) *
          Real.sin (Real.pi * (k : ℝ)) : ℝ) : ℂ) := by
  split_ifs with hk
  · subst hk; exact fourierCoeff1D_etaSymbol_zero
  · exact fourierCoeff1D_etaSymbol_ne_zero hk

end Papers.arxiv_2112_02685

end
end
