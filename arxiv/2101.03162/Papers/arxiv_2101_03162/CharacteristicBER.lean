module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Imène Trigui, Edouard Komi Agbogla,
   Mustapha Benjillali, Wessam Ajib, Wei-Ping Zhu, "Bit Error Rate Analysis for Reconfigurable
   Intelligent Surfaces with Phase Errors", arXiv:2101.03162 (v1),
   https://arxiv.org/abs/2101.03162. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Kummer
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Papers.arxiv_2101_03162.CharacteristicFunction
public import Papers.arxiv_2101_03162.ElementPDF
public import Papers.arxiv_2101_03162.SystemModel
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Characteristic-Function Integral Formula for Average BPSK BER

This module formalizes the confluent hypergeometric Fourier kernel $\mathcal{G}(t)$ and the exact
characteristic-function (CHF) integral representation of the average BPSK bit error rate (BER) from
Section 3 (Eqs. (5) and (6)) of Trigui, Agbogla, Benjillali, Ajib, and Zhu, *Bit Error Rate
Analysis for Reconfigurable Intelligent Surfaces with Phase Errors* (`arXiv:2101.03162v1`), under
standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2101.03162».chfBERKernel`,
  `Papers.«arxiv-2101.03162».chfBERKernel_of_ne_zero`,
  `Papers.«arxiv-2101.03162».chfBERKernel_eq_integral`,
  `Papers.«arxiv-2101.03162».norm_chfBERKernel_le`,
  `Papers.«arxiv-2101.03162».integrable_chfBERKernel_mul_conj_charFun`,
  `Papers.«arxiv-2101.03162».avgBER_eq_charFun_integral` — exact BPSK BER Fourier kernel (Eq. (6))
  and exact CHF-based average BER representation (Eq. (5)).

## Source correspondence

Formalizes Section 3 (Eqs. (5) and (6)) of `RIS_TWCL.tex`
(`arXiv:2101.03162v1`).

## Formalization notes

None in Eqs. (5) and (6) themselves (for Eqs. (15) and (16), see `CharacteristicFunction` and
`GaussChebyshevCHF`).
-/

public section

noncomputable section

open Complex Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal Interval Topology

namespace Papers.arxiv_2101_03162

/-! ### BER Fourier kernel and exact CHF-based BER (Eqs. (5) and (6)) -/

/-- One-sided Fourier transform kernel of `x ↦ (1 / 2) * erfc x` on `(0, ∞)`. -/
def chfBERKernel (t : ℝ) : ℂ :=
  (1 / (2 * Real.sqrt Real.pi) : ℂ) * Complex.kummerM 1 (3 / 2 : ℂ) (-((t ^ 2 / 4 : ℝ) : ℂ)) +
    if t = 0 then 0 else I * ((1 - Real.exp (-t ^ 2 / 4)) / (2 * t) : ℝ)

/-- Defining equation for `chfBERKernel`. -/
theorem chfBERKernel_def (t : ℝ) :
    chfBERKernel t =
      (1 / (2 * Real.sqrt Real.pi) : ℂ) * Complex.kummerM 1 (3 / 2 : ℂ) (-((t ^ 2 / 4 : ℝ) : ℂ)) +
        if t = 0 then 0 else I * ((1 - Real.exp (-t ^ 2 / 4)) / (2 * t) : ℝ) :=
  (rfl)

/-- For `t ≠ 0`, `chfBERKernel t` factors with prefactor `(2 * t)⁻¹`. -/
theorem chfBERKernel_of_ne_zero {t : ℝ} (ht : t ≠ 0) :
    chfBERKernel t =
      (2 * t : ℂ)⁻¹ *
        ((t / Real.sqrt Real.pi : ℂ) * Complex.kummerM 1 (3 / 2 : ℂ) (-((t ^ 2 / 4 : ℝ) : ℂ)) +
          I - I * Complex.exp (-((t ^ 2 / 4 : ℝ) : ℂ))) := by
  have htC : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht
  have hpiC : (Real.sqrt Real.pi : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr Real.pi_pos)
  rw [chfBERKernel_def, ite_eq_right ht]
  push_cast
  field_simp [htC, hpiC]
  ring

private lemma erfc_eq_integral_Ioi (x : ℝ) :
    TauCeti.Real.erfc x = (2 / Real.sqrt Real.pi) * ∫ u in Set.Ioi x, Real.exp (-u ^ 2) := by
  have h1 : Integrable (fun u : ℝ ↦ Real.exp (-u ^ 2)) := by
    simpa using integrable_exp_neg_mul_sq one_pos
  have h0 : ∫ u in Set.Ioi (0 : ℝ), Real.exp (-u ^ 2) = Real.sqrt Real.pi / 2 := by
    simpa using integral_gaussian_Ioi 1
  have hsub :
      (∫ u in Set.Ioi (0 : ℝ), Real.exp (-u ^ 2)) - ∫ u in Set.Ioi x, Real.exp (-u ^ 2) =
        ∫ u in (0 : ℝ)..x, Real.exp (-u ^ 2) :=
    intervalIntegral.integral_Ioi_sub_Ioi' (a := 0) (b := x) h1.integrableOn h1.integrableOn
  have hx : ∫ u in Set.Ioi x, Real.exp (-u ^ 2) =
      Real.sqrt Real.pi / 2 - ∫ u in (0 : ℝ)..x, Real.exp (-u ^ 2) := by linarith
  have hsqrt : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
  rw [TauCeti.Real.erfc_def, TauCeti.Real.erf_def, hx]
  field_simp [hsqrt]

private lemma erfc_le_exp_neg_sq {x : ℝ} (hx : 0 ≤ x) :
    TauCeti.Real.erfc x ≤ Real.exp (-x ^ 2) := by
  rw [craig_integral_erfc hx]
  have hint : IntervalIntegrable (fun ψ : ℝ ↦ Real.exp (-x ^ 2 / (Real.sin ψ) ^ 2))
      volume 0 (Real.pi / 2) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le Real.pi_div_two_pos.le]
    refine IntegrableOn.of_bound measure_Ioc_lt_top
      (by fun_prop : Measurable _).aestronglyMeasurable 1 ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with ψ _
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg x)) (sq_nonneg _)
  have hle : ∫ ψ in (0 : ℝ)..(Real.pi / 2), Real.exp (-x ^ 2 / (Real.sin ψ) ^ 2) ≤
      ∫ _ in (0 : ℝ)..(Real.pi / 2), Real.exp (-x ^ 2) := by
    refine intervalIntegral.integral_mono_on_of_le_Ioo Real.pi_div_two_pos.le hint
      intervalIntegrable_const fun ψ hψ ↦ Real.exp_le_exp.mpr ?_
    have hsin_pos : 0 < Real.sin ψ :=
      Real.sin_pos_of_pos_of_lt_pi hψ.1 (by linarith [hψ.2, Real.pi_pos])
    have hdiv : x ^ 2 ≤ x ^ 2 / (Real.sin ψ) ^ 2 :=
      (le_div_iff₀ (sq_pos_of_pos hsin_pos)).mpr
        (mul_le_of_le_one_right (sq_nonneg x) (Real.sin_sq_le_one ψ))
    rw [neg_div]
    exact neg_le_neg hdiv
  calc (2 / Real.pi) * ∫ ψ in (0 : ℝ)..(Real.pi / 2), Real.exp (-x ^ 2 / (Real.sin ψ) ^ 2)
      ≤ (2 / Real.pi) * ∫ _ in (0 : ℝ)..(Real.pi / 2), Real.exp (-x ^ 2) :=
        mul_le_mul_of_nonneg_left hle (by positivity)
    _ = Real.exp (-x ^ 2) := by
        simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
        field_simp [Real.pi_ne_zero]

private lemma three_halves_add_nat_ne_zero (n : ℕ) : (3 / 2 : ℂ) + n ≠ 0 := fun h ↦ by
  have hre := congrArg Complex.re h
  norm_num [Complex.add_re] at hre
  linarith [Nat.cast_nonneg (α := ℝ) n]

private lemma kummerM_one_three_halves_eq (y : ℝ) :
    Complex.kummerM 1 (3 / 2 : ℂ) (-((y : ℝ) : ℂ)) =
      ((∫ v in (0 : ℝ)..1, Real.exp (-y * (1 - v ^ 2)) : ℝ) : ℂ) := by
  have hb : ∀ n : ℕ, (3 / 2 : ℂ) + n ≠ 0 := three_halves_add_nat_ne_zero
  have h12 : (3 / 2 : ℂ) - 1 = ((1 / 2 : ℝ) : ℂ) := by push_cast; norm_num
  have h32 : (3 / 2 : ℂ) = ((3 / 2 : ℝ) : ℂ) := by push_cast; rfl
  rw [Complex.kummerM_kummer_transform 1 hb, neg_neg, h12, h32,
    Complex.kummerM_eq_euler_integral (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 3 / 2) (y : ℂ)]
  have hgam : Real.Gamma (3 / 2) / (Real.Gamma (1 / 2) * Real.Gamma (3 / 2 - 1 / 2)) = 1 / 2 := by
    have hg32 : Real.Gamma (3 / 2) = (1 / 2) * Real.Gamma (1 / 2) := by
      rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num)]
    have hgh : Real.Gamma (1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
    rw [show (3 / 2 : ℝ) - 1 / 2 = 1 by norm_num, Real.Gamma_one, mul_one, hg32]
    field_simp [hgh]
  rw [← Complex.ofReal_mul, ← Complex.ofReal_div, hgam]
  have hsub : ∫ v in Set.Ioo (0 : ℝ) 1, Real.exp (y * v ^ 2) =
      (1 / 2) * ∫ s in Set.Ioo (0 : ℝ) 1, Real.exp (y * s) * s ^ (-(1 / 2 : ℝ)) := by
    let φ : ℝ → ℝ := fun v ↦ v ^ 2
    have himg : φ '' Set.Ioo (0 : ℝ) 1 = Set.Ioo (0 : ℝ) 1 := by
      ext s
      simp only [Set.mem_image, Set.mem_Ioo, φ]
      refine ⟨fun ⟨v, ⟨hv0, hv1⟩, hv⟩ ↦ by subst hv; exact ⟨sq_pos_of_pos hv0, by nlinarith⟩,
        fun ⟨hs0, hs1⟩ ↦ ⟨Real.sqrt s, ⟨Real.sqrt_pos.mpr hs0,
          by nlinarith [Real.sq_sqrt hs0.le, Real.sqrt_nonneg s]⟩, Real.sq_sqrt hs0.le⟩⟩
    have hinj : Set.InjOn φ (Set.Ioo (0 : ℝ) 1) := fun u hu v hv huv ↦ by
      nlinarith [hu.1, hv.1, show u ^ 2 = v ^ 2 from huv]
    have hderiv : ∀ v ∈ Set.Ioo (0 : ℝ) 1, HasDerivWithinAt φ (2 * v) (Set.Ioo 0 1) v :=
      fun v _ ↦ ((hasDerivAt_pow 2 v).congr_deriv (by ring)).hasDerivWithinAt
    have hjac := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hinj
      (fun s : ℝ ↦ Real.exp (y * s) * s ^ (-(1 / 2 : ℝ)))
    rw [himg] at hjac
    have hcongr : ∫ v in Set.Ioo (0 : ℝ) 1,
        |2 * v| • (Real.exp (y * φ v) * (φ v) ^ (-(1 / 2 : ℝ))) =
        2 * ∫ v in Set.Ioo (0 : ℝ) 1, Real.exp (y * v ^ 2) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun v hv ↦ ?_
      have hv0 : 0 < v := hv.1
      have hpow : (v ^ 2) ^ (-(1 / 2 : ℝ)) = v⁻¹ := by
        rw [← Real.rpow_natCast v 2, ← Real.rpow_mul hv0.le]
        norm_num
        exact Real.rpow_neg_one v
      rw [smul_eq_mul, abs_of_pos (by positivity), hpow]
      dsimp only [φ]
      field_simp [hv0.ne']
    linarith
  have heul_eq : (∫ s in (0 : ℝ)..1,
      Complex.exp ((y : ℂ) * s) * (s : ℂ) ^ (((1 / 2 : ℝ) : ℂ) - 1) *
        (1 - (s : ℂ)) ^ ((3 / 2 - 1 / 2 : ℝ) - 1 : ℂ)) =
      ((∫ s in Set.Ioo (0 : ℝ) 1, Real.exp (y * s) * s ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := by
    rw [intervalIntegral.integral_of_le zero_le_one,
      ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    have hofR : ((∫ s in Set.Ioo (0 : ℝ) 1,
        Real.exp (y * s) * s ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) =
        ∫ s in Set.Ioo (0 : ℝ) 1,
          ((Real.exp (y * s) * s ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) :=
      integral_ofReal.symm
    rw [hofR]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    have hs0 : 0 < s := hs.1
    have hcpow1 : (s : ℂ) ^ (((1 / 2 : ℝ) : ℂ) - 1) = ((s ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := by
      rw [show ((1 / 2 : ℝ) : ℂ) - 1 = ((-(1 / 2 : ℝ) : ℝ) : ℂ) by push_cast; norm_num,
        Complex.ofReal_cpow hs0.le]
    have hcpow2 : (1 - (s : ℂ)) ^ ((3 / 2 - 1 / 2 : ℝ) - 1 : ℂ) = 1 := by
      rw [show ((3 / 2 - 1 / 2 : ℝ) - 1 : ℂ) = 0 by norm_num, Complex.cpow_zero]
    rw [hcpow1, hcpow2, mul_one, ← Complex.ofReal_mul, ← Complex.ofReal_exp, ← Complex.ofReal_mul]
  rw [heul_eq]
  have hexp_y : Complex.exp (-(y : ℂ)) = ((Real.exp (-y) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp, Complex.ofReal_neg]
  rw [hexp_y]
  have hlhs : Real.exp (-y) * ((1 / 2 : ℝ) *
      ∫ s in Set.Ioo (0 : ℝ) 1, Real.exp (y * s) * s ^ (-(1 / 2 : ℝ))) =
      ∫ v in (0 : ℝ)..1, Real.exp (-y * (1 - v ^ 2)) := by
    rw [← hsub, ← integral_const_mul, intervalIntegral.integral_of_le zero_le_one,
      ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    refine setIntegral_congr_fun measurableSet_Ioo fun v _ ↦ ?_
    rw [← Real.exp_add]
    congr 1
    ring
  push_cast [← hlhs]
  ring

private lemma integral_Ioi_cos_mul_exp_neg_sq (t : ℝ) :
    ∫ u in Set.Ioi (0 : ℝ), Real.cos (t * u) * Real.exp (-u ^ 2) =
      (Real.sqrt Real.pi / 2) * Real.exp (-t ^ 2 / 4) := by
  have hfour := _root_.fourierIntegral_gaussian (b := 1) (by simp) (t : ℂ)
  have h1 : (∫ u : ℝ, Complex.exp (I * (t : ℂ) * u) * Complex.exp (-(1 : ℂ) * (u : ℂ) ^ 2)) =
      ((∫ u : ℝ, Real.cos (t * u) * Real.exp (-u ^ 2) : ℝ) : ℂ) := by
    have hint_c := integrable_cexp_quadratic (b := 1) (by simp) (I * t) 0
    have hint : Integrable (fun u : ℝ ↦
        Complex.exp (I * (t : ℂ) * u) * Complex.exp (-(1 : ℂ) * (u : ℂ) ^ 2)) := by
      refine hint_c.congr (Eventually.of_forall fun u ↦ ?_)
      dsimp only
      rw [← Complex.exp_add]
      congr 1
      ring
    apply Complex.ext
    · have hre := Complex.reCLM.integral_comp_comm hint
      simp only [Complex.reCLM_apply] at hre
      rw [← hre, ofReal_re]
      refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
      dsimp only
      have hexp : Complex.exp (I * (t : ℂ) * u) * Complex.exp (-(1 : ℂ) * (u : ℂ) ^ 2) =
          (Real.exp (-u ^ 2) : ℂ) * Complex.exp (((t * u : ℝ) : ℂ) * I) := by
        rw [Complex.ofReal_exp]
        push_cast
        ring_nf
      rw [hexp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      simp only [mul_add, add_re, mul_re, ofReal_re, ofReal_im, I_re, I_im]
      ring
    · have him := Complex.imCLM.integral_comp_comm hint
      simp only [Complex.imCLM_apply] at him
      rw [← him, ofReal_im]
      have hodd : (∫ u : ℝ,
          (Complex.exp (I * (t : ℂ) * u) * Complex.exp (-(1 : ℂ) * (u : ℂ) ^ 2)).im) =
          ∫ u : ℝ, Real.sin (t * u) * Real.exp (-u ^ 2) := by
        refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
        dsimp only
        have hexp : Complex.exp (I * (t : ℂ) * u) * Complex.exp (-(1 : ℂ) * (u : ℂ) ^ 2) =
            (Real.exp (-u ^ 2) : ℂ) * Complex.exp (((t * u : ℝ) : ℂ) * I) := by
          rw [Complex.ofReal_exp]
          push_cast
          ring_nf
        rw [hexp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
        simp only [mul_add, add_im, mul_im, ofReal_re, ofReal_im, I_re, I_im]
        ring
      rw [hodd]
      have hneg := integral_neg_eq_self (fun u : ℝ ↦ Real.sin (t * u) * Real.exp (-u ^ 2)) volume
      have hneg2 : (∫ u : ℝ, Real.sin (t * (-u)) * Real.exp (-(-u) ^ 2)) =
          -(∫ u : ℝ, Real.sin (t * u) * Real.exp (-u ^ 2)) := by
        rw [← integral_neg]
        refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
        simp [mul_neg, Real.sin_neg]
      linarith
  have hrhs : ((Real.pi : ℂ) / 1) ^ (1 / 2 : ℂ) * Complex.exp (-(t : ℂ) ^ 2 / (4 * 1)) =
      ((Real.sqrt Real.pi * Real.exp (-t ^ 2 / 4) : ℝ) : ℂ) := by
    rw [div_one, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cpow Real.pi_pos.le, ← Real.sqrt_eq_rpow, mul_one,
      show -(t : ℂ) ^ 2 / 4 = ((-t ^ 2 / 4 : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_exp, ← Complex.ofReal_mul]
  rw [h1, hrhs] at hfour
  have hfull : ∫ u : ℝ, Real.cos (t * u) * Real.exp (-u ^ 2) =
      Real.sqrt Real.pi * Real.exp (-t ^ 2 / 4) := Complex.ofReal_injective hfour
  have heven : ∫ u : ℝ, Real.cos (t * u) * Real.exp (-u ^ 2) =
      2 * ∫ u in Set.Ioi (0 : ℝ), Real.cos (t * u) * Real.exp (-u ^ 2) := by
    have h := integral_comp_abs (f := fun u : ℝ ↦ Real.cos (t * u) * Real.exp (-u ^ 2))
    have hcongr : (fun u : ℝ ↦ Real.cos (t * |u|) * Real.exp (-|u| ^ 2)) =
        fun u : ℝ ↦ Real.cos (t * u) * Real.exp (-u ^ 2) := by
      ext u
      rw [sq_abs]
      rcases le_total 0 u with hu | hu
      · rw [abs_of_nonneg hu]
      · rw [abs_of_nonpos hu, mul_neg, Real.cos_neg]
    rwa [hcongr] at h
  linarith

private lemma integral_Ioi_sin_mul_exp_neg_sq (t : ℝ) :
    ∫ u in Set.Ioi (0 : ℝ), Real.sin (t * u) * Real.exp (-u ^ 2) =
      (t / 2) * ∫ v in (0 : ℝ)..1, Real.exp (-(t ^ 2 / 4) * (1 - v ^ 2)) := by
  let S : ℝ → ℝ := fun s ↦ ∫ u in Set.Ioi (0 : ℝ), Real.sin (s * u) * Real.exp (-u ^ 2)
  have hgauss0 : IntegrableOn (fun u : ℝ ↦ Real.exp (-u ^ 2)) (Set.Ioi 0) := by
    simpa using (integrable_exp_neg_mul_sq one_pos).integrableOn
  have hgauss1 : IntegrableOn (fun u : ℝ ↦ u * Real.exp (-u ^ 2)) (Set.Ioi 0) := by
    simpa using (integrable_mul_exp_neg_mul_sq one_pos).integrableOn
  have hS_deriv : ∀ s : ℝ,
      HasDerivAt S (∫ u in Set.Ioi (0 : ℝ), u * Real.cos (s * u) * Real.exp (-u ^ 2)) s := by
    intro s
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℝ) (E := ℝ)
      (F := fun r u ↦ Real.sin (r * u) * Real.exp (-u ^ 2))
      (F' := fun r u ↦ u * Real.cos (r * u) * Real.exp (-u ^ 2))
      (x₀ := s) (s := Set.univ) Filter.univ_mem ?_ ?_ ?_ ?_ hgauss1 ?_).2
    · exact Eventually.of_forall fun r ↦
        (by fun_prop : Measurable fun u : ℝ ↦
          Real.sin (r * u) * Real.exp (-u ^ 2)).aestronglyMeasurable
    · refine hgauss0.mono' (by fun_prop : Measurable _).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_of_le_one_left (Real.exp_pos _).le (Real.abs_sin_le_one _)
    · exact (by fun_prop : Measurable fun u : ℝ ↦
        u * Real.cos (s * u) * Real.exp (-u ^ 2)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu r _
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hu, abs_of_pos (Real.exp_pos _)]
      calc u * |Real.cos (r * u)| * Real.exp (-u ^ 2)
          ≤ u * 1 * Real.exp (-u ^ 2) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) hu.le) (Real.exp_pos _).le
        _ = u * Real.exp (-u ^ 2) := by ring
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _ r _
      exact (((hasDerivAt_id r).mul_const u).sin.mul_const (Real.exp (-u ^ 2))).congr_deriv
        (by simp; ring)
  have hS_ode : ∀ s : ℝ,
      ∫ u in Set.Ioi (0 : ℝ), u * Real.cos (s * u) * Real.exp (-u ^ 2) =
        1 / 2 - (s / 2) * S s := by
    intro s
    let G : ℝ → ℝ := fun u ↦ -(1 / 2) * Real.cos (s * u) * Real.exp (-u ^ 2)
    have hcont : ContinuousWithinAt G (Set.Ici 0) 0 :=
      (by fun_prop : Continuous G).continuousWithinAt
    have hder : ∀ u ∈ Set.Ioi (0 : ℝ),
        HasDerivAt G (u * Real.cos (s * u) * Real.exp (-u ^ 2) +
          (s / 2) * (Real.sin (s * u) * Real.exp (-u ^ 2))) u := fun u _ ↦ by
      have h1 := ((hasDerivAt_id u).const_mul s).cos.const_mul (-(1 / 2 : ℝ))
      have h2 := ((hasDerivAt_pow 2 u).neg).exp
      refine (h1.mul h2).congr_deriv ?_
      simp only [id_eq, Pi.neg_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
      ring
    have hint1 : IntegrableOn (fun u : ℝ ↦ u * Real.cos (s * u) * Real.exp (-u ^ 2))
        (Set.Ioi 0) := by
      refine hgauss1.mono' (by fun_prop : Measurable _).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hu, abs_of_pos (Real.exp_pos _)]
      calc u * |Real.cos (s * u)| * Real.exp (-u ^ 2)
          ≤ u * 1 * Real.exp (-u ^ 2) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) hu.le) (Real.exp_pos _).le
        _ = u * Real.exp (-u ^ 2) := by ring
    have hint2 : IntegrableOn (fun u : ℝ ↦ Real.sin (s * u) * Real.exp (-u ^ 2))
        (Set.Ioi 0) := by
      refine hgauss0.mono' (by fun_prop : Measurable _).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_of_le_one_left (Real.exp_pos _).le (Real.abs_sin_le_one _)
    have hlim : Tendsto G atTop (𝓝 0) := by
      have hexp0 : Tendsto (fun u : ℝ ↦ Real.exp (-u ^ 2)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (Filter.tendsto_neg_atTop_atBot.comp
          (tendsto_pow_atTop two_ne_zero))
      refine squeeze_zero_norm (fun u ↦ ?_) hexp0
      dsimp only [G]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
      calc |-(1 / 2 : ℝ)| * |Real.cos (s * u)| * Real.exp (-u ^ 2)
          ≤ 1 * 1 * Real.exp (-u ^ 2) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul (by norm_num) (Real.abs_cos_le_one _) (abs_nonneg _) zero_le_one)
              (Real.exp_pos _).le
        _ = Real.exp (-u ^ 2) := by ring
    have hftc :=
      integral_Ioi_of_hasDerivAt_of_tendsto hcont hder (hint1.add (hint2.const_mul _)) hlim
    have hG0 : G 0 = -(1 / 2) := by simp [G]
    rw [integral_add hint1 (hint2.const_mul _), integral_const_mul, hG0] at hftc
    dsimp only [S]
    linarith
  let H : ℝ → ℝ :=
    fun s ↦ Real.exp (s ^ 2 / 4) * S s - (1 / 2) * ∫ r in (0 : ℝ)..s, Real.exp (r ^ 2 / 4)
  have hH_deriv : ∀ s : ℝ, HasDerivAt H 0 s := fun s ↦ by
    have hd1 := (((hasDerivAt_pow 2 s).div_const 4).exp).mul
      ((hS_deriv s).congr_deriv (hS_ode s))
    have hd2 :=
      ((by fun_prop : Continuous fun r : ℝ ↦ Real.exp (r ^ 2 / 4)).integral_hasStrictDerivAt
        0 s).hasDerivAt.const_mul (1 / 2)
    refine (hd1.sub hd2).congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
    ring
  have hH0 : H 0 = 0 := by simp [H, S]
  have hHs : H t = 0 := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t)
      (fun s _ ↦ hH_deriv s) intervalIntegrable_const
    simp only [intervalIntegral.integral_zero, hH0, sub_zero] at h
    exact h.symm
  have hSt : S t = (1 / 2) * Real.exp (-t ^ 2 / 4) * ∫ r in (0 : ℝ)..t, Real.exp (r ^ 2 / 4) := by
    have h1 : Real.exp (t ^ 2 / 4) * S t = (1 / 2) * ∫ r in (0 : ℝ)..t, Real.exp (r ^ 2 / 4) := by
      dsimp only [H] at hHs
      linarith
    calc S t = Real.exp (-t ^ 2 / 4) * (Real.exp (t ^ 2 / 4) * S t) := by
          rw [← mul_assoc, ← Real.exp_add]
          ring_nf
          simp
      _ = (1 / 2) * Real.exp (-t ^ 2 / 4) * ∫ r in (0 : ℝ)..t, Real.exp (r ^ 2 / 4) := by
          rw [h1]
          ring
  change S t = _
  rcases eq_or_ne t 0 with rfl | ht
  · simp [S]
  · rw [hSt]
    have h1 : ∫ r in (0 : ℝ)..t, Real.exp (r ^ 2 / 4) =
        t * ∫ v in (0 : ℝ)..1, Real.exp ((v * t) ^ 2 / 4) := by
      have hcomp := intervalIntegral.mul_integral_comp_mul_right (a := 0) (b := 1)
        (f := fun r : ℝ ↦ Real.exp (r ^ 2 / 4)) t
      simpa only [zero_mul, one_mul] using hcomp.symm
    rw [h1]
    have h2 : Real.exp (-t ^ 2 / 4) * ∫ v in (0 : ℝ)..1, Real.exp ((v * t) ^ 2 / 4) =
        ∫ v in (0 : ℝ)..1, Real.exp (-(t ^ 2 / 4) * (1 - v ^ 2)) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun v _ ↦ ?_
      rw [← Real.exp_add]
      congr 1
      ring
    calc (1 / 2) * Real.exp (-t ^ 2 / 4) * (t * ∫ v in (0 : ℝ)..1, Real.exp ((v * t) ^ 2 / 4))
        = (t / 2) * (Real.exp (-t ^ 2 / 4) * ∫ v in (0 : ℝ)..1, Real.exp ((v * t) ^ 2 / 4)) := by
          ring
      _ = (t / 2) * ∫ v in (0 : ℝ)..1, Real.exp (-(t ^ 2 / 4) * (1 - v ^ 2)) := by rw [h2]

/-- Integral representation of `chfBERKernel t` as the one-sided Fourier transform of
`x ↦ (1 / 2) * erfc x` on `(0, ∞)`. -/
theorem chfBERKernel_eq_integral (t : ℝ) :
    chfBERKernel t =
      ∫ x in Set.Ioi (0 : ℝ),
        ((1 / 2 * TauCeti.Real.erfc x : ℝ) : ℂ) * Complex.exp (I * t * x) := by
  let F : ℝ → ℝ → ℂ := fun x u ↦
    if x < u then ((1 / Real.sqrt Real.pi : ℝ) : ℂ) *
      Complex.exp (-((u ^ 2 : ℝ) : ℂ)) * Complex.exp (I * t * x) else 0
  have hgauss_half : IntegrableOn (fun x : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * x ^ 2)) (Set.Ioi 0) :=
    (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).integrableOn
  have hF_meas : Measurable (Function.uncurry F) := by
    refine Measurable.ite (measurableSet_lt measurable_fst measurable_snd) ?_ measurable_const
    fun_prop
  have hF_int : Integrable (Function.uncurry F)
      ((volume.restrict (Set.Ioi (0 : ℝ))).prod (volume.restrict (Set.Ioi (0 : ℝ)))) := by
    have hprod := (hgauss_half.const_mul (1 / Real.sqrt Real.pi)).mul_prod hgauss_half
    have hae_fst : ∀ᵐ p : ℝ × ℝ
        ∂((volume.restrict (Set.Ioi (0 : ℝ))).prod (volume.restrict (Set.Ioi (0 : ℝ)))),
        p.1 ∈ Set.Ioi (0 : ℝ) :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)
    refine hprod.mono' hF_meas.aestronglyMeasurable ?_
    filter_upwards [hae_fst] with p hp1
    dsimp only [Function.uncurry, F]
    split_ifs with hlt
    · have hexp_im : ‖Complex.exp (I * t * p.1)‖ = 1 := by
        rw [show I * (t : ℂ) * (p.1 : ℂ) = ((t * p.1 : ℝ) : ℂ) * I by push_cast; ring]
        exact Complex.norm_exp_ofReal_mul_I _
      have hexp_u : ‖Complex.exp (-((p.2 ^ 2 : ℝ) : ℂ))‖ = Real.exp (-p.2 ^ 2) := by
        rw [← Complex.ofReal_neg, ← Complex.ofReal_exp, Complex.norm_real,
          Real.norm_of_nonneg (Real.exp_pos _).le]
      rw [norm_mul, norm_mul, hexp_im, mul_one, hexp_u, Complex.norm_real,
        Real.norm_of_nonneg (by positivity), mul_assoc, ← Real.exp_add]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
      nlinarith [hlt, Set.mem_Ioi.mp hp1]
    · rw [norm_zero]
      positivity
  have hlhs_eq : ∫ x in Set.Ioi (0 : ℝ),
      ((1 / 2 * TauCeti.Real.erfc x : ℝ) : ℂ) * Complex.exp (I * t * x) =
      ∫ x in Set.Ioi (0 : ℝ), ∫ u in Set.Ioi (0 : ℝ), F x u := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    have h0 : 0 < x := hx
    have hind : Set.EqOn (F x)
        (Set.indicator (Set.Ioi x) (fun u : ℝ ↦
          ((1 / Real.sqrt Real.pi : ℝ) : ℂ) *
            Complex.exp (-((u ^ 2 : ℝ) : ℂ)) * Complex.exp (I * t * x))) (Set.Ioi 0) := by
      intro u _
      simp only [F, Set.indicator_apply, Set.mem_Ioi]
    rw [setIntegral_congr_fun measurableSet_Ioi hind,
      setIntegral_indicator measurableSet_Ioi, Set.Ioi_inter_Ioi, max_eq_right h0.le]
    simp_rw [mul_assoc]
    rw [integral_const_mul, integral_mul_const]
    have hreal : ∫ u in Set.Ioi x, Complex.exp (-((u ^ 2 : ℝ) : ℂ)) =
        ((∫ u in Set.Ioi x, Real.exp (-u ^ 2) : ℝ) : ℂ) := by
      have hofR : ((∫ u in Set.Ioi x, Real.exp (-u ^ 2) : ℝ) : ℂ) =
          ∫ u in Set.Ioi x, (Real.exp (-u ^ 2) : ℂ) := integral_ofReal.symm
      rw [hofR]
      refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
      rw [Complex.ofReal_exp, Complex.ofReal_neg]
    rw [hreal, erfc_eq_integral_Ioi x]
    push_cast
    ring
  rw [hlhs_eq, integral_integral_swap hF_int]
  have hinner : ∀ u ∈ Set.Ioi (0 : ℝ),
      ∫ x in Set.Ioi (0 : ℝ), F x u =
        ((1 / Real.sqrt Real.pi : ℝ) : ℂ) * Complex.exp (-((u ^ 2 : ℝ) : ℂ)) *
          ∫ x in (0 : ℝ)..u, Complex.exp (I * t * x) := by
    intro u hu
    have hu0 : 0 < u := hu
    have hcongr : Set.EqOn (fun x : ℝ ↦ F x u)
        (Set.indicator (Set.Ioo 0 u) (fun x : ℝ ↦
          ((1 / Real.sqrt Real.pi : ℝ) : ℂ) *
            Complex.exp (-((u ^ 2 : ℝ) : ℂ)) * Complex.exp (I * t * x))) (Set.Ioi 0) := by
      intro x hx
      simp only [F, Set.indicator_apply, Set.mem_Ioo, Set.mem_Ioi.mp hx, true_and]
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
      setIntegral_indicator measurableSet_Ioo,
      Set.inter_eq_self_of_subset_right Set.Ioo_subset_Ioi_self,
      Measure.restrict_congr_set Ioo_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le hu0.le]
    simp_rw [← intervalIntegral.integral_const_mul]
  rw [setIntegral_congr_fun measurableSet_Ioi hinner]
  rcases eq_or_ne t 0 with rfl | ht
  · have hzero : Set.EqOn
        (fun u : ℝ ↦ ((1 / Real.sqrt Real.pi : ℝ) : ℂ) * Complex.exp (-((u ^ 2 : ℝ) : ℂ)) *
          ∫ x in (0 : ℝ)..u, Complex.exp (I * (0 : ℝ) * x))
        (fun u : ℝ ↦ (((1 / Real.sqrt Real.pi) * (u * Real.exp (-u ^ 2)) : ℝ) : ℂ))
        (Set.Ioi 0) := by
      intro u _
      simp only [ofReal_zero, mul_zero, zero_mul, Complex.exp_zero,
        intervalIntegral.integral_const, sub_zero, Complex.real_smul, mul_one]
      rw [Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_neg]
      push_cast
      ring
    have hof0 : ∫ u in Set.Ioi (0 : ℝ),
        (((1 / Real.sqrt Real.pi) * (u * Real.exp (-u ^ 2)) : ℝ) : ℂ) =
        ((∫ u in Set.Ioi (0 : ℝ),
          (1 / Real.sqrt Real.pi) * (u * Real.exp (-u ^ 2)) : ℝ) : ℂ) := integral_ofReal
    rw [setIntegral_congr_fun measurableSet_Ioi hzero, hof0, integral_const_mul]
    have hmul_int : ∫ u in Set.Ioi (0 : ℝ), u * Real.exp (-u ^ 2) = 1 / 2 := by
      have h := integral_mul_cexp_neg_mul_sq (b := 1) (by simp)
      have hlhs : (∫ r in Set.Ioi (0 : ℝ), (r : ℂ) * Complex.exp (-(1 : ℂ) * (r : ℂ) ^ 2)) =
          ((∫ r in Set.Ioi (0 : ℝ), r * Real.exp (-r ^ 2) : ℝ) : ℂ) := by
        have hofR : ((∫ r in Set.Ioi (0 : ℝ), r * Real.exp (-r ^ 2) : ℝ) : ℂ) =
            ∫ r in Set.Ioi (0 : ℝ), ((r * Real.exp (-r ^ 2) : ℝ) : ℂ) := integral_ofReal.symm
        rw [hofR]
        refine setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
        rw [Complex.ofReal_mul, Complex.ofReal_exp]
        push_cast
        ring_nf
      rw [hlhs, mul_one] at h
      exact Complex.ofReal_injective (by simpa using h)
    rw [hmul_int, chfBERKernel_def, ite_eq_left rfl]
    simp only [zero_pow (by norm_num : 2 ≠ 0), zero_div, ofReal_zero,
      neg_zero, Complex.kummerM_zero_right, mul_one, add_zero]
    push_cast
    ring
  · have htC : I * (t : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (ofReal_ne_zero.mpr ht)
    have hftc : ∀ u : ℝ, ∫ x in (0 : ℝ)..u, Complex.exp (I * t * x) =
        ((Real.sin (t * u) / t : ℝ) : ℂ) + I * (((1 - Real.cos (t * u)) / t : ℝ) : ℂ) := by
      intro u
      rw [_root_.integral_exp_mul_complex htC]
      have hexp : Complex.exp (I * (t : ℂ) * u) =
          (Real.cos (t * u) : ℂ) + (Real.sin (t * u) : ℂ) * I := by
        rw [show I * (t : ℂ) * (u : ℂ) = ((t * u : ℝ) : ℂ) * I by push_cast; ring,
          Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
      rw [hexp, ofReal_zero, mul_zero, Complex.exp_zero]
      push_cast
      have ht0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht
      field_simp [ht0, Complex.I_ne_zero]
      ring_nf
      rw [Complex.I_sq]
      ring
    simp_rw [hftc]
    have hsplit : Set.EqOn
        (fun u : ℝ ↦ ((1 / Real.sqrt Real.pi : ℝ) : ℂ) * Complex.exp (-((u ^ 2 : ℝ) : ℂ)) *
          (((Real.sin (t * u) / t : ℝ) : ℂ) + I * (((1 - Real.cos (t * u)) / t : ℝ) : ℂ)))
        (fun u : ℝ ↦ ((1 / (Real.sqrt Real.pi * t) *
            (Real.sin (t * u) * Real.exp (-u ^ 2)) : ℝ) : ℂ) +
          I * ((1 / (Real.sqrt Real.pi * t) *
            (Real.exp (-u ^ 2) - Real.cos (t * u) * Real.exp (-u ^ 2)) : ℝ) : ℂ))
        (Set.Ioi 0) := by
      intro u _
      have hexp : Complex.exp (-((u ^ 2 : ℝ) : ℂ)) = ((Real.exp (-u ^ 2) : ℝ) : ℂ) := by
        rw [Complex.ofReal_exp, Complex.ofReal_neg]
      dsimp only
      rw [hexp]
      push_cast
      have ht0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht
      have hpi0 : (Real.sqrt Real.pi : ℂ) ≠ 0 :=
        ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr Real.pi_pos)
      field_simp [ht0, hpi0]
    have hg0 : IntegrableOn (fun u : ℝ ↦ Real.exp (-u ^ 2)) (Set.Ioi 0) := by
      simpa using (integrable_exp_neg_mul_sq one_pos).integrableOn
    have hsin_int : IntegrableOn (fun u : ℝ ↦ Real.sin (t * u) * Real.exp (-u ^ 2))
        (Set.Ioi 0) := by
      refine hg0.mono' (by fun_prop : Measurable _).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_of_le_one_left (Real.exp_pos _).le (Real.abs_sin_le_one _)
    have hcos_int : IntegrableOn (fun u : ℝ ↦ Real.cos (t * u) * Real.exp (-u ^ 2))
        (Set.Ioi 0) := by
      refine hg0.mono' (by fun_prop : Measurable _).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_of_le_one_left (Real.exp_pos _).le (Real.abs_cos_le_one _)
    have hintA : IntegrableOn (fun u : ℝ ↦
        ((1 / (Real.sqrt Real.pi * t) * (Real.sin (t * u) * Real.exp (-u ^ 2)) : ℝ) : ℂ))
        (Set.Ioi 0) :=
      (Complex.ofRealCLM.integrableOn_comp (hsin_int.const_mul _))
    have hintB : IntegrableOn (fun u : ℝ ↦ I *
        ((1 / (Real.sqrt Real.pi * t) *
          (Real.exp (-u ^ 2) - Real.cos (t * u) * Real.exp (-u ^ 2)) : ℝ) : ℂ))
        (Set.Ioi 0) :=
      (Complex.ofRealCLM.integrableOn_comp ((hg0.sub hcos_int).const_mul _)).const_mul I
    have hofA : ∫ u in Set.Ioi (0 : ℝ),
        ((1 / (Real.sqrt Real.pi * t) * (Real.sin (t * u) * Real.exp (-u ^ 2)) : ℝ) : ℂ) =
        ((∫ u in Set.Ioi (0 : ℝ),
          1 / (Real.sqrt Real.pi * t) * (Real.sin (t * u) * Real.exp (-u ^ 2)) : ℝ) : ℂ) :=
      integral_ofReal
    have hofB : ∫ u in Set.Ioi (0 : ℝ),
        ((1 / (Real.sqrt Real.pi * t) *
          (Real.exp (-u ^ 2) - Real.cos (t * u) * Real.exp (-u ^ 2)) : ℝ) : ℂ) =
        ((∫ u in Set.Ioi (0 : ℝ),
          1 / (Real.sqrt Real.pi * t) *
            (Real.exp (-u ^ 2) - Real.cos (t * u) * Real.exp (-u ^ 2)) : ℝ) : ℂ) :=
      integral_ofReal
    rw [setIntegral_congr_fun measurableSet_Ioi hsplit, integral_add hintA hintB,
      integral_const_mul, hofA, hofB, integral_const_mul,
      integral_const_mul, integral_sub hg0 hcos_int,
      integral_Ioi_sin_mul_exp_neg_sq t, integral_Ioi_cos_mul_exp_neg_sq t,
      show ∫ u in Set.Ioi (0 : ℝ), Real.exp (-u ^ 2) = Real.sqrt Real.pi / 2 by
        simpa using integral_gaussian_Ioi 1,
      chfBERKernel_def, ite_eq_right ht, kummerM_one_three_halves_eq (t ^ 2 / 4)]
    have hpi0 : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
    congr 1
    · push_cast
      have ht0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht
      have hpiC : (Real.sqrt Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr hpi0
      field_simp [ht0, hpiC]
    · congr 1
      rw [Complex.ofReal_inj]
      field_simp [ht, hpi0]

private lemma one_sub_exp_neg_le_min (y : ℝ) :
    1 - Real.exp (-y) ≤ min 1 y := by
  refine le_min ?_ ?_
  · linarith [Real.exp_pos (-y)]
  · linarith [Real.add_one_le_exp (-y)]

/-- Uniform $O((1 + |t|)^{-1})$ decay bound on `chfBERKernel`. -/
theorem norm_chfBERKernel_le :
    ∃ C > 0, ∀ t : ℝ, ‖chfBERKernel t‖ ≤ C / (1 + |t|) := by
  refine ⟨8, by norm_num, fun t ↦ ?_⟩
  have h1t : 0 < 1 + |t| := by positivity
  have hkummer : ‖Complex.kummerM 1 (3 / 2 : ℂ) (-((t ^ 2 / 4 : ℝ) : ℂ))‖ ≤
      4 / (1 + |t|) := by
    rw [kummerM_one_three_halves_eq (t ^ 2 / 4), Complex.norm_real, Real.norm_eq_abs]
    have hnn : 0 ≤ ∫ v in (0 : ℝ)..1, Real.exp (-(t ^ 2 / 4) * (1 - v ^ 2)) :=
      intervalIntegral.integral_nonneg zero_le_one fun v _ ↦ (Real.exp_pos _).le
    rw [abs_of_nonneg hnn]
    by_cases ht2 : |t| ≤ 2
    · have hle1 : ∫ v in (0 : ℝ)..1, Real.exp (-(t ^ 2 / 4) * (1 - v ^ 2)) ≤ 1 := by
        calc ∫ v in (0 : ℝ)..1, Real.exp (-(t ^ 2 / 4) * (1 - v ^ 2))
            ≤ ∫ _ in (0 : ℝ)..1, (1 : ℝ) := by
              refine intervalIntegral.integral_mono_on zero_le_one
                ((by fun_prop : Continuous _).intervalIntegrable _ _)
                intervalIntegrable_const fun v hv ↦ Real.exp_le_one_iff.mpr ?_
              have hv2 : v ^ 2 ≤ 1 := by nlinarith [hv.1, hv.2]
              exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by linarith)
          _ = 1 := by simp
      have h14 : 1 ≤ 4 / (1 + |t|) := (le_div_iff₀ h1t).mpr (by linarith)
      exact hle1.trans h14
    · push Not at ht2
      have ht0 : t ^ 2 / 4 ≠ 0 := by nlinarith [sq_abs t]
      have hle_lin : ∫ v in (0 : ℝ)..1, Real.exp (-(t ^ 2 / 4) * (1 - v ^ 2)) ≤
          ∫ v in (0 : ℝ)..1, Real.exp (-(t ^ 2 / 4) * (1 - v)) := by
        refine intervalIntegral.integral_mono_on zero_le_one
          ((by fun_prop : Continuous _).intervalIntegrable _ _)
          ((by fun_prop : Continuous _).intervalIntegrable _ _) fun v hv ↦ Real.exp_le_exp.mpr ?_
        have hv_le : v ^ 2 ≤ v := by nlinarith [hv.1, hv.2]
        nlinarith [sq_nonneg t]
      have hlin_val : ∫ v in (0 : ℝ)..1, Real.exp (-(t ^ 2 / 4) * (1 - v)) =
          (1 - Real.exp (-(t ^ 2 / 4))) / (t ^ 2 / 4) := by
        let G : ℝ → ℝ := fun v ↦ Real.exp (-(t ^ 2 / 4) * (1 - v)) / (t ^ 2 / 4)
        have hder : ∀ v ∈ Set.uIcc (0 : ℝ) 1,
            HasDerivAt G (Real.exp (-(t ^ 2 / 4) * (1 - v))) v := fun v _ ↦ by
          have h1 := (((hasDerivAt_id v).const_sub 1).const_mul (-(t ^ 2 / 4))).exp.div_const
            (t ^ 2 / 4)
          refine h1.congr_deriv ?_
          simp only [id_eq]
          rw [mul_neg_one, neg_neg, mul_div_cancel_right₀ _ ht0]
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder
          ((by fun_prop : Continuous _).intervalIntegrable _ _)]
        dsimp only [G]
        simp only [sub_self, mul_zero, Real.exp_zero, sub_zero, mul_one]
        ring
      have hlin_le : (1 - Real.exp (-(t ^ 2 / 4))) / (t ^ 2 / 4) ≤ 4 / t ^ 2 := by
        have hnum : 1 - Real.exp (-(t ^ 2 / 4)) ≤ 1 := by linarith [Real.exp_pos (-(t ^ 2 / 4))]
        calc (1 - Real.exp (-(t ^ 2 / 4))) / (t ^ 2 / 4)
            ≤ 1 / (t ^ 2 / 4) := div_le_div_of_nonneg_right hnum (by positivity)
          _ = 4 / t ^ 2 := by ring
      have h4_le : 4 / t ^ 2 ≤ 4 / (1 + |t|) := by
        refine div_le_div_of_nonneg_left (by norm_num) h1t ?_
        nlinarith [sq_abs t, ht2]
      exact hle_lin.trans (hlin_val.le.trans (hlin_le.trans h4_le))
  have hpi_ge : 1 ≤ 2 * Real.sqrt Real.pi := by
    have hpi1 : 1 ≤ Real.sqrt Real.pi := Real.one_le_sqrt.mpr (by linarith [Real.two_le_pi])
    linarith
  have hterm1 : ‖(1 / (2 * Real.sqrt Real.pi) : ℂ) *
      Complex.kummerM 1 (3 / 2 : ℂ) (-((t ^ 2 / 4 : ℝ) : ℂ))‖ ≤ 4 / (1 + |t|) := by
    have hcast : (1 / (2 * Real.sqrt Real.pi) : ℂ) = ((1 / (2 * Real.sqrt Real.pi) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [norm_mul, hcast, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hle1 : 1 / (2 * Real.sqrt Real.pi) ≤ 1 :=
      div_le_one_of_le₀ hpi_ge (by positivity)
    calc (1 / (2 * Real.sqrt Real.pi)) * ‖Complex.kummerM 1 (3 / 2 : ℂ) _‖
        ≤ 1 * (4 / (1 + |t|)) :=
          mul_le_mul hle1 hkummer (norm_nonneg _) zero_le_one
      _ = 4 / (1 + |t|) := one_mul _
  have hterm2 : ‖(if t = 0 then (0 : ℂ) else I * ((1 - Real.exp (-t ^ 2 / 4)) / (2 * t) : ℝ))‖ ≤
      4 / (1 + |t|) := by
    split_ifs with ht0
    · rw [norm_zero]
      positivity
    · have h1_nn : 0 ≤ 1 - Real.exp (-t ^ 2 / 4) := by
        have hle1 : Real.exp (-t ^ 2 / 4) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg t])
        linarith
      have hden : |2 * t| = 2 * |t| := by rw [abs_mul, abs_of_pos two_pos]
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_div,
        hden, abs_of_nonneg h1_nn]
      have hmin := one_sub_exp_neg_le_min (t ^ 2 / 4)
      rw [show -(t ^ 2 / 4) = -t ^ 2 / 4 by ring] at hmin
      have ht_pos : 0 < |t| := abs_pos.mpr ht0
      by_cases ht1 : |t| ≤ 1
      · calc (1 - Real.exp (-t ^ 2 / 4)) / (2 * |t|)
            ≤ (t ^ 2 / 4) / (2 * |t|) :=
              div_le_div_of_nonneg_right (hmin.trans (min_le_right _ _)) (by positivity)
          _ = |t| / 8 := by rw [← sq_abs t]; field_simp [ht_pos.ne']; ring
          _ ≤ 1 := by linarith
          _ ≤ 4 / (1 + |t|) := (le_div_iff₀ h1t).mpr (by linarith)
      · push Not at ht1
        calc (1 - Real.exp (-t ^ 2 / 4)) / (2 * |t|)
            ≤ 1 / (2 * |t|) :=
              div_le_div_of_nonneg_right (hmin.trans (min_le_left _ _)) (by positivity)
          _ ≤ 4 / (1 + |t|) := by
              rw [div_le_div_iff₀ (by positivity) h1t]
              linarith
  rw [chfBERKernel_def]
  calc ‖_ + _‖ ≤ ‖_‖ + ‖_‖ := norm_add_le _ _
    _ ≤ 4 / (1 + |t|) + 4 / (1 + |t|) := add_le_add hterm1 hterm2
    _ = 8 / (1 + |t|) := by ring

private lemma measurable_chfBERKernel : Measurable chfBERKernel := by
  have hcont_k : Continuous (fun t : ℝ ↦
      Complex.kummerM 1 (3 / 2 : ℂ) (-((t ^ 2 / 4 : ℝ) : ℂ))) :=
    (Complex.analyticOnNhd_kummerM 1 three_halves_add_nat_ne_zero).continuousOn.comp_continuous
      (by fun_prop) fun _ ↦ Set.mem_univ _
  unfold chfBERKernel
  refine (measurable_const.mul hcont_k.measurable).add ?_
  exact Measurable.ite (measurableSet_singleton 0) measurable_const (by fun_prop)

/-- Integrability of `t ↦ chfBERKernel t * star (charFun (P.map sqrtSNR) t)` on `ℝ` for `1 ≤ N`,
`0 < ρ`, and `2 ≤ L`. -/
theorem integrable_chfBERKernel_mul_conj_charFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℕ} (hN : 1 ≤ N) {ρ L : ℝ} (hρ : 0 < ρ) (hL : 2 ≤ L) {h g θ : Fin N → Ω → ℝ}
    [ch : IsRISPhaseErrorChannel P L h g θ] :
    Integrable (fun t : ℝ ↦
      chfBERKernel t *
        star (MeasureTheory.charFun
          (P.map (fun ω ↦ sqrtSNR ρ (fun i ↦ h i ω) (fun i ↦ g i ω) (fun i ↦ θ i ω))) t)) := by
  let _hP : IsProbabilityMeasure P := isProbabilityMeasure_of_channel P
  let X : Ω → ℝ := fun ω ↦ sqrtSNR ρ (fun i ↦ h i ω) (fun i ↦ g i ω) (fun i ↦ θ i ω)
  have hX_ae : AEMeasurable X P := by
    simp_rw [X, sqrtSNR_def, instSNR_def, combinedAmplitude_def, elementGain_def]
    refine Real.continuous_sqrt.measurable.comp_aemeasurable
      (aemeasurable_const.mul ((Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦ ?_).pow_const 2))
    exact ((ch.law_h i).aemeasurable.mul (ch.law_g i).aemeasurable).mul
      (Real.continuous_cos.measurable.comp_aemeasurable (ch.law_theta i).aemeasurable)
  let _hmap : IsProbabilityMeasure (P.map X) :=
    ⟨by rw [Measure.map_apply_of_aemeasurable hX_ae MeasurableSet.univ, Set.preimage_univ,
      measure_univ]⟩
  obtain ⟨C, hCpos, hK⟩ := norm_chfBERKernel_le
  let m : ℝ := min 4 ρ
  have hm_pos : 0 < m := lt_min (by norm_num) hρ
  have hdom : Integrable (fun t : ℝ ↦ (C * 2 * L / Real.sqrt m) * (1 + t ^ 2)⁻¹) := by
    have h1 : Integrable (fun t : ℝ ↦ (1 + t ^ 2)⁻¹) := by
      have h := TauCeti.integrable_one_add_sq_rpow (s := 1) (by norm_num)
      refine h.congr (Eventually.of_forall fun t ↦ ?_)
      simp [Real.rpow_neg_one]
    exact h1.const_mul _
  have hmeas_phi : Measurable (fun t : ℝ ↦ star (MeasureTheory.charFun (P.map X) t)) :=
    continuous_star.measurable.comp MeasureTheory.measurable_charFun
  refine hdom.mono' (measurable_chfBERKernel.mul hmeas_phi).aestronglyMeasurable
    (Eventually.of_forall fun t ↦ ?_)
  rw [norm_mul, norm_star]
  have hphi := norm_sqrtSNR_charFun_le hN hρ.le hL (P := P) (h := h) (g := g) (θ := θ) t
  have h1 : Real.sqrt (1 + t ^ 2) ≤ 1 + |t| := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    nlinarith [abs_nonneg t, sq_abs t]
  have h2 : Real.sqrt m * Real.sqrt (1 + t ^ 2) ≤ Real.sqrt (4 + ρ * t ^ 2) := by
    rw [← Real.sqrt_mul hm_pos.le]
    refine Real.sqrt_le_sqrt ?_
    have hm4 : m ≤ 4 := min_le_left 4 ρ
    have hmρ : m ≤ ρ := min_le_right 4 ρ
    nlinarith [sq_nonneg t]
  have hK' : ‖chfBERKernel t‖ ≤ C / Real.sqrt (1 + t ^ 2) :=
    (hK t).trans (div_le_div_of_nonneg_left hCpos.le (Real.sqrt_pos.mpr (by positivity)) h1)
  have hphi' : ‖MeasureTheory.charFun (P.map X) t‖ ≤
      2 * L / (Real.sqrt m * Real.sqrt (1 + t ^ 2)) :=
    hphi.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) h2)
  calc ‖chfBERKernel t‖ * ‖MeasureTheory.charFun (P.map X) t‖
      ≤ (C / Real.sqrt (1 + t ^ 2)) * (2 * L / (Real.sqrt m * Real.sqrt (1 + t ^ 2))) :=
        mul_le_mul hK' hphi' (norm_nonneg _) (by positivity)
    _ = (C * 2 * L / Real.sqrt m) * (1 + t ^ 2)⁻¹ := by
        have hsq : Real.sqrt (1 + t ^ 2) ^ 2 = 1 + t ^ 2 :=
          Real.sq_sqrt (by positivity)
        have h1t2 : 1 + t ^ 2 ≠ 0 := by positivity
        have hsm : Real.sqrt m ≠ 0 := (Real.sqrt_pos.mpr hm_pos).ne'
        field_simp [hsm, (Real.sqrt_pos.mpr (by positivity : 0 < 1 + t ^ 2)).ne']
        exact hsq.symm

private lemma ae_pos_sqrtSNR {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℕ} (hN : 1 ≤ N) {ρ L : ℝ} (hρ : 0 < ρ) (hL : 2 ≤ L)
    {h g θ : Fin N → Ω → ℝ} [ch : IsRISPhaseErrorChannel P L h g θ] :
    ∀ᵐ ω ∂P, 0 < sqrtSNR ρ (fun i ↦ h i ω) (fun i ↦ g i ω) (fun i ↦ θ i ω) := by
  let i0 : Fin N := ⟨0, by omega⟩
  have hLpos : 0 < L := by linarith
  have hh0 : ∀ᵐ ω ∂P, 0 < h i0 ω :=
    ae_of_ae_map (ch.law_h i0).aemeasurable ((ch.law_h i0).map_eq ▸ ae_pos_rayleighUnitMeasure)
  have hg0 : ∀ᵐ ω ∂P, 0 < g i0 ω :=
    ae_of_ae_map (ch.law_g i0).aemeasurable ((ch.law_g i0).map_eq ▸ ae_pos_rayleighUnitMeasure)
  have hθ_Ioo : ∀ᵐ θv ∂phaseErrorMeasure L, θv ∈ Set.Ioo (-Real.pi / L) (Real.pi / L) := by
    have hsing : phaseErrorMeasure L {Real.pi / L} = 0 := by
      rw [phaseErrorMeasure_def, TauCeti.Probability.uniformMeasure_apply]
      have hsub : {Real.pi / L} ∩ Set.Ioc (-Real.pi / L) (Real.pi / L) ⊆ {Real.pi / L} :=
        Set.inter_subset_left
      rw [measure_mono_null hsub (measure_singleton _), mul_zero]
    filter_upwards [ae_mem_Ioc_phaseErrorMeasure hLpos, compl_mem_ae_iff.mpr hsing] with θv h1 h2
    exact ⟨h1.1, lt_of_le_of_ne h1.2 h2⟩
  have hθ0 : ∀ᵐ ω ∂P, θ i0 ω ∈ Set.Ioo (-Real.pi / L) (Real.pi / L) :=
    ae_of_ae_map (ch.law_theta i0).aemeasurable ((ch.law_theta i0).map_eq ▸ hθ_Ioo)
  have hall_nn : ∀ᵐ ω ∂P, ∀ i : Fin N,
      0 ≤ elementGain (fun j ↦ h j ω) (fun j ↦ g j ω) (fun j ↦ θ j ω) i :=
    ae_all_iff.2 fun i ↦ ae_nonneg_elementGain hL i
  filter_upwards [ae_sqrtSNR_eq hρ.le hL, hh0, hg0, hθ0, hall_nn]
    with ω hsqrt hh hg hθ hall
  rw [hsqrt]
  refine mul_pos (Real.sqrt_pos.mpr hρ) ?_
  have hpiL : Real.pi / L ≤ Real.pi / 2 := div_le_div_of_nonneg_left Real.pi_pos.le two_pos hL
  have hcos : 0 < Real.cos (θ i0 ω) := by
    rw [Set.mem_Ioo, neg_div] at hθ
    refine Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩
    · linarith [hθ.1, hpiL]
    · linarith [hθ.2, hpiL]
  have hi0_pos : 0 < elementGain (fun j ↦ h j ω) (fun j ↦ g j ω) (fun j ↦ θ j ω) i0 := by
    rw [elementGain_def]
    exact mul_pos (mul_pos hh hg) hcos
  rw [combinedAmplitude_def]
  exact lt_of_lt_of_le hi0_pos (Finset.single_le_sum (fun i _ ↦ hall i) (Finset.mem_univ i0))

/-- Exact CHF-based integral formula for the average BPSK BER for `1 ≤ N`, `0 < ρ`, and `2 ≤ L`. -/
theorem avgBER_eq_charFun_integral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℕ} (hN : 1 ≤ N) {ρ L : ℝ} (hρ : 0 < ρ) (hL : 2 ≤ L) {h g θ : Fin N → Ω → ℝ}
    [ch : IsRISPhaseErrorChannel P L h g θ] :
    (avgBER P ρ h g θ : ℂ) =
      (1 / (2 * Real.pi) : ℂ) *
        ∫ t : ℝ, chfBERKernel t *
          star (MeasureTheory.charFun
            (P.map (fun ω ↦ sqrtSNR ρ (fun i ↦ h i ω) (fun i ↦ g i ω) (fun i ↦ θ i ω))) t) := by
  let _hP : IsProbabilityMeasure P := isProbabilityMeasure_of_channel P
  let X : Ω → ℝ := fun ω ↦ sqrtSNR ρ (fun i ↦ h i ω) (fun i ↦ g i ω) (fun i ↦ θ i ω)
  have hX_ae : AEMeasurable X P := by
    simp_rw [X, sqrtSNR_def, instSNR_def, combinedAmplitude_def, elementGain_def]
    refine Real.continuous_sqrt.measurable.comp_aemeasurable
      (aemeasurable_const.mul ((Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦ ?_).pow_const 2))
    exact ((ch.law_h i).aemeasurable.mul (ch.law_g i).aemeasurable).mul
      (Real.continuous_cos.measurable.comp_aemeasurable (ch.law_theta i).aemeasurable)
  let Xm : Ω → ℝ := hX_ae.mk X
  have hXm_meas : Measurable Xm := hX_ae.measurable_mk
  have hX_eq : X =ᵐ[P] Xm := hX_ae.ae_eq_mk
  have hXm_pos : ∀ᵐ ω ∂P, 0 < Xm ω := by
    filter_upwards [ae_pos_sqrtSNR hN hρ hL (P := P) (h := h) (g := g) (θ := θ), hX_eq]
      with ω hpos heq
    rwa [← heq]
  let Φ : ℝ → ℂ := fun t ↦ chfBERKernel t * star (MeasureTheory.charFun (P.map X) t)
  have hΦ_int : Integrable Φ :=
    integrable_chfBERKernel_mul_conj_charFun hN hρ hL (P := P) (h := h) (g := g) (θ := θ)
  have hlim_lhs : Tendsto
      (fun ε : ℝ ↦ (1 / (2 * Real.pi) : ℂ) *
        ∫ t : ℝ, Φ t * Complex.exp (-((ε * t ^ 2 : ℝ) : ℂ)))
      (𝓝[>] 0) (𝓝 ((1 / (2 * Real.pi) : ℂ) * ∫ t : ℝ, Φ t)) := by
    refine Tendsto.const_mul _ ?_
    refine tendsto_integral_filter_of_dominated_convergence (fun t ↦ ‖Φ t‖)
      ?_ ?_ hΦ_int.norm ?_
    · filter_upwards [self_mem_nhdsWithin] with ε _
      exact hΦ_int.aestronglyMeasurable.mul
        (by fun_prop : Continuous fun t : ℝ ↦
          Complex.exp (-((ε * t ^ 2 : ℝ) : ℂ))).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      refine Eventually.of_forall fun t ↦ ?_
      have hexp : ‖Complex.exp (-((ε * t ^ 2 : ℝ) : ℂ))‖ ≤ 1 := by
        rw [← Complex.ofReal_neg, ← Complex.ofReal_exp, Complex.norm_real,
          Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
        exact neg_nonpos.mpr (mul_nonneg (Set.mem_Ioi.mp hε).le (sq_nonneg t))
      calc ‖Φ t * Complex.exp (-((ε * t ^ 2 : ℝ) : ℂ))‖
          = ‖Φ t‖ * ‖Complex.exp (-((ε * t ^ 2 : ℝ) : ℂ))‖ := norm_mul _ _
        _ ≤ ‖Φ t‖ * 1 := mul_le_mul_of_nonneg_left hexp (norm_nonneg _)
        _ = ‖Φ t‖ := mul_one _
    · refine Eventually.of_forall fun t ↦ ?_
      have hcont : Continuous (fun ε : ℝ ↦ Φ t * Complex.exp (-((ε * t ^ 2 : ℝ) : ℂ))) := by
        fun_prop
      simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  let q : ℝ → ℝ := Set.indicator (Set.Ioi 0) (fun y ↦ TauCeti.Real.erfc y / 2)
  have hq_meas : Measurable q :=
    ((TauCeti.Real.continuous_erfc.measurable.div_const 2).indicator measurableSet_Ioi)
  have hq_bound : ∀ y : ℝ, |q y| ≤ 1 / 2 := fun y ↦ by
    dsimp only [q]
    rw [Set.indicator_apply]
    split_ifs with hy
    · have h0 : 0 ≤ TauCeti.Real.erfc y / 2 := div_nonneg (TauCeti.Real.erfc_pos y).le zero_le_two
      have hle : TauCeti.Real.erfc y ≤ 1 := by
        rw [TauCeti.Real.erfc_def]
        linarith [TauCeti.Real.erf_nonneg (Set.mem_Ioi.mp hy).le]
      rw [abs_of_nonneg h0]
      linarith
    · rw [abs_zero]
      norm_num
  have hident : ∀ ε > (0 : ℝ),
      (1 / (2 * Real.pi) : ℂ) * ∫ t : ℝ, Φ t * Complex.exp (-((ε * t ^ 2 : ℝ) : ℂ)) =
      ((∫ ω, (∫ u : ℝ, q (Xm ω + 2 * Real.sqrt ε * u) *
        ((1 / Real.sqrt Real.pi) * Real.exp (-u ^ 2))) ∂P : ℝ) : ℂ) := by
    intro ε hε
    have hchar_eq : ∀ t : ℝ, star (MeasureTheory.charFun (P.map X) t) =
        ∫ ω, Complex.exp (-I * t * Xm ω) ∂P := fun t ↦ by
      rw [Measure.map_congr hX_eq, MeasureTheory.charFun_apply_real,
        integral_map hXm_meas.aemeasurable (by fun_prop : Continuous _).aestronglyMeasurable,
        Complex.star_def, ← integral_conj]
      refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
      dsimp only
      rw [← Complex.exp_conj]
      congr 1
      simp only [map_mul, conj_ofReal, conj_I]
      ring
    have hgauss_t : Integrable (fun t : ℝ ↦ Real.exp (-ε * t ^ 2)) :=
      integrable_exp_neg_mul_sq hε
    obtain ⟨CK, hCK_pos, hCK⟩ := norm_chfBERKernel_le
    have hK_meas : Measurable chfBERKernel := measurable_chfBERKernel
    let G1 : ℝ → Ω → ℂ := fun t ω ↦
      chfBERKernel t * Complex.exp (-I * t * Xm ω) * Complex.exp (-((ε * t ^ 2 : ℝ) : ℂ))
    have hG1_int : Integrable (Function.uncurry G1) (volume.prod P) := by
      refine ((hgauss_t.const_mul CK).comp_fst P).mono'
        (by fun_prop : Measurable (Function.uncurry G1)).aestronglyMeasurable
        (Eventually.of_forall fun p ↦ ?_)
      dsimp only [Function.uncurry, G1]
      have hexp1 : ‖Complex.exp (-I * p.1 * Xm p.2)‖ = 1 := by
        rw [show -I * (p.1 : ℂ) * (Xm p.2 : ℂ) = ((-(p.1 * Xm p.2) : ℝ) : ℂ) * I by
          push_cast; ring]
        exact Complex.norm_exp_ofReal_mul_I _
      have hexp2 : ‖Complex.exp (-((ε * p.1 ^ 2 : ℝ) : ℂ))‖ = Real.exp (-ε * p.1 ^ 2) := by
        rw [← Complex.ofReal_neg, ← Complex.ofReal_exp, Complex.norm_real,
          Real.norm_of_nonneg (Real.exp_pos _).le, neg_mul]
      have hK1 : ‖chfBERKernel p.1‖ ≤ CK :=
        (hCK p.1).trans (div_le_self hCK_pos.le (by linarith [abs_nonneg p.1]))
      rw [norm_mul, norm_mul, hexp1, mul_one, hexp2]
      exact mul_le_mul_of_nonneg_right hK1 (Real.exp_pos _).le
    have hstep1 : ∫ t : ℝ, Φ t * Complex.exp (-((ε * t ^ 2 : ℝ) : ℂ)) =
        ∫ ω, (∫ t : ℝ, G1 t ω) ∂P := by
      have heq : (fun t : ℝ ↦ Φ t * Complex.exp (-((ε * t ^ 2 : ℝ) : ℂ))) =
          fun t ↦ ∫ ω, G1 t ω ∂P := by
        ext t
        dsimp only [Φ, G1]
        rw [hchar_eq t, ← integral_const_mul, ← integral_mul_const]
      rw [heq, integral_integral_swap hG1_int]
    have hinner_ω : ∀ ω : Ω,
        (1 / (2 * Real.pi) : ℂ) * ∫ t : ℝ, G1 t ω =
        ((∫ u : ℝ, q (Xm ω + 2 * Real.sqrt ε * u) *
          ((1 / Real.sqrt Real.pi) * Real.exp (-u ^ 2)) : ℝ) : ℂ) := by
      intro ω
      let G2 : ℝ → ℝ → ℂ := fun t y ↦
        ((1 / 2 * TauCeti.Real.erfc y : ℝ) : ℂ) *
          Complex.exp (I * t * (y - Xm ω)) * Complex.exp (-((ε * t ^ 2 : ℝ) : ℂ))
      have herfc_int : IntegrableOn (fun y : ℝ ↦ (1 / 2 : ℝ) * TauCeti.Real.erfc y)
          (Set.Ioi 0) := by
        have hg : IntegrableOn (fun y : ℝ ↦ (1 / 2 : ℝ) * Real.exp (-y ^ 2)) (Set.Ioi 0) := by
          simpa using ((integrable_exp_neg_mul_sq one_pos).const_mul (1 / 2)).integrableOn
        refine hg.mono' (by fun_prop : Measurable _).aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by norm_num)
          (TauCeti.Real.erfc_pos y).le)]
        exact mul_le_mul_of_nonneg_left (erfc_le_exp_neg_sq (Set.mem_Ioi.mp hy).le) (by norm_num)
      have hG2_int : Integrable (Function.uncurry G2)
          (volume.prod (volume.restrict (Set.Ioi (0 : ℝ)))) := by
        refine (hgauss_t.mul_prod herfc_int).mono'
          (by fun_prop : Measurable (Function.uncurry G2)).aestronglyMeasurable ?_
        have hae_snd : ∀ᵐ p : ℝ × ℝ ∂(volume.prod (volume.restrict (Set.Ioi (0 : ℝ)))),
            p.2 ∈ Set.Ioi (0 : ℝ) :=
          Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioi)
        filter_upwards [hae_snd] with p _
        dsimp only [Function.uncurry, G2]
        have hexp1 : ‖Complex.exp (I * p.1 * (p.2 - Xm ω))‖ = 1 := by
          rw [show I * (p.1 : ℂ) * ((p.2 : ℂ) - (Xm ω : ℂ)) =
            ((p.1 * (p.2 - Xm ω) : ℝ) : ℂ) * I by push_cast; ring]
          exact Complex.norm_exp_ofReal_mul_I _
        have hexp2 : ‖Complex.exp (-((ε * p.1 ^ 2 : ℝ) : ℂ))‖ = Real.exp (-ε * p.1 ^ 2) := by
          rw [← Complex.ofReal_neg, ← Complex.ofReal_exp, Complex.norm_real,
            Real.norm_of_nonneg (Real.exp_pos _).le, neg_mul]
        rw [norm_mul, norm_mul, hexp1, mul_one, hexp2, Complex.norm_real,
          Real.norm_of_nonneg (mul_nonneg (by norm_num) (TauCeti.Real.erfc_pos _).le), mul_comm]
      have hG1_eq : ∫ t : ℝ, G1 t ω =
          ∫ y in Set.Ioi (0 : ℝ), ∫ t : ℝ, G2 t y := by
        have ht_eq : ∀ t : ℝ, G1 t ω = ∫ y in Set.Ioi (0 : ℝ), G2 t y := fun t ↦ by
          dsimp only [G1, G2]
          rw [chfBERKernel_eq_integral t, ← integral_mul_const, ← integral_mul_const]
          refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
          rw [mul_assoc _ (Complex.exp (I * t * y)), ← Complex.exp_add]
          congr 2
          ring_nf
        simp_rw [ht_eq]
        exact integral_integral_swap hG2_int
      have hinner_y : ∀ y : ℝ, ∫ t : ℝ, G2 t y =
          ((1 / 2 * TauCeti.Real.erfc y *
            (Real.sqrt (Real.pi / ε) * Real.exp (-(y - Xm ω) ^ 2 / (4 * ε))) : ℝ) : ℂ) := by
        intro y
        dsimp only [G2]
        have hmul_assoc : ∀ t : ℝ,
            ((1 / 2 * TauCeti.Real.erfc y : ℝ) : ℂ) *
              Complex.exp (I * t * (y - Xm ω)) * Complex.exp (-((ε * t ^ 2 : ℝ) : ℂ)) =
            ((1 / 2 * TauCeti.Real.erfc y : ℝ) : ℂ) *
              (Complex.exp (I * ((y - Xm ω : ℝ) : ℂ) * t) *
                Complex.exp (-(ε : ℂ) * (t : ℂ) ^ 2)) := fun t ↦ by
          rw [mul_assoc]
          congr 1
          congr 1 <;> (congr 1; push_cast; ring)
        simp_rw [hmul_assoc]
        rw [integral_const_mul,
          _root_.fourierIntegral_gaussian (b := (ε : ℂ)) (by simpa using hε)
            ((y - Xm ω : ℝ) : ℂ)]
        have hcpow : ((Real.pi : ℂ) / (ε : ℂ)) ^ (1 / 2 : ℂ) =
            ((Real.sqrt (Real.pi / ε) : ℝ) : ℂ) := by
          rw [← Complex.ofReal_div, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
            ← Complex.ofReal_cpow (by positivity), ← Real.sqrt_eq_rpow]
        have hexp_y : Complex.exp (-((y - Xm ω : ℝ) : ℂ) ^ 2 / (4 * (ε : ℂ))) =
            ((Real.exp (-(y - Xm ω) ^ 2 / (4 * ε)) : ℝ) : ℂ) := by
          rw [Complex.ofReal_exp]
          congr 1
          push_cast
          ring
        rw [hcpow, hexp_y]
        push_cast
        ring
      rw [hG1_eq]
      simp_rw [hinner_y]
      have hfull_y : (1 / (2 * Real.pi) : ℂ) *
          (∫ y in Set.Ioi (0 : ℝ),
            ((1 / 2 * TauCeti.Real.erfc y *
              (Real.sqrt (Real.pi / ε) * Real.exp (-(y - Xm ω) ^ 2 / (4 * ε))) : ℝ) : ℂ)) =
          ((∫ y : ℝ, q y *
            ((1 / (2 * Real.sqrt (Real.pi * ε))) *
              Real.exp (-(y - Xm ω) ^ 2 / (4 * ε))) : ℝ) : ℂ) := by
        have hofR : (∫ y in Set.Ioi (0 : ℝ),
            ((1 / 2 * TauCeti.Real.erfc y *
              (Real.sqrt (Real.pi / ε) * Real.exp (-(y - Xm ω) ^ 2 / (4 * ε))) : ℝ) : ℂ)) =
            ((∫ y in Set.Ioi (0 : ℝ),
              1 / 2 * TauCeti.Real.erfc y *
                (Real.sqrt (Real.pi / ε) * Real.exp (-(y - Xm ω) ^ 2 / (4 * ε))) : ℝ) : ℂ) :=
          integral_ofReal
        rw [hofR, show (1 / (2 * Real.pi) : ℂ) = ((1 / (2 * Real.pi) : ℝ) : ℂ) by push_cast; rfl,
          ← Complex.ofReal_mul, Complex.ofReal_inj, ← integral_const_mul,
          ← integral_indicator measurableSet_Ioi]
        refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
        simp only [q, Set.indicator_apply]
        split_ifs with hy
        · have hpi0 : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
          have hε0 : Real.sqrt ε ≠ 0 := (Real.sqrt_pos.mpr hε).ne'
          rw [Real.sqrt_div Real.pi_pos.le, Real.sqrt_mul Real.pi_pos.le]
          field_simp [hpi0, hε0, Real.pi_ne_zero]
          rw [Real.sq_sqrt Real.pi_pos.le]
          ring
        · ring
      rw [hfull_y]
      congr 1
      have hsε : 0 < 2 * Real.sqrt ε := by positivity
      have hshift := integral_add_left_eq_self (μ := volume)
        (fun y : ℝ ↦ q y *
          ((1 / (2 * Real.sqrt (Real.pi * ε))) * Real.exp (-(y - Xm ω) ^ 2 / (4 * ε)))) (Xm ω)
      have hscale := Measure.integral_comp_mul_left
        (fun z : ℝ ↦ q (Xm ω + z) *
          ((1 / (2 * Real.sqrt (Real.pi * ε))) * Real.exp (-(Xm ω + z - Xm ω) ^ 2 / (4 * ε))))
        (2 * Real.sqrt ε)
      rw [abs_inv, abs_of_pos hsε, smul_eq_mul] at hscale
      have hscale' : ∫ z : ℝ, q (Xm ω + z) *
          ((1 / (2 * Real.sqrt (Real.pi * ε))) * Real.exp (-(Xm ω + z - Xm ω) ^ 2 / (4 * ε))) =
          (2 * Real.sqrt ε) * ∫ u : ℝ, q (Xm ω + 2 * Real.sqrt ε * u) *
            ((1 / (2 * Real.sqrt (Real.pi * ε))) *
              Real.exp (-(Xm ω + 2 * Real.sqrt ε * u - Xm ω) ^ 2 / (4 * ε))) := by
        calc ∫ z : ℝ, _
            = (2 * Real.sqrt ε) * ((2 * Real.sqrt ε)⁻¹ * ∫ z : ℝ, _) := by
                rw [← mul_assoc, mul_inv_cancel₀ hsε.ne', one_mul]
          _ = _ := by rw [← hscale]
      rw [← hshift, hscale', ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
      dsimp only
      have hsq4 : (Xm ω + 2 * Real.sqrt ε * u - Xm ω) ^ 2 / (4 * ε) = u ^ 2 := by
        have h1 : Xm ω + 2 * Real.sqrt ε * u - Xm ω = 2 * Real.sqrt ε * u := by ring
        rw [h1, mul_pow, mul_pow, Real.sq_sqrt hε.le]
        field_simp [hε.ne']
        ring
      have hpi0 : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
      have hε0 : Real.sqrt ε ≠ 0 := (Real.sqrt_pos.mpr hε).ne'
      rw [show -(Xm ω + 2 * Real.sqrt ε * u - Xm ω) ^ 2 / (4 * ε) =
          -((Xm ω + 2 * Real.sqrt ε * u - Xm ω) ^ 2 / (4 * ε)) by ring,
        hsq4, Real.sqrt_mul Real.pi_pos.le]
      field_simp [hpi0, hε0]
    have hofP : ((∫ ω, (∫ u : ℝ, q (Xm ω + 2 * Real.sqrt ε * u) *
        ((1 / Real.sqrt Real.pi) * Real.exp (-u ^ 2))) ∂P : ℝ) : ℂ) =
        ∫ ω, ((∫ u : ℝ, q (Xm ω + 2 * Real.sqrt ε * u) *
          ((1 / Real.sqrt Real.pi) * Real.exp (-u ^ 2)) : ℝ) : ℂ) ∂P :=
      integral_ofReal.symm
    rw [hstep1, ← integral_const_mul, hofP]
    exact integral_congr_ae (Eventually.of_forall hinner_ω)
  have hlim_rhs : Tendsto
      (fun ε : ℝ ↦ ((∫ ω, (∫ u : ℝ, q (Xm ω + 2 * Real.sqrt ε * u) *
        ((1 / Real.sqrt Real.pi) * Real.exp (-u ^ 2))) ∂P : ℝ) : ℂ))
      (𝓝[>] 0) (𝓝 (avgBER P ρ h g θ : ℂ)) := by
    refine (Complex.continuous_ofReal.tendsto _).comp ?_
    have hber_eq : avgBER P ρ h g θ = ∫ ω, q (Xm ω) ∂P := by
      rw [avgBER_def]
      refine integral_congr_ae ?_
      filter_upwards [hX_eq, hXm_pos] with ω heq hpos
      change TauCeti.Real.erfc (X ω) / 2 = q (Xm ω)
      rw [heq]
      exact (Set.indicator_of_mem (f := fun y ↦ TauCeti.Real.erfc y / 2)
        (Set.mem_Ioi.mpr hpos)).symm
    rw [hber_eq]
    have hg_prob : ∫ u : ℝ, (1 / Real.sqrt Real.pi) * Real.exp (-u ^ 2) = 1 := by
      rw [integral_const_mul, show ∫ u : ℝ, Real.exp (-u ^ 2) = Real.sqrt Real.pi by
        simpa using integral_gaussian 1]
      field_simp [Real.sqrt_ne_zero'.mpr Real.pi_pos]
    have hg_int : Integrable (fun u : ℝ ↦ (1 / Real.sqrt Real.pi) * Real.exp (-u ^ 2)) := by
      simpa using (integrable_exp_neg_mul_sq one_pos).const_mul (1 / Real.sqrt Real.pi)
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (1 / 2 : ℝ))
      ?_ ?_ (integrable_const _) ?_
    · filter_upwards [self_mem_nhdsWithin] with ε _
      have hmeas_prod : Measurable (fun p : Ω × ℝ ↦
          q (Xm p.1 + 2 * Real.sqrt ε * p.2) *
            ((1 / Real.sqrt Real.pi) * Real.exp (-p.2 ^ 2))) :=
        (hq_meas.comp (hXm_meas.comp measurable_fst |>.add
          (measurable_const.mul measurable_snd))).mul
          (measurable_const.mul (Real.continuous_exp.measurable.comp
            ((measurable_snd.pow_const 2).neg)))
      exact hmeas_prod.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with ε _
      refine Eventually.of_forall fun ω ↦ ?_
      refine (norm_integral_le_of_norm_le (hg_int.const_mul (1 / 2))
        (Eventually.of_forall fun u ↦ ?_)).trans ?_
      · have hg_pos : 0 < (1 / Real.sqrt Real.pi) * Real.exp (-u ^ 2) := by positivity
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos hg_pos]
        exact mul_le_mul_of_nonneg_right (hq_bound _) hg_pos.le
      · rw [integral_const_mul, hg_prob, mul_one]
    · filter_upwards [hXm_pos] with ω hpos
      have hq_cont : ContinuousAt q (Xm ω) := by
        have heq_nhds : (fun y : ℝ ↦ TauCeti.Real.erfc y / 2) =ᶠ[𝓝 (Xm ω)] q := by
          filter_upwards [Ioi_mem_nhds hpos] with y hy
          exact (Set.indicator_of_mem (f := fun y ↦ TauCeti.Real.erfc y / 2) hy).symm
        exact ((TauCeti.Real.continuous_erfc.div_const 2).continuousAt).congr heq_nhds
      have h1 : q (Xm ω) = ∫ u : ℝ, q (Xm ω) * ((1 / Real.sqrt Real.pi) * Real.exp (-u ^ 2)) := by
        rw [integral_const_mul, hg_prob, mul_one]
      rw [h1]
      refine tendsto_integral_filter_of_dominated_convergence
        (fun u ↦ (1 / 2) * ((1 / Real.sqrt Real.pi) * Real.exp (-u ^ 2)))
        ?_ ?_ (hg_int.const_mul (1 / 2)) ?_
      · filter_upwards [self_mem_nhdsWithin] with ε _
        exact ((hq_meas.comp (by fun_prop)).mul (by fun_prop)).aestronglyMeasurable
      · filter_upwards [self_mem_nhdsWithin] with ε _
        refine Eventually.of_forall fun u ↦ ?_
        have hg_pos : 0 < (1 / Real.sqrt Real.pi) * Real.exp (-u ^ 2) := by positivity
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos hg_pos]
        exact mul_le_mul_of_nonneg_right (hq_bound _) hg_pos.le
      · refine Eventually.of_forall fun u ↦ ?_
        have harg : Tendsto (fun ε : ℝ ↦ Xm ω + 2 * Real.sqrt ε * u) (𝓝[>] 0) (𝓝 (Xm ω)) := by
          have hc : Continuous (fun ε : ℝ ↦ Xm ω + 2 * Real.sqrt ε * u) := by fun_prop
          simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
        exact (hq_cont.tendsto.comp harg).mul tendsto_const_nhds
  have hcongr_ev :
      (fun ε : ℝ ↦ ((∫ ω, (∫ u : ℝ, q (Xm ω + 2 * Real.sqrt ε * u) *
        ((1 / Real.sqrt Real.pi) * Real.exp (-u ^ 2))) ∂P : ℝ) : ℂ)) =ᶠ[𝓝[>] 0]
      (fun ε : ℝ ↦ (1 / (2 * Real.pi) : ℂ) *
        ∫ t : ℝ, Φ t * Complex.exp (-((ε * t ^ 2 : ℝ) : ℂ))) := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (hident ε hε).symm
  exact tendsto_nhds_unique hlim_rhs (hlim_lhs.congr' hcongr_ev.symm)

end Papers.arxiv_2101_03162
