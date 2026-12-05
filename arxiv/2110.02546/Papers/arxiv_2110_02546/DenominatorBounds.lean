module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alp Arslan Kıraç, Fatma Ylmaz, "Inverse
   Problem For Dirichlet Boundary Value Problems", arXiv:2110.02546,
   https://arxiv.org/abs/2110.02546. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_02546.Defs
public import Papers.arxiv_2110_02546.FourierCosine
public import Papers.arxiv_2110_02546.SpectralAsymptotics
public import Papers.arxiv_2110_02546.SeriesExpansion

public import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Complex Fourier Identities and Denominator Perturbation Bounds for `arXiv:2110.02546`

Formalizes the complex Fourier cosine formulas (``, ``), `AddCircle`
Plancherel pairings, the denominator perturbation bound (``), and the model-sum
reductions for `a₁`, `b₁`, `a₂`, and `b₂` from Section 3 of `arXiv:2110.02546`.

## Main declarations

* `Papers.arxiv_2110_02546.cosCoeff_even_eq_integral_evenPart_exp`,
  `Papers.arxiv_2110_02546.cosCoeff_odd_eq_integral_oddPart_exp`: complex exponential formulas
  `` and `` for `c_{2m₁}` and `c_{2m₁+1}`.
* `Papers.arxiv_2110_02546.fourierCoeffOn_evenPart`,
  `Papers.arxiv_2110_02546.fourierCoeffOn_oddPart_shift`,
  `Papers.arxiv_2110_02546.fourierCoeffOn_evenExtension_W11`,
  `Papers.arxiv_2110_02546.hasSum_fourierCoeffOn_mul`: `AddCircle` Fourier-coefficient formulas
  and Plancherel pairing on `[a, b]`.
* `Papers.arxiv_2110_02546.denom_diff_sum_bound`: denominator perturbation bound ``.
* `Papers.arxiv_2110_02546.a1Sum_sub_model_bound`,
  `Papers.arxiv_2110_02546.b1Sum_sub_model_bound`,
  `Papers.arxiv_2110_02546.double_denom_diff_sum_bound`: uniform reductions of `a₁`, `b₁`, and
  double-denominator series to unperturbed `(k (2m + k))⁻¹` denominators.

## Source correspondence

Corresponds to Section 3 (``, ``, ``, and the denominator
replacements preceding `Lemma \ref{L2}` and `Lemma \ref{L3}`) of
`makale.tex` (`arXiv:2110.02546`). See
`Papers/arxiv_2110_02546/README.md` (`## Formalization Notes`) for the partial-sum denominator
repair in `(e7)` and `(e9)`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set intervalIntegral
open scoped ComplexConjugate ENNReal FourierTransform InnerProductSpace Interval Real Topology

namespace Papers.arxiv_2110_02546

/-! ### 1. Complex Fourier Identities (``, ``) and `AddCircle` Helpers -/

section ComplexFourierIdentities

private lemma ii_unit {E : Type*} [NormedAddCommGroup E] {f : ℝ → E}
    (hf : IntegrableOn f (Ioo (0 : ℝ) 1) volume) : IntervalIntegrable f volume 0 1 :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr hf

private lemma ii_one_sub_unit {f : ℝ → ℝ} (hf : IntegrableOn f (Ioo (0 : ℝ) 1) volume) :
    IntervalIntegrable (fun x ↦ f (1 - x)) volume 0 1 := by
  simpa only [sub_zero, sub_self] using ((ii_unit hf).comp_sub_left 1).symm

private lemma integrableOn_evenPart {q : ℝ → ℝ}
    (hq : IntegrableOn q (Ioo (0 : ℝ) 1) volume) :
    IntegrableOn (evenPart q) (Ioo (0 : ℝ) 1) volume := by
  rw [← intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one,
    show evenPart q = fun x ↦ (q x + q (1 - x)) / 2 from funext (evenPart_apply q)]
  exact ((ii_unit hq).add (ii_one_sub_unit hq)).div_const 2

private lemma integrableOn_oddPart {q : ℝ → ℝ}
    (hq : IntegrableOn q (Ioo (0 : ℝ) 1) volume) :
    IntegrableOn (oddPart q) (Ioo (0 : ℝ) 1) volume := by
  rw [← intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one,
    show oddPart q = fun x ↦ (q x - q (1 - x)) / 2 from funext (oddPart_apply q)]
  exact ((ii_unit hq).sub (ii_one_sub_unit hq)).div_const 2

private lemma exp_neg_int_pi_mul (r : ℤ) (x : ℝ) :
    Complex.exp (-(((r : ℝ) * Real.pi * x : ℝ) : ℂ) * Complex.I) =
      (Real.cos ((r : ℝ) * Real.pi * x) : ℂ) -
        Complex.I * (Real.sin ((r : ℝ) * Real.pi * x) : ℂ) := by
  rw [show -(((r : ℝ) * Real.pi * x : ℝ) : ℂ) * Complex.I =
      ↑(-((r : ℝ) * Real.pi * x)) * Complex.I by push_cast; ring,
    Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin, Complex.ofReal_neg,
    Complex.cos_neg, Complex.sin_neg]
  ring

private lemma cos_int_mul_pi_one_sub (r : ℤ) (u : ℝ) :
    Real.cos ((r : ℝ) * Real.pi * (1 - u)) =
      (-1 : ℝ) ^ r * Real.cos ((r : ℝ) * Real.pi * u) := by
  rw [mul_sub, mul_one, Real.cos_sub, Real.cos_int_mul_pi, Real.sin_int_mul_pi, zero_mul,
    add_zero]

private lemma sin_int_mul_pi_one_sub (r : ℤ) (u : ℝ) :
    Real.sin ((r : ℝ) * Real.pi * (1 - u)) =
      -((-1 : ℝ) ^ r * Real.sin ((r : ℝ) * Real.pi * u)) := by
  rw [mul_sub, mul_one, Real.sin_sub, Real.sin_int_mul_pi, Real.cos_int_mul_pi, zero_mul,
    zero_sub]

private lemma zpow_neg_one_even (k : ℤ) : (-1 : ℝ) ^ (2 * k) = 1 := by
  rw [zpow_mul, show (-1 : ℝ) ^ (2 : ℤ) = 1 by norm_num, one_zpow]

private lemma zpow_neg_one_odd (k : ℤ) : (-1 : ℝ) ^ (2 * k + 1) = -1 := by
  rw [zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), zpow_neg_one_even, zpow_one, one_mul]

private lemma integral_evenPart_cos {q : ℝ → ℝ}
    (hq : IntegrableOn q (Ioo (0 : ℝ) 1) volume) (k : ℤ) :
    ∫ x in (0 : ℝ)..1, evenPart q x * Real.cos ((2 * k : ℝ) * Real.pi * x) =
      cosCoeff q (2 * k) := by
  have hc : Continuous fun x : ℝ ↦ Real.cos ((2 * k : ℝ) * Real.pi * x) := by fun_prop
  have hi1 := (ii_unit hq).mul_continuousOn hc.continuousOn
  have hi2 := (ii_one_sub_unit hq).mul_continuousOn hc.continuousOn
  have hsub : ∫ x in (0 : ℝ)..1, q (1 - x) * Real.cos ((2 * k : ℝ) * Real.pi * x) =
      cosCoeff q (2 * k) := by
    have hs := intervalIntegral.integral_comp_sub_left
      (fun u ↦ q (1 - u) * Real.cos ((2 * k : ℝ) * Real.pi * u)) (a := (0 : ℝ)) (b := 1) 1
    simp only [sub_zero, sub_self, sub_sub_cancel] at hs
    rw [← hs, cosCoeff_def]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    have hc1 := cos_int_mul_pi_one_sub (2 * k) u
    push_cast at hc1
    rw [hc1, zpow_neg_one_even, one_mul]; push_cast; rfl
  rw [show (fun x ↦ evenPart q x * Real.cos ((2 * k : ℝ) * Real.pi * x)) = fun x ↦
      (q x * Real.cos ((2 * k : ℝ) * Real.pi * x) +
        q (1 - x) * Real.cos ((2 * k : ℝ) * Real.pi * x)) / 2 from
      funext fun x ↦ by simp [evenPart_apply]; ring,
    intervalIntegral.integral_div, intervalIntegral.integral_add hi1 hi2,
    show ∫ x in (0 : ℝ)..1, q x * Real.cos ((2 * k : ℝ) * Real.pi * x) =
      cosCoeff q (2 * k) from by rw [cosCoeff_def]; push_cast; rfl,
    hsub]; ring

private lemma integral_evenPart_sin {q : ℝ → ℝ}
    (hq : IntegrableOn q (Ioo (0 : ℝ) 1) volume) (k : ℤ) :
    ∫ x in (0 : ℝ)..1, evenPart q x * Real.sin ((2 * k : ℝ) * Real.pi * x) = 0 := by
  have hs : Continuous fun x : ℝ ↦ Real.sin ((2 * k : ℝ) * Real.pi * x) := by fun_prop
  have hi1 := (ii_unit hq).mul_continuousOn hs.continuousOn
  have hi2 := (ii_one_sub_unit hq).mul_continuousOn hs.continuousOn
  have hsub : ∫ x in (0 : ℝ)..1, q (1 - x) * Real.sin ((2 * k : ℝ) * Real.pi * x) =
      -(∫ x in (0 : ℝ)..1, q x * Real.sin ((2 * k : ℝ) * Real.pi * x)) := by
    have hcomp := intervalIntegral.integral_comp_sub_left
      (fun u ↦ q (1 - u) * Real.sin ((2 * k : ℝ) * Real.pi * u)) (a := (0 : ℝ)) (b := 1) 1
    simp only [sub_zero, sub_self, sub_sub_cancel] at hcomp
    rw [← hcomp, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    have hs1 := sin_int_mul_pi_one_sub (2 * k) u
    push_cast at hs1
    rw [hs1, zpow_neg_one_even, one_mul]; ring
  rw [show (fun x ↦ evenPart q x * Real.sin ((2 * k : ℝ) * Real.pi * x)) = fun x ↦
      (q x * Real.sin ((2 * k : ℝ) * Real.pi * x) +
        q (1 - x) * Real.sin ((2 * k : ℝ) * Real.pi * x)) / 2 from
      funext fun x ↦ by simp [evenPart_apply]; ring,
    intervalIntegral.integral_div, intervalIntegral.integral_add hi1 hi2, hsub]; ring

private lemma integral_oddPart_cos {q : ℝ → ℝ}
    (hq : IntegrableOn q (Ioo (0 : ℝ) 1) volume) (k : ℤ) :
    ∫ x in (0 : ℝ)..1, oddPart q x * Real.cos (((2 * k + 1 : ℤ) : ℝ) * Real.pi * x) =
      cosCoeff q (2 * k + 1) := by
  have hc : Continuous fun x : ℝ ↦ Real.cos (((2 * k + 1 : ℤ) : ℝ) * Real.pi * x) := by
    fun_prop
  have hi1 := (ii_unit hq).mul_continuousOn hc.continuousOn
  have hi2 := (ii_one_sub_unit hq).mul_continuousOn hc.continuousOn
  have hsub : ∫ x in (0 : ℝ)..1,
      q (1 - x) * Real.cos (((2 * k + 1 : ℤ) : ℝ) * Real.pi * x) =
      -cosCoeff q (2 * k + 1) := by
    have hs := intervalIntegral.integral_comp_sub_left
      (fun u ↦ q (1 - u) * Real.cos (((2 * k + 1 : ℤ) : ℝ) * Real.pi * u))
      (a := (0 : ℝ)) (b := 1) 1
    simp only [sub_zero, sub_self, sub_sub_cancel] at hs
    rw [← hs, cosCoeff_def, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    rw [cos_int_mul_pi_one_sub (2 * k + 1) u, zpow_neg_one_odd]; ring
  rw [show (fun x ↦ oddPart q x * Real.cos (((2 * k + 1 : ℤ) : ℝ) * Real.pi * x)) = fun x ↦
      (q x * Real.cos (((2 * k + 1 : ℤ) : ℝ) * Real.pi * x) -
        q (1 - x) * Real.cos (((2 * k + 1 : ℤ) : ℝ) * Real.pi * x)) / 2 from
      funext fun x ↦ by simp [oddPart_apply]; ring,
    intervalIntegral.integral_div, intervalIntegral.integral_sub hi1 hi2, ← cosCoeff_def,
    hsub]; ring

private lemma integral_oddPart_sin {q : ℝ → ℝ}
    (hq : IntegrableOn q (Ioo (0 : ℝ) 1) volume) (k : ℤ) :
    ∫ x in (0 : ℝ)..1, oddPart q x * Real.sin (((2 * k + 1 : ℤ) : ℝ) * Real.pi * x) = 0 := by
  have hs : Continuous fun x : ℝ ↦ Real.sin (((2 * k + 1 : ℤ) : ℝ) * Real.pi * x) := by
    fun_prop
  have hi1 := (ii_unit hq).mul_continuousOn hs.continuousOn
  have hi2 := (ii_one_sub_unit hq).mul_continuousOn hs.continuousOn
  have hsub : ∫ x in (0 : ℝ)..1,
      q (1 - x) * Real.sin (((2 * k + 1 : ℤ) : ℝ) * Real.pi * x) =
      ∫ x in (0 : ℝ)..1, q x * Real.sin (((2 * k + 1 : ℤ) : ℝ) * Real.pi * x) := by
    have hcomp := intervalIntegral.integral_comp_sub_left
      (fun u ↦ q (1 - u) * Real.sin (((2 * k + 1 : ℤ) : ℝ) * Real.pi * u))
      (a := (0 : ℝ)) (b := 1) 1
    simp only [sub_zero, sub_self, sub_sub_cancel] at hcomp
    rw [← hcomp]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    rw [sin_int_mul_pi_one_sub (2 * k + 1) u, zpow_neg_one_odd]; ring
  rw [show (fun x ↦ oddPart q x * Real.sin (((2 * k + 1 : ℤ) : ℝ) * Real.pi * x)) = fun x ↦
      (q x * Real.sin (((2 * k + 1 : ℤ) : ℝ) * Real.pi * x) -
        q (1 - x) * Real.sin (((2 * k + 1 : ℤ) : ℝ) * Real.pi * x)) / 2 from
      funext fun x ↦ by simp [oddPart_apply]; ring,
    intervalIntegral.integral_div, intervalIntegral.integral_sub hi1 hi2, hsub, sub_self,
    zero_div]

private lemma ii_ofReal {f : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 1) :
    IntervalIntegrable (fun x ↦ (f x : ℂ)) volume 0 1 :=
  ⟨hf.1.ofReal, hf.2.ofReal⟩

/-- **Complex exponential formula for even Fourier cosine coefficients (``)**:
`c_{2k} = ∫₀¹ q̃(x) e^{-i (2k) π x} dx`. -/
theorem cosCoeff_even_eq_integral_evenPart_exp {q : ℝ → ℝ}
    (hq : IntegrableOn q (Set.Ioo (0 : ℝ) 1) MeasureTheory.volume) (k : ℤ) :
    (cosCoeff q (2 * k) : ℂ) =
      ∫ x in (0 : ℝ)..1,
        (evenPart q x : ℂ) * Complex.exp (-(((2 * k : ℤ) : ℝ) * Real.pi * x : ℂ) * Complex.I) := by
  have he := ii_unit (integrableOn_evenPart hq)
  have hc : Continuous fun x : ℝ ↦ Real.cos ((2 * k : ℝ) * Real.pi * x) := by fun_prop
  have hs : Continuous fun x : ℝ ↦ Real.sin ((2 * k : ℝ) * Real.pi * x) := by fun_prop
  have hi_c : IntervalIntegrable
      (fun x ↦ ((evenPart q x * Real.cos ((2 * k : ℝ) * Real.pi * x) : ℝ) : ℂ)) volume 0 1 :=
    ii_ofReal (he.mul_continuousOn hc.continuousOn)
  have hi_s : IntervalIntegrable
      (fun x ↦ Complex.I * ((evenPart q x * Real.sin ((2 * k : ℝ) * Real.pi * x) : ℝ) : ℂ))
      volume 0 1 :=
    (ii_ofReal (he.mul_continuousOn hs.continuousOn)).const_mul Complex.I
  have hpt : (fun x : ℝ ↦ (evenPart q x : ℂ) *
        Complex.exp (-(((2 * k : ℤ) : ℝ) * Real.pi * x : ℂ) * Complex.I)) =
      fun x : ℝ ↦ ((evenPart q x * Real.cos ((2 * k : ℝ) * Real.pi * x) : ℝ) : ℂ) -
        Complex.I * ((evenPart q x * Real.sin ((2 * k : ℝ) * Real.pi * x) : ℝ) : ℂ) := by
    ext x
    have hex := exp_neg_int_pi_mul (2 * k) x
    push_cast at hex ⊢
    rw [hex]; ring
  rw [hpt, intervalIntegral.integral_sub hi_c hi_s, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal,
    integral_evenPart_cos hq k, integral_evenPart_sin hq k]
  simp

/-- **Complex exponential formula for odd Fourier cosine coefficients (``)**:
`c_{2k+1} = ∫₀¹ q̂(x) e^{-i (2k+1) π x} dx`. -/
theorem cosCoeff_odd_eq_integral_oddPart_exp {q : ℝ → ℝ}
    (hq : IntegrableOn q (Set.Ioo (0 : ℝ) 1) MeasureTheory.volume) (k : ℤ) :
    (cosCoeff q (2 * k + 1) : ℂ) =
      ∫ x in (0 : ℝ)..1,
        (oddPart q x : ℂ) *
          Complex.exp (-(((2 * k + 1 : ℤ) : ℝ) * Real.pi * x : ℂ) * Complex.I) := by
  have ho := ii_unit (integrableOn_oddPart hq)
  have hc : Continuous fun x : ℝ ↦ Real.cos (((2 * k + 1 : ℤ) : ℝ) * Real.pi * x) := by
    fun_prop
  have hs : Continuous fun x : ℝ ↦ Real.sin (((2 * k + 1 : ℤ) : ℝ) * Real.pi * x) := by
    fun_prop
  have hi_c : IntervalIntegrable
      (fun x ↦ ((oddPart q x * Real.cos (((2 * k + 1 : ℤ) : ℝ) * Real.pi * x) : ℝ) : ℂ))
      volume 0 1 := ii_ofReal (ho.mul_continuousOn hc.continuousOn)
  have hi_s : IntervalIntegrable
      (fun x ↦ Complex.I *
        ((oddPart q x * Real.sin (((2 * k + 1 : ℤ) : ℝ) * Real.pi * x) : ℝ) : ℂ))
      volume 0 1 := (ii_ofReal (ho.mul_continuousOn hs.continuousOn)).const_mul Complex.I
  have hpt : (fun x : ℝ ↦ (oddPart q x : ℂ) *
        Complex.exp (-(((2 * k + 1 : ℤ) : ℝ) * Real.pi * x : ℂ) * Complex.I)) =
      fun x : ℝ ↦ ((oddPart q x * Real.cos (((2 * k + 1 : ℤ) : ℝ) * Real.pi * x) : ℝ) : ℂ) -
        Complex.I *
          ((oddPart q x * Real.sin (((2 * k + 1 : ℤ) : ℝ) * Real.pi * x) : ℝ) : ℂ) := by
    ext x
    have hex := exp_neg_int_pi_mul (2 * k + 1) x
    push_cast at hex ⊢
    rw [hex]; ring
  rw [hpt, intervalIntegral.integral_sub hi_c hi_s, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal,
    integral_oddPart_cos hq k, integral_oddPart_sin hq k]
  simp

/-- Fourier coefficient on `[0, 1]` of the even part `evenPart q` equals `c_{2k}`. -/
theorem fourierCoeffOn_evenPart {q : ℝ → ℝ}
    (hq : IntegrableOn q (Set.Ioo (0 : ℝ) 1) MeasureTheory.volume) (k : ℤ) :
    fourierCoeffOn zero_lt_one (fun x ↦ (evenPart q x : ℂ)) k = (cosCoeff q (2 * k) : ℂ) := by
  rw [fourierCoeffOn_eq_integral, sub_zero, div_one, one_smul,
    cosCoeff_even_eq_integral_evenPart_exp hq k]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  rw [fourier_coe_apply, smul_eq_mul]
  have hex : (2 : ℂ) * ↑Real.pi * Complex.I * ↑(-k) * ↑x / ↑(1 : ℝ) =
      -(((2 * k : ℤ) : ℝ) * Real.pi * x : ℂ) * Complex.I := by push_cast; ring
  rw [hex, mul_comm]

/-- Fourier coefficient on `[0, 1]` of `exp(-i π x) * oddPart q x` equals `c_{2k+1}`. -/
theorem fourierCoeffOn_oddPart_shift {q : ℝ → ℝ}
    (hq : IntegrableOn q (Set.Ioo (0 : ℝ) 1) MeasureTheory.volume) (k : ℤ) :
    fourierCoeffOn zero_lt_one
        (fun x ↦ Complex.exp (-((Real.pi * x : ℝ) : ℂ) * Complex.I) * (oddPart q x : ℂ)) k =
      (cosCoeff q (2 * k + 1) : ℂ) := by
  rw [fourierCoeffOn_eq_integral, sub_zero, div_one, one_smul,
    cosCoeff_odd_eq_integral_oddPart_exp hq k]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  rw [fourier_coe_apply, smul_eq_mul,
    show (2 : ℂ) * ↑Real.pi * Complex.I * ↑(-k) * ↑x / ↑(1 : ℝ) =
      -(((2 * k : ℝ) * Real.pi * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
    ← mul_assoc, ← Complex.exp_add, mul_comm _ (oddPart q x : ℂ)]
  congr 2; push_cast; ring

/-- Fourier coefficient on `[-1, 1]` of the even extension `funW11 q |x|` equals `c_k`. -/
theorem fourierCoeffOn_evenExtension_W11 (q : W11Unit) (k : ℤ) :
    fourierCoeffOn (by norm_num : (-1 : ℝ) < 1) (fun x : ℝ ↦ (funW11 q |x| : ℂ)) k =
      (cosCoeff (funW11 q) k : ℂ) := by
  have hint := ii_ofReal (ii_unit (integrableOn_funW11 q))
  have h1 : IntervalIntegrable
      (fun x ↦ (funW11 q x : ℂ) * Complex.exp (((k : ℝ) * Real.pi * x : ℝ) * Complex.I))
      volume 0 1 := hint.mul_continuousOn (by fun_prop)
  have h2 : IntervalIntegrable
      (fun x ↦ (funW11 q x : ℂ) * Complex.exp (-(((k : ℝ) * Real.pi * x : ℝ) : ℂ) * Complex.I))
      volume 0 1 := hint.mul_continuousOn (by fun_prop)
  let F : ℝ → ℂ := fun x ↦ if x ≤ 0 then
      (funW11 q (-x) : ℂ) * Complex.exp (((k : ℝ) * Real.pi * (-x) : ℝ) * Complex.I)
    else (funW11 q x : ℂ) * Complex.exp (-(((k : ℝ) * Real.pi * x : ℝ) : ℂ) * Complex.I)
  have heq : (fun x : ℝ ↦ fourier (-k) (x : AddCircle (1 - (-1 : ℝ))) •
        (funW11 q |x| : ℂ)) = F := by
    ext x; rw [fourier_coe_apply, smul_eq_mul,
      show (2 : ℂ) * ↑Real.pi * Complex.I * ↑(-k) * ↑x / ↑(1 - (-1 : ℝ)) =
        -(((k : ℝ) * Real.pi * x : ℝ) : ℂ) * Complex.I by push_cast; ring]
    dsimp only [F]
    split_ifs with hx
    · rw [abs_of_nonpos hx, mul_comm]; congr 2; push_cast; ring
    · rw [abs_of_pos (not_le.mp hx), mul_comm]
  have hsplit : ∫ x in (-1 : ℝ)..1,
      fourier (-k) (x : AddCircle (1 - (-1 : ℝ))) • (funW11 q |x| : ℂ) =
      ∫ x in (0 : ℝ)..1,
        ((funW11 q x : ℂ) * Complex.exp (((k : ℝ) * Real.pi * x : ℝ) * Complex.I) +
          (funW11 q x : ℂ) *
            Complex.exp (-(((k : ℝ) * Real.pi * x : ℝ) : ℂ) * Complex.I)) := by
    have hiL : IntervalIntegrable F volume (-1) 0 := by
      refine (by simpa using (h1.comp_sub_left 0).symm :
        IntervalIntegrable (fun x ↦ (funW11 q (-x) : ℂ) *
          Complex.exp (((k : ℝ) * Real.pi * (-x) : ℝ) * Complex.I)) volume (-1) 0).congr_ae ?_
      rw [uIoc_of_le (by norm_num)]
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      simp [F, hx.2]
    have hiR : IntervalIntegrable F volume 0 1 := by
      refine h2.congr_ae ?_
      rw [uIoc_of_le zero_le_one]
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      simp [F, not_le.mpr hx.1]
    rw [heq, ← intervalIntegral.integral_add_adjacent_intervals hiL hiR]
    have hL : ∫ x in (-1 : ℝ)..0, F x = ∫ y in (0 : ℝ)..1,
        (funW11 q y : ℂ) * Complex.exp (((k : ℝ) * Real.pi * y : ℝ) * Complex.I) := by
      rw [intervalIntegral.integral_congr_ae (by
        rw [uIoc_of_le (by norm_num)]
        exact ae_of_all _ fun x hx ↦ ite_eq_left_iff.mpr fun h ↦ absurd hx.2 h)]
      simpa only [neg_zero, neg_neg] using intervalIntegral.integral_comp_neg
        (a := (-1 : ℝ)) (b := 0)
        (fun y ↦ (funW11 q y : ℂ) * Complex.exp (((k : ℝ) * Real.pi * y : ℝ) * Complex.I))
    have hR : ∫ x in (0 : ℝ)..1, F x = ∫ x in (0 : ℝ)..1,
        (funW11 q x : ℂ) * Complex.exp (-(((k : ℝ) * Real.pi * x : ℝ) : ℂ) * Complex.I) :=
      intervalIntegral.integral_congr_ae (by
        rw [uIoc_of_le zero_le_one]
        exact ae_of_all _ fun x hx ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hx.1))
    rw [hL, hR, ← intervalIntegral.integral_add h1 h2]
  rw [fourierCoeffOn_eq_integral, hsplit, real_smul, one_div]
  have hcos : (fun x : ℝ ↦
      (funW11 q x : ℂ) * Complex.exp (((k : ℝ) * Real.pi * x : ℝ) * Complex.I) +
        (funW11 q x : ℂ) * Complex.exp (-(((k : ℝ) * Real.pi * x : ℝ) : ℂ) * Complex.I)) =
      fun x : ℝ ↦ (2 : ℂ) * ((funW11 q x * Real.cos ((k : ℝ) * Real.pi * x) : ℝ) : ℂ) := by
    ext x
    have hc : Complex.exp (((k : ℝ) * Real.pi * x : ℝ) * Complex.I) +
        Complex.exp (-(((k : ℝ) * Real.pi * x : ℝ) : ℂ) * Complex.I) =
        (2 : ℂ) * (Real.cos ((k : ℝ) * Real.pi * x) : ℂ) := by
      rw [Complex.ofReal_cos, Complex.cos]; push_cast; ring
    rw [← mul_add, hc]; push_cast; ring
  rw [hcos, intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal, cosCoeff_def]
  norm_num; ring

/-- Parseval pairing on `[a, b]` for `AddCircle (b - a)` Fourier coefficients. -/
theorem hasSum_fourierCoeffOn_mul {a b : ℝ} (hab : a < b) {f g : ℝ → ℂ}
    (hf : MemLp f 2 (MeasureTheory.volume.restrict (Set.Ioc a b)))
    (hg : MemLp g 2 (MeasureTheory.volume.restrict (Set.Ioc a b))) :
    HasSum (fun r : ℤ ↦ star (fourierCoeffOn hab f r) * fourierCoeffOn hab g r)
      (((b - a)⁻¹ : ℂ) * ∫ x in a..b, star (f x) * g x) := by
  have hT : Fact (0 < b - a) := ⟨sub_pos.mpr hab⟩
  have hf_l : MemLp (AddCircle.liftIoc (b - a) a f) 2 AddCircle.haarAddCircle := by
    have hf' := hf; rw [← add_sub_cancel a b] at hf'; exact hf'.memLp_liftIoc.haarAddCircle
  have hg_l : MemLp (AddCircle.liftIoc (b - a) a g) 2 AddCircle.haarAddCircle := by
    have hg' := hg; rw [← add_sub_cancel a b] at hg'; exact hg'.memLp_liftIoc.haarAddCircle
  let F := hf_l.toLp (AddCircle.liftIoc (b - a) a f)
  let G := hg_l.toLp (AddCircle.liftIoc (b - a) a g)
  have hbas := (fourierBasis (T := b - a)).hasSum_inner_mul_inner F G
  have hcoeff_f : ∀ r : ℤ,
      ⟪F, fourierBasis r⟫_ℂ = star (fourierCoeffOn hab f r) := fun r ↦ by
    rw [← inner_conj_symm, ← (fourierBasis (T := b - a)).repr_apply_apply F r,
      fourierBasis_repr, fourierCoeff_congr_ae hf_l.coeFn_toLp]
    have hfc := fourierCoeff_liftIoc_eq (T := b - a) (a := a) f r
    rw [starRingEnd_apply]
    simpa only [add_sub_cancel a b] using congrArg star hfc
  have hcoeff_g : ∀ r : ℤ, ⟪fourierBasis r, G⟫_ℂ = fourierCoeffOn hab g r := fun r ↦ by
    rw [← (fourierBasis (T := b - a)).repr_apply_apply G r, fourierBasis_repr,
      fourierCoeff_congr_ae hg_l.coeFn_toLp]
    have hgc := fourierCoeff_liftIoc_eq (T := b - a) (a := a) g r
    simpa only [add_sub_cancel a b] using hgc
  have hinner_eq : ⟪F, G⟫_ℂ = ((b - a)⁻¹ : ℂ) * ∫ x in a..b, star (f x) * g x := by
    rw [MeasureTheory.L2.inner_def]
    have hint1 : ∫ t : AddCircle (b - a), ⟪F t, G t⟫_ℂ ∂AddCircle.haarAddCircle =
        ∫ t : AddCircle (b - a),
          star (AddCircle.liftIoc (b - a) a f t) * AddCircle.liftIoc (b - a) a g t
          ∂AddCircle.haarAddCircle := by
      refine integral_congr_ae ?_
      filter_upwards [hf_l.coeFn_toLp, hg_l.coeFn_toLp] with t htf htg
      rw [htf, htg, RCLike.inner_apply, starRingEnd_apply, mul_comm]
    rw [hint1, AddCircle.integral_haarAddCircle, real_smul, Complex.ofReal_inv]
    congr 1
    · push_cast; rfl
    · have hlift : (fun t : AddCircle (b - a) ↦
          star (AddCircle.liftIoc (b - a) a f t) * AddCircle.liftIoc (b - a) a g t) =
          AddCircle.liftIoc (b - a) a (fun x ↦ star (f x) * g x) := funext fun _ ↦ rfl
      change ∫ t : AddCircle (b - a),
        star (AddCircle.liftIoc (b - a) a f t) * AddCircle.liftIoc (b - a) a g t = _
      rw [hlift, AddCircle.integral_liftIoc_eq_intervalIntegral, add_sub_cancel a b]
  rw [hinner_eq] at hbas
  exact hbas.congr_fun fun r ↦ by rw [hcoeff_f r, hcoeff_g r]

/-- Continuous functions on `[a, b]` lie in `L²(a, b]`. -/
theorem memLp_two_of_continuousOn_Icc {a b : ℝ} (_hab : a ≤ b) {f : ℝ → ℂ}
    (hf : ContinuousOn f (Set.Icc a b)) :
    MemLp f 2 (MeasureTheory.volume.restrict (Set.Ioc a b)) := by
  have : IsFiniteMeasure (volume.restrict (Ioc a b)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf.norm
  exact MemLp.of_bound ((hf.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
    (max M 0) (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx ↦
      ((Real.norm_of_nonneg (norm_nonneg (f x))).symm.trans_le
        (hM x (Ioc_subset_Icc_self hx))).trans (le_max_left M 0))

end ComplexFourierIdentities

/-! ### 2. Denominator Perturbation Estimates (``) -/

section DenominatorPerturbation

private def invProdM (m : ℕ) (m₁ : ℤ) : ℝ :=
  if m₁ = 0 ∨ m₁ = -2 * (m : ℤ) then 0 else |(m₁ : ℝ) * (2 * (m : ℝ) + m₁)|⁻¹

private lemma invProdM_nonneg (m : ℕ) (m₁ : ℤ) : 0 ≤ invProdM m m₁ := by
  dsimp [invProdM]; split_ifs <;> positivity

private lemma invProdM_summable_bound :
    ∃ C ≥ 0, ∀ m : ℕ, 2 ≤ m →
      Summable (invProdM m) ∧
      (∑' m₁ : ℤ, invProdM m m₁) ≤ C * (Real.log (m : ℝ) / (m : ℝ)) :=
  sum_inv_mul_two_add_bound

private lemma inv_sq_int_summable :
    Summable (fun k : ℤ ↦ if k = 0 then (0 : ℝ) else ((k : ℝ) ^ 2)⁻¹) := by
  refine (Real.summable_one_div_int_pow.mpr one_lt_two).congr fun k ↦ ?_
  by_cases hk : k = 0 <;> simp [hk, one_div]

private lemma invProdM_sq_tsum_le :
    ∃ C ≥ 0, ∀ m : ℕ, 1 ≤ m →
      Summable (fun k : ℤ ↦ invProdM m k ^ 2) ∧
      (∑' k : ℤ, invProdM m k ^ 2) ≤ C / (m : ℝ) ^ 2 := by
  let s₀ : ℤ → ℝ := fun k ↦ if k = 0 then 0 else ((k : ℝ) ^ 2)⁻¹
  have hs₀_sum : Summable s₀ := inv_sq_int_summable
  have hs₀_nn : ∀ k : ℤ, 0 ≤ s₀ k := fun k ↦ by dsimp [s₀]; split_ifs <;> positivity
  let S : ℝ := ∑' k : ℤ, s₀ k
  have hS_nn : 0 ≤ S := tsum_nonneg hs₀_nn
  refine ⟨S, hS_nn, fun m hm ↦ ?_⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  let s₁ : ℤ → ℝ := fun k ↦ s₀ (2 * (m : ℤ) + k)
  have hs₁_sum : Summable s₁ := (Equiv.addLeft (2 * (m : ℤ))).summable_iff.mpr hs₀_sum
  have hs₁_tsum : ∑' k : ℤ, s₁ k = S := (Equiv.addLeft (2 * (m : ℤ))).tsum_eq s₀
  have hpt : ∀ k : ℤ, invProdM m k ^ 2 ≤ (1 / (2 * (m : ℝ) ^ 2)) * (s₀ k + s₁ k) := fun k ↦ by
    dsimp [invProdM]
    split_ifs with h0
    · rw [zero_pow two_ne_zero]; exact mul_nonneg (by positivity) (add_nonneg (hs₀_nn k)
        (hs₀_nn _))
    · push Not at h0
      have hk_ne : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr h0.1
      have hk2_ne : 2 * (m : ℝ) + k ≠ 0 := by exact_mod_cast (by omega : 2 * (m : ℤ) + k ≠ 0)
      have hs₀_k : s₀ k = ((k : ℝ) ^ 2)⁻¹ := by simp [s₀, h0.1]
      have hs₁_k : s₁ k = ((2 * (m : ℝ) + k) ^ 2)⁻¹ := by
        have hne : 2 * (m : ℤ) + k ≠ 0 := by omega
        simp only [s₁, s₀, ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]
        push_cast; rfl
      rw [hs₀_k, hs₁_k, inv_pow, sq_abs]
      have hdiff : (k : ℝ)⁻¹ - (2 * (m : ℝ) + k)⁻¹ =
          (2 * (m : ℝ)) / ((k : ℝ) * (2 * (m : ℝ) + k)) := by
        field_simp [hk_ne, hk2_ne]; ring
      have hid : ((k : ℝ)⁻¹ - (2 * (m : ℝ) + k)⁻¹) ^ 2 +
          ((k : ℝ)⁻¹ + (2 * (m : ℝ) + k)⁻¹) ^ 2 =
          2 * (((k : ℝ) ^ 2)⁻¹ + ((2 * (m : ℝ) + k) ^ 2)⁻¹) := by
        field_simp [hk_ne, hk2_ne]; ring
      have hsq : (2 * (m : ℝ) / ((k : ℝ) * (2 * (m : ℝ) + k))) ^ 2 ≤
          2 * (((k : ℝ) ^ 2)⁻¹ + ((2 * (m : ℝ) + k) ^ 2)⁻¹) := by
        rw [← hdiff]
        linarith [sq_nonneg ((k : ℝ)⁻¹ + (2 * (m : ℝ) + k)⁻¹), hid]
      rw [div_pow, mul_pow] at hsq
      have hm2_pos : 0 < 4 * (m : ℝ) ^ 2 := by positivity
      have hscaled := mul_le_mul_of_nonneg_left hsq (inv_nonneg.mpr hm2_pos.le)
      refine le_of_eq_of_le ?_ (hscaled.trans_eq ?_)
      · field_simp [hm_pos.ne']; norm_num
      · ring
  have hsum : Summable (fun k : ℤ ↦ invProdM m k ^ 2) :=
    Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hpt ((hs₀_sum.add hs₁_sum).mul_left _)
  refine ⟨hsum, (hsum.tsum_le_tsum hpt ((hs₀_sum.add hs₁_sum).mul_left _)).trans_eq ?_⟩
  rw [tsum_mul_left, hs₀_sum.tsum_add hs₁_sum, hs₁_tsum]; ring

/-- **Denominator perturbation bound (``)**: for `q ∈ L¹(0, 1)` and sufficiently large
`m`, replacing `(λ_m - ((m + m₁)π)²)⁻¹` by `((mπ)² - ((m + m₁)π)²)⁻¹` over `m₁ ≠ 0, -2m`
introduces an `ℓ¹` error bounded by `C |λ_m - (mπ)²| / m² = o(m⁻²)`. -/
theorem denom_diff_sum_bound {q : ℝ → ℝ}
    (hq : IntegrableOn q (Set.Ioo (0 : ℝ) 1) MeasureTheory.volume) :
    ∃ m₀ : ℕ, ∃ C ≥ 0, 2 ≤ m₀ ∧ ∀ {m : ℕ} {lam : ℝ} {u u' : ℝ → ℝ}, m₀ ≤ m →
      IsNormalizedDirichletEigenpair q lam u u' m →
      Summable (fun m₁ : ℤ ↦ if m₁ = 0 ∨ m₁ = -2 * (m : ℤ) then 0 else
        |(lam - (((m : ℤ) + m₁ : ℝ) * Real.pi) ^ 2)⁻¹ -
          (((m : ℝ) * Real.pi) ^ 2 - (((m : ℤ) + m₁ : ℝ) * Real.pi) ^ 2)⁻¹|) ∧
      (∑' m₁ : ℤ, if m₁ = 0 ∨ m₁ = -2 * (m : ℤ) then 0 else
        |(lam - (((m : ℤ) + m₁ : ℝ) * Real.pi) ^ 2)⁻¹ -
          (((m : ℝ) * Real.pi) ^ 2 - (((m : ℤ) + m₁ : ℝ) * Real.pi) ^ 2)⁻¹|) ≤
        C * |lam - ((m : ℝ) * Real.pi) ^ 2| / (m : ℝ) ^ 2 := by
  obtain ⟨m₁_as, _, _, _, hm₁_sep, hasymp⟩ := dirichlet_eigenpair_asymptotics hq
  obtain ⟨C_sq, hCsq_nn, hsq⟩ := invProdM_sq_tsum_le
  refine ⟨max 2 m₁_as, (2 / Real.pi ^ 4) * C_sq, by positivity, le_max_left _ _,
    fun {m lam u u'} hmm hn ↦ ?_⟩
  have hm2 : 2 ≤ m := (le_max_left 2 m₁_as).trans hmm
  have hm1 : 1 ≤ m := by omega
  have hm_as : m₁_as ≤ m := (le_max_right 2 m₁_as).trans hmm
  obtain ⟨hlam, -⟩ := hasymp hm_as hn
  have hm_sep : 2 * (3 * Real.pi * (∫ x in Ioo (0 : ℝ) 1, |q x|) + 1) ≤ (m : ℝ) * Real.pi ^ 2 :=
    hm₁_sep.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hm_as) (sq_nonneg _))
  obtain ⟨hsq_sum, hsq_le⟩ := hsq m hm1
  let diffTerm : ℤ → ℝ := fun m₁ ↦ if m₁ = 0 ∨ m₁ = -2 * (m : ℤ) then 0 else
    |(lam - (((m : ℤ) + m₁ : ℝ) * Real.pi) ^ 2)⁻¹ -
      (((m : ℝ) * Real.pi) ^ 2 - (((m : ℤ) + m₁ : ℝ) * Real.pi) ^ 2)⁻¹|
  have hpt : ∀ m₁ : ℤ,
      diffTerm m₁ ≤ ((2 / Real.pi ^ 4) * |lam - ((m : ℝ) * Real.pi) ^ 2|) * invProdM m m₁ ^ 2 :=
    fun m₁ ↦ by
      dsimp [diffTerm]
      split_ifs with hb
      · exact mul_nonneg (by positivity) (sq_nonneg _)
      · push Not at hb
        have hdl := dirichlet_denominator_lower_bound hlam hm_sep (k := (m : ℤ) + m₁)
          (by omega) (by omega)
        rw [show (((m : ℤ) + m₁ : ℤ) : ℝ) = (m : ℝ) + m₁ from by push_cast; rfl] at hdl
        rw [show ((m : ℝ) - ((m : ℝ) + m₁)) * ((m : ℝ) + ((m : ℝ) + m₁)) =
          -((m₁ : ℝ) * (2 * (m : ℝ) + m₁)) by ring, abs_neg] at hdl
        have h2mk : (2 * (m : ℤ) + m₁ : ℤ) ≠ 0 := by omega
        have hprod_pos : 0 < |(m₁ : ℝ) * (2 * (m : ℝ) + m₁)| :=
          abs_pos.mpr (mul_ne_zero (Int.cast_ne_zero.mpr hb.1) (by exact_mod_cast h2mk))
        have hlb_pos : 0 < |(m₁ : ℝ) * (2 * (m : ℝ) + m₁)| * Real.pi ^ 2 / 2 := by positivity
        have hdl' : |(m₁ : ℝ) * (2 * (m : ℝ) + m₁)| * Real.pi ^ 2 / 2 ≤
            |lam - (((m : ℤ) + m₁ : ℝ) * Real.pi) ^ 2| := by
          simpa only [Int.cast_add, Int.cast_natCast] using hdl
        have hD1_pos : 0 < |lam - (((m : ℤ) + m₁ : ℝ) * Real.pi) ^ 2| := lt_of_lt_of_le hlb_pos hdl'
        have hD0_eq : ((m : ℝ) * Real.pi) ^ 2 - (((m : ℤ) + m₁ : ℝ) * Real.pi) ^ 2 =
            -((m₁ : ℝ) * (2 * (m : ℝ) + m₁)) * Real.pi ^ 2 := by push_cast; ring
        have hD0_pos : 0 < |((m : ℝ) * Real.pi) ^ 2 - (((m : ℤ) + m₁ : ℝ) * Real.pi) ^ 2| := by
          rw [hD0_eq, abs_mul, abs_neg, abs_of_nonneg (sq_nonneg Real.pi)]; positivity
        have hD1_ne : lam - (((m : ℤ) + m₁ : ℝ) * Real.pi) ^ 2 ≠ 0 := abs_pos.mp hD1_pos
        have hD0_ne : ((m : ℝ) * Real.pi) ^ 2 - (((m : ℤ) + m₁ : ℝ) * Real.pi) ^ 2 ≠ 0 :=
          abs_pos.mp hD0_pos
        have hinv1 : |lam - (((m : ℤ) + m₁ : ℝ) * Real.pi) ^ 2|⁻¹ ≤
            (2 / Real.pi ^ 2) * invProdM m m₁ := by
          dsimp [invProdM]
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_or.mpr ⟨hb.1, hb.2⟩)]
          refine (inv_anti₀ hlb_pos hdl').trans_eq ?_
          field_simp [Real.pi_ne_zero, hprod_pos.ne']
        have hinv0 : |((m : ℝ) * Real.pi) ^ 2 - (((m : ℤ) + m₁ : ℝ) * Real.pi) ^ 2|⁻¹ =
            (1 / Real.pi ^ 2) * invProdM m m₁ := by
          dsimp [invProdM]
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_or.mpr ⟨hb.1, hb.2⟩),
            hD0_eq, abs_mul, abs_neg, abs_of_nonneg (sq_nonneg Real.pi)]
          field_simp [Real.pi_ne_zero, hprod_pos.ne']
        have hsub_gen : ∀ {x y : ℝ}, x ≠ 0 → y ≠ 0 → x⁻¹ - y⁻¹ = (y - x) * (x⁻¹ * y⁻¹) :=
          fun {x y} hx hy ↦ by field_simp [hx, hy]
        have hsub_inv : (lam - (((m : ℤ) + m₁ : ℝ) * Real.pi) ^ 2)⁻¹ -
            (((m : ℝ) * Real.pi) ^ 2 - (((m : ℤ) + m₁ : ℝ) * Real.pi) ^ 2)⁻¹ =
            -(lam - ((m : ℝ) * Real.pi) ^ 2) *
              ((lam - (((m : ℤ) + m₁ : ℝ) * Real.pi) ^ 2)⁻¹ *
                (((m : ℝ) * Real.pi) ^ 2 - (((m : ℤ) + m₁ : ℝ) * Real.pi) ^ 2)⁻¹) := by
          rw [hsub_gen hD1_ne hD0_ne]; ring_nf
        rw [hsub_inv, abs_mul, abs_mul, abs_neg, abs_inv, abs_inv]
        have hmul_inv : |lam - (((m : ℤ) + m₁ : ℝ) * Real.pi) ^ 2|⁻¹ *
              |((m : ℝ) * Real.pi) ^ 2 - (((m : ℤ) + m₁ : ℝ) * Real.pi) ^ 2|⁻¹ ≤
            ((2 / Real.pi ^ 2) * invProdM m m₁) * ((1 / Real.pi ^ 2) * invProdM m m₁) :=
          mul_le_mul hinv1 hinv0.le (inv_nonneg.mpr (abs_nonneg _))
            (mul_nonneg (by positivity) (invProdM_nonneg m m₁))
        calc |lam - ((m : ℝ) * Real.pi) ^ 2| *
              (|lam - (((m : ℤ) + m₁ : ℝ) * Real.pi) ^ 2|⁻¹ *
                |((m : ℝ) * Real.pi) ^ 2 - (((m : ℤ) + m₁ : ℝ) * Real.pi) ^ 2|⁻¹)
            ≤ |lam - ((m : ℝ) * Real.pi) ^ 2| *
                (((2 / Real.pi ^ 2) * invProdM m m₁) * ((1 / Real.pi ^ 2) * invProdM m m₁)) :=
              mul_le_mul_of_nonneg_left hmul_inv
                (abs_nonneg (lam - ((m : ℝ) * Real.pi) ^ 2))
          _ = ((2 / Real.pi ^ 4) * |lam - ((m : ℝ) * Real.pi) ^ 2|) * invProdM m m₁ ^ 2 := by
              ring
  have hsum : Summable diffTerm :=
    Summable.of_nonneg_of_le (fun _ ↦ by dsimp [diffTerm]; split_ifs <;> positivity) hpt
      (hsq_sum.mul_left _)
  refine ⟨hsum, (hsum.tsum_le_tsum hpt (hsq_sum.mul_left _)).trans ?_⟩
  rw [tsum_mul_left]
  refine (mul_le_mul_of_nonneg_left hsq_le (by positivity)).trans_eq (by ring)

/-- Uniform smallness of `|λ_m - (m π)²|` for `c₀ = 0`. -/
theorem tendsto_eigen_sub_pi_sq_uniform {q : ℝ → ℝ}
    (hq : IntegrableOn q (Set.Ioo (0 : ℝ) 1) MeasureTheory.volume) (hc0 : cosCoeff q 0 = 0) :
    ∀ ε > 0, ∃ m₀ : ℕ, 2 ≤ m₀ ∧ ∀ {m : ℕ} {lam : ℝ} {u u' : ℝ → ℝ}, m₀ ≤ m →
      IsNormalizedDirichletEigenpair q lam u u' m →
      |lam - ((m : ℝ) * Real.pi) ^ 2| ≤ ε := by
  intro ε hε
  obtain ⟨m₁, C, hC_nn, hm₁_2, hasymp⟩ := eigval_first_order_asymptotic hq
  have hrl := (tendsto_integral_mul_cos_pi_atTop hq).comp
    (tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun _ ha ↦ by omega⟩ :
      Tendsto (fun m : ℕ ↦ 2 * m) atTop atTop)
  rw [Metric.tendsto_atTop] at hrl
  obtain ⟨N₁, hN₁⟩ := hrl (ε / 2) (half_pos hε)
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt ((4 * C / ε + 1) ^ 2)
  refine ⟨max m₁ (max N₁ (max N₂ 1)), le_trans hm₁_2 (le_max_left _ _),
    fun {m lam u u'} hmm hn ↦ ?_⟩
  have hm_m1 : m₁ ≤ m := (le_max_left _ _).trans hmm
  have hm_N1 : N₁ ≤ m := ((le_max_left _ _).trans (le_max_right _ _)).trans hmm
  have hm_N2 : N₂ ≤ m :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hmm
  have hm_1 : 1 ≤ m :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hmm
  have hbd := hasymp hm_m1 hn
  rw [hc0, add_zero] at hbd
  have hc2m : |cosCoeff q (2 * m)| < ε / 2 := by
    have h1 := hN₁ m hm_N1
    simpa [Function.comp_def, cosCoeff_def, Real.dist_eq] using h1
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_1
  have hsq_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
  have hlog_ub : Real.log (m : ℝ) ≤ 2 * Real.sqrt (m : ℝ) := by
    have hpow := Real.log_pow (Real.sqrt (m : ℝ)) 2
    rw [Real.sq_sqrt hm_pos.le] at hpow
    linarith [Real.log_le_sub_one_of_pos hsq_pos, show Real.log (m : ℝ) =
      2 * Real.log (Real.sqrt (m : ℝ)) by simpa using hpow]
  have hdiv_ub : Real.log (m : ℝ) / (m : ℝ) ≤ 2 / Real.sqrt (m : ℝ) := by
    rw [div_le_div_iff₀ hm_pos hsq_pos]
    calc Real.log (m : ℝ) * Real.sqrt (m : ℝ)
        ≤ (2 * Real.sqrt (m : ℝ)) * Real.sqrt (m : ℝ) :=
          mul_le_mul_of_nonneg_right hlog_ub hsq_pos.le
      _ = 2 * (m : ℝ) := by rw [mul_assoc, ← sq, Real.sq_sqrt hm_pos.le]
  have hsqrt_gt : 4 * C / ε + 1 < Real.sqrt (m : ℝ) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 4 * C / ε + 1)]
    exact Real.sqrt_lt_sqrt (by positivity) (hN₂.trans_le (by exact_mod_cast hm_N2))
  have hClog : C * (Real.log (m : ℝ) / (m : ℝ)) ≤ ε / 2 := by
    have h1 : 4 * C ≤ ε * Real.sqrt (m : ℝ) := by
      have := (div_lt_iff₀ hε).mp (lt_trans (by linarith : 4 * C / ε < 4 * C / ε + 1) hsqrt_gt)
      linarith
    have h2 : C * (2 / Real.sqrt (m : ℝ)) ≤ ε / 2 := by
      rw [show C * (2 / Real.sqrt (m : ℝ)) = (2 * C) / Real.sqrt (m : ℝ) by ring,
        div_le_div_iff₀ hsq_pos two_pos]
      linarith
    exact (mul_le_mul_of_nonneg_left hdiv_ub hC_nn).trans h2
  have htri := abs_add_le (lam - ((m : ℝ) * Real.pi) ^ 2 + cosCoeff q (2 * m))
    (-cosCoeff q (2 * m))
  rw [add_neg_cancel_right, abs_neg,
    show lam - ((m : ℝ) * Real.pi) ^ 2 + cosCoeff q (2 * m) =
      lam - (((m : ℝ) * Real.pi) ^ 2 - cosCoeff q (2 * m)) by ring] at htri
  linarith [htri, hbd, hc2m, hClog]

private lemma denom_inv_as_model {m : ℕ} {k : ℤ} (hk1 : k ≠ 0) (hk2 : k ≠ -2 * (m : ℤ)) :
    (((m : ℝ) * Real.pi) ^ 2 - (((m : ℤ) + k : ℝ) * Real.pi) ^ 2)⁻¹ =
      (1 / Real.pi ^ 2) / (-((k : ℝ) * (2 * (m : ℝ) + k))) := by
  have hk_ne : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk1
  have hk2_ne : 2 * (m : ℝ) + k ≠ 0 := by exact_mod_cast (by omega : 2 * (m : ℤ) + k ≠ 0)
  rw [show ((m : ℝ) * Real.pi) ^ 2 - (((m : ℤ) + k : ℝ) * Real.pi) ^ 2 =
    -((k : ℝ) * (2 * (m : ℝ) + k)) * Real.pi ^ 2 by push_cast; ring]
  field_simp [Real.pi_ne_zero, hk_ne, hk2_ne]

/-- Uniform `o(m⁻²)` replacement of `a1Sum` by unperturbed denominators. -/
theorem a1Sum_sub_model_bound {q : ℝ → ℝ}
    (hq : IntegrableOn q (Set.Ioo (0 : ℝ) 1) MeasureTheory.volume) (hc0 : cosCoeff q 0 = 0) :
    ∀ ε > 0, ∃ m₀ : ℕ, 2 ≤ m₀ ∧ ∀ {m : ℕ} {lam : ℝ} {u u' : ℝ → ℝ}, m₀ ≤ m →
      IsNormalizedDirichletEigenpair q lam u u' m →
      |a1Sum q m lam - (1 / Real.pi ^ 2) * ∑' m₁ : ℤ,
        (if m₁ = 0 ∨ m₁ = -2 * (m : ℤ) then 0
         else (cosCoeff q m₁ * cosCoeff q m₁) / (-((m₁ : ℝ) * (2 * (m : ℝ) + m₁))))| ≤
        ε / (m : ℝ) ^ 2 := by
  set M : ℝ := ∫ x in Ioo (0 : ℝ) 1, |q x|
  have hM_nn : 0 ≤ M := integral_nonneg fun _ ↦ abs_nonneg _
  have hcos_bd : ∀ r : ℤ, |cosCoeff q r| ≤ M := fun r ↦ by
    rw [cosCoeff_def, ← Real.norm_eq_abs]
    have hi := ii_unit hq
    refine (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans ?_
    have hm := intervalIntegral.integral_mono_on zero_le_one
      (hi.mul_continuousOn (by fun_prop : Continuous fun x ↦ Real.cos ((r : ℝ) * Real.pi * x)
        ).continuousOn).norm hi.norm fun x _ ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
    refine hm.trans_eq ?_
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    simp [M, Real.norm_eq_abs]
  intro ε hε
  obtain ⟨m₁, C₁, _, hm₁_2, hdif⟩ := denom_diff_sum_bound hq
  obtain ⟨m₂, _, hlam_u⟩ :=
    tendsto_eigen_sub_pi_sq_uniform hq hc0 (ε / (M ^ 2 * C₁ + 1)) (by positivity)
  refine ⟨max m₁ m₂, le_trans hm₁_2 (le_max_left _ _), fun {m lam u u'} hmm hn ↦ ?_⟩
  have hm2 : 2 ≤ m := hm₁_2.trans ((le_max_left m₁ m₂).trans hmm)
  obtain ⟨hdif_sum, hdif_le⟩ := hdif ((le_max_left _ _).trans hmm) hn
  have hlam_bd := hlam_u ((le_max_right _ _).trans hmm) hn
  let f₁ : ℤ → ℝ := fun m₁ ↦ a1Term q m lam m₁
  let f₀ : ℤ → ℝ := fun m₁ ↦ (1 / Real.pi ^ 2) *
    (if m₁ = 0 ∨ m₁ = -2 * (m : ℤ) then 0 else
      (cosCoeff q m₁ * cosCoeff q m₁) / (-((m₁ : ℝ) * (2 * (m : ℝ) + m₁))))
  let d : ℤ → ℝ := fun m₁ ↦ if m₁ = 0 ∨ m₁ = -2 * (m : ℤ) then 0 else
    |(lam - (((m : ℤ) + m₁ : ℝ) * Real.pi) ^ 2)⁻¹ -
      (((m : ℝ) * Real.pi) ^ 2 - (((m : ℤ) + m₁ : ℝ) * Real.pi) ^ 2)⁻¹|
  have hf₀_sum : Summable f₀ := by
    obtain ⟨_, _, hm10⟩ := invProdM_summable_bound
    refine Summable.of_norm_bounded (((hm10 m hm2).1).mul_left (M ^ 2 / Real.pi ^ 2))
      fun m₁ ↦ ?_
    rw [Real.norm_eq_abs]; dsimp [f₀, invProdM]
    split_ifs with hb
    · simp
    · push Not at hb
      rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / Real.pi ^ 2), abs_div, abs_neg]
      calc (1 / Real.pi ^ 2) *
            (|cosCoeff q m₁ * cosCoeff q m₁| / |(m₁ : ℝ) * (2 * (m : ℝ) + m₁)|)
          ≤ (1 / Real.pi ^ 2) * ((M * M) / |(m₁ : ℝ) * (2 * (m : ℝ) + m₁)|) := by
            rw [abs_mul]; gcongr <;> exact hcos_bd _
        _ = (M ^ 2 / Real.pi ^ 2) * |(m₁ : ℝ) * (2 * (m : ℝ) + m₁)|⁻¹ := by ring
  have hdiff_pt : ∀ m₁ : ℤ, ‖f₁ m₁ - f₀ m₁‖ ≤ M ^ 2 * d m₁ := fun m₁ ↦ by
    rw [Real.norm_eq_abs]; dsimp [f₁, f₀, d]; rw [a1Term_apply]
    split_ifs with hb
    · simp
    · push Not at hb
      have hfac : cosCoeff q m₁ * cosCoeff q m₁ /
            (lam - (((m : ℤ) + m₁ : ℝ) * Real.pi) ^ 2) -
          1 / Real.pi ^ 2 * (cosCoeff q m₁ * cosCoeff q m₁ /
            (-((m₁ : ℝ) * (2 * (m : ℝ) + m₁)))) =
          (cosCoeff q m₁ * cosCoeff q m₁) *
            ((lam - (((m : ℤ) + m₁ : ℝ) * Real.pi) ^ 2)⁻¹ -
              (((m : ℝ) * Real.pi) ^ 2 - (((m : ℤ) + m₁ : ℝ) * Real.pi) ^ 2)⁻¹) := by
        rw [denom_inv_as_model hb.1 hb.2]; ring
      rw [hfac, abs_mul, abs_mul, sq M]
      exact mul_le_mul_of_nonneg_right (mul_le_mul (hcos_bd m₁) (hcos_bd m₁)
        (abs_nonneg _) hM_nn) (abs_nonneg _)
  have hf₁₀_abs : Summable (fun m₁ : ℤ ↦ ‖f₁ m₁ - f₀ m₁‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hdiff_pt (hdif_sum.mul_left _)
  have hf₁_sum : Summable f₁ := by
    have : f₁ = (fun m₁ ↦ f₁ m₁ - f₀ m₁) + f₀ := by ext m₁; dsimp only [Pi.add_apply]; ring
    rw [this]; exact hf₁₀_abs.of_norm.add hf₀_sum
  have htsum_eq : a1Sum q m lam - (1 / Real.pi ^ 2) * ∑' m₁ : ℤ,
      (if m₁ = 0 ∨ m₁ = -2 * (m : ℤ) then 0
       else (cosCoeff q m₁ * cosCoeff q m₁) / (-((m₁ : ℝ) * (2 * (m : ℝ) + m₁)))) =
      ∑' m₁ : ℤ, (f₁ m₁ - f₀ m₁) := by
    rw [a1Sum_def, ← tsum_mul_left, ← hf₁_sum.tsum_sub hf₀_sum]
  rw [htsum_eq, ← Real.norm_eq_abs]
  calc ‖∑' m₁ : ℤ, (f₁ m₁ - f₀ m₁)‖
      ≤ ∑' m₁ : ℤ, ‖f₁ m₁ - f₀ m₁‖ := norm_tsum_le_tsum_norm hf₁₀_abs
    _ ≤ ∑' m₁ : ℤ, M ^ 2 * d m₁ := hf₁₀_abs.tsum_le_tsum hdiff_pt (hdif_sum.mul_left _)
    _ = M ^ 2 * ∑' m₁ : ℤ, d m₁ := tsum_mul_left
    _ ≤ M ^ 2 * (C₁ * |lam - ((m : ℝ) * Real.pi) ^ 2| / (m : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left hdif_le (sq_nonneg M)
    _ ≤ M ^ 2 * (C₁ * (ε / (M ^ 2 * C₁ + 1)) / (m : ℝ) ^ 2) := by gcongr
    _ ≤ ε / (m : ℝ) ^ 2 := by
        rw [show M ^ 2 * (C₁ * (ε / (M ^ 2 * C₁ + 1)) / (m : ℝ) ^ 2) =
          ((M ^ 2 * C₁) / (M ^ 2 * C₁ + 1)) * (ε / (m : ℝ) ^ 2) by ring]
        exact mul_le_of_le_one_left (div_nonneg hε.le (sq_nonneg _))
          ((div_le_one (by positivity)).mpr (by linarith))

/-- Uniform `o(m⁻²)` replacement of `b1Sum` by unperturbed denominators. -/
theorem b1Sum_sub_model_bound {q : ℝ → ℝ}
    (hq : IntegrableOn q (Set.Ioo (0 : ℝ) 1) MeasureTheory.volume) (hc0 : cosCoeff q 0 = 0) :
    ∀ ε > 0, ∃ m₀ : ℕ, 2 ≤ m₀ ∧ ∀ {m : ℕ} {lam : ℝ} {u u' : ℝ → ℝ}, m₀ ≤ m →
      IsNormalizedDirichletEigenpair q lam u u' m →
      |b1Sum q m lam - (1 / Real.pi ^ 2) * ∑' m₁ : ℤ,
        (if m₁ = 0 ∨ m₁ = -2 * (m : ℤ) then 0
         else (cosCoeff q m₁ * cosCoeff q (2 * (m : ℤ) + m₁)) /
           (-((m₁ : ℝ) * (2 * (m : ℝ) + m₁))))| ≤
        ε / (m : ℝ) ^ 2 := by
  set M : ℝ := ∫ x in Ioo (0 : ℝ) 1, |q x|
  have hM_nn : 0 ≤ M := integral_nonneg fun _ ↦ abs_nonneg _
  have hcos_bd : ∀ r : ℤ, |cosCoeff q r| ≤ M := fun r ↦ by
    rw [cosCoeff_def, ← Real.norm_eq_abs]
    have hi := ii_unit hq
    refine (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans ?_
    have hm := intervalIntegral.integral_mono_on zero_le_one
      (hi.mul_continuousOn (by fun_prop : Continuous fun x ↦ Real.cos ((r : ℝ) * Real.pi * x)
        ).continuousOn).norm hi.norm fun x _ ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
    refine hm.trans_eq ?_
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    simp [M, Real.norm_eq_abs]
  intro ε hε
  obtain ⟨m₁, C₁, _, hm₁_2, hdif⟩ := denom_diff_sum_bound hq
  obtain ⟨m₂, _, hlam_u⟩ :=
    tendsto_eigen_sub_pi_sq_uniform hq hc0 (ε / (M ^ 2 * C₁ + 1)) (by positivity)
  refine ⟨max m₁ m₂, le_trans hm₁_2 (le_max_left _ _), fun {m lam u u'} hmm hn ↦ ?_⟩
  have hm2 : 2 ≤ m := hm₁_2.trans ((le_max_left m₁ m₂).trans hmm)
  obtain ⟨hdif_sum, hdif_le⟩ := hdif ((le_max_left _ _).trans hmm) hn
  have hlam_bd := hlam_u ((le_max_right _ _).trans hmm) hn
  let f₁ : ℤ → ℝ := fun m₁ ↦ b1Term q m lam m₁
  let f₀ : ℤ → ℝ := fun m₁ ↦ (1 / Real.pi ^ 2) *
    (if m₁ = 0 ∨ m₁ = -2 * (m : ℤ) then 0 else
      (cosCoeff q m₁ * cosCoeff q (2 * (m : ℤ) + m₁)) / (-((m₁ : ℝ) * (2 * (m : ℝ) + m₁))))
  let d : ℤ → ℝ := fun m₁ ↦ if m₁ = 0 ∨ m₁ = -2 * (m : ℤ) then 0 else
    |(lam - (((m : ℤ) + m₁ : ℝ) * Real.pi) ^ 2)⁻¹ -
      (((m : ℝ) * Real.pi) ^ 2 - (((m : ℤ) + m₁ : ℝ) * Real.pi) ^ 2)⁻¹|
  have hf₀_sum : Summable f₀ := by
    obtain ⟨_, _, hm10⟩ := invProdM_summable_bound
    refine Summable.of_norm_bounded (((hm10 m hm2).1).mul_left (M ^ 2 / Real.pi ^ 2))
      fun m₁ ↦ ?_
    rw [Real.norm_eq_abs]; dsimp [f₀, invProdM]
    split_ifs with hb
    · simp
    · push Not at hb
      rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / Real.pi ^ 2), abs_div, abs_neg]
      calc (1 / Real.pi ^ 2) *
            (|cosCoeff q m₁ * cosCoeff q (2 * (m : ℤ) + m₁)| / |(m₁ : ℝ) * (2 * (m : ℝ) + m₁)|)
          ≤ (1 / Real.pi ^ 2) * ((M * M) / |(m₁ : ℝ) * (2 * (m : ℝ) + m₁)|) := by
            rw [abs_mul]; gcongr <;> exact hcos_bd _
        _ = (M ^ 2 / Real.pi ^ 2) * |(m₁ : ℝ) * (2 * (m : ℝ) + m₁)|⁻¹ := by ring
  have hdiff_pt : ∀ m₁ : ℤ, ‖f₁ m₁ - f₀ m₁‖ ≤ M ^ 2 * d m₁ := fun m₁ ↦ by
    rw [Real.norm_eq_abs]; dsimp [f₁, f₀, d]; rw [b1Term_apply]
    split_ifs with hb
    · simp
    · push Not at hb
      have hfac : cosCoeff q m₁ * cosCoeff q (2 * (m : ℤ) + m₁) /
            (lam - (((m : ℤ) + m₁ : ℝ) * Real.pi) ^ 2) -
          1 / Real.pi ^ 2 * (cosCoeff q m₁ * cosCoeff q (2 * (m : ℤ) + m₁) /
            (-((m₁ : ℝ) * (2 * (m : ℝ) + m₁)))) =
          (cosCoeff q m₁ * cosCoeff q (2 * (m : ℤ) + m₁)) *
            ((lam - (((m : ℤ) + m₁ : ℝ) * Real.pi) ^ 2)⁻¹ -
              (((m : ℝ) * Real.pi) ^ 2 - (((m : ℤ) + m₁ : ℝ) * Real.pi) ^ 2)⁻¹) := by
        rw [denom_inv_as_model hb.1 hb.2]; ring
      rw [hfac, abs_mul, abs_mul, sq M]
      exact mul_le_mul_of_nonneg_right (mul_le_mul (hcos_bd m₁) (hcos_bd _)
        (abs_nonneg _) hM_nn) (abs_nonneg _)
  have hf₁₀_abs : Summable (fun m₁ : ℤ ↦ ‖f₁ m₁ - f₀ m₁‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hdiff_pt (hdif_sum.mul_left _)
  have hf₁_sum : Summable f₁ := by
    have : f₁ = (fun m₁ ↦ f₁ m₁ - f₀ m₁) + f₀ := by ext m₁; dsimp only [Pi.add_apply]; ring
    rw [this]; exact hf₁₀_abs.of_norm.add hf₀_sum
  have htsum_eq : b1Sum q m lam - (1 / Real.pi ^ 2) * ∑' m₁ : ℤ,
      (if m₁ = 0 ∨ m₁ = -2 * (m : ℤ) then 0
       else (cosCoeff q m₁ * cosCoeff q (2 * (m : ℤ) + m₁)) /
         (-((m₁ : ℝ) * (2 * (m : ℝ) + m₁)))) =
      ∑' m₁ : ℤ, (f₁ m₁ - f₀ m₁) := by
    rw [b1Sum_def, ← tsum_mul_left, ← hf₁_sum.tsum_sub hf₀_sum]
  rw [htsum_eq, ← Real.norm_eq_abs]
  calc ‖∑' m₁ : ℤ, (f₁ m₁ - f₀ m₁)‖
      ≤ ∑' m₁ : ℤ, ‖f₁ m₁ - f₀ m₁‖ := norm_tsum_le_tsum_norm hf₁₀_abs
    _ ≤ ∑' m₁ : ℤ, M ^ 2 * d m₁ := hf₁₀_abs.tsum_le_tsum hdiff_pt (hdif_sum.mul_left _)
    _ = M ^ 2 * ∑' m₁ : ℤ, d m₁ := tsum_mul_left
    _ ≤ M ^ 2 * (C₁ * |lam - ((m : ℝ) * Real.pi) ^ 2| / (m : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left hdif_le (sq_nonneg M)
    _ ≤ M ^ 2 * (C₁ * (ε / (M ^ 2 * C₁ + 1)) / (m : ℝ) ^ 2) := by gcongr
    _ ≤ ε / (m : ℝ) ^ 2 := by
        rw [show M ^ 2 * (C₁ * (ε / (M ^ 2 * C₁ + 1)) / (m : ℝ) ^ 2) =
          ((M ^ 2 * C₁) / (M ^ 2 * C₁ + 1)) * (ε / (m : ℝ) ^ 2) by ring]
        exact mul_le_of_le_one_left (div_nonneg hε.le (sq_nonneg _))
          ((div_le_one (by positivity)).mpr (by linarith))

private def equivPairDiffM : ℤ × ℤ ≃ ℤ × ℤ where
  toFun p := (p.1, p.1 + p.2)
  invFun k := (k.1, k.2 - k.1)
  left_inv p := Prod.ext rfl (by dsimp; ring)
  right_inv k := Prod.ext rfl (by dsimp; ring)

private lemma log_div_nat_le_two (m : ℕ) (hm : 1 ≤ m) :
    Real.log (m : ℝ) / (m : ℝ) ≤ 2 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hlog : Real.log (m : ℝ) ≤ (m : ℝ) := by linarith [Real.log_le_sub_one_of_pos hm_pos]
  exact ((div_le_one hm_pos).mpr hlog).trans (by norm_num)

/-- Uniform `o(m⁻²)` replacement of double-denominator sums (`a₂` and `b₂`) by unperturbed
denominators. -/
theorem double_denom_diff_sum_bound {q : ℝ → ℝ}
    (hq : IntegrableOn q (Set.Ioo (0 : ℝ) 1) MeasureTheory.volume) (hc0 : cosCoeff q 0 = 0)
    (num : ℕ → ℤ × ℤ → ℝ) {B_num : ℝ} (hB_nn : 0 ≤ B_num)
    (hnum : ∀ m k, |num m k| ≤ B_num) :
    ∀ ε > 0, ∃ m₀ : ℕ, 2 ≤ m₀ ∧ ∀ {m : ℕ} {lam : ℝ} {u u' : ℝ → ℝ}, m₀ ≤ m →
      IsNormalizedDirichletEigenpair q lam u u' m →
      let g₁ : ℤ × ℤ → ℝ := fun p ↦
        if p.1 = 0 ∨ p.1 = -2 * (m : ℤ) ∨ p.1 + p.2 = 0 ∨ p.1 + p.2 = -2 * (m : ℤ) then 0
        else num m (p.1, p.1 + p.2) /
          ((lam - (((m : ℤ) + p.1 : ℝ) * Real.pi) ^ 2) *
            (lam - (((m : ℤ) + p.1 + p.2 : ℝ) * Real.pi) ^ 2))
      let g₀ : ℤ × ℤ → ℝ := fun p ↦
        if p.1 = 0 ∨ p.1 = -2 * (m : ℤ) ∨ p.1 + p.2 = 0 ∨ p.1 + p.2 = -2 * (m : ℤ) then 0
        else (1 / Real.pi ^ 4) * (num m (p.1, p.1 + p.2) /
          (-((p.1 : ℝ) * (2 * (m : ℝ) + p.1)) *
            (-(((p.1 + p.2 : ℤ) : ℝ) * (2 * (m : ℝ) + (p.1 + p.2 : ℤ))))))
      |∑' p : ℤ × ℤ, g₁ p - ∑' p : ℤ × ℤ, g₀ p| ≤ ε / (m : ℝ) ^ 2 := by
  obtain ⟨m₁_as, _, _, _, hm₁_sep, hasymp⟩ := dirichlet_eigenpair_asymptotics hq
  obtain ⟨C_m10, hCm10_nn, hm10⟩ := invProdM_summable_bound
  obtain ⟨m₁_d, C_d, _, _, hdif⟩ := denom_diff_sum_bound hq
  set K_bnd : ℝ := B_num * C_d * ((2 / Real.pi ^ 2 + 1 / Real.pi ^ 2) * (C_m10 * 2)) + 1
  intro ε hε
  obtain ⟨m₂, _, hlam_u⟩ :=
    tendsto_eigen_sub_pi_sq_uniform hq hc0 (ε / K_bnd) (by positivity)
  refine ⟨max (max 2 m₁_as) (max m₁_d m₂),
    le_trans (le_max_left _ _) (le_max_left _ _), fun {m lam u u'} hmm hn ↦ ?_⟩
  intro g₁ g₀
  have hm2 : 2 ≤ m := ((le_max_left 2 m₁_as).trans (le_max_left _ _)).trans hmm
  have hm1 : 1 ≤ m := by omega
  have hm_as : m₁_as ≤ m := ((le_max_right 2 m₁_as).trans (le_max_left _ _)).trans hmm
  obtain ⟨hlam, -⟩ := hasymp hm_as hn
  have hm_sep : 2 * (3 * Real.pi * (∫ x in Ioo (0 : ℝ) 1, |q x|) + 1) ≤ (m : ℝ) * Real.pi ^ 2 :=
    hm₁_sep.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hm_as) (sq_nonneg _))
  obtain ⟨hdif_sum, hdif_le⟩ :=
    hdif (((le_max_left m₁_d m₂).trans (le_max_right _ _)).trans hmm) hn
  have hlam_bd := hlam_u (((le_max_right m₁_d m₂).trans (le_max_right _ _)).trans hmm) hn
  obtain ⟨hinv_sum, hinv_le⟩ := hm10 m hm2
  let d : ℤ → ℝ := fun k ↦ if k = 0 ∨ k = -2 * (m : ℤ) then 0 else
    |(lam - (((m : ℤ) + k : ℝ) * Real.pi) ^ 2)⁻¹ -
      (((m : ℝ) * Real.pi) ^ 2 - (((m : ℤ) + k : ℝ) * Real.pi) ^ 2)⁻¹|
  let inv₁ : ℤ → ℝ := fun k ↦ if k = 0 ∨ k = -2 * (m : ℤ) then 0 else
    |(lam - (((m : ℤ) + k : ℝ) * Real.pi) ^ 2)⁻¹|
  let inv₀ : ℤ → ℝ := fun k ↦ if k = 0 ∨ k = -2 * (m : ℤ) then 0 else
    |(((m : ℝ) * Real.pi) ^ 2 - (((m : ℤ) + k : ℝ) * Real.pi) ^ 2)⁻¹|
  have hinv₁_pt : ∀ k : ℤ, inv₁ k ≤ (2 / Real.pi ^ 2) * invProdM m k := fun k ↦ by
    dsimp [inv₁, invProdM]; split_ifs with hb
    · positivity
    · push Not at hb
      have hdl := dirichlet_denominator_lower_bound hlam hm_sep (k := (m : ℤ) + k)
        (by omega) (by omega)
      rw [show (((m : ℤ) + k : ℤ) : ℝ) = (m : ℝ) + k from by push_cast; rfl] at hdl
      rw [show ((m : ℝ) - ((m : ℝ) + k)) * ((m : ℝ) + ((m : ℝ) + k)) =
        -((k : ℝ) * (2 * (m : ℝ) + k)) by ring, abs_neg] at hdl
      have hprod_pos : 0 < |(k : ℝ) * (2 * (m : ℝ) + k)| := abs_pos.mpr (mul_ne_zero
        (Int.cast_ne_zero.mpr hb.1) (by exact_mod_cast (by omega : 2 * (m : ℤ) + k ≠ 0)))
      have hlb_pos : 0 < |(k : ℝ) * (2 * (m : ℝ) + k)| * Real.pi ^ 2 / 2 := by positivity
      have hdl' : |(k : ℝ) * (2 * (m : ℝ) + k)| * Real.pi ^ 2 / 2 ≤
          |lam - (((m : ℤ) + k : ℝ) * Real.pi) ^ 2| := by
        simpa only [Int.cast_add, Int.cast_natCast] using hdl
      rw [abs_inv]
      exact (inv_anti₀ hlb_pos hdl').trans_eq (by field_simp [Real.pi_ne_zero, hprod_pos.ne'])
  have hinv₀_pt : ∀ k : ℤ, inv₀ k = (1 / Real.pi ^ 2) * invProdM m k := fun k ↦ by
    dsimp [inv₀, invProdM]; split_ifs with hb
    · simp
    · push Not at hb
      rw [denom_inv_as_model hb.1 hb.2, abs_div, abs_div, abs_one,
        abs_of_nonneg (sq_nonneg Real.pi), abs_neg, div_eq_mul_inv]
  have hinv₁_sum : Summable inv₁ :=
    Summable.of_nonneg_of_le (fun _ ↦ by dsimp [inv₁]; split_ifs <;> positivity)
      hinv₁_pt (hinv_sum.mul_left _)
  have hinv₀_sum : Summable inv₀ :=
    (hinv_sum.mul_left (1 / Real.pi ^ 2)).congr fun k ↦ (hinv₀_pt k).symm
  have hdom_sum : Summable (fun k : ℤ × ℤ ↦ B_num * (d k.1 * inv₁ k.2 + inv₀ k.1 * d k.2)) :=
    ((Summable.mul_of_nonneg hdif_sum hinv₁_sum (fun _ ↦ by dsimp [d]; split_ifs <;> positivity)
      (fun _ ↦ by dsimp [inv₁]; split_ifs <;> positivity)).add
    (Summable.mul_of_nonneg hinv₀_sum hdif_sum (fun _ ↦ by dsimp [inv₀]; split_ifs <;> positivity)
      (fun _ ↦ by dsimp [d]; split_ifs <;> positivity))).mul_left B_num
  have hg₀_factor : ∀ {k₁ k₂ : ℤ}, k₁ ≠ 0 → k₁ ≠ -2 * (m : ℤ) → k₂ ≠ 0 → k₂ ≠ -2 * (m : ℤ) →
      (1 / Real.pi ^ 4) * (num m (k₁, k₂) / (-((k₁ : ℝ) * (2 * (m : ℝ) + k₁)) *
        (-((k₂ : ℝ) * (2 * (m : ℝ) + k₂))))) =
      num m (k₁, k₂) * ((((m : ℝ) * Real.pi) ^ 2 - (((m : ℤ) + k₁ : ℝ) * Real.pi) ^ 2)⁻¹ *
        (((m : ℝ) * Real.pi) ^ 2 - (((m : ℤ) + k₂ : ℝ) * Real.pi) ^ 2)⁻¹) :=
    fun {k₁ k₂} hk1a hk1b hk2a hk2b ↦ by
      rw [denom_inv_as_model hk1a hk1b, denom_inv_as_model hk2a hk2b, div_eq_mul_inv,
        div_eq_mul_inv, div_eq_mul_inv, mul_inv]
      ring
  have hpt : ∀ k : ℤ × ℤ, ‖g₁ (equivPairDiffM.symm k) - g₀ (equivPairDiffM.symm k)‖ ≤
      B_num * (d k.1 * inv₁ k.2 + inv₀ k.1 * d k.2) := fun ⟨k₁, k₂⟩ ↦ by
    rw [Real.norm_eq_abs]; dsimp [g₁, g₀, equivPairDiffM]
    rw [show k₁ + (k₂ - k₁) = k₂ by ring]
    split_ifs with hb
    · rw [sub_self, abs_zero]
      exact mul_nonneg hB_nn (add_nonneg (mul_nonneg (by dsimp [d]; split_ifs <;> positivity)
        (by dsimp [inv₁]; split_ifs <;> positivity))
        (mul_nonneg (by dsimp [inv₀]; split_ifs <;> positivity)
          (by dsimp [d]; split_ifs <;> positivity)))
    · push Not at hb
      have hk1a : k₁ ≠ 0 := hb.1; have hk1b : k₁ ≠ -2 * (m : ℤ) := hb.2.1
      have hk2a : k₂ ≠ 0 := hb.2.2.1; have hk2b : k₂ ≠ -2 * (m : ℤ) := hb.2.2.2
      rw [show ((m : ℤ) : ℝ) + k₁ + ((k₂ - k₁ : ℤ) : ℝ) = ((m : ℤ) + k₂ : ℝ) by push_cast; ring]
      let a₁ := lam - (((m : ℤ) + k₁ : ℝ) * Real.pi) ^ 2
      let a₂ := lam - (((m : ℤ) + k₂ : ℝ) * Real.pi) ^ 2
      let b₁ := ((m : ℝ) * Real.pi) ^ 2 - (((m : ℤ) + k₁ : ℝ) * Real.pi) ^ 2
      let b₂ := ((m : ℝ) * Real.pi) ^ 2 - (((m : ℤ) + k₂ : ℝ) * Real.pi) ^ 2
      have hfac : num m (k₁, k₂) / (a₁ * a₂) - (1 / Real.pi ^ 4) * (num m (k₁, k₂) /
          (-((k₁ : ℝ) * (2 * (m : ℝ) + k₁)) * (-((k₂ : ℝ) * (2 * (m : ℝ) + k₂))))) =
          num m (k₁, k₂) * ((a₁⁻¹ - b₁⁻¹) * a₂⁻¹ + b₁⁻¹ * (a₂⁻¹ - b₂⁻¹)) := by
        rw [hg₀_factor hk1a hk1b hk2a hk2b]
        have halg : (a₁ * a₂)⁻¹ - b₁⁻¹ * b₂⁻¹ = (a₁⁻¹ - b₁⁻¹) * a₂⁻¹ + b₁⁻¹ * (a₂⁻¹ - b₂⁻¹) := by
          rw [mul_inv]; ring
        rw [div_eq_mul_inv, ← mul_sub, halg]
      rw [hfac, abs_mul]
      refine mul_le_mul (hnum m (k₁, k₂)) ?_ (abs_nonneg _) hB_nn
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      have hd1 : |a₁⁻¹ - b₁⁻¹| = d k₁ := by
        dsimp [d, a₁, b₁]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_or.mpr ⟨hk1a, hk1b⟩)]
      have hd2 : |a₂⁻¹ - b₂⁻¹| = d k₂ := by
        dsimp [d, a₂, b₂]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_or.mpr ⟨hk2a, hk2b⟩)]
      have hi1 : |a₂⁻¹| = inv₁ k₂ := by
        dsimp [inv₁, a₂]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_or.mpr ⟨hk2a, hk2b⟩)]
      have hi0 : |b₁⁻¹| = inv₀ k₁ := by
        dsimp [inv₀, b₁]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_or.mpr ⟨hk1a, hk1b⟩)]
      rw [hd1, hd2, hi1, hi0]
  have hcomp_abs : Summable (fun k : ℤ × ℤ ↦
      ‖g₁ (equivPairDiffM.symm k) - g₀ (equivPairDiffM.symm k)‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hpt hdom_sum
  have hg₀_sum : Summable g₀ := by
    have hg₀_dom : Summable (fun k : ℤ × ℤ ↦ B_num * (inv₀ k.1 * inv₀ k.2)) :=
      (Summable.mul_of_nonneg hinv₀_sum hinv₀_sum
        (fun _ ↦ by dsimp [inv₀]; split_ifs <;> positivity)
        (fun _ ↦ by dsimp [inv₀]; split_ifs <;> positivity)).mul_left B_num
    refine equivPairDiffM.symm.summable_iff.mp <| Summable.of_norm_bounded hg₀_dom fun ⟨k₁, k₂⟩ ↦ ?_
    rw [Real.norm_eq_abs, Function.comp_apply]; dsimp [g₀, equivPairDiffM]
    rw [show k₁ + (k₂ - k₁) = k₂ by ring]
    split_ifs with hb
    · rw [abs_zero]; exact mul_nonneg hB_nn (mul_nonneg
        (by dsimp [inv₀]; split_ifs <;> positivity) (by dsimp [inv₀]; split_ifs <;> positivity))
    · push Not at hb
      rw [hg₀_factor hb.1 hb.2.1 hb.2.2.1 hb.2.2.2, abs_mul, abs_mul]
      have hi1 : |(((m : ℝ) * Real.pi) ^ 2 - (((m : ℤ) + k₁ : ℝ) * Real.pi) ^ 2)⁻¹| = inv₀ k₁ := by
        dsimp [inv₀]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_or.mpr ⟨hb.1, hb.2.1⟩)]
      have hi2 : |(((m : ℝ) * Real.pi) ^ 2 - (((m : ℤ) + k₂ : ℝ) * Real.pi) ^ 2)⁻¹| = inv₀ k₂ := by
        dsimp [inv₀]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_or.mpr ⟨hb.2.2.1, hb.2.2.2⟩)]
      rw [hi1, hi2]
      exact mul_le_mul_of_nonneg_right (hnum m (k₁, k₂))
        (mul_nonneg (by dsimp [inv₀]; split_ifs <;> positivity)
          (by dsimp [inv₀]; split_ifs <;> positivity))
  have hg₁_sum : Summable g₁ := by
    have hsub : Summable (fun p : ℤ × ℤ ↦ g₁ p - g₀ p) :=
      equivPairDiffM.symm.summable_iff.mp hcomp_abs.of_norm
    have : g₁ = (fun p ↦ g₁ p - g₀ p) + g₀ := by ext p; dsimp only [Pi.add_apply]; ring
    rw [this]; exact hsub.add hg₀_sum
  have hsub_tsum : ∑' p : ℤ × ℤ, g₁ p - ∑' p : ℤ × ℤ, g₀ p =
      ∑' k : ℤ × ℤ, (g₁ (equivPairDiffM.symm k) - g₀ (equivPairDiffM.symm k)) := by
    rw [← hg₁_sum.tsum_sub hg₀_sum, ← equivPairDiffM.symm.tsum_eq (fun p ↦ g₁ p - g₀ p)]
  have hinv₁_le :
      ∑' k : ℤ, inv₁ k ≤ (2 / Real.pi ^ 2) * (C_m10 * (Real.log (m : ℝ) / (m : ℝ))) :=
    (hinv₁_sum.tsum_le_tsum hinv₁_pt (hinv_sum.mul_left _)).trans
      ((tsum_mul_left ..).trans_le (mul_le_mul_of_nonneg_left hinv_le (by positivity)))
  have hinv₀_le :
      ∑' k : ℤ, inv₀ k ≤ (1 / Real.pi ^ 2) * (C_m10 * (Real.log (m : ℝ) / (m : ℝ))) :=
    (hinv₀_sum.tsum_le_tsum (fun k ↦ (hinv₀_pt k).le) (hinv_sum.mul_left _)).trans
      ((tsum_mul_left ..).trans_le (mul_le_mul_of_nonneg_left hinv_le (by positivity)))
  have hlog2 := log_div_nat_le_two m hm1
  have hprod_sum : ∑' k : ℤ × ℤ, (d k.1 * inv₁ k.2 + inv₀ k.1 * d k.2) =
      (∑' k : ℤ, d k) * (∑' k : ℤ, inv₁ k) + (∑' k : ℤ, inv₀ k) * (∑' k : ℤ, d k) := by
    have hs1 : Summable (fun k : ℤ × ℤ ↦ d k.1 * inv₁ k.2) :=
      Summable.mul_of_nonneg hdif_sum hinv₁_sum
        (fun _ ↦ by dsimp [d]; split_ifs <;> positivity)
        (fun _ ↦ by dsimp [inv₁]; split_ifs <;> positivity)
    have hs2 : Summable (fun k : ℤ × ℤ ↦ inv₀ k.1 * d k.2) :=
      Summable.mul_of_nonneg hinv₀_sum hdif_sum
        (fun _ ↦ by dsimp [inv₀]; split_ifs <;> positivity)
        (fun _ ↦ by dsimp [d]; split_ifs <;> positivity)
    rw [hs1.tsum_add hs2, (hdif_sum.tsum_mul_tsum hinv₁_sum hs1).symm,
      (hinv₀_sum.tsum_mul_tsum hdif_sum hs2).symm]
  rw [hsub_tsum, ← Real.norm_eq_abs]
  calc ‖∑' k : ℤ × ℤ, (g₁ (equivPairDiffM.symm k) - g₀ (equivPairDiffM.symm k))‖
      ≤ ∑' k : ℤ × ℤ, ‖g₁ (equivPairDiffM.symm k) - g₀ (equivPairDiffM.symm k)‖ :=
          norm_tsum_le_tsum_norm hcomp_abs
    _ ≤ ∑' k : ℤ × ℤ, B_num * (d k.1 * inv₁ k.2 + inv₀ k.1 * d k.2) :=
          hcomp_abs.tsum_le_tsum hpt hdom_sum
    _ = B_num * ((∑' k : ℤ, d k) * (∑' k : ℤ, inv₁ k) +
          (∑' k : ℤ, inv₀ k) * (∑' k : ℤ, d k)) := by rw [tsum_mul_left, hprod_sum]
    _ ≤ B_num * ((C_d * |lam - ((m : ℝ) * Real.pi) ^ 2| / (m : ℝ) ^ 2) *
            ((2 / Real.pi ^ 2) * (C_m10 * 2)) +
          ((1 / Real.pi ^ 2) * (C_m10 * 2)) *
            (C_d * |lam - ((m : ℝ) * Real.pi) ^ 2| / (m : ℝ) ^ 2)) := by
          have hd_nn : 0 ≤ ∑' k : ℤ, d k :=
            tsum_nonneg fun _ ↦ by dsimp [d]; split_ifs <;> positivity
          have hi1_nn : 0 ≤ ∑' k : ℤ, inv₁ k :=
            tsum_nonneg fun _ ↦ by dsimp [inv₁]; split_ifs <;> positivity
          have hi0_nn : 0 ≤ ∑' k : ℤ, inv₀ k :=
            tsum_nonneg fun _ ↦ by dsimp [inv₀]; split_ifs <;> positivity
          have hi1' : ∑' k : ℤ, inv₁ k ≤ (2 / Real.pi ^ 2) * (C_m10 * 2) :=
            hinv₁_le.trans (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hlog2 hCm10_nn) (by positivity))
          have hi0' : ∑' k : ℤ, inv₀ k ≤ (1 / Real.pi ^ 2) * (C_m10 * 2) :=
            hinv₀_le.trans (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hlog2 hCm10_nn) (by positivity))
          gcongr
    _ = (B_num * C_d * ((2 / Real.pi ^ 2 + 1 / Real.pi ^ 2) * (C_m10 * 2))) *
          |lam - ((m : ℝ) * Real.pi) ^ 2| / (m : ℝ) ^ 2 := by ring
    _ ≤ (K_bnd * (ε / K_bnd)) / (m : ℝ) ^ 2 := by
          gcongr; dsimp [K_bnd]; linarith
    _ = ε / (m : ℝ) ^ 2 := by field_simp [show K_bnd ≠ 0 by positivity]

end DenominatorPerturbation

end Papers.arxiv_2110_02546

end
