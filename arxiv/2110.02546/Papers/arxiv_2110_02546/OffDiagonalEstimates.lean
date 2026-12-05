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
public import Papers.arxiv_2110_02546.DenominatorBounds

import PaperLib.Analysis.ODE.Caratheodory
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Off-Diagonal Estimates (`Lemma \ref{L2}`) for `arXiv:2110.02546`

Formalizes `Lemma \ref{L2}` from Section 3 of `arXiv:2110.02546`
(`makale.tex`), proving `b₁(λ_m) = o(m⁻²)` and `b₂(λ_m) = o(m⁻²)`
for `q ∈ W^{1,1}(0, 1)` with `c₀ = 0` (generalizing the paper's `q(0) = q(1)` assumption).

## Main declarations

* `Papers.arxiv_2110_02546.lemma2_b1_asymptotic`: `b₁(λ_m) = o(m⁻²)` (``).
* `Papers.arxiv_2110_02546.lemma2_b2_asymptotic`: `b₂(λ_m) = o(m⁻²)` (``).
* `Papers.arxiv_2110_02546.lemma2_estimates`: combined statement of `Lemma \ref{L2}`.

## Source correspondence

Corresponds to Section 3 (`Lemma \ref{L2}`, ``–``) of
`makale.tex` (`arXiv:2110.02546`). Notice two formal refinements:
(i) `b₂(λ_m)` uses the repaired partial-sum denominators (`README.md`, `## Formalization Notes`);
(ii) in the odd-index Parseval representation for `b₁(λ_m)`, the odd primitive `Q̂(x) = ∫₀ˣ q̂`
already vanishes at `x = 0` and `x = 1`, so its `{e^{i(2k+1)π x}}` coefficients equal
`c_{2k+1}/(i π (2k+1))` directly without subtracting a mean `Q̂₀`, and both `b₁`, `b₂` hold on
`W^{1,1}(0, 1)` without requiring `q(0) = q(1)`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set intervalIntegral
open scoped ComplexConjugate ENNReal FourierTransform Interval Real Topology

namespace Papers.arxiv_2110_02546

/-! ### 1. Reflected Sobolev Primitives and `b₁` Model Sum Identity -/

section B1Estimates

private lemma ii_unit_od {E : Type*} [NormedAddCommGroup E] {f : ℝ → E}
    (hf : IntegrableOn f (Ioo (0 : ℝ) 1) volume) : IntervalIntegrable f volume 0 1 :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr hf

private lemma ac_one_sub_unit {f f' : ℝ → ℝ} (hf : AbsolutelyContinuousOnInterval f 0 1)
    (hfd : ∀ᵐ t, t ∈ uIoc (0 : ℝ) 1 → HasDerivAt f (f' t) t) :
    AbsolutelyContinuousOnInterval (fun t ↦ f (1 - t)) 0 1 ∧
      (∀ᵐ t, t ∈ uIoc (0 : ℝ) 1 → HasDerivAt (fun t ↦ f (1 - t)) (-f' (1 - t)) t) := by
  have hfi : IntervalIntegrable f' volume 0 1 := hf.intervalIntegrable_of_ae_hasDerivAt hfd
  have hgi : IntervalIntegrable (fun u ↦ -f' (1 - u)) volume 0 1 := by
    have h := (hfi.comp_sub_left 1).symm
    simp only [sub_zero, sub_self] at h
    exact h.neg
  have hgi_Icc : IntegrableOn (fun u ↦ -f' (1 - u)) (Icc (0 : ℝ) 1) volume := by
    rw [IntegrableOn, ← restrict_Ioc_eq_restrict_Icc]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hgi
  have heq : ∀ t ∈ Icc (0 : ℝ) 1,
      f (1 - t) = f (1 - 0) + ∫ u in (0 : ℝ)..t, (-f' (1 - u)) := fun t ht ↦ by
    have hsub : uIcc (1 - t) 1 ⊆ uIcc 0 1 := by
      rw [uIcc_of_le (by linarith [ht.1]), uIcc_of_le zero_le_one]
      exact Icc_subset_Icc (by linarith [ht.2]) le_rfl
    have hftc := (hf.mono hsub).integral_eq_sub_of_ae_hasDerivAt (by
      filter_upwards [hfd] with s hs hm
      rw [uIoc_of_le (by linarith [ht.1])] at hm
      rw [uIoc_of_le zero_le_one] at hs
      exact hs ⟨by linarith [ht.2, hm.1], hm.2⟩)
    have hcomp := intervalIntegral.integral_comp_sub_left f' (a := (0 : ℝ)) (b := t) 1
    simp only [sub_zero] at hcomp
    rw [intervalIntegral.integral_neg, hcomp, hftc, sub_zero]
    ring
  obtain ⟨hac, hae⟩ :=
    (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      zero_le_one hgi_Icc).mpr heq
  refine ⟨hac, ?_⟩
  rw [ae_restrict_iff' measurableSet_Icc] at hae
  filter_upwards [hae] with t ht hm
  rw [uIoc_of_le zero_le_one] at hm
  exact ht (Ioc_subset_Icc_self hm)

private lemma hasDerivAt_evenPrim (q : W11Unit) (x : ℝ) :
    HasDerivAt (evenPrim (funW11 q)) (evenPart (funW11 q) x) x := by
  have heq : evenPart (funW11 q) = fun t ↦ (funW11 q t + funW11 q (1 - t)) / 2 :=
    funext (evenPart_apply _)
  have hc : Continuous (evenPart (funW11 q)) := by
    rw [heq]
    exact ((continuous_funW11 q).add
      ((continuous_funW11 q).comp (continuous_const.sub continuous_id))).div_const 2
  have hd := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 x)
    (hc.stronglyMeasurableAtFilter volume (𝓝 x)) hc.continuousAt
  simpa only [show evenPrim (funW11 q) = fun u ↦ ∫ t in (0 : ℝ)..u, evenPart (funW11 q) t
    from funext (evenPrim_def _)] using hd

private lemma hasDerivAt_oddPrim (q : W11Unit) (x : ℝ) :
    HasDerivAt (oddPrim (funW11 q)) (oddPart (funW11 q) x) x := by
  have heq : oddPart (funW11 q) = fun t ↦ (funW11 q t - funW11 q (1 - t)) / 2 :=
    funext (oddPart_apply _)
  have hc : Continuous (oddPart (funW11 q)) := by
    rw [heq]
    exact ((continuous_funW11 q).sub
      ((continuous_funW11 q).comp (continuous_const.sub continuous_id))).div_const 2
  have hd := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 x)
    (hc.stronglyMeasurableAtFilter volume (𝓝 x)) hc.continuousAt
  simpa only [show oddPrim (funW11 q) = fun u ↦ ∫ t in (0 : ℝ)..u, oddPart (funW11 q) t
    from funext (oddPrim_def _)] using hd

private lemma evenPrim_one (q : W11Unit) :
    evenPrim (funW11 q) 1 = cosCoeff (funW11 q) 0 := by
  have hi := ii_unit_od (integrableOn_funW11 q)
  have h1 : ∫ x in (0 : ℝ)..1, funW11 q (1 - x) = ∫ x in (0 : ℝ)..1, funW11 q x := by
    simpa only [sub_zero, sub_self] using
      intervalIntegral.integral_comp_sub_left (funW11 q) (a := (0 : ℝ)) (b := 1) 1
  rw [evenPrim_def, cosCoeff_zero]
  have heq : (fun x ↦ evenPart (funW11 q) x) = fun x ↦ (funW11 q x + funW11 q (1 - x)) / 2 :=
    funext (evenPart_apply _)
  rw [heq, intervalIntegral.integral_div, intervalIntegral.integral_add hi
    (by simpa only [sub_zero, sub_self] using (hi.comp_sub_left 1).symm), h1]
  ring

private lemma oddPrim_one (q : W11Unit) : oddPrim (funW11 q) 1 = 0 := by
  have hi := ii_unit_od (integrableOn_funW11 q)
  have h1 : ∫ x in (0 : ℝ)..1, funW11 q (1 - x) = ∫ x in (0 : ℝ)..1, funW11 q x := by
    simpa only [sub_zero, sub_self] using
      intervalIntegral.integral_comp_sub_left (funW11 q) (a := (0 : ℝ)) (b := 1) 1
  rw [oddPrim_def]
  have heq : (fun x ↦ oddPart (funW11 q) x) = fun x ↦ (funW11 q x - funW11 q (1 - x)) / 2 :=
    funext (oddPart_apply _)
  rw [heq, intervalIntegral.integral_div, intervalIntegral.integral_sub hi
    (by simpa only [sub_zero, sub_self] using (hi.comp_sub_left 1).symm), h1, sub_self, zero_div]

private lemma fourierCoeffOn_evenPrimSub (q : W11Unit) (hc0 : cosCoeff (funW11 q) 0 = 0)
    (k : ℤ) :
    let F : ℝ → ℝ := fun x ↦ evenPrim (funW11 q) x - ∫ t in (0 : ℝ)..1, evenPrim (funW11 q) t
    fourierCoeffOn zero_lt_one (fun x ↦ (F x : ℂ)) k =
      if k = 0 then 0 else (cosCoeff (funW11 q) (2 * k) : ℂ) / (2 * Real.pi * Complex.I * k) := by
  intro F
  have hF_deriv : ∀ x : ℝ, HasDerivAt (fun t ↦ (F t : ℂ)) (evenPart (funW11 q) x : ℂ) x :=
    fun x ↦ ((hasDerivAt_evenPrim q x).sub_const _).ofReal_comp
  have hqE_cont : Continuous (evenPart (funW11 q)) := by
    rw [funext (evenPart_apply (funW11 q))]
    exact ((continuous_funW11 q).add
      ((continuous_funW11 q).comp (continuous_const.sub continuous_id))).div_const 2
  by_cases hk : k = 0
  · subst hk; simp only [↓reduceIte]
    rw [fourierCoeffOn_eq_integral, sub_zero, div_one, one_smul]
    simp only [neg_zero, fourier_zero, one_smul, intervalIntegral.integral_ofReal]
    have hint : IntervalIntegrable (evenPrim (funW11 q)) volume 0 1 :=
      (continuous_iff_continuousAt.mpr fun x ↦
        (hasDerivAt_evenPrim q x).continuousAt).intervalIntegrable 0 1
    rw [show F = fun x ↦ evenPrim (funW11 q) x - ∫ t in (0 : ℝ)..1, evenPrim (funW11 q) t from rfl,
      intervalIntegral.integral_sub hint (continuous_const.intervalIntegrable 0 1)]
    simp
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk]
    have hfder := fourierCoeffOn_of_hasDerivAt zero_lt_one hk (fun x _ ↦ hF_deriv x)
      ((Complex.continuous_ofReal.comp hqE_cont).intervalIntegrable 0 1)
    have hF01 : (F 1 : ℂ) - (F 0 : ℂ) = 0 := by
      have he0 : evenPrim (funW11 q) 0 = 0 := by simp [evenPrim_def]
      have he1 : evenPrim (funW11 q) 1 = 0 := by rw [evenPrim_one, hc0]
      simp [F, he0, he1]
    rw [hF01] at hfder
    simp only [Complex.ofReal_one, Complex.ofReal_zero, sub_zero, mul_zero, zero_sub, one_mul,
      neg_mul, fourierCoeffOn_evenPart (integrableOn_funW11 q) k] at hfder
    rw [hfder]
    have hk_ne : (k : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hk
    field_simp [Real.pi_ne_zero, Complex.I_ne_zero, hk_ne]

private lemma fourierCoeffOn_oddPrimShift (q : W11Unit) (k : ℤ) :
    fourierCoeffOn zero_lt_one
        (fun x ↦ Complex.exp (-((Real.pi * x : ℝ) : ℂ) * Complex.I) * (oddPrim (funW11 q) x : ℂ))
        k =
      (cosCoeff (funW11 q) (2 * k + 1) : ℂ) / (Real.pi * Complex.I * ((2 * k + 1 : ℤ) : ℂ)) := by
  have hk_ne : ((2 * k + 1 : ℤ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : 2 * k + 1 ≠ 0)
  have hQ_deriv : ∀ x : ℝ, HasDerivAt (fun t ↦ (oddPrim (funW11 q) t : ℂ))
      (oddPart (funW11 q) x : ℂ) x := fun x ↦ (hasDerivAt_oddPrim q x).ofReal_comp
  have hqO_cont : Continuous (oddPart (funW11 q)) := by
    rw [funext (oddPart_apply (funW11 q))]
    exact ((continuous_funW11 q).sub
      ((continuous_funW11 q).comp (continuous_const.sub continuous_id))).div_const 2
  let c : ℂ := -(((2 * k + 1 : ℤ) : ℝ) * Real.pi : ℂ) * Complex.I
  have hc_ne : c ≠ 0 := by
    dsimp [c]
    exact mul_ne_zero (neg_ne_zero.mpr (mul_ne_zero hk_ne (Complex.ofReal_ne_zero.mpr
      Real.pi_ne_zero))) Complex.I_ne_zero
  have hexp_deriv : ∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ Complex.exp (c * t) / c)
      (Complex.exp (c * x)) x := fun x ↦ by
    have hd := ((Complex.hasDerivAt_exp (c * (x : ℂ))).comp x
      ((hasDerivAt_id (x : ℝ)).ofReal_comp.const_mul c)).div_const c
    exact hd.congr_deriv (by simp only [Complex.ofReal_one, mul_one]; field_simp [hc_ne])
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun x _ ↦ hQ_deriv x) (fun x _ ↦ hexp_deriv x)
    ((Complex.continuous_ofReal.comp hqO_cont).intervalIntegrable 0 1)
    ((Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable 0 1)
  have hQ0 : oddPrim (funW11 q) 0 = 0 := by simp [oddPrim_def]
  have hQ1 : oddPrim (funW11 q) 1 = 0 := oddPrim_one q
  rw [hQ0, hQ1, Complex.ofReal_zero, zero_mul, zero_mul, sub_self, zero_sub] at hibp
  rw [fourierCoeffOn_eq_integral, sub_zero, div_one, one_smul]
  have hrew : (∫ x in (0 : ℝ)..1,
      (fourier (-k) (x : AddCircle (1 : ℝ))) •
        (Complex.exp (-((Real.pi * x : ℝ) : ℂ) * Complex.I) * (oddPrim (funW11 q) x : ℂ))) =
      ∫ x in (0 : ℝ)..1, (oddPrim (funW11 q) x : ℂ) * Complex.exp (c * x) := by
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    rw [fourier_coe_apply, smul_eq_mul]
    calc Complex.exp (2 * Real.pi * Complex.I * (-k : ℤ) * x / (1 : ℝ)) *
          (Complex.exp (-((Real.pi * x : ℝ) : ℂ) * Complex.I) * (oddPrim (funW11 q) x : ℂ))
        = (oddPrim (funW11 q) x : ℂ) *
            (Complex.exp (2 * Real.pi * Complex.I * (-k : ℤ) * x / (1 : ℝ)) *
              Complex.exp (-((Real.pi * x : ℝ) : ℂ) * Complex.I)) := by ring
      _ = (oddPrim (funW11 q) x : ℂ) * Complex.exp (c * x) := by
            rw [← Complex.exp_add]; congr 2; dsimp [c]; push_cast; ring
  have hrhs : (∫ x in (0 : ℝ)..1, (oddPart (funW11 q) x : ℂ) * (Complex.exp (c * x) / c)) =
      c⁻¹ * cosCoeff (funW11 q) (2 * k + 1) := by
    rw [cosCoeff_odd_eq_integral_oddPart_exp (integrableOn_funW11 q) k,
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    have hex : c * (x : ℂ) = -(((2 * k + 1 : ℤ) : ℝ) * Real.pi * x : ℂ) * Complex.I := by
      dsimp [c]; push_cast; ring
    rw [hex]; ring
  rw [hrew, hibp, hrhs]
  dsimp [c]
  field_simp [Real.pi_ne_zero, Complex.I_ne_zero, hk_ne]

private lemma fourierCoeffOn_shift_exp {f : ℝ → ℂ} (m : ℕ) (k : ℤ) :
    fourierCoeffOn zero_lt_one
        (fun x ↦ Complex.exp (-((2 * (m : ℝ) * Real.pi * x : ℝ) : ℂ) * Complex.I) * f x) k =
      fourierCoeffOn zero_lt_one f (k + m) := by
  simp only [fourierCoeffOn_eq_integral, sub_zero, div_one, one_smul]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  simp only [fourier_coe_apply, smul_eq_mul]
  rw [← mul_assoc, ← Complex.exp_add]
  congr 2; push_cast; ring

private def equivEvenOddInt : ℤ ⊕ ℤ ≃ ℤ where
  toFun s := match s with | Sum.inl k => 2 * k | Sum.inr k => 2 * k + 1
  invFun z := if z % 2 = 0 then Sum.inl (z / 2) else Sum.inr ((z - 1) / 2)
  left_inv s := by
    rcases s with k | k <;> simp [Int.mul_ediv_cancel_left _ (by norm_num : (2 : ℤ) ≠ 0)]
  right_inv z := by
    dsimp only
    split_ifs with h
    · exact Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero h)
    · have h2 : (z - 1) % 2 = 0 := by omega
      have h3 := Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero h2)
      dsimp only; omega

private lemma exp_neg_ofReal_mul_I_od (r : ℝ) :
    Complex.exp (-((r : ℂ)) * Complex.I) = (Real.cos r : ℂ) - Complex.I * (Real.sin r : ℂ) := by
  rw [← Complex.ofReal_neg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_neg, Real.sin_neg]
  push_cast; ring

private lemma b1_model_even_term (q : W11Unit) (hc0 : cosCoeff (funW11 q) 0 = 0) (m : ℕ) (k : ℤ) :
    let F : ℝ → ℝ := fun x ↦ evenPrim (funW11 q) x - ∫ t in (0 : ℝ)..1, evenPrim (funW11 q) t
    let fE : ℝ → ℂ := fun x ↦ (F x : ℂ)
    let gE : ℝ → ℂ := fun x ↦
      Complex.exp (-((2 * (m : ℝ) * Real.pi * x : ℝ) : ℂ) * Complex.I) * fE x
    Complex.reCLM (star (fourierCoeffOn zero_lt_one fE k) * fourierCoeffOn zero_lt_one gE k) =
      -(if (2 * k : ℤ) = 0 ∨ (2 * k : ℤ) = -2 * (m : ℤ) then 0 else
        (1 / Real.pi ^ 2) * (cosCoeff (funW11 q) (2 * k) *
          cosCoeff (funW11 q) (2 * (m : ℤ) + 2 * k)) /
          (-((2 * k : ℝ) * (2 * (m : ℝ) + 2 * k)))) := by
  intro F fE gE
  change (star (fourierCoeffOn zero_lt_one fE k) * fourierCoeffOn zero_lt_one gE k).re = _
  dsimp only [gE]
  rw [fourierCoeffOn_shift_exp m k, fourierCoeffOn_evenPrimSub q hc0 k,
    fourierCoeffOn_evenPrimSub q hc0 (k + m)]
  by_cases hk0 : k = 0
  · subst hk0; simp
  · by_cases hkm : k + (m : ℤ) = 0
    · have h2 : (2 * k : ℤ) = -2 * (m : ℤ) := by omega
      simp [hkm, h2]
    · have hne1 : ¬ ((2 * k : ℤ) = 0 ∨ (2 * k : ℤ) = -2 * (m : ℤ)) := by omega
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk0,
        ite_eq_right_iff.mpr fun h ↦ absurd h hkm,
        ite_eq_right_iff.mpr fun h ↦ absurd h hne1]
      have hconj : star ((cosCoeff (funW11 q) (2 * k) : ℂ) /
          (2 * ↑Real.pi * Complex.I * ↑k)) =
          -((cosCoeff (funW11 q) (2 * k) : ℂ) / (2 * ↑Real.pi * Complex.I * ↑k)) := by
        change (starRingEnd ℂ) _ = _
        simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_intCast]
        ring
      rw [hconj]
      have hden : (2 : ℂ) * ↑Real.pi * Complex.I * ↑k *
          (2 * ↑Real.pi * Complex.I * (↑k + ↑m)) = -(4 * ↑Real.pi ^ 2 * ↑k * (↑k + ↑m)) := by
        linear_combination (4 * (Real.pi : ℂ) ^ 2 * (k : ℂ) * ((k : ℂ) + m)) * Complex.I_mul_I
      have hprod : -((cosCoeff (funW11 q) (2 * k) : ℂ) / (2 * ↑Real.pi * Complex.I * ↑k)) *
          ((cosCoeff (funW11 q) (2 * (k + (m : ℤ))) : ℂ) /
            (2 * ↑Real.pi * Complex.I * ↑(k + (m : ℤ)))) =
          (((cosCoeff (funW11 q) (2 * k) * cosCoeff (funW11 q) (2 * (m : ℤ) + 2 * k)) /
            (4 * Real.pi ^ 2 * (k : ℝ) * ((k : ℝ) + m)) : ℝ) : ℂ) := by
        rw [show 2 * (k + (m : ℤ)) = 2 * (m : ℤ) + 2 * k by ring]
        push_cast
        rw [neg_mul, div_mul_div_comm, hden, div_neg, neg_neg]
      rw [hprod, Complex.ofReal_re,
        show -((2 * (k : ℝ)) * (2 * (m : ℝ) + 2 * k)) = -(4 * (k : ℝ) * ((k : ℝ) + m)) by ring,
        div_neg, neg_neg, one_div, inv_mul_eq_div, div_div]
      congr 1; ring

private lemma b1_model_odd_term (q : W11Unit) (m : ℕ) (k : ℤ) :
    let fO : ℝ → ℂ := fun x ↦
      Complex.exp (-((Real.pi * x : ℝ) : ℂ) * Complex.I) * (oddPrim (funW11 q) x : ℂ)
    let gO : ℝ → ℂ := fun x ↦
      Complex.exp (-((2 * (m : ℝ) * Real.pi * x : ℝ) : ℂ) * Complex.I) * fO x
    Complex.reCLM (star (fourierCoeffOn zero_lt_one fO k) * fourierCoeffOn zero_lt_one gO k) =
      -(if (2 * k + 1 : ℤ) = 0 ∨ (2 * k + 1 : ℤ) = -2 * (m : ℤ) then 0 else
        (1 / Real.pi ^ 2) * (cosCoeff (funW11 q) (2 * k + 1) *
          cosCoeff (funW11 q) (2 * (m : ℤ) + (2 * k + 1))) /
          (-(((2 * k + 1 : ℤ) : ℝ) * (2 * (m : ℝ) + ((2 * k + 1 : ℤ) : ℝ))))) := by
  intro fO gO
  change (star (fourierCoeffOn zero_lt_one fO k) * fourierCoeffOn zero_lt_one gO k).re = _
  dsimp only [gO]
  rw [fourierCoeffOn_shift_exp m k, fourierCoeffOn_oddPrimShift q k,
    fourierCoeffOn_oddPrimShift q (k + m)]
  have hne : ¬ ((2 * k + 1 : ℤ) = 0 ∨ (2 * k + 1 : ℤ) = -2 * (m : ℤ)) := by omega
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne]
  have hconj : star ((cosCoeff (funW11 q) (2 * k + 1) : ℂ) /
      (↑Real.pi * Complex.I * ↑(2 * k + 1))) =
      -((cosCoeff (funW11 q) (2 * k + 1) : ℂ) / (↑Real.pi * Complex.I * ↑(2 * k + 1))) := by
    change (starRingEnd ℂ) _ = _
    simp only [map_div₀, map_mul, Complex.conj_ofReal, Complex.conj_I, map_intCast]
    ring
  rw [hconj]
  have hden : (↑Real.pi * Complex.I * (2 * ↑k + 1) *
      (↑Real.pi * Complex.I * (2 * ↑m + (2 * ↑k + 1)))) =
      -(↑Real.pi ^ 2 * (2 * ↑k + 1) * (2 * ↑m + (2 * ↑k + 1))) := by
    linear_combination
      ((Real.pi : ℂ) ^ 2 * (2 * (k : ℂ) + 1) * (2 * (m : ℂ) + (2 * (k : ℂ) + 1))) *
        Complex.I_mul_I
  have hprod : -((cosCoeff (funW11 q) (2 * k + 1) : ℂ) /
        (↑Real.pi * Complex.I * ↑(2 * k + 1))) *
      ((cosCoeff (funW11 q) (2 * (k + (m : ℤ)) + 1) : ℂ) /
        (↑Real.pi * Complex.I * ↑(2 * (k + (m : ℤ)) + 1))) =
      (((cosCoeff (funW11 q) (2 * k + 1) *
        cosCoeff (funW11 q) (2 * (m : ℤ) + (2 * k + 1))) /
        (Real.pi ^ 2 * ((2 * k + 1 : ℤ) : ℝ) * (2 * (m : ℝ) + ((2 * k + 1 : ℤ) : ℝ))) : ℝ) :
        ℂ) := by
    rw [show 2 * (k + (m : ℤ)) + 1 = 2 * (m : ℤ) + (2 * k + 1) by ring]
    push_cast
    rw [neg_mul, div_mul_div_comm, hden, div_neg, neg_neg]
  rw [hprod, Complex.ofReal_re]
  push_cast
  rw [div_neg, neg_neg, one_div, inv_mul_eq_div, div_div]
  congr 1; ring

private lemma b1_model_eq_integral (q : W11Unit) (hc0 : cosCoeff (funW11 q) 0 = 0)
    {m : ℕ} (_hm : 1 ≤ m) :
    let F : ℝ → ℝ := fun x ↦ evenPrim (funW11 q) x - ∫ t in (0 : ℝ)..1, evenPrim (funW11 q) t
    (1 / Real.pi ^ 2) * ∑' m₁ : ℤ,
        (if m₁ = 0 ∨ m₁ = -2 * (m : ℤ) then 0
         else (cosCoeff (funW11 q) m₁ * cosCoeff (funW11 q) (2 * (m : ℤ) + m₁)) /
           (-((m₁ : ℝ) * (2 * (m : ℝ) + m₁)))) =
      -(∫ x in (0 : ℝ)..1, (F x ^ 2 + oddPrim (funW11 q) x ^ 2) *
        Real.cos (2 * (m : ℝ) * Real.pi * x)) := by
  intro F
  have hF_cont : Continuous F :=
    (continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_evenPrim q x).continuousAt).sub
      continuous_const
  have hQO_cont : Continuous (oddPrim (funW11 q)) :=
    continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_oddPrim q x).continuousAt
  let fE : ℝ → ℂ := fun x ↦ (F x : ℂ)
  let gE : ℝ → ℂ := fun x ↦
    Complex.exp (-((2 * (m : ℝ) * Real.pi * x : ℝ) : ℂ) * Complex.I) * fE x
  let fO : ℝ → ℂ := fun x ↦
    Complex.exp (-((Real.pi * x : ℝ) : ℂ) * Complex.I) * (oddPrim (funW11 q) x : ℂ)
  let gO : ℝ → ℂ := fun x ↦
    Complex.exp (-((2 * (m : ℝ) * Real.pi * x : ℝ) : ℂ) * Complex.I) * fO x
  have hmem_fE : MemLp fE 2 (volume.restrict (Ioc 0 1)) :=
    memLp_two_of_continuousOn_Icc zero_le_one (Complex.continuous_ofReal.comp hF_cont).continuousOn
  have hmem_gE : MemLp gE 2 (volume.restrict (Ioc 0 1)) :=
    memLp_two_of_continuousOn_Icc zero_le_one
      ((by fun_prop : Continuous fun x : ℝ ↦
        Complex.exp (-((2 * (m : ℝ) * Real.pi * x : ℝ) : ℂ) * Complex.I)).mul
        (Complex.continuous_ofReal.comp hF_cont)).continuousOn
  have hmem_fO : MemLp fO 2 (volume.restrict (Ioc 0 1)) :=
    memLp_two_of_continuousOn_Icc zero_le_one
      ((by fun_prop : Continuous fun x : ℝ ↦
        Complex.exp (-((Real.pi * x : ℝ) : ℂ) * Complex.I)).mul
        (Complex.continuous_ofReal.comp hQO_cont)).continuousOn
  have hmem_gO : MemLp gO 2 (volume.restrict (Ioc 0 1)) :=
    memLp_two_of_continuousOn_Icc zero_le_one
      ((by fun_prop : Continuous fun x : ℝ ↦
        Complex.exp (-((2 * (m : ℝ) * Real.pi * x : ℝ) : ℂ) * Complex.I)).mul
        ((by fun_prop : Continuous fun x : ℝ ↦
          Complex.exp (-((Real.pi * x : ℝ) : ℂ) * Complex.I)).mul
          (Complex.continuous_ofReal.comp hQO_cont))).continuousOn
  have hparE := hasSum_fourierCoeffOn_mul zero_lt_one hmem_fE hmem_gE
  have hparO := hasSum_fourierCoeffOn_mul zero_lt_one hmem_fO hmem_gO
  have hreE := Complex.reCLM.hasSum hparE
  have hreO := Complex.reCLM.hasSum hparO
  simp only [Complex.ofReal_one, Complex.ofReal_zero, sub_zero, inv_one, one_mul] at hreE hreO
  have hreE_term := b1_model_even_term q hc0 m
  have hreO_term := b1_model_odd_term q m
  have hreE_rhs : Complex.reCLM (∫ x in (0 : ℝ)..1, star (fE x) * gE x) =
      ∫ x in (0 : ℝ)..1, F x ^ 2 * Real.cos (2 * (m : ℝ) * Real.pi * x) := by
    have hint : IntervalIntegrable (fun x ↦ star (fE x) * gE x) volume 0 1 := by
      refine Continuous.intervalIntegrable ?_ 0 1
      dsimp only [fE, gE]
      exact (Complex.continuous_ofReal.comp hF_cont).star.mul
        ((by fun_prop : Continuous fun x : ℝ ↦
          Complex.exp (-((2 * (m : ℝ) * Real.pi * x : ℝ) : ℂ) * Complex.I)).mul
          (Complex.continuous_ofReal.comp hF_cont))
    rw [← Complex.reCLM.intervalIntegral_comp_comm hint]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    change ((starRingEnd ℂ) (fE x) * gE x).re = _
    dsimp [fE, gE]
    rw [Complex.conj_ofReal, exp_neg_ofReal_mul_I_od]
    simp only [Complex.mul_re, Complex.sub_re, Complex.mul_im, Complex.sub_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  have hreO_rhs : Complex.reCLM (∫ x in (0 : ℝ)..1, star (fO x) * gO x) =
      ∫ x in (0 : ℝ)..1, oddPrim (funW11 q) x ^ 2 * Real.cos (2 * (m : ℝ) * Real.pi * x) := by
    have hint : IntervalIntegrable (fun x ↦ star (fO x) * gO x) volume 0 1 := by
      refine Continuous.intervalIntegrable ?_ 0 1
      dsimp only [fO, gO]
      exact ((by fun_prop : Continuous fun x : ℝ ↦
        Complex.exp (-((Real.pi * x : ℝ) : ℂ) * Complex.I)).mul
        (Complex.continuous_ofReal.comp hQO_cont)).star.mul
        ((by fun_prop : Continuous fun x : ℝ ↦
          Complex.exp (-((2 * (m : ℝ) * Real.pi * x : ℝ) : ℂ) * Complex.I)).mul
          ((by fun_prop : Continuous fun x : ℝ ↦
            Complex.exp (-((Real.pi * x : ℝ) : ℂ) * Complex.I)).mul
            (Complex.continuous_ofReal.comp hQO_cont)))
    rw [← Complex.reCLM.intervalIntegral_comp_comm hint]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    change ((starRingEnd ℂ) (fO x) * gO x).re = _
    dsimp [fO, gO]
    have hcan : (starRingEnd ℂ) (Complex.exp (-((Real.pi * x : ℝ) : ℂ) * Complex.I)) *
        Complex.exp (-((Real.pi * x : ℝ) : ℂ) * Complex.I) = 1 := by
      rw [← Complex.exp_conj, map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal,
        ← Complex.exp_add]
      simp
    have hmul_eq : (starRingEnd ℂ) (Complex.exp (-((Real.pi * x : ℝ) : ℂ) * Complex.I) *
          (oddPrim (funW11 q) x : ℂ)) *
        (Complex.exp (-((2 * (m : ℝ) * Real.pi * x : ℝ) : ℂ) * Complex.I) *
          (Complex.exp (-((Real.pi * x : ℝ) : ℂ) * Complex.I) * (oddPrim (funW11 q) x : ℂ))) =
        Complex.exp (-((2 * (m : ℝ) * Real.pi * x : ℝ) : ℂ) * Complex.I) *
          ((oddPrim (funW11 q) x : ℂ) * (oddPrim (funW11 q) x : ℂ)) := by
      rw [map_mul, Complex.conj_ofReal]
      calc ((starRingEnd ℂ) (Complex.exp (-↑(Real.pi * x) * Complex.I)) *
              ↑(oddPrim (funW11 q) x)) *
            (Complex.exp (-↑(2 * ↑m * Real.pi * x) * Complex.I) *
              (Complex.exp (-↑(Real.pi * x) * Complex.I) * ↑(oddPrim (funW11 q) x)))
          = Complex.exp (-↑(2 * ↑m * Real.pi * x) * Complex.I) *
              (((starRingEnd ℂ) (Complex.exp (-↑(Real.pi * x) * Complex.I)) *
                Complex.exp (-↑(Real.pi * x) * Complex.I)) *
              (↑(oddPrim (funW11 q) x) * ↑(oddPrim (funW11 q) x))) := by ring
        _ = _ := by rw [hcan, one_mul]
    rw [hmul_eq, exp_neg_ofReal_mul_I_od]
    simp only [Complex.mul_re, Complex.sub_re, Complex.mul_im, Complex.sub_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  rw [hreE_rhs] at hreE
  rw [hreO_rhs] at hreO
  have hsumE : Summable (fun k : ℤ ↦
      if (2 * k : ℤ) = 0 ∨ (2 * k : ℤ) = -2 * (m : ℤ) then 0 else
        (1 / Real.pi ^ 2) * (cosCoeff (funW11 q) (2 * k) *
          cosCoeff (funW11 q) (2 * (m : ℤ) + 2 * k)) /
          (-((2 * k : ℝ) * (2 * (m : ℝ) + 2 * k)))) := by
    simpa only [neg_neg] using hreE.summable.neg.congr (fun k ↦ by rw [hreE_term k, neg_neg])
  have hsumO : Summable (fun k : ℤ ↦
      if (2 * k + 1 : ℤ) = 0 ∨ (2 * k + 1 : ℤ) = -2 * (m : ℤ) then 0 else
        (1 / Real.pi ^ 2) * (cosCoeff (funW11 q) (2 * k + 1) *
          cosCoeff (funW11 q) (2 * (m : ℤ) + (2 * k + 1))) /
          (-(((2 * k + 1 : ℤ) : ℝ) * (2 * (m : ℝ) + ((2 * k + 1 : ℤ) : ℝ))))) := by
    simpa only [neg_neg] using hreO.summable.neg.congr (fun k ↦ by rw [hreO_term k, neg_neg])
  let T : ℤ → ℝ := fun m₁ ↦
    if m₁ = 0 ∨ m₁ = -2 * (m : ℤ) then 0
    else (cosCoeff (funW11 q) m₁ * cosCoeff (funW11 q) (2 * (m : ℤ) + m₁)) /
      (-((m₁ : ℝ) * (2 * (m : ℝ) + m₁)))
  have hE' : Summable (fun k : ℤ ↦ (1 / Real.pi ^ 2) * T (2 * k)) := by
    refine hsumE.congr fun k ↦ ?_; dsimp [T]; split_ifs <;> [ring; (push_cast; ring)]
  have hO' : Summable (fun k : ℤ ↦ (1 / Real.pi ^ 2) * T (2 * k + 1)) := by
    refine hsumO.congr fun k ↦ ?_; dsimp [T]; split_ifs <;> [ring; (push_cast; ring)]
  have hsplit : ((1 / Real.pi ^ 2) * ∑' m₁ : ℤ, T m₁) =
      (∑' k : ℤ, (1 / Real.pi ^ 2) * T (2 * k)) +
        (∑' k : ℤ, (1 / Real.pi ^ 2) * T (2 * k + 1)) := by
    rw [← tsum_mul_left, ← equivEvenOddInt.tsum_eq (fun m₁ ↦ (1 / Real.pi ^ 2) * T m₁),
      @Summable.tsum_sum ℤ ℤ ℝ _ _ _ _
        (fun s : ℤ ⊕ ℤ ↦ (1 / Real.pi ^ 2) * T (equivEvenOddInt s)) hE' hO']
    rfl
  have hE_val : (∑' k : ℤ, (1 / Real.pi ^ 2) * T (2 * k)) =
      -(∫ x in (0 : ℝ)..1, F x ^ 2 * Real.cos (2 * (m : ℝ) * Real.pi * x)) := by
    have h1 := (hreE.neg).tsum_eq
    refine (tsum_congr fun k ↦ ?_).trans h1
    rw [hreE_term k, neg_neg]; dsimp [T]; split_ifs <;> [ring; (push_cast; ring)]
  have hO_val : (∑' k : ℤ, (1 / Real.pi ^ 2) * T (2 * k + 1)) =
      -(∫ x in (0 : ℝ)..1, oddPrim (funW11 q) x ^ 2 * Real.cos (2 * (m : ℝ) * Real.pi * x)) := by
    have h1 := (hreO.neg).tsum_eq
    refine (tsum_congr fun k ↦ ?_).trans h1
    rw [hreO_term k, neg_neg]; dsimp [T]; split_ifs <;> [ring; (push_cast; ring)]
  have hiE : IntervalIntegrable (fun x ↦ F x ^ 2 * Real.cos (2 * (m : ℝ) * Real.pi * x))
      volume 0 1 :=
    (show Continuous (fun x ↦ F x ^ 2 * Real.cos (2 * (m : ℝ) * Real.pi * x)) from
      (hF_cont.pow 2).mul (by fun_prop)).intervalIntegrable 0 1
  have hiO : IntervalIntegrable
      (fun x ↦ oddPrim (funW11 q) x ^ 2 * Real.cos (2 * (m : ℝ) * Real.pi * x)) volume 0 1 :=
    (show Continuous (fun x ↦ oddPrim (funW11 q) x ^ 2 * Real.cos (2 * (m : ℝ) * Real.pi * x))
      from (hQO_cont.pow 2).mul (by fun_prop)).intervalIntegrable 0 1
  rw [show (fun x ↦ (F x ^ 2 + oddPrim (funW11 q) x ^ 2) *
        Real.cos (2 * (m : ℝ) * Real.pi * x)) =
      fun x ↦ F x ^ 2 * Real.cos (2 * (m : ℝ) * Real.pi * x) +
        oddPrim (funW11 q) x ^ 2 * Real.cos (2 * (m : ℝ) * Real.pi * x) from
      funext fun x ↦ by ring,
    intervalIntegral.integral_add hiE hiO, neg_add]
  change (1 / Real.pi ^ 2) * ∑' m₁ : ℤ, T m₁ = _
  rw [hsplit, hE_val, hO_val]

private lemma neg_integral_sq_mul_cos_two_pi {F F' dF : ℝ → ℝ}
    (hF : ∀ x, HasDerivAt F (F' x) x)
    (hF'_ac : AbsolutelyContinuousOnInterval F' 0 1)
    (hdF : ∀ᵐ t, t ∈ uIoc (0 : ℝ) 1 → HasDerivAt F' (dF t) t)
    (hbd : F 1 * F' 1 = F 0 * F' 0) {m : ℕ} (hm : 1 ≤ m) :
    -(∫ x in (0 : ℝ)..1, F x ^ 2 * Real.cos (2 * (m : ℝ) * Real.pi * x)) =
      (1 / (2 * (m : ℝ) ^ 2 * Real.pi ^ 2)) *
        ∫ x in (0 : ℝ)..1, (F' x ^ 2 + F x * dF x) * Real.cos (2 * (m : ℝ) * Real.pi * x) := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h2mpi_ne : 2 * (m : ℝ) * Real.pi ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hm_ne)
    Real.pi_ne_zero
  have hF'_cont_Icc : ContinuousOn F' (Icc (0 : ℝ) 1) := by
    have hc := hF'_ac.continuousOn; rwa [uIcc_of_le zero_le_one] at hc
  have hF_ac : AbsolutelyContinuousOnInterval F 0 1 := by
    have hF'I : IntegrableOn F' (Icc (0 : ℝ) 1) volume := hF'_cont_Icc.integrableOn_Icc
    refine ((ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      (x := F) zero_le_one hF'I).mpr (fun t ht ↦ ?_)).1
    have hsub : uIcc (0 : ℝ) t ⊆ Icc (0 : ℝ) 1 := by
      rw [uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hF x)
      (hF'_cont_Icc.mono hsub).intervalIntegrable
    linarith
  have hFF'_ac : AbsolutelyContinuousOnInterval (fun x ↦ F x * F' x) 0 1 := hF_ac.mul hF'_ac
  have hFF'_d : ∀ᵐ t, t ∈ uIoc (0 : ℝ) 1 →
      HasDerivAt (fun x ↦ F x * F' x) (F' t ^ 2 + F t * dF t) t := by
    filter_upwards [hdF] with t ht hm_t
    exact ((hF t).mul (ht hm_t)).congr_deriv (by ring)
  have hsin_d : ∀ x : ℝ, HasDerivAt
      (fun t : ℝ ↦ Real.sin (2 * (m : ℝ) * Real.pi * t) / (2 * (m : ℝ) * Real.pi))
      (Real.cos (2 * (m : ℝ) * Real.pi * x)) x := fun x ↦
    (((Real.hasDerivAt_sin (2 * (m : ℝ) * Real.pi * x)).comp x
      ((hasDerivAt_id x).const_mul (2 * (m : ℝ) * Real.pi))).div_const
      (2 * (m : ℝ) * Real.pi)).congr_deriv (by field_simp [h2mpi_ne])
  have hcos_d : ∀ x : ℝ, HasDerivAt
      (fun t : ℝ ↦ -Real.cos (2 * (m : ℝ) * Real.pi * t) / (2 * (m : ℝ) * Real.pi))
      (Real.sin (2 * (m : ℝ) * Real.pi * x)) x := fun x ↦
    (((Real.hasDerivAt_cos (2 * (m : ℝ) * Real.pi * x)).comp x
      ((hasDerivAt_id x).const_mul (2 * (m : ℝ) * Real.pi))).neg.div_const
      (2 * (m : ℝ) * Real.pi)).congr_deriv (by field_simp [h2mpi_ne])
  have h1 : ∫ x in (0 : ℝ)..1, F x ^ 2 * Real.cos (2 * (m : ℝ) * Real.pi * x) =
      -(1 / ((m : ℝ) * Real.pi)) *
        ∫ x in (0 : ℝ)..1, F x * F' x * Real.sin (2 * (m : ℝ) * Real.pi * x) := by
    have hF2_ac : AbsolutelyContinuousOnInterval (fun x ↦ F x * F x) 0 1 := hF_ac.mul hF_ac
    have hF2_d : ∀ᵐ t, t ∈ uIoc (0 : ℝ) 1 →
        HasDerivAt (fun x ↦ F x * F x) (2 * F t * F' t) t :=
      ae_of_all volume fun t _ ↦ ((hF t).mul (hF t)).congr_deriv (by ring)
    have hibp := hF2_ac.integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt
      ((by fun_prop : ContDiff ℝ 1
        (fun t : ℝ ↦ Real.sin (2 * (m : ℝ) * Real.pi * t) /
          (2 * (m : ℝ) * Real.pi))).contDiffOn.absolutelyContinuousOnInterval)
      hF2_d (ae_of_all volume fun t _ ↦ hsin_d t)
    simp only [mul_one, mul_zero, Real.sin_zero, zero_div, sub_zero] at hibp
    have hsin1 : Real.sin (2 * (m : ℝ) * Real.pi) = 0 := by
      rw [show 2 * (m : ℝ) * Real.pi = ((2 * m : ℕ) : ℝ) * Real.pi by push_cast; ring,
        Real.sin_nat_mul_pi]
    rw [hsin1, zero_div, mul_zero, zero_sub] at hibp
    have hsq : ∫ x in (0 : ℝ)..1, F x ^ 2 * Real.cos (2 * (m : ℝ) * Real.pi * x) =
        ∫ x in (0 : ℝ)..1, (F x * F x) * Real.cos (2 * (m : ℝ) * Real.pi * x) :=
      intervalIntegral.integral_congr fun t _ ↦ by ring
    rw [hsq, hibp]
    have hrew : (∫ t in (0 : ℝ)..1,
        2 * F t * F' t * (Real.sin (2 * (m : ℝ) * Real.pi * t) / (2 * (m : ℝ) * Real.pi))) =
        (1 / ((m : ℝ) * Real.pi)) *
          ∫ t in (0 : ℝ)..1, F t * F' t * Real.sin (2 * (m : ℝ) * Real.pi * t) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      field_simp [h2mpi_ne]
    rw [hrew]; ring
  have h2 : ∫ x in (0 : ℝ)..1, F x * F' x * Real.sin (2 * (m : ℝ) * Real.pi * x) =
      (1 / (2 * (m : ℝ) * Real.pi)) *
        ∫ x in (0 : ℝ)..1, (F' x ^ 2 + F x * dF x) * Real.cos (2 * (m : ℝ) * Real.pi * x) := by
    have hibp := hFF'_ac.integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt
      ((by fun_prop : ContDiff ℝ 1
        (fun t : ℝ ↦ -Real.cos (2 * (m : ℝ) * Real.pi * t) /
          (2 * (m : ℝ) * Real.pi))).contDiffOn.absolutelyContinuousOnInterval)
      hFF'_d (ae_of_all volume fun t _ ↦ hcos_d t)
    have hcos1 : Real.cos (2 * (m : ℝ) * Real.pi) = 1 := by
      rw [show 2 * (m : ℝ) * Real.pi = ((2 * m : ℕ) : ℝ) * Real.pi by push_cast; ring,
        Real.cos_nat_mul_pi, pow_mul]
      norm_num
    simp only [mul_one, mul_zero, Real.cos_zero, hcos1] at hibp
    rw [show F 1 * F' 1 * (-1 / (2 * (m : ℝ) * Real.pi)) -
        F 0 * F' 0 * (-1 / (2 * (m : ℝ) * Real.pi)) = 0 by rw [hbd]; ring, zero_sub] at hibp
    rw [hibp, ← intervalIntegral.integral_neg, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    field_simp [h2mpi_ne]
  rw [h1, h2]; ring

/-- **`Lemma \ref{L2}`, first part (``)**: `b₁(λ_m) = o(m⁻²)` for `q ∈ W^{1,1}(0, 1)`
with `c₀ = 0` (generalizing the paper's `q(0) = q(1)` condition). -/
theorem lemma2_b1_asymptotic (q : W11Unit) (hc0 : cosCoeff (funW11 q) 0 = 0) :
    ∀ ε > 0, ∃ m₀ : ℕ, 2 ≤ m₀ ∧ ∀ {m : ℕ} {lam : ℝ} {u u' : ℝ → ℝ}, m₀ ≤ m →
      IsNormalizedDirichletEigenpair (funW11 q) lam u u' m →
      |b1Sum (funW11 q) m lam| ≤ ε / (m : ℝ) ^ 2 := by
  intro ε hε
  obtain ⟨m₁, hm₁_2, hmod⟩ :=
    b1Sum_sub_model_bound (integrableOn_funW11 q) hc0 (ε / 2) (half_pos hε)
  let F : ℝ → ℝ := fun x ↦ evenPrim (funW11 q) x - ∫ t in (0 : ℝ)..1, evenPrim (funW11 q) t
  let qE : ℝ → ℝ := evenPart (funW11 q)
  let qO : ℝ → ℝ := oddPart (funW11 q)
  let dq : ℝ → ℝ := (TauCeti.W1p.gradient q : ℝ → ℝ)
  let dqE : ℝ → ℝ := fun x ↦ (dq x - dq (1 - x)) / 2
  let dqO : ℝ → ℝ := fun x ↦ (dq x + dq (1 - x)) / 2
  have h1s := ac_one_sub_unit (absolutelyContinuous_funW11 q) (ae_hasDerivAt_funW11 q)
  have hqE_eq : qE = fun x ↦ (funW11 q x + funW11 q (1 - x)) / 2 := funext (evenPart_apply _)
  have hqO_eq : qO = fun x ↦ (funW11 q x - funW11 q (1 - x)) / 2 := funext (oddPart_apply _)
  have hqE_ac : AbsolutelyContinuousOnInterval qE 0 1 := by
    have h2 : qE = fun x ↦ (funW11 q x + funW11 q (1 - x)) * (1 / 2 : ℝ) := by
      rw [hqE_eq]; ext x; ring
    rw [h2]
    exact ((absolutelyContinuous_funW11 q).add h1s.1).mul
      (contDiffOn_const (c := (1 / 2 : ℝ))).absolutelyContinuousOnInterval
  have hqO_ac : AbsolutelyContinuousOnInterval qO 0 1 := by
    have h2 : qO = fun x ↦ (funW11 q x - funW11 q (1 - x)) * (1 / 2 : ℝ) := by
      rw [hqO_eq]; ext x; ring
    rw [h2]
    exact ((absolutelyContinuous_funW11 q).sub h1s.1).mul
      (contDiffOn_const (c := (1 / 2 : ℝ))).absolutelyContinuousOnInterval
  have hqE_d : ∀ᵐ t, t ∈ uIoc (0 : ℝ) 1 → HasDerivAt qE (dqE t) t := by
    rw [hqE_eq]
    filter_upwards [ae_hasDerivAt_funW11 q, h1s.2] with t h1 h2 hm
    exact (((h1 hm).add (h2 hm)).div_const 2).congr_deriv (by dsimp [dqE]; ring)
  have hqO_d : ∀ᵐ t, t ∈ uIoc (0 : ℝ) 1 → HasDerivAt qO (dqO t) t := by
    rw [hqO_eq]
    filter_upwards [ae_hasDerivAt_funW11 q, h1s.2] with t h1 h2 hm
    exact (((h1 hm).sub (h2 hm)).div_const 2).congr_deriv (by dsimp [dqO]; ring)
  have hFE_d : ∀ x : ℝ, HasDerivAt F (qE x) x := fun x ↦ (hasDerivAt_evenPrim q x).sub_const _
  have hQO_d : ∀ x : ℝ, HasDerivAt (oddPrim (funW11 q)) (qO x) x := hasDerivAt_oddPrim q
  have hFE_cont : Continuous F := continuous_iff_continuousAt.mpr fun x ↦ (hFE_d x).continuousAt
  have hQO_cont : Continuous (oddPrim (funW11 q)) :=
    continuous_iff_continuousAt.mpr fun x ↦ (hQO_d x).continuousAt
  have hbdE : F 1 * qE 1 = F 0 * qE 0 := by
    have he0 : evenPrim (funW11 q) 0 = 0 := by simp [evenPrim_def]
    have he1 : evenPrim (funW11 q) 1 = 0 := by rw [evenPrim_one, hc0]
    have hF01 : F 1 = F 0 := by dsimp [F]; rw [he0, he1]
    have hq01 : qE 1 = qE 0 := by
      dsimp [qE]; rw [show (1 : ℝ) = 1 - 0 by ring, evenPart_one_sub]
    rw [hF01, hq01]
  have hbdO : oddPrim (funW11 q) 1 * qO 1 = oddPrim (funW11 q) 0 * qO 0 := by
    have h0 : oddPrim (funW11 q) 0 = 0 := by simp [oddPrim_def]
    rw [oddPrim_one q, h0]; ring
  let g1 : ℝ → ℝ := fun x ↦ qE x ^ 2 + F x * dqE x
  let g2 : ℝ → ℝ := fun x ↦ qO x ^ 2 + oddPrim (funW11 q) x * dqO x
  have hg1_ii : IntervalIntegrable g1 volume 0 1 := by
    have hqEc : ContinuousOn qE (Icc 0 1) := by
      simpa only [uIcc_of_le zero_le_one] using hqE_ac.continuousOn
    exact ((intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr
      (hqEc.pow 2).integrableOn_Icc).add
      ((hqE_ac.intervalIntegrable_of_ae_hasDerivAt hqE_d).continuousOn_mul hFE_cont.continuousOn)
  have hg2_ii : IntervalIntegrable g2 volume 0 1 := by
    have hqOc : ContinuousOn qO (Icc 0 1) := by
      simpa only [uIcc_of_le zero_le_one] using hqO_ac.continuousOn
    exact ((intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr
      (hqOc.pow 2).integrableOn_Icc).add
      ((hqO_ac.intervalIntegrable_of_ae_hasDerivAt hqO_d).continuousOn_mul hQO_cont.continuousOn)
  have hg_int : IntegrableOn (fun x ↦ g1 x + g2 x) (Ioo (0 : ℝ) 1) volume :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp (hg1_ii.add hg2_ii)
  have hrl := ((tendsto_integral_mul_cos_pi_atTop hg_int).comp
    (tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun _ ha ↦ by omega⟩ :
      Tendsto (fun m : ℕ ↦ 2 * m) atTop atTop)).const_mul (1 / (2 * Real.pi ^ 2))
  rw [mul_zero, Metric.tendsto_atTop] at hrl
  obtain ⟨N₂, hN₂⟩ := hrl (ε / 2) (half_pos hε)
  refine ⟨max m₁ (max N₂ 1), hm₁_2.trans (le_max_left _ _), fun {m lam u u'} hmm hn ↦ ?_⟩
  have hm1 : 1 ≤ m := ((le_max_right N₂ 1).trans (le_max_right _ _)).trans hmm
  have hmod_le := hmod ((le_max_left _ _).trans hmm) hn
  have hrl_le := hN₂ m (((le_max_left N₂ 1).trans (le_max_right _ _)).trans hmm)
  rw [Real.dist_eq, sub_zero] at hrl_le
  have hibpE := neg_integral_sq_mul_cos_two_pi hFE_d hqE_ac hqE_d hbdE hm1
  have hibpO := neg_integral_sq_mul_cos_two_pi hQO_d hqO_ac hqO_d hbdO hm1
  have hcos_c : Continuous (fun x : ℝ ↦ Real.cos (2 * (m : ℝ) * Real.pi * x)) := by fun_prop
  have hintE : IntervalIntegrable (fun x ↦ F x ^ 2 * Real.cos (2 * (m : ℝ) * Real.pi * x))
      volume 0 1 :=
    (show Continuous (fun x ↦ F x ^ 2 * Real.cos (2 * (m : ℝ) * Real.pi * x)) from
      (hFE_cont.pow 2).mul hcos_c).intervalIntegrable 0 1
  have hintO : IntervalIntegrable
      (fun x ↦ oddPrim (funW11 q) x ^ 2 * Real.cos (2 * (m : ℝ) * Real.pi * x)) volume 0 1 :=
    (show Continuous (fun x ↦ oddPrim (funW11 q) x ^ 2 * Real.cos (2 * (m : ℝ) * Real.pi * x))
      from (hQO_cont.pow 2).mul hcos_c).intervalIntegrable 0 1
  have hsum_cos :
      (1 / Real.pi ^ 2) * ∑' m₁ : ℤ,
        (if m₁ = 0 ∨ m₁ = -2 * (m : ℤ) then 0
         else (cosCoeff (funW11 q) m₁ * cosCoeff (funW11 q) (2 * (m : ℤ) + m₁)) /
           (-((m₁ : ℝ) * (2 * (m : ℝ) + m₁)))) =
      ((1 / (2 * Real.pi ^ 2)) *
        ∫ x in (0 : ℝ)..1, (g1 x + g2 x) * Real.cos (((2 * m : ℕ) : ℝ) * Real.pi * x)) /
        (m : ℝ) ^ 2 := by
    rw [b1_model_eq_integral q hc0 hm1,
      show (fun x ↦ (F x ^ 2 + oddPrim (funW11 q) x ^ 2) *
          Real.cos (2 * (m : ℝ) * Real.pi * x)) =
        fun x ↦ F x ^ 2 * Real.cos (2 * (m : ℝ) * Real.pi * x) +
          oddPrim (funW11 q) x ^ 2 * Real.cos (2 * (m : ℝ) * Real.pi * x) from
        funext fun x ↦ by ring,
      intervalIntegral.integral_add hintE hintO,
      neg_add, hibpE, hibpO]
    push_cast
    rw [show (fun x ↦ (g1 x + g2 x) * Real.cos (2 * (m : ℝ) * Real.pi * x)) =
        fun x ↦ g1 x * Real.cos (2 * (m : ℝ) * Real.pi * x) +
          g2 x * Real.cos (2 * (m : ℝ) * Real.pi * x) from funext fun x ↦ by ring,
      intervalIntegral.integral_add (hg1_ii.mul_continuousOn hcos_c.continuousOn)
        (hg2_ii.mul_continuousOn hcos_c.continuousOn)]
    dsimp [g1, g2]
    ring
  have htail_le : |((1 / (2 * Real.pi ^ 2)) *
      ∫ x in (0 : ℝ)..1, (g1 x + g2 x) * Real.cos (((2 * m : ℕ) : ℝ) * Real.pi * x)) /
      (m : ℝ) ^ 2| ≤ (ε / 2) / (m : ℝ) ^ 2 := by
    rw [abs_div, abs_of_nonneg (sq_nonneg (m : ℝ))]
    exact div_le_div_of_nonneg_right (by simpa [Function.comp_def] using hrl_le.le) (sq_nonneg _)
  rw [hsum_cos] at hmod_le
  have htri := abs_add_le
    (b1Sum (funW11 q) m lam -
      ((1 / (2 * Real.pi ^ 2)) *
        ∫ x in (0 : ℝ)..1, (g1 x + g2 x) * Real.cos (((2 * m : ℕ) : ℝ) * Real.pi * x)) /
        (m : ℝ) ^ 2)
    (((1 / (2 * Real.pi ^ 2)) *
      ∫ x in (0 : ℝ)..1, (g1 x + g2 x) * Real.cos (((2 * m : ℕ) : ℝ) * Real.pi * x)) /
      (m : ℝ) ^ 2)
  rw [sub_add_cancel] at htri
  linarith [htri, hmod_le, htail_le, show (ε / 2) / (m : ℝ) ^ 2 + (ε / 2) / (m : ℝ) ^ 2 =
    ε / (m : ℝ) ^ 2 by ring]

end B1Estimates

/-! ### 2. `b₂` Off-Diagonal Third-Order Estimate (``) -/

section B2Estimates

private def invProdOd (m : ℕ) (m₁ : ℤ) : ℝ :=
  if m₁ = 0 ∨ m₁ = -2 * (m : ℤ) then 0 else |(m₁ : ℝ) * (2 * (m : ℝ) + m₁)|⁻¹

private lemma invProdOd_nonneg (m : ℕ) (m₁ : ℤ) : 0 ≤ invProdOd m m₁ := by
  dsimp [invProdOd]; split_ifs <;> positivity

private def equivPairDiffOd : ℤ × ℤ ≃ ℤ × ℤ where
  toFun p := (p.1, p.1 + p.2)
  invFun k := (k.1, k.2 - k.1)
  left_inv p := Prod.ext rfl (by dsimp; ring)
  right_inv k := Prod.ext rfl (by dsimp; ring)

private lemma triple_cosCoeff_o_inv_m (q : W11Unit) :
    ∀ η > 0, ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ {m : ℕ}, m₀ ≤ m → ∀ a b d : ℤ,
      a + b + d = -2 * (m : ℤ) →
      |cosCoeff (funW11 q) a * cosCoeff (funW11 q) b * cosCoeff (funW11 q) d| ≤ η / (m : ℝ) := by
  set M : ℝ := ∫ x in Ioo (0 : ℝ) 1, |funW11 q x|
  have hM_nn : 0 ≤ M := integral_nonneg fun _ ↦ abs_nonneg _
  have hcos_bd : ∀ r : ℤ, |cosCoeff (funW11 q) r| ≤ M := fun r ↦ by
    rw [cosCoeff_def, ← Real.norm_eq_abs]
    have hi := ii_unit_od (integrableOn_funW11 q)
    refine (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans ?_
    have hm := intervalIntegral.integral_mono_on zero_le_one
      (hi.mul_continuousOn (by fun_prop : Continuous fun x ↦ Real.cos ((r : ℝ) * Real.pi * x)
        ).continuousOn).norm hi.norm fun x _ ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
    refine hm.trans_eq ?_
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    simp [M, Real.norm_eq_abs]
  intro η hη
  let δ : ℝ := (2 / 3 : ℝ) * η / (M ^ 2 + 1)
  have hδ_pos : 0 < δ := by positivity
  have hrl := (tendsto_mul_cosCoeff_funW11 q).abs
  rw [abs_zero, cocompact_eq_cofinite] at hrl
  have hev := (hrl.eventually (Metric.ball_mem_nhds 0 hδ_pos))
  rw [Filter.eventually_cofinite] at hev
  let S_bad : Set ℤ := {r : ℤ | ¬ (|((r : ℝ) * cosCoeff (funW11 q) r)| < δ)}
  have hfin : S_bad.Finite := by
    refine hev.subset fun r hr ↦ ?_
    simpa [S_bad, Real.dist_eq, abs_abs] using hr
  obtain ⟨R, hR⟩ : ∃ R : ℕ, ∀ r : ℤ, R ≤ r.natAbs →
      |((r : ℝ) * cosCoeff (funW11 q) r)| < δ := by
    by_cases hne : hfin.toFinset.Nonempty
    · refine ⟨(hfin.toFinset.sup Int.natAbs) + 1, fun r hr ↦ ?_⟩
      by_contra hnot
      have hmem : r ∈ hfin.toFinset := hfin.mem_toFinset.mpr hnot
      have hle := Finset.le_sup (f := Int.natAbs) hmem
      omega
    · refine ⟨1, fun r _ ↦ ?_⟩
      by_contra hnot
      exact hne ⟨r, hfin.mem_toFinset.mpr hnot⟩
  refine ⟨max 1 (2 * R), le_max_left _ _, fun {m} hmm a b d habd ↦ ?_⟩
  have hm1 : 1 ≤ m := (le_max_left 1 (2 * R)).trans hmm
  have hmR : 2 * R ≤ m := (le_max_right 1 (2 * R)).trans hmm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
  have hmax : (2 * m : ℕ) ≤ max a.natAbs (max b.natAbs d.natAbs) * 3 := by
    have h1 : 2 * m ≤ a.natAbs + b.natAbs + d.natAbs := by omega
    have ha : a.natAbs ≤ max a.natAbs (max b.natAbs d.natAbs) := le_max_left _ _
    have hb : b.natAbs ≤ max a.natAbs (max b.natAbs d.natAbs) :=
      (le_max_left _ _).trans (le_max_right _ _)
    have hd : d.natAbs ≤ max a.natAbs (max b.natAbs d.natAbs) :=
      (le_max_right _ _).trans (le_max_right _ _)
    omega
  have hbound_one : ∀ r : ℤ, 2 * m ≤ 3 * r.natAbs →
      |cosCoeff (funW11 q) r| ≤ (3 * δ / 2) / (m : ℝ) := fun r hr ↦ by
    have hrR : R ≤ r.natAbs := by omega
    have hr_pos_nat : 1 ≤ r.natAbs := by omega
    have hr_abs : |(r : ℝ)| = (r.natAbs : ℝ) := by
      rw [← Int.cast_natCast, ← Int.abs_eq_natAbs, Int.cast_abs]
    have hr_pos : 0 < |(r : ℝ)| := by rw [hr_abs]; exact_mod_cast hr_pos_nat
    have hmul : |(r : ℝ)| * |cosCoeff (funW11 q) r| < δ := by
      simpa only [← abs_mul] using hR r hrR
    have hle1 : |cosCoeff (funW11 q) r| ≤ δ / |(r : ℝ)| :=
      (le_div_iff₀ hr_pos).mpr (by linarith [hmul])
    have hr_lb : (2 * (m : ℝ)) / 3 ≤ |(r : ℝ)| := by
      rw [hr_abs]
      have h1 : 2 * (m : ℝ) ≤ 3 * (r.natAbs : ℝ) := by exact_mod_cast hr
      linarith
    refine hle1.trans ((div_le_div_of_nonneg_left hδ_pos.le (by positivity) hr_lb).trans_eq ?_)
    field_simp [hm_pos.ne']
  have hM2_le : (3 * δ / 2) * M ^ 2 ≤ η := by
    dsimp [δ]
    have h1 : (3 * ((2 / 3 : ℝ) * η / (M ^ 2 + 1)) / 2) * M ^ 2 =
        η * (M ^ 2 / (M ^ 2 + 1)) := by ring
    rw [h1]
    exact mul_le_of_le_one_right hη.le ((div_le_one (by positivity)).mpr (by linarith))
  have h_case : ∀ x y z : ℤ, 2 * m ≤ 3 * x.natAbs →
      |cosCoeff (funW11 q) x * cosCoeff (funW11 q) y * cosCoeff (funW11 q) z| ≤ η / (m : ℝ) :=
    fun x y z hx ↦ by
      rw [abs_mul, abs_mul]
      calc (|cosCoeff (funW11 q) x| * |cosCoeff (funW11 q) y|) * |cosCoeff (funW11 q) z|
          ≤ ((3 * δ / 2) / (m : ℝ) * M) * M := by
            gcongr
            · exact hbound_one x hx
            · exact hcos_bd y
            · exact hcos_bd z
        _ = ((3 * δ / 2) * M ^ 2) / (m : ℝ) := by ring
        _ ≤ η / (m : ℝ) := div_le_div_of_nonneg_right hM2_le hm_pos.le
  rcases le_or_gt (max a.natAbs (max b.natAbs d.natAbs)) a.natAbs with ha | ha
  · exact h_case a b d (by omega)
  · rcases le_or_gt (max b.natAbs d.natAbs) b.natAbs with hb | hb
    · exact (h_case b a d (by omega)).trans_eq' (by ring)
    · have hc := h_case d a b (by omega)
      refine hc.trans_eq' ?_; rw [abs_mul, abs_mul, abs_mul, abs_mul]; ring

private lemma log_sq_div_nat_tendsto :
    Tendsto (fun m : ℕ ↦ (Real.log (m : ℝ)) ^ 2 / (m : ℝ)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt ((16 / ε) ^ 2)
  refine ⟨max 1 N, fun m hmm ↦ ?_⟩
  have hm1 : 1 ≤ m := (le_max_left 1 N).trans hmm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
  have hrt_pos : 0 < Real.sqrt (Real.sqrt (m : ℝ)) :=
    Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hm_pos)
  have hlog_eq : Real.log (m : ℝ) = 4 * Real.log (Real.sqrt (Real.sqrt (m : ℝ))) := by
    have h1 := Real.log_pow (Real.sqrt (m : ℝ)) 2
    have h2 := Real.log_pow (Real.sqrt (Real.sqrt (m : ℝ))) 2
    rw [Real.sq_sqrt hm_pos.le] at h1
    rw [Real.sq_sqrt (Real.sqrt_nonneg _)] at h2
    simp only [Nat.cast_ofNat] at h1 h2
    linarith
  have hlog_ub : Real.log (m : ℝ) ≤ 4 * Real.sqrt (Real.sqrt (m : ℝ)) := by
    linarith [Real.log_le_sub_one_of_pos hrt_pos, hlog_eq]
  have hlog_nn : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast hm1)
  have hsq_ub : (Real.log (m : ℝ)) ^ 2 ≤ 16 * Real.sqrt (m : ℝ) := by
    have h1 := pow_le_pow_left₀ hlog_nn hlog_ub 2
    rw [mul_pow, Real.sq_sqrt (Real.sqrt_nonneg _)] at h1
    linarith
  have hdiv_ub : (Real.log (m : ℝ)) ^ 2 / (m : ℝ) ≤ 16 / Real.sqrt (m : ℝ) := by
    rw [div_le_div_iff₀ hm_pos (Real.sqrt_pos.mpr hm_pos)]
    calc (Real.log (m : ℝ)) ^ 2 * Real.sqrt (m : ℝ)
        ≤ (16 * Real.sqrt (m : ℝ)) * Real.sqrt (m : ℝ) :=
          mul_le_mul_of_nonneg_right hsq_ub (Real.sqrt_nonneg _)
      _ = 16 * (m : ℝ) := by rw [mul_assoc, ← sq, Real.sq_sqrt hm_pos.le]
  have hsqrt_gt : 16 / ε < Real.sqrt (m : ℝ) := by
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 16 / ε)]
    exact Real.sqrt_lt_sqrt (by positivity)
      (hN.trans_le (by exact_mod_cast (le_max_right 1 N).trans hmm))
  have hlt : 16 / Real.sqrt (m : ℝ) < ε :=
    (div_lt_iff₀ (Real.sqrt_pos.mpr hm_pos)).mpr (by linarith [(div_lt_iff₀ hε).mp hsqrt_gt])
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (sq_nonneg _) hm_pos.le)]
  exact hdiv_ub.trans_lt hlt

/-- **`Lemma \ref{L2}`, second part (``)**: `b₂(λ_m) = o(m⁻²)` for `q ∈ W^{1,1}(0, 1)`
with `c₀ = 0` (using the repaired partial-sum denominators; generalizes `q(0) = q(1)`). -/
theorem lemma2_b2_asymptotic (q : W11Unit) (hc0 : cosCoeff (funW11 q) 0 = 0) :
    ∀ ε > 0, ∃ m₀ : ℕ, 2 ≤ m₀ ∧ ∀ {m : ℕ} {lam : ℝ} {u u' : ℝ → ℝ}, m₀ ≤ m →
      IsNormalizedDirichletEigenpair (funW11 q) lam u u' m →
      |b2Sum (funW11 q) m lam| ≤ ε / (m : ℝ) ^ 2 := by
  set M : ℝ := ∫ x in Ioo (0 : ℝ) 1, |funW11 q x|
  have hM_nn : 0 ≤ M := integral_nonneg fun _ ↦ abs_nonneg _
  have hcos_bd : ∀ r : ℤ, |cosCoeff (funW11 q) r| ≤ M := fun r ↦ by
    rw [cosCoeff_def, ← Real.norm_eq_abs]
    have hi := ii_unit_od (integrableOn_funW11 q)
    refine (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans ?_
    have hm := intervalIntegral.integral_mono_on zero_le_one
      (hi.mul_continuousOn (by fun_prop : Continuous fun x ↦ Real.cos ((r : ℝ) * Real.pi * x)
        ).continuousOn).norm hi.norm fun x _ ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
    refine hm.trans_eq ?_
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    simp [M, Real.norm_eq_abs]
  let num : ℕ → ℤ × ℤ → ℝ := fun m k ↦
    cosCoeff (funW11 q) k.1 * cosCoeff (funW11 q) (k.2 - k.1) *
      cosCoeff (funW11 q) (2 * (m : ℤ) + k.2)
  have hnum_bd : ∀ m k, |num m k| ≤ M ^ 3 := fun m k ↦ by
    dsimp [num]; rw [abs_mul, abs_mul, show M ^ 3 = M * M * M by ring]
    exact mul_le_mul (mul_le_mul (hcos_bd _) (hcos_bd _) (abs_nonneg _) hM_nn)
      (hcos_bd _) (abs_nonneg _) (mul_nonneg hM_nn hM_nn)
  obtain ⟨C_m10, hCm10_nn, hm10⟩ := sum_inv_mul_two_add_bound
  intro ε hε
  obtain ⟨m₁, hm₁_2, hdd⟩ :=
    double_denom_diff_sum_bound (integrableOn_funW11 q) hc0 num (by positivity) hnum_bd
      (ε / 2) (half_pos hε)
  obtain ⟨m₂, hm₂_1, htrip⟩ := triple_cosCoeff_o_inv_m q (Real.pi ^ 4 * ε / (2 * (C_m10 ^ 2 + 1)))
    (by positivity)
  have hlsq := log_sq_div_nat_tendsto
  rw [Metric.tendsto_atTop] at hlsq
  obtain ⟨m₃, hm₃⟩ := hlsq 1 one_pos
  refine ⟨max m₁ (max m₂ (max m₃ 2)), hm₁_2.trans (le_max_left _ _),
    fun {m lam u u'} hmm hn ↦ ?_⟩
  have hm2 : 2 ≤ m := ((le_max_right m₃ 2).trans (le_max_right _ _)).trans
    ((le_max_right _ _).trans hmm)
  have hm_m2 : m₂ ≤ m := ((le_max_left _ _).trans (le_max_right _ _)).trans hmm
  have hm_m3 : m₃ ≤ m := ((le_max_left m₃ 2).trans (le_max_right _ _)).trans
    ((le_max_right _ _).trans hmm)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
  have hdd_le := hdd ((le_max_left _ _).trans hmm) hn
  dsimp only at hdd_le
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
  have hb2_eq : b2Sum (funW11 q) m lam = ∑' p : ℤ × ℤ, g₁ p := by
    rw [b2Sum_def]; refine tsum_congr fun p ↦ ?_
    rw [b2Term_apply]; dsimp [g₁, num]
    split_ifs <;> [rfl; (simp only [add_sub_cancel_left]; ring_nf)]
  obtain ⟨hinv_sum_raw, hinv_le_raw⟩ := hm10 m hm2
  have hinv_sum : Summable (invProdOd m) := hinv_sum_raw
  have hinv_le : (∑' k : ℤ, invProdOd m k) ≤ C_m10 * (Real.log (m : ℝ) / (m : ℝ)) := hinv_le_raw
  have hinv2_sum : Summable (fun k : ℤ × ℤ ↦ invProdOd m k.1 * invProdOd m k.2) :=
    Summable.mul_of_nonneg hinv_sum hinv_sum (invProdOd_nonneg m) (invProdOd_nonneg m)
  let η : ℝ := Real.pi ^ 4 * ε / (2 * (C_m10 ^ 2 + 1))
  have hnum_o : ∀ k : ℤ × ℤ, |num m k| ≤ η / (m : ℝ) := fun k ↦ by
    dsimp [num]
    rw [← cosCoeff_neg (funW11 q) (2 * (m : ℤ) + k.2)]
    exact htrip hm_m2 k.1 (k.2 - k.1) (-(2 * (m : ℤ) + k.2)) (by ring)
  have hg₀_pt : ∀ k : ℤ × ℤ, ‖g₀ (equivPairDiffOd.symm k)‖ ≤
      ((1 / Real.pi ^ 4) * (η / (m : ℝ))) * (invProdOd m k.1 * invProdOd m k.2) := fun ⟨k₁, k₂⟩ ↦ by
    rw [Real.norm_eq_abs]; dsimp [g₀, equivPairDiffOd]
    rw [show k₁ + (k₂ - k₁) = k₂ by ring]
    split_ifs with hb
    · rw [abs_zero]; exact mul_nonneg (by positivity) (mul_nonneg (invProdOd_nonneg _ _)
        (invProdOd_nonneg _ _))
    · push Not at hb
      have hk1a : k₁ ≠ 0 := hb.1; have hk1b : k₁ ≠ -2 * (m : ℤ) := hb.2.1
      have hk2a : k₂ ≠ 0 := hb.2.2.1; have hk2b : k₂ ≠ -2 * (m : ℤ) := hb.2.2.2
      rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / Real.pi ^ 4), abs_div,
        abs_mul (-((k₁ : ℝ) * (2 * (m : ℝ) + k₁))), abs_neg, abs_neg]
      have hi1 : invProdOd m k₁ = |(k₁ : ℝ) * (2 * (m : ℝ) + k₁)|⁻¹ := by
        dsimp [invProdOd]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_or.mpr ⟨hk1a, hk1b⟩)]
      have hi2 : invProdOd m k₂ = |(k₂ : ℝ) * (2 * (m : ℝ) + k₂)|⁻¹ := by
        dsimp [invProdOd]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_or.mpr ⟨hk2a, hk2b⟩)]
      rw [hi1, hi2, div_eq_mul_inv (|num m (k₁, k₂)|), mul_inv]
      calc (1 / Real.pi ^ 4) *
            (|num m (k₁, k₂)| * (|(k₁ : ℝ) * (2 * (m : ℝ) + k₁)|⁻¹ *
              |(k₂ : ℝ) * (2 * (m : ℝ) + k₂)|⁻¹))
          ≤ (1 / Real.pi ^ 4) *
            ((η / (m : ℝ)) * (|(k₁ : ℝ) * (2 * (m : ℝ) + k₁)|⁻¹ *
              |(k₂ : ℝ) * (2 * (m : ℝ) + k₂)|⁻¹)) := by
            gcongr; exact hnum_o (k₁, k₂)
        _ = _ := by ring
  have hcomp_sum : Summable (fun k : ℤ × ℤ ↦ ‖g₀ (equivPairDiffOd.symm k)‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hg₀_pt (hinv2_sum.mul_left _)
  have hg₀_tsum_le : |∑' p : ℤ × ℤ, g₀ p| ≤ (ε / 2) / (m : ℝ) ^ 2 := by
    rw [← equivPairDiffOd.symm.tsum_eq g₀, ← Real.norm_eq_abs]
    have hinv_nn : 0 ≤ ∑' k : ℤ, invProdOd m k := tsum_nonneg (invProdOd_nonneg m)
    have hlog_sq_1 : (Real.log (m : ℝ)) ^ 2 / (m : ℝ) ≤ 1 := by
      have h := hm₃ m hm_m3
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (sq_nonneg _) hm_pos.le)] at h
      exact h.le
    calc ‖∑' k : ℤ × ℤ, g₀ (equivPairDiffOd.symm k)‖
        ≤ ∑' k : ℤ × ℤ, ‖g₀ (equivPairDiffOd.symm k)‖ := norm_tsum_le_tsum_norm hcomp_sum
      _ ≤ ∑' k : ℤ × ℤ, ((1 / Real.pi ^ 4) * (η / (m : ℝ))) *
            (invProdOd m k.1 * invProdOd m k.2) :=
          hcomp_sum.tsum_le_tsum hg₀_pt (hinv2_sum.mul_left _)
      _ = ((1 / Real.pi ^ 4) * (η / (m : ℝ))) * (∑' k : ℤ, invProdOd m k) ^ 2 := by
          rw [tsum_mul_left, (hinv_sum.tsum_mul_tsum hinv_sum hinv2_sum).symm, sq]
      _ ≤ ((1 / Real.pi ^ 4) * (η / (m : ℝ))) * (C_m10 * (Real.log (m : ℝ) / (m : ℝ))) ^ 2 := by
          gcongr
      _ = ((1 / Real.pi ^ 4) * η * C_m10 ^ 2) *
            ((Real.log (m : ℝ)) ^ 2 / (m : ℝ)) / (m : ℝ) ^ 2 := by ring
      _ ≤ ((1 / Real.pi ^ 4) * η * C_m10 ^ 2) * 1 / (m : ℝ) ^ 2 := by gcongr
      _ ≤ (ε / 2) / (m : ℝ) ^ 2 := by
          gcongr; dsimp [η]
          have h1 : (1 / Real.pi ^ 4) * (Real.pi ^ 4 * ε / (2 * (C_m10 ^ 2 + 1))) *
              C_m10 ^ 2 * 1 = (ε / 2) * (C_m10 ^ 2 / (C_m10 ^ 2 + 1)) := by
            field_simp [Real.pi_ne_zero]
          rw [h1]
          exact mul_le_of_le_one_right (half_pos hε).le ((div_le_one (by positivity)).mpr
            (by linarith))
  have htri := abs_add_le (b2Sum (funW11 q) m lam - ∑' p : ℤ × ℤ, g₀ p) (∑' p : ℤ × ℤ, g₀ p)
  rw [sub_add_cancel] at htri
  rw [hb2_eq] at htri ⊢
  linarith [htri, hdd_le, hg₀_tsum_le, show (ε / 2) / (m : ℝ) ^ 2 + (ε / 2) / (m : ℝ) ^ 2 =
    ε / (m : ℝ) ^ 2 by ring]

/-- **Combined `Lemma \ref{L2}`**: `b₁(λ_m) = o(m⁻²)` and `b₂(λ_m) = o(m⁻²)` simultaneously
for `q ∈ W^{1,1}(0, 1)` with `c₀ = 0` (generalizing `q(0) = q(1)`). -/
theorem lemma2_estimates (q : W11Unit) (hc0 : cosCoeff (funW11 q) 0 = 0) :
    ∀ ε > 0, ∃ m₀ : ℕ, 2 ≤ m₀ ∧ ∀ {m : ℕ} {lam : ℝ} {u u' : ℝ → ℝ}, m₀ ≤ m →
      IsNormalizedDirichletEigenpair (funW11 q) lam u u' m →
      |b1Sum (funW11 q) m lam| ≤ ε / (m : ℝ) ^ 2 ∧
      |b2Sum (funW11 q) m lam| ≤ ε / (m : ℝ) ^ 2 := by
  intro ε hε
  obtain ⟨m₁, hm₁, hb1⟩ := lemma2_b1_asymptotic q hc0 ε hε
  obtain ⟨m₂, hm₂, hb2⟩ := lemma2_b2_asymptotic q hc0 ε hε
  exact ⟨max m₁ m₂, hm₁.trans (le_max_left _ _), fun hmm hn ↦
    ⟨hb1 ((le_max_left _ _).trans hmm) hn, hb2 ((le_max_right _ _).trans hmm) hn⟩⟩

end B2Estimates

end Papers.arxiv_2110_02546

end
