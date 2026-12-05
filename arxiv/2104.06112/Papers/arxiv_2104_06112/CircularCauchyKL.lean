module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuichi Akaoka, Kazuki Okamura, Yoshiki
   Otobe, "Bahadur efficiency of the maximum likelihood estimator and one-step estimator for
   quasi-arithmetic means of the Cauchy distribution", arXiv:2104.06112 (v2),
   https://arxiv.org/abs/2104.06112, DOI: https://doi.org/10.1007/s10463-021-00818-y. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.HasLaw
public import Papers.arxiv_2104_06112.BahadurSlope
public import Papers.arxiv_2104_06112.CauchyKL
public import Papers.arxiv_2104_06112.Defs
public import TauCeti.Probability.Distributions.WrappedCauchy.Density
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import TauCeti.MeasureTheory.Measure.AddCircle
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Distributions.WrappedCauchy.Basic

/-!
# Circular Cauchy Distribution, Möbius Pushforward, KL Divergence, and Circular Bahadur Slope

This module formalizes the Möbius geometry and calculus between the upper half-plane `ℍ` and the
open unit disc `openUnitDisc`, the identification of `circularCauchyMeasure` with the wrapped
Cauchy distribution on `AddCircle (2 * Real.pi)` and its Möbius pushforward to `cauchyUHP`, the
Kullback-Leibler divergence formula (Lemma 5.1), and the exact circular Bahadur slope formula and
quadratic small-radius asymptotics in `arXiv:2104.06112v2` under standard Lean axioms:

* Möbius bijections `mobiusToDisc` and `mobiusFromDisc` (`mobiusFromDiscUHP`), complex derivative
  `hasDerivAt_mobiusToDisc`, exact rational Taylor remainder `mobiusToDisc_sub_deriv_mul`, uniform
  closed-upper-half-plane remainder bound `norm_mobiusToDisc_sub_deriv_mul_le`, and conformal
  Fisher-scaling identity `four_mul_im_sq_mul_norm_deriv_mobiusToDisc_sq`.
* Exact measure-level bridges `map_coe_circularCauchyMeasure_zero` and
  `map_coe_circularCauchyMeasure_eq_wrappedCauchyMeasure` to
  `TauCeti.Probability.wrappedCauchyMeasure`, probability-measure instance
  `isProbabilityMeasure_circularCauchyMeasure`, inverse angular map `realToCircularObs`, and
  pushforward identities `map_realToCircularObs_cauchyUHP` and
  `map_circularToRealObs_circularCauchyMeasure`.
* Lemma 5.1 (`klDiv_circularCauchyMeasure_eq_klDiv_cauchyUHP` and `klDiv_circularCauchyMeasure`),
  exact circular Bahadur slope `circularBahadurSlope_eq` (`circularBahadurSlopeReal_eq`), strict
  inequality `circularBahadurSlope_lt_printedFormula` refuting the sign-flipped radius term in the
  displayed slope formula, and quadratic small-radius asymptotics
  `tendsto_circularBahadurSlopeReal_div_sq` (Eq. (6.11)).

## Main declarations

* `Papers.«arxiv-2104.06112».mobiusToDisc_mem_openUnitDisc`
* `Papers.«arxiv-2104.06112».mobiusToDisc_sub_deriv_mul`
* `Papers.«arxiv-2104.06112».norm_mobiusToDisc_sub_deriv_mul_le`
* `Papers.«arxiv-2104.06112».four_mul_im_sq_mul_norm_deriv_mobiusToDisc_sq`
* `Papers.«arxiv-2104.06112».map_coe_circularCauchyMeasure_eq_wrappedCauchyMeasure`
* `Papers.«arxiv-2104.06112».map_circularToRealObs_circularCauchyMeasure`
* `Papers.«arxiv-2104.06112».klDiv_circularCauchyMeasure`
* `Papers.«arxiv-2104.06112».circularBahadurSlope_eq`
* `Papers.«arxiv-2104.06112».circularBahadurSlope_lt_printedFormula`
* `Papers.«arxiv-2104.06112».tendsto_circularBahadurSlopeReal_div_sq`

## Source correspondence

* Section 5 (`2-LDP-GM-revision.tex`, lines 413–449): `circularCauchyMeasure`, Möbius bijection
  `φ_α`, transformed observations `X_n = φ_α⁻¹(exp(i X̃_n))`, and Lemma 5.1 (lines 434–438).
* Section 6.4 (`2-LDP-GM-revision.tex`, lines 907–960): circular Bahadur slope `b̃(ε, w)`,
  quadratic asymptotics Eq. (6.11) (`\label{tilde-b-order}`), Möbius remainder bounds, and
  conformal scaling identity (line 959).

## Formalization notes

* Proves the exact formula `circularBahadurSlope_eq` with `1 - (‖w‖ - ε) ^ 2` in the denominator
  and proves `circularBahadurSlope_lt_printedFormula` showing that for `w ≠ 0` and
  `0 < ε < 1 - ‖w‖` the true infimum is strictly smaller than the formula printed on line 909
  with `1 - (‖w‖ + ε) ^ 2`; also proves the sharp uniform bound
  `‖deriv (mobiusToDisc α) z‖ ≤ 2 / α.im` on `closedUHP` (line 932 printed `2 Im(α)`); see
  `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2104_06112

open MeasureTheory ProbabilityTheory Complex UpperHalfPlane Filter Topology Set
open scoped ENNReal NNReal Real

local instance instFactTwoPiPos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-! ### Section 5.1: Möbius geometry and calculus between `ℍ` (`closedUHP`) and `openUnitDisc` -/

private theorem sub_conj_self_eq (α : ℍ) :
    (α : ℂ) - starRingEnd ℂ (α : ℂ) = 2 * Complex.I * (α.im : ℂ) := by
  apply Complex.ext
  · simp
  · simp; ring

private theorem sub_conj_self_ne_zero (α : ℍ) :
    (α : ℂ) - starRingEnd ℂ (α : ℂ) ≠ 0 := by
  rw [sub_conj_self_eq]
  have him : (α.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr α.im_pos.ne'
  exact mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) him

private theorem norm_sub_sq_sub_norm_sub_conj_sq (α : ℍ) (z : ℂ) :
    ‖z - starRingEnd ℂ (α : ℂ)‖ ^ 2 - ‖z - (α : ℂ)‖ ^ 2 = 4 * z.im * α.im := by
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im,
    UpperHalfPlane.coe_re, UpperHalfPlane.coe_im, sub_neg_eq_add]
  ring

/-- The Möbius map `mobiusToDisc α` maps the upper half-plane `ℍ` into `openUnitDisc`. -/
theorem mobiusToDisc_mem_openUnitDisc (α z : ℍ) :
    mobiusToDisc α (z : ℂ) ∈ openUnitDisc := by
  rw [mem_openUnitDisc_iff, mobiusToDisc_apply, norm_div]
  have hne : (z : ℂ) - starRingEnd ℂ (α : ℂ) ≠ 0 :=
    sub_conj_ne_zero_of_im_nonneg z.im_pos.le α
  have hpos : 0 < ‖(z : ℂ) - starRingEnd ℂ (α : ℂ)‖ := norm_pos_iff.mpr hne
  rw [div_lt_one hpos]
  have hdiff := norm_sub_sq_sub_norm_sub_conj_sq α (z : ℂ)
  have hpos4 : 0 < 4 * z.im * α.im := mul_pos (mul_pos (by norm_num) z.im_pos) α.im_pos
  have hsq : ‖(z : ℂ) - (α : ℂ)‖ ^ 2 < ‖(z : ℂ) - starRingEnd ℂ (α : ℂ)‖ ^ 2 := by
    simp only [UpperHalfPlane.coe_im] at hdiff
    linarith only [hdiff, hpos4]
  nlinarith only [hsq, norm_nonneg ((z : ℂ) - (α : ℂ)), hpos]

/-- On the closed upper half-plane `closedUHP`, `‖mobiusToDisc α z‖ ≤ 1`. -/
theorem norm_mobiusToDisc_le_one (α : ℍ) {z : ℂ} (hz : z ∈ closedUHP) :
    ‖mobiusToDisc α z‖ ≤ 1 := by
  have hz_im : 0 ≤ z.im := mem_closedUHP_iff.mp hz
  rw [mobiusToDisc_apply, norm_div]
  have hne : z - starRingEnd ℂ (α : ℂ) ≠ 0 := sub_conj_ne_zero_of_im_nonneg hz_im α
  have hpos : 0 < ‖z - starRingEnd ℂ (α : ℂ)‖ := norm_pos_iff.mpr hne
  rw [div_le_one hpos]
  have hdiff := norm_sub_sq_sub_norm_sub_conj_sq α z
  have hnn4 : 0 ≤ 4 * z.im * α.im :=
    mul_nonneg (mul_nonneg (by norm_num) hz_im) α.im_pos.le
  have hsq : ‖z - (α : ℂ)‖ ^ 2 ≤ ‖z - starRingEnd ℂ (α : ℂ)‖ ^ 2 := by
    linarith only [hdiff, hnn4]
  nlinarith only [hsq, norm_nonneg (z - (α : ℂ)), hpos]

/-- `mobiusFromDisc α` is a left inverse to `mobiusToDisc α` away from the pole `conj α`. -/
theorem mobiusFromDisc_mobiusToDisc (α : ℍ) {z : ℂ} (hz : z ≠ starRingEnd ℂ (α : ℂ)) :
    mobiusFromDisc α (mobiusToDisc α z) = z := by
  have hd : z - starRingEnd ℂ (α : ℂ) ≠ 0 := sub_ne_zero.mpr hz
  have hα : (α : ℂ) - starRingEnd ℂ (α : ℂ) ≠ 0 := sub_conj_self_ne_zero α
  rw [mobiusFromDisc_apply, mobiusToDisc_apply]
  have h1w : 1 - (z - (α : ℂ)) / (z - starRingEnd ℂ (α : ℂ)) =
      ((α : ℂ) - starRingEnd ℂ (α : ℂ)) / (z - starRingEnd ℂ (α : ℂ)) := by
    field_simp [hd]
    ring
  rw [h1w]
  field_simp [hd, hα]
  ring

/-- `mobiusFromDisc α` is a right inverse to `mobiusToDisc α` away from `w = 1`. -/
theorem mobiusToDisc_mobiusFromDisc (α : ℍ) {w : ℂ} (hw : w ≠ 1) :
    mobiusToDisc α (mobiusFromDisc α w) = w := by
  have h1w : 1 - w ≠ 0 := sub_ne_zero.mpr hw.symm
  have hα : (α : ℂ) - starRingEnd ℂ (α : ℂ) ≠ 0 := sub_conj_self_ne_zero α
  rw [mobiusToDisc_apply, mobiusFromDisc_apply]
  have hden : ((α : ℂ) - starRingEnd ℂ (α : ℂ) * w) / (1 - w) - starRingEnd ℂ (α : ℂ) =
      ((α : ℂ) - starRingEnd ℂ (α : ℂ)) / (1 - w) := by
    field_simp [h1w]
    ring
  rw [hden]
  field_simp [h1w, hα]
  ring

private theorem ne_one_of_mem_openUnitDisc {w : ℂ} (hw : w ∈ openUnitDisc) : w ≠ 1 := by
  have hw_lt : ‖w‖ < 1 := mem_openUnitDisc_iff.mp hw
  intro h
  rw [h, norm_one] at hw_lt
  exact lt_irrefl _ hw_lt

/-- Right-inverse identity `φ_α(φ_α⁻¹(w)) = w` for the lifted map `mobiusFromDiscUHP α` on
`openUnitDisc`. -/
theorem mobiusToDisc_mobiusFromDiscUHP (α : ℍ) {w : ℂ} (hw : w ∈ openUnitDisc) :
    mobiusToDisc α (mobiusFromDiscUHP α hw : ℂ) = w := by
  rw [coe_mobiusFromDiscUHP]
  exact mobiusToDisc_mobiusFromDisc α (ne_one_of_mem_openUnitDisc hw)

/-- Left-inverse identity `φ_α⁻¹(φ_α(z)) = z` on `ℍ`. -/
theorem mobiusFromDiscUHP_mobiusToDisc (α z : ℍ) :
    mobiusFromDiscUHP α (mobiusToDisc_mem_openUnitDisc α z) = z := by
  ext
  rw [coe_mobiusFromDiscUHP]
  exact mobiusFromDisc_mobiusToDisc α
    (sub_ne_zero.mp (sub_conj_ne_zero_of_im_nonneg z.im_pos.le α))

/-- Complex derivative of `mobiusToDisc α` away from its pole `conj α`. -/
theorem hasDerivAt_mobiusToDisc (α : ℍ) {z : ℂ} (hz : z ≠ starRingEnd ℂ (α : ℂ)) :
    HasDerivAt (mobiusToDisc α)
      ((2 * Complex.I * (α.im : ℂ)) / (z - starRingEnd ℂ (α : ℂ)) ^ 2) z := by
  have hd : z - starRingEnd ℂ (α : ℂ) ≠ 0 := sub_ne_zero.mpr hz
  have hfun : mobiusToDisc α = fun u : ℂ ↦ (u - (α : ℂ)) / (u - starRingEnd ℂ (α : ℂ)) :=
    funext (mobiusToDisc_apply α)
  rw [hfun]
  have hq := ((hasDerivAt_id z).sub_const (α : ℂ)).div
    ((hasDerivAt_id z).sub_const (starRingEnd ℂ (α : ℂ))) hd
  refine hq.congr_deriv ?_
  dsimp only [id]
  have hnum : 1 * (z - starRingEnd ℂ (α : ℂ)) - (z - (α : ℂ)) * 1 =
      (α : ℂ) - starRingEnd ℂ (α : ℂ) := by ring
  rw [hnum, sub_conj_self_eq α]

/-- Formula for `deriv (mobiusToDisc α) z` away from `conj α`. -/
theorem deriv_mobiusToDisc (α : ℍ) {z : ℂ} (hz : z ≠ starRingEnd ℂ (α : ℂ)) :
    deriv (mobiusToDisc α) z =
      (2 * Complex.I * (α.im : ℂ)) / (z - starRingEnd ℂ (α : ℂ)) ^ 2 := by
  exact (hasDerivAt_mobiusToDisc α hz).deriv

/-- Sharp uniform derivative bound `‖deriv (mobiusToDisc α) z‖ ≤ 2 / α.im` on `closedUHP`. -/
theorem norm_deriv_mobiusToDisc_le (α : ℍ) {z : ℂ} (hz : z ∈ closedUHP) :
    ‖deriv (mobiusToDisc α) z‖ ≤ 2 / α.im := by
  have hz_im : 0 ≤ z.im := mem_closedUHP_iff.mp hz
  have hne : z ≠ starRingEnd ℂ (α : ℂ) :=
    sub_ne_zero.mp (sub_conj_ne_zero_of_im_nonneg hz_im α)
  have him : 0 < α.im := α.im_pos
  have hle : α.im ≤ ‖z - starRingEnd ℂ (α : ℂ)‖ :=
    im_le_norm_sub_conj_of_im_nonneg hz_im α
  rw [deriv_mobiusToDisc α hne, norm_div, norm_pow, norm_mul, norm_mul, Complex.norm_ofNat,
    Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg him.le]
  have hsq : α.im ^ 2 ≤ ‖z - starRingEnd ℂ (α : ℂ)‖ ^ 2 :=
    pow_le_pow_left₀ him.le hle 2
  calc
    2 * α.im / ‖z - starRingEnd ℂ (α : ℂ)‖ ^ 2
      ≤ 2 * α.im / α.im ^ 2 :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hsq
    _ = 2 / α.im := by
      field_simp [him.ne']

/-- Exact first-order rational remainder identity for `mobiusToDisc α` around `θ ∈ ℍ`. -/
theorem mobiusToDisc_sub_deriv_mul (α θ : ℍ) {z : ℂ} (hz : z ≠ starRingEnd ℂ (α : ℂ)) :
    mobiusToDisc α z - mobiusToDisc α (θ : ℂ) -
        deriv (mobiusToDisc α) (θ : ℂ) * (z - (θ : ℂ)) =
      -(2 * Complex.I * (α.im : ℂ) * (z - (θ : ℂ)) ^ 2) /
        ((z - starRingEnd ℂ (α : ℂ)) * ((θ : ℂ) - starRingEnd ℂ (α : ℂ)) ^ 2) := by
  have hzd : z - starRingEnd ℂ (α : ℂ) ≠ 0 := sub_ne_zero.mpr hz
  have hθd : (θ : ℂ) - starRingEnd ℂ (α : ℂ) ≠ 0 :=
    sub_conj_ne_zero_of_im_nonneg θ.im_pos.le α
  have hθ_ne : (θ : ℂ) ≠ starRingEnd ℂ (α : ℂ) := sub_ne_zero.mp hθd
  rw [mobiusToDisc_apply, mobiusToDisc_apply, deriv_mobiusToDisc α hθ_ne,
    ← sub_conj_self_eq α]
  field_simp [hzd, hθd]
  ring

/-- Uniform first-order remainder bound on `closedUHP` combining the quadratic bound near `θ`
with linear growth at infinity (`‖z - θ‖ * min 1 ‖z - θ‖`). -/
theorem norm_mobiusToDisc_sub_deriv_mul_le (α θ : ℍ) {z : ℂ} (hz : z ∈ closedUHP) :
    ‖mobiusToDisc α z - mobiusToDisc α (θ : ℂ) -
        deriv (mobiusToDisc α) (θ : ℂ) * (z - (θ : ℂ))‖ ≤
      (4 / ‖(θ : ℂ) - starRingEnd ℂ (α : ℂ)‖ +
        2 / ‖(θ : ℂ) - starRingEnd ℂ (α : ℂ)‖ ^ 2) *
        ‖z - (θ : ℂ)‖ * min 1 ‖z - (θ : ℂ)‖ := by
  have hz_im : 0 ≤ z.im := mem_closedUHP_iff.mp hz
  have him : 0 < α.im := α.im_pos
  have hzd_le : α.im ≤ ‖z - starRingEnd ℂ (α : ℂ)‖ :=
    im_le_norm_sub_conj_of_im_nonneg hz_im α
  have hθd_le : α.im ≤ ‖(θ : ℂ) - starRingEnd ℂ (α : ℂ)‖ :=
    im_le_norm_sub_conj_of_im_nonneg θ.im_pos.le α
  have hzd_pos : 0 < ‖z - starRingEnd ℂ (α : ℂ)‖ := him.trans_le hzd_le
  have hθd_pos : 0 < ‖(θ : ℂ) - starRingEnd ℂ (α : ℂ)‖ := him.trans_le hθd_le
  have hzne : z ≠ starRingEnd ℂ (α : ℂ) :=
    sub_ne_zero.mp (norm_ne_zero_iff.mp hzd_pos.ne')
  rw [mobiusToDisc_sub_deriv_mul α θ hzne, norm_div, norm_neg, norm_mul, norm_mul, norm_mul,
    Complex.norm_ofNat, Complex.norm_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg him.le, norm_pow, norm_mul, norm_pow]
  let D : ℝ := ‖(θ : ℂ) - starRingEnd ℂ (α : ℂ)‖
  let r : ℝ := ‖z - (θ : ℂ)‖
  have hr_nn : 0 ≤ r := norm_nonneg _
  change 2 * α.im * r ^ 2 / (‖z - starRingEnd ℂ (α : ℂ)‖ * D ^ 2) ≤
    (4 / D + 2 / D ^ 2) * r * min 1 r
  rcases le_total r 1 with hr1 | h1r
  · rw [min_eq_right hr1]
    have hden_le : α.im * D ^ 2 ≤ ‖z - starRingEnd ℂ (α : ℂ)‖ * D ^ 2 :=
      mul_le_mul_of_nonneg_right hzd_le (sq_nonneg D)
    have hstep1 : 2 * α.im * r ^ 2 / (‖z - starRingEnd ℂ (α : ℂ)‖ * D ^ 2) ≤
        2 * α.im * r ^ 2 / (α.im * D ^ 2) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hden_le
    have hstep2 : 2 * α.im * r ^ 2 / (α.im * D ^ 2) = (2 / D ^ 2) * r * r := by
      field_simp [him.ne', hθd_pos.ne']
    have hstep3 : (2 / D ^ 2) * r * r ≤ (4 / D + 2 / D ^ 2) * r * r := by
      have hpos4 : 0 ≤ 4 / D := by positivity
      nlinarith only [hpos4, sq_nonneg r]
    exact (hstep1.trans_eq hstep2).trans hstep3
  · rw [min_eq_left h1r, mul_one]
    have htri : r ≤ ‖z - starRingEnd ℂ (α : ℂ)‖ + D := by
      have h := norm_sub_le (z - starRingEnd ℂ (α : ℂ)) ((θ : ℂ) - starRingEnd ℂ (α : ℂ))
      rw [sub_sub_sub_cancel_right] at h
      exact h
    have h2αr : 2 * α.im * r ≤ 2 * D * ‖z - starRingEnd ℂ (α : ℂ)‖ +
        2 * α.im * D := by
      have hmul := mul_le_mul_of_nonneg_left htri (show 0 ≤ 2 * α.im by positivity)
      have hle1 : 2 * α.im * ‖z - starRingEnd ℂ (α : ℂ)‖ ≤
          2 * D * ‖z - starRingEnd ℂ (α : ℂ)‖ := by
        nlinarith only [hθd_le, hzd_pos]
      linarith only [hmul, hle1]
    have hle2 : 2 * α.im * D ≤ 2 * D * ‖z - starRingEnd ℂ (α : ℂ)‖ := by
      nlinarith only [hzd_le, hθd_pos]
    have hnum_le : 2 * α.im * r ^ 2 ≤ 4 * D * ‖z - starRingEnd ℂ (α : ℂ)‖ * r := by
      nlinarith only [h2αr, hle2, hr_nn]
    have hstep1 : 2 * α.im * r ^ 2 / (‖z - starRingEnd ℂ (α : ℂ)‖ * D ^ 2) ≤
        (4 * D * ‖z - starRingEnd ℂ (α : ℂ)‖ * r) /
          (‖z - starRingEnd ℂ (α : ℂ)‖ * D ^ 2) :=
      div_le_div_of_nonneg_right hnum_le (by positivity)
    have hstep2 : (4 * D * ‖z - starRingEnd ℂ (α : ℂ)‖ * r) /
        (‖z - starRingEnd ℂ (α : ℂ)‖ * D ^ 2) = (4 / D) * r := by
      field_simp [hzd_pos.ne', hθd_pos.ne']
    have hstep3 : (4 / D) * r ≤ (4 / D + 2 / D ^ 2) * r :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hr_nn
    exact (hstep1.trans_eq hstep2).trans hstep3

/-- Conformal Fisher-scaling identity `4 Im(φ_α⁻¹(w))² ‖φ_α'(φ_α⁻¹(w))‖² = (1 - ‖w‖²)²` for
`w ∈ openUnitDisc` (Section 6.4, line 959). -/
theorem four_mul_im_sq_mul_norm_deriv_mobiusToDisc_sq (α : ℍ) {w : ℂ}
    (hw : w ∈ openUnitDisc) :
    4 * (mobiusFromDiscUHP α hw).im ^ 2 *
        ‖deriv (mobiusToDisc α) (mobiusFromDisc α w)‖ ^ 2 =
      (1 - ‖w‖ ^ 2) ^ 2 := by
  have hw1 : w ≠ 1 := ne_one_of_mem_openUnitDisc hw
  have h1w : 1 - w ≠ 0 := sub_ne_zero.mpr hw1.symm
  have h1w_norm : ‖1 - w‖ ≠ 0 := norm_ne_zero_iff.mpr h1w
  have him : 0 < α.im := α.im_pos
  have him_eq : (mobiusFromDiscUHP α hw).im = α.im * (1 - ‖w‖ ^ 2) / ‖1 - w‖ ^ 2 := by
    rw [← UpperHalfPlane.coe_im, coe_mobiusFromDiscUHP, im_mobiusFromDisc α hw1]
  have hsub_conj : mobiusFromDisc α w - starRingEnd ℂ (α : ℂ) =
      (2 * Complex.I * (α.im : ℂ)) / (1 - w) := by
    rw [mobiusFromDisc_apply, ← sub_conj_self_eq α]
    field_simp [h1w]
    ring
  have hne_conj : mobiusFromDisc α w ≠ starRingEnd ℂ (α : ℂ) := by
    apply sub_ne_zero.mp
    rw [hsub_conj]
    exact div_ne_zero (sub_conj_self_eq α ▸ sub_conj_self_ne_zero α) h1w
  rw [him_eq, deriv_mobiusToDisc α hne_conj, hsub_conj, norm_div, norm_pow, norm_div,
    norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg him.le]
  field_simp [him.ne', h1w_norm]
  ring

/-! ### Section 5.2: `wrappedCauchyMeasure` bridge and Möbius pushforward to `cauchyUHP` -/

private theorem measurable_liftIco :
    Measurable (fun θ : AddCircle (2 * Real.pi) ↦ (AddCircle.equivIco (2 * Real.pi) 0 θ : ℝ)) :=
  measurable_subtype_coe.comp (AddCircle.measurableEquivIco (2 * Real.pi) 0).measurable

private theorem circularCauchyMeasure_zero_eq_map_haarAddCircle :
    circularCauchyMeasure 0 =
      (AddCircle.haarAddCircle : Measure (AddCircle (2 * Real.pi))).map
        (fun θ ↦ (AddCircle.equivIco (2 * Real.pi) 0 θ : ℝ)) := by
  have hhaar : (AddCircle.haarAddCircle : Measure (AddCircle (2 * Real.pi))) =
      AddCircle.haarAddCircle.withDensity 1 := withDensity_one.symm
  have hmap := AddCircle.map_coe_equivIco_withDensity_haarAddCircle
    (T := 2 * Real.pi) (0 : ℝ) (f := 1)
  have hrest : (volume : Measure ℝ).restrict (Set.Ico 0 (0 + 2 * Real.pi)) =
      volume.restrict (Set.Ico 0 (2 * Real.pi)) := by rw [zero_add]
  rw [← hhaar, hrest] at hmap
  rw [hmap, circularCauchyMeasure_def]
  refine withDensity_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  have hexp : ‖Complex.exp (Complex.I * (x : ℂ))‖ = 1 := by
    rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  dsimp only
  rw [circularCauchyPDF_apply, circularCauchyPDFReal_apply, sub_zero, hexp, norm_zero,
    one_pow, zero_pow two_ne_zero, sub_zero, mul_one, one_div,
    ENNReal.ofReal_inv_of_pos Real.two_pi_pos, Pi.one_apply, mul_one]

/-- At `w = 0`, pushing `circularCauchyMeasure 0` forward to `AddCircle (2 * Real.pi)` yields the
normalized Haar probability measure `AddCircle.haarAddCircle`. -/
theorem map_coe_circularCauchyMeasure_zero :
    (circularCauchyMeasure 0).map ((↑) : ℝ → AddCircle (2 * Real.pi)) =
      AddCircle.haarAddCircle := by
  rw [circularCauchyMeasure_zero_eq_map_haarAddCircle,
    Measure.map_map AddCircle.measurable_mk' measurable_liftIco]
  have hid : (((↑) : ℝ → AddCircle (2 * Real.pi)) ∘
      fun θ : AddCircle (2 * Real.pi) ↦ (AddCircle.equivIco (2 * Real.pi) 0 θ : ℝ)) = id :=
    funext fun θ ↦ AddCircle.coe_equivIco
  rw [hid, Measure.map_id]

/-- For `w ∈ openUnitDisc` with `w ≠ 0`, `circularCauchyMeasure w` is the pushforward to `[0, 2π)`
of `TauCeti.Probability.wrappedCauchyMeasure` with location `Complex.arg w` and scale
`-Real.log ‖w‖`. -/
theorem circularCauchyMeasure_eq_map_wrappedCauchyMeasure {w : ℂ} (hw : w ∈ openUnitDisc)
    (hw0 : w ≠ 0) :
    circularCauchyMeasure w =
      (TauCeti.Probability.wrappedCauchyMeasure (Complex.arg w : AddCircle (2 * Real.pi))
        ⟨-Real.log ‖w‖,
          neg_nonneg.mpr (Real.log_nonpos (norm_nonneg w) (mem_openUnitDisc_iff.mp hw).le)⟩).map
        (fun θ ↦ (AddCircle.equivIco (2 * Real.pi) 0 θ : ℝ)) := by
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  have hw_lt : ‖w‖ < 1 := mem_openUnitDisc_iff.mp hw
  let γ : ℝ≥0 := ⟨-Real.log ‖w‖, neg_nonneg.mpr (Real.log_nonpos hw_pos.le hw_lt.le)⟩
  have hγ_pos : 0 < γ := by
    change 0 < -Real.log ‖w‖
    exact neg_pos.mpr (Real.log_neg hw_pos hw_lt)
  let m : AddCircle (2 * Real.pi) := (Complex.arg w : AddCircle (2 * Real.pi))
  rw [TauCeti.Probability.wrappedCauchyMeasure_eq_withDensity m hγ_pos]
  have hmap := AddCircle.map_coe_equivIco_withDensity_haarAddCircle
    (T := 2 * Real.pi) (0 : ℝ) (f := TauCeti.Probability.wrappedCauchyPDF m γ)
  have hrest : (volume : Measure ℝ).restrict (Set.Ico 0 (0 + 2 * Real.pi)) =
      volume.restrict (Set.Ico 0 (2 * Real.pi)) := by rw [zero_add]
  rw [hrest] at hmap
  rw [hmap, circularCauchyMeasure_def]
  refine withDensity_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  have hexp_γ : Real.exp (-(γ : ℝ)) = ‖w‖ := by
    change Real.exp (-(-Real.log ‖w‖)) = ‖w‖
    rw [neg_neg, Real.exp_log hw_pos]
  have hcos : Real.Angle.cos ((x : AddCircle (2 * Real.pi)) - m) =
      Real.cos (x - Complex.arg w) := by
    dsimp [m]
    rw [← QuotientAddGroup.mk_sub]
    exact Real.Angle.cos_coe (x - Complex.arg w)
  have hnorm_sq : ‖Complex.exp (Complex.I * (x : ℂ)) - w‖ ^ 2 =
      1 + ‖w‖ ^ 2 - 2 * ‖w‖ * Real.cos (x - Complex.arg w) := by
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I w, mul_comm Complex.I (x : ℂ)]
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, add_zero, Real.cos_sub]
    nlinarith [Real.sin_sq_add_cos_sq x, Real.sin_sq_add_cos_sq (Complex.arg w)]
  dsimp only
  rw [circularCauchyPDF_apply, TauCeti.Probability.wrappedCauchyPDF_apply,
    TauCeti.Probability.wrappedCauchyPDFReal_apply, hexp_γ, hcos,
    ← ENNReal.ofReal_inv_of_pos Real.two_pi_pos,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr Real.two_pi_pos.le)]
  congr 1
  rw [circularCauchyPDFReal_apply, hnorm_sq, div_eq_mul_inv, mul_inv]
  ring

/-- Pushing `circularCauchyMeasure w` (`w ∈ openUnitDisc`, `w ≠ 0`) forward to
`AddCircle (2 * Real.pi)` yields `TauCeti.Probability.wrappedCauchyMeasure`. -/
theorem map_coe_circularCauchyMeasure_eq_wrappedCauchyMeasure {w : ℂ} (hw : w ∈ openUnitDisc)
    (hw0 : w ≠ 0) :
    (circularCauchyMeasure w).map ((↑) : ℝ → AddCircle (2 * Real.pi)) =
      TauCeti.Probability.wrappedCauchyMeasure (Complex.arg w : AddCircle (2 * Real.pi))
        ⟨-Real.log ‖w‖,
          neg_nonneg.mpr (Real.log_nonpos (norm_nonneg w) (mem_openUnitDisc_iff.mp hw).le)⟩ := by
  rw [circularCauchyMeasure_eq_map_wrappedCauchyMeasure hw hw0,
    Measure.map_map AddCircle.measurable_mk' measurable_liftIco]
  have hid : (((↑) : ℝ → AddCircle (2 * Real.pi)) ∘
      fun θ : AddCircle (2 * Real.pi) ↦ (AddCircle.equivIco (2 * Real.pi) 0 θ : ℝ)) = id :=
    funext fun θ ↦ AddCircle.coe_equivIco
  rw [hid, Measure.map_id]

/-- Every `circularCauchyMeasure w` with `w ∈ openUnitDisc` is a probability measure on `ℝ`. -/
theorem isProbabilityMeasure_circularCauchyMeasure {w : ℂ} (hw : w ∈ openUnitDisc) :
    IsProbabilityMeasure (circularCauchyMeasure w) := by
  by_cases hw0 : w = 0
  · subst hw0
    rw [circularCauchyMeasure_zero_eq_map_haarAddCircle]
    exact (Measure.isProbabilityMeasure_map_iff measurable_liftIco.aemeasurable).mpr inferInstance
  · rw [circularCauchyMeasure_eq_map_wrappedCauchyMeasure hw hw0]
    exact (Measure.isProbabilityMeasure_map_iff measurable_liftIco.aemeasurable).mpr
      (TauCeti.Probability.isProbabilityMeasure_wrappedCauchyMeasure _ _)

/-- Smooth strictly increasing inverse angular observation map
`y ↦ π + 2 arctan((y - Re α) / Im α)` sending `ℝ` onto `(0, 2π)`. -/
noncomputable def realToCircularObs (α : ℍ) (y : ℝ) : ℝ :=
  Real.pi + 2 * Real.arctan ((y - α.re) / α.im)

theorem realToCircularObs_def (α : ℍ) :
    realToCircularObs α = fun y : ℝ ↦ Real.pi + 2 * Real.arctan ((y - α.re) / α.im) := by rfl

@[simp]
theorem realToCircularObs_apply (α : ℍ) (y : ℝ) :
    realToCircularObs α y = Real.pi + 2 * Real.arctan ((y - α.re) / α.im) := by rfl

/-- Continuity of `realToCircularObs α` on `ℝ`. -/
theorem continuous_realToCircularObs (α : ℍ) : Continuous (realToCircularObs α) := by
  rw [realToCircularObs_def]
  fun_prop

/-- Borel measurability of `circularToRealObs α` on `ℝ`. -/
theorem measurable_circularToRealObs (α : ℍ) : Measurable (circularToRealObs α) := by
  have h : circularToRealObs α = fun x : ℝ ↦
      (mobiusFromDisc α (Complex.exp (Complex.I * (x : ℂ)))).re :=
    funext (circularToRealObs_apply α)
  rw [h]
  simp only [mobiusFromDisc_apply]
  fun_prop

/-- `realToCircularObs α` maps `ℝ` into `Set.Ioo 0 (2 * Real.pi)`. -/
theorem realToCircularObs_mem_Ioo (α : ℍ) (y : ℝ) :
    realToCircularObs α y ∈ Set.Ioo 0 (2 * Real.pi) := by
  rw [realToCircularObs_apply, mem_Ioo]
  have h1 := Real.neg_pi_div_two_lt_arctan ((y - α.re) / α.im)
  have h2 := Real.arctan_lt_pi_div_two ((y - α.re) / α.im)
  constructor <;> linarith

/-- Cayley-angle identity `exp(i * realToCircularObs α y) = mobiusToDisc α y` for all `y ∈ ℝ`. -/
theorem exp_I_mul_realToCircularObs (α : ℍ) (y : ℝ) :
    Complex.exp (Complex.I * (realToCircularObs α y : ℂ)) = mobiusToDisc α (y : ℂ) := by
  have him : 0 < α.im := α.im_pos
  let t : ℝ := (y - α.re) / α.im
  let φ : ℝ := Real.arctan t
  have h1t : 0 < 1 + t ^ 2 := by positivity
  have hq : 0 < (y - α.re) ^ 2 + α.im ^ 2 := by positivity
  have hcos_sq : Real.cos φ ^ 2 = 1 / (1 + t ^ 2) := by
    dsimp [φ]
    rw [Real.cos_arctan, div_pow, one_pow, Real.sq_sqrt h1t.le]
  have hsin_sq : Real.sin φ ^ 2 = t ^ 2 / (1 + t ^ 2) := by
    dsimp [φ]
    rw [Real.sin_arctan, div_pow, Real.sq_sqrt h1t.le]
  have hsin_cos : Real.sin φ * Real.cos φ = t / (1 + t ^ 2) := by
    dsimp [φ]
    rw [Real.sin_arctan, Real.cos_arctan, div_mul_div_comm, mul_one, Real.mul_self_sqrt h1t.le]
  rw [realToCircularObs_apply, mul_comm Complex.I, mobiusToDisc_eq_cayleyKernel]
  apply Complex.ext
  · rw [Complex.exp_ofReal_mul_I_re, ← cayleyKernelRe_apply, cayleyKernelRe_eq]
    change Real.cos (Real.pi + 2 * φ) = ((y - α.re) ^ 2 - α.im ^ 2) / ((y - α.re) ^ 2 + α.im ^ 2)
    rw [Real.cos_add, Real.cos_pi, Real.sin_pi, Real.cos_two_mul', hsin_sq, hcos_sq]
    dsimp [t]
    field_simp [him.ne', h1t.ne', hq.ne']
    ring
  · rw [Complex.exp_ofReal_mul_I_im, ← cayleyKernelIm_apply, cayleyKernelIm_eq]
    change Real.sin (Real.pi + 2 * φ) = -2 * (y - α.re) * α.im / ((y - α.re) ^ 2 + α.im ^ 2)
    rw [Real.sin_add, Real.sin_pi, Real.cos_pi, Real.sin_two_mul, mul_assoc, hsin_cos]
    dsimp [t]
    field_simp [him.ne', h1t.ne', hq.ne']
    ring

/-- `circularToRealObs α` is a left inverse to `realToCircularObs α` on all of `ℝ`. -/
theorem circularToRealObs_realToCircularObs (α : ℍ) (y : ℝ) :
    circularToRealObs α (realToCircularObs α y) = y := by
  rw [circularToRealObs_apply, exp_I_mul_realToCircularObs,
    mobiusFromDisc_mobiusToDisc α (sub_ne_zero.mp (ofReal_sub_conj_ne_zero y α)),
    Complex.ofReal_re]

private theorem exp_I_mul_ne_one_of_mem_Ioo {x : ℝ} (hx : x ∈ Set.Ioo 0 (2 * Real.pi)) :
    Complex.exp (Complex.I * (x : ℂ)) ≠ 1 := by
  intro h
  rw [← Complex.exp_zero, Complex.exp_eq_exp_iff_exists_int] at h
  obtain ⟨k, hk⟩ := h
  have hk' : Complex.I * (x : ℂ) = Complex.I * (((k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) := by
    rw [hk]
    push_cast
    ring
  have him : x = (k : ℝ) * (2 * Real.pi) :=
    Complex.ofReal_injective (mul_left_cancel₀ Complex.I_ne_zero hk')
  have hpi : 0 < 2 * Real.pi := Real.two_pi_pos
  have hk_gt : (-1 : ℝ) < (k : ℝ) := by nlinarith [hx.1, him, hpi]
  have hk_lt : (k : ℝ) < 1 := by nlinarith [hx.2, him, hpi]
  have hk1 : -1 < k := Int.cast_lt.mp (by simpa using hk_gt)
  have hk2 : k < 1 := Int.cast_lt.mp (by simpa using hk_lt)
  have hk0 : k = 0 := by omega
  subst hk0
  simp at him
  linarith [hx.1, him]

/-- For `x ∈ (0, 2π)`, `mobiusFromDisc α (exp(i x))` lies on the real axis (`Im = 0`). -/
theorem im_mobiusFromDisc_exp_I_mul (α : ℍ) {x : ℝ} (hx : x ∈ Set.Ioo 0 (2 * Real.pi)) :
    (mobiusFromDisc α (Complex.exp (Complex.I * (x : ℂ)))).im = 0 := by
  rw [im_mobiusFromDisc α (exp_I_mul_ne_one_of_mem_Ioo hx)]
  have hnorm : ‖Complex.exp (Complex.I * (x : ℂ))‖ = 1 := by
    rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  simp [hnorm]

/-- `realToCircularObs α` is a left inverse to `circularToRealObs α` on `(0, 2π)`. -/
theorem realToCircularObs_circularToRealObs (α : ℍ) {x : ℝ}
    (hx : x ∈ Set.Ioo 0 (2 * Real.pi)) :
    realToCircularObs α (circularToRealObs α x) = x := by
  let w : ℂ := Complex.exp (Complex.I * (x : ℂ))
  have hw1 : w ≠ 1 := exp_I_mul_ne_one_of_mem_Ioo hx
  have hy_coe : ((circularToRealObs α x : ℝ) : ℂ) = mobiusFromDisc α w := by
    apply Complex.ext
    · rw [Complex.ofReal_re, circularToRealObs_apply]
    · rw [Complex.ofReal_im]
      exact (im_mobiusFromDisc_exp_I_mul α hx).symm
  let x' : ℝ := realToCircularObs α (circularToRealObs α x)
  have hexp_eq : Complex.exp (Complex.I * (x' : ℂ)) = Complex.exp (Complex.I * (x : ℂ)) := by
    dsimp [x']
    rw [exp_I_mul_realToCircularObs, hy_coe, mobiusToDisc_mobiusFromDisc α hw1]
  rw [Complex.exp_eq_exp_iff_exists_int] at hexp_eq
  obtain ⟨k, hk⟩ := hexp_eq
  have hk' : Complex.I * (x' : ℂ) = Complex.I * ((x + (k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) := by
    rw [hk]
    push_cast
    ring
  have him : x' = x + (k : ℝ) * (2 * Real.pi) :=
    Complex.ofReal_injective (mul_left_cancel₀ Complex.I_ne_zero hk')
  have hx' : x' ∈ Set.Ioo 0 (2 * Real.pi) := realToCircularObs_mem_Ioo α (circularToRealObs α x)
  have hpi : 0 < 2 * Real.pi := Real.two_pi_pos
  have hk_gt : (-1 : ℝ) < (k : ℝ) := by nlinarith [hx'.1, hx.2, him, hpi]
  have hk_lt : (k : ℝ) < 1 := by nlinarith [hx'.2, hx.1, him, hpi]
  have hk1 : -1 < k := Int.cast_lt.mp (by simpa using hk_gt)
  have hk2 : k < 1 := Int.cast_lt.mp (by simpa using hk_lt)
  have hk0 : k = 0 := by omega
  subst hk0
  simpa [x'] using him

private theorem hasDerivAt_realToCircularObs (α : ℍ) (y : ℝ) :
    HasDerivAt (realToCircularObs α) (2 * α.im / ((y - α.re) ^ 2 + α.im ^ 2)) y := by
  have him : 0 < α.im := α.im_pos
  have hfun : realToCircularObs α = fun z : ℝ ↦ Real.pi + 2 * Real.arctan ((z - α.re) / α.im) :=
    realToCircularObs_def α
  rw [hfun]
  have hlin : HasDerivAt (fun z : ℝ ↦ (z - α.re) / α.im) (1 / α.im) y := by
    simpa [one_div] using ((hasDerivAt_id y).sub_const α.re).div_const α.im
  have harc := (Real.hasDerivAt_arctan ((y - α.re) / α.im)).comp y hlin
  have htot := (harc.const_mul 2).const_add Real.pi
  refine htot.congr_deriv ?_
  have hq : (y - α.re) ^ 2 + α.im ^ 2 ≠ 0 := by positivity
  field_simp [him.ne', hq]
  ring

/-- Pushing `cauchyUHP (mobiusFromDiscUHP α hw)` forward along `realToCircularObs α` recovers
`circularCauchyMeasure w`. -/
theorem map_realToCircularObs_cauchyUHP (α : ℍ) {w : ℂ} (hw : w ∈ openUnitDisc) :
    (cauchyUHP (mobiusFromDiscUHP α hw)).map (realToCircularObs α) =
      circularCauchyMeasure w := by
  let θ : ℍ := mobiusFromDiscUHP α hw
  have hw_eq : w = mobiusToDisc α (θ : ℂ) := (mobiusToDisc_mobiusFromDiscUHP α hw).symm
  have him_α : 0 < α.im := α.im_pos
  have him_θ : 0 < θ.im := θ.im_pos
  let φ : ℝ → ℝ := realToCircularObs α
  let φ' : ℝ → ℝ := fun y ↦ 2 * α.im / ((y - α.re) ^ 2 + α.im ^ 2)
  have hinj : InjOn φ Set.univ := fun y₁ _ y₂ _ h ↦ by
    have h1 := congrArg (circularToRealObs α) h
    dsimp [φ] at h1
    rwa [circularToRealObs_realToCircularObs, circularToRealObs_realToCircularObs] at h1
  have himage : φ '' Set.univ = Set.Ioo 0 (2 * Real.pi) := by
    ext x
    simp only [mem_image, mem_univ, true_and]
    refine ⟨fun ⟨y, hy⟩ ↦ hy ▸ realToCircularObs_mem_Ioo α y,
      fun hx ↦ ⟨circularToRealObs α x, realToCircularObs_circularToRealObs α hx⟩⟩
  have hjac := TauCeti.MeasureTheory.map_withDensity_abs_deriv_mul MeasurableSet.univ
    (φ := φ) (φ' := φ') (f := circularCauchyPDF w)
    (fun y _ ↦ (hasDerivAt_realToCircularObs α y).hasDerivWithinAt) hinj
  rw [Measure.restrict_univ, himage, Measure.restrict_congr_set Ioo_ae_eq_Ico] at hjac
  rw [← circularCauchyMeasure_def w] at hjac
  rw [← hjac, cauchyUHP_eq_withDensity θ]
  refine congrArg (Measure.map φ) (congrArg volume.withDensity (funext fun y ↦ ?_))
  rw [cauchyUHPPDF_apply, circularCauchyPDF_apply]
  have hφ'_pos : 0 < φ' y := by dsimp [φ']; positivity
  rw [abs_of_pos hφ'_pos, ← ENNReal.ofReal_mul hφ'_pos.le]
  congr 1
  rw [cauchyUHPPDFReal_eq_div_norm_sq, circularCauchyPDFReal_apply]
  dsimp [φ]
  rw [exp_I_mul_realToCircularObs α y, hw_eq]
  have hyd : (y : ℂ) - starRingEnd ℂ (α : ℂ) ≠ 0 := ofReal_sub_conj_ne_zero y α
  have hθd : (θ : ℂ) - starRingEnd ℂ (α : ℂ) ≠ 0 :=
    sub_conj_ne_zero_of_im_nonneg him_θ.le α
  have hyd_norm : ‖(y : ℂ) - starRingEnd ℂ (α : ℂ)‖ ≠ 0 := norm_ne_zero_iff.mpr hyd
  have hθd_norm : ‖(θ : ℂ) - starRingEnd ℂ (α : ℂ)‖ ≠ 0 := norm_ne_zero_iff.mpr hθd
  have hyθ_norm : ‖(y : ℂ) - (θ : ℂ)‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (sub_ne_zero.mpr (θ.ne_ofReal y).symm)
  have h1w_sq : 1 - ‖mobiusToDisc α (θ : ℂ)‖ ^ 2 =
      4 * θ.im * α.im / ‖(θ : ℂ) - starRingEnd ℂ (α : ℂ)‖ ^ 2 := by
    rw [mobiusToDisc_apply, norm_div, div_pow]
    have hdiff := norm_sub_sq_sub_norm_sub_conj_sq α (θ : ℂ)
    simp only [UpperHalfPlane.coe_im] at hdiff
    field_simp [hθd_norm]
    linarith only [hdiff]
  have hdiff_mob : mobiusToDisc α (y : ℂ) - mobiusToDisc α (θ : ℂ) =
      (((y : ℂ) - (θ : ℂ)) * (2 * Complex.I * (α.im : ℂ))) /
        (((y : ℂ) - starRingEnd ℂ (α : ℂ)) * ((θ : ℂ) - starRingEnd ℂ (α : ℂ))) := by
    rw [mobiusToDisc_apply, mobiusToDisc_apply, ← sub_conj_self_eq α]
    field_simp [hyd, hθd]
    ring
  have hnorm_diff_sq : ‖mobiusToDisc α (y : ℂ) - mobiusToDisc α (θ : ℂ)‖ ^ 2 =
      4 * α.im ^ 2 * ‖(y : ℂ) - (θ : ℂ)‖ ^ 2 /
        (((y - α.re) ^ 2 + α.im ^ 2) * ‖(θ : ℂ) - starRingEnd ℂ (α : ℂ)‖ ^ 2) := by
    rw [hdiff_mob, norm_div, div_pow, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat,
      Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg him_α.le,
      norm_mul, norm_ofReal_sub_conj y α]
    have hya_sq : ‖(y : ℂ) - (α : ℂ)‖ ^ 2 = (y - α.re) ^ 2 + α.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp [sq]
    rw [mul_pow, mul_pow, mul_pow, hya_sq]
    ring
  have hya_ne : (y - α.re) ^ 2 + α.im ^ 2 ≠ 0 := by positivity
  rw [h1w_sq, hnorm_diff_sq]
  dsimp [φ']
  field_simp [Real.pi_ne_zero, him_α.ne', hya_ne, hθd_norm, hyθ_norm]

/-- Pushing `circularCauchyMeasure w` forward along `circularToRealObs α` yields
`cauchyUHP (mobiusFromDiscUHP α hw)` (Section 5, line 428). -/
theorem map_circularToRealObs_circularCauchyMeasure (α : ℍ) {w : ℂ} (hw : w ∈ openUnitDisc) :
    (circularCauchyMeasure w).map (circularToRealObs α) =
      cauchyUHP (mobiusFromDiscUHP α hw) := by
  rw [← map_realToCircularObs_cauchyUHP α hw,
    Measure.map_map (measurable_circularToRealObs α) (continuous_realToCircularObs α).measurable]
  have hid : circularToRealObs α ∘ realToCircularObs α = id :=
    funext (circularToRealObs_realToCircularObs α)
  rw [hid, Measure.map_id]

/-- `HasLaw` form of the Möbius pushforward from `circularCauchyMeasure w` to
`cauchyUHP (mobiusFromDiscUHP α hw)`. -/
theorem hasLaw_circularToRealObs {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}
    (α : ℍ) {w : ℂ} (hw : w ∈ openUnitDisc) (hX : HasLaw X (circularCauchyMeasure w) P) :
    HasLaw (fun ω ↦ circularToRealObs α (X ω)) (cauchyUHP (mobiusFromDiscUHP α hw)) P := by
  have hmp : MeasurePreserving (circularToRealObs α) (circularCauchyMeasure w)
      (cauchyUHP (mobiusFromDiscUHP α hw)) :=
    ⟨measurable_circularToRealObs α, map_circularToRealObs_circularCauchyMeasure α hw⟩
  exact hmp.fun_comp_hasLaw hX

/-- Alias `HasLaw.circularToRealObs` inside `Papers.«arxiv-2104.06112»`. -/
theorem HasLaw.circularToRealObs {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}
    (α : ℍ) {w : ℂ} (hw : w ∈ openUnitDisc) (hX : HasLaw X (circularCauchyMeasure w) P) :
    HasLaw (fun ω ↦ Papers.arxiv_2104_06112.circularToRealObs α (X ω))
      (cauchyUHP (mobiusFromDiscUHP α hw)) P := by
  exact hasLaw_circularToRealObs α hw hX

/-! ### Section 5.3: Lemma 5.1 — KL divergence of circular Cauchy distributions -/

/-- First equality of Lemma 5.1 (line 437): `circularToRealObs α` preserves Kullback-Leibler
divergence between `circularCauchyMeasure` and `cauchyUHP`. -/
theorem klDiv_circularCauchyMeasure_eq_klDiv_cauchyUHP (α : ℍ) {w₁ w₂ : ℂ}
    (hw₁ : w₁ ∈ openUnitDisc) (hw₂ : w₂ ∈ openUnitDisc) :
    InformationTheory.klDiv (circularCauchyMeasure w₁) (circularCauchyMeasure w₂) =
      InformationTheory.klDiv
        (cauchyUHP (mobiusFromDiscUHP α hw₁))
        (cauchyUHP (mobiusFromDiscUHP α hw₂)) := by
  have : IsProbabilityMeasure (circularCauchyMeasure w₁) :=
    isProbabilityMeasure_circularCauchyMeasure hw₁
  have : IsProbabilityMeasure (circularCauchyMeasure w₂) :=
    isProbabilityMeasure_circularCauchyMeasure hw₂
  refine le_antisymm ?_ ?_
  · rw [← map_realToCircularObs_cauchyUHP α hw₁, ← map_realToCircularObs_cauchyUHP α hw₂]
    exact InformationTheory.klDiv_map_le _ _ (continuous_realToCircularObs α).measurable
  · rw [← map_circularToRealObs_circularCauchyMeasure α hw₁,
      ← map_circularToRealObs_circularCauchyMeasure α hw₂]
    exact InformationTheory.klDiv_map_le _ _ (measurable_circularToRealObs α)

/-- Closed-form Kullback-Leibler divergence formula for `circularCauchyMeasure` on `openUnitDisc`
(second equality of Lemma 5.1, line 437). -/
theorem klDiv_circularCauchyMeasure {w₁ w₂ : ℂ}
    (hw₁ : w₁ ∈ openUnitDisc) (hw₂ : w₂ ∈ openUnitDisc) :
    InformationTheory.klDiv (circularCauchyMeasure w₁) (circularCauchyMeasure w₂) =
      ENNReal.ofReal
        (Real.log (1 + ‖w₁ - w₂‖ ^ 2 / ((1 - ‖w₁‖ ^ 2) * (1 - ‖w₂‖ ^ 2)))) := by
  rw [klDiv_circularCauchyMeasure_eq_klDiv_cauchyUHP UpperHalfPlane.I hw₁ hw₂,
    klDiv_cauchyUHP]
  have hw₁_ne : w₁ ≠ 1 := ne_one_of_mem_openUnitDisc hw₁
  have hw₂_ne : w₂ ≠ 1 := ne_one_of_mem_openUnitDisc hw₂
  have h1w₁ : 1 - w₁ ≠ 0 := sub_ne_zero.mpr hw₁_ne.symm
  have h1w₂ : 1 - w₂ ≠ 0 := sub_ne_zero.mpr hw₂_ne.symm
  have h1w₁_n : ‖1 - w₁‖ ≠ 0 := norm_ne_zero_iff.mpr h1w₁
  have h1w₂_n : ‖1 - w₂‖ ≠ 0 := norm_ne_zero_iff.mpr h1w₂
  have h1w₁_r : 1 - ‖w₁‖ ^ 2 ≠ 0 := by
    have hlt := mem_openUnitDisc_iff.mp hw₁
    have hnn := norm_nonneg w₁
    nlinarith
  have h1w₂_r : 1 - ‖w₂‖ ^ 2 ≠ 0 := by
    have hlt := mem_openUnitDisc_iff.mp hw₂
    have hnn := norm_nonneg w₂
    nlinarith
  have him₁ : (mobiusFromDiscUHP UpperHalfPlane.I hw₁).im =
      (1 - ‖w₁‖ ^ 2) / ‖1 - w₁‖ ^ 2 := by
    rw [← UpperHalfPlane.coe_im, coe_mobiusFromDiscUHP,
      im_mobiusFromDisc UpperHalfPlane.I hw₁_ne, UpperHalfPlane.I_im, one_mul]
  have him₂ : (mobiusFromDiscUHP UpperHalfPlane.I hw₂).im =
      (1 - ‖w₂‖ ^ 2) / ‖1 - w₂‖ ^ 2 := by
    rw [← UpperHalfPlane.coe_im, coe_mobiusFromDiscUHP,
      im_mobiusFromDisc UpperHalfPlane.I hw₂_ne, UpperHalfPlane.I_im, one_mul]
  have hdiff : (mobiusFromDiscUHP UpperHalfPlane.I hw₂ : ℂ) -
      (mobiusFromDiscUHP UpperHalfPlane.I hw₁ : ℂ) =
      (2 * Complex.I * (w₂ - w₁)) / ((1 - w₁) * (1 - w₂)) := by
    rw [coe_mobiusFromDiscUHP, coe_mobiusFromDiscUHP, mobiusFromDisc_apply,
      mobiusFromDisc_apply]
    have hI : ((UpperHalfPlane.I : ℍ) : ℂ) = Complex.I := rfl
    rw [hI, Complex.conj_I]
    field_simp [h1w₁, h1w₂]
    ring
  have hnorm_diff : ‖(mobiusFromDiscUHP UpperHalfPlane.I hw₂ : ℂ) -
      (mobiusFromDiscUHP UpperHalfPlane.I hw₁ : ℂ)‖ ^ 2 =
      4 * ‖w₁ - w₂‖ ^ 2 / (‖1 - w₁‖ ^ 2 * ‖1 - w₂‖ ^ 2) := by
    rw [hdiff, norm_div, div_pow, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I,
      mul_one, norm_sub_rev w₂ w₁, norm_mul, mul_pow, mul_pow]
    ring
  congr 2
  rw [him₁, him₂, hnorm_diff]
  field_simp [h1w₁_n, h1w₂_n, h1w₁_r, h1w₂_r]

/-! ### Section 5.4: Exact circular Bahadur slope, Erratum 4b, and Eq. (6.11) -/

/-- Real-valued circular Bahadur slope `b̃(ε, w).toReal`. -/
noncomputable def circularBahadurSlopeReal (ε : ℝ) (w : ℂ) : ℝ :=
  (circularBahadurSlope ε w).toReal

theorem circularBahadurSlopeReal_def (ε : ℝ) (w : ℂ) :
    circularBahadurSlopeReal ε w = (circularBahadurSlope ε w).toReal := by rfl

/-- Exact closed-form circular Bahadur slope for `w ∈ openUnitDisc` and `0 < ε < 1 + ‖w‖`,
attained radially toward the antipodal boundary along `w' = (‖w‖ - (ε + η)) (w / ‖w‖)` as
`η → 0⁺`. -/
theorem circularBahadurSlope_eq {w : ℂ} (hw : w ∈ openUnitDisc)
    {ε : ℝ} (hε : ε ∈ Set.Ioo 0 (1 + ‖w‖)) :
    circularBahadurSlope ε w =
      ENNReal.ofReal
        (Real.log (1 + ε ^ 2 / ((1 - ‖w‖ ^ 2) * (1 - (‖w‖ - ε) ^ 2)))) := by
  have hw_lt : ‖w‖ < 1 := mem_openUnitDisc_iff.mp hw
  have hw_nn : 0 ≤ ‖w‖ := norm_nonneg w
  have hε_pos : 0 < ε := hε.1
  have hε_lt : ε < 1 + ‖w‖ := hε.2
  have h1w : 0 < 1 - ‖w‖ ^ 2 := by nlinarith
  have h1we : 0 < 1 - (‖w‖ - ε) ^ 2 := by nlinarith
  rw [circularBahadurSlope_def]
  refine le_antisymm ?_ ?_
  · let u : ℂ := if w = 0 then 1 else w / (‖w‖ : ℂ)
    have hu_norm : ‖u‖ = 1 := by
      dsimp [u]
      split_ifs with hw0
      · simp
      · have hwn : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw0
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hw_nn, div_self hwn]
    have hu_mul : (‖w‖ : ℂ) * u = w := by
      dsimp [u]
      split_ifs with hw0
      · simp [hw0]
      · have hwn : (‖w‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hw0)
        exact mul_div_cancel₀ w hwn
    let g : ℝ → ℝ≥0∞ := fun η ↦
      ENNReal.ofReal
        (Real.log (1 + (ε + η) ^ 2 / ((1 - ‖w‖ ^ 2) * (1 - (‖w‖ - (ε + η)) ^ 2))))
    have hg_tend : Tendsto g (𝓝[>] 0)
        (𝓝 (ENNReal.ofReal
          (Real.log (1 + ε ^ 2 / ((1 - ‖w‖ ^ 2) * (1 - (‖w‖ - ε) ^ 2)))))) := by
      have hden0 : (1 - ‖w‖ ^ 2) * (1 - (‖w‖ - (ε + 0)) ^ 2) ≠ 0 := by
        rw [add_zero]; exact (mul_pos h1w h1we).ne'
      have harg0 : 1 + (ε + 0) ^ 2 / ((1 - ‖w‖ ^ 2) * (1 - (‖w‖ - (ε + 0)) ^ 2)) ≠ 0 := by
        rw [add_zero]; positivity
      have hcont : ContinuousAt g 0 := by
        dsimp [g]
        refine ENNReal.continuous_ofReal.continuousAt.comp ?_
        refine ContinuousAt.log ?_ harg0
        refine continuousAt_const.add (ContinuousAt.div ?_ ?_ hden0)
        · exact (continuousAt_const.add continuousAt_id).pow 2
        · exact continuousAt_const.mul
            (continuousAt_const.sub
              ((continuousAt_const.sub (continuousAt_const.add continuousAt_id)).pow 2))
      have hg0 : g 0 = ENNReal.ofReal
          (Real.log (1 + ε ^ 2 / ((1 - ‖w‖ ^ 2) * (1 - (‖w‖ - ε) ^ 2)))) := by
        dsimp [g]; ring_nf
      rw [← hg0]
      exact hcont.tendsto.mono_left nhdsWithin_le_nhds
    refine ge_of_tendsto hg_tend ?_
    have hev_η : Set.Ioo 0 (1 + ‖w‖ - ε) ∈ 𝓝[>] (0 : ℝ) :=
      mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
        ⟨Set.Iio (1 + ‖w‖ - ε), Iio_mem_nhds (by linarith), fun _ hx ↦ ⟨hx.2, hx.1⟩⟩
    filter_upwards [hev_η] with η hη
    have hη_pos : 0 < η := hη.1
    have hη_lt : ε + η < 1 + ‖w‖ := by linarith [hη.2]
    let w' : ℂ := ((‖w‖ - (ε + η) : ℝ) : ℂ) * u
    have hw'_norm : ‖w'‖ = |‖w‖ - (ε + η)| := by
      dsimp [w']
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hu_norm, mul_one]
    have hw'_mem : w' ∈ openUnitDisc := by
      rw [mem_openUnitDisc_iff, hw'_norm, abs_lt]
      constructor <;> linarith
    have hsub : w - w' = ((ε + η : ℝ) : ℂ) * u := by
      have h1 : (‖w‖ : ℂ) * u - ((‖w‖ - (ε + η) : ℝ) : ℂ) * u = ((ε + η : ℝ) : ℂ) * u := by
        push_cast
        ring
      dsimp [w']
      rwa [hu_mul] at h1
    have hdist_eq : ‖w - w'‖ = ε + η := by
      rw [hsub, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith),
        hu_norm, mul_one]
    have hdist : ε < ‖w - w'‖ := by linarith [hdist_eq]
    have hle1 : (⨅ (_ : ε < ‖w - w'‖),
        InformationTheory.klDiv (circularCauchyMeasure w) (circularCauchyMeasure w')) ≤
        InformationTheory.klDiv (circularCauchyMeasure w) (circularCauchyMeasure w') :=
      iInf_le _ hdist
    have hle2 : (⨅ (_ : w' ∈ openUnitDisc) (_ : ε < ‖w - w'‖),
        InformationTheory.klDiv (circularCauchyMeasure w) (circularCauchyMeasure w')) ≤
        InformationTheory.klDiv (circularCauchyMeasure w) (circularCauchyMeasure w') :=
      (iInf_le _ hw'_mem).trans hle1
    have hle : (⨅ (ζ : ℂ) (_ : ζ ∈ openUnitDisc) (_ : ε < ‖w - ζ‖),
        InformationTheory.klDiv (circularCauchyMeasure w) (circularCauchyMeasure ζ)) ≤
        InformationTheory.klDiv (circularCauchyMeasure w) (circularCauchyMeasure w') :=
      (iInf_le _ w').trans hle2
    rw [klDiv_circularCauchyMeasure hw hw'_mem] at hle
    refine hle.trans_eq ?_
    dsimp [g]
    have hw'_sq : ‖w'‖ ^ 2 = (‖w‖ - (ε + η)) ^ 2 := by
      rw [hw'_norm, sq_abs]
    rw [hdist_eq, hw'_sq]
  · refine le_iInf fun w' ↦ le_iInf fun hw' ↦ le_iInf fun hdist ↦ ?_
    rw [klDiv_circularCauchyMeasure hw hw']
    refine ENNReal.ofReal_le_ofReal (Real.log_le_log (by positivity) ?_)
    refine add_le_add_right ?_ 1
    have hw'_lt : ‖w'‖ < 1 := mem_openUnitDisc_iff.mp hw'
    have hw'_nn : 0 ≤ ‖w'‖ := norm_nonneg w'
    have h1w' : 0 < 1 - ‖w'‖ ^ 2 := by nlinarith
    let t : ℝ := ‖w - w'‖
    have ht_pos : 0 < t := hε_pos.trans hdist
    have htri1 : ‖w‖ ≤ t + ‖w'‖ := by
      have h := norm_add_le (w - w') w'
      rw [sub_add_cancel] at h
      exact h
    have htri2 : t ≤ ‖w‖ + ‖w'‖ := norm_sub_le w w'
    have habs_le : |‖w‖ - t| ≤ ‖w'‖ := abs_le.mpr ⟨by linarith, by linarith⟩
    have hsq_le : (‖w‖ - t) ^ 2 ≤ ‖w'‖ ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) habs_le 2
    rw [div_le_div_iff₀ (mul_pos h1w h1we) (mul_pos h1w h1w')]
    have hstep1 : ε ^ 2 * ((1 - ‖w‖ ^ 2) * (1 - ‖w'‖ ^ 2)) ≤
        ε ^ 2 * ((1 - ‖w‖ ^ 2) * (1 - (‖w‖ - t) ^ 2)) := by
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg ε)
      exact mul_le_mul_of_nonneg_left (by linarith only [hsq_le]) h1w.le
    have hstep2 : t ^ 2 * ((1 - ‖w‖ ^ 2) * (1 - (‖w‖ - ε) ^ 2)) -
        ε ^ 2 * ((1 - ‖w‖ ^ 2) * (1 - (‖w‖ - t) ^ 2)) =
        (1 - ‖w‖ ^ 2) * (t - ε) * ((t + ε) * (1 - ‖w‖ ^ 2) + 2 * ‖w‖ * ε * t) := by
      ring
    have hnn_rhs : 0 ≤ (1 - ‖w‖ ^ 2) * (t - ε) *
        ((t + ε) * (1 - ‖w‖ ^ 2) + 2 * ‖w‖ * ε * t) :=
      mul_nonneg (mul_nonneg h1w.le (sub_nonneg.mpr hdist.le)) (by positivity)
    change ε ^ 2 * ((1 - ‖w‖ ^ 2) * (1 - ‖w'‖ ^ 2)) ≤
      t ^ 2 * ((1 - ‖w‖ ^ 2) * (1 - (‖w‖ - ε) ^ 2))
    linarith only [hstep1, hstep2, hnn_rhs]

/-- Real-valued closed form for `circularBahadurSlopeReal ε w` when `w ∈ openUnitDisc` and
`0 < ε < 1 + ‖w‖`. -/
theorem circularBahadurSlopeReal_eq {w : ℂ} (hw : w ∈ openUnitDisc)
    {ε : ℝ} (hε : ε ∈ Set.Ioo 0 (1 + ‖w‖)) :
    circularBahadurSlopeReal ε w =
      Real.log (1 + ε ^ 2 / ((1 - ‖w‖ ^ 2) * (1 - (‖w‖ - ε) ^ 2))) := by
  have hw_lt : ‖w‖ < 1 := mem_openUnitDisc_iff.mp hw
  have hε_pos : 0 < ε := hε.1
  have hε_lt : ε < 1 + ‖w‖ := hε.2
  have h1w : 0 < 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
  have h1we : 0 < 1 - (‖w‖ - ε) ^ 2 := by nlinarith
  rw [circularBahadurSlopeReal_def, circularBahadurSlope_eq hw hε,
    ENNReal.toReal_ofReal (Real.log_nonneg (le_add_of_nonneg_right (by positivity)))]

/-- Refutation of the sign-flipped radius term in the displayed formula on line 909 of
`2-LDP-GM-revision.tex`: for any `w ∈ openUnitDisc` with `w ≠ 0` and `0 < ε < 1 - ‖w‖`,
`circularBahadurSlope ε w` is strictly smaller than the formula with `1 - (‖w‖ + ε) ^ 2`. -/
theorem circularBahadurSlope_lt_printedFormula {w : ℂ} (hw : w ∈ openUnitDisc) (hw0 : w ≠ 0)
    {ε : ℝ} (hε : ε ∈ Set.Ioo 0 (1 - ‖w‖)) :
    circularBahadurSlope ε w <
      ENNReal.ofReal
        (Real.log (1 + ε ^ 2 / ((1 - ‖w‖ ^ 2) * (1 - (‖w‖ + ε) ^ 2)))) := by
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  have hw_lt : ‖w‖ < 1 := mem_openUnitDisc_iff.mp hw
  have hε_pos : 0 < ε := hε.1
  have hε_lt : ε < 1 - ‖w‖ := hε.2
  have hε_mem : ε ∈ Set.Ioo 0 (1 + ‖w‖) := ⟨hε_pos, by linarith⟩
  rw [circularBahadurSlope_eq hw hε_mem]
  have h1w : 0 < 1 - ‖w‖ ^ 2 := by nlinarith
  have hden_plus : 0 < 1 - (‖w‖ + ε) ^ 2 := by nlinarith
  have hden_minus : 0 < 1 - (‖w‖ - ε) ^ 2 := by nlinarith
  have hden_lt : (1 - ‖w‖ ^ 2) * (1 - (‖w‖ + ε) ^ 2) <
      (1 - ‖w‖ ^ 2) * (1 - (‖w‖ - ε) ^ 2) := by
    refine mul_lt_mul_of_pos_left ?_ h1w
    nlinarith
  have hfrac_lt : ε ^ 2 / ((1 - ‖w‖ ^ 2) * (1 - (‖w‖ - ε) ^ 2)) <
      ε ^ 2 / ((1 - ‖w‖ ^ 2) * (1 - (‖w‖ + ε) ^ 2)) :=
    div_lt_div_of_pos_left (sq_pos_of_pos hε_pos) (mul_pos h1w hden_plus) hden_lt
  have hlog_lt : Real.log (1 + ε ^ 2 / ((1 - ‖w‖ ^ 2) * (1 - (‖w‖ - ε) ^ 2))) <
      Real.log (1 + ε ^ 2 / ((1 - ‖w‖ ^ 2) * (1 - (‖w‖ + ε) ^ 2))) :=
    Real.log_lt_log (by positivity) (add_lt_add_right hfrac_lt 1)
  have hlog_pos : 0 < Real.log (1 + ε ^ 2 / ((1 - ‖w‖ ^ 2) * (1 - (‖w‖ + ε) ^ 2))) :=
    Real.log_pos (lt_add_of_pos_right 1 (by positivity))
  exact ENNReal.ofReal_lt_ofReal_iff hlog_pos |>.mpr hlog_lt

/-- Small-radius quadratic asymptotics Eq. (6.11) (`\label{tilde-b-order}`, line 912):
`circularBahadurSlopeReal ε w / ε² → 1 / (1 - ‖w‖²)²` as `ε → 0⁺` for `w ∈ openUnitDisc`. -/
theorem tendsto_circularBahadurSlopeReal_div_sq {w : ℂ} (hw : w ∈ openUnitDisc) :
    Tendsto (fun ε : ℝ ↦ circularBahadurSlopeReal ε w / ε ^ 2)
      (𝓝[>] 0) (𝓝 (1 / (1 - ‖w‖ ^ 2) ^ 2)) := by
  have hw_lt : ‖w‖ < 1 := mem_openUnitDisc_iff.mp hw
  have hw_nn : 0 ≤ ‖w‖ := norm_nonneg w
  have h1w : 0 < 1 - ‖w‖ ^ 2 := by nlinarith
  let u : ℝ → ℝ := fun ε ↦ ε ^ 2 / ((1 - ‖w‖ ^ 2) * (1 - (‖w‖ - ε) ^ 2))
  have hlog_deriv : HasDerivAt (fun t : ℝ ↦ Real.log (1 + t)) 1 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_add 1).log (by norm_num)
  have hslope : Tendsto (fun t : ℝ ↦ (Real.log (1 + t) - Real.log 1) / t) (𝓝[≠] 0) (𝓝 1) := by
    simpa [div_eq_inv_mul] using hlog_deriv.tendsto_slope_zero
  have hden0 : (1 - ‖w‖ ^ 2) * (1 - (‖w‖ - 0) ^ 2) ≠ 0 := by
    rw [sub_zero]; exact (mul_pos h1w h1w).ne'
  have hu_tend0 : Tendsto u (𝓝[>] 0) (𝓝 0) := by
    have hcont : ContinuousAt u 0 := by
      dsimp [u]
      refine ContinuousAt.div (continuousAt_id.pow 2) ?_ hden0
      exact continuousAt_const.mul
        (continuousAt_const.sub ((continuousAt_const.sub continuousAt_id).pow 2))
    have hu0 : u 0 = 0 := by simp [u]
    conv_rhs => rw [← hu0]
    exact hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hev_Ioo : Set.Ioo 0 (1 + ‖w‖) ∈ 𝓝[>] (0 : ℝ) :=
    mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
      ⟨Set.Iio (1 + ‖w‖), Iio_mem_nhds (by linarith), fun _ hx ↦ ⟨hx.2, hx.1⟩⟩
  have hu_nhdsNe : Tendsto u (𝓝[>] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within u hu_tend0 ?_
    filter_upwards [hev_Ioo] with ε hε
    have hε_pos : 0 < ε := hε.1
    have hε_lt : ε < 1 + ‖w‖ := hε.2
    have h1we : 0 < 1 - (‖w‖ - ε) ^ 2 := by nlinarith
    dsimp [u]
    exact ne_of_gt (by positivity)
  have hfac1 : Tendsto (fun ε : ℝ ↦ (Real.log (1 + u ε) - Real.log 1) / u ε)
      (𝓝[>] 0) (𝓝 1) := hslope.comp hu_nhdsNe
  have hfac2 : Tendsto (fun ε : ℝ ↦ 1 / ((1 - ‖w‖ ^ 2) * (1 - (‖w‖ - ε) ^ 2)))
      (𝓝[>] 0) (𝓝 (1 / (1 - ‖w‖ ^ 2) ^ 2)) := by
    have hcont : ContinuousAt
        (fun ε : ℝ ↦ 1 / ((1 - ‖w‖ ^ 2) * (1 - (‖w‖ - ε) ^ 2))) 0 :=
      continuousAt_const.div
        (continuousAt_const.mul
          (continuousAt_const.sub ((continuousAt_const.sub continuousAt_id).pow 2))) hden0
    have hval : 1 / ((1 - ‖w‖ ^ 2) * (1 - (‖w‖ - 0) ^ 2)) = 1 / (1 - ‖w‖ ^ 2) ^ 2 := by
      ring
    rw [← hval]
    exact hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hprod : Tendsto (fun ε : ℝ ↦
      ((Real.log (1 + u ε) - Real.log 1) / u ε) *
        (1 / ((1 - ‖w‖ ^ 2) * (1 - (‖w‖ - ε) ^ 2))))
      (𝓝[>] 0) (𝓝 (1 / (1 - ‖w‖ ^ 2) ^ 2)) := by
    simpa using hfac1.mul hfac2
  refine hprod.congr' ?_
  filter_upwards [hev_Ioo] with ε hε
  have hε_pos : 0 < ε := hε.1
  have hε_lt : ε < 1 + ‖w‖ := hε.2
  have h1we : 0 < 1 - (‖w‖ - ε) ^ 2 := by nlinarith
  rw [circularBahadurSlopeReal_eq hw hε, Real.log_one, sub_zero]
  dsimp [u]
  have hden : (1 - ‖w‖ ^ 2) * (1 - (‖w‖ - ε) ^ 2) ≠ 0 := (mul_pos h1w h1we).ne'
  field_simp [hε_pos.ne', hden]

end Papers.arxiv_2104_06112
