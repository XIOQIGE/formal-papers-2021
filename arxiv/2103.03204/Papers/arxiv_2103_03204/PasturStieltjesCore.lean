module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Alicja Dembczak-Kołodziejczyk and Anna Lytova,
"On the empirical spectral distribution for certain models related to sample covariance matrices
with different correlations", arXiv:2103.03204 (v1), https://arxiv.org/abs/2103.03204. Original
paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.MeasureTheory.Measure.ResolventTransform
public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan

import PaperLib.Probability.SpikedSampleCovariance.GeneralizedMarchenkoPastur
import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure
import TauCeti.Analysis.Complex.Conformal.Vitali
import TauCeti.MeasureTheory.Measure.ResolventTransform.Expansion
import TauCeti.MeasureTheory.Measure.ResolventTransform.Inversion

/-!
# Master Pastur–Stieltjes Fixed-Point Theory and Universal Stieltjes Bounds

Universal denominator bounds off `ℝ` for finite Borel measures, complex-valued Jordan integration
against real signed measures, and existence and strip uniqueness for the master `(c₁, μ)`
Pastur–Stieltjes equation `z f(z) = -1 + c₁ f(z) - f(z)² ∫ (1 + ξ f(z))⁻¹ dμ(ξ)` (`∫ ξ² dμ < ∞`).

## Main declarations

- `Papers.«arxiv-2103.03204».one_add_mul_resolventTransform_ne_zero`,
  `Papers.«arxiv-2103.03204».norm_inv_one_add_mul_resolventTransform_le_of_isFiniteMeasure`,
  `Papers.«arxiv-2103.03204».norm_inv_one_add_mul_resolventTransform_le`,
  `Papers.«arxiv-2103.03204».norm_inv_one_add_mul_resolventTransform_le_div_abs_im`: universal
  Stieltjes denominator nonvanishing and norm bounds off `ℝ`.
- `Papers.«arxiv-2103.03204».SignedMeasure.complexIntegral`: complex Jordan integral with norm
  bound.
- `Papers.«arxiv-2103.03204».weightedSampleStieltjesMeasure`,
  `Papers.«arxiv-2103.03204».resolventTransform_weightedSampleStieltjesMeasure_eq`,
  `Papers.«arxiv-2103.03204».eq_weightedSampleStieltjesMeasure_of_strip`,
  `Papers.«arxiv-2103.03204».existsUnique_weightedSampleStieltjesMeasure`: master `(c₁, μ)`
  Pastur–Stieltjes probability measure, vertical asymptotic, and strip uniqueness across finite
  Borel measures.

## Source correspondence

- `main.tex`: `Eq. (2.1)` and the master fixed-point theory
  underlying `Eq. (1.11)` and `Lemma 2.1`.

## Formalization notes

- Statement discrepancy / formalization notes:
  1. For general finite Borel measures `N`, Cauchy–Schwarz in `Eq. (2.1)` yields
     `|1 + ξ f(z)|⁻¹ ≤ max(2, 4 N(ℝ) |ξ| / |Im z|)` (`max(2, 4 |ξ| / |Im z|)` when `N(ℝ) ≤ 1`).
  2. The positive-weight bound `|1 + ξ f(z)|⁻¹ ≤ |z| / |Im z|` (`0 ≤ ξ`) uses `N` carried by
     `[0, ∞)` (`Im z · Im (z f(z)) ≥ 0`), failing at `N = δ_{-2}`, `ξ = 5/2`, `z = i`.
-/

public section

open Complex Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ComplexConjugate ENNReal NNReal Real

namespace Papers.arxiv_2103_03204


section DenominatorBounds

private lemma integral_sq_ge_of_finiteMeasure {N : Measure ℝ} [IsFiniteMeasure N]
    {g : ℝ → ℝ} (hg : Integrable g N) (hg2 : Integrable (fun x ↦ g x ^ 2) N) :
    (∫ x, g x ∂N) ^ 2 ≤ N.real Set.univ * ∫ x, g x ^ 2 ∂N := by
  set P := N.real Set.univ; set Q := ∫ x, g x ∂N; set R := ∫ x, g x ^ 2 ∂N
  have hquad : ∀ a b : ℝ, 0 ≤ a ^ 2 * P - 2 * a * b * Q + b ^ 2 * R := fun a b ↦ by
    have hnn : 0 ≤ ∫ x, (a - b * g x) ^ 2 ∂N := integral_nonneg fun _ ↦ sq_nonneg _
    have h1 := integrable_const (μ := N) (a ^ 2); have h2 := hg.const_mul (2 * a * b)
    have hadd : ∫ x, (a ^ 2 - 2 * a * b * g x) + b ^ 2 * g x ^ 2 ∂N =
        (∫ x, a ^ 2 - 2 * a * b * g x ∂N) + ∫ x, b ^ 2 * g x ^ 2 ∂N :=
      integral_add (h1.sub h2) (hg2.const_mul (b ^ 2))
    rw [integral_congr_ae (ae_of_all _ fun x ↦ (by ring :
        (a - b * g x) ^ 2 = (a ^ 2 - 2 * a * b * g x) + b ^ 2 * g x ^ 2)), hadd,
      integral_sub h1 h2, integral_const, smul_eq_mul, mul_comm P (a ^ 2), integral_const_mul,
      integral_const_mul] at hnn; exact hnn
  rcases (integral_nonneg fun _ ↦ sq_nonneg (g _) : 0 ≤ R).eq_or_lt with hR0 | hRpos
  · have hR_eq : R = 0 := hR0.symm
    have hQ0 : Q = 0 := by_contra fun hQne ↦ by
      have h1 := hquad 1 ((P + 1) / (2 * Q)); rw [hR_eq, mul_zero, add_zero] at h1
      have : 2 * 1 * ((P + 1) / (2 * Q)) * Q = P + 1 := by field_simp
      linarith
    rw [hQ0, hR_eq]; norm_num
  · have := hquad R Q; nlinarith

private lemma lower_bound_one_add_mul_resolventTransform (N : Measure ℝ) [IsFiniteMeasure N]
    (ξ : ℝ) {z : ℂ} (hz : z.im ≠ 0) :
    (max 2 (4 * N.real Set.univ * |ξ| / |z.im|))⁻¹ ≤
      ‖1 + (ξ : ℂ) * resolventTransform N z‖ := by
  set w := resolventTransform N z; have hz_abs : 0 < |z.im| := abs_pos.mpr hz
  by_cases hsmall : ‖(ξ : ℂ) * w‖ < 1 / 2
  · have htri : (1 : ℝ) / 2 ≤ ‖1 + (ξ : ℂ) * w‖ := by
      have h1 := norm_sub_norm_le (1 : ℂ) (-((ξ : ℂ) * w))
      rw [sub_neg_eq_add, norm_neg, norm_one] at h1; linarith
    exact (inv_anti₀ (by norm_num) (le_max_left 2 _)).trans (by norm_num; exact htri)
  · push Not at hsmall; rw [norm_mul, norm_real, Real.norm_eq_abs] at hsmall
    have hξ_pos : 0 < |ξ| := by_contra fun hle ↦ by
      rw [le_antisymm (not_lt.mp hle) (abs_nonneg _), zero_mul] at hsmall; norm_num at hsmall
    let g : ℝ → ℝ := fun x ↦ ‖resolvent (R := ℝ) z x‖
    have hg_cont : Continuous g := continuous_norm.comp (Complex.continuous_resolvent_real hz)
    have hg_int : Integrable g N := Integrable.of_bound hg_cont.aestronglyMeasurable |z.im|⁻¹
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
        exact Complex.norm_resolvent_real_le z x hz)
    have hg2_int : Integrable (fun x ↦ g x ^ 2) N :=
      Integrable.of_bound (hg_cont.pow 2).aestronglyMeasurable (|z.im|⁻¹ ^ 2)
        (ae_of_all _ fun x ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          exact pow_le_pow_left₀ (norm_nonneg _) (Complex.norm_resolvent_real_le z x hz) 2)
    have hw_le : ‖w‖ ≤ ∫ x, g x ∂N := by
      dsimp only [w]; rw [resolventTransform_apply]; exact norm_integral_le_integral_norm _
    have hsq : 1 / 4 ≤ ξ ^ 2 * (N.real Set.univ * ∫ x, g x ^ 2 ∂N) := by
      have hmul := pow_le_pow_left₀ (by norm_num)
        (hsmall.trans (mul_le_mul_of_nonneg_left hw_le (abs_nonneg ξ))) 2
      rw [mul_pow, sq_abs] at hmul
      exact (by norm_num : (1 : ℝ) / 4 ≤ (1 / 2) ^ 2).trans (hmul.trans
        (mul_le_mul_of_nonneg_left (integral_sq_ge_of_finiteMeasure hg_int hg2_int) (sq_nonneg ξ)))
    have hN_pos : 0 < N.real Set.univ := by_contra fun hle ↦ by
      rw [le_antisymm (not_lt.mp hle) measureReal_nonneg, zero_mul, mul_zero] at hsq
      norm_num at hsq
    have hg2_eq : ∀ x : ℝ, g x ^ 2 = ((x - z.re) ^ 2 + z.im ^ 2)⁻¹ := fun x ↦ by
      simp only [g, resolvent, Ring.inverse_eq_inv', Complex.coe_algebraMap, norm_inv, inv_pow,
        ← Complex.normSq_eq_norm_sq]; congr 1; simp [Complex.normSq_apply, sq]
    have him_eq : |(1 + (ξ : ℂ) * w).im| = |ξ| * |z.im| * ∫ x, g x ^ 2 ∂N := by
      have h2 : w.im = z.im * ∫ x, g x ^ 2 ∂N := by
        dsimp only [w]; rw [im_resolventTransform, ← integral_const_mul]
        exact integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only; rw [hg2_eq x, div_eq_mul_inv])
      rw [(by simp : (1 + (ξ : ℂ) * w).im = ξ * w.im), h2, ← mul_assoc, abs_mul, abs_mul,
        abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
    have hlower : |z.im| / (4 * N.real Set.univ * |ξ|) ≤ ‖1 + (ξ : ℂ) * w‖ := by
      refine (le_of_le_of_eq ?_ him_eq.symm).trans (Complex.abs_im_le_norm _)
      rw [div_le_iff₀ (by positivity)]
      have hmul := mul_le_mul_of_nonneg_left hsq (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hz_abs.le)
      have hξ2 : |ξ| * |ξ| = ξ ^ 2 := by rw [← sq, sq_abs]
      linarith [show 4 * |z.im| * (ξ ^ 2 * (N.real Set.univ * ∫ x, g x ^ 2 ∂N)) =
        (|ξ| * |z.im| * ∫ x, g x ^ 2 ∂N) * (4 * N.real Set.univ * |ξ|) by rw [← hξ2]; ring]
    exact ((inv_anti₀ (by positivity) (le_max_right 2 _)).trans_eq (inv_div _ _)).trans hlower

/-- Nonvanishing of `1 + ξ * resolventTransform N z` for finite Borel `N` and `z.im ≠ 0`. -/
theorem one_add_mul_resolventTransform_ne_zero (N : Measure ℝ) [IsFiniteMeasure N]
    (ξ : ℝ) {z : ℂ} (hz : z.im ≠ 0) : 1 + (ξ : ℂ) * resolventTransform N z ≠ 0 :=
  norm_pos_iff.mp <| (inv_pos.mpr (lt_of_lt_of_le (by norm_num) (le_max_left _ _))).trans_le
    (lower_bound_one_add_mul_resolventTransform N ξ hz)

/-- Universal Stieltjes denominator bound for any finite Borel measure `N` on `ℝ` and `z.im ≠ 0`. -/
theorem norm_inv_one_add_mul_resolventTransform_le_of_isFiniteMeasure
    (N : Measure ℝ) [IsFiniteMeasure N] (ξ : ℝ) {z : ℂ} (hz : z.im ≠ 0) :
    ‖(1 + (ξ : ℂ) * resolventTransform N z)⁻¹‖ ≤ max 2 (4 * N.real Set.univ * |ξ| / |z.im|) := by
  rw [norm_inv]
  exact (inv_anti₀ (inv_pos.mpr (lt_of_lt_of_le (by norm_num) (le_max_left _ _)))
    (lower_bound_one_add_mul_resolventTransform N ξ hz)).trans_eq (inv_inv _)

/-- Universal Stieltjes denominator bound when `N.real Set.univ ≤ 1` and `z.im ≠ 0`. -/
theorem norm_inv_one_add_mul_resolventTransform_le {N : Measure ℝ} [IsFiniteMeasure N]
    (hN : N.real Set.univ ≤ 1) (ξ : ℝ) {z : ℂ} (hz : z.im ≠ 0) :
    ‖(1 + (ξ : ℂ) * resolventTransform N z)⁻¹‖ ≤ max 2 (4 * |ξ| / |z.im|) :=
  (norm_inv_one_add_mul_resolventTransform_le_of_isFiniteMeasure N ξ hz).trans <|
    max_le_max le_rfl <| div_le_div_of_nonneg_right (by nlinarith [abs_nonneg ξ]) (abs_nonneg z.im)

/-- Universal Stieltjes denominator bound for any Borel probability measure `N` on `ℝ`. -/
theorem norm_inv_one_add_mul_resolventTransform_le_of_isProbabilityMeasure
    (N : Measure ℝ) [IsProbabilityMeasure N] (ξ : ℝ) {z : ℂ} (hz : z.im ≠ 0) :
    ‖(1 + (ξ : ℂ) * resolventTransform N z)⁻¹‖ ≤ max 2 (4 * |ξ| / |z.im|) :=
  norm_inv_one_add_mul_resolventTransform_le (by simp) ξ hz

/-- Positive-weight bound `‖(1 + ξ * m_N(z))⁻¹‖ ≤ ‖z‖ / |z.im|` for `N` carried by `[0, ∞)`. -/
theorem norm_inv_one_add_mul_resolventTransform_le_div_abs_im
    {N : Measure ℝ} [IsFiniteMeasure N] (hN : ∀ᵐ x ∂N, 0 ≤ x)
    {ξ : ℝ} (hξ : 0 ≤ ξ) {z : ℂ} (hz : z.im ≠ 0) :
    ‖(1 + (ξ : ℂ) * resolventTransform N z)⁻¹‖ ≤ ‖z‖ / |z.im| := by
  have hz_abs : 0 < |z.im| := abs_pos.mpr hz
  have hz_norm : 0 < ‖z‖ := hz_abs.trans_le (Complex.abs_im_le_norm z)
  have hint := (integrable_resolvent_of_im_ne_zero (μ := N) hz).const_mul z
  have him_pt : ∀ x : ℝ, (z * resolvent (R := ℝ) z x).im =
      z.im * (x / ((x - z.re) ^ 2 + z.im ^ 2)) := fun x ↦ by
    have hden : (x - z.re) ^ 2 + z.im ^ 2 ≠ 0 := by positivity
    have hns : Complex.normSq ((x : ℂ) - z) = (x - z.re) ^ 2 + z.im ^ 2 := by
      simp [Complex.normSq_apply, sq]
    simp only [resolvent, Ring.inverse_eq_inv', Complex.coe_algebraMap, mul_im, inv_re, inv_im,
      sub_re, sub_im, ofReal_re, ofReal_im, zero_sub, neg_neg, hns]; field_simp [hden]; ring
  let J : ℝ := ∫ x : ℝ, x / ((x - z.re) ^ 2 + z.im ^ 2) ∂N
  have hJ_nn : 0 ≤ J := integral_nonneg_of_ae <| hN.mono fun x hx ↦ div_nonneg hx (by positivity)
  have him_prod : (z * (1 + (ξ : ℂ) * resolventTransform N z)).im = z.im * (1 + ξ * J) := by
    have h1 : z * (1 + (ξ : ℂ) * resolventTransform N z) =
        z + (ξ : ℂ) * ∫ x : ℝ, z * resolvent (R := ℝ) z x ∂N := by
      rw [resolventTransform_apply, integral_const_mul]; ring
    have hswap : (∫ x : ℝ, z * resolvent (R := ℝ) z x ∂N).im =
        ∫ x : ℝ, (z * resolvent (R := ℝ) z x).im ∂N := by
      simpa using (Complex.imCLM.integral_comp_comm hint).symm
    rw [h1, add_im, im_ofReal_mul, hswap]; simp_rw [him_pt]; rw [integral_const_mul]; ring
  have hlower : |z.im| ≤ ‖z‖ * ‖1 + (ξ : ℂ) * resolventTransform N z‖ := by
    rw [← norm_mul]
    refine (le_trans ?_ (le_of_eq (congrArg abs him_prod.symm))).trans (Complex.abs_im_le_norm _)
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1 + ξ * J)]; nlinarith [mul_nonneg hξ hJ_nn]
  have hden_pos : 0 < ‖1 + (ξ : ℂ) * resolventTransform N z‖ := by_contra fun hle ↦ by
    rw [le_antisymm (not_lt.mp hle) (norm_nonneg _), mul_zero] at hlower; linarith
  rw [norm_inv, inv_le_comm₀ hden_pos (div_pos hz_norm hz_abs), inv_div]
  exact (div_le_iff₀' hz_norm).mpr hlower

/-- Sharpness witness showing `‖z‖ / |z.im| < ‖(1 + ξ * m_N(z))⁻¹‖` at `N = δ_{-2}`, `ξ = 5 / 2`. -/
theorem not_norm_inv_one_add_mul_resolventTransform_le_div_abs_im_dirac_neg_two :
    ‖(I : ℂ)‖ / |(I : ℂ).im| <
      ‖(1 + ((5 / 2 : ℝ) : ℂ) * resolventTransform (Measure.dirac (-2 : ℝ)) I)⁻¹‖ := by
  rw [resolventTransform_dirac]
  have hval : (1 + ((5 / 2 : ℝ) : ℂ) * resolvent (R := ℝ) I (-2 : ℝ))⁻¹ = -2 * I := by
    simp only [resolvent, Ring.inverse_eq_inv', Complex.coe_algebraMap]
    apply Complex.ext <;> simp [Complex.inv_re, Complex.inv_im, Complex.normSq_apply] <;> norm_num
  rw [hval, norm_I, I_im, abs_one, div_one, norm_mul, norm_neg, norm_ofNat, norm_I, mul_one]
  norm_num

end DenominatorBounds

namespace SignedMeasure

/-- Complex-valued integral `∫ g dws⁺ - ∫ g dws⁻` against a real signed measure `ws`. -/
noncomputable def complexIntegral (ws : SignedMeasure ℝ) (g : ℝ → ℂ) : ℂ :=
  ∫ ξ, g ξ ∂ws.toJordanDecomposition.posPart - ∫ ξ, g ξ ∂ws.toJordanDecomposition.negPart

/-- Definitional expansion of `SignedMeasure.complexIntegral` in terms of Jordan parts. -/
theorem complexIntegral_def (ws : SignedMeasure ℝ) (g : ℝ → ℂ) :
    complexIntegral ws g =
      ∫ ξ, g ξ ∂ws.toJordanDecomposition.posPart - ∫ ξ, g ξ ∂ws.toJordanDecomposition.negPart :=
  (rfl)

@[simp, grind =] theorem complexIntegral_zero_left (g : ℝ → ℂ) :
    complexIntegral (0 : SignedMeasure ℝ) g = 0 := by
  simp [complexIntegral_def, MeasureTheory.SignedMeasure.toJordanDecomposition_zero]

@[simp, grind =] theorem complexIntegral_zero_right (ws : SignedMeasure ℝ) :
    complexIntegral ws 0 = 0 := by simp [complexIntegral_def]

@[simp, grind =] theorem complexIntegral_neg_left (ws : SignedMeasure ℝ) (g : ℝ → ℂ) :
    complexIntegral (-ws) g = -complexIntegral ws g := by
  simp [complexIntegral_def, MeasureTheory.SignedMeasure.toJordanDecomposition_neg, neg_sub]

@[simp, grind =] theorem complexIntegral_neg (ws : SignedMeasure ℝ) (g : ℝ → ℂ) :
    complexIntegral ws (-g) = -complexIntegral ws g := by
  simp only [complexIntegral_def, Pi.neg_apply, integral_neg]; ring

@[simp] theorem complexIntegral_neg_right (ws : SignedMeasure ℝ) (g : ℝ → ℂ) :
    complexIntegral ws (fun ξ ↦ -g ξ) = -complexIntegral ws g := complexIntegral_neg ws g

@[simp] theorem complexIntegral_const_mul (ws : SignedMeasure ℝ) (c : ℂ) (g : ℝ → ℂ) :
    complexIntegral ws (fun ξ ↦ c * g ξ) = c * complexIntegral ws g := by
  simp only [complexIntegral_def, integral_const_mul, mul_sub]

@[simp] theorem complexIntegral_mul_const (ws : SignedMeasure ℝ) (g : ℝ → ℂ) (c : ℂ) :
    complexIntegral ws (fun ξ ↦ g ξ * c) = complexIntegral ws g * c := by
  simp only [complexIntegral_def, integral_mul_const, sub_mul]

/-- Additivity of `SignedMeasure.complexIntegral` for total-variation integrable functions. -/
theorem complexIntegral_add (ws : SignedMeasure ℝ) {g₁ g₂ : ℝ → ℂ}
    (hg₁ : Integrable g₁ ws.totalVariation) (hg₂ : Integrable g₂ ws.totalVariation) :
    complexIntegral ws (fun ξ ↦ g₁ ξ + g₂ ξ) =
      complexIntegral ws g₁ + complexIntegral ws g₂ := by
  rw [MeasureTheory.SignedMeasure.totalVariation] at hg₁ hg₂
  rw [complexIntegral_def, integral_add hg₁.left_of_add_measure hg₂.left_of_add_measure,
    integral_add hg₁.right_of_add_measure hg₂.right_of_add_measure, complexIntegral_def,
    complexIntegral_def]; ring

/-- Subtraction linearity of `SignedMeasure.complexIntegral` for total-variation integrable `gᵢ`. -/
theorem complexIntegral_sub (ws : SignedMeasure ℝ) {g₁ g₂ : ℝ → ℂ}
    (hg₁ : Integrable g₁ ws.totalVariation) (hg₂ : Integrable g₂ ws.totalVariation) :
    complexIntegral ws (fun ξ ↦ g₁ ξ - g₂ ξ) =
      complexIntegral ws g₁ - complexIntegral ws g₂ := by
  simpa only [Pi.neg_apply, ← sub_eq_add_neg, complexIntegral_neg] using
    complexIntegral_add ws hg₁ hg₂.neg

@[simp] theorem complexIntegral_const (ws : SignedMeasure ℝ) (c : ℂ) :
    complexIntegral ws (fun _ ↦ c) = (ws Set.univ : ℂ) * c := by
  rw [complexIntegral_def, integral_const, integral_const,
    ws.apply_eq_posPart_real_sub_negPart_real MeasurableSet.univ, ofReal_sub, real_smul, real_smul,
    sub_mul]

@[simp] theorem complexIntegral_conj (ws : SignedMeasure ℝ) (g : ℝ → ℂ) :
    complexIntegral ws (fun ξ ↦ conj (g ξ)) = conj (complexIntegral ws g) := by
  rw [complexIntegral_def, complexIntegral_def, map_sub, integral_conj, integral_conj]

private lemma toJordanDecomposition_toSignedMeasure_measure (μ : Measure ℝ) [IsFiniteMeasure μ] :
    μ.toSignedMeasure.toJordanDecomposition = ⟨μ, 0, Measure.MutuallySingular.zero_right⟩ :=
  MeasureTheory.SignedMeasure.toJordanDecomposition_eq
    (by ext E hE; simp [JordanDecomposition.toSignedMeasure])

@[simp, grind =] theorem totalVariation_toSignedMeasure (μ : Measure ℝ) [IsFiniteMeasure μ] :
    μ.toSignedMeasure.totalVariation = μ := by
  rw [MeasureTheory.SignedMeasure.totalVariation, toJordanDecomposition_toSignedMeasure_measure,
    add_zero]

@[simp, grind =] theorem complexIntegral_toSignedMeasure (μ : Measure ℝ) [IsFiniteMeasure μ]
    (g : ℝ → ℂ) : complexIntegral μ.toSignedMeasure g = ∫ ξ, g ξ ∂μ := by
  rw [complexIntegral_def, toJordanDecomposition_toSignedMeasure_measure]; simp

/-- Evaluation of `SignedMeasure.complexIntegral` on `(Measure.dirac a).toSignedMeasure`. -/
@[grind =] theorem complexIntegral_toSignedMeasure_dirac (a : ℝ) (g : ℝ → ℂ) :
    complexIntegral (Measure.dirac a).toSignedMeasure g = g a := by
  rw [complexIntegral_toSignedMeasure, integral_dirac]

@[simp, grind =] theorem complexIntegral_smul_real (r : ℝ) (ws : SignedMeasure ℝ) (g : ℝ → ℂ) :
    complexIntegral (r • ws) g = (r : ℂ) * complexIntegral ws g := by
  rw [complexIntegral_def, MeasureTheory.SignedMeasure.toJordanDecomposition_smul_real]
  rcases le_or_gt 0 r with hr | hr
  · rw [JordanDecomposition.real_smul_posPart_nonneg _ _ hr,
      JordanDecomposition.real_smul_negPart_nonneg _ _ hr, integral_smul_nnreal_measure,
      integral_smul_nnreal_measure, NNReal.smul_def, NNReal.smul_def, Real.coe_toNNReal r hr,
      real_smul, real_smul, ← mul_sub, ← complexIntegral_def]
  · rw [JordanDecomposition.real_smul_posPart_neg _ _ hr,
      JordanDecomposition.real_smul_negPart_neg _ _ hr, integral_smul_nnreal_measure,
      integral_smul_nnreal_measure, NNReal.smul_def, NNReal.smul_def,
      Real.coe_toNNReal (-r) (by linarith), real_smul, real_smul, ofReal_neg, complexIntegral_def]
    ring

/-- Triangle inequality bounding `‖SignedMeasure.complexIntegral ws g‖` by
`∫ ‖g ξ‖ ∂ws.totalVariation`. -/
theorem norm_complexIntegral_le (ws : SignedMeasure ℝ) {g : ℝ → ℂ}
    (hg : Integrable g ws.totalVariation) :
    ‖complexIntegral ws g‖ ≤ ∫ ξ, ‖g ξ‖ ∂ws.totalVariation := by
  have hn : Integrable (fun ξ ↦ ‖g ξ‖) (ws.toJordanDecomposition.posPart +
      ws.toJordanDecomposition.negPart) := by
    rw [← MeasureTheory.SignedMeasure.totalVariation]; exact hg.norm
  rw [complexIntegral_def, MeasureTheory.SignedMeasure.totalVariation,
    integral_add_measure hn.left_of_add_measure hn.right_of_add_measure]
  exact (norm_sub_le _ _).trans
    (add_le_add (norm_integral_le_integral_norm _) (norm_integral_le_integral_norm _))

end SignedMeasure



section MasterPasturStieltjes

private lemma inv_mul_mul_left {a b : ℂ} (ha : a ≠ 0) : a⁻¹ * (a * b) = b := by
  rw [← mul_assoc, inv_mul_cancel₀ ha, one_mul]

private lemma inv_mul_mul_right {a b : ℂ} (hb : b ≠ 0) : b⁻¹ * (a * b) = a := by
  rw [mul_comm a b, inv_mul_mul_left hb]

private lemma inv_mul_inv_mul {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) :
    a⁻¹ * b⁻¹ * (a * b) = 1 := by rw [mul_assoc, inv_mul_mul_right hb, inv_mul_cancel₀ ha]

private lemma div_sub_div_inv_mul_inv {a b c d : ℂ} (hc : c ≠ 0) (hd : d ≠ 0) :
    a / c - b / d = (a * d - b * c) * (c⁻¹ * d⁻¹) := by
  apply mul_right_cancel₀ (mul_ne_zero hc hd)
  rw [sub_mul, div_eq_mul_inv, div_eq_mul_inv, mul_assoc a, inv_mul_mul_left hc, mul_assoc b,
    inv_mul_mul_right hd, mul_assoc, inv_mul_inv_mul hc hd, mul_one]

private lemma norm_inv_one_add_mul_le_linear_prob (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (ξ : ℝ) {z : ℂ} {η : ℝ} (hη : 0 < η) (hz : η ≤ z.im) :
    ‖(1 + (ξ : ℂ) * resolventTransform ν z)⁻¹‖ ≤ 2 + 4 / η * |ξ| := by
  have hz_pos : 0 < z.im := hη.trans_le hz
  refine (norm_inv_one_add_mul_resolventTransform_le_of_isProbabilityMeasure ν ξ hz_pos.ne').trans
    (max_le (le_add_of_nonneg_right (by positivity)) ?_)
  rw [abs_of_pos hz_pos]
  exact le_add_of_nonneg_of_le zero_le_two
    ((div_le_div_of_nonneg_left (by positivity) hη hz).trans_eq (by ring))

private lemma norm_inv_one_add_mul_le_linear_fin (N : Measure ℝ) [IsFiniteMeasure N]
    (ξ : ℝ) {z : ℂ} (hz : 1 ≤ z.im) :
    ‖(1 + (ξ : ℂ) * resolventTransform N z)⁻¹‖ ≤ 2 + 4 * N.real Set.univ * |ξ| := by
  have hz_pos : 0 < z.im := zero_lt_one.trans_le hz
  have hM : 0 ≤ N.real Set.univ := measureReal_nonneg
  refine (norm_inv_one_add_mul_resolventTransform_le_of_isFiniteMeasure N ξ hz_pos.ne').trans
    (max_le (le_add_of_nonneg_right (by positivity)) ?_)
  rw [abs_of_pos hz_pos]; exact le_add_of_nonneg_of_le zero_le_two (div_le_self (by positivity) hz)

private lemma integrable_abs_of_integrable_sq {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : Integrable (fun ξ : ℝ ↦ ξ ^ 2) μ) : Integrable (fun ξ : ℝ ↦ |ξ|) μ := by
  refine ((integrable_const (1 : ℝ)).add hμ).mono' continuous_abs.aestronglyMeasurable
    (ae_of_all _ fun ξ ↦ ?_)
  simp only [Pi.add_apply, Real.norm_eq_abs, abs_abs]; nlinarith [sq_nonneg (|ξ| - 1), sq_abs ξ]

private lemma integrable_lin_abs {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : Integrable (fun ξ : ℝ ↦ ξ ^ 2) μ) (a b : ℝ) : Integrable (fun ξ : ℝ ↦ a + b * |ξ|) μ :=
  (integrable_const a).add ((integrable_abs_of_integrable_sq hμ).const_mul b)

private lemma integrable_quad_abs {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : Integrable (fun ξ : ℝ ↦ ξ ^ 2) μ) (a b : ℝ) :
    Integrable (fun ξ : ℝ ↦ (a + b * |ξ|) ^ 2) μ := by
  refine (((integrable_const (a ^ 2)).add
    ((integrable_abs_of_integrable_sq hμ).const_mul (2 * a * b))).add
    (hμ.const_mul (b ^ 2))).congr (ae_of_all _ fun ξ ↦ ?_)
  simp only [Pi.add_apply, ← sq_abs ξ]; ring

/-- Off the real axis, `resolventTransform N z` either vanishes (`N = 0`) or has nonzero imaginary
part. -/
theorem resolventTransform_eq_zero_or_im_ne_zero (N : Measure ℝ) [IsFiniteMeasure N]
    {z : ℂ} (hz : z.im ≠ 0) :
    resolventTransform N z = 0 ∨ (resolventTransform N z).im ≠ 0 := by
  rcases eq_or_ne N 0 with rfl | hN
  · left; simp [resolventTransform_apply]
  · right; rcases lt_trichotomy z.im 0 with hlt | heq | hgt
    · have hpos := im_resolventTransform_pos hN (show 0 < (conj z).im by simp [hlt])
      rw [Measure.resolventTransform_conj, conj_im] at hpos; linarith
    · exact absurd heq hz
    · exact (im_resolventTransform_pos hN hgt).ne'

/-- Uniform denominator bound `‖(1 + ξ * w)⁻¹‖ ≤ max 2 (2 * ‖w‖ / |w.im|)` and nonvanishing
whenever `w = 0` or `w.im ≠ 0`. -/
theorem norm_inv_one_add_mul_le_const {w : ℂ} (hw : w = 0 ∨ w.im ≠ 0) (ξ : ℝ) :
    ‖(1 + (ξ : ℂ) * w)⁻¹‖ ≤ max 2 (2 * ‖w‖ / |w.im|) ∧ 1 + (ξ : ℂ) * w ≠ 0 := by
  by_cases hsmall : ‖(ξ : ℂ) * w‖ < 1 / 2
  · have htri : (1 : ℝ) / 2 ≤ ‖1 + (ξ : ℂ) * w‖ := by
      have h1 := norm_sub_norm_le (1 : ℂ) (-((ξ : ℂ) * w))
      rw [sub_neg_eq_add, norm_neg, norm_one] at h1; linarith
    refine ⟨?_, norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) htri)⟩
    rw [norm_inv]; exact ((inv_anti₀ (by norm_num) htri).trans (by norm_num)).trans (le_max_left ..)
  · push Not at hsmall; rcases hw with rfl | hwim
    · simp at hsmall; norm_num at hsmall
    · rw [norm_mul, norm_real, Real.norm_eq_abs] at hsmall
      have hnw : 0 < ‖w‖ := norm_pos_iff.mpr fun h0 ↦ by simp [h0] at hwim
      have hξ : (2 * ‖w‖)⁻¹ ≤ |ξ| := (inv_le_iff_one_le_mul₀ (by positivity)).mpr (by linarith)
      have him_ge : |w.im| / (2 * ‖w‖) ≤ ‖1 + (ξ : ℂ) * w‖ := by
        refine le_trans ?_ (Complex.abs_im_le_norm (1 + (ξ : ℂ) * w))
        rw [add_im, one_im, zero_add, im_ofReal_mul, abs_mul, div_eq_mul_inv, mul_comm |w.im|]
        exact mul_le_mul_of_nonneg_right hξ (abs_nonneg w.im)
      have hpos : 0 < |w.im| / (2 * ‖w‖) := div_pos (abs_pos.mpr hwim) (by positivity)
      refine ⟨?_, norm_pos_iff.mp (hpos.trans_le him_ge)⟩
      rw [norm_inv]; exact ((inv_anti₀ hpos him_ge).trans_eq (inv_div _ _)).trans (le_max_right 2 _)

/-- Integrability of `ξ ↦ (1 + ξ * resolventTransform N z)⁻¹` against any finite Borel measure
`μ` on `ℝ` when `z.im ≠ 0`. -/
theorem integrable_inv_one_add_mul_resolventTransform (μ : Measure ℝ) [IsFiniteMeasure μ]
    (N : Measure ℝ) [IsFiniteMeasure N] {z : ℂ} (hz : z.im ≠ 0) :
    Integrable (fun ξ : ℝ ↦ (1 + (ξ : ℂ) * resolventTransform N z)⁻¹) μ := by
  have hw := resolventTransform_eq_zero_or_im_ne_zero N hz
  have hcont : Continuous (fun ξ : ℝ ↦ (1 + (ξ : ℂ) * resolventTransform N z)⁻¹) :=
    (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).inv₀
      fun ξ ↦ (norm_inv_one_add_mul_le_const hw ξ).2
  exact Integrable.of_bound hcont.aestronglyMeasurable
    (max 2 (2 * ‖resolventTransform N z‖ / |(resolventTransform N z).im|))
    (ae_of_all _ fun ξ ↦ (norm_inv_one_add_mul_le_const hw ξ).1)

private lemma analyticOnNhd_resolventTransform_upper (N : Measure ℝ) [IsFiniteMeasure N] :
    AnalyticOnNhd ℂ (resolventTransform N) UpperHalfPlane.upperHalfPlaneSet :=
  UpperHalfPlane.isOpen_upperHalfPlaneSet.analyticOn_iff_analyticOnNhd.mp
    (analyticOn_resolventTransform.mono fun z hz ⟨x, _, hx⟩ ↦
      (hz : 0 < z.im).ne' (by simpa using (congrArg Complex.im hx).symm))

private lemma tendsto_neg_I_mul_inv_denom_atTop (c₁ : ℝ) {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : Integrable (fun ξ : ℝ ↦ ξ ^ 2) μ) {F : ℂ → ℂ}
    (hF_norm : ∀ y : ℝ, 1 ≤ y → ‖F ((y : ℂ) * I)‖ ≤ 1)
    (hF_den : ∀ y : ℝ, 1 ≤ y → ∀ ξ : ℝ, ‖(1 + (ξ : ℂ) * F ((y : ℂ) * I))⁻¹‖ ≤ 2 + 4 * |ξ|) :
    Tendsto (fun y : ℝ ↦ -((y : ℂ) * I) *
        (-((y : ℂ) * I - (c₁ : ℂ) +
          ∫ ξ : ℝ, F ((y : ℂ) * I) / (1 + (ξ : ℂ) * F ((y : ℂ) * I)) ∂μ)⁻¹))
      atTop (𝓝 1) := by
  let L : ℝ := ∫ ξ : ℝ, (2 + 4 * |ξ|) ∂μ
  let D : ℝ → ℂ := fun y ↦ (y : ℂ) * I - (c₁ : ℂ) +
    ∫ ξ : ℝ, F ((y : ℂ) * I) / (1 + (ξ : ℂ) * F ((y : ℂ) * I)) ∂μ
  have hdiv : Tendsto (fun y : ℝ ↦ D y / ((y : ℂ) * I)) atTop (𝓝 1) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (g := fun y : ℝ ↦ (|c₁| + L) / y) ?_
      (by simpa [div_eq_mul_inv] using
        (tendsto_const_nhds (x := |c₁| + L)).mul tendsto_inv_atTop_zero)
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with y hy
    have hy_pos : 0 < y := zero_lt_one.trans_le hy
    have hyI_ne : (y : ℂ) * I ≠ 0 := mul_ne_zero (ofReal_ne_zero.mpr hy_pos.ne') I_ne_zero
    have hsub : D y / ((y : ℂ) * I) - 1 = (-(c₁ : ℂ) +
        ∫ ξ : ℝ, F ((y : ℂ) * I) / (1 + (ξ : ℂ) * F ((y : ℂ) * I)) ∂μ) / ((y : ℂ) * I) := by
      rw [div_sub_one hyI_ne]; congr 1; simp only [D]; ring
    have hint_le : ‖∫ ξ : ℝ, F ((y : ℂ) * I) / (1 + (ξ : ℂ) * F ((y : ℂ) * I)) ∂μ‖ ≤ L := by
      refine norm_integral_le_of_norm_le (integrable_lin_abs hμ 2 4) (ae_of_all _ fun ξ ↦ ?_)
      rw [div_eq_mul_inv, norm_mul]
      exact (mul_le_mul (hF_norm y hy) (hF_den y hy ξ) (norm_nonneg _) zero_le_one).trans_eq
        (one_mul _)
    rw [hsub, norm_div, norm_mul, norm_real, norm_I, mul_one, Real.norm_eq_abs, abs_of_pos hy_pos]
    refine div_le_div_of_nonneg_right ((norm_add_le _ _).trans ?_) hy_pos.le
    rw [norm_neg, norm_real, Real.norm_eq_abs]; exact add_le_add le_rfl hint_le
  refine (by simpa using hdiv.inv₀ one_ne_zero :
      Tendsto (fun y : ℝ ↦ (D y / ((y : ℂ) * I))⁻¹) atTop (𝓝 1)).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with y _; simp only [D, inv_div]; ring

private noncomputable def stieltjesIterDenom (c₁ : ℝ) (μ ν : Measure ℝ) (z : ℂ) : ℂ :=
  z - (c₁ : ℂ) + ∫ ξ : ℝ, resolventTransform ν z / (1 + (ξ : ℂ) * resolventTransform ν z) ∂μ

private noncomputable def stieltjesIterStep (c₁ : ℝ) (μ ν : Measure ℝ) (z : ℂ) : ℂ :=
  -(stieltjesIterDenom c₁ μ ν z)⁻¹

private lemma im_stieltjesIterDenom_ge (c₁ : ℝ) {μ : Measure ℝ} [IsFiniteMeasure μ]
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {z : ℂ} (hz : 0 < z.im) :
    z.im ≤ (stieltjesIterDenom c₁ μ ν z).im := by
  have hint : Integrable (fun ξ : ℝ ↦ resolventTransform ν z /
      (1 + (ξ : ℂ) * resolventTransform ν z)) μ := by
    simpa only [div_eq_mul_inv] using
      (integrable_inv_one_add_mul_resolventTransform μ ν hz.ne').const_mul (resolventTransform ν z)
  have hswap : (∫ ξ : ℝ, resolventTransform ν z /
      (1 + (ξ : ℂ) * resolventTransform ν z) ∂μ).im =
      ∫ ξ : ℝ, (resolventTransform ν z / (1 + (ξ : ℂ) * resolventTransform ν z)).im ∂μ := by
    simpa using (Complex.imCLM.integral_comp_comm hint).symm
  have hw_nn := (im_resolventTransform_pos (IsProbabilityMeasure.ne_zero ν) hz).le
  have hint_nn : 0 ≤ ∫ ξ : ℝ,
      (resolventTransform ν z / (1 + (ξ : ℂ) * resolventTransform ν z)).im ∂μ :=
    integral_nonneg fun ξ ↦ by
      rw [show (resolventTransform ν z / (1 + (ξ : ℂ) * resolventTransform ν z)).im =
          (resolventTransform ν z).im / Complex.normSq (1 + (ξ : ℂ) * resolventTransform ν z) by
        simp only [div_im, add_re, add_im, one_re, one_im, mul_re, mul_im, ofReal_re, ofReal_im,
          zero_mul, sub_zero, zero_add]; ring]
      exact div_nonneg hw_nn (Complex.normSq_nonneg _)
  simp only [stieltjesIterDenom, add_im, sub_im, ofReal_im, sub_zero, hswap]; linarith

private lemma im_stieltjesIterStep_pos (c₁ : ℝ) {μ : Measure ℝ} [IsFiniteMeasure μ]
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {z : ℂ} (hz : 0 < z.im) :
    0 < (stieltjesIterStep c₁ μ ν z).im := by
  have hd : 0 < (stieltjesIterDenom c₁ μ ν z).im := hz.trans_le (im_stieltjesIterDenom_ge c₁ hz)
  simp only [stieltjesIterStep, neg_im, inv_im, neg_div, neg_neg]
  exact div_pos hd (Complex.normSq_pos.mpr fun h ↦ by rw [h, zero_im] at hd; exact lt_irrefl 0 hd)

private lemma hasDerivAt_integral_div_one_add (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hμ : Integrable (fun ξ : ℝ ↦ ξ ^ 2) μ) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {z₀ : ℂ} (hz₀ : 0 < z₀.im) :
    HasDerivAt (fun z ↦ ∫ ξ : ℝ, resolventTransform ν z /
        (1 + (ξ : ℂ) * resolventTransform ν z) ∂μ)
      (∫ ξ : ℝ, deriv (resolventTransform ν) z₀ /
        (1 + (ξ : ℂ) * resolventTransform ν z₀) ^ 2 ∂μ) z₀ := by
  let w : ℂ → ℂ := resolventTransform ν
  have hw_deriv := (analyticOnNhd_resolventTransform_upper ν z₀ hz₀).differentiableAt.hasDerivAt
  have hball : {z : ℂ | z₀.im / 2 < z.im} ∈ 𝓝 z₀ :=
    (isOpen_lt continuous_const Complex.continuous_im).mem_nhds
      (show z₀.im / 2 < z₀.im by linarith)
  rw [hasDerivAt_iff_tendsto_slope]
  have hcongr : (fun z ↦ ∫ ξ : ℝ, slope w z₀ z /
        ((1 + (ξ : ℂ) * w z) * (1 + (ξ : ℂ) * w z₀)) ∂μ) =ᶠ[𝓝[≠] z₀]
      slope (fun z ↦ ∫ ξ : ℝ, w z / (1 + (ξ : ℂ) * w z) ∂μ) z₀ := by
    filter_upwards [nhdsWithin_le_nhds hball, self_mem_nhdsWithin] with z hz _
    have hzim : 0 < z.im := (half_pos hz₀).trans hz
    have hi_z : Integrable (fun ξ : ℝ ↦ w z / (1 + (ξ : ℂ) * w z)) μ := by
      simpa only [div_eq_mul_inv] using
        (integrable_inv_one_add_mul_resolventTransform μ ν hzim.ne').const_mul (w z)
    have hi_z0 : Integrable (fun ξ : ℝ ↦ w z₀ / (1 + (ξ : ℂ) * w z₀)) μ := by
      simpa only [div_eq_mul_inv] using
        (integrable_inv_one_add_mul_resolventTransform μ ν hz₀.ne').const_mul (w z₀)
    have hdiv := integral_const_mul (μ := μ) (z - z₀)⁻¹
      (fun ξ : ℝ ↦ w z / (1 + (ξ : ℂ) * w z) - w z₀ / (1 + (ξ : ℂ) * w z₀))
    have hslope_eq : slope (fun z ↦ ∫ ξ : ℝ, w z / (1 + (ξ : ℂ) * w z) ∂μ) z₀ z =
        (z - z₀)⁻¹ * (∫ ξ : ℝ, w z / (1 + (ξ : ℂ) * w z) ∂μ -
          ∫ ξ : ℝ, w z₀ / (1 + (ξ : ℂ) * w z₀) ∂μ) := by rw [slope_def_field, div_eq_inv_mul]
    change ∫ ξ : ℝ, slope w z₀ z / ((1 + (ξ : ℂ) * w z) * (1 + (ξ : ℂ) * w z₀)) ∂μ = _
    rw [hslope_eq, ← integral_sub hi_z hi_z0, ← hdiv]
    refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_); dsimp only [w]
    have h1 := one_add_mul_resolventTransform_ne_zero ν ξ hzim.ne'
    have h2 := one_add_mul_resolventTransform_ne_zero ν ξ hz₀.ne'
    rw [div_sub_div_inv_mul_inv h1 h2, slope_def_field, div_eq_mul_inv,
      div_eq_mul_inv, mul_inv_rev, mul_comm ((1 + (ξ : ℂ) * resolventTransform ν z)⁻¹)]
    have hnum : resolventTransform ν z * (1 + (ξ : ℂ) * resolventTransform ν z₀) -
        resolventTransform ν z₀ * (1 + (ξ : ℂ) * resolventTransform ν z) =
        resolventTransform ν z - resolventTransform ν z₀ := by ring
    rw [hnum]; ring
  refine Tendsto.congr' hcongr (tendsto_integral_filter_of_dominated_convergence
    (fun ξ : ℝ ↦ 2 / z₀.im ^ 2 * (2 + 8 / z₀.im * |ξ|) ^ 2) ?_ ?_
    ((integrable_quad_abs hμ 2 (8 / z₀.im)).const_mul (2 / z₀.im ^ 2)) ?_)
  · filter_upwards [nhdsWithin_le_nhds hball] with z hz
    have hzim : 0 < z.im := (half_pos hz₀).trans hz
    exact (continuous_const.div ((continuous_const.add (Complex.continuous_ofReal.mul
      continuous_const)).mul
      (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)))
      fun ξ ↦ mul_ne_zero (one_add_mul_resolventTransform_ne_zero ν ξ hzim.ne')
        (one_add_mul_resolventTransform_ne_zero ν ξ hz₀.ne')).aestronglyMeasurable
  · filter_upwards [nhdsWithin_le_nhds hball, self_mem_nhdsWithin] with z hz hne
    have hzim : 0 < z.im := (half_pos hz₀).trans hz
    refine ae_of_all _ fun ξ ↦ ?_
    have hsl : ‖slope w z₀ z‖ ≤ 2 / z₀.im ^ 2 := by
      have hlip := norm_resolventTransform_sub_le (μ := ν) hzim.ne' hz₀.ne'
      rw [probReal_univ, mul_one, abs_of_pos hzim, abs_of_pos hz₀] at hlip
      rw [slope_def_field, norm_div, div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hne))]
      refine hlip.trans ?_; rw [div_eq_mul_inv, mul_comm ‖z - z₀‖]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      rw [show (2 : ℝ) / z₀.im ^ 2 = (z₀.im / 2 * z₀.im)⁻¹ by field_simp [hz₀.ne']]
      exact inv_anti₀ (mul_pos (half_pos hz₀) hz₀) (mul_le_mul_of_nonneg_right hz.le hz₀.le)
    have hb1 : ‖(1 + (ξ : ℂ) * w z)⁻¹‖ ≤ 2 + 8 / z₀.im * |ξ| :=
      (norm_inv_one_add_mul_le_linear_prob ν ξ (half_pos hz₀) hz.le).trans_eq
        (by field_simp [hz₀.ne']; ring)
    have hb2 : ‖(1 + (ξ : ℂ) * w z₀)⁻¹‖ ≤ 2 + 8 / z₀.im * |ξ| :=
      (norm_inv_one_add_mul_le_linear_prob ν ξ (half_pos hz₀) (by linarith)).trans_eq
        (by field_simp [hz₀.ne']; ring)
    rw [div_eq_mul_inv, mul_inv_rev, norm_mul, norm_mul]
    refine mul_le_mul hsl ?_ (by positivity) (by positivity)
    rw [sq, mul_comm ‖(1 + (ξ : ℂ) * w z₀)⁻¹‖]
    exact mul_le_mul hb1 hb2 (norm_nonneg _) (by positivity)
  · refine ae_of_all _ fun ξ ↦ ?_
    have hcont_w : Tendsto w (𝓝[≠] z₀) (𝓝 (w z₀)) :=
      hw_deriv.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have h2 : 1 + (ξ : ℂ) * w z₀ ≠ 0 := one_add_mul_resolventTransform_ne_zero ν ξ hz₀.ne'
    exact (Tendsto.div (hasDerivAt_iff_tendsto_slope.mp hw_deriv)
      (((tendsto_const_nhds (x := (1 : ℂ))).add ((tendsto_const_nhds (x := (ξ : ℂ))).mul
        hcont_w)).mul (tendsto_const_nhds (x := 1 + (ξ : ℂ) * w z₀)))
      (mul_ne_zero h2 h2)).trans_eq (by rw [sq])

private lemma differentiableOn_stieltjesIterStep (c₁ : ℝ) {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : Integrable (fun ξ : ℝ ↦ ξ ^ 2) μ) {ν : Measure ℝ} [IsProbabilityMeasure ν] :
    DifferentiableOn ℂ (stieltjesIterStep c₁ μ ν) UpperHalfPlane.upperHalfPlaneSet := by
  intro z₀ hz₀
  have hd_deriv : HasDerivAt (stieltjesIterDenom c₁ μ ν) _ z₀ :=
    (((hasDerivAt_id z₀).sub_const (c₁ : ℂ)).add
      (hasDerivAt_integral_div_one_add μ hμ ν hz₀)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)
  have hd_ne : stieltjesIterDenom c₁ μ ν z₀ ≠ 0 := by
    have := (hz₀ : 0 < z₀.im).trans_le (im_stieltjesIterDenom_ge c₁ (μ := μ) (ν := ν) hz₀)
    exact fun h ↦ by rw [h, zero_im] at this; exact lt_irrefl 0 this
  exact ((hd_deriv.inv hd_ne).neg).differentiableAt.differentiableWithinAt

private lemma existsUnique_nextIterMeasure (c₁ : ℝ) {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : Integrable (fun ξ : ℝ ↦ ξ ^ 2) μ) (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    ∃! ν' : Measure ℝ, IsProbabilityMeasure ν' ∧
      ∀ z : ℂ, 0 < z.im → resolventTransform ν' z = stieltjesIterStep c₁ μ ν z :=
  existsUnique_isProbabilityMeasure_resolventTransform_eq
    (differentiableOn_stieltjesIterStep c₁ hμ) (fun _ hz ↦ (im_stieltjesIterStep_pos c₁ hz).le)
    (tendsto_neg_I_mul_inv_denom_atTop c₁ hμ
      (fun y hy ↦ by
        have hy_pos : 0 < y := zero_lt_one.trans_le hy
        have hb := norm_resolventTransform_le (μ := ν) (z := (y : ℂ) * I)
          (by simpa using hy_pos.ne')
        rw [probReal_univ, mul_one, mul_I_im, ofReal_re, abs_of_pos hy_pos] at hb
        exact hb.trans (inv_le_one_of_one_le₀ hy))
      (fun y hy ξ ↦ by
        simpa using norm_inv_one_add_mul_le_linear_prob ν ξ zero_lt_one (by simpa using hy)))

private noncomputable def stieltjesNextProb (c₁ : ℝ) {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : Integrable (fun ξ : ℝ ↦ ξ ^ 2) μ) (p : {ν : Measure ℝ // IsProbabilityMeasure ν}) :
    {ν : Measure ℝ // IsProbabilityMeasure ν} :=
  have := p.2
  ⟨Classical.choose (existsUnique_nextIterMeasure c₁ hμ p.1),
    (Classical.choose_spec (existsUnique_nextIterMeasure c₁ hμ p.1)).1.1⟩

private lemma norm_stieltjesIterStep_sub_le (c₁ : ℝ) {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : Integrable (fun ξ : ℝ ↦ ξ ^ 2) μ) (ν₁ ν₀ : Measure ℝ)
    [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₀] {η₀ : ℝ} (hη₀ : 1 ≤ η₀)
    {z : ℂ} (hzim : η₀ ≤ z.im) :
    ‖stieltjesIterStep c₁ μ ν₁ z - stieltjesIterStep c₁ μ ν₀ z‖ ≤
      ((∫ ξ : ℝ, (2 + 4 * |ξ|) ^ 2 ∂μ) / η₀ ^ 2) *
        ‖resolventTransform ν₁ z - resolventTransform ν₀ z‖ := by
  have hη₀_pos : 0 < η₀ := zero_lt_one.trans_le hη₀
  have hz_pos : 0 < z.im := hη₀_pos.trans_le hzim; have hz_ge1 : 1 ≤ z.im := hη₀.trans hzim
  set w₁ := resolventTransform ν₁ z; set w₀ := resolventTransform ν₀ z
  set d₁ := stieltjesIterDenom c₁ μ ν₁ z; set d₀ := stieltjesIterDenom c₁ μ ν₀ z
  have hd₁_norm : η₀ ≤ ‖d₁‖ := hzim.trans
    ((im_stieltjesIterDenom_ge c₁ hz_pos).trans ((le_abs_self _).trans (Complex.abs_im_le_norm d₁)))
  have hd₀_norm : η₀ ≤ ‖d₀‖ := hzim.trans
    ((im_stieltjesIterDenom_ge c₁ hz_pos).trans ((le_abs_self _).trans (Complex.abs_im_le_norm d₀)))
  have hd₁_ne : d₁ ≠ 0 := norm_pos_iff.mp (hη₀_pos.trans_le hd₁_norm)
  have hd₀_ne : d₀ ≠ 0 := norm_pos_iff.mp (hη₀_pos.trans_le hd₀_norm)
  have hdiff_s : stieltjesIterStep c₁ μ ν₁ z - stieltjesIterStep c₁ μ ν₀ z =
      (d₁ - d₀) / (d₁ * d₀) := by
    change -d₁⁻¹ - -d₀⁻¹ = (d₁ - d₀) / (d₁ * d₀); field_simp [hd₁_ne, hd₀_ne]; ring
  have hi1 : Integrable (fun ξ : ℝ ↦ w₁ / (1 + (ξ : ℂ) * w₁)) μ := by
    simpa only [div_eq_mul_inv] using
      (integrable_inv_one_add_mul_resolventTransform μ ν₁ hz_pos.ne').const_mul w₁
  have hi0 : Integrable (fun ξ : ℝ ↦ w₀ / (1 + (ξ : ℂ) * w₀)) μ := by
    simpa only [div_eq_mul_inv] using
      (integrable_inv_one_add_mul_resolventTransform μ ν₀ hz_pos.ne').const_mul w₀
  have hdiff_d : d₁ - d₀ = (w₁ - w₀) *
      ∫ ξ : ℝ, ((1 + (ξ : ℂ) * w₁) * (1 + (ξ : ℂ) * w₀))⁻¹ ∂μ := by
    change (z - (c₁ : ℂ) + ∫ ξ : ℝ, w₁ / (1 + (ξ : ℂ) * w₁) ∂μ) -
        (z - (c₁ : ℂ) + ∫ ξ : ℝ, w₀ / (1 + (ξ : ℂ) * w₀) ∂μ) = _
    rw [add_sub_add_left_eq_sub, ← integral_sub hi1 hi0, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_); dsimp only
    have hn1 := one_add_mul_resolventTransform_ne_zero ν₁ ξ hz_pos.ne'
    have hn0 := one_add_mul_resolventTransform_ne_zero ν₀ ξ hz_pos.ne'
    rw [div_sub_div_inv_mul_inv hn1 hn0, mul_inv_rev, mul_comm ((1 + (ξ : ℂ) * w₀)⁻¹),
      show w₁ * (1 + (ξ : ℂ) * w₀) - w₀ * (1 + (ξ : ℂ) * w₁) = w₁ - w₀ by ring]
  have hint_le : ‖∫ ξ : ℝ, ((1 + (ξ : ℂ) * w₁) * (1 + (ξ : ℂ) * w₀))⁻¹ ∂μ‖ ≤
      ∫ ξ : ℝ, (2 + 4 * |ξ|) ^ 2 ∂μ := by
    refine norm_integral_le_of_norm_le (integrable_quad_abs hμ 2 4) (ae_of_all _ fun ξ ↦ ?_)
    rw [mul_inv_rev, norm_mul, sq]
    exact mul_le_mul (by simpa using norm_inv_one_add_mul_le_linear_prob ν₀ ξ zero_lt_one hz_ge1)
      (by simpa using norm_inv_one_add_mul_le_linear_prob ν₁ ξ zero_lt_one hz_ge1)
      (norm_nonneg _) (by positivity)
  rw [hdiff_s, norm_div, hdiff_d, norm_mul, norm_mul]
  have hden_sq : η₀ ^ 2 ≤ ‖d₁‖ * ‖d₀‖ := by
    rw [sq]; exact mul_le_mul hd₁_norm hd₀_norm hη₀_pos.le (hη₀_pos.le.trans hd₁_norm)
  have hdiv := div_le_div₀
    (mul_nonneg (norm_nonneg (w₁ - w₀)) (integral_nonneg fun _ ↦ sq_nonneg _))
    (mul_le_mul_of_nonneg_left hint_le (norm_nonneg (w₁ - w₀))) (sq_pos_of_pos hη₀_pos) hden_sq
  exact hdiv.trans_eq (by ring)

private lemma exists_pasturStieltjes_probMeasure (c₁ : ℝ) {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : Integrable (fun ξ : ℝ ↦ ξ ^ 2) μ) :
    ∃ N : Measure ℝ, IsProbabilityMeasure N ∧
      ∀ z : ℂ, 0 < z.im → z * resolventTransform N z =
        -1 + (c₁ : ℂ) * resolventTransform N z - resolventTransform N z ^ 2 *
          ∫ ξ : ℝ, (1 + (ξ : ℂ) * resolventTransform N z)⁻¹ ∂μ := by
  let seq := fun k ↦ (stieltjesNextProb c₁ hμ)^[k] ⟨Measure.dirac 0, inferInstance⟩
  let ν : ℕ → Measure ℝ := fun k ↦ (seq k).1
  have hprob : ∀ k, IsProbabilityMeasure (ν k) := fun k ↦ (seq k).2
  let w : ℕ → ℂ → ℂ := fun k z ↦ resolventTransform (ν k) z
  have hw_succ : ∀ k, ∀ z : ℂ, 0 < z.im → w (k + 1) z = stieltjesIterStep c₁ μ (ν k) z :=
    fun k z hz ↦ by
      dsimp only [w, ν, seq]; rw [Function.iterate_succ_apply']; have := hprob k
      exact (Classical.choose_spec (existsUnique_nextIterMeasure c₁ hμ (ν k))).1.2 z hz
  have hw_loc : TauCeti.IsLocallyBoundedOn w UpperHalfPlane.upperHalfPlaneSet := by
    rw [TauCeti.isLocallyBoundedOn_def]; intro K hKΩ hK
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn
      (f := fun z : ℂ ↦ (z.im)⁻¹) (Complex.continuous_im.continuousOn.inv₀ fun z hz ↦ (hKΩ hz).ne')
    refine ⟨C, fun k z hz ↦ ?_⟩; have := hprob k; have hz_pos : 0 < z.im := hKΩ hz
    have hb := norm_resolventTransform_le (μ := ν k) hz_pos.ne'
    rw [probReal_univ, mul_one, abs_of_pos hz_pos] at hb
    have hc := hC z hz; simp only [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hz_pos)] at hc
    exact hb.trans hc
  let L₀ : ℝ := ∫ ξ : ℝ, (2 + 4 * |ξ|) ^ 2 ∂μ; let η₀ : ℝ := max 1 (Real.sqrt (2 * L₀ + 1))
  have hη₀_ge1 : 1 ≤ η₀ := le_max_left _ _; have hη₀_pos : 0 < η₀ := zero_lt_one.trans_le hη₀_ge1
  have hL₀_div : L₀ / η₀ ^ 2 ≤ 1 / 2 := by
    have hL₀_nn : 0 ≤ L₀ := integral_nonneg fun _ ↦ sq_nonneg _
    have hsq : 2 * L₀ + 1 ≤ η₀ ^ 2 := (Real.sq_sqrt (by positivity)).symm.trans_le
      (pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_right 1 _) 2)
    rw [div_le_iff₀ (sq_pos_of_pos hη₀_pos)]; linarith
  let A : Set ℂ := {z : ℂ | η₀ < z.im}; let z₀ : ℂ := ((η₀ + 1 : ℝ) : ℂ) * I
  have hz₀A : z₀ ∈ A := by simp [A, z₀]
  have hacc : AccPt z₀ (𝓟 A) := accPt_iff_frequently_nhdsNE.mpr <| Filter.Eventually.frequently <|
    nhdsWithin_le_nhds <| (isOpen_lt continuous_const Complex.continuous_im).mem_nhds hz₀A
  have hpoint : ∀ z ∈ A, ∃ lim, Tendsto (fun k ↦ w k z) atTop (𝓝 lim) := fun z hz ↦ by
    have hz_pos : 0 < z.im := hη₀_pos.trans hz
    refine cauchySeq_tendsto_of_complete <|
      cauchySeq_of_le_geometric (1 / 2) ‖w 0 z - w 1 z‖ (by norm_num) fun k ↦ ?_
    induction k with
    | zero => simp [dist_eq_norm]
    | succ k ih =>
      have := hprob k; have := hprob (k + 1)
      rw [dist_eq_norm, norm_sub_rev, hw_succ (k + 1) z hz_pos, hw_succ k z hz_pos]
      have hst := norm_stieltjesIterStep_sub_le c₁ hμ (ν (k + 1)) (ν k) hη₀_ge1 hz.le
      have h12 : (L₀ / η₀ ^ 2) * ‖w (k + 1) z - w k z‖ ≤
          (1 / 2) * dist (w k z) (w (k + 1) z) := by
        rw [dist_eq_norm, norm_sub_rev]; exact mul_le_mul_of_nonneg_right hL₀_div (norm_nonneg _)
      exact (hst.trans h12).trans
        ((mul_le_mul_of_nonneg_left ih (by norm_num)).trans_eq (by rw [pow_succ']; ring))
  obtain ⟨g, hg_diff, hg_unif⟩ := TauCeti.vitali UpperHalfPlane.isOpen_upperHalfPlaneSet
    (convex_halfSpace_im_gt 0).isPreconnected
    (fun k ↦ by
      have := hprob k; exact (analyticOnNhd_resolventTransform_upper (ν k)).differentiableOn)
    hw_loc (fun z hz ↦ hη₀_pos.trans hz) (hη₀_pos.trans hz₀A) hacc hpoint
  have hg_tend : ∀ z : ℂ, 0 < z.im → Tendsto (fun k ↦ w k z) atTop (𝓝 (g z)) :=
    fun z hz ↦ hg_unif.tendsto_at hz
  have hg_im : ∀ z : ℂ, 0 < z.im → 0 ≤ (g z).im := fun z hz ↦
    ge_of_tendsto (Complex.continuous_im.continuousAt.tendsto.comp (hg_tend z hz))
      (Eventually.of_forall fun k ↦ by
        have := hprob k; exact (im_resolventTransform_pos (IsProbabilityMeasure.ne_zero _) hz).le)
  have hg_norm : ∀ z : ℂ, 0 < z.im → ‖g z‖ ≤ (z.im)⁻¹ := fun z hz ↦
    le_of_tendsto (continuous_norm.continuousAt.tendsto.comp (hg_tend z hz))
      (Eventually.of_forall fun k ↦ by
        have := hprob k; have hb := norm_resolventTransform_le (μ := ν k) hz.ne'
        rwa [probReal_univ, mul_one, abs_of_pos hz] at hb)
  have hg_den_inv : ∀ z : ℂ, 0 < z.im → ∀ ξ : ℝ,
      1 + (ξ : ℂ) * g z ≠ 0 ∧ ‖(1 + (ξ : ℂ) * g z)⁻¹‖ ≤ max 2 (4 * |ξ| / z.im) :=
    fun z hz ξ ↦ by
      let B := max 2 (4 * |ξ| / z.im)
      have hB_pos : 0 < B := lt_of_lt_of_le (by norm_num) (le_max_left 2 _)
      have hlow : B⁻¹ ≤ ‖1 + (ξ : ℂ) * g z‖ :=
        ge_of_tendsto (continuous_norm.continuousAt.tendsto.comp
          (tendsto_const_nhds.add ((hg_tend z hz).const_mul (ξ : ℂ))))
          (Eventually.of_forall fun k ↦ by
            have := hprob k
            have hle := lower_bound_one_add_mul_resolventTransform (ν k) ξ hz.ne'
            rwa [probReal_univ, mul_one, abs_of_pos hz] at hle)
      refine ⟨norm_pos_iff.mp ((inv_pos.mpr hB_pos).trans_le hlow), ?_⟩
      rw [norm_inv]; exact (inv_anti₀ (inv_pos.mpr hB_pos) hlow).trans_eq (inv_inv B)
  have hg_fix : ∀ z : ℂ, 0 < z.im →
      g z = -(z - (c₁ : ℂ) + ∫ ξ : ℝ, g z / (1 + (ξ : ℂ) * g z) ∂μ)⁻¹ ∧
        z.im ≤ (z - (c₁ : ℂ) + ∫ ξ : ℝ, g z / (1 + (ξ : ℂ) * g z) ∂μ).im := fun z hz ↦ by
    have hint_lim : Tendsto (fun k ↦ ∫ ξ : ℝ, w k z / (1 + (ξ : ℂ) * w k z) ∂μ) atTop
        (𝓝 (∫ ξ : ℝ, g z / (1 + (ξ : ℂ) * g z) ∂μ)) := by
      refine tendsto_integral_filter_of_dominated_convergence
        (fun ξ : ℝ ↦ (z.im)⁻¹ * (2 + 4 / z.im * |ξ|)) ?_ ?_
        ((integrable_lin_abs hμ 2 (4 / z.im)).const_mul (z.im)⁻¹) ?_
      · refine Eventually.of_forall fun k ↦ ?_; have := hprob k
        simpa only [div_eq_mul_inv] using
          ((integrable_inv_one_add_mul_resolventTransform μ (ν k) hz.ne').const_mul
            (w k z)).aestronglyMeasurable
      · refine Eventually.of_forall fun k ↦ ae_of_all _ fun ξ ↦ ?_
        have := hprob k; rw [div_eq_mul_inv, norm_mul]
        have hw_le : ‖w k z‖ ≤ (z.im)⁻¹ := by
          have hb := norm_resolventTransform_le (μ := ν k) hz.ne'
          rwa [probReal_univ, mul_one, abs_of_pos hz] at hb
        exact mul_le_mul hw_le (norm_inv_one_add_mul_le_linear_prob (ν k) ξ hz le_rfl)
          (norm_nonneg _) (by positivity)
      · exact ae_of_all _ fun ξ ↦ (hg_tend z hz).div
          (tendsto_const_nhds.add ((hg_tend z hz).const_mul (ξ : ℂ))) (hg_den_inv z hz ξ).1
    have hd_tend : Tendsto (fun k ↦ stieltjesIterDenom c₁ μ (ν k) z) atTop
        (𝓝 (z - (c₁ : ℂ) + ∫ ξ : ℝ, g z / (1 + (ξ : ℂ) * g z) ∂μ)) :=
      tendsto_const_nhds.add hint_lim
    have hd_im : z.im ≤ (z - (c₁ : ℂ) + ∫ ξ : ℝ, g z / (1 + (ξ : ℂ) * g z) ∂μ).im :=
      ge_of_tendsto (Complex.continuous_im.continuousAt.tendsto.comp hd_tend)
        (Eventually.of_forall fun k ↦ by have := hprob k; exact im_stieltjesIterDenom_ge c₁ hz)
    have hd_ne : z - (c₁ : ℂ) + ∫ ξ : ℝ, g z / (1 + (ξ : ℂ) * g z) ∂μ ≠ 0 := by
      have hpos := hz.trans_le hd_im
      exact fun h ↦ by rw [h, zero_im] at hpos; exact lt_irrefl 0 hpos
    have hs_tend : Tendsto (fun k ↦ w (k + 1) z) atTop
        (𝓝 (-(z - (c₁ : ℂ) + ∫ ξ : ℝ, g z / (1 + (ξ : ℂ) * g z) ∂μ)⁻¹)) :=
      ((hd_tend.inv₀ hd_ne).neg).congr fun k ↦ (hw_succ k z hz).symm
    exact ⟨tendsto_nhds_unique ((tendsto_add_atTop_iff_nat 1).mpr (hg_tend z hz)) hs_tend, hd_im⟩
  have hg_asymp : Tendsto (fun y : ℝ ↦ -((y : ℂ) * I) * g ((y : ℂ) * I)) atTop (𝓝 1) := by
    refine (tendsto_neg_I_mul_inv_denom_atTop c₁ hμ
      (fun y hy ↦ by
        have := hg_norm ((y : ℂ) * I) (by simp [zero_lt_one.trans_le hy])
        simp only [mul_I_im, ofReal_re] at this; exact this.trans (inv_le_one_of_one_le₀ hy))
      (fun y hy ξ ↦ by
        refine (hg_den_inv ((y : ℂ) * I) (by simp [zero_lt_one.trans_le hy]) ξ).2.trans
          (max_le (le_add_of_nonneg_right (by positivity)) ?_)
        simp only [mul_I_im, ofReal_re]
        exact le_add_of_nonneg_of_le zero_le_two (div_le_self (by positivity) hy))).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
    rw [← (hg_fix ((y : ℂ) * I) (by simp [hy])).1]
  obtain ⟨N, ⟨hN_prob, hN_eq⟩, _⟩ :=
    existsUnique_isProbabilityMeasure_resolventTransform_eq hg_diff hg_im hg_asymp
  refine ⟨N, hN_prob, fun z hz ↦ ?_⟩
  obtain ⟨hfix_eq, hd_im⟩ := hg_fix z hz; rw [← hN_eq z hz] at hfix_eq hd_im
  set fz := resolventTransform N z
  have hd_ne : z - (c₁ : ℂ) + ∫ ξ : ℝ, fz / (1 + (ξ : ℂ) * fz) ∂μ ≠ 0 := by
    have hpos := hz.trans_le hd_im; exact fun h ↦ by rw [h, zero_im] at hpos; exact lt_irrefl 0 hpos
  have hmul : fz * (z - (c₁ : ℂ) + ∫ ξ : ℝ, fz / (1 + (ξ : ℂ) * fz) ∂μ) = -1 := by
    nth_rw 1 [hfix_eq]; rw [neg_mul, inv_mul_cancel₀ hd_ne]
  simp_rw [div_eq_mul_inv, integral_const_mul] at hmul; linear_combination hmul

private lemma eq_of_pasturStieltjes_strip {c₁ : ℝ} {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : Integrable (fun ξ : ℝ ↦ ξ ^ 2) μ) {η₀ : ℝ} (hη₀ : 0 < η₀)
    {N₁ N₂ : Measure ℝ} [IsFiniteMeasure N₁] [IsFiniteMeasure N₂]
    (h₁ : ∀ z : ℂ, η₀ ≤ z.im → z * resolventTransform N₁ z =
      -1 + (c₁ : ℂ) * resolventTransform N₁ z - resolventTransform N₁ z ^ 2 *
        ∫ ξ : ℝ, (1 + (ξ : ℂ) * resolventTransform N₁ z)⁻¹ ∂μ)
    (h₂ : ∀ z : ℂ, η₀ ≤ z.im → z * resolventTransform N₂ z =
      -1 + (c₁ : ℂ) * resolventTransform N₂ z - resolventTransform N₂ z ^ 2 *
        ∫ ξ : ℝ, (1 + (ξ : ℂ) * resolventTransform N₂ z)⁻¹ ∂μ) :
    N₁ = N₂ := by
  let M₁ := N₁.real Set.univ; let M₂ := N₂.real Set.univ
  let B : ℝ → ℝ := fun ξ ↦ M₁ * (2 + 4 * M₁ * |ξ|) + M₂ * ((2 + 4 * M₁ * |ξ|) * (2 + 4 * M₂ * |ξ|))
  have hB_int : Integrable B μ := by
    refine (((integrable_const (2 * M₁ + 4 * M₂)).add
      ((integrable_abs_of_integrable_sq hμ).const_mul (4 * M₁ ^ 2 + 8 * M₁ * M₂ + 8 * M₂ ^ 2))).add
      (hμ.const_mul (16 * M₁ * M₂ ^ 2))).congr (ae_of_all _ fun ξ ↦ ?_)
    simp only [Pi.add_apply, B, ← sq_abs ξ]; ring
  let K : ℝ := |c₁| + ∫ ξ : ℝ, B ξ ∂μ; let η₁ : ℝ := max η₀ (max 1 (K + 1))
  have hη₁_ge0 : η₀ ≤ η₁ := le_max_left _ _
  have hη₁_ge1 : 1 ≤ η₁ := (le_max_left 1 _).trans (le_max_right _ _)
  have hη₁_gtK : K + 1 ≤ η₁ := (le_max_right 1 _).trans (le_max_right _ _)
  have heq_high : ∀ z : ℂ, η₁ < z.im →
      resolventTransform N₁ z = resolventTransform N₂ z := fun z hz ↦ by
    have hz_pos : 0 < z.im := hη₀.trans (hη₁_ge0.trans_lt hz)
    have hz_ge1 : 1 ≤ z.im := hη₁_ge1.trans hz.le
    set f₁ := resolventTransform N₁ z; set f₂ := resolventTransform N₂ z
    have hi₁ := (integrable_inv_one_add_mul_resolventTransform μ N₁ hz_pos.ne').const_mul (f₁ ^ 2)
    have hi₂ := (integrable_inv_one_add_mul_resolventTransform μ N₂ hz_pos.ne').const_mul (f₂ ^ 2)
    have hsub := congrArg₂ (· - ·) (h₁ z (hη₁_ge0.trans hz.le)) (h₂ z (hη₁_ge0.trans hz.le))
    change z * f₁ - z * f₂ = (-1 + (c₁ : ℂ) * f₁ - f₁ ^ 2 * ∫ ξ : ℝ, (1 + (ξ : ℂ) * f₁)⁻¹ ∂μ) -
      (-1 + (c₁ : ℂ) * f₂ - f₂ ^ 2 * ∫ ξ : ℝ, (1 + (ξ : ℂ) * f₂)⁻¹ ∂μ) at hsub
    let G : ℝ → ℂ := fun ξ ↦
      f₁ * (1 + (ξ : ℂ) * f₁)⁻¹ + f₂ * ((1 + (ξ : ℂ) * f₁)⁻¹ * (1 + (ξ : ℂ) * f₂)⁻¹)
    have hker : f₁ ^ 2 * ∫ ξ : ℝ, (1 + (ξ : ℂ) * f₁)⁻¹ ∂μ -
        f₂ ^ 2 * ∫ ξ : ℝ, (1 + (ξ : ℂ) * f₂)⁻¹ ∂μ = (f₁ - f₂) * ∫ ξ : ℝ, G ξ ∂μ := by
      rw [← integral_const_mul, ← integral_const_mul, ← integral_sub hi₁ hi₂, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_); dsimp only [G]
      have hn₁ := one_add_mul_resolventTransform_ne_zero N₁ ξ hz_pos.ne'
      have hn₂ := one_add_mul_resolventTransform_ne_zero N₂ ξ hz_pos.ne'
      apply mul_right_cancel₀ (mul_ne_zero hn₁ hn₂)
      rw [sub_mul, mul_assoc (f₁ ^ 2), mul_assoc (f₂ ^ 2), inv_mul_mul_left hn₁,
        inv_mul_mul_right hn₂, mul_assoc (f₁ - f₂), add_mul, mul_assoc f₁, inv_mul_mul_left hn₁,
        mul_assoc f₂, inv_mul_inv_mul hn₁ hn₂]; ring
    have hrel : z * (f₁ - f₂) = (f₁ - f₂) * ((c₁ : ℂ) - ∫ ξ : ℝ, G ξ ∂μ) := by
      linear_combination hsub - hker
    have hf₁_le : ‖f₁‖ ≤ M₁ := by
      have hb := norm_resolventTransform_le (μ := N₁) hz_pos.ne'; rw [abs_of_pos hz_pos] at hb
      exact hb.trans (mul_le_of_le_one_left measureReal_nonneg (inv_le_one_of_one_le₀ hz_ge1))
    have hf₂_le : ‖f₂‖ ≤ M₂ := by
      have hb := norm_resolventTransform_le (μ := N₂) hz_pos.ne'; rw [abs_of_pos hz_pos] at hb
      exact hb.trans (mul_le_of_le_one_left measureReal_nonneg (inv_le_one_of_one_le₀ hz_ge1))
    have hrhs_le : ‖(c₁ : ℂ) - ∫ ξ : ℝ, G ξ ∂μ‖ ≤ K := by
      refine (norm_sub_le _ _).trans ?_; rw [norm_real, Real.norm_eq_abs]
      refine add_le_add le_rfl (norm_integral_le_of_norm_le hB_int (ae_of_all _ fun ξ ↦ ?_))
      have hM₁_nn : 0 ≤ M₁ := measureReal_nonneg; have hM₂_nn : 0 ≤ M₂ := measureReal_nonneg
      have hd₁ := norm_inv_one_add_mul_le_linear_fin N₁ ξ hz_ge1
      have hd₂ := norm_inv_one_add_mul_le_linear_fin N₂ ξ hz_ge1
      refine (norm_add_le _ _).trans ?_; rw [norm_mul, norm_mul, norm_mul]
      exact add_le_add (mul_le_mul hf₁_le hd₁ (norm_nonneg _) hM₁_nn)
        (mul_le_mul hf₂_le (mul_le_mul hd₁ hd₂ (norm_nonneg _) (by positivity))
          (by positivity) hM₂_nn)
    have hnorm_eq := congrArg norm hrel; rw [norm_mul, norm_mul] at hnorm_eq
    have hz_gt : K + 1 < ‖z‖ :=
      (hη₁_gtK.trans_lt hz).trans_le ((le_abs_self _).trans (Complex.abs_im_le_norm z))
    have hle_mul := mul_le_mul_of_nonneg_left hrhs_le (norm_nonneg (f₁ - f₂))
    have h0 : ‖f₁ - f₂‖ = 0 := by_contra fun hne ↦ by
      have := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne); nlinarith
    exact sub_eq_zero.mp (norm_eq_zero.mp h0)
  let z₀ : ℂ := ((η₁ + 1 : ℝ) : ℂ) * I; have hz₀_im : η₁ < z₀.im := by simp [z₀]
  have heqΩ := (analyticOnNhd_resolventTransform_upper N₁).eqOn_of_preconnected_of_eventuallyEq
    (analyticOnNhd_resolventTransform_upper N₂) (convex_halfSpace_im_gt 0).isPreconnected
    (hη₀.trans (hη₁_ge0.trans_lt hz₀_im)) (Filter.eventually_of_mem
      ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds hz₀_im) heq_high)
  exact Measure.ext_of_resolventTransform fun z hz ↦ heqΩ hz

/-- Unique Borel probability measure solving the `(c₁, μ)` Pastur–Stieltjes equation off `ℝ`
(`Measure.dirac c₁` outside `IsFiniteMeasure μ ∧ Integrable (· ^ 2) μ`). -/
noncomputable def weightedSampleStieltjesMeasure (c₁ : ℝ) (μ : Measure ℝ) : Measure ℝ := by
  classical
  exact if h : IsFiniteMeasure μ ∧ Integrable (fun ξ : ℝ ↦ ξ ^ 2) μ then
    have := h.1; Classical.choose (exists_pasturStieltjes_probMeasure c₁ h.2)
  else Measure.dirac c₁

/-- Definitional characterization of `weightedSampleStieltjesMeasure` off its moment domain. -/
theorem weightedSampleStieltjesMeasure_of_not {c₁ : ℝ} {μ : Measure ℝ}
    (h : ¬ (IsFiniteMeasure μ ∧ Integrable (fun ξ : ℝ ↦ ξ ^ 2) μ)) :
    weightedSampleStieltjesMeasure c₁ μ = Measure.dirac c₁ := by
  classical simp only [weightedSampleStieltjesMeasure, h, ↓reduceDIte]

/-- Every `weightedSampleStieltjesMeasure c₁ μ` is a Borel probability measure. -/
instance isProbabilityMeasure_weightedSampleStieltjesMeasure (c₁ : ℝ) (μ : Measure ℝ) :
    IsProbabilityMeasure (weightedSampleStieltjesMeasure c₁ μ) := by
  classical
  by_cases h : IsFiniteMeasure μ ∧ Integrable (fun ξ : ℝ ↦ ξ ^ 2) μ
  · simp only [weightedSampleStieltjesMeasure, h]; have := h.1
    exact (Classical.choose_spec (exists_pasturStieltjes_probMeasure c₁ h.2)).1
  · rw [weightedSampleStieltjesMeasure_of_not h]; infer_instance

/-- Vertical norm asymptotic `η * ‖resolventTransform (weightedSampleStieltjesMeasure c₁ μ) (η * I)‖
→ 1` as `η → ∞`. -/
theorem tendsto_mul_norm_resolventTransform_weightedSampleStieltjesMeasure_atTop
    (c₁ : ℝ) (μ : Measure ℝ) :
    Tendsto (fun η : ℝ ↦
      η * ‖resolventTransform (weightedSampleStieltjesMeasure c₁ μ) ((η : ℂ) * I)‖)
      atTop (𝓝 1) := by
  have hlim := continuous_norm.continuousAt.tendsto.comp
    (tendsto_mul_I_mul_resolventTransform (μ := weightedSampleStieltjesMeasure c₁ μ))
  rw [probReal_univ, ofReal_one, norm_neg, norm_one] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with η hη; simp [Function.comp_apply, abs_of_pos hη]

/-- Master Pastur–Stieltjes equation on `ℂ \ ℝ` for `weightedSampleStieltjesMeasure c₁ μ`. -/
theorem resolventTransform_weightedSampleStieltjesMeasure_eq (c₁ : ℝ) {μ : Measure ℝ}
    [IsFiniteMeasure μ] (hμ : Integrable (fun ξ : ℝ ↦ ξ ^ 2) μ) {z : ℂ} (hz : z.im ≠ 0) :
    z * resolventTransform (weightedSampleStieltjesMeasure c₁ μ) z =
      -1 + (c₁ : ℂ) * resolventTransform (weightedSampleStieltjesMeasure c₁ μ) z -
        resolventTransform (weightedSampleStieltjesMeasure c₁ μ) z ^ 2 *
          ∫ ξ : ℝ, (1 + (ξ : ℂ) *
            resolventTransform (weightedSampleStieltjesMeasure c₁ μ) z)⁻¹ ∂μ := by
  have hupper : ∀ w : ℂ, 0 < w.im →
      w * resolventTransform (weightedSampleStieltjesMeasure c₁ μ) w =
        -1 + (c₁ : ℂ) * resolventTransform (weightedSampleStieltjesMeasure c₁ μ) w -
          resolventTransform (weightedSampleStieltjesMeasure c₁ μ) w ^ 2 *
            ∫ ξ : ℝ, (1 + (ξ : ℂ) *
              resolventTransform (weightedSampleStieltjesMeasure c₁ μ) w)⁻¹ ∂μ := by
    classical
    have h : IsFiniteMeasure μ ∧ Integrable (fun ξ : ℝ ↦ ξ ^ 2) μ := ⟨inferInstance, hμ⟩
    intro w hw; simp only [weightedSampleStieltjesMeasure, h]
    exact (Classical.choose_spec (exists_pasturStieltjes_probMeasure c₁ h.2)).2 w hw
  rcases lt_trichotomy z.im 0 with hlt | heq | hgt
  · have hconj := congrArg conj (hupper (conj z) (by simp [hlt]))
    rw [Measure.resolventTransform_conj] at hconj
    set fz := resolventTransform (weightedSampleStieltjesMeasure c₁ μ) z
    have hint_conj : conj (∫ ξ : ℝ, (1 + (ξ : ℂ) * conj fz)⁻¹ ∂μ) =
        ∫ ξ : ℝ, (1 + (ξ : ℂ) * fz)⁻¹ ∂μ := by
      rw [← integral_conj]; exact integral_congr_ae (ae_of_all _ fun _ ↦ by simp)
    simpa only [map_mul, conj_conj, map_sub, map_add, map_neg, map_one, conj_ofReal, map_pow,
      hint_conj] using hconj
  · exact absurd heq hz
  · exact hupper z hgt

/-- Strip uniqueness among all finite Borel measures on `ℝ` for the Pastur–Stieltjes equation. -/
theorem eq_weightedSampleStieltjesMeasure_of_strip {c₁ : ℝ} {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : Integrable (fun ξ : ℝ ↦ ξ ^ 2) μ) {η₀ : ℝ} (hη₀ : 0 < η₀)
    {N : Measure ℝ} [IsFiniteMeasure N]
    (hN : ∀ z : ℂ, η₀ ≤ z.im → z * resolventTransform N z =
      -1 + (c₁ : ℂ) * resolventTransform N z -
        resolventTransform N z ^ 2 * ∫ ξ : ℝ, (1 + (ξ : ℂ) * resolventTransform N z)⁻¹ ∂μ) :
    N = weightedSampleStieltjesMeasure c₁ μ :=
  eq_of_pasturStieltjes_strip hμ hη₀ hN fun _ hz ↦
    resolventTransform_weightedSampleStieltjesMeasure_eq c₁ hμ (hη₀.trans_le hz).ne'

/-- Uniqueness of the Pastur–Stieltjes solution across all finite Borel measures on `ℝ`. -/
theorem existsUnique_weightedSampleStieltjesMeasure (c₁ : ℝ) {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : Integrable (fun ξ : ℝ ↦ ξ ^ 2) μ) :
    ∃! N : Measure ℝ, ∃ _ : IsFiniteMeasure N, ∀ z : ℂ, z.im ≠ 0 →
      z * resolventTransform N z = -1 + (c₁ : ℂ) * resolventTransform N z -
        resolventTransform N z ^ 2 * ∫ ξ : ℝ, (1 + (ξ : ℂ) * resolventTransform N z)⁻¹ ∂μ :=
  ⟨weightedSampleStieltjesMeasure c₁ μ,
    ⟨inferInstance, fun _ hz ↦ resolventTransform_weightedSampleStieltjesMeasure_eq c₁ hμ hz⟩,
    fun N ⟨hfin, hN⟩ ↦ @eq_weightedSampleStieltjesMeasure_of_strip c₁ μ _ hμ 1 zero_lt_one N hfin
      fun z hz ↦ hN z (zero_lt_one.trans_le hz).ne'⟩

end MasterPasturStieltjes


end Papers.arxiv_2103_03204
