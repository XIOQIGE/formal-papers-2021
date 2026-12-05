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

public import Papers.arxiv_2101_03162.ElementPDF
public import Papers.arxiv_2101_03162.SystemModel
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Density

/-!
# Small-Gain and Laplace Transform Asymptotics for Quantized RIS

This module formalizes the small-argument single-element PDF asymptotic and the exact and
large-argument Laplace transforms of $z_i$ and $x = \sqrt{\gamma}$ from Section 4 (Eqs. (18b),
(19), and (20)) of Trigui, Agbogla, Benjillali, Ajib, and Zhu, *Bit Error Rate Analysis for
Reconfigurable Intelligent Surfaces with Phase Errors* (`arXiv:2101.03162v1`), under standard Lean
axioms.

## Main declarations

* `Papers.«arxiv-2101.03162».asympCoeff` — leading asymptotic coefficient
  $4 L \tan(\pi / L) / \pi$.
* `Papers.«arxiv-2101.03162».elementGainPDF_pos`,
  `Papers.«arxiv-2101.03162».exists_abs_elementGainPDF_sub_le`,
  `Papers.«arxiv-2101.03162».tendsto_elementGainPDF_div_nhdsGT_zero`,
  `Papers.«arxiv-2101.03162».exists_elementGainPDF_le_Ioc`,
  `Papers.«arxiv-2101.03162».exists_elementGainPDF_global_bound` — positivity, sharp $O(z)$
  approximation, repaired Eq. (18b) asymptotic as $z \to 0^+$, and global bounds on $f_{z_i}(z)$.
* `Papers.«arxiv-2101.03162».literalEq18b`,
  `Papers.«arxiv-2101.03162».literalEq18b_neg`,
  `Papers.«arxiv-2101.03162».tendsto_elementGainPDF_div_literalEq18b` — erratum analysis for
  Eq. (18b) near $z = 0^+$.
* `Papers.«arxiv-2101.03162».elementGainLaplace`,
  `Papers.«arxiv-2101.03162».elementGainLaplace_eq_expectation`,
  `Papers.«arxiv-2101.03162».elementGainLaplace_eq_integral`,
  `Papers.«arxiv-2101.03162».tendsto_elementGainLaplace_mul_div_log_atTop`,
  `Papers.«arxiv-2101.03162».literalEq19`,
  `Papers.«arxiv-2101.03162».tendsto_elementGainLaplace_div_literalEq19`,
  `Papers.«arxiv-2101.03162».sqrtSNRLaplace_eq_pow`,
  `Papers.«arxiv-2101.03162».tendsto_sqrtSNRLaplace_atTop`,
  `Papers.«arxiv-2101.03162».literalEq20`,
  `Papers.«arxiv-2101.03162».tendsto_sqrtSNRLaplace_div_literalEq20` — exact Laplace transforms
  and repaired Eqs. (19)–(20) large-$s$ asymptotics, with literal prefactor discrepancies.

## Source correspondence

Formalizes Section 4 (Eqs. (18b), (19), and (20), repaired) in
`RIS_TWCL.tex` (`arXiv:2101.03162v1`).

## Formalization notes

* Literal Eq. (18b) writes $(4 L / \pi) z \ln(z \tan(\pi / L)) \tan(\pi / L)$, which is negative
  for $0 < z < \cot(\pi / L)$, contradicting positivity of the PDF; the true leading term as
  $z \to 0^+$ is $(4 L \tan(\pi / L) / \pi) z (-\ln z)$ (`tendsto_elementGainPDF_div_literalEq18b`
  tends to $-1$ rather than $1$).
* Literal Eqs. (19) and (20) carry a prefactor $2 L \tan(\pi / L) / \pi$ instead of
  $4 L \tan(\pi / L) / \pi$, off by a factor of $2$ per RIS element
  (`tendsto_elementGainLaplace_div_literalEq19` tends to $2$, and
  `tendsto_sqrtSNRLaplace_div_literalEq20` tends to $2^N$, instead of $1$).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal Interval Topology

namespace Papers.arxiv_2101_03162

/-! ### Helper estimates and asymptotic coefficient -/

/-- Leading asymptotic coefficient $4 L \tan(\pi / L) / \pi$ for the small-gain density and
large-$s$ Laplace transform when $L > 2$. -/
def asympCoeff (L : ℝ) : ℝ :=
  4 * L * Real.tan (Real.pi / L) / Real.pi

/-- Defining equation for `asympCoeff`. -/
theorem asympCoeff_def (L : ℝ) :
    asympCoeff L = 4 * L * Real.tan (Real.pi / L) / Real.pi :=
  (rfl)

/-- Positivity of `asympCoeff L` when `2 < L`. -/
theorem asympCoeff_pos {L : ℝ} (hL : 2 < L) : 0 < asympCoeff L := by
  have hpiL : 0 < Real.pi / L := div_pos Real.pi_pos (by linarith)
  have hpiL2 : Real.pi / L < Real.pi / 2 := div_lt_div_of_pos_left Real.pi_pos zero_lt_two hL
  have htan : 0 < Real.tan (Real.pi / L) := Real.tan_pos_of_pos_of_lt_pi_div_two hpiL hpiL2
  rw [asympCoeff_def]
  positivity

private lemma tan_pi_div_pos {L : ℝ} (hL : 2 < L) : 0 < Real.tan (Real.pi / L) :=
  Real.tan_pos_of_pos_of_lt_pi_div_two (div_pos Real.pi_pos (by linarith))
    (div_lt_div_of_pos_left Real.pi_pos zero_lt_two hL)

private lemma intervalIntegrable_of_meas_bound {f : ℝ → ℝ} (hf : Measurable f)
    {a b C : ℝ} (hab : a ≤ b) (h1 : ∀ ψ ∈ Set.Ioo a b, |f ψ| ≤ C) :
    IntervalIntegrable f volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  refine IntegrableOn.of_bound measure_Ioc_lt_top hf.aestronglyMeasurable C ?_
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with ψ hψ
  simpa [Real.norm_eq_abs] using h1 ψ hψ

private lemma one_sub_exp_neg_le (t : ℝ) : 1 - Real.exp (-t) ≤ t := by
  linarith [Real.add_one_le_exp (-t)]

private lemma exp_neg_le_one_sub_add_sq_div_two {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (-t) ≤ 1 - t + t ^ 2 / 2 := by
  let g : ℝ → ℝ := fun u ↦ 1 - u + u ^ 2 / 2 - Real.exp (-u)
  have hg_deriv : ∀ u : ℝ, HasDerivAt g (u - 1 + Real.exp (-u)) u := by
    intro u
    have h1 : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) u := by
      simpa using (hasDerivAt_id u).const_sub (1 : ℝ)
    have h2 : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) u u := by
      simpa using (hasDerivAt_pow 2 u).div_const 2
    have h3 : HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (-Real.exp (-u)) u := by
      simpa using (hasDerivAt_id u).neg.exp
    exact ((h1.add h2).sub h3).congr_deriv (by ring)
  have hg_mono : Monotone g := by
    refine monotone_of_deriv_nonneg (fun u ↦ (hg_deriv u).differentiableAt) fun u ↦ ?_
    rw [(hg_deriv u).deriv]
    linarith [Real.add_one_le_exp (-u)]
  have hg0 : g 0 ≤ g t := hg_mono ht
  have h0 : g 0 = 0 := by simp [g]
  rw [h0] at hg0
  dsimp only [g] at hg0
  linarith

private lemma abs_exp_neg_sub_exp_neg_le {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    |Real.exp (-u) - Real.exp (-v)| ≤ |u - v| := by
  wlog huv : u ≤ v generalizing u v
  · rw [abs_sub_comm, abs_sub_comm u v]
    exact this hv hu (le_of_not_ge huv)
  rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (neg_le_neg huv))),
    abs_sub_comm u v, abs_of_nonneg (sub_nonneg.mpr huv)]
  have hfac : Real.exp (-u) - Real.exp (-v) = Real.exp (-u) * (1 - Real.exp (-(v - u))) := by
    rw [mul_sub, mul_one, ← Real.exp_add]
    congr 2
    ring
  rw [hfac]
  calc Real.exp (-u) * (1 - Real.exp (-(v - u)))
      ≤ 1 * (v - u) := mul_le_mul (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu))
        (one_sub_exp_neg_le (v - u)) (sub_nonneg.mpr (Real.exp_le_one_iff.mpr
          (neg_nonpos.mpr (sub_nonneg.mpr huv)))) zero_le_one
    _ = v - u := one_mul _

/-! ### Section 1: Single-element small-gain asymptotic and global bounds -/

/-- Strict positivity of `elementGainPDF L z` for `2 < L` and `0 < z`. -/
theorem elementGainPDF_pos {L z : ℝ} (hL : 2 < L) (hz : 0 < z) : 0 < elementGainPDF L z := by
  have hLpos : 0 < L := by linarith
  have htan : 0 < Real.tan (Real.pi / L) := tan_pi_div_pos hL
  let κ : ℝ := Real.tan (Real.pi / L)
  have hκ : 0 < κ := htan
  let c : ℝ := Real.sqrt (1 + κ ^ 2)
  have hc1 : 1 < c := by
    rw [Real.lt_sqrt zero_le_one, one_pow]
    linarith [sq_pos_of_pos hκ]
  have hint_g : IntegrableOn
      (fun ψ ↦ Real.exp (-2 * z * Real.sqrt (1 + κ ^ 2 / (Real.sin ψ) ^ 2)))
      (Set.Ioo 0 (Real.pi / 2)) := by
    refine IntegrableOn.of_bound (measure_Ioo_lt_top)
      (by fun_prop : Measurable fun ψ ↦
        Real.exp (-2 * z * Real.sqrt (1 + κ ^ 2 / (Real.sin ψ) ^ 2))).aestronglyMeasurable 1 ?_
    filter_upwards with ψ
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.sqrt_nonneg _)
  have hmono : ∫ ψ in Set.Ioo 0 (Real.pi / 2),
        Real.exp (-2 * z * Real.sqrt (1 + κ ^ 2 / (Real.sin ψ) ^ 2)) ≤
      ∫ _ in Set.Ioo 0 (Real.pi / 2), Real.exp (-2 * z * c) := by
    refine setIntegral_mono_on hint_g (integrableOn_const (by simp)) measurableSet_Ioo
      fun ψ hψ ↦ Real.exp_le_exp.mpr ?_
    have hsin_pos : 0 < Real.sin ψ :=
      Real.sin_pos_of_pos_of_lt_pi hψ.1 (by linarith [hψ.2, Real.pi_pos])
    have hsin_sq : (Real.sin ψ) ^ 2 ≤ 1 := by nlinarith [Real.sin_le_one ψ, hsin_pos]
    have hdiv : κ ^ 2 ≤ κ ^ 2 / (Real.sin ψ) ^ 2 :=
      le_div_iff₀ (sq_pos_of_pos hsin_pos) |>.mpr (mul_le_of_le_one_right (sq_nonneg _) hsin_sq)
    have hsqrt : c ≤ Real.sqrt (1 + κ ^ 2 / (Real.sin ψ) ^ 2) :=
      Real.sqrt_le_sqrt (by linarith)
    nlinarith
  have hconst : ∫ _ in Set.Ioo (0 : ℝ) (Real.pi / 2), Real.exp (-2 * z * c) =
      (Real.pi / 2) * Real.exp (-2 * z * c) := by
    simp [Real.pi_div_two_pos.le, mul_comm]
  rw [elementGainPDF_of_pos hz, intervalIntegral.integral_of_le Real.pi_div_two_pos.le,
    ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  have hbound : (2 * L / Real.pi) * ∫ ψ in Set.Ioo 0 (Real.pi / 2),
      Real.exp (-2 * z * Real.sqrt (1 + κ ^ 2 / (Real.sin ψ) ^ 2)) ≤
      L * Real.exp (-2 * z * c) := by
    calc (2 * L / Real.pi) * ∫ ψ in Set.Ioo 0 (Real.pi / 2),
          Real.exp (-2 * z * Real.sqrt (1 + κ ^ 2 / (Real.sin ψ) ^ 2))
        ≤ (2 * L / Real.pi) * ((Real.pi / 2) * Real.exp (-2 * z * c)) :=
          mul_le_mul_of_nonneg_left (hmono.trans_eq hconst) (by positivity)
      _ = L * Real.exp (-2 * z * c) := by field_simp [Real.pi_ne_zero]
  have hexp_lt : Real.exp (-2 * z * c) < Real.exp (-2 * z) :=
    Real.exp_lt_exp.mpr (by nlinarith)
  linarith [mul_lt_mul_of_pos_left hexp_lt hLpos]

private lemma inv_sin_sub_inv_le {ψ : ℝ} (hψ0 : 0 < ψ) (hψ1 : ψ < Real.pi / 2) :
    |(Real.sin ψ)⁻¹ - ψ⁻¹| ≤ Real.pi ^ 2 / 24 := by
  have hsin_pos : 0 < Real.sin ψ :=
    Real.sin_pos_of_pos_of_lt_pi hψ0 (by linarith [Real.pi_pos])
  have hsin_lt : Real.sin ψ < ψ := Real.sin_lt hψ0
  have hmul_sin : (2 / Real.pi) * ψ < Real.sin ψ := Real.mul_lt_sin hψ0 hψ1
  have hsub_cube : ψ - ψ ^ 3 / 6 < Real.sin ψ := Real.sin_gt_sub_cube hψ0
  have hnonneg : 0 ≤ (Real.sin ψ)⁻¹ - ψ⁻¹ :=
    sub_nonneg.mpr (inv_anti₀ hsin_pos hsin_lt.le)
  rw [abs_of_nonneg hnonneg, inv_eq_one_div, inv_eq_one_div,
    div_sub_div _ _ hsin_pos.ne' hψ0.ne', one_mul, mul_one]
  have hnum : ψ - Real.sin ψ ≤ ψ ^ 3 / 6 := by linarith
  have hden : (2 / Real.pi) * ψ ^ 2 ≤ Real.sin ψ * ψ := by
    have : (2 / Real.pi) * ψ * ψ ≤ Real.sin ψ * ψ :=
      mul_le_mul_of_nonneg_right hmul_sin.le hψ0.le
    linarith [show (2 / Real.pi) * ψ * ψ = (2 / Real.pi) * ψ ^ 2 by ring]
  have hden_pos : 0 < (2 / Real.pi) * ψ ^ 2 := by positivity
  calc (ψ - Real.sin ψ) / (Real.sin ψ * ψ)
      ≤ (ψ ^ 3 / 6) / ((2 / Real.pi) * ψ ^ 2) :=
        div_le_div₀ (by positivity) hnum hden_pos hden
    _ = (Real.pi / 12) * ψ := by field_simp [hψ0.ne', Real.pi_ne_zero]; ring
    _ ≤ (Real.pi / 12) * (Real.pi / 2) :=
        mul_le_mul_of_nonneg_left hψ1.le (by positivity)
    _ = Real.pi ^ 2 / 24 := by ring

private lemma abs_sqrt_sin_sub_inv_le {κ ψ : ℝ} (hκ : 0 < κ) (hψ0 : 0 < ψ)
    (hψ1 : ψ ≤ Real.pi / 2) :
    |(Real.sqrt (1 + κ ^ 2 / (Real.sin ψ) ^ 2) - 1) - κ / ψ| ≤
      1 + κ * (Real.pi ^ 2 / 24 + 1) := by
  let Rψ : ℝ := Real.sqrt (1 + κ ^ 2 / (Real.sin ψ) ^ 2) - 1
  have hR0 : 0 ≤ Rψ :=
    sub_nonneg.mpr (Real.one_le_sqrt.mpr (le_add_of_nonneg_right (by positivity)))
  rcases eq_or_lt_of_le hψ1 with rfl | hψ_lt
  · have hR_val : Rψ = Real.sqrt (1 + κ ^ 2) - 1 := by simp [Rψ, Real.sin_pi_div_two]
    have hsqrt_le : Real.sqrt (1 + κ ^ 2) ≤ 1 + κ := by
      rw [← Real.sqrt_sq (by linarith : 0 ≤ 1 + κ)]
      exact Real.sqrt_le_sqrt (by nlinarith)
    have h1 : Rψ ≤ κ := by linarith [hR_val]
    have h2 : 0 ≤ κ / (Real.pi / 2) := by positivity
    have h3 : κ / (Real.pi / 2) ≤ κ := by
      rw [div_le_iff₀ Real.pi_div_two_pos]
      have : 1 ≤ Real.pi / 2 := by linarith [Real.two_le_pi]
      nlinarith
    have hnn : 0 ≤ κ * (Real.pi ^ 2 / 24) := by positivity
    have habs : |Rψ - κ / (Real.pi / 2)| ≤ κ := abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
    exact habs.trans (by linarith)
  · have hsin_pos : 0 < Real.sin ψ :=
      Real.sin_pos_of_pos_of_lt_pi hψ0 (by linarith [Real.pi_pos])
    let a : ℝ := κ / Real.sin ψ
    have ha0 : 0 ≤ a := div_nonneg hκ.le hsin_pos.le
    have hsqrt_ge : a ≤ Real.sqrt (1 + a ^ 2) := by
      nth_rw 1 [← Real.sqrt_sq ha0]
      exact Real.sqrt_le_sqrt (by linarith)
    have hsqrt_le : Real.sqrt (1 + a ^ 2) ≤ 1 + a := by
      rw [← Real.sqrt_sq (by linarith : 0 ≤ 1 + a)]
      exact Real.sqrt_le_sqrt (by nlinarith)
    have hRa : Rψ - a = (Real.sqrt (1 + a ^ 2) - a) - 1 := by
      simp only [Rψ, a, div_pow]
      ring
    have hmid : |Rψ - a| ≤ 1 := by
      rw [hRa]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hinv : |κ * (Real.sin ψ)⁻¹ - κ * ψ⁻¹| ≤ κ * (Real.pi ^ 2 / 24 + 1) := by
      have h0 : |κ * (Real.sin ψ)⁻¹ - κ * ψ⁻¹| ≤ κ * (Real.pi ^ 2 / 24) := by
        rw [← mul_sub, abs_mul, abs_of_pos hκ]
        exact mul_le_mul_of_nonneg_left (inv_sin_sub_inv_le hψ0 hψ_lt) hκ.le
      linarith
    have ha_eq : a = κ * (Real.sin ψ)⁻¹ := by simp only [a, div_eq_mul_inv]
    change |Rψ - κ / ψ| ≤ 1 + κ * (Real.pi ^ 2 / 24 + 1)
    rw [show Rψ - κ / ψ = (Rψ - a) + (κ * (Real.sin ψ)⁻¹ - κ * ψ⁻¹) by rw [ha_eq]; ring]
    exact (abs_add_le _ _).trans (add_le_add hmid hinv)

private lemma integral_one_sub_exp_inv_sub_le {κ : ℝ} (hκ : 0 < κ) :
    ∃ C > 0, ∀ z ∈ Set.Ioc (0 : ℝ) 1,
      |(∫ ψ in (0 : ℝ)..(Real.pi / 2), (1 - Real.exp (-(2 * z * κ) / ψ))) -
        (2 * z * κ) * (-Real.log z)| ≤ C * z := by
  let M : ℝ := max (|Real.log (Real.pi / 2)|) (|Real.log (2 * κ)|)
  let C0 : ℝ := 3 / 2 + M + |Real.log (2 * κ)|
  refine ⟨2 * κ * (C0 + 1), by positivity, fun z hz ↦ ?_⟩
  have hz0 : 0 < z := hz.1
  have hz1 : z ≤ 1 := hz.2
  let a : ℝ := 2 * z * κ
  have ha0 : 0 < a := by positivity
  have haM : a ≤ 2 * κ := by nlinarith
  have hlog_eq : a * (-Real.log z) = a * (-Real.log a) + a * Real.log (2 * κ) := by
    have hmul : a = z * (2 * κ) := by ring
    rw [hmul, Real.log_mul hz0.ne' (by positivity)]
    ring
  have hmeas_g : Measurable (fun ψ : ℝ ↦ 1 - Real.exp (-a / ψ)) := by fun_prop
  have hbound_g : ∀ ψ : ℝ, ψ ∈ Set.Ioo 0 (Real.pi / 2) → |1 - Real.exp (-a / ψ)| ≤ 1 := by
    intro ψ hψ
    have hnonneg : 0 ≤ 1 - Real.exp (-a / ψ) := by
      rw [sub_nonneg, Real.exp_le_one_iff]
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha0.le) hψ.1.le
    rw [abs_of_nonneg hnonneg]
    linarith [Real.exp_pos (-a / ψ)]
  have hint_full : IntervalIntegrable (fun ψ : ℝ ↦ 1 - Real.exp (-a / ψ)) volume 0 (Real.pi / 2) :=
    intervalIntegrable_of_meas_bound hmeas_g Real.pi_div_two_pos.le hbound_g
  have hcore : |(∫ ψ in (0 : ℝ)..(Real.pi / 2), (1 - Real.exp (-a / ψ))) - a * (-Real.log a)| ≤
      (3 / 2 + M) * a := by
    rcases le_or_gt (Real.pi / 2) a with hpa | hpa
    · have h1 : |∫ ψ in (0 : ℝ)..(Real.pi / 2), (1 - Real.exp (-a / ψ))| ≤ Real.pi / 2 := by
        have hle := intervalIntegral.abs_integral_le_integral_abs Real.pi_div_two_pos.le
          (μ := volume) (f := fun ψ ↦ 1 - Real.exp (-a / ψ))
        have hmono : ∫ ψ in (0 : ℝ)..(Real.pi / 2), |1 - Real.exp (-a / ψ)| ≤
            ∫ _ in (0 : ℝ)..(Real.pi / 2), (1 : ℝ) := by
          refine intervalIntegral.integral_mono_on Real.pi_div_two_pos.le
            hint_full.abs intervalIntegrable_const fun ψ hψ ↦ ?_
          rcases eq_or_lt_of_le hψ.1 with rfl | hψ0
          · simp
          · have hnn : 0 ≤ 1 - Real.exp (-a / ψ) := by
              rw [sub_nonneg, Real.exp_le_one_iff]
              exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha0.le) hψ0.le
            rw [abs_of_nonneg hnn]
            linarith [Real.exp_pos (-a / ψ)]
        simpa using hle.trans hmono
      have hlog_le : |Real.log a| ≤ M := by
        rcases le_total a 1 with ha1 | ha1
        · have hneg1 : Real.log (Real.pi / 2) ≤ Real.log a :=
            Real.log_le_log (by positivity) hpa
          have hnonpos : Real.log a ≤ 0 := Real.log_nonpos ha0.le ha1
          rw [abs_of_nonpos hnonpos]
          have : -Real.log a ≤ |Real.log (Real.pi / 2)| := by
            linarith [neg_le_abs (Real.log (Real.pi / 2))]
          exact this.trans (le_max_left _ _)
        · have hpos1 : 0 ≤ Real.log a := Real.log_nonneg ha1
          rw [abs_of_nonneg hpos1]
          have hle1 : Real.log a ≤ Real.log (2 * κ) := Real.log_le_log ha0 haM
          exact (hle1.trans (le_abs_self _)).trans (le_max_right _ _)
      have h2 : |a * (-Real.log a)| ≤ M * a := by
        rw [abs_mul, abs_neg, abs_of_pos ha0, mul_comm]
        exact mul_le_mul_of_nonneg_right hlog_le ha0.le
      calc |(∫ ψ in (0 : ℝ)..(Real.pi / 2), (1 - Real.exp (-a / ψ))) - a * (-Real.log a)|
          ≤ |∫ ψ in (0 : ℝ)..(Real.pi / 2), (1 - Real.exp (-a / ψ))| + |a * (-Real.log a)| :=
            abs_sub _ _
        _ ≤ Real.pi / 2 + M * a := add_le_add h1 h2
        _ ≤ 1 * a + M * a := add_le_add (by linarith) le_rfl
        _ ≤ (3 / 2 + M) * a := by nlinarith
    · have hint1 : IntervalIntegrable (fun ψ : ℝ ↦ 1 - Real.exp (-a / ψ)) volume 0 a :=
        intervalIntegrable_of_meas_bound hmeas_g ha0.le fun ψ hψ ↦ hbound_g ψ ⟨hψ.1, hψ.2.trans hpa⟩
      have hint2 : IntervalIntegrable (fun ψ : ℝ ↦ 1 - Real.exp (-a / ψ)) volume a (Real.pi / 2) :=
        intervalIntegrable_of_meas_bound hmeas_g hpa.le fun ψ hψ ↦ hbound_g ψ ⟨ha0.trans hψ.1, hψ.2⟩
      have hsplit : ∫ ψ in (0 : ℝ)..(Real.pi / 2), (1 - Real.exp (-a / ψ)) =
          (∫ ψ in (0 : ℝ)..a, (1 - Real.exp (-a / ψ))) +
            (∫ ψ in a..(Real.pi / 2), (1 - Real.exp (-a / ψ))) :=
        (intervalIntegral.integral_add_adjacent_intervals hint1 hint2).symm
      have hleft : |∫ ψ in (0 : ℝ)..a, (1 - Real.exp (-a / ψ))| ≤ a := by
        have hle := intervalIntegral.abs_integral_le_integral_abs ha0.le (μ := volume)
          (f := fun ψ ↦ 1 - Real.exp (-a / ψ))
        have hmono : ∫ ψ in (0 : ℝ)..a, |1 - Real.exp (-a / ψ)| ≤ ∫ _ in (0 : ℝ)..a, (1 : ℝ) := by
          refine intervalIntegral.integral_mono_on ha0.le hint1.abs intervalIntegrable_const
            fun ψ hψ ↦ ?_
          rcases eq_or_lt_of_le hψ.1 with rfl | hψ0
          · simp
          · have hnn : 0 ≤ 1 - Real.exp (-a / ψ) := by
              rw [sub_nonneg, Real.exp_le_one_iff]
              exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha0.le) hψ0.le
            rw [abs_of_nonneg hnn]
            linarith [Real.exp_pos (-a / ψ)]
        simpa using hle.trans hmono
      have hnotmem : (0 : ℝ) ∉ [[a, Real.pi / 2]] := by
        rw [Set.uIcc_of_le hpa.le, Set.mem_Icc]
        rintro ⟨h1, _⟩
        linarith
      have hnz : ∀ ψ ∈ [[a, Real.pi / 2]], ψ ≠ (0 : ℝ) := fun ψ hψ h0 ↦ hnotmem (h0 ▸ hψ)
      have hint_inv : IntervalIntegrable (fun ψ : ℝ ↦ a / ψ) volume a (Real.pi / 2) :=
        ((intervalIntegral.intervalIntegrable_one_div hnz continuousOn_id).const_mul a).congr
          fun ψ _ ↦ by simp [div_eq_mul_inv]
      have hint_sq : IntervalIntegrable (fun ψ : ℝ ↦ (a / ψ) ^ 2 / 2) volume a (Real.pi / 2) := by
        have h1 : IntervalIntegrable (fun ψ : ℝ ↦ ψ ^ (-2 : ℤ)) volume a (Real.pi / 2) :=
          intervalIntegral.intervalIntegrable_zpow (Or.inr hnotmem)
        exact (h1.const_mul (a ^ 2 / 2)).congr fun ψ _ ↦ by
          rw [zpow_neg, zpow_two, div_pow]
          ring
      have heval_inv : ∫ ψ in a..(Real.pi / 2), a / ψ =
          a * (-Real.log a) + a * Real.log (Real.pi / 2) := by
        have h1 : (fun ψ : ℝ ↦ a / ψ) = fun ψ ↦ a * (1 / ψ) := by ext ψ; ring
        rw [h1, intervalIntegral.integral_const_mul,
          integral_one_div_of_pos ha0 Real.pi_div_two_pos,
          Real.log_div Real.pi_div_two_pos.ne' ha0.ne']
        ring
      have heval_sq : ∫ ψ in a..(Real.pi / 2), (a / ψ) ^ 2 / 2 ≤ a / 2 := by
        have h1 : (fun ψ : ℝ ↦ (a / ψ) ^ 2 / 2) = fun ψ ↦ (a ^ 2 / 2) * ψ ^ (-2 : ℤ) := by
          ext ψ
          rw [zpow_neg, zpow_two, div_pow]
          ring
        have heval : ∫ ψ in a..(Real.pi / 2), (a / ψ) ^ 2 / 2 =
            (a ^ 2 / 2) * (a⁻¹ - (Real.pi / 2)⁻¹) := by
          rw [h1, intervalIntegral.integral_const_mul,
            integral_zpow (Or.inr ⟨by decide, hnotmem⟩)]
          simp only [show (-2 : ℤ) + 1 = -1 by decide, zpow_neg_one, Int.cast_neg]
          ring
        rw [heval]
        have hpos_pi : 0 < (Real.pi / 2)⁻¹ := inv_pos.mpr Real.pi_div_two_pos
        calc (a ^ 2 / 2) * (a⁻¹ - (Real.pi / 2)⁻¹)
            ≤ (a ^ 2 / 2) * a⁻¹ := by nlinarith
          _ = a / 2 := by field_simp [ha0.ne']
      have hdiff_bound : |∫ ψ in a..(Real.pi / 2), ((1 - Real.exp (-a / ψ)) - a / ψ)| ≤ a / 2 := by
        have hle := intervalIntegral.abs_integral_le_integral_abs hpa.le (μ := volume)
          (f := fun ψ ↦ (1 - Real.exp (-a / ψ)) - a / ψ)
        have hmono : ∫ ψ in a..(Real.pi / 2), |(1 - Real.exp (-a / ψ)) - a / ψ| ≤
            ∫ ψ in a..(Real.pi / 2), (a / ψ) ^ 2 / 2 := by
          refine intervalIntegral.integral_mono_on hpa.le (hint2.sub hint_inv).abs hint_sq
            fun ψ hψ ↦ ?_
          have hψ0 : 0 < ψ := ha0.trans_le hψ.1
          have ht : 0 ≤ a / ψ := div_nonneg ha0.le hψ0.le
          have hup : Real.exp (-(a / ψ)) ≤ 1 - a / ψ + (a / ψ) ^ 2 / 2 :=
            exp_neg_le_one_sub_add_sq_div_two ht
          have hlo : 1 - Real.exp (-(a / ψ)) ≤ a / ψ := one_sub_exp_neg_le (a / ψ)
          rw [show -a / ψ = -(a / ψ) by ring, abs_sub_comm, abs_of_nonneg (by linarith)]
          linarith
        exact hle.trans (hmono.trans heval_sq)
      have hright_eq : ∫ ψ in a..(Real.pi / 2), (1 - Real.exp (-a / ψ)) =
          (∫ ψ in a..(Real.pi / 2), ((1 - Real.exp (-a / ψ)) - a / ψ)) +
            (∫ ψ in a..(Real.pi / 2), a / ψ) := by
        rw [← intervalIntegral.integral_add (hint2.sub hint_inv) hint_inv]
        refine intervalIntegral.integral_congr fun ψ _ ↦ by ring
      have hlogpi : |a * Real.log (Real.pi / 2)| ≤ M * a := by
        rw [abs_mul, abs_of_pos ha0, mul_comm]
        exact mul_le_mul_of_nonneg_right (le_max_left _ _) ha0.le
      rw [hsplit, hright_eq, heval_inv]
      have htri_in :
          |(∫ ψ in (0 : ℝ)..a, (1 - Real.exp (-a / ψ))) +
            (∫ ψ in a..(Real.pi / 2), (1 - Real.exp (-a / ψ) - a / ψ)) +
            a * Real.log (Real.pi / 2)| ≤
          |∫ ψ in (0 : ℝ)..a, (1 - Real.exp (-a / ψ))| +
            |∫ ψ in a..(Real.pi / 2), (1 - Real.exp (-a / ψ) - a / ψ)| +
            |a * Real.log (Real.pi / 2)| := by
        calc |(∫ ψ in (0 : ℝ)..a, (1 - Real.exp (-a / ψ))) +
              (∫ ψ in a..(Real.pi / 2), (1 - Real.exp (-a / ψ) - a / ψ)) +
              a * Real.log (Real.pi / 2)|
            ≤ |(∫ ψ in (0 : ℝ)..a, (1 - Real.exp (-a / ψ))) +
                (∫ ψ in a..(Real.pi / 2), (1 - Real.exp (-a / ψ) - a / ψ))| +
              |a * Real.log (Real.pi / 2)| := abs_add_le _ _
          _ ≤ (|∫ ψ in (0 : ℝ)..a, (1 - Real.exp (-a / ψ))| +
                |∫ ψ in a..(Real.pi / 2), (1 - Real.exp (-a / ψ) - a / ψ)|) +
              |a * Real.log (Real.pi / 2)| := by
              gcongr
              exact abs_add_le _ _
      calc |((∫ ψ in (0 : ℝ)..a, (1 - Real.exp (-a / ψ))) +
            ((∫ ψ in a..(Real.pi / 2), (1 - Real.exp (-a / ψ) - a / ψ)) +
              (a * (-Real.log a) + a * Real.log (Real.pi / 2)))) - a * (-Real.log a)|
          = |(∫ ψ in (0 : ℝ)..a, (1 - Real.exp (-a / ψ))) +
              (∫ ψ in a..(Real.pi / 2), (1 - Real.exp (-a / ψ) - a / ψ)) +
              a * Real.log (Real.pi / 2)| := by congr 1; ring
        _ ≤ |∫ ψ in (0 : ℝ)..a, (1 - Real.exp (-a / ψ))| +
              |∫ ψ in a..(Real.pi / 2), (1 - Real.exp (-a / ψ) - a / ψ)| +
              |a * Real.log (Real.pi / 2)| := htri_in
        _ ≤ a + a / 2 + M * a := add_le_add (add_le_add hleft hdiff_bound) hlogpi
        _ = (3 / 2 + M) * a := by ring
  rw [hlog_eq]
  have hlog2k : |a * Real.log (2 * κ)| ≤ |Real.log (2 * κ)| * a := by
    rw [abs_mul, abs_of_pos ha0, mul_comm]
  calc |(∫ ψ in (0 : ℝ)..(Real.pi / 2), (1 - Real.exp (-a / ψ))) -
          (a * (-Real.log a) + a * Real.log (2 * κ))|
      = |((∫ ψ in (0 : ℝ)..(Real.pi / 2), (1 - Real.exp (-a / ψ))) - a * (-Real.log a)) -
          a * Real.log (2 * κ)| := by ring_nf
    _ ≤ |(∫ ψ in (0 : ℝ)..(Real.pi / 2), (1 - Real.exp (-a / ψ))) - a * (-Real.log a)| +
          |a * Real.log (2 * κ)| := abs_sub _ _
    _ ≤ (3 / 2 + M) * a + |Real.log (2 * κ)| * a := add_le_add hcore hlog2k
    _ = C0 * a := by simp only [C0]; ring
    _ ≤ (2 * κ * (C0 + 1)) * z := by
        have hC0 : 0 ≤ C0 := by
          have : 0 ≤ M := le_trans (abs_nonneg _) (le_max_left _ _)
          positivity
        have : C0 * a = (2 * κ * C0) * z := by simp only [a]; ring
        rw [this]
        nlinarith

/-- Sharp uniform $O(z)$ small-argument approximation on `(0, 1]` for `elementGainPDF L`. -/
theorem exists_abs_elementGainPDF_sub_le {L : ℝ} (hL : 2 < L) :
    ∃ C > 0, ∀ z ∈ Set.Ioc (0 : ℝ) 1,
      |elementGainPDF L z - asympCoeff L * z * (-Real.log z)| ≤ C * z := by
  have hLpos : 0 < L := by linarith
  let κ : ℝ := Real.tan (Real.pi / L)
  have hκ : 0 < κ := tan_pi_div_pos hL
  obtain ⟨C_tail, hC_tail_pos, htail⟩ := integral_one_sub_exp_inv_sub_le hκ
  let C1 : ℝ := 1 + κ * (Real.pi ^ 2 / 24 + 1)
  have hC1_pos : 0 < C1 := by positivity
  let C : ℝ := 2 * L + (2 * L / Real.pi) * (Real.pi * C1 + C_tail)
  refine ⟨C, by positivity, fun z hz ↦ ?_⟩
  have hz0 : 0 < z := hz.1
  let R : ℝ → ℝ := fun ψ ↦ Real.sqrt (1 + κ ^ 2 / (Real.sin ψ) ^ 2) - 1
  let I : ℝ := ∫ ψ in (0 : ℝ)..(Real.pi / 2), (1 - Real.exp (-2 * z * R ψ))
  have hmeas_R : Measurable (fun ψ ↦ 1 - Real.exp (-2 * z * R ψ)) := by fun_prop
  have hbound_R : ∀ ψ ∈ Set.Ioo 0 (Real.pi / 2), |1 - Real.exp (-2 * z * R ψ)| ≤ 1 := by
    intro ψ _
    have hR0 : 0 ≤ R ψ :=
      sub_nonneg.mpr (Real.one_le_sqrt.mpr (le_add_of_nonneg_right (by positivity)))
    have hnn : 0 ≤ 1 - Real.exp (-2 * z * R ψ) := by
      rw [sub_nonneg, Real.exp_le_one_iff]
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) hR0
    rw [abs_of_nonneg hnn]
    linarith [Real.exp_pos (-2 * z * R ψ)]
  have hint_R : IntervalIntegrable (fun ψ ↦ 1 - Real.exp (-2 * z * R ψ)) volume 0 (Real.pi / 2) :=
    intervalIntegrable_of_meas_bound hmeas_R Real.pi_div_two_pos.le hbound_R
  have hint_expR : IntervalIntegrable
      (fun ψ ↦ Real.exp (-2 * z * Real.sqrt (1 + κ ^ 2 / (Real.sin ψ) ^ 2)))
      volume 0 (Real.pi / 2) :=
    intervalIntegrable_of_meas_bound (by fun_prop) Real.pi_div_two_pos.le fun ψ _ ↦ by
      rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.sqrt_nonneg _)
  have hf_eq : elementGainPDF L z = (2 * L / Real.pi) * Real.exp (-2 * z) * I := by
    have hsub_int : ∫ ψ in (0 : ℝ)..(Real.pi / 2),
        Real.exp (-2 * z * Real.sqrt (1 + κ ^ 2 / (Real.sin ψ) ^ 2)) =
        Real.exp (-2 * z) * ∫ ψ in (0 : ℝ)..(Real.pi / 2), Real.exp (-2 * z * R ψ) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun ψ _ ↦ ?_
      rw [← Real.exp_add]
      congr 1
      dsimp only [R]
      ring
    have hI_eq : I = Real.pi / 2 - ∫ ψ in (0 : ℝ)..(Real.pi / 2), Real.exp (-2 * z * R ψ) := by
      have hint_one : IntervalIntegrable (fun _ : ℝ ↦ (1 : ℝ)) volume 0 (Real.pi / 2) :=
        intervalIntegrable_const
      have hint_e : IntervalIntegrable (fun ψ ↦ Real.exp (-2 * z * R ψ)) volume 0 (Real.pi / 2) :=
        (hint_one.sub hint_R).congr fun ψ _ ↦ by ring
      rw [show I = ∫ ψ in (0 : ℝ)..(Real.pi / 2), (1 - Real.exp (-2 * z * R ψ)) from rfl,
        intervalIntegral.integral_sub hint_one hint_e]
      simp
    rw [elementGainPDF_of_pos hz0]
    change L * Real.exp (-2 * z) - (2 * L / Real.pi) *
        ∫ ψ in (0 : ℝ)..(Real.pi / 2),
          Real.exp (-2 * z * Real.sqrt (1 + κ ^ 2 / (Real.sin ψ) ^ 2)) =
      (2 * L / Real.pi) * Real.exp (-2 * z) * I
    rw [hsub_int, hI_eq]
    field_simp [Real.pi_ne_zero]
  have hI_nonneg : 0 ≤ I := by
    refine intervalIntegral.integral_nonneg Real.pi_div_two_pos.le fun ψ _ ↦ ?_
    have hR0 : 0 ≤ R ψ :=
      sub_nonneg.mpr (Real.one_le_sqrt.mpr (le_add_of_nonneg_right (by positivity)))
    rw [sub_nonneg, Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) hR0
  have hI_le : I ≤ Real.pi / 2 := by
    have h1 : I ≤ ∫ _ in (0 : ℝ)..(Real.pi / 2), (1 : ℝ) := by
      refine intervalIntegral.integral_mono_on Real.pi_div_two_pos.le hint_R
        intervalIntegrable_const fun ψ _ ↦ ?_
      linarith [Real.exp_pos (-2 * z * R ψ)]
    simpa using h1
  have hstep1 : |elementGainPDF L z - (2 * L / Real.pi) * I| ≤ (2 * L) * z := by
    rw [hf_eq, show (2 * L / Real.pi) * Real.exp (-2 * z) * I - (2 * L / Real.pi) * I =
      -((2 * L / Real.pi) * (1 - Real.exp (-2 * z)) * I) by ring, abs_neg]
    have h1m : 0 ≤ 1 - Real.exp (-2 * z) := by
      rw [sub_nonneg, Real.exp_le_one_iff]
      linarith
    rw [abs_of_nonneg (by positivity)]
    calc (2 * L / Real.pi) * (1 - Real.exp (-2 * z)) * I
        ≤ (2 * L / Real.pi) * (2 * z) * (Real.pi / 2) := by
          gcongr
          simpa [neg_mul] using one_sub_exp_neg_le (2 * z)
      _ = 2 * L * z := by field_simp [Real.pi_ne_zero]
  let J : ℝ := ∫ ψ in (0 : ℝ)..(Real.pi / 2), (1 - Real.exp (-(2 * z * κ) / ψ))
  have hmeas_J : Measurable (fun ψ : ℝ ↦ 1 - Real.exp (-(2 * z * κ) / ψ)) := by fun_prop
  have hint_J : IntervalIntegrable (fun ψ : ℝ ↦ 1 - Real.exp (-(2 * z * κ) / ψ))
      volume 0 (Real.pi / 2) :=
    intervalIntegrable_of_meas_bound hmeas_J Real.pi_div_two_pos.le (C := 1) fun ψ hψ ↦ by
      have hnn : 0 ≤ 1 - Real.exp (-(2 * z * κ) / ψ) := by
        rw [sub_nonneg, Real.exp_le_one_iff]
        exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) hψ.1.le
      rw [abs_of_nonneg hnn]
      linarith [Real.exp_pos (-(2 * z * κ) / ψ)]
  have hstep2 : |I - J| ≤ (Real.pi * C1) * z := by
    have hsub : I - J = ∫ ψ in (0 : ℝ)..(Real.pi / 2),
        ((1 - Real.exp (-2 * z * R ψ)) - (1 - Real.exp (-(2 * z * κ) / ψ))) :=
      (intervalIntegral.integral_sub hint_R hint_J).symm
    have hle := intervalIntegral.abs_integral_le_integral_abs Real.pi_div_two_pos.le (μ := volume)
      (f := fun ψ ↦ (1 - Real.exp (-2 * z * R ψ)) - (1 - Real.exp (-(2 * z * κ) / ψ)))
    have hmono : ∫ ψ in (0 : ℝ)..(Real.pi / 2),
          |(1 - Real.exp (-2 * z * R ψ)) - (1 - Real.exp (-(2 * z * κ) / ψ))| ≤
        ∫ _ in (0 : ℝ)..(Real.pi / 2), (2 * C1 * z) := by
      refine intervalIntegral.integral_mono_on Real.pi_div_two_pos.le (hint_R.sub hint_J).abs
        intervalIntegrable_const fun ψ hψ ↦ ?_
      rcases eq_or_lt_of_le hψ.1 with rfl | hψ0
      · simp only [R, Real.sin_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          div_zero, add_zero, Real.sqrt_one, sub_self, mul_zero, Real.exp_zero, abs_zero]
        positivity
      · have hR0 : 0 ≤ R ψ :=
          sub_nonneg.mpr (Real.one_le_sqrt.mpr (le_add_of_nonneg_right (by positivity)))
        have heq : (1 - Real.exp (-2 * z * R ψ)) - (1 - Real.exp (-(2 * z * κ) / ψ)) =
            Real.exp (-(2 * z * κ / ψ)) - Real.exp (-(2 * z * R ψ)) := by ring_nf
        rw [heq]
        have hcmp := abs_exp_neg_sub_exp_neg_le
          (show 0 ≤ 2 * z * κ / ψ by positivity)
          (show 0 ≤ 2 * z * R ψ by positivity)
        have hR_diff : |κ / ψ - R ψ| ≤ C1 := by
          rw [abs_sub_comm]
          exact abs_sqrt_sin_sub_inv_le hκ hψ0 hψ.2
        calc |Real.exp (-(2 * z * κ / ψ)) - Real.exp (-(2 * z * R ψ))|
            ≤ |2 * z * κ / ψ - 2 * z * R ψ| := hcmp
          _ = (2 * z) * |κ / ψ - R ψ| := by
              rw [show 2 * z * κ / ψ - 2 * z * R ψ = (2 * z) * (κ / ψ - R ψ) by ring,
                abs_mul, abs_of_pos (by positivity)]
          _ ≤ (2 * z) * C1 := mul_le_mul_of_nonneg_left hR_diff (by positivity)
          _ = 2 * C1 * z := by ring
    calc |I - J|
        = |∫ ψ in (0 : ℝ)..(Real.pi / 2),
            ((1 - Real.exp (-2 * z * R ψ)) - (1 - Real.exp (-(2 * z * κ) / ψ)))| :=
          congrArg abs hsub
      _ ≤ ∫ _ in (0 : ℝ)..(Real.pi / 2), (2 * C1 * z) := hle.trans hmono
      _ = (Real.pi / 2) * (2 * C1 * z) := by simp; ring
      _ = (Real.pi * C1) * z := by ring
  have hstep3 : |J - (2 * z * κ) * (-Real.log z)| ≤ C_tail * z := htail z hz
  have hasymp_eq : asympCoeff L * z * (-Real.log z) =
      (2 * L / Real.pi) * ((2 * z * κ) * (-Real.log z)) := by
    rw [asympCoeff_def]
    dsimp only [κ]
    ring
  rw [hasymp_eq]
  have hpi_nn : 0 ≤ 2 * L / Real.pi := by positivity
  have htri : |elementGainPDF L z - (2 * L / Real.pi) * ((2 * z * κ) * (-Real.log z))| ≤
      |elementGainPDF L z - (2 * L / Real.pi) * I| +
        (2 * L / Real.pi) * (|I - J| + |J - (2 * z * κ) * (-Real.log z)|) := by
    calc |elementGainPDF L z - (2 * L / Real.pi) * ((2 * z * κ) * (-Real.log z))|
        = |(elementGainPDF L z - (2 * L / Real.pi) * I) +
            (2 * L / Real.pi) * ((I - J) + (J - (2 * z * κ) * (-Real.log z)))| := by
          congr 1; ring
      _ ≤ |elementGainPDF L z - (2 * L / Real.pi) * I| +
            |(2 * L / Real.pi) * ((I - J) + (J - (2 * z * κ) * (-Real.log z)))| :=
          abs_add_le _ _
      _ = |elementGainPDF L z - (2 * L / Real.pi) * I| +
            (2 * L / Real.pi) * |(I - J) + (J - (2 * z * κ) * (-Real.log z))| := by
          rw [abs_mul, abs_of_nonneg hpi_nn]
      _ ≤ |elementGainPDF L z - (2 * L / Real.pi) * I| +
            (2 * L / Real.pi) * (|I - J| + |J - (2 * z * κ) * (-Real.log z)|) := by
          gcongr
          exact abs_add_le _ _
  calc |elementGainPDF L z - (2 * L / Real.pi) * ((2 * z * κ) * (-Real.log z))|
      ≤ 2 * L * z + (2 * L / Real.pi) * ((Real.pi * C1) * z + C_tail * z) :=
        htri.trans (add_le_add hstep1 (mul_le_mul_of_nonneg_left (add_le_add hstep2 hstep3) hpi_nn))
    _ = C * z := by simp only [C]; ring

/-- Repaired small-argument asymptotic for `elementGainPDF L`: as $z \to 0^+$,
$f_{z_i}(z) / ((4 L \tan(\pi / L) / \pi) z (-\ln z)) \to 1$. -/
theorem tendsto_elementGainPDF_div_nhdsGT_zero {L : ℝ} (hL : 2 < L) :
    Tendsto (fun z ↦ elementGainPDF L z / (asympCoeff L * z * (-Real.log z)))
      (𝓝[>] 0) (𝓝 1) := by
  obtain ⟨C, hC, hbound⟩ := exists_abs_elementGainPDF_sub_le hL
  have hA : 0 < asympCoeff L := asympCoeff_pos hL
  have hlim_zero : Tendsto (fun z : ℝ ↦ C / (asympCoeff L * (-Real.log z))) (𝓝[>] 0) (𝓝 0) := by
    have hden : Tendsto (fun z : ℝ ↦ asympCoeff L * (-Real.log z)) (𝓝[>] 0) atTop :=
      (tendsto_neg_atTop_iff.mpr Real.tendsto_log_nhdsGT_zero).const_mul_atTop hA
    exact tendsto_const_nhds.div_atTop hden
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one,
    (Metric.tendsto_nhds.mp hlim_zero ε hε)] with z hz1 hz2
  have hz_pos : 0 < z := hz1.1
  have hz_lt1 : z < 1 := hz1.2
  have hlog_ne : Real.log z ≠ 0 := (Real.log_neg hz_pos hz_lt1).ne
  have hlog_pos : 0 < -Real.log z := neg_pos.mpr (Real.log_neg hz_pos hz_lt1)
  have hden_pos : 0 < asympCoeff L * z * (-Real.log z) := by positivity
  rw [Real.dist_eq, show elementGainPDF L z / (asympCoeff L * z * (-Real.log z)) - 1 =
    (elementGainPDF L z - asympCoeff L * z * (-Real.log z)) /
      (asympCoeff L * z * (-Real.log z)) by
        field_simp [hA.ne', hz_pos.ne', hlog_ne]; ring,
    abs_div, abs_of_pos hden_pos]
  have hle : |elementGainPDF L z - asympCoeff L * z * (-Real.log z)| /
      (asympCoeff L * z * (-Real.log z)) ≤ C / (asympCoeff L * (-Real.log z)) := by
    calc |elementGainPDF L z - asympCoeff L * z * (-Real.log z)| /
          (asympCoeff L * z * (-Real.log z))
        ≤ (C * z) / (asympCoeff L * z * (-Real.log z)) :=
          div_le_div_of_nonneg_right (hbound z ⟨hz_pos, hz_lt1.le⟩) hden_pos.le
      _ = C / (asympCoeff L * (-Real.log z)) := by
          field_simp [hz_pos.ne', hlog_ne]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hz2
  exact hle.trans_lt hz2

/-- Upper bound on `elementGainPDF L z` over `(0, 1]`. -/
theorem exists_elementGainPDF_le_Ioc {L : ℝ} (hL : 2 < L) :
    ∃ C > 0, ∀ z ∈ Set.Ioc (0 : ℝ) 1, elementGainPDF L z ≤ C * z * (1 + |Real.log z|) := by
  obtain ⟨C0, hC0, hbound⟩ := exists_abs_elementGainPDF_sub_le hL
  refine ⟨max (asympCoeff L) C0, lt_max_of_lt_left (asympCoeff_pos hL), fun z hz ↦ ?_⟩
  have h1 := (le_abs_self _).trans (hbound z hz)
  have hlog : -Real.log z = |Real.log z| :=
    (abs_of_nonpos (Real.log_nonpos hz.1.le hz.2)).symm
  have hA : asympCoeff L ≤ max (asympCoeff L) C0 := le_max_left _ _
  have hC : C0 ≤ max (asympCoeff L) C0 := le_max_right _ _
  have hz0 : 0 ≤ z := hz.1.le
  calc elementGainPDF L z
      ≤ asympCoeff L * z * (-Real.log z) + C0 * z := by linarith
    _ = asympCoeff L * z * |Real.log z| + C0 * z := by rw [hlog]
    _ ≤ max (asympCoeff L) C0 * z * |Real.log z| + max (asympCoeff L) C0 * z := by gcongr
    _ = max (asympCoeff L) C0 * z * (1 + |Real.log z|) := by ring

/-- Global upper bound on `elementGainPDF L z` for all `z > 0`. -/
theorem exists_elementGainPDF_global_bound {L : ℝ} (hL : 2 < L) :
    ∃ C > 0, ∀ z > 0, elementGainPDF L z ≤ C * z * (1 + |Real.log z|) := by
  obtain ⟨C0, hC0, hIoc⟩ := exists_elementGainPDF_le_Ioc hL
  have hLpos : 0 < L := by linarith
  refine ⟨max C0 L, lt_max_of_lt_left hC0, fun z hz ↦ ?_⟩
  rcases le_or_gt z 1 with hz1 | hz1
  · calc elementGainPDF L z
        ≤ C0 * z * (1 + |Real.log z|) := hIoc z ⟨hz, hz1⟩
      _ ≤ max C0 L * z * (1 + |Real.log z|) := by gcongr; exact le_max_left _ _
  · have hexp : Real.exp (-2 * z) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hlog : 1 ≤ 1 + |Real.log z| := le_add_of_nonneg_right (abs_nonneg _)
    calc elementGainPDF L z
        ≤ L * Real.exp (-2 * z) := elementGainPDF_le_mul_exp hL hz
      _ ≤ L * 1 := mul_le_mul_of_nonneg_left hexp hLpos.le
      _ ≤ L * z := mul_le_mul_of_nonneg_left hz1.le hLpos.le
      _ ≤ L * z * (1 + |Real.log z|) := le_mul_of_one_le_right (by positivity) hlog
      _ ≤ max C0 L * z * (1 + |Real.log z|) := by gcongr; exact le_max_right _ _

/-- Literal printed small-argument PDF approximation formula in Eq. (18b) without the correcting
sign reversal inside the logarithm. -/
def literalEq18b (L z : ℝ) : ℝ :=
  (4 * L / Real.pi) * z * Real.log (z * Real.tan (Real.pi / L)) * Real.tan (Real.pi / L)

/-- Defining equation for `literalEq18b`. -/
theorem literalEq18b_def (L z : ℝ) :
    literalEq18b L z =
      (4 * L / Real.pi) * z * Real.log (z * Real.tan (Real.pi / L)) * Real.tan (Real.pi / L) :=
  (rfl)

/-- Erratum: for `2 < L` and small `0 < z < cot (π / L)`, `literalEq18b L z < 0`, contradicting
`elementGainPDF_pos`. -/
theorem literalEq18b_neg {L z : ℝ} (hL : 2 < L) (hz0 : 0 < z)
    (hz1 : z * Real.tan (Real.pi / L) < 1) : literalEq18b L z < 0 := by
  have hLpos : 0 < L := by linarith
  have htan : 0 < Real.tan (Real.pi / L) := tan_pi_div_pos hL
  have hlog : Real.log (z * Real.tan (Real.pi / L)) < 0 :=
    Real.log_neg (mul_pos hz0 htan) hz1
  rw [literalEq18b_def]
  exact mul_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (mul_pos (by positivity) hz0) hlog) htan

/-- Erratum ratio: `elementGainPDF L z / literalEq18b L z` approaches `-1` (not `1`) as `z → 0+`. -/
theorem tendsto_elementGainPDF_div_literalEq18b {L : ℝ} (hL : 2 < L) :
    Tendsto (fun z ↦ elementGainPDF L z / literalEq18b L z) (𝓝[>] 0) (𝓝 (-1)) := by
  have htan : 0 < Real.tan (Real.pi / L) := tan_pi_div_pos hL
  have hratio : Tendsto (fun z ↦ asympCoeff L * z * (-Real.log z) / literalEq18b L z)
      (𝓝[>] 0) (𝓝 (-1)) := by
    have hlog_inv : Tendsto (fun z : ℝ ↦ Real.log (Real.tan (Real.pi / L)) / (-Real.log z))
        (𝓝[>] 0) (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_neg_atTop_iff.mpr Real.tendsto_log_nhdsGT_zero)
    have hden_lim : Tendsto (fun z : ℝ ↦ -(1 - Real.log (Real.tan (Real.pi / L)) / (-Real.log z)))
        (𝓝[>] 0) (𝓝 (-1)) := by
      simpa using (tendsto_const_nhds.sub hlog_inv).neg
    have hinv_lim : Tendsto
        (fun z : ℝ ↦ (-(1 - Real.log (Real.tan (Real.pi / L)) / (-Real.log z)))⁻¹)
        (𝓝[>] 0) (𝓝 ((-1 : ℝ)⁻¹)) :=
      hden_lim.inv₀ (by norm_num)
    rw [inv_neg, inv_one] at hinv_lim
    refine hinv_lim.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (lt_min zero_lt_one (inv_pos.mpr htan))] with z hz
    have hz0 : z ≠ 0 := hz.1.ne'
    have hz1 : z < 1 := hz.2.trans_le (min_le_left _ _)
    have hztan : z * Real.tan (Real.pi / L) < 1 := by
      have : z < (Real.tan (Real.pi / L))⁻¹ := hz.2.trans_le (min_le_right _ _)
      exact (lt_div_iff₀ htan).mp (by simpa [div_eq_mul_inv, one_mul] using this)
    have hlit_ne : literalEq18b L z ≠ 0 := (literalEq18b_neg hL hz.1 hztan).ne
    have hlog_ne : Real.log z ≠ 0 := (Real.log_neg hz.1 hz1).ne
    have hA_ne : asympCoeff L ≠ 0 := (asympCoeff_pos hL).ne'
    have hlit : literalEq18b L z = asympCoeff L * z * (-Real.log z) *
        (-(1 - Real.log (Real.tan (Real.pi / L)) / (-Real.log z))) := by
      rw [literalEq18b_def, asympCoeff_def, Real.log_mul hz0 htan.ne']
      field_simp [Real.pi_ne_zero, hlog_ne]
      ring
    have hden_eq : -(1 - Real.log (Real.tan (Real.pi / L)) / (-Real.log z)) ≠ 0 := by
      intro h0
      apply hlit_ne
      rw [hlit, h0, mul_zero]
    rw [hlit]
    field_simp [hA_ne, hz0, hlog_ne, hden_eq]
  have hmul := (tendsto_elementGainPDF_div_nhdsGT_zero hL).mul hratio
  rw [one_mul] at hmul
  refine hmul.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (lt_min zero_lt_one (inv_pos.mpr htan))] with z hz
  have hz1 : z < 1 := hz.2.trans_le (min_le_left _ _)
  have hztan : z * Real.tan (Real.pi / L) < 1 := by
    have : z < (Real.tan (Real.pi / L))⁻¹ := hz.2.trans_le (min_le_right _ _)
    exact (lt_div_iff₀ htan).mp (by simpa [div_eq_mul_inv, one_mul] using this)
  have hlit_ne : literalEq18b L z ≠ 0 := (literalEq18b_neg hL hz.1 hztan).ne
  have hlog_neg : Real.log z < 0 := Real.log_neg hz.1 hz1
  have hA_ne : asympCoeff L ≠ 0 := (asympCoeff_pos hL).ne'
  field_simp [hA_ne, hz.1.ne', hlog_neg.ne, hlit_ne]

/-! ### Section 2: Laplace transforms and large-argument asymptotics -/

/-- Laplace transform
$\mathcal{L}_{z_i}(s) = \int_0^\infty f_{z_i}(z) \mathrm{e}^{-s z}\,\mathrm{d}z$
of the single-element effective channel gain. -/
def elementGainLaplace (L s : ℝ) : ℝ :=
  ∫ z in Set.Ioi (0 : ℝ), elementGainPDF L z * Real.exp (-s * z)

/-- Defining equation for `elementGainLaplace`. -/
theorem elementGainLaplace_def (L s : ℝ) :
    elementGainLaplace L s = ∫ z in Set.Ioi (0 : ℝ), elementGainPDF L z * Real.exp (-s * z) :=
  (rfl)

/-- Integrability of `z ↦ elementGainPDF L z * exp (-s * z)` on `(0, ∞)` for `2 < L` and
`-2 < s`. -/
theorem integrableOn_elementGainPDF_mul_exp {L s : ℝ} (hL : 2 < L) (hs : -2 < s) :
    IntegrableOn (fun z ↦ elementGainPDF L z * Real.exp (-s * z)) (Set.Ioi 0) := by
  have hexp_int : IntegrableOn (fun z : ℝ ↦ L * Real.exp (-(s + 2) * z)) (Set.Ioi 0) :=
    (integrableOn_exp_mul_Ioi (by linarith : -(s + 2) < 0) 0).const_mul L
  refine Integrable.mono' hexp_int
    ((measurable_elementGainPDF L).mul (by fun_prop)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (elementGainPDF_nonneg hL z) (Real.exp_pos _).le)]
  calc elementGainPDF L z * Real.exp (-s * z)
      ≤ (L * Real.exp (-2 * z)) * Real.exp (-s * z) :=
        mul_le_mul_of_nonneg_right (elementGainPDF_le_mul_exp hL hz) (Real.exp_pos _).le
    _ = L * Real.exp (-(s + 2) * z) := by
        rw [mul_assoc, ← Real.exp_add]
        congr 2
        ring

/-- Expectation representation and integrability of `exp(-s * z_i)`: for `2 < L` and `-2 < s`,
`exp(-s * z_i)` is `P`-integrable and `𝔼[exp(-s * z_i)] = elementGainLaplace L s`. -/
theorem elementGainLaplace_eq_expectation {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℕ} {L s : ℝ} {h g θ : Fin N → Ω → ℝ} (hL : 2 < L) (hs : -2 < s) (i : Fin N)
    [ch : IsRISPhaseErrorChannel P L h g θ] :
    Integrable (fun ω ↦
        Real.exp (-s * elementGain (fun j ↦ h j ω) (fun j ↦ g j ω) (fun j ↦ θ j ω) i)) P ∧
      ∫ ω, Real.exp (-s * elementGain (fun j ↦ h j ω) (fun j ↦ g j ω) (fun j ↦ θ j ω) i) ∂P =
        elementGainLaplace L s := by
  have hprop1 := proposition1_hasPDF_channel_elementGain (P := P) hL i
  let Z : Ω → ℝ := fun ω ↦ elementGain (fun j ↦ h j ω) (fun j ↦ g j ω) (fun j ↦ θ j ω) i
  have hmeas_exp : AEStronglyMeasurable (fun z : ℝ ↦ Real.exp (-s * z))
      (volume.withDensity fun z ↦ ENNReal.ofReal (elementGainPDF L z)) :=
    (by fun_prop : Measurable fun z : ℝ ↦ Real.exp (-s * z)).aestronglyMeasurable
  have hint_full : Integrable (fun z : ℝ ↦ elementGainPDF L z * Real.exp (-s * z)) :=
    (integrableOn_iff_integrable_of_support_subset (s := Set.Ioi 0) fun z hz ↦ by
      by_contra hle
      exact hz (by simp [elementGainPDF_of_nonpos (not_lt.mp hle)])).mp
      (integrableOn_elementGainPDF_mul_exp hL hs)
  have hint_wd : Integrable (fun z : ℝ ↦ Real.exp (-s * z))
      (volume.withDensity fun z ↦ ENNReal.ofReal (elementGainPDF L z)) :=
    (TauCeti.Probability.integrable_withDensity_ofReal_iff
      (measurable_elementGainPDF L).aemeasurable
      (ae_of_all _ (elementGainPDF_nonneg hL))).mpr
      (by simpa only [smul_eq_mul] using hint_full)
  have hint_Z : Integrable (fun ω ↦ Real.exp (-s * Z ω)) P :=
    (integrable_map_measure (g := fun z : ℝ ↦ Real.exp (-s * z))
      (hprop1.2 ▸ hmeas_exp) hprop1.1.aemeasurable).mp (hprop1.2 ▸ hint_wd)
  have hmap_eq : ∫ ω, Real.exp (-s * Z ω) ∂P =
      ∫ z, Real.exp (-s * z) ∂(P.map Z) :=
    (integral_map hprop1.1.aemeasurable (hprop1.2 ▸ hmeas_exp)).symm
  refine ⟨hint_Z, ?_⟩
  rw [hmap_eq, hprop1.2, TauCeti.Probability.integral_withDensity_ofReal
    (measurable_elementGainPDF L).aemeasurable (ae_of_all _ (elementGainPDF_nonneg hL)),
    elementGainLaplace_def, ← setIntegral_eq_integral_of_forall_compl_eq_zero]
  · refine setIntegral_congr_fun measurableSet_Ioi fun z _ ↦ ?_
    rw [smul_eq_mul]
  · intro z hz
    rw [elementGainPDF_of_nonpos (not_lt.mp hz), zero_smul]

/-- Closed-form finite-interval integral representation of `elementGainLaplace` for `2 < L` and
`-2 < s` via Fubini's theorem. -/
theorem elementGainLaplace_eq_integral {L s : ℝ} (hL : 2 < L) (hs : -2 < s) :
    elementGainLaplace L s =
      L / (s + 2) - (2 * L / Real.pi) *
        ∫ ψ in (0 : ℝ)..(Real.pi / 2),
          (s + 2 * Real.sqrt (1 + (Real.tan (Real.pi / L)) ^ 2 / (Real.sin ψ) ^ 2))⁻¹ := by
  let κ : ℝ := Real.tan (Real.pi / L)
  let c : ℝ → ℝ := fun ψ ↦ Real.sqrt (1 + κ ^ 2 / (Real.sin ψ) ^ 2)
  have hs2 : 0 < s + 2 := by linarith
  have hc_ge : ∀ ψ : ℝ, 1 ≤ c ψ := fun ψ ↦
    Real.one_le_sqrt.mpr (le_add_of_nonneg_right (by positivity))
  have hexp1_int : IntegrableOn (fun z : ℝ ↦ Real.exp (-(s + 2) * z)) (Set.Ioi 0) :=
    integrableOn_exp_mul_Ioi (by linarith : -(s + 2) < 0) 0
  have hint1 : IntegrableOn (fun z : ℝ ↦ L * Real.exp (-2 * z) * Real.exp (-s * z))
      (Set.Ioi 0) := by
    refine IntegrableOn.congr_fun (hexp1_int.const_mul L) (fun z _ ↦ ?_) measurableSet_Ioi
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  let F : ℝ → ℝ → ℝ := fun z ψ ↦ Real.exp (-(s + 2 * c ψ) * z)
  have hfin_Ioo : IsFiniteMeasure (volume.restrict (Set.Ioo 0 (Real.pi / 2))) := ⟨by simp⟩
  have hF_int : Integrable (Function.uncurry F)
      ((volume.restrict (Set.Ioi 0)).prod (volume.restrict (Set.Ioo 0 (Real.pi / 2)))) := by
    refine Integrable.mono' (hexp1_int.comp_fst (volume.restrict (Set.Ioo 0 (Real.pi / 2))))
      (by fun_prop : Measurable fun q : ℝ × ℝ ↦ F q.1 q.2).aestronglyMeasurable ?_
    have hae_rect : ∀ᵐ q ∂((volume.restrict (Set.Ioi 0)).prod
        (volume.restrict (Set.Ioo 0 (Real.pi / 2)))),
        q ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (0 : ℝ) (Real.pi / 2) := by
      rw [Measure.ae_prod_mem_iff_ae_ae_mem (measurableSet_Ioi.prod measurableSet_Ioo)]
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with ψ hψ
      exact ⟨hz, hψ⟩
    filter_upwards [hae_rect] with q hq
    have hz : 0 < q.1 := hq.1
    have hc1 : 1 ≤ c q.2 := hc_ge q.2
    dsimp only [Function.uncurry, F]
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
    nlinarith
  have hswap : ∫ z in Set.Ioi 0, (∫ ψ in (0 : ℝ)..(Real.pi / 2), F z ψ) =
      ∫ ψ in (0 : ℝ)..(Real.pi / 2), (∫ z in Set.Ioi 0, F z ψ) := by
    simp_rw [intervalIntegral.integral_of_le Real.pi_div_two_pos.le,
      ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact integral_integral_swap hF_int
  have hint2_raw : IntegrableOn (fun z : ℝ ↦ ∫ ψ in (0 : ℝ)..(Real.pi / 2), F z ψ) (Set.Ioi 0) := by
    simp_rw [intervalIntegral.integral_of_le Real.pi_div_two_pos.le,
      ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact hF_int.integral_prod_left
  have hrewrite : Set.EqOn
      (fun z ↦ elementGainPDF L z * Real.exp (-s * z))
      (fun z ↦ L * Real.exp (-2 * z) * Real.exp (-s * z) -
        (2 * L / Real.pi) * ∫ ψ in (0 : ℝ)..(Real.pi / 2), F z ψ)
      (Set.Ioi 0) := by
    intro z hz
    dsimp only
    rw [elementGainPDF_of_pos hz, sub_mul, mul_assoc (2 * L / Real.pi),
      ← intervalIntegral.integral_mul_const]
    congr 2
    refine intervalIntegral.integral_congr fun ψ _ ↦ ?_
    dsimp only [F, c, κ]
    rw [← Real.exp_add]
    congr 1
    ring
  rw [elementGainLaplace_def, setIntegral_congr_fun measurableSet_Ioi hrewrite,
    integral_sub hint1 (hint2_raw.const_mul (2 * L / Real.pi)), integral_const_mul]
  have heval1 : ∫ z in Set.Ioi (0 : ℝ), L * Real.exp (-2 * z) * Real.exp (-s * z) =
      L / (s + 2) := by
    have heq : Set.EqOn (fun z : ℝ ↦ L * Real.exp (-2 * z) * Real.exp (-s * z))
        (fun z : ℝ ↦ L * Real.exp (-(s + 2) * z)) (Set.Ioi 0) := fun z _ ↦ by
      dsimp only
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring
    rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_const_mul,
      integral_exp_mul_Ioi (by linarith : -(s + 2) < 0) 0]
    simp only [mul_zero, Real.exp_zero]
    field_simp [hs2.ne']
  have hinner : ∀ ψ : ℝ, ∫ z in Set.Ioi (0 : ℝ), F z ψ = (s + 2 * c ψ)⁻¹ := by
    intro ψ
    have hsc : 0 < s + 2 * c ψ := by linarith [hc_ge ψ]
    dsimp only [F]
    rw [integral_exp_mul_Ioi (by linarith : -(s + 2 * c ψ) < 0) 0]
    simp only [mul_zero, Real.exp_zero]
    field_simp [hsc.ne']
  rw [heval1, hswap]
  simp_rw [hinner]
  rfl

/-- Repaired large-`s` asymptotic for `elementGainLaplace`: for `2 < L`,
`elementGainLaplace L s / (asympCoeff L * log s / s ^ 2) → 1` as `s → ∞`. -/
theorem tendsto_elementGainLaplace_mul_div_log_atTop {L : ℝ} (hL : 2 < L) :
    Tendsto (fun s : ℝ ↦ elementGainLaplace L s / (asympCoeff L * Real.log s / s ^ 2))
      atTop (𝓝 1) := by
  have hLpos : 0 < L := by linarith
  let κ : ℝ := Real.tan (Real.pi / L)
  have hκ : 0 < κ := tan_pi_div_pos hL
  have hA : 0 < asympCoeff L := asympCoeff_pos hL
  let R : ℝ → ℝ := fun ψ ↦ Real.sqrt (1 + κ ^ 2 / (Real.sin ψ) ^ 2) - 1
  let C1 : ℝ := 1 + κ * (Real.pi ^ 2 / 24 + 1)
  let B : ℝ := 3 * (2 * C1 * (Real.pi / 2) + 2 * κ * |Real.log (Real.pi * (4 * κ)⁻¹)| + 2 * κ)
  have hB_nn : 0 ≤ B := by positivity
  have hmain_bound : ∀ s : ℝ, max 2 (4 * κ / Real.pi + 1) ≤ s →
      |elementGainLaplace L s - asympCoeff L * Real.log s / s ^ 2| ≤
        (2 * L / Real.pi) * (B + 8 * κ * (Real.log s / s)) / s ^ 2 := by
    intro s hs
    have hs2 : 2 ≤ s := (le_max_left _ _).trans hs
    have hs_pos : 0 < s := by linarith
    have hs_gt : -2 < s := by linarith
    have hs_add : 0 < s + 2 := by linarith
    have hlap := elementGainLaplace_eq_integral hL hs_gt
    let f1 : ℝ → ℝ := fun ψ ↦ 2 * R ψ / ((s + 2) * (s + 2 + 2 * R ψ))
    let f2 : ℝ → ℝ := fun ψ ↦ 2 * R ψ / (s * (s + 2 * R ψ))
    let f3 : ℝ → ℝ := fun ψ ↦ (2 * κ / ψ) / (s * (s + 2 * κ / ψ))
    have hR_nn : ∀ ψ : ℝ, 0 ≤ R ψ := fun ψ ↦
      sub_nonneg.mpr (Real.one_le_sqrt.mpr (le_add_of_nonneg_right (by positivity)))
    have hf1_bound : ∀ ψ ∈ Set.Ioo 0 (Real.pi / 2), |f1 ψ| ≤ 1 / (s + 2) := by
      intro ψ _
      have hR0 := hR_nn ψ
      have hnn : 0 ≤ f1 ψ := by dsimp only [f1]; positivity
      rw [abs_of_nonneg hnn]
      dsimp only [f1]
      have hle : 2 * R ψ ≤ s + 2 + 2 * R ψ := by linarith
      calc 2 * R ψ / ((s + 2) * (s + 2 + 2 * R ψ))
          ≤ (s + 2 + 2 * R ψ) / ((s + 2) * (s + 2 + 2 * R ψ)) := by gcongr
        _ = 1 / (s + 2) := by
            have hne : s + 2 + 2 * R ψ ≠ 0 := by positivity
            field_simp [hs_add.ne', hne]
    have hf2_bound : ∀ ψ ∈ Set.Ioo 0 (Real.pi / 2), |f2 ψ| ≤ 1 / s := by
      intro ψ _
      have hR0 := hR_nn ψ
      have hnn : 0 ≤ f2 ψ := by dsimp only [f2]; positivity
      rw [abs_of_nonneg hnn]
      dsimp only [f2]
      have hle : 2 * R ψ ≤ s + 2 * R ψ := by linarith
      calc 2 * R ψ / (s * (s + 2 * R ψ))
          ≤ (s + 2 * R ψ) / (s * (s + 2 * R ψ)) := by gcongr
        _ = 1 / s := by
            have hne : s + 2 * R ψ ≠ 0 := by positivity
            field_simp [hs_pos.ne', hne]
    have hf3_bound : ∀ ψ ∈ Set.Ioo 0 (Real.pi / 2), |f3 ψ| ≤ 1 / s := by
      intro ψ hψ
      have hψ0 := hψ.1
      have hnn : 0 ≤ f3 ψ := by dsimp only [f3]; positivity
      rw [abs_of_nonneg hnn]
      dsimp only [f3]
      have hle : 2 * κ / ψ ≤ s + 2 * κ / ψ := by linarith
      calc (2 * κ / ψ) / (s * (s + 2 * κ / ψ))
          ≤ (s + 2 * κ / ψ) / (s * (s + 2 * κ / ψ)) := by gcongr
        _ = 1 / s := by
            have hne : s + 2 * κ / ψ ≠ 0 := by positivity
            field_simp [hs_pos.ne', hne]
    have hint_f1 : IntervalIntegrable f1 volume 0 (Real.pi / 2) :=
      intervalIntegrable_of_meas_bound (by fun_prop) Real.pi_div_two_pos.le hf1_bound
    have hint_f2 : IntervalIntegrable f2 volume 0 (Real.pi / 2) :=
      intervalIntegrable_of_meas_bound (by fun_prop) Real.pi_div_two_pos.le hf2_bound
    have hint_f3 : IntervalIntegrable f3 volume 0 (Real.pi / 2) :=
      intervalIntegrable_of_meas_bound (by fun_prop) Real.pi_div_two_pos.le hf3_bound
    have hlap_eq : elementGainLaplace L s =
        (2 * L / Real.pi) * ∫ ψ in (0 : ℝ)..(Real.pi / 2), f1 ψ := by
      have hint_inv : IntervalIntegrable
          (fun ψ ↦ (s + 2 * Real.sqrt (1 + κ ^ 2 / (Real.sin ψ) ^ 2))⁻¹)
          volume 0 (Real.pi / 2) :=
        intervalIntegrable_of_meas_bound (by fun_prop) Real.pi_div_two_pos.le (C := (s + 2)⁻¹)
          fun ψ _ ↦ by
            have h1 : s + 2 ≤ s + 2 * Real.sqrt (1 + κ ^ 2 / (Real.sin ψ) ^ 2) := by
              linarith [Real.one_le_sqrt.mpr (le_add_of_nonneg_right
                (show 0 ≤ κ ^ 2 / (Real.sin ψ) ^ 2 by positivity))]
            rw [abs_of_pos (inv_pos.mpr (by linarith))]
            exact inv_anti₀ hs_add h1
      have hdiff_int : (Real.pi / 2) * (s + 2)⁻¹ -
          ∫ ψ in (0 : ℝ)..(Real.pi / 2),
            (s + 2 * Real.sqrt (1 + κ ^ 2 / (Real.sin ψ) ^ 2))⁻¹ =
          ∫ ψ in (0 : ℝ)..(Real.pi / 2), f1 ψ := by
        have hconst : (Real.pi / 2) * (s + 2)⁻¹ =
            ∫ _ in (0 : ℝ)..(Real.pi / 2), (s + 2)⁻¹ := by simp
        rw [hconst, ← intervalIntegral.integral_sub intervalIntegrable_const hint_inv]
        refine intervalIntegral.integral_congr fun ψ _ ↦ ?_
        have h2 : s + 2 * Real.sqrt (1 + κ ^ 2 / (Real.sin ψ) ^ 2) = s + 2 + 2 * R ψ := by
          dsimp only [R]
          ring
        have hne2 : s + 2 + 2 * R ψ ≠ 0 := by linarith [hR_nn ψ]
        rw [h2]
        dsimp only [f1]
        field_simp [hs_add.ne', hne2]
        ring
      rw [hlap]
      change L / (s + 2) - (2 * L / Real.pi) *
          ∫ ψ in (0 : ℝ)..(Real.pi / 2),
            (s + 2 * Real.sqrt (1 + κ ^ 2 / (Real.sin ψ) ^ 2))⁻¹ =
        (2 * L / Real.pi) * ∫ ψ in (0 : ℝ)..(Real.pi / 2), f1 ψ
      rw [← hdiff_int]
      field_simp [Real.pi_ne_zero, hs_add.ne']
    have heval_f3 : ∫ ψ in (0 : ℝ)..(Real.pi / 2), f3 ψ =
        (2 * κ / s ^ 2) * Real.log (1 + Real.pi * s / (4 * κ)) := by
      have hf3_eq : ∀ ψ ∈ Set.Ioo (0 : ℝ) (Real.pi / 2),
          f3 ψ = (2 * κ / s ^ 2) * (s / (s * ψ + 2 * κ)) := by
        intro ψ hψ
        have hψ_pos : 0 < ψ := hψ.1
        have hden1 : s + 2 * κ / ψ ≠ 0 := by positivity
        have hden2 : s * ψ + 2 * κ ≠ 0 := by positivity
        dsimp only [f3]
        field_simp [hs_pos.ne', hψ_pos.ne', hden1, hden2]
      have hcont_F : ContinuousOn (fun ψ : ℝ ↦ Real.log (s * ψ + 2 * κ))
          (Set.Icc 0 (Real.pi / 2)) := by
        refine ContinuousOn.log (by fun_prop) fun ψ hψ ↦ ?_
        have : 0 < s * ψ + 2 * κ := by nlinarith [hψ.1]
        exact this.ne'
      have hderiv_F : ∀ ψ ∈ Set.Ioo 0 (Real.pi / 2),
          HasDerivAt (fun t : ℝ ↦ Real.log (s * t + 2 * κ)) (s / (s * ψ + 2 * κ)) ψ := by
        intro ψ hψ
        have hψ_pos : 0 < ψ := hψ.1
        have hpos_in : 0 < s * ψ + 2 * κ := by positivity
        have hlin : HasDerivAt (fun t : ℝ ↦ s * t + 2 * κ) s ψ := by
          simpa using ((hasDerivAt_id ψ).const_mul s).add_const (2 * κ)
        exact (hlin.log hpos_in.ne').congr_deriv (by ring)
      have hint_d : IntervalIntegrable (fun ψ : ℝ ↦ s / (s * ψ + 2 * κ))
          volume 0 (Real.pi / 2) :=
        intervalIntegrable_of_meas_bound (by fun_prop) Real.pi_div_two_pos.le
          (C := s / (2 * κ)) fun ψ hψ ↦ by
            have hψ_pos : 0 < ψ := hψ.1
            have hpos_in : 0 < s * ψ + 2 * κ := by positivity
            rw [abs_of_pos (div_pos hs_pos hpos_in)]
            exact div_le_div_of_nonneg_left hs_pos.le (by positivity) (by nlinarith [hψ_pos])
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le Real.pi_div_two_pos.le
        hcont_F hderiv_F hint_d
      have hcongr_int : ∫ ψ in (0 : ℝ)..(Real.pi / 2), f3 ψ =
          (2 * κ / s ^ 2) * ∫ ψ in (0 : ℝ)..(Real.pi / 2), s / (s * ψ + 2 * κ) := by
        rw [← intervalIntegral.integral_const_mul,
          intervalIntegral.integral_of_le Real.pi_div_two_pos.le,
          intervalIntegral.integral_of_le Real.pi_div_two_pos.le,
          ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
        exact setIntegral_congr_fun measurableSet_Ioo hf3_eq
      rw [hcongr_int, hftc]
      simp only [mul_zero, zero_add]
      rw [← Real.log_div (by positivity) (by positivity)]
      congr 2
      field_simp [hκ.ne']
      ring
    have hdiff_23 : |∫ ψ in (0 : ℝ)..(Real.pi / 2), (f2 ψ - f3 ψ)| ≤
        (2 * C1 * (Real.pi / 2)) / s ^ 2 := by
      have hle := intervalIntegral.abs_integral_le_integral_abs Real.pi_div_two_pos.le (μ := volume)
        (f := fun ψ ↦ f2 ψ - f3 ψ)
      have hmono : ∫ ψ in (0 : ℝ)..(Real.pi / 2), |f2 ψ - f3 ψ| ≤
          ∫ _ in (0 : ℝ)..(Real.pi / 2), (2 * C1 / s ^ 2) := by
        refine intervalIntegral.integral_mono_on Real.pi_div_two_pos.le
          (hint_f2.sub hint_f3).abs intervalIntegrable_const fun ψ hψ ↦ ?_
        rcases eq_or_lt_of_le hψ.1 with rfl | hψ0
        · simp only [f2, f3, R, Real.sin_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
            zero_pow, div_zero, add_zero, Real.sqrt_one, sub_self, mul_zero, abs_zero]
          positivity
        · have hR0 := hR_nn ψ
          have hden2 : 0 < s + 2 * R ψ := by linarith
          have hden3 : 0 < s + 2 * κ / ψ := by positivity
          have hf_sub : f2 ψ - f3 ψ =
              2 * (R ψ - κ / ψ) / ((s + 2 * R ψ) * (s + 2 * κ / ψ)) := by
            dsimp only [f2, f3]
            field_simp [hs_pos.ne', hden2.ne', hden3.ne']
            ring
          have hR_cmp : |R ψ - κ / ψ| ≤ C1 := abs_sqrt_sin_sub_inv_le hκ hψ0 hψ.2
          rw [hf_sub, abs_div, abs_mul, abs_of_pos two_pos,
            abs_of_pos (mul_pos hden2 hden3)]
          have hden_ge : s ^ 2 ≤ (s + 2 * R ψ) * (s + 2 * κ / ψ) := by
            have : s * s ≤ (s + 2 * R ψ) * (s + 2 * κ / ψ) :=
              mul_le_mul (by linarith) (by linarith [show 0 ≤ 2 * κ / ψ by positivity])
                hs_pos.le hden2.le
            linarith [show s * s = s ^ 2 by ring]
          exact div_le_div₀ (by positivity) (by linarith) (sq_pos_of_pos hs_pos) hden_ge
      calc |∫ ψ in (0 : ℝ)..(Real.pi / 2), (f2 ψ - f3 ψ)|
          ≤ ∫ _ in (0 : ℝ)..(Real.pi / 2), (2 * C1 / s ^ 2) := hle.trans hmono
        _ = (2 * C1 * (Real.pi / 2)) / s ^ 2 := by simp; ring
    have hlog_approx : |(2 * κ / s ^ 2) * Real.log (1 + Real.pi * s / (4 * κ)) -
        2 * κ * Real.log s / s ^ 2| ≤
        (2 * κ * |Real.log (Real.pi * (4 * κ)⁻¹)| + 2 * κ) / s ^ 2 := by
      have harg_eq : 1 + Real.pi * s / (4 * κ) =
          s * (Real.pi * (4 * κ)⁻¹) * (1 + (4 * κ) / (Real.pi * s)) := by
        field_simp [hs_pos.ne', Real.pi_ne_zero, hκ.ne']
        ring
      have hpos1 : 0 < Real.pi * (4 * κ)⁻¹ := by positivity
      have hpos2 : 0 < 1 + (4 * κ) / (Real.pi * s) := by positivity
      have hlog_split : Real.log (1 + Real.pi * s / (4 * κ)) =
          Real.log s + Real.log (Real.pi * (4 * κ)⁻¹) +
            Real.log (1 + (4 * κ) / (Real.pi * s)) := by
        rw [harg_eq, Real.log_mul (mul_pos hs_pos hpos1).ne' hpos2.ne',
          Real.log_mul hs_pos.ne' hpos1.ne']
      have hsmall_pos : 0 ≤ (4 * κ) / (Real.pi * s) := by positivity
      have hsmall_le1 : (4 * κ) / (Real.pi * s) ≤ 1 := by
        have h1 : 4 * κ / Real.pi < s :=
          by linarith [(le_max_right 2 (4 * κ / Real.pi + 1)).trans hs]
        rw [div_le_one (by positivity)]
        rw [div_lt_iff₀ Real.pi_pos] at h1
        linarith
      have hlog1p_nn : 0 ≤ Real.log (1 + (4 * κ) / (Real.pi * s)) :=
        Real.log_nonneg (by linarith)
      have hlog1p_le : Real.log (1 + (4 * κ) / (Real.pi * s)) ≤ 1 := by
        calc Real.log (1 + (4 * κ) / (Real.pi * s))
            ≤ (1 + (4 * κ) / (Real.pi * s)) - 1 := Real.log_le_sub_one_of_pos hpos2
          _ = (4 * κ) / (Real.pi * s) := by ring
          _ ≤ 1 := hsmall_le1
      rw [hlog_split, show (2 * κ / s ^ 2) *
          (Real.log s + Real.log (Real.pi * (4 * κ)⁻¹) +
            Real.log (1 + (4 * κ) / (Real.pi * s))) - 2 * κ * Real.log s / s ^ 2 =
          (2 * κ * (Real.log (Real.pi * (4 * κ)⁻¹) +
            Real.log (1 + (4 * κ) / (Real.pi * s)))) / s ^ 2 by ring,
        abs_div, abs_of_pos (sq_pos_of_pos hs_pos), abs_mul, abs_of_pos (by positivity)]
      refine div_le_div_of_nonneg_right ?_ (sq_nonneg s)
      have habs_sum : |Real.log (Real.pi * (4 * κ)⁻¹) +
          Real.log (1 + (4 * κ) / (Real.pi * s))| ≤
          |Real.log (Real.pi * (4 * κ)⁻¹)| + 1 := by
        calc |Real.log (Real.pi * (4 * κ)⁻¹) + Real.log (1 + (4 * κ) / (Real.pi * s))|
            ≤ |Real.log (Real.pi * (4 * κ)⁻¹)| +
                |Real.log (1 + (4 * κ) / (Real.pi * s))| := abs_add_le _ _
          _ = |Real.log (Real.pi * (4 * κ)⁻¹)| +
                Real.log (1 + (4 * κ) / (Real.pi * s)) := by rw [abs_of_nonneg hlog1p_nn]
          _ ≤ |Real.log (Real.pi * (4 * κ)⁻¹)| + 1 := by linarith
      nlinarith
    have hdiff_12 : |∫ ψ in (0 : ℝ)..(Real.pi / 2), (f1 ψ - f2 ψ)| ≤
        (8 * κ * (Real.log s / s) +
          (4 / s) * (2 * C1 * (Real.pi / 2) +
            2 * κ * |Real.log (Real.pi * (4 * κ)⁻¹)| + 2 * κ)) / s ^ 2 := by
      have hf2_ge_f1 : ∀ ψ : ℝ, 0 ≤ f2 ψ - f1 ψ ∧ f2 ψ - f1 ψ ≤ (4 / s) * f2 ψ := by
        intro ψ
        have hR0 := hR_nn ψ
        have hd1 : 0 < s + 2 + 2 * R ψ := by linarith
        have hd2 : 0 < s + 2 * R ψ := by linarith
        have hsub_eq : f2 ψ - f1 ψ =
            f2 ψ * ((4 * s + 4 + 4 * R ψ) / ((s + 2) * (s + 2 + 2 * R ψ))) := by
          dsimp only [f1, f2]
          field_simp [hs_pos.ne', hs_add.ne', hd1.ne', hd2.ne']
          ring
        have hf2_nn : 0 ≤ f2 ψ := by dsimp only [f2]; positivity
        refine ⟨by rw [hsub_eq]; positivity, ?_⟩
        rw [hsub_eq, mul_comm (4 / s)]
        refine mul_le_mul_of_nonneg_left ?_ hf2_nn
        rw [div_le_div_iff₀ (mul_pos hs_add hd1) hs_pos]
        nlinarith
      have hint_sub : ∫ ψ in (0 : ℝ)..(Real.pi / 2), (f2 ψ - f1 ψ) ≤
          (4 / s) * ∫ ψ in (0 : ℝ)..(Real.pi / 2), f2 ψ := by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_mono_on Real.pi_div_two_pos.le
          (hint_f2.sub hint_f1) (hint_f2.const_mul (4 / s)) fun ψ _ ↦ (hf2_ge_f1 ψ).2
      have hint_sub_nn : 0 ≤ ∫ ψ in (0 : ℝ)..(Real.pi / 2), (f2 ψ - f1 ψ) :=
        intervalIntegral.integral_nonneg Real.pi_div_two_pos.le fun ψ _ ↦ (hf2_ge_f1 ψ).1
      have hneg_int : ∫ ψ in (0 : ℝ)..(Real.pi / 2), (f1 ψ - f2 ψ) =
          -(∫ ψ in (0 : ℝ)..(Real.pi / 2), (f2 ψ - f1 ψ)) := by
        rw [← intervalIntegral.integral_neg]
        exact intervalIntegral.integral_congr fun ψ _ ↦ by ring
      have hf2_int_le : ∫ ψ in (0 : ℝ)..(Real.pi / 2), f2 ψ ≤
          (2 * κ * Real.log s + 2 * C1 * (Real.pi / 2) +
            2 * κ * |Real.log (Real.pi * (4 * κ)⁻¹)| + 2 * κ) / s ^ 2 := by
        have h1 : (∫ ψ in (0 : ℝ)..(Real.pi / 2), f2 ψ) -
            ∫ ψ in (0 : ℝ)..(Real.pi / 2), f3 ψ ≤ (2 * C1 * (Real.pi / 2)) / s ^ 2 := by
          rw [← intervalIntegral.integral_sub hint_f2 hint_f3]
          exact (le_abs_self _).trans hdiff_23
        have h2 : (∫ ψ in (0 : ℝ)..(Real.pi / 2), f3 ψ) - 2 * κ * Real.log s / s ^ 2 ≤
            (2 * κ * |Real.log (Real.pi * (4 * κ)⁻¹)| + 2 * κ) / s ^ 2 := by
          rw [heval_f3]
          exact (le_abs_self _).trans hlog_approx
        linarith [show (2 * κ * Real.log s + 2 * C1 * (Real.pi / 2) +
            2 * κ * |Real.log (Real.pi * (4 * κ)⁻¹)| + 2 * κ) / s ^ 2 =
          2 * κ * Real.log s / s ^ 2 + (2 * C1 * (Real.pi / 2)) / s ^ 2 +
            (2 * κ * |Real.log (Real.pi * (4 * κ)⁻¹)| + 2 * κ) / s ^ 2 by ring]
      rw [hneg_int, abs_neg, abs_of_nonneg hint_sub_nn]
      calc ∫ ψ in (0 : ℝ)..(Real.pi / 2), (f2 ψ - f1 ψ)
          ≤ (4 / s) * ((2 * κ * Real.log s + 2 * C1 * (Real.pi / 2) +
              2 * κ * |Real.log (Real.pi * (4 * κ)⁻¹)| + 2 * κ) / s ^ 2) :=
            hint_sub.trans (mul_le_mul_of_nonneg_left hf2_int_le (by positivity))
        _ = (8 * κ * (Real.log s / s) +
              (4 / s) * (2 * C1 * (Real.pi / 2) +
                2 * κ * |Real.log (Real.pi * (4 * κ)⁻¹)| + 2 * κ)) / s ^ 2 := by
            field_simp [hs_pos.ne']; ring
    have h4s_le : 4 / s ≤ 2 := by
      rw [div_le_iff₀ hs_pos]
      linarith
    have hsub_f1 : |(∫ ψ in (0 : ℝ)..(Real.pi / 2), f1 ψ) - 2 * κ * Real.log s / s ^ 2| ≤
        (B + 8 * κ * (Real.log s / s)) / s ^ 2 := by
      have hdecomp : (∫ ψ in (0 : ℝ)..(Real.pi / 2), f1 ψ) - 2 * κ * Real.log s / s ^ 2 =
          (∫ ψ in (0 : ℝ)..(Real.pi / 2), (f1 ψ - f2 ψ)) +
            ((∫ ψ in (0 : ℝ)..(Real.pi / 2), (f2 ψ - f3 ψ)) +
              ((∫ ψ in (0 : ℝ)..(Real.pi / 2), f3 ψ) - 2 * κ * Real.log s / s ^ 2)) := by
        rw [intervalIntegral.integral_sub hint_f1 hint_f2,
          intervalIntegral.integral_sub hint_f2 hint_f3]
        ring
      have htri : |(∫ ψ in (0 : ℝ)..(Real.pi / 2), f1 ψ) - 2 * κ * Real.log s / s ^ 2| ≤
          |∫ ψ in (0 : ℝ)..(Real.pi / 2), (f1 ψ - f2 ψ)| +
            (|∫ ψ in (0 : ℝ)..(Real.pi / 2), (f2 ψ - f3 ψ)| +
              |(∫ ψ in (0 : ℝ)..(Real.pi / 2), f3 ψ) - 2 * κ * Real.log s / s ^ 2|) := by
        rw [hdecomp]
        exact (abs_add_le _ _).trans (add_le_add_right (abs_add_le _ _) _)
      rw [heval_f3] at htri
      let K0 : ℝ := 2 * C1 * (Real.pi / 2) + 2 * κ * |Real.log (Real.pi * (4 * κ)⁻¹)| + 2 * κ
      have hK0_nn : 0 ≤ K0 := by positivity
      have h4K0 : (4 / s) * K0 ≤ 2 * K0 := mul_le_mul_of_nonneg_right h4s_le hK0_nn
      have hsum_num : (8 * κ * (Real.log s / s) + (4 / s) * K0) / s ^ 2 +
          ((2 * C1 * (Real.pi / 2)) / s ^ 2 +
            (2 * κ * |Real.log (Real.pi * (4 * κ)⁻¹)| + 2 * κ) / s ^ 2) ≤
          (B + 8 * κ * (Real.log s / s)) / s ^ 2 := by
        have hnum : (8 * κ * (Real.log s / s) + (4 / s) * K0) +
            (2 * C1 * (Real.pi / 2) +
              (2 * κ * |Real.log (Real.pi * (4 * κ)⁻¹)| + 2 * κ)) ≤
            B + 8 * κ * (Real.log s / s) := by
          dsimp only [B, K0] at h4K0 ⊢
          linarith
        calc (8 * κ * (Real.log s / s) + (4 / s) * K0) / s ^ 2 +
              ((2 * C1 * (Real.pi / 2)) / s ^ 2 +
                (2 * κ * |Real.log (Real.pi * (4 * κ)⁻¹)| + 2 * κ) / s ^ 2)
            = ((8 * κ * (Real.log s / s) + (4 / s) * K0) +
                (2 * C1 * (Real.pi / 2) +
                  (2 * κ * |Real.log (Real.pi * (4 * κ)⁻¹)| + 2 * κ))) / s ^ 2 := by ring
          _ ≤ (B + 8 * κ * (Real.log s / s)) / s ^ 2 :=
              div_le_div_of_nonneg_right hnum (sq_nonneg s)
      exact htri.trans ((add_le_add hdiff_12 (add_le_add hdiff_23 hlog_approx)).trans hsum_num)
    have hasymp_eq : asympCoeff L * Real.log s / s ^ 2 =
        (2 * L / Real.pi) * (2 * κ * Real.log s / s ^ 2) := by
      rw [asympCoeff_def]
      dsimp only [κ]
      ring
    rw [hlap_eq, hasymp_eq, ← mul_sub, abs_mul, abs_of_pos (by positivity)]
    calc (2 * L / Real.pi) * |(∫ ψ in (0 : ℝ)..(Real.pi / 2), f1 ψ) - 2 * κ * Real.log s / s ^ 2|
        ≤ (2 * L / Real.pi) * ((B + 8 * κ * (Real.log s / s)) / s ^ 2) :=
          mul_le_mul_of_nonneg_left hsub_f1 (by positivity)
      _ = (2 * L / Real.pi) * (B + 8 * κ * (Real.log s / s)) / s ^ 2 := by ring
  have hlog_div_s : Tendsto (fun s : ℝ ↦ Real.log s / s) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have herr_tendsto : Tendsto
      (fun s : ℝ ↦ ((2 * L / Real.pi) * (B + 8 * κ * (Real.log s / s))) /
        (asympCoeff L * Real.log s))
      atTop (𝓝 0) := by
    have hnum_tend : Tendsto (fun s : ℝ ↦ (2 * L / Real.pi) * (B + 8 * κ * (Real.log s / s)))
        atTop (𝓝 ((2 * L / Real.pi) * (B + 8 * κ * 0))) :=
      tendsto_const_nhds.mul (tendsto_const_nhds.add (tendsto_const_nhds.mul hlog_div_s))
    have hden_tend : Tendsto (fun s : ℝ ↦ asympCoeff L * Real.log s) atTop atTop :=
      Real.tendsto_log_atTop.const_mul_atTop hA
    exact hnum_tend.div_atTop hden_tend
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [eventually_ge_atTop (max 2 (4 * κ / Real.pi + 1)),
    Metric.tendsto_nhds.mp herr_tendsto ε hε] with s hs_ge hs_err
  have hs2 : 2 ≤ s := (le_max_left _ _).trans hs_ge
  have hs_pos : 0 < s := by linarith
  have hlog_pos : 0 < Real.log s := Real.log_pos (by linarith)
  have hden_pos : 0 < asympCoeff L * Real.log s / s ^ 2 := by positivity
  rw [Real.dist_eq, show elementGainLaplace L s / (asympCoeff L * Real.log s / s ^ 2) - 1 =
    (elementGainLaplace L s - asympCoeff L * Real.log s / s ^ 2) /
      (asympCoeff L * Real.log s / s ^ 2) by field_simp [hden_pos.ne'],
    abs_div, abs_of_pos hden_pos]
  have hle : |elementGainLaplace L s - asympCoeff L * Real.log s / s ^ 2| /
      (asympCoeff L * Real.log s / s ^ 2) ≤
      ((2 * L / Real.pi) * (B + 8 * κ * (Real.log s / s))) / (asympCoeff L * Real.log s) := by
    calc |elementGainLaplace L s - asympCoeff L * Real.log s / s ^ 2| /
          (asympCoeff L * Real.log s / s ^ 2)
        ≤ ((2 * L / Real.pi) * (B + 8 * κ * (Real.log s / s)) / s ^ 2) /
            (asympCoeff L * Real.log s / s ^ 2) :=
          div_le_div_of_nonneg_right (hmain_bound s hs_ge) hden_pos.le
      _ = ((2 * L / Real.pi) * (B + 8 * κ * (Real.log s / s))) /
            (asympCoeff L * Real.log s) := by
          field_simp [hs_pos.ne', hA.ne', hlog_pos.ne']
  have herr_nn : 0 ≤ ((2 * L / Real.pi) * (B + 8 * κ * (Real.log s / s))) /
      (asympCoeff L * Real.log s) := by positivity
  rw [Real.dist_eq, sub_zero, abs_of_nonneg herr_nn] at hs_err
  exact hle.trans_lt hs_err

/-- Literal printed large-$s$ Laplace transform approximation formula in Eq. (19) carrying the
prefactor `2` instead of `4`. -/
def literalEq19 (L s : ℝ) : ℝ :=
  (2 * L * Real.tan (Real.pi / L) / Real.pi) * (Real.log s / s ^ 2)

/-- Defining equation for `literalEq19`. -/
theorem literalEq19_def (L s : ℝ) :
    literalEq19 L s = (2 * L * Real.tan (Real.pi / L) / Real.pi) * (Real.log s / s ^ 2) :=
  (rfl)

/-- Erratum for Eq. (19): `elementGainLaplace L s / literalEq19 L s` converges to `2` (rather
than `1`) as `s → ∞`, showing that `literalEq19` is off by a factor of `2`. -/
theorem tendsto_elementGainLaplace_div_literalEq19 {L : ℝ} (hL : 2 < L) :
    Tendsto (fun s ↦ elementGainLaplace L s / literalEq19 L s) atTop (𝓝 2) := by
  have h1 := (tendsto_elementGainLaplace_mul_div_log_atTop hL).mul_const (2 : ℝ)
  rw [one_mul] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with s hs1
  have hs_pos : 0 < s := zero_lt_one.trans hs1
  have hlog_pos : 0 < Real.log s := Real.log_pos hs1
  have htan : 0 < Real.tan (Real.pi / L) := tan_pi_div_pos hL
  have hLpos : 0 < L := by linarith
  rw [literalEq19_def, asympCoeff_def]
  field_simp [Real.pi_ne_zero, hs_pos.ne', hlog_pos.ne', htan.ne', hLpos.ne']
  ring

/-- Exact Laplace transform of `sqrtSNR`: for `0 ≤ ρ`, `0 ≤ s`, and `2 < L`,
`𝔼[exp(-s * sqrtSNR)] = (elementGainLaplace L (√ρ * s)) ^ N`. -/
theorem sqrtSNRLaplace_eq_pow {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℕ} {L ρ s : ℝ} {h g θ : Fin N → Ω → ℝ} (hL : 2 < L) (hρ : 0 ≤ ρ) (hs : 0 ≤ s)
    [ch : IsRISPhaseErrorChannel P L h g θ] :
    ∫ ω, Real.exp (-s * sqrtSNR ρ (fun i ↦ h i ω) (fun i ↦ g i ω) (fun i ↦ θ i ω)) ∂P =
      (elementGainLaplace L (Real.sqrt ρ * s)) ^ N := by
  have hP : IsProbabilityMeasure P := isProbabilityMeasure_of_channel P
  let φ : ℝ → ℝ := fun z ↦ Real.exp (-(Real.sqrt ρ * s) * z)
  have hae_eq : (fun ω ↦ Real.exp (-s * sqrtSNR ρ (fun i ↦ h i ω) (fun i ↦ g i ω)
      (fun i ↦ θ i ω))) =ᵐ[P]
      fun ω ↦ ∏ i : Fin N, φ (h i ω * g i ω * Real.cos (θ i ω)) := by
    filter_upwards [ae_sqrtSNR_eq hρ hL.le (P := P) (h := h) (g := g) (θ := θ)] with ω hω
    rw [hω, combinedAmplitude_def, ← Real.exp_sum]
    congr 1
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [elementGain_def]
    ring
  rw [integral_congr_ae hae_eq]
  have hind := iIndepFun_elementGain (P := P) (L := L) (h := h) (g := g) (θ := θ)
  have hφ_meas : Measurable φ := by fun_prop
  have hZ_ae : ∀ i : Fin N,
      AEMeasurable (fun ω ↦ h i ω * g i ω * Real.cos (θ i ω)) P := fun i ↦
    (((ch.law_h i).aemeasurable.mul (ch.law_g i).aemeasurable).mul
      (Real.continuous_cos.measurable.comp_aemeasurable (ch.law_theta i).aemeasurable))
  have hprod := hind.integral_fun_prod_comp hZ_ae fun _ ↦ hφ_meas.aestronglyMeasurable
  rw [hprod]
  have hs' : -2 < Real.sqrt ρ * s := by
    have : 0 ≤ Real.sqrt ρ * s := by positivity
    linarith
  have hterm : ∀ i : Fin N,
      ∫ ω, φ (h i ω * g i ω * Real.cos (θ i ω)) ∂P = elementGainLaplace L (Real.sqrt ρ * s) := by
    intro i
    simpa only [φ, elementGain_def] using (elementGainLaplace_eq_expectation hL hs' i).2
  simp [hterm]

/-- Repaired large-`s` asymptotic for the Laplace transform of `sqrtSNR`: for arbitrary `N : ℕ`,
`2 < L`, and `0 < ρ`, the ratio against `((asympCoeff L / ρ) * (log (√ρ * s) / s ^ 2)) ^ N`
tends to `1` as `s → ∞` (carrying factor `4` in `asympCoeff L` rather than `2`). -/
theorem tendsto_sqrtSNRLaplace_atTop {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℕ} {L ρ : ℝ} {h g θ : Fin N → Ω → ℝ} (hL : 2 < L) (hρ : 0 < ρ)
    [ch : IsRISPhaseErrorChannel P L h g θ] :
    Tendsto (fun s : ℝ ↦
      (∫ ω, Real.exp (-s * sqrtSNR ρ (fun i ↦ h i ω) (fun i ↦ g i ω) (fun i ↦ θ i ω)) ∂P) /
        (asympCoeff L * Real.log (Real.sqrt ρ * s) / (ρ * s ^ 2)) ^ N)
      atTop (𝓝 1) := by
  have hsqrt_pos : 0 < Real.sqrt ρ := Real.sqrt_pos.mpr hρ
  have hscale : Tendsto (fun s : ℝ ↦ Real.sqrt ρ * s) atTop atTop :=
    tendsto_id.const_mul_atTop hsqrt_pos
  have hbase := (tendsto_elementGainLaplace_mul_div_log_atTop hL).comp hscale
  have hpow := hbase.pow N
  rw [one_pow] at hpow
  refine hpow.congr' ?_
  filter_upwards [eventually_gt_atTop (1 / Real.sqrt ρ)] with s hs
  have hs_pos : 0 < s := (div_pos one_pos hsqrt_pos).trans hs
  have hprod_gt1 : 1 < Real.sqrt ρ * s := by
    have := (div_lt_iff₀ hsqrt_pos).mp hs
    linarith
  have hlog_pos : 0 < Real.log (Real.sqrt ρ * s) := Real.log_pos hprod_gt1
  have hA_pos : 0 < asympCoeff L := asympCoeff_pos hL
  rw [sqrtSNRLaplace_eq_pow hL hρ.le hs_pos.le, ← div_pow]
  congr 1
  have hsq : (Real.sqrt ρ * s) ^ 2 = ρ * s ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hρ.le]
  dsimp only [Function.comp_apply]
  rw [hsq]

/-- Literal printed large-$s$ Laplace transform approximation formula for $x = \sqrt{\gamma}$ in
Eq. (20) carrying the missing factor of `2` per RIS element. -/
def literalEq20 (L ρ : ℝ) (N : ℕ) (s : ℝ) : ℝ :=
  ((2 * L * Real.tan (Real.pi / L) / Real.pi) * (Real.log (Real.sqrt ρ * s) / (ρ * s ^ 2))) ^ N

/-- Defining equation for `literalEq20`. -/
theorem literalEq20_def (L ρ : ℝ) (N : ℕ) (s : ℝ) :
    literalEq20 L ρ N s =
      ((2 * L * Real.tan (Real.pi / L) / Real.pi) *
        (Real.log (Real.sqrt ρ * s) / (ρ * s ^ 2))) ^ N :=
  (rfl)

/-- Erratum for Eq. (20): for `2 < L` and `0 < ρ`, the ratio of `𝔼[exp(-s * sqrtSNR)]` to
`literalEq20 L ρ N s` converges to `(2 : ℝ) ^ N` (which differs from `1` whenever `1 ≤ N`) as
`s → ∞`. -/
theorem tendsto_sqrtSNRLaplace_div_literalEq20 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℕ} {L ρ : ℝ} {h g θ : Fin N → Ω → ℝ} (hL : 2 < L) (hρ : 0 < ρ)
    [ch : IsRISPhaseErrorChannel P L h g θ] :
    Tendsto (fun s : ℝ ↦
      (∫ ω, Real.exp (-s * sqrtSNR ρ (fun i ↦ h i ω) (fun i ↦ g i ω) (fun i ↦ θ i ω)) ∂P) /
        literalEq20 L ρ N s)
      atTop (𝓝 ((2 : ℝ) ^ N)) := by
  have hsqrt_pos : 0 < Real.sqrt ρ := Real.sqrt_pos.mpr hρ
  have h1 := (tendsto_sqrtSNRLaplace_atTop (P := P) (h := h) (g := g) (θ := θ) hL hρ).mul_const
    ((2 : ℝ) ^ N)
  rw [one_mul] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop (1 / Real.sqrt ρ)] with s hs
  have hs_pos : 0 < s := (div_pos one_pos hsqrt_pos).trans hs
  have hprod_gt1 : 1 < Real.sqrt ρ * s := by
    have := (div_lt_iff₀ hsqrt_pos).mp hs
    linarith
  have hlog_pos : 0 < Real.log (Real.sqrt ρ * s) := Real.log_pos hprod_gt1
  have htan : 0 < Real.tan (Real.pi / L) := tan_pi_div_pos hL
  have hLpos : 0 < L := by linarith
  have hfactor : (asympCoeff L * Real.log (Real.sqrt ρ * s) / (ρ * s ^ 2)) ^ N =
      (2 : ℝ) ^ N * literalEq20 L ρ N s := by
    rw [literalEq20_def, ← mul_pow, asympCoeff_def]
    congr 1
    ring
  have hlit_ne : literalEq20 L ρ N s ≠ 0 := by
    rw [literalEq20_def]
    positivity
  rw [hfactor]
  field_simp [hlit_ne]

end Papers.arxiv_2101_03162
