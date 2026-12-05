module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vishnu Narayanan Moothedath, Jaya Prakash
   Champati, James Gross, "Energy Efficient Sampling Policies for Edge Computing Feedback
   Systems", arXiv:2109.09474 (v1), https://arxiv.org/abs/2109.09474, DOI:
   https://doi.org/10.1109/TMC.2022.3165852. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2109_09474.DiscreteOffsetAndSystems

import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Fixed-Interval Offset Derivatives and Monotonicity for Rayleigh TTE

Formalization of the fixed-interval offset derivative and strict decreasingness analysis from
Section 4.3 of Vishnu Narayanan Moothedath, Jaya Prakash Champati, and James Gross, *"Energy
Efficient Sampling Policies for Edge Computing Feedback Systems"* (`arXiv:2109.09474v1`): for any
fixed sampling interval $T_s > 0$, the shifted theta series
$\delta \mapsto \sum_{k=0}^\infty \exp(-(k T_s + \delta)^2 / (2\sigma^2))$ is smooth on
$(0, \infty)$ with strictly negative first derivative, and hence strictly decreasing on
$(0, \infty)$ and $[T_s, \infty)$. We also establish the small-interval Gaussian sum lower bound
used in `Papers.arxiv_2109_09474.OffsetOptimization` to prove strict convexity in $\delta$.

## Main declarations

* `Papers.arxiv_2109_09474.rayleighThetaSeriesOffsetDeriv`,
  `Papers.arxiv_2109_09474.rayleighThetaSeriesOffsetDeriv2`,
  `Papers.arxiv_2109_09474.summable_rayleighThetaSeriesOffsetDeriv`,
  `Papers.arxiv_2109_09474.summable_rayleighThetaSeriesOffsetDeriv2`,
  `Papers.arxiv_2109_09474.hasDerivAt_rayleighThetaSeries_offset`,
  `Papers.arxiv_2109_09474.hasDerivAt_rayleighThetaSeriesOffsetDeriv`: first and second $\delta$-
  derivatives of `rayleighThetaSeries σ Ts`.
* `Papers.arxiv_2109_09474.rayleighThetaSeriesOffsetDeriv_neg`,
  `Papers.arxiv_2109_09474.strictAntiOn_rayleighThetaSeries_offset`,
  `Papers.arxiv_2109_09474.strictAntiOn_rayleighThetaSeries_offset_Ici`: strict decreasingness of
  the shifted Rayleigh theta series in $\delta$.

## Source correspondence

* Section 4.3 (`04_SamplingWithPhase.tex`, fixed-$T_s$ offset monotonicity and derivatives):
  `rayleighThetaSeriesOffsetDeriv`, `rayleighThetaSeriesOffsetDeriv2`,
  `hasDerivAt_rayleighThetaSeries_offset`, `hasDerivAt_rayleighThetaSeriesOffsetDeriv`,
  `rayleighThetaSeriesOffsetDeriv_neg`, `strictAntiOn_rayleighThetaSeries_offset`,
  `strictAntiOn_rayleighThetaSeries_offset_Ici`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set Topology

namespace Papers.arxiv_2109_09474

/-! ### First and Second $\delta$-Derivatives of `rayleighThetaSeries` -/

/-- First derivative series
$-\sum_{k=0}^\infty \frac{k T_s + \delta}{\sigma^2} \exp(-(k T_s + \delta)^2 / (2\sigma^2))$ of
`rayleighThetaSeries σ Ts` with respect to $\delta$. -/
noncomputable def rayleighThetaSeriesOffsetDeriv (σ Ts δ : ℝ) : ℝ :=
  ∑' k : ℕ, -(((k : ℝ) * Ts + δ) / σ ^ 2) *
    Real.exp (-((k : ℝ) * Ts + δ) ^ 2 / (2 * σ ^ 2))

/-- Definitional expansion of `rayleighThetaSeriesOffsetDeriv`. -/
theorem rayleighThetaSeriesOffsetDeriv_def (σ Ts δ : ℝ) :
    rayleighThetaSeriesOffsetDeriv σ Ts δ =
      ∑' k : ℕ, -(((k : ℝ) * Ts + δ) / σ ^ 2) *
        Real.exp (-((k : ℝ) * Ts + δ) ^ 2 / (2 * σ ^ 2)) :=
  rfl

/-- Second derivative series
$\sum_{k=0}^\infty \frac{(k T_s + \delta)^2 - \sigma^2}{\sigma^4}
\exp(-(k T_s + \delta)^2 / (2\sigma^2))$ of `rayleighThetaSeries σ Ts` with respect to $\delta$. -/
noncomputable def rayleighThetaSeriesOffsetDeriv2 (σ Ts δ : ℝ) : ℝ :=
  ∑' k : ℕ, (((k : ℝ) * Ts + δ) ^ 2 - σ ^ 2) / σ ^ 4 *
    Real.exp (-((k : ℝ) * Ts + δ) ^ 2 / (2 * σ ^ 2))

/-- Definitional expansion of `rayleighThetaSeriesOffsetDeriv2`. -/
theorem rayleighThetaSeriesOffsetDeriv2_def (σ Ts δ : ℝ) :
    rayleighThetaSeriesOffsetDeriv2 σ Ts δ =
      ∑' k : ℕ, (((k : ℝ) * Ts + δ) ^ 2 - σ ^ 2) / σ ^ 4 *
        Real.exp (-((k : ℝ) * Ts + δ) ^ 2 / (2 * σ ^ 2)) :=
  rfl

private noncomputable def offsetTerm (σ Ts : ℝ) (k : ℕ) (δ : ℝ) : ℝ :=
  Real.exp (-((k : ℝ) * Ts + δ) ^ 2 / (2 * σ ^ 2))

private noncomputable def offsetTermDeriv (σ Ts : ℝ) (k : ℕ) (δ : ℝ) : ℝ :=
  -(((k : ℝ) * Ts + δ) / σ ^ 2) * Real.exp (-((k : ℝ) * Ts + δ) ^ 2 / (2 * σ ^ 2))

private noncomputable def offsetTermDeriv2 (σ Ts : ℝ) (k : ℕ) (δ : ℝ) : ℝ :=
  (((k : ℝ) * Ts + δ) ^ 2 - σ ^ 2) / σ ^ 4 * Real.exp (-((k : ℝ) * Ts + δ) ^ 2 / (2 * σ ^ 2))

private lemma hasDerivAt_offsetTerm (σ Ts : ℝ) (k : ℕ) (δ : ℝ) :
    HasDerivAt (offsetTerm σ Ts k) (offsetTermDeriv σ Ts k δ) δ := by
  have hfn : offsetTerm σ Ts k =
      fun y : ℝ ↦ Real.exp (-((k : ℝ) * Ts + y) ^ 2 / (2 * σ ^ 2)) := rfl
  rw [hfn]
  have hlin : HasDerivAt (fun y : ℝ ↦ (k : ℝ) * Ts + y) 1 δ := by
    simpa using (hasDerivAt_id δ).const_add ((k : ℝ) * Ts)
  have hsq : HasDerivAt (fun y : ℝ ↦ ((k : ℝ) * Ts + y) ^ 2)
      (2 * ((k : ℝ) * Ts + δ) ^ 1 * 1) δ :=
    hlin.pow 2
  have harg : HasDerivAt (fun y : ℝ ↦ -((k : ℝ) * Ts + y) ^ 2 / (2 * σ ^ 2))
      (-(2 * ((k : ℝ) * Ts + δ) ^ 1 * 1) / (2 * σ ^ 2)) δ :=
    hsq.neg.div_const (2 * σ ^ 2)
  convert harg.exp using 1
  dsimp only [offsetTermDeriv]
  by_cases hσ0 : σ = 0
  · simp [hσ0]
  · field_simp [hσ0]

private lemma hasDerivAt_offsetTermDeriv (σ Ts : ℝ) (k : ℕ) (δ : ℝ) :
    HasDerivAt (offsetTermDeriv σ Ts k) (offsetTermDeriv2 σ Ts k δ) δ := by
  have hfn : offsetTermDeriv σ Ts k =
      fun y : ℝ ↦ -(((k : ℝ) * Ts + y) / σ ^ 2) * offsetTerm σ Ts k y := rfl
  rw [hfn]
  have hlin : HasDerivAt (fun y : ℝ ↦ -(((k : ℝ) * Ts + y) / σ ^ 2)) (-(1 / σ ^ 2)) δ := by
    have h1 : HasDerivAt (fun y : ℝ ↦ (k : ℝ) * Ts + y) 1 δ := by
      simpa using (hasDerivAt_id δ).const_add ((k : ℝ) * Ts)
    exact (h1.div_const (σ ^ 2)).neg
  have hprod := hlin.mul (hasDerivAt_offsetTerm σ Ts k δ)
  convert hprod using 1
  dsimp only [offsetTermDeriv2, offsetTerm, offsetTermDeriv]
  by_cases hσ0 : σ = 0
  · simp [hσ0]
  · field_simp [hσ0]
    ring

private lemma offsetTerm_majorant_summable {σ Ts a b : ℝ}
    (hσ : 0 < σ) (hTs : 0 < Ts) (ha : 0 < a) (hb : a ≤ b) :
    Summable (fun k : ℕ ↦ ((k : ℝ) * Ts + b) / σ ^ 2 *
      Real.exp (-((k : ℝ) * Ts + a) ^ 2 / (2 * σ ^ 2))) := by
  rw [← summable_nat_add_iff 1]
  have hbase := summable_pow_mul_rayleighPeriodicSeries hσ hTs 1
  have htail : Summable (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) ^ 1 *
      Real.exp (-(((k + 1 : ℕ) : ℝ) ^ 2 * Ts ^ 2) / (2 * σ ^ 2))) :=
    (summable_nat_add_iff 1).mpr hbase
  have hb_pos : 0 < b := lt_of_lt_of_le ha hb
  let M : ℝ := max (b / Ts) 1 + 1
  have hM_pos : 0 < M := by positivity
  refine Summable.of_nonneg_of_le (fun k ↦ ?_) (fun k ↦ ?_) (htail.mul_left (M * Ts / σ ^ 2))
  · exact mul_nonneg (div_nonneg (by positivity) (by positivity)) (Real.exp_pos _).le
  have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
  have hnum : ((k + 1 : ℕ) : ℝ) * Ts + b ≤ M * Ts * ((k + 1 : ℕ) : ℝ) ^ 1 := by
    have hb_le : b ≤ (max (b / Ts) 1) * Ts := by
      rw [← div_le_iff₀ hTs]
      exact le_max_left _ _
    have h1_le : 1 ≤ max (b / Ts) 1 := le_max_right _ _
    dsimp only [M]
    nlinarith
  have hexp : Real.exp (-(((k + 1 : ℕ) : ℝ) * Ts + a) ^ 2 / (2 * σ ^ 2)) ≤
      Real.exp (-(((k + 1 : ℕ) : ℝ) ^ 2 * Ts ^ 2) / (2 * σ ^ 2)) := by
    refine Real.exp_le_exp.mpr ?_
    refine div_le_div_of_nonneg_right (neg_le_neg ?_) (by positivity)
    have h0 : 0 ≤ ((k + 1 : ℕ) : ℝ) * Ts := by positivity
    have hle : ((k + 1 : ℕ) : ℝ) * Ts ≤ ((k + 1 : ℕ) : ℝ) * Ts + a := by linarith
    calc (((k + 1 : ℕ) : ℝ) ^ 2 * Ts ^ 2) = (((k + 1 : ℕ) : ℝ) * Ts) ^ 2 := by ring
      _ ≤ (((k + 1 : ℕ) : ℝ) * Ts + a) ^ 2 := pow_le_pow_left₀ h0 hle 2
  calc (((k + 1 : ℕ) : ℝ) * Ts + b) / σ ^ 2 *
          Real.exp (-(((k + 1 : ℕ) : ℝ) * Ts + a) ^ 2 / (2 * σ ^ 2))
      ≤ (M * Ts * ((k + 1 : ℕ) : ℝ) ^ 1) / σ ^ 2 *
          Real.exp (-(((k + 1 : ℕ) : ℝ) ^ 2 * Ts ^ 2) / (2 * σ ^ 2)) :=
        mul_le_mul (div_le_div_of_nonneg_right hnum (by positivity)) hexp
          (Real.exp_pos _).le (div_nonneg (by positivity) (by positivity))
    _ = M * Ts / σ ^ 2 * (((k + 1 : ℕ) : ℝ) ^ 1 *
          Real.exp (-(((k + 1 : ℕ) : ℝ) ^ 2 * Ts ^ 2) / (2 * σ ^ 2))) := by ring

private lemma offsetTermDeriv_majorant_summable {σ Ts a b : ℝ}
    (hσ : 0 < σ) (hTs : 0 < Ts) (ha : 0 < a) (hb : a ≤ b) :
    Summable (fun k : ℕ ↦ (((k : ℝ) * Ts + b) ^ 2 + σ ^ 2) / σ ^ 4 *
      Real.exp (-((k : ℝ) * Ts + a) ^ 2 / (2 * σ ^ 2))) := by
  rw [← summable_nat_add_iff 1]
  have hbase2 := summable_pow_mul_rayleighPeriodicSeries hσ hTs 2
  have htail2 : Summable (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) ^ 2 *
      Real.exp (-(((k + 1 : ℕ) : ℝ) ^ 2 * Ts ^ 2) / (2 * σ ^ 2))) :=
    (summable_nat_add_iff 1).mpr hbase2
  have hb_pos : 0 < b := lt_of_lt_of_le ha hb
  let M : ℝ := max (b / Ts) 1 + 1
  let C : ℝ := (M ^ 2 * Ts ^ 2 + σ ^ 2) / σ ^ 4
  have hC_pos : 0 < C := by positivity
  refine Summable.of_nonneg_of_le (fun k ↦ ?_) (fun k ↦ ?_) (htail2.mul_left C)
  · exact mul_nonneg (div_nonneg (by positivity) (by positivity)) (Real.exp_pos _).le
  have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
  have hk1_sq : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) ^ 2 := by nlinarith
  have hlin : ((k + 1 : ℕ) : ℝ) * Ts + b ≤ M * Ts * ((k + 1 : ℕ) : ℝ) := by
    have hb_le : b ≤ (max (b / Ts) 1) * Ts := by
      rw [← div_le_iff₀ hTs]
      exact le_max_left _ _
    have h1_le : 1 ≤ max (b / Ts) 1 := le_max_right _ _
    dsimp only [M]
    nlinarith
  have hsq : (((k + 1 : ℕ) : ℝ) * Ts + b) ^ 2 + σ ^ 2 ≤
      (M ^ 2 * Ts ^ 2 + σ ^ 2) * ((k + 1 : ℕ) : ℝ) ^ 2 := by
    have h0 : 0 ≤ ((k + 1 : ℕ) : ℝ) * Ts + b := by positivity
    have h1 : (((k + 1 : ℕ) : ℝ) * Ts + b) ^ 2 ≤ (M * Ts * ((k + 1 : ℕ) : ℝ)) ^ 2 :=
      pow_le_pow_left₀ h0 hlin 2
    nlinarith
  have hexp : Real.exp (-(((k + 1 : ℕ) : ℝ) * Ts + a) ^ 2 / (2 * σ ^ 2)) ≤
      Real.exp (-(((k + 1 : ℕ) : ℝ) ^ 2 * Ts ^ 2) / (2 * σ ^ 2)) := by
    refine Real.exp_le_exp.mpr ?_
    refine div_le_div_of_nonneg_right (neg_le_neg ?_) (by positivity)
    have h0 : 0 ≤ ((k + 1 : ℕ) : ℝ) * Ts := by positivity
    have hle : ((k + 1 : ℕ) : ℝ) * Ts ≤ ((k + 1 : ℕ) : ℝ) * Ts + a := by linarith
    calc (((k + 1 : ℕ) : ℝ) ^ 2 * Ts ^ 2) = (((k + 1 : ℕ) : ℝ) * Ts) ^ 2 := by ring
      _ ≤ (((k + 1 : ℕ) : ℝ) * Ts + a) ^ 2 := pow_le_pow_left₀ h0 hle 2
  calc ((((k + 1 : ℕ) : ℝ) * Ts + b) ^ 2 + σ ^ 2) / σ ^ 4 *
          Real.exp (-(((k + 1 : ℕ) : ℝ) * Ts + a) ^ 2 / (2 * σ ^ 2))
      ≤ ((M ^ 2 * Ts ^ 2 + σ ^ 2) * ((k + 1 : ℕ) : ℝ) ^ 2) / σ ^ 4 *
          Real.exp (-(((k + 1 : ℕ) : ℝ) ^ 2 * Ts ^ 2) / (2 * σ ^ 2)) :=
        mul_le_mul (div_le_div_of_nonneg_right hsq (by positivity)) hexp
          (Real.exp_pos _).le (div_nonneg (by positivity) (by positivity))
    _ = C * (((k + 1 : ℕ) : ℝ) ^ 2 *
          Real.exp (-(((k + 1 : ℕ) : ℝ) ^ 2 * Ts ^ 2) / (2 * σ ^ 2))) := by
        dsimp only [C]
        ring

/-- Summability of `rayleighThetaSeriesOffsetDeriv σ Ts δ` for $\sigma, T_s, \delta > 0$. -/
theorem summable_rayleighThetaSeriesOffsetDeriv {σ Ts δ : ℝ}
    (hσ : 0 < σ) (hTs : 0 < Ts) (hδ : 0 < δ) :
    Summable (fun k : ℕ ↦ -(((k : ℝ) * Ts + δ) / σ ^ 2) *
      Real.exp (-((k : ℝ) * Ts + δ) ^ 2 / (2 * σ ^ 2))) := by
  refine Summable.of_norm_bounded (offsetTerm_majorant_summable hσ hTs hδ le_rfl) fun k ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_neg,
    abs_of_pos (div_pos (by positivity) (by positivity)),
    abs_of_pos (Real.exp_pos _)]

/-- Summability of `rayleighThetaSeriesOffsetDeriv2 σ Ts δ` for $\sigma, T_s, \delta > 0$. -/
theorem summable_rayleighThetaSeriesOffsetDeriv2 {σ Ts δ : ℝ}
    (hσ : 0 < σ) (hTs : 0 < Ts) (hδ : 0 < δ) :
    Summable (fun k : ℕ ↦ (((k : ℝ) * Ts + δ) ^ 2 - σ ^ 2) / σ ^ 4 *
      Real.exp (-((k : ℝ) * Ts + δ) ^ 2 / (2 * σ ^ 2))) := by
  refine Summable.of_norm_bounded
    (offsetTermDeriv_majorant_summable hσ hTs hδ le_rfl) fun k ↦ ?_
  have hσ4_pos : 0 < σ ^ 4 := by positivity
  rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos hσ4_pos, abs_of_pos (Real.exp_pos _)]
  refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ?_ hσ4_pos.le)
    (Real.exp_pos _).le
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg ((k : ℝ) * Ts + δ), sq_nonneg σ]

/-- First derivative of `rayleighThetaSeries σ Ts` with respect to $\delta > 0$ for
$\sigma, T_s > 0$. -/
theorem hasDerivAt_rayleighThetaSeries_offset {σ Ts δ : ℝ}
    (hσ : 0 < σ) (hTs : 0 < Ts) (hδ : 0 < δ) :
    HasDerivAt (rayleighThetaSeries σ Ts) (rayleighThetaSeriesOffsetDeriv σ Ts δ) δ := by
  let a : ℝ := δ / 2
  let b : ℝ := δ + 1
  have ha : 0 < a := half_pos hδ
  have hb : 0 < b := by positivity
  have hab : a ≤ b := by dsimp only [a, b]; linarith
  have hmem : δ ∈ Ioo a b := ⟨by dsimp only [a]; linarith, by dsimp only [b]; linarith⟩
  have hderiv := hasDerivAt_tsum_of_isPreconnected
    (offsetTerm_majorant_summable hσ hTs ha hab) isOpen_Ioo isPreconnected_Ioo
    (fun k y _ ↦ hasDerivAt_offsetTerm σ Ts k y)
    (fun k y hy ↦ by
      rw [Real.norm_eq_abs]
      dsimp only [offsetTermDeriv]
      have hden_pos : 0 < σ ^ 2 := by positivity
      have hy_pos : 0 < y := lt_trans ha hy.1
      have hnum_pos : 0 < (k : ℝ) * Ts + y := by positivity
      have hnum_le : (k : ℝ) * Ts + y ≤ (k : ℝ) * Ts + b := by linarith [hy.2]
      have hnum_ge : (k : ℝ) * Ts + a ≤ (k : ℝ) * Ts + y := by linarith [hy.1]
      rw [abs_mul, abs_neg, abs_of_pos (div_pos hnum_pos hden_pos),
        abs_of_pos (Real.exp_pos _)]
      refine mul_le_mul (div_le_div_of_nonneg_right hnum_le hden_pos.le)
        (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg ?_) (by positivity)))
        (Real.exp_pos _).le (div_nonneg (by positivity) hden_pos.le)
      exact pow_le_pow_left₀ (by positivity) hnum_ge 2)
    hmem (summable_rayleighThetaSeries hσ hTs δ) hmem
  have hfn : rayleighThetaSeries σ Ts = fun y : ℝ ↦ ∑' k : ℕ, offsetTerm σ Ts k y :=
    funext (rayleighThetaSeries_def σ Ts)
  rw [hfn, rayleighThetaSeriesOffsetDeriv_def]
  exact hderiv

/-- Second derivative of `rayleighThetaSeries σ Ts` with respect to $\delta > 0$ for
$\sigma, T_s > 0$. -/
theorem hasDerivAt_rayleighThetaSeriesOffsetDeriv {σ Ts δ : ℝ}
    (hσ : 0 < σ) (hTs : 0 < Ts) (hδ : 0 < δ) :
    HasDerivAt (rayleighThetaSeriesOffsetDeriv σ Ts)
      (rayleighThetaSeriesOffsetDeriv2 σ Ts δ) δ := by
  let a : ℝ := δ / 2
  let b : ℝ := δ + 1
  have ha : 0 < a := half_pos hδ
  have hb : 0 < b := by positivity
  have hab : a ≤ b := by dsimp only [a, b]; linarith
  have hmem : δ ∈ Ioo a b := ⟨by dsimp only [a]; linarith, by dsimp only [b]; linarith⟩
  have hderiv := hasDerivAt_tsum_of_isPreconnected
    (offsetTermDeriv_majorant_summable hσ hTs ha hab) isOpen_Ioo isPreconnected_Ioo
    (fun k y _ ↦ hasDerivAt_offsetTermDeriv σ Ts k y)
    (fun k y hy ↦ by
      rw [Real.norm_eq_abs]
      dsimp only [offsetTermDeriv2]
      have hσ4_pos : 0 < σ ^ 4 := by positivity
      have hy_pos : 0 < y := lt_trans ha hy.1
      have hnum_pos : 0 < (k : ℝ) * Ts + y := by positivity
      have hnum_le : (k : ℝ) * Ts + y ≤ (k : ℝ) * Ts + b := by linarith [hy.2]
      have hnum_ge : (k : ℝ) * Ts + a ≤ (k : ℝ) * Ts + y := by linarith [hy.1]
      rw [abs_mul, abs_div, abs_of_pos hσ4_pos, abs_of_pos (Real.exp_pos _)]
      have habs_num : |((k : ℝ) * Ts + y) ^ 2 - σ ^ 2| ≤ ((k : ℝ) * Ts + b) ^ 2 + σ ^ 2 := by
        rw [abs_le]
        have hsq : ((k : ℝ) * Ts + y) ^ 2 ≤ ((k : ℝ) * Ts + b) ^ 2 :=
          pow_le_pow_left₀ hnum_pos.le hnum_le 2
        constructor <;> nlinarith [sq_nonneg ((k : ℝ) * Ts + y), sq_nonneg σ]
      refine mul_le_mul (div_le_div_of_nonneg_right habs_num hσ4_pos.le)
        (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg ?_) (by positivity)))
        (Real.exp_pos _).le (div_nonneg (by positivity) hσ4_pos.le)
      exact pow_le_pow_left₀ (by positivity) hnum_ge 2)
    hmem (summable_rayleighThetaSeriesOffsetDeriv hσ hTs hδ) hmem
  have hfn : rayleighThetaSeriesOffsetDeriv σ Ts =
      fun y : ℝ ↦ ∑' k : ℕ, offsetTermDeriv σ Ts k y :=
    funext (rayleighThetaSeriesOffsetDeriv_def σ Ts)
  rw [hfn, rayleighThetaSeriesOffsetDeriv2_def]
  exact hderiv

/-! ### Strict Decreasingness of `rayleighThetaSeries` in $\delta$ -/

/-- Strict negativity of `rayleighThetaSeriesOffsetDeriv σ Ts δ` for $\sigma, T_s, \delta > 0$. -/
theorem rayleighThetaSeriesOffsetDeriv_neg {σ Ts δ : ℝ}
    (hσ : 0 < σ) (hTs : 0 < Ts) (hδ : 0 < δ) :
    rayleighThetaSeriesOffsetDeriv σ Ts δ < 0 := by
  rw [rayleighThetaSeriesOffsetDeriv_def]
  have hsum := summable_rayleighThetaSeriesOffsetDeriv hσ hTs hδ
  have hle0 : ∀ k : ℕ, -(((k : ℝ) * Ts + δ) / σ ^ 2) *
      Real.exp (-((k : ℝ) * Ts + δ) ^ 2 / (2 * σ ^ 2)) ≤ 0 := by
    intro k
    have hnum : 0 ≤ ((k : ℝ) * Ts + δ) / σ ^ 2 := div_nonneg (by positivity) (by positivity)
    nlinarith [Real.exp_pos (-((k : ℝ) * Ts + δ) ^ 2 / (2 * σ ^ 2))]
  have hlt0 : -((((0 : ℕ) : ℝ) * Ts + δ) / σ ^ 2) *
      Real.exp (-(((0 : ℕ) : ℝ) * Ts + δ) ^ 2 / (2 * σ ^ 2)) < 0 := by
    simp only [Nat.cast_zero, zero_mul, zero_add]
    have hneg : -(δ / σ ^ 2) < 0 := neg_lt_zero.mpr (div_pos hδ (by positivity))
    exact mul_neg_of_neg_of_pos hneg (Real.exp_pos _)
  have hsum_le : ∑' k : ℕ, -(((k : ℝ) * Ts + δ) / σ ^ 2) *
      Real.exp (-((k : ℝ) * Ts + δ) ^ 2 / (2 * σ ^ 2)) ≤
      ∑ k ∈ ({0} : Finset ℕ), -(((k : ℝ) * Ts + δ) / σ ^ 2) *
        Real.exp (-((k : ℝ) * Ts + δ) ^ 2 / (2 * σ ^ 2)) := by
    have hpos := (hsum.neg).sum_le_tsum ({0} : Finset ℕ) (fun k _ ↦ by linarith [hle0 k])
    rw [Finset.sum_neg_distrib, tsum_neg] at hpos
    linarith
  rw [Finset.sum_singleton] at hsum_le
  exact lt_of_le_of_lt hsum_le hlt0

/-- Strict anti-monotonicity (decreasingness) of $\delta \mapsto \mathrm{rayleighThetaSeries}\,
\sigma\,T_s\,\delta$ on $(0, \infty)$ for $\sigma, T_s > 0$. -/
theorem strictAntiOn_rayleighThetaSeries_offset {σ Ts : ℝ} (hσ : 0 < σ) (hTs : 0 < Ts) :
    StrictAntiOn (rayleighThetaSeries σ Ts) (Set.Ioi (0 : ℝ)) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioi 0) ?_ ?_
  · exact fun δ hδ ↦
      (hasDerivAt_rayleighThetaSeries_offset hσ hTs hδ).continuousAt.continuousWithinAt
  · rw [interior_Ioi]
    intro δ hδ
    rw [(hasDerivAt_rayleighThetaSeries_offset hσ hTs hδ).deriv]
    exact rayleighThetaSeriesOffsetDeriv_neg hσ hTs hδ

/-- Strict anti-monotonicity (decreasingness) of $\delta \mapsto \mathrm{rayleighThetaSeries}\,
\sigma\,T_s\,\delta$ on $[T_s, \infty)$ for $\sigma, T_s > 0$. -/
theorem strictAntiOn_rayleighThetaSeries_offset_Ici {σ Ts : ℝ} (hσ : 0 < σ) (hTs : 0 < Ts) :
    StrictAntiOn (rayleighThetaSeries σ Ts) (Set.Ici Ts) :=
  (strictAntiOn_rayleighThetaSeries_offset hσ hTs).mono
    (fun _ hδ ↦ lt_of_lt_of_le hTs hδ)

/-! ### Small-Interval Gaussian Sum Bound for Second Derivative Positivity -/

private noncomputable def stdGaussD2 (x : ℝ) : ℝ :=
  (x ^ 2 - 1) * Real.exp (-x ^ 2 / 2)

private noncomputable def stdGaussD4 (x : ℝ) : ℝ :=
  (x ^ 4 - 6 * x ^ 2 + 3) * Real.exp (-x ^ 2 / 2)

private lemma hasDerivAt_stdGaussExp (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ Real.exp (-y ^ 2 / 2)) (-x * Real.exp (-x ^ 2 / 2)) x := by
  have hp : HasDerivAt (fun y : ℝ ↦ -y ^ 2 / 2) (-((2 : ℕ) * x ^ (2 - 1)) / 2) x :=
    ((hasDerivAt_pow 2 x).neg).div_const 2
  convert hp.exp using 1
  norm_num
  ring

private lemma hasDerivAt_stdGaussD1 (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ -y * Real.exp (-y ^ 2 / 2)) (stdGaussD2 x) x := by
  have h1 : HasDerivAt (fun y : ℝ ↦ -y) (-1) x := (hasDerivAt_id x).neg
  convert h1.mul (hasDerivAt_stdGaussExp x) using 1
  dsimp only [stdGaussD2]
  ring

private lemma hasDerivAt_stdGaussD2 (x : ℝ) :
    HasDerivAt stdGaussD2 (x * (3 - x ^ 2) * Real.exp (-x ^ 2 / 2)) x := by
  have h1 : HasDerivAt (fun y : ℝ ↦ y ^ 2 - 1) ((2 : ℕ) * x ^ (2 - 1)) x :=
    (hasDerivAt_pow 2 x).sub_const 1
  convert h1.mul (hasDerivAt_stdGaussExp x) using 1
  · ext y
    dsimp only [stdGaussD2]
    simp
  · norm_num
    ring

private lemma hasDerivAt_stdGaussD3 (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ y * (3 - y ^ 2) * Real.exp (-y ^ 2 / 2)) (stdGaussD4 x) x := by
  have hsub : HasDerivAt (fun y : ℝ ↦ 3 - y ^ 2) (0 - (2 : ℕ) * x ^ (2 - 1)) x :=
    (hasDerivAt_const x (3 : ℝ)).sub (hasDerivAt_pow 2 x)
  have h1 : HasDerivAt (fun y : ℝ ↦ y * (3 - y ^ 2))
      (1 * (3 - x ^ 2) + x * (0 - (2 : ℕ) * x ^ (2 - 1))) x :=
    (hasDerivAt_id x).mul hsub
  convert h1.mul (hasDerivAt_stdGaussExp x) using 1
  dsimp only [stdGaussD4]
  norm_num
  ring

private noncomputable def taylor6Half (v : ℝ) : ℝ :=
  1 + v + v ^ 2 / 2 + v ^ 3 / 6 + v ^ 4 / 24 + v ^ 5 / 120 + v ^ 6 / 720

private noncomputable def tailCubic (u : ℝ) : ℝ :=
  -172 / 3 + (8 / 3) * u + (8 / 9) * u ^ 2 + (1 / 4) * u ^ 3

private lemma tailCubic_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    tailCubic a ≤ tailCubic b := by
  dsimp only [tailCubic]
  gcongr

private lemma tailCubic_ge_of_le {a v m : ℝ} (ha : 0 ≤ a) (hav : a ≤ v)
    (hm : -m ≤ -172 / 3 + (8 / 3) * a + (8 / 9) * a ^ 2 + (1 / 4) * a ^ 3) :
    -m ≤ tailCubic v :=
  hm.trans (tailCubic_mono ha hav)

private lemma tailCubic_combo_nonneg {v : ℝ} (hv32 : 3 / 2 ≤ v) :
    0 ≤ (325 / 3) * v ^ 3 + v ^ 4 * tailCubic v := by
  have hv : 0 ≤ v := by linarith
  have hv3_nn : 0 ≤ v ^ 3 := by positivity
  have hv4_nn : 0 ≤ v ^ 4 := by positivity
  have hstep : ∀ (a d m : ℝ), 0 ≤ a → a ≤ v → v ≤ d →
      -m ≤ -172 / 3 + (8 / 3) * a + (8 / 9) * a ^ 2 + (1 / 4) * a ^ 3 →
      m * d ≤ 325 / 3 → 0 ≤ (325 / 3) * v ^ 3 + v ^ 4 * tailCubic v := by
    intro a d m ha hav hvd hm hmd
    have htc := tailCubic_ge_of_le ha hav hm
    have hm1 : -m * v ^ 4 ≤ v ^ 4 * tailCubic v := by nlinarith
    have hl : 0 ≤ v ^ 3 * (325 / 3 - m * v) := mul_nonneg hv3_nn (by nlinarith)
    have hi : v ^ 3 * (325 / 3 - m * v) = (325 / 3) * v ^ 3 + -m * v ^ 4 := by ring
    linarith
  rcases le_or_gt v 2 with b1 | b1
  · exact hstep (3 / 2) 2 (5049 / 100) (by norm_num) hv32 b1 (by norm_num) (by norm_num)
  rcases le_or_gt v (11 / 5) with b2 | b2
  · exact hstep 2 (11 / 5) (929 / 20) (by norm_num) b1.le b2 (by norm_num) (by norm_num)
  rcases le_or_gt v (12 / 5) with b3 | b3
  · exact hstep (11 / 5) (12 / 5) (4451 / 100) (by norm_num) b2.le b3
      (by norm_num) (by norm_num)
  rcases le_or_gt v (5 / 2) with b4 | b4
  · exact hstep (12 / 5) (5 / 2) (1059 / 25) (by norm_num) b3.le b4 (by norm_num) (by norm_num)
  rcases le_or_gt v (13 / 5) with b5 | b5
  · exact hstep (5 / 2) (13 / 5) (4121 / 100) (by norm_num) b4.le b5
      (by norm_num) (by norm_num)
  rcases le_or_gt v (27 / 10) with b6 | b6
  · exact hstep (13 / 5) (27 / 10) 40 (by norm_num) b5.le b6 (by norm_num) (by norm_num)
  rcases le_or_gt v (11 / 4) with b7 | b7
  · exact hstep (27 / 10) (11 / 4) (1937 / 50) (by norm_num) b6.le b7
      (by norm_num) (by norm_num)
  rcases le_or_gt v (14 / 5) with b8 | b8
  · exact hstep (11 / 4) (14 / 5) (952 / 25) (by norm_num) b7.le b8 (by norm_num) (by norm_num)
  rcases le_or_gt v (57 / 20) with b9 | b9
  · exact hstep (14 / 5) (57 / 20) (3741 / 100) (by norm_num) b8.le b9
      (by norm_num) (by norm_num)
  rcases le_or_gt v (29 / 10) with b10 | b10
  · exact hstep (57 / 20) (29 / 10) (3673 / 100) (by norm_num) b9.le b10
      (by norm_num) (by norm_num)
  rcases le_or_gt v (59 / 20) with b11 | b11
  · exact hstep (29 / 10) (59 / 20) (3603 / 100) (by norm_num) b10.le b11
      (by norm_num) (by norm_num)
  rcases le_or_gt v 3 with b12 | b12
  · exact hstep (59 / 20) 3 (883 / 25) (by norm_num) b11.le b12 (by norm_num) (by norm_num)
  rcases le_or_gt v (77 / 25) with b13 | b13
  · exact hstep 3 (77 / 25) (3459 / 100) (by norm_num) b12.le b13 (by norm_num) (by norm_num)
  rcases le_or_gt v (16 / 5) with b14 | b14
  · exact hstep (77 / 25) (16 / 5) (3339 / 100) (by norm_num) b13.le b14
      (by norm_num) (by norm_num)
  rcases le_or_gt v (17 / 5) with b15 | b15
  · exact hstep (16 / 5) (17 / 5) (3151 / 100) (by norm_num) b14.le b15
      (by norm_num) (by norm_num)
  rcases le_or_gt v (15 / 4) with b16 | b16
  · exact hstep (17 / 5) (15 / 4) (2817 / 100) (by norm_num) b15.le b16
      (by norm_num) (by norm_num)
  rcases le_or_gt v (19 / 5) with b17 | b17
  · exact hstep (15 / 4) (19 / 5) (433 / 20) (by norm_num) b16.le b17
      (by norm_num) (by norm_num)
  rcases le_or_gt v (9 / 2) with b18 | b18
  · exact hstep (19 / 5) (9 / 2) (413 / 20) (by norm_num) b17.le b18
      (by norm_num) (by norm_num)
  rcases le_or_gt v 5 with b19 | b19
  · exact hstep (9 / 2) 5 (114 / 25) (by norm_num) b18.le b19 (by norm_num) (by norm_num)
  · have hS5 : 0 ≤ tailCubic v := by
      simpa using tailCubic_ge_of_le (a := 5) (v := v) (m := 0) (by norm_num) b19.le (by norm_num)
    exact add_nonneg (by positivity) (mul_nonneg hv4_nn hS5)

private lemma abs_stdGaussD4_le (x : ℝ) :
    |stdGaussD4 x| ≤ 10 / (1 + x ^ 4 / 4) := by
  let y : ℝ := x ^ 2
  have hy : 0 ≤ y := sq_nonneg x
  let w : ℝ := y / 2
  have hw : 0 ≤ w := by positivity
  have hexp_pos : 0 < Real.exp w := Real.exp_pos _
  have habs_prod : |x ^ 4 - 6 * x ^ 2 + 3| * (1 + x ^ 4 / 4) ≤ 10 * Real.exp w := by
    have hx4 : x ^ 4 - 6 * x ^ 2 + 3 = (x ^ 2 - 3) ^ 2 - 6 := by ring
    by_cases hw3 : w ≤ 3
    · have hx2_le : x ^ 2 ≤ 6 := by dsimp only [w, y] at hw3; linarith
      have habs6 : |x ^ 4 - 6 * x ^ 2 + 3| ≤ 6 := by
        rw [hx4, abs_le]
        constructor <;> nlinarith [sq_nonneg x, sq_nonneg (x ^ 2 - 3)]
      have hfactor : |x ^ 4 - 6 * x ^ 2 + 3| * (1 + x ^ 4 / 4) ≤ 6 * (1 + w ^ 2) := by
        have hy2 : 1 + x ^ 4 / 4 = 1 + w ^ 2 := by dsimp only [w, y]; ring
        rw [hy2]
        exact mul_le_mul_of_nonneg_right habs6 (by positivity)
      have hsum := Real.sum_le_exp_of_nonneg hw 4
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hsum
      norm_num at hsum
      nlinarith [sq_nonneg w]
    · push Not at hw3
      have hx2_gt : 6 < x ^ 2 := by dsimp only [w, y] at hw3; linarith
      have hpos_poly : 0 ≤ x ^ 4 - 6 * x ^ 2 + 3 := by
        rw [hx4]
        nlinarith [sq_nonneg (x ^ 2 - 3)]
      rw [abs_of_nonneg hpos_poly]
      have hprod_eq : (x ^ 4 - 6 * x ^ 2 + 3) * (1 + x ^ 4 / 4) =
          3 - 12 * w + 7 * w ^ 2 - 12 * w ^ 3 + 4 * w ^ 4 := by
        dsimp only [w, y]; ring
      rw [hprod_eq]
      let v : ℝ := w / 2
      have hv : 0 ≤ v := by positivity
      have hv32 : 3 / 2 < v := by dsimp only [v]; linarith
      have hsum := Real.sum_le_exp_of_nonneg hv 7
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hsum
      norm_num at hsum
      have hP_nn : 0 ≤ taylor6Half v := by dsimp only [taylor6Half]; positivity
      have hsq_exp : taylor6Half v ^ 2 ≤ Real.exp w := by
        have h1 : taylor6Half v ^ 2 ≤ Real.exp v ^ 2 := pow_le_pow_left₀ hP_nn hsum 2
        have h2 : Real.exp v ^ 2 = Real.exp w := by
          rw [← Real.exp_nat_mul]; congr 1; dsimp only [v]; ring
        linarith
      have hP_lb : 10 + 20 * v + 20 * v ^ 2 + (40 / 3) * v ^ 3 + (20 / 3) * v ^ 4 +
          (8 / 3) * v ^ 5 + (8 / 9) * v ^ 6 + (1 / 4) * v ^ 7 ≤ 10 * taylor6Half v ^ 2 := by
        have hid : 10 * taylor6Half v ^ 2 - (10 + 20 * v + 20 * v ^ 2 + (40 / 3) * v ^ 3 +
            (20 / 3) * v ^ 4 + (8 / 3) * v ^ 5 + (8 / 9) * v ^ 6 + (1 / 4) * v ^ 7) =
            (17 / 288) * v ^ 8 + (5 / 432) * v ^ 9 + (1 / 540) * v ^ 10 +
              (1 / 4320) * v ^ 11 + (1 / 51840) * v ^ 12 := by
          dsimp only [taylor6Half]; ring
        have hnn : 0 ≤ (17 / 288) * v ^ 8 + (5 / 432) * v ^ 9 + (1 / 540) * v ^ 10 +
            (1 / 4320) * v ^ 11 + (1 / 51840) * v ^ 12 := by positivity
        linarith
      have hS_pos : 0 ≤ (325 / 3) * v ^ 3 + v ^ 4 * tailCubic v :=
        tailCubic_combo_nonneg hv32.le
      have hquad : 0 ≤ 7 + 44 * v - 8 * v ^ 2 + v ^ 3 := by
        have hfac : 7 + 44 * v - 8 * v ^ 2 + v ^ 3 = 7 + v * ((v - 4) ^ 2 + 28) := by ring
        rw [hfac]
        nlinarith [sq_nonneg (v - 4)]
      have hdecomp : 10 + 20 * v + 20 * v ^ 2 + (40 / 3) * v ^ 3 + (20 / 3) * v ^ 4 +
          (8 / 3) * v ^ 5 + (8 / 9) * v ^ 6 + (1 / 4) * v ^ 7 =
          (3 - 12 * w + 7 * w ^ 2 - 12 * w ^ 3 + 4 * w ^ 4) +
            ((7 + 44 * v - 8 * v ^ 2 + v ^ 3) +
              ((325 / 3) * v ^ 3 + v ^ 4 * tailCubic v)) := by
        dsimp only [tailCubic, v]; ring
      have h10 : 10 * taylor6Half v ^ 2 ≤ 10 * Real.exp w :=
        mul_le_mul_of_nonneg_left hsq_exp (by norm_num)
      linarith
  have hden1 : 0 < 1 + x ^ 4 / 4 := by positivity
  dsimp only [stdGaussD4]
  rw [abs_mul, abs_of_pos (Real.exp_pos _), le_div_iff₀ hden1]
  have hexp_eq : Real.exp (-x ^ 2 / 2) = (Real.exp w)⁻¹ := by
    rw [← Real.exp_neg]
    congr 1
    dsimp only [w, y]
    ring
  rw [hexp_eq]
  calc |x ^ 4 - 6 * x ^ 2 + 3| * (Real.exp w)⁻¹ * (1 + x ^ 4 / 4)
      = (|x ^ 4 - 6 * x ^ 2 + 3| * (1 + x ^ 4 / 4)) * (Real.exp w)⁻¹ := by ring
    _ ≤ (10 * Real.exp w) * (Real.exp w)⁻¹ :=
        mul_le_mul_of_nonneg_right habs_prod (inv_nonneg.mpr hexp_pos.le)
    _ = 10 := by field_simp [hexp_pos.ne']

private lemma midpoint_stdGaussD2_bound {t c : ℝ} (ht : 0 < t) (hc : t / 2 ≤ c) :
    |(∫ x in (c - t / 2)..(c + t / 2), stdGaussD2 x) - t * stdGaussD2 c| ≤
      (5 / 12) * t ^ 3 / (1 + (c - t / 2) ^ 4 / 4) := by
  let g : ℝ → ℝ := fun s ↦ stdGaussD2 (c + s) + stdGaussD2 (c - s) - 2 * stdGaussD2 c
  let gp : ℝ → ℝ := fun s ↦ (c + s) * (3 - (c + s) ^ 2) * Real.exp (-(c + s) ^ 2 / 2) -
      (c - s) * (3 - (c - s) ^ 2) * Real.exp (-(c - s) ^ 2 / 2)
  have hg_deriv : ∀ s : ℝ, HasDerivAt g (gp s) s := by
    intro s
    have hplus : HasDerivAt (fun y : ℝ ↦ stdGaussD2 (c + y))
        ((c + s) * (3 - (c + s) ^ 2) * Real.exp (-(c + s) ^ 2 / 2)) s := by
      convert (hasDerivAt_stdGaussD2 (c + s)).comp s ((hasDerivAt_id s).const_add c) using 1
      · ext y; rfl
      · ring
    have hminus : HasDerivAt (fun y : ℝ ↦ stdGaussD2 (c - y))
        (-((c - s) * (3 - (c - s) ^ 2) * Real.exp (-(c - s) ^ 2 / 2))) s := by
      convert (hasDerivAt_stdGaussD2 (c - s)).comp s ((hasDerivAt_id s).const_sub c) using 1
      · ext y; rfl
      · ring
    convert (hplus.add hminus).sub_const (2 * stdGaussD2 c) using 1
  have hgp_deriv : ∀ s : ℝ, HasDerivAt gp (stdGaussD4 (c + s) + stdGaussD4 (c - s)) s := by
    intro s
    have hplus : HasDerivAt (fun y : ℝ ↦ (c + y) * (3 - (c + y) ^ 2) * Real.exp (-(c + y) ^ 2 / 2))
        (stdGaussD4 (c + s)) s := by
      convert (hasDerivAt_stdGaussD3 (c + s)).comp s ((hasDerivAt_id s).const_add c) using 1
      · ext y; rfl
      · ring
    have hminus : HasDerivAt (fun y : ℝ ↦ (c - y) * (3 - (c - y) ^ 2) * Real.exp (-(c - y) ^ 2 / 2))
        (-stdGaussD4 (c - s)) s := by
      convert (hasDerivAt_stdGaussD3 (c - s)).comp s ((hasDerivAt_id s).const_sub c) using 1
      · ext y; rfl
      · ring
    convert hplus.sub hminus using 1
    ring
  have hM_bound : ∀ s ∈ Icc (0 : ℝ) (t / 2),
      |stdGaussD4 (c + s) + stdGaussD4 (c - s)| ≤ 20 / (1 + (c - t / 2) ^ 4 / 4) := by
    intro s hs
    have h0_le : 0 ≤ c - t / 2 := sub_nonneg.mpr hc
    have hle1 : (c - t / 2) ^ 4 ≤ (c + s) ^ 4 :=
      pow_le_pow_left₀ h0_le (by linarith [hs.1, ht]) 4
    have hle2 : (c - t / 2) ^ 4 ≤ (c - s) ^ 4 :=
      pow_le_pow_left₀ h0_le (by linarith [hs.2]) 4
    have hden : 0 < 1 + (c - t / 2) ^ 4 / 4 := by positivity
    have hb1 : |stdGaussD4 (c + s)| ≤ 10 / (1 + (c - t / 2) ^ 4 / 4) :=
      (abs_stdGaussD4_le _).trans (div_le_div_of_nonneg_left (by norm_num) hden (by linarith))
    have hb2 : |stdGaussD4 (c - s)| ≤ 10 / (1 + (c - t / 2) ^ 4 / 4) :=
      (abs_stdGaussD4_le _).trans (div_le_div_of_nonneg_left (by norm_num) hden (by linarith))
    calc |stdGaussD4 (c + s) + stdGaussD4 (c - s)|
        ≤ |stdGaussD4 (c + s)| + |stdGaussD4 (c - s)| := abs_add_le _ _
      _ ≤ 10 / (1 + (c - t / 2) ^ 4 / 4) + 10 / (1 + (c - t / 2) ^ 4 / 4) := add_le_add hb1 hb2
      _ = 20 / (1 + (c - t / 2) ^ 4 / 4) := by ring
  let M : ℝ := 20 / (1 + (c - t / 2) ^ 4 / 4)
  have hgp_bound : ∀ s ∈ Icc (0 : ℝ) (t / 2), |gp s| ≤ M * s := by
    intro s hs
    have hgp0 : gp 0 = 0 := by simp [gp]
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun x _ ↦ (hgp_deriv x).hasDerivWithinAt)
      (fun x (hx : x ∈ Icc (0 : ℝ) s) ↦ hM_bound x ⟨hx.1, hx.2.trans hs.2⟩) (convex_Icc 0 s)
      (left_mem_Icc.mpr hs.1) (right_mem_Icc.mpr hs.1)
    rw [hgp0, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, sub_zero, abs_of_nonneg hs.1] at hmv
    exact hmv
  have hgp_cont : Continuous gp :=
    continuous_iff_continuousAt.mpr fun s ↦ (hgp_deriv s).continuousAt
  have hg_bound : ∀ s ∈ Icc (0 : ℝ) (t / 2), |g s| ≤ M * s ^ 2 / 2 := by
    intro s hs
    have hg0 : g 0 = 0 := by simp [g]; ring
    have hftc_g : (∫ r in (0 : ℝ)..s, gp r) = g s := by
      have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun r _ ↦ hg_deriv r) (hgp_cont.intervalIntegrable 0 s)
      linarith
    have hlin_cont : Continuous (fun r : ℝ ↦ M * r) := by fun_prop
    have hmono1 : (∫ r in (0 : ℝ)..s, gp r) ≤ ∫ r in (0 : ℝ)..s, M * r :=
      intervalIntegral.integral_mono_on hs.1
        (hgp_cont.intervalIntegrable 0 s) (hlin_cont.intervalIntegrable 0 s)
        fun r hr ↦ (le_abs_self _).trans (hgp_bound r ⟨hr.1, hr.2.trans hs.2⟩)
    have hmono2 : (∫ r in (0 : ℝ)..s, -gp r) ≤ ∫ r in (0 : ℝ)..s, M * r :=
      intervalIntegral.integral_mono_on hs.1
        (hgp_cont.neg.intervalIntegrable 0 s) (hlin_cont.intervalIntegrable 0 s)
        fun r hr ↦ (neg_le_abs _).trans (hgp_bound r ⟨hr.1, hr.2.trans hs.2⟩)
    rw [intervalIntegral.integral_neg] at hmono2
    have hlin_int : (∫ r in (0 : ℝ)..s, M * r) = M * s ^ 2 / 2 := by
      have hid1 : (∫ r in (0 : ℝ)..s, r) = (s ^ 2 - 0 ^ 2) / 2 := by simp [integral_id]
      calc (∫ r in (0 : ℝ)..s, M * r) = M * ∫ r in (0 : ℝ)..s, r :=
            intervalIntegral.integral_const_mul M _
        _ = M * ((s ^ 2 - 0 ^ 2) / 2) := by rw [hid1]
        _ = M * s ^ 2 / 2 := by ring
    rw [← hftc_g, abs_le]
    constructor <;> linarith [hlin_int]
  have hint_split : (∫ x in (c - t / 2)..(c + t / 2), stdGaussD2 x) - t * stdGaussD2 c =
      ∫ s in (0 : ℝ)..(t / 2), g s := by
    have hcont : Continuous stdGaussD2 := by
      unfold stdGaussD2
      fun_prop
    have h1 : (∫ x in (c - t / 2)..c, stdGaussD2 x) =
        ∫ s in (0 : ℝ)..(t / 2), stdGaussD2 (c - s) := by
      simp [intervalIntegral.integral_comp_sub_left]
    have h2 : (∫ x in c..(c + t / 2), stdGaussD2 x) =
        ∫ s in (0 : ℝ)..(t / 2), stdGaussD2 (c + s) := by
      simp [intervalIntegral.integral_comp_add_left]
    have h3 : (∫ _s in (0 : ℝ)..(t / 2), 2 * stdGaussD2 c) = t * stdGaussD2 c := by
      simp [intervalIntegral.integral_const]
      ring
    have hadd : (∫ x in (c - t / 2)..c, stdGaussD2 x) +
        (∫ x in c..(c + t / 2), stdGaussD2 x) =
        ∫ x in (c - t / 2)..(c + t / 2), stdGaussD2 x :=
      intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable (c - t / 2) c) (hcont.intervalIntegrable c (c + t / 2))
    have hint_g : (∫ s in (0 : ℝ)..(t / 2), g s) =
        (∫ s in (0 : ℝ)..(t / 2), stdGaussD2 (c + s)) +
          (∫ s in (0 : ℝ)..(t / 2), stdGaussD2 (c - s)) -
          ∫ _s in (0 : ℝ)..(t / 2), 2 * stdGaussD2 c := by
      have hc1 : Continuous (fun s : ℝ ↦ stdGaussD2 (c + s)) := by fun_prop
      have hc2 : Continuous (fun s : ℝ ↦ stdGaussD2 (c - s)) := by fun_prop
      have hc3 : Continuous (fun _s : ℝ ↦ 2 * stdGaussD2 c) := continuous_const
      have hsub1 : (∫ s in (0 : ℝ)..(t / 2),
          (stdGaussD2 (c + s) + stdGaussD2 (c - s)) - 2 * stdGaussD2 c) =
          (∫ s in (0 : ℝ)..(t / 2), stdGaussD2 (c + s) + stdGaussD2 (c - s)) -
            ∫ _s in (0 : ℝ)..(t / 2), 2 * stdGaussD2 c :=
        intervalIntegral.integral_sub
          ((hc1.add hc2).intervalIntegrable 0 (t / 2)) (hc3.intervalIntegrable 0 (t / 2))
      have hadd1 : (∫ s in (0 : ℝ)..(t / 2), stdGaussD2 (c + s) + stdGaussD2 (c - s)) =
          (∫ s in (0 : ℝ)..(t / 2), stdGaussD2 (c + s)) +
            ∫ s in (0 : ℝ)..(t / 2), stdGaussD2 (c - s) :=
        intervalIntegral.integral_add
          (hc1.intervalIntegrable 0 (t / 2)) (hc2.intervalIntegrable 0 (t / 2))
      dsimp only [g]
      linarith
    linarith
  rw [hint_split]
  have hpoly_int : (∫ s in (0 : ℝ)..(t / 2), M * s ^ 2 / 2) = M * t ^ 3 / 48 := by
    have hsq : (∫ s in (0 : ℝ)..(t / 2), s ^ 2) = ((t / 2) ^ 3 - 0 ^ 3) / 3 := by
      simp [integral_pow]
      norm_num
    calc (∫ s in (0 : ℝ)..(t / 2), M * s ^ 2 / 2)
        = (M / 2) * ∫ s in (0 : ℝ)..(t / 2), s ^ 2 := by
            have hfn : (fun s : ℝ ↦ M * s ^ 2 / 2) = fun s : ℝ ↦ (M / 2) * s ^ 2 := by
              ext s; ring
            rw [hfn, intervalIntegral.integral_const_mul]
      _ = (M / 2) * (((t / 2) ^ 3 - 0 ^ 3) / 3) := by rw [hsq]
      _ = M * t ^ 3 / 48 := by ring
  have hg_cont : Continuous g := continuous_iff_continuousAt.mpr fun s ↦ (hg_deriv s).continuousAt
  have hquad_cont : Continuous (fun s : ℝ ↦ M * s ^ 2 / 2) := by fun_prop
  have hmono : (∫ s in (0 : ℝ)..(t / 2), g s) ≤ ∫ s in (0 : ℝ)..(t / 2), M * s ^ 2 / 2 := by
    refine intervalIntegral.integral_mono_on (by positivity)
      (hg_cont.intervalIntegrable 0 (t / 2)) (hquad_cont.intervalIntegrable 0 (t / 2))
      fun s hs ↦ (le_abs_self _).trans (hg_bound s hs)
  have hmono_neg : (∫ s in (0 : ℝ)..(t / 2), -g s) ≤
      ∫ s in (0 : ℝ)..(t / 2), M * s ^ 2 / 2 := by
    refine intervalIntegral.integral_mono_on (by positivity)
      (hg_cont.neg.intervalIntegrable 0 (t / 2)) (hquad_cont.intervalIntegrable 0 (t / 2))
      fun s hs ↦ (neg_le_abs _).trans (hg_bound s hs)
  rw [intervalIntegral.integral_neg] at hmono_neg
  have habs_le : |∫ s in (0 : ℝ)..(t / 2), g s| ≤ M * t ^ 3 / 48 := by
    rw [abs_le]
    constructor <;> linarith [hpoly_int]
  calc |∫ s in (0 : ℝ)..(t / 2), g s|
      ≤ M * t ^ 3 / 48 := habs_le
    _ = (5 / 12) * t ^ 3 / (1 + (c - t / 2) ^ 4 / 4) := by
          dsimp only [M]
          ring

private lemma inv_one_add_quartic_summable {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    Summable (fun k : ℕ ↦ 1 / (1 + ((k : ℝ) * t) ^ 4 / 4)) := by
  have htele : Summable (fun k : ℕ ↦
      (16 / t ^ 2) * (1 / ((k + 1 : ℕ) : ℝ) - 1 / ((k + 2 : ℕ) : ℝ))) := by
    refine Summable.mul_left _ ⟨1, ?_⟩
    rw [hasSum_iff_tendsto_nat_of_nonneg (fun k ↦ sub_nonneg.mpr
      (one_div_le_one_div_of_le (by positivity) (by push_cast; linarith)))]
    have hpart : ∀ n : ℕ,
        ∑ i ∈ Finset.range n, (1 / ((i + 1 : ℕ) : ℝ) - 1 / ((i + 2 : ℕ) : ℝ)) =
          1 - 1 / ((n + 1 : ℕ) : ℝ) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, ih]
        push_cast
        field_simp
        ring
    simp_rw [hpart]
    have htend0 : Tendsto (fun n : ℕ ↦ 1 / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
      push_cast
      exact tendsto_one_div_add_atTop_nhds_zero_nat
    simpa using tendsto_const_nhds.sub htend0
  refine Summable.of_nonneg_of_le (fun k ↦ ?_) (fun k ↦ ?_) htele
  · exact div_nonneg zero_le_one (by positivity)
  have hk1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have hk2 : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
  have hdiff : 1 / ((k + 1 : ℕ) : ℝ) - 1 / ((k + 2 : ℕ) : ℝ) =
      1 / (((k + 1 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ)) := by
    push_cast; field_simp [hk1.ne', hk2.ne']; ring
  rw [hdiff]
  have hden : 0 < 1 + ((k : ℝ) * t) ^ 4 / 4 := by positivity
  rw [div_le_iff₀ hden]
  have h1 : (((k + 1 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ)) * t ^ 2 ≤
      4 * (((k : ℝ) * t) ^ 4 + 1) := by
    rcases k with _ | k
    · push_cast
      nlinarith [sq_nonneg t]
    · push_cast
      let m : ℝ := (k : ℝ) + 1
      have hm1 : 1 ≤ m := by dsimp only [m]; linarith [Nat.cast_nonneg (α := ℝ) k]
      have hpoly : ((k : ℝ) + 1 + 1) * ((k : ℝ) + 1 + 2) ≤ 6 * m ^ 2 := by
        dsimp only [m]
        nlinarith
      have hmul := mul_le_mul_of_nonneg_right hpoly (sq_nonneg t)
      let x : ℝ := m * t
      have hx_id : 6 * m ^ 2 * t ^ 2 = 6 * x ^ 2 := by dsimp only [x]; ring
      have hx_rhs : 4 * ((m * t) ^ 4 + 1) = 4 * (x ^ 4 + 1) := rfl
      have hquart : 6 * x ^ 2 ≤ 4 * (x ^ 4 + 1) := by
        nlinarith [sq_nonneg (x ^ 2 - 1), sq_nonneg x]
      have hgoal_id : ((k : ℝ) + 1) * t = m * t := rfl
      linarith
  calc (1 : ℝ) = (16 / t ^ 2 * (1 / (((k + 1 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ)))) *
        (t ^ 2 * (((k + 1 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ)) / 16) := by
        field_simp [ht.ne', hk1.ne', hk2.ne']
    _ ≤ (16 / t ^ 2 * (1 / (((k + 1 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ)))) *
          (1 + ((k : ℝ) * t) ^ 4 / 4) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have h1' : (((k + 1 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ)) * t ^ 2 ≤
            4 * ((k : ℝ) * t) ^ 4 + 4 := by linarith
        have h16 : 16 * (1 + ((k : ℝ) * t) ^ 4 / 4) = 4 * ((k : ℝ) * t) ^ 4 + 16 := by ring
        have hcomm : t ^ 2 * (((k + 1 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ)) =
            (((k + 1 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ)) * t ^ 2 := by ring
        by_contra! hlt_contra
        have h16a : 16 * (1 + ((k : ℝ) * t) ^ 4 / 4) <
            t ^ 2 * (((k + 1 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ)) := by linarith
        linarith

private lemma inv_one_add_quartic_sum_le {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1 / 5) :
    ∑' k : ℕ, (1 / (1 + ((k : ℝ) * t) ^ 4 / 4)) ≤ 17 / (5 * t) := by
  have hsumm := inv_one_add_quartic_summable ht (by linarith)
  let N : ℕ := Nat.floor (1 / t) + 2
  have hN_ge2 : 2 ≤ N := by dsimp only [N]; omega
  have hN_le : (N : ℝ) ≤ 1 / t + 2 := by
    dsimp only [N]; push_cast
    linarith [Nat.floor_le (by positivity : 0 ≤ 1 / t)]
  have hN_gt : 1 / t + 1 < (N : ℝ) := by
    dsimp only [N]; push_cast
    linarith [Nat.lt_floor_add_one (1 / t)]
  rw [← hsumm.sum_add_tsum_nat_add N]
  have hhead : ∑ k ∈ Finset.range N, (1 / (1 + ((k : ℝ) * t) ^ 4 / 4)) ≤ (N : ℝ) := by
    calc ∑ k ∈ Finset.range N, (1 / (1 + ((k : ℝ) * t) ^ 4 / 4))
        ≤ ∑ _k ∈ Finset.range N, (1 : ℝ) := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            rw [div_le_one (by positivity)]
            linarith [show 0 ≤ ((k : ℝ) * t) ^ 4 / 4 by positivity]
      _ = (N : ℝ) := by simp
  have htail_bound : ∑' k : ℕ, (1 / (1 + (((k + N : ℕ) : ℝ) * t) ^ 4 / 4)) ≤ 2 / t := by
    have hsumm_shift := (summable_nat_add_iff N).mpr hsumm
    have htele_base : HasSum (fun k : ℕ ↦
        1 / ((k + N - 1 : ℕ) : ℝ) - 1 / ((k + N : ℕ) : ℝ)) (1 / ((N - 1 : ℕ) : ℝ)) := by
      rw [hasSum_iff_tendsto_nat_of_nonneg (fun k ↦ by
        have hm0 : (0 : ℝ) < ((k + N - 1 : ℕ) : ℝ) := by
          exact_mod_cast (by omega : 1 ≤ k + N - 1)
        have hm1 : (0 : ℝ) < ((k + N : ℕ) : ℝ) := by positivity
        have hm_le : ((k + N - 1 : ℕ) : ℝ) ≤ ((k + N : ℕ) : ℝ) := by
          exact_mod_cast (by omega : k + N - 1 ≤ k + N)
        exact sub_nonneg.mpr (one_div_le_one_div_of_le hm0 hm_le))]
      have hpart : ∀ n : ℕ,
          ∑ i ∈ Finset.range n, (1 / ((i + N - 1 : ℕ) : ℝ) - 1 / ((i + N : ℕ) : ℝ)) =
            1 / ((N - 1 : ℕ) : ℝ) - 1 / ((n + N - 1 : ℕ) : ℝ) := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
          rw [Finset.sum_range_succ, ih]
          have h1 : ((n + 1 + N - 1 : ℕ) : ℝ) = ((n + N : ℕ) : ℝ) := by congr 1; omega
          rw [h1]
          ring
      simp_rw [hpart]
      have htend0 : Tendsto (fun n : ℕ ↦ 1 / ((n + N - 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
        refine squeeze_zero (fun _ ↦ by positivity) (fun n ↦ ?_)
          tendsto_one_div_add_atTop_nhds_zero_nat
        exact one_div_le_one_div_of_le (by positivity)
          (by exact_mod_cast (by omega : n + 1 ≤ n + N - 1))
      simpa using tendsto_const_nhds.sub htend0
    have htele : Summable (fun k : ℕ ↦
        (2 / t ^ 2) * (1 / ((k + N - 1 : ℕ) : ℝ) - 1 / ((k + N : ℕ) : ℝ))) :=
      htele_base.summable.mul_left _
    have hle_tele : ∑' k : ℕ, (1 / (1 + (((k + N : ℕ) : ℝ) * t) ^ 4 / 4)) ≤
        ∑' k : ℕ, (2 / t ^ 2) * (1 / ((k + N - 1 : ℕ) : ℝ) - 1 / ((k + N : ℕ) : ℝ)) := by
      refine hsumm_shift.tsum_le_tsum (fun k ↦ ?_) htele
      have hm0_nat : 1 ≤ k + N - 1 := by omega
      have hm0 : (0 : ℝ) < ((k + N - 1 : ℕ) : ℝ) := by exact_mod_cast hm0_nat
      have hm1 : (0 : ℝ) < ((k + N : ℕ) : ℝ) := by positivity
      have hm_succ : ((k + N - 1 : ℕ) : ℝ) + 1 = ((k + N : ℕ) : ℝ) := by
        exact_mod_cast (by omega : k + N - 1 + 1 = k + N)
      have hdiff : 1 / ((k + N - 1 : ℕ) : ℝ) - 1 / ((k + N : ℕ) : ℝ) =
          1 / (((k + N - 1 : ℕ) : ℝ) * ((k + N : ℕ) : ℝ)) := by
        rw [← hm_succ]
        field_simp [hm0.ne']
        ring
      rw [hdiff]
      have hden1 : 0 < 1 + (((k + N : ℕ) : ℝ) * t) ^ 4 / 4 := by positivity
      rw [div_le_iff₀ hden1]
      have hm_le : ((k + N - 1 : ℕ) : ℝ) ≤ ((k + N : ℕ) : ℝ) := by
        exact_mod_cast (by omega : k + N - 1 ≤ k + N)
      have hquart : 2 * (((k + N : ℕ) : ℝ) * t) ^ 2 ≤
          4 * (1 + (((k + N : ℕ) : ℝ) * t) ^ 4 / 4) := by
        let y : ℝ := ((k + N : ℕ) : ℝ) * t
        change 2 * y ^ 2 ≤ 4 * (1 + y ^ 4 / 4)
        nlinarith [sq_nonneg (y ^ 2 - 1)]
      calc (1 : ℝ) = (2 / t ^ 2 * (1 / (((k + N - 1 : ℕ) : ℝ) * ((k + N : ℕ) : ℝ)))) *
            (t ^ 2 * (((k + N - 1 : ℕ) : ℝ) * ((k + N : ℕ) : ℝ)) / 2) := by
            field_simp [ht.ne', hm0.ne', hm1.ne']
        _ ≤ (2 / t ^ 2 * (1 / (((k + N - 1 : ℕ) : ℝ) * ((k + N : ℕ) : ℝ)))) *
              (1 + (((k + N : ℕ) : ℝ) * t) ^ 4 / 4) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have h1 : t ^ 2 * (((k + N - 1 : ℕ) : ℝ) * ((k + N : ℕ) : ℝ)) ≤
                (((k + N : ℕ) : ℝ) * t) ^ 2 := by
              calc t ^ 2 * (((k + N - 1 : ℕ) : ℝ) * ((k + N : ℕ) : ℝ))
                  ≤ t ^ 2 * (((k + N : ℕ) : ℝ) * ((k + N : ℕ) : ℝ)) :=
                    mul_le_mul_of_nonneg_left
                      (mul_le_mul_of_nonneg_right hm_le hm1.le) (by positivity)
                _ = (((k + N : ℕ) : ℝ) * t) ^ 2 := by ring
            linarith
    have htele_sum : ∑' k : ℕ, (2 / t ^ 2) *
        (1 / ((k + N - 1 : ℕ) : ℝ) - 1 / ((k + N : ℕ) : ℝ)) =
        (2 / t ^ 2) * (1 / ((N - 1 : ℕ) : ℝ)) := by
      rw [tsum_mul_left, htele_base.tsum_eq]
    have hNm1_pos : (0 : ℝ) < ((N - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ N - 1)
    have hNm1_eq : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by
      exact_mod_cast (by omega : N - 1 + 1 = N)
    have hN_inv : 1 / ((N - 1 : ℕ) : ℝ) < t := by
      rw [div_lt_iff₀ hNm1_pos]
      have hgt1 : 1 / t < ((N - 1 : ℕ) : ℝ) := by linarith
      have hgt2 := (div_lt_iff₀ ht).mp hgt1
      linarith
    calc ∑' k : ℕ, (1 / (1 + (((k + N : ℕ) : ℝ) * t) ^ 4 / 4))
        ≤ (2 / t ^ 2) * (1 / ((N - 1 : ℕ) : ℝ)) := hle_tele.trans htele_sum.le
      _ ≤ (2 / t ^ 2) * t := mul_le_mul_of_nonneg_left hN_inv.le (by positivity)
      _ = 2 / t := by field_simp [ht.ne']
  have h5_le_inv : 5 ≤ 1 / t := (le_div_iff₀ ht).mpr (by linarith)
  have hhead_le : ∑ k ∈ Finset.range N, (1 / (1 + ((k : ℝ) * t) ^ 4 / 4)) ≤ 1 / t + 2 :=
    hhead.trans hN_le
  have h1t : 1 / t + 2 + 2 / t = 3 * (1 / t) + 2 := by ring
  have h17 : 17 / (5 * t) = (17 / 5) * (1 / t) := by ring
  calc ∑ k ∈ Finset.range N, (1 / (1 + ((k : ℝ) * t) ^ 4 / 4)) +
        ∑' k : ℕ, (1 / (1 + (((k + N : ℕ) : ℝ) * t) ^ 4 / 4))
      ≤ (1 / t + 2) + 2 / t := add_le_add hhead_le htail_bound
    _ ≤ 17 / (5 * t) := by linarith

private lemma summable_stdGaussD2_shift {t d : ℝ} (ht : 0 < t) (hd : 0 < d) :
    Summable (fun k : ℕ ↦ stdGaussD2 ((k : ℝ) * t + d)) := by
  simpa [stdGaussD2, rayleighThetaSeriesOffsetDeriv2_def] using
    summable_rayleighThetaSeriesOffsetDeriv2 zero_lt_one ht hd

/-- Positivity of $\sum_{k=0}^\infty (x_k^2 - 1) e^{-x_k^2/2}$ with $x_k = k t + d$ in the
small-step regime $0 < t \le 1/5$ and $t \le d \le 1$, via midpoint Riemann integration of
$(-x e^{-x^2/2})' = (x^2 - 1) e^{-x^2/2}$. -/
theorem stdGaussD2_tsum_pos_of_small {t d : ℝ}
    (ht : 0 < t) (ht_small : t ≤ 1 / 5) (hd1 : t ≤ d) (hd2 : d ≤ 1) :
    0 < ∑' k : ℕ, (((k : ℝ) * t + d) ^ 2 - 1) *
      Real.exp (-((k : ℝ) * t + d) ^ 2 / 2) := by
  change 0 < ∑' k : ℕ, stdGaussD2 ((k : ℝ) * t + d)
  have hd_pos : 0 < d := lt_of_lt_of_le ht hd1
  have hsumm := summable_stdGaussD2_shift ht hd_pos
  let u : ℝ := d - t / 2
  have hu_ge : t / 2 ≤ u := by dsimp only [u]; linarith
  have hu_pos : 0 < u := by linarith
  have hu_lt1 : u < 1 := by dsimp only [u]; linarith
  have hcont : Continuous stdGaussD2 := by unfold stdGaussD2; fun_prop
  have hftc : ∀ n : ℕ,
      (∫ x in u..(u + (n : ℝ) * t), stdGaussD2 x) =
        u * Real.exp (-u ^ 2 / 2) -
          (u + (n : ℝ) * t) * Real.exp (-(u + (n : ℝ) * t) ^ 2 / 2) := by
    intro n
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ ↦ hasDerivAt_stdGaussD1 x)
      (hcont.intervalIntegrable u (u + (n : ℝ) * t))
    linarith
  have hsum_int : ∀ n : ℕ,
      ∑ k ∈ Finset.range n, (∫ x in (((k : ℝ) * t + d) - t / 2)..(((k : ℝ) * t + d) + t / 2),
        stdGaussD2 x) = ∫ x in u..(u + (n : ℝ) * t), stdGaussD2 x := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      have ha : (((n : ℝ) * t + d) - t / 2) = u + (n : ℝ) * t := by dsimp only [u]; ring
      have hb : (((n : ℝ) * t + d) + t / 2) = u + ((n + 1 : ℕ) : ℝ) * t := by
        dsimp only [u]; push_cast; ring
      rw [ha, hb]
      exact intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable u (u + (n : ℝ) * t))
        (hcont.intervalIntegrable (u + (n : ℝ) * t) (u + ((n + 1 : ℕ) : ℝ) * t))
  have hsumm_q : Summable (fun k : ℕ ↦ (5 / 12) * t ^ 3 / (1 + ((k : ℝ) * t) ^ 4 / 4)) := by
    simpa [div_eq_mul_inv] using
      (inv_one_add_quartic_summable ht (by linarith)).mul_left ((5 / 12) * t ^ 3)
  have hpart_bound : ∀ n : ℕ,
      (∫ x in u..(u + (n : ℝ) * t), stdGaussD2 x) - (17 / 12) * t ^ 2 ≤
        t * ∑ k ∈ Finset.range n, stdGaussD2 ((k : ℝ) * t + d) := by
    intro n
    have herr_sum : ∑ k ∈ Finset.range n,
        ((∫ x in (((k : ℝ) * t + d) - t / 2)..(((k : ℝ) * t + d) + t / 2), stdGaussD2 x) -
          t * stdGaussD2 ((k : ℝ) * t + d)) ≤ (17 / 12) * t ^ 2 := by
      have hterm : ∀ k ∈ Finset.range n,
          (∫ x in (((k : ℝ) * t + d) - t / 2)..(((k : ℝ) * t + d) + t / 2), stdGaussD2 x) -
            t * stdGaussD2 ((k : ℝ) * t + d) ≤
            (5 / 12) * t ^ 3 / (1 + ((k : ℝ) * t) ^ 4 / 4) := by
        intro k _
        have hc_ge : t / 2 ≤ (k : ℝ) * t + d := by
          have : 0 ≤ (k : ℝ) * t := by positivity
          linarith
        have hmb := midpoint_stdGaussD2_bound ht hc_ge
        have h0 : 0 ≤ (k : ℝ) * t := by positivity
        have hle : (k : ℝ) * t ≤ ((k : ℝ) * t + d) - t / 2 := by linarith
        have hpow : ((k : ℝ) * t) ^ 4 ≤ (((k : ℝ) * t + d) - t / 2) ^ 4 :=
          pow_le_pow_left₀ h0 hle 4
        have hden : 0 < 1 + ((k : ℝ) * t) ^ 4 / 4 := by positivity
        exact (le_abs_self _).trans (hmb.trans
          (div_le_div_of_nonneg_left (by positivity) hden (by linarith)))
      have h1 : ∑ k ∈ Finset.range n,
          ((∫ x in (((k : ℝ) * t + d) - t / 2)..(((k : ℝ) * t + d) + t / 2), stdGaussD2 x) -
            t * stdGaussD2 ((k : ℝ) * t + d)) ≤
          ∑ k ∈ Finset.range n, (5 / 12) * t ^ 3 / (1 + ((k : ℝ) * t) ^ 4 / 4) :=
        Finset.sum_le_sum hterm
      have h2 : ∑ k ∈ Finset.range n, (5 / 12) * t ^ 3 / (1 + ((k : ℝ) * t) ^ 4 / 4) ≤
          ∑' k : ℕ, (5 / 12) * t ^ 3 / (1 + ((k : ℝ) * t) ^ 4 / 4) :=
        hsumm_q.sum_le_tsum (Finset.range n) (fun k _ ↦ by positivity)
      have h3 : ∑' k : ℕ, (5 / 12) * t ^ 3 / (1 + ((k : ℝ) * t) ^ 4 / 4) ≤ (17 / 12) * t ^ 2 := by
        have hpull : ∑' k : ℕ, (5 / 12) * t ^ 3 / (1 + ((k : ℝ) * t) ^ 4 / 4) =
            ((5 / 12) * t ^ 3) * ∑' k : ℕ, (1 / (1 + ((k : ℝ) * t) ^ 4 / 4)) := by
          simp_rw [div_eq_mul_inv, one_mul]
          exact tsum_mul_left
        rw [hpull]
        have hsum_le := inv_one_add_quartic_sum_le ht ht_small
        calc ((5 / 12) * t ^ 3) * ∑' k : ℕ, (1 / (1 + ((k : ℝ) * t) ^ 4 / 4))
            ≤ ((5 / 12) * t ^ 3) * (17 / (5 * t)) :=
              mul_le_mul_of_nonneg_left hsum_le (by positivity)
          _ = (17 / 12) * t ^ 2 := by field_simp [ht.ne']
      exact h1.trans (h2.trans h3)
    rw [Finset.sum_sub_distrib, hsum_int, ← Finset.mul_sum] at herr_sum
    linarith
  have htend_rhs : Tendsto (fun n : ℕ ↦ t * ∑ k ∈ Finset.range n, stdGaussD2 ((k : ℝ) * t + d))
      atTop (𝓝 (t * ∑' k : ℕ, stdGaussD2 ((k : ℝ) * t + d))) :=
    (hsumm.hasSum.tendsto_sum_nat).const_mul t
  have htend_lhs : Tendsto
      (fun n : ℕ ↦ (∫ x in u..(u + (n : ℝ) * t), stdGaussD2 x) - (17 / 12) * t ^ 2)
      atTop (𝓝 (u * Real.exp (-u ^ 2 / 2) - (17 / 12) * t ^ 2)) := by
    simp_rw [hftc]
    have htail0 : Tendsto (fun n : ℕ ↦ (u + (n : ℝ) * t) * Real.exp (-(u + (n : ℝ) * t) ^ 2 / 2))
        atTop (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
      have hlim0 : Tendsto (fun n : ℕ ↦ (4 / t) * (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
        simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (4 / t)
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hlim0
      rw [Real.norm_of_nonneg (by positivity)]
      have hy_pos : 0 < u + (n : ℝ) * t := by positivity
      have hexp : 1 + (u + (n : ℝ) * t) ^ 2 / 2 ≤ Real.exp ((u + (n : ℝ) * t) ^ 2 / 2) := by
        simpa [add_comm] using Real.add_one_le_exp ((u + (n : ℝ) * t) ^ 2 / 2)
      have hexp_eq : Real.exp (-(u + (n : ℝ) * t) ^ 2 / 2) =
          (Real.exp ((u + (n : ℝ) * t) ^ 2 / 2))⁻¹ := by
        rw [← Real.exp_neg]; congr 1; ring
      rw [hexp_eq]
      have hnt : ((n : ℝ) + 1) * t ≤ 2 * (u + (n : ℝ) * t) := by
        have : 0 ≤ (n : ℝ) * t := by positivity
        linarith
      calc (u + (n : ℝ) * t) * (Real.exp ((u + (n : ℝ) * t) ^ 2 / 2))⁻¹
          ≤ (u + (n : ℝ) * t) / (1 + (u + (n : ℝ) * t) ^ 2 / 2) := by
            rw [div_eq_mul_inv]
            exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hexp) hy_pos.le
        _ ≤ 2 / (u + (n : ℝ) * t) := by
            rw [div_le_div_iff₀ (by positivity) hy_pos]
            nlinarith [sq_nonneg (u + (n : ℝ) * t - 1)]
        _ ≤ (4 / t) * (1 / ((n : ℝ) + 1)) := by
            rw [div_mul_div_comm, div_le_div_iff₀ hy_pos (by positivity)]
            linarith
    have h1 := tendsto_const_nhds (x := u * Real.exp (-u ^ 2 / 2)).sub htail0
    simpa using h1.sub tendsto_const_nhds
  have hlim_le : u * Real.exp (-u ^ 2 / 2) - (17 / 12) * t ^ 2 ≤
      t * ∑' k : ℕ, stdGaussD2 ((k : ℝ) * t + d) :=
    le_of_tendsto_of_tendsto htend_lhs htend_rhs (Eventually.of_forall hpart_bound)
  have hexp_u : (3 / 5 : ℝ) ≤ Real.exp (-u ^ 2 / 2) := by
    have h1 : Real.exp (u ^ 2 / 2) ≤ 5 / 3 := by
      have hu2 : u ^ 2 / 2 ≤ 1 / 2 := by nlinarith
      have hle : Real.exp (u ^ 2 / 2) ≤ Real.exp (1 / 2) := Real.exp_le_exp.mpr hu2
      have hsq : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by
        rw [← Real.exp_nat_mul]; norm_num
      have he1 : Real.exp 1 < 25 / 9 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      nlinarith [Real.exp_pos (1 / 2)]
    have hexp_eq : Real.exp (-u ^ 2 / 2) = (Real.exp (u ^ 2 / 2))⁻¹ := by
      rw [← Real.exp_neg]; congr 1; ring
    have hinv : (5 / 3 : ℝ)⁻¹ ≤ (Real.exp (u ^ 2 / 2))⁻¹ := inv_anti₀ (Real.exp_pos _) h1
    rw [hexp_eq]
    linarith [show ((5 / 3 : ℝ))⁻¹ = 3 / 5 by norm_num]
  have hu_term : (3 / 10) * t ≤ u * Real.exp (-u ^ 2 / 2) := by
    calc (3 / 10) * t = (t / 2) * (3 / 5) := by ring
      _ ≤ u * Real.exp (-u ^ 2 / 2) := mul_le_mul hu_ge hexp_u (by norm_num) hu_pos.le
  have hpos_prod : 0 < t * ∑' k : ℕ, stdGaussD2 ((k : ℝ) * t + d) := by
    nlinarith
  exact pos_of_mul_pos_right hpos_prod ht.le

end Papers.arxiv_2109_09474
