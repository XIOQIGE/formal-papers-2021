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

public import Mathlib.Analysis.Convex.Function
public import Papers.arxiv_2109_09474.RayleighDistribution

import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Convexity and Optimal Periodic Interval for Rayleigh TTE

Formalization of the convexity analysis and periodic optimizer for Rayleigh-distributed
time-to-event (TTE) from Section 3.3 of Vishnu Narayanan Moothedath, Jaya Prakash Champati, and
James Gross, *"Energy Efficient Sampling Policies for Edge Computing Feedback Systems"*
(`arXiv:2109.09474v1`).

## Main declarations

* `Papers.arxiv_2109_09474.rayleighPeriodicSeriesDeriv`,
  `Papers.arxiv_2109_09474.rayleighPeriodicSeriesDeriv2`: first and second derivatives of the
  centered Rayleigh series $\sum_{k=0}^\infty \exp(-k^2 t^2 / (2\sigma^2))$, with term-by-term
  differentiation (`hasDerivAt_rayleighPeriodicSeries`, `hasDerivAt_rayleighPeriodicSeriesDeriv`),
  dual Poisson series representations (`rayleighPeriodicSeriesDeriv_poisson`,
  `rayleighPeriodicSeriesDeriv2_poisson`), strict positivity of the second derivative on
  $(0, \infty)$ (`rayleighPeriodicSeriesDeriv2_pos`), and convexity
  (`strictConvexOn_rayleighPeriodicSeries`, `convexOn_rayleighPeriodicSeries`).
* `Papers.arxiv_2109_09474.rayleighWaitSeriesDeriv`,
  `Papers.arxiv_2109_09474.rayleighWaitSeriesDeriv2`: first and second derivatives of the
  wait-time series $t \sum_{k=0}^\infty \exp(-k^2 t^2 / (2\sigma^2))$, with differentiation
  (`hasDerivAt_mul_rayleighPeriodicSeries`, `hasDerivAt_rayleighWaitSeriesDeriv`), dual Poisson
  series (`rayleighWaitSeriesDeriv2_poisson`), strict positivity (`rayleighWaitSeriesDeriv2_pos`),
  and convexity (`strictConvexOn_mul_rayleighPeriodicSeries`,
  `convexOn_mul_rayleighPeriodicSeries`).
* `Papers.arxiv_2109_09474.rayleighPeriodicPenaltyDeriv`,
  `Papers.arxiv_2109_09474.rayleighPeriodicPenaltyDeriv2`,
  `Papers.arxiv_2109_09474.convexOn_rayleighPeriodicPenalty`,
  `Papers.arxiv_2109_09474.strictConvexOn_rayleighPeriodicPenalty`,
  `Papers.arxiv_2109_09474.convexOn_energyPenalty_rayleighMeasure`,
  `Papers.arxiv_2109_09474.strictConvexOn_energyPenalty_rayleighMeasure`: convexity and strict
  convexity of the periodic Rayleigh energy penalty on $(0, \infty)$.
* `Papers.arxiv_2109_09474.existsUnique_rayleighOptInterval`,
  `Papers.arxiv_2109_09474.rayleighOptInterval`,
  `Papers.arxiv_2109_09474.isMinOn_rayleighPeriodicPenalty`,
  `Papers.arxiv_2109_09474.strictMin_rayleighPeriodicPenalty`,
  `Papers.arxiv_2109_09474.energyPenalty_rayleighMeasure_periodic_ge`,
  `Papers.arxiv_2109_09474.systemEnergyPenalty_rayleighMeasure_periodic_ge`: existence,
  uniqueness, scale invariance, and strict global optimality of the periodic Rayleigh sampling
  interval $T_s^\# > 0$.

## Source correspondence

* Section 3.3 (`Lemma:ConvexityOfEs`): `rayleighPeriodicSeriesDeriv`,
  `rayleighPeriodicSeriesDeriv2`, `hasDerivAt_rayleighPeriodicSeries`,
  `hasDerivAt_rayleighPeriodicSeriesDeriv`, `rayleighPeriodicSeriesDeriv_poisson`,
  `rayleighPeriodicSeriesDeriv2_poisson`, `rayleighPeriodicSeriesDeriv2_pos_of_le`,
  `rayleighPeriodicSeriesDeriv2_pos_of_le_dual`, `rayleighPeriodicSeriesDeriv2_pos`,
  `strictConvexOn_rayleighPeriodicSeries`, `convexOn_rayleighPeriodicSeries`.
* Section 3.3 (`Lemma:ConvexityOfEw`): `rayleighWaitSeriesDeriv`, `rayleighWaitSeriesDeriv2`,
  `hasDerivAt_mul_rayleighPeriodicSeries`, `hasDerivAt_rayleighWaitSeriesDeriv`,
  `rayleighWaitSeriesDeriv2_poisson`, `rayleighWaitSeriesDeriv2_pos_of_sqrt_three_le`,
  `rayleighWaitSeriesDeriv2_pos_of_le`, `rayleighWaitSeriesDeriv2_pos_of_le_dual`,
  `rayleighWaitSeriesDeriv2_pos_of_le_dual'`, `rayleighWaitSeriesDeriv2_pos`,
  `strictConvexOn_mul_rayleighPeriodicSeries`, `convexOn_mul_rayleighPeriodicSeries`.
* Section 3.3 (`prop:convexity_rayleigh` and periodic optimizer $T_s^\#$):
  `rayleighPeriodicPenaltyDeriv`, `rayleighPeriodicPenaltyDeriv2`,
  `hasDerivAt_rayleighPeriodicPenalty`, `hasDerivAt_rayleighPeriodicPenaltyDeriv`,
  `rayleighPeriodicPenaltyDeriv2_nonneg`, `rayleighPeriodicPenaltyDeriv2_pos`,
  `convexOn_rayleighPeriodicPenalty`, `strictConvexOn_rayleighPeriodicPenalty`,
  `convexOn_energyPenalty_rayleighMeasure`, `strictConvexOn_energyPenalty_rayleighMeasure`,
  `existsUnique_rayleighOptInterval`, `rayleighOptInterval`,
  `isMinOn_rayleighPeriodicPenalty`, `strictMin_rayleighPeriodicPenalty`,
  `energyPenalty_rayleighMeasure_periodic_ge`, `systemEnergyPenalty_rayleighMeasure_periodic_ge`.

## Formalization Notes

* Section 3.3 (`Lemma:ConvexityOfEs` proof, unnumbered dual second-derivative display at
  `03_OptimumSampling.tex:189-190` of `arXiv:2109.09474v1`): propagating the $k = 0$ factor-of-$2$
  dual second derivative as $2\sqrt{2\pi}\,\sigma / t^3$ and indexes the dual sum from $k = 0$,
  whereas the exact second derivative of the corrected one-sided Poisson identity
  (`rayleighPeriodicSeries_poisson_succ`) has leading term $\sqrt{2\pi}\,\sigma / t^3$ and sums
  over positive dual indices $m = k + 1 \ge 1$ (`rayleighPeriodicSeriesDeriv2_poisson`). All
  convexity conclusions (`Lemma:ConvexityOfEs`, `Lemma:ConvexityOfEw`, `prop:convexity_rayleigh`)
  hold strictly on $(0, \infty)$.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set Topology

namespace Papers.arxiv_2109_09474

/-! ### Direct and Dual Derivatives of `rayleighPeriodicSeries` -/

/-- First derivative series $-\sum_{k=0}^\infty \frac{k^2 t}{\sigma^2} \exp(-k^2 t^2 / (2\sigma^2))$
of `rayleighPeriodicSeries σ` with respect to $t$. -/
noncomputable def rayleighPeriodicSeriesDeriv (σ t : ℝ) : ℝ :=
  ∑' k : ℕ, -((k : ℝ) ^ 2 * t / σ ^ 2) * Real.exp (-((k : ℝ) ^ 2 * t ^ 2) / (2 * σ ^ 2))

/-- Definitional expansion of `rayleighPeriodicSeriesDeriv`. -/
theorem rayleighPeriodicSeriesDeriv_def (σ t : ℝ) :
    rayleighPeriodicSeriesDeriv σ t =
      ∑' k : ℕ, -((k : ℝ) ^ 2 * t / σ ^ 2) * Real.exp (-((k : ℝ) ^ 2 * t ^ 2) / (2 * σ ^ 2)) :=
  rfl

/-- Second derivative series
$\sum_{k=0}^\infty \frac{k^2}{\sigma^4}(k^2 t^2 - \sigma^2) \exp(-k^2 t^2 / (2\sigma^2))$
of `rayleighPeriodicSeries σ` with respect to $t$. -/
noncomputable def rayleighPeriodicSeriesDeriv2 (σ t : ℝ) : ℝ :=
  ∑' k : ℕ, ((k : ℝ) ^ 2 / σ ^ 4) * ((k : ℝ) ^ 2 * t ^ 2 - σ ^ 2) *
    Real.exp (-((k : ℝ) ^ 2 * t ^ 2) / (2 * σ ^ 2))

/-- Definitional expansion of `rayleighPeriodicSeriesDeriv2`. -/
theorem rayleighPeriodicSeriesDeriv2_def (σ t : ℝ) :
    rayleighPeriodicSeriesDeriv2 σ t =
      ∑' k : ℕ, ((k : ℝ) ^ 2 / σ ^ 4) * ((k : ℝ) ^ 2 * t ^ 2 - σ ^ 2) *
        Real.exp (-((k : ℝ) ^ 2 * t ^ 2) / (2 * σ ^ 2)) :=
  rfl

private noncomputable def rayleighTerm (σ : ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  Real.exp (-((k : ℝ) ^ 2 * t ^ 2) / (2 * σ ^ 2))

private noncomputable def rayleighTermDeriv (σ : ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  -((k : ℝ) ^ 2 * t / σ ^ 2) * Real.exp (-((k : ℝ) ^ 2 * t ^ 2) / (2 * σ ^ 2))

private noncomputable def rayleighTermDeriv2 (σ : ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  ((k : ℝ) ^ 2 / σ ^ 4) * ((k : ℝ) ^ 2 * t ^ 2 - σ ^ 2) *
    Real.exp (-((k : ℝ) ^ 2 * t ^ 2) / (2 * σ ^ 2))

private lemma hasDerivAt_rayleighTerm (σ : ℝ) (k : ℕ) (t : ℝ) :
    HasDerivAt (rayleighTerm σ k) (rayleighTermDeriv σ k t) t := by
  have hfn : rayleighTerm σ k =
      fun y : ℝ ↦ Real.exp (-((k : ℝ) ^ 2 / (2 * σ ^ 2)) * y ^ 2) := by
    ext y
    dsimp only [rayleighTerm]
    congr 1
    ring
  rw [hfn]
  have hpow : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * t) t := by
    simpa using hasDerivAt_pow 2 t
  have hexp := (hpow.const_mul (-((k : ℝ) ^ 2 / (2 * σ ^ 2)))).exp
  refine hexp.congr_deriv ?_
  dsimp only [rayleighTermDeriv]
  rw [mul_comm]
  congr 1
  · ring
  · congr 1
    ring

private lemma hasDerivAt_rayleighTermDeriv {σ : ℝ} (hσ : 0 < σ) (k : ℕ) (t : ℝ) :
    HasDerivAt (rayleighTermDeriv σ k) (rayleighTermDeriv2 σ k t) t := by
  have hfn : rayleighTermDeriv σ k =
      fun y : ℝ ↦ (-((k : ℝ) ^ 2 / σ ^ 2) * y) * rayleighTerm σ k y := by
    ext y
    dsimp only [rayleighTermDeriv, rayleighTerm]
    ring
  rw [hfn]
  have hlin : HasDerivAt (fun y : ℝ ↦ -((k : ℝ) ^ 2 / σ ^ 2) * y)
      (-((k : ℝ) ^ 2 / σ ^ 2)) t := by
    simpa using (hasDerivAt_id t).const_mul (-((k : ℝ) ^ 2 / σ ^ 2))
  have hprod := hlin.mul (hasDerivAt_rayleighTerm σ k t)
  convert hprod using 1
  dsimp only [rayleighTerm, rayleighTermDeriv, rayleighTermDeriv2]
  have hσ_ne : σ ≠ 0 := hσ.ne'
  field_simp
  ring

private lemma exp_rayleighTerm_le_of_le {σ a y : ℝ} (hσ : 0 < σ) (ha : 0 < a) (hay : a ≤ y)
    (k : ℕ) :
    Real.exp (-((k : ℝ) ^ 2 * y ^ 2) / (2 * σ ^ 2)) ≤
      Real.exp (-((k : ℝ) ^ 2 * a ^ 2) / (2 * σ ^ 2)) := by
  refine Real.exp_le_exp.mpr ?_
  have hden : 0 < 2 * σ ^ 2 := by positivity
  refine div_le_div_of_nonneg_right (neg_le_neg ?_) hden.le
  have hsq : a ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ ha.le hay 2
  exact mul_le_mul_of_nonneg_left hsq (sq_nonneg _)

private lemma norm_rayleighTermDeriv_le {σ a b y : ℝ} (hσ : 0 < σ) (ha : 0 < a)
    (hay : a ≤ y) (hyb : y ≤ b) (k : ℕ) :
    ‖rayleighTermDeriv σ k y‖ ≤
      (b / σ ^ 2) * ((k : ℝ) ^ 2 * Real.exp (-((k : ℝ) ^ 2 * a ^ 2) / (2 * σ ^ 2))) := by
  have hy_pos : 0 < y := lt_of_lt_of_le ha hay
  have hb_pos : 0 < b := lt_of_lt_of_le hy_pos hyb
  have hexp := exp_rayleighTerm_le_of_le hσ ha hay k
  rw [Real.norm_eq_abs]
  dsimp only [rayleighTermDeriv]
  rw [abs_mul, abs_neg, abs_of_nonneg (by positivity), abs_of_pos (Real.exp_pos _)]
  have h1 : (k : ℝ) ^ 2 * y / σ ^ 2 ≤ (k : ℝ) ^ 2 * b / σ ^ 2 := by
    gcongr
  calc ((k : ℝ) ^ 2 * y / σ ^ 2) * Real.exp (-((k : ℝ) ^ 2 * y ^ 2) / (2 * σ ^ 2))
      ≤ ((k : ℝ) ^ 2 * b / σ ^ 2) * Real.exp (-((k : ℝ) ^ 2 * a ^ 2) / (2 * σ ^ 2)) :=
        mul_le_mul h1 hexp (Real.exp_pos _).le (by positivity)
    _ = (b / σ ^ 2) * ((k : ℝ) ^ 2 * Real.exp (-((k : ℝ) ^ 2 * a ^ 2) / (2 * σ ^ 2))) := by
        ring

private lemma norm_rayleighTermDeriv2_le {σ a b y : ℝ} (hσ : 0 < σ) (ha : 0 < a)
    (hay : a ≤ y) (hyb : y ≤ b) (k : ℕ) :
    ‖rayleighTermDeriv2 σ k y‖ ≤
      (b ^ 2 / σ ^ 4) * ((k : ℝ) ^ 4 * Real.exp (-((k : ℝ) ^ 2 * a ^ 2) / (2 * σ ^ 2))) +
        (1 / σ ^ 2) * ((k : ℝ) ^ 2 * Real.exp (-((k : ℝ) ^ 2 * a ^ 2) / (2 * σ ^ 2))) := by
  have hy_pos : 0 < y := lt_of_lt_of_le ha hay
  have hb_pos : 0 < b := lt_of_lt_of_le hy_pos hyb
  have hexp := exp_rayleighTerm_le_of_le hσ ha hay k
  rw [Real.norm_eq_abs]
  dsimp only [rayleighTermDeriv2]
  rw [abs_mul, abs_mul, abs_of_nonneg (by positivity), abs_of_pos (Real.exp_pos _)]
  have habs : |(k : ℝ) ^ 2 * y ^ 2 - σ ^ 2| ≤ (k : ℝ) ^ 2 * b ^ 2 + σ ^ 2 := by
    calc |(k : ℝ) ^ 2 * y ^ 2 - σ ^ 2|
        ≤ |(k : ℝ) ^ 2 * y ^ 2| + |σ ^ 2| := abs_sub _ _
      _ = (k : ℝ) ^ 2 * y ^ 2 + σ ^ 2 := by
          rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
      _ ≤ (k : ℝ) ^ 2 * b ^ 2 + σ ^ 2 := by
          have hy2 : y ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ hy_pos.le hyb 2
          gcongr
  have h1 : ((k : ℝ) ^ 2 / σ ^ 4) * |(k : ℝ) ^ 2 * y ^ 2 - σ ^ 2| ≤
      ((k : ℝ) ^ 2 / σ ^ 4) * ((k : ℝ) ^ 2 * b ^ 2 + σ ^ 2) := by
    gcongr
  have h2 := mul_le_mul h1 hexp (Real.exp_pos _).le (by positivity)
  have hσ_ne : σ ≠ 0 := hσ.ne'
  have hid : ((k : ℝ) ^ 2 / σ ^ 4) * ((k : ℝ) ^ 2 * b ^ 2 + σ ^ 2) *
      Real.exp (-((k : ℝ) ^ 2 * a ^ 2) / (2 * σ ^ 2)) =
      (b ^ 2 / σ ^ 4) * ((k : ℝ) ^ 4 * Real.exp (-((k : ℝ) ^ 2 * a ^ 2) / (2 * σ ^ 2))) +
        (1 / σ ^ 2) * ((k : ℝ) ^ 2 * Real.exp (-((k : ℝ) ^ 2 * a ^ 2) / (2 * σ ^ 2))) := by
    field_simp
  linarith

/-- Summability of the first derivative series `rayleighPeriodicSeriesDeriv σ t` for $\sigma > 0$
and $t > 0$. -/
theorem summable_rayleighPeriodicSeriesDeriv {σ t : ℝ} (hσ : 0 < σ) (ht : 0 < t) :
    Summable (fun k : ℕ ↦
      -((k : ℝ) ^ 2 * t / σ ^ 2) * Real.exp (-((k : ℝ) ^ 2 * t ^ 2) / (2 * σ ^ 2))) := by
  have hdom : Summable (fun k : ℕ ↦
      (t / σ ^ 2) * ((k : ℝ) ^ 2 * Real.exp (-((k : ℝ) ^ 2 * t ^ 2) / (2 * σ ^ 2)))) :=
    (summable_pow_mul_rayleighPeriodicSeries hσ ht 2).mul_left (t / σ ^ 2)
  refine Summable.of_norm_bounded hdom fun k ↦ ?_
  have hk_eq : -((k : ℝ) ^ 2 * t / σ ^ 2) * Real.exp (-((k : ℝ) ^ 2 * t ^ 2) / (2 * σ ^ 2)) =
      -((t / σ ^ 2) * ((k : ℝ) ^ 2 * Real.exp (-((k : ℝ) ^ 2 * t ^ 2) / (2 * σ ^ 2)))) := by
    ring
  rw [hk_eq, norm_neg, Real.norm_of_nonneg (by positivity)]

/-- Summability of the second derivative series `rayleighPeriodicSeriesDeriv2 σ t` for $\sigma > 0$
and $t > 0$. -/
theorem summable_rayleighPeriodicSeriesDeriv2 {σ t : ℝ} (hσ : 0 < σ) (ht : 0 < t) :
    Summable (fun k : ℕ ↦
      ((k : ℝ) ^ 2 / σ ^ 4) * ((k : ℝ) ^ 2 * t ^ 2 - σ ^ 2) *
        Real.exp (-((k : ℝ) ^ 2 * t ^ 2) / (2 * σ ^ 2))) := by
  have hdom : Summable (fun k : ℕ ↦
      (t ^ 2 / σ ^ 4) * ((k : ℝ) ^ 4 * Real.exp (-((k : ℝ) ^ 2 * t ^ 2) / (2 * σ ^ 2))) +
        (1 / σ ^ 2) * ((k : ℝ) ^ 2 * Real.exp (-((k : ℝ) ^ 2 * t ^ 2) / (2 * σ ^ 2)))) :=
    ((summable_pow_mul_rayleighPeriodicSeries hσ ht 4).mul_left (t ^ 2 / σ ^ 4)).add
      ((summable_pow_mul_rayleighPeriodicSeries hσ ht 2).mul_left (1 / σ ^ 2))
  exact Summable.of_norm_bounded hdom fun k ↦ norm_rayleighTermDeriv2_le hσ ht le_rfl le_rfl k

/-- Term-by-term first derivative of `rayleighPeriodicSeries σ` at $t > 0$ for $\sigma > 0$. -/
theorem hasDerivAt_rayleighPeriodicSeries {σ t : ℝ} (hσ : 0 < σ) (ht : 0 < t) :
    HasDerivAt (rayleighPeriodicSeries σ) (rayleighPeriodicSeriesDeriv σ t) t := by
  let a : ℝ := t / 2
  let b : ℝ := t + 1
  have ha : 0 < a := by positivity
  have hu : Summable (fun k : ℕ ↦
      (b / σ ^ 2) * ((k : ℝ) ^ 2 * Real.exp (-((k : ℝ) ^ 2 * a ^ 2) / (2 * σ ^ 2)))) :=
    (summable_pow_mul_rayleighPeriodicSeries hσ ha 2).mul_left (b / σ ^ 2)
  have ht_mem : t ∈ Ioo a b := ⟨by dsimp [a]; linarith, by dsimp [b]; linarith⟩
  have hderiv := hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo
    (fun k y _ ↦ hasDerivAt_rayleighTerm σ k y)
    (fun k y hy ↦ norm_rayleighTermDeriv_le hσ ha hy.1.le hy.2.le k)
    ht_mem (summable_rayleighPeriodicSeries hσ ht) ht_mem
  have hfn : rayleighPeriodicSeries σ = fun y : ℝ ↦ ∑' k : ℕ, rayleighTerm σ k y := by
    ext y
    exact rayleighPeriodicSeries_def σ y
  rw [hfn, rayleighPeriodicSeriesDeriv_def]
  exact hderiv

/-- Term-by-term second derivative of `rayleighPeriodicSeries σ` at $t > 0$ for $\sigma > 0$. -/
theorem hasDerivAt_rayleighPeriodicSeriesDeriv {σ t : ℝ} (hσ : 0 < σ) (ht : 0 < t) :
    HasDerivAt (rayleighPeriodicSeriesDeriv σ) (rayleighPeriodicSeriesDeriv2 σ t) t := by
  let a : ℝ := t / 2
  let b : ℝ := t + 1
  have ha : 0 < a := by positivity
  have hu : Summable (fun k : ℕ ↦
      (b ^ 2 / σ ^ 4) * ((k : ℝ) ^ 4 * Real.exp (-((k : ℝ) ^ 2 * a ^ 2) / (2 * σ ^ 2))) +
        (1 / σ ^ 2) * ((k : ℝ) ^ 2 * Real.exp (-((k : ℝ) ^ 2 * a ^ 2) / (2 * σ ^ 2)))) :=
    ((summable_pow_mul_rayleighPeriodicSeries hσ ha 4).mul_left (b ^ 2 / σ ^ 4)).add
      ((summable_pow_mul_rayleighPeriodicSeries hσ ha 2).mul_left (1 / σ ^ 2))
  have ht_mem : t ∈ Ioo a b := ⟨by dsimp [a]; linarith, by dsimp [b]; linarith⟩
  have hderiv := hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo
    (fun k y _ ↦ hasDerivAt_rayleighTermDeriv hσ k y)
    (fun k y hy ↦ norm_rayleighTermDeriv2_le hσ ha hy.1.le hy.2.le k)
    ht_mem (summable_rayleighPeriodicSeriesDeriv hσ ht) ht_mem
  have hfn : rayleighPeriodicSeriesDeriv σ = fun y : ℝ ↦ ∑' k : ℕ, rayleighTermDeriv σ k y := by
    ext y
    exact rayleighPeriodicSeriesDeriv_def σ y
  rw [hfn, rayleighPeriodicSeriesDeriv2_def]
  exact hderiv

private noncomputable def dualCoeff (σ : ℝ) (k : ℕ) : ℝ :=
  2 * Real.pi ^ 2 * ((k + 1 : ℕ) : ℝ) ^ 2 * σ ^ 2

private noncomputable def dualTerm (σ : ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  t⁻¹ * Real.exp (-(dualCoeff σ k / t ^ 2))

private noncomputable def dualTermDeriv (σ : ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  ((2 * dualCoeff σ k - t ^ 2) / t ^ 4) * Real.exp (-(dualCoeff σ k / t ^ 2))

private noncomputable def dualTermDeriv2 (σ : ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  ((2 * t ^ 4 - 10 * dualCoeff σ k * t ^ 2 + 4 * dualCoeff σ k ^ 2) / t ^ 7) *
    Real.exp (-(dualCoeff σ k / t ^ 2))

private lemma summable_dualCoeff_pow {σ b : ℝ} (hσ : 0 < σ) (hb : 0 < b) (m : ℕ) :
    Summable (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) ^ m * Real.exp (-(dualCoeff σ k / b ^ 2))) := by
  let tb : ℝ := 2 * Real.pi * σ ^ 2 / b
  have htb : 0 < tb := by positivity
  have hs := (summable_nat_add_iff 1).2 (summable_pow_mul_rayleighPeriodicSeries hσ htb m)
  refine hs.congr fun k ↦ ?_
  dsimp only [dualCoeff, tb]
  congr 2
  have hσ_ne : σ ≠ 0 := hσ.ne'
  have hb_ne : b ≠ 0 := hb.ne'
  field_simp

private lemma hasDerivAt_dualExp (σ : ℝ) (k : ℕ) {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (fun y : ℝ ↦ Real.exp (-(dualCoeff σ k / y ^ 2)))
      (Real.exp (-(dualCoeff σ k / t ^ 2)) * (2 * dualCoeff σ k / t ^ 3)) t := by
  have hexp_arg : HasDerivAt (fun y : ℝ ↦ -(dualCoeff σ k / y ^ 2))
      (2 * dualCoeff σ k / t ^ 3) t := by
    have hinv := (hasDerivAt_pow 2 t).inv (pow_ne_zero 2 ht)
    have hmul := hinv.const_mul (-dualCoeff σ k)
    convert hmul using 1
    · ext y
      simp only [Pi.inv_apply]
      ring
    · field_simp
      ring
  exact hexp_arg.exp

private lemma hasDerivAt_dualTerm (σ : ℝ) (k : ℕ) {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (dualTerm σ k) (dualTermDeriv σ k t) t := by
  have hprod := (hasDerivAt_inv ht).mul (hasDerivAt_dualExp σ k ht)
  have hfn : dualTerm σ k =
      (fun y : ℝ ↦ y⁻¹) * (fun y : ℝ ↦ Real.exp (-(dualCoeff σ k / y ^ 2))) := rfl
  rw [hfn]
  refine hprod.congr_deriv ?_
  dsimp only [dualTermDeriv]
  field_simp
  ring

private lemma hasDerivAt_dualTermDeriv (σ : ℝ) (k : ℕ) {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (dualTermDeriv σ k) (dualTermDeriv2 σ k t) t := by
  have hrat := ((hasDerivAt_const t (2 * dualCoeff σ k)).sub (hasDerivAt_pow 2 t)).div
    (hasDerivAt_pow 4 t) (pow_ne_zero 4 ht)
  have hprod := hrat.mul (hasDerivAt_dualExp σ k ht)
  have hfn : dualTermDeriv σ k =
      (((fun y : ℝ ↦ 2 * dualCoeff σ k) - (fun y : ℝ ↦ y ^ 2)) / (fun y : ℝ ↦ y ^ 4)) *
        (fun y : ℝ ↦ Real.exp (-(dualCoeff σ k / y ^ 2))) := rfl
  rw [hfn]
  refine hprod.congr_deriv ?_
  dsimp only [dualTermDeriv2, Pi.sub_apply, Pi.div_apply]
  field_simp
  ring

private lemma exp_dualCoeff_le_of_le (σ : ℝ) {a y b : ℝ} (ha : 0 < a) (hay : a ≤ y)
    (hyb : y ≤ b) (k : ℕ) :
    Real.exp (-(dualCoeff σ k / y ^ 2)) ≤ Real.exp (-(dualCoeff σ k / b ^ 2)) := by
  have hy_pos : 0 < y := lt_of_lt_of_le ha hay
  have hb_pos : 0 < b := lt_of_lt_of_le hy_pos hyb
  refine Real.exp_le_exp.mpr (neg_le_neg ?_)
  have hc : 0 ≤ dualCoeff σ k := by dsimp [dualCoeff]; positivity
  have hsq : y ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ hy_pos.le hyb 2
  exact div_le_div_of_nonneg_left hc (by positivity) hsq

private lemma norm_dualTermDeriv_le {σ a b y : ℝ} (ha : 0 < a) (hay : a ≤ y) (hyb : y ≤ b)
    (k : ℕ) :
    ‖dualTermDeriv σ k y‖ ≤
      (4 * Real.pi ^ 2 * σ ^ 2 / a ^ 4) *
          (((k + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-(dualCoeff σ k / b ^ 2))) +
        (b ^ 2 / a ^ 4) *
          (((k + 1 : ℕ) : ℝ) ^ 0 * Real.exp (-(dualCoeff σ k / b ^ 2))) := by
  have hy_pos : 0 < y := lt_of_lt_of_le ha hay
  have hb_pos : 0 < b := lt_of_lt_of_le hy_pos hyb
  have hexp := exp_dualCoeff_le_of_le σ ha hay hyb k
  rw [Real.norm_eq_abs]
  dsimp only [dualTermDeriv]
  simp only [abs_mul, abs_div, abs_of_pos (pow_pos hy_pos 4), abs_of_pos (Real.exp_pos _)]
  have hc : 0 ≤ dualCoeff σ k := by dsimp [dualCoeff]; positivity
  have habs : |2 * dualCoeff σ k - y ^ 2| ≤ 2 * dualCoeff σ k + b ^ 2 := by
    calc |2 * dualCoeff σ k - y ^ 2|
        ≤ |2 * dualCoeff σ k| + |y ^ 2| := abs_sub _ _
      _ = 2 * dualCoeff σ k + y ^ 2 := by
          rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
      _ ≤ 2 * dualCoeff σ k + b ^ 2 := by
          have hy2 : y ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ hy_pos.le hyb 2
          linarith
  have hden : a ^ 4 ≤ y ^ 4 := pow_le_pow_left₀ ha.le hay 4
  have hrat : |2 * dualCoeff σ k - y ^ 2| / y ^ 4 ≤ (2 * dualCoeff σ k + b ^ 2) / a ^ 4 :=
    div_le_div₀ (by positivity) habs (by positivity) hden
  have hmul := mul_le_mul hrat hexp (Real.exp_pos _).le (by positivity)
  have ha_ne : a ≠ 0 := ha.ne'
  have hid : (2 * dualCoeff σ k + b ^ 2) / a ^ 4 * Real.exp (-(dualCoeff σ k / b ^ 2)) =
      (4 * Real.pi ^ 2 * σ ^ 2 / a ^ 4) *
          (((k + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-(dualCoeff σ k / b ^ 2))) +
        (b ^ 2 / a ^ 4) *
          (((k + 1 : ℕ) : ℝ) ^ 0 * Real.exp (-(dualCoeff σ k / b ^ 2))) := by
    dsimp only [dualCoeff]
    field_simp
    ring
  linarith

private lemma norm_dualTermDeriv2_le {σ a b y : ℝ} (ha : 0 < a) (hay : a ≤ y) (hyb : y ≤ b)
    (k : ℕ) :
    ‖dualTermDeriv2 σ k y‖ ≤
      (2 * b ^ 4 / a ^ 7) *
          (((k + 1 : ℕ) : ℝ) ^ 0 * Real.exp (-(dualCoeff σ k / b ^ 2))) +
        (20 * Real.pi ^ 2 * σ ^ 2 * b ^ 2 / a ^ 7) *
          (((k + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-(dualCoeff σ k / b ^ 2))) +
        (16 * Real.pi ^ 4 * σ ^ 4 / a ^ 7) *
          (((k + 1 : ℕ) : ℝ) ^ 4 * Real.exp (-(dualCoeff σ k / b ^ 2))) := by
  have hy_pos : 0 < y := lt_of_lt_of_le ha hay
  have hb_pos : 0 < b := lt_of_lt_of_le hy_pos hyb
  have hexp := exp_dualCoeff_le_of_le σ ha hay hyb k
  rw [Real.norm_eq_abs]
  dsimp only [dualTermDeriv2]
  simp only [abs_mul, abs_div, abs_of_pos (pow_pos hy_pos 7), abs_of_pos (Real.exp_pos _)]
  have hc : 0 ≤ dualCoeff σ k := by dsimp [dualCoeff]; positivity
  have habs : |2 * y ^ 4 - 10 * dualCoeff σ k * y ^ 2 + 4 * dualCoeff σ k ^ 2| ≤
      2 * b ^ 4 + 10 * dualCoeff σ k * b ^ 2 + 4 * dualCoeff σ k ^ 2 := by
    calc |2 * y ^ 4 - 10 * dualCoeff σ k * y ^ 2 + 4 * dualCoeff σ k ^ 2|
        ≤ |2 * y ^ 4 - 10 * dualCoeff σ k * y ^ 2| + |4 * dualCoeff σ k ^ 2| := abs_add_le _ _
      _ ≤ (|2 * y ^ 4| + |10 * dualCoeff σ k * y ^ 2|) + |4 * dualCoeff σ k ^ 2| := by
          gcongr
          exact abs_sub _ _
      _ = 2 * y ^ 4 + 10 * dualCoeff σ k * y ^ 2 + 4 * dualCoeff σ k ^ 2 := by
          rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity),
            abs_of_nonneg (by positivity)]
      _ ≤ 2 * b ^ 4 + 10 * dualCoeff σ k * b ^ 2 + 4 * dualCoeff σ k ^ 2 := by
          have hy2 : y ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ hy_pos.le hyb 2
          have hy4 : y ^ 4 ≤ b ^ 4 := pow_le_pow_left₀ hy_pos.le hyb 4
          gcongr
  have hden : a ^ 7 ≤ y ^ 7 := pow_le_pow_left₀ ha.le hay 7
  have hrat : |2 * y ^ 4 - 10 * dualCoeff σ k * y ^ 2 + 4 * dualCoeff σ k ^ 2| / y ^ 7 ≤
      (2 * b ^ 4 + 10 * dualCoeff σ k * b ^ 2 + 4 * dualCoeff σ k ^ 2) / a ^ 7 :=
    div_le_div₀ (by positivity) habs (by positivity) hden
  have hmul := mul_le_mul hrat hexp (Real.exp_pos _).le (by positivity)
  have ha_ne : a ≠ 0 := ha.ne'
  have hid : (2 * b ^ 4 + 10 * dualCoeff σ k * b ^ 2 + 4 * dualCoeff σ k ^ 2) / a ^ 7 *
      Real.exp (-(dualCoeff σ k / b ^ 2)) =
      (2 * b ^ 4 / a ^ 7) *
          (((k + 1 : ℕ) : ℝ) ^ 0 * Real.exp (-(dualCoeff σ k / b ^ 2))) +
        (20 * Real.pi ^ 2 * σ ^ 2 * b ^ 2 / a ^ 7) *
          (((k + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-(dualCoeff σ k / b ^ 2))) +
        (16 * Real.pi ^ 4 * σ ^ 4 / a ^ 7) *
          (((k + 1 : ℕ) : ℝ) ^ 4 * Real.exp (-(dualCoeff σ k / b ^ 2))) := by
    dsimp only [dualCoeff]
    field_simp
    ring
  linarith

private lemma summable_dualTerm {σ t : ℝ} (hσ : 0 < σ) (ht : 0 < t) :
    Summable (fun k : ℕ ↦ dualTerm σ k t) := by
  have hdom : Summable (fun k : ℕ ↦
      t⁻¹ * (((k + 1 : ℕ) : ℝ) ^ 0 * Real.exp (-(dualCoeff σ k / t ^ 2)))) :=
    (summable_dualCoeff_pow hσ ht 0).mul_left t⁻¹
  refine hdom.congr fun k ↦ ?_
  dsimp only [dualTerm]
  simp

private lemma summable_dualTermDeriv {σ t : ℝ} (hσ : 0 < σ) (ht : 0 < t) :
    Summable (fun k : ℕ ↦ dualTermDeriv σ k t) := by
  have hdom : Summable (fun k : ℕ ↦
      (4 * Real.pi ^ 2 * σ ^ 2 / t ^ 4) *
          (((k + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-(dualCoeff σ k / t ^ 2))) +
        (t ^ 2 / t ^ 4) *
          (((k + 1 : ℕ) : ℝ) ^ 0 * Real.exp (-(dualCoeff σ k / t ^ 2)))) :=
    ((summable_dualCoeff_pow hσ ht 2).mul_left _).add
      ((summable_dualCoeff_pow hσ ht 0).mul_left _)
  exact Summable.of_norm_bounded hdom fun k ↦ norm_dualTermDeriv_le ht le_rfl le_rfl k

private lemma hasDerivAt_tsum_dualTerm {σ t : ℝ} (hσ : 0 < σ) (ht : 0 < t) :
    HasDerivAt (fun y : ℝ ↦ ∑' k : ℕ, dualTerm σ k y) (∑' k : ℕ, dualTermDeriv σ k t) t := by
  let a : ℝ := t / 2
  let b : ℝ := t + 1
  have ha : 0 < a := by positivity
  have hu : Summable (fun k : ℕ ↦
      (4 * Real.pi ^ 2 * σ ^ 2 / a ^ 4) *
          (((k + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-(dualCoeff σ k / b ^ 2))) +
        (b ^ 2 / a ^ 4) *
          (((k + 1 : ℕ) : ℝ) ^ 0 * Real.exp (-(dualCoeff σ k / b ^ 2)))) :=
    ((summable_dualCoeff_pow hσ (by positivity) 2).mul_left _).add
      ((summable_dualCoeff_pow hσ (by positivity) 0).mul_left _)
  have ht_mem : t ∈ Ioo a b := ⟨by dsimp [a]; linarith, by dsimp [b]; linarith⟩
  exact hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo
    (fun k y hy ↦ hasDerivAt_dualTerm σ k (ha.trans hy.1).ne')
    (fun k y hy ↦ norm_dualTermDeriv_le ha hy.1.le hy.2.le k)
    ht_mem (summable_dualTerm hσ ht) ht_mem

private lemma hasDerivAt_tsum_dualTermDeriv {σ t : ℝ} (hσ : 0 < σ) (ht : 0 < t) :
    HasDerivAt (fun y : ℝ ↦ ∑' k : ℕ, dualTermDeriv σ k y)
      (∑' k : ℕ, dualTermDeriv2 σ k t) t := by
  let a : ℝ := t / 2
  let b : ℝ := t + 1
  have ha : 0 < a := by positivity
  have hu : Summable (fun k : ℕ ↦
      (2 * b ^ 4 / a ^ 7) *
          (((k + 1 : ℕ) : ℝ) ^ 0 * Real.exp (-(dualCoeff σ k / b ^ 2))) +
        (20 * Real.pi ^ 2 * σ ^ 2 * b ^ 2 / a ^ 7) *
          (((k + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-(dualCoeff σ k / b ^ 2))) +
        (16 * Real.pi ^ 4 * σ ^ 4 / a ^ 7) *
          (((k + 1 : ℕ) : ℝ) ^ 4 * Real.exp (-(dualCoeff σ k / b ^ 2)))) :=
    (((summable_dualCoeff_pow hσ (by positivity) 0).mul_left _).add
      ((summable_dualCoeff_pow hσ (by positivity) 2).mul_left _)).add
      ((summable_dualCoeff_pow hσ (by positivity) 4).mul_left _)
  have ht_mem : t ∈ Ioo a b := ⟨by dsimp [a]; linarith, by dsimp [b]; linarith⟩
  exact hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo
    (fun k y hy ↦ hasDerivAt_dualTermDeriv σ k (ha.trans hy.1).ne')
    (fun k y hy ↦ norm_dualTermDeriv2_le ha hy.1.le hy.2.le k)
    ht_mem (summable_dualTermDeriv hσ ht) ht_mem

private lemma rayleighPeriodicSeries_eq_dual {σ t : ℝ} (hσ : 0 < σ) (ht : 0 < t) :
    rayleighPeriodicSeries σ t =
      1 / 2 + Real.sqrt (Real.pi / 2) * σ * t⁻¹ +
        Real.sqrt (2 * Real.pi) * σ * ∑' k : ℕ, dualTerm σ k t := by
  rw [rayleighPeriodicSeries_poisson_succ hσ ht]
  have hsum : (∑' k : ℕ,
      Real.exp (-(((k + 1 : ℕ) : ℝ) ^ 2 * (2 * Real.pi * σ ^ 2 / t) ^ 2) / (2 * σ ^ 2))) =
      t * ∑' k : ℕ, dualTerm σ k t := by
    rw [← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    dsimp only [dualTerm, dualCoeff]
    have ht_ne : t ≠ 0 := ht.ne'
    have hσ_ne : σ ≠ 0 := hσ.ne'
    rw [← mul_assoc, mul_inv_cancel₀ ht_ne, one_mul]
    congr 1
    field_simp
  rw [hsum]
  have ht_ne : t ≠ 0 := ht.ne'
  field_simp

private lemma tsum_dualTermDeriv_eq (σ t : ℝ) :
    (∑' k : ℕ, dualTermDeriv σ k t) =
      (1 / t ^ 4) * ∑' k : ℕ,
        (4 * Real.pi ^ 2 * ((k + 1 : ℕ) : ℝ) ^ 2 * σ ^ 2 - t ^ 2) *
          Real.exp (-(2 * Real.pi ^ 2 * ((k + 1 : ℕ) : ℝ) ^ 2 * σ ^ 2 / t ^ 2)) := by
  rw [← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  dsimp only [dualTermDeriv, dualCoeff]
  ring

/-- Dual Poisson summation formula for `rayleighPeriodicSeriesDeriv σ t` on $\sigma > 0, t > 0$.
-/
theorem rayleighPeriodicSeriesDeriv_poisson {σ t : ℝ} (hσ : 0 < σ) (ht : 0 < t) :
    rayleighPeriodicSeriesDeriv σ t =
      -(Real.sqrt (Real.pi / 2) * (σ / t ^ 2)) +
        (Real.sqrt (2 * Real.pi) * σ / t ^ 4) *
          ∑' k : ℕ,
            (4 * Real.pi ^ 2 * ((k + 1 : ℕ) : ℝ) ^ 2 * σ ^ 2 - t ^ 2) *
              Real.exp (-(2 * Real.pi ^ 2 * ((k + 1 : ℕ) : ℝ) ^ 2 * σ ^ 2 / t ^ 2)) := by
  let g : ℝ → ℝ := fun y ↦ 1 / 2 + Real.sqrt (Real.pi / 2) * σ * y⁻¹ +
    Real.sqrt (2 * Real.pi) * σ * ∑' k : ℕ, dualTerm σ k y
  have hev : rayleighPeriodicSeries σ =ᶠ[𝓝 t] g :=
    eventuallyEq_of_mem (Ioi_mem_nhds ht) fun y hy ↦ rayleighPeriodicSeries_eq_dual hσ hy
  have hg_deriv : HasDerivAt g
      (-(Real.sqrt (Real.pi / 2) * σ) * (t ^ 2)⁻¹ +
        Real.sqrt (2 * Real.pi) * σ * ∑' k : ℕ, dualTermDeriv σ k t) t := by
    have h1 := ((hasDerivAt_inv ht.ne').const_mul (Real.sqrt (Real.pi / 2) * σ)).const_add (1 / 2)
    have h2 := (hasDerivAt_tsum_dualTerm hσ ht).const_mul (Real.sqrt (2 * Real.pi) * σ)
    convert h1.add h2 using 1
    ring
  have h_eq := ((hasDerivAt_rayleighPeriodicSeries hσ ht).congr_of_eventuallyEq hev.symm).unique
    hg_deriv
  rw [h_eq, tsum_dualTermDeriv_eq]
  ring

private lemma two_mul_sqrt_pi_div_two :
    2 * Real.sqrt (Real.pi / 2) = Real.sqrt (2 * Real.pi) := by
  have h4 : 2 * Real.pi = 2 ^ 2 * (Real.pi / 2) := by ring
  rw [h4, Real.sqrt_mul (sq_nonneg 2), Real.sqrt_sq zero_le_two]

/-- Dual Poisson summation formula for `rayleighPeriodicSeriesDeriv2 σ t` on $\sigma > 0, t > 0$:
$$\mathrm{rayleighPeriodicSeriesDeriv2}\,\sigma\,t = \sqrt{2\pi}\,\frac{\sigma}{t^3} +
\frac{2\sqrt{2\pi}\,\sigma}{t^7} \sum_{m=1}^{\infty}
\left(t^4 - 10\pi^2 m^2 \sigma^2 t^2 + 8\pi^4 m^4 \sigma^4\right)
\exp\!\left(-\frac{2\pi^2 m^2 \sigma^2}{t^2}\right).$$ -/
theorem rayleighPeriodicSeriesDeriv2_poisson {σ t : ℝ} (hσ : 0 < σ) (ht : 0 < t) :
    rayleighPeriodicSeriesDeriv2 σ t =
      Real.sqrt (2 * Real.pi) * (σ / t ^ 3) +
        (2 * Real.sqrt (2 * Real.pi) * σ / t ^ 7) *
          ∑' k : ℕ,
            (t ^ 4 - 10 * Real.pi ^ 2 * ((k + 1 : ℕ) : ℝ) ^ 2 * σ ^ 2 * t ^ 2 +
              8 * Real.pi ^ 4 * ((k + 1 : ℕ) : ℝ) ^ 4 * σ ^ 4) *
              Real.exp (-(2 * Real.pi ^ 2 * ((k + 1 : ℕ) : ℝ) ^ 2 * σ ^ 2 / t ^ 2)) := by
  let g' : ℝ → ℝ := fun y ↦ -(Real.sqrt (Real.pi / 2) * σ) * (y ^ 2)⁻¹ +
    Real.sqrt (2 * Real.pi) * σ * ∑' k : ℕ, dualTermDeriv σ k y
  have hev : rayleighPeriodicSeriesDeriv σ =ᶠ[𝓝 t] g' := by
    refine eventuallyEq_of_mem (Ioi_mem_nhds ht) fun y hy ↦ ?_
    rw [rayleighPeriodicSeriesDeriv_poisson hσ hy]
    dsimp only [g']
    rw [tsum_dualTermDeriv_eq]
    ring
  have hg'_deriv : HasDerivAt g'
      (Real.sqrt (2 * Real.pi) * (σ / t ^ 3) +
        Real.sqrt (2 * Real.pi) * σ * ∑' k : ℕ, dualTermDeriv2 σ k t) t := by
    have hinv := (hasDerivAt_pow 2 t).inv (pow_ne_zero 2 ht.ne')
    have h1 := hinv.const_mul (-(Real.sqrt (Real.pi / 2) * σ))
    have h2 := (hasDerivAt_tsum_dualTermDeriv hσ ht).const_mul (Real.sqrt (2 * Real.pi) * σ)
    convert h1.add h2 using 1
    congr 1
    have ht_ne : t ≠ 0 := ht.ne'
    symm
    calc -(Real.sqrt (Real.pi / 2) * σ) * (-((2 : ℕ) * t ^ (2 - 1)) / (t ^ 2) ^ 2)
        = (2 * Real.sqrt (Real.pi / 2)) * (σ / t ^ 3) := by
            field_simp
            ring
      _ = Real.sqrt (2 * Real.pi) * (σ / t ^ 3) := by rw [two_mul_sqrt_pi_div_two]
  have h_eq := ((hasDerivAt_rayleighPeriodicSeriesDeriv hσ ht).congr_of_eventuallyEq
    hev.symm).unique hg'_deriv
  rw [h_eq]
  have hsum : (∑' k : ℕ, dualTermDeriv2 σ k t) =
      (2 / t ^ 7) * ∑' k : ℕ,
        (t ^ 4 - 10 * Real.pi ^ 2 * ((k + 1 : ℕ) : ℝ) ^ 2 * σ ^ 2 * t ^ 2 +
          8 * Real.pi ^ 4 * ((k + 1 : ℕ) : ℝ) ^ 4 * σ ^ 4) *
          Real.exp (-(2 * Real.pi ^ 2 * ((k + 1 : ℕ) : ℝ) ^ 2 * σ ^ 2 / t ^ 2)) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    dsimp only [dualTermDeriv2, dualCoeff]
    ring
  rw [hsum]
  ring

/-- Strict positivity of `rayleighPeriodicSeriesDeriv2 σ t` for $t \ge \sigma > 0$ from the direct
series. -/
theorem rayleighPeriodicSeriesDeriv2_pos_of_le {σ t : ℝ} (hσ : 0 < σ) (hle : σ ≤ t) :
    0 < rayleighPeriodicSeriesDeriv2 σ t := by
  have ht : 0 < t := lt_of_lt_of_le hσ hle
  rw [rayleighPeriodicSeriesDeriv2_def]
  refine (summable_rayleighPeriodicSeriesDeriv2 hσ ht).tsum_pos (fun k ↦ ?_) 2 ?_
  · rcases k with _ | k
    · simp
    · have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.succ_pos k
      have hsq : σ ^ 2 ≤ ((k + 1 : ℕ) : ℝ) ^ 2 * t ^ 2 := by
        have h1 : σ ^ 2 ≤ t ^ 2 := by nlinarith
        have h2 : 1 ≤ ((k + 1 : ℕ) : ℝ) ^ 2 := by nlinarith
        nlinarith
      have hfac : 0 ≤ ((k + 1 : ℕ) : ℝ) ^ 2 * t ^ 2 - σ ^ 2 := sub_nonneg.mpr hsq
      positivity
  · have h2 : (((2 : ℕ) : ℝ) ^ 2 * t ^ 2 - σ ^ 2) = 4 * t ^ 2 - σ ^ 2 := by norm_num
    have hpos_fac : 0 < 4 * t ^ 2 - σ ^ 2 := by nlinarith
    rw [h2]
    positivity

/-- Strict positivity of `rayleighPeriodicSeriesDeriv2 σ t` for $0 < t \le 2.9\,\sigma$ from the
dual Poisson series. -/
theorem rayleighPeriodicSeriesDeriv2_pos_of_le_dual {σ t : ℝ} (hσ : 0 < σ) (ht : 0 < t)
    (hle : t ≤ 2.9 * σ) :
    0 < rayleighPeriodicSeriesDeriv2 σ t := by
  rw [rayleighPeriodicSeriesDeriv2_poisson hσ ht]
  have hlead : 0 < Real.sqrt (2 * Real.pi) * (σ / t ^ 3) := by positivity
  have hpref : 0 ≤ 2 * Real.sqrt (2 * Real.pi) * σ / t ^ 7 := by positivity
  have htsum : 0 ≤ ∑' k : ℕ,
      (t ^ 4 - 10 * Real.pi ^ 2 * ((k + 1 : ℕ) : ℝ) ^ 2 * σ ^ 2 * t ^ 2 +
        8 * Real.pi ^ 4 * ((k + 1 : ℕ) : ℝ) ^ 4 * σ ^ 4) *
        Real.exp (-(2 * Real.pi ^ 2 * ((k + 1 : ℕ) : ℝ) ^ 2 * σ ^ 2 / t ^ 2)) := by
    refine tsum_nonneg fun k ↦ ?_
    refine mul_nonneg ?_ (Real.exp_pos _).le
    let u : ℝ := t ^ 2
    let v : ℝ := Real.pi ^ 2 * ((k + 1 : ℕ) : ℝ) ^ 2 * σ ^ 2
    have hv_nonneg : 0 ≤ v := by positivity
    have hpi : (3.1415 : ℝ) ^ 2 ≤ Real.pi ^ 2 := by nlinarith [Real.pi_gt_d4]
    have hm : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) ^ 2 := by
      have h1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
      nlinarith
    have hpim : (3.1415 : ℝ) ^ 2 ≤ Real.pi ^ 2 * ((k + 1 : ℕ) : ℝ) ^ 2 := by nlinarith
    have hv_lb : (3.1415 : ℝ) ^ 2 * σ ^ 2 ≤ v := by
      dsimp only [v]
      exact mul_le_mul_of_nonneg_right hpim (sq_nonneg σ)
    have hu_ub : u ≤ (2.9 : ℝ) ^ 2 * σ ^ 2 := by
      dsimp only [u]
      nlinarith
    have huv : u ≤ (87 / 100 : ℝ) * v := by
      have hnum : (2.9 : ℝ) ^ 2 * σ ^ 2 ≤ (87 / 100 : ℝ) * ((3.1415 : ℝ) ^ 2 * σ ^ 2) := by
        nlinarith [sq_nonneg σ]
      linarith
    have hpoly : 0 ≤ u ^ 2 - 10 * v * u + 8 * v ^ 2 := by
      have hid : u ^ 2 - 10 * v * u + 8 * v ^ 2 = (5 * v - u) ^ 2 - 17 * v ^ 2 := by ring
      have h5vu : (413 / 100 : ℝ) * v ≤ 5 * v - u := by linarith
      have hsq : ((413 / 100 : ℝ) * v) ^ 2 ≤ (5 * v - u) ^ 2 := by nlinarith
      rw [hid]
      nlinarith
    convert hpoly using 1
    dsimp only [u, v]
    ring
  linarith [mul_nonneg hpref htsum]

/-- Strict positivity of `rayleighPeriodicSeriesDeriv2 σ t` for all $\sigma > 0$ and $t > 0$. -/
theorem rayleighPeriodicSeriesDeriv2_pos {σ t : ℝ} (hσ : 0 < σ) (ht : 0 < t) :
    0 < rayleighPeriodicSeriesDeriv2 σ t := by
  rcases le_or_gt t (2.9 * σ) with hle | hgt
  · exact rayleighPeriodicSeriesDeriv2_pos_of_le_dual hσ ht hle
  · exact rayleighPeriodicSeriesDeriv2_pos_of_le hσ (by linarith)

/-- Strict convexity of `rayleighPeriodicSeries σ` on $(0, \infty)$ for $\sigma > 0$. -/
theorem strictConvexOn_rayleighPeriodicSeries {σ : ℝ} (hσ : 0 < σ) :
    StrictConvexOn ℝ (Set.Ioi (0 : ℝ)) (rayleighPeriodicSeries σ) := by
  refine strictConvexOn_of_deriv2_pos (convex_Ioi 0) ?_ ?_
  · exact fun t ht ↦ (hasDerivAt_rayleighPeriodicSeries hσ ht).continuousAt.continuousWithinAt
  · rw [interior_Ioi]
    intro t ht
    have hderiv_eq : EqOn (deriv (rayleighPeriodicSeries σ))
        (rayleighPeriodicSeriesDeriv σ) (Ioi 0) :=
      deriv_eqOn isOpen_Ioi fun x hx ↦
        (hasDerivAt_rayleighPeriodicSeries hσ hx).hasDerivWithinAt
    have hderiv2 : HasDerivWithinAt (deriv (rayleighPeriodicSeries σ))
        (rayleighPeriodicSeriesDeriv2 σ t) (Ioi 0) t :=
      (hasDerivAt_rayleighPeriodicSeriesDeriv hσ ht).hasDerivWithinAt.congr
        (fun x hx ↦ hderiv_eq hx) (hderiv_eq ht)
    change 0 < deriv (deriv (rayleighPeriodicSeries σ)) t
    rw [(hderiv2.hasDerivAt (Ioi_mem_nhds ht)).deriv]
    exact rayleighPeriodicSeriesDeriv2_pos hσ ht

/-- Convexity of `rayleighPeriodicSeries σ` on $(0, \infty)$ for $\sigma > 0$. -/
theorem convexOn_rayleighPeriodicSeries {σ : ℝ} (hσ : 0 < σ) :
    ConvexOn ℝ (Set.Ioi (0 : ℝ)) (rayleighPeriodicSeries σ) :=
  (strictConvexOn_rayleighPeriodicSeries hσ).convexOn

/-! ### Derivatives and Convexity of the Periodic Wait Series -/

/-- First derivative $\frac{\mathrm{d}}{\mathrm{d}t}(t\,\mathrm{rayleighPeriodicSeries}\,\sigma\,t)$
with respect to $t$. -/
noncomputable def rayleighWaitSeriesDeriv (σ t : ℝ) : ℝ :=
  rayleighPeriodicSeries σ t + t * rayleighPeriodicSeriesDeriv σ t

/-- Definitional expansion of `rayleighWaitSeriesDeriv`. -/
theorem rayleighWaitSeriesDeriv_def (σ t : ℝ) :
    rayleighWaitSeriesDeriv σ t =
      rayleighPeriodicSeries σ t + t * rayleighPeriodicSeriesDeriv σ t :=
  rfl

/-- Second derivative series
$\sum_{k=0}^\infty \frac{k^2 t}{\sigma^4}(k^2 t^2 - 3\sigma^2) \exp(-k^2 t^2 / (2\sigma^2))$
of $t \mapsto t\,\mathrm{rayleighPeriodicSeries}\,\sigma\,t$ with respect to $t$. -/
noncomputable def rayleighWaitSeriesDeriv2 (σ t : ℝ) : ℝ :=
  ∑' k : ℕ, ((k : ℝ) ^ 2 * t / σ ^ 4) * ((k : ℝ) ^ 2 * t ^ 2 - 3 * σ ^ 2) *
    Real.exp (-((k : ℝ) ^ 2 * t ^ 2) / (2 * σ ^ 2))

/-- Definitional expansion of `rayleighWaitSeriesDeriv2`. -/
theorem rayleighWaitSeriesDeriv2_def (σ t : ℝ) :
    rayleighWaitSeriesDeriv2 σ t =
      ∑' k : ℕ, ((k : ℝ) ^ 2 * t / σ ^ 4) * ((k : ℝ) ^ 2 * t ^ 2 - 3 * σ ^ 2) *
        Real.exp (-((k : ℝ) ^ 2 * t ^ 2) / (2 * σ ^ 2)) :=
  rfl

/-- Identity relating `rayleighWaitSeriesDeriv2 σ t` to `rayleighPeriodicSeriesDeriv` and
`rayleighPeriodicSeriesDeriv2` for $\sigma > 0, t > 0$. -/
theorem rayleighWaitSeriesDeriv2_eq {σ t : ℝ} (hσ : 0 < σ) (ht : 0 < t) :
    rayleighWaitSeriesDeriv2 σ t =
      2 * rayleighPeriodicSeriesDeriv σ t + t * rayleighPeriodicSeriesDeriv2 σ t := by
  have hs1 := (summable_rayleighPeriodicSeriesDeriv hσ ht).mul_left 2
  have hs2 := (summable_rayleighPeriodicSeriesDeriv2 hσ ht).mul_left t
  rw [rayleighPeriodicSeriesDeriv_def, rayleighPeriodicSeriesDeriv2_def,
    ← tsum_mul_left, ← tsum_mul_left, ← hs1.tsum_add hs2, rayleighWaitSeriesDeriv2_def]
  refine tsum_congr fun k ↦ ?_
  have hσ_ne : σ ≠ 0 := hσ.ne'
  field_simp
  ring

/-- Summability of the second derivative series `rayleighWaitSeriesDeriv2 σ t` for $\sigma > 0$ and
$t > 0$. -/
theorem summable_rayleighWaitSeriesDeriv2 {σ t : ℝ} (hσ : 0 < σ) (ht : 0 < t) :
    Summable (fun k : ℕ ↦
      ((k : ℝ) ^ 2 * t / σ ^ 4) * ((k : ℝ) ^ 2 * t ^ 2 - 3 * σ ^ 2) *
        Real.exp (-((k : ℝ) ^ 2 * t ^ 2) / (2 * σ ^ 2))) := by
  have hs1 := (summable_rayleighPeriodicSeriesDeriv hσ ht).mul_left 2
  have hs2 := (summable_rayleighPeriodicSeriesDeriv2 hσ ht).mul_left t
  refine (hs1.add hs2).congr fun k ↦ ?_
  have hσ_ne : σ ≠ 0 := hσ.ne'
  field_simp
  ring

/-- First derivative of $t \mapsto t\,\mathrm{rayleighPeriodicSeries}\,\sigma\,t$ at $t > 0$ for
$\sigma > 0$. -/
theorem hasDerivAt_mul_rayleighPeriodicSeries {σ t : ℝ} (hσ : 0 < σ) (ht : 0 < t) :
    HasDerivAt (fun y : ℝ ↦ y * rayleighPeriodicSeries σ y) (rayleighWaitSeriesDeriv σ t) t := by
  have h := (hasDerivAt_id t).mul (hasDerivAt_rayleighPeriodicSeries hσ ht)
  have hfn : (fun y : ℝ ↦ y * rayleighPeriodicSeries σ y) = id * rayleighPeriodicSeries σ := rfl
  rw [hfn]
  convert h using 1
  simp [rayleighWaitSeriesDeriv_def]

/-- Second derivative of $t \mapsto t\,\mathrm{rayleighPeriodicSeries}\,\sigma\,t$ at $t > 0$ for
$\sigma > 0$. -/
theorem hasDerivAt_rayleighWaitSeriesDeriv {σ t : ℝ} (hσ : 0 < σ) (ht : 0 < t) :
    HasDerivAt (rayleighWaitSeriesDeriv σ) (rayleighWaitSeriesDeriv2 σ t) t := by
  have hfn : rayleighWaitSeriesDeriv σ =
      rayleighPeriodicSeries σ + id * rayleighPeriodicSeriesDeriv σ := by
    ext y
    exact rayleighWaitSeriesDeriv_def σ y
  rw [hfn]
  have h := (hasDerivAt_rayleighPeriodicSeries hσ ht).add
    ((hasDerivAt_id t).mul (hasDerivAt_rayleighPeriodicSeriesDeriv hσ ht))
  convert h using 1
  rw [rayleighWaitSeriesDeriv2_eq hσ ht]
  simp only [id_eq, one_mul]
  ring

/-- Dual Poisson summation formula for `rayleighWaitSeriesDeriv2 σ t` on $\sigma > 0, t > 0$:
$$\mathrm{rayleighWaitSeriesDeriv2}\,\sigma\,t = \frac{4\sqrt{2\pi^5}\,\sigma^3}{t^6}
\sum_{m=1}^{\infty} m^2 (4\pi^2 m^2 \sigma^2 - 3 t^2)
\exp\!\left(-\frac{2\pi^2 m^2 \sigma^2}{t^2}\right).$$ -/
theorem rayleighWaitSeriesDeriv2_poisson {σ t : ℝ} (hσ : 0 < σ) (ht : 0 < t) :
    rayleighWaitSeriesDeriv2 σ t =
      (4 * Real.sqrt (2 * Real.pi ^ 5) * σ ^ 3 / t ^ 6) *
        ∑' k : ℕ,
          ((k + 1 : ℕ) : ℝ) ^ 2 *
            (4 * Real.pi ^ 2 * ((k + 1 : ℕ) : ℝ) ^ 2 * σ ^ 2 - 3 * t ^ 2) *
            Real.exp (-(2 * Real.pi ^ 2 * ((k + 1 : ℕ) : ℝ) ^ 2 * σ ^ 2 / t ^ 2)) := by
  rw [rayleighWaitSeriesDeriv2_eq hσ ht, rayleighPeriodicSeriesDeriv_poisson hσ ht,
    rayleighPeriodicSeriesDeriv2_poisson hσ ht]
  have hs1 : Summable (fun k : ℕ ↦
      (4 * Real.pi ^ 2 * ((k + 1 : ℕ) : ℝ) ^ 2 * σ ^ 2 - t ^ 2) *
        Real.exp (-(2 * Real.pi ^ 2 * ((k + 1 : ℕ) : ℝ) ^ 2 * σ ^ 2 / t ^ 2))) := by
    have h := ((summable_dualCoeff_pow hσ ht 2).mul_left (4 * Real.pi ^ 2 * σ ^ 2)).sub
      ((summable_dualCoeff_pow hσ ht 0).mul_left (t ^ 2))
    refine h.congr fun k ↦ ?_
    dsimp only [dualCoeff]
    ring
  have hs2 : Summable (fun k : ℕ ↦
      (t ^ 4 - 10 * Real.pi ^ 2 * ((k + 1 : ℕ) : ℝ) ^ 2 * σ ^ 2 * t ^ 2 +
        8 * Real.pi ^ 4 * ((k + 1 : ℕ) : ℝ) ^ 4 * σ ^ 4) *
        Real.exp (-(2 * Real.pi ^ 2 * ((k + 1 : ℕ) : ℝ) ^ 2 * σ ^ 2 / t ^ 2))) := by
    have h := (((summable_dualCoeff_pow hσ ht 0).mul_left (t ^ 4)).sub
      ((summable_dualCoeff_pow hσ ht 2).mul_left (10 * Real.pi ^ 2 * σ ^ 2 * t ^ 2))).add
      ((summable_dualCoeff_pow hσ ht 4).mul_left (8 * Real.pi ^ 4 * σ ^ 4))
    refine h.congr fun k ↦ ?_
    dsimp only [dualCoeff]
    ring
  have h1 := hs1.mul_left (2 * (Real.sqrt (2 * Real.pi) * σ / t ^ 4))
  have h2 := hs2.mul_left (t * (2 * Real.sqrt (2 * Real.pi) * σ / t ^ 7))
  have hsqrt5 : Real.sqrt (2 * Real.pi ^ 5) = Real.sqrt (2 * Real.pi) * Real.pi ^ 2 := by
    have h5 : 2 * Real.pi ^ 5 = (2 * Real.pi) * (Real.pi ^ 2) ^ 2 := by ring
    rw [h5, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  have ht_ne : t ≠ 0 := ht.ne'
  have hk0 : 2 * -(Real.sqrt (Real.pi / 2) * (σ / t ^ 2)) +
      t * (Real.sqrt (2 * Real.pi) * (σ / t ^ 3)) = 0 := by
    calc 2 * -(Real.sqrt (Real.pi / 2) * (σ / t ^ 2)) +
          t * (Real.sqrt (2 * Real.pi) * (σ / t ^ 3))
        = (Real.sqrt (2 * Real.pi) - 2 * Real.sqrt (Real.pi / 2)) * (σ / t ^ 2) := by
            field_simp
            ring
      _ = 0 := by rw [two_mul_sqrt_pi_div_two, sub_self, zero_mul]
  set S₁ : ℝ := ∑' k : ℕ,
    (4 * Real.pi ^ 2 * ((k + 1 : ℕ) : ℝ) ^ 2 * σ ^ 2 - t ^ 2) *
      Real.exp (-(2 * Real.pi ^ 2 * ((k + 1 : ℕ) : ℝ) ^ 2 * σ ^ 2 / t ^ 2))
  set S₂ : ℝ := ∑' k : ℕ,
    (t ^ 4 - 10 * Real.pi ^ 2 * ((k + 1 : ℕ) : ℝ) ^ 2 * σ ^ 2 * t ^ 2 +
      8 * Real.pi ^ 4 * ((k + 1 : ℕ) : ℝ) ^ 4 * σ ^ 4) *
      Real.exp (-(2 * Real.pi ^ 2 * ((k + 1 : ℕ) : ℝ) ^ 2 * σ ^ 2 / t ^ 2))
  have hL : 2 * (-(Real.sqrt (Real.pi / 2) * (σ / t ^ 2)) +
        (Real.sqrt (2 * Real.pi) * σ / t ^ 4) * S₁) +
      t * (Real.sqrt (2 * Real.pi) * (σ / t ^ 3) +
        (2 * Real.sqrt (2 * Real.pi) * σ / t ^ 7) * S₂) =
      (2 * -(Real.sqrt (Real.pi / 2) * (σ / t ^ 2)) +
        t * (Real.sqrt (2 * Real.pi) * (σ / t ^ 3))) +
        ((2 * (Real.sqrt (2 * Real.pi) * σ / t ^ 4)) * S₁ +
          (t * (2 * Real.sqrt (2 * Real.pi) * σ / t ^ 7)) * S₂) := by
    ring
  rw [hL, hk0, zero_add]
  dsimp only [S₁, S₂]
  rw [← tsum_mul_left, ← tsum_mul_left, ← h1.tsum_add h2, ← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  rw [hsqrt5]
  field_simp
  ring

/-- Strict positivity of `rayleighWaitSeriesDeriv2 σ t` for $t \ge \sqrt{3}\,\sigma > 0$ from the
direct series. -/
theorem rayleighWaitSeriesDeriv2_pos_of_sqrt_three_le {σ t : ℝ} (hσ : 0 < σ)
    (hle : Real.sqrt 3 * σ ≤ t) :
    0 < rayleighWaitSeriesDeriv2 σ t := by
  have ht : 0 < t := lt_of_lt_of_le (by positivity) hle
  have h1 : 3 * σ ^ 2 ≤ t ^ 2 := by
    have hsq : (Real.sqrt 3 * σ) ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ (by positivity) hle 2
    rw [mul_pow, Real.sq_sqrt zero_le_three] at hsq
    exact hsq
  rw [rayleighWaitSeriesDeriv2_def]
  refine (summable_rayleighWaitSeriesDeriv2 hσ ht).tsum_pos (fun k ↦ ?_) 2 ?_
  · rcases k with _ | k
    · simp
    · have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
      have hsq : 3 * σ ^ 2 ≤ ((k + 1 : ℕ) : ℝ) ^ 2 * t ^ 2 := by
        have h2 : 1 ≤ ((k + 1 : ℕ) : ℝ) ^ 2 := by nlinarith
        nlinarith
      have hfac : 0 ≤ ((k + 1 : ℕ) : ℝ) ^ 2 * t ^ 2 - 3 * σ ^ 2 := sub_nonneg.mpr hsq
      positivity
  · have h2 : (((2 : ℕ) : ℝ) ^ 2 * t ^ 2 - 3 * σ ^ 2) = 4 * t ^ 2 - 3 * σ ^ 2 := by norm_num
    have hpos_fac : 0 < 4 * t ^ 2 - 3 * σ ^ 2 := by nlinarith
    rw [h2]
    positivity

/-- Strict positivity of `rayleighWaitSeriesDeriv2 σ t` for $t \ge 1.74\,\sigma > 0$. -/
theorem rayleighWaitSeriesDeriv2_pos_of_le {σ t : ℝ} (hσ : 0 < σ)
    (hle : (174 / 100 : ℝ) * σ ≤ t) :
    0 < rayleighWaitSeriesDeriv2 σ t := by
  have hsqrt : Real.sqrt 3 ≤ (174 / 100 : ℝ) := by
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 174 / 100)]
    exact Real.sqrt_le_sqrt (by norm_num)
  exact rayleighWaitSeriesDeriv2_pos_of_sqrt_three_le hσ (by nlinarith)

/-- Strict positivity of `rayleighWaitSeriesDeriv2 σ t` for
$0 < t \le \frac{2\pi}{\sqrt{3}}\,\sigma$ from the dual Poisson series. -/
theorem rayleighWaitSeriesDeriv2_pos_of_le_dual {σ t : ℝ} (hσ : 0 < σ) (ht : 0 < t)
    (hle : t ≤ (2 * Real.pi / Real.sqrt 3) * σ) :
    0 < rayleighWaitSeriesDeriv2 σ t := by
  rw [rayleighWaitSeriesDeriv2_poisson hσ ht]
  have hpref : 0 < 4 * Real.sqrt (2 * Real.pi ^ 5) * σ ^ 3 / t ^ 6 := by positivity
  have hs : Summable (fun k : ℕ ↦
      ((k + 1 : ℕ) : ℝ) ^ 2 *
        (4 * Real.pi ^ 2 * ((k + 1 : ℕ) : ℝ) ^ 2 * σ ^ 2 - 3 * t ^ 2) *
        Real.exp (-(2 * Real.pi ^ 2 * ((k + 1 : ℕ) : ℝ) ^ 2 * σ ^ 2 / t ^ 2))) := by
    have h := ((summable_dualCoeff_pow hσ ht 4).mul_left (4 * Real.pi ^ 2 * σ ^ 2)).sub
      ((summable_dualCoeff_pow hσ ht 2).mul_left (3 * t ^ 2))
    refine h.congr fun k ↦ ?_
    dsimp only [dualCoeff]
    ring
  have h3t2 : 3 * t ^ 2 ≤ 4 * Real.pi ^ 2 * σ ^ 2 := by
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt zero_le_three
    have hle' : Real.sqrt 3 * t ≤ 2 * Real.pi * σ := by
      have hpos3 : 0 < Real.sqrt 3 := by positivity
      calc Real.sqrt 3 * t
          ≤ Real.sqrt 3 * ((2 * Real.pi / Real.sqrt 3) * σ) :=
            mul_le_mul_of_nonneg_left hle hpos3.le
        _ = 2 * Real.pi * σ := by
            field_simp
    have hsq : (Real.sqrt 3 * t) ^ 2 ≤ (2 * Real.pi * σ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hle' 2
    calc 3 * t ^ 2 = (Real.sqrt 3 * t) ^ 2 := by rw [mul_pow, hsq3]
      _ ≤ (2 * Real.pi * σ) ^ 2 := hsq
      _ = 4 * Real.pi ^ 2 * σ ^ 2 := by ring
  refine mul_pos hpref (hs.tsum_pos (fun k ↦ ?_) 1 ?_)
  · have hm : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) ^ 2 := by
      have h1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
      nlinarith
    have hpi : 4 * Real.pi ^ 2 * σ ^ 2 ≤ 4 * Real.pi ^ 2 * ((k + 1 : ℕ) : ℝ) ^ 2 * σ ^ 2 := by
      have h0 : 0 ≤ 4 * Real.pi ^ 2 * σ ^ 2 := by positivity
      calc 4 * Real.pi ^ 2 * σ ^ 2
          = (4 * Real.pi ^ 2 * σ ^ 2) * 1 := (mul_one _).symm
        _ ≤ (4 * Real.pi ^ 2 * σ ^ 2) * ((k + 1 : ℕ) : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_left hm h0
        _ = 4 * Real.pi ^ 2 * ((k + 1 : ℕ) : ℝ) ^ 2 * σ ^ 2 := by ring
    have hfac : 0 ≤ 4 * Real.pi ^ 2 * ((k + 1 : ℕ) : ℝ) ^ 2 * σ ^ 2 - 3 * t ^ 2 := by
      linarith
    positivity
  · have hpi : 0 < Real.pi ^ 2 * σ ^ 2 := by positivity
    have h16 : 4 * Real.pi ^ 2 * (((1 + 1 : ℕ) : ℝ) ^ 2) * σ ^ 2 =
        16 * Real.pi ^ 2 * σ ^ 2 := by
      push_cast
      ring
    have hfac : 0 < 4 * Real.pi ^ 2 * (((1 + 1 : ℕ) : ℝ) ^ 2) * σ ^ 2 - 3 * t ^ 2 := by
      rw [h16]
      linarith
    positivity

/-- Strict positivity of `rayleighWaitSeriesDeriv2 σ t` for $0 < t \le 3.6\,\sigma$. -/
theorem rayleighWaitSeriesDeriv2_pos_of_le_dual' {σ t : ℝ} (hσ : 0 < σ) (ht : 0 < t)
    (hle : t ≤ (36 / 10 : ℝ) * σ) :
    0 < rayleighWaitSeriesDeriv2 σ t := by
  have hub : (36 / 10 : ℝ) ≤ 2 * Real.pi / Real.sqrt 3 := by
    rw [le_div_iff₀ (by positivity)]
    have h1 : (36 / 10 : ℝ) * Real.sqrt 3 < 6.283 := by
      have hsqrt3 : Real.sqrt 3 < 1.74 := by
        rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 1.74)]
        exact Real.sqrt_lt_sqrt zero_le_three (by norm_num)
      linarith
    linarith [Real.pi_gt_d4]
  exact rayleighWaitSeriesDeriv2_pos_of_le_dual hσ ht (by nlinarith)

/-- Strict positivity of `rayleighWaitSeriesDeriv2 σ t` for all $\sigma > 0$ and $t > 0$. -/
theorem rayleighWaitSeriesDeriv2_pos {σ t : ℝ} (hσ : 0 < σ) (ht : 0 < t) :
    0 < rayleighWaitSeriesDeriv2 σ t := by
  rcases le_or_gt t ((36 / 10 : ℝ) * σ) with hle | hgt
  · exact rayleighWaitSeriesDeriv2_pos_of_le_dual' hσ ht hle
  · exact rayleighWaitSeriesDeriv2_pos_of_le hσ (by linarith)

/-- Strict convexity of $t \mapsto t\,\mathrm{rayleighPeriodicSeries}\,\sigma\,t$ on $(0, \infty)$
for $\sigma > 0$. -/
theorem strictConvexOn_mul_rayleighPeriodicSeries {σ : ℝ} (hσ : 0 < σ) :
    StrictConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun t : ℝ ↦ t * rayleighPeriodicSeries σ t) := by
  refine strictConvexOn_of_deriv2_pos (convex_Ioi 0) ?_ ?_
  · exact fun t ht ↦
      (hasDerivAt_mul_rayleighPeriodicSeries hσ ht).continuousAt.continuousWithinAt
  · rw [interior_Ioi]
    intro t ht
    have hderiv_eq : EqOn (deriv (fun y : ℝ ↦ y * rayleighPeriodicSeries σ y))
        (rayleighWaitSeriesDeriv σ) (Ioi 0) :=
      deriv_eqOn isOpen_Ioi fun x hx ↦
        (hasDerivAt_mul_rayleighPeriodicSeries hσ hx).hasDerivWithinAt
    have hderiv2 : HasDerivWithinAt (deriv (fun y : ℝ ↦ y * rayleighPeriodicSeries σ y))
        (rayleighWaitSeriesDeriv2 σ t) (Ioi 0) t :=
      (hasDerivAt_rayleighWaitSeriesDeriv hσ ht).hasDerivWithinAt.congr
        (fun x hx ↦ hderiv_eq hx) (hderiv_eq ht)
    change 0 < deriv (deriv (fun y : ℝ ↦ y * rayleighPeriodicSeries σ y)) t
    rw [(hderiv2.hasDerivAt (Ioi_mem_nhds ht)).deriv]
    exact rayleighWaitSeriesDeriv2_pos hσ ht

/-- Convexity of $t \mapsto t\,\mathrm{rayleighPeriodicSeries}\,\sigma\,t$ on $(0, \infty)$ for
$\sigma > 0$. -/
theorem convexOn_mul_rayleighPeriodicSeries {σ : ℝ} (hσ : 0 < σ) :
    ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun t : ℝ ↦ t * rayleighPeriodicSeries σ t) :=
  (strictConvexOn_mul_rayleighPeriodicSeries hσ).convexOn

/-! ### Convexity and Unique Optimizer of the Periodic Rayleigh Energy Penalty -/

/-- Decomposition of `rayleighPeriodicPenalty α β σ t` into sample-count series, wait-time series,
and constant terms. -/
theorem rayleighPeriodicPenalty_eq (α β σ t : ℝ) :
    rayleighPeriodicPenalty α β σ t =
      α * rayleighPeriodicSeries σ t + β * (t * rayleighPeriodicSeries σ t) -
        β * σ * Real.sqrt (Real.pi / 2) := by
  rw [rayleighPeriodicPenalty_def]
  ring

/-- First derivative $\mathcal{E}'(t)$ of the periodic Rayleigh energy penalty with respect to $t$.
-/
noncomputable def rayleighPeriodicPenaltyDeriv (α β σ t : ℝ) : ℝ :=
  α * rayleighPeriodicSeriesDeriv σ t + β * rayleighWaitSeriesDeriv σ t

/-- Definitional expansion of `rayleighPeriodicPenaltyDeriv`. -/
theorem rayleighPeriodicPenaltyDeriv_def (α β σ t : ℝ) :
    rayleighPeriodicPenaltyDeriv α β σ t =
      α * rayleighPeriodicSeriesDeriv σ t + β * rayleighWaitSeriesDeriv σ t :=
  rfl

/-- Second derivative $\mathcal{E}''(t)$ of the periodic Rayleigh energy penalty with respect to
$t$. -/
noncomputable def rayleighPeriodicPenaltyDeriv2 (α β σ t : ℝ) : ℝ :=
  α * rayleighPeriodicSeriesDeriv2 σ t + β * rayleighWaitSeriesDeriv2 σ t

/-- Definitional expansion of `rayleighPeriodicPenaltyDeriv2`. -/
theorem rayleighPeriodicPenaltyDeriv2_def (α β σ t : ℝ) :
    rayleighPeriodicPenaltyDeriv2 α β σ t =
      α * rayleighPeriodicSeriesDeriv2 σ t + β * rayleighWaitSeriesDeriv2 σ t :=
  rfl

/-- First derivative of `rayleighPeriodicPenalty α β σ` at $t > 0$ for $\sigma > 0$. -/
theorem hasDerivAt_rayleighPeriodicPenalty (α β : ℝ) {σ t : ℝ} (hσ : 0 < σ) (ht : 0 < t) :
    HasDerivAt (rayleighPeriodicPenalty α β σ) (rayleighPeriodicPenaltyDeriv α β σ t) t := by
  have hfn : rayleighPeriodicPenalty α β σ =
      fun y : ℝ ↦ α * rayleighPeriodicSeries σ y + β * (y * rayleighPeriodicSeries σ y) -
        β * σ * Real.sqrt (Real.pi / 2) := by
    ext y
    exact rayleighPeriodicPenalty_eq α β σ y
  rw [hfn]
  have h := ((hasDerivAt_rayleighPeriodicSeries hσ ht).const_mul α).add
    ((hasDerivAt_mul_rayleighPeriodicSeries hσ ht).const_mul β)
  exact h.sub_const (β * σ * Real.sqrt (Real.pi / 2))

/-- Second derivative of `rayleighPeriodicPenalty α β σ` at $t > 0$ for $\sigma > 0$. -/
theorem hasDerivAt_rayleighPeriodicPenaltyDeriv (α β : ℝ) {σ t : ℝ}
    (hσ : 0 < σ) (ht : 0 < t) :
    HasDerivAt (rayleighPeriodicPenaltyDeriv α β σ) (rayleighPeriodicPenaltyDeriv2 α β σ t) t := by
  have hfn : rayleighPeriodicPenaltyDeriv α β σ =
      fun y : ℝ ↦ α * rayleighPeriodicSeriesDeriv σ y + β * rayleighWaitSeriesDeriv σ y := by
    ext y
    exact rayleighPeriodicPenaltyDeriv_def α β σ y
  rw [hfn]
  exact ((hasDerivAt_rayleighPeriodicSeriesDeriv hσ ht).const_mul α).add
    ((hasDerivAt_rayleighWaitSeriesDeriv hσ ht).const_mul β)

/-- Nonnegativity of `rayleighPeriodicPenaltyDeriv2 α β σ t` for $\alpha \ge 0$, $\beta \ge 0$,
$\sigma > 0$, and $t > 0$. -/
theorem rayleighPeriodicPenaltyDeriv2_nonneg {α β σ t : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hσ : 0 < σ) (ht : 0 < t) :
    0 ≤ rayleighPeriodicPenaltyDeriv2 α β σ t := by
  rw [rayleighPeriodicPenaltyDeriv2_def]
  exact add_nonneg
    (mul_nonneg hα (rayleighPeriodicSeriesDeriv2_pos hσ ht).le)
    (mul_nonneg hβ (rayleighWaitSeriesDeriv2_pos hσ ht).le)

/-- Strict positivity of `rayleighPeriodicPenaltyDeriv2 α β σ t` for $\alpha \ge 0$, $\beta \ge 0$,
$\alpha + \beta > 0$, $\sigma > 0$, and $t > 0$. -/
theorem rayleighPeriodicPenaltyDeriv2_pos {α β σ t : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hsum : 0 < α + β) (hσ : 0 < σ) (ht : 0 < t) :
    0 < rayleighPeriodicPenaltyDeriv2 α β σ t := by
  rw [rayleighPeriodicPenaltyDeriv2_def]
  have h1 := rayleighPeriodicSeriesDeriv2_pos hσ ht
  have h2 := rayleighWaitSeriesDeriv2_pos hσ ht
  by_cases hα0 : α = 0
  · have hβ_pos : 0 < β := by linarith
    exact add_pos_of_nonneg_of_pos (mul_nonneg hα h1.le) (mul_pos hβ_pos h2)
  · have hα_pos : 0 < α := lt_of_le_of_ne hα (Ne.symm hα0)
    exact add_pos_of_pos_of_nonneg (mul_pos hα_pos h1) (mul_nonneg hβ h2.le)

/-- Convexity of `rayleighPeriodicPenalty α β σ` on $(0, \infty)$ for $\alpha \ge 0$,
$\beta \ge 0$, and $\sigma > 0$. -/
theorem convexOn_rayleighPeriodicPenalty {α β σ : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hσ : 0 < σ) :
    ConvexOn ℝ (Set.Ioi (0 : ℝ)) (rayleighPeriodicPenalty α β σ) := by
  refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Ioi 0)
    (f' := rayleighPeriodicPenaltyDeriv α β σ) (f'' := rayleighPeriodicPenaltyDeriv2 α β σ)
    ?_ ?_ ?_ ?_
  · exact fun t ht ↦
      (hasDerivAt_rayleighPeriodicPenalty α β hσ ht).continuousAt.continuousWithinAt
  · rw [interior_Ioi]
    exact fun t ht ↦ (hasDerivAt_rayleighPeriodicPenalty α β hσ ht).hasDerivWithinAt
  · rw [interior_Ioi]
    exact fun t ht ↦ (hasDerivAt_rayleighPeriodicPenaltyDeriv α β hσ ht).hasDerivWithinAt
  · rw [interior_Ioi]
    exact fun t ht ↦ rayleighPeriodicPenaltyDeriv2_nonneg hα hβ hσ ht

/-- Strict convexity of `rayleighPeriodicPenalty α β σ` on $(0, \infty)$ for $\alpha \ge 0$,
$\beta \ge 0$, $\alpha + \beta > 0$, and $\sigma > 0$. -/
theorem strictConvexOn_rayleighPeriodicPenalty {α β σ : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hsum : 0 < α + β) (hσ : 0 < σ) :
    StrictConvexOn ℝ (Set.Ioi (0 : ℝ)) (rayleighPeriodicPenalty α β σ) := by
  refine strictConvexOn_of_deriv2_pos (convex_Ioi 0) ?_ ?_
  · exact fun t ht ↦
      (hasDerivAt_rayleighPeriodicPenalty α β hσ ht).continuousAt.continuousWithinAt
  · rw [interior_Ioi]
    intro t ht
    have hderiv_eq : EqOn (deriv (rayleighPeriodicPenalty α β σ))
        (rayleighPeriodicPenaltyDeriv α β σ) (Ioi 0) :=
      deriv_eqOn isOpen_Ioi fun x hx ↦
        (hasDerivAt_rayleighPeriodicPenalty α β hσ hx).hasDerivWithinAt
    have hderiv2 : HasDerivWithinAt (deriv (rayleighPeriodicPenalty α β σ))
        (rayleighPeriodicPenaltyDeriv2 α β σ t) (Ioi 0) t :=
      (hasDerivAt_rayleighPeriodicPenaltyDeriv α β hσ ht).hasDerivWithinAt.congr
        (fun x hx ↦ hderiv_eq hx) (hderiv_eq ht)
    change 0 < deriv (deriv (rayleighPeriodicPenalty α β σ)) t
    rw [(hderiv2.hasDerivAt (Ioi_mem_nhds ht)).deriv]
    exact rayleighPeriodicPenaltyDeriv2_pos hα hβ hsum hσ ht

/-- Convexity of the expected energy penalty under a Rayleigh TTE law as a function of the
periodic sampling interval $T_s > 0$. -/
theorem convexOn_energyPenalty_rayleighMeasure {Ω : Type*} [MeasurableSpace Ω]
    {T : Ω → ℝ} {σ : ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hT : HasLaw T (rayleighMeasure σ) P) {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    ConvexOn ℝ (Set.Ioi (0 : ℝ))
      (fun Ts ↦ if h : 0 < Ts then
        energyPenalty α β (SamplingPolicy.periodic Ts h) T P else 0) := by
  have hσ : 0 < σ := pos_of_hasLaw_rayleighMeasure hT
  refine (convexOn_rayleighPeriodicPenalty hα hβ hσ).congr fun Ts hTs ↦ ?_
  split_ifs with h
  · exact (energyPenalty_rayleighMeasure α β Ts h hT).symm
  · exact False.elim (h hTs)

/-- Strict convexity of the expected energy penalty under a Rayleigh TTE law as a function of the
periodic sampling interval $T_s > 0$ when $\alpha \ge 0$, $\beta \ge 0$, and $\alpha + \beta > 0$.
-/
theorem strictConvexOn_energyPenalty_rayleighMeasure {Ω : Type*} [MeasurableSpace Ω]
    {T : Ω → ℝ} {σ : ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hT : HasLaw T (rayleighMeasure σ) P) {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hsum : 0 < α + β) :
    StrictConvexOn ℝ (Set.Ioi (0 : ℝ))
      (fun Ts ↦ if h : 0 < Ts then
        energyPenalty α β (SamplingPolicy.periodic Ts h) T P else 0) := by
  have hσ : 0 < σ := pos_of_hasLaw_rayleighMeasure hT
  refine (strictConvexOn_rayleighPeriodicPenalty hα hβ hsum hσ).congr fun Ts hTs ↦ ?_
  split_ifs with h
  · exact (energyPenalty_rayleighMeasure α β Ts h hT).symm
  · exact False.elim (h hTs)

/-- Divergence of `rayleighPeriodicPenalty α β σ t` to $+\infty$ as $t \to 0^+$ when $\alpha > 0$,
$\beta \ge 0$, and $\sigma > 0$. -/
theorem tendsto_rayleighPeriodicPenalty_nhdsGT_zero {α β σ : ℝ}
    (hα : 0 < α) (hβ : 0 ≤ β) (hσ : 0 < σ) :
    Tendsto (rayleighPeriodicPenalty α β σ) (𝓝[>] 0) atTop := by
  let c₁ : ℝ := α * Real.sqrt (Real.pi / 2) * σ
  let c₂ : ℝ := α / 2 - β * σ * Real.sqrt (Real.pi / 2)
  have hc₁ : 0 < c₁ := by positivity
  have htend : Tendsto (fun t : ℝ ↦ c₁ * t⁻¹ + c₂) (𝓝[>] 0) atTop :=
    (tendsto_inv_nhdsGT_zero.const_mul_atTop hc₁).atTop_add tendsto_const_nhds
  refine tendsto_atTop_mono' (𝓝[>] 0) ?_ htend
  filter_upwards [self_mem_nhdsWithin] with t ht
  change 0 < t at ht
  have hser : 1 / 2 + Real.sqrt (Real.pi / 2) * (σ / t) ≤ rayleighPeriodicSeries σ t := by
    rw [rayleighPeriodicSeries_poisson_succ hσ ht]
    have htail : 0 ≤ Real.sqrt (2 * Real.pi) * (σ / t) * ∑' k : ℕ,
        Real.exp (-(((k + 1 : ℕ) : ℝ) ^ 2 * (2 * Real.pi * σ ^ 2 / t) ^ 2) / (2 * σ ^ 2)) :=
      mul_nonneg (by positivity) (tsum_nonneg fun k ↦ (Real.exp_pos _).le)
    linarith
  have hwt : α ≤ α + β * t := by nlinarith
  have hser_nn : 0 ≤ 1 / 2 + Real.sqrt (Real.pi / 2) * (σ / t) := by positivity
  have hmul : α * (1 / 2 + Real.sqrt (Real.pi / 2) * (σ / t)) ≤
      (α + β * t) * rayleighPeriodicSeries σ t :=
    mul_le_mul hwt hser hser_nn (by positivity)
  rw [rayleighPeriodicPenalty_def]
  dsimp only [c₁, c₂]
  have hid : α * (1 / 2 + Real.sqrt (Real.pi / 2) * (σ / t)) - β * σ * Real.sqrt (Real.pi / 2) =
      α * Real.sqrt (Real.pi / 2) * σ * t⁻¹ + (α / 2 - β * σ * Real.sqrt (Real.pi / 2)) := by
    ring
  linarith

/-- Divergence of `rayleighPeriodicPenalty α β σ t` to $+\infty$ as $t \to +\infty$ when
$\alpha \ge 0$, $\beta > 0$, and $\sigma > 0$. -/
theorem tendsto_rayleighPeriodicPenalty_atTop {α β σ : ℝ}
    (hα : 0 ≤ α) (hβ : 0 < β) (hσ : 0 < σ) :
    Tendsto (rayleighPeriodicPenalty α β σ) atTop atTop := by
  let c : ℝ := α - β * σ * Real.sqrt (Real.pi / 2)
  have htend : Tendsto (fun t : ℝ ↦ β * t + c) atTop atTop :=
    (tendsto_id.const_mul_atTop hβ).atTop_add tendsto_const_nhds
  refine tendsto_atTop_mono' atTop ?_ htend
  filter_upwards [Ioi_mem_atTop (0 : ℝ)] with t ht
  change 0 < t at ht
  have hser : 1 ≤ rayleighPeriodicSeries σ t := (one_lt_rayleighPeriodicSeries hσ ht).le
  have hwt : 0 ≤ α + β * t := by positivity
  have hmul : α + β * t ≤ (α + β * t) * rayleighPeriodicSeries σ t := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hser hwt
  rw [rayleighPeriodicPenalty_def]
  dsimp only [c]
  linarith

/-- Strict monotonicity of `rayleighPeriodicPenaltyDeriv α β σ` on $(0, \infty)$ for
$\alpha \ge 0$, $\beta \ge 0$, $\alpha + \beta > 0$, and $\sigma > 0$. -/
theorem strictMonoOn_rayleighPeriodicPenaltyDeriv {α β σ : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hsum : 0 < α + β) (hσ : 0 < σ) :
    StrictMonoOn (rayleighPeriodicPenaltyDeriv α β σ) (Set.Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0) ?_ ?_
  · exact fun t ht ↦
      (hasDerivAt_rayleighPeriodicPenaltyDeriv α β hσ ht).continuousAt.continuousWithinAt
  · rw [interior_Ioi]
    intro t ht
    rw [(hasDerivAt_rayleighPeriodicPenaltyDeriv α β hσ ht).deriv]
    exact rayleighPeriodicPenaltyDeriv2_pos hα hβ hsum hσ ht

/-- Existence and uniqueness of the positive optimal periodic sampling interval $T_s^\# > 0$
solving $\mathcal{E}'(T_s) = 0$ under a Rayleigh TTE distribution for $\alpha, \beta, \sigma > 0$.
-/
theorem existsUnique_rayleighOptInterval {α β σ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hσ : 0 < σ) :
    ∃! Ts : ℝ, 0 < Ts ∧ rayleighPeriodicPenaltyDeriv α β σ Ts = 0 := by
  let f : ℝ → ℝ := rayleighPeriodicPenalty α β σ
  let f' : ℝ → ℝ := rayleighPeriodicPenaltyDeriv α β σ
  let M : ℝ := f 1
  have h_zero := tendsto_rayleighPeriodicPenalty_nhdsGT_zero hα hβ.le hσ
  have h_top := tendsto_rayleighPeriodicPenalty_atTop hα.le hβ hσ
  have ha_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo (0 : ℝ) 1 ∧ M + 1 ≤ f t := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one),
      h_zero.eventually_ge_atTop (M + 1)] with t ht0 ht1 hft
    exact ⟨⟨ht0, ht1⟩, hft⟩
  obtain ⟨a, ⟨ha_pos, ha_lt⟩, ha_ge⟩ := ha_ev.exists
  have hb_ev : ∀ᶠ t in atTop, 1 < t ∧ M + 1 ≤ f t :=
    (eventually_gt_atTop (1 : ℝ)).and (h_top.eventually_ge_atTop (M + 1))
  obtain ⟨b, hb_gt, hb_ge⟩ := hb_ev.exists
  have hf_cont : ContinuousOn f (Icc a b) := fun t ht ↦
    (hasDerivAt_rayleighPeriodicPenalty α β hσ
      (ha_pos.trans_le ht.1)).continuousAt.continuousWithinAt
  obtain ⟨Ts, hTs_mem, hTs_min⟩ :=
    isCompact_Icc.exists_isMinOn ⟨1, ha_lt.le, hb_gt.le⟩ hf_cont
  have hTs_le_one : f Ts ≤ M := hTs_min ⟨ha_lt.le, hb_gt.le⟩
  have hTs_ne_a : Ts ≠ a := by
    rintro rfl
    linarith
  have hTs_ne_b : Ts ≠ b := by
    rintro rfl
    linarith
  have hTs_Ioo : Ts ∈ Ioo a b :=
    ⟨lt_of_le_of_ne hTs_mem.1 hTs_ne_a.symm, lt_of_le_of_ne hTs_mem.2 hTs_ne_b⟩
  have hTs_pos : 0 < Ts := ha_pos.trans hTs_Ioo.1
  have hTs_local : IsLocalMin f Ts :=
    hTs_min.isLocalMin (mem_of_superset (isOpen_Ioo.mem_nhds hTs_Ioo) Ioo_subset_Icc_self)
  have hTs_deriv : f' Ts = 0 :=
    hTs_local.hasDerivAt_eq_zero (hasDerivAt_rayleighPeriodicPenalty α β hσ hTs_pos)
  refine ⟨Ts, ⟨hTs_pos, hTs_deriv⟩, ?_⟩
  rintro Ts' ⟨hTs'_pos, hTs'_deriv⟩
  have hmono := strictMonoOn_rayleighPeriodicPenaltyDeriv hα.le hβ.le (add_pos hα hβ) hσ
  exact hmono.injOn hTs'_pos hTs_pos (hTs'_deriv.trans hTs_deriv.symm)

/-- Unique positive optimal periodic sampling interval $T_s^\# > 0$ minimizing the periodic
Rayleigh energy penalty $\mathcal{E}(T_s)$ for $\alpha, \beta, \sigma > 0$ (and $0$ outside the
positive parameter domain). -/
noncomputable def rayleighOptInterval (α β σ : ℝ) : ℝ :=
  if h : 0 < α ∧ 0 < β ∧ 0 < σ then
    Classical.choose (existsUnique_rayleighOptInterval h.1 h.2.1 h.2.2).exists
  else 0

/-- Definitional expansion of `rayleighOptInterval`. -/
theorem rayleighOptInterval_def (α β σ : ℝ) :
    rayleighOptInterval α β σ =
      if h : 0 < α ∧ 0 < β ∧ 0 < σ then
        Classical.choose (existsUnique_rayleighOptInterval h.1 h.2.1 h.2.2).exists
      else 0 :=
  rfl

/-- Positivity of the optimal periodic Rayleigh sampling interval `rayleighOptInterval α β σ`. -/
theorem rayleighOptInterval_pos {α β σ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hσ : 0 < σ) :
    0 < rayleighOptInterval α β σ := by
  have h : 0 < α ∧ 0 < β ∧ 0 < σ := ⟨hα, hβ, hσ⟩
  rw [rayleighOptInterval_def, dite_eq_left h]
  exact (Classical.choose_spec (existsUnique_rayleighOptInterval hα hβ hσ).exists).1

/-- First-order optimality condition $\mathcal{E}'(T_s^\#) = 0$ satisfied by
`rayleighOptInterval α β σ`. -/
theorem rayleighOptInterval_spec {α β σ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hσ : 0 < σ) :
    rayleighPeriodicPenaltyDeriv α β σ (rayleighOptInterval α β σ) = 0 := by
  have h : 0 < α ∧ 0 < β ∧ 0 < σ := ⟨hα, hβ, hσ⟩
  rw [rayleighOptInterval_def, dite_eq_left h]
  exact (Classical.choose_spec (existsUnique_rayleighOptInterval hα hβ hσ).exists).2

/-- Uniqueness characterization of `rayleighOptInterval α β σ` among positive reals. -/
theorem rayleighOptInterval_eq_of_spec {α β σ Ts : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hσ : 0 < σ) (hTs : 0 < Ts)
    (hspec : rayleighPeriodicPenaltyDeriv α β σ Ts = 0) :
    rayleighOptInterval α β σ = Ts :=
  (existsUnique_rayleighOptInterval hα hβ hσ).unique
    ⟨rayleighOptInterval_pos hα hβ hσ, rayleighOptInterval_spec hα hβ hσ⟩ ⟨hTs, hspec⟩

/-- Scale invariance: `rayleighOptInterval α β σ` depends on $\alpha$ and $\beta$ only through
their ratio $\alpha / \beta$. -/
theorem rayleighOptInterval_eq_of_div_eq {α₁ β₁ α₂ β₂ σ : ℝ}
    (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁) (hα₂ : 0 < α₂) (hβ₂ : 0 < β₂) (hσ : 0 < σ)
    (hdiv : α₁ / β₁ = α₂ / β₂) :
    rayleighOptInterval α₁ β₁ σ = rayleighOptInterval α₂ β₂ σ := by
  refine (rayleighOptInterval_eq_of_spec hα₂ hβ₂ hσ
    (rayleighOptInterval_pos hα₁ hβ₁ hσ) ?_).symm
  set Ts := rayleighOptInterval α₁ β₁ σ
  have hspec : rayleighPeriodicPenaltyDeriv α₁ β₁ σ Ts = 0 :=
    rayleighOptInterval_spec hα₁ hβ₁ hσ
  have hβ₁_ne : β₁ ≠ 0 := hβ₁.ne'
  have hβ₂_ne : β₂ ≠ 0 := hβ₂.ne'
  rw [rayleighPeriodicPenaltyDeriv_def] at hspec ⊢
  have h1 : (α₁ / β₁) * rayleighPeriodicSeriesDeriv σ Ts + rayleighWaitSeriesDeriv σ Ts = 0 := by
    calc (α₁ / β₁) * rayleighPeriodicSeriesDeriv σ Ts + rayleighWaitSeriesDeriv σ Ts
        = (α₁ * rayleighPeriodicSeriesDeriv σ Ts + β₁ * rayleighWaitSeriesDeriv σ Ts) / β₁ := by
            field_simp
      _ = 0 / β₁ := by rw [hspec]
      _ = 0 := zero_div β₁
  calc α₂ * rayleighPeriodicSeriesDeriv σ Ts + β₂ * rayleighWaitSeriesDeriv σ Ts
      = β₂ * ((α₂ / β₂) * rayleighPeriodicSeriesDeriv σ Ts + rayleighWaitSeriesDeriv σ Ts) := by
          field_simp
    _ = β₂ * ((α₁ / β₁) * rayleighPeriodicSeriesDeriv σ Ts + rayleighWaitSeriesDeriv σ Ts) := by
          rw [hdiv]
    _ = β₂ * 0 := by rw [h1]
    _ = 0 := mul_zero β₂

/-- System-parameter invariance: for physical system parameters `sys`, the optimal periodic
Rayleigh sampling interval depends on power and delay parameters only through $\tau_c$ and
$P_c / P_0$. -/
theorem rayleighOptInterval_eq_of_system (sys : FeedbackSystemParams) {σ : ℝ} (hσ : 0 < σ) :
    rayleighOptInterval sys.sampleWeight sys.waitWeight σ =
      rayleighOptInterval (sys.commDelay * (sys.commPower / sys.idlePower - 1)) 1 σ := by
  have hratio : 0 < sys.commDelay * (sys.commPower / sys.idlePower - 1) := by
    have hgt : 1 < sys.commPower / sys.idlePower :=
      (one_lt_div sys.idlePower_pos).mpr sys.idlePower_lt_commPower
    exact mul_pos sys.commDelay_pos (sub_pos.mpr hgt)
  refine rayleighOptInterval_eq_of_div_eq sys.sampleWeight_pos sys.waitWeight_pos
    hratio zero_lt_one hσ ?_
  rw [FeedbackSystemParams.sampleWeight_def, FeedbackSystemParams.waitWeight_def]
  field_simp [sys.idlePower_pos.ne']

/-- Strict global optimality of `rayleighOptInterval α β σ` for `rayleighPeriodicPenalty α β σ` on
$(0, \infty)$. -/
theorem strictMin_rayleighPeriodicPenalty {α β σ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hσ : 0 < σ)
    {Ts : ℝ} (hTs : 0 < Ts) (hne : Ts ≠ rayleighOptInterval α β σ) :
    rayleighPeriodicPenalty α β σ (rayleighOptInterval α β σ) <
      rayleighPeriodicPenalty α β σ Ts := by
  set Topt := rayleighOptInterval α β σ
  have hopt_pos : 0 < Topt := rayleighOptInterval_pos hα hβ hσ
  have hopt_deriv : rayleighPeriodicPenaltyDeriv α β σ Topt = 0 :=
    rayleighOptInterval_spec hα hβ hσ
  have hmono := strictMonoOn_rayleighPeriodicPenaltyDeriv hα.le hβ.le (add_pos hα hβ) hσ
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hcont : ContinuousOn (rayleighPeriodicPenalty α β σ) (Icc Ts Topt) := fun x hx ↦
      (hasDerivAt_rayleighPeriodicPenalty α β hσ
        (hTs.trans_le hx.1)).continuousAt.continuousWithinAt
    have hderiv : ∀ x ∈ Ioo Ts Topt, HasDerivAt (rayleighPeriodicPenalty α β σ)
        (rayleighPeriodicPenaltyDeriv α β σ x) x := fun x hx ↦
      hasDerivAt_rayleighPeriodicPenalty α β hσ (hTs.trans hx.1)
    obtain ⟨c, ⟨hTsc, hcopt⟩, hc_eq⟩ := exists_hasDerivAt_eq_slope
      (rayleighPeriodicPenalty α β σ) (rayleighPeriodicPenaltyDeriv α β σ) hlt hcont hderiv
    have hc_pos : 0 < c := hTs.trans hTsc
    have hc_deriv : rayleighPeriodicPenaltyDeriv α β σ c < 0 := by
      rw [← hopt_deriv]
      exact hmono hc_pos hopt_pos hcopt
    have hden : 0 < Topt - Ts := sub_pos.mpr hlt
    have hsub : rayleighPeriodicPenalty α β σ Topt - rayleighPeriodicPenalty α β σ Ts =
        rayleighPeriodicPenaltyDeriv α β σ c * (Topt - Ts) := by
      rw [hc_eq, div_mul_cancel₀ _ hden.ne']
    nlinarith
  · have hcont : ContinuousOn (rayleighPeriodicPenalty α β σ) (Icc Topt Ts) := fun x hx ↦
      (hasDerivAt_rayleighPeriodicPenalty α β hσ
        (hopt_pos.trans_le hx.1)).continuousAt.continuousWithinAt
    have hderiv : ∀ x ∈ Ioo Topt Ts, HasDerivAt (rayleighPeriodicPenalty α β σ)
        (rayleighPeriodicPenaltyDeriv α β σ x) x := fun x hx ↦
      hasDerivAt_rayleighPeriodicPenalty α β hσ (hopt_pos.trans hx.1)
    obtain ⟨c, ⟨hoptc, hcTs⟩, hc_eq⟩ := exists_hasDerivAt_eq_slope
      (rayleighPeriodicPenalty α β σ) (rayleighPeriodicPenaltyDeriv α β σ) hgt hcont hderiv
    have hc_pos : 0 < c := hopt_pos.trans hoptc
    have hc_deriv : 0 < rayleighPeriodicPenaltyDeriv α β σ c := by
      rw [← hopt_deriv]
      exact hmono hopt_pos hc_pos hoptc
    have hden : 0 < Ts - Topt := sub_pos.mpr hgt
    have hsub : rayleighPeriodicPenalty α β σ Ts - rayleighPeriodicPenalty α β σ Topt =
        rayleighPeriodicPenaltyDeriv α β σ c * (Ts - Topt) := by
      rw [hc_eq, div_mul_cancel₀ _ hden.ne']
    nlinarith

/-- Global optimality of `rayleighOptInterval α β σ` for `rayleighPeriodicPenalty α β σ` on
$(0, \infty)$. -/
theorem isMinOn_rayleighPeriodicPenalty {α β σ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hσ : 0 < σ) :
    IsMinOn (rayleighPeriodicPenalty α β σ) (Set.Ioi (0 : ℝ)) (rayleighOptInterval α β σ) := by
  intro Ts hTs
  change rayleighPeriodicPenalty α β σ (rayleighOptInterval α β σ) ≤
    rayleighPeriodicPenalty α β σ Ts
  by_cases hne : Ts = rayleighOptInterval α β σ
  · rw [hne]
  · exact (strictMin_rayleighPeriodicPenalty hα hβ hσ hTs hne).le

/-- Probabilistic global optimality: under a Rayleigh TTE law, the purely periodic policy with
sampling interval `rayleighOptInterval α β σ` minimizes the expected periodic energy penalty over
all periodic policies $\hat{\pi} = (T_s, T_s)$ with $T_s > 0$. -/
theorem energyPenalty_rayleighMeasure_periodic_ge {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {Ω : Type*} [MeasurableSpace Ω] {T : Ω → ℝ} {σ : ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hT : HasLaw T (rayleighMeasure σ) P)
    (Ts : ℝ) (hTs : 0 < Ts) :
    energyPenalty α β
        (SamplingPolicy.periodic (rayleighOptInterval α β σ)
          (rayleighOptInterval_pos hα hβ (pos_of_hasLaw_rayleighMeasure hT)))
        T P ≤
      energyPenalty α β (SamplingPolicy.periodic Ts hTs) T P := by
  have hσ : 0 < σ := pos_of_hasLaw_rayleighMeasure hT
  have hopt_pos : 0 < rayleighOptInterval α β σ := rayleighOptInterval_pos hα hβ hσ
  rw [energyPenalty_rayleighMeasure α β (rayleighOptInterval α β σ) hopt_pos hT,
    energyPenalty_rayleighMeasure α β Ts hTs hT]
  exact isMinOn_rayleighPeriodicPenalty hα hβ hσ hTs

/-- Probabilistic strict global optimality: under a Rayleigh TTE law, any purely periodic policy
with $T_s \ne T_s^\#$ incurs strictly higher expected energy penalty than the optimal periodic
policy. -/
theorem energyPenalty_rayleighMeasure_periodic_strict_lt {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {Ω : Type*} [MeasurableSpace Ω] {T : Ω → ℝ} {σ : ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hT : HasLaw T (rayleighMeasure σ) P)
    {Ts : ℝ} (hTs : 0 < Ts) (hne : Ts ≠ rayleighOptInterval α β σ) :
    energyPenalty α β
        (SamplingPolicy.periodic (rayleighOptInterval α β σ)
          (rayleighOptInterval_pos hα hβ (pos_of_hasLaw_rayleighMeasure hT)))
        T P <
      energyPenalty α β (SamplingPolicy.periodic Ts hTs) T P := by
  have hσ : 0 < σ := pos_of_hasLaw_rayleighMeasure hT
  have hopt_pos : 0 < rayleighOptInterval α β σ := rayleighOptInterval_pos hα hβ hσ
  rw [energyPenalty_rayleighMeasure α β (rayleighOptInterval α β σ) hopt_pos hT,
    energyPenalty_rayleighMeasure α β Ts hTs hT]
  exact strictMin_rayleighPeriodicPenalty hα hβ hσ hTs hne

/-- Probabilistic global optimality for physical system parameters `sys` under a Rayleigh TTE law
among purely periodic sampling policies. -/
theorem systemEnergyPenalty_rayleighMeasure_periodic_ge (sys : FeedbackSystemParams)
    {Ω : Type*} [MeasurableSpace Ω] {T : Ω → ℝ} {σ : ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hT : HasLaw T (rayleighMeasure σ) P)
    (Ts : ℝ) (hTs : 0 < Ts) :
    systemEnergyPenalty sys
        (SamplingPolicy.periodic
          (rayleighOptInterval sys.sampleWeight sys.waitWeight σ)
          (rayleighOptInterval_pos sys.sampleWeight_pos sys.waitWeight_pos
            (pos_of_hasLaw_rayleighMeasure hT)))
        T P ≤
      systemEnergyPenalty sys (SamplingPolicy.periodic Ts hTs) T P :=
  energyPenalty_rayleighMeasure_periodic_ge
    sys.sampleWeight_pos sys.waitWeight_pos hT Ts hTs

end Papers.arxiv_2109_09474
