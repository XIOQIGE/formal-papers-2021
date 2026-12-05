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

public import Papers.arxiv_2109_09474.SystemModel
public import TauCeti.Probability.Distributions.Chi.Basic
public import TauCeti.Probability.Distributions.Weibull.Basic
public import Mathlib.NumberTheory.ModularForms.JacobiTheta.OneVariable

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import TauCeti.Probability.Distributions.Chi.Moments

/-!
# Rayleigh Time-to-Event Distribution and Energy Penalty Series

Formalization of the Rayleigh time-to-event (TTE) distribution model, expected sample count,
expected wait time, energy penalty series, Jacobi theta representation, and Poisson summation
identities from Sections 3.3 and 4.3 of Vishnu Narayanan Moothedath, Jaya Prakash Champati, and
James Gross, *"Energy Efficient Sampling Policies for Edge Computing Feedback Systems"*
(`arXiv:2109.09474v1`).

## Main declarations

* `Papers.arxiv_2109_09474.rayleighMeasure`: the Rayleigh TTE distribution on $\mathbb{R}$
  with scale $\sigma > 0$, defined as `TauCeti.Probability.chiMeasure 2 σ`, together with
  `rayleighMeasure_eq_weibullMeasure`, `cdf_rayleighMeasure_eq`, and `integral_id_rayleighMeasure`.
* `Papers.arxiv_2109_09474.rayleighThetaSeries`,
  `Papers.arxiv_2109_09474.rayleighPeriodicSeries`,
  `Papers.arxiv_2109_09474.rayleighEnergyPenalty`,
  `Papers.arxiv_2109_09474.rayleighPeriodicPenalty`: Gaussian series and energy penalty
  expressions for offset-periodic and purely periodic sampling policies, with summability
  (`summable_rayleighThetaSeries`, `summable_rayleighPeriodicSeries`,
  `summable_pow_mul_rayleighPeriodicSeries`), periodic consistency
  (`rayleighPeriodicSeries_eq_one_add`, `rayleighEnergyPenalty_periodic`), and Jacobi theta
  representation (`rayleighPeriodicSeries_eq_jacobiTheta`).
* `Papers.arxiv_2109_09474.integral_sampleCount_rayleighMeasure`,
  `Papers.arxiv_2109_09474.integral_sampleCount_rayleighMeasure_periodic`,
  `Papers.arxiv_2109_09474.integral_waitTime_rayleighMeasure`,
  `Papers.arxiv_2109_09474.integral_waitTime_rayleighMeasure_periodic`,
  `Papers.arxiv_2109_09474.energyPenalty_rayleighMeasure_offset`,
  `Papers.arxiv_2109_09474.energyPenalty_rayleighMeasure`: probabilistic bridges from `HasLaw`
  to the closed-form Rayleigh series.
* `Papers.arxiv_2109_09474.tsum_int_exp_neg_sq_div_eq`,
  `Papers.arxiv_2109_09474.rayleighPeriodicSeries_poisson`,
  `Papers.arxiv_2109_09474.rayleighPeriodicSeries_poisson_succ`,
  `Papers.arxiv_2109_09474.not_rayleighPeriodicSeries_naive_poisson`: two-sided and one-sided
  Poisson summation formulas and a counterexample to the paper's literal one-sided identity.

## Source correspondence

* Section 3.3 (`ExpSamples_Rayleigh`, `ExpWait_Rayleigh`, `eq:energyPen_rayleigh`, `eq:jacobi`):
  `integral_sampleCount_rayleighMeasure_periodic`, `integral_waitTime_rayleighMeasure_periodic`,
  `energyPenalty_rayleighMeasure`, `rayleighPeriodicSeries_eq_jacobiTheta`.
* Section 3.3 (`Lemma:PoissonSum`): `tsum_int_exp_neg_sq_div_eq`,
  `rayleighPeriodicSeries_poisson`, `rayleighPeriodicSeries_poisson_succ`,
  `not_rayleighPeriodicSeries_naive_poisson`.
* Section 4.3 (`Es_rayleigh_offset`, `Ew_rayleigh_offset`, `eq:energyPen_rayleigh_offset`):
  `integral_sampleCount_rayleighMeasure`, `integral_waitTime_rayleighMeasure`,
  `energyPenalty_rayleighMeasure_offset`.

## Formalization Notes

* Section 3.3 (`Lemma:PoissonSum`, unnumbered display at `03_OptimumSampling.tex:160` of
  `arXiv:2109.09474v1`): For $f(k, t) = \exp(-k^2 t^2 / (2\sigma^2))$, the two-sided Poisson
  summation identity
  $$\sum_{k=-\infty}^{\infty} f(k, t) = \sqrt{2\pi}\,\frac{\sigma}{t}
    \sum_{k=-\infty}^{\infty} f\!\left(k, \frac{2\pi\sigma^2}{t}\right)$$
  (`tsum_int_exp_neg_sq_div_eq`) holds for all $\sigma, t > 0$. However, reducing the two-sided
  sum over $k \in \mathbb{Z}$ to a one-sided sum over $k \in \mathbb{N}$ via parity satisfies
  $\sum_{k=-\infty}^{\infty} f(k, t) = 2 \sum_{k=0}^{\infty} f(k, t) - f(0, t)$ rather than
  $2 \sum_{k=0}^{\infty} f(k, t)$, because the $k = 0$ term $f(0, t) = 1$ appears once on the
  two-sided left-hand side. Omitting this $k = 0$ correction yields the false identity
  $\sum_{k=0}^{\infty} f(k, t) = \sqrt{2\pi}\,\frac{\sigma}{t} \sum_{k=0}^{\infty}
  f(k, 2\pi\sigma^2 / t)$ (`not_rayleighPeriodicSeries_naive_poisson`), which fails already at
  $\sigma = 1, t = 1$ with discrepancy $\mathrm{LHS} - \mathrm{RHS} = (1 - \sqrt{2\pi}) / 2 < 0$.
  The exact one-sided identities are `rayleighPeriodicSeries_poisson` and
  `rayleighPeriodicSeries_poisson_succ`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set Topology

namespace Papers.arxiv_2109_09474

/-! ### Rayleigh Distribution Carrier -/

/-- The Rayleigh distribution with scale parameter $\sigma > 0$, defined on $\mathbb{R}$ as the
two-degree chi law `TauCeti.Probability.chiMeasure 2 σ` (and the zero measure for $\sigma \le 0$).
-/
noncomputable def rayleighMeasure (σ : ℝ) : Measure ℝ :=
  TauCeti.Probability.chiMeasure 2 σ

/-- Definitional expansion of `rayleighMeasure` as `TauCeti.Probability.chiMeasure 2 σ`. -/
theorem rayleighMeasure_def (σ : ℝ) :
    rayleighMeasure σ = TauCeti.Probability.chiMeasure 2 σ :=
  rfl

/-- At nonpositive scale, `rayleighMeasure` vanishes. -/
@[simp]
theorem rayleighMeasure_of_scale_nonpos {σ : ℝ} (hσ : σ ≤ 0) :
    rayleighMeasure σ = 0 := by
  rw [rayleighMeasure_def, TauCeti.Probability.chiMeasure_of_scale_nonpos hσ]

/-- For every positive scale $\sigma > 0$, `rayleighMeasure σ` is a probability measure. -/
theorem isProbabilityMeasure_rayleighMeasure {σ : ℝ} (hσ : 0 < σ) :
    IsProbabilityMeasure (rayleighMeasure σ) := by
  rw [rayleighMeasure_def]
  exact TauCeti.Probability.isProbabilityMeasure_chiMeasure zero_le_two hσ

/-- A random variable distributed according to `rayleighMeasure σ` on a probability space forces
the scale parameter $\sigma$ to be strictly positive. -/
theorem pos_of_hasLaw_rayleighMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {T : Ω → ℝ} {σ : ℝ}
    (hT : HasLaw T (rayleighMeasure σ) P) : 0 < σ := by
  by_contra! hσ
  obtain ⟨h⟩ := hT.isProbabilityMeasure_iff.1 ‹_›
  rw [rayleighMeasure_of_scale_nonpos hσ] at h
  simp at h

/-- Any Rayleigh law is concentrated on the open positive half-line $(0, \infty)$. -/
theorem ae_pos_rayleighMeasure (σ : ℝ) : ∀ᵐ x ∂rayleighMeasure σ, 0 < x := by
  rw [rayleighMeasure_def]
  exact TauCeti.Probability.ae_pos_chiMeasure two_pos

/-- Every singleton has measure zero under `rayleighMeasure σ`. -/
instance nullSingletonClass_rayleighMeasure (σ : ℝ) :
    NullSingletonClass (rayleighMeasure σ) := by
  rw [rayleighMeasure_def, TauCeti.Probability.chiMeasure_eq_withDensity two_pos]
  infer_instance

/-- Identification of the Rayleigh law of scale $\sigma > 0$ with the Weibull law of shape $2$
and scale $\sqrt{2}\,\sigma$. -/
theorem rayleighMeasure_eq_weibullMeasure {σ : ℝ} (hσ : 0 < σ) :
    rayleighMeasure σ = TauCeti.Probability.weibullMeasure 2 (Real.sqrt 2 * σ) := by
  rw [rayleighMeasure_def, TauCeti.Probability.chiMeasure_eq_withDensity two_pos,
    TauCeti.Probability.weibullMeasure_def]
  congr 1
  funext x
  by_cases hx : 0 < x
  · rw [TauCeti.Probability.chiPDF_of_pos two_pos hσ hx,
      TauCeti.Probability.weibullPDF_of_pos two_pos (by positivity) hx]
    congr 1
    have h22 : (2 : ℝ) / 2 = 1 := by norm_num
    have h11 : (1 : ℝ) - 1 = 0 := by norm_num
    have h21 : (2 : ℝ) - 1 = 1 := by norm_num
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
    rw [h22, h11, Real.rpow_zero, Real.Gamma_one, div_one, one_mul, h21, Real.rpow_one,
      Real.rpow_one, Real.rpow_two]
    field_simp
    rw [hsq]
    ring
  · have hx' : x ≤ 0 := not_lt.mp hx
    rw [TauCeti.Probability.chiPDF_of_nonpos hx',
      TauCeti.Probability.weibullPDF_of_nonpos hx']

/-- Closed-form cumulative distribution function of the Rayleigh law of scale $\sigma > 0$. -/
@[simp]
theorem cdf_rayleighMeasure_eq {σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    cdf (rayleighMeasure σ) x =
      if x ≤ 0 then 0 else 1 - Real.exp (-x ^ 2 / (2 * σ ^ 2)) := by
  rw [rayleighMeasure_eq_weibullMeasure hσ,
    TauCeti.Probability.cdf_weibullMeasure_eq two_pos (by positivity)]
  split_ifs with hx
  · rfl
  · congr 2
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
    rw [Real.rpow_two, div_pow, mul_pow, hsq]
    ring

/-- The Rayleigh cumulative distribution function vanishes on $(-\infty, 0]$. -/
theorem cdf_rayleighMeasure_of_nonpos {σ : ℝ} (hσ : 0 < σ) {x : ℝ} (hx : x ≤ 0) :
    cdf (rayleighMeasure σ) x = 0 := by
  rw [cdf_rayleighMeasure_eq hσ x, ite_eq_left hx]

/-- On $[0, \infty)$, the Rayleigh cumulative distribution function equals
$1 - \exp(-x^2 / (2\sigma^2))$. -/
theorem cdf_rayleighMeasure_of_nonneg {σ : ℝ} (hσ : 0 < σ) {x : ℝ} (hx : 0 ≤ x) :
    cdf (rayleighMeasure σ) x = 1 - Real.exp (-x ^ 2 / (2 * σ ^ 2)) := by
  rw [cdf_rayleighMeasure_eq hσ x]
  split_ifs with h
  · obtain rfl : x = 0 := le_antisymm h hx
    simp
  · rfl

/-- Every natural power is integrable under `rayleighMeasure σ`. -/
theorem integrable_pow_rayleighMeasure (σ : ℝ) (n : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ n) (rayleighMeasure σ) := by
  rw [rayleighMeasure_def]
  exact TauCeti.Probability.integrable_pow_chiMeasure 2 σ n

/-- The identity function is integrable under `rayleighMeasure σ`. -/
theorem integrable_id_rayleighMeasure (σ : ℝ) :
    Integrable id (rayleighMeasure σ) :=
  (integrable_pow_rayleighMeasure σ 1).congr (ae_of_all _ fun x ↦ by simp)

/-- Expected value $\sigma \sqrt{\pi / 2}$ of the Rayleigh distribution with scale $\sigma > 0$. -/
@[simp]
theorem integral_id_rayleighMeasure {σ : ℝ} (hσ : 0 < σ) :
    ∫ x, x ∂rayleighMeasure σ = σ * Real.sqrt (Real.pi / 2) := by
  rw [rayleighMeasure_def, TauCeti.Probability.integral_id_chiMeasure zero_le_two hσ]
  have h32 : ((2 : ℝ) + 1) / 2 = 1 / 2 + 1 := by norm_num
  have h22 : (2 : ℝ) / 2 = 1 := by norm_num
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  rw [h32, h22, Real.Gamma_add_one one_half_pos.ne', Real.Gamma_one_half_eq, Real.Gamma_one,
    div_one, Real.sqrt_div Real.pi_pos.le]
  field_simp
  rw [hsq]

/-- Second raw moment $2\sigma^2$ of the Rayleigh distribution with scale $\sigma > 0$. -/
theorem integral_sq_rayleighMeasure {σ : ℝ} (hσ : 0 < σ) :
    ∫ x, x ^ 2 ∂rayleighMeasure σ = 2 * σ ^ 2 := by
  rw [rayleighMeasure_def, TauCeti.Probability.integral_sq_chiMeasure zero_le_two hσ]
  ring

/-- Variance $(2 - \pi / 2)\sigma^2$ of the Rayleigh distribution with scale $\sigma > 0$. -/
theorem variance_id_rayleighMeasure {σ : ℝ} (hσ : 0 < σ) :
    variance id (rayleighMeasure σ) = (2 - Real.pi / 2) * σ ^ 2 := by
  let _ := isProbabilityMeasure_rayleighMeasure hσ
  have hLp : MemLp id 2 (rayleighMeasure σ) :=
    (memLp_two_iff_integrable_sq aestronglyMeasurable_id).2
      (integrable_pow_rayleighMeasure σ 2)
  rw [variance_eq_sub hLp]
  simp only [Pi.pow_apply, id_eq, integral_sq_rayleighMeasure hσ,
    integral_id_rayleighMeasure hσ]
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  ring

/-! ### Rayleigh Theta Series, Summability, and Jacobi Theta Representation -/

/-- Shifted Gaussian series $\sum_{k=0}^{\infty} \exp(-(k T_s + \delta)^2 / (2\sigma^2))$
arising in the Rayleigh expected sample count and wait time under an offset policy. -/
noncomputable def rayleighThetaSeries (σ Ts δ : ℝ) : ℝ :=
  ∑' k : ℕ, Real.exp (-((k : ℝ) * Ts + δ) ^ 2 / (2 * σ ^ 2))

/-- Definitional expansion of `rayleighThetaSeries`. -/
theorem rayleighThetaSeries_def (σ Ts δ : ℝ) :
    rayleighThetaSeries σ Ts δ =
      ∑' k : ℕ, Real.exp (-((k : ℝ) * Ts + δ) ^ 2 / (2 * σ ^ 2)) :=
  rfl

/-- Centered Gaussian series $\sum_{k=0}^{\infty} \exp(-k^2 t^2 / (2\sigma^2))$ arising under a
purely periodic sampling policy. -/
noncomputable def rayleighPeriodicSeries (σ t : ℝ) : ℝ :=
  ∑' k : ℕ, Real.exp (-((k : ℝ) ^ 2 * t ^ 2) / (2 * σ ^ 2))

/-- Definitional expansion of `rayleighPeriodicSeries`. -/
theorem rayleighPeriodicSeries_def (σ t : ℝ) :
    rayleighPeriodicSeries σ t =
      ∑' k : ℕ, Real.exp (-((k : ℝ) ^ 2 * t ^ 2) / (2 * σ ^ 2)) :=
  rfl

/-- Closed-form Rayleigh energy penalty
$(\alpha + \beta T_s) \sum_{k=0}^{\infty} \exp(-(k T_s + \delta)^2 / (2\sigma^2)) -
\beta \sigma \sqrt{\pi / 2} + \beta \delta + \alpha$ under policy $\pi = (T_s, \delta)$. -/
noncomputable def rayleighEnergyPenalty (α β σ Ts δ : ℝ) : ℝ :=
  (α + β * Ts) * rayleighThetaSeries σ Ts δ - β * σ * Real.sqrt (Real.pi / 2) + β * δ + α

/-- Definitional expansion of `rayleighEnergyPenalty`. -/
theorem rayleighEnergyPenalty_def (α β σ Ts δ : ℝ) :
    rayleighEnergyPenalty α β σ Ts δ =
      (α + β * Ts) * rayleighThetaSeries σ Ts δ - β * σ * Real.sqrt (Real.pi / 2) + β * δ + α :=
  rfl

/-- Closed-form Rayleigh energy penalty
$(\alpha + \beta T_s) \sum_{k=0}^{\infty} \exp(-k^2 T_s^2 / (2\sigma^2)) -
\beta \sigma \sqrt{\pi / 2}$ under a purely periodic policy $\hat{\pi} = (T_s, T_s)$. -/
noncomputable def rayleighPeriodicPenalty (α β σ Ts : ℝ) : ℝ :=
  (α + β * Ts) * rayleighPeriodicSeries σ Ts - β * σ * Real.sqrt (Real.pi / 2)

/-- Definitional expansion of `rayleighPeriodicPenalty`. -/
theorem rayleighPeriodicPenalty_def (α β σ Ts : ℝ) :
    rayleighPeriodicPenalty α β σ Ts =
      (α + β * Ts) * rayleighPeriodicSeries σ Ts - β * σ * Real.sqrt (Real.pi / 2) :=
  rfl

/-- Summability of the shifted Rayleigh Gaussian series for positive $\sigma$ and $T_s$. -/
theorem summable_rayleighThetaSeries {σ Ts : ℝ} (hσ : 0 < σ) (hTs : 0 < Ts) (δ : ℝ) :
    Summable (fun k : ℕ ↦ Real.exp (-((k : ℝ) * Ts + δ) ^ 2 / (2 * σ ^ 2))) := by
  let r : ℝ := Real.exp (-(Ts ^ 2 / (4 * σ ^ 2)))
  have hr_pos : 0 < r := Real.exp_pos _
  have hr_lt : r < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos (by positivity))
  have hgeom : Summable (fun k : ℕ ↦ Real.exp (δ ^ 2 / (2 * σ ^ 2)) * r ^ k) :=
    (summable_geometric_of_lt_one hr_pos.le hr_lt).mul_left _
  refine Summable.of_nonneg_of_le (fun k ↦ (Real.exp_pos _).le) (fun k ↦ ?_) hgeom
  rw [← Real.exp_nat_mul, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have hk_sq : (k : ℝ) ≤ (k : ℝ) ^ 2 := by
    exact_mod_cast (show k ≤ k ^ 2 by nlinarith)
  have hquad : Ts ^ 2 / 2 * (k : ℝ) ^ 2 - δ ^ 2 ≤ ((k : ℝ) * Ts + δ) ^ 2 := by
    have hsq : 0 ≤ ((k : ℝ) * Ts + 2 * δ) ^ 2 := sq_nonneg _
    linarith
  have hlin : Ts ^ 2 / 2 * (k : ℝ) - δ ^ 2 ≤ ((k : ℝ) * Ts + δ) ^ 2 := by
    have h1 : Ts ^ 2 / 2 * (k : ℝ) ≤ Ts ^ 2 / 2 * (k : ℝ) ^ 2 := by
      gcongr
    linarith
  have hden : (0 : ℝ) < 2 * σ ^ 2 := by positivity
  rw [div_le_iff₀ hden]
  calc
    -((k : ℝ) * Ts + δ) ^ 2
      ≤ -(Ts ^ 2 / 2 * (k : ℝ) - δ ^ 2) := neg_le_neg hlin
    _ = (δ ^ 2 / (2 * σ ^ 2) + (k : ℝ) * -(Ts ^ 2 / (4 * σ ^ 2))) * (2 * σ ^ 2) := by
        field_simp
        ring

/-- Summability of polynomial-weighted terms $k^m \exp(-k^2 t^2 / (2\sigma^2))$ for every
$m \in \mathbb{N}$ when $\sigma > 0$ and $t > 0$. -/
theorem summable_pow_mul_rayleighPeriodicSeries {σ t : ℝ} (hσ : 0 < σ) (ht : 0 < t) (m : ℕ) :
    Summable (fun k : ℕ ↦ (k : ℝ) ^ m * Real.exp (-((k : ℝ) ^ 2 * t ^ 2) / (2 * σ ^ 2))) := by
  let r : ℝ := Real.exp (-(t ^ 2 / (2 * σ ^ 2)))
  have hr_pos : 0 < r := Real.exp_pos _
  have hr_lt : r < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos (by positivity))
  have hnorm : ‖r‖ < 1 := by
    rwa [Real.norm_of_nonneg hr_pos.le]
  have hgeom : Summable (fun k : ℕ ↦ (k : ℝ) ^ m * r ^ k) :=
    summable_pow_mul_geometric_of_norm_lt_one m hnorm
  refine Summable.of_nonneg_of_le (fun k ↦ by positivity) (fun k ↦ ?_) hgeom
  gcongr
  rw [← Real.exp_nat_mul]
  refine Real.exp_le_exp.mpr ?_
  have hk_sq : (k : ℝ) ≤ (k : ℝ) ^ 2 := by
    exact_mod_cast (show k ≤ k ^ 2 by nlinarith)
  have hden : (0 : ℝ) < 2 * σ ^ 2 := by positivity
  rw [div_le_iff₀ hden]
  calc
    -((k : ℝ) ^ 2 * t ^ 2)
      ≤ -((k : ℝ) * t ^ 2) := by gcongr
    _ = (k : ℝ) * -(t ^ 2 / (2 * σ ^ 2)) * (2 * σ ^ 2) := by field_simp

/-- Summability of the centered Rayleigh Gaussian series for positive $\sigma$ and $t$. -/
theorem summable_rayleighPeriodicSeries {σ t : ℝ} (hσ : 0 < σ) (ht : 0 < t) :
    Summable (fun k : ℕ ↦ Real.exp (-((k : ℝ) ^ 2 * t ^ 2) / (2 * σ ^ 2))) := by
  simpa only [pow_zero, one_mul] using summable_pow_mul_rayleighPeriodicSeries hσ ht 0

/-- Positivity of `rayleighThetaSeries` for positive $\sigma$ and $T_s$. -/
theorem rayleighThetaSeries_pos {σ Ts : ℝ} (hσ : 0 < σ) (hTs : 0 < Ts) (δ : ℝ) :
    0 < rayleighThetaSeries σ Ts δ := by
  rw [rayleighThetaSeries_def]
  exact (summable_rayleighThetaSeries hσ hTs δ).tsum_pos
    (fun k ↦ (Real.exp_pos _).le) 0 (Real.exp_pos _)

/-- Decomposition of `rayleighPeriodicSeries σ Ts` into its $k = 0$ unit term plus
`rayleighThetaSeries σ Ts Ts`. -/
theorem rayleighPeriodicSeries_eq_one_add {σ Ts : ℝ} (hσ : 0 < σ) (hTs : 0 < Ts) :
    rayleighPeriodicSeries σ Ts = 1 + rayleighThetaSeries σ Ts Ts := by
  rw [rayleighPeriodicSeries_def,
    (summable_rayleighPeriodicSeries hσ hTs).tsum_eq_zero_add,
    rayleighThetaSeries_def]
  simp only [CharP.cast_eq_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_mul, neg_zero, zero_div, Real.exp_zero]
  congr 1
  refine tsum_congr fun k ↦ ?_
  congr 1
  push_cast
  ring

/-- Periodic specialization of `rayleighThetaSeries` at $\delta = T_s$. -/
theorem rayleighThetaSeries_periodic {σ Ts : ℝ} (hσ : 0 < σ) (hTs : 0 < Ts) :
    rayleighThetaSeries σ Ts Ts = rayleighPeriodicSeries σ Ts - 1 := by
  linarith [rayleighPeriodicSeries_eq_one_add hσ hTs]

/-- Strict lower bound $1 < \mathrm{rayleighPeriodicSeries}\,\sigma\,t$ for $\sigma > 0$ and
$t > 0$. -/
theorem one_lt_rayleighPeriodicSeries {σ t : ℝ} (hσ : 0 < σ) (ht : 0 < t) :
    1 < rayleighPeriodicSeries σ t := by
  rw [rayleighPeriodicSeries_eq_one_add hσ ht]
  linarith [rayleighThetaSeries_pos hσ ht t]

/-- Consistency of `rayleighEnergyPenalty` and `rayleighPeriodicPenalty` at $\delta = T_s$. -/
theorem rayleighEnergyPenalty_periodic (α β : ℝ) {σ Ts : ℝ} (hσ : 0 < σ) (hTs : 0 < Ts) :
    rayleighEnergyPenalty α β σ Ts Ts = rayleighPeriodicPenalty α β σ Ts := by
  rw [rayleighEnergyPenalty_def, rayleighPeriodicPenalty_def,
    rayleighThetaSeries_periodic hσ hTs]
  ring

/-- Shifted Rayleigh series at an integer multiple $\delta = n T_s$ of the sampling interval. -/
theorem rayleighThetaSeries_nat_mul (σ Ts : ℝ) (n : ℕ) :
    rayleighThetaSeries σ Ts ((n : ℝ) * Ts) =
      ∑' k : ℕ, Real.exp (-(((k + n : ℕ) : ℝ) ^ 2 * Ts ^ 2) / (2 * σ ^ 2)) := by
  rw [rayleighThetaSeries_def]
  refine tsum_congr fun k ↦ ?_
  congr 1
  push_cast
  ring

/-- Expression for `rayleighPeriodicSeries σ t` in terms of Mathlib's `jacobiTheta` function at
$\tau = i t^2 / (2 \pi \sigma^2)$. -/
theorem rayleighPeriodicSeries_eq_jacobiTheta {σ t : ℝ} (hσ : 0 < σ) (ht : 0 < t) :
    rayleighPeriodicSeries σ t =
      (1 + (jacobiTheta (Complex.I * (t ^ 2 / (2 * Real.pi * σ ^ 2)))).re) / 2 := by
  have hτ_eq :
      Complex.I * ((t : ℂ) ^ 2 / (2 * (Real.pi : ℂ) * (σ : ℂ) ^ 2)) =
        Complex.I * ((t ^ 2 / (2 * Real.pi * σ ^ 2) : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [hτ_eq]
  let τ : ℂ := Complex.I * ((t ^ 2 / (2 * Real.pi * σ ^ 2) : ℝ) : ℂ)
  have hτ : 0 < τ.im := by
    simp only [τ, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add,
      Complex.ofReal_re]
    positivity
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  let f : ℕ → ℝ := fun n ↦ Real.exp (-(((n + 1 : ℕ) : ℝ) ^ 2 * t ^ 2) / (2 * σ ^ 2))
  have hfsumm : Summable f := by
    have hs := (summable_nat_add_iff 1).2 (summable_rayleighPeriodicSeries hσ ht)
    refine hs.congr fun n ↦ ?_
    simp [f]
  have hterm : ∀ n : ℕ,
      Complex.exp (Real.pi * Complex.I * ((n : ℂ) + 1) ^ 2 * τ) = (f n : ℂ) := by
    intro n
    dsimp only [τ, f]
    rw [Complex.ofReal_exp]
    congr 1
    push_cast
    calc
      (Real.pi : ℂ) * Complex.I * ((n : ℂ) + 1) ^ 2 *
          (Complex.I * ((t : ℂ) ^ 2 / (2 * (Real.pi : ℂ) * (σ : ℂ) ^ 2)))
        = (Complex.I * Complex.I) * ((Real.pi : ℂ) / (Real.pi : ℂ)) *
            (((n : ℂ) + 1) ^ 2 * (t : ℂ) ^ 2 / (2 * (σ : ℂ) ^ 2)) := by ring
      _ = -(((n : ℂ) + 1) ^ 2 * (t : ℂ) ^ 2) / (2 * (σ : ℂ) ^ 2) := by
          rw [Complex.I_mul_I, div_self hpi]
          ring
  have htheta : jacobiTheta τ = ((1 + 2 * ∑' n : ℕ, f n : ℝ) : ℂ) := by
    rw [jacobiTheta_eq_tsum_nat hτ]
    simp_rw [hterm, ← Complex.ofReal_tsum]
    push_cast
    rfl
  have hre : (jacobiTheta τ).re = 1 + 2 * ∑' n : ℕ, f n := by
    rw [htheta, Complex.ofReal_re]
  have hseries : rayleighPeriodicSeries σ t = 1 + ∑' n : ℕ, f n := by
    rw [rayleighPeriodicSeries_eq_one_add hσ ht, rayleighThetaSeries_def]
    congr 1
    refine tsum_congr fun n ↦ ?_
    dsimp only [f]
    congr 1
    push_cast
    ring
  change rayleighPeriodicSeries σ t = (1 + (jacobiTheta τ).re) / 2
  linarith

/-- Expression for `rayleighPeriodicPenalty α β σ Ts` in terms of `jacobiTheta`. -/
theorem rayleighPeriodicPenalty_eq_jacobiTheta (α β : ℝ) {σ Ts : ℝ}
    (hσ : 0 < σ) (hTs : 0 < Ts) :
    rayleighPeriodicPenalty α β σ Ts =
      (α + β * Ts) *
        ((1 + (jacobiTheta (Complex.I * (Ts ^ 2 / (2 * Real.pi * σ ^ 2)))).re) / 2) -
        β * σ * Real.sqrt (Real.pi / 2) := by
  rw [rayleighPeriodicPenalty_def, rayleighPeriodicSeries_eq_jacobiTheta hσ hTs]

/-! ### Probabilistic Bridges for Rayleigh TTE -/

/-- Closed-form expected sample count
$\mathbb{E}[\mathcal{S}] = 1 + \sum_{k=0}^{\infty} \exp(-(k T_s + \delta)^2 / (2\sigma^2))$
for a Rayleigh-distributed TTE under policy $\pi = (T_s, \delta)$. -/
theorem integral_sampleCount_rayleighMeasure (π : SamplingPolicy)
    {Ω : Type*} [MeasurableSpace Ω] {T : Ω → ℝ} {P : Measure Ω} {σ : ℝ}
    [IsProbabilityMeasure P] (hT : HasLaw T (rayleighMeasure σ) P) :
    ∫ ω, (sampleCount π (T ω) : ℝ) ∂P =
      1 + rayleighThetaSeries σ π.Ts π.offset := by
  have hσ : 0 < σ := pos_of_hasLaw_rayleighMeasure hT
  have hterm : ∀ k : ℕ,
      1 - cdf (rayleighMeasure σ) ((k : ℝ) * π.Ts + π.offset) =
        Real.exp (-((k : ℝ) * π.Ts + π.offset) ^ 2 / (2 * σ ^ 2)) := by
    intro k
    have hk_pos : 0 ≤ (k : ℝ) * π.Ts + π.offset := by
      have h1 : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
      have h2 : 0 ≤ π.Ts := π.ts_pos.le
      have h3 : 0 ≤ π.offset := π.offset_pos.le
      positivity
    rw [cdf_rayleighMeasure_of_nonneg hσ hk_pos]
    ring
  have hsumm : Summable (fun k : ℕ ↦ 1 - cdf (rayleighMeasure σ) ((k : ℝ) * π.Ts + π.offset)) := by
    simp_rw [hterm]
    exact summable_rayleighThetaSeries hσ π.ts_pos π.offset
  rw [integral_sampleCount_eq_tsum_one_sub_cdf π hT hsumm, rayleighThetaSeries_def]
  simp_rw [hterm]

/-- Closed-form expected sample count
$\mathbb{E}[\mathcal{S}] = \sum_{k=0}^{\infty} \exp(-k^2 T_s^2 / (2\sigma^2))$
for a Rayleigh-distributed TTE under a purely periodic policy $\hat{\pi} = (T_s, T_s)$. -/
theorem integral_sampleCount_rayleighMeasure_periodic (Ts : ℝ) (hTs : 0 < Ts)
    {Ω : Type*} [MeasurableSpace Ω] {T : Ω → ℝ} {P : Measure Ω} {σ : ℝ}
    [IsProbabilityMeasure P] (hT : HasLaw T (rayleighMeasure σ) P) :
    ∫ ω, (sampleCount (SamplingPolicy.periodic Ts hTs) (T ω) : ℝ) ∂P =
      rayleighPeriodicSeries σ Ts := by
  have hσ : 0 < σ := pos_of_hasLaw_rayleighMeasure hT
  rw [integral_sampleCount_rayleighMeasure (SamplingPolicy.periodic Ts hTs) hT,
    SamplingPolicy.periodic_Ts, SamplingPolicy.periodic_offset,
    ← rayleighPeriodicSeries_eq_one_add hσ hTs]

private lemma intervalIntegral_gaussian_Ioi_rayleigh {σ : ℝ} (hσ : 0 < σ) :
    ∫ u in Ioi (0 : ℝ), Real.exp (-u ^ 2 / (2 * σ ^ 2)) =
      σ * Real.sqrt (Real.pi / 2) := by
  have hfn : (fun u : ℝ ↦ Real.exp (-u ^ 2 / (2 * σ ^ 2))) =
      fun u : ℝ ↦ Real.exp (-(1 / (2 * σ ^ 2)) * u ^ 2) := by
    ext u
    congr 1
    ring
  rw [hfn, integral_gaussian_Ioi (1 / (2 * σ ^ 2))]
  have hsqrt : Real.sqrt (Real.pi / (1 / (2 * σ ^ 2))) =
      2 * σ * Real.sqrt (Real.pi / 2) := by
    have hpi : Real.pi / (1 / (2 * σ ^ 2)) = (2 * σ) ^ 2 * (Real.pi / 2) := by
      field_simp
    rw [hpi, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  rw [hsqrt]
  ring

/-- Closed-form expected wait time
$\mathbb{E}[\mathcal{W}] = \delta + T_s \sum_{k=0}^{\infty}
\exp(-(k T_s + \delta)^2 / (2\sigma^2)) - \sigma \sqrt{\pi / 2}$
for a Rayleigh-distributed TTE under policy $\pi = (T_s, \delta)$. -/
theorem integral_waitTime_rayleighMeasure (π : SamplingPolicy)
    {Ω : Type*} [MeasurableSpace Ω] {T : Ω → ℝ} {P : Measure Ω} {σ : ℝ}
    [IsProbabilityMeasure P] (hT : HasLaw T (rayleighMeasure σ) P) :
    ∫ ω, waitTime π (T ω) ∂P =
      π.offset + π.Ts * rayleighThetaSeries σ π.Ts π.offset - σ * Real.sqrt (Real.pi / 2) := by
  have hσ : 0 < σ := pos_of_hasLaw_rayleighMeasure hT
  rw [integral_waitTime_eq π hT (ae_pos_rayleighMeasure σ)]
  let g : ℝ → ℝ := fun u ↦ Real.exp (-u ^ 2 / (2 * σ ^ 2))
  have hg_cont : Continuous g := by fun_prop
  let I : ℕ → ℝ := fun k ↦
    ∫ u in ((k : ℝ) * π.Ts + π.offset - π.Ts)..((k : ℝ) * π.Ts + π.offset), g u
  have hterm : ∀ k : ℕ,
      (∫ w in (0 : ℝ)..π.Ts,
        (cdf (rayleighMeasure σ) ((k : ℝ) * π.Ts + π.offset) -
          cdf (rayleighMeasure σ) ((k : ℝ) * π.Ts + π.offset - w))) =
        I k - π.Ts * g ((k : ℝ) * π.Ts + π.offset) := by
    intro k
    have hcongr : EqOn
        (fun w ↦ cdf (rayleighMeasure σ) ((k : ℝ) * π.Ts + π.offset) -
          cdf (rayleighMeasure σ) ((k : ℝ) * π.Ts + π.offset - w))
        (fun w ↦ g ((k : ℝ) * π.Ts + π.offset - w) - g ((k : ℝ) * π.Ts + π.offset))
        (Set.uIcc 0 π.Ts) := by
      intro w hw
      rw [Set.uIcc_of_le π.ts_pos.le] at hw
      have hk1 : 0 ≤ (k : ℝ) * π.Ts + π.offset := by
        have h1 : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
        have h2 : 0 ≤ π.Ts := π.ts_pos.le
        have h3 : 0 ≤ π.offset := π.offset_pos.le
        positivity
      have hk2 : 0 ≤ (k : ℝ) * π.Ts + π.offset - w := by
        have h1 : 0 ≤ (k : ℝ) * π.Ts := mul_nonneg (Nat.cast_nonneg k) π.ts_pos.le
        linarith [hw.2, π.ts_le_offset]
      dsimp only
      rw [cdf_rayleighMeasure_of_nonneg hσ hk1, cdf_rayleighMeasure_of_nonneg hσ hk2]
      dsimp only [g]
      ring
    rw [intervalIntegral.integral_congr hcongr]
    have hi1 : IntervalIntegrable (fun w ↦ g ((k : ℝ) * π.Ts + π.offset - w)) volume 0 π.Ts :=
      (hg_cont.comp (continuous_const.sub continuous_id)).intervalIntegrable 0 π.Ts
    have hi2 : IntervalIntegrable (fun _ : ℝ ↦ g ((k : ℝ) * π.Ts + π.offset)) volume 0 π.Ts :=
      intervalIntegrable_const
    rw [intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const, smul_eq_mul,
      sub_zero, intervalIntegral.integral_comp_sub_left g ((k : ℝ) * π.Ts + π.offset), sub_zero]
  have hc_summ : Summable (fun k : ℕ ↦ π.Ts * g ((k : ℝ) * π.Ts + π.offset)) :=
    (summable_rayleighThetaSeries hσ π.ts_pos π.offset).mul_left π.Ts
  have hI_succ_summ : Summable (fun m : ℕ ↦ I (m + 1)) := by
    refine Summable.of_nonneg_of_le (fun m ↦ ?_) (fun m ↦ ?_) hc_summ
    · dsimp only [I]
      have hle : ((m + 1 : ℕ) : ℝ) * π.Ts + π.offset - π.Ts ≤
          ((m + 1 : ℕ) : ℝ) * π.Ts + π.offset := by
        linarith [π.ts_pos]
      exact intervalIntegral.integral_nonneg hle fun u _ ↦ (Real.exp_pos _).le
    · dsimp only [I]
      have ha : ((m + 1 : ℕ) : ℝ) * π.Ts + π.offset - π.Ts = (m : ℝ) * π.Ts + π.offset := by
        push_cast
        ring
      rw [ha]
      have hle : (m : ℝ) * π.Ts + π.offset ≤ ((m + 1 : ℕ) : ℝ) * π.Ts + π.offset := by
        push_cast
        linarith [π.ts_pos]
      have ha_nn : 0 ≤ (m : ℝ) * π.Ts + π.offset := by
        have h1 : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
        have h2 : 0 ≤ π.Ts := π.ts_pos.le
        have h3 : 0 ≤ π.offset := π.offset_pos.le
        positivity
      have hmono : ∀ u ∈ Set.Icc ((m : ℝ) * π.Ts + π.offset)
          (((m + 1 : ℕ) : ℝ) * π.Ts + π.offset),
          g u ≤ g ((m : ℝ) * π.Ts + π.offset) := by
        intro u hu
        dsimp only [g]
        refine Real.exp_le_exp.mpr ?_
        have hsq : ((m : ℝ) * π.Ts + π.offset) ^ 2 ≤ u ^ 2 := by
          nlinarith [hu.1]
        have hden : (0 : ℝ) < 2 * σ ^ 2 := by positivity
        exact div_le_div_of_nonneg_right (neg_le_neg hsq) hden.le
      have hbound := intervalIntegral.integral_mono_on (μ := volume) hle
        (hg_cont.intervalIntegrable _ _) intervalIntegrable_const hmono
      rw [intervalIntegral.integral_const, smul_eq_mul] at hbound
      have hdiff : ((m + 1 : ℕ) : ℝ) * π.Ts + π.offset - ((m : ℝ) * π.Ts + π.offset) = π.Ts := by
        push_cast
        ring
      rwa [hdiff] at hbound
  have hI_summ : Summable I := (summable_nat_add_iff 1).1 hI_succ_summ
  have htsum_split :
      (∑' k : ℕ, ∫ w in (0 : ℝ)..π.Ts,
        (cdf (rayleighMeasure σ) ((k : ℝ) * π.Ts + π.offset) -
          cdf (rayleighMeasure σ) ((k : ℝ) * π.Ts + π.offset - w))) =
        (∑' k : ℕ, I k) - π.Ts * rayleighThetaSeries σ π.Ts π.offset := by
    simp_rw [hterm]
    rw [hI_summ.tsum_sub hc_summ,
      (summable_rayleighThetaSeries hσ π.ts_pos π.offset).tsum_mul_left π.Ts,
      rayleighThetaSeries_def]
  have hsec :
      (∫ w in π.Ts..π.offset, cdf (rayleighMeasure σ) (π.offset - w)) =
        π.offset - π.Ts - ∫ u in (0 : ℝ)..(π.offset - π.Ts), g u := by
    have hcongr : EqOn (fun w ↦ cdf (rayleighMeasure σ) (π.offset - w))
        (fun w ↦ 1 - g (π.offset - w)) (Set.uIcc π.Ts π.offset) := by
      intro w hw
      rw [Set.uIcc_of_le π.ts_le_offset] at hw
      dsimp only
      rw [cdf_rayleighMeasure_of_nonneg hσ (sub_nonneg.mpr hw.2)]
    have hi_sub :
        (∫ w in π.Ts..π.offset, (1 - g (π.offset - w))) =
          (∫ _w in π.Ts..π.offset, (1 : ℝ)) -
            ∫ w in π.Ts..π.offset, g (π.offset - w) :=
      intervalIntegral.integral_sub intervalIntegrable_const
        ((hg_cont.comp (continuous_const.sub continuous_id)).intervalIntegrable _ _)
    have hcomp : (∫ w in π.Ts..π.offset, g (π.offset - w)) =
        ∫ u in (0 : ℝ)..(π.offset - π.Ts), g u := by
      simpa only [sub_self] using
        intervalIntegral.integral_comp_sub_left g π.offset (a := π.Ts) (b := π.offset)
    rw [intervalIntegral.integral_congr hcongr, hi_sub, intervalIntegral.integral_const,
      smul_eq_mul, mul_one, hcomp]
  have htail_I :
      (∫ u in (0 : ℝ)..π.offset, g u) + ∑' m : ℕ, I (m + 1) =
        ∫ u in Ioi (0 : ℝ), g u := by
    have hpart : ∀ N : ℕ,
        (∫ u in (0 : ℝ)..π.offset, g u) + ∑ m ∈ Finset.range N, I (m + 1) =
          ∫ u in (0 : ℝ)..((N : ℝ) * π.Ts + π.offset), g u := by
      intro N
      induction N with
      | zero => simp
      | succ N ih =>
        rw [Finset.sum_range_succ, ← add_assoc, ih]
        dsimp only [I]
        have ha : ((N + 1 : ℕ) : ℝ) * π.Ts + π.offset - π.Ts =
            (N : ℝ) * π.Ts + π.offset := by
          push_cast
          ring
        rw [ha]
        exact intervalIntegral.integral_add_adjacent_intervals
          (hg_cont.intervalIntegrable _ _) (hg_cont.intervalIntegrable _ _)
    have ht1 : Tendsto (fun N : ℕ ↦
        (∫ u in (0 : ℝ)..π.offset, g u) + ∑ m ∈ Finset.range N, I (m + 1))
        atTop (𝓝 ((∫ u in (0 : ℝ)..π.offset, g u) + ∑' m : ℕ, I (m + 1))) :=
      tendsto_const_nhds.add hI_succ_summ.hasSum.tendsto_sum_nat
    have hint_Ioi : IntegrableOn g (Ioi 0) := by
      have hfn : g = fun u : ℝ ↦ Real.exp (-(1 / (2 * σ ^ 2)) * u ^ 2) := by
        ext u
        dsimp only [g]
        congr 1
        ring
      rw [hfn]
      exact integrableOn_Ioi_exp_neg_mul_sq_iff.2 (by positivity)
    have htend_b : Tendsto (fun N : ℕ ↦ (N : ℝ) * π.Ts + π.offset) atTop atTop :=
      (tendsto_natCast_atTop_atTop.atTop_mul_const π.ts_pos).atTop_add tendsto_const_nhds
    have ht2 : Tendsto (fun N : ℕ ↦ ∫ u in (0 : ℝ)..((N : ℝ) * π.Ts + π.offset), g u)
        atTop (𝓝 (∫ u in Ioi (0 : ℝ), g u)) :=
      intervalIntegral_tendsto_integral_Ioi 0 hint_Ioi htend_b
    simp_rw [hpart] at ht1
    exact tendsto_nhds_unique ht1 ht2
  have hfull_int :
      (∫ u in (0 : ℝ)..(π.offset - π.Ts), g u) + ∑' k : ℕ, I k =
        σ * Real.sqrt (Real.pi / 2) := by
    rw [hI_summ.tsum_eq_zero_add]
    have h0 : I 0 = ∫ u in (π.offset - π.Ts)..π.offset, g u := by
      simp [I]
    rw [← add_assoc, h0, intervalIntegral.integral_add_adjacent_intervals
        (hg_cont.intervalIntegrable _ _) (hg_cont.intervalIntegrable _ _),
      htail_I]
    exact intervalIntegral_gaussian_Ioi_rayleigh hσ
  rw [htsum_split, hsec]
  linarith

/-- Closed-form expected wait time
$\mathbb{E}[\mathcal{W}] = T_s \sum_{k=0}^{\infty} \exp(-(k T_s)^2 / (2\sigma^2)) -
\sigma \sqrt{\pi / 2}$ for a Rayleigh-distributed TTE under a purely periodic policy
$\hat{\pi} = (T_s, T_s)$. -/
theorem integral_waitTime_rayleighMeasure_periodic (Ts : ℝ) (hTs : 0 < Ts)
    {Ω : Type*} [MeasurableSpace Ω] {T : Ω → ℝ} {P : Measure Ω} {σ : ℝ}
    [IsProbabilityMeasure P] (hT : HasLaw T (rayleighMeasure σ) P) :
    ∫ ω, waitTime (SamplingPolicy.periodic Ts hTs) (T ω) ∂P =
      Ts * rayleighPeriodicSeries σ Ts - σ * Real.sqrt (Real.pi / 2) := by
  have hσ : 0 < σ := pos_of_hasLaw_rayleighMeasure hT
  rw [integral_waitTime_rayleighMeasure (SamplingPolicy.periodic Ts hTs) hT,
    SamplingPolicy.periodic_Ts, SamplingPolicy.periodic_offset,
    rayleighPeriodicSeries_eq_one_add hσ hTs]
  ring

/-- Closed-form energy penalty $\mathcal{E}(T_s, \delta)$ for a Rayleigh-distributed TTE under
policy $\pi = (T_s, \delta)$. -/
theorem energyPenalty_rayleighMeasure_offset (α β : ℝ) (π : SamplingPolicy)
    {Ω : Type*} [MeasurableSpace Ω] {T : Ω → ℝ} {P : Measure Ω} {σ : ℝ}
    [IsProbabilityMeasure P] (hT : HasLaw T (rayleighMeasure σ) P) :
    energyPenalty α β π T P = rayleighEnergyPenalty α β σ π.Ts π.offset := by
  rw [energyPenalty_def, integral_sampleCount_rayleighMeasure π hT,
    integral_waitTime_rayleighMeasure π hT, rayleighEnergyPenalty_def]
  ring

/-- Closed-form energy penalty $\mathcal{E}(T_s)$ for a Rayleigh-distributed TTE under a purely
periodic policy $\hat{\pi} = (T_s, T_s)$. -/
theorem energyPenalty_rayleighMeasure (α β Ts : ℝ) (hTs : 0 < Ts)
    {Ω : Type*} [MeasurableSpace Ω] {T : Ω → ℝ} {P : Measure Ω} {σ : ℝ}
    [IsProbabilityMeasure P] (hT : HasLaw T (rayleighMeasure σ) P) :
    energyPenalty α β (SamplingPolicy.periodic Ts hTs) T P =
      rayleighPeriodicPenalty α β σ Ts := by
  have hσ : 0 < σ := pos_of_hasLaw_rayleighMeasure hT
  rw [energyPenalty_rayleighMeasure_offset α β (SamplingPolicy.periodic Ts hTs) hT,
    SamplingPolicy.periodic_Ts, SamplingPolicy.periodic_offset,
    rayleighEnergyPenalty_periodic α β hσ hTs]

/-- Closed-form physical system energy penalty for a Rayleigh-distributed TTE under policy
$\pi = (T_s, \delta)$. -/
theorem systemEnergyPenalty_rayleighMeasure_offset (sys : FeedbackSystemParams)
    (π : SamplingPolicy) {Ω : Type*} [MeasurableSpace Ω] {T : Ω → ℝ} {P : Measure Ω} {σ : ℝ}
    [IsProbabilityMeasure P] (hT : HasLaw T (rayleighMeasure σ) P) :
    systemEnergyPenalty sys π T P =
      rayleighEnergyPenalty sys.sampleWeight sys.waitWeight σ π.Ts π.offset := by
  rw [systemEnergyPenalty_def, energyPenalty_rayleighMeasure_offset]
  exact hT

/-- Closed-form physical system energy penalty for a Rayleigh-distributed TTE under a purely
periodic policy $\hat{\pi} = (T_s, T_s)$. -/
theorem systemEnergyPenalty_rayleighMeasure (sys : FeedbackSystemParams)
    (Ts : ℝ) (hTs : 0 < Ts) {Ω : Type*} [MeasurableSpace Ω] {T : Ω → ℝ} {P : Measure Ω} {σ : ℝ}
    [IsProbabilityMeasure P] (hT : HasLaw T (rayleighMeasure σ) P) :
    systemEnergyPenalty sys (SamplingPolicy.periodic Ts hTs) T P =
      rayleighPeriodicPenalty sys.sampleWeight sys.waitWeight σ Ts := by
  rw [systemEnergyPenalty_def, energyPenalty_rayleighMeasure]
  exact hT

/-- Closed-form expected total cycle energy for a Rayleigh-distributed TTE under policy
$\pi = (T_s, \delta)$. -/
theorem expectedCycleEnergy_rayleighMeasure_offset (sys : FeedbackSystemParams)
    (π : SamplingPolicy) {Ω : Type*} [MeasurableSpace Ω] {T : Ω → ℝ} {P : Measure Ω} {σ : ℝ}
    [IsProbabilityMeasure P] (hT : HasLaw T (rayleighMeasure σ) P) :
    expectedCycleEnergy sys π T P =
      rayleighEnergyPenalty sys.sampleWeight sys.waitWeight σ π.Ts π.offset +
        (σ * Real.sqrt (Real.pi / 2) + sys.commDelay + sys.procDelay) * sys.idlePower +
        sys.commDelay * sys.commPower := by
  have hσ : 0 < σ := pos_of_hasLaw_rayleighMeasure hT
  have hTint : Integrable T P :=
    (integrable_map_measure aestronglyMeasurable_id hT.aemeasurable).1
      (by rw [hT.map_eq]; exact integrable_id_rayleighMeasure σ)
  have hmap : ∫ ω, T ω ∂P = ∫ x, x ∂Measure.map T P :=
    (integral_map hT.aemeasurable aestronglyMeasurable_id).symm
  have hmean : ∫ ω, T ω ∂P = σ * Real.sqrt (Real.pi / 2) := by
    rw [hmap, hT.map_eq, integral_id_rayleighMeasure hσ]
  rw [expectedCycleEnergy_eq_of_hasLaw sys π hT (ae_pos_rayleighMeasure σ) hTint,
    systemEnergyPenalty_rayleighMeasure_offset sys π hT, hmean]

/-- Closed-form expected total cycle energy for a Rayleigh-distributed TTE under a purely
periodic policy $\hat{\pi} = (T_s, T_s)$. -/
theorem expectedCycleEnergy_rayleighMeasure (sys : FeedbackSystemParams)
    (Ts : ℝ) (hTs : 0 < Ts) {Ω : Type*} [MeasurableSpace Ω] {T : Ω → ℝ} {P : Measure Ω} {σ : ℝ}
    [IsProbabilityMeasure P] (hT : HasLaw T (rayleighMeasure σ) P) :
    expectedCycleEnergy sys (SamplingPolicy.periodic Ts hTs) T P =
      rayleighPeriodicPenalty sys.sampleWeight sys.waitWeight σ Ts +
        (σ * Real.sqrt (Real.pi / 2) + sys.commDelay + sys.procDelay) * sys.idlePower +
        sys.commDelay * sys.commPower := by
  have hσ : 0 < σ := pos_of_hasLaw_rayleighMeasure hT
  rw [expectedCycleEnergy_rayleighMeasure_offset sys (SamplingPolicy.periodic Ts hTs) hT,
    SamplingPolicy.periodic_Ts, SamplingPolicy.periodic_offset,
    rayleighEnergyPenalty_periodic sys.sampleWeight sys.waitWeight hσ hTs]

/-! ### Poisson Summation Identities and Counterexample -/

/-- Two-sided Gaussian Poisson summation identity for $\sigma > 0$ and $t > 0$:
$\sum_{k \in \mathbb{Z}} \exp(-k^2 t^2 / (2\sigma^2)) =
\sqrt{2\pi}\,\frac{\sigma}{t} \sum_{k \in \mathbb{Z}}
\exp(-k^2 (2\pi\sigma^2 / t)^2 / (2\sigma^2))$. -/
theorem tsum_int_exp_neg_sq_div_eq {σ t : ℝ} (hσ : 0 < σ) (ht : 0 < t) :
    (∑' k : ℤ, Real.exp (-((k : ℝ) ^ 2 * t ^ 2) / (2 * σ ^ 2))) =
      Real.sqrt (2 * Real.pi) * (σ / t) *
        ∑' k : ℤ, Real.exp (-((k : ℝ) ^ 2 * (2 * Real.pi * σ ^ 2 / t) ^ 2) / (2 * σ ^ 2)) := by
  let a : ℝ := t ^ 2 / (2 * Real.pi * σ ^ 2)
  have ha : 0 < a := by positivity
  have hpois := Real.tsum_exp_neg_mul_int_sq ha
  have hlhs : (∑' n : ℤ, Real.exp (-Real.pi * a * (n : ℝ) ^ 2)) =
      ∑' k : ℤ, Real.exp (-((k : ℝ) ^ 2 * t ^ 2) / (2 * σ ^ 2)) := by
    refine tsum_congr fun k ↦ ?_
    congr 1
    dsimp only [a]
    field_simp
  have hrhs : (∑' n : ℤ, Real.exp (-Real.pi / a * (n : ℝ) ^ 2)) =
      ∑' k : ℤ, Real.exp (-((k : ℝ) ^ 2 * (2 * Real.pi * σ ^ 2 / t) ^ 2) / (2 * σ ^ 2)) := by
    refine tsum_congr fun k ↦ ?_
    congr 1
    dsimp only [a]
    field_simp
  have hpref : (1 : ℝ) / a ^ (1 / 2 : ℝ) = Real.sqrt (2 * Real.pi) * (σ / t) := by
    rw [← Real.sqrt_eq_rpow a]
    have ha_sq : a = (t / (Real.sqrt (2 * Real.pi) * σ)) ^ 2 := by
      dsimp only [a]
      rw [div_pow, mul_pow, Real.sq_sqrt (by positivity)]
    rw [ha_sq, Real.sqrt_sq (by positivity)]
    field_simp
  rwa [hlhs, hrhs, hpref] at hpois

private lemma tsum_int_even_eq_two_mul_tsum_nat_sub {g : ℝ → ℝ}
    (heven : ∀ x : ℝ, g (-x) = g x) (hsumm : Summable (fun n : ℕ ↦ g n)) :
    (∑' k : ℤ, g k) = 2 * (∑' n : ℕ, g n) - g 0 := by
  have hsucc : HasSum (fun n : ℕ ↦ g ((n + 1 : ℕ) : ℝ)) ((∑' n : ℕ, g n) - g 0) := by
    simpa only [Finset.sum_range_one, Nat.cast_zero] using
      (hasSum_nat_add_iff' 1).2 hsumm.hasSum
  let f : ℤ → ℝ := fun k ↦ g k
  have hneg : HasSum (fun n : ℕ ↦ f (-(n + 1))) ((∑' n : ℕ, g n) - g 0) := by
    refine hsucc.congr_fun fun n ↦ ?_
    dsimp only [f]
    rw [Int.cast_neg, Int.cast_add, Int.cast_natCast, Int.cast_one, ← Nat.cast_add_one,
      heven ((n + 1 : ℕ) : ℝ)]
  have hint : HasSum f ((∑' n : ℕ, g n) + ((∑' n : ℕ, g n) - g 0)) :=
    hsumm.hasSum.of_nat_of_neg_add_one hneg
  rw [hint.tsum_eq]
  ring

private lemma tsum_int_rayleighPeriodicSeries {σ t : ℝ} (hσ : 0 < σ) (ht : 0 < t) :
    (∑' k : ℤ, Real.exp (-((k : ℝ) ^ 2 * t ^ 2) / (2 * σ ^ 2))) =
      2 * rayleighPeriodicSeries σ t - 1 := by
  let g : ℝ → ℝ := fun x ↦ Real.exp (-(x ^ 2 * t ^ 2) / (2 * σ ^ 2))
  have heven : ∀ x : ℝ, g (-x) = g x := fun x ↦ by simp [g]
  have h0 : g 0 = 1 := by simp [g]
  have hsum := tsum_int_even_eq_two_mul_tsum_nat_sub heven
    (summable_rayleighPeriodicSeries hσ ht)
  simpa only [g, h0, rayleighPeriodicSeries_def] using hsum

/-- Exact one-sided Poisson summation identity for `rayleighPeriodicSeries`:
$\sum_{k=0}^{\infty} \exp(-k^2 t^2 / (2\sigma^2)) =
\frac{1}{2} + \sqrt{2\pi}\,\frac{\sigma}{t} \left(\sum_{k=0}^{\infty}
\exp(-k^2 (2\pi\sigma^2 / t)^2 / (2\sigma^2)) - \frac{1}{2}\right)$
for all $\sigma > 0$ and $t > 0$. -/
theorem rayleighPeriodicSeries_poisson {σ t : ℝ} (hσ : 0 < σ) (ht : 0 < t) :
    rayleighPeriodicSeries σ t =
      1 / 2 + Real.sqrt (2 * Real.pi) * (σ / t) *
        (rayleighPeriodicSeries σ (2 * Real.pi * σ ^ 2 / t) - 1 / 2) := by
  have ht' : 0 < 2 * Real.pi * σ ^ 2 / t := by positivity
  have hpois := tsum_int_exp_neg_sq_div_eq hσ ht
  rw [tsum_int_rayleighPeriodicSeries hσ ht, tsum_int_rayleighPeriodicSeries hσ ht'] at hpois
  linarith

/-- Expanded one-sided Poisson summation identity isolating the $k = 0$ dual term as
$\frac{1}{2} + \sqrt{\pi / 2}\,\frac{\sigma}{t}$ plus the strictly positive-index dual series
over $k + 1 \ge 1$. -/
theorem rayleighPeriodicSeries_poisson_succ {σ t : ℝ} (hσ : 0 < σ) (ht : 0 < t) :
    rayleighPeriodicSeries σ t =
      1 / 2 + Real.sqrt (Real.pi / 2) * (σ / t) +
        Real.sqrt (2 * Real.pi) * (σ / t) *
          ∑' k : ℕ, Real.exp (-(((k + 1 : ℕ) : ℝ) ^ 2 * (2 * Real.pi * σ ^ 2 / t) ^ 2) /
            (2 * σ ^ 2)) := by
  have ht' : 0 < 2 * Real.pi * σ ^ 2 / t := by positivity
  rw [rayleighPeriodicSeries_poisson hσ ht, rayleighPeriodicSeries_eq_one_add hσ ht',
    rayleighThetaSeries_def]
  have hhalf : Real.sqrt (2 * Real.pi) * (σ / t) * (1 / 2) =
      Real.sqrt (Real.pi / 2) * (σ / t) := by
    have hsqrt : Real.sqrt (2 * Real.pi) / 2 = Real.sqrt (Real.pi / 2) := by
      have h4 : (2 * Real.pi) / 4 = Real.pi / 2 := by ring
      have hs4 : Real.sqrt 4 = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
      rw [← h4, Real.sqrt_div (by positivity), hs4]
    calc
      Real.sqrt (2 * Real.pi) * (σ / t) * (1 / 2)
        = (Real.sqrt (2 * Real.pi) / 2) * (σ / t) := by ring
      _ = Real.sqrt (Real.pi / 2) * (σ / t) := by rw [hsqrt]
  have hshift :
      (∑' k : ℕ, Real.exp (-((k : ℝ) * (2 * Real.pi * σ ^ 2 / t) +
          2 * Real.pi * σ ^ 2 / t) ^ 2 / (2 * σ ^ 2))) =
        ∑' k : ℕ, Real.exp (-(((k + 1 : ℕ) : ℝ) ^ 2 * (2 * Real.pi * σ ^ 2 / t) ^ 2) /
          (2 * σ ^ 2)) := by
    refine tsum_congr fun k ↦ ?_
    congr 1
    push_cast
    ring
  rw [hshift]
  linear_combination hhalf

/-- Exact discrepancy $(1 - \sqrt{2\pi}) / 2$ between the left-hand side and the naive one-sided
right-hand side at $\sigma = 1, t = 1$. -/
theorem rayleighPeriodicSeries_one_one_sub :
    rayleighPeriodicSeries 1 1 -
      Real.sqrt (2 * Real.pi) * (1 / 1) *
        rayleighPeriodicSeries 1 (2 * Real.pi * 1 ^ 2 / 1) =
      (1 - Real.sqrt (2 * Real.pi)) / 2 := by
  have h := rayleighPeriodicSeries_poisson zero_lt_one zero_lt_one
  linarith

/-- Disproof of the literal one-sided Poisson summation claim: omitting the $k = 0$ boundary
correction fails at $\sigma = 1, t = 1$, where the discrepancy is
$(1 - \sqrt{2\pi}) / 2 < 0$. -/
theorem not_rayleighPeriodicSeries_naive_poisson :
    ¬ ∀ (σ t : ℝ), 0 < σ → 0 < t →
      rayleighPeriodicSeries σ t =
        Real.sqrt (2 * Real.pi) * (σ / t) *
          rayleighPeriodicSeries σ (2 * Real.pi * σ ^ 2 / t) := by
  intro h
  have h11 := h 1 1 zero_lt_one zero_lt_one
  have hsub := rayleighPeriodicSeries_one_one_sub
  have hsqrt : 1 < Real.sqrt (2 * Real.pi) :=
    (Real.lt_sqrt zero_le_one).2 (by linarith [Real.two_le_pi])
  linarith

end Papers.arxiv_2109_09474
