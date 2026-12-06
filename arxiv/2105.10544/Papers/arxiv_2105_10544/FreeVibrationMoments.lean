module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hugo Esquivel, Arun Prakash, Guang Lin,
   "Flow-driven spectral chaos (FSC) method for long-time integration of second-order stochastic
   dynamical systems", arXiv:2105.10544, https://arxiv.org/abs/2105.10544, DOI:
   https://doi.org/10.1016/j.cam.2021.113674. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.CosineIntegral.Basic
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Exact Statistical Moments of an Undamped SDOF Oscillator Under Free Vibration

This module formalizes the closed-form displacement, velocity, and acceleration responses, exact
time-dependent expectations and variances, long-time mean decay, uniform variance boundedness, and
asymptotic variance limits of an undamped linear single-degree-of-freedom (SDOF) oscillator with
deterministic mass $m > 0$ and uniformly distributed stiffness $k \sim \mathrm{Uniform}(k_a, k_b)$
($0 < k_a < k_b$) under free vibration.

## Main declarations

* **Natural frequency and exact free-vibration response**: `Papers.arxiv_2105_10544.sdofNatFreq`,
  `Papers.arxiv_2105_10544.sdofNatFreq_pos`, `Papers.arxiv_2105_10544.sdofNatFreq_sq`,
  `Papers.arxiv_2105_10544.hasDerivAt_sdofNatFreq`, `Papers.arxiv_2105_10544.sdofFreeDisp`,
  `Papers.arxiv_2105_10544.sdofFreeVel`, `Papers.arxiv_2105_10544.sdofFreeAcc`,
  `Papers.arxiv_2105_10544.hasDerivAt_sdofFreeDisp`,
  `Papers.arxiv_2105_10544.hasDerivAt_sdofFreeVel`,
  `Papers.arxiv_2105_10544.sdofFreeDisp_zero`, `Papers.arxiv_2105_10544.sdofFreeVel_zero`,
  `Papers.arxiv_2105_10544.sdofFree_ode_eq`, `Papers.arxiv_2105_10544.sdofFree_energy_eq`,
  `Papers.arxiv_2105_10544.memLp_sdofFreeDisp_uniformMeasure`,
  `Papers.arxiv_2105_10544.memLp_sdofFreeVel_uniformMeasure`,
  `Papers.arxiv_2105_10544.memLp_sdofFreeAcc_uniformMeasure`.
* **Exact closed-form expectations and long-time mean decay**:
  `Papers.arxiv_2105_10544.sdofKappa`,
  `Papers.arxiv_2105_10544.sdofTauDisp`, `Papers.arxiv_2105_10544.sdofTauVel`,
  `Papers.arxiv_2105_10544.sdofTauAcc`,
  `Papers.arxiv_2105_10544.hasDerivAt_sdofTauDisp`,
  `Papers.arxiv_2105_10544.hasDerivAt_sdofTauVel`,
  `Papers.arxiv_2105_10544.hasDerivAt_sdofTauAcc`,
  `Papers.arxiv_2105_10544.integral_sdofFreeDisp_uniformMeasure`,
  `Papers.arxiv_2105_10544.integral_sdofFreeVel_uniformMeasure`,
  `Papers.arxiv_2105_10544.integral_sdofFreeAcc_uniformMeasure`,
  `Papers.arxiv_2105_10544.tendsto_integral_sdofFreeDisp_atTop`,
  `Papers.arxiv_2105_10544.tendsto_integral_sdofFreeVel_atTop`,
  `Papers.arxiv_2105_10544.tendsto_integral_sdofFreeAcc_atTop`.
* **Exact closed-form variances, uniform boundedness, and asymptotic variance limits**:
  `Papers.arxiv_2105_10544.sdofRhoDisp`, `Papers.arxiv_2105_10544.sdofRhoVel`,
  `Papers.arxiv_2105_10544.sdofRhoAcc`,
  `Papers.arxiv_2105_10544.hasDerivAt_sdofRhoDisp`,
  `Papers.arxiv_2105_10544.hasDerivAt_sdofRhoVel`,
  `Papers.arxiv_2105_10544.hasDerivAt_sdofRhoAcc`,
  `Papers.arxiv_2105_10544.variance_sdofFreeDisp_uniformMeasure`,
  `Papers.arxiv_2105_10544.variance_sdofFreeVel_uniformMeasure`,
  `Papers.arxiv_2105_10544.variance_sdofFreeAcc_uniformMeasure`,
  `Papers.arxiv_2105_10544.sdofAsymptoticVarDisp`,
  `Papers.arxiv_2105_10544.sdofAsymptoticVarVel`,
  `Papers.arxiv_2105_10544.sdofAsymptoticVarAcc`,
  `Papers.arxiv_2105_10544.tendsto_variance_sdofFreeDisp_atTop`,
  `Papers.arxiv_2105_10544.tendsto_variance_sdofFreeVel_atTop`,
  `Papers.arxiv_2105_10544.tendsto_variance_sdofFreeAcc_atTop`,
  `Papers.arxiv_2105_10544.exists_variance_sdofFreeDisp_uniformMeasure_le`,
  `Papers.arxiv_2105_10544.exists_variance_sdofFreeVel_uniformMeasure_le`,
  `Papers.arxiv_2105_10544.exists_variance_sdofFreeAcc_uniformMeasure_le`.

## Source correspondence

* Appendix B (`appendix1.tex`, lines 53--172):
  - `\label{appeq1SDOF1000}`,
    `\label{appSDOF3000}`: `sdofNatFreq`, `sdofFreeDisp`, `sdofFreeVel`, `sdofFreeAcc`,
    `hasDerivAt_sdofFreeDisp`, `hasDerivAt_sdofFreeVel`, `sdofFreeDisp_zero`, `sdofFreeVel_zero`,
    `sdofFree_ode_eq`, `sdofFree_energy_eq`, `memLp_sdofFreeDisp_uniformMeasure`,
    `memLp_sdofFreeVel_uniformMeasure`, `memLp_sdofFreeAcc_uniformMeasure`.
  - `\label{apptab1SDOF1000}`, `\label{appeq1SDOF5500}`: `sdofKappa`,
    `sdofTauDisp`, `sdofTauVel`, `sdofTauAcc`, `hasDerivAt_sdofTauDisp`, `hasDerivAt_sdofTauVel`,
    `hasDerivAt_sdofTauAcc`, `integral_sdofFreeDisp_uniformMeasure`,
    `integral_sdofFreeVel_uniformMeasure`, `integral_sdofFreeAcc_uniformMeasure`,
    `tendsto_integral_sdofFreeDisp_atTop`, `tendsto_integral_sdofFreeVel_atTop`,
    `tendsto_integral_sdofFreeAcc_atTop`.
  - `\label{apptab1SDOF2000}`, `\label{appeq1SDOF7000}`: `sdofRhoDisp`,
    `sdofRhoVel`, `sdofRhoAcc`, `hasDerivAt_sdofRhoDisp`, `hasDerivAt_sdofRhoVel`,
    `hasDerivAt_sdofRhoAcc`, `variance_sdofFreeDisp_uniformMeasure`,
    `variance_sdofFreeVel_uniformMeasure`, `variance_sdofFreeAcc_uniformMeasure`,
    `sdofAsymptoticVarDisp`, `sdofAsymptoticVarVel`, `sdofAsymptoticVarAcc`,
    `tendsto_variance_sdofFreeDisp_atTop`, `tendsto_variance_sdofFreeVel_atTop`,
    `tendsto_variance_sdofFreeAcc_atTop`, `exists_variance_sdofFreeDisp_uniformMeasure_le`,
    `exists_variance_sdofFreeVel_uniformMeasure_le`,
    `exists_variance_sdofFreeAcc_uniformMeasure_le`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Set Topology intervalIntegral

open ProbabilityTheory

namespace Papers.arxiv_2105_10544

/-! ### 1. Natural frequency and exact SDOF free-vibration response -/

/-- Natural circular frequency $\omega(k) = \sqrt{k / m}$ of an undamped SDOF oscillator. -/
noncomputable def sdofNatFreq (m k : ℝ) : ℝ := Real.sqrt (k / m)

/-- Definitional expansion of `sdofNatFreq`. -/
theorem sdofNatFreq_def (m k : ℝ) : sdofNatFreq m k = Real.sqrt (k / m) := rfl

@[simp, grind =] theorem sdofNatFreq_zero_right (m : ℝ) : sdofNatFreq m 0 = 0 := by
  simp [sdofNatFreq_def]

@[simp, grind =] theorem sdofNatFreq_zero_left (k : ℝ) : sdofNatFreq 0 k = 0 := by
  simp [sdofNatFreq_def]

/-- For positive mass $m > 0$ and stiffness $k > 0$, $\omega(k) = \sqrt{k / m} > 0$. -/
theorem sdofNatFreq_pos {m k : ℝ} (hm : 0 < m) (hk : 0 < k) : 0 < sdofNatFreq m k :=
  Real.sqrt_pos.mpr (div_pos hk hm)

/-- For positive mass $m > 0$ and stiffness $k > 0$, $\omega(k) \neq 0$. -/
theorem sdofNatFreq_ne_zero {m k : ℝ} (hm : 0 < m) (hk : 0 < k) : sdofNatFreq m k ≠ 0 :=
  (sdofNatFreq_pos hm hk).ne'

/-- For positive mass $m > 0$ and nonnegative stiffness $k \ge 0$, $\omega(k)^2 = k / m$. -/
theorem sdofNatFreq_sq {m k : ℝ} (hm : 0 < m) (hk : 0 ≤ k) : sdofNatFreq m k ^ 2 = k / m :=
  Real.sq_sqrt (div_nonneg hk hm.le)

/-- Stiffness derivative of the natural circular frequency ($m > 0$, $k > 0$):
$\frac{d}{dk}\omega(k) = \frac{1}{2 m \omega(k)}$. -/
theorem hasDerivAt_sdofNatFreq {m k : ℝ} (hm : 0 < m) (hk : 0 < k) :
    HasDerivAt (sdofNatFreq m) (1 / (2 * m * sdofNatFreq m k)) k := by
  have hdiv : HasDerivAt (fun x : ℝ ↦ x / m) (1 / m) k := (hasDerivAt_id' k).div_const m
  have hω : sdofNatFreq m k ≠ 0 := sdofNatFreq_ne_zero hm hk
  refine (hdiv.sqrt (div_pos hk hm).ne').congr_deriv ?_
  rw [← sdofNatFreq_def]; have hm0 : m ≠ 0 := hm.ne'; field_simp [hm0, hω]

/-- Exact free-vibration displacement response
$u(t, k) = u_0 \cos(\omega(k) t) + \frac{v_0}{\omega(k)} \sin(\omega(k) t)$. -/
noncomputable def sdofFreeDisp (m u₀ v₀ t k : ℝ) : ℝ :=
  u₀ * Real.cos (sdofNatFreq m k * t) + (v₀ / sdofNatFreq m k) * Real.sin (sdofNatFreq m k * t)

/-- Definitional expansion of `sdofFreeDisp`. -/
theorem sdofFreeDisp_def (m u₀ v₀ t k : ℝ) :
    sdofFreeDisp m u₀ v₀ t k = u₀ * Real.cos (sdofNatFreq m k * t) +
      (v₀ / sdofNatFreq m k) * Real.sin (sdofNatFreq m k * t) := rfl

/-- Exact free-vibration velocity response
$\dot{u}(t, k) = -u_0 \omega(k) \sin(\omega(k) t) + v_0 \cos(\omega(k) t)$. -/
noncomputable def sdofFreeVel (m u₀ v₀ t k : ℝ) : ℝ :=
  -u₀ * sdofNatFreq m k * Real.sin (sdofNatFreq m k * t) + v₀ * Real.cos (sdofNatFreq m k * t)

/-- Definitional expansion of `sdofFreeVel`. -/
theorem sdofFreeVel_def (m u₀ v₀ t k : ℝ) :
    sdofFreeVel m u₀ v₀ t k = -u₀ * sdofNatFreq m k * Real.sin (sdofNatFreq m k * t) +
      v₀ * Real.cos (sdofNatFreq m k * t) := rfl

/-- Exact free-vibration acceleration response
$\ddot{u}(t, k) = -u_0 \omega(k)^2 \cos(\omega(k) t) - v_0 \omega(k) \sin(\omega(k) t)$. -/
noncomputable def sdofFreeAcc (m u₀ v₀ t k : ℝ) : ℝ :=
  -u₀ * sdofNatFreq m k ^ 2 * Real.cos (sdofNatFreq m k * t) -
    v₀ * sdofNatFreq m k * Real.sin (sdofNatFreq m k * t)

/-- Definitional expansion of `sdofFreeAcc`. -/
theorem sdofFreeAcc_def (m u₀ v₀ t k : ℝ) :
    sdofFreeAcc m u₀ v₀ t k = -u₀ * sdofNatFreq m k ^ 2 * Real.cos (sdofNatFreq m k * t) -
      v₀ * sdofNatFreq m k * Real.sin (sdofNatFreq m k * t) := rfl

@[simp, grind =] theorem sdofFreeDisp_zero (m u₀ v₀ k : ℝ) : sdofFreeDisp m u₀ v₀ 0 k = u₀ := by
  simp [sdofFreeDisp_def]

@[simp, grind =] theorem sdofFreeVel_zero (m u₀ v₀ k : ℝ) : sdofFreeVel m u₀ v₀ 0 k = v₀ := by
  simp [sdofFreeVel_def]

@[simp, grind =] theorem sdofFreeAcc_zero (m u₀ v₀ k : ℝ) :
    sdofFreeAcc m u₀ v₀ 0 k = -u₀ * sdofNatFreq m k ^ 2 := by simp [sdofFreeAcc_def]

private lemma hasDerivAt_cos_mul (a t : ℝ) :
    HasDerivAt (fun s ↦ Real.cos (a * s)) (-Real.sin (a * t) * a) t :=
  (Real.hasDerivAt_cos (a * t)).comp t (by simpa using (hasDerivAt_id' t).const_mul a)

private lemma hasDerivAt_sin_mul (a t : ℝ) :
    HasDerivAt (fun s ↦ Real.sin (a * s)) (Real.cos (a * t) * a) t :=
  (Real.hasDerivAt_sin (a * t)).comp t (by simpa using (hasDerivAt_id' t).const_mul a)

/-- Time derivative of the exact SDOF free-vibration displacement equals the velocity response
for $m > 0$ and $k > 0$. -/
theorem hasDerivAt_sdofFreeDisp {m k : ℝ} (hm : 0 < m) (hk : 0 < k) (u₀ v₀ t : ℝ) :
    HasDerivAt (fun s ↦ sdofFreeDisp m u₀ v₀ s k) (sdofFreeVel m u₀ v₀ t k) t := by
  have hω : sdofNatFreq m k ≠ 0 := sdofNatFreq_ne_zero hm hk
  refine (((hasDerivAt_cos_mul (sdofNatFreq m k) t).const_mul u₀).add
    ((hasDerivAt_sin_mul (sdofNatFreq m k) t).const_mul (v₀ / sdofNatFreq m k))).congr_deriv ?_
  rw [sdofFreeVel_def]; field_simp [hω]

/-- Time derivative of the exact SDOF free-vibration velocity equals the acceleration response. -/
theorem hasDerivAt_sdofFreeVel (m u₀ v₀ t k : ℝ) :
    HasDerivAt (fun s ↦ sdofFreeVel m u₀ v₀ s k) (sdofFreeAcc m u₀ v₀ t k) t := by
  refine (((hasDerivAt_sin_mul (sdofNatFreq m k) t).const_mul (-u₀ * sdofNatFreq m k)).add
    ((hasDerivAt_cos_mul (sdofNatFreq m k) t).const_mul v₀)).congr_deriv ?_
  rw [sdofFreeAcc_def]; ring

/-- For $m > 0$ and $k > 0$, the exact free-vibration response satisfies $m \ddot{u} + k u = 0$. -/
theorem sdofFree_ode_eq {m k : ℝ} (hm : 0 < m) (hk : 0 < k) (u₀ v₀ t : ℝ) :
    m * sdofFreeAcc m u₀ v₀ t k + k * sdofFreeDisp m u₀ v₀ t k = 0 := by
  let ω := sdofNatFreq m k; have hω : ω ≠ 0 := sdofNatFreq_ne_zero hm hk
  have hm0 : m ≠ 0 := hm.ne'
  have hmk : m * ω ^ 2 - k = 0 := by dsimp [ω]; rw [sdofNatFreq_sq hm hk.le]; field_simp [hm0]; ring
  rw [sdofFreeAcc_def, sdofFreeDisp_def]
  change m * (-u₀ * ω ^ 2 * Real.cos (ω * t) - v₀ * ω * Real.sin (ω * t)) +
    k * (u₀ * Real.cos (ω * t) + v₀ / ω * Real.sin (ω * t)) = 0
  apply mul_right_cancel₀ hω; field_simp [hω]
  linear_combination -(u₀ * ω * Real.cos (ω * t) + v₀ * Real.sin (ω * t)) * hmk

/-- Conservation of mechanical energy for the undamped SDOF oscillator ($m > 0$, $k > 0$):
$m \dot{u}(t, k)^2 + k u(t, k)^2 = m v_0^2 + k u_0^2$. -/
theorem sdofFree_energy_eq {m k : ℝ} (hm : 0 < m) (hk : 0 < k) (u₀ v₀ t : ℝ) :
    m * sdofFreeVel m u₀ v₀ t k ^ 2 + k * sdofFreeDisp m u₀ v₀ t k ^ 2 =
      m * v₀ ^ 2 + k * u₀ ^ 2 := by
  let ω := sdofNatFreq m k; have hω : ω ≠ 0 := sdofNatFreq_ne_zero hm hk
  have hm0 : m ≠ 0 := hm.ne'
  have hmk : m * ω ^ 2 - k = 0 := by dsimp [ω]; rw [sdofNatFreq_sq hm hk.le]; field_simp [hm0]; ring
  have htrig : Real.sin (ω * t) ^ 2 + Real.cos (ω * t) ^ 2 - 1 = 0 := by
    linarith [Real.sin_sq_add_cos_sq (ω * t)]
  rw [sdofFreeVel_def, sdofFreeDisp_def]
  change m * (-u₀ * ω * Real.sin (ω * t) + v₀ * Real.cos (ω * t)) ^ 2 +
    k * (u₀ * Real.cos (ω * t) + v₀ / ω * Real.sin (ω * t)) ^ 2 = m * v₀ ^ 2 + k * u₀ ^ 2
  apply mul_right_cancel₀ (pow_ne_zero 2 hω); field_simp [hω]
  linear_combination (u₀ ^ 2 * ω ^ 2 * Real.sin (ω * t) ^ 2 -
      2 * u₀ * v₀ * ω * Real.sin (ω * t) * Real.cos (ω * t) -
      v₀ ^ 2 * Real.sin (ω * t) ^ 2) * hmk + (m * v₀ ^ 2 * ω ^ 2 + k * u₀ ^ 2 * ω ^ 2) * htrig

private lemma continuous_sdofNatFreq (m : ℝ) : Continuous (sdofNatFreq m) := by
  rw [show sdofNatFreq m = fun k ↦ Real.sqrt (k / m) from rfl]; fun_prop

private lemma measurable_sdofFreeDisp (m u₀ v₀ t : ℝ) :
    Measurable fun k ↦ sdofFreeDisp m u₀ v₀ t k := by
  have hω : Measurable (sdofNatFreq m) := (continuous_sdofNatFreq m).measurable
  change Measurable fun k ↦ u₀ * Real.cos (sdofNatFreq m k * t) +
    (v₀ / sdofNatFreq m k) * Real.sin (sdofNatFreq m k * t); fun_prop

private lemma continuousOn_sdofFreeDisp {m ka kb : ℝ} (hm : 0 < m) (hka : 0 < ka)
    (u₀ v₀ t : ℝ) : ContinuousOn (fun k ↦ sdofFreeDisp m u₀ v₀ t k) (Icc ka kb) := by
  have hne : ∀ k ∈ Icc ka kb, sdofNatFreq m k ≠ 0 := fun k hk ↦
    sdofNatFreq_ne_zero hm (hka.trans_le hk.1)
  have hω : ContinuousOn (sdofNatFreq m) (Icc ka kb) := (continuous_sdofNatFreq m).continuousOn
  have hθ : ContinuousOn (fun k ↦ sdofNatFreq m k * t) (Icc ka kb) := hω.mul continuousOn_const
  exact (continuousOn_const.mul (Real.continuous_cos.comp_continuousOn hθ)).add
    ((continuousOn_const.div hω hne).mul (Real.continuous_sin.comp_continuousOn hθ))

private lemma continuous_sdofFreeVel (m u₀ v₀ t : ℝ) :
    Continuous fun k ↦ sdofFreeVel m u₀ v₀ t k := by
  have hω : Continuous (sdofNatFreq m) := continuous_sdofNatFreq m
  change Continuous fun k ↦ -u₀ * sdofNatFreq m k * Real.sin (sdofNatFreq m k * t) +
    v₀ * Real.cos (sdofNatFreq m k * t); fun_prop

private lemma continuous_sdofFreeAcc (m u₀ v₀ t : ℝ) :
    Continuous fun k ↦ sdofFreeAcc m u₀ v₀ t k := by
  have hω : Continuous (sdofNatFreq m) := continuous_sdofNatFreq m
  change Continuous fun k ↦ -u₀ * sdofNatFreq m k ^ 2 * Real.cos (sdofNatFreq m k * t) -
    v₀ * sdofNatFreq m k * Real.sin (sdofNatFreq m k * t); fun_prop

private lemma abs_add_mul_trig_le {a b A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) (hA : 0 ≤ A)
    (hB : 0 ≤ B) (u v : ℝ) (hu : |u| ≤ 1) (hv : |v| ≤ 1) : |a * u + b * v| ≤ A + B :=
  (abs_add_le _ _).trans <| by
    rw [abs_mul, abs_mul]
    exact (add_le_add (mul_le_mul ha hu (abs_nonneg _) hA)
      (mul_le_mul hb hv (abs_nonneg _) hB)).trans_eq (by ring)

private lemma abs_sdofFreeDisp_le {m ka kb : ℝ} (hm : 0 < m) (hka : 0 < ka)
    (u₀ v₀ t : ℝ) {k : ℝ} (hk : k ∈ Ioc ka kb) :
    |sdofFreeDisp m u₀ v₀ t k| ≤ |u₀| + |v₀| / sdofNatFreq m ka := by
  have hωa : 0 < sdofNatFreq m ka := sdofNatFreq_pos hm hka
  refine abs_add_mul_trig_le le_rfl ?_ (abs_nonneg _) (by positivity) _ _
    (Real.abs_cos_le_one _) (Real.abs_sin_le_one _)
  rw [abs_div, abs_of_pos (sdofNatFreq_pos hm (hka.trans hk.1))]
  exact div_le_div_of_nonneg_left (abs_nonneg _) hωa
    (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hk.1.le hm.le))

private lemma abs_sdofFreeVel_le {m ka kb : ℝ} (hm : 0 < m) (hka : 0 < ka)
    (u₀ v₀ t : ℝ) {k : ℝ} (hk : k ∈ Ioc ka kb) :
    |sdofFreeVel m u₀ v₀ t k| ≤ |u₀| * sdofNatFreq m kb + |v₀| := by
  have hk_pos : 0 < k := hka.trans hk.1
  refine abs_add_mul_trig_le ?_ le_rfl
    (mul_nonneg (abs_nonneg _) (sdofNatFreq_pos hm (hk_pos.trans_le hk.2)).le) (abs_nonneg _) _ _
    (Real.abs_sin_le_one _) (Real.abs_cos_le_one _)
  rw [abs_mul, abs_neg, abs_of_pos (sdofNatFreq_pos hm hk_pos)]
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hk.2 hm.le))
    (abs_nonneg _)

private lemma abs_sdofFreeAcc_le {m ka kb : ℝ} (hm : 0 < m) (hka : 0 < ka)
    (u₀ v₀ t : ℝ) {k : ℝ} (hk : k ∈ Ioc ka kb) :
    |sdofFreeAcc m u₀ v₀ t k| ≤ |u₀| * (kb / m) + |v₀| * sdofNatFreq m kb := by
  have hk_pos : 0 < k := hka.trans hk.1; have hkb_pos : 0 < kb := hk_pos.trans_le hk.2
  rw [sdofFreeAcc_def, sub_eq_add_neg, ← neg_mul]
  refine abs_add_mul_trig_le ?_ ?_ (mul_nonneg (abs_nonneg _) (div_pos hkb_pos hm).le)
    (mul_nonneg (abs_nonneg _) (sdofNatFreq_pos hm hkb_pos).le) _ _
    (Real.abs_cos_le_one _) (Real.abs_sin_le_one _)
  · simp only [abs_mul, abs_neg, sdofNatFreq_sq hm hk_pos.le, abs_of_pos (div_pos hk_pos hm)]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hk.2 hm.le) (abs_nonneg _)
  · rw [abs_neg, abs_mul, abs_of_pos (sdofNatFreq_pos hm hk_pos)]
    exact mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hk.2 hm.le)) (abs_nonneg _)

private lemma memLp_uniformMeasure_of_abs_le {ka kb B : ℝ} (hkab : ka < kb) {X : ℝ → ℝ}
    (hmeas : AEStronglyMeasurable X (TauCeti.Probability.uniformMeasure ka kb))
    (hbdd : ∀ k ∈ Ioc ka kb, |X k| ≤ B) :
    MemLp X 2 (TauCeti.Probability.uniformMeasure ka kb) := by
  have hprob : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure ka kb) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure hkab
  exact MemLp.of_bound hmeas B (TauCeti.Probability.ae_mem_Ioc_uniformMeasure.mono fun k hk ↦ by
    rw [Real.norm_eq_abs]; exact hbdd k hk)

/-- Square-integrability of the SDOF displacement under `TauCeti.Probability.uniformMeasure ka kb`
for $m > 0$ and $0 < k_a < k_b$. -/
theorem memLp_sdofFreeDisp_uniformMeasure {m ka kb : ℝ} (hm : 0 < m) (hka : 0 < ka)
    (hkab : ka < kb) (u₀ v₀ t : ℝ) :
    MemLp (fun k ↦ sdofFreeDisp m u₀ v₀ t k) 2 (TauCeti.Probability.uniformMeasure ka kb) :=
  memLp_uniformMeasure_of_abs_le hkab (measurable_sdofFreeDisp m u₀ v₀ t).aestronglyMeasurable
    (fun _ hk ↦ abs_sdofFreeDisp_le hm hka u₀ v₀ t hk)

/-- Square-integrability of the SDOF velocity under `TauCeti.Probability.uniformMeasure ka kb`
for $m > 0$ and $0 < k_a < k_b$. -/
theorem memLp_sdofFreeVel_uniformMeasure {m ka kb : ℝ} (hm : 0 < m) (hka : 0 < ka)
    (hkab : ka < kb) (u₀ v₀ t : ℝ) :
    MemLp (fun k ↦ sdofFreeVel m u₀ v₀ t k) 2 (TauCeti.Probability.uniformMeasure ka kb) :=
  memLp_uniformMeasure_of_abs_le hkab (continuous_sdofFreeVel m u₀ v₀ t).aestronglyMeasurable
    (fun _ hk ↦ abs_sdofFreeVel_le hm hka u₀ v₀ t hk)

/-- Square-integrability of the SDOF acceleration under `TauCeti.Probability.uniformMeasure ka kb`
for $m > 0$ and $0 < k_a < k_b$. -/
theorem memLp_sdofFreeAcc_uniformMeasure {m ka kb : ℝ} (hm : 0 < m) (hka : 0 < ka)
    (hkab : ka < kb) (u₀ v₀ t : ℝ) :
    MemLp (fun k ↦ sdofFreeAcc m u₀ v₀ t k) 2 (TauCeti.Probability.uniformMeasure ka kb) :=
  memLp_uniformMeasure_of_abs_le hkab (continuous_sdofFreeAcc m u₀ v₀ t).aestronglyMeasurable
    (fun _ hk ↦ abs_sdofFreeAcc_le hm hka u₀ v₀ t hk)

/-! ### 2. Exact closed-form expectations and long-time mean decay -/

/-- Normalization factor $\kappa(t) = \frac{2 m}{(k_b - k_a) t^2}$ for the SDOF moments. -/
noncomputable def sdofKappa (m ka kb t : ℝ) : ℝ := 2 * m / ((kb - ka) * t ^ 2)

/-- Definitional expansion of `sdofKappa`. -/
theorem sdofKappa_def (m ka kb t : ℝ) : sdofKappa m ka kb t = 2 * m / ((kb - ka) * t ^ 2) := rfl

/-- Auxiliary $\tau_u(t, k)$ function for the exact expectation of the SDOF displacement. -/
noncomputable def sdofTauDisp (m u₀ v₀ t k : ℝ) : ℝ :=
  (sdofNatFreq m k * t * Real.sin (sdofNatFreq m k * t) + Real.cos (sdofNatFreq m k * t)) * u₀ -
    Real.cos (sdofNatFreq m k * t) * v₀ * t

/-- Definitional expansion of `sdofTauDisp`. -/
theorem sdofTauDisp_def (m u₀ v₀ t k : ℝ) :
    sdofTauDisp m u₀ v₀ t k = (sdofNatFreq m k * t * Real.sin (sdofNatFreq m k * t) +
      Real.cos (sdofNatFreq m k * t)) * u₀ - Real.cos (sdofNatFreq m k * t) * v₀ * t := rfl

/-- Auxiliary $\tau_v(t, k)$ function for the exact expectation of the SDOF velocity. -/
noncomputable def sdofTauVel (m u₀ v₀ t k : ℝ) : ℝ :=
  -(2 * sdofNatFreq m k * t * Real.sin (sdofNatFreq m k * t) +
      (2 - sdofNatFreq m k ^ 2 * t ^ 2) * Real.cos (sdofNatFreq m k * t)) * u₀ * t⁻¹ +
    (sdofNatFreq m k * t * Real.sin (sdofNatFreq m k * t) + Real.cos (sdofNatFreq m k * t)) * v₀

/-- Definitional expansion of `sdofTauVel`. -/
theorem sdofTauVel_def (m u₀ v₀ t k : ℝ) :
    sdofTauVel m u₀ v₀ t k = -(2 * sdofNatFreq m k * t * Real.sin (sdofNatFreq m k * t) +
      (2 - sdofNatFreq m k ^ 2 * t ^ 2) * Real.cos (sdofNatFreq m k * t)) * u₀ * t⁻¹ +
      (sdofNatFreq m k * t * Real.sin (sdofNatFreq m k * t) +
        Real.cos (sdofNatFreq m k * t)) * v₀ := rfl

/-- Auxiliary $\tau_a(t, k)$ function for the exact expectation of the SDOF acceleration. -/
noncomputable def sdofTauAcc (m u₀ v₀ t k : ℝ) : ℝ :=
  -((sdofNatFreq m k ^ 3 * t ^ 3 - 6 * sdofNatFreq m k * t) * Real.sin (sdofNatFreq m k * t) +
      3 * (sdofNatFreq m k ^ 2 * t ^ 2 - 2) * Real.cos (sdofNatFreq m k * t)) * u₀ * (t ^ 2)⁻¹ -
    (2 * sdofNatFreq m k * t * Real.sin (sdofNatFreq m k * t) +
      (2 - sdofNatFreq m k ^ 2 * t ^ 2) * Real.cos (sdofNatFreq m k * t)) * v₀ * t⁻¹

/-- Definitional expansion of `sdofTauAcc`. -/
theorem sdofTauAcc_def (m u₀ v₀ t k : ℝ) :
    sdofTauAcc m u₀ v₀ t k = -((sdofNatFreq m k ^ 3 * t ^ 3 - 6 * sdofNatFreq m k * t) *
      Real.sin (sdofNatFreq m k * t) + 3 * (sdofNatFreq m k ^ 2 * t ^ 2 - 2) *
        Real.cos (sdofNatFreq m k * t)) * u₀ * (t ^ 2)⁻¹ -
      (2 * sdofNatFreq m k * t * Real.sin (sdofNatFreq m k * t) +
        (2 - sdofNatFreq m k ^ 2 * t ^ 2) * Real.cos (sdofNatFreq m k * t)) * v₀ * t⁻¹ := rfl

private lemma hasDerivAt_scale_comp_sdofNatFreq {m k t : ℝ} (hm : 0 < m) (hk : 0 < k)
    (ht : 0 < t) {g F : ℝ → ℝ} {g' d : ℝ} (hg : HasDerivAt g g' (sdofNatFreq m k * t))
    (hF : ∀ x, (2 * m / t ^ 2) * g (sdofNatFreq m x * t) = (2 * m / t ^ 2) * F x)
    (hd : g' / (sdofNatFreq m k * t) = d) : HasDerivAt (fun x ↦ (2 * m / t ^ 2) * F x) d k := by
  have hω : sdofNatFreq m k ≠ 0 := sdofNatFreq_ne_zero hm hk
  have hinner : HasDerivAt (fun x ↦ sdofNatFreq m x * t)
      (1 / (2 * m * sdofNatFreq m k) * t) k := (hasDerivAt_sdofNatFreq hm hk).mul_const t
  have hcomp : HasDerivAt (fun x ↦ (2 * m / t ^ 2) * g (sdofNatFreq m x * t)) d k := by
    refine ((hg.comp k hinner).const_mul (2 * m / t ^ 2)).congr_deriv ?_
    rw [← hd]; have hm0 : m ≠ 0 := hm.ne'; have ht0 : t ≠ 0 := ht.ne'; field_simp [hm0, ht0, hω]
  exact (funext hF) ▸ hcomp

private lemma hasDerivAt_cub_sin_add_quad_cos (a b c d θ : ℝ) :
    HasDerivAt (fun x ↦ (a * x ^ 3 + b * x) * Real.sin x + (c * x ^ 2 + d) * Real.cos x)
      (((3 * a - c) * θ ^ 2 + (b - d)) * Real.sin θ +
        (a * θ ^ 3 + (b + 2 * c) * θ) * Real.cos θ) θ := by
  have hp : HasDerivAt (fun x ↦ a * x ^ 3 + b * x) (3 * a * θ ^ 2 + b) θ :=
    (((hasDerivAt_pow 3 θ).const_mul a).add ((hasDerivAt_id' θ).const_mul b)).congr_deriv (by ring)
  have hq : HasDerivAt (fun x ↦ c * x ^ 2 + d) (2 * c * θ) θ :=
    (((hasDerivAt_pow 2 θ).const_mul c).add_const d).congr_deriv (by ring)
  exact ((hp.mul (Real.hasDerivAt_sin θ)).add (hq.mul (Real.hasDerivAt_cos θ))).congr_deriv
    (by ring)

/-- Stiffness antiderivative identity for the SDOF displacement ($m > 0$, $k > 0$, $t > 0$):
$\frac{d}{dk}\left(\frac{2 m}{t^2} \tau_u(t, k)\right) = u(t, k)$. -/
theorem hasDerivAt_sdofTauDisp {m k t : ℝ} (hm : 0 < m) (hk : 0 < k) (ht : 0 < t) (u₀ v₀ : ℝ) :
    HasDerivAt (fun x ↦ (2 * m / t ^ 2) * sdofTauDisp m u₀ v₀ t x)
      (sdofFreeDisp m u₀ v₀ t k) k := by
  let θ := sdofNatFreq m k * t
  have hω : sdofNatFreq m k ≠ 0 := sdofNatFreq_ne_zero hm hk; have ht0 : t ≠ 0 := ht.ne'
  have hg := (((hasDerivAt_cub_sin_add_quad_cos 0 1 0 1 θ).mul_const u₀).sub
    (((Real.hasDerivAt_cos θ).mul_const v₀).mul_const t)).congr_deriv
    (g' := θ * Real.cos θ * u₀ + Real.sin θ * v₀ * t) (by ring)
  refine hasDerivAt_scale_comp_sdofNatFreq hm hk ht hg (fun x ↦ ?_) ?_
  · dsimp; rw [sdofTauDisp_def]; ring
  · dsimp [θ]; rw [sdofFreeDisp_def]; field_simp [hω, ht0]

/-- Stiffness antiderivative identity for the SDOF velocity ($m > 0$, $k > 0$, $t > 0$):
$\frac{d}{dk}\left(\frac{2 m}{t^2} \tau_v(t, k)\right) = \dot{u}(t, k)$. -/
theorem hasDerivAt_sdofTauVel {m k t : ℝ} (hm : 0 < m) (hk : 0 < k) (ht : 0 < t) (u₀ v₀ : ℝ) :
    HasDerivAt (fun x ↦ (2 * m / t ^ 2) * sdofTauVel m u₀ v₀ t x)
      (sdofFreeVel m u₀ v₀ t k) k := by
  let θ := sdofNatFreq m k * t
  have hω : sdofNatFreq m k ≠ 0 := sdofNatFreq_ne_zero hm hk; have ht0 : t ≠ 0 := ht.ne'
  have hg := (((((hasDerivAt_cub_sin_add_quad_cos 0 2 (-1) 2 θ).neg).mul_const u₀).mul_const
    t⁻¹).add ((hasDerivAt_cub_sin_add_quad_cos 0 1 0 1 θ).mul_const v₀)).congr_deriv
    (g' := -θ ^ 2 * Real.sin θ * u₀ * t⁻¹ + θ * Real.cos θ * v₀) (by ring)
  refine hasDerivAt_scale_comp_sdofNatFreq hm hk ht hg (fun x ↦ ?_) ?_
  · dsimp; rw [sdofTauVel_def]; ring
  · dsimp [θ]; rw [sdofFreeVel_def]; field_simp [hω, ht0]

/-- Stiffness antiderivative identity for the SDOF acceleration ($m > 0$, $k > 0$, $t > 0$):
$\frac{d}{dk}\left(\frac{2 m}{t^2} \tau_a(t, k)\right) = \ddot{u}(t, k)$. -/
theorem hasDerivAt_sdofTauAcc {m k t : ℝ} (hm : 0 < m) (hk : 0 < k) (ht : 0 < t) (u₀ v₀ : ℝ) :
    HasDerivAt (fun x ↦ (2 * m / t ^ 2) * sdofTauAcc m u₀ v₀ t x)
      (sdofFreeAcc m u₀ v₀ t k) k := by
  let θ := sdofNatFreq m k * t
  have hω : sdofNatFreq m k ≠ 0 := sdofNatFreq_ne_zero hm hk; have ht0 : t ≠ 0 := ht.ne'
  have hg := (((((hasDerivAt_cub_sin_add_quad_cos 1 (-6) 3 (-6) θ).neg).mul_const u₀).mul_const
    (t ^ 2)⁻¹).sub (((hasDerivAt_cub_sin_add_quad_cos 0 2 (-1) 2 θ).mul_const v₀).mul_const
    t⁻¹)).congr_deriv (g' := -θ ^ 3 * Real.cos θ * u₀ * (t ^ 2)⁻¹ - θ ^ 2 * Real.sin θ * v₀ * t⁻¹)
    (by ring)
  refine hasDerivAt_scale_comp_sdofNatFreq hm hk ht hg (fun x ↦ ?_) ?_
  · dsimp; rw [sdofTauAcc_def]; ring
  · dsimp [θ]; rw [sdofFreeAcc_def]; field_simp [hω, ht0]

private lemma integral_uniformMeasure_eq_sdofKappa_mul_sub {m ka kb t : ℝ}
    (hka : 0 < ka) (hkab : ka < kb) {f F : ℝ → ℝ}
    (hderiv : ∀ k, 0 < k → HasDerivAt (fun x ↦ (2 * m / t ^ 2) * F x) (f k) k)
    (hcont : ContinuousOn f (Icc ka kb)) :
    ∫ k, f k ∂(TauCeti.Probability.uniformMeasure ka kb) =
      sdofKappa m ka kb t * (F kb - F ka) := by
  rw [TauCeti.Probability.integral_uniformMeasure hkab.le, smul_eq_mul]
  have hint : IntervalIntegrable f volume ka kb :=
    (uIcc_of_le hkab.le ▸ hcont).intervalIntegrable
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun k hk ↦ hderiv k (hka.trans_le ((uIcc_of_le hkab.le ▸ hk).1))) hint
  rw [hftc, sdofKappa_def]; simp only [div_eq_mul_inv, mul_inv]; ring

/-- Exact expectation of the SDOF free-vibration displacement under
`TauCeti.Probability.uniformMeasure ka kb` for $m > 0$, $0 < k_a < k_b$, and $t > 0$. -/
theorem integral_sdofFreeDisp_uniformMeasure {m ka kb t : ℝ} (hm : 0 < m) (hka : 0 < ka)
    (hkab : ka < kb) (ht : 0 < t) (u₀ v₀ : ℝ) :
    ∫ k, sdofFreeDisp m u₀ v₀ t k ∂(TauCeti.Probability.uniformMeasure ka kb) =
      sdofKappa m ka kb t * (sdofTauDisp m u₀ v₀ t kb - sdofTauDisp m u₀ v₀ t ka) :=
  integral_uniformMeasure_eq_sdofKappa_mul_sub hka hkab
    (fun _ hk ↦ hasDerivAt_sdofTauDisp hm hk ht u₀ v₀) (continuousOn_sdofFreeDisp hm hka u₀ v₀ t)

/-- Exact expectation of the SDOF free-vibration velocity under
`TauCeti.Probability.uniformMeasure ka kb` for $m > 0$, $0 < k_a < k_b$, and $t > 0$. -/
theorem integral_sdofFreeVel_uniformMeasure {m ka kb t : ℝ} (hm : 0 < m) (hka : 0 < ka)
    (hkab : ka < kb) (ht : 0 < t) (u₀ v₀ : ℝ) :
    ∫ k, sdofFreeVel m u₀ v₀ t k ∂(TauCeti.Probability.uniformMeasure ka kb) =
      sdofKappa m ka kb t * (sdofTauVel m u₀ v₀ t kb - sdofTauVel m u₀ v₀ t ka) :=
  integral_uniformMeasure_eq_sdofKappa_mul_sub hka hkab
    (fun _ hk ↦ hasDerivAt_sdofTauVel hm hk ht u₀ v₀)
    (continuous_sdofFreeVel m u₀ v₀ t).continuousOn

/-- Exact expectation of the SDOF free-vibration acceleration under
`TauCeti.Probability.uniformMeasure ka kb` for $m > 0$, $0 < k_a < k_b$, and $t > 0$. -/
theorem integral_sdofFreeAcc_uniformMeasure {m ka kb t : ℝ} (hm : 0 < m) (hka : 0 < ka)
    (hkab : ka < kb) (ht : 0 < t) (u₀ v₀ : ℝ) :
    ∫ k, sdofFreeAcc m u₀ v₀ t k ∂(TauCeti.Probability.uniformMeasure ka kb) =
      sdofKappa m ka kb t * (sdofTauAcc m u₀ v₀ t kb - sdofTauAcc m u₀ v₀ t ka) :=
  integral_uniformMeasure_eq_sdofKappa_mul_sub hka hkab
    (fun _ hk ↦ hasDerivAt_sdofTauAcc hm hk ht u₀ v₀)
    (continuous_sdofFreeAcc m u₀ v₀ t).continuousOn

private noncomputable def sdofTrigInvVec (ω t : ℝ) : ℝ × ℝ × ℝ × ℝ × ℝ :=
  (Real.sin (ω * t), Real.cos (ω * t), Real.sin (2 * ω * t), Real.cos (2 * ω * t), t⁻¹)

private lemma tendsto_const_add_trigInvPoly_div (ω L : ℝ)
    {Φ : ℝ × ℝ × ℝ × ℝ × ℝ → ℝ} (hΦ : Continuous Φ)
    {f : ℝ → ℝ} (hf : ∀ t : ℝ, t ≠ 0 → f t = L + Φ (sdofTrigInvVec ω t) / t) :
    Tendsto f atTop (𝓝 L) := by
  let K : Set (ℝ × ℝ × ℝ × ℝ × ℝ) :=
    Icc (-1) 1 ×ˢ Icc (-1) 1 ×ˢ Icc (-1) 1 ×ˢ Icc (-1) 1 ×ˢ Icc (-1) 1
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_Icc.prod
    (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)))
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hΦ.continuousOn
  have h0 : Tendsto (fun t : ℝ ↦ Φ (sdofTrigInvVec ω t) / t) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_
      (tendsto_const_nhds.div_atTop tendsto_id : Tendsto (fun t : ℝ ↦ M / t) atTop (𝓝 0))
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    have hmem : sdofTrigInvVec ω t ∈ K := by
      refine ⟨abs_le.mp (Real.abs_sin_le_one _), abs_le.mp (Real.abs_cos_le_one _),
        abs_le.mp (Real.abs_sin_le_one _), abs_le.mp (Real.abs_cos_le_one _), ?_⟩
      dsimp [sdofTrigInvVec]
      exact ⟨by linarith [inv_nonneg.mpr (zero_le_one.trans ht)], inv_le_one_of_one_le₀ ht⟩
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (zero_lt_one.trans_le ht), ← Real.norm_eq_abs]
    exact div_le_div_of_nonneg_right (hM _ hmem) (zero_lt_one.trans_le ht).le
  have hlim : Tendsto (fun t : ℝ ↦ L + Φ (sdofTrigInvVec ω t) / t) atTop (𝓝 L) := by
    simpa only [add_zero] using tendsto_const_nhds.add h0
  exact hlim.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun t ht ↦ (hf t ht.ne').symm)

private lemma tendsto_sdofKappa_mul_sdofTauDisp_atTop (m ka kb u₀ v₀ k : ℝ) (hkab : ka < kb) :
    Tendsto (fun t ↦ sdofKappa m ka kb t * sdofTauDisp m u₀ v₀ t k) atTop (𝓝 0) := by
  let ω := sdofNatFreq m k; let c := 2 * m / (kb - ka)
  have hba : kb - ka ≠ 0 := sub_ne_zero.mpr hkab.ne'
  refine tendsto_const_add_trigInvPoly_div ω 0
    (Φ := fun p ↦ c * ((ω * p.1 + p.2.2.2.2 * p.2.1) * u₀ - p.2.1 * v₀))
    (by fun_prop) fun t ht ↦ ?_
  dsimp [sdofTrigInvVec, ω, c]; rw [sdofKappa_def, sdofTauDisp_def]; field_simp [hba, ht]; ring

private lemma tendsto_sdofKappa_mul_sdofTauVel_atTop (m ka kb u₀ v₀ k : ℝ) (hkab : ka < kb) :
    Tendsto (fun t ↦ sdofKappa m ka kb t * sdofTauVel m u₀ v₀ t k) atTop (𝓝 0) := by
  let ω := sdofNatFreq m k; let c := 2 * m / (kb - ka)
  have hba : kb - ka ≠ 0 := sub_ne_zero.mpr hkab.ne'
  refine tendsto_const_add_trigInvPoly_div ω 0
    (Φ := fun p ↦ c * (-(2 * ω * p.2.2.2.2 * p.1 + (2 * p.2.2.2.2 ^ 2 - ω ^ 2) * p.2.1) * u₀ +
      (ω * p.1 + p.2.2.2.2 * p.2.1) * v₀)) (by fun_prop) fun t ht ↦ ?_
  dsimp [sdofTrigInvVec, ω, c]; rw [sdofKappa_def, sdofTauVel_def]; field_simp [hba, ht]; ring

private lemma tendsto_sdofKappa_mul_sdofTauAcc_atTop (m ka kb u₀ v₀ k : ℝ) (hkab : ka < kb) :
    Tendsto (fun t ↦ sdofKappa m ka kb t * sdofTauAcc m u₀ v₀ t k) atTop (𝓝 0) := by
  let ω := sdofNatFreq m k; let c := 2 * m / (kb - ka)
  have hba : kb - ka ≠ 0 := sub_ne_zero.mpr hkab.ne'
  refine tendsto_const_add_trigInvPoly_div ω 0
    (Φ := fun p ↦ c * (-((ω ^ 3 - 6 * ω * p.2.2.2.2 ^ 2) * p.1 +
        3 * (ω ^ 2 * p.2.2.2.2 - 2 * p.2.2.2.2 ^ 3) * p.2.1) * u₀ -
      (2 * ω * p.2.2.2.2 * p.1 + (2 * p.2.2.2.2 ^ 2 - ω ^ 2) * p.2.1) * v₀))
    (by fun_prop) fun t ht ↦ ?_
  dsimp [sdofTrigInvVec, ω, c]; rw [sdofKappa_def, sdofTauAcc_def]; field_simp [hba, ht]; ring

private lemma tendsto_zero_of_eventually_eq_sub {f g₁ g₂ : ℝ → ℝ}
    (hg₁ : Tendsto g₁ atTop (𝓝 0)) (hg₂ : Tendsto g₂ atTop (𝓝 0))
    (heq : ∀ t > 0, f t = g₁ t - g₂ t) : Tendsto f atTop (𝓝 0) := by
  have hsub : Tendsto (fun t ↦ g₁ t - g₂ t) atTop (𝓝 0) := by simpa using hg₁.sub hg₂
  exact hsub.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun t ht ↦ (heq t ht).symm)

/-- Long-time decay of the expected SDOF displacement ($m > 0$, $0 < k_a < k_b$):
$\lim_{t \to +\infty} \mathbf{E}[u](t) = 0$. -/
theorem tendsto_integral_sdofFreeDisp_atTop {m ka kb : ℝ} (hm : 0 < m) (hka : 0 < ka)
    (hkab : ka < kb) (u₀ v₀ : ℝ) :
    Tendsto (fun t ↦ ∫ k, sdofFreeDisp m u₀ v₀ t k ∂(TauCeti.Probability.uniformMeasure ka kb))
      atTop (𝓝 0) :=
  tendsto_zero_of_eventually_eq_sub (tendsto_sdofKappa_mul_sdofTauDisp_atTop m ka kb u₀ v₀ kb hkab)
    (tendsto_sdofKappa_mul_sdofTauDisp_atTop m ka kb u₀ v₀ ka hkab)
    fun t ht ↦ by rw [integral_sdofFreeDisp_uniformMeasure hm hka hkab ht u₀ v₀, mul_sub]

/-- Long-time decay of the expected SDOF velocity ($m > 0$, $0 < k_a < k_b$):
$\lim_{t \to +\infty} \mathbf{E}[\dot{u}](t) = 0$. -/
theorem tendsto_integral_sdofFreeVel_atTop {m ka kb : ℝ} (hm : 0 < m) (hka : 0 < ka)
    (hkab : ka < kb) (u₀ v₀ : ℝ) :
    Tendsto (fun t ↦ ∫ k, sdofFreeVel m u₀ v₀ t k ∂(TauCeti.Probability.uniformMeasure ka kb))
      atTop (𝓝 0) :=
  tendsto_zero_of_eventually_eq_sub (tendsto_sdofKappa_mul_sdofTauVel_atTop m ka kb u₀ v₀ kb hkab)
    (tendsto_sdofKappa_mul_sdofTauVel_atTop m ka kb u₀ v₀ ka hkab)
    fun t ht ↦ by rw [integral_sdofFreeVel_uniformMeasure hm hka hkab ht u₀ v₀, mul_sub]

/-- Long-time decay of the expected SDOF acceleration ($m > 0$, $0 < k_a < k_b$):
$\lim_{t \to +\infty} \mathbf{E}[\ddot{u}](t) = 0$. -/
theorem tendsto_integral_sdofFreeAcc_atTop {m ka kb : ℝ} (hm : 0 < m) (hka : 0 < ka)
    (hkab : ka < kb) (u₀ v₀ : ℝ) :
    Tendsto (fun t ↦ ∫ k, sdofFreeAcc m u₀ v₀ t k ∂(TauCeti.Probability.uniformMeasure ka kb))
      atTop (𝓝 0) :=
  tendsto_zero_of_eventually_eq_sub (tendsto_sdofKappa_mul_sdofTauAcc_atTop m ka kb u₀ v₀ kb hkab)
    (tendsto_sdofKappa_mul_sdofTauAcc_atTop m ka kb u₀ v₀ ka hkab)
    fun t ht ↦ by rw [integral_sdofFreeAcc_uniformMeasure hm hka hkab ht u₀ v₀, mul_sub]

/-! ### 3. Exact closed-form variances, uniform boundedness, and asymptotic variance limits -/

/-- Auxiliary $\varrho_u(t, k)$ function for the exact variance of the SDOF displacement, expressed
via $\ln k$ and the cosine integral $\mathrm{Ci}(2 \omega(k) t)$. -/
noncomputable def sdofRhoDisp (m u₀ v₀ t k : ℝ) : ℝ :=
  -(1 / 4) * (Real.sin (sdofNatFreq m k * t) ^ 2 -
      sdofNatFreq m k * t * Real.sin (2 * sdofNatFreq m k * t) -
      sdofNatFreq m k ^ 2 * t ^ 2) * u₀ ^ 2 -
    (1 / 2) * Real.cos (2 * sdofNatFreq m k * t) * u₀ * v₀ * t +
    (1 / 4) * (Real.log k - 2 * Real.cosineIntegral (2 * sdofNatFreq m k * t)) * v₀ ^ 2 * t ^ 2

/-- Definitional expansion of `sdofRhoDisp`. -/
theorem sdofRhoDisp_def (m u₀ v₀ t k : ℝ) :
    sdofRhoDisp m u₀ v₀ t k = -(1 / 4) * (Real.sin (sdofNatFreq m k * t) ^ 2 -
      sdofNatFreq m k * t * Real.sin (2 * sdofNatFreq m k * t) -
      sdofNatFreq m k ^ 2 * t ^ 2) * u₀ ^ 2 -
      (1 / 2) * Real.cos (2 * sdofNatFreq m k * t) * u₀ * v₀ * t +
      (1 / 4) * (Real.log k - 2 * Real.cosineIntegral (2 * sdofNatFreq m k * t)) *
        v₀ ^ 2 * t ^ 2 := rfl

/-- Auxiliary $\varrho_v(t, k)$ function for the exact variance of the SDOF velocity. -/
noncomputable def sdofRhoVel (m u₀ v₀ t k : ℝ) : ℝ :=
  (1 / 16) * (2 * (3 * sdofNatFreq m k * t - 2 * sdofNatFreq m k ^ 3 * t ^ 3) *
        Real.sin (2 * sdofNatFreq m k * t) +
      3 * (1 - 2 * sdofNatFreq m k ^ 2 * t ^ 2) * Real.cos (2 * sdofNatFreq m k * t) +
      2 * sdofNatFreq m k ^ 4 * t ^ 4) * u₀ ^ 2 * (t ^ 2)⁻¹ -
    (1 / 4) * (2 * sdofNatFreq m k * t * Real.sin (2 * sdofNatFreq m k * t) +
      (1 - 2 * sdofNatFreq m k ^ 2 * t ^ 2) * Real.cos (2 * sdofNatFreq m k * t)) * u₀ * v₀ * t⁻¹ -
    (1 / 4) * (Real.sin (sdofNatFreq m k * t) ^ 2 -
      sdofNatFreq m k * t * Real.sin (2 * sdofNatFreq m k * t) -
      sdofNatFreq m k ^ 2 * t ^ 2) * v₀ ^ 2

/-- Definitional expansion of `sdofRhoVel`. -/
theorem sdofRhoVel_def (m u₀ v₀ t k : ℝ) :
    sdofRhoVel m u₀ v₀ t k = (1 / 16) * (2 * (3 * sdofNatFreq m k * t -
      2 * sdofNatFreq m k ^ 3 * t ^ 3) * Real.sin (2 * sdofNatFreq m k * t) +
      3 * (1 - 2 * sdofNatFreq m k ^ 2 * t ^ 2) * Real.cos (2 * sdofNatFreq m k * t) +
      2 * sdofNatFreq m k ^ 4 * t ^ 4) * u₀ ^ 2 * (t ^ 2)⁻¹ -
      (1 / 4) * (2 * sdofNatFreq m k * t * Real.sin (2 * sdofNatFreq m k * t) +
        (1 - 2 * sdofNatFreq m k ^ 2 * t ^ 2) *
          Real.cos (2 * sdofNatFreq m k * t)) * u₀ * v₀ * t⁻¹ -
      (1 / 4) * (Real.sin (sdofNatFreq m k * t) ^ 2 -
        sdofNatFreq m k * t * Real.sin (2 * sdofNatFreq m k * t) -
        sdofNatFreq m k ^ 2 * t ^ 2) * v₀ ^ 2 := rfl

/-- Auxiliary $\varrho_a(t, k)$ function for the exact variance of the SDOF acceleration. -/
noncomputable def sdofRhoAcc (m u₀ v₀ t k : ℝ) : ℝ :=
  (1 / 48) * (6 * (2 * sdofNatFreq m k ^ 5 * t ^ 5 - 10 * sdofNatFreq m k ^ 3 * t ^ 3 +
          15 * sdofNatFreq m k * t) * Real.sin (2 * sdofNatFreq m k * t) +
      15 * (2 * sdofNatFreq m k ^ 4 * t ^ 4 - 6 * sdofNatFreq m k ^ 2 * t ^ 2 + 3) *
        Real.cos (2 * sdofNatFreq m k * t) + 4 * sdofNatFreq m k ^ 6 * t ^ 6) * u₀ ^ 2 * (t ^ 4)⁻¹ +
    (1 / 8) * (4 * (2 * sdofNatFreq m k ^ 3 * t ^ 3 - 3 * sdofNatFreq m k * t) *
        Real.sin (2 * sdofNatFreq m k * t) -
      2 * (2 * sdofNatFreq m k ^ 4 * t ^ 4 - 6 * sdofNatFreq m k ^ 2 * t ^ 2 + 3) *
        Real.cos (2 * sdofNatFreq m k * t)) * u₀ * v₀ * (t ^ 3)⁻¹ -
    (1 / 16) * (2 * (2 * sdofNatFreq m k ^ 3 * t ^ 3 - 3 * sdofNatFreq m k * t) *
        Real.sin (2 * sdofNatFreq m k * t) +
      3 * (2 * sdofNatFreq m k ^ 2 * t ^ 2 - 1) * Real.cos (2 * sdofNatFreq m k * t) -
      2 * sdofNatFreq m k ^ 4 * t ^ 4) * v₀ ^ 2 * (t ^ 2)⁻¹

/-- Definitional expansion of `sdofRhoAcc`. -/
theorem sdofRhoAcc_def (m u₀ v₀ t k : ℝ) :
    sdofRhoAcc m u₀ v₀ t k = (1 / 48) * (6 * (2 * sdofNatFreq m k ^ 5 * t ^ 5 -
      10 * sdofNatFreq m k ^ 3 * t ^ 3 + 15 * sdofNatFreq m k * t) *
        Real.sin (2 * sdofNatFreq m k * t) + 15 * (2 * sdofNatFreq m k ^ 4 * t ^ 4 -
        6 * sdofNatFreq m k ^ 2 * t ^ 2 + 3) * Real.cos (2 * sdofNatFreq m k * t) +
      4 * sdofNatFreq m k ^ 6 * t ^ 6) * u₀ ^ 2 * (t ^ 4)⁻¹ +
      (1 / 8) * (4 * (2 * sdofNatFreq m k ^ 3 * t ^ 3 - 3 * sdofNatFreq m k * t) *
        Real.sin (2 * sdofNatFreq m k * t) - 2 * (2 * sdofNatFreq m k ^ 4 * t ^ 4 -
        6 * sdofNatFreq m k ^ 2 * t ^ 2 + 3) * Real.cos (2 * sdofNatFreq m k * t)) *
        u₀ * v₀ * (t ^ 3)⁻¹ -
      (1 / 16) * (2 * (2 * sdofNatFreq m k ^ 3 * t ^ 3 - 3 * sdofNatFreq m k * t) *
        Real.sin (2 * sdofNatFreq m k * t) + 3 * (2 * sdofNatFreq m k ^ 2 * t ^ 2 - 1) *
        Real.cos (2 * sdofNatFreq m k * t) - 2 * sdofNatFreq m k ^ 4 * t ^ 4) *
        v₀ ^ 2 * (t ^ 2)⁻¹ := rfl

private lemma hasDerivAt_quin_sin_two_add_quar_cos_two (a b c d e r θ : ℝ) :
    HasDerivAt (fun x ↦ (a * x ^ 5 + b * x ^ 3 + c * x) * Real.sin (2 * x) +
        (d * x ^ 4 + e * x ^ 2 + r) * Real.cos (2 * x))
      (((5 * a - 2 * d) * θ ^ 4 + (3 * b - 2 * e) * θ ^ 2 + (c - 2 * r)) * Real.sin (2 * θ) +
        (2 * a * θ ^ 5 + (2 * b + 4 * d) * θ ^ 3 + (2 * c + 2 * e) * θ) * Real.cos (2 * θ)) θ := by
  have hp : HasDerivAt (fun x ↦ a * x ^ 5 + b * x ^ 3 + c * x)
      (5 * a * θ ^ 4 + 3 * b * θ ^ 2 + c) θ :=
    ((((hasDerivAt_pow 5 θ).const_mul a).add ((hasDerivAt_pow 3 θ).const_mul b)).add
      ((hasDerivAt_id' θ).const_mul c)).congr_deriv (by ring)
  have hq : HasDerivAt (fun x ↦ d * x ^ 4 + e * x ^ 2 + r) (4 * d * θ ^ 3 + 2 * e * θ) θ :=
    ((((hasDerivAt_pow 4 θ).const_mul d).add ((hasDerivAt_pow 2 θ).const_mul e)).add_const
      r).congr_deriv (by ring)
  exact ((hp.mul (hasDerivAt_sin_mul 2 θ)).add (hq.mul (hasDerivAt_cos_mul 2 θ))).congr_deriv
    (by ring)

private lemma hasDerivAt_quarter_sin_sq_sub (θ : ℝ) :
    HasDerivAt (fun x ↦ -(1 / 4) * (Real.sin x ^ 2 - x * Real.sin (2 * x) - x ^ 2))
      (θ * Real.cos θ ^ 2) θ := by
  have hs2 : HasDerivAt (fun x ↦ Real.sin x ^ 2) (2 * Real.sin θ * Real.cos θ) θ :=
    ((Real.hasDerivAt_sin θ).mul (Real.hasDerivAt_sin θ)).congr_of_eventuallyEq
      (Eventually.of_forall fun x ↦ sq (Real.sin x)) |>.congr_deriv (by ring)
  have hxsin : HasDerivAt (fun x ↦ x * Real.sin (2 * x))
      (Real.sin (2 * θ) + 2 * θ * Real.cos (2 * θ)) θ :=
    ((hasDerivAt_id' θ).mul (hasDerivAt_sin_mul 2 θ)).congr_deriv (by ring)
  refine (((hs2.sub hxsin).sub (hasDerivAt_pow 2 θ)).const_mul (-(1 / 4))).congr_deriv ?_
  rw [Real.sin_two_mul, Real.cos_two_mul]; ring

/-- Second-moment stiffness antiderivative identity for the SDOF displacement
($m > 0$, $k > 0$, $t > 0$):
$\frac{d}{dk}\left(\frac{2 m}{t^2} \varrho_u(t, k)\right) = u(t, k)^2$. -/
theorem hasDerivAt_sdofRhoDisp {m k t : ℝ} (hm : 0 < m) (hk : 0 < k) (ht : 0 < t) (u₀ v₀ : ℝ) :
    HasDerivAt (fun x ↦ (2 * m / t ^ 2) * sdofRhoDisp m u₀ v₀ t x)
      (sdofFreeDisp m u₀ v₀ t k ^ 2) k := by
  let ω := sdofNatFreq m k; let θ := ω * t
  have hω_pos : 0 < ω := sdofNatFreq_pos hm hk
  have hω : ω ≠ 0 := hω_pos.ne'; have ht0 : t ≠ 0 := ht.ne'
  have hm0 : m ≠ 0 := hm.ne'; have hk0 : k ≠ 0 := hk.ne'
  have hθ_pos : 0 < θ := mul_pos hω_pos ht
  have hg1 : HasDerivAt
      (fun x ↦ -(1 / 4) * (Real.sin x ^ 2 - x * Real.sin (2 * x) - x ^ 2) * u₀ ^ 2 -
        (1 / 2) * Real.cos (2 * x) * u₀ * v₀ * t -
        (1 / 2) * Real.cosineIntegral (2 * x) * v₀ ^ 2 * t ^ 2)
      (θ * Real.cos θ ^ 2 * u₀ ^ 2 + Real.sin (2 * θ) * u₀ * v₀ * t -
        (1 / 2) * (Real.cos (2 * θ) / θ) * v₀ ^ 2 * t ^ 2) θ := by
    have h2 : HasDerivAt (fun x : ℝ ↦ 2 * x) 2 θ :=
      ((hasDerivAt_id' θ).const_mul 2).congr_deriv (by ring)
    have hci : HasDerivAt (fun x ↦ Real.cosineIntegral (2 * x)) (Real.cos (2 * θ) / θ) θ := by
      refine ((Real.hasDerivAt_cosineIntegral (by positivity : 2 * θ ≠ 0)).comp θ h2).congr_deriv ?_
      have hθ0 : θ ≠ 0 := hθ_pos.ne'; field_simp [hθ0]
    exact ((((hasDerivAt_quarter_sin_sq_sub θ).mul_const (u₀ ^ 2)).sub
      ((((hasDerivAt_cos_mul 2 θ).const_mul (1 / 2)).mul_const u₀).mul_const v₀ |>.mul_const
        t)).sub (((hci.const_mul (1 / 2)).mul_const (v₀ ^ 2)).mul_const (t ^ 2))).congr_deriv
      (by ring)
  have hpart1 := hasDerivAt_scale_comp_sdofNatFreq hm hk ht hg1 (fun _ ↦ rfl) rfl
  have hlog : HasDerivAt (fun x ↦ (2 * m / t ^ 2) * ((1 / 4) * Real.log x * v₀ ^ 2 * t ^ 2))
      (v₀ ^ 2 / (2 * ω ^ 2)) k := by
    refine ((((Real.hasDerivAt_log hk0).const_mul (1 / 4)).mul_const (v₀ ^ 2)).mul_const
      (t ^ 2) |>.const_mul (2 * m / t ^ 2)).congr_deriv ?_
    dsimp [ω]; rw [sdofNatFreq_sq hm hk.le]; field_simp [hk0, ht0, hm0]; ring
  refine ((hpart1.add hlog).congr_of_eventuallyEq (Eventually.of_forall fun x ↦ by
    simp only [Pi.add_apply, mul_assoc]; rw [sdofRhoDisp_def]
    simp only [mul_assoc]; ring)).congr_deriv ?_
  have hcos2_eq : Real.cos (2 * θ) = 1 - 2 * Real.sin θ ^ 2 := by
    rw [Real.cos_two_mul]; linarith [Real.sin_sq_add_cos_sq θ]
  rw [Real.sin_two_mul, hcos2_eq, sdofFreeDisp_def]
  change (θ * Real.cos θ ^ 2 * u₀ ^ 2 + 2 * Real.sin θ * Real.cos θ * u₀ * v₀ * t -
      1 / 2 * ((1 - 2 * Real.sin θ ^ 2) / θ) * v₀ ^ 2 * t ^ 2) / θ +
    v₀ ^ 2 / (2 * ω ^ 2) = (u₀ * Real.cos θ + v₀ / ω * Real.sin θ) ^ 2
  dsimp [θ]; field_simp [hω, ht0]; ring

/-- Second-moment stiffness antiderivative identity for the SDOF velocity ($m > 0$, $k > 0$,
$t > 0$): $\frac{d}{dk}\left(\frac{2 m}{t^2} \varrho_v(t, k)\right) = \dot{u}(t, k)^2$. -/
theorem hasDerivAt_sdofRhoVel {m k t : ℝ} (hm : 0 < m) (hk : 0 < k) (ht : 0 < t) (u₀ v₀ : ℝ) :
    HasDerivAt (fun x ↦ (2 * m / t ^ 2) * sdofRhoVel m u₀ v₀ t x)
      (sdofFreeVel m u₀ v₀ t k ^ 2) k := by
  let θ := sdofNatFreq m k * t
  have hω : sdofNatFreq m k ≠ 0 := sdofNatFreq_ne_zero hm hk; have ht0 : t ≠ 0 := ht.ne'
  have hg := (((((((hasDerivAt_quin_sin_two_add_quar_cos_two 0 (-4) 6 0 (-6) 3 θ).add
    ((hasDerivAt_pow 4 θ).const_mul 2)).const_mul (1 / 16)).mul_const (u₀ ^ 2)).mul_const
    (t ^ 2)⁻¹).sub (((((hasDerivAt_quin_sin_two_add_quar_cos_two 0 0 2 0 (-2) 1 θ).const_mul
    (1 / 4)).mul_const u₀).mul_const v₀).mul_const t⁻¹)).add
    ((hasDerivAt_quarter_sin_sq_sub θ).mul_const (v₀ ^ 2))).congr_deriv
    (g' := (1 / 2) * θ ^ 3 * (1 - Real.cos (2 * θ)) * u₀ ^ 2 * (t ^ 2)⁻¹ -
      θ ^ 2 * Real.sin (2 * θ) * u₀ * v₀ * t⁻¹ + θ * Real.cos θ ^ 2 * v₀ ^ 2) (by ring)
  refine hasDerivAt_scale_comp_sdofNatFreq hm hk ht hg (fun x ↦ ?_) ?_
  · simp only [Pi.add_apply, Pi.sub_apply, mul_assoc]; rw [sdofRhoVel_def]
    simp only [mul_assoc]; ring
  · have hcos2_eq : 1 - Real.cos (2 * θ) = 2 * Real.sin θ ^ 2 := by
      rw [Real.cos_two_mul]; linarith [Real.sin_sq_add_cos_sq θ]
    rw [hcos2_eq, Real.sin_two_mul]; dsimp [θ]; rw [sdofFreeVel_def]; field_simp [hω, ht0]; ring

/-- Second-moment stiffness antiderivative identity for the SDOF acceleration ($m > 0$, $k > 0$,
$t > 0$): $\frac{d}{dk}\left(\frac{2 m}{t^2} \varrho_a(t, k)\right) = \ddot{u}(t, k)^2$. -/
theorem hasDerivAt_sdofRhoAcc {m k t : ℝ} (hm : 0 < m) (hk : 0 < k) (ht : 0 < t) (u₀ v₀ : ℝ) :
    HasDerivAt (fun x ↦ (2 * m / t ^ 2) * sdofRhoAcc m u₀ v₀ t x)
      (sdofFreeAcc m u₀ v₀ t k ^ 2) k := by
  let θ := sdofNatFreq m k * t
  have hω : sdofNatFreq m k ≠ 0 := sdofNatFreq_ne_zero hm hk; have ht0 : t ≠ 0 := ht.ne'
  have hg1 := (hasDerivAt_quin_sin_two_add_quar_cos_two 12 (-60) 90 30 (-90) 45 θ).add
    ((hasDerivAt_pow 6 θ).const_mul 4)
  have hg2 := hasDerivAt_quin_sin_two_add_quar_cos_two 0 8 (-12) (-4) 12 (-6) θ
  have hg3 := (hasDerivAt_quin_sin_two_add_quar_cos_two 0 4 (-6) 0 6 (-3) θ).sub
    ((hasDerivAt_pow 4 θ).const_mul 2)
  have hg := (((((hg1.const_mul (1 / 48)).mul_const (u₀ ^ 2)).mul_const (t ^ 4)⁻¹).add
    ((((hg2.const_mul (1 / 8)).mul_const u₀).mul_const v₀).mul_const (t ^ 3)⁻¹)).sub
    (((hg3.const_mul (1 / 16)).mul_const (v₀ ^ 2)).mul_const (t ^ 2)⁻¹)).congr_deriv
    (g' := (1 / 2) * θ ^ 5 * (1 + Real.cos (2 * θ)) * u₀ ^ 2 * (t ^ 4)⁻¹ +
      θ ^ 4 * Real.sin (2 * θ) * u₀ * v₀ * (t ^ 3)⁻¹ +
      (1 / 2) * θ ^ 3 * (1 - Real.cos (2 * θ)) * v₀ ^ 2 * (t ^ 2)⁻¹) (by ring)
  refine hasDerivAt_scale_comp_sdofNatFreq hm hk ht hg (fun x ↦ ?_) ?_
  · simp only [Pi.add_apply, Pi.sub_apply, mul_assoc]; rw [sdofRhoAcc_def]
    simp only [mul_assoc]; ring
  · have hcos2_sub : 1 - Real.cos (2 * θ) = 2 * Real.sin θ ^ 2 := by
      rw [Real.cos_two_mul]; linarith [Real.sin_sq_add_cos_sq θ]
    have hcos2_add : 1 + Real.cos (2 * θ) = 2 * Real.cos θ ^ 2 := by rw [Real.cos_two_mul]; ring
    rw [hcos2_add, hcos2_sub, Real.sin_two_mul]
    dsimp [θ]; rw [sdofFreeAcc_def]; field_simp [hω, ht0]; ring

private lemma variance_uniformMeasure_eq_sdofKappa_mul_sub_sub_sq {m ka kb t : ℝ}
    (hka : 0 < ka) (hkab : ka < kb) {f F : ℝ → ℝ}
    (hmem : MemLp f 2 (TauCeti.Probability.uniformMeasure ka kb))
    (hderiv : ∀ k, 0 < k → HasDerivAt (fun x ↦ (2 * m / t ^ 2) * F x) (f k ^ 2) k)
    (hcont : ContinuousOn f (Icc ka kb)) :
    variance f (TauCeti.Probability.uniformMeasure ka kb) =
      sdofKappa m ka kb t * (F kb - F ka) -
        (∫ k, f k ∂(TauCeti.Probability.uniformMeasure ka kb)) ^ 2 := by
  have hprob : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure ka kb) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure hkab
  rw [variance_eq_sub hmem]
  exact congrArg (· - _)
    (integral_uniformMeasure_eq_sdofKappa_mul_sub hka hkab hderiv (hcont.pow 2))

/-- Exact closed-form variance of the SDOF free-vibration displacement under
`TauCeti.Probability.uniformMeasure ka kb` for $m > 0$, $0 < k_a < k_b$, and $t > 0$. -/
theorem variance_sdofFreeDisp_uniformMeasure {m ka kb t : ℝ} (hm : 0 < m) (hka : 0 < ka)
    (hkab : ka < kb) (ht : 0 < t) (u₀ v₀ : ℝ) :
    variance (fun k ↦ sdofFreeDisp m u₀ v₀ t k) (TauCeti.Probability.uniformMeasure ka kb) =
      sdofKappa m ka kb t * (sdofRhoDisp m u₀ v₀ t kb - sdofRhoDisp m u₀ v₀ t ka) -
        (∫ k, sdofFreeDisp m u₀ v₀ t k ∂(TauCeti.Probability.uniformMeasure ka kb)) ^ 2 :=
  variance_uniformMeasure_eq_sdofKappa_mul_sub_sub_sq hka hkab
    (memLp_sdofFreeDisp_uniformMeasure hm hka hkab u₀ v₀ t)
    (fun _ hk ↦ hasDerivAt_sdofRhoDisp hm hk ht u₀ v₀) (continuousOn_sdofFreeDisp hm hka u₀ v₀ t)

/-- Exact closed-form variance of the SDOF free-vibration velocity under
`TauCeti.Probability.uniformMeasure ka kb` for $m > 0$, $0 < k_a < k_b$, and $t > 0$. -/
theorem variance_sdofFreeVel_uniformMeasure {m ka kb t : ℝ} (hm : 0 < m) (hka : 0 < ka)
    (hkab : ka < kb) (ht : 0 < t) (u₀ v₀ : ℝ) :
    variance (fun k ↦ sdofFreeVel m u₀ v₀ t k) (TauCeti.Probability.uniformMeasure ka kb) =
      sdofKappa m ka kb t * (sdofRhoVel m u₀ v₀ t kb - sdofRhoVel m u₀ v₀ t ka) -
        (∫ k, sdofFreeVel m u₀ v₀ t k ∂(TauCeti.Probability.uniformMeasure ka kb)) ^ 2 :=
  variance_uniformMeasure_eq_sdofKappa_mul_sub_sub_sq hka hkab
    (memLp_sdofFreeVel_uniformMeasure hm hka hkab u₀ v₀ t)
    (fun _ hk ↦ hasDerivAt_sdofRhoVel hm hk ht u₀ v₀)
    (continuous_sdofFreeVel m u₀ v₀ t).continuousOn

/-- Exact closed-form variance of the SDOF free-vibration acceleration under
`TauCeti.Probability.uniformMeasure ka kb` for $m > 0$, $0 < k_a < k_b$, and $t > 0$. -/
theorem variance_sdofFreeAcc_uniformMeasure {m ka kb t : ℝ} (hm : 0 < m) (hka : 0 < ka)
    (hkab : ka < kb) (ht : 0 < t) (u₀ v₀ : ℝ) :
    variance (fun k ↦ sdofFreeAcc m u₀ v₀ t k) (TauCeti.Probability.uniformMeasure ka kb) =
      sdofKappa m ka kb t * (sdofRhoAcc m u₀ v₀ t kb - sdofRhoAcc m u₀ v₀ t ka) -
        (∫ k, sdofFreeAcc m u₀ v₀ t k ∂(TauCeti.Probability.uniformMeasure ka kb)) ^ 2 :=
  variance_uniformMeasure_eq_sdofKappa_mul_sub_sub_sq hka hkab
    (memLp_sdofFreeAcc_uniformMeasure hm hka hkab u₀ v₀ t)
    (fun _ hk ↦ hasDerivAt_sdofRhoAcc hm hk ht u₀ v₀)
    (continuous_sdofFreeAcc m u₀ v₀ t).continuousOn

/-- Asymptotic variance limit of the SDOF displacement as $t \to +\infty$. -/
noncomputable def sdofAsymptoticVarDisp (m ka kb u₀ v₀ : ℝ) : ℝ :=
  (1 / 2) * u₀ ^ 2 + (1 / 2) * Real.log (kb / ka) * (m / (kb - ka)) * v₀ ^ 2

/-- Definitional expansion of `sdofAsymptoticVarDisp`. -/
theorem sdofAsymptoticVarDisp_def (m ka kb u₀ v₀ : ℝ) : sdofAsymptoticVarDisp m ka kb u₀ v₀ =
    (1 / 2) * u₀ ^ 2 + (1 / 2) * Real.log (kb / ka) * (m / (kb - ka)) * v₀ ^ 2 := rfl

/-- Asymptotic variance limit of the SDOF velocity as $t \to +\infty$. -/
noncomputable def sdofAsymptoticVarVel (m ka kb u₀ v₀ : ℝ) : ℝ :=
  (1 / 4) * ((ka + kb) / m) * u₀ ^ 2 + (1 / 2) * v₀ ^ 2

/-- Definitional expansion of `sdofAsymptoticVarVel`. -/
theorem sdofAsymptoticVarVel_def (m ka kb u₀ v₀ : ℝ) : sdofAsymptoticVarVel m ka kb u₀ v₀ =
    (1 / 4) * ((ka + kb) / m) * u₀ ^ 2 + (1 / 2) * v₀ ^ 2 := rfl

/-- Asymptotic variance limit of the SDOF acceleration as $t \to +\infty$. -/
noncomputable def sdofAsymptoticVarAcc (m ka kb u₀ v₀ : ℝ) : ℝ :=
  (1 / 6) * ((ka ^ 2 + ka * kb + kb ^ 2) / m ^ 2) * u₀ ^ 2 + (1 / 4) * ((ka + kb) / m) * v₀ ^ 2

/-- Definitional expansion of `sdofAsymptoticVarAcc`. -/
theorem sdofAsymptoticVarAcc_def (m ka kb u₀ v₀ : ℝ) : sdofAsymptoticVarAcc m ka kb u₀ v₀ =
    (1 / 6) * ((ka ^ 2 + ka * kb + kb ^ 2) / m ^ 2) * u₀ ^ 2 +
      (1 / 4) * ((ka + kb) / m) * v₀ ^ 2 := rfl

private lemma tendsto_sdofKappa_mul_sdofRhoDisp_atTop {m ka kb k : ℝ} (hm : 0 < m) (hk : 0 < k)
    (hkab : ka < kb) (u₀ v₀ : ℝ) :
    Tendsto (fun t ↦ sdofKappa m ka kb t * sdofRhoDisp m u₀ v₀ t k) atTop
      (𝓝 ((k / (2 * (kb - ka))) * u₀ ^ 2 + (m / (2 * (kb - ka))) * Real.log k * v₀ ^ 2)) := by
  let ω := sdofNatFreq m k; let c := 2 * m / (kb - ka)
  have hω : 0 < ω := sdofNatFreq_pos hm hk; have hba : kb - ka ≠ 0 := sub_ne_zero.mpr hkab.ne'
  have hosc := tendsto_const_add_trigInvPoly_div ω
    (c * (1 / 4) * ω ^ 2 * u₀ ^ 2 + c * (1 / 4) * Real.log k * v₀ ^ 2)
    (Φ := fun p ↦ c * (-(1 / 4) * (p.2.2.2.2 * p.1 ^ 2 - ω * p.2.2.1) * u₀ ^ 2 -
      (1 / 2) * p.2.2.2.1 * u₀ * v₀)) (by fun_prop) (fun _ _ ↦ rfl)
  have hci : Tendsto
      (fun t : ℝ ↦ -(c * (1 / 2) * v₀ ^ 2) * Real.cosineIntegral (2 * ω * t)) atTop (𝓝 0) := by
    have hcomp : Tendsto (fun t : ℝ ↦ Real.cosineIntegral (2 * ω * t)) atTop (𝓝 0) :=
      Real.tendsto_cosineIntegral_atTop.comp (tendsto_id.const_mul_atTop (mul_pos zero_lt_two hω))
    simpa only [mul_zero] using hcomp.const_mul (-(c * (1 / 2) * v₀ ^ 2))
  have hcomb := hosc.add hci
  have hval : c * (1 / 4) * ω ^ 2 * u₀ ^ 2 + c * (1 / 4) * Real.log k * v₀ ^ 2 + 0 =
      (k / (2 * (kb - ka))) * u₀ ^ 2 + (m / (2 * (kb - ka))) * Real.log k * v₀ ^ 2 := by
    dsimp [ω, c]; rw [sdofNatFreq_sq hm hk.le]; have hm0 : m ≠ 0 := hm.ne'; field_simp [hba, hm0]
    ring
  rw [hval] at hcomb; refine hcomb.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun t ht ↦ ?_)
  dsimp [sdofTrigInvVec, ω, c]; rw [sdofKappa_def, sdofRhoDisp_def]
  have ht0 : t ≠ 0 := ht.ne'; field_simp [hba, ht0]; ring

private lemma tendsto_sdofKappa_mul_sdofRhoVel_atTop {m ka kb k : ℝ} (hm : 0 < m) (hk : 0 < k)
    (hkab : ka < kb) (u₀ v₀ : ℝ) :
    Tendsto (fun t ↦ sdofKappa m ka kb t * sdofRhoVel m u₀ v₀ t k) atTop
      (𝓝 ((k ^ 2 / (4 * m * (kb - ka))) * u₀ ^ 2 + (k / (2 * (kb - ka))) * v₀ ^ 2)) := by
  let ω := sdofNatFreq m k; let c := 2 * m / (kb - ka)
  have hba : kb - ka ≠ 0 := sub_ne_zero.mpr hkab.ne'
  have hlim : Tendsto (fun t ↦ sdofKappa m ka kb t * sdofRhoVel m u₀ v₀ t k) atTop
      (𝓝 (c * ((1 / 8) * ω ^ 4 * u₀ ^ 2 + (1 / 4) * ω ^ 2 * v₀ ^ 2))) := by
    refine tendsto_const_add_trigInvPoly_div ω _
      (Φ := fun p ↦ c * ((1 / 16) * (2 * (3 * ω * p.2.2.2.2 ^ 2 - 2 * ω ^ 3) * p.2.2.1 +
          3 * (p.2.2.2.2 ^ 3 - 2 * ω ^ 2 * p.2.2.2.2) * p.2.2.2.1) * u₀ ^ 2 -
        (1 / 4) * (2 * ω * p.2.2.2.2 * p.2.2.1 + (p.2.2.2.2 ^ 2 - 2 * ω ^ 2) * p.2.2.2.1) *
          u₀ * v₀ - (1 / 4) * (p.2.2.2.2 * p.1 ^ 2 - ω * p.2.2.1) * v₀ ^ 2))
      (by fun_prop) fun t ht ↦ ?_
    dsimp [sdofTrigInvVec, ω, c]; rw [sdofKappa_def, sdofRhoVel_def]; field_simp [hba, ht]; ring
  have hval : c * ((1 / 8) * ω ^ 4 * u₀ ^ 2 + (1 / 4) * ω ^ 2 * v₀ ^ 2) =
      (k ^ 2 / (4 * m * (kb - ka))) * u₀ ^ 2 + (k / (2 * (kb - ka))) * v₀ ^ 2 := by
    have hsq : sdofNatFreq m k ^ 2 = k / m := sdofNatFreq_sq hm hk.le
    have h4 : sdofNatFreq m k ^ 4 = (k / m) ^ 2 := by rw [← hsq]; ring
    dsimp [ω, c]; rw [h4, hsq]; have hm0 : m ≠ 0 := hm.ne'; field_simp [hba, hm0]; ring
  rwa [hval] at hlim

private lemma tendsto_sdofKappa_mul_sdofRhoAcc_atTop {m ka kb k : ℝ} (hm : 0 < m) (hk : 0 < k)
    (hkab : ka < kb) (u₀ v₀ : ℝ) :
    Tendsto (fun t ↦ sdofKappa m ka kb t * sdofRhoAcc m u₀ v₀ t k) atTop
      (𝓝 ((k ^ 3 / (6 * m ^ 2 * (kb - ka))) * u₀ ^ 2 +
        (k ^ 2 / (4 * m * (kb - ka))) * v₀ ^ 2)) := by
  let ω := sdofNatFreq m k; let c := 2 * m / (kb - ka)
  have hba : kb - ka ≠ 0 := sub_ne_zero.mpr hkab.ne'
  have hlim : Tendsto (fun t ↦ sdofKappa m ka kb t * sdofRhoAcc m u₀ v₀ t k) atTop
      (𝓝 (c * ((1 / 12) * ω ^ 6 * u₀ ^ 2 + (1 / 8) * ω ^ 4 * v₀ ^ 2))) := by
    refine tendsto_const_add_trigInvPoly_div ω _
      (Φ := fun p ↦ c * ((1 / 48) * (6 * (2 * ω ^ 5 - 10 * ω ^ 3 * p.2.2.2.2 ^ 2 +
            15 * ω * p.2.2.2.2 ^ 4) * p.2.2.1 + 15 * (2 * ω ^ 4 * p.2.2.2.2 -
            6 * ω ^ 2 * p.2.2.2.2 ^ 3 + 3 * p.2.2.2.2 ^ 5) * p.2.2.2.1) * u₀ ^ 2 +
        (1 / 8) * (4 * (2 * ω ^ 3 * p.2.2.2.2 - 3 * ω * p.2.2.2.2 ^ 3) * p.2.2.1 -
          2 * (2 * ω ^ 4 - 6 * ω ^ 2 * p.2.2.2.2 ^ 2 + 3 * p.2.2.2.2 ^ 4) * p.2.2.2.1) *
          u₀ * v₀ - (1 / 16) * (2 * (2 * ω ^ 3 - 3 * ω * p.2.2.2.2 ^ 2) * p.2.2.1 +
          3 * (2 * ω ^ 2 * p.2.2.2.2 - p.2.2.2.2 ^ 3) * p.2.2.2.1) * v₀ ^ 2))
      (by fun_prop) fun t ht ↦ ?_
    dsimp [sdofTrigInvVec, ω, c]; rw [sdofKappa_def, sdofRhoAcc_def]; field_simp [hba, ht]; ring
  have hval : c * ((1 / 12) * ω ^ 6 * u₀ ^ 2 + (1 / 8) * ω ^ 4 * v₀ ^ 2) =
      (k ^ 3 / (6 * m ^ 2 * (kb - ka))) * u₀ ^ 2 + (k ^ 2 / (4 * m * (kb - ka))) * v₀ ^ 2 := by
    have hsq : sdofNatFreq m k ^ 2 = k / m := sdofNatFreq_sq hm hk.le
    have h4 : sdofNatFreq m k ^ 4 = (k / m) ^ 2 := by rw [← hsq]; ring
    have h6 : sdofNatFreq m k ^ 6 = (k / m) ^ 3 := by rw [← hsq]; ring
    dsimp [ω, c]; rw [h6, h4]; have hm0 : m ≠ 0 := hm.ne'; field_simp [hba, hm0]; ring
  rwa [hval] at hlim

private lemma tendsto_variance_of_endpoints {V M g₁ g₂ : ℝ → ℝ} {L₁ L₂ L : ℝ}
    (hg₁ : Tendsto g₁ atTop (𝓝 L₁)) (hg₂ : Tendsto g₂ atTop (𝓝 L₂))
    (hM : Tendsto M atTop (𝓝 0)) (hL : L₁ - L₂ - 0 = L)
    (heq : ∀ t > 0, V t = (g₁ t - g₂ t) - M t ^ 2) : Tendsto V atTop (𝓝 L) := by
  have hsq : Tendsto (fun t ↦ M t ^ 2) atTop (𝓝 0) := by simpa using hM.pow 2
  have hcomb := (hg₁.sub hg₂).sub hsq; rw [hL] at hcomb
  exact hcomb.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun t ht ↦ (heq t ht).symm)

/-- Asymptotic convergence of the SDOF displacement variance as $t \to +\infty$ ($m > 0$,
$0 < k_a < k_b$). -/
theorem tendsto_variance_sdofFreeDisp_atTop {m ka kb : ℝ} (hm : 0 < m) (hka : 0 < ka)
    (hkab : ka < kb) (u₀ v₀ : ℝ) : Tendsto (fun t ↦ variance (fun k ↦ sdofFreeDisp m u₀ v₀ t k)
      (TauCeti.Probability.uniformMeasure ka kb))
      atTop (𝓝 (sdofAsymptoticVarDisp m ka kb u₀ v₀)) := by
  have hkb : 0 < kb := hka.trans hkab; have hba : kb - ka ≠ 0 := sub_ne_zero.mpr hkab.ne'
  refine tendsto_variance_of_endpoints (tendsto_sdofKappa_mul_sdofRhoDisp_atTop hm hkb hkab u₀ v₀)
    (tendsto_sdofKappa_mul_sdofRhoDisp_atTop hm hka hkab u₀ v₀)
    (tendsto_integral_sdofFreeDisp_atTop hm hka hkab u₀ v₀) ?_
    fun t ht ↦ by rw [variance_sdofFreeDisp_uniformMeasure hm hka hkab ht u₀ v₀, mul_sub]
  rw [sdofAsymptoticVarDisp_def, Real.log_div hkb.ne' hka.ne']; field_simp [hba]; ring

/-- Asymptotic convergence of the SDOF velocity variance as $t \to +\infty$ ($m > 0$,
$0 < k_a < k_b$). -/
theorem tendsto_variance_sdofFreeVel_atTop {m ka kb : ℝ} (hm : 0 < m) (hka : 0 < ka)
    (hkab : ka < kb) (u₀ v₀ : ℝ) : Tendsto (fun t ↦ variance (fun k ↦ sdofFreeVel m u₀ v₀ t k)
      (TauCeti.Probability.uniformMeasure ka kb))
      atTop (𝓝 (sdofAsymptoticVarVel m ka kb u₀ v₀)) := by
  have hkb : 0 < kb := hka.trans hkab; have hba : kb - ka ≠ 0 := sub_ne_zero.mpr hkab.ne'
  have hm0 : m ≠ 0 := hm.ne'
  refine tendsto_variance_of_endpoints (tendsto_sdofKappa_mul_sdofRhoVel_atTop hm hkb hkab u₀ v₀)
    (tendsto_sdofKappa_mul_sdofRhoVel_atTop hm hka hkab u₀ v₀)
    (tendsto_integral_sdofFreeVel_atTop hm hka hkab u₀ v₀) ?_
    fun t ht ↦ by rw [variance_sdofFreeVel_uniformMeasure hm hka hkab ht u₀ v₀, mul_sub]
  rw [sdofAsymptoticVarVel_def]; field_simp [hba, hm0]; ring

/-- Asymptotic convergence of the SDOF acceleration variance as $t \to +\infty$ ($m > 0$,
$0 < k_a < k_b$). -/
theorem tendsto_variance_sdofFreeAcc_atTop {m ka kb : ℝ} (hm : 0 < m) (hka : 0 < ka)
    (hkab : ka < kb) (u₀ v₀ : ℝ) : Tendsto (fun t ↦ variance (fun k ↦ sdofFreeAcc m u₀ v₀ t k)
      (TauCeti.Probability.uniformMeasure ka kb))
      atTop (𝓝 (sdofAsymptoticVarAcc m ka kb u₀ v₀)) := by
  have hkb : 0 < kb := hka.trans hkab; have hba : kb - ka ≠ 0 := sub_ne_zero.mpr hkab.ne'
  have hm0 : m ≠ 0 := hm.ne'
  refine tendsto_variance_of_endpoints (tendsto_sdofKappa_mul_sdofRhoAcc_atTop hm hkb hkab u₀ v₀)
    (tendsto_sdofKappa_mul_sdofRhoAcc_atTop hm hka hkab u₀ v₀)
    (tendsto_integral_sdofFreeAcc_atTop hm hka hkab u₀ v₀) ?_
    fun t ht ↦ by rw [variance_sdofFreeAcc_uniformMeasure hm hka hkab ht u₀ v₀, mul_sub]
  rw [sdofAsymptoticVarAcc_def]; field_simp [hba, hm0]; ring

private lemma exists_variance_uniformMeasure_le_of_abs_le {ka kb B : ℝ} (hkab : ka < kb)
    {X : ℝ → ℝ → ℝ} (hmeas : ∀ t, AEMeasurable (X t) (TauCeti.Probability.uniformMeasure ka kb))
    (hbdd : ∀ t, ∀ k ∈ Ioc ka kb, |X t k| ≤ B) :
    ∃ C ≥ 0, ∀ t ≥ 0, variance (X t) (TauCeti.Probability.uniformMeasure ka kb) ≤ C := by
  have hprob : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure ka kb) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure hkab
  refine ⟨B ^ 2, sq_nonneg B, fun t _ ↦ ?_⟩
  have hae : ∀ᵐ k ∂(TauCeti.Probability.uniformMeasure ka kb), X t k ∈ Icc (-B) B :=
    TauCeti.Probability.ae_mem_Ioc_uniformMeasure.mono fun k hk ↦ abs_le.mp (hbdd t k hk)
  exact (variance_le_sq_of_bounded hae (hmeas t)).trans_eq (by ring)

/-- Uniform boundedness of the SDOF displacement variance across all $t \ge 0$
($m > 0$, $0 < k_a < k_b$). -/
theorem exists_variance_sdofFreeDisp_uniformMeasure_le {m ka kb : ℝ} (hm : 0 < m) (hka : 0 < ka)
    (hkab : ka < kb) (u₀ v₀ : ℝ) : ∃ C ≥ 0, ∀ t ≥ 0, variance (fun k ↦ sdofFreeDisp m u₀ v₀ t k)
      (TauCeti.Probability.uniformMeasure ka kb) ≤ C :=
  exists_variance_uniformMeasure_le_of_abs_le hkab
    (fun t ↦ (measurable_sdofFreeDisp m u₀ v₀ t).aemeasurable)
    (fun t _ hk ↦ abs_sdofFreeDisp_le hm hka u₀ v₀ t hk)

/-- Uniform boundedness of the SDOF velocity variance across all $t \ge 0$
($m > 0$, $0 < k_a < k_b$). -/
theorem exists_variance_sdofFreeVel_uniformMeasure_le {m ka kb : ℝ} (hm : 0 < m) (hka : 0 < ka)
    (hkab : ka < kb) (u₀ v₀ : ℝ) : ∃ C ≥ 0, ∀ t ≥ 0, variance (fun k ↦ sdofFreeVel m u₀ v₀ t k)
      (TauCeti.Probability.uniformMeasure ka kb) ≤ C :=
  exists_variance_uniformMeasure_le_of_abs_le hkab
    (fun t ↦ (continuous_sdofFreeVel m u₀ v₀ t).aemeasurable)
    (fun t _ hk ↦ abs_sdofFreeVel_le hm hka u₀ v₀ t hk)

/-- Uniform boundedness of the SDOF acceleration variance across all $t \ge 0$
($m > 0$, $0 < k_a < k_b$). -/
theorem exists_variance_sdofFreeAcc_uniformMeasure_le {m ka kb : ℝ} (hm : 0 < m) (hka : 0 < ka)
    (hkab : ka < kb) (u₀ v₀ : ℝ) : ∃ C ≥ 0, ∀ t ≥ 0, variance (fun k ↦ sdofFreeAcc m u₀ v₀ t k)
      (TauCeti.Probability.uniformMeasure ka kb) ≤ C :=
  exists_variance_uniformMeasure_le_of_abs_le hkab
    (fun t ↦ (continuous_sdofFreeAcc m u₀ v₀ t).aemeasurable)
    (fun t _ hk ↦ abs_sdofFreeAcc_le hm hka u₀ v₀ t hk)

end Papers.arxiv_2105_10544
