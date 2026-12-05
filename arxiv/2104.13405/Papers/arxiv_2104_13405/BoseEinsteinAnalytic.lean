module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Byung-Hoon Hwang, Ho Lee, Seok-Bae Yun,
   "Relativistic BGK model for massless particles in the FLRW spacetime", arXiv:2104.13405,
   https://arxiv.org/abs/2104.13405. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.RealPolylog
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Papers.arxiv_2104_13405.Defs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Bose–Einstein and Maxwell–Boltzmann Analytic Quadratures in Three-Momentum Space

This module develops the three-dimensional radial integration identities, Maxwell–Boltzmann
moments, Bose–Einstein radial quadratures and polylogarithm series (connected to `Real.polylog` and
`riemannZeta`), `c = 0` boundary identities, and strict monotonicity and range characterization of
the equilibrium ratio map `boseBeta` appearing in the Anderson–Witting relativistic BGK model for
massless particles in FLRW spacetime (`main.tex`), inside
`namespace Papers.arxiv_2104_13405`.

## Main declarations

* **Radial integration on `EuclideanSpace ℝ (Fin 3)`**:
  `integrable_radial_three`, `integral_radial_three`, `integrable_norm_mul_radial_three`,
  `integral_norm_mul_radial_three`.
* **Maxwell–Boltzmann 3D moments**:
  `integrable_pow_norm_mul_exp_neg_norm_div`, `integral_pow_norm_mul_exp_neg_norm_div`,
  `integrable_exp_neg_norm_div`, `integrable_norm_mul_exp_neg_norm_div`,
  `integral_exp_neg_norm_div`, `integral_norm_mul_exp_neg_norm_div`, `integral_exp_neg_norm`,
  `integral_norm_mul_exp_neg_norm`.
* **Bose–Einstein radial quadrature and polylogarithm series**:
  `boseExpSeries`, `boseExpSeries_eq_polylog`, `boseExpSeries_def`, `zetaSeries`,
  `zetaSeries_eq_polylog_one`, `zetaSeries_def`, `zetaSeries_eq_re_riemannZeta`,
  `boseExpSeries_zero`, `summable_zetaSeries_of_two_le`, `zetaSeries_pos`,
  `summable_boseExpSeries_term`, `boseExpSeries_pos`, `integrableOn_boseEinstein_radial`,
  `integral_boseEinstein_radial`, `boseProfile`, `boseProfile_def`, `boseProfile_apply`,
  `boseProfile_nonneg`, `boseProfile_pos`, `boseProfile_pos_of_ne_zero`, `boseDensityIntegral`,
  `boseDensityIntegral_def`, `boseEnergyIntegral`, `boseEnergyIntegral_def`,
  `integrable_boseProfile`, `integrable_norm_mul_boseProfile`, `integrable_boseProfile_zero`,
  `integrable_norm_mul_boseProfile_zero`, `boseDensityIntegral_eq_series`,
  `boseDensityIntegral_pos`, `boseEnergyIntegral_eq_series`, `boseEnergyIntegral_pos`,
  `boseDensityIntegral_zero`, `boseDensityIntegral_zero_eq_riemannZeta`,
  `boseEnergyIntegral_zero`, `boseEnergyIntegral_zero_eq_riemannZeta`, `integral_boseProfile`,
  `integral_norm_mul_boseProfile`, `integral_boseProfile_zero`,
  `integral_norm_mul_boseProfile_zero`.
* **Equilibrium ratio `boseBeta` and parameter bijection**:
  `boseBeta`, `boseBeta_def`, `aperyRatioBound`, `aperyRatioBound_def`,
  `aperyRatioBound_eq_riemannZeta`, `aperyRatioBound_pos`, `boseBeta_eq_series`, `boseBeta_zero`,
  `boseBeta_pos`, `hasDerivAt_boseExpSeries`, `boseExpSeries_three_sq_le`, `hasDerivAt_boseBeta`,
  `deriv_boseBeta_neg`, `strictAntiOn_boseBeta`, `strictAntiOn_boseBeta_Ici`,
  `continuousOn_boseBeta`, `continuousOn_boseBeta_Ici`, `tendsto_boseExpSeries_nhdsGT_zero`,
  `tendsto_boseBeta_nhdsGT_zero`, `tendsto_boseBeta_atTop`, `boseBeta_mem_Ioo`,
  `image_boseBeta_Ioi`, `image_boseBeta_Ici`, `existsUnique_boseBeta_eq`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2104.13405`):

* Lines 234–235, 429–430: Maxwell–Boltzmann 3D moments
  (`integral_exp_neg_norm_div`, `integral_norm_mul_exp_neg_norm_div`, `integral_exp_neg_norm`,
  `integral_norm_mul_exp_neg_norm`).
* `` (lines 288–291): scaling laws for the 3D Bose–Einstein integrals
  (`integral_boseProfile`, `integral_norm_mul_boseProfile`).
* `` (lines 298–305): radial Bose–Einstein quadrature and series
  (`integrableOn_boseEinstein_radial`, `integral_boseEinstein_radial`,
  `boseDensityIntegral_eq_series`, `boseEnergyIntegral_eq_series`).
* ``, `` (lines 251, 271, 302–333): `boseBeta`,
  `aperyRatioBound`, `aperyRatioBound_eq_riemannZeta`, `boseBeta_zero`, `hasDerivAt_boseBeta`,
  `deriv_boseBeta_neg`, `strictAntiOn_boseBeta`, `strictAntiOn_boseBeta_Ici`,
  `tendsto_boseBeta_nhdsGT_zero`, `tendsto_boseBeta_atTop`, `image_boseBeta_Ioi`,
  `existsUnique_boseBeta_eq`.

## Formalization Notes

* In the proof of Lemma `form of J(F) 2` (``), the scaling exponents on $\gamma$
  in the rescaled moment identities are printed as $\gamma^3$ and $\gamma^4$ rather than
  $\gamma^{-3}$ and $\gamma^{-4}$; the formalization proves the exact rescaling factors
  $\gamma^{-3}$ and $\gamma^{-4}$ (`integral_boseProfile`, `integral_norm_mul_boseProfile`,
  `integral_boseProfile_zero`, `integral_norm_mul_boseProfile_zero`), consistent with
  ``.
-/

public section

namespace Papers.arxiv_2104_13405

open Filter MeasureTheory Set
open scoped Topology

/-! ### Radial Integration on `EuclideanSpace ℝ (Fin 3)` -/

/-- A radial function `v ↦ g ‖v‖` on `EuclideanSpace ℝ (Fin 3)` is integrable if and only if
`r ↦ r ^ 2 * g r` is integrable on `(0, ∞)`. -/
theorem integrable_radial_three (g : ℝ → ℝ) :
    MeasureTheory.Integrable (fun v : EuclideanSpace ℝ (Fin 3) ↦ g ‖v‖) ↔
      MeasureTheory.IntegrableOn (fun r : ℝ ↦ r ^ 2 * g r) (Set.Ioi 0) := by
  have h := MeasureTheory.integrable_fun_norm_addHaar
    (μ := (volume : Measure (EuclideanSpace ℝ (Fin 3)))) (f := g)
  simpa [finrank_euclideanSpace_fin, smul_eq_mul] using h

/-- Spherical-coordinate integration on `EuclideanSpace ℝ (Fin 3)` for a radial function
`v ↦ g ‖v‖`: `∫ v, g ‖v‖ = 4 * π * ∫ r in (0, ∞), r ^ 2 * g r`. -/
theorem integral_radial_three (g : ℝ → ℝ) :
    (∫ v : EuclideanSpace ℝ (Fin 3), g ‖v‖) =
      4 * Real.pi * ∫ r in Set.Ioi (0 : ℝ), r ^ 2 * g r := by
  have h := MeasureTheory.integral_fun_norm_addHaar
    (μ := (volume : Measure (EuclideanSpace ℝ (Fin 3)))) g
  have hvol : (volume : Measure (EuclideanSpace ℝ (Fin 3))).real (Metric.ball 0 1) =
      Real.pi * 4 / 3 := by
    rw [MeasureTheory.measureReal_def, EuclideanSpace.volume_ball_fin_three, ENNReal.ofReal_one,
      one_pow, one_mul, ENNReal.toReal_ofReal (by positivity)]
  rw [finrank_euclideanSpace_fin, hvol] at h
  simp only [Nat.reduceSub, nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul] at h
  rw [h]
  ring

/-- A norm-weighted radial function `v ↦ ‖v‖ * g ‖v‖` on `EuclideanSpace ℝ (Fin 3)` is
integrable if and only if `r ↦ r ^ 3 * g r` is integrable on `(0, ∞)`. -/
theorem integrable_norm_mul_radial_three (g : ℝ → ℝ) :
    MeasureTheory.Integrable (fun v : EuclideanSpace ℝ (Fin 3) ↦ ‖v‖ * g ‖v‖) ↔
      MeasureTheory.IntegrableOn (fun r : ℝ ↦ r ^ 3 * g r) (Set.Ioi 0) := by
  simpa [pow_succ, mul_assoc] using integrable_radial_three (fun r ↦ r * g r)

/-- Spherical-coordinate integration on `EuclideanSpace ℝ (Fin 3)` for a norm-weighted radial
function `v ↦ ‖v‖ * g ‖v‖`: `∫ v, ‖v‖ * g ‖v‖ = 4 * π * ∫ r in (0, ∞), r ^ 3 * g r`. -/
theorem integral_norm_mul_radial_three (g : ℝ → ℝ) :
    (∫ v : EuclideanSpace ℝ (Fin 3), ‖v‖ * g ‖v‖) =
      4 * Real.pi * ∫ r in Set.Ioi (0 : ℝ), r ^ 3 * g r := by
  simpa [pow_succ, mul_assoc] using integral_radial_three (fun r ↦ r * g r)

/-! ### Maxwell–Boltzmann 3D Moments -/

/-- For every `k : ℕ` and `0 < T`, the radial power-exponential `v ↦ ‖v‖ ^ k * exp (- ‖v‖ / T)`
is integrable on `EuclideanSpace ℝ (Fin 3)`. -/
theorem integrable_pow_norm_mul_exp_neg_norm_div (k : ℕ) {T : ℝ} (hT : 0 < T) :
    MeasureTheory.Integrable
      (fun v : EuclideanSpace ℝ (Fin 3) ↦ ‖v‖ ^ k * Real.exp (- ‖v‖ / T)) := by
  rw [integrable_radial_three (fun r ↦ r ^ k * Real.exp (-r / T))]
  refine (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi
    (by positivity : (0 : ℝ) < ((k + 3 : ℕ) : ℝ)) (inv_pos.mpr hT)).congr_fun
    (fun r _ ↦ ?_) measurableSet_Ioi
  dsimp only
  have hpow : r ^ (((k + 3 : ℕ) : ℝ) - 1) = r ^ (k + 2) := by
    rw [show (((k + 3 : ℕ) : ℝ) - 1) = ((k + 2 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
  rw [hpow, pow_add, neg_div, div_eq_mul_inv, mul_comm r T⁻¹]
  ring_nf

/-- General 3D Maxwell–Boltzmann moment identity: for every `k : ℕ` and `0 < T`,
`∫ v : EuclideanSpace ℝ (Fin 3), ‖v‖ ^ k * exp (- ‖v‖ / T) = 4 * π * (k + 2)! * T ^ (k + 3)`. -/
theorem integral_pow_norm_mul_exp_neg_norm_div (k : ℕ) {T : ℝ} (hT : 0 < T) :
    (∫ v : EuclideanSpace ℝ (Fin 3), ‖v‖ ^ k * Real.exp (- ‖v‖ / T)) =
      4 * Real.pi * ((k + 2).factorial : ℝ) * T ^ (k + 3) := by
  rw [integral_radial_three (fun r ↦ r ^ k * Real.exp (-r / T))]
  have hcongr : Set.EqOn (fun r : ℝ ↦ r ^ 2 * (r ^ k * Real.exp (-r / T)))
      (fun r : ℝ ↦ r ^ (((k + 3 : ℕ) : ℝ) - 1) * Real.exp (-(T⁻¹ * r))) (Set.Ioi 0) := by
    intro r _
    dsimp only
    have hpow : r ^ (((k + 3 : ℕ) : ℝ) - 1) = r ^ (k + 2) := by
      rw [show (((k + 3 : ℕ) : ℝ) - 1) = ((k + 2 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
    rw [hpow, pow_add, neg_div, div_eq_mul_inv, mul_comm r T⁻¹]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
    Real.integral_rpow_mul_exp_neg_mul_Ioi (by positivity : (0 : ℝ) < ((k + 3 : ℕ) : ℝ))
      (inv_pos.mpr hT),
    show ((k + 3 : ℕ) : ℝ) = ((k + 2 : ℕ) : ℝ) + 1 by push_cast; ring,
    Real.Gamma_nat_eq_factorial, ← show ((k + 3 : ℕ) : ℝ) = ((k + 2 : ℕ) : ℝ) + 1 by
      push_cast; ring,
    one_div, inv_inv, Real.rpow_natCast]
  ring

/-- For `0 < T`, `v ↦ exp (- ‖v‖ / T)` is integrable on `EuclideanSpace ℝ (Fin 3)`. -/
theorem integrable_exp_neg_norm_div {T : ℝ} (hT : 0 < T) :
    MeasureTheory.Integrable (fun v : EuclideanSpace ℝ (Fin 3) ↦ Real.exp (- ‖v‖ / T)) := by
  simpa using integrable_pow_norm_mul_exp_neg_norm_div 0 hT

/-- For `0 < T`, `v ↦ ‖v‖ * exp (- ‖v‖ / T)` is integrable on `EuclideanSpace ℝ (Fin 3)`. -/
theorem integrable_norm_mul_exp_neg_norm_div {T : ℝ} (hT : 0 < T) :
    MeasureTheory.Integrable
      (fun v : EuclideanSpace ℝ (Fin 3) ↦ ‖v‖ * Real.exp (- ‖v‖ / T)) := by
  simpa using integrable_pow_norm_mul_exp_neg_norm_div 1 hT

/-- Zeroth Maxwell–Boltzmann 3D moment: `∫ v, exp (- ‖v‖ / T) = 8 * π * T ^ 3` for `0 < T`. -/
theorem integral_exp_neg_norm_div {T : ℝ} (hT : 0 < T) :
    (∫ v : EuclideanSpace ℝ (Fin 3), Real.exp (- ‖v‖ / T)) = 8 * Real.pi * T ^ 3 := by
  have h := integral_pow_norm_mul_exp_neg_norm_div 0 hT
  norm_num [Nat.factorial] at h
  linarith [h]

/-- First Maxwell–Boltzmann 3D moment:
`∫ v, ‖v‖ * exp (- ‖v‖ / T) = 24 * π * T ^ 4` for `0 < T`. -/
theorem integral_norm_mul_exp_neg_norm_div {T : ℝ} (hT : 0 < T) :
    (∫ v : EuclideanSpace ℝ (Fin 3), ‖v‖ * Real.exp (- ‖v‖ / T)) = 24 * Real.pi * T ^ 4 := by
  have h := integral_pow_norm_mul_exp_neg_norm_div 1 hT
  norm_num [Nat.factorial] at h
  linarith [h]

/-- Normalized zeroth Maxwell–Boltzmann 3D moment: `∫ v, exp (- ‖v‖) = 8 * π`. -/
@[simp]
theorem integral_exp_neg_norm :
    (∫ v : EuclideanSpace ℝ (Fin 3), Real.exp (- ‖v‖)) = 8 * Real.pi := by
  simpa using integral_exp_neg_norm_div zero_lt_one

/-- Normalized first Maxwell–Boltzmann 3D moment: `∫ v, ‖v‖ * exp (- ‖v‖) = 24 * π`. -/
@[simp]
theorem integral_norm_mul_exp_neg_norm :
    (∫ v : EuclideanSpace ℝ (Fin 3), ‖v‖ * Real.exp (- ‖v‖)) = 24 * Real.pi := by
  simpa using integral_norm_mul_exp_neg_norm_div zero_lt_one

/-! ### Bose–Einstein Radial Quadrature and Polylogarithm Series -/

/-- The Bose–Einstein exponential Dirichlet series `∑_{k=1}^∞ e^{-c k} / k^n`, defined via the
canonical real polylogarithm as `Real.polylog n (Real.exp (-c))`. -/
noncomputable def boseExpSeries (n : ℕ) (c : ℝ) : ℝ :=
  Real.polylog (n : ℝ) (Real.exp (-c))

/-- Polylogarithm representation of `boseExpSeries`. -/
theorem boseExpSeries_eq_polylog (n : ℕ) (c : ℝ) :
    boseExpSeries n c = Real.polylog (n : ℝ) (Real.exp (-c)) := by rfl

/-- Series expansion of `boseExpSeries`. -/
theorem boseExpSeries_def (n : ℕ) (c : ℝ) :
    boseExpSeries n c = ∑' k : ℕ, Real.exp (-c * (k + 1 : ℝ)) / ((k + 1 : ℝ) ^ n) := by
  rw [boseExpSeries_eq_polylog, Real.polylog_def]
  refine tsum_congr fun k ↦ ?_
  rw [← Real.exp_nat_mul, Real.rpow_natCast]
  congr 2
  push_cast
  ring

/-- The integer zeta series `ζ(n) = ∑_{k=1}^∞ k^{-n}` for `n : ℕ` (totalized to `0` for
`n ≤ 1`), defined via `Real.polylog n 1`. -/
noncomputable def zetaSeries (n : ℕ) : ℝ :=
  Real.polylog (n : ℝ) 1

/-- Polylogarithm representation of `zetaSeries`. -/
theorem zetaSeries_eq_polylog_one (n : ℕ) :
    zetaSeries n = Real.polylog (n : ℝ) 1 := by rfl

/-- Series expansion of `zetaSeries`. -/
theorem zetaSeries_def (n : ℕ) :
    zetaSeries n = ∑' k : ℕ, 1 / ((k + 1 : ℝ) ^ n) := by
  rw [zetaSeries_eq_polylog_one, Real.polylog_def]
  refine tsum_congr fun k ↦ ?_
  rw [one_pow, Real.rpow_natCast]

/-- For `2 ≤ n`, `zetaSeries n` equals the real part of `riemannZeta n`. -/
theorem zetaSeries_eq_re_riemannZeta {n : ℕ} (hn : 2 ≤ n) :
    zetaSeries n = (riemannZeta (n : ℂ)).re := by
  rw [zetaSeries_eq_polylog_one]
  have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  simpa using Real.polylog_one_right_eq_re_riemannZeta hn1

/-- At `c = 0`, `boseExpSeries n 0` equals `zetaSeries n`. -/
@[simp, grind =]
theorem boseExpSeries_zero (n : ℕ) : boseExpSeries n 0 = zetaSeries n := by
  rw [boseExpSeries_eq_polylog, zetaSeries_eq_polylog_one, neg_zero, Real.exp_zero]

/-- For `2 ≤ n`, the zeta series `∑' k, 1 / (k + 1) ^ n` is summable. -/
theorem summable_zetaSeries_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    Summable fun k : ℕ ↦ 1 / ((k + 1 : ℝ) ^ n) := by
  have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  simpa [one_pow, Real.rpow_natCast] using (Real.summable_polylog_term_one_iff (n : ℝ)).2 hn1

/-- For `2 ≤ n`, `zetaSeries n` is strictly positive. -/
theorem zetaSeries_pos {n : ℕ} (hn : 2 ≤ n) : 0 < zetaSeries n := by
  rw [zetaSeries_def]
  exact (summable_zetaSeries_of_two_le hn).tsum_pos (fun k ↦ by positivity) 0 (by positivity)

/-- For every `n : ℕ` and `0 < c`, the terms of `boseExpSeries n c` are summable. -/
theorem summable_boseExpSeries_term (n : ℕ) {c : ℝ} (hc : 0 < c) :
    Summable fun k : ℕ ↦ Real.exp (-c * (k + 1 : ℝ)) / ((k + 1 : ℝ) ^ n) := by
  have hz_abs : |Real.exp (-c)| < 1 := by
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_lt_one_iff.2 (neg_neg_iff_pos.2 hc)
  refine (Real.summable_polylog_term (n : ℝ) hz_abs).congr fun k ↦ ?_
  rw [← Real.exp_nat_mul, Real.rpow_natCast]
  congr 2
  push_cast
  ring

/-- For every `n : ℕ` and `0 < c`, `boseExpSeries n c` is strictly positive. -/
theorem boseExpSeries_pos (n : ℕ) {c : ℝ} (hc : 0 < c) : 0 < boseExpSeries n c := by
  rw [boseExpSeries_eq_polylog]
  exact Real.polylog_pos (n : ℝ) ⟨Real.exp_pos _, Real.exp_lt_one_iff.2 (neg_neg_iff_pos.2 hc)⟩

/-- For every `n : ℕ` and `0 < z < 1`, the Bose–Einstein radial integrand
`r ↦ r ^ n / (exp r / z - 1)` is integrable on `(0, ∞)`. -/
theorem integrableOn_boseEinstein_radial (n : ℕ) {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) :
    MeasureTheory.IntegrableOn (fun r : ℝ ↦ r ^ n / (Real.exp r / z - 1)) (Set.Ioi 0) := by
  refine (Real.integrableOn_boseEinsteinPolylogKernel (by positivity : (0 : ℝ) < (n + 1 : ℝ))
    ⟨hz0, hz1⟩).congr_fun (fun r _ ↦ ?_) measurableSet_Ioi
  dsimp only
  rw [add_sub_cancel_right, Real.rpow_natCast]

/-- Radial Bose–Einstein quadrature identity: for `n : ℕ` and `0 < z < 1`,
`∫ r in (0, ∞), r ^ n / (exp r / z - 1) = n! * ∑' k, z ^ (k + 1) / (k + 1) ^ (n + 1)`. -/
theorem integral_boseEinstein_radial (n : ℕ) {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) :
    (∫ r in Set.Ioi (0 : ℝ), r ^ n / (Real.exp r / z - 1)) =
      (n.factorial : ℝ) * ∑' k : ℕ, z ^ (k + 1) / ((k + 1 : ℝ) ^ (n + 1)) := by
  have hpoly := Real.polylog_eq_inv_Gamma_mul_setIntegral_Ioi
    (by positivity : (0 : ℝ) < ((n : ℝ) + 1)) ⟨hz0, hz1⟩
  have hΓ : Real.Gamma ((n : ℝ) + 1) = (n.factorial : ℝ) := Real.Gamma_nat_eq_factorial n
  have hΓ_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n)
  rw [hΓ] at hpoly
  have hint : (∫ t in Set.Ioi (0 : ℝ), t ^ ((n : ℝ) + 1 - 1) / (Real.exp t / z - 1)) =
      (n.factorial : ℝ) * Real.polylog ((n : ℝ) + 1) z := by
    calc
      (∫ t in Set.Ioi (0 : ℝ), t ^ ((n : ℝ) + 1 - 1) / (Real.exp t / z - 1))
          = (n.factorial : ℝ) * ((n.factorial : ℝ)⁻¹ *
              ∫ t in Set.Ioi (0 : ℝ), t ^ ((n : ℝ) + 1 - 1) / (Real.exp t / z - 1)) := by
            rw [mul_inv_cancel_left₀ hΓ_ne]
      _ = (n.factorial : ℝ) * Real.polylog ((n : ℝ) + 1) z := by rw [← hpoly]
  have hcongr : Set.EqOn (fun r : ℝ ↦ r ^ n / (Real.exp r / z - 1))
      (fun t : ℝ ↦ t ^ ((n : ℝ) + 1 - 1) / (Real.exp t / z - 1)) (Set.Ioi 0) := fun r _ ↦ by
    dsimp only
    rw [add_sub_cancel_right, Real.rpow_natCast]
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, hint, Real.polylog_def]
  congr 1
  refine tsum_congr fun k ↦ ?_
  rw [← show ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 by push_cast; ring, Real.rpow_natCast]

private lemma integral_boseEinsteinZetaKernel {s : ℝ} (hs : 1 < s) :
    (∫ t in Set.Ioi (0 : ℝ), t ^ (s - 1) / (Real.exp t - 1)) =
      Real.Gamma s * Real.polylog s 1 := by
  have hs0 : 0 < s := zero_lt_one.trans hs
  have hdom : MeasureTheory.IntegrableOn (fun t : ℝ ↦ t ^ (s - 1) / (Real.exp t - 1)) (Set.Ioi 0) :=
    (Real.integrableOn_boseEinsteinZetaKernel_iff hs0).2 hs
  let F : ℝ → ℝ → ℝ := fun z t ↦ t ^ (s - 1) / (Real.exp t / z - 1)
  have hF_meas : ∀ᶠ z in nhdsWithin (1 : ℝ) (Set.Iio 1),
      AEStronglyMeasurable (F z) (volume.restrict (Set.Ioi 0)) := by
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with z hz
    exact (Real.integrableOn_boseEinsteinPolylogKernel hs0 hz).aestronglyMeasurable
  have hF_bound : ∀ᶠ z in nhdsWithin (1 : ℝ) (Set.Iio 1), ∀ᵐ t ∂volume.restrict (Set.Ioi 0),
      ‖F z t‖ ≤ t ^ (s - 1) / (Real.exp t - 1) := by
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with z hz
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    have hexp_gt : 1 < Real.exp t := Real.one_lt_exp_iff.2 ht
    have hden1 : 0 < Real.exp t - 1 := sub_pos.2 hexp_gt
    have hexp_le : Real.exp t ≤ Real.exp t / z := le_div_self (Real.exp_pos t).le hz.1 hz.2.le
    have hden_le : Real.exp t - 1 ≤ Real.exp t / z - 1 := sub_le_sub_right hexp_le 1
    have hden_pos : 0 < Real.exp t / z - 1 := lt_of_lt_of_le hden1 hden_le
    have hnum_nn : 0 ≤ t ^ (s - 1) := Real.rpow_nonneg ht.le _
    dsimp only [F]
    rw [Real.norm_of_nonneg (div_nonneg hnum_nn hden_pos.le)]
    exact div_le_div_of_nonneg_left hnum_nn hden1 hden_le
  have hF_lim : ∀ᵐ t ∂volume.restrict (Set.Ioi 0),
      Filter.Tendsto (fun z ↦ F z t) (nhdsWithin (1 : ℝ) (Set.Iio 1))
        (𝓝 (t ^ (s - 1) / (Real.exp t - 1))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    have hden_ne : Real.exp t - 1 ≠ 0 := (sub_pos.2 (Real.one_lt_exp_iff.2 ht)).ne'
    have hcont : ContinuousAt (fun z : ℝ ↦ t ^ (s - 1) / (Real.exp t / z - 1)) 1 := by
      refine ContinuousAt.div continuousAt_const
        ((continuousAt_const.div continuousAt_id one_ne_zero).sub continuousAt_const) ?_
      simpa using hden_ne
    simpa [F] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hint_lim : Filter.Tendsto (fun z : ℝ ↦ ∫ t in Set.Ioi (0 : ℝ), F z t)
      (nhdsWithin (1 : ℝ) (Set.Iio 1))
      (𝓝 (∫ t in Set.Ioi (0 : ℝ), t ^ (s - 1) / (Real.exp t - 1))) :=
    MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (fun t ↦ t ^ (s - 1) / (Real.exp t - 1)) hF_meas hF_bound hdom hF_lim
  have hrhs_lim : Filter.Tendsto (fun z : ℝ ↦ ∫ t in Set.Ioi (0 : ℝ), F z t)
      (nhdsWithin (1 : ℝ) (Set.Iio 1)) (𝓝 (Real.Gamma s * Real.polylog s 1)) := by
    have heq : (fun z : ℝ ↦ Real.Gamma s * Real.polylog s z) =ᶠ[nhdsWithin (1 : ℝ) (Set.Iio 1)]
        fun z : ℝ ↦ ∫ t in Set.Ioi (0 : ℝ), F z t := by
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with z hz
      have hpoly := Real.polylog_eq_inv_Gamma_mul_setIntegral_Ioi hs0 hz
      have hΓ_ne : Real.Gamma s ≠ 0 := (Real.Gamma_pos_of_pos hs0).ne'
      calc
        Real.Gamma s * Real.polylog s z
            = Real.Gamma s * ((Real.Gamma s)⁻¹ * ∫ t in Set.Ioi (0 : ℝ), F z t) := by rw [hpoly]
        _ = ∫ t in Set.Ioi (0 : ℝ), F z t := by rw [mul_inv_cancel_left₀ hΓ_ne]
    refine Filter.Tendsto.congr' heq ?_
    rw [Real.polylog_one_right_eq_re_riemannZeta hs]
    exact (Real.tendsto_polylog_nhdsLT_one_of_one_lt hs).const_mul (Real.Gamma s)
  exact tendsto_nhds_unique hint_lim hrhs_lim

/-- The 3D Bose–Einstein equilibrium distribution profile `v ↦ 1 / (exp (c + γ * ‖v‖) - 1)`. -/
noncomputable def boseProfile (c γ : ℝ) (v : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  1 / (Real.exp (c + γ * ‖v‖) - 1)

/-- Function-level definitional unfolding of `boseProfile`. -/
theorem boseProfile_def (c γ : ℝ) :
    boseProfile c γ = fun v : EuclideanSpace ℝ (Fin 3) ↦ 1 / (Real.exp (c + γ * ‖v‖) - 1) := by
  rfl

/-- Pointwise evaluation of `boseProfile`. -/
@[simp, grind =]
theorem boseProfile_apply (c γ : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    boseProfile c γ v = 1 / (Real.exp (c + γ * ‖v‖) - 1) := by rfl

/-- Nonnegativity of `boseProfile c γ` when `0 ≤ c` and `0 ≤ γ`. -/
theorem boseProfile_nonneg {c γ : ℝ} (hc : 0 ≤ c) (hγ : 0 ≤ γ)
    (v : EuclideanSpace ℝ (Fin 3)) : 0 ≤ boseProfile c γ v := by
  rw [boseProfile_apply]
  have hge : 1 ≤ Real.exp (c + γ * ‖v‖) := Real.one_le_exp (by positivity)
  exact div_nonneg zero_le_one (sub_nonneg.2 hge)

/-- Strict positivity of `boseProfile c γ v` for `0 < c` and `0 ≤ γ`. -/
theorem boseProfile_pos {c γ : ℝ} (hc : 0 < c) (hγ : 0 ≤ γ)
    (v : EuclideanSpace ℝ (Fin 3)) : 0 < boseProfile c γ v := by
  rw [boseProfile_apply]
  have hgt : 1 < Real.exp (c + γ * ‖v‖) :=
    Real.one_lt_exp_iff.2 (add_pos_of_pos_of_nonneg hc (mul_nonneg hγ (norm_nonneg v)))
  exact div_pos zero_lt_one (sub_pos.2 hgt)

/-- Strict positivity of `boseProfile c γ v` away from `v = 0` when `0 ≤ c` and `0 < γ`. -/
theorem boseProfile_pos_of_ne_zero {c γ : ℝ} (hc : 0 ≤ c) (hγ : 0 < γ)
    {v : EuclideanSpace ℝ (Fin 3)} (hv : v ≠ 0) : 0 < boseProfile c γ v := by
  rw [boseProfile_apply]
  have hgt : 1 < Real.exp (c + γ * ‖v‖) :=
    Real.one_lt_exp_iff.2 (add_pos_of_nonneg_of_pos hc (mul_pos hγ (norm_pos_iff.2 hv)))
  exact div_pos zero_lt_one (sub_pos.2 hgt)

/-- The unit-scale 3D Bose–Einstein particle density integral
`∫ v, 1 / (exp (c + ‖v‖) - 1)`. -/
noncomputable def boseDensityIntegral (c : ℝ) : ℝ :=
  ∫ v : EuclideanSpace ℝ (Fin 3), 1 / (Real.exp (c + ‖v‖) - 1)

/-- Definitional unfolding of `boseDensityIntegral`. -/
theorem boseDensityIntegral_def (c : ℝ) :
    boseDensityIntegral c = ∫ v : EuclideanSpace ℝ (Fin 3), 1 / (Real.exp (c + ‖v‖) - 1) := by
  rfl

/-- The unit-scale 3D Bose–Einstein energy integral
`∫ v, ‖v‖ / (exp (c + ‖v‖) - 1)`. -/
noncomputable def boseEnergyIntegral (c : ℝ) : ℝ :=
  ∫ v : EuclideanSpace ℝ (Fin 3), ‖v‖ / (Real.exp (c + ‖v‖) - 1)

/-- Definitional unfolding of `boseEnergyIntegral`. -/
theorem boseEnergyIntegral_def (c : ℝ) :
    boseEnergyIntegral c = ∫ v : EuclideanSpace ℝ (Fin 3), ‖v‖ / (Real.exp (c + ‖v‖) - 1) := by
  rfl

private lemma exp_div_exp_neg_sub_one (c r : ℝ) :
    Real.exp r / Real.exp (-c) - 1 = Real.exp (c + r) - 1 := by
  rw [Real.exp_neg, div_inv_eq_mul, mul_comm, ← Real.exp_add]

private lemma integrable_boseProfile_one {c : ℝ} (hc : 0 < c) :
    MeasureTheory.Integrable (boseProfile c 1) := by
  have hz0 : 0 < Real.exp (-c) := Real.exp_pos (-c)
  have hz1 : Real.exp (-c) < 1 := Real.exp_lt_one_iff.2 (neg_neg_iff_pos.2 hc)
  have hcongr : boseProfile c 1 = fun v : EuclideanSpace ℝ (Fin 3) ↦
      1 / (Real.exp (c + ‖v‖) - 1) := by
    ext v; simp
  rw [hcongr, integrable_radial_three (fun r ↦ 1 / (Real.exp (c + r) - 1))]
  refine (integrableOn_boseEinstein_radial 2 hz0 hz1).congr_fun
    (fun r _ ↦ ?_) measurableSet_Ioi
  dsimp only
  rw [exp_div_exp_neg_sub_one, mul_one_div]

private lemma integrable_norm_mul_boseProfile_one {c : ℝ} (hc : 0 < c) :
    MeasureTheory.Integrable
      (fun v : EuclideanSpace ℝ (Fin 3) ↦ ‖v‖ * boseProfile c 1 v) := by
  have hz0 : 0 < Real.exp (-c) := Real.exp_pos (-c)
  have hz1 : Real.exp (-c) < 1 := Real.exp_lt_one_iff.2 (neg_neg_iff_pos.2 hc)
  have hcongr : (fun v : EuclideanSpace ℝ (Fin 3) ↦ ‖v‖ * boseProfile c 1 v) =
      fun v : EuclideanSpace ℝ (Fin 3) ↦ ‖v‖ * (1 / (Real.exp (c + ‖v‖) - 1)) := by
    ext v; simp
  rw [hcongr, integrable_norm_mul_radial_three (fun r ↦ 1 / (Real.exp (c + r) - 1))]
  refine (integrableOn_boseEinstein_radial 3 hz0 hz1).congr_fun
    (fun r _ ↦ ?_) measurableSet_Ioi
  dsimp only
  rw [exp_div_exp_neg_sub_one, mul_one_div]

/-- For `0 < c` and `0 < γ`, `boseProfile c γ` is integrable on `EuclideanSpace ℝ (Fin 3)`. -/
theorem integrable_boseProfile {c γ : ℝ} (hc : 0 < c) (hγ : 0 < γ) :
    MeasureTheory.Integrable (boseProfile c γ) := by
  have hcomp : boseProfile c γ = fun v : EuclideanSpace ℝ (Fin 3) ↦ boseProfile c 1 (γ • v) := by
    ext v
    simp [norm_smul, Real.norm_of_nonneg hγ.le]
  rw [hcomp]
  exact (integrable_boseProfile_one hc).comp_smul hγ.ne'

/-- For `0 < c` and `0 < γ`, `v ↦ ‖v‖ * boseProfile c γ v` is integrable on
`EuclideanSpace ℝ (Fin 3)`. -/
theorem integrable_norm_mul_boseProfile {c γ : ℝ} (hc : 0 < c) (hγ : 0 < γ) :
    MeasureTheory.Integrable
      (fun v : EuclideanSpace ℝ (Fin 3) ↦ ‖v‖ * boseProfile c γ v) := by
  have hcomp : (fun v : EuclideanSpace ℝ (Fin 3) ↦ ‖v‖ * boseProfile c γ v) =
      fun v : EuclideanSpace ℝ (Fin 3) ↦ γ⁻¹ * (‖γ • v‖ * boseProfile c 1 (γ • v)) := by
    ext v
    simp only [boseProfile_apply, norm_smul, Real.norm_of_nonneg hγ.le, one_mul, one_div]
    field_simp [hγ.ne']
  rw [hcomp]
  exact ((integrable_norm_mul_boseProfile_one hc).comp_smul hγ.ne').const_mul γ⁻¹

/-- At the critical fugacity boundary `c = 0`, `boseProfile 0 γ` is integrable on
`EuclideanSpace ℝ (Fin 3)` for every `0 < γ`. -/
theorem integrable_boseProfile_zero {γ : ℝ} (hγ : 0 < γ) :
    MeasureTheory.Integrable (boseProfile 0 γ) := by
  have h1 : MeasureTheory.Integrable (boseProfile 0 1) := by
    have hcongr : boseProfile 0 1 = fun v : EuclideanSpace ℝ (Fin 3) ↦
        1 / (Real.exp ‖v‖ - 1) := by
      ext v; simp
    rw [hcongr, integrable_radial_three (fun r ↦ 1 / (Real.exp r - 1))]
    refine ((Real.integrableOn_boseEinsteinZetaKernel_iff (by norm_num : (0 : ℝ) < 3)).2
      (by norm_num)).congr_fun (fun r _ ↦ ?_) measurableSet_Ioi
    dsimp only
    rw [show (3 : ℝ) - 1 = (2 : ℕ) by norm_num, Real.rpow_natCast, mul_one_div]
  have hcomp : boseProfile 0 γ = fun v : EuclideanSpace ℝ (Fin 3) ↦ boseProfile 0 1 (γ • v) := by
    ext v
    simp [norm_smul, Real.norm_of_nonneg hγ.le]
  rw [hcomp]
  exact h1.comp_smul hγ.ne'

/-- At the critical fugacity boundary `c = 0`, `v ↦ ‖v‖ * boseProfile 0 γ v` is integrable on
`EuclideanSpace ℝ (Fin 3)` for every `0 < γ`. -/
theorem integrable_norm_mul_boseProfile_zero {γ : ℝ} (hγ : 0 < γ) :
    MeasureTheory.Integrable
      (fun v : EuclideanSpace ℝ (Fin 3) ↦ ‖v‖ * boseProfile 0 γ v) := by
  have h1 : MeasureTheory.Integrable
      (fun v : EuclideanSpace ℝ (Fin 3) ↦ ‖v‖ * boseProfile 0 1 v) := by
    have hcongr : (fun v : EuclideanSpace ℝ (Fin 3) ↦ ‖v‖ * boseProfile 0 1 v) =
        fun v : EuclideanSpace ℝ (Fin 3) ↦ ‖v‖ * (1 / (Real.exp ‖v‖ - 1)) := by
      ext v; simp
    rw [hcongr, integrable_norm_mul_radial_three (fun r ↦ 1 / (Real.exp r - 1))]
    refine ((Real.integrableOn_boseEinsteinZetaKernel_iff (by norm_num : (0 : ℝ) < 4)).2
      (by norm_num)).congr_fun (fun r _ ↦ ?_) measurableSet_Ioi
    dsimp only
    rw [show (4 : ℝ) - 1 = (3 : ℕ) by norm_num, Real.rpow_natCast, mul_one_div]
  have hcomp : (fun v : EuclideanSpace ℝ (Fin 3) ↦ ‖v‖ * boseProfile 0 γ v) =
      fun v : EuclideanSpace ℝ (Fin 3) ↦ γ⁻¹ * (‖γ • v‖ * boseProfile 0 1 (γ • v)) := by
    ext v
    simp only [boseProfile_apply, norm_smul, Real.norm_of_nonneg hγ.le, one_mul, one_div]
    field_simp [hγ.ne']
  rw [hcomp]
  exact (h1.comp_smul hγ.ne').const_mul γ⁻¹

private lemma integral_rpow_boseProfile_radial (k : ℕ) {c γ : ℝ} (hc : 0 ≤ c) (hγ : 0 < γ)
    (hck : 0 < c ∨ 1 ≤ k) :
    ∫ r in Set.Ioi (0 : ℝ), r ^ k / (Real.exp (c + γ * r) - 1) =
      γ⁻¹ ^ (k + 1) * (k.factorial : ℝ) * boseExpSeries (k + 1) c := by
  have hchange := MeasureTheory.integral_comp_mul_left_Ioi
    (fun r : ℝ ↦ r ^ k / (Real.exp (c + r) - 1)) 0 hγ
  simp only [mul_zero, smul_eq_mul, mul_pow] at hchange
  have hcongr_l : Set.EqOn (fun r : ℝ ↦ γ ^ k * r ^ k / (Real.exp (c + γ * r) - 1))
      (fun r : ℝ ↦ γ ^ k * (r ^ k / (Real.exp (c + γ * r) - 1))) (Set.Ioi 0) :=
    fun r _ ↦ by dsimp only; ring
  have hbase : (∫ r in Set.Ioi (0 : ℝ), r ^ k / (Real.exp (c + r) - 1)) =
      (k.factorial : ℝ) * boseExpSeries (k + 1) c := by
    rcases eq_or_lt_of_le hc with rfl | hc_pos
    · have hk1 : (1 : ℝ) < ((k + 1 : ℕ) : ℝ) := by
        have hk : 1 ≤ k := hck.resolve_left (lt_irrefl 0)
        exact_mod_cast (by omega : 1 < k + 1)
      have hcongr : Set.EqOn (fun r : ℝ ↦ r ^ k / (Real.exp (0 + r) - 1))
          (fun r : ℝ ↦ r ^ (((k + 1 : ℕ) : ℝ) - 1) / (Real.exp r - 1)) (Set.Ioi 0) :=
        fun r _ ↦ by
          dsimp only
          rw [zero_add, show (((k + 1 : ℕ) : ℝ) - 1) = (k : ℝ) by push_cast; ring,
            Real.rpow_natCast]
      have hΓ : Real.Gamma ((k + 1 : ℕ) : ℝ) = (k.factorial : ℝ) := by
        simpa [Nat.cast_add, Nat.cast_one] using Real.Gamma_nat_eq_factorial k
      rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_boseEinsteinZetaKernel hk1, hΓ,
        ← zetaSeries_eq_polylog_one (k + 1), boseExpSeries_zero]
    · have hz0 : 0 < Real.exp (-c) := Real.exp_pos (-c)
      have hz1 : Real.exp (-c) < 1 := Real.exp_lt_one_iff.2 (neg_neg_iff_pos.2 hc_pos)
      have hcongr : Set.EqOn (fun r : ℝ ↦ r ^ k / (Real.exp (c + r) - 1))
          (fun r : ℝ ↦ r ^ k / (Real.exp r / Real.exp (-c) - 1)) (Set.Ioi 0) :=
        fun r _ ↦ by dsimp only; rw [exp_div_exp_neg_sub_one]
      rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_boseEinstein_radial k hz0 hz1,
        boseExpSeries_eq_polylog, Real.polylog_def]
      congr 1
      refine tsum_congr fun m ↦ ?_
      rw [← show ((k + 1 : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) by rfl, Real.rpow_natCast]
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr_l, integral_const_mul, hbase] at hchange
  have hγk : γ ^ k ≠ 0 := pow_ne_zero k hγ.ne'
  have hdiv : ∫ r in Set.Ioi (0 : ℝ), r ^ k / (Real.exp (c + γ * r) - 1) =
      (γ ^ k)⁻¹ * (γ⁻¹ * ((k.factorial : ℝ) * boseExpSeries (k + 1) c)) := by
    rw [← hchange, inv_mul_cancel_left₀ hγk]
  rw [hdiv, pow_succ', inv_pow]
  ring

/-- Series evaluation of the 3D Bose–Einstein density integral:
`boseDensityIntegral c = 8 * π * boseExpSeries 3 c` for `0 < c`. -/
theorem boseDensityIntegral_eq_series {c : ℝ} (hc : 0 < c) :
    boseDensityIntegral c = 8 * Real.pi * boseExpSeries 3 c := by
  rw [boseDensityIntegral_def, integral_radial_three (fun r ↦ 1 / (Real.exp (c + r) - 1))]
  have hcongr : Set.EqOn (fun r : ℝ ↦ r ^ 2 * (1 / (Real.exp (c + r) - 1)))
      (fun r : ℝ ↦ r ^ 2 / (Real.exp (c + 1 * r) - 1)) (Set.Ioi 0) :=
    fun r _ ↦ by dsimp only; rw [one_mul, mul_one_div]
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
    integral_rpow_boseProfile_radial 2 hc.le zero_lt_one (Or.inl hc)]
  norm_num [Nat.factorial]; ring

/-- For `0 < c`, `boseDensityIntegral c` is strictly positive. -/
theorem boseDensityIntegral_pos {c : ℝ} (hc : 0 < c) : 0 < boseDensityIntegral c := by
  rw [boseDensityIntegral_eq_series hc]
  exact mul_pos (by positivity) (boseExpSeries_pos 3 hc)

/-- Series evaluation of the 3D Bose–Einstein energy integral:
`boseEnergyIntegral c = 24 * π * boseExpSeries 4 c` for `0 < c`. -/
theorem boseEnergyIntegral_eq_series {c : ℝ} (hc : 0 < c) :
    boseEnergyIntegral c = 24 * Real.pi * boseExpSeries 4 c := by
  rw [boseEnergyIntegral_def, show (fun v : EuclideanSpace ℝ (Fin 3) ↦
      ‖v‖ / (Real.exp (c + ‖v‖) - 1)) =
      fun v ↦ ‖v‖ * (1 / (Real.exp (c + ‖v‖) - 1)) by ext v; rw [mul_one_div],
    integral_norm_mul_radial_three (fun r ↦ 1 / (Real.exp (c + r) - 1))]
  have hcongr : Set.EqOn (fun r : ℝ ↦ r ^ 3 * (1 / (Real.exp (c + r) - 1)))
      (fun r : ℝ ↦ r ^ 3 / (Real.exp (c + 1 * r) - 1)) (Set.Ioi 0) :=
    fun r _ ↦ by dsimp only; rw [one_mul, mul_one_div]
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
    integral_rpow_boseProfile_radial 3 hc.le zero_lt_one (Or.inl hc)]
  norm_num [Nat.factorial]; ring

/-- For `0 < c`, `boseEnergyIntegral c` is strictly positive. -/
theorem boseEnergyIntegral_pos {c : ℝ} (hc : 0 < c) : 0 < boseEnergyIntegral c := by
  rw [boseEnergyIntegral_eq_series hc]
  exact mul_pos (by positivity) (boseExpSeries_pos 4 hc)

/-- Critical `c = 0` evaluation of the 3D Bose–Einstein density integral:
`boseDensityIntegral 0 = 8 * π * zetaSeries 3`. -/
theorem boseDensityIntegral_zero : boseDensityIntegral 0 = 8 * Real.pi * zetaSeries 3 := by
  rw [boseDensityIntegral_def, integral_radial_three (fun r ↦ 1 / (Real.exp (0 + r) - 1))]
  have hcongr : Set.EqOn (fun r : ℝ ↦ r ^ 2 * (1 / (Real.exp (0 + r) - 1)))
      (fun r : ℝ ↦ r ^ 2 / (Real.exp (0 + 1 * r) - 1)) (Set.Ioi 0) :=
    fun r _ ↦ by dsimp only; rw [one_mul, mul_one_div]
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
    integral_rpow_boseProfile_radial 2 le_rfl zero_lt_one (Or.inr (by norm_num)),
    boseExpSeries_zero]
  norm_num [Nat.factorial]; ring

/-- Critical `c = 0` evaluation of `boseDensityIntegral 0` in terms of `riemannZeta 3`. -/
theorem boseDensityIntegral_zero_eq_riemannZeta :
    boseDensityIntegral 0 = 8 * Real.pi * (riemannZeta 3).re := by
  rw [boseDensityIntegral_zero, zetaSeries_eq_re_riemannZeta (by norm_num)]
  norm_num

/-- Critical `c = 0` evaluation of the 3D Bose–Einstein energy integral:
`boseEnergyIntegral 0 = 24 * π * zetaSeries 4`. -/
theorem boseEnergyIntegral_zero : boseEnergyIntegral 0 = 24 * Real.pi * zetaSeries 4 := by
  rw [boseEnergyIntegral_def, show (fun v : EuclideanSpace ℝ (Fin 3) ↦
      ‖v‖ / (Real.exp (0 + ‖v‖) - 1)) =
      fun v ↦ ‖v‖ * (1 / (Real.exp (0 + ‖v‖) - 1)) by ext v; rw [mul_one_div],
    integral_norm_mul_radial_three (fun r ↦ 1 / (Real.exp (0 + r) - 1))]
  have hcongr : Set.EqOn (fun r : ℝ ↦ r ^ 3 * (1 / (Real.exp (0 + r) - 1)))
      (fun r : ℝ ↦ r ^ 3 / (Real.exp (0 + 1 * r) - 1)) (Set.Ioi 0) :=
    fun r _ ↦ by dsimp only; rw [one_mul, mul_one_div]
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
    integral_rpow_boseProfile_radial 3 le_rfl zero_lt_one (Or.inr (by norm_num)),
    boseExpSeries_zero]
  norm_num [Nat.factorial]; ring

/-- Critical `c = 0` evaluation of `boseEnergyIntegral 0` in terms of `riemannZeta 4`. -/
theorem boseEnergyIntegral_zero_eq_riemannZeta :
    boseEnergyIntegral 0 = 24 * Real.pi * (riemannZeta 4).re := by
  rw [boseEnergyIntegral_zero, zetaSeries_eq_re_riemannZeta (by norm_num)]
  norm_num

/-- Scaling law for the 3D Bose–Einstein particle density integral:
`∫ v, boseProfile c γ v = γ⁻¹ ^ 3 * boseDensityIntegral c` for `0 < c` and `0 < γ`. -/
theorem integral_boseProfile {c γ : ℝ} (hc : 0 < c) (hγ : 0 < γ) :
    (∫ v : EuclideanSpace ℝ (Fin 3), boseProfile c γ v) =
      γ⁻¹ ^ 3 * boseDensityIntegral c := by
  simp only [boseProfile_apply]
  rw [integral_radial_three (fun r ↦ 1 / (Real.exp (c + γ * r) - 1)),
    boseDensityIntegral_eq_series hc]
  have hcongr : Set.EqOn (fun r : ℝ ↦ r ^ 2 * (1 / (Real.exp (c + γ * r) - 1)))
      (fun r : ℝ ↦ r ^ 2 / (Real.exp (c + γ * r) - 1)) (Set.Ioi 0) :=
    fun r _ ↦ by dsimp only; rw [mul_one_div]
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
    integral_rpow_boseProfile_radial 2 hc.le hγ (Or.inl hc)]
  norm_num [Nat.factorial]; ring

/-- Scaling law for the 3D Bose–Einstein energy integral:
`∫ v, ‖v‖ * boseProfile c γ v = γ⁻¹ ^ 4 * boseEnergyIntegral c` for `0 < c` and `0 < γ`. -/
theorem integral_norm_mul_boseProfile {c γ : ℝ} (hc : 0 < c) (hγ : 0 < γ) :
    (∫ v : EuclideanSpace ℝ (Fin 3), ‖v‖ * boseProfile c γ v) =
      γ⁻¹ ^ 4 * boseEnergyIntegral c := by
  simp only [boseProfile_apply]
  rw [integral_norm_mul_radial_three (fun r ↦ 1 / (Real.exp (c + γ * r) - 1)),
    boseEnergyIntegral_eq_series hc]
  have hcongr : Set.EqOn (fun r : ℝ ↦ r ^ 3 * (1 / (Real.exp (c + γ * r) - 1)))
      (fun r : ℝ ↦ r ^ 3 / (Real.exp (c + γ * r) - 1)) (Set.Ioi 0) :=
    fun r _ ↦ by dsimp only; rw [mul_one_div]
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
    integral_rpow_boseProfile_radial 3 hc.le hγ (Or.inl hc)]
  norm_num [Nat.factorial]; ring

/-- Critical `c = 0` scaling law for the 3D Bose–Einstein particle density integral:
`∫ v, boseProfile 0 γ v = γ⁻¹ ^ 3 * boseDensityIntegral 0` for `0 < γ`. -/
theorem integral_boseProfile_zero {γ : ℝ} (hγ : 0 < γ) :
    (∫ v : EuclideanSpace ℝ (Fin 3), boseProfile 0 γ v) =
      γ⁻¹ ^ 3 * boseDensityIntegral 0 := by
  simp only [boseProfile_apply]
  rw [integral_radial_three (fun r ↦ 1 / (Real.exp (0 + γ * r) - 1)), boseDensityIntegral_zero]
  have hcongr : Set.EqOn (fun r : ℝ ↦ r ^ 2 * (1 / (Real.exp (0 + γ * r) - 1)))
      (fun r : ℝ ↦ r ^ 2 / (Real.exp (0 + γ * r) - 1)) (Set.Ioi 0) :=
    fun r _ ↦ by dsimp only; rw [mul_one_div]
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
    integral_rpow_boseProfile_radial 2 le_rfl hγ (Or.inr (by norm_num)), boseExpSeries_zero]
  norm_num [Nat.factorial]; ring

/-- Critical `c = 0` scaling law for the 3D Bose–Einstein energy integral:
`∫ v, ‖v‖ * boseProfile 0 γ v = γ⁻¹ ^ 4 * boseEnergyIntegral 0` for `0 < γ`. -/
theorem integral_norm_mul_boseProfile_zero {γ : ℝ} (hγ : 0 < γ) :
    (∫ v : EuclideanSpace ℝ (Fin 3), ‖v‖ * boseProfile 0 γ v) =
      γ⁻¹ ^ 4 * boseEnergyIntegral 0 := by
  simp only [boseProfile_apply]
  rw [integral_norm_mul_radial_three (fun r ↦ 1 / (Real.exp (0 + γ * r) - 1)),
    boseEnergyIntegral_zero]
  have hcongr : Set.EqOn (fun r : ℝ ↦ r ^ 3 * (1 / (Real.exp (0 + γ * r) - 1)))
      (fun r : ℝ ↦ r ^ 3 / (Real.exp (0 + γ * r) - 1)) (Set.Ioi 0) :=
    fun r _ ↦ by dsimp only; rw [mul_one_div]
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
    integral_rpow_boseProfile_radial 3 le_rfl hγ (Or.inr (by norm_num)), boseExpSeries_zero]
  norm_num [Nat.factorial]; ring

/-! ### Strict Antitonicity, Limits, and Bijection of `boseBeta` -/

/-- The Bose–Einstein equilibrium ratio map
`β(c) = (boseDensityIntegral c) ^ 4 / (boseEnergyIntegral c) ^ 3`. -/
noncomputable def boseBeta (c : ℝ) : ℝ :=
  (boseDensityIntegral c) ^ 4 / (boseEnergyIntegral c) ^ 3

/-- Definitional unfolding of `boseBeta`. -/
theorem boseBeta_def (c : ℝ) :
    boseBeta c = (boseDensityIntegral c) ^ 4 / (boseEnergyIntegral c) ^ 3 := by rfl

/-- The upper threshold `8 * π / 27 * ζ(3) ^ 4 / ζ(4) ^ 3` on `ρ / (3 T) ^ 3` for unique
Bose–Einstein equilibrium determination. -/
noncomputable def aperyRatioBound : ℝ :=
  (8 * Real.pi / 27) * (zetaSeries 3) ^ 4 / (zetaSeries 4) ^ 3

/-- Definitional unfolding of `aperyRatioBound`. -/
theorem aperyRatioBound_def :
    aperyRatioBound = (8 * Real.pi / 27) * (zetaSeries 3) ^ 4 / (zetaSeries 4) ^ 3 := by rfl

/-- Evaluation of `aperyRatioBound` in terms of `riemannZeta`. -/
theorem aperyRatioBound_eq_riemannZeta :
    aperyRatioBound =
      (8 * Real.pi / 27) * (riemannZeta 3).re ^ 4 / (riemannZeta 4).re ^ 3 := by
  rw [aperyRatioBound_def, zetaSeries_eq_re_riemannZeta (by norm_num),
    zetaSeries_eq_re_riemannZeta (by norm_num)]
  norm_num

/-- The Apéry ratio threshold `aperyRatioBound` is strictly positive. -/
theorem aperyRatioBound_pos : 0 < aperyRatioBound := by
  rw [aperyRatioBound_def]
  have h3 : 0 < zetaSeries 3 := zetaSeries_pos (by norm_num)
  have h4 : 0 < zetaSeries 4 := zetaSeries_pos (by norm_num)
  positivity

/-- Series representation of `boseBeta` for `0 < c`:
`boseBeta c = (8 * π / 27) * (boseExpSeries 3 c) ^ 4 / (boseExpSeries 4 c) ^ 3`. -/
theorem boseBeta_eq_series {c : ℝ} (hc : 0 < c) :
    boseBeta c = (8 * Real.pi / 27) * (boseExpSeries 3 c) ^ 4 / (boseExpSeries 4 c) ^ 3 := by
  rw [boseBeta_def, boseDensityIntegral_eq_series hc, boseEnergyIntegral_eq_series hc]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi]
  ring

/-- Critical `c = 0` boundary value: `boseBeta 0 = aperyRatioBound`. -/
theorem boseBeta_zero : boseBeta 0 = aperyRatioBound := by
  rw [boseBeta_def, boseDensityIntegral_zero, boseEnergyIntegral_zero, aperyRatioBound_def]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi]
  ring

/-- For `0 < c`, `boseBeta c` is strictly positive. -/
theorem boseBeta_pos {c : ℝ} (hc : 0 < c) : 0 < boseBeta c := by
  rw [boseBeta_def]
  have hd := boseDensityIntegral_pos hc
  have he := boseEnergyIntegral_pos hc
  positivity

/-- Termwise differentiation of `boseExpSeries`: for every `n : ℕ` and `0 < c`,
`d/dc (boseExpSeries (n + 1) c) = - boseExpSeries n c`. -/
theorem hasDerivAt_boseExpSeries (n : ℕ) {c : ℝ} (hc : 0 < c) :
    HasDerivAt (boseExpSeries (n + 1)) (- boseExpSeries n c) c := by
  have hz_abs : |Real.exp (-c)| < 1 := by
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_lt_one_iff.2 (neg_neg_iff_pos.2 hc)
  have hpoly := Real.hasDerivAt_polylog ((n + 1 : ℕ) : ℝ) hz_abs (Real.exp_ne_zero (-c))
  have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (-Real.exp (-c)) c := by
    simpa using (hasDerivAt_neg c).exp
  have hcomp := hpoly.comp c hexp
  have hfun : Real.polylog ((n + 1 : ℕ) : ℝ) ∘ (fun x : ℝ ↦ Real.exp (-x)) =
      boseExpSeries (n + 1) := by
    ext x; rfl
  rw [hfun] at hcomp
  refine hcomp.congr_deriv ?_
  have hs : ((n + 1 : ℕ) : ℝ) - 1 = (n : ℝ) := by push_cast; ring
  rw [hs, boseExpSeries_eq_polylog]
  have he_ne : Real.exp (-c) ≠ 0 := Real.exp_ne_zero (-c)
  field_simp [he_ne]

/-- Cauchy–Schwarz inequality for `boseExpSeries`: for `0 < c`,
`(boseExpSeries 3 c) ^ 2 ≤ boseExpSeries 2 c * boseExpSeries 4 c`. -/
theorem boseExpSeries_three_sq_le {c : ℝ} (hc : 0 < c) :
    (boseExpSeries 3 c) ^ 2 ≤ boseExpSeries 2 c * boseExpSeries 4 c := by
  let r : ℕ → ℝ := fun k ↦ Real.exp (-c * (k + 1 : ℝ)) / ((k + 1 : ℝ) ^ 3)
  let f : ℕ → ℝ := fun k ↦ Real.exp (-c * (k + 1 : ℝ)) / ((k + 1 : ℝ) ^ 2)
  let g : ℕ → ℝ := fun k ↦ Real.exp (-c * (k + 1 : ℝ)) / ((k + 1 : ℝ) ^ 4)
  have hfin : ∀ N : ℕ, (∑ k ∈ Finset.range N, r k) ^ 2 ≤
      (∑ k ∈ Finset.range N, f k) * ∑ k ∈ Finset.range N, g k := by
    intro N
    refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (Finset.range N)
      (fun _ _ ↦ by dsimp [f]; positivity) (fun _ _ ↦ by dsimp [g]; positivity) fun k _ ↦ ?_
    dsimp [r, f, g]
    rw [div_pow, div_mul_div_comm, ← Real.exp_add]
    have hexp : Real.exp (-c * (k + 1 : ℝ)) ^ 2 =
        Real.exp (-c * (k + 1 : ℝ) + -c * (k + 1 : ℝ)) := by
      rw [sq, ← Real.exp_add]
    have hpow : ((k + 1 : ℝ) ^ 3) ^ 2 = (k + 1 : ℝ) ^ 2 * (k + 1 : ℝ) ^ 4 := by ring
    rw [hexp, hpow]
  have hr_lim : Filter.Tendsto (fun N : ℕ ↦ (∑ k ∈ Finset.range N, r k) ^ 2) Filter.atTop
      (𝓝 ((boseExpSeries 3 c) ^ 2)) := by
    rw [boseExpSeries_def]
    exact ((summable_boseExpSeries_term 3 hc).hasSum.tendsto_sum_nat).pow 2
  have hfg_lim : Filter.Tendsto
      (fun N : ℕ ↦ (∑ k ∈ Finset.range N, f k) * ∑ k ∈ Finset.range N, g k) Filter.atTop
      (𝓝 (boseExpSeries 2 c * boseExpSeries 4 c)) := by
    rw [boseExpSeries_def, boseExpSeries_def]
    exact ((summable_boseExpSeries_term 2 hc).hasSum.tendsto_sum_nat).mul
      ((summable_boseExpSeries_term 4 hc).hasSum.tendsto_sum_nat)
  exact le_of_tendsto_of_tendsto' hr_lim hfg_lim hfin

/-- Derivative of `boseBeta` at `0 < c`. -/
theorem hasDerivAt_boseBeta {c : ℝ} (hc : 0 < c) :
    HasDerivAt boseBeta (boseBeta c *
      ((3 * (boseExpSeries 3 c) ^ 2 - 4 * boseExpSeries 2 c * boseExpSeries 4 c) /
        (boseExpSeries 3 c * boseExpSeries 4 c))) c := by
  have heq : boseBeta =ᶠ[𝓝 c] fun x ↦
      (8 * Real.pi / 27) * (boseExpSeries 3 x) ^ 4 / (boseExpSeries 4 x) ^ 3 := by
    filter_upwards [isOpen_Ioi.mem_nhds hc] with x hx
    exact boseBeta_eq_series hx
  have hs3 : HasDerivAt (fun x ↦ (boseExpSeries 3 x) ^ 4)
      (4 * (boseExpSeries 3 c) ^ 3 * (-boseExpSeries 2 c)) c := by
    simpa [Nat.cast_ofNat] using (hasDerivAt_boseExpSeries 2 hc).fun_pow 4
  have hs4 : HasDerivAt (fun x ↦ (boseExpSeries 4 x) ^ 3)
      (3 * (boseExpSeries 4 c) ^ 2 * (-boseExpSeries 3 c)) c := by
    simpa [Nat.cast_ofNat] using (hasDerivAt_boseExpSeries 3 hc).fun_pow 3
  have hs3_pos : 0 < boseExpSeries 3 c := boseExpSeries_pos 3 hc
  have hs4_pos : 0 < boseExpSeries 4 c := boseExpSeries_pos 4 hc
  have hquot := (hs3.const_mul (8 * Real.pi / 27)).div hs4 (pow_ne_zero 3 hs4_pos.ne')
  refine (hquot.congr_of_eventuallyEq heq).congr_deriv ?_
  rw [boseBeta_eq_series hc]
  field_simp [hs3_pos.ne', hs4_pos.ne']
  ring

/-- For `0 < c`, `deriv boseBeta c < 0`. -/
theorem deriv_boseBeta_neg {c : ℝ} (hc : 0 < c) : deriv boseBeta c < 0 := by
  rw [(hasDerivAt_boseBeta hc).deriv]
  have hb : 0 < boseBeta c := boseBeta_pos hc
  have hs2 : 0 < boseExpSeries 2 c := boseExpSeries_pos 2 hc
  have hs3 : 0 < boseExpSeries 3 c := boseExpSeries_pos 3 hc
  have hs4 : 0 < boseExpSeries 4 c := boseExpSeries_pos 4 hc
  have hcs : (boseExpSeries 3 c) ^ 2 ≤ boseExpSeries 2 c * boseExpSeries 4 c :=
    boseExpSeries_three_sq_le hc
  have hnum : 3 * (boseExpSeries 3 c) ^ 2 - 4 * boseExpSeries 2 c * boseExpSeries 4 c < 0 := by
    nlinarith [mul_pos hs2 hs4]
  exact mul_neg_of_pos_of_neg hb (div_neg_of_neg_of_pos hnum (mul_pos hs3 hs4))

/-- `boseBeta` is strictly antitone on `(0, ∞)`. -/
theorem strictAntiOn_boseBeta : StrictAntiOn boseBeta (Set.Ioi 0) :=
  strictAntiOn_of_deriv_neg (convex_Ioi (0 : ℝ))
    (fun _ hc ↦ (hasDerivAt_boseBeta hc).continuousAt.continuousWithinAt)
    (fun _ hc ↦ deriv_boseBeta_neg (interior_subset hc))

/-- `boseBeta` is continuous on `(0, ∞)`. -/
theorem continuousOn_boseBeta : ContinuousOn boseBeta (Set.Ioi 0) :=
  fun _ hc ↦ (hasDerivAt_boseBeta hc).continuousAt.continuousWithinAt

/-- Right-hand limit of `boseExpSeries n` at zero: for `2 ≤ n`,
`boseExpSeries n c → zetaSeries n` as `c → 0⁺`. -/
theorem tendsto_boseExpSeries_nhdsGT_zero {n : ℕ} (hn : 2 ≤ n) :
    Filter.Tendsto (boseExpSeries n) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (zetaSeries n)) := by
  have hexp : Filter.Tendsto (fun c : ℝ ↦ Real.exp (-c))
      (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 1 (Set.Iio 1)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hcont : Continuous (fun c : ℝ ↦ Real.exp (-c)) := by fun_prop
      simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with c (hc : 0 < c)
      exact Real.exp_lt_one_iff.2 (neg_neg_iff_pos.2 hc)
  have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  have hpoly := (Real.tendsto_polylog_nhdsLT_one_of_one_lt hn1).comp hexp
  have hzeta : (riemannZeta ((n : ℝ) : ℂ)).re = zetaSeries n := by
    rw [zetaSeries_eq_re_riemannZeta hn]
    norm_cast
  have hfun : boseExpSeries n = fun c : ℝ ↦ Real.polylog (n : ℝ) (Real.exp (-c)) := by
    ext c; exact boseExpSeries_eq_polylog n c
  rw [hfun, ← hzeta]
  exact hpoly

/-- Right-hand limit at zero: `boseBeta c → aperyRatioBound` as `c → 0⁺`. -/
theorem tendsto_boseBeta_nhdsGT_zero :
    Filter.Tendsto boseBeta (nhdsWithin 0 (Set.Ioi 0)) (𝓝 aperyRatioBound) := by
  have heq : (fun c : ℝ ↦
      (8 * Real.pi / 27) * (boseExpSeries 3 c) ^ 4 / (boseExpSeries 4 c) ^ 3) =ᶠ[
        nhdsWithin 0 (Set.Ioi 0)] boseBeta := by
    filter_upwards [self_mem_nhdsWithin] with c (hc : 0 < c)
    exact (boseBeta_eq_series hc).symm
  refine Tendsto.congr' heq ?_
  rw [aperyRatioBound_def]
  have h3 := (tendsto_boseExpSeries_nhdsGT_zero (by norm_num : 2 ≤ 3)).pow 4
  have h4 := (tendsto_boseExpSeries_nhdsGT_zero (by norm_num : 2 ≤ 4)).pow 3
  have h4_ne : (zetaSeries 4) ^ 3 ≠ 0 := pow_ne_zero 3 (zetaSeries_pos (by norm_num)).ne'
  exact ((h3.const_mul (8 * Real.pi / 27)).div h4 h4_ne)

/-- Asymptotic limit at infinity: `boseBeta c → 0` as `c → +∞`. -/
theorem tendsto_boseBeta_atTop :
    Filter.Tendsto boseBeta Filter.atTop (𝓝 0) := by
  have hexp_half : Real.exp (-1) < 1 / 2 := by
    have h2 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp one_ne_zero]
    rw [Real.exp_neg, ← one_div]
    exact one_div_lt_one_div_of_lt zero_lt_two h2
  have hbound : ∀ᶠ c : ℝ in Filter.atTop,
      0 ≤ boseBeta c ∧ boseBeta c ≤ (128 * Real.pi / 27) * Real.exp (-c) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with c hc1
    have hc : 0 < c := zero_lt_one.trans_le hc1
    refine ⟨(boseBeta_pos hc).le, ?_⟩
    rw [boseBeta_eq_series hc]
    have hle_half : Real.exp (-c) ≤ 1 / 2 :=
      (Real.exp_le_exp.2 (by linarith)).trans hexp_half.le
    have h3_le : boseExpSeries 3 c ≤ 2 * Real.exp (-c) := by
      have hterm_le : ∀ k : ℕ, Real.exp (-c * (k + 1 : ℝ)) / ((k + 1 : ℝ) ^ 3) ≤
          Real.exp (-c) * (Real.exp (-c)) ^ k := by
        intro k
        have hpow_ge : (1 : ℝ) ≤ (k + 1 : ℝ) ^ 3 :=
          one_le_pow₀ (by linarith [k.cast_nonneg (α := ℝ)])
        have hexp : Real.exp (-c * (k + 1 : ℝ)) = Real.exp (-c) * (Real.exp (-c)) ^ k := by
          rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
        rw [hexp]
        exact div_le_self (by positivity) hpow_ge
      have hgeom_sum : Summable fun k : ℕ ↦ Real.exp (-c) * (Real.exp (-c)) ^ k :=
        (summable_geometric_of_lt_one (Real.exp_pos _).le (by linarith)).mul_left (Real.exp (-c))
      rw [boseExpSeries_def]
      calc
        ∑' k : ℕ, Real.exp (-c * (k + 1 : ℝ)) / ((k + 1 : ℝ) ^ 3)
            ≤ ∑' k : ℕ, Real.exp (-c) * (Real.exp (-c)) ^ k :=
              (summable_boseExpSeries_term 3 hc).tsum_le_tsum hterm_le hgeom_sum
        _ = Real.exp (-c) * (1 - Real.exp (-c))⁻¹ := by
            rw [tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_pos _).le (by linarith)]
        _ ≤ Real.exp (-c) * 2 := by
            gcongr; rw [inv_le_iff_one_le_mul₀ (by linarith)]; linarith
        _ = 2 * Real.exp (-c) := mul_comm _ _
    have h4_ge : Real.exp (-c) ≤ boseExpSeries 4 c := by
      rw [boseExpSeries_def]
      simpa using (summable_boseExpSeries_term 4 hc).le_tsum 0 (fun _ _ ↦ by positivity)
    have h3_pow : (boseExpSeries 3 c) ^ 4 ≤ 16 * (Real.exp (-c)) ^ 4 := by
      calc
        (boseExpSeries 3 c) ^ 4 ≤ (2 * Real.exp (-c)) ^ 4 :=
            pow_le_pow_left₀ (boseExpSeries_pos 3 hc).le h3_le 4
        _ = 16 * (Real.exp (-c)) ^ 4 := by ring
    have h4_pow : (Real.exp (-c)) ^ 3 ≤ (boseExpSeries 4 c) ^ 3 :=
      pow_le_pow_left₀ (Real.exp_pos (-c)).le h4_ge 3
    calc
      (8 * Real.pi / 27) * (boseExpSeries 3 c) ^ 4 / (boseExpSeries 4 c) ^ 3
          ≤ (8 * Real.pi / 27) * (16 * (Real.exp (-c)) ^ 4) / (Real.exp (-c)) ^ 3 := by gcongr
      _ = (128 * Real.pi / 27) * Real.exp (-c) := by
          have he_ne : Real.exp (-c) ≠ 0 := Real.exp_ne_zero (-c)
          field_simp [he_ne]; ring
  have hlim : Filter.Tendsto (fun c : ℝ ↦ (128 * Real.pi / 27) * Real.exp (-c))
      Filter.atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul
      (128 * Real.pi / 27)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (hbound.mono fun _ h ↦ h.1) (hbound.mono fun _ h ↦ h.2)

/-- For every `0 < c`, `boseBeta c ∈ Set.Ioo 0 aperyRatioBound`. -/
theorem boseBeta_mem_Ioo {c : ℝ} (hc : 0 < c) :
    boseBeta c ∈ Set.Ioo 0 aperyRatioBound := by
  refine ⟨boseBeta_pos hc, ?_⟩
  have hle : boseBeta (c / 2) ≤ aperyRatioBound := by
    refine ge_of_tendsto tendsto_boseBeta_nhdsGT_zero ?_
    have hIoo : Set.Ioo 0 (c / 2) ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) := by
      rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
      refine ⟨Set.Iio (c / 2), isOpen_Iio.mem_nhds (half_pos hc), ?_⟩
      intro x hx
      exact ⟨hx.2, hx.1⟩
    filter_upwards [hIoo] with x hx
    exact strictAntiOn_boseBeta.antitoneOn hx.1 (half_pos hc) hx.2.le
  exact (strictAntiOn_boseBeta (half_pos hc) hc (half_lt_self hc)).trans_le hle

/-- Extension of strict antitonicity of `boseBeta` to `[0, ∞)`. -/
theorem strictAntiOn_boseBeta_Ici : StrictAntiOn boseBeta (Set.Ici 0) := by
  intro x hx y hy hxy
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · rw [boseBeta_zero]
    exact (boseBeta_mem_Ioo hxy).2
  · exact strictAntiOn_boseBeta hx_pos (hx_pos.trans hxy) hxy

private lemma insert_zero_Ioi_eq_Ici : insert (0 : ℝ) (Set.Ioi 0) = Set.Ici 0 := by
  ext x
  simp [le_iff_eq_or_lt, eq_comm]

/-- `boseBeta` is continuous on `[0, ∞)`. -/
theorem continuousOn_boseBeta_Ici : ContinuousOn boseBeta (Set.Ici 0) := by
  intro c hc
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · have hlim := tendsto_boseBeta_nhdsGT_zero
    rw [← boseBeta_zero] at hlim
    rw [ContinuousWithinAt, ← insert_zero_Ioi_eq_Ici, nhdsWithin_insert]
    exact tendsto_sup.2 ⟨tendsto_pure_nhds boseBeta 0, hlim⟩
  · exact (continuousOn_boseBeta c hc_pos).mono_of_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds (isOpen_Ioi.mem_nhds hc_pos))

/-- The image of `(0, ∞)` under `boseBeta` is the open interval `(0, aperyRatioBound)`. -/
theorem image_boseBeta_Ioi : boseBeta '' Set.Ioi 0 = Set.Ioo 0 aperyRatioBound := by
  ext y
  refine ⟨?_, fun hy ↦ ?_⟩
  · rintro ⟨c, hc, rfl⟩
    exact boseBeta_mem_Ioo hc
  · obtain ⟨a, ha_lt, ha_pos⟩ :=
      ((tendsto_boseBeta_nhdsGT_zero.eventually (lt_mem_nhds hy.2)).and
        self_mem_nhdsWithin).exists
    obtain ⟨b, hb_lt, hab⟩ :=
      ((tendsto_boseBeta_atTop.eventually (gt_mem_nhds hy.1)).and
        (eventually_ge_atTop a)).exists
    have hsub : Set.Icc a b ⊆ Set.Ioi 0 := fun x hx ↦ lt_of_lt_of_le ha_pos hx.1
    have hivt := intermediate_value_Icc' hab (continuousOn_boseBeta.mono hsub)
      ⟨hb_lt.le, ha_lt.le⟩
    obtain ⟨c, hc_mem, rfl⟩ := hivt
    exact ⟨c, hsub hc_mem, rfl⟩

/-- The image of `[0, ∞)` under `boseBeta` is `(0, aperyRatioBound]`. -/
theorem image_boseBeta_Ici : boseBeta '' Set.Ici 0 = Set.Ioc 0 aperyRatioBound := by
  rw [← insert_zero_Ioi_eq_Ici, Set.image_insert_eq, image_boseBeta_Ioi, boseBeta_zero]
  ext y
  simp only [Set.mem_insert_iff, Set.mem_Ioo, Set.mem_Ioc]
  constructor
  · rintro (rfl | hy)
    · exact ⟨aperyRatioBound_pos, le_rfl⟩
    · exact ⟨hy.1, hy.2.le⟩
  · rintro ⟨hy0, hy1⟩
    rcases eq_or_lt_of_le hy1 with rfl | hlt
    · exact Or.inl rfl
    · exact Or.inr ⟨hy0, hlt⟩

/-- Unique determination of `c > 0` from `boseBeta c = y` whenever `0 < y < aperyRatioBound`. -/
theorem existsUnique_boseBeta_eq {y : ℝ} (hy0 : 0 < y) (hy1 : y < aperyRatioBound) :
    ∃! c : ℝ, 0 < c ∧ boseBeta c = y := by
  have hy_img : y ∈ boseBeta '' Set.Ioi 0 := by
    rw [image_boseBeta_Ioi]
    exact ⟨hy0, hy1⟩
  obtain ⟨c, hc, rfl⟩ := hy_img
  refine ⟨c, ⟨hc, rfl⟩, fun c' ⟨hc', hc'_eq⟩ ↦ ?_⟩
  exact strictAntiOn_boseBeta.injOn hc' hc hc'_eq

end Papers.arxiv_2104_13405

end
