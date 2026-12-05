module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joydeep Majhi, Subir Ghosh, "Uncertainty
   Relations for the Relativistic Jackiw-Nair Anyon: A First Principles Derivation",
   arXiv:2107.09342 (v2), https://arxiv.org/abs/2107.09342, DOI:
   https://doi.org/10.1209/0295-5075/ad0670. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Papers.arxiv_2107_09342.AnyonBerryMetric
public import Papers.arxiv_2107_09342.Formalism

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Anyon Polar Reductions, Dispersions, and Potential Discrepancies

This module establishes polar-coordinate radial symmetry reductions for the relativistic
Jackiw-Nair anyon dispersions, sharp upper/lower bounds and asymptotics for `truePotentialRP`,
the canonical normalized dispersions `anyonDispersionX`, `anyonDispersionY`, and
`anyonDispersionR`, and explicit discrepancy witnesses for the printed potentials
(`arXiv:2107.09342v2`, `EPL_clean.tex:229-260, 296-318`), under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2107_09342

open Complex Real MeasureTheory Set Filter
open scoped Topology

/-! ## Polar Integrals and Bounds on `truePotentialRP` -/

/-- Integral of `1` over `θ ∈ (-π, π)` equals `2 π`. -/
theorem setIntegral_Ioo_one : ∫ _ in Ioo (-Real.pi) Real.pi, (1 : ℝ) = 2 * Real.pi := by
  rw [setIntegral_const, Measure.real_def, Real.volume_Ioo,
    ENNReal.toReal_ofReal (by linarith [Real.pi_pos]), smul_eq_mul, mul_one]; ring

/-- Integral of `cos² θ` over `θ ∈ (-π, π)` equals `π`. -/
theorem setIntegral_Ioo_cos_sq : ∫ θ in Ioo (-Real.pi) Real.pi, Real.cos θ ^ 2 = Real.pi := by
  rw [setIntegral_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos]), integral_cos_sq]; simp

/-- Integral of `sin² θ` over `θ ∈ (-π, π)` equals `π`. -/
theorem setIntegral_Ioo_sin_sq : ∫ θ in Ioo (-Real.pi) Real.pi, Real.sin θ ^ 2 = Real.pi := by
  rw [setIntegral_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos]), integral_sin_sq]; simp

/-- Integral of `sin θ * cos θ` over `θ ∈ (-π, π)` vanishes. -/
theorem setIntegral_Ioo_sin_mul_cos :
    ∫ θ in Ioo (-Real.pi) Real.pi, Real.sin θ * Real.cos θ = 0 := by
  rw [setIntegral_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos]), integral_sin_mul_cos₁]; simp

/-- Nonnegativity of `truePotentialRP lam m r` for `0 ≤ λ`, `0 < m`. -/
theorem truePotentialRP_nonneg {lam m : ℝ} (hlam : 0 ≤ lam) (hm : 0 < m) (r : ℝ) :
    0 ≤ truePotentialRP lam m r := by
  rw [truePotentialRP_apply]; have hE := energy2D_pos hm r 0; have hEadd := energy2D_add_pos hm r 0
  have hEm : 0 ≤ energy2D m r 0 - m := sub_nonneg.mpr (le_energy2D hm.le r 0); positivity

/-- Uniform lower bound `λ / (2 m²) ≤ truePotentialRP lam m r` for `0 ≤ λ`, `0 < m`. -/
theorem truePotentialRP_ge {lam m : ℝ} (hlam : 0 ≤ lam) (hm : 0 < m) (r : ℝ) :
    lam / (2 * m ^ 2) ≤ truePotentialRP lam m r := by
  rw [truePotentialRP_apply, ← sub_nonneg]
  have hE := energy2D_pos hm r 0; have hEadd := energy2D_add_pos hm r 0
  have hEm : 0 ≤ energy2D m r 0 - m := sub_nonneg.mpr (le_energy2D hm.le r 0)
  have hid : (lam * energy2D m r 0 ^ 2 + m ^ 2) * (energy2D m r 0 ^ 2 + m ^ 2) /
        (2 * m ^ 2 * energy2D m r 0 ^ 4) +
      (energy2D m r 0 * lam + m) ^ 2 * (energy2D m r 0 - m) /
        (energy2D m r 0 ^ 2 * m ^ 2 * (energy2D m r 0 + m)) - lam / (2 * m ^ 2) =
      (lam * m ^ 2 * energy2D m r 0 ^ 2 + m ^ 2 * (energy2D m r 0 ^ 2 + m ^ 2)) /
        (2 * m ^ 2 * energy2D m r 0 ^ 4) +
      (energy2D m r 0 * lam + m) ^ 2 * (energy2D m r 0 - m) /
        (energy2D m r 0 ^ 2 * m ^ 2 * (energy2D m r 0 + m)) := by
    field_simp [hE.ne', hEadd.ne', hm.ne']; ring
  dsimp only; rw [hid]; positivity

/-- Sharp uniform lower bound `λ (1 + 2 λ) / (2 m²) ≤ truePotentialRP lam m r` for `0 ≤ λ ≤ 1`. -/
theorem truePotentialRP_ge_sharp {lam m : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (hm : 0 < m) (r : ℝ) :
    lam * (1 + 2 * lam) / (2 * m ^ 2) ≤ truePotentialRP lam m r := by
  rw [truePotentialRP_apply, ← sub_nonneg]
  set E := energy2D m r 0
  have hE : 0 < E := energy2D_pos hm r 0
  have hEadd : 0 < E + m := energy2D_add_pos hm r 0
  have hmE : m ≤ E := le_energy2D hm.le r 0
  have hid : (lam * E ^ 2 + m ^ 2) * (E ^ 2 + m ^ 2) / (2 * m ^ 2 * E ^ 4) +
        (E * lam + m) ^ 2 * (E - m) / (E ^ 2 * m ^ 2 * (E + m)) -
        lam * (1 + 2 * lam) / (2 * m ^ 2) =
      m * (4 * lam * (1 - lam) * E ^ 4 + (1 - lam) * (3 * E - m) * m * E ^ 2 +
        m ^ 3 * (E + m)) / (2 * m ^ 2 * E ^ 4 * (E + m)) := by
    field_simp [hm.ne', hE.ne', hEadd.ne']; ring
  rw [show ((lam * energy2D m r 0 ^ 2 + m ^ 2) * (energy2D m r 0 ^ 2 + m ^ 2) /
      (2 * m ^ 2 * energy2D m r 0 ^ 4) +
      (energy2D m r 0 * lam + m) ^ 2 * (energy2D m r 0 - m) /
      (energy2D m r 0 ^ 2 * m ^ 2 * (energy2D m r 0 + m)) -
      lam * (1 + 2 * lam) / (2 * m ^ 2)) = _ from rfl, hid]
  have h1lam : 0 ≤ 1 - lam := sub_nonneg.mpr hlam1
  have h3Em : 0 ≤ 3 * E - m := by linarith
  positivity

/-- Uniform upper bound `truePotentialRP lam m r ≤ (λ + 1)(λ + 2) / m²` for `0 ≤ λ`, `0 < m`. -/
theorem truePotentialRP_le {lam m : ℝ} (hlam : 0 ≤ lam) (hm : 0 < m) (r : ℝ) :
    truePotentialRP lam m r ≤ (lam + 1) * (lam + 2) / m ^ 2 := by
  rw [truePotentialRP_apply]; set E := energy2D m r 0
  have hE := energy2D_pos hm r 0; have hEadd := energy2D_add_pos hm r 0
  have hmE : m ≤ E := le_energy2D hm.le r 0; have hm2E2 : m ^ 2 ≤ E ^ 2 := by nlinarith
  have h1 : (lam * E ^ 2 + m ^ 2) * (E ^ 2 + m ^ 2) / (2 * m ^ 2 * E ^ 4) ≤ (lam + 1) / m ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc (lam * E ^ 2 + m ^ 2) * (E ^ 2 + m ^ 2) * m ^ 2
        ≤ (lam * E ^ 2 + E ^ 2) * (E ^ 2 + E ^ 2) * m ^ 2 := by gcongr
      _ = (lam + 1) * (2 * m ^ 2 * E ^ 4) := by ring
  have h2 : (E * lam + m) ^ 2 * (E - m) / (E ^ 2 * m ^ 2 * (E + m)) ≤ (lam + 1) ^ 2 / m ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hA : (E * lam + m) ^ 2 ≤ (E * (lam + 1)) ^ 2 := by gcongr; linarith
    have hA1 : (E * lam + m) ^ 2 * (E - m) ≤ E ^ 2 * (lam + 1) ^ 2 * (E + m) := by
      nlinarith [sub_nonneg.mpr hmE]
    nlinarith [sq_nonneg m]
  linarith [add_le_add h1 h2, show (lam + 1) / m ^ 2 + (lam + 1) ^ 2 / m ^ 2 =
    (lam + 1) * (lam + 2) / m ^ 2 by ring]

/-- Large-momentum limit `truePotentialRP lam m r → λ (1 + 2 λ) / (2 m²)` as `r → ∞`. -/
theorem truePotentialRP_tendsto_atTop (lam : ℝ) {m : ℝ} (hm : 0 < m) :
    Tendsto (fun r ↦ truePotentialRP lam m r) atTop (𝓝 (lam * (1 + 2 * lam) / (2 * m ^ 2))) := by
  have hE_atTop : Tendsto (fun r : ℝ ↦ energy2D m r 0) atTop atTop := by
    refine tendsto_atTop_mono (fun r ↦ ?_) tendsto_abs_atTop_atTop
    rw [energy2D_apply, ← Real.sqrt_sq (abs_nonneg r), sq_abs]
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg m])
  have hu : Tendsto (fun r : ℝ ↦ m / energy2D m r 0) atTop (𝓝 0) :=
    (tendsto_const_nhds.div_atTop hE_atTop)
  have heq : (fun r : ℝ ↦ truePotentialRP lam m r) =
      fun r ↦ (((lam + (m / energy2D m r 0) ^ 2) * (1 + (m / energy2D m r 0) ^ 2) / 2 +
        (lam + m / energy2D m r 0) ^ 2 * (1 - m / energy2D m r 0) /
          (1 + m / energy2D m r 0)) / m ^ 2) := by
    funext r
    have hEpos := energy2D_pos hm r 0
    have hE := hEpos.ne'; have hEadd := (energy2D_add_pos hm r 0).ne'
    have h1u : 1 + m / energy2D m r 0 ≠ 0 := by positivity
    rw [truePotentialRP_apply]; dsimp only
    field_simp
  rw [heq]
  have hlim := ((((((tendsto_const_nhds (x := lam)).add (hu.pow 2)).mul
      ((tendsto_const_nhds (x := (1 : ℝ))).add (hu.pow 2))).div_const 2).add
      ((((tendsto_const_nhds (x := lam)).add hu).pow 2).mul
        ((tendsto_const_nhds (x := (1 : ℝ))).sub hu) |>.div
        ((tendsto_const_nhds (x := (1 : ℝ))).add hu) (by norm_num))).div_const (m ^ 2))
  simpa only [Pi.div_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
    mul_one, sub_zero, div_one, show (lam / 2 + lam ^ 2) / m ^ 2 =
      lam * (1 + 2 * lam) / (2 * m ^ 2) by ring] using hlim

/-! ## Polar Coordinates and Radial Symmetry Reduction -/

private def radBerryFactor (lam m r : ℝ) : ℝ :=
  (energy2D m r 0 * lam + m) * r / (energy2D m r 0 * m * (energy2D m r 0 + m))

private def radMetricR (lam m r : ℝ) : ℝ := quantumMetricRR lam m r

private def radMetricT (lam m r : ℝ) : ℝ :=
  (lam * energy2D m r 0 ^ 2 + m ^ 2) / (2 * m ^ 2 * energy2D m r 0 ^ 2) +
    (energy2D m r 0 * lam + m) ^ 2 * (energy2D m r 0 - m) /
      (energy2D m r 0 ^ 2 * m ^ 2 * (energy2D m r 0 + m))

private def radCross (lam m r : ℝ) (w₀ w₁ : ℂ) : ℝ :=
  (I * (radBerryFactor lam m r : ℂ) * (star w₀ * w₁ - w₀ * star w₁)).re

private lemma continuous_radBerryFactor (lam : ℝ) {m : ℝ} (hm : 0 < m) :
    Continuous (radBerryFactor lam m) := by
  change Continuous fun r ↦ _; simp_rw [radBerryFactor, energy2D_def]
  exact Continuous.div (by fun_prop) (by fun_prop) fun _ ↦ by positivity

private lemma continuous_radMetricR (lam : ℝ) {m : ℝ} (hm : 0 < m) :
    Continuous (radMetricR lam m) := by
  change Continuous fun r ↦ _; simp_rw [radMetricR, quantumMetricRR_def, energy2D_def]
  exact Continuous.div (by fun_prop) (by fun_prop) fun _ ↦ by positivity

private lemma continuous_radMetricT (lam : ℝ) {m : ℝ} (hm : 0 < m) :
    Continuous (radMetricT lam m) := by
  change Continuous fun r ↦ _; simp_rw [radMetricT, energy2D_def]
  exact (Continuous.div (by fun_prop) (by fun_prop) fun _ ↦ by positivity).add
    (Continuous.div (by fun_prop) (by fun_prop) fun _ ↦ by positivity)

private lemma radMetricR_nonneg {lam m : ℝ} (hlam : 0 ≤ lam) (hm : 0 < m) (r : ℝ) :
    0 ≤ radMetricR lam m r := by
  rw [radMetricR, quantumMetricRR_apply]; have hE := energy2D_pos hm r 0; positivity

private lemma radMetricT_nonneg {lam m : ℝ} (hlam : 0 ≤ lam) (hm : 0 < m) (r : ℝ) :
    0 ≤ radMetricT lam m r := by
  rw [radMetricT]; have hE := energy2D_pos hm r 0; have hEadd := energy2D_add_pos hm r 0
  have hEm : 0 ≤ energy2D m r 0 - m := sub_nonneg.mpr (le_energy2D hm.le r 0); positivity

private lemma radMetricR_add_radMetricT {m : ℝ} (hm : 0 < m) (lam r : ℝ) :
    radMetricR lam m r + radMetricT lam m r = truePotentialRP lam m r := by
  rw [radMetricR, quantumMetricRR_apply, radMetricT, truePotentialRP_apply]
  have hE := (energy2D_pos hm r 0).ne'; have hEadd := (energy2D_add_pos hm r 0).ne'
  field_simp; ring

private lemma abs_radCross_le {lam m : ℝ} (hlam : 0 ≤ lam) (hm : 0 < m) {r : ℝ} (hr : 0 ≤ r)
    (w₀ w₁ : ℂ) : |radCross lam m r w₀ w₁| ≤ (lam + 1) / m * (‖w₀‖ ^ 2 + ‖w₁‖ ^ 2) := by
  have hE := energy2D_pos hm r 0; have hEadd := energy2D_add_pos hm r 0
  have hmE : m ≤ energy2D m r 0 := le_energy2D hm.le r 0
  have hrE : r ≤ energy2D m r 0 := calc
    r = √(r ^ 2) := (Real.sqrt_sq hr).symm
    _ ≤ energy2D m r 0 := by rw [energy2D_apply]; exact Real.sqrt_le_sqrt (by nlinarith)
  have hB0 : 0 ≤ radBerryFactor lam m r := by rw [radBerryFactor]; positivity
  have hB1 : radBerryFactor lam m r ≤ (lam + 1) / m := by
    rw [radBerryFactor, div_le_div_iff₀ (by positivity) hm]
    calc (energy2D m r 0 * lam + m) * r * m
        ≤ (energy2D m r 0 * (lam + 1)) * (energy2D m r 0 + m) * m := by gcongr <;> linarith
      _ = (lam + 1) * (energy2D m r 0 * m * (energy2D m r 0 + m)) := by ring
  have hre : radCross lam m r w₀ w₁ =
      -2 * radBerryFactor lam m r * (w₀.re * w₁.im - w₀.im * w₁.re) := by
    simp [radCross, Complex.mul_re, Complex.mul_im]; ring
  have h2 : 2 * |w₀.re * w₁.im - w₀.im * w₁.re| ≤ ‖w₀‖ ^ 2 + ‖w₁‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    rcases abs_cases (w₀.re * w₁.im - w₀.im * w₁.re) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;>
      nlinarith [sq_nonneg (w₀.re + w₁.im), sq_nonneg (w₀.re - w₁.im),
        sq_nonneg (w₀.im + w₁.re), sq_nonneg (w₀.im - w₁.re)]
  rw [hre, abs_mul, abs_mul, show |(-2 : ℝ)| = 2 by norm_num, abs_of_nonneg hB0]
  calc 2 * radBerryFactor lam m r * |w₀.re * w₁.im - w₀.im * w₁.re|
      = radBerryFactor lam m r * (2 * |w₀.re * w₁.im - w₀.im * w₁.re|) := by ring
    _ ≤ (lam + 1) / m * (‖w₀‖ ^ 2 + ‖w₁‖ ^ 2) := mul_le_mul hB1 h2 (by positivity) (by positivity)

private lemma energy2D_polar (m r θ : ℝ) :
    energy2D m (r * Real.cos θ) (r * Real.sin θ) = energy2D m r 0 := by
  rw [energy2D_apply, energy2D_apply]; congr 1; nlinarith [Real.cos_sq_add_sin_sq θ]

private lemma polar_rad_norm {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) :
    √((r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2) = r := by
  rw [show (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 by
    nlinarith [Real.cos_sq_add_sin_sq θ], Real.sqrt_sq hr]

private lemma radCross_scale (B x y : ℝ) (w₀ w₁ : ℂ) :
    (I * ((B * x : ℝ) : ℂ) * (star w₀ * ((y : ℂ) * w₁) - w₀ * star ((y : ℂ) * w₁))).re =
      (I * (B : ℂ) * (star w₀ * w₁ - w₀ * star w₁)).re * (x * y) := by
  simp [Complex.mul_re, Complex.mul_im]; ring

private lemma covarDispersionX_polar {m : ℝ} (hm : 0 < m) (lam r θ : ℝ) (w₀ w₁ : ℂ) :
    covarDispersionX lam m (r * Real.cos θ) (r * Real.sin θ) w₀ ((Real.cos θ : ℂ) * w₁) =
      (‖w₁‖ ^ 2 + radMetricR lam m r * ‖w₀‖ ^ 2) * Real.cos θ ^ 2 +
        (radMetricT lam m r * ‖w₀‖ ^ 2) * Real.sin θ ^ 2 +
        radCross lam m r w₀ w₁ * (Real.sin θ * Real.cos θ) := by
  have hEp := energy2D_polar m r θ
  have hE := (energy2D_pos hm r 0).ne'; have hEadd := (energy2D_add_pos hm r 0).ne'
  have hs : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := by linarith [Real.cos_sq_add_sin_sq θ]
  have hr2 : r ^ 2 = energy2D m r 0 ^ 2 - m ^ 2 := by linarith [energy2D_sq m r 0]
  have hmet : quantumMetricXX lam m (r * Real.cos θ) (r * Real.sin θ) +
      berryConnX lam m (r * Real.cos θ) (r * Real.sin θ) ^ 2 =
      radMetricR lam m r * Real.cos θ ^ 2 + radMetricT lam m r * Real.sin θ ^ 2 := by
    simp only [quantumMetricXX_apply, berryConnX_apply, radMetricR, quantumMetricRR_apply,
      radMetricT, hEp]; field_simp; rw [hs, hr2]; ring
  have hAx : berryConnX lam m (r * Real.cos θ) (r * Real.sin θ) =
      radBerryFactor lam m r * (-Real.sin θ) := by rw [berryConnX_apply, radBerryFactor, hEp]; ring
  have hn : ‖(Real.cos θ : ℂ) * w₁‖ ^ 2 = Real.cos θ ^ 2 * ‖w₁‖ ^ 2 := by
    rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [covarDispersionX_apply, hmet, hAx, hn, radCross_scale, radCross]; ring

private lemma covarDispersionY_polar {m : ℝ} (hm : 0 < m) (lam r θ : ℝ) (w₀ w₁ : ℂ) :
    covarDispersionY lam m (r * Real.cos θ) (r * Real.sin θ) w₀ ((Real.sin θ : ℂ) * w₁) =
      (radMetricT lam m r * ‖w₀‖ ^ 2) * Real.cos θ ^ 2 +
        (‖w₁‖ ^ 2 + radMetricR lam m r * ‖w₀‖ ^ 2) * Real.sin θ ^ 2 -
        radCross lam m r w₀ w₁ * (Real.sin θ * Real.cos θ) := by
  have hEp := energy2D_polar m r θ
  have hE := (energy2D_pos hm r 0).ne'; have hEadd := (energy2D_add_pos hm r 0).ne'
  have hs : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := by linarith [Real.cos_sq_add_sin_sq θ]
  have hr2 : r ^ 2 = energy2D m r 0 ^ 2 - m ^ 2 := by linarith [energy2D_sq m r 0]
  have hmet : quantumMetricYY lam m (r * Real.cos θ) (r * Real.sin θ) +
      berryConnY lam m (r * Real.cos θ) (r * Real.sin θ) ^ 2 =
      radMetricT lam m r * Real.cos θ ^ 2 + radMetricR lam m r * Real.sin θ ^ 2 := by
    simp only [quantumMetricYY_apply, berryConnY_apply, radMetricR, quantumMetricRR_apply,
      radMetricT, hEp]; field_simp; rw [hs, hr2]; ring
  have hAy : berryConnY lam m (r * Real.cos θ) (r * Real.sin θ) =
      radBerryFactor lam m r * Real.cos θ := by rw [berryConnY_apply, radBerryFactor, hEp]; ring
  have hn : ‖(Real.sin θ : ℂ) * w₁‖ ^ 2 = Real.sin θ ^ 2 * ‖w₁‖ ^ 2 := by
    rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [covarDispersionY_apply, hmet, hAy, hn, radCross_scale, radCross]; ring

private lemma hasDerivAt_radial_comp {v : ℝ × ℝ → ℂ} {v_rad v_rad' : ℝ → ℂ}
    (hv_eq : ∀ px py : ℝ, (px, py) ≠ (0, 0) → v (px, py) = v_rad √(px ^ 2 + py ^ 2))
    (hv : ∀ r ∈ Ioi (0 : ℝ), HasDerivAt v_rad (v_rad' r) r) {g : ℝ → ℝ × ℝ} {dg t : ℝ}
    (hgt : g t ≠ (0, 0)) (hg : ContinuousAt g t)
    (hsq : HasDerivAt (fun s ↦ √((g s).1 ^ 2 + (g s).2 ^ 2)) dg t) :
    HasDerivAt (fun s ↦ v (g s)) (dg • v_rad' √((g t).1 ^ 2 + (g t).2 ^ 2)) t := by
  have hpp : 0 < (g t).1 ^ 2 + (g t).2 ^ 2 := by
    rcases not_and_or.mp (mt Prod.ext_iff.mpr hgt) with h | h <;> positivity
  exact ((hv _ (Real.sqrt_pos.mpr hpp)).scomp t hsq).congr_of_eventuallyEq
    ((hg.eventually (isOpen_ne.mem_nhds hgt)).mono fun _ hs ↦ hv_eq _ _ hs)

/-- Partial `p_x`-derivative of a radially symmetric envelope `v(px, py) = v_rad √(px² + py²)`
away from the origin. -/
theorem hasDerivAt_radial_x {v : ℝ × ℝ → ℂ} {v_rad v_rad' : ℝ → ℂ}
    (hv_eq : ∀ px py : ℝ, (px, py) ≠ (0, 0) → v (px, py) = v_rad √(px ^ 2 + py ^ 2))
    (hv : ∀ r ∈ Ioi (0 : ℝ), HasDerivAt v_rad (v_rad' r) r) {px py : ℝ}
    (hp : (px, py) ≠ (0, 0)) : HasDerivAt (fun x : ℝ ↦ v (x, py))
      ((px / √(px ^ 2 + py ^ 2) : ℝ) • v_rad' √(px ^ 2 + py ^ 2)) px := by
  refine hasDerivAt_radial_comp hv_eq hv (g := fun x ↦ (x, py)) hp (by fun_prop) ?_
  have hpp : px ^ 2 + py ^ 2 ≠ 0 := fun h ↦ hp (by ext <;> nlinarith [sq_nonneg px, sq_nonneg py])
  convert HasDerivAt.sqrt ((hasDerivAt_pow 2 px).add_const (py ^ 2)) hpp using 1
  simp only [Nat.reduceSub, pow_one]; field_simp; ring

/-- Partial `p_y`-derivative of a radially symmetric envelope `v(px, py) = v_rad √(px² + py²)`
away from the origin. -/
theorem hasDerivAt_radial_y {v : ℝ × ℝ → ℂ} {v_rad v_rad' : ℝ → ℂ}
    (hv_eq : ∀ px py : ℝ, (px, py) ≠ (0, 0) → v (px, py) = v_rad √(px ^ 2 + py ^ 2))
    (hv : ∀ r ∈ Ioi (0 : ℝ), HasDerivAt v_rad (v_rad' r) r) {px py : ℝ}
    (hp : (px, py) ≠ (0, 0)) : HasDerivAt (fun y : ℝ ↦ v (px, y))
      ((py / √(px ^ 2 + py ^ 2) : ℝ) • v_rad' √(px ^ 2 + py ^ 2)) py := by
  refine hasDerivAt_radial_comp hv_eq hv (g := fun y ↦ (px, y)) hp (by fun_prop) ?_
  have hpp : px ^ 2 + py ^ 2 ≠ 0 := fun h ↦ hp (by ext <;> nlinarith [sq_nonneg px, sq_nonneg py])
  convert HasDerivAt.sqrt ((hasDerivAt_pow 2 py).const_add (px ^ 2)) hpp using 1
  simp only [Nat.reduceSub, pow_one]; field_simp; ring

private lemma polar_pt_ne_zero {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    (r * Real.cos θ, r * Real.sin θ) ≠ (0, 0) := fun h ↦ by
  have := congrArg (fun p : ℝ × ℝ ↦ p.1 ^ 2 + p.2 ^ 2) h
  exact hr.ne' (sq_eq_zero_iff.mp (by linear_combination this - r ^ 2 * Real.cos_sq_add_sin_sq θ))

private lemma radial_normSq_aesm {v_rad v_rad' : ℝ → ℂ}
    (hv : ∀ r ∈ Ioi (0 : ℝ), HasDerivAt v_rad (v_rad' r) r) :
    AEStronglyMeasurable (fun r : ℝ ↦ ‖v_rad r‖ ^ 2) (volume.restrict (Ioi 0)) ∧
      AEStronglyMeasurable v_rad (volume.restrict (Ioi 0)) ∧
      AEStronglyMeasurable v_rad' (volume.restrict (Ioi 0)) := by
  have hv0_ae : AEStronglyMeasurable v_rad (volume.restrict (Ioi 0)) :=
    (HasDerivAt.continuousOn hv).aestronglyMeasurable measurableSet_Ioi
  have hv1_ae : AEStronglyMeasurable v_rad' (volume.restrict (Ioi 0)) :=
    (measurable_deriv v_rad).aestronglyMeasurable.congr
      (ae_restrict_of_forall_mem measurableSet_Ioi fun r hr ↦ (hv r hr).deriv)
  exact ⟨(Continuous.pow continuous_norm 2).comp_aestronglyMeasurable hv0_ae, hv0_ae, hv1_ae⟩

private lemma integrableOn_rad_mul {C : ℝ} {f : ℝ → ℝ} {v_rad : ℝ → ℂ}
    (hv0 : IntegrableOn (fun r ↦ r * ‖v_rad r‖ ^ 2) (Ioi 0))
    (hf_ae : AEStronglyMeasurable f (volume.restrict (Ioi 0)))
    (hvn_ae : AEStronglyMeasurable (fun r ↦ ‖v_rad r‖ ^ 2) (volume.restrict (Ioi 0)))
    (hf0 : ∀ r ∈ Ioi (0 : ℝ), 0 ≤ f r) (hfC : ∀ r ∈ Ioi (0 : ℝ), f r ≤ C) :
    IntegrableOn (fun r ↦ r * f r * ‖v_rad r‖ ^ 2) (Ioi 0) := by
  refine (hv0.const_mul C).mono' ((continuous_id.aestronglyMeasurable.mul hf_ae).mul hvn_ae) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : 0 < r)
  have h1 := hf0 r hr; have h2 := hfC r hr; rw [Real.norm_of_nonneg (by positivity)]
  calc r * f r * ‖v_rad r‖ ^ 2 = f r * (r * ‖v_rad r‖ ^ 2) := by ring
    _ ≤ C * (r * ‖v_rad r‖ ^ 2) := mul_le_mul_of_nonneg_right h2 (by positivity)

private lemma integrableOn_radCross {lam m : ℝ} (hlam : 0 ≤ lam) (hm : 0 < m)
    {v_rad v_rad' : ℝ → ℂ} (hv : ∀ r ∈ Ioi (0 : ℝ), HasDerivAt v_rad (v_rad' r) r)
    (hv0 : IntegrableOn (fun r ↦ r * ‖v_rad r‖ ^ 2) (Ioi 0))
    (hv1 : IntegrableOn (fun r ↦ r * ‖v_rad' r‖ ^ 2) (Ioi 0)) :
    IntegrableOn (fun r ↦ r * radCross lam m r (v_rad r) (v_rad' r)) (Ioi 0) := by
  obtain ⟨_, hv0_ae, hv1_ae⟩ := radial_normSq_aesm hv
  have hc_ae : AEStronglyMeasurable (fun r ↦ radCross lam m r (v_rad r) (v_rad' r))
      (volume.restrict (Ioi 0)) := by
    simp_rw [radCross]
    exact Complex.continuous_re.comp_aestronglyMeasurable
      (((Complex.continuous_ofReal.comp_aestronglyMeasurable
        (continuous_radBerryFactor lam hm).aestronglyMeasurable).const_mul I).mul
        (((continuous_star.comp_aestronglyMeasurable hv0_ae).mul hv1_ae).sub
          (hv0_ae.mul (continuous_star.comp_aestronglyMeasurable hv1_ae))))
  refine ((hv0.add hv1).const_mul ((lam + 1) / m)).mono'
    (continuous_id.aestronglyMeasurable.mul hc_ae) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : 0 < r)
  simp only [Pi.add_apply, norm_mul, Real.norm_eq_abs, abs_of_pos hr]
  calc r * |radCross lam m r (v_rad r) (v_rad' r)|
      ≤ r * ((lam + 1) / m * (‖v_rad r‖ ^ 2 + ‖v_rad' r‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left (abs_radCross_le hlam hm hr.le _ _) hr.le
    _ = (lam + 1) / m * (r * ‖v_rad r‖ ^ 2 + r * ‖v_rad' r‖ ^ 2) := by ring

private lemma integral_radial_polar_quad {A B C : ℝ → ℝ}
    (hA : IntegrableOn (fun r ↦ r * A r) (Ioi 0)) (hB : IntegrableOn (fun r ↦ r * B r) (Ioi 0))
    (hC : IntegrableOn (fun r ↦ r * C r) (Ioi 0)) :
    ∫ p in polarCoord.target, p.1 * (A p.1 * Real.cos p.2 ^ 2 +
        B p.1 * Real.sin p.2 ^ 2 + C p.1 * (Real.sin p.2 * Real.cos p.2)) =
      Real.pi * ∫ r in Ioi (0 : ℝ), r * (A r + B r) := by
  rw [polarCoord_target]
  have hvol : (volume.restrict (Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi) : Measure (ℝ × ℝ)) =
      (volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioo (-Real.pi) Real.pi)) := by
    rw [Measure.volume_eq_prod ℝ ℝ, Measure.prod_restrict]
  have mk (g h : ℝ → ℝ) (hg : IntegrableOn (fun r ↦ r * g r) (Ioi 0)) (hh : Continuous h) :
      IntegrableOn (fun p : ℝ × ℝ ↦ (p.1 * g p.1) * h p.2)
        (Ioi 0 ×ˢ Ioo (-Real.pi) Real.pi) := by
    rw [IntegrableOn, hvol]
    exact hg.mul_prod (hh.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
  have i1 := mk A (fun θ ↦ Real.cos θ ^ 2) hA (by fun_prop)
  have i2 := mk B (fun θ ↦ Real.sin θ ^ 2) hB (by fun_prop)
  have i3 := mk C (fun θ ↦ Real.sin θ * Real.cos θ) hC (by fun_prop)
  have i12 : IntegrableOn (fun p : ℝ × ℝ ↦
      p.1 * A p.1 * Real.cos p.2 ^ 2 + p.1 * B p.1 * Real.sin p.2 ^ 2)
      (Ioi 0 ×ˢ Ioo (-Real.pi) Real.pi) :=
    (i1.add i2).congr_fun (fun _ _ ↦ rfl) (measurableSet_Ioi.prod measurableSet_Ioo)
  rw [show (fun p : ℝ × ℝ ↦ p.1 * (A p.1 * Real.cos p.2 ^ 2 + B p.1 * Real.sin p.2 ^ 2 +
        C p.1 * (Real.sin p.2 * Real.cos p.2))) = fun p : ℝ × ℝ ↦
      (p.1 * A p.1 * Real.cos p.2 ^ 2 + p.1 * B p.1 * Real.sin p.2 ^ 2) +
        p.1 * C p.1 * (Real.sin p.2 * Real.cos p.2) from funext fun _ ↦ by ring,
    integral_add i12 i3, integral_add i1 i2, Measure.volume_eq_prod ℝ ℝ,
    setIntegral_prod_mul (fun r ↦ r * A r) (fun θ ↦ Real.cos θ ^ 2),
    setIntegral_prod_mul (fun r ↦ r * B r) (fun θ ↦ Real.sin θ ^ 2),
    setIntegral_prod_mul (fun r ↦ r * C r) (fun θ ↦ Real.sin θ * Real.cos θ),
    setIntegral_Ioo_cos_sq, setIntegral_Ioo_sin_sq, setIntegral_Ioo_sin_mul_cos, mul_zero,
    add_zero, ← add_mul, ← integral_add hA hB,
    show (fun r ↦ r * A r + r * B r) = fun r ↦ r * (A r + B r) from funext fun _ ↦ by ring]; ring

private lemma integral_radial_polar_const (g : ℝ → ℝ) :
    ∫ p in polarCoord.target, p.1 * g p.1 = 2 * Real.pi * ∫ r in Ioi (0 : ℝ), r * g r := by
  rw [show (fun p : ℝ × ℝ ↦ p.1 * g p.1) = fun p ↦ (p.1 * g p.1) * 1 from
      funext fun _ ↦ (mul_one _).symm, polarCoord_target, Measure.volume_eq_prod ℝ ℝ,
    setIntegral_prod_mul (fun r ↦ r * g r) (fun _ : ℝ ↦ (1 : ℝ)), setIntegral_Ioo_one]; ring

/-- Polar-coordinate `L²` norm identity for radially symmetric envelopes:
`∫ p, ‖v p‖² = 2 π ∫_0^∞ r ‖v_rad r‖² dr`. -/
theorem integral_norm_sq_radial {v : ℝ × ℝ → ℂ} {v_rad : ℝ → ℂ}
    (hv_eq : ∀ px py : ℝ, (px, py) ≠ (0, 0) → v (px, py) = v_rad √(px ^ 2 + py ^ 2)) :
    ∫ p : ℝ × ℝ, ‖v p‖ ^ 2 = 2 * Real.pi * ∫ r in Ioi (0 : ℝ), r * ‖v_rad r‖ ^ 2 := by
  rw [← integral_comp_polarCoord_symm (fun p : ℝ × ℝ ↦ ‖v p‖ ^ 2)]
  simp_rw [smul_eq_mul]
  have hcongr : ∫ p in polarCoord.target, p.1 * ‖v (polarCoord.symm p)‖ ^ 2 =
      ∫ p in polarCoord.target, p.1 * ‖v_rad p.1‖ ^ 2 := by
    refine setIntegral_congr_fun polarCoord.open_target.measurableSet fun p hp ↦ ?_
    rw [polarCoord_target] at hp
    rw [polarCoord_symm_apply, hv_eq _ _ (polar_pt_ne_zero hp.1 p.2), polar_rad_norm hp.1.le]
  exact hcongr.trans (integral_radial_polar_const fun r ↦ ‖v_rad r‖ ^ 2)

private lemma radial_integrability_bundle {lam m : ℝ} (hlam : 0 ≤ lam) (hm : 0 < m)
    {v_rad v_rad' : ℝ → ℂ} (hv : ∀ r ∈ Ioi (0 : ℝ), HasDerivAt v_rad (v_rad' r) r)
    (hv0 : IntegrableOn (fun r ↦ r * ‖v_rad r‖ ^ 2) (Ioi 0))
    (hv1 : IntegrableOn (fun r ↦ r * ‖v_rad' r‖ ^ 2) (Ioi 0)) :
    IntegrableOn (fun r ↦ r * (‖v_rad' r‖ ^ 2 + radMetricR lam m r * ‖v_rad r‖ ^ 2)) (Ioi 0) ∧
      IntegrableOn (fun r ↦ r * (radMetricT lam m r * ‖v_rad r‖ ^ 2)) (Ioi 0) ∧
      IntegrableOn (fun r ↦ r * radCross lam m r (v_rad r) (v_rad' r)) (Ioi 0) := by
  obtain ⟨hv0n_ae, _, _⟩ := radial_normSq_aesm hv
  have hR := integrableOn_rad_mul (C := (lam + 1) * (lam + 2) / m ^ 2) hv0
    (continuous_radMetricR lam hm).aestronglyMeasurable hv0n_ae
    (fun r _ ↦ radMetricR_nonneg hlam hm r) fun r _ ↦ by
      linarith [radMetricR_add_radMetricT hm lam r, radMetricT_nonneg hlam hm r,
        truePotentialRP_le hlam hm r]
  have hT := integrableOn_rad_mul (C := (lam + 1) * (lam + 2) / m ^ 2) hv0
    (continuous_radMetricT lam hm).aestronglyMeasurable hv0n_ae
    (fun r _ ↦ radMetricT_nonneg hlam hm r) fun r _ ↦ by
      linarith [radMetricR_add_radMetricT hm lam r, radMetricR_nonneg hlam hm r,
        truePotentialRP_le hlam hm r]
  refine ⟨?_, ?_, integrableOn_radCross hlam hm hv hv0 hv1⟩
  · convert hv1.add hR using 1; funext r; simp only [Pi.add_apply]; ring
  · convert hT using 1; funext r; ring

private lemma integral_radial_polar_sum {F : ℝ × ℝ → ℝ} {A B C R : ℝ → ℝ}
    (hA : IntegrableOn (fun r ↦ r * A r) (Ioi 0))
    (hB : IntegrableOn (fun r ↦ r * B r) (Ioi 0))
    (hC : IntegrableOn (fun r ↦ r * C r) (Ioi 0))
    (hpol : ∀ p ∈ polarCoord.target, F (polarCoord.symm p) =
      A p.1 * Real.cos p.2 ^ 2 + B p.1 * Real.sin p.2 ^ 2 +
        C p.1 * (Real.sin p.2 * Real.cos p.2))
    (hAB : ∀ r, A r + B r = R r) :
    ∫ p : ℝ × ℝ, F p = Real.pi * ∫ r in Ioi (0 : ℝ), r * R r := by
  rw [← integral_comp_polarCoord_symm]
  simp_rw [smul_eq_mul]
  rw [setIntegral_congr_fun polarCoord.open_target.measurableSet
      (fun p hp ↦ by rw [hpol p hp]),
    integral_radial_polar_quad hA hB hC]
  simp_rw [hAB]

/-- Radial reduction of `∫ p, covarDispersionX lam m p.1 p.2 (v p) (∂_x v p)`. -/
theorem integral_radial_covarDispersionX {lam m : ℝ} (hlam : 0 ≤ lam) (hm : 0 < m)
    {v : ℝ × ℝ → ℂ} {v_rad v_rad' : ℝ → ℂ}
    (hv_eq : ∀ px py : ℝ, (px, py) ≠ (0, 0) → v (px, py) = v_rad √(px ^ 2 + py ^ 2))
    (hv : ∀ r ∈ Ioi (0 : ℝ), HasDerivAt v_rad (v_rad' r) r)
    (hv0 : IntegrableOn (fun r ↦ r * ‖v_rad r‖ ^ 2) (Ioi 0))
    (hv1 : IntegrableOn (fun r ↦ r * ‖v_rad' r‖ ^ 2) (Ioi 0)) :
    ∫ p : ℝ × ℝ, covarDispersionX lam m p.1 p.2 (v p) (deriv (fun x ↦ v (x, p.2)) p.1) =
      Real.pi * ∫ r in Ioi (0 : ℝ),
        r * (‖v_rad' r‖ ^ 2 + truePotentialXY lam m r * ‖v_rad r‖ ^ 2) := by
  obtain ⟨hR', hT', hC⟩ := radial_integrability_bundle hlam hm hv hv0 hv1
  refine integral_radial_polar_sum hR' hT' hC (fun p hp ↦ ?_) fun r ↦ ?_
  · rw [polarCoord_target] at hp; have hpt := polar_pt_ne_zero hp.1 p.2
    rw [polarCoord_symm_apply]; dsimp only
    rw [hv_eq _ _ hpt, polar_rad_norm hp.1.le, (hasDerivAt_radial_x hv_eq hv hpt).deriv,
      polar_rad_norm hp.1.le, mul_div_cancel_left₀ _ hp.1.ne', Complex.real_smul,
      covarDispersionX_polar hm]
  · rw [truePotentialXY_apply, ← radMetricR_add_radMetricT hm lam r]; ring

/-- Radial reduction of `∫ p, covarDispersionY lam m p.1 p.2 (v p) (∂_y v p)`. -/
theorem integral_radial_covarDispersionY {lam m : ℝ} (hlam : 0 ≤ lam) (hm : 0 < m)
    {v : ℝ × ℝ → ℂ} {v_rad v_rad' : ℝ → ℂ}
    (hv_eq : ∀ px py : ℝ, (px, py) ≠ (0, 0) → v (px, py) = v_rad √(px ^ 2 + py ^ 2))
    (hv : ∀ r ∈ Ioi (0 : ℝ), HasDerivAt v_rad (v_rad' r) r)
    (hv0 : IntegrableOn (fun r ↦ r * ‖v_rad r‖ ^ 2) (Ioi 0))
    (hv1 : IntegrableOn (fun r ↦ r * ‖v_rad' r‖ ^ 2) (Ioi 0)) :
    ∫ p : ℝ × ℝ, covarDispersionY lam m p.1 p.2 (v p) (deriv (fun y ↦ v (p.1, y)) p.2) =
      Real.pi * ∫ r in Ioi (0 : ℝ),
        r * (‖v_rad' r‖ ^ 2 + truePotentialXY lam m r * ‖v_rad r‖ ^ 2) := by
  obtain ⟨hR', hT', hC⟩ := radial_integrability_bundle hlam hm hv hv0 hv1
  have hC_neg : IntegrableOn (fun r ↦ r * (-radCross lam m r (v_rad r) (v_rad' r))) (Ioi 0) := by
    convert hC.neg using 1; funext r; simp only [Pi.neg_apply]; ring
  refine integral_radial_polar_sum hT' hR' hC_neg (fun p hp ↦ ?_) fun r ↦ ?_
  · rw [polarCoord_target] at hp; have hpt := polar_pt_ne_zero hp.1 p.2
    rw [polarCoord_symm_apply]; dsimp only
    rw [hv_eq _ _ hpt, polar_rad_norm hp.1.le, (hasDerivAt_radial_y hv_eq hv hpt).deriv,
      polar_rad_norm hp.1.le, mul_div_cancel_left₀ _ hp.1.ne', Complex.real_smul,
      covarDispersionY_polar hm]; ring
  · rw [truePotentialXY_apply, ← radMetricR_add_radMetricT hm lam r]; ring

/-- Radial reduction of `x`-dispersion `∫ p, ∑' n, ∑ a, ‖∂_x (v f_n^a)‖²`. -/
theorem integral_radial_dispX {lam m : ℝ} (hlam : 0 ≤ lam) (hm : 0 < m)
    {v : ℝ × ℝ → ℂ} {v_rad v_rad' : ℝ → ℂ}
    (hv_eq : ∀ px py : ℝ, (px, py) ≠ (0, 0) → v (px, py) = v_rad √(px ^ 2 + py ^ 2))
    (hv : ∀ r ∈ Ioi (0 : ℝ), HasDerivAt v_rad (v_rad' r) r)
    (hv0 : IntegrableOn (fun r ↦ r * ‖v_rad r‖ ^ 2) (Ioi 0))
    (hv1 : IntegrableOn (fun r ↦ r * ‖v_rad' r‖ ^ 2) (Ioi 0)) :
    ∫ p : ℝ × ℝ, ∑' n : ℕ, ∑ a : Fin 3,
        ‖deriv (fun x : ℝ ↦ v (x, p.2) * anyonWavefunction lam m x p.2 n a) p.1‖ ^ 2 =
      Real.pi * ∫ r in Ioi (0 : ℝ),
        r * (‖v_rad' r‖ ^ 2 + truePotentialXY lam m r * ‖v_rad r‖ ^ 2) := by
  rw [← integral_radial_covarDispersionX hlam hm hv_eq hv hv0 hv1,
    ← integral_comp_polarCoord_symm, ← integral_comp_polarCoord_symm]
  refine setIntegral_congr_fun polarCoord.open_target.measurableSet fun p hp ↦ ?_
  rw [polarCoord_target] at hp; rw [polarCoord_symm_apply]; dsimp only
  have hdx := hasDerivAt_radial_x hv_eq hv (polar_pt_ne_zero hp.1 p.2)
  rw [(hasSum_norm_sq_derivX_mul_anyonWavefunction hlam hm hdx).tsum_eq, hdx.deriv]

/-- Radial reduction of `y`-dispersion `∫ p, ∑' n, ∑ a, ‖∂_y (v f_n^a)‖²`. -/
theorem integral_radial_dispY {lam m : ℝ} (hlam : 0 ≤ lam) (hm : 0 < m)
    {v : ℝ × ℝ → ℂ} {v_rad v_rad' : ℝ → ℂ}
    (hv_eq : ∀ px py : ℝ, (px, py) ≠ (0, 0) → v (px, py) = v_rad √(px ^ 2 + py ^ 2))
    (hv : ∀ r ∈ Ioi (0 : ℝ), HasDerivAt v_rad (v_rad' r) r)
    (hv0 : IntegrableOn (fun r ↦ r * ‖v_rad r‖ ^ 2) (Ioi 0))
    (hv1 : IntegrableOn (fun r ↦ r * ‖v_rad' r‖ ^ 2) (Ioi 0)) :
    ∫ p : ℝ × ℝ, ∑' n : ℕ, ∑ a : Fin 3,
        ‖deriv (fun y : ℝ ↦ v (p.1, y) * anyonWavefunction lam m p.1 y n a) p.2‖ ^ 2 =
      Real.pi * ∫ r in Ioi (0 : ℝ),
        r * (‖v_rad' r‖ ^ 2 + truePotentialXY lam m r * ‖v_rad r‖ ^ 2) := by
  rw [← integral_radial_covarDispersionY hlam hm hv_eq hv hv0 hv1,
    ← integral_comp_polarCoord_symm, ← integral_comp_polarCoord_symm]
  refine setIntegral_congr_fun polarCoord.open_target.measurableSet fun p hp ↦ ?_
  rw [polarCoord_target] at hp; rw [polarCoord_symm_apply]; dsimp only
  have hdy := hasDerivAt_radial_y hv_eq hv (polar_pt_ne_zero hp.1 p.2)
  rw [(hasSum_norm_sq_derivY_mul_anyonWavefunction hlam hm hdy).tsum_eq, hdy.deriv]

/-- Radial reduction of total radial dispersion `Δr²` numerator. -/
theorem integral_radial_dispR {lam m : ℝ} (hlam : 0 ≤ lam) (hm : 0 < m)
    {v : ℝ × ℝ → ℂ} {v_rad v_rad' : ℝ → ℂ}
    (hv_eq : ∀ px py : ℝ, (px, py) ≠ (0, 0) → v (px, py) = v_rad √(px ^ 2 + py ^ 2))
    (hv : ∀ r ∈ Ioi (0 : ℝ), HasDerivAt v_rad (v_rad' r) r)
    (_hv0 : IntegrableOn (fun r ↦ r * ‖v_rad r‖ ^ 2) (Ioi 0))
    (_hv1 : IntegrableOn (fun r ↦ r * ‖v_rad' r‖ ^ 2) (Ioi 0)) :
    ∫ p : ℝ × ℝ, ∑' n : ℕ, ∑ a : Fin 3,
        (‖deriv (fun x : ℝ ↦ v (x, p.2) * anyonWavefunction lam m x p.2 n a) p.1‖ ^ 2 +
          ‖deriv (fun y : ℝ ↦ v (p.1, y) * anyonWavefunction lam m p.1 y n a) p.2‖ ^ 2) =
      2 * Real.pi * ∫ r in Ioi (0 : ℝ),
        r * (‖v_rad' r‖ ^ 2 + truePotentialRP lam m r * ‖v_rad r‖ ^ 2) := by
  rw [← integral_comp_polarCoord_symm]
  simp_rw [smul_eq_mul]
  rw [setIntegral_congr_fun polarCoord.open_target.measurableSet (fun p hp ↦ ?_),
    integral_radial_polar_const]
  rw [polarCoord_target] at hp; have hr := hp.1; have hpt := polar_pt_ne_zero hr p.2
  rw [polarCoord_symm_apply]; dsimp only
  have hdx := hasDerivAt_radial_x hv_eq hv hpt; have hdy := hasDerivAt_radial_y hv_eq hv hpt
  rw [(hasSum_norm_sq_grad_mul_anyonWavefunction hlam hm hdx hdy).tsum_eq, hv_eq _ _ hpt,
    polar_rad_norm hr.le, mul_div_cancel_left₀ _ hr.ne', mul_div_cancel_left₀ _ hr.ne',
    Complex.real_smul, Complex.real_smul, covarDispersionX_polar hm, covarDispersionY_polar hm,
    ← radMetricR_add_radMetricT hm lam p.1]
  calc _ = p.1 * ((‖v_rad' p.1‖ ^ 2 + (radMetricR lam m p.1 + radMetricT lam m p.1) *
        ‖v_rad p.1‖ ^ 2) * (Real.cos p.2 ^ 2 + Real.sin p.2 ^ 2)) := by ring
    _ = _ := by rw [Real.cos_sq_add_sin_sq p.2, mul_one]

/-- Angular symmetry equivalence: `Δx²_num = Δy²_num = (1 / 2) * Δr²_num` for radial `v`. -/
theorem integral_radial_dispX_eq_dispY_eq_half_dispR {lam m : ℝ} (hlam : 0 ≤ lam) (hm : 0 < m)
    {v : ℝ × ℝ → ℂ} {v_rad v_rad' : ℝ → ℂ}
    (hv_eq : ∀ px py : ℝ, (px, py) ≠ (0, 0) → v (px, py) = v_rad √(px ^ 2 + py ^ 2))
    (hv : ∀ r ∈ Ioi (0 : ℝ), HasDerivAt v_rad (v_rad' r) r)
    (hv0 : IntegrableOn (fun r ↦ r * ‖v_rad r‖ ^ 2) (Ioi 0))
    (hv1 : IntegrableOn (fun r ↦ r * ‖v_rad' r‖ ^ 2) (Ioi 0)) :
    (∫ p : ℝ × ℝ, ∑' n : ℕ, ∑ a : Fin 3,
        ‖deriv (fun x : ℝ ↦ v (x, p.2) * anyonWavefunction lam m x p.2 n a) p.1‖ ^ 2) =
      (∫ p : ℝ × ℝ, ∑' n : ℕ, ∑ a : Fin 3,
        ‖deriv (fun y : ℝ ↦ v (p.1, y) * anyonWavefunction lam m p.1 y n a) p.2‖ ^ 2) ∧
      (∫ p : ℝ × ℝ, ∑' n : ℕ, ∑ a : Fin 3,
        ‖deriv (fun x : ℝ ↦ v (x, p.2) * anyonWavefunction lam m x p.2 n a) p.1‖ ^ 2) =
      (1 / 2 : ℝ) * ∫ p : ℝ × ℝ, ∑' n : ℕ, ∑ a : Fin 3,
        (‖deriv (fun x : ℝ ↦ v (x, p.2) * anyonWavefunction lam m x p.2 n a) p.1‖ ^ 2 +
          ‖deriv (fun y : ℝ ↦ v (p.1, y) * anyonWavefunction lam m p.1 y n a) p.2‖ ^ 2) := by
  rw [integral_radial_dispX hlam hm hv_eq hv hv0 hv1,
    integral_radial_dispY hlam hm hv_eq hv hv0 hv1,
    integral_radial_dispR hlam hm hv_eq hv hv0 hv1]
  exact ⟨rfl, by simp only [truePotentialXY_apply]; ring⟩

/-! ## Canonical Normalized 2D Anyon Dispersions -/

/-- Total 2D momentum normalization constant `N²(v) = ∫ ‖v(p)‖² d²p`. -/
def anyonNormSq (v : ℝ × ℝ → ℂ) : ℝ := ∫ p : ℝ × ℝ, ‖v p‖ ^ 2

theorem anyonNormSq_def : anyonNormSq = fun v ↦ ∫ p : ℝ × ℝ, ‖v p‖ ^ 2 := by
  funext _; rw [anyonNormSq]

@[simp] theorem anyonNormSq_apply (v : ℝ × ℝ → ℂ) : anyonNormSq v = ∫ p : ℝ × ℝ, ‖v p‖ ^ 2 := by
  rw [anyonNormSq]

/-- Exact normalized `x`-coordinate dispersion `Δx²(v)` for the Jackiw-Nair anyon. -/
def anyonDispersionX (lam m : ℝ) (v : ℝ × ℝ → ℂ) : ℝ :=
  (∫ p : ℝ × ℝ, covarDispersionX lam m p.1 p.2 (v p) (deriv (fun x ↦ v (x, p.2)) p.1)) /
    anyonNormSq v

theorem anyonDispersionX_def : anyonDispersionX = fun lam m v ↦
    (∫ p : ℝ × ℝ, covarDispersionX lam m p.1 p.2 (v p) (deriv (fun x ↦ v (x, p.2)) p.1)) /
      anyonNormSq v := by
  funext _ _ _; rw [anyonDispersionX]

@[simp] theorem anyonDispersionX_apply (lam m : ℝ) (v : ℝ × ℝ → ℂ) :
    anyonDispersionX lam m v =
      (∫ p : ℝ × ℝ, covarDispersionX lam m p.1 p.2 (v p) (deriv (fun x ↦ v (x, p.2)) p.1)) /
        anyonNormSq v := by
  rw [anyonDispersionX]

/-- Exact normalized `y`-coordinate dispersion `Δy²(v)` for the Jackiw-Nair anyon. -/
def anyonDispersionY (lam m : ℝ) (v : ℝ × ℝ → ℂ) : ℝ :=
  (∫ p : ℝ × ℝ, covarDispersionY lam m p.1 p.2 (v p) (deriv (fun y ↦ v (p.1, y)) p.2)) /
    anyonNormSq v

theorem anyonDispersionY_def : anyonDispersionY = fun lam m v ↦
    (∫ p : ℝ × ℝ, covarDispersionY lam m p.1 p.2 (v p) (deriv (fun y ↦ v (p.1, y)) p.2)) /
      anyonNormSq v := by
  funext _ _ _; rw [anyonDispersionY]

@[simp] theorem anyonDispersionY_apply (lam m : ℝ) (v : ℝ × ℝ → ℂ) :
    anyonDispersionY lam m v =
      (∫ p : ℝ × ℝ, covarDispersionY lam m p.1 p.2 (v p) (deriv (fun y ↦ v (p.1, y)) p.2)) /
        anyonNormSq v := by
  rw [anyonDispersionY]

/-- Exact normalized radial coordinate dispersion `Δr²(v) = Δx²(v) + Δy²(v)`. -/
def anyonDispersionR (lam m : ℝ) (v : ℝ × ℝ → ℂ) : ℝ :=
  anyonDispersionX lam m v + anyonDispersionY lam m v

theorem anyonDispersionR_def :
    anyonDispersionR = fun lam m v ↦ anyonDispersionX lam m v + anyonDispersionY lam m v := by
  funext _ _ _; rw [anyonDispersionR]

@[simp] theorem anyonDispersionR_apply (lam m : ℝ) (v : ℝ × ℝ → ℂ) :
    anyonDispersionR lam m v = anyonDispersionX lam m v + anyonDispersionY lam m v := by
  rw [anyonDispersionR]

/-- Equivalence of `anyonDispersionX` with the `ℓ²`-mode sum `∑' n, ∑ a, ‖∂_x (v f_n^a)‖²`
whenever `v` is partially `x`-differentiable everywhere. -/
theorem anyonDispersionX_eq_tsum {lam m : ℝ} (hlam : 0 ≤ lam) (hm : 0 < m)
    {v : ℝ × ℝ → ℂ} (hdx : ∀ px py : ℝ, DifferentiableAt ℝ (fun x ↦ v (x, py)) px) :
    anyonDispersionX lam m v =
      (∫ p : ℝ × ℝ, ∑' n : ℕ, ∑ a : Fin 3,
          ‖deriv (fun x : ℝ ↦ v (x, p.2) * anyonWavefunction lam m x p.2 n a) p.1‖ ^ 2) /
        anyonNormSq v := by
  rw [anyonDispersionX_apply]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
  exact (hasSum_norm_sq_derivX_mul_anyonWavefunction hlam hm (hdx p.1 p.2).hasDerivAt).tsum_eq.symm

/-- Equivalence of `anyonDispersionY` with the `ℓ²`-mode sum `∑' n, ∑ a, ‖∂_y (v f_n^a)‖²`
whenever `v` is partially `y`-differentiable everywhere. -/
theorem anyonDispersionY_eq_tsum {lam m : ℝ} (hlam : 0 ≤ lam) (hm : 0 < m)
    {v : ℝ × ℝ → ℂ} (hdy : ∀ px py : ℝ, DifferentiableAt ℝ (fun y ↦ v (px, y)) py) :
    anyonDispersionY lam m v =
      (∫ p : ℝ × ℝ, ∑' n : ℕ, ∑ a : Fin 3,
          ‖deriv (fun y : ℝ ↦ v (p.1, y) * anyonWavefunction lam m p.1 y n a) p.2‖ ^ 2) /
        anyonNormSq v := by
  rw [anyonDispersionY_apply]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
  exact (hasSum_norm_sq_derivY_mul_anyonWavefunction hlam hm (hdy p.1 p.2).hasDerivAt).tsum_eq.symm

/-- Radial formula for `anyonDispersionX`, `anyonDispersionY`, and `anyonDispersionR`. -/
theorem anyonDispersion_radial {lam m : ℝ} (hlam : 0 ≤ lam) (hm : 0 < m)
    {v : ℝ × ℝ → ℂ} {v_rad v_rad' : ℝ → ℂ}
    (hv_eq : ∀ px py : ℝ, (px, py) ≠ (0, 0) → v (px, py) = v_rad √(px ^ 2 + py ^ 2))
    (hv : ∀ r ∈ Ioi (0 : ℝ), HasDerivAt v_rad (v_rad' r) r)
    (hv0 : IntegrableOn (fun r ↦ r * ‖v_rad r‖ ^ 2) (Ioi 0))
    (hv1 : IntegrableOn (fun r ↦ r * ‖v_rad' r‖ ^ 2) (Ioi 0)) :
    anyonDispersionX lam m v =
        (∫ r in Ioi (0 : ℝ), r * (‖v_rad' r‖ ^ 2 + truePotentialXY lam m r * ‖v_rad r‖ ^ 2)) /
          (2 * ∫ r in Ioi (0 : ℝ), r * ‖v_rad r‖ ^ 2) ∧
      anyonDispersionY lam m v = anyonDispersionX lam m v ∧
      anyonDispersionR lam m v =
        (∫ r in Ioi (0 : ℝ), r * (‖v_rad' r‖ ^ 2 + truePotentialRP lam m r * ‖v_rad r‖ ^ 2)) /
          (∫ r in Ioi (0 : ℝ), r * ‖v_rad r‖ ^ 2) := by
  have hx := integral_radial_covarDispersionX hlam hm hv_eq hv hv0 hv1
  have hy := integral_radial_covarDispersionY hlam hm hv_eq hv hv0 hv1
  have hn := integral_norm_sq_radial hv_eq
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hx_eq : anyonDispersionX lam m v =
      (∫ r in Ioi (0 : ℝ), r * (‖v_rad' r‖ ^ 2 + truePotentialXY lam m r * ‖v_rad r‖ ^ 2)) /
        (2 * ∫ r in Ioi (0 : ℝ), r * ‖v_rad r‖ ^ 2) := by
    rw [anyonDispersionX_apply, anyonNormSq_apply, hx, hn]
    field_simp
  have hy_eq : anyonDispersionY lam m v = anyonDispersionX lam m v := by
    rw [anyonDispersionY_apply, anyonDispersionX_apply, anyonNormSq_apply, hy, hx]
  refine ⟨hx_eq, hy_eq, ?_⟩
  rw [anyonDispersionR_apply, hy_eq, hx_eq]; simp_rw [truePotentialXY_apply]
  ring

/-! ## Explicit Discrepancy Disproofs -/

/-- The printed radial potential differs from `truePotentialRP` by an exact factor of `2`. -/
theorem paperPotentialRP_eq_two_mul_true {lam m p : ℝ} (hm : 0 < m) (hp : p ≠ 0) :
    paperPotentialRP lam m p = 2 * truePotentialRP lam m p := by
  rw [paperPotentialRP_apply, truePotentialRP_apply]
  have hE := (energy2D_pos hm p 0).ne'; have hEadd := (energy2D_add_pos hm p 0).ne'
  have hp2 : p ^ 2 = energy2D m p 0 ^ 2 - m ^ 2 := by linarith [energy2D_sq m p 0]
  field_simp [hm.ne']; rw [hp2]; ring

/-- The printed Cartesian `x`-potential omits `-m² p_y² / (2 E² (p_x² + p_y²)²)` relative to
`g_{xx} + A_x²`. -/
theorem paperPotentialXY_diff_true {lam m px py : ℝ} (hm : 0 < m) (hp : px ≠ 0 ∨ py ≠ 0) :
    paperPotentialXY lam m px py = (quantumMetricXX lam m px py + berryConnX lam m px py ^ 2) -
      m ^ 2 * py ^ 2 / (2 * energy2D m px py ^ 2 * (px ^ 2 + py ^ 2) ^ 2) := by
  rw [paperPotentialXY_apply, quantumMetricXX_apply, berryConnX_apply]
  have hpp : px ^ 2 + py ^ 2 ≠ 0 := by rcases hp with h | h <;> positivity
  have hE := (energy2D_pos hm px py).ne'; have hEadd := (energy2D_add_pos hm px py).ne'
  have hpy : py ^ 2 = energy2D m px py ^ 2 - m ^ 2 - px ^ 2 := by linarith [energy2D_sq m px py]
  field_simp [hm.ne']; rw [hpy]; ring

/-- Along `p_x = 0, p_y = p ≠ 0`, `paperPotentialXY` drops `-m² / (2 E² p²)`. -/
theorem paperPotentialXY_zero_diff_true {lam m p : ℝ} (hm : 0 < m) (hp : p ≠ 0) :
    paperPotentialXY lam m 0 p = (quantumMetricXX lam m 0 p + berryConnX lam m 0 p ^ 2) -
      m ^ 2 / (2 * energy2D m 0 p ^ 2 * p ^ 2) := by
  rw [paperPotentialXY_diff_true hm (Or.inr hp)]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
  have hp0 : p ≠ 0 := hp; field_simp

/-- The printed radial `x`/`y`-potential drops `-m² / (2 E² p²)` relative to `truePotentialXY`. -/
theorem paperPotentialXYRadial_diff_true {lam m p : ℝ} (hm : 0 < m) (hp : p ≠ 0) :
    paperPotentialXYRadial lam m p =
      truePotentialXY lam m p - m ^ 2 / (2 * energy2D m p 0 ^ 2 * p ^ 2) := by
  rw [paperPotentialXYRadial_apply, truePotentialXY_apply, truePotentialRP_apply]
  have hE := (energy2D_pos hm p 0).ne'; have hEadd := (energy2D_add_pos hm p 0).ne'
  have hp2 : p ^ 2 = energy2D m p 0 ^ 2 - m ^ 2 := by linarith [energy2D_sq m p 0]
  field_simp [hm.ne']; rw [hp2]; ring

/-- Exact negativity threshold for `paperPotentialXY 0 1 0 p`: negative iff `p² < 7 / 9`. -/
theorem paperPotentialXY_neg_iff {p : ℝ} (hp : p ≠ 0) :
    paperPotentialXY 0 1 0 p < 0 ↔ p ^ 2 < 7 / 9 := by
  rw [paperPotentialXY_apply]
  have hEpos := energy2D_pos zero_lt_one 0 p
  have hEsq : energy2D 1 0 p ^ 2 = 1 + p ^ 2 := by linarith [energy2D_sq 1 0 p]
  have hden : 0 < 2 * energy2D 1 0 p * p ^ 2 := by positivity
  rw [show 1 / (2 * (0 ^ 2 + p ^ 2) ^ 2) * ((0 ^ 2 + p ^ 2) * 0 ^ 2 *
      (1 ^ 2 + 0 * energy2D 1 0 p ^ 2) / energy2D 1 0 p ^ 4 + (0 ^ 2 + p ^ 2 - 0 ^ 2) *
      (3 + 4 * 0 * (0 - 2) + 4 * (0 - 1) * (1 / energy2D 1 0 p - 0 * energy2D 1 0 p / 1) +
        0 * (1 + 2 * 0) * (0 ^ 2 + p ^ 2) / 1 ^ 2)) =
      (3 * energy2D 1 0 p - 4) / (2 * energy2D 1 0 p * p ^ 2) by field_simp; ring, div_neg_iff]
  constructor
  · rintro (⟨_, h2⟩ | ⟨h1, _⟩)
    · linarith
    · have : energy2D 1 0 p < 4 / 3 := by linarith
      nlinarith
  · intro hp2; refine Or.inr ⟨?_, hden⟩
    have hE2 : energy2D 1 0 p ^ 2 < (4 / 3) ^ 2 := by linarith
    have : energy2D 1 0 p < 4 / 3 := by nlinarith
    linarith

/-- Explicit negative witness for `paperPotentialXY` at `λ = 0, m = 1, p_x = 0, p_y = 3 / 4`:
`paperPotentialXY = -(8 / 45) < 0` while `∑_{n,a} ‖∂_x f_n^a‖² = 88 / 225 > 0`. -/
theorem paperPotentialXY_neg_witness :
    paperPotentialXY 0 1 0 (3 / 4) = -(8 / 45) ∧ paperPotentialXY 0 1 0 (3 / 4) < 0 ∧
      (∑' n : ℕ, ∑ a : Fin 3, ‖anyonWavefunctionDerivX 0 1 0 (3 / 4) n a‖ ^ 2) = 88 / 225 ∧
      0 < ∑' n : ℕ, ∑ a : Fin 3, ‖anyonWavefunctionDerivX 0 1 0 (3 / 4) n a‖ ^ 2 := by
  have hE : energy2D 1 0 (3 / 4) = 5 / 4 := by
    rw [energy2D_apply, show (1 : ℝ) ^ 2 + 0 ^ 2 + (3 / 4) ^ 2 = (5 / 4) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hpap : paperPotentialXY 0 1 0 (3 / 4) = -(8 / 45) := by
    rw [paperPotentialXY_apply, hE]; norm_num
  have hts : (∑' n : ℕ, ∑ a : Fin 3, ‖anyonWavefunctionDerivX 0 1 0 (3 / 4) n a‖ ^ 2) =
      88 / 225 := by
    rw [(hasSum_norm_sq_derivX_anyonWavefunction le_rfl zero_lt_one 0 (3 / 4)).tsum_eq,
      quantumMetricXX_apply, berryConnX_apply, hE]; norm_num
  exact ⟨hpap, by linarith, hts, by linarith⟩

/-- Explicit negative witness for `paperPotentialXYRadial` at `λ = 0, m = 1, p = 7 / 24`:
`paperPotentialXYRadial < 0` while `0 < truePotentialXY`. -/
theorem paperPotentialXYRadial_neg_witness :
    paperPotentialXYRadial 0 1 (7 / 24) < 0 ∧ 0 < truePotentialXY 0 1 (7 / 24) := by
  have hE : energy2D 1 (7 / 24) 0 = 25 / 24 := by
    rw [energy2D_apply, show (1 : ℝ) ^ 2 + (7 / 24) ^ 2 + 0 ^ 2 = (25 / 24) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  rw [paperPotentialXYRadial_apply, truePotentialXY_apply, truePotentialRP_apply, hE]
  exact ⟨by norm_num, by norm_num⟩

end Papers.arxiv_2107_09342

end

end
