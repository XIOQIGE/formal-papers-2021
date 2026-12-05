module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bassel Al Homssi, Akram Al-Hourani,
   "Optimal Beamwidth and Altitude for Maximal Uplink Coverage in Satellite Networks",
   arXiv:2110.06649 (v1), https://arxiv.org/abs/2110.06649, DOI:
   https://doi.org/10.1109/LWC.2022.3143498. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Sphere.Cap
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Satellite Constellation Geometry and Contact Angle Distribution

This module formalizes Section II.A (`\label{Sec_Model}`, Geometric Model) and the schematic
beamwidth regimes (`\label{Fig_Schematic}`, Diagrams 1--3) of Al Homssi and Al-Hourani
(`arXiv:2110.06649v1`).

## Main declarations

- `orbitRatio`: the Earth-to-orbit radius ratio $\alpha = R_\oplus / (R_\oplus + h)$.
- `horizonBeamwidth`: the horizon-limiting satellite beamwidth
  $\psi_{\mathrm{o}} = 2 \arcsin \alpha$.
- `deviceEquivBeamwidth`: the satellite-centric beamwidth equivalent to user beamwidth
  $\psi_{\mathrm{t}}$.
- `effectiveBeamwidth`: the effective satellite-centric beamwidth (Equation (1)).
- `maxZenithAngle`: the maximum Earth-centered zenith angle $\varphi_{\mathrm{m}}$ (Equation (2)).
- `slantDistSq`: the squared slant distance via the law of cosines.
- `effectiveFootprint` and `sphericalCapArea`: the spherical cap footprint and its surface area.
- `contactAngleCDF` and `contactAnglePDF`: the contact angle CDF (Equation (3)) and PDF
  (Equation (4)).

## Source correspondence

- `SatelliteOptimizationUplink.tex`, `\label{Fig_Schematic}` (Diagrams 1--3) and `\label{Sec_Model}`
  (Geometric Model, Equations (1)--(4)).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2110_06649

open Real Set MeasureTheory

/-! ### Orbit Ratio and Effective Beamwidth (Equation 1) -/

/-- The Earth-to-orbit radius ratio $\alpha = R_\oplus / (R_\oplus + h)$. -/
noncomputable def orbitRatio (R h : ℝ) : ℝ :=
  R / (R + h)

lemma orbitRatio_def (R h : ℝ) :
    orbitRatio R h = R / (R + h) := by
  unfold orbitRatio
  rfl

lemma orbitRatio_pos {R h : ℝ} (hR : 0 < R) (hh : 0 < h) :
    0 < orbitRatio R h := by
  rw [orbitRatio_def]
  exact div_pos hR (by linarith)

lemma orbitRatio_lt_one {R h : ℝ} (hR : 0 < R) (hh : 0 < h) :
    orbitRatio R h < 1 := by
  rw [orbitRatio_def, div_lt_one (by linarith)]
  linarith

lemma orbitRatio_mem_Ioo {R h : ℝ} (hR : 0 < R) (hh : 0 < h) :
    orbitRatio R h ∈ Ioo 0 1 :=
  ⟨orbitRatio_pos hR hh, orbitRatio_lt_one hR hh⟩

lemma continuousOn_orbitRatio {R : ℝ} (hR : 0 < R) :
    ContinuousOn (orbitRatio R) (Ioi 0) := by
  unfold orbitRatio
  refine continuousOn_const.div (continuousOn_const.add continuousOn_id) ?_
  intro h hh
  have : 0 < h := hh
  linarith

/-- The horizon-limiting satellite beamwidth $\psi_{\mathrm{o}} = 2 \arcsin \alpha$. -/
noncomputable def horizonBeamwidth (R h : ℝ) : ℝ :=
  2 * Real.arcsin (orbitRatio R h)

lemma horizonBeamwidth_def (R h : ℝ) :
    horizonBeamwidth R h = 2 * Real.arcsin (orbitRatio R h) := by
  unfold horizonBeamwidth
  rfl

lemma horizonBeamwidth_pos {R h : ℝ} (hR : 0 < R) (hh : 0 < h) :
    0 < horizonBeamwidth R h := by
  rw [horizonBeamwidth_def]
  have hpos : 0 < Real.arcsin (orbitRatio R h) :=
    Real.arcsin_pos.mpr (orbitRatio_pos hR hh)
  linarith

lemma horizonBeamwidth_lt_pi {R h : ℝ} (hR : 0 < R) (hh : 0 < h) :
    horizonBeamwidth R h < Real.pi := by
  rw [horizonBeamwidth_def]
  have hlt : Real.arcsin (orbitRatio R h) < Real.pi / 2 :=
    Real.arcsin_lt_pi_div_two.mpr (orbitRatio_lt_one hR hh)
  linarith

lemma sin_half_horizonBeamwidth {R h : ℝ} (hR : 0 < R) (hh : 0 < h) :
    Real.sin (horizonBeamwidth R h / 2) = orbitRatio R h := by
  rw [horizonBeamwidth_def]
  have hhalf : 2 * Real.arcsin (orbitRatio R h) / 2 = Real.arcsin (orbitRatio R h) := by ring
  rw [hhalf]
  exact Real.sin_arcsin (by linarith [orbitRatio_pos hR hh]) (le_of_lt (orbitRatio_lt_one hR hh))

/-- The satellite-centric beamwidth $2 \arcsin(\alpha \sin(\psi_{\mathrm{t}}/2))$ equivalent to the
ground user terminal beamwidth $\psi_{\mathrm{t}}$, derived via the law of sines. -/
noncomputable def deviceEquivBeamwidth (R h ψ_t : ℝ) : ℝ :=
  2 * Real.arcsin (orbitRatio R h * Real.sin (ψ_t / 2))

lemma deviceEquivBeamwidth_def (R h ψ_t : ℝ) :
    deviceEquivBeamwidth R h ψ_t = 2 * Real.arcsin (orbitRatio R h * Real.sin (ψ_t / 2)) := by
  unfold deviceEquivBeamwidth
  rfl

lemma deviceEquivBeamwidth_nonneg {R h ψ_t : ℝ} (hR : 0 < R) (hh : 0 < h)
    (hψ0 : 0 ≤ ψ_t) (hψπ : ψ_t ≤ Real.pi) :
    0 ≤ deviceEquivBeamwidth R h ψ_t := by
  rw [deviceEquivBeamwidth_def]
  have hsin : 0 ≤ Real.sin (ψ_t / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hprod : 0 ≤ orbitRatio R h * Real.sin (ψ_t / 2) :=
    mul_nonneg (le_of_lt (orbitRatio_pos hR hh)) hsin
  have harc : 0 ≤ Real.arcsin (orbitRatio R h * Real.sin (ψ_t / 2)) :=
    Real.arcsin_nonneg.mpr hprod
  linarith

lemma deviceEquivBeamwidth_le_horizon {R h ψ_t : ℝ} (hR : 0 < R) (hh : 0 < h) :
    deviceEquivBeamwidth R h ψ_t ≤ horizonBeamwidth R h := by
  rw [deviceEquivBeamwidth_def, horizonBeamwidth_def]
  have hsin : Real.sin (ψ_t / 2) ≤ 1 := Real.sin_le_one _
  have hprod : orbitRatio R h * Real.sin (ψ_t / 2) ≤ orbitRatio R h :=
    mul_le_of_le_one_right (le_of_lt (orbitRatio_pos hR hh)) hsin
  have harc := Real.arcsin_le_arcsin hprod
  linarith

lemma deviceEquivBeamwidth_eq_horizon_of_pi (R h : ℝ) :
    deviceEquivBeamwidth R h Real.pi = horizonBeamwidth R h := by
  rw [deviceEquivBeamwidth_def, horizonBeamwidth_def, Real.sin_pi_div_two, mul_one]

lemma sin_half_deviceEquivBeamwidth {R h ψ_t : ℝ} (hR : 0 < R) (hh : 0 < h) :
    Real.sin (deviceEquivBeamwidth R h ψ_t / 2) = orbitRatio R h * Real.sin (ψ_t / 2) := by
  rw [deviceEquivBeamwidth_def]
  have hhalf :
      2 * Real.arcsin (orbitRatio R h * Real.sin (ψ_t / 2)) / 2 =
        Real.arcsin (orbitRatio R h * Real.sin (ψ_t / 2)) := by ring
  rw [hhalf]
  have hα0 : 0 ≤ orbitRatio R h := le_of_lt (orbitRatio_pos hR hh)
  have hα1 : orbitRatio R h ≤ 1 := le_of_lt (orbitRatio_lt_one hR hh)
  have h1 : -1 ≤ orbitRatio R h * Real.sin (ψ_t / 2) := by
    nlinarith [Real.neg_one_le_sin (ψ_t / 2)]
  have h2 : orbitRatio R h * Real.sin (ψ_t / 2) ≤ 1 := by
    nlinarith [Real.sin_le_one (ψ_t / 2)]
  exact Real.sin_arcsin h1 h2

/-- The effective satellite-centric beamwidth $\psi = \min[\psi_{\mathrm{s}},
2 \arcsin(\alpha \sin(\psi_{\mathrm{t}}/2))]$ (Equation (1)). -/
noncomputable def effectiveBeamwidth (R h ψ_s ψ_t : ℝ) : ℝ :=
  min ψ_s (deviceEquivBeamwidth R h ψ_t)

lemma effectiveBeamwidth_def (R h ψ_s ψ_t : ℝ) :
    effectiveBeamwidth R h ψ_s ψ_t = min ψ_s (deviceEquivBeamwidth R h ψ_t) := by
  unfold effectiveBeamwidth
  rfl

lemma effectiveBeamwidth_le_sat (R h ψ_s ψ_t : ℝ) :
    effectiveBeamwidth R h ψ_s ψ_t ≤ ψ_s :=
  min_le_left _ _

lemma effectiveBeamwidth_le_device (R h ψ_s ψ_t : ℝ) :
    effectiveBeamwidth R h ψ_s ψ_t ≤ deviceEquivBeamwidth R h ψ_t :=
  min_le_right _ _

lemma effectiveBeamwidth_le_horizon {R h ψ_s ψ_t : ℝ} (hR : 0 < R) (hh : 0 < h) :
    effectiveBeamwidth R h ψ_s ψ_t ≤ horizonBeamwidth R h :=
  le_trans (effectiveBeamwidth_le_device R h ψ_s ψ_t) (deviceEquivBeamwidth_le_horizon hR hh)

lemma effectiveBeamwidth_nonneg {R h ψ_s ψ_t : ℝ} (hR : 0 < R) (hh : 0 < h)
    (hψs : 0 ≤ ψ_s) (hψt0 : 0 ≤ ψ_t) (hψtπ : ψ_t ≤ Real.pi) :
    0 ≤ effectiveBeamwidth R h ψ_s ψ_t :=
  le_min hψs (deviceEquivBeamwidth_nonneg hR hh hψt0 hψtπ)

/-- Schematic regime (Diagram 1, occlusion-limited): when the satellite beamwidth covers the horizon
and the user terminal is isotropic ($\psi_{\mathrm{t}} = \pi$), the effective beamwidth equals
$\psi_{\mathrm{o}}$. -/
theorem effectiveBeamwidth_occlusion_limited {R h ψ_s : ℝ}
    (hψs : horizonBeamwidth R h ≤ ψ_s) :
    effectiveBeamwidth R h ψ_s Real.pi = horizonBeamwidth R h := by
  rw [effectiveBeamwidth_def, deviceEquivBeamwidth_eq_horizon_of_pi]
  exact min_eq_right hψs

/-- Schematic regime (Diagram 2, satellite-limited): when $\psi_{\mathrm{s}} < \psi_{\mathrm{dev}}$,
the effective beamwidth equals $\psi_{\mathrm{s}}$. -/
theorem effectiveBeamwidth_satellite_limited {R h ψ_s ψ_t : ℝ}
    (hlim : ψ_s < deviceEquivBeamwidth R h ψ_t) :
    effectiveBeamwidth R h ψ_s ψ_t = ψ_s :=
  min_eq_left (le_of_lt hlim)

/-- Schematic regime (Diagram 3, device-limited): when $\psi_{\mathrm{dev}} \le \psi_{\mathrm{s}}$,
the effective beamwidth equals $\psi_{\mathrm{dev}} = 2 \arcsin(\alpha \sin(\psi_{\mathrm{t}}/2))$.
-/
theorem effectiveBeamwidth_device_limited {R h ψ_s ψ_t : ℝ}
    (hlim : deviceEquivBeamwidth R h ψ_t ≤ ψ_s) :
    effectiveBeamwidth R h ψ_s ψ_t = deviceEquivBeamwidth R h ψ_t :=
  min_eq_right hlim

/-! ### Maximum Earth-Centered Zenith Angle (Equation 2) -/

/-- The maximum Earth-centered zenith angle $\varphi_{\mathrm{m}}$ subtended by the effective
satellite footprint (Equation (2)). -/
noncomputable def maxZenithAngle (R h ψ : ℝ) : ℝ :=
  if ψ < horizonBeamwidth R h then
    Real.arcsin (Real.sin (ψ / 2) / orbitRatio R h) - ψ / 2
  else
    Real.arccos (orbitRatio R h)

lemma maxZenithAngle_def (R h ψ : ℝ) :
    maxZenithAngle R h ψ =
      if ψ < horizonBeamwidth R h then
        Real.arcsin (Real.sin (ψ / 2) / orbitRatio R h) - ψ / 2
      else
        Real.arccos (orbitRatio R h) := by
  unfold maxZenithAngle
  rfl

lemma maxZenithAngle_of_lt {R h ψ : ℝ} (hψ : ψ < horizonBeamwidth R h) :
    maxZenithAngle R h ψ = Real.arcsin (Real.sin (ψ / 2) / orbitRatio R h) - ψ / 2 := by
  rw [maxZenithAngle_def, ite_eq_left_iff]
  intro hnot
  exact absurd hψ hnot

lemma maxZenithAngle_of_ge {R h ψ : ℝ} (hψ : horizonBeamwidth R h ≤ ψ) :
    maxZenithAngle R h ψ = Real.arccos (orbitRatio R h) := by
  rw [maxZenithAngle_def, ite_eq_right_iff]
  intro hlt
  exact absurd hlt (not_lt.mpr hψ)

/-- Continuity across the horizon boundary $\psi = \psi_{\mathrm{o}}$: both branches of
Equation (2) agree at $\psi = \psi_{\mathrm{o}}$. -/
theorem maxZenithAngle_branch_eq_at_horizon {R h : ℝ} (hR : 0 < R) (hh : 0 < h) :
    Real.arcsin (Real.sin (horizonBeamwidth R h / 2) / orbitRatio R h) -
        horizonBeamwidth R h / 2 =
      Real.arccos (orbitRatio R h) := by
  have hα := orbitRatio_pos hR hh
  rw [sin_half_horizonBeamwidth hR hh, div_self (ne_of_gt hα), Real.arcsin_one,
    horizonBeamwidth_def]
  have hhalf : 2 * Real.arcsin (orbitRatio R h) / 2 = Real.arcsin (orbitRatio R h) := by ring
  rw [hhalf, Real.arccos_eq_pi_div_two_sub_arcsin]

lemma maxZenithAngle_zero {R h : ℝ} (hR : 0 < R) (hh : 0 < h) :
    maxZenithAngle R h 0 = 0 := by
  rw [maxZenithAngle_of_lt (horizonBeamwidth_pos hR hh)]
  simp

private lemma sin_half_le_orbitRatio {R h ψ : ℝ} (hR : 0 < R) (hh : 0 < h)
    (hψ0 : 0 ≤ ψ) (hψo : ψ ≤ horizonBeamwidth R h) :
    Real.sin (ψ / 2) ≤ orbitRatio R h := by
  have hπ := horizonBeamwidth_lt_pi hR hh
  calc Real.sin (ψ / 2)
      ≤ Real.sin (horizonBeamwidth R h / 2) :=
        Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
    _ = orbitRatio R h := sin_half_horizonBeamwidth hR hh

private lemma sin_half_div_orbitRatio_mem_Icc {R h ψ : ℝ} (hR : 0 < R) (hh : 0 < h)
    (hψ0 : 0 ≤ ψ) (hψo : ψ ≤ horizonBeamwidth R h) :
    Real.sin (ψ / 2) / orbitRatio R h ∈ Icc (-1) 1 := by
  have hα := orbitRatio_pos hR hh
  have hπ := horizonBeamwidth_lt_pi hR hh
  have hsin_nonneg : 0 ≤ Real.sin (ψ / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hsin_le := sin_half_le_orbitRatio hR hh hψ0 hψo
  refine ⟨?_, (div_le_one hα).mpr hsin_le⟩
  have : 0 ≤ Real.sin (ψ / 2) / orbitRatio R h := div_nonneg hsin_nonneg (le_of_lt hα)
  linarith

lemma maxZenithAngle_nonneg {R h ψ : ℝ} (hR : 0 < R) (hh : 0 < h) (hψ0 : 0 ≤ ψ) :
    0 ≤ maxZenithAngle R h ψ := by
  by_cases hlt : ψ < horizonBeamwidth R h
  · rw [maxZenithAngle_of_lt hlt]
    have hα := orbitRatio_pos hR hh
    have hα1 := orbitRatio_lt_one hR hh
    have hπ := horizonBeamwidth_lt_pi hR hh
    have hsin_nonneg : 0 ≤ Real.sin (ψ / 2) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    have hle_div : Real.sin (ψ / 2) ≤ Real.sin (ψ / 2) / orbitRatio R h :=
      le_div_self hsin_nonneg hα (le_of_lt hα1)
    have harc_ge : ψ / 2 ≤ Real.arcsin (Real.sin (ψ / 2) / orbitRatio R h) := by
      calc ψ / 2 = Real.arcsin (Real.sin (ψ / 2)) :=
            (Real.arcsin_sin (by linarith) (by linarith)).symm
        _ ≤ Real.arcsin (Real.sin (ψ / 2) / orbitRatio R h) :=
            Real.arcsin_le_arcsin hle_div
    linarith
  · rw [maxZenithAngle_of_ge (not_lt.mp hlt)]
    exact Real.arccos_nonneg _

lemma maxZenithAngle_le_arccos {R h ψ : ℝ} (hR : 0 < R) (hh : 0 < h) (hψ0 : 0 ≤ ψ) :
    maxZenithAngle R h ψ ≤ Real.arccos (orbitRatio R h) := by
  by_cases hlt : ψ < horizonBeamwidth R h
  · rw [maxZenithAngle_of_lt hlt]
    have hα := orbitRatio_pos hR hh
    have hα1 := orbitRatio_lt_one hR hh
    have hπ := horizonBeamwidth_lt_pi hR hh
    have hmem := sin_half_div_orbitRatio_mem_Icc hR hh hψ0 (le_of_lt hlt)
    have hs_le_α := sin_half_le_orbitRatio hR hh hψ0 (le_of_lt hlt)
    have harc_le : Real.arcsin (Real.sin (ψ / 2) / orbitRatio R h) ≤ Real.pi / 2 :=
      Real.arcsin_le_pi_div_two _
    have hφ_nonneg : 0 ≤ Real.arcsin (Real.sin (ψ / 2) / orbitRatio R h) - ψ / 2 := by
      have := maxZenithAngle_nonneg hR hh hψ0
      rwa [maxZenithAngle_of_lt hlt] at this
    have hφ_le_half_pi :
        Real.arcsin (Real.sin (ψ / 2) / orbitRatio R h) - ψ / 2 ≤ Real.pi / 2 := by
      linarith
    have h_arccos_ge : 0 ≤ Real.arccos (orbitRatio R h) := Real.arccos_nonneg _
    have h_arccos_le : Real.arccos (orbitRatio R h) ≤ Real.pi / 2 :=
      Real.arccos_le_pi_div_two.mpr (le_of_lt hα)
    set A := Real.arcsin (Real.sin (ψ / 2) / orbitRatio R h)
    set s := Real.sin (ψ / 2)
    set c := Real.cos (ψ / 2)
    set α := orbitRatio R h
    have hsinA : Real.sin A = s / α := Real.sin_arcsin hmem.1 hmem.2
    have hcosA : Real.cos A = √(1 - (s / α) ^ 2) := Real.cos_arcsin _
    have hs0 : 0 ≤ s := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    have hc0 : 0 ≤ c := Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
    have hsc : s ^ 2 + c ^ 2 = 1 := Real.sin_sq_add_cos_sq (ψ / 2)
    have hsub_nonneg : 0 ≤ 1 - (s / α) ^ 2 := by
      have : (s / α) ^ 2 ≤ 1 := by nlinarith [hmem.1, hmem.2]
      linarith
    have h1_α_nonneg : 0 ≤ 1 - α ^ 2 := by nlinarith
    have hdiff_nonneg : 0 ≤ α ^ 2 - s ^ 2 := by nlinarith
    have hsqrt_rel : √(1 - (s / α) ^ 2) * α = √(α ^ 2 - s ^ 2) := by
      have hsq : (√(1 - (s / α) ^ 2) * α) ^ 2 = α ^ 2 - s ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hsub_nonneg]
        field_simp [ne_of_gt hα]
      rw [← hsq, Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (le_of_lt hα))]
    have hkey : s * c - √(α ^ 2 - s ^ 2) * s ≤ α * √(1 - α ^ 2) := by
      have hsc_le : s * c ≤ α * √(1 - α ^ 2) + √(α ^ 2 - s ^ 2) * s := by
        have h_nonneg_rhs : 0 ≤ α * √(1 - α ^ 2) + √(α ^ 2 - s ^ 2) * s := by positivity
        have h_sq_le : (s * c) ^ 2 ≤ (α * √(1 - α ^ 2) + √(α ^ 2 - s ^ 2) * s) ^ 2 := by
          have hcross : 0 ≤ 2 * (α * √(1 - α ^ 2)) * (√(α ^ 2 - s ^ 2) * s) := by positivity
          have hc2 : c ^ 2 = 1 - s ^ 2 := by linarith
          have h1 : (s * c) ^ 2 = s ^ 2 * (1 - s ^ 2) := by
            calc (s * c) ^ 2 = s ^ 2 * c ^ 2 := by ring
              _ = s ^ 2 * (1 - s ^ 2) := by rw [hc2]
          have h2 :
              (α * √(1 - α ^ 2)) ^ 2 + (√(α ^ 2 - s ^ 2) * s) ^ 2 =
                α ^ 2 * (1 - α ^ 2) + (α ^ 2 - s ^ 2) * s ^ 2 := by
            rw [mul_pow, mul_pow, Real.sq_sqrt h1_α_nonneg, Real.sq_sqrt hdiff_nonneg]
          nlinarith [sq_nonneg (α ^ 2 - s ^ 2)]
        calc s * c ≤ |s * c| := le_abs_self _
          _ = √((s * c) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
          _ ≤ √((α * √(1 - α ^ 2) + √(α ^ 2 - s ^ 2) * s) ^ 2) := Real.sqrt_le_sqrt h_sq_le
          _ = α * √(1 - α ^ 2) + √(α ^ 2 - s ^ 2) * s := Real.sqrt_sq h_nonneg_rhs
      linarith
    have hsin_le_arccos : Real.sin (A - ψ / 2) ≤ Real.sin (Real.arccos α) := by
      rw [Real.sin_sub, hsinA, hcosA, Real.sin_arccos]
      have hmul :
          (s / α * c - √(1 - (s / α) ^ 2) * s) * α = s * c - √(α ^ 2 - s ^ 2) * s := by
        calc (s / α * c - √(1 - (s / α) ^ 2) * s) * α
            = (s / α * α) * c - (√(1 - (s / α) ^ 2) * α) * s := by ring
          _ = s * c - √(α ^ 2 - s ^ 2) * s := by
              rw [div_mul_cancel₀ s (ne_of_gt hα), hsqrt_rel]
      have hdiv_le : ((s / α * c - √(1 - (s / α) ^ 2) * s) * α) / α ≤ (α * √(1 - α ^ 2)) / α :=
        div_le_div_of_nonneg_right (hmul ▸ hkey) (le_of_lt hα)
      rwa [mul_div_cancel_right₀ _ (ne_of_gt hα), mul_div_cancel_left₀ _ (ne_of_gt hα)] at hdiv_le
    by_contra hgt
    push Not at hgt
    have hneg : -(Real.pi / 2) ≤ Real.arccos α := by linarith [Real.pi_pos, h_arccos_ge]
    have hstrict := Real.sin_lt_sin_of_lt_of_le_pi_div_two hneg hφ_le_half_pi hgt
    linarith
  · rw [maxZenithAngle_of_ge (not_lt.mp hlt)]

lemma maxZenithAngle_lt_pi_div_two {R h ψ : ℝ} (hR : 0 < R) (hh : 0 < h) (hψ0 : 0 ≤ ψ) :
    maxZenithAngle R h ψ < Real.pi / 2 := by
  calc maxZenithAngle R h ψ ≤ Real.arccos (orbitRatio R h) :=
        maxZenithAngle_le_arccos hR hh hψ0
    _ < Real.pi / 2 := Real.arccos_lt_pi_div_two.mpr (orbitRatio_pos hR hh)

/-- Joint continuity of $(h, \psi) \mapsto \varphi_{\mathrm{m}}(R, h, \psi)$ on
$(0, \infty) \times [0, \infty)$. -/
theorem continuousOn_maxZenithAngle {R : ℝ} (hR : 0 < R) :
    ContinuousOn (fun p : ℝ × ℝ => maxZenithAngle R p.1 p.2) (Ioi 0 ×ˢ Ici 0) := by
  have hα_cont : ContinuousOn (fun p : ℝ × ℝ => orbitRatio R p.1) (Ioi 0 ×ˢ Ici 0) :=
    (continuousOn_orbitRatio hR).comp continuousOn_fst (fun _ hp => hp.1)
  have hb1 :
      ContinuousOn
        (fun p : ℝ × ℝ => Real.arcsin (Real.sin (p.2 / 2) / orbitRatio R p.1) - p.2 / 2)
        (Ioi 0 ×ˢ Ici 0) := by
    refine (Real.continuous_arcsin.comp_continuousOn ?_).sub (continuousOn_snd.div_const 2)
    refine (Real.continuous_sin.comp_continuousOn (continuousOn_snd.div_const 2)).div hα_cont ?_
    intro p hp
    exact ne_of_gt (orbitRatio_pos hR hp.1)
  have hb2 :
      ContinuousOn (fun p : ℝ × ℝ => Real.arccos (orbitRatio R p.1)) (Ioi 0 ×ˢ Ici 0) :=
    Real.continuous_arccos.comp_continuousOn hα_cont
  have h_eq :
      EqOn
        (fun p : ℝ × ℝ =>
          if p.2 ≤ horizonBeamwidth R p.1 then
            Real.arcsin (Real.sin (p.2 / 2) / orbitRatio R p.1) - p.2 / 2
          else
            Real.arccos (orbitRatio R p.1))
        (fun p : ℝ × ℝ => maxZenithAngle R p.1 p.2)
        (Ioi 0 ×ˢ Ici 0) := by
    intro p hp
    dsimp only
    split_ifs with hle
    · rcases lt_or_eq_of_le hle with hlt | heq
      · exact (maxZenithAngle_of_lt hlt).symm
      · rw [maxZenithAngle_of_ge (le_of_eq heq.symm), heq]
        exact maxZenithAngle_branch_eq_at_horizon hR hp.1
    · exact (maxZenithAngle_of_ge (le_of_not_ge hle)).symm
  refine (ContinuousOn.if ?_ (hb1.mono inter_subset_left) (hb2.mono inter_subset_left)).congr
    (fun p hp => (h_eq hp).symm)
  intro p hp
  rcases hp with ⟨hp_mem, hfront⟩
  have hcont_open :
      ContinuousOn (fun q : ℝ × ℝ => horizonBeamwidth R q.1 - q.2) (Ioi 0 ×ˢ univ) := by
    unfold horizonBeamwidth
    have hα' : ContinuousOn (fun q : ℝ × ℝ => orbitRatio R q.1) (Ioi 0 ×ˢ univ) :=
      (continuousOn_orbitRatio hR).comp continuousOn_fst (fun _ hq => hq.1)
    exact (continuousOn_const.mul (Real.continuous_arcsin.comp_continuousOn hα')).sub
      continuousOn_snd
  have hcont_at : ContinuousAt (fun q : ℝ × ℝ => horizonBeamwidth R q.1 - q.2) p :=
    hcont_open.continuousAt ((isOpen_Ioi.prod isOpen_univ).mem_nhds ⟨hp_mem.1, trivial⟩)
  have hge0 : 0 ≤ horizonBeamwidth R p.1 - p.2 := by
    by_contra hlt
    push Not at hlt
    have hnhds : {q : ℝ × ℝ | horizonBeamwidth R q.1 - q.2 < 0} ∈ nhds p :=
      hcont_at.preimage_mem_nhds (isOpen_Iio.mem_nhds hlt)
    rcases mem_closure_iff_nhds.mp hfront.1 _ hnhds with ⟨q, hq_neg, hq_le⟩
    have hq1 : horizonBeamwidth R q.1 - q.2 < 0 := hq_neg
    have hq2 : q.2 ≤ horizonBeamwidth R q.1 := hq_le
    linarith
  have hle0 : horizonBeamwidth R p.1 - p.2 ≤ 0 := by
    by_contra hgt
    push Not at hgt
    have hnhds : {q : ℝ × ℝ | 0 < horizonBeamwidth R q.1 - q.2} ∈ nhds p :=
      hcont_at.preimage_mem_nhds (isOpen_Ioi.mem_nhds hgt)
    have hsub : {q : ℝ × ℝ | 0 < horizonBeamwidth R q.1 - q.2} ⊆
        {a : ℝ × ℝ | a.2 ≤ horizonBeamwidth R a.1} := by
      intro q hq
      change 0 < horizonBeamwidth R q.1 - q.2 at hq
      change q.2 ≤ horizonBeamwidth R q.1
      linarith
    exact hfront.2 (mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset hnhds hsub))
  have heq : p.2 = horizonBeamwidth R p.1 := by linarith
  rw [heq]
  exact maxZenithAngle_branch_eq_at_horizon hR hp_mem.1

/-! ### 3D Spherical Geometry, Law of Cosines, and Spherical Cap Footprint -/

/-- Squared slant distance $d(\varphi)^2 = R_\oplus^2 + (R_\oplus + h)^2 -
2 R_\oplus (R_\oplus + h) \cos \varphi$ between the ground user and satellite by the law of
cosines. -/
noncomputable def slantDistSq (R h φ : ℝ) : ℝ :=
  R ^ 2 + (R + h) ^ 2 - 2 * R * (R + h) * Real.cos φ

lemma slantDistSq_def (R h φ : ℝ) :
    slantDistSq R h φ = R ^ 2 + (R + h) ^ 2 - 2 * R * (R + h) * Real.cos φ := by
  unfold slantDistSq
  rfl

lemma slantDistSq_eq_alt (R h φ : ℝ) :
    slantDistSq R h φ = h ^ 2 + 2 * R * (R + h) * (1 - Real.cos φ) := by
  rw [slantDistSq_def]
  ring

lemma slantDistSq_ge_sq {R h : ℝ} (hR : 0 < R) (hh : 0 < h) (φ : ℝ) :
    h ^ 2 ≤ slantDistSq R h φ := by
  rw [slantDistSq_eq_alt]
  have hcos : 0 ≤ 1 - Real.cos φ := sub_nonneg.mpr (Real.cos_le_one φ)
  have hprod : 0 ≤ 2 * R * (R + h) * (1 - Real.cos φ) := by positivity
  linarith

lemma slantDistSq_pos {R h : ℝ} (hR : 0 < R) (hh : 0 < h) (φ : ℝ) :
    0 < slantDistSq R h φ :=
  lt_of_lt_of_le (sq_pos_of_pos hh) (slantDistSq_ge_sq hR hh φ)

/-- In $\mathbb{R}^3$, the squared Euclidean distance between a ground user at radius $R_\oplus$
and a satellite at radius $R_\oplus + h$ with Earth-centered zenith angle $\varphi$ equals
`slantDistSq R h φ`. -/
theorem norm_sq_sat_sub_user_eq_slantDistSq {R h φ : ℝ}
    (u s : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (hinner :
      inner ℝ (u : EuclideanSpace ℝ (Fin 3)) (s : EuclideanSpace ℝ (Fin 3)) = Real.cos φ) :
    ‖(R + h) • (s : EuclideanSpace ℝ (Fin 3)) - R • (u : EuclideanSpace ℝ (Fin 3))‖ ^ 2 =
      slantDistSq R h φ := by
  have hu : ‖(u : EuclideanSpace ℝ (Fin 3))‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
  have hs : ‖(s : EuclideanSpace ℝ (Fin 3))‖ = 1 := mem_sphere_zero_iff_norm.mp s.2
  rw [norm_sub_sq_real, norm_smul, norm_smul, hu, hs, Real.norm_eq_abs, Real.norm_eq_abs,
    mul_one, mul_one, sq_abs, sq_abs, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real, real_inner_comm, hinner, slantDistSq_def]
  ring

/-- The effective spherical cap footprint $\mathcal{A}$ on the unit sphere (scaled by $R_\oplus$
on Earth's surface) for sub-satellite point $s$ and maximum zenith angle $\varphi_{\mathrm{m}}$. -/
noncomputable def effectiveFootprint (R h ψ : ℝ)
    (s : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  Metric.closedSphericalCap (s : EuclideanSpace ℝ (Fin 3)) (Real.cos (maxZenithAngle R h ψ))

lemma mem_effectiveFootprint_iff {R h ψ : ℝ}
    {s u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} :
    u ∈ effectiveFootprint R h ψ s ↔
      Real.cos (maxZenithAngle R h ψ) ≤
        inner ℝ (u : EuclideanSpace ℝ (Fin 3)) (s : EuclideanSpace ℝ (Fin 3)) :=
  Metric.mem_closedSphericalCap

/-- The surface area $\|\mathcal{A}\| = 2 \pi R_\oplus^2 (1 - \cos \varphi_{\mathrm{m}})$ of a
spherical cap of Earth-centered apex half-angle $\varphi_{\mathrm{m}}$ on a sphere of radius
$R_\oplus$. -/
noncomputable def sphericalCapArea (R φ_m : ℝ) : ℝ :=
  2 * Real.pi * R ^ 2 * (1 - Real.cos φ_m)

lemma sphericalCapArea_def (R φ_m : ℝ) :
    sphericalCapArea R φ_m = 2 * Real.pi * R ^ 2 * (1 - Real.cos φ_m) := by
  unfold sphericalCapArea
  rfl

/-- Integration of the spherical strip density
$f_{\mathcal{A}}(\varphi) = 2\pi R_\oplus^2 \sin\varphi$ from $0$ to $\varphi_{\mathrm{m}}$
yields the spherical cap area (Appendix A). -/
theorem sphericalCapArea_eq_integral (R φ_m : ℝ) :
    (∫ φ in (0 : ℝ)..φ_m, 2 * Real.pi * R ^ 2 * Real.sin φ) = sphericalCapArea R φ_m := by
  have hderiv :
      ∀ φ ∈ uIcc (0 : ℝ) φ_m,
        HasDerivAt (fun t => -(2 * Real.pi * R ^ 2 * Real.cos t))
          (2 * Real.pi * R ^ 2 * Real.sin φ) φ := by
    intro φ _
    have hc := (Real.hasDerivAt_cos φ).const_mul (2 * Real.pi * R ^ 2)
    convert hc.neg using 1
    ring
  have hint :
      IntervalIntegrable (fun φ => 2 * Real.pi * R ^ 2 * Real.sin φ) volume 0 φ_m :=
    Continuous.intervalIntegrable (by fun_prop) 0 φ_m
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, sphericalCapArea_def]
  simp only [Real.cos_zero]
  ring

/-! ### Contact Angle CDF and PDF (Equations 3 and 4) -/

/-- The contact angle cumulative distribution function $F_{\varphi_{\mathrm{o}}}(\varphi) =
1 - \exp(-\frac{N}{2}(1 - \cos \varphi))$ (Equation (3)). -/
noncomputable def contactAngleCDF (N φ : ℝ) : ℝ :=
  1 - Real.exp (-(N / 2) * (1 - Real.cos φ))

lemma contactAngleCDF_def (N φ : ℝ) :
    contactAngleCDF N φ = 1 - Real.exp (-(N / 2) * (1 - Real.cos φ)) := by
  unfold contactAngleCDF
  rfl

/-- The contact angle probability density function $f_{\varphi_{\mathrm{o}}}(\varphi) =
\frac{N}{2} \sin\varphi \exp(-\frac{N}{2}(1 - \cos \varphi))$ (Equation (4)). -/
noncomputable def contactAnglePDF (N φ : ℝ) : ℝ :=
  (N / 2) * Real.sin φ * Real.exp (-(N / 2) * (1 - Real.cos φ))

lemma contactAnglePDF_def (N φ : ℝ) :
    contactAnglePDF N φ = (N / 2) * Real.sin φ * Real.exp (-(N / 2) * (1 - Real.cos φ)) := by
  unfold contactAnglePDF
  rfl

lemma contactAngleCDF_zero (N : ℝ) :
    contactAngleCDF N 0 = 0 := by
  simp [contactAngleCDF_def]

lemma contactAngleCDF_nonneg {N φ : ℝ} (hN : 0 ≤ N) :
    0 ≤ contactAngleCDF N φ := by
  rw [contactAngleCDF_def]
  have hcos : 0 ≤ 1 - Real.cos φ := sub_nonneg.mpr (Real.cos_le_one φ)
  have hexp : Real.exp (-(N / 2) * (1 - Real.cos φ)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    nlinarith
  linarith

lemma contactAngleCDF_lt_one {N φ : ℝ} (_hN : 0 < N) (_hcos : Real.cos φ < 1) :
    contactAngleCDF N φ < 1 := by
  rw [contactAngleCDF_def]
  have hexp : 0 < Real.exp (-(N / 2) * (1 - Real.cos φ)) := Real.exp_pos _
  linarith

lemma contactAnglePDF_nonneg {N φ : ℝ} (hN : 0 ≤ N) (hφ0 : 0 ≤ φ) (hφπ : φ ≤ Real.pi) :
    0 ≤ contactAnglePDF N φ := by
  rw [contactAnglePDF_def]
  have hsin : 0 ≤ Real.sin φ := Real.sin_nonneg_of_nonneg_of_le_pi hφ0 hφπ
  positivity

lemma contactAnglePDF_pos {N φ : ℝ} (hN : 0 < N) (hφ0 : 0 < φ) (hφπ : φ < Real.pi) :
    0 < contactAnglePDF N φ := by
  rw [contactAnglePDF_def]
  have hsin : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ0 hφπ
  positivity

/-- The derivative of the contact angle CDF equals the contact angle PDF everywhere. -/
theorem hasDerivAt_contactAngleCDF (N φ : ℝ) :
    HasDerivAt (contactAngleCDF N) (contactAnglePDF N φ) φ := by
  unfold contactAngleCDF contactAnglePDF
  have hinner :
      HasDerivAt (fun t => -(N / 2) * (1 - Real.cos t)) (-(N / 2) * Real.sin φ) φ := by
    have hc := ((Real.hasDerivAt_cos φ).const_sub 1).const_mul (-(N / 2))
    convert hc using 1
    ring
  have hexp := hinner.exp
  convert hexp.const_sub 1 using 1
  ring

/-- Integrating the contact angle PDF over $[0, \varphi_{\mathrm{m}}]$ recovers
$F_{\varphi_{\mathrm{o}}}(\varphi_{\mathrm{m}})$, used in Appendix B. -/
theorem integral_contactAnglePDF (N φ_m : ℝ) :
    (∫ φ in (0 : ℝ)..φ_m, contactAnglePDF N φ) = contactAngleCDF N φ_m := by
  have hderiv :
      ∀ φ ∈ uIcc (0 : ℝ) φ_m, HasDerivAt (contactAngleCDF N) (contactAnglePDF N φ) φ :=
    fun φ _ => hasDerivAt_contactAngleCDF N φ
  have hint : IntervalIntegrable (contactAnglePDF N) volume 0 φ_m :=
    Continuous.intervalIntegrable (by unfold contactAnglePDF; fun_prop) 0 φ_m
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, contactAngleCDF_zero, sub_zero]

end Papers.arxiv_2110_06649
