module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ramakrishna Tipireddy, Panos Stinis,
   Alexandre M. Tartakovsky, "Time-dependent stochastic basis adaptation for uncertainty
   quantification", arXiv:2103.03316 (v1, 2021-03-04), https://arxiv.org/abs/2103.03316.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2103_03316.StochasticExpansions

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Order.DenselyOrdered

/-!
# Nonlinear Diffusion (Richards) Equation and van Genuchten Model (`arXiv:2103.03316`, §4.2)

Formalization of the 1D nonlinear stochastic diffusion (Richards) equation with the van Genuchten
constitutive model from Ramakrishna Tipireddy, Panos Stinis, and Alexandre M. Tartakovsky,
*Time-dependent stochastic basis adaptation for uncertainty quantification* (`arXiv:2103.03316`,
2021-03-04):

- Classical 1D Richards equation (``):
  $$\frac{\partial \psi}{\partial t} - \frac{\partial}{\partial x}
    \left[ K(x, \psi) \left(\frac{\partial \psi}{\partial x} + 1\right) \right] = 0,
    \quad 0 < x < L,$$
  with spatial continuity up to `[0, L]`, temporal continuity at `t = 0`, Dirichlet boundary
  conditions $\psi(t, 0) = \psi_0$, $\psi(t, L) = \psi_L$ (``), and
  interior initial condition $\psi(0, x) = \psi_{\mathrm{init}}(x)$ on $(0, L)$, together with
  direct bridges (`IsRichardsSol.toIsSPDESolution`, `IsRichardsSol.toIsSPDESolutionOn`) to Section
  2's `IsSPDESolution` on `frontier (Ioo 0 L)`.
- van Genuchten water-retention function (``), water content $\theta(\psi)$, and
  van Genuchten–Mualem hydraulic conductivity (``), with positivity, saturation
  bounds, strict monotonicity on `[0, ∞)` and `(-∞, 0]`, and explicit failure of linear
  superposition both at the flux level (`richards_superposition_fails`) and at the PDE solution
  level (`richards_pde_superposition_fails`).

## Main declarations

- `Papers.arxiv_2103_03316.vgM`, `vgM_pos`, `vgM_lt_one`
- `Papers.arxiv_2103_03316.vgWaterRetention`, `vgWaterRetention_pos`,
  `vgWaterRetention_le_one`, `vgWaterRetention_lt_one`, `vgWaterRetention_strictAntiOn_nonneg`,
  `vgWaterRetention_strictMonoOn_nonpos`
- `Papers.arxiv_2103_03316.vgWaterContent`, `vgWaterContent_ratio`,
  `vgWaterContent_gt`, `vgWaterContent_le`, `vgWaterContent_strictAntiOn_nonneg`,
  `vgWaterContent_strictMonoOn_nonpos`
- `Papers.arxiv_2103_03316.vgHydraulicConductivity`, `vgHydraulicConductivity_pos`,
  `vgHydraulicConductivity_le`, `vgHydraulicConductivity_strictAntiOn_nonneg`,
  `vgHydraulicConductivity_strictMonoOn_nonpos`
- `Papers.arxiv_2103_03316.richardsFlux`, `IsRichardsSol`,
  `IsRichardsSol.toIsSPDESolution`, `IsRichardsSol.toIsSPDESolutionOn`,
  `isRichardsSol_hydrostatic`, `richards_superposition_fails`, `richards_pde_superposition_fails`

## Source correspondence

- `main.tex`:
  - Section 4.2 (``, lines 244–264): ``,
    ``, ``, ``, failure of linear
    superposition. (Domain decomposition and Section 5.2 benchmark parameters appear in
    `Papers.arxiv_2103_03316.RichardsBenchmark`.)

## Formalization Notes

None.
-/

public section

open Set

namespace Papers.arxiv_2103_03316

/-! ### van Genuchten constitutive model (`eq:vg_Se`, `eq:vg_K`) -/

section VanGenuchten

/-- van Genuchten exponent `m = 1 - 1 / n` (Section 4.2, line 262). -/
noncomputable def vgM (n : ℝ) : ℝ :=
  1 - 1 / n

theorem vgM_def (n : ℝ) : vgM n = 1 - 1 / n := by
  rfl

/-- Strict positivity `0 < vgM n` for `n > 1`. -/
theorem vgM_pos {n : ℝ} (hn : 1 < n) : 0 < vgM n := by
  rw [vgM]
  have h1 : 1 / n < 1 := (div_lt_one (by linarith)).mpr hn
  linarith

/-- Upper bound `vgM n < 1` for `n > 1`. -/
theorem vgM_lt_one {n : ℝ} (hn : 1 < n) : vgM n < 1 := by
  rw [vgM]
  have h0 : 0 < 1 / n := div_pos zero_lt_one (by linarith)
  linarith

/-- van Genuchten effective saturation (water retention)
`S_e(\psi) = (1 / (1 + (\alpha_{vg} |\psi|)^n))^m` with `m = 1 - 1 / n`
(equation `(23)` of Section 4.2). -/
noncomputable def vgWaterRetention (αvg n ψ : ℝ) : ℝ :=
  (1 / (1 + (αvg * |ψ|) ^ n)) ^ (vgM n)

theorem vgWaterRetention_def (αvg n ψ : ℝ) :
    vgWaterRetention αvg n ψ = (1 / (1 + (αvg * |ψ|) ^ n)) ^ (vgM n) := by
  rfl

/-- Water content `\theta(\psi) = \theta_r + (\theta_s - \theta_r) S_e(\psi)` satisfying
`(\theta - \theta_r) / (\theta_s - \theta_r) = S_e(\psi)` (equation `(23)` of Section 4.2). -/
noncomputable def vgWaterContent (θr θs αvg n ψ : ℝ) : ℝ :=
  θr + (θs - θr) * vgWaterRetention αvg n ψ

theorem vgWaterContent_def (θr θs αvg n ψ : ℝ) :
    vgWaterContent θr θs αvg n ψ = θr + (θs - θr) * vgWaterRetention αvg n ψ := by
  rfl

/-- Normalized water-content identity `(\theta - \theta_r) / (\theta_s - \theta_r) = S_e(\psi)`
(equation `(23)` of Section 4.2). -/
theorem vgWaterContent_ratio {θr θs : ℝ} (hθ : θr < θs) (αvg n ψ : ℝ) :
    (vgWaterContent θr θs αvg n ψ - θr) / (θs - θr) = vgWaterRetention αvg n ψ := by
  rw [vgWaterContent]
  have hne : θs - θr ≠ 0 := (sub_pos.mpr hθ).ne'
  field_simp [hne]
  ring

/-- Evenness of van Genuchten water retention: `S_e(-\psi) = S_e(\psi)`. -/
@[simp]
theorem vgWaterRetention_neg (αvg n ψ : ℝ) :
    vgWaterRetention αvg n (-ψ) = vgWaterRetention αvg n ψ := by
  simp [vgWaterRetention]

/-- Full saturation at zero pressure head (`n > 0`): `S_e(0) = 1`. -/
@[simp]
theorem vgWaterRetention_zero (αvg : ℝ) {n : ℝ} (hn : 0 < n) :
    vgWaterRetention αvg n 0 = 1 := by
  simp [vgWaterRetention, Real.zero_rpow hn.ne']

/-- Strict positivity of van Genuchten water retention for `\alpha_{vg} ≥ 0`: `0 < S_e(\psi)`. -/
theorem vgWaterRetention_pos {αvg : ℝ} (hα : 0 ≤ αvg) (n ψ : ℝ) :
    0 < vgWaterRetention αvg n ψ := by
  rw [vgWaterRetention]
  have hbase : 0 < 1 + (αvg * |ψ|) ^ n := by
    have hpow : 0 ≤ (αvg * |ψ|) ^ n := Real.rpow_nonneg (mul_nonneg hα (abs_nonneg ψ)) n
    linarith
  exact Real.rpow_pos_of_pos (div_pos zero_lt_one hbase) _

/-- Upper bound `S_e(\psi) ≤ 1` for `\alpha_{vg} ≥ 0` and `n > 1`. -/
theorem vgWaterRetention_le_one {αvg n : ℝ} (hα : 0 ≤ αvg) (hn : 1 < n) (ψ : ℝ) :
    vgWaterRetention αvg n ψ ≤ 1 := by
  rw [vgWaterRetention]
  have hpow : 0 ≤ (αvg * |ψ|) ^ n := Real.rpow_nonneg (mul_nonneg hα (abs_nonneg ψ)) n
  have hle : 1 / (1 + (αvg * |ψ|) ^ n) ≤ 1 := by
    rw [div_le_one (by linarith)]
    linarith
  have hnonneg : 0 ≤ 1 / (1 + (αvg * |ψ|) ^ n) := by positivity
  exact Real.rpow_le_one hnonneg hle (vgM_pos hn).le

/-- Strict upper bound `S_e(\psi) < 1` for `\alpha_{vg} > 0`, `n > 1`, and `\psi ≠ 0`. -/
theorem vgWaterRetention_lt_one {αvg n ψ : ℝ} (hα : 0 < αvg) (hn : 1 < n) (hψ : ψ ≠ 0) :
    vgWaterRetention αvg n ψ < 1 := by
  rw [vgWaterRetention]
  have hpos_arg : 0 < αvg * |ψ| := mul_pos hα (abs_pos.mpr hψ)
  have hpow : 0 < (αvg * |ψ|) ^ n := Real.rpow_pos_of_pos hpos_arg n
  have hlt : 1 / (1 + (αvg * |ψ|) ^ n) < 1 := by
    rw [div_lt_one (by linarith)]
    linarith
  have hnonneg : 0 ≤ 1 / (1 + (αvg * |ψ|) ^ n) := by positivity
  exact Real.rpow_lt_one hnonneg hlt (vgM_pos hn)

/-- Strict monotonicity: on `[0, ∞)`, `S_e(\psi)` is strictly decreasing in `\psi` for
`\alpha_{vg} > 0` and `n > 1`. -/
theorem vgWaterRetention_strictAntiOn_nonneg {αvg n : ℝ} (hα : 0 < αvg) (hn : 1 < n) :
    StrictAntiOn (vgWaterRetention αvg n) (Ici 0) := by
  intro x hx y hy hxy
  rw [vgWaterRetention, vgWaterRetention]
  have hx0 : 0 ≤ x := hx
  have hy0 : 0 ≤ y := hy
  rw [abs_of_nonneg hx0, abs_of_nonneg hy0]
  have hmul : αvg * x < αvg * y := mul_lt_mul_of_pos_left hxy hα
  have hpow : (αvg * x) ^ n < (αvg * y) ^ n :=
    Real.rpow_lt_rpow (mul_nonneg hα.le hx0) hmul (by linarith)
  have hden_pos : 0 < 1 + (αvg * x) ^ n := by
    have : 0 ≤ (αvg * x) ^ n := Real.rpow_nonneg (mul_nonneg hα.le hx0) n
    linarith
  have hdiv : 1 / (1 + (αvg * y) ^ n) < 1 / (1 + (αvg * x) ^ n) :=
    one_div_lt_one_div_of_lt hden_pos (by linarith)
  exact Real.rpow_lt_rpow (by positivity) hdiv (vgM_pos hn)

/-- Strict monotonicity: on `(-∞, 0]`, `S_e(\psi)` is strictly increasing in `\psi` for
`\alpha_{vg} > 0` and `n > 1`. -/
theorem vgWaterRetention_strictMonoOn_nonpos {αvg n : ℝ} (hα : 0 < αvg) (hn : 1 < n) :
    StrictMonoOn (vgWaterRetention αvg n) (Iic 0) := by
  intro x hx y hy hxy
  have hlt := vgWaterRetention_strictAntiOn_nonneg hα hn
    (neg_nonneg.mpr hy) (neg_nonneg.mpr hx) (neg_lt_neg hxy)
  simpa using hlt

/-- Strict lower bound `\theta_r < \theta(\psi)` for `\theta_r < \theta_s` and `\alpha_{vg} ≥ 0`.
-/
theorem vgWaterContent_gt {θr θs αvg : ℝ} (hθ : θr < θs) (hα : 0 ≤ αvg) (n ψ : ℝ) :
    θr < vgWaterContent θr θs αvg n ψ := by
  rw [vgWaterContent_def]
  have hpos : 0 < (θs - θr) * vgWaterRetention αvg n ψ :=
    mul_pos (sub_pos.mpr hθ) (vgWaterRetention_pos hα n ψ)
  linarith

/-- Upper bound `\theta(\psi) ≤ \theta_s` for `\theta_r < \theta_s`, `\alpha_{vg} ≥ 0`, and
`n > 1`. -/
theorem vgWaterContent_le {θr θs αvg n : ℝ} (hθ : θr < θs) (hα : 0 ≤ αvg) (hn : 1 < n)
    (ψ : ℝ) :
    vgWaterContent θr θs αvg n ψ ≤ θs := by
  rw [vgWaterContent_def]
  have h1 : (θs - θr) * vgWaterRetention αvg n ψ ≤ (θs - θr) * 1 :=
    mul_le_mul_of_nonneg_left (vgWaterRetention_le_one hα hn ψ) (sub_pos.mpr hθ).le
  linarith

/-- Strict monotonicity: on `[0, ∞)`, `\theta(\psi)` is strictly decreasing in `\psi` for
`\theta_r < \theta_s`, `\alpha_{vg} > 0`, and `n > 1`. -/
theorem vgWaterContent_strictAntiOn_nonneg {θr θs αvg n : ℝ}
    (hθ : θr < θs) (hα : 0 < αvg) (hn : 1 < n) :
    StrictAntiOn (vgWaterContent θr θs αvg n) (Ici 0) := by
  intro x hx y hy hxy
  simp only [vgWaterContent_def]
  have hlt := vgWaterRetention_strictAntiOn_nonneg hα hn hx hy hxy
  nlinarith [sub_pos.mpr hθ]

/-- Strict monotonicity: on `(-∞, 0]`, `\theta(\psi)` is strictly increasing in `\psi` for
`\theta_r < \theta_s`, `\alpha_{vg} > 0`, and `n > 1`. -/
theorem vgWaterContent_strictMonoOn_nonpos {θr θs αvg n : ℝ}
    (hθ : θr < θs) (hα : 0 < αvg) (hn : 1 < n) :
    StrictMonoOn (vgWaterContent θr θs αvg n) (Iic 0) := by
  intro x hx y hy hxy
  simp only [vgWaterContent_def]
  have hlt := vgWaterRetention_strictMonoOn_nonpos hα hn hx hy hxy
  nlinarith [sub_pos.mpr hθ]

/-- van Genuchten–Mualem hydraulic conductivity
`K(\psi) = K_s \sqrt{S_e(\psi)} [1 - (1 - S_e(\psi)^{1/m})^m]^2`
(equation `(24)` of Section 4.2). -/
noncomputable def vgHydraulicConductivity (Ks αvg n ψ : ℝ) : ℝ :=
  let Se := vgWaterRetention αvg n ψ
  let m := vgM n
  Ks * Real.sqrt Se * (1 - (1 - Se ^ (1 / m)) ^ m) ^ 2

theorem vgHydraulicConductivity_def (Ks αvg n ψ : ℝ) :
    vgHydraulicConductivity Ks αvg n ψ =
      Ks * Real.sqrt (vgWaterRetention αvg n ψ) *
        (1 - (1 - (vgWaterRetention αvg n ψ) ^ (1 / vgM n)) ^ vgM n) ^ 2 := by
  rfl

/-- Exact algebraic identity `S_e(\psi)^{1/m} = 1 / (1 + (\alpha_{vg} |\psi|)^n)` for
`\alpha_{vg} ≥ 0` and `n > 1`. -/
theorem vgWaterRetention_rpow_inv_vgM {αvg n : ℝ} (hα : 0 ≤ αvg) (hn : 1 < n) (ψ : ℝ) :
    (vgWaterRetention αvg n ψ) ^ (1 / vgM n) = 1 / (1 + (αvg * |ψ|) ^ n) := by
  rw [vgWaterRetention]
  have hnonneg : 0 ≤ 1 / (1 + (αvg * |ψ|) ^ n) := by
    have hpow : 0 ≤ (αvg * |ψ|) ^ n := Real.rpow_nonneg (mul_nonneg hα (abs_nonneg ψ)) n
    positivity
  rw [← Real.rpow_mul hnonneg, mul_one_div_cancel (vgM_pos hn).ne', Real.rpow_one]

/-- Saturated hydraulic conductivity at zero pressure head (`n > 1`): `K(0) = K_s`. -/
@[simp]
theorem vgHydraulicConductivity_zero (Ks αvg : ℝ) {n : ℝ} (hn : 1 < n) :
    vgHydraulicConductivity Ks αvg n 0 = Ks := by
  rw [vgHydraulicConductivity_def, vgWaterRetention_zero αvg (by linarith),
    Real.sqrt_one, Real.one_rpow, sub_self, Real.zero_rpow (vgM_pos hn).ne']
  ring

/-- Strict positivity of van Genuchten–Mualem hydraulic conductivity for `K_s > 0`,
`\alpha_{vg} ≥ 0`, `n > 1`: `0 < K(\psi)`. -/
theorem vgHydraulicConductivity_pos {Ks αvg n : ℝ} (hKs : 0 < Ks) (hα : 0 ≤ αvg) (hn : 1 < n)
    (ψ : ℝ) :
    0 < vgHydraulicConductivity Ks αvg n ψ := by
  rw [vgHydraulicConductivity_def, vgWaterRetention_rpow_inv_vgM hα hn ψ]
  have hSe_pos : 0 < vgWaterRetention αvg n ψ := vgWaterRetention_pos hα n ψ
  have hpow_nonneg : 0 ≤ (αvg * |ψ|) ^ n := Real.rpow_nonneg (mul_nonneg hα (abs_nonneg ψ)) n
  have hbase_pos : 0 < 1 / (1 + (αvg * |ψ|) ^ n) := by positivity
  have hbase_le : 1 / (1 + (αvg * |ψ|) ^ n) ≤ 1 := by
    rw [div_le_one (by linarith)]
    linarith
  have hsub_nonneg : 0 ≤ 1 - 1 / (1 + (αvg * |ψ|) ^ n) := by linarith
  have hsub_lt_one : 1 - 1 / (1 + (αvg * |ψ|) ^ n) < 1 := by linarith
  have hbracket_lt : (1 - 1 / (1 + (αvg * |ψ|) ^ n)) ^ vgM n < 1 :=
    Real.rpow_lt_one hsub_nonneg hsub_lt_one (vgM_pos hn)
  have hfactor_pos : 0 < 1 - (1 - 1 / (1 + (αvg * |ψ|) ^ n)) ^ vgM n := by linarith
  exact mul_pos (mul_pos hKs (Real.sqrt_pos.mpr hSe_pos)) (sq_pos_of_pos hfactor_pos)

/-- Upper bound `K(\psi) ≤ K_s` for `K_s ≥ 0`, `\alpha_{vg} ≥ 0`, `n > 1`. -/
theorem vgHydraulicConductivity_le {Ks αvg n : ℝ} (hKs : 0 ≤ Ks) (hα : 0 ≤ αvg) (hn : 1 < n)
    (ψ : ℝ) :
    vgHydraulicConductivity Ks αvg n ψ ≤ Ks := by
  rw [vgHydraulicConductivity_def, vgWaterRetention_rpow_inv_vgM hα hn ψ]
  have hSe_le : vgWaterRetention αvg n ψ ≤ 1 := vgWaterRetention_le_one hα hn ψ
  have hsqrt_le : Real.sqrt (vgWaterRetention αvg n ψ) ≤ 1 := by
    calc Real.sqrt (vgWaterRetention αvg n ψ) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hSe_le
      _ = 1 := Real.sqrt_one
  have hpow_nonneg : 0 ≤ (αvg * |ψ|) ^ n := Real.rpow_nonneg (mul_nonneg hα (abs_nonneg ψ)) n
  have hbase_le : 1 / (1 + (αvg * |ψ|) ^ n) ≤ 1 := by
    rw [div_le_one (by linarith)]
    linarith
  have hbase_pos : 0 < 1 / (1 + (αvg * |ψ|) ^ n) := by positivity
  have hsub_nonneg : 0 ≤ 1 - 1 / (1 + (αvg * |ψ|) ^ n) := by linarith
  have hrpow_nonneg : 0 ≤ (1 - 1 / (1 + (αvg * |ψ|) ^ n)) ^ vgM n :=
    Real.rpow_nonneg hsub_nonneg _
  have hrpow_le : (1 - 1 / (1 + (αvg * |ψ|) ^ n)) ^ vgM n ≤ 1 :=
    Real.rpow_le_one hsub_nonneg (by linarith) (vgM_pos hn).le
  have hfac_nonneg : 0 ≤ 1 - (1 - 1 / (1 + (αvg * |ψ|) ^ n)) ^ vgM n := by linarith
  have hfac_le : 1 - (1 - 1 / (1 + (αvg * |ψ|) ^ n)) ^ vgM n ≤ 1 := by linarith
  have hsq_le : (1 - (1 - 1 / (1 + (αvg * |ψ|) ^ n)) ^ vgM n) ^ 2 ≤ 1 := by nlinarith
  have h1 : Ks * Real.sqrt (vgWaterRetention αvg n ψ) ≤ Ks := by
    nlinarith [Real.sqrt_nonneg (vgWaterRetention αvg n ψ)]
  have h1_nonneg : 0 ≤ Ks * Real.sqrt (vgWaterRetention αvg n ψ) :=
    mul_nonneg hKs (Real.sqrt_nonneg _)
  nlinarith

/-- Evenness of van Genuchten–Mualem hydraulic conductivity: `K(-\psi) = K(\psi)`. -/
@[simp]
theorem vgHydraulicConductivity_neg (Ks αvg n ψ : ℝ) :
    vgHydraulicConductivity Ks αvg n (-ψ) = vgHydraulicConductivity Ks αvg n ψ := by
  simp [vgHydraulicConductivity_def, vgWaterRetention_neg]

/-- Strict monotonicity: on `[0, ∞)`, `K(\psi)` is strictly decreasing in `\psi` for
`K_s > 0`, `\alpha_{vg} > 0`, and `n > 1`. -/
theorem vgHydraulicConductivity_strictAntiOn_nonneg {Ks αvg n : ℝ}
    (hKs : 0 < Ks) (hα : 0 < αvg) (hn : 1 < n) :
    StrictAntiOn (vgHydraulicConductivity Ks αvg n) (Ici 0) := by
  intro x hx y hy hxy
  rw [vgHydraulicConductivity_def, vgHydraulicConductivity_def,
    vgWaterRetention_rpow_inv_vgM hα.le hn x, vgWaterRetention_rpow_inv_vgM hα.le hn y,
    abs_of_nonneg hx, abs_of_nonneg hy]
  have hm_pos : 0 < vgM n := vgM_pos hn
  have hSe_pos : 0 < vgWaterRetention αvg n y := vgWaterRetention_pos hα.le n y
  have hsqrt_lt : Real.sqrt (vgWaterRetention αvg n y) <
      Real.sqrt (vgWaterRetention αvg n x) :=
    Real.sqrt_lt_sqrt hSe_pos.le (vgWaterRetention_strictAntiOn_nonneg hα hn hx hy hxy)
  have hpow : (αvg * x) ^ n < (αvg * y) ^ n :=
    Real.rpow_lt_rpow (mul_nonneg hα.le hx) (mul_lt_mul_of_pos_left hxy hα) (by linarith)
  have hpow_x : 0 ≤ (αvg * x) ^ n := Real.rpow_nonneg (mul_nonneg hα.le hx) n
  have hpow_y : 0 ≤ (αvg * y) ^ n := Real.rpow_nonneg (mul_nonneg hα.le hy) n
  have hu_lt : 1 / (1 + (αvg * y) ^ n) < 1 / (1 + (αvg * x) ^ n) :=
    one_div_lt_one_div_of_lt (by linarith) (by linarith)
  have hu_le : 1 / (1 + (αvg * x) ^ n) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  have hu_pos : 0 < 1 / (1 + (αvg * y) ^ n) := by positivity
  have hrpow_lt : (1 - 1 / (1 + (αvg * x) ^ n)) ^ vgM n <
      (1 - 1 / (1 + (αvg * y) ^ n)) ^ vgM n :=
    Real.rpow_lt_rpow (by linarith) (by linarith) hm_pos
  have hrpow_y : (1 - 1 / (1 + (αvg * y) ^ n)) ^ vgM n < 1 :=
    Real.rpow_lt_one (by linarith) (by linarith) hm_pos
  have hsq_lt : (1 - (1 - 1 / (1 + (αvg * y) ^ n)) ^ vgM n) ^ 2 <
      (1 - (1 - 1 / (1 + (αvg * x) ^ n)) ^ vgM n) ^ 2 := by nlinarith
  exact mul_lt_mul'' (mul_lt_mul_of_pos_left hsqrt_lt hKs) hsq_lt
    (mul_pos hKs (Real.sqrt_pos.mpr hSe_pos)).le (sq_nonneg _)

/-- Strict monotonicity: on `(-∞, 0]`, `K(\psi)` is strictly increasing in `\psi` for
`K_s > 0`, `\alpha_{vg} > 0`, and `n > 1`. -/
theorem vgHydraulicConductivity_strictMonoOn_nonpos {Ks αvg n : ℝ}
    (hKs : 0 < Ks) (hα : 0 < αvg) (hn : 1 < n) :
    StrictMonoOn (vgHydraulicConductivity Ks αvg n) (Iic 0) := by
  intro x hx y hy hxy
  have hnx : -x ∈ Ici (0 : ℝ) := neg_nonneg.mpr hx
  have hny : -y ∈ Ici (0 : ℝ) := neg_nonneg.mpr hy
  have hlt := vgHydraulicConductivity_strictAntiOn_nonneg hKs hα hn hny hnx (neg_lt_neg hxy)
  simpa using hlt

end VanGenuchten

/-! ### 1D Richards equation (`eqn:1d_richards`, `RK:eqn:rich_boundary2`) and nonlinearity -/

section RichardsPDE

/-- Darcy–Buckingham flux for the 1D Richards equation:
`q(t, x) = K(x, \psi(t, x)) * (\partial_x \psi(t, x) + 1)` (equation `(21)` of Section 4.2). -/
noncomputable def richardsFlux (K : ℝ → ℝ → ℝ) (ψ : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  K x (ψ t x) * (deriv (ψ t) x + 1)

theorem richardsFlux_def (K : ℝ → ℝ → ℝ) (ψ : ℝ → ℝ → ℝ) (t x : ℝ) :
    richardsFlux K ψ t x = K x (ψ t x) * (deriv (ψ t) x + 1) := by
  rfl

/-- Classical 1D nonlinear Richards equation on `(0, L)` for `t ∈ I`:
`∂_t ψ - ∂_x [ K(x, ψ) (∂_x ψ + 1) ] = 0` (equation `(21)`), with spatial continuity up to
`[0, L]`, temporal continuity at `t = 0`, Dirichlet boundary values `ψ(t, 0) = ψ₀`,
`ψ(t, L) = ψL` (equation `(22)`), and interior initial profile `ψ(0, x) = ψInit x` on `(0, L)`. -/
def IsRichardsSol (I : Set ℝ) (L : ℝ) (K : ℝ → ℝ → ℝ)
    (ψ₀ ψL : ℝ) (ψInit : ℝ → ℝ) (ψ : ℝ → ℝ → ℝ) : Prop :=
  (∀ t ∈ I, ContinuousOn (ψ t) (Icc 0 L)) ∧
  (∀ x ∈ Ioo 0 L, ContinuousWithinAt (fun s ↦ ψ s x) (insert 0 I) 0) ∧
  (∀ t ∈ I, ∀ x ∈ Ioo 0 L,
    DifferentiableAt ℝ (fun s ↦ ψ s x) t ∧
    DifferentiableAt ℝ (ψ t) x ∧
    DifferentiableAt ℝ (fun y ↦ richardsFlux K ψ t y) x ∧
    deriv (fun s ↦ ψ s x) t - deriv (fun y ↦ richardsFlux K ψ t y) x = 0) ∧
  (∀ t ∈ I, ψ t 0 = ψ₀ ∧ ψ t L = ψL) ∧
  (∀ x ∈ Ioo 0 L, ψ 0 x = ψInit x)

theorem isRichardsSol_def (I : Set ℝ) (L : ℝ) (K : ℝ → ℝ → ℝ)
    (ψ₀ ψL : ℝ) (ψInit : ℝ → ℝ) (ψ : ℝ → ℝ → ℝ) :
    IsRichardsSol I L K ψ₀ ψL ψInit ψ ↔
      (∀ t ∈ I, ContinuousOn (ψ t) (Icc 0 L)) ∧
      (∀ x ∈ Ioo 0 L, ContinuousWithinAt (fun s ↦ ψ s x) (insert 0 I) 0) ∧
      (∀ t ∈ I, ∀ x ∈ Ioo 0 L,
        DifferentiableAt ℝ (fun s ↦ ψ s x) t ∧
        DifferentiableAt ℝ (ψ t) x ∧
        DifferentiableAt ℝ (fun y ↦ richardsFlux K ψ t y) x ∧
        deriv (fun s ↦ ψ s x) t - deriv (fun y ↦ richardsFlux K ψ t y) x = 0) ∧
      (∀ t ∈ I, ψ t 0 = ψ₀ ∧ ψ t L = ψL) ∧
      (∀ x ∈ Ioo 0 L, ψ 0 x = ψInit x) :=
  Iff.rfl

@[simp, grind =]
theorem isRichardsSol_iff (I : Set ℝ) (L : ℝ) (K : ℝ → ℝ → ℝ)
    (ψ₀ ψL : ℝ) (ψInit : ℝ → ℝ) (ψ : ℝ → ℝ → ℝ) :
    IsRichardsSol I L K ψ₀ ψL ψInit ψ ↔
      (∀ t ∈ I, ContinuousOn (ψ t) (Icc 0 L)) ∧
      (∀ x ∈ Ioo 0 L, ContinuousWithinAt (fun s ↦ ψ s x) (insert 0 I) 0) ∧
      (∀ t ∈ I, ∀ x ∈ Ioo 0 L,
        DifferentiableAt ℝ (fun s ↦ ψ s x) t ∧
        DifferentiableAt ℝ (ψ t) x ∧
        DifferentiableAt ℝ (fun y ↦ richardsFlux K ψ t y) x ∧
        deriv (fun s ↦ ψ s x) t - deriv (fun y ↦ richardsFlux K ψ t y) x = 0) ∧
      (∀ t ∈ I, ψ t 0 = ψ₀ ∧ ψ t L = ψL) ∧
      (∀ x ∈ Ioo 0 L, ψ 0 x = ψInit x) :=
  Iff.rfl

/-- Bridge from Section 4.2's pathwise van Genuchten–Richards PDE `IsRichardsSol` (with random
saturated hydraulic conductivity `Ks : ℝ → Ω → ℝ` on `I = univ` and `0 < L`) to Section 2's
general stochastic PDE formulation `IsSPDESolution` (``, ``). -/
theorem IsRichardsSol.toIsSPDESolution {Ω : Type*} {L : ℝ} (hL : 0 < L)
    (αvg n : ℝ) {Ks : ℝ → Ω → ℝ} {ψ₀ ψL : ℝ} {ψInit : ℝ → Ω → ℝ} {ψ : ℝ → ℝ → Ω → ℝ}
    (hSol : ∀ ω, IsRichardsSol univ L
      (fun x p ↦ vgHydraulicConductivity (Ks x ω) αvg n p)
      ψ₀ ψL (fun x ↦ ψInit x ω) (fun t x ↦ ψ t x ω)) :
    IsSPDESolution
      (fun x v Ks_ω t ↦
        deriv (fun s ↦ v s x) t -
          deriv (fun y ↦
            richardsFlux (fun z p ↦ vgHydraulicConductivity (Ks_ω z) αvg n p) v t y) x)
      (fun x v _ t ↦ v t x)
      (Ioo 0 L) ({0, L} : Set ℝ) Ks (fun _ _ _ ↦ 0)
      (fun _ x _ ↦ if x = 0 then ψ₀ else ψL) ψ := by
  rw [isSPDESolution_iff]
  refine ⟨fun ω t x hx ↦ ((hSol ω).2.2.1 t (mem_univ t) x hx).2.2.2, fun ω t x hxbdy ↦ ?_⟩
  rcases hxbdy with rfl | rfl
  · simp [((hSol ω).2.2.2.1 t (mem_univ t)).1]
  · simp [hL.ne', ((hSol ω).2.2.2.1 t (mem_univ t)).2]

/-- Bridge from Section 4.2's pathwise van Genuchten–Richards PDE `IsRichardsSol` (with random
saturated hydraulic conductivity `Ks : ℝ → Ω → ℝ` on `I = univ` and `0 < L`) to Section 2's
topological-frontier stochastic PDE formulation `IsSPDESolutionOn` on `Ioo 0 L`. -/
theorem IsRichardsSol.toIsSPDESolutionOn {Ω : Type*} {L : ℝ} (hL : 0 < L)
    (αvg n : ℝ) {Ks : ℝ → Ω → ℝ} {ψ₀ ψL : ℝ} {ψInit : ℝ → Ω → ℝ} {ψ : ℝ → ℝ → Ω → ℝ}
    (hSol : ∀ ω, IsRichardsSol univ L
      (fun x p ↦ vgHydraulicConductivity (Ks x ω) αvg n p)
      ψ₀ ψL (fun x ↦ ψInit x ω) (fun t x ↦ ψ t x ω)) :
    IsSPDESolutionOn
      (fun x v Ks_ω t ↦
        deriv (fun s ↦ v s x) t -
          deriv (fun y ↦
            richardsFlux (fun z p ↦ vgHydraulicConductivity (Ks_ω z) αvg n p) v t y) x)
      (fun x v _ t ↦ v t x)
      (Ioo 0 L) Ks (fun _ _ _ ↦ 0)
      (fun _ x _ ↦ if x = 0 then ψ₀ else ψL) ψ := by
  rw [isSPDESolutionOn_def, frontier_Ioo hL]
  exact IsRichardsSol.toIsSPDESolution hL αvg n hSol

/-- Hydrostatic equilibrium `\psi(t, x) = \psi_0 - x` (unit downward head gradient
`\partial_x \psi + 1 = 0`) solves the 1D Richards equation identically (including spatial and
temporal boundary/initial continuity) for every hydraulic conductivity function `K`, with boundary
values `(\psi_0, \psi_0 - L)`. -/
theorem isRichardsSol_hydrostatic (I : Set ℝ) (L : ℝ) (K : ℝ → ℝ → ℝ) (ψ₀ : ℝ) :
    IsRichardsSol I L K ψ₀ (ψ₀ - L) (fun x ↦ ψ₀ - x) (fun _ x ↦ ψ₀ - x) := by
  have hderiv : ∀ x : ℝ, deriv (fun y : ℝ ↦ ψ₀ - y) x = -1 := fun x ↦ by
    have h : HasDerivAt (fun y : ℝ ↦ ψ₀ - y) (0 - 1) x :=
      (hasDerivAt_const x ψ₀).sub (hasDerivAt_id x)
    have hd := h.deriv
    simp [hd]
  have hflux : ∀ t x : ℝ, richardsFlux K (fun _ y ↦ ψ₀ - y) t x = 0 := fun t x ↦ by
    rw [richardsFlux, hderiv x]
    ring
  refine ⟨fun _ _ ↦ (continuous_const.sub continuous_id).continuousOn,
    fun _ _ ↦ continuousWithinAt_const, fun t _ x _ ↦ ?_, fun _ _ ↦ ?_, fun _ _ ↦ rfl⟩
  · have hdt : DifferentiableAt ℝ (fun _ : ℝ ↦ ψ₀ - x) t := differentiableAt_const _
    have hdx : DifferentiableAt ℝ (fun y : ℝ ↦ ψ₀ - y) x :=
      (differentiableAt_const ψ₀).sub differentiableAt_id
    have hqf : (fun y ↦ richardsFlux K (fun _ z ↦ ψ₀ - z) t y) = fun _ ↦ (0 : ℝ) :=
      funext (hflux t)
    rw [hqf]
    refine ⟨hdt, hdx, differentiableAt_const 0, ?_⟩
    simp
  · simp

/-- Failure of linear superposition for the van Genuchten–Richards flux operator (Section 4.2,
line 263): for `K_s = 1`, `\alpha_{vg} = 1`, `n = 2`, the constant pressure-head profiles
`\psi_1 \equiv 1` and `\psi_2 \equiv -1` have `K(\pm 1) < K(0) = 1`, so
`richardsFlux K (\psi_1 + \psi_2) ≠ richardsFlux K \psi_1 + richardsFlux K \psi_2`. -/
theorem richards_superposition_fails :
    let K : ℝ → ℝ → ℝ := fun _ ψ ↦ vgHydraulicConductivity 1 1 2 ψ
    let ψ₁ : ℝ → ℝ → ℝ := fun _ _ ↦ 1
    let ψ₂ : ℝ → ℝ → ℝ := fun _ _ ↦ -1
    richardsFlux K (fun t x ↦ ψ₁ t x + ψ₂ t x) 0 0 ≠
      richardsFlux K ψ₁ 0 0 + richardsFlux K ψ₂ 0 0 := by
  dsimp only
  have hK0 : vgHydraulicConductivity 1 1 2 0 = 1 :=
    vgHydraulicConductivity_zero 1 1 (by norm_num)
  have hK1_eq : vgHydraulicConductivity 1 1 2 (-1) = vgHydraulicConductivity 1 1 2 1 := by
    simp [vgHydraulicConductivity_def, vgWaterRetention_neg]
  have hK1_lt : vgHydraulicConductivity 1 1 2 1 < 1 / 2 := by
    rw [vgHydraulicConductivity_def, vgWaterRetention_rpow_inv_vgM (by norm_num) (by norm_num)]
    have hm : vgM 2 = 1 / 2 := by rw [vgM]; norm_num
    rw [hm, vgWaterRetention_def, hm]
    have harg : (1 : ℝ) + ((1 : ℝ) * |(1 : ℝ)|) ^ (2 : ℝ) = 2 := by norm_num
    rw [harg]
    have hhalf_rpow : (1 / 2 : ℝ) ^ (1 / 2 : ℝ) = Real.sqrt (1 / 2) := by
      rw [Real.sqrt_eq_rpow]
    have hsub : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    rw [hsub, hhalf_rpow]
    have hsqrt_half_gt : (7 / 10 : ℝ) < Real.sqrt (1 / 2) := by
      rw [Real.lt_sqrt (by norm_num)]
      norm_num
    have hsqrt_half_le : Real.sqrt (1 / 2) ≤ 1 := by
      rw [Real.sqrt_le_one]
      norm_num
    have hsqrt_s_le : Real.sqrt (Real.sqrt (1 / 2)) ≤ 1 := by
      rw [Real.sqrt_le_one]
      exact hsqrt_half_le
    have hsqrt_s_nonneg : 0 ≤ Real.sqrt (Real.sqrt (1 / 2)) := Real.sqrt_nonneg _
    have hfac_lt : (1 - Real.sqrt (1 / 2)) ^ 2 < 1 / 10 := by nlinarith
    have hfac_nonneg : 0 ≤ (1 - Real.sqrt (1 / 2)) ^ 2 := sq_nonneg _
    nlinarith
  have hlhs : richardsFlux (fun _ ψ ↦ vgHydraulicConductivity 1 1 2 ψ) (fun _ _ ↦ 1 + -1) 0 0 =
      1 := by
    have hsum : (fun _ : ℝ ↦ (1 : ℝ) + -1) = fun _ ↦ (0 : ℝ) := funext fun _ ↦ by ring
    rw [richardsFlux, hsum, deriv_const, zero_add, mul_one, add_neg_cancel]
    exact hK0
  have hrhs :
      richardsFlux (fun _ ψ ↦ vgHydraulicConductivity 1 1 2 ψ) (fun _ _ ↦ 1) 0 0 +
      richardsFlux (fun _ ψ ↦ vgHydraulicConductivity 1 1 2 ψ) (fun _ _ ↦ -1) 0 0 =
        2 * vgHydraulicConductivity 1 1 2 1 := by
    simp only [richardsFlux, deriv_const, zero_add, mul_one, hK1_eq]
    ring
  rw [hlhs, hrhs]
  linarith

/-- Failure of linear superposition for the 1D van Genuchten–Richards PDE (Section 4.2, line 263):
on `(0, L)` for any `L > 0` with `K_s = 1`, `\alpha_{vg} = 1`, `n = 2`, the two hydrostatic
profiles `\psi_1(t, x) = (L + 1) - x` and `\psi_2(t, x) = (L + 2) - x` are genuine solutions of
`IsRichardsSol`, whereas their sum `\psi_1 + \psi_2` fails to solve `IsRichardsSol` with the
summed Dirichlet boundary values and initial data. -/
theorem richards_pde_superposition_fails {L : ℝ} (hL : 0 < L) :
    let K : ℝ → ℝ → ℝ := fun _ ψ ↦ vgHydraulicConductivity 1 1 2 ψ
    let ψ₁ : ℝ → ℝ → ℝ := fun _ x ↦ (L + 1) - x
    let ψ₂ : ℝ → ℝ → ℝ := fun _ x ↦ (L + 2) - x
    IsRichardsSol univ L K (L + 1) 1 (fun x ↦ (L + 1) - x) ψ₁ ∧
    IsRichardsSol univ L K (L + 2) 2 (fun x ↦ (L + 2) - x) ψ₂ ∧
    ¬ IsRichardsSol univ L K ((L + 1) + (L + 2)) (1 + 2)
        (fun x ↦ ((L + 1) - x) + ((L + 2) - x)) (fun t x ↦ ψ₁ t x + ψ₂ t x) := by
  dsimp only
  have h1 : IsRichardsSol univ L (fun _ ψ ↦ vgHydraulicConductivity 1 1 2 ψ)
      (L + 1) 1 (fun x ↦ (L + 1) - x) (fun _ x ↦ (L + 1) - x) := by
    convert isRichardsSol_hydrostatic univ L
      (fun _ ψ ↦ vgHydraulicConductivity 1 1 2 ψ) (L + 1) using 2; ring
  have h2 : IsRichardsSol univ L (fun _ ψ ↦ vgHydraulicConductivity 1 1 2 ψ)
      (L + 2) 2 (fun x ↦ (L + 2) - x) (fun _ x ↦ (L + 2) - x) := by
    convert isRichardsSol_hydrostatic univ L
      (fun _ ψ ↦ vgHydraulicConductivity 1 1 2 ψ) (L + 2) using 2; ring
  refine ⟨h1, h2, fun hSum ↦ ?_⟩
  let K : ℝ → ℝ → ℝ := fun _ ψ ↦ vgHydraulicConductivity 1 1 2 ψ
  let ψSum : ℝ → ℝ → ℝ := fun _ x ↦ ((L + 1) - x) + ((L + 2) - x)
  let q : ℝ → ℝ := fun y ↦ richardsFlux K ψSum 0 y
  have hDiff : ∀ z ∈ Ioo 0 L, DifferentiableAt ℝ q z :=
    fun z hz ↦ (hSum.2.2.1 0 (mem_univ 0) z hz).2.2.1
  have hDerivZero : ∀ z ∈ Ioo 0 L, deriv q z = 0 := by
    intro z hz
    have hpde := (hSum.2.2.1 0 (mem_univ 0) z hz).2.2.2
    have hdt : deriv (fun _ : ℝ ↦ ((L + 1) - z) + ((L + 2) - z)) 0 = 0 := deriv_const 0 _
    dsimp only [q]; linarith
  have hab : L / 4 < 3 * L / 4 := by linarith
  have hIcc : Icc (L / 4) (3 * L / 4) ⊆ Ioo 0 L :=
    fun z hz ↦ ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have hCont : ContinuousOn q (Icc (L / 4) (3 * L / 4)) :=
    fun z hz ↦ (hDiff z (hIcc hz)).continuousAt.continuousWithinAt
  have hHasDeriv : ∀ z ∈ Ioo (L / 4) (3 * L / 4), HasDerivAt q 0 z := fun z hz ↦ by
    have hzIoo : z ∈ Ioo 0 L := hIcc (Ioo_subset_Icc_self hz)
    simpa [hDerivZero z hzIoo] using (hDiff z hzIoo).hasDerivAt
  obtain ⟨_, _, hc⟩ := exists_hasDerivAt_eq_slope q (fun _ ↦ 0) hab hCont hHasDeriv
  have hba_ne : 3 * L / 4 - L / 4 ≠ 0 := (sub_pos.mpr hab).ne'
  have hq_eq : q (L / 4) = q (3 * L / 4) := by
    rw [eq_comm, div_eq_zero_iff] at hc
    rcases hc with h | h
    · linarith
    · exact absurd h hba_ne
  have hq_formula : ∀ y : ℝ, q y = -vgHydraulicConductivity 1 1 2 (2 * L + 3 - 2 * y) := by
    intro y
    have hd : HasDerivAt (fun z : ℝ ↦ ((L + 1) - z) + ((L + 2) - z)) ((0 - 1) + (0 - 1)) y :=
      ((hasDerivAt_const y (L + 1)).sub (hasDerivAt_id y)).add
        ((hasDerivAt_const y (L + 2)).sub (hasDerivAt_id y))
    have hderiv_sum : deriv (fun z : ℝ ↦ ((L + 1) - z) + ((L + 2) - z)) y = -2 := by
      linarith [hd.deriv]
    have harg_eq : ((L + 1) - y) + ((L + 2) - y) = 2 * L + 3 - 2 * y := by ring
    simp only [q, richardsFlux, K, ψSum, hderiv_sum, harg_eq]
    ring
  have hp_b_nonneg : 2 * L + 3 - 2 * (3 * L / 4) ∈ Ici (0 : ℝ) :=
    show 0 ≤ 2 * L + 3 - 2 * (3 * L / 4) by linarith
  have hp_a_nonneg : 2 * L + 3 - 2 * (L / 4) ∈ Ici (0 : ℝ) :=
    show 0 ≤ 2 * L + 3 - 2 * (L / 4) by linarith
  have hp_lt : 2 * L + 3 - 2 * (3 * L / 4) < 2 * L + 3 - 2 * (L / 4) := by linarith
  have hK_lt : vgHydraulicConductivity 1 1 2 (2 * L + 3 - 2 * (L / 4)) <
      vgHydraulicConductivity 1 1 2 (2 * L + 3 - 2 * (3 * L / 4)) :=
    vgHydraulicConductivity_strictAntiOn_nonneg zero_lt_one zero_lt_one one_lt_two
      hp_b_nonneg hp_a_nonneg hp_lt
  rw [hq_formula (L / 4), hq_formula (3 * L / 4)] at hq_eq
  linarith

end RichardsPDE

end Papers.arxiv_2103_03316

