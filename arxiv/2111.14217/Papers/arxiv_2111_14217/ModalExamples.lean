module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anıl Zenginoğlu, "A Null Infinity Layer for
   Wave Scattering", arXiv:2111.14217, https://arxiv.org/abs/2111.14217, DOI:
   https://doi.org/10.1137/25m1760404. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_14217.CylinderHelmholtz
public import Papers.arxiv_2111_14217.NullInfinityCompactification
public import Papers.arxiv_2111_14217.SimpleCompactification

import PaperLib.Analysis.PlanarElasticScattering.CylindricalWave.WeberBessel
import PaperLib.Analysis.PlanarElasticScattering.CylindricalWave.Wronskian
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Modal Examples: 1D Plane Wave and 2D Single-Mode Hankel Compactification

Formalization of Section 5.1 (Example 1: Plane wave in 1D) and Section 5.1.1 (Example 2: Single
mode in 2D) of Anıl Zenginoğlu, *A Null Infinity Layer for Wave Scattering* (`arXiv:2111.14217`,
`helmholtz.tex`, lines 306–397), verified under standard Lean
axioms.

## Main declarations

* **Section 5.1 (1D plane wave and NIC transformation)**:
  `outgoingPlaneWave1D_solves_exteriorBVP`, `nic1DOp`, `nic1DRescale`,
  `nicGeneralRescale_zero_eq_nic1DRescale`, `nicSpecificOp_zero_eq_nic1DOp`,
  `nic1DOp_nic1DRescale`, `nic1DOp_nic1DRescale_eq_zero_iff`, `nic1DRescale_at_nicInvMap`,
  `nic1DOp_at_one`, `nic1DOp_at_one_eq_zero_iff`, `nic1DRescale_outgoingPlaneWave1D`,
  `nic1DOp_outgoingPlaneWave1D_div`, `outgoingPlaneWave1D_div_solves_nic1DBVP`,
  `nic1DRescale_outgoingPlaneWave1D_self`, `characteristic_rescale_outgoingPlaneWave1D`,
  `planeWave1D_numericalExample_summary`.
* **Section 5.1.1 (2D single-mode radial equation, behavioral BC, radial-derivative discrepancy,
  and far-field limit)**:
  `radialHelmholtz2DOp`, `polarHelmholtz2DOp_angularMode`,
  `polarHelmholtz2DOp_angularMode_eq_zero_iff`, `radialHelmholtz2DOp_hankelH1Int`,
  `erratum_radial_mode_2d_counterexample`, `nic2DModeOp`, `nic2DModeRescale`,
  `nic2DModeOp_nic2DModeRescale`, `nic2DModeOp_nic2DModeRescale_eq_zero_iff`,
  `nic2DModeOp_at_one`, `nic2DModeOp_at_one_eq_zero_iff`, `nic2DHankelMode`,
  `nic2DHankelMode_eq_nic2DModeRescale`, `nic2DModeOp_nic2DHankelMode`,
  `tendsto_nic2DHankelMode_one`, `tendsto_nic2DModeRescale_hankel_one`,
  `hankelMode2D_numericalExample_summary`.

## Source correspondence

`helmholtz.tex`, lines 306–397: Section 5.1 (lines 308–356: `\eqref{eq:oneD}`,
`\eqref{eq:hyp_1d}`, Fig. 2 , Fig. 3
) and Section 5.1.1 (lines 357–397: `\eqref{eq:hyp_2d}`,
`\eqref{eq:hankel_soln}`, Fig. 4 ).

## Formalization Notes

* `helmholtz.tex`, line 360: the 2D polar angular-mode equation omits the $\frac{1}{r}$ factor on
  $U_r$, printing $U_{rr} + U_r + (k^2 - m^2 / r^2) U = 0$ instead of
  $U_{rr} + \frac{1}{r} U_r + (k^2 - m^2 / r^2) U = 0$ (`radialHelmholtz2DOp`). Formalized and
  refuted on the paper's own single-mode Hankel solution $U(r) = H_0^{(1)}(r)$ ($k = 1$, $m = 0$)
  at $r = 2 > 0$ in `erratum_radial_mode_2d_counterexample`.
-/

public section

noncomputable section

namespace Papers.arxiv_2111_14217

open Complex Filter Real Set Topology
open scoped ContDiff

/-! ### Private analytic helpers -/

private lemma hasDerivAt_cexp_I_mul_ofReal (ξ : ℂ) (s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Complex.exp (Complex.I * ξ * (t : ℂ)))
      (Complex.I * ξ * Complex.exp (Complex.I * ξ * (s : ℂ))) s := by
  simpa [mul_comm, mul_assoc, mul_left_comm] using
    ((Complex.hasDerivAt_exp (Complex.I * ξ * (s : ℂ))).comp (s : ℂ)
      (hasDerivAt_const_mul (Complex.I * ξ))).comp_ofReal

private lemma contDiffAt_nicMap_of_ne_one {s : ℝ} (hs : s ≠ 1) :
    ContDiffAt ℝ 2 nicMap s := by
  rw [nicMap_def]
  exact contDiff_id.contDiffAt.div (contDiff_const.sub contDiff_id).contDiffAt
    (sub_ne_zero.mpr hs.symm)

private lemma contDiffAt_nicHeight_of_ne_one (K : ℝ) {s : ℝ} (hs : s ≠ 1) :
    ContDiffAt ℝ 2 (nicHeight K) s := by
  rw [nicHeight_def]
  exact (contDiffAt_nicMap_of_ne_one hs).sub (contDiff_id.div_const K).contDiffAt

private lemma hasDerivAt_nicHeight_of_ne_one (K : ℝ) {s : ℝ} (hs : s ≠ 1) :
    HasDerivAt (nicHeight K) (((1 - s) ^ 2)⁻¹ - 1 / K) s := by
  rw [nicHeight_def]
  have hd_lin : HasDerivAt (fun t : ℝ ↦ t / K) (1 / K) s := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id s).mul_const K⁻¹
  exact (hasDerivAt_nicMap hs).sub hd_lin

private lemma hasDerivAt_nicPhase (k K : ℝ) {s : ℝ} (hs : s ≠ 1) :
    HasDerivAt (fun t : ℝ ↦ Complex.exp (-Complex.I * (k : ℂ) * (nicHeight K t : ℂ)))
      ((-Complex.I * (k : ℂ) * (((((1 - s) ^ 2)⁻¹ - 1 / K : ℝ)) : ℂ)) *
        Complex.exp (-Complex.I * (k : ℂ) * (nicHeight K s : ℂ))) s := by
  simpa [mul_comm] using
    ((hasDerivAt_nicHeight_of_ne_one K hs).ofReal_comp.const_mul (-Complex.I * (k : ℂ))).cexp

private lemma hasDerivAt_comp_nicMap {w : ℝ → ℂ} {s : ℝ} (hs : s ≠ 1)
    (hw : DifferentiableAt ℝ w (nicMap s)) :
    HasDerivAt (fun t : ℝ ↦ w (nicMap t))
      (((((1 - s) ^ 2)⁻¹ : ℝ) : ℂ) * deriv w (nicMap s)) s := by
  simpa [Function.comp_def, Complex.real_smul] using
    (hw.hasFDerivAt.comp s (hasDerivAt_nicMap hs).hasFDerivAt).hasDerivAt

private lemma hasDerivAt_nicOmega_sq (ρ : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (nicOmega s : ℂ) ^ 2) (-2 * (nicOmega ρ : ℂ)) ρ := by
  have hreal : HasDerivAt (fun s : ℝ ↦ nicOmega s ^ 2) (-2 * nicOmega ρ) ρ := by
    simp only [nicOmega_apply]
    convert (((hasDerivAt_const ρ (1 : ℝ)).fun_sub (hasDerivAt_id' ρ)).fun_pow 2) using 1
    ring
  simpa only [Complex.ofReal_pow, Complex.ofReal_mul, Complex.ofReal_neg,
    Complex.ofReal_ofNat] using hreal.ofReal_comp

private lemma hasDerivAt_nicBoost_ofReal (K ρ : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (nicBoost K s : ℂ)) (2 * (nicOmega ρ : ℂ) / (K : ℂ)) ρ := by
  have hreal : HasDerivAt (nicBoost K) (2 * nicOmega ρ / K) ρ := by
    have hfun : nicBoost K = fun s : ℝ ↦ 1 - (1 - s) ^ 2 * K⁻¹ := by
      ext s; simp [nicBoost_apply, nicOmega_apply, div_eq_mul_inv]
    have hd1 : HasDerivAt (fun s : ℝ ↦ (1 - s) ^ 2) (2 * (1 - ρ) ^ (2 - 1) * (0 - 1)) ρ :=
      ((hasDerivAt_const ρ (1 : ℝ)).sub (hasDerivAt_id ρ)).pow 2
    rw [hfun, nicOmega_apply]
    convert (hasDerivAt_const ρ (1 : ℝ)).sub (hd1.mul_const K⁻¹) using 1
    ring
  simpa only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat] using
    hreal.ofReal_comp

/-! ### 1. Section 5.1 Example 1: Plane Wave in 1D -/

/-- The outgoing 1D plane wave $U(x) = e^{i k x}$ solves the exterior boundary value problem on
$[a, \infty)$ with Dirichlet datum $\Psi = e^{i k a}$ and outgoing Sommerfeld radiation condition
as $x \to \infty$. -/
theorem outgoingPlaneWave1D_solves_exteriorBVP (k a : ℝ) :
    (∀ x ∈ Set.Ici a, helmholtz1DOp k (outgoingPlaneWave1D k) x = 0) ∧
      outgoingPlaneWave1D k a = Complex.exp (Complex.I * (k : ℂ) * (a : ℂ)) ∧
      Filter.Tendsto (sommerfeld1DOp k (outgoingPlaneWave1D k)) Filter.atTop (nhds 0) :=
  ⟨fun x _ ↦ helmholtz1DOp_outgoingPlaneWave1D k x, outgoingPlaneWave1D_def k a,
    tendsto_sommerfeld1DOp_outgoingPlaneWave1D k⟩

/-- Transformed 1D null-infinity compactification (NIC) Helmholtz operator:
$\Omega^2 u_{\rho\rho} - 2(\Omega - i k (1 - \Omega^2 / K)) u_\rho
+ [k^2 (2 / K - \Omega^2 / K^2) + 2 i k \Omega / K] u$. -/
def nic1DOp (k K : ℝ) (u : ℝ → ℂ) (ρ : ℝ) : ℂ :=
  (nicOmega ρ : ℂ) ^ 2 * deriv (deriv u) ρ -
    2 * ((nicOmega ρ : ℂ) - Complex.I * (k : ℂ) * (1 - (nicOmega ρ : ℂ) ^ 2 / (K : ℂ))) *
      deriv u ρ +
    ((k : ℂ) ^ 2 * (2 / (K : ℂ) - (nicOmega ρ : ℂ) ^ 2 / (K : ℂ) ^ 2) +
      2 * Complex.I * (k : ℂ) * ((nicOmega ρ : ℂ) / (K : ℂ))) * u ρ

theorem nic1DOp_def (k K : ℝ) (u : ℝ → ℂ) :
    nic1DOp k K u = fun ρ ↦
      (nicOmega ρ : ℂ) ^ 2 * deriv (deriv u) ρ -
        2 * ((nicOmega ρ : ℂ) - Complex.I * (k : ℂ) * (1 - (nicOmega ρ : ℂ) ^ 2 / (K : ℂ))) *
          deriv u ρ +
        ((k : ℂ) ^ 2 * (2 / (K : ℂ) - (nicOmega ρ : ℂ) ^ 2 / (K : ℂ) ^ 2) +
          2 * Complex.I * (k : ℂ) * ((nicOmega ρ : ℂ) / (K : ℂ))) * u ρ := by rfl

@[simp]
theorem nic1DOp_apply (k K : ℝ) (u : ℝ → ℂ) (ρ : ℝ) :
    nic1DOp k K u ρ =
      (nicOmega ρ : ℂ) ^ 2 * deriv (deriv u) ρ -
        2 * ((nicOmega ρ : ℂ) - Complex.I * (k : ℂ) * (1 - (nicOmega ρ : ℂ) ^ 2 / (K : ℂ))) *
          deriv u ρ +
        ((k : ℂ) ^ 2 * (2 / (K : ℂ) - (nicOmega ρ : ℂ) ^ 2 / (K : ℂ) ^ 2) +
          2 * Complex.I * (k : ℂ) * ((nicOmega ρ : ℂ) / (K : ℂ))) * u ρ := by rfl

/-- One-dimensional NIC rescaling $u(\rho) = e^{-i k h(\rho)} U(g(\rho))$ with $g = \mathrm{nicMap}$
and $h = \mathrm{nicHeight}\ K$. -/
def nic1DRescale (k K : ℝ) (U : ℝ → ℂ) (ρ : ℝ) : ℂ :=
  Complex.exp (-Complex.I * (k : ℂ) * (nicHeight K ρ : ℂ)) * U (nicMap ρ)

theorem nic1DRescale_def (k K : ℝ) (U : ℝ → ℂ) :
    nic1DRescale k K U = fun ρ ↦
      Complex.exp (-Complex.I * (k : ℂ) * (nicHeight K ρ : ℂ)) * U (nicMap ρ) := by rfl

@[simp]
theorem nic1DRescale_apply (k K : ℝ) (U : ℝ → ℂ) (ρ : ℝ) :
    nic1DRescale k K U ρ =
      Complex.exp (-Complex.I * (k : ℂ) * (nicHeight K ρ : ℂ)) * U (nicMap ρ) := by rfl

/-- Specializing `nicGeneralRescale` to $d = 1$ ($n = 0$) recovers `nic1DRescale`. -/
theorem nicGeneralRescale_zero_eq_nic1DRescale (k K : ℝ) (U : ℝ → ℂ) (ρ : ℝ)
    (q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1) :
    nicGeneralRescale 0 k nicMap (nicHeight K) (fun r _ ↦ U r) ρ q = nic1DRescale k K U ρ := by
  simp [nicGeneralRescale_apply, nic1DRescale_apply]

/-- Specializing `nicSpecificOp` to $d = 1$ ($n = 0$) on radially dependent fields recovers
`nic1DOp`. -/
theorem nicSpecificOp_zero_eq_nic1DOp (k K : ℝ) (u : ℝ → ℂ) (ρ : ℝ)
    (q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1) :
    nicSpecificOp 0 k K (fun s _ ↦ u s) ρ q = nic1DOp k K u ρ := by
  rw [nicSpecificOp_apply, sphereLaplacianC_const, nic1DOp_apply]
  simp only [CharP.cast_eq_zero, neg_zero, zero_mul, zero_div, mul_zero, add_zero, sub_zero]

private theorem nic1DOp_nic1DRescale_of_ne_one {k K : ℝ} (hK : K ≠ 0) {U : ℝ → ℂ} {ρ : ℝ}
    (hρ : ρ ≠ 1) (hU : ContDiffAt ℝ 2 U (nicMap ρ)) :
    nic1DOp k K (nic1DRescale k K U) ρ =
      (1 / (nicOmega ρ : ℂ) ^ 2) *
        Complex.exp (-Complex.I * (k : ℂ) * (nicHeight K ρ : ℂ)) *
        helmholtz1DOp k U (nicMap ρ) := by
  let E : ℝ → ℂ := fun s ↦ Complex.exp (-Complex.I * (k : ℂ) * (nicHeight K s : ℂ))
  let u : ℝ → ℂ := nic1DRescale k K U
  have hE_cd : ContDiffAt ℝ 2 E ρ :=
    Complex.contDiff_exp.contDiffAt.comp ρ
      (contDiff_const.contDiffAt.mul
        (Complex.ofRealCLM.contDiff.contDiffAt.comp ρ (contDiffAt_nicHeight_of_ne_one K hρ)))
  have hu_cd : ContDiffAt ℝ 2 u ρ := by
    change ContDiffAt ℝ 2 (fun s ↦ E s * U (nicMap s)) ρ
    exact hE_cd.mul (hU.comp ρ (contDiffAt_nicMap_of_ne_one hρ))
  have hu_diff : DifferentiableAt ℝ u ρ := hu_cd.differentiableAt (by norm_num)
  have hdu_diff : DifferentiableAt ℝ (deriv u) ρ :=
    (hu_cd.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hdw_diff : DifferentiableAt ℝ (deriv U) (nicMap ρ) :=
    (hU.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hKc : (K : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hK
  have hΩc : (nicOmega ρ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by rw [nicOmega_apply]; exact sub_ne_zero.mpr hρ.symm)
  have hflux_ev : (fun s : ℝ ↦ (nicOmega s : ℂ) ^ 2 * deriv u s +
      Complex.I * (k : ℂ) * (nicBoost K s : ℂ) * u s) =ᶠ[𝓝 ρ]
      fun s : ℝ ↦ E s * deriv U (nicMap s) := by
    filter_upwards [eventually_ne_nhds hρ,
      (contDiffAt_nicMap_of_ne_one hρ).continuousAt.eventually
        ((hU.eventually (by simp)).mono fun r hr ↦ hr.differentiableAt (by norm_num))]
      with s hs hUs
    have hdu_s : deriv u s =
        ((-Complex.I * (k : ℂ) * (((((1 - s) ^ 2)⁻¹ - 1 / K : ℝ)) : ℂ)) * E s) * U (nicMap s) +
          E s * (((((1 - s) ^ 2)⁻¹ : ℝ) : ℂ) * deriv U (nicMap s)) := by
      change deriv (fun t ↦ E t * U (nicMap t)) s = _
      exact ((hasDerivAt_nicPhase k K hs).fun_mul (hasDerivAt_comp_nicMap hs hUs)).deriv
    have hs1c : (1 : ℂ) - (s : ℂ) ≠ 0 := by
      exact_mod_cast (sub_ne_zero.mpr hs.symm : 1 - s ≠ 0)
    rw [hdu_s]
    simp only [u, E, nic1DRescale_apply, nicBoost_apply, nicOmega_apply]
    push_cast
    field_simp [hs1c, hKc]
    ring
  have hflux_at : E ρ * deriv U (nicMap ρ) =
      (nicOmega ρ : ℂ) ^ 2 * deriv u ρ + Complex.I * (k : ℂ) * (nicBoost K ρ : ℂ) * u ρ :=
    hflux_ev.self_of_nhds.symm
  have hE_at : HasDerivAt E
      ((-Complex.I * (k : ℂ) * (((((1 - ρ) ^ 2)⁻¹ - 1 / K : ℝ)) : ℂ)) * E ρ) ρ :=
    hasDerivAt_nicPhase k K hρ
  have hL := ((hasDerivAt_nicOmega_sq ρ).fun_mul hdu_diff.hasDerivAt).fun_add
    (((hasDerivAt_nicBoost_ofReal K ρ).const_mul (Complex.I * (k : ℂ))).fun_mul
      hu_diff.hasDerivAt)
  have hR := hE_at.fun_mul (hasDerivAt_comp_nicMap hρ hdw_diff)
  have hd_eq : -2 * (nicOmega ρ : ℂ) * deriv u ρ + (nicOmega ρ : ℂ) ^ 2 * deriv (deriv u) ρ +
      (Complex.I * (k : ℂ) * (2 * (nicOmega ρ : ℂ) / (K : ℂ)) * u ρ +
        Complex.I * (k : ℂ) * (nicBoost K ρ : ℂ) * deriv u ρ) =
      (-Complex.I * (k : ℂ) * (((((1 - ρ) ^ 2)⁻¹ - 1 / K : ℝ)) : ℂ)) *
        (E ρ * deriv U (nicMap ρ)) +
      E ρ * (((((1 - ρ) ^ 2)⁻¹ : ℝ) : ℂ) * deriv (deriv U) (nicMap ρ)) := by
    have h0 := hL.deriv.symm.trans (hflux_ev.deriv_eq.trans hR.deriv)
    linear_combination h0
  have hΩ_eq : (1 : ℂ) - (ρ : ℂ) = (nicOmega ρ : ℂ) := by simp [nicOmega_apply]
  have hu_at : u ρ = E ρ * U (nicMap ρ) := rfl
  rw [hflux_at] at hd_eq
  simp only [nicBoost_apply, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_div,
    Complex.ofReal_pow, Complex.ofReal_inv, hΩ_eq] at hd_eq
  rw [nic1DOp_apply, helmholtz1DOp_def]
  change (nicOmega ρ : ℂ) ^ 2 * deriv (deriv u) ρ -
    2 * ((nicOmega ρ : ℂ) - Complex.I * (k : ℂ) * (1 - (nicOmega ρ : ℂ) ^ 2 / (K : ℂ))) *
      deriv u ρ +
    ((k : ℂ) ^ 2 * (2 / (K : ℂ) - (nicOmega ρ : ℂ) ^ 2 / (K : ℂ) ^ 2) +
      2 * Complex.I * (k : ℂ) * ((nicOmega ρ : ℂ) / (K : ℂ))) * u ρ =
    1 / (nicOmega ρ : ℂ) ^ 2 * E ρ * (deriv (deriv U) (nicMap ρ) + (k : ℂ) ^ 2 * U (nicMap ρ))
  rw [hu_at] at hd_eq ⊢
  field_simp [hΩc, hKc] at hd_eq ⊢
  linear_combination hd_eq -
    ((k : ℂ) ^ 2 * ((K : ℂ) - (nicOmega ρ : ℂ) ^ 2) ^ 2 * E ρ * U (nicMap ρ)) * Complex.I_sq

/-- Exact 1D NIC conjugation identity on $[0, 1)$ (`K ≠ 0`): `nic1DOp` applied to
`nic1DRescale k K U` pulls back `helmholtz1DOp k U` at $x = \mathrm{nicMap}\ \rho$. -/
theorem nic1DOp_nic1DRescale {k K : ℝ} (hK : K ≠ 0) {U : ℝ → ℂ} {ρ : ℝ}
    (hρ : ρ ∈ Set.Ico 0 1) (hU : ContDiffAt ℝ 2 U (nicMap ρ)) :
    nic1DOp k K (nic1DRescale k K U) ρ =
      (1 / (nicOmega ρ : ℂ) ^ 2) *
        Complex.exp (-Complex.I * (k : ℂ) * (nicHeight K ρ : ℂ)) *
        helmholtz1DOp k U (nicMap ρ) :=
  nic1DOp_nic1DRescale_of_ne_one hK hρ.2.ne hU

/-- Equivalence of the 1D NIC equation on `nic1DRescale k K U` and the standard 1D Helmholtz
equation on $U$ across $\rho \in [0, 1)$ (`K ≠ 0`). -/
theorem nic1DOp_nic1DRescale_eq_zero_iff {k K : ℝ} (hK : K ≠ 0) {U : ℝ → ℂ} {ρ : ℝ}
    (hρ : ρ ∈ Set.Ico 0 1) (hU : ContDiffAt ℝ 2 U (nicMap ρ)) :
    nic1DOp k K (nic1DRescale k K U) ρ = 0 ↔ helmholtz1DOp k U (nicMap ρ) = 0 := by
  have hΩc : (nicOmega ρ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by rw [nicOmega_apply]; linarith [hρ.2])
  have hfac : (1 / (nicOmega ρ : ℂ) ^ 2) *
      Complex.exp (-Complex.I * (k : ℂ) * (nicHeight K ρ : ℂ)) ≠ 0 :=
    mul_ne_zero (one_div_ne_zero (pow_ne_zero 2 hΩc)) (Complex.exp_ne_zero _)
  rw [nic1DOp_nic1DRescale hK hρ hU, mul_eq_zero, or_iff_right hfac]

/-- Inner Dirichlet boundary condition transformation at
$\rho_a = \mathrm{nicInvMap}\ a = \frac{a}{1 + a}$ for $-1 < a$. -/
theorem nic1DRescale_at_nicInvMap (k K : ℝ) (U : ℝ → ℂ) {a : ℝ} (ha : -1 < a) :
    nic1DRescale k K U (nicInvMap a) =
      Complex.exp (-Complex.I * (k : ℂ) * ((a - nicInvMap a / K : ℝ) : ℂ)) * U a := by
  rw [nic1DRescale_apply, nicHeight_apply, nicMap_nicInvMap ha.ne']

/-- Evaluating `nic1DOp` at null infinity $\rho = 1$ ($\Omega(1) = 0$) degenerates to the
first-order outgoing operator. -/
theorem nic1DOp_at_one (k : ℝ) {K : ℝ} (hK : K ≠ 0) (u : ℝ → ℂ) :
    nic1DOp k K u 1 =
      2 * Complex.I * (k : ℂ) * (deriv u 1 - Complex.I * ((k : ℂ) / (K : ℂ)) * u 1) := by
  have hKc : (K : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hK
  rw [nic1DOp_apply, nicOmega_apply, sub_self, Complex.ofReal_zero]
  field_simp [hKc]
  ring_nf
  simp only [Complex.I_sq]
  ring

/-- Behavioral outer boundary condition at $\rho = 1$: for $k \ne 0$ and $K \ne 0$,
`nic1DOp k K u 1 = 0` is equivalent to $u_\rho(1) - i \frac{k}{K} u(1) = 0$. -/
theorem nic1DOp_at_one_eq_zero_iff {k K : ℝ} (hk : k ≠ 0) (hK : K ≠ 0) (u : ℝ → ℂ) :
    nic1DOp k K u 1 = 0 ↔ deriv u 1 - Complex.I * ((k : ℂ) / (K : ℂ)) * u 1 = 0 := by
  have hfac : 2 * Complex.I * (k : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr hk)
  rw [nic1DOp_at_one k hK u, mul_eq_zero, or_iff_right hfac]

/-- Under `nic1DRescale` (`K ≠ 0`), the wavenumber of `outgoingPlaneWave1D k` is divided by $K$,
yielding `outgoingPlaneWave1D (k / K)` ($e^{i (k / K) \rho}$). -/
theorem nic1DRescale_outgoingPlaneWave1D (k : ℝ) {K : ℝ} (hK : K ≠ 0) (ρ : ℝ) :
    nic1DRescale k K (outgoingPlaneWave1D k) ρ = outgoingPlaneWave1D (k / K) ρ := by
  have hKc : (K : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hK
  rw [nic1DRescale_apply, outgoingPlaneWave1D_def, outgoingPlaneWave1D_def, nicHeight_apply,
    ← Complex.exp_add]
  congr 1
  push_cast
  field_simp [hKc]
  ring

/-- The divided-wavenumber plane wave $u(\rho) = e^{i (k / K) \rho}$ solves `nic1DOp k K u ρ = 0`
globally for all $\rho \in \mathbb{R}$, including across null infinity $\rho = 1$. -/
theorem nic1DOp_outgoingPlaneWave1D_div (k : ℝ) {K : ℝ} (hK : K ≠ 0) (ρ : ℝ) :
    nic1DOp k K (outgoingPlaneWave1D (k / K)) ρ = 0 := by
  set ξ : ℂ := ((k / K : ℝ) : ℂ)
  have hd1 : deriv (outgoingPlaneWave1D (k / K)) =
      fun s : ℝ ↦ Complex.I * ξ * Complex.exp (Complex.I * ξ * (s : ℂ)) :=
    funext fun s ↦ (hasDerivAt_cexp_I_mul_ofReal ξ s).deriv
  have hd2 : deriv (deriv (outgoingPlaneWave1D (k / K))) ρ =
      (Complex.I * ξ) * (Complex.I * ξ * Complex.exp (Complex.I * ξ * (ρ : ℂ))) := by
    rw [hd1]
    exact ((hasDerivAt_cexp_I_mul_ofReal ξ ρ).const_mul (Complex.I * ξ)).deriv
  have hKc : (K : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hK
  rw [nic1DOp_apply, hd2, congrFun hd1 ρ, outgoingPlaneWave1D_def]
  dsimp only [ξ]
  rw [Complex.ofReal_div]
  field_simp [hKc]
  ring_nf
  simp only [Complex.I_sq]
  ring

/-- Complete solution verification for the transformed 1D NIC boundary value problem:
`outgoingPlaneWave1D (k / K)` satisfies the interior equation on $[\rho_a, 1]$, the inner
Dirichlet condition at $\rho_a = \mathrm{nicInvMap}\ a$ ($-1 < a$), and the behavioral boundary
condition at $\rho = 1$. -/
theorem outgoingPlaneWave1D_div_solves_nic1DBVP (k : ℝ) {K : ℝ} (hK : K ≠ 0) {a : ℝ}
    (ha : -1 < a) :
    (∀ ρ ∈ Set.Icc (nicInvMap a) 1, nic1DOp k K (outgoingPlaneWave1D (k / K)) ρ = 0) ∧
      outgoingPlaneWave1D (k / K) (nicInvMap a) =
        Complex.exp (-Complex.I * (k : ℂ) * ((a - nicInvMap a / K : ℝ) : ℂ)) *
          Complex.exp (Complex.I * (k : ℂ) * (a : ℂ)) ∧
      deriv (outgoingPlaneWave1D (k / K)) 1 -
        Complex.I * ((k : ℂ) / (K : ℂ)) * outgoingPlaneWave1D (k / K) 1 = 0 := by
  refine ⟨fun ρ _ ↦ nic1DOp_outgoingPlaneWave1D_div k hK ρ, ?_, ?_⟩
  · rw [← nic1DRescale_outgoingPlaneWave1D k hK (nicInvMap a), nic1DRescale_at_nicInvMap k K _ ha,
      outgoingPlaneWave1D_def]
  · simpa only [sommerfeld1DOp_def, Complex.ofReal_div] using
      sommerfeld1DOp_outgoingPlaneWave1D (k / K) 1

/-- High-frequency oscillation flattening: choosing $K = k \ne 0$ maps `outgoingPlaneWave1D k` to
the $k$-independent unit-wavenumber mode `outgoingPlaneWave1D 1` ($e^{i \rho}$). -/
theorem nic1DRescale_outgoingPlaneWave1D_self {k : ℝ} (hk : k ≠ 0) (ρ : ℝ) :
    nic1DRescale k k (outgoingPlaneWave1D k) ρ = outgoingPlaneWave1D 1 ρ := by
  rw [nic1DRescale_outgoingPlaneWave1D k hk ρ, div_self hk]

/-- Characteristic foliation rescaling: choosing $h(\rho) = g(\rho)$ flattens
`outgoingPlaneWave1D k` completely to the constant function $u(\rho) = 1$. -/
theorem characteristic_rescale_outgoingPlaneWave1D (k ρ : ℝ) :
    Complex.exp (-Complex.I * (k : ℂ) * (nicMap ρ : ℂ)) *
      outgoingPlaneWave1D k (nicMap ρ) = 1 := by
  rw [outgoingPlaneWave1D_def, ← Complex.exp_add]
  ring_nf
  exact Complex.exp_zero

/-- Concrete instantiation for $a = 1$, $k = 40$, and $\rho_a = 1/2$, comparing $K = 1$ and
$K = 40$ across $[1/2, 1]$. -/
theorem planeWave1D_numericalExample_summary :
    nicInvMap 1 = 1 / 2 ∧
      (∀ x ∈ Set.Ici (1 : ℝ), helmholtz1DOp 40 (outgoingPlaneWave1D 40) x = 0) ∧
      (∀ ρ ∈ Set.Ico (1 / 2 : ℝ) 1,
        nic1DRescale 40 1 (outgoingPlaneWave1D 40) ρ = outgoingPlaneWave1D 40 ρ ∧
          nic1DRescale 40 40 (outgoingPlaneWave1D 40) ρ = outgoingPlaneWave1D 1 ρ) ∧
      (∀ ρ ∈ Set.Icc (1 / 2 : ℝ) 1,
        nic1DOp 40 1 (outgoingPlaneWave1D 40) ρ = 0 ∧
          nic1DOp 40 40 (outgoingPlaneWave1D 1) ρ = 0) := by
  refine ⟨by rw [nicInvMap_apply]; norm_num,
    (outgoingPlaneWave1D_solves_exteriorBVP 40 1).1, fun ρ _ ↦ ?_, fun ρ _ ↦ ?_⟩
  · refine ⟨?_, nic1DRescale_outgoingPlaneWave1D_self (by norm_num) ρ⟩
    simpa using nic1DRescale_outgoingPlaneWave1D 40 one_ne_zero ρ
  · refine ⟨?_, ?_⟩
    · simpa using nic1DOp_outgoingPlaneWave1D_div 40 one_ne_zero ρ
    · simpa using nic1DOp_outgoingPlaneWave1D_div 40 (by norm_num : (40 : ℝ) ≠ 0) ρ

/-! ### 2. Section 5.1.1 Example 2: Single Mode in 2D -/

/-- Radial two-dimensional angular-mode Helmholtz operator
$U_{rr} + \frac{1}{r} U_r + \left(k^2 - \frac{m^2}{r^2}\right) U$. -/
def radialHelmholtz2DOp (k : ℝ) (m : ℤ) (U : ℝ → ℂ) (r : ℝ) : ℂ :=
  deriv (deriv U) r + (1 / (r : ℂ)) * deriv U r +
    ((k : ℂ) ^ 2 - (m : ℂ) ^ 2 / (r : ℂ) ^ 2) * U r

theorem radialHelmholtz2DOp_def (k : ℝ) (m : ℤ) (U : ℝ → ℂ) :
    radialHelmholtz2DOp k m U = fun r ↦
      deriv (deriv U) r + (1 / (r : ℂ)) * deriv U r +
        ((k : ℂ) ^ 2 - (m : ℂ) ^ 2 / (r : ℂ) ^ 2) * U r := by rfl

@[simp]
theorem radialHelmholtz2DOp_apply (k : ℝ) (m : ℤ) (U : ℝ → ℂ) (r : ℝ) :
    radialHelmholtz2DOp k m U r =
      deriv (deriv U) r + (1 / (r : ℂ)) * deriv U r +
        ((k : ℂ) ^ 2 - (m : ℂ) ^ 2 / (r : ℂ) ^ 2) * U r := by rfl

/-- Angular Fourier mode separation of `polarHelmholtz2DOp` on
$(r, \varphi) \mapsto U(r) e^{i m \varphi}$. -/
theorem polarHelmholtz2DOp_angularMode (k : ℝ) (m : ℤ) (U : ℝ → ℂ) (r θ : ℝ) :
    polarHelmholtz2DOp k (fun t φ ↦ U t * Complex.exp (Complex.I * (m : ℂ) * (φ : ℂ))) r θ =
      radialHelmholtz2DOp k m U r * Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)) := by
  set E : ℝ → ℂ := fun φ ↦ Complex.exp (Complex.I * (m : ℂ) * (φ : ℂ))
  have hdr1 : deriv (fun t ↦ U t * E θ) = fun t ↦ deriv U t * E θ :=
    funext fun t ↦ deriv_mul_const_field (E θ)
  have hdr2 : deriv (deriv (fun t ↦ U t * E θ)) r = deriv (deriv U) r * E θ := by
    rw [hdr1, deriv_mul_const_field]
  have hdθ1 : deriv (fun φ ↦ U r * E φ) = fun φ ↦ U r * (Complex.I * (m : ℂ) * E φ) :=
    funext fun φ ↦ ((hasDerivAt_cexp_I_mul_ofReal (m : ℂ) φ).const_mul (U r)).deriv
  have hdθ2 : deriv (deriv (fun φ ↦ U r * E φ)) θ = -(m : ℂ) ^ 2 * U r * E θ := by
    rw [hdθ1, (((hasDerivAt_cexp_I_mul_ofReal (m : ℂ) θ).const_mul
      (Complex.I * (m : ℂ))).const_mul (U r)).deriv]
    change U r * (Complex.I * (m : ℂ) * (Complex.I * (m : ℂ) * E θ)) = _
    linear_combination (m : ℂ) ^ 2 * U r * E θ * Complex.I_sq
  rw [polarHelmholtz2DOp_def, radialHelmholtz2DOp_apply]
  change deriv (deriv (fun t ↦ U t * E θ)) r + (1 / (r : ℂ)) * deriv (fun t ↦ U t * E θ) r +
      (1 / (r : ℂ) ^ 2) * deriv (deriv (fun φ ↦ U r * E φ)) θ + (k : ℂ) ^ 2 * (U r * E θ) =
    (deriv (deriv U) r + (1 / (r : ℂ)) * deriv U r +
      ((k : ℂ) ^ 2 - (m : ℂ) ^ 2 / (r : ℂ) ^ 2) * U r) * E θ
  rw [hdr2, congrFun hdr1 r, hdθ2]
  ring

/-- Vanishing of `polarHelmholtz2DOp` on an angular mode $U(r) e^{i m \varphi}$ is equivalent to
`radialHelmholtz2DOp k m U r = 0`. -/
theorem polarHelmholtz2DOp_angularMode_eq_zero_iff (k : ℝ) (m : ℤ) (U : ℝ → ℂ) (r θ : ℝ) :
    polarHelmholtz2DOp k (fun t φ ↦ U t * Complex.exp (Complex.I * (m : ℂ) * (φ : ℂ))) r θ = 0 ↔
      radialHelmholtz2DOp k m U r = 0 := by
  rw [polarHelmholtz2DOp_angularMode k m U r θ, mul_eq_zero,
    or_iff_left (Complex.exp_ne_zero _)]

/-- Every outgoing Hankel radial mode $r \mapsto H_m^{(1)}(k r)$ solves
`radialHelmholtz2DOp k m _ r = 0` on $(0, \infty)$ for $k > 0$. -/
theorem radialHelmholtz2DOp_hankelH1Int {k r : ℝ} (hk : 0 < k) (hr : 0 < r) (m : ℤ) :
    radialHelmholtz2DOp k m (fun t ↦ Complex.hankelH1Int m (k * t)) r = 0 :=
  (polarHelmholtz2DOp_angularMode_eq_zero_iff k m _ r 0).mp
    (polarHelmholtz2DOp_hankelMode hk hr m 0)

/-- Counterexample refuting the omission of the $\frac{1}{r}$ factor on $U_r$: for the single-mode
Hankel solution $U(r) = H_0^{(1)}(r)$ ($k = 1$, $m = 0$) at $r = 2 > 0$, `radialHelmholtz2DOp`
vanishes whereas $U_{rr} + U_r + (k^2 - m^2/r^2) U$ is nonzero. -/
theorem erratum_radial_mode_2d_counterexample :
    radialHelmholtz2DOp 1 0 (Complex.hankelH1Int 0) 2 = 0 ∧
      deriv (deriv (Complex.hankelH1Int 0)) 2 + deriv (Complex.hankelH1Int 0) 2 +
        ((1 : ℂ) ^ 2 - (0 : ℂ) ^ 2 / (2 : ℂ) ^ 2) * Complex.hankelH1Int 0 2 ≠ 0 := by
  have h0 : radialHelmholtz2DOp 1 0 (Complex.hankelH1Int 0) 2 = 0 := by
    simpa only [one_mul] using radialHelmholtz2DOp_hankelH1Int one_pos two_pos 0
  refine ⟨h0, fun hbad ↦ Complex.deriv_hankelH1Int_ne_zero 0 two_pos ?_⟩
  rw [radialHelmholtz2DOp_apply] at h0
  push_cast at h0
  norm_num at h0 hbad
  linear_combination 2 * hbad - 2 * h0

/-- Transformed 2D single-mode NIC operator:
$\Omega^2 u_{\rho\rho} - 2(\Omega - i k (1 - \Omega^2 / K)) u_\rho
+ [k^2 (2 / K - \Omega^2 / K^2) - (m^2 - 1/4) / \rho^2 + 2 i k \Omega / K] u$. -/
def nic2DModeOp (k K : ℝ) (m : ℤ) (u : ℝ → ℂ) (ρ : ℝ) : ℂ :=
  (nicOmega ρ : ℂ) ^ 2 * deriv (deriv u) ρ -
    2 * ((nicOmega ρ : ℂ) - Complex.I * (k : ℂ) * (1 - (nicOmega ρ : ℂ) ^ 2 / (K : ℂ))) *
      deriv u ρ +
    ((k : ℂ) ^ 2 * (2 / (K : ℂ) - (nicOmega ρ : ℂ) ^ 2 / (K : ℂ) ^ 2) -
      ((m : ℂ) ^ 2 - 1 / 4) / (ρ : ℂ) ^ 2 +
      2 * Complex.I * (k : ℂ) * ((nicOmega ρ : ℂ) / (K : ℂ))) * u ρ

theorem nic2DModeOp_def (k K : ℝ) (m : ℤ) (u : ℝ → ℂ) :
    nic2DModeOp k K m u = fun ρ ↦
      (nicOmega ρ : ℂ) ^ 2 * deriv (deriv u) ρ -
        2 * ((nicOmega ρ : ℂ) - Complex.I * (k : ℂ) * (1 - (nicOmega ρ : ℂ) ^ 2 / (K : ℂ))) *
          deriv u ρ +
        ((k : ℂ) ^ 2 * (2 / (K : ℂ) - (nicOmega ρ : ℂ) ^ 2 / (K : ℂ) ^ 2) -
          ((m : ℂ) ^ 2 - 1 / 4) / (ρ : ℂ) ^ 2 +
          2 * Complex.I * (k : ℂ) * ((nicOmega ρ : ℂ) / (K : ℂ))) * u ρ := by rfl

@[simp]
theorem nic2DModeOp_apply (k K : ℝ) (m : ℤ) (u : ℝ → ℂ) (ρ : ℝ) :
    nic2DModeOp k K m u ρ =
      (nicOmega ρ : ℂ) ^ 2 * deriv (deriv u) ρ -
        2 * ((nicOmega ρ : ℂ) - Complex.I * (k : ℂ) * (1 - (nicOmega ρ : ℂ) ^ 2 / (K : ℂ))) *
          deriv u ρ +
        ((k : ℂ) ^ 2 * (2 / (K : ℂ) - (nicOmega ρ : ℂ) ^ 2 / (K : ℂ) ^ 2) -
          ((m : ℂ) ^ 2 - 1 / 4) / (ρ : ℂ) ^ 2 +
          2 * Complex.I * (k : ℂ) * ((nicOmega ρ : ℂ) / (K : ℂ))) * u ρ := by rfl

/-- Two-dimensional radial mode NIC rescaling
$u(\rho) = \sqrt{g(\rho)} \, e^{-i k h(\rho)} U(g(\rho))$ with $g = \mathrm{nicMap}$ and
$h = \mathrm{nicHeight}\ K$. -/
def nic2DModeRescale (k K : ℝ) (U : ℝ → ℂ) (ρ : ℝ) : ℂ :=
  (Real.sqrt (nicMap ρ) : ℂ) *
    Complex.exp (-Complex.I * (k : ℂ) * (nicHeight K ρ : ℂ)) * U (nicMap ρ)

theorem nic2DModeRescale_def (k K : ℝ) (U : ℝ → ℂ) :
    nic2DModeRescale k K U = fun ρ ↦
      (Real.sqrt (nicMap ρ) : ℂ) *
        Complex.exp (-Complex.I * (k : ℂ) * (nicHeight K ρ : ℂ)) * U (nicMap ρ) := by rfl

@[simp]
theorem nic2DModeRescale_apply (k K : ℝ) (U : ℝ → ℂ) (ρ : ℝ) :
    nic2DModeRescale k K U ρ =
      (Real.sqrt (nicMap ρ) : ℂ) *
        Complex.exp (-Complex.I * (k : ℂ) * (nicHeight K ρ : ℂ)) * U (nicMap ρ) := by rfl

private lemma hasDerivAt_ofReal_rpow_mode (p : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s : ℝ ↦ ((s ^ p : ℝ) : ℂ)) (((p * t ^ (p - 1) : ℝ)) : ℂ) t :=
  Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (Real.hasDerivAt_rpow_const (Or.inl ht.ne'))

private lemma deriv_deriv_sqrt_mul {r : ℝ} (hr : 0 < r) {U : ℝ → ℂ}
    (hU : ContDiffAt ℝ 2 U r) :
    deriv (deriv (fun t : ℝ ↦ (Real.sqrt t : ℂ) * U t)) r =
      (Real.sqrt r : ℂ) *
        (deriv (deriv U) r + (1 / (r : ℂ)) * deriv U r - (1 / (4 * (r : ℂ) ^ 2)) * U r) := by
  let α : ℝ := 1 / 2
  have hU1 : DifferentiableAt ℝ U r := hU.differentiableAt (by norm_num)
  have hdU1 : DifferentiableAt ℝ (deriv U) r :=
    (hU.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hfun : (fun t : ℝ ↦ (Real.sqrt t : ℂ) * U t) = fun t ↦ ((t ^ α : ℝ) : ℂ) * U t :=
    funext fun t ↦ by simp [α, Real.sqrt_eq_rpow]
  have hd1_ev : deriv (fun t : ℝ ↦ ((t ^ α : ℝ) : ℂ) * U t) =ᶠ[𝓝 r] fun t ↦
      (((α * t ^ (α - 1) : ℝ)) : ℂ) * U t + ((t ^ α : ℝ) : ℂ) * deriv U t := by
    filter_upwards [Ioi_mem_nhds hr,
      (hU.eventually (by simp)).mono fun t ht ↦ ht.differentiableAt (by norm_num)] with t ht hUt
    exact ((hasDerivAt_ofReal_rpow_mode α ht).fun_mul hUt.hasDerivAt).deriv
  have hd2 : deriv (deriv (fun t : ℝ ↦ ((t ^ α : ℝ) : ℂ) * U t)) r =
      (((α * ((α - 1) * r ^ (α - 1 - 1)) : ℝ)) : ℂ) * U r +
        2 * (((α * r ^ (α - 1) : ℝ)) : ℂ) * deriv U r +
        ((r ^ α : ℝ) : ℂ) * deriv (deriv U) r := by
    rw [hd1_ev.deriv_eq]
    have hp1 : HasDerivAt (fun t : ℝ ↦ (((α * t ^ (α - 1) : ℝ)) : ℂ))
        (((α * ((α - 1) * r ^ (α - 1 - 1)) : ℝ)) : ℂ) r := by
      simpa [Complex.ofReal_mul] using (hasDerivAt_ofReal_rpow_mode (α - 1) hr).const_mul (α : ℂ)
    rw [((hp1.fun_mul hU1.hasDerivAt).fun_add
      ((hasDerivAt_ofReal_rpow_mode α hr).fun_mul hdU1.hasDerivAt)).deriv]
    ring
  have hpow1 : r ^ (α - 1) = Real.sqrt r / r := by
    rw [Real.rpow_sub hr, Real.rpow_one, ← Real.sqrt_eq_rpow]
  have hpow2 : r ^ (α - 1 - 1) = Real.sqrt r / r ^ 2 := by
    rw [sub_sub, Real.rpow_sub hr, show (1 : ℝ) + 1 = 2 by norm_num, Real.rpow_two,
      ← Real.sqrt_eq_rpow]
  rw [hfun, hd2, hpow1, hpow2, show r ^ α = Real.sqrt r from (Real.sqrt_eq_rpow r).symm]
  simp only [α]
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr hr.ne']
  ring

/-- Exact 2D single-mode NIC conjugation identity on $(0, 1)$ (`K ≠ 0`): `nic2DModeOp` applied to
`nic2DModeRescale k K U` pulls back `radialHelmholtz2DOp k m U` at $r = \mathrm{nicMap}\ \rho$. -/
theorem nic2DModeOp_nic2DModeRescale {k K : ℝ} (hK : K ≠ 0) (m : ℤ) {U : ℝ → ℂ} {ρ : ℝ}
    (hρ : ρ ∈ Set.Ioo 0 1) (hU : ContDiffAt ℝ 2 U (nicMap ρ)) :
    nic2DModeOp k K m (nic2DModeRescale k K U) ρ =
      (1 / (nicOmega ρ : ℂ) ^ 2) * (Real.sqrt (nicMap ρ) : ℂ) *
        Complex.exp (-Complex.I * (k : ℂ) * (nicHeight K ρ : ℂ)) *
        radialHelmholtz2DOp k m U (nicMap ρ) := by
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ.2
  have hmap_pos : 0 < nicMap ρ := by rw [nicMap_apply]; exact div_pos hρ.1 h1ρ
  let w : ℝ → ℂ := fun t ↦ (Real.sqrt t : ℂ) * U t
  have hw_cd : ContDiffAt ℝ 2 w (nicMap ρ) :=
    (Complex.ofRealCLM.contDiff.contDiffAt.comp (nicMap ρ)
      (Real.contDiffAt_sqrt hmap_pos.ne')).mul hU
  have hresc : nic2DModeRescale k K U = nic1DRescale k K w := by
    ext s; simp only [nic2DModeRescale_apply, nic1DRescale_apply, w]; ring
  have hsub : nic2DModeOp k K m (nic2DModeRescale k K U) ρ =
      nic1DOp k K (nic1DRescale k K w) ρ -
        (((m : ℂ) ^ 2 - 1 / 4) / (ρ : ℂ) ^ 2) * nic2DModeRescale k K U ρ := by
    rw [hresc, nic2DModeOp_apply, nic1DOp_apply]; ring
  rw [hsub, nic1DOp_nic1DRescale_of_ne_one hK hρ.2.ne hw_cd, helmholtz1DOp_def,
    deriv_deriv_sqrt_mul hmap_pos hU, nic2DModeRescale_apply, radialHelmholtz2DOp_apply]
  have hρc : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ.1.ne'
  have hΩc : (nicOmega ρ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by rw [nicOmega_apply]; exact h1ρ.ne')
  have hmap_eq : (nicMap ρ : ℂ) = (ρ : ℂ) / (nicOmega ρ : ℂ) := by
    simp [nicMap_apply, nicOmega_apply]
  dsimp only [w]
  rw [hmap_eq]
  field_simp [hρc, hΩc]
  ring

/-- Equivalence of `nic2DModeOp k K m (nic2DModeRescale k K U) ρ = 0` and
`radialHelmholtz2DOp k m U (nicMap ρ) = 0` on $\rho \in (0, 1)$ (`K ≠ 0`). -/
theorem nic2DModeOp_nic2DModeRescale_eq_zero_iff {k K : ℝ} (hK : K ≠ 0) (m : ℤ)
    {U : ℝ → ℂ} {ρ : ℝ} (hρ : ρ ∈ Set.Ioo 0 1) (hU : ContDiffAt ℝ 2 U (nicMap ρ)) :
    nic2DModeOp k K m (nic2DModeRescale k K U) ρ = 0 ↔
      radialHelmholtz2DOp k m U (nicMap ρ) = 0 := by
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ.2
  have hmap_pos : 0 < nicMap ρ := by rw [nicMap_apply]; exact div_pos hρ.1 h1ρ
  have hΩc : (nicOmega ρ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by rw [nicOmega_apply]; exact h1ρ.ne')
  have hsqc : (Real.sqrt (nicMap ρ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hmap_pos).ne'
  have hfac : (1 / (nicOmega ρ : ℂ) ^ 2) * (Real.sqrt (nicMap ρ) : ℂ) *
      Complex.exp (-Complex.I * (k : ℂ) * (nicHeight K ρ : ℂ)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (one_div_ne_zero (pow_ne_zero 2 hΩc)) hsqc) (Complex.exp_ne_zero _)
  rw [nic2DModeOp_nic2DModeRescale hK m hρ hU, mul_eq_zero, or_iff_right hfac]

/-- Evaluating `nic2DModeOp` at null infinity $\rho = 1$ yields the mode-dependent first-order
boundary operator. -/
theorem nic2DModeOp_at_one {k K : ℝ} (hk : k ≠ 0) (hK : K ≠ 0) (m : ℤ) (u : ℝ → ℂ) :
    nic2DModeOp k K m u 1 =
      2 * Complex.I * (k : ℂ) *
        (deriv u 1 -
          Complex.I * ((k : ℂ) / (K : ℂ) - ((m : ℂ) ^ 2 - 1 / 4) / (2 * (k : ℂ))) * u 1) := by
  have hkc : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk
  have hKc : (K : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hK
  rw [nic2DModeOp_apply, nicOmega_apply, sub_self, Complex.ofReal_zero, Complex.ofReal_one]
  field_simp [hkc, hKc]
  ring_nf
  simp only [Complex.I_sq]
  ring

/-- Behavioral outer boundary relationship at $\rho = 1$ in 2D: for $k \ne 0$ and $K \ne 0$,
`nic2DModeOp k K m u 1 = 0` iff
$u_\rho(1) - i \left(\frac{k}{K} - \frac{m^2 - 1/4}{2 k}\right) u(1) = 0$. -/
theorem nic2DModeOp_at_one_eq_zero_iff {k K : ℝ} (hk : k ≠ 0) (hK : K ≠ 0) (m : ℤ)
    (u : ℝ → ℂ) :
    nic2DModeOp k K m u 1 = 0 ↔
      deriv u 1 -
        Complex.I * ((k : ℂ) / (K : ℂ) - ((m : ℂ) ^ 2 - 1 / 4) / (2 * (k : ℂ))) * u 1 = 0 := by
  have hfac : 2 * Complex.I * (k : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr hk)
  rw [nic2DModeOp_at_one hk hK m u, mul_eq_zero, or_iff_right hfac]

/-- Transformed 2D single-mode outgoing Hankel solution:
$u(\rho) = \sqrt{r(\rho)} \, e^{i \frac{k}{K} \rho} \, \bar{H}_m^{(1)}(k r(\rho))$. -/
def nic2DHankelMode (k K : ℝ) (m : ℤ) (ρ : ℝ) : ℂ :=
  (Real.sqrt (nicMap ρ) : ℂ) * Complex.exp (Complex.I * ((k / K : ℝ) : ℂ) * (ρ : ℂ)) *
    scaledHankelH1 m (k * nicMap ρ)

theorem nic2DHankelMode_def (k K : ℝ) (m : ℤ) :
    nic2DHankelMode k K m = fun ρ ↦
      (Real.sqrt (nicMap ρ) : ℂ) * Complex.exp (Complex.I * ((k / K : ℝ) : ℂ) * (ρ : ℂ)) *
        scaledHankelH1 m (k * nicMap ρ) := by rfl

@[simp]
theorem nic2DHankelMode_apply (k K : ℝ) (m : ℤ) (ρ : ℝ) :
    nic2DHankelMode k K m ρ =
      (Real.sqrt (nicMap ρ) : ℂ) * Complex.exp (Complex.I * ((k / K : ℝ) : ℂ) * (ρ : ℂ)) *
        scaledHankelH1 m (k * nicMap ρ) := by rfl

/-- For `K ≠ 0`, the exponentially scaled Hankel representation `nic2DHankelMode` coincides with
`nic2DModeRescale` applied to $r \mapsto H_m^{(1)}(k r)$. -/
theorem nic2DHankelMode_eq_nic2DModeRescale (k : ℝ) {K : ℝ} (hK : K ≠ 0) (m : ℤ) (ρ : ℝ) :
    nic2DHankelMode k K m ρ =
      nic2DModeRescale k K (fun r ↦ Complex.hankelH1Int m (k * r)) ρ := by
  have hKc : (K : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hK
  rw [nic2DHankelMode_apply, scaledHankelH1_def, nic2DModeRescale_apply, nicHeight_apply]
  have hexp : Complex.exp (Complex.I * ((k / K : ℝ) : ℂ) * (ρ : ℂ)) *
      Complex.exp (-Complex.I * ((k * nicMap ρ : ℝ) : ℂ)) =
      Complex.exp (-Complex.I * (k : ℂ) * ((nicMap ρ - ρ / K : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    field_simp [hKc]
    ring
  linear_combination (Real.sqrt (nicMap ρ) : ℂ) * Complex.hankelH1Int m (k * nicMap ρ) * hexp

private lemma nic2DModeOp_congr_nhds {k K : ℝ} {m : ℤ} {u v : ℝ → ℂ} {ρ : ℝ}
    (h : u =ᶠ[𝓝 ρ] v) : nic2DModeOp k K m u ρ = nic2DModeOp k K m v ρ := by
  simp only [nic2DModeOp_apply, h.self_of_nhds, h.deriv.self_of_nhds, h.deriv.deriv_eq]

/-- For $0 < k$ and $K \ne 0$, `nic2DHankelMode k K m` solves `nic2DModeOp k K m _ ρ = 0` on
$\rho \in (0, 1)$. -/
theorem nic2DModeOp_nic2DHankelMode {k K : ℝ} (hk : 0 < k) (hK : K ≠ 0) (m : ℤ) {ρ : ℝ}
    (hρ : ρ ∈ Set.Ioo 0 1) :
    nic2DModeOp k K m (nic2DHankelMode k K m) ρ = 0 := by
  have hev : nic2DHankelMode k K m =ᶠ[𝓝 ρ]
      nic2DModeRescale k K (fun r ↦ Complex.hankelH1Int m (k * r)) :=
    Filter.Eventually.of_forall (nic2DHankelMode_eq_nic2DModeRescale k hK m)
  have hmap_pos : 0 < nicMap ρ := by
    rw [nicMap_apply]; exact div_pos hρ.1 (sub_pos.mpr hρ.2)
  have hU_cd : ContDiffAt ℝ 2 (fun r ↦ Complex.hankelH1Int m (k * r)) (nicMap ρ) :=
    ((Complex.contDiffAt_hankelH1Int m (mul_pos hk hmap_pos)).of_le (by simp)).comp (nicMap ρ)
      (contDiff_const.mul contDiff_id).contDiffAt
  rw [nic2DModeOp_congr_nhds hev]
  exact (nic2DModeOp_nic2DModeRescale_eq_zero_iff hK m hρ hU_cd).mpr
    (radialHelmholtz2DOp_hankelH1Int hk hmap_pos m)

/-- Null-infinity far-field limit of `nic2DHankelMode` as $\rho \to 1^-$:
$\lim_{\rho \to 1^-} u(\rho) = \sqrt{\frac{2}{\pi k}} \,
e^{i \left(\frac{k}{K} - \pi \left(\frac{m}{2} + \frac{1}{4}\right)\right)}$. -/
theorem tendsto_nic2DHankelMode_one {k : ℝ} (hk : 0 < k) (K : ℝ) (m : ℤ) :
    Filter.Tendsto (nic2DHankelMode k K m) (nhdsWithin 1 (Set.Iio 1))
      (nhds ((Real.sqrt (2 / (Real.pi * k)) : ℂ) *
        Complex.exp (Complex.I * ((k / K - Real.pi * ((m : ℝ) / 2 + 1 / 4) : ℝ) : ℂ)))) := by
  have hphase : Tendsto
      (fun ρ : ℝ ↦ Complex.exp (Complex.I * ((k / K : ℝ) : ℂ) * (ρ : ℂ)))
      (𝓝[<] 1) (𝓝 (Complex.exp (Complex.I * ((k / K : ℝ) : ℂ) * ((1 : ℝ) : ℂ)))) :=
    (Complex.continuous_exp.continuousAt.comp
      ((continuous_const.mul Complex.continuous_ofReal).continuousAt)).tendsto.mono_left
      nhdsWithin_le_nhds
  have hrad := (tendsto_sqrt_mul_scaledHankelH1 hk m).comp tendsto_nicMap_atTop
  have hprod : Tendsto (nic2DHankelMode k K m) (𝓝[<] 1)
      (𝓝 (Complex.exp (Complex.I * ((k / K : ℝ) : ℂ) * ((1 : ℝ) : ℂ)) *
        ((Real.sqrt (2 / (Real.pi * k)) : ℂ) *
          Complex.exp (-Complex.I * (((m : ℝ) * Real.pi / 2 + Real.pi / 4 : ℝ) : ℂ))))) :=
    (hphase.mul hrad).congr fun ρ ↦ by
      rw [nic2DHankelMode_apply]
      dsimp only [Function.comp_apply]
      ring
  refine hprod.trans_eq (congrArg nhds ?_)
  rw [Complex.ofReal_one, mul_one, mul_left_comm _ (Real.sqrt (2 / (Real.pi * k)) : ℂ),
    ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- Null-infinity far-field limit of `nic2DModeRescale k K (fun r ↦ hankelH1Int m (k * r))` as
$\rho \to 1^-$ for $0 < k$ and $K \ne 0$. -/
theorem tendsto_nic2DModeRescale_hankel_one {k K : ℝ} (hk : 0 < k) (hK : K ≠ 0) (m : ℤ) :
    Filter.Tendsto (nic2DModeRescale k K (fun r ↦ Complex.hankelH1Int m (k * r)))
      (nhdsWithin 1 (Set.Iio 1))
      (nhds ((Real.sqrt (2 / (Real.pi * k)) : ℂ) *
        Complex.exp (Complex.I * ((k / K - Real.pi * ((m : ℝ) / 2 + 1 / 4) : ℝ) : ℂ)))) :=
  (tendsto_nic2DHankelMode_one hk K m).congr (nic2DHankelMode_eq_nic2DModeRescale k hK m)

/-- Concrete instantiation for $k = 40$ and $m = 20$, comparing $K = 1$ and $K = 40$ on $(0, 1)$
together with null-infinity evaluation as $\rho \to 1^-$. -/
theorem hankelMode2D_numericalExample_summary :
    (∀ ρ ∈ Set.Ioo (0 : ℝ) 1,
      nic2DModeOp 40 1 20 (nic2DHankelMode 40 1 20) ρ = 0 ∧
        nic2DModeOp 40 40 20 (nic2DHankelMode 40 40 20) ρ = 0) ∧
      Filter.Tendsto (nic2DHankelMode 40 1 20) (nhdsWithin 1 (Set.Iio 1))
        (nhds ((Real.sqrt (2 / (Real.pi * 40)) : ℂ) *
          Complex.exp (Complex.I * ((40 - Real.pi * (41 / 4) : ℝ) : ℂ)))) ∧
      Filter.Tendsto (nic2DHankelMode 40 40 20) (nhdsWithin 1 (Set.Iio 1))
        (nhds ((Real.sqrt (2 / (Real.pi * 40)) : ℂ) *
          Complex.exp (Complex.I * ((1 - Real.pi * (41 / 4) : ℝ) : ℂ)))) := by
  have hk : (0 : ℝ) < 40 := by norm_num
  have hK40 : (40 : ℝ) ≠ 0 := by norm_num
  refine ⟨fun ρ hρ ↦ ⟨nic2DModeOp_nic2DHankelMode hk one_ne_zero 20 hρ,
      nic2DModeOp_nic2DHankelMode hk hK40 20 hρ⟩, ?_, ?_⟩
  · convert tendsto_nic2DHankelMode_one hk 1 20 using 3; norm_num
  · convert tendsto_nic2DHankelMode_one hk 40 20 using 3; norm_num

end Papers.arxiv_2111_14217
end
