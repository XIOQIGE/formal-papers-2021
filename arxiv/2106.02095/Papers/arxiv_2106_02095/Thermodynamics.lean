module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Usman A. Gillani, Rehana Rahim, Khalid
   Saifullah, "The non-Kerr black hole with acceleration", arXiv:2106.02095 (v1),
   https://arxiv.org/abs/2106.02095, DOI: https://doi.org/10.1140/epjc/s10052-021-09641-4.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_02095.Defs

import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.NhdsWithin

/-!
# Thermodynamics of Accelerating Non-Kerr Black Holes: Core Quantities

Core thermodynamic quantities for the charged accelerating non-Kerr black hole: surface gravity
$\kappa_+$ derived as the horizon limit of the $t$-$r$ sector derivative, Hawking temperature
$T = \kappa_+ / (2\pi)$, angular velocity $\omega_+ = -g_{t\phi} / g_{\phi\phi}$, horizon area
$A = 4\pi a / \omega_+$, Bekenstein--Hawking entropy $S = A / 4$, electrostatic potential
$\varphi_+ = 4\pi q r_+ / A$, and the substituted form of the first law under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2106_02095.radialMetricPolyDeriv`,
  `Papers.arxiv_2106_02095.horizonFnDeriv`,
  `Papers.arxiv_2106_02095.hasDerivAt_horizonFn`: exact radial derivatives of $Q$ and $H$.
* `Papers.arxiv_2106_02095.surfaceGravity`, `Papers.arxiv_2106_02095.hawkingTemp`,
  `Papers.arxiv_2106_02095.trSectorW`, `Papers.arxiv_2106_02095.trSectorPrefactor`,
  `Papers.arxiv_2106_02095.tendsto_trSectorPrefactor_mul_deriv_trSectorW`,
  `Papers.arxiv_2106_02095.tendsto_surfaceGravity_of_metricMatrix`: surface gravity and
  Hawking temperature from the $t$-$r$ sector horizon limit.
* `Papers.arxiv_2106_02095.angularVelocity`,
  `Papers.arxiv_2106_02095.angularVelocityExpr`,
  `Papers.arxiv_2106_02095.horizonArea`, `Papers.arxiv_2106_02095.horizonAreaExpr`,
  `Papers.arxiv_2106_02095.horizonArea_mul_angularVelocity`,
  `Papers.arxiv_2106_02095.bhEntropy`, `Papers.arxiv_2106_02095.electrostaticPotential`,
  `Papers.arxiv_2106_02095.firstLaw_substitution_eq`,
  `Papers.arxiv_2106_02095.firstLaw_substitution_charge_zero`: thermodynamic definitions,
  area--angular-velocity relation, and substituted first-law identities.

## Source correspondence

* `ThermoAccNkerr_v10.tex` (`arXiv:2106.02095v1`):
  - Sec. 3.1, Eqs. (`4.1`)--(`4.5`), (`area`), (`l1`): surface gravity, Hawking temperature,
    angular velocity, horizon area, entropy, electrostatic potential, and substituted first law.
  - Sec. 3.2, Eq. (`l2`): uncharged (`q = 0`) specialization of the substituted first law.
-/

public section

noncomputable section

namespace Papers.arxiv_2106_02095

/-! ### 1. Surface Gravity and Hawking Temperature -/

/-- Exact radial derivative of `radialMetricPoly M a q α ·`. -/
def radialMetricPolyDeriv (M a q α r : ℝ) : ℝ :=
  (1 - α ^ 2 * r ^ 2) * (2 * r - 2 * M) -
    2 * α ^ 2 * r * (a ^ 2 + q ^ 2 + r ^ 2 - 2 * M * r)

theorem radialMetricPolyDeriv_def (M a q α r : ℝ) :
    radialMetricPolyDeriv M a q α r =
      (1 - α ^ 2 * r ^ 2) * (2 * r - 2 * M) -
        2 * α ^ 2 * r * (a ^ 2 + q ^ 2 + r ^ 2 - 2 * M * r) := by rfl

/-- Exact radial derivative of `horizonFn M a q α ε · θ`. -/
def horizonFnDeriv (M a q α ε r θ : ℝ) : ℝ :=
  radialMetricPolyDeriv M a q α r +
    a ^ 2 * ε * M ^ 3 * Real.sin θ ^ 2 * (1 / rhoSq a r θ ^ 2 - 4 * r ^ 2 / rhoSq a r θ ^ 3)

theorem horizonFnDeriv_def (M a q α ε r θ : ℝ) :
    horizonFnDeriv M a q α ε r θ =
      radialMetricPolyDeriv M a q α r +
        a ^ 2 * ε * M ^ 3 * Real.sin θ ^ 2 *
          (1 / rhoSq a r θ ^ 2 - 4 * r ^ 2 / rhoSq a r θ ^ 3) := by rfl

private lemma hasDerivAt_radialMetricPoly (M a q α r : ℝ) :
    HasDerivAt (fun s ↦ radialMetricPoly M a q α s) (radialMetricPolyDeriv M a q α r) r := by
  have hf : (fun s ↦ radialMetricPoly M a q α s) =
      fun s ↦ (a ^ 2 + q ^ 2 - 2 * M * s + s ^ 2) * (1 - α ^ 2 * s ^ 2) := by
    ext s; rw [radialMetricPoly_def]
  rw [hf]
  have h0 : HasDerivAt (fun s ↦ (2 * M) * s) (2 * M) r := by
    have h := (hasDerivAt_id r).const_mul (2 * M)
    change HasDerivAt (fun s ↦ (2 * M) * s) _ r at h
    convert h using 1; simp
  have h1 : HasDerivAt (fun s ↦ a ^ 2 + q ^ 2 - 2 * M * s + s ^ 2) (2 * r - 2 * M) r := by
    have h := ((hasDerivAt_const r (a ^ 2 + q ^ 2)).sub h0).add ((hasDerivAt_id r).pow 2)
    change HasDerivAt (fun s ↦ a ^ 2 + q ^ 2 - 2 * M * s + s ^ 2) _ r at h
    convert h using 1; simp; ring
  have h2 : HasDerivAt (fun s ↦ 1 - α ^ 2 * s ^ 2) (-(2 * α ^ 2 * r)) r := by
    have h := (hasDerivAt_const r 1).sub (((hasDerivAt_id r).pow 2).const_mul (α ^ 2))
    change HasDerivAt (fun s ↦ 1 - α ^ 2 * s ^ 2) _ r at h
    convert h using 1; simp; ring
  have hmul := h1.mul h2
  change HasDerivAt (fun s ↦ (a ^ 2 + q ^ 2 - 2 * M * s + s ^ 2) * (1 - α ^ 2 * s ^ 2)) _ r
    at hmul
  convert hmul using 1; rw [radialMetricPolyDeriv_def]; ring

private lemma hasDerivAt_redshiftFn (M a q α r θ : ℝ) :
    HasDerivAt (fun s ↦ redshiftFn M a q α s θ) (radialMetricPolyDeriv M a q α r) r := by
  have hf : (fun s ↦ redshiftFn M a q α s θ) =
      fun s ↦ radialMetricPoly M a q α s - a ^ 2 * polarMetricPoly M a q α θ * Real.sin θ ^ 2 := by
    ext s; rw [redshiftFn_def]
  rw [hf]
  have h := (hasDerivAt_radialMetricPoly M a q α r).sub
    (hasDerivAt_const r (a ^ 2 * polarMetricPoly M a q α θ * Real.sin θ ^ 2))
  change HasDerivAt (fun s ↦ radialMetricPoly M a q α s - _) _ r at h
  convert h using 1; ring

private lemma hasDerivAt_rhoSq (a r θ : ℝ) : HasDerivAt (fun s ↦ rhoSq a s θ) (2 * r) r := by
  have hf : (fun s ↦ rhoSq a s θ) = fun s ↦ s ^ 2 + a ^ 2 * Real.cos θ ^ 2 := by
    ext s; rw [rhoSq_def]
  rw [hf]
  have h := ((hasDerivAt_id r).pow 2).add (hasDerivAt_const r (a ^ 2 * Real.cos θ ^ 2))
  change HasDerivAt (fun s ↦ s ^ 2 + a ^ 2 * Real.cos θ ^ 2) _ r at h
  convert h using 1; simp

private lemma hasDerivAt_deformFn {M a ε r θ : ℝ} (hρ : rhoSq a r θ ≠ 0) :
    HasDerivAt (fun s ↦ deformFn M a ε s θ)
      (ε * M ^ 3 * (1 / rhoSq a r θ ^ 2 - 4 * r ^ 2 / rhoSq a r θ ^ 3)) r := by
  have hf : (fun s ↦ deformFn M a ε s θ) = fun s ↦ (ε * M ^ 3 * s) / (rhoSq a s θ) ^ 2 := by
    ext s; rw [deformFn_def]
  rw [hf]
  have hnum : HasDerivAt (fun s ↦ ε * M ^ 3 * s) (ε * M ^ 3) r := by
    have h := (hasDerivAt_id r).const_mul (ε * M ^ 3)
    change HasDerivAt (fun s ↦ ε * M ^ 3 * s) _ r at h
    convert h using 1; simp
  have hden := (hasDerivAt_rhoSq a r θ).pow 2
  change HasDerivAt (fun s ↦ rhoSq a s θ ^ 2) _ r at hden
  have hdiv := hnum.div hden (pow_ne_zero 2 hρ)
  change HasDerivAt (fun s ↦ (ε * M ^ 3 * s) / rhoSq a s θ ^ 2) _ r at hdiv
  convert hdiv using 1; field_simp [hρ]; ring

theorem hasDerivAt_horizonFn {M a q α ε r θ : ℝ} (hρ : rhoSq a r θ ≠ 0) :
    HasDerivAt (fun s ↦ horizonFn M a q α ε s θ) (horizonFnDeriv M a q α ε r θ) r := by
  have hf : (fun s ↦ horizonFn M a q α ε s θ) =
      fun s ↦ radialMetricPoly M a q α s + a ^ 2 * deformFn M a ε s θ * Real.sin θ ^ 2 := by
    ext s; rw [horizonFn_def]
  rw [hf]
  have hd :=
    ((hasDerivAt_deformFn (M := M) (ε := ε) hρ).const_mul (a ^ 2)).mul_const (Real.sin θ ^ 2)
  have hadd := (hasDerivAt_radialMetricPoly M a q α r).add hd
  change HasDerivAt (fun s ↦ radialMetricPoly M a q α s +
    a ^ 2 * deformFn M a ε s θ * Real.sin θ ^ 2) _ r at hadd
  convert hadd using 1; rw [horizonFnDeriv_def]; ring

/-- Surface gravity $\kappa_+$ at horizon radius $r_+$ and polar angle $\theta$. -/
def surfaceGravity (M a q α ε rp θ : ℝ) : ℝ :=
  conformalFactor α rp θ ^ 2 / (2 * (1 + deformFn M a ε rp θ) * rhoSq a rp θ) *
    horizonFnDeriv M a q α ε rp θ

theorem surfaceGravity_def (M a q α ε rp θ : ℝ) :
    surfaceGravity M a q α ε rp θ =
      conformalFactor α rp θ ^ 2 / (2 * (1 + deformFn M a ε rp θ) * rhoSq a rp θ) *
        horizonFnDeriv M a q α ε rp θ := by rfl

/-- Explicit form of `surfaceGravity` matching Eq. (`4.2`). -/
theorem surfaceGravity_eq (M a q α ε rp θ : ℝ) :
    surfaceGravity M a q α ε rp θ =
      conformalFactor α rp θ ^ 2 / (2 * (1 + deformFn M a ε rp θ) * rhoSq a rp θ) *
        ((1 - α ^ 2 * rp ^ 2) * (2 * rp - 2 * M) -
          2 * α ^ 2 * rp * (a ^ 2 + q ^ 2 + rp ^ 2 - 2 * M * rp) +
          a ^ 2 * ε * M ^ 3 * Real.sin θ ^ 2 *
            (1 / (rp ^ 2 + a ^ 2 * Real.cos θ ^ 2) ^ 2 -
              4 * rp ^ 2 / (rp ^ 2 + a ^ 2 * Real.cos θ ^ 2) ^ 3)) := by
  rw [surfaceGravity_def, horizonFnDeriv_def, radialMetricPolyDeriv_def, rhoSq_def]

theorem surfaceGravity_eq_deriv_horizonFn {M a q α ε rp θ : ℝ} (hρ : rhoSq a rp θ ≠ 0) :
    surfaceGravity M a q α ε rp θ =
      conformalFactor α rp θ ^ 2 / (2 * (1 + deformFn M a ε rp θ) * rhoSq a rp θ) *
        deriv (fun s ↦ horizonFn M a q α ε s θ) rp := by
  rw [surfaceGravity_def, (hasDerivAt_horizonFn hρ).deriv]

/-- Hawking temperature $T = \kappa_+ / (2\pi)$. -/
def hawkingTemp (M a q α ε rp θ : ℝ) : ℝ :=
  surfaceGravity M a q α ε rp θ / (2 * Real.pi)

theorem hawkingTemp_def (M a q α ε rp θ : ℝ) :
    hawkingTemp M a q α ε rp θ = surfaceGravity M a q α ε rp θ / (2 * Real.pi) := by rfl

/-- Explicit form of `hawkingTemp`. -/
theorem hawkingTemp_eq (M a q α ε rp θ : ℝ) :
    hawkingTemp M a q α ε rp θ =
      conformalFactor α rp θ ^ 2 /
          (4 * Real.pi * (1 + deformFn M a ε rp θ) * rhoSq a rp θ) *
        ((1 - α ^ 2 * rp ^ 2) * (2 * rp - 2 * M) -
          2 * α ^ 2 * rp * (a ^ 2 + q ^ 2 + rp ^ 2 - 2 * M * rp) +
          a ^ 2 * ε * M ^ 3 * Real.sin θ ^ 2 *
            (1 / (rp ^ 2 + a ^ 2 * Real.cos θ ^ 2) ^ 2 -
              4 * rp ^ 2 / (rp ^ 2 + a ^ 2 * Real.cos θ ^ 2) ^ 3)) := by
  rw [hawkingTemp_def, surfaceGravity_eq]
  simp only [div_mul_eq_mul_div, div_div]
  congr 1
  ring

/-- The $t$-$r$ sector weight $W(r,\theta) = \sqrt{H(r,\theta)|R(r,\theta)|}/\rho^2(r,\theta)$. -/
def trSectorW (M a q α ε r θ : ℝ) : ℝ :=
  Real.sqrt (horizonFn M a q α ε r θ * |redshiftFn M a q α r θ|) / rhoSq a r θ

theorem trSectorW_def (M a q α ε r θ : ℝ) :
    trSectorW M a q α ε r θ =
      Real.sqrt (horizonFn M a q α ε r θ * |redshiftFn M a q α r θ|) / rhoSq a r θ := by rfl

/-- The $t$-$r$ sector prefactor $1 / \sqrt{-h}$ outside the horizon. -/
def trSectorPrefactor (M a q α ε r θ : ℝ) : ℝ :=
  conformalFactor α r θ ^ 2 * Real.sqrt (horizonFn M a q α ε r θ) /
    ((1 + deformFn M a ε r θ) * Real.sqrt |redshiftFn M a q α r θ|)

theorem trSectorPrefactor_def (M a q α ε r θ : ℝ) :
    trSectorPrefactor M a q α ε r θ =
      conformalFactor α r θ ^ 2 * Real.sqrt (horizonFn M a q α ε r θ) /
        ((1 + deformFn M a ε r θ) * Real.sqrt |redshiftFn M a q α r θ|) := by rfl

/-- Exact radial derivative of `trSectorW` on `{r | 0 < H r ∧ R r ≠ 0 ∧ ρ² r ≠ 0}`. -/
def trSectorWDeriv (M a q α ε r θ : ℝ) : ℝ :=
  ((horizonFnDeriv M a q α ε r θ * |redshiftFn M a q α r θ| +
      horizonFn M a q α ε r θ *
        (SignType.sign (redshiftFn M a q α r θ) : ℝ) * radialMetricPolyDeriv M a q α r) /
      (2 * Real.sqrt (horizonFn M a q α ε r θ * |redshiftFn M a q α r θ|)) * rhoSq a r θ -
    Real.sqrt (horizonFn M a q α ε r θ * |redshiftFn M a q α r θ|) * (2 * r)) /
    rhoSq a r θ ^ 2

theorem trSectorWDeriv_def (M a q α ε r θ : ℝ) :
    trSectorWDeriv M a q α ε r θ =
      ((horizonFnDeriv M a q α ε r θ * |redshiftFn M a q α r θ| +
          horizonFn M a q α ε r θ *
            (SignType.sign (redshiftFn M a q α r θ) : ℝ) * radialMetricPolyDeriv M a q α r) /
          (2 * Real.sqrt (horizonFn M a q α ε r θ * |redshiftFn M a q α r θ|)) * rhoSq a r θ -
        Real.sqrt (horizonFn M a q α ε r θ * |redshiftFn M a q α r θ|) * (2 * r)) /
        rhoSq a r θ ^ 2 := by rfl

theorem hasDerivAt_trSectorW {M a q α ε r θ : ℝ}
    (hmem : r ∈ {r | 0 < horizonFn M a q α ε r θ ∧
      redshiftFn M a q α r θ ≠ 0 ∧ rhoSq a r θ ≠ 0}) :
    HasDerivAt (fun s ↦ trSectorW M a q α ε s θ) (trSectorWDeriv M a q α ε r θ) r := by
  rcases hmem with ⟨hH, hR, hρ⟩
  have hf : (fun s ↦ trSectorW M a q α ε s θ) =
      fun s ↦ Real.sqrt (horizonFn M a q α ε s θ * |redshiftFn M a q α s θ|) / rhoSq a s θ := by
    ext s; rw [trSectorW_def]
  rw [hf]
  have hd_absR := (hasDerivAt_abs hR).comp r (hasDerivAt_redshiftFn M a q α r θ)
  change HasDerivAt (fun s ↦ |redshiftFn M a q α s θ|) _ r at hd_absR
  have hd_prod :=
    (hasDerivAt_horizonFn (M := M) (q := q) (α := α) (ε := ε) hρ).mul hd_absR
  change HasDerivAt (fun s ↦ horizonFn M a q α ε s θ * |redshiftFn M a q α s θ|) _ r at hd_prod
  have hd_sqrt := (Real.hasDerivAt_sqrt (mul_pos hH (abs_pos.mpr hR)).ne').comp r hd_prod
  change HasDerivAt (fun s ↦ Real.sqrt (horizonFn M a q α ε s θ *
    |redshiftFn M a q α s θ|)) _ r at hd_sqrt
  have hd_div := hd_sqrt.div (hasDerivAt_rhoSq a r θ) hρ
  change HasDerivAt (fun s ↦ Real.sqrt (horizonFn M a q α ε s θ *
    |redshiftFn M a q α s θ|) / rhoSq a s θ) _ r at hd_div
  convert hd_div using 1; rw [trSectorWDeriv_def]; ring

private lemma sign_mul_div_abs {x : ℝ} (hx : x ≠ 0) :
    (SignType.sign x : ℝ) / |x| = 1 / x := by
  rcases lt_or_gt_of_ne hx with h | h
  · simp [h, abs_of_neg h, div_neg, neg_div]
  · simp [h, abs_of_pos h]

private lemma trSectorPrefactor_mul_trSectorWDeriv_eq {M a q α ε r θ : ℝ}
    (hH : 0 < horizonFn M a q α ε r θ) (hR : redshiftFn M a q α r θ ≠ 0)
    (h1h : 1 + deformFn M a ε r θ ≠ 0) (hρ : rhoSq a r θ ≠ 0) :
    trSectorPrefactor M a q α ε r θ * trSectorWDeriv M a q α ε r θ =
      conformalFactor α r θ ^ 2 / (2 * (1 + deformFn M a ε r θ) * rhoSq a r θ) *
        (horizonFnDeriv M a q α ε r θ +
          horizonFn M a q α ε r θ * radialMetricPolyDeriv M a q α r / redshiftFn M a q α r θ -
          2 * horizonFn M a q α ε r θ * (2 * r) / rhoSq a r θ) := by
  rw [trSectorPrefactor_def, trSectorWDeriv_def]
  set H := horizonFn M a q α ε r θ; set R := redshiftFn M a q α r θ
  have hsH : Real.sqrt H ≠ 0 := (Real.sqrt_pos.mpr hH).ne'
  have hsR : Real.sqrt |R| ≠ 0 := (Real.sqrt_pos.mpr (abs_pos.mpr hR)).ne'
  have habsR : |R| ≠ 0 := abs_ne_zero.mpr hR
  have hsgn : (SignType.sign R : ℝ) = |R| / R := by
    have := sign_mul_div_abs hR; field_simp [habsR, hR] at this ⊢; linarith
  rw [Real.sqrt_mul hH.le |R|, hsgn]
  field_simp [hsH, hsR, h1h, hρ, habsR, hR]
  rw [Real.sq_sqrt (abs_nonneg R), Real.sq_sqrt hH.le]; ring

private lemma continuous_conformalFactor (α θ : ℝ) :
    Continuous (fun r ↦ conformalFactor α r θ) := by
  have : (fun r ↦ conformalFactor α r θ) = fun r ↦ 1 - α * r * Real.cos θ := by
    ext r; rw [conformalFactor_def]
  rw [this]; fun_prop

private lemma continuous_rhoSq (a θ : ℝ) : Continuous (fun r ↦ rhoSq a r θ) := by
  have : (fun r ↦ rhoSq a r θ) = fun r ↦ r ^ 2 + a ^ 2 * Real.cos θ ^ 2 := by
    ext r; rw [rhoSq_def]
  rw [this]; fun_prop

private lemma continuous_redshiftFn (M a q α θ : ℝ) :
    Continuous (fun r ↦ redshiftFn M a q α r θ) := by
  have : (fun r ↦ redshiftFn M a q α r θ) = fun r ↦
      (a ^ 2 + q ^ 2 - 2 * M * r + r ^ 2) * (1 - α ^ 2 * r ^ 2) -
        a ^ 2 * polarMetricPoly M a q α θ * Real.sin θ ^ 2 := by
    ext r; rw [redshiftFn_def, radialMetricPoly_def]
  rw [this]; fun_prop

private lemma continuousAt_deformFn {M a ε rp θ : ℝ} (hρ : rhoSq a rp θ ≠ 0) :
    ContinuousAt (fun r ↦ deformFn M a ε r θ) rp := by
  have hf : (fun r ↦ deformFn M a ε r θ) = fun r ↦ ε * M ^ 3 * r / rhoSq a r θ ^ 2 := by
    ext r; rw [deformFn_def]
  rw [hf]
  exact (continuous_const.mul continuous_id).continuousAt.div
    ((continuous_rhoSq a θ).continuousAt.pow 2) (pow_ne_zero 2 hρ)

private lemma continuousAt_horizonFnDeriv {M a q α ε rp θ : ℝ} (hρ : rhoSq a rp θ ≠ 0) :
    ContinuousAt (fun r ↦ horizonFnDeriv M a q α ε r θ) rp := by
  have hf : (fun r ↦ horizonFnDeriv M a q α ε r θ) =
      fun r ↦ ((1 - α ^ 2 * r ^ 2) * (2 * r - 2 * M) -
        2 * α ^ 2 * r * (a ^ 2 + q ^ 2 + r ^ 2 - 2 * M * r)) +
        a ^ 2 * ε * M ^ 3 * Real.sin θ ^ 2 *
          (1 / rhoSq a r θ ^ 2 - 4 * r ^ 2 / rhoSq a r θ ^ 3) := by
    ext r; rw [horizonFnDeriv_def, radialMetricPolyDeriv_def]
  rw [hf]
  have h1 : ContinuousAt (fun r ↦ (1 - α ^ 2 * r ^ 2) * (2 * r - 2 * M) -
      2 * α ^ 2 * r * (a ^ 2 + q ^ 2 + r ^ 2 - 2 * M * r)) rp := by fun_prop
  have h2 := (continuousAt_const (y := (1 : ℝ))).div
    ((continuous_rhoSq a θ).continuousAt.pow 2) (pow_ne_zero 2 hρ)
  have h3 := ((continuousAt_const (y := (4 : ℝ))).mul (continuousAt_id.pow 2)).div
    ((continuous_rhoSq a θ).continuousAt.pow 3) (pow_ne_zero 3 hρ)
  exact h1.add ((continuousAt_const (y := a ^ 2 * ε * M ^ 3 * Real.sin θ ^ 2)).mul (h2.sub h3))

private lemma eventually_trSector_regular {M a q α ε rp θ : ℝ}
    (hH0 : horizonFn M a q α ε rp θ = 0) (hR0 : redshiftFn M a q α rp θ ≠ 0)
    (h1h0 : 1 + deformFn M a ε rp θ ≠ 0) (hρ0 : rhoSq a rp θ ≠ 0)
    (hH' : 0 < horizonFnDeriv M a q α ε rp θ) :
    ∀ᶠ r in nhdsWithin rp (Set.Ioi rp),
      0 < horizonFn M a q α ε r θ ∧ redshiftFn M a q α r θ ≠ 0 ∧
        1 + deformFn M a ε r θ ≠ 0 ∧ rhoSq a r θ ≠ 0 := by
  have h_rho :=
    ((continuous_rhoSq a θ).continuousAt.eventually_ne hρ0).filter_mono
      (nhdsWithin_le_nhds (s := Set.Ioi rp))
  have h_R :=
    ((continuous_redshiftFn M a q α θ).continuousAt.eventually_ne hR0).filter_mono
      (nhdsWithin_le_nhds (s := Set.Ioi rp))
  have h_1h :=
    ((continuousAt_const.add (continuousAt_deformFn hρ0)).eventually_ne h1h0).filter_mono
      (nhdsWithin_le_nhds (s := Set.Ioi rp))
  have hslope_pos := ((hasDerivAt_iff_tendsto_slope_left_right.mp
    (hasDerivAt_horizonFn (M := M) (q := q) (α := α) (ε := ε) hρ0)).2).eventually
    (eventually_gt_nhds hH')
  have h_H : ∀ᶠ r in nhdsWithin rp (Set.Ioi rp), 0 < horizonFn M a q α ε r θ := by
    filter_upwards [hslope_pos, eventually_mem_nhdsWithin] with r hr hrgt
    have hsub : 0 < r - rp := sub_pos.mpr hrgt
    rw [slope_def_field, hH0, sub_zero] at hr
    have hmul := mul_pos hr hsub
    rwa [div_mul_cancel₀ _ hsub.ne'] at hmul
  filter_upwards [h_H, h_R, h_1h, h_rho] with r h1 h2 h3 h4
  exact ⟨h1, h2, h3, h4⟩

/-- Horizon limit of the $t$-$r$ sector derivative recovers `surfaceGravity` (Eqs. `4.1`--`4.2`). -/
theorem tendsto_trSectorPrefactor_mul_deriv_trSectorW {M a q α ε rp θ : ℝ}
    (hH0 : horizonFn M a q α ε rp θ = 0) (hR0 : redshiftFn M a q α rp θ ≠ 0)
    (h1h0 : 1 + deformFn M a ε rp θ ≠ 0) (hρ0 : rhoSq a rp θ ≠ 0)
    (hH' : 0 < horizonFnDeriv M a q α ε rp θ) :
    Filter.Tendsto
      (fun r ↦ trSectorPrefactor M a q α ε r θ * deriv (fun s ↦ trSectorW M a q α ε s θ) r)
      (nhdsWithin rp (Set.Ioi rp)) (nhds (surfaceGravity M a q α ε rp θ)) := by
  have heq : (fun r ↦ trSectorPrefactor M a q α ε r θ *
      deriv (fun s ↦ trSectorW M a q α ε s θ) r) =ᶠ[nhdsWithin rp (Set.Ioi rp)]
      fun r ↦ conformalFactor α r θ ^ 2 / (2 * (1 + deformFn M a ε r θ) * rhoSq a r θ) *
        (horizonFnDeriv M a q α ε r θ +
          horizonFn M a q α ε r θ * radialMetricPolyDeriv M a q α r / redshiftFn M a q α r θ -
          2 * horizonFn M a q α ε r θ * (2 * r) / rhoSq a r θ) := by
    filter_upwards [eventually_trSector_regular hH0 hR0 h1h0 hρ0 hH'] with r ⟨hH, hR, h1h, hρ⟩
    rw [(hasDerivAt_trSectorW ⟨hH, hR, hρ⟩).deriv]
    exact trSectorPrefactor_mul_trSectorWDeriv_eq hH hR h1h hρ
  have hc_R' : Continuous (fun r ↦ radialMetricPolyDeriv M a q α r) := by
    have : (fun r ↦ radialMetricPolyDeriv M a q α r) =
        fun r ↦ (1 - α ^ 2 * r ^ 2) * (2 * r - 2 * M) -
          2 * α ^ 2 * r * (a ^ 2 + q ^ 2 + r ^ 2 - 2 * M * r) := by
      ext r; rw [radialMetricPolyDeriv_def]
    rw [this]; fun_prop
  have hc_H :=
    (hasDerivAt_horizonFn (M := M) (q := q) (α := α) (ε := ε) hρ0).continuousAt
  have hc_pre := ((continuous_conformalFactor α θ).continuousAt.pow 2).div
    (((continuousAt_const (y := (2 : ℝ))).mul
      (continuousAt_const.add (continuousAt_deformFn hρ0))).mul
      (continuous_rhoSq a θ).continuousAt) (mul_ne_zero (mul_ne_zero two_ne_zero h1h0) hρ0)
  have hc_t2 := (hc_H.mul hc_R'.continuousAt).div (continuous_redshiftFn M a q α θ).continuousAt hR0
  have hc_t3 := (((continuousAt_const (y := (2 : ℝ))).mul hc_H).mul
    ((continuousAt_const (y := (2 : ℝ))).mul continuousAt_id)).div
    (continuous_rhoSq a θ).continuousAt hρ0
  have hc_rhs := hc_pre.mul
    (((continuousAt_horizonFnDeriv (M := M) (q := q) (α := α) (ε := ε) hρ0).add hc_t2).sub
      hc_t3)
  have hval : conformalFactor α rp θ ^ 2 / (2 * (1 + deformFn M a ε rp θ) * rhoSq a rp θ) *
      (horizonFnDeriv M a q α ε rp θ +
        horizonFn M a q α ε rp θ * radialMetricPolyDeriv M a q α rp / redshiftFn M a q α rp θ -
        2 * horizonFn M a q α ε rp θ * (2 * rp) / rhoSq a rp θ) =
      surfaceGravity M a q α ε rp θ := by
    rw [hH0, zero_mul, zero_div, add_zero, mul_zero, zero_mul, zero_div, sub_zero,
      surfaceGravity_def]
  rw [← hval]
  exact (hc_rhs.tendsto.mono_left nhdsWithin_le_nhds).congr' heq.symm

/-- Direct Eq. (`4.1`) derivation from the `t-r` block of `metricMatrix`. -/
theorem tendsto_surfaceGravity_of_metricMatrix {M a q α ε rp θ : ℝ}
    (hH0 : horizonFn M a q α ε rp θ = 0) (hR0 : redshiftFn M a q α rp θ ≠ 0)
    (h1h0 : 1 + deformFn M a ε rp θ ≠ 0) (hρ0 : rhoSq a rp θ ≠ 0)
    (hΩ0 : conformalFactor α rp θ ≠ 0) (hH' : 0 < horizonFnDeriv M a q α ε rp θ) :
    Filter.Tendsto
      (fun r ↦
        (1 / Real.sqrt |metricMatrix M a q α ε r θ 0 0 * metricMatrix M a q α ε r θ 1 1|) *
          deriv (fun s ↦
            Real.sqrt |metricMatrix M a q α ε s θ 0 0 * metricMatrix M a q α ε s θ 1 1| /
              metricMatrix M a q α ε s θ 1 1) r)
      (nhdsWithin rp (Set.Ioi rp)) (nhds (surfaceGravity M a q α ε rp θ)) := by
  have hΩ_ne :=
    ((continuous_conformalFactor α θ).continuousAt.eventually_ne hΩ0).filter_mono
      (nhdsWithin_le_nhds (s := Set.Ioi rp))
  have hev := (eventually_trSector_regular hH0 hR0 h1h0 hρ0 hH').and hΩ_ne
  have hsign_1h : ∀ᶠ r in nhdsWithin rp (Set.Ioi rp),
      |1 + deformFn M a ε r θ| / (1 + deformFn M a ε r θ) =
        (SignType.sign (1 + deformFn M a ε rp θ) : ℝ) := by
    have hc_1h : ContinuousAt (fun r ↦ 1 + deformFn M a ε r θ) rp :=
      continuousAt_const.add (continuousAt_deformFn hρ0)
    rcases lt_or_gt_of_ne h1h0 with hlt | hgt
    · filter_upwards [(hc_1h.eventually (eventually_lt_nhds hlt)).filter_mono
        (nhdsWithin_le_nhds (s := Set.Ioi rp))] with r hr
      rw [abs_of_neg hr, neg_div, div_self hr.ne]
      simp [hlt]
    · filter_upwards [(hc_1h.eventually (eventually_gt_nhds hgt)).filter_mono
        (nhdsWithin_le_nhds (s := Set.Ioi rp))] with r hr
      rw [abs_of_pos hr, div_self hr.ne']
      simp [hgt]
  have hmetric_id : ∀ r, 0 < horizonFn M a q α ε r θ → redshiftFn M a q α r θ ≠ 0 →
      1 + deformFn M a ε r θ ≠ 0 → rhoSq a r θ ≠ 0 → conformalFactor α r θ ≠ 0 →
      (Real.sqrt |metricMatrix M a q α ε r θ 0 0 * metricMatrix M a q α ε r θ 1 1| =
        |1 + deformFn M a ε r θ| * Real.sqrt |redshiftFn M a q α r θ| /
          (conformalFactor α r θ ^ 2 * Real.sqrt (horizonFn M a q α ε r θ)) ∧
      Real.sqrt |metricMatrix M a q α ε r θ 0 0 * metricMatrix M a q α ε r θ 1 1| /
          metricMatrix M a q α ε r θ 1 1 =
        (|1 + deformFn M a ε r θ| / (1 + deformFn M a ε r θ)) * trSectorW M a q α ε r θ) := by
    intro r hH hR h1h hρ hΩ
    have hprod : |metricMatrix M a q α ε r θ 0 0 * metricMatrix M a q α ε r θ 1 1| =
        (|1 + deformFn M a ε r θ| / conformalFactor α r θ ^ 2) ^ 2 *
          (|redshiftFn M a q α r θ| / horizonFn M a q α ε r θ) := by
      simp only [metricMatrix_tt, metricMatrix_rr]
      have h00 : -(radialMetricPoly M a q α r / rhoSq a r θ -
          a ^ 2 * polarMetricPoly M a q α θ * Real.sin θ ^ 2 / rhoSq a r θ) *
          (1 + deformFn M a ε r θ) / conformalFactor α r θ ^ 2 =
          -(redshiftFn M a q α r θ * (1 + deformFn M a ε r θ) /
            (rhoSq a r θ * conformalFactor α r θ ^ 2)) := by
        rw [redshiftFn_def]; field_simp [hρ, hΩ]
      rw [h00, ← horizonFn_def]
      have hmul : -(redshiftFn M a q α r θ * (1 + deformFn M a ε r θ) /
          (rhoSq a r θ * conformalFactor α r θ ^ 2)) *
          (rhoSq a r θ * (1 + deformFn M a ε r θ) /
            (conformalFactor α r θ ^ 2 * horizonFn M a q α ε r θ)) =
          -((1 + deformFn M a ε r θ) / conformalFactor α r θ ^ 2) ^ 2 *
            (redshiftFn M a q α r θ / horizonFn M a q α ε r θ) := by
        field_simp [hρ, hΩ, hH.ne']
      rw [hmul, abs_mul, abs_neg, abs_pow, abs_div,
        abs_of_nonneg (sq_nonneg (conformalFactor α r θ)), abs_div, abs_of_pos hH]
    have hsqrt : Real.sqrt |metricMatrix M a q α ε r θ 0 0 * metricMatrix M a q α ε r θ 1 1| =
        |1 + deformFn M a ε r θ| * Real.sqrt |redshiftFn M a q α r θ| /
          (conformalFactor α r θ ^ 2 * Real.sqrt (horizonFn M a q α ε r θ)) := by
      rw [hprod, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (div_nonneg (abs_nonneg _)
        (sq_nonneg _)), Real.sqrt_div (abs_nonneg _)]; ring
    refine ⟨hsqrt, ?_⟩
    rw [hsqrt, trSectorW_def, Real.sqrt_mul hH.le _]
    simp only [metricMatrix_rr]
    rw [← horizonFn_def]
    have hsH : Real.sqrt (horizonFn M a q α ε r θ) ≠ 0 := (Real.sqrt_pos.mpr hH).ne'
    field_simp [hΩ, h1h, hρ, hH.ne', hsH]; rw [Real.sq_sqrt hH.le]
  have hev_nhds := (eventually_nhdsWithin_eventually_nhds_iff_of_isOpen isOpen_Ioi).mpr
    (hev.and hsign_1h)
  have hW_loc : ∀ᶠ r in nhdsWithin rp (Set.Ioi rp),
      deriv (fun s ↦
        Real.sqrt |metricMatrix M a q α ε s θ 0 0 * metricMatrix M a q α ε s θ 1 1| /
          metricMatrix M a q α ε s θ 1 1) r =
        (SignType.sign (1 + deformFn M a ε rp θ) : ℝ) *
          deriv (fun s ↦ trSectorW M a q α ε s θ) r := by
    filter_upwards [hev, hev_nhds] with r ⟨⟨hH, hR, _, hρ⟩, _⟩ hr
    have hloc : (fun s ↦
        Real.sqrt |metricMatrix M a q α ε s θ 0 0 * metricMatrix M a q α ε s θ 1 1| /
          metricMatrix M a q α ε s θ 1 1) =ᶠ[nhds r]
        fun s ↦ (SignType.sign (1 + deformFn M a ε rp θ) : ℝ) * trSectorW M a q α ε s θ := by
      filter_upwards [hr] with s ⟨⟨⟨hsH, hsR, hs1h, hsρ⟩, hsΩ⟩, hsg⟩
      rw [(hmetric_id s hsH hsR hs1h hsρ hsΩ).2, hsg]
    rw [hloc.deriv_eq, deriv_const_mul _ (hasDerivAt_trSectorW ⟨hH, hR, hρ⟩).differentiableAt]
  have heq_full : (fun r ↦
      (1 / Real.sqrt |metricMatrix M a q α ε r θ 0 0 * metricMatrix M a q α ε r θ 1 1|) *
        deriv (fun s ↦
          Real.sqrt |metricMatrix M a q α ε s θ 0 0 * metricMatrix M a q α ε s θ 1 1| /
            metricMatrix M a q α ε s θ 1 1) r) =ᶠ[nhdsWithin rp (Set.Ioi rp)]
      fun r ↦ trSectorPrefactor M a q α ε r θ * deriv (fun s ↦ trSectorW M a q α ε s θ) r := by
    filter_upwards [hev, hsign_1h, hW_loc] with r ⟨⟨hH, hR, h1h, hρ⟩, hΩ⟩ hsg hw
    rw [(hmetric_id r hH hR h1h hρ hΩ).1, hw, trSectorPrefactor_def]
    have hpre : 1 / (|1 + deformFn M a ε r θ| * Real.sqrt |redshiftFn M a q α r θ| /
          (conformalFactor α r θ ^ 2 * Real.sqrt (horizonFn M a q α ε r θ))) =
        (|1 + deformFn M a ε r θ| / (1 + deformFn M a ε r θ)) *
          (conformalFactor α r θ ^ 2 * Real.sqrt (horizonFn M a q α ε r θ) /
            ((1 + deformFn M a ε r θ) * Real.sqrt |redshiftFn M a q α r θ|)) := by
      have habs1h : |1 + deformFn M a ε r θ| ≠ 0 := abs_ne_zero.mpr h1h
      have hsR : Real.sqrt |redshiftFn M a q α r θ| ≠ 0 :=
        (Real.sqrt_pos.mpr (abs_pos.mpr hR)).ne'
      have hsq : |1 + deformFn M a ε r θ| * |1 + deformFn M a ε r θ| =
          (1 + deformFn M a ε r θ) ^ 2 := by rw [← sq, sq_abs]
      rw [one_div_div, div_mul_div_comm, div_eq_div_iff (mul_ne_zero habs1h hsR)
        (mul_ne_zero h1h (mul_ne_zero h1h hsR))]
      linear_combination -(conformalFactor α r θ ^ 2 * Real.sqrt (horizonFn M a q α ε r θ) *
        Real.sqrt |redshiftFn M a q α r θ|) * hsq
    rw [hpre, hsg]
    have hsgn2 : (SignType.sign (1 + deformFn M a ε rp θ) : ℝ) *
        (SignType.sign (1 + deformFn M a ε rp θ) : ℝ) = 1 := by
      rcases lt_or_gt_of_ne h1h0 with hlt | hgt
      · simp [hlt]
      · simp [hgt]
    rw [mul_mul_mul_comm, hsgn2, one_mul]
  exact (tendsto_trSectorPrefactor_mul_deriv_trSectorW hH0 hR0 h1h0 hρ0 hH').congr' heq_full.symm

/-! ### 2. Thermodynamic Quantities and Substituted First Law -/

/-- Horizon angular velocity $\omega_+ = -g_{t\phi} / g_{\phi\phi}$. -/
def angularVelocity (M a q α ε rp θ : ℝ) : ℝ :=
  -(metricMatrix M a q α ε rp θ 0 3) / (metricMatrix M a q α ε rp θ 3 3)

theorem angularVelocity_def (M a q α ε rp θ : ℝ) :
    angularVelocity M a q α ε rp θ =
      -(metricMatrix M a q α ε rp θ 0 3) / (metricMatrix M a q α ε rp θ 3 3) := by rfl

/-- Regularized rational expression for horizon angular velocity (corrected Eq. `4.3`). -/
def angularVelocityExpr (M a q α ε rp θ : ℝ) : ℝ :=
  a * (polarMetricPoly M a q α θ * (rp ^ 2 + a ^ 2) - radialMetricPoly M a q α rp) *
      (1 + deformFn M a ε rp θ) /
    (polarMetricPoly M a q α θ * (rp ^ 2 + a ^ 2) ^ 2 -
      radialMetricPoly M a q α rp * a ^ 2 * Real.sin θ ^ 2 * (1 + deformFn M a ε rp θ))

theorem angularVelocityExpr_def (M a q α ε rp θ : ℝ) :
    angularVelocityExpr M a q α ε rp θ =
      a * (polarMetricPoly M a q α θ * (rp ^ 2 + a ^ 2) - radialMetricPoly M a q α rp) *
          (1 + deformFn M a ε rp θ) /
        (polarMetricPoly M a q α θ * (rp ^ 2 + a ^ 2) ^ 2 -
          radialMetricPoly M a q α rp * a ^ 2 * Real.sin θ ^ 2 *
            (1 + deformFn M a ε rp θ)) := by rfl

/-- Exact evaluation of `-g_{t\phi} / g_{\phi\phi}` without the extraneous `P` in numerator, on the
regular domain where `g_{\phi\phi} ≠ 0` (`hden`). -/
theorem angularVelocity_eq {M a q α ε rp θ : ℝ}
    (hs : Real.sin θ ≠ 0) (hρ : rhoSq a rp θ ≠ 0) (hΩ : conformalFactor α rp θ ≠ 0)
    (hden : polarMetricPoly M a q α θ * (rp ^ 2 + a ^ 2) ^ 2 -
      radialMetricPoly M a q α rp * a ^ 2 * Real.sin θ ^ 2 *
        (1 + deformFn M a ε rp θ) ≠ 0) :
    angularVelocity M a q α ε rp θ =
      a * (polarMetricPoly M a q α θ * (rp ^ 2 + a ^ 2) - radialMetricPoly M a q α rp) *
          (1 + deformFn M a ε rp θ) /
        (polarMetricPoly M a q α θ * (rp ^ 2 + a ^ 2) ^ 2 -
          radialMetricPoly M a q α rp * a ^ 2 * Real.sin θ ^ 2 *
            (1 + deformFn M a ε rp θ)) := by
  rw [angularVelocity_def, metricMatrix_tphi, metricMatrix_phiphi]
  set P := polarMetricPoly M a q α θ; set Q := radialMetricPoly M a q α rp
  set h1 := 1 + deformFn M a ε rp θ; set s2 := Real.sin θ ^ 2
  set ρ2 := rhoSq a rp θ; set Ω := conformalFactor α rp θ
  have hc : s2 / (ρ2 * Ω ^ 2) ≠ 0 :=
    div_ne_zero (pow_ne_zero 2 hs) (mul_ne_zero hρ (pow_ne_zero 2 hΩ))
  have hnum : -(-a * s2 * (P * (rp ^ 2 + a ^ 2) - Q) * h1 / (ρ2 * Ω ^ 2)) =
      (s2 / (ρ2 * Ω ^ 2)) * (a * (P * (rp ^ 2 + a ^ 2) - Q) * h1) := by ring
  have hden_eq : s2 * (P * (rp ^ 2 + a ^ 2) ^ 2 / ρ2 - Q * a ^ 2 * s2 * h1 / ρ2) / Ω ^ 2 =
      (s2 / (ρ2 * Ω ^ 2)) * (P * (rp ^ 2 + a ^ 2) ^ 2 - Q * a ^ 2 * s2 * h1) := by
    field_simp [hρ, pow_ne_zero 2 hΩ]
  rw [hnum, hden_eq, div_eq_div_iff (mul_ne_zero hc hden) hden]
  ring

/-- Horizon area defined via $A = 4\pi a / \omega_+$. -/
def horizonArea (M a q α ε rp θ : ℝ) : ℝ :=
  4 * Real.pi * a / angularVelocity M a q α ε rp θ

theorem horizonArea_def (M a q α ε rp θ : ℝ) :
    horizonArea M a q α ε rp θ = 4 * Real.pi * a / angularVelocity M a q α ε rp θ := by rfl

/-- Regularized rational expression for the horizon area $A$ (Eq. `area`). -/
def horizonAreaExpr (M a q α ε rp θ : ℝ) : ℝ :=
  4 * Real.pi *
      (polarMetricPoly M a q α θ * (rp ^ 2 + a ^ 2) ^ 2 -
        radialMetricPoly M a q α rp * a ^ 2 * Real.sin θ ^ 2 * (1 + deformFn M a ε rp θ)) /
    ((polarMetricPoly M a q α θ * (rp ^ 2 + a ^ 2) - radialMetricPoly M a q α rp) *
      (1 + deformFn M a ε rp θ))

theorem horizonAreaExpr_def (M a q α ε rp θ : ℝ) :
    horizonAreaExpr M a q α ε rp θ =
      4 * Real.pi *
          (polarMetricPoly M a q α θ * (rp ^ 2 + a ^ 2) ^ 2 -
            radialMetricPoly M a q α rp * a ^ 2 * Real.sin θ ^ 2 *
              (1 + deformFn M a ε rp θ)) /
        ((polarMetricPoly M a q α θ * (rp ^ 2 + a ^ 2) - radialMetricPoly M a q α rp) *
          (1 + deformFn M a ε rp θ)) := by rfl

/-- Equality between `horizonArea` and `horizonAreaExpr` on the regular rotating domain. -/
theorem horizonArea_eq_horizonAreaExpr {M a q α ε rp θ : ℝ}
    (ha : a ≠ 0) (hs : Real.sin θ ≠ 0)
    (hPQ : polarMetricPoly M a q α θ * (rp ^ 2 + a ^ 2) - radialMetricPoly M a q α rp ≠ 0)
    (h1h : 1 + deformFn M a ε rp θ ≠ 0)
    (hρ : rhoSq a rp θ ≠ 0) (hΩ : conformalFactor α rp θ ≠ 0)
    (hden : polarMetricPoly M a q α θ * (rp ^ 2 + a ^ 2) ^ 2 -
      radialMetricPoly M a q α rp * a ^ 2 * Real.sin θ ^ 2 *
        (1 + deformFn M a ε rp θ) ≠ 0) :
    horizonArea M a q α ε rp θ = horizonAreaExpr M a q α ε rp θ := by
  rw [horizonArea_def, angularVelocity_eq hs hρ hΩ hden, horizonAreaExpr_def]
  have hnum : a * (polarMetricPoly M a q α θ * (rp ^ 2 + a ^ 2) -
      radialMetricPoly M a q α rp) * (1 + deformFn M a ε rp θ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero ha hPQ) h1h
  field_simp [hnum, hden]

/-- Product identity $A \cdot \omega_+ = 4\pi a$ on the regular rotating horizon. -/
theorem horizonArea_mul_angularVelocity {M a q α ε rp θ : ℝ}
    (ha : a ≠ 0) (hs : Real.sin θ ≠ 0) (hρ : rhoSq a rp θ ≠ 0)
    (hΩ : conformalFactor α rp θ ≠ 0)
    (hPQ : polarMetricPoly M a q α θ * (rp ^ 2 + a ^ 2) - radialMetricPoly M a q α rp ≠ 0)
    (h1h : 1 + deformFn M a ε rp θ ≠ 0)
    (hden : polarMetricPoly M a q α θ * (rp ^ 2 + a ^ 2) ^ 2 -
      radialMetricPoly M a q α rp * a ^ 2 * Real.sin θ ^ 2 *
        (1 + deformFn M a ε rp θ) ≠ 0) :
    horizonArea M a q α ε rp θ * angularVelocity M a q α ε rp θ = 4 * Real.pi * a := by
  have hω : angularVelocity M a q α ε rp θ ≠ 0 := by
    rw [angularVelocity_eq hs hρ hΩ hden]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero ha hPQ) h1h) hden
  rw [horizonArea_def, div_mul_cancel₀ _ hω]

/-- Positivity of `horizonAreaExpr` on the regular horizon locus. -/
theorem horizonAreaExpr_pos {M a q α ε rp θ : ℝ}
    (hPQ : 0 < polarMetricPoly M a q α θ * (rp ^ 2 + a ^ 2) - radialMetricPoly M a q α rp)
    (h1h : 0 < 1 + deformFn M a ε rp θ)
    (hden : 0 < polarMetricPoly M a q α θ * (rp ^ 2 + a ^ 2) ^ 2 -
      radialMetricPoly M a q α rp * a ^ 2 * Real.sin θ ^ 2 * (1 + deformFn M a ε rp θ)) :
    0 < horizonAreaExpr M a q α ε rp θ := by
  rw [horizonAreaExpr_def]
  exact div_pos (mul_pos (mul_pos (by norm_num) Real.pi_pos) hden) (mul_pos hPQ h1h)

/-- Black hole entropy $S = A / 4$ using the regular horizon area `horizonAreaExpr`. -/
def bhEntropy (M a q α ε rp θ : ℝ) : ℝ := horizonAreaExpr M a q α ε rp θ / 4

theorem bhEntropy_def (M a q α ε rp θ : ℝ) :
    bhEntropy M a q α ε rp θ = horizonAreaExpr M a q α ε rp θ / 4 := by rfl

/-- Explicit form of `bhEntropy` matching the charged entropy expression in Sec. 3.1. -/
theorem bhEntropy_eq (M a q α ε rp θ : ℝ) :
    bhEntropy M a q α ε rp θ =
      Real.pi *
          (polarMetricPoly M a q α θ * (rp ^ 2 + a ^ 2) ^ 2 -
            radialMetricPoly M a q α rp * a ^ 2 * Real.sin θ ^ 2 *
              (1 + deformFn M a ε rp θ)) /
        ((polarMetricPoly M a q α θ * (rp ^ 2 + a ^ 2) - radialMetricPoly M a q α rp) *
          (1 + deformFn M a ε rp θ)) := by
  rw [bhEntropy_def, horizonAreaExpr_def]; ring

/-- Horizon electrostatic potential $\varphi_+ = 4\pi q r_+ / A$. -/
def electrostaticPotential (M a q α ε rp θ : ℝ) : ℝ :=
  4 * Real.pi * q * rp / horizonAreaExpr M a q α ε rp θ

theorem electrostaticPotential_def (M a q α ε rp θ : ℝ) :
    electrostaticPotential M a q α ε rp θ =
      4 * Real.pi * q * rp / horizonAreaExpr M a q α ε rp θ := by rfl

/-- Corrected Eq. (`4.5`) expression for `electrostaticPotential` preserving `P` on the regular
domain where `horizonAreaExpr ≠ 0` (`hden`, `hPQ`, `h1h`). -/
theorem electrostaticPotential_eq {M a q α ε rp θ : ℝ}
    (hPQ : polarMetricPoly M a q α θ * (rp ^ 2 + a ^ 2) - radialMetricPoly M a q α rp ≠ 0)
    (h1h : 1 + deformFn M a ε rp θ ≠ 0)
    (hden : polarMetricPoly M a q α θ * (rp ^ 2 + a ^ 2) ^ 2 -
      radialMetricPoly M a q α rp * a ^ 2 * Real.sin θ ^ 2 *
        (1 + deformFn M a ε rp θ) ≠ 0) :
    electrostaticPotential M a q α ε rp θ =
      q * rp * (polarMetricPoly M a q α θ * (rp ^ 2 + a ^ 2) - radialMetricPoly M a q α rp) *
          (1 + deformFn M a ε rp θ) /
        (polarMetricPoly M a q α θ * (rp ^ 2 + a ^ 2) ^ 2 -
          radialMetricPoly M a q α rp * a ^ 2 * Real.sin θ ^ 2 *
            (1 + deformFn M a ε rp θ)) := by
  have hA_ne : horizonAreaExpr M a q α ε rp θ ≠ 0 := by
    rw [horizonAreaExpr_def]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_pos.ne') hden)
      (mul_ne_zero hPQ h1h)
  rw [electrostaticPotential_def, div_eq_div_iff hA_ne hden, horizonAreaExpr_def]
  field_simp [hPQ, h1h]

/-- Substituted algebraic form of the first law `(κ₊ / 8π) dA + ω₊ dJ + φ₊ dq` (Eq. `l1`). -/
theorem firstLaw_substitution_eq {M a q α ε rp θ dA dJ dq : ℝ}
    (hs : Real.sin θ ≠ 0) (hρ : rhoSq a rp θ ≠ 0) (hΩ : conformalFactor α rp θ ≠ 0)
    (hPQ : polarMetricPoly M a q α θ * (rp ^ 2 + a ^ 2) - radialMetricPoly M a q α rp ≠ 0)
    (h1h : 1 + deformFn M a ε rp θ ≠ 0)
    (hden : polarMetricPoly M a q α θ * (rp ^ 2 + a ^ 2) ^ 2 -
      radialMetricPoly M a q α rp * a ^ 2 * Real.sin θ ^ 2 *
        (1 + deformFn M a ε rp θ) ≠ 0) :
    surfaceGravity M a q α ε rp θ / (8 * Real.pi) * dA +
        angularVelocity M a q α ε rp θ * dJ +
        electrostaticPotential M a q α ε rp θ * dq =
      conformalFactor α rp θ ^ 2 /
          (16 * Real.pi * (1 + deformFn M a ε rp θ) * rhoSq a rp θ) *
          ((1 - α ^ 2 * rp ^ 2) * (2 * rp - 2 * M) -
            2 * α ^ 2 * rp * (a ^ 2 + q ^ 2 + rp ^ 2 - 2 * M * rp) +
            a ^ 2 * ε * M ^ 3 * Real.sin θ ^ 2 *
              (1 / (rp ^ 2 + a ^ 2 * Real.cos θ ^ 2) ^ 2 -
                4 * rp ^ 2 / (rp ^ 2 + a ^ 2 * Real.cos θ ^ 2) ^ 3)) * dA +
        a * (polarMetricPoly M a q α θ * (rp ^ 2 + a ^ 2) - radialMetricPoly M a q α rp) *
            (1 + deformFn M a ε rp θ) * dJ /
          (polarMetricPoly M a q α θ * (rp ^ 2 + a ^ 2) ^ 2 -
            radialMetricPoly M a q α rp * a ^ 2 * Real.sin θ ^ 2 *
              (1 + deformFn M a ε rp θ)) +
        q * rp * (polarMetricPoly M a q α θ * (rp ^ 2 + a ^ 2) - radialMetricPoly M a q α rp) *
            (1 + deformFn M a ε rp θ) * dq /
          (polarMetricPoly M a q α θ * (rp ^ 2 + a ^ 2) ^ 2 -
            radialMetricPoly M a q α rp * a ^ 2 * Real.sin θ ^ 2 *
              (1 + deformFn M a ε rp θ)) := by
  rw [surfaceGravity_eq, angularVelocity_eq hs hρ hΩ hden,
    electrostaticPotential_eq hPQ h1h hden]
  simp only [div_mul_eq_mul_div, div_div]
  congr 3; ring

/-- Uncharged (`q = 0`) specialization of the substituted first law (Sec. 3.2, Eq. `l2`) on the
regular domain where `P(r_+^2 + a^2) - Q ≠ 0`, `1 + h ≠ 0`, and `g_{\phi\phi} ≠ 0`. -/
theorem firstLaw_substitution_charge_zero {M a α ε rp θ dA dJ dq : ℝ}
    (hs : Real.sin θ ≠ 0) (hρ : rhoSq a rp θ ≠ 0) (hΩ : conformalFactor α rp θ ≠ 0)
    (hPQ : polarMetricPoly M a 0 α θ * (rp ^ 2 + a ^ 2) - radialMetricPoly M a 0 α rp ≠ 0)
    (h1h : 1 + deformFn M a ε rp θ ≠ 0)
    (hden : polarMetricPoly M a 0 α θ * (rp ^ 2 + a ^ 2) ^ 2 -
      radialMetricPoly M a 0 α rp * a ^ 2 * Real.sin θ ^ 2 *
        (1 + deformFn M a ε rp θ) ≠ 0) :
    surfaceGravity M a 0 α ε rp θ / (8 * Real.pi) * dA +
        angularVelocity M a 0 α ε rp θ * dJ +
        electrostaticPotential M a 0 α ε rp θ * dq =
      conformalFactor α rp θ ^ 2 /
          (16 * Real.pi * (1 + deformFn M a ε rp θ) * rhoSq a rp θ) *
          ((1 - α ^ 2 * rp ^ 2) * (2 * rp - 2 * M) -
            2 * α ^ 2 * rp * (a ^ 2 + rp ^ 2 - 2 * M * rp) +
            a ^ 2 * ε * M ^ 3 * Real.sin θ ^ 2 *
              (1 / (rp ^ 2 + a ^ 2 * Real.cos θ ^ 2) ^ 2 -
                4 * rp ^ 2 / (rp ^ 2 + a ^ 2 * Real.cos θ ^ 2) ^ 3)) * dA +
        a * (polarMetricPoly M a 0 α θ * (rp ^ 2 + a ^ 2) - radialMetricPoly M a 0 α rp) *
            (1 + deformFn M a ε rp θ) * dJ /
          (polarMetricPoly M a 0 α θ * (rp ^ 2 + a ^ 2) ^ 2 -
            radialMetricPoly M a 0 α rp * a ^ 2 * Real.sin θ ^ 2 *
              (1 + deformFn M a ε rp θ)) := by
  have hA_ne : horizonAreaExpr M a 0 α ε rp θ ≠ 0 := by
    rw [horizonAreaExpr_def]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_pos.ne') hden)
      (mul_ne_zero hPQ h1h)
  have hpot : electrostaticPotential M a 0 α ε rp θ = 0 := by
    rw [electrostaticPotential_def, div_eq_iff hA_ne]
    ring
  rw [surfaceGravity_eq, angularVelocity_eq hs hρ hΩ hden, hpot, zero_mul, add_zero]
  simp only [div_mul_eq_mul_div, div_div]
  congr 2 <;> ring

end Papers.arxiv_2106_02095
