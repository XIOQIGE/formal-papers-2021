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

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.RCLike.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Motivation and Simple Compactification for the 1D Helmholtz Equation

Formalization of Sections 1 and 2 of Anıl Zenginoğlu, *A Null Infinity Layer for Wave Scattering*
(`arXiv:2111.14217`, `helmholtz.tex`, lines 67–169).

## Main declarations

* `helmholtz1DOp`, `sommerfeld1DOp`, `outgoingPlaneWave1D`, `helmholtz1DOp_outgoingPlaneWave1D`,
  `sommerfeld1DOp_outgoingPlaneWave1D`, `tendsto_sommerfeld1DOp_outgoingPlaneWave1D`,
  `norm_outgoingPlaneWave1D`.
* `bijOn_tan_Ico_Ici`, `invOn_arctan_tan_Ico`, `contDiffOn_tan_Ico`,
  `spatialCompactification_tan`, `compactHelmholtz1DOp`, `compactHelmholtz1DOp_comp_tan`,
  `helmholtz1DOp_tan_eq_zero_iff`.
* `simpleHeight`, `simpleRescale`, `transformedHelmholtz1DOp`,
  `compactHelmholtz1DOp_simpleRescale`, `compactHelmholtz1DOp_simpleRescale_eq_zero_iff`,
  `outgoingPlaneWave1D_tan_eq_simpleRescale`, `transformedHelmholtz1DOp_outgoingPlaneWave1D`,
  `transformedHelmholtz1DOp_at_pi_div_two`, `transformedHelmholtz1DOp_at_pi_div_two_eq_zero_iff`.
* `timeHarmonicAnsatz`, `hyperboloidalTime`, `compactTimeAnsatz`, `waveOp_timeHarmonicAnsatz`,
  `waveOp_timeHarmonicAnsatz_eq_zero_iff`, `deriv_comp_hyperboloidalTime`,
  `compactTimeAnsatz_eq_timeHarmonicAnsatz`, `compactTimeAnsatz_const_eq`,
  `compactTimeAnsatz_simpleHeight`, `hyperboloidalTime_simpleHeight_sub`.
* `helmholtz1DOp_cexp_mode`, `sommerfeld1DOp_cexp_mode`, `compactDispersionPoly`,
  `compactHelmholtz1DOp_cexp_mode`, `compactDispersionRoot`,
  `compactDispersionRoot_eq_real_sqrt`, `compactDispersionPoly_root`,
  `compactDispersionPoly_eq_zero_iff`, `tendsto_norm_compactDispersionRoot_atTop`,
  `erratum_divergent_dispersion_counterexample`, `transformedDispersionPoly`,
  `transformedHelmholtz1DOp_cexp_mode`, `transformedIncomingRoot`,
  `transformedDispersionPoly_eq_zero_iff`, `norm_transformedIncomingRoot_gt`,
  `tendsto_norm_transformedIncomingRoot_atTop`,
  `norm_compactDispersionRoot_lt_transformedIncomingRoot`,
  `erratum_incoming_dispersion_counterexample`.

## Source correspondence

`helmholtz.tex`, lines 67–169: Section 1 (lines 67–106),
Section 2 (lines 108–131: `(eq:Helmholtz1d)`, `(eq:sommerfeld1d)`, `(eq:space_compact1d)`,
`(eq:simple)`, `(eq:trafo1d)`, `(eq:transformed)`), Subsection 2.1 (lines 133–151: `(eq:ansatz)`,
`(eq:tau)`, `(eq:time_chars)`), Subsection 2.2 (lines 152–168: `(eq:divergent_dispersion)`,
`(eq:incoming)`).

## Formalization Notes

Two discrepancies in Subsection 2.2 of `arXiv:2111.14217` (`helmholtz.tex`) at $k = 1$,
$\rho = \pi / 4$:
1. `(eq:divergent_dispersion)` (line 158) prints $\mp i \tan \rho$; both true roots carry
   $-i \tan \rho$ (`compactDispersionRoot`), refuted in
   `erratum_divergent_dispersion_counterexample`.
2. `(eq:incoming)` (line 165) prints an extra factor of $2$ in $2 i \sin(2 \rho)$; the true
   root is `transformedIncomingRoot`, refuted in `erratum_incoming_dispersion_counterexample`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2111_14217

open Complex Real Set Filter

private lemma cos_ne_zero_of_mem_Ico {ρ : ℝ} (hρ : ρ ∈ Ico (0 : ℝ) (π / 2)) : Real.cos ρ ≠ 0 :=
  (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hρ.1], hρ.2⟩).ne'

private lemma ofReal_sin_two_mul (ρ : ℝ) :
    (Real.sin (2 * ρ) : ℂ) = 2 * (Real.sin ρ : ℂ) * (Real.cos ρ : ℂ) := by
  exact_mod_cast Real.sin_two_mul ρ

private lemma ofReal_cos_sq_eq (ρ : ℝ) :
    (Real.cos ρ : ℂ) ^ 2 = 1 - (Real.sin ρ : ℂ) ^ 2 := by
  have hsc : (Real.sin ρ : ℂ) ^ 2 + (Real.cos ρ : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.sin_sq_add_cos_sq ρ
  linear_combination hsc

private lemma cos_pi_div_four_sq : Real.cos (π / 4) ^ 2 = (1 : ℝ) / 2 := by
  rw [Real.cos_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]; norm_num

private lemma hasDerivAt_cexp_I_mul (ξ : ℂ) (r : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Complex.exp (Complex.I * ξ * (s : ℂ)))
      (Complex.I * ξ * Complex.exp (Complex.I * ξ * (r : ℂ))) r := by
  have hcomp : HasDerivAt (fun z : ℂ ↦ Complex.exp (Complex.I * ξ * z))
      (Complex.exp (Complex.I * ξ * (r : ℂ)) * (Complex.I * ξ)) (r : ℂ) :=
    (Complex.hasDerivAt_exp (Complex.I * ξ * (r : ℂ))).comp (r : ℂ)
      (hasDerivAt_const_mul (Complex.I * ξ))
  simpa only [mul_comm (Complex.exp _)] using! hcomp.comp_ofReal

private lemma deriv_cexp_I_mul (ξ : ℂ) :
    deriv (fun s : ℝ ↦ Complex.exp (Complex.I * ξ * (s : ℂ))) =
      fun s : ℝ ↦ Complex.I * ξ * Complex.exp (Complex.I * ξ * (s : ℂ)) :=
  funext fun r ↦ (hasDerivAt_cexp_I_mul ξ r).deriv

private lemma hasDerivAt_cos_sq_ofReal (ρ : ℝ) :
    HasDerivAt (fun s : ℝ ↦ ((Real.cos s) ^ 2 : ℂ))
      (-(2 : ℂ) * (Real.cos ρ : ℂ) * (Real.sin ρ : ℂ)) ρ := by
  have hreal : HasDerivAt (fun s : ℝ ↦ Real.cos s ^ 2) (-2 * Real.cos ρ * Real.sin ρ) ρ := by
    convert (Real.hasDerivAt_cos ρ).fun_pow 2 using 1; ring
  simpa only [Complex.ofReal_pow, Complex.ofReal_mul, Complex.ofReal_neg,
    Complex.ofReal_ofNat] using hreal.ofReal_comp

private lemma deriv_cos_sq_mul_cexp (ξ : ℂ) (ρ : ℝ) :
    deriv (fun s : ℝ ↦ ((Real.cos s) ^ 2 : ℂ) *
        deriv (fun t : ℝ ↦ Complex.exp (Complex.I * ξ * (t : ℂ))) s) ρ =
      (-(2 : ℂ) * (Real.cos ρ : ℂ) * (Real.sin ρ : ℂ)) *
          (Complex.I * ξ * Complex.exp (Complex.I * ξ * (ρ : ℂ))) +
        ((Real.cos ρ) ^ 2 : ℂ) *
          (Complex.I * ξ * (Complex.I * ξ * Complex.exp (Complex.I * ξ * (ρ : ℂ)))) := by
  rw [deriv_cexp_I_mul ξ]
  exact ((hasDerivAt_cos_sq_ofReal ρ).fun_mul
    ((hasDerivAt_cexp_I_mul ξ ρ).const_mul (Complex.I * ξ))).deriv

private lemma complex_sq_sqrt (z : ℂ) : Complex.sqrt z ^ 2 = z := by
  by_cases hz : z = 0
  · simp [hz]
  · rw [Complex.sqrt, sq, ← Complex.cpow_add _ _ hz]; norm_num

/-! ### 1. 1D Helmholtz equation and Sommerfeld radiation problem -/

/-- One-dimensional Helmholtz differential operator $d_r^2 U + k^2 U$. -/
def helmholtz1DOp (k : ℝ) (U : ℝ → ℂ) (r : ℝ) : ℂ := deriv (deriv U) r + (k : ℂ) ^ 2 * U r

theorem helmholtz1DOp_def (k : ℝ) (U : ℝ → ℂ) (r : ℝ) :
    helmholtz1DOp k U r = deriv (deriv U) r + (k : ℂ) ^ 2 * U r := rfl

/-- One-dimensional outgoing Sommerfeld radiation operator $d_r U - i k U$. -/
def sommerfeld1DOp (k : ℝ) (U : ℝ → ℂ) (r : ℝ) : ℂ := deriv U r - Complex.I * (k : ℂ) * U r

theorem sommerfeld1DOp_def (k : ℝ) (U : ℝ → ℂ) (r : ℝ) :
    sommerfeld1DOp k U r = deriv U r - Complex.I * (k : ℂ) * U r := rfl

/-- One-dimensional outgoing plane wave $U(r) = e^{i k r}$. -/
def outgoingPlaneWave1D (k : ℝ) (r : ℝ) : ℂ := Complex.exp (Complex.I * (k : ℂ) * (r : ℂ))

theorem outgoingPlaneWave1D_def (k r : ℝ) :
    outgoingPlaneWave1D k r = Complex.exp (Complex.I * (k : ℂ) * (r : ℂ)) := rfl

private lemma helmholtz1DOp_cexp_aux (k r : ℝ) (ξ : ℂ) :
    helmholtz1DOp k (fun s : ℝ ↦ Complex.exp (Complex.I * ξ * (s : ℂ))) r =
      ((k : ℂ) ^ 2 - ξ ^ 2) * Complex.exp (Complex.I * ξ * (r : ℂ)) := by
  rw [helmholtz1DOp_def, deriv_cexp_I_mul ξ, deriv_const_mul_field,
    (hasDerivAt_cexp_I_mul ξ r).deriv]
  ring_nf; simp only [Complex.I_sq]; ring

/-- The outgoing plane wave $r \mapsto e^{i k r}$ solves the 1D Helmholtz equation everywhere. -/
@[simp]
theorem helmholtz1DOp_outgoingPlaneWave1D (k r : ℝ) :
    helmholtz1DOp k (outgoingPlaneWave1D k) r = 0 := by
  change helmholtz1DOp k (fun s : ℝ ↦ Complex.exp (Complex.I * (k : ℂ) * (s : ℂ))) r = 0
  rw [helmholtz1DOp_cexp_aux]; ring

/-- The outgoing plane wave $r \mapsto e^{i k r}$ annihilates the Sommerfeld operator. -/
@[simp]
theorem sommerfeld1DOp_outgoingPlaneWave1D (k r : ℝ) :
    sommerfeld1DOp k (outgoingPlaneWave1D k) r = 0 := by
  change deriv (fun s : ℝ ↦ Complex.exp (Complex.I * (k : ℂ) * (s : ℂ))) r -
    Complex.I * (k : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (r : ℂ)) = 0
  rw [(hasDerivAt_cexp_I_mul (k : ℂ) r).deriv]; ring

/-- The Sommerfeld residual of the outgoing plane wave tends to $0$ as $r \to \infty$. -/
theorem tendsto_sommerfeld1DOp_outgoingPlaneWave1D (k : ℝ) :
    Tendsto (sommerfeld1DOp k (outgoingPlaneWave1D k)) atTop (nhds 0) := by
  rw [show sommerfeld1DOp k (outgoingPlaneWave1D k) = fun _ ↦ 0 from
    funext (sommerfeld1DOp_outgoingPlaneWave1D k)]
  exact tendsto_const_nhds

/-- The outgoing plane wave has unit modulus everywhere on $\mathbb{R}$. -/
@[simp]
theorem norm_outgoingPlaneWave1D (k r : ℝ) : ‖outgoingPlaneWave1D k r‖ = 1 := by
  rw [outgoingPlaneWave1D_def, show Complex.I * (k : ℂ) * (r : ℂ) = ((k * r : ℝ) : ℂ) * Complex.I
    from by rw [Complex.ofReal_mul]; ring]
  exact Complex.norm_exp_ofReal_mul_I (k * r)

/-! ### 2. Spatial compactification `r = tan ρ` -/

/-- `Real.tan` maps $[0, \pi / 2)$ bijectively onto $[0, \infty)$. -/
theorem bijOn_tan_Ico_Ici : BijOn Real.tan (Ico (0 : ℝ) (π / 2)) (Ici (0 : ℝ)) := by
  have hsub : Ico (0 : ℝ) (π / 2) ⊆ Ioo (-(π / 2)) (π / 2) :=
    fun ρ hρ ↦ ⟨by linarith [Real.pi_pos, hρ.1], hρ.2⟩
  exact ⟨fun _ hρ ↦ Real.tan_nonneg_of_nonneg_of_le_pi_div_two hρ.1 hρ.2.le,
    Real.injOn_tan.mono hsub, fun r hr ↦ ⟨Real.arctan r,
      ⟨Real.arctan_nonneg.mpr hr, Real.arctan_lt_pi_div_two r⟩, Real.tan_arctan r⟩⟩

/-- `Real.arctan` and `Real.tan` are mutual inverses between $[0, \pi / 2)$ and $[0, \infty)$. -/
theorem invOn_arctan_tan_Ico : InvOn Real.arctan Real.tan (Ico (0 : ℝ) (π / 2)) (Ici (0 : ℝ)) :=
  ⟨fun _ hρ ↦ Real.arctan_tan (by linarith [Real.pi_pos, hρ.1]) hρ.2, fun r _ ↦ Real.tan_arctan r⟩

/-- `Real.tan` is $C^\infty$ on the half-open compactified interval $[0, \pi / 2)$. -/
theorem contDiffOn_tan_Ico : ContDiffOn ℝ ⊤ Real.tan (Ico (0 : ℝ) (π / 2)) := fun _ hρ ↦
  (Real.contDiffAt_tan.mpr (cos_ne_zero_of_mem_Ico hρ)).contDiffWithinAt

/-- Combined properties of $r = \tan \rho$: bijection onto $[0, \infty)$, smooth inverse
`Real.arctan`, $C^\infty$ regularity on $[0, \pi / 2)$, and blowup as $\rho \to (\pi / 2)^-$. -/
theorem spatialCompactification_tan :
    BijOn Real.tan (Ico (0 : ℝ) (π / 2)) (Ici (0 : ℝ)) ∧
      InvOn Real.arctan Real.tan (Ico (0 : ℝ) (π / 2)) (Ici (0 : ℝ)) ∧
      ContDiffOn ℝ ⊤ Real.tan (Ico (0 : ℝ) (π / 2)) ∧ ContDiff ℝ ⊤ Real.arctan ∧
      Tendsto Real.tan (nhdsWithin (π / 2) (Iio (π / 2))) atTop :=
  ⟨bijOn_tan_Ico_Ici, invOn_arctan_tan_Ico, contDiffOn_tan_Ico, Real.contDiff_arctan,
    Real.tendsto_tan_pi_div_two⟩

/-- Spatially compactified 1D Helmholtz operator
$d_\rho(\cos^2 \rho \, d_\rho U) + \frac{k^2}{\cos^2 \rho} U$. -/
def compactHelmholtz1DOp (k : ℝ) (Uρ : ℝ → ℂ) (ρ : ℝ) : ℂ :=
  deriv (fun s ↦ ((Real.cos s) ^ 2 : ℂ) * deriv Uρ s) ρ +
    ((k : ℂ) ^ 2 / ((Real.cos ρ) ^ 2 : ℂ)) * Uρ ρ

theorem compactHelmholtz1DOp_def (k : ℝ) (Uρ : ℝ → ℂ) (ρ : ℝ) :
    compactHelmholtz1DOp k Uρ ρ = deriv (fun s ↦ ((Real.cos s) ^ 2 : ℂ) * deriv Uρ s) ρ +
      ((k : ℂ) ^ 2 / ((Real.cos ρ) ^ 2 : ℂ)) * Uρ ρ := rfl

/-- Pullback of `helmholtz1DOp` under $r = \tan \rho$ satisfies
`compactHelmholtz1DOp k (fun s ↦ U (tan s)) ρ = (cos ρ)⁻² * helmholtz1DOp k U (tan ρ)`. -/
theorem compactHelmholtz1DOp_comp_tan {k : ℝ} {U : ℝ → ℂ} {ρ : ℝ}
    (hρ : ρ ∈ Ico (0 : ℝ) (π / 2)) (hU : ContDiffAt ℝ 2 U (Real.tan ρ)) :
    compactHelmholtz1DOp k (fun s ↦ U (Real.tan s)) ρ =
      (1 / ((Real.cos ρ) ^ 2 : ℂ)) * helmholtz1DOp k U (Real.tan ρ) := by
  have hcosρ : Real.cos ρ ≠ 0 := cos_ne_zero_of_mem_Ico hρ
  have hev : (fun s ↦ ((Real.cos s) ^ 2 : ℂ) * deriv (fun t ↦ U (Real.tan t)) s) =ᶠ[nhds ρ]
      (fun s ↦ deriv U (Real.tan s)) := by
    filter_upwards [Real.continuous_cos.continuousAt.eventually_ne hcosρ,
      (Real.continuousAt_tan.mpr hcosρ).eventually (hU.eventually (by simp))] with s hs hUs
    have hcomp : HasDerivAt (fun t ↦ U (Real.tan t))
        (((1 / Real.cos s ^ 2 : ℝ) : ℂ) * deriv U (Real.tan s)) s := by
      convert! (hUs.differentiableAt (by simp)).hasDerivAt.scomp s (Real.hasDerivAt_tan hs) using 1
    have hcos_c : (Real.cos s : ℂ) ≠ 0 := by exact_mod_cast hs
    rw [hcomp.deriv, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_pow]
    field_simp [hcos_c]
  have hdiff_dU : DifferentiableAt ℝ (deriv U) (Real.tan ρ) :=
    (hU.derivWithin (m := 1) (n := 2) (by norm_num)).differentiableAt (by simp)
  have hderiv_comp : deriv (fun s ↦ deriv U (Real.tan s)) ρ =
      ((1 / Real.cos ρ ^ 2 : ℝ) : ℂ) * deriv (deriv U) (Real.tan ρ) := by
    have hcomp : HasDerivAt (fun s ↦ deriv U (Real.tan s))
        (((1 / Real.cos ρ ^ 2 : ℝ) : ℂ) * deriv (deriv U) (Real.tan ρ)) ρ := by
      convert! hdiff_dU.hasDerivAt.scomp ρ (Real.hasDerivAt_tan hcosρ) using 1
    exact hcomp.deriv
  rw [compactHelmholtz1DOp_def, hev.deriv_eq, hderiv_comp, helmholtz1DOp_def,
    Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_pow]; ring

/-- Equivalence of the 1D Helmholtz equation and its $\tan \rho$ compactification on
$[0, \pi / 2)$. -/
theorem helmholtz1DOp_tan_eq_zero_iff {k : ℝ} {U : ℝ → ℂ} {ρ : ℝ}
    (hρ : ρ ∈ Ico (0 : ℝ) (π / 2)) (hU : ContDiffAt ℝ 2 U (Real.tan ρ)) :
    helmholtz1DOp k U (Real.tan ρ) = 0 ↔
      compactHelmholtz1DOp k (fun s ↦ U (Real.tan s)) ρ = 0 := by
  have hcos_c : ((Real.cos ρ) ^ 2 : ℂ) ≠ 0 := by
    exact_mod_cast pow_ne_zero 2 (cos_ne_zero_of_mem_Ico hρ)
  rw [compactHelmholtz1DOp_comp_tan hρ hU, mul_eq_zero, or_iff_right (one_div_ne_zero hcos_c)]

/-! ### 3. Phase rescaling and behavioral boundary condition -/

/-- Height function $h(\rho) = \tan \rho - \rho$ for the 1D simple example. -/
def simpleHeight (ρ : ℝ) : ℝ := Real.tan ρ - ρ

theorem simpleHeight_def (ρ : ℝ) : simpleHeight ρ = Real.tan ρ - ρ := rfl

/-- Phase rescaling $U(\rho) = e^{i k (\tan \rho - \rho)} u(\rho)$. -/
def simpleRescale (k : ℝ) (u : ℝ → ℂ) (ρ : ℝ) : ℂ :=
  Complex.exp (Complex.I * (k : ℂ) * (simpleHeight ρ : ℂ)) * u ρ

theorem simpleRescale_def (k : ℝ) (u : ℝ → ℂ) (ρ : ℝ) :
    simpleRescale k u ρ = Complex.exp (Complex.I * (k : ℂ) * (simpleHeight ρ : ℂ)) * u ρ := rfl

/-- Transformed regular 1D Helmholtz operator on $[0, \pi / 2]$. -/
def transformedHelmholtz1DOp (k : ℝ) (u : ℝ → ℂ) (ρ : ℝ) : ℂ :=
  deriv (fun s ↦ ((Real.cos s) ^ 2 : ℂ) * deriv u s) ρ +
    2 * Complex.I * (k : ℂ) * ((Real.sin ρ) ^ 2 : ℂ) * deriv u ρ +
    ((k : ℂ) ^ 2 * (1 + ((Real.sin ρ) ^ 2 : ℂ)) + Complex.I * (k : ℂ) * (Real.sin (2 * ρ) : ℂ)) *
      u ρ

theorem transformedHelmholtz1DOp_def (k : ℝ) (u : ℝ → ℂ) (ρ : ℝ) :
    transformedHelmholtz1DOp k u ρ = deriv (fun s ↦ ((Real.cos s) ^ 2 : ℂ) * deriv u s) ρ +
      2 * Complex.I * (k : ℂ) * ((Real.sin ρ) ^ 2 : ℂ) * deriv u ρ +
      ((k : ℂ) ^ 2 * (1 + ((Real.sin ρ) ^ 2 : ℂ)) +
        Complex.I * (k : ℂ) * (Real.sin (2 * ρ) : ℂ)) * u ρ := rfl

private lemma hasDerivAt_simplePhase {k s : ℝ} (hs : Real.cos s ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ Complex.exp (Complex.I * (k : ℂ) * (simpleHeight t : ℂ)))
      (Complex.I * (k : ℂ) * (((Real.sin s) ^ 2 / (Real.cos s) ^ 2 : ℝ) : ℂ) *
        Complex.exp (Complex.I * (k : ℂ) * (simpleHeight s : ℂ))) s := by
  have hderiv : Real.sin s ^ 2 / Real.cos s ^ 2 = 1 / Real.cos s ^ 2 - 1 := by
    field_simp [hs]; linarith [Real.sin_sq_add_cos_sq s]
  have hh : HasDerivAt simpleHeight (Real.sin s ^ 2 / Real.cos s ^ 2) s := by
    rw [hderiv]; exact (Real.hasDerivAt_tan hs).fun_sub (hasDerivAt_id s)
  simpa only [mul_comm (Complex.exp _), mul_assoc] using!
    (hh.ofReal_comp.const_mul (Complex.I * (k : ℂ))).cexp

/-- Exact conjugation identity relating `compactHelmholtz1DOp` and `transformedHelmholtz1DOp`
under `simpleRescale` for $C^2$ functions on $[0, \pi / 2)$. -/
theorem compactHelmholtz1DOp_simpleRescale {k : ℝ} {u : ℝ → ℂ} {ρ : ℝ}
    (hρ : ρ ∈ Ico (0 : ℝ) (π / 2)) (hu : ContDiffAt ℝ 2 u ρ) :
    compactHelmholtz1DOp k (simpleRescale k u) ρ =
      Complex.exp (Complex.I * (k : ℂ) * (simpleHeight ρ : ℂ)) *
        transformedHelmholtz1DOp k u ρ := by
  have hcosρ : Real.cos ρ ≠ 0 := cos_ne_zero_of_mem_Ico hρ
  set E : ℝ → ℂ := fun s ↦ Complex.exp (Complex.I * (k : ℂ) * (simpleHeight s : ℂ))
  have hev : (fun s ↦ ((Real.cos s) ^ 2 : ℂ) * deriv (simpleRescale k u) s) =ᶠ[nhds ρ]
      (fun s ↦ E s * (((Real.cos s) ^ 2 : ℂ) * deriv u s +
        Complex.I * (k : ℂ) * ((Real.sin s) ^ 2 : ℂ) * u s)) := by
    filter_upwards [Real.continuous_cos.continuousAt.eventually_ne hcosρ,
      hu.eventually (by simp)] with s hs hus
    have hprod : HasDerivAt (simpleRescale k u)
        (Complex.I * (k : ℂ) * (((Real.sin s) ^ 2 / (Real.cos s) ^ 2 : ℝ) : ℂ) * E s * u s +
          E s * deriv u s) s := by
      convert! (hasDerivAt_simplePhase (k := k) hs).fun_mul
        (hus.differentiableAt (by simp)).hasDerivAt using 1
    have hcos_c : (Real.cos s : ℂ) ≠ 0 := by exact_mod_cast hs
    rw [hprod.deriv, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_pow]
    field_simp [hcos_c]; ring
  have hdiffu : DifferentiableAt ℝ u ρ := hu.differentiableAt (by simp)
  have hdiff_du : DifferentiableAt ℝ (deriv u) ρ :=
    (hu.derivWithin (m := 1) (n := 2) (by norm_num)).differentiableAt (by simp)
  have hsin_sq_d : HasDerivAt (fun s : ℝ ↦ ((Real.sin s) ^ 2 : ℂ))
      ((2 : ℂ) * (Real.sin ρ : ℂ) * (Real.cos ρ : ℂ)) ρ := by
    have hsq : HasDerivAt (fun s : ℝ ↦ Real.sin s ^ 2) (2 * Real.sin ρ * Real.cos ρ) ρ := by
      convert (Real.hasDerivAt_sin ρ).fun_pow 2 using 1; ring
    simpa only [Complex.ofReal_pow, Complex.ofReal_mul, Complex.ofReal_ofNat] using hsq.ofReal_comp
  have hterm1 := ((hasDerivAt_cos_sq_ofReal ρ).fun_mul hdiff_du.hasDerivAt).differentiableAt
  have hterm2 : HasDerivAt (fun s ↦ Complex.I * (k : ℂ) * ((Real.sin s) ^ 2 : ℂ) * u s)
      (Complex.I * (k : ℂ) * ((2 : ℂ) * (Real.sin ρ : ℂ) * (Real.cos ρ : ℂ)) * u ρ +
        Complex.I * (k : ℂ) * ((Real.sin ρ) ^ 2 : ℂ) * deriv u ρ) ρ := by
    convert! (hsin_sq_d.const_mul (Complex.I * (k : ℂ))).fun_mul hdiffu.hasDerivAt using 1
  have houter := (hasDerivAt_simplePhase (k := k) hcosρ).fun_mul
    (hterm1.hasDerivAt.fun_add hterm2)
  have hcos_c : (Real.cos ρ : ℂ) ≠ 0 := by exact_mod_cast hcosρ
  rw [compactHelmholtz1DOp_def, hev.deriv_eq, houter.deriv, simpleRescale_def,
    transformedHelmholtz1DOp_def, ofReal_sin_two_mul, Complex.ofReal_div, Complex.ofReal_pow,
    Complex.ofReal_pow]
  field_simp [hcos_c]; rw [ofReal_cos_sq_eq]; ring_nf; simp only [Complex.I_sq]; ring

/-- Equivalence of `compactHelmholtz1DOp` on `simpleRescale k u` and `transformedHelmholtz1DOp`
on `u` across $[0, \pi / 2)$. -/
theorem compactHelmholtz1DOp_simpleRescale_eq_zero_iff {k : ℝ} {u : ℝ → ℂ} {ρ : ℝ}
    (hρ : ρ ∈ Ico (0 : ℝ) (π / 2)) (hu : ContDiffAt ℝ 2 u ρ) :
    compactHelmholtz1DOp k (simpleRescale k u) ρ = 0 ↔ transformedHelmholtz1DOp k u ρ = 0 := by
  rw [compactHelmholtz1DOp_simpleRescale hρ hu, mul_eq_zero]; simp [Complex.exp_ne_zero]

/-- Under `simpleRescale`, the plane wave $e^{i k \tan \rho}$ transforms to $e^{i k \rho}$. -/
theorem outgoingPlaneWave1D_tan_eq_simpleRescale (k ρ : ℝ) :
    outgoingPlaneWave1D k (Real.tan ρ) = simpleRescale k (outgoingPlaneWave1D k) ρ := by
  rw [outgoingPlaneWave1D_def, simpleRescale_def, outgoingPlaneWave1D_def, simpleHeight_def,
    ← Complex.exp_add, Complex.ofReal_sub]
  congr 1; ring

/-- The rescaled outgoing plane wave $u(\rho) = e^{i k \rho}$ solves `transformedHelmholtz1DOp`
globally on $\mathbb{R}$, including across $\rho = \pi / 2$. -/
@[simp]
theorem transformedHelmholtz1DOp_outgoingPlaneWave1D (k ρ : ℝ) :
    transformedHelmholtz1DOp k (outgoingPlaneWave1D k) ρ = 0 := by
  change transformedHelmholtz1DOp k (fun s : ℝ ↦ Complex.exp (Complex.I * (k : ℂ) * (s : ℂ))) ρ = 0
  rw [transformedHelmholtz1DOp_def, deriv_cos_sq_mul_cexp, (hasDerivAt_cexp_I_mul (k : ℂ) ρ).deriv,
    ofReal_sin_two_mul, ofReal_cos_sq_eq]
  ring_nf; simp only [Complex.I_sq]; ring

/-- Evaluating `transformedHelmholtz1DOp` at $\rho = \pi / 2$ yields the Sommerfeld condition as a
behavioral boundary condition. -/
theorem transformedHelmholtz1DOp_at_pi_div_two {k : ℝ} {u : ℝ → ℂ}
    (hu : ContDiffAt ℝ 2 u (π / 2)) :
    transformedHelmholtz1DOp k u (π / 2) =
      2 * Complex.I * (k : ℂ) * (deriv u (π / 2) - Complex.I * (k : ℂ) * u (π / 2)) := by
  have hdiff_du : DifferentiableAt ℝ (deriv u) (π / 2) :=
    (hu.derivWithin (m := 1) (n := 2) (by norm_num)).differentiableAt (by simp)
  have hprod := (hasDerivAt_cos_sq_ofReal (π / 2)).fun_mul hdiff_du.hasDerivAt
  have hsin2 : Real.sin (2 * (π / 2)) = 0 := by
    rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0), Real.sin_pi]
  rw [transformedHelmholtz1DOp_def, hprod.deriv]
  simp only [Real.cos_pi_div_two, Real.sin_pi_div_two, hsin2, Complex.ofReal_zero,
    Complex.ofReal_one]
  ring_nf; simp only [Complex.I_sq]; ring

/-- For $k \ne 0$, vanishing of `transformedHelmholtz1DOp k u (π / 2)` is equivalent to the
outgoing Sommerfeld condition at $\rho = \pi / 2$. -/
theorem transformedHelmholtz1DOp_at_pi_div_two_eq_zero_iff {k : ℝ} (hk : k ≠ 0) {u : ℝ → ℂ}
    (hu : ContDiffAt ℝ 2 u (π / 2)) :
    transformedHelmholtz1DOp k u (π / 2) = 0 ↔
      deriv u (π / 2) - Complex.I * (k : ℂ) * u (π / 2) = 0 := by
  have hk_c : 2 * Complex.I * (k : ℂ) ≠ 0 := by simp [Complex.I_ne_zero, hk]
  rw [transformedHelmholtz1DOp_at_pi_div_two hu, mul_eq_zero]; simp [hk_c]

/-! ### 4. Relation to time transformations (Subsection 2.1) -/

/-- Time-harmonic wave ansatz $V(r, t) = e^{-i k t} U(r)$. -/
def timeHarmonicAnsatz (k : ℝ) (U : ℝ → ℂ) (r t : ℝ) : ℂ :=
  Complex.exp (-Complex.I * (k : ℂ) * (t : ℂ)) * U r

theorem timeHarmonicAnsatz_def (k : ℝ) (U : ℝ → ℂ) (r t : ℝ) :
    timeHarmonicAnsatz k U r t = Complex.exp (-Complex.I * (k : ℂ) * (t : ℂ)) * U r := rfl

/-- Hyperboloidal / compactified time coordinate $\tau = t - h(\rho)$. -/
def hyperboloidalTime (h : ℝ → ℝ) (t ρ : ℝ) : ℝ := t - h ρ

theorem hyperboloidalTime_def (h : ℝ → ℝ) (t ρ : ℝ) : hyperboloidalTime h t ρ = t - h ρ := rfl

/-- Time-harmonic ansatz in compactified time $\tau = t - h(\rho)$. -/
def compactTimeAnsatz (k : ℝ) (h : ℝ → ℝ) (u : ℝ → ℂ) (ρ t : ℝ) : ℂ :=
  Complex.exp (-Complex.I * (k : ℂ) * (hyperboloidalTime h t ρ : ℂ)) * u ρ

theorem compactTimeAnsatz_def (k : ℝ) (h : ℝ → ℝ) (u : ℝ → ℂ) (ρ t : ℝ) :
    compactTimeAnsatz k h u ρ t =
      Complex.exp (-Complex.I * (k : ℂ) * (hyperboloidalTime h t ρ : ℂ)) * u ρ := rfl

/-- On $V(r, t) = e^{-i k t} U(r)$, the 1D wave operator reduces to
$e^{-i k t} (d_r^2 U + k^2 U)$. -/
theorem waveOp_timeHarmonicAnsatz (k : ℝ) (U : ℝ → ℂ) (r t : ℝ) :
    -deriv (fun s : ℝ ↦ deriv (fun s' : ℝ ↦ timeHarmonicAnsatz k U r s') s) t +
        deriv (fun x : ℝ ↦ deriv (fun x' : ℝ ↦ timeHarmonicAnsatz k U x' t) x) r =
      Complex.exp (-Complex.I * (k : ℂ) * (t : ℂ)) * helmholtz1DOp k U r := by
  have hmul : (fun s' : ℝ ↦ timeHarmonicAnsatz k U r s') =
      fun s' : ℝ ↦ Complex.exp (Complex.I * (-(k : ℂ)) * (s' : ℂ)) * U r := by
    funext s'; rw [timeHarmonicAnsatz_def]; congr 2; ring
  have ht1 : (fun s : ℝ ↦ deriv (fun s' : ℝ ↦ timeHarmonicAnsatz k U r s') s) =
      fun s : ℝ ↦ (-Complex.I * (k : ℂ) * U r) *
        Complex.exp (Complex.I * (-(k : ℂ)) * (s : ℂ)) := by
    funext s; rw [hmul, deriv_mul_const_field, (hasDerivAt_cexp_I_mul (-(k : ℂ)) s).deriv]; ring
  have hexp : Complex.exp (Complex.I * (-(k : ℂ)) * (t : ℂ)) =
      Complex.exp (-Complex.I * (k : ℂ) * (t : ℂ)) := by congr 1; ring
  have ht2 : deriv (fun s : ℝ ↦ deriv (fun s' : ℝ ↦ timeHarmonicAnsatz k U r s') s) t =
      -(k : ℂ) ^ 2 * (Complex.exp (-Complex.I * (k : ℂ) * (t : ℂ)) * U r) := by
    rw [ht1, deriv_const_mul_field, (hasDerivAt_cexp_I_mul (-(k : ℂ)) t).deriv, hexp]
    ring_nf; simp only [Complex.I_sq]; ring
  have hr2 : deriv (fun x : ℝ ↦ deriv (fun x' : ℝ ↦ timeHarmonicAnsatz k U x' t) x) r =
      Complex.exp (-Complex.I * (k : ℂ) * (t : ℂ)) * deriv (deriv U) r := by
    simp_rw [timeHarmonicAnsatz_def, deriv_const_mul_field]
  rw [ht2, hr2, helmholtz1DOp_def]; ring

/-- The time-harmonic ansatz solves the 1D wave equation iff $U$ solves the 1D Helmholtz eq. -/
theorem waveOp_timeHarmonicAnsatz_eq_zero_iff (k : ℝ) (U : ℝ → ℂ) (r t : ℝ) :
    -deriv (fun s : ℝ ↦ deriv (fun s' : ℝ ↦ timeHarmonicAnsatz k U r s') s) t +
        deriv (fun x : ℝ ↦ deriv (fun x' : ℝ ↦ timeHarmonicAnsatz k U x' t) x) r = 0 ↔
      helmholtz1DOp k U r = 0 := by
  rw [waveOp_timeHarmonicAnsatz, mul_eq_zero]; simp [Complex.exp_ne_zero]

/-- Time-translation invariance $\partial_t (W(\rho, t - h(\rho))) = (\partial_\tau W)(\rho, \tau)$
for $\tau = t - h(\rho)$. -/
theorem deriv_comp_hyperboloidalTime (h : ℝ → ℝ) (W : ℝ → ℝ → ℂ) (ρ t : ℝ) :
    deriv (fun s : ℝ ↦ W ρ (hyperboloidalTime h s ρ)) t =
      deriv (W ρ) (hyperboloidalTime h t ρ) := by
  simp only [hyperboloidalTime_def, deriv_comp_sub_const]

/-- A time shift $\tau = t - h(\rho)$ induces the phase shift
$U(\rho) = e^{i k h(\rho)} u(\rho)$. -/
theorem compactTimeAnsatz_eq_timeHarmonicAnsatz (k : ℝ) (h : ℝ → ℝ) (u : ℝ → ℂ) (ρ t : ℝ) :
    compactTimeAnsatz k h u ρ t =
      timeHarmonicAnsatz k
        (fun s ↦ Complex.exp (Complex.I * (k : ℂ) * (h s : ℂ)) * u s) ρ t := by
  rw [compactTimeAnsatz_def, timeHarmonicAnsatz_def, hyperboloidalTime_def, ← mul_assoc,
    ← Complex.exp_add, Complex.ofReal_sub]
  congr 2; ring

/-- Constant height-function specialization of the time/frequency phase-shift correspondence. -/
theorem compactTimeAnsatz_const_eq (k h_val : ℝ) (u : ℝ → ℂ) (ρ t : ℝ) :
    compactTimeAnsatz k (fun _ ↦ h_val) u ρ t =
      timeHarmonicAnsatz k
        (fun _ ↦ Complex.exp (Complex.I * (k : ℂ) * (h_val : ℂ)) * u ρ) ρ t := by
  rw [compactTimeAnsatz_eq_timeHarmonicAnsatz, timeHarmonicAnsatz_def, timeHarmonicAnsatz_def]

/-- For `simpleHeight`, `compactTimeAnsatz` agrees with `timeHarmonicAnsatz` on `simpleRescale`. -/
theorem compactTimeAnsatz_simpleHeight (k : ℝ) (u : ℝ → ℂ) (ρ t : ℝ) :
    compactTimeAnsatz k simpleHeight u ρ t = timeHarmonicAnsatz k (simpleRescale k u) ρ t :=
  compactTimeAnsatz_eq_timeHarmonicAnsatz k simpleHeight u ρ t

/-- Outgoing characteristic invariance $\tau - \rho = t - \tan \rho$ for `simpleHeight`. -/
theorem hyperboloidalTime_simpleHeight_sub (t ρ : ℝ) :
    hyperboloidalTime simpleHeight t ρ - ρ = t - Real.tan ρ := by
  rw [hyperboloidalTime_def, simpleHeight_def]; ring

/-! ### 5. Dispersion relations and source discrepancies (Subsection 2.2) -/

/-- Standard Helmholtz action on a plane-wave mode $e^{i \xi r}$. -/
theorem helmholtz1DOp_cexp_mode (k r : ℝ) (ξ : ℂ) :
    helmholtz1DOp k (fun s : ℝ ↦ Complex.exp (Complex.I * ξ * (s : ℂ))) r =
      ((k : ℂ) ^ 2 - ξ ^ 2) * Complex.exp (Complex.I * ξ * (r : ℂ)) :=
  helmholtz1DOp_cexp_aux k r ξ

/-- Standard Sommerfeld action on a plane-wave mode $e^{i \xi r}$. -/
theorem sommerfeld1DOp_cexp_mode (k r : ℝ) (ξ : ℂ) :
    sommerfeld1DOp k (fun s : ℝ ↦ Complex.exp (Complex.I * ξ * (s : ℂ))) r =
      Complex.I * (ξ - (k : ℂ)) * Complex.exp (Complex.I * ξ * (r : ℂ)) := by
  rw [sommerfeld1DOp_def, (hasDerivAt_cexp_I_mul ξ r).deriv]; ring

/-- Dispersion polynomial of `compactHelmholtz1DOp`. -/
def compactDispersionPoly (k ρ : ℝ) (ξ : ℂ) : ℂ :=
  ((Real.cos ρ) ^ 2 : ℂ) * ξ ^ 2 +
    2 * Complex.I * (Real.cos ρ : ℂ) * (Real.sin ρ : ℂ) * ξ -
    (k : ℂ) ^ 2 / ((Real.cos ρ) ^ 2 : ℂ)

theorem compactDispersionPoly_def (k ρ : ℝ) (ξ : ℂ) :
    compactDispersionPoly k ρ ξ = ((Real.cos ρ) ^ 2 : ℂ) * ξ ^ 2 +
      2 * Complex.I * (Real.cos ρ : ℂ) * (Real.sin ρ : ℂ) * ξ -
      (k : ℂ) ^ 2 / ((Real.cos ρ) ^ 2 : ℂ) := rfl

/-- Action of `compactHelmholtz1DOp` on $e^{i \xi s}$ yields `-compactDispersionPoly`. -/
theorem compactHelmholtz1DOp_cexp_mode (k ρ : ℝ) (ξ : ℂ) :
    compactHelmholtz1DOp k (fun s : ℝ ↦ Complex.exp (Complex.I * ξ * (s : ℂ))) ρ =
      -compactDispersionPoly k ρ ξ * Complex.exp (Complex.I * ξ * (ρ : ℂ)) := by
  rw [compactHelmholtz1DOp_def, deriv_cos_sq_mul_cexp, compactDispersionPoly_def]
  ring_nf; simp only [Complex.I_sq]; ring

/-- Corrected dispersion roots for `compactHelmholtz1DOp`:
$\pm \sqrt{\frac{k^2}{\cos^4 \rho} - \tan^2 \rho} - i \tan \rho$. -/
def compactDispersionRoot (k ρ : ℝ) (sgn : Bool) : ℂ :=
  (if sgn then 1 else -1) *
      Complex.sqrt (((k : ℂ) ^ 2 / ((Real.cos ρ) ^ 4 : ℂ)) - ((Real.tan ρ) ^ 2 : ℂ)) -
    Complex.I * (Real.tan ρ : ℂ)

theorem compactDispersionRoot_def (k ρ : ℝ) (sgn : Bool) :
    compactDispersionRoot k ρ sgn = (if sgn then 1 else -1) *
        Complex.sqrt (((k : ℂ) ^ 2 / ((Real.cos ρ) ^ 4 : ℂ)) - ((Real.tan ρ) ^ 2 : ℂ)) -
      Complex.I * (Real.tan ρ : ℂ) := rfl

/-- Real-square-root expression for `compactDispersionRoot` when
$\tan^2 \rho \le k^2 / \cos^4 \rho$. -/
theorem compactDispersionRoot_eq_real_sqrt {k ρ : ℝ} (sgn : Bool)
    (hdisc : Real.tan ρ ^ 2 ≤ k ^ 2 / Real.cos ρ ^ 4) :
    compactDispersionRoot k ρ sgn =
      (if sgn then 1 else -1) * (Real.sqrt (k ^ 2 / Real.cos ρ ^ 4 - Real.tan ρ ^ 2) : ℂ) -
        Complex.I * (Real.tan ρ : ℂ) := by
  rw [compactDispersionRoot_def]
  have hcast : ((k : ℂ) ^ 2 / ((Real.cos ρ) ^ 4 : ℂ)) - ((Real.tan ρ) ^ 2 : ℂ) =
      ((k ^ 2 / Real.cos ρ ^ 4 - Real.tan ρ ^ 2 : ℝ) : ℂ) := by
    simp only [Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_pow]
  rw [hcast, Complex.sqrt_of_nonneg (Complex.zero_le_real.mpr (sub_nonneg.mpr hdisc)),
    Complex.ofReal_re]

/-- Complete root characterization for `compactDispersionPoly` on $[0, \pi / 2)$. -/
theorem compactDispersionPoly_eq_zero_iff {k ρ : ℝ} (hρ : ρ ∈ Ico (0 : ℝ) (π / 2)) (ξ : ℂ) :
    compactDispersionPoly k ρ ξ = 0 ↔
      ξ = compactDispersionRoot k ρ true ∨ ξ = compactDispersionRoot k ρ false := by
  have hcos_c : (Real.cos ρ : ℂ) ≠ 0 := by exact_mod_cast cos_ne_zero_of_mem_Ico hρ
  have htan : (Real.tan ρ : ℂ) = (Real.sin ρ : ℂ) / (Real.cos ρ : ℂ) := by
    exact_mod_cast Real.tan_eq_sin_div_cos ρ
  set w : ℂ := Complex.sqrt (((k : ℂ) ^ 2 / ((Real.cos ρ) ^ 4 : ℂ)) - ((Real.tan ρ) ^ 2 : ℂ))
  have hw : w ^ 2 = (k : ℂ) ^ 2 / (Real.cos ρ : ℂ) ^ 4 -
      (Real.sin ρ : ℂ) ^ 2 / (Real.cos ρ : ℂ) ^ 2 := by rw [complex_sq_sqrt, htan]; ring
  have hfact : compactDispersionPoly k ρ ξ = (Real.cos ρ : ℂ) ^ 2 *
      ((ξ + Complex.I * (Real.tan ρ : ℂ) - w) * (ξ + Complex.I * (Real.tan ρ : ℂ) + w)) := by
    rw [compactDispersionPoly_def]; ring_nf; rw [hw, htan, Complex.I_sq]; field_simp [hcos_c]; ring
  rw [hfact, mul_eq_zero, mul_eq_zero]
  simp only [pow_ne_zero 2 hcos_c, false_or, compactDispersionRoot_def, Bool.false_eq_true,
    ↓reduceIte, one_mul, neg_one_mul]
  exact ⟨by rintro (h | h); · { left; linear_combination h }; · { right; linear_combination h },
    by rintro (rfl | rfl) <;> [left; right] <;> ring⟩

/-- Both corrected branches `compactDispersionRoot k ρ sgn` satisfy `compactDispersionPoly = 0`
on $[0, \pi / 2)$. -/
theorem compactDispersionPoly_root {k ρ : ℝ} (hρ : ρ ∈ Ico (0 : ℝ) (π / 2)) (sgn : Bool) :
    compactDispersionPoly k ρ (compactDispersionRoot k ρ sgn) = 0 := by
  cases sgn <;> exact (compactDispersionPoly_eq_zero_iff hρ _).mpr (by simp)

private lemma norm_compactDispersionRoot_eq_of_le {k ρ : ℝ} (hcos : 0 < Real.cos ρ)
    (sgn : Bool) (hdisc : Real.tan ρ ^ 2 ≤ k ^ 2 / Real.cos ρ ^ 4) :
    ‖compactDispersionRoot k ρ sgn‖ = |k| / Real.cos ρ ^ 2 := by
  rw [compactDispersionRoot_eq_real_sqrt sgn hdisc]
  set a : ℝ := (if sgn then 1 else -1) * Real.sqrt (k ^ 2 / Real.cos ρ ^ 4 - Real.tan ρ ^ 2)
  have ha_sq : a ^ 2 = k ^ 2 / Real.cos ρ ^ 4 - Real.tan ρ ^ 2 := by
    dsimp only [a]; rw [mul_pow, show (if sgn then (1 : ℝ) else -1) ^ 2 = 1 by
      cases sgn <;> norm_num, one_mul, Real.sq_sqrt (sub_nonneg.mpr hdisc)]
  have hnorm_sq : ‖(a : ℂ) - Complex.I * (Real.tan ρ : ℂ)‖ ^ 2 = (|k| / Real.cos ρ ^ 2) ^ 2 := by
    rw [show (a : ℂ) - Complex.I * (Real.tan ρ : ℂ) = (a : ℂ) + ((-Real.tan ρ : ℝ) : ℂ) * Complex.I
      by push_cast; ring, Complex.norm_add_mul_I, Real.sq_sqrt (by positivity), ha_sq, div_pow,
      sq_abs]; ring
  cases sgn <;> exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp (by simpa [a] using hnorm_sq)

private lemma tendsto_abs_div_cos_sq_atTop {k : ℝ} (hk : k ≠ 0) :
    Tendsto (fun ρ : ℝ ↦ |k| / Real.cos ρ ^ 2) (nhdsWithin (π / 2) (Iio (π / 2))) atTop := by
  have hIoo : Ioo (0 : ℝ) (π / 2) ∈ nhdsWithin (π / 2) (Iio (π / 2)) :=
    inter_mem (nhdsWithin_le_nhds (Ioi_mem_nhds (by positivity))) self_mem_nhdsWithin
  have h0 : Real.cos (π / 2) ^ 2 = 0 := by simp
  have hcos_zero : Tendsto (fun ρ : ℝ ↦ Real.cos ρ ^ 2)
      (nhdsWithin (π / 2) (Iio (π / 2))) (nhdsWithin 0 (Ioi 0)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (h0 ▸ (Real.continuous_cos.pow 2).continuousAt.tendsto.mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [hIoo] with ρ hρ
    exact sq_pos_of_pos (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hρ.1], hρ.2⟩)
  simpa only [div_eq_mul_inv, Pi.inv_apply] using
    Filter.Tendsto.const_mul_atTop (abs_pos.mpr hk) hcos_zero.inv_tendsto_nhdsGT_zero

/-- Both branches of `compactDispersionRoot` blow up in modulus as $\rho \to (\pi / 2)^-$ for
$k \ne 0$. -/
theorem tendsto_norm_compactDispersionRoot_atTop {k : ℝ} (hk : k ≠ 0) (sgn : Bool) :
    Tendsto (fun ρ : ℝ ↦ ‖compactDispersionRoot k ρ sgn‖)
      (nhdsWithin (π / 2) (Iio (π / 2))) atTop := by
  have hIoo : Ioo (0 : ℝ) (π / 2) ∈ nhdsWithin (π / 2) (Iio (π / 2)) :=
    inter_mem (nhdsWithin_le_nhds (Ioi_mem_nhds (by positivity))) self_mem_nhdsWithin
  have hcos_lt : ∀ᶠ ρ : ℝ in nhdsWithin (π / 2) (Iio (π / 2)), Real.cos ρ < |k| :=
    (Real.cos_pi_div_two ▸ Real.continuous_cos.continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds).eventually (Iio_mem_nhds (abs_pos.mpr hk))
  refine (tendsto_abs_div_cos_sq_atTop hk).congr' ?_
  filter_upwards [hIoo, hcos_lt] with ρ hρ hck
  have hcos : 0 < Real.cos ρ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hρ.1], hρ.2⟩
  have hsq : Real.cos ρ ^ 2 ≤ k ^ 2 := by simpa [sq_abs] using pow_le_pow_left₀ hcos.le hck.le 2
  have hsc : Real.sin ρ ^ 2 * Real.cos ρ ^ 2 ≤ k ^ 2 :=
    (mul_le_of_le_one_left (sq_nonneg _) (Real.sin_sq_le_one ρ)).trans hsq
  have hdisc : Real.tan ρ ^ 2 ≤ k ^ 2 / Real.cos ρ ^ 4 := by
    rw [Real.tan_eq_sin_div_cos, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    calc Real.sin ρ ^ 2 * Real.cos ρ ^ 4 = (Real.sin ρ ^ 2 * Real.cos ρ ^ 2) * Real.cos ρ ^ 2 := by
          ring
      _ ≤ k ^ 2 * Real.cos ρ ^ 2 := by gcongr
  exact (norm_compactDispersionRoot_eq_of_le hcos sgn hdisc).symm

/-- At $k = 1$ and $\rho = \pi / 4$, the branch
$-\sqrt{k^2 / \cos^4 \rho - \tan^2 \rho} + i \tan \rho$ with $+ i \tan \rho$ is not a root of
`compactDispersionPoly 1 (π / 4)`. -/
theorem erratum_divergent_dispersion_counterexample :
    compactDispersionPoly 1 (π / 4)
      (-((Real.sqrt ((1 : ℝ) ^ 2 / Real.cos (π / 4) ^ 4 - Real.tan (π / 4) ^ 2) : ℝ) : ℂ) +
        Complex.I * (Real.tan (π / 4) : ℂ)) ≠ 0 := by
  have hcos4 : Real.cos (π / 4) ^ 4 = (1 : ℝ) / 4 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, cos_pi_div_four_sq]; norm_num
  have hcs : (Real.cos (π / 4) : ℂ) * (Real.sin (π / 4) : ℂ) = (1 : ℂ) / 2 := by
    rw [← Complex.ofReal_mul, Real.cos_pi_div_four, Real.sin_pi_div_four, div_mul_div_comm,
      ← sq, Real.sq_sqrt (by norm_num)]; norm_num
  have hrad : (1 : ℝ) ^ 2 / Real.cos (π / 4) ^ 4 - Real.tan (π / 4) ^ 2 = 3 := by
    rw [hcos4, Real.tan_pi_div_four]; norm_num
  have hcos_c : ((Real.cos (π / 4)) ^ 2 : ℂ) = (1 : ℂ) / 2 := by
    rw [← Complex.ofReal_pow, cos_pi_div_four_sq]; norm_num
  have hsqrt_c : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
  have hval : compactDispersionPoly 1 (π / 4)
      (-((Real.sqrt ((1 : ℝ) ^ 2 / Real.cos (π / 4) ^ 4 - Real.tan (π / 4) ^ 2) : ℝ) : ℂ) +
        Complex.I * (Real.tan (π / 4) : ℂ)) = -2 - 2 * Complex.I * (Real.sqrt 3 : ℂ) := by
    rw [compactDispersionPoly_def, hrad, Real.tan_pi_div_four, hcos_c,
      mul_assoc (2 * Complex.I), hcs]; simp only [Complex.ofReal_one]
    ring_nf; rw [hsqrt_c, Complex.I_sq]; ring
  rw [hval]; intro h; have hre := congrArg Complex.re h; norm_num at hre

/-- Dispersion polynomial of `transformedHelmholtz1DOp`. -/
def transformedDispersionPoly (k ρ : ℝ) (ξ : ℂ) : ℂ :=
  ((k : ℂ) - ξ) ^ 2 * ((Real.sin ρ) ^ 2 : ℂ) +
    Complex.I * (Real.sin (2 * ρ) : ℂ) * ((k : ℂ) - ξ) + ((k : ℂ) ^ 2 - ξ ^ 2)

theorem transformedDispersionPoly_def (k ρ : ℝ) (ξ : ℂ) :
    transformedDispersionPoly k ρ ξ = ((k : ℂ) - ξ) ^ 2 * ((Real.sin ρ) ^ 2 : ℂ) +
      Complex.I * (Real.sin (2 * ρ) : ℂ) * ((k : ℂ) - ξ) + ((k : ℂ) ^ 2 - ξ ^ 2) := rfl

/-- Action of `transformedHelmholtz1DOp` on $e^{i \xi s}$ yields `transformedDispersionPoly`. -/
theorem transformedHelmholtz1DOp_cexp_mode (k ρ : ℝ) (ξ : ℂ) :
    transformedHelmholtz1DOp k (fun s : ℝ ↦ Complex.exp (Complex.I * ξ * (s : ℂ))) ρ =
      transformedDispersionPoly k ρ ξ * Complex.exp (Complex.I * ξ * (ρ : ℂ)) := by
  rw [transformedHelmholtz1DOp_def, deriv_cos_sq_mul_cexp, (hasDerivAt_cexp_I_mul ξ ρ).deriv,
    transformedDispersionPoly_def, ofReal_sin_two_mul, ofReal_cos_sq_eq]
  ring_nf; simp only [Complex.I_sq]; ring

/-- Corrected incoming root $-\frac{k(1 + \sin^2 \rho) + i \sin(2 \rho)}{\cos^2 \rho}$. -/
def transformedIncomingRoot (k ρ : ℝ) : ℂ :=
  -(((k : ℂ) * (1 + ((Real.sin ρ) ^ 2 : ℂ)) + Complex.I * (Real.sin (2 * ρ) : ℂ)) /
    ((Real.cos ρ) ^ 2 : ℂ))

theorem transformedIncomingRoot_def (k ρ : ℝ) : transformedIncomingRoot k ρ =
    -(((k : ℂ) * (1 + ((Real.sin ρ) ^ 2 : ℂ)) + Complex.I * (Real.sin (2 * ρ) : ℂ)) /
      ((Real.cos ρ) ^ 2 : ℂ)) := rfl

private lemma transformedIncomingRoot_re_im {k ρ : ℝ} (hcos : Real.cos ρ ≠ 0) :
    (transformedIncomingRoot k ρ).re = -(k * (1 + Real.sin ρ ^ 2) / Real.cos ρ ^ 2) ∧
      (transformedIncomingRoot k ρ).im = -2 * Real.tan ρ := by
  have heq : transformedIncomingRoot k ρ =
      ((-(k * (1 + Real.sin ρ ^ 2) / Real.cos ρ ^ 2) : ℝ) : ℂ) +
        ((-2 * Real.tan ρ : ℝ) : ℂ) * Complex.I := by
    have hcos_c : (Real.cos ρ : ℂ) ≠ 0 := by exact_mod_cast hcos
    rw [transformedIncomingRoot_def, Real.sin_two_mul, Real.tan_eq_sin_div_cos]
    simp only [Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_add,
      Complex.ofReal_one, Complex.ofReal_pow, Complex.ofReal_ofNat]; field_simp [hcos_c]; ring
  rw [heq]; exact ⟨by simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      Complex.ofReal_im, Complex.I_im]; ring,
    by simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_im, Complex.I_re]; ring⟩

/-- On $[0, \pi / 2)$, `transformedDispersionPoly` vanishes iff $\xi = k$ or
$\xi = \mathrm{transformedIncomingRoot}\ k\ \rho$. -/
theorem transformedDispersionPoly_eq_zero_iff {k ρ : ℝ} (hρ : ρ ∈ Ico (0 : ℝ) (π / 2)) (ξ : ℂ) :
    transformedDispersionPoly k ρ ξ = 0 ↔
      ξ = (k : ℂ) ∨ ξ = transformedIncomingRoot k ρ := by
  have hcos_c : (Real.cos ρ : ℂ) ≠ 0 := by exact_mod_cast cos_ne_zero_of_mem_Ico hρ
  have hfact : transformedDispersionPoly k ρ ξ = ((k : ℂ) - ξ) * (((Real.cos ρ) ^ 2 : ℂ) * ξ +
      (k : ℂ) * (1 + ((Real.sin ρ) ^ 2 : ℂ)) + Complex.I * (Real.sin (2 * ρ) : ℂ)) := by
    rw [transformedDispersionPoly_def, ofReal_cos_sq_eq]; ring
  rw [hfact, mul_eq_zero, transformedIncomingRoot_def]
  exact ⟨by rintro (h | h); · { left; linear_combination -h }
            · { right; field_simp [hcos_c]; linear_combination h },
    by rintro (rfl | rfl); · { left; ring }; · { right; field_simp [hcos_c]; ring }⟩

/-- Throughout $(0, \pi / 2)$ with $k > 0$, the incoming wavenumber strictly exceeds $k$. -/
theorem norm_transformedIncomingRoot_gt {k ρ : ℝ} (hk : 0 < k) (hρ0 : 0 < ρ) (hρpi : ρ < π / 2) :
    k < ‖transformedIncomingRoot k ρ‖ := by
  have hsin : 0 < Real.sin ρ := Real.sin_pos_of_pos_of_lt_pi hρ0 (by linarith)
  have hcos : 0 < Real.cos ρ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hρpi⟩
  have hlt_re : k < |(transformedIncomingRoot k ρ).re| := by
    rw [(transformedIncomingRoot_re_im hcos.ne').1, abs_neg, abs_of_pos (by positivity),
      lt_div_iff₀ (sq_pos_of_pos hcos)]
    exact mul_lt_mul_of_pos_left (by linarith [sq_pos_of_pos hsin, Real.sin_sq_add_cos_sq ρ]) hk
  exact hlt_re.trans_le (Complex.abs_re_le_norm _)

/-- The incoming wavenumber `transformedIncomingRoot` blows up as $\rho \to (\pi / 2)^-$ for
$k \ne 0$. -/
theorem tendsto_norm_transformedIncomingRoot_atTop {k : ℝ} (hk : k ≠ 0) :
    Tendsto (fun ρ : ℝ ↦ ‖transformedIncomingRoot k ρ‖)
      (nhdsWithin (π / 2) (Iio (π / 2))) atTop := by
  have hIoo : Ioo (0 : ℝ) (π / 2) ∈ nhdsWithin (π / 2) (Iio (π / 2)) :=
    inter_mem (nhdsWithin_le_nhds (Ioi_mem_nhds (by positivity))) self_mem_nhdsWithin
  refine Filter.tendsto_atTop_mono' _ ?_ (tendsto_abs_div_cos_sq_atTop hk)
  filter_upwards [hIoo] with ρ hρ
  have hcos : 0 < Real.cos ρ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hρ.1], hρ.2⟩
  have hle : |k| / Real.cos ρ ^ 2 ≤ |(transformedIncomingRoot k ρ).re| := by
    rw [(transformedIncomingRoot_re_im hcos.ne').1, abs_neg, abs_div, abs_mul,
      abs_of_pos (by positivity : 0 < 1 + Real.sin ρ ^ 2), abs_of_pos (sq_pos_of_pos hcos)]
    exact div_le_div_of_nonneg_right
      (le_mul_of_one_le_right (abs_nonneg k) (by linarith [sq_nonneg (Real.sin ρ)]))
      (sq_pos_of_pos hcos).le
  exact hle.trans (Complex.abs_re_le_norm _)

/-- Throughout $(0, \pi / 2)$ with $k \ne 0$, `transformedIncomingRoot` has strictly larger modulus
than both branches of `compactDispersionRoot`. -/
theorem norm_compactDispersionRoot_lt_transformedIncomingRoot {k ρ : ℝ} (hk : k ≠ 0)
    (hρ0 : 0 < ρ) (hρpi : ρ < π / 2) (sgn : Bool) :
    ‖compactDispersionRoot k ρ sgn‖ < ‖transformedIncomingRoot k ρ‖ := by
  have hcos : 0 < Real.cos ρ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hρpi⟩
  have hsin : 0 < Real.sin ρ := Real.sin_pos_of_pos_of_lt_pi hρ0 (by linarith)
  rcases le_or_gt (Real.tan ρ ^ 2) (k ^ 2 / Real.cos ρ ^ 4) with hdisc | hdisc
  · rw [norm_compactDispersionRoot_eq_of_le hcos sgn hdisc]
    have hlt_re : |k| / Real.cos ρ ^ 2 < |(transformedIncomingRoot k ρ).re| := by
      rw [(transformedIncomingRoot_re_im hcos.ne').1, abs_neg, abs_div, abs_mul,
        abs_of_pos (by positivity : 0 < 1 + Real.sin ρ ^ 2), abs_of_pos (sq_pos_of_pos hcos)]
      exact div_lt_div_of_pos_right
        (lt_mul_of_one_lt_right (abs_pos.mpr hk) (by linarith [sq_pos_of_pos hsin]))
        (sq_pos_of_pos hcos)
    exact hlt_re.trans_le (Complex.abs_re_le_norm _)
  · have htan_pos : 0 < Real.tan ρ := Real.tan_pos_of_pos_of_lt_pi_div_two hρ0 hρpi
    set b : ℝ := Real.sqrt (Real.tan ρ ^ 2 - k ^ 2 / Real.cos ρ ^ 4)
    have hb0 : 0 ≤ b := Real.sqrt_nonneg _
    have hb_lt : b < Real.tan ρ := by
      rw [← sq_lt_sq₀ hb0 htan_pos.le, Real.sq_sqrt (sub_nonneg.mpr hdisc.le)]
      linarith [div_pos (sq_pos_of_ne_zero hk) (pow_pos hcos 4)]
    have hw_eq : Complex.sqrt (((k : ℂ) ^ 2 / ((Real.cos ρ) ^ 4 : ℂ)) - ((Real.tan ρ) ^ 2 : ℂ)) =
        (b : ℂ) * Complex.I := by
      have hneg : ((k : ℂ) ^ 2 / ((Real.cos ρ) ^ 4 : ℂ)) - ((Real.tan ρ) ^ 2 : ℂ) =
          -((Real.tan ρ ^ 2 - k ^ 2 / Real.cos ρ ^ 4 : ℝ) : ℂ) := by
        simp only [Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_pow]; ring
      rw [hneg, Complex.sqrt_neg_of_nonneg (Complex.zero_le_real.mpr (sub_nonneg.mpr hdisc.le)),
        Complex.sqrt_of_nonneg (Complex.zero_le_real.mpr (sub_nonneg.mpr hdisc.le)),
        Complex.ofReal_re]; ring
    have hz : compactDispersionRoot k ρ sgn =
        (((if sgn then 1 else -1) * b - Real.tan ρ : ℝ) : ℂ) * Complex.I := by
      rw [compactDispersionRoot_def, hw_eq]; cases sgn <;> simp <;> ring
    have hnorm_lt : ‖compactDispersionRoot k ρ sgn‖ < 2 * Real.tan ρ := by
      rw [hz, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
      cases sgn <;> simp only [↓reduceIte, Bool.false_eq_true, one_mul, neg_one_mul] <;>
        rw [abs_of_neg (by linarith)] <;> linarith
    have him_eq : |(transformedIncomingRoot k ρ).im| = 2 * Real.tan ρ := by
      rw [(transformedIncomingRoot_re_im hcos.ne').2, abs_mul, abs_neg, abs_of_pos two_pos,
        abs_of_pos htan_pos]
    exact hnorm_lt.trans_le (him_eq ▸ Complex.abs_im_le_norm _)

/-- At $k = 1$ and $\rho = \pi / 4$, the candidate expression
$-(k (1 + \sin^2 \rho) + 2 i \sin(2 \rho)) / \cos^2 \rho$ with factor $2 i \sin(2 \rho)$ is not a
root of `transformedDispersionPoly 1 (π / 4)`. -/
theorem erratum_incoming_dispersion_counterexample :
    transformedDispersionPoly 1 (π / 4)
      (-(((1 : ℂ) * (1 + ((Real.sin (π / 4)) ^ 2 : ℂ)) +
          2 * Complex.I * (Real.sin (2 * (π / 4)) : ℂ)) / ((Real.cos (π / 4)) ^ 2 : ℂ))) ≠ 0 := by
  intro h; rw [transformedDispersionPoly_eq_zero_iff
    ⟨by positivity, by linarith [Real.pi_pos]⟩] at h
  have hcos2 : ((Real.cos (π / 4)) ^ 2 : ℂ) = 1 / 2 := by
    rw [← Complex.ofReal_pow, cos_pi_div_four_sq]; norm_num
  have hsin2 : ((Real.sin (π / 4)) ^ 2 : ℂ) = 1 / 2 := by
    rw [← Complex.ofReal_pow, Real.sin_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hsin2pi : (Real.sin (2 * (π / 4)) : ℂ) = 1 := by
    rw [show 2 * (π / 4) = π / 2 by ring, Real.sin_pi_div_two]; norm_num
  rcases h with h | h <;> have him := congrArg Complex.im h
  · rw [hcos2, hsin2, hsin2pi, show -(((1 : ℂ) * (1 + 1 / 2) + 2 * Complex.I * 1) / (1 / 2)) =
      -3 - 4 * Complex.I by ring] at him; simp at him
  · rw [transformedIncomingRoot_def, hcos2, hsin2, hsin2pi] at him; simp at him

end Papers.arxiv_2111_14217
