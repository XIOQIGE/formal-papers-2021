module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Julia Cen, Francisco Correa, Andreas Fring, and Takanobu Taira, "Stability in integrable nonlocal
nonlinear equations", arXiv:2112.12206 (v1), https://arxiv.org/abs/2112.12206 (DOI:
10.1016/j.physleta.2022.128060). Original paper copyright (c) 2021 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by or affiliation with the original
authors or copyright holders is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.RCLike.Sqrt
public import PaperLib.Analysis.SpecialFunctions.HyperbolicSecant
public import Papers.arxiv_2112_12206.AliceBobBoussinesq

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ComplexDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Alice and Bob Boussinesq Solitons and Stability Regimes

Formalization of the second half of Section 4 of Julia Cen, Francisco Correa, Andreas Fring, and
Takanobu Taira, *Stability in integrable nonlocal nonlinear equations* (`arXiv:2112.12206v1`,
`NonlocalStability.tex`, lines 397–418, strictly before
`\end{document}`), covering the Boussinesq one-soliton, the exact perturbed Alice–Bob Boussinesq
soliton pair, directional-derivative parameter absorption, real and complex stability regimes,
asymptotic decay, and concrete Figure 4 parameter witnesses.

## Main declarations

* Boussinesq one-soliton and Alice–Bob Boussinesq soliton solutions:
  `boussinesqPhase`, `boussinesqOneSoliton`, `boussinesqOneSoliton_eq_sech_sq`,
  `isBoussinesqSol_boussinesqOneSoliton`, `abBoussinesqSolitonA`, `abBoussinesqSolitonB`,
  `abBoussinesqSolitonA_eq_sech_tanh`, `abBoussinesqSolitonB_eq`,
  `boussinesqOneSoliton_add_directional_pert_eq_abBoussinesqSolitonA`,
  `isABBoussinesqSol_abBoussinesqSoliton`.
* Subcritical real regime (`0 ≤ α ^ 2 + δ`):
  `cosh_boussinesqPhase_half_ne_zero_of_nonneg`,
  `isBoussinesqSol_boussinesqOneSoliton_of_nonneg`,
  `isABBoussinesqSol_abBoussinesqSoliton_of_nonneg`,
  `contDiff_abBoussinesqSolitonA_of_nonneg`, `contDiff_abBoussinesqSolitonB_of_nonneg`,
  `abBoussinesqSolitonA_im_eq_zero`, `abBoussinesqSolitonB_im_eq_zero`,
  `tendsto_norm_abBoussinesqSolitonA_atTop_of_nonneg`,
  `tendsto_norm_abBoussinesqSolitonA_atBot_of_nonneg`,
  `tendsto_norm_abBoussinesqSolitonB_atTop_of_nonneg`,
  `tendsto_norm_abBoussinesqSolitonB_atBot_of_nonneg`,
  `tendsto_norm_abBoussinesqSolitonA_atTop_t_of_pos`,
  `tendsto_norm_abBoussinesqSolitonA_atBot_t_of_pos`.
* Supercritical complex regime (`α ^ 2 + δ < 0`) and Figure 4 witnesses:
  `cosh_boussinesqPhase_half_ne_zero_of_neg`, `contDiff_abBoussinesqSolitonA_of_neg`,
  `contDiff_abBoussinesqSolitonB_of_neg`,
  `tendsto_norm_abBoussinesqSolitonA_atTop_of_neg`,
  `tendsto_norm_abBoussinesqSolitonA_atBot_of_neg`,
  `tendsto_norm_abBoussinesqSolitonB_atTop_of_neg`,
  `tendsto_norm_abBoussinesqSolitonB_atBot_of_neg`,
  `abBoussinesqSolitonA_zero_im`, `abBoussinesqSolitonB_zero_im`,
  `abBoussinesqSolitonA_zero_im_ne_zero`, `abBoussinesqSolitonB_zero_im_ne_zero`,
  `fig4a_contDiff`, `fig4a_im_eq_zero`, `fig4a_tendsto_atTop`, `fig4a_val_zero`,
  `fig4b_cos_pos`, `fig4b_contDiff`, `fig4b_tendsto_atTop`, `fig4b_im_ne_zero`,
  `fig4b_im_b_ne_zero`.

## Source correspondence

* `NonlocalStability.tex` (`arXiv:2112.12206v1`, Section 4):
  - Eq. (`\ref{Bousol}`), lines 398–400: `boussinesqPhase`, `boussinesqOneSoliton`,
    `boussinesqOneSoliton_eq_sech_sq`, `isBoussinesqSol_boussinesqOneSoliton`.
  - Eq. (`\ref{bouab}`), lines 401–406: `abBoussinesqSolitonA`, `abBoussinesqSolitonB`,
    `abBoussinesqSolitonA_eq_sech_tanh`, `abBoussinesqSolitonB_eq`,
    `boussinesqOneSoliton_add_directional_pert_eq_abBoussinesqSolitonA`,
    `isABBoussinesqSol_abBoussinesqSoliton`.
  - Real (`0 ≤ α ^ 2 + δ`) vs. complex (`α ^ 2 + δ < 0`) regimes and Figure 4 (`\label{Boupic}`,
    lines 406–417): subcritical/supercritical theorems and `fig4a_*`, `fig4b_*`.

## Formalization Notes

None.
-/

noncomputable section

@[expose] public section

namespace Papers.arxiv_2112_12206

open Filter Topology
open scoped ContDiff

/-! ### Boussinesq one-soliton and Alice–Bob Boussinesq soliton solutions -/

/-- Traveling-wave phase `α x + s α √(α^2 + δ) t` for the Boussinesq soliton (`s = ±1`). -/
def boussinesqPhase (α δ s : ℝ) (x t : ℝ) : ℂ :=
  (α : ℂ) * (x : ℂ) + (s : ℂ) * (α : ℂ) * Complex.sqrt ((α ^ 2 + δ : ℝ) : ℂ) * (t : ℂ)

/-- Definitional unfolding of `boussinesqPhase`. -/
theorem boussinesqPhase_def (α δ s : ℝ) (x t : ℝ) :
    boussinesqPhase α δ s x t =
      (α : ℂ) * (x : ℂ) + (s : ℂ) * (α : ℂ) * Complex.sqrt ((α ^ 2 + δ : ℝ) : ℂ) * (t : ℂ) :=
  rfl

/-- Boussinesq one-soliton `u(x, t) = α^2 / (1 + cosh(α x + s α √(α^2 + δ) t))`. -/
def boussinesqOneSoliton (α δ s : ℝ) (x t : ℝ) : ℂ :=
  (α ^ 2 : ℂ) / (1 + Complex.cosh (boussinesqPhase α δ s x t))

/-- Definitional unfolding of `boussinesqOneSoliton`. -/
theorem boussinesqOneSoliton_def (α δ s : ℝ) (x t : ℝ) :
    boussinesqOneSoliton α δ s x t =
      (α ^ 2 : ℂ) / (1 + Complex.cosh (boussinesqPhase α δ s x t)) := rfl

/-- Rewrites `boussinesqOneSoliton` in hyperbolic secant squared form
`(α^2 / 2) * sech(θ / 2)^2` for all real parameters and coordinates. -/
theorem boussinesqOneSoliton_eq_sech_sq (α δ s x t : ℝ) :
    boussinesqOneSoliton α δ s x t =
      (α ^ 2 / 2 : ℂ) * Complex.sech (boussinesqPhase α δ s x t / 2) ^ 2 := by
  rw [boussinesqOneSoliton_def, Complex.sech_def]
  set η : ℂ := boussinesqPhase α δ s x t / 2
  have h2 : boussinesqPhase α δ s x t = 2 * η := by ring
  have hcosh : 1 + Complex.cosh (2 * η) = 2 * Complex.cosh η ^ 2 := by
    rw [Complex.cosh_two_mul]
    linear_combination -Complex.cosh_sq_sub_sinh_sq η
  rw [h2, hcosh]
  by_cases hc : Complex.cosh η = 0
  · simp [hc]
  · field_simp [hc]

private lemma sq_complex_sqrt_ofReal (r : ℝ) : Complex.sqrt (r : ℂ) ^ 2 = (r : ℂ) := by
  rcases le_or_gt 0 r with hr | hr
  · rw [Complex.sqrt_of_nonneg (Complex.zero_le_real.mpr hr), Complex.ofReal_re,
      ← Complex.ofReal_pow, Real.sq_sqrt hr]
  · have hr' : 0 ≤ -r := by linarith
    have hneg : (r : ℂ) = -((-r : ℝ) : ℂ) := by push_cast; ring
    rw [hneg, Complex.sqrt_neg_of_nonneg (Complex.zero_le_real.mpr hr'),
      Complex.sqrt_of_nonneg (Complex.zero_le_real.mpr hr'), Complex.ofReal_re]
    calc (Complex.I * (Real.sqrt (-r) : ℂ)) ^ 2
        = Complex.I ^ 2 * ((Real.sqrt (-r) ^ 2 : ℝ) : ℂ) := by push_cast; ring
      _ = -1 * ((-r : ℝ) : ℂ) := by rw [Complex.I_sq, Real.sq_sqrt hr']
      _ = -((-r : ℝ) : ℂ) := by ring

private lemma complex_sqrt_ofReal_of_nonneg {r : ℝ} (hr : 0 ≤ r) :
    Complex.sqrt (r : ℂ) = (Real.sqrt r : ℂ) := by
  rw [Complex.sqrt_of_nonneg (Complex.zero_le_real.mpr hr), Complex.ofReal_re]

private lemma complex_sqrt_ofReal_of_neg {r : ℝ} (hr : r < 0) :
    Complex.sqrt (r : ℂ) = (Real.sqrt (-r) : ℂ) * Complex.I := by
  have hr' : 0 ≤ -r := by linarith
  have hneg : (r : ℂ) = -((-r : ℝ) : ℂ) := by push_cast; ring
  rw [hneg, Complex.sqrt_neg_of_nonneg (Complex.zero_le_real.mpr hr'),
    Complex.sqrt_of_nonneg (Complex.zero_le_real.mpr hr'), Complex.ofReal_re, mul_comm]

private lemma eventuallyEq_deriv_deriv_sol {f g : ℝ → ℂ} {x : ℝ} (h : f =ᶠ[𝓝 x] g) :
    deriv (deriv f) x = deriv (deriv g) x :=
  Filter.EventuallyEq.deriv_eq
    (Filter.Eventually.mono h.eventuallyEq_nhds fun _ hy ↦ Filter.EventuallyEq.deriv_eq hy)

private lemma hasDerivAt_sech_sq_line (a b : ℂ) {x : ℝ} (hx : Complex.cosh (a * x + b) ≠ 0) :
    HasDerivAt (fun y : ℝ ↦ Complex.sech (a * y + b) ^ 2)
      (-2 * a * Complex.sech (a * x + b) ^ 2 * Complex.tanh (a * x + b)) x := by
  have haff : HasDerivAt (fun y : ℝ ↦ a * (y : ℂ) + b) a x := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul a |>.add_const b
  have hsech : HasDerivAt (fun y : ℝ ↦ Complex.sech (a * y + b))
      (-Complex.sech (a * x + b) * Complex.tanh (a * x + b) * a) x := by
    convert (Complex.hasDerivAt_sech hx).scomp x haff using 1
    · rfl
    · rw [smul_eq_mul, mul_comm]
  convert hsech.pow 2 using 1
  ring

private lemma deriv_deriv_const_mul_sech_sq_line (c a b : ℂ) {x : ℝ}
    (hx : Complex.cosh (a * x + b) ≠ 0) :
    deriv (deriv (fun y : ℝ ↦ c * Complex.sech (a * y + b) ^ 2)) x =
      c * (a ^ 2 * (4 * Complex.sech (a * x + b) ^ 2 - 6 * Complex.sech (a * x + b) ^ 4)) := by
  have hopen : IsOpen {y : ℝ | Complex.cosh (a * y + b) ≠ 0} :=
    isOpen_ne.preimage (by fun_prop)
  have hev : deriv (fun y : ℝ ↦ c * Complex.sech (a * y + b) ^ 2) =ᶠ[𝓝 x]
      fun y : ℝ ↦ (-2 * c * a) * Complex.sech (a * y + b) ^ 2 * Complex.tanh (a * y + b) := by
    filter_upwards [hopen.mem_nhds hx] with y hy
    rw [((hasDerivAt_sech_sq_line a b hy).const_mul c).deriv]
    ring
  have haff : HasDerivAt (fun y : ℝ ↦ a * (y : ℂ) + b) a x := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul a |>.add_const b
  have htanh : HasDerivAt (fun y : ℝ ↦ Complex.tanh (a * y + b))
      (Complex.sech (a * x + b) ^ 2 * a) x := by
    convert (Complex.hasDerivAt_tanh hx).scomp x haff using 1
    · rfl
    · rw [smul_eq_mul, mul_comm]
  have hprod := ((hasDerivAt_sech_sq_line a b hx).const_mul (-2 * c * a)).mul htanh
  have hd : deriv (fun y : ℝ ↦ (-2 * c * a) * Complex.sech (a * y + b) ^ 2 *
      Complex.tanh (a * y + b)) x =
      (-2 * c * a) * (-2 * a * Complex.sech (a * x + b) ^ 2 * Complex.tanh (a * x + b)) *
        Complex.tanh (a * x + b) +
      ((-2 * c * a) * Complex.sech (a * x + b) ^ 2) * (Complex.sech (a * x + b) ^ 2 * a) := by
    convert hprod.deriv
  rw [hev.deriv_eq, hd]
  have hpyth : Complex.tanh (a * x + b) ^ 2 = 1 - Complex.sech (a * x + b) ^ 2 := by
    linear_combination -Complex.one_sub_tanh_sq_eq_sech_sq hx
  calc ((-2 * c * a) * (-2 * a * Complex.sech (a * x + b) ^ 2 * Complex.tanh (a * x + b))) *
          Complex.tanh (a * x + b) +
        ((-2 * c * a) * Complex.sech (a * x + b) ^ 2) * (Complex.sech (a * x + b) ^ 2 * a)
      = c * (a ^ 2 * (4 * Complex.sech (a * x + b) ^ 2 * Complex.tanh (a * x + b) ^ 2 -
          2 * Complex.sech (a * x + b) ^ 4)) := by ring
    _ = c * (a ^ 2 * (4 * Complex.sech (a * x + b) ^ 2 * (1 - Complex.sech (a * x + b) ^ 2) -
          2 * Complex.sech (a * x + b) ^ 4)) := by rw [hpyth]
    _ = c * (a ^ 2 * (4 * Complex.sech (a * x + b) ^ 2 - 6 * Complex.sech (a * x + b) ^ 4)) := by
        ring

/-- Verifies that `boussinesqOneSoliton` satisfies the Boussinesq equation wherever
`cosh(θ / 2) ≠ 0` and `s^2 = 1`. -/
theorem isBoussinesqSol_boussinesqOneSoliton {α δ s x t : ℝ} (hs : s ^ 2 = 1)
    (hcosh : Complex.cosh (boussinesqPhase α δ s x t / 2) ≠ 0) :
    boussinesqResidual δ (boussinesqOneSoliton α δ s) x t = 0 := by
  set u := boussinesqOneSoliton α δ s
  set ax : ℂ := (α / 2 : ℂ)
  set bx : ℂ := (s : ℂ) * (α : ℂ) * Complex.sqrt ((α ^ 2 + δ : ℝ) : ℂ) * (t : ℂ) / 2
  set at_ : ℂ := (s : ℂ) * (α : ℂ) * Complex.sqrt ((α ^ 2 + δ : ℝ) : ℂ) / 2
  set bt : ℂ := (α : ℂ) * (x : ℂ) / 2
  have hphase_x : ∀ y : ℝ, boussinesqPhase α δ s y t / 2 = ax * y + bx := fun y ↦ by
    simp only [boussinesqPhase_def, ax, bx]; ring
  have hphase_t : ∀ r : ℝ, boussinesqPhase α δ s x r / 2 = at_ * r + bt := fun r ↦ by
    simp only [boussinesqPhase_def, at_, bt]; ring
  have hopen_x : IsOpen {y : ℝ | Complex.cosh (ax * y + bx) ≠ 0} :=
    isOpen_ne.preimage (by fun_prop)
  have hmem_x : x ∈ {y : ℝ | Complex.cosh (ax * y + bx) ≠ 0} := by
    simpa [hphase_x x] using hcosh
  have hinner_ev : (fun y : ℝ ↦ 3 * u y t ^ 2 + δ * u y t + dxB2 u y t) =ᶠ[𝓝 x]
      fun y : ℝ ↦ ((α ^ 2 * (α ^ 2 + δ) / 2 : ℝ) : ℂ) * Complex.sech (ax * y + bx) ^ 2 := by
    filter_upwards [hopen_x.mem_nhds hmem_x] with y hy
    have huy : (fun z : ℝ ↦ u z t) =
        fun z : ℝ ↦ (α ^ 2 / 2 : ℂ) * Complex.sech (ax * z + bx) ^ 2 := by
      ext z; simp only [u]; rw [boussinesqOneSoliton_eq_sech_sq, hphase_x z]
    have hdx2u : dxB2 u y t =
        (α ^ 2 / 2 : ℂ) * (ax ^ 2 * (4 * Complex.sech (ax * y + bx) ^ 2 -
          6 * Complex.sech (ax * y + bx) ^ 4)) := by
      simp_rw [dxB2_def, dxB_def]
      rw [huy, deriv_deriv_const_mul_sech_sq_line (α ^ 2 / 2 : ℂ) ax bx hy]
    have huy_val : u y t = (α ^ 2 / 2 : ℂ) * Complex.sech (ax * y + bx) ^ 2 := by
      simp only [u]; rw [boussinesqOneSoliton_eq_sech_sq, hphase_x y]
    rw [huy_val, hdx2u]
    simp only [ax]
    push_cast
    ring
  have hdx2_outer : dxB2 (fun y s ↦ 3 * u y s ^ 2 + δ * u y s + dxB2 u y s) x t =
      ((α ^ 2 * (α ^ 2 + δ) / 2 : ℝ) : ℂ) *
        (ax ^ 2 * (4 * Complex.sech (ax * x + bx) ^ 2 - 6 * Complex.sech (ax * x + bx) ^ 4)) := by
    change deriv (deriv (fun y ↦ 3 * u y t ^ 2 + δ * u y t + dxB2 u y t)) x = _
    rw [eventuallyEq_deriv_deriv_sol hinner_ev,
      deriv_deriv_const_mul_sech_sq_line _ ax bx hmem_x]
  have hdt2_u : dtB2 u x t =
      (α ^ 2 / 2 : ℂ) * (at_ ^ 2 * (4 * Complex.sech (at_ * t + bt) ^ 2 -
        6 * Complex.sech (at_ * t + bt) ^ 4)) := by
    have hmem_t : Complex.cosh (at_ * t + bt) ≠ 0 := by simpa [hphase_t t] using hcosh
    have hut : (fun r : ℝ ↦ u x r) =
        fun r : ℝ ↦ (α ^ 2 / 2 : ℂ) * Complex.sech (at_ * r + bt) ^ 2 := by
      ext r; simp only [u]; rw [boussinesqOneSoliton_eq_sech_sq, hphase_t r]
    simp_rw [dtB2_def, dtB_def]
    rw [hut, deriv_deriv_const_mul_sech_sq_line (α ^ 2 / 2 : ℂ) at_ bt hmem_t]
  have het : at_ * t + bt = ax * x + bx := by rw [← hphase_t t, ← hphase_x x]
  have hat_sq : at_ ^ 2 = ((α ^ 2 * (α ^ 2 + δ) / 4 : ℝ) : ℂ) := by
    have hs2 : (s : ℂ) ^ 2 = 1 := by exact_mod_cast hs
    calc at_ ^ 2 = (s : ℂ) ^ 2 * (α : ℂ) ^ 2 * Complex.sqrt ((α ^ 2 + δ : ℝ) : ℂ) ^ 2 / 4 := by
          simp only [at_]; ring
      _ = 1 * (α : ℂ) ^ 2 * ((α ^ 2 + δ : ℝ) : ℂ) / 4 := by
          rw [hs2, sq_complex_sqrt_ofReal]
      _ = ((α ^ 2 * (α ^ 2 + δ) / 4 : ℝ) : ℂ) := by push_cast; ring
  rw [boussinesqResidual_def, hdt2_u, hdx2_outer, het, hat_sq]
  simp only [ax]
  push_cast
  ring

/-- Alice field `a(x, t)` of the perturbed Alice–Bob Boussinesq soliton solution. -/
def abBoussinesqSolitonA (α δ s ν : ℝ) (x t : ℝ) : ℂ :=
  boussinesqOneSoliton α δ s x t -
    (ν : ℂ) * Complex.sinh (boussinesqPhase α δ s x t / 2) ^ 4 *
      Complex.csch (boussinesqPhase α δ s x t) ^ 3

/-- Definitional unfolding of `abBoussinesqSolitonA`. -/
theorem abBoussinesqSolitonA_def (α δ s ν : ℝ) (x t : ℝ) :
    abBoussinesqSolitonA α δ s ν x t =
      boussinesqOneSoliton α δ s x t -
        (ν : ℂ) * Complex.sinh (boussinesqPhase α δ s x t / 2) ^ 4 *
          Complex.csch (boussinesqPhase α δ s x t) ^ 3 := rfl

/-- Bob partner field `b(x, t) = a(-x, -t)` of the perturbed Alice–Bob Boussinesq soliton. -/
def abBoussinesqSolitonB (α δ s ν : ℝ) (x t : ℝ) : ℂ := abBoussinesqSolitonA α δ s ν (-x) (-t)

/-- Definitional unfolding of `abBoussinesqSolitonB`. -/
theorem abBoussinesqSolitonB_def (α δ s ν : ℝ) (x t : ℝ) :
    abBoussinesqSolitonB α δ s ν x t = abBoussinesqSolitonA α δ s ν (-x) (-t) := rfl

private lemma sinh_div_eight_cosh_cube (z : ℂ) :
    Complex.sinh z / (8 * Complex.cosh z ^ 3) =
      (1 / 8 : ℂ) * Complex.sech z ^ 2 * Complex.tanh z := by
  rw [Complex.sech_def, Complex.tanh_eq_sinh_div_cosh]
  by_cases hc : Complex.cosh z = 0
  · simp [hc]
  · field_simp [hc]

/-- Rewrites `abBoussinesqSolitonA` in hyperbolic secant/tangent form
`(α^2 / 2) sech(η)^2 - (ν / 8) sech(η)^2 tanh(η)` for all real parameters and coordinates. -/
theorem abBoussinesqSolitonA_eq_sech_tanh (α δ s ν x t : ℝ) :
    abBoussinesqSolitonA α δ s ν x t =
      (α ^ 2 / 2 : ℂ) * Complex.sech (boussinesqPhase α δ s x t / 2) ^ 2 -
        (ν / 8 : ℂ) * Complex.sech (boussinesqPhase α δ s x t / 2) ^ 2 *
          Complex.tanh (boussinesqPhase α δ s x t / 2) := by
  rw [abBoussinesqSolitonA_def, boussinesqOneSoliton_eq_sech_sq, mul_assoc,
    Complex.sinh_half_pow_four_mul_csch_pow_three, sinh_div_eight_cosh_cube]
  ring

/-- Expresses `abBoussinesqSolitonB` as `boussinesqOneSoliton + (ν / 8) sech(η)^2 tanh(η)`. -/
theorem abBoussinesqSolitonB_eq (α δ s ν x t : ℝ) :
    abBoussinesqSolitonB α δ s ν x t =
      boussinesqOneSoliton α δ s x t +
        (ν / 8 : ℂ) * Complex.sech (boussinesqPhase α δ s x t / 2) ^ 2 *
          Complex.tanh (boussinesqPhase α δ s x t / 2) := by
  rw [abBoussinesqSolitonB_def, abBoussinesqSolitonA_eq_sech_tanh, boussinesqOneSoliton_eq_sech_sq]
  have hneg : boussinesqPhase α δ s (-x) (-t) / 2 = -(boussinesqPhase α δ s x t / 2) := by
    simp only [boussinesqPhase_def]; push_cast; ring
  rw [hneg, Complex.sech_neg, Complex.tanh_neg]
  ring

/-- Parameter absorption for directional-derivative perturbations around `boussinesqOneSoliton`
(`arXiv:2112.12206v1`, line 406): when `0 ≤ α^2 + δ` and `cosh(θ / 2) ≠ 0`, setting
`ν = 4 ε α^3 (c₁ + s c₂ √(α^2 + δ))` identifies `u + ε (c₁ u_x + c₂ u_t)` with
`abBoussinesqSolitonA α δ s ν`. -/
theorem boussinesqOneSoliton_add_directional_pert_eq_abBoussinesqSolitonA
    {α δ s : ℝ} (hreg : 0 ≤ α ^ 2 + δ) (c₁ c₂ ε x t : ℝ)
    (hcosh : Complex.cosh (boussinesqPhase α δ s x t / 2) ≠ 0) :
    let u := boussinesqOneSoliton α δ s
    let ν : ℝ := 4 * ε * α ^ 3 * (c₁ + s * c₂ * Real.sqrt (α ^ 2 + δ))
    u x t + (ε : ℂ) * ((c₁ : ℂ) * dxB u x t + (c₂ : ℂ) * dtB u x t) =
      abBoussinesqSolitonA α δ s ν x t := by
  intro u ν
  set ax : ℂ := (α / 2 : ℂ)
  set bx : ℂ := (s : ℂ) * (α : ℂ) * Complex.sqrt ((α ^ 2 + δ : ℝ) : ℂ) * (t : ℂ) / 2
  set at_ : ℂ := (s : ℂ) * (α : ℂ) * Complex.sqrt ((α ^ 2 + δ : ℝ) : ℂ) / 2
  set bt : ℂ := (α : ℂ) * (x : ℂ) / 2
  have hpx : ∀ y : ℝ, boussinesqPhase α δ s y t / 2 = ax * y + bx := fun y ↦ by
    simp only [boussinesqPhase_def, ax, bx]; ring
  have hpt : ∀ r : ℝ, boussinesqPhase α δ s x r / 2 = at_ * r + bt := fun r ↦ by
    simp only [boussinesqPhase_def, at_, bt]; ring
  have huy : (fun y : ℝ ↦ u y t) =
      fun y : ℝ ↦ (α ^ 2 / 2 : ℂ) * Complex.sech (ax * y + bx) ^ 2 := by
    ext y; simp only [u]; rw [boussinesqOneSoliton_eq_sech_sq, hpx y]
  have hut : (fun r : ℝ ↦ u x r) =
      fun r : ℝ ↦ (α ^ 2 / 2 : ℂ) * Complex.sech (at_ * r + bt) ^ 2 := by
    ext r; simp only [u]; rw [boussinesqOneSoliton_eq_sech_sq, hpt r]
  have hdx : dxB u x t =
      (α ^ 2 / 2 : ℂ) * (-2 * ax * Complex.sech (ax * x + bx) ^ 2 *
        Complex.tanh (ax * x + bx)) := by
    rw [dxB_def, huy,
      ((hasDerivAt_sech_sq_line ax bx (by simpa [hpx x] using hcosh)).const_mul
        (α ^ 2 / 2 : ℂ)).deriv]
  have hdt : dtB u x t =
      (α ^ 2 / 2 : ℂ) * (-2 * at_ * Complex.sech (at_ * t + bt) ^ 2 *
        Complex.tanh (at_ * t + bt)) := by
    rw [dtB_def, hut,
      ((hasDerivAt_sech_sq_line at_ bt (by simpa [hpt t] using hcosh)).const_mul
        (α ^ 2 / 2 : ℂ)).deriv]
  rw [← hpx x] at hdx
  rw [← hpt t] at hdt
  rw [abBoussinesqSolitonA_eq_sech_tanh, hdx, hdt]
  have hu_val : u x t = (α ^ 2 / 2 : ℂ) * Complex.sech (boussinesqPhase α δ s x t / 2) ^ 2 := by
    simp only [u]; rw [boussinesqOneSoliton_eq_sech_sq]
  rw [hu_val]
  simp only [ν, ax, at_, complex_sqrt_ofReal_of_nonneg hreg]
  push_cast
  ring

private lemma contDiff_ofReal_line (a b : ℂ) : ContDiff ℝ ⊤ (fun y : ℝ ↦ a * (y : ℂ) + b) := by
  have h : (fun y : ℝ ↦ a * (y : ℂ) + b) = fun y : ℝ ↦ a • Complex.ofRealCLM y + b := by
    ext y; simp [smul_eq_mul]
  rw [h]; exact (Complex.ofRealCLM.contDiff.const_smul a).add contDiff_const

private lemma contDiff_ofReal_plane (a b c : ℂ) :
    ContDiff ℝ ⊤ (fun q : ℝ × ℝ ↦ a * (q.1 : ℂ) + b * (q.2 : ℂ) + c) := by
  have h : (fun q : ℝ × ℝ ↦ a * (q.1 : ℂ) + b * (q.2 : ℂ) + c) =
      fun q : ℝ × ℝ ↦ a • Complex.ofRealCLM q.1 + b • Complex.ofRealCLM q.2 + c := by
    ext q; simp [smul_eq_mul]
  rw [h]
  exact ((Complex.ofRealCLM.contDiff.comp contDiff_fst).const_smul a |>.add
    ((Complex.ofRealCLM.contDiff.comp contDiff_snd).const_smul b)).add contDiff_const

private lemma contDiffAt_sech_tanh_comb (c₁ c₂ : ℂ) {z : ℂ} (hz : Complex.cosh z ≠ 0) :
    ContDiffAt ℝ ⊤
      (fun w : ℂ ↦ c₁ * Complex.sech w ^ 2 + c₂ * Complex.sech w ^ 2 * Complex.tanh w) z := by
  let U : Set ℂ := {w : ℂ | Complex.cosh w ≠ 0}
  have hd : DifferentiableOn ℂ
      (fun w : ℂ ↦ c₁ * Complex.sech w ^ 2 + c₂ * Complex.sech w ^ 2 * Complex.tanh w) U := by
    intro w hw
    have hs : DifferentiableAt ℂ Complex.sech w := (Complex.hasDerivAt_sech hw).differentiableAt
    have ht : DifferentiableAt ℂ Complex.tanh w := (Complex.hasDerivAt_tanh hw).differentiableAt
    exact (((hs.pow 2).const_mul c₁).add (((hs.pow 2).const_mul c₂).mul ht)).differentiableWithinAt
  exact ((hd.analyticOnNhd
    (isOpen_ne.preimage Complex.continuous_cosh) z hz).contDiffAt).restrict_scalars ℝ

private lemma contDiff_sech_tanh_line (c₁ c₂ a b : ℂ)
    (h : ∀ x : ℝ, Complex.cosh (a * x + b) ≠ 0) :
    ContDiff ℝ ⊤
      (fun y : ℝ ↦ c₁ * Complex.sech (a * y + b) ^ 2 +
        c₂ * Complex.sech (a * y + b) ^ 2 * Complex.tanh (a * y + b)) :=
  contDiff_iff_contDiffAt.mpr fun x ↦
    (contDiffAt_sech_tanh_comb c₁ c₂ (h x)).comp x (contDiff_ofReal_line a b).contDiffAt

private lemma contDiffAt_sech_tanh_plane (c₁ c₂ a b c : ℂ) {p : ℝ × ℝ}
    (hp : Complex.cosh (a * p.1 + b * p.2 + c) ≠ 0) :
    ContDiffAt ℝ ⊤
      (fun q : ℝ × ℝ ↦ c₁ * Complex.sech (a * q.1 + b * q.2 + c) ^ 2 +
        c₂ * Complex.sech (a * q.1 + b * q.2 + c) ^ 2 *
          Complex.tanh (a * q.1 + b * q.2 + c)) p :=
  (contDiffAt_sech_tanh_comb c₁ c₂ hp).comp p (contDiff_ofReal_plane a b c).contDiffAt

private lemma contDiff_sech_tanh_plane (c₁ c₂ a b c : ℂ)
    (h : ∀ p : ℝ × ℝ, Complex.cosh (a * p.1 + b * p.2 + c) ≠ 0) :
    ContDiff ℝ ⊤
      (fun q : ℝ × ℝ ↦ c₁ * Complex.sech (a * q.1 + b * q.2 + c) ^ 2 +
        c₂ * Complex.sech (a * q.1 + b * q.2 + c) ^ 2 *
          Complex.tanh (a * q.1 + b * q.2 + c)) :=
  contDiff_iff_contDiffAt.mpr fun p ↦ contDiffAt_sech_tanh_plane c₁ c₂ a b c (h p)

private lemma dirDeriv_uncurry_dxB {F : ℝ × ℝ → ℂ} {x t : ℝ} (hF : ContDiffAt ℝ 1 F (x, t)) :
    deriv (fun y ↦ F (y, t)) x = fderiv ℝ F (x, t) (1, 0) := by
  have hline : HasDerivAt (fun y : ℝ ↦ (y, t)) (1, 0) x :=
    (hasDerivAt_id x).prodMk (hasDerivAt_const x t)
  exact ((hF.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt x hline).deriv

/-- Verifies that `(abBoussinesqSolitonA, abBoussinesqSolitonB)` solves the nonlocal
Alice–Bob Boussinesq equation whenever `s^2 = 1` and `cosh(θ / 2) ≠ 0`. -/
theorem isABBoussinesqSol_abBoussinesqSoliton {α δ s ν x t : ℝ} (hs : s ^ 2 = 1)
    (hcosh : Complex.cosh (boussinesqPhase α δ s x t / 2) ≠ 0) :
    abBoussinesqResidual δ (abBoussinesqSolitonA α δ s ν)
      (abBoussinesqSolitonB α δ s ν) x t = 0 := by
  by_cases hα : α = 0
  · subst hα
    have ha0 : abBoussinesqSolitonA 0 δ s ν = fun _ _ ↦ 0 := by
      ext y r; rw [abBoussinesqSolitonA_eq_sech_tanh]
      have hp : boussinesqPhase 0 δ s y r / 2 = 0 := by simp [boussinesqPhase_def]
      simp [hp]
    have hb0 : abBoussinesqSolitonB 0 δ s ν = fun _ _ ↦ 0 := by
      ext y r; rw [abBoussinesqSolitonB_def, ha0]
    rw [ha0, hb0, abBoussinesqResidual_def]
    simp [dtB2_def, dtB_def, dxB2_def, dxB_def]
  · obtain ⟨u, hu_def⟩ : ∃ u : ℝ → ℝ → ℂ, u = boussinesqOneSoliton α δ s := ⟨_, rfl⟩
    set a_ : ℂ := (α / 2 : ℂ)
    set b_ : ℂ := (s : ℂ) * (α : ℂ) * Complex.sqrt ((α ^ 2 + δ : ℝ) : ℂ) / 2
    set c₁ : ℂ := 1 / (4 * (α : ℂ) ^ 3)
    set σ : ℝ → ℝ → ℂ := fun y r ↦ c₁ * dxB u y r
    have hphase_eq : ∀ y r : ℝ, boussinesqPhase α δ s y r / 2 = a_ * y + b_ * r + 0 := fun y r ↦ by
      simp only [boussinesqPhase_def, a_, b_]; ring
    have hopen : IsOpen {q : ℝ × ℝ | Complex.cosh (boussinesqPhase α δ s q.1 q.2 / 2) ≠ 0} :=
      isOpen_ne.preimage (Complex.continuous_cosh.comp
        (by simpa only [hphase_eq] using (contDiff_ofReal_plane a_ b_ 0).continuous))
    have hu_cd_at : ∀ q ∈ {q : ℝ × ℝ | Complex.cosh (boussinesqPhase α δ s q.1 q.2 / 2) ≠ 0},
        ContDiffAt ℝ ⊤ (Function.uncurry u) q := by
      intro q hq
      have heq : Function.uncurry u = fun r : ℝ × ℝ ↦
          (α ^ 2 / 2 : ℂ) * Complex.sech (a_ * r.1 + b_ * r.2 + 0) ^ 2 +
            0 * Complex.sech (a_ * r.1 + b_ * r.2 + 0) ^ 2 *
              Complex.tanh (a_ * r.1 + b_ * r.2 + 0) := by
        ext r; rw [Function.uncurry, hu_def, boussinesqOneSoliton_eq_sech_sq, hphase_eq]; ring
      rw [heq]
      exact contDiffAt_sech_tanh_plane (α ^ 2 / 2) 0 a_ b_ 0 (by simpa [hphase_eq] using hq)
    have hu_cd : ContDiffAt ℝ ⊤ (Function.uncurry u) (x, t) := hu_cd_at (x, t) hcosh
    have hσ_cd : ContDiffAt ℝ ⊤ (Function.uncurry σ) (x, t) := by
      have hev : Function.uncurry σ =ᶠ[𝓝 (x, t)]
          fun q ↦ c₁ * fderiv ℝ (Function.uncurry u) q (1, 0) := by
        filter_upwards [hopen.mem_nhds hcosh] with q hq
        have hdxq : dxB u q.1 q.2 = fderiv ℝ (Function.uncurry u) q (1, 0) := by
          rw [dxB_def]; exact dirDeriv_uncurry_dxB ((hu_cd_at q hq).of_le (by norm_num))
        simp only [Function.uncurry, σ, hdxq]
      have hdd : ContDiffAt ℝ ⊤ (fun q ↦ fderiv ℝ (Function.uncurry u) q (1, 0)) (x, t) :=
        (hu_cd.fderiv_right (m := ⊤) le_rfl).clm_apply contDiffAt_const
      exact (contDiffAt_const.mul hdd).congr_of_eventuallyEq hev
    have hσ_val : ∀ q ∈ {q : ℝ × ℝ | Complex.cosh (boussinesqPhase α δ s q.1 q.2 / 2) ≠ 0},
        σ q.1 q.2 = -(1 / 8 : ℂ) * Complex.sech (boussinesqPhase α δ s q.1 q.2 / 2) ^ 2 *
          Complex.tanh (boussinesqPhase α δ s q.1 q.2 / 2) := by
      intro q hq
      set bx : ℂ := b_ * (q.2 : ℂ) + 0
      have hpx : ∀ y : ℝ, boussinesqPhase α δ s y q.2 / 2 = a_ * y + bx := fun y ↦ by
        rw [hphase_eq]; ring
      have hq' : Complex.cosh (a_ * q.1 + bx) ≠ 0 := by simpa [hpx q.1] using hq
      have huy : (fun y : ℝ ↦ u y q.2) =
          fun y : ℝ ↦ (α ^ 2 / 2 : ℂ) * Complex.sech (a_ * y + bx) ^ 2 := by
        ext y; rw [hu_def, boussinesqOneSoliton_eq_sech_sq, hpx y]
      have hdx : dxB u q.1 q.2 =
          (α ^ 2 / 2 : ℂ) * (-2 * a_ * Complex.sech (a_ * q.1 + bx) ^ 2 *
            Complex.tanh (a_ * q.1 + bx)) := by
        rw [dxB_def, huy,
          ((hasDerivAt_sech_sq_line a_ bx hq').const_mul (α ^ 2 / 2 : ℂ)).deriv]
      have hαc : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα
      rw [← hpx q.1] at hdx
      simp only [σ, c₁, hdx, a_]
      field_simp [hαc]
      ring
    have ha_ev : (fun y ↦ abBoussinesqSolitonA α δ s ν y t) =ᶠ[𝓝 x]
        fun y ↦ u y t + (ν : ℂ) * σ y t := by
      have hline : ContinuousAt (fun y : ℝ ↦ (y, t)) x := by fun_prop
      filter_upwards [hline.eventually (hopen.mem_nhds hcosh)] with y hy
      rw [abBoussinesqSolitonA_eq_sech_tanh, ← boussinesqOneSoliton_eq_sech_sq, ← hu_def,
        hσ_val (y, t) hy]; ring
    have hb_ev : (fun y ↦ abBoussinesqSolitonB α δ s ν y t) =ᶠ[𝓝 x]
        fun y ↦ u y t - (ν : ℂ) * σ y t := by
      have hline : ContinuousAt (fun y : ℝ ↦ (y, t)) x := by fun_prop
      filter_upwards [hline.eventually (hopen.mem_nhds hcosh)] with y hy
      rw [abBoussinesqSolitonB_eq, ← hu_def, hσ_val (y, t) hy]; ring
    have ha_t_ev : (fun r ↦ abBoussinesqSolitonA α δ s ν x r) =ᶠ[𝓝 t]
        fun r ↦ u x r + (ν : ℂ) * σ x r := by
      have hline : ContinuousAt (fun r : ℝ ↦ (x, r)) t := by fun_prop
      filter_upwards [hline.eventually (hopen.mem_nhds hcosh)] with r hr
      rw [abBoussinesqSolitonA_eq_sech_tanh, ← boussinesqOneSoliton_eq_sech_sq, ← hu_def,
        hσ_val (x, r) hr]; ring
    have hres_eq : abBoussinesqResidual δ (abBoussinesqSolitonA α δ s ν)
        (abBoussinesqSolitonB α δ s ν) x t =
        abBoussinesqResidual δ (fun y r ↦ u y r + (ν : ℂ) * σ y r)
          (fun y r ↦ u y r - (ν : ℂ) * σ y r) x t := by
      have hdx2_ev : (fun y ↦ dxB2 (abBoussinesqSolitonA α δ s ν) y t) =ᶠ[𝓝 x]
          fun y ↦ dxB2 (fun z r ↦ u z r + (ν : ℂ) * σ z r) y t :=
        Filter.Eventually.mono ha_ev.eventuallyEq_nhds fun _ hy ↦ eventuallyEq_deriv_deriv_sol hy
      have hspatial_ev : (fun y ↦ (9 / 4 : ℂ) * abBoussinesqSolitonA α δ s ν y t ^ 2 +
            (3 / 2 : ℂ) * abBoussinesqSolitonA α δ s ν y t * abBoussinesqSolitonB α δ s ν y t -
            (3 / 4 : ℂ) * abBoussinesqSolitonB α δ s ν y t ^ 2 +
            δ * abBoussinesqSolitonA α δ s ν y t + dxB2 (abBoussinesqSolitonA α δ s ν) y t) =ᶠ[𝓝 x]
          fun y ↦ (9 / 4 : ℂ) * (u y t + (ν : ℂ) * σ y t) ^ 2 +
            (3 / 2 : ℂ) * (u y t + (ν : ℂ) * σ y t) * (u y t - (ν : ℂ) * σ y t) -
            (3 / 4 : ℂ) * (u y t - (ν : ℂ) * σ y t) ^ 2 +
            δ * (u y t + (ν : ℂ) * σ y t) + dxB2 (fun z r ↦ u z r + (ν : ℂ) * σ z r) y t := by
        filter_upwards [ha_ev, hb_ev, hdx2_ev] with y hya hyb hydx
        rw [hya, hyb, hydx]
      have hdt2_eq : dtB2 (abBoussinesqSolitonA α δ s ν) x t =
          dtB2 (fun y r ↦ u y r + (ν : ℂ) * σ y r) x t :=
        eventuallyEq_deriv_deriv_sol ha_t_ev
      have hdx2_eq : dxB2 (fun y s_1 ↦
            (9 / 4 : ℂ) * abBoussinesqSolitonA α δ s ν y s_1 ^ 2 +
              (3 / 2 : ℂ) * abBoussinesqSolitonA α δ s ν y s_1 *
                abBoussinesqSolitonB α δ s ν y s_1 -
              (3 / 4 : ℂ) * abBoussinesqSolitonB α δ s ν y s_1 ^ 2 +
              δ * abBoussinesqSolitonA α δ s ν y s_1 +
              dxB2 (abBoussinesqSolitonA α δ s ν) y s_1) x t =
          dxB2 (fun y r ↦
            (9 / 4 : ℂ) * (u y r + (ν : ℂ) * σ y r) ^ 2 +
              (3 / 2 : ℂ) * (u y r + (ν : ℂ) * σ y r) * (u y r - (ν : ℂ) * σ y r) -
              (3 / 4 : ℂ) * (u y r - (ν : ℂ) * σ y r) ^ 2 +
              δ * (u y r + (ν : ℂ) * σ y r) +
              dxB2 (fun z w ↦ u z w + (ν : ℂ) * σ z w) y r) x t :=
        eventuallyEq_deriv_deriv_sol hspatial_ev
      rw [abBoussinesqResidual_def, abBoussinesqResidual_def, hdt2_eq, hdx2_eq]
    have hline_x : ContDiffAt ℝ 4 (fun y : ℝ ↦ (y, t)) x :=
      (contDiffAt_id).prodMk contDiffAt_const
    have hline_t : ContDiffAt ℝ 2 (fun r : ℝ ↦ (x, r)) t :=
      contDiffAt_const.prodMk contDiffAt_id
    have hux4 : ContDiffAt ℝ 4 (fun y ↦ u y t) x :=
      ContDiffAt.comp (g := Function.uncurry u) x (hu_cd.of_le (by norm_num)) hline_x
    have hσx4 : ContDiffAt ℝ 4 (fun y ↦ σ y t) x :=
      ContDiffAt.comp (g := Function.uncurry σ) x (hσ_cd.of_le (by norm_num)) hline_x
    have hut2 : ContDiffAt ℝ 2 (fun r ↦ u x r) t :=
      ContDiffAt.comp (g := Function.uncurry u) t (hu_cd.of_le (by norm_num)) hline_t
    have hσt2 : ContDiffAt ℝ 2 (fun r ↦ σ x r) t :=
      ContDiffAt.comp (g := Function.uncurry σ) t (hσ_cd.of_le (by norm_num)) hline_t
    have hdx_res : dxB (boussinesqResidual δ u) x t = 0 := by
      have hline : ContinuousAt (fun y : ℝ ↦ (y, t)) x := by fun_prop
      have hev_zero : (fun y ↦ boussinesqResidual δ u y t) =ᶠ[𝓝 x] fun _ ↦ (0 : ℂ) := by
        filter_upwards [hline.eventually (hopen.mem_nhds hcosh)] with y hy
        rw [hu_def]; exact isBoussinesqSol_boussinesqOneSoliton hs hy
      rw [dxB_def, hev_zero.deriv_eq, deriv_const]
    have hres_u : boussinesqResidual δ u x t = 0 := by
      rw [hu_def]; exact isBoussinesqSol_boussinesqOneSoliton hs hcosh
    rw [hres_eq, abBoussinesqResidual_add_smul hux4 hσx4 hut2 hσt2 (ν : ℂ), hres_u]
    have hlin := boussinesqLinResidual_directional_deriv_at (δ := δ)
      (hu_cd.of_le (by norm_num)) c₁ 0
    have hlin' : boussinesqLinResidual δ u σ x t =
        c₁ * dxB (boussinesqResidual δ u) x t + 0 * dtB (boussinesqResidual δ u) x t := by
      simpa [σ] using hlin
    rw [hlin', hdx_res]
    ring

/-! ### Subcritical real regime (`0 ≤ α^2 + δ`) -/

/-- In the subcritical regime `0 ≤ α^2 + δ`, `cosh(θ / 2)` never vanishes on `ℝ × ℝ`. -/
theorem cosh_boussinesqPhase_half_ne_zero_of_nonneg {α δ s : ℝ} (hreg : 0 ≤ α ^ 2 + δ)
    (x t : ℝ) : Complex.cosh (boussinesqPhase α δ s x t / 2) ≠ 0 := by
  apply Complex.cosh_ne_zero_of_cos_im_ne_zero
  have hre : boussinesqPhase α δ s x t / 2 =
      (((α * x + s * α * Real.sqrt (α ^ 2 + δ) * t) / 2 : ℝ) : ℂ) := by
    simp only [boussinesqPhase_def, complex_sqrt_ofReal_of_nonneg hreg]; push_cast; ring
  rw [hre, Complex.ofReal_im]
  simp

/-- Global Boussinesq one-soliton solution in the subcritical regime `0 ≤ α^2 + δ`. -/
theorem isBoussinesqSol_boussinesqOneSoliton_of_nonneg {α δ s : ℝ} (hs : s ^ 2 = 1)
    (hreg : 0 ≤ α ^ 2 + δ) : IsBoussinesqSol δ (boussinesqOneSoliton α δ s) :=
  fun x t ↦ isBoussinesqSol_boussinesqOneSoliton hs
    (cosh_boussinesqPhase_half_ne_zero_of_nonneg hreg x t)

/-- Global Alice–Bob Boussinesq soliton solution in the subcritical regime `0 ≤ α^2 + δ`. -/
theorem isABBoussinesqSol_abBoussinesqSoliton_of_nonneg {α δ s ν : ℝ} (hs : s ^ 2 = 1)
    (hreg : 0 ≤ α ^ 2 + δ) : IsABBoussinesqSol δ (abBoussinesqSolitonA α δ s ν) :=
  fun x t ↦ isABBoussinesqSol_abBoussinesqSoliton hs
    (cosh_boussinesqPhase_half_ne_zero_of_nonneg hreg x t)

/-- Global joint smoothness of `abBoussinesqSolitonA` in the subcritical regime `0 ≤ α^2 + δ`. -/
theorem contDiff_abBoussinesqSolitonA_of_nonneg {α δ s ν : ℝ} (hreg : 0 ≤ α ^ 2 + δ) :
    ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ abBoussinesqSolitonA α δ s ν p.1 p.2) := by
  set a_ : ℂ := ((α / 2 : ℝ) : ℂ)
  set b_ : ℂ := ((s * α * Real.sqrt (α ^ 2 + δ) / 2 : ℝ) : ℂ)
  have hphase : ∀ q : ℝ × ℝ,
      boussinesqPhase α δ s q.1 q.2 / 2 = a_ * q.1 + b_ * q.2 + 0 := fun q ↦ by
    simp only [boussinesqPhase_def, complex_sqrt_ofReal_of_nonneg hreg, a_, b_]; push_cast; ring
  have hp : ∀ q : ℝ × ℝ, Complex.cosh (a_ * q.1 + b_ * q.2 + 0) ≠ 0 := fun q ↦ by
    rw [← hphase q]; exact cosh_boussinesqPhase_half_ne_zero_of_nonneg hreg q.1 q.2
  have heq : (fun q : ℝ × ℝ ↦ abBoussinesqSolitonA α δ s ν q.1 q.2) =
      fun q : ℝ × ℝ ↦ (α ^ 2 / 2 : ℂ) * Complex.sech (a_ * q.1 + b_ * q.2 + 0) ^ 2 +
        (-(ν / 8 : ℂ)) * Complex.sech (a_ * q.1 + b_ * q.2 + 0) ^ 2 *
          Complex.tanh (a_ * q.1 + b_ * q.2 + 0) := by
    ext q; rw [abBoussinesqSolitonA_eq_sech_tanh, hphase q]; ring
  rw [heq]; exact contDiff_sech_tanh_plane (α ^ 2 / 2) (-(ν / 8)) a_ b_ 0 hp

/-- Global joint smoothness of `abBoussinesqSolitonB` in the subcritical regime `0 ≤ α^2 + δ`. -/
theorem contDiff_abBoussinesqSolitonB_of_nonneg {α δ s ν : ℝ} (hreg : 0 ≤ α ^ 2 + δ) :
    ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ abBoussinesqSolitonB α δ s ν p.1 p.2) := by
  set a_ : ℂ := ((-α / 2 : ℝ) : ℂ)
  set b_ : ℂ := ((-(s * α * Real.sqrt (α ^ 2 + δ) / 2) : ℝ) : ℂ)
  have hphase : ∀ q : ℝ × ℝ,
      boussinesqPhase α δ s (-q.1) (-q.2) / 2 = a_ * q.1 + b_ * q.2 + 0 := fun q ↦ by
    simp only [boussinesqPhase_def, complex_sqrt_ofReal_of_nonneg hreg, a_, b_]; push_cast; ring
  have hp : ∀ q : ℝ × ℝ, Complex.cosh (a_ * q.1 + b_ * q.2 + 0) ≠ 0 := fun q ↦ by
    rw [← hphase q]; exact cosh_boussinesqPhase_half_ne_zero_of_nonneg hreg (-q.1) (-q.2)
  have heq : (fun q : ℝ × ℝ ↦ abBoussinesqSolitonB α δ s ν q.1 q.2) =
      fun q : ℝ × ℝ ↦ (α ^ 2 / 2 : ℂ) * Complex.sech (a_ * q.1 + b_ * q.2 + 0) ^ 2 +
        (-(ν / 8 : ℂ)) * Complex.sech (a_ * q.1 + b_ * q.2 + 0) ^ 2 *
          Complex.tanh (a_ * q.1 + b_ * q.2 + 0) := by
    ext q; rw [abBoussinesqSolitonB_def, abBoussinesqSolitonA_eq_sech_tanh, hphase q]; ring
  rw [heq]; exact contDiff_sech_tanh_plane (α ^ 2 / 2) (-(ν / 8)) a_ b_ 0 hp

/-- Real-valuedness of `abBoussinesqSolitonA` in the subcritical regime `0 ≤ α^2 + δ`. -/
theorem abBoussinesqSolitonA_im_eq_zero {α δ s ν : ℝ} (hreg : 0 ≤ α ^ 2 + δ) (x t : ℝ) :
    (abBoussinesqSolitonA α δ s ν x t).im = 0 := by
  set r : ℝ := (α * x + s * α * Real.sqrt (α ^ 2 + δ) * t) / 2
  have hη : boussinesqPhase α δ s x t / 2 = (r : ℂ) := by
    simp only [boussinesqPhase_def, complex_sqrt_ofReal_of_nonneg hreg, r]; push_cast; ring
  rw [abBoussinesqSolitonA_eq_sech_tanh, hη, ← Complex.ofReal_sech, ← Complex.ofReal_tanh]
  have hreal : ((α ^ 2 / 2 : ℂ) * (Real.sech r : ℂ) ^ 2 -
      (ν / 8 : ℂ) * (Real.sech r : ℂ) ^ 2 * (Real.tanh r : ℂ)) =
      (((α ^ 2 / 2) * Real.sech r ^ 2 - (ν / 8) * Real.sech r ^ 2 * Real.tanh r : ℝ) : ℂ) := by
    push_cast; ring
  rw [hreal, Complex.ofReal_im]

/-- Real-valuedness of `abBoussinesqSolitonB` in the subcritical regime `0 ≤ α^2 + δ`. -/
theorem abBoussinesqSolitonB_im_eq_zero {α δ s ν : ℝ} (hreg : 0 ≤ α ^ 2 + δ) (x t : ℝ) :
    (abBoussinesqSolitonB α δ s ν x t).im = 0 :=
  abBoussinesqSolitonA_im_eq_zero hreg (-x) (-t)

private lemma tendsto_norm_sech_tanh_line_atTop {a : ℝ} (ha : a ≠ 0) (b : ℂ)
    (hb : Real.cos b.im ≠ 0) (c₁ c₂ : ℂ) :
    Tendsto (fun x : ℝ ↦
      ‖c₁ * Complex.sech (a * x + b) ^ 2 +
        c₂ * Complex.sech (a * x + b) ^ 2 * Complex.tanh (a * x + b)‖) atTop (𝓝 0) := by
  set C₁ : ℝ := (4 / |Real.cos b.im|) ^ 2
  set C₂ : ℝ := Real.cosh 1 / |Real.cos b.im| + 8
  set M : ℝ := ‖c₁‖ * C₁ + ‖c₂‖ * C₁ * C₂
  have hexp : Tendsto (fun x : ℝ ↦ M * Real.exp (-|a * x + b.re|)) atTop (𝓝 0) := by
    have habs : Tendsto (fun x : ℝ ↦ |a * x + b.re|) atTop atTop := by
      rcases ha.lt_or_gt with ha_neg | ha_pos
      · exact tendsto_abs_atBot_atTop.comp
          ((tendsto_id.const_mul_atTop_of_neg ha_neg).atBot_add tendsto_const_nhds)
      · exact tendsto_abs_atTop_atTop.comp
          ((tendsto_id.const_mul_atTop ha_pos).atTop_add tendsto_const_nhds)
    simpa using (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp habs)).const_mul M
  refine squeeze_zero (fun x ↦ norm_nonneg _) (fun x ↦ ?_) hexp
  have hz : (a : ℂ) * x + b = ((a * x + b.re : ℝ) : ℂ) + (b.im : ℝ) * Complex.I := by
    apply Complex.ext <;> simp
  have hs : ‖Complex.sech ((a : ℂ) * x + b)‖ ≤
      (4 / |Real.cos b.im|) * Real.exp (-|a * x + b.re|) := by
    rw [hz]; exact Complex.norm_sech_add_le (a * x + b.re) b.im hb
  have ht : ‖Complex.tanh ((a : ℂ) * x + b)‖ ≤ C₂ := by
    rw [hz]; exact Complex.norm_tanh_add_le (a * x + b.re) b.im hb
  have hexp_le : Real.exp (-|a * x + b.re|) ^ 2 ≤ Real.exp (-|a * x + b.re|) := by
    have hle1 : Real.exp (-|a * x + b.re|) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by linarith [abs_nonneg (a * x + b.re)])
    calc Real.exp (-|a * x + b.re|) ^ 2
        = Real.exp (-|a * x + b.re|) * Real.exp (-|a * x + b.re|) := sq _
      _ ≤ 1 * Real.exp (-|a * x + b.re|) :=
          mul_le_mul_of_nonneg_right hle1 (Real.exp_pos _).le
      _ = Real.exp (-|a * x + b.re|) := one_mul _
  have hs2 : ‖Complex.sech ((a : ℂ) * x + b)‖ ^ 2 ≤ C₁ * Real.exp (-|a * x + b.re|) := by
    calc ‖Complex.sech ((a : ℂ) * x + b)‖ ^ 2
        ≤ ((4 / |Real.cos b.im|) * Real.exp (-|a * x + b.re|)) ^ 2 := by gcongr
      _ = C₁ * Real.exp (-|a * x + b.re|) ^ 2 := by rw [mul_pow]
      _ ≤ C₁ * Real.exp (-|a * x + b.re|) := by gcongr
  have hC1 : 0 ≤ C₁ := by positivity
  have hC2 : 0 ≤ C₂ := by positivity
  calc ‖c₁ * Complex.sech (a * x + b) ^ 2 +
          c₂ * Complex.sech (a * x + b) ^ 2 * Complex.tanh (a * x + b)‖
      ≤ ‖c₁ * Complex.sech (a * x + b) ^ 2‖ +
          ‖c₂ * Complex.sech (a * x + b) ^ 2 * Complex.tanh (a * x + b)‖ := norm_add_le _ _
    _ = ‖c₁‖ * ‖Complex.sech (a * x + b)‖ ^ 2 +
          ‖c₂‖ * ‖Complex.sech (a * x + b)‖ ^ 2 * ‖Complex.tanh (a * x + b)‖ := by
        simp only [norm_mul, norm_pow]
    _ ≤ ‖c₁‖ * (C₁ * Real.exp (-|a * x + b.re|)) +
          ‖c₂‖ * (C₁ * Real.exp (-|a * x + b.re|)) * C₂ := by gcongr
    _ = M * Real.exp (-|a * x + b.re|) := by ring

private lemma tendsto_norm_sech_tanh_line_atBot {a : ℝ} (ha : a ≠ 0) (b : ℂ)
    (hb : Real.cos b.im ≠ 0) (c₁ c₂ : ℂ) :
    Tendsto (fun x : ℝ ↦
      ‖c₁ * Complex.sech (a * x + b) ^ 2 +
        c₂ * Complex.sech (a * x + b) ^ 2 * Complex.tanh (a * x + b)‖) atBot (𝓝 0) := by
  have ht := (tendsto_norm_sech_tanh_line_atTop (neg_ne_zero.mpr ha) b hb c₁ c₂).comp
    tendsto_neg_atBot_atTop
  refine ht.congr fun x ↦ ?_
  dsimp only [Function.comp_def]
  push_cast
  ring_nf

private lemma abBoussinesqSolitonA_line_eq (α δ s ν t x : ℝ) :
    abBoussinesqSolitonA α δ s ν x t =
      (α ^ 2 / 2 : ℂ) * Complex.sech (((α / 2 : ℝ) : ℂ) * x +
          ((s : ℂ) * (α : ℂ) * Complex.sqrt ((α ^ 2 + δ : ℝ) : ℂ) * (t : ℂ) / 2)) ^ 2 +
        (-(ν / 8 : ℂ)) * Complex.sech (((α / 2 : ℝ) : ℂ) * x +
          ((s : ℂ) * (α : ℂ) * Complex.sqrt ((α ^ 2 + δ : ℝ) : ℂ) * (t : ℂ) / 2)) ^ 2 *
          Complex.tanh (((α / 2 : ℝ) : ℂ) * x +
          ((s : ℂ) * (α : ℂ) * Complex.sqrt ((α ^ 2 + δ : ℝ) : ℂ) * (t : ℂ) / 2)) := by
  rw [abBoussinesqSolitonA_eq_sech_tanh]
  have hp : boussinesqPhase α δ s x t / 2 =
      ((α / 2 : ℝ) : ℂ) * x +
        ((s : ℂ) * (α : ℂ) * Complex.sqrt ((α ^ 2 + δ : ℝ) : ℂ) * (t : ℂ) / 2) := by
    simp only [boussinesqPhase_def]; push_cast; ring
  rw [hp]
  ring

private lemma im_shift_of_nonneg {α δ s t : ℝ} (hreg : 0 ≤ α ^ 2 + δ) :
    ((s : ℂ) * (α : ℂ) * Complex.sqrt ((α ^ 2 + δ : ℝ) : ℂ) * (t : ℂ) / 2).im = 0 := by
  have hre : (s : ℂ) * (α : ℂ) * Complex.sqrt ((α ^ 2 + δ : ℝ) : ℂ) * (t : ℂ) / 2 =
      (((s * α * Real.sqrt (α ^ 2 + δ) * t / 2 : ℝ) : ℂ)) := by
    rw [complex_sqrt_ofReal_of_nonneg hreg]; push_cast; ring
  rw [hre, Complex.ofReal_im]

private lemma norm_abBoussinesqSolitonB_eq (α δ s ν t : ℝ) :
    (fun x ↦ ‖abBoussinesqSolitonB α δ s ν x t‖) =
      (fun x ↦ ‖abBoussinesqSolitonA α δ s ν x (-t)‖) ∘ Neg.neg := by
  ext x; simp [abBoussinesqSolitonB_def]

/-- Asymptotic decay `‖a(x, t)‖ → 0` as `x → +∞` in the subcritical regime `0 ≤ α^2 + δ`. -/
theorem tendsto_norm_abBoussinesqSolitonA_atTop_of_nonneg {α δ s ν : ℝ} (hα : α ≠ 0)
    (hreg : 0 ≤ α ^ 2 + δ) (t : ℝ) :
    Tendsto (fun x ↦ ‖abBoussinesqSolitonA α δ s ν x t‖) atTop (𝓝 0) := by
  simp_rw [abBoussinesqSolitonA_line_eq]
  refine tendsto_norm_sech_tanh_line_atTop (div_ne_zero hα two_ne_zero) _ ?_ _ _
  rw [im_shift_of_nonneg hreg, Real.cos_zero]
  exact one_ne_zero

/-- Asymptotic decay `‖a(x, t)‖ → 0` as `x → -∞` in the subcritical regime `0 ≤ α^2 + δ`. -/
theorem tendsto_norm_abBoussinesqSolitonA_atBot_of_nonneg {α δ s ν : ℝ} (hα : α ≠ 0)
    (hreg : 0 ≤ α ^ 2 + δ) (t : ℝ) :
    Tendsto (fun x ↦ ‖abBoussinesqSolitonA α δ s ν x t‖) atBot (𝓝 0) := by
  simp_rw [abBoussinesqSolitonA_line_eq]
  refine tendsto_norm_sech_tanh_line_atBot (div_ne_zero hα two_ne_zero) _ ?_ _ _
  rw [im_shift_of_nonneg hreg, Real.cos_zero]
  exact one_ne_zero

/-- Asymptotic decay `‖b(x, t)‖ → 0` as `x → +∞` in the subcritical regime `0 ≤ α^2 + δ`. -/
theorem tendsto_norm_abBoussinesqSolitonB_atTop_of_nonneg {α δ s ν : ℝ} (hα : α ≠ 0)
    (hreg : 0 ≤ α ^ 2 + δ) (t : ℝ) :
    Tendsto (fun x ↦ ‖abBoussinesqSolitonB α δ s ν x t‖) atTop (𝓝 0) := by
  rw [norm_abBoussinesqSolitonB_eq]
  exact (tendsto_norm_abBoussinesqSolitonA_atBot_of_nonneg hα hreg (-t)).comp
    tendsto_neg_atTop_atBot

/-- Asymptotic decay `‖b(x, t)‖ → 0` as `x → -∞` in the subcritical regime `0 ≤ α^2 + δ`. -/
theorem tendsto_norm_abBoussinesqSolitonB_atBot_of_nonneg {α δ s ν : ℝ} (hα : α ≠ 0)
    (hreg : 0 ≤ α ^ 2 + δ) (t : ℝ) :
    Tendsto (fun x ↦ ‖abBoussinesqSolitonB α δ s ν x t‖) atBot (𝓝 0) := by
  rw [norm_abBoussinesqSolitonB_eq]
  exact (tendsto_norm_abBoussinesqSolitonA_atTop_of_nonneg hα hreg (-t)).comp
    tendsto_neg_atBot_atTop

/-- Temporal asymptotic decay `‖a(x, t)‖ → 0` as `t → +∞` in the strictly subcritical regime
`0 < α^2 + δ` with `α ≠ 0` and `s^2 = 1`. -/
theorem tendsto_norm_abBoussinesqSolitonA_atTop_t_of_pos {α δ s ν : ℝ} (hα : α ≠ 0)
    (hs : s ^ 2 = 1) (hreg : 0 < α ^ 2 + δ) (x : ℝ) :
    Tendsto (fun t ↦ ‖abBoussinesqSolitonA α δ s ν x t‖) atTop (𝓝 0) := by
  set a_ : ℝ := s * α * Real.sqrt (α ^ 2 + δ) / 2
  have hs0 : s ≠ 0 := by intro h; rw [h] at hs; norm_num at hs
  have ha_ : a_ ≠ 0 :=
    div_ne_zero (mul_ne_zero (mul_ne_zero hs0 hα) (Real.sqrt_pos.mpr hreg).ne') two_ne_zero
  have hline : ∀ t : ℝ, abBoussinesqSolitonA α δ s ν x t =
      (α ^ 2 / 2 : ℂ) * Complex.sech ((a_ : ℂ) * t + ((α * x / 2 : ℝ) : ℂ)) ^ 2 +
        (-(ν / 8 : ℂ)) * Complex.sech ((a_ : ℂ) * t + ((α * x / 2 : ℝ) : ℂ)) ^ 2 *
          Complex.tanh ((a_ : ℂ) * t + ((α * x / 2 : ℝ) : ℂ)) := fun t ↦ by
    rw [abBoussinesqSolitonA_eq_sech_tanh]
    have hp : boussinesqPhase α δ s x t / 2 = (a_ : ℂ) * t + ((α * x / 2 : ℝ) : ℂ) := by
      simp only [boussinesqPhase_def, complex_sqrt_ofReal_of_nonneg hreg.le, a_]
      push_cast; ring
    rw [hp]; ring
  simp_rw [hline]
  refine tendsto_norm_sech_tanh_line_atTop ha_ _ ?_ _ _
  simp [Real.cos_zero]

/-- Temporal asymptotic decay `‖a(x, t)‖ → 0` as `t → -∞` in the strictly subcritical regime
`0 < α^2 + δ` with `α ≠ 0` and `s^2 = 1`. -/
theorem tendsto_norm_abBoussinesqSolitonA_atBot_t_of_pos {α δ s ν : ℝ} (hα : α ≠ 0)
    (hs : s ^ 2 = 1) (hreg : 0 < α ^ 2 + δ) (x : ℝ) :
    Tendsto (fun t ↦ ‖abBoussinesqSolitonA α δ s ν x t‖) atBot (𝓝 0) := by
  have heq : (fun t ↦ ‖abBoussinesqSolitonA α δ s ν x t‖) =
      (fun t ↦ ‖abBoussinesqSolitonA α δ (-s) ν x t‖) ∘ Neg.neg := by
    ext t; simp [abBoussinesqSolitonA_def, boussinesqOneSoliton_def, boussinesqPhase_def]
  rw [heq]
  have hs' : (-s) ^ 2 = 1 := by ring_nf; exact hs
  exact (tendsto_norm_abBoussinesqSolitonA_atTop_t_of_pos hα hs' hreg x).comp
    tendsto_neg_atBot_atTop

/-! ### Supercritical complex regime (`α^2 + δ < 0`) -/

private lemma boussinesqPhase_half_of_neg {α δ s x t : ℝ} (hreg : α ^ 2 + δ < 0) :
    boussinesqPhase α δ s x t / 2 =
      ((α * x / 2 : ℝ) : ℂ) +
        ((s * α * t * Real.sqrt (-(α ^ 2 + δ)) / 2 : ℝ) : ℂ) * Complex.I := by
  simp only [boussinesqPhase_def, complex_sqrt_ofReal_of_neg hreg]; push_cast; ring

/-- In the supercritical regime `α^2 + δ < 0`, `cosh(θ / 2)` never vanishes along `x ∈ ℝ`
whenever `cos(s α t √(-(α^2 + δ)) / 2) ≠ 0`. -/
theorem cosh_boussinesqPhase_half_ne_zero_of_neg {α δ s t : ℝ} (hreg : α ^ 2 + δ < 0)
    (hcos : Real.cos (s * α * t * Real.sqrt (-(α ^ 2 + δ)) / 2) ≠ 0) (x : ℝ) :
    Complex.cosh (boussinesqPhase α δ s x t / 2) ≠ 0 := by
  rw [boussinesqPhase_half_of_neg hreg]
  apply Complex.cosh_ne_zero_of_cos_im_ne_zero
  simpa using hcos

/-- Smoothness in `x` of `abBoussinesqSolitonA` in the supercritical regime `α^2 + δ < 0`
away from temporal resonances. -/
theorem contDiff_abBoussinesqSolitonA_of_neg {α δ s ν t : ℝ} (hreg : α ^ 2 + δ < 0)
    (hcos : Real.cos (s * α * t * Real.sqrt (-(α ^ 2 + δ)) / 2) ≠ 0) :
    ContDiff ℝ ⊤ (fun x : ℝ ↦ abBoussinesqSolitonA α δ s ν x t) := by
  set a_ : ℂ := ((α / 2 : ℝ) : ℂ)
  set b_ : ℂ := ((s * α * t * Real.sqrt (-(α ^ 2 + δ)) / 2 : ℝ) : ℂ) * Complex.I
  have hphase : ∀ y : ℝ, boussinesqPhase α δ s y t / 2 = a_ * y + b_ := fun y ↦ by
    simp only [boussinesqPhase_half_of_neg hreg, a_, b_]; push_cast; ring
  have hx : ∀ y : ℝ, Complex.cosh (a_ * y + b_) ≠ 0 := fun y ↦ by
    rw [← hphase y]; exact cosh_boussinesqPhase_half_ne_zero_of_neg hreg hcos y
  have heq : (fun y : ℝ ↦ abBoussinesqSolitonA α δ s ν y t) =
      fun y : ℝ ↦ (α ^ 2 / 2 : ℂ) * Complex.sech (a_ * y + b_) ^ 2 +
        (-(ν / 8 : ℂ)) * Complex.sech (a_ * y + b_) ^ 2 * Complex.tanh (a_ * y + b_) := by
    ext y; rw [abBoussinesqSolitonA_eq_sech_tanh, hphase y]; ring
  rw [heq]; exact contDiff_sech_tanh_line (α ^ 2 / 2) (-(ν / 8)) a_ b_ hx

private lemma cos_neg_shift_ne_zero {α δ s t : ℝ}
    (hcos : Real.cos (s * α * t * Real.sqrt (-(α ^ 2 + δ)) / 2) ≠ 0) :
    Real.cos (s * α * (-t) * Real.sqrt (-(α ^ 2 + δ)) / 2) ≠ 0 := by
  have hneg : s * α * (-t) * Real.sqrt (-(α ^ 2 + δ)) / 2 =
      -(s * α * t * Real.sqrt (-(α ^ 2 + δ)) / 2) := by ring
  rwa [hneg, Real.cos_neg]

/-- Smoothness in `x` of `abBoussinesqSolitonB` in the supercritical regime `α^2 + δ < 0`
away from temporal resonances. -/
theorem contDiff_abBoussinesqSolitonB_of_neg {α δ s ν t : ℝ} (hreg : α ^ 2 + δ < 0)
    (hcos : Real.cos (s * α * t * Real.sqrt (-(α ^ 2 + δ)) / 2) ≠ 0) :
    ContDiff ℝ ⊤ (fun x : ℝ ↦ abBoussinesqSolitonB α δ s ν x t) := by
  set a_ : ℂ := ((-α / 2 : ℝ) : ℂ)
  set b_ : ℂ := ((s * α * (-t) * Real.sqrt (-(α ^ 2 + δ)) / 2 : ℝ) : ℂ) * Complex.I
  have hphase : ∀ y : ℝ, boussinesqPhase α δ s (-y) (-t) / 2 = a_ * y + b_ := fun y ↦ by
    simp only [boussinesqPhase_half_of_neg hreg, a_, b_]; push_cast; ring
  have hx : ∀ y : ℝ, Complex.cosh (a_ * y + b_) ≠ 0 := fun y ↦ by
    rw [← hphase y]
    exact cosh_boussinesqPhase_half_ne_zero_of_neg hreg (cos_neg_shift_ne_zero hcos) (-y)
  have heq : (fun y : ℝ ↦ abBoussinesqSolitonB α δ s ν y t) =
      fun y : ℝ ↦ (α ^ 2 / 2 : ℂ) * Complex.sech (a_ * y + b_) ^ 2 +
        (-(ν / 8 : ℂ)) * Complex.sech (a_ * y + b_) ^ 2 * Complex.tanh (a_ * y + b_) := by
    ext y; rw [abBoussinesqSolitonB_def, abBoussinesqSolitonA_eq_sech_tanh, hphase y]; ring
  rw [heq]; exact contDiff_sech_tanh_line (α ^ 2 / 2) (-(ν / 8)) a_ b_ hx

private lemma im_shift_of_neg {α δ s t : ℝ} (hreg : α ^ 2 + δ < 0) :
    ((s : ℂ) * (α : ℂ) * Complex.sqrt ((α ^ 2 + δ : ℝ) : ℂ) * (t : ℂ) / 2).im =
      s * α * t * Real.sqrt (-(α ^ 2 + δ)) / 2 := by
  rw [complex_sqrt_ofReal_of_neg hreg]
  have heq : (s : ℂ) * (α : ℂ) * ((Real.sqrt (-(α ^ 2 + δ)) : ℂ) * Complex.I) * (t : ℂ) / 2 =
      ((s * α * t * Real.sqrt (-(α ^ 2 + δ)) / 2 : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [heq]; simp

/-- Asymptotic decay `‖a(x, t)‖ → 0` as `x → +∞` in the supercritical regime `α^2 + δ < 0`. -/
theorem tendsto_norm_abBoussinesqSolitonA_atTop_of_neg {α δ s ν t : ℝ} (hα : α ≠ 0)
    (hreg : α ^ 2 + δ < 0)
    (hcos : Real.cos (s * α * t * Real.sqrt (-(α ^ 2 + δ)) / 2) ≠ 0) :
    Tendsto (fun x ↦ ‖abBoussinesqSolitonA α δ s ν x t‖) atTop (𝓝 0) := by
  simp_rw [abBoussinesqSolitonA_line_eq]
  refine tendsto_norm_sech_tanh_line_atTop (div_ne_zero hα two_ne_zero) _ ?_ _ _
  rwa [im_shift_of_neg hreg]

/-- Asymptotic decay `‖a(x, t)‖ → 0` as `x → -∞` in the supercritical regime `α^2 + δ < 0`. -/
theorem tendsto_norm_abBoussinesqSolitonA_atBot_of_neg {α δ s ν t : ℝ} (hα : α ≠ 0)
    (hreg : α ^ 2 + δ < 0)
    (hcos : Real.cos (s * α * t * Real.sqrt (-(α ^ 2 + δ)) / 2) ≠ 0) :
    Tendsto (fun x ↦ ‖abBoussinesqSolitonA α δ s ν x t‖) atBot (𝓝 0) := by
  simp_rw [abBoussinesqSolitonA_line_eq]
  refine tendsto_norm_sech_tanh_line_atBot (div_ne_zero hα two_ne_zero) _ ?_ _ _
  rwa [im_shift_of_neg hreg]

/-- Asymptotic decay `‖b(x, t)‖ → 0` as `x → +∞` in the supercritical regime `α^2 + δ < 0`. -/
theorem tendsto_norm_abBoussinesqSolitonB_atTop_of_neg {α δ s ν t : ℝ} (hα : α ≠ 0)
    (hreg : α ^ 2 + δ < 0)
    (hcos : Real.cos (s * α * t * Real.sqrt (-(α ^ 2 + δ)) / 2) ≠ 0) :
    Tendsto (fun x ↦ ‖abBoussinesqSolitonB α δ s ν x t‖) atTop (𝓝 0) := by
  rw [norm_abBoussinesqSolitonB_eq]
  exact (tendsto_norm_abBoussinesqSolitonA_atBot_of_neg hα hreg
    (cos_neg_shift_ne_zero hcos)).comp tendsto_neg_atTop_atBot

/-- Asymptotic decay `‖b(x, t)‖ → 0` as `x → -∞` in the supercritical regime `α^2 + δ < 0`. -/
theorem tendsto_norm_abBoussinesqSolitonB_atBot_of_neg {α δ s ν t : ℝ} (hα : α ≠ 0)
    (hreg : α ^ 2 + δ < 0)
    (hcos : Real.cos (s * α * t * Real.sqrt (-(α ^ 2 + δ)) / 2) ≠ 0) :
    Tendsto (fun x ↦ ‖abBoussinesqSolitonB α δ s ν x t‖) atBot (𝓝 0) := by
  rw [norm_abBoussinesqSolitonB_eq]
  exact (tendsto_norm_abBoussinesqSolitonA_atTop_of_neg hα hreg
    (cos_neg_shift_ne_zero hcos)).comp tendsto_neg_atBot_atTop

/-- Explicit imaginary part of `abBoussinesqSolitonA α δ s ν 0 t` in the supercritical regime
`α^2 + δ < 0`, equaling `-ν sin θ / (8 cos^3 θ)` for `θ = s α t √(-(α^2 + δ)) / 2`. -/
theorem abBoussinesqSolitonA_zero_im {α δ s ν t : ℝ} (hreg : α ^ 2 + δ < 0) :
    (abBoussinesqSolitonA α δ s ν 0 t).im =
      -ν * Real.sin (s * α * t * Real.sqrt (-(α ^ 2 + δ)) / 2) /
        (8 * Real.cos (s * α * t * Real.sqrt (-(α ^ 2 + δ)) / 2) ^ 3) := by
  set θ : ℝ := s * α * t * Real.sqrt (-(α ^ 2 + δ)) / 2
  set c : ℝ := Real.cos θ
  set s_ : ℝ := Real.sin θ
  have hη : boussinesqPhase α δ s 0 t / 2 = (θ : ℂ) * Complex.I := by
    rw [boussinesqPhase_half_of_neg hreg]; simp [θ]
  have hcos : Complex.cos (θ : ℂ) = (c : ℂ) := (Complex.ofReal_cos θ).symm
  have hsin : Complex.sin (θ : ℂ) = (s_ : ℂ) := (Complex.ofReal_sin θ).symm
  rw [abBoussinesqSolitonA_eq_sech_tanh, hη, Complex.sech_def, Complex.tanh_eq_sinh_div_cosh,
    Complex.cosh_mul_I, Complex.sinh_mul_I, hcos, hsin]
  have hsplit : (α ^ 2 / 2 : ℂ) * (c : ℂ)⁻¹ ^ 2 -
      (ν / 8 : ℂ) * (c : ℂ)⁻¹ ^ 2 * (((s_ : ℂ) * Complex.I) / (c : ℂ)) =
      ((α ^ 2 / (2 * c ^ 2) : ℝ) : ℂ) +
        ((-ν * s_ / (8 * c ^ 3) : ℝ) : ℂ) * Complex.I := by
    push_cast; rw [inv_pow]; ring
  rw [hsplit, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

/-- Explicit imaginary part of `abBoussinesqSolitonB α δ s ν 0 t` in the supercritical regime
`α^2 + δ < 0`, equaling `ν sin θ / (8 cos^3 θ)` for `θ = s α t √(-(α^2 + δ)) / 2`. -/
theorem abBoussinesqSolitonB_zero_im {α δ s ν t : ℝ} (hreg : α ^ 2 + δ < 0) :
    (abBoussinesqSolitonB α δ s ν 0 t).im =
      ν * Real.sin (s * α * t * Real.sqrt (-(α ^ 2 + δ)) / 2) /
        (8 * Real.cos (s * α * t * Real.sqrt (-(α ^ 2 + δ)) / 2) ^ 3) := by
  rw [abBoussinesqSolitonB_def, neg_zero, abBoussinesqSolitonA_zero_im hreg]
  have hneg : s * α * (-t) * Real.sqrt (-(α ^ 2 + δ)) / 2 =
      -(s * α * t * Real.sqrt (-(α ^ 2 + δ)) / 2) := by ring
  rw [hneg, Real.sin_neg, Real.cos_neg]
  ring

/-- Non-realness of `abBoussinesqSolitonA α δ s ν 0 t` in the supercritical regime `α^2 + δ < 0`
whenever `ν ≠ 0`, `cos θ ≠ 0`, and `sin θ ≠ 0`. -/
theorem abBoussinesqSolitonA_zero_im_ne_zero {α δ s ν t : ℝ} (hreg : α ^ 2 + δ < 0)
    (hcos : Real.cos (s * α * t * Real.sqrt (-(α ^ 2 + δ)) / 2) ≠ 0)
    (hsin : Real.sin (s * α * t * Real.sqrt (-(α ^ 2 + δ)) / 2) ≠ 0)
    (hν : ν ≠ 0) :
    (abBoussinesqSolitonA α δ s ν 0 t).im ≠ 0 := by
  rw [abBoussinesqSolitonA_zero_im hreg]
  exact div_ne_zero (mul_ne_zero (neg_ne_zero.mpr hν) hsin)
    (mul_ne_zero (by norm_num) (pow_ne_zero 3 hcos))

/-- Non-realness of `abBoussinesqSolitonB α δ s ν 0 t` in the supercritical regime `α^2 + δ < 0`
whenever `ν ≠ 0`, `cos θ ≠ 0`, and `sin θ ≠ 0`. -/
theorem abBoussinesqSolitonB_zero_im_ne_zero {α δ s ν t : ℝ} (hreg : α ^ 2 + δ < 0)
    (hcos : Real.cos (s * α * t * Real.sqrt (-(α ^ 2 + δ)) / 2) ≠ 0)
    (hsin : Real.sin (s * α * t * Real.sqrt (-(α ^ 2 + δ)) / 2) ≠ 0)
    (hν : ν ≠ 0) :
    (abBoussinesqSolitonB α δ s ν 0 t).im ≠ 0 := by
  rw [abBoussinesqSolitonB_zero_im hreg]
  exact div_ne_zero (mul_ne_zero hν hsin)
    (mul_ne_zero (by norm_num) (pow_ne_zero 3 hcos))

/-! ### Concrete Figure 4 parameter witnesses -/

/-- Figure 4 Panel (a) (`α = 1/2, δ = 2, t = 0`): global smoothness of `abBoussinesqSolitonA`. -/
theorem fig4a_contDiff (s ν : ℝ) :
    ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ abBoussinesqSolitonA (1 / 2) 2 s ν p.1 p.2) :=
  contDiff_abBoussinesqSolitonA_of_nonneg (by norm_num)

/-- Figure 4 Panel (a) (`α = 1/2, δ = 2`): real-valuedness of `abBoussinesqSolitonA`. -/
theorem fig4a_im_eq_zero (s ν x t : ℝ) : (abBoussinesqSolitonA (1 / 2) 2 s ν x t).im = 0 :=
  abBoussinesqSolitonA_im_eq_zero (by norm_num) x t

/-- Figure 4 Panel (a) (`α = 1/2, δ = 2, t = 0`): asymptotic decay as `x → +∞`. -/
theorem fig4a_tendsto_atTop (s ν : ℝ) :
    Tendsto (fun x ↦ ‖abBoussinesqSolitonA (1 / 2) 2 s ν x 0‖) atTop (𝓝 0) :=
  tendsto_norm_abBoussinesqSolitonA_atTop_of_nonneg (by norm_num) (by norm_num) 0

/-- Figure 4 Panel (a) (`α = 1/2, δ = 2, t = 0`): exact value `1 / 8` at `(0, 0)`. -/
theorem fig4a_val_zero (s ν : ℝ) : abBoussinesqSolitonA (1 / 2) 2 s ν 0 0 = (1 / 8 : ℂ) := by
  have hp : boussinesqPhase (1 / 2) 2 s 0 0 = 0 := by simp [boussinesqPhase_def]
  rw [abBoussinesqSolitonA_eq_sech_tanh, hp]; norm_num

private lemma fig4b_angle_bounds :
    0 < 1 * (1 / 10 : ℝ) * 2 * Real.sqrt (-((1 / 10 : ℝ) ^ 2 + (-5))) / 2 ∧
      1 * (1 / 10 : ℝ) * 2 * Real.sqrt (-((1 / 10 : ℝ) ^ 2 + (-5))) / 2 < Real.pi / 2 := by
  have hrad : -((1 / 10 : ℝ) ^ 2 + (-5)) = 499 / 100 := by norm_num
  have hsqrt_pos : 0 < Real.sqrt (499 / 100) := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt_lt : Real.sqrt (499 / 100) < 5 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hpi : 3 < Real.pi := Real.pi_gt_three
  rw [hrad]; constructor <;> linarith

private lemma fig4b_sin_pos :
    0 < Real.sin (1 * (1 / 10 : ℝ) * 2 * Real.sqrt (-((1 / 10 : ℝ) ^ 2 + (-5))) / 2) := by
  obtain ⟨hpos, hlt⟩ := fig4b_angle_bounds
  have hpi : 3 < Real.pi := Real.pi_gt_three
  exact Real.sin_pos_of_pos_of_lt_pi hpos (by linarith)

/-- Figure 4 Panel (b) (`α = 1/10, δ = -5, t = 2`): positivity of `cos(θ)` ensuring regularity
along the entire spatial line `x ∈ ℝ`. -/
theorem fig4b_cos_pos :
    0 < Real.cos (1 * (1 / 10 : ℝ) * 2 * Real.sqrt (-((1 / 10 : ℝ) ^ 2 + (-5))) / 2) := by
  obtain ⟨hpos, hlt⟩ := fig4b_angle_bounds
  exact Real.cos_pos_of_mem_Ioo ⟨by linarith, hlt⟩

/-- Figure 4 Panel (b) (`α = 1/10, δ = -5, t = 2`): global spatial smoothness of
`abBoussinesqSolitonA`. -/
theorem fig4b_contDiff (ν : ℝ) :
    ContDiff ℝ ⊤ (fun x : ℝ ↦ abBoussinesqSolitonA (1 / 10) (-5) 1 ν x 2) :=
  contDiff_abBoussinesqSolitonA_of_neg (by norm_num) fig4b_cos_pos.ne'

/-- Figure 4 Panel (b) (`α = 1/10, δ = -5, t = 2`): asymptotic decay as `x → +∞`. -/
theorem fig4b_tendsto_atTop (ν : ℝ) :
    Tendsto (fun x ↦ ‖abBoussinesqSolitonA (1 / 10) (-5) 1 ν x 2‖) atTop (𝓝 0) :=
  tendsto_norm_abBoussinesqSolitonA_atTop_of_neg (by norm_num) (by norm_num) fig4b_cos_pos.ne'

/-- Figure 4 Panel (b) (`α = 1/10, δ = -5, t = 2`): non-realness of `abBoussinesqSolitonA` at
`x = 0` for every `ν ≠ 0`. -/
theorem fig4b_im_ne_zero {ν : ℝ} (hν : ν ≠ 0) :
    (abBoussinesqSolitonA (1 / 10) (-5) 1 ν 0 2).im ≠ 0 :=
  abBoussinesqSolitonA_zero_im_ne_zero (by norm_num) fig4b_cos_pos.ne' fig4b_sin_pos.ne' hν

/-- Figure 4 Panel (b) (`α = 1/10, δ = -5, t = 2`): non-realness of `abBoussinesqSolitonB` at
`x = 0` for every `ν ≠ 0`. -/
theorem fig4b_im_b_ne_zero {ν : ℝ} (hν : ν ≠ 0) :
    (abBoussinesqSolitonB (1 / 10) (-5) 1 ν 0 2).im ≠ 0 :=
  abBoussinesqSolitonB_zero_im_ne_zero (by norm_num) fig4b_cos_pos.ne' fig4b_sin_pos.ne' hν

end Papers.arxiv_2112_12206

end

end
