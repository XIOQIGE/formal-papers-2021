module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher Henderson, "Slow and fast
   minimal speed traveling waves of the FKPP equation with chemotaxis", arXiv:2102.06065,
   https://arxiv.org/abs/2102.06065, DOI: https://doi.org/10.1016/j.matpur.2022.09.004. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_06065.Kernel

import PaperLib.Analysis.ODE.DirichletBVP
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Papers.arxiv_2102_06065.LinearODE

/-!
# Traveling Waves, A Priori Bounds, Monotonicity, and Left-Limit Convergence

This module formalizes the traveling-wave definitions for the Fisher--KPP equation with nonlocal
chemotaxis, the PDE--ODE equivalence, the standing parameter hypothesis, the maximum-principle
`L^∞` upper bound on wave profiles, the sharp advection bounds, small-amplitude monotonicity,
and convergence `u(x) → 1` as `x → -∞`.

## Main declarations

- `standingParamBounds`: the standing parameter bounds `σ > 0`, `χ < 1 / 2`, and
  `χ / σ < 1 / 2`.
- `IsTravelingWaveEquation`, `IsTravelingWave`,
  `IsMinimalSpeedTravelingWave`: traveling-wave ODE, full wave, and minimal-speed
  traveling-wave predicates with `_def`, `_iff`, accessors, expanded ODE equivalence, and
  PDE equivalence (`isTravelingWave_solves_pde`, `isTravelingWave_iff_solves_pde`).
- `travelingWaveEquation_c2_lip_bounds`: global `C²` and Lipschitz bounds.
- `travelingWave_upper_bound`: `L^∞` upper bound `u(x) ≤ max 1 (1 - χ / σ)⁻¹`.
- `travelingWave_advection_bounds`: sharp `L^∞` bounds on `v` and `v_x`.
- `monThreshold`, `travelingWave_deriv_nonpos_of_lt`: small-amplitude
  monotonicity `u'(x) ≤ 0` whenever `u(x) < monThreshold χ σ`.
- `tendsto_one_atBot_of_travelingWaveEquation`: convergence `u(x) → 1` as `x → -∞`
  for any positive bounded `C²` solution of the wave ODE with `c > 0` and `u(+∞) = 0`.

## Source correspondence

- Standing parameter assumption (`e:chi_sigma`): `standingParamBounds`.
- Traveling wave definition and equations (`def:wave`, `e:the_equation`, `e:wave`, `e:wave_limits`):
  `IsTravelingWaveEquation`, `IsTravelingWave`, `IsMinimalSpeedTravelingWave`,
  `isTravelingWave_solves_pde`, `isTravelingWave_iff_solves_pde`.
- Upper bound on `u` (`l:upper_bound`): `travelingWave_upper_bound`.
- Advection and derivative bounds (`l:convolution_bounds`): `travelingWave_advection_bounds`.
- Monotonicity for small `u` (`l:monotonicity`): `monThreshold`,
  `travelingWave_deriv_nonpos_of_lt`.
- Convergence to `1` at `-∞` (`l:one`): `tendsto_one_atBot_of_travelingWaveEquation`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2102_06065

open Filter MeasureTheory Set Topology

/-! ### 1. Standing Parameter Bounds and Traveling-Wave Definitions -/

/-- Standing parameter assumption (`e:chi_sigma`) for the chemotaxis-FKPP model:
`σ > 0`, `χ < 1 / 2`, and `χ / σ < 1 / 2`. -/
def standingParamBounds (χ σ : ℝ) : Prop := 0 < σ ∧ χ < 1 / 2 ∧ χ / σ < 1 / 2

lemma standingParamBounds_def (χ σ : ℝ) :
    standingParamBounds χ σ = (0 < σ ∧ χ < 1 / 2 ∧ χ / σ < 1 / 2) := rfl

lemma standingParamBounds_iff (χ σ : ℝ) :
    standingParamBounds χ σ ↔ 0 < σ ∧ χ < 1 / 2 ∧ χ / σ < 1 / 2 := Iff.rfl

/-- Positive, bounded, `C²` profile `u : ℝ → ℝ` with speed `c ≥ 0` satisfying the traveling-wave
equation `-c u' + (v u)' = u'' + u (1 - u)` (`e:wave`) with `v = advection K χ σ u`. -/
def IsTravelingWaveEquation (K : ℝ → ℝ) (χ σ c : ℝ) (u : ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 u ∧ (∃ M, ∀ x, |u x| ≤ M) ∧ (∀ x, 0 < u x) ∧ 0 ≤ c ∧
    ∀ x, -c * deriv u x + deriv (fun y ↦ advection K χ σ u y * u y) x =
      deriv (deriv u) x + u x * (1 - u x)

lemma isTravelingWaveEquation_def (K : ℝ → ℝ) (χ σ c : ℝ) (u : ℝ → ℝ) :
    IsTravelingWaveEquation K χ σ c u =
      (ContDiff ℝ 2 u ∧ (∃ M, ∀ x, |u x| ≤ M) ∧ (∀ x, 0 < u x) ∧ 0 ≤ c ∧
        ∀ x, -c * deriv u x + deriv (fun y ↦ advection K χ σ u y * u y) x =
          deriv (deriv u) x + u x * (1 - u x)) := rfl

lemma isTravelingWaveEquation_iff (K : ℝ → ℝ) (χ σ c : ℝ) (u : ℝ → ℝ) :
    IsTravelingWaveEquation K χ σ c u ↔
      ContDiff ℝ 2 u ∧ (∃ M, ∀ x, |u x| ≤ M) ∧ (∀ x, 0 < u x) ∧ 0 ≤ c ∧
        ∀ x, -c * deriv u x + deriv (fun y ↦ advection K χ σ u y * u y) x =
          deriv (deriv u) x + u x * (1 - u x) := Iff.rfl

/-- Full traveling-wave solution (`def:wave`, `e:wave_limits`): a solution of the traveling-wave
equation satisfying `u(x) → 1` as `x → -∞` and `u(x) → 0` as `x → +∞`. -/
def IsTravelingWave (K : ℝ → ℝ) (χ σ c : ℝ) (u : ℝ → ℝ) : Prop :=
  IsTravelingWaveEquation K χ σ c u ∧
    Filter.Tendsto u Filter.atBot (nhds 1) ∧ Filter.Tendsto u Filter.atTop (nhds 0)

lemma isTravelingWave_def (K : ℝ → ℝ) (χ σ c : ℝ) (u : ℝ → ℝ) :
    IsTravelingWave K χ σ c u =
      (IsTravelingWaveEquation K χ σ c u ∧
        Filter.Tendsto u Filter.atBot (nhds 1) ∧ Filter.Tendsto u Filter.atTop (nhds 0)) := rfl

lemma isTravelingWave_iff (K : ℝ → ℝ) (χ σ c : ℝ) (u : ℝ → ℝ) :
    IsTravelingWave K χ σ c u ↔
      IsTravelingWaveEquation K χ σ c u ∧
        Filter.Tendsto u Filter.atBot (nhds 1) ∧ Filter.Tendsto u Filter.atTop (nhds 0) := Iff.rfl

/-- Minimal-speed traveling wave (`def:wave`): a traveling wave `(cStar, uStar)` whose speed is
minimal among all traveling waves. -/
def IsMinimalSpeedTravelingWave (K : ℝ → ℝ) (χ σ cStar : ℝ) (uStar : ℝ → ℝ) : Prop :=
  IsTravelingWave K χ σ cStar uStar ∧ ∀ c u, IsTravelingWave K χ σ c u → cStar ≤ c

lemma isMinimalSpeedTravelingWave_def (K : ℝ → ℝ) (χ σ cStar : ℝ) (uStar : ℝ → ℝ) :
    IsMinimalSpeedTravelingWave K χ σ cStar uStar =
      (IsTravelingWave K χ σ cStar uStar ∧ ∀ c u, IsTravelingWave K χ σ c u → cStar ≤ c) := rfl

lemma isMinimalSpeedTravelingWave_iff (K : ℝ → ℝ) (χ σ cStar : ℝ) (uStar : ℝ → ℝ) :
    IsMinimalSpeedTravelingWave K χ σ cStar uStar ↔
      IsTravelingWave K χ σ cStar uStar ∧ ∀ c u, IsTravelingWave K χ σ c u → cStar ≤ c := Iff.rfl

namespace IsTravelingWaveEquation

variable {K : ℝ → ℝ} {χ σ c : ℝ} {u : ℝ → ℝ}

lemma contDiff (h : IsTravelingWaveEquation K χ σ c u) : ContDiff ℝ 2 u := h.1
lemma bounded (h : IsTravelingWaveEquation K χ σ c u) : ∃ M, ∀ x, |u x| ≤ M := h.2.1
lemma pos (h : IsTravelingWaveEquation K χ σ c u) (x : ℝ) : 0 < u x := h.2.2.1 x
lemma speed_nonneg (h : IsTravelingWaveEquation K χ σ c u) : 0 ≤ c := h.2.2.2.1
lemma eq_ode (h : IsTravelingWaveEquation K χ σ c u) (x : ℝ) :
    -c * deriv u x + deriv (fun y ↦ advection K χ σ u y * u y) x =
      deriv (deriv u) x + u x * (1 - u x) := h.2.2.2.2 x
lemma continuous (h : IsTravelingWaveEquation K χ σ c u) : Continuous u := h.contDiff.continuous
lemma nonneg (h : IsTravelingWaveEquation K χ σ c u) (x : ℝ) : 0 ≤ u x := (h.pos x).le

lemma contDiff_deriv (h : IsTravelingWaveEquation K χ σ c u) : ContDiff ℝ 1 (deriv u) := by
  simpa [iteratedDeriv_one] using h.contDiff.iterate_deriv' 1 1

lemma hasDerivAt (h : IsTravelingWaveEquation K χ σ c u) (x : ℝ) :
    HasDerivAt u (deriv u x) x := (h.contDiff.differentiable (by decide) x).hasDerivAt

lemma hasDerivAt_deriv (h : IsTravelingWaveEquation K χ σ c u) (x : ℝ) :
    HasDerivAt (deriv u) (deriv (deriv u) x) x :=
  (h.contDiff_deriv.differentiable one_ne_zero x).hasDerivAt

/-- Product-rule expansion `(v u)' = v' u + v u'` for a traveling-wave ODE profile. -/
lemma deriv_advection_mul (hK : IsAdmissibleKernel K) (hσ : 0 < σ)
    (h : IsTravelingWaveEquation K χ σ c u) (x : ℝ) :
    deriv (fun y ↦ advection K χ σ u y * u y) x =
      advectionDeriv K χ σ u x * u x + advection K χ σ u x * deriv u x :=
  ((hasDerivAt_advection hK hσ h.continuous h.bounded x).mul (h.hasDerivAt x)).deriv

/-- Expanded form of the traveling-wave ODE: `-c u' + v' u + v u' = u'' + u (1 - u)`. -/
lemma ode_expanded (hK : IsAdmissibleKernel K) (hσ : 0 < σ)
    (h : IsTravelingWaveEquation K χ σ c u) (x : ℝ) :
    -c * deriv u x + advectionDeriv K χ σ u x * u x + advection K χ σ u x * deriv u x =
      deriv (deriv u) x + u x * (1 - u x) := by
  have heq := h.eq_ode x; rw [h.deriv_advection_mul hK hσ x] at heq; linarith

/-- Linear second-order form of the traveling-wave ODE:
`u'' + (c - v) u' + (1 - u - v') u = 0`. -/
lemma ode_linear_form (hK : IsAdmissibleKernel K) (hσ : 0 < σ)
    (h : IsTravelingWaveEquation K χ σ c u) (x : ℝ) :
    deriv (deriv u) x + (c - advection K χ σ u x) * deriv u x +
      (1 - u x - advectionDeriv K χ σ u x) * u x = 0 := by
  linarith [h.ode_expanded hK hσ x]

end IsTravelingWaveEquation

namespace IsTravelingWave

variable {K : ℝ → ℝ} {χ σ c : ℝ} {u : ℝ → ℝ}

lemma equation (h : IsTravelingWave K χ σ c u) : IsTravelingWaveEquation K χ σ c u := h.1
lemma tendsto_atBot (h : IsTravelingWave K χ σ c u) :
    Filter.Tendsto u Filter.atBot (nhds 1) := h.2.1
lemma tendsto_atTop (h : IsTravelingWave K χ σ c u) :
    Filter.Tendsto u Filter.atTop (nhds 0) := h.2.2

end IsTravelingWave

/-- Equivalence with the expanded traveling-wave equation `-c u' + v' u + v u' = u'' + u(1 - u)`
when `K` is admissible and `σ > 0`. -/
theorem isTravelingWaveEquation_iff_expanded {K : ℝ → ℝ} (hK : IsAdmissibleKernel K)
    {χ σ c : ℝ} (hσ : 0 < σ) {u : ℝ → ℝ} :
    IsTravelingWaveEquation K χ σ c u ↔
      ContDiff ℝ 2 u ∧ (∃ M, ∀ x, |u x| ≤ M) ∧ (∀ x, 0 < u x) ∧ 0 ≤ c ∧
        ∀ x, -c * deriv u x + advectionDeriv K χ σ u x * u x + advection K χ σ u x * deriv u x =
          deriv (deriv u) x + u x * (1 - u x) := by
  refine ⟨fun h ↦ ⟨h.contDiff, h.bounded, h.pos, h.speed_nonneg, h.ode_expanded hK hσ⟩, ?_⟩
  rintro ⟨hcd, hbdd, hpos, hc, hode⟩
  refine ⟨hcd, hbdd, hpos, hc, fun x ↦ ?_⟩
  have hprod : deriv (fun y ↦ advection K χ σ u y * u y) x =
      advectionDeriv K χ σ u x * u x + advection K χ σ u x * deriv u x :=
    ((hasDerivAt_advection hK hσ hcd.continuous hbdd x).mul
      ((hcd.differentiable (by decide) x).hasDerivAt)).deriv
  rw [hprod]; linarith [hode x]

private lemma advection_shift (K : ℝ → ℝ) (χ σ : ℝ) (u : ℝ → ℝ) (a x : ℝ) :
    advection K χ σ (fun y ↦ u (y + a)) x = advection K χ σ u (x + a) := by
  simp only [advection_apply]; congr 1; exact integral_congr_ae <| ae_of_all _ fun y ↦ by
    dsimp only; rw [show x - y + a = x + a - y by ring]

private lemma advectionDeriv_shift (K : ℝ → ℝ) (χ σ : ℝ) (u : ℝ → ℝ) (a x : ℝ) :
    advectionDeriv K χ σ (fun y ↦ u (y + a)) x = advectionDeriv K χ σ u (x + a) := by
  simp only [advectionDeriv_apply]; congr 2
  exact setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ by
    rw [show x - y + a = x + a - y by ring, show x + y + a = x + a + y by ring]

private lemma tendsto_atBot_iff_abs {f : ℝ → ℝ} {L : ℝ} :
    Filter.Tendsto f Filter.atBot (nhds L) ↔ ∀ ε > 0, ∃ X : ℝ, ∀ x ≤ X, |f x - L| < ε := by
  refine ⟨fun hf ε hε ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨X, hX⟩ := Filter.eventually_atBot.mp (hf.eventually (Metric.ball_mem_nhds L hε))
    exact ⟨X, fun x hx ↦ by simpa [Metric.mem_ball, Real.dist_eq] using hX x hx⟩
  · rw [Metric.tendsto_nhds]; intro ε hε; obtain ⟨X, hX⟩ := h ε hε
    exact Filter.eventually_atBot.mpr ⟨X, fun x hx ↦ by simpa [Real.dist_eq] using hX x hx⟩

private lemma travelingWave_pde_terms_eq {K : ℝ → ℝ} (hK : IsAdmissibleKernel K)
    {χ σ c : ℝ} (hσ : 0 < σ) {u : ℝ → ℝ} (hcd : ContDiff ℝ 2 u) (hbdd : ∃ M, ∀ x, |u x| ≤ M)
    (t x : ℝ) :
    let uTilde : ℝ → ℝ → ℝ := fun s y ↦ u (y - c * s)
    let vTilde : ℝ → ℝ → ℝ := fun s y ↦ advection K χ σ (uTilde s) y
    deriv (fun s ↦ uTilde s x) t = -c * deriv u (x - c * t) ∧
      deriv (fun y ↦ vTilde t y * uTilde t y) x =
        deriv (fun y ↦ advection K χ σ u y * u y) (x - c * t) ∧
      deriv (fun y ↦ deriv (uTilde t) y) x = deriv (deriv u) (x - c * t) := by
  intro uTilde vTilde
  have hcd1 : ContDiff ℝ 1 (deriv u) := by simpa [iteratedDeriv_one] using hcd.iterate_deriv' 1 1
  have hdu : ∀ z, HasDerivAt u (deriv u z) z := fun z ↦
    (hcd.differentiable (by decide) z).hasDerivAt
  have hd2u : ∀ z, HasDerivAt (deriv u) (deriv (deriv u) z) z := fun z ↦
    (hcd1.differentiable one_ne_zero z).hasDerivAt
  have hv_eq : ∀ y, vTilde t y = advection K χ σ u (y - c * t) := fun y ↦ by
    simpa only [vTilde, uTilde, sub_eq_add_neg] using advection_shift K χ σ u (-(c * t)) y
  refine ⟨?_, ?_, ?_⟩
  · have h1 : HasDerivAt (fun s : ℝ ↦ x - c * s) (-c) t := by
      simpa using (hasDerivAt_const t x).fun_sub ((hasDerivAt_id t).const_mul c)
    simpa [uTilde, Function.comp_def, mul_comm] using ((hdu (x - c * t)).comp t h1).deriv
  · rw [show (fun y ↦ vTilde t y * uTilde t y) =
      fun y ↦ (fun z ↦ advection K χ σ u z * u z) (y - c * t) from funext fun y ↦ by rw [hv_eq y]]
    have hdiff : HasDerivAt (fun z ↦ advection K χ σ u z * u z)
        (deriv (fun z ↦ advection K χ σ u z * u z) (x - c * t)) (x - c * t) :=
      ((hasDerivAt_advection hK (χ := χ) hσ hcd.continuous hbdd (x - c * t)).fun_mul
        (hdu (x - c * t))).differentiableAt.hasDerivAt
    simpa [Function.comp_def] using (hdiff.comp x ((hasDerivAt_id x).sub_const (c * t))).deriv
  · have hdx1 : deriv (uTilde t) = fun y ↦ deriv u (y - c * t) := funext fun y ↦ by
      simpa [uTilde, Function.comp_def] using
        ((hdu (y - c * t)).comp y ((hasDerivAt_id y).sub_const (c * t))).deriv
    rw [hdx1]
    simpa [Function.comp_def] using
      ((hd2u (x - c * t)).comp x ((hasDerivAt_id x).sub_const (c * t))).deriv

/-- PDE verification for `def:wave`(iii) (`e:the_equation`): if `(c, u)` satisfies the
traveling-wave ODE, then `uTilde t x = u (x - c * t)` solves the time-dependent PDE
`∂_t uTilde + ∂_x (vTilde * uTilde) = ∂_{xx} uTilde + uTilde * (1 - uTilde)` on `(0, ∞) × ℝ`. -/
theorem isTravelingWave_solves_pde {K : ℝ → ℝ} (hK : IsAdmissibleKernel K)
    {χ σ c : ℝ} (hσ : 0 < σ) {u : ℝ → ℝ} (hu : IsTravelingWave K χ σ c u) :
    let uTilde : ℝ → ℝ → ℝ := fun t x ↦ u (x - c * t)
    let vTilde : ℝ → ℝ → ℝ := fun t x ↦ advection K χ σ (uTilde t) x
    ∀ t > 0, ∀ x : ℝ,
      deriv (fun s ↦ uTilde s x) t + deriv (fun y ↦ vTilde t y * uTilde t y) x =
        deriv (fun y ↦ deriv (uTilde t) y) x + uTilde t x * (1 - uTilde t x) := by
  intro uTilde vTilde t _ht x; have hEq := hu.equation
  obtain ⟨hdt, hflux, hdx2⟩ :=
    travelingWave_pde_terms_eq hK hσ hEq.contDiff hEq.bounded t x
  rw [hdt, hflux, hdx2]; exact hEq.eq_ode (x - c * t)

/-- Equivalence between `IsTravelingWave` (`e:wave`) and the PDE traveling-wave definition
(`def:wave`) for `C²`, bounded, strictly positive profiles with `c ≥ 0` and limits `1, 0`. -/
theorem isTravelingWave_iff_solves_pde {K : ℝ → ℝ} (hK : IsAdmissibleKernel K)
    {χ σ c : ℝ} (hσ : 0 < σ) {u : ℝ → ℝ} :
    IsTravelingWave K χ σ c u ↔
      ContDiff ℝ 2 u ∧ (∃ M, ∀ x, |u x| ≤ M) ∧ (∀ x, 0 < u x) ∧ 0 ≤ c ∧
        (let uTilde : ℝ → ℝ → ℝ := fun t x ↦ u (x - c * t)
         let vTilde : ℝ → ℝ → ℝ := fun t x ↦ advection K χ σ (uTilde t) x
         ∀ t > 0, ∀ x : ℝ,
           deriv (fun s ↦ uTilde s x) t + deriv (fun y ↦ vTilde t y * uTilde t y) x =
             deriv (fun y ↦ deriv (uTilde t) y) x + uTilde t x * (1 - uTilde t x)) ∧
        Filter.Tendsto u Filter.atBot (nhds 1) ∧ Filter.Tendsto u Filter.atTop (nhds 0) := by
  refine ⟨fun hu ↦ ⟨hu.equation.contDiff, hu.equation.bounded, hu.equation.pos,
      hu.equation.speed_nonneg, isTravelingWave_solves_pde hK hσ hu,
      hu.tendsto_atBot, hu.tendsto_atTop⟩, ?_⟩
  rintro ⟨hcd, hbdd, hpos, hc, hpde, hbot, htop⟩
  refine ⟨⟨hcd, hbdd, hpos, hc, fun x ↦ ?_⟩, hbot, htop⟩
  obtain ⟨hdt, hflux, hdx2⟩ := travelingWave_pde_terms_eq hK hσ hcd hbdd 1 (x + c)
  have h1 := hpde 1 zero_lt_one (x + c)
  rw [hdt, hflux, hdx2, show x + c - c * 1 = x by ring] at h1
  simpa [mul_one, show x + c - c * 1 = x by ring] using h1

/-! ### 2. Global `C²` Bounds and Translation Compactness for Wave Profiles -/

private lemma mvt_lip_univ {f f' : ℝ → ℝ} {C : ℝ} (hf : ∀ t, HasDerivAt f (f' t) t)
    (hC : ∀ t, |f' t| ≤ C) (x y : ℝ) : |f x - f y| ≤ C * |x - y| := by
  simpa [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (s := Set.univ) (fun t _ ↦ (hf t).hasDerivWithinAt)
    (fun t _ ↦ by simpa [Real.norm_eq_abs] using hC t) convex_univ (mem_univ y) (mem_univ x)

/-- Global `C²` and second-derivative Lipschitz bounds for any solution of the traveling-wave
equation. -/
theorem travelingWaveEquation_c2_lip_bounds {K : ℝ → ℝ} (hK : IsAdmissibleKernel K)
    {χ σ c : ℝ} (hσ : 0 < σ) {u : ℝ → ℝ} (h : IsTravelingWaveEquation K χ σ c u) :
    ∃ M₀ M₁ M₂ L₂ : ℝ, 0 ≤ M₀ ∧ 0 ≤ M₁ ∧ 0 ≤ M₂ ∧ 0 ≤ L₂ ∧
      (∀ x, |u x| ≤ M₀) ∧ (∀ x, |deriv u x| ≤ M₁) ∧ (∀ x, |deriv (deriv u) x| ≤ M₂) ∧
      (∀ x y, |deriv (deriv u) x - deriv (deriv u) y| ≤ L₂ * |x - y|) := by
  obtain ⟨M, hM⟩ := h.bounded
  let M₀ : ℝ := max M 0; have hM₀_nn : 0 ≤ M₀ := le_max_right M 0
  have hM₀ : ∀ x, 0 ≤ u x ∧ u x ≤ M₀ := fun x ↦
    ⟨h.nonneg x, (le_abs_self (u x)).trans ((hM x).trans (le_max_left M 0))⟩
  have hu_abs : ∀ x, |u x| ≤ M₀ := fun x ↦ by rw [abs_of_nonneg (hM₀ x).1]; exact (hM₀ x).2
  have hv_bd := fun x ↦ abs_advection_le hK hσ (χ := χ) h.continuous hM₀ x
  have hv'_bd := fun x ↦ abs_advectionDeriv_le hK hσ (χ := χ) h.continuous hM₀ x
  let B₁ : ℝ := c + |χ| / 2 * M₀; let B₂ : ℝ := (1 + M₀ + |χ| / σ * M₀) * M₀
  have hB₁_nn : 0 ≤ B₁ := by dsimp [B₁]; have := h.speed_nonneg; positivity
  have hB₂_nn : 0 ≤ B₂ := by dsimp [B₂]; positivity
  have hvc_bd : ∀ x, |advection K χ σ u x - c| ≤ B₁ := fun x ↦ by
    have hsub := abs_sub (advection K χ σ u x) c; rw [abs_of_nonneg h.speed_nonneg] at hsub
    dsimp [B₁]; linarith [hv_bd x]
  have hu''_le : ∀ x, |deriv (deriv u) x| ≤ B₁ * |deriv u x| + B₂ := fun x ↦ by
    rw [show deriv (deriv u) x = (advection K χ σ u x - c) * deriv u x +
        (advectionDeriv K χ σ u x + u x - 1) * u x by linarith [h.ode_expanded hK hσ x]]
    have h1 : |(advection K χ σ u x - c) * deriv u x| ≤ B₁ * |deriv u x| := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hvc_bd x) (abs_nonneg _)
    have h2 : |(advectionDeriv K χ σ u x + u x - 1) * u x| ≤ B₂ := by
      rw [abs_mul]
      have hcoef : |advectionDeriv K χ σ u x + u x - 1| ≤ 1 + M₀ + |χ| / σ * M₀ := by
        have ht1 := abs_sub (advectionDeriv K χ σ u x + u x) 1; rw [abs_one] at ht1
        linarith [abs_add_le (advectionDeriv K χ σ u x) (u x), hv'_bd x, hu_abs x]
      exact mul_le_mul hcoef (hu_abs x) (abs_nonneg _) (by positivity)
    exact (abs_add_le _ _).trans (add_le_add h1 h2)
  let M₁ : ℝ := 8 * M₀ * (4 * B₁ + 1) + B₂; have hM₁_nn : 0 ≤ M₁ := by dsimp [M₁]; positivity
  have hM₁ : ∀ x, |deriv u x| ≤ M₁ := fun x ↦
    deriv_bound_of_ode_Icc (a := |x| + 1) (by linarith [abs_nonneg x]) hM₀_nn hB₁_nn hB₂_nn
      h.continuous.continuousOn h.contDiff_deriv.continuous.continuousOn
      (fun t _ ↦ ⟨h.hasDerivAt t, h.hasDerivAt_deriv t⟩)
      (fun t _ ↦ hu_abs t) (fun t _ ↦ hu''_le t) x (abs_le.mp (by linarith))
  let M₂ : ℝ := B₁ * M₁ + B₂; have hM₂_nn : 0 ≤ M₂ := by dsimp [M₂]; positivity
  have hM₂ : ∀ x, |deriv (deriv u) x| ≤ M₂ := fun x ↦ by
    have := mul_le_mul_of_nonneg_left (hM₁ x) hB₁_nn; dsimp [M₂]; linarith [hu''_le x]
  have hu_lip := mvt_lip_univ h.hasDerivAt hM₁
  have hu'_lip := mvt_lip_univ h.hasDerivAt_deriv hM₂
  have hv_lip := mvt_lip_univ (hasDerivAt_advection hK hσ h.continuous h.bounded) hv'_bd
  have hv'_lip := fun x y ↦ lipschitz_advectionDeriv hK (χ := χ) hσ ⟨M₀, hu_abs⟩ hu_lip x y
  let L₂ : ℝ := (|χ| / σ * M₀) * M₁ + B₁ * M₂ + (2 * |χ| / σ * M₁) * M₀ +
      (|χ| / σ * M₀) * M₁ + (2 * M₀ + 1) * M₁
  refine ⟨M₀, M₁, M₂, L₂, hM₀_nn, hM₁_nn, hM₂_nn, by dsimp [L₂]; positivity,
    hu_abs, hM₁, hM₂, fun x y ↦ ?_⟩
  rw [show deriv (deriv u) x - deriv (deriv u) y =
      (advection K χ σ u x - advection K χ σ u y) * deriv u x +
      (advection K χ σ u y - c) * (deriv u x - deriv u y) +
      (advectionDeriv K χ σ u x - advectionDeriv K χ σ u y) * u x +
      advectionDeriv K χ σ u y * (u x - u y) + (u x + u y - 1) * (u x - u y) by
    linarith [h.ode_expanded hK hσ x, h.ode_expanded hK hσ y]]
  have ht1 : |(advection K χ σ u x - advection K χ σ u y) * deriv u x| ≤
      (|χ| / σ * M₀) * M₁ * |x - y| := by
    rw [abs_mul]; exact (mul_le_mul (hv_lip x y) (hM₁ x) (abs_nonneg _) (by positivity)).trans_eq
      (by ring)
  have ht2 : |(advection K χ σ u y - c) * (deriv u x - deriv u y)| ≤ B₁ * M₂ * |x - y| := by
    rw [abs_mul]; exact (mul_le_mul (hvc_bd y) (hu'_lip x y) (abs_nonneg _) hB₁_nn).trans_eq
      (by ring)
  have ht3 : |(advectionDeriv K χ σ u x - advectionDeriv K χ σ u y) * u x| ≤
      (2 * |χ| / σ * M₁) * M₀ * |x - y| := by
    rw [abs_mul]; exact (mul_le_mul (hv'_lip x y) (hu_abs x) (abs_nonneg _)
      (by positivity)).trans_eq (by ring)
  have ht4 : |advectionDeriv K χ σ u y * (u x - u y)| ≤ (|χ| / σ * M₀) * M₁ * |x - y| := by
    rw [abs_mul]; exact (mul_le_mul (hv'_bd y) (hu_lip x y) (abs_nonneg _) (by positivity)).trans_eq
      (by ring)
  have ht5 : |(u x + u y - 1) * (u x - u y)| ≤ (2 * M₀ + 1) * M₁ * |x - y| := by
    rw [abs_mul]
    have hcoef : |u x + u y - 1| ≤ 2 * M₀ + 1 := by
      have h1 := abs_sub (u x + u y) 1; rw [abs_one] at h1
      linarith [abs_add_le (u x) (u y), hu_abs x, hu_abs y]
    exact (mul_le_mul hcoef (hu_lip x y) (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have hsum : |(advection K χ σ u x - advection K χ σ u y) * deriv u x +
      (advection K χ σ u y - c) * (deriv u x - deriv u y) +
      (advectionDeriv K χ σ u x - advectionDeriv K χ σ u y) * u x +
      advectionDeriv K χ σ u y * (u x - u y) + (u x + u y - 1) * (u x - u y)| ≤
      |(advection K χ σ u x - advection K χ σ u y) * deriv u x| +
      |(advection K χ σ u y - c) * (deriv u x - deriv u y)| +
      |(advectionDeriv K χ σ u x - advectionDeriv K χ σ u y) * u x| +
      |advectionDeriv K χ σ u y * (u x - u y)| + |(u x + u y - 1) * (u x - u y)| := by
    linarith [abs_add_le ((advection K χ σ u x - advection K χ σ u y) * deriv u x +
        (advection K χ σ u y - c) * (deriv u x - deriv u y) +
        (advectionDeriv K χ σ u x - advectionDeriv K χ σ u y) * u x +
        advectionDeriv K χ σ u y * (u x - u y)) ((u x + u y - 1) * (u x - u y)),
      abs_add_le ((advection K χ σ u x - advection K χ σ u y) * deriv u x +
        (advection K χ σ u y - c) * (deriv u x - deriv u y) +
        (advectionDeriv K χ σ u x - advectionDeriv K χ σ u y) * u x)
        (advectionDeriv K χ σ u y * (u x - u y)),
      abs_add_le ((advection K χ σ u x - advection K χ σ u y) * deriv u x +
        (advection K χ σ u y - c) * (deriv u x - deriv u y))
        ((advectionDeriv K χ σ u x - advectionDeriv K χ σ u y) * u x),
      abs_add_le ((advection K χ σ u x - advection K χ σ u y) * deriv u x)
        ((advection K χ σ u y - c) * (deriv u x - deriv u y))]
  have hring : L₂ * |x - y| = (|χ| / σ * M₀) * M₁ * |x - y| + B₁ * M₂ * |x - y| +
      (2 * |χ| / σ * M₁) * M₀ * |x - y| + (|χ| / σ * M₀) * M₁ * |x - y| +
      (2 * M₀ + 1) * M₁ * |x - y| := by dsimp [L₂]; ring
  linarith

private lemma exists_translation_limit {K : ℝ → ℝ} (hK : IsAdmissibleKernel K)
    {χ σ c : ℝ} (hσ : 0 < σ) {u : ℝ → ℝ} (h : IsTravelingWaveEquation K χ σ c u)
    (xSeq : ℕ → ℝ) :
    ∃ (φ : ℕ → ℕ) (w : ℝ → ℝ), StrictMono φ ∧ ContDiff ℝ 2 w ∧ (∃ M, ∀ x, |w x| ≤ M) ∧
      (∀ x, Filter.Tendsto (fun k ↦ u (x + xSeq (φ k))) Filter.atTop (nhds (w x))) ∧
      (∀ x, -c * deriv w x + advectionDeriv K χ σ w x * w x + advection K χ σ w x * deriv w x =
        deriv (deriv w) x + w x * (1 - w x)) := by
  obtain ⟨M₀, M₁, M₂, L₂, _, hM₁_nn, hM₂_nn, hL₂_nn, hM₀, hM₁, hM₂, hL₂⟩ :=
    travelingWaveEquation_c2_lip_bounds hK hσ h
  let uSeq : ℕ → ℝ → ℝ := fun n x ↦ u (x + xSeq n)
  have huSeq_d1 : ∀ n, deriv (uSeq n) = fun x ↦ deriv u (x + xSeq n) := fun n ↦ funext fun x ↦ by
    simpa [uSeq, Function.comp_def] using
      ((h.hasDerivAt (x + xSeq n)).comp x ((hasDerivAt_id x).add_const (xSeq n))).deriv
  have huSeq_d2 : ∀ n, deriv (deriv (uSeq n)) = fun x ↦ deriv (deriv u) (x + xSeq n) := fun n ↦ by
    rw [huSeq_d1 n]; ext x
    simpa [Function.comp_def] using
      ((h.hasDerivAt_deriv (x + xSeq n)).comp x ((hasDerivAt_id x).add_const (xSeq n))).deriv
  have hcd2 : Continuous (deriv (deriv u)) := by
    simpa [Function.iterate_succ, Function.iterate_zero] using
      (h.contDiff.iterate_deriv' 0 2).continuous
  obtain ⟨φ, w, hφ, hw_cd, hlim⟩ := exists_subseq_tendstoLocallyUniformly_c2 (u := uSeq)
    (a := fun n : ℕ ↦ (n : ℝ) + 1) (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    hM₁_nn hM₂_nn hL₂_nn
    (fun n _ ↦ (h.continuous.comp (continuous_id.add continuous_const)).continuousOn)
    (fun n _ ↦ by
      rw [huSeq_d1 n]
      exact (h.contDiff_deriv.continuous.comp (continuous_id.add continuous_const)).continuousOn)
    (fun n _ ↦ by
      rw [huSeq_d2 n]; exact (hcd2.comp (continuous_id.add continuous_const)).continuousOn)
    (fun n _ x _ ↦ ⟨by
        rw [huSeq_d1 n]
        simpa [uSeq, Function.comp_def] using
          (h.hasDerivAt (x + xSeq n)).comp x ((hasDerivAt_id x).add_const (xSeq n)),
      by
        rw [huSeq_d2 n, huSeq_d1 n]
        simpa [Function.comp_def] using
          (h.hasDerivAt_deriv (x + xSeq n)).comp x ((hasDerivAt_id x).add_const (xSeq n))⟩)
    (fun n _ x _ ↦ ⟨hM₀ _, by rw [huSeq_d1 n]; exact hM₁ _, by rw [huSeq_d2 n]; exact hM₂ _⟩)
    (fun n _ x _ y _ ↦ by
      rw [huSeq_d2 n]; simpa [add_sub_add_right_eq_sub] using hL₂ (x + xSeq n) (y + xSeq n))
  have hpt0 : ∀ x, Filter.Tendsto (fun k ↦ u (x + xSeq (φ k))) Filter.atTop (nhds (w x)) := fun x ↦
    (hlim (|x| + 1) (by positivity)).1.tendsto_at (abs_le.mp (by linarith))
  have hpt1 : ∀ x, Filter.Tendsto (fun k ↦ deriv u (x + xSeq (φ k))) Filter.atTop
      (nhds (deriv w x)) := fun x ↦ by
    simpa [huSeq_d1] using (hlim (|x| + 1) (by positivity)).2.1.tendsto_at (abs_le.mp (by linarith))
  have hpt2 : ∀ x, Filter.Tendsto (fun k ↦ deriv (deriv u) (x + xSeq (φ k))) Filter.atTop
      (nhds (deriv (deriv w) x)) := fun x ↦ by
    simpa [huSeq_d2] using (hlim (|x| + 1) (by positivity)).2.2.tendsto_at (abs_le.mp (by linarith))
  refine ⟨φ, w, hφ, hw_cd, ⟨M₀, fun x ↦
    le_of_tendsto (hpt0 x).abs (Eventually.of_forall fun k ↦ hM₀ _)⟩, hpt0, fun x ↦ ?_⟩
  have hv_lim := (tendsto_advection_of_dominated hK (χ := χ) hσ (M := M₀)
    (uSeq := fun k y ↦ u (y + xSeq (φ k)))
    (fun k ↦ h.continuous.comp (continuous_id.add continuous_const))
    (fun k y ↦ hM₀ _) hpt0 x).congr fun k ↦ advection_shift K χ σ u (xSeq (φ k)) x
  have hv'_lim := (tendsto_advectionDeriv_of_dominated hK (χ := χ) hσ (M := M₀)
    (uSeq := fun k y ↦ u (y + xSeq (φ k)))
    (fun k ↦ h.continuous.comp (continuous_id.add continuous_const))
    (fun k y ↦ hM₀ _) hpt0 x).congr fun k ↦ advectionDeriv_shift K χ σ u (xSeq (φ k)) x
  exact tendsto_nhds_unique
    ((((hpt1 x).const_mul (-c)).add (hv'_lim.mul (hpt0 x))).add (hv_lim.mul (hpt1 x)))
    (((hpt2 x).add ((hpt0 x).mul (tendsto_const_nhds.sub (hpt0 x)))).congr fun k ↦
      (h.ode_expanded hK hσ (x + xSeq (φ k))).symm)

/-! ### 3. Upper Bound (`l:upper_bound`) and Advection Bounds (`l:convolution_bounds`) -/

private lemma integrable_symSum_kernel {K : ℝ → ℝ} (hK : IsAdmissibleKernel K) {σ M : ℝ}
    (hσ : 0 < σ) {w : ℝ → ℝ} (hw : Continuous w) (hM : ∀ y, |w y| ≤ M) (x : ℝ) :
    IntegrableOn (fun y ↦ w (x - y) + w (x + y)) (Set.Ioi 0) (kernelMeasure K σ) := by
  have _ : IsFiniteMeasure (kernelMeasure K σ) := isFiniteMeasure_kernelMeasure hK hσ
  refine (integrable_const (2 * M)).mono'
    ((hw.comp (continuous_const.sub continuous_id)).add
      (hw.comp (continuous_const.add continuous_id))).aestronglyMeasurable
    (ae_of_all _ fun y ↦ by
      rw [Real.norm_eq_abs]; linarith [abs_add_le (w (x - y)) (w (x + y)), hM (x - y), hM (x + y)])

private lemma symSum_kernel_bounds {K : ℝ → ℝ} (hK : IsAdmissibleKernel K) {σ m M : ℝ}
    (hσ : 0 < σ) {w : ℝ → ℝ} (hw : Continuous w) (hbounds : ∀ x, m ≤ w x ∧ w x ≤ M) :
    m / σ ≤ ∫ y in Set.Ioi 0, (w (0 - y) + w (0 + y)) ∂(kernelMeasure K σ) ∧
      ∫ y in Set.Ioi 0, (w (0 - y) + w (0 + y)) ∂(kernelMeasure K σ) ≤ M / σ := by
  have _ : IsFiniteMeasure (kernelMeasure K σ) := isFiniteMeasure_kernelMeasure hK hσ
  have hM_abs : ∀ y, |w y| ≤ max |m| |M| := fun y ↦ abs_le.mpr
    ⟨by linarith [(hbounds y).1, neg_abs_le m, le_max_left |m| |M|],
     by linarith [(hbounds y).2, le_abs_self M, le_max_right |m| |M|]⟩
  have hint := integrable_symSum_kernel hK hσ hw hM_abs 0
  have hconst : ∀ a : ℝ, ∫ _ in Set.Ioi 0, a ∂(kernelMeasure K σ) = 1 / (2 * σ) * a := fun a ↦ by
    rw [setIntegral_const, smul_eq_mul, kernelMeasure_real_Ioi_zero hK hσ]
  refine ⟨?_, ?_⟩
  · calc m / σ = 1 / (2 * σ) * (2 * m) := by field_simp [hσ.ne']
      _ = ∫ _ in Set.Ioi 0, (2 * m) ∂(kernelMeasure K σ) := (hconst (2 * m)).symm
      _ ≤ _ := integral_mono (integrable_const (2 * m)) hint fun y ↦ by
          linarith [(hbounds (0 - y)).1, (hbounds (0 + y)).1]
  · calc _ ≤ ∫ _ in Set.Ioi 0, (2 * M) ∂(kernelMeasure K σ) :=
          integral_mono hint (integrable_const (2 * M)) fun y ↦ by
            linarith [(hbounds (0 - y)).2, (hbounds (0 + y)).2]
      _ = 1 / (2 * σ) * (2 * M) := hconst (2 * M)
      _ = M / σ := by field_simp [hσ.ne']

private lemma max_point_contraction {K : ℝ → ℝ} (hK : IsAdmissibleKernel K) {χ σ c m M : ℝ}
    (hσ : 0 < σ) {w : ℝ → ℝ} (hw : ContDiff ℝ 2 w) (hM_pos : 0 < M)
    (hbounds : ∀ x, m ≤ w x ∧ w x ≤ M) (hw0 : w 0 = M)
    (hode0 : -c * deriv w 0 + advectionDeriv K χ σ w 0 * w 0 + advection K χ σ w 0 * deriv w 0 =
      deriv (deriv w) 0 + w 0 * (1 - w 0)) :
    M - 1 ≤ max 0 (χ / σ * (M - m)) := by
  have hw_d1 : ContDiff ℝ 1 (deriv w) := by simpa [iteratedDeriv_one] using hw.iterate_deriv' 1 1
  have htest := ODE.deriv_eq_zero_and_deriv2_nonpos_of_isLocalMax
    (Filter.Eventually.of_forall fun y ↦ hw0.symm ▸ (hbounds y).2)
    (Filter.Eventually.of_forall fun t ↦ (hw.differentiable (by decide) t).hasDerivAt)
    (hw_d1.differentiable one_ne_zero 0).hasDerivAt
  rw [htest.1, mul_zero, zero_add, mul_zero, add_zero, hw0] at hode0
  have hle : M - 1 ≤ -advectionDeriv K χ σ w 0 := by nlinarith [htest.2]
  have hb := symSum_kernel_bounds hK hσ hw.continuous hbounds
  rw [show -advectionDeriv K χ σ w 0 =
      χ / σ * M - χ * ∫ y in Set.Ioi 0, (w (0 - y) + w (0 + y)) ∂(kernelMeasure K σ) by
    rw [advectionDeriv_apply, hw0]; ring] at hle
  rcases le_or_gt χ 0 with hχ | hχ
  · have := mul_le_mul_of_nonneg_left hb.2 (neg_nonneg.mpr hχ)
    have : χ / σ * M + -χ * (M / σ) = 0 := by ring
    exact (show M - 1 ≤ 0 by linarith).trans (le_max_left _ _)
  · have := mul_le_mul_of_nonneg_left hb.1 hχ.le
    have : χ / σ * M - χ * (m / σ) = χ / σ * (M - m) := by ring
    exact (show M - 1 ≤ χ / σ * (M - m) by linarith).trans (le_max_right _ _)

private lemma min_point_contraction {K : ℝ → ℝ} (hK : IsAdmissibleKernel K) {χ σ c m M : ℝ}
    (hσ : 0 < σ) {w : ℝ → ℝ} (hw : ContDiff ℝ 2 w) (hm_pos : 0 < m)
    (hbounds : ∀ x, m ≤ w x ∧ w x ≤ M) (hw0 : w 0 = m)
    (hode0 : -c * deriv w 0 + advectionDeriv K χ σ w 0 * w 0 + advection K χ σ w 0 * deriv w 0 =
      deriv (deriv w) 0 + w 0 * (1 - w 0)) :
    1 - m ≤ max 0 (χ / σ * (M - m)) := by
  have hw_d1 : ContDiff ℝ 1 (deriv w) := by simpa [iteratedDeriv_one] using hw.iterate_deriv' 1 1
  have htest := ODE.deriv_eq_zero_and_deriv2_nonneg_of_isLocalMin
    (Filter.Eventually.of_forall fun y ↦ hw0.symm ▸ (hbounds y).1)
    (Filter.Eventually.of_forall fun t ↦ (hw.differentiable (by decide) t).hasDerivAt)
    (hw_d1.differentiable one_ne_zero 0).hasDerivAt
  rw [htest.1, mul_zero, zero_add, mul_zero, add_zero, hw0] at hode0
  have hle : 1 - m ≤ advectionDeriv K χ σ w 0 := by nlinarith [htest.2]
  have hb := symSum_kernel_bounds hK hσ hw.continuous hbounds
  rw [advectionDeriv_apply, hw0] at hle
  rcases le_or_gt χ 0 with hχ | hχ
  · have := mul_le_mul_of_nonpos_left hb.1 hχ
    have : -(χ / σ) * m + χ * (m / σ) = 0 := by ring
    exact (show 1 - m ≤ 0 by linarith).trans (le_max_left _ _)
  · have := mul_le_mul_of_nonneg_left hb.2 hχ.le
    have : -(χ / σ) * m + χ * (M / σ) = χ / σ * (M - m) := by ring
    exact (show 1 - m ≤ χ / σ * (M - m) by linarith).trans (le_max_right _ _)

/-- **Upper bound on traveling-wave profiles (`l:upper_bound`)**: any positive bounded `C²`
solution of the traveling-wave equation with `σ > 0` and `χ / σ < 1 / 2` satisfies
`u(x) ≤ max 1 (1 - χ / σ)⁻¹` for all `x ∈ ℝ`. -/
theorem travelingWave_upper_bound {K : ℝ → ℝ} (hK : IsAdmissibleKernel K)
    {χ σ c : ℝ} (hσ : 0 < σ) (hχσ : χ / σ < 1 / 2) {u : ℝ → ℝ}
    (h : IsTravelingWaveEquation K χ σ c u) (x : ℝ) :
    u x ≤ max 1 (1 - χ / σ)⁻¹ := by
  obtain ⟨M_bd, hM_bd⟩ := h.bounded
  have hbdd : BddAbove (Set.range u) :=
    ⟨M_bd, by rintro _ ⟨y, rfl⟩; exact (le_abs_self _).trans (hM_bd y)⟩
  have hne : (Set.range u).Nonempty := ⟨u 0, 0, rfl⟩
  let M : ℝ := sSup (Set.range u)
  have hle_M : ∀ y, u y ≤ M := fun y ↦ le_csSup hbdd ⟨y, rfl⟩
  have hM_pos : 0 < M := (h.pos 0).trans_le (hle_M 0)
  suffices hM_le : M ≤ max 1 (1 - χ / σ)⁻¹ from (hle_M x).trans hM_le
  have hex : ∀ n : ℕ, ∃ y : ℝ, M - 1 / ((n : ℝ) + 1) < u y := fun n ↦ by
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    obtain ⟨_, ⟨y, rfl⟩, hy⟩ :=
      exists_lt_of_lt_csSup hne (show M - 1 / ((n : ℝ) + 1) < M by linarith)
    exact ⟨y, hy⟩
  choose xSeq hxSeq using hex
  obtain ⟨φ, w, hφ, hw_cd, _, hpt0, hode⟩ := exists_translation_limit hK hσ h xSeq
  have hlb_lim : Filter.Tendsto (fun k ↦ M - 1 / ((φ k : ℝ) + 1)) Filter.atTop (nhds M) := by
    have hinv : Filter.Tendsto (fun k ↦ (1 : ℝ) / ((φ k : ℝ) + 1)) Filter.atTop (nhds 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
    simpa using tendsto_const_nhds.sub hinv
  have hw0 : w 0 = M := le_antisymm
    (le_of_tendsto (hpt0 0) (Eventually.of_forall fun k ↦ hle_M _))
    (le_of_tendsto_of_tendsto hlb_lim (hpt0 0)
      (Eventually.of_forall fun k ↦ by simpa only [zero_add] using (hxSeq (φ k)).le))
  have hw_bds : ∀ y, 0 ≤ w y ∧ w y ≤ M := fun y ↦
    ⟨ge_of_tendsto (hpt0 y) (Eventually.of_forall fun k ↦ h.nonneg _),
     le_of_tendsto (hpt0 y) (Eventually.of_forall fun k ↦ hle_M _)⟩
  have hmax := max_point_contraction hK hσ hw_cd hM_pos hw_bds hw0 (hode 0)
  rw [sub_zero] at hmax
  rcases max_choice (0 : ℝ) (χ / σ * M) with h0 | h1
  · rw [h0] at hmax; exact (show M ≤ 1 by linarith).trans (le_max_left _ _)
  · rw [h1] at hmax
    have hpos : 0 < 1 - χ / σ := by linarith
    have hle_inv : M ≤ (1 - χ / σ)⁻¹ := by
      rw [← one_div, le_div_iff₀ hpos]; nlinarith
    exact hle_inv.trans (le_max_right _ _)

/-- **Advection and advection-derivative bounds (`l:convolution_bounds`)** for any solution of the
traveling-wave equation with `σ > 0` and `χ / σ < 1 / 2`. -/
theorem travelingWave_advection_bounds {K : ℝ → ℝ} (hK : IsAdmissibleKernel K)
    {χ σ c : ℝ} (hσ : 0 < σ) (hχσ : χ / σ < 1 / 2) {u : ℝ → ℝ}
    (h : IsTravelingWaveEquation K χ σ c u) (x : ℝ) :
    |advection K χ σ u x| ≤ |χ| / 2 * max 1 (1 - χ / σ)⁻¹ ∧
      |advectionDeriv K χ σ u x| ≤ |χ| / σ * max 1 (1 - χ / σ)⁻¹ := by
  have hM : ∀ y, 0 ≤ u y ∧ u y ≤ max 1 (1 - χ / σ)⁻¹ :=
    fun y ↦ ⟨h.nonneg y, travelingWave_upper_bound hK hσ hχσ h y⟩
  exact ⟨abs_advection_le hK hσ h.continuous hM x, abs_advectionDeriv_le hK hσ h.continuous hM x⟩

/-! ### 4. Small-Amplitude Monotonicity (`l:monotonicity`) -/

/-- The monotonicity threshold `ū_mon` of `l:monotonicity`:
`(1 - χ / (2 σ))⁻¹` when `χ ≤ 0`, and `(1 - 2 χ / σ) / (1 - χ / σ)²` when `χ > 0`. -/
noncomputable def monThreshold (χ σ : ℝ) : ℝ :=
  if χ ≤ 0 then (1 - χ / (2 * σ))⁻¹ else (1 - 2 * χ / σ) / (1 - χ / σ) ^ 2

lemma monThreshold_def (χ σ : ℝ) :
    monThreshold χ σ =
      if χ ≤ 0 then (1 - χ / (2 * σ))⁻¹ else (1 - 2 * χ / σ) / (1 - χ / σ) ^ 2 := rfl

lemma monThreshold_pos {χ σ : ℝ} (hσ : 0 < σ) (hχσ : χ / σ < 1 / 2) :
    0 < monThreshold χ σ := by
  rw [monThreshold_def]; split_ifs with hχ
  · exact inv_pos.mpr (by linarith [div_nonpos_of_nonpos_of_nonneg hχ (by positivity : 0 ≤ 2 * σ)])
  · have : 2 * χ / σ = 2 * (χ / σ) := by ring
    exact div_pos (by linarith) (sq_pos_of_pos (by linarith))

lemma monThreshold_le_one {χ σ : ℝ} (hσ : 0 < σ) (hχσ : χ / σ < 1 / 2) :
    monThreshold χ σ ≤ 1 := by
  rw [monThreshold_def]; split_ifs with hχ
  · exact inv_le_one_of_one_le₀
      (by linarith [div_nonpos_of_nonpos_of_nonneg hχ (by positivity : 0 ≤ 2 * σ)])
  · rw [div_le_one (sq_pos_of_pos (by linarith))]
    have hsq : 0 ≤ (χ / σ) ^ 2 := sq_nonneg _
    have hring : (1 - χ / σ) ^ 2 = 1 - 2 * χ / σ + (χ / σ) ^ 2 := by ring
    linarith

private lemma one_sub_u_sub_advectionDeriv_pos_of_chi_pos {K : ℝ → ℝ} (hK : IsAdmissibleKernel K)
    {χ σ c : ℝ} (hσ : 0 < σ) (hχ : 0 < χ) (hχσ : χ / σ < 1 / 2) {u : ℝ → ℝ}
    (h : IsTravelingWaveEquation K χ σ c u) {y : ℝ} (hy : u y < monThreshold χ σ) :
    0 < 1 - u y - advectionDeriv K χ σ u y := by
  have _ : IsFiniteMeasure (kernelMeasure K σ) := isFiniteMeasure_kernelMeasure hK hσ
  have h1m : 0 < 1 - χ / σ := by linarith
  have hinv_ge : 1 ≤ (1 - χ / σ)⁻¹ := (one_le_inv₀ h1m).mpr (by linarith [div_pos hχ hσ])
  have hu_le : ∀ z, u z ≤ (1 - χ / σ)⁻¹ := fun z ↦
    max_eq_right hinv_ge ▸ travelingWave_upper_bound hK hσ hχσ h z
  have hu_abs : ∀ z, |u z| ≤ (1 - χ / σ)⁻¹ := fun z ↦ by
    rw [abs_of_nonneg (h.nonneg z)]; exact hu_le z
  have hint := integrable_symSum_kernel hK hσ h.continuous hu_abs y
  have hint_le : ∫ t in Set.Ioi 0, (u (y - t) + u (y + t)) ∂(kernelMeasure K σ) ≤
      (1 - χ / σ)⁻¹ / σ := by
    calc _ ≤ ∫ _ in Set.Ioi 0, (2 * (1 - χ / σ)⁻¹) ∂(kernelMeasure K σ) :=
          integral_mono hint (integrable_const _) fun t ↦ by linarith [hu_le (y - t), hu_le (y + t)]
      _ = 1 / (2 * σ) * (2 * (1 - χ / σ)⁻¹) := by
          rw [setIntegral_const, smul_eq_mul, kernelMeasure_real_Ioi_zero hK hσ]
      _ = (1 - χ / σ)⁻¹ / σ := by field_simp [hσ.ne']
  have hv_le : χ * ∫ t in Set.Ioi 0, (u (y - t) + u (y + t)) ∂(kernelMeasure K σ) ≤
      χ / σ * (1 - χ / σ)⁻¹ := (mul_le_mul_of_nonneg_left hint_le hχ.le).trans_eq (by ring)
  rw [monThreshold_def, ite_eq_right_iff.mpr (fun hle ↦ (not_le.mpr hχ hle).elim)] at hy
  have hprod : u y * (1 - χ / σ) < (1 - 2 * χ / σ) / (1 - χ / σ) := by
    have hlt := mul_lt_mul_of_pos_right hy h1m
    rwa [show (1 - 2 * χ / σ) / (1 - χ / σ) ^ 2 * (1 - χ / σ) =
      (1 - 2 * χ / σ) / (1 - χ / σ) by field_simp [h1m.ne']] at hlt
  have hsum : (1 - 2 * χ / σ) / (1 - χ / σ) + χ / σ * (1 - χ / σ)⁻¹ = 1 := by
    rw [← one_div, mul_one_div, ← add_div, show 1 - 2 * χ / σ + χ / σ = 1 - χ / σ by ring,
      div_self h1m.ne']
  rw [advectionDeriv_apply]
  have hre : 1 - u y - (-(χ / σ) * u y +
      χ * ∫ t in Set.Ioi 0, (u (y - t) + u (y + t)) ∂(kernelMeasure K σ)) =
      1 - u y * (1 - χ / σ) -
      χ * ∫ t in Set.Ioi 0, (u (y - t) + u (y + t)) ∂(kernelMeasure K σ) := by ring
  rw [hre]; linarith

/-- **Small-amplitude monotonicity (`l:monotonicity`)**: for any traveling wave `(c, u)` with
`σ > 0` and `χ / σ < 1 / 2`, if `u(x) < monThreshold χ σ`, then `deriv u x ≤ 0`. -/
theorem travelingWave_deriv_nonpos_of_lt {K : ℝ → ℝ} (hK : IsAdmissibleKernel K)
    {χ σ c : ℝ} (hσ : 0 < σ) (hχσ : χ / σ < 1 / 2) {u : ℝ → ℝ}
    (h : IsTravelingWave K χ σ c u) {x : ℝ} (hx : u x < monThreshold χ σ) :
    deriv u x ≤ 0 := by
  by_contra hpos; push Not at hpos; have hEq := h.equation
  obtain ⟨L, hL⟩ := Filter.eventually_atBot.mp
    (h.tendsto_atBot.eventually (Ioi_mem_nhds (hx.trans_le (monThreshold_le_one hσ hχσ))))
  let a : ℝ := min L (x - 1)
  have ha_lt : a < x := (min_le_right L (x - 1)).trans_lt (by linarith)
  have ha_gt : ∀ z ≤ a, u x < u z := fun z hz ↦ hL z (hz.trans (min_le_left L (x - 1)))
  obtain ⟨y₀, hy₀, hmin_on⟩ := isCompact_Icc.exists_isMinOn ⟨x, right_mem_Icc.mpr ha_lt.le⟩
    hEq.continuous.continuousOn
  have hy₀_lt_ux : u y₀ < u x := by
    obtain ⟨δ, hδ, hball⟩ := Metric.tendsto_nhdsWithin_nhds.mp
      (hEq.hasDerivAt x).tendsto_slope_zero_left (deriv u x) hpos
    let t : ℝ := min (x - a) (δ / 2)
    have ht_pos : 0 < t := lt_min (sub_pos.mpr ha_lt) (by positivity)
    have hst := hball (show -t < 0 by linarith) (by
      rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos ht_pos]
      exact (min_le_right _ _).trans_lt (by linarith))
    rw [Real.dist_eq, smul_eq_mul, inv_neg, neg_mul] at hst
    have hquot : 0 < -(t⁻¹ * (u (x - t) - u x)) := by
      have h1 := (abs_lt.mp hst).1; rw [show x + -t = x - t by ring] at h1; linarith
    have hux_sub : u (x - t) < u x := by
      have := mul_pos ht_pos hquot
      have : t * (-(t⁻¹ * (u (x - t) - u x))) = -(u (x - t) - u x) := by field_simp [ht_pos.ne']
      linarith
    exact (hmin_on ⟨by linarith [min_le_left (x - a) (δ / 2)], by linarith⟩).trans_lt hux_sub
  have hy₀_gt_a : a < y₀ := lt_of_le_of_ne hy₀.1 fun heq ↦ by
    have := ha_gt a le_rfl; rw [heq] at this; linarith
  have hy₀_lt_x : y₀ < x := lt_of_le_of_ne hy₀.2 fun heq ↦ by rw [heq] at hy₀_lt_ux; linarith
  have htest := ODE.deriv_eq_zero_and_deriv2_nonneg_of_isLocalMin
    (hmin_on.isLocalMin (Icc_mem_nhds hy₀_gt_a hy₀_lt_x))
    (Filter.Eventually.of_forall fun t ↦ hEq.hasDerivAt t) (hEq.hasDerivAt_deriv y₀)
  have hleft : ∀ z < y₀, u y₀ ≤ u z := fun z hz ↦ by
    rcases le_or_gt z a with hza | hza
    · exact hy₀_lt_ux.le.trans (ha_gt z hza).le
    · exact hmin_on ⟨hza.le, hz.le.trans hy₀.2⟩
  have hpos_coeff : 0 < 1 - u y₀ - advectionDeriv K χ σ u y₀ := by
    rcases le_or_gt χ 0 with hχ | hχ
    · have _ : IsFiniteMeasure (kernelMeasure K σ) := isFiniteMeasure_kernelMeasure hK hσ
      have hint := integrable_symSum_kernel hK hσ hEq.continuous
        (Classical.choose_spec hEq.bounded) y₀
      have hint_ge : u y₀ / (2 * σ) ≤
          ∫ t in Set.Ioi 0, (u (y₀ - t) + u (y₀ + t)) ∂(kernelMeasure K σ) := by
        calc u y₀ / (2 * σ) = 1 / (2 * σ) * u y₀ := by ring
          _ = ∫ _ in Set.Ioi 0, u y₀ ∂(kernelMeasure K σ) := by
              rw [setIntegral_const, smul_eq_mul, kernelMeasure_real_Ioi_zero hK hσ]
          _ ≤ _ := setIntegral_mono_on (integrable_const _) hint measurableSet_Ioi fun t ht ↦ by
              linarith [hleft (y₀ - t) (by linarith [Set.mem_Ioi.mp ht]), hEq.nonneg (y₀ + t)]
      have hmul := mul_le_mul_of_nonneg_left hint_ge (neg_nonneg.mpr hχ)
      have hy₀_lt_mon : u y₀ < (1 - χ / (2 * σ))⁻¹ := by
        have hlt := hy₀_lt_ux.trans hx
        rwa [monThreshold_def, ite_eq_left_iff.mpr (fun hnot ↦ (hnot hχ).elim)] at hlt
      have hden_pos : 0 < 1 - χ / (2 * σ) := by
        linarith [div_nonpos_of_nonpos_of_nonneg hχ (by positivity : 0 ≤ 2 * σ)]
      have hprod : u y₀ * (1 - χ / (2 * σ)) < 1 := by
        simpa [inv_mul_cancel₀ hden_pos.ne'] using mul_lt_mul_of_pos_right hy₀_lt_mon hden_pos
      rw [advectionDeriv_apply]
      have hring : 1 - u y₀ - (-(χ / σ) * u y₀ +
          χ * ∫ t in Set.Ioi 0, (u (y₀ - t) + u (y₀ + t)) ∂(kernelMeasure K σ)) =
          1 - u y₀ * (1 - χ / (2 * σ)) +
          (-χ * ∫ t in Set.Ioi 0, (u (y₀ - t) + u (y₀ + t)) ∂(kernelMeasure K σ) -
            (-χ * (u y₀ / (2 * σ)))) := by ring
      rw [hring]; linarith
    · exact one_sub_u_sub_advectionDeriv_pos_of_chi_pos hK hσ hχ hχσ hEq (hy₀_lt_ux.trans hx)
  have hode := hEq.ode_linear_form hK hσ y₀; rw [htest.1, mul_zero, add_zero] at hode
  linarith [htest.2, mul_pos hpos_coeff (hEq.pos y₀)]

/-! ### 5. Convergence to `1` at `-∞` (`l:one`) -/

private lemma advectionDeriv_tendsto_zero_of_tendsto_atBot {K : ℝ → ℝ} (hK : IsAdmissibleKernel K)
    {χ σ L : ℝ} (hσ : 0 < σ) {u : ℝ → ℝ} (hu : Continuous u) (hbdd : ∃ M, ∀ y, |u y| ≤ M)
    (huL : Filter.Tendsto u Filter.atBot (nhds L)) :
    Filter.Tendsto (advectionDeriv K χ σ u) Filter.atBot (nhds 0) := by
  obtain ⟨M, hM⟩ := hbdd
  have _ : IsFiniteMeasure (kernelMeasure K σ) := isFiniteMeasure_kernelMeasure hK hσ
  have hint : Filter.Tendsto
      (fun x ↦ ∫ y in Set.Ioi 0, (u (x - y) + u (x + y)) ∂(kernelMeasure K σ))
      Filter.atBot (nhds (∫ _ in Set.Ioi 0, (2 * L) ∂(kernelMeasure K σ))) :=
    MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ 2 * M)
      (Eventually.of_forall fun _ ↦
        ((hu.comp (continuous_const.sub continuous_id)).add
          (hu.comp (continuous_const.add continuous_id))).aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ ae_of_all _ fun y ↦ by
        rw [Real.norm_eq_abs]
        linarith [abs_add_le (u (x - y)) (u (x + y)), hM (x - y), hM (x + y)])
      (integrable_const (2 * M))
      (ae_of_all _ fun y ↦ by
        have h1 : Filter.Tendsto (fun x : ℝ ↦ u (x - y)) Filter.atBot (nhds L) :=
          huL.comp (by simpa [sub_eq_add_neg] using
            (tendsto_id (α := ℝ) (x := Filter.atBot)).atBot_add (tendsto_const_nhds (x := -y)))
        have h2 : Filter.Tendsto (fun x : ℝ ↦ u (x + y)) Filter.atBot (nhds L) :=
          huL.comp ((tendsto_id (α := ℝ) (x := Filter.atBot)).atBot_add
            (tendsto_const_nhds (x := y)))
        simpa [two_mul] using h1.add h2)
  rw [show ∫ _ in Set.Ioi 0, (2 * L) ∂(kernelMeasure K σ) = L / σ by
    rw [setIntegral_const, smul_eq_mul, kernelMeasure_real_Ioi_zero hK hσ]; field_simp [hσ.ne']]
    at hint
  simpa only [advectionDeriv_def, show -(χ / σ) * L + χ * (L / σ) = 0 by ring] using
    (huL.const_mul (-(χ / σ))).add (hint.const_mul χ)

private lemma tendsto_zero_atBot_of_integral_bdd {g : ℝ → ℝ} {L B : ℝ}
    (hg_cont : Continuous g) (hg_nn : ∀ x, 0 ≤ g x)
    (hg_lip : ∀ x y, |g x - g y| ≤ L * |x - y|) (hL_nn : 0 ≤ L)
    (hint_bdd : ∀ a b, a ≤ b → ∫ y in a..b, g y ≤ B) :
    Filter.Tendsto g Filter.atBot (nhds 0) := by
  rw [tendsto_atBot_iff_abs]; intro ε hε; by_contra hnot; push Not at hnot
  let hstep : ℝ := ε / (2 * L + 1); have hh_pos : 0 < hstep := by dsimp [hstep]; positivity
  have hpiece : ∀ x₀, ε ≤ g x₀ → ε / 2 * hstep ≤ ∫ y in (x₀ - hstep)..x₀, g y := fun x₀ hx₀ ↦ by
    have hge : ∀ y ∈ Set.Icc (x₀ - hstep) x₀, ε / 2 ≤ g y := fun y hy ↦ by
      have hxy : |x₀ - y| ≤ hstep := abs_le.mpr ⟨by linarith [hy.2], by linarith [hy.1]⟩
      have hLh : L * hstep ≤ ε / 2 := by
        dsimp [hstep]; rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
      linarith [(abs_le.mp (hg_lip x₀ y)).2, mul_le_mul_of_nonneg_left hxy hL_nn]
    calc ε / 2 * hstep = ∫ _ in (x₀ - hstep)..x₀, (ε / 2) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      _ ≤ _ := intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
          (hg_cont.intervalIntegrable _ _) hge
  have hstep_ex : ∀ a : ℝ, ∃ x ≤ a, ε ≤ g x := fun a ↦ by
    obtain ⟨x, hxa, hdist⟩ := hnot a
    rw [sub_zero, abs_of_nonneg (hg_nn x)] at hdist; exact ⟨x, hxa, hdist⟩
  let x₀ := Classical.choose (hstep_ex 0)
  have hbuild_ex : ∀ n : ℕ, ∃ x : ℝ, (∀ y, y = x → ε ≤ g y) ∧
      ((n + 1 : ℕ) : ℝ) * (ε / 2 * hstep) ≤ ∫ y in (x - hstep)..x₀, g y ∧ x ≤ x₀ := fun n ↦ by
    induction n with
    | zero =>
      exact ⟨x₀, fun _ hy ↦ hy ▸ (Classical.choose_spec (hstep_ex 0)).2,
        by simpa using hpiece x₀ (Classical.choose_spec (hstep_ex 0)).2, le_rfl⟩
    | succ k ih =>
      obtain ⟨xk, _, hsum_k, hxk_le⟩ := ih
      obtain ⟨xnext, hxnext_le, hgnext⟩ := hstep_ex (xk - hstep - 1)
      refine ⟨xnext, fun _ hy ↦ hy ▸ hgnext, ?_, by linarith⟩
      have h1 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (hg_cont.intervalIntegrable (xnext - hstep) xnext)
        (hg_cont.intervalIntegrable xnext (xk - hstep))
      have h2 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (hg_cont.intervalIntegrable (xnext - hstep) (xk - hstep))
        (hg_cont.intervalIntegrable (xk - hstep) x₀)
      have hmid : 0 ≤ ∫ y in xnext..(xk - hstep), g y :=
        intervalIntegral.integral_nonneg (μ := volume) (a := xnext) (b := xk - hstep)
          (by linarith) (fun y _ ↦ hg_nn y)
      have hcur := hpiece xnext hgnext
      have hcast : (((k + 1 + 1 : ℕ) : ℝ)) = ((k + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
      rw [hcast]; linarith
  let N : ℕ := Nat.floor (B / (ε / 2 * hstep)) + 1
  obtain ⟨xN, _, hsum_N, hxN_le⟩ := hbuild_ex N
  have hle_B := hint_bdd (xN - hstep) x₀ (by linarith)
  have hN_gt : B < ((N + 1 : ℕ) : ℝ) * (ε / 2 * hstep) :=
    (div_lt_iff₀ (by positivity : 0 < ε / 2 * hstep)).mp <| by
      dsimp [N]; push_cast; linarith [Nat.lt_floor_add_one (B / (ε / 2 * hstep))]
  linarith

private lemma tendsto_one_atBot_of_chi_nonpos {K : ℝ → ℝ} (hK : IsAdmissibleKernel K)
    {χ σ c : ℝ} (hσ : 0 < σ) (hχ : χ ≤ 0) (hc : 0 < c) {u : ℝ → ℝ}
    (h : IsTravelingWaveEquation K χ σ c u) (hTop : Filter.Tendsto u Filter.atTop (nhds 0)) :
    Filter.Tendsto u Filter.atBot (nhds 1) := by
  have hχσ : χ / σ < 1 / 2 := (div_nonpos_of_nonpos_of_nonneg hχ hσ.le).trans_lt (by norm_num)
  have hu_le1 : ∀ x, u x ≤ 1 := fun x ↦ by
    have hinv : (1 - χ / σ)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by linarith [div_nonpos_of_nonpos_of_nonneg hχ hσ.le])
    simpa [max_eq_left hinv] using travelingWave_upper_bound hK hσ hχσ h x
  obtain ⟨_, M₁, M₂, _, _, hM₁_nn, _, _, _, hM₁, hM₂, _⟩ :=
    travelingWaveEquation_c2_lip_bounds hK hσ h
  have hv_bd := fun x ↦ (travelingWave_advection_bounds hK hσ hχσ h x).1
  have hcg : Continuous (fun y ↦ u y * (1 - u y)) :=
    h.continuous.mul (continuous_const.sub h.continuous)
  have hftc : ∀ a b : ℝ, ∫ y in a..b, u y * (1 - u y) =
      (-c * u b + advection K χ σ u b * u b - deriv u b) -
      (-c * u a + advection K χ σ u a * u a - deriv u a) := fun a b ↦ by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun z ↦ -c * u z + advection K χ σ u z * u z - deriv u z)
      (f' := fun y ↦ u y * (1 - u y)) (fun y _ ↦ ?_) (hcg.intervalIntegrable a b)
    have h1 := (((h.hasDerivAt y).const_mul (-c)).fun_add
      ((hasDerivAt_advection hK (χ := χ) hσ h.continuous h.bounded y).fun_mul
        (h.hasDerivAt y))).fun_sub (h.hasDerivAt_deriv y)
    convert h1 using 1; linarith [h.ode_expanded hK hσ y]
  let B : ℝ := 2 * (c + |χ| / 2 * max 1 (1 - χ / σ)⁻¹ + M₁)
  have hint_bdd : ∀ a b : ℝ, a ≤ b → ∫ y in a..b, u y * (1 - u y) ≤ B := fun a b _ ↦ by
    rw [hftc a b]
    have hpt : ∀ z, |-c * u z + advection K χ σ u z * u z - deriv u z| ≤
        c + |χ| / 2 * max 1 (1 - χ / σ)⁻¹ + M₁ := fun z ↦ by
      have hu1 : |u z| ≤ 1 := by rw [abs_of_nonneg (h.nonneg z)]; exact hu_le1 z
      have h1 : |-c * u z| ≤ c := by
        rw [abs_mul, abs_neg, abs_of_pos hc]; nlinarith [abs_nonneg (u z)]
      have h2 : |advection K χ σ u z * u z| ≤ |χ| / 2 * max 1 (1 - χ / σ)⁻¹ := by
        rw [abs_mul]
        exact (mul_le_mul (hv_bd z) hu1 (abs_nonneg _) (by positivity)).trans_eq (mul_one _)
      linarith [abs_sub (-c * u z + advection K χ σ u z * u z) (deriv u z),
        abs_add_le (-c * u z) (advection K χ σ u z * u z), hM₁ z]
    have := abs_le.mp (hpt b); have := abs_le.mp (hpt a); dsimp [B]; linarith
  have hg_nn : ∀ y, 0 ≤ u y * (1 - u y) := fun y ↦ mul_nonneg (h.nonneg y) (by linarith [hu_le1 y])
  have hg_lip : ∀ x y, |u x * (1 - u x) - u y * (1 - u y)| ≤ 3 * M₁ * |x - y| := fun x y ↦ by
    have hmv := mvt_lip_univ h.hasDerivAt hM₁ x y
    rw [show u x * (1 - u x) - u y * (1 - u y) = (1 - u x - u y) * (u x - u y) by ring, abs_mul]
    have h1 : |1 - u x - u y| ≤ 3 := abs_le.mpr
      ⟨by linarith [hu_le1 x, hu_le1 y], by linarith [h.nonneg x, h.nonneg y]⟩
    exact (mul_le_mul h1 hmv (abs_nonneg _) (by norm_num)).trans_eq (by ring)
  have hg_zero : Filter.Tendsto (fun x ↦ u x * (1 - u x)) Filter.atBot (nhds 0) :=
    tendsto_zero_atBot_of_integral_bdd hcg hg_nn hg_lip (by positivity) hint_bdd
  obtain ⟨X₀, hX₀_dist⟩ := (tendsto_atBot_iff_abs.mp hg_zero) (3 / 16) (by norm_num)
  have hX₀ : ∀ x ≤ X₀, u x < 1 / 4 ∨ 3 / 4 < u x := fun x hx ↦ by
    have h1 := hX₀_dist x hx; rw [sub_zero, abs_of_nonneg (hg_nn x)] at h1
    by_contra hnot; push Not at hnot; nlinarith
  have hconn : (∀ x ≤ X₀, u x < 1 / 4) ∨ (∀ x ≤ X₀, 3 / 4 < u x) := by
    rcases hX₀ X₀ le_rfl with hlt | hgt
    · left; intro x hx; by_contra hge; push Not at hge
      have hgx := (hX₀ x hx).resolve_left (not_lt.mpr hge)
      obtain ⟨z, hz, huz⟩ := intermediate_value_Icc' hx h.continuous.continuousOn
        (show (1 / 2 : ℝ) ∈ Set.Icc (u X₀) (u x) from ⟨by linarith, by linarith⟩)
      rcases hX₀ z hz.2 with h1 | h2 <;> linarith
    · right; intro x hx; by_contra hle; push Not at hle
      have hlt := (hX₀ x hx).resolve_right (not_lt.mpr hle)
      obtain ⟨z, hz, huz⟩ := intermediate_value_Icc hx h.continuous.continuousOn
        (show (1 / 2 : ℝ) ∈ Set.Icc (u x) (u X₀) from ⟨by linarith, by linarith⟩)
      rcases hX₀ z hz.2 with h1 | h2 <;> linarith
  rcases hconn with hsmall | hlarge
  · exfalso
    have hBot0 : Filter.Tendsto u Filter.atBot (nhds 0) := by
      rw [tendsto_atBot_iff_abs]; intro ε hε
      obtain ⟨X₁, hX₁⟩ := (tendsto_atBot_iff_abs.mp hg_zero) (3 / 4 * ε) (by positivity)
      refine ⟨min X₀ X₁, fun x hx ↦ ?_⟩
      have hx0 := hsmall x (hx.trans (min_le_left _ _))
      have hx1 := hX₁ x (hx.trans (min_le_right _ _))
      rw [sub_zero, abs_of_nonneg (hg_nn x)] at hx1
      rw [sub_zero, abs_of_nonneg (h.nonneg x)]; nlinarith
    have hv_top :=
      advection_tendsto_zero_of_tendsto_atTop hK (χ := χ) hσ h.continuous h.bounded hTop
    have hv_bot :=
      advection_tendsto_zero_of_tendsto_atBot hK (χ := χ) hσ h.continuous h.bounded hBot0
    have hF_top : Filter.Tendsto (fun x ↦ -c * u x + advection K χ σ u x * u x - deriv u x)
        Filter.atTop (nhds 0) := by
      simpa using ((hTop.const_mul (-c)).add (hv_top.mul hTop)).sub
        (tendsto_deriv_zero_of_tendsto_atTop h.contDiff ⟨M₂, hM₂⟩ hTop)
    have hF_bot : Filter.Tendsto (fun x ↦ -c * u x + advection K χ σ u x * u x - deriv u x)
        Filter.atBot (nhds 0) := by
      simpa using ((hBot0.const_mul (-c)).add (hv_bot.mul hBot0)).sub
        (tendsto_deriv_zero_of_tendsto_atBot h.contDiff ⟨M₂, hM₂⟩ hBot0)
    obtain ⟨Z, hZ⟩ := Filter.eventually_atTop.mp (hTop.eventually (Iio_mem_nhds zero_lt_one))
    let R₀ : ℝ := |Z| + 1; have hR₀_pos : 0 < R₀ := by dsimp [R₀]; positivity
    have hpos_int : 0 < ∫ y in (-R₀)..R₀, u y * (1 - u y) :=
      intervalIntegral.integral_pos (by linarith) hcg.continuousOn (fun y _ ↦ hg_nn y)
        ⟨Z, abs_le.mp (by dsimp [R₀]; linarith), mul_pos (h.pos Z) (sub_pos.mpr (hZ Z le_rfl))⟩
    have hF_lim : Filter.Tendsto (fun R : ℝ ↦ ∫ y in (-R)..R, u y * (1 - u y))
        Filter.atTop (nhds 0) := by
      have hsub := hF_top.sub (hF_bot.comp tendsto_neg_atTop_atBot); rw [sub_self] at hsub
      exact hsub.congr fun R ↦ (hftc (-R) R).symm
    have hge_pos : ∀ R ≥ R₀, ∫ y in (-R₀)..R₀, u y * (1 - u y) ≤
        ∫ y in (-R)..R, u y * (1 - u y) := fun R hR ↦ by
      have h1 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (hcg.intervalIntegrable (-R) (-R₀)) (hcg.intervalIntegrable (-R₀) R₀)
      have h2 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (hcg.intervalIntegrable (-R) R₀) (hcg.intervalIntegrable R₀ R)
      have ha : 0 ≤ ∫ y in (-R)..(-R₀), u y * (1 - u y) :=
        intervalIntegral.integral_nonneg (by linarith) (fun y _ ↦ hg_nn y)
      have hb : 0 ≤ ∫ y in R₀..R, u y * (1 - u y) :=
        intervalIntegral.integral_nonneg hR (fun y _ ↦ hg_nn y)
      linarith
    linarith [ge_of_tendsto hF_lim ((Filter.eventually_ge_atTop R₀).mono hge_pos)]
  · rw [tendsto_atBot_iff_abs]; intro ε hε
    obtain ⟨X₁, hX₁⟩ := (tendsto_atBot_iff_abs.mp hg_zero) (3 / 4 * ε) (by positivity)
    refine ⟨min X₀ X₁, fun x hx ↦ ?_⟩
    have hx0 := hlarge x (hx.trans (min_le_left _ _))
    have hx1 := hX₁ x (hx.trans (min_le_right _ _))
    rw [sub_zero, abs_of_nonneg (hg_nn x)] at hx1
    rw [abs_of_nonpos (by linarith [hu_le1 x]), neg_sub]; nlinarith

private lemma exists_pos_lower_bound_atBot_of_chi_pos {K : ℝ → ℝ} (hK : IsAdmissibleKernel K)
    {χ σ c : ℝ} (hσ : 0 < σ) (hχ : 0 < χ) (hχσ : χ / σ < 1 / 2) (hc : 0 < c) {u : ℝ → ℝ}
    (h : IsTravelingWaveEquation K χ σ c u) :
    ∃ (θ X : ℝ), 0 < θ ∧ ∀ x ≤ X, θ ≤ u x := by
  let η : ℝ := monThreshold χ σ; have hη_pos : 0 < η := monThreshold_pos hσ hχσ
  have hno_min : ∀ y, IsLocalMin u y → η ≤ u y := fun y hmin ↦ by
    by_contra hlt; push Not at hlt
    have htest := ODE.deriv_eq_zero_and_deriv2_nonneg_of_isLocalMin hmin
      (Filter.Eventually.of_forall fun t ↦ h.hasDerivAt t) (h.hasDerivAt_deriv y)
    have hode := h.ode_linear_form hK hσ y; rw [htest.1, mul_zero, add_zero] at hode
    linarith [htest.2, mul_pos (one_sub_u_sub_advectionDeriv_pos_of_chi_pos hK hσ hχ hχσ h hlt)
      (h.pos y)]
  by_contra hnot; push Not at hnot
  obtain ⟨x₁, hx₁_le, hux₁⟩ := hnot (min (η / 2) (u 0 / 2)) (-1)
    (lt_min (by positivity) (by have := h.pos 0; positivity))
  have hux₁_lt_η : u x₁ < η := hux₁.trans_le ((min_le_left _ _).trans (by linarith))
  have hux₁_lt_u0 : u x₁ < u 0 := hux₁.trans_le ((min_le_right _ _).trans (by linarith [h.pos 0]))
  have hle_x₁ : ∀ x ≤ x₁, u x ≤ u x₁ := fun x hx ↦ by
    by_contra hgt; push Not at hgt
    obtain ⟨y₀, hy₀, hmin⟩ := isCompact_Icc.exists_isMinOn (s := Set.Icc x 0)
      ⟨x₁, hx, by linarith⟩ h.continuous.continuousOn
    have huy₀_le : u y₀ ≤ u x₁ := hmin ⟨hx, by linarith⟩
    have hy₀_gt : x < y₀ := lt_of_le_of_ne hy₀.1 fun heq ↦ by rw [heq] at hgt; linarith
    have hy₀_lt : y₀ < 0 := lt_of_le_of_ne hy₀.2 fun heq ↦ by rw [heq] at huy₀_le; linarith
    linarith [hno_min y₀ (hmin.isLocalMin (Icc_mem_nhds hy₀_gt hy₀_lt)), huy₀_le.trans_lt hux₁_lt_η]
  have hmono : MonotoneOn u (Set.Iic x₁) := fun a ha b hb hab ↦ by
    by_contra hgt; push Not at hgt
    have hub_lt_η : u b < η := (hle_x₁ b hb).trans_lt hux₁_lt_η
    have hub_lt_u0 : u b < u 0 := (hle_x₁ b hb).trans_lt hux₁_lt_u0
    have hb0 : b ≤ 0 := by linarith [Set.mem_Iic.mp hb]
    obtain ⟨y₀, hy₀, hmin⟩ := isCompact_Icc.exists_isMinOn (s := Set.Icc a 0)
      ⟨b, hab, hb0⟩ h.continuous.continuousOn
    have huy₀_le : u y₀ ≤ u b := hmin ⟨hab, hb0⟩
    have hy₀_gt : a < y₀ := lt_of_le_of_ne hy₀.1 fun heq ↦ by rw [heq] at hgt; linarith
    have hy₀_lt : y₀ < 0 := lt_of_le_of_ne hy₀.2 fun heq ↦ by rw [heq] at huy₀_le; linarith
    linarith [hno_min y₀ (hmin.isLocalMin (Icc_mem_nhds hy₀_gt hy₀_lt)), huy₀_le.trans_lt hub_lt_η]
  have hBot0 : Filter.Tendsto u Filter.atBot (nhds 0) := by
    rw [tendsto_atBot_iff_abs]; intro ε hε
    obtain ⟨x₂, hx₂_le, hux₂⟩ := hnot ε x₁ hε
    refine ⟨x₂, fun x hx ↦ ?_⟩
    rw [sub_zero, abs_of_nonneg (h.nonneg x)]
    exact (hmono (hx.trans hx₂_le) hx₂_le hx).trans_lt hux₂
  obtain ⟨X₁, hX₁⟩ := (tendsto_atBot_iff_abs.mp hBot0) (1 / 4) (by norm_num)
  obtain ⟨X₂, hX₂⟩ := (tendsto_atBot_iff_abs.mp
    (advection_tendsto_zero_of_tendsto_atBot hK (χ := χ) hσ h.continuous h.bounded hBot0))
    (c / 2) (by positivity)
  obtain ⟨X₃, hX₃⟩ := (tendsto_atBot_iff_abs.mp
    (advectionDeriv_tendsto_zero_of_tendsto_atBot hK (χ := χ) hσ h.continuous h.bounded hBot0))
    (1 / 4) (by norm_num)
  let L : ℝ := min (x₁ - 1) (min X₁ (min X₂ X₃))
  have hdu_nonneg : ∀ x ≤ L, 0 ≤ deriv u x := fun x hx ↦ by
    have hx_lt : x < x₁ := hx.trans_lt ((min_le_left _ _).trans_lt (by linarith))
    refine ge_of_tendsto (h.hasDerivAt x).tendsto_slope_zero_left ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht_neg : t < 0 := Set.mem_Iio.mp ht
    rw [smul_eq_mul]
    have hsub : u (x + t) ≤ u x := hmono (a := x + t) (b := x)
      (show x + t ≤ x₁ by linarith) hx_lt.le (by linarith)
    exact mul_nonneg_of_nonpos_of_nonpos (inv_nonpos.mpr ht_neg.le) (sub_nonpos.mpr hsub)
  have hd2u_neg : ∀ x ≤ L, deriv (deriv u) x < 0 := fun x hx ↦ by
    have hx1 : u x < 1 / 4 := by
      have h1 := hX₁ x (hx.trans ((min_le_right _ _).trans (min_le_left _ _)))
      rwa [sub_zero, abs_of_nonneg (h.nonneg x)] at h1
    have hx2 : |advection K χ σ u x| < c / 2 := by
      simpa using hX₂ x (hx.trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_left _ _))))
    have hx3 : |advectionDeriv K χ σ u x| < 1 / 4 := by
      simpa using hX₃ x (hx.trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_right _ _))))
    have h1 : 0 ≤ (c - advection K χ σ u x) * deriv u x :=
      mul_nonneg (by linarith [(abs_lt.mp hx2).2]) (hdu_nonneg x hx)
    have h2 : 0 < (1 - u x - advectionDeriv K χ σ u x) * u x :=
      mul_pos (by linarith [(abs_lt.mp hx3).2]) (h.pos x)
    linarith [h.ode_linear_form hK hσ x]
  have hanti_du : ∀ a b, a ≤ b → b ≤ L → deriv u b ≤ deriv u a := fun a b hab hb ↦
    antitoneOn_of_deriv_nonpos (convex_Iic L) h.contDiff_deriv.continuous.continuousOn
      (fun t _ ↦ (h.hasDerivAt_deriv t).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ (hd2u_neg t (interior_subset ht)).le) (hab.trans hb) hb hab
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (deriv u) (deriv (deriv u))
    (by linarith : L - 1 < L) h.contDiff_deriv.continuous.continuousOn
    (fun t _ ↦ h.hasDerivAt_deriv t)
  have hdu_pos : 0 < deriv u (L - 1) := by
    rw [show L - (L - 1) = 1 by ring, div_one] at hslope
    linarith [hd2u_neg ξ hξ.2.le, hdu_nonneg L le_rfl]
  let d₀ : ℝ := deriv u (L - 1); let x_bad : ℝ := L - 1 - (u (L - 1) + 1) / d₀
  have hx_bad_lt : x_bad < L - 1 := by
    have : 0 < (u (L - 1) + 1) / d₀ := div_pos (by linarith [h.pos (L - 1)]) hdu_pos
    dsimp [x_bad]; linarith
  obtain ⟨ζ, hζ, hslope2⟩ := exists_hasDerivAt_eq_slope u (deriv u) hx_bad_lt
    h.continuous.continuousOn (fun t _ ↦ h.hasDerivAt t)
  have hmul := mul_le_mul_of_nonneg_right
    (hslope2 ▸ hanti_du ζ (L - 1) hζ.2.le (by linarith)) (sub_pos.mpr hx_bad_lt).le
  rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hx_bad_lt.ne')] at hmul
  have hdiff : d₀ * (L - 1 - x_bad) = u (L - 1) + 1 := by
    dsimp [x_bad]; rw [sub_sub_cancel]; exact mul_div_cancel₀ _ hdu_pos.ne'
  linarith [h.pos x_bad]

/-- **Convergence to `1` at `-∞` (`l:one`)**: any positive bounded `C²` solution `(c, u)` of the
traveling-wave equation with `σ > 0`, `χ / σ < 1 / 2`, `c > 0`, and `u(+∞) = 0` satisfies
`u(x) → 1` as `x → -∞`. -/
theorem tendsto_one_atBot_of_travelingWaveEquation {K : ℝ → ℝ} (hK : IsAdmissibleKernel K)
    {χ σ c : ℝ} (hσ : 0 < σ) (hχσ : χ / σ < 1 / 2) (hc : 0 < c) {u : ℝ → ℝ}
    (h : IsTravelingWaveEquation K χ σ c u) (hTop : Filter.Tendsto u Filter.atTop (nhds 0)) :
    Filter.Tendsto u Filter.atBot (nhds 1) := by
  rcases le_or_gt χ 0 with hχ | hχ
  · exact tendsto_one_atBot_of_chi_nonpos hK hσ hχ hc h hTop
  · obtain ⟨θ, X₀, hθ_pos, hX₀⟩ := exists_pos_lower_bound_atBot_of_chi_pos hK hσ hχ hχσ hc h
    obtain ⟨M_bd, hM_bd⟩ := h.bounded
    have hu_le_M : ∀ x, u x ≤ M_bd := fun x ↦ (le_abs_self _).trans (hM_bd x)
    let m : ℝ := Filter.liminf u Filter.atBot; let M : ℝ := Filter.limsup u Filter.atBot
    have hco_le : Filter.IsCoboundedUnder (· ≤ ·) Filter.atBot u :=
      Filter.isCoboundedUnder_le_of_le Filter.atBot h.nonneg
    have hbdd_le : Filter.IsBoundedUnder (· ≤ ·) Filter.atBot u :=
      Filter.isBoundedUnder_of ⟨M_bd, hu_le_M⟩
    have hco_ge : Filter.IsCoboundedUnder (· ≥ ·) Filter.atBot u :=
      Filter.isCoboundedUnder_ge_of_le Filter.atBot hu_le_M
    have hbdd_ge : Filter.IsBoundedUnder (· ≥ ·) Filter.atBot u :=
      Filter.isBoundedUnder_of ⟨0, h.nonneg⟩
    have hm_pos : 0 < m :=
      hθ_pos.trans_le (Filter.le_liminf_of_le hco_ge (Filter.eventually_atBot.mpr ⟨X₀, hX₀⟩))
    have hm_le_M : m ≤ M := Filter.liminf_le_limsup hbdd_le hbdd_ge
    have hM_pos : 0 < M := hm_pos.trans_le hm_le_M
    have hev_upper : ∀ ε > 0, ∀ᶠ x in Filter.atBot, u x < M + ε := fun ε hε ↦
      Filter.eventually_lt_of_limsup_lt (by linarith : Filter.limsup u Filter.atBot < M + ε) hbdd_le
    have hev_lower : ∀ ε > 0, ∀ᶠ x in Filter.atBot, m - ε < u x := fun ε hε ↦
      Filter.eventually_lt_of_lt_liminf (by linarith : m - ε < Filter.liminf u Filter.atBot) hbdd_ge
    have hlim_bds : ∀ {xSeq : ℕ → ℝ} {φ : ℕ → ℕ} {w : ℝ → ℝ}, StrictMono φ →
        Filter.Tendsto xSeq Filter.atTop Filter.atBot →
        (∀ y, Filter.Tendsto (fun k ↦ u (y + xSeq (φ k))) Filter.atTop (nhds (w y))) →
        ∀ y, m ≤ w y ∧ w y ≤ M := fun {xSeq φ _} hφ hx hpt y ↦ by
      have hshift : Filter.Tendsto (fun k ↦ y + xSeq (φ k)) Filter.atTop Filter.atBot :=
        tendsto_const_nhds.add_atBot (hx.comp hφ.tendsto_atTop)
      exact ⟨le_of_forall_pos_le_add fun ε hε ↦ by
          have := ge_of_tendsto (hpt y) ((hshift.eventually (hev_lower ε hε)).mono fun _ h ↦ h.le)
          linarith,
        le_of_forall_pos_le_add fun ε hε ↦
          le_of_tendsto (hpt y) ((hshift.eventually (hev_upper ε hε)).mono fun _ h ↦ h.le)⟩
    have hex_max : ∀ n : ℕ, ∃ x ≤ -(n : ℝ), M - 1 / ((n : ℝ) + 1) < u x := fun n ↦ by
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      obtain ⟨x, hx1, hx2⟩ := ((Filter.frequently_lt_of_lt_limsup hco_le
        (show M - 1 / ((n : ℝ) + 1) < M by linarith)).and_eventually
          (Filter.eventually_le_atBot (-(n : ℝ)))).exists
      exact ⟨x, hx2, hx1⟩
    choose xMax hxMax_le hxMax_gt using hex_max
    have hxMax_bot : Filter.Tendsto xMax Filter.atTop Filter.atBot :=
      Filter.tendsto_atBot_mono hxMax_le (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
    obtain ⟨φ₁, w₁, hφ₁, hw₁_cd, _, hpt₁, hode₁⟩ := exists_translation_limit hK hσ h xMax
    have hw₁_bds := hlim_bds hφ₁ hxMax_bot hpt₁
    have hlb₁ : Filter.Tendsto (fun k ↦ M - 1 / ((φ₁ k : ℝ) + 1)) Filter.atTop (nhds M) := by
      have hinv : Filter.Tendsto (fun k ↦ (1 : ℝ) / ((φ₁ k : ℝ) + 1)) Filter.atTop (nhds 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ₁.tendsto_atTop
      simpa using tendsto_const_nhds.sub hinv
    have hw₁0 : w₁ 0 = M := le_antisymm (hw₁_bds 0).2 <|
      le_of_tendsto_of_tendsto hlb₁ (hpt₁ 0)
        (Eventually.of_forall fun k ↦ by simpa only [zero_add] using (hxMax_gt (φ₁ k)).le)
    have hM_ineq := max_point_contraction hK hσ hw₁_cd hM_pos hw₁_bds hw₁0 (hode₁ 0)
    have hex_min : ∀ n : ℕ, ∃ x ≤ -(n : ℝ), u x < m + 1 / ((n : ℝ) + 1) := fun n ↦ by
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      obtain ⟨x, hx1, hx2⟩ := ((Filter.frequently_lt_of_liminf_lt hco_ge
        (show m < m + 1 / ((n : ℝ) + 1) by linarith)).and_eventually
          (Filter.eventually_le_atBot (-(n : ℝ)))).exists
      exact ⟨x, hx2, hx1⟩
    choose xMin hxMin_le hxMin_lt using hex_min
    have hxMin_bot : Filter.Tendsto xMin Filter.atTop Filter.atBot :=
      Filter.tendsto_atBot_mono hxMin_le (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
    obtain ⟨φ₂, w₂, hφ₂, hw₂_cd, _, hpt₂, hode₂⟩ := exists_translation_limit hK hσ h xMin
    have hw₂_bds := hlim_bds hφ₂ hxMin_bot hpt₂
    have hub₂ : Filter.Tendsto (fun k ↦ m + 1 / ((φ₂ k : ℝ) + 1)) Filter.atTop (nhds m) := by
      have hinv : Filter.Tendsto (fun k ↦ (1 : ℝ) / ((φ₂ k : ℝ) + 1)) Filter.atTop (nhds 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ₂.tendsto_atTop
      simpa using tendsto_const_nhds.add hinv
    have hw₂0 : w₂ 0 = m := le_antisymm
      (le_of_tendsto_of_tendsto (hpt₂ 0) hub₂
        (Eventually.of_forall fun k ↦ by simpa only [zero_add] using (hxMin_lt (φ₂ k)).le))
      (hw₂_bds 0).1
    have hm_ineq := min_point_contraction hK hσ hw₂_cd hm_pos hw₂_bds hw₂0 (hode₂ 0)
    have hnonneg : 0 ≤ χ / σ * (M - m) := mul_nonneg (div_pos hχ hσ).le (sub_nonneg.mpr hm_le_M)
    rw [max_eq_right hnonneg] at hM_ineq hm_ineq
    have hMeqm : M = m := by nlinarith
    rw [hMeqm, sub_self, mul_zero] at hM_ineq hm_ineq
    exact tendsto_of_le_liminf_of_limsup_le (show 1 ≤ m by linarith) (show M ≤ 1 by linarith)
      hbdd_le hbdd_ge

end Papers.arxiv_2102_06065
