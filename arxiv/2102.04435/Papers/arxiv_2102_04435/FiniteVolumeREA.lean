module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ling Zou, "Understand Slope Limiter - Graphically", arXiv:2102.04435,
https://arxiv.org/abs/2102.04435 (source dated 2021-02-08). Original paper copyright (c) 2021 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.MeasureTheory.Integral.MovingBoundaryLeibniz
public import PaperLib.NumericalAnalysis.FiniteVolume.LaxFriedrichs

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Finite Volume Method and the REA Algorithm

Formalization of Section 2, Subsection 2.1, and the piecewise linear local mass conservation
property from Section 3 of Ling Zou, *Understand Slope Limiter - Graphically* (`arXiv:2102.04435`),
built directly on canonical `ℝ`, `ℤ → ℝ`, and `ℝ → ℝ → ℝ` carriers in
`Papers.arxiv_2102_04435` using `PaperLib.NumericalAnalysis.FiniteVolume.LaxFriedrichs`
and `PaperLib.MeasureTheory.Integral.MovingBoundaryLeibniz`.

1. **Conservative and linear advection laws (Eqs. (1)–(2))**:
   `IsConservativeAdvectionOn`, `IsLinearAdvectionOn`, reduction
   `isConservativeAdvectionOn_linear`, smooth sinusoidal traveling-wave witness
   `isLinearAdvectionOn_sin_travelingWave`, and wrong-speed counterexample
   `not_isLinearAdvectionOn_sin_add`.
2. **Integral conservation law on uniform cells (Eqs. (3)–(7))**:
   Leibniz differentiation of cell integrals (`hasDerivWithinAt_cellIntegral_conservation`,
   `hasDerivAt_cellIntegral_conservation`, and linear specializations
   `hasDerivWithinAt_cellIntegral_linear`, `hasDerivAt_cellIntegral_linear`), time-integrated
   finite-volume balance (`cellAverageInt_sub_eq_timeIntegral_flux`,
   `cellAverageInt_sub_eq_timeIntegral_linear`), exact time-averaged interface flux
   `exactTimeAvgFlux`, and exact conservative update (`cellAverageInt_eq_conservativeUpdate`,
   `cellAverageInt_eq_conservativeUpdate_linear`).
3. **Donor-cell upwind method (Eqs. (8)–(10))**:
   `upwindFlux` and `conservativeUpdate_upwindFlux`.
4. **Piecewise linear reconstruction and 3-step REA algorithm (Subsection 2.1 & Section 3)**:
   `uniformPiecewiseLinear`, cell-center interpolation `uniformPiecewiseLinear_cellCenter`,
   local mass conservation `cellAverageInt_uniformPiecewiseLinear`, affine cell-average
   exactness `cellAverageInt_affine`, `uniformREAStep`, exact closed-form evaluation
   `uniformREAStep_eq`, numerical flux equivalence `reaNumericalFlux` and
   `uniformREAStep_eq_conservativeUpdate`, CFL bridge `uniformREAStep_eq_of_satisfiesCFLCondition`,
   piecewise-constant upwind equivalence (`uniformREAStep_zero_slope`,
   `uniformREAStep_zero_slope_eq_conservativeUpdate`), and constant/affine exactness
   (`uniformREAStep_const`, `uniformREAStep_affine`).

## Main declarations

- `Papers.arxiv_2102_04435`: `IsConservativeAdvectionOn`, `isConservativeAdvectionOn_iff`,
  `IsLinearAdvectionOn`, `isLinearAdvectionOn_iff`, `isConservativeAdvectionOn_linear`,
  `isLinearAdvectionOn_sin_travelingWave`, `not_isLinearAdvectionOn_sin_add`,
  `hasDerivWithinAt_cellIntegral_conservation`, `hasDerivAt_cellIntegral_conservation`,
  `hasDerivWithinAt_cellIntegral_linear`, `hasDerivAt_cellIntegral_linear`,
  `cellAverageInt_sub_eq_timeIntegral_flux`, `cellAverageInt_sub_eq_timeIntegral_linear`,
  `exactTimeAvgFlux`, `exactTimeAvgFlux_def`, `exactTimeAvgFlux_const`,
  `cellAverageInt_eq_conservativeUpdate`, `cellAverageInt_eq_conservativeUpdate_linear`,
  `upwindFlux`, `upwindFlux_def`, `upwindFlux_apply`, `conservativeUpdate_upwindFlux`,
  `uniformPiecewiseLinear`, `uniformPiecewiseLinear_def`, `uniformPiecewiseLinear_eq_on_Ico`,
  `uniformPiecewiseLinear_cellCenter`, `uniformPiecewiseLinear_zero_slope`,
  `uniformPiecewiseLinear_const`, `uniformPiecewiseLinear_affine`, `cellAverageInt_affine`,
  `cellAverageInt_uniformPiecewiseLinear`, `uniformREAStep`, `uniformREAStep_def`,
  `uniformREAStep_eq`, `reaNumericalFlux`, `reaNumericalFlux_def`, `reaNumericalFlux_apply`,
  `reaNumericalFlux_zero_slope`, `uniformREAStep_eq_conservativeUpdate`,
  `uniformREAStep_eq_of_satisfiesCFLCondition`, `uniformREAStep_zero_slope`,
  `uniformREAStep_zero_slope_eq_conservativeUpdate`, `uniformREAStep_const`,
  `uniformREAStep_affine`.

## Source correspondence

- `slope-limiter-arxiv.tex` (`arXiv:2102.04435`, Section 2,
  Subsection 2.1, and Section 3 opening):
  - Section 2, `` (Eqs. (1)–(2)): `IsConservativeAdvectionOn`,
    `IsLinearAdvectionOn`, `isConservativeAdvectionOn_linear`.
  - Section 2, Eqs. (3)–(4): `cellAverageInt`, `hasDerivWithinAt_cellIntegral_conservation`,
    `hasDerivAt_cellIntegral_conservation`, `hasDerivWithinAt_cellIntegral_linear`,
    `hasDerivAt_cellIntegral_linear`.
  - Section 2, Eqs. (5)–(7): `cellAverageInt_sub_eq_timeIntegral_flux`, `exactTimeAvgFlux`,
    `cellAverageInt_eq_conservativeUpdate`.
  - Subsection 2.1, Eqs. (8)–(10): `upwindFlux`, `conservativeUpdate_upwindFlux`.
  - Subsection 2.1 (REA Algorithm) & Section 3 (piecewise linear local mass conservation):
    `uniformPiecewiseLinear`, `uniformPiecewiseLinear_cellCenter`,
    `cellAverageInt_uniformPiecewiseLinear`, `uniformREAStep`, `uniformREAStep_eq`,
    `reaNumericalFlux`, `uniformREAStep_eq_conservativeUpdate`, `uniformREAStep_zero_slope`,
    `uniformREAStep_zero_slope_eq_conservativeUpdate`, `uniformREAStep_const`,
    `uniformREAStep_affine`.

## Formalization Notes

None. For rigorous formalization, the continuous space-time differentiation and integration steps in
Eqs. (4)–(7) explicitly supply joint continuity of $u$ and $u_t$ on
$[x_{i - 1/2}, x_{i + 1/2}] \times [t_n, t_{n+1}]$ and interval integrability of boundary fluxes,
and the upwind / single-cell REA formulas apply in the positive-advection CFL regime
$0 \le a\,\Delta t \le \Delta x$.
-/

@[expose] public section

namespace Papers.arxiv_2102_04435

open NumericalAnalysis.FiniteVolume

/-! ### Conservative and Linear Advection Equations -/

section ConservationLaw

/-- Predicate expressing that `u : ℝ → ℝ → ℝ` satisfies the 1D scalar conservation law
$u_t + f(u)_x = 0$ pointwise on a space-time set `S : Set (ℝ × ℝ)` with temporal derivative
`ut` and spatial flux derivative `fx`. -/
def IsConservativeAdvectionOn (f : ℝ → ℝ) (u ut fx : ℝ → ℝ → ℝ) (S : Set (ℝ × ℝ)) : Prop :=
  ∀ p ∈ S,
    HasDerivAt (fun τ ↦ u p.1 τ) (ut p.1 p.2) p.2 ∧
    HasDerivAt (fun y ↦ f (u y p.2)) (fx p.1 p.2) p.1 ∧
    ut p.1 p.2 + fx p.1 p.2 = 0

@[simp, grind =]
theorem isConservativeAdvectionOn_iff (f : ℝ → ℝ) (u ut fx : ℝ → ℝ → ℝ)
    (S : Set (ℝ × ℝ)) :
    IsConservativeAdvectionOn f u ut fx S ↔
      ∀ p ∈ S,
        HasDerivAt (fun τ ↦ u p.1 τ) (ut p.1 p.2) p.2 ∧
        HasDerivAt (fun y ↦ f (u y p.2)) (fx p.1 p.2) p.1 ∧
        ut p.1 p.2 + fx p.1 p.2 = 0 := Iff.rfl

/-- Predicate expressing that `u : ℝ → ℝ → ℝ` satisfies the 1D linear advection equation
$u_t + a\,u_x = 0$ with constant nonzero wave speed $a \neq 0$ pointwise on `S : Set (ℝ × ℝ)`,
with temporal derivative `ut` and spatial derivative `ux`. -/
def IsLinearAdvectionOn (a : ℝ) (u ut ux : ℝ → ℝ → ℝ) (S : Set (ℝ × ℝ)) : Prop :=
  a ≠ 0 ∧ ∀ p ∈ S,
    HasDerivAt (fun τ ↦ u p.1 τ) (ut p.1 p.2) p.2 ∧
    HasDerivAt (fun y ↦ u y p.2) (ux p.1 p.2) p.1 ∧
    ut p.1 p.2 + a * ux p.1 p.2 = 0

@[simp, grind =]
theorem isLinearAdvectionOn_iff (a : ℝ) (u ut ux : ℝ → ℝ → ℝ) (S : Set (ℝ × ℝ)) :
    IsLinearAdvectionOn a u ut ux S ↔
      a ≠ 0 ∧ ∀ p ∈ S,
        HasDerivAt (fun τ ↦ u p.1 τ) (ut p.1 p.2) p.2 ∧
        HasDerivAt (fun y ↦ u y p.2) (ux p.1 p.2) p.1 ∧
        ut p.1 p.2 + a * ux p.1 p.2 = 0 := Iff.rfl

/-- Any solution of the linear advection equation $u_t + a\,u_x = 0$ on `S` satisfies the
conservative form $u_t + f(u)_x = 0$ with physical flux $f(v) = a\,v$ and spatial flux
derivative $(x, t) \mapsto a\,u_x(x, t)$. -/
theorem isConservativeAdvectionOn_linear {a : ℝ} {u ut ux : ℝ → ℝ → ℝ} {S : Set (ℝ × ℝ)}
    (h : IsLinearAdvectionOn a u ut ux S) :
    IsConservativeAdvectionOn (fun v ↦ a * v) u ut (fun x t ↦ a * ux x t) S := by
  intro p hp
  obtain ⟨ht, hx, hpde⟩ := h.2 p hp
  exact ⟨ht, hx.const_mul a, hpde⟩

/-- Smooth sinusoidal traveling-wave witness: for any nonzero wave speed $a \neq 0$ and any
space-time region `S`, $u(x, t) = \sin(x - a t)$ satisfies `IsLinearAdvectionOn`. -/
theorem isLinearAdvectionOn_sin_travelingWave {a : ℝ} (ha : a ≠ 0) (S : Set (ℝ × ℝ)) :
    IsLinearAdvectionOn a (fun x t ↦ Real.sin (x - a * t))
      (fun x t ↦ -a * Real.cos (x - a * t)) (fun x t ↦ Real.cos (x - a * t)) S := by
  refine ⟨ha, fun p _ ↦ ⟨?_, ?_, by ring⟩⟩
  · have harg : HasDerivAt (fun τ ↦ p.1 - a * τ) (-a) p.2 :=
      ((hasDerivAt_const p.2 p.1).sub ((hasDerivAt_id p.2).const_mul a)).congr_deriv (by ring)
    exact harg.sin.congr_deriv (by ring)
  · have harg : HasDerivAt (fun y ↦ y - a * p.2) 1 p.1 :=
      (hasDerivAt_id p.1).sub_const (a * p.2)
    exact harg.sin.congr_deriv (by ring)

/-- Non-tautology witness: the wrong-sign wave $u(x, t) = \sin(x + t)$ does not satisfy
`IsLinearAdvectionOn 1` on $\mathbb{R}^2$. -/
theorem not_isLinearAdvectionOn_sin_add :
    ¬ IsLinearAdvectionOn 1 (fun x t ↦ Real.sin (x + t))
      (fun x t ↦ Real.cos (x + t)) (fun x t ↦ Real.cos (x + t)) Set.univ := by
  intro h
  have hpde := (h.2 (0, 0) (Set.mem_univ _)).2.2
  norm_num at hpde

/-- Relative integral conservation law on a uniform cell $[x_{i-1/2}, x_{i+1/2}]$ for
$\Delta x > 0$: if $u$ and $u_t$ are jointly continuous on
$[x_{i-1/2}, x_{i+1/2}] \times [t_1, t_2]$ and satisfy `IsConservativeAdvectionOn f u ut fx`
there, then $t \mapsto \int_{x_{i-1/2}}^{x_{i+1/2}} u(x, t)\,dx$ has derivative
$f(u(x_{i-1/2}, t_0)) - f(u(x_{i+1/2}, t_0))$ within $[t_1, t_2]$ at any $t_0 \in [t_1, t_2]$. -/
theorem hasDerivWithinAt_cellIntegral_conservation {f : ℝ → ℝ} {u ut fx : ℝ → ℝ → ℝ}
    {dx t₁ t₂ t₀ : ℝ} {i : ℤ} (hdx : 0 < dx)
    (hu : ContinuousOn (Function.uncurry u)
      (Set.Icc (cellLeftEdge dx i) (cellRightEdge dx i) ×ˢ Set.Icc t₁ t₂))
    (hut : ContinuousOn (Function.uncurry ut)
      (Set.Icc (cellLeftEdge dx i) (cellRightEdge dx i) ×ˢ Set.Icc t₁ t₂))
    (hPDE : IsConservativeAdvectionOn f u ut fx
      (Set.Icc (cellLeftEdge dx i) (cellRightEdge dx i) ×ˢ Set.Icc t₁ t₂))
    (ht₀ : t₀ ∈ Set.Icc t₁ t₂) :
    HasDerivWithinAt (fun t ↦ ∫ x in cellLeftEdge dx i..cellRightEdge dx i, u x t)
      (f (u (cellLeftEdge dx i) t₀) - f (u (cellRightEdge dx i) t₀))
      (Set.Icc t₁ t₂) t₀ := by
  have hAB : cellLeftEdge dx i ≤ cellRightEdge dx i := (cellLeftEdge_lt_cellRightEdge hdx i).le
  have hA : cellLeftEdge dx i ∈ Set.Icc (cellLeftEdge dx i) (cellRightEdge dx i) := ⟨le_rfl, hAB⟩
  have hB : cellRightEdge dx i ∈ Set.Icc (cellLeftEdge dx i) (cellRightEdge dx i) := ⟨hAB, le_rfl⟩
  have hleib := intervalIntegral.hasDerivWithinAt_integral_of_continuousOn hu hut
    (fun x hx t ht ↦ (hPDE (x, t) ⟨hx, ht⟩).1.hasDerivWithinAt) ht₀
    (Filter.Eventually.of_forall fun _ ↦ hA) (Filter.Eventually.of_forall fun _ ↦ hB)
    (hasDerivWithinAt_const t₀ (Set.Icc t₁ t₂) (cellLeftEdge dx i))
    (hasDerivWithinAt_const t₀ (Set.Icc t₁ t₂) (cellRightEdge dx i))
  have hut_cont :
      ContinuousOn (fun x ↦ ut x t₀) (Set.Icc (cellLeftEdge dx i) (cellRightEdge dx i)) :=
    intervalIntegral.continuousOn_slice_left hut ht₀
  have hut_int : IntervalIntegrable (fun x ↦ ut x t₀)
      MeasureTheory.volume (cellLeftEdge dx i) (cellRightEdge dx i) := by
    rw [← Set.uIcc_of_le hAB] at hut_cont
    exact hut_cont.intervalIntegrable
  have hderiv_x : ∀ x ∈ Set.uIcc (cellLeftEdge dx i) (cellRightEdge dx i),
      HasDerivAt (fun y ↦ -f (u y t₀)) (ut x t₀) x := by
    intro x hx
    rw [Set.uIcc_of_le hAB] at hx
    obtain ⟨_, hfx, hpde⟩ := hPDE (x, t₀) ⟨hx, ht₀⟩
    exact hfx.neg.congr_deriv (by linarith)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_x hut_int
  refine hleib.congr_deriv ?_
  rw [hftc]
  ring

/-- Two-sided integral conservation law on a uniform cell $[x_{i-1/2}, x_{i+1/2}]$ for
$\Delta x > 0$ and $\delta > 0$ around $t_0$. -/
theorem hasDerivAt_cellIntegral_conservation {f : ℝ → ℝ} {u ut fx : ℝ → ℝ → ℝ}
    {dx δ t₀ : ℝ} {i : ℤ} (hdx : 0 < dx) (hδ : 0 < δ)
    (hu : ContinuousOn (Function.uncurry u)
      (Set.Icc (cellLeftEdge dx i) (cellRightEdge dx i) ×ˢ Set.Icc (t₀ - δ) (t₀ + δ)))
    (hut : ContinuousOn (Function.uncurry ut)
      (Set.Icc (cellLeftEdge dx i) (cellRightEdge dx i) ×ˢ Set.Icc (t₀ - δ) (t₀ + δ)))
    (hPDE : IsConservativeAdvectionOn f u ut fx
      (Set.Icc (cellLeftEdge dx i) (cellRightEdge dx i) ×ˢ Set.Icc (t₀ - δ) (t₀ + δ))) :
    HasDerivAt (fun t ↦ ∫ x in cellLeftEdge dx i..cellRightEdge dx i, u x t)
      (f (u (cellLeftEdge dx i) t₀) - f (u (cellRightEdge dx i) t₀)) t₀ :=
  (hasDerivWithinAt_cellIntegral_conservation hdx hu hut hPDE
    ⟨by linarith, by linarith⟩).hasDerivAt (Icc_mem_nhds (by linarith) (by linarith))

/-- Relative integral conservation law specialized to the linear advection equation
$u_t + a\,u_x = 0$ on $[x_{i-1/2}, x_{i+1/2}] \times [t_1, t_2]$ for $\Delta x > 0$. -/
theorem hasDerivWithinAt_cellIntegral_linear {a : ℝ} {u ut ux : ℝ → ℝ → ℝ}
    {dx t₁ t₂ t₀ : ℝ} {i : ℤ} (hdx : 0 < dx)
    (hu : ContinuousOn (Function.uncurry u)
      (Set.Icc (cellLeftEdge dx i) (cellRightEdge dx i) ×ˢ Set.Icc t₁ t₂))
    (hut : ContinuousOn (Function.uncurry ut)
      (Set.Icc (cellLeftEdge dx i) (cellRightEdge dx i) ×ˢ Set.Icc t₁ t₂))
    (hPDE : IsLinearAdvectionOn a u ut ux
      (Set.Icc (cellLeftEdge dx i) (cellRightEdge dx i) ×ˢ Set.Icc t₁ t₂))
    (ht₀ : t₀ ∈ Set.Icc t₁ t₂) :
    HasDerivWithinAt (fun t ↦ ∫ x in cellLeftEdge dx i..cellRightEdge dx i, u x t)
      (a * u (cellLeftEdge dx i) t₀ - a * u (cellRightEdge dx i) t₀)
      (Set.Icc t₁ t₂) t₀ :=
  hasDerivWithinAt_cellIntegral_conservation hdx hu hut
    (isConservativeAdvectionOn_linear hPDE) ht₀

/-- Two-sided integral conservation law specialized to the linear advection equation
$u_t + a\,u_x = 0$ on $[x_{i-1/2}, x_{i+1/2}] \times [t_0 - \delta, t_0 + \delta]$ for
$\Delta x > 0$ and $\delta > 0$. -/
theorem hasDerivAt_cellIntegral_linear {a : ℝ} {u ut ux : ℝ → ℝ → ℝ}
    {dx δ t₀ : ℝ} {i : ℤ} (hdx : 0 < dx) (hδ : 0 < δ)
    (hu : ContinuousOn (Function.uncurry u)
      (Set.Icc (cellLeftEdge dx i) (cellRightEdge dx i) ×ˢ Set.Icc (t₀ - δ) (t₀ + δ)))
    (hut : ContinuousOn (Function.uncurry ut)
      (Set.Icc (cellLeftEdge dx i) (cellRightEdge dx i) ×ˢ Set.Icc (t₀ - δ) (t₀ + δ)))
    (hPDE : IsLinearAdvectionOn a u ut ux
      (Set.Icc (cellLeftEdge dx i) (cellRightEdge dx i) ×ˢ Set.Icc (t₀ - δ) (t₀ + δ))) :
    HasDerivAt (fun t ↦ ∫ x in cellLeftEdge dx i..cellRightEdge dx i, u x t)
      (a * u (cellLeftEdge dx i) t₀ - a * u (cellRightEdge dx i) t₀) t₀ :=
  hasDerivAt_cellIntegral_conservation hdx hδ hu hut
    (isConservativeAdvectionOn_linear hPDE)

/-- Exact finite-volume balance over one time step $[t_n, t_{n+1}]$ for $\Delta x > 0$ and
$\Delta t > 0$: the cell average at $t_{n+1}$ equals the cell average at $t_n$ minus
$\Delta x^{-1}$ times the net time-integrated outward flux across the cell boundaries. -/
theorem cellAverageInt_sub_eq_timeIntegral_flux {f : ℝ → ℝ} {u ut fx : ℝ → ℝ → ℝ}
    {dx dt : ℝ} {n : ℕ} {i : ℤ} (hdx : 0 < dx) (hdt : 0 < dt)
    (hu : ContinuousOn (Function.uncurry u)
      (Set.Icc (cellLeftEdge dx i) (cellRightEdge dx i) ×ˢ
        Set.Icc (timePoint dt n) (timePoint dt (n + 1))))
    (hut : ContinuousOn (Function.uncurry ut)
      (Set.Icc (cellLeftEdge dx i) (cellRightEdge dx i) ×ˢ
        Set.Icc (timePoint dt n) (timePoint dt (n + 1))))
    (hPDE : IsConservativeAdvectionOn f u ut fx
      (Set.Icc (cellLeftEdge dx i) (cellRightEdge dx i) ×ˢ
        Set.Icc (timePoint dt n) (timePoint dt (n + 1))))
    (hfL : IntervalIntegrable (fun t ↦ f (u (cellLeftEdge dx i) t))
      MeasureTheory.volume (timePoint dt n) (timePoint dt (n + 1)))
    (hfR : IntervalIntegrable (fun t ↦ f (u (cellRightEdge dx i) t))
      MeasureTheory.volume (timePoint dt n) (timePoint dt (n + 1))) :
    cellAverageInt dx (fun x ↦ u x (timePoint dt (n + 1))) i =
      cellAverageInt dx (fun x ↦ u x (timePoint dt n)) i -
        dx⁻¹ * ((∫ t in timePoint dt n..timePoint dt (n + 1),
          f (u (cellRightEdge dx i) t)) -
          ∫ t in timePoint dt n..timePoint dt (n + 1), f (u (cellLeftEdge dx i) t)) := by
  let t₁ := timePoint dt n
  let t₂ := timePoint dt (n + 1)
  have hle : t₁ ≤ t₂ := by dsimp [t₁, t₂]; rw [timePoint_succ]; linarith
  let g : ℝ → ℝ := fun t ↦ ∫ x in cellLeftEdge dx i..cellRightEdge dx i, u x t
  have hg_within : ∀ t ∈ Set.Icc t₁ t₂,
      HasDerivWithinAt g (f (u (cellLeftEdge dx i) t) - f (u (cellRightEdge dx i) t))
        (Set.Icc t₁ t₂) t :=
    fun t ht ↦ hasDerivWithinAt_cellIntegral_conservation hdx hu hut hPDE ht
  have hg_cont : ContinuousOn g (Set.Icc t₁ t₂) :=
    fun t ht ↦ (hg_within t ht).continuousWithinAt
  have hg_deriv : ∀ t ∈ Set.Ioo t₁ t₂,
      HasDerivAt g (f (u (cellLeftEdge dx i) t) - f (u (cellRightEdge dx i) t)) t :=
    fun t ht ↦ (hg_within t (Set.Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hle hg_cont hg_deriv
    (hfL.sub hfR)
  rw [intervalIntegral.integral_sub hfL hfR] at hftc
  have hg_step : g t₂ = g t₁ -
      ((∫ t in t₁..t₂, f (u (cellRightEdge dx i) t)) -
        ∫ t in t₁..t₂, f (u (cellLeftEdge dx i) t)) := by linarith
  rw [cellAverageInt_def, cellAverageInt_def, smul_eq_mul, smul_eq_mul]
  change dx⁻¹ * g t₂ = dx⁻¹ * g t₁ -
    dx⁻¹ * ((∫ t in t₁..t₂, f (u (cellRightEdge dx i) t)) -
      ∫ t in t₁..t₂, f (u (cellLeftEdge dx i) t))
  rw [hg_step, mul_sub]

private lemma intervalIntegrable_edge_linear {a dx dt : ℝ} {u : ℝ → ℝ → ℝ} {n : ℕ}
    {i : ℤ} {x : ℝ} (hdt : 0 < dt)
    (hx : x ∈ Set.Icc (cellLeftEdge dx i) (cellRightEdge dx i))
    (hu : ContinuousOn (Function.uncurry u)
      (Set.Icc (cellLeftEdge dx i) (cellRightEdge dx i) ×ˢ
        Set.Icc (timePoint dt n) (timePoint dt (n + 1)))) :
    IntervalIntegrable (fun t ↦ a * u x t) MeasureTheory.volume
      (timePoint dt n) (timePoint dt (n + 1)) := by
  have hle : timePoint dt n ≤ timePoint dt (n + 1) := by rw [timePoint_succ]; linarith
  have hcont : ContinuousOn (fun t ↦ a * u x t)
      (Set.Icc (timePoint dt n) (timePoint dt (n + 1))) :=
    continuousOn_const.mul
      (hu.comp (continuousOn_const.prodMk continuousOn_id) fun _ ht ↦ ⟨hx, ht⟩)
  rw [← Set.uIcc_of_le hle] at hcont
  exact hcont.intervalIntegrable

/-- Exact finite-volume balance over $[t_n, t_{n+1}]$ specialized to the linear advection
equation $u_t + a\,u_x = 0$ for $\Delta x > 0$ and $\Delta t > 0$. -/
theorem cellAverageInt_sub_eq_timeIntegral_linear {a : ℝ} {u ut ux : ℝ → ℝ → ℝ}
    {dx dt : ℝ} {n : ℕ} {i : ℤ} (hdx : 0 < dx) (hdt : 0 < dt)
    (hu : ContinuousOn (Function.uncurry u)
      (Set.Icc (cellLeftEdge dx i) (cellRightEdge dx i) ×ˢ
        Set.Icc (timePoint dt n) (timePoint dt (n + 1))))
    (hut : ContinuousOn (Function.uncurry ut)
      (Set.Icc (cellLeftEdge dx i) (cellRightEdge dx i) ×ˢ
        Set.Icc (timePoint dt n) (timePoint dt (n + 1))))
    (hPDE : IsLinearAdvectionOn a u ut ux
      (Set.Icc (cellLeftEdge dx i) (cellRightEdge dx i) ×ˢ
        Set.Icc (timePoint dt n) (timePoint dt (n + 1)))) :
    cellAverageInt dx (fun x ↦ u x (timePoint dt (n + 1))) i =
      cellAverageInt dx (fun x ↦ u x (timePoint dt n)) i -
        dx⁻¹ * ((∫ t in timePoint dt n..timePoint dt (n + 1),
          a * u (cellRightEdge dx i) t) -
          ∫ t in timePoint dt n..timePoint dt (n + 1), a * u (cellLeftEdge dx i) t) :=
  have hAB : cellLeftEdge dx i ≤ cellRightEdge dx i := (cellLeftEdge_lt_cellRightEdge hdx i).le
  cellAverageInt_sub_eq_timeIntegral_flux hdx hdt hu hut
    (isConservativeAdvectionOn_linear hPDE)
    (intervalIntegrable_edge_linear hdt ⟨le_rfl, hAB⟩ hu)
    (intervalIntegrable_edge_linear hdt ⟨hAB, le_rfl⟩ hu)

/-- Exact time-averaged interface flux
$\frac{1}{\Delta t} \int_{t_n}^{t_{n+1}} f(u(x_{j+1/2}, t))\,dt$ across the right edge
$x_{j+1/2}$ of cell $j$ over $[t_n, t_{n+1}]$. -/
noncomputable def exactTimeAvgFlux (f : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (dx dt : ℝ) (n : ℕ)
    (j : ℤ) : ℝ :=
  dt⁻¹ * ∫ t in timePoint dt n..timePoint dt (n + 1), f (u (cellRightEdge dx j) t)

theorem exactTimeAvgFlux_def (f : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (dx dt : ℝ) (n : ℕ) (j : ℤ) :
    exactTimeAvgFlux f u dx dt n j =
      dt⁻¹ * ∫ t in timePoint dt n..timePoint dt (n + 1), f (u (cellRightEdge dx j) t) := rfl

/-- For nonzero time step $\Delta t \neq 0$, the exact time-averaged interface flux of a
constant state $u \equiv c$ equals $f(c)$. -/
theorem exactTimeAvgFlux_const (f : ℝ → ℝ) (c dx : ℝ) {dt : ℝ} (hdt : dt ≠ 0)
    (n : ℕ) (j : ℤ) :
    exactTimeAvgFlux f (fun _ _ ↦ c) dx dt n j = f c := by
  rw [exactTimeAvgFlux_def, intervalIntegral.integral_const, timePoint_succ, add_sub_cancel_left,
    smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hdt, one_mul]

/-- Exact discrete conservative update identity: for $\Delta x > 0$ and $\Delta t > 0$, the
exact cell averages of a conservative advection solution satisfy `conservativeUpdate` with the
exact time-averaged interface flux `exactTimeAvgFlux`. -/
theorem cellAverageInt_eq_conservativeUpdate {f : ℝ → ℝ} {u ut fx : ℝ → ℝ → ℝ}
    {dx dt : ℝ} {n : ℕ} {i : ℤ} (hdx : 0 < dx) (hdt : 0 < dt)
    (hu : ContinuousOn (Function.uncurry u)
      (Set.Icc (cellLeftEdge dx i) (cellRightEdge dx i) ×ˢ
        Set.Icc (timePoint dt n) (timePoint dt (n + 1))))
    (hut : ContinuousOn (Function.uncurry ut)
      (Set.Icc (cellLeftEdge dx i) (cellRightEdge dx i) ×ˢ
        Set.Icc (timePoint dt n) (timePoint dt (n + 1))))
    (hPDE : IsConservativeAdvectionOn f u ut fx
      (Set.Icc (cellLeftEdge dx i) (cellRightEdge dx i) ×ˢ
        Set.Icc (timePoint dt n) (timePoint dt (n + 1))))
    (hfL : IntervalIntegrable (fun t ↦ f (u (cellLeftEdge dx i) t))
      MeasureTheory.volume (timePoint dt n) (timePoint dt (n + 1)))
    (hfR : IntervalIntegrable (fun t ↦ f (u (cellRightEdge dx i) t))
      MeasureTheory.volume (timePoint dt n) (timePoint dt (n + 1))) :
    cellAverageInt dx (fun x ↦ u x (timePoint dt (n + 1))) i =
      conservativeUpdate dt dx (fun j ↦ cellAverageInt dx (fun x ↦ u x (timePoint dt n)) j)
        (exactTimeAvgFlux f u dx dt n) i := by
  rw [cellAverageInt_sub_eq_timeIntegral_flux hdx hdt hu hut hPDE hfL hfR,
    conservativeUpdate_def, exactTimeAvgFlux_def, exactTimeAvgFlux_def, smul_eq_mul]
  have hedge : cellRightEdge dx (i - 1) = cellLeftEdge dx i := by
    simpa [sub_add_cancel] using cellRightEdge_eq_succ_cellLeftEdge dx (i - 1)
  rw [hedge]
  field_simp [hdt.ne']

/-- Exact discrete conservative update identity specialized to the linear advection equation
$u_t + a\,u_x = 0$ for $\Delta x > 0$ and $\Delta t > 0$. -/
theorem cellAverageInt_eq_conservativeUpdate_linear {a : ℝ} {u ut ux : ℝ → ℝ → ℝ}
    {dx dt : ℝ} {n : ℕ} {i : ℤ} (hdx : 0 < dx) (hdt : 0 < dt)
    (hu : ContinuousOn (Function.uncurry u)
      (Set.Icc (cellLeftEdge dx i) (cellRightEdge dx i) ×ˢ
        Set.Icc (timePoint dt n) (timePoint dt (n + 1))))
    (hut : ContinuousOn (Function.uncurry ut)
      (Set.Icc (cellLeftEdge dx i) (cellRightEdge dx i) ×ˢ
        Set.Icc (timePoint dt n) (timePoint dt (n + 1))))
    (hPDE : IsLinearAdvectionOn a u ut ux
      (Set.Icc (cellLeftEdge dx i) (cellRightEdge dx i) ×ˢ
        Set.Icc (timePoint dt n) (timePoint dt (n + 1)))) :
    cellAverageInt dx (fun x ↦ u x (timePoint dt (n + 1))) i =
      conservativeUpdate dt dx (fun j ↦ cellAverageInt dx (fun x ↦ u x (timePoint dt n)) j)
        (exactTimeAvgFlux (fun v ↦ a * v) u dx dt n) i :=
  have hAB : cellLeftEdge dx i ≤ cellRightEdge dx i := (cellLeftEdge_lt_cellRightEdge hdx i).le
  cellAverageInt_eq_conservativeUpdate hdx hdt hu hut
    (isConservativeAdvectionOn_linear hPDE)
    (intervalIntegrable_edge_linear hdt ⟨le_rfl, hAB⟩ hu)
    (intervalIntegrable_edge_linear hdt ⟨hAB, le_rfl⟩ hu)

end ConservationLaw

/-! ### Donor-Cell Upwind Method -/

section UpwindMethod

/-- Donor-cell upwind numerical flux $F_{j+1/2}^n = a\,U_j^n$ (positive flow $a > 0$) across the
right interface $x_{j+1/2}$ of cell $j$. -/
def upwindFlux (a : ℝ) (U : ℤ → ℝ) (j : ℤ) : ℝ :=
  a * U j

theorem upwindFlux_def (a : ℝ) (U : ℤ → ℝ) :
    upwindFlux a U = fun j ↦ a * U j := rfl

@[simp, grind =]
theorem upwindFlux_apply (a : ℝ) (U : ℤ → ℝ) (j : ℤ) :
    upwindFlux a U j = a * U j := rfl

/-- Explicit donor-cell upwind update formula: substituting `upwindFlux a U` into
`conservativeUpdate` gives $U_i^{n+1} = U_i^n - \frac{a\,\Delta t}{\Delta x}(U_i^n - U_{i-1}^n)$. -/
theorem conservativeUpdate_upwindFlux (dt dx a : ℝ) (U : ℤ → ℝ) (i : ℤ) :
    conservativeUpdate dt dx U (upwindFlux a U) i =
      U i - (a * dt / dx) * (U i - U (i - 1)) := by
  rw [conservativeUpdate_def, upwindFlux_apply, upwindFlux_apply, smul_eq_mul]
  ring

end UpwindMethod

/-! ### Piecewise Linear Reconstruction and the Exact 3-Step REA Algorithm -/

section REAAlgorithm

private lemma integral_const_add_mul_sub (a b x₀ c m : ℝ) :
    ∫ x in a..b, (c + m * (x - x₀)) =
      c * (b - a) + m * (b - a) * ((a + b) / 2 - x₀) := by
  have hd : ∀ x ∈ Set.uIcc a b,
      HasDerivAt (fun y ↦ c * y + m * (y - x₀) ^ 2 / 2) (c + m * (x - x₀)) x := by
    intro x _
    have h1 : HasDerivAt (fun y ↦ c * y) c x :=
      ((hasDerivAt_id x).const_mul c).congr_deriv (by ring)
    have h2 : HasDerivAt (fun y ↦ m * (y - x₀) ^ 2 / 2) (m * (x - x₀)) x := by
      have hsub : HasDerivAt (fun y ↦ y - x₀) 1 x := (hasDerivAt_id x).sub_const x₀
      have hsq : HasDerivAt (fun y ↦ (y - x₀) ^ 2) (2 * (x - x₀)) x :=
        ((hsub.mul hsub).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun y ↦ sq (y - x₀))).congr_deriv (by ring)
      exact ((hsq.const_mul m).div_const 2).congr_deriv (by ring)
    exact h1.add h2
  have hint : IntervalIntegrable (fun x ↦ c + m * (x - x₀)) MeasureTheory.volume a b :=
    (continuous_const.add
      (continuous_const.mul (continuous_id.sub continuous_const))).intervalIntegrable a b
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
  ring

/-- Uniform-grid piecewise linear reconstruction
$\tilde{u}(x) = U_j + s_j (x - x_j)$ on the cell $j = \mathrm{cellIndex}(\Delta x, x)$
containing $x$, determined by cell averages `U` and cell slopes `s`. -/
noncomputable def uniformPiecewiseLinear (dx : ℝ) (U s : ℤ → ℝ) (x : ℝ) : ℝ :=
  U (cellIndex dx x) + s (cellIndex dx x) * (x - cellCenter dx (cellIndex dx x))

theorem uniformPiecewiseLinear_def (dx : ℝ) (U s : ℤ → ℝ) (x : ℝ) :
    uniformPiecewiseLinear dx U s x =
      U (cellIndex dx x) + s (cellIndex dx x) * (x - cellCenter dx (cellIndex dx x)) := rfl

/-- On each half-open cell $[x_{j-1/2}, x_{j+1/2})$ with $\Delta x > 0$,
`uniformPiecewiseLinear` evaluates to the affine branch $U_j + s_j (x - x_j)$. -/
theorem uniformPiecewiseLinear_eq_on_Ico {dx : ℝ} (hdx : 0 < dx) (U s : ℤ → ℝ) {j : ℤ} {x : ℝ}
    (hx : x ∈ Set.Ico (cellLeftEdge dx j) (cellRightEdge dx j)) :
    uniformPiecewiseLinear dx U s x = U j + s j * (x - cellCenter dx j) := by
  have hj : j = cellIndex dx x := eq_cellIndex_of_isCellIndex hdx hx
  rw [uniformPiecewiseLinear_def, ← hj]

/-- For $\Delta x > 0$, `uniformPiecewiseLinear` passes through $(x_j, U_j)$ at every cell
center $x_j$. -/
@[simp, grind =]
theorem uniformPiecewiseLinear_cellCenter {dx : ℝ} (hdx : 0 < dx) (U s : ℤ → ℝ) (j : ℤ) :
    uniformPiecewiseLinear dx U s (cellCenter dx j) = U j := by
  rw [uniformPiecewiseLinear_def, cellIndex_cellCenter hdx j, sub_self, mul_zero, add_zero]

/-- With zero slopes `s = 0`, `uniformPiecewiseLinear` reduces to the piecewise constant
reconstruction $x \mapsto U_{\mathrm{cellIndex}(\Delta x, x)}$. -/
@[simp, grind =]
theorem uniformPiecewiseLinear_zero_slope (dx : ℝ) (U : ℤ → ℝ) (x : ℝ) :
    uniformPiecewiseLinear dx U 0 x = U (cellIndex dx x) := by
  rw [uniformPiecewiseLinear_def, Pi.zero_apply, zero_mul, add_zero]

/-- For $\Delta x > 0$, reconstructing a constant profile `U = fun _ ↦ c` with zero slopes `s = 0`
yields the constant function $c$ everywhere. -/
theorem uniformPiecewiseLinear_const {dx : ℝ} (hdx : 0 < dx) (c : ℝ) (x : ℝ) :
    uniformPiecewiseLinear dx (fun _ ↦ c) 0 x = c := by
  rw [uniformPiecewiseLinear_eq_on_Ico hdx (fun _ ↦ c) 0 (isCellIndex_cellIndex hdx x),
    Pi.zero_apply, zero_mul, add_zero]

/-- Reconstructing an affine cell-average profile $U_j = m x_j + c$ with uniform slope
$s_j = m$ recovers the exact global affine function $x \mapsto m x + c$ everywhere. -/
theorem uniformPiecewiseLinear_affine {dx m c : ℝ} {U s : ℤ → ℝ}
    (hU : ∀ j, U j = m * cellCenter dx j + c) (hs : ∀ j, s j = m) (x : ℝ) :
    uniformPiecewiseLinear dx U s x = m * x + c := by
  rw [uniformPiecewiseLinear_def, hU, hs]
  ring

/-- Exact cell-average identity for an affine function $x \mapsto m x + c$ when
$\Delta x \neq 0$: its cell average on cell $i$ equals its value $m x_i + c$ at the cell center.
-/
theorem cellAverageInt_affine {dx : ℝ} (hdx : dx ≠ 0) (m c : ℝ) (i : ℤ) :
    cellAverageInt dx (fun x ↦ m * x + c) i = m * cellCenter dx i + c := by
  rw [cellAverageInt_def, smul_eq_mul]
  have hint :
      ∫ x in cellLeftEdge dx i..cellRightEdge dx i, (m * x + c) =
        ∫ x in cellLeftEdge dx i..cellRightEdge dx i, (c + m * (x - 0)) := by
    refine intervalIntegral.integral_congr fun x _ ↦ by ring
  rw [hint, integral_const_add_mul_sub, cellRightEdge_sub_cellLeftEdge, ← cellCenter_eq_midpoint,
    sub_zero]
  field_simp [hdx]
  ring

/-- Local mass conservation for piecewise linear reconstruction: for $\Delta x > 0$ and arbitrary
cell values `U` and slopes `s`, the cell average of `uniformPiecewiseLinear dx U s` on cell $i$
equals $U_i$. -/
theorem cellAverageInt_uniformPiecewiseLinear {dx : ℝ} (hdx : 0 < dx) (U s : ℤ → ℝ) (i : ℤ) :
    cellAverageInt dx (uniformPiecewiseLinear dx U s) i = U i := by
  have hAB : cellLeftEdge dx i ≤ cellRightEdge dx i := (cellLeftEdge_lt_cellRightEdge hdx i).le
  have hcongr :
      ∫ x in cellLeftEdge dx i..cellRightEdge dx i, uniformPiecewiseLinear dx U s x =
        ∫ x in cellLeftEdge dx i..cellRightEdge dx i, (U i + s i * (x - cellCenter dx i)) :=
    intervalIntegral.integral_congr_Ioo_of_le hAB fun x hx ↦
      uniformPiecewiseLinear_eq_on_Ico hdx U s (Set.Ioo_subset_Ico_self hx)
  rw [cellAverageInt_def, smul_eq_mul, hcongr, integral_const_add_mul_sub,
    cellRightEdge_sub_cellLeftEdge, ← cellCenter_eq_midpoint, sub_self, mul_zero, add_zero]
  field_simp [hdx.ne']

/-- One step of the exact 3-step Reconstruct-Evolve-Average (REA) algorithm for the linear
advection equation $u_t + a\,u_x = 0$ on a uniform grid: reconstruct `uniformPiecewiseLinear`,
evolve by exact shift $x \mapsto x - a\,\Delta t$, and re-average over cell $i$. -/
noncomputable def uniformREAStep (dx dt a : ℝ) (U s : ℤ → ℝ) (i : ℤ) : ℝ :=
  cellAverageInt dx (fun x ↦ uniformPiecewiseLinear dx U s (x - a * dt)) i

theorem uniformREAStep_def (dx dt a : ℝ) (U s : ℤ → ℝ) (i : ℤ) :
    uniformREAStep dx dt a U s i =
      cellAverageInt dx (fun x ↦ uniformPiecewiseLinear dx U s (x - a * dt)) i := rfl

/-- Exact closed-form evaluation of `uniformREAStep` in the positive CFL regime $\Delta x > 0$,
$0 \le a\,\Delta t \le \Delta x$: with Courant number $\nu = a\,\Delta t / \Delta x$,
$U_i^{n+1} = U_i - \nu (U_i - U_{i-1}) - \frac{\nu(1 - \nu)}{2} \Delta x\,(s_i - s_{i-1})$. -/
theorem uniformREAStep_eq {dx dt a : ℝ} (hdx : 0 < dx) (h0 : 0 ≤ a * dt) (h1 : a * dt ≤ dx)
    (U s : ℤ → ℝ) (i : ℤ) :
    uniformREAStep dx dt a U s i =
      U i - (a * dt / dx) * (U i - U (i - 1)) -
        ((a * dt / dx) * (1 - a * dt / dx) / 2) * dx * (s i - s (i - 1)) := by
  let L := cellLeftEdge dx i
  let R := cellRightEdge dx i
  let d := a * dt
  let M := L + d
  have hLM : L ≤ M := by dsimp [M, d]; linarith
  have hMR : M ≤ R := by
    dsimp [M, L, R, d]
    linarith [cellRightEdge_sub_cellLeftEdge dx i]
  let g₁ : ℝ → ℝ := fun x ↦ U (i - 1) + s (i - 1) * (x - (cellCenter dx (i - 1) + d))
  let g₂ : ℝ → ℝ := fun x ↦ U i + s i * (x - (cellCenter dx i + d))
  have heq₁ : Set.EqOn (fun x ↦ uniformPiecewiseLinear dx U s (x - d)) g₁ (Set.Ioo L M) := by
    intro x hx
    have hRpred : cellRightEdge dx (i - 1) = L := by
      dsimp [L]
      simpa [sub_add_cancel] using cellRightEdge_eq_succ_cellLeftEdge dx (i - 1)
    have hLpred : cellLeftEdge dx (i - 1) = L - dx := by
      linarith [cellRightEdge_sub_cellLeftEdge dx (i - 1), hRpred]
    have hmem : x - d ∈ Set.Ico (cellLeftEdge dx (i - 1)) (cellRightEdge dx (i - 1)) := by
      rw [Set.mem_Ico, hLpred, hRpred]
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    dsimp only
    rw [uniformPiecewiseLinear_eq_on_Ico hdx U s hmem]
    dsimp [g₁]
    ring
  have heq₂ : Set.EqOn (fun x ↦ uniformPiecewiseLinear dx U s (x - d)) g₂ (Set.Ioo M R) := by
    intro x hx
    have hmem : x - d ∈ Set.Ico (cellLeftEdge dx i) (cellRightEdge dx i) :=
      ⟨by change L ≤ x - d; linarith [hx.1], by change x - d < R; linarith [hx.2]⟩
    dsimp only
    rw [uniformPiecewiseLinear_eq_on_Ico hdx U s hmem]
    dsimp [g₂]
    ring
  have hg₁_cont : Continuous g₁ :=
    continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const))
  have hg₂_cont : Continuous g₂ :=
    continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const))
  have hint₁ : IntervalIntegrable (fun x ↦ uniformPiecewiseLinear dx U s (x - d))
      MeasureTheory.volume L M :=
    (hg₁_cont.intervalIntegrable L M).congr_uIoo (Set.uIoo_of_le hLM ▸ heq₁.symm)
  have hint₂ : IntervalIntegrable (fun x ↦ uniformPiecewiseLinear dx U s (x - d))
      MeasureTheory.volume M R :=
    (hg₂_cont.intervalIntegrable M R).congr_uIoo (Set.uIoo_of_le hMR ▸ heq₂.symm)
  have hsplit :
      ∫ x in L..R, uniformPiecewiseLinear dx U s (x - d) =
        (∫ x in L..M, g₁ x) + ∫ x in M..R, g₂ x := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hint₁ hint₂,
      intervalIntegral.integral_congr_Ioo_of_le hLM heq₁,
      intervalIntegral.integral_congr_Ioo_of_le hMR heq₂]
  have hint_g₁ : ∫ x in L..M, g₁ x =
      U (i - 1) * (M - L) + s (i - 1) * (M - L) * ((L + M) / 2 - (cellCenter dx (i - 1) + d)) :=
    integral_const_add_mul_sub L M (cellCenter dx (i - 1) + d) (U (i - 1)) (s (i - 1))
  have hint_g₂ : ∫ x in M..R, g₂ x =
      U i * (R - M) + s i * (R - M) * ((M + R) / 2 - (cellCenter dx i + d)) :=
    integral_const_add_mul_sub M R (cellCenter dx i + d) (U i) (s i)
  rw [uniformREAStep_def, cellAverageInt_def, smul_eq_mul]
  change dx⁻¹ * ∫ x in L..R, uniformPiecewiseLinear dx U s (x - d) = _
  rw [hsplit, hint_g₁, hint_g₂]
  dsimp [M, L, R, d]
  rw [cellLeftEdge_def, cellRightEdge_def, cellCenter_def, cellCenter_def,
    Int.cast_sub, Int.cast_one]
  field_simp [hdx.ne']
  ring

/-- Interface numerical flux
$F_{j+1/2}^{\mathrm{REA}} = a\bigl(U_j + \frac{1 - \nu}{2} \Delta x\, s_j\bigr)$
with $\nu = a\,\Delta t / \Delta x$, representing the time-averaged right-edge value of the
advected piecewise linear reconstruction over $[t_n, t_{n+1}]$. -/
noncomputable def reaNumericalFlux (dx dt a : ℝ) (U s : ℤ → ℝ) (j : ℤ) : ℝ :=
  a * (U j + ((1 - a * dt / dx) / 2) * dx * s j)

theorem reaNumericalFlux_def (dx dt a : ℝ) (U s : ℤ → ℝ) :
    reaNumericalFlux dx dt a U s =
      fun j ↦ a * (U j + ((1 - a * dt / dx) / 2) * dx * s j) := rfl

@[simp, grind =]
theorem reaNumericalFlux_apply (dx dt a : ℝ) (U s : ℤ → ℝ) (j : ℤ) :
    reaNumericalFlux dx dt a U s j = a * (U j + ((1 - a * dt / dx) / 2) * dx * s j) := rfl

/-- With zero slopes `s = 0`, `reaNumericalFlux` reduces to `upwindFlux`. -/
theorem reaNumericalFlux_zero_slope (dx dt a : ℝ) (U : ℤ → ℝ) (j : ℤ) :
    reaNumericalFlux dx dt a U 0 j = upwindFlux a U j := by
  simp

/-- Conservation form of the 3-step REA algorithm: for $\Delta x > 0$ and
$0 \le a\,\Delta t \le \Delta x$, `uniformREAStep` coincides with `conservativeUpdate` driven by
`reaNumericalFlux`. -/
theorem uniformREAStep_eq_conservativeUpdate {dx dt a : ℝ} (hdx : 0 < dx) (h0 : 0 ≤ a * dt)
    (h1 : a * dt ≤ dx) (U s : ℤ → ℝ) (i : ℤ) :
    uniformREAStep dx dt a U s i =
      conservativeUpdate dt dx U (reaNumericalFlux dx dt a U s) i := by
  rw [uniformREAStep_eq hdx h0 h1, conservativeUpdate_def, reaNumericalFlux_apply,
    reaNumericalFlux_apply, smul_eq_mul]
  field_simp [hdx.ne']
  ring

/-- CFL-conditioned REA update: if $a > 0$ and `(dt, dx, a, ν)` satisfies `SatisfiesCFLCondition`,
then `uniformREAStep` equals the closed-form REA update. -/
theorem uniformREAStep_eq_of_satisfiesCFLCondition {dx dt a ν : ℝ} (ha : 0 < a)
    (hcfl : SatisfiesCFLCondition dt dx a ν) (U s : ℤ → ℝ) (i : ℤ) :
    uniformREAStep dx dt a U s i =
      U i - (a * dt / dx) * (U i - U (i - 1)) -
        ((a * dt / dx) * (1 - a * dt / dx) / 2) * dx * (s i - s (i - 1)) := by
  have h0 : 0 ≤ a * dt := mul_nonneg ha.le hcfl.dt_pos.le
  have h1 : a * dt ≤ dx := by
    calc a * dt = dt * a := mul_comm a dt
      _ ≤ ν * dx := hcfl.mul_le
      _ ≤ 1 * dx := mul_le_mul_of_nonneg_right hcfl.cfl_le_one hcfl.dx_pos.le
      _ = dx := one_mul dx
  exact uniformREAStep_eq hcfl.dx_pos h0 h1 U s i

/-- With piecewise constant reconstruction (`s = 0`), for $\Delta x > 0$ and
$0 \le a\,\Delta t \le \Delta x$, `uniformREAStep` equals the explicit donor-cell upwind update
$U_i - \frac{a\,\Delta t}{\Delta x}(U_i - U_{i-1})$. -/
theorem uniformREAStep_zero_slope {dx dt a : ℝ} (hdx : 0 < dx) (h0 : 0 ≤ a * dt)
    (h1 : a * dt ≤ dx) (U : ℤ → ℝ) (i : ℤ) :
    uniformREAStep dx dt a U 0 i = U i - (a * dt / dx) * (U i - U (i - 1)) := by
  rw [uniformREAStep_eq hdx h0 h1]
  simp only [Pi.zero_apply, sub_self, mul_zero, sub_zero]

/-- Equivalence of piecewise-constant REA and the conservative donor-cell upwind scheme for
$\Delta x > 0$ and $0 \le a\,\Delta t \le \Delta x$. -/
theorem uniformREAStep_zero_slope_eq_conservativeUpdate {dx dt a : ℝ} (hdx : 0 < dx)
    (h0 : 0 ≤ a * dt) (h1 : a * dt ≤ dx) (U : ℤ → ℝ) (i : ℤ) :
    uniformREAStep dx dt a U 0 i = conservativeUpdate dt dx U (upwindFlux a U) i := by
  rw [uniformREAStep_zero_slope hdx h0 h1, conservativeUpdate_upwindFlux]

/-- Constant-state preservation of `uniformREAStep` for $\Delta x \neq 0$ and zero slopes. -/
theorem uniformREAStep_const {dx : ℝ} (hdx : dx ≠ 0) (dt a c : ℝ) (i : ℤ) :
    uniformREAStep dx dt a (fun _ ↦ c) 0 i = c := by
  rw [uniformREAStep_def]
  simp_rw [uniformPiecewiseLinear_zero_slope]
  exact cellAverageInt_const hdx c i

/-- Affine exactness of `uniformREAStep` for $\Delta x \neq 0$: given affine cell averages
$U_j = m x_j + c$ and exact slopes $s_j = m$, `uniformREAStep` returns the exact advected
cell average $m(x_i - a\,\Delta t) + c$. -/
theorem uniformREAStep_affine {dx : ℝ} (hdx : dx ≠ 0) (dt a : ℝ) {m c : ℝ} {U s : ℤ → ℝ}
    (hU : ∀ j, U j = m * cellCenter dx j + c) (hs : ∀ j, s j = m) (i : ℤ) :
    uniformREAStep dx dt a U s i = m * (cellCenter dx i - a * dt) + c := by
  rw [uniformREAStep_def]
  have heq : (fun x ↦ uniformPiecewiseLinear dx U s (x - a * dt)) =
      fun x ↦ m * x + (c - m * (a * dt)) := by
    ext x
    rw [uniformPiecewiseLinear_affine hU hs]
    ring
  rw [heq, cellAverageInt_affine hdx]
  ring

end REAAlgorithm

end Papers.arxiv_2102_04435
