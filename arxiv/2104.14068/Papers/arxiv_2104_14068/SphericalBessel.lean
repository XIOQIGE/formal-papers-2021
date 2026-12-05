module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryan Kohl, Eduardo Corona, Vani Cheruvu,
   Shravan Veerapaneni, "Fast and accurate solvers for simulating Janus particle suspensions in
   Stokes flow", arXiv:2104.14068 (v1), https://arxiv.org/abs/2104.14068. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_14068.Defs

import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Bounds
import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Connection
import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.FirstKind
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Modified Spherical Bessel Functions, Wronskian, Fundamental System, and Scaling Laws

Smoothness, explicit `n = 0` forms, spherical Bessel ODE, exact Wronskian `-π / (2 λ²)`,
asymptotics at `0⁺` and `∞`, uniqueness of the fundamental system `{i_n(λ r), k_n(λ r)}` on open
intervals of `(0, ∞)`, `2 × 2` jump linear systems, and Appendix C scaling laws (`lemma:scaling`)
for `arXiv:2104.14068v1`.

## Main declarations

* `contDiffOn_modSphBesselI`, `contDiffOn_modSphBesselK`, `modSphBesselI_pos`,
  `modSphBesselK_pos`, `modSphBesselI_zero`, `modSphBesselK_zero`, `deriv_modSphBesselI_zero`,
  `deriv_modSphBesselK_zero`: smoothness, positivity, and `n = 0` formulas and derivatives.
* `sq_mul_deriv_deriv_modSphBesselI`, `sq_mul_deriv_deriv_modSphBesselK`: spherical Bessel ODE.
* `wronskian_modSphBessel`, `wronskian_modSphBessel_scaled`: exact Wronskians `-π / (2 x²)` and
  `-π / (2 λ r²)`.
* `tendsto_modSphBesselK_atTop`, `tendsto_modSphBesselI_atTop`,
  `tendsto_rpow_mul_modSphBesselK_nhdsGT_zero`, `tendsto_modSphBesselK_nhdsGT_zero`,
  `tendsto_modSphBesselI_nhdsGT_zero`, `bdd_modSphBesselI_Ioo`,
  `eq_linear_comb_of_sphericalBesselODE`: asymptotics and fundamental system representation.
* `solve_singleLayer_jump_system`, `solve_doubleLayer_jump_system`: `2 × 2` jump linear systems.
* `sphereSL_scaling`, `sphereDL_scaling`, `sphereSL'_scaling`, `sphereDL'_scaling`: Appendix C
  scaling laws (`lemma:scaling`).

## Source correspondence

* `Appendix.tex` (``, lines 14–58, 73–80): spherical Bessel ODE,
  modified spherical Bessel functions `i_n`, `k_n`, Wronskian, and jump linear systems.
* `Appendix.tex` (``, `lemma:scaling`, lines 128–145): scaling laws for
  screened Laplace layer potentials and their normal derivatives on spheres of radius `r > 0`.
-/

public section

noncomputable section

namespace Papers.arxiv_2104_14068

open Filter MeasureTheory Metric Set
open scoped ContDiff Real RealInnerProductSpace Topology

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "S²" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-! ### Smoothness, Positivity, and Explicit `n = 0` Formulas -/

section BasicProperties

private lemma contDiffOn_besselI_Ioi (ν : ℝ) : ContDiffOn ℝ ∞ (Real.besselI ν) (Ioi 0) := by
  have heq : Real.besselI ν = fun x : ℝ ↦
      Complex.reCLM (Complex.besselI (ν : ℂ) (Complex.ofRealCLM x)) :=
    funext fun x ↦ (Complex.besselI_ofReal_re ν x).symm
  rw [heq]
  refine isOpen_Ioi.contDiffOn_iff.mpr fun x (hx : 0 < x) ↦ ?_
  have hslit : (x : ℂ) ∈ Complex.slitPlane := Or.inl (by simpa using hx)
  have hc : ContDiffAt ℝ ∞ (Complex.besselI (ν : ℂ)) (x : ℂ) :=
    (((Complex.analyticAt_besselI (ν : ℂ) hslit).contDiffAt (n := (∞ : ℕ∞ω))).of_le
      (by simp)).restrict_scalars ℝ
  exact Complex.reCLM.contDiff.contDiffAt.comp x (hc.comp x Complex.ofRealCLM.contDiff.contDiffAt)

private lemma contDiffOn_sqrt_pi_div_two_mul :
    ContDiffOn ℝ ∞ (fun x : ℝ ↦ Real.sqrt (Real.pi / (2 * x))) (Ioi 0) := by
  refine ContDiffOn.sqrt ?_ fun x (hx : 0 < x) ↦ by positivity
  exact contDiffOn_const.div (contDiffOn_const.mul contDiffOn_id) fun x (hx : 0 < x) ↦ by
    positivity

/-- `modSphBesselI n` is `C^∞`-smooth on `(0, ∞)`. -/
theorem contDiffOn_modSphBesselI (n : ℕ) : ContDiffOn ℝ ∞ (modSphBesselI n) (Ioi 0) := by
  have heq : modSphBesselI n =
      fun x ↦ Real.sqrt (Real.pi / (2 * x)) * Real.besselI ((n : ℝ) + 1 / 2) x :=
    funext (modSphBesselI_def n)
  rw [heq]
  exact contDiffOn_sqrt_pi_div_two_mul.mul (contDiffOn_besselI_Ioi ((n : ℝ) + 1 / 2))

/-- `modSphBesselK n` is `C^∞`-smooth on `(0, ∞)`. -/
theorem contDiffOn_modSphBesselK (n : ℕ) : ContDiffOn ℝ ∞ (modSphBesselK n) (Ioi 0) := by
  have heq : modSphBesselK n =
      fun x ↦ Real.sqrt (Real.pi / (2 * x)) * Real.besselK ((n : ℝ) + 1 / 2) x :=
    funext (modSphBesselK_def n)
  rw [heq]
  exact contDiffOn_sqrt_pi_div_two_mul.mul (Real.contDiffOn_besselK_Ioi ((n : ℝ) + 1 / 2))

theorem differentiableAt_modSphBesselI (n : ℕ) {x : ℝ} (hx : 0 < x) :
    DifferentiableAt ℝ (modSphBesselI n) x :=
  ((contDiffOn_modSphBesselI n).contDiffAt (isOpen_Ioi.mem_nhds hx)).differentiableAt (by simp)

theorem differentiableAt_modSphBesselK (n : ℕ) {x : ℝ} (hx : 0 < x) :
    DifferentiableAt ℝ (modSphBesselK n) x :=
  ((contDiffOn_modSphBesselK n).contDiffAt (isOpen_Ioi.mem_nhds hx)).differentiableAt (by simp)

theorem deriv_modSphBesselI_mul (n : ℕ) {lam r : ℝ} (hlam : 0 < lam) (hr : 0 < r) :
    deriv (fun y ↦ modSphBesselI n (lam * y)) r = lam * deriv (modSphBesselI n) (lam * r) := by
  have hd := (differentiableAt_modSphBesselI n (mul_pos hlam hr)).hasDerivAt.comp r
    ((hasDerivAt_id' r).const_mul lam)
  change HasDerivAt (fun y ↦ modSphBesselI n (lam * y)) _ r at hd
  rw [hd.deriv]
  ring

theorem deriv_modSphBesselK_mul (n : ℕ) {lam r : ℝ} (hlam : 0 < lam) (hr : 0 < r) :
    deriv (fun y ↦ modSphBesselK n (lam * y)) r = lam * deriv (modSphBesselK n) (lam * r) := by
  have hd := (differentiableAt_modSphBesselK n (mul_pos hlam hr)).hasDerivAt.comp r
    ((hasDerivAt_id' r).const_mul lam)
  change HasDerivAt (fun y ↦ modSphBesselK n (lam * y)) _ r at hd
  rw [hd.deriv]
  ring

/-- Strict positivity of `modSphBesselK n x` for `0 < x`. -/
theorem modSphBesselK_pos (n : ℕ) {x : ℝ} (hx : 0 < x) : 0 < modSphBesselK n x := by
  rw [modSphBesselK_def]
  exact mul_pos (Real.sqrt_pos.mpr (by positivity)) (Real.besselK_pos _ hx)

/-- Strict positivity of `modSphBesselI n x` for `0 < x`. -/
theorem modSphBesselI_pos (n : ℕ) {x : ℝ} (hx : 0 < x) : 0 < modSphBesselI n x := by
  rw [modSphBesselI_def]
  have hν : (-1 : ℝ) < (n : ℝ) + 1 / 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  exact mul_pos (Real.sqrt_pos.mpr (by positivity)) (Real.besselI_pos hν hx)

/-- Closed form `i_0(x) = sinh x / x` for `0 < x`. -/
theorem modSphBesselI_zero {x : ℝ} (hx : 0 < x) :
    modSphBesselI 0 x = Real.sinh x / x := by
  rw [modSphBesselI_def, Nat.cast_zero, zero_add, Real.besselI_one_half hx]
  have hsqrt : Real.sqrt (Real.pi / (2 * x)) * Real.sqrt (2 / (Real.pi * x)) = 1 / x := by
    rw [← Real.sqrt_mul (by positivity),
      show Real.pi / (2 * x) * (2 / (Real.pi * x)) = (1 / x) ^ 2 by
        field_simp [Real.pi_ne_zero, hx.ne'],
      Real.sqrt_sq (by positivity)]
  rw [← mul_assoc, hsqrt]
  ring

/-- Closed form `k_0(x) = (π / (2 x)) * exp (-x)` for `0 < x`. -/
theorem modSphBesselK_zero {x : ℝ} (hx : 0 < x) :
    modSphBesselK 0 x = (Real.pi / (2 * x)) * Real.exp (-x) := by
  rw [modSphBesselK_def, Nat.cast_zero, zero_add, Real.besselK_one_half hx, ← mul_assoc,
    Real.mul_self_sqrt (by positivity)]

/-- Derivative of `i_0(x) = sinh x / x` for `0 < x`. -/
theorem deriv_modSphBesselI_zero {x : ℝ} (hx : 0 < x) :
    deriv (modSphBesselI 0) x = (x * Real.cosh x - Real.sinh x) / x ^ 2 := by
  have hev : modSphBesselI 0 =ᶠ[𝓝 x] fun y ↦ Real.sinh y / y := by
    filter_upwards [eventually_gt_nhds hx] with y hy using modSphBesselI_zero hy
  have hd : HasDerivAt (fun y ↦ Real.sinh y / y)
      ((Real.cosh x * x - Real.sinh x * 1) / x ^ 2) x :=
    (Real.hasDerivAt_sinh x).div (hasDerivAt_id' x) hx.ne'
  rw [(hd.congr_of_eventuallyEq hev).deriv]
  ring

/-- Derivative of `k_0(x) = (π / (2 x)) * exp (-x)` for `0 < x`. -/
theorem deriv_modSphBesselK_zero {x : ℝ} (hx : 0 < x) :
    deriv (modSphBesselK 0) x = -(Real.pi * (x + 1) * Real.exp (-x) / (2 * x ^ 2)) := by
  have hev : modSphBesselK 0 =ᶠ[𝓝 x] fun y ↦ (Real.pi / (2 * y)) * Real.exp (-y) := by
    filter_upwards [eventually_gt_nhds hx] with y hy using modSphBesselK_zero hy
  have hd1 : HasDerivAt (fun y : ℝ ↦ Real.pi / (2 * y)) ((Real.pi / 2) * (-1 / x ^ 2)) x := by
    refine (((hasDerivAt_id' x).inv hx.ne').const_mul (Real.pi / 2)).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ ?_)
    simp only [Pi.inv_apply]; ring
  have hd2 : HasDerivAt (fun y : ℝ ↦ Real.exp (-y)) (-Real.exp (-x)) x := by
    simpa using (hasDerivAt_id' x).neg.exp
  rw [((hd1.mul hd2).congr_of_eventuallyEq hev).deriv]
  field_simp [hx.ne']
  ring

end BasicProperties

/-! ### Spherical Bessel ODE and Exact Wronskian -/

section ODEAndWronskian

private lemma sqrt_pi_div_two_mul_eq (x : ℝ) (hx : 0 < x) :
    Real.sqrt (Real.pi / (2 * x)) = Real.sqrt (Real.pi / 2) * x ^ (-1 / 2 : ℝ) := by
  have hxinv : Real.sqrt x⁻¹ = x ^ (-1 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow, Real.inv_rpow hx.le, ← Real.rpow_neg hx.le]
    norm_num
  rw [show Real.pi / (2 * x) = (Real.pi / 2) * x⁻¹ by ring,
    Real.sqrt_mul (by positivity), hxinv]

private lemma hasDerivAt_sqrt_prefactor {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y ↦ Real.sqrt (Real.pi / (2 * y)))
      (-(1 / (2 * x)) * Real.sqrt (Real.pi / (2 * x))) x := by
  let s : ℝ → ℝ := fun y ↦ Real.sqrt (Real.pi / 2) * y ^ (-1 / 2 : ℝ)
  have hev : (fun y ↦ Real.sqrt (Real.pi / (2 * y))) =ᶠ[𝓝 x] s := by
    filter_upwards [eventually_gt_nhds hx] with y hy using sqrt_pi_div_two_mul_eq y hy
  have hd : HasDerivAt s
      (Real.sqrt (Real.pi / 2) * ((-1 / 2 : ℝ) * x ^ ((-1 / 2 : ℝ) - 1))) x :=
    (Real.hasDerivAt_rpow_const (Or.inl hx.ne')).const_mul _
  refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
  rw [sqrt_pi_div_two_mul_eq x hx, Real.rpow_sub hx, Real.rpow_one]
  ring

private lemma sphere_transform_ode {g : ℝ → ℝ} (n : ℕ) {x : ℝ} (hx : 0 < x)
    (hg : ContDiffOn ℝ ∞ g (Ioi 0))
    (hode : x ^ 2 * deriv (deriv g) x + x * deriv g x -
      (x ^ 2 + ((n : ℝ) + 1 / 2) ^ 2) * g x = 0) :
    let h : ℝ → ℝ := fun y ↦ Real.sqrt (Real.pi / (2 * y)) * g y
    x ^ 2 * deriv (deriv h) x + 2 * x * deriv h x -
      (x ^ 2 + (n : ℝ) * ((n : ℝ) + 1)) * h x = 0 := by
  intro h
  let s : ℝ → ℝ := fun y ↦ Real.sqrt (Real.pi / (2 * y))
  have hg1 : ContDiffOn ℝ ∞ (deriv g) (Ioi 0) := hg.deriv_of_isOpen isOpen_Ioi (by simp)
  have hd_g (y : ℝ) (hy : 0 < y) : HasDerivAt g (deriv g y) y :=
    ((hg.contDiffAt (isOpen_Ioi.mem_nhds hy)).differentiableAt (by simp)).hasDerivAt
  have hd_g' : HasDerivAt (deriv g) (deriv (deriv g) x) x :=
    ((hg1.contDiffAt (isOpen_Ioi.mem_nhds hx)).differentiableAt (by simp)).hasDerivAt
  have hd_s (y : ℝ) (hy : 0 < y) : HasDerivAt s (-(1 / (2 * y)) * s y) y :=
    hasDerivAt_sqrt_prefactor hy
  have hd_h : HasDerivAt h (-(1 / (2 * x)) * s x * g x + s x * deriv g x) x :=
    ((hd_s x hx).mul (hd_g x hx)).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  have hev_h' : deriv h =ᶠ[𝓝 x] fun y ↦ -(1 / (2 * y)) * s y * g y + s y * deriv g y := by
    filter_upwards [eventually_gt_nhds hx] with y hy
    exact (((hd_s y hy).mul (hd_g y hy)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)).deriv
  have hd_coeff : HasDerivAt (fun y ↦ -(1 / (2 * y))) (1 / (2 * x ^ 2)) x := by
    have hd0 := ((hasDerivAt_id' x).inv hx.ne').const_mul (-1 / 2 : ℝ)
    refine (hd0.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)).congr_deriv (by ring)
    simp only [Pi.inv_apply]; ring
  have hd_h' : HasDerivAt (deriv h)
      (((1 / (2 * x ^ 2)) * s x + -(1 / (2 * x)) * (-(1 / (2 * x)) * s x)) * g x +
        (-(1 / (2 * x)) * s x) * deriv g x +
        ((-(1 / (2 * x)) * s x) * deriv g x + s x * deriv (deriv g) x)) x :=
    (((hd_coeff.mul (hd_s x hx)).mul (hd_g x hx)).add ((hd_s x hx).mul hd_g')).congr_of_eventuallyEq
      hev_h'
  rw [hd_h'.deriv, hd_h.deriv]
  change x ^ 2 * _ + 2 * x * _ - (x ^ 2 + (n : ℝ) * ((n : ℝ) + 1)) * (s x * g x) = 0
  field_simp [hx.ne']
  linear_combination 4 * s x * hode

private lemma ode_scale_mul {h : ℝ → ℝ} (n : ℕ) {lam r : ℝ} (hlam : 0 < lam) (hr : 0 < r)
    (hh : ContDiffOn ℝ ∞ h (Ioi 0))
    (hode : (lam * r) ^ 2 * deriv (deriv h) (lam * r) + 2 * (lam * r) * deriv h (lam * r) -
      ((lam * r) ^ 2 + (n : ℝ) * ((n : ℝ) + 1)) * h (lam * r) = 0) :
    r ^ 2 * deriv (deriv (fun y ↦ h (lam * y))) r +
      2 * r * deriv (fun y ↦ h (lam * y)) r -
      (lam ^ 2 * r ^ 2 + (n : ℝ) * ((n : ℝ) + 1)) * h (lam * r) = 0 := by
  have hx : 0 < lam * r := mul_pos hlam hr
  have hh1 : ContDiffOn ℝ ∞ (deriv h) (Ioi 0) := hh.deriv_of_isOpen isOpen_Ioi (by simp)
  have hd1 (y : ℝ) (hy : 0 < y) :
      deriv (fun z ↦ h (lam * z)) y = lam * deriv h (lam * y) := by
    have hcomp := ((hh.contDiffAt (isOpen_Ioi.mem_nhds (mul_pos hlam hy))).differentiableAt
      (by simp)).hasDerivAt.comp y ((hasDerivAt_id' y).const_mul lam)
    change HasDerivAt (fun z ↦ h (lam * z)) _ y at hcomp
    rw [hcomp.deriv]
    ring
  have hev1 : deriv (fun z ↦ h (lam * z)) =ᶠ[𝓝 r] fun y ↦ lam * deriv h (lam * y) := by
    filter_upwards [eventually_gt_nhds hr] with y hy using hd1 y hy
  have hd2 : HasDerivAt (fun y ↦ lam * deriv h (lam * y))
      (lam ^ 2 * deriv (deriv h) (lam * r)) r := by
    have hcomp := (((hh1.contDiffAt (isOpen_Ioi.mem_nhds hx)).differentiableAt
      (by simp)).hasDerivAt.comp r ((hasDerivAt_id' r).const_mul lam)).const_mul lam
    exact (hcomp.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
  rw [(hd2.congr_of_eventuallyEq hev1).deriv, hd1 r hr]
  linear_combination hode

/-- Spherical Bessel ODE for `r ↦ modSphBesselI n (lam * r)` (`Appendix.tex:14`). -/
theorem sq_mul_deriv_deriv_modSphBesselI (n : ℕ) {lam r : ℝ} (hlam : 0 < lam) (hr : 0 < r) :
    r ^ 2 * deriv (deriv (fun y ↦ modSphBesselI n (lam * y))) r +
      2 * r * deriv (fun y ↦ modSphBesselI n (lam * y)) r -
      (lam ^ 2 * r ^ 2 + (n : ℝ) * ((n : ℝ) + 1)) * modSphBesselI n (lam * r) = 0 := by
  have hx : 0 < lam * r := mul_pos hlam hr
  have h1 := sphere_transform_ode n hx (contDiffOn_besselI_Ioi ((n : ℝ) + 1 / 2))
    (Real.sq_mul_deriv_deriv_besselI_sub ((n : ℝ) + 1 / 2) hx.ne')
  have heq : modSphBesselI n =
      fun y ↦ Real.sqrt (Real.pi / (2 * y)) * Real.besselI ((n : ℝ) + 1 / 2) y :=
    funext (modSphBesselI_def n)
  have hcd := contDiffOn_modSphBesselI n
  rw [heq] at hcd ⊢
  exact ode_scale_mul n hlam hr hcd h1

/-- Spherical Bessel ODE for `r ↦ modSphBesselK n (lam * r)` (`Appendix.tex:14`). -/
theorem sq_mul_deriv_deriv_modSphBesselK (n : ℕ) {lam r : ℝ} (hlam : 0 < lam) (hr : 0 < r) :
    r ^ 2 * deriv (deriv (fun y ↦ modSphBesselK n (lam * y))) r +
      2 * r * deriv (fun y ↦ modSphBesselK n (lam * y)) r -
      (lam ^ 2 * r ^ 2 + (n : ℝ) * ((n : ℝ) + 1)) * modSphBesselK n (lam * r) = 0 := by
  have hx : 0 < lam * r := mul_pos hlam hr
  have h1 := sphere_transform_ode n hx (Real.contDiffOn_besselK_Ioi ((n : ℝ) + 1 / 2))
    (Real.sq_mul_deriv_deriv_besselK_sub ((n : ℝ) + 1 / 2) hx)
  have heq : modSphBesselK n =
      fun y ↦ Real.sqrt (Real.pi / (2 * y)) * Real.besselK ((n : ℝ) + 1 / 2) y :=
    funext (modSphBesselK_def n)
  have hcd := contDiffOn_modSphBesselK n
  rw [heq] at hcd ⊢
  exact ode_scale_mul n hlam hr hcd h1

/-- Exact Wronskian of `modSphBesselI n` and `modSphBesselK n` (`Appendix.tex:58`). -/
theorem wronskian_modSphBessel (n : ℕ) {x : ℝ} (hx : 0 < x) :
    modSphBesselI n x * deriv (modSphBesselK n) x -
      deriv (modSphBesselI n) x * modSphBesselK n x = -(Real.pi / (2 * x ^ 2)) := by
  let s : ℝ → ℝ := fun y ↦ Real.sqrt (Real.pi / (2 * y))
  have hs := hasDerivAt_sqrt_prefactor hx
  have hI : HasDerivAt (Real.besselI ((n : ℝ) + 1 / 2))
      (deriv (Real.besselI ((n : ℝ) + 1 / 2)) x) x :=
    (((contDiffOn_besselI_Ioi ((n : ℝ) + 1 / 2)).contDiffAt
      (isOpen_Ioi.mem_nhds hx)).differentiableAt (by simp)).hasDerivAt
  have hK : HasDerivAt (Real.besselK ((n : ℝ) + 1 / 2))
      (deriv (Real.besselK ((n : ℝ) + 1 / 2)) x) x :=
    (Real.hasDerivAt_besselK ((n : ℝ) + 1 / 2) hx).deriv ▸
      Real.hasDerivAt_besselK ((n : ℝ) + 1 / 2) hx
  have hdI : deriv (modSphBesselI n) x =
      -(1 / (2 * x)) * s x * Real.besselI ((n : ℝ) + 1 / 2) x +
        s x * deriv (Real.besselI ((n : ℝ) + 1 / 2)) x := by
    have heq : modSphBesselI n = fun y ↦ s y * Real.besselI ((n : ℝ) + 1 / 2) y :=
      funext (modSphBesselI_def n)
    rw [heq]; exact (hs.mul hI).deriv
  have hdK : deriv (modSphBesselK n) x =
      -(1 / (2 * x)) * s x * Real.besselK ((n : ℝ) + 1 / 2) x +
        s x * deriv (Real.besselK ((n : ℝ) + 1 / 2)) x := by
    have heq : modSphBesselK n = fun y ↦ s y * Real.besselK ((n : ℝ) + 1 / 2) y :=
      funext (modSphBesselK_def n)
    rw [heq]; exact (hs.mul hK).deriv
  have hW := Real.wronskian_besselI_besselK ((n : ℝ) + 1 / 2) hx
  have hs2 : s x ^ 2 = Real.pi / (2 * x) := Real.sq_sqrt (by positivity)
  rw [modSphBesselI_def, modSphBesselK_def, hdI, hdK]
  calc
    s x * Real.besselI ((n : ℝ) + 1 / 2) x *
        (-(1 / (2 * x)) * s x * Real.besselK ((n : ℝ) + 1 / 2) x +
          s x * deriv (Real.besselK ((n : ℝ) + 1 / 2)) x) -
        (-(1 / (2 * x)) * s x * Real.besselI ((n : ℝ) + 1 / 2) x +
          s x * deriv (Real.besselI ((n : ℝ) + 1 / 2)) x) *
        (s x * Real.besselK ((n : ℝ) + 1 / 2) x)
        = s x ^ 2 * (Real.besselI ((n : ℝ) + 1 / 2) x * deriv (Real.besselK ((n : ℝ) + 1 / 2)) x -
            deriv (Real.besselI ((n : ℝ) + 1 / 2)) x * Real.besselK ((n : ℝ) + 1 / 2) x) := by ring
    _ = -(Real.pi / (2 * x ^ 2)) := by rw [hs2, hW]; field_simp [hx.ne']

/-- Scaled Wronskian of `r ↦ i_n(λ r)` and `r ↦ k_n(λ r)` (`Appendix.tex:58`). -/
theorem wronskian_modSphBessel_scaled (n : ℕ) {lam r : ℝ} (hlam : 0 < lam) (hr : 0 < r) :
    modSphBesselI n (lam * r) * deriv (fun y ↦ modSphBesselK n (lam * y)) r -
      deriv (fun y ↦ modSphBesselI n (lam * y)) r * modSphBesselK n (lam * r) =
      -(Real.pi / (2 * lam * r ^ 2)) := by
  rw [deriv_modSphBesselI_mul n hlam hr, deriv_modSphBesselK_mul n hlam hr]
  have hW := wronskian_modSphBessel n (mul_pos hlam hr)
  calc
    modSphBesselI n (lam * r) * (lam * deriv (modSphBesselK n) (lam * r)) -
        lam * deriv (modSphBesselI n) (lam * r) * modSphBesselK n (lam * r)
        = lam * (modSphBesselI n (lam * r) * deriv (modSphBesselK n) (lam * r) -
            deriv (modSphBesselI n) (lam * r) * modSphBesselK n (lam * r)) := by ring
    _ = -(Real.pi / (2 * lam * r ^ 2)) := by rw [hW]; field_simp [hlam.ne', hr.ne']

end ODEAndWronskian

/-! ### Asymptotics and Fundamental System Uniqueness -/

section AsymptoticsAndUniqueness

/-- Exponential upper bound on `modSphBesselK n x` for `0 < x`. -/
theorem modSphBesselK_le (n : ℕ) {x : ℝ} (hx : 0 < x) :
    modSphBesselK n x ≤
      (Real.pi / x) * Real.exp (-x + ((n : ℝ) + 1 / 2) ^ 2 / (2 * x)) := by
  rw [modSphBesselK_def]
  have hK := Real.besselK_le_sqrt_two_mul_pi_div_mul_exp ((n : ℝ) + 1 / 2) hx
  have hmul : Real.sqrt (Real.pi / (2 * x)) * Real.sqrt (2 * Real.pi / x) = Real.pi / x := by
    rw [← Real.sqrt_mul (by positivity),
      show Real.pi / (2 * x) * (2 * Real.pi / x) = (Real.pi / x) ^ 2 by field_simp [hx.ne'],
      Real.sqrt_sq (by positivity)]
  calc
    Real.sqrt (Real.pi / (2 * x)) * Real.besselK ((n : ℝ) + 1 / 2) x
        ≤ Real.sqrt (Real.pi / (2 * x)) *
            (Real.sqrt (2 * Real.pi / x) * Real.exp (-x + ((n : ℝ) + 1 / 2) ^ 2 / (2 * x))) :=
          mul_le_mul_of_nonneg_left hK (Real.sqrt_nonneg _)
    _ = (Real.pi / x) * Real.exp (-x + ((n : ℝ) + 1 / 2) ^ 2 / (2 * x)) := by
          rw [← mul_assoc, hmul]

/-- Far-field decay `k_n(x) → 0` as `x → ∞`. -/
theorem tendsto_modSphBesselK_atTop (n : ℕ) :
    Tendsto (modSphBesselK n) atTop (𝓝 0) := by
  set ν : ℝ := (n : ℝ) + 1 / 2
  set C : ℝ := Real.pi * Real.exp (ν ^ 2 / 2)
  have hlim : Tendsto (fun x : ℝ ↦ C * Real.exp (-x)) atTop (𝓝 0) := by
    simpa using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul C
  refine squeeze_zero' (eventually_gt_atTop (0 : ℝ) |>.mono fun x hx ↦
    (modSphBesselK_pos n hx).le) ?_ hlim
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  have h1 : Real.pi / x ≤ Real.pi := div_le_self Real.pi_pos.le hx
  have h2 : ν ^ 2 / (2 * x) ≤ ν ^ 2 / 2 :=
    div_le_div_of_nonneg_left (sq_nonneg _) two_pos (by linarith)
  have hexp : Real.exp (-x + ν ^ 2 / (2 * x)) ≤ Real.exp (ν ^ 2 / 2) * Real.exp (-x) := by
    rw [add_comm (-x), Real.exp_add]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr h2) (Real.exp_pos _).le
  calc
    modSphBesselK n x ≤ (Real.pi / x) * Real.exp (-x + ν ^ 2 / (2 * x)) :=
      modSphBesselK_le n (zero_lt_one.trans_le hx)
    _ ≤ Real.pi * (Real.exp (ν ^ 2 / 2) * Real.exp (-x)) :=
      mul_le_mul h1 hexp (Real.exp_pos _).le Real.pi_pos.le
    _ = C * Real.exp (-x) := by ring

/-- Growth `i_n(x) → ∞` as `x → ∞`. -/
theorem tendsto_modSphBesselI_atTop (n : ℕ) :
    Tendsto (modSphBesselI n) atTop atTop := by
  set ν : ℝ := (n : ℝ) + 1 / 2
  set c : ℝ := Real.sqrt (Real.pi / 2) * (1 / 2 : ℝ) ^ (2 + ν) /
    (Nat.factorial 1 * Real.Gamma (1 + ν + 1))
  have hc : 0 < c := by
    have hgam : 0 < Real.Gamma (1 + ν + 1) := Real.Gamma_pos_of_pos (by positivity)
    positivity
  have hlow : ∀ᶠ x in atTop, c * x ≤ modSphBesselI n x := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    have hx_pos : 0 < x := zero_lt_one.trans_le hx
    have hnonneg : ∀ j : ℕ, 0 ≤ (x / 2) ^ (2 * (j : ℝ) + ν) /
        ((j.factorial : ℝ) * Real.Gamma ((j : ℝ) + ν + 1)) := fun j ↦ by
      have hgam : 0 < Real.Gamma ((j : ℝ) + ν + 1) := Real.Gamma_pos_of_pos (by positivity)
      positivity
    have hj1 := le_hasSum (Real.hasSum_besselI ν x) 1 (fun j _ ↦ hnonneg j)
    have hterm : (x / 2) ^ (2 * ((1 : ℕ) : ℝ) + ν) /
        (((1 : ℕ).factorial : ℝ) * Real.Gamma (((1 : ℕ) : ℝ) + ν + 1)) =
        ((1 / 2 : ℝ) ^ (2 + ν) / (Nat.factorial 1 * Real.Gamma (1 + ν + 1))) *
          x ^ (2 + ν) := by
      rw [Nat.cast_one, show 2 * (1 : ℝ) + ν = 2 + ν by ring, Nat.factorial_one, Nat.cast_one,
        show x / 2 = (1 / 2) * x by ring, Real.mul_rpow (by positivity) hx_pos.le]
      ring
    rw [hterm] at hj1
    have hrpow : x ^ (-1 / 2 : ℝ) * x ^ (2 + ν) = x ^ (n + 2) := by
      rw [← Real.rpow_add hx_pos, show (-1 / 2 : ℝ) + (2 + ν) = ((n + 2 : ℕ) : ℝ) by
        dsimp [ν]; push_cast; ring, Real.rpow_natCast]
    have hxpow : x ≤ x ^ (n + 2) := by simpa using pow_le_pow_right₀ hx (by omega : 1 ≤ n + 2)
    calc
      c * x ≤ c * x ^ (n + 2) := mul_le_mul_of_nonneg_left hxpow hc.le
      _ = Real.sqrt (Real.pi / 2) * x ^ (-1 / 2 : ℝ) *
            (((1 / 2 : ℝ) ^ (2 + ν) / (Nat.factorial 1 * Real.Gamma (1 + ν + 1))) *
              x ^ (2 + ν)) := by dsimp [c]; rw [← hrpow]; ring
      _ ≤ Real.sqrt (Real.pi / (2 * x)) * Real.besselI ν x := by
            rw [sqrt_pi_div_two_mul_eq x hx_pos]
            exact mul_le_mul_of_nonneg_left hj1 (by positivity)
      _ = modSphBesselI n x := (modSphBesselI_def n x).symm
  exact tendsto_atTop_mono' atTop hlow (tendsto_id.const_mul_atTop hc)

/-- Leading singularity of `k_n(x)` as `x → 0⁺`: `x^(n+1) k_n(x) → √(π/2) 2^(n-1/2) Γ(n+1/2)`. -/
theorem tendsto_rpow_mul_modSphBesselK_nhdsGT_zero (n : ℕ) :
    Tendsto (fun x : ℝ ↦ x ^ ((n : ℝ) + 1) * modSphBesselK n x) (𝓝[>] 0)
      (𝓝 (Real.sqrt (Real.pi / 2) *
        ((2 : ℝ) ^ ((n : ℝ) - 1 / 2) * Real.Gamma ((n : ℝ) + 1 / 2)))) := by
  have hν : (0 : ℝ) < (n : ℝ) + 1 / 2 := by positivity
  have hK := (Real.tendsto_rpow_mul_besselK_nhdsGT_zero hν).const_mul (Real.sqrt (Real.pi / 2))
  rw [show ((n : ℝ) + 1 / 2) - 1 = (n : ℝ) - 1 / 2 by ring] at hK
  refine hK.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
  rw [modSphBesselK_def, sqrt_pi_div_two_mul_eq x hx]
  have hp : x ^ ((n : ℝ) + 1) * x ^ (-1 / 2 : ℝ) = x ^ ((n : ℝ) + 1 / 2) := by
    rw [← Real.rpow_add hx]; congr 1; ring
  rw [← hp]; ring

/-- Blow-up `k_n(x) → ∞` as `x → 0⁺`. -/
theorem tendsto_modSphBesselK_nhdsGT_zero (n : ℕ) :
    Tendsto (modSphBesselK n) (𝓝[>] 0) atTop := by
  set L : ℝ := Real.sqrt (Real.pi / 2) *
    ((2 : ℝ) ^ ((n : ℝ) - 1 / 2) * Real.Gamma ((n : ℝ) + 1 / 2))
  have hL : 0 < L := by
    have hgam : 0 < Real.Gamma ((n : ℝ) + 1 / 2) := Real.Gamma_pos_of_pos (by positivity)
    positivity
  have hpow0 : Tendsto (fun x : ℝ ↦ x ^ (n + 1)) (𝓝[>] 0) (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · simpa using ((continuous_pow (n + 1)).continuousAt (x := (0 : ℝ))).tendsto.mono_left
        nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x) using pow_pos hx (n + 1)
  have hprod := (tendsto_rpow_mul_modSphBesselK_nhdsGT_zero n).pos_mul_atTop hL
    (tendsto_inv_nhdsGT_zero.comp hpow0)
  refine hprod.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
  rw [show ((n : ℝ) + 1) = ((n + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
  simp only [Function.comp_apply]
  field_simp [(pow_pos hx (n + 1)).ne']

/-- Limit of `i_n(x)` as `x → 0⁺`: `1` if `n = 0`, `0` if `n ≥ 1`. -/
theorem tendsto_modSphBesselI_nhdsGT_zero (n : ℕ) :
    Tendsto (modSphBesselI n) (𝓝[>] 0) (𝓝 (if n = 0 then 1 else 0)) := by
  set ν : ℝ := (n : ℝ) + 1 / 2
  set c : ℝ := Real.sqrt (Real.pi / 2) * (1 / 2 : ℝ) ^ ν
  have hprod := (((continuous_pow n).const_mul c).continuousAt.tendsto.mono_left
    nhdsWithin_le_nhds).mul (Real.tendsto_rpow_neg_mul_besselI_nhdsGT_zero ν)
  have hlim : c * (0 : ℝ) ^ n * (Real.Gamma (ν + 1))⁻¹ = if n = 0 then 1 else 0 := by
    rcases n with _ | m
    · simp only [↓reduceIte, pow_zero, mul_one]
      have hν0 : ν = 1 / 2 := by simp [ν]
      rw [hν0, Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
      have hsq : Real.sqrt (Real.pi / 2) * (1 / 2 : ℝ) ^ (1 / 2 : ℝ) = Real.sqrt Real.pi / 2 := by
        rw [← Real.sqrt_eq_rpow, ← Real.sqrt_mul (by positivity),
          show Real.pi / 2 * (1 / 2) = Real.pi / 4 by ring, Real.sqrt_div Real.pi_pos.le,
          show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by positivity)]
      dsimp [c]; rw [hν0, hsq]; field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne']
    · simp
  rw [hlim] at hprod
  refine hprod.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
  have hrp1 : (x / 2) ^ (-ν) = x ^ (-ν) * (2 : ℝ) ^ ν := by
    rw [show x / 2 = x * 2⁻¹ by ring, Real.mul_rpow hx.le (by positivity),
      Real.inv_rpow (by positivity), Real.rpow_neg (by positivity), Real.rpow_neg (by positivity),
      inv_inv]
  have hrp2 : (1 / 2 : ℝ) ^ ν * (2 : ℝ) ^ ν = 1 := by
    rw [← Real.mul_rpow (by positivity) (by positivity), show (1 / 2 : ℝ) * 2 = 1 by ring,
      Real.one_rpow]
  have hrp3 : x ^ n * x ^ (-ν) = x ^ (-1 / 2 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hx]; congr 1; dsimp [ν]; ring
  calc
    c * x ^ n * ((x / 2) ^ (-ν) * Real.besselI ν x)
        = Real.sqrt (Real.pi / 2) * ((1 / 2 : ℝ) ^ ν * (2 : ℝ) ^ ν) *
            (x ^ n * x ^ (-ν)) * Real.besselI ν x := by dsimp [c]; rw [hrp1]; ring
    _ = modSphBesselI n x := by
          rw [hrp2, mul_one, hrp3, ← sqrt_pi_div_two_mul_eq x hx, ← modSphBesselI_def]

/-- Boundedness of `modSphBesselI n` on `(0, 1)`. -/
theorem bdd_modSphBesselI_Ioo (n : ℕ) :
    ∃ C : ℝ, ∀ x ∈ Set.Ioo (0 : ℝ) 1, |modSphBesselI n x| ≤ C := by
  set L : ℝ := if n = 0 then 1 else 0
  have hball : ∀ᶠ x in 𝓝[>] 0, |modSphBesselI n x| ≤ |L| + 1 := by
    filter_upwards [(tendsto_modSphBesselI_nhdsGT_zero n) (Metric.ball_mem_nhds L zero_lt_one)]
      with x hx
    rw [Set.mem_preimage, Metric.mem_ball, Real.dist_eq] at hx
    linarith [abs_sub_abs_le_abs_sub (modSphBesselI n x) L]
  obtain ⟨δ, hδ_pos, hδ⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hball
  set δ' : ℝ := min (δ / 2) (1 / 2)
  have hδ'_pos : 0 < δ' := lt_min (half_pos hδ_pos) (by norm_num)
  have hδ'_lt : δ' < δ := (min_le_left _ _).trans_lt (half_lt_self hδ_pos)
  have hcont : ContinuousOn (modSphBesselI n) (Set.Icc δ' 1) :=
    ((contDiffOn_modSphBesselI n).continuousOn).mono fun x hx ↦ hδ'_pos.trans_le hx.1
  obtain ⟨C₁, hC₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  refine ⟨max (|L| + 1) C₁, fun x hx ↦ ?_⟩
  rcases lt_or_ge x δ' with hlt | hge
  · exact (hδ ⟨hx.1, hlt.trans hδ'_lt⟩).trans (le_max_left _ _)
  · exact le_trans (by simpa [Real.norm_eq_abs] using hC₁ x ⟨hge, hx.2.le⟩) (le_max_right _ _)

private lemma const_wronskian_of_ode {I : Set ℝ} (hI_open : IsOpen I) (hI_conn : IsPreconnected I)
    (n : ℕ) (lam : ℝ) {u v : ℝ → ℝ}
    (hu_diff : ContDiffOn ℝ 2 u I) (hv_diff : ContDiffOn ℝ 2 v I)
    (hu_ode : ∀ r ∈ I, r ^ 2 * deriv (deriv u) r + 2 * r * deriv u r -
      (lam ^ 2 * r ^ 2 + (n : ℝ) * ((n : ℝ) + 1)) * u r = 0)
    (hv_ode : ∀ r ∈ I, r ^ 2 * deriv (deriv v) r + 2 * r * deriv v r -
      (lam ^ 2 * r ^ 2 + (n : ℝ) * ((n : ℝ) + 1)) * v r = 0) :
    ∃ c : ℝ, ∀ r ∈ I, r ^ 2 * (u r * deriv v r - deriv u r * v r) = c := by
  let w : ℝ → ℝ := fun r ↦ r ^ 2 * (u r * deriv v r - deriv u r * v r)
  have hu1 : ContDiffOn ℝ 1 (deriv u) I := hu_diff.deriv_of_isOpen hI_open (by norm_num)
  have hv1 : ContDiffOn ℝ 1 (deriv v) I := hv_diff.deriv_of_isOpen hI_open (by norm_num)
  have hw_deriv : ∀ r ∈ I, HasDerivAt w 0 r := fun r hr ↦ by
    have hdu : HasDerivAt u (deriv u r) r :=
      ((hu_diff.contDiffAt (hI_open.mem_nhds hr)).differentiableAt (by norm_num)).hasDerivAt
    have hdv : HasDerivAt v (deriv v r) r :=
      ((hv_diff.contDiffAt (hI_open.mem_nhds hr)).differentiableAt (by norm_num)).hasDerivAt
    have hdu' : HasDerivAt (deriv u) (deriv (deriv u) r) r :=
      ((hu1.contDiffAt (hI_open.mem_nhds hr)).differentiableAt (by norm_num)).hasDerivAt
    have hdv' : HasDerivAt (deriv v) (deriv (deriv v) r) r :=
      ((hv1.contDiffAt (hI_open.mem_nhds hr)).differentiableAt (by norm_num)).hasDerivAt
    have hr2 : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * r) r := by simpa using hasDerivAt_pow 2 r
    refine (hr2.mul ((hdu.mul hdv').sub (hdu'.mul hdv))).congr_deriv ?_
    simp only [Pi.sub_apply, Pi.mul_apply]
    linear_combination u r * hv_ode r hr - v r * hu_ode r hr
  exact hI_open.exists_is_const_of_deriv_eq_zero hI_conn
    (fun r hr ↦ (hw_deriv r hr).differentiableAt.differentiableWithinAt)
    (fun r hr ↦ (hw_deriv r hr).deriv)

/-- Uniqueness of solutions to the spherical Bessel ODE on open preconnected `I ⊆ (0, ∞)`:
every `C^2` solution on `I` is a linear combination `A i_n(λ r) + B k_n(λ r)`. -/
theorem eq_linear_comb_of_sphericalBesselODE (n : ℕ) {lam : ℝ} (hlam : 0 < lam)
    {I : Set ℝ} (hI_open : IsOpen I) (hI_conn : IsPreconnected I) (hI_sub : I ⊆ Set.Ioi 0)
    {f : ℝ → ℝ} (hf_diff : ContDiffOn ℝ 2 f I)
    (hf_ode : ∀ r ∈ I, r ^ 2 * deriv (deriv f) r + 2 * r * deriv f r -
      (lam ^ 2 * r ^ 2 + (n : ℝ) * ((n : ℝ) + 1)) * f r = 0) :
    ∃ A B : ℝ, ∀ r ∈ I,
      f r = A * modSphBesselI n (lam * r) + B * modSphBesselK n (lam * r) := by
  let i : ℝ → ℝ := fun r ↦ modSphBesselI n (lam * r)
  let k : ℝ → ℝ := fun r ↦ modSphBesselK n (lam * r)
  have hmul_cd : ContDiffOn ℝ 2 (fun r : ℝ ↦ lam * r) I := contDiffOn_const.mul contDiffOn_id
  have hi_cd : ContDiffOn ℝ 2 i I :=
    ((contDiffOn_modSphBesselI n).of_le (by simp)).comp hmul_cd
      fun r hr ↦ mul_pos hlam (hI_sub hr)
  have hk_cd : ContDiffOn ℝ 2 k I :=
    ((contDiffOn_modSphBesselK n).of_le (by simp)).comp hmul_cd
      fun r hr ↦ mul_pos hlam (hI_sub hr)
  obtain ⟨c₁, hc₁⟩ := const_wronskian_of_ode hI_open hI_conn n lam hf_diff hk_cd hf_ode
    (fun r hr ↦ sq_mul_deriv_deriv_modSphBesselK n hlam (hI_sub hr))
  obtain ⟨c₂, hc₂⟩ := const_wronskian_of_ode hI_open hI_conn n lam hi_cd hf_diff
    (fun r hr ↦ sq_mul_deriv_deriv_modSphBesselI n hlam (hI_sub hr)) hf_ode
  refine ⟨-(2 * lam / Real.pi) * c₁, -(2 * lam / Real.pi) * c₂, fun r hr ↦ ?_⟩
  have hr_pos : 0 < r := hI_sub hr
  have h1 := hc₁ r hr
  have h2 := hc₂ r hr
  have hW' : r ^ 2 * (i r * deriv k r - deriv i r * k r) = -(Real.pi / (2 * lam)) := by
    change r ^ 2 * (modSphBesselI n (lam * r) * deriv (fun y ↦ modSphBesselK n (lam * y)) r -
      deriv (fun y ↦ modSphBesselI n (lam * y)) r * modSphBesselK n (lam * r)) = _
    rw [wronskian_modSphBessel_scaled n hlam hr_pos]
    field_simp [hlam.ne', hr_pos.ne']
  have hcomb : f r * (-(Real.pi / (2 * lam))) = c₁ * i r + c₂ * k r := by
    linear_combination -f r * hW' + i r * h1 + k r * h2
  calc
    f r = (-(2 * lam / Real.pi)) * (f r * (-(Real.pi / (2 * lam)))) := by
          field_simp [hlam.ne', Real.pi_ne_zero]
    _ = -(2 * lam / Real.pi) * c₁ * i r + -(2 * lam / Real.pi) * c₂ * k r := by
          rw [hcomb]; ring

end AsymptoticsAndUniqueness

/-! ### 2×2 Jump Linear Systems (`Appendix.tex:39-52`, `73-80`) -/

section JumpSystems

/-- Solution of the single-layer jump `2 × 2` linear system (`Appendix.tex:39-52`). -/
theorem solve_singleLayer_jump_system (n : ℕ) {lam a_o a_i : ℝ} (hlam : 0 < lam)
    (h1 : a_o * modSphBesselK n lam - a_i * modSphBesselI n lam = 0)
    (h2 : a_o * lam * deriv (modSphBesselK n) lam -
      a_i * lam * deriv (modSphBesselI n) lam = -1) :
    a_o = 2 * lam * modSphBesselI n lam / Real.pi ∧
      a_i = 2 * lam * modSphBesselK n lam / Real.pi := by
  have hW := wronskian_modSphBessel n hlam
  set i := modSphBesselI n lam
  set k := modSphBesselK n lam
  set i' := deriv (modSphBesselI n) lam
  set k' := deriv (modSphBesselK n) lam
  have hlamW : lam * (i * k' - i' * k) = -(Real.pi / (2 * lam)) := by
    rw [hW]; field_simp [hlam.ne']
  have ho : a_o * (-(Real.pi / (2 * lam))) = -i := by
    linear_combination i * h2 - lam * i' * h1 - a_o * hlamW
  have hi : a_i * (-(Real.pi / (2 * lam))) = -k := by
    linear_combination k * h2 - lam * k' * h1 - a_i * hlamW
  refine ⟨?_, ?_⟩ <;> field_simp [hlam.ne', Real.pi_ne_zero] at ho hi ⊢ <;> linarith

/-- Solution of the double-layer jump `2 × 2` linear system (`Appendix.tex:73-80`). -/
theorem solve_doubleLayer_jump_system (n : ℕ) {lam a_o a_i : ℝ} (hlam : 0 < lam)
    (h1 : a_o * modSphBesselK n lam - a_i * modSphBesselI n lam = 1)
    (h2 : a_o * lam * deriv (modSphBesselK n) lam -
      a_i * lam * deriv (modSphBesselI n) lam = 0) :
    a_o = 2 * lam ^ 2 * deriv (modSphBesselI n) lam / Real.pi ∧
      a_i = 2 * lam ^ 2 * deriv (modSphBesselK n) lam / Real.pi := by
  have hW := wronskian_modSphBessel n hlam
  set i := modSphBesselI n lam
  set k := modSphBesselK n lam
  set i' := deriv (modSphBesselI n) lam
  set k' := deriv (modSphBesselK n) lam
  have hlamW : lam * (i' * k - i * k') = Real.pi / (2 * lam) := by
    rw [show i' * k - i * k' = -(i * k' - i' * k) by ring, hW]; field_simp [hlam.ne']
  have ho : a_o * (Real.pi / (2 * lam)) = lam * i' := by
    linear_combination lam * i' * h1 - i * h2 - a_o * hlamW
  have hi : a_i * (Real.pi / (2 * lam)) = lam * k' := by
    linear_combination lam * k' * h1 - k * h2 - a_i * hlamW
  refine ⟨?_, ?_⟩ <;> field_simp [hlam.ne', Real.pi_ne_zero] at ho hi ⊢ <;> linarith

end JumpSystems

/-! ### Appendix C Scaling Laws (`lemma:scaling`, `Appendix.tex:128-145`) -/

section ScalingLaws

private lemma particleNormal_zero_smul {r : ℝ} (hr : r ≠ 0) (z : ℝ³) :
    particleNormal 0 r (r • z) = z := by
  rw [particleNormal_def, sub_zero, smul_smul, inv_mul_cancel₀ hr, one_smul]

private lemma particleNormal_zero_one (z : ℝ³) : particleNormal 0 1 z = z := by
  rw [particleNormal_def, sub_zero, inv_one, one_smul]

private lemma exp_norm_sub_smul (lam : ℝ) {r : ℝ} (hr : 0 < r) (x z : ℝ³) :
    x - r • z = r • (r⁻¹ • x - z) ∧ ‖x - r • z‖ = r * ‖r⁻¹ • x - z‖ ∧
      Real.exp (-lam * (r * ‖r⁻¹ • x - z‖)) = Real.exp (-(lam * r) * ‖r⁻¹ • x - z‖) := by
  have hsub : x - r • z = r • (r⁻¹ • x - z) := by
    rw [smul_sub, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  exact ⟨hsub, by rw [hsub, norm_smul, Real.norm_of_nonneg hr.le], by congr 1; ring⟩

private lemma sphereIntegral_zero_scale (r c : ℝ) (f g : ℝ³ → ℝ)
    (hfg : ∀ z : S², f (r • (z : ℝ³)) = c * g (z : ℝ³)) :
    sphereIntegral 0 r f = (r ^ 2 * c) * sphereIntegral 0 1 g := by
  rw [sphereIntegral_def, sphereIntegral_def]
  simp only [zero_add, one_smul, one_pow, smul_eq_mul, one_mul]
  have heq : (∫ z : S², f (r • (z : ℝ³)) ∂(volume : Measure ℝ³).toSphere) =
      c * ∫ z : S², g (z : ℝ³) ∂(volume : Measure ℝ³).toSphere := by
    rw [← integral_const_mul]; congr 1; ext z; exact hfg z
  rw [heq]; ring

/-- Single-layer potential scaling law on spheres of radius `r > 0` (`lemma:scaling`, item 1). -/
theorem sphereSL_scaling (lam : ℝ) {r : ℝ} (hr : 0 < r) (μ : ℝ³ → ℝ) (x : ℝ³) :
    sphereSL lam 0 r μ x = r * unitSL (lam * r) (fun z ↦ μ (r • z)) (r⁻¹ • x) := by
  rw [sphereSL_def, unitSL_def, sphereSL_def]
  have hsc := sphereIntegral_zero_scale r r⁻¹ (fun y ↦ screenedGreen lam x y * μ y)
    (fun z ↦ screenedGreen (lam * r) (r⁻¹ • x) z * μ (r • z)) fun z ↦ by
      obtain ⟨_, hnorm, hexp⟩ := exp_norm_sub_smul lam hr x (z : ℝ³)
      rw [screenedGreen_def, screenedGreen_def, hnorm, hexp]
      by_cases hd : ‖r⁻¹ • x - (z : ℝ³)‖ = 0 <;> [simp [hd]; field_simp [hr.ne', hd]]
  rw [hsc, show r ^ 2 * r⁻¹ = r by field_simp [hr.ne']]

/-- Double-layer potential scaling law on spheres of radius `r > 0` (`lemma:scaling`, item 2). -/
theorem sphereDL_scaling (lam : ℝ) {r : ℝ} (hr : 0 < r) (μ : ℝ³ → ℝ) (x : ℝ³) :
    sphereDL lam 0 r μ x = unitDL (lam * r) (fun z ↦ μ (r • z)) (r⁻¹ • x) := by
  rw [sphereDL_def, unitDL_def, sphereDL_def]
  have hsc := sphereIntegral_zero_scale r (r ^ 2)⁻¹
    (fun y ↦ screenedDLKernel lam x y (particleNormal 0 r y) * μ y)
    (fun z ↦ screenedDLKernel (lam * r) (r⁻¹ • x) z (particleNormal 0 1 z) * μ (r • z)) fun z ↦ by
      obtain ⟨hsub, hnorm, hexp⟩ := exp_norm_sub_smul lam hr x (z : ℝ³)
      rw [particleNormal_zero_smul hr.ne', particleNormal_zero_one,
        screenedDLKernel_def, screenedDLKernel_def, hnorm, hsub, hexp, real_inner_smul_right]
      by_cases hd : ‖r⁻¹ • x - (z : ℝ³)‖ = 0 <;> [simp [hd]; field_simp [hr.ne', hd]]
  rw [hsc, show r ^ 2 * (r ^ 2)⁻¹ = 1 by field_simp [hr.ne'], one_mul]

/-- Normal-derivative single-layer scaling law (`lemma:scaling`, item 3). -/
theorem sphereSL'_scaling (lam : ℝ) {r : ℝ} (hr : 0 < r) (μ : ℝ³ → ℝ) (x νx : ℝ³) :
    sphereSL' lam 0 r μ x νx =
      unitSL' (lam * r) (fun z ↦ μ (r • z)) (r⁻¹ • x) νx := by
  rw [sphereSL'_def, unitSL'_def, sphereSL'_def]
  have hsc := sphereIntegral_zero_scale r (r ^ 2)⁻¹
    (fun y ↦ screenedSL'Kernel lam x y νx * μ y)
    (fun z ↦ screenedSL'Kernel (lam * r) (r⁻¹ • x) z νx * μ (r • z)) fun z ↦ by
      obtain ⟨hsub, hnorm, hexp⟩ := exp_norm_sub_smul lam hr x (z : ℝ³)
      rw [screenedSL'Kernel_def, screenedSL'Kernel_def, hnorm, hsub, hexp, real_inner_smul_right]
      by_cases hd : ‖r⁻¹ • x - (z : ℝ³)‖ = 0 <;> [simp [hd]; field_simp [hr.ne', hd]]
  rw [hsc, show r ^ 2 * (r ^ 2)⁻¹ = 1 by field_simp [hr.ne'], one_mul]

/-- Normal-derivative double-layer scaling law (`lemma:scaling`, item 4). -/
theorem sphereDL'_scaling (lam : ℝ) {r : ℝ} (hr : 0 < r) (μ : ℝ³ → ℝ) (x νx : ℝ³) :
    sphereDL' lam 0 r μ x νx =
      r⁻¹ * unitDL' (lam * r) (fun z ↦ μ (r • z)) (r⁻¹ • x) νx := by
  rw [sphereDL'_def, unitDL'_def, sphereDL'_def]
  have hsc := sphereIntegral_zero_scale r (r ^ 3)⁻¹
    (fun y ↦ screenedDL'Kernel lam x y νx (particleNormal 0 r y) * μ y)
    (fun z ↦ screenedDL'Kernel (lam * r) (r⁻¹ • x) z νx (particleNormal 0 1 z) * μ (r • z))
    fun z ↦ by
      obtain ⟨hsub, hnorm, hexp⟩ := exp_norm_sub_smul lam hr x (z : ℝ³)
      rw [particleNormal_zero_smul hr.ne', particleNormal_zero_one,
        screenedDL'Kernel_def, screenedDL'Kernel_def, hnorm, hsub, hexp,
        real_inner_smul_right, real_inner_smul_right]
      by_cases hd : ‖r⁻¹ • x - (z : ℝ³)‖ = 0 <;> [simp [hd]; field_simp [hr.ne', hd]]
  rw [hsc, show r ^ 2 * (r ^ 3)⁻¹ = r⁻¹ by field_simp [hr.ne']]

end ScalingLaws

end Papers.arxiv_2104_14068

end
