module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shivani Sickotra, "Solitons: Kinks,
   Collisions and Breathers", arXiv:2103.12916 (v1), https://arxiv.org/abs/2103.12916. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2103_12916.Defs

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Papers.arxiv_2103_12916.Basic
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Travelling Sine–Gordon and `φ⁴` Single Kinks and Antikinks

This module formalizes the travelling single-kink and single-antikink soliton solutions of the
`(1+1)`-dimensional Sine–Gordon and `φ⁴` equations, their Pythagorean/double-angle trigonometric
identities, asymptotic boundary limits, monotonicity, topological charges, energy densities,
kinetic/gradient/potential energy decompositions, total energies, total momenta, and relativistic
energy–momentum dispersion relations from *Solitons: Kinks, Collisions and Breathers*
(`arXiv:2103.12916v1`).

## Main declarations

* `Papers.arxiv_2103_12916.sgKink`, `Papers.arxiv_2103_12916.sgAntikink`,
  `Papers.arxiv_2103_12916.sin_four_mul_arctan`,
  `Papers.arxiv_2103_12916.sgPotential_four_mul_arctan`: Sine–Gordon kink/antikink and
  Pythagorean/double-angle identities.
* `Papers.arxiv_2103_12916.isSineGordonSol_sgKink`, `Papers.arxiv_2103_12916.isKink_sgKink`,
  `Papers.arxiv_2103_12916.isAntikink_sgAntikink`,
  `Papers.arxiv_2103_12916.topologicalCharge_sgKink`,
  `Papers.arxiv_2103_12916.topologicalCharge_sgAntikink`: Sine–Gordon PDE, boundary, and
  topological charge theorems.
* `Papers.arxiv_2103_12916.energyDensity_sgKink`,
  `Papers.arxiv_2103_12916.sgKink_kinetic_energy`,
  `Papers.arxiv_2103_12916.sgKink_gradient_energy`,
  `Papers.arxiv_2103_12916.sgKink_potential_energy`,
  `Papers.arxiv_2103_12916.totalEnergy_sgKink`,
  `Papers.arxiv_2103_12916.totalMomentum_sgKink`,
  `Papers.arxiv_2103_12916.energy_sq_sub_momentum_sq_sgKink`: Sine–Gordon energy split,
  total energy `8γ`, momentum `8γv`, and relativistic invariant `E² - P² = 64`.
* `Papers.arxiv_2103_12916.phi4Kink`, `Papers.arxiv_2103_12916.phi4Antikink`,
  `Papers.arxiv_2103_12916.isPhi4Sol_phi4Kink`, `Papers.arxiv_2103_12916.isKink_phi4Kink`,
  `Papers.arxiv_2103_12916.isAntikink_phi4Antikink`,
  `Papers.arxiv_2103_12916.energyDensity_phi4Kink`,
  `Papers.arxiv_2103_12916.totalEnergy_phi4Kink`,
  `Papers.arxiv_2103_12916.totalMomentum_phi4Kink`,
  `Papers.arxiv_2103_12916.energy_sq_sub_momentum_sq_phi4Kink`: travelling `φ⁴` kink/antikink,
  energy `(4/3)γ`, momentum `(4/3)γv`, and relativistic invariant `E² - P² = 16/9`.

## Source correspondence

* `solitons_project_sickotra_arXiv.tex`, Section 4.1.1 (`\label{s:s:sgkinks}`, lines 170–258),
  Section 4.1.2 (`\label{s:s:phi}`, lines 260–310), Section 4.2.1 (`\label{s:s:sgpot}`,
  lines 354–449), and Section 4.2.2 (lines 451–495).

## Formalization notes

* Section 4.2.1, eq. \eqref{momsg} (line 406) omits the leading minus sign from
  `P = -∫ u_t u_x dx` (\eqref{mom}), printing `-8γv` instead of `+8γv` (Section 4.5,
  eq. \eqref{boostmomstatic}, line 725 gives `P = γ v M = 8 γ v`). `totalMomentum_sgKink` proves
  `8 * lorentzGamma v * v`.
-/

public section

noncomputable section

namespace Papers.arxiv_2103_12916

open Filter MeasureTheory Set
open scoped Topology

private theorem hasDerivAt_lorentz_x (v x t : ℝ) :
    HasDerivAt (fun y : ℝ ↦ lorentzGamma v * (y - v * t)) (lorentzGamma v) x := by
  simpa using ((hasDerivAt_id' x).sub_const (v * t)).const_mul (lorentzGamma v)

private theorem hasDerivAt_lorentz_t (v x t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ lorentzGamma v * (x - v * s)) (-lorentzGamma v * v) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ v * s) v t := by simpa using (hasDerivAt_id' t).const_mul v
  convert ((hasDerivAt_const t x).sub h1).const_mul (lorentzGamma v) using 1
  ring

private theorem tendsto_lorentz_atBot {v : ℝ} (hv : v ∈ Set.Ioo (-1) 1) (t : ℝ) :
    Filter.Tendsto (fun x ↦ lorentzGamma v * (x - v * t)) Filter.atBot Filter.atBot :=
  (Filter.tendsto_atBot_add_const_right Filter.atBot (-(v * t)) Filter.tendsto_id).const_mul_atBot
    (lorentzGamma_pos hv)

private theorem tendsto_lorentz_atTop {v : ℝ} (hv : v ∈ Set.Ioo (-1) 1) (t : ℝ) :
    Filter.Tendsto (fun x ↦ lorentzGamma v * (x - v * t)) Filter.atTop Filter.atTop :=
  (Filter.tendsto_atTop_add_const_right Filter.atTop (-(v * t)) Filter.tendsto_id).const_mul_atTop
    (lorentzGamma_pos hv)

private theorem integrable_lorentz {f : ℝ → ℝ} (hf : Integrable f) {v : ℝ}
    (hv : v ∈ Set.Ioo (-1) 1) (t : ℝ) :
    Integrable (fun x : ℝ ↦ f (lorentzGamma v * (x - v * t))) := by
  have heq : (fun x : ℝ ↦ f (lorentzGamma v * (x - v * t))) =
      fun x : ℝ ↦ f (lorentzGamma v * x + (-lorentzGamma v * (v * t))) := by ext x; ring_nf
  rw [heq]
  exact (integrable_comp_affine_iff (lorentzGamma_ne_zero hv) (-lorentzGamma v * (v * t))).mpr hf

private theorem integral_lorentz (f : ℝ → ℝ) {v : ℝ} (hv : v ∈ Set.Ioo (-1) 1) (t : ℝ) :
    (∫ x : ℝ, f (lorentzGamma v * (x - v * t))) = (lorentzGamma v)⁻¹ * ∫ y : ℝ, f y := by
  have heq : (fun x : ℝ ↦ f (lorentzGamma v * (x - v * t))) =
      fun x : ℝ ↦ f (lorentzGamma v * x + (-lorentzGamma v * (v * t))) := by ext x; ring_nf
  rw [heq, integral_comp_affine f, abs_of_pos (lorentzGamma_pos hv)]

/-! ### Sine–Gordon Kink and Antikink Definitions and Trigonometric Identities -/

section SineGordonKink

/-- The travelling Sine–Gordon kink `u(x, t) = 4 arctan(exp(γ(x - v t)))`. -/
def sgKink (v x t : ℝ) : ℝ :=
  4 * Real.arctan (Real.exp (lorentzGamma v * (x - v * t)))

theorem sgKink_def (v x t : ℝ) :
    sgKink v x t = 4 * Real.arctan (Real.exp (lorentzGamma v * (x - v * t))) := (rfl)

@[simp]
theorem sgKink_apply (v x t : ℝ) :
    sgKink v x t = 4 * Real.arctan (Real.exp (lorentzGamma v * (x - v * t))) := (rfl)

/-- The travelling Sine–Gordon antikink `u_K̄(x, t) = u_K(-x, t)` via spatial reflection. -/
def sgAntikink (v x t : ℝ) : ℝ :=
  reflectX (sgKink v) x t

theorem sgAntikink_def (v x t : ℝ) : sgAntikink v x t = reflectX (sgKink v) x t := (rfl)

@[simp]
theorem sgAntikink_apply (v x t : ℝ) : sgAntikink v x t = reflectX (sgKink v) x t := (rfl)

/-- Right-angled triangle and double-angle identity for `sin(4 arctan z)`. -/
theorem sin_four_mul_arctan (z : ℝ) :
    Real.sin (4 * Real.arctan z) = (4 * z - 4 * z ^ 3) / (z ^ 2 + 1) ^ 2 := by
  set y := Real.arctan z
  have h4 : Real.sin (4 * y) = 8 * (Real.sin y * Real.cos y) * Real.cos y ^ 2 -
      4 * (Real.sin y * Real.cos y) := by
    calc Real.sin (4 * y)
        = 2 * Real.sin (2 * y) * Real.cos (2 * y) := by
            rw [show 4 * y = 2 * (2 * y) by ring, Real.sin_two_mul]
      _ = 8 * (Real.sin y * Real.cos y) * Real.cos y ^ 2 - 4 * (Real.sin y * Real.cos y) := by
            rw [Real.sin_two_mul y, Real.cos_two_mul y]; ring
  have hpos : 0 < 1 + z ^ 2 := by positivity
  have hsc : Real.sin y * Real.cos y = z / (1 + z ^ 2) := by
    rw [Real.sin_arctan, Real.cos_arctan, div_mul_div_comm, mul_one, Real.mul_self_sqrt hpos.le]
  rw [h4, hsc, Real.cos_sq_arctan]
  have hden : 1 + z ^ 2 ≠ 0 := hpos.ne'
  have hden' : z ^ 2 + 1 ≠ 0 := by linarith
  field_simp; ring

/-- Right-angled triangle and double-angle identity for `V(4 arctan z) = 1 - cos(4 arctan z)`. -/
theorem sgPotential_four_mul_arctan (z : ℝ) :
    sgPotential (4 * Real.arctan z) = 8 * z ^ 2 / (z ^ 2 + 1) ^ 2 := by
  rw [sgPotential_apply]
  set y := Real.arctan z
  have hcos4 : 1 - Real.cos (4 * y) = 2 * Real.sin (2 * y) ^ 2 := by
    have h1 := Real.cos_two_mul (2 * y)
    have h2 := Real.sin_sq_add_cos_sq (2 * y)
    rw [show 4 * y = 2 * (2 * y) by ring, h1]; linarith
  have hpos : 0 < 1 + z ^ 2 := by positivity
  have hsin2 : Real.sin (2 * y) = 2 * z / (1 + z ^ 2) := by
    rw [Real.sin_two_mul, Real.sin_arctan, Real.cos_arctan]
    calc 2 * (z / Real.sqrt (1 + z ^ 2)) * (1 / Real.sqrt (1 + z ^ 2))
        = 2 * z / (Real.sqrt (1 + z ^ 2) * Real.sqrt (1 + z ^ 2)) := by ring
      _ = 2 * z / (1 + z ^ 2) := by rw [Real.mul_self_sqrt hpos.le]
  rw [hcos4, hsin2]
  have hden : 1 + z ^ 2 ≠ 0 := hpos.ne'
  have hden' : z ^ 2 + 1 ≠ 0 := by linarith
  field_simp; ring

private theorem two_div_exp_add_exp_neg (ξ : ℝ) :
    2 * Real.exp ξ / (1 + Real.exp ξ ^ 2) = (Real.cosh ξ)⁻¹ := by
  rw [Real.cosh_eq, inv_div, div_eq_div_iff (by positivity) (by positivity)]
  have hexp : Real.exp ξ * Real.exp (-ξ) = 1 := by rw [← Real.exp_add]; simp
  linear_combination 2 * hexp

/-- First spatial partial derivative of the Sine–Gordon kink:
`u_x(x, t) = 2 γ (cosh(γ(x - v t)))⁻¹`. -/
theorem hasDerivAt_sgKink_x (v x t : ℝ) :
    HasDerivAt (fun y ↦ sgKink v y t)
      (2 * lorentzGamma v * (Real.cosh (lorentzGamma v * (x - v * t)))⁻¹) x := by
  let γ := lorentzGamma v
  let ξ := γ * (x - v * t)
  have hatan := (hasDerivAt_lorentz_x v x t).exp.arctan.const_mul 4
  have hfn : (fun y ↦ 4 * Real.arctan (Real.exp (γ * (y - v * t)))) = fun y ↦ sgKink v y t :=
    funext fun y ↦ (sgKink_def v y t).symm
  rw [hfn] at hatan
  convert hatan using 1
  rw [← two_div_exp_add_exp_neg ξ]; ring

/-- First temporal partial derivative of the Sine–Gordon kink:
`u_t(x, t) = -2 γ v (cosh(γ(x - v t)))⁻¹`. -/
theorem hasDerivAt_sgKink_t (v x t : ℝ) :
    HasDerivAt (fun s ↦ sgKink v x s)
      (-2 * lorentzGamma v * v * (Real.cosh (lorentzGamma v * (x - v * t)))⁻¹) t := by
  let γ := lorentzGamma v
  let ξ := γ * (x - v * t)
  have hatan := (hasDerivAt_lorentz_t v x t).exp.arctan.const_mul 4
  have hfn : (fun s ↦ 4 * Real.arctan (Real.exp (γ * (x - v * s)))) = fun s ↦ sgKink v x s :=
    funext fun s ↦ (sgKink_def v x s).symm
  rw [hfn] at hatan
  convert hatan using 1
  rw [← two_div_exp_add_exp_neg ξ]; ring

/-- Second spatial partial derivative of the Sine–Gordon kink:
`u_xx(x, t) = -2 γ² tanh(γ(x - v t)) (cosh(γ(x - v t)))⁻¹`. -/
theorem hasDerivAt_sgKink_xx (v x t : ℝ) :
    HasDerivAt (fun y ↦ deriv (fun z ↦ sgKink v z t) y)
      (-2 * lorentzGamma v ^ 2 * Real.tanh (lorentzGamma v * (x - v * t)) *
        (Real.cosh (lorentzGamma v * (x - v * t)))⁻¹) x := by
  let γ := lorentzGamma v
  let ξ := γ * (x - v * t)
  have hderiv_eq : (fun y ↦ deriv (fun z ↦ sgKink v z t) y) =
      fun y ↦ 2 * γ * (Real.cosh (γ * (y - v * t)))⁻¹ :=
    funext fun y ↦ (hasDerivAt_sgKink_x v y t).deriv
  rw [hderiv_eq]
  have hsech : HasDerivAt (fun y ↦ (Real.cosh (γ * (y - v * t)))⁻¹)
      (-Real.tanh ξ * (Real.cosh ξ)⁻¹ * γ) x := by
    simpa [Function.comp_def] using
      (Real.hasDerivAt_inv_cosh ξ).comp x (hasDerivAt_lorentz_x v x t)
  convert hsech.const_mul (2 * γ) using 1; ring

/-- Second temporal partial derivative of the Sine–Gordon kink:
`u_tt(x, t) = -2 γ² v² tanh(γ(x - v t)) (cosh(γ(x - v t)))⁻¹`. -/
theorem hasDerivAt_sgKink_tt (v x t : ℝ) :
    HasDerivAt (fun s ↦ deriv (fun r ↦ sgKink v x r) s)
      (-2 * lorentzGamma v ^ 2 * v ^ 2 * Real.tanh (lorentzGamma v * (x - v * t)) *
        (Real.cosh (lorentzGamma v * (x - v * t)))⁻¹) t := by
  let γ := lorentzGamma v
  let ξ := γ * (x - v * t)
  have hderiv_eq : (fun s ↦ deriv (fun r ↦ sgKink v x r) s) =
      fun s ↦ -2 * γ * v * (Real.cosh (γ * (x - v * s)))⁻¹ :=
    funext fun s ↦ (hasDerivAt_sgKink_t v x s).deriv
  rw [hderiv_eq]
  have hsech : HasDerivAt (fun s ↦ (Real.cosh (γ * (x - v * s)))⁻¹)
      (-Real.tanh ξ * (Real.cosh ξ)⁻¹ * (-γ * v)) t := by
    simpa [Function.comp_def] using
      (Real.hasDerivAt_inv_cosh ξ).comp t (hasDerivAt_lorentz_t v x t)
  convert hsech.const_mul (-2 * γ * v) using 1; ring

private theorem sin_sgKink_eq (v x t : ℝ) :
    Real.sin (sgKink v x t) =
      -2 * Real.tanh (lorentzGamma v * (x - v * t)) *
        (Real.cosh (lorentzGamma v * (x - v * t)))⁻¹ := by
  let ξ := lorentzGamma v * (x - v * t)
  rw [sgKink_apply, sin_four_mul_arctan, Real.tanh_eq_sinh_div_cosh]
  have hsech := two_div_exp_add_exp_neg ξ
  have htanh : (1 - Real.exp ξ ^ 2) / (1 + Real.exp ξ ^ 2) = -Real.sinh ξ / Real.cosh ξ := by
    rw [Real.sinh_eq, Real.cosh_eq]
    have hexp : Real.exp ξ * Real.exp (-ξ) = 1 := by rw [← Real.exp_add]; simp
    have h1 : 1 + Real.exp ξ ^ 2 ≠ 0 := by positivity
    have h2 : Real.exp ξ + Real.exp (-ξ) ≠ 0 := by positivity
    field_simp
    linear_combination -2 * Real.exp ξ * hexp
  have hden1 : Real.exp ξ ^ 2 + 1 ≠ 0 := by positivity
  have hden2 : 1 + Real.exp ξ ^ 2 ≠ 0 := by positivity
  calc (4 * Real.exp ξ - 4 * Real.exp ξ ^ 3) / (Real.exp ξ ^ 2 + 1) ^ 2
      = 2 * ((1 - Real.exp ξ ^ 2) / (1 + Real.exp ξ ^ 2)) *
          (2 * Real.exp ξ / (1 + Real.exp ξ ^ 2)) := by field_simp; ring
    _ = -2 * (Real.sinh ξ / Real.cosh ξ) * (Real.cosh ξ)⁻¹ := by rw [htanh, hsech]; ring

/-- **Sine–Gordon kink PDE theorem**: for `v ∈ (-1, 1)`, `sgKink v` is a global classical solution
of the Sine–Gordon equation `u_tt - u_xx + sin u = 0`. -/
theorem isSineGordonSol_sgKink {v : ℝ} (hv : v ∈ Set.Ioo (-1) 1) :
    IsSineGordonSol (sgKink v) := by
  rw [isSineGordonSol_def, isKleinGordonSol_def]
  refine isKleinGordonSolOn_of_hasDerivAt
    (fun x t _ ↦ hasDerivAt_sgKink_x v x t) (fun x t _ ↦ hasDerivAt_sgKink_xx v x t)
    (fun x t _ ↦ hasDerivAt_sgKink_t v x t) (fun x t _ ↦ hasDerivAt_sgKink_tt v x t)
    (fun x t _ ↦ hasDerivAt_sgPotential (sgKink v x t)) (fun x t _ ↦ ?_)
  rw [sin_sgKink_eq]
  linear_combination
    2 * Real.tanh (lorentzGamma v * (x - v * t)) *
      (Real.cosh (lorentzGamma v * (x - v * t)))⁻¹ * lorentzGamma_sq_mul hv

/-- Left asymptotic limit `lim_{x → -∞} sgKink v x t = 0` for `v ∈ (-1, 1)`. -/
theorem tendsto_sgKink_atBot {v : ℝ} (hv : v ∈ Set.Ioo (-1) 1) (t : ℝ) :
    Filter.Tendsto (fun x ↦ sgKink v x t) Filter.atBot (nhds 0) := by
  have hexp := Real.tendsto_exp_atBot.comp (tendsto_lorentz_atBot hv t)
  simpa [sgKink_apply] using (Real.continuousAt_arctan.tendsto.comp hexp).const_mul 4

/-- Right asymptotic limit `lim_{x → +∞} sgKink v x t = 2π` for `v ∈ (-1, 1)`. -/
theorem tendsto_sgKink_atTop {v : ℝ} (hv : v ∈ Set.Ioo (-1) 1) (t : ℝ) :
    Filter.Tendsto (fun x ↦ sgKink v x t) Filter.atTop (nhds (2 * Real.pi)) := by
  have hexp := Real.tendsto_exp_atTop.comp (tendsto_lorentz_atTop hv t)
  have hatan := ((Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp hexp).const_mul 4
  rw [show 4 * (Real.pi / 2) = 2 * Real.pi by ring] at hatan
  simpa [sgKink_apply] using hatan

/-- Kink asymptotic boundary condition for `sgKink v` between `0` and `2π`. -/
theorem isKinkBoundary_sgKink {v : ℝ} (hv : v ∈ Set.Ioo (-1) 1) :
    IsKinkBoundary (sgKink v) 0 (2 * Real.pi) :=
  (isKinkBoundary_iff _ _ _).mpr fun t ↦ ⟨tendsto_sgKink_atBot hv t, tendsto_sgKink_atTop hv t⟩

/-- **Sine–Gordon kink theorem**: for `v ∈ (-1, 1)`, `sgKink v` is a kink solution of the
Sine–Gordon equation between the neighbouring vacua `0` and `2π`. -/
theorem isKink_sgKink {v : ℝ} (hv : v ∈ Set.Ioo (-1) 1) :
    IsKink sgPotential (sgKink v) 0 (2 * Real.pi) := by
  rw [isKink_iff, ← isSineGordonSol_def]
  exact ⟨areNeighbouringVacua_sgPotential, isSineGordonSol_sgKink hv, isKinkBoundary_sgKink hv⟩

/-- **Sine–Gordon antikink theorem**: for `v ∈ (-1, 1)`, `sgAntikink v` is an antikink solution of
the Sine–Gordon equation between the neighbouring vacua `0` and `2π`. -/
theorem isAntikink_sgAntikink {v : ℝ} (hv : v ∈ Set.Ioo (-1) 1) :
    IsAntikink sgPotential (sgAntikink v) 0 (2 * Real.pi) := by
  rw [show sgAntikink v = reflectX (sgKink v) from funext₂ (sgAntikink_def v)]
  exact (isKink_sgKink hv).reflectX

/-- Spatial profile of the Sine–Gordon kink is strictly increasing in `x` for `v ∈ (-1, 1)`. -/
theorem strictMono_sgKink_x {v : ℝ} (hv : v ∈ Set.Ioo (-1) 1) (t : ℝ) :
    StrictMono (fun x ↦ sgKink v x t) := fun _ _ hx ↦ by
  simp only [sgKink_apply]
  exact mul_lt_mul_of_pos_left (Real.arctan_strictMono (Real.exp_strictMono
    (mul_lt_mul_of_pos_left (sub_lt_sub_right hx (v * t)) (lorentzGamma_pos hv)))) (by norm_num)

/-- At the moving centre `x = v t`, the Sine–Gordon kink takes the midpoint value `π`. -/
theorem sgKink_center (v t : ℝ) : sgKink v (v * t) t = Real.pi := by
  simp only [sgKink_apply, sub_self, mul_zero, Real.exp_zero, Real.arctan_one]; ring

/-- Topological charge of the Sine–Gordon kink is `+1`. -/
theorem topologicalCharge_sgKink {v : ℝ} (hv : v ∈ Set.Ioo (-1) 1) (t : ℝ) :
    topologicalCharge (sgKink v) t = 1 := by
  have hdiff : ∀ x, DifferentiableAt ℝ (fun y ↦ sgKink v y t) x :=
    fun x ↦ (hasDerivAt_sgKink_x v x t).differentiableAt
  have hderiv_eq : (fun x ↦ deriv (fun y ↦ sgKink v y t) x) =
      fun x ↦ 2 * lorentzGamma v * (Real.cosh (lorentzGamma v * (x - v * t)))⁻¹ :=
    funext fun x ↦ (hasDerivAt_sgKink_x v x t).deriv
  have hint : Integrable (fun x ↦ deriv (fun y ↦ sgKink v y t) x) := by
    rw [hderiv_eq]
    exact (integrable_lorentz integrable_inv_cosh hv t).const_mul (2 * lorentzGamma v)
  rw [topologicalCharge_eq_of_tendsto hdiff hint
    (tendsto_sgKink_atBot hv t) (tendsto_sgKink_atTop hv t)]
  have hpi : 2 * Real.pi ≠ 0 := by positivity
  field_simp; ring

/-- Topological charge of the Sine–Gordon antikink is `-1`. -/
theorem topologicalCharge_sgAntikink {v : ℝ} (hv : v ∈ Set.Ioo (-1) 1) (t : ℝ) :
    topologicalCharge (sgAntikink v) t = -1 := by
  have hderiv : ∀ x, HasDerivAt (fun y ↦ sgAntikink v y t)
      (-2 * lorentzGamma v * (Real.cosh (lorentzGamma v * (-x - v * t)))⁻¹) x := fun x ↦ by
    have hfn : (fun y ↦ sgAntikink v y t) = fun y ↦ sgKink v (-y) t := by ext y; simp
    rw [hfn]
    have hcomp : HasDerivAt (fun y ↦ sgKink v (-y) t)
        (2 * lorentzGamma v * (Real.cosh (lorentzGamma v * (-x - v * t)))⁻¹ * (-1)) x := by
      simpa [Function.comp_def] using (hasDerivAt_sgKink_x v (-x) t).comp x (hasDerivAt_neg x)
    convert hcomp using 1; ring
  have hderiv_eq : (fun x ↦ deriv (fun y ↦ sgAntikink v y t) x) =
      fun x ↦ -2 * lorentzGamma v *
        (Real.cosh ((-lorentzGamma v) * x + (-lorentzGamma v * (v * t))))⁻¹ := by
    ext x; rw [(hderiv x).deriv]; ring_nf
  have hint : Integrable (fun x ↦ deriv (fun y ↦ sgAntikink v y t) x) := by
    rw [hderiv_eq]
    exact ((integrable_comp_affine_iff (neg_ne_zero.mpr (lorentzGamma_ne_zero hv))
      (-lorentzGamma v * (v * t))).mpr integrable_inv_cosh).const_mul (-2 * lorentzGamma v)
  have hanti := (isAntikinkBoundary_iff _ _ _).mp
    ((isAntikink_iff _ _ _ _).mp (isAntikink_sgAntikink hv)).2.2 t
  rw [topologicalCharge_eq_of_tendsto (fun x ↦ (hderiv x).differentiableAt) hint hanti.1 hanti.2]
  have hpi : 2 * Real.pi ≠ 0 := by positivity
  field_simp; ring

end SineGordonKink

/-! ### Energy and Momentum of the Sine–Gordon Kink -/

section SineGordonEnergyMomentum

private theorem sgPotential_sgKink_eq (v x t : ℝ) :
    sgPotential (sgKink v x t) =
      2 * (Real.cosh (lorentzGamma v * (x - v * t)))⁻¹ ^ 2 := by
  let ξ := lorentzGamma v * (x - v * t)
  rw [sgKink_apply, sgPotential_four_mul_arctan]
  have hden1 : Real.exp ξ ^ 2 + 1 ≠ 0 := by positivity
  have hden2 : 1 + Real.exp ξ ^ 2 ≠ 0 := by positivity
  calc 8 * Real.exp ξ ^ 2 / (Real.exp ξ ^ 2 + 1) ^ 2
      = 2 * (2 * Real.exp ξ / (1 + Real.exp ξ ^ 2)) ^ 2 := by field_simp; ring
    _ = 2 * (Real.cosh ξ)⁻¹ ^ 2 := by rw [two_div_exp_add_exp_neg ξ]

/-- Localised energy density profile of the Sine–Gordon kink:
`ℰ(x, t) = 4 γ² sech²(γ(x - v t))` for `v ∈ (-1, 1)`. -/
theorem energyDensity_sgKink {v : ℝ} (hv : v ∈ Set.Ioo (-1) 1) (x t : ℝ) :
    energyDensity sgPotential (sgKink v) x t =
      4 * lorentzGamma v ^ 2 * (Real.cosh (lorentzGamma v * (x - v * t)))⁻¹ ^ 2 := by
  rw [energyDensity_apply, (hasDerivAt_sgKink_t v x t).deriv, (hasDerivAt_sgKink_x v x t).deriv,
    sgPotential_sgKink_eq]
  linear_combination
    -2 * (Real.cosh (lorentzGamma v * (x - v * t)))⁻¹ ^ 2 * lorentzGamma_sq_mul hv

private theorem integral_inv_cosh_sq_lorentz {v : ℝ} (hv : v ∈ Set.Ioo (-1) 1) (t : ℝ) :
    (∫ x : ℝ, (Real.cosh (lorentzGamma v * (x - v * t)))⁻¹ ^ 2) = 2 * (lorentzGamma v)⁻¹ := by
  rw [integral_lorentz (fun y : ℝ ↦ (Real.cosh y)⁻¹ ^ 2) hv t, integral_inv_cosh_sq, mul_comm]

/-- Integrability of the Sine–Gordon kink energy density at every time `t`. -/
theorem integrable_energyDensity_sgKink {v : ℝ} (hv : v ∈ Set.Ioo (-1) 1) (t : ℝ) :
    Integrable (fun x ↦ energyDensity sgPotential (sgKink v) x t) := by
  rw [show (fun x ↦ energyDensity sgPotential (sgKink v) x t) =
      fun x ↦ 4 * lorentzGamma v ^ 2 * (Real.cosh (lorentzGamma v * (x - v * t)))⁻¹ ^ 2 from
    funext fun x ↦ energyDensity_sgKink hv x t]
  exact (integrable_lorentz integrable_inv_cosh_sq hv t).const_mul (4 * lorentzGamma v ^ 2)

/-- Integrability of the Sine–Gordon kink momentum density at every time `t`. -/
theorem integrable_momentumDensity_sgKink {v : ℝ} (hv : v ∈ Set.Ioo (-1) 1) (t : ℝ) :
    Integrable (fun x ↦ momentumDensity (sgKink v) x t) := by
  have heq : (fun x ↦ momentumDensity (sgKink v) x t) =
      fun x ↦ 4 * lorentzGamma v ^ 2 * v * (Real.cosh (lorentzGamma v * (x - v * t)))⁻¹ ^ 2 := by
    ext x
    rw [momentumDensity_apply, (hasDerivAt_sgKink_t v x t).deriv,
      (hasDerivAt_sgKink_x v x t).deriv]; ring
  rw [heq]
  exact (integrable_lorentz integrable_inv_cosh_sq hv t).const_mul (4 * lorentzGamma v ^ 2 * v)

/-- Kinetic energy component `E₁ = ∫ (1/2) u_t² dx = 4 γ v²` of the Sine–Gordon kink. -/
theorem sgKink_kinetic_energy {v : ℝ} (hv : v ∈ Set.Ioo (-1) 1) (t : ℝ) :
    (∫ x : ℝ, (1 / 2 : ℝ) * (deriv (fun s ↦ sgKink v x s) t) ^ 2) =
      4 * lorentzGamma v * v ^ 2 := by
  have heq : (fun x : ℝ ↦ (1 / 2 : ℝ) * (deriv (fun s ↦ sgKink v x s) t) ^ 2) =
      fun x : ℝ ↦ 2 * lorentzGamma v ^ 2 * v ^ 2 *
        (Real.cosh (lorentzGamma v * (x - v * t)))⁻¹ ^ 2 := by
    ext x; rw [(hasDerivAt_sgKink_t v x t).deriv]; ring
  rw [heq, MeasureTheory.integral_const_mul, integral_inv_cosh_sq_lorentz hv t]
  have hne := lorentzGamma_ne_zero hv
  field_simp; ring

/-- Gradient (elastic) energy component `E₂ = ∫ (1/2) u_x² dx = 4 γ` of the Sine–Gordon kink. -/
theorem sgKink_gradient_energy {v : ℝ} (hv : v ∈ Set.Ioo (-1) 1) (t : ℝ) :
    (∫ x : ℝ, (1 / 2 : ℝ) * (deriv (fun y ↦ sgKink v y t) x) ^ 2) = 4 * lorentzGamma v := by
  have heq : (fun x : ℝ ↦ (1 / 2 : ℝ) * (deriv (fun y ↦ sgKink v y t) x) ^ 2) =
      fun x : ℝ ↦ 2 * lorentzGamma v ^ 2 *
        (Real.cosh (lorentzGamma v * (x - v * t)))⁻¹ ^ 2 := by
    ext x; rw [(hasDerivAt_sgKink_x v x t).deriv]; ring
  rw [heq, MeasureTheory.integral_const_mul, integral_inv_cosh_sq_lorentz hv t]
  have hne := lorentzGamma_ne_zero hv
  field_simp; ring

/-- Potential energy component `E₃ = ∫ V(u) dx = 4 / γ` of the Sine–Gordon kink. -/
theorem sgKink_potential_energy {v : ℝ} (hv : v ∈ Set.Ioo (-1) 1) (t : ℝ) :
    (∫ x : ℝ, sgPotential (sgKink v x t)) = 4 / lorentzGamma v := by
  rw [show (fun x : ℝ ↦ sgPotential (sgKink v x t)) =
      fun x : ℝ ↦ 2 * (Real.cosh (lorentzGamma v * (x - v * t)))⁻¹ ^ 2 from
    funext fun x ↦ sgPotential_sgKink_eq v x t,
    MeasureTheory.integral_const_mul, integral_inv_cosh_sq_lorentz hv t]
  ring

/-- **Total energy of the Sine–Gordon kink**: `E_sg = 8 γ` for all `v ∈ (-1, 1)` and `t ∈ ℝ`,
matching the sum `E₁ + E₂ + E₃ = 4γv² + 4γ + 4/γ = 8γ`. -/
theorem totalEnergy_sgKink {v : ℝ} (hv : v ∈ Set.Ioo (-1) 1) (t : ℝ) :
    totalEnergy sgPotential (sgKink v) t = 8 * lorentzGamma v := by
  rw [totalEnergy_def, show (fun x : ℝ ↦ energyDensity sgPotential (sgKink v) x t) =
      fun x : ℝ ↦ 4 * lorentzGamma v ^ 2 *
        (Real.cosh (lorentzGamma v * (x - v * t)))⁻¹ ^ 2 from
    funext fun x ↦ energyDensity_sgKink hv x t,
    MeasureTheory.integral_const_mul, integral_inv_cosh_sq_lorentz hv t]
  have hne := lorentzGamma_ne_zero hv
  field_simp; ring

/-- **Total momentum of the Sine–Gordon kink**: `P_sg = 8 γ v` for all `v ∈ (-1, 1)` and
`t ∈ ℝ`. -/
theorem totalMomentum_sgKink {v : ℝ} (hv : v ∈ Set.Ioo (-1) 1) (t : ℝ) :
    totalMomentum (sgKink v) t = 8 * lorentzGamma v * v := by
  rw [totalMomentum_def]
  have heq : (fun x : ℝ ↦ momentumDensity (sgKink v) x t) =
      fun x : ℝ ↦ 4 * lorentzGamma v ^ 2 * v *
        (Real.cosh (lorentzGamma v * (x - v * t)))⁻¹ ^ 2 := by
    ext x
    rw [momentumDensity_apply, (hasDerivAt_sgKink_t v x t).deriv,
      (hasDerivAt_sgKink_x v x t).deriv]; ring
  rw [heq, MeasureTheory.integral_const_mul, integral_inv_cosh_sq_lorentz hv t]
  have hne := lorentzGamma_ne_zero hv
  field_simp; ring

/-- **Relativistic energy–momentum relation for the Sine–Gordon kink**: `E_sg² - P_sg² = 64`
(rest mass `m₀ = 8`), independent of the velocity `v ∈ (-1, 1)`. -/
theorem energy_sq_sub_momentum_sq_sgKink {v : ℝ} (hv : v ∈ Set.Ioo (-1) 1) (t : ℝ) :
    totalEnergy sgPotential (sgKink v) t ^ 2 - totalMomentum (sgKink v) t ^ 2 = 64 := by
  rw [totalEnergy_sgKink hv t, totalMomentum_sgKink hv t]
  linear_combination 64 * lorentzGamma_sq_mul hv

end SineGordonEnergyMomentum

/-! ### Travelling `φ⁴` Kink and Antikink, Energy, Momentum, and Dispersion -/

section Phi4Kink

/-- The travelling `φ⁴` kink solution `u(x, t) = tanh(γ(x - v t))`. -/
def phi4Kink (v x t : ℝ) : ℝ :=
  Real.tanh (lorentzGamma v * (x - v * t))

theorem phi4Kink_def (v x t : ℝ) :
    phi4Kink v x t = Real.tanh (lorentzGamma v * (x - v * t)) := (rfl)

@[simp]
theorem phi4Kink_apply (v x t : ℝ) :
    phi4Kink v x t = Real.tanh (lorentzGamma v * (x - v * t)) := (rfl)

/-- The travelling `φ⁴` antikink `u_K̄(x, t) = u_K(-x, t)` via spatial reflection. -/
def phi4Antikink (v x t : ℝ) : ℝ :=
  reflectX (phi4Kink v) x t

theorem phi4Antikink_def (v x t : ℝ) : phi4Antikink v x t = reflectX (phi4Kink v) x t := (rfl)

@[simp]
theorem phi4Antikink_apply (v x t : ℝ) : phi4Antikink v x t = reflectX (phi4Kink v) x t := (rfl)

/-- First spatial partial derivative of the `φ⁴` kink:
`u_x(x, t) = γ (cosh(γ(x - v t)))⁻²`. -/
theorem hasDerivAt_phi4Kink_x (v x t : ℝ) :
    HasDerivAt (fun y ↦ phi4Kink v y t)
      (lorentzGamma v * (Real.cosh (lorentzGamma v * (x - v * t)))⁻¹ ^ 2) x := by
  let γ := lorentzGamma v
  let ξ := γ * (x - v * t)
  have htanh : HasDerivAt (fun y ↦ Real.tanh (γ * (y - v * t))) (1 / Real.cosh ξ ^ 2 * γ) x := by
    simpa [Function.comp_def] using (Real.hasDerivAt_tanh ξ).comp x (hasDerivAt_lorentz_x v x t)
  rw [show (fun y ↦ Real.tanh (γ * (y - v * t))) = fun y ↦ phi4Kink v y t from
    funext fun y ↦ (phi4Kink_def v y t).symm] at htanh
  convert htanh using 1; ring

/-- First temporal partial derivative of the `φ⁴` kink:
`u_t(x, t) = -γ v (cosh(γ(x - v t)))⁻²`. -/
theorem hasDerivAt_phi4Kink_t (v x t : ℝ) :
    HasDerivAt (fun s ↦ phi4Kink v x s)
      (-lorentzGamma v * v * (Real.cosh (lorentzGamma v * (x - v * t)))⁻¹ ^ 2) t := by
  let γ := lorentzGamma v
  let ξ := γ * (x - v * t)
  have htanh : HasDerivAt (fun s ↦ Real.tanh (γ * (x - v * s)))
      (1 / Real.cosh ξ ^ 2 * (-γ * v)) t := by
    simpa [Function.comp_def] using (Real.hasDerivAt_tanh ξ).comp t (hasDerivAt_lorentz_t v x t)
  rw [show (fun s ↦ Real.tanh (γ * (x - v * s))) = fun s ↦ phi4Kink v x s from
    funext fun s ↦ (phi4Kink_def v x s).symm] at htanh
  convert htanh using 1; ring

/-- Second spatial partial derivative of the `φ⁴` kink:
`u_xx(x, t) = -2 γ² tanh(γ(x - v t)) (cosh(γ(x - v t)))⁻²`. -/
theorem hasDerivAt_phi4Kink_xx (v x t : ℝ) :
    HasDerivAt (fun y ↦ deriv (fun z ↦ phi4Kink v z t) y)
      (-2 * lorentzGamma v ^ 2 * Real.tanh (lorentzGamma v * (x - v * t)) *
        (Real.cosh (lorentzGamma v * (x - v * t)))⁻¹ ^ 2) x := by
  let γ := lorentzGamma v
  let ξ := γ * (x - v * t)
  rw [show (fun y ↦ deriv (fun z ↦ phi4Kink v z t) y) =
      fun y ↦ γ * (Real.cosh (γ * (y - v * t)))⁻¹ ^ 2 from
    funext fun y ↦ (hasDerivAt_phi4Kink_x v y t).deriv]
  have hsech1 : HasDerivAt (fun y ↦ (Real.cosh (γ * (y - v * t)))⁻¹)
      (-Real.tanh ξ * (Real.cosh ξ)⁻¹ * γ) x := by
    simpa [Function.comp_def] using
      (Real.hasDerivAt_inv_cosh ξ).comp x (hasDerivAt_lorentz_x v x t)
  convert (hsech1.pow 2).const_mul γ using 1; push_cast; ring

/-- Second temporal partial derivative of the `φ⁴` kink:
`u_tt(x, t) = -2 γ² v² tanh(γ(x - v t)) (cosh(γ(x - v t)))⁻²`. -/
theorem hasDerivAt_phi4Kink_tt (v x t : ℝ) :
    HasDerivAt (fun s ↦ deriv (fun r ↦ phi4Kink v x r) s)
      (-2 * lorentzGamma v ^ 2 * v ^ 2 * Real.tanh (lorentzGamma v * (x - v * t)) *
        (Real.cosh (lorentzGamma v * (x - v * t)))⁻¹ ^ 2) t := by
  let γ := lorentzGamma v
  let ξ := γ * (x - v * t)
  rw [show (fun s ↦ deriv (fun r ↦ phi4Kink v x r) s) =
      fun s ↦ -γ * v * (Real.cosh (γ * (x - v * s)))⁻¹ ^ 2 from
    funext fun s ↦ (hasDerivAt_phi4Kink_t v x s).deriv]
  have hsech1 : HasDerivAt (fun s ↦ (Real.cosh (γ * (x - v * s)))⁻¹)
      (-Real.tanh ξ * (Real.cosh ξ)⁻¹ * (-γ * v)) t := by
    simpa [Function.comp_def] using
      (Real.hasDerivAt_inv_cosh ξ).comp t (hasDerivAt_lorentz_t v x t)
  convert (hsech1.pow 2).const_mul (-γ * v) using 1; push_cast; ring

/-- **`φ⁴` kink PDE theorem**: for `v ∈ (-1, 1)`, `phi4Kink v` is a global classical solution of
the `φ⁴` equation `u_tt - u_xx - 2 u (1 - u²) = 0`. -/
theorem isPhi4Sol_phi4Kink {v : ℝ} (hv : v ∈ Set.Ioo (-1) 1) :
    IsPhi4Sol (phi4Kink v) := by
  rw [isPhi4Sol_def, isKleinGordonSol_def]
  refine isKleinGordonSolOn_of_hasDerivAt
    (fun x t _ ↦ hasDerivAt_phi4Kink_x v x t) (fun x t _ ↦ hasDerivAt_phi4Kink_xx v x t)
    (fun x t _ ↦ hasDerivAt_phi4Kink_t v x t) (fun x t _ ↦ hasDerivAt_phi4Kink_tt v x t)
    (fun x t _ ↦ hasDerivAt_phi4Potential (phi4Kink v x t)) (fun x t _ ↦ ?_)
  let ξ := lorentzGamma v * (x - v * t)
  rw [phi4Kink_apply, Real.one_sub_tanh_sq, one_div, inv_pow]
  linear_combination 2 * Real.tanh ξ * (Real.cosh ξ)⁻¹ ^ 2 * lorentzGamma_sq_mul hv

/-- Kink asymptotic boundary condition for `phi4Kink v` between `-1` and `1`. -/
theorem isKinkBoundary_phi4Kink {v : ℝ} (hv : v ∈ Set.Ioo (-1) 1) :
    IsKinkBoundary (phi4Kink v) (-1) 1 := by
  rw [isKinkBoundary_iff]
  refine fun t ↦ ⟨?_, ?_⟩
  · simpa [phi4Kink_apply, Function.comp_def] using
      Real.tendsto_tanh_atBot.comp (tendsto_lorentz_atBot hv t)
  · simpa [phi4Kink_apply, Function.comp_def] using
      Real.tendsto_tanh_atTop.comp (tendsto_lorentz_atTop hv t)

/-- **`φ⁴` kink theorem**: for `v ∈ (-1, 1)`, `phi4Kink v` is a kink solution of the `φ⁴` equation
between the neighbouring vacua `-1` and `1`. -/
theorem isKink_phi4Kink {v : ℝ} (hv : v ∈ Set.Ioo (-1) 1) :
    IsKink phi4Potential (phi4Kink v) (-1) 1 := by
  rw [isKink_iff, ← isPhi4Sol_def]
  exact ⟨areNeighbouringVacua_phi4Potential, isPhi4Sol_phi4Kink hv, isKinkBoundary_phi4Kink hv⟩

/-- **`φ⁴` antikink theorem**: for `v ∈ (-1, 1)`, `phi4Antikink v` is an antikink solution of the
`φ⁴` equation between the neighbouring vacua `-1` and `1`. -/
theorem isAntikink_phi4Antikink {v : ℝ} (hv : v ∈ Set.Ioo (-1) 1) :
    IsAntikink phi4Potential (phi4Antikink v) (-1) 1 := by
  rw [show phi4Antikink v = reflectX (phi4Kink v) from funext₂ (phi4Antikink_def v)]
  exact (isKink_phi4Kink hv).reflectX

/-- Localised energy density profile of the `φ⁴` kink:
`ℰ(x, t) = γ² sech⁴(γ(x - v t))` for `v ∈ (-1, 1)`. -/
theorem energyDensity_phi4Kink {v : ℝ} (hv : v ∈ Set.Ioo (-1) 1) (x t : ℝ) :
    energyDensity phi4Potential (phi4Kink v) x t =
      lorentzGamma v ^ 2 * (Real.cosh (lorentzGamma v * (x - v * t)))⁻¹ ^ 4 := by
  let ξ := lorentzGamma v * (x - v * t)
  rw [energyDensity_apply, (hasDerivAt_phi4Kink_t v x t).deriv,
    (hasDerivAt_phi4Kink_x v x t).deriv, phi4Potential_apply, phi4Kink_apply,
    Real.one_sub_tanh_sq, one_div, inv_pow]
  linear_combination -(1 / 2 : ℝ) * (Real.cosh ξ)⁻¹ ^ 4 * lorentzGamma_sq_mul hv

private theorem integral_inv_cosh_pow_four_lorentz {v : ℝ} (hv : v ∈ Set.Ioo (-1) 1) (t : ℝ) :
    (∫ x : ℝ, (Real.cosh (lorentzGamma v * (x - v * t)))⁻¹ ^ 4) =
      (4 / 3 : ℝ) * (lorentzGamma v)⁻¹ := by
  rw [integral_lorentz (fun y : ℝ ↦ (Real.cosh y)⁻¹ ^ 4) hv t, integral_inv_cosh_pow_four,
    mul_comm]

/-- Integrability of the `φ⁴` kink energy density at every time `t`. -/
theorem integrable_energyDensity_phi4Kink {v : ℝ} (hv : v ∈ Set.Ioo (-1) 1) (t : ℝ) :
    Integrable (fun x ↦ energyDensity phi4Potential (phi4Kink v) x t) := by
  rw [show (fun x ↦ energyDensity phi4Potential (phi4Kink v) x t) =
      fun x ↦ lorentzGamma v ^ 2 * (Real.cosh (lorentzGamma v * (x - v * t)))⁻¹ ^ 4 from
    funext fun x ↦ energyDensity_phi4Kink hv x t]
  exact (integrable_lorentz integrable_inv_cosh_pow_four hv t).const_mul (lorentzGamma v ^ 2)

/-- Integrability of the `φ⁴` kink momentum density at every time `t`. -/
theorem integrable_momentumDensity_phi4Kink {v : ℝ} (hv : v ∈ Set.Ioo (-1) 1) (t : ℝ) :
    Integrable (fun x ↦ momentumDensity (phi4Kink v) x t) := by
  have heq : (fun x ↦ momentumDensity (phi4Kink v) x t) =
      fun x ↦ lorentzGamma v ^ 2 * v * (Real.cosh (lorentzGamma v * (x - v * t)))⁻¹ ^ 4 := by
    ext x
    rw [momentumDensity_apply, (hasDerivAt_phi4Kink_t v x t).deriv,
      (hasDerivAt_phi4Kink_x v x t).deriv]; ring
  rw [heq]
  exact (integrable_lorentz integrable_inv_cosh_pow_four hv t).const_mul (lorentzGamma v ^ 2 * v)

/-- **Total energy of the `φ⁴` kink**: `E_{φ⁴} = (4 / 3) γ` for all `v ∈ (-1, 1)` and `t ∈ ℝ`. -/
theorem totalEnergy_phi4Kink {v : ℝ} (hv : v ∈ Set.Ioo (-1) 1) (t : ℝ) :
    totalEnergy phi4Potential (phi4Kink v) t = 4 / 3 * lorentzGamma v := by
  rw [totalEnergy_def, show (fun x : ℝ ↦ energyDensity phi4Potential (phi4Kink v) x t) =
      fun x : ℝ ↦ lorentzGamma v ^ 2 *
        (Real.cosh (lorentzGamma v * (x - v * t)))⁻¹ ^ 4 from
    funext fun x ↦ energyDensity_phi4Kink hv x t,
    MeasureTheory.integral_const_mul, integral_inv_cosh_pow_four_lorentz hv t]
  have hne := lorentzGamma_ne_zero hv
  field_simp

/-- **Total momentum of the `φ⁴` kink**: `P_{φ⁴} = (4 / 3) γ v` for all `v ∈ (-1, 1)` and
`t ∈ ℝ`. -/
theorem totalMomentum_phi4Kink {v : ℝ} (hv : v ∈ Set.Ioo (-1) 1) (t : ℝ) :
    totalMomentum (phi4Kink v) t = 4 / 3 * lorentzGamma v * v := by
  rw [totalMomentum_def]
  have heq : (fun x : ℝ ↦ momentumDensity (phi4Kink v) x t) =
      fun x : ℝ ↦ lorentzGamma v ^ 2 * v *
        (Real.cosh (lorentzGamma v * (x - v * t)))⁻¹ ^ 4 := by
    ext x
    rw [momentumDensity_apply, (hasDerivAt_phi4Kink_t v x t).deriv,
      (hasDerivAt_phi4Kink_x v x t).deriv]; ring
  rw [heq, MeasureTheory.integral_const_mul, integral_inv_cosh_pow_four_lorentz hv t]
  have hne := lorentzGamma_ne_zero hv
  field_simp

/-- **Relativistic energy–momentum relation for the `φ⁴` kink**: `E_{φ⁴}² - P_{φ⁴}² = 16 / 9`
(rest mass `m₀ = 4 / 3`), independent of the velocity `v ∈ (-1, 1)`. -/
theorem energy_sq_sub_momentum_sq_phi4Kink {v : ℝ} (hv : v ∈ Set.Ioo (-1) 1) (t : ℝ) :
    totalEnergy phi4Potential (phi4Kink v) t ^ 2 - totalMomentum (phi4Kink v) t ^ 2 = 16 / 9 := by
  rw [totalEnergy_phi4Kink hv t, totalMomentum_phi4Kink hv t]
  linear_combination (16 / 9 : ℝ) * lorentzGamma_sq_mul hv

end Phi4Kink

end Papers.arxiv_2103_12916
