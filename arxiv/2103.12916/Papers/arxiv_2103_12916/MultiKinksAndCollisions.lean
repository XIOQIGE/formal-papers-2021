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

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2103_12916.Defs
public import Papers.arxiv_2103_12916.StaticAndBogomolnyi

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Papers.arxiv_2103_12916.Basic
import Papers.arxiv_2103_12916.SingleKinks
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Multi-Kink Separation of Variables, Kink–Kink, and Kink–Antikink Collisions

This module formalizes Sections 5.1, 5.1.1, and 5.1.2 of *Solitons: Kinks, Collisions and
Breathers* (`arXiv:2103.12916v1`): the separation-of-variables ansatz
`u(x, t) = 4 arctan(F(x)/G(t))` and its separated ODE system for the Sine–Gordon equation;
the exact kink–kink scattering solution,
its symmetries, asymptotic limits, topological charge `N = 2`, two-kink superposition identity,
global Sine–Gordon Bogomol'nyi bound `E ≥ 8 |N|` and strict inequality `E > 16`, and repulsive
interaction potential `32 exp(-R)`; and the exact kink–antikink scattering solution, its
symmetries, zero topological charge, instantaneous `t → 0±` constant limits `±2π`, and attractive
interaction potential `-32 exp(-R)`.

## Main declarations

* `Papers.arxiv_2103_12916.sgSeparatedAnsatz`,
  `Papers.arxiv_2103_12916.isSineGordonSolOn_sgSeparatedAnsatz`,
  `Papers.arxiv_2103_12916.sgSeparated_ode_system_isSineGordonSolOn`: separation of variables
  and separated ODE system \eqref{ode22} for Sine–Gordon.
* `Papers.arxiv_2103_12916.sgKinkKink`, `Papers.arxiv_2103_12916.isSineGordonSol_sgKinkKink`,
  `Papers.arxiv_2103_12916.topologicalCharge_sgKinkKink_of_pos`,
  `Papers.arxiv_2103_12916.four_arctan_kink_pair_sub`: kink–kink collision solution, symmetries,
  topological charge `2`, and superposition identity.
* `Papers.arxiv_2103_12916.sg_bogomolnyi_bound_topologicalCharge`,
  `Papers.arxiv_2103_12916.sg_bogomolnyi_strict_of_nonstatic`,
  `Papers.arxiv_2103_12916.sixteen_lt_totalEnergy_sgKinkKink`: global Sine–Gordon Bogomol'nyi
  bound `E ≥ 8 |N|` and strict inequality `E > 16` for two-kink collisions.
* `Papers.arxiv_2103_12916.sgKinkKinkInteractionEnergy`,
  `Papers.arxiv_2103_12916.sgKinkKinkForce`, `Papers.arxiv_2103_12916.sgKinkAntikink`,
  `Papers.arxiv_2103_12916.isSineGordonSolOn_sgKinkAntikink`,
  `Papers.arxiv_2103_12916.topologicalCharge_sgKinkAntikink`,
  `Papers.arxiv_2103_12916.sgKinkAntikinkInteractionEnergy`,
  `Papers.arxiv_2103_12916.sgKinkAntikinkForce`: kink–antikink collision solution, asymptotic and
  `t → 0±` limits, topological charge `0`, and interaction potentials.

## Source correspondence

* `solitons_project_sickotra_arXiv.tex`, Section 5.1 (`\label{s:s: multi}`, lines 754–841):
  ansatz \eqref{sgForm}, PDE criterion \eqref{tsg1}, and separated ODEs \eqref{ode22}.
* Section 5.1.1 (`\label{s:s:kk}`, lines 845–912): kink–kink solution \eqref{kksol}, topological
  charge \eqref{topcharge}, Bogomol'nyi bound \eqref{engtopc}, and interaction energy `32 e^{-R}`.
* Section 5.1.2 (`\label{s:s:ka}`, lines 914–987): kink–antikink solution \eqref{kasol},
  symmetries, `t = 0` limits, and interaction energy `-32 e^{-R}`.
-/

public section

noncomputable section

namespace Papers.arxiv_2103_12916

open Filter MeasureTheory Set
open scoped Topology

/-! ### Section 5.1: Separation of Variables for Sine–Gordon -/

section SeparationOfVariables

/-- Separation-of-variables ansatz `u(x, t) = 4 arctan(F(x) / G(t))` (eq. \eqref{sgForm}). -/
def sgSeparatedAnsatz (F G : ℝ → ℝ) (x t : ℝ) : ℝ :=
  4 * Real.arctan (F x / G t)

theorem sgSeparatedAnsatz_def (F G : ℝ → ℝ) (x t : ℝ) :
    sgSeparatedAnsatz F G x t = 4 * Real.arctan (F x / G t) := (rfl)

@[simp]
theorem sgSeparatedAnsatz_apply (F G : ℝ → ℝ) (x t : ℝ) :
    sgSeparatedAnsatz F G x t = 4 * Real.arctan (F x / G t) := (rfl)

private theorem contDiff_deriv_of_two {F : ℝ → ℝ} (hF : ContDiff ℝ 2 F) :
    ContDiff ℝ 1 (deriv F) :=
  (contDiff_succ_iff_deriv.mp hF).2.2

private theorem hasDerivAt_sgSeparatedAnsatz_x {F G : ℝ → ℝ} (hF : ContDiff ℝ 2 F)
    {x t : ℝ} (hGt : G t ≠ 0) :
    HasDerivAt (fun y ↦ sgSeparatedAnsatz F G y t)
      (4 * G t * deriv F x / (G t ^ 2 + F x ^ 2)) x := by
  have hF1 : HasDerivAt F (deriv F x) x :=
    (hF.differentiable (by decide) x).hasDerivAt
  have hdiv : HasDerivAt (fun y ↦ F y / G t) (deriv F x / G t) x := hF1.div_const (G t)
  have hatan := (hdiv.arctan).const_mul 4
  have hfn : (fun y ↦ 4 * Real.arctan (F y / G t)) = fun y ↦ sgSeparatedAnsatz F G y t :=
    funext fun y ↦ (sgSeparatedAnsatz_def F G y t).symm
  rw [hfn] at hatan
  refine hatan.congr_deriv ?_
  have hden : G t ^ 2 + F x ^ 2 ≠ 0 := by positivity
  have hden' : 1 + (F x / G t) ^ 2 ≠ 0 := by positivity
  field_simp

private theorem hasDerivAt_sgSeparatedAnsatz_xx {F G : ℝ → ℝ} (hF : ContDiff ℝ 2 F)
    {x t : ℝ} (hGt : G t ≠ 0) :
    HasDerivAt (fun y ↦ deriv (fun z ↦ sgSeparatedAnsatz F G z t) y)
      ((4 * G t * deriv (deriv F) x * (G t ^ 2 + F x ^ 2) -
        8 * F x * G t * deriv F x ^ 2) / (G t ^ 2 + F x ^ 2) ^ 2) x := by
  have h_eq : (fun y ↦ deriv (fun z ↦ sgSeparatedAnsatz F G z t) y) =
      fun y ↦ 4 * G t * deriv F y / (G t ^ 2 + F y ^ 2) :=
    funext fun y ↦ (hasDerivAt_sgSeparatedAnsatz_x hF hGt).deriv
  rw [h_eq]
  have hF1 : HasDerivAt F (deriv F x) x := (hF.differentiable (by decide) x).hasDerivAt
  have hF2 : HasDerivAt (deriv F) (deriv (deriv F) x) x :=
    ((contDiff_deriv_of_two hF).differentiable one_ne_zero x).hasDerivAt
  have hnum : HasDerivAt (fun y ↦ 4 * G t * deriv F y) (4 * G t * deriv (deriv F) x) x :=
    hF2.const_mul (4 * G t)
  have hden : HasDerivAt (fun y ↦ G t ^ 2 + F y ^ 2) (2 * F x * deriv F x) x := by
    convert (hasDerivAt_const x (G t ^ 2)).add (hF1.pow 2) using 1
    push_cast
    ring
  have hden_ne : G t ^ 2 + F x ^ 2 ≠ 0 := by positivity
  refine (hnum.div hden hden_ne).congr_deriv ?_
  ring

private theorem hasDerivAt_sgSeparatedAnsatz_t {F G : ℝ → ℝ} (hG : ContDiff ℝ 2 G)
    {x t : ℝ} (hGt : G t ≠ 0) :
    HasDerivAt (fun s ↦ sgSeparatedAnsatz F G x s)
      (-4 * F x * deriv G t / (G t ^ 2 + F x ^ 2)) t := by
  have hG1 : HasDerivAt G (deriv G t) t := (hG.differentiable (by decide) t).hasDerivAt
  have hdiv : HasDerivAt (fun s ↦ F x / G s) (-(F x * deriv G t) / G t ^ 2) t := by
    convert (hasDerivAt_const t (F x)).div hG1 hGt using 1
    ring
  have hatan := (hdiv.arctan).const_mul 4
  have hfn : (fun s ↦ 4 * Real.arctan (F x / G s)) = fun s ↦ sgSeparatedAnsatz F G x s :=
    funext fun s ↦ (sgSeparatedAnsatz_def F G x s).symm
  rw [hfn] at hatan
  refine hatan.congr_deriv ?_
  have hden : G t ^ 2 + F x ^ 2 ≠ 0 := by positivity
  have hden' : 1 + (F x / G t) ^ 2 ≠ 0 := by positivity
  field_simp

private theorem hasDerivAt_sgSeparatedAnsatz_tt {F G : ℝ → ℝ} (hG : ContDiff ℝ 2 G)
    {x t : ℝ} (hGt : G t ≠ 0) :
    HasDerivAt (fun s ↦ deriv (fun r ↦ sgSeparatedAnsatz F G x r) s)
      ((-4 * F x * deriv (deriv G) t * (G t ^ 2 + F x ^ 2) +
        8 * F x * G t * deriv G t ^ 2) / (G t ^ 2 + F x ^ 2) ^ 2) t := by
  have hev : (fun s ↦ deriv (fun r ↦ sgSeparatedAnsatz F G x r) s) =ᶠ[nhds t]
      fun s ↦ -4 * F x * deriv G s / (G s ^ 2 + F x ^ 2) := by
    filter_upwards [hG.continuous.continuousAt.eventually_ne hGt] with s hGs
    exact (hasDerivAt_sgSeparatedAnsatz_t hG hGs).deriv
  have hG1 : HasDerivAt G (deriv G t) t := (hG.differentiable (by decide) t).hasDerivAt
  have hG2 : HasDerivAt (deriv G) (deriv (deriv G) t) t :=
    ((contDiff_deriv_of_two hG).differentiable one_ne_zero t).hasDerivAt
  have hnum : HasDerivAt (fun s ↦ -4 * F x * deriv G s) (-4 * F x * deriv (deriv G) t) t :=
    hG2.const_mul (-4 * F x)
  have hden : HasDerivAt (fun s ↦ G s ^ 2 + F x ^ 2) (2 * G t * deriv G t) t := by
    convert (hG1.pow 2).add (hasDerivAt_const t (F x ^ 2)) using 1
    push_cast
    ring
  have hden_ne : G t ^ 2 + F x ^ 2 ≠ 0 := by positivity
  refine ((hnum.div hden hden_ne).congr_of_eventuallyEq hev).congr_deriv ?_
  ring

/-- **Separation-of-variables PDE criterion for Sine–Gordon** (eq. \eqref{tsg1}): if `F, G` are
`C²` and satisfy the cleared-denominator separated compatibility equation on `{ (x, t) | G t ≠ 0 }`,
then `u(x, t) = 4 arctan(F(x) / G(t))` solves the Sine–Gordon equation on `{ (x, t) | G t ≠ 0 }`. -/
theorem isSineGordonSolOn_sgSeparatedAnsatz {F G : ℝ → ℝ}
    (hF : ContDiff ℝ 2 F) (hG : ContDiff ℝ 2 G)
    (hcompat : ∀ x t : ℝ, G t ≠ 0 →
      (G t ^ 2 + F x ^ 2) * (deriv (deriv F) x * G t + F x * deriv (deriv G) t) -
        2 * F x * G t * (deriv F x ^ 2 + deriv G t ^ 2) +
        F x * G t * (F x ^ 2 - G t ^ 2) = 0) :
    IsSineGordonSolOn { p : ℝ × ℝ | G p.2 ≠ 0 } (sgSeparatedAnsatz F G) := by
  rw [isSineGordonSolOn_def]
  refine isKleinGordonSolOn_of_hasDerivAt
    (fun x t hGt ↦ hasDerivAt_sgSeparatedAnsatz_x hF hGt)
    (fun x t hGt ↦ hasDerivAt_sgSeparatedAnsatz_xx hF hGt)
    (fun x t hGt ↦ hasDerivAt_sgSeparatedAnsatz_t hG hGt)
    (fun x t hGt ↦ hasDerivAt_sgSeparatedAnsatz_tt hG hGt)
    (fun x t _ ↦ hasDerivAt_sgPotential (sgSeparatedAnsatz F G x t))
    (fun x t hGt ↦ ?_)
  rw [sgSeparatedAnsatz_apply, sin_four_mul_arctan]
  have hGt' : G t ≠ 0 := hGt
  have hden : G t ^ 2 + F x ^ 2 ≠ 0 :=
    (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hGt') (sq_nonneg _)).ne'
  have hterm3 : (4 * (F x / G t) - 4 * (F x / G t) ^ 3) / ((F x / G t) ^ 2 + 1) ^ 2 =
      (4 * F x * G t * (G t ^ 2 - F x ^ 2)) / (G t ^ 2 + F x ^ 2) ^ 2 := by
    have hnum : 4 * (F x / G t) - 4 * (F x / G t) ^ 3 =
        (4 * F x * (G t ^ 2 - F x ^ 2)) / G t ^ 3 := by
      rw [mul_div_assoc', div_pow, mul_div_assoc', div_sub_div _ _ hGt' (pow_ne_zero 3 hGt'),
        div_eq_div_iff (mul_ne_zero hGt' (pow_ne_zero 3 hGt')) (pow_ne_zero 3 hGt')]
      ring
    have h1 : ((F x / G t) ^ 2 + 1) ^ 2 = (G t ^ 2 + F x ^ 2) ^ 2 / G t ^ 4 := by
      rw [div_pow, div_add_one (pow_ne_zero 2 hGt'), add_comm, div_pow, ← pow_mul]
    rw [hnum, h1, div_div_div_eq, div_eq_div_iff
      (mul_ne_zero (pow_ne_zero 3 hGt') (pow_ne_zero 2 hden)) (pow_ne_zero 2 hden)]
    ring
  rw [hterm3, ← sub_div, ← add_div, div_eq_zero_iff]
  left
  have hzero := hcompat x t hGt
  linear_combination -4 * hzero

/-- **Separated ODE system theorem** (eq. \eqref{ode22}): if `C²` functions `F, G` satisfy
`(F_x)² = -q² F⁴ + p² F² + n²`, `F_xx = -2 q² F³ + p² F`,
`(G_t)² = q² G⁴ + (p² - 1) G² - n²`, `G_tt = 2 q² G³ + (p² - 1) G`,
then `u(x, t) = 4 arctan(F(x) / G(t))` is a Sine–Gordon solution on `{ (x, t) | G t ≠ 0 }`. -/
theorem sgSeparated_ode_system_isSineGordonSolOn {F G : ℝ → ℝ}
    (hF : ContDiff ℝ 2 F) (hG : ContDiff ℝ 2 G) (q p n : ℝ)
    (hF1 : ∀ x : ℝ, deriv F x ^ 2 = -q ^ 2 * F x ^ 4 + p ^ 2 * F x ^ 2 + n ^ 2)
    (hF2 : ∀ x : ℝ, deriv (deriv F) x = -2 * q ^ 2 * F x ^ 3 + p ^ 2 * F x)
    (hG1 : ∀ t : ℝ, deriv G t ^ 2 = q ^ 2 * G t ^ 4 + (p ^ 2 - 1) * G t ^ 2 - n ^ 2)
    (hG2 : ∀ t : ℝ, deriv (deriv G) t = 2 * q ^ 2 * G t ^ 3 + (p ^ 2 - 1) * G t) :
    IsSineGordonSolOn { p : ℝ × ℝ | G p.2 ≠ 0 } (sgSeparatedAnsatz F G) := by
  refine isSineGordonSolOn_sgSeparatedAnsatz hF hG fun x t _ ↦ ?_
  rw [hF1 x, hF2 x, hG1 t, hG2 t]
  ring

end SeparationOfVariables

/-! ### Section 5.1.1: Kink–Kink Collision, Bogomol'nyi Bound, and Interaction Energy -/

section KinkKinkCollision

/-- Exact Sine–Gordon kink–kink scattering solution (eq. \eqref{kksol}):
`u(x, t) = 4 arctan(v sinh(γ x) / cosh(γ v t))`. -/
def sgKinkKink (v x t : ℝ) : ℝ :=
  4 * Real.arctan (v * Real.sinh (lorentzGamma v * x) / Real.cosh (lorentzGamma v * v * t))

theorem sgKinkKink_def (v x t : ℝ) :
    sgKinkKink v x t =
      4 * Real.arctan (v * Real.sinh (lorentzGamma v * x) / Real.cosh (lorentzGamma v * v * t)) :=
  (rfl)

@[simp]
theorem sgKinkKink_apply (v x t : ℝ) :
    sgKinkKink v x t =
      4 * Real.arctan (v * Real.sinh (lorentzGamma v * x) / Real.cosh (lorentzGamma v * v * t)) :=
  (rfl)

theorem sgKinkKink_zero_v_apply (x t : ℝ) : sgKinkKink 0 x t = 0 := by
  simp [sgKinkKink_apply]

/-- Degenerate static limit at `v = 0`: `sgKinkKink 0 = 0`. -/
theorem sgKinkKink_zero_v : sgKinkKink 0 = 0 := by
  ext x t
  exact sgKinkKink_zero_v_apply x t

/-- Even time-reversal symmetry `u(x, -t) = u(x, t)` of the kink–kink collision. -/
theorem sgKinkKink_time_even (v x t : ℝ) : sgKinkKink v x (-t) = sgKinkKink v x t := by
  simp [sgKinkKink_apply, Real.cosh_neg]

/-- Odd spatial reflection symmetry `u(-x, t) = -u(x, t)` of the kink–kink collision. -/
theorem sgKinkKink_space_odd (v x t : ℝ) : sgKinkKink v (-x) t = -sgKinkKink v x t := by
  simp [sgKinkKink_apply, Real.sinh_neg, neg_div, Real.arctan_neg]

/-- **Kink–kink PDE theorem**: for every `v ∈ (-1, 1)`, `sgKinkKink v` is a global classical
solution of the Sine–Gordon equation on `ℝ × ℝ`, obtained from the separated ODE system
\eqref{ode22} with `q = 0`, `p = γ`, `n = γ v`. -/
theorem isSineGordonSol_sgKinkKink {v : ℝ} (hv : v ∈ Set.Ioo (-1) 1) :
    IsSineGordonSol (sgKinkKink v) := by
  let γ := lorentzGamma v
  let F : ℝ → ℝ := fun x ↦ v * Real.sinh (γ * x)
  let G : ℝ → ℝ := fun t ↦ Real.cosh (γ * v * t)
  have hF : ContDiff ℝ 2 F := by
    dsimp only [F]
    fun_prop
  have hG : ContDiff ℝ 2 G := by
    dsimp only [G]
    fun_prop
  have hF_d1 : ∀ x : ℝ, deriv F x = v * γ * Real.cosh (γ * x) := fun x ↦ by
    have h1 : HasDerivAt (fun y : ℝ ↦ v * Real.sinh (γ * y)) (v * (Real.cosh (γ * x) * γ)) x := by
      simpa [Function.comp_def] using
        ((Real.hasDerivAt_sinh (γ * x)).comp x ((hasDerivAt_id' x).const_mul γ)).const_mul v
    rw [h1.deriv]
    ring
  have hF_d2 : ∀ x : ℝ, deriv (deriv F) x = -2 * 0 ^ 2 * F x ^ 3 + γ ^ 2 * F x := fun x ↦ by
    rw [funext hF_d1]
    have h2 : HasDerivAt (fun y : ℝ ↦ v * γ * Real.cosh (γ * y))
        (v * γ * (Real.sinh (γ * x) * γ)) x := by
      simpa [Function.comp_def] using
        ((Real.hasDerivAt_cosh (γ * x)).comp x ((hasDerivAt_id' x).const_mul γ)).const_mul (v * γ)
    rw [h2.deriv]
    dsimp only [F]
    ring
  have hG_d1 : ∀ t : ℝ, deriv G t = γ * v * Real.sinh (γ * v * t) := fun t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ Real.cosh (γ * v * s))
        (Real.sinh (γ * v * t) * (γ * v)) t := by
      simpa [Function.comp_def] using
        (Real.hasDerivAt_cosh (γ * v * t)).comp t ((hasDerivAt_id' t).const_mul (γ * v))
    rw [h1.deriv]
    ring
  have hG_d2 : ∀ t : ℝ, deriv (deriv G) t = 2 * 0 ^ 2 * G t ^ 3 + (γ ^ 2 - 1) * G t := fun t ↦ by
    rw [funext hG_d1]
    have h2 : HasDerivAt (fun s : ℝ ↦ γ * v * Real.sinh (γ * v * s))
        (γ * v * (Real.cosh (γ * v * t) * (γ * v))) t := by
      simpa [Function.comp_def] using
        ((Real.hasDerivAt_sinh (γ * v * t)).comp t
          ((hasDerivAt_id' t).const_mul (γ * v))).const_mul (γ * v)
    rw [h2.deriv]
    dsimp only [G]
    linear_combination -Real.cosh (γ * v * t) * lorentzGamma_sq_sub_mul_sq hv
  have hsol := sgSeparated_ode_system_isSineGordonSolOn hF hG 0 γ (γ * v)
    (fun x ↦ by
      rw [hF_d1 x]
      dsimp only [F]
      have hch := Real.cosh_sq_sub_sinh_sq (γ * x)
      linear_combination v ^ 2 * γ ^ 2 * hch)
    hF_d2
    (fun t ↦ by
      rw [hG_d1 t]
      dsimp only [G]
      have hch := Real.cosh_sq_sub_sinh_sq (γ * v * t)
      have hlor := lorentzGamma_sq_sub_mul_sq hv
      linear_combination -(γ * v) ^ 2 * hch - Real.cosh (γ * v * t) ^ 2 * hlor)
    hG_d2
  have huniv : { p : ℝ × ℝ | G p.2 ≠ 0 } = Set.univ := by
    ext p
    simp [G, (Real.cosh_pos _).ne']
  have hfn : sgSeparatedAnsatz F G = sgKinkKink v := by
    ext x t
    rfl
  rw [huniv, hfn] at hsol
  rw [isSineGordonSol_def, isKleinGordonSol_def]
  exact (isSineGordonSolOn_def _ _).mp hsol

private theorem tendsto_sinh_atTop : Filter.Tendsto Real.sinh Filter.atTop Filter.atTop := by
  have heq : Real.sinh = fun x ↦ (Real.exp x - Real.exp (-x)) / 2 := funext Real.sinh_eq
  rw [heq]
  have hneg : Filter.Tendsto (fun x : ℝ ↦ -Real.exp (-x)) Filter.atTop (nhds 0) := by
    have h0 : Filter.Tendsto (fun x : ℝ ↦ Real.exp (-x)) Filter.atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp Filter.tendsto_neg_atTop_atBot
    simpa using h0.neg
  simpa [sub_eq_add_neg] using
    (Real.tendsto_exp_atTop.atTop_add hneg).atTop_div_const zero_lt_two

private theorem tendsto_sinh_atBot : Filter.Tendsto Real.sinh Filter.atBot Filter.atBot := by
  have heq : Real.sinh = fun x ↦ -Real.sinh (-x) := funext fun x ↦ by simp
  rw [heq]
  exact Filter.tendsto_neg_atTop_atBot.comp (tendsto_sinh_atTop.comp Filter.tendsto_neg_atBot_atTop)

/-- Left asymptotic limit `lim_{x → -∞} sgKinkKink v x t = -2π` for `v ∈ (0, 1)`. -/
theorem tendsto_sgKinkKink_atBot_of_pos {v : ℝ} (hv : v ∈ Set.Ioo 0 1) (t : ℝ) :
    Filter.Tendsto (fun x ↦ sgKinkKink v x t) Filter.atBot (nhds (-2 * Real.pi)) := by
  have hv1 : v ∈ Set.Ioo (-1) 1 := ⟨by linarith [hv.1], hv.2⟩
  let γ := lorentzGamma v
  have hγ : 0 < γ := lorentzGamma_pos hv1
  have hmul : Filter.Tendsto (fun x ↦ γ * x) Filter.atBot Filter.atBot :=
    Filter.tendsto_id.const_mul_atBot hγ
  have hsinh : Filter.Tendsto (fun x ↦ Real.sinh (γ * x)) Filter.atBot Filter.atBot :=
    tendsto_sinh_atBot.comp hmul
  have hc : 0 < v / Real.cosh (γ * v * t) := div_pos hv.1 (Real.cosh_pos _)
  have harg : Filter.Tendsto
      (fun x ↦ v * Real.sinh (γ * x) / Real.cosh (γ * v * t)) Filter.atBot Filter.atBot := by
    have heq : (fun x ↦ v * Real.sinh (γ * x) / Real.cosh (γ * v * t)) =
        fun x ↦ (v / Real.cosh (γ * v * t)) * Real.sinh (γ * x) := by ext x; ring
    rw [heq]
    exact hsinh.const_mul_atBot hc
  have hatan := ((Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp harg).const_mul 4
  rw [show 4 * -(Real.pi / 2) = -2 * Real.pi by ring] at hatan
  simpa [sgKinkKink_apply, Function.comp_def] using hatan

/-- Right asymptotic limit `lim_{x → +∞} sgKinkKink v x t = 2π` for `v ∈ (0, 1)`. -/
theorem tendsto_sgKinkKink_atTop_of_pos {v : ℝ} (hv : v ∈ Set.Ioo 0 1) (t : ℝ) :
    Filter.Tendsto (fun x ↦ sgKinkKink v x t) Filter.atTop (nhds (2 * Real.pi)) := by
  have hv1 : v ∈ Set.Ioo (-1) 1 := ⟨by linarith [hv.1], hv.2⟩
  let γ := lorentzGamma v
  have hγ : 0 < γ := lorentzGamma_pos hv1
  have hmul : Filter.Tendsto (fun x ↦ γ * x) Filter.atTop Filter.atTop :=
    Filter.tendsto_id.const_mul_atTop hγ
  have hsinh : Filter.Tendsto (fun x ↦ Real.sinh (γ * x)) Filter.atTop Filter.atTop :=
    tendsto_sinh_atTop.comp hmul
  have hc : 0 < v / Real.cosh (γ * v * t) := div_pos hv.1 (Real.cosh_pos _)
  have harg : Filter.Tendsto
      (fun x ↦ v * Real.sinh (γ * x) / Real.cosh (γ * v * t)) Filter.atTop Filter.atTop := by
    have heq : (fun x ↦ v * Real.sinh (γ * x) / Real.cosh (γ * v * t)) =
        fun x ↦ (v / Real.cosh (γ * v * t)) * Real.sinh (γ * x) := by ext x; ring
    rw [heq]
    exact hsinh.const_mul_atTop hc
  have hatan := ((Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp harg).const_mul 4
  rw [show 4 * (Real.pi / 2) = 2 * Real.pi by ring] at hatan
  simpa [sgKinkKink_apply, Function.comp_def] using hatan

private theorem hasDerivAt_sgKinkKink_x (v x t : ℝ) :
    HasDerivAt (fun y ↦ sgKinkKink v y t)
      (4 * v * lorentzGamma v * Real.cosh (lorentzGamma v * v * t) *
        Real.cosh (lorentzGamma v * x) /
        (Real.cosh (lorentzGamma v * v * t) ^ 2 +
          v ^ 2 * Real.sinh (lorentzGamma v * x) ^ 2)) x := by
  let γ := lorentzGamma v
  let B := Real.cosh (γ * v * t)
  have hB : B ≠ 0 := (Real.cosh_pos _).ne'
  have h1 : HasDerivAt (fun y : ℝ ↦ v * Real.sinh (γ * y) / B)
      (v * (Real.cosh (γ * x) * γ) / B) x := by
    have hs : HasDerivAt (fun y : ℝ ↦ v * Real.sinh (γ * y)) (v * (Real.cosh (γ * x) * γ)) x := by
      simpa [Function.comp_def] using
        ((Real.hasDerivAt_sinh (γ * x)).comp x ((hasDerivAt_id' x).const_mul γ)).const_mul v
    exact hs.div_const B
  have hatan := (h1.arctan).const_mul 4
  have hfn : (fun y ↦ 4 * Real.arctan (v * Real.sinh (γ * y) / B)) =
      fun y ↦ sgKinkKink v y t := funext fun y ↦ (sgKinkKink_def v y t).symm
  rw [hfn] at hatan
  refine hatan.congr_deriv ?_
  have hden : B ^ 2 + v ^ 2 * Real.sinh (γ * x) ^ 2 ≠ 0 := by positivity
  have hden' : 1 + (v * Real.sinh (γ * x) / B) ^ 2 ≠ 0 := by positivity
  dsimp only [B, γ] at *
  field_simp

private theorem hasDerivAt_sgKinkKink_t (v x t : ℝ) :
    HasDerivAt (fun s ↦ sgKinkKink v x s)
      (-4 * v ^ 2 * lorentzGamma v * Real.sinh (lorentzGamma v * x) *
        Real.sinh (lorentzGamma v * v * t) /
        (Real.cosh (lorentzGamma v * v * t) ^ 2 +
          v ^ 2 * Real.sinh (lorentzGamma v * x) ^ 2)) t := by
  let γ := lorentzGamma v
  let A := v * Real.sinh (γ * x)
  have hB_ne : Real.cosh (γ * v * t) ≠ 0 := (Real.cosh_pos _).ne'
  have hG : HasDerivAt (fun s : ℝ ↦ Real.cosh (γ * v * s))
      (Real.sinh (γ * v * t) * (γ * v)) t := by
    simpa [Function.comp_def] using
      (Real.hasDerivAt_cosh (γ * v * t)).comp t ((hasDerivAt_id' t).const_mul (γ * v))
  have hdiv : HasDerivAt (fun s : ℝ ↦ A / Real.cosh (γ * v * s))
      (-(A * (Real.sinh (γ * v * t) * (γ * v))) / Real.cosh (γ * v * t) ^ 2) t := by
    convert (hasDerivAt_const t A).div hG hB_ne using 1
    ring
  have hatan := (hdiv.arctan).const_mul 4
  have hfn : (fun s ↦ 4 * Real.arctan (A / Real.cosh (γ * v * s))) =
      fun s ↦ sgKinkKink v x s := funext fun s ↦ (sgKinkKink_def v x s).symm
  rw [hfn] at hatan
  refine hatan.congr_deriv ?_
  have hden : Real.cosh (γ * v * t) ^ 2 + v ^ 2 * Real.sinh (γ * x) ^ 2 ≠ 0 := by positivity
  have hden' : 1 + (A / Real.cosh (γ * v * t)) ^ 2 ≠ 0 := by positivity
  dsimp only [A, γ] at *
  field_simp

private theorem denom_sgKinkKink_ge (v x t : ℝ) :
    min 1 (v ^ 2) * Real.cosh (lorentzGamma v * x) ^ 2 ≤
      Real.cosh (lorentzGamma v * v * t) ^ 2 + v ^ 2 * Real.sinh (lorentzGamma v * x) ^ 2 := by
  let c := min 1 (v ^ 2)
  have hc1 : c ≤ 1 := min_le_left _ _
  have hcv : c ≤ v ^ 2 := min_le_right _ _
  have hcosh_t : 1 ≤ Real.cosh (lorentzGamma v * v * t) ^ 2 :=
    one_le_pow₀ (Real.one_le_cosh _)
  have hch : Real.cosh (lorentzGamma v * x) ^ 2 = 1 + Real.sinh (lorentzGamma v * x) ^ 2 := by
    linear_combination Real.cosh_sq_sub_sinh_sq (lorentzGamma v * x)
  calc c * Real.cosh (lorentzGamma v * x) ^ 2
      = c + c * Real.sinh (lorentzGamma v * x) ^ 2 := by rw [hch]; ring
    _ ≤ 1 + v ^ 2 * Real.sinh (lorentzGamma v * x) ^ 2 := by
          nlinarith [sq_nonneg (Real.sinh (lorentzGamma v * x))]
    _ ≤ Real.cosh (lorentzGamma v * v * t) ^ 2 + v ^ 2 * Real.sinh (lorentzGamma v * x) ^ 2 := by
          linarith

private theorem integrable_inv_cosh_mul {γ : ℝ} (hγ : γ ≠ 0) :
    Integrable (fun x : ℝ ↦ (Real.cosh (γ * x))⁻¹) := by
  have heq : (fun x : ℝ ↦ (Real.cosh (γ * x))⁻¹) =
      fun x : ℝ ↦ (Real.cosh (γ * x + 0))⁻¹ := by ext x; ring_nf
  rw [heq]
  exact (integrable_comp_affine_iff hγ 0).mpr integrable_inv_cosh

/-- **Topological charge of the Sine–Gordon kink–kink solution**: for `v ∈ (0, 1)`,
`N = 2` at every time `t`. -/
theorem topologicalCharge_sgKinkKink_of_pos {v : ℝ} (hv : v ∈ Set.Ioo 0 1) (t : ℝ) :
    topologicalCharge (sgKinkKink v) t = 2 := by
  have hv1 : v ∈ Set.Ioo (-1) 1 := ⟨by linarith [hv.1], hv.2⟩
  let γ := lorentzGamma v
  let c := min 1 (v ^ 2)
  have hγ : 0 < γ := lorentzGamma_pos hv1
  have hc : 0 < c := lt_min zero_lt_one (sq_pos_of_pos hv.1)
  have hderiv_eq : (fun x : ℝ ↦ deriv (fun y ↦ sgKinkKink v y t) x) =
      fun x ↦ 4 * v * γ * Real.cosh (γ * v * t) * Real.cosh (γ * x) /
        (Real.cosh (γ * v * t) ^ 2 + v ^ 2 * Real.sinh (γ * x) ^ 2) :=
    funext fun x ↦ (hasDerivAt_sgKinkKink_x v x t).deriv
  have hint : Integrable (fun x ↦ deriv (fun y ↦ sgKinkKink v y t) x) := by
    rw [hderiv_eq]
    let C := 4 * v * γ * Real.cosh (γ * v * t) / c
    refine ((integrable_inv_cosh_mul hγ.ne').const_mul C).mono'
      (Continuous.div (by fun_prop) (by fun_prop) (fun x ↦ by positivity)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ ?_)
    have hnum_nonneg : 0 ≤ 4 * v * γ * Real.cosh (γ * v * t) * Real.cosh (γ * x) := by
      have := hv.1; have := Real.cosh_pos (γ * v * t); have := Real.cosh_pos (γ * x)
      positivity
    have hden_pos : 0 < c * Real.cosh (γ * x) ^ 2 := by
      have := Real.cosh_pos (γ * x); positivity
    have hden_le := denom_sgKinkKink_ge v x t
    rw [Real.norm_of_nonneg (div_nonneg hnum_nonneg (by positivity))]
    calc 4 * v * γ * Real.cosh (γ * v * t) * Real.cosh (γ * x) /
          (Real.cosh (γ * v * t) ^ 2 + v ^ 2 * Real.sinh (γ * x) ^ 2)
        ≤ 4 * v * γ * Real.cosh (γ * v * t) * Real.cosh (γ * x) /
            (c * Real.cosh (γ * x) ^ 2) :=
          div_le_div_of_nonneg_left hnum_nonneg hden_pos hden_le
      _ = C * (Real.cosh (γ * x))⁻¹ := by
          have hch_ne : Real.cosh (γ * x) ≠ 0 := (Real.cosh_pos _).ne'
          dsimp only [C]
          field_simp
  rw [topologicalCharge_eq_of_tendsto
    (fun x ↦ (hasDerivAt_sgKinkKink_x v x t).differentiableAt) hint
    (tendsto_sgKinkKink_atBot_of_pos hv t) (tendsto_sgKinkKink_atTop_of_pos hv t)]
  have hpi : 2 * Real.pi ≠ 0 := by positivity
  field_simp
  ring

/-- **Exact two-kink trigonometric superposition identity**:
`4 arctan(exp(γ(x - v t))) - 4 arctan(exp(-γ(x + v t))) = 4 arctan(sinh(γ x) / cosh(γ v t))`. -/
theorem four_arctan_kink_pair_sub (γ v x t : ℝ) :
    4 * Real.arctan (Real.exp (γ * (x - v * t))) -
        4 * Real.arctan (Real.exp (-γ * (x + v * t))) =
      4 * Real.arctan (Real.sinh (γ * x) / Real.cosh (γ * v * t)) := by
  let a := Real.exp (γ * (x - v * t))
  let b := Real.exp (-γ * (x + v * t))
  have hab : a * (-b) < 1 := by
    have : 0 < a * b := mul_pos (Real.exp_pos _) (Real.exp_pos _)
    linarith
  have hatan : Real.arctan a - Real.arctan b = Real.arctan ((a - b) / (1 + a * b)) := by
    have h1 := Real.arctan_add hab
    rw [Real.arctan_neg, ← sub_eq_add_neg,
      show (a + -b) / (1 - a * -b) = (a - b) / (1 + a * b) by ring] at h1
    exact h1
  have hexp_pos : Real.exp (γ * v * t) ≠ 0 := Real.exp_ne_zero _
  have ha_mul : a * Real.exp (γ * v * t) = Real.exp (γ * x) := by
    dsimp only [a]
    rw [← Real.exp_add]
    congr 1
    ring
  have hb_mul : b * Real.exp (γ * v * t) = Real.exp (-(γ * x)) := by
    dsimp only [b]
    rw [← Real.exp_add]
    congr 1
    ring
  have hab_mul : a * b * Real.exp (γ * v * t) = Real.exp (-(γ * v * t)) := by
    dsimp only [a, b]
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have hden1 : 1 + a * b ≠ 0 := by
    have : 0 < a * b := mul_pos (Real.exp_pos _) (Real.exp_pos _)
    linarith
  have hden2 : Real.cosh (γ * v * t) ≠ 0 := (Real.cosh_pos _).ne'
  have hfrac : (a - b) / (1 + a * b) = Real.sinh (γ * x) / Real.cosh (γ * v * t) := by
    rw [div_eq_div_iff hden1 hden2, Real.sinh_eq, Real.cosh_eq]
    have hmul_eq :
        ((a - b) * ((Real.exp (γ * v * t) + Real.exp (-(γ * v * t))) / 2)) *
          Real.exp (γ * v * t) =
        (((Real.exp (γ * x) - Real.exp (-(γ * x))) / 2) * (1 + a * b)) *
          Real.exp (γ * v * t) := by
      calc ((a - b) * ((Real.exp (γ * v * t) + Real.exp (-(γ * v * t))) / 2)) *
            Real.exp (γ * v * t)
          = (a * Real.exp (γ * v * t) - b * Real.exp (γ * v * t)) *
              ((Real.exp (γ * v * t) + Real.exp (-(γ * v * t))) / 2) := by ring
        _ = (Real.exp (γ * x) - Real.exp (-(γ * x))) *
              ((Real.exp (γ * v * t) + Real.exp (-(γ * v * t))) / 2) := by rw [ha_mul, hb_mul]
        _ = ((Real.exp (γ * x) - Real.exp (-(γ * x))) / 2) *
              (Real.exp (γ * v * t) + a * b * Real.exp (γ * v * t)) := by rw [hab_mul]; ring
        _ = (((Real.exp (γ * x) - Real.exp (-(γ * x))) / 2) * (1 + a * b)) *
              Real.exp (γ * v * t) := by ring
    exact mul_right_cancel₀ hexp_pos hmul_eq
  calc 4 * Real.arctan a - 4 * Real.arctan b
      = 4 * (Real.arctan a - Real.arctan b) := by ring
    _ = 4 * Real.arctan ((a - b) / (1 + a * b)) := by rw [hatan]
    _ = 4 * Real.arctan (Real.sinh (γ * x) / Real.cosh (γ * v * t)) := by rw [hfrac]

private theorem contDiff_bogomolnyiSuperpotential_sg :
    ContDiff ℝ 1 (bogomolnyiSuperpotential sgPotential 0) := by
  have hcont_V : Continuous sgPotential := (contDiff_sgPotential (n := 1)).continuous
  have hderiv : ∀ w : ℝ, HasDerivAt (bogomolnyiSuperpotential sgPotential 0)
      (Real.sqrt (2 * sgPotential w)) w :=
    hasDerivAt_bogomolnyiSuperpotential hcont_V 0
  rw [contDiff_one_iff_deriv]
  refine ⟨fun w ↦ (hderiv w).differentiableAt, ?_⟩
  rw [show deriv (bogomolnyiSuperpotential sgPotential 0) =
      fun w ↦ Real.sqrt (2 * sgPotential w) from funext fun w ↦ (hderiv w).deriv]
  exact Real.continuous_sqrt.comp (continuous_const.mul hcont_V)

private theorem bogomolnyiSuperpotential_sg_two_pi_mul_int (n : ℤ) :
    bogomolnyiSuperpotential sgPotential 0 (2 * Real.pi * (n : ℝ)) = 8 * (n : ℝ) := by
  let f : ℝ → ℝ := fun w ↦ Real.sqrt (2 * sgPotential w)
  have hf_cont : Continuous f :=
    Real.continuous_sqrt.comp (continuous_const.mul (contDiff_sgPotential (n := 1)).continuous)
  have hf_per : ∀ u : ℝ, f (u + 2 * Real.pi) = f u := fun u ↦ by
    dsimp only [f]
    rw [sgPotential_apply, sgPotential_apply, Real.cos_add_two_pi]
  have hf_even : ∀ u : ℝ, f (-u) = f u := fun u ↦ by
    dsimp only [f]
    rw [sgPotential_apply, sgPotential_apply, Real.cos_neg]
  have hnat : ∀ k : ℕ, bogomolnyiSuperpotential sgPotential 0 (2 * Real.pi * (k : ℝ)) =
      8 * (k : ℝ) := by
    intro k
    induction k with
    | zero => simp [bogomolnyiSuperpotential_apply]
    | succ k ih =>
      have hsplit : bogomolnyiSuperpotential sgPotential 0 (2 * Real.pi * (k : ℝ)) +
          ∫ w in (2 * Real.pi * (k : ℝ))..(2 * Real.pi * ((k + 1 : ℕ) : ℝ)), f w =
          bogomolnyiSuperpotential sgPotential 0 (2 * Real.pi * ((k + 1 : ℕ) : ℝ)) := by
        simp only [bogomolnyiSuperpotential_apply]
        exact intervalIntegral.integral_add_adjacent_intervals
          (hf_cont.intervalIntegrable _ _) (hf_cont.intervalIntegrable _ _)
      have hshift :
          (∫ w in (2 * Real.pi * (k : ℝ))..(2 * Real.pi * ((k + 1 : ℕ) : ℝ)), f w) =
            ∫ u in (0 : ℝ)..(2 * Real.pi), f u := by
        have hcomp := intervalIntegral.integral_comp_add_right f (2 * Real.pi * (k : ℝ))
          (a := 0) (b := 2 * Real.pi)
        rw [zero_add, add_comm (2 * Real.pi) (2 * Real.pi * (k : ℝ)),
          show 2 * Real.pi * (k : ℝ) + 2 * Real.pi = 2 * Real.pi * ((k + 1 : ℕ) : ℝ) by
            push_cast; ring] at hcomp
        rw [← hcomp]
        refine intervalIntegral.integral_congr fun u _ ↦ ?_
        have hper_k : ∀ m : ℕ, f (u + 2 * Real.pi * (m : ℝ)) = f u := fun m ↦ by
          induction m with
          | zero => simp
          | succ m ihm =>
            rw [show u + 2 * Real.pi * ((m + 1 : ℕ) : ℝ) =
              (u + 2 * Real.pi * (m : ℝ)) + 2 * Real.pi by push_cast; ring, hf_per, ihm]
        exact hper_k k
      rw [← hsplit, ih, hshift, bogomolnyi_mass_sgPotential]
      push_cast
      ring
  cases n with
  | ofNat k =>
    simpa using hnat k
  | negSucc k =>
    let m : ℕ := k + 1
    have hneg : bogomolnyiSuperpotential sgPotential 0 (-(2 * Real.pi * (m : ℝ))) =
        -bogomolnyiSuperpotential sgPotential 0 (2 * Real.pi * (m : ℝ)) := by
      simp only [bogomolnyiSuperpotential_apply]
      have hcomp := intervalIntegral.integral_comp_neg f (a := (0 : ℝ)) (b := 2 * Real.pi * (m : ℝ))
      simp only [neg_zero, hf_even] at hcomp
      rw [intervalIntegral.integral_symm, hcomp]
    have hcast : (Int.negSucc k : ℝ) = -(m : ℝ) := by
      dsimp only [m]
      rw [Int.cast_negSucc]
    rw [hcast, mul_neg, hneg, hnat m]
    ring

private theorem half_deriv_bogomolnyiSuperpotential_sg_sq (w : ℝ) :
    (1 / 2 : ℝ) * deriv (bogomolnyiSuperpotential sgPotential 0) w ^ 2 = sgPotential w :=
  half_deriv_bogomolnyiSuperpotential_sq (contDiff_sgPotential (n := 1)).continuous
    (sgPotential_nonneg w) 0

/-- **Global Sine–Gordon Bogomol'nyi bound** (eq. \eqref{engtopc}): for any `C¹` field `u`
approaching vacua `2π n₀` as `x → -∞` and `2π n₁` as `x → +∞` with integrable energy and
superpotential cross densities, `E(t) ≥ 8 |N(t)|`. -/
theorem sg_bogomolnyi_bound_topologicalCharge {u : ℝ → ℝ → ℝ} {t : ℝ} {n₀ n₁ : ℤ}
    (hux : ∀ x : ℝ, DifferentiableAt ℝ (fun y ↦ u y t) x)
    (hbot : Filter.Tendsto (fun x ↦ u x t) Filter.atBot (nhds (2 * Real.pi * (n₀ : ℝ))))
    (htop : Filter.Tendsto (fun x ↦ u x t) Filter.atTop (nhds (2 * Real.pi * (n₁ : ℝ))))
    (hux_int : Integrable (fun x ↦ deriv (fun y ↦ u y t) x))
    (hkin : Integrable (fun x ↦ (1 / 2 : ℝ) * deriv (fun s ↦ u x s) t ^ 2))
    (hgrad : Integrable (fun x ↦ (1 / 2 : ℝ) * deriv (fun y ↦ u y t) x ^ 2))
    (hpot : Integrable (fun x ↦ sgPotential (u x t)))
    (hcross : Integrable (fun x ↦
      deriv (bogomolnyiSuperpotential sgPotential 0) (u x t) * deriv (fun y ↦ u y t) x)) :
    8 * |topologicalCharge u t| ≤ totalEnergy sgPotential u t := by
  have hkink := bogomolnyi_kink_bound contDiff_bogomolnyiSuperpotential_sg
    half_deriv_bogomolnyiSuperpotential_sg_sq hux hbot htop hkin hgrad hpot hcross
  have hanti := bogomolnyi_antikink_bound contDiff_bogomolnyiSuperpotential_sg
    half_deriv_bogomolnyiSuperpotential_sg_sq hux hbot htop hkin hgrad hpot hcross
  rw [bogomolnyiSuperpotential_sg_two_pi_mul_int n₁,
    bogomolnyiSuperpotential_sg_two_pi_mul_int n₀] at hkink hanti
  have hN : topologicalCharge u t = (n₁ : ℝ) - (n₀ : ℝ) := by
    rw [topologicalCharge_eq_of_tendsto hux hux_int hbot htop]
    have hpi : 2 * Real.pi ≠ 0 := by positivity
    field_simp
  rw [hN]
  rcases le_total ((n₀ : ℝ)) (n₁ : ℝ) with hle | hge
  · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
    linarith
  · rw [abs_of_nonpos (sub_nonpos.mpr hge)]
    linarith

/-- **Strict Bogomol'nyi inequality for non-static Sine–Gordon fields** (lines 878–880): if
additionally `u_t(·, t)` is continuous and `∃ x, u_t(x, t) ≠ 0`, then
`E(t) > 8 |N(t)|`. -/
theorem sg_bogomolnyi_strict_of_nonstatic {u : ℝ → ℝ → ℝ} {t : ℝ} {n₀ n₁ : ℤ}
    (hux : ∀ x : ℝ, DifferentiableAt ℝ (fun y ↦ u y t) x)
    (hbot : Filter.Tendsto (fun x ↦ u x t) Filter.atBot (nhds (2 * Real.pi * (n₀ : ℝ))))
    (htop : Filter.Tendsto (fun x ↦ u x t) Filter.atTop (nhds (2 * Real.pi * (n₁ : ℝ))))
    (hux_int : Integrable (fun x ↦ deriv (fun y ↦ u y t) x))
    (hkin : Integrable (fun x ↦ (1 / 2 : ℝ) * deriv (fun s ↦ u x s) t ^ 2))
    (hgrad : Integrable (fun x ↦ (1 / 2 : ℝ) * deriv (fun y ↦ u y t) x ^ 2))
    (hpot : Integrable (fun x ↦ sgPotential (u x t)))
    (hcross : Integrable (fun x ↦
      deriv (bogomolnyiSuperpotential sgPotential 0) (u x t) * deriv (fun y ↦ u y t) x))
    (hcont_t : Continuous (fun x ↦ deriv (fun s ↦ u x s) t))
    (hne_t : ∃ x : ℝ, deriv (fun s ↦ u x s) t ≠ 0) :
    8 * |topologicalCharge u t| < totalEnergy sgPotential u t := by
  let W := bogomolnyiSuperpotential sgPotential 0
  have hkin_pos : 0 < ∫ x : ℝ, deriv (fun s ↦ u x s) t ^ 2 := by
    by_contra hle
    push Not at hle
    have hnonneg : 0 ≤ ∫ x : ℝ, deriv (fun s ↦ u x s) t ^ 2 :=
      MeasureTheory.integral_nonneg fun _ ↦ sq_nonneg _
    have hz : (∫ x : ℝ, deriv (fun s ↦ u x s) t ^ 2) = 0 := le_antisymm hle hnonneg
    have hint1 : Integrable (fun x : ℝ ↦ deriv (fun s ↦ u x s) t ^ 2) := by
      simpa [mul_assoc] using hkin.const_mul (2 : ℝ)
    have hae : (fun x : ℝ ↦ deriv (fun s ↦ u x s) t ^ 2) =ᵐ[volume] 0 :=
      (MeasureTheory.integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hint1).mp hz
    have hfn := ((hcont_t.pow 2).ae_eq_iff_eq (μ := volume) continuous_const).mp hae
    rcases hne_t with ⟨x₀, hx₀⟩
    exact hx₀ (sq_eq_zero_iff.mp (congrFun hfn x₀))
  have hN : topologicalCharge u t = (n₁ : ℝ) - (n₀ : ℝ) := by
    rw [topologicalCharge_eq_of_tendsto hux hux_int hbot htop]
    have hpi : 2 * Real.pi ≠ 0 := by positivity
    field_simp
  rw [hN]
  rcases le_total ((n₀ : ℝ)) (n₁ : ℝ) with hle | hge
  · have hsplit := totalEnergy_eq_bogomolnyi_kink_split contDiff_bogomolnyiSuperpotential_sg
      half_deriv_bogomolnyiSuperpotential_sg_sq hux hbot htop hkin hgrad hpot hcross
    rw [bogomolnyiSuperpotential_sg_two_pi_mul_int n₁,
      bogomolnyiSuperpotential_sg_two_pi_mul_int n₀] at hsplit
    have h2 : 0 ≤ ∫ x : ℝ, (deriv (fun y ↦ u y t) x - deriv W (u x t)) ^ 2 :=
      MeasureTheory.integral_nonneg fun _ ↦ sq_nonneg _
    rw [abs_of_nonneg (sub_nonneg.mpr hle), hsplit]
    linarith
  · have hsplit :=
      totalEnergy_eq_bogomolnyi_antikink_split contDiff_bogomolnyiSuperpotential_sg
        half_deriv_bogomolnyiSuperpotential_sg_sq hux hbot htop hkin hgrad hpot hcross
    rw [bogomolnyiSuperpotential_sg_two_pi_mul_int n₁,
      bogomolnyiSuperpotential_sg_two_pi_mul_int n₀] at hsplit
    have h2 : 0 ≤ ∫ x : ℝ, (deriv (fun y ↦ u y t) x + deriv W (u x t)) ^ 2 :=
      MeasureTheory.integral_nonneg fun _ ↦ sq_nonneg _
    rw [abs_of_nonpos (sub_nonpos.mpr hge), hsplit]
    linarith

/-- **Strict two-kink energy bound** (lines 879–880): for `v ∈ (0, 1)` and every `t ∈ ℝ`, the
total energy of the `N = 2` kink–kink collision strictly exceeds the static two-kink threshold:
`E(t) > 16`. -/
theorem sixteen_lt_totalEnergy_sgKinkKink {v : ℝ} (hv : v ∈ Set.Ioo 0 1) (t : ℝ) :
    16 < totalEnergy sgPotential (sgKinkKink v) t := by
  have hv1 : v ∈ Set.Ioo (-1) 1 := ⟨by linarith [hv.1], hv.2⟩
  let γ := lorentzGamma v
  let c := min 1 (v ^ 2)
  have hγ : 0 < γ := lorentzGamma_pos hv1
  have hc : 0 < c := lt_min zero_lt_one (sq_pos_of_pos hv.1)
  let W := bogomolnyiSuperpotential sgPotential 0
  have hW1 := contDiff_bogomolnyiSuperpotential_sg
  have hWV := half_deriv_bogomolnyiSuperpotential_sg_sq
  have hux : ∀ x : ℝ, DifferentiableAt ℝ (fun y ↦ sgKinkKink v y t) x := fun x ↦
    (hasDerivAt_sgKinkKink_x v x t).differentiableAt
  have hbot : Filter.Tendsto (fun x ↦ sgKinkKink v x t) Filter.atBot
      (nhds (2 * Real.pi * ((-1 : ℤ) : ℝ))) := by
    simpa [mul_neg] using tendsto_sgKinkKink_atBot_of_pos hv t
  have htop : Filter.Tendsto (fun x ↦ sgKinkKink v x t) Filter.atTop
      (nhds (2 * Real.pi * ((1 : ℤ) : ℝ))) := by
    simpa using tendsto_sgKinkKink_atTop_of_pos hv t
  have hux_pt : ∀ x : ℝ, deriv (fun y ↦ sgKinkKink v y t) x =
      4 * v * γ * Real.cosh (γ * v * t) * Real.cosh (γ * x) /
        (Real.cosh (γ * v * t) ^ 2 + v ^ 2 * Real.sinh (γ * x) ^ 2) :=
    fun x ↦ (hasDerivAt_sgKinkKink_x v x t).deriv
  have hut_pt : ∀ x : ℝ, deriv (fun s ↦ sgKinkKink v x s) t =
      -4 * v ^ 2 * γ * Real.sinh (γ * x) * Real.sinh (γ * v * t) /
        (Real.cosh (γ * v * t) ^ 2 + v ^ 2 * Real.sinh (γ * x) ^ 2) :=
    fun x ↦ (hasDerivAt_sgKinkKink_t v x t).deriv
  let Cx := 4 * v * γ * Real.cosh (γ * v * t) / c
  have hux_bound : ∀ x : ℝ, |deriv (fun y ↦ sgKinkKink v y t) x| ≤ Cx * (Real.cosh (γ * x))⁻¹ := by
    intro x
    rw [hux_pt x]
    have hnum_nonneg : 0 ≤ 4 * v * γ * Real.cosh (γ * v * t) * Real.cosh (γ * x) := by
      have := hv.1; have := Real.cosh_pos (γ * v * t); have := Real.cosh_pos (γ * x)
      positivity
    have hden_pos : 0 < c * Real.cosh (γ * x) ^ 2 := by
      have := Real.cosh_pos (γ * x); positivity
    rw [abs_of_nonneg (div_nonneg hnum_nonneg (by positivity))]
    calc 4 * v * γ * Real.cosh (γ * v * t) * Real.cosh (γ * x) /
          (Real.cosh (γ * v * t) ^ 2 + v ^ 2 * Real.sinh (γ * x) ^ 2)
        ≤ 4 * v * γ * Real.cosh (γ * v * t) * Real.cosh (γ * x) /
            (c * Real.cosh (γ * x) ^ 2) :=
          div_le_div_of_nonneg_left hnum_nonneg hden_pos (denom_sgKinkKink_ge v x t)
      _ = Cx * (Real.cosh (γ * x))⁻¹ := by
          have hch_ne : Real.cosh (γ * x) ≠ 0 := (Real.cosh_pos _).ne'
          dsimp only [Cx]
          field_simp
  let Ct := 4 * v ^ 2 * γ * |Real.sinh (γ * v * t)| / c
  have hut_bound : ∀ x : ℝ, |deriv (fun s ↦ sgKinkKink v x s) t| ≤ Ct * (Real.cosh (γ * x))⁻¹ := by
    intro x
    rw [hut_pt x, abs_div, abs_mul, abs_mul]
    have hsinh_le : |Real.sinh (γ * x)| ≤ Real.cosh (γ * x) := by
      have hsq : Real.sinh (γ * x) ^ 2 ≤ Real.cosh (γ * x) ^ 2 := by
        linear_combination -Real.cosh_sq_sub_sinh_sq (γ * x)
      have habs : |Real.sinh (γ * x)| ≤ |Real.cosh (γ * x)| := sq_le_sq.mp hsq
      rwa [abs_of_pos (Real.cosh_pos _)] at habs
    have hpref : |-4 * v ^ 2 * γ| = 4 * v ^ 2 * γ := by
      rw [show -4 * v ^ 2 * γ = -(4 * v ^ 2 * γ) by ring, abs_neg,
        abs_of_nonneg (by have := hv.1; positivity)]
    have hden_pos : 0 < c * Real.cosh (γ * x) ^ 2 := by
      have := Real.cosh_pos (γ * x); positivity
    have hden_abs : |Real.cosh (γ * v * t) ^ 2 + v ^ 2 * Real.sinh (γ * x) ^ 2| =
        Real.cosh (γ * v * t) ^ 2 + v ^ 2 * Real.sinh (γ * x) ^ 2 := abs_of_pos (by positivity)
    rw [hpref, hden_abs]
    calc 4 * v ^ 2 * γ * |Real.sinh (γ * x)| * |Real.sinh (γ * v * t)| /
          (Real.cosh (γ * v * t) ^ 2 + v ^ 2 * Real.sinh (γ * x) ^ 2)
        ≤ 4 * v ^ 2 * γ * Real.cosh (γ * x) * |Real.sinh (γ * v * t)| /
            (c * Real.cosh (γ * x) ^ 2) := by
          refine le_trans (div_le_div_of_nonneg_right ?_ (by positivity))
            (div_le_div_of_nonneg_left (by have := hv.1; have := Real.cosh_pos (γ * x); positivity)
              hden_pos (denom_sgKinkKink_ge v x t))
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hsinh_le (by have := hv.1; positivity)) (abs_nonneg _)
      _ = Ct * (Real.cosh (γ * x))⁻¹ := by
          have hch_ne : Real.cosh (γ * x) ≠ 0 := (Real.cosh_pos _).ne'
          dsimp only [Ct]
          field_simp
  have hsech_le_one : ∀ x : ℝ, (Real.cosh (γ * x))⁻¹ ≤ 1 := fun x ↦
    inv_le_one_of_one_le₀ (Real.one_le_cosh _)
  have hkin : Integrable (fun x ↦ (1 / 2 : ℝ) * deriv (fun s ↦ sgKinkKink v x s) t ^ 2) := by
    have hcont : Continuous (fun x ↦ (1 / 2 : ℝ) * deriv (fun s ↦ sgKinkKink v x s) t ^ 2) := by
      simp_rw [hut_pt]
      exact continuous_const.mul ((Continuous.div (by fun_prop) (by fun_prop)
        (fun x ↦ by positivity)).pow 2)
    refine ((integrable_inv_cosh_mul hγ.ne').const_mul ((1 / 2 : ℝ) * Ct ^ 2)).mono'
      hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    have hb := hut_bound x
    have hCt : 0 ≤ Ct := by dsimp only [Ct]; positivity
    have hrhs_nonneg : 0 ≤ Ct * (Real.cosh (γ * x))⁻¹ :=
      mul_nonneg hCt (inv_nonneg.mpr (Real.cosh_pos _).le)
    have hsq : deriv (fun s ↦ sgKinkKink v x s) t ^ 2 ≤ (Ct * (Real.cosh (γ * x))⁻¹) ^ 2 :=
      sq_le_sq.mpr (by rwa [abs_of_nonneg hrhs_nonneg])
    have hs1 := hsech_le_one x
    have hs0 : 0 ≤ (Real.cosh (γ * x))⁻¹ := inv_nonneg.mpr (Real.cosh_pos _).le
    have hpow_le : (Real.cosh (γ * x))⁻¹ ^ 2 ≤ (Real.cosh (γ * x))⁻¹ := by nlinarith
    calc (1 / 2 : ℝ) * deriv (fun s ↦ sgKinkKink v x s) t ^ 2
        ≤ (1 / 2 : ℝ) * (Ct * (Real.cosh (γ * x))⁻¹) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq (by norm_num)
      _ = ((1 / 2 : ℝ) * Ct ^ 2) * (Real.cosh (γ * x))⁻¹ ^ 2 := by ring
      _ ≤ ((1 / 2 : ℝ) * Ct ^ 2) * (Real.cosh (γ * x))⁻¹ :=
          mul_le_mul_of_nonneg_left hpow_le (by positivity)
  have hgrad : Integrable (fun x ↦ (1 / 2 : ℝ) * deriv (fun y ↦ sgKinkKink v y t) x ^ 2) := by
    have hcont : Continuous (fun x ↦ (1 / 2 : ℝ) * deriv (fun y ↦ sgKinkKink v y t) x ^ 2) := by
      simp_rw [hux_pt]
      exact continuous_const.mul ((Continuous.div (by fun_prop) (by fun_prop)
        (fun x ↦ by positivity)).pow 2)
    refine ((integrable_inv_cosh_mul hγ.ne').const_mul ((1 / 2 : ℝ) * Cx ^ 2)).mono'
      hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    have hb := hux_bound x
    have hCx : 0 ≤ Cx := by dsimp only [Cx]; have := hv.1; positivity
    have hrhs_nonneg : 0 ≤ Cx * (Real.cosh (γ * x))⁻¹ :=
      mul_nonneg hCx (inv_nonneg.mpr (Real.cosh_pos _).le)
    have hsq : deriv (fun y ↦ sgKinkKink v y t) x ^ 2 ≤ (Cx * (Real.cosh (γ * x))⁻¹) ^ 2 :=
      sq_le_sq.mpr (by rwa [abs_of_nonneg hrhs_nonneg])
    have hs1 := hsech_le_one x
    have hs0 : 0 ≤ (Real.cosh (γ * x))⁻¹ := inv_nonneg.mpr (Real.cosh_pos _).le
    have hpow_le : (Real.cosh (γ * x))⁻¹ ^ 2 ≤ (Real.cosh (γ * x))⁻¹ := by nlinarith
    calc (1 / 2 : ℝ) * deriv (fun y ↦ sgKinkKink v y t) x ^ 2
        ≤ (1 / 2 : ℝ) * (Cx * (Real.cosh (γ * x))⁻¹) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq (by norm_num)
      _ = ((1 / 2 : ℝ) * Cx ^ 2) * (Real.cosh (γ * x))⁻¹ ^ 2 := by ring
      _ ≤ ((1 / 2 : ℝ) * Cx ^ 2) * (Real.cosh (γ * x))⁻¹ :=
          mul_le_mul_of_nonneg_left hpow_le (by positivity)
  let CV := 8 * v ^ 2 * Real.cosh (γ * v * t) ^ 2 / c ^ 2
  have hpot_bound : ∀ x : ℝ, sgPotential (sgKinkKink v x t) ≤ CV * (Real.cosh (γ * x))⁻¹ ^ 2 := by
    intro x
    rw [sgKinkKink_apply, sgPotential_four_mul_arctan]
    have hB_ne : Real.cosh (γ * v * t) ≠ 0 := (Real.cosh_pos _).ne'
    have hden1 : (v * Real.sinh (γ * x) / Real.cosh (γ * v * t)) ^ 2 + 1 ≠ 0 := by positivity
    have hden2 : Real.cosh (γ * v * t) ^ 2 + v ^ 2 * Real.sinh (γ * x) ^ 2 ≠ 0 := by positivity
    have hrew : 8 * (v * Real.sinh (γ * x) / Real.cosh (γ * v * t)) ^ 2 /
        ((v * Real.sinh (γ * x) / Real.cosh (γ * v * t)) ^ 2 + 1) ^ 2 =
        8 * v ^ 2 * Real.sinh (γ * x) ^ 2 * Real.cosh (γ * v * t) ^ 2 /
          (Real.cosh (γ * v * t) ^ 2 + v ^ 2 * Real.sinh (γ * x) ^ 2) ^ 2 := by
      dsimp only [γ]
      field_simp
      ring
    rw [hrew]
    have hsinh_sq : Real.sinh (γ * x) ^ 2 ≤ Real.cosh (γ * x) ^ 2 := by
      linear_combination -Real.cosh_sq_sub_sinh_sq (γ * x)
    have hden_ge := denom_sgKinkKink_ge v x t
    have hden_sq : (c * Real.cosh (γ * x) ^ 2) ^ 2 ≤
        (Real.cosh (γ * v * t) ^ 2 + v ^ 2 * Real.sinh (γ * x) ^ 2) ^ 2 := by
      have : 0 ≤ c * Real.cosh (γ * x) ^ 2 := by positivity
      nlinarith
    have hc_cosh_pos : 0 < (c * Real.cosh (γ * x) ^ 2) ^ 2 := by
      have := Real.cosh_pos (γ * x); positivity
    have hnum_le : 8 * v ^ 2 * Real.sinh (γ * x) ^ 2 * Real.cosh (γ * v * t) ^ 2 ≤
        8 * v ^ 2 * Real.cosh (γ * x) ^ 2 * Real.cosh (γ * v * t) ^ 2 := by
      have hv2 : 0 ≤ 8 * v ^ 2 := by positivity
      have hc2 : 0 ≤ Real.cosh (γ * v * t) ^ 2 := sq_nonneg _
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsinh_sq hv2) hc2
    calc 8 * v ^ 2 * Real.sinh (γ * x) ^ 2 * Real.cosh (γ * v * t) ^ 2 /
          (Real.cosh (γ * v * t) ^ 2 + v ^ 2 * Real.sinh (γ * x) ^ 2) ^ 2
        ≤ 8 * v ^ 2 * Real.cosh (γ * x) ^ 2 * Real.cosh (γ * v * t) ^ 2 /
            ((c * Real.cosh (γ * x) ^ 2) ^ 2) :=
          le_trans (div_le_div_of_nonneg_right hnum_le (by positivity))
            (div_le_div_of_nonneg_left (by positivity) hc_cosh_pos hden_sq)
      _ = CV * (Real.cosh (γ * x))⁻¹ ^ 2 := by
          have hch_ne : Real.cosh (γ * x) ≠ 0 := (Real.cosh_pos _).ne'
          dsimp only [CV]
          field_simp
  have hcont_fn : Continuous (fun x ↦ sgKinkKink v x t) := by
    rw [show (fun x ↦ sgKinkKink v x t) =
      fun x ↦ 4 * Real.arctan (v * Real.sinh (γ * x) / Real.cosh (γ * v * t)) from rfl]
    fun_prop
  have hpot : Integrable (fun x ↦ sgPotential (sgKinkKink v x t)) := by
    refine ((integrable_inv_cosh_mul hγ.ne').const_mul CV).mono'
      ((contDiff_sgPotential (n := 1)).continuous.comp hcont_fn).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (sgPotential_nonneg _)]
    have hs1 := hsech_le_one x
    have hs0 : 0 ≤ (Real.cosh (γ * x))⁻¹ := inv_nonneg.mpr (Real.cosh_pos _).le
    have hCV : 0 ≤ CV := by dsimp only [CV]; positivity
    have hpow_le : (Real.cosh (γ * x))⁻¹ ^ 2 ≤ (Real.cosh (γ * x))⁻¹ := by nlinarith
    calc sgPotential (sgKinkKink v x t) ≤ CV * (Real.cosh (γ * x))⁻¹ ^ 2 := hpot_bound x
      _ ≤ CV * (Real.cosh (γ * x))⁻¹ := mul_le_mul_of_nonneg_left hpow_le hCV
  have hcross : Integrable (fun x ↦
      deriv W (sgKinkKink v x t) * deriv (fun y ↦ sgKinkKink v y t) x) := by
    have hW_deriv : ∀ w : ℝ, deriv W w = Real.sqrt (2 * sgPotential w) := fun w ↦
      (hasDerivAt_bogomolnyiSuperpotential (contDiff_sgPotential (n := 1)).continuous 0 w).deriv
    have hcont_c : Continuous (fun x ↦
        deriv W (sgKinkKink v x t) * deriv (fun y ↦ sgKinkKink v y t) x) := by
      simp_rw [hW_deriv, hux_pt]
      exact (Real.continuous_sqrt.comp (continuous_const.mul
        ((contDiff_sgPotential (n := 1)).continuous.comp hcont_fn))).mul
        (Continuous.div (by fun_prop) (by fun_prop) (fun x ↦ by positivity))
    refine ((integrable_inv_cosh_mul hγ.ne').const_mul
      (Real.sqrt (2 * CV) * Cx)).mono' hcont_c.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, hW_deriv, abs_of_nonneg (Real.sqrt_nonneg _)]
    have hW_le : Real.sqrt (2 * sgPotential (sgKinkKink v x t)) ≤ Real.sqrt (2 * CV) := by
      refine Real.sqrt_le_sqrt ?_
      have hs1 := hsech_le_one x
      have hs0 : 0 ≤ (Real.cosh (γ * x))⁻¹ := inv_nonneg.mpr (Real.cosh_pos _).le
      have hCV : 0 ≤ CV := by dsimp only [CV]; positivity
      have hpow_le : (Real.cosh (γ * x))⁻¹ ^ 2 ≤ 1 := by nlinarith
      calc 2 * sgPotential (sgKinkKink v x t)
          ≤ 2 * (CV * (Real.cosh (γ * x))⁻¹ ^ 2) := by linarith [hpot_bound x]
        _ ≤ 2 * (CV * 1) := by nlinarith
        _ = 2 * CV := by ring
    calc Real.sqrt (2 * sgPotential (sgKinkKink v x t)) * |deriv (fun y ↦ sgKinkKink v y t) x|
        ≤ Real.sqrt (2 * CV) * (Cx * (Real.cosh (γ * x))⁻¹) :=
          mul_le_mul hW_le (hux_bound x) (abs_nonneg _) (Real.sqrt_nonneg _)
      _ = (Real.sqrt (2 * CV) * Cx) * (Real.cosh (γ * x))⁻¹ := by ring
  have hsplit := totalEnergy_eq_bogomolnyi_kink_split hW1 hWV hux hbot htop hkin hgrad hpot hcross
  rw [bogomolnyiSuperpotential_sg_two_pi_mul_int 1,
    bogomolnyiSuperpotential_sg_two_pi_mul_int (-1)] at hsplit
  have hkin_nonneg : 0 ≤ ∫ x : ℝ, deriv (fun s ↦ sgKinkKink v x s) t ^ 2 :=
    MeasureTheory.integral_nonneg fun _ ↦ sq_nonneg _
  have hbps_cont : Continuous (fun x : ℝ ↦
      (deriv (fun y ↦ sgKinkKink v y t) x - deriv W (sgKinkKink v x t)) ^ 2) := by
    have hW_deriv : ∀ w : ℝ, deriv W w = Real.sqrt (2 * sgPotential w) := fun w ↦
      (hasDerivAt_bogomolnyiSuperpotential (contDiff_sgPotential (n := 1)).continuous 0 w).deriv
    simp_rw [hW_deriv, hux_pt]
    exact ((Continuous.div (by fun_prop) (by fun_prop) (fun x ↦ by positivity)).sub
      (Real.continuous_sqrt.comp (continuous_const.mul
        ((contDiff_sgPotential (n := 1)).continuous.comp hcont_fn)))).pow 2
  have hbps_pos :
      0 < ∫ x : ℝ, (deriv (fun y ↦ sgKinkKink v y t) x - deriv W (sgKinkKink v x t)) ^ 2 := by
    by_contra hle
    push Not at hle
    have hnonneg :
        0 ≤ ∫ x : ℝ, (deriv (fun y ↦ sgKinkKink v y t) x - deriv W (sgKinkKink v x t)) ^ 2 :=
      MeasureTheory.integral_nonneg fun _ ↦ sq_nonneg _
    have hz :
        (∫ x : ℝ, (deriv (fun y ↦ sgKinkKink v y t) x - deriv W (sgKinkKink v x t)) ^ 2) = 0 :=
      le_antisymm hle hnonneg
    have hbps_int : Integrable (fun x : ℝ ↦
        (deriv (fun y ↦ sgKinkKink v y t) x - deriv W (sgKinkKink v x t)) ^ 2) := by
      have heq :
          (fun x : ℝ ↦ (deriv (fun y ↦ sgKinkKink v y t) x - deriv W (sgKinkKink v x t)) ^ 2) =
          fun x : ℝ ↦ 2 * ((1 / 2 : ℝ) * deriv (fun y ↦ sgKinkKink v y t) x ^ 2 -
            deriv W (sgKinkKink v x t) * deriv (fun y ↦ sgKinkKink v y t) x +
            sgPotential (sgKinkKink v x t)) := by
        ext x; rw [← hWV (sgKinkKink v x t)]; ring
      rw [heq]
      exact ((hgrad.sub hcross).add hpot).const_mul 2
    have hae : (fun x : ℝ ↦
        (deriv (fun y ↦ sgKinkKink v y t) x - deriv W (sgKinkKink v x t)) ^ 2) =ᵐ[volume] 0 :=
      (MeasureTheory.integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hbps_int).mp hz
    have hfn := (hbps_cont.ae_eq_iff_eq (μ := volume) continuous_const).mp hae
    have h0 := sq_eq_zero_iff.mp (congrFun hfn 0)
    have hW0 : deriv W (sgKinkKink v 0 t) = 0 := by
      rw [(hasDerivAt_bogomolnyiSuperpotential (contDiff_sgPotential (n :=
        1)).continuous 0 _).deriv]
      simp [sgKinkKink_apply, sgPotential_apply]
    rw [hW0, sub_zero, hux_pt 0] at h0
    simp only [mul_zero, Real.sinh_zero, zero_pow (by decide : 2 ≠ 0), add_zero, Real.cosh_zero,
      mul_one] at h0
    have hnum_pos : 0 < 4 * v * γ * Real.cosh (γ * v * t) := by
      have := hv.1; have := Real.cosh_pos (γ * v * t); positivity
    have hden_pos : 0 < Real.cosh (γ * v * t) ^ 2 := by
      have := Real.cosh_pos (γ * v * t); positivity
    exact (div_pos hnum_pos hden_pos).ne' h0
  rw [hsplit]
  push_cast
  linarith

/-- Repulsive kink–kink interaction energy `E_int(R) = 32 exp(-R)` (Section 5.1.1, eq. (882)). -/
def sgKinkKinkInteractionEnergy (R : ℝ) : ℝ :=
  32 * Real.exp (-R)

theorem sgKinkKinkInteractionEnergy_def (R : ℝ) :
    sgKinkKinkInteractionEnergy R = 32 * Real.exp (-R) := (rfl)

@[simp]
theorem sgKinkKinkInteractionEnergy_apply (R : ℝ) :
    sgKinkKinkInteractionEnergy R = 32 * Real.exp (-R) := (rfl)

/-- Repulsive kink–kink interaction force `F(R) = -32 exp(-R)` (Section 5.1.1, line 880). -/
def sgKinkKinkForce (R : ℝ) : ℝ :=
  -32 * Real.exp (-R)

theorem sgKinkKinkForce_def (R : ℝ) :
    sgKinkKinkForce R = -32 * Real.exp (-R) := (rfl)

@[simp]
theorem sgKinkKinkForce_apply (R : ℝ) :
    sgKinkKinkForce R = -32 * Real.exp (-R) := (rfl)

/-- Derivative relation `dE_int / dR = F(R) = -32 exp(-R)`. -/
theorem hasDerivAt_sgKinkKinkInteractionEnergy (R : ℝ) :
    HasDerivAt sgKinkKinkInteractionEnergy (sgKinkKinkForce R) R := by
  have hfn : sgKinkKinkInteractionEnergy = fun r : ℝ ↦ 32 * Real.exp (-r) :=
    funext sgKinkKinkInteractionEnergy_def
  rw [hfn, sgKinkKinkForce_apply]
  convert ((hasDerivAt_neg R).exp.const_mul (32 : ℝ)) using 1
  ring

theorem sgKinkKinkInteractionEnergy_pos (R : ℝ) : 0 < sgKinkKinkInteractionEnergy R := by
  rw [sgKinkKinkInteractionEnergy_apply]
  positivity

theorem sgKinkKinkForce_neg (R : ℝ) : sgKinkKinkForce R < 0 := by
  rw [sgKinkKinkForce_apply]
  have : 0 < Real.exp (-R) := Real.exp_pos (-R)
  linarith

end KinkKinkCollision

/-! ### Section 5.1.2: Kink–Antikink Collision and Interaction Energy -/

section KinkAntikinkCollision

/-- Exact Sine–Gordon kink–antikink scattering solution (eq. \eqref{kasol}):
`u(x, t) = 4 arctan(v cosh(γ x) / sinh(γ v t))`. -/
def sgKinkAntikink (v x t : ℝ) : ℝ :=
  4 * Real.arctan (v * Real.cosh (lorentzGamma v * x) / Real.sinh (lorentzGamma v * v * t))

theorem sgKinkAntikink_def (v x t : ℝ) :
    sgKinkAntikink v x t =
      4 * Real.arctan (v * Real.cosh (lorentzGamma v * x) / Real.sinh (lorentzGamma v * v * t)) :=
  (rfl)

@[simp]
theorem sgKinkAntikink_apply (v x t : ℝ) :
    sgKinkAntikink v x t =
      4 * Real.arctan (v * Real.cosh (lorentzGamma v * x) / Real.sinh (lorentzGamma v * v * t)) :=
  (rfl)

/-- Even spatial reflection symmetry `u(-x, t) = u(x, t)` of the kink–antikink collision. -/
theorem sgKinkAntikink_space_even (v x t : ℝ) :
    sgKinkAntikink v (-x) t = sgKinkAntikink v x t := by
  simp [sgKinkAntikink_apply, Real.cosh_neg]

/-- Odd time-reversal symmetry `u(x, -t) = -u(x, t)` of the kink–antikink collision. -/
theorem sgKinkAntikink_time_odd (v x t : ℝ) :
    sgKinkAntikink v x (-t) = -sgKinkAntikink v x t := by
  simp [sgKinkAntikink_apply, Real.sinh_neg, div_neg, Real.arctan_neg]

/-- **Kink–antikink PDE theorem** (Section 5.1.2, lines 918–939): for `v ∈ (-1, 1)` with `v ≠ 0`,
`sgKinkAntikink v` is a classical solution of the Sine–Gordon equation on `{ (x, t) | t ≠ 0 }`. -/
theorem isSineGordonSolOn_sgKinkAntikink {v : ℝ} (hv : v ∈ Set.Ioo (-1) 1) (hv0 : v ≠ 0) :
    IsSineGordonSolOn { p : ℝ × ℝ | p.2 ≠ 0 } (sgKinkAntikink v) := by
  let γ := lorentzGamma v
  have hγ0 : γ ≠ 0 := lorentzGamma_ne_zero hv
  let F : ℝ → ℝ := fun x ↦ v * Real.cosh (γ * x)
  let G : ℝ → ℝ := fun t ↦ Real.sinh (γ * v * t)
  have hF : ContDiff ℝ 2 F := by
    dsimp only [F]
    fun_prop
  have hG : ContDiff ℝ 2 G := by
    dsimp only [G]
    fun_prop
  have hF_d1 : ∀ x : ℝ, deriv F x = v * γ * Real.sinh (γ * x) := fun x ↦ by
    have h1 : HasDerivAt (fun y : ℝ ↦ v * Real.cosh (γ * y)) (v * (Real.sinh (γ * x) * γ)) x := by
      simpa [Function.comp_def] using
        ((Real.hasDerivAt_cosh (γ * x)).comp x ((hasDerivAt_id' x).const_mul γ)).const_mul v
    rw [h1.deriv]
    ring
  have hF_d2 : ∀ x : ℝ, deriv (deriv F) x = γ ^ 2 * F x := fun x ↦ by
    rw [funext hF_d1]
    have h2 : HasDerivAt (fun y : ℝ ↦ v * γ * Real.sinh (γ * y))
        (v * γ * (Real.cosh (γ * x) * γ)) x := by
      simpa [Function.comp_def] using
        ((Real.hasDerivAt_sinh (γ * x)).comp x ((hasDerivAt_id' x).const_mul γ)).const_mul (v * γ)
    rw [h2.deriv]
    dsimp only [F]
    ring
  have hG_d1 : ∀ t : ℝ, deriv G t = γ * v * Real.cosh (γ * v * t) := fun t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ Real.sinh (γ * v * s))
        (Real.cosh (γ * v * t) * (γ * v)) t := by
      simpa [Function.comp_def] using
        (Real.hasDerivAt_sinh (γ * v * t)).comp t ((hasDerivAt_id' t).const_mul (γ * v))
    rw [h1.deriv]
    ring
  have hG_d2 : ∀ t : ℝ, deriv (deriv G) t = (γ * v) ^ 2 * G t := fun t ↦ by
    rw [funext hG_d1]
    have h2 : HasDerivAt (fun s : ℝ ↦ γ * v * Real.cosh (γ * v * s))
        (γ * v * (Real.sinh (γ * v * t) * (γ * v))) t := by
      simpa [Function.comp_def] using
        ((Real.hasDerivAt_cosh (γ * v * t)).comp t
          ((hasDerivAt_id' t).const_mul (γ * v))).const_mul (γ * v)
    rw [h2.deriv]
    dsimp only [G]
    ring
  have hsol := isSineGordonSolOn_sgSeparatedAnsatz hF hG fun x t _ ↦ by
    rw [hF_d1 x, hF_d2 x, hG_d1 t, hG_d2 t]
    have hch1 := Real.cosh_sq_sub_sinh_sq (γ * x)
    have hch2 := Real.cosh_sq_sub_sinh_sq (γ * v * t)
    have hlor := lorentzGamma_sq_sub_mul_sq hv
    dsimp only [F, G]
    linear_combination
      2 * (v * Real.cosh (γ * x)) * Real.sinh (γ * v * t) * (v * γ) ^ 2 * (hch1 - hch2) +
      (v * Real.cosh (γ * x)) * Real.sinh (γ * v * t) *
        (Real.sinh (γ * v * t) ^ 2 - (v * Real.cosh (γ * x)) ^ 2) * hlor
  have hdom : { p : ℝ × ℝ | G p.2 ≠ 0 } = { p : ℝ × ℝ | p.2 ≠ 0 } := by
    ext p
    simp [G, hγ0, hv0]
  have hfn : sgSeparatedAnsatz F G = sgKinkAntikink v := by
    ext x t
    rfl
  rw [hdom, hfn] at hsol
  exact hsol

private theorem v_div_sinh_pos_iff {v t : ℝ} (hv : v ∈ Set.Ioo (-1) 1) (hv0 : v ≠ 0) (ht : t ≠ 0) :
    0 < v / Real.sinh (lorentzGamma v * v * t) ↔ 0 < t := by
  have hγ : 0 < lorentzGamma v := lorentzGamma_pos hv
  rcases lt_or_gt_of_ne hv0 with hv_neg | hv_pos
  · constructor
    · intro hdiv
      by_contra htle
      push Not at htle
      have ht_neg : t < 0 := lt_of_le_of_ne htle ht
      have harg_pos : 0 < lorentzGamma v * v * t := mul_pos_of_neg_of_neg
        (mul_neg_of_pos_of_neg hγ hv_neg) ht_neg
      have hsinh_pos : 0 < Real.sinh (lorentzGamma v * v * t) := Real.sinh_pos_iff.mpr harg_pos
      linarith [div_neg_of_neg_of_pos hv_neg hsinh_pos]
    · intro ht_pos
      have harg_neg : lorentzGamma v * v * t < 0 := mul_neg_of_neg_of_pos
        (mul_neg_of_pos_of_neg hγ hv_neg) ht_pos
      have hsinh_neg : Real.sinh (lorentzGamma v * v * t) < 0 := Real.sinh_neg_iff.mpr harg_neg
      exact div_pos_of_neg_of_neg hv_neg hsinh_neg
  · constructor
    · intro hdiv
      by_contra htle
      push Not at htle
      have ht_neg : t < 0 := lt_of_le_of_ne htle ht
      have harg_neg : lorentzGamma v * v * t < 0 := mul_neg_of_pos_of_neg
        (mul_pos hγ hv_pos) ht_neg
      have hsinh_neg : Real.sinh (lorentzGamma v * v * t) < 0 := Real.sinh_neg_iff.mpr harg_neg
      linarith [div_neg_of_pos_of_neg hv_pos hsinh_neg]
    · intro ht_pos
      have harg_pos : 0 < lorentzGamma v * v * t := mul_pos (mul_pos hγ hv_pos) ht_pos
      have hsinh_pos : 0 < Real.sinh (lorentzGamma v * v * t) := Real.sinh_pos_iff.mpr harg_pos
      exact div_pos hv_pos hsinh_pos

/-- Left spatial asymptotic limit of `sgKinkAntikink v x t` as `x → -∞`: `2π` for `t > 0` and
`-2π` for `t < 0`. -/
theorem tendsto_sgKinkAntikink_atBot {v t : ℝ} (hv : v ∈ Set.Ioo (-1) 1) (hv0 : v ≠ 0)
    (ht : t ≠ 0) :
    Filter.Tendsto (fun x ↦ sgKinkAntikink v x t) Filter.atBot
      (nhds (if 0 < t then 2 * Real.pi else -2 * Real.pi)) := by
  let γ := lorentzGamma v
  have hγ : 0 < γ := lorentzGamma_pos hv
  have hcosh : Filter.Tendsto (fun x ↦ Real.cosh (γ * x)) Filter.atBot Filter.atTop :=
    Real.tendsto_cosh_atBot.comp (Filter.tendsto_id.const_mul_atBot hγ)
  have heq : (fun x ↦ v * Real.cosh (γ * x) / Real.sinh (γ * v * t)) =
      fun x ↦ (v / Real.sinh (γ * v * t)) * Real.cosh (γ * x) := by ext x; ring
  split_ifs with ht_pos
  · have hc : 0 < v / Real.sinh (γ * v * t) := (v_div_sinh_pos_iff hv hv0 ht).mpr ht_pos
    have harg : Filter.Tendsto
        (fun x ↦ v * Real.cosh (γ * x) / Real.sinh (γ * v * t)) Filter.atBot Filter.atTop := by
      rw [heq]; exact hcosh.const_mul_atTop hc
    have hatan := ((Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp harg).const_mul 4
    rw [show 4 * (Real.pi / 2) = 2 * Real.pi by ring] at hatan
    simpa [sgKinkAntikink_apply, Function.comp_def] using hatan
  · have hc_not_pos : ¬ 0 < v / Real.sinh (γ * v * t) := by
      rwa [v_div_sinh_pos_iff hv hv0 ht]
    have hc_ne : v / Real.sinh (γ * v * t) ≠ 0 :=
      div_ne_zero hv0 (Real.sinh_ne_zero.mpr (mul_ne_zero (mul_ne_zero hγ.ne' hv0) ht))
    have hc : v / Real.sinh (γ * v * t) < 0 := lt_of_le_of_ne (not_lt.mp hc_not_pos) hc_ne
    have harg : Filter.Tendsto
        (fun x ↦ v * Real.cosh (γ * x) / Real.sinh (γ * v * t)) Filter.atBot Filter.atBot := by
      rw [heq]; exact hcosh.const_mul_atTop_of_neg hc
    have hatan := ((Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp harg).const_mul 4
    rw [show 4 * -(Real.pi / 2) = -2 * Real.pi by ring] at hatan
    simpa [sgKinkAntikink_apply, Function.comp_def] using hatan

/-- Right spatial asymptotic limit of `sgKinkAntikink v x t` as `x → +∞`, equal to the left
limit (`2π` for `t > 0`, `-2π` for `t < 0`). -/
theorem tendsto_sgKinkAntikink_atTop {v t : ℝ} (hv : v ∈ Set.Ioo (-1) 1) (hv0 : v ≠ 0)
    (ht : t ≠ 0) :
    Filter.Tendsto (fun x ↦ sgKinkAntikink v x t) Filter.atTop
      (nhds (if 0 < t then 2 * Real.pi else -2 * Real.pi)) := by
  have hbot := tendsto_sgKinkAntikink_atBot hv hv0 ht
  have heq : (fun x ↦ sgKinkAntikink v x t) = fun x ↦ sgKinkAntikink v (-x) t :=
    funext fun x ↦ (sgKinkAntikink_space_even v x t).symm
  rw [heq]
  exact hbot.comp Filter.tendsto_neg_atTop_atBot

private theorem hasDerivAt_sgKinkAntikink_x (v x t : ℝ)
    (hB : Real.sinh (lorentzGamma v * v * t) ≠ 0) :
    HasDerivAt (fun y ↦ sgKinkAntikink v y t)
      (4 * v * lorentzGamma v * Real.sinh (lorentzGamma v * v * t) *
        Real.sinh (lorentzGamma v * x) /
        (Real.sinh (lorentzGamma v * v * t) ^ 2 +
          v ^ 2 * Real.cosh (lorentzGamma v * x) ^ 2)) x := by
  let γ := lorentzGamma v
  let B := Real.sinh (γ * v * t)
  have h1 : HasDerivAt (fun y : ℝ ↦ v * Real.cosh (γ * y) / B)
      (v * (Real.sinh (γ * x) * γ) / B) x := by
    have hc : HasDerivAt (fun y : ℝ ↦ v * Real.cosh (γ * y)) (v * (Real.sinh (γ * x) * γ)) x := by
      simpa [Function.comp_def] using
        ((Real.hasDerivAt_cosh (γ * x)).comp x ((hasDerivAt_id' x).const_mul γ)).const_mul v
    exact hc.div_const B
  have hatan := (h1.arctan).const_mul 4
  have hfn : (fun y ↦ 4 * Real.arctan (v * Real.cosh (γ * y) / B)) =
      fun y ↦ sgKinkAntikink v y t := funext fun y ↦ (sgKinkAntikink_def v y t).symm
  rw [hfn] at hatan
  refine hatan.congr_deriv ?_
  have hden : B ^ 2 + v ^ 2 * Real.cosh (γ * x) ^ 2 ≠ 0 := by positivity
  have h1_eq : 1 + (v * Real.cosh (γ * x) / B) ^ 2 =
      (B ^ 2 + v ^ 2 * Real.cosh (γ * x) ^ 2) / B ^ 2 := by
    rw [div_pow, one_add_div (pow_ne_zero 2 hB), mul_pow]
  rw [h1_eq, one_div_div, div_mul_div_comm, mul_div_assoc',
    div_eq_div_iff (mul_ne_zero hden hB) hden]
  ring

/-- **Topological charge of the Sine–Gordon kink–antikink solution**: for `v ∈ (-1, 1)` with
`v ≠ 0` and `t ≠ 0`, `N = 0`. -/
theorem topologicalCharge_sgKinkAntikink {v t : ℝ} (hv : v ∈ Set.Ioo (-1) 1)
    (hv0 : v ≠ 0) (ht : t ≠ 0) :
    topologicalCharge (sgKinkAntikink v) t = 0 := by
  let γ := lorentzGamma v
  have hγ : 0 < γ := lorentzGamma_pos hv
  have hB : Real.sinh (γ * v * t) ≠ 0 :=
    Real.sinh_ne_zero.mpr (mul_ne_zero (mul_ne_zero hγ.ne' hv0) ht)
  have hderiv_eq : (fun x : ℝ ↦ deriv (fun y ↦ sgKinkAntikink v y t) x) =
      fun x ↦ 4 * v * γ * Real.sinh (γ * v * t) * Real.sinh (γ * x) /
        (Real.sinh (γ * v * t) ^ 2 + v ^ 2 * Real.cosh (γ * x) ^ 2) :=
    funext fun x ↦ (hasDerivAt_sgKinkAntikink_x v x t hB).deriv
  have hint : Integrable (fun x ↦ deriv (fun y ↦ sgKinkAntikink v y t) x) := by
    rw [hderiv_eq]
    let C := 4 * |v| * γ * |Real.sinh (γ * v * t)| / v ^ 2
    have hcont : Continuous (fun x : ℝ ↦
        4 * v * γ * Real.sinh (γ * v * t) * Real.sinh (γ * x) /
          (Real.sinh (γ * v * t) ^ 2 + v ^ 2 * Real.cosh (γ * x) ^ 2)) := by
      refine Continuous.div ?_ ?_ (fun x ↦ by positivity) <;> fun_prop
    refine ((integrable_inv_cosh_mul hγ.ne').const_mul C).mono' hcont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_mul, abs_mul, abs_mul]
    have hsinh_le : |Real.sinh (γ * x)| ≤ Real.cosh (γ * x) := by
      have hsq : Real.sinh (γ * x) ^ 2 ≤ Real.cosh (γ * x) ^ 2 := by
        linear_combination -Real.cosh_sq_sub_sinh_sq (γ * x)
      have habs : |Real.sinh (γ * x)| ≤ |Real.cosh (γ * x)| := sq_le_sq.mp hsq
      rwa [abs_of_pos (Real.cosh_pos _)] at habs
    have hden_ge : v ^ 2 * Real.cosh (γ * x) ^ 2 ≤
        Real.sinh (γ * v * t) ^ 2 + v ^ 2 * Real.cosh (γ * x) ^ 2 := by
      linarith [sq_nonneg (Real.sinh (γ * v * t))]
    have hden_pos : 0 < v ^ 2 * Real.cosh (γ * x) ^ 2 := by
      have := sq_pos_of_ne_zero hv0; have := Real.cosh_pos (γ * x); positivity
    have hden_abs : |Real.sinh (γ * v * t) ^ 2 + v ^ 2 * Real.cosh (γ * x) ^ 2| =
        Real.sinh (γ * v * t) ^ 2 + v ^ 2 * Real.cosh (γ * x) ^ 2 := abs_of_pos (by positivity)
    rw [hden_abs, show |(4 : ℝ)| = 4 by norm_num, abs_of_pos hγ]
    calc 4 * |v| * γ * |Real.sinh (γ * v * t)| * |Real.sinh (γ * x)| /
          (Real.sinh (γ * v * t) ^ 2 + v ^ 2 * Real.cosh (γ * x) ^ 2)
        ≤ 4 * |v| * γ * |Real.sinh (γ * v * t)| * Real.cosh (γ * x) /
            (v ^ 2 * Real.cosh (γ * x) ^ 2) := by
          refine le_trans (div_le_div_of_nonneg_right ?_ (by positivity))
            (div_le_div_of_nonneg_left (by have := Real.cosh_pos (γ * x); positivity)
              hden_pos hden_ge)
          exact mul_le_mul_of_nonneg_left hsinh_le (by positivity)
      _ = C * (Real.cosh (γ * x))⁻¹ := by
          have hch_ne : Real.cosh (γ * x) ≠ 0 := (Real.cosh_pos _).ne'
          dsimp only [C]
          field_simp
  rw [topologicalCharge_eq_of_tendsto
    (fun x ↦ (hasDerivAt_sgKinkAntikink_x v x t hB).differentiableAt) hint
    (tendsto_sgKinkAntikink_atBot hv hv0 ht) (tendsto_sgKinkAntikink_atTop hv hv0 ht)]
  simp

/-- Instantaneous right-hand limit `lim_{t → 0+} sgKinkAntikink v x t = 2π` for `v ∈ (0, 1)`. -/
theorem tendsto_sgKinkAntikink_t_zero_right {v : ℝ} (hv : v ∈ Set.Ioo 0 1) (x : ℝ) :
    Filter.Tendsto (fun t ↦ sgKinkAntikink v x t) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (2 * Real.pi)) := by
  have hv1 : v ∈ Set.Ioo (-1) 1 := ⟨by linarith [hv.1], hv.2⟩
  let γ := lorentzGamma v
  have hγ : 0 < γ := lorentzGamma_pos hv1
  have hlin : Filter.Tendsto (fun t ↦ γ * v * t) (nhdsWithin 0 (Set.Ioi 0))
      (nhdsWithin 0 (Set.Ioi 0)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have : Filter.Tendsto (fun t : ℝ ↦ γ * v * t) (nhds 0) (nhds (γ * v * 0)) :=
        (continuous_const.mul continuous_id).continuousAt
      rw [mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      have := hv.1
      change 0 < γ * v * t
      positivity
  have hsinh : Filter.Tendsto (fun t ↦ Real.sinh (γ * v * t)) (nhdsWithin 0 (Set.Ioi 0))
      (nhdsWithin 0 (Set.Ioi 0)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have h0 : Filter.Tendsto Real.sinh (nhds 0) (nhds (Real.sinh 0)) :=
        Real.continuous_sinh.continuousAt
      rw [Real.sinh_zero] at h0
      exact h0.comp (tendsto_nhdsWithin_iff.mp hlin).1
    · filter_upwards [(tendsto_nhdsWithin_iff.mp hlin).2] with t ht
      exact Real.sinh_pos_iff.mpr ht
  have hinv : Filter.Tendsto (fun t ↦ (Real.sinh (γ * v * t))⁻¹) (nhdsWithin 0 (Set.Ioi 0))
      Filter.atTop :=
    tendsto_inv_nhdsGT_zero.comp hsinh
  have hnum_pos : 0 < v * Real.cosh (γ * x) := mul_pos hv.1 (Real.cosh_pos _)
  have harg : Filter.Tendsto (fun t ↦ v * Real.cosh (γ * x) / Real.sinh (γ * v * t))
      (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
    have heq : (fun t ↦ v * Real.cosh (γ * x) / Real.sinh (γ * v * t)) =
        fun t ↦ (v * Real.cosh (γ * x)) * (Real.sinh (γ * v * t))⁻¹ := by ext t; ring
    rw [heq]
    exact hinv.const_mul_atTop hnum_pos
  have hatan := ((Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp harg).const_mul 4
  rw [show 4 * (Real.pi / 2) = 2 * Real.pi by ring] at hatan
  simpa [sgKinkAntikink_apply, Function.comp_def] using hatan

/-- Instantaneous left-hand limit `lim_{t → 0-} sgKinkAntikink v x t = -2π` for `v ∈ (0, 1)`. -/
theorem tendsto_sgKinkAntikink_t_zero_left {v : ℝ} (hv : v ∈ Set.Ioo 0 1) (x : ℝ) :
    Filter.Tendsto (fun t ↦ sgKinkAntikink v x t) (nhdsWithin 0 (Set.Iio 0))
      (nhds (-2 * Real.pi)) := by
  have hright := (tendsto_sgKinkAntikink_t_zero_right hv x).neg
  rw [show -(2 * Real.pi) = -2 * Real.pi by ring] at hright
  have hneg_map : Filter.Tendsto (fun t : ℝ ↦ -t) (nhdsWithin 0 (Set.Iio 0))
      (nhdsWithin 0 (Set.Ioi 0)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have : Filter.Tendsto (fun t : ℝ ↦ -t) (nhds 0) (nhds (-0)) :=
        continuous_neg.continuousAt
      rw [neg_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t (ht : t < 0)
      change 0 < -t
      linarith
  have heq : (fun t ↦ sgKinkAntikink v x t) = fun t ↦ -sgKinkAntikink v x (-t) :=
    funext fun t ↦ by rw [sgKinkAntikink_time_odd, neg_neg]
  rw [heq]
  exact hright.comp hneg_map

/-- Attractive kink–antikink interaction energy `E_int(R) = -32 exp(-R)`
(Section 5.1.2, eq. (950)). -/
def sgKinkAntikinkInteractionEnergy (R : ℝ) : ℝ :=
  -32 * Real.exp (-R)

theorem sgKinkAntikinkInteractionEnergy_def (R : ℝ) :
    sgKinkAntikinkInteractionEnergy R = -32 * Real.exp (-R) := (rfl)

@[simp]
theorem sgKinkAntikinkInteractionEnergy_apply (R : ℝ) :
    sgKinkAntikinkInteractionEnergy R = -32 * Real.exp (-R) := (rfl)

/-- Attractive kink–antikink interaction force `F(R) = 32 exp(-R)`
(Section 5.1.2, line 948). -/
def sgKinkAntikinkForce (R : ℝ) : ℝ :=
  32 * Real.exp (-R)

theorem sgKinkAntikinkForce_def (R : ℝ) :
    sgKinkAntikinkForce R = 32 * Real.exp (-R) := (rfl)

@[simp]
theorem sgKinkAntikinkForce_apply (R : ℝ) :
    sgKinkAntikinkForce R = 32 * Real.exp (-R) := (rfl)

/-- Derivative relation `dE_int / dR = F(R) = 32 exp(-R)`. -/
theorem hasDerivAt_sgKinkAntikinkInteractionEnergy (R : ℝ) :
    HasDerivAt sgKinkAntikinkInteractionEnergy (sgKinkAntikinkForce R) R := by
  have hfn : sgKinkAntikinkInteractionEnergy = fun r : ℝ ↦ -32 * Real.exp (-r) :=
    funext sgKinkAntikinkInteractionEnergy_def
  rw [hfn, sgKinkAntikinkForce_apply]
  convert ((hasDerivAt_neg R).exp.const_mul (-32 : ℝ)) using 1
  ring

theorem sgKinkAntikinkInteractionEnergy_neg (R : ℝ) : sgKinkAntikinkInteractionEnergy R < 0 := by
  rw [sgKinkAntikinkInteractionEnergy_apply]
  have : 0 < Real.exp (-R) := Real.exp_pos (-R)
  linarith

theorem sgKinkAntikinkForce_pos (R : ℝ) : 0 < sgKinkAntikinkForce R := by
  rw [sgKinkAntikinkForce_apply]
  positivity

end KinkAntikinkCollision

end Papers.arxiv_2103_12916
