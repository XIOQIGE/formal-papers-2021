module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julia Cen, Francisco Correa, Andreas Fring,
   Takanobu Taira, "Stability in integrable nonlocal nonlinear equations", arXiv:2112.12206
   (v1), https://arxiv.org/abs/2112.12206, DOI: https://doi.org/10.1016/j.physleta.2022.128060.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# Nonlocal Hirota Hamiltonian and Linear Stability Reduction

Formalization of Section 2 and Section 2.1 of Julia Cen, Francisco Correa, Andreas Fring, and
Takanobu Taira, *Stability in integrable nonlocal nonlinear equations* (`arXiv:2112.12206v1`),
covering the nonlocal Hirota equation with parity-conjugated fields, its nonlocal nonlinear
Schrödinger (`NLS`) limit, conserved nonlocal charges, complex parity-invariant Hamiltonian density,
Euler–Lagrange functional variations, linear perturbation expansion, and reduction to
Sturm–Liouville and cubic NLS spectral equations.

## Main declarations

* `dxC`, `dxC2`, `dxC3`, `dtC`, `paritySpace`, `parityConj`, `IsComplexParityInvariant`:
  space-time differential and parity conjugation operators with chain rules `dxC_parityConj`,
  `dxC2_parityConj`, `dxC3_parityConj`, and `dtC_parityConj`.
* `hirotaResidual`, `IsHirotaSol`, `hirotaResidual_eq_zero_iff`, `hirotaResidual_nls`,
  `parityConj_hirotaResidual`: the nonlocal Hirota PDE, its `δ = 0` nonlocal NLS reduction,
  and its complex parity conjugate.
* `chargeDensity0`, `chargeDensity1`, `chargeDensity2`, `chargeDensity3`,
  `nonlocalCharge0`, `nonlocalCharge1`, `nonlocalCharge2`, `nonlocalCharge3`,
  `nonlocalCharge_parityConj`, `hirotaHamDensityCharges`, `hirotaHamDensity`, `hirotaEnergy`,
  `hirotaHamDensityCharges_eq`, `isComplexParityInvariant_hirotaHamDensity`,
  `starRingEnd_hirotaEnergy`, `hirotaEnergy_im_eq_zero`: nonlocal charges, equivalence of the
  charge-density and explicit Hamiltonian forms, and complex parity invariance and reality of
  the Hamiltonian energy.
* `eulerLagrange3`, `hirotaHamJet`, `eulerLagrange_parityConj_hirotaHam`,
  `eulerLagrange_field_hirotaHam`, `eulerLagrange_parityConj_hirotaHam_iff`,
  `eulerLagrange_field_hirotaHam_iff`: third-order Euler–Lagrange variations yielding the
  nonlocal Hirota equation and its complex parity conjugate.
* `hirotaLinResidual`, `IsHirotaLinSol`, `hirotaResidual_add_smul`, `coordZ`, `coordZBar`,
  `coordZ_add_coordZBar`, `coordZ_sub_coordZBar`, `cexp_coordZBar_sub_coordZ`, `aux1`, `aux2`,
  `wronskian`, `parityConj_ansatz`, `hirotaLinResidual_ansatz`, `deriv_aux1_add_aux2`,
  `isHirotaLinSol_of_sturmLiouville`, `isHirotaLinSol_of_cubicNLS`: linear perturbation equation,
  characteristic coordinates, ansatz factorization, Wronskian identity, and reductions to the
  Sturm–Liouville and cubic NLS equations.

## Source correspondence

* `NonlocalStability.tex` (`arXiv:2112.12206v1`, lines 63–157):
  - Section 2, eq. (`\ref{new1}`): `hirotaResidual`, `IsHirotaSol`, `hirotaResidual_eq_zero_iff`,
    `hirotaResidual_nls`, `parityConj_hirotaResidual`.
  - Section 2, eqs. (`\ref{charges}`)–(`\ref{Ham1}`): `chargeDensity0`..`chargeDensity3`,
    `nonlocalCharge0`..`nonlocalCharge3`, `nonlocalCharge_parityConj`, `hirotaHamDensityCharges`,
    `hirotaHamDensity`, `hirotaEnergy`, `hirotaHamDensityCharges_eq`,
    `isComplexParityInvariant_hirotaHamDensity`, `starRingEnd_hirotaEnergy`,
    `hirotaEnergy_im_eq_zero`.
  - Section 2, Euler–Lagrange equations (lines 89–95): `eulerLagrange3`,
    `eulerLagrange_parityConj_hirotaHam`, `eulerLagrange_field_hirotaHam`,
    `eulerLagrange_parityConj_hirotaHam_iff`, `eulerLagrange_field_hirotaHam_iff`.
  - Section 2.1, eqs. (`\ref{zeropert}`)–(`\ref{uconst}`): `hirotaLinResidual`,
    `IsHirotaLinSol`, `hirotaResidual_add_smul`, `coordZ`, `coordZBar`, `coordZ_add_coordZBar`,
    `coordZ_sub_coordZBar`, `cexp_coordZBar_sub_coordZ`, `aux1`, `aux2`, `wronskian`,
    `parityConj_ansatz`, `hirotaLinResidual_ansatz`, `deriv_aux1_add_aux2`,
    `isHirotaLinSol_of_sturmLiouville`, `isHirotaLinSol_of_cubicNLS`.

## Formalization Notes

* In `NonlocalStability.tex` (`arXiv:2112.12206v1`, line 129),
  `q_0^\ast(-x, t) = \mu e^{-i t \alpha \mu^2 t} u[\mu z(x, t)]` contains a duplicated factor
  of `t` in the exponent; the complex parity conjugate of
  `q₀(x, t) = μ e^{i α μ^2 t} u[μ z(x, t)]` has exponent `-i α μ^2 t`
  (`parityConj_ansatz_on`, `errata_line129_counterexample`).
-/

noncomputable section

@[expose] public section

namespace Papers.arxiv_2112_12206

open scoped ComplexConjugate

/-! ### Differential and parity operators on space-time fields -/

/-- First-order spatial derivative `∂_x f(x, t)` of a complex-valued space-time field. -/
def dxC (f : ℝ → ℝ → ℂ) (x t : ℝ) : ℂ :=
  deriv (fun y ↦ f y t) x

/-- Definitional unfolding of `dxC`. -/
theorem dxC_def (f : ℝ → ℝ → ℂ) (x t : ℝ) : dxC f x t = deriv (fun y ↦ f y t) x := rfl

/-- Second-order spatial derivative `∂_x^2 f(x, t)` of a complex-valued space-time field. -/
def dxC2 (f : ℝ → ℝ → ℂ) (x t : ℝ) : ℂ :=
  dxC (dxC f) x t

/-- Definitional unfolding of `dxC2`. -/
theorem dxC2_def (f : ℝ → ℝ → ℂ) (x t : ℝ) : dxC2 f x t = dxC (dxC f) x t := rfl

/-- Third-order spatial derivative `∂_x^3 f(x, t)` of a complex-valued space-time field. -/
def dxC3 (f : ℝ → ℝ → ℂ) (x t : ℝ) : ℂ :=
  dxC (dxC2 f) x t

/-- Definitional unfolding of `dxC3`. -/
theorem dxC3_def (f : ℝ → ℝ → ℂ) (x t : ℝ) : dxC3 f x t = dxC (dxC2 f) x t := rfl

/-- First-order time derivative `∂_t f(x, t)` of a complex-valued space-time field. -/
def dtC (f : ℝ → ℝ → ℂ) (x t : ℝ) : ℂ :=
  deriv (fun s ↦ f x s) t

/-- Definitional unfolding of `dtC`. -/
theorem dtC_def (f : ℝ → ℝ → ℂ) (x t : ℝ) : dtC f x t = deriv (fun s ↦ f x s) t := rfl

/-- Spatial parity reflection `f(-x, t)` of a space-time field. -/
def paritySpace (f : ℝ → ℝ → ℂ) (x t : ℝ) : ℂ :=
  f (-x) t

/-- Definitional unfolding of `paritySpace`. -/
theorem paritySpace_def (f : ℝ → ℝ → ℂ) (x t : ℝ) : paritySpace f x t = f (-x) t := rfl

/-- Complex parity conjugation `f^*(-x, t)` of a space-time field. -/
def parityConj (f : ℝ → ℝ → ℂ) (x t : ℝ) : ℂ :=
  starRingEnd ℂ (f (-x) t)

/-- Definitional unfolding of `parityConj`. -/
theorem parityConj_def (f : ℝ → ℝ → ℂ) (x t : ℝ) :
    parityConj f x t = starRingEnd ℂ (f (-x) t) := rfl

/-- Complex parity invariance `f^*(-x, t) = f(x, t)` of a space-time field. -/
def IsComplexParityInvariant (f : ℝ → ℝ → ℂ) : Prop :=
  ∀ x t, parityConj f x t = f x t

/-- Characterization of `IsComplexParityInvariant`. -/
theorem isComplexParityInvariant_iff (f : ℝ → ℝ → ℂ) :
    IsComplexParityInvariant f ↔ ∀ x t, parityConj f x t = f x t := Iff.rfl

/-- Spatial parity reflection is an involution. -/
@[simp] theorem paritySpace_paritySpace (f : ℝ → ℝ → ℂ) (x t : ℝ) :
    paritySpace (paritySpace f) x t = f x t := by
  simp [paritySpace]

/-- Complex parity conjugation is an involution. -/
@[simp] theorem parityConj_parityConj (f : ℝ → ℝ → ℂ) (x t : ℝ) :
    parityConj (parityConj f) x t = f x t := by
  simp [parityConj]

/-- Complex parity conjugation distributes over addition. -/
@[simp] theorem parityConj_add (f g : ℝ → ℝ → ℂ) (x t : ℝ) :
    parityConj (fun y s ↦ f y s + g y s) x t = parityConj f x t + parityConj g x t := by
  simp [parityConj]

/-- Complex parity conjugation distributes over subtraction. -/
@[simp] theorem parityConj_sub (f g : ℝ → ℝ → ℂ) (x t : ℝ) :
    parityConj (fun y s ↦ f y s - g y s) x t = parityConj f x t - parityConj g x t := by
  simp [parityConj]

/-- Complex parity conjugation commutes with negation. -/
@[simp] theorem parityConj_neg (f : ℝ → ℝ → ℂ) (x t : ℝ) :
    parityConj (fun y s ↦ -f y s) x t = -parityConj f x t := by
  simp [parityConj]

/-- Complex parity conjugation distributes over multiplication. -/
@[simp] theorem parityConj_mul (f g : ℝ → ℝ → ℂ) (x t : ℝ) :
    parityConj (fun y s ↦ f y s * g y s) x t = parityConj f x t * parityConj g x t := by
  simp [parityConj]

/-- Complex parity conjugation distributes over division. -/
@[simp] theorem parityConj_div (f g : ℝ → ℝ → ℂ) (x t : ℝ) :
    parityConj (fun y s ↦ f y s / g y s) x t = parityConj f x t / parityConj g x t := by
  simp [parityConj]

/-- Complex parity conjugation commutes with natural-number powers. -/
@[simp] theorem parityConj_pow (f : ℝ → ℝ → ℂ) (n : ℕ) (x t : ℝ) :
    parityConj (fun y s ↦ f y s ^ n) x t = parityConj f x t ^ n := by
  simp [parityConj]

/-- Complex parity conjugation fixes real-valued constants. -/
@[simp] theorem parityConj_ofReal (r : ℝ) (x t : ℝ) :
    parityConj (fun _ _ ↦ (r : ℂ)) x t = (r : ℂ) := by
  simp [parityConj]

/-- Complex parity conjugation fixes natural-number constants. -/
@[simp] theorem parityConj_natCast (n : ℕ) (x t : ℝ) :
    parityConj (fun _ _ ↦ (n : ℂ)) x t = (n : ℂ) := by
  simp [parityConj]

/-- Complex parity conjugation fixes integer constants. -/
@[simp] theorem parityConj_intCast (n : ℤ) (x t : ℝ) :
    parityConj (fun _ _ ↦ (n : ℂ)) x t = (n : ℂ) := by
  simp [parityConj]

/-- Spatial derivative chain rule for `parityConj`:
`∂_x (f^*(-x, t)) = - (∂_x f)^*(-x, t)`. -/
theorem dxC_parityConj (f : ℝ → ℝ → ℂ) (x t : ℝ) :
    dxC (parityConj f) x t = -parityConj (dxC f) x t := by
  have hstar : deriv (fun y ↦ starRingEnd ℂ (f (-y) t)) x =
      starRingEnd ℂ (deriv (fun y ↦ f (-y) t) x) :=
    deriv.star (f := fun y ↦ f (-y) t) (x := x)
  have hneg : deriv (fun y ↦ f (-y) t) x = -deriv (fun y ↦ f y t) (-x) :=
    deriv_comp_neg (fun y ↦ f y t) x
  simpa [dxC, parityConj] using hstar.trans (congrArg (starRingEnd ℂ) hneg)

private lemma dxC_neg_fun (f : ℝ → ℝ → ℂ) (x t : ℝ) :
    dxC (fun y s ↦ -f y s) x t = -dxC f x t := by
  simp [dxC]

private lemma dxC_parityConj_fun (f : ℝ → ℝ → ℂ) :
    dxC (parityConj f) = fun x t ↦ -parityConj (dxC f) x t := by
  ext x t; exact dxC_parityConj f x t

/-- Second-order spatial derivative chain rule for `parityConj`:
`∂_x^2 (f^*(-x, t)) = (∂_x^2 f)^*(-x, t)`. -/
theorem dxC2_parityConj (f : ℝ → ℝ → ℂ) (x t : ℝ) :
    dxC2 (parityConj f) x t = parityConj (dxC2 f) x t := by
  rw [dxC2, dxC_parityConj_fun, dxC_neg_fun, dxC_parityConj, neg_neg]; rfl

private lemma dxC2_parityConj_fun (f : ℝ → ℝ → ℂ) :
    dxC2 (parityConj f) = parityConj (dxC2 f) := by
  ext x t; exact dxC2_parityConj f x t

/-- Third-order spatial derivative chain rule for `parityConj`:
`∂_x^3 (f^*(-x, t)) = - (∂_x^3 f)^*(-x, t)`. -/
theorem dxC3_parityConj (f : ℝ → ℝ → ℂ) (x t : ℝ) :
    dxC3 (parityConj f) x t = -parityConj (dxC3 f) x t := by
  rw [dxC3, dxC2_parityConj_fun, dxC_parityConj]; rfl

/-- Time derivative chain rule for `parityConj`:
`∂_t (f^*(-x, t)) = (∂_t f)^*(-x, t)`. -/
theorem dtC_parityConj (f : ℝ → ℝ → ℂ) (x t : ℝ) :
    dtC (parityConj f) x t = parityConj (dtC f) x t := by
  simpa [dtC, parityConj] using deriv.star (f := fun s ↦ f (-x) s) (x := t)

private lemma star_dxC_neg (f : ℝ → ℝ → ℂ) (x t : ℝ) :
    starRingEnd ℂ (dxC f (-x) t) = -dxC (parityConj f) x t := by
  rw [dxC_parityConj]; simp [parityConj]

private lemma star_dxC2_neg (f : ℝ → ℝ → ℂ) (x t : ℝ) :
    starRingEnd ℂ (dxC2 f (-x) t) = dxC2 (parityConj f) x t := by
  rw [dxC2_parityConj]; simp [parityConj]

private lemma star_dxC3_neg (f : ℝ → ℝ → ℂ) (x t : ℝ) :
    starRingEnd ℂ (dxC3 f (-x) t) = -dxC3 (parityConj f) x t := by
  rw [dxC3_parityConj]; simp [parityConj]

private lemma star_dtC_neg (f : ℝ → ℝ → ℂ) (x t : ℝ) :
    starRingEnd ℂ (dtC f (-x) t) = dtC (parityConj f) x t := by
  rw [dtC_parityConj]; simp [parityConj]

private lemma parityConj_parityConj_fun (f : ℝ → ℝ → ℂ) :
    parityConj (parityConj f) = f :=
  funext₂ (parityConj_parityConj f)

/-! ### Nonlocal Hirota PDE and nonlocal NLS limit -/

/-- Residual of the nonlocal Hirota equation with parity-conjugated fields:
`i q_t + α (q_{xx} - 2 κ \tilde{q}^* q^2) - δ (q_{xxx} - 6 κ q \tilde{q}^* q_x)`. -/
def hirotaResidual (α δ κ : ℝ) (q : ℝ → ℝ → ℂ) (x t : ℝ) : ℂ :=
  Complex.I * dtC q x t +
    α * (dxC2 q x t - 2 * κ * parityConj q x t * q x t ^ 2) -
    δ * (dxC3 q x t - 6 * κ * q x t * parityConj q x t * dxC q x t)

/-- Definitional unfolding of `hirotaResidual`. -/
theorem hirotaResidual_def (α δ κ : ℝ) (q : ℝ → ℝ → ℂ) (x t : ℝ) :
    hirotaResidual α δ κ q x t =
      Complex.I * dtC q x t +
        α * (dxC2 q x t - 2 * κ * parityConj q x t * q x t ^ 2) -
        δ * (dxC3 q x t - 6 * κ * q x t * parityConj q x t * dxC q x t) := rfl

/-- Predicate asserting that `q` solves the nonlocal Hirota PDE everywhere. -/
def IsHirotaSol (α δ κ : ℝ) (q : ℝ → ℝ → ℂ) : Prop :=
  ∀ x t, hirotaResidual α δ κ q x t = 0

/-- Characterization of `IsHirotaSol`. -/
theorem isHirotaSol_iff (α δ κ : ℝ) (q : ℝ → ℝ → ℂ) :
    IsHirotaSol α δ κ q ↔ ∀ x t, hirotaResidual α δ κ q x t = 0 := Iff.rfl

/-- Equivalence between `hirotaResidual α δ κ q x t = 0` and the PDE form
`i q_t = -α (q_{xx} - 2 κ \tilde{q}^* q^2) + δ (q_{xxx} - 6 κ q \tilde{q}^* q_x)`. -/
theorem hirotaResidual_eq_zero_iff (α δ κ : ℝ) (q : ℝ → ℝ → ℂ) (x t : ℝ) :
    hirotaResidual α δ κ q x t = 0 ↔
      Complex.I * dtC q x t =
        -(α : ℂ) * (dxC2 q x t - 2 * κ * parityConj q x t * q x t ^ 2) +
          (δ : ℂ) * (dxC3 q x t - 6 * κ * q x t * parityConj q x t * dxC q x t) := by
  rw [hirotaResidual]
  constructor <;> intro h <;> linear_combination h

/-- Reduction of `hirotaResidual` to the nonlocal nonlinear Schrödinger residual when `δ = 0`. -/
theorem hirotaResidual_nls (α κ : ℝ) (q : ℝ → ℝ → ℂ) (x t : ℝ) :
    hirotaResidual α 0 κ q x t =
      Complex.I * dtC q x t +
        α * (dxC2 q x t - 2 * κ * parityConj q x t * q x t ^ 2) := by
  simp [hirotaResidual]

/-- Complex parity conjugation of the nonlocal Hirota residual, yielding the parity-conjugate
equation `-i \tilde{q}^*_t = -α (\tilde{q}^*_{xx} - 2 κ q (\tilde{q}^*)^2)
- δ (\tilde{q}^*_{xxx} - 6 κ \tilde{q}^* q \tilde{q}^*_x)`. -/
theorem parityConj_hirotaResidual (α δ κ : ℝ) (q : ℝ → ℝ → ℂ) (x t : ℝ) :
    parityConj (hirotaResidual α δ κ q) x t =
      -Complex.I * dtC (parityConj q) x t +
        α * (dxC2 (parityConj q) x t - 2 * κ * q x t * parityConj q x t ^ 2) +
        δ * (dxC3 (parityConj q) x t -
          6 * κ * parityConj q x t * q x t * dxC (parityConj q) x t) := by
  dsimp only [parityConj, hirotaResidual]
  simp only [map_sub, map_add, map_mul, map_pow, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
    neg_neg, RingHomCompTriple.comp_apply, RingHom.id_apply, star_dtC_neg, star_dxC_neg,
    star_dxC2_neg, star_dxC3_neg]
  ring

/-! ### Nonlocal charges and complex parity-invariant Hamiltonian -/

/-- Zeroth nonlocal Hirota charge density `w_0 = q \tilde{q}^*`. -/
def chargeDensity0 (q : ℝ → ℝ → ℂ) (x t : ℝ) : ℂ :=
  q x t * parityConj q x t

/-- Definitional unfolding of `chargeDensity0`. -/
theorem chargeDensity0_def (q : ℝ → ℝ → ℂ) (x t : ℝ) :
    chargeDensity0 q x t = q x t * parityConj q x t := rfl

/-- First nonlocal Hirota charge density `w_1 = - q \tilde{q}^*_x`. -/
def chargeDensity1 (q : ℝ → ℝ → ℂ) (x t : ℝ) : ℂ :=
  -(q x t * dxC (parityConj q) x t)

/-- Definitional unfolding of `chargeDensity1`. -/
theorem chargeDensity1_def (q : ℝ → ℝ → ℂ) (x t : ℝ) :
    chargeDensity1 q x t = -(q x t * dxC (parityConj q) x t) := rfl

/-- Second nonlocal Hirota charge density `w_2 = q \tilde{q}^*_{xx} - q^2 (\tilde{q}^*)^2`. -/
def chargeDensity2 (q : ℝ → ℝ → ℂ) (x t : ℝ) : ℂ :=
  q x t * dxC2 (parityConj q) x t - q x t ^ 2 * parityConj q x t ^ 2

/-- Definitional unfolding of `chargeDensity2`. -/
theorem chargeDensity2_def (q : ℝ → ℝ → ℂ) (x t : ℝ) :
    chargeDensity2 q x t =
      q x t * dxC2 (parityConj q) x t - q x t ^ 2 * parityConj q x t ^ 2 := rfl

/-- Third nonlocal Hirota charge density
`w_3 = q q_x (\tilde{q}^*)^2 + 4 q^2 \tilde{q}^* \tilde{q}^*_x - q \tilde{q}^*_{xxx}`. -/
def chargeDensity3 (q : ℝ → ℝ → ℂ) (x t : ℝ) : ℂ :=
  q x t * dxC q x t * parityConj q x t ^ 2 +
    4 * q x t ^ 2 * parityConj q x t * dxC (parityConj q) x t -
    q x t * dxC3 (parityConj q) x t

/-- Definitional unfolding of `chargeDensity3`. -/
theorem chargeDensity3_def (q : ℝ → ℝ → ℂ) (x t : ℝ) :
    chargeDensity3 q x t =
      q x t * dxC q x t * parityConj q x t ^ 2 +
        4 * q x t ^ 2 * parityConj q x t * dxC (parityConj q) x t -
        q x t * dxC3 (parityConj q) x t := rfl

/-- Zeroth nonlocal Hirota charge `I_0(t) = ∫ w_0(x, t) dx`. -/
def nonlocalCharge0 (q : ℝ → ℝ → ℂ) (t : ℝ) : ℂ :=
  ∫ x : ℝ, chargeDensity0 q x t

/-- Definitional unfolding of `nonlocalCharge0`. -/
theorem nonlocalCharge0_def (q : ℝ → ℝ → ℂ) (t : ℝ) :
    nonlocalCharge0 q t = ∫ x : ℝ, chargeDensity0 q x t := rfl

/-- First nonlocal Hirota charge `I_1(t) = ∫ w_1(x, t) dx`. -/
def nonlocalCharge1 (q : ℝ → ℝ → ℂ) (t : ℝ) : ℂ :=
  ∫ x : ℝ, chargeDensity1 q x t

/-- Definitional unfolding of `nonlocalCharge1`. -/
theorem nonlocalCharge1_def (q : ℝ → ℝ → ℂ) (t : ℝ) :
    nonlocalCharge1 q t = ∫ x : ℝ, chargeDensity1 q x t := rfl

/-- Second nonlocal Hirota charge `I_2(t) = ∫ w_2(x, t) dx`. -/
def nonlocalCharge2 (q : ℝ → ℝ → ℂ) (t : ℝ) : ℂ :=
  ∫ x : ℝ, chargeDensity2 q x t

/-- Definitional unfolding of `nonlocalCharge2`. -/
theorem nonlocalCharge2_def (q : ℝ → ℝ → ℂ) (t : ℝ) :
    nonlocalCharge2 q t = ∫ x : ℝ, chargeDensity2 q x t := rfl

/-- Third nonlocal Hirota charge `I_3(t) = ∫ w_3(x, t) dx`. -/
def nonlocalCharge3 (q : ℝ → ℝ → ℂ) (t : ℝ) : ℂ :=
  ∫ x : ℝ, chargeDensity3 q x t

/-- Definitional unfolding of `nonlocalCharge3`. -/
theorem nonlocalCharge3_def (q : ℝ → ℝ → ℂ) (t : ℝ) :
    nonlocalCharge3 q t = ∫ x : ℝ, chargeDensity3 q x t := rfl

/-- Complex parity transformation of any integrated charge
`∫ \tilde{w}^*(x, t) dx = (∫ w(x, t) dx)^*`. -/
theorem nonlocalCharge_parityConj (w : ℝ → ℝ → ℂ) (t : ℝ) :
    (∫ x : ℝ, parityConj w x t) = starRingEnd ℂ (∫ x : ℝ, w x t) := by
  rw [← integral_conj]
  simp only [parityConj]
  exact MeasureTheory.integral_neg_eq_self (fun y ↦ starRingEnd ℂ (w y t)) _

/-- Nonlocal Hirota Hamiltonian density expressed in terms of the nonlocal charge densities
`w_0, w_1, w_2, w_3` and their complex parity conjugates. -/
def hirotaHamDensityCharges (α δ κ : ℝ) (q : ℝ → ℝ → ℂ) (x t : ℝ) : ℂ :=
  -(α : ℂ) / 2 * (chargeDensity2 q x t + parityConj (chargeDensity2 q) x t) +
    (δ : ℂ) / 2 * (chargeDensity3 q x t + parityConj (chargeDensity3 q) x t) +
    ((κ : ℂ) - 1) / 2 * (2 * α * chargeDensity0 q x t ^ 2 -
      3 * δ * chargeDensity0 q x t *
        (chargeDensity1 q x t + parityConj (chargeDensity1 q) x t))

/-- Definitional unfolding of `hirotaHamDensityCharges`. -/
theorem hirotaHamDensityCharges_def (α δ κ : ℝ) (q : ℝ → ℝ → ℂ) (x t : ℝ) :
    hirotaHamDensityCharges α δ κ q x t =
      -(α : ℂ) / 2 * (chargeDensity2 q x t + parityConj (chargeDensity2 q) x t) +
        (δ : ℂ) / 2 * (chargeDensity3 q x t + parityConj (chargeDensity3 q) x t) +
        ((κ : ℂ) - 1) / 2 * (2 * α * chargeDensity0 q x t ^ 2 -
          3 * δ * chargeDensity0 q x t *
            (chargeDensity1 q x t + parityConj (chargeDensity1 q) x t)) := rfl

/-- Explicit complex parity-invariant nonlocal Hirota Hamiltonian density:
`(α / 2) [2 κ q^2 (\tilde{q}^*)^2 - (q \tilde{q}^*_{xx} + \tilde{q}^* q_{xx})]
+ (δ / 2) [3 κ (q^2 \tilde{q}^* \tilde{q}^*_x - (\tilde{q}^*)^2 q q_x)
- (q \tilde{q}^*_{xxx} - \tilde{q}^* q_{xxx})]`. -/
def hirotaHamDensity (α δ κ : ℝ) (q : ℝ → ℝ → ℂ) (x t : ℝ) : ℂ :=
  (α : ℂ) / 2 * (2 * κ * q x t ^ 2 * parityConj q x t ^ 2 -
      (q x t * dxC2 (parityConj q) x t + parityConj q x t * dxC2 q x t)) +
    (δ : ℂ) / 2 * (3 * κ * (q x t ^ 2 * parityConj q x t * dxC (parityConj q) x t -
        parityConj q x t ^ 2 * q x t * dxC q x t) -
      (q x t * dxC3 (parityConj q) x t - parityConj q x t * dxC3 q x t))

/-- Definitional unfolding of `hirotaHamDensity`. -/
theorem hirotaHamDensity_def (α δ κ : ℝ) (q : ℝ → ℝ → ℂ) (x t : ℝ) :
    hirotaHamDensity α δ κ q x t =
      (α : ℂ) / 2 * (2 * κ * q x t ^ 2 * parityConj q x t ^ 2 -
          (q x t * dxC2 (parityConj q) x t + parityConj q x t * dxC2 q x t)) +
        (δ : ℂ) / 2 * (3 * κ * (q x t ^ 2 * parityConj q x t * dxC (parityConj q) x t -
            parityConj q x t ^ 2 * q x t * dxC q x t) -
          (q x t * dxC3 (parityConj q) x t - parityConj q x t * dxC3 q x t)) := rfl

/-- Total Hamiltonian energy `H(t) = ∫ H(x, t) dx` of the nonlocal Hirota system. -/
def hirotaEnergy (α δ κ : ℝ) (q : ℝ → ℝ → ℂ) (t : ℝ) : ℂ :=
  ∫ x : ℝ, hirotaHamDensity α δ κ q x t

/-- Definitional unfolding of `hirotaEnergy`. -/
theorem hirotaEnergy_def (α δ κ : ℝ) (q : ℝ → ℝ → ℂ) (t : ℝ) :
    hirotaEnergy α δ κ q t = ∫ x : ℝ, hirotaHamDensity α δ κ q x t := rfl

/-- Equivalence between the charge-density Hamiltonian form and the explicit Hamiltonian density
for the nonlocal Hirota equation. -/
theorem hirotaHamDensityCharges_eq (α δ κ : ℝ) (q : ℝ → ℝ → ℂ) (x t : ℝ) :
    hirotaHamDensityCharges α δ κ q x t = hirotaHamDensity α δ κ q x t := by
  dsimp only [hirotaHamDensityCharges, hirotaHamDensity, parityConj, chargeDensity0, chargeDensity1,
    chargeDensity2, chargeDensity3]
  simp only [map_neg, map_sub, map_add, map_mul, map_pow, map_ofNat, neg_neg,
    RingHomCompTriple.comp_apply, RingHom.id_apply, star_dxC_neg, star_dxC2_neg, star_dxC3_neg]
  rw [parityConj_parityConj_fun]
  ring

/-- The nonlocal Hirota Hamiltonian density is complex parity invariant. -/
theorem isComplexParityInvariant_hirotaHamDensity (α δ κ : ℝ) (q : ℝ → ℝ → ℂ) :
    IsComplexParityInvariant (hirotaHamDensity α δ κ q) := by
  intro x t
  dsimp only [parityConj, hirotaHamDensity]
  simp only [map_add, map_sub, map_mul, map_div₀, map_pow, map_ofNat, Complex.conj_ofReal,
    neg_neg, RingHomCompTriple.comp_apply, RingHom.id_apply, star_dxC_neg, star_dxC2_neg,
    star_dxC3_neg]
  rw [parityConj_parityConj_fun]
  ring

/-- Complex conjugation preserves the total nonlocal Hirota energy `H(t)`. -/
theorem starRingEnd_hirotaEnergy (α δ κ : ℝ) (q : ℝ → ℝ → ℂ) (t : ℝ) :
    starRingEnd ℂ (hirotaEnergy α δ κ q t) = hirotaEnergy α δ κ q t := by
  rw [hirotaEnergy, ← integral_conj]
  have hconj : (fun x : ℝ ↦ starRingEnd ℂ (hirotaHamDensity α δ κ q x t)) =
      fun x : ℝ ↦ hirotaHamDensity α δ κ q (-x) t := by
    ext x
    simpa [parityConj] using isComplexParityInvariant_hirotaHamDensity α δ κ q (-x) t
  rw [hconj]
  exact MeasureTheory.integral_neg_eq_self (fun y ↦ hirotaHamDensity α δ κ q y t) _

/-- The total nonlocal Hirota energy `H(t)` has vanishing imaginary part. -/
theorem hirotaEnergy_im_eq_zero (α δ κ : ℝ) (q : ℝ → ℝ → ℂ) (t : ℝ) :
    (hirotaEnergy α δ κ q t).im = 0 := by
  have h := congrArg Complex.im (starRingEnd_hirotaEnergy α δ κ q t)
  simp only [Complex.conj_im] at h
  linarith

/-! ### Euler–Lagrange variational equations -/

/-- Third-order Euler–Lagrange variational operator
`L₀ - d/dx L₁ + d²/dx² L₂ - d³/dx³ L₃`. -/
def eulerLagrange3 (L0 L1 L2 L3 : ℝ → ℂ) (x : ℝ) : ℂ :=
  L0 x - deriv L1 x + deriv (deriv L2) x - deriv (deriv (deriv L3)) x

/-- Definitional unfolding of `eulerLagrange3`. -/
theorem eulerLagrange3_def (L0 L1 L2 L3 : ℝ → ℂ) (x : ℝ) :
    eulerLagrange3 L0 L1 L2 L3 x =
      L0 x - deriv L1 x + deriv (deriv L2) x - deriv (deriv (deriv L3)) x := rfl

/-- Jet-variable polynomial form of the nonlocal Hirota Hamiltonian density
`H(q, q_x, q_{xx}, q_{xxx}, p, p_x, p_{xx}, p_{xxx})` with `p = \tilde{q}^*`. -/
def hirotaHamJet (α δ κ : ℝ) (q qx qxx qxxx p px pxx pxxx : ℂ) : ℂ :=
  (α : ℂ) / 2 * (2 * κ * q ^ 2 * p ^ 2 - (q * pxx + p * qxx)) +
    (δ : ℂ) / 2 * (3 * κ * (q ^ 2 * p * px - p ^ 2 * q * qx) - (q * pxxx - p * qxxx))

/-- Definitional unfolding of `hirotaHamJet`. -/
theorem hirotaHamJet_def (α δ κ : ℝ) (q qx qxx qxxx p px pxx pxxx : ℂ) :
    hirotaHamJet α δ κ q qx qxx qxxx p px pxx pxxx =
      (α : ℂ) / 2 * (2 * κ * q ^ 2 * p ^ 2 - (q * pxx + p * qxx)) +
        (δ : ℂ) / 2 * (3 * κ * (q ^ 2 * p * px - p ^ 2 * q * qx) - (q * pxxx - p * qxxx)) := rfl

/-- Identification of `hirotaHamDensity` with `hirotaHamJet` evaluated on the 3-jets of `q`
and `parityConj q`. -/
theorem hirotaHamDensity_eq_jet (α δ κ : ℝ) (q : ℝ → ℝ → ℂ) (x t : ℝ) :
    hirotaHamDensity α δ κ q x t =
      hirotaHamJet α δ κ (q x t) (dxC q x t) (dxC2 q x t) (dxC3 q x t)
        (parityConj q x t) (dxC (parityConj q) x t) (dxC2 (parityConj q) x t)
        (dxC3 (parityConj q) x t) :=
  rfl

private lemma contDiff_parityConj_space {q : ℝ → ℝ → ℂ} {t : ℝ}
    (hq : ContDiff ℝ 3 (fun y ↦ q y t)) :
    ContDiff ℝ 3 (fun y ↦ parityConj q y t) :=
  Complex.conjCLE.contDiff.comp (hq.comp contDiff_neg)

private lemma hasDerivAt_quad (a b c x : ℂ) :
    HasDerivAt (fun v : ℂ ↦ a * v ^ 2 + b * v + c) (2 * a * x + b) x := by
  have hx := hasDerivAt_id' x
  convert (((hx.pow 2).const_mul a).add (hx.const_mul b)).add_const c using 1
  ring

private lemma hasDerivAt_lin (b c x : ℂ) :
    HasDerivAt (fun v : ℂ ↦ b * v + c) b x := by
  convert ((hasDerivAt_id' x).const_mul b).add_const c using 1
  ring

private lemma hasDerivAt_hirotaHamJet_p (α δ κ : ℝ) (q qx qxx qxxx p px pxx pxxx : ℂ) :
    HasDerivAt (fun v ↦ hirotaHamJet α δ κ q qx qxx qxxx v px pxx pxxx)
      ((α : ℂ) / 2 * (4 * κ * q ^ 2 * p - qxx) +
        (δ : ℂ) / 2 * (3 * κ * q ^ 2 * px - 6 * κ * p * q * qx + qxxx)) p := by
  convert hasDerivAt_quad ((α : ℂ) * κ * q ^ 2 - 3 * (δ : ℂ) / 2 * κ * q * qx)
    (-(α : ℂ) / 2 * qxx + 3 * (δ : ℂ) / 2 * κ * q ^ 2 * px + (δ : ℂ) / 2 * qxxx)
    (-(α : ℂ) / 2 * q * pxx - (δ : ℂ) / 2 * q * pxxx) p using 1
  · ext v; simp only [hirotaHamJet]; ring
  · ring

private lemma hasDerivAt_hirotaHamJet_px (α δ κ : ℝ) (q qx qxx qxxx p px pxx pxxx : ℂ) :
    HasDerivAt (fun v ↦ hirotaHamJet α δ κ q qx qxx qxxx p v pxx pxxx)
      ((δ : ℂ) / 2 * (3 * κ * q ^ 2 * p)) px := by
  convert hasDerivAt_lin (3 * (δ : ℂ) / 2 * κ * q ^ 2 * p)
    ((α : ℂ) / 2 * (2 * κ * q ^ 2 * p ^ 2 - (q * pxx + p * qxx)) +
      (δ : ℂ) / 2 * (-3 * κ * p ^ 2 * q * qx - (q * pxxx - p * qxxx))) px using 1
  · ext v; simp only [hirotaHamJet]; ring
  · ring

private lemma hasDerivAt_hirotaHamJet_pxx (α δ κ : ℝ) (q qx qxx qxxx p px pxx pxxx : ℂ) :
    HasDerivAt (fun v ↦ hirotaHamJet α δ κ q qx qxx qxxx p px v pxxx)
      (-((α : ℂ) / 2) * q) pxx := by
  convert hasDerivAt_lin (-((α : ℂ) / 2) * q)
    ((α : ℂ) / 2 * (2 * κ * q ^ 2 * p ^ 2 - p * qxx) +
      (δ : ℂ) / 2 * (3 * κ * (q ^ 2 * p * px - p ^ 2 * q * qx) - (q * pxxx - p * qxxx))) pxx using 1
  ext v; simp only [hirotaHamJet]; ring

private lemma hasDerivAt_hirotaHamJet_pxxx (α δ κ : ℝ) (q qx qxx qxxx p px pxx pxxx : ℂ) :
    HasDerivAt (fun v ↦ hirotaHamJet α δ κ q qx qxx qxxx p px pxx v)
      (-((δ : ℂ) / 2) * q) pxxx := by
  convert hasDerivAt_lin (-((δ : ℂ) / 2) * q)
    ((α : ℂ) / 2 * (2 * κ * q ^ 2 * p ^ 2 - (q * pxx + p * qxx)) +
      (δ : ℂ) / 2 * (3 * κ * (q ^ 2 * p * px - p ^ 2 * q * qx) + p * qxxx)) pxxx using 1
  ext v; simp only [hirotaHamJet]; ring

private lemma hasDerivAt_hirotaHamJet_q (α δ κ : ℝ) (q qx qxx qxxx p px pxx pxxx : ℂ) :
    HasDerivAt (fun v ↦ hirotaHamJet α δ κ v qx qxx qxxx p px pxx pxxx)
      ((α : ℂ) / 2 * (4 * κ * q * p ^ 2 - pxx) +
        (δ : ℂ) / 2 * (6 * κ * q * p * px - 3 * κ * p ^ 2 * qx - pxxx)) q := by
  convert hasDerivAt_quad ((α : ℂ) * κ * p ^ 2 + 3 * (δ : ℂ) / 2 * κ * p * px)
    (-(α : ℂ) / 2 * pxx - 3 * (δ : ℂ) / 2 * κ * p ^ 2 * qx - (δ : ℂ) / 2 * pxxx)
    (-(α : ℂ) / 2 * p * qxx + (δ : ℂ) / 2 * p * qxxx) q using 1
  · ext v; simp only [hirotaHamJet]; ring
  · ring

private lemma hasDerivAt_hirotaHamJet_qx (α δ κ : ℝ) (q qx qxx qxxx p px pxx pxxx : ℂ) :
    HasDerivAt (fun v ↦ hirotaHamJet α δ κ q v qxx qxxx p px pxx pxxx)
      (-((δ : ℂ) / 2) * (3 * κ * p ^ 2 * q)) qx := by
  convert hasDerivAt_lin (-3 * (δ : ℂ) / 2 * κ * p ^ 2 * q)
    ((α : ℂ) / 2 * (2 * κ * q ^ 2 * p ^ 2 - (q * pxx + p * qxx)) +
      (δ : ℂ) / 2 * (3 * κ * q ^ 2 * p * px - (q * pxxx - p * qxxx))) qx using 1
  · ext v; simp only [hirotaHamJet]; ring
  · ring

private lemma hasDerivAt_hirotaHamJet_qxx (α δ κ : ℝ) (q qx qxx qxxx p px pxx pxxx : ℂ) :
    HasDerivAt (fun v ↦ hirotaHamJet α δ κ q qx v qxxx p px pxx pxxx)
      (-((α : ℂ) / 2) * p) qxx := by
  convert hasDerivAt_lin (-((α : ℂ) / 2) * p)
    ((α : ℂ) / 2 * (2 * κ * q ^ 2 * p ^ 2 - q * pxx) +
      (δ : ℂ) / 2 * (3 * κ * (q ^ 2 * p * px - p ^ 2 * q * qx) - (q * pxxx - p * qxxx))) qxx using 1
  ext v; simp only [hirotaHamJet]; ring

private lemma hasDerivAt_hirotaHamJet_qxxx (α δ κ : ℝ) (q qx qxx qxxx p px pxx pxxx : ℂ) :
    HasDerivAt (fun v ↦ hirotaHamJet α δ κ q qx qxx v p px pxx pxxx)
      ((δ : ℂ) / 2 * p) qxxx := by
  convert hasDerivAt_lin ((δ : ℂ) / 2 * p)
    ((α : ℂ) / 2 * (2 * κ * q ^ 2 * p ^ 2 - (q * pxx + p * qxx)) +
      (δ : ℂ) / 2 * (3 * κ * (q ^ 2 * p * px - p ^ 2 * q * qx) - q * pxxx)) qxxx using 1
  ext v; simp only [hirotaHamJet]; ring

private lemma differentiable_space_layers {f : ℝ → ℝ → ℂ} {t : ℝ}
    (hf : ContDiff ℝ 3 (fun y ↦ f y t)) :
    Differentiable ℝ (fun y ↦ f y t) ∧
      Differentiable ℝ (fun y ↦ dxC f y t) ∧
      Differentiable ℝ (fun y ↦ dxC2 f y t) := by
  have h0 : Differentiable ℝ (fun y ↦ f y t) := hf.differentiable (by decide)
  have hf1 : ContDiff ℝ 2 (fun y ↦ dxC f y t) := (contDiff_succ_iff_deriv.mp hf).2.2
  have h1 : Differentiable ℝ (fun y ↦ dxC f y t) := hf1.differentiable (by decide)
  have hf2 : ContDiff ℝ 1 (fun y ↦ dxC2 f y t) := (contDiff_succ_iff_deriv.mp hf1).2.2
  exact ⟨h0, h1, hf2.differentiable (by decide)⟩

private lemma deriv_const_mul_space {f : ℝ → ℝ → ℂ} (c : ℂ) (x t : ℝ) :
    deriv (fun y ↦ c * f y t) x = c * dxC f x t := by
  simp [dxC]

private lemma deriv2_const_mul_space {f : ℝ → ℝ → ℂ} (c : ℂ) (x t : ℝ) :
    deriv (deriv (fun y ↦ c * f y t)) x = c * dxC2 f x t := by
  have hfun : deriv (fun y ↦ c * f y t) = fun y ↦ c * dxC f y t := by
    ext y; exact deriv_const_mul_space c y t
  rw [hfun]; exact deriv_const_mul_space c x t

private lemma deriv3_const_mul_space {f : ℝ → ℝ → ℂ} (c : ℂ) (x t : ℝ) :
    deriv (deriv (deriv (fun y ↦ c * f y t))) x = c * dxC3 f x t := by
  have hfun : deriv (deriv (fun y ↦ c * f y t)) = fun y ↦ c * dxC2 f y t := by
    ext y; exact deriv2_const_mul_space c y t
  rw [hfun]; exact deriv_const_mul_space c x t

private lemma deriv_const_mul_sq_mul_space {f g : ℝ → ℝ → ℂ} (c : ℂ) (x t : ℝ)
    (hf : Differentiable ℝ (fun y ↦ f y t)) (hg : Differentiable ℝ (fun y ↦ g y t)) :
    deriv (fun y ↦ c * (f y t ^ 2 * g y t)) x =
      c * (2 * f x t * dxC f x t * g x t + f x t ^ 2 * dxC g x t) := by
  have hd : HasDerivAt (fun y ↦ c * (f y t ^ 2 * g y t))
      (c * ((2 * f x t ^ (2 - 1) * dxC f x t) * g x t + f x t ^ 2 * dxC g x t)) x := by
    convert (((hf x).hasDerivAt.pow 2).mul (hg x).hasDerivAt).const_mul c using 1
    simp [dxC]
  rw [hd.deriv]; norm_num

/-- Third-order Euler–Lagrange variation of the nonlocal Hirota Hamiltonian density with respect
to `\tilde{q}^*`:
`δH / δ\tilde{q}^* = -α (q_{xx} - 2 κ \tilde{q}^* q^2) + δ (q_{xxx} - 6 κ q \tilde{q}^* q_x)`. -/
theorem eulerLagrange_parityConj_hirotaHam (α δ κ : ℝ) (q : ℝ → ℝ → ℂ) (x t : ℝ)
    (hq : ContDiff ℝ 3 (fun y ↦ q y t)) :
    eulerLagrange3
      (fun y ↦ deriv (fun v ↦ hirotaHamJet α δ κ (q y t) (dxC q y t) (dxC2 q y t) (dxC3 q y t)
        v (dxC (parityConj q) y t) (dxC2 (parityConj q) y t) (dxC3 (parityConj q) y t))
        (parityConj q y t))
      (fun y ↦ deriv (fun v ↦ hirotaHamJet α δ κ (q y t) (dxC q y t) (dxC2 q y t) (dxC3 q y t)
        (parityConj q y t) v (dxC2 (parityConj q) y t) (dxC3 (parityConj q) y t))
        (dxC (parityConj q) y t))
      (fun y ↦ deriv (fun v ↦ hirotaHamJet α δ κ (q y t) (dxC q y t) (dxC2 q y t) (dxC3 q y t)
        (parityConj q y t) (dxC (parityConj q) y t) v (dxC3 (parityConj q) y t))
        (dxC2 (parityConj q) y t))
      (fun y ↦ deriv (fun v ↦ hirotaHamJet α δ κ (q y t) (dxC q y t) (dxC2 q y t) (dxC3 q y t)
        (parityConj q y t) (dxC (parityConj q) y t) (dxC2 (parityConj q) y t) v)
        (dxC3 (parityConj q) y t))
      x =
      -(α : ℂ) * (dxC2 q x t - 2 * κ * parityConj q x t * q x t ^ 2) +
        (δ : ℂ) * (dxC3 q x t - 6 * κ * q x t * parityConj q x t * dxC q x t) := by
  obtain ⟨hq0, _, _⟩ := differentiable_space_layers hq
  obtain ⟨hp0, _, _⟩ := differentiable_space_layers (contDiff_parityConj_space hq)
  have hL0 : ∀ y, deriv (fun v ↦ hirotaHamJet α δ κ (q y t) (dxC q y t) (dxC2 q y t)
      (dxC3 q y t) v (dxC (parityConj q) y t) (dxC2 (parityConj q) y t)
      (dxC3 (parityConj q) y t)) (parityConj q y t) =
      (α : ℂ) / 2 * (4 * κ * q y t ^ 2 * parityConj q y t - dxC2 q y t) +
        (δ : ℂ) / 2 * (3 * κ * q y t ^ 2 * dxC (parityConj q) y t -
          6 * κ * parityConj q y t * q y t * dxC q y t + dxC3 q y t) :=
    fun y ↦ (hasDerivAt_hirotaHamJet_p α δ κ _ _ _ _ _ _ _ _).deriv
  have hL1 : (fun y ↦ deriv (fun v ↦ hirotaHamJet α δ κ (q y t) (dxC q y t) (dxC2 q y t)
      (dxC3 q y t) (parityConj q y t) v (dxC2 (parityConj q) y t)
      (dxC3 (parityConj q) y t)) (dxC (parityConj q) y t)) =
      fun y ↦ ((δ : ℂ) / 2 * (3 * κ)) * (q y t ^ 2 * parityConj q y t) := by
    ext y; rw [(hasDerivAt_hirotaHamJet_px α δ κ _ _ _ _ _ _ _ _).deriv]; ring
  have hL2 : (fun y ↦ deriv (fun v ↦ hirotaHamJet α δ κ (q y t) (dxC q y t) (dxC2 q y t)
      (dxC3 q y t) (parityConj q y t) (dxC (parityConj q) y t) v
      (dxC3 (parityConj q) y t)) (dxC2 (parityConj q) y t)) =
      fun y ↦ (-((α : ℂ) / 2)) * q y t :=
    funext fun y ↦ (hasDerivAt_hirotaHamJet_pxx α δ κ _ _ _ _ _ _ _ _).deriv
  have hL3 : (fun y ↦ deriv (fun v ↦ hirotaHamJet α δ κ (q y t) (dxC q y t) (dxC2 q y t)
      (dxC3 q y t) (parityConj q y t) (dxC (parityConj q) y t) (dxC2 (parityConj q) y t) v)
      (dxC3 (parityConj q) y t)) =
      fun y ↦ (-((δ : ℂ) / 2)) * q y t :=
    funext fun y ↦ (hasDerivAt_hirotaHamJet_pxxx α δ κ _ _ _ _ _ _ _ _).deriv
  rw [eulerLagrange3, hL0 x, hL1, hL2, hL3,
    deriv_const_mul_sq_mul_space _ x t hq0 hp0, deriv2_const_mul_space, deriv3_const_mul_space]
  ring

/-- Third-order Euler–Lagrange variation of the nonlocal Hirota Hamiltonian density with respect
to `q`:
`δH / δq = -α (\tilde{q}^*_{xx} - 2 κ q (\tilde{q}^*)^2)
- δ (\tilde{q}^*_{xxx} - 6 κ \tilde{q}^* q \tilde{q}^*_x)`. -/
theorem eulerLagrange_field_hirotaHam (α δ κ : ℝ) (q : ℝ → ℝ → ℂ) (x t : ℝ)
    (hq : ContDiff ℝ 3 (fun y ↦ q y t)) :
    eulerLagrange3
      (fun y ↦ deriv (fun v ↦ hirotaHamJet α δ κ v (dxC q y t) (dxC2 q y t) (dxC3 q y t)
        (parityConj q y t) (dxC (parityConj q) y t) (dxC2 (parityConj q) y t)
        (dxC3 (parityConj q) y t)) (q y t))
      (fun y ↦ deriv (fun v ↦ hirotaHamJet α δ κ (q y t) v (dxC2 q y t) (dxC3 q y t)
        (parityConj q y t) (dxC (parityConj q) y t) (dxC2 (parityConj q) y t)
        (dxC3 (parityConj q) y t)) (dxC q y t))
      (fun y ↦ deriv (fun v ↦ hirotaHamJet α δ κ (q y t) (dxC q y t) v (dxC3 q y t)
        (parityConj q y t) (dxC (parityConj q) y t) (dxC2 (parityConj q) y t)
        (dxC3 (parityConj q) y t)) (dxC2 q y t))
      (fun y ↦ deriv (fun v ↦ hirotaHamJet α δ κ (q y t) (dxC q y t) (dxC2 q y t) v
        (parityConj q y t) (dxC (parityConj q) y t) (dxC2 (parityConj q) y t)
        (dxC3 (parityConj q) y t)) (dxC3 q y t))
      x =
      -(α : ℂ) * (dxC2 (parityConj q) x t - 2 * κ * q x t * parityConj q x t ^ 2) -
        (δ : ℂ) * (dxC3 (parityConj q) x t -
          6 * κ * parityConj q x t * q x t * dxC (parityConj q) x t) := by
  obtain ⟨hq0, _, _⟩ := differentiable_space_layers hq
  obtain ⟨hp0, _, _⟩ := differentiable_space_layers (contDiff_parityConj_space hq)
  have hM0 : ∀ y, deriv (fun v ↦ hirotaHamJet α δ κ v (dxC q y t) (dxC2 q y t) (dxC3 q y t)
      (parityConj q y t) (dxC (parityConj q) y t) (dxC2 (parityConj q) y t)
      (dxC3 (parityConj q) y t)) (q y t) =
      (α : ℂ) / 2 * (4 * κ * q y t * parityConj q y t ^ 2 - dxC2 (parityConj q) y t) +
        (δ : ℂ) / 2 * (6 * κ * q y t * parityConj q y t * dxC (parityConj q) y t -
          3 * κ * parityConj q y t ^ 2 * dxC q y t - dxC3 (parityConj q) y t) :=
    fun y ↦ (hasDerivAt_hirotaHamJet_q α δ κ _ _ _ _ _ _ _ _).deriv
  have hM1 : (fun y ↦ deriv (fun v ↦ hirotaHamJet α δ κ (q y t) v (dxC2 q y t) (dxC3 q y t)
      (parityConj q y t) (dxC (parityConj q) y t) (dxC2 (parityConj q) y t)
      (dxC3 (parityConj q) y t)) (dxC q y t)) =
      fun y ↦ (-((δ : ℂ) / 2) * (3 * κ)) * (parityConj q y t ^ 2 * q y t) := by
    ext y; rw [(hasDerivAt_hirotaHamJet_qx α δ κ _ _ _ _ _ _ _ _).deriv]; ring
  have hM2 : (fun y ↦ deriv (fun v ↦ hirotaHamJet α δ κ (q y t) (dxC q y t) v (dxC3 q y t)
      (parityConj q y t) (dxC (parityConj q) y t) (dxC2 (parityConj q) y t)
      (dxC3 (parityConj q) y t)) (dxC2 q y t)) =
      fun y ↦ (-((α : ℂ) / 2)) * parityConj q y t :=
    funext fun y ↦ (hasDerivAt_hirotaHamJet_qxx α δ κ _ _ _ _ _ _ _ _).deriv
  have hM3 : (fun y ↦ deriv (fun v ↦ hirotaHamJet α δ κ (q y t) (dxC q y t) (dxC2 q y t) v
      (parityConj q y t) (dxC (parityConj q) y t) (dxC2 (parityConj q) y t)
      (dxC3 (parityConj q) y t)) (dxC3 q y t)) =
      fun y ↦ ((δ : ℂ) / 2) * parityConj q y t :=
    funext fun y ↦ (hasDerivAt_hirotaHamJet_qxxx α δ κ _ _ _ _ _ _ _ _).deriv
  rw [eulerLagrange3, hM0 x, hM1, hM2, hM3,
    deriv_const_mul_sq_mul_space _ x t hp0 hq0, deriv2_const_mul_space, deriv3_const_mul_space]
  ring

/-- Equivalence between `i q_t = δH / δ\tilde{q}^*` and the nonlocal Hirota PDE. -/
theorem eulerLagrange_parityConj_hirotaHam_iff (α δ κ : ℝ) (q : ℝ → ℝ → ℂ) (x t : ℝ)
    (hq : ContDiff ℝ 3 (fun y ↦ q y t)) :
    Complex.I * dtC q x t =
      eulerLagrange3
        (fun y ↦ deriv (fun v ↦ hirotaHamJet α δ κ (q y t) (dxC q y t) (dxC2 q y t) (dxC3 q y t)
          v (dxC (parityConj q) y t) (dxC2 (parityConj q) y t) (dxC3 (parityConj q) y t))
          (parityConj q y t))
        (fun y ↦ deriv (fun v ↦ hirotaHamJet α δ κ (q y t) (dxC q y t) (dxC2 q y t) (dxC3 q y t)
          (parityConj q y t) v (dxC2 (parityConj q) y t) (dxC3 (parityConj q) y t))
          (dxC (parityConj q) y t))
        (fun y ↦ deriv (fun v ↦ hirotaHamJet α δ κ (q y t) (dxC q y t) (dxC2 q y t) (dxC3 q y t)
          (parityConj q y t) (dxC (parityConj q) y t) v (dxC3 (parityConj q) y t))
          (dxC2 (parityConj q) y t))
        (fun y ↦ deriv (fun v ↦ hirotaHamJet α δ κ (q y t) (dxC q y t) (dxC2 q y t) (dxC3 q y t)
          (parityConj q y t) (dxC (parityConj q) y t) (dxC2 (parityConj q) y t) v)
          (dxC3 (parityConj q) y t))
        x ↔ hirotaResidual α δ κ q x t = 0 := by
  rw [eulerLagrange_parityConj_hirotaHam α δ κ q x t hq, hirotaResidual_eq_zero_iff]

/-- Equivalence between `-i \tilde{q}^*_t = δH / δq` and the complex parity-conjugated nonlocal
Hirota PDE. -/
theorem eulerLagrange_field_hirotaHam_iff (α δ κ : ℝ) (q : ℝ → ℝ → ℂ) (x t : ℝ)
    (hq : ContDiff ℝ 3 (fun y ↦ q y t)) :
    -Complex.I * dtC (parityConj q) x t =
      eulerLagrange3
        (fun y ↦ deriv (fun v ↦ hirotaHamJet α δ κ v (dxC q y t) (dxC2 q y t) (dxC3 q y t)
          (parityConj q y t) (dxC (parityConj q) y t) (dxC2 (parityConj q) y t)
          (dxC3 (parityConj q) y t)) (q y t))
        (fun y ↦ deriv (fun v ↦ hirotaHamJet α δ κ (q y t) v (dxC2 q y t) (dxC3 q y t)
          (parityConj q y t) (dxC (parityConj q) y t) (dxC2 (parityConj q) y t)
          (dxC3 (parityConj q) y t)) (dxC q y t))
        (fun y ↦ deriv (fun v ↦ hirotaHamJet α δ κ (q y t) (dxC q y t) v (dxC3 q y t)
          (parityConj q y t) (dxC (parityConj q) y t) (dxC2 (parityConj q) y t)
          (dxC3 (parityConj q) y t)) (dxC2 q y t))
        (fun y ↦ deriv (fun v ↦ hirotaHamJet α δ κ (q y t) (dxC q y t) (dxC2 q y t) v
          (parityConj q y t) (dxC (parityConj q) y t) (dxC2 (parityConj q) y t)
          (dxC3 (parityConj q) y t)) (dxC3 q y t))
        x ↔ parityConj (hirotaResidual α δ κ q) x t = 0 := by
  rw [eulerLagrange_field_hirotaHam α δ κ q x t hq, parityConj_hirotaResidual]
  constructor <;> intro h <;> linear_combination h

/-! ### Linear perturbation expansion and factorization reduction -/

/-- Linearized nonlocal Hirota operator around `q₀` applied to a perturbation `σ`:
`i σ_t + α (σ_{xx} - 2 κ q₀² \tilde{σ}^* - 4 κ q₀ σ \tilde{q}₀^*)
+ δ { 6 κ [q₀ \tilde{σ}^* (q₀)_x + q₀ \tilde{q}₀^* σ_x + σ \tilde{q}₀^* (q₀)_x] - σ_{xxx} }`. -/
def hirotaLinResidual (α δ κ : ℝ) (q₀ σ : ℝ → ℝ → ℂ) (x t : ℝ) : ℂ :=
  Complex.I * dtC σ x t +
    α * (dxC2 σ x t - 2 * κ * q₀ x t ^ 2 * parityConj σ x t -
      4 * κ * q₀ x t * σ x t * parityConj q₀ x t) +
    δ * (6 * κ * (q₀ x t * parityConj σ x t * dxC q₀ x t +
        q₀ x t * parityConj q₀ x t * dxC σ x t +
        σ x t * parityConj q₀ x t * dxC q₀ x t) -
      dxC3 σ x t)

/-- Definitional unfolding of `hirotaLinResidual`. -/
theorem hirotaLinResidual_def (α δ κ : ℝ) (q₀ σ : ℝ → ℝ → ℂ) (x t : ℝ) :
    hirotaLinResidual α δ κ q₀ σ x t =
      Complex.I * dtC σ x t +
        α * (dxC2 σ x t - 2 * κ * q₀ x t ^ 2 * parityConj σ x t -
          4 * κ * q₀ x t * σ x t * parityConj q₀ x t) +
        δ * (6 * κ * (q₀ x t * parityConj σ x t * dxC q₀ x t +
            q₀ x t * parityConj q₀ x t * dxC σ x t +
            σ x t * parityConj q₀ x t * dxC q₀ x t) -
          dxC3 σ x t) := rfl

/-- Predicate asserting that `σ` solves the linearized nonlocal Hirota equation around `q₀`. -/
def IsHirotaLinSol (α δ κ : ℝ) (q₀ σ : ℝ → ℝ → ℂ) : Prop :=
  ∀ x t, hirotaLinResidual α δ κ q₀ σ x t = 0

/-- Characterization of `IsHirotaLinSol`. -/
theorem isHirotaLinSol_iff (α δ κ : ℝ) (q₀ σ : ℝ → ℝ → ℂ) :
    IsHirotaLinSol α δ κ q₀ σ ↔ ∀ x t, hirotaLinResidual α δ κ q₀ σ x t = 0 := Iff.rfl

private lemma dxC_add_const_mul_at {f g : ℝ → ℝ → ℂ} (c : ℂ) (x t : ℝ)
    (hf : Differentiable ℝ (fun y ↦ f y t)) (hg : Differentiable ℝ (fun y ↦ g y t)) :
    dxC (fun y s ↦ f y s + c * g y s) x t = dxC f x t + c * dxC g x t := by
  have hd : HasDerivAt (fun y ↦ f y t + c * g y t) (dxC f x t + c * dxC g x t) x := by
    convert (hf x).hasDerivAt.add ((hg x).hasDerivAt.const_mul c) using 1
    simp [dxC]
  exact hd.deriv

private lemma dxC2_add_const_mul_at {f g : ℝ → ℝ → ℂ} (c : ℂ) (x t : ℝ)
    (hf : ContDiff ℝ 3 (fun y ↦ f y t)) (hg : ContDiff ℝ 3 (fun y ↦ g y t)) :
    dxC2 (fun y s ↦ f y s + c * g y s) x t = dxC2 f x t + c * dxC2 g x t := by
  obtain ⟨hf0, hf1, _⟩ := differentiable_space_layers hf
  obtain ⟨hg0, hg1, _⟩ := differentiable_space_layers hg
  have hfun : (fun y ↦ dxC (fun z s ↦ f z s + c * g z s) y t) =
      fun y ↦ dxC f y t + c * dxC g y t := by
    ext y; exact dxC_add_const_mul_at c y t hf0 hg0
  rw [dxC2, dxC, hfun]
  have hd : HasDerivAt (fun y ↦ dxC f y t + c * dxC g y t) (dxC2 f x t + c * dxC2 g x t) x := by
    convert (hf1 x).hasDerivAt.add ((hg1 x).hasDerivAt.const_mul c) using 1
    simp [dxC2, dxC]
  exact hd.deriv

private lemma dxC3_add_const_mul_at {f g : ℝ → ℝ → ℂ} (c : ℂ) (x t : ℝ)
    (hf : ContDiff ℝ 3 (fun y ↦ f y t)) (hg : ContDiff ℝ 3 (fun y ↦ g y t)) :
    dxC3 (fun y s ↦ f y s + c * g y s) x t = dxC3 f x t + c * dxC3 g x t := by
  obtain ⟨_, _, hf2⟩ := differentiable_space_layers hf
  obtain ⟨_, _, hg2⟩ := differentiable_space_layers hg
  have hfun : (fun y ↦ dxC2 (fun z s ↦ f z s + c * g z s) y t) =
      fun y ↦ dxC2 f y t + c * dxC2 g y t := by
    ext y; exact dxC2_add_const_mul_at c y t hf hg
  rw [dxC3, dxC, hfun]
  have hd : HasDerivAt (fun y ↦ dxC2 f y t + c * dxC2 g y t)
      (dxC3 f x t + c * dxC3 g x t) x := by
    convert (hf2 x).hasDerivAt.add ((hg2 x).hasDerivAt.const_mul c) using 1
    simp [dxC3, dxC]
  exact hd.deriv

/-- Exact polynomial expansion in `ε : ℝ` of the nonlocal Hirota residual under the linear
perturbation `q₀ + ε σ`. -/
theorem hirotaResidual_add_smul (α δ κ : ℝ) (q₀ σ : ℝ → ℝ → ℂ) (x t ε : ℝ)
    (hq₀x : ContDiff ℝ 3 (fun y ↦ q₀ y t)) (hσx : ContDiff ℝ 3 (fun y ↦ σ y t))
    (hq₀t : DifferentiableAt ℝ (fun s ↦ q₀ x s) t)
    (hσt : DifferentiableAt ℝ (fun s ↦ σ x s) t) :
    hirotaResidual α δ κ (fun y s ↦ q₀ y s + (ε : ℂ) * σ y s) x t =
      hirotaResidual α δ κ q₀ x t +
        (ε : ℂ) * hirotaLinResidual α δ κ q₀ σ x t +
        (ε : ℂ) ^ 2 * (-2 * α * κ * (σ x t ^ 2 * parityConj q₀ x t +
            2 * q₀ x t * σ x t * parityConj σ x t) +
          6 * δ * κ * (q₀ x t * parityConj σ x t * dxC σ x t +
            σ x t * parityConj σ x t * dxC q₀ x t +
            σ x t * parityConj q₀ x t * dxC σ x t)) +
        (ε : ℂ) ^ 3 * (-2 * α * κ * σ x t ^ 2 * parityConj σ x t +
          6 * δ * κ * σ x t * parityConj σ x t * dxC σ x t) := by
  obtain ⟨hq₀0, _, _⟩ := differentiable_space_layers hq₀x
  obtain ⟨hσ0, _, _⟩ := differentiable_space_layers hσx
  have hdt : dtC (fun y s ↦ q₀ y s + (ε : ℂ) * σ y s) x t =
      dtC q₀ x t + (ε : ℂ) * dtC σ x t := by
    have hd : HasDerivAt (fun s ↦ q₀ x s + (ε : ℂ) * σ x s)
        (dtC q₀ x t + (ε : ℂ) * dtC σ x t) t := by
      convert hq₀t.hasDerivAt.add (hσt.hasDerivAt.const_mul (ε : ℂ)) using 1
      simp [dtC]
    exact hd.deriv
  have hdx1 := dxC_add_const_mul_at (ε : ℂ) x t hq₀0 hσ0
  have hdx2 := dxC2_add_const_mul_at (ε : ℂ) x t hq₀x hσx
  have hdx3 := dxC3_add_const_mul_at (ε : ℂ) x t hq₀x hσx
  have hpc : parityConj (fun y s ↦ q₀ y s + (ε : ℂ) * σ y s) x t =
      parityConj q₀ x t + (ε : ℂ) * parityConj σ x t := by simp
  rw [hirotaResidual, hdt, hdx1, hdx2, hdx3, hpc, hirotaResidual, hirotaLinResidual]
  ring

/-- Characteristic complex coordinate `z = x - i δ μ² t`. -/
def coordZ (δ μ x t : ℝ) : ℂ :=
  (x : ℂ) - Complex.I * (δ : ℂ) * (μ : ℂ) ^ 2 * (t : ℂ)

/-- Definitional unfolding of `coordZ`. -/
theorem coordZ_def (δ μ x t : ℝ) :
    coordZ δ μ x t = (x : ℂ) - Complex.I * (δ : ℂ) * (μ : ℂ) ^ 2 * (t : ℂ) := rfl

/-- Conjugate characteristic complex coordinate `\bar{z} = x + i δ μ² t`. -/
def coordZBar (δ μ x t : ℝ) : ℂ :=
  (x : ℂ) + Complex.I * (δ : ℂ) * (μ : ℂ) ^ 2 * (t : ℂ)

/-- Definitional unfolding of `coordZBar`. -/
theorem coordZBar_def (δ μ x t : ℝ) :
    coordZBar δ μ x t = (x : ℂ) + Complex.I * (δ : ℂ) * (μ : ℂ) ^ 2 * (t : ℂ) := rfl

/-- `coordZBar δ μ x t` is the complex conjugate of `coordZ δ μ x t`. -/
theorem coordZBar_eq_star (δ μ x t : ℝ) :
    coordZBar δ μ x t = starRingEnd ℂ (coordZ δ μ x t) := by
  simp [coordZ, coordZBar]

/-- Spatial coordinate inversion `x = (z + \bar{z}) / 2`. -/
theorem coordZ_add_coordZBar (δ μ x t : ℝ) :
    (coordZ δ μ x t + coordZBar δ μ x t) / 2 = (x : ℂ) := by
  simp only [coordZ, coordZBar]; ring

/-- Time coordinate inversion `t = (i / (2 δ μ²)) (z - \bar{z})` for `δ ≠ 0` and `μ ≠ 0`. -/
theorem coordZ_sub_coordZBar {δ μ : ℝ} (hδ : δ ≠ 0) (hμ : μ ≠ 0) (x t : ℝ) :
    Complex.I / (2 * (δ : ℂ) * (μ : ℂ) ^ 2) * (coordZ δ μ x t - coordZBar δ μ x t) = (t : ℂ) := by
  have hδc : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hδ
  have hμc : (μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hμ
  simp only [coordZ, coordZBar]
  field_simp [hδc, hμc]
  ring_nf
  rw [Complex.I_sq]
  ring

/-- Exponential phase identity `exp(α (\bar{z} - z) / (2 δ)) = exp(i α μ² t)` for `δ ≠ 0`. -/
theorem cexp_coordZBar_sub_coordZ (α : ℝ) {δ : ℝ} (hδ : δ ≠ 0) (μ x t : ℝ) :
    Complex.exp ((α : ℂ) * (coordZBar δ μ x t - coordZ δ μ x t) / (2 * (δ : ℂ))) =
      Complex.exp (Complex.I * (α : ℂ) * (μ : ℂ) ^ 2 * (t : ℂ)) := by
  have hδc : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hδ
  congr 1
  simp only [coordZ, coordZBar]
  field_simp [hδc]
  ring

/-- First auxiliary differential expression
`Aux₁(ξ) = [2 κ (ω - 2) u(ξ)² - 1] ψ(ξ) + ψ''(ξ)`. -/
def aux1 (u ψ : ℂ → ℂ) (κ ω : ℝ) (ξ : ℂ) : ℂ :=
  (2 * (κ : ℂ) * ((ω : ℂ) - 2) * u ξ ^ 2 - 1) * ψ ξ + deriv (deriv ψ) ξ

/-- Definitional unfolding of `aux1`. -/
theorem aux1_def (u ψ : ℂ → ℂ) (κ ω : ℝ) (ξ : ℂ) :
    aux1 u ψ κ ω ξ =
      (2 * (κ : ℂ) * ((ω : ℂ) - 2) * u ξ ^ 2 - 1) * ψ ξ + deriv (deriv ψ) ξ := rfl

/-- Second auxiliary differential expression
`Aux₂(ξ) = μ { 6 κ (1 - ω) u(ξ) u'(ξ) ψ(ξ) + [1 + 6 κ u(ξ)²] ψ'(ξ) - ψ'''(ξ) }`. -/
def aux2 (u ψ : ℂ → ℂ) (κ ω μ : ℝ) (ξ : ℂ) : ℂ :=
  (μ : ℂ) * (6 * (κ : ℂ) * (1 - (ω : ℂ)) * u ξ * deriv u ξ * ψ ξ +
    (1 + 6 * (κ : ℂ) * u ξ ^ 2) * deriv ψ ξ - deriv (deriv (deriv ψ)) ξ)

/-- Definitional unfolding of `aux2`. -/
theorem aux2_def (u ψ : ℂ → ℂ) (κ ω μ : ℝ) (ξ : ℂ) :
    aux2 u ψ κ ω μ ξ =
      (μ : ℂ) * (6 * (κ : ℂ) * (1 - (ω : ℂ)) * u ξ * deriv u ξ * ψ ξ +
        (1 + 6 * (κ : ℂ) * u ξ ^ 2) * deriv ψ ξ - deriv (deriv (deriv ψ)) ξ) := rfl

/-- Wronskian `W(u, ψ)(ξ) = u(ξ) ψ'(ξ) - u'(ξ) ψ(ξ)` of two complex functions. -/
def wronskian (u ψ : ℂ → ℂ) (ξ : ℂ) : ℂ :=
  u ξ * deriv ψ ξ - deriv u ξ * ψ ξ

/-- Definitional unfolding of `wronskian`. -/
theorem wronskian_def (u ψ : ℂ → ℂ) (ξ : ℂ) :
    wronskian u ψ ξ = u ξ * deriv ψ ξ - deriv u ξ * ψ ξ := rfl

/-- Parity-conjugate evaluation of the traveling-wave background `q₀` and perturbation `σ` on a
`starRingEnd ℂ`-invariant set `U ⊆ ℂ` when `u, ψ` are Schwarz-symmetric, `u` is even, and
`ψ(-ξ) = ω ψ(ξ)`. -/
theorem parityConj_ansatz_on {U : Set ℂ} (hU_conj : ∀ ξ ∈ U, starRingEnd ℂ ξ ∈ U)
    {u ψ : ℂ → ℂ} (ω : ℝ)
    (hu_conj : ∀ ξ ∈ U, u (starRingEnd ℂ ξ) = starRingEnd ℂ (u ξ))
    (hu_even : ∀ ξ ∈ U, u (-ξ) = u ξ)
    (hψ_conj : ∀ ξ ∈ U, ψ (starRingEnd ℂ ξ) = starRingEnd ℂ (ψ ξ))
    (hψ_parity : ∀ ξ ∈ U, ψ (-ξ) = (ω : ℂ) * ψ ξ)
    (α δ μ a x t : ℝ) (hx : (μ : ℂ) * coordZ δ μ x t ∈ U) :
    parityConj
        (fun y s ↦ (μ : ℂ) * Complex.exp (Complex.I * α * μ ^ 2 * s) *
          u ((μ : ℂ) * coordZ δ μ y s)) x t =
        (μ : ℂ) * Complex.exp (-Complex.I * α * μ ^ 2 * t) *
          u ((μ : ℂ) * coordZ δ μ x t) ∧
      parityConj
        (fun y s ↦ Complex.I * a * Complex.exp (Complex.I * α * μ ^ 2 * s) *
          ψ ((μ : ℂ) * coordZ δ μ y s)) x t =
        -Complex.I * a * Complex.exp (-Complex.I * α * μ ^ 2 * t) * ω *
          ψ ((μ : ℂ) * coordZ δ μ x t) := by
  set ξ : ℂ := (μ : ℂ) * coordZ δ μ x t
  have hξ_conj : starRingEnd ℂ ξ ∈ U := hU_conj ξ hx
  have harg : (μ : ℂ) * coordZ δ μ (-x) t = -starRingEnd ℂ ξ := by
    simp only [ξ, coordZ, map_mul, map_sub, Complex.conj_ofReal, Complex.conj_I,
      map_pow, Complex.ofReal_neg]
    ring
  have hu_val : u ((μ : ℂ) * coordZ δ μ (-x) t) = starRingEnd ℂ (u ξ) := by
    rw [harg, hu_even (starRingEnd ℂ ξ) hξ_conj, hu_conj ξ hx]
  have hψ_val : ψ ((μ : ℂ) * coordZ δ μ (-x) t) = (ω : ℂ) * starRingEnd ℂ (ψ ξ) := by
    rw [harg, hψ_parity (starRingEnd ℂ ξ) hξ_conj, hψ_conj ξ hx]
  have hexp : starRingEnd ℂ (Complex.exp (Complex.I * (α : ℂ) * (μ : ℂ) ^ 2 * (t : ℂ))) =
      Complex.exp (-Complex.I * (α : ℂ) * (μ : ℂ) ^ 2 * (t : ℂ)) := by
    rw [← Complex.exp_conj]
    congr 1
    simp only [map_mul, map_pow, Complex.conj_I, Complex.conj_ofReal]
  refine ⟨?_, ?_⟩
  · simp only [parityConj, map_mul, Complex.conj_ofReal, hexp, hu_val,
      RingHomCompTriple.comp_apply, RingHom.id_apply]
  · simp only [parityConj, map_mul, Complex.conj_I, Complex.conj_ofReal, hexp, hψ_val,
      RingHomCompTriple.comp_apply, RingHom.id_apply]
    ring

/-- Global version of `parityConj_ansatz_on` on `ℂ`. -/
theorem parityConj_ansatz {u ψ : ℂ → ℂ} (ω : ℝ)
    (hu_conj : ∀ ξ, u (starRingEnd ℂ ξ) = starRingEnd ℂ (u ξ))
    (hu_even : ∀ ξ, u (-ξ) = u ξ)
    (hψ_conj : ∀ ξ, ψ (starRingEnd ℂ ξ) = starRingEnd ℂ (ψ ξ))
    (hψ_parity : ∀ ξ, ψ (-ξ) = (ω : ℂ) * ψ ξ)
    (α δ μ a x t : ℝ) :
    parityConj
        (fun y s ↦ (μ : ℂ) * Complex.exp (Complex.I * α * μ ^ 2 * s) *
          u ((μ : ℂ) * coordZ δ μ y s)) x t =
        (μ : ℂ) * Complex.exp (-Complex.I * α * μ ^ 2 * t) *
          u ((μ : ℂ) * coordZ δ μ x t) ∧
      parityConj
        (fun y s ↦ Complex.I * a * Complex.exp (Complex.I * α * μ ^ 2 * s) *
          ψ ((μ : ℂ) * coordZ δ μ y s)) x t =
        -Complex.I * a * Complex.exp (-Complex.I * α * μ ^ 2 * t) * ω *
          ψ ((μ : ℂ) * coordZ δ μ x t) :=
  parityConj_ansatz_on (U := Set.univ) (fun _ _ ↦ trivial) ω
    (fun ξ _ ↦ hu_conj ξ) (fun ξ _ ↦ hu_even ξ) (fun ξ _ ↦ hψ_conj ξ)
    (fun ξ _ ↦ hψ_parity ξ) α δ μ a x t trivial

private lemma contDiffOn_complex_deriv_layers {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℂ}
    (hf : ContDiffOn ℂ 3 f U) :
    DifferentiableOn ℂ f U ∧
      DifferentiableOn ℂ (deriv f) U ∧
      DifferentiableOn ℂ (deriv (deriv f)) U := by
  have h0 := hf.differentiableOn (by decide)
  have hf1 := hf.deriv_of_isOpen hU (m := 2) (by decide)
  have h1 := hf1.differentiableOn (by decide)
  have hf2 := hf1.deriv_of_isOpen hU (m := 1) (by decide)
  exact ⟨h0, h1, hf2.differentiableOn (by decide)⟩

private lemma hasDerivAt_ofReal (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ (y : ℂ)) 1 x := by
  convert Complex.ofRealCLM.hasFDerivAt.hasDerivAt using 1
  · ext y; simp
  · simp

private lemma hasDerivAt_coordZ_space (δ μ x t : ℝ) :
    HasDerivAt (fun y : ℝ ↦ (μ : ℂ) * coordZ δ μ y t) (μ : ℂ) x := by
  have h2 : HasDerivAt (fun y : ℝ ↦ coordZ δ μ y t) 1 x := by
    convert (hasDerivAt_ofReal x).sub_const
      (Complex.I * (δ : ℂ) * (μ : ℂ) ^ 2 * (t : ℂ)) using 1
    rfl
  convert h2.const_mul (μ : ℂ) using 1
  ring

private lemma hasDerivAt_coordZ_time (δ μ x t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (μ : ℂ) * coordZ δ μ x s)
      (-Complex.I * (δ : ℂ) * (μ : ℂ) ^ 3) t := by
  have h2 : HasDerivAt (fun s : ℝ ↦ coordZ δ μ x s)
      (-(Complex.I * (δ : ℂ) * (μ : ℂ) ^ 2 * 1)) t := by
    convert (hasDerivAt_const t (x : ℂ)).sub
      ((hasDerivAt_ofReal t).const_mul (Complex.I * (δ : ℂ) * (μ : ℂ) ^ 2)) using 1
    · rfl
    · ring
  convert h2.const_mul (μ : ℂ) using 1
  ring

private lemma hasDerivAt_comp_coordZ_space {U : Set ℂ} (hU : IsOpen U) {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F U) (δ μ x t : ℝ)
    (hx : (μ : ℂ) * coordZ δ μ x t ∈ U) :
    HasDerivAt (fun y : ℝ ↦ F ((μ : ℂ) * coordZ δ μ y t))
      ((μ : ℂ) * deriv F ((μ : ℂ) * coordZ δ μ x t)) x := by
  have hFd := hF.differentiableAt (hU.mem_nhds hx)
  convert hFd.hasDerivAt.scomp x (hasDerivAt_coordZ_space δ μ x t) using 1
  rfl

private lemma hasDerivAt_comp_coordZ_time {U : Set ℂ} (hU : IsOpen U) {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F U) (δ μ x t : ℝ)
    (hx : (μ : ℂ) * coordZ δ μ x t ∈ U) :
    HasDerivAt (fun s : ℝ ↦ F ((μ : ℂ) * coordZ δ μ x s))
      ((-Complex.I * (δ : ℂ) * (μ : ℂ) ^ 3) * deriv F ((μ : ℂ) * coordZ δ μ x t)) t := by
  have hFd := hF.differentiableAt (hU.mem_nhds hx)
  convert hFd.hasDerivAt.scomp t (hasDerivAt_coordZ_time δ μ x t) using 1
  rfl

private lemma eventuallyEq_coordZ_space {U : Set ℂ} (hU : IsOpen U) (δ μ x t : ℝ)
    (hx : (μ : ℂ) * coordZ δ μ x t ∈ U) :
    ∀ᶠ y in nhds x, (μ : ℂ) * coordZ δ μ y t ∈ U := by
  have hcont : Continuous (fun y : ℝ ↦ (μ : ℂ) * coordZ δ μ y t) := by
    simp only [coordZ]; fun_prop
  exact hcont.continuousAt.preimage_mem_nhds (hU.mem_nhds hx)

private lemma eventuallyEq_coordZ_time {U : Set ℂ} (hU : IsOpen U) (δ μ x t : ℝ)
    (hx : (μ : ℂ) * coordZ δ μ x t ∈ U) :
    ∀ᶠ s in nhds t, (μ : ℂ) * coordZ δ μ x s ∈ U := by
  have hcont : Continuous (fun s : ℝ ↦ (μ : ℂ) * coordZ δ μ x s) := by
    simp only [coordZ]; fun_prop
  exact hcont.continuousAt.preimage_mem_nhds (hU.mem_nhds hx)

private lemma dxC_ansatz_of_eqOn {U : Set ℂ} (hU : IsOpen U) {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F U) (g : ℝ → ℝ → ℂ) (c : ℂ) (δ μ t : ℝ)
    (hg : ∀ y : ℝ, (μ : ℂ) * coordZ δ μ y t ∈ U →
      g y t = c * F ((μ : ℂ) * coordZ δ μ y t)) :
    ∀ y : ℝ, (μ : ℂ) * coordZ δ μ y t ∈ U →
      dxC g y t = (c * (μ : ℂ)) * deriv F ((μ : ℂ) * coordZ δ μ y t) := by
  intro y hy
  have hev : (fun z : ℝ ↦ g z t) =ᶠ[nhds y]
      fun z : ℝ ↦ c * F ((μ : ℂ) * coordZ δ μ z t) :=
    (eventuallyEq_coordZ_space hU δ μ y t hy).mono fun z hz ↦ hg z hz
  have hd := (hasDerivAt_comp_coordZ_space hU hF δ μ y t hy).const_mul c
  rw [dxC, hev.deriv_eq, hd.deriv]
  ring

/-- Factorization of the linearized nonlocal Hirota residual on the traveling-wave ansatz:
on any open set `U ⊆ ℂ` where `u, ψ` are `C^3` complex-differentiable,
`hirotaLinResidual α δ κ q₀ σ x t = i a μ² e^{i α μ² t} [α Aux₁(μ z) + δ Aux₂(μ z)]`. -/
theorem hirotaLinResidual_ansatz (α δ κ μ a ω : ℝ) {U : Set ℂ} (hU : IsOpen U)
    {u ψ : ℂ → ℂ} (hu : ContDiffOn ℂ 3 u U) (hψ : ContDiffOn ℂ 3 ψ U)
    (q₀ σ : ℝ → ℝ → ℂ) (x t : ℝ) (hx : (μ : ℂ) * coordZ δ μ x t ∈ U)
    (hq₀ : ∀ y s, (μ : ℂ) * coordZ δ μ y s ∈ U →
      q₀ y s = (μ : ℂ) * Complex.exp (Complex.I * α * μ ^ 2 * s) *
        u ((μ : ℂ) * coordZ δ μ y s))
    (hσ : ∀ y s, (μ : ℂ) * coordZ δ μ y s ∈ U →
      σ y s = Complex.I * a * Complex.exp (Complex.I * α * μ ^ 2 * s) *
        ψ ((μ : ℂ) * coordZ δ μ y s))
    (hq₀_conj : parityConj q₀ x t =
      (μ : ℂ) * Complex.exp (-Complex.I * α * μ ^ 2 * t) *
        u ((μ : ℂ) * coordZ δ μ x t))
    (hσ_conj : parityConj σ x t =
      -Complex.I * a * Complex.exp (-Complex.I * α * μ ^ 2 * t) * ω *
        ψ ((μ : ℂ) * coordZ δ μ x t)) :
    hirotaLinResidual α δ κ q₀ σ x t =
      Complex.I * (a : ℂ) * (μ : ℂ) ^ 2 *
        Complex.exp (Complex.I * (α : ℂ) * (μ : ℂ) ^ 2 * (t : ℂ)) *
        ((α : ℂ) * aux1 u ψ κ ω ((μ : ℂ) * coordZ δ μ x t) +
          (δ : ℂ) * aux2 u ψ κ ω μ ((μ : ℂ) * coordZ δ μ x t)) := by
  obtain ⟨hu0, _, _⟩ := contDiffOn_complex_deriv_layers hU hu
  obtain ⟨hψ0, hψ1, hψ2⟩ := contDiffOn_complex_deriv_layers hU hψ
  set E : ℂ := Complex.exp (Complex.I * (α : ℂ) * (μ : ℂ) ^ 2 * (t : ℂ))
  set Em : ℂ := Complex.exp (-Complex.I * (α : ℂ) * (μ : ℂ) ^ 2 * (t : ℂ))
  set ξ : ℂ := (μ : ℂ) * coordZ δ μ x t
  have hEE : E * Em = 1 := by
    simp only [E, Em, ← Complex.exp_add]
    rw [show Complex.I * (α : ℂ) * (μ : ℂ) ^ 2 * (t : ℂ) +
      -Complex.I * (α : ℂ) * (μ : ℂ) ^ 2 * (t : ℂ) = 0 by ring, Complex.exp_zero]
  have hq₀_val : q₀ x t = (μ : ℂ) * E * u ξ := hq₀ x t hx
  have hσ_val : σ x t = Complex.I * (a : ℂ) * E * ψ ξ := hσ x t hx
  have hdx_q₀ : dxC q₀ x t = ((μ : ℂ) * E * (μ : ℂ)) * deriv u ξ :=
    dxC_ansatz_of_eqOn hU hu0 q₀ ((μ : ℂ) * E) δ μ t
      (fun y hy ↦ by simpa [E, mul_assoc] using hq₀ y t hy) x hx
  have hdx_σ_near := dxC_ansatz_of_eqOn hU hψ0 σ (Complex.I * (a : ℂ) * E) δ μ t
    (fun y hy ↦ by simpa [E, mul_assoc] using hσ y t hy)
  have hdx2_σ_near := dxC_ansatz_of_eqOn hU hψ1 (dxC σ)
    (Complex.I * (a : ℂ) * E * (μ : ℂ)) δ μ t hdx_σ_near
  have hdx3_σ := dxC_ansatz_of_eqOn hU hψ2 (dxC2 σ)
    (Complex.I * (a : ℂ) * E * (μ : ℂ) * (μ : ℂ)) δ μ t hdx2_σ_near x hx
  have hdt_σ : dtC σ x t = Complex.I * (a : ℂ) * E *
      (Complex.I * (α : ℂ) * (μ : ℂ) ^ 2 * ψ ξ -
        Complex.I * (δ : ℂ) * (μ : ℂ) ^ 3 * deriv ψ ξ) := by
    have hev : (fun s : ℝ ↦ σ x s) =ᶠ[nhds t]
        fun s : ℝ ↦ (Complex.I * (a : ℂ)) *
          (Complex.exp (Complex.I * (α : ℂ) * (μ : ℂ) ^ 2 * (s : ℂ)) *
            ψ ((μ : ℂ) * coordZ δ μ x s)) :=
      (eventuallyEq_coordZ_time hU δ μ x t hx).mono fun s hs ↦ by
        simpa [mul_assoc] using hσ x s hs
    have hphase : HasDerivAt
        (fun s : ℝ ↦ Complex.exp (Complex.I * (α : ℂ) * (μ : ℂ) ^ 2 * (s : ℂ)))
        ((Complex.I * (α : ℂ) * (μ : ℂ) ^ 2) * E) t := by
      convert ((hasDerivAt_ofReal t).const_mul (Complex.I * (α : ℂ) * (μ : ℂ) ^ 2)).cexp using 1
      ring
    have hmul : HasDerivAt
        (fun s : ℝ ↦ (Complex.I * (a : ℂ)) *
          (Complex.exp (Complex.I * (α : ℂ) * (μ : ℂ) ^ 2 * (s : ℂ)) *
            ψ ((μ : ℂ) * coordZ δ μ x s)))
        ((Complex.I * (a : ℂ)) * (((Complex.I * (α : ℂ) * (μ : ℂ) ^ 2) * E) * ψ ξ +
          E * ((-Complex.I * (δ : ℂ) * (μ : ℂ) ^ 3) * deriv ψ ξ))) t := by
      convert (hphase.mul (hasDerivAt_comp_coordZ_time hU hψ0 δ μ x t hx)).const_mul
        (Complex.I * (a : ℂ)) using 1
    rw [dtC, hev.deriv_eq, hmul.deriv]; ring
  dsimp only [hirotaLinResidual, dxC3, dxC2]
  rw [hdt_σ, hq₀_val, hσ_val, hdx_q₀, hdx_σ_near x hx, hdx2_σ_near x hx,
    hdx3_σ, hq₀_conj, hσ_conj, aux1, aux2]
  calc
    _ = Complex.I * (a : ℂ) * (μ : ℂ) ^ 2 * E *
          ((α : ℂ) * ((2 * (κ : ℂ) * ((ω : ℂ) * (E * Em) - 2 * (E * Em)) * u ξ ^ 2 +
              Complex.I ^ 2) * ψ ξ + deriv (deriv ψ) ξ) +
            (δ : ℂ) * ((μ : ℂ) * (6 * (κ : ℂ) * ((E * Em) - (ω : ℂ) * (E * Em)) *
                u ξ * deriv u ξ * ψ ξ +
              (-Complex.I ^ 2 + 6 * (κ : ℂ) * (E * Em) * u ξ ^ 2) * deriv ψ ξ -
              deriv (deriv (deriv ψ)) ξ))) := by ring
    _ = _ := by rw [hEE, Complex.I_sq]; ring

/-- Differential identity linking `Aux₁`, `Aux₂`, and the Wronskian `W(u, ψ)`:
`μ ∂_ξ Aux₁(ξ) = -Aux₂(ξ) + 2 κ (ω + 1) μ u(ξ) W(u, ψ)(ξ)`. -/
theorem deriv_aux1_add_aux2 (κ ω μ : ℝ) {U : Set ℂ} (hU : IsOpen U) {u ψ : ℂ → ℂ}
    (hu : ContDiffOn ℂ 1 u U) (hψ : ContDiffOn ℂ 3 ψ U) {ξ : ℂ} (hξ : ξ ∈ U) :
    (μ : ℂ) * deriv (aux1 u ψ κ ω) ξ =
      -aux2 u ψ κ ω μ ξ +
        2 * (κ : ℂ) * ((ω : ℂ) + 1) * (μ : ℂ) * u ξ * wronskian u ψ ξ := by
  have hu0 : DifferentiableAt ℂ u ξ :=
    (hu.differentiableOn (by decide)).differentiableAt (hU.mem_nhds hξ)
  obtain ⟨hψ0, _, hψ2⟩ := contDiffOn_complex_deriv_layers hU hψ
  have hψ0d := hψ0.differentiableAt (hU.mem_nhds hξ)
  have hψ2d := hψ2.differentiableAt (hU.mem_nhds hξ)
  have hcoeff := ((hu0.hasDerivAt.pow 2).const_mul (2 * (κ : ℂ) * ((ω : ℂ) - 2))).sub_const 1
  have haux : HasDerivAt (aux1 u ψ κ ω)
      (((2 * (κ : ℂ) * ((ω : ℂ) - 2) * (2 * u ξ ^ (2 - 1) * deriv u ξ)) * ψ ξ +
        (2 * (κ : ℂ) * ((ω : ℂ) - 2) * u ξ ^ 2 - 1) * deriv ψ ξ) +
        deriv (deriv (deriv ψ)) ξ) ξ := by
    convert (hcoeff.mul hψ0d.hasDerivAt).add hψ2d.hasDerivAt using 1
    ext z; rfl
  rw [haux.deriv, aux2, wronskian]
  norm_num; ring

private lemma deriv_eq_zero_of_eqOn_open {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℂ}
    (hf : ∀ ξ ∈ U, f ξ = 0) {ξ : ℂ} (hξ : ξ ∈ U) :
    deriv f ξ = 0 := by
  have hev : f =ᶠ[nhds ξ] fun _ ↦ (0 : ℂ) :=
    Filter.eventually_of_mem (hU.mem_nhds hξ) hf
  rw [hev.deriv_eq, deriv_const]

/-- Pointwise Sturm–Liouville reduction (`ω = -1`): if `ψ'' - 6 κ u² ψ = ψ` on an open set
`U ⊆ ℂ`, then the traveling-wave perturbation solves the linearized nonlocal Hirota equation
wherever `μ z(x, t) ∈ U`. -/
theorem hirotaLinResidual_eq_zero_of_sturmLiouville_on (α δ κ μ a : ℝ) {U : Set ℂ}
    (hU : IsOpen U) {u ψ : ℂ → ℂ} (hu : ContDiffOn ℂ 3 u U) (hψ : ContDiffOn ℂ 3 ψ U)
    (hSL : ∀ ξ ∈ U, deriv (deriv ψ) ξ - 6 * (κ : ℂ) * u ξ ^ 2 * ψ ξ = ψ ξ)
    (q₀ σ : ℝ → ℝ → ℂ) (x t : ℝ) (hx : (μ : ℂ) * coordZ δ μ x t ∈ U)
    (hq₀ : ∀ y s, (μ : ℂ) * coordZ δ μ y s ∈ U →
      q₀ y s = (μ : ℂ) * Complex.exp (Complex.I * α * μ ^ 2 * s) *
        u ((μ : ℂ) * coordZ δ μ y s))
    (hσ : ∀ y s, (μ : ℂ) * coordZ δ μ y s ∈ U →
      σ y s = Complex.I * a * Complex.exp (Complex.I * α * μ ^ 2 * s) *
        ψ ((μ : ℂ) * coordZ δ μ y s))
    (hq₀_conj : parityConj q₀ x t =
      (μ : ℂ) * Complex.exp (-Complex.I * α * μ ^ 2 * t) *
        u ((μ : ℂ) * coordZ δ μ x t))
    (hσ_conj : parityConj σ x t =
      -Complex.I * a * Complex.exp (-Complex.I * α * μ ^ 2 * t) * (-1 : ℝ) *
        ψ ((μ : ℂ) * coordZ δ μ x t)) :
    hirotaLinResidual α δ κ q₀ σ x t = 0 := by
  have haux1_eq : ∀ ξ ∈ U, aux1 u ψ κ (-1) ξ = 0 := by
    intro ξ hξ
    have h := hSL ξ hξ
    simp only [aux1, Complex.ofReal_neg, Complex.ofReal_one]
    linear_combination h
  have haux1_deriv := deriv_eq_zero_of_eqOn_open hU haux1_eq hx
  have haux2_eq : aux2 u ψ κ (-1) μ ((μ : ℂ) * coordZ δ μ x t) = 0 := by
    have h := deriv_aux1_add_aux2 κ (-1) μ hU (hu.of_le (by decide)) hψ hx
    rw [haux1_deriv] at h
    simp only [mul_zero, Complex.ofReal_neg, Complex.ofReal_one, neg_add_cancel, zero_mul,
      add_zero] at h
    exact neg_eq_zero.mp h.symm
  rw [hirotaLinResidual_ansatz α δ κ μ a (-1) hU hu hψ q₀ σ x t hx hq₀ hσ hq₀_conj hσ_conj,
    haux1_eq _ hx, haux2_eq]
  ring

/-- Global Sturm–Liouville reduction (`ω = -1`): for smooth Schwarz-symmetric even `u` and odd
`ψ` solving `ψ'' - 6 κ u² ψ = ψ`, the traveling-wave perturbation solves the linearized nonlocal
Hirota equation on all of `ℝ × ℝ`. -/
theorem isHirotaLinSol_of_sturmLiouville (α δ κ μ a : ℝ) {u ψ : ℂ → ℂ}
    (hu : ContDiff ℂ 3 u) (hψ : ContDiff ℂ 3 ψ)
    (hu_conj : ∀ ξ, u (starRingEnd ℂ ξ) = starRingEnd ℂ (u ξ))
    (hu_even : ∀ ξ, u (-ξ) = u ξ)
    (hψ_conj : ∀ ξ, ψ (starRingEnd ℂ ξ) = starRingEnd ℂ (ψ ξ))
    (hψ_odd : ∀ ξ, ψ (-ξ) = -ψ ξ)
    (hSL : ∀ ξ, deriv (deriv ψ) ξ - 6 * (κ : ℂ) * u ξ ^ 2 * ψ ξ = ψ ξ) :
    IsHirotaLinSol α δ κ
      (fun x t ↦ (μ : ℂ) * Complex.exp (Complex.I * α * μ ^ 2 * t) *
        u ((μ : ℂ) * coordZ δ μ x t))
      (fun x t ↦ Complex.I * a * Complex.exp (Complex.I * α * μ ^ 2 * t) *
        ψ ((μ : ℂ) * coordZ δ μ x t)) := by
  intro x t
  have hpc := parityConj_ansatz (-1) hu_conj hu_even hψ_conj
    (fun ξ ↦ by simpa using hψ_odd ξ) α δ μ a x t
  exact hirotaLinResidual_eq_zero_of_sturmLiouville_on α δ κ μ a isOpen_univ
    hu.contDiffOn hψ.contDiffOn (fun ξ _ ↦ hSL ξ) _ _ x t trivial
    (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) hpc.1 hpc.2

/-- Pointwise cubic NLS reduction (`ω = 1`, `ψ = u`): if `u'' - 2 κ u³ = u` on an open set
`U ⊆ ℂ`, then the even traveling-wave perturbation solves the linearized nonlocal Hirota equation
wherever `μ z(x, t) ∈ U`. -/
theorem hirotaLinResidual_eq_zero_of_cubicNLS_on (α δ κ μ a : ℝ) {U : Set ℂ}
    (hU : IsOpen U) {u : ℂ → ℂ} (hu : ContDiffOn ℂ 3 u U)
    (hu_eq : ∀ ξ ∈ U, deriv (deriv u) ξ - 2 * (κ : ℂ) * u ξ ^ 3 = u ξ)
    (q₀ σ : ℝ → ℝ → ℂ) (x t : ℝ) (hx : (μ : ℂ) * coordZ δ μ x t ∈ U)
    (hq₀ : ∀ y s, (μ : ℂ) * coordZ δ μ y s ∈ U →
      q₀ y s = (μ : ℂ) * Complex.exp (Complex.I * α * μ ^ 2 * s) *
        u ((μ : ℂ) * coordZ δ μ y s))
    (hσ : ∀ y s, (μ : ℂ) * coordZ δ μ y s ∈ U →
      σ y s = Complex.I * a * Complex.exp (Complex.I * α * μ ^ 2 * s) *
        u ((μ : ℂ) * coordZ δ μ y s))
    (hq₀_conj : parityConj q₀ x t =
      (μ : ℂ) * Complex.exp (-Complex.I * α * μ ^ 2 * t) *
        u ((μ : ℂ) * coordZ δ μ x t))
    (hσ_conj : parityConj σ x t =
      -Complex.I * a * Complex.exp (-Complex.I * α * μ ^ 2 * t) * (1 : ℝ) *
        u ((μ : ℂ) * coordZ δ μ x t)) :
    hirotaLinResidual α δ κ q₀ σ x t = 0 := by
  have haux1_eq : ∀ ξ ∈ U, aux1 u u κ 1 ξ = 0 := by
    intro ξ hξ
    have h := hu_eq ξ hξ
    simp only [aux1, Complex.ofReal_one]
    linear_combination h
  have haux1_deriv := deriv_eq_zero_of_eqOn_open hU haux1_eq hx
  have hwr : wronskian u u ((μ : ℂ) * coordZ δ μ x t) = 0 := by
    simp [wronskian, mul_comm]
  have haux2_eq : aux2 u u κ 1 μ ((μ : ℂ) * coordZ δ μ x t) = 0 := by
    have h := deriv_aux1_add_aux2 κ 1 μ hU (hu.of_le (by decide)) hu hx
    rw [haux1_deriv, hwr] at h
    simp only [mul_zero, add_zero] at h
    exact neg_eq_zero.mp h.symm
  rw [hirotaLinResidual_ansatz α δ κ μ a 1 hU hu hu q₀ σ x t hx hq₀ hσ hq₀_conj hσ_conj,
    haux1_eq _ hx, haux2_eq]
  ring

/-- Global cubic NLS reduction (`ω = 1`, `ψ = u`): for smooth Schwarz-symmetric even `u` solving
`u'' - 2 κ u³ = u`, the even traveling-wave perturbation solves the linearized nonlocal Hirota
equation on all of `ℝ × ℝ`. -/
theorem isHirotaLinSol_of_cubicNLS (α δ κ μ a : ℝ) {u : ℂ → ℂ}
    (hu : ContDiff ℂ 3 u)
    (hu_conj : ∀ ξ, u (starRingEnd ℂ ξ) = starRingEnd ℂ (u ξ))
    (hu_even : ∀ ξ, u (-ξ) = u ξ)
    (hu_eq : ∀ ξ, deriv (deriv u) ξ - 2 * (κ : ℂ) * u ξ ^ 3 = u ξ) :
    IsHirotaLinSol α δ κ
      (fun x t ↦ (μ : ℂ) * Complex.exp (Complex.I * α * μ ^ 2 * t) *
        u ((μ : ℂ) * coordZ δ μ x t))
      (fun x t ↦ Complex.I * a * Complex.exp (Complex.I * α * μ ^ 2 * t) *
        u ((μ : ℂ) * coordZ δ μ x t)) := by
  intro x t
  have hpc := parityConj_ansatz 1 hu_conj hu_even hu_conj
    (fun ξ ↦ by simpa using hu_even ξ) α δ μ a x t
  exact hirotaLinResidual_eq_zero_of_cubicNLS_on α δ κ μ a isOpen_univ
    hu.contDiffOn (fun ξ _ ↦ hu_eq ξ) _ _ x t trivial
    (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) hpc.1 hpc.2

/-- Counterexample to the duplicated `t` factor in `q_0^*(-x, t) = μ e^{-i t α μ^2 t} u[μ z]`
(`arXiv:2112.12206v1`, line 129): for `u(ξ) = 1`, `α = π / 2`, `μ = 1`, `x = 0`, `t = 2`, the
actual complex parity conjugate is `-1` whereas the printed formula evaluates to `1`. -/
theorem errata_line129_counterexample (δ : ℝ) :
    let u : ℂ → ℂ := fun _ ↦ 1
    let q₀ : ℝ → ℝ → ℂ :=
      fun x t ↦ (1 : ℂ) * Complex.exp (Complex.I * (Real.pi / 2) * 1 ^ 2 * t) *
        u (1 * coordZ δ 1 x t)
    parityConj q₀ 0 2 ≠
      (1 : ℂ) * Complex.exp (-Complex.I * 2 * (Real.pi / 2) * 1 ^ 2 * 2) *
        u (1 * coordZ δ 1 0 2) := by
  intro u q₀
  have hL : parityConj q₀ 0 2 = -1 := by
    simp only [q₀, u, parityConj, mul_one, one_pow, one_mul]
    rw [← Complex.exp_conj]
    simp only [map_mul, map_div₀, map_ofNat, Complex.conj_I, Complex.conj_ofReal]
    have hexp : Complex.exp (-Complex.I * ((Real.pi : ℂ) / 2) * ((2 : ℝ) : ℂ)) =
        Complex.exp (-(Real.pi * Complex.I)) := by
      congr 1; push_cast; ring
    rw [hexp, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
  have hR : (1 : ℂ) * Complex.exp (-Complex.I * 2 * (Real.pi / 2) * 1 ^ 2 * 2) *
      u (1 * coordZ δ 1 0 2) = 1 := by
    simp only [u, mul_one, one_pow, one_mul]
    rw [show (-Complex.I * 2 * (Real.pi / 2) * 2 : ℂ) = -(2 * Real.pi * Complex.I) by ring]
    rw [Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one]
  rw [hL, hR]
  norm_num

end Papers.arxiv_2112_12206

end

end
