module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sradharam Swain, Bikash Sahoo, and Manjit
   Singh, "Group invariant solutions and Conservation laws of the nonlinear Gardner-Kawahara
   equation", arXiv:2104.01427 (2021-04-03), https://arxiv.org/abs/2104.01427. Original paper
   copyright (c) 2021 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no endorsement by
   the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Nonlinear Gardner–Kawahara Equation and Traveling-Wave Reduction

This module formalizes the extended KdV equation, the nonlinear Gardner–Kawahara (NLGK) equation,
its Kawahara specialization, classical solution predicates, spacetime translation invariance, and
the traveling-wave Lie symmetry reduction to a fifth-order nonlinear ordinary differential equation.

## Main declarations

- Differential operators and invariance formulas: `Papers.arxiv_2104_01427.dt`,
  `Papers.arxiv_2104_01427.dxIter`,
  `Papers.arxiv_2104_01427.dt_comp_sub`, `Papers.arxiv_2104_01427.dxIter_comp_sub`,
  `Papers.arxiv_2104_01427.dt_translate`, `Papers.arxiv_2104_01427.dxIter_translate`.
- PDE and ODE residuals: `Papers.arxiv_2104_01427.extKdvResidual`,
  `Papers.arxiv_2104_01427.nlgkResidual`,
  `Papers.arxiv_2104_01427.kawaharaResidual`, `Papers.arxiv_2104_01427.nlgkOdeResidual`,
  `Papers.arxiv_2104_01427.extKdvResidual_gam_zero`,
  `Papers.arxiv_2104_01427.nlgkResidual_al_zero`.
- Solution predicates: `Papers.arxiv_2104_01427.IsExtKdvSolutionOn`,
  `Papers.arxiv_2104_01427.IsExtKdvSolution`,
  `Papers.arxiv_2104_01427.IsNlgkSolutionOn`, `Papers.arxiv_2104_01427.IsNlgkSolution`,
  `Papers.arxiv_2104_01427.IsKawaharaSolutionOn`, `Papers.arxiv_2104_01427.IsKawaharaSolution`,
  `Papers.arxiv_2104_01427.IsNlgkOdeSolutionOn`, `Papers.arxiv_2104_01427.IsNlgkOdeSolution`,
  `Papers.arxiv_2104_01427.isNlgkSolutionOn_of_contDiffOn`,
  `Papers.arxiv_2104_01427.isNlgkSolutionOn_iff_isExtKdvSolutionOn_zero`,
  `Papers.arxiv_2104_01427.isNlgkSolutionOn_translate`.
- Traveling-wave reduction and witnesses: `Papers.arxiv_2104_01427.nlgkResidual_comp_sub`,
  `Papers.arxiv_2104_01427.isNlgkSolutionOn_comp_sub_iff`,
  `Papers.arxiv_2104_01427.isNlgkSolution_comp_sub_iff`,
  `Papers.arxiv_2104_01427.isNlgkSolution_const`,
  `Papers.arxiv_2104_01427.isNlgkOdeSolution_const`,
  `Papers.arxiv_2104_01427.not_isNlgkSolution_add`,
  `Papers.arxiv_2104_01427.exists_contDiff_not_isNlgkSolution`.

## Source correspondence

Cites `mat-template.tex`:
- Section 1: `Papers.arxiv_2104_01427.extKdvResidual`,
  `Papers.arxiv_2104_01427.IsExtKdvSolutionOn`, `Papers.arxiv_2104_01427.IsExtKdvSolution`.
- Section 1: `Papers.arxiv_2104_01427.nlgkResidual`,
  `Papers.arxiv_2104_01427.extKdvResidual_gam_zero`, `Papers.arxiv_2104_01427.IsNlgkSolutionOn`,
  `Papers.arxiv_2104_01427.IsNlgkSolution`,
  `Papers.arxiv_2104_01427.isNlgkSolutionOn_iff_isExtKdvSolutionOn_zero`,
  `Papers.arxiv_2104_01427.kawaharaResidual`, `Papers.arxiv_2104_01427.nlgkResidual_al_zero`,
  `Papers.arxiv_2104_01427.IsKawaharaSolutionOn`, `Papers.arxiv_2104_01427.IsKawaharaSolution`.
- Section 2 (`\label{NLGK:sec2}`, `\label{eq2.16}`–`\label{eq2.17}`):
  `Papers.arxiv_2104_01427.nlgkOdeResidual`, `Papers.arxiv_2104_01427.IsNlgkOdeSolutionOn`,
  `Papers.arxiv_2104_01427.IsNlgkOdeSolution`, `Papers.arxiv_2104_01427.nlgkResidual_comp_sub`,
  `Papers.arxiv_2104_01427.isNlgkSolutionOn_comp_sub_iff`,
  `Papers.arxiv_2104_01427.isNlgkSolution_comp_sub_iff`.

## Source notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2104_01427

open Set

/-! ### Partial derivative operators and coordinate symmetries -/

/-- Time derivative $\partial_t u(x, t)$ of a spacetime function `u : ℝ × ℝ → ℝ` at `p = (x, t)`,
taken along the second coordinate. -/
def dt (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  deriv (fun s ↦ u (p.1, s)) p.2

/-- Definitional formula for `Papers.arxiv_2104_01427.dt`. -/
lemma dt_def (u : ℝ × ℝ → ℝ) : dt u = fun p ↦ deriv (fun s ↦ u (p.1, s)) p.2 :=
  rfl

/-- Pointwise evaluation of `Papers.arxiv_2104_01427.dt`. -/
@[simp, grind =] lemma dt_apply (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    dt u p = deriv (fun s ↦ u (p.1, s)) p.2 :=
  rfl

/-- Iterated spatial derivative $\partial_x^k u(x, t)$ of order `k` for `u : ℝ × ℝ → ℝ` at
`p = (x, t)`, taken along the first coordinate. -/
def dxIter (k : ℕ) (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  iteratedDeriv k (fun y ↦ u (y, p.2)) p.1

/-- Definitional formula for `Papers.arxiv_2104_01427.dxIter`. -/
lemma dxIter_def (k : ℕ) (u : ℝ × ℝ → ℝ) :
    dxIter k u = fun p ↦ iteratedDeriv k (fun y ↦ u (y, p.2)) p.1 :=
  rfl

/-- Pointwise evaluation of `Papers.arxiv_2104_01427.dxIter`. -/
@[simp, grind =] lemma dxIter_apply (k : ℕ) (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    dxIter k u p = iteratedDeriv k (fun y ↦ u (y, p.2)) p.1 :=
  rfl

/-- Zeroth-order spatial derivative equals pointwise evaluation. -/
lemma dxIter_zero (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : dxIter 0 u p = u p := by
  simp

/-- First-order spatial derivative equals the ordinary derivative in the first coordinate. -/
lemma dxIter_one (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    dxIter 1 u p = deriv (fun y ↦ u (y, p.2)) p.1 := by
  simp

/-- Inductive step relating order `k + 1` to the spatial derivative of order `k`. -/
lemma dxIter_succ (k : ℕ) (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    dxIter (k + 1) u p = deriv (fun y ↦ dxIter k u (y, p.2)) p.1 := by
  simp only [dxIter_apply, iteratedDeriv_succ]

/-- Chain rule for the time derivative of a traveling-wave profile `(x, t) ↦ U (x - c * t)` at
points where `U` is differentiable at `x - c * t`. -/
theorem dt_comp_sub {U : ℝ → ℝ} {c x t : ℝ} (hU : DifferentiableAt ℝ U (x - c * t)) :
    dt (fun p ↦ U (p.1 - c * p.2)) (x, t) = -c * deriv U (x - c * t) := by
  have hg : HasDerivAt (fun s : ℝ ↦ x - c * s) (-c) t :=
    ((hasDerivAt_const t x).fun_sub ((hasDerivAt_id' t).const_mul c)).congr_deriv (by ring)
  have hcomp : HasDerivAt (fun s ↦ U (x - c * s)) (deriv U (x - c * t) * (-c)) t :=
    hU.hasDerivAt.comp t hg
  rw [dt_apply, hcomp.deriv, mul_comm]

/-- Unconditional shift invariance of iterated spatial derivatives for a traveling-wave profile
`(x, t) ↦ U (x - c * t)`. -/
theorem dxIter_comp_sub (k : ℕ) (U : ℝ → ℝ) (c x t : ℝ) :
    dxIter k (fun p ↦ U (p.1 - c * p.2)) (x, t) = iteratedDeriv k U (x - c * t) := by
  rw [dxIter_apply, iteratedDeriv_comp_sub_const k U (c * t)]

/-- Translation invariance of the time derivative `dt` under spacetime shifts
`(x, t) ↦ (x - s₁, t - s₂)`. -/
theorem dt_translate (u : ℝ × ℝ → ℝ) (s₁ s₂ x t : ℝ) :
    dt (fun p ↦ u (p.1 - s₁, p.2 - s₂)) (x, t) = dt u (x - s₁, t - s₂) := by
  rw [dt_apply, dt_apply]
  exact deriv_comp_sub_const (fun r ↦ u (x - s₁, r)) s₂ t

/-- Translation invariance of iterated spatial derivatives `dxIter` under spacetime shifts
`(x, t) ↦ (x - s₁, t - s₂)`. -/
theorem dxIter_translate (k : ℕ) (u : ℝ × ℝ → ℝ) (s₁ s₂ x t : ℝ) :
    dxIter k (fun p ↦ u (p.1 - s₁, p.2 - s₂)) (x, t) = dxIter k u (x - s₁, t - s₂) := by
  rw [dxIter_apply, dxIter_apply]
  exact congrFun (iteratedDeriv_comp_sub_const k (fun y ↦ u (y, t - s₂)) s₁) x

/-! ### PDE and traveling-wave ODE residuals -/

/-- Pointwise residual of the extended Korteweg–de Vries equation
$\partial_t u + a \partial_x u + \lambda u \partial_x u - \alpha u^2 \partial_x u
+ \mu \partial_x^3 u + \beta \partial_x^5 u + \gamma_1 u \partial_x^3 u
+ \gamma_2 \partial_x u \partial_x^2 u$. -/
def extKdvResidual (a lam al mu be gam1 gam2 : ℝ) (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  dt u p + a * dxIter 1 u p + lam * u p * dxIter 1 u p - al * u p ^ 2 * dxIter 1 u p +
    mu * dxIter 3 u p + be * dxIter 5 u p + gam1 * u p * dxIter 3 u p +
    gam2 * dxIter 1 u p * dxIter 2 u p

/-- Definitional formula for `Papers.arxiv_2104_01427.extKdvResidual`. -/
lemma extKdvResidual_def (a lam al mu be gam1 gam2 : ℝ) (u : ℝ × ℝ → ℝ) :
    extKdvResidual a lam al mu be gam1 gam2 u = fun p ↦
      dt u p + a * dxIter 1 u p + lam * u p * dxIter 1 u p - al * u p ^ 2 * dxIter 1 u p +
        mu * dxIter 3 u p + be * dxIter 5 u p + gam1 * u p * dxIter 3 u p +
        gam2 * dxIter 1 u p * dxIter 2 u p :=
  rfl

/-- Pointwise evaluation of `Papers.arxiv_2104_01427.extKdvResidual`. -/
@[simp, grind =] lemma extKdvResidual_apply (a lam al mu be gam1 gam2 : ℝ) (u : ℝ × ℝ → ℝ)
    (p : ℝ × ℝ) :
    extKdvResidual a lam al mu be gam1 gam2 u p =
      dt u p + a * dxIter 1 u p + lam * u p * dxIter 1 u p - al * u p ^ 2 * dxIter 1 u p +
        mu * dxIter 3 u p + be * dxIter 5 u p + gam1 * u p * dxIter 3 u p +
        gam2 * dxIter 1 u p * dxIter 2 u p :=
  rfl

/-- Translation invariance of `Papers.arxiv_2104_01427.extKdvResidual`. -/
theorem extKdvResidual_translate (a lam al mu be gam1 gam2 s₁ s₂ x t : ℝ) (u : ℝ × ℝ → ℝ) :
    extKdvResidual a lam al mu be gam1 gam2 (fun p ↦ u (p.1 - s₁, p.2 - s₂)) (x, t) =
      extKdvResidual a lam al mu be gam1 gam2 u (x - s₁, t - s₂) := by
  simp only [extKdvResidual_def, dt_translate, dxIter_translate]

/-- Pointwise residual of the nonlinear Gardner–Kawahara (NLGK) equation
$\partial_t u + a \partial_x u + \lambda u \partial_x u - \alpha u^2 \partial_x u
+ \mu \partial_x^3 u + \beta \partial_x^5 u$. -/
def nlgkResidual (a lam al mu be : ℝ) (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  dt u p + a * dxIter 1 u p + lam * u p * dxIter 1 u p - al * u p ^ 2 * dxIter 1 u p +
    mu * dxIter 3 u p + be * dxIter 5 u p

/-- Definitional formula for `Papers.arxiv_2104_01427.nlgkResidual`. -/
lemma nlgkResidual_def (a lam al mu be : ℝ) (u : ℝ × ℝ → ℝ) :
    nlgkResidual a lam al mu be u = fun p ↦
      dt u p + a * dxIter 1 u p + lam * u p * dxIter 1 u p - al * u p ^ 2 * dxIter 1 u p +
        mu * dxIter 3 u p + be * dxIter 5 u p :=
  rfl

/-- Pointwise evaluation of `Papers.arxiv_2104_01427.nlgkResidual`. -/
@[simp, grind =] lemma nlgkResidual_apply (a lam al mu be : ℝ) (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    nlgkResidual a lam al mu be u p =
      dt u p + a * dxIter 1 u p + lam * u p * dxIter 1 u p - al * u p ^ 2 * dxIter 1 u p +
        mu * dxIter 3 u p + be * dxIter 5 u p :=
  rfl

/-- Setting `gam1 = 0` and `gam2 = 0` specializes `extKdvResidual` to `nlgkResidual`. -/
theorem extKdvResidual_gam_zero (a lam al mu be : ℝ) (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    extKdvResidual a lam al mu be 0 0 u p = nlgkResidual a lam al mu be u p := by
  simp only [extKdvResidual_def, nlgkResidual_def]
  ring

/-- Translation invariance of `Papers.arxiv_2104_01427.nlgkResidual`. -/
theorem nlgkResidual_translate (a lam al mu be s₁ s₂ x t : ℝ) (u : ℝ × ℝ → ℝ) :
    nlgkResidual a lam al mu be (fun p ↦ u (p.1 - s₁, p.2 - s₂)) (x, t) =
      nlgkResidual a lam al mu be u (x - s₁, t - s₂) := by
  simp only [nlgkResidual_def, dt_translate, dxIter_translate]

/-- Pointwise residual of the Kawahara equation
$\partial_t u + a \partial_x u + \lambda u \partial_x u + \mu \partial_x^3 u
+ \beta \partial_x^5 u$, obtained by setting $\alpha = \gamma_1 = \gamma_2 = 0$. -/
def kawaharaResidual (a lam mu be : ℝ) (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  dt u p + a * dxIter 1 u p + lam * u p * dxIter 1 u p + mu * dxIter 3 u p + be * dxIter 5 u p

/-- Definitional formula for `Papers.arxiv_2104_01427.kawaharaResidual`. -/
lemma kawaharaResidual_def (a lam mu be : ℝ) (u : ℝ × ℝ → ℝ) :
    kawaharaResidual a lam mu be u = fun p ↦
      dt u p + a * dxIter 1 u p + lam * u p * dxIter 1 u p + mu * dxIter 3 u p +
        be * dxIter 5 u p :=
  rfl

/-- Pointwise evaluation of `Papers.arxiv_2104_01427.kawaharaResidual`. -/
@[simp, grind =] lemma kawaharaResidual_apply (a lam mu be : ℝ) (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    kawaharaResidual a lam mu be u p =
      dt u p + a * dxIter 1 u p + lam * u p * dxIter 1 u p + mu * dxIter 3 u p +
        be * dxIter 5 u p :=
  rfl

/-- Setting `al = 0` specializes `nlgkResidual` to `kawaharaResidual`. -/
theorem nlgkResidual_al_zero (a lam mu be : ℝ) (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    nlgkResidual a lam 0 mu be u p = kawaharaResidual a lam mu be u p := by
  simp only [nlgkResidual_def, kawaharaResidual_def]
  ring

/-- Setting `al = 0`, `gam1 = 0`, and `gam2 = 0` specializes `extKdvResidual` to
`kawaharaResidual`. -/
theorem extKdvResidual_al_gam_zero (a lam mu be : ℝ) (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    extKdvResidual a lam 0 mu be 0 0 u p = kawaharaResidual a lam mu be u p := by
  rw [extKdvResidual_gam_zero, nlgkResidual_al_zero]

/-- Pointwise residual of the fifth-order traveling-wave ODE reduction
$\beta U^{(5)} + \mu U''' - \alpha U^2 U' + \lambda U U' + (a - c) U'$. -/
def nlgkOdeResidual (a lam al mu be c : ℝ) (U : ℝ → ℝ) (z : ℝ) : ℝ :=
  be * iteratedDeriv 5 U z + mu * iteratedDeriv 3 U z - al * U z ^ 2 * deriv U z +
    lam * U z * deriv U z + (a - c) * deriv U z

/-- Definitional formula for `Papers.arxiv_2104_01427.nlgkOdeResidual`. -/
lemma nlgkOdeResidual_def (a lam al mu be c : ℝ) (U : ℝ → ℝ) :
    nlgkOdeResidual a lam al mu be c U = fun z ↦
      be * iteratedDeriv 5 U z + mu * iteratedDeriv 3 U z - al * U z ^ 2 * deriv U z +
        lam * U z * deriv U z + (a - c) * deriv U z :=
  rfl

/-- Pointwise evaluation of `Papers.arxiv_2104_01427.nlgkOdeResidual`. -/
@[simp, grind =] lemma nlgkOdeResidual_apply (a lam al mu be c : ℝ) (U : ℝ → ℝ) (z : ℝ) :
    nlgkOdeResidual a lam al mu be c U z =
      be * iteratedDeriv 5 U z + mu * iteratedDeriv 3 U z - al * U z ^ 2 * deriv U z +
        lam * U z * deriv U z + (a - c) * deriv U z :=
  rfl

/-! ### Classical solution predicates -/

/-- Classical solution of the extended KdV PDE on a spacetime subset `S : Set (ℝ × ℝ)`, guarded
by temporal differentiability and fifth-order spatial $C^5$ regularity at each `p ∈ S`. -/
def IsExtKdvSolutionOn (a lam al mu be gam1 gam2 : ℝ) (S : Set (ℝ × ℝ))
    (u : ℝ × ℝ → ℝ) : Prop :=
  (∀ p ∈ S, DifferentiableAt ℝ (fun s ↦ u (p.1, s)) p.2) ∧
    (∀ p ∈ S, ContDiffAt ℝ 5 (fun y ↦ u (y, p.2)) p.1) ∧
    (∀ p ∈ S, extKdvResidual a lam al mu be gam1 gam2 u p = 0)

/-- Definitional characterization of `Papers.arxiv_2104_01427.IsExtKdvSolutionOn`. -/
lemma isExtKdvSolutionOn_def (a lam al mu be gam1 gam2 : ℝ) (S : Set (ℝ × ℝ))
    (u : ℝ × ℝ → ℝ) :
    IsExtKdvSolutionOn a lam al mu be gam1 gam2 S u =
      ((∀ p ∈ S, DifferentiableAt ℝ (fun s ↦ u (p.1, s)) p.2) ∧
        (∀ p ∈ S, ContDiffAt ℝ 5 (fun y ↦ u (y, p.2)) p.1) ∧
        (∀ p ∈ S, extKdvResidual a lam al mu be gam1 gam2 u p = 0)) :=
  rfl

/-- Logical characterization of `Papers.arxiv_2104_01427.IsExtKdvSolutionOn`. -/
@[simp, grind =] lemma isExtKdvSolutionOn_iff {a lam al mu be gam1 gam2 : ℝ}
    {S : Set (ℝ × ℝ)} {u : ℝ × ℝ → ℝ} :
    IsExtKdvSolutionOn a lam al mu be gam1 gam2 S u ↔
      (∀ p ∈ S, DifferentiableAt ℝ (fun s ↦ u (p.1, s)) p.2) ∧
        (∀ p ∈ S, ContDiffAt ℝ 5 (fun y ↦ u (y, p.2)) p.1) ∧
        (∀ p ∈ S, extKdvResidual a lam al mu be gam1 gam2 u p = 0) :=
  Iff.rfl

/-- Restriction of a classical extended KdV solution from `T` to a subset `S ⊆ T`. -/
lemma IsExtKdvSolutionOn.mono {a lam al mu be gam1 gam2 : ℝ} {S T : Set (ℝ × ℝ)}
    {u : ℝ × ℝ → ℝ} (h : IsExtKdvSolutionOn a lam al mu be gam1 gam2 T u) (hST : S ⊆ T) :
    IsExtKdvSolutionOn a lam al mu be gam1 gam2 S u :=
  ⟨fun p hp ↦ h.1 p (hST hp), fun p hp ↦ h.2.1 p (hST hp), fun p hp ↦ h.2.2 p (hST hp)⟩

/-- Global classical solution of the extended KdV PDE on `ℝ × ℝ`. -/
def IsExtKdvSolution (a lam al mu be gam1 gam2 : ℝ) (u : ℝ × ℝ → ℝ) : Prop :=
  IsExtKdvSolutionOn a lam al mu be gam1 gam2 Set.univ u

/-- Definitional characterization of `Papers.arxiv_2104_01427.IsExtKdvSolution`. -/
lemma isExtKdvSolution_def (a lam al mu be gam1 gam2 : ℝ) (u : ℝ × ℝ → ℝ) :
    IsExtKdvSolution a lam al mu be gam1 gam2 u =
      IsExtKdvSolutionOn a lam al mu be gam1 gam2 Set.univ u :=
  rfl

/-- Logical characterization of `Papers.arxiv_2104_01427.IsExtKdvSolution` on `ℝ × ℝ`. -/
@[simp, grind =] lemma isExtKdvSolution_iff {a lam al mu be gam1 gam2 : ℝ} {u : ℝ × ℝ → ℝ} :
    IsExtKdvSolution a lam al mu be gam1 gam2 u ↔
      (∀ p : ℝ × ℝ, DifferentiableAt ℝ (fun s ↦ u (p.1, s)) p.2) ∧
        (∀ p : ℝ × ℝ, ContDiffAt ℝ 5 (fun y ↦ u (y, p.2)) p.1) ∧
        (∀ p : ℝ × ℝ, extKdvResidual a lam al mu be gam1 gam2 u p = 0) := by
  simp [isExtKdvSolution_def]

/-- Restriction of a global classical extended KdV solution to any subset `S : Set (ℝ × ℝ)`. -/
lemma IsExtKdvSolution.isExtKdvSolutionOn {a lam al mu be gam1 gam2 : ℝ} {u : ℝ × ℝ → ℝ}
    (h : IsExtKdvSolution a lam al mu be gam1 gam2 u) (S : Set (ℝ × ℝ)) :
    IsExtKdvSolutionOn a lam al mu be gam1 gam2 S u :=
  h.mono (subset_univ S)

/-- Classical solution of the nonlinear Gardner–Kawahara (NLGK) equation on a spacetime subset
`S : Set (ℝ × ℝ)`, guarded by temporal differentiability and spatial $C^5$ regularity on `S`. -/
def IsNlgkSolutionOn (a lam al mu be : ℝ) (S : Set (ℝ × ℝ)) (u : ℝ × ℝ → ℝ) : Prop :=
  (∀ p ∈ S, DifferentiableAt ℝ (fun s ↦ u (p.1, s)) p.2) ∧
    (∀ p ∈ S, ContDiffAt ℝ 5 (fun y ↦ u (y, p.2)) p.1) ∧
    (∀ p ∈ S, nlgkResidual a lam al mu be u p = 0)

/-- Definitional characterization of `Papers.arxiv_2104_01427.IsNlgkSolutionOn`. -/
lemma isNlgkSolutionOn_def (a lam al mu be : ℝ) (S : Set (ℝ × ℝ)) (u : ℝ × ℝ → ℝ) :
    IsNlgkSolutionOn a lam al mu be S u =
      ((∀ p ∈ S, DifferentiableAt ℝ (fun s ↦ u (p.1, s)) p.2) ∧
        (∀ p ∈ S, ContDiffAt ℝ 5 (fun y ↦ u (y, p.2)) p.1) ∧
        (∀ p ∈ S, nlgkResidual a lam al mu be u p = 0)) :=
  rfl

/-- Logical characterization of `Papers.arxiv_2104_01427.IsNlgkSolutionOn`. -/
@[simp, grind =] lemma isNlgkSolutionOn_iff {a lam al mu be : ℝ} {S : Set (ℝ × ℝ)}
    {u : ℝ × ℝ → ℝ} :
    IsNlgkSolutionOn a lam al mu be S u ↔
      (∀ p ∈ S, DifferentiableAt ℝ (fun s ↦ u (p.1, s)) p.2) ∧
        (∀ p ∈ S, ContDiffAt ℝ 5 (fun y ↦ u (y, p.2)) p.1) ∧
        (∀ p ∈ S, nlgkResidual a lam al mu be u p = 0) :=
  Iff.rfl

/-- Restriction of a classical NLGK solution from `T` to a subset `S ⊆ T`. -/
lemma IsNlgkSolutionOn.mono {a lam al mu be : ℝ} {S T : Set (ℝ × ℝ)} {u : ℝ × ℝ → ℝ}
    (h : IsNlgkSolutionOn a lam al mu be T u) (hST : S ⊆ T) :
    IsNlgkSolutionOn a lam al mu be S u :=
  ⟨fun p hp ↦ h.1 p (hST hp), fun p hp ↦ h.2.1 p (hST hp), fun p hp ↦ h.2.2 p (hST hp)⟩

/-- Global classical solution of the nonlinear Gardner–Kawahara (NLGK) equation on `ℝ × ℝ`. -/
def IsNlgkSolution (a lam al mu be : ℝ) (u : ℝ × ℝ → ℝ) : Prop :=
  IsNlgkSolutionOn a lam al mu be Set.univ u

/-- Definitional characterization of `Papers.arxiv_2104_01427.IsNlgkSolution`. -/
lemma isNlgkSolution_def (a lam al mu be : ℝ) (u : ℝ × ℝ → ℝ) :
    IsNlgkSolution a lam al mu be u = IsNlgkSolutionOn a lam al mu be Set.univ u :=
  rfl

/-- Logical characterization of `Papers.arxiv_2104_01427.IsNlgkSolution` on `ℝ × ℝ`. -/
@[simp, grind =] lemma isNlgkSolution_iff {a lam al mu be : ℝ} {u : ℝ × ℝ → ℝ} :
    IsNlgkSolution a lam al mu be u ↔
      (∀ p : ℝ × ℝ, DifferentiableAt ℝ (fun s ↦ u (p.1, s)) p.2) ∧
        (∀ p : ℝ × ℝ, ContDiffAt ℝ 5 (fun y ↦ u (y, p.2)) p.1) ∧
        (∀ p : ℝ × ℝ, nlgkResidual a lam al mu be u p = 0) := by
  simp [isNlgkSolution_def]

/-- Restriction of a global classical NLGK solution to any subset `S : Set (ℝ × ℝ)`. -/
lemma IsNlgkSolution.isNlgkSolutionOn {a lam al mu be : ℝ} {u : ℝ × ℝ → ℝ}
    (h : IsNlgkSolution a lam al mu be u) (S : Set (ℝ × ℝ)) :
    IsNlgkSolutionOn a lam al mu be S u :=
  h.mono (subset_univ S)

/-- Classical solution of the Kawahara equation on `S : Set (ℝ × ℝ)`. -/
def IsKawaharaSolutionOn (a lam mu be : ℝ) (S : Set (ℝ × ℝ)) (u : ℝ × ℝ → ℝ) : Prop :=
  (∀ p ∈ S, DifferentiableAt ℝ (fun s ↦ u (p.1, s)) p.2) ∧
    (∀ p ∈ S, ContDiffAt ℝ 5 (fun y ↦ u (y, p.2)) p.1) ∧
    (∀ p ∈ S, kawaharaResidual a lam mu be u p = 0)

/-- Definitional characterization of `Papers.arxiv_2104_01427.IsKawaharaSolutionOn`. -/
lemma isKawaharaSolutionOn_def (a lam mu be : ℝ) (S : Set (ℝ × ℝ)) (u : ℝ × ℝ → ℝ) :
    IsKawaharaSolutionOn a lam mu be S u =
      ((∀ p ∈ S, DifferentiableAt ℝ (fun s ↦ u (p.1, s)) p.2) ∧
        (∀ p ∈ S, ContDiffAt ℝ 5 (fun y ↦ u (y, p.2)) p.1) ∧
        (∀ p ∈ S, kawaharaResidual a lam mu be u p = 0)) :=
  rfl

/-- Logical characterization of `Papers.arxiv_2104_01427.IsKawaharaSolutionOn`. -/
@[simp, grind =] lemma isKawaharaSolutionOn_iff {a lam mu be : ℝ} {S : Set (ℝ × ℝ)}
    {u : ℝ × ℝ → ℝ} :
    IsKawaharaSolutionOn a lam mu be S u ↔
      (∀ p ∈ S, DifferentiableAt ℝ (fun s ↦ u (p.1, s)) p.2) ∧
        (∀ p ∈ S, ContDiffAt ℝ 5 (fun y ↦ u (y, p.2)) p.1) ∧
        (∀ p ∈ S, kawaharaResidual a lam mu be u p = 0) :=
  Iff.rfl

/-- Restriction of a classical Kawahara solution from `T` to a subset `S ⊆ T`. -/
lemma IsKawaharaSolutionOn.mono {a lam mu be : ℝ} {S T : Set (ℝ × ℝ)} {u : ℝ × ℝ → ℝ}
    (h : IsKawaharaSolutionOn a lam mu be T u) (hST : S ⊆ T) :
    IsKawaharaSolutionOn a lam mu be S u :=
  ⟨fun p hp ↦ h.1 p (hST hp), fun p hp ↦ h.2.1 p (hST hp), fun p hp ↦ h.2.2 p (hST hp)⟩

/-- Global classical solution of the Kawahara equation on `ℝ × ℝ`. -/
def IsKawaharaSolution (a lam mu be : ℝ) (u : ℝ × ℝ → ℝ) : Prop :=
  IsKawaharaSolutionOn a lam mu be Set.univ u

/-- Definitional characterization of `Papers.arxiv_2104_01427.IsKawaharaSolution`. -/
lemma isKawaharaSolution_def (a lam mu be : ℝ) (u : ℝ × ℝ → ℝ) :
    IsKawaharaSolution a lam mu be u = IsKawaharaSolutionOn a lam mu be Set.univ u :=
  rfl

/-- Logical characterization of `Papers.arxiv_2104_01427.IsKawaharaSolution` on `ℝ × ℝ`. -/
@[simp, grind =] lemma isKawaharaSolution_iff {a lam mu be : ℝ} {u : ℝ × ℝ → ℝ} :
    IsKawaharaSolution a lam mu be u ↔
      (∀ p : ℝ × ℝ, DifferentiableAt ℝ (fun s ↦ u (p.1, s)) p.2) ∧
        (∀ p : ℝ × ℝ, ContDiffAt ℝ 5 (fun y ↦ u (y, p.2)) p.1) ∧
        (∀ p : ℝ × ℝ, kawaharaResidual a lam mu be u p = 0) := by
  simp [isKawaharaSolution_def]

/-- Restriction of a global classical Kawahara solution to any subset `S : Set (ℝ × ℝ)`. -/
lemma IsKawaharaSolution.isKawaharaSolutionOn {a lam mu be : ℝ} {u : ℝ × ℝ → ℝ}
    (h : IsKawaharaSolution a lam mu be u) (S : Set (ℝ × ℝ)) :
    IsKawaharaSolutionOn a lam mu be S u :=
  h.mono (subset_univ S)

/-- Classical solution of the fifth-order traveling-wave ODE on a subset `I : Set ℝ`, requiring
`C^5` regularity and vanishing ODE residual on `I`. -/
def IsNlgkOdeSolutionOn (a lam al mu be c : ℝ) (I : Set ℝ) (U : ℝ → ℝ) : Prop :=
  (∀ z ∈ I, ContDiffAt ℝ 5 U z) ∧ (∀ z ∈ I, nlgkOdeResidual a lam al mu be c U z = 0)

/-- Definitional characterization of `Papers.arxiv_2104_01427.IsNlgkOdeSolutionOn`. -/
lemma isNlgkOdeSolutionOn_def (a lam al mu be c : ℝ) (I : Set ℝ) (U : ℝ → ℝ) :
    IsNlgkOdeSolutionOn a lam al mu be c I U =
      ((∀ z ∈ I, ContDiffAt ℝ 5 U z) ∧ (∀ z ∈ I, nlgkOdeResidual a lam al mu be c U z = 0)) :=
  rfl

/-- Logical characterization of `Papers.arxiv_2104_01427.IsNlgkOdeSolutionOn`. -/
@[simp, grind =] lemma isNlgkOdeSolutionOn_iff {a lam al mu be c : ℝ} {I : Set ℝ} {U : ℝ → ℝ} :
    IsNlgkOdeSolutionOn a lam al mu be c I U ↔
      (∀ z ∈ I, ContDiffAt ℝ 5 U z) ∧ (∀ z ∈ I, nlgkOdeResidual a lam al mu be c U z = 0) :=
  Iff.rfl

/-- Restriction of a classical traveling-wave ODE solution from `J` to a subset `I ⊆ J`. -/
lemma IsNlgkOdeSolutionOn.mono {a lam al mu be c : ℝ} {I J : Set ℝ} {U : ℝ → ℝ}
    (h : IsNlgkOdeSolutionOn a lam al mu be c J U) (hIJ : I ⊆ J) :
    IsNlgkOdeSolutionOn a lam al mu be c I U :=
  ⟨fun z hz ↦ h.1 z (hIJ hz), fun z hz ↦ h.2 z (hIJ hz)⟩

/-- Global classical solution of the fifth-order traveling-wave ODE on `ℝ`. -/
def IsNlgkOdeSolution (a lam al mu be c : ℝ) (U : ℝ → ℝ) : Prop :=
  IsNlgkOdeSolutionOn a lam al mu be c Set.univ U

/-- Definitional characterization of `Papers.arxiv_2104_01427.IsNlgkOdeSolution`. -/
lemma isNlgkOdeSolution_def (a lam al mu be c : ℝ) (U : ℝ → ℝ) :
    IsNlgkOdeSolution a lam al mu be c U = IsNlgkOdeSolutionOn a lam al mu be c Set.univ U :=
  rfl

/-- Logical characterization of `Papers.arxiv_2104_01427.IsNlgkOdeSolution` on `ℝ`. -/
@[simp, grind =] lemma isNlgkOdeSolution_iff {a lam al mu be c : ℝ} {U : ℝ → ℝ} :
    IsNlgkOdeSolution a lam al mu be c U ↔
      (∀ z : ℝ, ContDiffAt ℝ 5 U z) ∧ (∀ z : ℝ, nlgkOdeResidual a lam al mu be c U z = 0) := by
  simp [isNlgkOdeSolution_def]

/-- Restriction of a global classical traveling-wave ODE solution to any subset `I : Set ℝ`. -/
lemma IsNlgkOdeSolution.isNlgkOdeSolutionOn {a lam al mu be c : ℝ} {U : ℝ → ℝ}
    (h : IsNlgkOdeSolution a lam al mu be c U) (I : Set ℝ) :
    IsNlgkOdeSolutionOn a lam al mu be c I U :=
  h.mono (subset_univ I)

/-- Any jointly $C^5$ function on an open spacetime set `S` whose NLGK residual vanishes on `S`
is a classical NLGK solution on `S`. -/
theorem isNlgkSolutionOn_of_contDiffOn {a lam al mu be : ℝ} {S : Set (ℝ × ℝ)}
    {u : ℝ × ℝ → ℝ} (hS : IsOpen S) (hu : ContDiffOn ℝ 5 u S)
    (hres : ∀ p ∈ S, nlgkResidual a lam al mu be u p = 0) :
    IsNlgkSolutionOn a lam al mu be S u := by
  refine isNlgkSolutionOn_iff.mpr ⟨fun p hp ↦ ?_, fun p hp ↦ ?_, hres⟩
  · have hup : ContDiffAt ℝ 5 u p := (hu p hp).contDiffAt (hS.mem_nhds hp)
    have hdiff : DifferentiableAt ℝ u p := hup.differentiableAt (by norm_num)
    exact hdiff.comp p.2 ((differentiableAt_const p.1).prodMk differentiableAt_id)
  · have hup : ContDiffAt ℝ 5 u p := (hu p hp).contDiffAt (hS.mem_nhds hp)
    exact hup.fun_comp p.1 (contDiffAt_id.prodMk contDiffAt_const)

/-- An NLGK solution on `S` is equivalently an extended KdV solution on `S` with
`gam1 = 0` and `gam2 = 0`. -/
theorem isNlgkSolutionOn_iff_isExtKdvSolutionOn_zero {a lam al mu be : ℝ}
    {S : Set (ℝ × ℝ)} {u : ℝ × ℝ → ℝ} :
    IsNlgkSolutionOn a lam al mu be S u ↔ IsExtKdvSolutionOn a lam al mu be 0 0 S u := by
  simp only [isNlgkSolutionOn_iff, isExtKdvSolutionOn_iff, extKdvResidual_gam_zero]

/-- A global NLGK solution is equivalently a global extended KdV solution with
`gam1 = 0` and `gam2 = 0`. -/
theorem isNlgkSolution_iff_isExtKdvSolution_zero {a lam al mu be : ℝ} {u : ℝ × ℝ → ℝ} :
    IsNlgkSolution a lam al mu be u ↔ IsExtKdvSolution a lam al mu be 0 0 u :=
  isNlgkSolutionOn_iff_isExtKdvSolutionOn_zero

/-- A Kawahara solution on `S` is equivalently an NLGK solution on `S` with `al = 0`. -/
theorem isKawaharaSolutionOn_iff_isNlgkSolutionOn_zero {a lam mu be : ℝ}
    {S : Set (ℝ × ℝ)} {u : ℝ × ℝ → ℝ} :
    IsKawaharaSolutionOn a lam mu be S u ↔ IsNlgkSolutionOn a lam 0 mu be S u := by
  simp only [isKawaharaSolutionOn_iff, isNlgkSolutionOn_iff, nlgkResidual_al_zero]

/-- A Kawahara solution on `S` is equivalently an extended KdV solution on `S` with
`al = 0`, `gam1 = 0`, and `gam2 = 0`. -/
theorem isKawaharaSolutionOn_iff_isExtKdvSolutionOn_zero {a lam mu be : ℝ}
    {S : Set (ℝ × ℝ)} {u : ℝ × ℝ → ℝ} :
    IsKawaharaSolutionOn a lam mu be S u ↔ IsExtKdvSolutionOn a lam 0 mu be 0 0 S u := by
  rw [isKawaharaSolutionOn_iff_isNlgkSolutionOn_zero, isNlgkSolutionOn_iff_isExtKdvSolutionOn_zero]

/-- Spacetime translation invariance of classical NLGK solutions on arbitrary subsets. -/
theorem isNlgkSolutionOn_translate {a lam al mu be s₁ s₂ : ℝ} {S : Set (ℝ × ℝ)}
    {u : ℝ × ℝ → ℝ} :
    IsNlgkSolutionOn a lam al mu be {p : ℝ × ℝ | (p.1 - s₁, p.2 - s₂) ∈ S}
        (fun p ↦ u (p.1 - s₁, p.2 - s₂)) ↔
      IsNlgkSolutionOn a lam al mu be S u := by
  constructor
  · intro h
    refine isNlgkSolutionOn_iff.mpr ⟨fun q hq ↦ ?_, fun q hq ↦ ?_, fun q hq ↦ ?_⟩
    · have hp : (q.1 + s₁, q.2 + s₂) ∈ {p : ℝ × ℝ | (p.1 - s₁, p.2 - s₂) ∈ S} := by
        simpa using hq
      have hd := h.1 (q.1 + s₁, q.2 + s₂) hp
      have hcomp := hd.comp q.2 ((differentiableAt_id).add_const s₂)
      simpa [Function.comp_def, add_sub_cancel_right] using hcomp
    · have hp : (q.1 + s₁, q.2 + s₂) ∈ {p : ℝ × ℝ | (p.1 - s₁, p.2 - s₂) ∈ S} := by
        simpa using hq
      have hc := h.2.1 (q.1 + s₁, q.2 + s₂) hp
      have hcomp := hc.fun_comp q.1 (contDiffAt_id.add contDiffAt_const)
      simpa [add_sub_cancel_right] using hcomp
    · have hp : (q.1 + s₁, q.2 + s₂) ∈ {p : ℝ × ℝ | (p.1 - s₁, p.2 - s₂) ∈ S} := by
        simpa using hq
      have hres := h.2.2 (q.1 + s₁, q.2 + s₂) hp
      rw [nlgkResidual_translate] at hres
      simpa [add_sub_cancel_right] using hres
  · intro h
    refine isNlgkSolutionOn_iff.mpr ⟨fun p hp ↦ ?_, fun p hp ↦ ?_, fun p hp ↦ ?_⟩
    · have hd := h.1 (p.1 - s₁, p.2 - s₂) hp
      have hcomp := hd.comp p.2 (differentiableAt_id.sub_const s₂)
      exact hcomp
    · have hc := h.2.1 (p.1 - s₁, p.2 - s₂) hp
      have hcomp := hc.fun_comp p.1 (contDiffAt_fun_id.sub contDiffAt_const)
      exact hcomp
    · have hres := h.2.2 (p.1 - s₁, p.2 - s₂) hp
      change nlgkResidual a lam al mu be (fun q ↦ u (q.1 - s₁, q.2 - s₂)) (p.1, p.2) = 0
      rw [nlgkResidual_translate]
      exact hres

/-- Spacetime translation invariance of global classical NLGK solutions. -/
theorem isNlgkSolution_translate {a lam al mu be s₁ s₂ : ℝ} {u : ℝ × ℝ → ℝ} :
    IsNlgkSolution a lam al mu be (fun p ↦ u (p.1 - s₁, p.2 - s₂)) ↔
      IsNlgkSolution a lam al mu be u := by
  simpa [isNlgkSolution_def] using
    (isNlgkSolutionOn_translate (a := a) (lam := lam) (al := al) (mu := mu) (be := be)
      (s₁ := s₁) (s₂ := s₂) (S := Set.univ) (u := u))

/-! ### Traveling-wave symmetry reduction -/

/-- Under the traveling-wave ansatz `u (x, t) = U (x - c * t)`, the NLGK PDE residual reduces to
the fifth-order ODE residual at `z = x - c * t` whenever `U` is differentiable at `x - c * t`. -/
theorem nlgkResidual_comp_sub {a lam al mu be c : ℝ} {U : ℝ → ℝ} {x t : ℝ}
    (hU : DifferentiableAt ℝ U (x - c * t)) :
    nlgkResidual a lam al mu be (fun p ↦ U (p.1 - c * p.2)) (x, t) =
      nlgkOdeResidual a lam al mu be c U (x - c * t) := by
  rw [nlgkResidual_apply, dt_comp_sub hU, dxIter_comp_sub, dxIter_comp_sub, dxIter_comp_sub,
    iteratedDeriv_one, nlgkOdeResidual_apply]
  change -c * deriv U (x - c * t) + a * deriv U (x - c * t) +
      lam * U (x - c * t) * deriv U (x - c * t) -
      al * U (x - c * t) ^ 2 * deriv U (x - c * t) +
      mu * iteratedDeriv 3 U (x - c * t) + be * iteratedDeriv 5 U (x - c * t) =
    be * iteratedDeriv 5 U (x - c * t) + mu * iteratedDeriv 3 U (x - c * t) -
      al * U (x - c * t) ^ 2 * deriv U (x - c * t) +
      lam * U (x - c * t) * deriv U (x - c * t) + (a - c) * deriv U (x - c * t)
  ring

/-- Local traveling-wave symmetry reduction equivalence: for a profile `U` that is $C^5$ on
`I : Set ℝ`, `(x, t) ↦ U (x - c * t)` is a classical NLGK solution on the strip
`{p | p.1 - c * p.2 ∈ I}` if and only if `U` solves the reduced fifth-order ODE on `I`. -/
theorem isNlgkSolutionOn_comp_sub_iff {a lam al mu be c : ℝ} {I : Set ℝ} {U : ℝ → ℝ}
    (hU : ∀ z ∈ I, ContDiffAt ℝ 5 U z) :
    IsNlgkSolutionOn a lam al mu be {p : ℝ × ℝ | p.1 - c * p.2 ∈ I}
        (fun p ↦ U (p.1 - c * p.2)) ↔
      IsNlgkOdeSolutionOn a lam al mu be c I U := by
  constructor
  · intro hsol
    refine isNlgkOdeSolutionOn_iff.mpr ⟨hU, fun z hz ↦ ?_⟩
    have hp : (z, (0 : ℝ)) ∈ {p : ℝ × ℝ | p.1 - c * p.2 ∈ I} := by simpa using hz
    have hdiff : DifferentiableAt ℝ U (z - c * 0) := by
      simpa using (hU z hz).differentiableAt (by norm_num)
    have hres := hsol.2.2 (z, 0) hp
    rw [nlgkResidual_comp_sub hdiff] at hres
    simpa using hres
  · intro hode
    refine isNlgkSolutionOn_iff.mpr ⟨fun p hp ↦ ?_, fun p hp ↦ ?_, fun p hp ↦ ?_⟩
    · have hdiff : DifferentiableAt ℝ U (p.1 - c * p.2) :=
        (hode.1 (p.1 - c * p.2) hp).differentiableAt (by norm_num)
      exact hdiff.comp p.2 ((differentiableAt_const p.1).sub ((differentiableAt_id).const_mul c))
    · have hc : ContDiffAt ℝ 5 U (p.1 - c * p.2) := hode.1 (p.1 - c * p.2) hp
      have hcomp := hc.fun_comp p.1 (contDiffAt_fun_id.sub contDiffAt_const)
      exact hcomp
    · have hdiff : DifferentiableAt ℝ U (p.1 - c * p.2) :=
        (hode.1 (p.1 - c * p.2) hp).differentiableAt (by norm_num)
      have hres := nlgkResidual_comp_sub (a := a) (lam := lam) (al := al) (mu := mu) (be := be)
        (x := p.1) (t := p.2) hdiff
      change nlgkResidual a lam al mu be (fun q ↦ U (q.1 - c * q.2)) (p.1, p.2) = _ at hres
      rw [hres]
      exact hode.2 (p.1 - c * p.2) hp

/-- Global traveling-wave symmetry reduction equivalence: `(x, t) ↦ U (x - c * t)` is a global
classical NLGK solution on `ℝ × ℝ` if and only if `U` is a global classical solution of the
reduced fifth-order ODE on `ℝ`. -/
theorem isNlgkSolution_comp_sub_iff {a lam al mu be c : ℝ} {U : ℝ → ℝ} :
    IsNlgkSolution a lam al mu be (fun p ↦ U (p.1 - c * p.2)) ↔
      IsNlgkOdeSolution a lam al mu be c U := by
  constructor
  · intro hsol
    have hU : ∀ z ∈ (Set.univ : Set ℝ), ContDiffAt ℝ 5 U z := fun z _ ↦ by
      have hc := hsol.2.1 (z, (0 : ℝ)) (mem_univ _)
      simpa using hc
    have hsol' : IsNlgkSolutionOn a lam al mu be {p : ℝ × ℝ | p.1 - c * p.2 ∈ Set.univ}
        (fun p ↦ U (p.1 - c * p.2)) := by
      simpa [isNlgkSolution_def] using hsol
    simpa [isNlgkOdeSolution_def] using (isNlgkSolutionOn_comp_sub_iff hU).mp hsol'
  · intro hode
    have hU : ∀ z ∈ (Set.univ : Set ℝ), ContDiffAt ℝ 5 U z := fun z _ ↦ hode.1 z (mem_univ z)
    have hode' : IsNlgkOdeSolutionOn a lam al mu be c Set.univ U := by
      simpa [isNlgkOdeSolution_def] using hode
    simpa [isNlgkSolution_def] using (isNlgkSolutionOn_comp_sub_iff hU).mpr hode'

/-! ### Non-vacuity and separation witnesses -/

/-- Every constant function `u (x, t) = u₀` is a global classical NLGK solution. -/
theorem isNlgkSolution_const (a lam al mu be u₀ : ℝ) :
    IsNlgkSolution a lam al mu be (fun _ ↦ u₀) := by
  refine isNlgkSolution_iff.mpr ⟨fun _ ↦ differentiableAt_const u₀, fun _ ↦ contDiffAt_const, ?_⟩
  intro p
  simp [iteratedDeriv_const]

/-- Every constant function `U (z) = u₀` is a global classical solution of the reduced fifth-order
traveling-wave ODE. -/
theorem isNlgkOdeSolution_const (a lam al mu be c u₀ : ℝ) :
    IsNlgkOdeSolution a lam al mu be c (fun _ ↦ u₀) := by
  refine isNlgkOdeSolution_iff.mpr ⟨fun _ ↦ contDiffAt_const, fun z ↦ ?_⟩
  simp [iteratedDeriv_const]

/-- Whenever `a + 1 ≠ 0`, the smooth affine function `(x, t) ↦ x + t` is not a global classical
NLGK solution. -/
theorem not_isNlgkSolution_add {a : ℝ} (ha : a + 1 ≠ 0) (lam al mu be : ℝ) :
    ¬ IsNlgkSolution a lam al mu be (fun p : ℝ × ℝ ↦ p.1 + p.2) := by
  intro hsol
  have hres := (isNlgkSolution_iff.mp hsol).2.2 (0, 0)
  have hdt : dt (fun p : ℝ × ℝ ↦ p.1 + p.2) (0, 0) = 1 := by
    simp [dt_apply]
  have hdx1 : dxIter 1 (fun p : ℝ × ℝ ↦ p.1 + p.2) (0, 0) = 1 := by
    simp [dxIter_apply]
  have hd_add : deriv (fun y : ℝ ↦ y + (0 : ℝ)) = fun _ ↦ 1 := funext fun _ ↦ by simp
  have hdx3 : dxIter 3 (fun p : ℝ × ℝ ↦ p.1 + p.2) (0, 0) = 0 := by
    rw [dxIter_apply, iteratedDeriv_succ', hd_add, iteratedDeriv_const]
    simp
  have hdx5 : dxIter 5 (fun p : ℝ × ℝ ↦ p.1 + p.2) (0, 0) = 0 := by
    rw [dxIter_apply, iteratedDeriv_succ', hd_add, iteratedDeriv_const]
    simp
  rw [nlgkResidual_apply, hdt, hdx1, hdx3, hdx5] at hres
  have hsum : a + 1 = 0 := by linarith
  exact ha hsum

/-- For all parameter values `a, lam, al, mu, be : ℝ`, there exists a jointly $C^\infty$ function
that is not a global classical NLGK solution. -/
theorem exists_contDiff_not_isNlgkSolution (a lam al mu be : ℝ) :
    ∃ u : ℝ × ℝ → ℝ, ContDiff ℝ ⊤ u ∧ ¬ IsNlgkSolution a lam al mu be u := by
  refine ⟨fun p ↦ p.2, contDiff_snd, fun hsol ↦ ?_⟩
  have hres := (isNlgkSolution_iff.mp hsol).2.2 (0, 0)
  have hdt : dt (fun p : ℝ × ℝ ↦ p.2) (0, 0) = 1 := by
    simp [dt_apply]
  have hdx1 : dxIter 1 (fun p : ℝ × ℝ ↦ p.2) (0, 0) = 0 := by
    simp [dxIter_apply]
  have hdx3 : dxIter 3 (fun p : ℝ × ℝ ↦ p.2) (0, 0) = 0 := by
    simp [dxIter_apply]
  have hdx5 : dxIter 5 (fun p : ℝ × ℝ ↦ p.2) (0, 0) = 0 := by
    simp [dxIter_apply]
  rw [nlgkResidual_apply, hdt, hdx1, hdx3, hdx5] at hres
  norm_num at hres

end Papers.arxiv_2104_01427

end
