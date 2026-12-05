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
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Alice and Bob Boussinesq Equation: $\mathcal{PT}$-Splitting and Linear Stability

Formalization of the first half of Section 4 of Julia Cen, Francisco Correa, Andreas Fring, and
Takanobu Taira, *Stability in integrable nonlocal nonlinear equations* (`arXiv:2112.12206v1`,
`NonlocalStability.tex`, lines 376–396), covering the standard Boussinesq equation, its nonlocal
Alice–Bob ($\mathcal{PT}$) reduction, exact perturbation linearity, and directional-derivative
stability.

## Main declarations

* Differential operators and PDE residuals:
  `dxB`, `dtB`, `dxB2`, `dxB3`, `dxB4`, `dtB2`, `ptReflectB`, `IsPTInvariantB`,
  `boussinesqResidual`, `IsBoussinesqSol`, `abBoussinesqResidual`, `IsABBoussinesqSol`,
  `boussinesqLinResidual`, `IsBoussinesqLinSol`.
* $\mathcal{PT}$-reduction and midpoint identities:
  `abBoussinesqResidual_swap_ptReflect`, `boussinesqResidual_midpoint`,
  `isBoussinesqSol_midpoint_of_abBoussinesq`.
* Perturbation expansions and directional-derivative linear stability:
  `boussinesqLinResidual_eq_sub_dxB2`, `boussinesqResidual_add_smul`,
  `abBoussinesqResidual_add_smul`, `abBoussinesqResidual_sub_smul`,
  `boussinesqLinResidual_directional_deriv_at`, `boussinesqLinResidual_directional_deriv`,
  `isBoussinesqLinSol_directional_deriv`, `isABBoussinesqSol_of_directional_deriv`.

## Source correspondence

* `NonlocalStability.tex` (`arXiv:2112.12206v1`, Section 4):
  - Eq. (`\ref{Bou}`), lines 379–380: `boussinesqResidual`, `IsBoussinesqSol`,
    `isBoussinesqSol_iff`.
  - Eq. (`\ref{ABbous}`), lines 381–385: `ptReflectB`, `IsPTInvariantB`, `abBoussinesqResidual`,
    `IsABBoussinesqSol`, `isABBoussinesqSol_iff`, `abBoussinesqResidual_swap_ptReflect`,
    `boussinesqResidual_midpoint`, `isBoussinesqSol_midpoint_of_abBoussinesq`.
  - Eqs. (`\ref{abp}`)–(`\ref{Boufirst}`), lines 387–392: `boussinesqLinResidual`,
    `IsBoussinesqLinSol`, `boussinesqLinResidual_eq_sub_dxB2`, `boussinesqResidual_add_smul`,
    `abBoussinesqResidual_add_smul`, `abBoussinesqResidual_sub_smul`.
  - Directional-derivative linear stability via $\sigma = c_1 u_x + c_2 u_t$ (lines 393–396):
    `boussinesqLinResidual_directional_deriv_at`, `boussinesqLinResidual_directional_deriv`,
    `isBoussinesqLinSol_directional_deriv`, `isABBoussinesqSol_of_directional_deriv`.
-/

noncomputable section

@[expose] public section

namespace Papers.arxiv_2112_12206

open Filter Topology
open scoped ContDiff

/-! ### Partial derivative operators and Boussinesq PDE residuals -/

/-- First spatial partial derivative `∂_x u(x, t)` of a complex-valued field `u : ℝ → ℝ → ℂ`. -/
def dxB (u : ℝ → ℝ → ℂ) (x t : ℝ) : ℂ :=
  deriv (fun y ↦ u y t) x

/-- Definitional unfolding of `dxB`. -/
theorem dxB_def (u : ℝ → ℝ → ℂ) (x t : ℝ) : dxB u x t = deriv (fun y ↦ u y t) x := rfl

/-- First temporal partial derivative `∂_t u(x, t)` of a complex-valued field `u : ℝ → ℝ → ℂ`. -/
def dtB (u : ℝ → ℝ → ℂ) (x t : ℝ) : ℂ := deriv (fun s ↦ u x s) t

/-- Definitional unfolding of `dtB`. -/
theorem dtB_def (u : ℝ → ℝ → ℂ) (x t : ℝ) : dtB u x t = deriv (fun s ↦ u x s) t := rfl

/-- Second spatial partial derivative `∂_x^2 u(x, t)`. -/
def dxB2 (u : ℝ → ℝ → ℂ) (x t : ℝ) : ℂ := dxB (dxB u) x t

/-- Definitional unfolding of `dxB2`. -/
theorem dxB2_def (u : ℝ → ℝ → ℂ) (x t : ℝ) : dxB2 u x t = dxB (dxB u) x t := rfl

/-- Third spatial partial derivative `∂_x^3 u(x, t)`. -/
def dxB3 (u : ℝ → ℝ → ℂ) (x t : ℝ) : ℂ := dxB (dxB2 u) x t

/-- Definitional unfolding of `dxB3`. -/
theorem dxB3_def (u : ℝ → ℝ → ℂ) (x t : ℝ) : dxB3 u x t = dxB (dxB2 u) x t := rfl

/-- Fourth spatial partial derivative `∂_x^4 u(x, t)`. -/
def dxB4 (u : ℝ → ℝ → ℂ) (x t : ℝ) : ℂ := dxB (dxB3 u) x t

/-- Definitional unfolding of `dxB4`. -/
theorem dxB4_def (u : ℝ → ℝ → ℂ) (x t : ℝ) : dxB4 u x t = dxB (dxB3 u) x t := rfl

/-- Second temporal partial derivative `∂_t^2 u(x, t)`. -/
def dtB2 (u : ℝ → ℝ → ℂ) (x t : ℝ) : ℂ := dtB (dtB u) x t

/-- Definitional unfolding of `dtB2`. -/
theorem dtB2_def (u : ℝ → ℝ → ℂ) (x t : ℝ) : dtB2 u x t = dtB (dtB u) x t := rfl

/-- Space-time parity-time reflection `(PT a)(x, t) = a(-x, -t)` on complex space-time fields. -/
def ptReflectB (a : ℝ → ℝ → ℂ) (x t : ℝ) : ℂ := a (-x) (-t)

/-- Definitional unfolding of `ptReflectB`. -/
theorem ptReflectB_def (a : ℝ → ℝ → ℂ) (x t : ℝ) : ptReflectB a x t = a (-x) (-t) := rfl

/-- Space-time reflection `ptReflectB` is involutive. -/
@[simp]
theorem ptReflectB_ptReflectB (a : ℝ → ℝ → ℂ) : ptReflectB (ptReflectB a) = a := by
  ext x t; simp [ptReflectB_def]

/-- Predicate stating that `a(-x, -t) = a(x, t)` everywhere on `ℝ × ℝ`. -/
def IsPTInvariantB (a : ℝ → ℝ → ℂ) : Prop := ∀ x t : ℝ, ptReflectB a x t = a x t

/-- Characterization of `IsPTInvariantB`. -/
theorem isPTInvariantB_iff (a : ℝ → ℝ → ℂ) :
    IsPTInvariantB a ↔ ∀ x t : ℝ, ptReflectB a x t = a x t := Iff.rfl

/-- Residual `u_{tt} - (3 u^2 + δ u + u_{xx})_{xx}` of the standard Boussinesq equation. -/
def boussinesqResidual (δ : ℝ) (u : ℝ → ℝ → ℂ) (x t : ℝ) : ℂ :=
  dtB2 u x t - dxB2 (fun y s ↦ 3 * u y s ^ 2 + δ * u y s + dxB2 u y s) x t

/-- Definitional unfolding of `boussinesqResidual`. -/
theorem boussinesqResidual_def (δ : ℝ) (u : ℝ → ℝ → ℂ) (x t : ℝ) :
    boussinesqResidual δ u x t =
      dtB2 u x t - dxB2 (fun y s ↦ 3 * u y s ^ 2 + δ * u y s + dxB2 u y s) x t := rfl

/-- Predicate stating that `u : ℝ → ℝ → ℂ` solves the Boussinesq equation everywhere on `ℝ × ℝ`. -/
def IsBoussinesqSol (δ : ℝ) (u : ℝ → ℝ → ℂ) : Prop :=
  ∀ x t : ℝ, boussinesqResidual δ u x t = 0

/-- Characterization of `IsBoussinesqSol`. -/
theorem isBoussinesqSol_iff (δ : ℝ) (u : ℝ → ℝ → ℂ) :
    IsBoussinesqSol δ u ↔ ∀ x t : ℝ, boussinesqResidual δ u x t = 0 := Iff.rfl

/-- Residual `a_{tt} - ((9/4) a^2 + (3/2) a b - (3/4) b^2 + δ a + a_{xx})_{xx}` of the
nonlocal Alice–Bob Boussinesq equation. -/
def abBoussinesqResidual (δ : ℝ) (a b : ℝ → ℝ → ℂ) (x t : ℝ) : ℂ :=
  dtB2 a x t -
    dxB2 (fun y s ↦ (9 / 4 : ℂ) * a y s ^ 2 + (3 / 2 : ℂ) * a y s * b y s -
      (3 / 4 : ℂ) * b y s ^ 2 + δ * a y s + dxB2 a y s) x t

/-- Definitional unfolding of `abBoussinesqResidual`. -/
theorem abBoussinesqResidual_def (δ : ℝ) (a b : ℝ → ℝ → ℂ) (x t : ℝ) :
    abBoussinesqResidual δ a b x t =
      dtB2 a x t -
        dxB2 (fun y s ↦ (9 / 4 : ℂ) * a y s ^ 2 + (3 / 2 : ℂ) * a y s * b y s -
          (3 / 4 : ℂ) * b y s ^ 2 + δ * a y s + dxB2 a y s) x t := rfl

/-- Predicate stating that `a` together with `b(x, t) = a(-x, -t)` solves the nonlocal
Alice–Bob Boussinesq equation everywhere on `ℝ × ℝ`. -/
def IsABBoussinesqSol (δ : ℝ) (a : ℝ → ℝ → ℂ) : Prop :=
  ∀ x t : ℝ, abBoussinesqResidual δ a (ptReflectB a) x t = 0

/-- Characterization of `IsABBoussinesqSol` in terms of `b(x, t) = a(-x, -t)`. -/
theorem isABBoussinesqSol_iff (δ : ℝ) (a : ℝ → ℝ → ℂ) :
    IsABBoussinesqSol δ a ↔
      ∃ b : ℝ → ℝ → ℂ, (∀ x t : ℝ, b x t = a (-x) (-t)) ∧
        ∀ x t : ℝ, abBoussinesqResidual δ a b x t = 0 := by
  constructor
  · intro h; exact ⟨ptReflectB a, fun _ _ ↦ rfl, h⟩
  · rintro ⟨b, hb, hres⟩ x t
    have hbeq : b = ptReflectB a := funext₂ hb
    rw [← hbeq]; exact hres x t

/-- Residual `σ_{tt} - 12 u_x σ_x - 6 σ u_{xx} - 6 u σ_{xx} - δ σ_{xx} - σ_{xxxx}` of the
linearized Boussinesq equation around `u`. -/
def boussinesqLinResidual (δ : ℝ) (u σ : ℝ → ℝ → ℂ) (x t : ℝ) : ℂ :=
  dtB2 σ x t - 12 * dxB u x t * dxB σ x t - 6 * σ x t * dxB2 u x t -
    6 * u x t * dxB2 σ x t - δ * dxB2 σ x t - dxB4 σ x t

/-- Definitional unfolding of `boussinesqLinResidual`. -/
theorem boussinesqLinResidual_def (δ : ℝ) (u σ : ℝ → ℝ → ℂ) (x t : ℝ) :
    boussinesqLinResidual δ u σ x t =
      dtB2 σ x t - 12 * dxB u x t * dxB σ x t - 6 * σ x t * dxB2 u x t -
        6 * u x t * dxB2 σ x t - δ * dxB2 σ x t - dxB4 σ x t := rfl

/-- Predicate stating that `σ` solves the linearized Boussinesq equation around `u` everywhere. -/
def IsBoussinesqLinSol (δ : ℝ) (u σ : ℝ → ℝ → ℂ) : Prop :=
  ∀ x t : ℝ, boussinesqLinResidual δ u σ x t = 0

/-- Characterization of `IsBoussinesqLinSol`. -/
theorem isBoussinesqLinSol_iff (δ : ℝ) (u σ : ℝ → ℝ → ℂ) :
    IsBoussinesqLinSol δ u σ ↔ ∀ x t : ℝ, boussinesqLinResidual δ u σ x t = 0 := Iff.rfl

/-! ### 1D and 2D calculus helpers -/

private lemma dxB2_eq (u : ℝ → ℝ → ℂ) (x t : ℝ) :
    dxB2 u x t = deriv (deriv (fun y ↦ u y t)) x := rfl

private lemma dxB4_eq (u : ℝ → ℝ → ℂ) (x t : ℝ) :
    dxB4 u x t = deriv (deriv (fun y ↦ dxB2 u y t)) x := rfl

private lemma dtB2_eq (u : ℝ → ℝ → ℂ) (x t : ℝ) :
    dtB2 u x t = deriv (deriv (fun s ↦ u x s)) t := rfl

private lemma eventuallyEq_deriv_deriv {f g : ℝ → ℂ} {x : ℝ} (h : f =ᶠ[𝓝 x] g) :
    deriv (deriv f) x = deriv (deriv g) x :=
  Filter.EventuallyEq.deriv_eq
    (Filter.Eventually.mono h.eventuallyEq_nhds fun _ hy ↦ Filter.EventuallyEq.deriv_eq hy)

private lemma deriv_deriv_add_at {f g : ℝ → ℂ} {x : ℝ}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    deriv (deriv (fun y ↦ f y + g y)) x = deriv (deriv f) x + deriv (deriv g) x := by
  have h1 : (fun y ↦ deriv (fun z ↦ f z + g z) y) =ᶠ[𝓝 x] fun y ↦ deriv f y + deriv g y := by
    filter_upwards [hf.eventually (by simp), hg.eventually (by simp)] with y hyf hyg
    exact deriv_add (hyf.differentiableAt two_ne_zero) (hyg.differentiableAt two_ne_zero)
  rw [h1.deriv_eq]
  exact (((hf.derivWithin (m := 1) le_rfl).differentiableAt one_ne_zero).hasDerivAt.add
    ((hg.derivWithin (m := 1) le_rfl).differentiableAt one_ne_zero).hasDerivAt).deriv

private lemma deriv_deriv_const_mul_at (c : ℂ) {f : ℝ → ℂ} {x : ℝ} (hf : ContDiffAt ℝ 2 f x) :
    deriv (deriv (fun y ↦ c * f y)) x = c * deriv (deriv f) x := by
  have h1 : (fun y ↦ deriv (fun z ↦ c * f z) y) =ᶠ[𝓝 x] fun y ↦ c * deriv f y := by
    filter_upwards [hf.eventually (by simp)] with y hyf
    exact deriv_const_mul c (hyf.differentiableAt two_ne_zero)
  rw [h1.deriv_eq]
  exact (((hf.derivWithin (m := 1) le_rfl).differentiableAt
    one_ne_zero).hasDerivAt.const_mul c).deriv

private lemma deriv_deriv_mul_at {f g : ℝ → ℂ} {x : ℝ}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    deriv (deriv (fun y ↦ f y * g y)) x =
      deriv (deriv f) x * g x + 2 * deriv f x * deriv g x + f x * deriv (deriv g) x := by
  have h1 : (fun y ↦ deriv (fun z ↦ f z * g z) y) =ᶠ[𝓝 x]
      fun y ↦ deriv f y * g y + f y * deriv g y := by
    filter_upwards [hf.eventually (by simp), hg.eventually (by simp)] with y hyf hyg
    exact deriv_mul (hyf.differentiableAt two_ne_zero) (hyg.differentiableAt two_ne_zero)
  have hdf1 := ((hf.derivWithin (m := 1) le_rfl).differentiableAt one_ne_zero).hasDerivAt
  have hdg1 := ((hg.derivWithin (m := 1) le_rfl).differentiableAt one_ne_zero).hasDerivAt
  have hf1 := (hf.differentiableAt two_ne_zero).hasDerivAt
  have hg1 := (hg.differentiableAt two_ne_zero).hasDerivAt
  have hd : deriv (fun y ↦ deriv f y * g y + f y * deriv g y) x =
      deriv (deriv f) x * g x + deriv f x * deriv g x +
        (deriv f x * deriv g x + f x * deriv (deriv g) x) := by
    convert ((hdf1.mul hg1).add (hf1.mul hdg1)).deriv
  rw [h1.deriv_eq, hd]; ring

private lemma dxB2_ptReflectB (f : ℝ → ℝ → ℂ) (x t : ℝ) :
    dxB2 (ptReflectB f) x t = dxB2 f (-x) (-t) := by
  have h1 : ∀ y : ℝ, dxB (ptReflectB f) y t = -dxB f (-y) (-t) := fun y ↦ by
    rw [dxB_def, dxB_def]
    exact deriv_comp_neg (fun z ↦ f z (-t)) y
  rw [dxB2_def, dxB2_def, dxB_def, dxB_def]
  simp_rw [h1]
  rw [deriv.fun_neg, deriv_comp_neg (fun y ↦ dxB f y (-t)) x, neg_neg]

private lemma dtB2_ptReflectB (f : ℝ → ℝ → ℂ) (x t : ℝ) :
    dtB2 (ptReflectB f) x t = dtB2 f (-x) (-t) := by
  have h1 : ∀ s : ℝ, dtB (ptReflectB f) x s = -dtB f (-x) (-s) := fun s ↦ by
    rw [dtB_def, dtB_def]
    exact deriv_comp_neg (fun r ↦ f (-x) r) s
  rw [dtB2_def, dtB2_def, dtB_def, dtB_def]
  simp_rw [h1]
  rw [deriv.fun_neg, deriv_comp_neg (fun s ↦ dtB f (-x) s) t, neg_neg]

/-! ### PT-symmetry and midpoint reduction for AB-Boussinesq -/

/-- When `b = ptReflectB a`, swapping `(a, b)` in `abBoussinesqResidual` evaluates
`abBoussinesqResidual` at the `PT`-reflected point `(-x, -t)`. -/
theorem abBoussinesqResidual_swap_ptReflect (δ : ℝ) (a : ℝ → ℝ → ℂ) (x t : ℝ) :
    abBoussinesqResidual δ (ptReflectB a) a x t =
      abBoussinesqResidual δ a (ptReflectB a) (-x) (-t) := by
  let b := ptReflectB a
  have ha_eq : a = ptReflectB b := (ptReflectB_ptReflectB a).symm
  have hflux : (fun y s ↦ (9 / 4 : ℂ) * b y s ^ 2 + (3 / 2 : ℂ) * b y s * a y s -
      (3 / 4 : ℂ) * a y s ^ 2 + δ * b y s + dxB2 b y s) =
      ptReflectB (fun y s ↦ (9 / 4 : ℂ) * a y s ^ 2 + (3 / 2 : ℂ) * a y s * b y s -
        (3 / 4 : ℂ) * b y s ^ 2 + δ * a y s + dxB2 a y s) := by
    ext y s
    simp only [ptReflectB_def]
    have hbx : dxB2 b y s = dxB2 a (-y) (-s) := dxB2_ptReflectB a y s
    have hby : b y s = a (-y) (-s) := rfl
    have hay : a y s = b (-y) (-s) := by rw [ha_eq]; rfl
    rw [hbx, hby, hay]
  rw [abBoussinesqResidual_def, abBoussinesqResidual_def, dtB2_ptReflectB, hflux, dxB2_ptReflectB]

/-- Under the midpoint decomposition `u = (a + b) / 2`, twice the standard Boussinesq residual
equals the sum of the two swapped Alice–Bob Boussinesq residuals. -/
theorem boussinesqResidual_midpoint (δ : ℝ) {a b : ℝ → ℝ → ℂ} {x t : ℝ}
    (hax : ContDiffAt ℝ 4 (fun y ↦ a y t) x) (hbx : ContDiffAt ℝ 4 (fun y ↦ b y t) x)
    (hat : ContDiffAt ℝ 2 (fun s ↦ a x s) t) (hbt : ContDiffAt ℝ 2 (fun s ↦ b x s) t) :
    2 * boussinesqResidual δ (fun y s ↦ (a y s + b y s) / 2) x t =
      abBoussinesqResidual δ a b x t + abBoussinesqResidual δ b a x t := by
  set F : ℝ → ℂ := fun y ↦ (9 / 4 : ℂ) * a y t ^ 2 + (3 / 2 : ℂ) * a y t * b y t -
    (3 / 4 : ℂ) * b y t ^ 2 + δ * a y t + dxB2 a y t
  set G : ℝ → ℂ := fun y ↦ (9 / 4 : ℂ) * b y t ^ 2 + (3 / 2 : ℂ) * b y t * a y t -
    (3 / 4 : ℂ) * a y t ^ 2 + δ * b y t + dxB2 b y t
  have ha2 : ContDiffAt ℝ 2 (fun y ↦ a y t) x := hax.of_le (by norm_num)
  have hb2 : ContDiffAt ℝ 2 (fun y ↦ b y t) x := hbx.of_le (by norm_num)
  have haxx : ContDiffAt ℝ 2 (fun y ↦ dxB2 a y t) x :=
    (hax.derivWithin (m := 3) le_rfl).derivWithin (m := 2) le_rfl
  have hbxx : ContDiffAt ℝ 2 (fun y ↦ dxB2 b y t) x :=
    (hbx.derivWithin (m := 3) le_rfl).derivWithin (m := 2) le_rfl
  have hF : ContDiffAt ℝ 2 F x :=
    ((((contDiffAt_const.mul (ha2.pow 2)).add
      ((contDiffAt_const.mul ha2).mul hb2)).sub
      (contDiffAt_const.mul (hb2.pow 2))).add (contDiffAt_const.mul ha2)).add haxx
  have hG : ContDiffAt ℝ 2 G x :=
    ((((contDiffAt_const.mul (hb2.pow 2)).add
      ((contDiffAt_const.mul hb2).mul ha2)).sub
      (contDiffAt_const.mul (ha2.pow 2))).add (contDiffAt_const.mul hb2)).add hbxx
  have hdt : dtB2 (fun y s ↦ (a y s + b y s) / 2) x t = (dtB2 a x t + dtB2 b x t) / 2 := by
    have heq : (fun s ↦ (a x s + b x s) / 2) = fun s ↦ (1 / 2 : ℂ) * (a x s + b x s) := by
      ext s; ring
    rw [dtB2_eq, heq, deriv_deriv_const_mul_at (1 / 2 : ℂ) (hat.add hbt),
      deriv_deriv_add_at hat hbt, dtB2_eq, dtB2_eq]
    ring
  have hflux : (fun y ↦ 3 * ((a y t + b y t) / 2) ^ 2 + δ * ((a y t + b y t) / 2) +
      dxB2 (fun z s ↦ (a z s + b z s) / 2) y t) =ᶠ[𝓝 x]
      fun y ↦ (1 / 2 : ℂ) * (F y + G y) := by
    filter_upwards [hax.eventually (by simp), hbx.eventually (by simp)] with y hya hyb
    have hdx2 : dxB2 (fun z s ↦ (a z s + b z s) / 2) y t = (dxB2 a y t + dxB2 b y t) / 2 := by
      have heq : (fun z ↦ (a z t + b z t) / 2) = fun z ↦ (1 / 2 : ℂ) * (a z t + b z t) := by
        ext z; ring
      rw [dxB2_eq, heq, deriv_deriv_const_mul_at (1 / 2 : ℂ)
        ((hya.of_le (by norm_num)).add (hyb.of_le (by norm_num))),
        deriv_deriv_add_at (hya.of_le (by norm_num)) (hyb.of_le (by norm_num)), dxB2_eq, dxB2_eq]
      ring
    simp only [F, G, hdx2]
    ring
  have hdx2_mid : dxB2 (fun y s ↦ 3 * ((a y s + b y s) / 2) ^ 2 +
      δ * ((a y s + b y s) / 2) + dxB2 (fun z r ↦ (a z r + b z r) / 2) y s) x t =
      (1 / 2 : ℂ) * (deriv (deriv F) x + deriv (deriv G) x) := by
    have htarget : dxB2 (fun y s ↦ 3 * ((a y s + b y s) / 2) ^ 2 +
        δ * ((a y s + b y s) / 2) + dxB2 (fun z r ↦ (a z r + b z r) / 2) y s) x t =
        deriv (deriv (fun y ↦ 3 * ((a y t + b y t) / 2) ^ 2 + δ * ((a y t + b y t) / 2) +
          dxB2 (fun z s ↦ (a z s + b z s) / 2) y t)) x := rfl
    rw [htarget, eventuallyEq_deriv_deriv hflux, deriv_deriv_const_mul_at (1 / 2 : ℂ) (hF.add hG),
      deriv_deriv_add_at hF hG]
  have hF_eq : dxB2 (fun y s ↦ (9 / 4 : ℂ) * a y s ^ 2 + (3 / 2 : ℂ) * a y s * b y s -
      (3 / 4 : ℂ) * b y s ^ 2 + δ * a y s + dxB2 a y s) x t = deriv (deriv F) x := rfl
  have hG_eq : dxB2 (fun y s ↦ (9 / 4 : ℂ) * b y s ^ 2 + (3 / 2 : ℂ) * b y s * a y s -
      (3 / 4 : ℂ) * a y s ^ 2 + δ * b y s + dxB2 b y s) x t = deriv (deriv G) x := rfl
  rw [boussinesqResidual_def, abBoussinesqResidual_def, abBoussinesqResidual_def,
    hdt, hdx2_mid, hF_eq, hG_eq]
  ring

/-- Any smooth solution `a` of the nonlocal Alice–Bob Boussinesq equation yields a solution
`u(x, t) = (a(x, t) + a(-x, -t)) / 2` of the standard Boussinesq equation. -/
theorem isBoussinesqSol_midpoint_of_abBoussinesq {δ : ℝ} {a : ℝ → ℝ → ℂ}
    (hax : ∀ x t : ℝ, ContDiffAt ℝ 4 (fun y ↦ a y t) x)
    (hat : ∀ x t : ℝ, ContDiffAt ℝ 2 (fun s ↦ a x s) t)
    (hsol : IsABBoussinesqSol δ a) :
    IsBoussinesqSol δ (fun y s ↦ (a y s + ptReflectB a y s) / 2) := by
  intro x t
  have hbx : ContDiffAt ℝ 4 (fun y ↦ ptReflectB a y t) x :=
    (hax (-x) (-t)).comp x (contDiffAt_id.neg)
  have hbt : ContDiffAt ℝ 2 (fun s ↦ ptReflectB a x s) t :=
    (hat (-x) (-t)).comp t (contDiffAt_id.neg)
  have hmid := boussinesqResidual_midpoint δ (hax x t) hbx (hat x t) hbt
  rw [abBoussinesqResidual_swap_ptReflect, hsol x t, hsol (-x) (-t), add_zero] at hmid
  exact mul_eq_zero.mp hmid |>.resolve_left (by norm_num)

/-! ### Perturbation expansions for Boussinesq and AB-Boussinesq -/

/-- Rewrites the linearized Boussinesq residual in divergence form
`σ_{tt} - (6 u σ + δ σ + σ_{xx})_{xx}`. -/
theorem boussinesqLinResidual_eq_sub_dxB2 {δ : ℝ} {u σ : ℝ → ℝ → ℂ} {x t : ℝ}
    (hu : ContDiffAt ℝ 2 (fun y ↦ u y t) x) (hσ : ContDiffAt ℝ 4 (fun y ↦ σ y t) x) :
    boussinesqLinResidual δ u σ x t =
      dtB2 σ x t - dxB2 (fun y s ↦ 6 * u y s * σ y s + δ * σ y s + dxB2 σ y s) x t := by
  have hσ2 : ContDiffAt ℝ 2 (fun y ↦ σ y t) x := hσ.of_le (by norm_num)
  have hσxx : ContDiffAt ℝ 2 (fun y ↦ dxB2 σ y t) x :=
    (hσ.derivWithin (m := 3) le_rfl).derivWithin (m := 2) le_rfl
  have huσ : ContDiffAt ℝ 2 (fun y ↦ 6 * u y t * σ y t) x := (contDiffAt_const.mul hu).mul hσ2
  have hδσ : ContDiffAt ℝ 2 (fun y ↦ (δ : ℂ) * σ y t) x := contDiffAt_const.mul hσ2
  have htarget : dxB2 (fun y s ↦ 6 * u y s * σ y s + δ * σ y s + dxB2 σ y s) x t =
      deriv (deriv (fun y ↦ 6 * u y t * σ y t + δ * σ y t + dxB2 σ y t)) x := rfl
  have hprod : deriv (deriv (fun y ↦ 6 * u y t * σ y t)) x =
      6 * dxB2 u x t * σ x t + 12 * dxB u x t * dxB σ x t + 6 * u x t * dxB2 σ x t := by
    rw [show (fun y ↦ 6 * u y t * σ y t) = fun y ↦ ((6 : ℂ) * u y t) * σ y t from rfl,
      deriv_deriv_mul_at (contDiffAt_const.mul hu) hσ2, deriv_deriv_const_mul_at 6 hu,
      deriv_const_mul 6 (hu.differentiableAt two_ne_zero)]
    simp only [dxB2_eq, dxB_def]; ring
  rw [boussinesqLinResidual_def, htarget, deriv_deriv_add_at (huσ.add hδσ) hσxx,
    deriv_deriv_add_at huσ hδσ, hprod, deriv_deriv_const_mul_at (δ : ℂ) hσ2]
  simp only [dxB4_eq, dxB2_eq]; ring

/-- Exact quadratic expansion of the standard Boussinesq equation under `u ↦ u + ε σ`, showing
the nonvanishing second-order term `-3 ε^2 (σ^2)_{xx}`. -/
theorem boussinesqResidual_add_smul {δ : ℝ} {u σ : ℝ → ℝ → ℂ} {x t : ℝ}
    (hux : ContDiffAt ℝ 4 (fun y ↦ u y t) x)
    (hσx : ContDiffAt ℝ 4 (fun y ↦ σ y t) x)
    (hut : ContDiffAt ℝ 2 (fun s ↦ u x s) t)
    (hσt : ContDiffAt ℝ 2 (fun s ↦ σ x s) t)
    (ε : ℂ) :
    boussinesqResidual δ (fun y s ↦ u y s + ε * σ y s) x t =
      boussinesqResidual δ u x t + ε * boussinesqLinResidual δ u σ x t -
        3 * ε ^ 2 * dxB2 (fun y s ↦ σ y s ^ 2) x t := by
  have hdt : dtB2 (fun y s ↦ u y s + ε * σ y s) x t = dtB2 u x t + ε * dtB2 σ x t := by
    rw [dtB2_eq, deriv_deriv_add_at hut (contDiffAt_const.mul hσt), deriv_deriv_const_mul_at ε hσt]
    rfl
  have heq : (fun y ↦ 3 * (u y t + ε * σ y t) ^ 2 + δ * (u y t + ε * σ y t) +
        dxB2 (fun z s ↦ u z s + ε * σ z s) y t) =ᶠ[𝓝 x]
      fun y ↦ (3 * u y t ^ 2 + δ * u y t + dxB2 u y t) +
        ε * (6 * u y t * σ y t + δ * σ y t + dxB2 σ y t) +
        3 * ε ^ 2 * σ y t ^ 2 := by
    filter_upwards [hux.eventually (by simp), hσx.eventually (by simp)] with y hyu hyσ
    have hdx2 : dxB2 (fun z s ↦ u z s + ε * σ z s) y t = dxB2 u y t + ε * dxB2 σ y t := by
      rw [dxB2_eq, deriv_deriv_add_at (hyu.of_le (by norm_num))
        (contDiffAt_const.mul (hyσ.of_le (by norm_num))),
        deriv_deriv_const_mul_at ε (hyσ.of_le (by norm_num))]
      rfl
    rw [hdx2]; ring
  have hux2 : ContDiffAt ℝ 2 (fun y ↦ u y t) x := hux.of_le (by norm_num)
  have hσx2 : ContDiffAt ℝ 2 (fun y ↦ σ y t) x := hσx.of_le (by norm_num)
  have huxx : ContDiffAt ℝ 2 (fun y ↦ dxB2 u y t) x :=
    (hux.derivWithin (m := 3) le_rfl).derivWithin (m := 2) le_rfl
  have hσxx : ContDiffAt ℝ 2 (fun y ↦ dxB2 σ y t) x :=
    (hσx.derivWithin (m := 3) le_rfl).derivWithin (m := 2) le_rfl
  have hF : ContDiffAt ℝ 2 (fun y ↦ 3 * u y t ^ 2 + δ * u y t + dxB2 u y t) x :=
    ((contDiffAt_const.mul (hux2.pow 2)).add (contDiffAt_const.mul hux2)).add huxx
  have hG : ContDiffAt ℝ 2 (fun y ↦ 6 * u y t * σ y t + δ * σ y t + dxB2 σ y t) x :=
    (((contDiffAt_const.mul hux2).mul hσx2).add (contDiffAt_const.mul hσx2)).add hσxx
  have hH : ContDiffAt ℝ 2 (fun y ↦ σ y t ^ 2) x := hσx2.pow 2
  have htarget : dxB2 (fun y s ↦ 3 * (u y s + ε * σ y s) ^ 2 + δ * (u y s + ε * σ y s) +
        dxB2 (fun z r ↦ u z r + ε * σ z r) y s) x t =
      deriv (deriv (fun y ↦ 3 * (u y t + ε * σ y t) ^ 2 + δ * (u y t + ε * σ y t) +
        dxB2 (fun z s ↦ u z s + ε * σ z s) y t)) x := rfl
  have hsq_eq : dxB2 (fun y s ↦ σ y s ^ 2) x t = deriv (deriv (fun y ↦ σ y t ^ 2)) x := rfl
  rw [boussinesqResidual_def, hdt, htarget, eventuallyEq_deriv_deriv heq,
    deriv_deriv_add_at (hF.add (contDiffAt_const.mul hG)) (contDiffAt_const.mul hH),
    deriv_deriv_add_at hF (contDiffAt_const.mul hG),
    deriv_deriv_const_mul_at ε hG, deriv_deriv_const_mul_at (3 * ε ^ 2) hH,
    boussinesqResidual_def, boussinesqLinResidual_eq_sub_dxB2 hux2 hσx, hsq_eq]
  simp only [dxB2_eq]; ring

/-- Exact perturbation expansion of the nonlocal Alice–Bob Boussinesq equation around `(u, u)`:
all quadratic `O(ε^2)` terms vanish identically because `9/4 - 3/2 - 3/4 = 0`. -/
theorem abBoussinesqResidual_add_smul {δ : ℝ} {u σ : ℝ → ℝ → ℂ} {x t : ℝ}
    (hux : ContDiffAt ℝ 4 (fun y ↦ u y t) x)
    (hσx : ContDiffAt ℝ 4 (fun y ↦ σ y t) x)
    (hut : ContDiffAt ℝ 2 (fun s ↦ u x s) t)
    (hσt : ContDiffAt ℝ 2 (fun s ↦ σ x s) t)
    (ε : ℂ) :
    abBoussinesqResidual δ (fun y s ↦ u y s + ε * σ y s)
      (fun y s ↦ u y s - ε * σ y s) x t =
      boussinesqResidual δ u x t + ε * boussinesqLinResidual δ u σ x t := by
  have hdt : dtB2 (fun y s ↦ u y s + ε * σ y s) x t = dtB2 u x t + ε * dtB2 σ x t := by
    rw [dtB2_eq, deriv_deriv_add_at hut (contDiffAt_const.mul hσt), deriv_deriv_const_mul_at ε hσt]
    rfl
  have heq : (fun y ↦ (9 / 4 : ℂ) * (u y t + ε * σ y t) ^ 2 +
        (3 / 2 : ℂ) * (u y t + ε * σ y t) * (u y t - ε * σ y t) -
        (3 / 4 : ℂ) * (u y t - ε * σ y t) ^ 2 +
        δ * (u y t + ε * σ y t) + dxB2 (fun z s ↦ u z s + ε * σ z s) y t) =ᶠ[𝓝 x]
      fun y ↦ (3 * u y t ^ 2 + δ * u y t + dxB2 u y t) +
        ε * (6 * u y t * σ y t + δ * σ y t + dxB2 σ y t) := by
    filter_upwards [hux.eventually (by simp), hσx.eventually (by simp)] with y hyu hyσ
    have hdx2 : dxB2 (fun z s ↦ u z s + ε * σ z s) y t = dxB2 u y t + ε * dxB2 σ y t := by
      rw [dxB2_eq, deriv_deriv_add_at (hyu.of_le (by norm_num))
        (contDiffAt_const.mul (hyσ.of_le (by norm_num))),
        deriv_deriv_const_mul_at ε (hyσ.of_le (by norm_num))]
      rfl
    rw [hdx2]; ring
  have hux2 : ContDiffAt ℝ 2 (fun y ↦ u y t) x := hux.of_le (by norm_num)
  have hσx2 : ContDiffAt ℝ 2 (fun y ↦ σ y t) x := hσx.of_le (by norm_num)
  have huxx : ContDiffAt ℝ 2 (fun y ↦ dxB2 u y t) x :=
    (hux.derivWithin (m := 3) le_rfl).derivWithin (m := 2) le_rfl
  have hσxx : ContDiffAt ℝ 2 (fun y ↦ dxB2 σ y t) x :=
    (hσx.derivWithin (m := 3) le_rfl).derivWithin (m := 2) le_rfl
  have hF : ContDiffAt ℝ 2 (fun y ↦ 3 * u y t ^ 2 + δ * u y t + dxB2 u y t) x :=
    ((contDiffAt_const.mul (hux2.pow 2)).add (contDiffAt_const.mul hux2)).add huxx
  have hG : ContDiffAt ℝ 2 (fun y ↦ 6 * u y t * σ y t + δ * σ y t + dxB2 σ y t) x :=
    (((contDiffAt_const.mul hux2).mul hσx2).add (contDiffAt_const.mul hσx2)).add hσxx
  have htarget : dxB2 (fun y s ↦ (9 / 4 : ℂ) * (u y s + ε * σ y s) ^ 2 +
        (3 / 2 : ℂ) * (u y s + ε * σ y s) * (u y s - ε * σ y s) -
        (3 / 4 : ℂ) * (u y s - ε * σ y s) ^ 2 +
        δ * (u y s + ε * σ y s) + dxB2 (fun z r ↦ u z r + ε * σ z r) y s) x t =
      deriv (deriv (fun y ↦ (9 / 4 : ℂ) * (u y t + ε * σ y t) ^ 2 +
        (3 / 2 : ℂ) * (u y t + ε * σ y t) * (u y t - ε * σ y t) -
        (3 / 4 : ℂ) * (u y t - ε * σ y t) ^ 2 +
        δ * (u y t + ε * σ y t) + dxB2 (fun z s ↦ u z s + ε * σ z s) y t)) x := rfl
  rw [abBoussinesqResidual_def, hdt, htarget, eventuallyEq_deriv_deriv heq,
    deriv_deriv_add_at hF (contDiffAt_const.mul hG), deriv_deriv_const_mul_at ε hG,
    boussinesqResidual_def, boussinesqLinResidual_eq_sub_dxB2 hux2 hσx]
  simp only [dxB2_eq]; ring

/-- Companion expansion of the partner Alice–Bob Boussinesq equation under
`a ↦ u - ε σ`, `b ↦ u + ε σ`. -/
theorem abBoussinesqResidual_sub_smul {δ : ℝ} {u σ : ℝ → ℝ → ℂ} {x t : ℝ}
    (hux : ContDiffAt ℝ 4 (fun y ↦ u y t) x)
    (hσx : ContDiffAt ℝ 4 (fun y ↦ σ y t) x)
    (hut : ContDiffAt ℝ 2 (fun s ↦ u x s) t)
    (hσt : ContDiffAt ℝ 2 (fun s ↦ σ x s) t)
    (ε : ℂ) :
    abBoussinesqResidual δ (fun y s ↦ u y s - ε * σ y s)
      (fun y s ↦ u y s + ε * σ y s) x t =
      boussinesqResidual δ u x t - ε * boussinesqLinResidual δ u σ x t := by
  have h1 : (fun y s ↦ u y s - ε * σ y s) = fun y s ↦ u y s + (-ε) * σ y s := by
    ext y s; ring
  have h2 : (fun y s ↦ u y s + ε * σ y s) = fun y s ↦ u y s - (-ε) * σ y s := by
    ext y s; ring
  rw [h1, h2, abBoussinesqResidual_add_smul hux hσx hut hσt (-ε)]
  ring

/-! ### Directional derivative stability theorem -/

private def dirDeriv (v : ℝ × ℝ) (F : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  fderiv ℝ F p v

private lemma contDiffAt_dirDeriv (v : ℝ × ℝ) {F : ℝ × ℝ → ℂ} {p : ℝ × ℝ} {m n : ℕ∞ω}
    (hF : ContDiffAt ℝ n F p) (hmn : m + 1 ≤ n) :
    ContDiffAt ℝ m (dirDeriv v F) p :=
  (ContinuousLinearMap.apply ℝ ℂ v).contDiff.contDiffAt.comp p (hF.fderiv_right hmn)

private lemma dirDeriv_add (v : ℝ × ℝ) {F G : ℝ × ℝ → ℂ} {p : ℝ × ℝ}
    (hF : ContDiffAt ℝ 1 F p) (hG : ContDiffAt ℝ 1 G p) :
    dirDeriv v (fun q ↦ F q + G q) p = dirDeriv v F p + dirDeriv v G p := by
  have hd := (hF.differentiableAt one_ne_zero).hasFDerivAt.add
    (hG.differentiableAt one_ne_zero).hasFDerivAt
  change fderiv ℝ (F + G) p v = fderiv ℝ F p v + fderiv ℝ G p v
  rw [hd.fderiv]
  rfl

private lemma dirDeriv_sub (v : ℝ × ℝ) {F G : ℝ × ℝ → ℂ} {p : ℝ × ℝ}
    (hF : ContDiffAt ℝ 1 F p) (hG : ContDiffAt ℝ 1 G p) :
    dirDeriv v (fun q ↦ F q - G q) p = dirDeriv v F p - dirDeriv v G p := by
  have hd := (hF.differentiableAt one_ne_zero).hasFDerivAt.sub
    (hG.differentiableAt one_ne_zero).hasFDerivAt
  change fderiv ℝ (F - G) p v = fderiv ℝ F p v - fderiv ℝ G p v
  rw [hd.fderiv]
  rfl

private lemma dirDeriv_const_mul (v : ℝ × ℝ) (c : ℂ) {F : ℝ × ℝ → ℂ} {p : ℝ × ℝ}
    (hF : ContDiffAt ℝ 1 F p) :
    dirDeriv v (fun q ↦ c * F q) p = c * dirDeriv v F p := by
  have hd := (hF.differentiableAt one_ne_zero).hasFDerivAt.const_mul c
  rw [dirDeriv, hd.fderiv]
  rfl

private lemma dirDeriv_sq (v : ℝ × ℝ) {F : ℝ × ℝ → ℂ} {p : ℝ × ℝ}
    (hF : ContDiffAt ℝ 1 F p) :
    dirDeriv v (fun q ↦ F q ^ 2) p = 2 * F p * dirDeriv v F p := by
  have hd := (hF.differentiableAt one_ne_zero).hasFDerivAt.mul
    (hF.differentiableAt one_ne_zero).hasFDerivAt
  have h1 : (fun q ↦ F q ^ 2) = F * F := by ext q; simp [sq]
  rw [h1, dirDeriv, hd.fderiv]
  change (F p • fderiv ℝ F p + F p • fderiv ℝ F p) v = 2 * F p * fderiv ℝ F p v
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

private lemma dirDeriv_linear2_ev (v : ℝ × ℝ) (c₁ c₂ : ℂ) {F G : ℝ × ℝ → ℂ} {p : ℝ × ℝ}
    (hF : ContDiffAt ℝ 2 F p) (hG : ContDiffAt ℝ 2 G p) :
    dirDeriv v (fun q ↦ c₁ * F q + c₂ * G q) =ᶠ[𝓝 p]
      fun q ↦ c₁ * dirDeriv v F q + c₂ * dirDeriv v G q := by
  filter_upwards [hF.eventually (by simp), hG.eventually (by simp)] with q hqF hqG
  rw [dirDeriv_add v (contDiffAt_const.mul (hqF.of_le (by norm_num)))
      (contDiffAt_const.mul (hqG.of_le (by norm_num))),
    dirDeriv_const_mul v c₁ (hqF.of_le (by norm_num)),
    dirDeriv_const_mul v c₂ (hqG.of_le (by norm_num))]

private lemma dirDeriv_comm (v w : ℝ × ℝ) {F : ℝ × ℝ → ℂ} {p : ℝ × ℝ}
    (hF : ContDiffAt ℝ 2 F p) :
    dirDeriv v (dirDeriv w F) p = dirDeriv w (dirDeriv v F) p := by
  have hcomp (u : ℝ × ℝ) :
      fderiv ℝ (dirDeriv u F) p =
        (ContinuousLinearMap.apply ℝ ℂ u).comp (fderiv ℝ (fderiv ℝ F) p) := by
    have h1 := (ContinuousLinearMap.apply ℝ ℂ u).hasFDerivAt (x := fderiv ℝ F p)
    have h2 := ((hF.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero).hasFDerivAt
    exact (h1.comp p h2).fderiv
  simp only [dirDeriv, hcomp]
  change (fderiv ℝ (fderiv ℝ F) p v) w = (fderiv ℝ (fderiv ℝ F) p w) v
  exact (hF.isSymmSndFDerivAt (by simp)).eq v w

private lemma dirDeriv_comm_ev (v w : ℝ × ℝ) {F : ℝ × ℝ → ℂ} {p : ℝ × ℝ}
    (hF : ContDiffAt ℝ 3 F p) :
    dirDeriv v (dirDeriv w F) =ᶠ[𝓝 p] dirDeriv w (dirDeriv v F) := by
  filter_upwards [hF.eventually (by simp)] with q hq
  exact dirDeriv_comm v w (hq.of_le (by norm_num))

private lemma dirDeriv_eq_of_eventuallyEq {v : ℝ × ℝ} {F G : ℝ × ℝ → ℂ} {p : ℝ × ℝ}
    (h : F =ᶠ[𝓝 p] G) : dirDeriv v F p = dirDeriv v G p := by
  simp only [dirDeriv, h.fderiv_eq]

private lemma dxB_uncurry_eq {F : ℝ × ℝ → ℂ} {x t : ℝ} (hF : ContDiffAt ℝ 1 F (x, t)) :
    deriv (fun y ↦ F (y, t)) x = dirDeriv (1, 0) F (x, t) := by
  have hline : HasDerivAt (fun y : ℝ ↦ (y, t)) (1, 0) x :=
    (hasDerivAt_id x).prodMk (hasDerivAt_const x t)
  exact ((hF.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt x hline).deriv

private lemma dtB_uncurry_eq {F : ℝ × ℝ → ℂ} {x t : ℝ} (hF : ContDiffAt ℝ 1 F (x, t)) :
    deriv (fun s ↦ F (x, s)) t = dirDeriv (0, 1) F (x, t) := by
  have hline : HasDerivAt (fun s : ℝ ↦ (x, s)) (0, 1) t :=
    (hasDerivAt_const t x).prodMk (hasDerivAt_id t)
  exact ((hF.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt t hline).deriv

private lemma dxB2_uncurry_eq {F : ℝ × ℝ → ℂ} {x t : ℝ} (hF : ContDiffAt ℝ 2 F (x, t)) :
    deriv (deriv (fun y ↦ F (y, t))) x = dirDeriv (1, 0) (dirDeriv (1, 0) F) (x, t) := by
  have hline : ContinuousAt (fun y : ℝ ↦ (y, t)) x := by fun_prop
  have hev : (fun y ↦ deriv (fun z ↦ F (z, t)) y) =ᶠ[𝓝 x]
      fun y ↦ dirDeriv (1, 0) F (y, t) := by
    filter_upwards [hline.eventually (hF.eventually (by simp))] with y hy
    exact dxB_uncurry_eq (hy.of_le (by norm_num))
  rw [hev.deriv_eq]
  exact dxB_uncurry_eq (contDiffAt_dirDeriv (1, 0) hF (m := 1) le_rfl)

private lemma dtB2_uncurry_eq {F : ℝ × ℝ → ℂ} {x t : ℝ} (hF : ContDiffAt ℝ 2 F (x, t)) :
    deriv (deriv (fun s ↦ F (x, s))) t = dirDeriv (0, 1) (dirDeriv (0, 1) F) (x, t) := by
  have hline : ContinuousAt (fun s : ℝ ↦ (x, s)) t := by fun_prop
  have hev : (fun s ↦ deriv (fun r ↦ F (x, r)) s) =ᶠ[𝓝 t]
      fun s ↦ dirDeriv (0, 1) F (x, s) := by
    filter_upwards [hline.eventually (hF.eventually (by simp))] with s hs
    exact dtB_uncurry_eq (hs.of_le (by norm_num))
  rw [hev.deriv_eq]
  exact dtB_uncurry_eq (contDiffAt_dirDeriv (0, 1) hF (m := 1) le_rfl)

/-- Pointwise directional-derivative identity for the linearized Boussinesq equation:
for `σ = c₁ u_x + c₂ u_t`,
`boussinesqLinResidual δ u σ = (c₁ ∂_x + c₂ ∂_t)(boussinesqResidual δ u)`. -/
theorem boussinesqLinResidual_directional_deriv_at {δ : ℝ} {u : ℝ → ℝ → ℂ} {x t : ℝ}
    (hu : ContDiffAt ℝ 5 (Function.uncurry u) (x, t)) (c₁ c₂ : ℂ) :
    boussinesqLinResidual δ u (fun y s ↦ c₁ * dxB u y s + c₂ * dtB u y s) x t =
      c₁ * dxB (boussinesqResidual δ u) x t + c₂ * dtB (boussinesqResidual δ u) x t := by
  set v₁ : ℝ × ℝ := (1, 0)
  set v₂ : ℝ × ℝ := (0, 1)
  set U : ℝ × ℝ → ℂ := Function.uncurry u
  set S : ℝ × ℝ → ℂ := fun q ↦ c₁ * dirDeriv v₁ U q + c₂ * dirDeriv v₂ U q
  set W : ℝ × ℝ → ℂ := fun q ↦ 3 * U q ^ 2 + (δ : ℂ) * U q + dirDeriv v₁ (dirDeriv v₁ U) q
  have hU2 : ContDiffAt ℝ 2 U (x, t) := hu.of_le (by norm_num)
  have hU3 : ContDiffAt ℝ 3 U (x, t) := hu.of_le (by norm_num)
  have hDxU4 : ContDiffAt ℝ 4 (dirDeriv v₁ U) (x, t) := contDiffAt_dirDeriv v₁ hu (m := 4) le_rfl
  have hDtU4 : ContDiffAt ℝ 4 (dirDeriv v₂ U) (x, t) := contDiffAt_dirDeriv v₂ hu (m := 4) le_rfl
  have hS4 : ContDiffAt ℝ 4 S (x, t) :=
    (contDiffAt_const.mul hDxU4).add (contDiffAt_const.mul hDtU4)
  have hDx2U3 : ContDiffAt ℝ 3 (dirDeriv v₁ (dirDeriv v₁ U)) (x, t) :=
    contDiffAt_dirDeriv v₁ (hDxU4.of_le (by norm_num)) (m := 3) le_rfl
  have hDt2U3 : ContDiffAt ℝ 3 (dirDeriv v₂ (dirDeriv v₂ U)) (x, t) :=
    contDiffAt_dirDeriv v₂ (hDtU4.of_le (by norm_num)) (m := 3) le_rfl
  have hW3 : ContDiffAt ℝ 3 W (x, t) :=
    ((contDiffAt_const.mul (hU3.pow 2)).add (contDiffAt_const.mul hU3)).add hDx2U3
  have hDxW2 : ContDiffAt ℝ 2 (dirDeriv v₁ W) (x, t) := contDiffAt_dirDeriv v₁ hW3 (m := 2) le_rfl
  have hDtW2 : ContDiffAt ℝ 2 (dirDeriv v₂ W) (x, t) := contDiffAt_dirDeriv v₂ hW3 (m := 2) le_rfl
  have hDx2W1 : ContDiffAt ℝ 1 (dirDeriv v₁ (dirDeriv v₁ W)) (x, t) :=
    contDiffAt_dirDeriv v₁ hDxW2 (m := 1) le_rfl
  have hDt2U1 : ContDiffAt ℝ 1 (dirDeriv v₂ (dirDeriv v₂ U)) (x, t) := hDt2U3.of_le (by norm_num)
  have hres_ev : (fun q : ℝ × ℝ ↦ boussinesqResidual δ u q.1 q.2) =ᶠ[𝓝 (x, t)]
      fun q ↦ dirDeriv v₂ (dirDeriv v₂ U) q - dirDeriv v₁ (dirDeriv v₁ W) q := by
    filter_upwards [hu.eventually (by simp)] with q hq
    have hq2 : ContDiffAt ℝ 2 U q := hq.of_le (by norm_num)
    have hqDx2 : ContDiffAt ℝ 2 (dirDeriv v₁ (dirDeriv v₁ U)) q :=
      contDiffAt_dirDeriv v₁ (contDiffAt_dirDeriv v₁ (hq.of_le (by norm_num)) (m := 3) le_rfl)
        (m := 2) le_rfl
    have hqW : ContDiffAt ℝ 2 W q :=
      ((contDiffAt_const.mul (hq2.pow 2)).add (contDiffAt_const.mul hq2)).add hqDx2
    have hline_x : ContinuousAt (fun y : ℝ ↦ (y, q.2)) q.1 := by fun_prop
    have hW_x : (fun y ↦ 3 * u y q.2 ^ 2 + δ * u y q.2 + dxB2 u y q.2) =ᶠ[𝓝 q.1]
        fun y ↦ W (y, q.2) := by
      filter_upwards [hline_x.eventually (hq.eventually (by simp))] with y hy
      have hdx2y : dxB2 u y q.2 = dirDeriv v₁ (dirDeriv v₁ U) (y, q.2) := by
        rw [dxB2_eq]; exact dxB2_uncurry_eq (hy.of_le (by norm_num))
      simp only [W, U, Function.uncurry, hdx2y]
    have hdt2q : dtB2 u q.1 q.2 = dirDeriv v₂ (dirDeriv v₂ U) q := by
      rw [dtB2_eq]; exact dtB2_uncurry_eq hq2
    have hdx2W : dxB2 (fun y s ↦ 3 * u y s ^ 2 + δ * u y s + dxB2 u y s) q.1 q.2 =
        deriv (deriv (fun y ↦ 3 * u y q.2 ^ 2 + δ * u y q.2 + dxB2 u y q.2)) q.1 := rfl
    rw [boussinesqResidual_def, hdt2q, hdx2W, eventuallyEq_deriv_deriv hW_x,
      dxB2_uncurry_eq hqW]
  have hdx_res : dxB (boussinesqResidual δ u) x t =
      dirDeriv v₁ (dirDeriv v₂ (dirDeriv v₂ U)) (x, t) -
        dirDeriv v₁ (dirDeriv v₁ (dirDeriv v₁ W)) (x, t) := by
    have hline : ContinuousAt (fun y : ℝ ↦ (y, t)) x := by fun_prop
    have hev : (fun y ↦ boussinesqResidual δ u y t) =ᶠ[𝓝 x]
        fun y ↦ dirDeriv v₂ (dirDeriv v₂ U) (y, t) - dirDeriv v₁ (dirDeriv v₁ W) (y, t) :=
      hres_ev.comp_tendsto hline
    rw [dxB_def, hev.deriv_eq, dxB_uncurry_eq (hDt2U1.sub hDx2W1), dirDeriv_sub v₁ hDt2U1 hDx2W1]
  have hdt_res : dtB (boussinesqResidual δ u) x t =
      dirDeriv v₂ (dirDeriv v₂ (dirDeriv v₂ U)) (x, t) -
        dirDeriv v₂ (dirDeriv v₁ (dirDeriv v₁ W)) (x, t) := by
    have hline : ContinuousAt (fun s : ℝ ↦ (x, s)) t := by fun_prop
    have hev : (fun s ↦ boussinesqResidual δ u x s) =ᶠ[𝓝 t]
        fun s ↦ dirDeriv v₂ (dirDeriv v₂ U) (x, s) - dirDeriv v₁ (dirDeriv v₁ W) (x, s) :=
      hres_ev.comp_tendsto hline
    rw [dtB_def, hev.deriv_eq, dtB_uncurry_eq (hDt2U1.sub hDx2W1), dirDeriv_sub v₂ hDt2U1 hDx2W1]
  have hcomm_W : dirDeriv v₂ (dirDeriv v₁ (dirDeriv v₁ W)) (x, t) =
      dirDeriv v₁ (dirDeriv v₁ (dirDeriv v₂ W)) (x, t) := by
    rw [dirDeriv_comm v₂ v₁ hDxW2, dirDeriv_eq_of_eventuallyEq (dirDeriv_comm_ev v₂ v₁ hW3)]
  have hcombo_W : (fun q ↦ c₁ * dirDeriv v₁ W q + c₂ * dirDeriv v₂ W q) =ᶠ[𝓝 (x, t)]
      fun q ↦ 6 * U q * S q + (δ : ℂ) * S q + dirDeriv v₁ (dirDeriv v₁ S) q := by
    filter_upwards [hu.eventually (by simp)] with q hq
    have hq1 : ContDiffAt ℝ 1 U q := hq.of_le (by norm_num)
    have hq3 : ContDiffAt ℝ 3 U q := hq.of_le (by norm_num)
    have hqDx2 : ContDiffAt ℝ 2 (dirDeriv v₁ U) q := contDiffAt_dirDeriv v₁ hq3 (m := 2) le_rfl
    have hqDt2 : ContDiffAt ℝ 2 (dirDeriv v₂ U) q := contDiffAt_dirDeriv v₂ hq3 (m := 2) le_rfl
    have hqDx2U : ContDiffAt ℝ 1 (dirDeriv v₁ (dirDeriv v₁ U)) q :=
      contDiffAt_dirDeriv v₁ hqDx2 (m := 1) le_rfl
    have hdW (v : ℝ × ℝ) : dirDeriv v W q =
        6 * U q * dirDeriv v U q + (δ : ℂ) * dirDeriv v U q +
          dirDeriv v (dirDeriv v₁ (dirDeriv v₁ U)) q := by
      simp only [W]
      rw [dirDeriv_add v ((contDiffAt_const.mul (hq1.pow 2)).add (contDiffAt_const.mul hq1)) hqDx2U,
        dirDeriv_add v (contDiffAt_const.mul (hq1.pow 2)) (contDiffAt_const.mul hq1),
        dirDeriv_const_mul v 3 (hq1.pow 2), dirDeriv_sq v hq1,
        dirDeriv_const_mul v (δ : ℂ) hq1]
      ring
    have hcomm_U : dirDeriv v₂ (dirDeriv v₁ (dirDeriv v₁ U)) q =
        dirDeriv v₁ (dirDeriv v₁ (dirDeriv v₂ U)) q := by
      rw [dirDeriv_comm v₂ v₁ hqDx2, dirDeriv_eq_of_eventuallyEq (dirDeriv_comm_ev v₂ v₁ hq3)]
    have hSxx : dirDeriv v₁ (dirDeriv v₁ S) q =
        c₁ * dirDeriv v₁ (dirDeriv v₁ (dirDeriv v₁ U)) q +
          c₂ * dirDeriv v₁ (dirDeriv v₁ (dirDeriv v₂ U)) q := by
      rw [dirDeriv_eq_of_eventuallyEq (dirDeriv_linear2_ev v₁ c₁ c₂ hqDx2 hqDt2),
        dirDeriv_add v₁ (contDiffAt_const.mul hqDx2U)
          (contDiffAt_const.mul (contDiffAt_dirDeriv v₁ hqDt2 (m := 1) le_rfl)),
        dirDeriv_const_mul v₁ c₁ hqDx2U,
        dirDeriv_const_mul v₁ c₂ (contDiffAt_dirDeriv v₁ hqDt2 (m := 1) le_rfl)]
    rw [hdW v₁, hdW v₂, hcomm_U, hSxx]
    simp only [S]
    ring
  let σ : ℝ → ℝ → ℂ := fun y s ↦ c₁ * dxB u y s + c₂ * dtB u y s
  have hσ_ev : (fun q : ℝ × ℝ ↦ σ q.1 q.2) =ᶠ[𝓝 (x, t)] S := by
    filter_upwards [hu.eventually (by simp)] with q hq
    have hq1 : ContDiffAt ℝ 1 U q := hq.of_le (by norm_num)
    have hdxq : dxB u q.1 q.2 = dirDeriv v₁ U q := by rw [dxB_def]; exact dxB_uncurry_eq hq1
    have hdtq : dtB u q.1 q.2 = dirDeriv v₂ U q := by rw [dtB_def]; exact dtB_uncurry_eq hq1
    simp only [σ, S, hdxq, hdtq]
  have hσx4 : ContDiffAt ℝ 4 (fun y ↦ σ y t) x :=
    (hS4.congr_of_eventuallyEq hσ_ev).comp x ((contDiffAt_id).prodMk contDiffAt_const)
  have hux2 : ContDiffAt ℝ 2 (fun y ↦ u y t) x :=
    hU2.comp x ((contDiffAt_id).prodMk contDiffAt_const)
  have hσ_dt2 : dtB2 σ x t =
      c₁ * dirDeriv v₁ (dirDeriv v₂ (dirDeriv v₂ U)) (x, t) +
        c₂ * dirDeriv v₂ (dirDeriv v₂ (dirDeriv v₂ U)) (x, t) := by
    have hline : ContinuousAt (fun s : ℝ ↦ (x, s)) t := by fun_prop
    have hDt2U_1 : ContDiffAt ℝ 1 (dirDeriv v₂ (dirDeriv v₁ U)) (x, t) :=
      contDiffAt_dirDeriv v₂ (hDxU4.of_le (by norm_num)) (m := 1) le_rfl
    have hcomm_U : dirDeriv v₂ (dirDeriv v₂ (dirDeriv v₁ U)) (x, t) =
        dirDeriv v₁ (dirDeriv v₂ (dirDeriv v₂ U)) (x, t) := by
      rw [dirDeriv_eq_of_eventuallyEq (dirDeriv_comm_ev v₂ v₁ hU3),
        dirDeriv_comm v₂ v₁ (contDiffAt_dirDeriv v₂ hU3 (m := 2) le_rfl)]
    rw [dtB2_eq, eventuallyEq_deriv_deriv (hline.eventually hσ_ev),
      dtB2_uncurry_eq (hS4.of_le (by norm_num)),
      dirDeriv_eq_of_eventuallyEq (dirDeriv_linear2_ev v₂ c₁ c₂
        (hDxU4.of_le (by norm_num)) (hDtU4.of_le (by norm_num))),
      dirDeriv_add v₂ (contDiffAt_const.mul hDt2U_1) (contDiffAt_const.mul hDt2U1),
      dirDeriv_const_mul v₂ c₁ hDt2U_1, dirDeriv_const_mul v₂ c₂ hDt2U1, hcomm_U]
  have hσ_dx2 : dxB2 (fun y s ↦ 6 * u y s * σ y s + δ * σ y s + dxB2 σ y s) x t =
      c₁ * dirDeriv v₁ (dirDeriv v₁ (dirDeriv v₁ W)) (x, t) +
        c₂ * dirDeriv v₁ (dirDeriv v₁ (dirDeriv v₂ W)) (x, t) := by
    have hDxDv2W1 : ContDiffAt ℝ 1 (dirDeriv v₁ (dirDeriv v₂ W)) (x, t) :=
      contDiffAt_dirDeriv v₁ hDtW2 (m := 1) le_rfl
    have hlin_W : c₁ * dirDeriv v₁ (dirDeriv v₁ (dirDeriv v₁ W)) (x, t) +
        c₂ * dirDeriv v₁ (dirDeriv v₁ (dirDeriv v₂ W)) (x, t) =
        dirDeriv v₁ (dirDeriv v₁ (fun q ↦ c₁ * dirDeriv v₁ W q + c₂ * dirDeriv v₂ W q))
          (x, t) := by
      rw [dirDeriv_eq_of_eventuallyEq (dirDeriv_linear2_ev v₁ c₁ c₂ hDxW2 hDtW2),
        dirDeriv_add v₁ (contDiffAt_const.mul hDx2W1) (contDiffAt_const.mul hDxDv2W1),
        dirDeriv_const_mul v₁ c₁ hDx2W1, dirDeriv_const_mul v₁ c₂ hDxDv2W1]
    have h2 : dirDeriv v₁ (dirDeriv v₁ (fun q ↦ c₁ * dirDeriv v₁ W q + c₂ * dirDeriv v₂ W q))
          (x, t) =
        dirDeriv v₁ (dirDeriv v₁ (fun q ↦ 6 * U q * S q + (δ : ℂ) * S q +
          dirDeriv v₁ (dirDeriv v₁ S) q)) (x, t) :=
      dirDeriv_eq_of_eventuallyEq
        (hcombo_W.eventuallyEq_nhds.mono fun _ hq ↦ dirDeriv_eq_of_eventuallyEq hq)
    have hS2 : ContDiffAt ℝ 2 S (x, t) := hS4.of_le (by norm_num)
    have hSxx2 : ContDiffAt ℝ 2 (dirDeriv v₁ (dirDeriv v₁ S)) (x, t) :=
      contDiffAt_dirDeriv v₁ (contDiffAt_dirDeriv v₁ hS4 (m := 3) le_rfl) (m := 2) le_rfl
    have hRHS2 : ContDiffAt ℝ 2
        (fun q ↦ 6 * U q * S q + (δ : ℂ) * S q + dirDeriv v₁ (dirDeriv v₁ S) q) (x, t) :=
      (((contDiffAt_const.mul hU2).mul hS2).add (contDiffAt_const.mul hS2)).add hSxx2
    have hline : ContinuousAt (fun y : ℝ ↦ (y, t)) x := by fun_prop
    have hev_y : (fun y ↦ 6 * u y t * σ y t + δ * σ y t + dxB2 σ y t) =ᶠ[𝓝 x]
        fun y ↦ 6 * U (y, t) * S (y, t) + (δ : ℂ) * S (y, t) +
          dirDeriv v₁ (dirDeriv v₁ S) (y, t) := by
      filter_upwards [hline.eventually hσ_ev, hline.eventually hσ_ev.eventuallyEq_nhds,
        hline.eventually (hS4.eventually (by simp))] with y hyσ hyσ_nhds hyS
      have hlinez : ContinuousAt (fun z : ℝ ↦ (z, t)) y := by fun_prop
      have hdx2σ : dxB2 σ y t = dirDeriv v₁ (dirDeriv v₁ S) (y, t) := by
        rw [dxB2_eq, eventuallyEq_deriv_deriv (hlinez.eventually hyσ_nhds)]
        exact dxB2_uncurry_eq (hyS.of_le (by norm_num))
      simp only [U, Function.uncurry, hyσ, hdx2σ]
    have htarget : dxB2 (fun y s ↦ 6 * u y s * σ y s + δ * σ y s + dxB2 σ y s) x t =
        deriv (deriv (fun y ↦ 6 * u y t * σ y t + δ * σ y t + dxB2 σ y t)) x := rfl
    rw [hlin_W, h2, ← dxB2_uncurry_eq hRHS2, htarget, eventuallyEq_deriv_deriv hev_y]
  rw [boussinesqLinResidual_eq_sub_dxB2 hux2 hσx4, hσ_dt2, hσ_dx2, hdx_res, hdt_res, hcomm_W]
  ring

/-- Global directional-derivative linear stability theorem: for any `C^5` field `u` on `ℝ × ℝ`
and constants `c₁, c₂ : ℂ`, `σ(x, t) = c₁ u_x(x, t) + c₂ u_t(x, t)` satisfies
`boussinesqLinResidual δ u σ x t =`
`c₁ ∂_x(boussinesqResidual δ u)(x, t) + c₂ ∂_t(boussinesqResidual δ u)(x, t)`. -/
theorem boussinesqLinResidual_directional_deriv {δ : ℝ} {u : ℝ → ℝ → ℂ}
    (hu : ContDiff ℝ 5 (Function.uncurry u)) (c₁ c₂ : ℂ) (x t : ℝ) :
    boussinesqLinResidual δ u (fun y s ↦ c₁ * dxB u y s + c₂ * dtB u y s) x t =
      c₁ * dxB (boussinesqResidual δ u) x t + c₂ * dtB (boussinesqResidual δ u) x t :=
  boussinesqLinResidual_directional_deriv_at hu.contDiffAt c₁ c₂

/-- If `u` is a `C^5` solution of the Boussinesq equation, then `σ = c₁ u_x + c₂ u_t` solves
the linearized Boussinesq equation around `u`. -/
theorem isBoussinesqLinSol_directional_deriv {δ : ℝ} {u : ℝ → ℝ → ℂ}
    (hu : ContDiff ℝ 5 (Function.uncurry u)) (hsol : IsBoussinesqSol δ u) (c₁ c₂ : ℂ) :
    IsBoussinesqLinSol δ u (fun y s ↦ c₁ * dxB u y s + c₂ * dtB u y s) := by
  intro x t
  rw [boussinesqLinResidual_directional_deriv hu c₁ c₂ x t]
  have hzero : boussinesqResidual δ u = fun _ _ ↦ 0 := funext₂ hsol
  simp [hzero, dxB_def, dtB_def]

/-- Nonlinear exactness for `PT`-symmetric Boussinesq backgrounds: if `u` is a `PT`-invariant
`C^5` solution of the Boussinesq equation, then `a = u + ε (c₁ u_x + c₂ u_t)` is an exact solution
of the full nonlocal Alice–Bob Boussinesq equation (`IsABBoussinesqSol δ a`) for all `ε : ℂ`. -/
theorem isABBoussinesqSol_of_directional_deriv {δ : ℝ} {u : ℝ → ℝ → ℂ}
    (hu : ContDiff ℝ 5 (Function.uncurry u)) (hpt : IsPTInvariantB u)
    (hsol : IsBoussinesqSol δ u) (c₁ c₂ ε : ℂ) :
    IsABBoussinesqSol δ (fun y s ↦ u y s + ε * (c₁ * dxB u y s + c₂ * dtB u y s)) := by
  let σ : ℝ → ℝ → ℂ := fun y s ↦ c₁ * dxB u y s + c₂ * dtB u y s
  have hS_cd : ContDiff ℝ 4 (Function.uncurry σ) := by
    have hev : Function.uncurry σ =
        fun q : ℝ × ℝ ↦ c₁ * dirDeriv (1, 0) (Function.uncurry u) q +
          c₂ * dirDeriv (0, 1) (Function.uncurry u) q := by
      ext q
      have h1 : dxB u q.1 q.2 = dirDeriv (1, 0) (Function.uncurry u) q := by
        rw [dxB_def]; exact dxB_uncurry_eq (hu.contDiffAt (x := q) |>.of_le (by norm_num))
      have h2 : dtB u q.1 q.2 = dirDeriv (0, 1) (Function.uncurry u) q := by
        rw [dtB_def]; exact dtB_uncurry_eq (hu.contDiffAt (x := q) |>.of_le (by norm_num))
      simp only [Function.uncurry, σ, h1, h2]
    rw [hev]
    exact (contDiff_const.mul ((ContinuousLinearMap.apply ℝ ℂ (1, 0)).contDiff.comp
      (hu.fderiv_right (m := 4) le_rfl))).add
      (contDiff_const.mul ((ContinuousLinearMap.apply ℝ ℂ (0, 1)).contDiff.comp
        (hu.fderiv_right (m := 4) le_rfl)))
  have hpt_eq : ptReflectB u = u := funext₂ hpt
  have hσ_anti : ∀ y s : ℝ, ptReflectB σ y s = -σ y s := fun y s ↦ by
    have hdx : dxB u (-y) (-s) = -dxB u y s := by
      have h1 : dxB (ptReflectB u) y s = -dxB u (-y) (-s) := by
        rw [dxB_def, dxB_def]
        exact deriv_comp_neg (fun z ↦ u z (-s)) y
      rw [hpt_eq] at h1
      calc dxB u (-y) (-s) = -(-dxB u (-y) (-s)) := (neg_neg _).symm
        _ = -dxB u y s := by rw [← h1]
    have hdt : dtB u (-y) (-s) = -dtB u y s := by
      have h1 : dtB (ptReflectB u) y s = -dtB u (-y) (-s) := by
        rw [dtB_def, dtB_def]
        exact deriv_comp_neg (fun r ↦ u (-y) r) s
      rw [hpt_eq] at h1
      calc dtB u (-y) (-s) = -(-dtB u (-y) (-s)) := (neg_neg _).symm
        _ = -dtB u y s := by rw [← h1]
    simp only [ptReflectB_def, σ, hdx, hdt]
    ring
  have hlin := isBoussinesqLinSol_directional_deriv hu hsol c₁ c₂
  intro x t
  have hpartner : ptReflectB (fun y s ↦ u y s + ε * σ y s) = fun y s ↦ u y s - ε * σ y s := by
    ext y s
    change ptReflectB u y s + ε * ptReflectB σ y s = u y s - ε * σ y s
    rw [hpt y s, hσ_anti y s]
    ring
  rw [hpartner]
  have hux : ContDiffAt ℝ 4 (fun y ↦ u y t) x :=
    (hu.contDiffAt.of_le (by norm_num)).comp x (contDiffAt_id.prodMk contDiffAt_const)
  have hσx : ContDiffAt ℝ 4 (fun y ↦ σ y t) x :=
    hS_cd.contDiffAt.comp x (contDiffAt_id.prodMk contDiffAt_const)
  have hut : ContDiffAt ℝ 2 (fun s ↦ u x s) t :=
    (hu.contDiffAt.of_le (by norm_num)).comp t (contDiffAt_const.prodMk contDiffAt_id)
  have hσt : ContDiffAt ℝ 2 (fun s ↦ σ x s) t :=
    (hS_cd.contDiffAt.of_le (by norm_num)).comp t (contDiffAt_const.prodMk contDiffAt_id)
  rw [abBoussinesqResidual_add_smul hux hσx hut hσt ε, hsol x t, hlin x t, mul_zero, add_zero]

end Papers.arxiv_2112_12206

end

end
