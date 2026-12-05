module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Kassen, Aaron Barrett, Varun
   Shankar, Aaron L. Fogelson, "Immersed boundary simulations of cell-cell interactions in whole
   blood", arXiv:2108.09396, https://arxiv.org/abs/2108.09396, DOI:
   https://doi.org/10.1016/j.jcp.2022.111499. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ZMod.Basic

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# MAC Staggered-Grid Fluid Discretization and Projection Method II (`arXiv:2108.09396`)

Formalization under standard Lean axioms of the incompressible Navier–Stokes marker-and-cell
(MAC) spatial discretization, continuous-space centered difference and average operators, Morinishi
`Div.-S2` conservative advection, discrete Helmholtz momentum stage, and Projection Method II
(PmII) from Andrew Kassen, Aaron Barrett, Varun Shankar, and Aaron L. Fogelson, *Immersed boundary
simulations of cell-cell interactions in whole blood* (`arXiv:2108.09396`, Section 3).

## Main declarations

All declarations live in `namespace Papers.arxiv_2108_09396`:

* `centeredDiff`, `centeredAvg`, `centeredDiff_centeredDiff`, `Grid3D`, `MACVelocity`, `macDiv`,
  `macGrad`, `macLaplacian`, `macScalarLaplacian`, `macDiv_macGrad`, `sum_macDiv_mul`,
  `macAdvection`, `sum_macAdvection_u_eq_zero`, `sum_macAdvection_v_eq_zero`,
  `sum_macAdvection_w_eq_zero`, `sum_macAdvection_eq_zero`, `sum_u_mul_macAdvection_u`,
  `sum_v_mul_macAdvection_v`, `sum_w_mul_macAdvection_w`,
  `sum_macVelocity_mul_macAdvection_eq_zero`.
* `macVecLaplacian`, `macHelmholtz`, `macMomentumRHS`, `sum_mul_macScalarLaplacian_symm`,
  `sum_mul_macScalarLaplacian_nonpos`, `sum_mul_macHelmholtz_symm`,
  `sum_sq_le_sum_mul_macHelmholtz`, `injective_macHelmholtz`, `macGrad_macScalarLaplacian_eq`,
  `pmIIVelocityUpdate`, `pmIIPressureUpdate`, `macDiv_pmIIVelocityUpdate_eq_zero`,
  `macHelmholtz_pmIIVelocityUpdate_eq`, `sum_macDiv_eq_zero`, `sum_macLaplacian_eq_zero`,
  `sum_pmIIVelocityUpdate_mul_macGrad_eq_zero`, `macDiv_pmII_witness`.

## Source correspondence

* `fluid-discretization.tex` (and `disc-figure.tex`):
  * Section 3.1: `centeredDiff`, `centeredAvg`,
    `centeredDiff_centeredDiff`, `MACVelocity`, `macDiv`, `macGrad`, `macLaplacian`,
    `macDiv_macGrad`, `sum_macDiv_mul`, `macAdvection` (`\eqref{eq:advection}`),
    `sum_macAdvection_eq_zero`, `sum_macVelocity_mul_macAdvection_eq_zero`.
  * Section 3.2: `macVecLaplacian`, `macHelmholtz`, `macMomentumRHS`
    (`\eqref{eq:disc-momentum}`), `sum_mul_macHelmholtz_symm`, `sum_sq_le_sum_mul_macHelmholtz`,
    `injective_macHelmholtz`, `pmIIVelocityUpdate` (`\eqref{eq:vel-update}`),
    `pmIIPressureUpdate`, `macDiv_pmIIVelocityUpdate_eq_zero`,
    `macHelmholtz_pmIIVelocityUpdate_eq`, `sum_macDiv_eq_zero`,
    `sum_pmIIVelocityUpdate_mul_macGrad_eq_zero`.

## Formalization notes

Note 5 under `## Formalization Notes` in `Papers/arxiv_2108_09396/README.md` documents the sign
discrepancy on `ρ⁻¹ (f^{n+1} - ∇_h p^n)` in `\eqref{eq:disc-momentum}`
(`fluid-discretization.tex:45`), proved with the compiling witness `macMomentumRHSPrinted_pmII_ne`
and repaired by `macMomentumRHS`.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2108_09396

/-! ### 1. 3D MAC Staggered Grid, Discrete Operators, and Morinishi `Div.-S2` Conservation -/

section MACStaggeredGrid

/-- Continuous-space centered difference operator `D_a φ(x)`. -/
noncomputable def centeredDiff (h : ℝ) (a : Fin 3) (φ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (φ (x + (h / 2) • EuclideanSpace.single a 1) -
    φ (x - (h / 2) • EuclideanSpace.single a 1)) / h

/-- Definitional expansion of `centeredDiff`. -/
theorem centeredDiff_def : centeredDiff = fun h a φ x ↦
    (φ (x + (h / 2) • EuclideanSpace.single a 1) -
      φ (x - (h / 2) • EuclideanSpace.single a 1)) / h := by rfl

@[simp, grind =] theorem centeredDiff_apply (h : ℝ) (a : Fin 3)
    (φ : EuclideanSpace ℝ (Fin 3) → ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    centeredDiff h a φ x = (φ (x + (h / 2) • EuclideanSpace.single a 1) -
      φ (x - (h / 2) • EuclideanSpace.single a 1)) / h := by rfl

/-- Continuous-space centered average operator `A_a φ(x)`. -/
noncomputable def centeredAvg (h : ℝ) (a : Fin 3) (φ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (φ (x + (h / 2) • EuclideanSpace.single a 1) +
    φ (x - (h / 2) • EuclideanSpace.single a 1)) / 2

/-- Definitional expansion of `centeredAvg`. -/
theorem centeredAvg_def : centeredAvg = fun h a φ x ↦
    (φ (x + (h / 2) • EuclideanSpace.single a 1) +
      φ (x - (h / 2) • EuclideanSpace.single a 1)) / 2 := by rfl

@[simp, grind =] theorem centeredAvg_apply (h : ℝ) (a : Fin 3)
    (φ : EuclideanSpace ℝ (Fin 3) → ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    centeredAvg h a φ x = (φ (x + (h / 2) • EuclideanSpace.single a 1) +
      φ (x - (h / 2) • EuclideanSpace.single a 1)) / 2 := by rfl

/-- Iterating `centeredDiff` along axis `a` for `h ≠ 0` recovers the 3-point second difference. -/
theorem centeredDiff_centeredDiff {h : ℝ} (hh : h ≠ 0) (a : Fin 3)
    (φ : EuclideanSpace ℝ (Fin 3) → ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    centeredDiff h a (centeredDiff h a φ) x =
      (φ (x + h • EuclideanSpace.single a 1) - 2 * φ x +
        φ (x - h • EuclideanSpace.single a 1)) / h ^ 2 := by
  simp only [centeredDiff_apply]
  have hp : x + (h / 2) • EuclideanSpace.single a (1 : ℝ) +
      (h / 2) • EuclideanSpace.single a (1 : ℝ) = x + h • EuclideanSpace.single a (1 : ℝ) := by
    rw [add_assoc, ← add_smul]; ring_nf
  have hm : x - (h / 2) • EuclideanSpace.single a (1 : ℝ) -
      (h / 2) • EuclideanSpace.single a (1 : ℝ) = x - h • EuclideanSpace.single a (1 : ℝ) := by
    rw [sub_sub, ← add_smul]; ring_nf
  rw [hp, add_sub_cancel_right, sub_add_cancel, hm]; field_simp; ring

/-- Index type `ZMod Nx × ZMod Ny × ZMod Nz` for a periodic 3D `Nx × Ny × Nz` grid. -/
abbrev Grid3D (Nx Ny Nz : ℕ) : Type := ZMod Nx × ZMod Ny × ZMod Nz

/-- Three-dimensional MAC staggered velocity field on a periodic `Nx × Ny × Nz` grid. -/
@[ext]
structure MACVelocity (Nx Ny Nz : ℕ) where
  /-- The `x`-velocity component at `(i, j, k)`. -/
  u : Grid3D Nx Ny Nz → ℝ
  /-- The `y`-velocity component at `(i, j, k)`. -/
  v : Grid3D Nx Ny Nz → ℝ
  /-- The `z`-velocity component at `(i, j, k)`. -/
  w : Grid3D Nx Ny Nz → ℝ

section MACVelocityOps
variable {Nx Ny Nz : ℕ}

/-- Zero MAC velocity field. -/
scoped instance instZeroMACVelocity : Zero (MACVelocity Nx Ny Nz) where zero := ⟨0, 0, 0⟩
/-- Pointwise sum of two MAC velocity fields. -/
scoped instance instAddMACVelocity : Add (MACVelocity Nx Ny Nz) where
  add U V := ⟨U.u + V.u, U.v + V.v, U.w + V.w⟩
/-- Pointwise difference of two MAC velocity fields. -/
scoped instance instSubMACVelocity : Sub (MACVelocity Nx Ny Nz) where
  sub U V := ⟨U.u - V.u, U.v - V.v, U.w - V.w⟩
/-- Pointwise negation of a MAC velocity field. -/
scoped instance instNegMACVelocity : Neg (MACVelocity Nx Ny Nz) where neg U := ⟨-U.u, -U.v, -U.w⟩
/-- Scalar multiplication on MAC velocity fields. -/
scoped instance instSMulRealMACVelocity : SMul ℝ (MACVelocity Nx Ny Nz) where
  smul c U := ⟨c • U.u, c • U.v, c • U.w⟩

@[simp] theorem macVelocity_zero_u (x : Grid3D Nx Ny Nz) : (0 : MACVelocity Nx Ny Nz).u x = 0 := by
  rfl
@[simp] theorem macVelocity_zero_v (x : Grid3D Nx Ny Nz) : (0 : MACVelocity Nx Ny Nz).v x = 0 := by
  rfl
@[simp] theorem macVelocity_zero_w (x : Grid3D Nx Ny Nz) : (0 : MACVelocity Nx Ny Nz).w x = 0 := by
  rfl
@[simp] theorem macVelocity_add_u (U V : MACVelocity Nx Ny Nz) (x : Grid3D Nx Ny Nz) :
    (U + V).u x = U.u x + V.u x := by rfl
@[simp] theorem macVelocity_add_v (U V : MACVelocity Nx Ny Nz) (x : Grid3D Nx Ny Nz) :
    (U + V).v x = U.v x + V.v x := by rfl
@[simp] theorem macVelocity_add_w (U V : MACVelocity Nx Ny Nz) (x : Grid3D Nx Ny Nz) :
    (U + V).w x = U.w x + V.w x := by rfl
@[simp] theorem macVelocity_sub_u (U V : MACVelocity Nx Ny Nz) (x : Grid3D Nx Ny Nz) :
    (U - V).u x = U.u x - V.u x := by rfl
@[simp] theorem macVelocity_sub_v (U V : MACVelocity Nx Ny Nz) (x : Grid3D Nx Ny Nz) :
    (U - V).v x = U.v x - V.v x := by rfl
@[simp] theorem macVelocity_sub_w (U V : MACVelocity Nx Ny Nz) (x : Grid3D Nx Ny Nz) :
    (U - V).w x = U.w x - V.w x := by rfl
@[simp] theorem macVelocity_neg_u (U : MACVelocity Nx Ny Nz) (x : Grid3D Nx Ny Nz) :
    (-U).u x = -U.u x := by rfl
@[simp] theorem macVelocity_neg_v (U : MACVelocity Nx Ny Nz) (x : Grid3D Nx Ny Nz) :
    (-U).v x = -U.v x := by rfl
@[simp] theorem macVelocity_neg_w (U : MACVelocity Nx Ny Nz) (x : Grid3D Nx Ny Nz) :
    (-U).w x = -U.w x := by rfl
@[simp] theorem macVelocity_smul_u (c : ℝ) (U : MACVelocity Nx Ny Nz) (x : Grid3D Nx Ny Nz) :
    (c • U).u x = c * U.u x := by rfl
@[simp] theorem macVelocity_smul_v (c : ℝ) (U : MACVelocity Nx Ny Nz) (x : Grid3D Nx Ny Nz) :
    (c • U).v x = c * U.v x := by rfl
@[simp] theorem macVelocity_smul_w (c : ℝ) (U : MACVelocity Nx Ny Nz) (x : Grid3D Nx Ny Nz) :
    (c • U).w x = c * U.w x := by rfl

end MACVelocityOps

private def shiftX (Nx Ny Nz : ℕ) : Equiv.Perm (Grid3D Nx Ny Nz) :=
  ⟨fun p ↦ (p.1 + 1, p.2.1, p.2.2), fun p ↦ (p.1 - 1, p.2.1, p.2.2),
    fun p ↦ by simp, fun p ↦ by simp⟩
private def shiftY (Nx Ny Nz : ℕ) : Equiv.Perm (Grid3D Nx Ny Nz) :=
  ⟨fun p ↦ (p.1, p.2.1 + 1, p.2.2), fun p ↦ (p.1, p.2.1 - 1, p.2.2),
    fun p ↦ by simp, fun p ↦ by simp⟩
private def shiftZ (Nx Ny Nz : ℕ) : Equiv.Perm (Grid3D Nx Ny Nz) :=
  ⟨fun p ↦ (p.1, p.2.1, p.2.2 + 1), fun p ↦ (p.1, p.2.1, p.2.2 - 1),
    fun p ↦ by simp, fun p ↦ by simp⟩

/-- Centered MAC discrete divergence `∇_h · U` at cell centers with spacing `h`. -/
noncomputable def macDiv {Nx Ny Nz : ℕ} (h : ℝ) (U : MACVelocity Nx Ny Nz) : Grid3D Nx Ny Nz → ℝ :=
  fun x ↦ (U.u (x.1 + 1, x.2.1, x.2.2) - U.u x + (U.v (x.1, x.2.1 + 1, x.2.2) - U.v x) +
    (U.w (x.1, x.2.1, x.2.2 + 1) - U.w x)) / h

/-- Definitional expansion of `macDiv`. -/
theorem macDiv_def {Nx Ny Nz : ℕ} : macDiv (Nx := Nx) (Ny := Ny) (Nz := Nz) = fun h U x ↦
    (U.u (x.1 + 1, x.2.1, x.2.2) - U.u x + (U.v (x.1, x.2.1 + 1, x.2.2) - U.v x) +
      (U.w (x.1, x.2.1, x.2.2 + 1) - U.w x)) / h := by rfl

@[simp, grind =] theorem macDiv_apply {Nx Ny Nz : ℕ} (h : ℝ) (U : MACVelocity Nx Ny Nz)
    (x : Grid3D Nx Ny Nz) : macDiv h U x = (U.u (x.1 + 1, x.2.1, x.2.2) - U.u x +
      (U.v (x.1, x.2.1 + 1, x.2.2) - U.v x) + (U.w (x.1, x.2.1, x.2.2 + 1) - U.w x)) / h := by rfl

/-- Linearity of `macDiv` under subtraction. -/
theorem macDiv_sub {Nx Ny Nz : ℕ} (h : ℝ) (U V : MACVelocity Nx Ny Nz) :
    macDiv h (U - V) = macDiv h U - macDiv h V := by
  ext x; simp only [macDiv_apply, macVelocity_sub_u, macVelocity_sub_v, macVelocity_sub_w,
    Pi.sub_apply]; ring

/-- Homogeneity of `macDiv` under scalar multiplication. -/
theorem macDiv_smul {Nx Ny Nz : ℕ} (h c : ℝ) (U : MACVelocity Nx Ny Nz) :
    macDiv h (c • U) = c • macDiv h U := by
  ext x; simp only [macDiv_apply, macVelocity_smul_u, macVelocity_smul_v, macVelocity_smul_w,
    Pi.smul_apply, smul_eq_mul]; ring

/-- Centered MAC discrete gradient `∇_h p` mapping cell-centered scalars to cell-face velocities. -/
noncomputable def macGrad {Nx Ny Nz : ℕ} (h : ℝ) (p : Grid3D Nx Ny Nz → ℝ) :
    MACVelocity Nx Ny Nz :=
  ⟨fun x ↦ (p x - p (x.1 - 1, x.2.1, x.2.2)) / h,
    fun x ↦ (p x - p (x.1, x.2.1 - 1, x.2.2)) / h,
    fun x ↦ (p x - p (x.1, x.2.1, x.2.2 - 1)) / h⟩

/-- Definitional expansion of `macGrad`. -/
theorem macGrad_def {Nx Ny Nz : ℕ} : macGrad (Nx := Nx) (Ny := Ny) (Nz := Nz) = fun h p ↦
    ⟨fun x ↦ (p x - p (x.1 - 1, x.2.1, x.2.2)) / h,
      fun x ↦ (p x - p (x.1, x.2.1 - 1, x.2.2)) / h,
      fun x ↦ (p x - p (x.1, x.2.1, x.2.2 - 1)) / h⟩ := by rfl

@[simp, grind =] theorem macGrad_u_apply {Nx Ny Nz : ℕ} (h : ℝ) (p : Grid3D Nx Ny Nz → ℝ)
    (x : Grid3D Nx Ny Nz) : (macGrad h p).u x = (p x - p (x.1 - 1, x.2.1, x.2.2)) / h := by rfl
@[simp, grind =] theorem macGrad_v_apply {Nx Ny Nz : ℕ} (h : ℝ) (p : Grid3D Nx Ny Nz → ℝ)
    (x : Grid3D Nx Ny Nz) : (macGrad h p).v x = (p x - p (x.1, x.2.1 - 1, x.2.2)) / h := by rfl
@[simp, grind =] theorem macGrad_w_apply {Nx Ny Nz : ℕ} (h : ℝ) (p : Grid3D Nx Ny Nz → ℝ)
    (x : Grid3D Nx Ny Nz) : (macGrad h p).w x = (p x - p (x.1, x.2.1, x.2.2 - 1)) / h := by rfl

/-- The standard 7-point periodic discrete Laplacian `Δ_h p` on `Grid3D Nx Ny Nz`. -/
noncomputable def macLaplacian {Nx Ny Nz : ℕ} (h : ℝ) (p : Grid3D Nx Ny Nz → ℝ) :
    Grid3D Nx Ny Nz → ℝ :=
  fun x ↦ (p (x.1 + 1, x.2.1, x.2.2) + p (x.1 - 1, x.2.1, x.2.2) +
    p (x.1, x.2.1 + 1, x.2.2) + p (x.1, x.2.1 - 1, x.2.2) +
    p (x.1, x.2.1, x.2.2 + 1) + p (x.1, x.2.1, x.2.2 - 1) - 6 * p x) / h ^ 2

/-- Alias `macScalarLaplacian` for the 7-point periodic scalar discrete Laplacian `macLaplacian`. -/
noncomputable abbrev macScalarLaplacian {Nx Ny Nz : ℕ} (h : ℝ) (p : Grid3D Nx Ny Nz → ℝ) :
    Grid3D Nx Ny Nz → ℝ := macLaplacian h p

/-- Definitional expansion of `macLaplacian`. -/
theorem macLaplacian_def {Nx Ny Nz : ℕ} : macLaplacian (Nx := Nx) (Ny := Ny) (Nz := Nz) =
    fun h p x ↦ (p (x.1 + 1, x.2.1, x.2.2) + p (x.1 - 1, x.2.1, x.2.2) +
      p (x.1, x.2.1 + 1, x.2.2) + p (x.1, x.2.1 - 1, x.2.2) +
      p (x.1, x.2.1, x.2.2 + 1) + p (x.1, x.2.1, x.2.2 - 1) - 6 * p x) / h ^ 2 := by rfl

@[simp, grind =] theorem macLaplacian_apply {Nx Ny Nz : ℕ} (h : ℝ)
    (p : Grid3D Nx Ny Nz → ℝ) (x : Grid3D Nx Ny Nz) :
    macLaplacian h p x = (p (x.1 + 1, x.2.1, x.2.2) + p (x.1 - 1, x.2.1, x.2.2) +
      p (x.1, x.2.1 + 1, x.2.2) + p (x.1, x.2.1 - 1, x.2.2) +
      p (x.1, x.2.1, x.2.2 + 1) + p (x.1, x.2.1, x.2.2 - 1) - 6 * p x) / h ^ 2 := by rfl

/-- `∇_h · (∇_h p) = Δ_h p` for all `Nx, Ny, Nz : ℕ` and `h : ℝ`. -/
theorem macDiv_macGrad {Nx Ny Nz : ℕ} (h : ℝ) (p : Grid3D Nx Ny Nz → ℝ) :
    macDiv h (macGrad h p) = macLaplacian h p := by
  ext ⟨i, j, k⟩
  simp only [macDiv_apply, macGrad_u_apply, macGrad_v_apply, macGrad_w_apply, macLaplacian_apply,
    add_sub_cancel_right]
  by_cases hh : h = 0
  · subst hh; simp
  · field_simp; ring

private lemma sum_diff_shift_mul {α : Type*} [Fintype α] (s : Equiv.Perm α) (h : ℝ)
    (f p : α → ℝ) :
    ∑ x : α, ((f (s x) - f x) / h) * p x = -(∑ x : α, f x * ((p x - p (s.symm x)) / h)) := by
  have hterm : ∀ x : α, ((f (s x) - f x) / h) * p x = f (s x) * (p x / h) - f x * (p x / h) :=
    fun x ↦ by ring
  simp_rw [hterm, Finset.sum_sub_distrib]
  have hshift : ∑ x : α, f (s x) * (p x / h) = ∑ x : α, f x * (p (s.symm x) / h) := by
    rw [← Equiv.sum_comp s (fun x ↦ f x * (p (s.symm x) / h))]; simp
  rw [hshift, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun x _ ↦ by ring

/-- Exact discrete integration by parts `∑ x, (∇_h · U)(x) p(x) = -⟨U, ∇_h p⟩`. -/
theorem sum_macDiv_mul {Nx Ny Nz : ℕ} [NeZero Nx] [NeZero Ny] [NeZero Nz] (h : ℝ)
    (U : MACVelocity Nx Ny Nz) (p : Grid3D Nx Ny Nz → ℝ) :
    ∑ x : Grid3D Nx Ny Nz, macDiv h U x * p x =
      -(∑ x : Grid3D Nx Ny Nz, U.u x * (macGrad h p).u x +
        ∑ x : Grid3D Nx Ny Nz, U.v x * (macGrad h p).v x +
        ∑ x : Grid3D Nx Ny Nz, U.w x * (macGrad h p).w x) := by
  have hsplit : ∀ x : Grid3D Nx Ny Nz, macDiv h U x * p x =
      ((U.u (shiftX Nx Ny Nz x) - U.u x) / h) * p x +
      ((U.v (shiftY Nx Ny Nz x) - U.v x) / h) * p x +
      ((U.w (shiftZ Nx Ny Nz x) - U.w x) / h) * p x := fun x ↦ by
    simp only [macDiv_apply, shiftX, shiftY, shiftZ, Equiv.coe_fn_mk]; ring
  simp_rw [hsplit, Finset.sum_add_distrib, sum_diff_shift_mul (shiftX Nx Ny Nz),
    sum_diff_shift_mul (shiftY Nx Ny Nz), sum_diff_shift_mul (shiftZ Nx Ny Nz)]
  simp only [shiftX, shiftY, shiftZ, Equiv.coe_fn_symm_mk, macGrad_u_apply, macGrad_v_apply,
    macGrad_w_apply]; ring

private noncomputable def avgFwd {α : Type*} (s : Equiv.Perm α) (f : α → ℝ) (x : α) : ℝ :=
  (f (s x) + f x) / 2
private noncomputable def avgBwd {α : Type*} (s : Equiv.Perm α) (f : α → ℝ) (x : α) : ℝ :=
  (f x + f (s.symm x)) / 2
private noncomputable def advComp {α : Type*} (s₁ s₂ s₃ : Equiv.Perm α) (h : ℝ)
    (f g₂ g₃ : α → ℝ) (x : α) : ℝ :=
  ((avgFwd s₁ f x ^ 2 - avgFwd s₁ f (s₁.symm x) ^ 2) +
    (avgBwd s₁ g₂ (s₂ x) * avgBwd s₂ f (s₂ x) - avgBwd s₁ g₂ x * avgBwd s₂ f x) +
    (avgBwd s₁ g₃ (s₃ x) * avgBwd s₃ f (s₃ x) - avgBwd s₁ g₃ x * avgBwd s₃ f x)) / h

/-- Morinishi `Div.-S2` conservative discrete advection operator `∇_h · (U ⊗ U)`. -/
noncomputable def macAdvection {Nx Ny Nz : ℕ} (h : ℝ) (U : MACVelocity Nx Ny Nz) :
    MACVelocity Nx Ny Nz :=
  ⟨advComp (shiftX Nx Ny Nz) (shiftY Nx Ny Nz) (shiftZ Nx Ny Nz) h U.u U.v U.w,
    advComp (shiftY Nx Ny Nz) (shiftX Nx Ny Nz) (shiftZ Nx Ny Nz) h U.v U.u U.w,
    advComp (shiftZ Nx Ny Nz) (shiftX Nx Ny Nz) (shiftY Nx Ny Nz) h U.w U.u U.v⟩

@[simp, grind =] theorem macAdvection_u_apply {Nx Ny Nz : ℕ} (h : ℝ)
    (U : MACVelocity Nx Ny Nz) (i : ZMod Nx) (j : ZMod Ny) (k : ZMod Nz) :
    (macAdvection h U).u (i, j, k) = (((U.u (i + 1, j, k) + U.u (i, j, k)) / 2) ^ 2 -
        ((U.u (i, j, k) + U.u (i - 1, j, k)) / 2) ^ 2 +
      ((U.v (i, j + 1, k) + U.v (i - 1, j + 1, k)) / 2 * ((U.u (i, j + 1, k) + U.u (i, j, k)) / 2) -
        (U.v (i, j, k) + U.v (i - 1, j, k)) / 2 * ((U.u (i, j, k) + U.u (i, j - 1, k)) / 2)) +
      ((U.w (i, j, k + 1) + U.w (i - 1, j, k + 1)) / 2 * ((U.u (i, j, k + 1) + U.u (i, j, k)) / 2) -
        (U.w (i, j, k) + U.w (i - 1, j, k)) / 2 * ((U.u (i, j, k) + U.u (i, j, k - 1)) / 2))) /
      h := by
  simp only [macAdvection, advComp, avgFwd, avgBwd, shiftX, shiftY, shiftZ,
    Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, sub_add_cancel]; ring_nf

@[simp, grind =] theorem macAdvection_v_apply {Nx Ny Nz : ℕ} (h : ℝ)
    (U : MACVelocity Nx Ny Nz) (i : ZMod Nx) (j : ZMod Ny) (k : ZMod Nz) :
    (macAdvection h U).v (i, j, k) = (((U.u (i + 1, j, k) + U.u (i + 1, j - 1, k)) / 2 *
          ((U.v (i + 1, j, k) + U.v (i, j, k)) / 2) -
        (U.u (i, j, k) + U.u (i, j - 1, k)) / 2 * ((U.v (i, j, k) + U.v (i - 1, j, k)) / 2)) +
      (((U.v (i, j + 1, k) + U.v (i, j, k)) / 2) ^ 2 -
        ((U.v (i, j, k) + U.v (i, j - 1, k)) / 2) ^ 2) +
      ((U.w (i, j, k + 1) + U.w (i, j - 1, k + 1)) / 2 * ((U.v (i, j, k + 1) + U.v (i, j, k)) / 2) -
        (U.w (i, j, k) + U.w (i, j - 1, k)) / 2 * ((U.v (i, j, k) + U.v (i, j, k - 1)) / 2))) /
      h := by
  simp only [macAdvection, advComp, avgFwd, avgBwd, shiftX, shiftY, shiftZ,
    Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, sub_add_cancel]; ring_nf

@[simp, grind =] theorem macAdvection_w_apply {Nx Ny Nz : ℕ} (h : ℝ)
    (U : MACVelocity Nx Ny Nz) (i : ZMod Nx) (j : ZMod Ny) (k : ZMod Nz) :
    (macAdvection h U).w (i, j, k) = (((U.u (i + 1, j, k) + U.u (i + 1, j, k - 1)) / 2 *
          ((U.w (i + 1, j, k) + U.w (i, j, k)) / 2) -
        (U.u (i, j, k) + U.u (i, j, k - 1)) / 2 * ((U.w (i, j, k) + U.w (i - 1, j, k)) / 2)) +
      ((U.v (i, j + 1, k) + U.v (i, j + 1, k - 1)) / 2 * ((U.w (i, j + 1, k) + U.w (i, j, k)) / 2) -
        (U.v (i, j, k) + U.v (i, j, k - 1)) / 2 * ((U.w (i, j, k) + U.w (i, j - 1, k)) / 2)) +
      (((U.w (i, j, k + 1) + U.w (i, j, k)) / 2) ^ 2 -
        ((U.w (i, j, k) + U.w (i, j, k - 1)) / 2) ^ 2)) / h := by
  simp only [macAdvection, advComp, avgFwd, avgBwd, shiftX, shiftY, shiftZ,
    Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, sub_add_cancel]; ring_nf

private lemma sum_advComp_eq_zero {α : Type*} [Fintype α] (s₁ s₂ s₃ : Equiv.Perm α) (h : ℝ)
    (f g₂ g₃ : α → ℝ) : ∑ x : α, advComp s₁ s₂ s₃ h f g₂ g₃ x = 0 := by
  simp_rw [advComp, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Equiv.sum_comp s₁.symm (fun x ↦ avgFwd s₁ f x ^ 2),
    Equiv.sum_comp s₂ (fun x ↦ avgBwd s₁ g₂ x * avgBwd s₂ f x),
    Equiv.sum_comp s₃ (fun x ↦ avgBwd s₁ g₃ x * avgBwd s₃ f x), sub_self, add_zero, zero_div]

/-- Discrete momentum conservation for the `x`-component of `macAdvection`. -/
theorem sum_macAdvection_u_eq_zero {Nx Ny Nz : ℕ} [NeZero Nx] [NeZero Ny] [NeZero Nz]
    (h : ℝ) (U : MACVelocity Nx Ny Nz) : ∑ x : Grid3D Nx Ny Nz, (macAdvection h U).u x = 0 :=
  sum_advComp_eq_zero _ _ _ h _ _ _
/-- Discrete momentum conservation for the `y`-component of `macAdvection`. -/
theorem sum_macAdvection_v_eq_zero {Nx Ny Nz : ℕ} [NeZero Nx] [NeZero Ny] [NeZero Nz]
    (h : ℝ) (U : MACVelocity Nx Ny Nz) : ∑ x : Grid3D Nx Ny Nz, (macAdvection h U).v x = 0 :=
  sum_advComp_eq_zero _ _ _ h _ _ _
/-- Discrete momentum conservation for the `z`-component of `macAdvection`. -/
theorem sum_macAdvection_w_eq_zero {Nx Ny Nz : ℕ} [NeZero Nx] [NeZero Ny] [NeZero Nz]
    (h : ℝ) (U : MACVelocity Nx Ny Nz) : ∑ x : Grid3D Nx Ny Nz, (macAdvection h U).w x = 0 :=
  sum_advComp_eq_zero _ _ _ h _ _ _

/-- Exact discrete momentum conservation for all components of `macAdvection`. -/
theorem sum_macAdvection_eq_zero {Nx Ny Nz : ℕ} [NeZero Nx] [NeZero Ny] [NeZero Nz]
    (h : ℝ) (U : MACVelocity Nx Ny Nz) :
    (∑ x : Grid3D Nx Ny Nz, (macAdvection h U).u x = 0) ∧
      (∑ x : Grid3D Nx Ny Nz, (macAdvection h U).v x = 0) ∧
      (∑ x : Grid3D Nx Ny Nz, (macAdvection h U).w x = 0) :=
  ⟨sum_macAdvection_u_eq_zero h U, sum_macAdvection_v_eq_zero h U, sum_macAdvection_w_eq_zero h U⟩

private lemma sum_mul_diag_advection {α : Type*} [Fintype α] (s : Equiv.Perm α) (h : ℝ)
    (f : α → ℝ) : ∑ x : α, f x * ((avgFwd s f x ^ 2 - avgFwd s f (s.symm x) ^ 2) / h) =
      (1 / 4 : ℝ) * ∑ x : α, f x ^ 2 * ((f (s x) - f x + (f x - f (s.symm x))) / h) := by
  have h1 : ∀ x : α, f x * ((avgFwd s f x ^ 2 - avgFwd s f (s.symm x) ^ 2) / h) =
      f x * (avgFwd s f x ^ 2 / h) - f x * (avgFwd s f (s.symm x) ^ 2 / h) := fun x ↦ by ring
  simp_rw [h1, Finset.sum_sub_distrib]
  have hshift1 : ∑ x : α, f x * (avgFwd s f (s.symm x) ^ 2 / h) =
      ∑ x : α, f (s x) * (avgFwd s f x ^ 2 / h) := by
    rw [← Equiv.sum_comp s (fun x ↦ f x * (avgFwd s f (s.symm x) ^ 2 / h))]; simp
  rw [hshift1, ← Finset.sum_sub_distrib]
  have hexp : ∀ x : α, f x * (avgFwd s f x ^ 2 / h) - f (s x) * (avgFwd s f x ^ 2 / h) =
      ((1 / 4 : ℝ) * f x ^ 3 / h - (1 / 4 : ℝ) * f (s x) ^ 3 / h) +
      ((1 / 4 : ℝ) * (f x ^ 2 * f (s x)) / h - (1 / 4 : ℝ) * (f (s x) ^ 2 * f x) / h) :=
    fun x ↦ by simp only [avgFwd]; ring
  simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Equiv.sum_comp s (fun x ↦ (1 / 4 : ℝ) * f x ^ 3 / h), sub_self, zero_add]
  have hcross : ∑ x : α, (1 / 4 : ℝ) * (f (s x) ^ 2 * f x) / h =
      ∑ x : α, (1 / 4 : ℝ) * (f x ^ 2 * f (s.symm x)) / h := by
    rw [← Equiv.sum_comp s (fun x ↦ (1 / 4 : ℝ) * (f x ^ 2 * f (s.symm x)) / h)]; simp
  rw [hcross, ← Finset.sum_sub_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ ↦ by ring

private lemma sum_mul_offdiag_advection {α : Type*} [Fintype α] (s t : Equiv.Perm α) (h : ℝ)
    (f g : α → ℝ) :
    ∑ x : α, f x * ((avgBwd t g (s x) * avgBwd s f (s x) - avgBwd t g x * avgBwd s f x) / h) =
      (1 / 4 : ℝ) * ∑ x : α,
        f x ^ 2 * ((g (s x) - g x + (g (t.symm (s x)) - g (t.symm x))) / h) := by
  have h1 : ∀ x : α,
      f x * ((avgBwd t g (s x) * avgBwd s f (s x) - avgBwd t g x * avgBwd s f x) / h) =
        f x * (avgBwd t g (s x) * avgBwd s f (s x) / h) -
        f x * (avgBwd t g x * avgBwd s f x / h) := fun x ↦ by ring
  simp_rw [h1, Finset.sum_sub_distrib]
  have hshift1 : ∑ x : α, f x * (avgBwd t g (s x) * avgBwd s f (s x) / h) =
      ∑ x : α, f (s.symm x) * (avgBwd t g x * avgBwd s f x / h) := by
    rw [← Equiv.sum_comp s.symm (fun x ↦ f x * (avgBwd t g (s x) * avgBwd s f (s x) / h))]; simp
  rw [hshift1, ← Finset.sum_sub_distrib]
  have hexp : ∀ x : α, f (s.symm x) * (avgBwd t g x * avgBwd s f x / h) -
      f x * (avgBwd t g x * avgBwd s f x / h) =
      (1 / 4 : ℝ) * (f (s.symm x) ^ 2 * ((g x + g (t.symm x)) / h)) -
      (1 / 4 : ℝ) * (f x ^ 2 * ((g x + g (t.symm x)) / h)) := fun x ↦ by simp only [avgBwd]; ring
  simp_rw [hexp, Finset.sum_sub_distrib]
  have hshift2 : ∑ x : α, (1 / 4 : ℝ) * (f (s.symm x) ^ 2 * ((g x + g (t.symm x)) / h)) =
      ∑ x : α, (1 / 4 : ℝ) * (f x ^ 2 * ((g (s x) + g (t.symm (s x))) / h)) := by
    rw [← Equiv.sum_comp s
      (fun x ↦ (1 / 4 : ℝ) * (f (s.symm x) ^ 2 * ((g x + g (t.symm x)) / h)))]; simp
  rw [hshift2, ← Finset.sum_sub_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ ↦ by ring

private lemma sum_mul_advComp {α : Type*} [Fintype α] (s₁ s₂ s₃ : Equiv.Perm α) (h : ℝ)
    (f g₂ g₃ : α → ℝ) :
    ∑ x : α, f x * advComp s₁ s₂ s₃ h f g₂ g₃ x = (1 / 4 : ℝ) * ∑ x : α, f x ^ 2 *
      (((f (s₁ x) - f x + (f x - f (s₁.symm x))) / h) +
        ((g₂ (s₂ x) - g₂ x + (g₂ (s₁.symm (s₂ x)) - g₂ (s₁.symm x))) / h) +
        ((g₃ (s₃ x) - g₃ x + (g₃ (s₁.symm (s₃ x)) - g₃ (s₁.symm x))) / h)) := by
  have hsplit : ∀ x : α, f x * advComp s₁ s₂ s₃ h f g₂ g₃ x =
      f x * ((avgFwd s₁ f x ^ 2 - avgFwd s₁ f (s₁.symm x) ^ 2) / h) +
      f x * ((avgBwd s₁ g₂ (s₂ x) * avgBwd s₂ f (s₂ x) - avgBwd s₁ g₂ x * avgBwd s₂ f x) / h) +
      f x * ((avgBwd s₁ g₃ (s₃ x) * avgBwd s₃ f (s₃ x) - avgBwd s₁ g₃ x * avgBwd s₃ f x) / h) :=
    fun x ↦ by simp only [advComp]; ring
  simp_rw [hsplit, Finset.sum_add_distrib, sum_mul_diag_advection s₁,
    sum_mul_offdiag_advection s₂ s₁, sum_mul_offdiag_advection s₃ s₁,
    ← mul_add, ← Finset.sum_add_distrib]
  congr 1; exact Finset.sum_congr rfl fun x _ ↦ by ring

/-- Componentwise `x`-advection kinetic-energy identity. -/
theorem sum_u_mul_macAdvection_u {Nx Ny Nz : ℕ} [NeZero Nx] [NeZero Ny] [NeZero Nz]
    (h : ℝ) (U : MACVelocity Nx Ny Nz) : ∑ x : Grid3D Nx Ny Nz, U.u x * (macAdvection h U).u x =
      (1 / 4 : ℝ) * ∑ x : Grid3D Nx Ny Nz,
        U.u x ^ 2 * (macDiv h U x + macDiv h U (x.1 - 1, x.2.1, x.2.2)) := by
  change ∑ x : Grid3D Nx Ny Nz, U.u x * advComp _ _ _ h U.u U.v U.w x = _
  rw [sum_mul_advComp]; congr 1; refine Finset.sum_congr rfl fun ⟨i, j, k⟩ _ ↦ ?_
  simp only [shiftX, shiftY, shiftZ, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, macDiv_apply]; ring_nf

/-- Componentwise `y`-advection kinetic-energy identity. -/
theorem sum_v_mul_macAdvection_v {Nx Ny Nz : ℕ} [NeZero Nx] [NeZero Ny] [NeZero Nz]
    (h : ℝ) (U : MACVelocity Nx Ny Nz) : ∑ x : Grid3D Nx Ny Nz, U.v x * (macAdvection h U).v x =
      (1 / 4 : ℝ) * ∑ x : Grid3D Nx Ny Nz,
        U.v x ^ 2 * (macDiv h U x + macDiv h U (x.1, x.2.1 - 1, x.2.2)) := by
  change ∑ x : Grid3D Nx Ny Nz, U.v x * advComp _ _ _ h U.v U.u U.w x = _
  rw [sum_mul_advComp]; congr 1; refine Finset.sum_congr rfl fun ⟨i, j, k⟩ _ ↦ ?_
  simp only [shiftX, shiftY, shiftZ, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, macDiv_apply]; ring_nf

/-- Componentwise `z`-advection kinetic-energy identity. -/
theorem sum_w_mul_macAdvection_w {Nx Ny Nz : ℕ} [NeZero Nx] [NeZero Ny] [NeZero Nz]
    (h : ℝ) (U : MACVelocity Nx Ny Nz) : ∑ x : Grid3D Nx Ny Nz, U.w x * (macAdvection h U).w x =
      (1 / 4 : ℝ) * ∑ x : Grid3D Nx Ny Nz,
        U.w x ^ 2 * (macDiv h U x + macDiv h U (x.1, x.2.1, x.2.2 - 1)) := by
  change ∑ x : Grid3D Nx Ny Nz, U.w x * advComp _ _ _ h U.w U.u U.v x = _
  rw [sum_mul_advComp]; congr 1; refine Finset.sum_congr rfl fun ⟨i, j, k⟩ _ ↦ ?_
  simp only [shiftX, shiftY, shiftZ, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, macDiv_apply]; ring_nf

/-- **Morinishi `Div.-S2` discrete kinetic-energy conservation** when `∇_h · U = 0`. -/
theorem sum_macVelocity_mul_macAdvection_eq_zero {Nx Ny Nz : ℕ} [NeZero Nx] [NeZero Ny] [NeZero Nz]
    (h : ℝ) (U : MACVelocity Nx Ny Nz) (hdiv : ∀ x : Grid3D Nx Ny Nz, macDiv h U x = 0) :
    ∑ x : Grid3D Nx Ny Nz, (U.u x * (macAdvection h U).u x +
      U.v x * (macAdvection h U).v x + U.w x * (macAdvection h U).w x) = 0 := by
  simp_rw [Finset.sum_add_distrib, sum_u_mul_macAdvection_u, sum_v_mul_macAdvection_v,
    sum_w_mul_macAdvection_w, hdiv, add_zero, mul_zero, Finset.sum_const_zero, mul_zero, add_zero]

end MACStaggeredGrid

/-! ### 2. Discrete MAC Helmholtz Stage and Projection Method II (PmII) -/

section ProjectionMethodII

/-- Componentwise 7-point periodic discrete Laplacian `Δ_h U` on `MACVelocity Nx Ny Nz`. -/
noncomputable def macVecLaplacian {Nx Ny Nz : ℕ} (h : ℝ) (U : MACVelocity Nx Ny Nz) :
    MACVelocity Nx Ny Nz :=
  ⟨macScalarLaplacian h U.u, macScalarLaplacian h U.v, macScalarLaplacian h U.w⟩

/-- Definitional expansion of `macVecLaplacian`. -/
theorem macVecLaplacian_def {Nx Ny Nz : ℕ} : macVecLaplacian (Nx := Nx) (Ny := Ny) (Nz := Nz) =
    fun h U ↦ ⟨macScalarLaplacian h U.u, macScalarLaplacian h U.v, macScalarLaplacian h U.w⟩ := by
  rfl
@[simp, grind =] theorem macVecLaplacian_u_apply {Nx Ny Nz : ℕ} (h : ℝ)
    (U : MACVelocity Nx Ny Nz) (x : Grid3D Nx Ny Nz) :
    (macVecLaplacian h U).u x = macScalarLaplacian h U.u x := by rfl
@[simp, grind =] theorem macVecLaplacian_v_apply {Nx Ny Nz : ℕ} (h : ℝ)
    (U : MACVelocity Nx Ny Nz) (x : Grid3D Nx Ny Nz) :
    (macVecLaplacian h U).v x = macScalarLaplacian h U.v x := by rfl
@[simp, grind =] theorem macVecLaplacian_w_apply {Nx Ny Nz : ℕ} (h : ℝ)
    (U : MACVelocity Nx Ny Nz) (x : Grid3D Nx Ny Nz) :
    (macVecLaplacian h U).w x = macScalarLaplacian h U.w x := by rfl

/-- Discrete MAC Helmholtz operator `(I - (k μ / ρ) Δ_h) U` (`\eqref{eq:disc-momentum}`). -/
noncomputable def macHelmholtz {Nx Ny Nz : ℕ} (k ρ μ h : ℝ) (U : MACVelocity Nx Ny Nz) :
    MACVelocity Nx Ny Nz := U - (k * μ / ρ) • macVecLaplacian h U

/-- Definitional expansion of `macHelmholtz`. -/
theorem macHelmholtz_def {Nx Ny Nz : ℕ} : macHelmholtz (Nx := Nx) (Ny := Ny) (Nz := Nz) =
    fun k ρ μ h U ↦ U - (k * μ / ρ) • macVecLaplacian h U := by rfl
@[simp, grind =] theorem macHelmholtz_u_apply {Nx Ny Nz : ℕ} (k ρ μ h : ℝ)
    (U : MACVelocity Nx Ny Nz) (x : Grid3D Nx Ny Nz) :
    (macHelmholtz k ρ μ h U).u x = U.u x - (k * μ / ρ) * macScalarLaplacian h U.u x := by rfl
@[simp, grind =] theorem macHelmholtz_v_apply {Nx Ny Nz : ℕ} (k ρ μ h : ℝ)
    (U : MACVelocity Nx Ny Nz) (x : Grid3D Nx Ny Nz) :
    (macHelmholtz k ρ μ h U).v x = U.v x - (k * μ / ρ) * macScalarLaplacian h U.v x := by rfl
@[simp, grind =] theorem macHelmholtz_w_apply {Nx Ny Nz : ℕ} (k ρ μ h : ℝ)
    (U : MACVelocity Nx Ny Nz) (x : Grid3D Nx Ny Nz) :
    (macHelmholtz k ρ μ h U).w x = U.w x - (k * μ / ρ) * macScalarLaplacian h U.w x := by rfl

/-- Repaired right-hand side `U - k (∇_h · (U ⊗ U) - ρ⁻¹ (f - ∇_h p))` of the backward-forward
Euler momentum stage consistent with `\eqref{eq:ins-momentum}` and PmII
(`Papers/arxiv_2108_09396/README.md`, `## Formalization Notes`, Note 5). -/
noncomputable def macMomentumRHS {Nx Ny Nz : ℕ} (k ρ h : ℝ) (U f : MACVelocity Nx Ny Nz)
    (p : Grid3D Nx Ny Nz → ℝ) : MACVelocity Nx Ny Nz :=
  U - k • (macAdvection h U - ρ⁻¹ • (f - macGrad h p))

/-- Definitional expansion of `macMomentumRHS`. -/
theorem macMomentumRHS_def {Nx Ny Nz : ℕ} : macMomentumRHS (Nx := Nx) (Ny := Ny) (Nz := Nz) =
    fun k ρ h U f p ↦ U - k • (macAdvection h U - ρ⁻¹ • (f - macGrad h p)) := by rfl
@[simp, grind =] theorem macMomentumRHS_u_apply {Nx Ny Nz : ℕ} (k ρ h : ℝ)
    (U f : MACVelocity Nx Ny Nz) (p : Grid3D Nx Ny Nz → ℝ) (x : Grid3D Nx Ny Nz) :
    (macMomentumRHS k ρ h U f p).u x =
      U.u x - k * ((macAdvection h U).u x - ρ⁻¹ * (f.u x - (macGrad h p).u x)) := by rfl
@[simp, grind =] theorem macMomentumRHS_v_apply {Nx Ny Nz : ℕ} (k ρ h : ℝ)
    (U f : MACVelocity Nx Ny Nz) (p : Grid3D Nx Ny Nz → ℝ) (x : Grid3D Nx Ny Nz) :
    (macMomentumRHS k ρ h U f p).v x =
      U.v x - k * ((macAdvection h U).v x - ρ⁻¹ * (f.v x - (macGrad h p).v x)) := by rfl
@[simp, grind =] theorem macMomentumRHS_w_apply {Nx Ny Nz : ℕ} (k ρ h : ℝ)
    (U f : MACVelocity Nx Ny Nz) (p : Grid3D Nx Ny Nz → ℝ) (x : Grid3D Nx Ny Nz) :
    (macMomentumRHS k ρ h U f p).w x =
      U.w x - k * ((macAdvection h U).w x - ρ⁻¹ * (f.w x - (macGrad h p).w x)) := by rfl

/-- Verbatim printed right-hand side `U - k (∇_h · (U ⊗ U) + ρ⁻¹ (f - ∇_h p))` of
`\eqref{eq:disc-momentum}` (`fluid-discretization.tex:45`), carrying a reversed sign on
`ρ⁻¹ (f - ∇_h p)` relative to `\eqref{eq:ins-momentum}` and PmII. -/
noncomputable def macMomentumRHSPrinted {Nx Ny Nz : ℕ} (k ρ h : ℝ) (U f : MACVelocity Nx Ny Nz)
    (p : Grid3D Nx Ny Nz → ℝ) : MACVelocity Nx Ny Nz :=
  U - k • (macAdvection h U + ρ⁻¹ • (f - macGrad h p))

/-- Definitional expansion of `macMomentumRHSPrinted`. -/
theorem macMomentumRHSPrinted_def {Nx Ny Nz : ℕ} :
    macMomentumRHSPrinted (Nx := Nx) (Ny := Ny) (Nz := Nz) =
      fun k ρ h U f p ↦ U - k • (macAdvection h U + ρ⁻¹ • (f - macGrad h p)) := by rfl
@[simp, grind =] theorem macMomentumRHSPrinted_u_apply {Nx Ny Nz : ℕ} (k ρ h : ℝ)
    (U f : MACVelocity Nx Ny Nz) (p : Grid3D Nx Ny Nz → ℝ) (x : Grid3D Nx Ny Nz) :
    (macMomentumRHSPrinted k ρ h U f p).u x =
      U.u x - k * ((macAdvection h U).u x + ρ⁻¹ * (f.u x - (macGrad h p).u x)) := by rfl
@[simp, grind =] theorem macMomentumRHSPrinted_v_apply {Nx Ny Nz : ℕ} (k ρ h : ℝ)
    (U f : MACVelocity Nx Ny Nz) (p : Grid3D Nx Ny Nz → ℝ) (x : Grid3D Nx Ny Nz) :
    (macMomentumRHSPrinted k ρ h U f p).v x =
      U.v x - k * ((macAdvection h U).v x + ρ⁻¹ * (f.v x - (macGrad h p).v x)) := by rfl
@[simp, grind =] theorem macMomentumRHSPrinted_w_apply {Nx Ny Nz : ℕ} (k ρ h : ℝ)
    (U f : MACVelocity Nx Ny Nz) (p : Grid3D Nx Ny Nz → ℝ) (x : Grid3D Nx Ny Nz) :
    (macMomentumRHSPrinted k ρ h U f p).w x =
      U.w x - k * ((macAdvection h U).w x + ρ⁻¹ * (f.w x - (macGrad h p).w x)) := by rfl

private lemma macHelmholtz_sub {Nx Ny Nz : ℕ} (k ρ μ h : ℝ) (U V : MACVelocity Nx Ny Nz) :
    macHelmholtz k ρ μ h (U - V) = macHelmholtz k ρ μ h U - macHelmholtz k ρ μ h V := by
  ext x <;>
    simp only [macHelmholtz_u_apply, macHelmholtz_v_apply, macHelmholtz_w_apply, macVelocity_sub_u,
      macVelocity_sub_v, macVelocity_sub_w, macLaplacian_apply] <;> ring

private lemma macHelmholtz_smul {Nx Ny Nz : ℕ} (k ρ μ h c : ℝ) (U : MACVelocity Nx Ny Nz) :
    macHelmholtz k ρ μ h (c • U) = c • macHelmholtz k ρ μ h U := by
  ext x <;>
    simp only [macHelmholtz_u_apply, macHelmholtz_v_apply, macHelmholtz_w_apply, macVelocity_smul_u,
      macVelocity_smul_v, macVelocity_smul_w, macLaplacian_apply] <;> ring

private lemma sum_mul_macScalarLaplacian_eq {Nx Ny Nz : ℕ} [NeZero Nx] [NeZero Ny] [NeZero Nz]
    (h : ℝ) (u v : Grid3D Nx Ny Nz → ℝ) :
    ∑ x : Grid3D Nx Ny Nz, u x * macScalarLaplacian h v x =
      -(∑ x : Grid3D Nx Ny Nz, ((macGrad h u).u x * (macGrad h v).u x +
        (macGrad h u).v x * (macGrad h v).v x + (macGrad h u).w x * (macGrad h v).w x)) := by
  have hibp := sum_macDiv_mul h (macGrad h v) u
  rw [macDiv_macGrad] at hibp
  calc ∑ x : Grid3D Nx Ny Nz, u x * macScalarLaplacian h v x
      = ∑ x : Grid3D Nx Ny Nz, macLaplacian h v x * u x :=
          Finset.sum_congr rfl fun x _ ↦ mul_comm _ _
    _ = _ := by
          rw [hibp, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          congr 1; exact Finset.sum_congr rfl fun x _ ↦ by ring

/-- Discrete summation-by-parts symmetry of `macScalarLaplacian` on `Grid3D Nx Ny Nz`. -/
theorem sum_mul_macScalarLaplacian_symm {Nx Ny Nz : ℕ} [NeZero Nx] [NeZero Ny] [NeZero Nz]
    (h : ℝ) (u v : Grid3D Nx Ny Nz → ℝ) :
    ∑ x : Grid3D Nx Ny Nz, u x * macScalarLaplacian h v x =
      ∑ x : Grid3D Nx Ny Nz, v x * macScalarLaplacian h u x := by
  rw [sum_mul_macScalarLaplacian_eq, sum_mul_macScalarLaplacian_eq]
  congr 1; exact Finset.sum_congr rfl fun x _ ↦ by ring

/-- Discrete negativity (nonpositivity) of `macScalarLaplacian` on `Grid3D Nx Ny Nz`. -/
theorem sum_mul_macScalarLaplacian_nonpos {Nx Ny Nz : ℕ} [NeZero Nx] [NeZero Ny] [NeZero Nz]
    (h : ℝ) (u : Grid3D Nx Ny Nz → ℝ) :
    ∑ x : Grid3D Nx Ny Nz, u x * macScalarLaplacian h u x ≤ 0 := by
  rw [sum_mul_macScalarLaplacian_eq, neg_nonpos]
  exact Finset.sum_nonneg fun x _ ↦
    add_nonneg (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) (mul_self_nonneg _)

/-- Discrete `L²` symmetry of `macHelmholtz` on a periodic 3D MAC grid. -/
theorem sum_mul_macHelmholtz_symm {Nx Ny Nz : ℕ} [NeZero Nx] [NeZero Ny] [NeZero Nz]
    (k ρ μ h : ℝ) (V U : MACVelocity Nx Ny Nz) :
    ∑ x : Grid3D Nx Ny Nz,
      (V.u x * (macHelmholtz k ρ μ h U).u x + V.v x * (macHelmholtz k ρ μ h U).v x +
        V.w x * (macHelmholtz k ρ μ h U).w x) =
      ∑ x : Grid3D Nx Ny Nz,
        (U.u x * (macHelmholtz k ρ μ h V).u x + U.v x * (macHelmholtz k ρ μ h V).v x +
          U.w x * (macHelmholtz k ρ μ h V).w x) := by
  have hcomp : ∀ f g : Grid3D Nx Ny Nz → ℝ,
      ∑ x : Grid3D Nx Ny Nz, f x * (g x - (k * μ / ρ) * macScalarLaplacian h g x) =
        ∑ x : Grid3D Nx Ny Nz, g x * (f x - (k * μ / ρ) * macScalarLaplacian h f x) := fun f g ↦ by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← mul_assoc, mul_comm _ (k * μ / ρ), mul_assoc,
      ← Finset.mul_sum, sum_mul_macScalarLaplacian_symm h f g]
    congr 1; exact Finset.sum_congr rfl fun x _ ↦ mul_comm _ _
  simp_rw [macHelmholtz_u_apply, macHelmholtz_v_apply, macHelmholtz_w_apply,
    Finset.sum_add_distrib, hcomp V.u U.u, hcomp V.v U.v, hcomp V.w U.w]

/-- Discrete `L²` coercivity of `macHelmholtz` for `0 ≤ k`, `0 < ρ`, and `0 ≤ μ`. -/
theorem sum_sq_le_sum_mul_macHelmholtz {Nx Ny Nz : ℕ} [NeZero Nx] [NeZero Ny] [NeZero Nz]
    {k ρ μ : ℝ} (hk : 0 ≤ k) (hρ : 0 < ρ) (hμ : 0 ≤ μ) (h : ℝ) (U : MACVelocity Nx Ny Nz) :
    ∑ x : Grid3D Nx Ny Nz, (U.u x ^ 2 + U.v x ^ 2 + U.w x ^ 2) ≤
      ∑ x : Grid3D Nx Ny Nz, (U.u x * (macHelmholtz k ρ μ h U).u x +
        U.v x * (macHelmholtz k ρ μ h U).v x + U.w x * (macHelmholtz k ρ μ h U).w x) := by
  have hc : 0 ≤ k * μ / ρ := div_nonneg (mul_nonneg hk hμ) hρ.le
  have hcomp : ∀ f : Grid3D Nx Ny Nz → ℝ, ∑ x : Grid3D Nx Ny Nz, f x ^ 2 ≤
      ∑ x : Grid3D Nx Ny Nz, f x * (f x - (k * μ / ρ) * macScalarLaplacian h f x) := fun f ↦ by
    have hexp : ∑ x : Grid3D Nx Ny Nz, f x * (f x - (k * μ / ρ) * macScalarLaplacian h f x) =
        ∑ x : Grid3D Nx Ny Nz, f x ^ 2 -
          (k * μ / ρ) * ∑ x : Grid3D Nx Ny Nz, f x * macScalarLaplacian h f x := by
      simp_rw [mul_sub, ← sq, Finset.sum_sub_distrib, ← mul_assoc, mul_comm _ (k * μ / ρ),
        mul_assoc, ← Finset.mul_sum]
    rw [hexp, le_sub_iff_add_le]
    linarith [mul_nonpos_of_nonneg_of_nonpos hc (sum_mul_macScalarLaplacian_nonpos h f)]
  simp_rw [macHelmholtz_u_apply, macHelmholtz_v_apply, macHelmholtz_w_apply,
    Finset.sum_add_distrib]
  exact add_le_add (add_le_add (hcomp U.u) (hcomp U.v)) (hcomp U.w)

/-- Injectivity (uniqueness of discrete Helmholtz solutions) of `macHelmholtz`. -/
theorem injective_macHelmholtz {Nx Ny Nz : ℕ} [NeZero Nx] [NeZero Ny] [NeZero Nz]
    {k ρ μ : ℝ} (hk : 0 ≤ k) (hρ : 0 < ρ) (hμ : 0 ≤ μ) (h : ℝ) :
    Function.Injective (macHelmholtz (Nx := Nx) (Ny := Ny) (Nz := Nz) k ρ μ h) := by
  intro U V hUV
  have hcoerc := sum_sq_le_sum_mul_macHelmholtz hk hρ hμ h (U - V)
  rw [macHelmholtz_sub, hUV] at hcoerc
  simp only [macVelocity_sub_u, macVelocity_sub_v, macVelocity_sub_w, sub_self, mul_zero, add_zero,
    Finset.sum_const_zero] at hcoerc
  have hnn : ∀ y : Grid3D Nx Ny Nz,
      0 ≤ (U.u y - V.u y) ^ 2 + (U.v y - V.v y) ^ 2 + (U.w y - V.w y) ^ 2 :=
    fun y ↦ add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)
  have hzero : ∀ x : Grid3D Nx Ny Nz,
      (U.u x - V.u x) ^ 2 + (U.v x - V.v x) ^ 2 + (U.w x - V.w x) ^ 2 = 0 := fun x ↦
    (Finset.sum_eq_zero_iff_of_nonneg fun y _ ↦ hnn y).mp
      (le_antisymm hcoerc (Finset.sum_nonneg fun y _ ↦ hnn y)) x (Finset.mem_univ x)
  ext x <;> nlinarith [hzero x, sq_nonneg (U.u x - V.u x), sq_nonneg (U.v x - V.v x),
    sq_nonneg (U.w x - V.w x)]

/-- Exact commutation `∇_h (Δ_h q) = Δ_h (∇_h q)` on the periodic 3D MAC grid. -/
theorem macGrad_macScalarLaplacian_eq {Nx Ny Nz : ℕ} (h : ℝ) (q : Grid3D Nx Ny Nz → ℝ) :
    macGrad h (macScalarLaplacian h q) = macVecLaplacian h (macGrad h q) := by
  ext ⟨i, j, k⟩ <;>
    simp only [macGrad_u_apply, macGrad_v_apply, macGrad_w_apply, macVecLaplacian_u_apply,
      macVecLaplacian_v_apply, macVecLaplacian_w_apply, macLaplacian_apply, sub_add_cancel,
      add_sub_cancel_right] <;> ring

/-- Projection Method II (PmII) velocity update `u^{n+1} = u* - k ∇_h q`. -/
noncomputable def pmIIVelocityUpdate {Nx Ny Nz : ℕ} (k h : ℝ) (u_star : MACVelocity Nx Ny Nz)
    (q : Grid3D Nx Ny Nz → ℝ) : MACVelocity Nx Ny Nz := u_star - k • macGrad h q

/-- Definitional expansion of `pmIIVelocityUpdate`. -/
theorem pmIIVelocityUpdate_def {Nx Ny Nz : ℕ} (k h : ℝ) (u_star : MACVelocity Nx Ny Nz)
    (q : Grid3D Nx Ny Nz → ℝ) : pmIIVelocityUpdate k h u_star q = u_star - k • macGrad h q := by rfl
@[simp, grind =] theorem pmIIVelocityUpdate_u_apply {Nx Ny Nz : ℕ} (k h : ℝ)
    (u_star : MACVelocity Nx Ny Nz) (q : Grid3D Nx Ny Nz → ℝ) (x : Grid3D Nx Ny Nz) :
    (pmIIVelocityUpdate k h u_star q).u x = u_star.u x - k * (macGrad h q).u x := by rfl
@[simp, grind =] theorem pmIIVelocityUpdate_v_apply {Nx Ny Nz : ℕ} (k h : ℝ)
    (u_star : MACVelocity Nx Ny Nz) (q : Grid3D Nx Ny Nz → ℝ) (x : Grid3D Nx Ny Nz) :
    (pmIIVelocityUpdate k h u_star q).v x = u_star.v x - k * (macGrad h q).v x := by rfl
@[simp, grind =] theorem pmIIVelocityUpdate_w_apply {Nx Ny Nz : ℕ} (k h : ℝ)
    (u_star : MACVelocity Nx Ny Nz) (q : Grid3D Nx Ny Nz → ℝ) (x : Grid3D Nx Ny Nz) :
    (pmIIVelocityUpdate k h u_star q).w x = u_star.w x - k * (macGrad h q).w x := by rfl

/-- Projection Method II (PmII) pressure update `p^{n+1} = p^n + ρ q - (k μ) Δ_h q`. -/
noncomputable def pmIIPressureUpdate {Nx Ny Nz : ℕ} (ρ k μ h : ℝ)
    (p q : Grid3D Nx Ny Nz → ℝ) : Grid3D Nx Ny Nz → ℝ := p + ρ • q - (k * μ) • macLaplacian h q

/-- Definitional expansion of `pmIIPressureUpdate`. -/
theorem pmIIPressureUpdate_def {Nx Ny Nz : ℕ} (ρ k μ h : ℝ) (p q : Grid3D Nx Ny Nz → ℝ) :
    pmIIPressureUpdate ρ k μ h p q = p + ρ • q - (k * μ) • macLaplacian h q := by rfl
@[simp, grind =] theorem pmIIPressureUpdate_apply {Nx Ny Nz : ℕ} (ρ k μ h : ℝ)
    (p q : Grid3D Nx Ny Nz → ℝ) (x : Grid3D Nx Ny Nz) :
    pmIIPressureUpdate ρ k μ h p q x = p x + ρ * q x - (k * μ) * macLaplacian h q x := by rfl

/-- Exact discrete incompressibility of PmII when `k Δ_h q = ∇_h · u*`. -/
theorem macDiv_pmIIVelocityUpdate_eq_zero {Nx Ny Nz : ℕ} (k h : ℝ)
    (u_star : MACVelocity Nx Ny Nz) (q : Grid3D Nx Ny Nz → ℝ)
    (hpoisson : ∀ x : Grid3D Nx Ny Nz, k * macLaplacian h q x = macDiv h u_star x)
    (x : Grid3D Nx Ny Nz) : macDiv h (pmIIVelocityUpdate k h u_star q) x = 0 := by
  rw [pmIIVelocityUpdate_def, macDiv_sub, macDiv_smul, macDiv_macGrad, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul, hpoisson x, sub_self]

private lemma macHelmholtz_sub_smul_macGrad {Nx Ny Nz : ℕ} (k ρ μ h : ℝ)
    (uStar : MACVelocity Nx Ny Nz) (q : Grid3D Nx Ny Nz → ℝ) :
    macHelmholtz k ρ μ h (pmIIVelocityUpdate k h uStar q) =
      macHelmholtz k ρ μ h uStar -
        k • macGrad h q + (k ^ 2 * μ / ρ) • macGrad h (macScalarLaplacian h q) := by
  rw [pmIIVelocityUpdate_def, macHelmholtz_sub, macHelmholtz_smul, macHelmholtz_def]
  simp_rw [← macGrad_macScalarLaplacian_eq]
  ext x <;>
    simp only [macVelocity_add_u, macVelocity_add_v, macVelocity_add_w, macVelocity_sub_u,
      macVelocity_sub_v, macVelocity_sub_w, macVelocity_smul_u, macVelocity_smul_v,
      macVelocity_smul_w] <;> ring

/-- **Brown–Cortez–Minion PmII momentum-pressure consistency** (repaired
`\eqref{eq:disc-momentum}`): eliminating `uStar` via `pmIIVelocityUpdate k h uStar qNext` replaces
`pPrev` by `pmIIPressureUpdate ρ k μ h pPrev qNext` (`p^n + (ρ I - k μ Δ_h) q^{n+1}`). -/
theorem macHelmholtz_pmIIVelocityUpdate_eq {Nx Ny Nz : ℕ} {k ρ μ h : ℝ} (hρ : ρ ≠ 0)
    (uStar uPrev fNext : MACVelocity Nx Ny Nz) (pPrev qNext : Grid3D Nx Ny Nz → ℝ)
    (hmom : macHelmholtz k ρ μ h uStar = macMomentumRHS k ρ h uPrev fNext pPrev) :
    macHelmholtz k ρ μ h (pmIIVelocityUpdate k h uStar qNext) =
      macMomentumRHS k ρ h uPrev fNext (pmIIPressureUpdate ρ k μ h pPrev qNext) := by
  rw [macHelmholtz_sub_smul_macGrad, hmom]
  ext x <;>
    simp only [macVelocity_add_u, macVelocity_add_v, macVelocity_add_w, macVelocity_sub_u,
      macVelocity_sub_v, macVelocity_sub_w, macVelocity_smul_u, macVelocity_smul_v,
      macVelocity_smul_w, macMomentumRHS_u_apply, macMomentumRHS_v_apply, macMomentumRHS_w_apply,
      pmIIPressureUpdate_def, macGrad_u_apply, macGrad_v_apply, macGrad_w_apply,
      macLaplacian_apply, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;>
    field_simp <;> ring

/-- **Counterexample for printed `\eqref{eq:disc-momentum}` (`fluid-discretization.tex:45`)**:
on a `2 × 2 × 2` periodic MAC grid (`k = ρ = h = 1`, `μ = 0`, `uPrev = 0`, `pPrev = 0`,
`q = 1_{(0,0,0)}`, `uStar = macGrad 1 q`, `fNext = -uStar`), `uStar` solves the printed momentum
stage, `q` solves the PmII Poisson equation `1 * Δ_h q = ∇_h · uStar`, and
`uNext = pmIIVelocityUpdate 1 1 uStar q` is discretely divergence-free, yet eliminating `uStar`
fails the PmII momentum-pressure consistency identity with `pmIIPressureUpdate 1 1 0 1 0 q`. -/
theorem macMomentumRHSPrinted_pmII_ne :
    let q : Grid3D 2 2 2 → ℝ := fun x ↦ if x = (0, 0, 0) then 1 else 0
    let uStar : MACVelocity 2 2 2 := macGrad 1 q
    let fNext : MACVelocity 2 2 2 := -uStar
    macHelmholtz (Nx := 2) (Ny := 2) (Nz := 2) 1 1 0 1 uStar =
        macMomentumRHSPrinted 1 1 1 0 fNext 0 ∧
      (∀ x : Grid3D 2 2 2, 1 * macLaplacian 1 q x = macDiv 1 uStar x) ∧
      (∀ x : Grid3D 2 2 2, macDiv 1 (pmIIVelocityUpdate 1 1 uStar q) x = 0) ∧
      macHelmholtz (Nx := 2) (Ny := 2) (Nz := 2) 1 1 0 1 (pmIIVelocityUpdate 1 1 uStar q) ≠
        macMomentumRHSPrinted 1 1 1 0 fNext (pmIIPressureUpdate 1 1 0 1 0 q) := by
  intro q uStar fNext
  have hpois : ∀ x : Grid3D 2 2 2, 1 * macLaplacian 1 q x = macDiv 1 uStar x := fun x ↦ by
    rw [one_mul, macDiv_macGrad]
  refine ⟨?_, hpois, fun x ↦ macDiv_pmIIVelocityUpdate_eq_zero 1 1 uStar q hpois x, ?_⟩
  · ext ⟨i, j, k⟩ <;> simp [uStar, fNext]
  · intro hEq
    have h0 := congrArg (fun U : MACVelocity 2 2 2 ↦ U.u (0, 0, 0)) hEq
    have hne : ((0 - 1 : ZMod 2), (0 : ZMod 2), (0 : ZMod 2)) ≠ (0, 0, 0) := by decide
    simp only [pmIIVelocityUpdate_u_apply, pmIIPressureUpdate_def, macHelmholtz_u_apply,
      macMomentumRHSPrinted_u_apply, macGrad_u_apply, macVelocity_neg_u, macVelocity_zero_u,
      Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, uStar, fNext, q,
      hne, ↓reduceIte] at h0
    simp only [macAdvection_u_apply, macVelocity_zero_u] at h0
    norm_num at h0

/-- Periodic solvability condition `∑ x, ∇_h · u*(x) = 0`. -/
theorem sum_macDiv_eq_zero {Nx Ny Nz : ℕ} [NeZero Nx] [NeZero Ny] [NeZero Nz]
    (h : ℝ) (u_star : MACVelocity Nx Ny Nz) : ∑ x : Grid3D Nx Ny Nz, macDiv h u_star x = 0 := by
  have h1 := sum_macDiv_mul h u_star (fun _ ↦ 1)
  simp only [mul_one, macGrad_u_apply, macGrad_v_apply, macGrad_w_apply, sub_self, zero_div,
    mul_zero, Finset.sum_const_zero, add_zero, neg_zero] at h1
  exact h1

/-- Conservation of the 7-point periodic discrete Laplacian: `∑ x, Δ_h q(x) = 0`. -/
theorem sum_macLaplacian_eq_zero {Nx Ny Nz : ℕ} [NeZero Nx] [NeZero Ny] [NeZero Nz]
    (h : ℝ) (q : Grid3D Nx Ny Nz → ℝ) : ∑ x : Grid3D Nx Ny Nz, macLaplacian h q x = 0 := by
  rw [← macDiv_macGrad]; exact sum_macDiv_eq_zero h (macGrad h q)

/-- Discrete Helmholtz–Hodge orthogonality of `pmIIVelocityUpdate` against discrete gradients. -/
theorem sum_pmIIVelocityUpdate_mul_macGrad_eq_zero {Nx Ny Nz : ℕ} [NeZero Nx] [NeZero Ny]
    [NeZero Nz] (k h : ℝ) (u_star : MACVelocity Nx Ny Nz) (q r : Grid3D Nx Ny Nz → ℝ)
    (hpoisson : ∀ x : Grid3D Nx Ny Nz, k * macLaplacian h q x = macDiv h u_star x) :
    ∑ x : Grid3D Nx Ny Nz, ((pmIIVelocityUpdate k h u_star q).u x * (macGrad h r).u x +
      (pmIIVelocityUpdate k h u_star q).v x * (macGrad h r).v x +
      (pmIIVelocityUpdate k h u_star q).w x * (macGrad h r).w x) = 0 := by
  have hibp := sum_macDiv_mul h (pmIIVelocityUpdate k h u_star q) r
  simp_rw [macDiv_pmIIVelocityUpdate_eq_zero k h u_star q hpoisson, zero_mul,
    Finset.sum_const_zero, zero_eq_neg, ← Finset.sum_add_distrib] at hibp
  exact hibp

end ProjectionMethodII

/-! ### 3. Concrete Non-Vacuity Witness -/

section Witnesses

/-- Concrete Projection Method II witness on a `2 × 2 × 2` periodic MAC grid. -/
theorem macDiv_pmII_witness (h : ℝ) (φ : Grid3D 2 2 2 → ℝ) (x : Grid3D 2 2 2) :
    macDiv h (pmIIVelocityUpdate 1 h (macGrad h φ) φ) x = 0 :=
  macDiv_pmIIVelocityUpdate_eq_zero 1 h (macGrad h φ) φ
    (fun y ↦ by rw [one_mul, macDiv_macGrad]) x

end Witnesses

end Papers.arxiv_2108_09396
