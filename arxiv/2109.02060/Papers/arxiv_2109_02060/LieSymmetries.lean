module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Andronikos Paliathanasis, "Periodic solutions from Lie symmetries for the generalized Chen-Lee-Liu
equation", arXiv:2109.02060 (v1), https://arxiv.org/abs/2109.02060. Original paper copyright (c)
2021 Andronikos Paliathanasis, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import PaperLib.Algebra.Lie.LowDimSolvable
public import PaperLib.Algebra.Lie.OptimalSubalgebra
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lie Symmetry Algebra, Adjoint Representation, and Optimal System for the gCLL Equation

Formalizes the 3-dimensional Lie symmetry algebra of the generalized Chen-Lee-Liu (gCLL) Madelung
system, its faithful representation by vector fields on `ℝ⁴`, its classification as `A_{3,5}^{1/2}`
(with disproof of `A_{3,2}` isomorphism), the Table 2 inner automorphisms, and the exact
5-element one-dimensional Ovsiannikov optimal system.

## Main declarations

- `SymmetryAlgebra`: 3-dimensional real Lie algebra spanned by `X1`, `X2`, `X3`.
- `SymmetryAlgebra.basis`, `SymmetryAlgebra.finrank_symmetryAlgebra`: canonical basis and
  dimension `3`.
- `SymmetryAlgebra.toVecField`, `SymmetryAlgebra.hasFDerivAt_toVecField`,
  `SymmetryAlgebra.fderiv_vecFieldBracket_toVecField`: vector-field realization on `ℝ⁴` matching
  the Lie bracket.
- `SymmetryAlgebra.table1_skew_symmetry_discrepancy`: refutation of Table 1.
- `SymmetryAlgebra.mem_derivedSeries_one_iff`, `SymmetryAlgebra.derivedSeries_two_eq_bot`,
  `SymmetryAlgebra.instIsSolvable`, `SymmetryAlgebra.not_isNilpotent`,
  `SymmetryAlgebra.center_eq_bot`: structural invariants.
- `SymmetryAlgebra.e1`, `SymmetryAlgebra.e2`, `SymmetryAlgebra.e3`, `SymmetryAlgebra.lie_e1_e2`,
  `SymmetryAlgebra.lie_e1_e3`, `SymmetryAlgebra.lie_e2_e3`: Mubarakzyanov `A_{3,5}^{1/2}`
  eigenbasis for `δ ≠ 0`.
- `SymmetryAlgebra.isEmpty_lieEquiv_jordanSolvable3`: non-isomorphism with `A_{3,2}`.
- `SymmetryAlgebra.adExp1`, `SymmetryAlgebra.adExp2`, `SymmetryAlgebra.adExp3`,
  `SymmetryAlgebra.hasDerivAt_adExp1_c1`, `SymmetryAlgebra.hasDerivAt_adExp2_c2`,
  `SymmetryAlgebra.hasDerivAt_adExp3_c1`, `SymmetryAlgebra.hasDerivAt_adExp3_c2`,
  `SymmetryAlgebra.innerAutSubgroup`, `SymmetryAlgebra.isAutSubgroup_innerAutSubgroup`: Table 2
  adjoint flows and inner group.
- `SymmetryAlgebra.optimalOneDimSystem`, `SymmetryAlgebra.isOptimalOneDimSystem_symmetryAlgebra`,
  `SymmetryAlgebra.isOptimalSubalgebraSystem_symmetryAlgebra`: exact 5-element optimal system for
  `δ ≠ 0`.
- `SymmetryAlgebra.paperOptimalFamily`, `SymmetryAlgebra.paperOptimalFamily_exhaustive`,
  `SymmetryAlgebra.paperOptimalFamily_not_optimal`: exhaustiveness and redundancy of the paper's
  4-family list.

## Source correspondence

Corresponds to `draftCCL.tex` (`arXiv:2109.02060v1`):
- Section 2: `SymmetryAlgebra`, `X1`, `X2`, `X3`, `toVecField`,
  `fderiv_vecFieldBracket_toVecField`.
- Table 1: `lie_X1_X2`, `lie_X1_X3`, `lie_X2_X3`, `lie_X3_X1`, `lie_X3_X2`,
  `table1_skew_symmetry_discrepancy`.
- Section 2 (`A_{3,2}` vs `A_{3,5}^{1/2}`): `e1`, `e2`, `e3`, `lie_e1_e2`, `lie_e1_e3`,
  `lie_e2_e3`, `isEmpty_lieEquiv_jordanSolvable3`.
- Table 2, Appendix B (`\label{ap2}`, `\eqref{sw.07}`): `adExp1`, `adExp2`,
  `adExp3`, `adExp1_X3`, `adExp2_X3`, `adExp3_X1`, `adExp3_X2`, `innerAutSubgroup`,
  `isAutSubgroup_innerAutSubgroup`.
- Section 2 & Appendix B (`\label{ap2}`, `\eqref{sw.04}`–`\eqref{sw.06}`):
  `optimalOneDimSystem`, `isOptimalOneDimSystem_symmetryAlgebra`,
  `isOptimalSubalgebraSystem_symmetryAlgebra`, `paperOptimalFamily`,
  `paperOptimalFamily_exhaustive`, `paperOptimalFamily_not_optimal`.

## Formalization Notes

Four statement discrepancies in `arXiv:2109.02060v1` are documented and witnessed here:
1. Table 1 omits `δ` and prints `[X_2, X_3] = X_2` and `[X_3, X_2] = -2 X_2`
   (`table1_skew_symmetry_discrepancy`).
2. Section 2 identifies the algebra as `A_{3,2}`; it is `A_{3,5}^{1/2}` and is not isomorphic to
   `A_{3,2}` for any `δ ≠ 0` (`isEmpty_lieEquiv_jordanSolvable3`).
3. Table 2 uses `+⁅X_i, ·⁆`, opposite in sign to Eq. `sw.07`
   (`hasDerivAt_adExp1_c1`, `hasDerivAt_adExp2_c2`, `hasDerivAt_adExp3_c1`,
   `hasDerivAt_adExp3_c2`).
4. Section 2 lists `{X_1}, {X_2}, {X_1 + α X_2}, {X_3}`; while exhaustive, `{X_1 + α X_2}`
   collapses into 3 orbits (`paperOptimalFamily_exhaustive`, `paperOptimalFamily_not_optimal`,
   `isOptimalOneDimSystem_symmetryAlgebra`).
-/

namespace Papers.arxiv_2109_02060

@[expose] public section

/-! ### Section 1: The 3-dimensional Lie symmetry algebra -/

/-- **The 3-dimensional Lie symmetry algebra** of the gCLL Madelung system with parameter
`δ : ℝ`, spanned by `X1 = ∂_t`, `X2 = ∂_x`, and
`X3 = 2 δ t ∂_t + (δ x - t) ∂_x - δ ρ ∂_ρ - (1 + δ u) ∂_u`. -/
@[ext]
structure SymmetryAlgebra (δ : ℝ) where
  /-- Coordinate along `X1 = ∂_t`. -/
  c1 : ℝ
  /-- Coordinate along `X2 = ∂_x`. -/
  c2 : ℝ
  /-- Coordinate along the scaling-Galilean generator `X3`. -/
  c3 : ℝ

namespace SymmetryAlgebra

section ModuleAndLie

variable {δ : ℝ}

/-- Componentwise scalar multiplication on `SymmetryAlgebra δ`. -/
instance {S : Type*} [SMul S ℝ] : SMul S (SymmetryAlgebra δ) :=
  ⟨fun s x ↦ ⟨s • x.c1, s • x.c2, s • x.c3⟩⟩
@[simp, grind =] theorem smul_c1 {S : Type*} [SMul S ℝ] (s : S) (x : SymmetryAlgebra δ) :
    (s • x).c1 = s • x.c1 := rfl
@[simp, grind =] theorem smul_c2 {S : Type*} [SMul S ℝ] (s : S) (x : SymmetryAlgebra δ) :
    (s • x).c2 = s • x.c2 := rfl
@[simp, grind =] theorem smul_c3 {S : Type*} [SMul S ℝ] (s : S) (x : SymmetryAlgebra δ) :
    (s • x).c3 = s • x.c3 := rfl
/-- Zero element of `SymmetryAlgebra δ`. -/
instance : Zero (SymmetryAlgebra δ) := ⟨⟨0, 0, 0⟩⟩
/-- Componentwise addition on `SymmetryAlgebra δ`. -/
instance : Add (SymmetryAlgebra δ) := ⟨fun x y ↦ ⟨x.c1 + y.c1, x.c2 + y.c2, x.c3 + y.c3⟩⟩
/-- Componentwise negation on `SymmetryAlgebra δ`. -/
instance : Neg (SymmetryAlgebra δ) := ⟨fun x ↦ ⟨-x.c1, -x.c2, -x.c3⟩⟩
/-- Componentwise subtraction on `SymmetryAlgebra δ`. -/
instance : Sub (SymmetryAlgebra δ) := ⟨fun x y ↦ ⟨x.c1 - y.c1, x.c2 - y.c2, x.c3 - y.c3⟩⟩
@[simp, grind =] theorem zero_c1 : (0 : SymmetryAlgebra δ).c1 = 0 := rfl
@[simp, grind =] theorem zero_c2 : (0 : SymmetryAlgebra δ).c2 = 0 := rfl
@[simp, grind =] theorem zero_c3 : (0 : SymmetryAlgebra δ).c3 = 0 := rfl
@[simp, grind =] theorem add_c1 (x y : SymmetryAlgebra δ) : (x + y).c1 = x.c1 + y.c1 := rfl
@[simp, grind =] theorem add_c2 (x y : SymmetryAlgebra δ) : (x + y).c2 = x.c2 + y.c2 := rfl
@[simp, grind =] theorem add_c3 (x y : SymmetryAlgebra δ) : (x + y).c3 = x.c3 + y.c3 := rfl
@[simp, grind =] theorem neg_c1 (x : SymmetryAlgebra δ) : (-x).c1 = -x.c1 := rfl
@[simp, grind =] theorem neg_c2 (x : SymmetryAlgebra δ) : (-x).c2 = -x.c2 := rfl
@[simp, grind =] theorem neg_c3 (x : SymmetryAlgebra δ) : (-x).c3 = -x.c3 := rfl
@[simp, grind =] theorem sub_c1 (x y : SymmetryAlgebra δ) : (x - y).c1 = x.c1 - y.c1 := rfl
@[simp, grind =] theorem sub_c2 (x y : SymmetryAlgebra δ) : (x - y).c2 = x.c2 - y.c2 := rfl
@[simp, grind =] theorem sub_c3 (x y : SymmetryAlgebra δ) : (x - y).c3 = x.c3 - y.c3 := rfl

/-- Componentwise additive commutative group structure on `SymmetryAlgebra δ`. -/
instance : AddCommGroup (SymmetryAlgebra δ) where
  add_assoc _ _ _ := by ext <;> exact add_assoc _ _ _
  zero_add _ := by ext <;> exact zero_add _
  add_zero _ := by ext <;> exact add_zero _
  nsmul := nsmulRec; zsmul := zsmulRec
  neg_add_cancel _ := by ext <;> exact neg_add_cancel _
  add_comm _ _ := by ext <;> exact add_comm _ _
  sub_eq_add_neg _ _ := by ext <;> exact sub_eq_add_neg _ _

/-- Componentwise `ℝ`-module structure on `SymmetryAlgebra δ`. -/
instance : Module ℝ (SymmetryAlgebra δ) where
  one_smul _ := by ext <;> simp
  mul_smul _ _ _ := by ext <;> exact mul_assoc _ _ _
  smul_zero _ := by ext <;> simp
  smul_add _ _ _ := by ext <;> exact mul_add _ _ _
  add_smul _ _ _ := by ext <;> exact add_mul _ _ _
  zero_smul _ := by ext <;> simp

/-- Exact Lie bracket on `SymmetryAlgebra δ`:
`⁅X1, X2⁆ = 0`, `⁅X1, X3⁆ = 2 δ X1 - X2`, and `⁅X2, X3⁆ = δ X2`. -/
instance : Bracket (SymmetryAlgebra δ) (SymmetryAlgebra δ) where
  bracket x y :=
    ⟨2 * δ * (x.c1 * y.c3 - x.c3 * y.c1),
      (x.c3 * y.c1 - x.c1 * y.c3) + δ * (x.c2 * y.c3 - x.c3 * y.c2), 0⟩
@[simp, grind =] theorem lie_c1 (x y : SymmetryAlgebra δ) :
    ⁅x, y⁆.c1 = 2 * δ * (x.c1 * y.c3 - x.c3 * y.c1) := rfl
@[simp, grind =] theorem lie_c2 (x y : SymmetryAlgebra δ) :
    ⁅x, y⁆.c2 = (x.c3 * y.c1 - x.c1 * y.c3) + δ * (x.c2 * y.c3 - x.c3 * y.c2) := rfl
@[simp, grind =] theorem lie_c3 (x y : SymmetryAlgebra δ) : ⁅x, y⁆.c3 = 0 := rfl

/-- Lie ring structure on `SymmetryAlgebra δ`. -/
instance : LieRing (SymmetryAlgebra δ) where
  add_lie _ _ _ := by ext <;> simp only [add_c1, add_c2, add_c3, lie_c1, lie_c2, lie_c3] <;> ring
  lie_add _ _ _ := by ext <;> simp only [add_c1, add_c2, add_c3, lie_c1, lie_c2, lie_c3] <;> ring
  lie_self _ := by ext <;> simp only [zero_c1, zero_c2, zero_c3, lie_c1, lie_c2, lie_c3] <;> ring
  leibniz_lie _ _ _ := by
    ext <;> simp only [add_c1, add_c2, add_c3, lie_c1, lie_c2, lie_c3] <;> ring
/-- `ℝ`-Lie algebra structure on `SymmetryAlgebra δ`. -/
instance : LieAlgebra ℝ (SymmetryAlgebra δ) where
  lie_smul _ _ _ := by
    ext <;> simp only [smul_c1, smul_c2, smul_c3, smul_eq_mul, lie_c1, lie_c2, lie_c3] <;> ring

variable (δ)

/-- First symmetry generator `X1 = ∂_t`. -/
def X1 : SymmetryAlgebra δ := ⟨1, 0, 0⟩
/-- Second symmetry generator `X2 = ∂_x`. -/
def X2 : SymmetryAlgebra δ := ⟨0, 1, 0⟩
/-- Third symmetry generator `X3 = 2 δ t ∂_t + (δ x - t) ∂_x - δ ρ ∂_ρ - (1 + δ u) ∂_u`. -/
def X3 : SymmetryAlgebra δ := ⟨0, 0, 1⟩
@[simp] theorem X1_c1 : (X1 δ).c1 = 1 := rfl
@[simp] theorem X1_c2 : (X1 δ).c2 = 0 := rfl
@[simp] theorem X1_c3 : (X1 δ).c3 = 0 := rfl
@[simp] theorem X2_c1 : (X2 δ).c1 = 0 := rfl
@[simp] theorem X2_c2 : (X2 δ).c2 = 1 := rfl
@[simp] theorem X2_c3 : (X2 δ).c3 = 0 := rfl
@[simp] theorem X3_c1 : (X3 δ).c1 = 0 := rfl
@[simp] theorem X3_c2 : (X3 δ).c2 = 0 := rfl
@[simp] theorem X3_c3 : (X3 δ).c3 = 1 := rfl
theorem X1_ne_zero : X1 δ ≠ 0 := fun h ↦ one_ne_zero (congrArg c1 h)
theorem X2_ne_zero : X2 δ ≠ 0 := fun h ↦ one_ne_zero (congrArg c2 h)
theorem X3_ne_zero : X3 δ ≠ 0 := fun h ↦ one_ne_zero (congrArg c3 h)

/-- Commutator `⁅X1, X2⁆ = 0`. -/
@[simp] theorem lie_X1_X2 : ⁅X1 δ, X2 δ⁆ = 0 := by ext <;> simp
/-- Commutator `⁅X2, X1⁆ = 0`. -/
@[simp] theorem lie_X2_X1 : ⁅X2 δ, X1 δ⁆ = 0 := by ext <;> simp
/-- Commutator `⁅X1, X3⁆ = 2 δ X1 - X2`. -/
@[simp] theorem lie_X1_X3 : ⁅X1 δ, X3 δ⁆ = (2 * δ) • X1 δ - X2 δ := by ext <;> simp
/-- Commutator `⁅X3, X1⁆ = -(2 δ) X1 + X2`. -/
@[simp] theorem lie_X3_X1 : ⁅X3 δ, X1 δ⁆ = -(2 * δ) • X1 δ + X2 δ := by ext <;> simp
/-- Commutator `⁅X2, X3⁆ = δ X2`. -/
@[simp] theorem lie_X2_X3 : ⁅X2 δ, X3 δ⁆ = δ • X2 δ := by ext <;> simp
/-- Commutator `⁅X3, X2⁆ = -δ X2`. -/
@[simp] theorem lie_X3_X2 : ⁅X3 δ, X2 δ⁆ = (-δ) • X2 δ := by ext <;> simp

/-- Coordinate `ℝ`-linear equivalence `SymmetryAlgebra δ ≃ₗ[ℝ] (Fin 3 → ℝ)`. -/
def toFunLinearEquiv : SymmetryAlgebra δ ≃ₗ[ℝ] (Fin 3 → ℝ) where
  toFun x := ![x.c1, x.c2, x.c3]; invFun v := ⟨v 0, v 1, v 2⟩
  left_inv _ := rfl; right_inv v := by ext i; fin_cases i <;> rfl
  map_add' _ _ := by ext i; fin_cases i <;> rfl
  map_smul' _ _ := by ext i; fin_cases i <;> rfl
@[simp, grind =] theorem toFunLinearEquiv_apply (x : SymmetryAlgebra δ) :
    toFunLinearEquiv δ x = ![x.c1, x.c2, x.c3] := rfl
@[simp, grind =] theorem toFunLinearEquiv_symm_apply (v : Fin 3 → ℝ) :
    (toFunLinearEquiv δ).symm v = ⟨v 0, v 1, v 2⟩ := rfl
/-- Canonical `ℝ`-basis `(X1, X2, X3)` of `SymmetryAlgebra δ`. -/
noncomputable def basis : Module.Basis (Fin 3) ℝ (SymmetryAlgebra δ) :=
  Module.Basis.ofEquivFun (toFunLinearEquiv δ)
@[simp] theorem basis_equivFun :
    (basis δ).equivFun = toFunLinearEquiv δ := Module.Basis.equivFun_ofEquivFun _
@[simp] theorem basis_zero : basis δ 0 = X1 δ := by rw [basis]; ext <;> simp
@[simp] theorem basis_one : basis δ 1 = X2 δ := by rw [basis]; ext <;> simp
@[simp] theorem basis_two : basis δ 2 = X3 δ := by rw [basis]; ext <;> simp
/-- `SymmetryAlgebra δ` is a free `ℝ`-module. -/
instance : Module.Free ℝ (SymmetryAlgebra δ) := Module.Free.of_equiv (toFunLinearEquiv δ).symm
/-- `SymmetryAlgebra δ` is a finite-dimensional `ℝ`-module. -/
instance : Module.Finite ℝ (SymmetryAlgebra δ) := Module.Finite.equiv (toFunLinearEquiv δ).symm
/-- `SymmetryAlgebra δ` is nontrivial. -/
instance : Nontrivial (SymmetryAlgebra δ) := (toFunLinearEquiv δ).symm.injective.nontrivial
/-- The Lie symmetry algebra `SymmetryAlgebra δ` has dimension `3` over `ℝ`. -/
@[simp] theorem finrank_symmetryAlgebra : Module.finrank ℝ (SymmetryAlgebra δ) = 3 := by
  rw [(toFunLinearEquiv δ).finrank_eq, Module.finrank_fin_fun]

/-- **Lie bracket skew-symmetry obstruction**: in any real Lie algebra, `⁅y, z⁆ = y` and
`⁅z, y⁆ = (-2 : ℝ) • y` force `y = 0`. -/
theorem table1_skew_symmetry_discrepancy {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    {y z : L} (h1 : ⁅y, z⁆ = y) (h2 : ⁅z, y⁆ = (-2 : ℝ) • y) : y = 0 := by
  have hskew : ⁅z, y⁆ = -⁅y, z⁆ := (lie_skew z y).symm
  rw [h1, h2] at hskew
  have hy : (-1 : ℝ) • y = 0 := by
    calc (-1 : ℝ) • y = (-2 : ℝ) • y + (1 : ℝ) • y := by rw [← add_smul]; norm_num
      _ = -y + y := by rw [hskew, one_smul]
      _ = 0 := neg_add_cancel y
  simpa using congrArg ((-1 : ℝ) • ·) hy

end ModuleAndLie

/-! ### Section 2: Vector-field realization on `ℝ⁴` -/

section VectorFields

/-- Realization of `v ∈ SymmetryAlgebra δ` as an affine vector field on `ℝ⁴` at `p = (t,x,ρ,u)`:
`ξ^t = c1 + 2 δ t c3`, `ξ^x = c2 + (δ x - t) c3`, `η^ρ = -δ ρ c3`, `η^u = -(1 + δ u) c3`. -/
def toVecField (δ : ℝ) (v : SymmetryAlgebra δ) (p : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![v.c1 + 2 * δ * p 0 * v.c3, v.c2 + (δ * p 1 - p 0) * v.c3,
    -(δ * p 2 * v.c3), -((1 + δ * p 3) * v.c3)]

/-- Constant Jacobian (Fréchet derivative) of `toVecField δ v` on `ℝ⁴`. -/
noncomputable def toVecFieldDeriv (δ : ℝ) (v : SymmetryAlgebra δ) :
    (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w ↦
        ![2 * δ * w 0 * v.c3, (δ * w 1 - w 0) * v.c3, -(δ * w 2 * v.c3), -(δ * w 3 * v.c3)]
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp <;> ring }

@[simp] theorem toVecFieldDeriv_apply (δ : ℝ) (v : SymmetryAlgebra δ) (w : Fin 4 → ℝ) :
    toVecFieldDeriv δ v w =
      ![2 * δ * w 0 * v.c3, (δ * w 1 - w 0) * v.c3, -(δ * w 2 * v.c3), -(δ * w 3 * v.c3)] := rfl

/-- Exact Fréchet derivative of `toVecField δ v` at every point `p : Fin 4 → ℝ`. -/
theorem hasFDerivAt_toVecField (δ : ℝ) (v : SymmetryAlgebra δ) (p : Fin 4 → ℝ) :
    HasFDerivAt (toVecField δ v) (toVecFieldDeriv δ v) p := by
  have hlin : toVecField δ v = fun q ↦ toVecField δ v 0 + toVecFieldDeriv δ v q := by
    funext q; ext i; fin_cases i <;> simp [toVecField, toVecFieldDeriv]; ring
  have h := (hasFDerivAt_const (toVecField δ v 0) p).add (toVecFieldDeriv δ v).hasFDerivAt
  rw [zero_add] at h; exact hlin.symm ▸ h

/-- **Exact vector-field commutator on `ℝ⁴`**: for all `x, y ∈ SymmetryAlgebra δ` and `p ∈ ℝ⁴`,
`(D Y)(p)[X(p)] - (D X)(p)[Y(p)]` equals `toVecField δ ⁅x, y⁆ p`. -/
theorem fderiv_vecFieldBracket_toVecField (δ : ℝ) (x y : SymmetryAlgebra δ) (p : Fin 4 → ℝ) :
    fderiv ℝ (toVecField δ y) p (toVecField δ x p) -
      fderiv ℝ (toVecField δ x) p (toVecField δ y p) = toVecField δ ⁅x, y⁆ p := by
  rw [(hasFDerivAt_toVecField δ y p).fderiv, (hasFDerivAt_toVecField δ x p).fderiv]
  ext i; fin_cases i <;> simp [toVecField, toVecFieldDeriv] <;> ring

end VectorFields

/-! ### Section 3: Derived series, solvability, non-nilpotency, and `A_{3,5}^{1/2}` vs `A_{3,2}` -/

section Classification

variable {δ : ℝ}

/-- Every element of the first derived ideal of `SymmetryAlgebra δ` has `c3 = 0`. -/
private lemma c3_eq_zero_of_mem_derivedSeries_one {x : SymmetryAlgebra δ}
    (hx : x ∈ LieAlgebra.derivedSeries ℝ (SymmetryAlgebra δ) 1) : x.c3 = 0 := by
  rw [← LieSubmodule.mem_toSubmodule, LieAlgebra.derivedSeries_def,
    LieAlgebra.derivedSeriesOfIdeal_succ, LieAlgebra.derivedSeriesOfIdeal_zero,
    LieSubmodule.lieIdeal_oper_eq_linear_span'] at hx
  refine Submodule.span_induction (p := fun y _ ↦ y.c3 = 0) ?_ rfl ?_ ?_ hx
  · rintro _ ⟨a, -, b, -, rfl⟩; rfl
  · rintro y z _ _ hy hz; simp [hy, hz]
  · rintro r y _ hy; simp [hy]

/-- Every element with `c3 = 0` is a linear combination of brackets with `X3`. -/
private lemma derived_ideal_decomp {δ : ℝ} (hδ : δ ≠ 0) {x : SymmetryAlgebra δ} (hc3 : x.c3 = 0) :
    x = (x.c1 / (2 * δ)) • ⁅X1 δ, X3 δ⁆ + ((x.c1 / (2 * δ) + x.c2) / δ) • ⁅X2 δ, X3 δ⁆ := by
  rw [lie_X1_X3, lie_X2_X3]
  ext <;> [ (simp [smul_eq_mul]; field_simp [hδ]);
            (simp [smul_eq_mul]; field_simp [hδ]; ring); simp [hc3] ]

/-- For `δ ≠ 0`, the first derived ideal `[L, L]` consists exactly of elements with `c3 = 0`. -/
theorem mem_derivedSeries_one_iff (hδ : δ ≠ 0) (x : SymmetryAlgebra δ) :
    x ∈ LieAlgebra.derivedSeries ℝ (SymmetryAlgebra δ) 1 ↔ x.c3 = 0 := by
  refine ⟨c3_eq_zero_of_mem_derivedSeries_one, fun hc3 ↦ ?_⟩
  rw [derived_ideal_decomp hδ hc3, LieAlgebra.derivedSeries_def,
    LieAlgebra.derivedSeriesOfIdeal_succ, LieAlgebra.derivedSeriesOfIdeal_zero]
  exact add_mem (Submodule.smul_mem _ _ (LieSubmodule.lie_mem_lie trivial trivial))
    (Submodule.smul_mem _ _ (LieSubmodule.lie_mem_lie trivial trivial))

variable (δ) in
/-- For every `δ : ℝ`, the second derived ideal `[[L, L], [L, L]]` vanishes. -/
theorem derivedSeries_two_eq_bot : LieAlgebra.derivedSeries ℝ (SymmetryAlgebra δ) 2 = ⊥ := by
  rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
    LieSubmodule.lie_eq_bot_iff]
  intro x hx y hy
  ext <;> simp [c3_eq_zero_of_mem_derivedSeries_one hx, c3_eq_zero_of_mem_derivedSeries_one hy]

/-- `SymmetryAlgebra δ` is solvable (of derived length at most `2`). -/
instance instIsSolvable (δ : ℝ) : LieAlgebra.IsSolvable (SymmetryAlgebra δ) :=
  LieAlgebra.IsSolvable.mk (R := ℝ) (derivedSeries_two_eq_bot δ)

/-- For `δ ≠ 0`, every positive term of the lower central series equals the first derived ideal. -/
theorem lowerCentralSeries_succ_eq_derivedSeries_one (hδ : δ ≠ 0) (n : ℕ) :
    LieModule.lowerCentralSeries ℝ (SymmetryAlgebra δ) (SymmetryAlgebra δ) (n + 1) =
      LieAlgebra.derivedSeries ℝ (SymmetryAlgebra δ) 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    apply le_antisymm
    · rw [LieModule.lowerCentralSeries_succ, ih]
      exact LieSubmodule.mono_lie_right ⊤ (le_top : LieAlgebra.derivedSeries ℝ _ 1 ≤ ⊤)
    · intro x hx
      have hX1 := (mem_derivedSeries_one_iff hδ (X1 δ)).mpr rfl
      have hX2 := (mem_derivedSeries_one_iff hδ (X2 δ)).mpr rfl
      have hdecomp : x = (x.c1 / (2 * δ)) • ⁅-(X3 δ), X1 δ⁆ +
          ((x.c1 / (2 * δ) + x.c2) / δ) • ⁅-(X3 δ), X2 δ⁆ := by
        simpa only [neg_lie, ← lie_skew (X3 δ), neg_neg] using
          derived_ideal_decomp hδ ((mem_derivedSeries_one_iff hδ x).mp hx)
      rw [hdecomp, LieModule.lowerCentralSeries_succ, ih]
      exact add_mem (Submodule.smul_mem _ _ (LieSubmodule.lie_mem_lie trivial hX1))
        (Submodule.smul_mem _ _ (LieSubmodule.lie_mem_lie trivial hX2))

/-- For `δ ≠ 0`, `SymmetryAlgebra δ` is not nilpotent. -/
theorem not_isNilpotent (hδ : δ ≠ 0) : ¬ LieRing.IsNilpotent (SymmetryAlgebra δ) := by
  intro h; obtain ⟨k, hk⟩ := (LieModule.isNilpotent_iff ℝ _ _).mp h
  have h1 := eq_bot_iff.mpr (hk ▸ LieModule.antitone_lowerCentralSeries ℝ _ _ (Nat.le_succ k))
  rw [lowerCentralSeries_succ_eq_derivedSeries_one hδ] at h1
  have hmem := (mem_derivedSeries_one_iff hδ (X2 δ)).mpr rfl
  rw [h1, LieSubmodule.mem_bot] at hmem; exact X2_ne_zero δ hmem

/-- For `δ ≠ 0`, the center of `SymmetryAlgebra δ` is trivial. -/
theorem center_eq_bot (hδ : δ ≠ 0) : LieAlgebra.center ℝ (SymmetryAlgebra δ) = ⊥ := by
  rw [eq_bot_iff]; intro x hx; rw [LieModule.mem_maxTrivSubmodule] at hx
  have hc3 : x.c3 = 0 := by
    have h := congrArg c2 (hx (X2 δ)); simp only [lie_c2, X2_c1, X2_c2, X2_c3, zero_c2] at h
    exact (mul_eq_zero.mp (by linarith : δ * x.c3 = 0)).resolve_left hδ
  have hc1 : x.c1 = 0 := by
    have h := congrArg c1 (hx (X3 δ)); simp only [lie_c1, X3_c1, X3_c3, zero_c1] at h
    exact (mul_eq_zero.mp (by linarith : δ * x.c1 = 0)).resolve_left hδ
  have hc2 : x.c2 = 0 := by
    have h := congrArg c2 (hx (X3 δ))
    simp only [lie_c2, X3_c1, X3_c2, X3_c3, hc1, hc3, zero_c2] at h
    exact (mul_eq_zero.mp (by linarith : δ * x.c2 = 0)).resolve_left hδ
  rw [LieSubmodule.mem_bot]; ext <;> simp [hc1, hc2, hc3]

variable (δ)

/-- First Mubarakzyanov `A_{3,5}^{1/2}` eigenbasis vector `e1 = X2` (eigenvalue `1` under `e3`). -/
def e1 : SymmetryAlgebra δ := X2 δ
/-- Second Mubarakzyanov `A_{3,5}^{1/2}` eigenbasis vector `e2 = δ X1 - X2` (eigenvalue `2`). -/
def e2 : SymmetryAlgebra δ := δ • X1 δ - X2 δ
/-- Third Mubarakzyanov `A_{3,5}^{1/2}` basis vector `e3 = δ⁻¹ X3`. -/
noncomputable def e3 : SymmetryAlgebra δ := δ⁻¹ • X3 δ

variable {δ}

/-- Eigenbasis commutator `⁅e1, e2⁆ = 0`. -/
@[simp] theorem lie_e1_e2 : ⁅e1 δ, e2 δ⁆ = 0 := by ext <;> simp [e1, e2]
/-- Eigenbasis commutator `⁅e1, e3⁆ = e1` for `δ ≠ 0`. -/
theorem lie_e1_e3 (hδ : δ ≠ 0) : ⁅e1 δ, e3 δ⁆ = e1 δ := by
  ext <;> [simp [e1, e3]; (simp [e1, e3]; field_simp [hδ]); simp [e1]]
/-- Eigenbasis commutator `⁅e2, e3⁆ = 2 e2` for `δ ≠ 0`. -/
theorem lie_e2_e3 (hδ : δ ≠ 0) : ⁅e2 δ, e3 δ⁆ = (2 : ℝ) • e2 δ := by
  ext <;> [ (simp [e2, e3]; field_simp [hδ]); (simp [e2, e3]; field_simp [hδ]; ring); simp [e2] ]

/-- **Disproof of `A_{3,2}` isomorphism**: for every `δ ≠ 0`, `SymmetryAlgebra δ` is not isomorphic
to `LieAlgebra.JordanSolvable3 ℝ` (`A_{3,2}`). -/
theorem isEmpty_lieEquiv_jordanSolvable3 (hδ : δ ≠ 0) :
    IsEmpty (SymmetryAlgebra δ ≃ₗ⁅ℝ⁆ LieAlgebra.JordanSolvable3 ℝ) := by
  refine ⟨fun φ ↦ ?_⟩
  let z : LieAlgebra.JordanSolvable3 ℝ := LieAlgebra.JordanSolvable3.e3 ℝ
  have hJ : ∀ w : LieAlgebra.JordanSolvable3 ℝ, w.c3 = 0 → ⁅z, ⁅z, w⁆ + w⁆ + (⁅z, w⁆ + w) = 0 :=
    fun w hw ↦ by ext <;> simp [z, LieAlgebra.JordanSolvable3.e3_def, hw]; ring
  have hmem_image : ∀ v : SymmetryAlgebra δ, v.c3 = 0 → (φ v).c3 = 0 := fun v hv ↦ by
    rw [derived_ideal_decomp hδ hv, map_add, map_smul, map_smul, φ.map_lie, φ.map_lie]; simp
  let x : SymmetryAlgebra δ := φ.symm z
  have hpull : ∀ v : SymmetryAlgebra δ, v.c3 = 0 → ⁅x, ⁅x, v⁆ + v⁆ + (⁅x, v⁆ + v) = 0 := by
    intro v hv; apply φ.injective; have hφx : φ x = z := φ.apply_symm_apply z
    change φ (⁅x, ⁅x, v⁆ + v⁆ + (⁅x, v⁆ + v)) = φ 0
    rw [map_add, φ.map_lie, map_add, φ.map_lie, map_zero, hφx]; exact hJ (φ v) (hmem_image v hv)
  have h1 : (-δ * x.c3 + 1) ^ 2 = 0 := by
    have h := congrArg c2 (hpull (e1 δ) rfl); simp only [e1, X2_c1, X2_c2, X2_c3, add_c1, add_c2,
      add_c3, lie_c1, lie_c2, lie_c3, zero_c2] at h; linarith
  have h2 : (-2 * δ * x.c3 + 1) ^ 2 = 0 := by
    have h := congrArg c1 (hpull (e2 δ) (by simp [e2]))
    simp only [e2, sub_c1, sub_c3, smul_c1, smul_c3, smul_eq_mul, X1_c1, X1_c3, X2_c1, X2_c3,
      add_c1, add_c3, lie_c1, lie_c3, zero_c1] at h
    exact (mul_eq_zero.mp (by linarith : δ * (-2 * δ * x.c3 + 1) ^ 2 = 0)).resolve_left hδ
  have h1' := sq_eq_zero_iff.mp h1; have h2' := sq_eq_zero_iff.mp h2; linarith

end Classification

/-! ### Section 4: Adjoint representation (Table 2) and inner automorphism subgroup -/

section AdjointRepresentation

/-- One-parameter inner automorphism `exp(ε ad X1)`: fixes `X1`, `X2`, and maps
`X3 ↦ (2 ε δ) X1 - ε X2 + X3`. -/
def adExp1 (δ ε : ℝ) : SymmetryAlgebra δ ≃ₗ⁅ℝ⁆ SymmetryAlgebra δ where
  toFun v := ⟨v.c1 + 2 * ε * δ * v.c3, v.c2 - ε * v.c3, v.c3⟩
  invFun v := ⟨v.c1 - 2 * ε * δ * v.c3, v.c2 + ε * v.c3, v.c3⟩
  left_inv v := by ext <;> simp
  right_inv v := by ext <;> simp
  map_add' u v := by
    ext <;>
      [ (change (u + v).c1 + 2 * ε * δ * (u + v).c3 = _ + _; simp only [add_c1, add_c3]; ring);
        (change (u + v).c2 - ε * (u + v).c3 = _ + _; simp only [add_c2, add_c3]; ring); rfl ]
  map_smul' r v := by
    ext <;> [ (simp only [smul_c1, smul_c3, smul_eq_mul, RingHom.id_apply]; ring);
              (simp only [smul_c2, smul_c3, smul_eq_mul, RingHom.id_apply]; ring); rfl ]
  map_lie' {u v} := by
    ext <;> [ (simp only [lie_c1, lie_c3]; ring); (simp only [lie_c2, lie_c3]; ring); rfl ]

/-- One-parameter inner automorphism `exp(ε ad X2)`: fixes `X1`, `X2`, and maps
`X3 ↦ (ε δ) X2 + X3`. -/
def adExp2 (δ ε : ℝ) : SymmetryAlgebra δ ≃ₗ⁅ℝ⁆ SymmetryAlgebra δ where
  toFun v := ⟨v.c1, v.c2 + ε * δ * v.c3, v.c3⟩
  invFun v := ⟨v.c1, v.c2 - ε * δ * v.c3, v.c3⟩
  left_inv v := by ext <;> simp
  right_inv v := by ext <;> simp
  map_add' u v := by ext <;> [rfl; (simp only [add_c2, add_c3]; ring); rfl]
  map_smul' r v := by
    ext <;> [rfl; (simp only [smul_c2, smul_c3, smul_eq_mul, RingHom.id_apply]; ring); rfl]
  map_lie' {u v} := by ext <;> [rfl; (simp only [lie_c2, lie_c3]; ring); rfl]

/-- Helper expressing `exp(-δ ε)` in terms of `exp(δ ε)` and `exp(±2 δ ε)` as squares. -/
private lemma exp_neg_pos_rel (δ ε : ℝ) :
    Real.exp (-δ * ε) * Real.exp (δ * ε) = 1 ∧
      Real.exp (-2 * δ * ε) = Real.exp (-δ * ε) * Real.exp (-δ * ε) ∧
      Real.exp (2 * δ * ε) = Real.exp (δ * ε) * Real.exp (δ * ε) := by
  refine ⟨by rw [← Real.exp_add]; ring_nf; exact Real.exp_zero, ?_, ?_⟩
  · rw [← Real.exp_add]; congr 1; ring
  · rw [← Real.exp_add]; congr 1; ring

/-- Helper for `adExp3` left/right inverse coordinates. -/
private lemma adExp3_inv_coords (δ ε : ℝ) (hδ : δ ≠ 0) (v : SymmetryAlgebra δ) :
    Real.exp (-2 * δ * ε) * (Real.exp (2 * δ * ε) * v.c1) = v.c1 ∧
      -(Real.exp (-δ * ε) * (Real.exp (-δ * ε) - 1) / δ) * (Real.exp (2 * δ * ε) * v.c1) +
        Real.exp (-δ * ε) * (-(Real.exp (δ * ε) * (Real.exp (δ * ε) - 1) / δ) * v.c1 +
          Real.exp (δ * ε) * v.c2) = v.c2 := by
  have ⟨hp, h2m, h2p⟩ := exp_neg_pos_rel δ ε
  have hinv : Real.exp (-δ * ε) = (Real.exp (δ * ε))⁻¹ := eq_inv_of_mul_eq_one_left (by linarith)
  have hpos : Real.exp (δ * ε) ≠ 0 := Real.exp_ne_zero _
  refine ⟨by simp only [h2m, h2p, hinv]; field_simp [hpos], ?_⟩
  simp only [h2p, hinv]; field_simp [hδ, hpos]; ring

/-- One-parameter inner automorphism `exp(ε ad X3)` for `δ ≠ 0`: maps
`X1 ↦ e^(-2 δ ε) X1 - (e^(-δ ε) (e^(-δ ε) - 1) / δ) X2`, `X2 ↦ e^(-δ ε) X2`, and fixes `X3`. -/
noncomputable def adExp3 (δ ε : ℝ) (hδ : δ ≠ 0) :
    SymmetryAlgebra δ ≃ₗ⁅ℝ⁆ SymmetryAlgebra δ where
  toFun v :=
    ⟨Real.exp (-2 * δ * ε) * v.c1,
      -(Real.exp (-δ * ε) * (Real.exp (-δ * ε) - 1) / δ) * v.c1 + Real.exp (-δ * ε) * v.c2, v.c3⟩
  invFun v :=
    ⟨Real.exp (2 * δ * ε) * v.c1,
      -(Real.exp (δ * ε) * (Real.exp (δ * ε) - 1) / δ) * v.c1 + Real.exp (δ * ε) * v.c2, v.c3⟩
  left_inv v := by
    have h := adExp3_inv_coords δ (-ε) hδ v
    ext <;> [ (simpa [show -2 * δ * -ε = 2 * δ * ε by ring,
                 show 2 * δ * -ε = -2 * δ * ε by ring] using h.1);
              (simpa [show -2 * δ * -ε = 2 * δ * ε by ring, show 2 * δ * -ε = -2 * δ * ε by ring,
                 show -δ * -ε = δ * ε by ring, show δ * -ε = -δ * ε by ring] using h.2); rfl ]
  right_inv v := by have h := adExp3_inv_coords δ ε hδ v; ext <;> [exact h.1; exact h.2; rfl]
  map_add' u v := by ext <;> [(simp only [add_c1]; ring); (simp only [add_c1, add_c2]; ring); rfl]
  map_smul' r v := by
    ext <;> [ (simp only [smul_c1, smul_eq_mul, RingHom.id_apply]; ring);
              (simp only [smul_c1, smul_c2, smul_eq_mul, RingHom.id_apply]; ring); rfl ]
  map_lie' {u v} := by
    have hsq := (exp_neg_pos_rel δ ε).2.1
    ext <;>
      [(simp only [lie_c1]; ring); (simp only [lie_c1, lie_c2, hsq]; field_simp [hδ]; ring); rfl]

@[simp] theorem adExp1_c1 (δ ε : ℝ) (v : SymmetryAlgebra δ) :
    (adExp1 δ ε v).c1 = v.c1 + 2 * ε * δ * v.c3 := rfl
@[simp] theorem adExp1_c2 (δ ε : ℝ) (v : SymmetryAlgebra δ) :
    (adExp1 δ ε v).c2 = v.c2 - ε * v.c3 := rfl
@[simp] theorem adExp1_c3 (δ ε : ℝ) (v : SymmetryAlgebra δ) : (adExp1 δ ε v).c3 = v.c3 := rfl
@[simp] theorem adExp2_c1 (δ ε : ℝ) (v : SymmetryAlgebra δ) : (adExp2 δ ε v).c1 = v.c1 := rfl
@[simp] theorem adExp2_c2 (δ ε : ℝ) (v : SymmetryAlgebra δ) :
    (adExp2 δ ε v).c2 = v.c2 + ε * δ * v.c3 := rfl
@[simp] theorem adExp2_c3 (δ ε : ℝ) (v : SymmetryAlgebra δ) : (adExp2 δ ε v).c3 = v.c3 := rfl
@[simp] theorem adExp3_c1 (δ ε : ℝ) (hδ : δ ≠ 0) (v : SymmetryAlgebra δ) :
    (adExp3 δ ε hδ v).c1 = Real.exp (-2 * δ * ε) * v.c1 := rfl
@[simp] theorem adExp3_c2 (δ ε : ℝ) (hδ : δ ≠ 0) (v : SymmetryAlgebra δ) :
    (adExp3 δ ε hδ v).c2 = -(Real.exp (-δ * ε) * (Real.exp (-δ * ε) - 1) / δ) * v.c1 +
      Real.exp (-δ * ε) * v.c2 := rfl
@[simp] theorem adExp3_c3 (δ ε : ℝ) (hδ : δ ≠ 0) (v : SymmetryAlgebra δ) :
    (adExp3 δ ε hδ v).c3 = v.c3 := rfl

/-- Action of `adExp1 δ ε` on `X1`: `adExp1 δ ε (X1 δ) = X1 δ`. -/
@[simp] theorem adExp1_X1 (δ ε : ℝ) : adExp1 δ ε (X1 δ) = X1 δ := by ext <;> simp
/-- Action of `adExp1 δ ε` on `X2`: `adExp1 δ ε (X2 δ) = X2 δ`. -/
@[simp] theorem adExp1_X2 (δ ε : ℝ) : adExp1 δ ε (X2 δ) = X2 δ := by ext <;> simp
/-- Action of `adExp1 δ ε` on `X3`: `adExp1 δ ε (X3 δ) = 2 ε δ X1 - ε X2 + X3`. -/
@[simp] theorem adExp1_X3 (δ ε : ℝ) :
    adExp1 δ ε (X3 δ) = (2 * ε * δ) • X1 δ - ε • X2 δ + X3 δ := by ext <;> simp
/-- Action of `adExp2 δ ε` on `X1`: `adExp2 δ ε (X1 δ) = X1 δ`. -/
@[simp] theorem adExp2_X1 (δ ε : ℝ) : adExp2 δ ε (X1 δ) = X1 δ := by ext <;> simp
/-- Action of `adExp2 δ ε` on `X2`: `adExp2 δ ε (X2 δ) = X2 δ`. -/
@[simp] theorem adExp2_X2 (δ ε : ℝ) : adExp2 δ ε (X2 δ) = X2 δ := by ext <;> simp
/-- Action of `adExp2 δ ε` on `X3`: `adExp2 δ ε (X3 δ) = ε δ X2 + X3`. -/
@[simp] theorem adExp2_X3 (δ ε : ℝ) :
    adExp2 δ ε (X3 δ) = (ε * δ) • X2 δ + X3 δ := by ext <;> simp
/-- Action of `adExp3 δ ε hδ` on `X1`:
`adExp3 δ ε hδ (X1 δ) = e^(-2 δ ε) X1 - (e^(-δ ε) (e^(-δ ε) - 1) / δ) X2`. -/
@[simp] theorem adExp3_X1 (δ ε : ℝ) (hδ : δ ≠ 0) : adExp3 δ ε hδ (X1 δ) =
    Real.exp (-2 * δ * ε) • X1 δ -
      (Real.exp (-δ * ε) * (Real.exp (-δ * ε) - 1) / δ) • X2 δ := by ext <;> simp
/-- Action of `adExp3 δ ε hδ` on `X2`: `adExp3 δ ε hδ (X2 δ) = e^(-δ ε) X2`. -/
@[simp] theorem adExp3_X2 (δ ε : ℝ) (hδ : δ ≠ 0) :
    adExp3 δ ε hδ (X2 δ) = Real.exp (-δ * ε) • X2 δ := by ext <;> simp
/-- Action of `adExp3 δ ε hδ` on `X3`: `adExp3 δ ε hδ (X3 δ) = X3 δ`. -/
@[simp] theorem adExp3_X3 (δ ε : ℝ) (hδ : δ ≠ 0) :
    adExp3 δ ε hδ (X3 δ) = X3 δ := by ext <;> simp

@[simp] theorem adExp1_zero (δ : ℝ) : adExp1 δ 0 = LieEquiv.refl :=
  LieEquiv.ext fun _ ↦ by ext <;> simp
@[simp] theorem adExp2_zero (δ : ℝ) : adExp2 δ 0 = LieEquiv.refl :=
  LieEquiv.ext fun _ ↦ by ext <;> simp
@[simp] theorem adExp3_zero (δ : ℝ) (hδ : δ ≠ 0) : adExp3 δ 0 hδ = LieEquiv.refl :=
  LieEquiv.ext fun _ ↦ by ext <;> simp
theorem adExp1_add (δ ε₁ ε₂ : ℝ) : adExp1 δ (ε₁ + ε₂) = (adExp1 δ ε₁).trans (adExp1 δ ε₂) :=
  LieEquiv.ext fun _ ↦ by ext <;> simp <;> ring
theorem adExp2_add (δ ε₁ ε₂ : ℝ) : adExp2 δ (ε₁ + ε₂) = (adExp2 δ ε₁).trans (adExp2 δ ε₂) :=
  LieEquiv.ext fun _ ↦ by ext <;> simp; ring
theorem adExp3_add (δ ε₁ ε₂ : ℝ) (hδ : δ ≠ 0) :
    adExp3 δ (ε₁ + ε₂) hδ = (adExp3 δ ε₁ hδ).trans (adExp3 δ ε₂ hδ) := by
  refine LieEquiv.ext fun v ↦ ?_; ext
  · simp only [LieEquiv.trans_apply, adExp3_c1, ← mul_assoc, ← Real.exp_add]; congr 2; ring
  · simp only [LieEquiv.trans_apply, adExp3_c2, adExp3_c1]
    rw [show Real.exp (-δ * (ε₁ + ε₂)) = Real.exp (-δ * ε₂) * Real.exp (-δ * ε₁) by
      rw [← Real.exp_add]; congr 1; ring, (exp_neg_pos_rel δ ε₁).2.1]
    field_simp [hδ]; ring
  · rfl
private lemma adExp_symm_of {δ : ℝ} (f g : SymmetryAlgebra δ ≃ₗ⁅ℝ⁆ SymmetryAlgebra δ)
    (h : ∀ v, f (g v) = v) : f.symm = g :=
  LieEquiv.ext fun v ↦ f.injective ((f.apply_symm_apply v).trans (h v).symm)
@[simp] theorem adExp1_symm (δ ε : ℝ) : (adExp1 δ ε).symm = adExp1 δ (-ε) :=
  adExp_symm_of (adExp1 δ ε) (adExp1 δ (-ε)) fun _ ↦ by ext <;> simp
@[simp] theorem adExp2_symm (δ ε : ℝ) : (adExp2 δ ε).symm = adExp2 δ (-ε) :=
  adExp_symm_of (adExp2 δ ε) (adExp2 δ (-ε)) fun _ ↦ by ext <;> simp
@[simp] theorem adExp3_symm (δ ε : ℝ) (hδ : δ ≠ 0) : (adExp3 δ ε hδ).symm = adExp3 δ (-ε) hδ := by
  refine adExp_symm_of (adExp3 δ ε hδ) (adExp3 δ (-ε) hδ) fun v ↦ ?_
  have h := congrArg (· v) (adExp3_add δ (-ε) ε hδ).symm
  rwa [neg_add_cancel, adExp3_zero, LieEquiv.refl_apply, LieEquiv.trans_apply] at h

/-- Derivative of `adExp1` `c1`-coordinate: equals `⁅X1, adExp1 δ ε y⁆.c1`. -/
theorem hasDerivAt_adExp1_c1 (δ ε : ℝ) (y : SymmetryAlgebra δ) :
    HasDerivAt (fun s ↦ (adExp1 δ s y).c1) ⁅X1 δ, adExp1 δ ε y⁆.c1 ε := by
  rw [show (fun s ↦ (adExp1 δ s y).c1) = fun s ↦ y.c1 + 2 * δ * y.c3 * s from by
      funext s; simp only [adExp1_c1]; ring,
    show ⁅X1 δ, adExp1 δ ε y⁆.c1 = 0 + 2 * δ * y.c3 * 1 by
      simp only [lie_c1, X1_c1, X1_c3, adExp1_c3]; ring]
  exact (hasDerivAt_const ε y.c1).add ((hasDerivAt_id ε).const_mul (2 * δ * y.c3))
/-- Derivative of `adExp1` `c2`-coordinate: equals `⁅X1, adExp1 δ ε y⁆.c2`. -/
theorem hasDerivAt_adExp1_c2 (δ ε : ℝ) (y : SymmetryAlgebra δ) :
    HasDerivAt (fun s ↦ (adExp1 δ s y).c2) ⁅X1 δ, adExp1 δ ε y⁆.c2 ε := by
  rw [show (fun s ↦ (adExp1 δ s y).c2) = fun s ↦ y.c2 - s * y.c3 from rfl,
    show ⁅X1 δ, adExp1 δ ε y⁆.c2 = 0 - 1 * y.c3 by
      simp only [lie_c2, X1_c1, X1_c2, X1_c3, adExp1_c3]; ring]
  exact (hasDerivAt_const ε y.c2).sub ((hasDerivAt_id ε).mul_const y.c3)
/-- Derivative of `adExp1` `c3`-coordinate: equals `⁅X1, adExp1 δ ε y⁆.c3`. -/
theorem hasDerivAt_adExp1_c3 (δ ε : ℝ) (y : SymmetryAlgebra δ) :
    HasDerivAt (fun s ↦ (adExp1 δ s y).c3) ⁅X1 δ, adExp1 δ ε y⁆.c3 ε := by
  simpa [adExp1_c3, lie_c3] using hasDerivAt_const ε y.c3
/-- Derivative of `adExp2` `c1`-coordinate: equals `⁅X2, adExp2 δ ε y⁆.c1`. -/
theorem hasDerivAt_adExp2_c1 (δ ε : ℝ) (y : SymmetryAlgebra δ) :
    HasDerivAt (fun s ↦ (adExp2 δ s y).c1) ⁅X2 δ, adExp2 δ ε y⁆.c1 ε := by
  simpa [adExp2_c1, lie_c1] using hasDerivAt_const ε y.c1
/-- Derivative of `adExp2` `c2`-coordinate: equals `⁅X2, adExp2 δ ε y⁆.c2`. -/
theorem hasDerivAt_adExp2_c2 (δ ε : ℝ) (y : SymmetryAlgebra δ) :
    HasDerivAt (fun s ↦ (adExp2 δ s y).c2) ⁅X2 δ, adExp2 δ ε y⁆.c2 ε := by
  rw [show (fun s ↦ (adExp2 δ s y).c2) = fun s ↦ y.c2 + δ * y.c3 * s from by
      funext s; simp only [adExp2_c2]; ring,
    show ⁅X2 δ, adExp2 δ ε y⁆.c2 = 0 + δ * y.c3 * 1 by
      simp only [lie_c2, X2_c1, X2_c2, X2_c3, adExp2_c3]; ring]
  exact (hasDerivAt_const ε y.c2).add ((hasDerivAt_id ε).const_mul (δ * y.c3))
/-- Derivative of `adExp2` `c3`-coordinate: equals `⁅X2, adExp2 δ ε y⁆.c3`. -/
theorem hasDerivAt_adExp2_c3 (δ ε : ℝ) (y : SymmetryAlgebra δ) :
    HasDerivAt (fun s ↦ (adExp2 δ s y).c3) ⁅X2 δ, adExp2 δ ε y⁆.c3 ε := by
  simpa [adExp2_c3, lie_c3] using hasDerivAt_const ε y.c3
/-- Derivative of `adExp3` `c1`-coordinate: equals `⁅X3, adExp3 δ ε hδ y⁆.c1` (`+⁅X3, ·⁆`). -/
theorem hasDerivAt_adExp3_c1 (δ ε : ℝ) (hδ : δ ≠ 0) (y : SymmetryAlgebra δ) :
    HasDerivAt (fun s ↦ (adExp3 δ s hδ y).c1) ⁅X3 δ, adExp3 δ ε hδ y⁆.c1 ε := by
  have h1 : HasDerivAt (fun s ↦ -2 * δ * s) (-2 * δ) ε := by
    simpa using (hasDerivAt_id ε).const_mul (-2 * δ)
  rw [show ⁅X3 δ, adExp3 δ ε hδ y⁆.c1 = Real.exp (-2 * δ * ε) * (-2 * δ) * y.c1 by
    simp only [lie_c1, X3_c1, X3_c3, adExp3_c1]; ring]
  exact h1.exp.mul_const y.c1
/-- Derivative of `adExp3` `c2`-coordinate: equals `⁅X3, adExp3 δ ε hδ y⁆.c2`. -/
theorem hasDerivAt_adExp3_c2 (δ ε : ℝ) (hδ : δ ≠ 0) (y : SymmetryAlgebra δ) :
    HasDerivAt (fun s ↦ (adExp3 δ s hδ y).c2) ⁅X3 δ, adExp3 δ ε hδ y⁆.c2 ε := by
  have he1 : HasDerivAt (fun s ↦ Real.exp (-δ * s)) (Real.exp (-δ * ε) * (-δ)) ε := by
    simpa using (by simpa using (hasDerivAt_id ε).const_mul (-δ) :
      HasDerivAt (fun s ↦ -δ * s) (-δ) ε).exp
  rw [show ⁅X3 δ, adExp3 δ ε hδ y⁆.c2 = -((Real.exp (-δ * ε) * (-δ) * (Real.exp (-δ * ε) - 1) +
        Real.exp (-δ * ε) * (Real.exp (-δ * ε) * (-δ))) / δ) * y.c1 +
        Real.exp (-δ * ε) * (-δ) * y.c2 by
    simp only [lie_c2, X3_c1, X3_c2, X3_c3, adExp3_c1, adExp3_c2, (exp_neg_pos_rel δ ε).2.1]
    field_simp [hδ]; ring]
  exact ((((he1.mul (he1.sub_const 1)).div_const δ).neg).mul_const y.c1).add (he1.mul_const y.c2)
/-- Derivative of `adExp3` `c3`-coordinate: equals `⁅X3, adExp3 δ ε hδ y⁆.c3`. -/
theorem hasDerivAt_adExp3_c3 (δ ε : ℝ) (hδ : δ ≠ 0) (y : SymmetryAlgebra δ) :
    HasDerivAt (fun s ↦ (adExp3 δ s hδ y).c3) ⁅X3 δ, adExp3 δ ε hδ y⁆.c3 ε := by
  simpa [adExp3_c3, lie_c3] using hasDerivAt_const ε y.c3

/-- Commutation relation: `adExp1 δ ε₁` and `adExp2 δ ε₂` commute. -/
theorem adExp1_trans_adExp2 (δ ε₁ ε₂ : ℝ) :
    (adExp1 δ ε₁).trans (adExp2 δ ε₂) = (adExp2 δ ε₂).trans (adExp1 δ ε₁) :=
  LieEquiv.ext fun _ ↦ by ext <;> simp; ring
/-- Semidirect commutation relation between `adExp1` and `adExp3`. -/
theorem adExp1_trans_adExp3 (δ ε₁ ε₃ : ℝ) (hδ : δ ≠ 0) :
    (adExp1 δ ε₁).trans (adExp3 δ ε₃ hδ) = (adExp3 δ ε₃ hδ).trans
      ((adExp2 δ (ε₁ * Real.exp (-δ * ε₃) * (1 - Real.exp (-δ * ε₃)) / δ)).trans
        (adExp1 δ (ε₁ * Real.exp (-2 * δ * ε₃)))) := by
  refine LieEquiv.ext fun v ↦ ?_; ext
  · simp only [LieEquiv.trans_apply, adExp1_c1, adExp2_c1, adExp2_c3, adExp3_c1, adExp3_c3]; ring
  · simp only [LieEquiv.trans_apply, adExp1_c1, adExp1_c2, adExp2_c2, adExp2_c3, adExp3_c2,
      adExp3_c3, (exp_neg_pos_rel δ ε₃).2.1]; field_simp [hδ]; ring
  · rfl
/-- Semidirect commutation relation between `adExp2` and `adExp3`. -/
theorem adExp2_trans_adExp3 (δ ε₂ ε₃ : ℝ) (hδ : δ ≠ 0) :
    (adExp2 δ ε₂).trans (adExp3 δ ε₃ hδ) =
      (adExp3 δ ε₃ hδ).trans (adExp2 δ (ε₂ * Real.exp (-δ * ε₃))) := by
  refine LieEquiv.ext fun v ↦ ?_
  ext <;> simp only [LieEquiv.trans_apply, adExp2_c1, adExp2_c2, adExp2_c3, adExp3_c1, adExp3_c2,
    adExp3_c3]; ring

/-- The inner automorphism subgroup `Int(SymmetryAlgebra δ)` generated by `adExp1`, `adExp2`,
`adExp3` (for `δ ≠ 0`), realized as `{adExp3 ε₃ ∘ adExp2 ε₂ ∘ adExp1 ε₁}`. -/
def innerAutSubgroup (δ : ℝ) (hδ : δ ≠ 0) : Set (SymmetryAlgebra δ ≃ₗ⁅ℝ⁆ SymmetryAlgebra δ) :=
  {g | ∃ ε₁ ε₂ ε₃ : ℝ, g = (adExp3 δ ε₃ hδ).trans ((adExp2 δ ε₂).trans (adExp1 δ ε₁))}
theorem mem_innerAutSubgroup_iff (δ : ℝ) (hδ : δ ≠ 0)
    (g : SymmetryAlgebra δ ≃ₗ⁅ℝ⁆ SymmetryAlgebra δ) : g ∈ innerAutSubgroup δ hδ ↔
      ∃ ε₁ ε₂ ε₃ : ℝ, g = (adExp3 δ ε₃ hδ).trans ((adExp2 δ ε₂).trans (adExp1 δ ε₁)) := Iff.rfl
theorem adExp1_mem_innerAutSubgroup (δ ε : ℝ) (hδ : δ ≠ 0) :
    adExp1 δ ε ∈ innerAutSubgroup δ hδ := ⟨ε, 0, 0, LieEquiv.ext fun _ ↦ by ext <;> simp⟩
theorem adExp2_mem_innerAutSubgroup (δ ε : ℝ) (hδ : δ ≠ 0) :
    adExp2 δ ε ∈ innerAutSubgroup δ hδ := ⟨0, ε, 0, LieEquiv.ext fun _ ↦ by ext <;> simp⟩
theorem adExp3_mem_innerAutSubgroup (δ ε : ℝ) (hδ : δ ≠ 0) :
    adExp3 δ ε hδ ∈ innerAutSubgroup δ hδ := ⟨0, 0, ε, LieEquiv.ext fun _ ↦ by ext <;> simp⟩

/-- Composition formula for two elements in `innerAutSubgroup δ hδ`. -/
private lemma semidirect_trans (δ a₁ a₂ a₃ b₁ b₂ b₃ : ℝ) (hδ : δ ≠ 0) :
    ((adExp3 δ a₃ hδ).trans ((adExp2 δ a₂).trans (adExp1 δ a₁))).trans
      ((adExp3 δ b₃ hδ).trans ((adExp2 δ b₂).trans (adExp1 δ b₁))) =
    (adExp3 δ (a₃ + b₃) hδ).trans
      ((adExp2 δ (a₂ * Real.exp (-δ * b₃) +
        a₁ * Real.exp (-δ * b₃) * (1 - Real.exp (-δ * b₃)) / δ + b₂)).trans
        (adExp1 δ (a₁ * Real.exp (-2 * δ * b₃) + b₁))) := by
  refine LieEquiv.ext fun v ↦ ?_; ext
  · simp only [LieEquiv.trans_apply, adExp1_c1, adExp1_c3, adExp2_c1, adExp2_c3, adExp3_c1,
      adExp3_c3]
    rw [show Real.exp (-2 * δ * (a₃ + b₃)) = Real.exp (-2 * δ * b₃) * Real.exp (-2 * δ * a₃) by
      rw [← Real.exp_add]; congr 1; ring]; ring
  · simp only [LieEquiv.trans_apply, adExp1_c1, adExp1_c2, adExp1_c3, adExp2_c1, adExp2_c2,
      adExp2_c3, adExp3_c1, adExp3_c2, adExp3_c3, (exp_neg_pos_rel δ a₃).2.1,
      (exp_neg_pos_rel δ b₃).2.1]
    rw [show Real.exp (-δ * (a₃ + b₃)) = Real.exp (-δ * a₃) * Real.exp (-δ * b₃) by
      rw [← Real.exp_add]; congr 1; ring]
    field_simp [hδ]; ring
  · rfl

/-- `innerAutSubgroup δ hδ` is closed under identity, inverses, and composition. -/
theorem isAutSubgroup_innerAutSubgroup (δ : ℝ) (hδ : δ ≠ 0) :
    LieSubalgebra.IsAutSubgroup (innerAutSubgroup δ hδ) := by
  refine ⟨⟨0, 0, 0, LieEquiv.ext fun _ ↦ by ext <;> simp⟩, ?_, ?_⟩
  · rintro _ ⟨ε₁, ε₂, ε₃, rfl⟩
    let a : ℝ := -(ε₁ * Real.exp (2 * δ * ε₃))
    let b : ℝ := -(ε₂ * Real.exp (δ * ε₃)) - ε₁ * Real.exp (δ * ε₃) * (1 - Real.exp (δ * ε₃)) / δ
    refine ⟨a, b, -ε₃, adExp_symm_of _ _ fun v ↦ ?_⟩
    have hmul :
        ((adExp3 δ (-ε₃) hδ).trans ((adExp2 δ b).trans (adExp1 δ a))).trans
          ((adExp3 δ ε₃ hδ).trans ((adExp2 δ ε₂).trans (adExp1 δ ε₁))) = LieEquiv.refl := by
      rw [semidirect_trans δ a b (-ε₃) ε₁ ε₂ ε₃ hδ]
      have ⟨hp, h2m, h2p⟩ := exp_neg_pos_rel δ ε₃
      have hpos : Real.exp (-δ * ε₃) ≠ 0 := Real.exp_ne_zero _
      have hinv : Real.exp (δ * ε₃) = (Real.exp (-δ * ε₃))⁻¹ := eq_inv_of_mul_eq_one_right hp
      have h1 : a * Real.exp (-2 * δ * ε₃) + ε₁ = 0 := by
        simp only [a, h2m, h2p, hinv]; field_simp [hpos]; ring
      have h2 : b * Real.exp (-δ * ε₃) +
          a * Real.exp (-δ * ε₃) * (1 - Real.exp (-δ * ε₃)) / δ + ε₂ = 0 := by
        simp only [a, b, h2p, hinv]; field_simp [hδ, hpos]; ring
      rw [neg_add_cancel, h1, h2]; exact LieEquiv.ext fun _ ↦ by ext <;> simp
    simpa only [LieEquiv.trans_apply, LieEquiv.refl_apply] using congrArg (· v) hmul
  · rintro _ ⟨a₁, a₂, a₃, rfl⟩ _ ⟨b₁, b₂, b₃, rfl⟩
    exact ⟨_, _, a₃ + b₃, semidirect_trans δ a₁ a₂ a₃ b₁ b₂ b₃ hδ⟩

end AdjointRepresentation

/-! ### Section 5: Exact 5-element one-dimensional optimal system -/

section OptimalSystem

/-- The exact 5-element one-dimensional Ovsiannikov optimal system of `SymmetryAlgebra δ`
(for `δ ≠ 0`) under `innerAutSubgroup δ hδ`:
`{X2, X1 - δ⁻¹ X2, X1, X1 - 2 δ⁻¹ X2, X3}`. -/
noncomputable def optimalOneDimSystem (δ : ℝ) : Set (SymmetryAlgebra δ) :=
  {X2 δ, X1 δ - δ⁻¹ • X2 δ, X1 δ, X1 δ - (2 * δ⁻¹) • X2 δ, X3 δ}
/-- The 4-family generator set `{X1, X2, X3} ∪ {X1 + α X2 | α ∈ ℝ}` in `SymmetryAlgebra δ`. -/
def paperOptimalFamily (δ : ℝ) : Set (SymmetryAlgebra δ) :=
  {X1 δ, X2 δ, X3 δ} ∪ {Z | ∃ α : ℝ, Z = X1 δ + α • X2 δ}

/-- Every element of `innerAutSubgroup δ hδ` preserves the `c3`-coordinate. -/
private lemma innerAut_c3 {δ : ℝ} (hδ : δ ≠ 0) {g : SymmetryAlgebra δ ≃ₗ⁅ℝ⁆ SymmetryAlgebra δ}
    (hg : g ∈ innerAutSubgroup δ hδ) (v : SymmetryAlgebra δ) : (g v).c3 = v.c3 := by
  obtain ⟨ε₁, ε₂, ε₃, rfl⟩ := hg; simp

/-- Orbit-invariant separation inside the derived ideal (`c3 = 0`). -/
private lemma derived_orbit_invariants {δ : ℝ} (hδ : δ ≠ 0)
    {g : SymmetryAlgebra δ ≃ₗ⁅ℝ⁆ SymmetryAlgebra δ} (hg : g ∈ innerAutSubgroup δ hδ)
    {x y : SymmetryAlgebra δ} (hx3 : x.c3 = 0) {c : ℝ} (hgx : g x = c • y) :
    ∃ s : ℝ, 0 < s ∧ s ^ 2 * x.c1 = c * y.c1 ∧
      s * (x.c1 + δ * x.c2) = c * (y.c1 + δ * y.c2) := by
  obtain ⟨ε₁, ε₂, ε₃, rfl⟩ := hg
  have hc1 := congrArg SymmetryAlgebra.c1 hgx; have hc2 := congrArg SymmetryAlgebra.c2 hgx
  simp only [LieEquiv.trans_apply, adExp1_c1, adExp1_c2, adExp2_c1, adExp2_c2, adExp2_c3,
    adExp3_c1, adExp3_c2, adExp3_c3, hx3, mul_zero, add_zero, sub_zero, smul_c1, smul_c2,
    smul_eq_mul] at hc1 hc2
  refine ⟨Real.exp (-δ * ε₃), Real.exp_pos _, ?_, ?_⟩
  · rw [sq, ← Real.exp_add, show -δ * ε₃ + -δ * ε₃ = -2 * δ * ε₃ by ring, hc1]
  · rw [show Real.exp (-δ * ε₃) * (x.c1 + δ * x.c2) = Real.exp (-2 * δ * ε₃) * x.c1 +
        δ * (-(Real.exp (-δ * ε₃) * (Real.exp (-δ * ε₃) - 1) / δ) * x.c1 +
          Real.exp (-δ * ε₃) * x.c2) by rw [(exp_neg_pos_rel δ ε₃).2.1]; field_simp [hδ]; ring,
      hc1, hc2]; ring

/-- Action of `adExp3 δ (-Real.log t / δ) hδ` on any derived-ideal vector with `c1 ≠ 0` and
`(c1 + δ c2) / c1 = σ * t` (`t > 0`, `σ = ±1`): lands on `(c1 * t^2) • (X1 + ((σ - 1)/δ) • X2)`. -/
private lemma adExp3_ray_derived {δ σ : ℝ} (hδ : δ ≠ 0) (x : SymmetryAlgebra δ)
    (hx3 : x.c3 = 0) (hx1 : x.c1 ≠ 0) {t : ℝ} (ht : 0 < t)
    (hI : (x.c1 + δ * x.c2) / x.c1 = σ * t) :
    ∃ g ∈ innerAutSubgroup δ hδ, ∃ c : ℝ, c ≠ 0 ∧ g x = c • (X1 δ + ((σ - 1) / δ) • X2 δ) := by
  let ε₃ : ℝ := -Real.log t / δ
  have hexp : Real.exp (-δ * ε₃) = t := by
    rw [show -δ * ε₃ = Real.log t by simp only [ε₃]; field_simp [hδ], Real.exp_log ht]
  have hsq : Real.exp (-2 * δ * ε₃) = t ^ 2 := by
    rw [show -2 * δ * ε₃ = -δ * ε₃ + -δ * ε₃ by ring, Real.exp_add, hexp, sq]
  refine ⟨adExp3 δ ε₃ hδ, adExp3_mem_innerAutSubgroup δ ε₃ hδ,
    Real.exp (-2 * δ * ε₃) * x.c1, mul_ne_zero (Real.exp_ne_zero _) hx1, ?_⟩
  have hsum : δ * x.c2 = σ * t * x.c1 - x.c1 := by
    have := congrArg (· * x.c1) hI; rw [div_mul_cancel₀ _ hx1] at this; linarith
  ext <;> [simp; (simp only [adExp3_c2, smul_c2, add_c2, X1_c2, X2_c2, smul_eq_mul, mul_one,
    zero_add, hexp, hsq]; field_simp [hδ]; linarith); simp [hx3]]

/-- **Exact 5-element one-dimensional optimal system**: for every `δ ≠ 0`,
`optimalOneDimSystem δ = {X2, X1 - δ⁻¹ X2, X1, X1 - 2 δ⁻¹ X2, X3}` is an Ovsiannikov optimal
one-dimensional system of `SymmetryAlgebra δ` under `innerAutSubgroup δ hδ`. -/
theorem isOptimalOneDimSystem_symmetryAlgebra {δ : ℝ} (hδ : δ ≠ 0) :
    LieAlgebra.IsOptimalOneDimSystem (innerAutSubgroup δ hδ) (optimalOneDimSystem δ) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro x (rfl | rfl | rfl | rfl | rfl)
    · exact X2_ne_zero δ
    · exact fun h ↦ one_ne_zero (α := ℝ) (by simpa using congrArg c1 h)
    · exact X1_ne_zero δ
    · exact fun h ↦ one_ne_zero (α := ℝ) (by simpa using congrArg c1 h)
    · exact X3_ne_zero δ
  · intro x hx
    by_cases hx3 : x.c3 ≠ 0
    · let ε₁ : ℝ := -x.c1 / (2 * δ * x.c3); let ε₂ : ℝ := (ε₁ * x.c3 - x.c2) / (δ * x.c3)
      refine ⟨X3 δ, by simp [optimalOneDimSystem],
        (adExp3 δ 0 hδ).trans ((adExp2 δ ε₂).trans (adExp1 δ ε₁)), ⟨ε₁, ε₂, 0, rfl⟩,
        x.c3, hx3, ?_⟩
      ext
      · simp only [LieEquiv.trans_apply, adExp3_zero, LieEquiv.refl_apply, adExp2_c1, adExp2_c3,
          adExp1_c1, smul_c1, X3_c1, smul_eq_mul, mul_zero, ε₁]; field_simp [hδ, hx3]; ring
      · simp only [LieEquiv.trans_apply, adExp3_zero, LieEquiv.refl_apply, adExp2_c2, adExp2_c3,
          adExp1_c2, smul_c2, X3_c2, smul_eq_mul, mul_zero, ε₂]; field_simp [hδ, hx3]; ring
      · simp
    · push Not at hx3
      by_cases hx1 : x.c1 = 0
      · have hx2 : x.c2 ≠ 0 := fun h0 ↦ hx (by ext <;> simp [hx1, h0, hx3])
        exact ⟨X2 δ, by simp [optimalOneDimSystem], LieEquiv.refl,
          (isAutSubgroup_innerAutSubgroup δ hδ).refl_mem, x.c2, hx2, by ext <;> simp [hx1, hx3]⟩
      · set I : ℝ := (x.c1 + δ * x.c2) / x.c1
        rcases lt_trichotomy I 0 with hIneg | hIzero | hIpos
        · obtain ⟨g, hg, c, hc, hgx⟩ :=
            adExp3_ray_derived (σ := -1) hδ x hx3 hx1 (neg_pos.mpr hIneg) (by ring)
          refine ⟨X1 δ - (2 * δ⁻¹) • X2 δ, by simp [optimalOneDimSystem], g, hg, c, hc, ?_⟩
          rw [hgx]; congr 1; ext <;> simp; ring
        · have hsum : x.c1 + δ * x.c2 = 0 := (div_eq_zero_iff.mp hIzero).resolve_right hx1
          refine ⟨X1 δ - δ⁻¹ • X2 δ, by simp [optimalOneDimSystem], LieEquiv.refl,
            (isAutSubgroup_innerAutSubgroup δ hδ).refl_mem, x.c1, hx1, ?_⟩
          ext <;> [simp; (simp only [LieEquiv.refl_apply, smul_c2, sub_c2, X1_c2, X2_c2,
            smul_eq_mul, mul_one, zero_sub, mul_neg]; field_simp [hδ]; linarith); simp [hx3]]
        · obtain ⟨g, hg, c, hc, hgx⟩ := adExp3_ray_derived (σ := 1) hδ x hx3 hx1 hIpos (by ring)
          refine ⟨X1 δ, by simp [optimalOneDimSystem], g, hg, c, hc, ?_⟩
          rw [hgx]; congr 1; ext <;> simp
  · intro x hx y hy ⟨g, hg, c, hc, hgx⟩
    have hc3_eq : x.c3 = c * y.c3 := by
      have h := congrArg c3 hgx; simpa [innerAut_c3 hδ hg] using h
    have hδinv : δ * δ⁻¹ = 1 := mul_inv_cancel₀ hδ
    have hsep : ∀ {u v : SymmetryAlgebra δ}, u.c3 = 0 → g u = c • v → ∃ s : ℝ, 0 < s ∧
        s ^ 2 * u.c1 = c * v.c1 ∧ s * (u.c1 + δ * u.c2) = c * (v.c1 + δ * v.c2) :=
      fun hu hgu ↦ derived_orbit_invariants hδ hg hu hgu
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl | rfl
    all_goals try rfl
    all_goals try (exfalso; simp only [X1_c3, X2_c3, X3_c3, sub_c3, smul_c3, smul_eq_mul,
      mul_zero, sub_self, mul_one] at hc3_eq; exact one_ne_zero hc3_eq)
    all_goals try (exfalso; simp only [X1_c3, X2_c3, X3_c3, sub_c3, smul_c3, smul_eq_mul,
      mul_zero, sub_self, mul_one] at hc3_eq; exact hc hc3_eq.symm)
    all_goals
      exfalso; obtain ⟨s, hs, h1, h2⟩ := hsep (by simp) hgx
      simp only [X1_c1, X1_c2, X2_c1, X2_c2, sub_c1, sub_c2, smul_c1, smul_c2, smul_eq_mul,
        mul_zero, mul_one, sub_zero, zero_sub, zero_add, add_zero, mul_neg] at h1 h2
      try rw [show 1 + -(δ * (2 * δ⁻¹)) = -1 by linarith [hδinv]] at h2
      first | exact hc h1.symm | nlinarith

/-- **Optimal system of 1-dimensional Lie subalgebras**: for every `δ ≠ 0`, the 5 one-dimensional
Lie subalgebras spanned by `optimalOneDimSystem δ` form an Ovsiannikov optimal subalgebra system
among all 1-dimensional subalgebras of `SymmetryAlgebra δ` under `innerAutSubgroup δ hδ`. -/
theorem isOptimalSubalgebraSystem_symmetryAlgebra {δ : ℝ} (hδ : δ ≠ 0) :
    LieSubalgebra.IsOptimalSubalgebraSystem (innerAutSubgroup δ hδ)
      (LieAlgebra.oneDimSubalgebras ℝ (SymmetryAlgebra δ))
      (LieAlgebra.oneDimSubalgebra ℝ '' optimalOneDimSystem δ) :=
  (isOptimalOneDimSystem_symmetryAlgebra hδ).isOptimalSubalgebraSystem
    (isAutSubgroup_innerAutSubgroup δ hδ).refl_mem

/-- **Exhaustiveness of `paperOptimalFamily`**: every nonzero element of `SymmetryAlgebra δ`
(for `δ ≠ 0`) is conjugate under `innerAutSubgroup δ hδ` (up to a nonzero scalar) to an element of
`paperOptimalFamily δ = {X1, X2, X3} ∪ {X1 + α X2 | α ∈ ℝ}`. -/
theorem paperOptimalFamily_exhaustive {δ : ℝ} (hδ : δ ≠ 0) (x : SymmetryAlgebra δ) (hx : x ≠ 0) :
    ∃ y ∈ paperOptimalFamily δ, ∃ g ∈ innerAutSubgroup δ hδ, ∃ c : ℝ, c ≠ 0 ∧ g x = c • y := by
  obtain ⟨y, hy, g, hg, c, hc, hgx⟩ := (isOptimalOneDimSystem_symmetryAlgebra hδ).2.1 x hx
  have hsub : optimalOneDimSystem δ ⊆ paperOptimalFamily δ := by
    rintro z (rfl | rfl | rfl | rfl | rfl)
    · exact Or.inl (Or.inr (Or.inl rfl))
    · exact Or.inr ⟨-δ⁻¹, by ext <;> simp⟩
    · exact Or.inl (Or.inl rfl)
    · exact Or.inr ⟨-(2 * δ⁻¹), by ext <;> simp⟩
    · exact Or.inl (Or.inr (Or.inr rfl))
  exact ⟨y, hsub hy, g, hg, c, hc, hgx⟩

/-- **Explicit conjugacy collapse inside `{X1 + α X2}` (`1 + α δ > 0`)**: every generator
`X1 + α X2` with `1 + α δ > 0` is mapped by `adExp3` to a positive scalar multiple of `X1`. -/
theorem adExp3_conj_X1_add_smul_X2_pos {δ α : ℝ} (hδ : δ ≠ 0) (hα : 0 < 1 + α * δ) :
    ∃ g ∈ innerAutSubgroup δ hδ, ∃ c : ℝ, c ≠ 0 ∧ g (X1 δ + α • X2 δ) = c • X1 δ := by
  obtain ⟨g, hg, c, hc, hgx⟩ :=
    adExp3_ray_derived (σ := 1) hδ (X1 δ + α • X2 δ) (by simp) (by simp) hα (by simp [mul_comm])
  refine ⟨g, hg, c, hc, ?_⟩; rw [hgx]; congr 1; ext <;> simp

/-- **Explicit conjugacy collapse inside `{X1 + α X2}` (`1 + α δ < 0`)**: every generator
`X1 + α X2` with `1 + α δ < 0` is mapped by `adExp3` to a positive scalar multiple of
`X1 - 2 δ⁻¹ X2`. -/
theorem adExp3_conj_X1_add_smul_X2_neg {δ α : ℝ} (hδ : δ ≠ 0) (hα : 1 + α * δ < 0) :
    ∃ g ∈ innerAutSubgroup δ hδ, ∃ c : ℝ, c ≠ 0 ∧
      g (X1 δ + α • X2 δ) = c • (X1 δ - (2 * δ⁻¹) • X2 δ) := by
  obtain ⟨g, hg, c, hc, hgx⟩ := adExp3_ray_derived (σ := -1) hδ (X1 δ + α • X2 δ)
    (by simp) (by simp) (neg_pos.mpr hα) (by simp [mul_comm])
  refine ⟨g, hg, c, hc, ?_⟩; rw [hgx]; congr 1; ext <;> [simp; (simp; ring); simp]

/-- **Non-optimality (redundancy) of `paperOptimalFamily`**: for every `δ ≠ 0`,
`paperOptimalFamily δ` is not an Ovsiannikov optimal one-dimensional system under
`innerAutSubgroup δ hδ`, because `X1 + δ⁻¹ X2` (which has `1 + δ⁻¹ δ = 2 > 0`) is conjugate via
`adExp3` to a nonzero scalar multiple of `X1`, yet `X1 + δ⁻¹ X2 ≠ X1`. -/
theorem paperOptimalFamily_not_optimal {δ : ℝ} (hδ : δ ≠ 0) :
    ¬ LieAlgebra.IsOptimalOneDimSystem (innerAutSubgroup δ hδ) (paperOptimalFamily δ) := by
  intro hopt
  have hα : (0 : ℝ) < 1 + δ⁻¹ * δ := by rw [inv_mul_cancel₀ hδ]; norm_num
  have heq : X1 δ + δ⁻¹ • X2 δ = X1 δ := hopt.2.2 _ (Or.inr ⟨δ⁻¹, rfl⟩) _ (Or.inl (Or.inl rfl))
    (adExp3_conj_X1_add_smul_X2_pos hδ hα)
  exact inv_ne_zero hδ (by simpa using congrArg c2 heq)

end OptimalSystem

end SymmetryAlgebra

end

end Papers.arxiv_2109_02060
