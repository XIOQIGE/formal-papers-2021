module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krasimir Kanchev, Ognian Kassabov, Velichka
   Milousheva, "Canonical Coordinates and Natural Equation for Lorentz Surfaces in $\mathbb
   R^3_1$", arXiv:2111.10599, https://arxiv.org/abs/2111.10599. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_10599.Minkowski31
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Lorentz Surfaces in Minkowski 3-Space: Preliminaries and Structure Equations

This module formalizes the local differential geometry of Lorentz surfaces in three-dimensional
Minkowski space $\mathbb{R}^3_1$ parametrized by general or isotropic coordinates, proved in
standard Lean axioms.

## Main declarations

- First and second fundamental forms, unit normal, and curvatures: `coeffE`, `coeffF`, `coeffG`,
  `firstFundForm_det`, `IsLorentzSurfaceOn`, `unitNormal`, `r31Inner_unitNormal_self`,
  `r31Inner_coordPartial_unitNormal`, `isUnitNormalAt_unitNormal`, `det_tangent_unitNormal`,
  `coeffL`, `coeffM`, `coeffN`, `gaussCurv`, `meanCurv`, `gaussCurv_eq`, `meanCurv_eq`,
  `shapeOp_trace_eq`, `shapeOp_det_eq`, `shapeOp_discriminant_eq`.
- Isotropic coordinates and regularity propagation: `IsIsotropicCoordsOn`,
  `IsIsotropicSurfaceOn`, `firstFundForm_det_isotropic`, `unitNormal_isotropic`,
  `isIsotropicTriple_frame`, `gaussCurv_isotropic`, `meanCurv_isotropic`,
  `meanCurv_sq_sub_gaussCurv_isotropic`, `contDiffOn_coeffF`, `contDiffOn_unitNormal`,
  `contDiffOn_coeffL`, `contDiffOn_coeffM`, `contDiffOn_coeffN`, `contDiffOn_meanCurv`,
  `contDiffOn_gaussCurv`.
- Frenet formulas, Gauss and Codazzi equations, and Theorema Egregium: `frenet_Xu`, `frenet_Xv`,
  `frenet_Yu`, `frenet_Yv`, `frenet_lu`, `frenet_lv`, `SatisfiesGaussEqOn`,
  `SatisfiesCodazziEqOn`, `satisfiesGaussEqOn_of_isotropic`,
  `satisfiesCodazziEqOn_of_isotropic`, `theorema_egregium_isotropic`.
- Lorentz-motion transformation laws: `coordPartial_comp_lorentzLinear`,
  `secondPartial_comp_lorentzLinear`, `firstFundForm_comp_lorentzMotion`,
  `coeffE_comp_lorentzMotion`, `coeffF_comp_lorentzMotion`, `coeffG_comp_lorentzMotion`,
  `isLorentzSurfaceOn_comp_lorentzMotion`, `isIsotropicSurfaceOn_comp_lorentzMotion`,
  `unitNormal_comp_lorentzMotion`, `coeffL_comp_lorentzMotion`, `coeffM_comp_lorentzMotion`,
  `coeffN_comp_lorentzMotion`, `meanCurv_comp_lorentzMotion`, `gaussCurv_comp_lorentzMotion`,
  and proper/non-proper specializations.

## Source correspondence

- Kanchev, Kassabov, Milousheva, "Canonical Coordinates and Natural Equation for Lorentz
  Surfaces in $\mathbb{R}^3_1$" (`arXiv:2111.10599`), Section 2 (fundamental forms, curvatures,
  isotropic coordinates, adapted frame, Frenet formulas, Gauss and Codazzi equations, Theorema
  Egregium, Lorentz-motion transformation laws) and Section 3 (discriminant of the Weingarten
  characteristic polynomial).

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators Matrix ContDiff Topology

namespace Papers.arxiv_2111_10599

section FirstAndSecondForms

/-- First fundamental form coefficient `E = ⟨∂_u x, ∂_u x⟩` of `x : (Fin 2 → ℝ) → Fin 3 → ℝ`. -/
noncomputable def coeffE (x : (Fin 2 → ℝ) → Fin 3 → ℝ) (p : Fin 2 → ℝ) : ℝ :=
  r31Inner (PseudoEuclidean.coordPartial 0 x p) (PseudoEuclidean.coordPartial 0 x p)

/-- Definitional unfolding of `coeffE`. -/
theorem coeffE_def (x : (Fin 2 → ℝ) → Fin 3 → ℝ) (p : Fin 2 → ℝ) :
    coeffE x p =
      r31Inner (PseudoEuclidean.coordPartial 0 x p) (PseudoEuclidean.coordPartial 0 x p) := rfl

/-- Identification of `coeffE` with the `(0, 0)` entry of `PseudoEuclidean.firstFundForm`. -/
theorem coeffE_eq_firstFundForm (x : (Fin 2 → ℝ) → Fin 3 → ℝ) (p : Fin 2 → ℝ) :
    coeffE x p = PseudoEuclidean.firstFundForm minkowskiR31Sign x p 0 0 := by
  rw [coeffE_def, r31Inner_def, PseudoEuclidean.firstFundForm_apply]

/-- First fundamental form coefficient `F = ⟨∂_u x, ∂_v x⟩` of `x : (Fin 2 → ℝ) → Fin 3 → ℝ`. -/
noncomputable def coeffF (x : (Fin 2 → ℝ) → Fin 3 → ℝ) (p : Fin 2 → ℝ) : ℝ :=
  r31Inner (PseudoEuclidean.coordPartial 0 x p) (PseudoEuclidean.coordPartial 1 x p)

/-- Definitional unfolding of `coeffF`. -/
theorem coeffF_def (x : (Fin 2 → ℝ) → Fin 3 → ℝ) (p : Fin 2 → ℝ) :
    coeffF x p =
      r31Inner (PseudoEuclidean.coordPartial 0 x p) (PseudoEuclidean.coordPartial 1 x p) := rfl

/-- Identification of `coeffF` with the `(0, 1)` entry of `PseudoEuclidean.firstFundForm`. -/
theorem coeffF_eq_firstFundForm (x : (Fin 2 → ℝ) → Fin 3 → ℝ) (p : Fin 2 → ℝ) :
    coeffF x p = PseudoEuclidean.firstFundForm minkowskiR31Sign x p 0 1 := by
  rw [coeffF_def, r31Inner_def, PseudoEuclidean.firstFundForm_apply]

/-- Identification of `coeffF` with the `(1, 0)` entry of `PseudoEuclidean.firstFundForm`. -/
theorem coeffF_eq_firstFundForm_one_zero (x : (Fin 2 → ℝ) → Fin 3 → ℝ) (p : Fin 2 → ℝ) :
    coeffF x p = PseudoEuclidean.firstFundForm minkowskiR31Sign x p 1 0 := by
  rw [coeffF_eq_firstFundForm, PseudoEuclidean.firstFundForm_comm]

/-- First fundamental form coefficient `G = ⟨∂_v x, ∂_v x⟩` of `x : (Fin 2 → ℝ) → Fin 3 → ℝ`. -/
noncomputable def coeffG (x : (Fin 2 → ℝ) → Fin 3 → ℝ) (p : Fin 2 → ℝ) : ℝ :=
  r31Inner (PseudoEuclidean.coordPartial 1 x p) (PseudoEuclidean.coordPartial 1 x p)

/-- Definitional unfolding of `coeffG`. -/
theorem coeffG_def (x : (Fin 2 → ℝ) → Fin 3 → ℝ) (p : Fin 2 → ℝ) :
    coeffG x p =
      r31Inner (PseudoEuclidean.coordPartial 1 x p) (PseudoEuclidean.coordPartial 1 x p) := rfl

/-- Identification of `coeffG` with the `(1, 1)` entry of `PseudoEuclidean.firstFundForm`. -/
theorem coeffG_eq_firstFundForm (x : (Fin 2 → ℝ) → Fin 3 → ℝ) (p : Fin 2 → ℝ) :
    coeffG x p = PseudoEuclidean.firstFundForm minkowskiR31Sign x p 1 1 := by
  rw [coeffG_def, r31Inner_def, PseudoEuclidean.firstFundForm_apply]

/-- Determinant formula `det g = E * G - F^2` for the first fundamental form in $\mathbb{R}^3_1$. -/
theorem firstFundForm_det (x : (Fin 2 → ℝ) → Fin 3 → ℝ) (p : Fin 2 → ℝ) :
    (PseudoEuclidean.firstFundForm minkowskiR31Sign x p).det =
      coeffE x p * coeffG x p - coeffF x p ^ 2 := by
  rw [Matrix.det_fin_two, ← coeffE_eq_firstFundForm, ← coeffG_eq_firstFundForm,
    ← coeffF_eq_firstFundForm, ← coeffF_eq_firstFundForm_one_zero, sq]

/-- A `C^n` map `x : (Fin 2 → ℝ) → Fin 3 → ℝ` defines a Lorentz surface on `D` when `D` is open,
`x` is `C^n` on `D`, and the induced metric determinant `E * G - F^2` is negative on `D`. -/
def IsLorentzSurfaceOn (n : WithTop ℕ∞) (x : (Fin 2 → ℝ) → Fin 3 → ℝ)
    (D : Set (Fin 2 → ℝ)) : Prop :=
  IsOpen D ∧ ContDiffOn ℝ n x D ∧
    ∀ p ∈ D, (PseudoEuclidean.firstFundForm minkowskiR31Sign x p).det < 0

/-- Definitional unfolding of `IsLorentzSurfaceOn`. -/
theorem isLorentzSurfaceOn_def (n : WithTop ℕ∞) (x : (Fin 2 → ℝ) → Fin 3 → ℝ)
    (D : Set (Fin 2 → ℝ)) :
    IsLorentzSurfaceOn n x D =
      (IsOpen D ∧ ContDiffOn ℝ n x D ∧
        ∀ p ∈ D, (PseudoEuclidean.firstFundForm minkowskiR31Sign x p).det < 0) := rfl

/-- Equivalence unfolding `IsLorentzSurfaceOn`. -/
@[simp, grind =]
theorem isLorentzSurfaceOn_iff {n : WithTop ℕ∞} {x : (Fin 2 → ℝ) → Fin 3 → ℝ}
    {D : Set (Fin 2 → ℝ)} :
    IsLorentzSurfaceOn n x D ↔
      IsOpen D ∧ ContDiffOn ℝ n x D ∧
        ∀ p ∈ D, (PseudoEuclidean.firstFundForm minkowskiR31Sign x p).det < 0 := Iff.rfl

/-- Restriction of `IsLorentzSurfaceOn` to an open subset `D' ⊆ D`. -/
theorem IsLorentzSurfaceOn.mono {n : WithTop ℕ∞} {x : (Fin 2 → ℝ) → Fin 3 → ℝ}
    {D D' : Set (Fin 2 → ℝ)} (hx : IsLorentzSurfaceOn n x D) (hD' : IsOpen D')
    (hsub : D' ⊆ D) : IsLorentzSurfaceOn n x D' :=
  ⟨hD', hx.2.1.mono hsub, fun p hp ↦ hx.2.2 p (hsub hp)⟩

/-- Weakening the regularity order of `IsLorentzSurfaceOn`. -/
theorem IsLorentzSurfaceOn.of_le {m n : WithTop ℕ∞} {x : (Fin 2 → ℝ) → Fin 3 → ℝ}
    {D : Set (Fin 2 → ℝ)} (hx : IsLorentzSurfaceOn n x D) (hmn : m ≤ n) :
    IsLorentzSurfaceOn m x D :=
  ⟨hx.1, hx.2.1.of_le hmn, hx.2.2⟩

/-- Pointwise `ContDiffAt` from `IsLorentzSurfaceOn`. -/
theorem IsLorentzSurfaceOn.contDiffAt {n : WithTop ℕ∞} {x : (Fin 2 → ℝ) → Fin 3 → ℝ}
    {D : Set (Fin 2 → ℝ)} (hx : IsLorentzSurfaceOn n x D) {p : Fin 2 → ℝ} (hp : p ∈ D) :
    ContDiffAt ℝ n x p :=
  hx.2.1.contDiffAt (hx.1.mem_nhds hp)

/-- Positively oriented spacelike unit normal `l = (X × Y) / √(-(E G - F^2))` of `x` at `p`. -/
noncomputable def unitNormal (x : (Fin 2 → ℝ) → Fin 3 → ℝ) (p : Fin 2 → ℝ) : Fin 3 → ℝ :=
  (1 / Real.sqrt (-(PseudoEuclidean.firstFundForm minkowskiR31Sign x p).det)) •
    r31Cross (PseudoEuclidean.coordPartial 0 x p) (PseudoEuclidean.coordPartial 1 x p)

/-- Definitional unfolding of `unitNormal`. -/
theorem unitNormal_def (x : (Fin 2 → ℝ) → Fin 3 → ℝ) (p : Fin 2 → ℝ) :
    unitNormal x p =
      (1 / Real.sqrt (-(PseudoEuclidean.firstFundForm minkowskiR31Sign x p).det)) •
        r31Cross (PseudoEuclidean.coordPartial 0 x p) (PseudoEuclidean.coordPartial 1 x p) := rfl

private lemma r31Inner_cross_partials (x : (Fin 2 → ℝ) → Fin 3 → ℝ) (p : Fin 2 → ℝ) :
    r31Inner (r31Cross (PseudoEuclidean.coordPartial 0 x p) (PseudoEuclidean.coordPartial 1 x p))
      (r31Cross (PseudoEuclidean.coordPartial 0 x p) (PseudoEuclidean.coordPartial 1 x p)) =
      -(PseudoEuclidean.firstFundForm minkowskiR31Sign x p).det := by
  rw [r31Inner_r31Cross_self, firstFundForm_det, ← coeffE_def, ← coeffF_def, ← coeffG_def]
  ring

/-- The unit normal `unitNormal x p` is unit spacelike (`⟨l, l⟩ = 1`) whenever `det g < 0`. -/
theorem r31Inner_unitNormal_self {x : (Fin 2 → ℝ) → Fin 3 → ℝ} {p : Fin 2 → ℝ}
    (hdet : (PseudoEuclidean.firstFundForm minkowskiR31Sign x p).det < 0) :
    r31Inner (unitNormal x p) (unitNormal x p) = 1 := by
  have hpos : 0 < -(PseudoEuclidean.firstFundForm minkowskiR31Sign x p).det := neg_pos.mpr hdet
  have hsq : Real.sqrt (-(PseudoEuclidean.firstFundForm minkowskiR31Sign x p).det) ^ 2 =
      -(PseudoEuclidean.firstFundForm minkowskiR31Sign x p).det := Real.sq_sqrt hpos.le
  rw [unitNormal_def, r31Inner_smul_left, r31Inner_smul_right, r31Inner_cross_partials]
  have hs0 : Real.sqrt (-(PseudoEuclidean.firstFundForm minkowskiR31Sign x p).det) ≠ 0 :=
    (Real.sqrt_pos.mpr hpos).ne'
  field_simp [hs0]
  rw [hsq]

/-- Every coordinate tangent vector `∂_i x(p)` is Minkowski-orthogonal to `unitNormal x p`. -/
theorem r31Inner_coordPartial_unitNormal (x : (Fin 2 → ℝ) → Fin 3 → ℝ) (p : Fin 2 → ℝ)
    (i : Fin 2) :
    r31Inner (PseudoEuclidean.coordPartial i x p) (unitNormal x p) = 0 := by
  rw [unitNormal_def, r31Inner_smul_right, r31Inner_comm]
  match i with
  | 0 => rw [r31Inner_r31Cross_left, mul_zero]
  | 1 => rw [r31Inner_r31Cross_right, mul_zero]

/-- Whenever `det g < 0` at `p`, `unitNormal x` satisfies `PseudoEuclidean.IsUnitNormalAt`. -/
theorem isUnitNormalAt_unitNormal {x : (Fin 2 → ℝ) → Fin 3 → ℝ} {p : Fin 2 → ℝ}
    (hdet : (PseudoEuclidean.firstFundForm minkowskiR31Sign x p).det < 0) :
    PseudoEuclidean.IsUnitNormalAt minkowskiR31Sign x (unitNormal x) p := by
  rw [PseudoEuclidean.isUnitNormalAt_iff]
  refine ⟨?_, fun i ↦ ?_⟩
  · rw [← r31Inner_def, r31Inner_unitNormal_self hdet, one_pow]
  · rw [← r31Inner_def, r31Inner_coordPartial_unitNormal]

/-- Orientation determinant `det ![∂_0 x(p), ∂_1 x(p), l(p)] = √(-(E G - F^2))`. -/
theorem det_tangent_unitNormal {x : (Fin 2 → ℝ) → Fin 3 → ℝ} {p : Fin 2 → ℝ}
    (hdet : (PseudoEuclidean.firstFundForm minkowskiR31Sign x p).det < 0) :
    Matrix.det ![PseudoEuclidean.coordPartial 0 x p, PseudoEuclidean.coordPartial 1 x p,
      unitNormal x p] =
      Real.sqrt (-(PseudoEuclidean.firstFundForm minkowskiR31Sign x p).det) := by
  have hpos : 0 < -(PseudoEuclidean.firstFundForm minkowskiR31Sign x p).det := neg_pos.mpr hdet
  have hsq : Real.sqrt (-(PseudoEuclidean.firstFundForm minkowskiR31Sign x p).det) ^ 2 =
      -(PseudoEuclidean.firstFundForm minkowskiR31Sign x p).det := Real.sq_sqrt hpos.le
  rw [← r31Inner_r31Cross, unitNormal_def, r31Inner_smul_right, r31Inner_cross_partials]
  have hs0 : Real.sqrt (-(PseudoEuclidean.firstFundForm minkowskiR31Sign x p).det) ≠ 0 :=
    (Real.sqrt_pos.mpr hpos).ne'
  field_simp [hs0]
  exact hsq.symm

/-- Second fundamental form coefficient `L = ⟨x_{uu}, l⟩`. -/
noncomputable def coeffL (x : (Fin 2 → ℝ) → Fin 3 → ℝ) (p : Fin 2 → ℝ) : ℝ :=
  r31Inner (PseudoEuclidean.secondPartial 0 0 x p) (unitNormal x p)

/-- Definitional unfolding of `coeffL`. -/
theorem coeffL_def (x : (Fin 2 → ℝ) → Fin 3 → ℝ) (p : Fin 2 → ℝ) :
    coeffL x p = r31Inner (PseudoEuclidean.secondPartial 0 0 x p) (unitNormal x p) := rfl

/-- Identification of `coeffL` with the `(0, 0)` entry of `PseudoEuclidean.secondFundForm`. -/
theorem coeffL_eq_secondFundForm (x : (Fin 2 → ℝ) → Fin 3 → ℝ) (p : Fin 2 → ℝ) :
    coeffL x p = PseudoEuclidean.secondFundForm minkowskiR31Sign x (unitNormal x) p 0 0 := by
  rw [coeffL_def, r31Inner_def, PseudoEuclidean.secondFundForm_apply]

/-- Second fundamental form coefficient `M = ⟨x_{uv}, l⟩`. -/
noncomputable def coeffM (x : (Fin 2 → ℝ) → Fin 3 → ℝ) (p : Fin 2 → ℝ) : ℝ :=
  r31Inner (PseudoEuclidean.secondPartial 0 1 x p) (unitNormal x p)

/-- Definitional unfolding of `coeffM`. -/
theorem coeffM_def (x : (Fin 2 → ℝ) → Fin 3 → ℝ) (p : Fin 2 → ℝ) :
    coeffM x p = r31Inner (PseudoEuclidean.secondPartial 0 1 x p) (unitNormal x p) := rfl

/-- Identification of `coeffM` with the `(0, 1)` entry of `PseudoEuclidean.secondFundForm`. -/
theorem coeffM_eq_secondFundForm (x : (Fin 2 → ℝ) → Fin 3 → ℝ) (p : Fin 2 → ℝ) :
    coeffM x p = PseudoEuclidean.secondFundForm minkowskiR31Sign x (unitNormal x) p 0 1 := by
  rw [coeffM_def, r31Inner_def, PseudoEuclidean.secondFundForm_apply]

/-- Identification of `coeffM` with the `(1, 0)` entry of `secondFundForm` for `C^2` maps. -/
theorem coeffM_eq_secondFundForm_one_zero {x : (Fin 2 → ℝ) → Fin 3 → ℝ} {p : Fin 2 → ℝ}
    (hx : ContDiffAt ℝ 2 x p) :
    coeffM x p = PseudoEuclidean.secondFundForm minkowskiR31Sign x (unitNormal x) p 1 0 := by
  rw [coeffM_def, r31Inner_def, PseudoEuclidean.secondFundForm_apply, secondPartial_comm hx 0 1]

/-- Second fundamental form coefficient `N = ⟨x_{vv}, l⟩`. -/
noncomputable def coeffN (x : (Fin 2 → ℝ) → Fin 3 → ℝ) (p : Fin 2 → ℝ) : ℝ :=
  r31Inner (PseudoEuclidean.secondPartial 1 1 x p) (unitNormal x p)

/-- Definitional unfolding of `coeffN`. -/
theorem coeffN_def (x : (Fin 2 → ℝ) → Fin 3 → ℝ) (p : Fin 2 → ℝ) :
    coeffN x p = r31Inner (PseudoEuclidean.secondPartial 1 1 x p) (unitNormal x p) := rfl

/-- Identification of `coeffN` with the `(1, 1)` entry of `PseudoEuclidean.secondFundForm`. -/
theorem coeffN_eq_secondFundForm (x : (Fin 2 → ℝ) → Fin 3 → ℝ) (p : Fin 2 → ℝ) :
    coeffN x p = PseudoEuclidean.secondFundForm minkowskiR31Sign x (unitNormal x) p 1 1 := by
  rw [coeffN_def, r31Inner_def, PseudoEuclidean.secondFundForm_apply]

/-- Gauss curvature `K` of a surface `x : (Fin 2 → ℝ) → Fin 3 → ℝ` in $\mathbb{R}^3_1$. -/
noncomputable def gaussCurv (x : (Fin 2 → ℝ) → Fin 3 → ℝ) (p : Fin 2 → ℝ) : ℝ :=
  PseudoEuclidean.gaussCurv minkowskiR31Sign x (unitNormal x) p

/-- Definitional unfolding of `gaussCurv`. -/
theorem gaussCurv_def (x : (Fin 2 → ℝ) → Fin 3 → ℝ) (p : Fin 2 → ℝ) :
    gaussCurv x p = PseudoEuclidean.gaussCurv minkowskiR31Sign x (unitNormal x) p := rfl

/-- Mean curvature `H` of a surface `x : (Fin 2 → ℝ) → Fin 3 → ℝ` in $\mathbb{R}^3_1$. -/
noncomputable def meanCurv (x : (Fin 2 → ℝ) → Fin 3 → ℝ) (p : Fin 2 → ℝ) : ℝ :=
  PseudoEuclidean.meanCurv minkowskiR31Sign x (unitNormal x) p

/-- Definitional unfolding of `meanCurv`. -/
theorem meanCurv_def (x : (Fin 2 → ℝ) → Fin 3 → ℝ) (p : Fin 2 → ℝ) :
    meanCurv x p = PseudoEuclidean.meanCurv minkowskiR31Sign x (unitNormal x) p := rfl

/-- Classical Gauss curvature formula `K = (L * N - M^2) / (E * G - F^2)` for `C^2` Lorentz
surfaces in $\mathbb{R}^3_1$. -/
theorem gaussCurv_eq {x : (Fin 2 → ℝ) → Fin 3 → ℝ} {p : Fin 2 → ℝ}
    (hx : ContDiffAt ℝ 2 x p)
    (hdet : (PseudoEuclidean.firstFundForm minkowskiR31Sign x p).det < 0) :
    gaussCurv x p =
      (coeffL x p * coeffN x p - coeffM x p ^ 2) /
        (coeffE x p * coeffG x p - coeffF x p ^ 2) := by
  rw [gaussCurv_def, PseudoEuclidean.gaussCurv_def, ← r31Inner_def,
    r31Inner_unitNormal_self hdet, one_mul, firstFundForm_det, Matrix.det_fin_two,
    ← coeffL_eq_secondFundForm, ← coeffN_eq_secondFundForm, ← coeffM_eq_secondFundForm,
    ← coeffM_eq_secondFundForm_one_zero hx]
  ring

/-- Explicit matrix formula for the shape operator `g⁻¹ * h` in terms of `E, F, G, L, M, N`. -/
theorem shapeOp_eq_explicit {x : (Fin 2 → ℝ) → Fin 3 → ℝ} {p : Fin 2 → ℝ}
    (hx : ContDiffAt ℝ 2 x p)
    (hdet : (PseudoEuclidean.firstFundForm minkowskiR31Sign x p).det < 0) :
    PseudoEuclidean.shapeOp minkowskiR31Sign x (unitNormal x) p =
      (1 / (coeffE x p * coeffG x p - coeffF x p ^ 2)) •
        Matrix.of ![![coeffG x p * coeffL x p - coeffF x p * coeffM x p,
            coeffG x p * coeffM x p - coeffF x p * coeffN x p],
          ![coeffE x p * coeffM x p - coeffF x p * coeffL x p,
            coeffE x p * coeffN x p - coeffF x p * coeffM x p]] := by
  have hd : coeffE x p * coeffG x p - coeffF x p ^ 2 ≠ 0 := by
    rw [← firstFundForm_det]; exact hdet.ne
  refine PseudoEuclidean.shapeOp_eq_of_mul hdet.ne ?_
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul,
    smul_eq_mul]
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, ← coeffE_eq_firstFundForm, ← coeffF_eq_firstFundForm,
      ← coeffF_eq_firstFundForm_one_zero, ← coeffG_eq_firstFundForm,
      ← coeffL_eq_secondFundForm, ← coeffM_eq_secondFundForm,
      ← coeffM_eq_secondFundForm_one_zero hx, ← coeffN_eq_secondFundForm] <;>
    · field_simp [hd]; ring

/-- Classical mean curvature formula `H = (E * N - 2 * F * M + G * L) / (2 * (E * G - F^2))`. -/
theorem meanCurv_eq {x : (Fin 2 → ℝ) → Fin 3 → ℝ} {p : Fin 2 → ℝ}
    (hx : ContDiffAt ℝ 2 x p)
    (hdet : (PseudoEuclidean.firstFundForm minkowskiR31Sign x p).det < 0) :
    meanCurv x p =
      (coeffE x p * coeffN x p - 2 * coeffF x p * coeffM x p + coeffG x p * coeffL x p) /
        (2 * (coeffE x p * coeffG x p - coeffF x p ^ 2)) := by
  have hd : coeffE x p * coeffG x p - coeffF x p ^ 2 ≠ 0 := by
    rw [← firstFundForm_det]; exact hdet.ne
  rw [meanCurv_def, PseudoEuclidean.meanCurv_def, ← r31Inner_def,
    r31Inner_unitNormal_self hdet, one_mul, shapeOp_eq_explicit hx hdet, Matrix.trace_smul,
    Matrix.trace_fin_two]
  simp only [Nat.cast_ofNat, smul_eq_mul, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  field_simp [hd]
  ring

/-- Trace of the shape operator equals `2 * meanCurv x p`. -/
theorem shapeOp_trace_eq {x : (Fin 2 → ℝ) → Fin 3 → ℝ} {p : Fin 2 → ℝ}
    (hdet : (PseudoEuclidean.firstFundForm minkowskiR31Sign x p).det < 0) :
    (PseudoEuclidean.shapeOp minkowskiR31Sign x (unitNormal x) p).trace = 2 * meanCurv x p := by
  have hmc := PseudoEuclidean.meanCurv_mul_natCast minkowskiR31Sign x (unitNormal x) p (by decide)
  rw [← meanCurv_def, ← r31Inner_def, r31Inner_unitNormal_self hdet, one_mul] at hmc
  simp only [Nat.cast_ofNat] at hmc
  linarith

/-- Determinant of the shape operator equals `gaussCurv x p`. -/
theorem shapeOp_det_eq {x : (Fin 2 → ℝ) → Fin 3 → ℝ} {p : Fin 2 → ℝ}
    (hdet : (PseudoEuclidean.firstFundForm minkowskiR31Sign x p).det < 0) :
    (PseudoEuclidean.shapeOp minkowskiR31Sign x (unitNormal x) p).det = gaussCurv x p := by
  have hg := PseudoEuclidean.gaussCurv_eq_det_shapeOp (ε := minkowskiR31Sign) (Ψ := x)
    (N := unitNormal x) (x := p) hdet.ne
  rw [← gaussCurv_def, ← r31Inner_def, r31Inner_unitNormal_self hdet, one_mul] at hg
  exact hg.symm

/-- Characteristic polynomial `det (S - c I) = c^2 - 2 H c + K` of the Weingarten operator. -/
theorem det_shapeOp_sub_smul {x : (Fin 2 → ℝ) → Fin 3 → ℝ} {p : Fin 2 → ℝ}
    (hdet : (PseudoEuclidean.firstFundForm minkowskiR31Sign x p).det < 0) (c : ℝ) :
    (PseudoEuclidean.shapeOp minkowskiR31Sign x (unitNormal x) p -
      c • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det =
      c ^ 2 - 2 * meanCurv x p * c + gaussCurv x p := by
  let S := PseudoEuclidean.shapeOp minkowskiR31Sign x (unitNormal x) p
  have htr : S 0 0 + S 1 1 = 2 * meanCurv x p := by
    simpa [S, Matrix.trace_fin_two] using shapeOp_trace_eq hdet
  have hdt : S 0 0 * S 1 1 - S 0 1 * S 1 0 = gaussCurv x p := by
    simpa [S, Matrix.det_fin_two] using shapeOp_det_eq hdet
  change (S - c • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = _
  rw [Matrix.det_fin_two]
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    Fin.isValue, ↓reduceIte, mul_one, mul_zero, sub_zero, one_ne_zero, zero_ne_one]
  linear_combination -c * htr + hdt

/-- Discriminant of the Weingarten characteristic polynomial equals `4 * (H^2 - K)`. -/
theorem shapeOp_discriminant_eq {x : (Fin 2 → ℝ) → Fin 3 → ℝ} {p : Fin 2 → ℝ}
    (hdet : (PseudoEuclidean.firstFundForm minkowskiR31Sign x p).det < 0) :
    (PseudoEuclidean.shapeOp minkowskiR31Sign x (unitNormal x) p).trace ^ 2 -
      4 * (PseudoEuclidean.shapeOp minkowskiR31Sign x (unitNormal x) p).det =
      4 * (meanCurv x p ^ 2 - gaussCurv x p) := by
  rw [shapeOp_trace_eq hdet, shapeOp_det_eq hdet]
  ring

end FirstAndSecondForms

section IsotropicCoordinates

/-- Coordinates `(u, v)` on `D` are isotropic for `x` when `E = 0`, `G = 0`, and `0 < F` on `D`. -/
def IsIsotropicCoordsOn (x : (Fin 2 → ℝ) → Fin 3 → ℝ) (D : Set (Fin 2 → ℝ)) : Prop :=
  ∀ p ∈ D, coeffE x p = 0 ∧ coeffG x p = 0 ∧ 0 < coeffF x p

/-- Definitional unfolding of `IsIsotropicCoordsOn`. -/
theorem isIsotropicCoordsOn_def (x : (Fin 2 → ℝ) → Fin 3 → ℝ) (D : Set (Fin 2 → ℝ)) :
    IsIsotropicCoordsOn x D = (∀ p ∈ D, coeffE x p = 0 ∧ coeffG x p = 0 ∧ 0 < coeffF x p) := rfl

/-- Equivalence unfolding `IsIsotropicCoordsOn`. -/
@[simp, grind =]
theorem isIsotropicCoordsOn_iff {x : (Fin 2 → ℝ) → Fin 3 → ℝ} {D : Set (Fin 2 → ℝ)} :
    IsIsotropicCoordsOn x D ↔ ∀ p ∈ D, coeffE x p = 0 ∧ coeffG x p = 0 ∧ 0 < coeffF x p :=
  Iff.rfl

/-- Antitonicity of `IsIsotropicCoordsOn` under subset inclusion. -/
theorem IsIsotropicCoordsOn.mono {x : (Fin 2 → ℝ) → Fin 3 → ℝ} {D D' : Set (Fin 2 → ℝ)}
    (h : IsIsotropicCoordsOn x D) (hsub : D' ⊆ D) : IsIsotropicCoordsOn x D' :=
  fun p hp ↦ h p (hsub hp)

/-- A `C^n` map `x : (Fin 2 → ℝ) → Fin 3 → ℝ` is an isotropic Lorentz surface on `D` when `D` is
open, `x` is `C^n` on `D`, and `(u, v)` are isotropic coordinates with `0 < F` on `D`. -/
def IsIsotropicSurfaceOn (n : WithTop ℕ∞) (x : (Fin 2 → ℝ) → Fin 3 → ℝ)
    (D : Set (Fin 2 → ℝ)) : Prop :=
  IsOpen D ∧ ContDiffOn ℝ n x D ∧ IsIsotropicCoordsOn x D

/-- Definitional unfolding of `IsIsotropicSurfaceOn`. -/
theorem isIsotropicSurfaceOn_def (n : WithTop ℕ∞) (x : (Fin 2 → ℝ) → Fin 3 → ℝ)
    (D : Set (Fin 2 → ℝ)) :
    IsIsotropicSurfaceOn n x D = (IsOpen D ∧ ContDiffOn ℝ n x D ∧ IsIsotropicCoordsOn x D) := rfl

/-- Equivalence unfolding `IsIsotropicSurfaceOn`. -/
@[simp, grind =]
theorem isIsotropicSurfaceOn_iff {n : WithTop ℕ∞} {x : (Fin 2 → ℝ) → Fin 3 → ℝ}
    {D : Set (Fin 2 → ℝ)} :
    IsIsotropicSurfaceOn n x D ↔ IsOpen D ∧ ContDiffOn ℝ n x D ∧ IsIsotropicCoordsOn x D :=
  Iff.rfl

/-- Metric determinant `det g = -F^2` in isotropic coordinates. -/
theorem firstFundForm_det_isotropic {x : (Fin 2 → ℝ) → Fin 3 → ℝ} {D : Set (Fin 2 → ℝ)}
    (hiso : IsIsotropicCoordsOn x D) {p : Fin 2 → ℝ} (hp : p ∈ D) :
    (PseudoEuclidean.firstFundForm minkowskiR31Sign x p).det = -(coeffF x p ^ 2) := by
  obtain ⟨hE, hG, _⟩ := hiso p hp
  rw [firstFundForm_det, hE, hG]
  ring

/-- Every isotropic surface is a Lorentz surface (`det g = -F^2 < 0`). -/
theorem IsIsotropicSurfaceOn.isLorentzSurfaceOn {n : WithTop ℕ∞}
    {x : (Fin 2 → ℝ) → Fin 3 → ℝ} {D : Set (Fin 2 → ℝ)}
    (hx : IsIsotropicSurfaceOn n x D) : IsLorentzSurfaceOn n x D := by
  refine ⟨hx.1, hx.2.1, fun p hp ↦ ?_⟩
  rw [firstFundForm_det_isotropic hx.2.2 hp]
  exact neg_lt_zero.mpr (sq_pos_of_pos (hx.2.2 p hp).2.2)

/-- Restriction of `IsIsotropicSurfaceOn` to an open subset `D' ⊆ D`. -/
theorem IsIsotropicSurfaceOn.mono {n : WithTop ℕ∞} {x : (Fin 2 → ℝ) → Fin 3 → ℝ}
    {D D' : Set (Fin 2 → ℝ)} (hx : IsIsotropicSurfaceOn n x D) (hD' : IsOpen D')
    (hsub : D' ⊆ D) : IsIsotropicSurfaceOn n x D' :=
  ⟨hD', hx.2.1.mono hsub, hx.2.2.mono hsub⟩

/-- Weakening the regularity order of `IsIsotropicSurfaceOn`. -/
theorem IsIsotropicSurfaceOn.of_le {m n : WithTop ℕ∞} {x : (Fin 2 → ℝ) → Fin 3 → ℝ}
    {D : Set (Fin 2 → ℝ)} (hx : IsIsotropicSurfaceOn n x D) (hmn : m ≤ n) :
    IsIsotropicSurfaceOn m x D :=
  ⟨hx.1, hx.2.1.of_le hmn, hx.2.2⟩

/-- Pointwise `ContDiffAt` from `IsIsotropicSurfaceOn`. -/
theorem IsIsotropicSurfaceOn.contDiffAt {n : WithTop ℕ∞} {x : (Fin 2 → ℝ) → Fin 3 → ℝ}
    {D : Set (Fin 2 → ℝ)} (hx : IsIsotropicSurfaceOn n x D) {p : Fin 2 → ℝ} (hp : p ∈ D) :
    ContDiffAt ℝ n x p :=
  hx.2.1.contDiffAt (hx.1.mem_nhds hp)

/-- Unit normal formula `l = (1 / F) • (X × Y)` in isotropic coordinates. -/
theorem unitNormal_isotropic {x : (Fin 2 → ℝ) → Fin 3 → ℝ} {D : Set (Fin 2 → ℝ)}
    (hiso : IsIsotropicCoordsOn x D) {p : Fin 2 → ℝ} (hp : p ∈ D) :
    unitNormal x p =
      (1 / coeffF x p) •
        r31Cross (PseudoEuclidean.coordPartial 0 x p) (PseudoEuclidean.coordPartial 1 x p) := by
  obtain ⟨_, _, hF⟩ := hiso p hp
  rw [unitNormal_def, firstFundForm_det_isotropic hiso hp, neg_neg, Real.sqrt_sq hF.le]

/-- The adapted frame `(X, Y, l)` at `p ∈ D` is an `IsIsotropicTriple` with parameter `F`. -/
theorem isIsotropicTriple_frame {x : (Fin 2 → ℝ) → Fin 3 → ℝ} {D : Set (Fin 2 → ℝ)}
    (hiso : IsIsotropicCoordsOn x D) {p : Fin 2 → ℝ} (hp : p ∈ D) :
    IsIsotropicTriple (coeffF x p) (PseudoEuclidean.coordPartial 0 x p)
      (PseudoEuclidean.coordPartial 1 x p) (unitNormal x p) := by
  obtain ⟨hE, hG, hF⟩ := hiso p hp
  have hdet : (PseudoEuclidean.firstFundForm minkowskiR31Sign x p).det < 0 := by
    rw [firstFundForm_det_isotropic hiso hp]
    exact neg_lt_zero.mpr (sq_pos_of_pos hF)
  refine ⟨hF, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [coeffE_def] using hE
  · simpa [coeffG_def] using hG
  · rfl
  · exact r31Inner_coordPartial_unitNormal x p 0
  · exact r31Inner_coordPartial_unitNormal x p 1
  · exact r31Inner_unitNormal_self hdet
  · rw [det_tangent_unitNormal hdet, firstFundForm_det_isotropic hiso hp, neg_neg,
      Real.sqrt_sq hF.le]

/-- Gauss curvature formula `K = (M^2 - L * N) / F^2` in isotropic coordinates. -/
theorem gaussCurv_isotropic {x : (Fin 2 → ℝ) → Fin 3 → ℝ} {D : Set (Fin 2 → ℝ)}
    (hiso : IsIsotropicCoordsOn x D) {p : Fin 2 → ℝ} (hp : p ∈ D)
    (hx : ContDiffAt ℝ 2 x p) :
    gaussCurv x p = (coeffM x p ^ 2 - coeffL x p * coeffN x p) / coeffF x p ^ 2 := by
  obtain ⟨hE, hG, hF⟩ := hiso p hp
  have hdet : (PseudoEuclidean.firstFundForm minkowskiR31Sign x p).det < 0 := by
    rw [firstFundForm_det_isotropic hiso hp]
    exact neg_lt_zero.mpr (sq_pos_of_pos hF)
  rw [gaussCurv_eq hx hdet, hE, hG]
  ring

/-- Mean curvature formula `H = M / F` in isotropic coordinates. -/
theorem meanCurv_isotropic {x : (Fin 2 → ℝ) → Fin 3 → ℝ} {D : Set (Fin 2 → ℝ)}
    (hiso : IsIsotropicCoordsOn x D) {p : Fin 2 → ℝ} (hp : p ∈ D)
    (hx : ContDiffAt ℝ 2 x p) :
    meanCurv x p = coeffM x p / coeffF x p := by
  obtain ⟨hE, hG, hF⟩ := hiso p hp
  have hdet : (PseudoEuclidean.firstFundForm minkowskiR31Sign x p).det < 0 := by
    rw [firstFundForm_det_isotropic hiso hp]
    exact neg_lt_zero.mpr (sq_pos_of_pos hF)
  rw [meanCurv_eq hx hdet, hE, hG]
  have hF0 : coeffF x p ≠ 0 := hF.ne'
  field_simp [hF0]
  ring

/-- Discriminant curvature identity `H^2 - K = (L * N) / F^2` in isotropic coordinates. -/
theorem meanCurv_sq_sub_gaussCurv_isotropic {x : (Fin 2 → ℝ) → Fin 3 → ℝ} {D : Set (Fin 2 → ℝ)}
    (hiso : IsIsotropicCoordsOn x D) {p : Fin 2 → ℝ} (hp : p ∈ D)
    (hx : ContDiffAt ℝ 2 x p) :
    meanCurv x p ^ 2 - gaussCurv x p = coeffL x p * coeffN x p / coeffF x p ^ 2 := by
  rw [meanCurv_isotropic hiso hp hx, gaussCurv_isotropic hiso hp hx]
  ring

private lemma contDiffOn_r31Inner {k : WithTop ℕ∞} {D : Set (Fin 2 → ℝ)}
    {u v : (Fin 2 → ℝ) → Fin 3 → ℝ} (hu : ContDiffOn ℝ k u D) (hv : ContDiffOn ℝ k v D) :
    ContDiffOn ℝ k (fun p ↦ r31Inner (u p) (v p)) D := by
  have hcu : ∀ j : Fin 3, ContDiffOn ℝ k (fun p ↦ u p j) D := fun j ↦
    (ContinuousLinearMap.proj j : (Fin 3 → ℝ) →L[ℝ] ℝ).contDiff.comp_contDiffOn hu
  have hcv : ∀ j : Fin 3, ContDiffOn ℝ k (fun p ↦ v p j) D := fun j ↦
    (ContinuousLinearMap.proj j : (Fin 3 → ℝ) →L[ℝ] ℝ).contDiff.comp_contDiffOn hv
  have h0 : ContDiffOn ℝ k (fun p ↦ -(u p 0) * v p 0) D := (hcu 0).neg.mul (hcv 0)
  have h1 : ContDiffOn ℝ k (fun p ↦ u p 1 * v p 1) D := (hcu 1).mul (hcv 1)
  have h2 : ContDiffOn ℝ k (fun p ↦ u p 2 * v p 2) D := (hcu 2).mul (hcv 2)
  simpa only [r31Inner_apply] using (h0.add h1).add h2

private lemma contDiff_r31Cross_any (k : WithTop ℕ∞) :
    ContDiff ℝ k (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ r31Cross p.1 p.2) := by
  rw [contDiff_pi]
  intro i
  have hf1 : ∀ j : Fin 3, ContDiff ℝ k (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ p.1 j) := fun j ↦
    (ContinuousLinearMap.proj j : (Fin 3 → ℝ) →L[ℝ] ℝ).contDiff.comp contDiff_fst
  have hf2 : ∀ j : Fin 3, ContDiff ℝ k (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ p.2 j) := fun j ↦
    (ContinuousLinearMap.proj j : (Fin 3 → ℝ) →L[ℝ] ℝ).contDiff.comp contDiff_snd
  match i with
  | 0 => simpa only [r31Cross_apply_zero] using ((hf1 2).mul (hf2 1)).sub ((hf1 1).mul (hf2 2))
  | 1 => simpa only [r31Cross_apply_one] using ((hf1 2).mul (hf2 0)).sub ((hf1 0).mul (hf2 2))
  | 2 => simpa only [r31Cross_apply_two] using ((hf1 0).mul (hf2 1)).sub ((hf1 1).mul (hf2 0))

/-- Regularity propagation for `coeffF` on an isotropic surface. -/
theorem contDiffOn_coeffF {k n : WithTop ℕ∞} {x : (Fin 2 → ℝ) → Fin 3 → ℝ}
    {D : Set (Fin 2 → ℝ)} (hx : IsIsotropicSurfaceOn n x D) (hkn : k + 1 ≤ n) :
    ContDiffOn ℝ k (coeffF x) D :=
  contDiffOn_r31Inner (contDiffOn_coordPartial hx.1 hx.2.1 hkn 0)
    (contDiffOn_coordPartial hx.1 hx.2.1 hkn 1)

/-- Regularity propagation for `unitNormal` on an isotropic surface. -/
theorem contDiffOn_unitNormal {k n : WithTop ℕ∞} {x : (Fin 2 → ℝ) → Fin 3 → ℝ}
    {D : Set (Fin 2 → ℝ)} (hx : IsIsotropicSurfaceOn n x D) (hkn : k + 1 ≤ n) :
    ContDiffOn ℝ k (unitNormal x) D := by
  have hF : ContDiffOn ℝ k (fun p ↦ 1 / coeffF x p) D :=
    contDiffOn_const.div (contDiffOn_coeffF hx hkn) fun p hp ↦ (hx.2.2 p hp).2.2.ne'
  have hc : ContDiffOn ℝ k
      (fun p ↦ r31Cross (PseudoEuclidean.coordPartial 0 x p)
        (PseudoEuclidean.coordPartial 1 x p)) D :=
    (contDiff_r31Cross_any k).comp_contDiffOn
      ((contDiffOn_coordPartial hx.1 hx.2.1 hkn 0).prodMk
        (contDiffOn_coordPartial hx.1 hx.2.1 hkn 1))
  exact (hF.smul hc).congr fun p hp ↦ unitNormal_isotropic hx.2.2 hp

private lemma add_one_le_of_add_two_le {k n : WithTop ℕ∞} (h : k + 2 ≤ n) :
    k + 1 ≤ n ∧ (2 : WithTop ℕ∞) ≤ n := by
  have h12 : (1 : WithTop ℕ∞) ≤ 2 := by decide
  have hk1 : k + 1 ≤ k + 2 := add_le_add_right h12 k
  have h2k : (2 : WithTop ℕ∞) ≤ k + 2 := le_add_self
  exact ⟨hk1.trans h, h2k.trans h⟩

/-- Regularity propagation for `coeffL` on an isotropic surface. -/
theorem contDiffOn_coeffL {k n : WithTop ℕ∞} {x : (Fin 2 → ℝ) → Fin 3 → ℝ}
    {D : Set (Fin 2 → ℝ)} (hx : IsIsotropicSurfaceOn n x D) (hkn : k + 2 ≤ n) :
    ContDiffOn ℝ k (coeffL x) D :=
  contDiffOn_r31Inner (contDiffOn_secondPartial hx.1 hx.2.1 hkn 0 0)
    (contDiffOn_unitNormal hx (add_one_le_of_add_two_le hkn).1)

/-- Regularity propagation for `coeffM` on an isotropic surface. -/
theorem contDiffOn_coeffM {k n : WithTop ℕ∞} {x : (Fin 2 → ℝ) → Fin 3 → ℝ}
    {D : Set (Fin 2 → ℝ)} (hx : IsIsotropicSurfaceOn n x D) (hkn : k + 2 ≤ n) :
    ContDiffOn ℝ k (coeffM x) D :=
  contDiffOn_r31Inner (contDiffOn_secondPartial hx.1 hx.2.1 hkn 0 1)
    (contDiffOn_unitNormal hx (add_one_le_of_add_two_le hkn).1)

/-- Regularity propagation for `coeffN` on an isotropic surface. -/
theorem contDiffOn_coeffN {k n : WithTop ℕ∞} {x : (Fin 2 → ℝ) → Fin 3 → ℝ}
    {D : Set (Fin 2 → ℝ)} (hx : IsIsotropicSurfaceOn n x D) (hkn : k + 2 ≤ n) :
    ContDiffOn ℝ k (coeffN x) D :=
  contDiffOn_r31Inner (contDiffOn_secondPartial hx.1 hx.2.1 hkn 1 1)
    (contDiffOn_unitNormal hx (add_one_le_of_add_two_le hkn).1)

/-- Regularity propagation for `meanCurv` on an isotropic surface. -/
theorem contDiffOn_meanCurv {k n : WithTop ℕ∞} {x : (Fin 2 → ℝ) → Fin 3 → ℝ}
    {D : Set (Fin 2 → ℝ)} (hx : IsIsotropicSurfaceOn n x D) (hkn : k + 2 ≤ n) :
    ContDiffOn ℝ k (meanCurv x) D := by
  have hk := add_one_le_of_add_two_le hkn
  have hF : ContDiffOn ℝ k (coeffF x) D := contDiffOn_coeffF hx hk.1
  have hM : ContDiffOn ℝ k (coeffM x) D := contDiffOn_coeffM hx hkn
  refine (hM.div hF fun p hp ↦ (hx.2.2 p hp).2.2.ne').congr fun p hp ↦ ?_
  exact meanCurv_isotropic hx.2.2 hp ((hx.contDiffAt hp).of_le hk.2)

/-- Regularity propagation for `gaussCurv` on an isotropic surface. -/
theorem contDiffOn_gaussCurv {k n : WithTop ℕ∞} {x : (Fin 2 → ℝ) → Fin 3 → ℝ}
    {D : Set (Fin 2 → ℝ)} (hx : IsIsotropicSurfaceOn n x D) (hkn : k + 2 ≤ n) :
    ContDiffOn ℝ k (gaussCurv x) D := by
  have hk := add_one_le_of_add_two_le hkn
  have hF : ContDiffOn ℝ k (coeffF x) D := contDiffOn_coeffF hx hk.1
  have hL : ContDiffOn ℝ k (coeffL x) D := contDiffOn_coeffL hx hkn
  have hM : ContDiffOn ℝ k (coeffM x) D := contDiffOn_coeffM hx hkn
  have hN : ContDiffOn ℝ k (coeffN x) D := contDiffOn_coeffN hx hkn
  have hnum : ContDiffOn ℝ k (fun p ↦ coeffM x p ^ 2 - coeffL x p * coeffN x p) D :=
    (hM.pow 2).sub (hL.mul hN)
  have hden : ContDiffOn ℝ k (fun p ↦ coeffF x p ^ 2) D := hF.pow 2
  refine (hnum.div hden fun p hp ↦ pow_ne_zero 2 (hx.2.2 p hp).2.2.ne').congr fun p hp ↦ ?_
  exact gaussCurv_isotropic hx.2.2 hp ((hx.contDiffAt hp).of_le hk.2)

end IsotropicCoordinates

section FrenetAndIntegrability

private lemma differentiableAt_update_fin2 (p : Fin 2 → ℝ) (i : Fin 2) :
    DifferentiableAt ℝ (fun t : ℝ ↦ Function.update p i t) (p i) := by
  rw [differentiableAt_pi]
  intro j
  by_cases hji : j = i
  · subst hji; simp
  · simp [Function.update_of_ne hji]

private lemma differentiableAt_slice_of_contDiffOn {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {k : WithTop ℕ∞} {D : Set (Fin 2 → ℝ)} {f : (Fin 2 → ℝ) → E}
    (hD : IsOpen D) (hf : ContDiffOn ℝ k f D) (hk : (1 : WithTop ℕ∞) ≤ k)
    {p : Fin 2 → ℝ} (hp : p ∈ D) (i : Fin 2) :
    DifferentiableAt ℝ (fun t ↦ f (Function.update p i t)) (p i) := by
  have hfp : DifferentiableAt ℝ f p :=
    ((hf.contDiffAt (hD.mem_nhds hp)).of_le hk).differentiableAt one_ne_zero
  have hfp' : DifferentiableAt ℝ f (Function.update p i (p i)) := by
    rwa [Function.update_eq_self]
  exact hfp'.comp (p i) (differentiableAt_update_fin2 p i)

private lemma r31Inner_coordPartial_add_eq_zero {D : Set (Fin 2 → ℝ)}
    {u v : (Fin 2 → ℝ) → Fin 3 → ℝ} {c : ℝ} {p : Fin 2 → ℝ} (hD : IsOpen D) (hp : p ∈ D)
    (hu : ContDiffOn ℝ 1 u D) (hv : ContDiffOn ℝ 1 v D)
    (huv : ∀ q ∈ D, r31Inner (u q) (v q) = c) (i : Fin 2) :
    r31Inner (PseudoEuclidean.coordPartial i u p) (v p) +
      r31Inner (u p) (PseudoEuclidean.coordPartial i v p) = 0 := by
  have hnhds : (fun q ↦ r31Inner (u q) (v q)) =ᶠ[𝓝 p] fun _ ↦ c :=
    Filter.eventually_of_mem (hD.mem_nhds hp) huv
  have hz : PseudoEuclidean.coordPartialScalar i (fun q ↦ r31Inner (u q) (v q)) p = 0 := by
    rw [PseudoEuclidean.coordPartialScalar_congr_of_nhds hnhds,
      PseudoEuclidean.coordPartialScalar_const]
  rw [coordPartialScalar_r31Inner i (differentiableAt_slice_of_contDiffOn hD hu le_rfl hp i)
    (differentiableAt_slice_of_contDiffOn hD hv le_rfl hp i)] at hz
  exact hz

private lemma r31Inner_secondPartial_zero_X {n : WithTop ℕ∞} {x : (Fin 2 → ℝ) → Fin 3 → ℝ}
    {D : Set (Fin 2 → ℝ)} (hx : IsIsotropicSurfaceOn n x D) (hn : (2 : WithTop ℕ∞) ≤ n)
    {p : Fin 2 → ℝ} (hp : p ∈ D) (i : Fin 2) :
    r31Inner (PseudoEuclidean.secondPartial i 0 x p) (PseudoEuclidean.coordPartial 0 x p) = 0 := by
  have h12 : (1 : WithTop ℕ∞) + 1 ≤ n := by
    simpa [show (1 : WithTop ℕ∞) + 1 = 2 from rfl] using hn
  have hX : ContDiffOn ℝ 1 (PseudoEuclidean.coordPartial 0 x) D :=
    contDiffOn_coordPartial hx.1 hx.2.1 h12 0
  have hsum := r31Inner_coordPartial_add_eq_zero hx.1 hp hX hX
    (fun q hq ↦ by simpa [coeffE_def] using (hx.2.2 q hq).1) i
  rw [r31Inner_comm (PseudoEuclidean.coordPartial 0 x p)] at hsum
  rw [PseudoEuclidean.secondPartial_def]
  linarith

private lemma r31Inner_secondPartial_one_Y {n : WithTop ℕ∞} {x : (Fin 2 → ℝ) → Fin 3 → ℝ}
    {D : Set (Fin 2 → ℝ)} (hx : IsIsotropicSurfaceOn n x D) (hn : (2 : WithTop ℕ∞) ≤ n)
    {p : Fin 2 → ℝ} (hp : p ∈ D) (i : Fin 2) :
    r31Inner (PseudoEuclidean.secondPartial i 1 x p) (PseudoEuclidean.coordPartial 1 x p) = 0 := by
  have h12 : (1 : WithTop ℕ∞) + 1 ≤ n := by
    simpa [show (1 : WithTop ℕ∞) + 1 = 2 from rfl] using hn
  have hY : ContDiffOn ℝ 1 (PseudoEuclidean.coordPartial 1 x) D :=
    contDiffOn_coordPartial hx.1 hx.2.1 h12 1
  have hsum := r31Inner_coordPartial_add_eq_zero hx.1 hp hY hY
    (fun q hq ↦ by simpa [coeffG_def] using (hx.2.2 q hq).2.1) i
  rw [r31Inner_comm (PseudoEuclidean.coordPartial 1 x p)] at hsum
  rw [PseudoEuclidean.secondPartial_def]
  linarith

private lemma r31Inner_secondPartial_zero_zero_Y {n : WithTop ℕ∞} {x : (Fin 2 → ℝ) → Fin 3 → ℝ}
    {D : Set (Fin 2 → ℝ)} (hx : IsIsotropicSurfaceOn n x D) (hn : (2 : WithTop ℕ∞) ≤ n)
    {p : Fin 2 → ℝ} (hp : p ∈ D) :
    r31Inner (PseudoEuclidean.secondPartial 0 0 x p) (PseudoEuclidean.coordPartial 1 x p) =
      PseudoEuclidean.coordPartialScalar 0 (coeffF x) p := by
  have h12 : (1 : WithTop ℕ∞) + 1 ≤ n := by
    simpa [show (1 : WithTop ℕ∞) + 1 = 2 from rfl] using hn
  have hX : ContDiffOn ℝ 1 (PseudoEuclidean.coordPartial 0 x) D :=
    contDiffOn_coordPartial hx.1 hx.2.1 h12 0
  have hY : ContDiffOn ℝ 1 (PseudoEuclidean.coordPartial 1 x) D :=
    contDiffOn_coordPartial hx.1 hx.2.1 h12 1
  have hcomm : PseudoEuclidean.secondPartial 0 1 x p = PseudoEuclidean.secondPartial 1 0 x p :=
    secondPartial_comm ((hx.contDiffAt hp).of_le hn) 0 1
  have h0 : r31Inner (PseudoEuclidean.coordPartial 0 x p)
      (PseudoEuclidean.secondPartial 0 1 x p) = 0 := by
    rw [hcomm, r31Inner_comm]
    exact r31Inner_secondPartial_zero_X hx hn hp 1
  rw [show coeffF x = fun q ↦ r31Inner (PseudoEuclidean.coordPartial 0 x q)
      (PseudoEuclidean.coordPartial 1 x q) from rfl,
    coordPartialScalar_r31Inner 0 (differentiableAt_slice_of_contDiffOn hx.1 hX le_rfl hp 0)
      (differentiableAt_slice_of_contDiffOn hx.1 hY le_rfl hp 0),
    ← PseudoEuclidean.secondPartial_def, ← PseudoEuclidean.secondPartial_def, h0, add_zero]

private lemma r31Inner_secondPartial_one_one_X {n : WithTop ℕ∞} {x : (Fin 2 → ℝ) → Fin 3 → ℝ}
    {D : Set (Fin 2 → ℝ)} (hx : IsIsotropicSurfaceOn n x D) (hn : (2 : WithTop ℕ∞) ≤ n)
    {p : Fin 2 → ℝ} (hp : p ∈ D) :
    r31Inner (PseudoEuclidean.secondPartial 1 1 x p) (PseudoEuclidean.coordPartial 0 x p) =
      PseudoEuclidean.coordPartialScalar 1 (coeffF x) p := by
  have h12 : (1 : WithTop ℕ∞) + 1 ≤ n := by
    simpa [show (1 : WithTop ℕ∞) + 1 = 2 from rfl] using hn
  have hX : ContDiffOn ℝ 1 (PseudoEuclidean.coordPartial 0 x) D :=
    contDiffOn_coordPartial hx.1 hx.2.1 h12 0
  have hY : ContDiffOn ℝ 1 (PseudoEuclidean.coordPartial 1 x) D :=
    contDiffOn_coordPartial hx.1 hx.2.1 h12 1
  have hcomm : PseudoEuclidean.secondPartial 1 0 x p = PseudoEuclidean.secondPartial 0 1 x p :=
    secondPartial_comm ((hx.contDiffAt hp).of_le hn) 1 0
  have h0 : r31Inner (PseudoEuclidean.secondPartial 1 0 x p)
      (PseudoEuclidean.coordPartial 1 x p) = 0 := by
    rw [hcomm]
    exact r31Inner_secondPartial_one_Y hx hn hp 0
  rw [show coeffF x = fun q ↦ r31Inner (PseudoEuclidean.coordPartial 0 x q)
      (PseudoEuclidean.coordPartial 1 x q) from rfl,
    coordPartialScalar_r31Inner 1 (differentiableAt_slice_of_contDiffOn hx.1 hX le_rfl hp 1)
      (differentiableAt_slice_of_contDiffOn hx.1 hY le_rfl hp 1),
    ← PseudoEuclidean.secondPartial_def, ← PseudoEuclidean.secondPartial_def, h0, zero_add,
    r31Inner_comm]

/-- Frenet formula for `X_u = ∂_u ∂_u x` in isotropic coordinates: `X_u = (F_u / F) X + L l`. -/
theorem frenet_Xu {n : WithTop ℕ∞} {x : (Fin 2 → ℝ) → Fin 3 → ℝ} {D : Set (Fin 2 → ℝ)}
    (hx : IsIsotropicSurfaceOn n x D) (hn : (2 : WithTop ℕ∞) ≤ n) {p : Fin 2 → ℝ} (hp : p ∈ D) :
    PseudoEuclidean.secondPartial 0 0 x p =
      (PseudoEuclidean.coordPartialScalar 0 (coeffF x) p / coeffF x p) •
        PseudoEuclidean.coordPartial 0 x p + coeffL x p • unitNormal x p := by
  have htrip := isIsotropicTriple_frame hx.2.2 hp
  have hexp := htrip.eq_expansion (PseudoEuclidean.secondPartial 0 0 x p)
  rw [r31Inner_secondPartial_zero_zero_Y hx hn hp, r31Inner_secondPartial_zero_X hx hn hp 0,
    zero_div, zero_smul, add_zero, ← coeffL_def] at hexp
  exact hexp

/-- Frenet formula for `X_v = ∂_v ∂_u x` in isotropic coordinates: `X_v = M l`. -/
theorem frenet_Xv {n : WithTop ℕ∞} {x : (Fin 2 → ℝ) → Fin 3 → ℝ} {D : Set (Fin 2 → ℝ)}
    (hx : IsIsotropicSurfaceOn n x D) (hn : (2 : WithTop ℕ∞) ≤ n) {p : Fin 2 → ℝ} (hp : p ∈ D) :
    PseudoEuclidean.secondPartial 1 0 x p = coeffM x p • unitNormal x p := by
  have htrip := isIsotropicTriple_frame hx.2.2 hp
  have hexp := htrip.eq_expansion (PseudoEuclidean.secondPartial 1 0 x p)
  have hcomm : PseudoEuclidean.secondPartial 1 0 x p = PseudoEuclidean.secondPartial 0 1 x p :=
    secondPartial_comm ((hx.contDiffAt hp).of_le hn) 1 0
  have hY0 : r31Inner (PseudoEuclidean.secondPartial 1 0 x p)
      (PseudoEuclidean.coordPartial 1 x p) = 0 := by
    rw [hcomm]
    exact r31Inner_secondPartial_one_Y hx hn hp 0
  have hX0 := r31Inner_secondPartial_zero_X hx hn hp 1
  have hl : r31Inner (PseudoEuclidean.secondPartial 1 0 x p) (unitNormal x p) = coeffM x p := by
    rw [hcomm, ← coeffM_def]
  simp only [hY0, hX0, hl, zero_div, zero_smul, zero_add] at hexp
  exact hexp

/-- Frenet formula for `Y_u = ∂_u ∂_v x` in isotropic coordinates: `Y_u = M l`. -/
theorem frenet_Yu {n : WithTop ℕ∞} {x : (Fin 2 → ℝ) → Fin 3 → ℝ} {D : Set (Fin 2 → ℝ)}
    (hx : IsIsotropicSurfaceOn n x D) (hn : (2 : WithTop ℕ∞) ≤ n) {p : Fin 2 → ℝ} (hp : p ∈ D) :
    PseudoEuclidean.secondPartial 0 1 x p = coeffM x p • unitNormal x p := by
  rw [secondPartial_comm ((hx.contDiffAt hp).of_le hn) 0 1]
  exact frenet_Xv hx hn hp

/-- Frenet formula for `Y_v = ∂_v ∂_v x` in isotropic coordinates: `Y_v = (F_v / F) Y + N l`. -/
theorem frenet_Yv {n : WithTop ℕ∞} {x : (Fin 2 → ℝ) → Fin 3 → ℝ} {D : Set (Fin 2 → ℝ)}
    (hx : IsIsotropicSurfaceOn n x D) (hn : (2 : WithTop ℕ∞) ≤ n) {p : Fin 2 → ℝ} (hp : p ∈ D) :
    PseudoEuclidean.secondPartial 1 1 x p =
      (PseudoEuclidean.coordPartialScalar 1 (coeffF x) p / coeffF x p) •
        PseudoEuclidean.coordPartial 1 x p + coeffN x p • unitNormal x p := by
  have htrip := isIsotropicTriple_frame hx.2.2 hp
  have hexp := htrip.eq_expansion (PseudoEuclidean.secondPartial 1 1 x p)
  rw [r31Inner_secondPartial_one_Y hx hn hp 1, r31Inner_secondPartial_one_one_X hx hn hp,
    zero_div, zero_smul, zero_add, ← coeffN_def] at hexp
  exact hexp

private lemma r31Inner_coordPartial_unitNormal_self {n : WithTop ℕ∞}
    {x : (Fin 2 → ℝ) → Fin 3 → ℝ} {D : Set (Fin 2 → ℝ)} (hx : IsIsotropicSurfaceOn n x D)
    (hn : (2 : WithTop ℕ∞) ≤ n) {p : Fin 2 → ℝ} (hp : p ∈ D) (i : Fin 2) :
    r31Inner (PseudoEuclidean.coordPartial i (unitNormal x) p) (unitNormal x p) = 0 := by
  have h12 : (1 : WithTop ℕ∞) + 1 ≤ n := by
    simpa [show (1 : WithTop ℕ∞) + 1 = 2 from rfl] using hn
  have hl : ContDiffOn ℝ 1 (unitNormal x) D := contDiffOn_unitNormal hx h12
  have hnorm : ∀ q ∈ D, r31Inner (unitNormal x q) (unitNormal x q) = 1 := fun q hq ↦
    r31Inner_unitNormal_self (hx.isLorentzSurfaceOn.2.2 q hq)
  have hsum := r31Inner_coordPartial_add_eq_zero hx.1 hp hl hl hnorm i
  rw [r31Inner_comm (unitNormal x p)] at hsum
  linarith

private lemma r31Inner_coordPartial_unitNormal_tangent {n : WithTop ℕ∞}
    {x : (Fin 2 → ℝ) → Fin 3 → ℝ} {D : Set (Fin 2 → ℝ)} (hx : IsIsotropicSurfaceOn n x D)
    (hn : (2 : WithTop ℕ∞) ≤ n) {p : Fin 2 → ℝ} (hp : p ∈ D) (i j : Fin 2) :
    r31Inner (PseudoEuclidean.coordPartial i (unitNormal x) p)
      (PseudoEuclidean.coordPartial j x p) =
      -r31Inner (PseudoEuclidean.secondPartial i j x p) (unitNormal x p) := by
  have h12 : (1 : WithTop ℕ∞) + 1 ≤ n := by
    simpa [show (1 : WithTop ℕ∞) + 1 = 2 from rfl] using hn
  have hT : ContDiffOn ℝ 1 (PseudoEuclidean.coordPartial j x) D :=
    contDiffOn_coordPartial hx.1 hx.2.1 h12 j
  have hl : ContDiffOn ℝ 1 (unitNormal x) D := contDiffOn_unitNormal hx h12
  have hsum := r31Inner_coordPartial_add_eq_zero hx.1 hp hT hl
    (fun q _ ↦ r31Inner_coordPartial_unitNormal x q j) i
  rw [← PseudoEuclidean.secondPartial_def, r31Inner_comm (PseudoEuclidean.coordPartial j x p)]
    at hsum
  linarith

/-- Frenet formula for `l_u = ∂_u l` in isotropic coordinates:
`l_u = -(M / F) X - (L / F) Y`. -/
theorem frenet_lu {n : WithTop ℕ∞} {x : (Fin 2 → ℝ) → Fin 3 → ℝ} {D : Set (Fin 2 → ℝ)}
    (hx : IsIsotropicSurfaceOn n x D) (hn : (2 : WithTop ℕ∞) ≤ n) {p : Fin 2 → ℝ} (hp : p ∈ D) :
    PseudoEuclidean.coordPartial 0 (unitNormal x) p =
      -(coeffM x p / coeffF x p) • PseudoEuclidean.coordPartial 0 x p -
        (coeffL x p / coeffF x p) • PseudoEuclidean.coordPartial 1 x p := by
  have htrip := isIsotropicTriple_frame hx.2.2 hp
  have hexp := htrip.eq_expansion (PseudoEuclidean.coordPartial 0 (unitNormal x) p)
  have hY := r31Inner_coordPartial_unitNormal_tangent hx hn hp 0 1
  have hX := r31Inner_coordPartial_unitNormal_tangent hx hn hp 0 0
  have hl := r31Inner_coordPartial_unitNormal_self hx hn hp 0
  rw [← coeffM_def] at hY
  rw [← coeffL_def] at hX
  rw [hY, hX, hl, zero_smul, add_zero, neg_div, neg_div] at hexp
  rw [hexp, sub_eq_add_neg, ← neg_smul]

/-- Frenet formula for `l_v = ∂_v l` in isotropic coordinates:
`l_v = -(N / F) X - (M / F) Y`. -/
theorem frenet_lv {n : WithTop ℕ∞} {x : (Fin 2 → ℝ) → Fin 3 → ℝ} {D : Set (Fin 2 → ℝ)}
    (hx : IsIsotropicSurfaceOn n x D) (hn : (2 : WithTop ℕ∞) ≤ n) {p : Fin 2 → ℝ} (hp : p ∈ D) :
    PseudoEuclidean.coordPartial 1 (unitNormal x) p =
      -(coeffN x p / coeffF x p) • PseudoEuclidean.coordPartial 0 x p -
        (coeffM x p / coeffF x p) • PseudoEuclidean.coordPartial 1 x p := by
  have htrip := isIsotropicTriple_frame hx.2.2 hp
  have hexp := htrip.eq_expansion (PseudoEuclidean.coordPartial 1 (unitNormal x) p)
  have hY := r31Inner_coordPartial_unitNormal_tangent hx hn hp 1 1
  have hX := r31Inner_coordPartial_unitNormal_tangent hx hn hp 1 0
  have hl := r31Inner_coordPartial_unitNormal_self hx hn hp 1
  rw [← coeffN_def] at hY
  rw [secondPartial_comm ((hx.contDiffAt hp).of_le hn) 1 0, ← coeffM_def] at hX
  rw [hY, hX, hl, zero_smul, add_zero, neg_div, neg_div] at hexp
  rw [hexp, sub_eq_add_neg, ← neg_smul]

/-- Gauss equation `(F F_{uv} - F_u F_v) / F = L N - M^2` on `D` in isotropic coordinates. -/
def SatisfiesGaussEqOn (F L M N : (Fin 2 → ℝ) → ℝ) (D : Set (Fin 2 → ℝ)) : Prop :=
  ∀ p ∈ D,
    (F p * PseudoEuclidean.coordPartialScalar 1 (PseudoEuclidean.coordPartialScalar 0 F) p -
      PseudoEuclidean.coordPartialScalar 0 F p * PseudoEuclidean.coordPartialScalar 1 F p) / F p =
      L p * N p - M p ^ 2

/-- Definitional unfolding of `SatisfiesGaussEqOn`. -/
theorem satisfiesGaussEqOn_def (F L M N : (Fin 2 → ℝ) → ℝ) (D : Set (Fin 2 → ℝ)) :
    SatisfiesGaussEqOn F L M N D =
      (∀ p ∈ D,
        (F p * PseudoEuclidean.coordPartialScalar 1 (PseudoEuclidean.coordPartialScalar 0 F) p -
          PseudoEuclidean.coordPartialScalar 0 F p * PseudoEuclidean.coordPartialScalar 1 F p) /
          F p = L p * N p - M p ^ 2) := rfl

/-- Equivalence unfolding `SatisfiesGaussEqOn`. -/
@[simp, grind =]
theorem satisfiesGaussEqOn_iff {F L M N : (Fin 2 → ℝ) → ℝ} {D : Set (Fin 2 → ℝ)} :
    SatisfiesGaussEqOn F L M N D ↔
      ∀ p ∈ D,
        (F p * PseudoEuclidean.coordPartialScalar 1 (PseudoEuclidean.coordPartialScalar 0 F) p -
          PseudoEuclidean.coordPartialScalar 0 F p * PseudoEuclidean.coordPartialScalar 1 F p) /
          F p = L p * N p - M p ^ 2 := Iff.rfl

/-- Antitonicity of `SatisfiesGaussEqOn` under subset inclusion. -/
theorem SatisfiesGaussEqOn.mono {F L M N : (Fin 2 → ℝ) → ℝ} {D D' : Set (Fin 2 → ℝ)}
    (h : SatisfiesGaussEqOn F L M N D) (hsub : D' ⊆ D) : SatisfiesGaussEqOn F L M N D' :=
  fun p hp ↦ h p (hsub hp)

/-- Codazzi equations `L_v = F (M / F)_u` and `N_u = F (M / F)_v` on `D` in isotropic
coordinates. -/
def SatisfiesCodazziEqOn (F L M N : (Fin 2 → ℝ) → ℝ) (D : Set (Fin 2 → ℝ)) : Prop :=
  ∀ p ∈ D,
    PseudoEuclidean.coordPartialScalar 1 L p =
        F p * PseudoEuclidean.coordPartialScalar 0 (fun q ↦ M q / F q) p ∧
      PseudoEuclidean.coordPartialScalar 0 N p =
        F p * PseudoEuclidean.coordPartialScalar 1 (fun q ↦ M q / F q) p

/-- Definitional unfolding of `SatisfiesCodazziEqOn`. -/
theorem satisfiesCodazziEqOn_def (F L M N : (Fin 2 → ℝ) → ℝ) (D : Set (Fin 2 → ℝ)) :
    SatisfiesCodazziEqOn F L M N D =
      (∀ p ∈ D,
        PseudoEuclidean.coordPartialScalar 1 L p =
            F p * PseudoEuclidean.coordPartialScalar 0 (fun q ↦ M q / F q) p ∧
          PseudoEuclidean.coordPartialScalar 0 N p =
            F p * PseudoEuclidean.coordPartialScalar 1 (fun q ↦ M q / F q) p) := rfl

/-- Equivalence unfolding `SatisfiesCodazziEqOn`. -/
@[simp, grind =]
theorem satisfiesCodazziEqOn_iff {F L M N : (Fin 2 → ℝ) → ℝ} {D : Set (Fin 2 → ℝ)} :
    SatisfiesCodazziEqOn F L M N D ↔
      ∀ p ∈ D,
        PseudoEuclidean.coordPartialScalar 1 L p =
            F p * PseudoEuclidean.coordPartialScalar 0 (fun q ↦ M q / F q) p ∧
          PseudoEuclidean.coordPartialScalar 0 N p =
            F p * PseudoEuclidean.coordPartialScalar 1 (fun q ↦ M q / F q) p := Iff.rfl

/-- Antitonicity of `SatisfiesCodazziEqOn` under subset inclusion. -/
theorem SatisfiesCodazziEqOn.mono {F L M N : (Fin 2 → ℝ) → ℝ} {D D' : Set (Fin 2 → ℝ)}
    (h : SatisfiesCodazziEqOn F L M N D) (hsub : D' ⊆ D) : SatisfiesCodazziEqOn F L M N D' :=
  fun p hp ↦ h p (hsub hp)

private lemma coordPartial_smul_fun (i : Fin 2) {a : (Fin 2 → ℝ) → ℝ}
    {u : (Fin 2 → ℝ) → Fin 3 → ℝ} {p : Fin 2 → ℝ}
    (ha : DifferentiableAt ℝ (fun t ↦ a (Function.update p i t)) (p i))
    (hu : DifferentiableAt ℝ (fun t ↦ u (Function.update p i t)) (p i)) :
    PseudoEuclidean.coordPartial i (fun q ↦ a q • u q) p =
      PseudoEuclidean.coordPartialScalar i a p • u p +
        a p • PseudoEuclidean.coordPartial i u p := by
  have hd := ha.hasDerivAt.smul hu.hasDerivAt
  rw [Function.update_eq_self] at hd
  rw [hd.coordPartial_eq, PseudoEuclidean.coordPartialScalar_def, PseudoEuclidean.coordPartial_def,
    add_comm]

private lemma coordPartialScalar_div_fun (i : Fin 2) {f g : (Fin 2 → ℝ) → ℝ} {p : Fin 2 → ℝ}
    (hf : DifferentiableAt ℝ (fun t ↦ f (Function.update p i t)) (p i))
    (hg : DifferentiableAt ℝ (fun t ↦ g (Function.update p i t)) (p i)) (hg0 : g p ≠ 0) :
    PseudoEuclidean.coordPartialScalar i (fun q ↦ f q / g q) p =
      (PseudoEuclidean.coordPartialScalar i f p * g p -
        f p * PseudoEuclidean.coordPartialScalar i g p) / g p ^ 2 := by
  have hg0' : g (Function.update p i (p i)) ≠ 0 := by rwa [Function.update_eq_self]
  have hd := hf.hasDerivAt.fun_div hg.hasDerivAt hg0'
  rw [Function.update_eq_self] at hd
  exact hd.coordPartialScalar_eq

private lemma deriv_diag_eq {n : WithTop ℕ∞} {x : (Fin 2 → ℝ) → Fin 3 → ℝ} {D : Set (Fin 2 → ℝ)}
    (hx : IsIsotropicSurfaceOn n x D) (hn : (3 : WithTop ℕ∞) ≤ n) {p : Fin 2 → ℝ} (hp : p ∈ D)
    (i j : Fin 2) {c : (Fin 2 → ℝ) → ℝ} (hc : ContDiffOn ℝ 1 c D)
    (hfrenet : ∀ q ∈ D, PseudoEuclidean.secondPartial i i x q =
      (PseudoEuclidean.coordPartialScalar i (coeffF x) q / coeffF x q) •
        PseudoEuclidean.coordPartial i x q + c q • unitNormal x q) :
    PseudoEuclidean.coordPartial j
        (PseudoEuclidean.coordPartial i (PseudoEuclidean.coordPartial i x)) p =
      PseudoEuclidean.coordPartialScalar j
          (fun q ↦ PseudoEuclidean.coordPartialScalar i (coeffF x) q / coeffF x q) p •
          PseudoEuclidean.coordPartial i x p +
        (PseudoEuclidean.coordPartialScalar i (coeffF x) p / coeffF x p) •
          PseudoEuclidean.secondPartial j i x p +
        (PseudoEuclidean.coordPartialScalar j c p • unitNormal x p +
          c p • PseudoEuclidean.coordPartial j (unitNormal x) p) := by
  have h21 : (2 : WithTop ℕ∞) + 1 ≤ n := by
    simpa [show (2 : WithTop ℕ∞) + 1 = 3 from rfl] using hn
  have hF : ContDiffOn ℝ 2 (coeffF x) D := contDiffOn_coeffF hx h21
  have hFi : ContDiffOn ℝ 1 (PseudoEuclidean.coordPartialScalar i (coeffF x)) D :=
    contDiffOn_coordPartialScalar hx.1 hF (by decide) i
  have hFiF : ContDiffOn ℝ 1
      (fun q ↦ PseudoEuclidean.coordPartialScalar i (coeffF x) q / coeffF x q) D :=
    hFi.div (hF.of_le (by decide)) fun q hq ↦ (hx.2.2 q hq).2.2.ne'
  have hT : ContDiffOn ℝ 1 (PseudoEuclidean.coordPartial i x) D :=
    contDiffOn_coordPartial hx.1 hx.2.1 (le_trans (by decide) hn) i
  have hl : ContDiffOn ℝ 1 (unitNormal x) D :=
    contDiffOn_unitNormal hx (le_trans (by decide) hn)
  have hnhds : PseudoEuclidean.coordPartial i (PseudoEuclidean.coordPartial i x) =ᶠ[𝓝 p]
      fun q ↦ (PseudoEuclidean.coordPartialScalar i (coeffF x) q / coeffF x q) •
          PseudoEuclidean.coordPartial i x q + c q • unitNormal x q :=
    Filter.eventually_of_mem (hx.1.mem_nhds hp) fun q hq ↦ by
      rw [← PseudoEuclidean.secondPartial_def]
      exact hfrenet q hq
  rw [PseudoEuclidean.coordPartial_congr_of_nhds hnhds]
  have hd1 : DifferentiableAt ℝ (fun t ↦
      (PseudoEuclidean.coordPartialScalar i (coeffF x) (Function.update p j t) /
        coeffF x (Function.update p j t)) •
        PseudoEuclidean.coordPartial i x (Function.update p j t)) (p j) :=
    (differentiableAt_slice_of_contDiffOn hx.1 hFiF le_rfl hp j).smul
      (differentiableAt_slice_of_contDiffOn hx.1 hT le_rfl hp j)
  have hd2 : DifferentiableAt ℝ (fun t ↦
      c (Function.update p j t) • unitNormal x (Function.update p j t)) (p j) :=
    (differentiableAt_slice_of_contDiffOn hx.1 hc le_rfl hp j).smul
      (differentiableAt_slice_of_contDiffOn hx.1 hl le_rfl hp j)
  rw [PseudoEuclidean.coordPartial_add hd1 hd2,
    coordPartial_smul_fun j (differentiableAt_slice_of_contDiffOn hx.1 hFiF le_rfl hp j)
      (differentiableAt_slice_of_contDiffOn hx.1 hT le_rfl hp j),
    coordPartial_smul_fun j (differentiableAt_slice_of_contDiffOn hx.1 hc le_rfl hp j)
      (differentiableAt_slice_of_contDiffOn hx.1 hl le_rfl hp j),
    ← PseudoEuclidean.secondPartial_def]

private lemma deriv_mixed_eq {n : WithTop ℕ∞} {x : (Fin 2 → ℝ) → Fin 3 → ℝ} {D : Set (Fin 2 → ℝ)}
    (hx : IsIsotropicSurfaceOn n x D) (hn : (3 : WithTop ℕ∞) ≤ n) {p : Fin 2 → ℝ} (hp : p ∈ D)
    (i j : Fin 2)
    (hfrenet : ∀ q ∈ D, PseudoEuclidean.secondPartial i j x q = coeffM x q • unitNormal x q) :
    PseudoEuclidean.coordPartial j
        (PseudoEuclidean.coordPartial i (PseudoEuclidean.coordPartial j x)) p =
      PseudoEuclidean.coordPartialScalar j (coeffM x) p • unitNormal x p +
        coeffM x p • PseudoEuclidean.coordPartial j (unitNormal x) p := by
  have h13 : (1 : WithTop ℕ∞) + 2 ≤ n := by
    simpa [show (1 : WithTop ℕ∞) + 2 = 3 from rfl] using hn
  have hM : ContDiffOn ℝ 1 (coeffM x) D := contDiffOn_coeffM hx h13
  have hl : ContDiffOn ℝ 1 (unitNormal x) D :=
    contDiffOn_unitNormal hx (le_trans (by decide) hn)
  have hnhds : PseudoEuclidean.coordPartial i (PseudoEuclidean.coordPartial j x) =ᶠ[𝓝 p]
      fun q ↦ coeffM x q • unitNormal x q :=
    Filter.eventually_of_mem (hx.1.mem_nhds hp) fun q hq ↦ by
      rw [← PseudoEuclidean.secondPartial_def]
      exact hfrenet q hq
  rw [PseudoEuclidean.coordPartial_congr_of_nhds hnhds]
  exact coordPartial_smul_fun j (differentiableAt_slice_of_contDiffOn hx.1 hM le_rfl hp j)
    (differentiableAt_slice_of_contDiffOn hx.1 hl le_rfl hp j)

/-- The Gauss equation holds on `D` for every `C^3` isotropic Lorentz surface. -/
theorem satisfiesGaussEqOn_of_isotropic {n : WithTop ℕ∞} {x : (Fin 2 → ℝ) → Fin 3 → ℝ}
    {D : Set (Fin 2 → ℝ)} (hx : IsIsotropicSurfaceOn n x D) (hn : (3 : WithTop ℕ∞) ≤ n) :
    SatisfiesGaussEqOn (coeffF x) (coeffL x) (coeffM x) (coeffN x) D := by
  intro p hp
  have hn2 : (2 : WithTop ℕ∞) ≤ n := le_trans (by decide) hn
  have h13 : (1 : WithTop ℕ∞) + 2 ≤ n := by
    simpa [show (1 : WithTop ℕ∞) + 2 = 3 from rfl] using hn
  have h21 : (2 : WithTop ℕ∞) + 1 ≤ n := by
    simpa [show (2 : WithTop ℕ∞) + 1 = 3 from rfl] using hn
  have hX2 : ContDiffOn ℝ 2 (PseudoEuclidean.coordPartial 0 x) D :=
    contDiffOn_coordPartial hx.1 hx.2.1 h21 0
  have hcomm :
      PseudoEuclidean.coordPartial 1
          (PseudoEuclidean.coordPartial 0 (PseudoEuclidean.coordPartial 0 x)) p =
        PseudoEuclidean.coordPartial 0
          (PseudoEuclidean.coordPartial 1 (PseudoEuclidean.coordPartial 0 x)) p := by
    simpa [PseudoEuclidean.secondPartial_def] using
      secondPartial_comm (hX2.contDiffAt (hx.1.mem_nhds hp)) 1 0
  have hdot := congr_arg (fun w ↦ r31Inner w (PseudoEuclidean.coordPartial 1 x p)) hcomm
  rw [deriv_diag_eq hx hn hp 0 1 (contDiffOn_coeffL hx h13) (fun _ hq ↦ frenet_Xu hx hn2 hq),
    deriv_mixed_eq hx hn hp 1 0 (fun _ hq ↦ frenet_Xv hx hn2 hq)] at hdot
  have hF : ContDiffOn ℝ 2 (coeffF x) D := contDiffOn_coeffF hx h21
  have hFu : ContDiffOn ℝ 1 (PseudoEuclidean.coordPartialScalar 0 (coeffF x)) D :=
    contDiffOn_coordPartialScalar hx.1 hF (by decide) 0
  have hF0 : coeffF x p ≠ 0 := (hx.2.2 p hp).2.2.ne'
  have hdiv :
      PseudoEuclidean.coordPartialScalar 1
          (fun q ↦ PseudoEuclidean.coordPartialScalar 0 (coeffF x) q / coeffF x q) p =
        (PseudoEuclidean.coordPartialScalar 1
            (PseudoEuclidean.coordPartialScalar 0 (coeffF x)) p * coeffF x p -
          PseudoEuclidean.coordPartialScalar 0 (coeffF x) p *
            PseudoEuclidean.coordPartialScalar 1 (coeffF x) p) / coeffF x p ^ 2 :=
    coordPartialScalar_div_fun 1 (differentiableAt_slice_of_contDiffOn hx.1 hFu le_rfl hp 1)
      (differentiableAt_slice_of_contDiffOn hx.1 (hF.of_le (by decide)) le_rfl hp 1) hF0
  have hXY : r31Inner (PseudoEuclidean.coordPartial 0 x p)
      (PseudoEuclidean.coordPartial 1 x p) = coeffF x p := rfl
  have hlY : r31Inner (unitNormal x p) (PseudoEuclidean.coordPartial 1 x p) = 0 := by
    rw [r31Inner_comm]; exact r31Inner_coordPartial_unitNormal x p 1
  have hYY : r31Inner (PseudoEuclidean.coordPartial 1 x p)
      (PseudoEuclidean.coordPartial 1 x p) = 0 := by
    simpa [coeffG_def] using (hx.2.2 p hp).2.1
  rw [frenet_Xv hx hn2 hp, frenet_lv hx hn2 hp, frenet_lu hx hn2 hp] at hdot
  simp only [r31Inner_add_left, r31Inner_sub_left, r31Inner_smul_left, hXY, hlY, hYY,
    mul_zero, add_zero, zero_add, sub_zero] at hdot
  rw [hdiv] at hdot
  field_simp [hF0] at hdot ⊢
  linarith

/-- The Codazzi equations hold on `D` for every `C^3` isotropic Lorentz surface. -/
theorem satisfiesCodazziEqOn_of_isotropic {n : WithTop ℕ∞} {x : (Fin 2 → ℝ) → Fin 3 → ℝ}
    {D : Set (Fin 2 → ℝ)} (hx : IsIsotropicSurfaceOn n x D) (hn : (3 : WithTop ℕ∞) ≤ n) :
    SatisfiesCodazziEqOn (coeffF x) (coeffL x) (coeffM x) (coeffN x) D := by
  intro p hp
  have hn2 : (2 : WithTop ℕ∞) ≤ n := le_trans (by decide) hn
  have h21 : (2 : WithTop ℕ∞) + 1 ≤ n := by
    simpa [show (2 : WithTop ℕ∞) + 1 = 3 from rfl] using hn
  have h13 : (1 : WithTop ℕ∞) + 2 ≤ n := by
    simpa [show (1 : WithTop ℕ∞) + 2 = 3 from rfl] using hn
  have hF : ContDiffOn ℝ 2 (coeffF x) D := contDiffOn_coeffF hx h21
  have hM : ContDiffOn ℝ 1 (coeffM x) D := contDiffOn_coeffM hx h13
  have hF0 : coeffF x p ≠ 0 := (hx.2.2 p hp).2.2.ne'
  have hdetp : (PseudoEuclidean.firstFundForm minkowskiR31Sign x p).det < 0 :=
    hx.isLorentzSurfaceOn.2.2 p hp
  have hXl : r31Inner (PseudoEuclidean.coordPartial 0 x p) (unitNormal x p) = 0 :=
    r31Inner_coordPartial_unitNormal x p 0
  have hYl : r31Inner (PseudoEuclidean.coordPartial 1 x p) (unitNormal x p) = 0 :=
    r31Inner_coordPartial_unitNormal x p 1
  have hll : r31Inner (unitNormal x p) (unitNormal x p) = 1 := r31Inner_unitNormal_self hdetp
  have hlu_l := r31Inner_coordPartial_unitNormal_self hx hn2 hp 0
  have hlv_l := r31Inner_coordPartial_unitNormal_self hx hn2 hp 1
  refine ⟨?_, ?_⟩
  · have hX2 : ContDiffOn ℝ 2 (PseudoEuclidean.coordPartial 0 x) D :=
      contDiffOn_coordPartial hx.1 hx.2.1 h21 0
    have hcomm :
        PseudoEuclidean.coordPartial 1
            (PseudoEuclidean.coordPartial 0 (PseudoEuclidean.coordPartial 0 x)) p =
          PseudoEuclidean.coordPartial 0
            (PseudoEuclidean.coordPartial 1 (PseudoEuclidean.coordPartial 0 x)) p := by
      simpa [PseudoEuclidean.secondPartial_def] using
        secondPartial_comm (hX2.contDiffAt (hx.1.mem_nhds hp)) 1 0
    have hdot := congr_arg (fun w ↦ r31Inner w (unitNormal x p)) hcomm
    rw [deriv_diag_eq hx hn hp 0 1 (contDiffOn_coeffL hx h13) (fun _ hq ↦ frenet_Xu hx hn2 hq),
      deriv_mixed_eq hx hn hp 1 0 (fun _ hq ↦ frenet_Xv hx hn2 hq), frenet_Xv hx hn2 hp] at hdot
    simp only [r31Inner_add_left, r31Inner_smul_left, hXl, hll, hlu_l, hlv_l,
      mul_zero, zero_add, mul_one, add_zero] at hdot
    have hdiv := coordPartialScalar_div_fun 0
      (differentiableAt_slice_of_contDiffOn hx.1 hM le_rfl hp 0)
      (differentiableAt_slice_of_contDiffOn hx.1 (hF.of_le (by decide)) le_rfl hp 0) hF0
    rw [hdiv]
    field_simp [hF0] at hdot ⊢
    linarith
  · have hY2 : ContDiffOn ℝ 2 (PseudoEuclidean.coordPartial 1 x) D :=
      contDiffOn_coordPartial hx.1 hx.2.1 h21 1
    have hcomm :
        PseudoEuclidean.coordPartial 0
            (PseudoEuclidean.coordPartial 1 (PseudoEuclidean.coordPartial 1 x)) p =
          PseudoEuclidean.coordPartial 1
            (PseudoEuclidean.coordPartial 0 (PseudoEuclidean.coordPartial 1 x)) p := by
      simpa [PseudoEuclidean.secondPartial_def] using
        secondPartial_comm (hY2.contDiffAt (hx.1.mem_nhds hp)) 0 1
    have hdot := congr_arg (fun w ↦ r31Inner w (unitNormal x p)) hcomm
    rw [deriv_diag_eq hx hn hp 1 0 (contDiffOn_coeffN hx h13) (fun _ hq ↦ frenet_Yv hx hn2 hq),
      deriv_mixed_eq hx hn hp 0 1 (fun _ hq ↦ frenet_Yu hx hn2 hq), frenet_Yu hx hn2 hp] at hdot
    simp only [r31Inner_add_left, r31Inner_smul_left, hYl, hll, hlu_l, hlv_l,
      mul_zero, zero_add, mul_one, add_zero] at hdot
    have hdiv := coordPartialScalar_div_fun 1
      (differentiableAt_slice_of_contDiffOn hx.1 hM le_rfl hp 1)
      (differentiableAt_slice_of_contDiffOn hx.1 (hF.of_le (by decide)) le_rfl hp 1) hF0
    rw [hdiv]
    field_simp [hF0] at hdot ⊢
    linarith

/-- Theorema Egregium in isotropic coordinates: `K = -(1 / F) * ∂_v ∂_u (log F)`. -/
theorem theorema_egregium_isotropic {n : WithTop ℕ∞} {x : (Fin 2 → ℝ) → Fin 3 → ℝ}
    {D : Set (Fin 2 → ℝ)} (hx : IsIsotropicSurfaceOn n x D) (hn : (3 : WithTop ℕ∞) ≤ n) :
    ∀ p ∈ D,
      gaussCurv x p =
        -(1 / coeffF x p) *
          PseudoEuclidean.coordPartialScalar 1
            (PseudoEuclidean.coordPartialScalar 0 (fun q ↦ Real.log (coeffF x q))) p := by
  intro p hp
  have hn2 : (2 : WithTop ℕ∞) ≤ n := le_trans (by decide) hn
  have h21 : (2 : WithTop ℕ∞) + 1 ≤ n := by
    simpa [show (2 : WithTop ℕ∞) + 1 = 3 from rfl] using hn
  have hF : ContDiffOn ℝ 2 (coeffF x) D := contDiffOn_coeffF hx h21
  have hFu : ContDiffOn ℝ 1 (PseudoEuclidean.coordPartialScalar 0 (coeffF x)) D :=
    contDiffOn_coordPartialScalar hx.1 hF (by decide) 0
  have hnhds : PseudoEuclidean.coordPartialScalar 0 (fun q ↦ Real.log (coeffF x q)) =ᶠ[𝓝 p]
      fun q ↦ PseudoEuclidean.coordPartialScalar 0 (coeffF x) q / coeffF x q := by
    refine Filter.eventually_of_mem (hx.1.mem_nhds hp) fun q hq ↦ ?_
    have hFq0 : coeffF x q ≠ 0 := (hx.2.2 q hq).2.2.ne'
    have hFq0' : coeffF x (Function.update q 0 (q 0)) ≠ 0 := by rwa [Function.update_eq_self]
    have hd := (differentiableAt_slice_of_contDiffOn hx.1 (hF.of_le (by decide)) le_rfl hq 0)
      |>.hasDerivAt.log hFq0'
    rw [Function.update_eq_self] at hd
    exact hd.coordPartialScalar_eq
  rw [PseudoEuclidean.coordPartialScalar_congr_of_nhds hnhds]
  have hF0 : coeffF x p ≠ 0 := (hx.2.2 p hp).2.2.ne'
  rw [coordPartialScalar_div_fun 1 (differentiableAt_slice_of_contDiffOn hx.1 hFu le_rfl hp 1)
    (differentiableAt_slice_of_contDiffOn hx.1 (hF.of_le (by decide)) le_rfl hp 1) hF0]
  have hgauss := satisfiesGaussEqOn_of_isotropic hx hn p hp
  have hK := gaussCurv_isotropic hx.2.2 hp ((hx.contDiffAt hp).of_le hn2)
  rw [hK]
  field_simp [hF0] at hgauss ⊢
  linarith

end FrenetAndIntegrability

section LorentzMotionTransformations

private lemma differentiableAt_lorentzAffine_iff {A : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)}
    (hA : IsLorentzLinear A) (b : Fin 3 → ℝ) (γ : ℝ → Fin 3 → ℝ) (t₀ : ℝ) :
    DifferentiableAt ℝ (fun t ↦ A (γ t) + b) t₀ ↔ DifferentiableAt ℝ γ t₀ := by
  obtain ⟨B, _, _, hBA, _⟩ := exists_inv_of_isLorentzLinear hA
  let LA : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) := ⟨A, A.continuous_of_finiteDimensional⟩
  let LB : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) := ⟨B, B.continuous_of_finiteDimensional⟩
  refine ⟨fun h ↦ ?_, fun h ↦ (LA.differentiableAt.comp t₀ h).add_const b⟩
  have heq : γ = fun t ↦ LB ((A (γ t) + b) - b) := by
    ext t i
    have hpt : B (A (γ t)) = γ t := DFunLike.congr_fun hBA (γ t)
    change γ t i = B ((A (γ t) + b) - b) i
    rw [add_sub_cancel_right, hpt]
  rw [heq]
  exact LB.differentiableAt.comp t₀ (h.sub_const b)

/-- Coordinate partial derivatives are equivariant under composition with an affine Lorentz
motion `Φ v = A v + b`. -/
theorem coordPartial_comp_lorentzLinear {d : ℕ} (i : Fin d)
    {Φ : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {A : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)} {b : Fin 3 → ℝ}
    (hA : IsLorentzLinear A) (hΦ : ∀ v, Φ v = A v + b)
    (x : (Fin d → ℝ) → Fin 3 → ℝ) (p : Fin d → ℝ) :
    PseudoEuclidean.coordPartial i (Φ ∘ x) p = A (PseudoEuclidean.coordPartial i x p) := by
  rw [PseudoEuclidean.coordPartial_def, PseudoEuclidean.coordPartial_def]
  have hfn : (fun t ↦ (Φ ∘ x) (Function.update p i t)) =
      fun t ↦ A (x (Function.update p i t)) + b := funext fun t ↦ hΦ _
  rw [hfn]
  by_cases hd : DifferentiableAt ℝ (fun t ↦ x (Function.update p i t)) (p i)
  · let LA : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) := ⟨A, A.continuous_of_finiteDimensional⟩
    have hderiv : HasDerivAt (fun t ↦ LA (x (Function.update p i t)) + b)
        (LA (deriv (fun t ↦ x (Function.update p i t)) (p i))) (p i) :=
      (LA.hasFDerivAt.comp_hasDerivAt (p i) hd.hasDerivAt).add_const b
    exact hderiv.deriv
  · have hnd : ¬ DifferentiableAt ℝ (fun t ↦ A (x (Function.update p i t)) + b) (p i) := by
      rwa [differentiableAt_lorentzAffine_iff hA b]
    rw [deriv_zero_of_not_differentiableAt hd, deriv_zero_of_not_differentiableAt hnd, map_zero]

/-- Second coordinate partial derivatives are equivariant under composition with an affine Lorentz
motion `Φ v = A v + b`. -/
theorem secondPartial_comp_lorentzLinear {d : ℕ} (i j : Fin d)
    {Φ : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {A : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)} {b : Fin 3 → ℝ}
    (hA : IsLorentzLinear A) (hΦ : ∀ v, Φ v = A v + b)
    (x : (Fin d → ℝ) → Fin 3 → ℝ) (p : Fin d → ℝ) :
    PseudoEuclidean.secondPartial i j (Φ ∘ x) p = A (PseudoEuclidean.secondPartial i j x p) := by
  rw [PseudoEuclidean.secondPartial_def, PseudoEuclidean.secondPartial_def]
  have hfn : PseudoEuclidean.coordPartial j (Φ ∘ x) =
      fun q ↦ A (PseudoEuclidean.coordPartial j x q) + 0 :=
    funext fun q ↦ by rw [coordPartial_comp_lorentzLinear j hA hΦ, add_zero]
  rw [hfn]
  exact coordPartial_comp_lorentzLinear i hA (fun _ ↦ rfl) (PseudoEuclidean.coordPartial j x) p

private lemma contDiff_top_of_isLorentzMotion {Φ : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    (hΦ : IsLorentzMotion Φ) : ContDiff ℝ ⊤ Φ := by
  obtain ⟨A, b, _, hmap⟩ := hΦ
  let LA : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) := ⟨A, A.continuous_of_finiteDimensional⟩
  have hfn : Φ = fun p ↦ LA p + b := funext hmap
  rw [hfn]
  exact LA.contDiff.add contDiff_const

/-- Invariance of the first fundamental form matrix under any Lorentz motion. -/
theorem firstFundForm_comp_lorentzMotion {Φ : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    (hΦ : IsLorentzMotion Φ) (x : (Fin 2 → ℝ) → Fin 3 → ℝ) (p : Fin 2 → ℝ) :
    PseudoEuclidean.firstFundForm minkowskiR31Sign (Φ ∘ x) p =
      PseudoEuclidean.firstFundForm minkowskiR31Sign x p := by
  obtain ⟨A, b, hA, hmap⟩ := hΦ
  ext i j
  rw [PseudoEuclidean.firstFundForm_apply, PseudoEuclidean.firstFundForm_apply,
    ← r31Inner_def, ← r31Inner_def, coordPartial_comp_lorentzLinear i hA hmap,
    coordPartial_comp_lorentzLinear j hA hmap, hA]

/-- Invariance of `coeffE` under any Lorentz motion. -/
theorem coeffE_comp_lorentzMotion {Φ : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    (hΦ : IsLorentzMotion Φ) (x : (Fin 2 → ℝ) → Fin 3 → ℝ) (p : Fin 2 → ℝ) :
    coeffE (Φ ∘ x) p = coeffE x p := by
  rw [coeffE_eq_firstFundForm, coeffE_eq_firstFundForm, firstFundForm_comp_lorentzMotion hΦ]

/-- Invariance of `coeffF` under any Lorentz motion. -/
theorem coeffF_comp_lorentzMotion {Φ : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    (hΦ : IsLorentzMotion Φ) (x : (Fin 2 → ℝ) → Fin 3 → ℝ) (p : Fin 2 → ℝ) :
    coeffF (Φ ∘ x) p = coeffF x p := by
  rw [coeffF_eq_firstFundForm, coeffF_eq_firstFundForm, firstFundForm_comp_lorentzMotion hΦ]

/-- Invariance of `coeffG` under any Lorentz motion. -/
theorem coeffG_comp_lorentzMotion {Φ : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    (hΦ : IsLorentzMotion Φ) (x : (Fin 2 → ℝ) → Fin 3 → ℝ) (p : Fin 2 → ℝ) :
    coeffG (Φ ∘ x) p = coeffG x p := by
  rw [coeffG_eq_firstFundForm, coeffG_eq_firstFundForm, firstFundForm_comp_lorentzMotion hΦ]

/-- Preservation of `IsLorentzSurfaceOn` under any Lorentz motion. -/
theorem isLorentzSurfaceOn_comp_lorentzMotion {n : WithTop ℕ∞}
    {x : (Fin 2 → ℝ) → Fin 3 → ℝ} {D : Set (Fin 2 → ℝ)} {Φ : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    (hx : IsLorentzSurfaceOn n x D) (hΦ : IsLorentzMotion Φ) :
    IsLorentzSurfaceOn n (Φ ∘ x) D := by
  refine ⟨hx.1, ((contDiff_top_of_isLorentzMotion hΦ).of_le le_top).comp_contDiffOn hx.2.1,
    fun p hp ↦ ?_⟩
  rw [firstFundForm_comp_lorentzMotion hΦ]
  exact hx.2.2 p hp

/-- Preservation of `IsIsotropicCoordsOn` under any Lorentz motion. -/
theorem isIsotropicCoordsOn_comp_lorentzMotion {x : (Fin 2 → ℝ) → Fin 3 → ℝ}
    {D : Set (Fin 2 → ℝ)} {Φ : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    (hx : IsIsotropicCoordsOn x D) (hΦ : IsLorentzMotion Φ) :
    IsIsotropicCoordsOn (Φ ∘ x) D := fun p hp ↦ by
  rw [coeffE_comp_lorentzMotion hΦ, coeffG_comp_lorentzMotion hΦ,
    coeffF_comp_lorentzMotion hΦ]
  exact hx p hp

/-- Preservation of `IsIsotropicSurfaceOn` under any Lorentz motion. -/
theorem isIsotropicSurfaceOn_comp_lorentzMotion {n : WithTop ℕ∞}
    {x : (Fin 2 → ℝ) → Fin 3 → ℝ} {D : Set (Fin 2 → ℝ)} {Φ : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    (hx : IsIsotropicSurfaceOn n x D) (hΦ : IsLorentzMotion Φ) :
    IsIsotropicSurfaceOn n (Φ ∘ x) D :=
  ⟨hx.1, ((contDiff_top_of_isLorentzMotion hΦ).of_le le_top).comp_contDiffOn hx.2.1,
    isIsotropicCoordsOn_comp_lorentzMotion hx.2.2 hΦ⟩

/-- Transformation of `unitNormal` under a Lorentz motion `Φ v = A v + b`:
`unitNormal (Φ ∘ x) p = (det A) • A (unitNormal x p)`. -/
theorem unitNormal_comp_lorentzMotion {Φ : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    {A : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)} {b : Fin 3 → ℝ}
    (hA : IsLorentzLinear A) (hΦ : ∀ v, Φ v = A v + b)
    (x : (Fin 2 → ℝ) → Fin 3 → ℝ) (p : Fin 2 → ℝ) :
    unitNormal (Φ ∘ x) p = (LinearMap.toMatrix' A).det • A (unitNormal x p) := by
  have hΦm : IsLorentzMotion Φ := ⟨A, b, hA, hΦ⟩
  rw [unitNormal_def, unitNormal_def, firstFundForm_comp_lorentzMotion hΦm,
    coordPartial_comp_lorentzLinear 0 hA hΦ, coordPartial_comp_lorentzLinear 1 hA hΦ,
    r31Cross_map_of_isLorentzLinear hA, map_smul, smul_comm]

/-- Transformation of `PseudoEuclidean.secondFundForm` under a Lorentz motion `Φ v = A v + b`. -/
theorem secondFundForm_comp_lorentzMotion {Φ : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    {A : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)} {b : Fin 3 → ℝ}
    (hA : IsLorentzLinear A) (hΦ : ∀ v, Φ v = A v + b)
    (x : (Fin 2 → ℝ) → Fin 3 → ℝ) (p : Fin 2 → ℝ) :
    PseudoEuclidean.secondFundForm minkowskiR31Sign (Φ ∘ x) (unitNormal (Φ ∘ x)) p =
      (LinearMap.toMatrix' A).det •
        PseudoEuclidean.secondFundForm minkowskiR31Sign x (unitNormal x) p := by
  ext i j
  rw [Matrix.smul_apply, smul_eq_mul, PseudoEuclidean.secondFundForm_apply,
    PseudoEuclidean.secondFundForm_apply, ← r31Inner_def, ← r31Inner_def,
    secondPartial_comp_lorentzLinear i j hA hΦ, unitNormal_comp_lorentzMotion hA hΦ,
    r31Inner_smul_right, hA]

/-- Transformation of `coeffL` under a Lorentz motion `Φ v = A v + b`. -/
theorem coeffL_comp_lorentzMotion {Φ : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    {A : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)} {b : Fin 3 → ℝ}
    (hA : IsLorentzLinear A) (hΦ : ∀ v, Φ v = A v + b)
    (x : (Fin 2 → ℝ) → Fin 3 → ℝ) (p : Fin 2 → ℝ) :
    coeffL (Φ ∘ x) p = (LinearMap.toMatrix' A).det * coeffL x p := by
  rw [coeffL_eq_secondFundForm, coeffL_eq_secondFundForm,
    secondFundForm_comp_lorentzMotion hA hΦ, Matrix.smul_apply, smul_eq_mul]

/-- Transformation of `coeffM` under a Lorentz motion `Φ v = A v + b`. -/
theorem coeffM_comp_lorentzMotion {Φ : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    {A : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)} {b : Fin 3 → ℝ}
    (hA : IsLorentzLinear A) (hΦ : ∀ v, Φ v = A v + b)
    (x : (Fin 2 → ℝ) → Fin 3 → ℝ) (p : Fin 2 → ℝ) :
    coeffM (Φ ∘ x) p = (LinearMap.toMatrix' A).det * coeffM x p := by
  rw [coeffM_eq_secondFundForm, coeffM_eq_secondFundForm,
    secondFundForm_comp_lorentzMotion hA hΦ, Matrix.smul_apply, smul_eq_mul]

/-- Transformation of `coeffN` under a Lorentz motion `Φ v = A v + b`. -/
theorem coeffN_comp_lorentzMotion {Φ : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    {A : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)} {b : Fin 3 → ℝ}
    (hA : IsLorentzLinear A) (hΦ : ∀ v, Φ v = A v + b)
    (x : (Fin 2 → ℝ) → Fin 3 → ℝ) (p : Fin 2 → ℝ) :
    coeffN (Φ ∘ x) p = (LinearMap.toMatrix' A).det * coeffN x p := by
  rw [coeffN_eq_secondFundForm, coeffN_eq_secondFundForm,
    secondFundForm_comp_lorentzMotion hA hΦ, Matrix.smul_apply, smul_eq_mul]

/-- Transformation of `PseudoEuclidean.shapeOp` under a Lorentz motion `Φ v = A v + b`. -/
theorem shapeOp_comp_lorentzMotion {Φ : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    {A : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)} {b : Fin 3 → ℝ}
    (hA : IsLorentzLinear A) (hΦ : ∀ v, Φ v = A v + b)
    (x : (Fin 2 → ℝ) → Fin 3 → ℝ) (p : Fin 2 → ℝ) :
    PseudoEuclidean.shapeOp minkowskiR31Sign (Φ ∘ x) (unitNormal (Φ ∘ x)) p =
      (LinearMap.toMatrix' A).det •
        PseudoEuclidean.shapeOp minkowskiR31Sign x (unitNormal x) p := by
  have hΦm : IsLorentzMotion Φ := ⟨A, b, hA, hΦ⟩
  rw [PseudoEuclidean.shapeOp_def, PseudoEuclidean.shapeOp_def,
    firstFundForm_comp_lorentzMotion hΦm, secondFundForm_comp_lorentzMotion hA hΦ,
    Matrix.mul_smul]

/-- Transformation of `meanCurv` under a Lorentz motion `Φ v = A v + b`. -/
theorem meanCurv_comp_lorentzMotion {Φ : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    {A : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)} {b : Fin 3 → ℝ}
    (hA : IsLorentzLinear A) (hΦ : ∀ v, Φ v = A v + b)
    (x : (Fin 2 → ℝ) → Fin 3 → ℝ) (p : Fin 2 → ℝ) :
    meanCurv (Φ ∘ x) p = (LinearMap.toMatrix' A).det * meanCurv x p := by
  have hdet2 : (LinearMap.toMatrix' A).det ^ 2 = 1 := det_sq_eq_one_of_isLorentzLinear hA
  rw [meanCurv_def, meanCurv_def, PseudoEuclidean.meanCurv_def, PseudoEuclidean.meanCurv_def,
    ← r31Inner_def, ← r31Inner_def, unitNormal_comp_lorentzMotion hA hΦ,
    shapeOp_comp_lorentzMotion hA hΦ, r31Inner_smul_left, r31Inner_smul_right, hA,
    Matrix.trace_smul, smul_eq_mul]
  calc
    _ = (LinearMap.toMatrix' A).det ^ 2 * (LinearMap.toMatrix' A).det *
        (r31Inner (unitNormal x p) (unitNormal x p) *
          (PseudoEuclidean.shapeOp minkowskiR31Sign x (unitNormal x) p).trace / ↑2) := by ring
    _ = _ := by rw [hdet2, one_mul]; simp only [Nat.cast_ofNat]

/-- Invariance of `gaussCurv` under any Lorentz motion. -/
theorem gaussCurv_comp_lorentzMotion {Φ : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    (hΦ : IsLorentzMotion Φ) (x : (Fin 2 → ℝ) → Fin 3 → ℝ) (p : Fin 2 → ℝ) :
    gaussCurv (Φ ∘ x) p = gaussCurv x p := by
  obtain ⟨A, b, hA, hmap⟩ := hΦ
  have hdet2 : (LinearMap.toMatrix' A).det ^ 2 = 1 := det_sq_eq_one_of_isLorentzLinear hA
  rw [gaussCurv_def, gaussCurv_def, PseudoEuclidean.gaussCurv_def,
    PseudoEuclidean.gaussCurv_def, ← r31Inner_def, ← r31Inner_def,
    unitNormal_comp_lorentzMotion hA hmap, secondFundForm_comp_lorentzMotion hA hmap,
    firstFundForm_comp_lorentzMotion ⟨A, b, hA, hmap⟩, r31Inner_smul_left,
    r31Inner_smul_right, hA, Matrix.det_smul, Fintype.card_fin]
  calc
    _ = (LinearMap.toMatrix' A).det ^ 2 * (LinearMap.toMatrix' A).det ^ 2 *
        (r31Inner (unitNormal x p) (unitNormal x p) *
          (PseudoEuclidean.secondFundForm minkowskiR31Sign x (unitNormal x) p).det /
          (PseudoEuclidean.firstFundForm minkowskiR31Sign x p).det) := by ring
    _ = _ := by rw [hdet2, one_mul, one_mul]

/-- Invariance of `coeffF` under any proper Lorentz motion. -/
theorem coeffF_comp_properLorentzMotion {Φ : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    (hΦ : IsProperLorentzMotion Φ) (x : (Fin 2 → ℝ) → Fin 3 → ℝ) (p : Fin 2 → ℝ) :
    coeffF (Φ ∘ x) p = coeffF x p :=
  coeffF_comp_lorentzMotion hΦ.isLorentzMotion x p

/-- Invariance of `coeffL` under any proper Lorentz motion. -/
theorem coeffL_comp_properLorentzMotion {Φ : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    (hΦ : IsProperLorentzMotion Φ) (x : (Fin 2 → ℝ) → Fin 3 → ℝ) (p : Fin 2 → ℝ) :
    coeffL (Φ ∘ x) p = coeffL x p := by
  obtain ⟨A, b, hA, hdet, hmap⟩ := hΦ
  rw [coeffL_comp_lorentzMotion hA hmap, hdet, one_mul]

/-- Invariance of `coeffM` under any proper Lorentz motion. -/
theorem coeffM_comp_properLorentzMotion {Φ : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    (hΦ : IsProperLorentzMotion Φ) (x : (Fin 2 → ℝ) → Fin 3 → ℝ) (p : Fin 2 → ℝ) :
    coeffM (Φ ∘ x) p = coeffM x p := by
  obtain ⟨A, b, hA, hdet, hmap⟩ := hΦ
  rw [coeffM_comp_lorentzMotion hA hmap, hdet, one_mul]

/-- Invariance of `coeffN` under any proper Lorentz motion. -/
theorem coeffN_comp_properLorentzMotion {Φ : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    (hΦ : IsProperLorentzMotion Φ) (x : (Fin 2 → ℝ) → Fin 3 → ℝ) (p : Fin 2 → ℝ) :
    coeffN (Φ ∘ x) p = coeffN x p := by
  obtain ⟨A, b, hA, hdet, hmap⟩ := hΦ
  rw [coeffN_comp_lorentzMotion hA hmap, hdet, one_mul]

/-- Invariance of `meanCurv` under any proper Lorentz motion. -/
theorem meanCurv_comp_properLorentzMotion {Φ : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    (hΦ : IsProperLorentzMotion Φ) (x : (Fin 2 → ℝ) → Fin 3 → ℝ) (p : Fin 2 → ℝ) :
    meanCurv (Φ ∘ x) p = meanCurv x p := by
  obtain ⟨A, b, hA, hdet, hmap⟩ := hΦ
  rw [meanCurv_comp_lorentzMotion hA hmap, hdet, one_mul]

/-- Invariance of `gaussCurv` under any proper Lorentz motion. -/
theorem gaussCurv_comp_properLorentzMotion {Φ : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    (hΦ : IsProperLorentzMotion Φ) (x : (Fin 2 → ℝ) → Fin 3 → ℝ) (p : Fin 2 → ℝ) :
    gaussCurv (Φ ∘ x) p = gaussCurv x p :=
  gaussCurv_comp_lorentzMotion hΦ.isLorentzMotion x p

/-- Invariance of `coeffF` under any non-proper Lorentz motion. -/
theorem coeffF_comp_nonProperLorentzMotion {Φ : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    (hΦ : IsNonProperLorentzMotion Φ) (x : (Fin 2 → ℝ) → Fin 3 → ℝ) (p : Fin 2 → ℝ) :
    coeffF (Φ ∘ x) p = coeffF x p :=
  coeffF_comp_lorentzMotion hΦ.isLorentzMotion x p

/-- Negation of `coeffL` under any non-proper Lorentz motion. -/
theorem coeffL_comp_nonProperLorentzMotion {Φ : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    (hΦ : IsNonProperLorentzMotion Φ) (x : (Fin 2 → ℝ) → Fin 3 → ℝ) (p : Fin 2 → ℝ) :
    coeffL (Φ ∘ x) p = -coeffL x p := by
  obtain ⟨A, b, hA, hdet, hmap⟩ := hΦ
  rw [coeffL_comp_lorentzMotion hA hmap, hdet, neg_one_mul]

/-- Negation of `coeffM` under any non-proper Lorentz motion. -/
theorem coeffM_comp_nonProperLorentzMotion {Φ : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    (hΦ : IsNonProperLorentzMotion Φ) (x : (Fin 2 → ℝ) → Fin 3 → ℝ) (p : Fin 2 → ℝ) :
    coeffM (Φ ∘ x) p = -coeffM x p := by
  obtain ⟨A, b, hA, hdet, hmap⟩ := hΦ
  rw [coeffM_comp_lorentzMotion hA hmap, hdet, neg_one_mul]

/-- Negation of `coeffN` under any non-proper Lorentz motion. -/
theorem coeffN_comp_nonProperLorentzMotion {Φ : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    (hΦ : IsNonProperLorentzMotion Φ) (x : (Fin 2 → ℝ) → Fin 3 → ℝ) (p : Fin 2 → ℝ) :
    coeffN (Φ ∘ x) p = -coeffN x p := by
  obtain ⟨A, b, hA, hdet, hmap⟩ := hΦ
  rw [coeffN_comp_lorentzMotion hA hmap, hdet, neg_one_mul]

/-- Negation of `meanCurv` under any non-proper Lorentz motion. -/
theorem meanCurv_comp_nonProperLorentzMotion {Φ : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    (hΦ : IsNonProperLorentzMotion Φ) (x : (Fin 2 → ℝ) → Fin 3 → ℝ) (p : Fin 2 → ℝ) :
    meanCurv (Φ ∘ x) p = -meanCurv x p := by
  obtain ⟨A, b, hA, hdet, hmap⟩ := hΦ
  rw [meanCurv_comp_lorentzMotion hA hmap, hdet, neg_one_mul]

/-- Invariance of `gaussCurv` under any non-proper Lorentz motion. -/
theorem gaussCurv_comp_nonProperLorentzMotion {Φ : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    (hΦ : IsNonProperLorentzMotion Φ) (x : (Fin 2 → ℝ) → Fin 3 → ℝ) (p : Fin 2 → ℝ) :
    gaussCurv (Φ ∘ x) p = gaussCurv x p :=
  gaussCurv_comp_lorentzMotion hΦ.isLorentzMotion x p

end LorentzMotionTransformations

end Papers.arxiv_2111_10599
