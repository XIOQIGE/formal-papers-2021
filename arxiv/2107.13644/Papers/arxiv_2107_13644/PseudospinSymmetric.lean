module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Özlem Yeşiltaş, Aynur Özcan, "Spin and
   Pseudo-Spin Symmetries in Radial Dirac Equation and Exceptional Hermite Polynomials",
   arXiv:2107.13644 (v1), https://arxiv.org/abs/2107.13644. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_13644.DiracSymmetry
public import Papers.arxiv_2107_13644.PointTransform
public import PaperLib.Analysis.OrthogonalPolynomials.MultiIndexed.Hermite

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Pseudospin-Symmetric Radial Dirac Solutions via Exceptional Hermite Polynomials

Formalization of Section 3.2 (`(21)`–`(23)`, `(24)`–`(030)`, `(315)`–`(317)`, `(5)`–`(6)`,
`(331)`–`(333)`, and `(F)`) of Yeşiltaş–Özcan (2021), `arXiv:2107.13644v1`.

## Source correspondence and errata notes

- Equations `(331)`, corrected `(V2)`, `(U2)`: `pseudoMu`, `pseudoPotential`, `pseudoTensor`.
- `(V2)` in `SpinPseudoSpin-02april.tex` writes `(1 + 2r^2)` instead of `(1 + 2r^2)^2` in its
  denominator; the squared denominator is required for `(U2)` (`pseudoTensor_eq_derived`) and
  the pseudospin gauge reduction to hold.
- In `(F)`, `F_n` is corrected to `N * sqrt |E + M - 2V| * exp(-r^2/2) * H_{[1,1],n}(r) /
  (1 + 2r^2)`, restoring the `(24)` gauge factor and the exact Wronskian polynomial.
- Eq. `(17)` (`L227–230`): matching `(12)` to `(10)` for `λ = [1, 1]` (`|λ| = 2`) forces `m = 2`,
  so real energy eigenvalues satisfy `E^2 - M^2 = 2 α^2 (n - 2)` whenever `M^2 + 2 α^2 (n - 2) ≥ 0`
  (`n = 1, 2` collapse to `0` since `H_{[1,1],1} = H_{[1,1],2} = 0`, while `n = 0` is nontrivial
  when `M^2 > 4 α^2`).

All results use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2107_13644

open Filter Set
open scoped ContDiff Topology

/-! ### 1. Pseudospin-Symmetric Potentials and `α`-Scaled Family -/

/-- Scaled denominator polynomial governing the zeros of `E + M - 2 * pseudoPotentialScaled`. -/
noncomputable def pseudoDenomScaled (α E M z : ℝ) : ℝ :=
  α ^ 2 * (-9 + 13 * (α * z) ^ 2 + 4 * (α * z) ^ 6) -
    (E ^ 2 - M ^ 2) * (1 + 2 * (α * z) ^ 2) ^ 2
/-- Unapplied definitional equality for `pseudoDenomScaled`. -/
theorem pseudoDenomScaled_def (α E M : ℝ) : pseudoDenomScaled α E M = fun z ↦
    α ^ 2 * (-9 + 13 * (α * z) ^ 2 + 4 * (α * z) ^ 6) -
      (E ^ 2 - M ^ 2) * (1 + 2 * (α * z) ^ 2) ^ 2 := by rfl
/-- Evaluation lemma for `pseudoDenomScaled`. -/
@[simp, grind =]
theorem pseudoDenomScaled_apply (α E M z : ℝ) : pseudoDenomScaled α E M z =
    α ^ 2 * (-9 + 13 * (α * z) ^ 2 + 4 * (α * z) ^ 6) -
      (E ^ 2 - M ^ 2) * (1 + 2 * (α * z) ^ 2) ^ 2 := by rfl

/-- Unscaled denominator polynomial (`α = 1`) for the pseudospin-symmetric potential family. -/
noncomputable def pseudoDenom (E M r : ℝ) : ℝ := pseudoDenomScaled 1 E M r
/-- Unapplied definitional equality for `pseudoDenom`. -/
theorem pseudoDenom_def (E M : ℝ) :
    pseudoDenom E M = fun r ↦ pseudoDenomScaled 1 E M r := by rfl
/-- Evaluation lemma for `pseudoDenom`. -/
@[simp, grind =]
theorem pseudoDenom_apply (E M r : ℝ) : pseudoDenom E M r = pseudoDenomScaled 1 E M r := by rfl

/-- Expanded polynomial formula for `pseudoDenom`. -/
theorem pseudoDenom_eq (E M r : ℝ) :
    pseudoDenom E M r = -9 + 13 * r ^ 2 + 4 * r ^ 6 - (E ^ 2 - M ^ 2) * (1 + 2 * r ^ 2) ^ 2 := by
  rw [pseudoDenom_apply, pseudoDenomScaled_apply]; ring

/-- Continuity of `pseudoDenomScaled α E M`. -/
theorem continuous_pseudoDenomScaled (α E M : ℝ) : Continuous (pseudoDenomScaled α E M) := by
  rw [pseudoDenomScaled_def]; fun_prop

/-- Continuity of `pseudoDenom E M`. -/
theorem continuous_pseudoDenom (E M : ℝ) : Continuous (pseudoDenom E M) :=
  continuous_pseudoDenomScaled 1 E M

/-- Scaled pseudospin-symmetric vector potential. -/
noncomputable def pseudoPotentialScaled (α E M z : ℝ) : ℝ :=
  α ^ 2 * (-9 + 13 * (α * z) ^ 2 + 4 * (α * z) ^ 6) /
    (2 * (E - M) * (1 + 2 * (α * z) ^ 2) ^ 2)
/-- Unapplied definitional equality for `pseudoPotentialScaled`. -/
theorem pseudoPotentialScaled_def (α E M : ℝ) : pseudoPotentialScaled α E M = fun z ↦
    α ^ 2 * (-9 + 13 * (α * z) ^ 2 + 4 * (α * z) ^ 6) /
      (2 * (E - M) * (1 + 2 * (α * z) ^ 2) ^ 2) := by rfl
/-- Evaluation lemma for `pseudoPotentialScaled`. -/
@[simp, grind =]
theorem pseudoPotentialScaled_apply (α E M z : ℝ) : pseudoPotentialScaled α E M z =
    α ^ 2 * (-9 + 13 * (α * z) ^ 2 + 4 * (α * z) ^ 6) /
      (2 * (E - M) * (1 + 2 * (α * z) ^ 2) ^ 2) := by rfl

/-- Unscaled pseudospin-symmetric vector potential with corrected squared denominator. -/
noncomputable def pseudoPotential (E M r : ℝ) : ℝ :=
  (-9 + 13 * r ^ 2 + 4 * r ^ 6) / (2 * (E - M) * (1 + 2 * r ^ 2) ^ 2)
/-- Unapplied definitional equality for `pseudoPotential`. -/
theorem pseudoPotential_def (E M : ℝ) : pseudoPotential E M = fun r ↦
    (-9 + 13 * r ^ 2 + 4 * r ^ 6) / (2 * (E - M) * (1 + 2 * r ^ 2) ^ 2) := by rfl
/-- Evaluation lemma for `pseudoPotential`. -/
@[simp, grind =]
theorem pseudoPotential_apply (E M r : ℝ) : pseudoPotential E M r =
    (-9 + 13 * r ^ 2 + 4 * r ^ 6) / (2 * (E - M) * (1 + 2 * r ^ 2) ^ 2) := by rfl

/-- Specialization of `pseudoPotentialScaled` to `α = 1`. -/
theorem pseudoPotentialScaled_one (E M r : ℝ) :
    pseudoPotentialScaled 1 E M r = pseudoPotential E M r := by
  rw [pseudoPotentialScaled_apply, pseudoPotential_apply]; ring

private lemma pseudoPotential_eq_scaled (E M : ℝ) :
    pseudoPotential E M = pseudoPotentialScaled 1 E M :=
  funext fun t ↦ (pseudoPotentialScaled_one E M t).symm

/-- Algebraic identity relating `E + M - 2 * pseudoPotentialScaled` and `pseudoDenomScaled`. -/
theorem add_sub_two_mul_pseudoPotentialScaled {α E M z : ℝ} (hEM : E - M ≠ 0) :
    E + M - 2 * pseudoPotentialScaled α E M z =
      -pseudoDenomScaled α E M z / ((E - M) * (1 + 2 * (α * z) ^ 2) ^ 2) := by
  rw [pseudoPotentialScaled_apply, pseudoDenomScaled_apply]
  have hpos : (1 + 2 * (α * z) ^ 2) ^ 2 ≠ 0 := by positivity
  field_simp; ring

/-- Specialization of `add_sub_two_mul_pseudoPotentialScaled` to `α = 1`. -/
theorem add_sub_two_mul_pseudoPotential {E M r : ℝ} (hEM : E - M ≠ 0) :
    E + M - 2 * pseudoPotential E M r = -pseudoDenom E M r / ((E - M) * (1 + 2 * r ^ 2) ^ 2) := by
  rw [← pseudoPotentialScaled_one, add_sub_two_mul_pseudoPotentialScaled hEM, pseudoDenom_apply]
  ring

/-- Nonvanishing of `E + M - 2 * pseudoPotentialScaled α E M z`. -/
theorem add_sub_two_mul_pseudoPotentialScaled_ne_zero {α E M z : ℝ} (hEM : E - M ≠ 0)
    (hden : pseudoDenomScaled α E M z ≠ 0) :
    E + M - 2 * pseudoPotentialScaled α E M z ≠ 0 := by
  rw [add_sub_two_mul_pseudoPotentialScaled hEM]
  exact div_ne_zero (neg_ne_zero.mpr hden) (mul_ne_zero hEM (by positivity))

/-- Nonvanishing of `E + M - 2 * pseudoPotential E M r`. -/
theorem add_sub_two_mul_pseudoPotential_ne_zero {E M r : ℝ} (hEM : E - M ≠ 0)
    (hden : pseudoDenom E M r ≠ 0) : E + M - 2 * pseudoPotential E M r ≠ 0 := by
  rw [← pseudoPotentialScaled_one]
  exact add_sub_two_mul_pseudoPotentialScaled_ne_zero hEM (by rw [← pseudoDenom_apply]; exact hden)

/-- Global smoothness of `pseudoPotentialScaled α E M` on `ℝ`. -/
theorem contDiff_pseudoPotentialScaled (α E M : ℝ) (k : ℕ∞ω) :
    ContDiff ℝ k (pseudoPotentialScaled α E M) := by
  have hrew : pseudoPotentialScaled α E M = fun z ↦ (2 * (E - M))⁻¹ *
      (α ^ 2 * (-9 + 13 * (α * z) ^ 2 + 4 * (α * z) ^ 6) / (1 + 2 * (α * z) ^ 2) ^ 2) := by
    ext z; rw [pseudoPotentialScaled_apply]; simp only [div_eq_mul_inv, mul_inv]; ring
  rw [hrew]
  exact contDiff_const.mul (ContDiff.div (by fun_prop) (by fun_prop) fun z ↦ by positivity)

/-- Local `ContDiffAt` smoothness of `pseudoPotentialScaled α E M`. -/
theorem contDiffAt_pseudoPotentialScaled (α E M z : ℝ) (k : ℕ∞ω) :
    ContDiffAt ℝ k (pseudoPotentialScaled α E M) z :=
  (contDiff_pseudoPotentialScaled α E M k).contDiffAt

/-- Local `ContDiffAt` smoothness of `pseudoPotential E M`. -/
theorem contDiffAt_pseudoPotential (E M r : ℝ) (k : ℕ∞ω) :
    ContDiffAt ℝ k (pseudoPotential E M) r := by
  rw [pseudoPotential_eq_scaled]; exact contDiffAt_pseudoPotentialScaled 1 E M r k

/-- Explicit derivative of `pseudoPotentialScaled α E M` when `E - M ≠ 0`. -/
theorem hasDerivAt_pseudoPotentialScaled {α E M : ℝ} (hEM : E - M ≠ 0) (z : ℝ) :
    HasDerivAt (pseudoPotentialScaled α E M)
      (α ^ 4 * z * (49 - 26 * (α * z) ^ 2 + 12 * (α * z) ^ 4 + 8 * (α * z) ^ 6) /
        ((E - M) * (1 + 2 * (α * z) ^ 2) ^ 3)) z := by
  have hlin : HasDerivAt (fun t : ℝ ↦ α * t) α z := by simpa using (hasDerivAt_id' z).const_mul α
  have hsq : HasDerivAt (fun t : ℝ ↦ (α * t) ^ 2) (2 * (α * z) * α) z := by
    simpa using hlin.fun_pow 2
  have hsix : HasDerivAt (fun t : ℝ ↦ (α * t) ^ 6) (6 * (α * z) ^ 5 * α) z := by
    simpa using hlin.fun_pow 6
  have hnum := (((hasDerivAt_const z (-9 : ℝ)).fun_add (hsq.const_mul 13)).fun_add
    (hsix.const_mul 4)).const_mul (α ^ 2)
  have hden1 : HasDerivAt (fun t : ℝ ↦ 1 + 2 * (α * t) ^ 2) (2 * (2 * (α * z) * α)) z := by
    simpa using (hasDerivAt_const z (1 : ℝ)).fun_add (hsq.const_mul 2)
  have hden2 : HasDerivAt (fun t : ℝ ↦ (1 + 2 * (α * t) ^ 2) ^ 2)
      (2 * (1 + 2 * (α * z) ^ 2) * (2 * (2 * (α * z) * α))) z := by
    simpa using hden1.fun_pow 2
  have hne : 2 * (E - M) * (1 + 2 * (α * z) ^ 2) ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero hEM) (by positivity)
  refine ((hnum.fun_div (hden2.const_mul (2 * (E - M))) hne).congr_of_eventuallyEq
    (Eventually.of_forall fun t ↦ (pseudoPotentialScaled_apply α E M t).symm)).congr_deriv ?_
  have hpos : 1 + 2 * (α * z) ^ 2 ≠ 0 := by positivity
  field_simp; ring

/-- `deriv` form of `hasDerivAt_pseudoPotentialScaled`. -/
theorem deriv_pseudoPotentialScaled {α E M : ℝ} (hEM : E - M ≠ 0) (z : ℝ) :
    deriv (pseudoPotentialScaled α E M) z =
      α ^ 4 * z * (49 - 26 * (α * z) ^ 2 + 12 * (α * z) ^ 4 + 8 * (α * z) ^ 6) /
        ((E - M) * (1 + 2 * (α * z) ^ 2) ^ 3) :=
  (hasDerivAt_pseudoPotentialScaled hEM z).deriv

/-- Specialization of `hasDerivAt_pseudoPotentialScaled` to `α = 1`. -/
theorem hasDerivAt_pseudoPotential {E M : ℝ} (hEM : E - M ≠ 0) (r : ℝ) :
    HasDerivAt (pseudoPotential E M)
      (r * (49 - 26 * r ^ 2 + 12 * r ^ 4 + 8 * r ^ 6) / ((E - M) * (1 + 2 * r ^ 2) ^ 3)) r := by
  rw [pseudoPotential_eq_scaled]; simpa using hasDerivAt_pseudoPotentialScaled (α := 1) hEM r

/-- `deriv` form of `hasDerivAt_pseudoPotential`. -/
theorem deriv_pseudoPotential {E M : ℝ} (hEM : E - M ≠ 0) (r : ℝ) :
    deriv (pseudoPotential E M) r =
      r * (49 - 26 * r ^ 2 + 12 * r ^ 4 + 8 * r ^ 6) / ((E - M) * (1 + 2 * r ^ 2) ^ 3) :=
  (hasDerivAt_pseudoPotential hEM r).deriv

/-- Scaled pseudospin-symmetric tensor potential. -/
noncomputable def pseudoTensorScaled (α k E M z : ℝ) : ℝ :=
  k / z + α ^ 4 * z * (49 - 26 * (α * z) ^ 2 + 12 * (α * z) ^ 4 + 8 * (α * z) ^ 6) /
    ((1 + 2 * (α * z) ^ 2) * pseudoDenomScaled α E M z)
/-- Unapplied definitional equality for `pseudoTensorScaled`. -/
theorem pseudoTensorScaled_def (α k E M : ℝ) : pseudoTensorScaled α k E M = fun z ↦
    k / z + α ^ 4 * z * (49 - 26 * (α * z) ^ 2 + 12 * (α * z) ^ 4 + 8 * (α * z) ^ 6) /
      ((1 + 2 * (α * z) ^ 2) * pseudoDenomScaled α E M z) := by rfl
/-- Evaluation lemma for `pseudoTensorScaled`. -/
@[simp, grind =]
theorem pseudoTensorScaled_apply (α k E M z : ℝ) : pseudoTensorScaled α k E M z =
    k / z + α ^ 4 * z * (49 - 26 * (α * z) ^ 2 + 12 * (α * z) ^ 4 + 8 * (α * z) ^ 6) /
      ((1 + 2 * (α * z) ^ 2) * pseudoDenomScaled α E M z) := by rfl

/-- Unscaled pseudospin-symmetric tensor potential. -/
noncomputable def pseudoTensor (k E M r : ℝ) : ℝ :=
  k / r + r * (49 - 26 * r ^ 2 + 12 * r ^ 4 + 8 * r ^ 6) /
    ((1 + 2 * r ^ 2) * pseudoDenom E M r)
/-- Unapplied definitional equality for `pseudoTensor`. -/
theorem pseudoTensor_def (k E M : ℝ) : pseudoTensor k E M = fun r ↦
    k / r + r * (49 - 26 * r ^ 2 + 12 * r ^ 4 + 8 * r ^ 6) /
      ((1 + 2 * r ^ 2) * pseudoDenom E M r) := by rfl
/-- Evaluation lemma for `pseudoTensor`. -/
@[simp, grind =]
theorem pseudoTensor_apply (k E M r : ℝ) : pseudoTensor k E M r =
    k / r + r * (49 - 26 * r ^ 2 + 12 * r ^ 4 + 8 * r ^ 6) /
      ((1 + 2 * r ^ 2) * pseudoDenom E M r) := by rfl

/-- Specialization of `pseudoTensorScaled` to `α = 1`. -/
theorem pseudoTensorScaled_one (k E M r : ℝ) :
    pseudoTensorScaled 1 k E M r = pseudoTensor k E M r := by
  rw [pseudoTensorScaled_apply, pseudoTensor_apply, pseudoDenom_apply]; ring

private lemma pseudoTensor_eq_scaled (k E M : ℝ) :
    pseudoTensor k E M = pseudoTensorScaled 1 k E M :=
  funext fun t ↦ (pseudoTensorScaled_one k E M t).symm

/-- Identification of `pseudoTensorScaled` with `k / z - V'(z) / (E + M - 2 * V(z))`. -/
theorem pseudoTensorScaled_eq_derived {α k E M z : ℝ} (hEM : E - M ≠ 0)
    (hden : pseudoDenomScaled α E M z ≠ 0) :
    pseudoTensorScaled α k E M z =
      k / z - deriv (pseudoPotentialScaled α E M) z /
        (E + M - 2 * pseudoPotentialScaled α E M z) := by
  rw [pseudoTensorScaled_apply, deriv_pseudoPotentialScaled hEM z,
    add_sub_two_mul_pseudoPotentialScaled hEM]
  have hpos : 1 + 2 * (α * z) ^ 2 ≠ 0 := by positivity
  field_simp; ring

/-- Specialization of `pseudoTensorScaled_eq_derived` to `α = 1`. -/
theorem pseudoTensor_eq_derived {k E M r : ℝ} (hEM : E - M ≠ 0) (hden : pseudoDenom E M r ≠ 0) :
    pseudoTensor k E M r =
      k / r - deriv (pseudoPotential E M) r / (E + M - 2 * pseudoPotential E M r) := by
  rw [← pseudoTensorScaled_one, pseudoPotential_eq_scaled]
  exact pseudoTensorScaled_eq_derived hEM (by rw [← pseudoDenom_apply]; exact hden)

/-- Differentiability of `pseudoTensorScaled α k E M` away from `z = 0` and zeros of
`pseudoDenomScaled`. -/
theorem differentiableAt_pseudoTensorScaled {α k E M z : ℝ} (hz : z ≠ 0)
    (hden : pseudoDenomScaled α E M z ≠ 0) :
    DifferentiableAt ℝ (pseudoTensorScaled α k E M) z := by
  rw [pseudoTensorScaled_def]
  refine (differentiableAt_const k |>.div differentiableAt_id hz).add
    (DifferentiableAt.div (by fun_prop) ?_ (mul_ne_zero (by positivity) hden))
  have hd : DifferentiableAt ℝ (pseudoDenomScaled α E M) z := by
    rw [pseudoDenomScaled_def]; fun_prop
  exact (by fun_prop : DifferentiableAt ℝ (fun t ↦ 1 + 2 * (α * t) ^ 2) z).mul hd

/-- Differentiability of `pseudoTensor k E M` away from `r = 0` and zeros of `pseudoDenom`. -/
theorem differentiableAt_pseudoTensor {k E M r : ℝ} (hr : r ≠ 0) (hden : pseudoDenom E M r ≠ 0) :
    DifferentiableAt ℝ (pseudoTensor k E M) r := by
  rw [pseudoTensor_eq_scaled]
  exact differentiableAt_pseudoTensorScaled hr (by rw [← pseudoDenom_apply]; exact hden)

/-- Scaled pseudospin exponential gauge derivative `μ(z)`. -/
noncomputable def pseudoMuScaled (α E M z : ℝ) : ℝ :=
  -(α ^ 2 * z + 4 * α ^ 2 * z / (1 + 2 * (α * z) ^ 2)) -
    deriv (pseudoPotentialScaled α E M) z / (E + M - 2 * pseudoPotentialScaled α E M z)
/-- Unapplied definitional equality for `pseudoMuScaled`. -/
theorem pseudoMuScaled_def (α E M : ℝ) : pseudoMuScaled α E M = fun z ↦
    -(α ^ 2 * z + 4 * α ^ 2 * z / (1 + 2 * (α * z) ^ 2)) -
      deriv (pseudoPotentialScaled α E M) z / (E + M - 2 * pseudoPotentialScaled α E M z) := by rfl
/-- Evaluation lemma for `pseudoMuScaled`. -/
@[simp, grind =]
theorem pseudoMuScaled_apply (α E M z : ℝ) : pseudoMuScaled α E M z =
    -(α ^ 2 * z + 4 * α ^ 2 * z / (1 + 2 * (α * z) ^ 2)) -
      deriv (pseudoPotentialScaled α E M) z / (E + M - 2 * pseudoPotentialScaled α E M z) := by rfl

/-- Unscaled pseudospin exponential gauge derivative `μ(r)`. -/
noncomputable def pseudoMu (E M r : ℝ) : ℝ :=
  -(r + 4 * r / (1 + 2 * r ^ 2)) -
    deriv (pseudoPotential E M) r / (E + M - 2 * pseudoPotential E M r)
/-- Unapplied definitional equality for `pseudoMu`. -/
theorem pseudoMu_def (E M : ℝ) : pseudoMu E M = fun r ↦
    -(r + 4 * r / (1 + 2 * r ^ 2)) -
      deriv (pseudoPotential E M) r / (E + M - 2 * pseudoPotential E M r) := by rfl
/-- Evaluation lemma for `pseudoMu`. -/
@[simp, grind =]
theorem pseudoMu_apply (E M r : ℝ) : pseudoMu E M r =
    -(r + 4 * r / (1 + 2 * r ^ 2)) -
      deriv (pseudoPotential E M) r / (E + M - 2 * pseudoPotential E M r) := by rfl

/-- Specialization of `pseudoMuScaled` to `α = 1`. -/
theorem pseudoMuScaled_one (E M r : ℝ) : pseudoMuScaled 1 E M r = pseudoMu E M r := by
  rw [pseudoMuScaled_apply, pseudoMu_apply, ← pseudoPotential_eq_scaled]; ring

private lemma pseudoMu_eq_scaled (E M : ℝ) : pseudoMu E M = pseudoMuScaled 1 E M :=
  funext fun t ↦ (pseudoMuScaled_one E M t).symm

/-! ### 2. Reduction of `(pseudospinGaugeG, pseudospinGaugeH)` to Exceptional Hermite ODE -/

private noncomputable def pseudoW (α E M z : ℝ) : ℝ :=
  α ^ 4 * z * (49 - 26 * (α * z) ^ 2 + 12 * (α * z) ^ 4 + 8 * (α * z) ^ 6) /
    ((1 + 2 * (α * z) ^ 2) * pseudoDenomScaled α E M z)

private lemma pseudoW_eq {α E M z : ℝ} (hEM : E - M ≠ 0)
    (hden : pseudoDenomScaled α E M z ≠ 0) : pseudoW α E M z =
    -deriv (pseudoPotentialScaled α E M) z / (E + M - 2 * pseudoPotentialScaled α E M z) := by
  rw [pseudoW, deriv_pseudoPotentialScaled hEM z, add_sub_two_mul_pseudoPotentialScaled hEM]
  have hpos : 1 + 2 * (α * z) ^ 2 ≠ 0 := by positivity
  field_simp

private lemma contDiffAt_pseudoW {α E M z : ℝ} (hden : pseudoDenomScaled α E M z ≠ 0)
    (k : ℕ∞ω) : ContDiffAt ℝ k (pseudoW α E M) z := by
  rw [show pseudoW α E M = fun t ↦
      α ^ 4 * t * (49 - 26 * (α * t) ^ 2 + 12 * (α * t) ^ 4 + 8 * (α * t) ^ 6) /
        ((1 + 2 * (α * t) ^ 2) * pseudoDenomScaled α E M t) from rfl]
  have hd : ContDiffAt ℝ k (pseudoDenomScaled α E M) z := by rw [pseudoDenomScaled_def]; fun_prop
  exact ContDiffAt.div (by fun_prop) ((by fun_prop : ContDiffAt ℝ k
    (fun t ↦ 1 + 2 * (α * t) ^ 2) z).mul hd) (mul_ne_zero (by positivity) hden)

private lemma pseudoMuScaled_eq_pseudoW {α E M z : ℝ} (hEM : E - M ≠ 0)
    (hden : pseudoDenomScaled α E M z ≠ 0) : pseudoMuScaled α E M z =
    -(α ^ 2 * z + 4 * α ^ 2 * z / (1 + 2 * (α * z) ^ 2)) + pseudoW α E M z := by
  rw [pseudoMuScaled_apply, pseudoW_eq hEM hden]; ring

private lemma contDiffAt_pseudoMuScaled {α E M z : ℝ} (hEM : E - M ≠ 0)
    (hden : pseudoDenomScaled α E M z ≠ 0) (k : ℕ∞ω) : ContDiffAt ℝ k (pseudoMuScaled α E M) z := by
  have hopen : IsOpen {t : ℝ | pseudoDenomScaled α E M t ≠ 0} :=
    (continuous_pseudoDenomScaled α E M).isOpen_preimage _ isOpen_ne
  refine ContDiffAt.congr_of_eventuallyEq ?_ (Filter.eventually_of_mem (hopen.mem_nhds hden)
    fun _ ht ↦ pseudoMuScaled_eq_pseudoW hEM ht)
  exact ((ContDiffAt.add (by fun_prop) ((by fun_prop : ContDiffAt ℝ k
    (fun t ↦ 4 * α ^ 2 * t) z).div (by fun_prop : ContDiffAt ℝ k
    (fun t ↦ 1 + 2 * (α * t) ^ 2) z) (by positivity))).neg).add (contDiffAt_pseudoW hden k)

/-- Reduction of `pseudospinGaugeG` to `α * exceptionalHermiteG hermiteWronskianOneOne (α * z)`.
-/
theorem pseudospinGaugeG_eq_exceptionalHermiteScaled {α E M z : ℝ} (hEM : E - M ≠ 0)
    (hden : pseudoDenomScaled α E M z ≠ 0) :
    pseudospinGaugeG E M (pseudoPotentialScaled α E M) (pseudoMuScaled α E M) z =
      α * exceptionalHermiteG hermiteWronskianOneOne (α * z) := by
  rw [pseudospinGaugeG_apply, pseudoMuScaled_apply, exceptionalHermiteG_apply,
    deriv_hermiteWronskianOneOne, hermiteWronskianOneOne_apply]
  have hpos : 1 + 2 * (α * z) ^ 2 ≠ 0 := by positivity
  have hD := add_sub_two_mul_pseudoPotentialScaled_ne_zero hEM hden
  field_simp; ring

/-- Specialization of `pseudospinGaugeG_eq_exceptionalHermiteScaled` to `α = 1`. -/
theorem pseudospinGaugeG_eq_exceptionalHermite {E M r : ℝ} (hEM : E - M ≠ 0)
    (hden : pseudoDenom E M r ≠ 0) :
    pseudospinGaugeG E M (pseudoPotential E M) (pseudoMu E M) r =
      exceptionalHermiteG hermiteWronskianOneOne r := by
  rw [pseudoPotential_eq_scaled, pseudoMu_eq_scaled]
  simpa using pseudospinGaugeG_eq_exceptionalHermiteScaled (α := 1) hEM
    (by rw [← pseudoDenom_apply]; exact hden)

/-- Reduction of `pseudospinGaugeH` to
`α ^ 2 * exceptionalHermiteH hermiteWronskianOneOne n 2 (α * z)`. -/
theorem pseudospinGaugeH_eq_exceptionalHermiteScaled {α E M k z : ℝ} {n : ℕ}
    (hz : z ≠ 0) (hEM : E - M ≠ 0) (hden : pseudoDenomScaled α E M z ≠ 0)
    (hspec : E ^ 2 - M ^ 2 = 2 * α ^ 2 * ((n : ℝ) - 2)) :
    pseudospinGaugeH E M k (pseudoPotentialScaled α E M) (pseudoTensorScaled α k E M)
        (pseudoMuScaled α E M) z =
      α ^ 2 * exceptionalHermiteH hermiteWronskianOneOne n 2 (α * z) := by
  have hopen : IsOpen {t : ℝ | pseudoDenomScaled α E M t ≠ 0} :=
    (continuous_pseudoDenomScaled α E M).isOpen_preimage _ isOpen_ne
  have hdW : DifferentiableAt ℝ (pseudoW α E M) z :=
    (contDiffAt_pseudoW hden 1).differentiableAt (by norm_num)
  have hdU_fn : pseudoTensorScaled α k E M = fun t ↦ k / t + pseudoW α E M t := by
    ext t; rw [pseudoTensorScaled_apply, pseudoW]
  have hk : HasDerivAt (fun t : ℝ ↦ k / t) (-k / z ^ 2) z := by
    simpa [div_eq_mul_inv, neg_div] using (hasDerivAt_inv hz).const_mul k
  have hdU : deriv (pseudoTensorScaled α k E M) z = -k / z ^ 2 + deriv (pseudoW α E M) z := by
    rw [hdU_fn]; exact (hk.fun_add hdW.hasDerivAt).deriv
  have hdμ : deriv (pseudoMuScaled α E M) z =
      -(α ^ 2 + 4 * α ^ 2 * (1 - 2 * (α * z) ^ 2) / (1 + 2 * (α * z) ^ 2) ^ 2) +
        deriv (pseudoW α E M) z := by
    have hden_lin : HasDerivAt (fun t : ℝ ↦ 1 + 2 * (α * t) ^ 2) (4 * α ^ 2 * z) z := by
      simpa using ((hasDerivAt_const z (1 : ℝ)).fun_add
        ((((hasDerivAt_id' z).const_mul α).fun_pow 2).const_mul 2)).congr_deriv (by ring)
    have hnum_lin : HasDerivAt (fun t : ℝ ↦ 4 * α ^ 2 * t) (4 * α ^ 2) z := by
      simpa using (hasDerivAt_id' z).const_mul (4 * α ^ 2)
    have hfrac : HasDerivAt (fun t : ℝ ↦ 4 * α ^ 2 * t / (1 + 2 * (α * t) ^ 2))
        (4 * α ^ 2 * (1 - 2 * (α * z) ^ 2) / (1 + 2 * (α * z) ^ 2) ^ 2) z := by
      refine (hnum_lin.fun_div hden_lin (by positivity)).congr_deriv ?_
      have hpos : 1 + 2 * (α * z) ^ 2 ≠ 0 := by positivity
      field_simp; ring
    have hlin : HasDerivAt (fun t : ℝ ↦ α ^ 2 * t) (α ^ 2) z := by
      simpa using (hasDerivAt_id' z).const_mul (α ^ 2)
    have hev : pseudoMuScaled α E M =ᶠ[𝓝 z] fun t ↦
        -(α ^ 2 * t + 4 * α ^ 2 * t / (1 + 2 * (α * t) ^ 2)) + pseudoW α E M t :=
      Filter.eventually_of_mem (hopen.mem_nhds hden) fun _ ht ↦ pseudoMuScaled_eq_pseudoW hEM ht
    exact hev.deriv_eq.trans (((hlin.fun_add hfrac).fun_neg).fun_add hdW.hasDerivAt).deriv
  have hV_quot : deriv (pseudoPotentialScaled α E M) z /
      (E + M - 2 * pseudoPotentialScaled α E M z) = -pseudoW α E M z := by
    rw [pseudoW_eq hEM hden]; ring
  have hU_eq : pseudoTensorScaled α k E M z = k / z + pseudoW α E M z := by rw [hdU_fn]
  have hD := add_sub_two_mul_pseudoPotentialScaled_ne_zero hEM hden
  have hprod_quot : 2 * (-k + z * pseudoTensorScaled α k E M z) *
      deriv (pseudoPotentialScaled α E M) z / (z * (E + M - 2 * pseudoPotentialScaled α E M z)) =
      -2 * pseudoW α E M z ^ 2 := by
    have h1 : -k + z * (k / z + pseudoW α E M z) = z * pseudoW α E M z := by field_simp; ring
    calc 2 * (-k + z * pseudoTensorScaled α k E M z) * deriv (pseudoPotentialScaled α E M) z /
          (z * (E + M - 2 * pseudoPotentialScaled α E M z))
        = 2 * pseudoW α E M z * (deriv (pseudoPotentialScaled α E M) z /
            (E + M - 2 * pseudoPotentialScaled α E M z)) := by rw [hU_eq, h1]; field_simp
      _ = -2 * pseudoW α E M z ^ 2 := by rw [hV_quot]; ring
  have hμ_quot : 2 * pseudoMuScaled α E M z * deriv (pseudoPotentialScaled α E M) z /
      (E + M - 2 * pseudoPotentialScaled α E M z) =
      -2 * pseudoMuScaled α E M z * pseudoW α E M z := by
    calc 2 * pseudoMuScaled α E M z * deriv (pseudoPotentialScaled α E M) z /
          (E + M - 2 * pseudoPotentialScaled α E M z)
        = 2 * pseudoMuScaled α E M z * (deriv (pseudoPotentialScaled α E M) z /
            (E + M - 2 * pseudoPotentialScaled α E M z)) := by ring
      _ = -2 * pseudoMuScaled α E M z * pseudoW α E M z := by rw [hV_quot]; ring
  have hV_term : 2 * (E - M) * pseudoPotentialScaled α E M z =
      α ^ 2 * (-9 + 13 * (α * z) ^ 2 + 4 * (α * z) ^ 6) / (1 + 2 * (α * z) ^ 2) ^ 2 := by
    rw [pseudoPotentialScaled_apply]; have hpos : (1 + 2 * (α * z) ^ 2) ^ 2 ≠ 0 := by positivity
    field_simp
  rw [pseudospinGaugeH_apply, exceptionalHermiteH_apply, deriv_deriv_hermiteWronskianOneOne,
    deriv_hermiteWronskianOneOne, hermiteWronskianOneOne_apply, hprod_quot, hμ_quot, hU_eq,
    hdU, hdμ, pseudoMuScaled_eq_pseudoW hEM hden, hV_term, hspec]
  have hpos : 1 + 2 * (α * z) ^ 2 ≠ 0 := by positivity
  push_cast; field_simp; ring

/-- Specialization of `pseudospinGaugeH_eq_exceptionalHermiteScaled` to `α = 1`. -/
theorem pseudospinGaugeH_eq_exceptionalHermite {E M k r : ℝ} {n : ℕ}
    (hr : r ≠ 0) (hEM : E - M ≠ 0) (hden : pseudoDenom E M r ≠ 0)
    (hspec : E ^ 2 - M ^ 2 = 2 * ((n : ℝ) - 2)) :
    pseudospinGaugeH E M k (pseudoPotential E M) (pseudoTensor k E M) (pseudoMu E M) r =
      exceptionalHermiteH hermiteWronskianOneOne n 2 r := by
  rw [pseudoPotential_eq_scaled, pseudoTensor_eq_scaled, pseudoMu_eq_scaled]
  simpa using pseudospinGaugeH_eq_exceptionalHermiteScaled (α := 1) hr hEM
    (by rw [← pseudoDenom_apply]; exact hden) (by simpa using hspec)

/-! ### 3. Exact Pseudospinor Solutions `(F_n, G_n)` and Radial Dirac System -/

/-- Scaled upper radial pseudospinor component `F_n(z)`. -/
noncomputable def pseudoUpperWaveScaled (N α E M : ℝ) (n : ℕ) (z : ℝ) : ℝ :=
  N * Real.sqrt |E + M - 2 * pseudoPotentialScaled α E M z| * Real.exp (-(α * z) ^ 2 / 2) *
    (Polynomial.exceptionalHermitePolyR [1, 1] n).eval (α * z) / (1 + 2 * (α * z) ^ 2)
/-- Unapplied definitional equality for `pseudoUpperWaveScaled`. -/
theorem pseudoUpperWaveScaled_def (N α E M : ℝ) (n : ℕ) : pseudoUpperWaveScaled N α E M n =
    fun z ↦ N * Real.sqrt |E + M - 2 * pseudoPotentialScaled α E M z| *
      Real.exp (-(α * z) ^ 2 / 2) *
      (Polynomial.exceptionalHermitePolyR [1, 1] n).eval (α * z) / (1 + 2 * (α * z) ^ 2) := by
  rfl
/-- Evaluation lemma for `pseudoUpperWaveScaled`. -/
@[simp, grind =]
theorem pseudoUpperWaveScaled_apply (N α E M : ℝ) (n : ℕ) (z : ℝ) :
    pseudoUpperWaveScaled N α E M n z = N * Real.sqrt |E + M - 2 * pseudoPotentialScaled α E M z| *
      Real.exp (-(α * z) ^ 2 / 2) *
      (Polynomial.exceptionalHermitePolyR [1, 1] n).eval (α * z) / (1 + 2 * (α * z) ^ 2) := by
  rfl

/-- Unscaled upper radial pseudospinor component `F_n(r)`. -/
noncomputable def pseudoUpperWave (N E M : ℝ) (n : ℕ) (r : ℝ) : ℝ :=
  pseudoUpperWaveScaled N 1 E M n r
/-- Unapplied definitional equality for `pseudoUpperWave`. -/
theorem pseudoUpperWave_def (N E M : ℝ) (n : ℕ) :
    pseudoUpperWave N E M n = fun r ↦ pseudoUpperWaveScaled N 1 E M n r := by rfl
/-- Evaluation lemma for `pseudoUpperWave`. -/
@[simp, grind =]
theorem pseudoUpperWave_apply (N E M : ℝ) (n : ℕ) (r : ℝ) :
    pseudoUpperWave N E M n r = pseudoUpperWaveScaled N 1 E M n r := by rfl

/-- Scaled lower radial pseudospinor component `G_n(z)` reconstructed via the upper first-order
radial Dirac equation. -/
noncomputable def pseudoLowerWaveScaled (N α k E M : ℝ) (n : ℕ) (z : ℝ) : ℝ :=
  (deriv (pseudoUpperWaveScaled N α E M n) z +
    (k / z - pseudoTensorScaled α k E M z) * pseudoUpperWaveScaled N α E M n z) /
    (M + E - 2 * pseudoPotentialScaled α E M z)
/-- Unapplied definitional equality for `pseudoLowerWaveScaled`. -/
theorem pseudoLowerWaveScaled_def (N α k E M : ℝ) (n : ℕ) : pseudoLowerWaveScaled N α k E M n =
    fun z ↦ (deriv (pseudoUpperWaveScaled N α E M n) z +
      (k / z - pseudoTensorScaled α k E M z) * pseudoUpperWaveScaled N α E M n z) /
      (M + E - 2 * pseudoPotentialScaled α E M z) := by rfl
/-- Evaluation lemma for `pseudoLowerWaveScaled`. -/
@[simp, grind =]
theorem pseudoLowerWaveScaled_apply (N α k E M : ℝ) (n : ℕ) (z : ℝ) :
    pseudoLowerWaveScaled N α k E M n z = (deriv (pseudoUpperWaveScaled N α E M n) z +
      (k / z - pseudoTensorScaled α k E M z) * pseudoUpperWaveScaled N α E M n z) /
      (M + E - 2 * pseudoPotentialScaled α E M z) := by rfl

/-- Unscaled lower radial pseudospinor component `G_n(r)`. -/
noncomputable def pseudoLowerWave (N k E M : ℝ) (n : ℕ) (r : ℝ) : ℝ :=
  pseudoLowerWaveScaled N 1 k E M n r
/-- Unapplied definitional equality for `pseudoLowerWave`. -/
theorem pseudoLowerWave_def (N k E M : ℝ) (n : ℕ) :
    pseudoLowerWave N k E M n = fun r ↦ pseudoLowerWaveScaled N 1 k E M n r := by rfl
/-- Evaluation lemma for `pseudoLowerWave`. -/
@[simp, grind =]
theorem pseudoLowerWave_apply (N k E M : ℝ) (n : ℕ) (r : ℝ) :
    pseudoLowerWave N k E M n r = pseudoLowerWaveScaled N 1 k E M n r := by rfl

private lemma contDiff_poly_eval (p : Polynomial ℝ) (k : ℕ∞ω) :
    ContDiff ℝ k (fun t : ℝ ↦ p.eval t) := by
  rw [show (fun t : ℝ ↦ p.eval t) = fun t ↦ ∑ i ∈ Finset.range (p.natDegree + 1),
      p.coeff i * t ^ i from _root_.funext fun t ↦ p.eval_eq_sum_range t]
  exact ContDiff.sum fun i _ ↦ contDiff_const.mul (contDiff_id.pow i)

private noncomputable def pseudoGaugeM (α E M t : ℝ) : ℝ :=
  -(α * t) ^ 2 / 2 - Real.log (1 + 2 * (α * t) ^ 2) +
    Real.log (E + M - 2 * pseudoPotentialScaled α E M t) / 2

private lemma exp_half_log_eq_sqrt_abs {x : ℝ} (hx : x ≠ 0) :
    Real.exp (Real.log x / 2) = Real.sqrt |x| := by
  have hsq : Real.exp (Real.log x / 2) ^ 2 = |x| := by
    rw [← Real.exp_nat_mul]; simp only [Nat.cast_ofNat]
    rw [show 2 * (Real.log x / 2) = Real.log |x| by rw [Real.log_abs]; ring,
      Real.exp_log (abs_pos.mpr hx)]
  rw [← hsq, Real.sqrt_sq (Real.exp_pos _).le]

private lemma pseudoUpperWaveScaled_eq_expGauge {N α E M : ℝ} {n : ℕ} {t : ℝ}
    (hEM : E - M ≠ 0) (hden : pseudoDenomScaled α E M t ≠ 0) :
    pseudoUpperWaveScaled N α E M n t = Real.exp (pseudoGaugeM α E M t) *
      (N * (Polynomial.exceptionalHermitePolyR [1, 1] n).eval (α * t)) := by
  have hD := add_sub_two_mul_pseudoPotentialScaled_ne_zero hEM hden
  rw [pseudoUpperWaveScaled_apply, pseudoGaugeM, Real.exp_add, Real.exp_sub, Real.exp_log
    (by positivity), exp_half_log_eq_sqrt_abs hD]; ring

private lemma hasDerivAt_pseudoGaugeM {α E M t : ℝ} (hEM : E - M ≠ 0)
    (hden : pseudoDenomScaled α E M t ≠ 0) :
    HasDerivAt (pseudoGaugeM α E M) (pseudoMuScaled α E M t) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ -(α * s) ^ 2 / 2) (-(α ^ 2 * t)) t := by
    simpa using ((((hasDerivAt_id' t).const_mul α).fun_pow 2).fun_neg.div_const 2).congr_deriv
      (by ring)
  have hden1 : HasDerivAt (fun s : ℝ ↦ 1 + 2 * (α * s) ^ 2) (4 * α ^ 2 * t) t := by
    simpa using ((hasDerivAt_const t (1 : ℝ)).fun_add
      ((((hasDerivAt_id' t).const_mul α).fun_pow 2).const_mul 2)).congr_deriv (by ring)
  have hD : HasDerivAt (fun s : ℝ ↦ E + M - 2 * pseudoPotentialScaled α E M s)
      (-2 * deriv (pseudoPotentialScaled α E M) t) t := by
    have hV := ((contDiffAt_pseudoPotentialScaled α E M t 1).differentiableAt
      (by norm_num)).hasDerivAt
    exact ((hasDerivAt_const t (E + M)).fun_sub (hV.const_mul 2)).congr_deriv (by ring)
  have hD_ne := add_sub_two_mul_pseudoPotentialScaled_ne_zero hEM hden
  have h3 : HasDerivAt (fun s : ℝ ↦ Real.log (E + M - 2 * pseudoPotentialScaled α E M s) / 2)
      (-deriv (pseudoPotentialScaled α E M) t /
        (E + M - 2 * pseudoPotentialScaled α E M t)) t :=
    ((hD.log hD_ne).div_const 2).congr_deriv (by ring)
  refine ((h1.fun_sub (hden1.log (by positivity))).fun_add h3).congr_deriv ?_
  rw [pseudoMuScaled_apply]; ring

private lemma contDiffAt_pseudoUpperWaveScaled {N α E M : ℝ} {n : ℕ} {z : ℝ}
    (hEM : E - M ≠ 0) (hden : pseudoDenomScaled α E M z ≠ 0) (k : ℕ∞ω) :
    ContDiffAt ℝ k (pseudoUpperWaveScaled N α E M n) z := by
  have hopen : IsOpen {t : ℝ | pseudoDenomScaled α E M t ≠ 0} :=
    (continuous_pseudoDenomScaled α E M).isOpen_preimage _ isOpen_ne
  refine ContDiffAt.congr_of_eventuallyEq ?_ (Filter.eventually_of_mem (hopen.mem_nhds hden)
    fun _ ht ↦ pseudoUpperWaveScaled_eq_expGauge hEM ht)
  have hD_ne := add_sub_two_mul_pseudoPotentialScaled_ne_zero hEM hden
  have hD_cd : ContDiffAt ℝ k (fun t ↦ E + M - 2 * pseudoPotentialScaled α E M t) z :=
    contDiffAt_const.sub (contDiffAt_const.mul (contDiffAt_pseudoPotentialScaled α E M z k))
  have hM_cd : ContDiffAt ℝ k (pseudoGaugeM α E M) z :=
    ((ContDiffAt.sub (by fun_prop) ((by fun_prop : ContDiffAt ℝ k
      (fun t ↦ 1 + 2 * (α * t) ^ 2) z).log (by positivity))).add ((hD_cd.log hD_ne).div_const 2))
  exact (Real.contDiff_exp.contDiffAt.comp z hM_cd).mul
    (contDiffAt_const.mul ((contDiff_poly_eval _ k).contDiffAt.comp z (by fun_prop)))

private lemma exceptionalHermite_one_one_ode (n : ℕ) (r : ℝ) :
    let P := Polynomial.exceptionalHermitePolyR [1, 1] n
    P.derivative.derivative.eval r +
      exceptionalHermiteG hermiteWronskianOneOne r * P.derivative.eval r +
      exceptionalHermiteH hermiteWronskianOneOne n 2 r * P.eval r = 0 := by
  have hode := congrArg (Polynomial.eval r) (Polynomial.exceptionalHermitePolyR_cleared_ode
    Polynomial.isDecreasingPartition_one_one (n := n) (by simp))
  have hH_eq : Polynomial.exceptionalHermiteDenomPolyR [1, 1] =
      4 * (1 + 2 * Polynomial.X ^ 2) := by
    rw [Polynomial.exceptionalHermiteDenomPolyR_def, Polynomial.exceptionalHermiteDenomPoly_one_one]
    simp
  have hH1p : (Polynomial.exceptionalHermiteDenomPolyR [1, 1]).derivative = 16 * Polynomial.X := by
    rw [hH_eq]; simp; ring
  have hH0 : (Polynomial.exceptionalHermiteDenomPolyR [1, 1]).eval r = 4 * (1 + 2 * r ^ 2) := by
    rw [hH_eq]; simp
  have hH1 : (Polynomial.exceptionalHermiteDenomPolyR [1, 1]).derivative.eval r = 16 * r := by
    rw [hH1p]; simp
  have hH2 : (Polynomial.exceptionalHermiteDenomPolyR [1, 1]).derivative.derivative.eval r = 16 :=
    by rw [hH1p]; simp
  have hsum : ([1, 1] : List ℕ).sum = 2 := by simp
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat,
    Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_zero, hH0, hH1, hH2, hsum] at hode
  rw [exceptionalHermiteG_apply, exceptionalHermiteH_apply, deriv_deriv_hermiteWronskianOneOne,
    deriv_hermiteWronskianOneOne, hermiteWronskianOneOne_apply]
  have hden : 4 * (1 + 2 * r ^ 2) ≠ 0 := by positivity
  push_cast; field_simp; linear_combination hode

/-- Upper pseudospin-symmetric second-order ODE: `pseudoUpperWaveScaled N α E M n` satisfies
`pseudoSymmUpperOp = 0` at every `z ≠ 0` with `pseudoDenomScaled α E M z ≠ 0`, whenever
`E - M ≠ 0` and `E ^ 2 - M ^ 2 = 2 * α ^ 2 * ((n : ℝ) - 2)`. -/
theorem pseudoSymmUpperOp_pseudoUpperWaveScaled_eq_zero {N α E M k z : ℝ} {n : ℕ}
    (hz : z ≠ 0) (hEM : E - M ≠ 0) (hden : pseudoDenomScaled α E M z ≠ 0)
    (hspec : E ^ 2 - M ^ 2 = 2 * α ^ 2 * ((n : ℝ) - 2)) :
    pseudoSymmUpperOp k M E (pseudoPotentialScaled α E M) (pseudoTensorScaled α k E M)
      (pseudoUpperWaveScaled N α E M n) z = 0 := by
  let Ω : Set ℝ := {t : ℝ | pseudoDenomScaled α E M t ≠ 0}
  have hΩ : IsOpen Ω := (continuous_pseudoDenomScaled α E M).isOpen_preimage _ isOpen_ne
  let F1 : ℝ → ℝ := fun t ↦ N * (Polynomial.exceptionalHermitePolyR [1, 1] n).eval (α * t)
  have hgauge := secondOrderLinearOp_pseudospinGauge (Ω := Ω) (E := E) (mass := M) (k := k)
    (M := pseudoGaugeM α E M) (μ := pseudoMuScaled α E M) (V := pseudoPotentialScaled α E M)
    (U := pseudoTensorScaled α k E M) (F := pseudoUpperWaveScaled N α E M n) (F1 := F1)
    hΩ hden (fun _ ht ↦ hasDerivAt_pseudoGaugeM hEM ht)
    (fun _ ht ↦ pseudoUpperWaveScaled_eq_expGauge hEM ht)
    (contDiffAt_pseudoMuScaled hEM hden 1)
    (contDiffAt_const.mul ((contDiff_poly_eval _ 2).contDiffAt.comp z (by fun_prop)))
  let P := Polynomial.exceptionalHermitePolyR [1, 1] n
  have hdF1 : deriv F1 = fun t ↦ N * α * P.derivative.eval (α * t) := by
    ext t; have ht : HasDerivAt (fun s : ℝ ↦ α * s) α t := by
      simpa using (hasDerivAt_id' t).const_mul α
    exact (((Polynomial.hasDerivAt P (α * t)).comp t ht).const_mul N).deriv.trans (by ring)
  have hddF1 : deriv (deriv F1) z = N * α ^ 2 * P.derivative.derivative.eval (α * z) := by
    rw [hdF1]; have hz' : HasDerivAt (fun t : ℝ ↦ α * t) α z := by
      simpa using (hasDerivAt_id' z).const_mul α
    exact (((Polynomial.hasDerivAt P.derivative (α * z)).comp z hz').const_mul
      (N * α)).deriv.trans (by ring)
  have h2nd : ODE.secondOrderLinearOp 1
      (pseudospinGaugeG E M (pseudoPotentialScaled α E M) (pseudoMuScaled α E M))
      (pseudospinGaugeH E M k (pseudoPotentialScaled α E M) (pseudoTensorScaled α k E M)
        (pseudoMuScaled α E M)) F1 z = 0 := by
    rw [secondOrderLinearOp_one_apply, pseudospinGaugeG_eq_exceptionalHermiteScaled hEM hden,
      pseudospinGaugeH_eq_exceptionalHermiteScaled hz hEM hden hspec, hddF1, congrFun hdF1 z]
    dsimp only [F1]; have hode := exceptionalHermite_one_one_ode n (α * z); dsimp only at hode
    linear_combination (N * α ^ 2) * hode
  have hneg : pseudoSymmUpperOp k M E (pseudoPotentialScaled α E M)
      (pseudoTensorScaled α k E M) (pseudoUpperWaveScaled N α E M n) z =
      -ODE.secondOrderLinearOp 1 (pseudospinBarG E M (pseudoPotentialScaled α E M))
        (pseudospinBarH E M k (pseudoPotentialScaled α E M) (pseudoTensorScaled α k E M))
        (pseudoUpperWaveScaled N α E M n) z := by
    rw [pseudoSymmUpperOp_apply, secondOrderLinearOp_one_apply, pseudospinBarG_apply,
      pseudospinBarH_apply]; ring
  rw [hneg, hgauge, h2nd, mul_zero, neg_zero]

/-- Specialization of `pseudoSymmUpperOp_pseudoUpperWaveScaled_eq_zero` to `α = 1`. -/
theorem pseudoSymmUpperOp_pseudoUpperWave_eq_zero {N E M k r : ℝ} {n : ℕ}
    (hr : r ≠ 0) (hEM : E - M ≠ 0) (hden : pseudoDenom E M r ≠ 0)
    (hspec : E ^ 2 - M ^ 2 = 2 * ((n : ℝ) - 2)) :
    pseudoSymmUpperOp k M E (pseudoPotential E M) (pseudoTensor k E M)
      (pseudoUpperWave N E M n) r = 0 := by
  rw [pseudoPotential_eq_scaled, pseudoTensor_eq_scaled]
  exact pseudoSymmUpperOp_pseudoUpperWaveScaled_eq_zero hr hEM
    (by rw [← pseudoDenom_apply]; exact hden) (by simpa using hspec)

/-- Full radial Dirac solution (`α`-scaled): `(pseudoUpperWaveScaled, pseudoLowerWaveScaled)`
solves the coupled pseudospin-symmetric radial Dirac system on any domain `Ω` where `z ≠ 0` and
`pseudoDenomScaled α E M z ≠ 0`, provided `E - M ≠ 0` and
`E ^ 2 - M ^ 2 = 2 * α ^ 2 * ((n : ℝ) - 2)`. -/
theorem isRadialDiracSolOn_pseudoWaveScaled {N α k M E : ℝ} {n : ℕ} {Ω : Set ℝ}
    (hEM : E - M ≠ 0) (hspec : E ^ 2 - M ^ 2 = 2 * α ^ 2 * ((n : ℝ) - 2))
    (hΩ : ∀ z ∈ Ω, z ≠ 0 ∧ pseudoDenomScaled α E M z ≠ 0) :
    IsRadialDiracSolOn k M E (pseudoPotentialScaled α E M) (-pseudoPotentialScaled α E M)
      (pseudoTensorScaled α k E M) (pseudoUpperWaveScaled N α E M n)
      (pseudoLowerWaveScaled N α k E M n) Ω :=
  dirac_of_pseudoSymm_upper_ode (fun z hz ↦ (hΩ z hz).1)
    (fun z hz ↦ add_sub_two_mul_pseudoPotentialScaled_ne_zero hEM (hΩ z hz).2)
    (fun z _ ↦ (contDiffAt_pseudoPotentialScaled α E M z 1).differentiableAt (by norm_num))
    (fun z hz ↦ differentiableAt_pseudoTensorScaled (hΩ z hz).1 (hΩ z hz).2)
    (fun z hz ↦ contDiffAt_pseudoUpperWaveScaled hEM (hΩ z hz).2 2)
    (fun z hz ↦ pseudoSymmUpperOp_pseudoUpperWaveScaled_eq_zero
      (hΩ z hz).1 hEM (hΩ z hz).2 hspec)

/-- Full radial Dirac solution (`α = 1`): `(pseudoUpperWave, pseudoLowerWave)` solves the
coupled pseudospin-symmetric radial Dirac system on `Ω`. -/
theorem isRadialDiracSolOn_pseudoWave {N k M E : ℝ} {n : ℕ} {Ω : Set ℝ}
    (hEM : E - M ≠ 0) (hspec : E ^ 2 - M ^ 2 = 2 * ((n : ℝ) - 2))
    (hΩ : ∀ r ∈ Ω, r ≠ 0 ∧ pseudoDenom E M r ≠ 0) :
    IsRadialDiracSolOn k M E (pseudoPotential E M) (-pseudoPotential E M)
      (pseudoTensor k E M) (pseudoUpperWave N E M n) (pseudoLowerWave N k E M n) Ω := by
  rw [pseudoPotential_eq_scaled, pseudoTensor_eq_scaled]
  exact isRadialDiracSolOn_pseudoWaveScaled hEM (by simpa using hspec)
    (fun r hr ↦ ⟨(hΩ r hr).1, by rw [← pseudoDenom_apply]; exact (hΩ r hr).2⟩)

/-- Lower pseudospin-symmetric second-order ODE (`α`-scaled): `pseudoLowerWaveScaled` solves
`pseudoSymmLowerOp = 0` on open `Ω`. -/
theorem pseudoSymmLowerOp_pseudoLowerWaveScaled_eq_zero {N α k M E : ℝ} {n : ℕ} {Ω : Set ℝ}
    (hΩ_open : IsOpen Ω) (hEM : E - M ≠ 0)
    (hspec : E ^ 2 - M ^ 2 = 2 * α ^ 2 * ((n : ℝ) - 2))
    (hΩ : ∀ z ∈ Ω, z ≠ 0 ∧ pseudoDenomScaled α E M z ≠ 0) {z : ℝ} (hz : z ∈ Ω) :
    pseudoSymmLowerOp k M E (pseudoPotentialScaled α E M) (pseudoTensorScaled α k E M)
      (pseudoLowerWaveScaled N α k E M n) z = 0 :=
  (pseudoSymm_lower_ode_of_dirac hΩ_open (isRadialDiracSolOn_pseudoWaveScaled hEM hspec hΩ)
    hz (hΩ z hz).1 (differentiableAt_pseudoTensorScaled (hΩ z hz).1 (hΩ z hz).2)).2

/-- Lower pseudospin-symmetric second-order ODE (`α = 1`): `pseudoLowerWave` solves
`pseudoSymmLowerOp = 0` on open `Ω`. -/
theorem pseudoSymmLowerOp_pseudoLowerWave_eq_zero {N k M E : ℝ} {n : ℕ} {Ω : Set ℝ}
    (hΩ_open : IsOpen Ω) (hEM : E - M ≠ 0) (hspec : E ^ 2 - M ^ 2 = 2 * ((n : ℝ) - 2))
    (hΩ : ∀ r ∈ Ω, r ≠ 0 ∧ pseudoDenom E M r ≠ 0) {r : ℝ} (hr : r ∈ Ω) :
    pseudoSymmLowerOp k M E (pseudoPotential E M) (pseudoTensor k E M)
      (pseudoLowerWave N k E M n) r = 0 :=
  (pseudoSymm_lower_ode_of_dirac hΩ_open (isRadialDiracSolOn_pseudoWave hEM hspec hΩ)
    hr (hΩ r hr).1 (differentiableAt_pseudoTensor (hΩ r hr).1 (hΩ r hr).2)).2

private lemma pseudoLowerWaveScaled_eq_reduced {N α k E M : ℝ} {n : ℕ} {z : ℝ}
    (hEM : E - M ≠ 0) (hden : pseudoDenomScaled α E M z ≠ 0) :
    let D := fun t : ℝ ↦ E + M - 2 * pseudoPotentialScaled α E M t
    let A := fun t : ℝ ↦ N * Real.exp (-(α * t) ^ 2 / 2) *
      (Polynomial.exceptionalHermitePolyR [1, 1] n).eval (α * t) / (1 + 2 * (α * t) ^ 2)
    pseudoLowerWaveScaled N α k E M n z = (Real.sqrt |D z| * deriv A z) / D z := by
  dsimp only
  let D : ℝ → ℝ := fun t ↦ E + M - 2 * pseudoPotentialScaled α E M t
  let A : ℝ → ℝ := fun t ↦ N * Real.exp (-(α * t) ^ 2 / 2) *
    (Polynomial.exceptionalHermitePolyR [1, 1] n).eval (α * t) / (1 + 2 * (α * t) ^ 2)
  have hopen : IsOpen {t : ℝ | pseudoDenomScaled α E M t ≠ 0} :=
    (continuous_pseudoDenomScaled α E M).isOpen_preimage _ isOpen_ne
  have hDz := add_sub_two_mul_pseudoPotentialScaled_ne_zero hEM hden
  have hev : pseudoUpperWaveScaled N α E M n =ᶠ[𝓝 z]
      fun t ↦ Real.exp (Real.log (D t) / 2) * A t := by
    filter_upwards [hopen.mem_nhds hden] with t ht
    rw [pseudoUpperWaveScaled_apply, exp_half_log_eq_sqrt_abs
      (add_sub_two_mul_pseudoPotentialScaled_ne_zero hEM ht)]; dsimp only [D, A]; ring
  have hV_deriv := ((contDiffAt_pseudoPotentialScaled α E M z 1).differentiableAt
    (by norm_num)).hasDerivAt
  have hD_deriv : HasDerivAt D (-2 * deriv (pseudoPotentialScaled α E M) z) z :=
    ((hasDerivAt_const z (E + M)).fun_sub (hV_deriv.const_mul 2)).congr_deriv (by ring)
  have hexp_deriv : HasDerivAt (fun t ↦ Real.exp (Real.log (D t) / 2))
      (Real.exp (Real.log (D z) / 2) * (-deriv (pseudoPotentialScaled α E M) z / D z)) z :=
    (((hD_deriv.log hDz).div_const 2).exp).congr_deriv (by ring)
  have hA_cd : ContDiffAt ℝ 1 A z :=
    ((contDiffAt_const.mul (Real.contDiff_exp.contDiffAt.comp z (by fun_prop))).mul
      ((contDiff_poly_eval _ 1).contDiffAt.comp z (by fun_prop))).div (by fun_prop) (by positivity)
  have hdF : deriv (pseudoUpperWaveScaled N α E M n) z =
      Real.sqrt |D z| * (-deriv (pseudoPotentialScaled α E M) z / D z) * A z +
        Real.sqrt |D z| * deriv A z := by
    rw [hev.deriv_eq, (hexp_deriv.fun_mul (hA_cd.differentiableAt
      (by norm_num)).hasDerivAt).deriv, exp_half_log_eq_sqrt_abs hDz]
  have hU_sub : k / z - pseudoTensorScaled α k E M z =
      deriv (pseudoPotentialScaled α E M) z / D z := by
    rw [pseudoTensorScaled_eq_derived hEM hden]; dsimp only [D]; ring
  have hF_eq : pseudoUpperWaveScaled N α E M n z = Real.sqrt |D z| * A z := by
    rw [pseudoUpperWaveScaled_apply]; dsimp only [D, A]; ring
  rw [pseudoLowerWaveScaled_apply, hdF, hU_sub, hF_eq, show M + E = E + M by ring]
  change _ / D z = _; ring

/-! ### 4. Joint Non-Vacuity Witnesses (`n = 3` and `n = 4`) -/

private lemma deriv_exp_neg_half_mul_poly_div (p : Polynomial ℝ) (r : ℝ) :
    deriv (fun t : ℝ ↦ Real.exp (-t ^ 2 / 2) * p.eval t / (1 + 2 * t ^ 2)) r =
      Real.exp (-r ^ 2 / 2) *
        (((p.derivative.eval r - r * p.eval r) * (1 + 2 * r ^ 2) - 4 * r * p.eval r) /
          (1 + 2 * r ^ 2) ^ 2) := by
  have hhalf : HasDerivAt (fun t : ℝ ↦ -t ^ 2 / 2) (-r) r := by
    simpa using (((hasDerivAt_id' r).fun_pow 2).fun_neg.div_const 2).congr_deriv (by ring)
  have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-t ^ 2 / 2)) (-r * Real.exp (-r ^ 2 / 2)) r := by
    simpa [mul_comm] using hhalf.exp
  have hden : HasDerivAt (fun t : ℝ ↦ 1 + 2 * t ^ 2) (4 * r) r :=
    ((hasDerivAt_const r (1 : ℝ)).fun_add
      (((hasDerivAt_id' r).fun_pow 2).const_mul 2)).congr_deriv (by ring)
  refine ((hexp.fun_mul (Polynomial.hasDerivAt p r)).fun_div hden (by positivity)).deriv.trans ?_
  have hpos : 1 + 2 * r ^ 2 ≠ 0 := by positivity
  field_simp; ring

private lemma pseudoUpperWave_ne_zero_of_eval_ne_zero {E M r : ℝ} {n : ℕ}
    (hEM : E - M ≠ 0) (hden : pseudoDenom E M r ≠ 0)
    (hP : (Polynomial.exceptionalHermitePolyR [1, 1] n).eval r ≠ 0) :
    pseudoUpperWave 1 E M n r ≠ 0 := by
  rw [pseudoUpperWave_apply, pseudoUpperWaveScaled_apply]
  have hD := add_sub_two_mul_pseudoPotentialScaled_ne_zero (α := 1) hEM
    (by rw [← pseudoDenom_apply]; exact hden)
  exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero one_ne_zero
    (Real.sqrt_pos.mpr (abs_pos.mpr hD)).ne') (Real.exp_ne_zero _)) (by simpa using hP))
    (by positivity)

private lemma pseudoLowerWave_one_half_ne_zero {k E M : ℝ} {n : ℕ}
    (hEM : E - M ≠ 0) (hden : pseudoDenom E M (1 / 2) ≠ 0) (P : Polynomial ℝ)
    (hP : Polynomial.exceptionalHermitePolyR [1, 1] n = P)
    (hd : (P.derivative.eval (1 / 2) - (1 / 2) * P.eval (1 / 2)) * (1 + 2 * (1 / 2 : ℝ) ^ 2) -
      4 * (1 / 2) * P.eval (1 / 2) ≠ 0) :
    pseudoLowerWave 1 k E M n (1 / 2) ≠ 0 := by
  have hden' : pseudoDenomScaled 1 E M (1 / 2) ≠ 0 := by rw [← pseudoDenom_apply]; exact hden
  have hred := pseudoLowerWaveScaled_eq_reduced (N := 1) (α := 1) (k := k) (E := E) (M := M)
    (n := n) (z := 1 / 2) hEM hden'
  dsimp only at hred; rw [pseudoLowerWave_apply, hred]
  have hD := add_sub_two_mul_pseudoPotentialScaled_ne_zero hEM hden'
  have hA_eq : (fun t : ℝ ↦ 1 * Real.exp (-(1 * t) ^ 2 / 2) *
        (Polynomial.exceptionalHermitePolyR [1, 1] n).eval (1 * t) / (1 + 2 * (1 * t) ^ 2)) =
      fun t : ℝ ↦ Real.exp (-t ^ 2 / 2) * P.eval t / (1 + 2 * t ^ 2) := by
    ext t; rw [hP]; simp
  rw [hA_eq, deriv_exp_neg_half_mul_poly_div]
  exact div_ne_zero (mul_ne_zero (Real.sqrt_pos.mpr (abs_pos.mpr hD)).ne'
    (mul_ne_zero (Real.exp_ne_zero _) (div_ne_zero hd (by norm_num)))) hD

/-- Joint non-vacuity witness for `n = 0`, `M = 5 / 2`, `E = 3 / 2`, `k = 1`, `N = 1` on
`Set.Ioo (1 / 2) 1`: `(F_0, G_0)` solves the pseudospin-symmetric radial Dirac system on
`Set.Ioo (1 / 2) 1` and `F_0` is everywhere nonzero on `Set.Ioo (1 / 2) 1` (showing `n = 0` gives
a non-degenerate Dirac solution whenever `M^2 > 4`). -/
theorem pseudoWave_witness_zero :
    IsRadialDiracSolOn 1 (5 / 2) (3 / 2) (pseudoPotential (3 / 2) (5 / 2))
        (-pseudoPotential (3 / 2) (5 / 2)) (pseudoTensor 1 (3 / 2) (5 / 2))
        (pseudoUpperWave 1 (3 / 2) (5 / 2) 0) (pseudoLowerWave 1 1 (3 / 2) (5 / 2) 0)
        (Set.Ioo (1 / 2) 1) ∧
      ∀ r ∈ Set.Ioo (1 / 2 : ℝ) 1, pseudoUpperWave 1 (3 / 2) (5 / 2) 0 r ≠ 0 := by
  have hEM : (3 / 2 : ℝ) - 5 / 2 ≠ 0 := by norm_num
  have hΩ : ∀ r ∈ Set.Ioo (1 / 2 : ℝ) 1, r ≠ 0 ∧ pseudoDenom (3 / 2) (5 / 2) r ≠ 0 := by
    intro r hr
    refine ⟨by linarith [hr.1], ne_of_gt ?_⟩
    rw [pseudoDenom_eq]
    have hr2 : (1 / 4 : ℝ) < r ^ 2 := by nlinarith [hr.1]
    have hr4 : 0 ≤ r ^ 4 := by positivity
    have hr6 : 0 ≤ r ^ 6 := by positivity
    linarith [show -9 + 13 * r ^ 2 + 4 * r ^ 6 - ((3 / 2 : ℝ) ^ 2 - (5 / 2) ^ 2) *
        (1 + 2 * r ^ 2) ^ 2 = 4 * r ^ 6 + 16 * r ^ 4 + 29 * r ^ 2 - 5 by ring]
  have hP0 : ∀ r : ℝ, (Polynomial.exceptionalHermitePolyR [1, 1] 0).eval r = 16 := fun r ↦ by
    rw [Polynomial.exceptionalHermitePolyR_def, Polynomial.exceptionalHermitePoly_one_one_zero]
    simp
  exact ⟨isRadialDiracSolOn_pseudoWave hEM (by norm_num) hΩ, fun r hr ↦
    pseudoUpperWave_ne_zero_of_eval_ne_zero hEM (hΩ r hr).2 (by rw [hP0]; norm_num)⟩

/-- Non-vanishing of `pseudoDenom (3 / 2) (1 / 2) r` on `Set.Ioo 0 1`. -/
theorem pseudoDenom_witness_three_neg {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    pseudoDenom (3 / 2) (1 / 2) r < 0 := by
  rw [pseudoDenom_eq]
  have hr2 : r ^ 2 < 1 := by nlinarith [hr.1, hr.2]
  have hr4 : 0 ≤ r ^ 4 := by positivity
  have hr6 : r ^ 6 < 1 := by nlinarith [hr.1, hr.2, hr2, hr4]
  nlinarith

/-- Joint non-vacuity witness for `n = 3`, `M = 1 / 2`, `E = 3 / 2`, `k = 1`, `N = 1` on
`Set.Ioo 0 1`: `(F_3, G_3)` solves the pseudospin-symmetric radial Dirac system on
`Set.Ioo 0 1`, `F_3` is everywhere nonzero on `Set.Ioo 0 1`, and `G_3 (1 / 2) ≠ 0`. -/
theorem pseudoWave_witness_three :
    IsRadialDiracSolOn 1 (1 / 2) (3 / 2) (pseudoPotential (3 / 2) (1 / 2))
        (-pseudoPotential (3 / 2) (1 / 2)) (pseudoTensor 1 (3 / 2) (1 / 2))
        (pseudoUpperWave 1 (3 / 2) (1 / 2) 3) (pseudoLowerWave 1 1 (3 / 2) (1 / 2) 3)
        (Set.Ioo 0 1) ∧
      (∀ r ∈ Set.Ioo (0 : ℝ) 1, pseudoUpperWave 1 (3 / 2) (1 / 2) 3 r ≠ 0) ∧
      pseudoLowerWave 1 1 (3 / 2) (1 / 2) 3 (1 / 2) ≠ 0 := by
  have hEM : (3 / 2 : ℝ) - 1 / 2 ≠ 0 := by norm_num
  have hspec : (3 / 2 : ℝ) ^ 2 - (1 / 2) ^ 2 = 2 * ((3 : ℝ) - 2) := by norm_num
  have hΩ : ∀ r ∈ Set.Ioo (0 : ℝ) 1, r ≠ 0 ∧ pseudoDenom (3 / 2) (1 / 2) r ≠ 0 :=
    fun r hr ↦ ⟨ne_of_gt hr.1, (pseudoDenom_witness_three_neg hr).ne⟩
  let P3 : Polynomial ℝ := 128 * Polynomial.X ^ 3 + 192 * Polynomial.X
  have hP3 : Polynomial.exceptionalHermitePolyR [1, 1] 3 = P3 := by
    rw [Polynomial.exceptionalHermitePolyR_def, Polynomial.exceptionalHermitePoly_one_one_three]
    simp [P3]
  refine ⟨isRadialDiracSolOn_pseudoWave hEM hspec hΩ, fun r hr ↦
      pseudoUpperWave_ne_zero_of_eval_ne_zero hEM (hΩ r hr).2 ?_,
      pseudoLowerWave_one_half_ne_zero hEM (hΩ (1 / 2) ⟨by norm_num, by norm_num⟩).2 P3 hP3 ?_⟩
  · rw [hP3]; simp only [P3, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat,
      Polynomial.eval_pow, Polynomial.eval_X]
    have hr1 : 0 < r := hr.1; positivity
  · simp [P3]; norm_num

/-- Non-vanishing of `pseudoDenom (5 / 2) (3 / 2) r` on `Set.Ioo 0 1`. -/
theorem pseudoDenom_witness_four_neg {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    pseudoDenom (5 / 2) (3 / 2) r < 0 := by
  rw [pseudoDenom_eq]
  have hr2 : r ^ 2 < 1 := by nlinarith [hr.1, hr.2]
  have hr4 : 0 ≤ r ^ 4 := by positivity
  have hr6 : r ^ 6 < 1 := by nlinarith [hr.1, hr.2, hr2, hr4]
  nlinarith

/-- Joint non-vacuity witness for `n = 4`, `M = 3 / 2`, `E = 5 / 2`, `k = 1`, `N = 1` on
`Set.Ioo 0 1`: `(F_4, G_4)` solves the pseudospin-symmetric radial Dirac system on
`Set.Ioo 0 1`, `F_4` is nonzero on both `Set.Ioo (1 / 2) 1` and `Set.Ioo 0 (1 / 4)` (straddling
the radial node in `(0, 1)`), and `G_4 (1 / 2) ≠ 0`. -/
theorem pseudoWave_witness_four :
    IsRadialDiracSolOn 1 (3 / 2) (5 / 2) (pseudoPotential (5 / 2) (3 / 2))
        (-pseudoPotential (5 / 2) (3 / 2)) (pseudoTensor 1 (5 / 2) (3 / 2))
        (pseudoUpperWave 1 (5 / 2) (3 / 2) 4) (pseudoLowerWave 1 1 (5 / 2) (3 / 2) 4)
        (Set.Ioo 0 1) ∧
      (∀ r ∈ Set.Ioo (1 / 2 : ℝ) 1, pseudoUpperWave 1 (5 / 2) (3 / 2) 4 r ≠ 0) ∧
      (∀ r ∈ Set.Ioo (0 : ℝ) (1 / 4), pseudoUpperWave 1 (5 / 2) (3 / 2) 4 r ≠ 0) ∧
      pseudoLowerWave 1 1 (5 / 2) (3 / 2) 4 (1 / 2) ≠ 0 := by
  have hEM : (5 / 2 : ℝ) - 3 / 2 ≠ 0 := by norm_num
  have hspec : (5 / 2 : ℝ) ^ 2 - (3 / 2) ^ 2 = 2 * ((4 : ℝ) - 2) := by norm_num
  have hΩ : ∀ r ∈ Set.Ioo (0 : ℝ) 1, r ≠ 0 ∧ pseudoDenom (5 / 2) (3 / 2) r ≠ 0 :=
    fun r hr ↦ ⟨ne_of_gt hr.1, (pseudoDenom_witness_four_neg hr).ne⟩
  let P4 : Polynomial ℝ := 768 * Polynomial.X ^ 4 + 768 * Polynomial.X ^ 2 - 192
  have hP4 : Polynomial.exceptionalHermitePolyR [1, 1] 4 = P4 := by
    rw [Polynomial.exceptionalHermitePolyR_def, Polynomial.exceptionalHermitePoly_one_one_four]
    simp [P4]
  refine ⟨isRadialDiracSolOn_pseudoWave hEM hspec hΩ,
      fun r hr ↦ pseudoUpperWave_ne_zero_of_eval_ne_zero hEM (hΩ r ⟨by linarith [hr.1], hr.2⟩).2 ?_,
      fun r hr ↦ pseudoUpperWave_ne_zero_of_eval_ne_zero hEM (hΩ r ⟨hr.1, by linarith [hr.2]⟩).2 ?_,
      pseudoLowerWave_one_half_ne_zero hEM (hΩ (1 / 2) ⟨by norm_num, by norm_num⟩).2 P4 hP4 ?_⟩
  · rw [hP4]; simp only [P4, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_ofNat, Polynomial.eval_pow, Polynomial.eval_X]
    have hr2 : (1 / 4 : ℝ) < r ^ 2 := by nlinarith [hr.1]
    have hr4 : 0 ≤ r ^ 4 := by positivity
    nlinarith
  · rw [hP4]; simp only [P4, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_ofNat, Polynomial.eval_pow, Polynomial.eval_X]
    have hr2 : r ^ 2 < 1 / 16 := by nlinarith [hr.1, hr.2]
    have hr4 : r ^ 4 < 1 / 256 := by nlinarith [hr.1, hr.2, hr2]
    nlinarith
  · simp [P4]; norm_num

end Papers.arxiv_2107_13644

end
