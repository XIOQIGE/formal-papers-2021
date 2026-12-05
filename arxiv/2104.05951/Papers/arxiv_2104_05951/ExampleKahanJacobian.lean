module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G. R. W. Quispel, D. I. McLaren, C.
   Evripidou, "Deducing properties of ODEs from their discretization", arXiv:2104.05951 (v1),
   https://arxiv.org/abs/2104.05951. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_05951.KahanDiscretization

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Instances.Matrix

/-!
# Appendix Polynomial Factors and Rational Kahan Jacobian for the 3D Benchmark ODE

Formalization under standard Lean axioms of the six Appendix polynomial factors `K₁`, `K₂`, `K₃`,
`K₄`, `D₁`, `D₂`, the Kahan resolvent determinant factorization `det M_h(u) = D₁(u, h) D₂(u, h)`,
the closed-form rational coordinate expression of `exampleQuadraticField.kahanMap h u`, and the
rational Jacobian determinant factorization
`det(∂Φ_h(u) / ∂u) = (K₁ K₂ K₃ K₄) / (D₁ D₂⁴)` from the Appendix of G. R. W. Quispel,
D. I. McLaren, and C. Evripidou, *Deducing properties of ODEs from their discretization*
(`arXiv:2104.05951v1`).

## Main declarations

- **Polynomial and coordinate factors**: `polyK1`–`polyK4`, `polyD1`–`polyD2`,
  `factorK1`–`factorK4`, `factorD1`–`factorD2`, `eval_polyK1`–`eval_polyD2`.
- **Total degrees and non-vanishing**: `totalDegree_polyK1`–`totalDegree_polyD2`,
  `polyK1_ne_zero`–`polyD2_ne_zero`.
- **Resolvent determinant and explicit rational Kahan map**: `det_kahanMatrix_exampleOde`,
  `isUnit_det_kahanMatrix_exampleOde_iff`, `kahanMap_exampleOde_eq`,
  `kahanMap_exampleOde_zero`–`kahanMap_exampleOde_two`.
- **Regularity, Jacobian factorization, and birational non-vacuity**:
  `continuous_factorK1`–`continuous_factorD2`, `isOpen_regularDomain_exampleOde`,
  `nonempty_regularDomain_exampleOde`, `differentiableAt_kahanMap_exampleOde`,
  `det_jacobianMatrix_kahanMap_exampleOde`, `birational_regular_witness_exampleOde`,
  `zero_mem_birationalDomain_exampleOde`.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2104_05951

noncomputable section

/-! ### 1. Appendix Polynomial Factors and Coordinate Evaluations -/

section AppendixFactors

section
open MvPolynomial

/-- First numerator factor polynomial `K₁` of the Kahan Jacobian determinant for `exampleOde`. -/
@[expose] def polyK1 (h : ℝ) : MvPolynomial (Fin 3) ℝ :=
  C (-(1 / 4) * h ^ 2) * X 1 + C ((3 / 4) * h ^ 2) * X 2 - C ((3 / 4) * h ^ 2) -
    C ((1 / 2) * h) * X 2 - C h + 1
lemma polyK1_def (h : ℝ) : polyK1 h =
    C (-(1 / 4) * h ^ 2) * X 1 + C ((3 / 4) * h ^ 2) * X 2 - C ((3 / 4) * h ^ 2) -
      C ((1 / 2) * h) * X 2 - C h + 1 := rfl
@[simp, grind =] lemma polyK1_zero : polyK1 0 = 1 := by simp [polyK1_def]

/-- Second numerator factor polynomial `K₂` of the Kahan Jacobian determinant for `exampleOde`. -/
@[expose] def polyK2 (h : ℝ) : MvPolynomial (Fin 3) ℝ :=
  C (-(1 / 4) * h ^ 2) * X 1 - C ((1 / 4) * h ^ 2) * X 2 - C ((3 / 4) * h ^ 2) -
    C ((1 / 2) * h) * X 2 + C h + 1
lemma polyK2_def (h : ℝ) : polyK2 h =
    C (-(1 / 4) * h ^ 2) * X 1 - C ((1 / 4) * h ^ 2) * X 2 - C ((3 / 4) * h ^ 2) -
      C ((1 / 2) * h) * X 2 + C h + 1 := rfl
@[simp, grind =] lemma polyK2_zero : polyK2 0 = 1 := by simp [polyK2_def]

/-- Third numerator factor polynomial `K₃` of the Kahan Jacobian determinant for `exampleOde`. -/
@[expose] def polyK3 (h : ℝ) : MvPolynomial (Fin 3) ℝ :=
  C (-(1 / 4) * h ^ 2) * X 1 - C ((3 / 4) * h ^ 2) * X 2 + C ((3 / 4) * h ^ 2) -
    C ((1 / 2) * h) * X 2 + C (2 * h) + 1
lemma polyK3_def (h : ℝ) : polyK3 h =
    C (-(1 / 4) * h ^ 2) * X 1 - C ((3 / 4) * h ^ 2) * X 2 + C ((3 / 4) * h ^ 2) -
      C ((1 / 2) * h) * X 2 + C (2 * h) + 1 := rfl
@[simp, grind =] lemma polyK3_zero : polyK3 0 = 1 := by simp [polyK3_def]

/-- Fourth numerator factor polynomial `K₄` of the Kahan Jacobian determinant for `exampleOde`. -/
@[expose] def polyK4 (h : ℝ) : MvPolynomial (Fin 3) ℝ :=
  C ((1 / 8) * h ^ 3) * X 1 * X 2 - C ((1 / 8) * h ^ 3) * X 2 ^ 2 -
    C ((1 / 4) * h ^ 3) * X 1 + C ((7 / 8) * h ^ 3) * X 2 + C ((1 / 4) * h ^ 2) * X 2 ^ 2 -
    C ((3 / 4) * h ^ 3) - C ((1 / 4) * h ^ 2) * X 1 - C ((1 / 4) * h ^ 2) * X 2 -
    C ((5 / 4) * h ^ 2) - C h * X 2 + C h + 1
lemma polyK4_def (h : ℝ) : polyK4 h =
    C ((1 / 8) * h ^ 3) * X 1 * X 2 - C ((1 / 8) * h ^ 3) * X 2 ^ 2 -
      C ((1 / 4) * h ^ 3) * X 1 + C ((7 / 8) * h ^ 3) * X 2 + C ((1 / 4) * h ^ 2) * X 2 ^ 2 -
      C ((3 / 4) * h ^ 3) - C ((1 / 4) * h ^ 2) * X 1 - C ((1 / 4) * h ^ 2) * X 2 -
      C ((5 / 4) * h ^ 2) - C h * X 2 + C h + 1 := rfl
@[simp, grind =] lemma polyK4_zero : polyK4 0 = 1 := by simp [polyK4_def]

/-- First denominator factor polynomial `D₁` of the Kahan Jacobian determinant for `exampleOde`. -/
@[expose] def polyD1 (h : ℝ) : MvPolynomial (Fin 3) ℝ := C (-(1 / 2) * h) * X 2 + C h + 1
lemma polyD1_def (h : ℝ) : polyD1 h = C (-(1 / 2) * h) * X 2 + C h + 1 := rfl
@[simp, grind =] lemma polyD1_zero : polyD1 0 = 1 := by simp [polyD1_def]

/-- Second denominator factor polynomial `D₂` of the Kahan Jacobian determinant for `exampleOde`. -/
@[expose] def polyD2 (h : ℝ) : MvPolynomial (Fin 3) ℝ :=
  C ((1 / 2) * h ^ 2) * X 2 ^ 2 + C ((1 / 4) * h ^ 2) * X 1 - C ((5 / 4) * h ^ 2) * X 2 +
    C ((3 / 4) * h ^ 2) - C ((3 / 2) * h) * X 2 + C (2 * h) + 1
lemma polyD2_def (h : ℝ) : polyD2 h =
    C ((1 / 2) * h ^ 2) * X 2 ^ 2 + C ((1 / 4) * h ^ 2) * X 1 - C ((5 / 4) * h ^ 2) * X 2 +
      C ((3 / 4) * h ^ 2) - C ((3 / 2) * h) * X 2 + C (2 * h) + 1 := rfl
@[simp, grind =] lemma polyD2_zero : polyD2 0 = 1 := by simp [polyD2_def]

end

/-- Coordinate evaluation function `K₁(u, h)` of `polyK1 h` on `Fin 3 → ℝ`. -/
@[expose] def factorK1 (u : Fin 3 → ℝ) (h : ℝ) : ℝ :=
  -(1 / 4) * h ^ 2 * u 1 + (3 / 4) * h ^ 2 * u 2 - (3 / 4) * h ^ 2 - (1 / 2) * h * u 2 - h + 1
lemma factorK1_def (u : Fin 3 → ℝ) (h : ℝ) : factorK1 u h =
    -(1 / 4) * h ^ 2 * u 1 + (3 / 4) * h ^ 2 * u 2 - (3 / 4) * h ^ 2 -
      (1 / 2) * h * u 2 - h + 1 := rfl
@[simp, grind =] lemma factorK1_zero (u : Fin 3 → ℝ) : factorK1 u 0 = 1 := by simp [factorK1_def]

/-- Coordinate evaluation function `K₂(u, h)` of `polyK2 h` on `Fin 3 → ℝ`. -/
@[expose] def factorK2 (u : Fin 3 → ℝ) (h : ℝ) : ℝ :=
  -(1 / 4) * h ^ 2 * u 1 - (1 / 4) * h ^ 2 * u 2 - (3 / 4) * h ^ 2 - (1 / 2) * h * u 2 + h + 1
lemma factorK2_def (u : Fin 3 → ℝ) (h : ℝ) : factorK2 u h =
    -(1 / 4) * h ^ 2 * u 1 - (1 / 4) * h ^ 2 * u 2 - (3 / 4) * h ^ 2 -
      (1 / 2) * h * u 2 + h + 1 := rfl
@[simp, grind =] lemma factorK2_zero (u : Fin 3 → ℝ) : factorK2 u 0 = 1 := by simp [factorK2_def]

/-- Coordinate evaluation function `K₃(u, h)` of `polyK3 h` on `Fin 3 → ℝ`. -/
@[expose] def factorK3 (u : Fin 3 → ℝ) (h : ℝ) : ℝ :=
  -(1 / 4) * h ^ 2 * u 1 - (3 / 4) * h ^ 2 * u 2 + (3 / 4) * h ^ 2 -
    (1 / 2) * h * u 2 + 2 * h + 1
lemma factorK3_def (u : Fin 3 → ℝ) (h : ℝ) : factorK3 u h =
    -(1 / 4) * h ^ 2 * u 1 - (3 / 4) * h ^ 2 * u 2 + (3 / 4) * h ^ 2 -
      (1 / 2) * h * u 2 + 2 * h + 1 := rfl
@[simp, grind =] lemma factorK3_zero (u : Fin 3 → ℝ) : factorK3 u 0 = 1 := by simp [factorK3_def]

/-- Coordinate evaluation function `K₄(u, h)` of `polyK4 h` on `Fin 3 → ℝ`. -/
@[expose] def factorK4 (u : Fin 3 → ℝ) (h : ℝ) : ℝ :=
  (1 / 8) * h ^ 3 * u 1 * u 2 - (1 / 8) * h ^ 3 * u 2 ^ 2 - (1 / 4) * h ^ 3 * u 1 +
    (7 / 8) * h ^ 3 * u 2 + (1 / 4) * h ^ 2 * u 2 ^ 2 - (3 / 4) * h ^ 3 -
    (1 / 4) * h ^ 2 * u 1 - (1 / 4) * h ^ 2 * u 2 - (5 / 4) * h ^ 2 - h * u 2 + h + 1
lemma factorK4_def (u : Fin 3 → ℝ) (h : ℝ) : factorK4 u h =
    (1 / 8) * h ^ 3 * u 1 * u 2 - (1 / 8) * h ^ 3 * u 2 ^ 2 - (1 / 4) * h ^ 3 * u 1 +
      (7 / 8) * h ^ 3 * u 2 + (1 / 4) * h ^ 2 * u 2 ^ 2 - (3 / 4) * h ^ 3 -
      (1 / 4) * h ^ 2 * u 1 - (1 / 4) * h ^ 2 * u 2 - (5 / 4) * h ^ 2 - h * u 2 + h + 1 := rfl
@[simp, grind =] lemma factorK4_zero (u : Fin 3 → ℝ) : factorK4 u 0 = 1 := by simp [factorK4_def]

/-- Coordinate evaluation function `D₁(u, h)` of `polyD1 h` on `Fin 3 → ℝ`. -/
@[expose] def factorD1 (u : Fin 3 → ℝ) (h : ℝ) : ℝ := -(1 / 2) * h * u 2 + h + 1
lemma factorD1_def (u : Fin 3 → ℝ) (h : ℝ) : factorD1 u h = -(1 / 2) * h * u 2 + h + 1 := rfl
@[simp, grind =] lemma factorD1_zero (u : Fin 3 → ℝ) : factorD1 u 0 = 1 := by simp [factorD1_def]

/-- Coordinate evaluation function `D₂(u, h)` of `polyD2 h` on `Fin 3 → ℝ`. -/
@[expose] def factorD2 (u : Fin 3 → ℝ) (h : ℝ) : ℝ :=
  (1 / 2) * h ^ 2 * u 2 ^ 2 + (1 / 4) * h ^ 2 * u 1 - (5 / 4) * h ^ 2 * u 2 +
    (3 / 4) * h ^ 2 - (3 / 2) * h * u 2 + 2 * h + 1
lemma factorD2_def (u : Fin 3 → ℝ) (h : ℝ) : factorD2 u h =
    (1 / 2) * h ^ 2 * u 2 ^ 2 + (1 / 4) * h ^ 2 * u 1 - (5 / 4) * h ^ 2 * u 2 +
      (3 / 4) * h ^ 2 - (3 / 2) * h * u 2 + 2 * h + 1 := rfl
@[simp, grind =] lemma factorD2_zero (u : Fin 3 → ℝ) : factorD2 u 0 = 1 := by simp [factorD2_def]

/-- Evaluation of `polyK1 h` at `u` equals `factorK1 u h`. -/
@[simp, grind =] theorem eval_polyK1 (u : Fin 3 → ℝ) (h : ℝ) :
    MvPolynomial.eval u (polyK1 h) = factorK1 u h := by simp [polyK1_def, factorK1_def]
/-- Evaluation of `polyK2 h` at `u` equals `factorK2 u h`. -/
@[simp, grind =] theorem eval_polyK2 (u : Fin 3 → ℝ) (h : ℝ) :
    MvPolynomial.eval u (polyK2 h) = factorK2 u h := by simp [polyK2_def, factorK2_def]
/-- Evaluation of `polyK3 h` at `u` equals `factorK3 u h`. -/
@[simp, grind =] theorem eval_polyK3 (u : Fin 3 → ℝ) (h : ℝ) :
    MvPolynomial.eval u (polyK3 h) = factorK3 u h := by simp [polyK3_def, factorK3_def]
/-- Evaluation of `polyK4 h` at `u` equals `factorK4 u h`. -/
@[simp, grind =] theorem eval_polyK4 (u : Fin 3 → ℝ) (h : ℝ) :
    MvPolynomial.eval u (polyK4 h) = factorK4 u h := by simp [polyK4_def, factorK4_def]
/-- Evaluation of `polyD1 h` at `u` equals `factorD1 u h`. -/
@[simp, grind =] theorem eval_polyD1 (u : Fin 3 → ℝ) (h : ℝ) :
    MvPolynomial.eval u (polyD1 h) = factorD1 u h := by simp [polyD1_def, factorD1_def]
/-- Evaluation of `polyD2 h` at `u` equals `factorD2 u h`. -/
@[simp, grind =] theorem eval_polyD2 (u : Fin 3 → ℝ) (h : ℝ) :
    MvPolynomial.eval u (polyD2 h) = factorD2 u h := by simp [polyD2_def, factorD2_def]

end AppendixFactors

/-! ### 2. Exact Total Degrees and Non-Vanishing of the Six Polynomial Factors -/

section DegreesAndNonVanishing

private lemma totalDegree_neg_eq {σ : Type*} (p : MvPolynomial σ ℝ) :
    (-p).totalDegree = p.totalDegree := by
  rw [MvPolynomial.totalDegree, MvPolynomial.support_neg, ← MvPolynomial.totalDegree]
private lemma td_add {σ : Type*} {p q : MvPolynomial σ ℝ} {d : ℕ}
    (hp : p.totalDegree ≤ d) (hq : q.totalDegree ≤ d) : (p + q).totalDegree ≤ d :=
  (MvPolynomial.totalDegree_add p q).trans (max_le hp hq)
private lemma td_sub {σ : Type*} {p q : MvPolynomial σ ℝ} {d : ℕ}
    (hp : p.totalDegree ≤ d) (hq : q.totalDegree ≤ d) : (p - q).totalDegree ≤ d := by
  rw [sub_eq_add_neg]; exact td_add hp ((totalDegree_neg_eq q).trans_le hq)
private lemma td_C {σ : Type*} (c : ℝ) (d : ℕ) :
    (MvPolynomial.C c : MvPolynomial σ ℝ).totalDegree ≤ d := by
  rw [MvPolynomial.totalDegree_C]; exact Nat.zero_le d
private lemma td_one {σ : Type*} (d : ℕ) : (1 : MvPolynomial σ ℝ).totalDegree ≤ d := by
  rw [MvPolynomial.totalDegree_one]; exact Nat.zero_le d
private lemma td_CX {σ : Type*} (c : ℝ) (i : σ) {d : ℕ} (hd : 1 ≤ d) :
    (MvPolynomial.C c * MvPolynomial.X i).totalDegree ≤ d :=
  (MvPolynomial.totalDegree_mul _ _).trans (by simpa using hd)
private lemma td_CX2 {σ : Type*} (c : ℝ) (i : σ) :
    (MvPolynomial.C c * MvPolynomial.X i ^ 2).totalDegree ≤ 2 :=
  (MvPolynomial.totalDegree_mul _ _).trans (by simp)
private lemma td_CXX {σ : Type*} (c : ℝ) (i j : σ) :
    (MvPolynomial.C c * MvPolynomial.X i * MvPolynomial.X j).totalDegree ≤ 2 := by
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  have h1 := td_CX c i le_rfl; simp only [MvPolynomial.totalDegree_X]; omega

private lemma totalDegree_ne_zero_of_eval_ne {σ : Type*} {p : MvPolynomial σ ℝ}
    {u v : σ → ℝ} (huv : MvPolynomial.eval u p ≠ MvPolynomial.eval v p) :
    p.totalDegree ≠ 0 := by
  intro hdeg; rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C] at hdeg
  rw [hdeg] at huv; simp at huv

private lemma two_le_totalDegree_of_pderiv2_constantCoeff_ne_zero {σ : Type*}
    {p : MvPolynomial σ ℝ} {i j : σ}
    (hc : (MvPolynomial.pderiv i (MvPolynomial.pderiv j p)).constantCoeff ≠ 0) :
    2 ≤ p.totalDegree := by
  rw [MvPolynomial.constantCoeff_eq, MvPolynomial.coeff_pderiv, zero_add,
    MvPolynomial.coeff_pderiv] at hc
  have hpm : p.coeff (Finsupp.single i 1 + Finsupp.single j 1) ≠ 0 := fun h0 ↦ hc (by simp [h0])
  have hsum : ((Finsupp.single i 1 + Finsupp.single j 1).sum fun _ e ↦ e) = 2 := by
    rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]; simp
  exact hsum ▸ MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hpm)

/-- For every nonzero step size `h ≠ 0`, `polyK1 h` has total degree `1`. -/
theorem totalDegree_polyK1 {h : ℝ} (hh : h ≠ 0) : (polyK1 h).totalDegree = 1 := by
  have hle : (polyK1 h).totalDegree ≤ 1 := by
    rw [polyK1_def]; exact td_add (td_sub (td_sub (td_sub (td_add (td_CX _ _ le_rfl)
      (td_CX _ _ le_rfl)) (td_C _ 1)) (td_CX _ _ le_rfl)) (td_C _ 1)) (td_one 1)
  have hne : (polyK1 h).totalDegree ≠ 0 :=
    totalDegree_ne_zero_of_eval_ne (u := ![0, 1, 0]) (v := ![0, 0, 0]) (by
      rw [eval_polyK1, eval_polyK1, factorK1_def, factorK1_def]; simpa using hh)
  omega

/-- For every nonzero step size `h ≠ 0`, `polyK2 h` has total degree `1`. -/
theorem totalDegree_polyK2 {h : ℝ} (hh : h ≠ 0) : (polyK2 h).totalDegree = 1 := by
  have hle : (polyK2 h).totalDegree ≤ 1 := by
    rw [polyK2_def]; exact td_add (td_add (td_sub (td_sub (td_sub (td_CX _ _ le_rfl)
      (td_CX _ _ le_rfl)) (td_C _ 1)) (td_CX _ _ le_rfl)) (td_C _ 1)) (td_one 1)
  have hne : (polyK2 h).totalDegree ≠ 0 :=
    totalDegree_ne_zero_of_eval_ne (u := ![0, 1, 0]) (v := ![0, 0, 0]) (by
      rw [eval_polyK2, eval_polyK2, factorK2_def, factorK2_def]; simpa using hh)
  omega

/-- For every nonzero step size `h ≠ 0`, `polyK3 h` has total degree `1`. -/
theorem totalDegree_polyK3 {h : ℝ} (hh : h ≠ 0) : (polyK3 h).totalDegree = 1 := by
  have hle : (polyK3 h).totalDegree ≤ 1 := by
    rw [polyK3_def]; exact td_add (td_add (td_sub (td_add (td_sub (td_CX _ _ le_rfl)
      (td_CX _ _ le_rfl)) (td_C _ 1)) (td_CX _ _ le_rfl)) (td_C _ 1)) (td_one 1)
  have hne : (polyK3 h).totalDegree ≠ 0 :=
    totalDegree_ne_zero_of_eval_ne (u := ![0, 1, 0]) (v := ![0, 0, 0]) (by
      rw [eval_polyK3, eval_polyK3, factorK3_def, factorK3_def]; simpa using hh)
  omega

/-- For every nonzero step size `h ≠ 0`, `polyD1 h` has total degree `1`. -/
theorem totalDegree_polyD1 {h : ℝ} (hh : h ≠ 0) : (polyD1 h).totalDegree = 1 := by
  have hle : (polyD1 h).totalDegree ≤ 1 := by
    rw [polyD1_def]; exact td_add (td_add (td_CX _ _ le_rfl) (td_C _ 1)) (td_one 1)
  have hne : (polyD1 h).totalDegree ≠ 0 :=
    totalDegree_ne_zero_of_eval_ne (u := ![0, 0, 1]) (v := ![0, 0, 0]) (by
      rw [eval_polyD1, eval_polyD1, factorD1_def, factorD1_def]; simpa using hh)
  omega

/-- For every nonzero step size `h ≠ 0`, `polyD2 h` has total degree `2`. -/
theorem totalDegree_polyD2 {h : ℝ} (hh : h ≠ 0) : (polyD2 h).totalDegree = 2 := by
  have hle : (polyD2 h).totalDegree ≤ 2 := by
    rw [polyD2_def]
    exact td_add (td_add (td_sub (td_add (td_sub (td_add (td_CX2 _ _) (td_CX _ _ (by norm_num)))
      (td_CX _ _ (by norm_num))) (td_C _ 2)) (td_CX _ _ (by norm_num))) (td_C _ 2)) (td_one 2)
  have hge : 2 ≤ (polyD2 h).totalDegree := by
    refine two_le_totalDegree_of_pderiv2_constantCoeff_ne_zero (i := 2) (j := 2) ?_
    have h1 : (MvPolynomial.pderiv 2 (MvPolynomial.pderiv 2 (polyD2 h))).constantCoeff =
        (1 / 2) * h ^ 2 * (2 : MvPolynomial (Fin 3) ℝ).constantCoeff := by simp [polyD2_def]
    have hval : (MvPolynomial.pderiv 2 (MvPolynomial.pderiv 2 (polyD2 h))).constantCoeff =
        h ^ 2 := by rw [h1, map_ofNat]; ring
    rw [hval]; exact pow_ne_zero 2 hh
  omega

/-- For every nonzero step size `h ≠ 0`, `polyK4 h` has total degree `2`. -/
theorem totalDegree_polyK4 {h : ℝ} (hh : h ≠ 0) : (polyK4 h).totalDegree = 2 := by
  have hle : (polyK4 h).totalDegree ≤ 2 := by
    rw [polyK4_def]
    exact td_add (td_add (td_sub (td_sub (td_sub (td_sub (td_sub (td_add (td_add (td_sub (td_sub
      (td_CXX _ _ _) (td_CX2 _ _)) (td_CX _ _ (by norm_num))) (td_CX _ _ (by norm_num)))
      (td_CX2 _ _)) (td_C _ 2)) (td_CX _ _ (by norm_num))) (td_CX _ _ (by norm_num)))
      (td_C _ 2)) (td_CX _ _ (by norm_num))) (td_C _ 2)) (td_one 2)
  have hge : 2 ≤ (polyK4 h).totalDegree := by
    refine two_le_totalDegree_of_pderiv2_constantCoeff_ne_zero (i := 2) (j := 1) ?_
    have hval : (MvPolynomial.pderiv 2 (MvPolynomial.pderiv 1 (polyK4 h))).constantCoeff =
        (1 / 8) * h ^ 3 := by simp [polyK4_def]
    rw [hval]; exact mul_ne_zero (by norm_num) (pow_ne_zero 3 hh)
  omega

private lemma poly_ne_zero_of_td {p : ℝ → MvPolynomial (Fin 3) ℝ} {d : ℕ} (hd : d ≠ 0)
    (h0 : p 0 = 1) (htd : ∀ {h : ℝ}, h ≠ 0 → (p h).totalDegree = d) (h : ℝ) : p h ≠ 0 := by
  rcases eq_or_ne h 0 with rfl | hh
  · rw [h0]; exact one_ne_zero
  · intro hp; have hdeg := htd hh; simp [hp] at hdeg; omega

/-- Non-vanishing of `polyK1 h` for every step size `h : ℝ`. -/
theorem polyK1_ne_zero (h : ℝ) : polyK1 h ≠ 0 :=
  poly_ne_zero_of_td (by decide) polyK1_zero totalDegree_polyK1 h
/-- Non-vanishing of `polyK2 h` for every step size `h : ℝ`. -/
theorem polyK2_ne_zero (h : ℝ) : polyK2 h ≠ 0 :=
  poly_ne_zero_of_td (by decide) polyK2_zero totalDegree_polyK2 h
/-- Non-vanishing of `polyK3 h` for every step size `h : ℝ`. -/
theorem polyK3_ne_zero (h : ℝ) : polyK3 h ≠ 0 :=
  poly_ne_zero_of_td (by decide) polyK3_zero totalDegree_polyK3 h
/-- Non-vanishing of `polyK4 h` for every step size `h : ℝ`. -/
theorem polyK4_ne_zero (h : ℝ) : polyK4 h ≠ 0 :=
  poly_ne_zero_of_td (by decide) polyK4_zero totalDegree_polyK4 h
/-- Non-vanishing of `polyD1 h` for every step size `h : ℝ`. -/
theorem polyD1_ne_zero (h : ℝ) : polyD1 h ≠ 0 :=
  poly_ne_zero_of_td (by decide) polyD1_zero totalDegree_polyD1 h
/-- Non-vanishing of `polyD2 h` for every step size `h : ℝ`. -/
theorem polyD2_ne_zero (h : ℝ) : polyD2 h ≠ 0 :=
  poly_ne_zero_of_td (by decide) polyD2_zero totalDegree_polyD2 h

end DegreesAndNonVanishing

/-! ### 3. Kahan Matrix Determinant, Rational Map Coordinates, and Jacobian Factorization -/

section RationalKahanJacobian

/-- Exact polynomial factorization of the Kahan matrix determinant for `exampleQuadraticField`:
`det(I - (h / 2) f'(u)) = D₁(u, h) * D₂(u, h)` for all `u` and `h`. -/
theorem det_kahanMatrix_exampleOde (u : Fin 3 → ℝ) (h : ℝ) :
    (exampleQuadraticField.kahanMatrix h u).det = factorD1 u h * factorD2 u h := by
  rw [Matrix.det_fin_three]
  simp only [QuadraticVectorField.kahanMatrix_def, exampleQuadraticField_jacobianMatrix_eq,
    Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Matrix.of_apply,
    Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, factorD1_def, factorD2_def]
  norm_num; ring

/-- The Kahan matrix of `exampleQuadraticField` has unit determinant at `(u, h)` if and only if
both denominator factors `factorD1 u h` and `factorD2 u h` are nonzero. -/
theorem isUnit_det_kahanMatrix_exampleOde_iff (u : Fin 3 → ℝ) (h : ℝ) :
    IsUnit (exampleQuadraticField.kahanMatrix h u).det ↔
      factorD1 u h ≠ 0 ∧ factorD2 u h ≠ 0 := by
  rw [det_kahanMatrix_exampleOde, isUnit_iff_ne_zero, mul_ne_zero_iff]

/-- Closed-form rational coordinate expression for `exampleQuadraticField.kahanMap h u` whenever
`factorD1 u h ≠ 0` and `factorD2 u h ≠ 0`. -/
theorem kahanMap_exampleOde_eq {u : Fin 3 → ℝ} {h : ℝ}
    (hD1 : factorD1 u h ≠ 0) (hD2 : factorD2 u h ≠ 0) :
    exampleQuadraticField.kahanMap h u =
      ![(u 0 * factorK4 u h + 2 * h * factorD2 u h) / (factorD1 u h * factorD2 u h),
        (u 1 * factorK2 u h) / factorD2 u h,
        ((2 * u 2 + u 1) * factorK1 u h - u 1 * factorK2 u h) / (2 * factorD2 u h)] := by
  set rhs : Fin 3 → ℝ :=
    ![(u 0 * factorK4 u h + 2 * h * factorD2 u h) / (factorD1 u h * factorD2 u h),
      (u 1 * factorK2 u h) / factorD2 u h,
      ((2 * u 2 + u 1) * factorK1 u h - u 1 * factorK2 u h) / (2 * factorD2 u h)]
  have hdet : IsUnit (exampleQuadraticField.kahanMatrix h u).det :=
    (isUnit_det_kahanMatrix_exampleOde_iff u h).mpr ⟨hD1, hD2⟩
  have hlin : exampleQuadraticField.kahanMatrix h u *ᵥ (rhs - u) =
      h • exampleQuadraticField.eval u := by
    ext i
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    simp only [QuadraticVectorField.kahanMatrix_def, exampleQuadraticField_jacobianMatrix_eq,
      Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ← exampleOde_def, rhs]
    have h2D2 : 2 * factorD2 u h ≠ 0 := mul_ne_zero two_ne_zero hD2
    have hD12 : factorD1 u h * factorD2 u h ≠ 0 := mul_ne_zero hD1 hD2
    fin_cases i <;>
      dsimp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons] <;>
      norm_num
    · field_simp [hD1, hD2, h2D2, hD12]
      simp only [factorK1_def, factorK2_def, factorK4_def, factorD1_def, factorD2_def]; ring
    · field_simp [hD2, h2D2]; simp only [factorK1_def, factorK2_def, factorD2_def]; ring
    · field_simp [hD2, h2D2]; simp only [factorK1_def, factorK2_def, factorD2_def]; ring
  have hinv := congrArg ((exampleQuadraticField.kahanMatrix h u)⁻¹ *ᵥ ·) hlin
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec,
    Matrix.mulVec_smul, sub_eq_iff_eq_add'] at hinv
  rw [QuadraticVectorField.kahanMap_def, hinv]

/-- First coordinate (`x`) of `exampleQuadraticField.kahanMap h u` on the regular locus. -/
theorem kahanMap_exampleOde_zero {u : Fin 3 → ℝ} {h : ℝ}
    (hD1 : factorD1 u h ≠ 0) (hD2 : factorD2 u h ≠ 0) :
    exampleQuadraticField.kahanMap h u 0 =
      (u 0 * factorK4 u h + 2 * h * factorD2 u h) / (factorD1 u h * factorD2 u h) := by
  rw [kahanMap_exampleOde_eq hD1 hD2, Matrix.cons_val_zero]

/-- Second coordinate (`y`) of `exampleQuadraticField.kahanMap h u` on the regular locus. -/
theorem kahanMap_exampleOde_one {u : Fin 3 → ℝ} {h : ℝ}
    (hD1 : factorD1 u h ≠ 0) (hD2 : factorD2 u h ≠ 0) :
    exampleQuadraticField.kahanMap h u 1 = (u 1 * factorK2 u h) / factorD2 u h := by
  rw [kahanMap_exampleOde_eq hD1 hD2]; simp

/-- Third coordinate (`z`) of `exampleQuadraticField.kahanMap h u` on the regular locus. -/
theorem kahanMap_exampleOde_two {u : Fin 3 → ℝ} {h : ℝ}
    (hD1 : factorD1 u h ≠ 0) (hD2 : factorD2 u h ≠ 0) :
    exampleQuadraticField.kahanMap h u 2 =
      ((2 * u 2 + u 1) * factorK1 u h - u 1 * factorK2 u h) / (2 * factorD2 u h) := by
  rw [kahanMap_exampleOde_eq hD1 hD2]; simp

/-- Continuity of `u ↦ factorK1 u h` on `Fin 3 → ℝ`. -/
theorem continuous_factorK1 (h : ℝ) : Continuous (fun u : Fin 3 → ℝ ↦ factorK1 u h) := by
  simpa only [eval_polyK1] using MvPolynomial.continuous_eval (polyK1 h)

/-- Continuity of `u ↦ factorK2 u h` on `Fin 3 → ℝ`. -/
theorem continuous_factorK2 (h : ℝ) : Continuous (fun u : Fin 3 → ℝ ↦ factorK2 u h) := by
  simpa only [eval_polyK2] using MvPolynomial.continuous_eval (polyK2 h)

/-- Continuity of `u ↦ factorK3 u h` on `Fin 3 → ℝ`. -/
theorem continuous_factorK3 (h : ℝ) : Continuous (fun u : Fin 3 → ℝ ↦ factorK3 u h) := by
  simpa only [eval_polyK3] using MvPolynomial.continuous_eval (polyK3 h)

/-- Continuity of `u ↦ factorK4 u h` on `Fin 3 → ℝ`. -/
theorem continuous_factorK4 (h : ℝ) : Continuous (fun u : Fin 3 → ℝ ↦ factorK4 u h) := by
  simpa only [eval_polyK4] using MvPolynomial.continuous_eval (polyK4 h)

/-- Continuity of `u ↦ factorD1 u h` on `Fin 3 → ℝ`. -/
theorem continuous_factorD1 (h : ℝ) : Continuous (fun u : Fin 3 → ℝ ↦ factorD1 u h) := by
  simpa only [eval_polyD1] using MvPolynomial.continuous_eval (polyD1 h)

/-- Continuity of `u ↦ factorD2 u h` on `Fin 3 → ℝ`. -/
theorem continuous_factorD2 (h : ℝ) : Continuous (fun u : Fin 3 → ℝ ↦ factorD2 u h) := by
  simpa only [eval_polyD2] using MvPolynomial.continuous_eval (polyD2 h)

/-- For every `h : ℝ`, the regular domain `{ u | factorD1 u h ≠ 0 ∧ factorD2 u h ≠ 0 }` where the
Kahan matrix of `exampleQuadraticField` is nonsingular is open in `Fin 3 → ℝ`. -/
theorem isOpen_regularDomain_exampleOde (h : ℝ) :
    IsOpen { u : Fin 3 → ℝ | factorD1 u h ≠ 0 ∧ factorD2 u h ≠ 0 } :=
  (isOpen_ne.preimage (continuous_factorD1 h)).inter
    (isOpen_ne.preimage (continuous_factorD2 h))

/-- For every step size `h : ℝ`, the regular domain `{ u | factorD1 u h ≠ 0 ∧ factorD2 u h ≠ 0 }` is
nonempty. -/
theorem nonempty_regularDomain_exampleOde (h : ℝ) :
    { u : Fin 3 → ℝ | factorD1 u h ≠ 0 ∧ factorD2 u h ≠ 0 }.Nonempty := by
  rcases eq_or_ne h 0 with rfl | hh
  · exact ⟨0, by simp⟩
  · let z : ℝ := if h = -1 then 2 else 0
    have hz : -(1 / 2) * h * z + h + 1 ≠ 0 := by
      dsimp only [z]; split_ifs with hm1
      · subst hm1; norm_num
      · intro h0; exact hm1 (by linarith)
    let y : ℝ := if factorD2 ![0, 0, z] h = 0 then 1 else 0
    refine ⟨![0, y, z], by simpa [factorD1_def] using hz, ?_⟩
    dsimp only [y]; split_ifs with hd2
    · intro h0
      have hdiff : factorD2 ![0, 1, z] h - factorD2 ![0, 0, z] h = (1 / 4) * h ^ 2 := by
        simp [factorD2_def]
      rw [hd2, h0, sub_zero] at hdiff
      exact hh (sq_eq_zero_iff.mp (by linarith))
    · exact hd2

/-- Differentiability of `exampleQuadraticField.kahanMap h` at every regular state `u` with
`factorD1 u h ≠ 0` and `factorD2 u h ≠ 0`. -/
theorem differentiableAt_kahanMap_exampleOde {u : Fin 3 → ℝ} {h : ℝ}
    (hD1 : factorD1 u h ≠ 0) (hD2 : factorD2 u h ≠ 0) :
    DifferentiableAt ℝ (exampleQuadraticField.kahanMap h) u :=
  exampleQuadraticField.differentiableAt_kahanMap h
    ((isUnit_det_kahanMatrix_exampleOde_iff u h).mpr ⟨hD1, hD2⟩)

/-- Rational Jacobian determinant factorization of Kahan's map for `exampleQuadraticField`:
whenever `factorD1 u h ≠ 0` and `factorD2 u h ≠ 0`,
`det(∂Φ_h(u) / ∂u) = (K₁ K₂ K₃ K₄) / (D₁ D₂⁴)`. -/
theorem det_jacobianMatrix_kahanMap_exampleOde {u : Fin 3 → ℝ} {h : ℝ}
    (hD1 : factorD1 u h ≠ 0) (hD2 : factorD2 u h ≠ 0) :
    (NumericalAnalysis.jacobianMatrix (exampleQuadraticField.kahanMap h) u).det =
      (factorK1 u h * factorK2 u h * factorK3 u h * factorK4 u h) /
        (factorD1 u h * factorD2 u h ^ 4) := by
  have hdet : IsUnit (exampleQuadraticField.kahanMatrix h u).det :=
    (isUnit_det_kahanMatrix_exampleOde_iff u h).mpr ⟨hD1, hD2⟩
  have hjac : NumericalAnalysis.jacobianMatrix (exampleQuadraticField.kahanMap h) u =
      exampleQuadraticField.kahanMapJacobian h u := by
    rw [NumericalAnalysis.jacobianMatrix_of_hasFDerivAt
      (exampleQuadraticField.hasFDerivAt_kahanMap h hdet)]
    exact LinearMap.toMatrix'_toLin' (exampleQuadraticField.kahanMapJacobian h u)
  have h2D2 : 2 * factorD2 u h ≠ 0 := mul_ne_zero two_ne_zero hD2
  have hD1' : factorD1 (exampleQuadraticField.kahanMap h u) (-h) =
      factorK4 u h / factorD2 u h := by
    rw [kahanMap_exampleOde_eq hD1 hD2]
    simp only [factorD1_def, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    field_simp [hD2, h2D2]
    simp only [factorK1_def, factorK2_def, factorK4_def, factorD2_def]; ring
  have hD2' : factorD2 (exampleQuadraticField.kahanMap h u) (-h) =
      (factorK1 u h * factorK2 u h * factorK3 u h) / factorD2 u h ^ 2 := by
    set D₂ : ℝ := factorD2 u h
    have hD2_ne : D₂ ≠ 0 := hD2
    have h2D2_ne : 2 * D₂ ≠ 0 := mul_ne_zero two_ne_zero hD2_ne
    have hk1 : exampleQuadraticField.kahanMap h u 1 = (u 1 * factorK2 u h) / D₂ :=
      kahanMap_exampleOde_one hD1 hD2
    have hk2 : exampleQuadraticField.kahanMap h u 2 =
        ((2 * u 2 + u 1) * factorK1 u h - u 1 * factorK2 u h) / (2 * D₂) :=
      kahanMap_exampleOde_two hD1 hD2
    rw [factorD2_def, hk1, hk2]
    field_simp [hD2_ne, h2D2_ne]
    simp only [D₂, factorK1_def, factorK2_def, factorK3_def, factorD2_def]; ring
  have hprod : (factorD1 u h * factorD2 u h) *
      (NumericalAnalysis.jacobianMatrix (exampleQuadraticField.kahanMap h) u).det =
      (factorK1 u h * factorK2 u h * factorK3 u h * factorK4 u h) / factorD2 u h ^ 3 := by
    rw [hjac, ← det_kahanMatrix_exampleOde,
      exampleQuadraticField.det_kahanMatrix_mul_det_kahanMapJacobian h hdet,
      det_kahanMatrix_exampleOde, hD1', hD2']
    ring
  have hdiv := congrArg (· / (factorD1 u h * factorD2 u h)) hprod
  rw [mul_div_cancel_left₀ _ (mul_ne_zero hD1 hD2)] at hdiv
  rw [hdiv]
  field_simp [hD1, hD2]

/-- Non-vacuity witness for the birational regular locus of `exampleQuadraticField`: at
`u = ![0, 1, 0]` and step size `h = 1`, both the forward and backward Kahan matrices are
nonsingular, the Kahan Jacobian determinant is nonzero, and
`exampleQuadraticField.kahanMap (-1) (exampleQuadraticField.kahanMap 1 u) = u`. -/
theorem birational_regular_witness_exampleOde :
    let u : Fin 3 → ℝ := ![0, 1, 0]
    IsUnit (exampleQuadraticField.kahanMatrix 1 u).det ∧
      IsUnit (exampleQuadraticField.kahanMatrix (-1)
        (exampleQuadraticField.kahanMap 1 u)).det ∧
      exampleQuadraticField.kahanMap (-1) (exampleQuadraticField.kahanMap 1 u) = u ∧
      (NumericalAnalysis.jacobianMatrix (exampleQuadraticField.kahanMap 1) u).det ≠ 0 := by
  intro u
  have hD1 : factorD1 u 1 ≠ 0 := by norm_num [u, factorD1_def]
  have hD2 : factorD2 u 1 ≠ 0 := by norm_num [u, factorD2_def]
  have hfwd : IsUnit (exampleQuadraticField.kahanMatrix 1 u).det :=
    (isUnit_det_kahanMatrix_exampleOde_iff u 1).mpr ⟨hD1, hD2⟩
  have hphi : exampleQuadraticField.kahanMap 1 u = ![1, 1 / 4, -(1 / 4)] := by
    rw [kahanMap_exampleOde_eq hD1 hD2]; ext i; fin_cases i <;>
      norm_num [u, factorK1_def, factorK2_def, factorK4_def, factorD1_def, factorD2_def]
  have hD1_neg : factorD1 (exampleQuadraticField.kahanMap 1 u) (-1) ≠ 0 := by
    rw [hphi]; norm_num [factorD1_def]
  have hD2_neg : factorD2 (exampleQuadraticField.kahanMap 1 u) (-1) ≠ 0 := by
    rw [hphi]; norm_num [factorD2_def]
  have hbwd : IsUnit (exampleQuadraticField.kahanMatrix (-1)
      (exampleQuadraticField.kahanMap 1 u)).det :=
    (isUnit_det_kahanMatrix_exampleOde_iff _ (-1)).mpr ⟨hD1_neg, hD2_neg⟩
  have hinv : exampleQuadraticField.kahanMap (-1) (exampleQuadraticField.kahanMap 1 u) = u :=
    exampleQuadraticField.kahanMap_neg_kahanMap two_ne_zero hfwd hbwd
  have hJ : (NumericalAnalysis.jacobianMatrix (exampleQuadraticField.kahanMap 1) u).det ≠ 0 := by
    rw [det_jacobianMatrix_kahanMap_exampleOde hD1 hD2]
    norm_num [u, factorK1_def, factorK2_def, factorK3_def, factorK4_def, factorD1_def, factorD2_def]
  exact ⟨hfwd, hbwd, hinv, hJ⟩

/-- For every step size `h` with `|h| < 2 / 3`, the origin `0 : Fin 3 → ℝ` lies in the birational
regular locus of `exampleQuadraticField.kahanMap h`. -/
theorem zero_mem_birationalDomain_exampleOde {h : ℝ} (hh : |h| < 2 / 3) :
    IsUnit (exampleQuadraticField.kahanMatrix h 0).det ∧
      IsUnit (exampleQuadraticField.kahanMatrix (-h)
        (exampleQuadraticField.kahanMap h 0)).det := by
  have hlt := abs_lt.mp hh
  have hD1 : factorD1 0 h ≠ 0 := by simp only [factorD1_def, Pi.zero_apply]; linarith
  have hD2 : factorD2 0 h ≠ 0 := by
    have hf : factorD2 0 h = (1 + h / 2) * (1 + 3 * h / 2) := by
      simp only [factorD2_def, Pi.zero_apply]; ring
    rw [hf]; exact mul_ne_zero (by linarith) (by linarith)
  have hk0 : exampleQuadraticField.kahanMap h 0 = ![2 * h / (h + 1), 0, 0] := by
    rw [kahanMap_exampleOde_eq hD1 hD2]
    ext i; fin_cases i <;> simp [factorD1_def]
    field_simp [hD2]
  refine ⟨(isUnit_det_kahanMatrix_exampleOde_iff 0 h).mpr ⟨hD1, hD2⟩, ?_⟩
  rw [isUnit_det_kahanMatrix_exampleOde_iff, hk0]
  refine ⟨by simp [factorD1_def]; linarith, ?_⟩
  have hf : factorD2 ![2 * h / (h + 1), 0, 0] (-h) = (1 - h / 2) * (1 - 3 * h / 2) := by
    simp [factorD2_def]; ring
  rw [hf]; exact mul_ne_zero (by linarith) (by linarith)

end RationalKahanJacobian

end

end Papers.arxiv_2104_05951
