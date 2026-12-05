module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tamara Kogan, Ariel Sapir, Luba Sapir, Eytan
   Sapir, Amir Sapir, "Iterative process of order 2 without inverting the derivative",
   arXiv:2105.05740, https://arxiv.org/abs/2105.05740. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_05740.NonlinearSystems

import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Section 4 Numerical Example and Errata Counterexamples

Formalization under standard Lean axioms of the two-dimensional nonlinear system benchmark in
Section 4 of Kogan, Sapir, Sapir, Sapir, and Sapir (`arXiv:2105.05740`), together
with formal counterexamples illustrating the typographical discrepancies recorded in
`README.md#formalization-notes`.

## Main declarations

- **Section 4 system and domain (`\eqref{nm_res_equations}`, `\eqref{nm_res_domain}`)**:
  `exampleF1`, `exampleF2`, `examplePi`, `exampleEuc`, `exampleDomain`, `exampleX0Pi`,
  `exampleX0Euc`, `exampleX1Euc`.
- **Derivative calculations and bounds**: `hasFDerivAt_examplePi`, `fderiv_examplePi`,
  `piJacobian_examplePi`, `piSecondPartial_examplePi`, `hasFDerivAt_exampleEuc`,
  `fderiv_exampleEuc`, `exampleEuc_secondPartial_bound_domain`,
  `exampleEuc_secondPartial_bound_extended`.
- **Section 4 convergence analysis and joint-hypothesis witness**:
  - `example_koganIter_one_approx`: the exact first Kogan iterate from `X^{(0)} = (1.2, 1.7)^T`
    agrees with `(1.234876263286, 1.660979680824)^T` (Table `\label{tb0}`, `i = 1`) within `10⁻¹¹`.
  - `example_theorem2_fails`: the `ℓ^∞` Kantorovich parameter at `X^{(0)} = (1.2, 1.7)^T`
    exceeds `a`, so Theorem 2 does not apply.
  - `example_theorem3_at_x0`: Theorem 3 applies in the `ℓ^2` norm at `X^{(0)} = (1.2, 1.7)^T`
    with `B = 0.1101` (`λ ≤ 0.01212`) and `η = 0.4761`.
  - `example_tightened_ball_subset_domain`, `example_theorem3_at_x1`: the tightened ball `G_1` of
    radius `0.028` around `X^{(1)} = (1.23488, 1.660982)^T` lies inside `D = [0, 1.3] × [0, 1.8]`,
    and Theorem 3 guarantees a root `X^* ∈ G_1 ⊂ D`.
  - `koganTheorem2_witness`: non-degenerate joint-hypothesis witness instantiating `koganTheorem2`
    on `examplePi` at `(1.23488, 1.660982)^T`.
- **Errata counterexamples**: `erratum_inTheorem_eq_false`, `erratum_eq200_transposed_cofactor`,
  `erratum_eq202_missing_det_square`, `erratum_theorem3_initial_point_norm`.

## Source correspondence

- `IterativeProcessWithoutInverting_-_KoganSapir.tex`:
  - Section 4 (`\label{num}`, `\eqref{nm_res_equations}`, `\eqref{nm_res_domain}`):
    `example_koganIter_one_approx`, `example_theorem2_fails`, `example_theorem3_at_x0`,
    `example_tightened_ball_subset_domain`, `example_theorem3_at_x1`.

## Formalization Notes

- Each `erratum_*` theorem provides a verified counterexample on canonical carriers for the
  corresponding item in `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2105_05740

open Filter Metric
open scoped InnerProductSpace Matrix NNReal Topology

/-! ### 1. Section 4 Nonlinear System, Domain, and Derivatives -/

section NumericalSystem

/-- First component `f₁(x₁, x₂) = 2 x₁^3 - x₂^2 - 1` of `\eqref{nm_res_equations}`. -/
def exampleF1 (x₁ x₂ : ℝ) : ℝ := 2 * x₁ ^ 3 - x₂ ^ 2 - 1

/-- Second component `f₂(x₁, x₂) = x₁ x₂^3 - x₂ - 4` of `\eqref{nm_res_equations}`. -/
def exampleF2 (x₁ x₂ : ℝ) : ℝ := x₁ * x₂ ^ 3 - x₂ - 4

/-- Sup-norm (`ℓ^∞`) operator `P : (Fin 2 → ℝ) → (Fin 2 → ℝ)` for `\eqref{nm_res_equations}`. -/
def examplePi (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![exampleF1 (x 0) (x 1), exampleF2 (x 0) (x 1)]

/-- Euclidean (`ℓ^2`) operator `P : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)`
for `\eqref{nm_res_equations}`. -/
noncomputable def exampleEuc (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (examplePi (WithLp.ofLp x))

/-- Rectangle `D = [0, 1.3] × [0, 1.8]` from `\eqref{nm_res_domain}`. -/
def exampleDomain : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | 0 ≤ x 0 ∧ x 0 ≤ 13 / 10 ∧ 0 ≤ x 1 ∧ x 1 ≤ 9 / 5}

/-- Initial approximation `X^{(0)} = (1.2, 1.7)^T` in `(Fin 2 → ℝ)`. -/
noncomputable def exampleX0Pi : Fin 2 → ℝ := ![6 / 5, 17 / 10]

/-- Initial approximation `X^{(0)} = (1.2, 1.7)^T` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def exampleX0Euc : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 exampleX0Pi

/-- First iterate `X^{(1)} = (1.23488, 1.660982)^T` from Section 4. -/
noncomputable def exampleX1Euc : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![123488 / 100000, 1660982 / 1000000]

/-- Explicit Jacobian matrix `J(x)` of `\eqref{nm_res_equations}`. -/
def exampleJacobianMatrix (x₁ x₂ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then 6 * x₁ ^ 2 else -2 * x₂)
    else (if j = 0 then x₂ ^ 3 else 3 * x₁ * x₂ ^ 2 - 1)

/-- Explicit Hessian slice `H_i(x)` of second partial derivatives of `\eqref{nm_res_equations}`. -/
def exampleHessianMatrix (x₁ x₂ : ℝ) (i : Fin 2) : Matrix (Fin 2) (Fin 2) ℝ :=
  if i = 0 then
    Matrix.of fun j k ↦
      if j = 0 then (if k = 0 then 12 * x₁ else 0)
      else (if k = 0 then 0 else -2)
  else
    Matrix.of fun j k ↦
      if j = 0 then (if k = 0 then 0 else 3 * x₂ ^ 2)
      else (if k = 0 then 3 * x₂ ^ 2 else 6 * x₁ * x₂)

@[simp]
theorem exampleX0Pi_zero : exampleX0Pi 0 = 6 / 5 := rfl

@[simp]
theorem exampleX0Pi_one : exampleX0Pi 1 = 17 / 10 := rfl

@[simp]
theorem exampleX0Euc_apply_zero : exampleX0Euc 0 = 6 / 5 := rfl

@[simp]
theorem exampleX0Euc_apply_one : exampleX0Euc 1 = 17 / 10 := rfl

@[simp]
theorem exampleX1Euc_apply_zero : exampleX1Euc 0 = 123488 / 100000 := rfl

@[simp]
theorem exampleX1Euc_apply_one : exampleX1Euc 1 = 1660982 / 1000000 := rfl

private lemma hasFDerivAt_exampleF1 (x : Fin 2 → ℝ) :
    HasFDerivAt (fun y : Fin 2 → ℝ ↦ exampleF1 (y 0) (y 1))
      ((6 * (x 0) ^ 2) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0 -
        (2 * x 1) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1) x := by
  let p₀ : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  let p₁ : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 1
  have hp₀ : HasFDerivAt (fun y : Fin 2 → ℝ ↦ y 0) p₀ x := p₀.hasFDerivAt
  have hp₁ : HasFDerivAt (fun y : Fin 2 → ℝ ↦ y 1) p₁ x := p₁.hasFDerivAt
  have h12 := (((hp₀.pow 3).const_mul (2 : ℝ)).sub (hp₁.pow 2)).sub (hasFDerivAt_const (1 : ℝ) x)
  refine h12.congr_fderiv ?_
  ext v
  simp [p₀, p₁]
  ring

private lemma hasFDerivAt_exampleF2 (x : Fin 2 → ℝ) :
    HasFDerivAt (fun y : Fin 2 → ℝ ↦ exampleF2 (y 0) (y 1))
      (((x 1) ^ 3) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0 +
        (3 * x 0 * (x 1) ^ 2 - 1) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1) x := by
  let p₀ : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  let p₁ : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 1
  have hp₀ : HasFDerivAt (fun y : Fin 2 → ℝ ↦ y 0) p₀ x := p₀.hasFDerivAt
  have hp₁ : HasFDerivAt (fun y : Fin 2 → ℝ ↦ y 1) p₁ x := p₁.hasFDerivAt
  have hall := ((hp₀.mul (hp₁.pow 3)).sub hp₁).sub (hasFDerivAt_const (4 : ℝ) x)
  refine hall.congr_fderiv ?_
  ext v
  simp [p₀, p₁]
  ring

/-- Fréchet derivative of `examplePi` at any `x : Fin 2 → ℝ`. -/
theorem hasFDerivAt_examplePi (x : Fin 2 → ℝ) :
    HasFDerivAt examplePi (piMulVecCLM (exampleJacobianMatrix (x 0) (x 1))) x := by
  let p₀ : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  let p₁ : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 1
  have hpi : HasFDerivAt (fun y : Fin 2 → ℝ ↦ fun i : Fin 2 ↦ examplePi y i)
      (ContinuousLinearMap.pi fun i : Fin 2 ↦
        if i = 0 then (6 * (x 0) ^ 2) • p₀ - (2 * x 1) • p₁
        else ((x 1) ^ 3) • p₀ + (3 * x 0 * (x 1) ^ 2 - 1) • p₁) x := by
    rw [hasFDerivAt_pi]
    intro i
    fin_cases i
    · exact hasFDerivAt_exampleF1 x
    · exact hasFDerivAt_exampleF2 x
  refine hpi.congr_fderiv ?_
  ext v i
  fin_cases i
  · simp [piMulVecCLM_apply, exampleJacobianMatrix, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, p₀, p₁]
    ring
  · simp [piMulVecCLM_apply, exampleJacobianMatrix, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, p₀, p₁]

theorem fderiv_examplePi (x : Fin 2 → ℝ) :
    fderiv ℝ examplePi x = piMulVecCLM (exampleJacobianMatrix (x 0) (x 1)) :=
  (hasFDerivAt_examplePi x).fderiv

theorem differentiableAt_examplePi (x : Fin 2 → ℝ) : DifferentiableAt ℝ examplePi x :=
  (hasFDerivAt_examplePi x).differentiableAt

theorem piJacobian_examplePi (x : Fin 2 → ℝ) :
    piJacobian examplePi x = exampleJacobianMatrix (x 0) (x 1) := by
  ext i j
  rw [piJacobian_apply, fderiv_examplePi]
  fin_cases i <;> fin_cases j <;>
    simp [piMulVecCLM_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Second Fréchet derivative of `examplePi` at any `x : Fin 2 → ℝ`. -/
theorem hasFDerivAt_fderiv_examplePi (x : Fin 2 → ℝ) :
    HasFDerivAt (fderiv ℝ examplePi)
      (let p₀ : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 0
       let p₁ : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 1
       let e₀ : Fin 2 → ℝ := Pi.single 0 (1 : ℝ)
       let e₁ : Fin 2 → ℝ := Pi.single 1 (1 : ℝ)
       let H₀ : Matrix (Fin 2) (Fin 2) ℝ := exampleHessianMatrix (x 0) (x 1) 0
       let H₁ : Matrix (Fin 2) (Fin 2) ℝ := exampleHessianMatrix (x 0) (x 1) 1
       ((H₀ 0 0) • p₀ + (H₀ 0 1) • p₁).smulRight (p₀.smulRight e₀) +
       ((H₀ 1 0) • p₀ + (H₀ 1 1) • p₁).smulRight (p₁.smulRight e₀) +
       ((H₁ 0 0) • p₀ + (H₁ 0 1) • p₁).smulRight (p₀.smulRight e₁) +
       ((H₁ 1 0) • p₀ + (H₁ 1 1) • p₁).smulRight (p₁.smulRight e₁)) x := by
  let p₀ : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  let p₁ : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 1
  let e₀ : Fin 2 → ℝ := Pi.single 0 (1 : ℝ)
  let e₁ : Fin 2 → ℝ := Pi.single 1 (1 : ℝ)
  let H₀ : Matrix (Fin 2) (Fin 2) ℝ := exampleHessianMatrix (x 0) (x 1) 0
  let H₁ : Matrix (Fin 2) (Fin 2) ℝ := exampleHessianMatrix (x 0) (x 1) 1
  have hp₀ : HasFDerivAt (fun y : Fin 2 → ℝ ↦ y 0) p₀ x := p₀.hasFDerivAt
  have hp₁ : HasFDerivAt (fun y : Fin 2 → ℝ ↦ y 1) p₁ x := p₁.hasFDerivAt
  have h0 : HasFDerivAt (fun y : Fin 2 → ℝ ↦
      (6 * (y 0) ^ 2) • (p₀.smulRight e₀) + (-2 * y 1) • (p₁.smulRight e₀))
      (((H₀ 0 0) • p₀ + (H₀ 0 1) • p₁).smulRight (p₀.smulRight e₀) +
       ((H₀ 1 0) • p₀ + (H₀ 1 1) • p₁).smulRight (p₁.smulRight e₀)) x := by
    have hd0 := (hp₀.pow 2).const_mul (6 : ℝ)
    have hd1 := hp₁.const_mul (-2 : ℝ)
    have hcomb := (hd0.smul_const (p₀.smulRight e₀)).add (hd1.smul_const (p₁.smulRight e₀))
    refine hcomb.congr_fderiv ?_
    ext u v i
    fin_cases i
    · dsimp only [H₀, exampleHessianMatrix, e₀, p₀, p₁]
      simp only [Fin.isValue, Nat.add_one_sub_one, pow_one, nsmul_eq_mul, Nat.cast_ofNat, neg_smul,
        add_apply, ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul, neg_apply,
        Fin.zero_eta, Pi.add_apply, Pi.smul_apply, Pi.neg_apply, Matrix.of_apply, one_ne_zero,
        ↓reduceIte, Pi.single_eq_same, mul_one]
      ring
    · simp [e₀]
  have h1 : HasFDerivAt (fun y : Fin 2 → ℝ ↦
      ((y 1) ^ 3) • (p₀.smulRight e₁) + (3 * y 0 * (y 1) ^ 2 - 1) • (p₁.smulRight e₁))
      (((H₁ 0 0) • p₀ + (H₁ 0 1) • p₁).smulRight (p₀.smulRight e₁) +
       ((H₁ 1 0) • p₀ + (H₁ 1 1) • p₁).smulRight (p₁.smulRight e₁)) x := by
    have hd0 := hp₁.pow 3
    have hd1 := ((hp₀.const_mul (3 : ℝ)).mul (hp₁.pow 2)).sub (hasFDerivAt_const (1 : ℝ) x)
    have hcomb := (hd0.smul_const (p₀.smulRight e₁)).add (hd1.smul_const (p₁.smulRight e₁))
    refine hcomb.congr_fderiv ?_
    ext u v i
    fin_cases i
    · simp [e₁]
    · dsimp only [H₁, exampleHessianMatrix, e₁, p₀, p₁]
      simp only [Fin.isValue, Nat.add_one_sub_one, nsmul_eq_mul, Nat.cast_ofNat, pow_one, sub_zero,
        add_apply, ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul, Fin.mk_one,
        Pi.add_apply, Pi.smul_apply, Matrix.of_apply, one_ne_zero, ↓reduceIte,
        Pi.single_eq_same, mul_one]
      ring
  have hsum := h0.add h1
  refine (hsum.congr_of_eventuallyEq ?_).congr_fderiv ?_
  · filter_upwards with y
    ext v i
    rw [fderiv_examplePi]
    fin_cases i <;>
      simp [piMulVecCLM_apply, exampleJacobianMatrix, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, e₀, e₁, p₀, p₁]
  · ext u v i
    fin_cases i <;> simp [H₀, H₁, e₀, e₁, p₀, p₁]

theorem differentiableAt_fderiv_examplePi (x : Fin 2 → ℝ) :
    DifferentiableAt ℝ (fderiv ℝ examplePi) x :=
  (hasFDerivAt_fderiv_examplePi x).differentiableAt

theorem fderiv_fderiv_examplePi_apply (x u v : Fin 2 → ℝ) (i : Fin 2) :
    fderiv ℝ (fderiv ℝ examplePi) x u v i =
      ∑ j : Fin 2, ∑ k : Fin 2, u j * v k * exampleHessianMatrix (x 0) (x 1) i j k := by
  rw [(hasFDerivAt_fderiv_examplePi x).fderiv]
  fin_cases i <;>
    simp [exampleHessianMatrix, Fin.sum_univ_two] <;>
    ring

theorem piSecondPartial_examplePi (x : Fin 2 → ℝ) (i j k : Fin 2) :
    piSecondPartial examplePi x i j k = exampleHessianMatrix (x 0) (x 1) i j k := by
  rw [piSecondPartial_apply, fderiv_fderiv_examplePi_apply]
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [Pi.single_apply]

/-- Fréchet derivative of `exampleEuc` at any `x : EuclideanSpace ℝ (Fin 2)`. -/
theorem hasFDerivAt_exampleEuc (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt exampleEuc
      (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) (exampleJacobianMatrix (x 0) (x 1))) x := by
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)
  have hcomp : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ e.symm (examplePi (e y)))
      (e.symm.toContinuousLinearMap.comp
        ((piMulVecCLM (exampleJacobianMatrix (e x 0) (e x 1))).comp e.toContinuousLinearMap)) x :=
    e.symm.toContinuousLinearMap.hasFDerivAt.comp x
      ((hasFDerivAt_examplePi (e x)).comp x e.toContinuousLinearMap.hasFDerivAt)
  have hfun : (fun y : EuclideanSpace ℝ (Fin 2) ↦ e.symm (examplePi (e y))) = exampleEuc := rfl
  rw [hfun] at hcomp
  refine hcomp.congr_fderiv ?_
  ext u i
  fin_cases i <;>
    simp [e, piMulVecCLM_apply, exampleJacobianMatrix, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two]

theorem fderiv_exampleEuc (x : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ exampleEuc x =
      Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) (exampleJacobianMatrix (x 0) (x 1)) :=
  (hasFDerivAt_exampleEuc x).fderiv

theorem differentiableAt_exampleEuc (x : EuclideanSpace ℝ (Fin 2)) :
    DifferentiableAt ℝ exampleEuc x :=
  (hasFDerivAt_exampleEuc x).differentiableAt

theorem euclideanJacobian_exampleEuc (x : EuclideanSpace ℝ (Fin 2)) :
    euclideanJacobian exampleEuc x = exampleJacobianMatrix (x 0) (x 1) := by
  ext i j
  rw [euclideanJacobian_apply, fderiv_exampleEuc]
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Second Fréchet derivative of `exampleEuc` and its differentiability everywhere. -/
theorem differentiableAt_fderiv_exampleEuc (x : EuclideanSpace ℝ (Fin 2)) :
    DifferentiableAt ℝ (fderiv ℝ exampleEuc) x := by
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)
  let post : ((Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)) →L[ℝ]
      (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :=
    (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin 2)) (Fin 2 → ℝ)
      (EuclideanSpace ℝ (Fin 2))).flip e.toContinuousLinearMap |>.comp
      (ContinuousLinearMap.compL ℝ (Fin 2 → ℝ) (Fin 2 → ℝ) (EuclideanSpace ℝ (Fin 2))
        e.symm.toContinuousLinearMap)
  have heq : fderiv ℝ exampleEuc = fun y : EuclideanSpace ℝ (Fin 2) ↦
      post (fderiv ℝ examplePi (e y)) := by
    ext y u i
    rw [fderiv_exampleEuc, fderiv_examplePi]
    fin_cases i <;>
      simp [post, e, piMulVecCLM_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  rw [heq]
  exact post.differentiableAt.comp x
    ((differentiableAt_fderiv_examplePi (e x)).comp x e.toContinuousLinearMap.differentiableAt)

theorem euclideanSecondPartial_exampleEuc (x : EuclideanSpace ℝ (Fin 2)) (i j k : Fin 2) :
    euclideanSecondPartial exampleEuc x i j k = exampleHessianMatrix (x 0) (x 1) i j k := by
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)
  let post : ((Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)) →L[ℝ]
      (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :=
    (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin 2)) (Fin 2 → ℝ)
      (EuclideanSpace ℝ (Fin 2))).flip e.toContinuousLinearMap |>.comp
      (ContinuousLinearMap.compL ℝ (Fin 2 → ℝ) (Fin 2 → ℝ) (EuclideanSpace ℝ (Fin 2))
        e.symm.toContinuousLinearMap)
  have heq : fderiv ℝ exampleEuc = fun y : EuclideanSpace ℝ (Fin 2) ↦
      post (fderiv ℝ examplePi (e y)) := by
    ext y u m
    rw [fderiv_exampleEuc, fderiv_examplePi]
    fin_cases m <;>
      simp [post, e, piMulVecCLM_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hf2 : fderiv ℝ (fderiv ℝ exampleEuc) x =
      post.comp ((fderiv ℝ (fderiv ℝ examplePi) (e x)).comp e.toContinuousLinearMap) := by
    rw [heq]
    exact (post.hasFDerivAt.comp x
      ((hasFDerivAt_fderiv_examplePi (e x)).differentiableAt.hasFDerivAt.comp x
        e.toContinuousLinearMap.hasFDerivAt)).fderiv
  rw [euclideanSecondPartial_apply, hf2]
  have hej : e (EuclideanSpace.single j (1 : ℝ)) = Pi.single j 1 := by
    ext m; simp [e, Pi.single_apply, eq_comm]
  have hek : e (EuclideanSpace.single k (1 : ℝ)) = Pi.single k 1 := by
    ext m; simp [e, Pi.single_apply, eq_comm]
  change (fderiv ℝ (fderiv ℝ examplePi) (e x)
    (e (EuclideanSpace.single j 1)) (e (EuclideanSpace.single k 1))) i = _
  rw [hej, hek, fderiv_fderiv_examplePi_apply]
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [e, Pi.single_apply]

/-- Second-derivative bound `L = 15.6` (`78 / 5`) on `D = [0, 1.3] × [0, 1.8]`. -/
theorem exampleEuc_secondPartial_bound_domain {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ exampleDomain) (i j k : Fin 2) :
    |euclideanSecondPartial exampleEuc x i j k| ≤ 78 / 5 := by
  rcases hx with ⟨hx0_lo, hx0_hi, hx1_lo, hx1_hi⟩
  rw [euclideanSecondPartial_exampleEuc]
  have h000 : 12 * |x 0| ≤ 78 / 5 := by rw [abs_of_nonneg hx0_lo]; linarith
  have h101 : 3 * x 1 ^ 2 ≤ 78 / 5 := by nlinarith
  have h111 : 6 * |x 0| * |x 1| ≤ 78 / 5 := by
    rw [abs_of_nonneg hx0_lo, abs_of_nonneg hx1_lo]; nlinarith
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [exampleHessianMatrix, h000, h101, h111] <;>
    norm_num

/-- Second-derivative bound `L₀ = 16.8` (`84 / 5`) on `[0, 1.4] × [0, 1.9]`, which contains `G₀`. -/
theorem exampleEuc_secondPartial_bound_extended {x : EuclideanSpace ℝ (Fin 2)}
    (hx0_lo : 0 ≤ x 0) (hx0_hi : x 0 ≤ 7 / 5) (hx1_lo : 0 ≤ x 1) (hx1_hi : x 1 ≤ 19 / 10)
    (i j k : Fin 2) :
    |euclideanSecondPartial exampleEuc x i j k| ≤ 84 / 5 := by
  rw [euclideanSecondPartial_exampleEuc]
  have h000 : 12 * |x 0| ≤ 84 / 5 := by rw [abs_of_nonneg hx0_lo]; linarith
  have h101 : 3 * x 1 ^ 2 ≤ 84 / 5 := by nlinarith
  have h111 : 6 * |x 0| * |x 1| ≤ 84 / 5 := by
    rw [abs_of_nonneg hx0_lo, abs_of_nonneg hx1_lo]; nlinarith
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [exampleHessianMatrix, h000, h101, h111] <;>
    norm_num

/-! ### 2. Failure of Theorem 2 and Convergence via Theorem 3 -/

/-- Exact value of `examplePi` at `X^{(0)} = (1.2, 1.7)^T`: `(-0.434, 0.1956)^T`. -/
theorem examplePi_x0 :
    examplePi exampleX0Pi 0 = -217 / 500 ∧ examplePi exampleX0Pi 1 = 489 / 2500 := by
  constructor <;> simp [examplePi, exampleF1, exampleF2] <;> norm_num

/-- Exact Jacobian determinant at `X^{(0)}`: `Δ = 97.95476 = 2448869 / 25000 ≠ 0`. -/
theorem example_det_x0 :
    (exampleJacobianMatrix (6 / 5) (17 / 10)).det = 2448869 / 25000 := by
  simp [exampleJacobianMatrix, Matrix.det_fin_two]
  norm_num

/-- **Section 4 (`\label{num}`, Table `\label{tb0}`, row `i = 1`) first Kogan iterate**:
Starting from `X^{(0)} = (1.2, 1.7)^T` with `U₀ = J(X^{(0)})⁻¹`, the exact first Kogan iterate
`X^{(1)} = X^{(0)} - U₀ P(X^{(0)})` agrees with `(1.234876263286, 1.660979680824)^T` to within
`10⁻¹¹` in both coordinates. -/
theorem example_koganIter_one_approx :
    let U₀ := Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ)
      (matrixAdjugateInv (euclideanJacobian exampleEuc exampleX0Euc))
    let x₁ := koganIter exampleEuc exampleX0Euc U₀ 1
    |x₁ 0 - 1234876263286 / 1000000000000| < 1 / 10 ^ 11 ∧
    |x₁ 1 - 1660979680824 / 1000000000000| < 1 / 10 ^ 11 := by
  intro U₀ x₁
  have hx₁ : x₁ = exampleX0Euc - U₀ (exampleEuc exampleX0Euc) := by
    simp [x₁, koganIter_succ]
  have h0 : x₁ 0 = 15120251 / 12244345 := by
    rw [hx₁]
    simp only [U₀, WithLp.ofLp_sub, Pi.sub_apply, Matrix.toEuclideanCLM_apply_apply,
      matrixAdjugateInv_apply, euclideanJacobian_exampleEuc, exampleX0Euc_apply_zero,
      exampleX0Euc_apply_one, Fin.sum_univ_two, Matrix.cofactor_apply, Matrix.adjugate_fin_two,
      Matrix.det_fin_two, exampleJacobianMatrix, Matrix.of_apply, exampleEuc, examplePi,
      exampleF1, exampleF2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num
  have h1 : x₁ 1 = 81350433 / 48977380 := by
    rw [hx₁]
    simp only [U₀, WithLp.ofLp_sub, Pi.sub_apply, Matrix.toEuclideanCLM_apply_apply,
      matrixAdjugateInv_apply, euclideanJacobian_exampleEuc, exampleX0Euc_apply_zero,
      exampleX0Euc_apply_one, Fin.sum_univ_two, Matrix.cofactor_apply, Matrix.adjugate_fin_two,
      Matrix.det_fin_two, exampleJacobianMatrix, Matrix.of_apply, exampleEuc, examplePi,
      exampleF1, exampleF2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num
  rw [h0, h1]
  constructor <;> norm_num

/-- Cofactor sum bound `B_∞ = 0.27` at `X^{(0)}` for Theorem 2 (`2°`). -/
theorem example_cofactor_sum_x0 :
    (1 / |(exampleJacobianMatrix (6 / 5) (17 / 10)).det|) *
      ∑ i : Fin 2, ∑ k : Fin 2,
        |matrixCofactor (exampleJacobianMatrix (6 / 5) (17 / 10)) i k| ≤ 27 / 100 := by
  rw [example_det_x0, abs_of_pos (by norm_num)]
  simp only [Fin.sum_univ_two, Matrix.cofactor_apply, Matrix.adjugate_fin_two,
    exampleJacobianMatrix, Matrix.of_apply]
  norm_num

/-- In Section 4, the `ℓ^∞` parameter `h = 0.27^2 * 0.434 * (4 * 15.6)` exceeds `a`,
so condition `4°` of Theorem 2 fails at `X^{(0)} = (1.2, 1.7)^T`. -/
theorem example_theorem2_fails :
    koganRoot < (27 / 100 : ℝ) ^ 2 * (217 / 500) * ((2 : ℝ) ^ 2 * (78 / 5)) := by
  have ha_lt := koganRoot_lt
  linarith

/-- Eigenvalue bound for `2 × 2` real matrices `M * Mᴴ`: if `2 * lam > tr(M * Mᴴ)` and
`det(lam * I - M * Mᴴ) > 0`, then every eigenvalue of `M * Mᴴ` is at most `lam`. -/
theorem eigenvalues_mul_conjTranspose_le_two {M : Matrix (Fin 2) (Fin 2) ℝ} {lam : ℝ}
    (hH_def : ∀ H : Matrix (Fin 2) (Fin 2) ℝ, H = M * Mᴴ →
      0 < (lam - H 0 0) + (lam - H 1 1) ∧
      H 0 1 * H 1 0 < (lam - H 0 0) * (lam - H 1 1)) :
    ∀ k : Fin 2, (Matrix.isHermitian_mul_conjTranspose_self M).eigenvalues k ≤ lam := by
  let hH := Matrix.isHermitian_mul_conjTranspose_self M
  let H := M * Mᴴ
  obtain ⟨htr, hdet⟩ := hH_def H rfl
  have hsym : H 1 0 = H 0 1 := by
    have h10 := congrFun (congrFun hH.eq 1) 0
    simpa [H] using h10.symm
  have hsq_nn : 0 ≤ H 0 1 * H 1 0 := by rw [hsym]; exact mul_self_nonneg _
  have hd0 : 0 < lam - H 0 0 := by nlinarith
  have hd1 : 0 < lam - H 1 1 := by nlinarith
  intro k
  by_contra hgt
  push Not at hgt
  let μ := hH.eigenvalues k
  let v := hH.eigenvectorBasis k
  have heig : H *ᵥ (WithLp.ofLp v) = μ • (WithLp.ofLp v) :=
    hH.mulVec_eigenvectorBasis k
  have he0 : H 0 0 * v 0 + H 0 1 * v 1 = μ * v 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun heig 0
  have he1 : H 1 0 * v 0 + H 1 1 * v 1 = μ * v 1 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun heig 1
  have hpos_det : 0 < (μ - H 0 0) * (μ - H 1 1) - H 0 1 * H 1 0 := by
    have h1 : lam - H 0 0 < μ - H 0 0 := by linarith
    have h2 : lam - H 1 1 < μ - H 1 1 := by linarith
    nlinarith
  have hv0 : v 0 = 0 := by
    have hlin : ((μ - H 0 0) * (μ - H 1 1) - H 0 1 * H 1 0) * v 0 =
        (μ - H 1 1) * ((μ * v 0) - (H 0 0 * v 0 + H 0 1 * v 1)) +
        H 0 1 * ((μ * v 1) - (H 1 0 * v 0 + H 1 1 * v 1)) := by ring
    rw [he0, he1] at hlin
    simp only [sub_self, mul_zero, add_zero, mul_eq_zero] at hlin
    exact hlin.resolve_left (ne_of_gt hpos_det)
  have hv1 : v 1 = 0 := by
    have hlin : ((μ - H 0 0) * (μ - H 1 1) - H 0 1 * H 1 0) * v 1 =
        H 1 0 * ((μ * v 0) - (H 0 0 * v 0 + H 0 1 * v 1)) +
        (μ - H 0 0) * ((μ * v 1) - (H 1 0 * v 0 + H 1 1 * v 1)) := by ring
    rw [he0, he1] at hlin
    simp only [sub_self, mul_zero, add_zero, mul_eq_zero] at hlin
    exact hlin.resolve_left (ne_of_gt hpos_det)
  have hv_zero : v = 0 := by
    ext i
    fin_cases i <;> simp [hv0, hv1]
  have hv_norm : ‖v‖ = 1 := hH.eigenvectorBasis.orthonormal.1 k
  rw [hv_zero, norm_zero] at hv_norm
  norm_num at hv_norm

/-- Eigenvalue bound `λ ≤ 0.01212` (`B = 0.1101`) for `U₀ * U₀ᵀ` at `X^{(0)} = (1.2, 1.7)^T`. -/
theorem example_eigenvalue_x0 :
    ∀ k : Fin 2,
      (Matrix.isHermitian_mul_conjTranspose_self
        (matrixAdjugateInv (euclideanJacobian exampleEuc exampleX0Euc))).eigenvalues k ≤
        1212 / 100000 := by
  rw [euclideanJacobian_exampleEuc, exampleX0Euc_apply_zero, exampleX0Euc_apply_one]
  refine eigenvalues_mul_conjTranspose_le_two fun H hH ↦ ?_
  have h00 : H 0 0 =
      (matrixAdjugateInv (exampleJacobianMatrix (6 / 5) (17 / 10)) 0 0) ^ 2 +
      (matrixAdjugateInv (exampleJacobianMatrix (6 / 5) (17 / 10)) 0 1) ^ 2 := by
    rw [hH]
    simp [Matrix.mul_apply, Fin.sum_univ_two, sq]
  have h01 : H 0 1 =
      matrixAdjugateInv (exampleJacobianMatrix (6 / 5) (17 / 10)) 0 0 *
        matrixAdjugateInv (exampleJacobianMatrix (6 / 5) (17 / 10)) 1 0 +
      matrixAdjugateInv (exampleJacobianMatrix (6 / 5) (17 / 10)) 0 1 *
        matrixAdjugateInv (exampleJacobianMatrix (6 / 5) (17 / 10)) 1 1 := by
    rw [hH]
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  have h10 : H 1 0 = H 0 1 := by
    rw [hH]
    simp [Matrix.mul_apply, Fin.sum_univ_two, mul_comm]
  have h11 : H 1 1 =
      (matrixAdjugateInv (exampleJacobianMatrix (6 / 5) (17 / 10)) 1 0) ^ 2 +
      (matrixAdjugateInv (exampleJacobianMatrix (6 / 5) (17 / 10)) 1 1) ^ 2 := by
    rw [hH]
    simp [Matrix.mul_apply, Fin.sum_univ_two, sq]
  rw [h00, h10, h01, h11]
  simp only [matrixAdjugateInv_apply]
  rw [example_det_x0]
  simp only [Matrix.cofactor_apply, Matrix.adjugate_fin_two, exampleJacobianMatrix,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  constructor <;> norm_num

/-- Upper bound `koganRadiusFactor koganRoot < 111 / 50` on the convergence-ball multiplier. -/
theorem koganRadiusFactor_root_lt : koganRadiusFactor koganRoot < 111 / 50 := by
  have ha_gt := koganRoot_gt
  have ha_lt := koganRoot_lt
  have hsq_gt : (477 / 1000 : ℝ) ^ 2 < koganRoot ^ 2 := by nlinarith
  have hsq_lt : koganRoot ^ 2 < (478 / 1000 : ℝ) ^ 2 := by nlinarith
  norm_num at hsq_gt hsq_lt
  have hden : 0 < 2 * (1 - koganRoot - koganRoot ^ 2) := by linarith
  rw [koganRadiusFactor_def, div_lt_iff₀ hden]
  have hlin : (111 / 50 : ℝ) * (2 * (1 - koganRoot - koganRoot ^ 2)) =
      111 / 25 - (111 / 25) * koganRoot - (111 / 25) * koganRoot ^ 2 := by ring
  have h1 : (86 / 25 : ℝ) * koganRoot < (86 / 25) * (478 / 1000) := by linarith
  have h2 : (86 / 25 : ℝ) * koganRoot ^ 2 < (86 / 25) * (57121 / 250000) := by linarith
  linarith

/-- **Section 4 Theorem 3 application at `X^{(0)} = (1.2, 1.7)^T`**:
With `B = 0.1101` (`λ ≤ 0.01212`), `η = 0.4761`, and `K = 2 √2 · (84 / 5)`, Theorem 3 guarantees a
root `X^* ∈ G₀` and doubly-exponential convergence of Kogan's process starting from `X^{(0)}`. -/
theorem example_theorem3_at_x0 :
    let B : ℝ := 1101 / 10000
    let η : ℝ := 4761 / 10000
    let K : ℝ := 2 * Real.sqrt 2 * (84 / 5)
    let h : ℝ := B ^ 2 * η * K
    KoganConvergesOn exampleEuc exampleX0Euc
      (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ)
        (matrixAdjugateInv (euclideanJacobian exampleEuc exampleX0Euc)))
      koganRoot B η h := by
  intro B η K h
  have hdet : (euclideanJacobian exampleEuc exampleX0Euc).det ≠ 0 := by
    rw [euclideanJacobian_exampleEuc, exampleX0Euc_apply_zero, exampleX0Euc_apply_one,
      example_det_x0]
    norm_num
  have hη : Real.sqrt (∑ i : Fin 2, (exampleEuc exampleX0Euc i) ^ 2) ≤ η := by
    have hsq : ∑ i : Fin 2, (exampleEuc exampleX0Euc i) ^ 2 ≤ η ^ 2 := by
      simp only [Fin.sum_univ_two, exampleEuc, examplePi, exampleF1, exampleF2,
        WithLp.ofLp_toLp, exampleX0Euc_apply_zero, exampleX0Euc_apply_one,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, η]
      norm_num
    exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by norm_num [η]))
  have hB : Real.sqrt (1212 / 100000) ≤ B :=
    (Real.sqrt_le_sqrt (by norm_num [B])).trans_eq (Real.sqrt_sq (by norm_num [B]))
  have hG0 : ∀ x ∈ koganRegion koganRoot B η exampleX0Euc,
      0 ≤ x 0 ∧ x 0 ≤ 7 / 5 ∧ 0 ≤ x 1 ∧ x 1 ≤ 19 / 10 := by
    intro x hx
    rw [mem_koganRegion_iff] at hx
    have hr := koganRadiusFactor_root_lt
    have hrad : koganRadiusFactor koganRoot * B * η < 12 / 100 := by
      calc koganRadiusFactor koganRoot * B * η
          ≤ (111 / 50) * B * η := by gcongr
        _ < 12 / 100 := by norm_num [B, η]
    have hc0 : |x 0 - exampleX0Euc 0| ≤ ‖x - exampleX0Euc‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - exampleX0Euc) 0
    have hc1 : |x 1 - exampleX0Euc 1| ≤ ‖x - exampleX0Euc‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - exampleX0Euc) 1
    rw [exampleX0Euc_apply_zero] at hc0
    rw [exampleX0Euc_apply_one] at hc1
    rcases abs_le.mp (hc0.trans (hx.trans hrad.le)) with ⟨h0l, h0u⟩
    rcases abs_le.mp (hc1.trans (hx.trans hrad.le)) with ⟨h1l, h1u⟩
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hL : ∀ x ∈ koganRegion koganRoot B η exampleX0Euc,
      ∀ i j k : Fin 2, |euclideanSecondPartial exampleEuc x i j k| ≤ 84 / 5 := by
    intro x hx i j k
    obtain ⟨h0l, h0u, h1l, h1u⟩ := hG0 x hx
    exact exampleEuc_secondPartial_bound_extended h0l h0u h1l h1u i j k
  have hK : ((2 : ℕ) : ℝ) * Real.sqrt (2 : ℕ) * (84 / 5) ≤ K := by
    simp [K]
  have hha : h ≤ koganRoot := by
    have hsqrt2 : Real.sqrt 2 < 3 / 2 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    have ha_gt := koganRoot_gt
    dsimp only [h, B, η, K]
    nlinarith
  exact koganTheorem3 koganRoot_spec hdet hη (by norm_num) example_eigenvalue_x0 hB
    (fun x _ ↦ differentiableAt_exampleEuc x)
    (fun x _ ↦ differentiableAt_fderiv_exampleEuc x)
    (by norm_num) hL hK rfl hha

/-- The tightened disk `G₁` of radius `0.028` centered at `X^{(1)} = (1.23488, 1.660982)^T`
is contained in the target rectangle `D = [0, 1.3] × [0, 1.8]`. -/
theorem example_tightened_ball_subset_domain :
    Metric.closedBall exampleX1Euc (28 / 1000) ⊆ exampleDomain := by
  intro x hx
  rw [Metric.mem_closedBall, dist_eq_norm] at hx
  have hc0 : |x 0 - exampleX1Euc 0| ≤ ‖x - exampleX1Euc‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - exampleX1Euc) 0
  have hc1 : |x 1 - exampleX1Euc 1| ≤ ‖x - exampleX1Euc‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - exampleX1Euc) 1
  rw [exampleX1Euc_apply_zero] at hc0
  rw [exampleX1Euc_apply_one] at hc1
  rcases abs_le.mp (hc0.trans hx) with ⟨h0l, h0u⟩
  rcases abs_le.mp (hc1.trans hx) with ⟨h1l, h1u⟩
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- **Tightened-region convergence on `G₁ ⊂ D`**: applying Theorem 3 (cofactor form) at
`X^{(1)} = (1.23488, 1.660982)^T` locates the root `X^*` inside `G₁ ⊂ D`. -/
theorem example_theorem3_at_x1 :
    let B₁ : ℝ := 15 / 100
    let η₁ : ℝ := 1 / 100
    let K₁ : ℝ := 2 * Real.sqrt 2 * (78 / 5)
    let h₁ : ℝ := B₁ ^ 2 * η₁ * K₁
    koganRegion koganRoot B₁ η₁ exampleX1Euc ⊆ Metric.closedBall exampleX1Euc (28 / 1000) ∧
    KoganConvergesOn exampleEuc exampleX1Euc
      (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ)
        (matrixAdjugateInv (euclideanJacobian exampleEuc exampleX1Euc)))
      koganRoot B₁ η₁ h₁ := by
  intro B₁ η₁ K₁ h₁
  have hsub : koganRegion koganRoot B₁ η₁ exampleX1Euc ⊆
      Metric.closedBall exampleX1Euc (28 / 1000) := by
    intro x hx
    rw [mem_koganRegion_iff] at hx
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hr := koganRadiusFactor_root_lt
    have hrad : koganRadiusFactor koganRoot * B₁ * η₁ ≤ 28 / 1000 := by
      calc koganRadiusFactor koganRoot * B₁ * η₁
          ≤ (111 / 50) * B₁ * η₁ := by gcongr
        _ ≤ 28 / 1000 := by norm_num [B₁, η₁]
    exact hx.trans hrad
  have hjac : euclideanJacobian exampleEuc exampleX1Euc =
      exampleJacobianMatrix (123488 / 100000) (1660982 / 1000000) :=
    euclideanJacobian_exampleEuc exampleX1Euc
  have hdet_pos : 0 < (euclideanJacobian exampleEuc exampleX1Euc).det := by
    rw [hjac]
    simp [exampleJacobianMatrix, Matrix.det_fin_two]
    norm_num
  have hdet : (euclideanJacobian exampleEuc exampleX1Euc).det ≠ 0 := hdet_pos.ne'
  have hη : Real.sqrt (∑ i : Fin 2, (exampleEuc exampleX1Euc i) ^ 2) ≤ η₁ := by
    have hsq : ∑ i : Fin 2, (exampleEuc exampleX1Euc i) ^ 2 ≤ η₁ ^ 2 := by
      simp only [Fin.sum_univ_two, exampleEuc, examplePi, exampleF1, exampleF2,
        WithLp.ofLp_toLp, exampleX1Euc_apply_zero, exampleX1Euc_apply_one,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, η₁]
      norm_num
    exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by norm_num [η₁]))
  have hB : (1 / |(euclideanJacobian exampleEuc exampleX1Euc).det|) *
      Real.sqrt (∑ i : Fin 2, ∑ k : Fin 2,
        (matrixCofactor (euclideanJacobian exampleEuc exampleX1Euc) i k) ^ 2) ≤ B₁ := by
    rw [abs_of_pos hdet_pos, one_div, inv_mul_eq_div, div_le_iff₀ hdet_pos, hjac]
    have hsq_rhs :
        ∑ i : Fin 2, ∑ k : Fin 2,
          (matrixCofactor (exampleJacobianMatrix (123488 / 100000) (1660982 / 1000000)) i k) ^ 2 ≤
          (B₁ * (exampleJacobianMatrix (123488 / 100000) (1660982 / 1000000)).det) ^ 2 := by
      simp only [Fin.sum_univ_two, Matrix.cofactor_apply, Matrix.adjugate_fin_two,
        exampleJacobianMatrix, Matrix.of_apply, Matrix.det_fin_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, B₁]
      norm_num
    have hrhs_nn : 0 ≤ B₁ * (exampleJacobianMatrix (123488 / 100000) (1660982 / 1000000)).det := by
      rw [← hjac]
      exact mul_nonneg (by norm_num [B₁]) hdet_pos.le
    exact (Real.sqrt_le_sqrt hsq_rhs).trans_eq (Real.sqrt_sq hrhs_nn)
  have hL : ∀ x ∈ koganRegion koganRoot B₁ η₁ exampleX1Euc,
      ∀ i j k : Fin 2, |euclideanSecondPartial exampleEuc x i j k| ≤ 78 / 5 :=
    fun x hx ↦ exampleEuc_secondPartial_bound_domain
      (example_tightened_ball_subset_domain (hsub hx))
  have hK : ((2 : ℕ) : ℝ) * Real.sqrt (2 : ℕ) * (78 / 5) ≤ K₁ := by simp [K₁]
  have hha : h₁ ≤ koganRoot := by
    have hsqrt2 : Real.sqrt 2 < 3 / 2 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    have ha_gt := koganRoot_gt
    dsimp only [h₁, B₁, η₁, K₁]
    nlinarith
  exact ⟨hsub, koganTheorem3_of_cofactor koganRoot_spec hdet hη hB
    (fun x _ ↦ differentiableAt_exampleEuc x)
    (fun x _ ↦ differentiableAt_fderiv_exampleEuc x)
    (by norm_num) hL hK rfl hha⟩

/-- Non-degenerate joint-hypothesis witness for `koganTheorem2` on the two-dimensional nonlinear
system `examplePi` at `X^{(1)} = (1.23488, 1.660982)^T` with `B = 27 / 100`, `η = 1 / 100`,
`L = 78 / 5`, and `K = 4 * (78 / 5)`. -/
theorem koganTheorem2_witness :
    let x₁Pi : Fin 2 → ℝ := ![123488 / 100000, 1660982 / 1000000]
    let B : ℝ := 27 / 100
    let η : ℝ := 1 / 100
    let L : ℝ := 78 / 5
    let K : ℝ := (2 : ℝ) ^ 2 * L
    let h : ℝ := B ^ 2 * η * K
    KoganConvergesOn examplePi x₁Pi
      (piMulVecCLM (matrixAdjugateInv (piJacobian examplePi x₁Pi)))
      koganRoot B η h := by
  intro x₁Pi B η L K h
  have hjac : piJacobian examplePi x₁Pi =
      exampleJacobianMatrix (123488 / 100000) (1660982 / 1000000) := by
    rw [piJacobian_examplePi]
    simp [x₁Pi]
  have hdet_pos : 0 < (piJacobian examplePi x₁Pi).det := by
    rw [hjac]
    simp [exampleJacobianMatrix, Matrix.det_fin_two]
    norm_num
  have hdet : (piJacobian examplePi x₁Pi).det ≠ 0 := hdet_pos.ne'
  have hη : ∀ i : Fin 2, |examplePi x₁Pi i| ≤ η := by
    intro i
    fin_cases i <;>
      simp [examplePi, exampleF1, exampleF2, x₁Pi, η] <;>
      norm_num
  have hB : (1 / |(piJacobian examplePi x₁Pi).det|) *
      ∑ i : Fin 2, ∑ k : Fin 2, |matrixCofactor (piJacobian examplePi x₁Pi) i k| ≤ B := by
    rw [abs_of_pos hdet_pos, one_div, inv_mul_eq_div, div_le_iff₀ hdet_pos, hjac]
    simp only [Fin.sum_univ_two, Matrix.cofactor_apply, Matrix.adjugate_fin_two,
      exampleJacobianMatrix, Matrix.of_apply, Matrix.det_fin_two, B]
    norm_num
  have hrect : ∀ x ∈ koganRegion koganRoot B η x₁Pi,
      0 ≤ x 0 ∧ x 0 ≤ 13 / 10 ∧ 0 ≤ x 1 ∧ x 1 ≤ 9 / 5 := by
    intro x hx
    rw [mem_koganRegion_iff] at hx
    have hr := koganRadiusFactor_root_lt
    have hrad : koganRadiusFactor koganRoot * B * η ≤ 6 / 1000 := by
      calc koganRadiusFactor koganRoot * B * η
          ≤ (111 / 50) * B * η := by gcongr
        _ ≤ 6 / 1000 := by norm_num [B, η]
    have hc0 : |x 0 - x₁Pi 0| ≤ ‖x - x₁Pi‖ := by
      simpa [Real.norm_eq_abs] using norm_le_pi_norm (x - x₁Pi) 0
    have hc1 : |x 1 - x₁Pi 1| ≤ ‖x - x₁Pi‖ := by
      simpa [Real.norm_eq_abs] using norm_le_pi_norm (x - x₁Pi) 1
    have hx0 : x₁Pi 0 = 123488 / 100000 := rfl
    have hx1 : x₁Pi 1 = 1660982 / 1000000 := rfl
    rw [hx0] at hc0
    rw [hx1] at hc1
    rcases abs_le.mp (hc0.trans (hx.trans hrad)) with ⟨h0l, h0u⟩
    rcases abs_le.mp (hc1.trans (hx.trans hrad)) with ⟨h1l, h1u⟩
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hL : ∀ x ∈ koganRegion koganRoot B η x₁Pi,
      ∀ i j k : Fin 2, |piSecondPartial examplePi x i j k| ≤ L := by
    intro x hx i j k
    obtain ⟨hx0_lo, hx0_hi, hx1_lo, hx1_hi⟩ := hrect x hx
    rw [piSecondPartial_examplePi]
    have h000 : 12 * |x 0| ≤ L := by rw [abs_of_nonneg hx0_lo]; dsimp only [L]; linarith
    have h101 : 3 * x 1 ^ 2 ≤ L := by dsimp only [L]; nlinarith
    have h111 : 6 * |x 0| * |x 1| ≤ L := by
      rw [abs_of_nonneg hx0_lo, abs_of_nonneg hx1_lo]; dsimp only [L]; nlinarith
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp [exampleHessianMatrix, L, h000, h101, h111] <;>
      norm_num
  have hK : ((2 : ℕ) : ℝ) ^ 2 * L ≤ K := by
    simp [K]
  have hha : h ≤ koganRoot := by
    have ha_gt := koganRoot_gt
    dsimp only [h, B, η, K, L]
    linarith
  exact koganTheorem2 koganRoot_spec hdet hη (by norm_num) hB
    (fun x _ ↦ differentiableAt_examplePi x)
    (fun x _ ↦ differentiableAt_fderiv_examplePi x)
    (by norm_num [L]) hL hK rfl hha

end NumericalSystem

/-! ### 3. Compiling Counterexamples for Source Discrepancies (`README.md#formalization-notes`) -/

section ErrataCounterexamples

/-- **Counterexample for `\eqref{inTheorem}` (equality vs. upper bound at `n = 1`)**:
For the affine map `P(x) = x - 1` on `ℝ` with `x₀ = 0`, `U₀ = id`, `B = 1`, `η = 1`, `K = a`,
and `h = a`, all hypotheses of Theorem 1 hold, yet `x₁ = 1 = x^*` gives `‖x₁ - x^*‖ = 0`,
whereas the right-hand side of `\eqref{inTheorem}` is strictly positive. -/
theorem erratum_inTheorem_eq_false :
    let P : ℝ → ℝ := fun x ↦ x - 1
    let U₀ : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
    let B : ℝ := 1
    let η : ℝ := 1
    let K : ℝ := koganRoot
    let h : ℝ := B ^ 2 * η * K
    (fderiv ℝ P 0).comp U₀ = ContinuousLinearMap.id ℝ ℝ ∧
    ‖U₀‖ ≤ B ∧
    ‖P 0‖ ≤ η ∧
    (∀ x ∈ koganRegion koganRoot B η (0 : ℝ), ‖fderiv ℝ (fderiv ℝ P) x‖ ≤ K) ∧
    h ≤ koganRoot ∧
    P (koganIter P 0 U₀ 1) = 0 ∧
    ‖koganIter P 0 U₀ 1 - 1‖ ≠
      (h * (1 + h) / 2) * ((koganS h) ^ (1 - 1) / (1 - koganS h)) *
        (koganN1 h * h) ^ (2 ^ 1 - 2) * B * η := by
  intro P U₀ B η K h
  have hfderiv : ∀ x : ℝ, fderiv ℝ P x = ContinuousLinearMap.id ℝ ℝ := by
    intro x
    have hsub : HasFDerivAt (fun t : ℝ ↦ t - (1 : ℝ)) (ContinuousLinearMap.id ℝ ℝ) x := by
      convert ((hasFDerivAt_id x).sub (hasFDerivAt_const (1 : ℝ) x)) using 1
      · rfl
      · exact (sub_zero (ContinuousLinearMap.id ℝ ℝ)).symm
    exact hsub.fderiv
  have hfderiv2 : ∀ x : ℝ, fderiv ℝ (fderiv ℝ P) x = 0 := by
    intro x
    have hconst : fderiv ℝ P = fun _ : ℝ ↦ ContinuousLinearMap.id ℝ ℝ := funext hfderiv
    rw [hconst]
    exact (hasFDerivAt_const (ContinuousLinearMap.id ℝ ℝ) x).fderiv
  have hx1 : koganIter P 0 U₀ 1 = 1 := by
    simp [koganIter_succ, P, U₀]
  have ha_pos : 0 < koganRoot := by linarith [koganRoot_gt]
  have hh_eq : h = koganRoot := by dsimp only [h, B, η, K]; ring
  have h1S : 0 < 1 - koganS koganRoot := sub_pos.mpr (koganS_lt_one koganRoot)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hfderiv]
    ext
    simp [U₀]
  · simp [U₀, B]
  · simp [P, η]
  · intro x _
    rw [hfderiv2, norm_zero]
    exact ha_pos.le
  · rw [hh_eq]
  · rw [hx1]; simp [P]
  · rw [hx1, sub_self, norm_zero]
    symm
    refine ne_of_gt ?_
    rw [hh_eq]
    dsimp only [B, η]
    simp only [Nat.pow_one, Nat.sub_self, pow_zero, one_div, mul_one]
    exact mul_pos (by positivity) (inv_pos.mpr h1S)

/-- **Counterexample for `\eqref{200}` (transposed cofactor indices in `‖J₀⁻¹‖_∞`)**:
For `M = !![1, 3; 2, 4]`, `‖M⁻¹‖_∞ = 7 / 2`, whereas the row-wise cofactor formula
`max_i (1 / |Δ|) ∑_j |A_{ij}|` evaluates to `3 < 7 / 2`. -/
theorem erratum_eq200_transposed_cofactor :
    let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then 1 else 3)
      else (if j = 0 then 2 else 4)
    M.det ≠ 0 ∧
    max ((1 / |M.det|) * (|matrixCofactor M 0 0| + |matrixCofactor M 0 1|))
        ((1 / |M.det|) * (|matrixCofactor M 1 0| + |matrixCofactor M 1 1|)) <
      ‖piMulVecCLM (matrixAdjugateInv M)‖ := by
  intro M
  have hdet : M.det = -2 := by simp [M, Matrix.det_fin_two]; norm_num
  refine ⟨by rw [hdet]; norm_num, ?_⟩
  have hrow_max :
      max ((1 / |M.det|) * (|matrixCofactor M 0 0| + |matrixCofactor M 0 1|))
          ((1 / |M.det|) * (|matrixCofactor M 1 0| + |matrixCofactor M 1 1|)) = 3 := by
    rw [hdet]
    simp only [Matrix.cofactor_apply, Matrix.adjugate_fin_two, M, Matrix.of_apply]
    norm_num
  rw [hrow_max]
  have hv : ‖(![-1, 1] : Fin 2 → ℝ)‖ ≤ 1 := by
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro i; fin_cases i <;> norm_num
  have happly : (7 / 2 : ℝ) ≤ ‖piMulVecCLM (matrixAdjugateInv M) (![-1, 1] : Fin 2 → ℝ)‖ := by
    have h0 : ‖piMulVecCLM (matrixAdjugateInv M) (![-1, 1] : Fin 2 → ℝ) 0‖ ≤
        ‖piMulVecCLM (matrixAdjugateInv M) (![-1, 1] : Fin 2 → ℝ)‖ :=
      norm_le_pi_norm _ 0
    have hval : ‖piMulVecCLM (matrixAdjugateInv M) (![-1, 1] : Fin 2 → ℝ) 0‖ = 7 / 2 := by
      simp [piMulVecCLM_apply, matrixAdjugateInv_apply, hdet,
        Matrix.adjugate_fin_two, M, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      norm_num
    exact hval.symm.trans_le h0
  exact (by norm_num : (3 : ℝ) < 7 / 2).trans_le
    (happly.trans (ContinuousLinearMap.unit_le_opNorm (piMulVecCLM (matrixAdjugateInv M))
      (![-1, 1] : Fin 2 → ℝ) hv))

/-- **Counterexample for `\eqref{202}` and Theorem 3 Footnote 2 (missing square on `|Δ|`)**:
For `M = (1 / 2) I₂`, `‖M⁻¹‖₂ = 2`, whereas `√((1 / |Δ|) ∑_{i,k} A_{ik}^2) = √2 < 2`. -/
theorem erratum_eq202_missing_det_square :
    let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then 1 / 2 else 0)
      else (if j = 0 then 0 else 1 / 2)
    M.det ≠ 0 ∧
    Real.sqrt ((1 / |M.det|) * ∑ i : Fin 2, ∑ k : Fin 2, (matrixCofactor M i k) ^ 2) <
      ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) (matrixAdjugateInv M)‖ := by
  intro M
  have hdet : M.det = 1 / 4 := by simp [M, Matrix.det_fin_two]; norm_num
  refine ⟨by rw [hdet]; norm_num, ?_⟩
  have hprinted :
      Real.sqrt ((1 / |M.det|) * ∑ i : Fin 2, ∑ k : Fin 2, (matrixCofactor M i k) ^ 2) =
        Real.sqrt 2 := by
    rw [hdet]
    simp only [Fin.sum_univ_two, Matrix.cofactor_apply, Matrix.adjugate_fin_two, M,
      Matrix.of_apply]
    norm_num
  rw [hprinted]
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have he₀_norm : ‖e₀‖ ≤ 1 := by
    simp [e₀]
  have happly : (2 : ℝ) ≤
      ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) (matrixAdjugateInv M) e₀‖ := by
    have h0 : ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) (matrixAdjugateInv M) e₀ 0‖ ≤
        ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) (matrixAdjugateInv M) e₀‖ :=
      PiLp.norm_apply_le _ 0
    have hval : ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) (matrixAdjugateInv M) e₀ 0‖ = 2 := by
      simp only [e₀, Matrix.toEuclideanCLM_apply_apply, matrixAdjugateInv_apply, hdet,
        Matrix.cofactor_apply, Matrix.adjugate_fin_two, M, Fin.sum_univ_two, PiLp.single_apply,
        Matrix.of_apply, Real.norm_eq_abs]
      norm_num
    linarith
  have hsqrt2 : Real.sqrt 2 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hop := ContinuousLinearMap.unit_le_opNorm
    (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) (matrixAdjugateInv M)) e₀ he₀_norm
  linarith

/-- **Counterexample for Theorem 3 (`1°`) (`√(∑ x_i^2) ≤ η` instead of `√(∑ f_i(X^{(0)})^2) ≤ η`)**:
For `P(x₁, x₂) = (x₁ - 10, x₂)` at `X^{(0)} = 0` with `B = 1`, `η = 1`, `L = 1 / 10`, and
`K = 2 √2 / 10`, all printed conditions `1°`–`4°` of Theorem 3 hold, yet `P` has no root in
`koganRegion a B η 0`. -/
theorem erratum_theorem3_initial_point_norm :
    let P : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun x ↦ WithLp.toLp 2 ![x 0 - 10, x 1]
    let x₀ : EuclideanSpace ℝ (Fin 2) := 0
    let B : ℝ := 1
    let η : ℝ := 1
    let L : ℝ := 1 / 10
    let K : ℝ := (2 : ℝ) * Real.sqrt 2 * L
    let h : ℝ := B ^ 2 * η * K
    Real.sqrt (∑ i : Fin 2, (x₀ i) ^ 2) ≤ η ∧
    h ≤ koganRoot ∧
    ∀ x ∈ koganRegion koganRoot B η x₀, P x ≠ 0 := by
  intro P x₀ B η L K h
  refine ⟨?_, ?_, ?_⟩
  · simp [x₀, η]
  · have hsqrt2 : Real.sqrt 2 < 3 / 2 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    have ha_gt := koganRoot_gt
    dsimp only [h, B, η, K, L]
    nlinarith
  · intro x hx hPx
    rw [mem_koganRegion_iff] at hx
    have hc0 : |x 0 - x₀ 0| ≤ ‖x - x₀‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - x₀) 0
    have hrad : koganRadiusFactor koganRoot * B * η < 111 / 50 := by
      have hr := koganRadiusFactor_root_lt
      dsimp only [B, η]
      linarith
    have hx0_eq : x 0 = 10 := by
      have h0 := congrFun (congrArg WithLp.ofLp hPx) 0
      simp only [P, Matrix.cons_val_zero, WithLp.ofLp_zero, Pi.zero_apply] at h0
      linarith
    have hzero : x₀ 0 = 0 := rfl
    rw [hx0_eq, hzero] at hc0
    norm_num at hc0
    linarith

end ErrataCounterexamples

end Papers.arxiv_2105_05740
