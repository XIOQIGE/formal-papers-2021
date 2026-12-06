module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew McMillan, Yin Lu Young, Mary
   Robinson, "Stability of a Parametrically Driven, Coupled Oscillator System: An Auxillary
   Function Method Approach", arXiv:2110.12021, https://arxiv.org/abs/2110.12021, DOI:
   https://doi.org/10.1063/5.0076248. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.Floquet
public import PaperLib.Analysis.ODE.ComplexFloquet
public import PaperLib.Analysis.ODE.Wronskian
public import Mathlib.Algebra.Algebra.Spectrum.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.OperatorNorm
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Floquet Theory and Decoupling Reduction for Zero-Phase Coupled Oscillators

Formalization of Section 4 (Eqs. (15)–(22) and the asymptotic growth sign on line 265) of
McMillan–Young–Robinson (`arXiv:2110.12021v1`) built on `PaperLib.Analysis.ODE`. All theorems
are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `IsHillEquationSol`, `hillFundamentalMatrix`, `hillMonodromyMatrix`,
  `existsUnique_monodromyMatrix`, `det_hillMonodromyMatrix`, `hillMonodromyMatrix_invariants`.
* `exists_floquet_solution_of_eigenvalue`, `hill_floquetRepresentation_connection`.
* `IsCoupledOscillatorZeroPhaseSol`, `xPlus`, `xMinus`, `IsComplexDecoupledSol`,
  `liouvilleTransform`, `complexHillCoeff`, `isCoupledOscillatorZeroPhaseSol_iff_xPlus_and_xMinus`,
  `isComplexDecoupledSol_iff_isComplexHillSol`, `exists_floquet_sol_complexHillCoeff`.
* `tendsto_norm_floquet_zero_iff`, `unbounded_floquet_iff`,
  `tendsto_norm_decoupled_floquet_zero_iff`, `unbounded_decoupled_floquet_iff`,
  `counterexample_line_265_im_neg_stable`.

## Source correspondence

- Source: `template.tex` (Section 4, lines 211–265).
- Eq. (15): `IsHillEquationSol`, `isHillEquationSol_iff_companion`,
  `stateVec_eq_dysonSeriesLeft_mulVec`, `hillWronskian_eq`.
- Eq. (16): `hillFundamentalMatrix`, `hillMonodromyMatrix`, `existsUnique_monodromyMatrix`,
  `det_hillMonodromyMatrix`, `hillMonodromyMatrix_conj`, `hillMonodromyMatrix_invariants`.
- Eqs. (17)–(18): `exists_floquet_solution_of_eigenvalue`,
  `hill_floquetRepresentation_connection`.
- Eqs. (19)–(22):
  `xPlus`, `xMinus`, `isCoupledOscillatorZeroPhaseSol_iff_xPlus_and_xMinus`,
  `isComplexDecoupledSol_iff_isComplexHillSol`, `periodic_complexHillCoeff`,
  `exists_floquet_sol_complexHillCoeff`.
- Section 4, line 265: `tendsto_norm_floquet_zero_iff`, `unbounded_floquet_iff`,
  `tendsto_norm_decoupled_floquet_zero_iff`, `unbounded_decoupled_floquet_iff`,
  `counterexample_line_265_im_neg_stable`.

## Formalization Notes

- In `arXiv:2110.12021v1` (`template.tex`, Section 4, line 265), `y_±(t) = e^{-i μ t} f_±(t)` is
  stated to be unstable as `t → ∞` whenever `Im(μ) < 0`. Since `‖e^{-i μ t}‖ = e^{Im(μ) t}`,
  `Im(μ) < 0` yields exponential decay `‖y_±(t)‖ → 0` as `t → +∞`, while unbounded growth holds
  when `Im(μ) > 0` (and for `x_±`, when `Im(μ) > g ω₀ / 2`).
-/

public section

open Filter Set Topology
open scoped Matrix Matrix.Norms.Operator

namespace Papers.arxiv_2110_12021

/-! ### Hill's Equation, Companion Matrix, and Wronskian Constancy -/

section HillEquation

/-- A real function `x : ℝ → ℝ` solves **Hill's equation** `x'' + F(t) x = 0` when there exists
`v : ℝ → ℝ` satisfying `x' = v` and `v' = -F x` on `ℝ`. -/
@[nolint defsWithUnderscore]
def IsHillEquationSol (F : ℝ → ℝ) (x : ℝ → ℝ) : Prop :=
  ∃ v : ℝ → ℝ, (∀ t, HasDerivAt x (v t) t) ∧ (∀ t, HasDerivAt v (-F t * x t) t)

/-- Unfolded existential definition of `IsHillEquationSol`. -/
theorem isHillEquationSol_def (F : ℝ → ℝ) (x : ℝ → ℝ) :
    IsHillEquationSol F x =
      ∃ v : ℝ → ℝ, (∀ t, HasDerivAt x (v t) t) ∧ (∀ t, HasDerivAt v (-F t * x t) t) := by rfl

/-- Characterization of `IsHillEquationSol` in terms of `deriv x`. -/
theorem isHillEquationSol_iff (F : ℝ → ℝ) (x : ℝ → ℝ) :
    IsHillEquationSol F x ↔
      (∀ t, HasDerivAt x (deriv x t) t) ∧ (∀ t, HasDerivAt (deriv x) (-F t * x t) t) := by
  refine ⟨?_, fun h ↦ ⟨deriv x, h.1, h.2⟩⟩
  rintro ⟨v, hx, hv⟩
  obtain rfl : v = deriv x := funext fun t ↦ (hx t).deriv.symm
  exact ⟨hx, hv⟩

/-- Equivalence between `x'' + F(t) x = 0` and `(x, v)' = Matrix.hillCompanionMatrix F t *ᵥ (x,
v)`.
-/
theorem isHillEquationSol_iff_companion (F : ℝ → ℝ) (x v : ℝ → ℝ) :
    ((∀ t, HasDerivAt x (v t) t) ∧ (∀ t, HasDerivAt v (-F t * x t) t)) ↔
      ∀ t, HasDerivAt (fun s ↦ ![x s, v s])
        (Matrix.hillCompanionMatrix F t *ᵥ ![x t, v t]) t := by
  constructor
  · rintro ⟨hx, hv⟩ t
    rw [hasDerivAt_pi]; intro i; fin_cases i
    · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.hillCompanionMatrix_apply] using
        hx t
    · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.hillCompanionMatrix_apply] using
        hv t
  · intro h
    refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩ <;>
      [have hi := (hasDerivAt_pi.mp (h t)) 0; have hi := (hasDerivAt_pi.mp (h t)) 1] <;>
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.hillCompanionMatrix_apply] using hi

/-- Every solution pair `(x, v)` of Hill's equation with continuous `F` is propagated from `t = 0`
by `TauCeti.dysonSeriesLeft (Matrix.hillCompanionMatrix F)`. -/
theorem stateVec_eq_dysonSeriesLeft_mulVec {F : ℝ → ℝ} (hF : Continuous F) {x v : ℝ → ℝ}
    (hx : ∀ t, HasDerivAt x (v t) t) (hv : ∀ t, HasDerivAt v (-F t * x t) t) (t : ℝ) :
    ![x t, v t] = TauCeti.dysonSeriesLeft (Matrix.hillCompanionMatrix F) t *ᵥ ![x 0, v 0] :=
  TauCeti.eq_dysonSeriesLeft_mulVec (Matrix.continuous_hillCompanionMatrix hF)
    ((isHillEquationSol_iff_companion F x v).mp ⟨hx, hv⟩) t

/-- Constancy of the scalar Wronskian for any two solutions of Hill's equation. -/
theorem hillWronskian_eq {F x₁ v₁ x₂ v₂ : ℝ → ℝ}
    (hx₁ : ∀ t, HasDerivAt x₁ (v₁ t) t) (hv₁ : ∀ t, HasDerivAt v₁ (-F t * x₁ t) t)
    (hx₂ : ∀ t, HasDerivAt x₂ (v₂ t) t) (hv₂ : ∀ t, HasDerivAt v₂ (-F t * x₂ t) t) (t a : ℝ) :
    TauCeti.scalarWronskian x₁ v₁ x₂ v₂ t = TauCeti.scalarWronskian x₁ v₁ x₂ v₂ a :=
  TauCeti.scalarWronskian_eq_of_hasDerivAt hx₂ hv₂ hx₁ hv₁ t a

end HillEquation

/-! ### Fundamental Matrix and Monodromy Matrix of Hill's Equation -/

section MonodromyMatrix

/-- The `2 × 2` fundamental solution matrix with columns `(x₁ t, v₁ t)` and `(x₂ t, v₂ t)`. -/
@[nolint defsWithUnderscore]
def hillFundamentalMatrix (x₁ x₂ v₁ v₂ : ℝ → ℝ) (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if j = 0 then (if i = 0 then x₁ t else v₁ t) else (if i = 0 then x₂ t else v₂ t)

/-- Unfolded `Matrix.of` formula for `hillFundamentalMatrix`. -/
theorem hillFundamentalMatrix_def (x₁ x₂ v₁ v₂ : ℝ → ℝ) (t : ℝ) :
    hillFundamentalMatrix x₁ x₂ v₁ v₂ t = Matrix.of fun i j ↦
      if j = 0 then (if i = 0 then x₁ t else v₁ t) else (if i = 0 then x₂ t else v₂ t) := by rfl

/-- Entrywise evaluation of `hillFundamentalMatrix`. -/
@[simp, grind =]
theorem hillFundamentalMatrix_apply (x₁ x₂ v₁ v₂ : ℝ → ℝ) (t : ℝ) (i j : Fin 2) :
    hillFundamentalMatrix x₁ x₂ v₁ v₂ t i j =
      if j = 0 then (if i = 0 then x₁ t else v₁ t) else (if i = 0 then x₂ t else v₂ t) := by rfl

/-- The determinant of `hillFundamentalMatrix` is the scalar Wronskian of the two pairs. -/
@[simp]
theorem det_hillFundamentalMatrix (x₁ x₂ v₁ v₂ : ℝ → ℝ) (t : ℝ) :
    (hillFundamentalMatrix x₁ x₂ v₁ v₂ t).det = TauCeti.scalarWronskian x₁ v₁ x₂ v₂ t := by
  rw [Matrix.det_fin_two]; simp [TauCeti.scalarWronskian_apply]; ring

/-- Differentiating `hillFundamentalMatrix` along two solutions of Hill's equation gives
`Matrix.hillCompanionMatrix F t * hillFundamentalMatrix x₁ x₂ v₁ v₂ t`. -/
theorem hasDerivAt_hillFundamentalMatrix {F x₁ v₁ x₂ v₂ : ℝ → ℝ}
    (hx₁ : ∀ t, HasDerivAt x₁ (v₁ t) t) (hv₁ : ∀ t, HasDerivAt v₁ (-F t * x₁ t) t)
    (hx₂ : ∀ t, HasDerivAt x₂ (v₂ t) t) (hv₂ : ∀ t, HasDerivAt v₂ (-F t * x₂ t) t) (t : ℝ) :
    HasDerivAt (hillFundamentalMatrix x₁ x₂ v₁ v₂)
      (Matrix.hillCompanionMatrix F t * hillFundamentalMatrix x₁ x₂ v₁ v₂ t) t := by
  refine hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun j ↦ ?_
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.hillCompanionMatrix_apply,
      hillFundamentalMatrix_apply, Fin.zero_eta, Fin.mk_one, ↓reduceIte, one_ne_zero,
      zero_mul, one_mul, zero_add, add_zero]
  exacts [hx₁ t, hx₂ t, hv₁ t, hv₂ t]

/-- Fundamental matrix propagation by `TauCeti.dysonSeriesLeft`. -/
theorem hillFundamentalMatrix_eq_dysonSeriesLeft_mul {F : ℝ → ℝ} (hF : Continuous F)
    {x₁ v₁ x₂ v₂ : ℝ → ℝ} (hx₁ : ∀ t, HasDerivAt x₁ (v₁ t) t)
    (hv₁ : ∀ t, HasDerivAt v₁ (-F t * x₁ t) t) (hx₂ : ∀ t, HasDerivAt x₂ (v₂ t) t)
    (hv₂ : ∀ t, HasDerivAt v₂ (-F t * x₂ t) t) (t : ℝ) :
    hillFundamentalMatrix x₁ x₂ v₁ v₂ t =
      TauCeti.dysonSeriesLeft (Matrix.hillCompanionMatrix F) t *
        hillFundamentalMatrix x₁ x₂ v₁ v₂ 0 :=
  TauCeti.eq_dysonSeriesLeft_mul (Matrix.continuous_hillCompanionMatrix hF)
    (hasDerivAt_hillFundamentalMatrix hx₁ hv₁ hx₂ hv₂) t

/-- Two solutions of Hill's equation with continuous `F` are `ℝ`-linearly independent if and only
if their scalar Wronskian at `t = 0` is nonzero. -/
theorem linearIndependent_hill_iff_scalarWronskian_ne_zero {F : ℝ → ℝ} (hF : Continuous F)
    {x₁ v₁ x₂ v₂ : ℝ → ℝ} (hx₁ : ∀ t, HasDerivAt x₁ (v₁ t) t)
    (hv₁ : ∀ t, HasDerivAt v₁ (-F t * x₁ t) t) (hx₂ : ∀ t, HasDerivAt x₂ (v₂ t) t)
    (hv₂ : ∀ t, HasDerivAt v₂ (-F t * x₂ t) t) :
    LinearIndependent ℝ ![x₁, x₂] ↔ TauCeti.scalarWronskian x₁ v₁ x₂ v₂ 0 ≠ 0 := by
  constructor
  · intro hli hW0
    have hdet0 : (hillFundamentalMatrix x₁ x₂ v₁ v₂ 0).det = 0 := by rwa [det_hillFundamentalMatrix]
    obtain ⟨c, hc_ne, hc0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet0
    have h0' : c 0 * x₁ 0 + c 1 * x₂ 0 = 0 := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_comm] using congrFun hc0 0
    have h1' : c 0 * v₁ 0 + c 1 * v₂ 0 = 0 := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_comm] using congrFun hc0 1
    let y : ℝ → ℝ := fun t ↦ c 0 * x₁ t + c 1 * x₂ t
    let vy : ℝ → ℝ := fun t ↦ c 0 * v₁ t + c 1 * v₂ t
    have hy_d (t : ℝ) : HasDerivAt y (vy t) t :=
      ((hx₁ t).const_mul (c 0)).fun_add ((hx₂ t).const_mul (c 1))
    have hvy_d (t : ℝ) : HasDerivAt vy (-F t * y t) t := by
      refine (((hv₁ t).const_mul (c 0)).fun_add ((hv₂ t).const_mul (c 1))).congr_deriv ?_
      dsimp only [y]; ring
    have hy_eq (t : ℝ) : ![y t, vy t] = ![0, 0] := by
      have hprop := stateVec_eq_dysonSeriesLeft_mulVec hF hy_d hvy_d t
      have h0 : ![y 0, vy 0] = 0 := by ext i; fin_cases i <;> simp [y, vy, h0', h1']
      rw [h0, Matrix.mulVec_zero] at hprop; simpa using hprop
    have hsum : ∑ i : Fin 2, c i • ![x₁, x₂] i = 0 := by
      ext t; simpa [Fin.sum_univ_two, y] using congrFun (hy_eq t) 0
    exact hc_ne (funext (Fintype.linearIndependent_iff.mp hli c hsum))
  · intro hW0; rw [Fintype.linearIndependent_iff]; intro c hsum
    have hxsum : ∀ t, c 0 * x₁ t + c 1 * x₂ t = 0 := fun t ↦ by
      simpa [Fin.sum_univ_two] using congrFun hsum t
    have hc0 : c 0 * x₁ 0 + c 1 * x₂ 0 = 0 := hxsum 0
    have hd := ((hx₁ 0).const_mul (c 0)).fun_add ((hx₂ 0).const_mul (c 1))
    have hc1 : c 0 * v₁ 0 + c 1 * v₂ 0 = 0 := hd.unique
      ((hasDerivAt_const 0 (0 : ℝ)).congr_of_eventuallyEq (Filter.Eventually.of_forall hxsum))
    have hW : x₁ 0 * v₂ 0 - v₁ 0 * x₂ 0 ≠ 0 := by
      simpa [TauCeti.scalarWronskian_apply] using hW0
    have h0 : c 0 * (x₁ 0 * v₂ 0 - v₁ 0 * x₂ 0) = 0 := by
      linear_combination v₂ 0 * hc0 - x₂ 0 * hc1
    have h1 : c 1 * (x₁ 0 * v₂ 0 - v₁ 0 * x₂ 0) = 0 := by
      linear_combination -v₁ 0 * hc0 + x₁ 0 * hc1
    intro i; fin_cases i
    · exact (mul_eq_zero.mp h0).resolve_right hW
    · exact (mul_eq_zero.mp h1).resolve_right hW

/-- The `2 × 2` **monodromy matrix** of `(x₁, v₁), (x₂, v₂)` over period `T`, acting on
column vectors `![x₁ t, x₂ t]`. -/
@[nolint defsWithUnderscore]
noncomputable def hillMonodromyMatrix (F : ℝ → ℝ) (T : ℝ) (x₁ x₂ v₁ v₂ : ℝ → ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  ((hillFundamentalMatrix x₁ x₂ v₁ v₂ 0)⁻¹ *
    TauCeti.dysonSeriesLeft (Matrix.hillCompanionMatrix F) T *
    hillFundamentalMatrix x₁ x₂ v₁ v₂ 0)ᵀ

/-- Unfolded conjugacy formula for `hillMonodromyMatrix`. -/
theorem hillMonodromyMatrix_def (F : ℝ → ℝ) (T : ℝ) (x₁ x₂ v₁ v₂ : ℝ → ℝ) :
    hillMonodromyMatrix F T x₁ x₂ v₁ v₂ =
      ((hillFundamentalMatrix x₁ x₂ v₁ v₂ 0)⁻¹ *
        TauCeti.dysonSeriesLeft (Matrix.hillCompanionMatrix F) T *
        hillFundamentalMatrix x₁ x₂ v₁ v₂ 0)ᵀ := by rfl

private theorem hillMonodromyMatrix_mulVec {F : ℝ → ℝ} (hF : Continuous F) {T : ℝ}
    (hper : Function.Periodic F T) {x₁ v₁ x₂ v₂ : ℝ → ℝ}
    (hx₁ : ∀ t, HasDerivAt x₁ (v₁ t) t) (hv₁ : ∀ t, HasDerivAt v₁ (-F t * x₁ t) t)
    (hx₂ : ∀ t, HasDerivAt x₂ (v₂ t) t) (hv₂ : ∀ t, HasDerivAt v₂ (-F t * x₂ t) t)
    (hW : TauCeti.scalarWronskian x₁ v₁ x₂ v₂ 0 ≠ 0) (t : ℝ) :
    ![x₁ (t + T), x₂ (t + T)] = hillMonodromyMatrix F T x₁ x₂ v₁ v₂ *ᵥ ![x₁ t, x₂ t] := by
  have hdet0 : (hillFundamentalMatrix x₁ x₂ v₁ v₂ 0).det ≠ 0 := by
    simpa [det_hillFundamentalMatrix] using hW
  have hmul_inv := Matrix.mul_nonsing_inv (hillFundamentalMatrix x₁ x₂ v₁ v₂ 0)
    (isUnit_iff_ne_zero.2 hdet0)
  have h1 := hillFundamentalMatrix_eq_dysonSeriesLeft_mul hF hx₁ hv₁ hx₂ hv₂ (t + T)
  have h2 := hillFundamentalMatrix_eq_dysonSeriesLeft_mul hF hx₁ hv₁ hx₂ hv₂ t
  have hshift : hillFundamentalMatrix x₁ x₂ v₁ v₂ (t + T) =
      hillFundamentalMatrix x₁ x₂ v₁ v₂ t * (hillMonodromyMatrix F T x₁ x₂ v₁ v₂)ᵀ := by
    rw [h1, TauCeti.dysonSeriesLeft_add_of_periodic (Matrix.continuous_hillCompanionMatrix hF)
      (Matrix.periodic_hillCompanionMatrix hper) t]
    calc (TauCeti.dysonSeriesLeft (Matrix.hillCompanionMatrix F) t *
            TauCeti.dysonSeriesLeft (Matrix.hillCompanionMatrix F) T) *
            hillFundamentalMatrix x₁ x₂ v₁ v₂ 0
        = TauCeti.dysonSeriesLeft (Matrix.hillCompanionMatrix F) t *
            (hillFundamentalMatrix x₁ x₂ v₁ v₂ 0 * (hillFundamentalMatrix x₁ x₂ v₁ v₂ 0)⁻¹) *
            TauCeti.dysonSeriesLeft (Matrix.hillCompanionMatrix F) T *
            hillFundamentalMatrix x₁ x₂ v₁ v₂ 0 := by rw [hmul_inv, Matrix.mul_one]
      _ = (TauCeti.dysonSeriesLeft (Matrix.hillCompanionMatrix F) t *
              hillFundamentalMatrix x₁ x₂ v₁ v₂ 0) *
            ((hillFundamentalMatrix x₁ x₂ v₁ v₂ 0)⁻¹ *
              TauCeti.dysonSeriesLeft (Matrix.hillCompanionMatrix F) T *
              hillFundamentalMatrix x₁ x₂ v₁ v₂ 0) := by simp only [Matrix.mul_assoc]
      _ = hillFundamentalMatrix x₁ x₂ v₁ v₂ t * (hillMonodromyMatrix F T x₁ x₂ v₁ v₂)ᵀ := by
            rw [← h2, hillMonodromyMatrix_def, Matrix.transpose_transpose]
  ext j
  have hrow := congrFun (congrFun hshift 0) j
  fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      hillFundamentalMatrix_apply, Matrix.transpose_apply] at hrow ⊢ <;>
    linarith

/-- **Existence and uniqueness of the monodromy matrix** for any pair of solutions with nonzero
Wronskian over a continuous `T`-periodic coefficient `F`. -/
theorem existsUnique_monodromyMatrix {F : ℝ → ℝ} (hF : Continuous F) {T : ℝ}
    (hper : Function.Periodic F T) {x₁ v₁ x₂ v₂ : ℝ → ℝ}
    (hx₁ : ∀ t, HasDerivAt x₁ (v₁ t) t) (hv₁ : ∀ t, HasDerivAt v₁ (-F t * x₁ t) t)
    (hx₂ : ∀ t, HasDerivAt x₂ (v₂ t) t) (hv₂ : ∀ t, HasDerivAt v₂ (-F t * x₂ t) t)
    (hW : TauCeti.scalarWronskian x₁ v₁ x₂ v₂ 0 ≠ 0) :
    ∃! M : Matrix (Fin 2) (Fin 2) ℝ, ∀ t, ![x₁ (t + T), x₂ (t + T)] = M *ᵥ ![x₁ t, x₂ t] := by
  set M := hillMonodromyMatrix F T x₁ x₂ v₁ v₂
  refine ⟨M, hillMonodromyMatrix_mulVec hF hper hx₁ hv₁ hx₂ hv₂ hW, fun N hN ↦ ?_⟩
  have hli := (linearIndependent_hill_iff_scalarWronskian_ne_zero hF hx₁ hv₁ hx₂ hv₂).2 hW
  rw [Fintype.linearIndependent_iff] at hli
  ext i j
  have hlin : ∑ k : Fin 2, (N - M) i k • ![x₁, x₂] k = 0 := by
    ext t
    have heq := (congrFun (hN t) i).symm.trans
      (congrFun (hillMonodromyMatrix_mulVec hF hper hx₁ hv₁ hx₂ hv₂ hW t) i)
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one] at heq
    simp only [Finset.sum_apply, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.sub_apply, Pi.zero_apply]
    linarith
  exact sub_eq_zero.1 (hli (fun k ↦ (N - M) i k) hlin j)

/-- The unique monodromy matrix equals `hillMonodromyMatrix`. -/
theorem eq_hillMonodromyMatrix {F : ℝ → ℝ} (hF : Continuous F) {T : ℝ}
    (hper : Function.Periodic F T) {x₁ v₁ x₂ v₂ : ℝ → ℝ}
    (hx₁ : ∀ t, HasDerivAt x₁ (v₁ t) t) (hv₁ : ∀ t, HasDerivAt v₁ (-F t * x₁ t) t)
    (hx₂ : ∀ t, HasDerivAt x₂ (v₂ t) t) (hv₂ : ∀ t, HasDerivAt v₂ (-F t * x₂ t) t)
    (hW : TauCeti.scalarWronskian x₁ v₁ x₂ v₂ 0 ≠ 0) {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hM : ∀ t, ![x₁ (t + T), x₂ (t + T)] = M *ᵥ ![x₁ t, x₂ t]) :
    M = hillMonodromyMatrix F T x₁ x₂ v₁ v₂ := by
  obtain ⟨M₀, _, huniq⟩ := existsUnique_monodromyMatrix hF hper hx₁ hv₁ hx₂ hv₂ hW
  exact (huniq M hM).trans
    (huniq _ (hillMonodromyMatrix_mulVec hF hper hx₁ hv₁ hx₂ hv₂ hW)).symm

/-- Conjugacy relation between `hillMonodromyMatrix` and the transpose of the canonical propagator
`TauCeti.dysonSeriesLeft (Matrix.hillCompanionMatrix F) T`. -/
theorem hillMonodromyMatrix_conj (F : ℝ → ℝ) (T : ℝ) (x₁ x₂ v₁ v₂ : ℝ → ℝ) :
    hillMonodromyMatrix F T x₁ x₂ v₁ v₂ =
      (hillFundamentalMatrix x₁ x₂ v₁ v₂ 0)ᵀ *
        (TauCeti.dysonSeriesLeft (Matrix.hillCompanionMatrix F) T)ᵀ *
        ((hillFundamentalMatrix x₁ x₂ v₁ v₂ 0)ᵀ)⁻¹ := by
  rw [hillMonodromyMatrix_def, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_nonsing_inv, Matrix.mul_assoc]

/-- The determinant of the monodromy matrix of any linearly independent pair of solutions of Hill's
equation is `1`. -/
theorem det_hillMonodromyMatrix {F : ℝ → ℝ} (hF : Continuous F) (T : ℝ) {x₁ x₂ v₁ v₂ : ℝ → ℝ}
    (hW : TauCeti.scalarWronskian x₁ v₁ x₂ v₂ 0 ≠ 0) :
    (hillMonodromyMatrix F T x₁ x₂ v₁ v₂).det = 1 := by
  have hdet0 : (hillFundamentalMatrix x₁ x₂ v₁ v₂ 0).det ≠ 0 := by rwa [det_hillFundamentalMatrix]
  have hdyson := TauCeti.det_dysonSeriesLeft_eq_one_of_integral_trace_eq_zero
    (Matrix.continuous_hillCompanionMatrix hF) (T := T) (by simp)
  rw [hillMonodromyMatrix_def, Matrix.det_transpose, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_nonsing_inv, hdyson, mul_one, Ring.inverse_eq_inv, inv_mul_cancel₀ hdet0]

/-- Characteristic polynomial, determinant, trace (`TauCeti.hillDiscriminant`), and complex
spectrum
of `hillMonodromyMatrix` are independent of the chosen linearly independent pair of solutions, and
any two such monodromy matrices are conjugate. -/
theorem hillMonodromyMatrix_invariants {F : ℝ → ℝ} (hF : Continuous F) (T : ℝ)
    {x₁ x₂ v₁ v₂ y₁ y₂ w₁ w₂ : ℝ → ℝ}
    (hxW : TauCeti.scalarWronskian x₁ v₁ x₂ v₂ 0 ≠ 0)
    (hyW : TauCeti.scalarWronskian y₁ w₁ y₂ w₂ 0 ≠ 0) :
    let M₁ := hillMonodromyMatrix F T x₁ x₂ v₁ v₂
    let M₂ := hillMonodromyMatrix F T y₁ y₂ w₁ w₂
    let M₀ := TauCeti.dysonSeriesLeft (Matrix.hillCompanionMatrix F) T
    (∃ P : Matrix (Fin 2) (Fin 2) ℝ, IsUnit P ∧ M₂ = P * M₁ * P⁻¹) ∧
      M₁.charpoly = M₀.charpoly ∧ M₁.charpoly = M₂.charpoly ∧
      M₁.det = 1 ∧ M₂.det = 1 ∧
      M₁.trace = TauCeti.hillDiscriminant (Matrix.hillCompanionMatrix F) T ∧
      M₁.trace = M₂.trace ∧
      spectrum ℂ (M₁.map Complex.ofReal) = spectrum ℂ (M₀.map Complex.ofReal) ∧
      spectrum ℂ (M₁.map Complex.ofReal) = spectrum ℂ (M₂.map Complex.ofReal) := by
  intro M₁ M₂ M₀
  set Q₁ := (hillFundamentalMatrix x₁ x₂ v₁ v₂ 0)ᵀ
  set Q₂ := (hillFundamentalMatrix y₁ y₂ w₁ w₂ 0)ᵀ
  have hQ₁_det : IsUnit Q₁.det := by
    simpa [Q₁, Matrix.det_transpose, det_hillFundamentalMatrix] using hxW.isUnit
  have hQ₂_det : IsUnit Q₂.det := by
    simpa [Q₂, Matrix.det_transpose, det_hillFundamentalMatrix] using hyW.isUnit
  have hQ₁_inv := Matrix.nonsing_inv_mul Q₁ hQ₁_det
  have hQ₂_inv := Matrix.nonsing_inv_mul Q₂ hQ₂_det
  have hM₁ := hillMonodromyMatrix_conj F T x₁ x₂ v₁ v₂
  have hM₂ := hillMonodromyMatrix_conj F T y₁ y₂ w₁ w₂
  have hconj : M₂ = (Q₂ * Q₁⁻¹) * M₁ * (Q₂ * Q₁⁻¹)⁻¹ := by
    dsimp only [M₁, M₂]
    rw [Matrix.mul_inv_rev, Matrix.nonsing_inv_nonsing_inv _ hQ₁_det, hM₁, hM₂]
    calc Q₂ * M₀ᵀ * Q₂⁻¹
        = Q₂ * (Q₁⁻¹ * Q₁) * M₀ᵀ * (Q₁⁻¹ * Q₁) * Q₂⁻¹ := by
            rw [hQ₁_inv, Matrix.mul_one, Matrix.mul_one]
      _ = (Q₂ * Q₁⁻¹) * (Q₁ * M₀ᵀ * Q₁⁻¹) * (Q₁ * Q₂⁻¹) := by simp only [Matrix.mul_assoc]
  have hcp₁ : M₁.charpoly = M₀.charpoly := by
    dsimp only [M₁]
    rw [hM₁, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hQ₁_inv, Matrix.one_mul,
      Matrix.charpoly_transpose]
  have hcp₂ : M₂.charpoly = M₀.charpoly := by
    dsimp only [M₂]
    rw [hM₂, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hQ₂_inv, Matrix.one_mul,
      Matrix.charpoly_transpose]
  have htr₁ : M₁.trace = TauCeti.hillDiscriminant (Matrix.hillCompanionMatrix F) T := by
    dsimp only [M₁]
    rw [hM₁, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hQ₁_inv, Matrix.one_mul,
      Matrix.trace_transpose, TauCeti.hillDiscriminant_def]
  have htr₂ : M₂.trace = TauCeti.hillDiscriminant (Matrix.hillCompanionMatrix F) T := by
    dsimp only [M₂]
    rw [hM₂, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hQ₂_inv, Matrix.one_mul,
      Matrix.trace_transpose, TauCeti.hillDiscriminant_def]
  have hspec (N : Matrix (Fin 2) (Fin 2) ℝ) (hcp : N.charpoly = M₀.charpoly) :
      spectrum ℂ (N.map Complex.ofReal) = spectrum ℂ (M₀.map Complex.ofReal) := by
    ext lam
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.mem_spectrum_iff_isRoot_charpoly,
      show N.map Complex.ofReal = N.map Complex.ofRealHom from rfl,
      show M₀.map Complex.ofReal = M₀.map Complex.ofRealHom from rfl,
      Matrix.charpoly_map, Matrix.charpoly_map, hcp]
  exact ⟨⟨Q₂ * Q₁⁻¹, ((Matrix.isUnit_iff_isUnit_det Q₂).2 hQ₂_det).mul
      (Matrix.isUnit_nonsing_inv_iff.2 ((Matrix.isUnit_iff_isUnit_det Q₁).2 hQ₁_det)), hconj⟩,
    hcp₁, hcp₁.trans hcp₂.symm, det_hillMonodromyMatrix hF T hxW,
    det_hillMonodromyMatrix hF T hyW, htr₁, htr₁.trans htr₂.symm, hspec M₁ hcp₁,
    (hspec M₁ hcp₁).trans (hspec M₂ hcp₂).symm⟩

end MonodromyMatrix

/-! ### Complex Hill Equations, Floquet Multipliers, and Floquet Exponents -/

section FloquetMultipliers

/-- A complex function `y : ℝ → ℂ` solves `y'' + q(t) y = 0` when there exists `v : ℝ → ℂ` with
`y' = v` and `v' = -q y` on `ℝ`. -/
@[expose, nolint defsWithUnderscore]
def IsComplexHillSol (q : ℝ → ℂ) (y : ℝ → ℂ) : Prop :=
  ∃ v : ℝ → ℂ, (∀ t, HasDerivAt y (v t) t) ∧ (∀ t, HasDerivAt v (-q t * y t) t)

/-- Unfolded existential definition of `IsComplexHillSol`. -/
theorem isComplexHillSol_def (q : ℝ → ℂ) (y : ℝ → ℂ) :
    IsComplexHillSol q y =
      ∃ v : ℝ → ℂ, (∀ t, HasDerivAt y (v t) t) ∧ (∀ t, HasDerivAt v (-q t * y t) t) := by rfl

/-- Characterization of `IsComplexHillSol` in terms of `deriv y`. -/
theorem isComplexHillSol_iff (q : ℝ → ℂ) (y : ℝ → ℂ) :
    IsComplexHillSol q y ↔
      (∀ t, HasDerivAt y (deriv y t) t) ∧ (∀ t, HasDerivAt (deriv y) (-q t * y t) t) := by
  refine ⟨?_, fun h ↦ ⟨deriv y, h.1, h.2⟩⟩
  rintro ⟨v, hy, hv⟩; obtain rfl : v = deriv y := funext fun t ↦ (hy t).deriv.symm; exact ⟨hy, hv⟩

/-- The `2 × 2` complex Hill companion matrix associated with `y'' + q(t) y = 0`. -/
@[nolint defsWithUnderscore]
def complexHillCompanion (q : ℝ → ℂ) (t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then 0 else 1) else (if j = 0 then -q t else 0)

/-- Entrywise evaluation of `complexHillCompanion`. -/
@[simp, grind =]
theorem complexHillCompanion_apply (q : ℝ → ℂ) (t : ℝ) (i j : Fin 2) :
    complexHillCompanion q t i j =
      if i = 0 then (if j = 0 then 0 else 1) else (if j = 0 then -q t else 0) := by rfl

/-- Continuity of `q` implies continuity of `complexHillCompanion q`. -/
theorem continuous_complexHillCompanion {q : ℝ → ℂ} (hq : Continuous q) :
    Continuous (complexHillCompanion q) := by
  refine continuous_matrix fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> first | simpa using continuous_const | simpa using hq.neg

/-- Periodicity of `q` implies periodicity of `complexHillCompanion q`. -/
theorem periodic_complexHillCompanion {q : ℝ → ℂ} {T : ℝ} (hq : Function.Periodic q T) :
    Function.Periodic (complexHillCompanion q) T := fun t ↦ by
  ext i j; fin_cases i <;> fin_cases j <;> simp [hq t]

/-- Mapping the real Hill companion matrix to `ℂ` yields `complexHillCompanion`. -/
@[simp]
theorem map_hillCompanionMatrix (F : ℝ → ℝ) (t : ℝ) :
    (Matrix.hillCompanionMatrix F t).map Complex.ofReal =
      complexHillCompanion (fun s ↦ (F s : ℂ)) t := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Spectrum membership for a `2 × 2` complex matrix is equivalent to having a nonzero eigenvector.
-/
theorem mem_spectrum_complex_iff_exists_mulVec (A : Matrix (Fin 2) (Fin 2) ℂ) (μ : ℂ) :
    μ ∈ spectrum ℂ A ↔ ∃ v : Fin 2 → ℂ, v ≠ 0 ∧ A *ᵥ v = μ • v := by
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot, Matrix.eval_charpoly,
    Matrix.scalar_apply]
  have hdiag : (Matrix.diagonal fun _ : Fin 2 ↦ μ) - A =
      -(A - μ • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [hdiag, Matrix.det_neg, Fintype.card_fin]
  simp only [neg_one_sq, one_mul, ← Matrix.exists_mulVec_eq_zero_iff]
  refine exists_congr fun v ↦ and_congr_right fun _ ↦ ?_
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero]

/-- Any complex eigenvalue of a unimodular matrix is nonzero. -/
theorem eigenvalue_ne_zero_of_det_eq_one {M : Matrix (Fin 2) (Fin 2) ℝ} (hdet : M.det = 1)
    {lam : ℂ} (hlam : lam ∈ spectrum ℂ (M.map Complex.ofReal)) : lam ≠ 0 := by
  rintro rfl
  obtain ⟨v, hv, hv0⟩ := (mem_spectrum_complex_iff_exists_mulVec _ 0).1 hlam
  rw [zero_smul] at hv0
  have hdetC : (M.map Complex.ofReal).det = 1 := by
    rw [Matrix.det_fin_two]
    simp only [Matrix.det_fin_two] at hdet
    simp only [Matrix.map_apply]
    exact_mod_cast hdet
  have hzero : (M.map Complex.ofReal).det = 0 := Matrix.exists_mulVec_eq_zero_iff.1 ⟨v, hv, hv0⟩
  rw [hdetC] at hzero; exact one_ne_zero hzero

private theorem hasDerivAt_cexp_const_mul (α : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Complex.exp (α * (s : ℂ))) (α * Complex.exp (α * (t : ℂ))) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ α * (s : ℂ)) α t := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul α
  exact ((Complex.hasDerivAt_exp (α * (t : ℂ))).scomp t hlin).congr_deriv (by simp [smul_eq_mul])

private theorem floquet_factor_of_twist {x vx : ℝ → ℂ} (hx : ∀ t, HasDerivAt x (vx t) t)
    (hx_ne : x ≠ 0) {T : ℝ} (hT : T ≠ 0) {lam : ℂ} (hlam_ne : lam ≠ 0)
    (hx_twist : ∀ t, x (t + T) = lam * x t) :
    ∃ (μ : ℂ) (u : ℝ → ℂ),
      Complex.exp (-Complex.I * μ * (T : ℂ)) = lam ∧ Function.Periodic u T ∧
      Continuous u ∧ Differentiable ℝ u ∧ u ≠ 0 ∧
      ∀ t, x t = Complex.exp (-Complex.I * μ * (t : ℂ)) * u t := by
  let μ : ℂ := Complex.I * Complex.log lam / (T : ℂ)
  have hT_c : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hT
  have hμ_exp : Complex.exp (-Complex.I * μ * (T : ℂ)) = lam := by
    have harg : -Complex.I * μ * (T : ℂ) = Complex.log lam := by
      dsimp only [μ]; field_simp [hT_c]; rw [Complex.I_sq]; ring
    rw [harg, Complex.exp_log hlam_ne]
  let u : ℝ → ℂ := fun t ↦ Complex.exp (Complex.I * μ * (t : ℂ)) * x t
  have hu_per : Function.Periodic u T := fun t ↦ by
    dsimp only [u]; rw [Complex.ofReal_add, mul_add (Complex.I * μ), Complex.exp_add, hx_twist t]
    have hcancel : Complex.exp (Complex.I * μ * (T : ℂ)) * lam = 1 := by
      rw [← hμ_exp, ← Complex.exp_add]; simp
    calc (Complex.exp (Complex.I * μ * (t : ℂ)) * Complex.exp (Complex.I * μ * (T : ℂ))) *
            (lam * x t)
        = Complex.exp (Complex.I * μ * (t : ℂ)) *
            (Complex.exp (Complex.I * μ * (T : ℂ)) * lam) * x t := by ring
      _ = Complex.exp (Complex.I * μ * (t : ℂ)) * x t := by rw [hcancel, mul_one]
  have hu_diff : Differentiable ℝ u := fun t ↦
    ((hasDerivAt_cexp_const_mul (Complex.I * μ) t).fun_mul (hx t)).differentiableAt
  have hu_ne : u ≠ 0 := fun h0 ↦ hx_ne (funext fun t ↦
    (mul_eq_zero.mp (congrFun h0 t)).resolve_left (Complex.exp_ne_zero _))
  exact ⟨μ, u, hμ_exp, hu_per, hu_diff.continuous, hu_diff, hu_ne, fun t ↦ by
    dsimp only [u]; rw [← mul_assoc, ← Complex.exp_add]; simp⟩

/-- **Floquet multiplier and exponent decomposition for Hill's equation.** For any complex
eigenvalue `lam` of the monodromy matrix `M` of `(x₁, x₂)` with `T ≠ 0`, there is a nonzero
complex linear combination `x_lam = c₁ x₁ + c₂ x₂` solving the complexified Hill equation with
`x_lam (t + T) = lam * x_lam t`, together with `μ : ℂ` (`exp (-I * μ * T) = lam`) and a nonzero
`C¹` `T`-periodic function `u` such that `x_lam t = exp (-I * μ * t) * u t`. -/
theorem exists_floquet_solution_of_eigenvalue {F : ℝ → ℝ} (hF : Continuous F) {T : ℝ}
    (hT : T ≠ 0) (hper : Function.Periodic F T) {x₁ v₁ x₂ v₂ : ℝ → ℝ}
    (hx₁ : ∀ t, HasDerivAt x₁ (v₁ t) t) (hv₁ : ∀ t, HasDerivAt v₁ (-F t * x₁ t) t)
    (hx₂ : ∀ t, HasDerivAt x₂ (v₂ t) t) (hv₂ : ∀ t, HasDerivAt v₂ (-F t * x₂ t) t)
    (hW : TauCeti.scalarWronskian x₁ v₁ x₂ v₂ 0 ≠ 0) {lam : ℂ}
    (hlam : lam ∈ spectrum ℂ ((hillMonodromyMatrix F T x₁ x₂ v₁ v₂).map Complex.ofReal)) :
    lam ≠ 0 ∧
      ∃ (c₁ c₂ : ℂ) (μ : ℂ) (u : ℝ → ℂ),
        (c₁ ≠ 0 ∨ c₂ ≠ 0) ∧ Complex.exp (-Complex.I * μ * (T : ℂ)) = lam ∧
        (let x_lam : ℝ → ℂ := fun t ↦ c₁ * (x₁ t : ℂ) + c₂ * (x₂ t : ℂ)
         x_lam ≠ 0 ∧ IsComplexHillSol (fun s ↦ (F s : ℂ)) x_lam ∧
           (∀ t, x_lam (t + T) = lam * x_lam t) ∧ Function.Periodic u T ∧
           Differentiable ℝ u ∧ u ≠ 0 ∧
           ∀ t, x_lam t = Complex.exp (-Complex.I * μ * (t : ℂ)) * u t) := by
  set M := hillMonodromyMatrix F T x₁ x₂ v₁ v₂
  have hlam_ne := eigenvalue_ne_zero_of_det_eq_one (det_hillMonodromyMatrix hF T hW) hlam
  have hlam_tr : lam ∈ spectrum ℂ ((M.map Complex.ofReal)ᵀ) := by rwa [Matrix.spectrum_transpose]
  obtain ⟨c, hc_ne, hc_eig⟩ := (mem_spectrum_complex_iff_exists_mulVec _ lam).1 hlam_tr
  have hc_or : c 0 ≠ 0 ∨ c 1 ≠ 0 := by
    by_contra hboth; push Not at hboth; apply hc_ne; ext i; fin_cases i <;> simp [hboth]
  have hstep := hillMonodromyMatrix_mulVec hF hper hx₁ hv₁ hx₂ hv₂ hW
  let x_lam : ℝ → ℂ := fun t ↦ c 0 * (x₁ t : ℂ) + c 1 * (x₂ t : ℂ)
  let v_lam : ℝ → ℂ := fun t ↦ c 0 * (v₁ t : ℂ) + c 1 * (v₂ t : ℂ)
  have hx_ne : x_lam ≠ 0 := by
    intro h0
    have hli := (linearIndependent_hill_iff_scalarWronskian_ne_zero hF hx₁ hv₁ hx₂ hv₂).2 hW
    rw [Fintype.linearIndependent_iff] at hli
    have hre : ∑ i : Fin 2, (c i).re • ![x₁, x₂] i = 0 := by
      ext t; simpa [x_lam, Fin.sum_univ_two] using congrArg Complex.re (congrFun h0 t)
    have him : ∑ i : Fin 2, (c i).im • ![x₁, x₂] i = 0 := by
      ext t; simpa [x_lam, Fin.sum_univ_two] using congrArg Complex.im (congrFun h0 t)
    apply hc_ne; ext i
    exact Complex.ext (hli (fun i ↦ (c i).re) hre i) (hli (fun i ↦ (c i).im) him i)
  have hx_deriv (t : ℝ) : HasDerivAt x_lam (v_lam t) t :=
    ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hx₁ t)).const_mul (c 0)).fun_add
      ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hx₂ t)).const_mul (c 1))
  have hv_deriv (t : ℝ) : HasDerivAt v_lam (-(F t : ℂ) * x_lam t) t := by
    refine (((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hv₁ t)).const_mul (c 0)).fun_add
      ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hv₂ t)).const_mul (c 1))).congr_deriv ?_
    simp only [x_lam, Complex.ofRealCLM_apply, Complex.ofReal_mul, Complex.ofReal_neg]; ring
  have hx_twist (t : ℝ) : x_lam (t + T) = lam * x_lam t := by
    have h1 := congrArg Complex.ofReal (congrFun (hstep t) 0)
    have h2 := congrArg Complex.ofReal (congrFun (hstep t) 1)
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Complex.ofReal_add, Complex.ofReal_mul] at h1 h2
    have he0 := congrFun hc_eig 0; have he1 := congrFun hc_eig 1
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.transpose_apply,
      Matrix.map_apply, Pi.smul_apply, smul_eq_mul] at he0 he1
    dsimp only [x_lam]; rw [h1, h2]
    linear_combination (x₁ t : ℂ) * he0 + (x₂ t : ℂ) * he1
  obtain ⟨μ, u, hμ_exp, hu_per, _, hu_diff, hu_ne, hu_rec⟩ :=
    floquet_factor_of_twist hx_deriv hx_ne hT hlam_ne hx_twist
  exact ⟨hlam_ne, c 0, c 1, μ, u, hc_or, hμ_exp, hx_ne, ⟨v_lam, hx_deriv, hv_deriv⟩, hx_twist,
    hu_per, hu_diff, hu_ne, hu_rec⟩

/-- The complexified Dyson propagator equals the entrywise complexification of the real Dyson
propagator. -/
theorem dysonSeriesLeft_map_ofReal {A : ℝ → Matrix (Fin 2) (Fin 2) ℝ} (hA : Continuous A)
    (t : ℝ) :
    (TauCeti.dysonSeriesLeft A t).map Complex.ofReal =
      TauCeti.dysonSeriesLeft (fun s ↦ (A s).map Complex.ofReal) t := by
  let L : Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
    { toFun := fun M ↦ M.map Complex.ofReal
      map_add' := fun M N ↦ by ext i j; simp
      map_smul' := fun r M ↦ by ext i j; simp
      cont := continuous_matrix fun i j ↦
        Complex.continuous_ofReal.comp ((continuous_apply j).comp (continuous_apply i)) }
  have hY (s : ℝ) : HasDerivAt (fun τ ↦ (TauCeti.dysonSeriesLeft A τ).map Complex.ofReal)
      ((A s).map Complex.ofReal * (TauCeti.dysonSeriesLeft A s).map Complex.ofReal) s := by
    refine (L.hasFDerivAt.comp_hasDerivAt s
      (TauCeti.hasDerivAt_dysonSeriesLeft hA s)).congr_deriv ?_
    change ((A s * TauCeti.dysonSeriesLeft A s).map Complex.ofRealHom) =
      (A s).map Complex.ofRealHom * (TauCeti.dysonSeriesLeft A s).map Complex.ofRealHom
    exact Matrix.map_mul
  have hA_C : Continuous (fun s ↦ (A s).map Complex.ofReal) := L.continuous.comp hA
  have h0 : (TauCeti.dysonSeriesLeft A 0).map Complex.ofReal = 1 := by
    rw [TauCeti.dysonSeriesLeft_zero]; ext i j; fin_cases i <;> fin_cases j <;> simp
  simpa [h0] using TauCeti.eq_dysonSeriesLeft_mul hA_C hY t

/-- Bridge between `hillMonodromyMatrix` and the Layer 2/3 complex Floquet theorems
`TauCeti.exists_isFloquetRepresentation_of_continuous_periodic` and
`TauCeti.exists_ne_zero_hasDerivAt_mulVec_and_add_eq_smul_iff_complex`. -/
theorem hill_floquetRepresentation_connection {F : ℝ → ℝ} (hF : Continuous F) {T : ℝ}
    (hT : T ≠ 0) (hper : Function.Periodic F T) {x₁ x₂ v₁ v₂ : ℝ → ℝ}
    (hW : TauCeti.scalarWronskian x₁ v₁ x₂ v₂ 0 ≠ 0) (lam : ℂ) :
    let A_C : ℝ → Matrix (Fin 2) (Fin 2) ℂ :=
      fun s ↦ (Matrix.hillCompanionMatrix F s).map Complex.ofReal
    (∃ (P : ℝ → Matrix (Fin 2) (Fin 2) ℂ) (Q : Matrix (Fin 2) (Fin 2) ℂ),
      TauCeti.IsFloquetRepresentation A_C T P Q ∧ P 0 = 1 ∧
        ∀ t, HasDerivAt P (A_C t * P t - P t * Q) t) ∧
      (lam ∈ spectrum ℂ ((hillMonodromyMatrix F T x₁ x₂ v₁ v₂).map Complex.ofReal) ↔
        ∃ w : ℝ → Fin 2 → ℂ, w ≠ 0 ∧ (∀ t, HasDerivAt w (A_C t *ᵥ w t) t) ∧
          ∀ t, w (t + T) = lam • w t) := by
  intro A_C
  have hA_R := Matrix.continuous_hillCompanionMatrix hF
  have hA_C : Continuous A_C := by
    have heq : A_C = complexHillCompanion (fun s ↦ (F s : ℂ)) := by
      ext s i j; simp [A_C, map_hillCompanionMatrix]
    rw [heq]; exact continuous_complexHillCompanion (Complex.continuous_ofReal.comp hF)
  have hper_C : Function.Periodic A_C T := fun s ↦ by
    ext i j; simp [A_C, hper s]
  refine ⟨TauCeti.exists_isFloquetRepresentation_of_continuous_periodic hA_C hT hper_C, ?_⟩
  have hspec := (hillMonodromyMatrix_invariants hF T hW hW).2.2.2.2.2.2.2.1
  rw [hspec, dysonSeriesLeft_map_ofReal hA_R T, mem_spectrum_complex_iff_exists_mulVec,
    ← TauCeti.exists_ne_zero_hasDerivAt_mulVec_and_add_eq_smul_iff_complex hA_C hper_C lam]

end FloquetMultipliers

/-! ### Complex Decoupling and Liouville Transformation for Zero-Phase Coupled Oscillators -/

section DecouplingReduction

/-- Zero-phase coupled parametric oscillator system:
`x₁'' + ω₀² (1 + h sin(γ t)) x₁ + ω₀ g x₁' - ω₀ r x₂' = 0` and
`x₂'' + ω₀² (1 + h sin(γ t)) x₂ + ω₀ g x₂' + ω₀ r x₁' = 0`. -/
@[nolint defsWithUnderscore]
def IsCoupledOscillatorZeroPhaseSol (ω₀ h γ g r : ℝ) (x₁ x₂ : ℝ → ℝ) : Prop :=
  ∃ v₁ v₂ : ℝ → ℝ,
    (∀ t, HasDerivAt x₁ (v₁ t) t) ∧ (∀ t, HasDerivAt x₂ (v₂ t) t) ∧
    (∀ t, HasDerivAt v₁
      (-ω₀ ^ 2 * (1 + h * Real.sin (γ * t)) * x₁ t - ω₀ * g * v₁ t + ω₀ * r * v₂ t) t) ∧
    (∀ t, HasDerivAt v₂
      (-ω₀ ^ 2 * (1 + h * Real.sin (γ * t)) * x₂ t - ω₀ * g * v₂ t - ω₀ * r * v₁ t) t)

/-- Unfolded definition of `IsCoupledOscillatorZeroPhaseSol`. -/
theorem isCoupledOscillatorZeroPhaseSol_def (ω₀ h γ g r : ℝ) (x₁ x₂ : ℝ → ℝ) :
    IsCoupledOscillatorZeroPhaseSol ω₀ h γ g r x₁ x₂ =
      ∃ v₁ v₂ : ℝ → ℝ,
        (∀ t, HasDerivAt x₁ (v₁ t) t) ∧ (∀ t, HasDerivAt x₂ (v₂ t) t) ∧
        (∀ t, HasDerivAt v₁
          (-ω₀ ^ 2 * (1 + h * Real.sin (γ * t)) * x₁ t - ω₀ * g * v₁ t + ω₀ * r * v₂ t) t) ∧
        (∀ t, HasDerivAt v₂
          (-ω₀ ^ 2 * (1 + h * Real.sin (γ * t)) * x₂ t - ω₀ * g * v₂ t - ω₀ * r * v₁ t) t) := by
  rfl

/-- Decoupled complex coordinate `x₊(t) = x₁(t) + i x₂(t)`. -/
@[nolint defsWithUnderscore]
def xPlus (x₁ x₂ : ℝ → ℝ) (t : ℝ) : ℂ := (x₁ t : ℂ) + Complex.I * (x₂ t : ℂ)

/-- Decoupled complex coordinate `x₋(t) = x₁(t) - i x₂(t)`. -/
@[nolint defsWithUnderscore]
def xMinus (x₁ x₂ : ℝ → ℝ) (t : ℝ) : ℂ := (x₁ t : ℂ) - Complex.I * (x₂ t : ℂ)

/-- Decoupled signed complex oscillator equation
`x'' + ω₀² (1 + h sin(γ t)) x + ω₀ (g + s i r) x' = 0`. -/
@[nolint defsWithUnderscore]
def IsComplexDecoupledSol (ω₀ h γ g r s : ℝ) (x : ℝ → ℂ) : Prop :=
  ∃ v : ℝ → ℂ, (∀ t, HasDerivAt x (v t) t) ∧
    (∀ t, HasDerivAt v
      (-((ω₀ : ℂ) ^ 2 * (1 + (h : ℂ) * (Real.sin (γ * t) : ℂ))) * x t -
        (ω₀ : ℂ) * ((g : ℂ) + (s : ℂ) * Complex.I * (r : ℂ)) * v t) t)

/-- Unfolded definition of `IsComplexDecoupledSol`. -/
theorem isComplexDecoupledSol_def (ω₀ h γ g r s : ℝ) (x : ℝ → ℂ) :
    IsComplexDecoupledSol ω₀ h γ g r s x =
      ∃ v : ℝ → ℂ, (∀ t, HasDerivAt x (v t) t) ∧
        (∀ t, HasDerivAt v
          (-((ω₀ : ℂ) ^ 2 * (1 + (h : ℂ) * (Real.sin (γ * t) : ℂ))) * x t -
            (ω₀ : ℂ) * ((g : ℂ) + (s : ℂ) * Complex.I * (r : ℂ)) * v t) t) := by rfl

private theorem isCoupledOscillatorZeroPhaseSol_iff_signed {ω₀ h γ g r s : ℝ} (hs : s ^ 2 = 1)
    (x₁ x₂ : ℝ → ℝ) :
    IsCoupledOscillatorZeroPhaseSol ω₀ h γ g r x₁ x₂ ↔
      IsComplexDecoupledSol ω₀ h γ g r s
        (fun t ↦ (x₁ t : ℂ) + (s : ℂ) * Complex.I * (x₂ t : ℂ)) := by
  have hs_ne : s ≠ 0 := fun h0 ↦ by rw [h0] at hs; norm_num at hs
  constructor
  · rintro ⟨v₁, v₂, hx₁, hx₂, hv₁, hv₂⟩
    refine ⟨fun t ↦ (v₁ t : ℂ) + (s : ℂ) * Complex.I * (v₂ t : ℂ), fun t ↦ ?_, fun t ↦ ?_⟩
    · exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hx₁ t)).fun_add
        ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hx₂ t)).const_mul ((s : ℂ) * Complex.I))
    · refine ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hv₁ t)).fun_add
        ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hv₂ t)).const_mul
          ((s : ℂ) * Complex.I))).congr_deriv ?_
      have hI : (s : ℂ) ^ 2 * Complex.I ^ 2 = -1 := by
        rw [show (s : ℂ) ^ 2 = 1 from by exact_mod_cast hs, Complex.I_sq]; ring
      simp only [Complex.ofRealCLM_apply, Complex.ofReal_add, Complex.ofReal_sub,
        Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_pow, Complex.ofReal_one]
      linear_combination (ω₀ : ℂ) * (r : ℂ) * (v₂ t : ℂ) * hI
  · rintro ⟨v, hx, hv⟩
    refine ⟨fun t ↦ (v t).re, fun t ↦ s⁻¹ * (v t).im, fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_,
      fun t ↦ ?_⟩
    · exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hx t)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun τ ↦ by simp)
    · refine ((Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (hx t)).const_mul
        s⁻¹).congr_of_eventuallyEq (Filter.Eventually.of_forall fun τ ↦ ?_)
      simp [Complex.imCLM_apply, Complex.mul_im, Complex.mul_re, inv_mul_cancel_left₀ hs_ne]
    · refine (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hv t)).congr_deriv ?_
      simp [-Complex.ofReal_sin, ← Complex.ofReal_pow, Complex.reCLM_apply]
      field_simp [hs_ne]
      linear_combination (ω₀ * r * (v t).im) * hs
    · refine ((Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (hv t)).const_mul s⁻¹).congr_deriv ?_
      simp [-Complex.ofReal_sin, ← Complex.ofReal_pow, Complex.imCLM_apply]
      field_simp [hs_ne]
      ring

/-- Equivalence between the zero-phase coupled system and the `+` decoupled complex equation. -/
theorem isCoupledOscillatorZeroPhaseSol_iff_xPlus (ω₀ h γ g r : ℝ) (x₁ x₂ : ℝ → ℝ) :
    IsCoupledOscillatorZeroPhaseSol ω₀ h γ g r x₁ x₂ ↔
      IsComplexDecoupledSol ω₀ h γ g r 1 (xPlus x₁ x₂) := by
  rw [show xPlus x₁ x₂ = fun t ↦ (x₁ t : ℂ) + (1 : ℝ) * Complex.I * (x₂ t : ℂ) by
    ext t; simp [xPlus]]
  exact isCoupledOscillatorZeroPhaseSol_iff_signed (s := 1) (by norm_num) x₁ x₂

/-- Equivalence between the zero-phase coupled system and the `-` decoupled complex equation. -/
theorem isCoupledOscillatorZeroPhaseSol_iff_xMinus (ω₀ h γ g r : ℝ) (x₁ x₂ : ℝ → ℝ) :
    IsCoupledOscillatorZeroPhaseSol ω₀ h γ g r x₁ x₂ ↔
      IsComplexDecoupledSol ω₀ h γ g r (-1) (xMinus x₁ x₂) := by
  rw [show xMinus x₁ x₂ = fun t ↦ (x₁ t : ℂ) + ((-1 : ℝ) : ℂ) * Complex.I * (x₂ t : ℂ) by
    ext t; simp [xMinus, sub_eq_add_neg]]
  exact isCoupledOscillatorZeroPhaseSol_iff_signed (s := -1) (by norm_num) x₁ x₂

/-- Simultaneous equivalence between the real coupled system at `φ = 0` and `(xPlus, xMinus)`. -/
theorem isCoupledOscillatorZeroPhaseSol_iff_xPlus_and_xMinus (ω₀ h γ g r : ℝ) (x₁ x₂ : ℝ → ℝ) :
    IsCoupledOscillatorZeroPhaseSol ω₀ h γ g r x₁ x₂ ↔
      IsComplexDecoupledSol ω₀ h γ g r 1 (xPlus x₁ x₂) ∧
        IsComplexDecoupledSol ω₀ h γ g r (-1) (xMinus x₁ x₂) :=
  ⟨fun H ↦ ⟨(isCoupledOscillatorZeroPhaseSol_iff_xPlus ω₀ h γ g r x₁ x₂).1 H,
      (isCoupledOscillatorZeroPhaseSol_iff_xMinus ω₀ h γ g r x₁ x₂).1 H⟩,
   fun H ↦ (isCoupledOscillatorZeroPhaseSol_iff_xPlus ω₀ h γ g r x₁ x₂).2 H.1⟩

/-- Real and imaginary parts of any `+` complex decoupled solution solve the real coupled system.
-/
theorem isCoupledOscillatorZeroPhaseSol_re_im_of_isComplexDecoupledSol {ω₀ h γ g r : ℝ}
    {z : ℝ → ℂ} (hz : IsComplexDecoupledSol ω₀ h γ g r 1 z) :
    IsCoupledOscillatorZeroPhaseSol ω₀ h γ g r (fun t ↦ (z t).re) (fun t ↦ (z t).im) := by
  rw [isCoupledOscillatorZeroPhaseSol_iff_xPlus]
  rwa [show xPlus (fun t ↦ (z t).re) (fun t ↦ (z t).im) = z by
    ext t; simp [xPlus, mul_comm Complex.I, Complex.re_add_im]]

/-- Integrating-factor exponent `(g + s i r) ω₀ / 2` for the Liouville reduction. -/
@[nolint defsWithUnderscore]
noncomputable def liouvilleExponent (ω₀ g r s : ℝ) : ℂ :=
  ((g : ℂ) + (s : ℂ) * Complex.I * (r : ℂ)) * (ω₀ : ℂ) / 2

/-- Forward Liouville transform `y_±(t) = exp ((g ± i r) ω₀ t / 2) * x_±(t)`. -/
@[nolint defsWithUnderscore]
noncomputable def liouvilleTransform (ω₀ g r s : ℝ) (x : ℝ → ℂ) (t : ℝ) : ℂ :=
  Complex.exp (liouvilleExponent ω₀ g r s * (t : ℂ)) * x t

/-- Inverse Liouville transform `x_±(t) = exp (-(g ± i r) ω₀ t / 2) * y_±(t)`. -/
@[nolint defsWithUnderscore]
noncomputable def liouvilleInvTransform (ω₀ g r s : ℝ) (y : ℝ → ℂ) (t : ℝ) : ℂ :=
  Complex.exp (-liouvilleExponent ω₀ g r s * (t : ℂ)) * y t

/-- Left inverse cancellation for `liouvilleInvTransform` and `liouvilleTransform`. -/
@[simp]
theorem liouvilleInvTransform_liouvilleTransform (ω₀ g r s : ℝ) (x : ℝ → ℂ) :
    liouvilleInvTransform ω₀ g r s (liouvilleTransform ω₀ g r s x) = x := by
  ext t; simp [liouvilleInvTransform, liouvilleTransform, ← mul_assoc, ← Complex.exp_add]

/-- Right inverse cancellation for `liouvilleTransform` and `liouvilleInvTransform`. -/
@[simp]
theorem liouvilleTransform_liouvilleInvTransform (ω₀ g r s : ℝ) (y : ℝ → ℂ) :
    liouvilleTransform ω₀ g r s (liouvilleInvTransform ω₀ g r s y) = y := by
  ext t; simp [liouvilleInvTransform, liouvilleTransform, ← mul_assoc, ← Complex.exp_add]

/-- Complex Hill coefficient `ω₀² [1 - (g + s i r)² / 4 + h sin(γ t)]`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def complexHillCoeff (ω₀ h γ g r s : ℝ) (t : ℝ) : ℂ :=
  (ω₀ : ℂ) ^ 2 *
    (1 - ((g : ℂ) + (s : ℂ) * Complex.I * (r : ℂ)) ^ 2 / 4 + (h : ℂ) * (Real.sin (γ * t) : ℂ))

/-- Continuity of `complexHillCoeff`. -/
theorem continuous_complexHillCoeff (ω₀ h γ g r s : ℝ) :
    Continuous (complexHillCoeff ω₀ h γ g r s) := by
  unfold complexHillCoeff; fun_prop

/-- Exact `(2 * π / γ)`-periodicity of `complexHillCoeff` whenever `γ ≠ 0`. -/
theorem periodic_complexHillCoeff (ω₀ h : ℝ) {γ : ℝ} (hγ : γ ≠ 0) (g r s : ℝ) :
    Function.Periodic (complexHillCoeff ω₀ h γ g r s) (2 * Real.pi / γ) := fun t ↦ by
  simp only [complexHillCoeff, mul_add, mul_div_cancel₀ _ hγ, Real.sin_add_two_pi]

/-- **Exact equivalence between the decoupled complex equation and the complex Hill equation**
under `y(t) = exp ((g + s i r) ω₀ t / 2) x(t)`. -/
theorem isComplexDecoupledSol_iff_isComplexHillSol (ω₀ h γ g r s : ℝ) (x : ℝ → ℂ) :
    IsComplexDecoupledSol ω₀ h γ g r s x ↔
      IsComplexHillSol (complexHillCoeff ω₀ h γ g r s) (liouvilleTransform ω₀ g r s x) := by
  set α := liouvilleExponent ω₀ g r s
  have h2α : 2 * α = (ω₀ : ℂ) * ((g : ℂ) + (s : ℂ) * Complex.I * (r : ℂ)) := by
    dsimp only [α, liouvilleExponent]; ring
  have hα2 : α ^ 2 = (ω₀ : ℂ) ^ 2 * ((g : ℂ) + (s : ℂ) * Complex.I * (r : ℂ)) ^ 2 / 4 := by
    dsimp only [α, liouvilleExponent]; ring
  constructor
  · rintro ⟨vx, hx, hvx⟩
    refine ⟨fun t ↦ Complex.exp (α * (t : ℂ)) * (vx t + α * x t), fun t ↦ ?_, fun t ↦ ?_⟩
    · refine ((hasDerivAt_cexp_const_mul α t).fun_mul (hx t)).congr_deriv ?_
      dsimp only [liouvilleTransform]; ring
    · refine ((hasDerivAt_cexp_const_mul α t).fun_mul
        ((hvx t).fun_add ((hx t).const_mul α))).congr_deriv ?_
      dsimp only [liouvilleTransform, complexHillCoeff]
      linear_combination (Complex.exp (α * (t : ℂ)) * vx t) * h2α +
        (Complex.exp (α * (t : ℂ)) * x t) * hα2
  · rintro ⟨vy, hy, hvy⟩
    let y := liouvilleTransform ω₀ g r s x
    have hx_eq : x = fun τ : ℝ ↦ Complex.exp (-α * (τ : ℂ)) * y τ :=
      (liouvilleInvTransform_liouvilleTransform ω₀ g r s x).symm
    refine ⟨fun t ↦ Complex.exp (-α * (t : ℂ)) * (vy t - α * y t), fun t ↦ ?_, fun t ↦ ?_⟩
    · rw [hx_eq]; refine ((hasDerivAt_cexp_const_mul (-α) t).fun_mul (hy t)).congr_deriv ?_; ring
    · refine ((hasDerivAt_cexp_const_mul (-α) t).fun_mul
        ((hvy t).fun_sub ((hy t).const_mul α))).congr_deriv ?_
      have hxt : x t = Complex.exp (-α * (t : ℂ)) * y t := congrFun hx_eq t
      dsimp only [complexHillCoeff]; rw [hxt]
      linear_combination -(Complex.exp (-α * (t : ℂ)) * (vy t - α * y t)) * h2α -
        (Complex.exp (-α * (t : ℂ)) * y t) * hα2

/-- Inverse form of `isComplexDecoupledSol_iff_isComplexHillSol`. -/
theorem isComplexDecoupledSol_liouvilleInvTransform_iff (ω₀ h γ g r s : ℝ) (y : ℝ → ℂ) :
    IsComplexDecoupledSol ω₀ h γ g r s (liouvilleInvTransform ω₀ g r s y) ↔
      IsComplexHillSol (complexHillCoeff ω₀ h γ g r s) y := by
  rw [isComplexDecoupledSol_iff_isComplexHillSol, liouvilleTransform_liouvilleInvTransform]

/-- Existence of a nontrivial Floquet-form solution `y(t) = exp (-I * μ * t) * f(t)` of the
Liouville-reduced complex Hill equation with `(2π / γ)`-periodic `f` when `γ ≠ 0`, together with
`x(t) = exp (-(g + s i r) ω₀ t / 2 - I * μ * t) * f(t)` solving the decoupled equation. -/
theorem exists_floquet_sol_complexHillCoeff (ω₀ h : ℝ) {γ : ℝ} (hγ : γ ≠ 0) (g r s : ℝ) :
    ∃ (μ : ℂ) (f y : ℝ → ℂ),
      y ≠ 0 ∧ IsComplexHillSol (complexHillCoeff ω₀ h γ g r s) y ∧
      Function.Periodic f (2 * Real.pi / γ) ∧ Continuous f ∧ Differentiable ℝ f ∧ f ≠ 0 ∧
      (∀ t, y t = Complex.exp (-Complex.I * μ * (t : ℂ)) * f t) ∧
      (let x := liouvilleInvTransform ω₀ g r s y
       x ≠ 0 ∧ IsComplexDecoupledSol ω₀ h γ g r s x ∧
         ∀ t, x t = Complex.exp
           (-liouvilleExponent ω₀ g r s * (t : ℂ) - Complex.I * μ * (t : ℂ)) * f t) := by
  set T : ℝ := 2 * Real.pi / γ
  have hT : T ≠ 0 := div_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hγ
  set q := complexHillCoeff ω₀ h γ g r s
  have hq : Continuous q := continuous_complexHillCoeff ω₀ h γ g r s
  have hq_per : Function.Periodic q T := periodic_complexHillCoeff ω₀ h hγ g r s
  set A := complexHillCompanion q
  have hA : Continuous A := continuous_complexHillCompanion hq
  have hA_per : Function.Periodic A T := periodic_complexHillCompanion hq_per
  set M := TauCeti.dysonSeriesLeft A T
  have hdeg : M.charpoly.degree ≠ 0 := by
    have hn : M.charpoly.natDegree = 2 := by simp
    intro hd
    have h0 := Polynomial.natDegree_eq_zero_iff_degree_le_zero.2 hd.le
    omega
  obtain ⟨lam, hlam_root⟩ := IsAlgClosed.exists_root M.charpoly hdeg
  obtain ⟨v, hv_ne, hv_eig⟩ := (mem_spectrum_complex_iff_exists_mulVec M lam).1
    (Matrix.mem_spectrum_of_isRoot_charpoly hlam_root)
  have hlam_ne : lam ≠ 0 := by
    rintro rfl; rw [zero_smul] at hv_eig
    have hunit := TauCeti.isUnit_dysonSeriesLeft hA T
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero] at hunit
    exact hunit (Matrix.exists_mulVec_eq_zero_iff.1 ⟨v, hv_ne, hv_eig⟩)
  obtain ⟨w, hw_ne, hw_deriv, hw_twist⟩ :=
    (TauCeti.exists_ne_zero_hasDerivAt_mulVec_and_add_eq_smul_iff_complex hA hA_per lam).2
      ⟨v, hv_ne, hv_eig⟩
  let y : ℝ → ℂ := fun t ↦ w t 0
  let vy : ℝ → ℂ := fun t ↦ w t 1
  have hy_deriv (t : ℝ) : HasDerivAt y (vy t) t := by
    simpa [y, vy, A, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using
      (hasDerivAt_pi.mp (hw_deriv t)) 0
  have hvy_deriv (t : ℝ) : HasDerivAt vy (-q t * y t) t := by
    simpa [y, vy, A, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using
      (hasDerivAt_pi.mp (hw_deriv t)) 1
  have hy_ne : y ≠ 0 := by
    intro h0; apply hw_ne; ext t i
    have hy0 : ∀ s, y s = 0 := fun s ↦ congrFun h0 s
    have hvy0 (s : ℝ) : vy s = 0 :=
      (hy_deriv s).unique ((hasDerivAt_const s (0 : ℂ)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall hy0))
    fin_cases i <;> [exact hy0 t; exact hvy0 t]
  have hy_twist (t : ℝ) : y (t + T) = lam * y t := by
    simpa [y, smul_eq_mul] using congrFun (hw_twist t) 0
  obtain ⟨μ, f, _, hf_per, hf_cont, hf_diff, hf_ne, hy_rec⟩ :=
    floquet_factor_of_twist hy_deriv hy_ne hT hlam_ne hy_twist
  have hx_sol := (isComplexDecoupledSol_liouvilleInvTransform_iff ω₀ h γ g r s y).2
    ⟨vy, hy_deriv, hvy_deriv⟩
  have hx_ne : liouvilleInvTransform ω₀ g r s y ≠ 0 := by
    intro h0; apply hy_ne
    have h1 := congrArg (liouvilleTransform ω₀ g r s) h0
    have h2 : liouvilleTransform ω₀ g r s 0 = 0 := by ext t; simp [liouvilleTransform]
    rwa [liouvilleTransform_liouvilleInvTransform, h2] at h1
  have hx_eq (t : ℝ) : liouvilleInvTransform ω₀ g r s y t =
      Complex.exp (-liouvilleExponent ω₀ g r s * (t : ℂ) - Complex.I * μ * (t : ℂ)) * f t := by
    dsimp only [liouvilleInvTransform]; rw [hy_rec t, ← mul_assoc, ← Complex.exp_add]
    congr 2; ring
  exact ⟨μ, f, y, hy_ne, ⟨vy, hy_deriv, hvy_deriv⟩, hf_per, hf_cont, hf_diff, hf_ne, hy_rec,
    hx_ne, hx_sol, hx_eq⟩

end DecouplingReduction

/-! ### Sharp Exponential Growth and Decay Dichotomies for Floquet Solutions -/

section FloquetGrowthSign

private theorem norm_cexp_neg_I_mul (μ : ℂ) (t : ℝ) :
    ‖Complex.exp (-Complex.I * μ * (t : ℂ))‖ = Real.exp (μ.im * t) := by
  rw [Complex.norm_exp]; congr 1; simp [Complex.mul_re, Complex.mul_im]

/-- Exact norm formula `‖exp (-(g + s i r) ω₀ t / 2 - I * μ * t)‖ = exp ((Im(μ) - g ω₀ / 2) t)`. -/
theorem norm_cexp_liouville_floquet (ω₀ g r s : ℝ) (μ : ℂ) (t : ℝ) :
    ‖Complex.exp (-liouvilleExponent ω₀ g r s * (t : ℂ) - Complex.I * μ * (t : ℂ))‖ =
      Real.exp ((μ.im - g * ω₀ / 2) * t) := by
  rw [Complex.norm_exp]; congr 1
  simp [liouvilleExponent, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.add_re]; ring

private theorem periodic_abs {f : ℝ → ℂ} {T : ℝ} (hT : T ≠ 0) (hper : Function.Periodic f T) :
    Function.Periodic f |T| := by
  rcases lt_or_gt_of_ne hT with hneg | hpos
  · simpa [abs_of_neg hneg] using hper.neg
  · simpa [abs_of_pos hpos] using hper

private theorem bounded_of_continuous_periodic {f : ℝ → ℂ} (hf : Continuous f) {T : ℝ}
    (hT : T ≠ 0) (hper : Function.Periodic f T) :
    ∃ B > 0, ∀ t : ℝ, ‖f t‖ ≤ B := by
  set T₀ : ℝ := |T|
  have hT₀ : 0 < T₀ := abs_pos.2 hT
  have hper₀ := periodic_abs hT hper
  obtain ⟨K, hK⟩ :=
    isCompact_Icc.exists_bound_of_continuousOn (hf.norm.continuousOn (s := Icc 0 T₀))
  refine ⟨max K 1, lt_of_lt_of_le zero_lt_one (le_max_right K 1), fun t ↦ ?_⟩
  set k : ℤ := ⌊t / T₀⌋
  set r : ℝ := t - k * T₀
  have hr0 : 0 ≤ r := by
    have hle := mul_le_mul_of_nonneg_right (Int.floor_le (t / T₀)) hT₀.le
    rw [div_mul_cancel₀ t hT₀.ne'] at hle; linarith
  have hrT : r ≤ T₀ := by
    have hlt := (div_lt_iff₀ hT₀).1 (Int.lt_floor_add_one (t / T₀)); linarith
  rw [show f t = f r by rw [show t = r + k * T₀ by simp [r]]; exact hper₀.int_mul k r]
  have hKr := hK r ⟨hr0, hrT⟩
  simp only [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at hKr
  exact hKr.trans (le_max_left K 1)

private theorem exists_ne_zero_of_ne {f : ℝ → ℂ} (hf : f ≠ 0) : ∃ t₀, f t₀ ≠ 0 := by
  by_contra h0; push Not at h0; exact hf (funext h0)

private theorem tendsto_norm_exp_mul_periodic_zero_iff {f : ℝ → ℂ} (hf : Continuous f) {T : ℝ}
    (hT : T ≠ 0) (hper : Function.Periodic f T) (hf_ne : f ≠ 0) (α : ℂ) :
    Tendsto (fun t : ℝ ↦ ‖Complex.exp (α * (t : ℂ)) * f t‖) atTop (𝓝 0) ↔ α.re < 0 := by
  obtain ⟨B, _, hB⟩ := bounded_of_continuous_periodic hf hT hper
  simp_rw [norm_mul, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero]
  constructor
  · intro hlim; by_contra hge; rw [not_lt] at hge
    obtain ⟨t₀, ht₀⟩ := exists_ne_zero_of_ne hf_ne
    have hT₀ : 0 < |T| := abs_pos.2 hT
    have hper₀ := periodic_abs hT hper
    have htseq : Tendsto (fun n : ℕ ↦ t₀ + (n : ℝ) * |T|) atTop atTop :=
      tendsto_const_nhds.add_atTop (tendsto_natCast_atTop_atTop.atTop_mul_const hT₀)
    have hle (n : ℕ) :
        Real.exp (α.re * t₀) * ‖f t₀‖ ≤
          Real.exp (α.re * (t₀ + (n : ℝ) * |T|)) * ‖f (t₀ + (n : ℝ) * |T|)‖ := by
      rw [hper₀.nat_mul n t₀]
      refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (norm_nonneg _)
      linarith [mul_nonneg hge (mul_nonneg (Nat.cast_nonneg n) hT₀.le)]
    have hlim_ge := ge_of_tendsto (hlim.comp htseq) (Filter.Eventually.of_forall hle)
    linarith [mul_pos (Real.exp_pos (α.re * t₀)) (norm_pos_iff.2 ht₀)]
  · intro hre
    have hexp_lim : Tendsto (fun t : ℝ ↦ Real.exp (α.re * t) * B) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp
        (Tendsto.const_mul_atTop_of_neg hre tendsto_id)).mul_const B
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hexp_lim
      (fun t ↦ mul_nonneg (Real.exp_pos _).le (norm_nonneg _))
      (fun t ↦ mul_le_mul_of_nonneg_left (hB t) (Real.exp_pos _).le)

private theorem unbounded_exp_mul_periodic_iff {f : ℝ → ℂ} (hf : Continuous f) {T : ℝ}
    (hT : T ≠ 0) (hper : Function.Periodic f T) (hf_ne : f ≠ 0) (α : ℂ) :
    (∀ M : ℝ, ∃ t : ℝ, 0 ≤ t ∧ M < ‖Complex.exp (α * (t : ℂ)) * f t‖) ↔ 0 < α.re := by
  obtain ⟨B, _, hB⟩ := bounded_of_continuous_periodic hf hT hper
  simp_rw [norm_mul, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero]
  constructor
  · intro hunb; by_contra hle; rw [not_lt] at hle
    obtain ⟨t, ht0, htM⟩ := hunb B
    have hexp_le : Real.exp (α.re * t) ≤ 1 :=
      Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg hle ht0)
    linarith [mul_le_mul hexp_le (hB t) (norm_nonneg _) zero_le_one]
  · intro hre M
    obtain ⟨t₀, ht₀⟩ := exists_ne_zero_of_ne hf_ne
    have hT₀ : 0 < |T| := abs_pos.2 hT
    have hper₀ := periodic_abs hT hper
    have htseq : Tendsto (fun n : ℕ ↦ t₀ + (n : ℝ) * |T|) atTop atTop :=
      tendsto_const_nhds.add_atTop (tendsto_natCast_atTop_atTop.atTop_mul_const hT₀)
    have hdiv : Tendsto (fun n : ℕ ↦ Real.exp (α.re * (t₀ + (n : ℝ) * |T|)) * ‖f t₀‖)
        atTop atTop :=
      (Real.tendsto_exp_atTop.comp (Tendsto.const_mul_atTop hre htseq)).atTop_mul_const
        (norm_pos_iff.2 ht₀)
    obtain ⟨n, hn1, hn2⟩ := ((htseq.eventually_ge_atTop 0).and (hdiv.eventually_gt_atTop M)).exists
    exact ⟨t₀ + (n : ℝ) * |T|, hn1, by rwa [hper₀.nat_mul n t₀]⟩

/-- **Exponential decay criterion for `y_±(t) = exp (-I * μ * t) * f(t)`:** if `f` is continuous,
`T`-periodic (`T ≠ 0`), and nonzero, then `‖y(t)‖ → 0` as `t → +∞` if and only if `Im(μ) < 0`. -/
theorem tendsto_norm_floquet_zero_iff {f : ℝ → ℂ} (hf : Continuous f) {T : ℝ} (hT : T ≠ 0)
    (hper : Function.Periodic f T) (hf_ne : f ≠ 0) (μ : ℂ) :
    Tendsto (fun t : ℝ ↦ ‖Complex.exp (-Complex.I * μ * (t : ℂ)) * f t‖) atTop (𝓝 0) ↔
      μ.im < 0 := by
  have him : (-Complex.I * μ).re = μ.im := by simp [Complex.mul_re]
  simpa [him] using tendsto_norm_exp_mul_periodic_zero_iff hf hT hper hf_ne (-Complex.I * μ)

/-- **Unbounded growth criterion for `y_±(t) = exp (-I * μ * t) * f(t)`:** if `f` is continuous,
`T`-periodic (`T ≠ 0`), and nonzero, then `y` is unbounded on `[0, ∞)` if and only if
`0 < Im(μ)`. -/
theorem unbounded_floquet_iff {f : ℝ → ℂ} (hf : Continuous f) {T : ℝ} (hT : T ≠ 0)
    (hper : Function.Periodic f T) (hf_ne : f ≠ 0) (μ : ℂ) :
    (∀ M : ℝ, ∃ t : ℝ, 0 ≤ t ∧ M < ‖Complex.exp (-Complex.I * μ * (t : ℂ)) * f t‖) ↔
      0 < μ.im := by
  have him : (-Complex.I * μ).re = μ.im := by simp [Complex.mul_re]
  simpa [him] using unbounded_exp_mul_periodic_iff hf hT hper hf_ne (-Complex.I * μ)

/-- **Divergent sampling sequence for `y_±` when `0 < Im(μ)`:** if `f` is `T`-periodic (`T ≠ 0`)
and `f t₀ ≠ 0`, then `‖y(t₀ + n |T|)‖ → +∞` as `n → ∞`. -/
theorem tendsto_floquet_samples_atTop {f : ℝ → ℂ} {T : ℝ} (hT : T ≠ 0)
    (hper : Function.Periodic f T) {t₀ : ℝ} (ht₀ : f t₀ ≠ 0) {μ : ℂ} (hμ : 0 < μ.im) :
    Tendsto (fun n : ℕ ↦
        ‖Complex.exp (-Complex.I * μ * ((t₀ + (n : ℝ) * |T|) : ℂ)) * f (t₀ + (n : ℝ) * |T|)‖)
      atTop atTop := by
  have hper₀ := periodic_abs hT hper
  have hstep (n : ℕ) :
      ‖Complex.exp (-Complex.I * μ * ((t₀ + (n : ℝ) * |T|) : ℂ)) * f (t₀ + (n : ℝ) * |T|)‖ =
        Real.exp (μ.im * (t₀ + (n : ℝ) * |T|)) * ‖f t₀‖ := by
    rw [norm_mul, show ((t₀ + (n : ℝ) * |T|) : ℂ) = ↑(t₀ + (n : ℝ) * |T|) by push_cast; rfl,
      norm_cexp_neg_I_mul, hper₀.nat_mul n t₀]
  simp_rw [hstep]
  have harg : Tendsto (fun n : ℕ ↦ μ.im * (t₀ + (n : ℝ) * |T|)) atTop atTop :=
    Tendsto.const_mul_atTop hμ
      (tendsto_const_nhds.add_atTop (tendsto_natCast_atTop_atTop.atTop_mul_const (abs_pos.2 hT)))
  exact (Real.tendsto_exp_atTop.comp harg).atTop_mul_const (norm_pos_iff.2 ht₀)

/-- **Sharp exponential decay criterion for `x_±(t) = exp (-(g ± i r) ω₀ t / 2 - I μ t) f(t)`:**
under periodicity and continuity of `f ≠ 0`, `‖x_±(t)‖ → 0` as `t → +∞` if and only if
`Im(μ) < g * ω₀ / 2`. -/
theorem tendsto_norm_decoupled_floquet_zero_iff (ω₀ g r s : ℝ) {f : ℝ → ℂ} (hf : Continuous f)
    {T : ℝ} (hT : T ≠ 0) (hper : Function.Periodic f T) (hf_ne : f ≠ 0) (μ : ℂ) :
    Tendsto (fun t : ℝ ↦
        ‖Complex.exp (-liouvilleExponent ω₀ g r s * (t : ℂ) - Complex.I * μ * (t : ℂ)) * f t‖)
        atTop (𝓝 0) ↔ μ.im < g * ω₀ / 2 := by
  have hre : (-liouvilleExponent ω₀ g r s - Complex.I * μ).re = μ.im - g * ω₀ / 2 := by
    simp [liouvilleExponent, Complex.sub_re, Complex.neg_re, Complex.mul_re, Complex.add_re]; ring
  simp_rw [show ∀ t : ℝ,
      Complex.exp (-liouvilleExponent ω₀ g r s * (t : ℂ) - Complex.I * μ * (t : ℂ)) =
      Complex.exp ((-liouvilleExponent ω₀ g r s - Complex.I * μ) * (t : ℂ)) from
    fun t ↦ by congr 1; ring]
  rw [tendsto_norm_exp_mul_periodic_zero_iff hf hT hper hf_ne, hre, sub_lt_zero]

/-- **Sharp unbounded growth criterion for `x_±(t) = exp (-(g ± i r) ω₀ t / 2 - I μ t) f(t)`:**
under periodicity and continuity of `f ≠ 0`, `x_±` is unbounded on `[0, ∞)` if and only if
`g * ω₀ / 2 < Im(μ)`. -/
theorem unbounded_decoupled_floquet_iff (ω₀ g r s : ℝ) {f : ℝ → ℂ} (hf : Continuous f)
    {T : ℝ} (hT : T ≠ 0) (hper : Function.Periodic f T) (hf_ne : f ≠ 0) (μ : ℂ) :
    (∀ M : ℝ, ∃ t : ℝ, 0 ≤ t ∧
      M < ‖Complex.exp (-liouvilleExponent ω₀ g r s * (t : ℂ) - Complex.I * μ * (t : ℂ)) *
        f t‖) ↔ g * ω₀ / 2 < μ.im := by
  have hre : (-liouvilleExponent ω₀ g r s - Complex.I * μ).re = μ.im - g * ω₀ / 2 := by
    simp [liouvilleExponent, Complex.sub_re, Complex.neg_re, Complex.mul_re, Complex.add_re]; ring
  simp_rw [show ∀ t : ℝ,
      Complex.exp (-liouvilleExponent ω₀ g r s * (t : ℂ) - Complex.I * μ * (t : ℂ)) =
      Complex.exp ((-liouvilleExponent ω₀ g r s - Complex.I * μ) * (t : ℂ)) from
    fun t ↦ by congr 1; ring]
  rw [unbounded_exp_mul_periodic_iff hf hT hper hf_ne, hre, sub_pos]

/-- Concrete witness demonstrating that `Im(μ) < 0` yields exponential decay (stability), rather
than instability, for a genuine solution `y_+(t) = exp (-I * μ * t) * f(t)` of the
Liouville-reduced equation (`ω₀ = 1, h = 0, γ = 1, g = 4, r = 0, s = 1`, with `μ = -I * √3`). -/
theorem counterexample_line_265_im_neg_stable :
    let μ : ℂ := -Complex.I * (Real.sqrt 3 : ℂ)
    let f : ℝ → ℂ := fun _ ↦ 1
    let y : ℝ → ℂ := fun t ↦ Complex.exp (-Complex.I * μ * (t : ℂ)) * f t
    IsComplexHillSol (complexHillCoeff 1 0 1 4 0 1) y ∧
      Function.Periodic f (2 * Real.pi / 1) ∧ Continuous f ∧ f ≠ 0 ∧ μ.im < 0 ∧
      Tendsto y atTop (𝓝 0) ∧ ∀ t : ℝ, 0 ≤ t → ‖y t‖ ≤ 1 := by
  intro μ f y
  have hμ_im : μ.im = -Real.sqrt 3 := by simp [μ]
  have hμ_lt : μ.im < 0 := by rw [hμ_im]; linarith [Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)]
  have hy_eq (t : ℝ) : y t = Complex.exp ((-(Real.sqrt 3 : ℂ)) * (t : ℂ)) := by
    have hexp : -Complex.I * μ = -(Real.sqrt 3 : ℂ) := by
      calc -Complex.I * (-Complex.I * (Real.sqrt 3 : ℂ))
          = (Complex.I * Complex.I) * (Real.sqrt 3 : ℂ) := by ring
        _ = (-1) * (Real.sqrt 3 : ℂ) := by rw [Complex.I_mul_I]
        _ = -(Real.sqrt 3 : ℂ) := by ring
    simp [y, f, hexp]
  have hsol : IsComplexHillSol (complexHillCoeff 1 0 1 4 0 1) y := by
    refine ⟨fun t ↦ -(Real.sqrt 3 : ℂ) * y t, fun t ↦ ?_, fun t ↦ ?_⟩
    · refine ((hasDerivAt_cexp_const_mul (-(Real.sqrt 3 : ℂ)) t).congr_of_eventuallyEq
        (Filter.Eventually.of_forall hy_eq)).congr_deriv ?_
      rw [← hy_eq t]
    · refine (((hasDerivAt_cexp_const_mul (-(Real.sqrt 3 : ℂ)) t).const_mul
        (-(Real.sqrt 3 : ℂ))).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun s ↦ by simp [hy_eq s])).congr_deriv ?_
      have hsq : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by exact_mod_cast Real.sq_sqrt (by norm_num)
      have hq : complexHillCoeff 1 0 1 4 0 1 t = -3 := by
        simp only [complexHillCoeff, Complex.ofReal_one, one_pow, Complex.ofReal_zero,
          Complex.ofReal_ofNat, mul_zero, add_zero, one_mul]; norm_num
      rw [hq, ← hy_eq t]; linear_combination (y t) * hsq
  have hf_per : Function.Periodic f (2 * Real.pi / 1) := fun _ ↦ rfl
  have hf_ne : f ≠ 0 := fun h0 ↦ by simpa [f] using congrFun h0 0
  have hnorm_lim : Tendsto (fun t ↦ ‖y t‖) atTop (𝓝 0) :=
    (tendsto_norm_floquet_zero_iff continuous_const (by positivity) hf_per hf_ne μ).2 hμ_lt
  exact ⟨hsol, hf_per, continuous_const, hf_ne, hμ_lt,
    tendsto_zero_iff_norm_tendsto_zero.2 hnorm_lim, fun t ht ↦ by
      dsimp only [y, f]; rw [mul_one, norm_cexp_neg_I_mul, Real.exp_le_one_iff]
      exact mul_nonpos_of_nonpos_of_nonneg hμ_lt.le ht⟩

end FloquetGrowthSign

end Papers.arxiv_2110_12021

end
