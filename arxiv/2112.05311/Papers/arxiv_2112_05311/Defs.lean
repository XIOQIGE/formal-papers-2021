module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuto Miyatake, Tomohiro Sogabe, "Adaptive
   projected SOR algorithms for nonnegative quadratic programming", arXiv:2112.05311,
   https://arxiv.org/abs/2112.05311. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.WolfeLineSearch
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2112_05311.ProjectedSOR

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Problem Equivalences, Discrete Gradients, Itoh–Abe / SOR Bridge, and Adaptive Algorithms

Core structural equivalences, discrete-gradient theory, and adaptive algorithm definitions from
Sections 1–3 of Yuto Miyatake and Tomohiro Sogabe, *"Adaptive projected SOR algorithms for
nonnegative quadratic programming"* (`arXiv:2112.05311`, submitted 2021-12-09):

1. **NCLS `(P2)` and `(P1) ↔ (P2)` conversions**: `nlsObj`, exact equivalence `(P2) → (P1)`
   (`isMinOn_nlsObj_iff_isQPPrimalOpt`) with `A = Cᵀ * C` and `b = Cᵀ *ᵥ d`, positive-diagonal
   characterization (`transpose_mul_self_diag_pos_iff`), normal SOR identity
   (`normalSorStep_eq_sorStep`), and `(P1) → (P2)` for symmetric positive definite `A`
   (`exists_nls_equiv_nqp_of_posDef`).
2. **Discrete gradients and Itoh–Abe / SOR equivalence**: `IsDiscreteGradient`, energy dissipation
   for discrete-gradient schemes (`discreteGradientStep_dissipation`), coordinatewise Itoh–Abe
   discrete gradient `itohAbeDG`, explicit evaluation on quadratic forms (`itohAbeDG_nqpObj_apply`),
   and the Miyatake–Sogabe (2018) equivalence between the Itoh–Abe scheme and `sorStep` at
   `P = (diagPart A)⁻¹` and `h = 2 * ω / (2 - ω)` (`itohAbeSOR_step_iff`).
3. **Naive post-projected SOR and Algorithms 3–5**: post-projected `naivePsorStep` /
   `naivePsorIter`, Wolfe-condition APSOR (`wolfeApsorIter`, `wolfeApsorOmega`) bridged to
   `Optimization.SatisfiesArmijo` and `Optimization.SatisfiesWeakWolfe`, log-decrement averaging
   and triggered freezing (`alg4Decrement`, `alg4Slope`, `alg4MeanSlope`, `alg4MeanOmega`,
   `alg4MeanH`, `alg4FreezeSchedule`, `alg4WarmupCond`, `alg4TriggerCond`, `alg4TriggeredOmega`,
   `alg4TriggeredIter`), and pseudo-regularization `shiftedMatrix A σ` / `alg5Iter`.

## Source correspondence

`draft_nqp.tex` (`arXiv:2112.05311`):

- `\label{nls}` (`(P2)` & normal SOR): `nlsObj`, `isMinOn_nlsObj_iff_isQPPrimalOpt`,
  `exists_nls_equiv_nqp_of_posDef`, `normalSorStep_eq_sorStep`.
- `\label{naive:psor}`: `naivePsorStep`, `naivePsorIter`, `naivePsorStep_eq_max_splittingStep`.
- `\label{subsec:geom_sor}`: `IsDiscreteGradient`,
  `discreteGradientStep_dissipation`, `itohAbeDG`, `isDiscreteGradient_itohAbeDG_nqpObj`,
  `itohAbeSOR_step_iff`.
- `\label{algo:asor2}`: `wolfeArmijoCond`,
  `wolfeCurvatureCond`, `wolfeArmijoCond_iff_satisfiesArmijo`,
  `wolfeCurvatureCond_iff_satisfiesWeakWolfe`, `wolfeApsorIter`, `wolfeApsorOmega`, `wolfeApsorH`.
- `\label{cond:meand}`, `\label{algo:asor4}`: `alg4Decrement`, `alg4Slope`,
  `alg4MeanSlope`, `alg4MeanOmega`, `alg4MeanH`, `alg4FreezeSchedule`, `alg4WarmupCond`,
  `alg4TriggerCond`, `alg4TriggeredOmega`, `alg4TriggeredIter`, `shiftedMatrix`, `alg5Iter`.

## Formalization Notes

See `README.md#formalization-notes` for documented compiled-source discrepancies
(including `(P1) → (P2)` unboundedness obstruction for singular positive semidefinite `A`).
-/

@[expose] public section

namespace Papers.arxiv_2112_05311

open Matrix Set
open scoped BigOperators

/-! ### Nonnegative Constrained Least Squares `(P2)` and Conversions -/

section ProblemFormulations

/-- Nonnegative constrained least squares objective `‖C x - d‖₂²` of `(P2)`. -/
def nlsObj {ι κ : Type*} [Fintype ι] [Fintype κ] (C : Matrix κ ι ℝ) (d : κ → ℝ) (x : ι → ℝ) :
    ℝ :=
  (C *ᵥ x - d) ⬝ᵥ (C *ᵥ x - d)

/-- Definitional unfolding of `nlsObj`. -/
theorem nlsObj_def {ι κ : Type*} [Fintype ι] [Fintype κ] (C : Matrix κ ι ℝ) (d : κ → ℝ)
    (x : ι → ℝ) :
    nlsObj C d x = (C *ᵥ x - d) ⬝ᵥ (C *ᵥ x - d) :=
  rfl

/-- Coordinate sum-of-squares expansion of `nlsObj`. -/
theorem nlsObj_eq_sum_sq {ι κ : Type*} [Fintype ι] [Fintype κ] (C : Matrix κ ι ℝ) (d : κ → ℝ)
    (x : ι → ℝ) :
    nlsObj C d x = ∑ k : κ, ((C *ᵥ x - d) k) ^ 2 := by
  rw [nlsObj_def, dotProduct]
  exact Finset.sum_congr rfl fun k _ ↦ (sq _).symm

/-- `nlsObj C d x` is nonnegative everywhere. -/
theorem nlsObj_nonneg {ι κ : Type*} [Fintype ι] [Fintype κ] (C : Matrix κ ι ℝ) (d : κ → ℝ)
    (x : ι → ℝ) :
    0 ≤ nlsObj C d x := by
  rw [nlsObj_eq_sum_sq]
  exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Exact algebraic relation converting `(P2)` (`nlsObj C d`) to `(P1)` with `A = Cᵀ * C` and
`b = Cᵀ *ᵥ d`. -/
theorem nlsObj_eq_two_mul_nqpObj {ι κ : Type*} [Fintype ι] [Fintype κ] (C : Matrix κ ι ℝ)
    (d : κ → ℝ) (x : ι → ℝ) :
    nlsObj C d x = 2 * nqpObj (Cᵀ * C) (Cᵀ *ᵥ d) x + d ⬝ᵥ d := by
  rw [nlsObj_def, nqpObj_eq, sub_dotProduct, dotProduct_sub, dotProduct_sub]
  have h1 : (C *ᵥ x) ⬝ᵥ (C *ᵥ x) = x ⬝ᵥ ((Cᵀ * C) *ᵥ x) := by
    calc (C *ᵥ x) ⬝ᵥ (C *ᵥ x) = (x ᵥ* Cᵀ) ⬝ᵥ (C *ᵥ x) := by rw [← Matrix.vecMul_transpose]
      _ = x ⬝ᵥ (Cᵀ *ᵥ (C *ᵥ x)) := (Matrix.dotProduct_mulVec x Cᵀ (C *ᵥ x)).symm
      _ = x ⬝ᵥ ((Cᵀ * C) *ᵥ x) := by rw [Matrix.mulVec_mulVec]
  have h2 : d ⬝ᵥ (C *ᵥ x) = x ⬝ᵥ (Cᵀ *ᵥ d) := by
    calc d ⬝ᵥ (C *ᵥ x) = (d ᵥ* C) ⬝ᵥ x := Matrix.dotProduct_mulVec d C x
      _ = (Cᵀ *ᵥ d) ⬝ᵥ x := by rw [← Matrix.mulVec_transpose]
      _ = x ⬝ᵥ (Cᵀ *ᵥ d) := dotProduct_comm _ _
  have h3 : (C *ᵥ x) ⬝ᵥ d = x ⬝ᵥ (Cᵀ *ᵥ d) := by
    rw [dotProduct_comm, h2]
  rw [h1, h2, h3]
  ring

/-- The Gram matrix `Cᵀ * C` is always symmetric positive semidefinite. -/
theorem posSemidef_transpose_mul_self {ι κ : Type*} [Finite ι] [Fintype κ] (C : Matrix κ ι ℝ) :
    (Cᵀ * C).PosSemidef := by
  have : Fintype ι := Fintype.ofFinite ι
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
  · ext i j
    simp [Matrix.conjTranspose_apply, Matrix.mul_apply, mul_comm]
  · simp only [star_trivial]
    have hquad : x ⬝ᵥ ((Cᵀ * C) *ᵥ x) = (C *ᵥ x) ⬝ᵥ (C *ᵥ x) := by
      calc x ⬝ᵥ ((Cᵀ * C) *ᵥ x) = x ⬝ᵥ (Cᵀ *ᵥ (C *ᵥ x)) := by rw [Matrix.mulVec_mulVec]
        _ = (x ᵥ* Cᵀ) ⬝ᵥ (C *ᵥ x) := Matrix.dotProduct_mulVec x Cᵀ (C *ᵥ x)
        _ = (C *ᵥ x) ⬝ᵥ (C *ᵥ x) := by rw [Matrix.vecMul_transpose]
    rw [hquad, dotProduct]
    exact Finset.sum_nonneg fun k _ ↦ mul_self_nonneg ((C *ᵥ x) k)

/-- Diagonal entry `i` of `Cᵀ * C` is strictly positive iff column `i` of `C` is nonzero. -/
theorem transpose_mul_self_diag_pos_iff {ι κ : Type*} [Fintype κ]
    (C : Matrix κ ι ℝ) (i : ι) :
    0 < (Cᵀ * C) i i ↔ ∃ k : κ, C k i ≠ 0 := by
  have hdiag : (Cᵀ * C) i i = ∑ k : κ, (C k i) ^ 2 := by
    simp [Matrix.mul_apply, sq]
  rw [hdiag]
  constructor
  · intro hpos
    by_contra hzero
    push Not at hzero
    have hsum0 : ∑ k : κ, (C k i) ^ 2 = 0 := Finset.sum_eq_zero fun k _ ↦ by simp [hzero k]
    linarith
  · rintro ⟨k, hk⟩
    exact lt_of_lt_of_le (sq_pos_of_ne_zero hk)
      (Finset.single_le_sum (f := fun j : κ ↦ (C j i) ^ 2) (fun j _ ↦ sq_nonneg _)
        (Finset.mem_univ k))

/-- Exact equivalence between global minimizers of `(P2)` (`nlsObj C d`) on `nonnegOrthant ι` and
global primal minimizers of `(P1)` with `A = Cᵀ * C` and `b = Cᵀ *ᵥ d`. -/
theorem isMinOn_nlsObj_iff_isQPPrimalOpt {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (C : Matrix κ ι ℝ) (d : κ → ℝ) (x : ι → ℝ) :
    (x ∈ nonnegOrthant ι ∧ IsMinOn (nlsObj C d) (nonnegOrthant ι) x) ↔
      Optimization.IsQPPrimalOpt (Cᵀ * C) (-(Cᵀ *ᵥ d)) (-1 : Matrix ι ι ℝ) 0 x := by
  rw [Optimization.isQPPrimalOpt_iff_isMinOn, ← nonnegOrthant_eq_qpFeasibleSet]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · intro hmin y hy
    have hle := hmin hy
    change nlsObj C d x ≤ nlsObj C d y at hle
    rw [nlsObj_eq_two_mul_nqpObj, nlsObj_eq_two_mul_nqpObj] at hle
    change nqpObj (Cᵀ * C) (Cᵀ *ᵥ d) x ≤ nqpObj (Cᵀ * C) (Cᵀ *ᵥ d) y
    linarith
  · intro hmin y hy
    have hle := hmin hy
    change nqpObj (Cᵀ * C) (Cᵀ *ᵥ d) x ≤ nqpObj (Cᵀ * C) (Cᵀ *ᵥ d) y at hle
    change nlsObj C d x ≤ nlsObj C d y
    rw [nlsObj_eq_two_mul_nqpObj, nlsObj_eq_two_mul_nqpObj]
    linarith

/-- Converse `(P1) → (P2)` conversion when `A` is symmetric positive definite: using the
invertible square-root factorization `C₀ * C₀ᵀ = A` (`C = C₀ᵀ`) and `d = C₀⁻¹ *ᵥ b`, `(P1)` is
globally equivalent to `(P2)` via `nlsObj C d y = 2 * nqpObj A b y + d ⬝ᵥ d`. -/
theorem exists_nls_equiv_nqp_of_posDef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) (b : ι → ℝ) :
    ∃ (C : Matrix ι ι ℝ) (d : ι → ℝ),
      Cᵀ * C = A ∧ Cᵀ *ᵥ d = b ∧
      (∀ y : ι → ℝ, nlsObj C d y = 2 * nqpObj A b y + d ⬝ᵥ d) ∧
      ∀ x : ι → ℝ, Optimization.IsQPPrimalOpt A (-b) (-1 : Matrix ι ι ℝ) 0 x ↔
        (x ∈ nonnegOrthant ι ∧ IsMinOn (nlsObj C d) (nonnegOrthant ι) x) := by
  classical
  obtain ⟨C₀, hC₀⟩ := hA.exists_generalLinearGroup_mul_transpose_eq
  let C : Matrix ι ι ℝ := (C₀ : Matrix ι ι ℝ)ᵀ
  have hCC : Cᵀ * C = A := by
    simpa [C, Matrix.transpose_transpose] using hC₀
  have hC₀_unit : IsUnit (C₀ : Matrix ι ι ℝ).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp C₀.isUnit
  let d : ι → ℝ := (C₀ : Matrix ι ι ℝ)⁻¹ *ᵥ b
  have hCd : Cᵀ *ᵥ d = b := by
    change (C₀ : Matrix ι ι ℝ) *ᵥ ((C₀ : Matrix ι ι ℝ)⁻¹ *ᵥ b) = b
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hC₀_unit, Matrix.one_mulVec]
  refine ⟨C, d, hCC, hCd, fun y ↦ ?_, fun x ↦ ?_⟩
  · rw [nlsObj_eq_two_mul_nqpObj, hCC, hCd]
  · rw [isMinOn_nlsObj_iff_isQPPrimalOpt, hCC, hCd]

/-- Normal SOR step identity (`Remark`, Section 2): when `A = Cᵀ * C` and `b = Cᵀ *ᵥ d`, the
normal residual expression matches `sorStep A b ω x`. -/
theorem normalSorStep_eq_sorStep {ι κ : Type*} [Fintype ι] [Fintype κ] [LinearOrder ι]
    [DecidableEq ι] (C : Matrix κ ι ℝ) (d : κ → ℝ) (ω : ℝ) (x : ι → ℝ) (i : ι) :
    let A := Cᵀ * C
    let b := Cᵀ *ᵥ d
    let y := sorStep A b ω x
    let mixed : ι → ℝ := fun j ↦ if j < i then y j else if j = i then 0 else x j
    y i = (1 - ω) * x i + (ω / A i i) * ((Cᵀ *ᵥ (d - C *ᵥ mixed)) i) := by
  intro A b y mixed
  dsimp only [y]
  rw [sorStep_apply]
  congr 2
  have hC : (Cᵀ *ᵥ (d - C *ᵥ mixed)) i = b i - (A *ᵥ mixed) i := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec]
    rfl
  rw [hC]
  have hAmixed : (A *ᵥ mixed) i =
      ∑ j ∈ Finset.univ.filter (· < i), A i j * y j +
        ∑ j ∈ Finset.univ.filter (i < ·), A i j * x j := by
    rw [Matrix.mulVec, dotProduct]
    have hpart : (∑ j : ι, A i j * mixed j) =
        ∑ j ∈ Finset.univ.filter (· < i), A i j * mixed j +
          ∑ j ∈ Finset.univ.filter (fun j ↦ ¬ j < i), A i j * mixed j :=
      (Finset.sum_filter_add_sum_filter_not Finset.univ (· < i) _).symm
    rw [hpart]
    congr 1
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      simp [mixed, (Finset.mem_filter.1 hj).2]
    · have hpart2 :
          (∑ j ∈ Finset.univ.filter (fun j ↦ ¬ j < i), A i j * mixed j) =
            ∑ j ∈ (Finset.univ.filter (fun j ↦ ¬ j < i)).filter (i < ·), A i j * mixed j +
              ∑ j ∈ (Finset.univ.filter (fun j ↦ ¬ j < i)).filter (fun j ↦ ¬ i < j),
                A i j * mixed j :=
        (Finset.sum_filter_add_sum_filter_not _ (i < ·) _).symm
      rw [hpart2]
      have hf1 : (Finset.univ.filter (fun j ↦ ¬ j < i)).filter (i < ·) =
          Finset.univ.filter (i < ·) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
        exact fun h ↦ lt_asymm h
      have hf2 : (Finset.univ.filter (fun j ↦ ¬ j < i)).filter (fun j ↦ ¬ i < j) = {i} := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, not_lt]
        exact ⟨fun ⟨h1, h2⟩ ↦ le_antisymm h2 h1, fun h ↦ h ▸ ⟨le_rfl, le_rfl⟩⟩
      rw [hf1, hf2, Finset.sum_singleton]
      have hmi : mixed i = 0 := by simp [mixed]
      rw [hmi, mul_zero, add_zero]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hgt : i < j := (Finset.mem_filter.1 hj).2
      simp [mixed, lt_asymm hgt, hgt.ne']
  rw [hAmixed]
  ring

end ProblemFormulations

/-! ### Discrete Gradients, Itoh–Abe Scheme, and SOR Equivalence -/

section DiscreteGradientTheory

/-- A **discrete gradient** of `V : (ι → ℝ) → ℝ` with gradient map `gradV` is a jointly
continuous map `dg : (ι → ℝ) → (ι → ℝ) → (ι → ℝ)` satisfying the discrete chain rule
`V x - V y = dg x y ⬝ᵥ (x - y)` and consistency `dg x x = gradV x`. -/
def IsDiscreteGradient {ι : Type*} [Fintype ι] (V : (ι → ℝ) → ℝ) (gradV : (ι → ℝ) → (ι → ℝ))
    (dg : (ι → ℝ) → (ι → ℝ) → (ι → ℝ)) : Prop :=
  Continuous (Function.uncurry dg) ∧
    (∀ x y : ι → ℝ, V x - V y = dg x y ⬝ᵥ (x - y)) ∧
    (∀ x : ι → ℝ, dg x x = gradV x)

/-- Definitional unfolding of `IsDiscreteGradient`. -/
theorem isDiscreteGradient_def {ι : Type*} [Fintype ι] (V : (ι → ℝ) → ℝ)
    (gradV : (ι → ℝ) → (ι → ℝ)) (dg : (ι → ℝ) → (ι → ℝ) → (ι → ℝ)) :
    IsDiscreteGradient V gradV dg =
      (Continuous (Function.uncurry dg) ∧
        (∀ x y : ι → ℝ, V x - V y = dg x y ⬝ᵥ (x - y)) ∧
        (∀ x : ι → ℝ, dg x x = gradV x)) :=
  rfl

/-- Energy dissipation `\eqref{dissipation}` for any step of the discrete gradient scheme
`xNext = xPrev - h • (P *ᵥ dg xNext xPrev)` with `0 < h` and positive semidefinite `P`. -/
theorem discreteGradientStep_dissipation {ι : Type*} [Fintype ι] {V : (ι → ℝ) → ℝ}
    {gradV : (ι → ℝ) → (ι → ℝ)} {dg : (ι → ℝ) → (ι → ℝ) → (ι → ℝ)}
    (hdg : IsDiscreteGradient V gradV dg) {h : ℝ} (hh : 0 < h) {P : Matrix ι ι ℝ}
    (hP : P.PosSemidef) {xNext xPrev : ι → ℝ}
    (hscheme : xNext = xPrev - h • (P *ᵥ dg xNext xPrev)) :
    V xNext - V xPrev = -h * (dg xNext xPrev ⬝ᵥ (P *ᵥ dg xNext xPrev)) ∧
      V xNext ≤ V xPrev := by
  have hdiff : xNext - xPrev = -h • (P *ᵥ dg xNext xPrev) := by
    conv_lhs => rw [hscheme]
    rw [sub_sub_cancel_left, neg_smul]
  have hchain : V xNext - V xPrev = -h * (dg xNext xPrev ⬝ᵥ (P *ᵥ dg xNext xPrev)) := by
    rw [hdg.2.1 xNext xPrev, hdiff, dotProduct_smul, smul_eq_mul, neg_mul]
  have hquad : 0 ≤ dg xNext xPrev ⬝ᵥ (P *ᵥ dg xNext xPrev) := by
    simpa using hP.dotProduct_mulVec_nonneg (dg xNext xPrev)
  have hle : V xNext - V xPrev ≤ 0 := by
    rw [hchain]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hh.le) hquad
  exact ⟨hchain, sub_nonpos.1 hle⟩

/-- Split vector `(x₁, ..., xᵢ, yᵢ₊₁, ..., yₙ)` used in the Itoh–Abe discrete gradient. -/
def itohAbeSplitVec {ι : Type*} [LinearOrder ι] (x y : ι → ℝ) (i : ι) (j : ι) : ℝ :=
  if j ≤ i then x j else y j

/-- Previous split vector `(x₁, ..., xᵢ₋₁, yᵢ, ..., yₙ)` used in the Itoh–Abe discrete gradient. -/
def itohAbePrevVec {ι : Type*} [LinearOrder ι] (x y : ι → ℝ) (i : ι) (j : ι) : ℝ :=
  if j < i then x j else y j

private lemma itohAbeSplitVec_eq_update {ι : Type*} [LinearOrder ι] [DecidableEq ι]
    (x y : ι → ℝ) (i : ι) :
    itohAbeSplitVec x y i = Function.update (itohAbePrevVec x y i) i (x i) := by
  ext j
  rcases lt_trichotomy j i with hlt | rfl | hgt
  · simp [itohAbeSplitVec, itohAbePrevVec, hlt.le, hlt, hlt.ne]
  · simp [itohAbeSplitVec]
  · simp [itohAbeSplitVec, itohAbePrevVec, not_le.2 hgt, not_lt.2 hgt.le, hgt.ne']

private lemma itohAbePrevVec_eq_update {ι : Type*} [LinearOrder ι] [DecidableEq ι]
    (x y : ι → ℝ) (i : ι) :
    itohAbePrevVec x y i = Function.update (itohAbePrevVec x y i) i (y i) := by
  ext j
  by_cases hj : j = i
  · subst hj; simp [itohAbePrevVec]
  · simp [hj]

/-- Coordinatewise **Itoh–Abe discrete gradient** `\eqref{eq:iadg}` of `f : (ι → ℝ) → ℝ`. -/
noncomputable def itohAbeDG {ι : Type*} [LinearOrder ι] [DecidableEq ι] (f : (ι → ℝ) → ℝ)
    (x y : ι → ℝ) (i : ι) : ℝ :=
  if x i = y i then deriv (fun t : ℝ ↦ f (Function.update (itohAbePrevVec x y i) i t)) (x i)
  else (f (itohAbeSplitVec x y i) - f (itohAbePrevVec x y i)) / (x i - y i)

/-- Telescoping discrete chain rule for `itohAbeDG`: `f x - f y = itohAbeDG f x y ⬝ᵥ (x - y)`. -/
theorem itohAbeDG_chain_rule {ι : Type*} [Fintype ι] [LinearOrder ι] [DecidableEq ι]
    (f : (ι → ℝ) → ℝ) (x y : ι → ℝ) :
    f x - f y = itohAbeDG f x y ⬝ᵥ (x - y) := by
  have hterm : ∀ i : ι,
      itohAbeDG f x y i * (x i - y i) = f (itohAbeSplitVec x y i) - f (itohAbePrevVec x y i) := by
    intro i
    by_cases h : x i = y i
    · have heq : itohAbeSplitVec x y i = itohAbePrevVec x y i := by
        ext j
        by_cases hj : j = i
        · subst hj; simp [itohAbeSplitVec, itohAbePrevVec, h]
        · have hiff : j ≤ i ↔ j < i := le_iff_lt_or_eq.trans (by simp [hj])
          simp [itohAbeSplitVec, itohAbePrevVec, hiff]
      simp [h, heq]
    · simp only [itohAbeDG, h, ↓reduceIte]
      exact div_mul_cancel₀ _ (sub_ne_zero.2 h)
  rw [dotProduct]
  have hsum : ∑ i : ι, itohAbeDG f x y i * (x - y) i =
      ∑ i : ι, (f (itohAbeSplitVec x y i) - f (itohAbePrevVec x y i)) :=
    Finset.sum_congr rfl fun i _ ↦ hterm i
  rw [hsum]
  let e : Fin (Fintype.card ι) ≃o ι := Fintype.orderIsoFinOfCardEq ι rfl
  let v : ℕ → ι → ℝ := fun k j ↦ if (e.symm j : ℕ) < k then x j else y j
  have hv0 : v 0 = y := by ext j; simp [v]
  have hvn : v (Fintype.card ι) = x := by ext j; simp [v, (e.symm j).isLt]
  have hv_prev : ∀ k : Fin (Fintype.card ι), v k = itohAbePrevVec x y (e k) := fun k ↦ by
    ext j
    have hiff : (e.symm j : ℕ) < (k : ℕ) ↔ j < e k := by
      have h1 : (e.symm j : ℕ) < (k : ℕ) ↔ e.symm j < k := Fin.lt_def.symm
      have h2 : e.symm j < k ↔ j < e k := by
        simpa using (e.lt_iff_lt (x := e.symm j) (y := k)).symm
      exact h1.trans h2
    simp [v, itohAbePrevVec, hiff]
  have hv_split : ∀ k : Fin (Fintype.card ι), v (k + 1) = itohAbeSplitVec x y (e k) := fun k ↦ by
    ext j
    have hiff : (e.symm j : ℕ) < (k : ℕ) + 1 ↔ j ≤ e k := by
      have h1 : (e.symm j : ℕ) < (k : ℕ) + 1 ↔ e.symm j ≤ k := Nat.lt_succ_iff
      have h2 : e.symm j ≤ k ↔ j ≤ e k := by
        simpa using (e.le_iff_le (x := e.symm j) (y := k)).symm
      exact h1.trans h2
    simp [v, itohAbeSplitVec, hiff]
  have htele := Finset.sum_range_sub (fun k ↦ f (v k)) (Fintype.card ι)
  rw [hvn, hv0] at htele
  rw [← htele, ← Fin.sum_univ_eq_sum_range]
  refine Fintype.sum_equiv e.toEquiv
    (fun k ↦ f (v (k + 1)) - f (v k))
    (fun i ↦ f (itohAbeSplitVec x y i) - f (itohAbePrevVec x y i)) fun k ↦ ?_
  rw [hv_split k, hv_prev k]
  rfl

private lemma nqpObj_update_eval {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hA : A.IsSymm) (b x : ι → ℝ) (i : ι) (t : ℝ) :
    nqpObj A b (Function.update x i t) =
      nqpObj A b x + (A i i * x i + ∑ j ∈ Finset.univ.erase i, A i j * x j - b i) * (t - x i) +
        (1 / 2 : ℝ) * A i i * (t - x i) ^ 2 := by
  let u : ι → ℝ := Function.update x i t
  have hu_sub : ∀ j : ι, (u - x) j = if j = i then t - x i else 0 := fun j ↦ by
    by_cases hj : j = i
    · subst hj; simp [u]
    · simp [u, hj]
  have h1 : (-b + A *ᵥ x) ⬝ᵥ (u - x) =
      (A i i * x i + (∑ j ∈ Finset.univ.erase i, A i j * x j) - b i) * (t - x i) := by
    rw [dotProduct, Finset.sum_eq_single i]
    · simp only [hu_sub i, ↓reduceIte, Pi.add_apply, Pi.neg_apply, Matrix.mulVec, dotProduct]
      rw [← Finset.add_sum_erase Finset.univ (fun j ↦ A i j * x j) (Finset.mem_univ i)]
      ring
    · intro j _ hji
      simp [hu_sub j, hji]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  have h2 : (u - x) ⬝ᵥ (A *ᵥ (u - x)) = A i i * (t - x i) ^ 2 := by
    have hAu : (A *ᵥ (u - x)) i = A i i * (t - x i) := by
      rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single i]
      · simp [hu_sub i]
      · intro j _ hji
        simp [hu_sub j, hji]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    rw [dotProduct, Finset.sum_eq_single i]
    · simp [hu_sub i, hAu]
      ring
    · intro j _ hji
      simp [hu_sub j, hji]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  rw [nqpObj_def, nqpObj_def]
  have hsub := Optimization.qpObj_sub_eq hA (-b) x u
  rw [h1, h2] at hsub
  linarith

/-- Explicit midpoint formula for the Itoh–Abe discrete gradient of `nqpObj A b` when `A` is
symmetric. -/
theorem itohAbeDG_nqpObj_apply {ι : Type*} [Fintype ι] [LinearOrder ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsSymm) (b x y : ι → ℝ) (i : ι) :
    itohAbeDG (nqpObj A b) x y i =
      (∑ j ∈ Finset.univ.filter (· < i), A i j * x j) +
        A i i * ((x i + y i) / 2) +
        (∑ j ∈ Finset.univ.filter (i < ·), A i j * y j) - b i := by
  let w : ι → ℝ := itohAbePrevVec x y i
  have hwi : w i = y i := by simp [w, itohAbePrevVec]
  have hw_erase :
      (∑ j ∈ Finset.univ.erase i, A i j * w j) =
        ∑ j ∈ Finset.univ.filter (· < i), A i j * x j +
          ∑ j ∈ Finset.univ.filter (i < ·), A i j * y j := by
    have hunion : Finset.univ.erase i =
        Finset.univ.filter (· < i) ∪ Finset.univ.filter (i < ·) := by
      ext j
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
        Finset.mem_filter, true_and, ne_iff_lt_or_gt]
    have hdisj : Disjoint (Finset.univ.filter (· < i)) (Finset.univ.filter (i < ·)) := by
      rw [Finset.disjoint_filter]
      intro j _ hlt hgt
      exact lt_asymm hlt hgt
    rw [hunion, Finset.sum_union hdisj]
    congr 1
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      simp [w, itohAbePrevVec, (Finset.mem_filter.1 hj).2]
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      simp [w, itohAbePrevVec, lt_asymm (Finset.mem_filter.1 hj).2]
  have hpoly : ∀ t : ℝ, nqpObj A b (Function.update w i t) =
      nqpObj A b w + (A i i * y i + ∑ j ∈ Finset.univ.erase i, A i j * w j - b i) * (t - y i) +
        (1 / 2 : ℝ) * A i i * (t - y i) ^ 2 := fun t ↦ by
    simpa [hwi] using nqpObj_update_eval hA b w i t
  by_cases h : x i = y i
  · simp only [itohAbeDG, h, ↓reduceIte]
    change deriv (fun t : ℝ ↦ nqpObj A b (Function.update w i t)) (y i) = _
    have hd : HasDerivAt (fun t : ℝ ↦ nqpObj A b (Function.update w i t))
        (A i i * y i + ∑ j ∈ Finset.univ.erase i, A i j * w j - b i) (y i) := by
      let c₀ : ℝ := nqpObj A b w
      let c₁ : ℝ := A i i * y i + ∑ j ∈ Finset.univ.erase i, A i j * w j - b i
      let c₂ : ℝ := (1 / 2 : ℝ) * A i i
      have hsub1 : HasDerivAt (fun t : ℝ ↦ t - y i) 1 (y i) := by
        simpa using (hasDerivAt_id (y i)).sub_const (y i)
      have hd_poly :
          HasDerivAt (fun t : ℝ ↦ c₀ + c₁ * (t - y i) + c₂ * (t - y i) ^ 2) c₁ (y i) := by
        have h1 := ((hasDerivAt_const (y i) c₀).add (hsub1.const_mul c₁)).add
          (((hsub1.pow 2).const_mul c₂))
        convert h1 using 1
        ring
      have heq_fun : (fun t : ℝ ↦ nqpObj A b (Function.update w i t)) =
          fun t : ℝ ↦ c₀ + c₁ * (t - y i) + c₂ * (t - y i) ^ 2 := by
        ext t; exact hpoly t
      rw [heq_fun]
      exact hd_poly
    rw [hd.deriv, hw_erase, ← h]
    ring
  · simp only [itohAbeDG, h, ↓reduceIte]
    rw [itohAbeSplitVec_eq_update]
    change (nqpObj A b (Function.update w i (x i)) - nqpObj A b w) / (x i - y i) = _
    rw [hpoly (x i)]
    have hnum : nqpObj A b w +
        (A i i * y i + ∑ j ∈ Finset.univ.erase i, A i j * w j - b i) * (x i - y i) +
        (1 / 2 : ℝ) * A i i * (x i - y i) ^ 2 - nqpObj A b w =
        (x i - y i) * (A i i * ((x i + y i) / 2) +
          ∑ j ∈ Finset.univ.erase i, A i j * w j - b i) := by ring
    rw [hnum, mul_div_cancel_left₀ _ (sub_ne_zero.2 h), hw_erase]
    ring

/-- The Itoh–Abe discrete gradient of `nqpObj A b` is a valid `IsDiscreteGradient` for `nqpObj A b`
with gradient `fun x ↦ A *ᵥ x - b` whenever `A.IsSymm`. -/
theorem isDiscreteGradient_itohAbeDG_nqpObj {ι : Type*} [Fintype ι] [LinearOrder ι]
    [DecidableEq ι] {A : Matrix ι ι ℝ} (hA : A.IsSymm) (b : ι → ℝ) :
    IsDiscreteGradient (nqpObj A b) (fun x ↦ A *ᵥ x - b) (itohAbeDG (nqpObj A b)) := by
  refine ⟨continuous_pi fun i ↦ ?_, itohAbeDG_chain_rule (nqpObj A b), fun x ↦ ?_⟩
  · have heq : (fun p : (ι → ℝ) × (ι → ℝ) ↦ Function.uncurry (itohAbeDG (nqpObj A b)) p i) =
        fun p : (ι → ℝ) × (ι → ℝ) ↦
          (∑ j ∈ Finset.univ.filter (· < i), A i j * p.1 j) +
            A i i * ((p.1 i + p.2 i) / 2) +
            (∑ j ∈ Finset.univ.filter (i < ·), A i j * p.2 j) - b i := by
      ext p; exact itohAbeDG_nqpObj_apply hA b p.1 p.2 i
    rw [heq]
    exact (((continuous_finsetSum _ fun j _ ↦
      continuous_const.mul ((continuous_apply j).comp continuous_fst)).add
      (continuous_const.mul (((continuous_apply i).comp continuous_fst |>.add
        ((continuous_apply i).comp continuous_snd)).div_const 2))).add
      (continuous_finsetSum _ fun j _ ↦
        continuous_const.mul ((continuous_apply j).comp continuous_snd))).sub continuous_const
  · ext i
    rw [itohAbeDG_nqpObj_apply hA b x x i]
    have hmid : A i i * ((x i + x i) / 2) = A i i * x i := by ring
    have hsplit : (∑ j ∈ Finset.univ.filter (· < i), A i j * x j) + A i i * x i +
        (∑ j ∈ Finset.univ.filter (i < ·), A i j * x j) = (A *ᵥ x) i := by
      have hunion : Finset.univ.erase i =
          Finset.univ.filter (· < i) ∪ Finset.univ.filter (i < ·) := by
        ext j
        simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
          Finset.mem_filter, true_and, ne_iff_lt_or_gt]
      have hdisj : Disjoint (Finset.univ.filter (· < i)) (Finset.univ.filter (i < ·)) := by
        rw [Finset.disjoint_filter]
        intro j _ hlt hgt
        exact lt_asymm hlt hgt
      rw [Matrix.mulVec, dotProduct, ← Finset.add_sum_erase Finset.univ (fun j ↦ A i j * x j)
        (Finset.mem_univ i), hunion, Finset.sum_union hdisj]
      ring
    dsimp only
    rw [hmid, Pi.sub_apply, ← hsplit]

/-- **Miyatake–Sogabe (2018) SOR / Itoh–Abe Equivalence Theorem**: when `A` is symmetric with
nonzero diagonal entries, `ω ≠ 0`, `ω ≠ 2`, and `h = 2 * ω / (2 - ω)`, the Itoh–Abe discrete
gradient scheme `\eqref{eq:iadg1}`/`\eqref{eq:iadg2}` with preconditioner `P = (A.diagPart)⁻¹`
is uniquely solved by `sorStep A b ω xPrev`. -/
theorem itohAbeSOR_step_iff {ι : Type*} [Fintype ι] [LinearOrder ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsSymm) (hdiag : ∀ i, A i i ≠ 0) (b : ι → ℝ)
    {ω : ℝ} (hω0 : ω ≠ 0) (hω2 : ω ≠ 2) (xNext xPrev : ι → ℝ) :
    let h : ℝ := 2 * ω / (2 - ω)
    xNext = xPrev - h • (A.diagPart⁻¹ *ᵥ itohAbeDG (nqpObj A b) xNext xPrev) ↔
      xNext = sorStep A b ω xPrev := by
  intro h
  have h2ω : 2 - ω ≠ 0 := sub_ne_zero.2 hω2.symm
  have h_add2 : 1 + h / 2 = 2 / (2 - ω) := by
    simp only [h]
    field_simp [h2ω]
    ring
  have h_add2_ne : 1 + h / 2 ≠ 0 := by
    rw [h_add2]
    exact div_ne_zero two_ne_zero h2ω
  have h2h : 2 + h ≠ 0 := by
    intro h0
    apply h_add2_ne
    linarith
  have hdiag_inv : ∀ v : ι → ℝ, ∀ i : ι, (A.diagPart⁻¹ *ᵥ v) i = v i / A i i := by
    have hinv : A.diagPart⁻¹ = Matrix.diagonal (fun i : ι ↦ (A i i)⁻¹) :=
      Matrix.inv_eq_right_inv (by
        rw [Matrix.diagPart_def, Matrix.diagonal_mul_diagonal]
        ext i j
        by_cases hij : i = j
        · subst hij; simp [mul_inv_cancel₀ (hdiag i)]
        · simp [hij])
    intro v i
    rw [hinv, Matrix.mulVec_diagonal, div_eq_inv_mul]
  have hcoord : ∀ i : ι,
      xNext i = xPrev i - h * (itohAbeDG (nqpObj A b) xNext xPrev i / A i i) ↔
      xNext i = (1 - ω) * xPrev i + (ω / A i i) *
        (b i - ∑ j ∈ Finset.univ.filter (· < i), A i j * xNext j -
          ∑ j ∈ Finset.univ.filter (i < ·), A i j * xPrev j) := fun i ↦ by
    rw [itohAbeDG_nqpObj_apply hA b xNext xPrev i]
    have hii : A i i ≠ 0 := hdiag i
    have hω_eq : ω = h / (1 + h / 2) := by
      simp only [h]
      field_simp [h2ω]
      ring
    have h1ω_eq : 1 - ω = (1 - h / 2) / (1 + h / 2) := by
      rw [hω_eq]
      field_simp [h_add2_ne, h2h]
      ring
    set Slt := ∑ j ∈ Finset.univ.filter (· < i), A i j * xNext j
    set Sgt := ∑ j ∈ Finset.univ.filter (i < ·), A i j * xPrev j
    constructor
    · intro heq
      have hmul : (1 + h / 2) * xNext i =
          (1 - h / 2) * xPrev i + (h / A i i) * (b i - Slt - Sgt) := by
        have hstep : A i i * (xNext i - xPrev i) =
            -h * (Slt + A i i * ((xNext i + xPrev i) / 2) + Sgt - b i) := by
          have h1 := congrArg (A i i * ·) heq
          have h2 : A i i * (xPrev i - h * ((Slt + A i i * ((xNext i + xPrev i) / 2) +
              Sgt - b i) / A i i)) =
              A i i * xPrev i - h * (Slt + A i i * ((xNext i + xPrev i) / 2) + Sgt - b i) := by
            field_simp [hii]
          linarith
        have h3 : A i i * ((1 + h / 2) * xNext i) =
            A i i * ((1 - h / 2) * xPrev i) + h * (b i - Slt - Sgt) := by linarith
        have h4 := congrArg (· / A i i) h3
        field_simp [hii] at h4 ⊢
        linarith
      calc xNext i = ((1 + h / 2) * xNext i) / (1 + h / 2) := by field_simp [h_add2_ne, h2h]
        _ = ((1 - h / 2) * xPrev i + (h / A i i) * (b i - Slt - Sgt)) / (1 + h / 2) := by
            rw [hmul]
        _ = (1 - ω) * xPrev i + (ω / A i i) * (b i - Slt - Sgt) := by
            rw [h1ω_eq, hω_eq]
            field_simp [h_add2_ne, h2h, hii]
    · intro heq
      have hmul : (1 + h / 2) * xNext i =
          (1 - h / 2) * xPrev i + (h / A i i) * (b i - Slt - Sgt) := by
        rw [heq, h1ω_eq, hω_eq]
        field_simp [h_add2_ne, h2h, hii]
      field_simp [hii] at hmul ⊢
      linarith
  constructor
  · intro heq
    have hc : ∀ i : ι, xNext i = (1 - ω) * xPrev i + (ω / A i i) *
        (b i - ∑ j ∈ Finset.univ.filter (· < i), A i j * xNext j -
          ∑ j ∈ Finset.univ.filter (i < ·), A i j * xPrev j) := fun i ↦ by
      have hi := congrFun heq i
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hdiag_inv] at hi
      exact (hcoord i).1 hi
    ext i
    have hwf : ∀ i : ι, xNext i = sorStep A b ω xPrev i := by
      intro i
      induction i using WellFoundedLT.induction with
      | ind i ih =>
        have hsum_lt : ∑ j ∈ Finset.univ.filter (· < i), A i j * xNext j =
            ∑ j ∈ Finset.univ.filter (· < i), A i j * sorStep A b ω xPrev j :=
          Finset.sum_congr rfl fun j hj ↦ by rw [ih j (Finset.mem_filter.1 hj).2]
        rw [hc i, hsum_lt, sorStep_apply]
    exact hwf i
  · intro heq
    subst heq
    ext i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hdiag_inv]
    exact (hcoord i).2 (sorStep_apply A b ω xPrev i)

end DiscreteGradientTheory

/-! ### Naive Post-Projected SOR and Algorithms 3, 4, and 5 -/

section Algorithms

/-- Naive post-projected SOR step `\eqref{naive:psor}` (Remark 1): executes a full unprojected SOR
sweep first and applies nonnegative projection `max · 0` afterwards. -/
noncomputable def naivePsorStep {ι : Type*} [Fintype ι] [LinearOrder ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (b : ι → ℝ) (ω : ℝ) (x : ι → ℝ) (i : ι) : ℝ :=
  max (sorStep A b ω x i) 0

/-- Trajectory generated by iterating `naivePsorStep`. -/
noncomputable def naivePsorIter {ι : Type*} [Fintype ι] [LinearOrder ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (b : ι → ℝ) (ω : ℝ) (x₀ : ι → ℝ) (k : ℕ) : ι → ℝ :=
  (naivePsorStep A b ω)^[k] x₀

@[simp]
theorem naivePsorIter_zero {ι : Type*} [Fintype ι] [LinearOrder ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (b : ι → ℝ) (ω : ℝ) (x₀ : ι → ℝ) :
    naivePsorIter A b ω x₀ 0 = x₀ := rfl

@[simp]
theorem naivePsorIter_succ {ι : Type*} [Fintype ι] [LinearOrder ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (b : ι → ℝ) (ω : ℝ) (x₀ : ι → ℝ) (k : ℕ) :
    naivePsorIter A b ω x₀ (k + 1) = naivePsorStep A b ω (naivePsorIter A b ω x₀ k) :=
  Function.iterate_succ_apply' (naivePsorStep A b ω) k x₀

/-- Matrix-splitting formula `\eqref{naive:psor}`: `naivePsorStep A b ω x i` equals
`max ((Matrix.splittingStep (A.sorM ω) (A.sorN ω) b x) i) 0`. -/
theorem naivePsorStep_eq_max_splittingStep {ι : Type*} [Fintype ι] [LinearOrder ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hdiag : ∀ i, A i i ≠ 0) (b : ι → ℝ) {ω : ℝ} (hω : ω ≠ 0)
    (x : ι → ℝ) (i : ι) :
    naivePsorStep A b ω x i = max (Matrix.splittingStep (A.sorM ω) (A.sorN ω) b x i) 0 := by
  rw [naivePsorStep, sorStep_eq_splittingStep hdiag b hω x]

/-- Armijo sufficient-decrease condition `\eqref{armijo}` between consecutive iterates
`xPrev` and `xNext`. -/
def wolfeArmijoCond {ι : Type*} [Fintype ι] (V : (ι → ℝ) → ℝ) (gradV : (ι → ℝ) → (ι → ℝ))
    (c₁ : ℝ) (xPrev xNext : ι → ℝ) : Prop :=
  V xNext ≤ V xPrev + c₁ * (gradV xPrev ⬝ᵥ (xNext - xPrev))

/-- Weak Wolfe curvature condition `\eqref{wolfe}` between consecutive iterates `xPrev` and
`xNext`. -/
def wolfeCurvatureCond {ι : Type*} [Fintype ι] (gradV : (ι → ℝ) → (ι → ℝ)) (c₂ : ℝ)
    (xPrev xNext : ι → ℝ) : Prop :=
  c₂ * (gradV xPrev ⬝ᵥ (xNext - xPrev)) ≤ gradV xNext ⬝ᵥ (xNext - xPrev)

/-- Definitional unfolding of `wolfeArmijoCond`. -/
theorem wolfeArmijoCond_def {ι : Type*} [Fintype ι] (V : (ι → ℝ) → ℝ)
    (gradV : (ι → ℝ) → (ι → ℝ)) (c₁ : ℝ) (xPrev xNext : ι → ℝ) :
    wolfeArmijoCond V gradV c₁ xPrev xNext =
      (V xNext ≤ V xPrev + c₁ * (gradV xPrev ⬝ᵥ (xNext - xPrev))) := rfl

/-- Definitional unfolding of `wolfeCurvatureCond`. -/
theorem wolfeCurvatureCond_def {ι : Type*} [Fintype ι] (gradV : (ι → ℝ) → (ι → ℝ)) (c₂ : ℝ)
    (xPrev xNext : ι → ℝ) :
    wolfeCurvatureCond gradV c₂ xPrev xNext =
      (c₂ * (gradV xPrev ⬝ᵥ (xNext - xPrev)) ≤ gradV xNext ⬝ᵥ (xNext - xPrev)) := rfl

private lemma hasDerivAt_nqpObj_line {ι : Type*} [Fintype ι] {A : Matrix ι ι ℝ} (hA : A.IsSymm)
    (b xPrev d : ι → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ nqpObj A b (xPrev + s • d))
      ((A *ᵥ (xPrev + t • d) - b) ⬝ᵥ d) t := by
  have heq : (fun s : ℝ ↦ nqpObj A b (xPrev + s • d)) =
      fun s : ℝ ↦ nqpObj A b xPrev + s * ((A *ᵥ xPrev - b) ⬝ᵥ d) +
        (1 / 2 : ℝ) * s ^ 2 * (d ⬝ᵥ (A *ᵥ d)) := by
    ext s
    have hadd := Optimization.qpObj_add hA (-b) xPrev (s • d)
    change nqpObj A b (xPrev + s • d) = _
    rw [nqpObj_def, hadd, ← nqpObj_def, dotProduct_smul, mulVec_smul, smul_dotProduct,
      dotProduct_smul]
    have hgrad : (-b + A *ᵥ xPrev) ⬝ᵥ d = (A *ᵥ xPrev - b) ⬝ᵥ d := by
      congr 1; ext i; simp [sub_eq_add_neg, add_comm]
    rw [hgrad]
    simp only [smul_eq_mul]
    ring
  rw [heq]
  have hd : HasDerivAt (fun s : ℝ ↦ nqpObj A b xPrev + s * ((A *ᵥ xPrev - b) ⬝ᵥ d) +
      (1 / 2 : ℝ) * s ^ 2 * (d ⬝ᵥ (A *ᵥ d)))
      ((A *ᵥ xPrev - b) ⬝ᵥ d + t * (d ⬝ᵥ (A *ᵥ d))) t := by
    have h1 := ((hasDerivAt_const t (nqpObj A b xPrev)).add
      ((hasDerivAt_id t).mul_const ((A *ᵥ xPrev - b) ⬝ᵥ d))).add
      (((hasDerivAt_pow 2 t).const_mul (1 / 2 : ℝ)).mul_const (d ⬝ᵥ (A *ᵥ d)))
    have hfun : (fun s : ℝ ↦ nqpObj A b xPrev + s * ((A *ᵥ xPrev - b) ⬝ᵥ d) +
        (1 / 2 : ℝ) * s ^ 2 * (d ⬝ᵥ (A *ᵥ d))) =
        ((fun _ ↦ nqpObj A b xPrev) + fun y ↦ id y * ((A *ᵥ xPrev - b) ⬝ᵥ d)) +
          fun y ↦ (1 / 2 : ℝ) * y ^ 2 * (d ⬝ᵥ (A *ᵥ d)) := by
      ext s; simp only [Pi.add_apply, id_eq]
    rw [hfun]
    convert h1 using 1
    ring
  have hslope : (A *ᵥ xPrev - b) ⬝ᵥ d + t * (d ⬝ᵥ (A *ᵥ d)) =
      (A *ᵥ (xPrev + t • d) - b) ⬝ᵥ d := by
    rw [Matrix.mulVec_add, Matrix.mulVec_smul]
    have hsub : A *ᵥ xPrev + t • (A *ᵥ d) - b = (A *ᵥ xPrev - b) + t • (A *ᵥ d) := by
      ext i; simp; ring
    rw [hsub, add_dotProduct, smul_dotProduct, smul_eq_mul, dotProduct_comm (A *ᵥ d) d]
  exact hslope ▸ hd

/-- Bridge between `\eqref{armijo}` (`wolfeArmijoCond`) for `nqpObj A b` and
`Optimization.SatisfiesArmijo` along the discrete ray `t ↦ nqpObj A b (xPrev + t • (xNext - xPrev))`
at unit step `α = 1`. -/
theorem wolfeArmijoCond_iff_satisfiesArmijo {ι : Type*} [Fintype ι] {A : Matrix ι ι ℝ}
    (hA : A.IsSymm) (b : ι → ℝ) (c₁ : ℝ) (xPrev xNext : ι → ℝ) :
    wolfeArmijoCond (nqpObj A b) (fun x ↦ A *ᵥ x - b) c₁ xPrev xNext ↔
      Optimization.SatisfiesArmijo
        (fun t : ℝ ↦ nqpObj A b (xPrev + t • (xNext - xPrev))) c₁ 1 := by
  have hd0 := hasDerivAt_nqpObj_line hA b xPrev (xNext - xPrev) 0
  simp only [zero_smul, add_zero] at hd0
  rw [wolfeArmijoCond_def, Optimization.satisfiesArmijo_iff_of_hasDerivAt hd0]
  simp

/-- Bridge between `\eqref{wolfe}` (`wolfeCurvatureCond`) for `nqpObj A b` and
`Optimization.SatisfiesWeakWolfe` along `t ↦ nqpObj A b (xPrev + t • (xNext - xPrev))` at
`α = 1`. -/
theorem wolfeCurvatureCond_iff_satisfiesWeakWolfe {ι : Type*} [Fintype ι] {A : Matrix ι ι ℝ}
    (hA : A.IsSymm) (b : ι → ℝ) (c₁ c₂ : ℝ) (xPrev xNext : ι → ℝ) :
    (wolfeArmijoCond (nqpObj A b) (fun x ↦ A *ᵥ x - b) c₁ xPrev xNext ∧
        wolfeCurvatureCond (fun x ↦ A *ᵥ x - b) c₂ xPrev xNext) ↔
      Optimization.SatisfiesWeakWolfe
        (fun t : ℝ ↦ nqpObj A b (xPrev + t • (xNext - xPrev))) c₁ c₂ 1 := by
  have hd0 := hasDerivAt_nqpObj_line hA b xPrev (xNext - xPrev) 0
  have hd1 := hasDerivAt_nqpObj_line hA b xPrev (xNext - xPrev) 1
  simp only [zero_smul, add_zero, one_smul, add_sub_cancel] at hd0 hd1
  rw [wolfeArmijoCond_def, wolfeCurvatureCond_def,
    Optimization.satisfiesWeakWolfe_iff_of_hasDerivAt hd0 hd1]
  simp

/-- Raw step-size update `h^(k+1)` of Algorithm 3 from `(h, xPrev, xNext)`
before the `(ε_ω, M_ω)` safeguard reset. -/
noncomputable def wolfeRawNextH {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) (b : ι → ℝ)
    (c₁ c₂ lam₁ lam₂ rho h : ℝ) (xPrev xNext : ι → ℝ) : ℝ := by
  classical
  exact if wolfeArmijoCond (nqpObj A b) (fun x ↦ A *ᵥ x - b) c₁ xPrev xNext then
    if wolfeCurvatureCond (fun x ↦ A *ᵥ x - b) c₂ xPrev xNext then lam₁ * h else lam₂ * h
  else rho * h

/-- Safeguarded `(h^(k+1), ω^(k+1))` update of Algorithm 3: maps
`hRaw ↦ 2 * hRaw / (2 + hRaw)` and resets to `(2, 1)` whenever `ωRaw ∉ (ε_ω, M_ω)`. -/
noncomputable def wolfeSafeguard (ε_ω M_ω hRaw : ℝ) : ℝ × ℝ :=
  let ωRaw := 2 * hRaw / (2 + hRaw)
  if ε_ω < ωRaw ∧ ωRaw < M_ω then (hRaw, ωRaw) else (2, 1)

/-- Full recursive state `(x^(k), h^(k), ω^(k))` of Algorithm 3,
initialized at `(x₀, 2, 1)`. -/
noncomputable def wolfeApsorState {ι : Type*} [Fintype ι] [LinearOrder ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (b : ι → ℝ) (ε_ω M_ω c₁ c₂ lam₁ lam₂ rho : ℝ)
    (x₀ : ι → ℝ) : ℕ → (ι → ℝ) × ℝ × ℝ
  | 0 => (x₀, 2, 1)
  | k + 1 =>
    let st := wolfeApsorState A b ε_ω M_ω c₁ c₂ lam₁ lam₂ rho x₀ k
    let xNext := psorStep A b st.2.2 st.1
    let hRaw := wolfeRawNextH A b c₁ c₂ lam₁ lam₂ rho st.2.1 st.1 xNext
    (xNext, wolfeSafeguard ε_ω M_ω hRaw)

/-- Vector iterate `x^(k)` generated by Algorithm 3. -/
noncomputable def wolfeApsorIter {ι : Type*} [Fintype ι] [LinearOrder ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (b : ι → ℝ) (ε_ω M_ω c₁ c₂ lam₁ lam₂ rho : ℝ)
    (x₀ : ι → ℝ) (k : ℕ) : ι → ℝ :=
  (wolfeApsorState A b ε_ω M_ω c₁ c₂ lam₁ lam₂ rho x₀ k).1

/-- Step-size sequence `h^(k)` generated by Algorithm 3. -/
noncomputable def wolfeApsorH {ι : Type*} [Fintype ι] [LinearOrder ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (b : ι → ℝ) (ε_ω M_ω c₁ c₂ lam₁ lam₂ rho : ℝ)
    (x₀ : ι → ℝ) (k : ℕ) : ℝ :=
  (wolfeApsorState A b ε_ω M_ω c₁ c₂ lam₁ lam₂ rho x₀ k).2.1

/-- Relaxation sequence `ω^(k)` generated by Algorithm 3. -/
noncomputable def wolfeApsorOmega {ι : Type*} [Fintype ι] [LinearOrder ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (b : ι → ℝ) (ε_ω M_ω c₁ c₂ lam₁ lam₂ rho : ℝ)
    (x₀ : ι → ℝ) (k : ℕ) : ℝ :=
  (wolfeApsorState A b ε_ω M_ω c₁ c₂ lam₁ lam₂ rho x₀ k).2.2

/-- Exact bridge showing `wolfeApsorIter` equals `apsorIter` driven by `wolfeApsorOmega`. -/
theorem wolfeApsorIter_eq_apsorIter {ι : Type*} [Fintype ι] [LinearOrder ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (b : ι → ℝ) (ε_ω M_ω c₁ c₂ lam₁ lam₂ rho : ℝ)
    (x₀ : ι → ℝ) (k : ℕ) :
    wolfeApsorIter A b ε_ω M_ω c₁ c₂ lam₁ lam₂ rho x₀ k =
      apsorIter A b (wolfeApsorOmega A b ε_ω M_ω c₁ c₂ lam₁ lam₂ rho x₀) x₀ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change psorStep A b
        (wolfeApsorOmega A b ε_ω M_ω c₁ c₂ lam₁ lam₂ rho x₀ k)
        (wolfeApsorIter A b ε_ω M_ω c₁ c₂ lam₁ lam₂ rho x₀ k) =
      psorStep A b
        (wolfeApsorOmega A b ε_ω M_ω c₁ c₂ lam₁ lam₂ rho x₀ k)
        (apsorIter A b (wolfeApsorOmega A b ε_ω M_ω c₁ c₂ lam₁ lam₂ rho x₀) x₀ k)
    rw [ih]

/-- Default Wolfe parameter tuple `(0.89, 0.95, 1.15, 1.4, 0.85)` used in Section 3.2. -/
noncomputable def defaultWolfeParams : ℝ × ℝ × ℝ × ℝ × ℝ :=
  (0.89, 0.95, 1.15, 1.4, 0.85)

/-- Log-decrement `d^(k) = log₁₀ ‖x^(k) - x^(k-1)‖₂` of Section 3.3 (Algorithm 4). Intended on
indices `1 ≤ k` with `x k ≠ x (k - 1)` (`alg4Decrement x 0 = 0` matches the `d^{(-1)} = 0`
sentinel in Algorithm 4 line 1). -/
noncomputable def alg4Decrement {ι : Type*} [Fintype ι] (x : ℕ → ι → ℝ) (k : ℕ) : ℝ :=
  Real.logb 10 ‖WithLp.toLp 2 (x k - x (k - 1))‖

/-- First difference `s^(k) = d^(k) - d^(k-1)` of the log-decrement sequence (intended for
`2 ≤ k` with distinct consecutive iterates). -/
noncomputable def alg4Slope {ι : Type*} [Fintype ι] (x : ℕ → ι → ℝ) (k : ℕ) : ℝ :=
  alg4Decrement x k - alg4Decrement x (k - 1)

/-- Moving average `\overline{s}_m^(k) = (1 / m) (d^(k) - d^(k - m))` in Algorithm 4 (intended
for `0 < m` and `m + 1 ≤ k`). -/
noncomputable def alg4MeanSlope {ι : Type*} [Fintype ι] (x : ℕ → ι → ℝ) (m k : ℕ) : ℝ :=
  (1 / (m : ℝ)) * (alg4Decrement x k - alg4Decrement x (k - m))

/-- Moving average `\overline{ω}_m^(k) = (1 / (m + 1)) ∑_{j=1}^{m+1} ω^(k - j)` in Algorithm 4
(intended for `m + 1 ≤ k`). -/
noncomputable def alg4MeanOmega (ω : ℕ → ℝ) (m k : ℕ) : ℝ :=
  (1 / ((m + 1 : ℕ) : ℝ)) * ∑ j ∈ Finset.range (m + 1), ω (k - 1 - j)

/-- Moving average `\overline{h}_m^(k) = (1 / (m + 1)) ∑_{j=1}^{m+1} h^(k - j)` in Algorithm 4
(intended for `m + 1 ≤ k`). -/
noncomputable def alg4MeanH (h : ℕ → ℝ) (m k : ℕ) : ℝ :=
  (1 / ((m + 1 : ℕ) : ℝ)) * ∑ j ∈ Finset.range (m + 1), h (k - 1 - j)

/-- Relaxation schedule that freezes `ω` to `\overline{ω}_m^(kFreeze)` from step `kFreeze`
onward. -/
noncomputable def alg4FreezeSchedule (ω : ℕ → ℝ) (m kFreeze k : ℕ) : ℝ :=
  if k < kFreeze then ω k else alg4MeanOmega ω m kFreeze

/-- Warmup completion condition for Algorithm 4 (`\label{algo:asor3}`, `draft_nqp.tex:698`):
`1 ≤ l`, consecutive iterates are distinct (`x l ≠ x (l - 1)` so `Real.logb 10` is non-degenerate),
and `alg4Decrement x l < -2` (equivalently `‖x l - x (l - 1)‖₂ < 10⁻²`). -/
def alg4WarmupCond {ι : Type*} [Fintype ι] (x : ℕ → ι → ℝ) (l : ℕ) : Prop :=
  1 ≤ l ∧ x l ≠ x (l - 1) ∧ alg4Decrement x l < -2

/-- Algorithm 4 freezing trigger predicate `\eqref{cond:meand}` (`draft_nqp.tex:680–698`) at
candidate step `k`: `0 < m`, warmup has completed at some step `l'` followed by `m + 1` further
steps (`l' + (m + 1) ≤ k`, ensuring `m + 2 ≤ k` and zero `ℕ` subtraction clamping), and the
moving-average slope strictly increases (`alg4MeanSlope x m (k - 1) < alg4MeanSlope x m k`).
(This models the prose condition `\eqref{cond:meand}`; note that the printed pseudocode box at
`draft_nqp.tex:719–728` reverses the `WHILE` inequality at `L719`, prints `ω = ω^{(k+1)}` at
`L722`, and omits `k = k + 1` in `L723–728`.) -/
def alg4TriggerCond {ι : Type*} [Fintype ι] (x : ℕ → ι → ℝ) (m k : ℕ) : Prop :=
  0 < m ∧ (∃ l', alg4WarmupCond x l' ∧ l' + (m + 1) ≤ k) ∧
    alg4MeanSlope x m (k - 1) < alg4MeanSlope x m k

/-- Triggered Algorithm 4 relaxation schedule generated from an unfrozen schedule `ω` and its
associated trajectory `x`: freezes `ω` via `alg4FreezeSchedule ω m kFreeze` at the earliest
trigger step `kFreeze` satisfying `alg4TriggerCond x m kFreeze`, or keeps `ω` if the trigger
never fires. -/
noncomputable def alg4TriggeredOmega {ι : Type*} [Fintype ι] (ω : ℕ → ℝ) (x : ℕ → ι → ℝ)
    (m : ℕ) : ℕ → ℝ := by
  classical
  exact if h : ∃ k, alg4TriggerCond x m k then alg4FreezeSchedule ω m (Nat.find h) else ω

/-- Triggered Algorithm 4 trajectory obtained by driving `apsorIter` with
`alg4TriggeredOmega` computed on the unfrozen base trajectory `apsorIter A b ω x₀`. -/
noncomputable def alg4TriggeredIter {ι : Type*} [Fintype ι] [LinearOrder ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (b : ι → ℝ) (ω : ℕ → ℝ) (x₀ : ι → ℝ) (m : ℕ) : ℕ → ι → ℝ :=
  apsorIter A b (alg4TriggeredOmega ω (apsorIter A b ω x₀) m) x₀

/-- Shifted Hessian `A + σ • 1` used in pseudo-regularization
(Algorithm 5). -/
def shiftedMatrix {ι : Type*} [DecidableEq ι] (A : Matrix ι ι ℝ) (σ : ℝ) :
    Matrix ι ι ℝ :=
  A + σ • (1 : Matrix ι ι ℝ)

/-- Two-stage pseudo-regularized APSOR trajectory (Algorithm 5): solves
`K` steps on the shifted matrix `shiftedMatrix A σ` to warm-start `apsorIter` on `A`. -/
noncomputable def alg5Iter {ι : Type*} [Fintype ι] [LinearOrder ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (b : ι → ℝ) (σ : ℝ) (ωShift ωMain : ℕ → ℝ) (x₀ : ι → ℝ)
    (K k : ℕ) : ι → ℝ :=
  let xWarm := apsorIter (shiftedMatrix A σ) b ωShift x₀ K
  apsorIter A b ωMain xWarm k

/-- Definitional unfolding of `wolfeRawNextH`. -/
theorem wolfeRawNextH_def {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) (b : ι → ℝ)
    (c₁ c₂ lam₁ lam₂ rho h : ℝ) (xPrev xNext : ι → ℝ) :
    wolfeRawNextH A b c₁ c₂ lam₁ lam₂ rho h xPrev xNext =
      @ite ℝ (wolfeArmijoCond (nqpObj A b) (fun x ↦ A *ᵥ x - b) c₁ xPrev xNext)
        (Classical.propDecidable _)
        (@ite ℝ (wolfeCurvatureCond (fun x ↦ A *ᵥ x - b) c₂ xPrev xNext)
          (Classical.propDecidable _) (lam₁ * h) (lam₂ * h))
        (rho * h) := rfl

/-- Definitional unfolding of `wolfeSafeguard`. -/
theorem wolfeSafeguard_def (ε_ω M_ω hRaw : ℝ) :
    wolfeSafeguard ε_ω M_ω hRaw =
      let ωRaw := 2 * hRaw / (2 + hRaw)
      if ε_ω < ωRaw ∧ ωRaw < M_ω then (hRaw, ωRaw) else (2, 1) := rfl

/-- Base-case evaluation of `wolfeApsorState`. -/
@[simp]
theorem wolfeApsorState_zero {ι : Type*} [Fintype ι] [LinearOrder ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (b : ι → ℝ) (ε_ω M_ω c₁ c₂ lam₁ lam₂ rho : ℝ) (x₀ : ι → ℝ) :
    wolfeApsorState A b ε_ω M_ω c₁ c₂ lam₁ lam₂ rho x₀ 0 = (x₀, 2, 1) := rfl

/-- Step recurrence for `wolfeApsorState`. -/
theorem wolfeApsorState_succ {ι : Type*} [Fintype ι] [LinearOrder ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (b : ι → ℝ) (ε_ω M_ω c₁ c₂ lam₁ lam₂ rho : ℝ) (x₀ : ι → ℝ)
    (k : ℕ) :
    wolfeApsorState A b ε_ω M_ω c₁ c₂ lam₁ lam₂ rho x₀ (k + 1) =
      let st := wolfeApsorState A b ε_ω M_ω c₁ c₂ lam₁ lam₂ rho x₀ k
      let xNext := psorStep A b st.2.2 st.1
      let hRaw := wolfeRawNextH A b c₁ c₂ lam₁ lam₂ rho st.2.1 st.1 xNext
      (xNext, wolfeSafeguard ε_ω M_ω hRaw) := rfl

/-- Definitional unfolding of `wolfeApsorIter`. -/
theorem wolfeApsorIter_def {ι : Type*} [Fintype ι] [LinearOrder ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (b : ι → ℝ) (ε_ω M_ω c₁ c₂ lam₁ lam₂ rho : ℝ) (x₀ : ι → ℝ)
    (k : ℕ) :
    wolfeApsorIter A b ε_ω M_ω c₁ c₂ lam₁ lam₂ rho x₀ k =
      (wolfeApsorState A b ε_ω M_ω c₁ c₂ lam₁ lam₂ rho x₀ k).1 := rfl

/-- Definitional unfolding of `wolfeApsorH`. -/
theorem wolfeApsorH_def {ι : Type*} [Fintype ι] [LinearOrder ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (b : ι → ℝ) (ε_ω M_ω c₁ c₂ lam₁ lam₂ rho : ℝ) (x₀ : ι → ℝ)
    (k : ℕ) :
    wolfeApsorH A b ε_ω M_ω c₁ c₂ lam₁ lam₂ rho x₀ k =
      (wolfeApsorState A b ε_ω M_ω c₁ c₂ lam₁ lam₂ rho x₀ k).2.1 := rfl

/-- Definitional unfolding of `wolfeApsorOmega`. -/
theorem wolfeApsorOmega_def {ι : Type*} [Fintype ι] [LinearOrder ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (b : ι → ℝ) (ε_ω M_ω c₁ c₂ lam₁ lam₂ rho : ℝ) (x₀ : ι → ℝ)
    (k : ℕ) :
    wolfeApsorOmega A b ε_ω M_ω c₁ c₂ lam₁ lam₂ rho x₀ k =
      (wolfeApsorState A b ε_ω M_ω c₁ c₂ lam₁ lam₂ rho x₀ k).2.2 := rfl

/-- Definitional unfolding of `defaultWolfeParams`. -/
theorem defaultWolfeParams_def :
    defaultWolfeParams = ((0.89 : ℝ), (0.95 : ℝ), (1.15 : ℝ), (1.4 : ℝ), (0.85 : ℝ)) := rfl

/-- Definitional unfolding of `alg4Decrement`. -/
theorem alg4Decrement_def {ι : Type*} [Fintype ι] (x : ℕ → ι → ℝ) (k : ℕ) :
    alg4Decrement x k = Real.logb 10 ‖WithLp.toLp 2 (x k - x (k - 1))‖ := rfl

/-- Definitional unfolding of `alg4Slope`. -/
theorem alg4Slope_def {ι : Type*} [Fintype ι] (x : ℕ → ι → ℝ) (k : ℕ) :
    alg4Slope x k = alg4Decrement x k - alg4Decrement x (k - 1) := rfl

/-- Definitional unfolding of `alg4MeanSlope`. -/
theorem alg4MeanSlope_def {ι : Type*} [Fintype ι] (x : ℕ → ι → ℝ) (m k : ℕ) :
    alg4MeanSlope x m k = (1 / (m : ℝ)) * (alg4Decrement x k - alg4Decrement x (k - m)) := rfl

/-- Definitional unfolding of `alg4MeanOmega`. -/
theorem alg4MeanOmega_def (ω : ℕ → ℝ) (m k : ℕ) :
    alg4MeanOmega ω m k = (1 / ((m + 1 : ℕ) : ℝ)) * ∑ j ∈ Finset.range (m + 1), ω (k - 1 - j) :=
  rfl

/-- Definitional unfolding of `alg4MeanH`. -/
theorem alg4MeanH_def (h : ℕ → ℝ) (m k : ℕ) :
    alg4MeanH h m k = (1 / ((m + 1 : ℕ) : ℝ)) * ∑ j ∈ Finset.range (m + 1), h (k - 1 - j) := rfl

/-- Definitional unfolding of `alg4FreezeSchedule`. -/
theorem alg4FreezeSchedule_def (ω : ℕ → ℝ) (m kFreeze k : ℕ) :
    alg4FreezeSchedule ω m kFreeze k =
      if k < kFreeze then ω k else alg4MeanOmega ω m kFreeze := rfl

/-- Definitional unfolding of `alg4WarmupCond`. -/
theorem alg4WarmupCond_def {ι : Type*} [Fintype ι] (x : ℕ → ι → ℝ) (l : ℕ) :
    alg4WarmupCond x l = (1 ≤ l ∧ x l ≠ x (l - 1) ∧ alg4Decrement x l < -2) := rfl

/-- Definitional unfolding of `alg4TriggerCond`. -/
theorem alg4TriggerCond_def {ι : Type*} [Fintype ι] (x : ℕ → ι → ℝ) (m k : ℕ) :
    alg4TriggerCond x m k =
      (0 < m ∧ (∃ l', alg4WarmupCond x l' ∧ l' + (m + 1) ≤ k) ∧
        alg4MeanSlope x m (k - 1) < alg4MeanSlope x m k) := rfl

/-- Evaluation of `alg4TriggeredOmega` when a step satisfies `alg4TriggerCond`. -/
theorem alg4TriggeredOmega_eq_freeze {ι : Type*} [Fintype ι] (ω : ℕ → ℝ) (x : ℕ → ι → ℝ)
    (m : ℕ) (h : ∃ k, alg4TriggerCond x m k) :
    alg4TriggeredOmega ω x m =
      alg4FreezeSchedule ω m
        (@Nat.find (fun k ↦ alg4TriggerCond x m k) (Classical.decPred _) h) := by
  classical
  simp only [alg4TriggeredOmega, h, ↓reduceDIte]

/-- Evaluation of `alg4TriggeredOmega` when no step satisfies `alg4TriggerCond`. -/
theorem alg4TriggeredOmega_eq_base {ι : Type*} [Fintype ι] (ω : ℕ → ℝ) (x : ℕ → ι → ℝ)
    (m : ℕ) (h : ¬ ∃ k, alg4TriggerCond x m k) :
    alg4TriggeredOmega ω x m = ω := by
  classical
  simp only [alg4TriggeredOmega, h, ↓reduceDIte]

/-- Definitional unfolding of `alg4TriggeredIter`. -/
theorem alg4TriggeredIter_def {ι : Type*} [Fintype ι] [LinearOrder ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (b : ι → ℝ) (ω : ℕ → ℝ) (x₀ : ι → ℝ) (m : ℕ) :
    alg4TriggeredIter A b ω x₀ m =
      apsorIter A b (alg4TriggeredOmega ω (apsorIter A b ω x₀) m) x₀ := rfl

/-- Definitional unfolding of `shiftedMatrix`. -/
theorem shiftedMatrix_def {ι : Type*} [DecidableEq ι] (A : Matrix ι ι ℝ) (σ : ℝ) :
    shiftedMatrix A σ = A + σ • (1 : Matrix ι ι ℝ) := rfl

/-- Definitional unfolding of `alg5Iter`. -/
theorem alg5Iter_def {ι : Type*} [Fintype ι] [LinearOrder ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (b : ι → ℝ) (σ : ℝ) (ωShift ωMain : ℕ → ℝ) (x₀ : ι → ℝ)
    (K k : ℕ) :
    alg5Iter A b σ ωShift ωMain x₀ K k =
      apsorIter A b ωMain (apsorIter (shiftedMatrix A σ) b ωShift x₀ K) k := rfl

end Algorithms

end Papers.arxiv_2112_05311
