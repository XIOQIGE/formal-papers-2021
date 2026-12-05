module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alastair J. Clements, Nabil T. Fadai,
   "Agent-based modelling of sports riots", arXiv:2111.03437 (v1),
   https://arxiv.org/abs/2111.03437, DOI: https://doi.org/10.1016/j.physa.2022.127279. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.RingTheory.Polynomial.Bernstein
public import Papers.arxiv_2111_03437.Model

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bernstein Basis Inverse Correspondence and Parameter Non-Identifiability

Formalizes Section 2.4 and Section 2.4.1 (equations (14)–(30) and the unnumbered `λ_{rn}`,
`λ_{dn}` display) of Clements and Fadai (`arXiv:2111.03437v1`): the fourth-degree Bernstein basis
representation of the spatially uniform continuum limit, the upper-triangular basis-change matrix
`M` between monomials and Bernstein polynomials, the invertible linear correspondence between
population-level polynomial coefficients and individual-level transition rates, boundary
determination and non-negativity constraints from net quintic growth, the 4-parameter logistic
inverse family demonstrating non-identifiability, and a counterexample for the sign misprint in
`λ_{d3}` in the unnumbered display equation following eq. (30).

## Main declarations

- `bernsteinPoly4`, `bernsteinPoly4_sum`, `bernsteinPoly4_eval_nonneg`: fourth-degree Bernstein
  basis polynomials `B_{n,4}(x)` for `n ∈ Fin 5`, partition of unity, and non-negativity on
  `[0, 1]`.
- `bernsteinToMonomialMatrix`, `bernsteinToMonomialMatrix_det`, `monomial_eq_sum_bernsteinPoly4`:
  the `5 × 5` basis-change matrix `M` with `det M = 1 / 96` and the monomial-to-Bernstein
  expansion `x^m = ∑ n, M_{m,n} B_{n,4}(x)`.
- `ratesFromPolynomialCoeffs`, `polynomialCoeffsFromRates`: mutual inverse linear maps between
  monomial rate coefficients `α` and individual-level rates `λ`.
- `netQuinticGrowth`, `continuumGrowthFromRates`, `boundary_rates_of_netQuinticGrowth`,
  `boundary_rate_nonneg_iff`: exact boundary determination of `λ_{r0}, λ_{d0}` and sign
  constraints on `G(0)` and `G(K)` from net growth `G(r)`.
- `logisticRecruitmentRates`, `logisticDefectionRates`, `logisticInverse_exact`,
  `logisticInverse_nonneg_feasible`, `logisticInverse_param_injective`: the 4-parameter
  `(A, B, C, D)` family reproducing logistic net growth `r (K - r)`.
- `printedLogisticDefectionRates`, `printedLogisticDefectionRates_erratum_counterexample`:
  explicit verification that the printed minus sign on `C (1 - K)(1 - 3 K) / 4` in `λ_{d3}`
  fails to reproduce `r (K - r)`.

## Source correspondence

- `Riots_art.tex` Section 2.4 (`\label{matrixeq}`, lines 273–337, equations (14)–(24)).
- `Riots_art.tex` Section 2.4.1 (`\label{eq:Inv0}`–`\label{eq:Inv2}`, lines 343–397,
  equations (25)–(30) and unnumbered display).

## Formalization notes

In `Riots_art.tex` Section 2.4.1 (line 393, unnumbered display equation following eq. (30)), the
formula for `λ_{d3}` prints `- C (1 - K)(1 - 3 K) / 4`; expanding
`(K - r) [A + B r + C r^2 + D r^3]` in powers of `b = K - r` yields
`+ C (1 - K)(1 - 3 K) / 4 = C (3 K^2 - 4 K + 1) / 4`.
-/

public section

namespace Papers.arxiv_2111_03437

open Polynomial
open scoped Matrix Polynomial

/-! ### Fourth-degree Bernstein basis polynomials -/

/-- Fourth-degree Bernstein basis polynomial `B_{n,4}(x) = choose 4 n * x^n * (1 - x)^(4 - n)`
for `n ∈ {0, 1, 2, 3, 4}` (eq. (15)). -/
noncomputable def bernsteinPoly4 (n : Fin 5) : ℝ[X] :=
  bernsteinPolynomial ℝ 4 n

theorem bernsteinPoly4_def (n : Fin 5) :
    bernsteinPoly4 n = bernsteinPolynomial ℝ 4 n := by
  unfold bernsteinPoly4
  rfl

@[simp]
theorem bernsteinPoly4_eval (n : Fin 5) (x : ℝ) :
    (bernsteinPoly4 n).eval x =
      (Nat.choose 4 n.val : ℝ) * x ^ n.val * (1 - x) ^ (4 - n.val) := by
  simp [bernsteinPoly4, bernsteinPolynomial]

private lemma bernsteinPoly4_eval_zero_idx (x : ℝ) :
    (bernsteinPoly4 0).eval x = (1 - x) ^ 4 := by
  simp [bernsteinPoly4_eval]

private lemma bernsteinPoly4_eval_one_idx (x : ℝ) :
    (bernsteinPoly4 1).eval x = 4 * x * (1 - x) ^ 3 := by
  simp [bernsteinPoly4_eval]

private lemma bernsteinPoly4_eval_two_idx (x : ℝ) :
    (bernsteinPoly4 2).eval x = 6 * x ^ 2 * (1 - x) ^ 2 := by
  simp [bernsteinPoly4_eval]
  norm_num [Nat.choose]

private lemma bernsteinPoly4_eval_three_idx (x : ℝ) :
    (bernsteinPoly4 3).eval x = 4 * x ^ 3 * (1 - x) := by
  simp [bernsteinPoly4_eval]

private lemma bernsteinPoly4_eval_four_idx (x : ℝ) :
    (bernsteinPoly4 4).eval x = x ^ 4 := by
  simp [bernsteinPoly4_eval]

/-- Partition of unity for the fourth-degree Bernstein basis: `∑_{n=0}^4 B_{n,4} = 1`. -/
theorem bernsteinPoly4_sum :
    ∑ n : Fin 5, bernsteinPoly4 n = 1 := by
  simp only [bernsteinPoly4_def]
  rw [Fin.sum_univ_eq_sum_range (fun n ↦ bernsteinPolynomial ℝ 4 n)]
  exact bernsteinPolynomial.sum ℝ 4

/-- Pointwise partition of unity `∑_{n=0}^4 B_{n,4}(x) = 1`. -/
theorem bernsteinPoly4_eval_sum (x : ℝ) :
    ∑ n : Fin 5, (bernsteinPoly4 n).eval x = 1 := by
  have h := congr_arg (Polynomial.eval x) bernsteinPoly4_sum
  simpa only [Fin.sum_univ_five, Polynomial.eval_add, Polynomial.eval_one] using h

/-- Non-negativity of `B_{n,4}(x)` on the unit interval `0 ≤ x ≤ 1`. -/
theorem bernsteinPoly4_eval_nonneg (n : Fin 5) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ (bernsteinPoly4 n).eval x := by
  rw [bernsteinPoly4_eval]
  have h1x : 0 ≤ 1 - x := sub_nonneg.mpr hx1
  positivity

/-! ### Monomial-to-Bernstein basis transformation matrix `M` -/

/-- Upper-triangular `5 × 5` basis-change matrix `M` expressing monomials `x^m` in the
fourth-degree Bernstein basis: `M_{m,n} = choose n m / choose 4 m` for `m ≤ n` and `0` otherwise
(eqs. (16)–(17)). -/
noncomputable def bernsteinToMonomialMatrix : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of fun m n ↦
    if m.val ≤ n.val then (Nat.choose n.val m.val : ℝ) / (Nat.choose 4 m.val : ℝ) else 0

@[simp]
theorem bernsteinToMonomialMatrix_apply (m n : Fin 5) :
    bernsteinToMonomialMatrix m n =
      if m.val ≤ n.val then (Nat.choose n.val m.val : ℝ) / (Nat.choose 4 m.val : ℝ) else 0 := by
  unfold bernsteinToMonomialMatrix
  rfl

/-- `bernsteinToMonomialMatrix` is strictly upper triangular (vanishes below the main diagonal). -/
theorem bernsteinToMonomialMatrix_isUpperTriangular :
    Matrix.IsUpperTriangular bernsteinToMonomialMatrix := by
  intro i j hij
  have hnot : ¬ i.val ≤ j.val := not_le.mpr hij
  simp [bernsteinToMonomialMatrix_apply, hnot]

/-- Determinant of the basis-change matrix `M`: `det M = 1 * (1/4) * (1/6) * (1/4) * 1 = 1 / 96`
(eq. (17)). -/
theorem bernsteinToMonomialMatrix_det :
    bernsteinToMonomialMatrix.det = 1 / 96 := by
  rw [Matrix.det_of_isUpperTriangular bernsteinToMonomialMatrix_isUpperTriangular,
    Fin.prod_univ_five]
  simp only [bernsteinToMonomialMatrix_apply, Fin.val_zero, Fin.val_one, Fin.val_two, le_refl,
    ↓reduceIte]
  norm_num [Nat.choose]

/-- `bernsteinToMonomialMatrix.det` is a unit in `ℝ`. -/
theorem bernsteinToMonomialMatrix_isUnit_det :
    IsUnit bernsteinToMonomialMatrix.det := by
  rw [bernsteinToMonomialMatrix_det]
  exact isUnit_iff_ne_zero.mpr (by norm_num)

/-- `bernsteinToMonomialMatrixᵀ.det` is a unit in `ℝ`. -/
theorem bernsteinToMonomialMatrix_transpose_isUnit_det :
    IsUnit bernsteinToMonomialMatrixᵀ.det := by
  rw [Matrix.det_transpose]
  exact bernsteinToMonomialMatrix_isUnit_det

/-- `bernsteinToMonomialMatrix` is an invertible matrix. -/
theorem bernsteinToMonomialMatrix_isUnit :
    IsUnit bernsteinToMonomialMatrix := by
  rw [Matrix.isUnit_iff_isUnit_det]
  exact bernsteinToMonomialMatrix_isUnit_det

/-- `bernsteinToMonomialMatrixᵀ` is an invertible matrix. -/
theorem bernsteinToMonomialMatrix_transpose_isUnit :
    IsUnit bernsteinToMonomialMatrixᵀ := by
  rw [Matrix.isUnit_iff_isUnit_det]
  exact bernsteinToMonomialMatrix_transpose_isUnit_det

/-- Monomial-to-Bernstein polynomial identity `X^m = ∑_{n=0}^4 M_{m,n} • B_{n,4}` (eq. (16)). -/
theorem monomial_eq_sum_bernsteinPoly4 (m : Fin 5) :
    (Polynomial.X : ℝ[X]) ^ m.val =
      ∑ n : Fin 5, bernsteinToMonomialMatrix m n • bernsteinPoly4 n := by
  ext k
  rw [Fin.sum_univ_five]
  fin_cases m <;>
    simp only [bernsteinToMonomialMatrix_apply, bernsteinPoly4, bernsteinPolynomial,
      Polynomial.smul_eq_C_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.val_zero,
      Fin.val_one, Fin.val_two, le_refl, ↓reduceIte, Nat.reduceLeDiff, nonpos_iff_eq_zero,
      one_ne_zero, OfNat.ofNat_ne_zero, Nat.choose_zero_right, Nat.choose_one_right,
      Nat.choose_self, tsub_zero, pow_zero, pow_one, mul_one, zero_smul, add_zero, zero_add] <;>
    norm_num [Nat.choose] <;>
    ring_nf <;>
    rcases k with _ | _ | _ | _ | _ | k <;>
    simp [Polynomial.coeff_X_pow] <;>
    norm_num <;>
    ring

/-- Pointwise monomial-to-Bernstein identity `x^m = ∑_{n=0}^4 M_{m,n} B_{n,4}(x)` (eq. (16)). -/
theorem monomial_eq_sum_bernsteinPoly4_eval (m : Fin 5) (x : ℝ) :
    x ^ m.val = ∑ n : Fin 5, bernsteinToMonomialMatrix m n * (bernsteinPoly4 n).eval x := by
  have h := congr_arg (Polynomial.eval x) (monomial_eq_sum_bernsteinPoly4 m)
  simpa only [Fin.sum_univ_five, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_add,
    Polynomial.eval_smul, smul_eq_mul] using h

/-! ### Forward and inverse parameter correspondence -/

/-- Forward transformation `λ = Mᵀ α` mapping population-level monomial coefficients
`α = (α_0, …, α_4)` to individual-level transition rates `λ = (λ_0, …, λ_4)` (eqs. (19)–(24)). -/
noncomputable def ratesFromPolynomialCoeffs (α : Fin 5 → ℝ) : Fin 5 → ℝ :=
  bernsteinToMonomialMatrixᵀ.mulVec α

/-- Inverse transformation `α = (Mᵀ)⁻¹ λ` recovering population-level monomial coefficients
from individual-level transition rates `λ`. -/
noncomputable def polynomialCoeffsFromRates (lam : Fin 5 → ℝ) : Fin 5 → ℝ :=
  (bernsteinToMonomialMatrixᵀ)⁻¹.mulVec lam

/-- Coordinate formula `λ_{r0} = α_0` (eq. (20)). -/
theorem ratesFromPolynomialCoeffs_zero (α : Fin 5 → ℝ) :
    ratesFromPolynomialCoeffs α 0 = α 0 := by
  unfold ratesFromPolynomialCoeffs
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_five, Matrix.transpose_apply,
    bernsteinToMonomialMatrix_apply]
  norm_num

/-- Coordinate formula `λ_{r1} = α_0 + α_1 / 4` (eq. (21)). -/
theorem ratesFromPolynomialCoeffs_one (α : Fin 5 → ℝ) :
    ratesFromPolynomialCoeffs α 1 = α 0 + α 1 / 4 := by
  unfold ratesFromPolynomialCoeffs
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_five, Matrix.transpose_apply,
    bernsteinToMonomialMatrix_apply]
  norm_num
  ring

/-- Coordinate formula `λ_{r2} = α_0 + α_1 / 2 + α_2 / 6` (eq. (22)). -/
theorem ratesFromPolynomialCoeffs_two (α : Fin 5 → ℝ) :
    ratesFromPolynomialCoeffs α 2 = α 0 + α 1 / 2 + α 2 / 6 := by
  unfold ratesFromPolynomialCoeffs
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_five, Matrix.transpose_apply,
    bernsteinToMonomialMatrix_apply]
  norm_num [Nat.choose]
  ring

/-- Coordinate formula `λ_{r3} = α_0 + 3 α_1 / 4 + α_2 / 2 + α_3 / 4` (eq. (23)). -/
theorem ratesFromPolynomialCoeffs_three (α : Fin 5 → ℝ) :
    ratesFromPolynomialCoeffs α 3 = α 0 + 3 * α 1 / 4 + α 2 / 2 + α 3 / 4 := by
  unfold ratesFromPolynomialCoeffs
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_five, Matrix.transpose_apply,
    bernsteinToMonomialMatrix_apply]
  norm_num [Nat.choose]
  ring

/-- Coordinate formula `λ_{r4} = α_0 + α_1 + α_2 + α_3 + α_4` (eq. (24)). -/
theorem ratesFromPolynomialCoeffs_four (α : Fin 5 → ℝ) :
    ratesFromPolynomialCoeffs α 4 = α 0 + α 1 + α 2 + α 3 + α 4 := by
  unfold ratesFromPolynomialCoeffs
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_five, Matrix.transpose_apply,
    bernsteinToMonomialMatrix_apply]
  norm_num [Nat.choose]

/-- Closed-form falling-factorial formula for `ratesFromPolynomialCoeffs α n` (eq. (19)). -/
theorem ratesFromPolynomialCoeffs_formula (α : Fin 5 → ℝ) (n : Fin 5) :
    ratesFromPolynomialCoeffs α n =
      α 0 + α 1 * (n.val : ℝ) / 4 +
        α 2 * ((n.val * (n.val - 1) : ℕ) : ℝ) / 12 +
        α 3 * ((n.val * (n.val - 1) * (n.val - 2) : ℕ) : ℝ) / 24 +
        α 4 * ((n.val * (n.val - 1) * (n.val - 2) * (n.val - 3) : ℕ) : ℝ) / 24 := by
  fin_cases n
  · simp [ratesFromPolynomialCoeffs_zero]
  · simp [ratesFromPolynomialCoeffs_one]
  · simp [ratesFromPolynomialCoeffs_two]
    ring
  · simp [ratesFromPolynomialCoeffs_three]
    ring
  · simp [ratesFromPolynomialCoeffs_four]

/-- Polynomial equivalence between Bernstein-weighted individual rates and monomial-weighted
population coefficients: `∑_{n=0}^4 λ_n • B_{n,4} = ∑_{m=0}^4 α_m • X^m` (eq. (19)). -/
theorem sum_ratesFromPolynomialCoeffs_bernsteinPoly4 (α : Fin 5 → ℝ) :
    ∑ n : Fin 5, ratesFromPolynomialCoeffs α n • bernsteinPoly4 n =
      ∑ m : Fin 5, α m • (Polynomial.X : ℝ[X]) ^ m.val := by
  calc
    ∑ n : Fin 5, ratesFromPolynomialCoeffs α n • bernsteinPoly4 n
      = ∑ n : Fin 5, (∑ m : Fin 5, bernsteinToMonomialMatrix m n * α m) • bernsteinPoly4 n := by
        unfold ratesFromPolynomialCoeffs
        rfl
    _ = ∑ n : Fin 5, ∑ m : Fin 5,
          α m • (bernsteinToMonomialMatrix m n • bernsteinPoly4 n) := by
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [Finset.sum_smul]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [mul_comm, mul_smul]
    _ = ∑ m : Fin 5, ∑ n : Fin 5,
          α m • (bernsteinToMonomialMatrix m n • bernsteinPoly4 n) :=
        Finset.sum_comm
    _ = ∑ m : Fin 5, α m • ∑ n : Fin 5, bernsteinToMonomialMatrix m n • bernsteinPoly4 n := by
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [← Finset.smul_sum]
    _ = ∑ m : Fin 5, α m • (Polynomial.X : ℝ[X]) ^ m.val := by
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [← monomial_eq_sum_bernsteinPoly4]

/-- Pointwise polynomial equivalence `∑_{n=0}^4 λ_n B_{n,4}(x) = ∑_{m=0}^4 α_m x^m`. -/
theorem sum_ratesFromPolynomialCoeffs_bernsteinPoly4_eval (α : Fin 5 → ℝ) (x : ℝ) :
    ∑ n : Fin 5, ratesFromPolynomialCoeffs α n * (bernsteinPoly4 n).eval x =
      ∑ m : Fin 5, α m * x ^ m.val := by
  have h := congr_arg (Polynomial.eval x) (sum_ratesFromPolynomialCoeffs_bernsteinPoly4 α)
  simpa only [Fin.sum_univ_five, Polynomial.eval_add, Polynomial.eval_smul, Polynomial.eval_pow,
    Polynomial.eval_X, smul_eq_mul] using h

/-- Left inverse identity: `polynomialCoeffsFromRates (ratesFromPolynomialCoeffs α) = α`. -/
theorem polynomialCoeffsFromRates_ratesFromPolynomialCoeffs (α : Fin 5 → ℝ) :
    polynomialCoeffsFromRates (ratesFromPolynomialCoeffs α) = α := by
  unfold polynomialCoeffsFromRates ratesFromPolynomialCoeffs
  rw [Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ bernsteinToMonomialMatrix_transpose_isUnit_det, Matrix.one_mulVec]

/-- Right inverse identity: `ratesFromPolynomialCoeffs (polynomialCoeffsFromRates lam) = lam`. -/
theorem ratesFromPolynomialCoeffs_polynomialCoeffsFromRates (lam : Fin 5 → ℝ) :
    ratesFromPolynomialCoeffs (polynomialCoeffsFromRates lam) = lam := by
  unfold ratesFromPolynomialCoeffs polynomialCoeffsFromRates
  rw [Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ bernsteinToMonomialMatrix_transpose_isUnit_det, Matrix.one_mulVec]

/-- Equivalence between the forward and inverse parameter parameterizations. -/
theorem polynomialCoeffsFromRates_eq_iff (lam α : Fin 5 → ℝ) :
    polynomialCoeffsFromRates lam = α ↔ ratesFromPolynomialCoeffs α = lam := by
  constructor
  · rintro rfl
    exact ratesFromPolynomialCoeffs_polynomialCoeffsFromRates lam
  · rintro rfl
    exact polynomialCoeffsFromRates_ratesFromPolynomialCoeffs α

/-! ### Net quintic growth inverse problem and boundary constraints -/

/-- Prescribed net population growth polynomial `G(r) = ∑_{m=0}^5 β_m r^m` of degree at most 5
(eq. (25)). -/
def netQuinticGrowth (β : Fin 6 → ℝ) (r : ℝ) : ℝ :=
  ∑ m : Fin 6, β m * r ^ m.val

/-- Continuum limit rioter growth rate in Bernstein basis form on `r + b = K`:
`(K - r) ∑_{n=0}^4 λ_{rn} B_{n,4}(r) - r ∑_{n=0}^4 λ_{dn} B_{n,4}(K - r)` (eqs. (14), (26)). -/
noncomputable def continuumGrowthFromRates (lamR lamD : Fin 5 → ℝ) (K r : ℝ) : ℝ :=
  (K - r) * ∑ n : Fin 5, lamR n * (bernsteinPoly4 n).eval r -
    r * ∑ n : Fin 5, lamD n * (bernsteinPoly4 n).eval (K - r)

/-- Monomial representation of the continuum growth rate when `λ_r = Mᵀ α` and `λ_d = Mᵀ δ`
(eqs. (14), (18)). -/
theorem continuumGrowthFromRates_polynomial (α δ : Fin 5 → ℝ) (K r : ℝ) :
    continuumGrowthFromRates (ratesFromPolynomialCoeffs α) (ratesFromPolynomialCoeffs δ) K r =
      (K - r) * ∑ m : Fin 5, α m * r ^ m.val -
        r * ∑ m : Fin 5, δ m * (K - r) ^ m.val := by
  simp only [continuumGrowthFromRates, sum_ratesFromPolynomialCoeffs_bernsteinPoly4_eval]

/-- Evaluation of the continuum growth rate at `r = 0` isolates `K * λ_{r0}`. -/
theorem continuumGrowthFromRates_eval_zero (lamR lamD : Fin 5 → ℝ) (K : ℝ) :
    continuumGrowthFromRates lamR lamD K 0 = K * lamR 0 := by
  simp only [continuumGrowthFromRates, sub_zero, zero_mul, Fin.sum_univ_five,
    bernsteinPoly4_eval_zero_idx, bernsteinPoly4_eval_one_idx, bernsteinPoly4_eval_two_idx,
    bernsteinPoly4_eval_three_idx, bernsteinPoly4_eval_four_idx]
  ring

/-- Evaluation of the continuum growth rate at `r = K` isolates `-K * λ_{d0}`. -/
theorem continuumGrowthFromRates_eval_K (lamR lamD : Fin 5 → ℝ) (K : ℝ) :
    continuumGrowthFromRates lamR lamD K K = -K * lamD 0 := by
  simp only [continuumGrowthFromRates, sub_self, zero_mul, Fin.sum_univ_five,
    bernsteinPoly4_eval_zero_idx, bernsteinPoly4_eval_one_idx, bernsteinPoly4_eval_two_idx,
    bernsteinPoly4_eval_three_idx, bernsteinPoly4_eval_four_idx]
  ring

/-- Boundary determination from net quintic growth (eq. (27)): when `K ≠ 0`, matching
`continuumGrowthFromRates lamR lamD K r = G(r)` for all `r` uniquely fixes
`λ_{r0} = β_0 / K` and `λ_{d0} = -(∑_{m=0}^5 β_m K^m) / K`. -/
theorem boundary_rates_of_netQuinticGrowth {lamR lamD : Fin 5 → ℝ} {β : Fin 6 → ℝ} {K : ℝ}
    (hK : K ≠ 0) (hmatch : ∀ r, continuumGrowthFromRates lamR lamD K r = netQuinticGrowth β r) :
    lamR 0 = β 0 / K ∧ lamD 0 = -(∑ m : Fin 6, β m * K ^ m.val) / K := by
  have h0 : K * lamR 0 = β 0 := by
    have h := hmatch 0
    rw [continuumGrowthFromRates_eval_zero] at h
    simpa [netQuinticGrowth, Fin.sum_univ_six] using h
  have hKeq : -K * lamD 0 = ∑ m : Fin 6, β m * K ^ m.val := by
    have h := hmatch K
    rw [continuumGrowthFromRates_eval_K] at h
    simpa [netQuinticGrowth] using h
  constructor
  · exact eq_div_of_mul_eq hK (by linarith)
  · apply eq_div_of_mul_eq hK
    linarith

/-- Non-negativity constraints implied by `0 ≤ λ_{r0}` and `0 ≤ λ_{d0}` when `0 < K` (eq. (28)):
`0 ≤ β_0` and `∑_{m=0}^5 β_m K^m ≤ 0`. -/
theorem boundary_rate_nonneg_iff {β : Fin 6 → ℝ} {K : ℝ} (hK : 0 < K) :
    (0 ≤ β 0 / K ↔ 0 ≤ β 0) ∧
      (0 ≤ -(∑ m : Fin 6, β m * K ^ m.val) / K ↔ ∑ m : Fin 6, β m * K ^ m.val ≤ 0) := by
  constructor
  · exact div_nonneg_iff.trans ⟨fun h ↦ h.elim (fun h1 ↦ h1.1) (fun h2 ↦ by linarith),
      fun h ↦ Or.inl ⟨h, hK.le⟩⟩
  · constructor
    · intro h
      have hnum : 0 ≤ -(∑ m : Fin 6, β m * K ^ m.val) :=
        (div_nonneg_iff.mp h).elim (fun h1 ↦ h1.1) (fun h2 ↦ by linarith)
      linarith
    · intro h
      exact div_nonneg (neg_nonneg.mpr h) hK.le

/-! ### Four-parameter logistic inverse family and `λ_{d3}` erratum -/

/-- Four-parameter family of individual-level recruitment rates `λ_{rn}(A, B, C, D)` generating
the logistic net growth `r (K - r)` (eq. (30) and unnumbered display following eq. (30)). -/
noncomputable def logisticRecruitmentRates (A B C D : ℝ) : Fin 5 → ℝ
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => (1 + A) / 4
  | ⟨2, _⟩ => (1 + A) / 2 + B / 6
  | ⟨3, _⟩ => 3 * (1 + A) / 4 + B / 2 + C / 4
  | ⟨4, _⟩ => 1 + A + B + C + D

@[simp]
theorem logisticRecruitmentRates_zero (A B C D : ℝ) :
    logisticRecruitmentRates A B C D 0 = 0 := by
  unfold logisticRecruitmentRates
  rfl

@[simp]
theorem logisticRecruitmentRates_one (A B C D : ℝ) :
    logisticRecruitmentRates A B C D 1 = (1 + A) / 4 := by
  unfold logisticRecruitmentRates
  rfl

@[simp]
theorem logisticRecruitmentRates_two (A B C D : ℝ) :
    logisticRecruitmentRates A B C D 2 = (1 + A) / 2 + B / 6 := by
  unfold logisticRecruitmentRates
  rfl

@[simp]
theorem logisticRecruitmentRates_three (A B C D : ℝ) :
    logisticRecruitmentRates A B C D 3 = 3 * (1 + A) / 4 + B / 2 + C / 4 := by
  unfold logisticRecruitmentRates
  rfl

@[simp]
theorem logisticRecruitmentRates_four (A B C D : ℝ) :
    logisticRecruitmentRates A B C D 4 = 1 + A + B + C + D := by
  unfold logisticRecruitmentRates
  rfl

/-- Four-parameter family of individual-level defection rates `λ_{dn}(K, A, B, C, D)` paired
with `logisticRecruitmentRates A B C D` to yield logistic net growth `r (K - r)` (unnumbered
display following eq. (30), with the repaired `+ C (1 - K)(1 - 3 K) / 4` term in `λ_{d3}`). -/
noncomputable def logisticDefectionRates (K A B C D : ℝ) : Fin 5 → ℝ
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => (A + K * B + K ^ 2 * C + K ^ 3 * D) / 4
  | ⟨2, _⟩ => (A + K * B + K ^ 2 * C + K ^ 3 * D) / 2 - (B + 2 * K * C + 3 * K ^ 2 * D) / 6
  | ⟨3, _⟩ => 3 * A / 4 + B * (3 * K - 2) / 4 + C * (1 - K) * (1 - 3 * K) / 4 +
      3 * K * (1 - K) ^ 2 * D / 4
  | ⟨4, _⟩ => A - (1 - K) * B + (1 - K) ^ 2 * C - (1 - K) ^ 3 * D

@[simp]
theorem logisticDefectionRates_zero (K A B C D : ℝ) :
    logisticDefectionRates K A B C D 0 = 0 := by
  unfold logisticDefectionRates
  rfl

@[simp]
theorem logisticDefectionRates_one (K A B C D : ℝ) :
    logisticDefectionRates K A B C D 1 = (A + K * B + K ^ 2 * C + K ^ 3 * D) / 4 := by
  unfold logisticDefectionRates
  rfl

@[simp]
theorem logisticDefectionRates_two (K A B C D : ℝ) :
    logisticDefectionRates K A B C D 2 =
      (A + K * B + K ^ 2 * C + K ^ 3 * D) / 2 - (B + 2 * K * C + 3 * K ^ 2 * D) / 6 := by
  unfold logisticDefectionRates
  rfl

@[simp]
theorem logisticDefectionRates_three (K A B C D : ℝ) :
    logisticDefectionRates K A B C D 3 =
      3 * A / 4 + B * (3 * K - 2) / 4 + C * (1 - K) * (1 - 3 * K) / 4 +
        3 * K * (1 - K) ^ 2 * D / 4 := by
  unfold logisticDefectionRates
  rfl

@[simp]
theorem logisticDefectionRates_four (K A B C D : ℝ) :
    logisticDefectionRates K A B C D 4 =
      A - (1 - K) * B + (1 - K) ^ 2 * C - (1 - K) ^ 3 * D := by
  unfold logisticDefectionRates
  rfl

/-- Exact logistic net growth identity (eqs. (29)–(30) and unnumbered display): for all
`K, A, B, C, D, r : ℝ`, the 4-parameter rate family produces `d r / d t = r (K - r)`. -/
theorem logisticInverse_exact (K A B C D r : ℝ) :
    continuumGrowthFromRates (logisticRecruitmentRates A B C D)
      (logisticDefectionRates K A B C D) K r = r * (K - r) := by
  simp only [continuumGrowthFromRates, Fin.sum_univ_five, logisticRecruitmentRates_zero,
    logisticRecruitmentRates_one, logisticRecruitmentRates_two, logisticRecruitmentRates_three,
    logisticRecruitmentRates_four, logisticDefectionRates_zero, logisticDefectionRates_one,
    logisticDefectionRates_two, logisticDefectionRates_three, logisticDefectionRates_four,
    bernsteinPoly4_eval_zero_idx, bernsteinPoly4_eval_one_idx, bernsteinPoly4_eval_two_idx,
    bernsteinPoly4_eval_three_idx, bernsteinPoly4_eval_four_idx]
  ring

/-- Non-negative rate feasibility for all `A ≥ 0` with `B = C = D = 0`: every individual-level
recruitment and defection rate is non-negative for arbitrary `K : ℝ`. -/
theorem logisticInverse_nonneg_of_nonneg (K A : ℝ) (hA : 0 ≤ A) :
    (∀ n : Fin 5, 0 ≤ logisticRecruitmentRates A 0 0 0 n) ∧
      (∀ n : Fin 5, 0 ≤ logisticDefectionRates K A 0 0 0 n) := by
  refine ⟨fun n ↦ ?_, fun n ↦ ?_⟩ <;> fin_cases n <;> simp <;> linarith

/-- Non-negative rate feasibility at the origin `A = B = C = D = 0`. -/
theorem logisticInverse_nonneg_feasible (K : ℝ) :
    (∀ n : Fin 5, 0 ≤ logisticRecruitmentRates 0 0 0 0 n) ∧
      (∀ n : Fin 5, 0 ≤ logisticDefectionRates K 0 0 0 0 n) :=
  logisticInverse_nonneg_of_nonneg K 0 le_rfl

/-- Genuine 4-parameter non-identifiability: the parameter map
`(A, B, C, D) ↦ (logisticRecruitmentRates A B C D, logisticDefectionRates K A B C D)` is
injective on `ℝ⁴`, so distinct 4-tuples yield distinct individual-level rate vectors with the
same logistic net growth `r (K - r)`. -/
theorem logisticInverse_param_injective (K : ℝ) :
    Function.Injective fun p : ℝ × ℝ × ℝ × ℝ ↦
      (logisticRecruitmentRates p.1 p.2.1 p.2.2.1 p.2.2.2,
        logisticDefectionRates K p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  rintro ⟨A₁, B₁, C₁, D₁⟩ ⟨A₂, B₂, C₂, D₂⟩ h
  have hR : logisticRecruitmentRates A₁ B₁ C₁ D₁ = logisticRecruitmentRates A₂ B₂ C₂ D₂ :=
    (Prod.mk.inj h).1
  have h1 := congr_fun hR 1
  have h2 := congr_fun hR 2
  have h3 := congr_fun hR 3
  have h4 := congr_fun hR 4
  simp only [logisticRecruitmentRates_one, logisticRecruitmentRates_two,
    logisticRecruitmentRates_three, logisticRecruitmentRates_four] at h1 h2 h3 h4
  have hA : A₁ = A₂ := by linarith
  have hB : B₁ = B₂ := by linarith
  have hC : C₁ = C₂ := by linarith
  have hD : D₁ = D₂ := by linarith
  simp [hA, hB, hC, hD]

/-- Defection rate formula with the printed minus sign on `C (1 - K)(1 - 3 K) / 4` at `n = 3`
from `Riots_art.tex` line 393 (unnumbered display following eq. (30)). -/
noncomputable def printedLogisticDefectionRates (K A B C D : ℝ) : Fin 5 → ℝ
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => (A + K * B + K ^ 2 * C + K ^ 3 * D) / 4
  | ⟨2, _⟩ => (A + K * B + K ^ 2 * C + K ^ 3 * D) / 2 - (B + 2 * K * C + 3 * K ^ 2 * D) / 6
  | ⟨3, _⟩ => 3 * A / 4 + B * (3 * K - 2) / 4 - C * (1 - K) * (1 - 3 * K) / 4 +
      3 * K * (1 - K) ^ 2 * D / 4
  | ⟨4, _⟩ => A - (1 - K) * B + (1 - K) ^ 2 * C - (1 - K) ^ 3 * D

/-- Counterexample demonstrating the sign misprint in `λ_{d3}` (`Riots_art.tex` line 393): for
`K = 3 / 10`, `(A, B, C, D) = (0, 0, 1, 0)`, and `r = 1 / 10`, the printed defection rates do not
reproduce `r (K - r)`. -/
theorem printedLogisticDefectionRates_erratum_counterexample :
    continuumGrowthFromRates (logisticRecruitmentRates 0 0 1 0)
        (printedLogisticDefectionRates (3 / 10) 0 0 1 0) (3 / 10) (1 / 10) ≠
      (1 / 10) * (3 / 10 - 1 / 10) := by
  unfold printedLogisticDefectionRates
  simp only [continuumGrowthFromRates, Fin.sum_univ_five, logisticRecruitmentRates_zero,
    logisticRecruitmentRates_one, logisticRecruitmentRates_two, logisticRecruitmentRates_three,
    logisticRecruitmentRates_four, bernsteinPoly4_eval_zero_idx, bernsteinPoly4_eval_one_idx,
    bernsteinPoly4_eval_two_idx, bernsteinPoly4_eval_three_idx, bernsteinPoly4_eval_four_idx]
  norm_num

end Papers.arxiv_2111_03437
