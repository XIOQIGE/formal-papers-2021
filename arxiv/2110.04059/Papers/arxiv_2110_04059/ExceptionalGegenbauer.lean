module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: María Ángeles García-Ferrero, David
   Gómez-Ullate, Robert Milson, and James Munday, "Exceptional Gegenbauer polynomials via
   isospectral deformation", arXiv:2110.04059 (v1), https://arxiv.org/abs/2110.04059.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5; see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.GegenbauerClassical
public import PaperLib.Analysis.OrthogonalPolynomials.JacobiHilbertBasis
public import PaperLib.Analysis.OrthogonalPolynomials.SturmLiouvilleDarboux
public import Papers.arxiv_2110_04059.RationalDiffOp
public import Papers.arxiv_2110_04059.SecondKindMatrix

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Polynomial

/-!
# Exceptional Gegenbauer Operators, Orthogonality, and Darboux Factorizations

Formalizes Sections 4.1 and 4.2 (`\label{sec:Gegen}`, lines 1104–1449) of
`arxiv-xgegen.tex` (`arXiv:2110.04059v1`): exceptional Gegenbauer
differential operators $T_\tau^{(\alpha)}$, exceptional Gegenbauer polynomial systems with weight
$W_\tau^{(\alpha)}(z) = (1 - z^2)^{\alpha - 1/2} / \tau(z)^2$, their quadratic degree-eigenvalue
law, Sturm–Liouville Lagrange orthogonality, the classical $\tau = 1$ base case, and the
first-order state-deleting / state-adding Darboux factorizations $A_{\tau\pi}$ and
$B_{\pi\tau}^{(\alpha)}$.

## Main declarations

* **Section 4.1 — Operators, weights, and `L²` completeness**:
  - `exceptionalGegenbauerOp`, `exceptionalGegenbauerOp_one`,
    `isOrder_two_exceptionalGegenbauerOp`, `isRegularAt_exceptionalGegenbauerOp`,
    `exceptionalGegenbauerOp_apply_poly_iff`, `evalAnalytic_exceptionalGegenbauerOp`,
    `IsExceptionalGegenbauerEigenFamily`, `IsExceptionalGegenbauerOp` (Definition 4.1).
  - `gegenbauerWeight`, `gegenbauerMeasure`, `gegenbauerNorm`, `IsExceptionalGegenbauerPolys`,
    `gegenbauerWeight_pos`, `integrableOn_gegenbauerWeight`,
    `isFiniteMeasure_gegenbauerMeasure`, `memLp_two_eval_gegenbauerMeasure`,
    `integral_gegenbauerMeasure_eq_intervalIntegral`, `gegenbauerMeasure_one_eq_jacobiMeasure`,
    `isComplete_gegenbauerMeasure_iff_topologicalClosure` (Definition 4.2).
* **Section 4.1 — Eigenvalue formula, orthogonality, and classical base case**:
  - `eigenvalue_eq_of_exceptionalGegenbauerOp` (Lemma 4.3).
  - `hasDerivAt_gegenbauerSL_wronskian`, `intervalIntegral_gegenbauer_lagrange`,
    `eigenvalue_ne_of_natDegree_ne`, `integral_mul_gegenbauerWeight_eq_zero`,
    `gegenbauerNorm_pos`, `gegenbauerSLPoly`, `deriv_gegenbauerSLPoly_wronskian_div_sq`
    (Lemma 4.4 and half-integer rational Lagrange identity).
  - `exceptionalGegenbauerOp_one_gegenbauerPoly`, `isExceptionalGegenbauerPolys_classical`,
    `gegenbauerNorm_classical` (classical Gegenbauer base case $\tau = 1$).
* **Section 4.2 — First-order factorizations**:
  - `factorOpA`, `factorOpB`, `hatTau`, `hatPi`, `evalAnalytic_factorOpA_eq_wronskian`,
    `evalAnalytic_factorOpB_eq_wronskian`.
  - `factorOpB_mul_factorOpA_eq`, `factorOpA_mul_factorOpB_eq` (Proposition 4.5).
  - `eval_pi_mul_evalAnalytic_hatTau_eq`, `factorizations_of_hatTau_eigenfunction`,
    `hatTauRat`, `pi_mul_apply_hatTauRat_eq`, `factorizations_of_hatTauRat_eigenfunction`
    (Proposition 4.6 and half-integer algebraic companion).

## Source correspondence

* `arxiv-xgegen.tex` (`arXiv:2110.04059v1`, lines 1104–1449):
  - `\label{def:GegOp}`, `\label{eq:GegOp}`: `exceptionalGegenbauerOp`,
    `IsExceptionalGegenbauerEigenFamily`, `IsExceptionalGegenbauerOp`.
  - `\label{def:GegPol}`, `\label{eq:Wtaldef}`: `gegenbauerWeight`, `gegenbauerMeasure`,
    `gegenbauerNorm`, `IsExceptionalGegenbauerPolys`.
  - `\label{prop:deglamdai}`, `\label{eq:Ttaupii}`:
    `exceptionalGegenbauerOp_apply_poly_iff`, `eigenvalue_eq_of_exceptionalGegenbauerOp`.
  - `\label{prop:orth}`, `\label{eq:lagid}`:
    `hasDerivAt_gegenbauerSL_wronskian`, `intervalIntegral_gegenbauer_lagrange`,
    `eigenvalue_ne_of_natDegree_ne`, `integral_mul_gegenbauerWeight_eq_zero`.
  - `\label{eq:AhA}`, `\label{eq:idbetweenAB}`: `factorOpA`, `factorOpB`,
    `hatTau`, `hatPi`, `evalAnalytic_factorOpA_eq_wronskian`,
    `evalAnalytic_factorOpB_eq_wronskian`.
  - `\label{prop:formsd}`, `\label{eq:hlambda}`:
    `factorOpB_mul_factorOpA_eq`, `factorOpA_mul_factorOpB_eq`.
  - `\label{prop:formsa}`, `\label{eq:piThtau}`: `eval_pi_mul_evalAnalytic_hatTau_eq`,
    `factorizations_of_hatTau_eigenfunction`, `pi_mul_apply_hatTauRat_eq`,
    `factorizations_of_hatTauRat_eigenfunction`.

## Formalization Notes

None in Sections 4.1–4.2.
-/

public section

noncomputable section

open Filter MeasureTheory Polynomial Set
open scoped Papers.arxiv_2110_04059 RealInnerProductSpace Topology

namespace Papers.arxiv_2110_04059

/-! ### Private Helpers -/

private lemma denom_one_sub_X_sq (x : ℝ) : (1 - RatFunc.X ^ 2 : RatFunc ℝ).denom.eval x ≠ 0 :=
  denom_sub_eval_ne_zero (by simp) (denom_pow_eval_ne_zero (by simp) 2)

private lemma evalReal_one_sub_X_sq (x : ℝ) :
    evalReal (1 - RatFunc.X ^ 2 : RatFunc ℝ) x = 1 - x ^ 2 := by
  rw [evalReal_sub (by simp) (denom_pow_eval_ne_zero (by simp) 2), evalReal_one,
    evalReal_pow (by simp), evalReal_X]

private lemma one_sub_X_sq_ne_zero : (1 - RatFunc.X ^ 2 : RatFunc ℝ) ≠ 0 := fun h ↦ by
  have hv := congrArg (fun f ↦ evalReal f 0) h
  rw [evalReal_one_sub_X_sq, evalReal_zero] at hv; norm_num at hv

private lemma denom_neg_two (x : ℝ) : (-(2 : RatFunc ℝ)).denom.eval x ≠ 0 := by
  rw [denom_neg, ← map_ofNat RatFunc.C 2]; exact denom_C_eval_ne_zero 2 x

private lemma evalReal_neg_two (x : ℝ) : evalReal (-(2 : RatFunc ℝ)) x = -2 := by
  rw [evalReal_neg, ← map_ofNat RatFunc.C 2, evalReal_C]

private lemma denom_poly_div (p q : ℝ[X]) {x : ℝ} (hq : q.eval x ≠ 0) :
    (algebraMap ℝ[X] (RatFunc ℝ) p / algebraMap ℝ[X] (RatFunc ℝ) q).denom.eval x ≠ 0 :=
  denom_div_eval_ne_zero (by simp) (by simpa using hq)

private lemma evalReal_poly_div (p q : ℝ[X]) {x : ℝ} (hq : q.eval x ≠ 0) :
    evalReal (algebraMap ℝ[X] (RatFunc ℝ) p / algebraMap ℝ[X] (RatFunc ℝ) q) x =
      p.eval x / q.eval x := by
  rw [evalReal_div (by simp) (by simp) (by simpa using hq), evalReal_algebraMap,
    evalReal_algebraMap]

private lemma deriv_eval_poly (p : ℝ[X]) :
    (_root_.deriv fun s : ℝ ↦ p.eval s) = fun s ↦ p.derivative.eval s :=
  funext fun s ↦ (p.hasDerivAt s).deriv

private lemma deriv_deriv_eval_poly (p : ℝ[X]) (z : ℝ) :
    _root_.deriv (_root_.deriv fun s : ℝ ↦ p.eval s) z = p.derivative.derivative.eval z := by
  rw [deriv_eval_poly]; exact (p.derivative.hasDerivAt z).deriv

private lemma hasDerivAt_one_sub_sq_rpow (p : ℝ) {z : ℝ} (hz : z ∈ Set.Ioo (-1 : ℝ) 1) :
    HasDerivAt (fun t : ℝ ↦ (1 - t ^ 2) ^ p) (-2 * p * z * (1 - z ^ 2) ^ (p - 1)) z := by
  have hpos : 0 < 1 - z ^ 2 := by nlinarith [hz.1, hz.2]
  have hbase : HasDerivAt (fun t : ℝ ↦ 1 - t ^ 2) (-2 * z) z := by
    have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * z) z := by simpa using hasDerivAt_pow 2 z
    simpa using (hasDerivAt_const z (1 : ℝ)).fun_sub hsq
  convert hbase.rpow_const (p := p) (Or.inl hpos.ne') using 1; ring

private lemma coeff_mul_add_of_natDegree_le {p q : ℝ[X]} {m n : ℕ}
    (hp : p.natDegree ≤ m) (hq : q.natDegree ≤ n) :
    (p * q).coeff (m + n) = p.coeff m * q.coeff n := by
  rw [Polynomial.coeff_mul, Finset.sum_eq_single (m, n)]
  · intro x hx hne
    rw [Finset.mem_antidiagonal] at hx
    by_cases h1 : m < x.1
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hp h1), zero_mul]
    · have h2 : n < x.2 := by
        have hxne : x.1 ≠ m ∨ x.2 ≠ n := by
          by_contra h; push Not at h; exact hne (Prod.ext h.1 h.2)
        omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hq h2), mul_zero]
  · intro hm; exact (hm (Finset.mem_antidiagonal.mpr rfl)).elim

private lemma natDegree_X_mul_derivative_le (p : ℝ[X]) :
    (X * p.derivative).natDegree ≤ p.natDegree := by
  by_cases hd : p.derivative = 0
  · simp [hd]
  · have hlt := Polynomial.natDegree_derivative_lt fun h0 ↦
      hd (Polynomial.derivative_eq_zero.mpr h0)
    rw [Polynomial.natDegree_X_mul hd]; omega

private lemma coeff_X_mul_derivative_self (p : ℝ[X]) :
    (X * p.derivative).coeff p.natDegree = (p.natDegree : ℝ) * p.leadingCoeff := by
  cases hdeg : p.natDegree with
  | zero => simp [Polynomial.derivative_eq_zero.mpr hdeg]
  | succ k =>
    rw [Polynomial.coeff_X_mul, Polynomial.coeff_derivative, Polynomial.leadingCoeff, hdeg]
    push_cast; ring

private lemma natDegree_X_sq_mul_second_derivative_le (p : ℝ[X]) :
    (X ^ 2 * p.derivative.derivative).natDegree ≤ p.natDegree := by
  by_cases hdd : p.derivative.derivative = 0
  · simp [hdd]
  · have hd : p.derivative ≠ 0 := fun h0 ↦ hdd (by simp [h0])
    have hlt1 := Polynomial.natDegree_derivative_lt fun h0 ↦
      hd (Polynomial.derivative_eq_zero.mpr h0)
    have hlt2 := Polynomial.natDegree_derivative_lt fun h0 ↦
      hdd (Polynomial.derivative_eq_zero.mpr h0)
    rw [Polynomial.natDegree_mul (pow_ne_zero 2 Polynomial.X_ne_zero) hdd,
      Polynomial.natDegree_X_pow]; omega

private lemma coeff_X_sq_mul_second_derivative_self (p : ℝ[X]) :
    (X ^ 2 * p.derivative.derivative).coeff p.natDegree =
      (p.natDegree : ℝ) * ((p.natDegree : ℝ) - 1) * p.leadingCoeff := by
  cases hdeg : p.natDegree with
  | zero => simp [Polynomial.derivative_eq_zero.mpr hdeg]
  | succ k =>
    cases k with
    | zero =>
      have hlt := Polynomial.natDegree_derivative_lt (by omega : p.natDegree ≠ 0)
      simp [Polynomial.derivative_eq_zero.mpr (by omega : p.derivative.natDegree = 0)]
    | succ k' =>
      rw [Polynomial.coeff_X_pow_mul, Polynomial.coeff_derivative, Polynomial.coeff_derivative,
        Polynomial.leadingCoeff, hdeg]
      push_cast; ring

private lemma linearOp_mul_linearOp (a₁ b₁ a₂ b₂ : RatFunc ℝ) :
    (DiffOp.C a₁ * DiffOp.D + DiffOp.C b₁) * (DiffOp.C a₂ * DiffOp.D + DiffOp.C b₂) =
      secondOrderOp (a₁ * a₂)
        (a₁ * RatFunc.deriv a₂ + a₁ * b₂ + b₁ * a₂)
        (a₁ * RatFunc.deriv b₂ + b₁ * b₂) := by
  have h1 := DiffOp.D_mul_C a₂
  have h2 := DiffOp.D_mul_C b₂
  rw [secondOrderOp_def, DiffOp.C_mul, DiffOp.C_add, DiffOp.C_add, DiffOp.C_mul, DiffOp.C_mul,
    DiffOp.C_mul, DiffOp.C_add, DiffOp.C_mul, DiffOp.C_mul, sq]
  calc
    (DiffOp.C a₁ * DiffOp.D + DiffOp.C b₁) * (DiffOp.C a₂ * DiffOp.D + DiffOp.C b₂)
        = DiffOp.C a₁ * (DiffOp.D * DiffOp.C a₂) * DiffOp.D +
            DiffOp.C a₁ * (DiffOp.D * DiffOp.C b₂) +
            DiffOp.C b₁ * DiffOp.C a₂ * DiffOp.D + DiffOp.C b₁ * DiffOp.C b₂ := by noncomm_ring
    _ = DiffOp.C a₁ * (DiffOp.C a₂ * DiffOp.D + DiffOp.C (RatFunc.deriv a₂)) * DiffOp.D +
          DiffOp.C a₁ * (DiffOp.C b₂ * DiffOp.D + DiffOp.C (RatFunc.deriv b₂)) +
          DiffOp.C b₁ * DiffOp.C a₂ * DiffOp.D + DiffOp.C b₁ * DiffOp.C b₂ := by rw [h1, h2]
    _ = _ := by noncomm_ring

private lemma evalAnalytic_linear (a b : RatFunc ℝ) (y : ℝ → ℝ) (z : ℝ) :
    (DiffOp.C a * DiffOp.D + DiffOp.C b).evalAnalytic y z =
      evalReal a z * _root_.deriv y z + evalReal b z * y z := by
  have hdeg : (DiffOp.C a * DiffOp.D + DiffOp.C b).natDegree ≤ 1 := by
    refine TauCeti.OreExtension.natDegree_le_iff.mpr fun i hi ↦ ?_
    rw [TauCeti.OreExtension.coeff_add, DiffOp.coeff_C_mul, DiffOp.coeff_D, DiffOp.coeff_C]
    simp [show i ≠ 1 by omega, show i ≠ 0 by omega]
  rw [DiffOp.evalAnalytic_eq_sum_range _ y z hdeg, Finset.sum_range_succ, Finset.sum_range_one]
  simp [TauCeti.OreExtension.coeff_add, DiffOp.coeff_C_mul, DiffOp.coeff_D, DiffOp.coeff_C,
    add_comm]

private lemma secondOrderOp_sub_C (p q r c : RatFunc ℝ) :
    secondOrderOp p q r - DiffOp.C c = secondOrderOp p q (r - c) := by
  rw [secondOrderOp_def, secondOrderOp_def, DiffOp.C_sub, add_sub_assoc]

private lemma deriv_one_sub_X_sq :
    RatFunc.deriv (1 - RatFunc.X ^ 2 : RatFunc ℝ) = -(2 : RatFunc ℝ) * RatFunc.X := by
  rw [RatFunc.deriv_sub, RatFunc.deriv_one, RatFunc.deriv_pow, RatFunc.deriv_X]
  simp only [Nat.cast_ofNat, mul_one]; ring

/-! ### Section 4.1: Definition of Exceptional Gegenbauer Operators and Polynomials -/

/-- The second-order rational differential expression `T_τ^{(α)}(z, D_z)` of Definition 4.1:
`(1 - X^2) D^2 + (-2(1 - X^2)(τ'/τ) - (2α + 1) X) D + ((1 - X^2)(τ''/τ) + (2α - 1) X (τ'/τ))`. -/
noncomputable def exceptionalGegenbauerOp (α : ℝ) (τ : ℝ[X]) : DiffOp ℝ :=
  secondOrderOp
    (1 - RatFunc.X ^ 2)
    (-(2 : RatFunc ℝ) * (1 - RatFunc.X ^ 2) *
        (algebraMap ℝ[X] (RatFunc ℝ) τ.derivative / algebraMap ℝ[X] (RatFunc ℝ) τ) -
      RatFunc.C (2 * α + 1) * RatFunc.X)
    ((1 - RatFunc.X ^ 2) *
        (algebraMap ℝ[X] (RatFunc ℝ) τ.derivative.derivative / algebraMap ℝ[X] (RatFunc ℝ) τ) +
      RatFunc.C (2 * α - 1) * RatFunc.X *
        (algebraMap ℝ[X] (RatFunc ℝ) τ.derivative / algebraMap ℝ[X] (RatFunc ℝ) τ))

/-- Definitional expansion of `exceptionalGegenbauerOp`. -/
theorem exceptionalGegenbauerOp_def (α : ℝ) (τ : ℝ[X]) :
    exceptionalGegenbauerOp α τ =
      secondOrderOp
        (1 - RatFunc.X ^ 2)
        (-(2 : RatFunc ℝ) * (1 - RatFunc.X ^ 2) *
            (algebraMap ℝ[X] (RatFunc ℝ) τ.derivative / algebraMap ℝ[X] (RatFunc ℝ) τ) -
          RatFunc.C (2 * α + 1) * RatFunc.X)
        ((1 - RatFunc.X ^ 2) *
            (algebraMap ℝ[X] (RatFunc ℝ) τ.derivative.derivative / algebraMap ℝ[X] (RatFunc ℝ) τ) +
          RatFunc.C (2 * α - 1) * RatFunc.X *
            (algebraMap ℝ[X] (RatFunc ℝ) τ.derivative / algebraMap ℝ[X] (RatFunc ℝ) τ)) := by
  rfl

/-- At `τ = 1`, `exceptionalGegenbauerOp α 1` reduces to the classical Gegenbauer operator
`(1 - X^2) D^2 - (2α + 1) X D`. -/
@[simp, grind =]
theorem exceptionalGegenbauerOp_one (α : ℝ) :
    exceptionalGegenbauerOp α 1 =
      secondOrderOp (1 - RatFunc.X ^ 2) (-(RatFunc.C (2 * α + 1) * RatFunc.X)) 0 := by
  simp [exceptionalGegenbauerOp_def]

/-- Every operator `exceptionalGegenbauerOp α τ` has exact order `2`. -/
theorem isOrder_two_exceptionalGegenbauerOp (α : ℝ) (τ : ℝ[X]) :
    (exceptionalGegenbauerOp α τ).IsOrder 2 := by
  rw [exceptionalGegenbauerOp_def, isOrder_secondOrderOp_iff]; exact one_sub_X_sq_ne_zero

/-- `exceptionalGegenbauerOp α τ` is regular at every real point `x` where `τ(x) ≠ 0`. -/
theorem isRegularAt_exceptionalGegenbauerOp (α : ℝ) {τ : ℝ[X]} {x : ℝ} (hτx : τ.eval x ≠ 0) :
    (exceptionalGegenbauerOp α τ).IsRegularAt x := by
  rw [exceptionalGegenbauerOp_def]
  have hp := denom_one_sub_X_sq x
  have hd1 := denom_poly_div τ.derivative τ hτx
  have hd2 := denom_poly_div τ.derivative.derivative τ hτx
  refine DiffOp.isRegularAt_secondOrderOp hp ?_ ?_
  · exact denom_sub_eval_ne_zero
      (denom_mul_eval_ne_zero (denom_mul_eval_ne_zero (denom_neg_two x) hp) hd1)
      (denom_mul_eval_ne_zero (denom_C_eval_ne_zero _ x) (by simp))
  · exact denom_add_eval_ne_zero (denom_mul_eval_ne_zero hp hd2)
      (denom_mul_eval_ne_zero (denom_mul_eval_ne_zero (denom_C_eval_ne_zero _ x) (by simp)) hd1)

/-- Polynomial eigenvalue equivalence: for `τ ≠ 0`, `T_τ^{(α)} π = λ π` in
`RatFunc ℝ` iff `(1 - X^2)(τ π'' - 2 τ' π' + τ'' π) - (2α + 1) X τ π' + (2α - 1) X τ' π = λ τ π`.
-/
theorem exceptionalGegenbauerOp_apply_poly_iff {α : ℝ} {τ π : ℝ[X]} {lam : ℝ} (hτ : τ ≠ 0) :
    (exceptionalGegenbauerOp α τ).apply (algebraMap ℝ[X] (RatFunc ℝ) π) =
        RatFunc.C lam * algebraMap ℝ[X] (RatFunc ℝ) π ↔
      (1 - X ^ 2) *
          (τ * π.derivative.derivative - 2 * τ.derivative * π.derivative +
            τ.derivative.derivative * π) -
        C (2 * α + 1) * X * τ * π.derivative +
        C (2 * α - 1) * X * τ.derivative * π =
      C lam * τ * π := by
  set T : RatFunc ℝ := algebraMap ℝ[X] (RatFunc ℝ) τ
  have hT : T ≠ 0 := RatFunc.algebraMap_ne_zero hτ
  rw [exceptionalGegenbauerOp_def, DiffOp.apply_secondOrderOp, RatFunc.deriv_algebraMap,
    RatFunc.deriv_algebraMap]
  have hmul : ∀ a b : RatFunc ℝ, a = b ↔ T * a = T * b :=
    fun a b ↦ ⟨fun h ↦ congrArg (T * ·) h, mul_left_cancel₀ hT⟩
  rw [hmul]
  have hlhs :
      T * ((1 - RatFunc.X ^ 2) * algebraMap ℝ[X] (RatFunc ℝ) π.derivative.derivative +
          (-(2 : RatFunc ℝ) * (1 - RatFunc.X ^ 2) *
              (algebraMap ℝ[X] (RatFunc ℝ) τ.derivative / T) -
            RatFunc.C (2 * α + 1) * RatFunc.X) *
            algebraMap ℝ[X] (RatFunc ℝ) π.derivative +
          ((1 - RatFunc.X ^ 2) *
              (algebraMap ℝ[X] (RatFunc ℝ) τ.derivative.derivative / T) +
            RatFunc.C (2 * α - 1) * RatFunc.X *
              (algebraMap ℝ[X] (RatFunc ℝ) τ.derivative / T)) *
            algebraMap ℝ[X] (RatFunc ℝ) π) =
      algebraMap ℝ[X] (RatFunc ℝ)
        ((1 - X ^ 2) *
            (τ * π.derivative.derivative - 2 * τ.derivative * π.derivative +
              τ.derivative.derivative * π) -
          C (2 * α + 1) * X * τ * π.derivative +
          C (2 * α - 1) * X * τ.derivative * π) := by
    simp only [map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, RatFunc.algebraMap_X,
      RatFunc.algebraMap_C]
    field_simp [hT]; ring
  have hrhs : T * (RatFunc.C lam * algebraMap ℝ[X] (RatFunc ℝ) π) =
      algebraMap ℝ[X] (RatFunc ℝ) (C lam * τ * π) := by
    simp only [map_mul, RatFunc.algebraMap_C]; ring
  rw [hlhs, hrhs]
  exact ⟨fun h ↦ RatFunc.algebraMap_injective ℝ h, fun h ↦ congrArg _ h⟩

/-- Explicit real-analytic evaluation of `exceptionalGegenbauerOp α τ` on any function `y : ℝ → ℝ`
at a point `x` where `τ(x) ≠ 0`. -/
theorem evalAnalytic_exceptionalGegenbauerOp (α : ℝ) {τ : ℝ[X]} (y : ℝ → ℝ) {x : ℝ}
    (hτx : τ.eval x ≠ 0) :
    (exceptionalGegenbauerOp α τ).evalAnalytic y x =
      (1 - x ^ 2) * _root_.deriv (_root_.deriv y) x +
        (-2 * (1 - x ^ 2) * (τ.derivative.eval x / τ.eval x) - (2 * α + 1) * x) *
          _root_.deriv y x +
        ((1 - x ^ 2) * (τ.derivative.derivative.eval x / τ.eval x) +
          (2 * α - 1) * x * (τ.derivative.eval x / τ.eval x)) * y x := by
  have hp := denom_one_sub_X_sq x
  have hd1 := denom_poly_div τ.derivative τ hτx
  have hd2 := denom_poly_div τ.derivative.derivative τ hτx
  have hc1 := denom_C_eval_ne_zero (2 * α + 1) x
  have hc2 := denom_C_eval_ne_zero (2 * α - 1) x
  rw [exceptionalGegenbauerOp_def, DiffOp.evalAnalytic_secondOrderOp, evalReal_one_sub_X_sq,
    evalReal_sub (denom_mul_eval_ne_zero (denom_mul_eval_ne_zero (denom_neg_two x) hp) hd1)
      (denom_mul_eval_ne_zero hc1 (by simp)),
    evalReal_mul (denom_mul_eval_ne_zero (denom_neg_two x) hp) hd1,
    evalReal_mul (denom_neg_two x) hp, evalReal_neg_two, evalReal_one_sub_X_sq,
    evalReal_poly_div _ _ hτx, evalReal_mul hc1 (by simp), evalReal_C, evalReal_X,
    evalReal_add (denom_mul_eval_ne_zero hp hd2)
      (denom_mul_eval_ne_zero (denom_mul_eval_ne_zero hc2 (by simp)) hd1),
    evalReal_mul hp hd2, evalReal_one_sub_X_sq, evalReal_poly_div _ _ hτx,
    evalReal_mul (denom_mul_eval_ne_zero hc2 (by simp)) hd1,
    evalReal_mul hc2 (by simp), evalReal_C, evalReal_X, evalReal_poly_div _ _ hτx]

/-- A polynomial sequence `π : ℕ → ℝ[X]` is an exceptional Gegenbauer eigenfamily for `(α, τ)`
(Definition 4.1). -/
def IsExceptionalGegenbauerEigenFamily (α : ℝ) (τ : ℝ[X]) (π : ℕ → ℝ[X]) : Prop :=
  τ ≠ 0 ∧ (∀ i, π i ≠ 0) ∧
    (∀ i, ∃ lam : ℝ,
      (exceptionalGegenbauerOp α τ).apply (algebraMap ℝ[X] (RatFunc ℝ) (π i)) =
        RatFunc.C lam * algebraMap ℝ[X] (RatFunc ℝ) (π i)) ∧
    Function.Injective (fun i ↦ (π i).natDegree) ∧
    (Set.univ \ Set.range (fun i ↦ (π i).natDegree)).Finite

/-- Definitional expansion of `IsExceptionalGegenbauerEigenFamily`. -/
theorem isExceptionalGegenbauerEigenFamily_def (α : ℝ) (τ : ℝ[X]) (π : ℕ → ℝ[X]) :
    IsExceptionalGegenbauerEigenFamily α τ π =
      (τ ≠ 0 ∧ (∀ i, π i ≠ 0) ∧
        (∀ i, ∃ lam : ℝ,
          (exceptionalGegenbauerOp α τ).apply (algebraMap ℝ[X] (RatFunc ℝ) (π i)) =
            RatFunc.C lam * algebraMap ℝ[X] (RatFunc ℝ) (π i)) ∧
        Function.Injective (fun i ↦ (π i).natDegree) ∧
        (Set.univ \ Set.range (fun i ↦ (π i).natDegree)).Finite) := by
  rfl

@[simp, grind =]
theorem isExceptionalGegenbauerEigenFamily_iff {α : ℝ} {τ : ℝ[X]} {π : ℕ → ℝ[X]} :
    IsExceptionalGegenbauerEigenFamily α τ π ↔
      τ ≠ 0 ∧ (∀ i, π i ≠ 0) ∧
        (∀ i, ∃ lam : ℝ,
          (exceptionalGegenbauerOp α τ).apply (algebraMap ℝ[X] (RatFunc ℝ) (π i)) =
            RatFunc.C lam * algebraMap ℝ[X] (RatFunc ℝ) (π i)) ∧
        Function.Injective (fun i ↦ (π i).natDegree) ∧
        (Set.univ \ Set.range (fun i ↦ (π i).natDegree)).Finite := Iff.rfl

/-- `exceptionalGegenbauerOp α τ` is an exceptional Gegenbauer operator (Definition 4.1). -/
def IsExceptionalGegenbauerOp (α : ℝ) (τ : ℝ[X]) : Prop :=
  ∃ π, IsExceptionalGegenbauerEigenFamily α τ π

/-- Definitional expansion of `IsExceptionalGegenbauerOp`. -/
theorem isExceptionalGegenbauerOp_def (α : ℝ) (τ : ℝ[X]) :
    IsExceptionalGegenbauerOp α τ = ∃ π, IsExceptionalGegenbauerEigenFamily α τ π := by rfl

@[simp, grind =]
theorem isExceptionalGegenbauerOp_iff {α : ℝ} {τ : ℝ[X]} :
    IsExceptionalGegenbauerOp α τ ↔ ∃ π, IsExceptionalGegenbauerEigenFamily α τ π := Iff.rfl

/-- The exceptional Gegenbauer weight `W_τ^{(α)}(z) = (1 - z^2)^{α - 1/2} / τ(z)^2`
(Definition 4.2). -/
def gegenbauerWeight (α : ℝ) (τ : ℝ[X]) (z : ℝ) : ℝ :=
  (1 - z ^ 2) ^ (α - 1 / 2) / (τ.eval z) ^ 2

/-- Definitional expansion of `gegenbauerWeight`. -/
theorem gegenbauerWeight_def (α : ℝ) (τ : ℝ[X]) (z : ℝ) :
    gegenbauerWeight α τ z = (1 - z ^ 2) ^ (α - 1 / 2) / (τ.eval z) ^ 2 := by rfl

@[simp, grind =]
theorem gegenbauerWeight_one (α : ℝ) (z : ℝ) :
    gegenbauerWeight α 1 z = (1 - z ^ 2) ^ (α - 1 / 2) := by
  simp [gegenbauerWeight_def]

/-- The Borel orthogonality measure `W_τ^{(α)}(z) dz` supported on `(-1, 1]`. -/
def gegenbauerMeasure (α : ℝ) (τ : ℝ[X]) : Measure ℝ :=
  MeasureTheory.weightedIntervalMeasure (gegenbauerWeight α τ) (-1) 1

/-- Definitional expansion of `gegenbauerMeasure`. -/
theorem gegenbauerMeasure_def (α : ℝ) (τ : ℝ[X]) :
    gegenbauerMeasure α τ =
      MeasureTheory.weightedIntervalMeasure (gegenbauerWeight α τ) (-1) 1 := by
  rfl

/-- Squared `L²([-1, 1], W_τ^{(α)})` norm `∫_{-1}^{1} π(z)^2 W_τ^{(α)}(z) dz`. -/
def gegenbauerNorm (α : ℝ) (τ π : ℝ[X]) : ℝ :=
  ∫ z in (-1 : ℝ)..1, (π.eval z) ^ 2 * gegenbauerWeight α τ z

/-- Definitional expansion of `gegenbauerNorm`. -/
theorem gegenbauerNorm_def (α : ℝ) (τ π : ℝ[X]) :
    gegenbauerNorm α τ π = ∫ z in (-1 : ℝ)..1, (π.eval z) ^ 2 * gegenbauerWeight α τ z := by rfl

/-- A family `π : ℕ → ℝ[X]` of exceptional Gegenbauer polynomials (Definition 4.2). -/
def IsExceptionalGegenbauerPolys (α : ℝ) (τ : ℝ[X]) (π : ℕ → ℝ[X]) : Prop :=
  (∀ z ∈ Set.Icc (-1 : ℝ) 1, τ.eval z ≠ 0) ∧
    IsExceptionalGegenbauerEigenFamily α τ π ∧
    (∀ f : ℝ → ℝ, MemLp f 2 (gegenbauerMeasure α τ) →
      (∀ i : ℕ, ∫ z, f z * (π i).eval z ∂(gegenbauerMeasure α τ) = 0) →
      f =ᵐ[gegenbauerMeasure α τ] 0)

/-- Definitional expansion of `IsExceptionalGegenbauerPolys`. -/
theorem isExceptionalGegenbauerPolys_def (α : ℝ) (τ : ℝ[X]) (π : ℕ → ℝ[X]) :
    IsExceptionalGegenbauerPolys α τ π =
      ((∀ z ∈ Set.Icc (-1 : ℝ) 1, τ.eval z ≠ 0) ∧
        IsExceptionalGegenbauerEigenFamily α τ π ∧
        (∀ f : ℝ → ℝ, MemLp f 2 (gegenbauerMeasure α τ) →
          (∀ i : ℕ, ∫ z, f z * (π i).eval z ∂(gegenbauerMeasure α τ) = 0) →
          f =ᵐ[gegenbauerMeasure α τ] 0)) := by
  rfl

@[simp, grind =]
theorem isExceptionalGegenbauerPolys_iff {α : ℝ} {τ : ℝ[X]} {π : ℕ → ℝ[X]} :
    IsExceptionalGegenbauerPolys α τ π ↔
      (∀ z ∈ Set.Icc (-1 : ℝ) 1, τ.eval z ≠ 0) ∧
        IsExceptionalGegenbauerEigenFamily α τ π ∧
        (∀ f : ℝ → ℝ, MemLp f 2 (gegenbauerMeasure α τ) →
          (∀ i : ℕ, ∫ z, f z * (π i).eval z ∂(gegenbauerMeasure α τ) = 0) →
          f =ᵐ[gegenbauerMeasure α τ] 0) := Iff.rfl

/-- Strict positivity of `gegenbauerWeight α τ` on `(-1, 1)` when `τ` avoids zeros on `[-1, 1]`. -/
theorem gegenbauerWeight_pos (α : ℝ) {τ : ℝ[X]} (hτ : ∀ z ∈ Set.Icc (-1 : ℝ) 1, τ.eval z ≠ 0)
    {z : ℝ} (hz : z ∈ Set.Ioo (-1 : ℝ) 1) : 0 < gegenbauerWeight α τ z := by
  rw [gegenbauerWeight_def]
  exact div_pos (Real.rpow_pos_of_pos (by nlinarith [hz.1, hz.2]) _)
    (sq_pos_of_ne_zero (hτ z (Set.Ioo_subset_Icc_self hz)))

/-- Nonnegativity of `gegenbauerWeight α τ` on `[-1, 1]`. -/
theorem gegenbauerWeight_nonneg (α : ℝ) (τ : ℝ[X]) {z : ℝ} (hz : z ∈ Set.Icc (-1 : ℝ) 1) :
    0 ≤ gegenbauerWeight α τ z := by
  rw [gegenbauerWeight_def]
  exact div_nonneg (Real.rpow_nonneg (by nlinarith [hz.1, hz.2]) _) (sq_nonneg _)

/-- Measurability of `gegenbauerWeight α τ`. -/
theorem measurable_gegenbauerWeight (α : ℝ) (τ : ℝ[X]) : Measurable (gegenbauerWeight α τ) := by
  have hfun : gegenbauerWeight α τ = fun z : ℝ ↦ (1 - z ^ 2) ^ (α - 1 / 2) / (τ.eval z) ^ 2 := rfl
  rw [hfun]
  exact ((continuous_const.sub (continuous_pow 2)).measurable.pow_const _).div
    ((τ.continuous.pow 2).measurable)

/-- Every function continuous on `[-1, 1]` is interval-integrable against `gegenbauerWeight α τ`
when `-1 / 2 < α` and `τ` does not vanish on `[-1, 1]`. -/
theorem intervalIntegrable_gegenbauerWeight_mul {α : ℝ} (hα : -1 / 2 < α) {τ : ℝ[X]}
    (hτ : ∀ z ∈ Set.Icc (-1 : ℝ) 1, τ.eval z ≠ 0) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc (-1 : ℝ) 1)) :
    IntervalIntegrable (fun z ↦ gegenbauerWeight α τ z * g z) volume (-1) 1 := by
  have hcont : ContinuousOn (fun z ↦ ((τ.eval z) ^ 2)⁻¹ * g z) (Set.Icc (-1 : ℝ) 1) :=
    ((τ.continuous.continuousOn.pow 2).inv₀ fun z hz ↦ pow_ne_zero 2 (hτ z hz)).mul hg
  refine (Polynomial.intervalIntegrable_jacobiWeight_mul (α := α - 1 / 2) (β := α - 1 / 2)
    (by linarith) (by linarith) hcont).congr_ae ?_
  rw [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
  rw [gegenbauerWeight_def, div_eq_mul_inv, show 1 - z ^ 2 = (1 - z) * (1 + z) by ring,
    Real.mul_rpow (sub_nonneg.mpr hz.2) (by linarith [hz.1])]; ring

/-- Integrability of `gegenbauerWeight α τ` on `(-1, 1]` for `-1 / 2 < α` and `τ ≠ 0` on
`[-1, 1]`. -/
theorem integrableOn_gegenbauerWeight {α : ℝ} (hα : -1 / 2 < α) {τ : ℝ[X]}
    (hτ : ∀ z ∈ Set.Icc (-1 : ℝ) 1, τ.eval z ≠ 0) :
    IntegrableOn (gegenbauerWeight α τ) (Set.Ioc (-1 : ℝ) 1) volume := by
  have hint := intervalIntegrable_gegenbauerWeight_mul hα hτ (g := fun _ ↦ (1 : ℝ))
    continuousOn_const
  simp_rw [mul_one] at hint
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (-1 : ℝ) ≤ 1)).mp hint

/-- For `-1 / 2 < α` and `τ` nonvanishing on `[-1, 1]`, `gegenbauerMeasure α τ` is finite. -/
theorem isFiniteMeasure_gegenbauerMeasure {α : ℝ} (hα : -1 / 2 < α) {τ : ℝ[X]}
    (hτ : ∀ z ∈ Set.Icc (-1 : ℝ) 1, τ.eval z ≠ 0) :
    IsFiniteMeasure (gegenbauerMeasure α τ) :=
  MeasureTheory.isFiniteMeasure_weightedIntervalMeasure (integrableOn_gegenbauerWeight hα hτ)

/-- Every real polynomial lies in `L²(gegenbauerMeasure α τ)` for `-1 / 2 < α` and `τ ≠ 0` on
`[-1, 1]`. -/
theorem memLp_two_eval_gegenbauerMeasure {α : ℝ} (hα : -1 / 2 < α) {τ : ℝ[X]}
    (hτ : ∀ z ∈ Set.Icc (-1 : ℝ) 1, τ.eval z ≠ 0) (p : ℝ[X]) :
    MemLp (fun z : ℝ ↦ p.eval z) 2 (gegenbauerMeasure α τ) := by
  have : IsFiniteMeasure (gegenbauerMeasure α τ) := isFiniteMeasure_gegenbauerMeasure hα hτ
  have hae : ∀ᵐ z ∂(gegenbauerMeasure α τ), z ∈ Set.Icc (-1 : ℝ) 1 := by
    rw [ae_iff]; exact MeasureTheory.weightedIntervalMeasure_compl_Icc_eq_zero _ _ _
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn p.continuous.continuousOn
  refine MemLp.of_bound p.continuous.aestronglyMeasurable C ?_
  filter_upwards [hae] with z hz; exact hC z hz

/-- Bochner integration against `gegenbauerMeasure α τ` equals the weighted interval integral. -/
theorem integral_gegenbauerMeasure_eq_intervalIntegral (α : ℝ) (τ : ℝ[X]) (f : ℝ → ℝ) :
    ∫ z, f z ∂(gegenbauerMeasure α τ) = ∫ z in (-1 : ℝ)..1, gegenbauerWeight α τ z * f z := by
  refine MeasureTheory.integral_weightedIntervalMeasure_eq_intervalIntegral
    (by norm_num : (-1 : ℝ) ≤ 1) (measurable_gegenbauerWeight α τ).aemeasurable ?_ f
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
  exact gegenbauerWeight_nonneg α τ (Set.Ioc_subset_Icc_self hz)

/-- At `τ = 1`, `gegenbauerMeasure α 1` coincides with
`Polynomial.jacobiMeasure (α - 1 / 2) (α - 1 / 2)`. -/
theorem gegenbauerMeasure_one_eq_jacobiMeasure (α : ℝ) :
    gegenbauerMeasure α 1 = Polynomial.jacobiMeasure (α - 1 / 2) (α - 1 / 2) := by
  rw [gegenbauerMeasure_def, MeasureTheory.weightedIntervalMeasure_def,
    Polynomial.jacobiMeasure_def]
  refine withDensity_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
  rw [gegenbauerWeight_one, Polynomial.jacobiWeight_def,
    show 1 - z ^ 2 = (1 - z) * (1 + z) by ring,
    Real.mul_rpow (sub_nonneg.mpr hz.2) (by linarith [hz.1])]

/-- Hilbert-space completeness equivalence: the orthogonal-complement-is-zero condition in
`IsExceptionalGegenbauerPolys` is equivalent to density of `span ℝ {π_i}` in
`Lp ℝ 2 (gegenbauerMeasure α τ)`. -/
theorem isComplete_gegenbauerMeasure_iff_topologicalClosure {α : ℝ} (hα : -1 / 2 < α) {τ : ℝ[X]}
    (hτ : ∀ z ∈ Set.Icc (-1 : ℝ) 1, τ.eval z ≠ 0) (π : ℕ → ℝ[X]) :
    (∀ f : ℝ → ℝ, MemLp f 2 (gegenbauerMeasure α τ) →
      (∀ i : ℕ, ∫ z, f z * (π i).eval z ∂(gegenbauerMeasure α τ) = 0) →
      f =ᵐ[gegenbauerMeasure α τ] 0) ↔
    (Submodule.span ℝ (Set.range fun i ↦
      (memLp_two_eval_gegenbauerMeasure hα hτ (π i)).toLp
        (fun z ↦ (π i).eval z))).topologicalClosure = ⊤ := by
  set μ := gegenbauerMeasure α τ
  set g : ℕ → Lp ℝ 2 μ := fun i ↦
    (memLp_two_eval_gegenbauerMeasure hα hτ (π i)).toLp (fun z ↦ (π i).eval z)
  have hinner : ∀ (F : Lp ℝ 2 μ) (i : ℕ), ⟪g i, F⟫ = ∫ z, F z * (π i).eval z ∂μ := fun F i ↦ by
    rw [MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(memLp_two_eval_gegenbauerMeasure hα hτ (π i)).coeFn_toLp] with z hz
    rw [hz, RCLike.inner_apply, RCLike.conj_to_real]
  rw [Submodule.topologicalClosure_eq_top_iff]
  constructor
  · intro hcomp
    rw [Submodule.eq_bot_iff]
    intro F hF
    rw [Submodule.mem_orthogonal] at hF
    exact Lp.eq_zero_iff_ae_eq_zero.mpr <| hcomp F (Lp.memLp F) fun i ↦ by
      rw [← hinner F i]; exact hF (g i) (Submodule.subset_span ⟨i, rfl⟩)
  · intro hbot f hf hzero
    let F : Lp ℝ 2 μ := hf.toLp f
    have hF_orth : F ∈ (Submodule.span ℝ (Set.range g))ᗮ := by
      rw [Submodule.mem_orthogonal]
      intro u hu
      refine Submodule.span_induction ?_ (by simp)
        (fun x y _ _ hx hy ↦ by rw [inner_add_left, hx, hy, add_zero])
        (fun c x _ hx ↦ by rw [inner_smul_left, hx, mul_zero]) hu
      rintro _ ⟨i, rfl⟩
      rw [hinner F i, ← hzero i]
      refine integral_congr_ae ?_
      filter_upwards [hf.coeFn_toLp] with z hz; rw [hz]
    rw [hbot, Submodule.mem_bot] at hF_orth
    exact hf.coeFn_toLp.symm.trans (Lp.eq_zero_iff_ae_eq_zero.mp hF_orth)

/-! ### Section 4.1: Lemma 4.3 (Eigenvalue Formula) -/

/-- **Lemma 4.3**: every nonzero
eigenpolynomial `π` of `exceptionalGegenbauerOp α τ` (with `τ ≠ 0`) has eigenvalue
`λ = -d (2α + d)`, where `d = deg π - deg τ ∈ ℤ`. -/
theorem eigenvalue_eq_of_exceptionalGegenbauerOp {α : ℝ} {τ π : ℝ[X]} {lam : ℝ}
    (hτ : τ ≠ 0) (hπ : π ≠ 0)
    (heig : (exceptionalGegenbauerOp α τ).apply (algebraMap ℝ[X] (RatFunc ℝ) π) =
      RatFunc.C lam * algebraMap ℝ[X] (RatFunc ℝ) π) :
    lam = -(((π.natDegree : ℤ) - (τ.natDegree : ℤ) : ℤ) : ℝ) *
      (2 * α + (((π.natDegree : ℤ) - (τ.natDegree : ℤ) : ℤ) : ℝ)) := by
  have hpoly := (exceptionalGegenbauerOp_apply_poly_iff hτ).mp heig
  set m : ℕ := τ.natDegree
  set n : ℕ := π.natDegree
  have hrearr :
      (τ * π.derivative.derivative - 2 * τ.derivative * π.derivative +
          τ.derivative.derivative * π) -
        τ * (X ^ 2 * π.derivative.derivative) +
        C 2 * ((X * τ.derivative) * (X * π.derivative)) -
        (X ^ 2 * τ.derivative.derivative) * π -
        C (2 * α + 1) * (τ * (X * π.derivative)) +
        C (2 * α - 1) * ((X * τ.derivative) * π) =
      C lam * (τ * π) := by
    rw [← mul_assoc (C lam), ← hpoly]; simp only [map_ofNat]; ring
  have hc := congrArg (fun p : ℝ[X] ↦ p.coeff (m + n)) hrearr
  have hlow1 : (τ * π.derivative.derivative).coeff (m + n) = 0 := by
    by_cases hdd : π.derivative.derivative = 0
    · simp [hdd]
    · have hd : π.derivative ≠ 0 := fun h0 ↦ hdd (by simp [h0])
      have h1 := Polynomial.natDegree_derivative_lt fun h0 ↦
        hd (Polynomial.derivative_eq_zero.mpr h0)
      have h2 := Polynomial.natDegree_derivative_lt fun h0 ↦
        hdd (Polynomial.derivative_eq_zero.mpr h0)
      refine Polynomial.coeff_eq_zero_of_natDegree_lt ?_
      rw [Polynomial.natDegree_mul hτ hdd]; omega
  have hlow2 : (2 * τ.derivative * π.derivative).coeff (m + n) = 0 := by
    by_cases hτd : τ.derivative = 0
    · simp [hτd]
    · by_cases hπd : π.derivative = 0
      · simp [hπd]
      · have h1 := Polynomial.natDegree_derivative_lt fun h0 ↦
          hτd (Polynomial.derivative_eq_zero.mpr h0)
        have h2 := Polynomial.natDegree_derivative_lt fun h0 ↦
          hπd (Polynomial.derivative_eq_zero.mpr h0)
        refine Polynomial.coeff_eq_zero_of_natDegree_lt ?_
        have h2ne : (2 : ℝ[X]) ≠ 0 := by norm_num
        rw [mul_assoc, Polynomial.natDegree_mul h2ne (mul_ne_zero hτd hπd),
          Polynomial.natDegree_mul hτd hπd, Polynomial.natDegree_ofNat]; omega
  have hlow3 : (τ.derivative.derivative * π).coeff (m + n) = 0 := by
    by_cases hdd : τ.derivative.derivative = 0
    · simp [hdd]
    · have hd : τ.derivative ≠ 0 := fun h0 ↦ hdd (by simp [h0])
      have h1 := Polynomial.natDegree_derivative_lt fun h0 ↦
        hd (Polynomial.derivative_eq_zero.mpr h0)
      have h2 := Polynomial.natDegree_derivative_lt fun h0 ↦
        hdd (Polynomial.derivative_eq_zero.mpr h0)
      refine Polynomial.coeff_eq_zero_of_natDegree_lt ?_
      rw [Polynomial.natDegree_mul hdd hπ]; omega
  simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul, hlow1, hlow2,
    hlow3, sub_zero, add_zero, zero_sub] at hc
  rw [coeff_mul_add_of_natDegree_le le_rfl (natDegree_X_sq_mul_second_derivative_le π),
    coeff_mul_add_of_natDegree_le (natDegree_X_mul_derivative_le τ)
      (natDegree_X_mul_derivative_le π),
    coeff_mul_add_of_natDegree_le (natDegree_X_sq_mul_second_derivative_le τ) le_rfl,
    coeff_mul_add_of_natDegree_le le_rfl (natDegree_X_mul_derivative_le π),
    coeff_mul_add_of_natDegree_le (natDegree_X_mul_derivative_le τ) le_rfl,
    coeff_mul_add_of_natDegree_le le_rfl le_rfl,
    coeff_X_sq_mul_second_derivative_self π, coeff_X_sq_mul_second_derivative_self τ,
    coeff_X_mul_derivative_self τ, coeff_X_mul_derivative_self π] at hc
  have hlc : τ.leadingCoeff * π.leadingCoeff ≠ 0 :=
    mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hτ) (Polynomial.leadingCoeff_ne_zero.mpr hπ)
  have hfactor :
      (-((n : ℝ) * ((n : ℝ) - 1)) + 2 * ((m : ℝ) * (n : ℝ)) - (m : ℝ) * ((m : ℝ) - 1) -
          (2 * α + 1) * (n : ℝ) + (2 * α - 1) * (m : ℝ)) * (τ.leadingCoeff * π.leadingCoeff) =
        lam * (τ.leadingCoeff * π.leadingCoeff) := by
    change _ = lam * (τ.leadingCoeff * π.leadingCoeff) at hc
    have hτlc : τ.coeff m = τ.leadingCoeff := rfl
    have hπlc : π.coeff n = π.leadingCoeff := rfl
    rw [hτlc, hπlc] at hc; linear_combination hc
  rw [← mul_right_cancel₀ hlc hfactor]; push_cast; ring

/-! ### Section 4.1: Lemma 4.4 (Sturm–Liouville Symmetry and Orthogonality) -/

private lemma hasDerivAt_gegenbauerSL_weight {α : ℝ} {τ : ℝ[X]} {z : ℝ}
    (hz : z ∈ Set.Ioo (-1 : ℝ) 1) (hτz : τ.eval z ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ (1 - t ^ 2) * gegenbauerWeight α τ t)
      ((-2 * (1 - z ^ 2) * (τ.derivative.eval z / τ.eval z) - (2 * α + 1) * z) *
        gegenbauerWeight α τ z) z := by
  have hpos : 0 < 1 - z ^ 2 := by nlinarith [hz.1, hz.2]
  have h1 := hasDerivAt_one_sub_sq_rpow (α + 1 / 2) hz
  have h2 : HasDerivAt (fun t : ℝ ↦ (τ.eval t) ^ 2) (2 * τ.eval z * τ.derivative.eval z) z := by
    convert (τ.hasDerivAt z).pow 2 using 1; ring
  have hev : (fun t : ℝ ↦ (1 - t ^ 2) * gegenbauerWeight α τ t) =ᶠ[𝓝 z]
      fun t : ℝ ↦ (1 - t ^ 2) ^ (α + 1 / 2) / (τ.eval t) ^ 2 := by
    filter_upwards [isOpen_Ioo.mem_nhds hz] with t ht
    rw [gegenbauerWeight_def, ← mul_div_assoc, show α + 1 / 2 = (α - 1 / 2) + 1 by ring,
      Real.rpow_add_one (by nlinarith [ht.1, ht.2] : 1 - t ^ 2 ≠ 0), mul_comm]
  refine ((h1.div h2 (pow_ne_zero 2 hτz)).congr_of_eventuallyEq hev).congr_deriv ?_
  rw [gegenbauerWeight_def, show α + 1 / 2 - 1 = α - 1 / 2 by ring,
    show α + 1 / 2 = (α - 1 / 2) + 1 by ring, Real.rpow_add_one hpos.ne']
  field_simp [hτz]; ring

/-- Pointwise Sturm–Liouville Lagrange identity: on
`(-1, 1)` away from zeros of `τ`, the derivative of `P_τ^{(α)} (u v' - u' v)` equals
`W_τ^{(α)} (u T_τ^{(α)} v - v T_τ^{(α)} u)`. -/
theorem hasDerivAt_gegenbauerSL_wronskian {α : ℝ} {τ : ℝ[X]} {u v : ℝ → ℝ} {z : ℝ}
    (hz : z ∈ Set.Ioo (-1 : ℝ) 1) (hτz : τ.eval z ≠ 0)
    (hu : DifferentiableAt ℝ u z) (hu' : DifferentiableAt ℝ (_root_.deriv u) z)
    (hv : DifferentiableAt ℝ v z) (hv' : DifferentiableAt ℝ (_root_.deriv v) z) :
    HasDerivAt
      (fun t : ℝ ↦ (1 - t ^ 2) ^ (α + 1 / 2) / (τ.eval t) ^ 2 *
        (u t * _root_.deriv v t - _root_.deriv u t * v t))
      (gegenbauerWeight α τ z *
        (u z * (exceptionalGegenbauerOp α τ).evalAnalytic v z -
          v z * (exceptionalGegenbauerOp α τ).evalAnalytic u z)) z := by
  let p : ℝ → ℝ := fun t ↦ 1 - t ^ 2
  let q : ℝ → ℝ := fun t ↦ -2 * (1 - t ^ 2) * (τ.derivative.eval t / τ.eval t) - (2 * α + 1) * t
  let r : ℝ → ℝ := fun t ↦ (1 - t ^ 2) * (τ.derivative.derivative.eval t / τ.eval t) +
    (2 * α - 1) * t * (τ.derivative.eval t / τ.eval t)
  have hgreen := Polynomial.hasDerivAt_pearson_wronskian (p := p) (q := q) (r := r)
    (W := gegenbauerWeight α τ) (u := v) (v := u)
    (hasDerivAt_gegenbauerSL_weight hz hτz) hv hv' hu hu'
  have hev : (fun t : ℝ ↦ (1 - t ^ 2) ^ (α + 1 / 2) / (τ.eval t) ^ 2 *
        (u t * _root_.deriv v t - _root_.deriv u t * v t)) =ᶠ[𝓝 z]
      fun t : ℝ ↦ p t * gegenbauerWeight α τ t *
        (_root_.deriv v t * u t - v t * _root_.deriv u t) := by
    filter_upwards [isOpen_Ioo.mem_nhds hz] with t ht
    dsimp only [p]
    rw [gegenbauerWeight_def, ← mul_div_assoc, show α + 1 / 2 = (α - 1 / 2) + 1 by ring,
      Real.rpow_add_one (by nlinarith [ht.1, ht.2] : 1 - t ^ 2 ≠ 0)]; ring
  refine (hgreen.congr_of_eventuallyEq hev).congr_deriv ?_
  rw [Polynomial.sturmLiouvilleAnalyticOp_def, Polynomial.sturmLiouvilleAnalyticOp_def,
    evalAnalytic_exceptionalGegenbauerOp α u hτz, evalAnalytic_exceptionalGegenbauerOp α v hτz]
  dsimp only [p, q, r]; ring

private lemma continuousOn_gegenbauerSL_wronskian {α : ℝ} (hα : -1 / 2 < α) {τ : ℝ[X]}
    (hτ : ∀ z ∈ Set.Icc (-1 : ℝ) 1, τ.eval z ≠ 0) (π₁ π₂ : ℝ[X]) :
    ContinuousOn (fun t : ℝ ↦ (1 - t ^ 2) ^ (α + 1 / 2) / (τ.eval t) ^ 2 *
      (π₁.eval t * _root_.deriv (fun s ↦ π₂.eval s) t -
        _root_.deriv (fun s ↦ π₁.eval s) t * π₂.eval t)) (Set.Icc (-1 : ℝ) 1) := by
  simp only [deriv_eval_poly]
  have hpow : Continuous fun t : ℝ ↦ (1 - t ^ 2) ^ (α + 1 / 2) :=
    (continuous_const.sub (continuous_pow 2)).rpow_const fun _ ↦ Or.inr (by linarith)
  exact (hpow.continuousOn.div (τ.continuous.continuousOn.pow 2)
    fun z hz ↦ pow_ne_zero 2 (hτ z hz)).mul
    ((π₁.continuous.mul π₂.derivative.continuous).sub
      (π₁.derivative.continuous.mul π₂.continuous)).continuousOn

private lemma evalAnalytic_poly_of_apply_eq {α : ℝ} {τ π : ℝ[X]} {lam z : ℝ}
    (hτz : τ.eval z ≠ 0)
    (heig : (exceptionalGegenbauerOp α τ).apply (algebraMap ℝ[X] (RatFunc ℝ) π) =
      RatFunc.C lam * algebraMap ℝ[X] (RatFunc ℝ) π) :
    (exceptionalGegenbauerOp α τ).evalAnalytic (fun t ↦ π.eval t) z = lam * π.eval z := by
  have h1 := DiffOp.evalAnalytic_evalReal (f := algebraMap ℝ[X] (RatFunc ℝ) π)
    (isRegularAt_exceptionalGegenbauerOp α hτz) (by simp)
  have hfun : evalReal (algebraMap ℝ[X] (RatFunc ℝ) π) = fun t ↦ π.eval t :=
    funext (evalReal_algebraMap π)
  rw [hfun] at h1
  rw [h1, heig, evalReal_mul (denom_C_eval_ne_zero _ z) (by simp), evalReal_C, evalReal_algebraMap]

/-- Integral Lagrange–Green identity for polynomials on `[-1, 1]` when `-1 / 2 < α` and `τ` does
not vanish on `[-1, 1]`. -/
theorem intervalIntegral_gegenbauer_lagrange {α : ℝ} (hα : -1 / 2 < α) {τ : ℝ[X]}
    (hτ : ∀ z ∈ Set.Icc (-1 : ℝ) 1, τ.eval z ≠ 0) (π₁ π₂ : ℝ[X]) :
    ∫ z in (-1 : ℝ)..1,
      gegenbauerWeight α τ z *
        (π₁.eval z * (exceptionalGegenbauerOp α τ).evalAnalytic (fun t ↦ π₂.eval t) z -
          π₂.eval z * (exceptionalGegenbauerOp α τ).evalAnalytic (fun t ↦ π₁.eval t) z) = 0 := by
  have hcont_op : ∀ p : ℝ[X], ContinuousOn
      (fun z ↦ (exceptionalGegenbauerOp α τ).evalAnalytic (fun t ↦ p.eval t) z)
      (Set.Icc (-1 : ℝ) 1) := fun p ↦ by
    have hcont : ContinuousOn (fun z : ℝ ↦
        (1 - z ^ 2) * p.derivative.derivative.eval z +
          (-2 * (1 - z ^ 2) * (τ.derivative.eval z / τ.eval z) - (2 * α + 1) * z) *
            p.derivative.eval z +
          ((1 - z ^ 2) * (τ.derivative.derivative.eval z / τ.eval z) +
            (2 * α - 1) * z * (τ.derivative.eval z / τ.eval z)) * p.eval z)
        (Set.Icc (-1 : ℝ) 1) := by
      have hq1 : ContinuousOn (fun z ↦ τ.derivative.eval z / τ.eval z) (Set.Icc (-1 : ℝ) 1) :=
        τ.derivative.continuous.continuousOn.div τ.continuous.continuousOn hτ
      have hq2 : ContinuousOn (fun z ↦ τ.derivative.derivative.eval z / τ.eval z)
          (Set.Icc (-1 : ℝ) 1) :=
        τ.derivative.derivative.continuous.continuousOn.div τ.continuous.continuousOn hτ
      have hp1 : ContinuousOn (fun z : ℝ ↦ 1 - z ^ 2) (Set.Icc (-1 : ℝ) 1) :=
        (continuous_const.sub (continuous_pow 2)).continuousOn
      exact ((hp1.mul p.derivative.derivative.continuous.continuousOn).add
        ((((continuousOn_const.mul hp1).mul hq1).sub
          (continuousOn_const.mul continuousOn_id)).mul p.derivative.continuous.continuousOn)).add
        (((hp1.mul hq2).add
          ((continuousOn_const.mul continuousOn_id).mul hq1)).mul p.continuous.continuousOn)
    exact hcont.congr fun z hz ↦ by
      rw [evalAnalytic_exceptionalGegenbauerOp α (fun t ↦ p.eval t) (hτ z hz),
        deriv_deriv_eval_poly, deriv_eval_poly]
  have hF_deriv : ∀ z ∈ Set.Ioo (-1 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ (1 - t ^ 2) ^ (α + 1 / 2) / (τ.eval t) ^ 2 *
          (π₁.eval t * _root_.deriv (fun s ↦ π₂.eval s) t -
            _root_.deriv (fun s ↦ π₁.eval s) t * π₂.eval t))
        (gegenbauerWeight α τ z *
          (π₁.eval z * (exceptionalGegenbauerOp α τ).evalAnalytic (fun t ↦ π₂.eval t) z -
            π₂.eval z * (exceptionalGegenbauerOp α τ).evalAnalytic (fun t ↦ π₁.eval t) z)) z :=
    fun z hz ↦ hasDerivAt_gegenbauerSL_wronskian hz (hτ z (Set.Ioo_subset_Icc_self hz))
      (π₁.hasDerivAt z).differentiableAt
      (by rw [deriv_eval_poly]; exact (π₁.derivative.hasDerivAt z).differentiableAt)
      (π₂.hasDerivAt z).differentiableAt
      (by rw [deriv_eval_poly]; exact (π₂.derivative.hasDerivAt z).differentiableAt)
  have hint := intervalIntegrable_gegenbauerWeight_mul hα hτ
    ((π₁.continuous.continuousOn.mul (hcont_op π₂)).sub
      (π₂.continuous.continuousOn.mul (hcont_op π₁)))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num : (-1 : ℝ) ≤ 1)
    (continuousOn_gegenbauerSL_wronskian hα hτ π₁ π₂) hF_deriv hint]
  have hne : α + 1 / 2 ≠ 0 := by linarith
  norm_num [Real.zero_rpow hne]

/-- Distinct-degree eigenpolynomials of `exceptionalGegenbauerOp α τ` have distinct eigenvalues
whenever `-1 / 2 < α` and `τ` has no zeros in `[-1, 1]`. -/
theorem eigenvalue_ne_of_natDegree_ne {α : ℝ} (hα : -1 / 2 < α) {τ π₁ π₂ : ℝ[X]}
    {lam₁ lam₂ : ℝ} (hτ : ∀ z ∈ Set.Icc (-1 : ℝ) 1, τ.eval z ≠ 0)
    (hπ₁ : π₁ ≠ 0) (hπ₂ : π₂ ≠ 0)
    (heig₁ : (exceptionalGegenbauerOp α τ).apply (algebraMap ℝ[X] (RatFunc ℝ) π₁) =
      RatFunc.C lam₁ * algebraMap ℝ[X] (RatFunc ℝ) π₁)
    (heig₂ : (exceptionalGegenbauerOp α τ).apply (algebraMap ℝ[X] (RatFunc ℝ) π₂) =
      RatFunc.C lam₂ * algebraMap ℝ[X] (RatFunc ℝ) π₂)
    (hdeg : π₁.natDegree ≠ π₂.natDegree) : lam₁ ≠ lam₂ := by
  intro heq; subst heq
  let F : ℝ → ℝ := fun t ↦ (1 - t ^ 2) ^ (α + 1 / 2) / (τ.eval t) ^ 2 *
    (π₁.eval t * _root_.deriv (fun s ↦ π₂.eval s) t -
      _root_.deriv (fun s ↦ π₁.eval s) t * π₂.eval t)
  have hF_deriv0 : ∀ z ∈ Set.Ioo (-1 : ℝ) 1, HasDerivAt F 0 z := fun z hz ↦ by
    have hτz := hτ z (Set.Ioo_subset_Icc_self hz)
    refine (hasDerivAt_gegenbauerSL_wronskian (α := α) hz hτz
      (π₁.hasDerivAt z).differentiableAt
      (by rw [deriv_eval_poly]; exact (π₁.derivative.hasDerivAt z).differentiableAt)
      (π₂.hasDerivAt z).differentiableAt
      (by rw [deriv_eval_poly]; exact (π₂.derivative.hasDerivAt z).differentiableAt)).congr_deriv ?_
    rw [evalAnalytic_poly_of_apply_eq hτz heig₁, evalAnalytic_poly_of_apply_eq hτz heig₂]; ring
  have hF_zero : ∀ z ∈ Set.Ioo (-1 : ℝ) 1, F z = 0 := fun z hz ↦ by
    obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope F (fun _ ↦ 0) hz.1
      ((continuousOn_gegenbauerSL_wronskian hα hτ π₁ π₂).mono fun t ht ↦ ⟨ht.1, ht.2.trans hz.2.le⟩)
      (fun t ht ↦ hF_deriv0 t ⟨ht.1, ht.2.trans hz.2⟩)
    have hF_neg1 : F (-1) = 0 := by
      dsimp only [F]; norm_num [Real.zero_rpow (by linarith : α + 1 / 2 ≠ 0)]
    rw [hF_neg1, sub_zero] at hc
    exact (div_eq_zero_iff.mp hc.symm).resolve_right (by linarith [hz.1])
  have hwr_poly : π₁ * π₂.derivative - π₁.derivative * π₂ = 0 := by
    apply Polynomial.eq_of_infinite_eval_eq
    refine (Set.Ioo_infinite (by norm_num : (-1 : ℝ) < 1)).mono fun z hz ↦ ?_
    have hFz := hF_zero z hz
    dsimp only [F] at hFz
    simp only [deriv_eval_poly] at hFz
    have hfac : 0 < (1 - z ^ 2) ^ (α + 1 / 2) / (τ.eval z) ^ 2 :=
      div_pos (Real.rpow_pos_of_pos (by nlinarith [hz.1, hz.2]) _)
        (sq_pos_of_ne_zero (hτ z (Set.Ioo_subset_Icc_self hz)))
    simpa [Polynomial.eval_sub, Polynomial.eval_mul] using
      (mul_eq_zero.mp hFz).resolve_left hfac.ne'
  have hrat_deriv : RatFunc.deriv (algebraMap ℝ[X] (RatFunc ℝ) π₂ /
      algebraMap ℝ[X] (RatFunc ℝ) π₁) = 0 := by
    rw [RatFunc.deriv_div, show π₂.derivative * π₁ - π₂ * π₁.derivative = 0 by
      linear_combination hwr_poly, map_zero, zero_div]
  obtain ⟨c, hc⟩ := RatFunc.eq_C_of_deriv_eq_zero hrat_deriv
  have hπ₂_eq : π₂ = C c * π₁ := RatFunc.algebraMap_injective ℝ <| by
    rw [map_mul, RatFunc.algebraMap_C, ← hc, div_mul_cancel₀ _ (RatFunc.algebraMap_ne_zero hπ₁)]
  have hc0 : c ≠ 0 := fun h0 ↦ hπ₂ (by simp [hπ₂_eq, h0])
  exact hdeg (by rw [hπ₂_eq, Polynomial.natDegree_C_mul hc0])

/-- **Lemma 4.4**: distinct eigenpolynomials of an
exceptional Gegenbauer eigenfamily with `-1 / 2 < α` and `τ` nonvanishing on `[-1, 1]` are
orthogonal with respect to `gegenbauerWeight α τ` on `[-1, 1]`. -/
theorem integral_mul_gegenbauerWeight_eq_zero {α : ℝ} (hα : -1 / 2 < α) {τ : ℝ[X]}
    {π : ℕ → ℝ[X]} (hτ : ∀ z ∈ Set.Icc (-1 : ℝ) 1, τ.eval z ≠ 0)
    (hfam : IsExceptionalGegenbauerEigenFamily α τ π) {i j : ℕ} (hij : i ≠ j) :
    ∫ z in (-1 : ℝ)..1, (π i).eval z * (π j).eval z * gegenbauerWeight α τ z = 0 := by
  obtain ⟨_, hne, heig, hinj, _⟩ := hfam
  obtain ⟨lam₁, hlam₁⟩ := heig i
  obtain ⟨lam₂, hlam₂⟩ := heig j
  have hlam_ne := eigenvalue_ne_of_natDegree_ne hα hτ (hne i) (hne j) hlam₁ hlam₂
    (fun h ↦ hij (hinj h))
  have hlag := intervalIntegral_gegenbauer_lagrange hα hτ (π i) (π j)
  have hcongr :
      ∫ z in (-1 : ℝ)..1, gegenbauerWeight α τ z *
          ((π i).eval z * (exceptionalGegenbauerOp α τ).evalAnalytic (fun t ↦ (π j).eval t) z -
            (π j).eval z * (exceptionalGegenbauerOp α τ).evalAnalytic (fun t ↦ (π i).eval t) z) =
      (lam₂ - lam₁) *
        ∫ z in (-1 : ℝ)..1, (π i).eval z * (π j).eval z * gegenbauerWeight α τ z := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun z hz ↦ ?_
    rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hz
    rw [evalAnalytic_poly_of_apply_eq (hτ z hz) hlam₁,
      evalAnalytic_poly_of_apply_eq (hτ z hz) hlam₂]; ring
  rw [hcongr] at hlag
  exact (mul_eq_zero.mp hlag).resolve_left (sub_ne_zero.mpr hlam_ne.symm)

/-- Strict positivity of `gegenbauerNorm α τ π` for every nonzero polynomial `π` when
`-1 / 2 < α` and `τ` does not vanish on `[-1, 1]`. -/
theorem gegenbauerNorm_pos {α : ℝ} (hα : -1 / 2 < α) {τ π : ℝ[X]}
    (hτ : ∀ z ∈ Set.Icc (-1 : ℝ) 1, τ.eval z ≠ 0) (hπ : π ≠ 0) :
    0 < gegenbauerNorm α τ π := by
  rw [gegenbauerNorm_def]
  have hint := (intervalIntegrable_gegenbauerWeight_mul hα hτ (g := fun z ↦ (π.eval z) ^ 2)
    (π.continuous.continuousOn.pow 2)).congr fun z _ ↦ mul_comm _ _
  have hnonneg : 0 ≤ᵐ[volume.restrict (Set.uIoc (-1 : ℝ) 1)]
      fun z ↦ (π.eval z) ^ 2 * gegenbauerWeight α τ z := by
    rw [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
    exact mul_nonneg (sq_nonneg _) (gegenbauerWeight_nonneg α τ (Set.Ioc_subset_Icc_self hz))
  rw [intervalIntegral.integral_pos_iff_support_of_nonneg_ae' hnonneg hint]
  have hsub : Set.Ioo (-1 : ℝ) 1 \ (π.roots.toFinset : Set ℝ) ⊆
      Function.support (fun z ↦ (π.eval z) ^ 2 * gegenbauerWeight α τ z) ∩ Set.Ioc (-1 : ℝ) 1 := by
    intro z hz
    have hπz : π.eval z ≠ 0 := fun h0 ↦
      hz.2 (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hπ).mpr h0))
    exact ⟨(mul_pos (sq_pos_of_ne_zero hπz) (gegenbauerWeight_pos α hτ hz.1)).ne',
      Set.Ioo_subset_Ioc_self hz.1⟩
  have hmeas : 0 < volume (Set.Ioo (-1 : ℝ) 1 \ (π.roots.toFinset : Set ℝ)) := by
    rw [measure_sdiff_null ((Finset.finite_toSet _).measure_zero volume), Real.volume_Ioo]; norm_num
  exact ⟨by norm_num, lt_of_lt_of_le hmeas (measure_mono hsub)⟩

/-- Polynomial Sturm–Liouville weight factor `(1 - X^2)^{⌊α - 1/2⌋₊ + 1} ∈ ℝ[X]` matching
`(1 - z^2)^{α + 1/2}` when `α` is a positive half-integer. -/
noncomputable def gegenbauerSLPoly (α : ℝ) : ℝ[X] :=
  (1 - X ^ 2) ^ (⌊α - 1 / 2⌋₊ + 1)

/-- Definitional expansion of `gegenbauerSLPoly`. -/
theorem gegenbauerSLPoly_def (α : ℝ) :
    gegenbauerSLPoly α = (1 - X ^ 2) ^ (⌊α - 1 / 2⌋₊ + 1) := by rfl

/-- Purely algebraic Lagrange identity in `RatFunc ℝ` for positive half-integer `α`:
`(P_α (π₁ π₂' - π₁' π₂) / τ^2)' = (λ₂ - λ₁) (π₁ π₂ W_α) / τ^2`. -/
theorem deriv_gegenbauerSLPoly_wronskian_div_sq {α : ℝ} (hα : IsPosHalfInt α)
    {τ π₁ π₂ : ℝ[X]} {lam₁ lam₂ : ℝ} (hτ : τ ≠ 0)
    (heig₁ : (exceptionalGegenbauerOp α τ).apply (algebraMap ℝ[X] (RatFunc ℝ) π₁) =
      RatFunc.C lam₁ * algebraMap ℝ[X] (RatFunc ℝ) π₁)
    (heig₂ : (exceptionalGegenbauerOp α τ).apply (algebraMap ℝ[X] (RatFunc ℝ) π₂) =
      RatFunc.C lam₂ * algebraMap ℝ[X] (RatFunc ℝ) π₂) :
    RatFunc.deriv
        (algebraMap ℝ[X] (RatFunc ℝ)
            (gegenbauerSLPoly α * (π₁ * π₂.derivative - π₁.derivative * π₂)) /
          algebraMap ℝ[X] (RatFunc ℝ) (τ ^ 2)) =
      RatFunc.C (lam₂ - lam₁) *
          algebraMap ℝ[X] (RatFunc ℝ) (π₁ * π₂ * gegenbauerWeightPoly α) /
        algebraMap ℝ[X] (RatFunc ℝ) (τ ^ 2) := by
  have hp₁ := (exceptionalGegenbauerOp_apply_poly_iff hτ).mp heig₁
  have hp₂ := (exceptionalGegenbauerOp_apply_poly_iff hτ).mp heig₂
  have hP_eq : gegenbauerSLPoly α = (1 - X ^ 2) * gegenbauerWeightPoly α := by
    rw [gegenbauerSLPoly_def, gegenbauerWeightPoly_def, pow_succ']
  have hP_deriv : (gegenbauerSLPoly α).derivative =
      -C (2 * α + 1) * X * gegenbauerWeightPoly α := by
    rw [gegenbauerSLPoly_def, Polynomial.derivative_pow, Polynomial.derivative_sub,
      Polynomial.derivative_one, Polynomial.derivative_X_pow]
    simp only [Nat.add_sub_cancel, zero_sub, Nat.cast_ofNat, ← gegenbauerWeightPoly_def,
      show (2 : ℕ) - 1 = 1 from rfl, pow_one, map_ofNat]
    have hcast : ((⌊α - 1 / 2⌋₊ + 1 : ℕ) : ℝ) * (-2 : ℝ) = -(2 * α + 1) := by
      push_cast; rw [hα.cast_floor_sub_half]; ring
    have hC : C (((⌊α - 1 / 2⌋₊ + 1 : ℕ) : ℝ) * (-2 : ℝ)) = -C (2 * α + 1) := by
      rw [hcast, map_neg]
    simp only [map_mul, map_neg, map_ofNat] at hC
    rw [← hC]; ring
  rw [RatFunc.deriv_div]
  have hnum :
      (gegenbauerSLPoly α * (π₁ * π₂.derivative - π₁.derivative * π₂)).derivative * τ ^ 2 -
        gegenbauerSLPoly α * (π₁ * π₂.derivative - π₁.derivative * π₂) * (τ ^ 2).derivative =
      C (lam₂ - lam₁) * (π₁ * π₂ * gegenbauerWeightPoly α) * τ ^ 2 := by
    rw [Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_mul,
      Polynomial.derivative_mul, Polynomial.derivative_pow, hP_deriv, hP_eq]
    simp only [Nat.cast_ofNat, map_sub, map_ofNat, show (2 : ℕ) - 1 = 1 from rfl, pow_one]
    linear_combination
      gegenbauerWeightPoly α * τ * π₁ * hp₂ - gegenbauerWeightPoly α * τ * π₂ * hp₁
  have hτ2 : algebraMap ℝ[X] (RatFunc ℝ) (τ ^ 2) ≠ 0 :=
    RatFunc.algebraMap_ne_zero (pow_ne_zero 2 hτ)
  rw [hnum, map_mul, map_mul, RatFunc.algebraMap_C, map_pow (algebraMap ℝ[X] (RatFunc ℝ)) (τ ^ 2)]
  field_simp [hτ2]

/-! ### Section 4.1: Classical Gegenbauer Base Case (`τ = 1`) -/

/-- The classical Gegenbauer polynomial `C_i^{(α)}` is an eigenpolynomial of
`exceptionalGegenbauerOp α 1` with eigenvalue `-i (2α + i)`. -/
theorem exceptionalGegenbauerOp_one_gegenbauerPoly (α : ℝ) (i : ℕ) :
    (exceptionalGegenbauerOp α 1).apply
        (algebraMap ℝ[X] (RatFunc ℝ) (Polynomial.gegenbauerPoly ℝ α i)) =
      RatFunc.C (-(i : ℝ) * (2 * α + i)) *
        algebraMap ℝ[X] (RatFunc ℝ) (Polynomial.gegenbauerPoly ℝ α i) := by
  rw [exceptionalGegenbauerOp_apply_poly_iff (one_ne_zero : (1 : ℝ[X]) ≠ 0)]
  have hode := Polynomial.gegenbauerPoly_ode ℝ α i
  simp only [Polynomial.derivative_one, Polynomial.derivative_zero, mul_zero, zero_mul, sub_zero,
    add_zero, one_mul, mul_one, map_neg, map_mul, map_add, map_ofNat] at hode ⊢
  linear_combination hode

/-- For `0 < α`, the classical Gegenbauer polynomials `{C_i^{(α)}}_{i ∈ ℕ}` form a family of
exceptional Gegenbauer polynomials with `τ = 1`. -/
theorem isExceptionalGegenbauerPolys_classical {α : ℝ} (hα : 0 < α) :
    IsExceptionalGegenbauerPolys α 1 (Polynomial.gegenbauerPoly ℝ α) := by
  refine ⟨fun _ _ ↦ by simp, ⟨one_ne_zero, fun i h0 ↦ ?_, fun i ↦
      ⟨-(i : ℝ) * (2 * α + i), exceptionalGegenbauerOp_one_gegenbauerPoly α i⟩,
      fun i j hij ↦ by simpa only [Polynomial.natDegree_gegenbauerPoly hα] using hij, ?_⟩,
    fun f hf hzero ↦ ?_⟩
  · have hpos := Polynomial.eval_one_gegenbauerPoly_pos hα i
    rw [h0, Polynomial.eval_zero] at hpos; exact lt_irrefl 0 hpos
  · have hrange : Set.range (fun i : ℕ ↦ (Polynomial.gegenbauerPoly ℝ α i).natDegree) =
        Set.univ := by
      ext n; simp only [Set.mem_range, Set.mem_univ, iff_true]
      exact ⟨n, Polynomial.natDegree_gegenbauerPoly hα n⟩
    rw [hrange, Set.sdiff_self]; exact Set.finite_empty
  · rw [gegenbauerMeasure_one_eq_jacobiMeasure] at hf hzero ⊢
    exact Polynomial.ae_eq_zero_of_forall_integral_gegenbauerPoly_mul_eq_zero hα hf hzero

/-- For `τ = 1`, `gegenbauerNorm α 1 (C_i^{(α)})` coincides with `Polynomial.gegenbauerNormSq α i`.
-/
theorem gegenbauerNorm_classical (α : ℝ) (i : ℕ) :
    gegenbauerNorm α 1 (Polynomial.gegenbauerPoly ℝ α i) = Polynomial.gegenbauerNormSq α i := by
  rw [gegenbauerNorm_def, Polynomial.gegenbauerNormSq_def]
  exact intervalIntegral.integral_congr fun z _ ↦ by rw [gegenbauerWeight_one, mul_comm]

/-! ### Section 4.2: First-Order Factorizations of Exceptional Gegenbauer Operators -/

/-- The first-order rational operator `A_{τπ}(z, D_z) = τ⁻¹ (π D_z - π')`. -/
noncomputable def factorOpA (τ π : RatFunc ℝ) : DiffOp ℝ :=
  DiffOp.C (π / τ) * DiffOp.D - DiffOp.C (RatFunc.deriv π / τ)

/-- Definitional expansion of `factorOpA`. -/
theorem factorOpA_def (τ π : RatFunc ℝ) :
    factorOpA τ π = DiffOp.C (π / τ) * DiffOp.D - DiffOp.C (RatFunc.deriv π / τ) := by rfl

/-- Standard `firstOrderOp` form of `factorOpA τ π` when `π ≠ 0`. -/
theorem factorOpA_eq_firstOrderOp {τ π : RatFunc ℝ} (hπ : π ≠ 0) :
    factorOpA τ π = firstOrderOp (π / τ) (RatFunc.deriv π / π) := by
  rw [factorOpA_def, firstOrderOp_def, mul_sub, ← DiffOp.C_mul]; congr 2; field_simp [hπ]

/-- `factorOpA τ π` has exact order `1` whenever `τ ≠ 0` and `π ≠ 0`. -/
theorem isOrder_one_factorOpA {τ π : RatFunc ℝ} (hτ : τ ≠ 0) (hπ : π ≠ 0) :
    (factorOpA τ π).IsOrder 1 := by
  rw [factorOpA_eq_firstOrderOp hπ, isOrder_firstOrderOp_iff]; exact div_ne_zero hπ hτ

/-- Regularity of `factorOpA τ π` at any pole-free point `x` where `evalReal τ x ≠ 0`. -/
theorem isRegularAt_factorOpA {τ π : RatFunc ℝ} {x : ℝ}
    (hπ : π.denom.eval x ≠ 0) (hτx : evalReal τ x ≠ 0) :
    (factorOpA τ π).IsRegularAt x := by
  rw [factorOpA_def]
  exact ((DiffOp.isRegularAt_C (denom_div_eval_ne_zero hπ hτx)).mul (DiffOp.isRegularAt_D x)).sub
    (DiffOp.isRegularAt_C (denom_div_eval_ne_zero (denom_deriv_eval_ne_zero hπ) hτx))

/-- Algebraic action of `factorOpA τ π` on `f : RatFunc ℝ`: `(π f' - π' f) / τ`. -/
theorem factorOpA_apply (τ π f : RatFunc ℝ) :
    (factorOpA τ π).apply f = (π * RatFunc.deriv f - RatFunc.deriv π * f) / τ := by
  rw [factorOpA_def, DiffOp.apply_sub, DiffOp.apply_mul, DiffOp.apply_C, DiffOp.apply_D,
    DiffOp.apply_C]; ring

/-- `π` lies in the algebraic kernel of `factorOpA τ π`. -/
@[simp]
theorem factorOpA_apply_self (τ π : RatFunc ℝ) : (factorOpA τ π).apply π = 0 := by
  rw [factorOpA_apply]; ring

/-- The first-order rational operator
`B_{πτ}^{(α)}(z, D_z) = (1 - z^2) A_{πτ}(z, D_z) - (2α + 1) z τ π⁻¹`. -/
noncomputable def factorOpB (α : ℝ) (π τ : RatFunc ℝ) : DiffOp ℝ :=
  DiffOp.C (1 - RatFunc.X ^ 2) * factorOpA π τ -
    DiffOp.C (RatFunc.C (2 * α + 1) * RatFunc.X * τ / π)

/-- Definitional expansion of `factorOpB`. -/
theorem factorOpB_def (α : ℝ) (π τ : RatFunc ℝ) :
    factorOpB α π τ =
      DiffOp.C (1 - RatFunc.X ^ 2) * factorOpA π τ -
        DiffOp.C (RatFunc.C (2 * α + 1) * RatFunc.X * τ / π) := by rfl

/-- Standard `firstOrderOp` form of `factorOpB α π τ` when `τ ≠ 0`. -/
theorem factorOpB_eq_firstOrderOp (α : ℝ) {π τ : RatFunc ℝ} (hτ : τ ≠ 0) :
    factorOpB α π τ =
      firstOrderOp ((1 - RatFunc.X ^ 2) * (τ / π))
        (RatFunc.deriv τ / τ + RatFunc.C (2 * α + 1) * RatFunc.X / (1 - RatFunc.X ^ 2)) := by
  rw [factorOpB_def, factorOpA_def, firstOrderOp_def, mul_sub, mul_sub, ← mul_assoc, ← DiffOp.C_mul,
    ← DiffOp.C_mul, ← DiffOp.C_mul, sub_sub, ← DiffOp.C_add]
  congr 2; field_simp [hτ, one_sub_X_sq_ne_zero]

/-- `factorOpB α π τ` has exact order `1` whenever `π ≠ 0` and `τ ≠ 0`. -/
theorem isOrder_one_factorOpB (α : ℝ) {π τ : RatFunc ℝ} (hπ : π ≠ 0) (hτ : τ ≠ 0) :
    (factorOpB α π τ).IsOrder 1 := by
  rw [factorOpB_eq_firstOrderOp α hτ, isOrder_firstOrderOp_iff]
  exact mul_ne_zero one_sub_X_sq_ne_zero (div_ne_zero hτ hπ)

/-- Regularity of `factorOpB α π τ` at any pole-free point `x` where `evalReal π x ≠ 0`. -/
theorem isRegularAt_factorOpB (α : ℝ) {π τ : RatFunc ℝ} {x : ℝ}
    (hτ : τ.denom.eval x ≠ 0) (hπx : evalReal π x ≠ 0) :
    (factorOpB α π τ).IsRegularAt x := by
  rw [factorOpB_def]
  exact ((DiffOp.isRegularAt_C (denom_one_sub_X_sq x)).mul (isRegularAt_factorOpA hτ hπx)).sub <|
    DiffOp.isRegularAt_C <| denom_div_eval_ne_zero
      (denom_mul_eval_ne_zero (denom_mul_eval_ne_zero (denom_C_eval_ne_zero _ x) (by simp)) hτ) hπx

/-- Algebraic action of `factorOpB α π τ` on `f : RatFunc ℝ`. -/
theorem factorOpB_apply (α : ℝ) (π τ f : RatFunc ℝ) :
    (factorOpB α π τ).apply f =
      (1 - RatFunc.X ^ 2) * ((τ * RatFunc.deriv f - RatFunc.deriv τ * f) / π) -
        RatFunc.C (2 * α + 1) * RatFunc.X * τ / π * f := by
  rw [factorOpB_def, DiffOp.apply_sub, DiffOp.apply_mul, DiffOp.apply_C, factorOpA_apply,
    DiffOp.apply_C]

/-- The quasi-rational dual seed `τ̂(z) = (1 - z^2)^{-α - 1/2} τ(z)`. -/
def hatTau (α : ℝ) (τ : ℝ → ℝ) (z : ℝ) : ℝ :=
  (1 - z ^ 2) ^ (-α - 1 / 2) * τ z

/-- Definitional expansion of `hatTau`. -/
theorem hatTau_def (α : ℝ) (τ : ℝ → ℝ) (z : ℝ) :
    hatTau α τ z = (1 - z ^ 2) ^ (-α - 1 / 2) * τ z := by rfl

/-- The dual Wronskian denominator `π̂(z) = (1 - z^2)^{-α - 3/2} π(z)`. -/
def hatPi (α : ℝ) (π : ℝ → ℝ) (z : ℝ) : ℝ :=
  (1 - z ^ 2) ^ (-α - 3 / 2) * π z

/-- Definitional expansion of `hatPi`. -/
theorem hatPi_def (α : ℝ) (π : ℝ → ℝ) (z : ℝ) :
    hatPi α π z = (1 - z ^ 2) ^ (-α - 3 / 2) * π z := by rfl

private lemma factorOpA_eq_linear (τ π : RatFunc ℝ) :
    factorOpA τ π = DiffOp.C (π / τ) * DiffOp.D + DiffOp.C (-RatFunc.deriv π / τ) := by
  rw [factorOpA_def, sub_eq_add_neg, ← DiffOp.C_neg, neg_div]

private lemma factorOpB_eq_linear (α : ℝ) (π τ : RatFunc ℝ) :
    factorOpB α π τ =
      DiffOp.C ((1 - RatFunc.X ^ 2) * (τ / π)) * DiffOp.D +
        DiffOp.C (-(1 - RatFunc.X ^ 2) * (RatFunc.deriv τ / π) -
          RatFunc.C (2 * α + 1) * RatFunc.X * τ / π) := by
  rw [factorOpB_def, factorOpA_def, mul_sub, ← mul_assoc, ← DiffOp.C_mul, ← DiffOp.C_mul,
    sub_sub, sub_eq_add_neg, ← DiffOp.C_add, ← DiffOp.C_neg]
  congr 2; ring

/-- Wronskian action of `factorOpA τ π`: `(A_{τπ} y)(z) = τ(z)⁻¹ (π(z) y'(z) - π'(z) y(z))`. -/
theorem evalAnalytic_factorOpA_eq_wronskian {τ π : RatFunc ℝ} (y : ℝ → ℝ) {z : ℝ}
    (hτ : τ.denom.eval z ≠ 0) (hπ : π.denom.eval z ≠ 0) (hτz : evalReal τ z ≠ 0) :
    (factorOpA τ π).evalAnalytic y z =
      (evalReal τ z)⁻¹ * (evalReal π z * _root_.deriv y z - _root_.deriv (evalReal π) z * y z) := by
  rw [factorOpA_eq_linear, evalAnalytic_linear, evalReal_div hπ hτ hτz,
    evalReal_div (by rw [denom_neg]; exact denom_deriv_eval_ne_zero hπ) hτ hτz,
    evalReal_neg, deriv_evalReal hπ]
  ring

/-- Wronskian action of `factorOpB α π τ`: on `(-1, 1)`,
`(B_{πτ}^{(α)} y)(z) = π̂(z)⁻¹ (τ̂(z) y'(z) - τ̂'(z) y(z))`. -/
theorem evalAnalytic_factorOpB_eq_wronskian (α : ℝ) {π τ : RatFunc ℝ} (y : ℝ → ℝ) {z : ℝ}
    (hz : z ∈ Set.Ioo (-1 : ℝ) 1) (hπ : π.denom.eval z ≠ 0) (hτ : τ.denom.eval z ≠ 0)
    (hπz : evalReal π z ≠ 0) :
    (factorOpB α π τ).evalAnalytic y z =
      (hatPi α (evalReal π) z)⁻¹ *
        (hatTau α (evalReal τ) z * _root_.deriv y z -
          _root_.deriv (hatTau α (evalReal τ)) z * y z) := by
  have hpos : 0 < 1 - z ^ 2 := by nlinarith [hz.1, hz.2]
  have hpow_ne : (1 - z ^ 2) ^ (-α - 3 / 2) ≠ 0 := (Real.rpow_pos_of_pos hpos _).ne'
  have hpow_step : (1 - z ^ 2) ^ (-α - 1 / 2) = (1 - z ^ 2) ^ (-α - 3 / 2) * (1 - z ^ 2) := by
    rw [← Real.rpow_add_one hpos.ne']; ring_nf
  have hd_htau : _root_.deriv (hatTau α (evalReal τ)) z =
      (2 * α + 1) * z * (1 - z ^ 2) ^ (-α - 3 / 2) * evalReal τ z +
        (1 - z ^ 2) ^ (-α - 1 / 2) * evalReal (RatFunc.deriv τ) z := by
    have hprod := (hasDerivAt_one_sub_sq_rpow (-α - 1 / 2) hz).fun_mul (hasDerivAt_evalReal hτ)
    change HasDerivAt (hatTau α (evalReal τ)) _ z at hprod
    rw [hprod.deriv, show (-α - 1 / 2 : ℝ) - 1 = -α - 3 / 2 by ring]; ring
  have hp := denom_one_sub_X_sq z
  have hdt := denom_deriv_eval_ne_zero hτ
  have hc := denom_C_eval_ne_zero (2 * α + 1) z
  have hcx := denom_mul_eval_ne_zero hc (by simp : (RatFunc.X : RatFunc ℝ).denom.eval z ≠ 0)
  rw [factorOpB_eq_linear, evalAnalytic_linear,
    evalReal_mul hp (denom_div_eval_ne_zero hτ hπz), evalReal_one_sub_X_sq,
    evalReal_div hτ hπ hπz,
    evalReal_sub (denom_mul_eval_ne_zero (by rw [denom_neg]; exact hp)
      (denom_div_eval_ne_zero hdt hπz))
      (denom_div_eval_ne_zero (denom_mul_eval_ne_zero hcx hτ) hπz),
    evalReal_mul (by rw [denom_neg]; exact hp) (denom_div_eval_ne_zero hdt hπz),
    evalReal_neg, evalReal_one_sub_X_sq, evalReal_div hdt hπ hπz,
    evalReal_div (denom_mul_eval_ne_zero hcx hτ) hπ hπz,
    evalReal_mul hcx hτ, evalReal_mul hc (by simp), evalReal_C, evalReal_X,
    hatPi_def, hatTau_def, hd_htau, hpow_step]
  field_simp [hpow_ne, hπz]; ring

/-- **Proposition 4.5 (first factorization)**:
if `τ ≠ 0`, `π ≠ 0`, and `T_τ^{(α)} π = λ π`, then `B_{πτ}^{(α)} A_{τπ} = T_τ^{(α)} - λ`. -/
theorem factorOpB_mul_factorOpA_eq {α : ℝ} {τ π : ℝ[X]} {lam : ℝ} (hτ : τ ≠ 0) (hπ : π ≠ 0)
    (heig : (exceptionalGegenbauerOp α τ).apply (algebraMap ℝ[X] (RatFunc ℝ) π) =
      RatFunc.C lam * algebraMap ℝ[X] (RatFunc ℝ) π) :
    factorOpB α (algebraMap ℝ[X] (RatFunc ℝ) π) (algebraMap ℝ[X] (RatFunc ℝ) τ) *
        factorOpA (algebraMap ℝ[X] (RatFunc ℝ) τ) (algebraMap ℝ[X] (RatFunc ℝ) π) =
      exceptionalGegenbauerOp α τ - DiffOp.C (RatFunc.C lam) := by
  have hE := congrArg (algebraMap ℝ[X] (RatFunc ℝ))
    ((exceptionalGegenbauerOp_apply_poly_iff hτ).mp heig)
  simp only [map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, RatFunc.algebraMap_X,
    RatFunc.algebraMap_C, ← RatFunc.deriv_algebraMap] at hE
  have hT : algebraMap ℝ[X] (RatFunc ℝ) τ ≠ 0 := RatFunc.algebraMap_ne_zero hτ
  have hP : algebraMap ℝ[X] (RatFunc ℝ) π ≠ 0 := RatFunc.algebraMap_ne_zero hπ
  rw [factorOpB_eq_linear, factorOpA_eq_linear, linearOp_mul_linearOp, exceptionalGegenbauerOp_def,
    secondOrderOp_sub_C, secondOrderOp_eq_iff]
  simp only [← RatFunc.deriv_algebraMap, map_add, map_sub, map_mul, map_ofNat, map_one]
  refine ⟨by field_simp [hT, hP], ?_, ?_⟩
  · rw [RatFunc.deriv_div']; field_simp [hT, hP]; ring
  · rw [RatFunc.deriv_div', RatFunc.deriv_neg]
    field_simp [hT, hP]
    linear_combination -hE

/-- **Proposition 4.5 (second factorization)**: if `τ ≠ 0`, `π ≠ 0`, and `T_τ^{(α)} π = λ π`, then
`A_{τπ} B_{πτ}^{(α)} = T_π^{(α + 1)} - (λ + 2α + 1)`. -/
theorem factorOpA_mul_factorOpB_eq {α : ℝ} {τ π : ℝ[X]} {lam : ℝ} (hτ : τ ≠ 0) (hπ : π ≠ 0)
    (heig : (exceptionalGegenbauerOp α τ).apply (algebraMap ℝ[X] (RatFunc ℝ) π) =
      RatFunc.C lam * algebraMap ℝ[X] (RatFunc ℝ) π) :
    factorOpA (algebraMap ℝ[X] (RatFunc ℝ) τ) (algebraMap ℝ[X] (RatFunc ℝ) π) *
        factorOpB α (algebraMap ℝ[X] (RatFunc ℝ) π) (algebraMap ℝ[X] (RatFunc ℝ) τ) =
      exceptionalGegenbauerOp (α + 1) π - DiffOp.C (RatFunc.C (lam + 2 * α + 1)) := by
  have hE := congrArg (algebraMap ℝ[X] (RatFunc ℝ))
    ((exceptionalGegenbauerOp_apply_poly_iff hτ).mp heig)
  simp only [map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, RatFunc.algebraMap_X,
    RatFunc.algebraMap_C, ← RatFunc.deriv_algebraMap] at hE
  have hT : algebraMap ℝ[X] (RatFunc ℝ) τ ≠ 0 := RatFunc.algebraMap_ne_zero hτ
  have hP : algebraMap ℝ[X] (RatFunc ℝ) π ≠ 0 := RatFunc.algebraMap_ne_zero hπ
  rw [factorOpA_eq_linear, factorOpB_eq_linear, linearOp_mul_linearOp, exceptionalGegenbauerOp_def,
    secondOrderOp_sub_C, secondOrderOp_eq_iff]
  simp only [← RatFunc.deriv_algebraMap, map_add, map_sub, map_mul, map_ofNat, map_one]
  refine ⟨by field_simp [hT, hP], ?_, ?_⟩
  · rw [RatFunc.deriv_mul, deriv_one_sub_X_sq, RatFunc.deriv_div']
    field_simp [hT, hP]; ring
  · have h2 : RatFunc.deriv (2 : RatFunc ℝ) = 0 := by
      rw [← map_ofNat RatFunc.C 2, RatFunc.deriv_C]
    rw [RatFunc.deriv_sub, RatFunc.deriv_mul, RatFunc.deriv_neg, deriv_one_sub_X_sq,
      RatFunc.deriv_div', RatFunc.deriv_div', RatFunc.deriv_mul, RatFunc.deriv_mul,
      RatFunc.deriv_add, RatFunc.deriv_mul, h2, RatFunc.deriv_C,
      RatFunc.deriv_one, RatFunc.deriv_X]
    field_simp [hT, hP]
    linear_combination -hE

/-- Analytic duality identity: on `(-1, 1)` away from zeros of `π` and `τ`,
`π(z) (T_π^{(α + 1)} τ̂)(z) = τ̂(z) (T_τ^{(α)} π)(z) + (2α + 1) π(z) τ̂(z)`. -/
theorem eval_pi_mul_evalAnalytic_hatTau_eq (α : ℝ) {τ π : ℝ[X]} {z : ℝ}
    (hz : z ∈ Set.Ioo (-1 : ℝ) 1) (hπz : π.eval z ≠ 0) (hτz : τ.eval z ≠ 0) :
    π.eval z * (exceptionalGegenbauerOp (α + 1) π).evalAnalytic
        (hatTau α (fun x ↦ τ.eval x)) z =
      hatTau α (fun x ↦ τ.eval x) z *
        (exceptionalGegenbauerOp α τ).evalAnalytic (fun x ↦ π.eval x) z +
      (2 * α + 1) * π.eval z * hatTau α (fun x ↦ τ.eval x) z := by
  let f : ℝ → ℝ := fun t ↦ (1 - t ^ 2) ^ (-α - 1 / 2)
  have hpos : 0 < 1 - z ^ 2 := by nlinarith [hz.1, hz.2]
  have hf_deriv : ∀ t ∈ Set.Ioo (-1 : ℝ) 1,
      HasDerivAt f ((2 * α + 1) * t * (1 - t ^ 2) ^ (-α - 3 / 2)) t := fun t ht ↦ by
    convert hasDerivAt_one_sub_sq_rpow (-α - 1 / 2) ht using 1
    rw [show (-α - 1 / 2 : ℝ) - 1 = -α - 3 / 2 by ring]; ring
  have hf_d1 : ∀ t ∈ Set.Ioo (-1 : ℝ) 1,
      _root_.deriv f t = (2 * α + 1) * t * (1 - t ^ 2) ^ (-α - 3 / 2) :=
    fun t ht ↦ (hf_deriv t ht).deriv
  have hf_d1_eq : (1 - z ^ 2) * _root_.deriv f z = (2 * α + 1) * z * f z := by
    rw [hf_d1 z hz]; dsimp only [f]
    rw [show -α - 1 / 2 = (-α - 3 / 2) + 1 by ring, Real.rpow_add_one hpos.ne']; ring
  have hf_d2 : HasDerivAt (_root_.deriv f)
      ((2 * α + 1) * (1 - z ^ 2) ^ (-α - 3 / 2) +
        (2 * α + 1) * (2 * α + 3) * z ^ 2 * (1 - z ^ 2) ^ (-α - 5 / 2)) z := by
    have hev : _root_.deriv f =ᶠ[𝓝 z] fun t ↦ (2 * α + 1) * t * (1 - t ^ 2) ^ (-α - 3 / 2) := by
      filter_upwards [isOpen_Ioo.mem_nhds hz] with t ht; exact hf_d1 t ht
    have hmul := ((hasDerivAt_id' z).const_mul (2 * α + 1)).fun_mul
      (hasDerivAt_one_sub_sq_rpow (-α - 3 / 2) hz)
    refine (hmul.congr_of_eventuallyEq hev).congr_deriv ?_
    rw [show (-α - 3 / 2 : ℝ) - 1 = -α - 5 / 2 by ring]; ring
  have hf_d2_eq : (1 - z ^ 2) * _root_.deriv (_root_.deriv f) z =
      (2 * α + 3) * z * _root_.deriv f z + (2 * α + 1) * f z := by
    rw [hf_d2.deriv, hf_d1 z hz]; dsimp only [f]
    have h1 : (1 - z ^ 2) ^ (-α - 3 / 2) = (1 - z ^ 2) ^ (-α - 5 / 2) * (1 - z ^ 2) := by
      rw [← Real.rpow_add_one hpos.ne']; ring_nf
    have h2 : (1 - z ^ 2) ^ (-α - 1 / 2) = (1 - z ^ 2) ^ (-α - 3 / 2) * (1 - z ^ 2) := by
      rw [← Real.rpow_add_one hpos.ne']; ring_nf
    rw [h2, h1]; ring
  have hhtau_d1 : ∀ t ∈ Set.Ioo (-1 : ℝ) 1,
      _root_.deriv (hatTau α (fun x ↦ τ.eval x)) t =
        _root_.deriv f t * τ.eval t + f t * τ.derivative.eval t := fun t ht ↦ by
    have hprod := (hf_deriv t ht).fun_mul (τ.hasDerivAt t)
    change HasDerivAt (hatTau α (fun x ↦ τ.eval x)) _ t at hprod
    rw [hprod.deriv, hf_d1 t ht]
  have hhtau_d2 : _root_.deriv (_root_.deriv (hatTau α (fun x ↦ τ.eval x))) z =
      _root_.deriv (_root_.deriv f) z * τ.eval z +
        2 * _root_.deriv f z * τ.derivative.eval z + f z * τ.derivative.derivative.eval z := by
    have hev : _root_.deriv (hatTau α (fun x ↦ τ.eval x)) =ᶠ[𝓝 z]
        fun t ↦ _root_.deriv f t * τ.eval t + f t * τ.derivative.eval t := by
      filter_upwards [isOpen_Ioo.mem_nhds hz] with t ht; exact hhtau_d1 t ht
    have hd := (hf_d2.fun_mul (τ.hasDerivAt z)).fun_add
      ((hf_deriv z hz).fun_mul (τ.derivative.hasDerivAt z))
    rw [(hd.congr_of_eventuallyEq hev).deriv, hf_d2.deriv, hf_d1 z hz]; ring
  have hfz : (1 - z ^ 2) ^ (-α - 1 / 2) = f z := rfl
  rw [evalAnalytic_exceptionalGegenbauerOp (α + 1) _ hπz,
    evalAnalytic_exceptionalGegenbauerOp α _ hτz,
    hhtau_d2, hhtau_d1 z hz, deriv_deriv_eval_poly, deriv_eval_poly, hatTau_def, hfz]
  field_simp [hπz, hτz]
  linear_combination
    (π.eval z * τ.eval z) * hf_d2_eq +
    (2 * (π.eval z * τ.derivative.eval z - π.derivative.eval z * τ.eval z)) * hf_d1_eq

/-- **Proposition 4.6**: if `τ ≠ 0`, `π ≠ 0`, and `τ̂` satisfies
`T_π^{(α + 1)} τ̂ = (λ + 2α + 1) τ̂` on `(-1, 1)` away from zeros of `π` and `τ`, then
`T_τ^{(α)} π = λ π` and both factorizations `\label{eq:sdfac}` hold. -/
theorem factorizations_of_hatTau_eigenfunction {α : ℝ} {τ π : ℝ[X]} {lam : ℝ}
    (hτ : τ ≠ 0) (hπ : π ≠ 0)
    (heig : ∀ z ∈ Set.Ioo (-1 : ℝ) 1, π.eval z ≠ 0 → τ.eval z ≠ 0 →
      (exceptionalGegenbauerOp (α + 1) π).evalAnalytic (hatTau α (fun x ↦ τ.eval x)) z =
        (lam + 2 * α + 1) * hatTau α (fun x ↦ τ.eval x) z) :
    (exceptionalGegenbauerOp α τ).apply (algebraMap ℝ[X] (RatFunc ℝ) π) =
        RatFunc.C lam * algebraMap ℝ[X] (RatFunc ℝ) π ∧
      factorOpB α (algebraMap ℝ[X] (RatFunc ℝ) π) (algebraMap ℝ[X] (RatFunc ℝ) τ) *
          factorOpA (algebraMap ℝ[X] (RatFunc ℝ) τ) (algebraMap ℝ[X] (RatFunc ℝ) π) =
        exceptionalGegenbauerOp α τ - DiffOp.C (RatFunc.C lam) ∧
      factorOpA (algebraMap ℝ[X] (RatFunc ℝ) τ) (algebraMap ℝ[X] (RatFunc ℝ) π) *
          factorOpB α (algebraMap ℝ[X] (RatFunc ℝ) π) (algebraMap ℝ[X] (RatFunc ℝ) τ) =
        exceptionalGegenbauerOp (α + 1) π - DiffOp.C (RatFunc.C (lam + 2 * α + 1)) := by
  have heig_poly : (exceptionalGegenbauerOp α τ).apply (algebraMap ℝ[X] (RatFunc ℝ) π) =
      RatFunc.C lam * algebraMap ℝ[X] (RatFunc ℝ) π := by
    rw [exceptionalGegenbauerOp_apply_poly_iff hτ]
    apply Polynomial.eq_of_infinite_eval_eq
    have hfin : ((π.roots.toFinset : Set ℝ) ∪ (τ.roots.toFinset : Set ℝ)).Finite :=
      (Finset.finite_toSet _).union (Finset.finite_toSet _)
    refine ((Set.Ioo_infinite (by norm_num : (-1 : ℝ) < 1)).sdiff hfin).mono fun z hz ↦ ?_
    have hπz : π.eval z ≠ 0 := fun h0 ↦
      hz.2 (Set.mem_union_left _ (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hπ).mpr h0)))
    have hτz : τ.eval z ≠ 0 := fun h0 ↦
      hz.2 (Set.mem_union_right _ (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hτ).mpr h0)))
    have hdual := eval_pi_mul_evalAnalytic_hatTau_eq α hz.1 hπz hτz
    rw [heig z hz.1 hπz hτz] at hdual
    have hhtau_ne : hatTau α (fun x ↦ τ.eval x) z ≠ 0 := by
      rw [hatTau_def]
      exact mul_ne_zero (Real.rpow_pos_of_pos (by nlinarith [hz.1.1, hz.1.2]) _).ne' hτz
    have hpt : (exceptionalGegenbauerOp α τ).evalAnalytic (fun x ↦ π.eval x) z = lam * π.eval z :=
      mul_left_cancel₀ hhtau_ne (by linear_combination -hdual)
    rw [evalAnalytic_exceptionalGegenbauerOp α _ hτz, deriv_deriv_eval_poly, deriv_eval_poly] at hpt
    have hpt' := congrArg (τ.eval z * ·) hpt
    field_simp [hτz] at hpt'
    change _ = _
    simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_one, Polynomial.eval_ofNat, Polynomial.eval_C, Polynomial.eval_X]
    linear_combination hpt'
  exact ⟨heig_poly, factorOpB_mul_factorOpA_eq hτ hπ heig_poly,
    factorOpA_mul_factorOpB_eq hτ hπ heig_poly⟩

/-- Rational realization `τ̂_rat(X) = (1 - X^2)^{-(⌊α - 1/2⌋₊ + 1)} τ(X) ∈ ℝ(X)` of `hatTau` when
`α` is a positive half-integer. -/
noncomputable def hatTauRat (α : ℝ) (τ : ℝ[X]) : RatFunc ℝ :=
  (1 - RatFunc.X ^ 2)⁻¹ ^ (⌊α - 1 / 2⌋₊ + 1) * algebraMap ℝ[X] (RatFunc ℝ) τ

/-- Definitional expansion of `hatTauRat`. -/
theorem hatTauRat_def (α : ℝ) (τ : ℝ[X]) :
    hatTauRat α τ = (1 - RatFunc.X ^ 2)⁻¹ ^ (⌊α - 1 / 2⌋₊ + 1) * algebraMap ℝ[X] (RatFunc ℝ) τ := by
  rfl

/-- On `(-1, 1)`, `evalReal (hatTauRat α τ)` agrees with `hatTau α (fun x ↦ τ.eval x)` for
positive half-integer `α`. -/
theorem evalReal_hatTauRat_eq_hatTau {α : ℝ} (hα : IsPosHalfInt α) (τ : ℝ[X]) {z : ℝ}
    (hz : z ∈ Set.Ioo (-1 : ℝ) 1) :
    evalReal (hatTauRat α τ) z = hatTau α (fun x ↦ τ.eval x) z := by
  have hpos : 0 < 1 - z ^ 2 := by nlinarith [hz.1, hz.2]
  have h1 : (1 - RatFunc.X ^ 2 : RatFunc ℝ)⁻¹ = 1 / (1 - RatFunc.X ^ 2) := (one_div _).symm
  have hden_inv : ((1 - RatFunc.X ^ 2 : RatFunc ℝ)⁻¹).denom.eval z ≠ 0 := by
    rw [h1]; exact denom_div_eval_ne_zero (by simp) (by rw [evalReal_one_sub_X_sq]; exact hpos.ne')
  have hev_inv : evalReal (1 - RatFunc.X ^ 2 : RatFunc ℝ)⁻¹ z = (1 - z ^ 2)⁻¹ := by
    rw [h1, evalReal_div (by simp) (denom_one_sub_X_sq z)
      (by rw [evalReal_one_sub_X_sq]; exact hpos.ne'),
      evalReal_one, evalReal_one_sub_X_sq, one_div]
  rw [hatTauRat_def, hatTau_def, evalReal_mul (denom_pow_eval_ne_zero hden_inv _) (by simp),
    evalReal_pow hden_inv, hev_inv, evalReal_algebraMap, inv_pow, ← Real.rpow_natCast,
    ← Real.rpow_neg hpos.le]
  congr 2; push_cast; rw [hα.cast_floor_sub_half]; ring

/-- Purely algebraic half-integer duality identity in `RatFunc ℝ`:
`π * T_π^{(α + 1)} τ̂_rat = τ̂_rat * T_τ^{(α)} π + (2α + 1) π τ̂_rat`. -/
theorem pi_mul_apply_hatTauRat_eq {α : ℝ} (hα : IsPosHalfInt α) {τ π : ℝ[X]}
    (hτ : τ ≠ 0) (hπ : π ≠ 0) :
    algebraMap ℝ[X] (RatFunc ℝ) π *
        (exceptionalGegenbauerOp (α + 1) π).apply (hatTauRat α τ) =
      hatTauRat α τ *
          (exceptionalGegenbauerOp α τ).apply (algebraMap ℝ[X] (RatFunc ℝ) π) +
        RatFunc.C (2 * α + 1) * algebraMap ℝ[X] (RatFunc ℝ) π * hatTauRat α τ := by
  set p : RatFunc ℝ := 1 - RatFunc.X ^ 2
  set T : RatFunc ℝ := algebraMap ℝ[X] (RatFunc ℝ) τ
  set P : RatFunc ℝ := algebraMap ℝ[X] (RatFunc ℝ) π
  set f : RatFunc ℝ := p⁻¹ ^ (⌊α - 1 / 2⌋₊ + 1)
  have hp : p ≠ 0 := one_sub_X_sq_ne_zero
  have hT : T ≠ 0 := RatFunc.algebraMap_ne_zero hτ
  have hP : P ≠ 0 := RatFunc.algebraMap_ne_zero hπ
  have hf1 : p * RatFunc.deriv f = RatFunc.C (2 * α + 1) * RatFunc.X * f := by
    have hk : ((⌊α - 1 / 2⌋₊ + 1 : ℕ) : RatFunc ℝ) * 2 = RatFunc.C (2 * α + 1) := by
      have hreal : ((⌊α - 1 / 2⌋₊ + 1 : ℕ) : ℝ) * 2 = 2 * α + 1 := by
        push_cast; rw [hα.cast_floor_sub_half]; ring
      rw [← hreal, map_mul, map_natCast, map_ofNat]
    have hdf : RatFunc.deriv f =
        ((⌊α - 1 / 2⌋₊ + 1 : ℕ) : RatFunc ℝ) * p⁻¹ ^ ⌊α - 1 / 2⌋₊ * (2 * RatFunc.X / p ^ 2) := by
      dsimp only [f]
      rw [RatFunc.deriv_pow, Nat.add_sub_cancel, RatFunc.deriv_inv, deriv_one_sub_X_sq]; ring
    rw [hdf, show f = p⁻¹ ^ ⌊α - 1 / 2⌋₊ * p⁻¹ from pow_succ p⁻¹ ⌊α - 1 / 2⌋₊, ← hk]
    field_simp [hp]
  have hf2 : p * RatFunc.deriv (RatFunc.deriv f) =
      (RatFunc.C (2 * α + 1) + 2) * RatFunc.X * RatFunc.deriv f + RatFunc.C (2 * α + 1) * f := by
    have hdiff := congrArg RatFunc.deriv hf1
    rw [RatFunc.deriv_mul, deriv_one_sub_X_sq, RatFunc.deriv_mul, RatFunc.deriv_mul,
      RatFunc.deriv_C, RatFunc.deriv_X] at hdiff
    linear_combination hdiff
  have hC1 : RatFunc.C (2 * (α + 1) + 1) = RatFunc.C (2 * α + 1) + 2 := by
    rw [show 2 * (α + 1) + 1 = (2 * α + 1) + 2 by ring, map_add, map_ofNat]
  have hC2 : RatFunc.C (2 * (α + 1) - 1) = RatFunc.C (2 * α + 1) := by congr 1; ring
  have hC3 : RatFunc.C (2 * α - 1) = RatFunc.C (2 * α + 1) - 2 := by
    rw [show 2 * α - 1 = (2 * α + 1) - 2 by ring, map_sub, map_ofNat]
  rw [hatTauRat_def, exceptionalGegenbauerOp_def, exceptionalGegenbauerOp_def,
    DiffOp.apply_secondOrderOp, DiffOp.apply_secondOrderOp]
  simp only [← RatFunc.deriv_algebraMap, hC1, hC2, hC3]
  change P * (p * RatFunc.deriv (RatFunc.deriv (f * T)) +
      (-(2 : RatFunc ℝ) * p * (RatFunc.deriv P / P) -
        (RatFunc.C (2 * α + 1) + 2) * RatFunc.X) * RatFunc.deriv (f * T) +
      (p * (RatFunc.deriv (RatFunc.deriv P) / P) +
        RatFunc.C (2 * α + 1) * RatFunc.X * (RatFunc.deriv P / P)) * (f * T)) =
    (f * T) * (p * RatFunc.deriv (RatFunc.deriv P) +
      (-(2 : RatFunc ℝ) * p * (RatFunc.deriv T / T) -
        RatFunc.C (2 * α + 1) * RatFunc.X) * RatFunc.deriv P +
      (p * (RatFunc.deriv (RatFunc.deriv T) / T) +
        (RatFunc.C (2 * α + 1) - 2) * RatFunc.X * (RatFunc.deriv T / T)) * P) +
    RatFunc.C (2 * α + 1) * P * (f * T)
  rw [RatFunc.deriv_mul f T, RatFunc.deriv_add, RatFunc.deriv_mul, RatFunc.deriv_mul]
  field_simp [hP, hT]
  linear_combination
    (P * T) * hf2 + (2 * (P * RatFunc.deriv T - RatFunc.deriv P * T)) * hf1

/-- Purely algebraic half-integer companion to Proposition 4.6: for
positive half-integer `α`, `τ ≠ 0`, and `π ≠ 0`, if `T_π^{(α + 1)} τ̂_rat = (λ + 2α + 1) τ̂_rat`
in `RatFunc ℝ`, then `T_τ^{(α)} π = λ π` and both factorizations `\label{eq:sdfac}` hold. -/
theorem factorizations_of_hatTauRat_eigenfunction {α : ℝ} (hα : IsPosHalfInt α)
    {τ π : ℝ[X]} {lam : ℝ} (hτ : τ ≠ 0) (hπ : π ≠ 0)
    (heig : (exceptionalGegenbauerOp (α + 1) π).apply (hatTauRat α τ) =
      RatFunc.C (lam + 2 * α + 1) * hatTauRat α τ) :
    (exceptionalGegenbauerOp α τ).apply (algebraMap ℝ[X] (RatFunc ℝ) π) =
        RatFunc.C lam * algebraMap ℝ[X] (RatFunc ℝ) π ∧
      factorOpB α (algebraMap ℝ[X] (RatFunc ℝ) π) (algebraMap ℝ[X] (RatFunc ℝ) τ) *
          factorOpA (algebraMap ℝ[X] (RatFunc ℝ) τ) (algebraMap ℝ[X] (RatFunc ℝ) π) =
        exceptionalGegenbauerOp α τ - DiffOp.C (RatFunc.C lam) ∧
      factorOpA (algebraMap ℝ[X] (RatFunc ℝ) τ) (algebraMap ℝ[X] (RatFunc ℝ) π) *
          factorOpB α (algebraMap ℝ[X] (RatFunc ℝ) π) (algebraMap ℝ[X] (RatFunc ℝ) τ) =
        exceptionalGegenbauerOp (α + 1) π - DiffOp.C (RatFunc.C (lam + 2 * α + 1)) := by
  have hdual := pi_mul_apply_hatTauRat_eq hα hτ hπ
  rw [heig, show RatFunc.C (lam + 2 * α + 1) = RatFunc.C lam + RatFunc.C (2 * α + 1) by
    rw [show lam + 2 * α + 1 = lam + (2 * α + 1) by ring, map_add]] at hdual
  have hhtau_ne : hatTauRat α τ ≠ 0 := by
    rw [hatTauRat_def]
    exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero one_sub_X_sq_ne_zero))
      (RatFunc.algebraMap_ne_zero hτ)
  have heig_poly : (exceptionalGegenbauerOp α τ).apply (algebraMap ℝ[X] (RatFunc ℝ) π) =
      RatFunc.C lam * algebraMap ℝ[X] (RatFunc ℝ) π :=
    mul_left_cancel₀ hhtau_ne (by linear_combination -hdual)
  exact ⟨heig_poly, factorOpB_mul_factorOpA_eq hτ hπ heig_poly,
    factorOpA_mul_factorOpB_eq hτ hπ heig_poly⟩

end Papers.arxiv_2110_04059
