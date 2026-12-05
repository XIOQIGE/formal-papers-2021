module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sleiman Mhanna, Isam Saedi, Pierluigi
   Mancarella, "Iterative LP-based Methods for the Multiperiod Optimal Electricity and Gas Flow
   Problem", arXiv:2106.13240 (v1), https://arxiv.org/abs/2106.13240, DOI:
   https://doi.org/10.1109/TPWRS.2021.3092760. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Conic.SecondOrderCone
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2106_13240.Model

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Average-Pressure Convexity and Mixed-Integer Convex Relaxation (MICP / MISOCP)

Formalization of Section III (``) of `arXiv:2106.13240v1`:

1. **Theorem 1 (``)**: Convexity of `f(x, y) = -x y / (x + y)` on
   the strictly positive orthant `ℝ_{++}^2 = {(x, y) | 0 < x ∧ 0 < y}` proved via its explicit
   `2 × 2` Hessian matrix `avgPressureHessian` `(21)` being positive semidefinite, together with
   the convexity of its epigraph `epi f` and of the relaxed average-pressure constraint `(20)`.
2. **Weymouth Bidirectional Pipe Reformulation and MISOCP Relaxation**: exact equivalences
   `(1m) ↔ (5)–(9) ↔ (10)–(18)` and relaxation into `ProperCone.secondOrderCone` `(19)`.
3. **MICP Relaxation `(22a)`–`(22b)` (``)**: feasibility lifting from MOEGF to
   MICP (including average pipeline flow `(1n)`), objective lower-bound property, and a concrete
   strict-relaxation witness.

## Main declarations

* `avgPressureRatio`, `posQuadrant`, `avgPressureGrad`, `avgPressureHessian`.
* `hasFDerivAt_avgPressureRatio`, `hasFDerivAt_avgPressureGrad`,
  `fderiv_fderiv_avgPressureRatio_eq_hessian`, `avgPressureHessian_posSemidef`.
* `convexOn_avgPressureRatio`, `convex_epigraph_avgPressureRatio`,
  `convex_avgPressure_ineq_set`.
* `weymouth_iff_binary_alt`, `binary_alt_iff_lifted_soc_eq`,
  `lifted_soc_eq_mem_secondOrderCone`.
* `MicpDispatch`, `IsMicpFeasible`, `isMicpFeasible_mem_secondOrderCone`,
  `isMicpFeasible_of_isMoegfFeasible`, `micp_relaxation_lower_bound`, `micpStrictGapExample`.

## Source correspondence (`arXiv:2106.13240v1`)

* Equations `(3)`–`(4)` (``, ``),
  `(5)`–`(19)` (``–``),
  `(20)` (``), `(22a)`–`(22b)` (``).
* Theorem 1 (``) and `(21)` (Hessian PSD proof).

## Formalization Notes

* Line 318 (`(6)`, ``): `\phi_{mn}` omits superscript `t`,
  meaning `\phi_{mn}^t`.
* Line 367 (`(22b)`, ``): omits `\cref{OEGF_averageflow}` (`(1n)`) from
  the listed common linear constraints, whereas line 310 specifies convexifying only `(1g)`,
  `(1h)`, `(1m)`, and `(1o)`; formalized with `pipe_avg_flow` (`(1n)`) included as in `(1)` and
  `(27b)`.
-/

namespace Papers.arxiv_2106_13240

@[expose] public section

open Filter Set
open scoped Topology Matrix

section AveragePressureTheorem

/-! ### Theorem 1: Convexity of `-x y / (x + y)` on `ℝ_{++}^2` via Hessian PSD -/

/-- The strictly positive quadrant `ℝ_{++}^2 = {(x, y) ∈ ℝ^2 | 0 < x ∧ 0 < y}`. -/
def posQuadrant : Set (ℝ × ℝ) := {p | 0 < p.1 ∧ 0 < p.2}

lemma posQuadrant_def : posQuadrant = {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2} := rfl

lemma isOpen_posQuadrant : IsOpen posQuadrant :=
  (isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_const continuous_snd)

lemma convex_posQuadrant : Convex ℝ posQuadrant := by
  intro p hp q hq a b ha hb hab
  rcases hp with ⟨hp1, hp2⟩
  rcases hq with ⟨hq1, hq2⟩
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    subst hb1; simpa [posQuadrant] using And.intro hq1 hq2
  · refine ⟨?_, ?_⟩
    · have : 0 < a * p.1 := mul_pos ha_pos hp1
      have : 0 ≤ b * q.1 := mul_nonneg hb hq1.le
      simp only [Prod.smul_fst, Prod.fst_add, smul_eq_mul]; linarith
    · have : 0 < a * p.2 := mul_pos ha_pos hp2
      have : 0 ≤ b * q.2 := mul_nonneg hb hq2.le
      simp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul]; linarith

/-- Nonlinear rational average-pressure ratio `f(x, y) = -x y / (x + y)`. -/
noncomputable def avgPressureRatio (p : ℝ × ℝ) : ℝ := -(p.1 * p.2) / (p.1 + p.2)

lemma avgPressureRatio_def (p : ℝ × ℝ) : avgPressureRatio p = -(p.1 * p.2) / (p.1 + p.2) := rfl

/-- Explicit gradient linear map `∇f(p)` of `avgPressureRatio` at `p = (x, y)` on `ℝ_{++}^2`:
`(-y^2 / (x + y)^2) dx + (-x^2 / (x + y)^2) dy`. -/
noncomputable def avgPressureGrad (p : ℝ × ℝ) : (ℝ × ℝ) →L[ℝ] ℝ :=
  (-(p.2 ^ 2 / (p.1 + p.2) ^ 2)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
    (-(p.1 ^ 2 / (p.1 + p.2) ^ 2)) • ContinuousLinearMap.snd ℝ ℝ ℝ

@[simp]
lemma avgPressureGrad_apply (p v : ℝ × ℝ) :
    avgPressureGrad p v =
      -(p.2 ^ 2 / (p.1 + p.2) ^ 2) * v.1 - (p.1 ^ 2 / (p.1 + p.2) ^ 2) * v.2 := by
  simp [avgPressureGrad, sub_eq_add_neg, neg_mul]

/-- Explicit `2 × 2` Hessian matrix `∇^2 f(x, y)` of `avgPressureRatio`:
`[[2 y^2 / (x + y)^3, -2 x y / (x + y)^3], [-2 x y / (x + y)^3, 2 x^2 / (x + y)^3]]`. -/
noncomputable def avgPressureHessian (x y : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 2 * y ^ 2 / (x + y) ^ 3
    | 0, 1 => -(2 * x * y / (x + y) ^ 3)
    | 1, 0 => -(2 * x * y / (x + y) ^ 3)
    | 1, 1 => 2 * x ^ 2 / (x + y) ^ 3

lemma avgPressureHessian_isHermitian (x y : ℝ) : (avgPressureHessian x y).IsHermitian := by
  rw [Matrix.IsHermitian]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [avgPressureHessian]

/-- Explicit bilinear quadratic-form identity for `avgPressureHessian`:
`z^T ∇^2 f(x, y) z = 2 (z_1 y - z_2 x)^2 / (x + y)^3`. -/
lemma avgPressureHessian_quadForm (x y : ℝ) (z : Fin 2 → ℝ) :
    star z ⬝ᵥ (avgPressureHessian x y *ᵥ z) =
      2 * (z 0 * y - z 1 * x) ^ 2 / (x + y) ^ 3 := by
  simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, avgPressureHessian,
    Matrix.of_apply]
  ring

/-- The Hessian matrix `∇^2 f(x, y)` is positive semidefinite for all `(x, y) ∈ ℝ_{++}^2`. -/
theorem avgPressureHessian_posSemidef {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (avgPressureHessian x y).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (avgPressureHessian_isHermitian x y) ?_
  intro z
  rw [avgPressureHessian_quadForm]
  have hxy : 0 < x + y := add_pos hx hy
  positivity

/-- Explicit Fréchet derivative of `avgPressureRatio` at any `p` with `p.1 + p.2 ≠ 0`. -/
theorem hasFDerivAt_avgPressureRatio {p : ℝ × ℝ} (hsum : p.1 + p.2 ≠ 0) :
    HasFDerivAt avgPressureRatio (avgPressureGrad p) p := by
  have hnum : HasFDerivAt (fun q : ℝ × ℝ ↦ -(q.1 * q.2))
      ((-p.2) • ContinuousLinearMap.fst ℝ ℝ ℝ + (-p.1) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    have hm := (((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := p)).mul
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := p))).neg
    have hfun : -(⇑(ContinuousLinearMap.fst ℝ ℝ ℝ) * ⇑(ContinuousLinearMap.snd ℝ ℝ ℝ)) =
        fun q : ℝ × ℝ ↦ -(q.1 * q.2) := rfl
    have hlin : -((ContinuousLinearMap.fst ℝ ℝ ℝ) p • ContinuousLinearMap.snd ℝ ℝ ℝ +
          (ContinuousLinearMap.snd ℝ ℝ ℝ) p • ContinuousLinearMap.fst ℝ ℝ ℝ) =
        (-p.2) • ContinuousLinearMap.fst ℝ ℝ ℝ + (-p.1) • ContinuousLinearMap.snd ℝ ℝ ℝ := by
      refine ContinuousLinearMap.ext fun v ↦ ?_
      simp only [neg_apply, add_apply, smul_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', smul_eq_mul]
      ring
    rw [hfun, hlin] at hm
    exact hm
  have hden : HasFDerivAt (fun q : ℝ × ℝ ↦ q.1 + q.2)
      (ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := p)).add
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := p))
  have hinv : HasFDerivAt (fun q : ℝ × ℝ ↦ (q.1 + q.2)⁻¹)
      ((ContinuousLinearMap.toSpanSingleton ℝ (-((p.1 + p.2) ^ 2)⁻¹)).comp
        (ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ)) p :=
    (hasFDerivAt_inv hsum).comp p hden
  have hdiv := hnum.mul hinv
  have hfun : ((fun q : ℝ × ℝ ↦ -(q.1 * q.2)) * fun q ↦ (q.1 + q.2)⁻¹) = avgPressureRatio :=
    funext fun q ↦ by simp [avgPressureRatio, div_eq_mul_inv]
  have hlin :
      (-(p.1 * p.2) •
          ((ContinuousLinearMap.toSpanSingleton ℝ (-((p.1 + p.2) ^ 2)⁻¹)).comp
            (ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ)) +
        (p.1 + p.2)⁻¹ •
          ((-p.2) • ContinuousLinearMap.fst ℝ ℝ ℝ + (-p.1) • ContinuousLinearMap.snd ℝ ℝ ℝ)) =
      avgPressureGrad p := by
    refine ContinuousLinearMap.ext fun v ↦ ?_
    simp only [avgPressureGrad_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.toSpanSingleton_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', smul_eq_mul]
    field_simp [hsum]
    ring
  rw [hfun, hlin] at hdiv
  exact hdiv

/-- Explicit second Fréchet derivative bilinear map `D(∇f)(p)` on `ℝ_{++}^2`. -/
noncomputable def avgPressureSecondFDeriv (p : ℝ × ℝ) :
    (ℝ × ℝ) →L[ℝ] ((ℝ × ℝ) →L[ℝ] ℝ) :=
  let h := avgPressureHessian p.1 p.2
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight
      (h 0 0 • ContinuousLinearMap.fst ℝ ℝ ℝ + h 1 0 • ContinuousLinearMap.snd ℝ ℝ ℝ) +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
      (h 0 1 • ContinuousLinearMap.fst ℝ ℝ ℝ + h 1 1 • ContinuousLinearMap.snd ℝ ℝ ℝ)

@[simp]
lemma avgPressureSecondFDeriv_apply (p z w : ℝ × ℝ) :
    avgPressureSecondFDeriv p z w =
      z.1 * (avgPressureHessian p.1 p.2 0 0 * w.1 + avgPressureHessian p.1 p.2 1 0 * w.2) +
        z.2 * (avgPressureHessian p.1 p.2 0 1 * w.1 + avgPressureHessian p.1 p.2 1 1 * w.2) := by
  simp [avgPressureSecondFDeriv, mul_add]

lemma avgPressureSecondFDeriv_eq_hessian (p z w : ℝ × ℝ) :
    avgPressureSecondFDeriv p z w =
      (![z.1, z.2]) ⬝ᵥ (avgPressureHessian p.1 p.2 *ᵥ ![w.1, w.2]) := by
  simp only [avgPressureSecondFDeriv_apply, dotProduct, Matrix.mulVec, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, avgPressureHessian, Matrix.of_apply]

/-- Explicit derivative of `p ↦ avgPressureGrad p` at `p` with `p.1 + p.2 ≠ 0`. -/
theorem hasFDerivAt_avgPressureGrad {p : ℝ × ℝ} (hsum : p.1 + p.2 ≠ 0) :
    HasFDerivAt avgPressureGrad (avgPressureSecondFDeriv p) p := by
  have hden : HasFDerivAt (fun q : ℝ × ℝ ↦ (q.1 + q.2) ^ 2)
      ((2 * (p.1 + p.2)) •
        (ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ)) p := by
    have ha := ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := p)).add
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := p))
    have hm := ha.mul ha
    have hfun : (⇑(ContinuousLinearMap.fst ℝ ℝ ℝ) + ⇑(ContinuousLinearMap.snd ℝ ℝ ℝ)) *
        (⇑(ContinuousLinearMap.fst ℝ ℝ ℝ) + ⇑(ContinuousLinearMap.snd ℝ ℝ ℝ)) =
        fun q : ℝ × ℝ ↦ (q.1 + q.2) ^ 2 := funext fun q ↦ (pow_two (q.1 + q.2)).symm
    have hlin : (⇑(ContinuousLinearMap.fst ℝ ℝ ℝ) + ⇑(ContinuousLinearMap.snd ℝ ℝ ℝ)) p •
          (ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ) +
        (⇑(ContinuousLinearMap.fst ℝ ℝ ℝ) + ⇑(ContinuousLinearMap.snd ℝ ℝ ℝ)) p •
          (ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ) =
        (2 * (p.1 + p.2)) •
          (ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ) := by
      refine ContinuousLinearMap.ext fun v ↦ ?_
      simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', smul_eq_mul, Pi.add_apply]
      ring
    rw [hfun, hlin] at hm
    exact hm
  have hinv : HasFDerivAt (fun q : ℝ × ℝ ↦ ((q.1 + q.2) ^ 2)⁻¹)
      ((ContinuousLinearMap.toSpanSingleton ℝ (-(((p.1 + p.2) ^ 2) ^ 2)⁻¹)).comp
        ((2 * (p.1 + p.2)) •
          (ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ))) p :=
    (hasFDerivAt_inv (pow_ne_zero 2 hsum)).comp p hden
  have hf : HasFDerivAt (fun q : ℝ × ℝ ↦ -(q.2 ^ 2 / (q.1 + q.2) ^ 2))
      ((avgPressureHessian p.1 p.2 0 0) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (avgPressureHessian p.1 p.2 0 1) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    have hnum : HasFDerivAt (fun q : ℝ × ℝ ↦ q.2 ^ 2)
        ((2 * p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
      have hs := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := p)
      have hm := hs.mul hs
      have hfun : (⇑(ContinuousLinearMap.snd ℝ ℝ ℝ) * ⇑(ContinuousLinearMap.snd ℝ ℝ ℝ)) =
          fun q : ℝ × ℝ ↦ q.2 ^ 2 := funext fun q ↦ (pow_two q.2).symm
      have hlin : (ContinuousLinearMap.snd ℝ ℝ ℝ) p • ContinuousLinearMap.snd ℝ ℝ ℝ +
            (ContinuousLinearMap.snd ℝ ℝ ℝ) p • ContinuousLinearMap.snd ℝ ℝ ℝ =
          (2 * p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ := by
        refine ContinuousLinearMap.ext fun v ↦ ?_
        simp only [add_apply, smul_apply, ContinuousLinearMap.coe_snd', smul_eq_mul]
        ring
      rw [hfun, hlin] at hm
      exact hm
    have hdiv := (hnum.mul hinv).neg
    have hfun : (-((fun q : ℝ × ℝ ↦ q.2 ^ 2) * fun q ↦ ((q.1 + q.2) ^ 2)⁻¹)) =
        (fun q : ℝ × ℝ ↦ -(q.2 ^ 2 / (q.1 + q.2) ^ 2)) :=
      funext fun q ↦ by simp [div_eq_mul_inv]
    have hlin :
        (-(p.2 ^ 2 •
            ((ContinuousLinearMap.toSpanSingleton ℝ (-(((p.1 + p.2) ^ 2) ^ 2)⁻¹)).comp
              ((2 * (p.1 + p.2)) •
                (ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ))) +
          ((p.1 + p.2) ^ 2)⁻¹ • (2 * p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ)) =
        (avgPressureHessian p.1 p.2 0 0) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (avgPressureHessian p.1 p.2 0 1) • ContinuousLinearMap.snd ℝ ℝ ℝ := by
      refine ContinuousLinearMap.ext fun v ↦ ?_
      simp only [neg_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.toSpanSingleton_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', smul_eq_mul, avgPressureHessian, Matrix.of_apply]
      field_simp [hsum]
      ring
    rw [hfun, hlin] at hdiv
    exact hdiv
  have hg : HasFDerivAt (fun q : ℝ × ℝ ↦ -(q.1 ^ 2 / (q.1 + q.2) ^ 2))
      ((avgPressureHessian p.1 p.2 1 0) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (avgPressureHessian p.1 p.2 1 1) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    have hnum : HasFDerivAt (fun q : ℝ × ℝ ↦ q.1 ^ 2)
        ((2 * p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ) p := by
      have hs := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := p)
      have hm := hs.mul hs
      have hfun : (⇑(ContinuousLinearMap.fst ℝ ℝ ℝ) * ⇑(ContinuousLinearMap.fst ℝ ℝ ℝ)) =
          fun q : ℝ × ℝ ↦ q.1 ^ 2 := funext fun q ↦ (pow_two q.1).symm
      have hlin : (ContinuousLinearMap.fst ℝ ℝ ℝ) p • ContinuousLinearMap.fst ℝ ℝ ℝ +
            (ContinuousLinearMap.fst ℝ ℝ ℝ) p • ContinuousLinearMap.fst ℝ ℝ ℝ =
          (2 * p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ := by
        refine ContinuousLinearMap.ext fun v ↦ ?_
        simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst', smul_eq_mul]
        ring
      rw [hfun, hlin] at hm
      exact hm
    have hdiv := (hnum.mul hinv).neg
    have hfun : (-((fun q : ℝ × ℝ ↦ q.1 ^ 2) * fun q ↦ ((q.1 + q.2) ^ 2)⁻¹)) =
        (fun q : ℝ × ℝ ↦ -(q.1 ^ 2 / (q.1 + q.2) ^ 2)) :=
      funext fun q ↦ by simp [div_eq_mul_inv]
    have hlin :
        (-(p.1 ^ 2 •
            ((ContinuousLinearMap.toSpanSingleton ℝ (-(((p.1 + p.2) ^ 2) ^ 2)⁻¹)).comp
              ((2 * (p.1 + p.2)) •
                (ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ))) +
          ((p.1 + p.2) ^ 2)⁻¹ • (2 * p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ)) =
        (avgPressureHessian p.1 p.2 1 0) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (avgPressureHessian p.1 p.2 1 1) • ContinuousLinearMap.snd ℝ ℝ ℝ := by
      refine ContinuousLinearMap.ext fun v ↦ ?_
      simp only [neg_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.toSpanSingleton_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', smul_eq_mul, avgPressureHessian, Matrix.of_apply]
      field_simp [hsum]
      ring
    rw [hfun, hlin] at hdiv
    exact hdiv
  have hcomb := (hf.smul_const (ContinuousLinearMap.fst ℝ ℝ ℝ)).add
    (hg.smul_const (ContinuousLinearMap.snd ℝ ℝ ℝ))
  have hgrad_fun :
      ((fun q : ℝ × ℝ ↦ -(q.2 ^ 2 / (q.1 + q.2) ^ 2) • ContinuousLinearMap.fst ℝ ℝ ℝ) +
        fun q : ℝ × ℝ ↦ -(q.1 ^ 2 / (q.1 + q.2) ^ 2) • ContinuousLinearMap.snd ℝ ℝ ℝ) =
      avgPressureGrad := rfl
  rw [hgrad_fun] at hcomb
  have heq_d :
      (avgPressureHessian p.1 p.2 0 0 • ContinuousLinearMap.fst ℝ ℝ ℝ +
          avgPressureHessian p.1 p.2 0 1 • ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
        (ContinuousLinearMap.fst ℝ ℝ ℝ) +
      (avgPressureHessian p.1 p.2 1 0 • ContinuousLinearMap.fst ℝ ℝ ℝ +
          avgPressureHessian p.1 p.2 1 1 • ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
        (ContinuousLinearMap.snd ℝ ℝ ℝ) =
      avgPressureSecondFDeriv p := by
    refine ContinuousLinearMap.ext fun z ↦ ContinuousLinearMap.ext fun w ↦ ?_
    simp only [avgPressureSecondFDeriv_apply, add_apply,
      ContinuousLinearMap.smulRight_apply, smul_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul,
      avgPressureHessian, Matrix.of_apply]
    ring
  rw [← heq_d]
  exact hcomb

/-- Equality between the second Fréchet derivative of `avgPressureRatio` and `avgPressureHessian`
at every point of `posQuadrant`. -/
theorem fderiv_fderiv_avgPressureRatio_eq_hessian {p : ℝ × ℝ} (hp : p ∈ posQuadrant) (z w : ℝ × ℝ) :
    fderiv ℝ (fderiv ℝ avgPressureRatio) p z w =
      (![z.1, z.2]) ⬝ᵥ (avgPressureHessian p.1 p.2 *ᵥ ![w.1, w.2]) := by
  have hsum : ∀ q ∈ posQuadrant, q.1 + q.2 ≠ 0 := fun q hq ↦ (add_pos hq.1 hq.2).ne'
  have hev : fderiv ℝ avgPressureRatio =ᶠ[𝓝 p] avgPressureGrad := by
    filter_upwards [isOpen_posQuadrant.mem_nhds hp] with q hq
    exact (hasFDerivAt_avgPressureRatio (hsum q hq)).fderiv
  rw [hev.fderiv_eq, (hasFDerivAt_avgPressureGrad (hsum p hp)).fderiv,
    avgPressureSecondFDeriv_eq_hessian]

/-- The function `f(x, y) = -x y / (x + y)` is convex on `ℝ_{++}^2 = {(x, y) | x > 0, y > 0}`,
proved via positive semidefiniteness of its Hessian matrix along line segments. -/
theorem convexOn_avgPressureRatio : ConvexOn ℝ posQuadrant avgPressureRatio := by
  refine ⟨convex_posQuadrant, fun p hp q hq a b ha hb hab ↦ ?_⟩
  let v : ℝ × ℝ := q - p
  let D : Set ℝ := (fun t : ℝ ↦ p + t • v) ⁻¹' posQuadrant
  have hD_conv : Convex ℝ D := by
    rw [show D = AffineMap.lineMap p q ⁻¹' posQuadrant by
      ext t; simp only [D, Set.mem_preimage, v, AffineMap.lineMap_apply_module]
      exact iff_of_eq (congrArg (· ∈ posQuadrant) (by module))]
    exact convex_posQuadrant.affine_preimage _
  have hD_open : IsOpen D := isOpen_posQuadrant.preimage (by fun_prop)
  let φ : ℝ → ℝ := fun t ↦ avgPressureRatio (p + t • v)
  let φ' : ℝ → ℝ := fun t ↦ avgPressureGrad (p + t • v) v
  let φ'' : ℝ → ℝ := fun t ↦
    (![v.1, v.2]) ⬝ᵥ (avgPressureHessian (p + t • v).1 (p + t • v).2 *ᵥ ![v.1, v.2])
  have hφ' : ∀ t ∈ D, HasDerivWithinAt φ (φ' t) (interior D) t := fun t ht ↦ by
    have hmem : p + t • v ∈ posQuadrant := ht
    have hfd := hasFDerivAt_avgPressureRatio (add_pos hmem.1 hmem.2).ne'
    have hline : HasDerivAt (fun s : ℝ ↦ p + s • v) v t := by
      simpa using ((hasDerivAt_id t).smul_const v).const_add p
    exact (hfd.comp_hasDerivAt t hline).hasDerivWithinAt
  have hφ'' : ∀ t ∈ D, HasDerivWithinAt φ' (φ'' t) (interior D) t := fun t ht ↦ by
    have hmem : p + t • v ∈ posQuadrant := ht
    have hfd := hasFDerivAt_avgPressureGrad (add_pos hmem.1 hmem.2).ne'
    have hline : HasDerivAt (fun s : ℝ ↦ p + s • v) v t := by
      simpa using ((hasDerivAt_id t).smul_const v).const_add p
    have hev := (((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt
      (x := avgPressureGrad (p + t • v))).comp (p + t • v) hfd).comp_hasDerivAt t hline
    have hfun :
        (⇑(ContinuousLinearMap.apply ℝ ℝ v) ∘ avgPressureGrad) ∘ (fun s : ℝ ↦ p + s • v) =
          φ' := rfl
    rw [hfun] at hev
    convert hev.hasDerivWithinAt using 1
    exact (avgPressureSecondFDeriv_eq_hessian (p + t • v) v v).symm
  have hcont : ContinuousOn φ D := fun t ht ↦ by
    have hdw := hφ' t ht
    rw [hD_open.interior_eq] at hdw
    exact hdw.continuousWithinAt
  have hconv : ConvexOn ℝ D φ := by
    refine convexOn_of_hasDerivWithinAt2_nonneg (f' := φ') (f'' := φ'') hD_conv hcont ?_ ?_ ?_
    · intro t ht; exact hφ' t (interior_subset ht)
    · intro t ht; exact hφ'' t (interior_subset ht)
    · intro t ht
      have hmem : p + t • v ∈ posQuadrant := (interior_subset ht : t ∈ D)
      have hpsd := avgPressureHessian_posSemidef hmem.1 hmem.2
      simpa [φ'', star_trivial] using hpsd.dotProduct_mulVec_nonneg ![v.1, v.2]
  have h0 : (0 : ℝ) ∈ D := by simpa [D] using hp
  have h1 : (1 : ℝ) ∈ D := by simpa [D, v] using hq
  have hcomb := hconv.2 h0 h1 ha hb hab
  simpa [φ, v, smul_eq_mul, show p + b • (q - p) = a • p + b • q by
    rw [show a = 1 - b by linarith]; module] using hcomb

/-- The epigraph `epi f = {(x, y, z) | x > 0, y > 0, -x y / (x + y) ≤ z}` of `avgPressureRatio`
is a convex set in `ℝ^2 × ℝ`. -/
theorem convex_epigraph_avgPressureRatio :
    Convex ℝ {q : (ℝ × ℝ) × ℝ | q.1 ∈ posQuadrant ∧ avgPressureRatio q.1 ≤ q.2} :=
  convexOn_avgPressureRatio.convex_epigraph

/-- Convexity of the relaxed average-pressure inequality set
`tilde{℘}_{mn}^t ≥ (2/3) (℘_m^t + ℘_n^t - ℘_m^t ℘_n^t / (℘_m^t + ℘_n^t))` on `ℝ_{++}^2`. -/
theorem convex_avgPressure_ineq_set :
    Convex ℝ {q : (ℝ × ℝ) × ℝ | q.1 ∈ posQuadrant ∧
      (2 / 3 : ℝ) * (q.1.1 + q.1.2 + avgPressureRatio q.1) ≤ q.2} := by
  have hlin : ConvexOn ℝ posQuadrant (fun p : ℝ × ℝ ↦ p.1 + p.2) :=
    (LinearMap.fst ℝ ℝ ℝ + LinearMap.snd ℝ ℝ ℝ).convexOn convex_posQuadrant
  have hsum : ConvexOn ℝ posQuadrant
      (fun p : ℝ × ℝ ↦ (2 / 3 : ℝ) * (p.1 + p.2 + avgPressureRatio p)) :=
    (hlin.add convexOn_avgPressureRatio).smul (by norm_num)
  exact hsum.convex_epigraph

end AveragePressureTheorem

section WeymouthMisocpReformulation

/-! ### Weymouth Bidirectional Pipeline Reformulation `(5)`–`(19)` -/

/-- Exact equivalence between the bidirectional Weymouth equation `φ |φ| = Φ (p_m^2 - p_n^2)` and
its binary sign-indicator formulation under physical positivity (`0 ≤ p_m, 0 ≤ p_n`, `0 < Φ`) and
box bounds. -/
theorem weymouth_iff_binary_alt {φ pm pn Φ φMax pmMin pmMax pnMin pnMax : ℝ}
    (hΦ : 0 < Φ) (hpm0 : 0 ≤ pm) (hpn0 : 0 ≤ pn)
    (hpm : pm ∈ Icc pmMin pmMax) (hpn : pn ∈ Icc pnMin pnMax)
    (hφ : φ ∈ Icc (-φMax) φMax) :
    φ * |φ| = Φ * (pm ^ 2 - pn ^ 2) ↔
      ∃ z : ℝ, (z = 0 ∨ z = 1) ∧
        φ ^ 2 = Φ * (2 * z - 1) * (pm ^ 2 - pn ^ 2) ∧
        -φMax * (1 - z) ≤ φ ∧ φ ≤ z * φMax ∧
        pm - pn ≤ z * (pmMax - pnMin) ∧
        (1 - z) * (pmMin - pnMax) ≤ pm - pn := by
  constructor
  · intro heq
    by_cases hφ0 : 0 ≤ φ
    · refine ⟨1, Or.inr rfl, ?_, by linarith [hφ.1], by linarith [hφ.2],
        by linarith [hpm.2, hpn.1], ?_⟩
      · rw [show (2 : ℝ) * 1 - 1 = 1 by norm_num, mul_one, ← heq, abs_of_nonneg hφ0, sq]
      · have hsq_le : pn ^ 2 ≤ pm ^ 2 := by
          have : 0 ≤ φ * |φ| := mul_nonneg hφ0 (abs_nonneg φ)
          nlinarith
        have hle : pn ≤ pm := by nlinarith [sq_nonneg (pm - pn)]
        linarith
    · push Not at hφ0
      refine ⟨0, Or.inl rfl, ?_, by linarith [hφ.1], by linarith [hφ.2], ?_,
        by linarith [hpm.1, hpn.2]⟩
      · simp only [mul_zero, zero_sub, mul_neg, mul_one]
        rw [abs_of_neg hφ0] at heq
        linarith [show φ ^ 2 = -(φ * -φ) by ring]
      · have hsq_lt : pm ^ 2 < pn ^ 2 := by
          have : φ * |φ| < 0 := mul_neg_of_neg_of_pos hφ0 (abs_pos.mpr hφ0.ne)
          nlinarith
        have hlt : pm < pn := by nlinarith
        linarith
  · rintro ⟨z, hz | hz, heq, hfl, hfu, _, _⟩
    · subst hz
      have hφ_nonpos : φ ≤ 0 := by linarith
      rw [abs_of_nonpos hφ_nonpos]
      linarith [show φ * -φ = -φ ^ 2 by ring]
    · subst hz
      have hφ_nonneg : 0 ≤ φ := by linarith
      rw [abs_of_nonneg hφ_nonneg]
      linarith [show φ * φ = φ ^ 2 by ring]

/-- Exact equivalence lifting `(2 z - 1)(p_m^2 - p_n^2)` to auxiliary flow-direction pressures
`ξ, ζ` via big-`M` linear inequalities. -/
theorem binary_alt_iff_lifted_soc_eq {φ pm pn Φ z pmMin pmMax pnMin pnMax : ℝ}
    (hz : z = 0 ∨ z = 1) (hpm : pm ∈ Icc pmMin pmMax) (hpn : pn ∈ Icc pnMin pnMax) :
    φ ^ 2 = Φ * (2 * z - 1) * (pm ^ 2 - pn ^ 2) ↔
      ∃ ξ ζ : ℝ,
        φ ^ 2 = Φ * (ξ ^ 2 - ζ ^ 2) ∧
        ξ - pm ≤ (1 - z) * (pnMax - pmMin) ∧
        (1 - z) * (pnMin - pmMax) ≤ ξ - pm ∧
        ξ - pn ≤ z * (pmMax - pnMin) ∧
        z * (pmMin - pnMax) ≤ ξ - pn ∧
        ζ - pn ≤ (1 - z) * (pmMax - pnMin) ∧
        (1 - z) * (pmMin - pnMax) ≤ ζ - pn ∧
        ζ - pm ≤ z * (pnMax - pmMin) ∧
        z * (pnMin - pmMax) ≤ ζ - pm := by
  constructor
  · intro heq
    rcases hz with rfl | rfl
    · refine ⟨pn, pm, by linarith, by linarith [hpm.1, hpn.2], by linarith [hpm.2, hpn.1],
        by linarith, by linarith, by linarith [hpm.2, hpn.1], by linarith [hpm.1, hpn.2],
        by linarith, by linarith⟩
    · refine ⟨pm, pn, by linarith, by linarith, by linarith,
        by linarith [hpm.2, hpn.1], by linarith [hpm.1, hpn.2],
        by linarith, by linarith, by linarith [hpm.1, hpn.2], by linarith [hpm.2, hpn.1]⟩
  · rintro ⟨ξ, ζ, heq, h1, h2, h3, h4, h5, h6, h7, h8⟩
    rcases hz with rfl | rfl
    · have hξ : ξ = pn := by linarith
      have hζ : ζ = pm := by linarith
      rw [hξ, hζ] at heq; linarith
    · have hξ : ξ = pm := by linarith
      have hζ : ζ = pn := by linarith
      rw [hξ, hζ] at heq; linarith

/-- The lifted Weymouth equality `φ^2 = Φ (ξ^2 - ζ^2)` relaxes into membership of
`(ξ, (ζ, φ / √Φ))` in `ProperCone.secondOrderCone (WithLp 2 (ℝ × ℝ))`. -/
theorem lifted_soc_eq_mem_secondOrderCone {φ ξ ζ Φ : ℝ}
    (hΦ : 0 < Φ) (hξ : 0 ≤ ξ) (heq : φ ^ 2 = Φ * (ξ ^ 2 - ζ ^ 2)) :
    WithLp.toLp 2 (ξ, WithLp.toLp 2 (ζ, φ / Real.sqrt Φ)) ∈
      ProperCone.secondOrderCone (WithLp 2 (ℝ × ℝ)) := by
  rw [ProperCone.mem_secondOrderCone_iff]
  simp only [WithLp.toLp_fst, WithLp.toLp_snd]
  have hsq : ‖WithLp.toLp 2 (ζ, φ / Real.sqrt Φ)‖ ^ 2 ≤ ξ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    simp only [WithLp.toLp_fst, WithLp.toLp_snd, Real.norm_eq_abs, sq_abs,
      div_pow, Real.sq_sqrt hΦ.le]
    have hdiv : φ ^ 2 / Φ = ξ ^ 2 - ζ ^ 2 := by
      rw [heq]; field_simp [hΦ.ne']
    linarith
  exact (sq_le_sq₀ (norm_nonneg _) hξ).mp hsq

end WeymouthMisocpReformulation

section MicpProblem

/-! ### MICP Relaxation `(22a)`–`(22b)` (``) -/

/-- Extended decision vector for the mixed-integer convex relaxation, augmenting `MoegfDispatch`
with pipeline flow-direction indicators `zPipe` and lifted pressures `ξ, ζ`. -/
structure MicpDispatch {B L Gg Gng N P C R S : Type*}
    (net : MoegfNetwork B L Gg Gng N P C R S) extends MoegfDispatch net where
  /-- Binary pipe flow-direction variable `z_{mn}^t ∈ {0, 1}` (`1` if `m → n`). -/
  zPipe : P → Fin net.horizon → ℝ
  /-- Lifted upstream pressure `ξ_{mn}^t`. -/
  xiPipe : P → Fin net.horizon → ℝ
  /-- Lifted downstream pressure `ζ_{mn}^t`. -/
  zetaPipe : P → Fin net.horizon → ℝ

/-- Feasibility predicate for the mixed-integer convex relaxation, replacing the strengthened-DC
power-flow equalities by convex quadratic inequalities, the Weymouth equality by the lifted
second-order cone system, and the average-pressure equality by its convex inequality. -/
structure IsMicpFeasible {B L Gg Gng N P C R S : Type*}
    [Fintype L] [Fintype Gg] [Fintype Gng] [Fintype P] [Fintype C] [Fintype R] [Fintype S]
    [DecidableEq B] [DecidableEq N]
    (net : MoegfNetwork B L Gg Gng N P C R S) (y : MicpDispatch net) : Prop where
  pGen_min : ∀ g t, net.pGenMin g ≤ y.pGen g t
  pGen_max : ∀ g t, y.pGen g t ≤ net.pGenMax g
  ramp_down : ∀ g t, -(net.pRampDown g * net.dt) ≤ y.pGen g t - prevPGen net y.toMoegfDispatch g t
  ramp_up : ∀ g t, y.pGen g t - prevPGen net y.toMoegfDispatch g t ≤ net.pRampUp g * net.dt
  pFwd_bounds : ∀ e t, -net.pLineMax e ≤ y.pFwd e t ∧ y.pFwd e t ≤ net.pLineMax e
  pRev_bounds : ∀ e t, -net.pLineMax e ≤ y.pRev e t ∧ y.pRev e t ≤ net.pLineMax e
  angle_min : ∀ e t, net.thetaMin e ≤ branchAngleDiff net y.toMoegfDispatch e t
  angle_max : ∀ e t, branchAngleDiff net y.toMoegfDispatch e t ≤ net.thetaMax e
  kcl : ∀ i t,
    (∑ g : Gg ⊕ Gng, if net.genBus g = i then y.pGen g t else 0) =
      net.pDemand i t +
        (∑ e : L, if net.fromBus e = i then y.pFwd e t else 0) +
        (∑ e : L, if net.toBus e = i then y.pRev e t else 0) + net.gShunt i
  pFwd_ineq : ∀ e t, 0 ≤ elecFwdResidual net y.toMoegfDispatch e t
  pRev_ineq : ∀ e t, 0 ≤ elecRevResidual net y.toMoegfDispatch e t
  coupling : IsCouplingFeasible net y.toMoegfDispatch
  sup_bounds : ∀ s t, net.phiSupMin s ≤ y.phiSup s t ∧ y.phiSup s t ≤ net.phiSupMax s
  wp_bounds : ∀ m t, net.wpMin m ≤ y.wp m t ∧ y.wp m t ≤ net.wpMax m
  nodal_balance : ∀ m t,
    (∑ s : S, if net.supNode s = m then y.phiSup s t else 0) =
      (∑ e : P, if net.pipeFrom e = m then y.phiIn e t else 0) -
        (∑ e : P, if net.pipeTo e = m then y.phiOut e t else 0) +
        (∑ e : C ⊕ R, if net.elemFrom e = m then y.phiElem e t else 0) -
        (∑ e : C ⊕ R, if net.elemTo e = m then y.phiElem e t else 0) +
        (∑ g : Gg, if net.gpgNode g = m then y.phiGpg g t else 0) + net.phiDemand m t
  pipe_avg_flow : ∀ e t, y.phiPipe e t = 0.5 * (y.phiIn e t + y.phiOut e t)
  pipe_linepack : ∀ e t, y.linepack e t = net.linepackPsi e * y.wpAvg e t
  pipe_continuity : ∀ e t,
    y.linepack e t =
      prevLinepack net y.toMoegfDispatch e t + net.dtau * (y.phiIn e t - y.phiOut e t)
  pipe_flow_bounds : ∀ e t,
    -net.phiPipeMax e ≤ y.phiPipe e t ∧ y.phiPipe e t ≤ net.phiPipeMax e ∧
    -net.phiPipeMax e ≤ y.phiIn e t ∧ y.phiIn e t ≤ net.phiPipeMax e ∧
    -net.phiPipeMax e ≤ y.phiOut e t ∧ y.phiOut e t ≤ net.phiPipeMax e
  non_pipe : IsNonPipeRelaxedFeasible net y.toMoegfDispatch
  non_pipe_binary : IsNonPipeBinary net y.toMoegfDispatch
  pipe_binary : ∀ e t, y.zPipe e t = 0 ∨ y.zPipe e t = 1
  pipe_dir_flow : ∀ e t,
    -net.phiPipeMax e * (1 - y.zPipe e t) ≤ y.phiPipe e t ∧
      y.phiPipe e t ≤ y.zPipe e t * net.phiPipeMax e
  pipe_dir_pmax : ∀ e t,
    y.wp (net.pipeFrom e) t - y.wp (net.pipeTo e) t ≤
      y.zPipe e t * (net.wpMax (net.pipeFrom e) - net.wpMin (net.pipeTo e))
  pipe_dir_pmin : ∀ e t,
    (1 - y.zPipe e t) * (net.wpMin (net.pipeFrom e) - net.wpMax (net.pipeTo e)) ≤
      y.wp (net.pipeFrom e) t - y.wp (net.pipeTo e) t
  xi_from_ub : ∀ e t,
    y.xiPipe e t - y.wp (net.pipeFrom e) t ≤
      (1 - y.zPipe e t) * (net.wpMax (net.pipeTo e) - net.wpMin (net.pipeFrom e))
  xi_from_lb : ∀ e t,
    (1 - y.zPipe e t) * (net.wpMin (net.pipeTo e) - net.wpMax (net.pipeFrom e)) ≤
      y.xiPipe e t - y.wp (net.pipeFrom e) t
  xi_to_ub : ∀ e t,
    y.xiPipe e t - y.wp (net.pipeTo e) t ≤
      y.zPipe e t * (net.wpMax (net.pipeFrom e) - net.wpMin (net.pipeTo e))
  xi_to_lb : ∀ e t,
    y.zPipe e t * (net.wpMin (net.pipeFrom e) - net.wpMax (net.pipeTo e)) ≤
      y.xiPipe e t - y.wp (net.pipeTo e) t
  zeta_to_ub : ∀ e t,
    y.zetaPipe e t - y.wp (net.pipeTo e) t ≤
      (1 - y.zPipe e t) * (net.wpMax (net.pipeFrom e) - net.wpMin (net.pipeTo e))
  zeta_to_lb : ∀ e t,
    (1 - y.zPipe e t) * (net.wpMin (net.pipeFrom e) - net.wpMax (net.pipeTo e)) ≤
      y.zetaPipe e t - y.wp (net.pipeTo e) t
  zeta_from_ub : ∀ e t,
    y.zetaPipe e t - y.wp (net.pipeFrom e) t ≤
      y.zPipe e t * (net.wpMax (net.pipeTo e) - net.wpMin (net.pipeFrom e))
  zeta_from_lb : ∀ e t,
    y.zPipe e t * (net.wpMin (net.pipeTo e) - net.wpMax (net.pipeFrom e)) ≤
      y.zetaPipe e t - y.wp (net.pipeFrom e) t
  pipe_soc : ∀ e t,
    y.zetaPipe e t ^ 2 + y.phiPipe e t ^ 2 / net.weymouthPhi e ≤ y.xiPipe e t ^ 2
  pipe_avg_pressure_ineq : ∀ e t, 0 ≤ avgPressureResidual net y.toMoegfDispatch e t

/-- Every feasible MICP dispatch satisfies Lorentz second-order cone membership in
`ProperCone.secondOrderCone (WithLp 2 (ℝ × ℝ))` at each pipeline `e` and period `t`. -/
theorem isMicpFeasible_mem_secondOrderCone {B L Gg Gng N P C R S : Type*}
    [Fintype L] [Fintype Gg] [Fintype Gng] [Fintype P] [Fintype C] [Fintype R] [Fintype S]
    [DecidableEq B] [DecidableEq N]
    {net : MoegfNetwork B L Gg Gng N P C R S}
    (hwp : ∀ m, 0 ≤ net.wpMin m) (hΦ : ∀ e, 0 < net.weymouthPhi e)
    {y : MicpDispatch net} (hy : IsMicpFeasible net y) (e : P) (t : Fin net.horizon) :
    WithLp.toLp 2
      (y.xiPipe e t,
        WithLp.toLp 2 (y.zetaPipe e t, y.phiPipe e t / Real.sqrt (net.weymouthPhi e))) ∈
      ProperCone.secondOrderCone (WithLp 2 (ℝ × ℝ)) := by
  have hξ_nonneg : 0 ≤ y.xiPipe e t := by
    rcases hy.pipe_binary e t with hz | hz
    · have h1 := hy.xi_to_ub e t
      have h2 := hy.xi_to_lb e t
      rw [hz] at h1 h2
      have hwp_n : 0 ≤ y.wp (net.pipeTo e) t :=
        (hwp (net.pipeTo e)).trans (hy.wp_bounds (net.pipeTo e) t).1
      linarith
    · have h1 := hy.xi_from_ub e t
      have h2 := hy.xi_from_lb e t
      rw [hz] at h1 h2
      have hwp_m : 0 ≤ y.wp (net.pipeFrom e) t :=
        (hwp (net.pipeFrom e)).trans (hy.wp_bounds (net.pipeFrom e) t).1
      linarith
  rw [ProperCone.mem_secondOrderCone_iff]
  simp only [WithLp.toLp_fst, WithLp.toLp_snd]
  have hsq :
      ‖WithLp.toLp 2 (y.zetaPipe e t, y.phiPipe e t / Real.sqrt (net.weymouthPhi e))‖ ^ 2 ≤
        y.xiPipe e t ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    simp only [WithLp.toLp_fst, WithLp.toLp_snd, Real.norm_eq_abs, sq_abs,
      div_pow, Real.sq_sqrt (hΦ e).le]
    exact hy.pipe_soc e t
  exact (sq_le_sq₀ (norm_nonneg _) hξ_nonneg).mp hsq

/-- Lift any feasible MOEGF dispatch `x` (with nonnegative nodal pressures and positive Weymouth
coefficients) to a feasible MICP dispatch with the exact same objective value. -/
theorem isMicpFeasible_of_isMoegfFeasible {B L Gg Gng N P C R S : Type*}
    [Fintype L] [Fintype Gg] [Fintype Gng] [Fintype P] [Fintype C] [Fintype R] [Fintype S]
    [DecidableEq B] [DecidableEq N]
    {net : MoegfNetwork B L Gg Gng N P C R S}
    (hwp : ∀ m, 0 ≤ net.wpMin m) (hΦ : ∀ e, 0 < net.weymouthPhi e)
    {x : MoegfDispatch net} (hx : IsMoegfFeasible net x) :
    ∃ y : MicpDispatch net, y.toMoegfDispatch = x ∧ IsMicpFeasible net y := by
  classical
  have hpipe : ∀ e t, ∃ z ξ ζ : ℝ, (z = 0 ∨ z = 1) ∧
      -net.phiPipeMax e * (1 - z) ≤ x.phiPipe e t ∧ x.phiPipe e t ≤ z * net.phiPipeMax e ∧
      x.wp (net.pipeFrom e) t - x.wp (net.pipeTo e) t ≤
        z * (net.wpMax (net.pipeFrom e) - net.wpMin (net.pipeTo e)) ∧
      (1 - z) * (net.wpMin (net.pipeFrom e) - net.wpMax (net.pipeTo e)) ≤
        x.wp (net.pipeFrom e) t - x.wp (net.pipeTo e) t ∧
      ξ - x.wp (net.pipeFrom e) t ≤
        (1 - z) * (net.wpMax (net.pipeTo e) - net.wpMin (net.pipeFrom e)) ∧
      (1 - z) * (net.wpMin (net.pipeTo e) - net.wpMax (net.pipeFrom e)) ≤
        ξ - x.wp (net.pipeFrom e) t ∧
      ξ - x.wp (net.pipeTo e) t ≤
        z * (net.wpMax (net.pipeFrom e) - net.wpMin (net.pipeTo e)) ∧
      z * (net.wpMin (net.pipeFrom e) - net.wpMax (net.pipeTo e)) ≤
        ξ - x.wp (net.pipeTo e) t ∧
      ζ - x.wp (net.pipeTo e) t ≤
        (1 - z) * (net.wpMax (net.pipeFrom e) - net.wpMin (net.pipeTo e)) ∧
      (1 - z) * (net.wpMin (net.pipeFrom e) - net.wpMax (net.pipeTo e)) ≤
        ζ - x.wp (net.pipeTo e) t ∧
      ζ - x.wp (net.pipeFrom e) t ≤
        z * (net.wpMax (net.pipeTo e) - net.wpMin (net.pipeFrom e)) ∧
      z * (net.wpMin (net.pipeTo e) - net.wpMax (net.pipeFrom e)) ≤
        ζ - x.wp (net.pipeFrom e) t ∧
      ζ ^ 2 + x.phiPipe e t ^ 2 / net.weymouthPhi e ≤ ξ ^ 2 := by
    intro e t
    have hweym : x.phiPipe e t * |x.phiPipe e t| =
        net.weymouthPhi e * ((x.wp (net.pipeFrom e) t) ^ 2 - (x.wp (net.pipeTo e) t) ^ 2) :=
      sub_eq_zero.mp (hx.gas.pipe_weymouth e t)
    have hpm0 : 0 ≤ x.wp (net.pipeFrom e) t :=
      (hwp (net.pipeFrom e)).trans (hx.gas.wp_bounds (net.pipeFrom e) t).1
    have hpn0 : 0 ≤ x.wp (net.pipeTo e) t :=
      (hwp (net.pipeTo e)).trans (hx.gas.wp_bounds (net.pipeTo e) t).1
    obtain ⟨z, hz, heq_alt, hfl, hfu, hpu, hpl⟩ := (weymouth_iff_binary_alt (hΦ e) hpm0 hpn0
      (hx.gas.wp_bounds (net.pipeFrom e) t) (hx.gas.wp_bounds (net.pipeTo e) t)
      ⟨(hx.gas.pipe_flow_bounds e t).1, (hx.gas.pipe_flow_bounds e t).2.1⟩).mp hweym
    obtain ⟨ξ, ζ, heq_soc, h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
      (binary_alt_iff_lifted_soc_eq hz
        (hx.gas.wp_bounds (net.pipeFrom e) t) (hx.gas.wp_bounds (net.pipeTo e) t)).mp heq_alt
    have hsoc_le : ζ ^ 2 + x.phiPipe e t ^ 2 / net.weymouthPhi e ≤ ξ ^ 2 := by
      have hdiv : x.phiPipe e t ^ 2 / net.weymouthPhi e = ξ ^ 2 - ζ ^ 2 := by
        rw [heq_soc]; field_simp [(hΦ e).ne']
      linarith
    exact ⟨z, ξ, ζ, hz, hfl, hfu, hpu, hpl, h1, h2, h3, h4, h5, h6, h7, h8, hsoc_le⟩
  choose z ξ ζ hz hfl hfu hpu hpl h1 h2 h3 h4 h5 h6 h7 h8 hsoc using hpipe
  refine ⟨{ x with zPipe := z, xiPipe := ξ, zetaPipe := ζ }, rfl, ?_⟩
  exact ⟨hx.elec.pGen_min, hx.elec.pGen_max, hx.elec.ramp_down, hx.elec.ramp_up,
    hx.elec.pFwd_bounds, hx.elec.pRev_bounds, hx.elec.angle_min, hx.elec.angle_max,
    hx.elec.kcl, fun e t ↦ (hx.elec.pFwd_eq e t).ge, fun e t ↦ (hx.elec.pRev_eq e t).ge,
    hx.coupling, hx.gas.sup_bounds, hx.gas.wp_bounds, hx.gas.nodal_balance,
    hx.gas.pipe_avg_flow, hx.gas.pipe_linepack, hx.gas.pipe_continuity,
    hx.gas.pipe_flow_bounds, hx.gas.non_pipe, hx.binary, hz, fun e t ↦ ⟨hfl e t, hfu e t⟩,
    hpu, hpl, h1, h2, h3, h4, h5, h6, h7, h8, hsoc, fun e t ↦ (hx.gas.pipe_avg_pressure e t).ge⟩

/-- Global lower-bound property of the MICP relaxation: when MOEGF is feasible and the MICP
objective is bounded below on its feasible set, the MICP infimum lower-bounds every MOEGF objective
value. -/
theorem micp_relaxation_lower_bound {B L Gg Gng N P C R S : Type*}
    [Fintype L] [Fintype Gg] [Fintype Gng] [Fintype P] [Fintype C] [Fintype R] [Fintype S]
    [DecidableEq B] [DecidableEq N]
    {net : MoegfNetwork B L Gg Gng N P C R S}
    (hwp : ∀ m, 0 ≤ net.wpMin m) (hΦ : ∀ e, 0 < net.weymouthPhi e)
    (hbdd : BddBelow {v | ∃ y : MicpDispatch net,
      IsMicpFeasible net y ∧ v = moegfObjective net y.toMoegfDispatch})
    {x : MoegfDispatch net} (hx : IsMoegfFeasible net x) :
    sInf {v | ∃ y : MicpDispatch net,
      IsMicpFeasible net y ∧ v = moegfObjective net y.toMoegfDispatch} ≤ moegfObjective net x := by
  obtain ⟨y, hy_eq, hy_feas⟩ := isMicpFeasible_of_isMoegfFeasible hwp hΦ hx
  exact csInf_le hbdd ⟨y, hy_feas, by rw [hy_eq]⟩

/-- Concrete witness demonstrating that `IsMicpFeasible` is a strict relaxation of
`IsMoegfFeasible`: `sampleNetwork` admits a feasible MICP dispatch with pressure `℘_2 = 2`
(`z_pipe = 1`, `ξ = 6`, `ζ = 2`) satisfying the second-order cone and average-pressure inequalities
strictly (`2^2 + 4^2 = 20 ≤ 36 = 6^2` and `(2/3)(8 - 3/2) < tilde{℘}`) while violating the
Weymouth equality (`16 ≠ 32`). -/
noncomputable def micpStrictGapDispatch : MicpDispatch sampleNetwork :=
  { sampleDispatch with
    wp := fun m _ ↦ if m = 0 then 4 else if m = 1 then 6 else 2
    zPipe := fun _ _ ↦ 1
    xiPipe := fun _ _ ↦ 6
    zetaPipe := fun _ _ ↦ 2 }

/-- `micpStrictGapDispatch` is MICP-feasible on `sampleNetwork` while violating the Weymouth
equality (`pipeFlowResidual ≠ 0`), proving strictness of the MICP relaxation. -/
theorem micpStrictGapExample :
    IsMicpFeasible sampleNetwork micpStrictGapDispatch ∧
      ¬ IsMoegfFeasible sampleNetwork micpStrictGapDispatch.toMoegfDispatch := by
  have hfeas := isMoegfFeasible_sampleDispatch
  rcases sampleNetwork_pipe_eval with ⟨hhor, hpf, hpt, hwpMin, hwpMax, hφMax, hΦ⟩
  rcases sampleDispatch_pipe_eval with ⟨hφ, hwpAvg, hwp0, hwp1⟩
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hsqrt5_lb : (2 : ℝ) < Real.sqrt 5 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsqrt5_ub : Real.sqrt 5 < (3 : ℝ) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hy_phi : ∀ e t, micpStrictGapDispatch.phiPipe e t = 4 := hφ
  have hy_wpAvg : ∀ e t, micpStrictGapDispatch.wpAvg e t =
      (2 / 3 : ℝ) * (6 + 2 * Real.sqrt 5 - (12 * Real.sqrt 5) / (6 + 2 * Real.sqrt 5)) :=
    hwpAvg
  have hy_wp0 : ∀ t, micpStrictGapDispatch.wp 0 t = sampleDispatch.wp 0 t := fun t ↦ by
    rw [hwp0]; simp [micpStrictGapDispatch]
  have hy_wp1 : ∀ t, micpStrictGapDispatch.wp 1 t = sampleDispatch.wp 1 t := fun t ↦ by
    rw [hwp1]; simp [micpStrictGapDispatch]
  have hy_wp1' : ∀ t, micpStrictGapDispatch.wp 1 t = 6 := fun t ↦ by
    simp [micpStrictGapDispatch]
  have hy_wp2' : ∀ t, micpStrictGapDispatch.wp 2 t = 2 := fun t ↦ by
    simp [micpStrictGapDispatch]
  have hy_z : ∀ e t, micpStrictGapDispatch.zPipe e t = 1 := fun _ _ ↦ rfl
  have hy_xi : ∀ e t, micpStrictGapDispatch.xiPipe e t = 6 := fun _ _ ↦ rfl
  have hy_zeta : ∀ e t, micpStrictGapDispatch.zetaPipe e t = 2 := fun _ _ ↦ rfl
  constructor
  · refine ⟨hfeas.elec.pGen_min, hfeas.elec.pGen_max, hfeas.elec.ramp_down, hfeas.elec.ramp_up,
      hfeas.elec.pFwd_bounds, hfeas.elec.pRev_bounds, hfeas.elec.angle_min, hfeas.elec.angle_max,
      hfeas.elec.kcl, fun e t ↦ (hfeas.elec.pFwd_eq e t).ge,
      fun e t ↦ (hfeas.elec.pRev_eq e t).ge, hfeas.coupling, hfeas.gas.sup_bounds, ?_,
      hfeas.gas.nodal_balance, hfeas.gas.pipe_avg_flow, hfeas.gas.pipe_linepack,
      hfeas.gas.pipe_continuity, hfeas.gas.pipe_flow_bounds, ?_, hfeas.binary, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro m t; rw [hwpMin m, hwpMax m]
      fin_cases m <;> simp [micpStrictGapDispatch] <;> norm_num
    · exact isNonPipeRelaxedFeasible_sample_of_eq rfl rfl rfl rfl rfl hy_wp0 hy_wp1
    · intro e t; exact Or.inr rfl
    · intro e t; simp only [hy_phi, hφMax, hy_z]; norm_num
    · intro e t; simp only [hpf, hpt, hwpMax, hwpMin, hy_z, hy_wp1', hy_wp2']; norm_num
    · intro e t; simp only [hpf, hpt, hwpMax, hwpMin, hy_z, hy_wp1', hy_wp2']; norm_num
    · intro e t; simp only [hpf, hpt, hwpMax, hwpMin, hy_z, hy_xi, hy_wp1']; norm_num
    · intro e t; simp only [hpf, hpt, hwpMax, hwpMin, hy_z, hy_xi, hy_wp1']; norm_num
    · intro e t; simp only [hpf, hpt, hwpMax, hwpMin, hy_z, hy_xi, hy_wp2']; norm_num
    · intro e t; simp only [hpf, hpt, hwpMax, hwpMin, hy_z, hy_xi, hy_wp2']; norm_num
    · intro e t; simp only [hpf, hpt, hwpMax, hwpMin, hy_z, hy_zeta, hy_wp2']; norm_num
    · intro e t; simp only [hpf, hpt, hwpMax, hwpMin, hy_z, hy_zeta, hy_wp2']; norm_num
    · intro e t; simp only [hpf, hpt, hwpMax, hwpMin, hy_z, hy_zeta, hy_wp1']; norm_num
    · intro e t; simp only [hpf, hpt, hwpMax, hwpMin, hy_z, hy_zeta, hy_wp1']; norm_num
    · intro e t; simp only [hy_zeta, hy_phi, hΦ, hy_xi]; norm_num
    · intro e t
      rw [avgPressureResidual_def, hy_wpAvg e t, hpf e, hpt e, hy_wp1' t, hy_wp2' t]
      have hpos : (0 : ℝ) < 6 + 2 * Real.sqrt 5 := by positivity
      have hid :
          (2 / 3 : ℝ) * (6 + 2 * Real.sqrt 5 - 12 * Real.sqrt 5 / (6 + 2 * Real.sqrt 5)) -
            (2 / 3 : ℝ) * (6 + 2 - 6 * 2 / (6 + 2)) =
          (34 - 2 * Real.sqrt 5) / (3 * (6 + 2 * Real.sqrt 5)) := by
        field_simp [hpos.ne']
        nlinarith [hsq5]
      have hnum_pos : 0 ≤ 34 - 2 * Real.sqrt 5 := by linarith
      have hdiv_nn : 0 ≤ (34 - 2 * Real.sqrt 5) / (3 * (6 + 2 * Real.sqrt 5)) :=
        div_nonneg hnum_pos (by positivity)
      linarith
  · intro hmoegf
    let t0 : Fin sampleNetwork.horizon := ⟨0, by rw [hhor]; norm_num⟩
    have hweym := hmoegf.gas.pipe_weymouth 0 t0
    rw [pipeFlowResidual_def, hpf 0, hpt 0, hΦ 0] at hweym
    change micpStrictGapDispatch.phiPipe 0 t0 * |micpStrictGapDispatch.phiPipe 0 t0| -
        1 * (micpStrictGapDispatch.wp 1 t0 ^ 2 - micpStrictGapDispatch.wp 2 t0 ^ 2) = 0 at hweym
    rw [hy_phi 0 t0, hy_wp1' t0, hy_wp2' t0] at hweym
    norm_num [abs_of_pos (by norm_num : (0 : ℝ) < 4)] at hweym

end MicpProblem

end

end Papers.arxiv_2106_13240
