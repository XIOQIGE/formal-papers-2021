module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergio Amat, David Levin, Juan
   Ruiz-Alvarez, Dionisio F. Yáñez, "Explicit multivariate approximations from cell-average
   data", arXiv:2112.10119v1, https://arxiv.org/abs/2112.10119v1. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.CardinalBSpline.Speleers
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Data.Matrix.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Shared Definitions for Explicit Multivariate Approximations from Cell-Average Data

Defines the finite-difference cell-average reconstruction coefficients and operators, central
factorial numbers of the first kind, repaired Speleers stencil weight formula, univariate and
multivariate $q$-average kernels and quasi-interpolation operators, and multi-dimensional cell
averages, built on `BSpline.cardinalBasis`, `BSpline.speleersWeight`, `BSpline.speleersLinear`,
`BSpline.speleersQuasiInterp`, `BSpline.cellAverage`, `Polynomial`, and `MvPolynomial`.

## Main declarations

* `Papers.arxiv_2112_10119.centralEvenDiff`: centered even finite difference $\Delta^{2r} g(a)$
* `Papers.arxiv_2112_10119.cellAvgRhs`, `Papers.arxiv_2112_10119.cellAvgMatEntry`,
  `Papers.arxiv_2112_10119.cellAvgMatrix`, `Papers.arxiv_2112_10119.cellAvgRhsVec`,
  `Papers.arxiv_2112_10119.cellAvgCoeff`, `Papers.arxiv_2112_10119.cellAvgApprox`,
  `Papers.arxiv_2112_10119.truncatedCellDiff`
* `Papers.arxiv_2112_10119.multiCellAverage`, `Papers.arxiv_2112_10119.axisEvenDiff`,
  `Papers.arxiv_2112_10119.iterateAxisEvenDiff`, `Papers.arxiv_2112_10119.multiCellAvgApprox`
* `Papers.arxiv_2112_10119.centralFactorialFirst`,
  `Papers.arxiv_2112_10119.speleersWeightFormula`,
  `Papers.arxiv_2112_10119.speleersWeightPaperLiteral`,
  `Papers.arxiv_2112_10119.speleersNorm`, `Papers.arxiv_2112_10119.qKernel`,
  `Papers.arxiv_2112_10119.qKernelScaled`, `Papers.arxiv_2112_10119.qAverage`,
  `Papers.arxiv_2112_10119.qQuasiInterp`
* `Papers.arxiv_2112_10119.multiSpeleersNodes`,
  `Papers.arxiv_2112_10119.multiSpeleersWeight`,
  `Papers.arxiv_2112_10119.multiSpeleersLinear`,
  `Papers.arxiv_2112_10119.multiCardinalBasis`,
  `Papers.arxiv_2112_10119.multiQKernel`, `Papers.arxiv_2112_10119.multiQKernelScaled`,
  `Papers.arxiv_2112_10119.multiQAverage`, `Papers.arxiv_2112_10119.multiQuasiInterp`,
  `Papers.arxiv_2112_10119.multiQQuasiInterp`

## Source correspondence

`main.tex` (`arXiv:2112.10119v1`): Sections 2.1–2.2, Sections 3.1–3.3, and Appendix A.

## Formalization notes

Includes `speleersWeightPaperLiteral` alongside the repaired `speleersWeightFormula` to permit
verifiable counterexamples for the upper summation limit discrepancy on even degrees in
Equation (34).
-/

public section

namespace Papers.arxiv_2112_10119

open Finset MeasureTheory

/-! ### 1. Centered Even Differences and Cell-Average Linear System -/

/-- Centered even finite difference $\Delta^{2r} g(a)$ with step size `h`. -/
noncomputable def centralEvenDiff (g : ℝ → ℝ) (h : ℝ) (r : ℕ) (a : ℝ) : ℝ :=
  ∑ s ∈ Finset.range (2 * r + 1),
    (-1 : ℝ) ^ s * ((2 * r).choose s : ℝ) * g (a + (((s : ℤ) - (r : ℤ) : ℤ) : ℝ) * h)

theorem centralEvenDiff_def (g : ℝ → ℝ) (h : ℝ) (r : ℕ) :
    centralEvenDiff g h r = fun a ↦
      ∑ s ∈ Finset.range (2 * r + 1),
        (-1 : ℝ) ^ s * ((2 * r).choose s : ℝ) * g (a + (((s : ℤ) - (r : ℤ) : ℤ) : ℝ) * h) := by
  unfold centralEvenDiff; rfl

@[simp, grind =] theorem centralEvenDiff_apply (g : ℝ → ℝ) (h : ℝ) (r : ℕ) (a : ℝ) :
    centralEvenDiff g h r a =
      ∑ s ∈ Finset.range (2 * r + 1),
        (-1 : ℝ) ^ s * ((2 * r).choose s : ℝ) * g (a + (((s : ℤ) - (r : ℤ) : ℤ) : ℝ) * h) := by
  unfold centralEvenDiff; rfl

theorem centralEvenDiff_zero_order (g : ℝ → ℝ) (h a : ℝ) :
    centralEvenDiff g h 0 a = g a := by
  simp [centralEvenDiff_apply]

theorem centralEvenDiff_zero_fn (h : ℝ) (r : ℕ) (a : ℝ) :
    centralEvenDiff (fun _ ↦ 0) h r a = 0 := by
  simp [centralEvenDiff_apply]

theorem centralEvenDiff_add (g₁ g₂ : ℝ → ℝ) (h : ℝ) (r : ℕ) (a : ℝ) :
    centralEvenDiff (fun x ↦ g₁ x + g₂ x) h r a =
      centralEvenDiff g₁ h r a + centralEvenDiff g₂ h r a := by
  simp only [centralEvenDiff_apply, mul_add, Finset.sum_add_distrib]

theorem centralEvenDiff_smul (c : ℝ) (g : ℝ → ℝ) (h : ℝ) (r : ℕ) (a : ℝ) :
    centralEvenDiff (fun x ↦ c * g x) h r a = c * centralEvenDiff g h r a := by
  simp only [centralEvenDiff_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Index equivalence matching the symmetric sum over `Finset.Icc (-r : ℤ) r`. -/
theorem centralEvenDiff_eq_Icc (g : ℝ → ℝ) (h : ℝ) (r : ℕ) (a : ℝ) :
    centralEvenDiff g h r a =
      ∑ j ∈ Finset.Icc (-(r : ℤ)) (r : ℤ),
        (-1 : ℝ) ^ ((r : ℤ) + j) * ((2 * r).choose (j + (r : ℤ)).toNat : ℝ) *
          g (a + (j : ℝ) * h) := by
  rw [centralEvenDiff_apply]
  refine Finset.sum_bij (fun s _ ↦ (s : ℤ) - (r : ℤ))
    (fun s hs ↦ by
      have hs' := Finset.mem_range.mp hs
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    (fun _ _ _ _ heq ↦ by omega)
    (fun j hj ↦ by
      have hj' := Finset.mem_Icc.mp hj
      refine ⟨(j + (r : ℤ)).toNat, Finset.mem_range.mpr (by omega), by omega⟩)
    (fun s _ ↦ by
      have hsr : ((s : ℤ) - (r : ℤ) + (r : ℤ)).toNat = s := by omega
      have hsign : (-1 : ℝ) ^ s = (-1 : ℝ) ^ ((r : ℤ) + ((s : ℤ) - (r : ℤ))) := by
        rw [show (r : ℤ) + ((s : ℤ) - (r : ℤ)) = (s : ℤ) by omega, zpow_natCast]
      rw [hsr, ← hsign])

/-- Right-hand side coefficient `b_i = -1 / ((2i + 1)! * 2^(2i))` of the Taylor system. -/
def cellAvgRhs (i : ℕ) : ℚ :=
  -(1 : ℚ) / ((((2 * i + 1).factorial : ℚ)) * (2 : ℚ) ^ (2 * i))

theorem cellAvgRhs_def (i : ℕ) :
    cellAvgRhs i = -(1 : ℚ) / ((((2 * i + 1).factorial : ℚ)) * (2 : ℚ) ^ (2 * i)) := by
  unfold cellAvgRhs; rfl

@[simp, grind =] theorem cellAvgRhs_apply (i : ℕ) :
    cellAvgRhs i = -(1 : ℚ) / ((((2 * i + 1).factorial : ℚ)) * (2 : ℚ) ^ (2 * i)) := by
  unfold cellAvgRhs; rfl

/-- Entry `m_{i, j}` of the lower unitriangular Taylor cell-average matrix. -/
def cellAvgMatEntry (i j : ℕ) : ℚ :=
  if j ≤ i then
    ∑ t ∈ Finset.range (i - j + 1),
      ((2 : ℚ) / ((2 : ℚ) ^ (2 * t) * (((2 * t + 1).factorial : ℚ)) *
          (((2 * (i - t)).factorial : ℚ)))) *
        ∑ s ∈ Finset.Icc (j + 1) (2 * j),
          (-1 : ℚ) ^ s * ((2 * j).choose s : ℚ) * ((s : ℚ) - (j : ℚ)) ^ (2 * (i - t))
  else 0

theorem cellAvgMatEntry_def (i j : ℕ) :
    cellAvgMatEntry i j =
      if j ≤ i then
        ∑ t ∈ Finset.range (i - j + 1),
          ((2 : ℚ) / ((2 : ℚ) ^ (2 * t) * (((2 * t + 1).factorial : ℚ)) *
              (((2 * (i - t)).factorial : ℚ)))) *
            ∑ s ∈ Finset.Icc (j + 1) (2 * j),
              (-1 : ℚ) ^ s * ((2 * j).choose s : ℚ) * ((s : ℚ) - (j : ℚ)) ^ (2 * (i - t))
      else 0 := by
  unfold cellAvgMatEntry; rfl

/-- The `m × m` lower triangular matrix `(m_{i, j})_{1 ≤ i, j ≤ m}`. -/
def cellAvgMatrix (m : ℕ) : Matrix (Fin m) (Fin m) ℚ :=
  Matrix.of fun i j ↦ cellAvgMatEntry (i.1 + 1) (j.1 + 1)

theorem cellAvgMatrix_def (m : ℕ) :
    cellAvgMatrix m = Matrix.of fun i j ↦ cellAvgMatEntry (i.1 + 1) (j.1 + 1) := by
  unfold cellAvgMatrix; rfl

@[simp, grind =] theorem cellAvgMatrix_apply (m : ℕ) (i j : Fin m) :
    cellAvgMatrix m i j = cellAvgMatEntry (i.1 + 1) (j.1 + 1) := by
  unfold cellAvgMatrix; rfl

/-- The `m`-vector `(b_i)_{1 ≤ i ≤ m}` of right-hand side Taylor constants. -/
def cellAvgRhsVec (m : ℕ) : Fin m → ℚ :=
  fun i ↦ cellAvgRhs (i.1 + 1)

theorem cellAvgRhsVec_def (m : ℕ) :
    cellAvgRhsVec m = fun i ↦ cellAvgRhs (i.1 + 1) := by
  unfold cellAvgRhsVec; rfl

@[simp, grind =] theorem cellAvgRhsVec_apply (m : ℕ) (i : Fin m) :
    cellAvgRhsVec m i = cellAvgRhs (i.1 + 1) := by
  unfold cellAvgRhsVec; rfl

/-- Canonical recursive sequence `a_k` with `a_0 = 1` and
`a_{k+1} = b_{k+1} - ∑_{r=1}^k m_{k+1,r} a_r`. -/
def cellAvgCoeff : ℕ → ℚ
  | 0 => 1
  | k + 1 =>
    cellAvgRhs (k + 1) -
      ∑ r ∈ (Finset.Icc 1 k).attach, cellAvgMatEntry (k + 1) r.1 * cellAvgCoeff r.1
termination_by k => k
decreasing_by
  have hr := (Finset.mem_Icc.mp r.2).2
  omega

@[simp, grind =] theorem cellAvgCoeff_zero : cellAvgCoeff 0 = 1 := by
  rw [cellAvgCoeff]

theorem cellAvgCoeff_succ (k : ℕ) :
    cellAvgCoeff (k + 1) =
      cellAvgRhs (k + 1) -
        ∑ r ∈ Finset.Icc 1 k, cellAvgMatEntry (k + 1) r * cellAvgCoeff r := by
  conv_lhs => rw [cellAvgCoeff]
  congr 1
  exact Finset.sum_attach (Finset.Icc 1 k) fun r ↦ cellAvgMatEntry (k + 1) r * cellAvgCoeff r

/-- Order-`m` univariate cell-average to point-value reconstruction
`∑_{r=0}^m a_r Δ^{2r} \bar{f}(a)`. -/
noncomputable def cellAvgApprox (f : ℝ → ℝ) (h : ℝ) (m : ℕ) (a : ℝ) : ℝ :=
  ∑ r ∈ Finset.range (m + 1),
    (cellAvgCoeff r : ℝ) * centralEvenDiff (BSpline.cellAverage f h) h r a

theorem cellAvgApprox_def (f : ℝ → ℝ) (h : ℝ) (m : ℕ) :
    cellAvgApprox f h m = fun a ↦
      ∑ r ∈ Finset.range (m + 1),
        (cellAvgCoeff r : ℝ) * centralEvenDiff (BSpline.cellAverage f h) h r a := by
  unfold cellAvgApprox; rfl

@[simp, grind =] theorem cellAvgApprox_apply (f : ℝ → ℝ) (h : ℝ) (m : ℕ) (a : ℝ) :
    cellAvgApprox f h m a =
      ∑ r ∈ Finset.range (m + 1),
        (cellAvgCoeff r : ℝ) * centralEvenDiff (BSpline.cellAverage f h) h r a := by
  unfold cellAvgApprox; rfl

/-- Truncated Taylor expansion `\Delta^{2r}_m \bar{f}(a)` of the `2r`-th cell difference. -/
noncomputable def truncatedCellDiff (f : ℝ → ℝ) (s : Set ℝ) (h : ℝ) (m r : ℕ) (a : ℝ) : ℝ :=
  if r ≤ m then
    ∑ i ∈ Finset.Icc r m,
      (cellAvgMatEntry i r : ℝ) * h ^ (2 * i) * iteratedDerivWithin (2 * i) f s a
  else 0

theorem truncatedCellDiff_def (f : ℝ → ℝ) (s : Set ℝ) (h : ℝ) (m r : ℕ) (a : ℝ) :
    truncatedCellDiff f s h m r a =
      if r ≤ m then
        ∑ i ∈ Finset.Icc r m,
          (cellAvgMatEntry i r : ℝ) * h ^ (2 * i) * iteratedDerivWithin (2 * i) f s a
      else 0 := by
  unfold truncatedCellDiff; rfl

/-! ### 2. Multi-Dimensional Cell Averages and Coordinate Differences -/

/-- Multivariate cell average of `f : (Fin k → ℝ) → ℝ` centered at `s` with box steps `h`. -/
noncomputable def multiCellAverage {k : ℕ} (f : (Fin k → ℝ) → ℝ) (h s : Fin k → ℝ) : ℝ :=
  (∏ l : Fin k, h l)⁻¹ *
    ∫ x in Set.pi Set.univ fun l ↦ Set.Icc (s l - h l / 2) (s l + h l / 2), f x

theorem multiCellAverage_def {k : ℕ} (f : (Fin k → ℝ) → ℝ) (h : Fin k → ℝ) :
    multiCellAverage f h = fun s ↦
      (∏ l : Fin k, h l)⁻¹ *
        ∫ x in Set.pi Set.univ fun l ↦ Set.Icc (s l - h l / 2) (s l + h l / 2), f x := by
  unfold multiCellAverage; rfl

@[simp, grind =] theorem multiCellAverage_apply {k : ℕ} (f : (Fin k → ℝ) → ℝ) (h s : Fin k → ℝ) :
    multiCellAverage f h s =
      (∏ l : Fin k, h l)⁻¹ *
        ∫ x in Set.pi Set.univ fun l ↦ Set.Icc (s l - h l / 2) (s l + h l / 2), f x := by
  unfold multiCellAverage; rfl

/-- Centered `2r`-th difference operator along coordinate axis `l : Fin k` with step `h l`. -/
noncomputable def axisEvenDiff {k : ℕ} (g : (Fin k → ℝ) → ℝ) (h : Fin k → ℝ)
    (l : Fin k) (r : ℕ) (s : Fin k → ℝ) : ℝ :=
  ∑ j ∈ Finset.range (2 * r + 1),
    (-1 : ℝ) ^ j * ((2 * r).choose j : ℝ) *
      g (Function.update s l (s l + (((j : ℤ) - (r : ℤ) : ℤ) : ℝ) * h l))

theorem axisEvenDiff_def {k : ℕ} (g : (Fin k → ℝ) → ℝ) (h : Fin k → ℝ) (l : Fin k) (r : ℕ) :
    axisEvenDiff g h l r = fun s ↦
      ∑ j ∈ Finset.range (2 * r + 1),
        (-1 : ℝ) ^ j * ((2 * r).choose j : ℝ) *
          g (Function.update s l (s l + (((j : ℤ) - (r : ℤ) : ℤ) : ℝ) * h l)) := by
  unfold axisEvenDiff; rfl

@[simp, grind =] theorem axisEvenDiff_apply {k : ℕ} (g : (Fin k → ℝ) → ℝ) (h : Fin k → ℝ)
    (l : Fin k) (r : ℕ) (s : Fin k → ℝ) :
    axisEvenDiff g h l r s =
      ∑ j ∈ Finset.range (2 * r + 1),
        (-1 : ℝ) ^ j * ((2 * r).choose j : ℝ) *
          g (Function.update s l (s l + (((j : ℤ) - (r : ℤ) : ℤ) : ℝ) * h l)) := by
  unfold axisEvenDiff; rfl

/-- Tensor-product composition `\Delta^{2 r_1, x_1} \cdots \Delta^{2 r_k, x_k} g(s)`. -/
noncomputable def iterateAxisEvenDiff {k : ℕ} (g : (Fin k → ℝ) → ℝ) (h : Fin k → ℝ)
    (r : Fin k → ℕ) (s : Fin k → ℝ) : ℝ :=
  ∑ j ∈ Fintype.piFinset (fun l ↦ Finset.range (2 * r l + 1)),
    (∏ l : Fin k, (-1 : ℝ) ^ (j l) * ((2 * r l).choose (j l) : ℝ)) *
      g (fun l ↦ s l + (((j l : ℤ) - (r l : ℤ) : ℤ) : ℝ) * h l)

theorem iterateAxisEvenDiff_def {k : ℕ} (g : (Fin k → ℝ) → ℝ) (h : Fin k → ℝ) (r : Fin k → ℕ) :
    iterateAxisEvenDiff g h r = fun s ↦
      ∑ j ∈ Fintype.piFinset (fun l ↦ Finset.range (2 * r l + 1)),
        (∏ l : Fin k, (-1 : ℝ) ^ (j l) * ((2 * r l).choose (j l) : ℝ)) *
          g (fun l ↦ s l + (((j l : ℤ) - (r l : ℤ) : ℤ) : ℝ) * h l) := by
  unfold iterateAxisEvenDiff; rfl

@[simp, grind =] theorem iterateAxisEvenDiff_apply {k : ℕ} (g : (Fin k → ℝ) → ℝ) (h : Fin k → ℝ)
    (r : Fin k → ℕ) (s : Fin k → ℝ) :
    iterateAxisEvenDiff g h r s =
      ∑ j ∈ Fintype.piFinset (fun l ↦ Finset.range (2 * r l + 1)),
        (∏ l : Fin k, (-1 : ℝ) ^ (j l) * ((2 * r l).choose (j l) : ℝ)) *
          g (fun l ↦ s l + (((j l : ℤ) - (r l : ℤ) : ℤ) : ℝ) * h l) := by
  unfold iterateAxisEvenDiff; rfl

/-- Multivariate cell-average to point-value approximation of orders `m : Fin k → ℕ`. -/
noncomputable def multiCellAvgApprox {k : ℕ} (f : (Fin k → ℝ) → ℝ) (h : Fin k → ℝ)
    (m : Fin k → ℕ) (s : Fin k → ℝ) : ℝ :=
  ∑ r ∈ Fintype.piFinset (fun l ↦ Finset.range (m l + 1)),
    (∏ l : Fin k, (cellAvgCoeff (r l) : ℝ)) *
      iterateAxisEvenDiff (multiCellAverage f h) h r s

theorem multiCellAvgApprox_def {k : ℕ} (f : (Fin k → ℝ) → ℝ) (h : Fin k → ℝ) (m : Fin k → ℕ) :
    multiCellAvgApprox f h m = fun s ↦
      ∑ r ∈ Fintype.piFinset (fun l ↦ Finset.range (m l + 1)),
        (∏ l : Fin k, (cellAvgCoeff (r l) : ℝ)) *
          iterateAxisEvenDiff (multiCellAverage f h) h r s := by
  unfold multiCellAvgApprox; rfl

@[simp, grind =] theorem multiCellAvgApprox_apply {k : ℕ} (f : (Fin k → ℝ) → ℝ) (h : Fin k → ℝ)
    (m : Fin k → ℕ) (s : Fin k → ℝ) :
    multiCellAvgApprox f h m s =
      ∑ r ∈ Fintype.piFinset (fun l ↦ Finset.range (m l + 1)),
        (∏ l : Fin k, (cellAvgCoeff (r l) : ℝ)) *
          iterateAxisEvenDiff (multiCellAverage f h) h r s := by
  unfold multiCellAvgApprox; rfl

/-! ### 3. Central Factorial Numbers, Speleers Weights, and Univariate $q$-Averages -/

/-- Central factorial numbers of the first kind `t(i, j)` computed by two-step recursion. -/
def centralFactorialFirst : ℕ → ℕ → ℚ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | 1, 0 => 0
  | 1, 1 => 1
  | 1, _ + 2 => 0
  | _ + 2, 0 => 0
  | i + 2, 1 => ∏ l ∈ Finset.Icc 1 (i + 1), (((i + 2 : ℕ) : ℚ) / 2 - (l : ℚ))
  | i + 2, j + 2 =>
    if j + 2 > i + 2 then 0
    else if j + 2 = i + 2 then 1
    else centralFactorialFirst i j -
      (((i : ℚ) / 2) ^ 2) * centralFactorialFirst i (j + 2)

@[simp, grind =] theorem centralFactorialFirst_zero_zero :
    centralFactorialFirst 0 0 = 1 := by rfl
@[simp, grind =] theorem centralFactorialFirst_one_one :
    centralFactorialFirst 1 1 = 1 := by rfl
@[simp, grind =] theorem centralFactorialFirst_zero_right (i : ℕ) (hi : 0 < i) :
    centralFactorialFirst i 0 = 0 := by
  rcases i with _ | _ | i <;> [omega; rfl; rfl]

theorem centralFactorialFirst_one_eq_prod (i : ℕ) (hi : 2 ≤ i) :
    centralFactorialFirst i 1 =
      ∏ l ∈ Finset.Icc 1 (i - 1), ((i : ℚ) / 2 - (l : ℚ)) := by
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 2 := ⟨i - 2, by omega⟩
  simp [centralFactorialFirst]

theorem centralFactorialFirst_self (i : ℕ) : centralFactorialFirst i i = 1 := by
  rcases i with _ | _ | i
  · rfl
  · rfl
  · simp [centralFactorialFirst]

theorem centralFactorialFirst_eq_zero_of_lt {i j : ℕ} (hij : i < j) :
    centralFactorialFirst i j = 0 := by
  rcases i with _ | _ | i
  · obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    rfl
  · obtain ⟨k, rfl⟩ : ∃ k, j = k + 2 := ⟨j - 2, by omega⟩
    rfl
  · obtain ⟨k, rfl⟩ : ∃ k, j = k + 2 := ⟨j - 2, by omega⟩
    have hgt : k + 2 > i + 2 := hij
    simp [centralFactorialFirst, hgt]

theorem centralFactorialFirst_rec (i j : ℕ) (hj2 : 2 ≤ j) (hji : j < i) :
    centralFactorialFirst i j =
      centralFactorialFirst (i - 2) (j - 2) -
        (((i - 2 : ℕ) : ℚ) / 2) ^ 2 * centralFactorialFirst (i - 2) j := by
  obtain ⟨i', rfl⟩ : ∃ i', i = i' + 2 := ⟨i - 2, by omega⟩
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 2 := ⟨j - 2, by omega⟩
  rw [centralFactorialFirst, ite_eq_right (by omega), ite_eq_right (by omega)]
  simp

/-- Repaired explicit central-factorial formula for the Speleers stencil weights `c_{p, j}`. -/
noncomputable def speleersWeightFormula (p : ℕ) (j : ℤ) : ℝ :=
  if j ∈ BSpline.speleersNodes p then
    ∑ l ∈ Finset.range (p / 2 + 1),
      ((centralFactorialFirst (2 * l + p + 1) (p + 1) : ℝ) /
          (((2 * l + p + 1).choose (p + 1) : ℕ) : ℝ)) *
        ∑ i ∈ Finset.range (2 * l + 1),
          if (l : ℤ) - (i : ℤ) + (((p + 2) / 2 : ℕ) : ℤ) = j + 1 + ((p / 2 : ℕ) : ℤ) then
            (-1 : ℝ) ^ i / ((i.factorial : ℝ) * ((2 * l - i).factorial : ℝ))
          else 0
  else 0

theorem speleersWeightFormula_def (p : ℕ) :
    speleersWeightFormula p = fun j ↦
      if j ∈ BSpline.speleersNodes p then
        ∑ l ∈ Finset.range (p / 2 + 1),
          ((centralFactorialFirst (2 * l + p + 1) (p + 1) : ℝ) /
              (((2 * l + p + 1).choose (p + 1) : ℕ) : ℝ)) *
            ∑ i ∈ Finset.range (2 * l + 1),
              if (l : ℤ) - (i : ℤ) + (((p + 2) / 2 : ℕ) : ℤ) = j + 1 + ((p / 2 : ℕ) : ℤ) then
                (-1 : ℝ) ^ i / ((i.factorial : ℝ) * ((2 * l - i).factorial : ℝ))
              else 0
      else 0 := by
  unfold speleersWeightFormula; rfl

theorem speleersWeightFormula_apply (p : ℕ) (j : ℤ) :
    speleersWeightFormula p j =
      if j ∈ BSpline.speleersNodes p then
        ∑ l ∈ Finset.range (p / 2 + 1),
          ((centralFactorialFirst (2 * l + p + 1) (p + 1) : ℝ) /
              (((2 * l + p + 1).choose (p + 1) : ℕ) : ℝ)) *
            ∑ i ∈ Finset.range (2 * l + 1),
              if (l : ℤ) - (i : ℤ) + (((p + 2) / 2 : ℕ) : ℤ) = j + 1 + ((p / 2 : ℕ) : ℤ) then
                (-1 : ℝ) ^ i / ((i.factorial : ℝ) * ((2 * l - i).factorial : ℝ))
              else 0
      else 0 := by
  unfold speleersWeightFormula; rfl

/-- Literal formula using the printed upper summation bound `\lfloor (p + 1) / 2 \rfloor - 1`. -/
noncomputable def speleersWeightPaperLiteral (p : ℕ) (j : ℤ) : ℝ :=
  if j ∈ BSpline.speleersNodes p then
    ∑ l ∈ Finset.range ((p + 1) / 2),
      ((centralFactorialFirst (2 * l + p + 1) (p + 1) : ℝ) /
          (((2 * l + p + 1).choose (p + 1) : ℕ) : ℝ)) *
        ∑ i ∈ Finset.range (2 * l + 1),
          if (l : ℤ) - (i : ℤ) + (((p + 2) / 2 : ℕ) : ℤ) = j + 1 + ((p / 2 : ℕ) : ℤ) then
            (-1 : ℝ) ^ i / ((i.factorial : ℝ) * ((2 * l - i).factorial : ℝ))
          else 0
  else 0

theorem speleersWeightPaperLiteral_def (p : ℕ) :
    speleersWeightPaperLiteral p = fun j ↦
      if j ∈ BSpline.speleersNodes p then
        ∑ l ∈ Finset.range ((p + 1) / 2),
          ((centralFactorialFirst (2 * l + p + 1) (p + 1) : ℝ) /
              (((2 * l + p + 1).choose (p + 1) : ℕ) : ℝ)) *
            ∑ i ∈ Finset.range (2 * l + 1),
              if (l : ℤ) - (i : ℤ) + (((p + 2) / 2 : ℕ) : ℤ) = j + 1 + ((p / 2 : ℕ) : ℤ) then
                (-1 : ℝ) ^ i / ((i.factorial : ℝ) * ((2 * l - i).factorial : ℝ))
              else 0
      else 0 := by
  unfold speleersWeightPaperLiteral; rfl

theorem speleersWeightPaperLiteral_apply (p : ℕ) (j : ℤ) :
    speleersWeightPaperLiteral p j =
      if j ∈ BSpline.speleersNodes p then
        ∑ l ∈ Finset.range ((p + 1) / 2),
          ((centralFactorialFirst (2 * l + p + 1) (p + 1) : ℝ) /
              (((2 * l + p + 1).choose (p + 1) : ℕ) : ℝ)) *
            ∑ i ∈ Finset.range (2 * l + 1),
              if (l : ℤ) - (i : ℤ) + (((p + 2) / 2 : ℕ) : ℤ) = j + 1 + ((p / 2 : ℕ) : ℤ) then
                (-1 : ℝ) ^ i / ((i.factorial : ℝ) * ((2 * l - i).factorial : ℝ))
              else 0
      else 0 := by
  unfold speleersWeightPaperLiteral; rfl

/-- The $\ell^\infty$ operator norm `||L_p||_\infty = \sum_{j} |c_{p, j}|`. -/
noncomputable def speleersNorm (p : ℕ) : ℝ :=
  ∑ j ∈ BSpline.speleersNodes p, |BSpline.speleersWeight p j|

theorem speleersNorm_def (p : ℕ) :
    speleersNorm p = ∑ j ∈ BSpline.speleersNodes p, |BSpline.speleersWeight p j| := by
  unfold speleersNorm; rfl

theorem speleersNorm_nonneg (p : ℕ) : 0 ≤ speleersNorm p :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- Weight kernel `\omega^q`: Kronecker indicator at `q = 0` and B-spline `B_{q-1}` for `q ≥ 1`. -/
noncomputable def qKernel : ℕ → ℝ → ℝ
  | 0, x => if x = 0 then 1 else 0
  | q + 1, x => BSpline.cardinalBasis q x

@[simp, grind =] theorem qKernel_zero (x : ℝ) :
    qKernel 0 x = if x = 0 then 1 else 0 := by rfl
@[simp, grind =] theorem qKernel_succ (q : ℕ) (x : ℝ) :
    qKernel (q + 1) x = BSpline.cardinalBasis q x := by rfl

/-- Scaled kernel `\omega^q_h(x) = h⁻¹ \omega^q(x / h)`. -/
noncomputable def qKernelScaled (q : ℕ) (h x : ℝ) : ℝ :=
  h⁻¹ * qKernel q (x / h)

theorem qKernelScaled_def (q : ℕ) (h : ℝ) :
    qKernelScaled q h = fun x ↦ h⁻¹ * qKernel q (x / h) := by
  unfold qKernelScaled; rfl

@[simp, grind =] theorem qKernelScaled_apply (q : ℕ) (h x : ℝ) :
    qKernelScaled q h x = h⁻¹ * qKernel q (x / h) := by
  unfold qKernelScaled; rfl

/-- Local $q$-average datum `f^q_n` at grid node `n * h`: point value at `q = 0`, integral
inner product against `\omega^q_h(\cdot - n h)` for `q ≥ 1`. -/
noncomputable def qAverage : ℕ → (ℝ → ℝ) → ℝ → ℤ → ℝ
  | 0, f, h, n => f ((n : ℝ) * h)
  | q + 1, f, h, n => ∫ x : ℝ, f x * qKernelScaled (q + 1) h (x - (n : ℝ) * h)

@[simp, grind =] theorem qAverage_zero (f : ℝ → ℝ) (h : ℝ) (n : ℤ) :
    qAverage 0 f h n = f ((n : ℝ) * h) := by rfl

@[simp, grind =] theorem qAverage_succ (q : ℕ) (f : ℝ → ℝ) (h : ℝ) (n : ℤ) :
    qAverage (q + 1) f h n =
      ∫ x : ℝ, f x * qKernelScaled (q + 1) h (x - (n : ℝ) * h) := by rfl

/-- Univariate $q$-average quasi-interpolation operator `Q^q_p(f)(x)`. -/
noncomputable def qQuasiInterp (p q : ℕ) (f : ℝ → ℝ) (h x : ℝ) : ℝ :=
  ∑' n : ℤ,
    BSpline.speleersLinear (p + q) (fun j ↦ qAverage q f h (n + j)) *
      BSpline.cardinalBasis p (x / h - (n : ℝ))

theorem qQuasiInterp_def (p q : ℕ) (f : ℝ → ℝ) (h : ℝ) :
    qQuasiInterp p q f h = fun x ↦
      ∑' n : ℤ,
        BSpline.speleersLinear (p + q) (fun j ↦ qAverage q f h (n + j)) *
          BSpline.cardinalBasis p (x / h - (n : ℝ)) := by
  unfold qQuasiInterp; rfl

@[simp, grind =] theorem qQuasiInterp_apply (p q : ℕ) (f : ℝ → ℝ) (h x : ℝ) :
    qQuasiInterp p q f h x =
      ∑' n : ℤ,
        BSpline.speleersLinear (p + q) (fun j ↦ qAverage q f h (n + j)) *
          BSpline.cardinalBasis p (x / h - (n : ℝ)) := by
  unfold qQuasiInterp; rfl

theorem qQuasiInterp_zero (p : ℕ) (f : ℝ → ℝ) (h x : ℝ) :
    qQuasiInterp p 0 f h x = BSpline.speleersQuasiInterp p f h x := by
  simp only [qQuasiInterp_apply, Nat.add_zero, BSpline.speleersQuasiInterp_apply,
    BSpline.speleersFunctional_apply, qAverage_zero, Int.cast_add]

/-! ### 4. Multivariate Quasi-Interpolation Operators from $q$-Average Data -/

/-- Tensor-product Speleers stencil node finset in `ℤ^k`. -/
def multiSpeleersNodes {k : ℕ} (p : Fin k → ℕ) : Finset (Fin k → ℤ) :=
  Fintype.piFinset fun l ↦ BSpline.speleersNodes (p l)

theorem multiSpeleersNodes_def {k : ℕ} (p : Fin k → ℕ) :
    multiSpeleersNodes p = Fintype.piFinset fun l ↦ BSpline.speleersNodes (p l) := by
  unfold multiSpeleersNodes; rfl

@[simp, grind =] theorem mem_multiSpeleersNodes {k : ℕ} (p : Fin k → ℕ) (j : Fin k → ℤ) :
    j ∈ multiSpeleersNodes p ↔ ∀ l, j l ∈ BSpline.speleersNodes (p l) := by
  simp [multiSpeleersNodes_def]

/-- Tensor-product Speleers stencil weight `\prod_{l=1}^k c_{p_l, j_l}`. -/
noncomputable def multiSpeleersWeight {k : ℕ} (p : Fin k → ℕ) (j : Fin k → ℤ) : ℝ :=
  ∏ l : Fin k, BSpline.speleersWeight (p l) (j l)

theorem multiSpeleersWeight_def {k : ℕ} (p : Fin k → ℕ) :
    multiSpeleersWeight p = fun j ↦ ∏ l : Fin k, BSpline.speleersWeight (p l) (j l) := by
  unfold multiSpeleersWeight; rfl

@[simp, grind =] theorem multiSpeleersWeight_apply {k : ℕ} (p : Fin k → ℕ) (j : Fin k → ℤ) :
    multiSpeleersWeight p j = ∏ l : Fin k, BSpline.speleersWeight (p l) (j l) := by
  unfold multiSpeleersWeight; rfl

/-- Tensor-product Speleers coefficient functional `L_{\mathbf{p}}(v)`. -/
noncomputable def multiSpeleersLinear {k : ℕ} (p : Fin k → ℕ) (v : (Fin k → ℤ) → ℝ) : ℝ :=
  ∑ j ∈ multiSpeleersNodes p, multiSpeleersWeight p j * v j

theorem multiSpeleersLinear_def {k : ℕ} (p : Fin k → ℕ) :
    multiSpeleersLinear p = fun v ↦
      ∑ j ∈ multiSpeleersNodes p, multiSpeleersWeight p j * v j := by
  unfold multiSpeleersLinear; rfl

@[simp, grind =] theorem multiSpeleersLinear_apply {k : ℕ} (p : Fin k → ℕ)
    (v : (Fin k → ℤ) → ℝ) :
    multiSpeleersLinear p v =
      ∑ j ∈ multiSpeleersNodes p, multiSpeleersWeight p j * v j := by
  unfold multiSpeleersLinear; rfl

theorem multiSpeleersLinear_add {k : ℕ} (p : Fin k → ℕ) (v w : (Fin k → ℤ) → ℝ) :
    multiSpeleersLinear p (v + w) = multiSpeleersLinear p v + multiSpeleersLinear p w := by
  simp only [multiSpeleersLinear_apply, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem multiSpeleersLinear_smul {k : ℕ} (p : Fin k → ℕ) (c : ℝ) (v : (Fin k → ℤ) → ℝ) :
    multiSpeleersLinear p (c • v) = c * multiSpeleersLinear p v := by
  simp only [multiSpeleersLinear_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Tensor-product centered cardinal B-spline `B_{\mathbf{p}}(y) = \prod_l B_{p_l}(y_l)`. -/
noncomputable def multiCardinalBasis {k : ℕ} (p : Fin k → ℕ) (y : Fin k → ℝ) : ℝ :=
  ∏ l : Fin k, BSpline.cardinalBasis (p l) (y l)

theorem multiCardinalBasis_def {k : ℕ} (p : Fin k → ℕ) :
    multiCardinalBasis p = fun y ↦ ∏ l : Fin k, BSpline.cardinalBasis (p l) (y l) := by
  unfold multiCardinalBasis; rfl

@[simp, grind =] theorem multiCardinalBasis_apply {k : ℕ} (p : Fin k → ℕ) (y : Fin k → ℝ) :
    multiCardinalBasis p y = ∏ l : Fin k, BSpline.cardinalBasis (p l) (y l) := by
  unfold multiCardinalBasis; rfl

/-- Tensor-product weight kernel `\omega^{\mathbf{q}}(x) = \prod_l \omega^q(x_l)`. -/
noncomputable def multiQKernel {k : ℕ} (q : ℕ) (x : Fin k → ℝ) : ℝ :=
  ∏ l : Fin k, qKernel q (x l)

theorem multiQKernel_def {k : ℕ} (q : ℕ) :
    multiQKernel (k := k) q = fun x ↦ ∏ l : Fin k, qKernel q (x l) := by
  unfold multiQKernel; rfl

@[simp, grind =] theorem multiQKernel_apply {k : ℕ} (q : ℕ) (x : Fin k → ℝ) :
    multiQKernel q x = ∏ l : Fin k, qKernel q (x l) := by
  unfold multiQKernel; rfl

/-- Scaled multivariate weight kernel
`\omega^{\mathbf{q}}_h(x) = h^{-k} \omega^{\mathbf{q}}(x / h)`. -/
noncomputable def multiQKernelScaled {k : ℕ} (q : ℕ) (h : ℝ) (x : Fin k → ℝ) : ℝ :=
  h⁻¹ ^ k * multiQKernel q (fun l ↦ x l / h)

theorem multiQKernelScaled_def {k : ℕ} (q : ℕ) (h : ℝ) :
    multiQKernelScaled (k := k) q h = fun x ↦ h⁻¹ ^ k * multiQKernel q (fun l ↦ x l / h) := by
  unfold multiQKernelScaled; rfl

@[simp, grind =] theorem multiQKernelScaled_apply {k : ℕ} (q : ℕ) (h : ℝ) (x : Fin k → ℝ) :
    multiQKernelScaled q h x = h⁻¹ ^ k * multiQKernel q (fun l ↦ x l / h) := by
  unfold multiQKernelScaled; rfl

/-- Multivariate $q$-average datum `f^q_{\mathbf{n}}` at grid point `\mathbf{n} h`. -/
noncomputable def multiQAverage {k : ℕ} :
    ℕ → ((Fin k → ℝ) → ℝ) → ℝ → (Fin k → ℤ) → ℝ
  | 0, f, h, n => f (fun l ↦ (n l : ℝ) * h)
  | q + 1, f, h, n =>
    ∫ x : Fin k → ℝ, f x * multiQKernelScaled (q + 1) h (fun l ↦ x l - (n l : ℝ) * h)

@[simp, grind =] theorem multiQAverage_zero {k : ℕ} (f : (Fin k → ℝ) → ℝ) (h : ℝ)
    (n : Fin k → ℤ) :
    multiQAverage 0 f h n = f (fun l ↦ (n l : ℝ) * h) := by rfl

@[simp, grind =] theorem multiQAverage_succ {k : ℕ} (q : ℕ) (f : (Fin k → ℝ) → ℝ) (h : ℝ)
    (n : Fin k → ℤ) :
    multiQAverage (q + 1) f h n =
      ∫ x : Fin k → ℝ,
        f x * multiQKernelScaled (q + 1) h (fun l ↦ x l - (n l : ℝ) * h) := by rfl

/-- Multivariate point-value Speleers quasi-interpolation operator `Q_{\mathbf{p}}(f)(x)`. -/
noncomputable def multiQuasiInterp {k : ℕ} (p : Fin k → ℕ) (f : (Fin k → ℝ) → ℝ)
    (h : ℝ) (x : Fin k → ℝ) : ℝ :=
  ∑' n : Fin k → ℤ,
    multiSpeleersLinear p (fun j ↦ f (fun l ↦ ((n l + j l : ℤ) : ℝ) * h)) *
      multiCardinalBasis p (fun l ↦ x l / h - (n l : ℝ))

theorem multiQuasiInterp_def {k : ℕ} (p : Fin k → ℕ) (f : (Fin k → ℝ) → ℝ) (h : ℝ) :
    multiQuasiInterp p f h = fun x ↦
      ∑' n : Fin k → ℤ,
        multiSpeleersLinear p (fun j ↦ f (fun l ↦ ((n l + j l : ℤ) : ℝ) * h)) *
          multiCardinalBasis p (fun l ↦ x l / h - (n l : ℝ)) := by
  unfold multiQuasiInterp; rfl

@[simp, grind =] theorem multiQuasiInterp_apply {k : ℕ} (p : Fin k → ℕ) (f : (Fin k → ℝ) → ℝ)
    (h : ℝ) (x : Fin k → ℝ) :
    multiQuasiInterp p f h x =
      ∑' n : Fin k → ℤ,
        multiSpeleersLinear p (fun j ↦ f (fun l ↦ ((n l + j l : ℤ) : ℝ) * h)) *
          multiCardinalBasis p (fun l ↦ x l / h - (n l : ℝ)) := by
  unfold multiQuasiInterp; rfl

/-- Multivariate $q$-average Speleers quasi-interpolation operator `Q^q_{\mathbf{p}}(f)(x)`. -/
noncomputable def multiQQuasiInterp {k : ℕ} (p : Fin k → ℕ) (q : ℕ) (f : (Fin k → ℝ) → ℝ)
    (h : ℝ) (x : Fin k → ℝ) : ℝ :=
  ∑' n : Fin k → ℤ,
    multiSpeleersLinear (fun l ↦ p l + q) (fun j ↦ multiQAverage q f h (fun l ↦ n l + j l)) *
      multiCardinalBasis p (fun l ↦ x l / h - (n l : ℝ))

theorem multiQQuasiInterp_def {k : ℕ} (p : Fin k → ℕ) (q : ℕ) (f : (Fin k → ℝ) → ℝ) (h : ℝ) :
    multiQQuasiInterp p q f h = fun x ↦
      ∑' n : Fin k → ℤ,
        multiSpeleersLinear (fun l ↦ p l + q) (fun j ↦ multiQAverage q f h (fun l ↦ n l + j l)) *
          multiCardinalBasis p (fun l ↦ x l / h - (n l : ℝ)) := by
  unfold multiQQuasiInterp; rfl

@[simp, grind =] theorem multiQQuasiInterp_apply {k : ℕ} (p : Fin k → ℕ) (q : ℕ)
    (f : (Fin k → ℝ) → ℝ) (h : ℝ) (x : Fin k → ℝ) :
    multiQQuasiInterp p q f h x =
      ∑' n : Fin k → ℤ,
        multiSpeleersLinear (fun l ↦ p l + q) (fun j ↦ multiQAverage q f h (fun l ↦ n l + j l)) *
          multiCardinalBasis p (fun l ↦ x l / h - (n l : ℝ)) := by
  unfold multiQQuasiInterp; rfl

theorem multiQQuasiInterp_zero {k : ℕ} (p : Fin k → ℕ) (f : (Fin k → ℝ) → ℝ)
    (h : ℝ) (x : Fin k → ℝ) :
    multiQQuasiInterp p 0 f h x = multiQuasiInterp p f h x := by
  simp [multiQQuasiInterp_apply, multiQuasiInterp_apply]

end Papers.arxiv_2112_10119
