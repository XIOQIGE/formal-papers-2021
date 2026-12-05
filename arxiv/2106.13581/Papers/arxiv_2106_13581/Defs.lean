module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhenglin Ye, Qianqiao Guo,
   "Differentiability of the $n$-Variable Function Deduced by the Differentiability of the
   $n-1$-Variable Function", arXiv:2106.13581 (v1), https://arxiv.org/abs/2106.13581. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Coordinate Partial Derivatives and Slices on Euclidean Space

This module defines coordinate partial derivatives, single-coordinate insertion/projection
operations, hyperplane slices, coordinate reindexings, and cascading prefix-fixed slices on
`EuclideanSpace ℝ (Fin n)` under standard Lean axioms.

## Main declarations

* `HasPartialDerivAt`, `partialDeriv`, `hasPartialDerivAt_def`, `partialDeriv_def`,
  `HasPartialDerivAt.hasLineDerivAt`, `HasPartialDerivAt.hasDerivAt`,
  `hasPartialDerivAt_of_hasDerivAt`, `partialDeriv_eq_of_hasDerivAt`: coordinate partial
  differentiability and coordinate partial derivatives via `LineDifferentiableAt` and
  `lineDeriv` along standard basis vectors `EuclideanSpace.single k 1`.
* `HasFDerivAt.hasPartialDerivAt`, `DifferentiableAt.hasPartialDerivAt`,
  `HasFDerivAt.partialDeriv_eq`, `DifferentiableAt.partialDeriv_eq`,
  `HasPartialDerivAt.congr_of_eventuallyEq`, `partialDeriv_congr_of_eventuallyEq`,
  `partialDeriv_const`, `HasPartialDerivAt.add`, `HasPartialDerivAt.sub`,
  `HasPartialDerivAt.const_mul`, `HasPartialDerivAt.neg`, `partialDeriv_add`,
  `partialDeriv_sub`, `partialDeriv_const_mul`, `partialDeriv_neg`: calculus rules and
  Fréchet derivative bridges for coordinate partial derivatives.
* `hasFDerivAt_fin_one_of_hasPartialDerivAt`, `differentiableAt_fin_one_iff_hasPartialDerivAt`:
  equivalence between total Fréchet differentiability and partial differentiability on
  `EuclideanSpace ℝ (Fin 1)`.
* `insertCoord`, `dropCoord`, `coordSplitCLE`, `sliceAt`, `norm_sq_insertCoord`,
  `norm_sq_eq_coord_add_dropCoord`, `abs_coord_le_norm`, `norm_dropCoord_le`,
  `hasFDerivAt_sliceAt_of_hasFDerivAt`, `differentiableAt_sliceAt_of_differentiableAt`,
  `hasPartialDerivAt_succAbove_of_hasFDerivAt_sliceAt`,
  `partialDeriv_succAbove_of_hasFDerivAt_sliceAt`: single-coordinate splitting and hyperplane
  slices on `EuclideanSpace ℝ (Fin (n + 1))`.
* `reidxCLE`, `differentiableAt_comp_reidxCLE`, `hasPartialDerivAt_comp_reidxCLE`,
  `partialDeriv_comp_reidxCLE`, `continuousAt_partialDeriv_comp_reidxCLE`: continuous linear
  reindexing along `Fin p ≃ Fin q`.
* `tailInsert`, `tailDrop`, `tailSlice`, `tailSlice_fin_one_differentiableAt`,
  `tailSlice_succ_eq_sliceAt_zero`, `tailDrop_succ_eq_dropCoord_zero`,
  `tailSlice_succ_differentiableAt_transfer`: cascading prefix-fixed slices for `k ≤ n`.

## Source correspondence

* `main.tex` (`arXiv:2106.13581v1`):
  * Coordinate partial derivatives $f'_{x_k}(a)$ and one-dimensional reduction:
    `HasPartialDerivAt`, `partialDeriv`, `differentiableAt_fin_one_iff_hasPartialDerivAt`.
  * Hyperplane restriction $(x_1, \dots, x_{i_0 - 1}, a_{i_0}, x_{i_0 + 1}, \dots, x_n)$ and
    Euclidean norm splitting $\rho_n^2 = (\Delta x_{i_0})^2 + (\rho_{n - 1}^{i_0})^2$:
    `insertCoord`, `dropCoord`, `coordSplitCLE`, `sliceAt`, `norm_sq_insertCoord`,
    `norm_sq_eq_coord_add_dropCoord`.
  * Cascading prefix-fixed slices $(a_1, \dots, a_k, x_{k + 1}, \dots, x_n)$:
    `tailInsert`, `tailDrop`, `tailSlice`, `tailSlice_fin_one_differentiableAt`,
    `tailSlice_succ_eq_sliceAt_zero`, `tailDrop_succ_eq_dropCoord_zero`,
    `tailSlice_succ_differentiableAt_transfer`.

## Formalization Notes

None.
-/

public section

open Filter
open scoped Topology

namespace Papers.arxiv_2106_13581

/-! ### 1. Coordinate Partial Derivatives -/

/-- A function `f : EuclideanSpace ℝ (Fin n) → ℝ` has a `k`-th partial derivative at `a` if it is
line-differentiable at `a` in the standard basis direction `EuclideanSpace.single k 1`. -/
def HasPartialDerivAt {n : ℕ} (k : Fin n) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (a : EuclideanSpace ℝ (Fin n)) : Prop :=
  LineDifferentiableAt ℝ f a (EuclideanSpace.single k 1)

/-- The `k`-th coordinate partial derivative of `f : EuclideanSpace ℝ (Fin n) → ℝ` at `a`, defined
as the line derivative in the standard basis direction `EuclideanSpace.single k 1` (taking the
totalized value `0` when not differentiable along that coordinate line). -/
noncomputable def partialDeriv {n : ℕ} (k : Fin n) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (a : EuclideanSpace ℝ (Fin n)) : ℝ :=
  lineDeriv ℝ f a (EuclideanSpace.single k 1)

/-- Definitional characterization of `HasPartialDerivAt`. -/
theorem hasPartialDerivAt_def {n : ℕ} (k : Fin n) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (a : EuclideanSpace ℝ (Fin n)) :
    HasPartialDerivAt k f a ↔
      LineDifferentiableAt ℝ f a (EuclideanSpace.single k 1) := by
  rw [HasPartialDerivAt]

/-- Definitional characterization of `partialDeriv`. -/
theorem partialDeriv_def {n : ℕ} (k : Fin n) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (a : EuclideanSpace ℝ (Fin n)) :
    partialDeriv k f a = lineDeriv ℝ f a (EuclideanSpace.single k 1) := by
  rw [partialDeriv]

/-- A coordinate partial derivative yields a `HasLineDerivAt` witness along the corresponding
standard basis vector. -/
theorem HasPartialDerivAt.hasLineDerivAt {n : ℕ} {k : Fin n}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {a : EuclideanSpace ℝ (Fin n)}
    (h : HasPartialDerivAt k f a) :
    HasLineDerivAt ℝ f (partialDeriv k f a) a (EuclideanSpace.single k 1) := by
  rw [hasPartialDerivAt_def] at h
  rw [partialDeriv_def]
  exact LineDifferentiableAt.hasLineDerivAt h

/-- A coordinate partial derivative yields a 1D `HasDerivAt` witness along the `k`-th coordinate
line through `a`. -/
theorem HasPartialDerivAt.hasDerivAt {n : ℕ} {k : Fin n}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {a : EuclideanSpace ℝ (Fin n)}
    (h : HasPartialDerivAt k f a) :
    HasDerivAt (fun t : ℝ ↦ f (a + t • EuclideanSpace.single k 1))
      (partialDeriv k f a) 0 :=
  h.hasLineDerivAt

/-- A 1D derivative along the `k`-th coordinate line through `a` establishes
`HasPartialDerivAt k f a`. -/
theorem hasPartialDerivAt_of_hasDerivAt {n : ℕ} {k : Fin n}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {a : EuclideanSpace ℝ (Fin n)} {d : ℝ}
    (h : HasDerivAt (fun t : ℝ ↦ f (a + t • EuclideanSpace.single k 1)) d 0) :
    HasPartialDerivAt k f a := by
  rw [hasPartialDerivAt_def]
  exact HasLineDerivAt.lineDifferentiableAt h

/-- A 1D derivative `d` along the `k`-th coordinate line through `a` equals `partialDeriv k f a`. -/
theorem partialDeriv_eq_of_hasDerivAt {n : ℕ} {k : Fin n}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {a : EuclideanSpace ℝ (Fin n)} {d : ℝ}
    (h : HasDerivAt (fun t : ℝ ↦ f (a + t • EuclideanSpace.single k 1)) d 0) :
    partialDeriv k f a = d := by
  rw [partialDeriv_def]
  exact HasLineDerivAt.lineDeriv h

/-- Fréchet differentiability at `a` implies existence of every coordinate partial derivative at
`a`. -/
theorem HasFDerivAt.hasPartialDerivAt {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {f' : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ} {a : EuclideanSpace ℝ (Fin n)}
    (hf : HasFDerivAt f f' a) (k : Fin n) :
    HasPartialDerivAt k f a := by
  rw [hasPartialDerivAt_def]
  exact (hf.hasLineDerivAt (EuclideanSpace.single k 1)).lineDifferentiableAt

/-- Differentiability at `a` implies existence of every coordinate partial derivative at `a`. -/
theorem DifferentiableAt.hasPartialDerivAt {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {a : EuclideanSpace ℝ (Fin n)} (hf : DifferentiableAt ℝ f a) (k : Fin n) :
    HasPartialDerivAt k f a :=
  HasFDerivAt.hasPartialDerivAt hf.hasFDerivAt k

/-- The `k`-th partial derivative of a function with Fréchet derivative `f'` at `a` equals
`f' (EuclideanSpace.single k 1)`. -/
theorem HasFDerivAt.partialDeriv_eq {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {f' : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ} {a : EuclideanSpace ℝ (Fin n)}
    (hf : HasFDerivAt f f' a) (k : Fin n) :
    partialDeriv k f a = f' (EuclideanSpace.single k 1) := by
  rw [partialDeriv_def]
  exact (hf.hasLineDerivAt (EuclideanSpace.single k 1)).lineDeriv

/-- The `k`-th partial derivative of a differentiable function at `a` equals
`fderiv ℝ f a (EuclideanSpace.single k 1)`. -/
theorem DifferentiableAt.partialDeriv_eq {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {a : EuclideanSpace ℝ (Fin n)} (hf : DifferentiableAt ℝ f a) (k : Fin n) :
    partialDeriv k f a = fderiv ℝ f a (EuclideanSpace.single k 1) :=
  HasFDerivAt.partialDeriv_eq hf.hasFDerivAt k

/-- `HasPartialDerivAt` is preserved under eventual equality in a neighborhood of `a`. -/
theorem HasPartialDerivAt.congr_of_eventuallyEq {n : ℕ} {k : Fin n}
    {f g : EuclideanSpace ℝ (Fin n) → ℝ} {a : EuclideanSpace ℝ (Fin n)}
    (hf : HasPartialDerivAt k f a) (hfg : g =ᶠ[𝓝 a] f) :
    HasPartialDerivAt k g a := by
  rw [hasPartialDerivAt_def] at hf ⊢
  exact LineDifferentiableAt.congr_of_eventuallyEq hf hfg

/-- `partialDeriv` is preserved under eventual equality in a neighborhood of `a`. -/
theorem partialDeriv_congr_of_eventuallyEq {n : ℕ} {k : Fin n}
    {f g : EuclideanSpace ℝ (Fin n) → ℝ} {a : EuclideanSpace ℝ (Fin n)}
    (hfg : f =ᶠ[𝓝 a] g) :
    partialDeriv k f a = partialDeriv k g a := by
  rw [partialDeriv_def, partialDeriv_def]
  exact Filter.EventuallyEq.lineDeriv_eq hfg

/-- The partial derivative of a constant function is `0`. -/
@[simp]
theorem partialDeriv_const {n : ℕ} (k : Fin n) (c : ℝ)
    (a : EuclideanSpace ℝ (Fin n)) :
    partialDeriv k (fun _ ↦ c) a = 0 :=
  partialDeriv_eq_of_hasDerivAt (hasDerivAt_const 0 c)

/-- Sum rule for `HasPartialDerivAt`. -/
theorem HasPartialDerivAt.add {n : ℕ} {k : Fin n}
    {f g : EuclideanSpace ℝ (Fin n) → ℝ} {a : EuclideanSpace ℝ (Fin n)}
    (hf : HasPartialDerivAt k f a) (hg : HasPartialDerivAt k g a) :
    HasPartialDerivAt k (fun x ↦ f x + g x) a :=
  hasPartialDerivAt_of_hasDerivAt (hf.hasDerivAt.add hg.hasDerivAt)

/-- Difference rule for `HasPartialDerivAt`. -/
theorem HasPartialDerivAt.sub {n : ℕ} {k : Fin n}
    {f g : EuclideanSpace ℝ (Fin n) → ℝ} {a : EuclideanSpace ℝ (Fin n)}
    (hf : HasPartialDerivAt k f a) (hg : HasPartialDerivAt k g a) :
    HasPartialDerivAt k (fun x ↦ f x - g x) a :=
  hasPartialDerivAt_of_hasDerivAt (hf.hasDerivAt.sub hg.hasDerivAt)

/-- Constant multiple rule for `HasPartialDerivAt`. -/
theorem HasPartialDerivAt.const_mul {n : ℕ} {k : Fin n}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {a : EuclideanSpace ℝ (Fin n)}
    (c : ℝ) (hf : HasPartialDerivAt k f a) :
    HasPartialDerivAt k (fun x ↦ c * f x) a :=
  hasPartialDerivAt_of_hasDerivAt (hf.hasDerivAt.const_mul c)

/-- Negation rule for `HasPartialDerivAt`. -/
theorem HasPartialDerivAt.neg {n : ℕ} {k : Fin n}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {a : EuclideanSpace ℝ (Fin n)}
    (hf : HasPartialDerivAt k f a) :
    HasPartialDerivAt k (fun x ↦ -f x) a :=
  hasPartialDerivAt_of_hasDerivAt hf.hasDerivAt.neg

/-- Sum rule for `partialDeriv`. -/
theorem partialDeriv_add {n : ℕ} {k : Fin n}
    {f g : EuclideanSpace ℝ (Fin n) → ℝ} {a : EuclideanSpace ℝ (Fin n)}
    (hf : HasPartialDerivAt k f a) (hg : HasPartialDerivAt k g a) :
    partialDeriv k (fun x ↦ f x + g x) a = partialDeriv k f a + partialDeriv k g a :=
  partialDeriv_eq_of_hasDerivAt (hf.hasDerivAt.add hg.hasDerivAt)

/-- Difference rule for `partialDeriv`. -/
theorem partialDeriv_sub {n : ℕ} {k : Fin n}
    {f g : EuclideanSpace ℝ (Fin n) → ℝ} {a : EuclideanSpace ℝ (Fin n)}
    (hf : HasPartialDerivAt k f a) (hg : HasPartialDerivAt k g a) :
    partialDeriv k (fun x ↦ f x - g x) a = partialDeriv k f a - partialDeriv k g a :=
  partialDeriv_eq_of_hasDerivAt (hf.hasDerivAt.sub hg.hasDerivAt)

/-- Constant multiple rule for `partialDeriv`. -/
theorem partialDeriv_const_mul {n : ℕ} (k : Fin n) (c : ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (a : EuclideanSpace ℝ (Fin n)) :
    partialDeriv k (fun x ↦ c * f x) a = c * partialDeriv k f a := by
  rw [partialDeriv_def, partialDeriv_def, lineDeriv, lineDeriv]
  exact deriv_fun_const_smul_field c (fun t : ℝ ↦ f (a + t • EuclideanSpace.single k 1))

/-- Negation rule for `partialDeriv`. -/
theorem partialDeriv_neg {n : ℕ} (k : Fin n)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (a : EuclideanSpace ℝ (Fin n)) :
    partialDeriv k (fun x ↦ -f x) a = -partialDeriv k f a := by
  rw [partialDeriv_def, partialDeriv_def, lineDeriv, lineDeriv]
  exact deriv.neg (f := fun t : ℝ ↦ f (a + t • EuclideanSpace.single k 1)) (x := 0)

/-! ### 2. One-Dimensional Equivalence on `EuclideanSpace ℝ (Fin 1)` -/

/-- On `EuclideanSpace ℝ (Fin 1)`, existence of the `0`-th partial derivative at `a` gives a
Fréchet derivative `partialDeriv 0 f a • EuclideanSpace.proj 0` at `a`. -/
theorem hasFDerivAt_fin_one_of_hasPartialDerivAt
    {f : EuclideanSpace ℝ (Fin 1) → ℝ} {a : EuclideanSpace ℝ (Fin 1)}
    (h : HasPartialDerivAt 0 f a) :
    HasFDerivAt f (partialDeriv 0 f a • EuclideanSpace.proj (𝕜 := ℝ) 0) a := by
  have h1 : HasFDerivAt
      (fun t : ℝ ↦ f (a + t • EuclideanSpace.single (0 : Fin 1) 1))
      ((ContinuousLinearMap.id ℝ ℝ).smulRight (partialDeriv 0 f a)) 0 :=
    h.hasDerivAt.hasFDerivAt
  have h2 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0 - a 0)
      (EuclideanSpace.proj (ι := Fin 1) (𝕜 := ℝ) 0) a :=
    (EuclideanSpace.proj (ι := Fin 1) (𝕜 := ℝ) 0).hasFDerivAt.sub_const (a 0)
  rw [← sub_self (a 0)] at h1
  have hcomp := HasFDerivAt.comp a h1 h2
  convert hcomp using 1
  · ext x
    congr 1
    ext i
    obtain rfl : i = 0 := Fin.eq_zero i
    simp
  · ext v
    simp [mul_comm]

/-- On `EuclideanSpace ℝ (Fin 1)`, Fréchet differentiability at `a` is equivalent to existence
of the `0`-th partial derivative at `a`. -/
theorem differentiableAt_fin_one_iff_hasPartialDerivAt
    {f : EuclideanSpace ℝ (Fin 1) → ℝ} {a : EuclideanSpace ℝ (Fin 1)} :
    DifferentiableAt ℝ f a ↔ HasPartialDerivAt 0 f a :=
  ⟨fun hf ↦ DifferentiableAt.hasPartialDerivAt hf 0,
   fun h ↦ (hasFDerivAt_fin_one_of_hasPartialDerivAt h).differentiableAt⟩

/-! ### 3. Coordinate Insertion, Dropping, and Hyperplane Slices -/

/-- Inserts scalar `t` at coordinate `i₀ : Fin (n + 1)` into `y : EuclideanSpace ℝ (Fin n)`. -/
def insertCoord {n : ℕ} (i₀ : Fin (n + 1)) (t : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin (n + 1)) :=
  WithLp.toLp 2 (Fin.insertNth i₀ t y)

/-- Drops coordinate `i₀ : Fin (n + 1)` from `x : EuclideanSpace ℝ (Fin (n + 1))`. -/
def dropCoord {n : ℕ} (i₀ : Fin (n + 1))
    (x : EuclideanSpace ℝ (Fin (n + 1))) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun j ↦ x (i₀.succAbove j))

/-- Definitional characterization of `insertCoord`. -/
theorem insertCoord_def {n : ℕ} (i₀ : Fin (n + 1)) (t : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    insertCoord i₀ t y = WithLp.toLp 2 (Fin.insertNth i₀ t y) := by
  rw [insertCoord]

/-- Definitional characterization of `dropCoord`. -/
theorem dropCoord_def {n : ℕ} (i₀ : Fin (n + 1))
    (x : EuclideanSpace ℝ (Fin (n + 1))) :
    dropCoord i₀ x = WithLp.toLp 2 (fun j ↦ x (i₀.succAbove j)) := by
  rw [dropCoord]

/-- Evaluating `insertCoord i₀ t y` at the inserted coordinate `i₀` returns `t`. -/
@[simp]
theorem insertCoord_apply_same {n : ℕ} (i₀ : Fin (n + 1)) (t : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    insertCoord i₀ t y i₀ = t := by
  rw [insertCoord]
  exact Fin.insertNth_apply_same (α := fun _ ↦ ℝ) i₀ t y.ofLp

/-- Evaluating `insertCoord i₀ t y` at `i₀.succAbove j` returns `y j`. -/
@[simp]
theorem insertCoord_apply_succAbove {n : ℕ} (i₀ : Fin (n + 1)) (t : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    insertCoord i₀ t y (i₀.succAbove j) = y j := by
  rw [insertCoord]
  exact Fin.insertNth_apply_succAbove (α := fun _ ↦ ℝ) i₀ t y.ofLp j

/-- Evaluating `dropCoord i₀ x` at `j` returns `x (i₀.succAbove j)`. -/
@[simp]
theorem dropCoord_apply {n : ℕ} (i₀ : Fin (n + 1))
    (x : EuclideanSpace ℝ (Fin (n + 1))) (j : Fin n) :
    dropCoord i₀ x j = x (i₀.succAbove j) := by
  rw [dropCoord]

/-- Dropping coordinate `i₀` after inserting `t` at `i₀` recovers `y`. -/
@[simp]
theorem dropCoord_insertCoord {n : ℕ} (i₀ : Fin (n + 1)) (t : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    dropCoord i₀ (insertCoord i₀ t y) = y := by
  ext j
  simp

/-- Reinserting `x i₀` at `i₀` into `dropCoord i₀ x` recovers `x`. -/
@[simp]
theorem insertCoord_dropCoord {n : ℕ} (i₀ : Fin (n + 1))
    (x : EuclideanSpace ℝ (Fin (n + 1))) :
    insertCoord i₀ (x i₀) (dropCoord i₀ x) = x := by
  ext i
  refine Fin.succAboveCases i₀ ?_ ?_ i <;> simp

/-- Inserting `0` at `i₀` into `0` yields `0`. -/
@[simp]
theorem insertCoord_zero {n : ℕ} (i₀ : Fin (n + 1)) :
    insertCoord i₀ 0 (0 : EuclideanSpace ℝ (Fin n)) = 0 := by
  ext i
  refine Fin.succAboveCases i₀ ?_ ?_ i <;> simp

/-- Dropping coordinate `i₀` from `0` yields `0`. -/
@[simp]
theorem dropCoord_zero {n : ℕ} (i₀ : Fin (n + 1)) :
    dropCoord i₀ (0 : EuclideanSpace ℝ (Fin (n + 1))) = 0 := by
  ext j
  simp

/-- Additivity of `insertCoord`. -/
theorem insertCoord_add {n : ℕ} (i₀ : Fin (n + 1)) (t₁ t₂ : ℝ)
    (y₁ y₂ : EuclideanSpace ℝ (Fin n)) :
    insertCoord i₀ (t₁ + t₂) (y₁ + y₂) =
      insertCoord i₀ t₁ y₁ + insertCoord i₀ t₂ y₂ := by
  ext i
  refine Fin.succAboveCases i₀ ?_ ?_ i <;> simp

/-- Subtraction compatibility of `insertCoord`. -/
theorem insertCoord_sub {n : ℕ} (i₀ : Fin (n + 1)) (t₁ t₂ : ℝ)
    (y₁ y₂ : EuclideanSpace ℝ (Fin n)) :
    insertCoord i₀ (t₁ - t₂) (y₁ - y₂) =
      insertCoord i₀ t₁ y₁ - insertCoord i₀ t₂ y₂ := by
  ext i
  refine Fin.succAboveCases i₀ ?_ ?_ i <;> simp

/-- Scalar multiplication compatibility of `insertCoord`. -/
theorem insertCoord_smul {n : ℕ} (i₀ : Fin (n + 1)) (c t : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    insertCoord i₀ (c * t) (c • y) = c • insertCoord i₀ t y := by
  ext i
  refine Fin.succAboveCases i₀ ?_ ?_ i <;> simp

/-- Additivity of `dropCoord`. -/
theorem dropCoord_add {n : ℕ} (i₀ : Fin (n + 1))
    (x₁ x₂ : EuclideanSpace ℝ (Fin (n + 1))) :
    dropCoord i₀ (x₁ + x₂) = dropCoord i₀ x₁ + dropCoord i₀ x₂ := by
  ext j
  simp

/-- Subtraction compatibility of `dropCoord`. -/
theorem dropCoord_sub {n : ℕ} (i₀ : Fin (n + 1))
    (x₁ x₂ : EuclideanSpace ℝ (Fin (n + 1))) :
    dropCoord i₀ (x₁ - x₂) = dropCoord i₀ x₁ - dropCoord i₀ x₂ := by
  ext j
  simp

/-- Scalar multiplication compatibility of `dropCoord`. -/
theorem dropCoord_smul {n : ℕ} (i₀ : Fin (n + 1)) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin (n + 1))) :
    dropCoord i₀ (c • x) = c • dropCoord i₀ x := by
  ext j
  simp

/-- Perturbing the inserted coordinate `t` by `s` adds `s • EuclideanSpace.single i₀ 1`. -/
theorem insertCoord_add_single {n : ℕ} (i₀ : Fin (n + 1)) (t s : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    insertCoord i₀ (t + s) y =
      insertCoord i₀ t y + s • EuclideanSpace.single i₀ 1 := by
  ext i
  refine Fin.succAboveCases i₀ ?_ ?_ i
  · simp
  · intro j
    simp [Fin.succAbove_ne i₀ j]

/-- Inserting `0` at `i₀` into a scaled basis vector `s • EuclideanSpace.single j 1` yields
`s • EuclideanSpace.single (i₀.succAbove j) 1`. -/
theorem insertCoord_single_succAbove {n : ℕ} (i₀ : Fin (n + 1)) (s : ℝ) (j : Fin n) :
    insertCoord i₀ 0 (s • EuclideanSpace.single j 1) =
      s • EuclideanSpace.single (i₀.succAbove j) 1 := by
  ext i
  refine Fin.succAboveCases i₀ ?_ ?_ i
  · simp [(Fin.succAbove_ne i₀ j).symm]
  · intro k
    have hinj : i₀.succAbove k = i₀.succAbove j ↔ k = j :=
      (Fin.succAbove_right_injective (p := i₀)).eq_iff
    simp [PiLp.single_apply, hinj]

/-- Euclidean squared norm splitting for `insertCoord`:
`‖insertCoord i₀ t y‖ ^ 2 = t ^ 2 + ‖y‖ ^ 2`. -/
theorem norm_sq_insertCoord {n : ℕ} (i₀ : Fin (n + 1)) (t : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    ‖insertCoord i₀ t y‖ ^ 2 = t ^ 2 + ‖y‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succAbove _ i₀]
  simp [EuclideanSpace.real_norm_sq_eq]

/-- Euclidean squared norm splitting for `dropCoord`:
`‖x‖ ^ 2 = (x i₀) ^ 2 + ‖dropCoord i₀ x‖ ^ 2`. -/
theorem norm_sq_eq_coord_add_dropCoord {n : ℕ} (i₀ : Fin (n + 1))
    (x : EuclideanSpace ℝ (Fin (n + 1))) :
    ‖x‖ ^ 2 = (x i₀) ^ 2 + ‖dropCoord i₀ x‖ ^ 2 := by
  conv_lhs => rw [← insertCoord_dropCoord i₀ x]
  exact norm_sq_insertCoord i₀ (x i₀) (dropCoord i₀ x)

/-- Each coordinate's absolute value is bounded above by the Euclidean norm. -/
theorem abs_coord_le_norm {n : ℕ} (i₀ : Fin (n + 1))
    (x : EuclideanSpace ℝ (Fin (n + 1))) :
    |x i₀| ≤ ‖x‖ := by
  refine abs_le.2 (abs_le_of_sq_le_sq' ?_ (norm_nonneg x))
  linarith [norm_sq_eq_coord_add_dropCoord i₀ x, sq_nonneg ‖dropCoord i₀ x‖]

/-- Dropping coordinate `i₀` does not increase the Euclidean norm. -/
theorem norm_dropCoord_le {n : ℕ} (i₀ : Fin (n + 1))
    (x : EuclideanSpace ℝ (Fin (n + 1))) :
    ‖dropCoord i₀ x‖ ≤ ‖x‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg x)]
  linarith [norm_sq_eq_coord_add_dropCoord i₀ x, sq_nonneg (x i₀)]

private def coordSplitLE {n : ℕ} (i₀ : Fin (n + 1)) :
    (ℝ × EuclideanSpace ℝ (Fin n)) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1)) where
  toFun p := insertCoord i₀ p.1 p.2
  invFun x := (x i₀, dropCoord i₀ x)
  left_inv p := by ext <;> simp
  right_inv x := insertCoord_dropCoord i₀ x
  map_add' p q := insertCoord_add i₀ p.1 q.1 p.2 q.2
  map_smul' c p := insertCoord_smul i₀ c p.1 p.2

/-- Continuous linear equivalence splitting `EuclideanSpace ℝ (Fin (n + 1))` along coordinate `i₀`
into `ℝ × EuclideanSpace ℝ (Fin n)`. -/
noncomputable def coordSplitCLE {n : ℕ} (i₀ : Fin (n + 1)) :
    (ℝ × EuclideanSpace ℝ (Fin n)) ≃L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) where
  toLinearEquiv := coordSplitLE i₀
  continuous_toFun := by
    refine AddMonoidHomClass.continuous_of_bound (coordSplitLE i₀) (√2) fun p ↦ ?_
    rw [← sq_le_sq₀ (norm_nonneg _) (by positivity)]
    change ‖insertCoord i₀ p.1 p.2‖ ^ 2 ≤ (√2 * ‖p‖) ^ 2
    rw [norm_sq_insertCoord, mul_pow, Real.sq_sqrt zero_le_two]
    have h1 : p.1 ^ 2 ≤ ‖p‖ ^ 2 := by
      rw [sq_le_sq, abs_of_nonneg (norm_nonneg p)]
      exact le_max_left _ _
    have h2 : ‖p.2‖ ^ 2 ≤ ‖p‖ ^ 2 := by
      rw [sq_le_sq₀ (norm_nonneg p.2) (norm_nonneg p)]
      exact le_max_right _ _
    linarith
  continuous_invFun := by
    refine AddMonoidHomClass.continuous_of_bound (coordSplitLE i₀).symm 1 fun x ↦ ?_
    rw [one_mul]
    exact max_le (abs_coord_le_norm i₀ x) (norm_dropCoord_le i₀ x)

/-- Forward evaluation of `coordSplitCLE`. -/
@[simp]
theorem coordSplitCLE_apply {n : ℕ} (i₀ : Fin (n + 1))
    (p : ℝ × EuclideanSpace ℝ (Fin n)) :
    coordSplitCLE i₀ p = insertCoord i₀ p.1 p.2 := by
  rw [coordSplitCLE]
  rfl

/-- Inverse evaluation of `coordSplitCLE`. -/
@[simp]
theorem coordSplitCLE_symm_apply {n : ℕ} (i₀ : Fin (n + 1))
    (x : EuclideanSpace ℝ (Fin (n + 1))) :
    (coordSplitCLE i₀).symm x = (x i₀, dropCoord i₀ x) := by
  rw [coordSplitCLE]
  rfl

/-- The `n`-variable hyperplane slice of `f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ` obtained by
fixing coordinate `i₀` to `a i₀`. -/
def sliceAt {n : ℕ} (i₀ : Fin (n + 1)) (f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (a : EuclideanSpace ℝ (Fin (n + 1))) : EuclideanSpace ℝ (Fin n) → ℝ :=
  fun y ↦ f (insertCoord i₀ (a i₀) y)

/-- Definitional characterization of `sliceAt`. -/
theorem sliceAt_def {n : ℕ} (i₀ : Fin (n + 1))
    (f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (a : EuclideanSpace ℝ (Fin (n + 1))) :
    sliceAt i₀ f a = fun y ↦ f (insertCoord i₀ (a i₀) y) := by
  ext y
  rw [sliceAt]

/-- Evaluation of `sliceAt`. -/
@[simp]
theorem sliceAt_apply {n : ℕ} (i₀ : Fin (n + 1))
    (f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (a : EuclideanSpace ℝ (Fin (n + 1))) (y : EuclideanSpace ℝ (Fin n)) :
    sliceAt i₀ f a y = f (insertCoord i₀ (a i₀) y) := by
  rw [sliceAt]

/-- Evaluating `sliceAt i₀ f a` at `dropCoord i₀ a` recovers `f a`. -/
theorem sliceAt_at_dropCoord {n : ℕ} (i₀ : Fin (n + 1))
    (f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (a : EuclideanSpace ℝ (Fin (n + 1))) :
    sliceAt i₀ f a (dropCoord i₀ a) = f a := by
  simp

/-- If `f` has Fréchet derivative `f'` at `a`, then `sliceAt i₀ f a` has Fréchet derivative
`f'.comp ((coordSplitCLE i₀).comp inr)` at `dropCoord i₀ a`. -/
theorem hasFDerivAt_sliceAt_of_hasFDerivAt {n : ℕ} (i₀ : Fin (n + 1))
    {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    {f' : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ}
    {a : EuclideanSpace ℝ (Fin (n + 1))} (hf : HasFDerivAt f f' a) :
    HasFDerivAt (sliceAt i₀ f a)
      (f'.comp ((coordSplitCLE i₀ : (ℝ × EuclideanSpace ℝ (Fin n)) →L[ℝ]
        EuclideanSpace ℝ (Fin (n + 1))).comp
        (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin n)))))
      (dropCoord i₀ a) := by
  have hCLM : (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).prod
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) =
      ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin n)) := by
    ext <;> simp
  have hpair : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ (a i₀, y))
      (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin n))) (dropCoord i₀ a) := by
    rw [← hCLM]
    exact (hasFDerivAt_const (a i₀) (dropCoord i₀ a)).prodMk
      (hasFDerivAt_id (dropCoord i₀ a))
  have hins : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ insertCoord i₀ (a i₀) y)
      ((coordSplitCLE i₀ : (ℝ × EuclideanSpace ℝ (Fin n)) →L[ℝ]
        EuclideanSpace ℝ (Fin (n + 1))).comp
        (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin n))))
      (dropCoord i₀ a) := by
    simpa [Function.comp_def] using
      HasFDerivAt.comp (dropCoord i₀ a) (coordSplitCLE i₀).hasFDerivAt hpair
  have hf' : HasFDerivAt f f' (insertCoord i₀ (a i₀) (dropCoord i₀ a)) := by
    rw [insertCoord_dropCoord]
    exact hf
  have hcomp := HasFDerivAt.comp (dropCoord i₀ a) hf' hins
  rw [sliceAt_def]
  exact hcomp

/-- If `f` is differentiable at `a`, then `sliceAt i₀ f a` is differentiable at `dropCoord i₀ a`.
-/
theorem differentiableAt_sliceAt_of_differentiableAt {n : ℕ} (i₀ : Fin (n + 1))
    {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    {a : EuclideanSpace ℝ (Fin (n + 1))} (hf : DifferentiableAt ℝ f a) :
    DifferentiableAt ℝ (sliceAt i₀ f a) (dropCoord i₀ a) :=
  (hasFDerivAt_sliceAt_of_hasFDerivAt i₀ hf.hasFDerivAt).differentiableAt

private theorem sliceAt_add_single {n : ℕ} (i₀ : Fin (n + 1))
    (f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (a : EuclideanSpace ℝ (Fin (n + 1))) (j : Fin n) (t : ℝ) :
    sliceAt i₀ f a (dropCoord i₀ a + t • EuclideanSpace.single j 1) =
      f (a + t • EuclideanSpace.single (i₀.succAbove j) 1) := by
  rw [sliceAt_apply, ← add_zero (a i₀), insertCoord_add, insertCoord_dropCoord,
    insertCoord_single_succAbove]

/-- Differentiability of the slice `sliceAt i₀ f a` at `dropCoord i₀ a` implies existence of the
`(i₀.succAbove j)`-th partial derivative of `f` at `a`. -/
theorem hasPartialDerivAt_succAbove_of_hasFDerivAt_sliceAt {n : ℕ} (i₀ : Fin (n + 1))
    {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    {g' : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    {a : EuclideanSpace ℝ (Fin (n + 1))}
    (hg : HasFDerivAt (sliceAt i₀ f a) g' (dropCoord i₀ a)) (j : Fin n) :
    HasPartialDerivAt (i₀.succAbove j) f a := by
  have hd := (HasFDerivAt.hasPartialDerivAt hg j).hasDerivAt
  simp_rw [sliceAt_add_single] at hd
  exact hasPartialDerivAt_of_hasDerivAt hd

/-- The `(i₀.succAbove j)`-th partial derivative of `f` at `a` equals
`g' (EuclideanSpace.single j 1)` whenever `sliceAt i₀ f a` has Fréchet derivative `g'` at
`dropCoord i₀ a`. -/
theorem partialDeriv_succAbove_of_hasFDerivAt_sliceAt {n : ℕ} (i₀ : Fin (n + 1))
    {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    {g' : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    {a : EuclideanSpace ℝ (Fin (n + 1))}
    (hg : HasFDerivAt (sliceAt i₀ f a) g' (dropCoord i₀ a)) (j : Fin n) :
    partialDeriv (i₀.succAbove j) f a = g' (EuclideanSpace.single j 1) := by
  have hd := (HasFDerivAt.hasPartialDerivAt hg j).hasDerivAt
  simp_rw [sliceAt_add_single] at hd
  rw [partialDeriv_eq_of_hasDerivAt hd, HasFDerivAt.partialDeriv_eq hg j]

/-! ### 4. Coordinate Reindexing -/

/-- Continuous linear equivalence on `EuclideanSpace ℝ` induced by an equivalence `Fin p ≃ Fin q`.
-/
noncomputable def reidxCLE {p q : ℕ} (e : Fin p ≃ Fin q) :
    EuclideanSpace ℝ (Fin p) ≃L[ℝ] EuclideanSpace ℝ (Fin q) :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e).toContinuousLinearEquiv

/-- Forward coordinate evaluation of `reidxCLE`. -/
@[simp]
theorem reidxCLE_apply {p q : ℕ} (e : Fin p ≃ Fin q)
    (x : EuclideanSpace ℝ (Fin p)) (i : Fin q) :
    reidxCLE e x i = x (e.symm i) := by
  rw [reidxCLE]
  rfl

/-- Inverse coordinate evaluation of `reidxCLE`. -/
@[simp]
theorem reidxCLE_symm_apply {p q : ℕ} (e : Fin p ≃ Fin q)
    (y : EuclideanSpace ℝ (Fin q)) (j : Fin p) :
    (reidxCLE e).symm y j = y (e j) := by
  rw [reidxCLE]
  simp

/-- `reidxCLE e` maps `EuclideanSpace.single i c` to `EuclideanSpace.single (e i) c`. -/
theorem reidxCLE_single {p q : ℕ} (e : Fin p ≃ Fin q) (i : Fin p) (c : ℝ) :
    reidxCLE e (EuclideanSpace.single i c) = EuclideanSpace.single (e i) c := by
  rw [reidxCLE]
  exact EuclideanSpace.piLpCongrLeft_single e i c

/-- Differentiability is invariant under composition with `reidxCLE`. -/
theorem differentiableAt_comp_reidxCLE {p q : ℕ} (e : Fin p ≃ Fin q)
    (f : EuclideanSpace ℝ (Fin q) → ℝ) (y : EuclideanSpace ℝ (Fin p)) :
    DifferentiableAt ℝ (f ∘ reidxCLE e) y ↔ DifferentiableAt ℝ f (reidxCLE e y) :=
  (reidxCLE e).comp_right_differentiableAt_iff

/-- Existence of coordinate partial derivatives is transported by `reidxCLE`. -/
theorem hasPartialDerivAt_comp_reidxCLE {p q : ℕ} (e : Fin p ≃ Fin q) (i : Fin p)
    (f : EuclideanSpace ℝ (Fin q) → ℝ) (y : EuclideanSpace ℝ (Fin p)) :
    HasPartialDerivAt i (f ∘ reidxCLE e) y ↔
      HasPartialDerivAt (e i) f (reidxCLE e y) := by
  simp only [hasPartialDerivAt_def, LineDifferentiableAt, Function.comp_apply, map_add,
    map_smul, reidxCLE_single]

/-- Values of coordinate partial derivatives are transported by `reidxCLE`. -/
theorem partialDeriv_comp_reidxCLE {p q : ℕ} (e : Fin p ≃ Fin q) (i : Fin p)
    (f : EuclideanSpace ℝ (Fin q) → ℝ) (y : EuclideanSpace ℝ (Fin p)) :
    partialDeriv i (f ∘ reidxCLE e) y =
      partialDeriv (e i) f (reidxCLE e y) := by
  simp only [partialDeriv_def, lineDeriv, Function.comp_apply, map_add, map_smul,
    reidxCLE_single]

/-- Continuity of coordinate partial derivatives is invariant under composition with `reidxCLE`. -/
theorem continuousAt_partialDeriv_comp_reidxCLE {p q : ℕ} (e : Fin p ≃ Fin q) (i : Fin p)
    (f : EuclideanSpace ℝ (Fin q) → ℝ) (y : EuclideanSpace ℝ (Fin p)) :
    ContinuousAt (partialDeriv i (f ∘ reidxCLE e)) y ↔
      ContinuousAt (partialDeriv (e i) f) (reidxCLE e y) := by
  have hfun : partialDeriv i (f ∘ reidxCLE e) =
      fun z ↦ partialDeriv (e i) f (reidxCLE e z) :=
    funext fun z ↦ partialDeriv_comp_reidxCLE e i f z
  rw [hfun]
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp (reidxCLE e).continuousAt⟩
  have h' := h.comp_of_eq ((reidxCLE e).symm.continuousAt (x := reidxCLE e y))
    ((reidxCLE e).symm_apply_apply y)
  have heq : (fun z ↦ partialDeriv (e i) f (reidxCLE e z)) ∘ (reidxCLE e).symm =
      partialDeriv (e i) f := by
    ext x
    simp
  rwa [heq] at h'

/-! ### 5. Cascading Prefix-Fixed Slices -/

/-- Prepends the first `k` coordinates of `a : EuclideanSpace ℝ (Fin n)` to
`y : EuclideanSpace ℝ (Fin (n - k))`. -/
def tailInsert {n k : ℕ} (hk : k ≤ n) (a : EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin (n - k))) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i : Fin n ↦
    if h : i.1 < k then a i else y ⟨i.1 - k, by omega⟩)

/-- Extracts the trailing `n - k` coordinates of `x : EuclideanSpace ℝ (Fin n)`. -/
def tailDrop {n k : ℕ} (hk : k ≤ n) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin (n - k)) :=
  WithLp.toLp 2 (fun j : Fin (n - k) ↦ x ⟨k + j.1, by omega⟩)

/-- Restricts `f : EuclideanSpace ℝ (Fin n) → ℝ` to the `(n - k)`-variable slice where the first
`k` coordinates are fixed to those of `a`. -/
def tailSlice {n k : ℕ} (hk : k ≤ n) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (a : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin (n - k)) → ℝ :=
  fun y ↦ f (tailInsert hk a y)

/-- Definitional characterization of `tailInsert`. -/
theorem tailInsert_def {n k : ℕ} (hk : k ≤ n) (a : EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin (n - k))) :
    tailInsert hk a y = WithLp.toLp 2 (fun i : Fin n ↦
      if h : i.1 < k then a i else y ⟨i.1 - k, by omega⟩) := by
  rw [tailInsert]

/-- Definitional characterization of `tailDrop`. -/
theorem tailDrop_def {n k : ℕ} (hk : k ≤ n) (x : EuclideanSpace ℝ (Fin n)) :
    tailDrop hk x =
      WithLp.toLp 2 (fun j : Fin (n - k) ↦ x ⟨k + j.1, by omega⟩) := by
  rw [tailDrop]

/-- Definitional characterization of `tailSlice`. -/
theorem tailSlice_def {n k : ℕ} (hk : k ≤ n)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (a : EuclideanSpace ℝ (Fin n)) :
    tailSlice hk f a = fun y ↦ f (tailInsert hk a y) := by
  ext y
  rw [tailSlice]

/-- Evaluation of `tailSlice`. -/
@[simp]
theorem tailSlice_apply {n k : ℕ} (hk : k ≤ n)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (a : EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin (n - k))) :
    tailSlice hk f a y = f (tailInsert hk a y) := by
  rw [tailSlice]

/-- On prefix coordinates `i.1 < k`, `tailInsert hk a y i` returns `a i`. -/
theorem tailInsert_apply_lt {n k : ℕ} (hk : k ≤ n) (a : EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin (n - k))) {i : Fin n} (hi : i.1 < k) :
    tailInsert hk a y i = a i := by
  rw [tailInsert]
  dsimp only
  split_ifs
  rfl

/-- On suffix coordinates `k ≤ i.1`, `tailInsert hk a y i` returns `y ⟨i.1 - k, _⟩`. -/
theorem tailInsert_apply_ge {n k : ℕ} (hk : k ≤ n) (a : EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin (n - k))) {i : Fin n} (hi : k ≤ i.1) :
    tailInsert hk a y i = y ⟨i.1 - k, by omega⟩ := by
  rw [tailInsert]
  dsimp only
  split_ifs with h
  · omega
  · rfl

/-- Evaluation of `tailDrop`. -/
@[simp]
theorem tailDrop_apply {n k : ℕ} (hk : k ≤ n) (x : EuclideanSpace ℝ (Fin n))
    (j : Fin (n - k)) :
    tailDrop hk x j = x ⟨k + j.1, by omega⟩ := by
  rw [tailDrop]

/-- Dropping the prefix after `tailInsert` recovers `y`. -/
@[simp]
theorem tailDrop_tailInsert {n k : ℕ} (hk : k ≤ n) (a : EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin (n - k))) :
    tailDrop hk (tailInsert hk a y) = y := by
  ext j
  have hj := j.isLt
  rw [tailDrop_apply, tailInsert_apply_ge hk a y (by dsimp; omega)]
  have hidx : (⟨k + j.1 - k, by omega⟩ : Fin (n - k)) = j := Fin.ext (by dsimp; omega)
  rw [hidx]

/-- Reinserting the prefix of `a` into `tailDrop hk a` recovers `a`. -/
@[simp]
theorem tailInsert_tailDrop {n k : ℕ} (hk : k ≤ n) (a : EuclideanSpace ℝ (Fin n)) :
    tailInsert hk a (tailDrop hk a) = a := by
  ext i
  have hi_lt := i.isLt
  by_cases hi : i.1 < k
  · exact tailInsert_apply_lt hk a _ hi
  · have hik : k ≤ i.1 := Nat.not_lt.mp hi
    rw [tailInsert_apply_ge hk a _ hik, tailDrop_apply]
    have hidx : (⟨k + (i.1 - k), by omega⟩ : Fin n) = i := Fin.ext (by dsimp; omega)
    rw [hidx]

/-- Evaluating `tailSlice hk f a` at `tailDrop hk a` recovers `f a`. -/
theorem tailSlice_at_tailDrop {n k : ℕ} (hk : k ≤ n)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (a : EuclideanSpace ℝ (Fin n)) :
    tailSlice hk f a (tailDrop hk a) = f a := by
  simp

/-- For `k = 0`, `tailInsert` is the identity on the second vector argument. -/
@[simp]
theorem tailInsert_zero {n : ℕ} (a y : EuclideanSpace ℝ (Fin n)) :
    tailInsert (Nat.zero_le n) a y = y := by
  ext i
  exact tailInsert_apply_ge (Nat.zero_le n) a y (Nat.zero_le i.1)

/-- For `k = 0`, `tailDrop` is the identity. -/
@[simp]
theorem tailDrop_zero {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    tailDrop (Nat.zero_le n) x = x := by
  ext j
  simp

/-- For `k = 0`, `tailSlice` recovers `f`. -/
@[simp]
theorem tailSlice_zero {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (a : EuclideanSpace ℝ (Fin n)) :
    tailSlice (Nat.zero_le n) f a = f := by
  ext y
  simp

private theorem tailInsert_add_single {n k : ℕ} (hk : k ≤ n)
    (a : EuclideanSpace ℝ (Fin n)) (j : Fin (n - k))
    (y : EuclideanSpace ℝ (Fin (n - k))) (t : ℝ) :
    tailInsert hk a (y + t • EuclideanSpace.single j 1) =
      tailInsert hk a y + t • EuclideanSpace.single ⟨k + j.1, by omega⟩ 1 := by
  ext i
  have hi_lt := i.isLt
  have hj_lt := j.isLt
  by_cases hi : i.1 < k
  · rw [tailInsert_apply_lt hk a _ hi]
    have hne : i ≠ ⟨k + j.1, by omega⟩ := by
      intro h
      have : i.1 = k + j.1 := congrArg Fin.val h
      omega
    simp [tailInsert_apply_lt hk a y hi, hne]
  · have hik : k ≤ i.1 := Nat.not_lt.mp hi
    rw [tailInsert_apply_ge hk a _ hik]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      tailInsert_apply_ge hk a y hik, PiLp.single_apply, Fin.ext_iff]
    congr 2
    by_cases h : i.1 - k = j.1 <;> simp [h] <;> omega

/-- Partial differentiability of `tailSlice hk f a` at `y` is equivalent to partial
differentiability of `f` at `tailInsert hk a y` in coordinate `⟨k + j.1, _⟩`. -/
theorem hasPartialDerivAt_tailSlice {n k : ℕ} (hk : k ≤ n)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (a : EuclideanSpace ℝ (Fin n))
    (j : Fin (n - k)) (y : EuclideanSpace ℝ (Fin (n - k))) :
    HasPartialDerivAt j (tailSlice hk f a) y ↔
      HasPartialDerivAt ⟨k + j.1, by omega⟩ f (tailInsert hk a y) := by
  simp only [hasPartialDerivAt_def, LineDifferentiableAt, tailSlice_apply,
    tailInsert_add_single]

/-- The `j`-th partial derivative of `tailSlice hk f a` at `y` equals the `⟨k + j.1, _⟩`-th
partial derivative of `f` at `tailInsert hk a y`. -/
theorem partialDeriv_tailSlice {n k : ℕ} (hk : k ≤ n)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (a : EuclideanSpace ℝ (Fin n))
    (j : Fin (n - k)) (y : EuclideanSpace ℝ (Fin (n - k))) :
    partialDeriv j (tailSlice hk f a) y =
      partialDeriv ⟨k + j.1, by omega⟩ f (tailInsert hk a y) := by
  simp only [partialDeriv_def, lineDeriv, tailSlice_apply, tailInsert_add_single]

/-- When `n - k = 1`, existence of the last coordinate partial derivative of `f` at `a` implies
that the 1-variable slice `tailSlice hk f a` is differentiable at `tailDrop hk a`. -/
theorem tailSlice_fin_one_differentiableAt {n k : ℕ} (hk : k ≤ n) (hnk : n - k = 1)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {a : EuclideanSpace ℝ (Fin n)}
    (hf : HasPartialDerivAt ⟨n - 1, by omega⟩ f a) :
    DifferentiableAt ℝ (tailSlice hk f a) (tailDrop hk a) := by
  let e : Fin 1 ≃ Fin (n - k) := finCongr hnk.symm
  let g : EuclideanSpace ℝ (Fin 1) → ℝ := (tailSlice hk f a) ∘ reidxCLE e
  let b : EuclideanSpace ℝ (Fin 1) := (reidxCLE e).symm (tailDrop hk a)
  have hcurve : ∀ t : ℝ,
      g (b + t • EuclideanSpace.single (0 : Fin 1) 1) =
        f (a + t • EuclideanSpace.single ⟨n - 1, by omega⟩ 1) := by
    intro t
    simp only [g, b, Function.comp_apply, map_add, map_smul,
      ContinuousLinearEquiv.apply_symm_apply, reidxCLE_single, tailSlice_apply]
    congr 1
    ext i
    have hi_lt := i.isLt
    by_cases hi : i.1 < k
    · rw [tailInsert_apply_lt hk a _ hi]
      have hne : i ≠ ⟨n - 1, by omega⟩ := by
        intro h
        have : i.1 = n - 1 := congrArg Fin.val h
        omega
      simp [hne]
    · have hik : k ≤ i.1 := Nat.not_lt.mp hi
      rw [tailInsert_apply_ge hk a _ hik]
      have hi_eq : i = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      have hj_eq : (⟨i.1 - k, by omega⟩ : Fin (n - k)) = e 0 :=
        Fin.ext (by dsimp; simp [e]; omega)
      rw [hj_eq]
      conv_rhs => rw [hi_eq]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, tailDrop_apply,
        PiLp.single_apply, ↓reduceIte, mul_one]
      have hidx : (⟨k + (e 0).1, by simp [e]; omega⟩ : Fin n) =
          ⟨n - 1, by omega⟩ :=
        Fin.ext (by dsimp; simp [e]; omega)
      rw [hidx]
  have hg0 : HasPartialDerivAt 0 g b :=
    hasPartialDerivAt_of_hasDerivAt (by simpa only [hcurve] using hf.hasDerivAt)
  have hdiff : DifferentiableAt ℝ g b :=
    differentiableAt_fin_one_iff_hasPartialDerivAt.2 hg0
  simpa [g, b] using (differentiableAt_comp_reidxCLE e (tailSlice hk f a) b).1 hdiff

/-- Expresses `tailDrop hk1 x` for `k + 1 ≤ n` as `dropCoord 0` of the reindexed `tailDrop` at
`k`. -/
theorem tailDrop_succ_eq_dropCoord_zero {n k : ℕ} (hk1 : k + 1 ≤ n)
    (x : EuclideanSpace ℝ (Fin n)) :
    tailDrop hk1 x =
      dropCoord 0
        ((reidxCLE (finCongr (by omega : (n - (k + 1)) + 1 = n - k))).symm
          (tailDrop (Nat.le_of_succ_le hk1) x)) := by
  ext j
  simp [add_assoc, add_comm 1]

/-- Expresses `tailSlice hk1 f a` for `k + 1 ≤ n` as `sliceAt 0` of the reindexed `tailSlice` at
`k`. -/
theorem tailSlice_succ_eq_sliceAt_zero {n k : ℕ} (hk1 : k + 1 ≤ n)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (a : EuclideanSpace ℝ (Fin n)) :
    tailSlice hk1 f a =
      sliceAt 0
        ((tailSlice (Nat.le_of_succ_le hk1) f a) ∘
          reidxCLE (finCongr (by omega : (n - (k + 1)) + 1 = n - k)))
        ((reidxCLE (finCongr (by omega : (n - (k + 1)) + 1 = n - k))).symm
          (tailDrop (Nat.le_of_succ_le hk1) a)) := by
  ext y
  let hk : k ≤ n := Nat.le_of_succ_le hk1
  let e : Fin ((n - (k + 1)) + 1) ≃ Fin (n - k) :=
    finCongr (by omega : (n - (k + 1)) + 1 = n - k)
  simp only [tailSlice_apply, sliceAt_apply, Function.comp_apply]
  congr 1
  ext i
  have hi_lt := i.isLt
  by_cases hi1 : i.1 < k + 1
  · rw [tailInsert_apply_lt hk1 a y hi1]
    by_cases hi0 : i.1 < k
    · exact (tailInsert_apply_lt hk a _ hi0).symm
    · have hik : k ≤ i.1 := Nat.not_lt.mp hi0
      rw [tailInsert_apply_ge hk a _ hik, reidxCLE_apply]
      have hidx : e.symm ⟨i.1 - k, by omega⟩ = 0 := Fin.ext (by dsimp; simp [e]; omega)
      rw [hidx, insertCoord_apply_same, reidxCLE_symm_apply, tailDrop_apply]
      have hi_eq : i = ⟨k + (e 0).1, by omega⟩ := Fin.ext (by dsimp; simp [e]; omega)
      rw [hi_eq]
  · have hik1 : k + 1 ≤ i.1 := Nat.not_lt.mp hi1
    have hik : k ≤ i.1 := Nat.le_of_succ_le hik1
    rw [tailInsert_apply_ge hk1 a y hik1, tailInsert_apply_ge hk a _ hik, reidxCLE_apply]
    let j : Fin (n - (k + 1)) := ⟨i.1 - (k + 1), by omega⟩
    have hidx : e.symm ⟨i.1 - k, by omega⟩ = (0 : Fin ((n - (k + 1)) + 1)).succAbove j := by
      ext
      simp [e, j]
      omega
    rw [hidx, insertCoord_apply_succAbove]

/-- Transfers differentiability of `tailSlice hk1 f a` at `tailDrop hk1 a` to differentiability of
`sliceAt 0` of the reindexed `tailSlice` at `k`. -/
theorem tailSlice_succ_differentiableAt_transfer {n k : ℕ} (hk1 : k + 1 ≤ n)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (a : EuclideanSpace ℝ (Fin n)) :
    DifferentiableAt ℝ (tailSlice hk1 f a) (tailDrop hk1 a) ↔
      DifferentiableAt ℝ
        (sliceAt 0
          ((tailSlice (Nat.le_of_succ_le hk1) f a) ∘
            reidxCLE (finCongr (by omega : (n - (k + 1)) + 1 = n - k)))
          ((reidxCLE (finCongr (by omega : (n - (k + 1)) + 1 = n - k))).symm
            (tailDrop (Nat.le_of_succ_le hk1) a)))
        (dropCoord 0
          ((reidxCLE (finCongr (by omega : (n - (k + 1)) + 1 = n - k))).symm
            (tailDrop (Nat.le_of_succ_le hk1) a))) := by
  rw [tailSlice_succ_eq_sliceAt_zero hk1 f a, tailDrop_succ_eq_dropCoord_zero hk1 a]

end Papers.arxiv_2106_13581

end
