module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: E. G. Birgin, J. M. Martínez, "Accelerated
   derivative-free nonlinear least-squares applied to the estimation of Manning coefficients",
   arXiv:2104.02823, https://arxiv.org/abs/2104.02823, DOI:
   https://doi.org/10.1007/s10589-021-00344-w. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.BoundedVariation.Polygonal.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Nonlinear Least-Squares Objective and Dimension-Reduction Models

This module formalizes the nonlinear least-squares objective and the two dimension-reduction
transformations introduced in Section 3 of E. G. Birgin and J. M. Martínez, *Accelerated
derivative-free nonlinear least-squares applied to the estimation of Manning coefficients*
(`arXiv:2104.02823v1`):

1. **Nonlinear least-squares objective**: For a residual map
   `F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)`, the objective
   `f(x) = (1 / 2) ‖F(x)‖₂²`, its nonnegativity and zero locus, smoothness and differentiability
   inheritance, Fréchet derivative, and Riesz gradient `(Df(x))* F(x)`.
2. **Affine-subspace reduction** (Subsection 3.1): The affine embedding
   `𝒯_k(d) = x^k + M_k d` bundled as `EuclideanSpace ℝ (Fin nRed) →ᵃ[ℝ] EuclideanSpace ℝ (Fin n)`,
   the reduced objective `d ↦ ‖F(𝒯_k(d))‖₂²`, range identification as the affine subspace
   `x^k + range(M_k)` of direction dimension at most `min n nRed`, and descent equivalence relative
   to the initial guess `d = 0`.
3. **Linear-interpolation spline reduction** (Subsection 3.2): Variable-node piecewise-linear
   interpolation on `[0, 1]` with boundary nodes `p_0 = 0`, `p_{κ+1} = 1`, interior nodes
   `p_1, …, p_κ ∈ [0, 1]`, deduplication and strict sorting into `IntervalSubdivision 0 1`,
   averaging of nodal values `v_r` across coincident nodes, invariance under simultaneous
   permutations of `(v_1, …, v_κ)` and `(p_1, …, p_κ)`, sampling along the uniform grid
   `i / (n - 1)` to form `𝒮_k(v, p) = x^k + d(v, p)` and `‖F(𝒮_k(v, p))‖₂²`, and concrete `κ = 2`,
   `n = 6` benchmarks for both distinct and repeated interior nodes.

## Main declarations

- `Papers.arxiv_2104_02823.nonlinearLeastSquaresObj`: half squared Euclidean residual `(1 / 2) ‖F
  x‖ ^ 2`,
  with `nonlinearLeastSquaresObj_nonneg`, `nonlinearLeastSquaresObj_eq_zero_iff`,
  `two_mul_nonlinearLeastSquaresObj`, `continuous_nonlinearLeastSquaresObj`,
  `contDiffOn_nonlinearLeastSquaresObj`, `contDiff_nonlinearLeastSquaresObj`,
  `differentiableAt_nonlinearLeastSquaresObj`, `hasFDerivAt_nonlinearLeastSquaresObj`,
  `hasGradientAt_nonlinearLeastSquaresObj`, `gradient_nonlinearLeastSquaresObj`, and
  `inner_gradient_nonlinearLeastSquaresObj`.
- `Papers.arxiv_2104_02823.affineReductionMap`, `Papers.arxiv_2104_02823.affineReducedObj`:
  affine reduction map
  `d ↦ x + M.toEuclideanLin d` and reduced objective `‖F (affineReductionMap x M d)‖²`,
  with `range_affineReductionMap`, `finrank_direction_affineReductionMap_le`, and
  `affineReducedObj_le_zero_iff`.
- `Papers.arxiv_2104_02823.splineFullNodes`, `Papers.arxiv_2104_02823.splineSubdivision`,
  `Papers.arxiv_2104_02823.splineAvgVal`,
  `Papers.arxiv_2104_02823.splineInterp`: augmented node tuple `(0, p_1, …, p_κ, 1)`, deduplicated
  strictly
  sorted `IntervalSubdivision 0 1`, coincident-node value averaging, and piecewise-linear spline
  interpolant on `[0, 1]`, together with `strictMono_pts_splineSubdivision`,
  `splineSubdivision_n_le`, `mem_range_pts_splineSubdivision_iff`, `splineAvgVal_const`,
  `splineAvgVal_of_injective`, `splineAvgVal_pair_eq`, `splineInterp_pts`,
  `splineInterp_apply_zero`, `splineInterp_apply_one`, `splineInterp_eq_lineMap`,
  `continuous_splineInterp`, `isPiecewiseAffineOn_splineInterp_Icc`, and `splineInterp_perm`.
- `Papers.arxiv_2104_02823.splineGridNode`, `Papers.arxiv_2104_02823.splineDisplacement`,
  `Papers.arxiv_2104_02823.splineReductionMap`, `Papers.arxiv_2104_02823.splineReducedObj`:
  uniform grid nodes
  `i / (n - 1)`, sampled spline displacement vector, affine-shifted trial point `x + d(v, p)`,
  reduced objective `‖F(x + d(v, p))‖²`, and concrete `κ = 2`, `n = 6` benchmarks
  `splineDisplacement_fin6_distinct_benchmark` and `splineDisplacement_fin6_repeated_benchmark`.

## Source correspondence

- `bmsesem.tex` (`arXiv:2104.02823v1`, Section 3 ``):
  - Equations `` and ``:
    `Papers.arxiv_2104_02823.nonlinearLeastSquaresObj` and
    its calculus/gradient API.
  - Subsection 3.1 (``) and Equation ``:
    `Papers.arxiv_2104_02823.affineReductionMap`, `Papers.arxiv_2104_02823.affineReducedObj`,
    `Papers.arxiv_2104_02823.range_affineReductionMap`,
    `Papers.arxiv_2104_02823.finrank_direction_affineReductionMap_le`,
    `Papers.arxiv_2104_02823.affineReducedObj_le_zero_iff`.
  - Subsection 3.2 (``) and Equation ``:
    `Papers.arxiv_2104_02823.splineFullNodes`, `Papers.arxiv_2104_02823.splineSubdivision`,
    `Papers.arxiv_2104_02823.splineAvgVal`,
    `Papers.arxiv_2104_02823.splineInterp`, `Papers.arxiv_2104_02823.splineNodePerm`,
    `Papers.arxiv_2104_02823.splineInterp_perm`,
    `Papers.arxiv_2104_02823.splineGridNode`, `Papers.arxiv_2104_02823.splineDisplacement`,
    `Papers.arxiv_2104_02823.splineReductionMap`, `Papers.arxiv_2104_02823.splineReducedObj`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2104_02823

open InnerProductSpace Set
open scoped Gradient RealInnerProductSpace

/-! ### Section 3: Nonlinear least-squares objective -/

section NonlinearLeastSquares

variable {n m : ℕ}

/-- Nonlinear least-squares objective `f(x) = (1 / 2) ‖F(x)‖₂²` associated with a residual map
`F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)`. -/
noncomputable def nonlinearLeastSquaresObj
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 / 2 : ℝ) * ‖F x‖ ^ 2

/-- Function-level unfolding of `nonlinearLeastSquaresObj`. -/
theorem nonlinearLeastSquaresObj_def
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) :
    nonlinearLeastSquaresObj F = fun x ↦ (1 / 2 : ℝ) * ‖F x‖ ^ 2 := by
  rfl

@[simp, grind =]
theorem nonlinearLeastSquaresObj_apply
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    nonlinearLeastSquaresObj F x = (1 / 2 : ℝ) * ‖F x‖ ^ 2 := by
  rfl

/-- The nonlinear least-squares objective `nonlinearLeastSquaresObj F x` is nonnegative at every
point `x`. -/
theorem nonlinearLeastSquaresObj_nonneg
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ nonlinearLeastSquaresObj F x := by
  rw [nonlinearLeastSquaresObj_apply]
  positivity

/-- The nonlinear least-squares objective vanishes at `x` if and only if the residual `F x`
vanishes. -/
theorem nonlinearLeastSquaresObj_eq_zero_iff
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    nonlinearLeastSquaresObj F x = 0 ↔ F x = 0 := by
  simp [nonlinearLeastSquaresObj_apply]

/-- Scaling `nonlinearLeastSquaresObj F x` by `2` recovers the squared Euclidean residual
`‖F x‖ ^ 2`. -/
theorem two_mul_nonlinearLeastSquaresObj
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    2 * nonlinearLeastSquaresObj F x = ‖F x‖ ^ 2 := by
  rw [nonlinearLeastSquaresObj_apply]
  ring

/-- Continuity of the residual map `F` implies continuity of `nonlinearLeastSquaresObj F`. -/
theorem continuous_nonlinearLeastSquaresObj
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hF : Continuous F) :
    Continuous (nonlinearLeastSquaresObj F) := by
  rw [nonlinearLeastSquaresObj_def]
  exact continuous_const.mul ((continuous_norm.comp hF).pow 2)

/-- `C^k` smoothness of `F` on a set `U` implies `C^k` smoothness of `nonlinearLeastSquaresObj F`
on `U`. -/
theorem contDiffOn_nonlinearLeastSquaresObj
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {U : Set (EuclideanSpace ℝ (Fin n))} {k : WithTop ℕ∞}
    (hF : ContDiffOn ℝ k F U) :
    ContDiffOn ℝ k (nonlinearLeastSquaresObj F) U := by
  rw [nonlinearLeastSquaresObj_def]
  exact contDiffOn_const.mul (hF.norm_sq ℝ)

/-- Global `C^k` smoothness of `F` implies global `C^k` smoothness of
`nonlinearLeastSquaresObj F`. -/
theorem contDiff_nonlinearLeastSquaresObj
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} {k : WithTop ℕ∞}
    (hF : ContDiff ℝ k F) :
    ContDiff ℝ k (nonlinearLeastSquaresObj F) := by
  rw [nonlinearLeastSquaresObj_def]
  exact contDiff_const.mul (hF.norm_sq ℝ)

/-- Differentiability of `F` at `x` implies differentiability of `nonlinearLeastSquaresObj F` at
`x`. -/
theorem differentiableAt_nonlinearLeastSquaresObj
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x : EuclideanSpace ℝ (Fin n)} (hF : DifferentiableAt ℝ F x) :
    DifferentiableAt ℝ (nonlinearLeastSquaresObj F) x := by
  rw [nonlinearLeastSquaresObj_def]
  exact (hF.norm_sq ℝ).const_mul (1 / 2 : ℝ)

/-- Chain rule for the Fréchet derivative of `nonlinearLeastSquaresObj F`: if `F` has Fréchet
derivative `J` at `x`, then `nonlinearLeastSquaresObj F` has Fréchet derivative
`d ↦ ⟪F x, J d⟫_ℝ` at `x`. -/
theorem hasFDerivAt_nonlinearLeastSquaresObj
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {J : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    {x : EuclideanSpace ℝ (Fin n)} (hJ : HasFDerivAt F J x) :
    HasFDerivAt (nonlinearLeastSquaresObj F) ((innerSL ℝ (F x)).comp J) x := by
  rw [nonlinearLeastSquaresObj_def]
  refine (hJ.norm_sq.const_mul (1 / 2 : ℝ)).congr_fderiv ?_
  ext d
  simp only [smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul]
  ring

/-- Gradient chain rule for `nonlinearLeastSquaresObj F`: if `F` has Fréchet derivative `J` at `x`,
then `nonlinearLeastSquaresObj F` has gradient `J.toLinearMap.adjoint (F x)` at `x`. -/
theorem hasGradientAt_nonlinearLeastSquaresObj
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {J : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    {x : EuclideanSpace ℝ (Fin n)} (hJ : HasFDerivAt F J x) :
    HasGradientAt (nonlinearLeastSquaresObj F) (J.toLinearMap.adjoint (F x)) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (hasFDerivAt_nonlinearLeastSquaresObj hJ).congr_fderiv ?_
  ext d
  simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, toDual_apply_apply,
    LinearMap.adjoint_inner_left, ContinuousLinearMap.coe_coe]

/-- Explicit Riesz gradient formula `∇ f(x) = (Df(x))* F(x)` for `nonlinearLeastSquaresObj F` at a
point of differentiability of `F`. -/
theorem gradient_nonlinearLeastSquaresObj
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x : EuclideanSpace ℝ (Fin n)} (hF : DifferentiableAt ℝ F x) :
    ∇ (nonlinearLeastSquaresObj F) x = (fderiv ℝ F x).toLinearMap.adjoint (F x) :=
  (hasGradientAt_nonlinearLeastSquaresObj hF.hasFDerivAt).gradient

/-- Inner product of `∇ (nonlinearLeastSquaresObj F) x` with any direction `d` equals
`⟪F x, fderiv ℝ F x d⟫_ℝ` when `F` is differentiable at `x`. -/
theorem inner_gradient_nonlinearLeastSquaresObj
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x : EuclideanSpace ℝ (Fin n)} (hF : DifferentiableAt ℝ F x)
    (d : EuclideanSpace ℝ (Fin n)) :
    ⟪∇ (nonlinearLeastSquaresObj F) x, d⟫_ℝ = ⟪F x, fderiv ℝ F x d⟫_ℝ := by
  rw [gradient_nonlinearLeastSquaresObj hF, LinearMap.adjoint_inner_left,
    ContinuousLinearMap.coe_coe]

end NonlinearLeastSquares

/-! ### Subsection 3.1: Affine-subspace reduction -/

section AffineReduction

variable {n m nRed : ℕ}

/-- Affine subspace parameterization `𝒯_k(d) = x + M d` mapping reduced coordinates
`d : EuclideanSpace ℝ (Fin nRed)` into `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def affineReductionMap (x : EuclideanSpace ℝ (Fin n))
    (M : Matrix (Fin n) (Fin nRed) ℝ) :
    EuclideanSpace ℝ (Fin nRed) →ᵃ[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun d := x + M.toEuclideanLin d
  linear := M.toEuclideanLin
  map_vadd' p v := by
    simp only [vadd_eq_add, map_add]
    abel

/-- Explicit unfolding of `affineReductionMap`. -/
theorem affineReductionMap_def (x : EuclideanSpace ℝ (Fin n))
    (M : Matrix (Fin n) (Fin nRed) ℝ) :
    affineReductionMap x M =
      { toFun := fun d ↦ x + M.toEuclideanLin d
        linear := M.toEuclideanLin
        map_vadd' := fun p v ↦ by simp only [vadd_eq_add, map_add]; abel } := by
  rfl

/-- Pointwise evaluation formula `affineReductionMap x M d = x + M.toEuclideanLin d`. -/
theorem affineReductionMap_apply (x : EuclideanSpace ℝ (Fin n))
    (M : Matrix (Fin n) (Fin nRed) ℝ) (d : EuclideanSpace ℝ (Fin nRed)) :
    affineReductionMap x M d = x + M.toEuclideanLin d := by
  rfl

@[simp, grind =]
theorem affineReductionMap_linear (x : EuclideanSpace ℝ (Fin n))
    (M : Matrix (Fin n) (Fin nRed) ℝ) :
    (affineReductionMap x M).linear = M.toEuclideanLin := by
  rfl

@[simp, grind =]
theorem affineReductionMap_zero (x : EuclideanSpace ℝ (Fin n))
    (M : Matrix (Fin n) (Fin nRed) ℝ) :
    affineReductionMap x M 0 = x := by
  simp [affineReductionMap_apply]

/-- Reduced squared-residual objective `d ↦ ‖F(x + M d)‖₂²` minimized over `ℝ^{nRed}` in the
affine-subspace reduction subproblem. -/
noncomputable def affineReducedObj
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) (M : Matrix (Fin n) (Fin nRed) ℝ)
    (d : EuclideanSpace ℝ (Fin nRed)) : ℝ :=
  ‖F (affineReductionMap x M d)‖ ^ 2

/-- Function-level unfolding of `affineReducedObj`. -/
theorem affineReducedObj_def
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) (M : Matrix (Fin n) (Fin nRed) ℝ) :
    affineReducedObj F x M = fun d ↦ ‖F (affineReductionMap x M d)‖ ^ 2 := by
  rfl

/-- Pointwise evaluation of `affineReducedObj`. -/
theorem affineReducedObj_apply
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) (M : Matrix (Fin n) (Fin nRed) ℝ)
    (d : EuclideanSpace ℝ (Fin nRed)) :
    affineReducedObj F x M d = ‖F (affineReductionMap x M d)‖ ^ 2 := by
  rfl

@[simp, grind =]
theorem affineReducedObj_zero
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) (M : Matrix (Fin n) (Fin nRed) ℝ) :
    affineReducedObj F x M 0 = ‖F x‖ ^ 2 := by
  simp [affineReducedObj_apply]

/-- The affine-reduced objective equals twice the full nonlinear least-squares objective evaluated
at `affineReductionMap x M d`. -/
theorem affineReducedObj_eq_two_mul_nonlinearLeastSquaresObj
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) (M : Matrix (Fin n) (Fin nRed) ℝ)
    (d : EuclideanSpace ℝ (Fin nRed)) :
    affineReducedObj F x M d =
      2 * nonlinearLeastSquaresObj F (affineReductionMap x M d) := by
  rw [affineReducedObj_apply, two_mul_nonlinearLeastSquaresObj]

/-- The image of `affineReductionMap x M` is the affine subspace through `x` with direction
`LinearMap.range M.toEuclideanLin`. -/
theorem range_affineReductionMap (x : EuclideanSpace ℝ (Fin n))
    (M : Matrix (Fin n) (Fin nRed) ℝ) :
    range (affineReductionMap x M) =
      (AffineSubspace.mk' x (LinearMap.range M.toEuclideanLin) :
        Set (EuclideanSpace ℝ (Fin n))) := by
  ext y
  simp only [mem_range, affineReductionMap_apply, SetLike.mem_coe, AffineSubspace.mem_mk',
    vsub_eq_sub, LinearMap.mem_range]
  constructor
  · rintro ⟨d, rfl⟩
    exact ⟨d, (add_sub_cancel_left x (M.toEuclideanLin d)).symm⟩
  · rintro ⟨d, hd⟩
    exact ⟨d, (eq_add_of_sub_eq' hd.symm).symm⟩

/-- The dimension of the direction `LinearMap.range M.toEuclideanLin` of the affine reduction
manifold is bounded above by `min n nRed`. -/
theorem finrank_direction_affineReductionMap_le
    (M : Matrix (Fin n) (Fin nRed) ℝ) :
    Module.finrank ℝ (LinearMap.range M.toEuclideanLin) ≤ min n nRed := by
  refine le_min ?_ ?_
  · calc
      Module.finrank ℝ (LinearMap.range M.toEuclideanLin) ≤
          Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := Submodule.finrank_le _
      _ = n := finrank_euclideanSpace_fin
  · calc
      Module.finrank ℝ (LinearMap.range M.toEuclideanLin) ≤
          Module.finrank ℝ (EuclideanSpace ℝ (Fin nRed)) := LinearMap.finrank_range_le _
      _ = nRed := finrank_euclideanSpace_fin

/-- Reducing `affineReducedObj` relative to the initial guess `d = 0` is equivalent to reducing
`nonlinearLeastSquaresObj` at `affineReductionMap x M d` relative to `x`. -/
theorem affineReducedObj_le_zero_iff
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) (M : Matrix (Fin n) (Fin nRed) ℝ)
    (d : EuclideanSpace ℝ (Fin nRed)) :
    affineReducedObj F x M d ≤ affineReducedObj F x M 0 ↔
      nonlinearLeastSquaresObj F (affineReductionMap x M d) ≤ nonlinearLeastSquaresObj F x := by
  rw [affineReducedObj_eq_two_mul_nonlinearLeastSquaresObj,
    affineReducedObj_eq_two_mul_nonlinearLeastSquaresObj, affineReductionMap_zero]
  exact mul_le_mul_iff_right₀ zero_lt_two

/-- Strict descent of `affineReducedObj` from `d = 0` is equivalent to strict descent of
`nonlinearLeastSquaresObj` from `x` to `affineReductionMap x M d`. -/
theorem affineReducedObj_lt_zero_iff
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) (M : Matrix (Fin n) (Fin nRed) ℝ)
    (d : EuclideanSpace ℝ (Fin nRed)) :
    affineReducedObj F x M d < affineReducedObj F x M 0 ↔
      nonlinearLeastSquaresObj F (affineReductionMap x M d) < nonlinearLeastSquaresObj F x := by
  rw [affineReducedObj_eq_two_mul_nonlinearLeastSquaresObj,
    affineReducedObj_eq_two_mul_nonlinearLeastSquaresObj, affineReductionMap_zero]
  exact mul_lt_mul_iff_right₀ zero_lt_two

end AffineReduction

/-! ### Subsection 3.2: Linear-interpolation-based spline reduction -/

section SplineReduction

variable {κ : ℕ}

/-- Augmented node tuple `(p_0, p_1, …, p_κ, p_{κ+1})` on `Fin (κ + 2)` extending interior nodes
`p : Fin κ → ℝ` by fixed endpoints `p_0 = 0` and `p_{κ+1} = 1`. -/
def splineFullNodes (p : Fin κ → ℝ) (r : Fin (κ + 2)) : ℝ :=
  if h0 : r.val = 0 then 0
  else if h1 : r.val < κ + 1 then p ⟨r.val - 1, by omega⟩
  else 1

/-- Explicit unfolding of `splineFullNodes`. -/
theorem splineFullNodes_def (p : Fin κ → ℝ) (r : Fin (κ + 2)) :
    splineFullNodes p r =
      if h0 : r.val = 0 then 0
      else if h1 : r.val < κ + 1 then p ⟨r.val - 1, by omega⟩
      else 1 := by
  rfl

@[simp, grind =]
theorem splineFullNodes_zero (p : Fin κ → ℝ) :
    splineFullNodes p 0 = 0 := by
  rfl

@[simp, grind =]
theorem splineFullNodes_last (p : Fin κ → ℝ) :
    splineFullNodes p (Fin.last (κ + 1)) = 1 := by
  simp [splineFullNodes_def]

@[simp, grind =]
theorem splineFullNodes_castSucc_succ (p : Fin κ → ℝ) (j : Fin κ) :
    splineFullNodes p j.castSucc.succ = p j := by
  have hlt : j.val + 1 < κ + 1 := Nat.add_lt_add_right j.isLt 1
  simp [splineFullNodes_def, hlt]

/-- Evaluating `splineFullNodes p` at `j.succ.castSucc` also yields the `j`-th interior node
`p j`. -/
theorem splineFullNodes_succ_castSucc (p : Fin κ → ℝ) (j : Fin κ) :
    splineFullNodes p j.succ.castSucc = p j := by
  rw [← Fin.succ_castSucc, splineFullNodes_castSucc_succ]

/-- Explicit evaluation of `splineFullNodes p r` at any interior index `0 < r.val < κ + 1`. -/
theorem splineFullNodes_of_interior (p : Fin κ → ℝ) {r : Fin (κ + 2)}
    (h0 : 0 < r.val) (h1 : r.val < κ + 1) :
    splineFullNodes p r = p ⟨r.val - 1, by omega⟩ := by
  simp [splineFullNodes_def, h0.ne', h1]

/-- Every augmented node `splineFullNodes p r` belongs to `[0, 1]` whenever all interior nodes
`p j` belong to `[0, 1]`. -/
theorem splineFullNodes_mem_Icc {p : Fin κ → ℝ} (hp : ∀ j, p j ∈ Icc 0 1)
    (r : Fin (κ + 2)) : splineFullNodes p r ∈ Icc 0 1 := by
  rw [splineFullNodes_def]
  split_ifs
  · exact ⟨le_rfl, zero_le_one⟩
  · exact hp _
  · exact ⟨zero_le_one, le_rfl⟩

/-- Case analysis on `Fin (κ + 2)` splitting into `0`, interior indices `j.castSucc.succ`, and
`Fin.last (κ + 1)`. -/
private lemma eq_zero_or_exists_castSucc_succ_or_eq_last (r : Fin (κ + 2)) :
    r = 0 ∨ (∃ j : Fin κ, r = j.castSucc.succ) ∨ r = Fin.last (κ + 1) := by
  rcases Nat.eq_zero_or_pos r.val with h0 | hpos
  · exact Or.inl (Fin.ext h0)
  · rcases lt_or_eq_of_le (Nat.le_of_lt_succ r.isLt) with hlt | heq
    · refine Or.inr (Or.inl ⟨⟨r.val - 1, by omega⟩, Fin.ext ?_⟩)
      simp only [Fin.val_succ, Fin.val_castSucc]
      omega
    · exact Or.inr (Or.inr (Fin.ext heq))

/-- Finite set of distinct nodal values `{p_0, p_1, …, p_{κ+1}}` in `ℝ`. -/
noncomputable def splineNodeFinset (p : Fin κ → ℝ) : Finset ℝ := by
  classical
  exact Finset.image (splineFullNodes p) Finset.univ

/-- Explicit unfolding of `splineNodeFinset`. -/
theorem splineNodeFinset_def (p : Fin κ → ℝ) :
    splineNodeFinset p = by
      classical
      exact Finset.image (splineFullNodes p) Finset.univ := by
  rfl

@[simp, grind =]
theorem mem_splineNodeFinset_iff {p : Fin κ → ℝ} {q : ℝ} :
    q ∈ splineNodeFinset p ↔ ∃ r : Fin (κ + 2), splineFullNodes p r = q := by
  classical
  simp [splineNodeFinset_def]

private lemma zero_mem_splineNodeFinset (p : Fin κ → ℝ) : 0 ∈ splineNodeFinset p :=
  mem_splineNodeFinset_iff.mpr ⟨0, splineFullNodes_zero p⟩

private lemma one_mem_splineNodeFinset (p : Fin κ → ℝ) : 1 ∈ splineNodeFinset p :=
  mem_splineNodeFinset_iff.mpr ⟨Fin.last (κ + 1), splineFullNodes_last p⟩

/-- `splineNodeFinset p` always contains at least the two distinct endpoints `0` and `1`. -/
theorem two_le_card_splineNodeFinset (p : Fin κ → ℝ) :
    2 ≤ (splineNodeFinset p).card :=
  Finset.one_lt_card.mpr
    ⟨0, zero_mem_splineNodeFinset p, 1, one_mem_splineNodeFinset p, zero_ne_one⟩

private lemma card_splineNodeFinset_le (p : Fin κ → ℝ) :
    (splineNodeFinset p).card ≤ κ + 2 := by
  classical
  simpa [splineNodeFinset_def] using
    Finset.card_image_le (f := splineFullNodes p) (s := Finset.univ)

/-- Deduplicated and strictly sorted subdivision `0 = p̄_0 < … < p̄_{κ̄+1} = 1` of `[0, 1]`
obtained by eliminating repeated entries of `splineFullNodes p` and sorting via `Finset.sort`. -/
noncomputable def splineSubdivision (p : Fin κ → ℝ) (hp : ∀ j, p j ∈ Icc 0 1) :
    IntervalSubdivision 0 1 :=
  let S := splineNodeFinset p
  have h2 : 2 ≤ S.card := two_le_card_splineNodeFinset p
  have hn : 0 < S.card - 1 := by omega
  have hcard : S.card = (S.card - 1) + 1 := by omega
  { n := S.card - 1
    hn := hn
    pts := fun i ↦ (S.sort (· ≤ ·))[i.val]'(by
      rw [Finset.length_sort]
      exact i.isLt.trans_eq hcard.symm)
    monotone := (S.orderEmbOfFin hcard).monotone
    pts_zero := by
      have hz : S.orderEmbOfFin hcard ⟨0, Nat.succ_pos _⟩ =
          S.min' ⟨0, zero_mem_splineNodeFinset p⟩ :=
        Finset.orderEmbOfFin_zero hcard (Nat.succ_pos _)
      refine hz.trans (le_antisymm (S.min'_le 0 (zero_mem_splineNodeFinset p)) ?_)
      refine S.le_min' ⟨0, zero_mem_splineNodeFinset p⟩ 0 fun q hq ↦ ?_
      obtain ⟨r, rfl⟩ := mem_splineNodeFinset_iff.mp hq
      exact (splineFullNodes_mem_Icc hp r).1
    pts_last := by
      have hl : S.orderEmbOfFin hcard ⟨(S.card - 1 + 1) - 1, by omega⟩ =
          S.max' ⟨1, one_mem_splineNodeFinset p⟩ :=
        Finset.orderEmbOfFin_last hcard (Nat.succ_pos _)
      refine hl.trans (le_antisymm ?_ (S.le_max' 1 (one_mem_splineNodeFinset p)))
      refine S.max'_le ⟨1, one_mem_splineNodeFinset p⟩ 1 fun q hq ↦ ?_
      obtain ⟨r, rfl⟩ := mem_splineNodeFinset_iff.mp hq
      exact (splineFullNodes_mem_Icc hp r).2 }

/-- Cell count `(splineSubdivision p hp).n` equals `(splineNodeFinset p).card - 1`. -/
theorem splineSubdivision_n (p : Fin κ → ℝ) (hp : ∀ j, p j ∈ Icc 0 1) :
    (splineSubdivision p hp).n = (splineNodeFinset p).card - 1 := by
  rfl

/-- Explicit unfolding of `splineSubdivision` in terms of the sorted distinct node set. -/
theorem splineSubdivision_def (p : Fin κ → ℝ) (hp : ∀ j, p j ∈ Icc 0 1) :
    (splineSubdivision p hp).pts =
      (splineNodeFinset p).orderEmbOfFin
        (by rw [splineSubdivision_n]; have := two_le_card_splineNodeFinset p; omega) := by
  rfl

/-- The deduplicated sorted nodes `(splineSubdivision p hp).pts` are strictly increasing:
`p̄_0 < p̄_1 < … < p̄_{κ̄+1}`. -/
theorem strictMono_pts_splineSubdivision (p : Fin κ → ℝ) (hp : ∀ j, p j ∈ Icc 0 1) :
    StrictMono (splineSubdivision p hp).pts := by
  rw [splineSubdivision_def]
  exact ((splineNodeFinset p).orderEmbOfFin _).strictMono

/-- `(splineSubdivision p hp).pts` forms a strict interval subdivision of `[0, 1]`. -/
theorem isStrictIntervalSubdivision_splineSubdivision (p : Fin κ → ℝ)
    (hp : ∀ j, p j ∈ Icc 0 1) :
    Order.IsStrictIntervalSubdivision (splineSubdivision p hp).pts 0 1 :=
  (splineSubdivision p hp).isStrictIntervalSubdivision (strictMono_pts_splineSubdivision p hp)

/-- Eliminating repeated nodes leaves at most `κ + 1` cells (`κ̄ ≤ κ`). -/
theorem splineSubdivision_n_le (p : Fin κ → ℝ) (hp : ∀ j, p j ∈ Icc 0 1) :
    (splineSubdivision p hp).n ≤ κ + 1 := by
  have hle : (splineNodeFinset p).card ≤ κ + 2 := card_splineNodeFinset_le p
  change (splineNodeFinset p).card - 1 ≤ κ + 1
  omega

/-- The set of nodes of `splineSubdivision p hp` equals the range of `splineFullNodes p`. -/
theorem range_pts_splineSubdivision (p : Fin κ → ℝ) (hp : ∀ j, p j ∈ Icc 0 1) :
    range (splineSubdivision p hp).pts = range (splineFullNodes p) := by
  rw [splineSubdivision_def, Finset.range_orderEmbOfFin]
  ext q
  simp [mem_splineNodeFinset_iff]

/-- A real number `q` is a node of `splineSubdivision p hp` if and only if `q = splineFullNodes p r`
for some `r : Fin (κ + 2)`. -/
theorem mem_range_pts_splineSubdivision_iff (p : Fin κ → ℝ) (hp : ∀ j, p j ∈ Icc 0 1)
    {q : ℝ} :
    q ∈ range (splineSubdivision p hp).pts ↔ ∃ r : Fin (κ + 2), splineFullNodes p r = q := by
  rw [range_pts_splineSubdivision, mem_range]

/-- Fiber of indices `{r : Fin (κ + 2) | splineFullNodes p r = q}` sharing a node position `q`. -/
private noncomputable def splineNodeFiber (p : Fin κ → ℝ) (q : ℝ) : Finset (Fin (κ + 2)) := by
  classical
  exact Finset.univ.filter fun r : Fin (κ + 2) ↦ splineFullNodes p r = q

private lemma mem_splineNodeFiber_iff {p : Fin κ → ℝ} {q : ℝ} {r : Fin (κ + 2)} :
    r ∈ splineNodeFiber p q ↔ splineFullNodes p r = q := by
  classical
  simp [splineNodeFiber]

/-- Average of the nodal values `v r` over all indices `r : Fin (κ + 2)` whose node coordinate
`splineFullNodes p r` equals `q`. -/
noncomputable def splineAvgVal (v : Fin (κ + 2) → ℝ) (p : Fin κ → ℝ) (q : ℝ) : ℝ :=
  (∑ r ∈ splineNodeFiber p q, v r) / ((splineNodeFiber p q).card : ℝ)

/-- Explicit filter-sum unfolding of `splineAvgVal`. -/
theorem splineAvgVal_def (v : Fin (κ + 2) → ℝ) (p : Fin κ → ℝ) (q : ℝ) :
    splineAvgVal v p q = by
      classical
      exact (∑ r ∈ Finset.univ.filter (fun r ↦ splineFullNodes p r = q), v r) /
        ((Finset.univ.filter (fun r ↦ splineFullNodes p r = q)).card : ℝ) := by
  classical
  have hfib : splineNodeFiber p q =
      Finset.univ.filter (fun r ↦ splineFullNodes p r = q) := by
    ext r
    simp [mem_splineNodeFiber_iff]
  simp only [splineAvgVal, hfib]

/-- Representation of `splineAvgVal` for any `DecidablePred` instance on the fiber predicate. -/
theorem splineAvgVal_eq_filter_div (v : Fin (κ + 2) → ℝ) (p : Fin κ → ℝ) (q : ℝ)
    [DecidablePred fun r : Fin (κ + 2) ↦ splineFullNodes p r = q] :
    splineAvgVal v p q =
      (∑ r ∈ Finset.univ.filter (fun r ↦ splineFullNodes p r = q), v r) /
        ((Finset.univ.filter (fun r ↦ splineFullNodes p r = q)).card : ℝ) := by
  have hfib : splineNodeFiber p q =
      Finset.univ.filter (fun r ↦ splineFullNodes p r = q) := by
    ext r
    simp [mem_splineNodeFiber_iff]
  simp only [splineAvgVal, hfib]

@[simp, grind =]
theorem splineAvgVal_zero (p : Fin κ → ℝ) (q : ℝ) :
    splineAvgVal 0 p q = 0 := by
  simp [splineAvgVal]

/-- At every node value `q` in the range of `splineFullNodes p`, averaging a constant vector
`fun _ ↦ c` yields `c`. -/
theorem splineAvgVal_const {p : Fin κ → ℝ} {q : ℝ} (hq : q ∈ range (splineFullNodes p))
    (c : ℝ) : splineAvgVal (fun _ ↦ c) p q = c := by
  obtain ⟨r₀, hr₀⟩ := hq
  have hmem : r₀ ∈ splineNodeFiber p q := mem_splineNodeFiber_iff.mpr hr₀
  have hpos : 0 < (splineNodeFiber p q).card := Finset.card_pos.mpr ⟨r₀, hmem⟩
  have hne : ((splineNodeFiber p q).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
  simp [splineAvgVal, mul_div_cancel_left₀ c hne]

/-- If `r` is the unique index with `splineFullNodes p r = q`, then `splineAvgVal v p q = v r`. -/
theorem splineAvgVal_of_unique (v : Fin (κ + 2) → ℝ) {p : Fin κ → ℝ} {r : Fin (κ + 2)} {q : ℝ}
    (hr : splineFullNodes p r = q)
    (huniq : ∀ r' : Fin (κ + 2), splineFullNodes p r' = q → r' = r) :
    splineAvgVal v p q = v r := by
  have hfib : splineNodeFiber p q = {r} := by
    ext r'
    simp only [mem_splineNodeFiber_iff, Finset.mem_singleton]
    exact ⟨huniq r', fun h ↦ h ▸ hr⟩
  simp [splineAvgVal, hfib]

/-- When all augmented nodes `splineFullNodes p` are pairwise distinct, `splineAvgVal` recovers
each nodal value `v r` at `splineFullNodes p r` without modification. -/
theorem splineAvgVal_of_injective (v : Fin (κ + 2) → ℝ) {p : Fin κ → ℝ}
    (hinj : Function.Injective (splineFullNodes p)) (r : Fin (κ + 2)) :
    splineAvgVal v p (splineFullNodes p r) = v r :=
  splineAvgVal_of_unique v rfl fun _ hr' ↦ hinj hr'

/-- When exactly two distinct indices `r₁ ≠ r₂` share the node coordinate `q` and no other index
maps to `q`, `splineAvgVal v p q` equals `(v r₁ + v r₂) / 2`. -/
theorem splineAvgVal_pair_eq (v : Fin (κ + 2) → ℝ) {p : Fin κ → ℝ}
    {r₁ r₂ : Fin (κ + 2)} {q : ℝ} (hne : r₁ ≠ r₂)
    (hr₁ : splineFullNodes p r₁ = q) (hr₂ : splineFullNodes p r₂ = q)
    (honly : ∀ r : Fin (κ + 2), splineFullNodes p r = q → r = r₁ ∨ r = r₂) :
    splineAvgVal v p q = (v r₁ + v r₂) / 2 := by
  have hfib : splineNodeFiber p q = {r₁, r₂} := by
    ext r
    simp only [mem_splineNodeFiber_iff, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨honly r, fun h ↦ h.elim (fun e ↦ e ▸ hr₁) (fun e ↦ e ▸ hr₂)⟩
  simp [splineAvgVal, hfib, Finset.sum_pair hne, Finset.card_pair hne]

/-- Piecewise-linear spline interpolant `L : ℝ → ℝ` on `[0, 1]` interpolating the averaged nodal
values `splineAvgVal v p` across `splineSubdivision p hp`. -/
noncomputable def splineInterp (v : Fin (κ + 2) → ℝ) (p : Fin κ → ℝ)
    (hp : ∀ j, p j ∈ Icc 0 1) : ℝ → ℝ :=
  (splineSubdivision p hp).piecewiseLinear (splineAvgVal v p)

/-- Explicit unfolding of `splineInterp`. -/
theorem splineInterp_def (v : Fin (κ + 2) → ℝ) (p : Fin κ → ℝ)
    (hp : ∀ j, p j ∈ Icc 0 1) :
    splineInterp v p hp = (splineSubdivision p hp).piecewiseLinear (splineAvgVal v p) := by
  rfl

/-- Nodal interpolation identity `L(p̄_j) = v̄_j` at every sorted distinct node `p̄_j` of
`splineSubdivision p hp`. -/
theorem splineInterp_pts (v : Fin (κ + 2) → ℝ) (p : Fin κ → ℝ) (hp : ∀ j, p j ∈ Icc 0 1)
    (j : Fin ((splineSubdivision p hp).n + 1)) :
    splineInterp v p hp ((splineSubdivision p hp).pts j) =
      splineAvgVal v p ((splineSubdivision p hp).pts j) := by
  rw [splineInterp_def, IntervalSubdivision.piecewiseLinear_pts]

/-- When all nodes `splineFullNodes p` are distinct, `splineInterp v p hp` interpolates `v r`
at every `splineFullNodes p r`. -/
theorem splineInterp_fullNodes_of_injective (v : Fin (κ + 2) → ℝ) {p : Fin κ → ℝ}
    (hp : ∀ j, p j ∈ Icc 0 1) (hinj : Function.Injective (splineFullNodes p))
    (r : Fin (κ + 2)) :
    splineInterp v p hp (splineFullNodes p r) = v r := by
  obtain ⟨j, hj⟩ := (mem_range_pts_splineSubdivision_iff p hp).mpr ⟨r, rfl⟩
  rw [← hj, splineInterp_pts, hj, splineAvgVal_of_injective v hinj r]

/-- At the left endpoint `0`, `splineInterp v p hp 0` equals `splineAvgVal v p 0`. -/
theorem splineInterp_zero_eq_splineAvgVal (v : Fin (κ + 2) → ℝ) (p : Fin κ → ℝ)
    (hp : ∀ j, p j ∈ Icc 0 1) :
    splineInterp v p hp 0 = splineAvgVal v p 0 := by
  rw [splineInterp_def, IntervalSubdivision.piecewiseLinear_left]

/-- At the right endpoint `1`, `splineInterp v p hp 1` equals `splineAvgVal v p 1`. -/
theorem splineInterp_one_eq_splineAvgVal (v : Fin (κ + 2) → ℝ) (p : Fin κ → ℝ)
    (hp : ∀ j, p j ∈ Icc 0 1) :
    splineInterp v p hp 1 = splineAvgVal v p 1 := by
  rw [splineInterp_def, IntervalSubdivision.piecewiseLinear_right]

/-- When all interior nodes lie strictly inside `(0, 1)`, `splineInterp v p hp 0` equals the left
boundary value `v 0`. -/
theorem splineInterp_apply_zero (v : Fin (κ + 2) → ℝ) {p : Fin κ → ℝ}
    (hp : ∀ j, p j ∈ Icc 0 1) (hp₀ : ∀ j, p j ∈ Ioo 0 1) :
    splineInterp v p hp 0 = v 0 := by
  rw [splineInterp_zero_eq_splineAvgVal]
  refine splineAvgVal_of_unique v (splineFullNodes_zero p) fun r hr ↦ ?_
  rcases eq_zero_or_exists_castSucc_succ_or_eq_last r with rfl | ⟨j, rfl⟩ | rfl
  · rfl
  · rw [splineFullNodes_castSucc_succ] at hr
    exact absurd hr (hp₀ j).1.ne'
  · rw [splineFullNodes_last] at hr
    exact absurd hr one_ne_zero

/-- When all interior nodes lie strictly inside `(0, 1)`, `splineInterp v p hp 1` equals the right
boundary value `v (Fin.last (κ + 1))`. -/
theorem splineInterp_apply_one (v : Fin (κ + 2) → ℝ) {p : Fin κ → ℝ}
    (hp : ∀ j, p j ∈ Icc 0 1) (hp₀ : ∀ j, p j ∈ Ioo 0 1) :
    splineInterp v p hp 1 = v (Fin.last (κ + 1)) := by
  rw [splineInterp_one_eq_splineAvgVal]
  refine splineAvgVal_of_unique v (splineFullNodes_last p) fun r hr ↦ ?_
  rcases eq_zero_or_exists_castSucc_succ_or_eq_last r with rfl | ⟨j, rfl⟩ | rfl
  · rw [splineFullNodes_zero] at hr
    exact absurd hr zero_ne_one
  · rw [splineFullNodes_castSucc_succ] at hr
    exact absurd hr (hp₀ j).2.ne
  · rfl

/-- On each subinterval `[p̄_i, p̄_{i+1}]` of `splineSubdivision p hp`, `splineInterp v p hp` agrees
with affine `lineMap` interpolation between `splineAvgVal v p p̄_i` and `splineAvgVal v p p̄_{i+1}`.
-/
theorem splineInterp_eq_lineMap (v : Fin (κ + 2) → ℝ) (p : Fin κ → ℝ)
    (hp : ∀ j, p j ∈ Icc 0 1) (i : Fin (splineSubdivision p hp).n) {t : ℝ}
    (ht : t ∈ Icc ((splineSubdivision p hp).pts i.castSucc)
      ((splineSubdivision p hp).pts i.succ)) :
    splineInterp v p hp t =
      AffineMap.lineMap
        (splineAvgVal v p ((splineSubdivision p hp).pts i.castSucc))
        (splineAvgVal v p ((splineSubdivision p hp).pts i.succ))
        ((t - (splineSubdivision p hp).pts i.castSucc) /
          ((splineSubdivision p hp).pts i.succ - (splineSubdivision p hp).pts i.castSucc)) := by
  rw [splineInterp_def]
  exact (splineSubdivision p hp).piecewiseLinear_eq_lineMap (splineAvgVal v p) i ht

/-- Every spline interpolant `splineInterp v p hp` is continuous on `ℝ`. -/
theorem continuous_splineInterp (v : Fin (κ + 2) → ℝ) (p : Fin κ → ℝ)
    (hp : ∀ j, p j ∈ Icc 0 1) :
    Continuous (splineInterp v p hp) := by
  rw [splineInterp_def]
  exact (splineSubdivision p hp).continuous_piecewiseLinear (splineAvgVal v p)

/-- Every spline interpolant `splineInterp v p hp` is piecewise affine on `[0, 1]`. -/
theorem isPiecewiseAffineOn_splineInterp_Icc (v : Fin (κ + 2) → ℝ) (p : Fin κ → ℝ)
    (hp : ∀ j, p j ∈ Icc 0 1) :
    TauCeti.IsPiecewiseAffineOn (splineInterp v p hp) (Icc 0 1) := by
  rw [splineInterp_def]
  exact (splineSubdivision p hp).isPiecewiseAffineOn_piecewiseLinear_Icc (splineAvgVal v p)

/-- Every spline interpolant `splineInterp v p hp` is polygonal on `[0, 1]`. -/
theorem isPolygonalOnInterval_splineInterp (v : Fin (κ + 2) → ℝ) (p : Fin κ → ℝ)
    (hp : ∀ j, p j ∈ Icc 0 1) :
    TauCeti.IsPolygonalOnInterval (splineInterp v p hp) 0 1 := by
  rw [splineInterp_def]
  exact (splineSubdivision p hp).isPolygonalOnInterval_piecewiseLinear
    (strictMono_pts_splineSubdivision p hp) (splineAvgVal v p)

@[simp, grind =]
theorem splineInterp_zero_val (p : Fin κ → ℝ) (hp : ∀ j, p j ∈ Icc 0 1) (t : ℝ) :
    splineInterp 0 p hp t = 0 := by
  have havg : splineAvgVal 0 p = fun _ ↦ (0 : ℝ) := funext fun q ↦ splineAvgVal_zero p q
  rw [splineInterp_def, havg]
  exact congrFun ((splineSubdivision p hp).piecewiseLinear_const (0 : ℝ)) t

/-- Permutation of `Fin (κ + 2)` induced by a permutation `σ` of the `κ` interior indices, fixing
the boundary indices `0` and `Fin.last (κ + 1)`. -/
def splineNodePerm (σ : Equiv.Perm (Fin κ)) : Equiv.Perm (Fin (κ + 2)) where
  toFun r :=
    if h0 : r.val = 0 then 0
    else if h1 : r.val < κ + 1 then (σ ⟨r.val - 1, by omega⟩).castSucc.succ
    else Fin.last (κ + 1)
  invFun r :=
    if h0 : r.val = 0 then 0
    else if h1 : r.val < κ + 1 then (σ.symm ⟨r.val - 1, by omega⟩).castSucc.succ
    else Fin.last (κ + 1)
  left_inv r := by
    rcases eq_zero_or_exists_castSucc_succ_or_eq_last r with rfl | ⟨j, rfl⟩ | rfl
    · simp
    · have h1 : j.val + 1 < κ + 1 := Nat.add_lt_add_right j.isLt 1
      have h2 : (σ j).val + 1 < κ + 1 := Nat.add_lt_add_right (σ j).isLt 1
      simp [h1, h2]
    · simp
  right_inv r := by
    rcases eq_zero_or_exists_castSucc_succ_or_eq_last r with rfl | ⟨j, rfl⟩ | rfl
    · simp
    · have h1 : j.val + 1 < κ + 1 := Nat.add_lt_add_right j.isLt 1
      have h2 : (σ.symm j).val + 1 < κ + 1 := Nat.add_lt_add_right (σ.symm j).isLt 1
      simp [h1, h2]
    · simp

/-- Explicit evaluation formula for `splineNodePerm`. -/
theorem splineNodePerm_def (σ : Equiv.Perm (Fin κ)) (r : Fin (κ + 2)) :
    splineNodePerm σ r =
      if h0 : r.val = 0 then 0
      else if h1 : r.val < κ + 1 then (σ ⟨r.val - 1, by omega⟩).castSucc.succ
      else Fin.last (κ + 1) := by
  rfl

@[simp, grind =]
theorem splineNodePerm_zero (σ : Equiv.Perm (Fin κ)) :
    splineNodePerm σ 0 = 0 := by
  rfl

@[simp, grind =]
theorem splineNodePerm_last (σ : Equiv.Perm (Fin κ)) :
    splineNodePerm σ (Fin.last (κ + 1)) = Fin.last (κ + 1) := by
  simp [splineNodePerm_def]

@[simp, grind =]
theorem splineNodePerm_castSucc_succ (σ : Equiv.Perm (Fin κ)) (j : Fin κ) :
    splineNodePerm σ j.castSucc.succ = (σ j).castSucc.succ := by
  have h1 : j.val + 1 < κ + 1 := Nat.add_lt_add_right j.isLt 1
  simp [splineNodePerm_def, h1]

/-- Inverse of `splineNodePerm σ` is `splineNodePerm σ.symm`. -/
theorem splineNodePerm_symm (σ : Equiv.Perm (Fin κ)) :
    (splineNodePerm σ).symm = splineNodePerm σ.symm := by
  rfl

/-- Equivariance of `splineFullNodes` under `σ : Equiv.Perm (Fin κ)` and `splineNodePerm σ`. -/
@[simp, grind =]
theorem splineFullNodes_comp_perm (p : Fin κ → ℝ) (σ : Equiv.Perm (Fin κ))
    (r : Fin (κ + 2)) :
    splineFullNodes (p ∘ σ) r = splineFullNodes p (splineNodePerm σ r) := by
  rcases eq_zero_or_exists_castSucc_succ_or_eq_last r with rfl | ⟨j, rfl⟩ | rfl
  · simp
  · simp
  · simp

private lemma splineNodeFinset_comp_perm (p : Fin κ → ℝ) (σ : Equiv.Perm (Fin κ)) :
    splineNodeFinset (p ∘ σ) = splineNodeFinset p := by
  ext q
  simp only [mem_splineNodeFinset_iff, splineFullNodes_comp_perm]
  exact ⟨fun ⟨r, hr⟩ ↦ ⟨splineNodePerm σ r, hr⟩,
    fun ⟨r, hr⟩ ↦ ⟨(splineNodePerm σ).symm r, by simpa using hr⟩⟩

/-- Permuting interior nodes `p` by `σ : Equiv.Perm (Fin κ)` leaves `splineSubdivision`
identically unchanged. -/
theorem splineSubdivision_perm (p : Fin κ → ℝ) (hp : ∀ j, p j ∈ Icc 0 1)
    (σ : Equiv.Perm (Fin κ)) :
    splineSubdivision (p ∘ σ) (fun j ↦ hp (σ j)) = splineSubdivision p hp := by
  have hset : splineNodeFinset (p ∘ σ) = splineNodeFinset p := splineNodeFinset_comp_perm p σ
  have hn : (splineSubdivision (p ∘ σ) (fun j ↦ hp (σ j))).n = (splineSubdivision p hp).n :=
    congrArg (· - 1) (congrArg Finset.card hset)
  refine IntervalSubdivision.ext_of_pts hn fun i ↦ ?_
  rw [splineSubdivision_def, splineSubdivision_def]
  simp only [Finset.orderEmbOfFin_apply, Fin.getElem_fin, Fin.val_cast, hset]

/-- Simultaneous permutation of interior nodes `p` by `σ` and interior values of `v` by
`splineNodePerm σ` leaves `splineAvgVal` unchanged at every `q : ℝ`. -/
theorem splineAvgVal_perm (v : Fin (κ + 2) → ℝ) (p : Fin κ → ℝ) (σ : Equiv.Perm (Fin κ))
    (q : ℝ) :
    splineAvgVal (v ∘ splineNodePerm σ) (p ∘ σ) q = splineAvgVal v p q := by
  have hmem : ∀ r : Fin (κ + 2),
      r ∈ splineNodeFiber (p ∘ σ) q ↔ splineNodePerm σ r ∈ splineNodeFiber p q := by
    intro r
    simp [mem_splineNodeFiber_iff]
  have hsum : (∑ r ∈ splineNodeFiber (p ∘ σ) q, v (splineNodePerm σ r)) =
      ∑ r ∈ splineNodeFiber p q, v r :=
    Finset.sum_equiv (splineNodePerm σ) hmem fun _ _ ↦ rfl
  have hcard : (splineNodeFiber (p ∘ σ) q).card = (splineNodeFiber p q).card :=
    Finset.card_equiv (splineNodePerm σ) hmem
  simp only [splineAvgVal, Function.comp_apply, hsum, hcard]

/-- Simultaneous permutation of interior nodes `p` by `σ : Equiv.Perm (Fin κ)` and interior nodal
values of `v` by `splineNodePerm σ` leaves the piecewise-linear interpolant `splineInterp`
identically unchanged. -/
theorem splineInterp_perm (v : Fin (κ + 2) → ℝ) (p : Fin κ → ℝ) (hp : ∀ j, p j ∈ Icc 0 1)
    (σ : Equiv.Perm (Fin κ)) :
    splineInterp (v ∘ splineNodePerm σ) (p ∘ σ) (fun j ↦ hp (σ j)) =
      splineInterp v p hp := by
  have havg : splineAvgVal (v ∘ splineNodePerm σ) (p ∘ σ) = splineAvgVal v p :=
    funext fun q ↦ splineAvgVal_perm v p σ q
  rw [splineInterp_def, splineInterp_def, splineSubdivision_perm p hp σ, havg]

/-! ### Grid sampling and spline reduction transformation -/

/-- Uniform sampling node `i / (n - 1)` in `[0, 1]` corresponding to grid index `i` (`0 ≤ i < n`),
matching `(i - 1) / (n - 1)` in 1-based indexing `i = 1, …, n`. -/
noncomputable def splineGridNode (n i : ℕ) : ℝ :=
  (i : ℝ) / ((n : ℝ) - 1)

/-- Explicit unfolding of `splineGridNode`. -/
theorem splineGridNode_def (n i : ℕ) :
    splineGridNode n i = (i : ℝ) / ((n : ℝ) - 1) := by
  rfl

@[simp, grind =]
theorem splineGridNode_zero (n : ℕ) :
    splineGridNode n 0 = 0 := by
  simp [splineGridNode_def]

/-- For `1 < n`, the final grid node `splineGridNode n (n - 1)` equals `1`. -/
theorem splineGridNode_pred {n : ℕ} (hn : 1 < n) :
    splineGridNode n (n - 1) = 1 := by
  have hn1 : 1 ≤ n := hn.le
  have hpos : 0 < (n : ℝ) - 1 := by
    have : (1 : ℝ) < (n : ℝ) := Nat.one_lt_cast.mpr hn
    linarith
  rw [splineGridNode_def, Nat.cast_sub hn1, Nat.cast_one, div_self hpos.ne']

/-- For `1 < n` and `i < n`, `splineGridNode n i` lies in `[0, 1]`. -/
theorem splineGridNode_mem_Icc {n i : ℕ} (hn : 1 < n) (hi : i < n) :
    splineGridNode n i ∈ Icc 0 1 := by
  have hpos : 0 < (n : ℝ) - 1 := by
    have : (1 : ℝ) < (n : ℝ) := Nat.one_lt_cast.mpr hn
    linarith
  have hle : (i : ℝ) ≤ (n : ℝ) - 1 := by
    have : i ≤ n - 1 := Nat.le_sub_one_of_lt hi
    have hcast : (i : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := Nat.cast_le.mpr this
    rwa [Nat.cast_sub hn.le, Nat.cast_one] at hcast
  exact ⟨div_nonneg (Nat.cast_nonneg i) hpos.le, (div_le_one hpos).mpr hle⟩

/-- For `1 < n`, the grid nodes `i ↦ splineGridNode n i` are strictly increasing in `i : ℕ`. -/
theorem strictMono_splineGridNode {n : ℕ} (hn : 1 < n) :
    StrictMono (splineGridNode n) := by
  intro i j hij
  have hpos : 0 < (n : ℝ) - 1 := by
    have : (1 : ℝ) < (n : ℝ) := Nat.one_lt_cast.mpr hn
    linarith
  exact div_lt_div_of_pos_right (Nat.cast_lt.mpr hij) hpos

/-- Sampled spline displacement vector `d(v, p) ∈ EuclideanSpace ℝ (Fin n)` with `i`-th coordinate
`L(i / (n - 1))`. -/
noncomputable def splineDisplacement (n : ℕ) (v : Fin (κ + 2) → ℝ) (p : Fin κ → ℝ)
    (hp : ∀ j, p j ∈ Icc 0 1) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i : Fin n ↦ splineInterp v p hp (splineGridNode n i.val)

/-- Explicit unfolding of `splineDisplacement`. -/
theorem splineDisplacement_def (n : ℕ) (v : Fin (κ + 2) → ℝ) (p : Fin κ → ℝ)
    (hp : ∀ j, p j ∈ Icc 0 1) :
    splineDisplacement n v p hp =
      WithLp.toLp 2 fun i : Fin n ↦ splineInterp v p hp (splineGridNode n i.val) := by
  rfl

/-- Coordinatewise evaluation of `splineDisplacement`. -/
theorem splineDisplacement_apply (n : ℕ) (v : Fin (κ + 2) → ℝ) (p : Fin κ → ℝ)
    (hp : ∀ j, p j ∈ Icc 0 1) (i : Fin n) :
    splineDisplacement n v p hp i = splineInterp v p hp (splineGridNode n i.val) := by
  rfl

@[simp, grind =]
theorem splineDisplacement_zero_val (n : ℕ) (p : Fin κ → ℝ) (hp : ∀ j, p j ∈ Icc 0 1) :
    splineDisplacement n 0 p hp = 0 := by
  ext i
  simp [splineDisplacement_apply]

/-- Simultaneous permutation invariance of `splineDisplacement`. -/
theorem splineDisplacement_perm (n : ℕ) (v : Fin (κ + 2) → ℝ) (p : Fin κ → ℝ)
    (hp : ∀ j, p j ∈ Icc 0 1) (σ : Equiv.Perm (Fin κ)) :
    splineDisplacement n (v ∘ splineNodePerm σ) (p ∘ σ) (fun j ↦ hp (σ j)) =
      splineDisplacement n v p hp := by
  ext i
  simp only [splineDisplacement_apply, splineInterp_perm]

/-- Linear-spline reduction transformation `𝒮_k(v, p) = x + d(v, p)` in
`EuclideanSpace ℝ (Fin n)`. -/
noncomputable def splineReductionMap {n : ℕ} (x : EuclideanSpace ℝ (Fin n))
    (v : Fin (κ + 2) → ℝ) (p : Fin κ → ℝ) (hp : ∀ j, p j ∈ Icc 0 1) :
    EuclideanSpace ℝ (Fin n) :=
  x + splineDisplacement n v p hp

/-- Explicit unfolding of `splineReductionMap`. -/
theorem splineReductionMap_def {n : ℕ} (x : EuclideanSpace ℝ (Fin n))
    (v : Fin (κ + 2) → ℝ) (p : Fin κ → ℝ) (hp : ∀ j, p j ∈ Icc 0 1) :
    splineReductionMap x v p hp = x + splineDisplacement n v p hp := by
  rfl

/-- Coordinatewise evaluation of `splineReductionMap`. -/
theorem splineReductionMap_apply {n : ℕ} (x : EuclideanSpace ℝ (Fin n))
    (v : Fin (κ + 2) → ℝ) (p : Fin κ → ℝ) (hp : ∀ j, p j ∈ Icc 0 1) (i : Fin n) :
    splineReductionMap x v p hp i =
      x i + splineInterp v p hp (splineGridNode n i.val) := by
  rfl

@[simp, grind =]
theorem splineReductionMap_zero_val {n : ℕ} (x : EuclideanSpace ℝ (Fin n))
    (p : Fin κ → ℝ) (hp : ∀ j, p j ∈ Icc 0 1) :
    splineReductionMap x 0 p hp = x := by
  simp [splineReductionMap_def]

/-- Simultaneous permutation invariance of `splineReductionMap`. -/
theorem splineReductionMap_perm {n : ℕ} (x : EuclideanSpace ℝ (Fin n))
    (v : Fin (κ + 2) → ℝ) (p : Fin κ → ℝ) (hp : ∀ j, p j ∈ Icc 0 1)
    (σ : Equiv.Perm (Fin κ)) :
    splineReductionMap x (v ∘ splineNodePerm σ) (p ∘ σ) (fun j ↦ hp (σ j)) =
      splineReductionMap x v p hp := by
  rw [splineReductionMap_def, splineReductionMap_def, splineDisplacement_perm]

/-- Bound-constrained spline-reduced squared-residual objective `‖F(𝒮_k(v, p))‖₂²`. -/
noncomputable def splineReducedObj {n m : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) (v : Fin (κ + 2) → ℝ) (p : Fin κ → ℝ)
    (hp : ∀ j, p j ∈ Icc 0 1) : ℝ :=
  ‖F (splineReductionMap x v p hp)‖ ^ 2

/-- Explicit unfolding of `splineReducedObj`. -/
theorem splineReducedObj_def {n m : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) (v : Fin (κ + 2) → ℝ) (p : Fin κ → ℝ)
    (hp : ∀ j, p j ∈ Icc 0 1) :
    splineReducedObj F x v p hp = ‖F (splineReductionMap x v p hp)‖ ^ 2 := by
  rfl

@[simp, grind =]
theorem splineReducedObj_zero_val {n m : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) (p : Fin κ → ℝ) (hp : ∀ j, p j ∈ Icc 0 1) :
    splineReducedObj F x 0 p hp = ‖F x‖ ^ 2 := by
  simp [splineReducedObj_def]

/-- `splineReducedObj` equals twice `nonlinearLeastSquaresObj F` evaluated at
`splineReductionMap x v p hp`. -/
theorem splineReducedObj_eq_two_mul_nonlinearLeastSquaresObj {n m : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) (v : Fin (κ + 2) → ℝ) (p : Fin κ → ℝ)
    (hp : ∀ j, p j ∈ Icc 0 1) :
    splineReducedObj F x v p hp =
      2 * nonlinearLeastSquaresObj F (splineReductionMap x v p hp) := by
  rw [splineReducedObj_def, two_mul_nonlinearLeastSquaresObj]

/-- Descent of `splineReducedObj` from any initial guess `(0, p₀)` is equivalent to descent of
`nonlinearLeastSquaresObj` at `splineReductionMap x v p hp` relative to `x`. -/
theorem splineReducedObj_le_zero_val_iff {n m : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) (v : Fin (κ + 2) → ℝ) (p p₀ : Fin κ → ℝ)
    (hp : ∀ j, p j ∈ Icc 0 1) (hp₀ : ∀ j, p₀ j ∈ Icc 0 1) :
    splineReducedObj F x v p hp ≤ splineReducedObj F x 0 p₀ hp₀ ↔
      nonlinearLeastSquaresObj F (splineReductionMap x v p hp) ≤
        nonlinearLeastSquaresObj F x := by
  rw [splineReducedObj_eq_two_mul_nonlinearLeastSquaresObj,
    splineReducedObj_eq_two_mul_nonlinearLeastSquaresObj, splineReductionMap_zero_val]
  exact mul_le_mul_iff_right₀ zero_lt_two

/-- Simultaneous permutation invariance of `splineReducedObj`. -/
theorem splineReducedObj_perm {n m : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) (v : Fin (κ + 2) → ℝ) (p : Fin κ → ℝ)
    (hp : ∀ j, p j ∈ Icc 0 1) (σ : Equiv.Perm (Fin κ)) :
    splineReducedObj F x (v ∘ splineNodePerm σ) (p ∘ σ) (fun j ↦ hp (σ j)) =
      splineReducedObj F x v p hp := by
  rw [splineReducedObj_def, splineReducedObj_def, splineReductionMap_perm]

/-! ### Concrete benchmark sanity checks (`κ = 2`, `n = 6`, `2κ + 2 = 6 ≤ n`) -/

private lemma splineInterp_eq_lineMap_of_orderEmbOfFin {m : ℕ}
    (v : Fin (κ + 2) → ℝ) {p : Fin κ → ℝ} (hp : ∀ j, p j ∈ Icc 0 1)
    {s : Fin (m + 2) → ℝ} (hcard : (splineNodeFinset p).card = m + 2)
    (hs_eq : s = (splineNodeFinset p).orderEmbOfFin hcard)
    (k : Fin (m + 1)) {t : ℝ} (ht : t ∈ Icc (s k.castSucc) (s k.succ)) :
    splineInterp v p hp t =
      AffineMap.lineMap (splineAvgVal v p (s k.castSucc)) (splineAvgVal v p (s k.succ))
        ((t - s k.castSucc) / (s k.succ - s k.castSucc)) := by
  have hn : (splineSubdivision p hp).n = m + 1 := by
    rw [splineSubdivision_n, hcard]
    omega
  have hk_lt : k.val < (splineSubdivision p hp).n := by
    have := k.isLt
    omega
  let i : Fin (splineSubdivision p hp).n := ⟨k.val, hk_lt⟩
  have hpts_cs : (splineSubdivision p hp).pts i.castSucc = s k.castSucc := by
    rw [splineSubdivision_def, hs_eq, Finset.orderEmbOfFin_apply, Finset.orderEmbOfFin_apply]
    rfl
  have hpts_s : (splineSubdivision p hp).pts i.succ = s k.succ := by
    rw [splineSubdivision_def, hs_eq, Finset.orderEmbOfFin_apply, Finset.orderEmbOfFin_apply]
    rfl
  have ht' : t ∈ Icc ((splineSubdivision p hp).pts i.castSucc)
      ((splineSubdivision p hp).pts i.succ) := by
    rwa [hpts_cs, hpts_s]
  rw [splineInterp_eq_lineMap v p hp i ht', hpts_cs, hpts_s]

/-- Benchmark on `κ = 2`, `n = 6` (`nRed = 2κ + 2 = 6 ≤ n`) with unsorted distinct interior nodes
`p = ![3 / 5, 1 / 5]` and values `v = ![1, 7, 3, 9]`: sorting produces `3` subintervals with nodes
`![0, 1 / 5, 3 / 5, 1]`, reorders `v_1, v_2` to `3, 7`, and yields exact sampled displacement
`![1, 3, 5, 7, 8, 9]`. -/
theorem splineDisplacement_fin6_distinct_benchmark :
    let p : Fin 2 → ℝ := ![3 / 5, 1 / 5]
    let v : Fin 4 → ℝ := ![1, 7, 3, 9]
    ∃ hp : ∀ j, p j ∈ Icc 0 1,
      (splineSubdivision p hp).n = 3 ∧
      splineDisplacement 6 v p hp = WithLp.toLp 2 ![1, 3, 5, 7, 8, 9] := by
  let p : Fin 2 → ℝ := ![3 / 5, 1 / 5]
  let v : Fin 4 → ℝ := ![1, 7, 3, 9]
  have hp : ∀ j, p j ∈ Icc 0 1 := by
    intro j
    fin_cases j <;> simp [p] <;> norm_num
  have hinj : Function.Injective (splineFullNodes p) := by
    intro r₁ r₂ h
    fin_cases r₁ <;> fin_cases r₂ <;>
      simp [splineFullNodes_def, p] at h ⊢ <;> norm_num at h
  have hcard : (splineNodeFinset p).card = 4 := by
    classical
    simpa [splineNodeFinset_def] using Finset.card_image_of_injective Finset.univ hinj
  have hn3 : (splineSubdivision p hp).n = 3 := by
    rw [splineSubdivision_n, hcard]
  let s : Fin 4 → ℝ := ![0, 1 / 5, 3 / 5, 1]
  have hs_mem : ∀ k : Fin 4, s k ∈ splineNodeFinset p := by
    intro k
    rw [mem_splineNodeFinset_iff]
    fin_cases k
    · exact ⟨0, by simp [s]⟩
    · exact ⟨2, by simp [splineFullNodes_def, p, s]⟩
    · exact ⟨1, by simp [splineFullNodes_def, p, s]⟩
    · exact ⟨3, by simp [splineFullNodes_def, s]⟩
  have hs_mono : StrictMono s := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp [s] at hab ⊢ <;> norm_num
  have hs_eq : s = (splineNodeFinset p).orderEmbOfFin hcard :=
    Finset.orderEmbOfFin_unique hcard hs_mem hs_mono
  have hv0 : splineAvgVal v p 0 = 1 := by
    simpa [v] using splineAvgVal_of_injective v hinj 0
  have hv1 : splineAvgVal v p (1 / 5) = 3 := by
    have hnode : splineFullNodes p 2 = 1 / 5 := by simp [splineFullNodes_def, p]
    rw [← hnode, splineAvgVal_of_injective v hinj 2]
    simp [v]
  have hv2 : splineAvgVal v p (3 / 5) = 7 := by
    have hnode : splineFullNodes p 1 = 3 / 5 := by simp [splineFullNodes_def, p]
    rw [← hnode, splineAvgVal_of_injective v hinj 1]
    simp [v]
  have hv3 : splineAvgVal v p 1 = 9 := by
    have hnode : splineFullNodes p 3 = 1 := by simp [splineFullNodes_def]
    rw [← hnode, splineAvgVal_of_injective v hinj 3]
    simp [v]
  refine ⟨hp, hn3, ?_⟩
  ext i
  rw [splineDisplacement_apply]
  fin_cases i
  · change splineInterp v p hp (splineGridNode 6 0) = 1
    rw [splineGridNode_zero, splineInterp_zero_eq_splineAvgVal, hv0]
  · change splineInterp v p hp (splineGridNode 6 1) = 3
    rw [splineInterp_eq_lineMap_of_orderEmbOfFin v hp hcard hs_eq 0
      (by simp [splineGridNode_def, s]; norm_num)]
    have hs0 : s (0 : Fin 3).castSucc = 0 := rfl
    have hs1 : s (0 : Fin 3).succ = 1 / 5 := rfl
    rw [hs0, hs1, hv0, hv1]
    norm_num [splineGridNode_def, AffineMap.lineMap_apply_ring']
  · change splineInterp v p hp (splineGridNode 6 2) = 5
    rw [splineInterp_eq_lineMap_of_orderEmbOfFin v hp hcard hs_eq 1
      (by simp [splineGridNode_def, s]; norm_num)]
    have hs1 : s (1 : Fin 3).castSucc = 1 / 5 := rfl
    have hs2 : s (1 : Fin 3).succ = 3 / 5 := rfl
    rw [hs1, hs2, hv1, hv2]
    norm_num [splineGridNode_def, AffineMap.lineMap_apply_ring']
  · change splineInterp v p hp (splineGridNode 6 3) = 7
    rw [splineInterp_eq_lineMap_of_orderEmbOfFin v hp hcard hs_eq 1
      (by simp [splineGridNode_def, s]; norm_num)]
    have hs1 : s (1 : Fin 3).castSucc = 1 / 5 := rfl
    have hs2 : s (1 : Fin 3).succ = 3 / 5 := rfl
    rw [hs1, hs2, hv1, hv2]
    norm_num [splineGridNode_def, AffineMap.lineMap_apply_ring']
  · change splineInterp v p hp (splineGridNode 6 4) = 8
    rw [splineInterp_eq_lineMap_of_orderEmbOfFin v hp hcard hs_eq 2
      (by simp [splineGridNode_def, s]; norm_num)]
    have hs2 : s (2 : Fin 3).castSucc = 3 / 5 := rfl
    have hs3 : s (2 : Fin 3).succ = 1 := rfl
    rw [hs2, hs3, hv2, hv3]
    norm_num [splineGridNode_def, AffineMap.lineMap_apply_ring']
  · change splineInterp v p hp (splineGridNode 6 5) = 9
    have hg : splineGridNode 6 5 = 1 := by norm_num [splineGridNode_def]
    rw [hg, splineInterp_one_eq_splineAvgVal, hv3]

/-- Benchmark on `κ = 2`, `n = 6` (`nRed = 2κ + 2 = 6 ≤ n`) with coincident interior nodes
`p 0 = p 1 = 2 / 5` and values `v = ![0, 2, 6, 7]`: deduplication collapses the subdivision to
`2` subintervals with nodes `![0, 2 / 5, 1]`, averages `v 1 = 2` and `v 2 = 6` to `4` at `2 / 5`,
and yields exact sampled displacement `![0, 2, 4, 5, 6, 7]`. -/
theorem splineDisplacement_fin6_repeated_benchmark :
    let p : Fin 2 → ℝ := ![2 / 5, 2 / 5]
    let v : Fin 4 → ℝ := ![0, 2, 6, 7]
    ∃ hp : ∀ j, p j ∈ Icc 0 1,
      p 0 = p 1 ∧
      (splineSubdivision p hp).n = 2 ∧
      splineAvgVal v p (2 / 5) = 4 ∧
      splineDisplacement 6 v p hp = WithLp.toLp 2 ![0, 2, 4, 5, 6, 7] := by
  let p : Fin 2 → ℝ := ![2 / 5, 2 / 5]
  let v : Fin 4 → ℝ := ![0, 2, 6, 7]
  have hp : ∀ j, p j ∈ Icc 0 1 := by
    intro j
    fin_cases j <;> simp [p] <;> norm_num
  let s : Fin 3 → ℝ := ![0, 2 / 5, 1]
  have hs_set : splineNodeFinset p = {0, 2 / 5, 1} := by
    ext q
    rw [mem_splineNodeFinset_iff]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨r, rfl⟩
      fin_cases r <;> simp [splineFullNodes_def, p]
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, by simp⟩
      · exact ⟨1, by simp [splineFullNodes_def, p]⟩
      · exact ⟨3, by simp [splineFullNodes_def]⟩
  have hcard : (splineNodeFinset p).card = 3 := by
    rw [hs_set, Finset.card_insert_of_notMem (by norm_num),
      Finset.card_insert_of_notMem (by norm_num), Finset.card_singleton]
  have hn2 : (splineSubdivision p hp).n = 2 := by
    rw [splineSubdivision_n, hcard]
  have hs_mem : ∀ k : Fin 3, s k ∈ splineNodeFinset p := by
    intro k
    rw [hs_set]
    fin_cases k <;> simp [s]
  have hs_mono : StrictMono s := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp [s] at hab ⊢; norm_num
  have hs_eq : s = (splineNodeFinset p).orderEmbOfFin hcard :=
    Finset.orderEmbOfFin_unique hcard hs_mem hs_mono
  have hp₀ : ∀ j, p j ∈ Ioo 0 1 := by
    intro j
    fin_cases j <;> simp [p] <;> norm_num
  have hv_avg : splineAvgVal v p (2 / 5) = 4 := by
    have hpair := splineAvgVal_pair_eq v (p := p) (r₁ := 1) (r₂ := 2) (q := 2 / 5) (by decide)
      (by simp [splineFullNodes_def, p]) (by simp [splineFullNodes_def, p])
      (fun r hr ↦ by fin_cases r <;> simp [splineFullNodes_def, p] at hr ⊢ <;> norm_num at hr)
    rw [hpair]
    simp [v]
    norm_num
  have hv0 : splineAvgVal v p 0 = 0 := by
    rw [← splineInterp_zero_eq_splineAvgVal v p hp, splineInterp_apply_zero v hp hp₀]
    simp [v]
  have hv1 : splineAvgVal v p 1 = 7 := by
    rw [← splineInterp_one_eq_splineAvgVal v p hp, splineInterp_apply_one v hp hp₀]
    simp [v]
  refine ⟨hp, rfl, hn2, hv_avg, ?_⟩
  ext i
  rw [splineDisplacement_apply]
  fin_cases i
  · change splineInterp v p hp (splineGridNode 6 0) = 0
    rw [splineGridNode_zero, splineInterp_zero_eq_splineAvgVal, hv0]
  · change splineInterp v p hp (splineGridNode 6 1) = 2
    rw [splineInterp_eq_lineMap_of_orderEmbOfFin v hp hcard hs_eq 0
      (by simp [splineGridNode_def, s]; norm_num)]
    have hs0 : s (0 : Fin 2).castSucc = 0 := rfl
    have hs1 : s (0 : Fin 2).succ = 2 / 5 := rfl
    rw [hs0, hs1, hv0, hv_avg]
    norm_num [splineGridNode_def, AffineMap.lineMap_apply_ring']
  · change splineInterp v p hp (splineGridNode 6 2) = 4
    rw [splineInterp_eq_lineMap_of_orderEmbOfFin v hp hcard hs_eq 0
      (by simp [splineGridNode_def, s]; norm_num)]
    have hs0 : s (0 : Fin 2).castSucc = 0 := rfl
    have hs1 : s (0 : Fin 2).succ = 2 / 5 := rfl
    rw [hs0, hs1, hv0, hv_avg]
    norm_num [splineGridNode_def, AffineMap.lineMap_apply_ring']
  · change splineInterp v p hp (splineGridNode 6 3) = 5
    rw [splineInterp_eq_lineMap_of_orderEmbOfFin v hp hcard hs_eq 1
      (by simp [splineGridNode_def, s]; norm_num)]
    have hs1 : s (1 : Fin 2).castSucc = 2 / 5 := rfl
    have hs2 : s (1 : Fin 2).succ = 1 := rfl
    rw [hs1, hs2, hv_avg, hv1]
    norm_num [splineGridNode_def, AffineMap.lineMap_apply_ring']
  · change splineInterp v p hp (splineGridNode 6 4) = 6
    rw [splineInterp_eq_lineMap_of_orderEmbOfFin v hp hcard hs_eq 1
      (by simp [splineGridNode_def, s]; norm_num)]
    have hs1 : s (1 : Fin 2).castSucc = 2 / 5 := rfl
    have hs2 : s (1 : Fin 2).succ = 1 := rfl
    rw [hs1, hs2, hv_avg, hv1]
    norm_num [splineGridNode_def, AffineMap.lineMap_apply_ring']
  · change splineInterp v p hp (splineGridNode 6 5) = 7
    have hg : splineGridNode 6 5 = 1 := by norm_num [splineGridNode_def]
    rw [hg, splineInterp_one_eq_splineAvgVal, hv1]

end SplineReduction

end Papers.arxiv_2104_02823

end
