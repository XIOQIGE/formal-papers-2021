module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shen Peng, Gianpiero Canessa, David Ek,
   Anders Forsgren, "Quasi-Newton methods for minimizing a quadratic function subject to
   uncertainty", arXiv:2109.00072, https://arxiv.org/abs/2109.00072, DOI:
   https://doi.org/10.1007/s10589-025-00661-4. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.ConjugateGradient
public import PaperLib.Optimization.FirstOrder.ExactLineSearch
public import Mathlib.Analysis.Calculus.Gradient.Basic

import Mathlib.Analysis.Convex.StrictConvexSpace

/-!
# Quadratic Minimization, Exact Line Search, and Affine Krylov Orthogonality

Formalization of Section 1 (`\label{sec-intro}`, lines 85--118) of Shen Peng, Gianpiero Canessa,
David Ek, and Anders Forsgren, *Quasi-Newton methods for minimizing a quadratic function subject to
uncertainty* (`arXiv:2109.00072`), under standard Lean axioms.

## Main declarations

- **Rank-one outer product on `EuclideanSpace ℝ ι`**:
  `outerProd`, `outerProd_smul_left`, `outerProd_smul_right`, `transpose_outerProd`,
  `isSymm_outerProd_self`, `isHermitian_outerProd_self`, `posSemidef_outerProd_self`,
  `toEuclideanLin_outerProd_apply`, `mul_outerProd`, `outerProd_mul`,
  `inner_toEuclideanLin_outerProd_self`.
- **Strictly convex quadratic objective and gradient**:
  `quadraticObj`, `quadraticGrad`, `quadraticObj_eq_dotProduct`, `ofLp_quadraticGrad`,
  `quadraticObj_add`, `hasGradientAt_quadraticObj`,
  `quadraticObj_sub_min_eq_energyNorm_sq`, `strictConvexOn_quadraticObj`,
  `isMinOn_quadraticObj_univ_iff`, `quadraticGrad_eq_zero_iff`,
  `existsUnique_isMinOn_quadraticObj_univ`.
- **Exact line search (`(1.1)`)**:
  `quadraticExactStep`, `quadraticGrad_add_smul`, `isExactLineSearchStep_quadraticObj_iff`,
  `inner_quadraticGrad_add_smul_eq_zero_iff`, `quadraticExactStep_pos`,
  `quadraticObj_add_quadraticExactStep_lt`.
- **Affine Krylov subspace minimization and Petrov--Galerkin orthogonality**:
  `krylovSubspace_toEuclideanLin_neg`, `isMinOn_quadraticObj_affineKrylov_iff`,
  `orthog_affineKrylov_iff_eq_cgIterate`, `existsUnique_isMinOn_quadraticObj_affineKrylov`.

## Source correspondence

Anchored to `sqn.tex`, Section 1:
- Quadratic objective $q(x) = \frac{1}{2} x^{\mathsf{T}} H x + c^{\mathsf{T}} x + d$ and gradient
  $g(x) = H x + c$ (`lines 87–96`): `quadraticObj`, `quadraticGrad`, `quadraticObj_add`,
  `hasGradientAt_quadraticObj`, `strictConvexOn_quadraticObj`, `isMinOn_quadraticObj_univ_iff`,
  `quadraticGrad_eq_zero_iff`, `existsUnique_isMinOn_quadraticObj_univ`.
- Affine Krylov subspace minimization and Petrov--Galerkin residual orthogonality (`lines 97–107`):
  `krylovSubspace_toEuclideanLin_neg`, `isMinOn_quadraticObj_affineKrylov_iff`,
  `orthog_affineKrylov_iff_eq_cgIterate`, `existsUnique_isMinOn_quadraticObj_affineKrylov`.
- Exact line search `\label{eqn-exactlinesearch}` (`(1.1)`, `lines 111–118`):
  `quadraticExactStep`, `isExactLineSearchStep_quadraticObj_iff`,
  `inner_quadraticGrad_add_smul_eq_zero_iff`, `quadraticExactStep_pos`,
  `quadraticObj_add_quadraticExactStep_lt`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped InnerProductSpace Matrix
open Optimization

namespace Papers.arxiv_2109_00072

/-! ### Rank-one outer product on `EuclideanSpace ℝ ι` -/

section OuterProd

variable {ι : Type*}

/-- Rank-one outer product $u v^{\mathsf{T}} \in M_\iota(\mathbb{R})$ of two Euclidean vectors
`u, v : EuclideanSpace ℝ ι`. -/
noncomputable def outerProd (u v : EuclideanSpace ℝ ι) : Matrix ι ι ℝ :=
  Matrix.vecMulVec u.ofLp v.ofLp

/-- Definitional unfolding of `outerProd`. -/
theorem outerProd_def (u v : EuclideanSpace ℝ ι) :
    outerProd u v = Matrix.vecMulVec u.ofLp v.ofLp := rfl

@[simp, grind =]
theorem outerProd_apply (u v : EuclideanSpace ℝ ι) (i j : ι) :
    outerProd u v i j = u.ofLp i * v.ofLp j := rfl

@[simp, grind =]
theorem outerProd_zero_left (v : EuclideanSpace ℝ ι) : outerProd 0 v = 0 := by
  ext i j; simp

@[simp, grind =]
theorem outerProd_zero_right (u : EuclideanSpace ℝ ι) : outerProd u 0 = 0 := by
  ext i j; simp

/-- Left scalar homogeneity of `outerProd`. -/
theorem outerProd_smul_left (a : ℝ) (u v : EuclideanSpace ℝ ι) :
    outerProd (a • u) v = a • outerProd u v := by
  ext i j; simp [mul_assoc]

/-- Right scalar homogeneity of `outerProd`. -/
theorem outerProd_smul_right (a : ℝ) (u v : EuclideanSpace ℝ ι) :
    outerProd u (a • v) = a • outerProd u v := by
  ext i j; simp [mul_left_comm]

@[simp, grind =]
theorem outerProd_neg_left (u v : EuclideanSpace ℝ ι) :
    outerProd (-u) v = -outerProd u v := by
  ext i j; simp

@[simp, grind =]
theorem outerProd_neg_right (u v : EuclideanSpace ℝ ι) :
    outerProd u (-v) = -outerProd u v := by
  ext i j; simp

/-- The transpose of `outerProd u v` swaps `u` and `v`. -/
theorem transpose_outerProd (u v : EuclideanSpace ℝ ι) :
    (outerProd u v)ᵀ = outerProd v u := by
  ext i j; simp [mul_comm]

/-- Any symmetric rank-one outer product `outerProd u u` is a symmetric matrix. -/
theorem isSymm_outerProd_self (u : EuclideanSpace ℝ ι) : (outerProd u u).IsSymm :=
  Matrix.IsSymm.ext fun i j ↦ by simp [mul_comm]

/-- Any rank-one outer product `outerProd u u` is Hermitian over `ℝ`. -/
theorem isHermitian_outerProd_self (u : EuclideanSpace ℝ ι) : (outerProd u u).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_outerProd_self u)

/-- Every symmetric rank-one outer product `outerProd u u` is positive semidefinite. -/
theorem posSemidef_outerProd_self (u : EuclideanSpace ℝ ι) : (outerProd u u).PosSemidef := by
  refine ⟨isHermitian_outerProd_self u, fun x ↦ ?_⟩
  have hsum : (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * outerProd u u i j * xj) =
      (x.sum fun i xi ↦ xi * u.ofLp i) ^ 2 := by
    simp only [Finsupp.sum, star_trivial, outerProd_apply, sq, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsum]
  exact sq_nonneg _

end OuterProd

section OuterProdEuclidean

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma inner_euclideanSpace_eq_dotProduct {κ : Type*} [Fintype κ]
    (u v : EuclideanSpace ℝ κ) : ⟪u, v⟫_ℝ = u.ofLp ⬝ᵥ v.ofLp := by
  rw [PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial, dotProduct, mul_comm]

@[simp, grind =]
theorem toEuclideanLin_outerProd_apply (u v w : EuclideanSpace ℝ ι) :
    (outerProd u v).toEuclideanLin w = ⟪v, w⟫_ℝ • u := by
  apply WithLp.ofLp_injective 2
  ext i
  rw [inner_euclideanSpace_eq_dotProduct]
  change ((outerProd u v) *ᵥ w.ofLp) i = (v.ofLp ⬝ᵥ w.ofLp) * u.ofLp i
  rw [outerProd_def, Matrix.vecMulVec_mulVec, op_smul_eq_smul]
  rfl

/-- Left matrix multiplication into `outerProd`: $A (u v^{\mathsf{T}}) = (A u) v^{\mathsf{T}}$. -/
theorem mul_outerProd (A : Matrix ι ι ℝ) (u v : EuclideanSpace ℝ ι) :
    A * outerProd u v = outerProd (A.toEuclideanLin u) v := by
  ext i j
  simp only [Matrix.mul_apply, outerProd_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- Right matrix multiplication out of `outerProd`:
$(u v^{\mathsf{T}}) A = u (A^{\mathsf{T}} v)^{\mathsf{T}}$. -/
theorem outerProd_mul (u v : EuclideanSpace ℝ ι) (A : Matrix ι ι ℝ) :
    outerProd u v * A = outerProd u (Aᵀ.toEuclideanLin v) := by
  ext i j
  simp only [Matrix.mul_apply, outerProd_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    Matrix.transpose_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- Quadratic-form identity $\langle x, (u u^{\mathsf{T}}) x \rangle = \langle u, x \rangle^2$. -/
theorem inner_toEuclideanLin_outerProd_self (u x : EuclideanSpace ℝ ι) :
    ⟪x, (outerProd u u).toEuclideanLin x⟫_ℝ = ⟪u, x⟫_ℝ ^ 2 := by
  rw [toEuclideanLin_outerProd_apply, inner_smul_right, real_inner_comm x u, sq]

end OuterProdEuclidean

/-! ### Strictly convex quadratic objective and gradient -/

section Quadratic

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma inv_toEuclideanLin_apply {A : Matrix ι ι ℝ} (hA : IsUnit A)
    (v : EuclideanSpace ℝ ι) :
    A⁻¹.toEuclideanLin (A.toEuclideanLin v) = v ∧
      A.toEuclideanLin (A⁻¹.toEuclideanLin v) = v := by
  have hdet : IsUnit A.det := A.isUnit_iff_isUnit_det.mp hA
  exact ⟨by simp only [Matrix.toEuclideanLin, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
      Matrix.nonsing_inv_mul A hdet, Matrix.toLpLin_one, LinearMap.id_apply],
    by simp only [Matrix.toEuclideanLin, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
      Matrix.mul_nonsing_inv A hdet, Matrix.toLpLin_one, LinearMap.id_apply]⟩

/-- Quadratic objective $q(x) = \frac{1}{2} \langle x, H x \rangle + \langle c, x \rangle + d$
on `EuclideanSpace ℝ ι`. -/
noncomputable def quadraticObj (H : Matrix ι ι ℝ) (c : EuclideanSpace ℝ ι) (d : ℝ)
    (x : EuclideanSpace ℝ ι) : ℝ :=
  (1 / 2 : ℝ) * ⟪x, H.toEuclideanLin x⟫_ℝ + ⟪c, x⟫_ℝ + d

/-- Definitional unfolding of `quadraticObj`. -/
theorem quadraticObj_def (H : Matrix ι ι ℝ) (c : EuclideanSpace ℝ ι) (d : ℝ)
    (x : EuclideanSpace ℝ ι) :
    quadraticObj H c d x = (1 / 2 : ℝ) * ⟪x, H.toEuclideanLin x⟫_ℝ + ⟪c, x⟫_ℝ + d := rfl

@[simp, grind =]
theorem quadraticObj_zero (H : Matrix ι ι ℝ) (c : EuclideanSpace ℝ ι) (d : ℝ) :
    quadraticObj H c d 0 = d := by
  simp [quadraticObj_def]

/-- Gradient vector $g(x) = H x + c$ of `quadraticObj` for symmetric `H`. -/
noncomputable def quadraticGrad (H : Matrix ι ι ℝ) (c x : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι :=
  H.toEuclideanLin x + c

/-- Definitional unfolding of `quadraticGrad`. -/
theorem quadraticGrad_def (H : Matrix ι ι ℝ) (c x : EuclideanSpace ℝ ι) :
    quadraticGrad H c x = H.toEuclideanLin x + c := rfl

@[simp, grind =]
theorem quadraticGrad_zero (H : Matrix ι ι ℝ) (c : EuclideanSpace ℝ ι) :
    quadraticGrad H c 0 = c := by
  simp [quadraticGrad_def]

private lemma inner_toEuclideanLin_eq_dotProduct (H : Matrix ι ι ℝ) (x y : EuclideanSpace ℝ ι) :
    ⟪x, H.toEuclideanLin y⟫_ℝ = x.ofLp ⬝ᵥ (H *ᵥ y.ofLp) := by
  rw [inner_euclideanSpace_eq_dotProduct]
  rfl

/-- Coordinate `dotProduct` / `mulVec` representation of `quadraticObj`. -/
theorem quadraticObj_eq_dotProduct (H : Matrix ι ι ℝ) (c : EuclideanSpace ℝ ι) (d : ℝ)
    (x : EuclideanSpace ℝ ι) :
    quadraticObj H c d x =
      (1 / 2 : ℝ) * (x.ofLp ⬝ᵥ (H *ᵥ x.ofLp)) + (c.ofLp ⬝ᵥ x.ofLp) + d := by
  rw [quadraticObj_def, inner_toEuclideanLin_eq_dotProduct, inner_euclideanSpace_eq_dotProduct]

@[simp, grind =]
theorem ofLp_quadraticGrad (H : Matrix ι ι ℝ) (c x : EuclideanSpace ℝ ι) :
    (quadraticGrad H c x).ofLp = H *ᵥ x.ofLp + c.ofLp := by
  simp [quadraticGrad_def]

private lemma inner_toEuclideanLin_left {H : Matrix ι ι ℝ} (hH : H.IsSymm)
    (x y : EuclideanSpace ℝ ι) :
    ⟪H.toEuclideanLin x, y⟫_ℝ = ⟪x, H.toEuclideanLin y⟫_ℝ := by
  have hHerm : H.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hH
  rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hHerm.eq]

private lemma inner_toEuclideanLin_symm {H : Matrix ι ι ℝ} (hH : H.IsSymm)
    (x y : EuclideanSpace ℝ ι) :
    ⟪x, H.toEuclideanLin y⟫_ℝ = ⟪y, H.toEuclideanLin x⟫_ℝ := by
  rw [← inner_toEuclideanLin_left hH, real_inner_comm]

/-- Exact second-order Taylor expansion of `quadraticObj` for symmetric `H`:
$q(x + v) = q(x) + \langle H x + c, v \rangle + \frac{1}{2} \langle v, H v \rangle$. -/
theorem quadraticObj_add {H : Matrix ι ι ℝ} (hH : H.IsSymm) (c : EuclideanSpace ℝ ι) (d : ℝ)
    (x v : EuclideanSpace ℝ ι) :
    quadraticObj H c d (x + v) =
      quadraticObj H c d x + ⟪quadraticGrad H c x, v⟫_ℝ +
        (1 / 2 : ℝ) * ⟪v, H.toEuclideanLin v⟫_ℝ := by
  rw [quadraticObj_def, quadraticObj_def, quadraticGrad_def, map_add,
    inner_add_left, inner_add_right, inner_add_right, inner_add_right, inner_add_left,
    inner_toEuclideanLin_symm hH v x, ← inner_toEuclideanLin_left hH x v]
  ring

/-- For symmetric `H`, `quadraticObj H c d` has Euclidean gradient `quadraticGrad H c x` at `x`. -/
theorem hasGradientAt_quadraticObj {H : Matrix ι ι ℝ} (hH : H.IsSymm) (c : EuclideanSpace ℝ ι)
    (d : ℝ) (x : EuclideanSpace ℝ ι) :
    HasGradientAt (quadraticObj H c d) (quadraticGrad H c x) x := by
  rw [hasGradientAt_iff_hasFDerivAt, hasFDerivAt_iff_isLittleO_nhds_zero]
  let L : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι := H.toEuclideanLin.toContinuousLinearMap
  have hrem : (fun v ↦ quadraticObj H c d (x + v) - quadraticObj H c d x -
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι) (quadraticGrad H c x)) v) =
      fun v ↦ (1 / 2 : ℝ) * ⟪v, L v⟫_ℝ := by
    ext v
    rw [quadraticObj_add hH c d x v, InnerProductSpace.toDual_apply_apply]
    change _ = (1 / 2 : ℝ) * ⟪v, H.toEuclideanLin v⟫_ℝ
    ring
  rw [hrem]
  refine Asymptotics.isLittleO_iff.mpr fun ε hε ↦ ?_
  have hδ : 0 < ε / ((1 / 2 : ℝ) * ‖L‖ + 1) := div_pos hε (by positivity)
  filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ ι) hδ] with v hv
  rw [mem_ball_zero_iff] at hv
  have hbound : ‖(1 / 2 : ℝ) * ⟪v, L v⟫_ℝ‖ ≤ ((1 / 2 : ℝ) * ‖L‖) * ‖v‖ * ‖v‖ := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    calc (1 / 2 : ℝ) * |⟪v, L v⟫_ℝ|
        ≤ (1 / 2 : ℝ) * (‖v‖ * ‖L v‖) :=
          mul_le_mul_of_nonneg_left (abs_real_inner_le_norm v (L v)) (by positivity)
      _ ≤ (1 / 2 : ℝ) * (‖v‖ * (‖L‖ * ‖v‖)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (L.le_opNorm v) (norm_nonneg v)) (by positivity)
      _ = ((1 / 2 : ℝ) * ‖L‖) * ‖v‖ * ‖v‖ := by ring
  calc ‖(1 / 2 : ℝ) * ⟪v, L v⟫_ℝ‖
      ≤ ((1 / 2 : ℝ) * ‖L‖) * ‖v‖ * ‖v‖ := hbound
    _ ≤ ((1 / 2 : ℝ) * ‖L‖ + 1) * ‖v‖ * ‖v‖ := by gcongr; linarith
    _ ≤ ((1 / 2 : ℝ) * ‖L‖ + 1) * (ε / ((1 / 2 : ℝ) * ‖L‖ + 1)) * ‖v‖ := by gcongr
    _ = ε * ‖v‖ := by rw [mul_div_cancel₀ _ (by positivity)]

private lemma inner_toEuclideanLin_nonneg {H : Matrix ι ι ℝ} (hH : H.PosSemidef)
    (v : EuclideanSpace ℝ ι) : 0 ≤ ⟪v, H.toEuclideanLin v⟫_ℝ := by
  rw [inner_toEuclideanLin_eq_dotProduct]
  simpa only [star_trivial] using hH.dotProduct_mulVec_nonneg v.ofLp

private lemma inner_toEuclideanLin_pos {H : Matrix ι ι ℝ} (hH : H.PosDef)
    {v : EuclideanSpace ℝ ι} (hv : v ≠ 0) : 0 < ⟪v, H.toEuclideanLin v⟫_ℝ := by
  have hv_lp : v.ofLp ≠ 0 := fun h ↦ hv (WithLp.ofLp_injective 2 h)
  rw [inner_toEuclideanLin_eq_dotProduct]
  simpa only [star_trivial] using hH.dotProduct_mulVec_pos hv_lp

/-- Strict convexity of `quadraticObj H c d` on `Set.univ` for positive definite `H`. -/
theorem strictConvexOn_quadraticObj {H : Matrix ι ι ℝ} (hH : H.PosDef)
    (c : EuclideanSpace ℝ ι) (d : ℝ) :
    StrictConvexOn ℝ Set.univ (quadraticObj H c d) := by
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  have hpos : 0 < ⟪x - y, H.toEuclideanLin (x - y)⟫_ℝ :=
    inner_toEuclideanLin_pos hH (sub_ne_zero.mpr hxy)
  have hid : a * quadraticObj H c d x + b * quadraticObj H c d y -
      quadraticObj H c d (a • x + b • y) =
      (1 / 2 : ℝ) * a * b * ⟪x - y, H.toEuclideanLin (x - y)⟫_ℝ := by
    have hb_eq : b = 1 - a := by linarith
    simp only [hb_eq, quadraticObj_def, map_add, map_smul, map_sub,
      inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
      inner_smul_left, inner_smul_right, RCLike.conj_to_real,
      inner_toEuclideanLin_symm hH.isHermitian.isSymm y x]
    ring
  have hrhs_pos : 0 < (1 / 2 : ℝ) * a * b * ⟪x - y, H.toEuclideanLin (x - y)⟫_ℝ := by positivity
  simp only [smul_eq_mul]
  linarith

/-- For positive definite `H`, solving $H x + c = 0$ is equivalent to $x = -H^{-1} c$. -/
theorem quadraticGrad_eq_zero_iff {H : Matrix ι ι ℝ} (hH : H.PosDef)
    {c x : EuclideanSpace ℝ ι} :
    quadraticGrad H c x = 0 ↔ x = -H⁻¹.toEuclideanLin c := by
  rw [quadraticGrad_def, add_eq_zero_iff_eq_neg]
  constructor
  · intro hx
    calc x = H⁻¹.toEuclideanLin (H.toEuclideanLin x) :=
          (inv_toEuclideanLin_apply hH.isUnit x).1.symm
      _ = H⁻¹.toEuclideanLin (-c) := by rw [hx]
      _ = -H⁻¹.toEuclideanLin c := map_neg H⁻¹.toEuclideanLin c
  · rintro rfl
    rw [map_neg, (inv_toEuclideanLin_apply hH.isUnit c).2]

/-- Energy-norm completion-of-squares identity around $x_* = -H^{-1} c$:
$q(x) - q(-H^{-1} c) = \frac{1}{2} \|x - (-H^{-1} c)\|_H^2$. -/
theorem quadraticObj_sub_min_eq_energyNorm_sq {H : Matrix ι ι ℝ} (hH : H.PosDef)
    (c : EuclideanSpace ℝ ι) (d : ℝ) (x : EuclideanSpace ℝ ι) :
    quadraticObj H c d x - quadraticObj H c d (-H⁻¹.toEuclideanLin c) =
      (1 / 2 : ℝ) * H.energyNorm (x - (-H⁻¹.toEuclideanLin c)) ^ 2 := by
  let x_star := -H⁻¹.toEuclideanLin c
  have hg_star : quadraticGrad H c x_star = 0 := (quadraticGrad_eq_zero_iff hH).mpr rfl
  have hexp := quadraticObj_add hH.isHermitian.isSymm c d x_star (x - x_star)
  rw [show x_star + (x - x_star) = x by abel, hg_star, inner_zero_left, add_zero] at hexp
  have hsq : H.energyNorm (x - x_star) ^ 2 =
      ⟪x - x_star, H.toEuclideanLin (x - x_star)⟫_ℝ := by
    rw [Matrix.energyNorm_def, RCLike.re_to_real,
      Real.sq_sqrt (inner_toEuclideanLin_nonneg hH.posSemidef _)]
  change quadraticObj H c d x - quadraticObj H c d x_star =
    (1 / 2 : ℝ) * H.energyNorm (x - x_star) ^ 2
  rw [hsq]
  linarith

/-- Global minimization of `quadraticObj H c d` is equivalent to stationarity $H x + c = 0$
for positive definite `H`. -/
theorem isMinOn_quadraticObj_univ_iff {H : Matrix ι ι ℝ} (hH : H.PosDef)
    {c : EuclideanSpace ℝ ι} {d : ℝ} {x : EuclideanSpace ℝ ι} :
    IsMinOn (quadraticObj H c d) Set.univ x ↔ quadraticGrad H c x = 0 := by
  rw [quadraticGrad_eq_zero_iff hH]
  let x_star := -H⁻¹.toEuclideanLin c
  constructor
  · intro hmin
    have hle : quadraticObj H c d x ≤ quadraticObj H c d x_star := hmin (Set.mem_univ x_star)
    have hid := quadraticObj_sub_min_eq_energyNorm_sq hH c d x
    have hsq_le : H.energyNorm (x - x_star) ^ 2 ≤ 0 := by
      change quadraticObj H c d x - quadraticObj H c d x_star =
        (1 / 2 : ℝ) * H.energyNorm (x - x_star) ^ 2 at hid
      linarith
    exact sub_eq_zero.mp ((Matrix.energyNorm_eq_zero_iff hH).mp
      (sq_eq_zero_iff.mp (le_antisymm hsq_le (sq_nonneg _))))
  · rintro rfl y _
    change quadraticObj H c d x_star ≤ quadraticObj H c d y
    have hid := quadraticObj_sub_min_eq_energyNorm_sq hH c d y
    change quadraticObj H c d y - quadraticObj H c d x_star =
      (1 / 2 : ℝ) * H.energyNorm (y - x_star) ^ 2 at hid
    linarith [sq_nonneg (H.energyNorm (y - x_star))]

/-- Existence and uniqueness of the global minimizer of `quadraticObj H c d` on `Set.univ`
for positive definite `H`. -/
theorem existsUnique_isMinOn_quadraticObj_univ {H : Matrix ι ι ℝ} (hH : H.PosDef)
    (c : EuclideanSpace ℝ ι) (d : ℝ) :
    ∃! x : EuclideanSpace ℝ ι, IsMinOn (quadraticObj H c d) Set.univ x :=
  ⟨-H⁻¹.toEuclideanLin c,
    (isMinOn_quadraticObj_univ_iff hH).mpr ((quadraticGrad_eq_zero_iff hH).mpr rfl),
    fun _ hy ↦ (quadraticGrad_eq_zero_iff hH).mp ((isMinOn_quadraticObj_univ_iff hH).mp hy)⟩

/-! ### Exact line search (`(1.1)`) -/

/-- Affine evolution of `quadraticGrad` along a search ray $x + \alpha p$. -/
theorem quadraticGrad_add_smul (H : Matrix ι ι ℝ) (c x p : EuclideanSpace ℝ ι) (α : ℝ) :
    quadraticGrad H c (x + α • p) = quadraticGrad H c x + α • H.toEuclideanLin p := by
  rw [quadraticGrad_def, quadraticGrad_def, map_add, map_smul]
  abel

/-- Exact line-search step length $\alpha = -\frac{\langle g, p \rangle}{\langle p, H p \rangle}$
(`\label{eqn-exactlinesearch}`, `(1.1)`). -/
noncomputable def quadraticExactStep (H : Matrix ι ι ℝ) (g p : EuclideanSpace ℝ ι) : ℝ :=
  -⟪g, p⟫_ℝ / ⟪p, H.toEuclideanLin p⟫_ℝ

/-- Definitional unfolding of `quadraticExactStep`. -/
theorem quadraticExactStep_def (H : Matrix ι ι ℝ) (g p : EuclideanSpace ℝ ι) :
    quadraticExactStep H g p = -⟪g, p⟫_ℝ / ⟪p, H.toEuclideanLin p⟫_ℝ := rfl

@[simp, grind =]
theorem quadraticExactStep_zero_left (H : Matrix ι ι ℝ) (p : EuclideanSpace ℝ ι) :
    quadraticExactStep H 0 p = 0 := by
  simp [quadraticExactStep_def]

@[simp, grind =]
theorem quadraticExactStep_zero_right (H : Matrix ι ι ℝ) (g : EuclideanSpace ℝ ι) :
    quadraticExactStep H g 0 = 0 := by
  simp [quadraticExactStep_def]

private lemma quadraticObj_line_eq {H : Matrix ι ι ℝ} (hH : H.IsSymm) (c : EuclideanSpace ℝ ι)
    (d : ℝ) (x p : EuclideanSpace ℝ ι) (α : ℝ) :
    quadraticObj H c d (x + α • p) =
      ((1 / 2 : ℝ) * ⟪p, H.toEuclideanLin p⟫_ℝ) * α ^ 2 +
        ⟪quadraticGrad H c x, p⟫_ℝ * α + quadraticObj H c d x := by
  rw [quadraticObj_add hH c d x (α • p), inner_smul_right, map_smul, inner_smul_left,
    inner_smul_right, RCLike.conj_to_real]
  ring

/-- For $H > 0$ and $p \ne 0$, $\alpha$ is a global exact line-search minimizer of
$\alpha \mapsto q(x + \alpha p)$ if and only if
$\alpha = \mathrm{quadraticExactStep}\ H\ (H x + c)\ p$. -/
theorem isExactLineSearchStep_quadraticObj_iff {H : Matrix ι ι ℝ} (hH : H.PosDef)
    (c : EuclideanSpace ℝ ι) (d : ℝ) (x : EuclideanSpace ℝ ι) {p : EuclideanSpace ℝ ι}
    (hp : p ≠ 0) {α : ℝ} :
    IsExactLineSearchStep (fun t ↦ quadraticObj H c d (x + t • p)) α ↔
      α = quadraticExactStep H (quadraticGrad H c x) p := by
  have hpHp : 0 < ⟪p, H.toEuclideanLin p⟫_ℝ := inner_toEuclideanLin_pos hH hp
  let α_opt := quadraticExactStep H (quadraticGrad H c x) p
  have hsq : ∀ t : ℝ, quadraticObj H c d (x + t • p) - quadraticObj H c d (x + α_opt • p) =
      (1 / 2 : ℝ) * ⟪p, H.toEuclideanLin p⟫_ℝ * (t - α_opt) ^ 2 := fun t ↦ by
    rw [quadraticObj_line_eq hH.isHermitian.isSymm c d x p t,
      quadraticObj_line_eq hH.isHermitian.isSymm c d x p α_opt]
    simp only [α_opt, quadraticExactStep_def]
    field_simp [hpHp.ne']
    ring
  rw [isExactLineSearchStep_iff]
  constructor
  · intro hmin
    have hle := hmin α_opt
    have hnonpos : (1 / 2 : ℝ) * ⟪p, H.toEuclideanLin p⟫_ℝ * (α - α_opt) ^ 2 ≤ 0 := by
      linarith [hsq α]
    have hsq_le : (α - α_opt) ^ 2 ≤ 0 :=
      nonpos_of_mul_nonpos_right hnonpos (by positivity)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq_le (sq_nonneg _)))
  · rintro rfl t
    have hnonneg : 0 ≤ (1 / 2 : ℝ) * ⟪p, H.toEuclideanLin p⟫_ℝ * (t - α_opt) ^ 2 := by positivity
    linarith [hsq t]

/-- Directional gradient orthogonality characterization of exact line search: for $H > 0$ and
$p \ne 0$, $\langle \nabla q(x + \alpha p), p \rangle = 0$ if and only if
$\alpha = \mathrm{quadraticExactStep}\ H\ (H x + c)\ p$. -/
theorem inner_quadraticGrad_add_smul_eq_zero_iff {H : Matrix ι ι ℝ} (hH : H.PosDef)
    (c x : EuclideanSpace ℝ ι) {p : EuclideanSpace ℝ ι} (hp : p ≠ 0) {α : ℝ} :
    ⟪quadraticGrad H c (x + α • p), p⟫_ℝ = 0 ↔
      α = quadraticExactStep H (quadraticGrad H c x) p := by
  have hpHp : 0 < ⟪p, H.toEuclideanLin p⟫_ℝ := inner_toEuclideanLin_pos hH hp
  rw [quadraticGrad_add_smul, inner_add_left, inner_smul_left, RCLike.conj_to_real,
    inner_toEuclideanLin_left hH.isHermitian.isSymm p p, quadraticExactStep_def]
  constructor
  · intro h
    apply eq_div_of_mul_eq hpHp.ne'
    linarith
  · rintro rfl
    field_simp [hpHp.ne']
    ring

/-- Strict positivity of `quadraticExactStep H g p` along any descent direction satisfying
$\langle g, p \rangle < 0$ ($H > 0$). -/
theorem quadraticExactStep_pos {H : Matrix ι ι ℝ} (hH : H.PosDef) {g p : EuclideanSpace ℝ ι}
    (hgp : ⟪g, p⟫_ℝ < 0) : 0 < quadraticExactStep H g p := by
  have hp : p ≠ 0 := by rintro rfl; simp at hgp
  rw [quadraticExactStep_def]
  exact div_pos (neg_pos.mpr hgp) (inner_toEuclideanLin_pos hH hp)

/-- Strict objective decrease of exact line search along any descent direction satisfying
$\langle \nabla q(x), p \rangle < 0$ ($H > 0$). -/
theorem quadraticObj_add_quadraticExactStep_lt {H : Matrix ι ι ℝ} (hH : H.PosDef)
    (c : EuclideanSpace ℝ ι) (d : ℝ) {x p : EuclideanSpace ℝ ι}
    (hgp : ⟪quadraticGrad H c x, p⟫_ℝ < 0) :
    quadraticObj H c d (x + quadraticExactStep H (quadraticGrad H c x) p • p) <
      quadraticObj H c d x := by
  have hp : p ≠ 0 := by rintro rfl; simp at hgp
  have hpHp : 0 < ⟪p, H.toEuclideanLin p⟫_ℝ := inner_toEuclideanLin_pos hH hp
  rw [quadraticObj_line_eq hH.isHermitian.isSymm c d x p
    (quadraticExactStep H (quadraticGrad H c x) p)]
  have hval : ((1 / 2 : ℝ) * ⟪p, H.toEuclideanLin p⟫_ℝ) *
        quadraticExactStep H (quadraticGrad H c x) p ^ 2 +
      ⟪quadraticGrad H c x, p⟫_ℝ * quadraticExactStep H (quadraticGrad H c x) p =
      -(⟪quadraticGrad H c x, p⟫_ℝ ^ 2 / (2 * ⟪p, H.toEuclideanLin p⟫_ℝ)) := by
    rw [quadraticExactStep_def]
    field_simp [hpHp.ne']
    ring
  rw [hval]
  have hdec_pos : 0 < ⟪quadraticGrad H c x, p⟫_ℝ ^ 2 / (2 * ⟪p, H.toEuclideanLin p⟫_ℝ) :=
    div_pos (sq_pos_of_ne_zero hgp.ne) (by positivity)
  linarith

/-! ### Krylov subspace minimization and Petrov--Galerkin orthogonality -/

private lemma krylovSubspace_neg_le {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (f : Module.End R M) (v : M) (k : ℕ) :
    Module.End.krylovSubspace f (-v) k ≤ Module.End.krylovSubspace f v k := by
  rw [Module.End.krylovSubspace_def, Submodule.span_le]
  rintro _ ⟨j, hj, rfl⟩
  change (f ^ j) (-v) ∈ f.krylovSubspace v k
  rw [map_neg]
  exact Submodule.neg_mem _ (f.pow_apply_mem_krylovSubspace v hj)

/-- Negation invariance $\mathcal{K}_k(H, -v) = \mathcal{K}_k(H, v)$ of the order-$k$ Krylov
subspace for `H.toEuclideanLin`. -/
theorem krylovSubspace_toEuclideanLin_neg (H : Matrix ι ι ℝ) (v : EuclideanSpace ℝ ι) (k : ℕ) :
    Module.End.krylovSubspace H.toEuclideanLin (-v) k =
      Module.End.krylovSubspace H.toEuclideanLin v k :=
  le_antisymm (krylovSubspace_neg_le H.toEuclideanLin v k)
    (by simpa only [neg_neg] using krylovSubspace_neg_le H.toEuclideanLin (-v) k)

private lemma neg_sub_toEuclideanLin_eq_neg_quadraticGrad (H : Matrix ι ι ℝ)
    (c x : EuclideanSpace ℝ ι) :
    -c - H.toEuclideanLin x = -quadraticGrad H c x := by
  rw [quadraticGrad_def]; abel

private lemma quadraticObj_le_iff_energyNorm_le {H : Matrix ι ι ℝ} (hH : H.PosDef)
    (c : EuclideanSpace ℝ ι) (d : ℝ) (x y : EuclideanSpace ℝ ι) :
    quadraticObj H c d x ≤ quadraticObj H c d y ↔
      H.energyNorm (x - H⁻¹.toEuclideanLin (-c)) ≤
        H.energyNorm (y - H⁻¹.toEuclideanLin (-c)) := by
  rw [map_neg H⁻¹.toEuclideanLin c]
  let x_star := -H⁻¹.toEuclideanLin c
  have hx := quadraticObj_sub_min_eq_energyNorm_sq hH c d x
  have hy := quadraticObj_sub_min_eq_energyNorm_sq hH c d y
  change quadraticObj H c d x - quadraticObj H c d x_star =
    (1 / 2 : ℝ) * H.energyNorm (x - x_star) ^ 2 at hx
  change quadraticObj H c d y - quadraticObj H c d x_star =
    (1 / 2 : ℝ) * H.energyNorm (y - x_star) ^ 2 at hy
  constructor
  · intro hle
    have hsq : H.energyNorm (x - x_star) ^ 2 ≤ H.energyNorm (y - x_star) ^ 2 := by linarith
    rw [← Real.sqrt_sq (H.energyNorm_nonneg (x - x_star)),
      ← Real.sqrt_sq (H.energyNorm_nonneg (y - x_star))]
    exact Real.sqrt_le_sqrt hsq
  · intro hle
    have hsq : H.energyNorm (x - x_star) ^ 2 ≤ H.energyNorm (y - x_star) ^ 2 := by
      rw [← abs_of_nonneg (H.energyNorm_nonneg (x - x_star)),
        ← abs_of_nonneg (H.energyNorm_nonneg (y - x_star))] at hle
      exact sq_le_sq.mpr hle
    linarith

/-- Petrov--Galerkin characterization of affine Krylov minimization: for $H > 0$,
$g_0 = H x_0 + c$, and $x_k \in x_0 + \mathcal{K}_k(H, g_0)$, $x_k$ minimizes $q$ over
$x_0 + \mathcal{K}_k(H, g_0)$ if and only if $g_k = H x_k + c$ is orthogonal to
$\mathcal{K}_k(H, g_0)$. -/
theorem isMinOn_quadraticObj_affineKrylov_iff {H : Matrix ι ι ℝ} (hH : H.PosDef)
    (c : EuclideanSpace ℝ ι) (d : ℝ) (x₀ : EuclideanSpace ℝ ι) (k : ℕ)
    {x_k : EuclideanSpace ℝ ι}
    (hx_k : x_k - x₀ ∈
      Module.End.krylovSubspace H.toEuclideanLin (quadraticGrad H c x₀) k) :
    IsMinOn (quadraticObj H c d)
      {y | y - x₀ ∈ Module.End.krylovSubspace H.toEuclideanLin (quadraticGrad H c x₀) k} x_k ↔
      ∀ w ∈ Module.End.krylovSubspace H.toEuclideanLin (quadraticGrad H c x₀) k,
        ⟪quadraticGrad H c x_k, w⟫_ℝ = 0 := by
  have hK : Module.End.krylovSubspace H.toEuclideanLin (-c - H.toEuclideanLin x₀) k =
      Module.End.krylovSubspace H.toEuclideanLin (quadraticGrad H c x₀) k := by
    rw [neg_sub_toEuclideanLin_eq_neg_quadraticGrad, krylovSubspace_toEuclideanLin_neg]
  have hx_k' : x_k - x₀ ∈
      Module.End.krylovSubspace H.toEuclideanLin (-c - H.toEuclideanLin x₀) k := hK.symm ▸ hx_k
  have hcg := ((Matrix.existsUnique_cgIterate_orthog hH (-c) x₀ k).2 x_k hx_k').1
  rw [hK] at hcg
  refine Iff.trans ?_ (hcg.trans ?_)
  · simp only [IsMinOn, IsMinFilter, Filter.eventually_principal, Set.mem_ofPred_eq]
    exact forall₂_congr fun y _ ↦ quadraticObj_le_iff_energyNorm_le hH c d x_k y
  · refine forall₂_congr fun w _ ↦ ?_
    rw [neg_sub_toEuclideanLin_eq_neg_quadraticGrad, inner_neg_left, neg_eq_zero]

/-- For $H > 0$, $g_0 = H x_0 + c$, and $x_k \in x_0 + \mathcal{K}_k(H, g_0)$, residual
orthogonality $H x_k + c \perp \mathcal{K}_k(H, g_0)$ holds if and only if
`x_k = H.cgIterate (-c) x₀ k`. -/
theorem orthog_affineKrylov_iff_eq_cgIterate {H : Matrix ι ι ℝ} (hH : H.PosDef)
    (c x₀ : EuclideanSpace ℝ ι) (k : ℕ) {x_k : EuclideanSpace ℝ ι}
    (hx_k : x_k - x₀ ∈
      Module.End.krylovSubspace H.toEuclideanLin (quadraticGrad H c x₀) k) :
    (∀ w ∈ Module.End.krylovSubspace H.toEuclideanLin (quadraticGrad H c x₀) k,
      ⟪quadraticGrad H c x_k, w⟫_ℝ = 0) ↔ x_k = H.cgIterate (-c) x₀ k := by
  have hK : Module.End.krylovSubspace H.toEuclideanLin (-c - H.toEuclideanLin x₀) k =
      Module.End.krylovSubspace H.toEuclideanLin (quadraticGrad H c x₀) k := by
    rw [neg_sub_toEuclideanLin_eq_neg_quadraticGrad, krylovSubspace_toEuclideanLin_neg]
  have hx_k' : x_k - x₀ ∈
      Module.End.krylovSubspace H.toEuclideanLin (-c - H.toEuclideanLin x₀) k := hK.symm ▸ hx_k
  have hcg := ((Matrix.existsUnique_cgIterate_orthog hH (-c) x₀ k).2 x_k hx_k').2
  rw [hK] at hcg
  refine Iff.trans ?_ hcg
  refine forall₂_congr fun w _ ↦ ?_
  rw [neg_sub_toEuclideanLin_eq_neg_quadraticGrad, inner_neg_left, neg_eq_zero]

/-- Unique existence of the minimizer of `quadraticObj H c d` over the affine Krylov subspace
$x_0 + \mathcal{K}_k(H, H x_0 + c)$ for $H > 0$. -/
theorem existsUnique_isMinOn_quadraticObj_affineKrylov {H : Matrix ι ι ℝ} (hH : H.PosDef)
    (c : EuclideanSpace ℝ ι) (d : ℝ) (x₀ : EuclideanSpace ℝ ι) (k : ℕ) :
    ∃! x_k : EuclideanSpace ℝ ι,
      x_k - x₀ ∈ Module.End.krylovSubspace H.toEuclideanLin (quadraticGrad H c x₀) k ∧
        IsMinOn (quadraticObj H c d)
          {y | y - x₀ ∈ Module.End.krylovSubspace H.toEuclideanLin (quadraticGrad H c x₀) k}
          x_k := by
  have hK : Module.End.krylovSubspace H.toEuclideanLin (-c - H.toEuclideanLin x₀) k =
      Module.End.krylovSubspace H.toEuclideanLin (quadraticGrad H c x₀) k := by
    rw [neg_sub_toEuclideanLin_eq_neg_quadraticGrad, krylovSubspace_toEuclideanLin_neg]
  have hmem : H.cgIterate (-c) x₀ k - x₀ ∈
      Module.End.krylovSubspace H.toEuclideanLin (quadraticGrad H c x₀) k := by
    rw [← hK]
    exact Matrix.cgIterate_sub_mem_krylovSubspace hH (-c) x₀ k
  refine ⟨H.cgIterate (-c) x₀ k,
    ⟨hmem, (isMinOn_quadraticObj_affineKrylov_iff hH c d x₀ k hmem).mpr
      ((orthog_affineKrylov_iff_eq_cgIterate hH c x₀ k hmem).mpr rfl)⟩,
    fun y ⟨hy_mem, hy_min⟩ ↦
      (orthog_affineKrylov_iff_eq_cgIterate hH c x₀ k hy_mem).mp
        ((isMinOn_quadraticObj_affineKrylov_iff hH c d x₀ k hy_mem).mp hy_min)⟩

end Quadratic

end Papers.arxiv_2109_00072
