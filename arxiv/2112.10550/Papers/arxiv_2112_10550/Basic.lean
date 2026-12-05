module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabrio Rizzuti, Tristan van Leeuwen,
   "WaRIance: wavefield reconstruction inversion with stochastic variable projection",
   arXiv:2112.10550, https://arxiv.org/abs/2112.10550. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.Woodbury
public import PaperLib.Optimization.FirstOrder.WeightedProjection.Basic
public import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Core Operators, Weighted Norms, and Perturbed Covariance for WaRIance

Core linear-algebraic definitions and identities underlying wavefield reconstruction inversion (WRI)
and stochastic variable projection (WaRIance) in Rizzuti and van Leeuwen (2021), *WaRIance:
wavefield reconstruction inversion with stochastic variable projection* (`arXiv:2112.10550`).

## Main declarations

* **Weighted inner product and squared norm**: `weightedInner`, `weightedNormSq`, real bridges
  `weightedInner_real_eq` and `weightedNormSq_real_eq` to `Optimization.weightedInner` and
  `Optimization.weightedNormSq`, bilinearity/symmetry/quadratic-expansion lemmas
  (`weightedInner_symm`, `weightedNormSq_sub_eq`, `weightedNormSq_add_eq`), positivity and
  non-degeneracy (`weightedNormSq_nonneg`, `weightedNormSq_pos`, `weightedNormSq_eq_zero_iff`),
  inverse-covariance identities (`weightedInner_inv_eq`, `weightedNormSq_inv_eq`,
  `weightedInner_inv_cancel_right`), and multi-source matrix weighted norms (`matWeightedNormSq`,
  `matWeightedNormSq_eq_re_trace`, `matWeightedNormSq_nonneg`, `matWeightedNormSq_inv_eq`).
* **Forward operator, residuals, and perturbed data covariance**: `forwardOp`, `dataResidual`,
  `matDataResidual`, `matDataResidual_col`, `perturbedCov`, positive definiteness and invertibility
  (`perturbedCov_posDef`, `perturbedCov_isUnit`, `perturbedCov_isHermitian`), and factored
  covariance updates (`perturbedCov_factor`).

## Source correspondence

Corresponds to `rizzuti_WaRIance.tex`, Section 3:
* `\label{eq:wnorm}`: `weightedInner`, `weightedNormSq`, `matWeightedNormSq`,
  `weightedInner_real_eq`, `weightedNormSq_real_eq`, `weightedNormSq_nonneg`, `weightedNormSq_pos`,
  `weightedNormSq_eq_zero_iff`, `matWeightedNormSq_eq_re_trace`.
* `\label{eq:data_model}`, `\label{eq:weq_model}`: `forwardOp`, `dataResidual`, `matDataResidual`.
* `\label{eq:WRI}`: `perturbedCov`, `perturbedCov_posDef`, `perturbedCov_isUnit`,
  `perturbedCov_isHermitian`, `perturbedCov_factor`.
-/

@[expose] public section

open Matrix PaperLib
open scoped ComplexOrder InnerProductSpace

namespace Papers.arxiv_2112_10550

/-! ### 1. Weighted inner product and squared norm -/

section WeightedNorm

variable {𝕜 : Type*} [RCLike 𝕜]
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Covariance-weighted real inner product `⟪x, y⟫_S = Re ⟪x, S⁻¹ y⟫` on `EuclideanSpace 𝕜 n`. -/
noncomputable def weightedInner (S : Matrix n n 𝕜) (x y : EuclideanSpace 𝕜 n) : ℝ :=
  RCLike.re ⟪x, S⁻¹.toEuclideanLin y⟫_𝕜

/-- Covariance-weighted squared norm `‖x‖_S^2 = Re ⟪x, S⁻¹ x⟫` on `EuclideanSpace 𝕜 n`. -/
noncomputable def weightedNormSq (S : Matrix n n 𝕜) (x : EuclideanSpace 𝕜 n) : ℝ :=
  RCLike.re ⟪x, S⁻¹.toEuclideanLin x⟫_𝕜

/-- Definitional unfolding of `weightedInner`. -/
theorem weightedInner_def (S : Matrix n n 𝕜) (x y : EuclideanSpace 𝕜 n) :
    weightedInner S x y = RCLike.re ⟪x, S⁻¹.toEuclideanLin y⟫_𝕜 :=
  rfl

/-- Definitional unfolding of `weightedNormSq`. -/
theorem weightedNormSq_def (S : Matrix n n 𝕜) (x : EuclideanSpace 𝕜 n) :
    weightedNormSq S x = RCLike.re ⟪x, S⁻¹.toEuclideanLin x⟫_𝕜 :=
  rfl

/-- Relation between `weightedNormSq` and `weightedInner`. -/
theorem weightedNormSq_eq_weightedInner (S : Matrix n n 𝕜) (x : EuclideanSpace 𝕜 n) :
    weightedNormSq S x = weightedInner S x x :=
  rfl

/-- Bridge from `weightedInner` over `ℝ` to `Optimization.weightedInner` weighted by `S⁻¹`. -/
theorem weightedInner_real_eq (S : Matrix n n ℝ) (x y : EuclideanSpace ℝ n) :
    weightedInner (𝕜 := ℝ) S x y = Optimization.weightedInner S⁻¹ x y := by
  rw [weightedInner_def, Optimization.weightedInner_def, RCLike.re_to_real]

/-- Bridge from `weightedNormSq` over `ℝ` to `Optimization.weightedNormSq` weighted by `S⁻¹`. -/
theorem weightedNormSq_real_eq (S : Matrix n n ℝ) (x : EuclideanSpace ℝ n) :
    weightedNormSq (𝕜 := ℝ) S x = Optimization.weightedNormSq S⁻¹ x := by
  rw [weightedNormSq_def, Optimization.weightedNormSq_def, RCLike.re_to_real]

/-- Left zero cancellation for `weightedInner`. -/
@[simp]
theorem weightedInner_zero_left (S : Matrix n n 𝕜) (y : EuclideanSpace 𝕜 n) :
    weightedInner S 0 y = 0 := by
  simp [weightedInner_def]

/-- Right zero cancellation for `weightedInner`. -/
@[simp]
theorem weightedInner_zero_right (S : Matrix n n 𝕜) (x : EuclideanSpace 𝕜 n) :
    weightedInner S x 0 = 0 := by
  simp [weightedInner_def]

/-- Left additivity of `weightedInner`. -/
theorem weightedInner_add_left (S : Matrix n n 𝕜) (x₁ x₂ y : EuclideanSpace 𝕜 n) :
    weightedInner S (x₁ + x₂) y = weightedInner S x₁ y + weightedInner S x₂ y := by
  simp [weightedInner_def, inner_add_left]

/-- Right additivity of `weightedInner`. -/
theorem weightedInner_add_right (S : Matrix n n 𝕜) (x y₁ y₂ : EuclideanSpace 𝕜 n) :
    weightedInner S x (y₁ + y₂) = weightedInner S x y₁ + weightedInner S x y₂ := by
  simp [weightedInner_def, inner_add_right]

/-- Left subtraction linearity of `weightedInner`. -/
theorem weightedInner_sub_left (S : Matrix n n 𝕜) (x₁ x₂ y : EuclideanSpace 𝕜 n) :
    weightedInner S (x₁ - x₂) y = weightedInner S x₁ y - weightedInner S x₂ y := by
  simp [weightedInner_def, inner_sub_left]

/-- Right subtraction linearity of `weightedInner`. -/
theorem weightedInner_sub_right (S : Matrix n n 𝕜) (x y₁ y₂ : EuclideanSpace 𝕜 n) :
    weightedInner S x (y₁ - y₂) = weightedInner S x y₁ - weightedInner S x y₂ := by
  simp [weightedInner_def, inner_sub_right]

/-- Real scalar homogeneity in the left slot of `weightedInner`. -/
theorem weightedInner_smul_real_left (S : Matrix n n 𝕜) (c : ℝ)
    (x y : EuclideanSpace 𝕜 n) :
    weightedInner S (c • x) y = c * weightedInner S x y := by
  have hsmul : c • x = (c : 𝕜) • x := by ext i; simp [RCLike.real_smul_eq_coe_mul]
  rw [weightedInner_def, weightedInner_def, hsmul, inner_smul_left,
    RCLike.conj_ofReal, RCLike.re_ofReal_mul]

/-- Real scalar homogeneity in the right slot of `weightedInner`. -/
theorem weightedInner_smul_real_right (S : Matrix n n 𝕜) (c : ℝ)
    (x y : EuclideanSpace 𝕜 n) :
    weightedInner S x (c • y) = c * weightedInner S x y := by
  have hsmul : c • y = (c : 𝕜) • y := by ext i; simp [RCLike.real_smul_eq_coe_mul]
  rw [weightedInner_def, weightedInner_def, hsmul, map_smul, inner_smul_right,
    RCLike.re_ofReal_mul]

/-- Left negation property of `weightedInner`. -/
theorem weightedInner_neg_left (S : Matrix n n 𝕜) (x y : EuclideanSpace 𝕜 n) :
    weightedInner S (-x) y = -weightedInner S x y := by
  simp [weightedInner_def]

/-- Right negation property of `weightedInner`. -/
theorem weightedInner_neg_right (S : Matrix n n 𝕜) (x y : EuclideanSpace 𝕜 n) :
    weightedInner S x (-y) = -weightedInner S x y := by
  simp [weightedInner_def]

/-- Symmetry of `weightedInner` for Hermitian covariance matrices `S`. -/
theorem weightedInner_symm {S : Matrix n n 𝕜} (hS : S.IsHermitian)
    (x y : EuclideanSpace 𝕜 n) :
    weightedInner S x y = weightedInner S y x := by
  rw [weightedInner_def, weightedInner_def]
  have hinv : S⁻¹.IsHermitian := hS.inv
  have hadj : ⟪x, S⁻¹.toEuclideanLin y⟫_𝕜 = ⟪S⁻¹.toEuclideanLin x, y⟫_𝕜 := by
    rw [← LinearMap.adjoint_inner_left, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      hinv.eq]
  rw [hadj, ← inner_conj_symm, RCLike.conj_re]

/-- Zero vector has vanishing weighted squared norm. -/
@[simp]
theorem weightedNormSq_zero (S : Matrix n n 𝕜) :
    weightedNormSq S 0 = 0 := by
  simp [weightedNormSq_def]

/-- Negation invariance of `weightedNormSq`. -/
@[simp]
theorem weightedNormSq_neg (S : Matrix n n 𝕜) (x : EuclideanSpace 𝕜 n) :
    weightedNormSq S (-x) = weightedNormSq S x := by
  simp [weightedNormSq_def]

/-- Quadratic real scaling of `weightedNormSq`. -/
theorem weightedNormSq_smul_real (S : Matrix n n 𝕜) (c : ℝ) (x : EuclideanSpace 𝕜 n) :
    weightedNormSq S (c • x) = c ^ 2 * weightedNormSq S x := by
  rw [weightedNormSq_eq_weightedInner, weightedInner_smul_real_left,
    weightedInner_smul_real_right, ← weightedNormSq_eq_weightedInner]
  ring

/-- Expansion of `‖x - y‖_S^2` for Hermitian covariance matrices `S`. -/
theorem weightedNormSq_sub_eq {S : Matrix n n 𝕜} (hS : S.IsHermitian)
    (x y : EuclideanSpace 𝕜 n) :
    weightedNormSq S (x - y) =
      weightedNormSq S x - 2 * weightedInner S x y + weightedNormSq S y := by
  rw [weightedNormSq_eq_weightedInner, weightedInner_sub_left, weightedInner_sub_right,
    weightedInner_sub_right, ← weightedNormSq_eq_weightedInner, ← weightedNormSq_eq_weightedInner,
    weightedInner_symm hS y x]
  ring

/-- Expansion of `‖x + y‖_S^2` for Hermitian covariance matrices `S`. -/
theorem weightedNormSq_add_eq {S : Matrix n n 𝕜} (hS : S.IsHermitian)
    (x y : EuclideanSpace 𝕜 n) :
    weightedNormSq S (x + y) =
      weightedNormSq S x + 2 * weightedInner S x y + weightedNormSq S y := by
  simpa [sub_neg_eq_add, weightedInner_neg_right, weightedNormSq_neg] using
    weightedNormSq_sub_eq hS x (-y)

private lemma re_inner_toEuclideanLin_self (M : Matrix n n 𝕜) (x : EuclideanSpace 𝕜 n) :
    RCLike.re ⟪x, M.toEuclideanLin x⟫_𝕜 = RCLike.re (star x.ofLp ⬝ᵥ (M *ᵥ x.ofLp)) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, Matrix.toEuclideanLin, Matrix.ofLp_toLpLin,
    Matrix.toLin'_apply, dotProduct_comm]

/-- Nonnegativity of `weightedNormSq` for positive semidefinite matrices `S`. -/
theorem weightedNormSq_nonneg {S : Matrix n n 𝕜} (hS : S.PosSemidef)
    (x : EuclideanSpace 𝕜 n) :
    0 ≤ weightedNormSq S x := by
  rw [weightedNormSq_def, re_inner_toEuclideanLin_self]
  exact hS.inv.re_dotProduct_nonneg x.ofLp

/-- Strict positivity of `weightedNormSq` for positive definite matrices `S` and `x ≠ 0`. -/
theorem weightedNormSq_pos {S : Matrix n n 𝕜} (hS : S.PosDef)
    {x : EuclideanSpace 𝕜 n} (hx : x ≠ 0) :
    0 < weightedNormSq S x := by
  rw [weightedNormSq_def, re_inner_toEuclideanLin_self]
  have hx' : x.ofLp ≠ 0 := fun h ↦ hx (WithLp.ofLp_injective 2 h)
  exact hS.inv.re_dotProduct_pos hx'

/-- Definiteness of `weightedNormSq`: for positive definite `S`, `‖x‖_S^2 = 0 ↔ x = 0`. -/
theorem weightedNormSq_eq_zero_iff {S : Matrix n n 𝕜} (hS : S.PosDef)
    {x : EuclideanSpace 𝕜 n} :
    weightedNormSq S x = 0 ↔ x = 0 := by
  refine ⟨fun hzero ↦ ?_, ?_⟩
  · by_contra hx
    exact (weightedNormSq_pos hS hx).ne' hzero
  · rintro rfl
    exact weightedNormSq_zero S

/-- Weighted inner product with inverse covariance `S⁻¹` evaluates as `Re ⟪x, S y⟫`
for invertible `S`. -/
theorem weightedInner_inv_eq {S : Matrix n n 𝕜} (hS : IsUnit S)
    (x y : EuclideanSpace 𝕜 n) :
    weightedInner S⁻¹ x y = RCLike.re ⟪x, S.toEuclideanLin y⟫_𝕜 := by
  let _ := hS.invertible
  rw [weightedInner_def, Matrix.inv_inv_of_invertible]

/-- Weighted squared norm with inverse covariance `S⁻¹` evaluates as `Re ⟪y, S y⟫`
for invertible `S`. -/
theorem weightedNormSq_inv_eq {S : Matrix n n 𝕜} (hS : IsUnit S)
    (y : EuclideanSpace 𝕜 n) :
    weightedNormSq S⁻¹ y = RCLike.re ⟪y, S.toEuclideanLin y⟫_𝕜 :=
  weightedInner_inv_eq hS y y

/-- Inverse matrix cancellation in the right slot of `weightedInner` for invertible `S`. -/
theorem weightedInner_inv_cancel_right {S : Matrix n n 𝕜} (hS : IsUnit S)
    (x y : EuclideanSpace 𝕜 n) :
    weightedInner S x (S.toEuclideanLin y) = RCLike.re ⟪x, y⟫_𝕜 := by
  have hdet : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp hS
  rw [weightedInner_def, ← LinearMap.comp_apply, Matrix.toEuclideanLin,
    ← Matrix.toLpLin_mul_same, Matrix.nonsing_inv_mul S hdet, Matrix.toLpLin_one,
    LinearMap.id_apply]

/-- Multi-source weighted squared Frobenius norm `∑ s, ‖X(:, s)‖_S^2`. -/
noncomputable def matWeightedNormSq {ns : Type*} [Fintype ns]
    (S : Matrix n n 𝕜) (X : Matrix n ns 𝕜) : ℝ :=
  ∑ s : ns, weightedNormSq S (WithLp.toLp 2 (fun i ↦ X i s))

/-- Definitional unfolding of `matWeightedNormSq`. -/
theorem matWeightedNormSq_def {ns : Type*} [Fintype ns]
    (S : Matrix n n 𝕜) (X : Matrix n ns 𝕜) :
    matWeightedNormSq S X = ∑ s : ns, weightedNormSq S (WithLp.toLp 2 (fun i ↦ X i s)) :=
  rfl

/-- Zero matrix has vanishing `matWeightedNormSq`. -/
@[simp]
theorem matWeightedNormSq_zero {ns : Type*} [Fintype ns] (S : Matrix n n 𝕜) :
    matWeightedNormSq S (0 : Matrix n ns 𝕜) = 0 := by
  have hzero : WithLp.toLp 2 (fun _ : n ↦ (0 : 𝕜)) = 0 := rfl
  simp [matWeightedNormSq_def, hzero]

/-- Negation invariance of `matWeightedNormSq`. -/
@[simp]
theorem matWeightedNormSq_neg {ns : Type*} [Fintype ns]
    (S : Matrix n n 𝕜) (X : Matrix n ns 𝕜) :
    matWeightedNormSq S (-X) = matWeightedNormSq S X := by
  simp only [matWeightedNormSq_def]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hneg : WithLp.toLp 2 (fun i ↦ (-X) i s) = -WithLp.toLp 2 (fun i ↦ X i s) := by
    ext i; rfl
  rw [hneg, weightedNormSq_neg]

/-- Trace identity `matWeightedNormSq S X = Re tr(Xᴴ S⁻¹ X)`. -/
theorem matWeightedNormSq_eq_re_trace {ns : Type*} [Fintype ns]
    (S : Matrix n n 𝕜) (X : Matrix n ns 𝕜) :
    matWeightedNormSq S X = RCLike.re (Xᴴ * S⁻¹ * X).trace := by
  rw [matWeightedNormSq_def, Matrix.trace, map_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [weightedNormSq_def, Matrix.toEuclideanLin, Matrix.toLpLin_toLp, Matrix.toLin'_apply,
    EuclideanSpace.inner_toLp_toLp]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.mulVec,
    dotProduct, Pi.star_apply, Finset.sum_mul]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Nonnegativity of `matWeightedNormSq` for positive semidefinite matrices `S`. -/
theorem matWeightedNormSq_nonneg {ns : Type*} [Fintype ns] {S : Matrix n n 𝕜}
    (hS : S.PosSemidef) (X : Matrix n ns 𝕜) :
    0 ≤ matWeightedNormSq S X :=
  Finset.sum_nonneg fun s _ ↦ weightedNormSq_nonneg hS (WithLp.toLp 2 (fun i ↦ X i s))

/-- Trace identity for `matWeightedNormSq` with inverse covariance `S⁻¹` when `IsUnit S`. -/
theorem matWeightedNormSq_inv_eq {ns : Type*} [Fintype ns] {S : Matrix n n 𝕜}
    (hS : IsUnit S) (Y : Matrix n ns 𝕜) :
    matWeightedNormSq S⁻¹ Y = RCLike.re (Yᴴ * S * Y).trace := by
  let _ := hS.invertible
  rw [matWeightedNormSq_eq_re_trace, Matrix.inv_inv_of_invertible]

end WeightedNorm

/-! ### 2. Forward operator, data residuals, and perturbed data covariance -/

section ForwardAndCovariance

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Forward modeling operator `F(m) = R * A(m)⁻¹` mapping wavefield sources to receiver data. -/
noncomputable def forwardOp {nd nu : Type*} [Fintype nu] [DecidableEq nu]
    (R : Matrix nd nu 𝕜) (A : Matrix nu nu 𝕜) : Matrix nd nu 𝕜 :=
  R * A⁻¹

/-- Definitional unfolding of `forwardOp`. -/
theorem forwardOp_def {nd nu : Type*} [Fintype nu] [DecidableEq nu]
    (R : Matrix nd nu 𝕜) (A : Matrix nu nu 𝕜) :
    forwardOp R A = R * A⁻¹ :=
  rfl

/-- Single-source data residual `r(m) = d - F(m) q`. -/
noncomputable def dataResidual {nd nu : Type*} [Fintype nu] [DecidableEq nu]
    (d : EuclideanSpace 𝕜 nd) (R : Matrix nd nu 𝕜) (A : Matrix nu nu 𝕜)
    (q : EuclideanSpace 𝕜 nu) : EuclideanSpace 𝕜 nd :=
  d - (forwardOp R A).toEuclideanLin q

/-- Definitional unfolding of `dataResidual`. -/
theorem dataResidual_def {nd nu : Type*} [Fintype nu] [DecidableEq nu]
    (d : EuclideanSpace 𝕜 nd) (R : Matrix nd nu 𝕜) (A : Matrix nu nu 𝕜)
    (q : EuclideanSpace 𝕜 nu) :
    dataResidual d R A q = d - (forwardOp R A).toEuclideanLin q :=
  rfl

/-- Multi-source matrix data residual `r(m) = d - F(m) q` across `ns` sources. -/
noncomputable def matDataResidual {nd nu ns : Type*} [Fintype nu] [DecidableEq nu]
    (d : Matrix nd ns 𝕜) (R : Matrix nd nu 𝕜) (A : Matrix nu nu 𝕜)
    (q : Matrix nu ns 𝕜) : Matrix nd ns 𝕜 :=
  d - forwardOp R A * q

/-- Definitional unfolding of `matDataResidual`. -/
theorem matDataResidual_def {nd nu ns : Type*} [Fintype nu] [DecidableEq nu]
    (d : Matrix nd ns 𝕜) (R : Matrix nd nu 𝕜) (A : Matrix nu nu 𝕜)
    (q : Matrix nu ns 𝕜) :
    matDataResidual d R A q = d - forwardOp R A * q :=
  rfl

/-- Column `s` of `matDataResidual` equals `dataResidual` applied to column `s` of `d` and `q`. -/
theorem matDataResidual_col {nd nu ns : Type*} [Fintype nu] [DecidableEq nu]
    (d : Matrix nd ns 𝕜) (R : Matrix nd nu 𝕜) (A : Matrix nu nu 𝕜)
    (q : Matrix nu ns 𝕜) (s : ns) :
    WithLp.toLp 2 (fun i ↦ matDataResidual d R A q i s) =
      dataResidual (WithLp.toLp 2 (fun i ↦ d i s)) R A
        (WithLp.toLp 2 (fun j ↦ q j s)) := by
  ext i
  simp [matDataResidual_def, dataResidual_def, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
    Matrix.mul_apply, Matrix.mulVec, dotProduct]

/-- Perturbed data covariance `Σ̃_d(m) = Sd + F(m) Sq F(m)ᴴ`. -/
noncomputable def perturbedCov {nd nu : Type*} [Fintype nu] [DecidableEq nu]
    (Sd : Matrix nd nd 𝕜) (R : Matrix nd nu 𝕜) (A : Matrix nu nu 𝕜)
    (Sq : Matrix nu nu 𝕜) : Matrix nd nd 𝕜 :=
  Sd + forwardOp R A * Sq * (forwardOp R A)ᴴ

/-- Definitional unfolding of `perturbedCov`. -/
theorem perturbedCov_def {nd nu : Type*} [Fintype nu] [DecidableEq nu]
    (Sd : Matrix nd nd 𝕜) (R : Matrix nd nu 𝕜) (A : Matrix nu nu 𝕜)
    (Sq : Matrix nu nu 𝕜) :
    perturbedCov Sd R A Sq = Sd + forwardOp R A * Sq * (forwardOp R A)ᴴ :=
  rfl

/-- Positive definiteness of `perturbedCov` when `Sd.PosDef` and `Sq.PosSemidef`. -/
theorem perturbedCov_posDef {nd nu : Type*} [Finite nd] [Fintype nu] [DecidableEq nu]
    (Sd : Matrix nd nd 𝕜) (R : Matrix nd nu 𝕜) (A : Matrix nu nu 𝕜)
    (Sq : Matrix nu nu 𝕜) (hSd : Sd.PosDef) (hSq : Sq.PosSemidef) :
    (perturbedCov Sd R A Sq).PosDef :=
  have := Fintype.ofFinite nd
  hSd.add_mul_posSemidef_mul_conjTranspose hSq (forwardOp R A)

/-- Positive semidefiniteness of `perturbedCov` when `Sd.PosSemidef` and `Sq.PosSemidef`. -/
theorem perturbedCov_posSemidef {nd nu : Type*} [Finite nd] [Fintype nu] [DecidableEq nu]
    (Sd : Matrix nd nd 𝕜) (R : Matrix nd nu 𝕜) (A : Matrix nu nu 𝕜)
    (Sq : Matrix nu nu 𝕜) (hSd : Sd.PosSemidef) (hSq : Sq.PosSemidef) :
    (perturbedCov Sd R A Sq).PosSemidef :=
  have := Fintype.ofFinite nd
  hSd.add (hSq.mul_mul_conjTranspose_same (forwardOp R A))

/-- Invertibility of `perturbedCov` when `Sd.PosDef` and `Sq.PosSemidef`. -/
theorem perturbedCov_isUnit {nd nu : Type*} [Fintype nd] [DecidableEq nd]
    [Fintype nu] [DecidableEq nu]
    (Sd : Matrix nd nd 𝕜) (R : Matrix nd nu 𝕜) (A : Matrix nu nu 𝕜)
    (Sq : Matrix nu nu 𝕜) (hSd : Sd.PosDef) (hSq : Sq.PosSemidef) :
    IsUnit (perturbedCov Sd R A Sq) :=
  (perturbedCov_posDef Sd R A Sq hSd hSq).isUnit

/-- Hermiticity of `perturbedCov` when `Sd` and `Sq` are Hermitian. -/
theorem perturbedCov_isHermitian {nd nu : Type*} [Fintype nu] [DecidableEq nu]
    (Sd : Matrix nd nd 𝕜) (R : Matrix nd nu 𝕜) (A : Matrix nu nu 𝕜)
    (Sq : Matrix nu nu 𝕜) (hSd : Sd.IsHermitian) (hSq : Sq.IsHermitian) :
    (perturbedCov Sd R A Sq).IsHermitian :=
  hSd.add (isHermitian_mul_mul_conjTranspose (forwardOp R A) hSq)

/-- Factored form `perturbedCov Sd R A (Z * Zᴴ) = Sd + (F Z) * (F Z)ᴴ` for any sketch
matrix `Z`. -/
theorem perturbedCov_factor {nd nu k : Type*} [Fintype nu] [DecidableEq nu]
    [Fintype k] (Sd : Matrix nd nd 𝕜) (R : Matrix nd nu 𝕜) (A : Matrix nu nu 𝕜)
    (Z : Matrix nu k 𝕜) :
    perturbedCov Sd R A (Z * Zᴴ) =
      Sd + (forwardOp R A * Z) * (forwardOp R A * Z)ᴴ := by
  simp only [perturbedCov_def, Matrix.conjTranspose_mul, Matrix.mul_assoc]

end ForwardAndCovariance

end Papers.arxiv_2112_10550
