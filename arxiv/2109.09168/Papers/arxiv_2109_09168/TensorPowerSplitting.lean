/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formalization Contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yury A. Neretin, "Inner functions of matrix
   argument and conjugacy classes in unitary groups", arXiv:2109.09168,
   https://arxiv.org/abs/2109.09168, DOI: https://doi.org/10.4213/sm9673. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Papers.arxiv_2109_09168.PolynomialRepresentations
public import TauCeti.RepresentationTheory.ClassicalGroups.Rational
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import TauCeti.LinearAlgebra.Matrix.Kronecker.Power
import TauCeti.RepresentationTheory.ClassicalGroups.UnitaryTrick
import TauCeti.RepresentationTheory.ClassicalGroups.Weight.HighestWeight
import TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.Classification
import TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.Weight.HighestWeight
import TauCeti.RepresentationTheory.ContravariantForm

/-!
# Iterated Kronecker Powers and Orthogonal Tensor-Power Splitting

For any finite-dimensional irreducible polynomial unitary representation `(W, ρ)` of
`GL (Fin α) ℂ`, we construct the iterated Kronecker matrix power `iteratedKroneckerMat α d` on
`Matrix (Fin α) (Fin α) ℂ`, show that it is a `⋆`-preserving polynomial unitary contraction map,
prove that the semigroup extension `polyMatrixRepExt b.toBasis hρ` embeds as an orthogonal unitary
block direct summand of `iteratedKroneckerMat α d`, and derive a structural induction principle for
general finite-dimensional polynomial unitary representations.

## Main declarations

* `iteratedKroneckerMat`, `iteratedKroneckerMat_zero_apply`, `iteratedKroneckerMat_succ_apply`,
  `iteratedKroneckerMat_conjTranspose`, `iteratedKroneckerMat_mem_unitaryGroup`,
  `exists_mvPolynomial_iteratedKroneckerMat`, `l2_opNorm_iteratedKroneckerMat_le_one`
* `IsPolyUnitaryMatrixMap`, `isPolyUnitaryMatrixMap_def`, `isPolyUnitaryMatrixMap_iff`,
  `isPolyUnitaryMatrixMap_polyMatrixRepExt`, `isPolyUnitaryMatrixMap_iteratedKroneckerMat`
* `exists_unitary_iteratedKroneckerMat_fromBlocks`, `polyUnitaryRep_induction`

## Source correspondence

* `arXiv:2109.09168v1`, Subsect. 3.6 (`\label{ss:tensors-over}`, `main.tex`, lines 1507–1521):
  orthogonal tensor-power direct-summand splitting and structural induction
  (`iteratedKroneckerMat`, `exists_unitary_iteratedKroneckerMat_fromBlocks`,
  `polyUnitaryRep_induction`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2109_09168

open Matrix MvPolynomial TauCeti TauCeti.Matrix.GeneralLinearGroup
open scoped InnerProductSpace Kronecker TensorProduct

/-! ### Iterated Kronecker powers and orthogonal tensor-power splitting -/

section IteratedKronecker

private theorem continuous_eval_matrix_poly {α : ℕ} (P : MvPolynomial (Fin α × Fin α) ℂ) :
    Continuous (fun Z : Matrix (Fin α) (Fin α) ℂ ↦ MvPolynomial.eval (fun p ↦ Z p.1 p.2) P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simpa using continuous_const
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p idx hp =>
    simp only [map_mul, eval_X]
    exact hp.mul ((continuous_apply idx.2).comp (continuous_apply idx.1))

private lemma submatrix_equiv_mul {m n : Type*} [Fintype m] [Fintype n]
    (A B : Matrix m m ℂ) (f : n ≃ m) :
    (A * B).submatrix f f = A.submatrix f f * B.submatrix f f := by
  ext i j
  simp [Matrix.mul_apply, ← f.sum_comp]

/-- Iterated Kronecker matrix power `Z ↦ Z^{⊗ d}`, bundled as a monoid homomorphism
`Matrix (Fin α) (Fin α) ℂ →* Matrix (Fin (α ^ d)) (Fin (α ^ d)) ℂ`. -/
def iteratedKroneckerMat (α : ℕ) :
    (d : ℕ) → Matrix (Fin α) (Fin α) ℂ →* Matrix (Fin (α ^ d)) (Fin (α ^ d)) ℂ
  | 0 =>
    { toFun := fun _ ↦ 1
      map_one' := rfl
      map_mul' := fun _ _ ↦ (Matrix.mul_one 1).symm }
  | d + 1 =>
    let e : Fin (α ^ (d + 1)) ≃ Fin (α ^ d) × Fin α := finProdFinEquiv.symm
    { toFun := fun Z ↦ ((iteratedKroneckerMat α d Z) ⊗ₖ Z).submatrix e e
      map_one' := by
        change ((iteratedKroneckerMat α d 1) ⊗ₖ (1 : Matrix (Fin α) (Fin α) ℂ)).submatrix e e = 1
        rw [map_one, Matrix.one_kronecker_one, Matrix.submatrix_one_equiv]
      map_mul' := fun X Y ↦ by
        change ((iteratedKroneckerMat α d (X * Y)) ⊗ₖ (X * Y)).submatrix e e = _
        rw [map_mul, Matrix.mul_kronecker_mul, submatrix_equiv_mul] }

/-- Evaluating `iteratedKroneckerMat α 0` at `Z` yields the `1 × 1` identity matrix. -/
theorem iteratedKroneckerMat_zero_apply (α : ℕ) (Z : Matrix (Fin α) (Fin α) ℂ) :
    iteratedKroneckerMat α 0 Z = 1 := by rfl

@[simp]
theorem iteratedKroneckerMat_succ_apply (α d : ℕ) (Z : Matrix (Fin α) (Fin α) ℂ) :
    iteratedKroneckerMat α (d + 1) Z =
      ((iteratedKroneckerMat α d Z) ⊗ₖ Z).submatrix
        (finProdFinEquiv.symm : Fin (α ^ (d + 1)) ≃ Fin (α ^ d) × Fin α)
        (finProdFinEquiv.symm : Fin (α ^ (d + 1)) ≃ Fin (α ^ d) × Fin α) := by rfl

/-- `iteratedKroneckerMat α d` commutes with the conjugate transpose. -/
@[simp]
theorem iteratedKroneckerMat_conjTranspose (α d : ℕ) (Z : Matrix (Fin α) (Fin α) ℂ) :
    iteratedKroneckerMat α d Zᴴ = (iteratedKroneckerMat α d Z)ᴴ := by
  induction d with
  | zero =>
    rw [iteratedKroneckerMat_zero_apply, iteratedKroneckerMat_zero_apply, Matrix.conjTranspose_one]
  | succ d ih =>
    let e : Fin (α ^ (d + 1)) ≃ Fin (α ^ d) × Fin α := finProdFinEquiv.symm
    change ((iteratedKroneckerMat α d Zᴴ) ⊗ₖ Zᴴ).submatrix e e =
      (((iteratedKroneckerMat α d Z) ⊗ₖ Z).submatrix e e)ᴴ
    rw [Matrix.conjTranspose_submatrix, Matrix.conjTranspose_kronecker, ih]

/-- `iteratedKroneckerMat α d` maps unitary matrices in `U(α)` to unitary matrices in `U(α ^ d)`. -/
theorem iteratedKroneckerMat_mem_unitaryGroup (α d : ℕ) {Z : Matrix (Fin α) (Fin α) ℂ}
    (hZ : Z ∈ Matrix.unitaryGroup (Fin α) ℂ) :
    iteratedKroneckerMat α d Z ∈ Matrix.unitaryGroup (Fin (α ^ d)) ℂ := by
  have hZZ : Z * Zᴴ = 1 := Unitary.mul_star_self_of_mem hZ
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
    ← iteratedKroneckerMat_conjTranspose, ← map_mul, hZZ, map_one]

private def snocProdEquiv (α d : ℕ) : (Fin d → Fin α) × Fin α ≃ (Fin (d + 1) → Fin α) where
  toFun p := Fin.snoc p.1 p.2
  invFun f := (Fin.init f, f (Fin.last d))
  left_inv p := by ext <;> simp
  right_inv f := Fin.snoc_init_self f

private def finPowEquiv (α : ℕ) : (d : ℕ) → (Fin d → Fin α) ≃ Fin (α ^ d)
  | 0 => Equiv.ofUnique (Fin 0 → Fin α) (Fin 1)
  | d + 1 =>
    (snocProdEquiv α d).symm.trans (((finPowEquiv α d).prodCongr (Equiv.refl (Fin α))).trans
      finProdFinEquiv)

private theorem kroneckerPower_submatrix_finPowEquiv (α d : ℕ) (Z : Matrix (Fin α) (Fin α) ℂ) :
    (Z.kroneckerPower (Fin d)).submatrix (finPowEquiv α d).symm (finPowEquiv α d).symm =
      iteratedKroneckerMat α d Z := by
  induction d with
  | zero =>
    ext i j
    rw [iteratedKroneckerMat_zero_apply]
    fin_cases i; fin_cases j
    simp [Matrix.kroneckerPower_apply]
  | succ d ih =>
    let e : Fin (α ^ (d + 1)) ≃ Fin (α ^ d) × Fin α := finProdFinEquiv.symm
    ext i j
    change Z.kroneckerPower (Fin (d + 1)) ((finPowEquiv α (d + 1)).symm i)
        ((finPowEquiv α (d + 1)).symm j) = ((iteratedKroneckerMat α d Z) ⊗ₖ Z) (e i) (e j)
    rw [← ih]
    rcases hp : e i with ⟨i₁, i₂⟩
    rcases hq : e j with ⟨j₁, j₂⟩
    have hi : i = finProdFinEquiv (i₁, i₂) := ((finProdFinEquiv.eq_symm_apply).mp hp.symm).symm
    have hj : j = finProdFinEquiv (j₁, j₂) := ((finProdFinEquiv.eq_symm_apply).mp hq.symm).symm
    have hi_s : (finPowEquiv α (d + 1)).symm i = Fin.snoc ((finPowEquiv α d).symm i₁) i₂ := by
      rw [hi]
      change snocProdEquiv α d (((finPowEquiv α d).symm.prodCongr (Equiv.refl (Fin α)))
        (finProdFinEquiv.symm (finProdFinEquiv (i₁, i₂)))) = _
      rw [finProdFinEquiv.symm_apply_apply]; rfl
    have hj_s : (finPowEquiv α (d + 1)).symm j = Fin.snoc ((finPowEquiv α d).symm j₁) j₂ := by
      rw [hj]
      change snocProdEquiv α d (((finPowEquiv α d).symm.prodCongr (Equiv.refl (Fin α)))
        (finProdFinEquiv.symm (finProdFinEquiv (j₁, j₂)))) = _
      rw [finProdFinEquiv.symm_apply_apply]; rfl
    rw [hi_s, hj_s, Matrix.kronecker_apply, Matrix.submatrix_apply, Matrix.kroneckerPower_apply,
      Matrix.kroneckerPower_apply, Fin.prod_univ_castSucc]
    simp [Fin.snoc_castSucc, Fin.snoc_last]

/-- Every entry of `iteratedKroneckerMat α d Z` is the evaluation of a multivariate monomial. -/
theorem exists_mvPolynomial_iteratedKroneckerMat (α d : ℕ) :
    ∃ P : Fin (α ^ d) → Fin (α ^ d) → MvPolynomial (Fin α × Fin α) ℂ,
      ∀ (Z : Matrix (Fin α) (Fin α) ℂ) (i j : Fin (α ^ d)),
        iteratedKroneckerMat α d Z i j = MvPolynomial.eval (fun p ↦ Z p.1 p.2) (P i j) :=
  ⟨fun i j ↦ ∏ k : Fin d,
    MvPolynomial.X ((finPowEquiv α d).symm i k, (finPowEquiv α d).symm j k), fun Z i j ↦ by
    rw [← kroneckerPower_submatrix_finPowEquiv, Matrix.submatrix_apply,
      Matrix.kroneckerPower_apply, map_prod]; simp⟩

private noncomputable def euclideanTensorPowerRep (α d : ℕ) :
    Representation ℂ (GL (Fin α) ℂ) (EuclideanSpace ℂ (Fin (α ^ d))) where
  toFun g := (Matrix.toEuclideanCLM (n := Fin (α ^ d)) (𝕜 := ℂ)
    (iteratedKroneckerMat α d (g : Matrix (Fin α) (Fin α) ℂ))).toLinearMap
  map_one' := by ext x : 1; simp [Units.val_one]
  map_mul' g₁ g₂ := by ext x : 1; simp [Units.val_mul, map_mul]

private theorem toMatrix_euclideanTensorPowerRep (α d : ℕ) (g : GL (Fin α) ℂ) :
    LinearMap.toMatrix (EuclideanSpace.basisFun (Fin (α ^ d)) ℂ).toBasis
        (EuclideanSpace.basisFun (Fin (α ^ d)) ℂ).toBasis (euclideanTensorPowerRep α d g) =
      iteratedKroneckerMat α d (g : Matrix (Fin α) (Fin α) ℂ) := by
  simp [euclideanTensorPowerRep, Matrix.coe_toEuclideanCLM_eq_toEuclideanLin,
    Matrix.toEuclideanLin_eq_toLin_orthonormal]

private theorem isPolynomialRep_euclideanTensorPowerRep (α d : ℕ) :
    IsPolynomialRep (euclideanTensorPowerRep α d) := by
  refine (isPolynomialRep_iff_forall_mem_polynomialFunctions
    (EuclideanSpace.basisFun (Fin (α ^ d)) ℂ).toBasis).mpr fun i j ↦ ?_
  obtain ⟨P, hP⟩ := exists_mvPolynomial_iteratedKroneckerMat α d
  exact mem_polynomialFunctions.mpr ⟨P i j, fun g ↦ by rw [toMatrix_euclideanTensorPowerRep, hP]⟩

private theorem polyMatrixRepExt_euclideanTensorPowerRep (α d : ℕ) :
    polyMatrixRepExt (EuclideanSpace.basisFun (Fin (α ^ d)) ℂ).toBasis
        (isPolynomialRep_euclideanTensorPowerRep α d) = iteratedKroneckerMat α d := by
  apply MonoidHom.ext
  obtain ⟨P, hP⟩ := exists_mvPolynomial_iteratedKroneckerMat α d
  have hcont : Continuous (iteratedKroneckerMat α d) := continuous_matrix fun i j ↦ by
    simpa only [funext fun Z ↦ hP Z i j] using continuous_eval_matrix_poly (P i j)
  exact congrFun (eq_polyMatrixRepExt_of_continuous
    (EuclideanSpace.basisFun (Fin (α ^ d)) ℂ).toBasis
    (isPolynomialRep_euclideanTensorPowerRep α d)
    hcont (fun g ↦ (toMatrix_euclideanTensorPowerRep α d g).symm)).symm

private theorem isUnitaryOnUnitaryGroup_euclideanTensorPowerRep (α d : ℕ) :
    IsUnitaryOnUnitaryGroup (euclideanTensorPowerRep α d) :=
  (isUnitaryOnUnitaryGroup_iff _).mpr fun u v w ↦ by
    have hU := Unitary.map_mem (Matrix.toEuclideanCLM (n := Fin (α ^ d)) (𝕜 := ℂ))
      (iteratedKroneckerMat_mem_unitaryGroup α d u.2)
    let T := Matrix.toEuclideanCLM (n := Fin (α ^ d)) (𝕜 := ℂ) (iteratedKroneckerMat α d u.1)
    change ⟪T v, T w⟫_ℂ = ⟪v, w⟫_ℂ
    rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.comp_apply,
      ← ContinuousLinearMap.mul_def, ← ContinuousLinearMap.star_eq_adjoint,
      Unitary.star_mul_self_of_mem hU, one_apply_eq_self]

private noncomputable def euclideanTensorPowerEquiv (α d : ℕ) :
    (⨂[ℂ]^d (Fin α → ℂ)) ≃ₗ[ℂ] EuclideanSpace ℂ (Fin (α ^ d)) :=
  ((tensorPowerBasis ℂ α d).reindex (finPowEquiv α d)).equivFun.trans
    (WithLp.linearEquiv 2 ℂ (Fin (α ^ d) → ℂ)).symm

private theorem euclideanTensorPowerEquiv_intertwining (α d : ℕ) (g : GL (Fin α) ℂ)
    (x : ⨂[ℂ]^d (Fin α → ℂ)) :
    euclideanTensorPowerEquiv α d (tensorPowerRep ℂ α d g x) =
      euclideanTensorPowerRep α d g (euclideanTensorPowerEquiv α d x) := by
  let b := (tensorPowerBasis ℂ α d).reindex (finPowEquiv α d)
  let e := EuclideanSpace.basisFun (Fin (α ^ d)) ℂ
  have hlin : (euclideanTensorPowerEquiv α d).toLinearMap.comp (tensorPowerRep ℂ α d g) =
      (euclideanTensorPowerRep α d g).comp (euclideanTensorPowerEquiv α d).toLinearMap := by
    refine b.ext fun j ↦ e.toBasis.repr.injective (Finsupp.ext fun i ↦ ?_)
    have heb : euclideanTensorPowerEquiv α d (b j) = e j := by
      ext k
      change b.equivFun (b j) k = (e j).ofLp k
      rw [Module.Basis.equivFun_self, EuclideanSpace.basisFun_apply, PiLp.ofLp_single]
      simp [Pi.single_apply, eq_comm]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, heb]
    have hrhs : e.toBasis.repr (euclideanTensorPowerRep α d g (e j)) i =
        iteratedKroneckerMat α d (g : Matrix (Fin α) (Fin α) ℂ) i j := by
      rw [← toMatrix_euclideanTensorPowerRep, LinearMap.toMatrix_apply]; rfl
    rw [hrhs, ← kroneckerPower_submatrix_finPowEquiv,
      ← Matrix.toMatrix_piTensorProductMap_mulVecLin, Matrix.submatrix_apply,
      LinearMap.toMatrix_apply]
    simp [euclideanTensorPowerEquiv, b, e, tensorPowerRep, Representation.tensorPower_apply,
      stdRep_apply, tensorPowerBasis_def]
  exact LinearMap.congr_fun hlin x

open scoped Matrix.Norms.L2Operator in
/-- `iteratedKroneckerMat α d` maps Euclidean operator-norm contractions (`‖Z‖ ≤ 1`) to
contractions (`‖Z^{⊗ d}‖ ≤ 1`). -/
theorem l2_opNorm_iteratedKroneckerMat_le_one (α d : ℕ) {Z : Matrix (Fin α) (Fin α) ℂ}
    (hZ : ‖Z‖ ≤ 1) : ‖iteratedKroneckerMat α d Z‖ ≤ 1 := by
  rw [← polyMatrixRepExt_euclideanTensorPowerRep]
  exact l2_opNorm_polyMatrixRepExt_le_one (EuclideanSpace.basisFun (Fin (α ^ d)) ℂ)
    (isPolynomialRep_euclideanTensorPowerRep α d)
    (isUnitaryOnUnitaryGroup_euclideanTensorPowerRep α d) hZ

end IteratedKronecker

section TensorPowerSplitting

open scoped Matrix.Norms.L2Operator

/-- A matrix-valued map `M : Matrix (Fin α) (Fin α) ℂ → Matrix (Fin n) (Fin n) ℂ` is a
**polynomial unitary contraction map** if each matrix entry is given by evaluating a multivariate
polynomial in the entries of the input matrix, `M` maps contractions (`‖Z‖ ≤ 1`) to contractions
(`‖M Z‖ ≤ 1`) in the Euclidean operator norm, and `M` maps unitary matrices to unitary matrices. -/
def IsPolyUnitaryMatrixMap {α n : ℕ}
    (M : Matrix (Fin α) (Fin α) ℂ → Matrix (Fin n) (Fin n) ℂ) : Prop :=
  (∃ P : Fin n → Fin n → MvPolynomial (Fin α × Fin α) ℂ,
    ∀ (Z : Matrix (Fin α) (Fin α) ℂ) (i j : Fin n),
      M Z i j = MvPolynomial.eval (fun p ↦ Z p.1 p.2) (P i j)) ∧
  (∀ Z : Matrix (Fin α) (Fin α) ℂ, ‖Z‖ ≤ 1 → ‖M Z‖ ≤ 1) ∧
  (∀ U : Matrix (Fin α) (Fin α) ℂ,
    U ∈ Matrix.unitaryGroup (Fin α) ℂ → M U ∈ Matrix.unitaryGroup (Fin n) ℂ)

/-- Explicit definition of `IsPolyUnitaryMatrixMap`. -/
theorem isPolyUnitaryMatrixMap_def {α n : ℕ}
    (M : Matrix (Fin α) (Fin α) ℂ → Matrix (Fin n) (Fin n) ℂ) :
    IsPolyUnitaryMatrixMap M =
      ((∃ P : Fin n → Fin n → MvPolynomial (Fin α × Fin α) ℂ,
        ∀ (Z : Matrix (Fin α) (Fin α) ℂ) (i j : Fin n),
          M Z i j = MvPolynomial.eval (fun p ↦ Z p.1 p.2) (P i j)) ∧
      (∀ Z : Matrix (Fin α) (Fin α) ℂ, ‖Z‖ ≤ 1 → ‖M Z‖ ≤ 1) ∧
      (∀ U : Matrix (Fin α) (Fin α) ℂ,
        U ∈ Matrix.unitaryGroup (Fin α) ℂ → M U ∈ Matrix.unitaryGroup (Fin n) ℂ)) := by rfl

@[simp, grind =]
theorem isPolyUnitaryMatrixMap_iff {α n : ℕ}
    (M : Matrix (Fin α) (Fin α) ℂ → Matrix (Fin n) (Fin n) ℂ) :
    IsPolyUnitaryMatrixMap M ↔
      (∃ P : Fin n → Fin n → MvPolynomial (Fin α × Fin α) ℂ,
        ∀ (Z : Matrix (Fin α) (Fin α) ℂ) (i j : Fin n),
          M Z i j = MvPolynomial.eval (fun p ↦ Z p.1 p.2) (P i j)) ∧
      (∀ Z : Matrix (Fin α) (Fin α) ℂ, ‖Z‖ ≤ 1 → ‖M Z‖ ≤ 1) ∧
      (∀ U : Matrix (Fin α) (Fin α) ℂ,
        U ∈ Matrix.unitaryGroup (Fin α) ℂ → M U ∈ Matrix.unitaryGroup (Fin n) ℂ) := Iff.rfl

/-- `polyMatrixRepExt b.toBasis hρ` satisfies `IsPolyUnitaryMatrixMap` in an orthonormal basis. -/
theorem isPolyUnitaryMatrixMap_polyMatrixRepExt {α N : ℕ} {W : Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] {ρ : Representation ℂ (GL (Fin α) ℂ) W}
    (b : OrthonormalBasis (Fin N) ℂ W) (hρ : IsPolynomialRep ρ)
    (hu : IsUnitaryOnUnitaryGroup ρ) :
    IsPolyUnitaryMatrixMap (polyMatrixRepExt b.toBasis hρ) :=
  ⟨⟨polyRepEntryPoly b.toBasis hρ, fun Z i j ↦ polyMatrixRepExt_apply_apply b.toBasis hρ Z i j⟩,
    fun _ hZ ↦ l2_opNorm_polyMatrixRepExt_le_one b hρ hu hZ,
    fun _ hU ↦ polyMatrixRepExt_mem_unitaryGroup b hρ hu hU⟩

/-- `iteratedKroneckerMat α d` satisfies `IsPolyUnitaryMatrixMap`. -/
theorem isPolyUnitaryMatrixMap_iteratedKroneckerMat (α d : ℕ) :
    IsPolyUnitaryMatrixMap (iteratedKroneckerMat α d) :=
  ⟨exists_mvPolynomial_iteratedKroneckerMat α d,
    fun _ hZ ↦ l2_opNorm_iteratedKroneckerMat_le_one α d hZ,
    fun _ hU ↦ iteratedKroneckerMat_mem_unitaryGroup α d hU⟩

private theorem nonempty_equiv_weylRepOfShape_of_isPolynomial {α : ℕ} {l : DominantWeight α}
    (hl : l.IsPolynomial) :
    Nonempty ((rationalWeylRep ℂ α l).Equiv (weylRepOfShape ℂ α l.shape)) := by
  have : Representation.IsIrreducible (V := (weylModuleOfShape ℂ α l.shape).toSubmodule)
      (weylRepOfShape ℂ α l.shape) :=
    (isIrreducible_weylRepOfShape_iff (k := ℂ) l.shape).mpr l.colLen_zero_shape_le
  obtain ⟨w, hwl, hw0⟩ :=
    Submodule.exists_mem_ne_zero_of_ne_bot (weightSpace_rationalWeylRep_self_ne_bot ℂ l)
  obtain ⟨v, hvl, hv0⟩ :=
    Submodule.exists_mem_ne_zero_of_ne_bot
      (weightSpace_weylRepOfShape_weightOfShape_ne_bot (k := ℂ) l.colLen_zero_shape_le)
  have hwt : (weightOfShape α l.shape).1 = l.1 := congrArg Subtype.val (weightOfShape_shape hl)
  exact (isRationalRep_rationalWeylRep α l).nonempty_equiv_of_highestWeightVector
    (isPolynomialRep_weylRepOfShape α l.shape).isRationalRep
    hw0 hwl (fun _ _ hij ↦ rationalWeylRep_apply_transvectionUnit_eq_self l hij hwl)
    hv0 (hwt ▸ hvl) (fun _ _ hij ↦ weylRepOfShape_apply_transvectionUnit_eq_self l.shape hij hvl)

private theorem inner_unitary_apply_left {α : ℕ} {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] {τ : Representation ℂ (GL (Fin α) ℂ) V}
    (hu : IsUnitaryOnUnitaryGroup τ) (u : Matrix.unitaryGroup (Fin α) ℂ) (x y : V) :
    ⟪τ (Unitary.toUnits u) x, y⟫_ℂ = ⟪x, τ (Unitary.toUnits (star u)) y⟫_ℂ := by
  have hinv : Unitary.toUnits (star u) = (Unitary.toUnits u)⁻¹ := by ext; rfl
  rw [hinv]
  have hy := Representation.self_inv_apply τ (Unitary.toUnits u) y
  conv_lhs => rw [← hy]
  exact (isUnitaryOnUnitaryGroup_iff _).mp hu u x _

private noncomputable def orthSubrep {α : ℕ} {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] {τ : Representation ℂ (GL (Fin α) ℂ) V} (hτ : IsPolynomialRep τ)
    (hu : IsUnitaryOnUnitaryGroup τ) (S : Subrepresentation τ) : Subrepresentation τ where
  toSubmodule := S.toSubmoduleᗮ
  apply_mem_toSubmodule g _ hw :=
    hτ.isRationalRep.apply_mem_of_forall_unitary
      (fun u _ hwu v hv ↦ by
        rw [← inner_conj_symm, inner_unitary_apply_left hu u _ v, inner_conj_symm]
        exact hwu _ (S.apply_mem_toSubmodule _ hv)) g hw

private theorem isPolynomialRep_of_isCompl {α : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    {τ : Representation ℂ (GL (Fin α) ℂ) V} (hτ : IsPolynomialRep τ)
    (S S' : Subrepresentation τ) (hc : IsCompl S.toSubmodule S'.toSubmodule) :
    IsPolynomialRep S.toRepresentation := by
  let p := S.toSubmodule.projectionOnto S'.toSubmodule hc
  refine hτ.of_surjective (p.intertwiningMap_of_isIntertwiningMap _ _ fun g v ↦ ?_)
    (Submodule.projectionOnto_surjective hc)
  have h₁ : τ g (S.toSubmodule.projection S'.toSubmodule hc v) ∈ S.toSubmodule :=
    S.apply_mem_toSubmodule g (Submodule.projection_apply_mem hc v)
  have h₂ : τ g (S'.toSubmodule.projection S.toSubmodule hc.symm v) ∈ S'.toSubmodule :=
    S'.apply_mem_toSubmodule g (Submodule.projection_apply_mem hc.symm v)
  conv_lhs => rw [← Submodule.projection_add_projection_eq_self hc v]
  rw [map_add, map_add, Submodule.projectionOnto_apply_of_mem_left hc h₁,
    Submodule.projectionOnto_apply_of_mem_right hc h₂, add_zero]
  exact Subtype.ext rfl

private theorem orthogonal_block_polyMatrixRepExt {α n₁ n₂ : ℕ} {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {τ : Representation ℂ (GL (Fin α) ℂ) V} (hτ : IsPolynomialRep τ)
    (hu : IsUnitaryOnUnitaryGroup τ) (bV : OrthonormalBasis ι ℂ V)
    (S : Subrepresentation τ) (b₁ : OrthonormalBasis (Fin n₁) ℂ S.toSubmodule)
    (b₂ : OrthonormalBasis (Fin n₂) ℂ (orthSubrep hτ hu S).toSubmodule) :
    ∃ (hS : IsPolynomialRep S.toRepresentation)
      (hS_perp : IsPolynomialRep (orthSubrep hτ hu S).toRepresentation)
      (e : Fin n₁ ⊕ Fin n₂ ≃ ι) (U : Matrix.unitaryGroup (Fin n₁ ⊕ Fin n₂) ℂ),
      ∀ Z : Matrix (Fin α) (Fin α) ℂ,
        U.1 * (polyMatrixRepExt bV.toBasis hτ Z).submatrix e e * U.1ᴴ =
          Matrix.fromBlocks (polyMatrixRepExt b₁.toBasis hS Z) 0 0
            (polyMatrixRepExt b₂.toBasis hS_perp Z) := by
  let S_perp := orthSubrep hτ hu S
  have : CompleteSpace S.toSubmodule := FiniteDimensional.completeSpace ℂ S.toSubmodule
  have hcompl : IsCompl S.toSubmodule S_perp.toSubmodule := S.toSubmodule.isCompl_orthogonal
  have hS : IsPolynomialRep S.toRepresentation := isPolynomialRep_of_isCompl hτ S S_perp hcompl
  have hS_perp : IsPolynomialRep S_perp.toRepresentation :=
    isPolynomialRep_of_isCompl hτ S_perp S hcompl.symm
  let fam : Fin n₁ ⊕ Fin n₂ → V := Sum.elim (fun i ↦ (b₁ i : V)) (fun j ↦ (b₂ j : V))
  have horth : Orthonormal ℂ fam := by
    rw [orthonormal_iff_ite]
    rintro (i | j) (i' | j')
    · simpa only [fam, Sum.elim_inl, Sum.inl.injEq, Submodule.coe_inner] using
        orthonormal_iff_ite.mp b₁.orthonormal i i'
    · simp only [fam, Sum.elim_inl, Sum.elim_inr, reduceCtorEq, ↓reduceIte]
      exact (b₂ j').2 (b₁ i).1 (b₁ i).2
    · simp only [fam, Sum.elim_inl, Sum.elim_inr, reduceCtorEq, ↓reduceIte]
      rw [← inner_conj_symm, (b₂ j).2 (b₁ i').1 (b₁ i').2, map_zero]
    · simpa only [fam, Sum.elim_inr, Sum.inr.injEq, Submodule.coe_inner] using
        orthonormal_iff_ite.mp b₂.orthonormal j j'
  have hcard : Fintype.card (Fin n₁ ⊕ Fin n₂) = Module.finrank ℂ V := by
    simp only [Fintype.card_sum, Fintype.card_fin]
    have h₁ : Module.finrank ℂ S.toSubmodule = n₁ := by
      simpa using Module.finrank_eq_card_basis b₁.toBasis
    have h₂ : Module.finrank ℂ S_perp.toSubmodule = n₂ := by
      simpa using Module.finrank_eq_card_basis b₂.toBasis
    rw [← h₁, ← h₂, Submodule.finrank_add_eq_of_isCompl hcompl]
  let Bsum : OrthonormalBasis (Fin n₁ ⊕ Fin n₂) ℂ V :=
    (basisOfLinearIndependentOfCardEqFinrank' fam horth.linearIndependent
      hcard).toOrthonormalBasis
      (by rw [coe_basisOfLinearIndependentOfCardEqFinrank']; exact horth)
  have hBsum : ∀ x, Bsum x = fam x := congrFun <|
    (Module.Basis.coe_toOrthonormalBasis _ _).trans
      (coe_basisOfLinearIndependentOfCardEqFinrank' _ _ _)
  let e : Fin n₁ ⊕ Fin n₂ ≃ ι :=
    Fintype.equivOfCardEq (hcard.trans (Module.finrank_eq_card_basis bV.toBasis))
  let bV' : OrthonormalBasis (Fin n₁ ⊕ Fin n₂) ℂ V := bV.reindex e.symm
  let U : Matrix.unitaryGroup (Fin n₁ ⊕ Fin n₂) ℂ :=
    ⟨(LinearIsometryEquiv.refl ℂ V).toMatrix bV'.toBasis Bsum.toBasis,
      (LinearIsometryEquiv.refl ℂ V).toMatrix_mem_unitaryGroup bV' Bsum⟩
  refine ⟨hS, hS_perp, e, U, ?_⟩
  have hU_inv : U.1ᴴ = LinearMap.toMatrix Bsum.toBasis bV'.toBasis LinearMap.id := by
    have hmul : U.1 * LinearMap.toMatrix Bsum.toBasis bV'.toBasis LinearMap.id = 1 := by
      change LinearMap.toMatrix bV'.toBasis Bsum.toBasis LinearMap.id * _ = 1
      rw [← LinearMap.toMatrix_comp, LinearMap.id_comp, LinearMap.toMatrix_id]
    have hUU : U.1ᴴ * U.1 = 1 := Unitary.star_mul_self_of_mem U.2
    calc U.1ᴴ = U.1ᴴ * (U.1 * LinearMap.toMatrix Bsum.toBasis bV'.toBasis LinearMap.id) := by
          rw [hmul, Matrix.mul_one]
      _ = (U.1ᴴ * U.1) * LinearMap.toMatrix Bsum.toBasis bV'.toBasis LinearMap.id := by
          rw [Matrix.mul_assoc]
      _ = LinearMap.toMatrix Bsum.toBasis bV'.toBasis LinearMap.id := by rw [hUU, Matrix.one_mul]
  have hon_gl : ∀ g : GL (Fin α) ℂ,
      U.1 * (polyMatrixRepExt bV.toBasis hτ g).submatrix e e * U.1ᴴ =
        Matrix.fromBlocks (polyMatrixRepExt b₁.toBasis hS g) 0 0
          (polyMatrixRepExt b₂.toBasis hS_perp g) := fun g ↦ by
    rw [polyMatrixRepExt_coe_gl, polyMatrixRepExt_coe_gl, polyMatrixRepExt_coe_gl]
    have hsub : (LinearMap.toMatrix bV.toBasis bV.toBasis (τ g)).submatrix e e =
        LinearMap.toMatrix bV'.toBasis bV'.toBasis (τ g) :=
      Matrix.ext fun x y ↦ by simp [bV', LinearMap.toMatrix_apply]
    rw [hsub, hU_inv]
    have hconj : U.1 * LinearMap.toMatrix bV'.toBasis bV'.toBasis (τ g) *
        LinearMap.toMatrix Bsum.toBasis bV'.toBasis LinearMap.id =
        LinearMap.toMatrix Bsum.toBasis Bsum.toBasis (τ g) := by
      change LinearMap.toMatrix bV'.toBasis Bsum.toBasis LinearMap.id * _ * _ = _
      rw [← LinearMap.toMatrix_comp, ← LinearMap.toMatrix_comp, LinearMap.id_comp,
        LinearMap.comp_id]
    rw [hconj]
    ext (i | j) (i' | j')
    · simp only [Matrix.fromBlocks_apply₁₁, LinearMap.toMatrix_apply,
        OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply,
        OrthonormalBasis.coe_toBasis]
      rw [hBsum, hBsum]; rfl
    · simp only [Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, LinearMap.toMatrix_apply,
        OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply,
        OrthonormalBasis.coe_toBasis]
      rw [hBsum, hBsum]
      exact (S_perp.apply_mem_toSubmodule g (b₂ j').2) (b₁ i).1 (b₁ i).2
    · simp only [Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, LinearMap.toMatrix_apply,
        OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply,
        OrthonormalBasis.coe_toBasis]
      rw [hBsum, hBsum]
      dsimp only [fam, Sum.elim_inr, Sum.elim_inl]
      rw [← inner_conj_symm, (b₂ j).2 _ (S.apply_mem_toSubmodule g (b₁ i').2), map_zero]
    · simp only [Matrix.fromBlocks_apply₂₂, LinearMap.toMatrix_apply,
        OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply,
        OrthonormalBasis.coe_toBasis]
      rw [hBsum, hBsum]; rfl
  have hcont_lhs : Continuous (fun Z : Matrix (Fin α) (Fin α) ℂ ↦
      U.1 * (polyMatrixRepExt bV.toBasis hτ Z).submatrix e e * U.1ᴴ) :=
    (continuous_const.mul (continuous_matrix fun x y ↦
      (continuous_apply (e y)).comp
        ((continuous_apply (e x)).comp (continuous_polyMatrixRepExt bV.toBasis hτ)))).mul
      continuous_const
  have hcont_rhs : Continuous (fun Z : Matrix (Fin α) (Fin α) ℂ ↦
      Matrix.fromBlocks (polyMatrixRepExt b₁.toBasis hS Z) 0 0
        (polyMatrixRepExt b₂.toBasis hS_perp Z)) := by
    refine continuous_matrix fun x y ↦ ?_
    rcases x with i | j <;> rcases y with i' | j'
    · simp only [Matrix.fromBlocks_apply₁₁]
      exact (continuous_apply i').comp
        ((continuous_apply i).comp (continuous_polyMatrixRepExt b₁.toBasis hS))
    · simp only [Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]; exact continuous_const
    · simp only [Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]; exact continuous_const
    · simp only [Matrix.fromBlocks_apply₂₂]
      exact (continuous_apply j').comp
        ((continuous_apply j).comp (continuous_polyMatrixRepExt b₂.toBasis hS_perp))
  exact congrFun ((denseRange_coe_gl α).equalizer hcont_lhs hcont_rhs (funext hon_gl))

/-- **Orthogonal Tensor-Power Direct-Summand Theorem (irreducible case).** Every finite-dimensional
irreducible polynomial unitary representation `(W, ρ)` of `GL (Fin α) ℂ` embeds as an orthogonal
block direct summand of some iterated Kronecker power `iteratedKroneckerMat α d` on the full matrix
semigroup `Matrix (Fin α) (Fin α) ℂ`, with a complementary `⋆`-preserving polynomial unitary
contraction monoid homomorphism `σ`. -/
theorem exists_unitary_iteratedKroneckerMat_fromBlocks {α N : ℕ} {W : Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
    (ρ : Representation ℂ (GL (Fin α) ℂ) W) (hρ : IsPolynomialRep ρ)
    (hu : IsUnitaryOnUnitaryGroup ρ) (b : OrthonormalBasis (Fin N) ℂ W) [ρ.IsIrreducible] :
    ∃ (d R : ℕ) (e : Fin N ⊕ Fin R ≃ Fin (α ^ d))
      (U : Matrix.unitaryGroup (Fin N ⊕ Fin R) ℂ)
      (σ : Matrix (Fin α) (Fin α) ℂ →* Matrix (Fin R) (Fin R) ℂ),
      (∀ Z : Matrix (Fin α) (Fin α) ℂ, σ Zᴴ = (σ Z)ᴴ) ∧
      IsPolyUnitaryMatrixMap σ ∧
      ∀ Z : Matrix (Fin α) (Fin α) ℂ,
        U.1 * (iteratedKroneckerMat α d Z).submatrix e e * U.1ᴴ =
          Matrix.fromBlocks (polyMatrixRepExt b.toBasis hρ Z) 0 0 (σ Z) := by
  obtain ⟨l, ⟨e₁⟩⟩ := hρ.isRationalRep.exists_nonempty_equiv_rationalWeylRep
  have hl_poly : l.IsPolynomial :=
    (isPolynomialRep_rationalWeylRep_iff_isPolynomial α l).mp
      (hρ.of_surjective e₁.toIntertwiningMap e₁.surjective)
  obtain ⟨e₂⟩ := nonempty_equiv_weylRepOfShape_of_isPolynomial hl_poly
  let eWeyl : ρ.Equiv (weylRepOfShape ℂ α l.shape) := e₁.trans e₂
  let d : ℕ := l.shape.card
  let τ := euclideanTensorPowerRep α d
  have hτ : IsPolynomialRep τ := isPolynomialRep_euclideanTensorPowerRep α d
  have huτ : IsUnitaryOnUnitaryGroup τ := isUnitaryOnUnitaryGroup_euclideanTensorPowerRep α d
  let J₀ : W →ₗ[ℂ] EuclideanSpace ℂ (Fin (α ^ d)) :=
    (euclideanTensorPowerEquiv α d).toLinearMap.comp
      ((weylModuleOfShape ℂ α l.shape).toSubmodule.subtype.comp eWeyl.toLinearMap)
  have hJ₀_inj : Function.Injective J₀ :=
    (euclideanTensorPowerEquiv α d).injective.comp (Subtype.val_injective.comp eWeyl.injective)
  have hJ₀_inter : ∀ (g : GL (Fin α) ℂ) (x : W), J₀ (ρ g x) = τ g (J₀ x) := fun g x ↦ by
    have hex : eWeyl (ρ g x) = weylRepOfShape ℂ α l.shape g (eWeyl x) :=
      LinearMap.congr_fun (eWeyl.isIntertwining' g) x
    dsimp only [J₀]
    simp only [LinearMap.comp_apply, Representation.Equiv.coe_toLinearMap,
      Submodule.coe_subtype, LinearEquiv.coe_toLinearMap]
    rw [hex, weylRepOfShape_apply_coe, euclideanTensorPowerEquiv_intertwining]
  let ρU : Representation ℂ (Matrix.unitaryGroup (Fin α) ℂ) W := ρ.comp Unitary.toUnits
  have : ρU.IsIrreducible := (hρ.isRationalRep.isIrreducible_comp_toUnits_iff).mpr inferInstance
  let Bform : W →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ := innerₛₗ ℂ
  let Sform : W →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ := ((innerₛₗ ℂ).comp J₀).compl₂ J₀
  have hB_sep : Bform.SeparatingRight := fun y hy ↦ inner_self_eq_zero.mp (hy y)
  have hB_contra : ∀ u x y, Bform (ρU u x) y = Bform x (ρU (star u) y) :=
    fun u x y ↦ inner_unitary_apply_left hu u x y
  have hS_contra : ∀ u x y, Sform (ρU u x) y = Sform x (ρU (star u) y) := fun u x y ↦ by
    change ⟪J₀ (ρ (Unitary.toUnits u) x), J₀ y⟫_ℂ = ⟪J₀ x, J₀ (ρ (Unitary.toUnits (star u)) y)⟫_ℂ
    rw [hJ₀_inter, hJ₀_inter]
    exact inner_unitary_apply_left huτ u (J₀ x) (J₀ y)
  obtain ⟨c, hc⟩ := Representation.exists_forall_apply_eq_mul_apply ρU hB_sep hB_contra hS_contra
  have : Nontrivial W := Representation.IsIrreducible.nontrivial (ρ := ρ) inferInstance
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : W)
  have hJx₀ : J₀ x₀ ≠ 0 := fun h ↦ hx₀ (hJ₀_inj (h.trans J₀.map_zero.symm))
  let scale : ℝ := ‖x₀‖ / ‖J₀ x₀‖
  have hc_eq : (scale : ℂ) ^ 2 * c = 1 := by
    have hxx : ⟪J₀ x₀, J₀ x₀⟫_ℂ = c * ⟪x₀, x₀⟫_ℂ := hc x₀ x₀
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at hxx
    have hJ_ne : (‖J₀ x₀‖ : ℂ) ^ 2 ≠ 0 :=
      pow_ne_zero 2 (by exact_mod_cast norm_ne_zero_iff.mpr hJx₀)
    have hxx' : (‖J₀ x₀‖ : ℂ) ^ 2 = c * (‖x₀‖ : ℂ) ^ 2 := hxx
    dsimp only [scale]
    push_cast
    rw [div_pow, div_mul_eq_mul_div, mul_comm _ c, ← hxx', div_self hJ_ne]
  let J : W →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (α ^ d)) :=
    { toLinearMap := (scale : ℂ) • J₀
      norm_map' v := by
        have hvv : ⟪J₀ v, J₀ v⟫_ℂ = c * ⟪v, v⟫_ℂ := hc v v
        have hinner : ⟪(scale : ℂ) • J₀ v, (scale : ℂ) • J₀ v⟫_ℂ = ⟪v, v⟫_ℂ := by
          rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal, hvv, ← mul_assoc,
            ← mul_assoc, ← sq, hc_eq, one_mul]
        rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at hinner
        exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by exact_mod_cast hinner) }
  have hJ_inter : ∀ (g : GL (Fin α) ℂ) (x : W), J (ρ g x) = τ g (J x) := fun g x ↦ by
    change (scale : ℂ) • J₀ (ρ g x) = τ g ((scale : ℂ) • J₀ x)
    rw [hJ₀_inter, map_smul]
  let Ssub : Subrepresentation τ :=
    { toSubmodule := LinearMap.range J.toLinearMap
      apply_mem_toSubmodule g := by rintro _ ⟨x, rfl⟩; exact ⟨ρ g x, hJ_inter g x⟩ }
  let Jsub : W →ₗᵢ[ℂ] Ssub.toSubmodule :=
    { toLinearMap := J.toLinearMap.rangeRestrict
      norm_map' v := J.norm_map v }
  let isoK : W ≃ₗᵢ[ℂ] Ssub.toSubmodule :=
    LinearIsometryEquiv.ofSurjective Jsub J.toLinearMap.surjective_rangeRestrict
  let b₁ : OrthonormalBasis (Fin N) ℂ Ssub.toSubmodule := b.map isoK
  let S_perp := orthSubrep hτ huτ Ssub
  let R : ℕ := Module.finrank ℂ S_perp.toSubmodule
  let b₂ : OrthonormalBasis (Fin R) ℂ S_perp.toSubmodule := stdOrthonormalBasis ℂ S_perp.toSubmodule
  obtain ⟨hS, hS_perp, e, U, hblock⟩ :=
    orthogonal_block_polyMatrixRepExt hτ huτ (EuclideanSpace.basisFun (Fin (α ^ d)) ℂ) Ssub b₁ b₂
  have hu_perp : IsUnitaryOnUnitaryGroup S_perp.toRepresentation :=
    (isUnitaryOnUnitaryGroup_iff _).mpr fun u x y ↦
      (isUnitaryOnUnitaryGroup_iff _).mp huτ u x.1 y.1
  have hM₁_eq : polyMatrixRepExt b₁.toBasis hS = polyMatrixRepExt b.toBasis hρ := by
    apply MonoidHom.ext
    refine congrFun (eq_polyMatrixRepExt_of_continuous b.toBasis hρ
      (continuous_polyMatrixRepExt b₁.toBasis hS) fun g ↦ ?_)
    rw [polyMatrixRepExt_coe_gl]
    ext i j
    simp only [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
      OrthonormalBasis.repr_apply_apply, OrthonormalBasis.coe_toBasis, b₁,
      OrthonormalBasis.map_apply]
    have hact : Ssub.toRepresentation g (isoK (b j)) = isoK (ρ g (b j)) :=
      Subtype.ext (hJ_inter g (b j)).symm
    rw [hact]
    change ⟪J (b i), J (ρ g (b j))⟫_ℂ = ⟪b i, ρ g (b j)⟫_ℂ
    exact J.inner_map_map (b i) (ρ g (b j))
  refine ⟨d, R, e, U, polyMatrixRepExt b₂.toBasis hS_perp,
    fun Z ↦ polyMatrixRepExt_conjTranspose b₂ hS_perp hu_perp Z,
    isPolyUnitaryMatrixMap_polyMatrixRepExt b₂ hS_perp hu_perp, fun Z ↦ ?_⟩
  have hbZ := hblock Z
  rw [polyMatrixRepExt_euclideanTensorPowerRep, hM₁_eq] at hbZ
  exact hbZ

private theorem prop_of_unitary_submatrix {α : ℕ}
    {P : ∀ n : ℕ, (Matrix (Fin α) (Fin α) ℂ → Matrix (Fin n) (Fin n) ℂ) → Prop}
    (hconj : ∀ (n : ℕ) (M : Matrix (Fin α) (Fin α) ℂ → Matrix (Fin n) (Fin n) ℂ)
      (U : Matrix.unitaryGroup (Fin n) ℂ), P n M → P n (fun Z ↦ U.1 * M Z * U.1ᴴ))
    {m k : ℕ} {M₁ : Matrix (Fin α) (Fin α) ℂ → Matrix (Fin m) (Fin m) ℂ}
    {M₂ : Matrix (Fin α) (Fin α) ℂ → Matrix (Fin k) (Fin k) ℂ}
    (e : Fin m ≃ Fin k) (V : Matrix.unitaryGroup (Fin m) ℂ)
    (hM : ∀ Z, M₁ Z = V.1 * (M₂ Z).submatrix e e * V.1ᴴ) (h₂ : P k M₂) : P m M₁ := by
  have hmk : m = k := Fin.equiv_iff_eq.mp ⟨e⟩
  subst hmk
  let Emat : Matrix (Fin m) (Fin m) ℂ := Matrix.of fun i j ↦ if e i = j then 1 else 0
  have hE_unit : Emat ∈ Matrix.unitaryGroup (Fin m) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [Emat, Matrix.mul_apply, Matrix.conjTranspose_apply]
    · simp [Emat, Matrix.mul_apply, Matrix.conjTranspose_apply, hij, eq_comm]
  have hE_sub : ∀ A : Matrix (Fin m) (Fin m) ℂ, A.submatrix e e = Emat * A * Ematᴴ := fun A ↦ by
    ext i j; simp [Emat, Matrix.mul_apply, Matrix.conjTranspose_apply]
  let Wunit : Matrix.unitaryGroup (Fin m) ℂ := V * ⟨Emat, hE_unit⟩
  have hfun : M₁ = fun Z ↦ Wunit.1 * M₂ Z * Wunit.1ᴴ := funext fun Z ↦ by
    rw [hM Z, hE_sub (M₂ Z)]; simp [Wunit, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  exact hfun ▸ hconj m M₂ Wunit h₂

/-- **Structural induction principle for finite-dimensional polynomial unitary representations of
`GL (Fin α) ℂ`.** Any property `P` of polynomial matrix maps that holds in dimension `0`, is
invariant under unitary conjugation, is closed under block direct sums, holds for all iterated
Kronecker powers `iteratedKroneckerMat α d`, and passes from a block direct sum to its upper-left
block whenever both blocks satisfy `IsPolyUnitaryMatrixMap`, holds for the semigroup extension
`polyMatrixRepExt b.toBasis hρ` of every finite-dimensional polynomial unitary representation. -/
theorem polyUnitaryRep_induction {α : ℕ}
    (P : ∀ n : ℕ, (Matrix (Fin α) (Fin α) ℂ → Matrix (Fin n) (Fin n) ℂ) → Prop)
    (h0 : ∀ M : Matrix (Fin α) (Fin α) ℂ → Matrix (Fin 0) (Fin 0) ℂ, P 0 M)
    (hconj : ∀ (n : ℕ) (M : Matrix (Fin α) (Fin α) ℂ → Matrix (Fin n) (Fin n) ℂ)
      (U : Matrix.unitaryGroup (Fin n) ℂ), P n M → P n (fun Z ↦ U.1 * M Z * U.1ᴴ))
    (hsum : ∀ (n₁ n₂ : ℕ)
      (M₁ : Matrix (Fin α) (Fin α) ℂ → Matrix (Fin n₁) (Fin n₁) ℂ)
      (M₂ : Matrix (Fin α) (Fin α) ℂ → Matrix (Fin n₂) (Fin n₂) ℂ),
      P n₁ M₁ → P n₂ M₂ →
        P (n₁ + n₂) (fun Z ↦
          (Matrix.fromBlocks (M₁ Z) 0 0 (M₂ Z)).submatrix
            finSumFinEquiv.symm finSumFinEquiv.symm))
    (hkron : ∀ d : ℕ, P (α ^ d) (iteratedKroneckerMat α d))
    (hsplit : ∀ (n₁ n₂ : ℕ)
      (M₁ : Matrix (Fin α) (Fin α) ℂ → Matrix (Fin n₁) (Fin n₁) ℂ)
      (M₂ : Matrix (Fin α) (Fin α) ℂ → Matrix (Fin n₂) (Fin n₂) ℂ),
      P (n₁ + n₂) (fun Z ↦
        (Matrix.fromBlocks (M₁ Z) 0 0 (M₂ Z)).submatrix
          finSumFinEquiv.symm finSumFinEquiv.symm) →
        IsPolyUnitaryMatrixMap M₁ → IsPolyUnitaryMatrixMap M₂ → P n₁ M₁)
    {N : ℕ} {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
    (ρ : Representation ℂ (GL (Fin α) ℂ) W) (hρ : IsPolynomialRep ρ)
    (hu : IsUnitaryOnUnitaryGroup ρ) (b : OrthonormalBasis (Fin N) ℂ W) :
    P N (polyMatrixRepExt b.toBasis hρ) := by
  induction N using Nat.strong_induction_on generalizing W with
  | _ N ih =>
    rcases Nat.eq_zero_or_pos N with rfl | hNpos
    · exact h0 _
    · by_cases hirr : ρ.IsIrreducible
      · obtain ⟨d, R, e, U, σ, -, hσ_map, hblock⟩ :=
          exists_unitary_iteratedKroneckerMat_fromBlocks ρ hρ hu b
        let U' : Matrix.unitaryGroup (Fin (N + R)) ℂ :=
          ⟨U.1.submatrix finSumFinEquiv.symm finSumFinEquiv.symm,
            Matrix.submatrix_equiv_mem_unitary.mpr U.2⟩
        have hblock' : ∀ Z : Matrix (Fin α) (Fin α) ℂ,
            (Matrix.fromBlocks (polyMatrixRepExt b.toBasis hρ Z) 0 0 (σ Z)).submatrix
              finSumFinEquiv.symm finSumFinEquiv.symm =
            U'.1 * (iteratedKroneckerMat α d Z).submatrix
              (finSumFinEquiv.symm.trans e) (finSumFinEquiv.symm.trans e) * U'.1ᴴ := fun Z ↦ by
          rw [← hblock Z, submatrix_equiv_mul, submatrix_equiv_mul,
            Matrix.conjTranspose_submatrix, Matrix.submatrix_submatrix]
          rfl
        exact hsplit N R (polyMatrixRepExt b.toBasis hρ) σ
          (prop_of_unitary_submatrix hconj (finSumFinEquiv.symm.trans e) U' hblock' (hkron d))
          (isPolyUnitaryMatrixMap_polyMatrixRepExt b hρ hu) hσ_map
      · have hfinrank : Module.finrank ℂ W = N := by
          simpa using Module.finrank_eq_card_basis b.toBasis
        have : Nontrivial W := Module.nontrivial_of_finrank_pos (R := ℂ) (by omega)
        have hnot_simple : ¬ ∀ S : Subrepresentation ρ, S = ⊥ ∨ S = ⊤ := fun hall ↦
          hirr { exists_pair_ne := ⟨⊥, ⊤, fun h ↦
                   bot_ne_top (congrArg Subrepresentation.toSubmodule h)⟩
                 eq_bot_or_eq_top := hall }
        push Not at hnot_simple
        obtain ⟨S, hS_ne_bot, hS_ne_top⟩ := hnot_simple
        have hK_ne_bot : S.toSubmodule ≠ ⊥ :=
          fun h ↦ hS_ne_bot (Subrepresentation.toSubmodule_injective h)
        have hK_ne_top : S.toSubmodule ≠ ⊤ :=
          fun h ↦ hS_ne_top (Subrepresentation.toSubmodule_injective h)
        let S_perp := orthSubrep hρ hu S
        let n₁ : ℕ := Module.finrank ℂ S.toSubmodule
        let n₂ : ℕ := Module.finrank ℂ S_perp.toSubmodule
        have : CompleteSpace S.toSubmodule := FiniteDimensional.completeSpace ℂ S.toSubmodule
        have : Nontrivial S.toSubmodule := Submodule.nontrivial_iff_ne_bot.mpr hK_ne_bot
        have hn_sum : n₁ + n₂ = N :=
          (Submodule.finrank_add_eq_of_isCompl S.toSubmodule.isCompl_orthogonal).trans hfinrank
        have hn₁_pos : 0 < n₁ := Module.finrank_pos
        have hn₁_lt : n₁ < N := hfinrank ▸ S.toSubmodule.finrank_lt hK_ne_top
        have hn₂_lt : n₂ < N := by omega
        let b₁ : OrthonormalBasis (Fin n₁) ℂ S.toSubmodule := stdOrthonormalBasis ℂ S.toSubmodule
        let b₂ : OrthonormalBasis (Fin n₂) ℂ S_perp.toSubmodule :=
          stdOrthonormalBasis ℂ S_perp.toSubmodule
        obtain ⟨hS_poly, hS_perp_poly, e, U, hblock⟩ :=
          orthogonal_block_polyMatrixRepExt hρ hu b S b₁ b₂
        have hu₁ : IsUnitaryOnUnitaryGroup S.toRepresentation :=
          (isUnitaryOnUnitaryGroup_iff _).mpr fun u x y ↦
            (isUnitaryOnUnitaryGroup_iff _).mp hu u x.1 y.1
        have hu₂ : IsUnitaryOnUnitaryGroup S_perp.toRepresentation :=
          (isUnitaryOnUnitaryGroup_iff _).mpr fun u x y ↦
            (isUnitaryOnUnitaryGroup_iff _).mp hu u x.1 y.1
        have hP₁₂ := hsum n₁ n₂ _ _
          (ih n₁ hn₁_lt S.toRepresentation hS_poly hu₁ b₁)
          (ih n₂ hn₂_lt S_perp.toRepresentation hS_perp_poly hu₂ b₂)
        let e' : Fin N ≃ Fin (n₁ + n₂) := e.symm.trans finSumFinEquiv
        let V : Matrix.unitaryGroup (Fin N) ℂ :=
          ⟨U.1ᴴ.submatrix e.symm e.symm,
            Matrix.submatrix_equiv_mem_unitary.mpr (Unitary.star_mem U.2)⟩
        refine prop_of_unitary_submatrix hconj e' V (fun Z ↦ ?_) hP₁₂
        have hbZ := congrArg (fun A ↦ U.1ᴴ * A * U.1) (hblock Z)
        have hUU : U.1ᴴ * U.1 = 1 := Unitary.star_mul_self_of_mem U.2
        have hU_cancel : U.1ᴴ * (U.1 * (polyMatrixRepExt b.toBasis hρ Z).submatrix e e * U.1ᴴ) *
            U.1 = (polyMatrixRepExt b.toBasis hρ Z).submatrix e e := by
          calc U.1ᴴ * (U.1 * (polyMatrixRepExt b.toBasis hρ Z).submatrix e e * U.1ᴴ) * U.1
              = (U.1ᴴ * U.1) * (polyMatrixRepExt b.toBasis hρ Z).submatrix e e *
                  (U.1ᴴ * U.1) := by simp only [Matrix.mul_assoc]
            _ = _ := by rw [hUU, Matrix.one_mul, Matrix.mul_one]
        rw [hU_cancel] at hbZ
        have hbZ' := congrArg (fun A ↦ A.submatrix e.symm e.symm) hbZ
        simp only [Matrix.submatrix_submatrix, Equiv.self_comp_symm, Matrix.submatrix_id_id] at hbZ'
        rw [hbZ', submatrix_equiv_mul, submatrix_equiv_mul]
        have hV : V.1ᴴ = U.1.submatrix e.symm e.symm := by
          simp [V, Matrix.conjTranspose_submatrix]
        rw [hV]
        congr 2
        ext a b
        simp [e', Matrix.submatrix_apply]

end TensorPowerSplitting

end Papers.arxiv_2109_09168
