module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taeyoung Lee, Molei Tao, Melvin Leok,
   "Variational Symplectic Accelerated Optimization on Lie Groups", arXiv:2103.14166,
   https://arxiv.org/abs/2103.14166. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Lie.SpecialOrthogonalExt
public import Papers.arxiv_2103_14166.ExtendedMechanics
public import TauCeti.Algebra.Lie.Orthogonal.CrossProduct
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Lie Calculus on `SO(3)`, Inertia Matrix `J_d`, Rodrigues Formula, and `arcsin` Update

Formalization of the `SO(3)` Lie-algebra calculus, nonstandard inertia matrix `J_d`, adjoint and
coadjoint identifications, trace-vee identities, Rodrigues' exponential formula, and the explicit
`arcsin` momentum update from Section IV.B of Taeyoung Lee, Molei Tao, and Melvin Leok,
*Variational Symplectic Accelerated Optimization on Lie Groups* (`arXiv:2103.14166v1`,
`CDC21.1.tex`, lines 410–430, 466–474, 476–485) under standard
Lean axioms.

## Main declarations

* `Papers.«arxiv-2103.14166».so3Hat`, `so3Vee`, `so3HatMatrix`, `so3VeeMatrix`,
  `so3HatMatrix_mulVec`, `half_trace_so3Hat_transpose_mul_so3Hat`, `trace_neg_so3Hat_mul`:
  hat/vee maps on `so(3)`, Euclidean inner product, and skew-part trace-vee identity.
* `Papers.«arxiv-2103.14166».so3Jd`, `so3Jd_transpose`,
  `trace_so3Hat_transpose_mul_so3Jd_mul_so3Hat`, `so3InertiaOp`, `isInertiaOperator_so3InertiaOp`:
  nonstandard inertia matrix `J_d = (1/2) tr(J) I - J` and induced inertia operator on `SO(3)`.
* `Papers.«arxiv-2103.14166».so3Model`, `so3I`, `so3AlgEquiv`, `so3DualEquiv`,
  `so3AlgEquiv_lie`, `so3DualEquiv_dualInfAd`, `so3AlgEquiv_tangentAd`, `so3DualEquiv_dualAd`,
  `so3DualEquiv_leftTrivializedDiff_comp_val`: identification of `GroupLieAlgebra` and its strong
  dual with `ℝ³`, matching `ad`, `ad*`, `Ad`, `Ad*`, and left-trivialized differentials.
* `Papers.«arxiv-2103.14166».so3HatMatrix_pow_three`, `rodrigues_exp`, `so3ExplicitUpdate`,
  `so3ExplicitUpdate_eq_skewPart`, `so3ExplicitUpdate_solves_momentum`: Rodrigues' exponential
  formula and the explicit `arcsin` update for the `J = I` variational integrator.

## Source correspondence

In `CDC21.1.tex` (`arXiv:2103.14166v1`):
* Lines 412–420: `so3Hat`, `so3Vee`, `so3HatMatrix`, `so3VeeMatrix`, `so3HatMatrix_mulVec`,
  `half_trace_so3Hat_transpose_mul_so3Hat`.
* `\label{eqn:met_SO3}` and lines 420–424: `so3Jd`, `so3Jd_transpose`,
  `trace_so3Hat_transpose_mul_so3Jd_mul_so3Hat`, `so3InertiaOp`, `isInertiaOperator_so3InertiaOp`.
* Lines 425–430: `so3AlgEquiv_lie`, `so3DualEquiv_dualInfAd`, `so3AlgEquiv_tangentAd`,
  `so3DualEquiv_dualAd`.
* Lines 470–473: `trace_neg_so3Hat_mul`, `so3DualEquiv_leftTrivializedDiff_comp_val`.
* `\label{eqn:Fk_SO3}` and lines 479–484: `so3HatMatrix_pow_three`, `rodrigues_exp`,
  `so3ExplicitUpdate`, `so3ExplicitUpdate_eq_skewPart`, `so3ExplicitUpdate_solves_momentum`.
-/

public section
noncomputable section

namespace Papers.arxiv_2103_14166

open Matrix TauCeti TauCeti.Lie Manifold
open scoped ContDiff Matrix Matrix.Norms.Operator

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] ContMDiffMul.boundarylessManifold
attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

/-! ### 1. Hat and Vee Maps, Lie Bracket, and Trace Identities on `so(3)` -/

section HatVee

/-- The hat map `x ↦ x^` from `ℝ³` to the orthogonal Lie algebra `so (Fin 3) ℝ`. -/
def so3Hat (x : Fin 3 → ℝ) : _root_.LieAlgebra.Orthogonal.so (Fin 3) ℝ := TauCeti.soThreeEquiv ℝ x
theorem so3Hat_def (x : Fin 3 → ℝ) : so3Hat x = TauCeti.soThreeEquiv ℝ x := by rfl

/-- The vee map `A ↦ A^∨` from `so (Fin 3) ℝ` to `ℝ³`, inverse to `so3Hat`. -/
def so3Vee (A : _root_.LieAlgebra.Orthogonal.so (Fin 3) ℝ) : Fin 3 → ℝ :=
  (TauCeti.soThreeEquiv ℝ).symm A
theorem so3Vee_def (A : _root_.LieAlgebra.Orthogonal.so (Fin 3) ℝ) :
    so3Vee A = (TauCeti.soThreeEquiv ℝ).symm A := by rfl

/-- Ambient `3 × 3` matrix representation of the hat map `so3Hat x`. -/
def so3HatMatrix (x : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ := (so3Hat x : Matrix (Fin 3) (Fin 3) ℝ)
theorem so3HatMatrix_def (x : Fin 3 → ℝ) :
    so3HatMatrix x = (so3Hat x : Matrix (Fin 3) (Fin 3) ℝ) := by rfl
theorem so3HatMatrix_eq_crossProductMatrix (x : Fin 3 → ℝ) :
    so3HatMatrix x = crossProductMatrix ℝ x := by
  rw [so3HatMatrix_def, so3Hat_def, TauCeti.coe_soThreeEquiv]

/-- Matrix vee extraction reading `(A₂₁, A₀₂, A₁₀)` from any `3 × 3` real matrix `A`. -/
def so3VeeMatrix (A : Matrix (Fin 3) (Fin 3) ℝ) : Fin 3 → ℝ := ![A 2 1, A 0 2, A 1 0]
theorem so3VeeMatrix_def (A : Matrix (Fin 3) (Fin 3) ℝ) :
    so3VeeMatrix A = ![A 2 1, A 0 2, A 1 0] := by rfl

@[simp] theorem coe_so3Hat (x : Fin 3 → ℝ) :
    (so3Hat x : Matrix (Fin 3) (Fin 3) ℝ) = so3HatMatrix x := by rfl
@[simp] theorem so3Vee_so3Hat (x : Fin 3 → ℝ) : so3Vee (so3Hat x) = x :=
  (TauCeti.soThreeEquiv ℝ).symm_apply_apply x
@[simp] theorem so3Hat_so3Vee (A : _root_.LieAlgebra.Orthogonal.so (Fin 3) ℝ) :
    so3Hat (so3Vee A) = A := (TauCeti.soThreeEquiv ℝ).apply_symm_apply A
theorem so3Hat_injective : Function.Injective so3Hat := (TauCeti.soThreeEquiv ℝ).injective
theorem so3Vee_injective : Function.Injective so3Vee := (TauCeti.soThreeEquiv ℝ).symm.injective
theorem so3Hat_add (x y : Fin 3 → ℝ) : so3Hat (x + y) = so3Hat x + so3Hat y :=
  map_add (TauCeti.soThreeEquiv ℝ) x y
theorem so3Hat_smul (c : ℝ) (x : Fin 3 → ℝ) : so3Hat (c • x) = c • so3Hat x :=
  map_smul (TauCeti.soThreeEquiv ℝ) c x
@[simp] theorem so3Hat_zero : so3Hat (0 : Fin 3 → ℝ) = 0 := map_zero (TauCeti.soThreeEquiv ℝ)
@[simp] theorem so3Hat_neg (x : Fin 3 → ℝ) : so3Hat (-x) = -so3Hat x :=
  map_neg (TauCeti.soThreeEquiv ℝ) x
@[simp] theorem so3Hat_lie (x y : Fin 3 → ℝ) : ⁅so3Hat x, so3Hat y⁆ = so3Hat (x ⨯₃ y) :=
  TauCeti.lie_soThreeEquiv x y
theorem so3Vee_add (A B : _root_.LieAlgebra.Orthogonal.so (Fin 3) ℝ) :
    so3Vee (A + B) = so3Vee A + so3Vee B := map_add (TauCeti.soThreeEquiv ℝ).symm A B
theorem so3Vee_smul (c : ℝ) (A : _root_.LieAlgebra.Orthogonal.so (Fin 3) ℝ) :
    so3Vee (c • A) = c • so3Vee A := map_smul (TauCeti.soThreeEquiv ℝ).symm c A
@[simp] theorem so3Vee_zero : so3Vee (0 : _root_.LieAlgebra.Orthogonal.so (Fin 3) ℝ) = 0 :=
  map_zero (TauCeti.soThreeEquiv ℝ).symm
theorem so3Vee_eq_so3VeeMatrix (A : _root_.LieAlgebra.Orthogonal.so (Fin 3) ℝ) :
    so3Vee A = so3VeeMatrix (A : Matrix (Fin 3) (Fin 3) ℝ) := TauCeti.soThreeEquiv_symm_apply A
theorem so3HatMatrix_apply (x : Fin 3 → ℝ) :
    so3HatMatrix x = !![0, -x 2, x 1; x 2, 0, -x 0; -x 1, x 0, 0] := by
  rw [so3HatMatrix_eq_crossProductMatrix, TauCeti.crossProductMatrix_apply]
@[simp] theorem so3HatMatrix_mulVec (x y : Fin 3 → ℝ) : so3HatMatrix x *ᵥ y = x ⨯₃ y := by
  rw [so3HatMatrix_eq_crossProductMatrix, TauCeti.crossProductMatrix_mulVec]
@[simp] theorem so3HatMatrix_transpose (x : Fin 3 → ℝ) : (so3HatMatrix x)ᵀ = -so3HatMatrix x := by
  rw [so3HatMatrix_eq_crossProductMatrix, TauCeti.transpose_crossProductMatrix]
@[simp] theorem so3HatMatrix_zero : so3HatMatrix 0 = 0 := by rw [so3HatMatrix_def, so3Hat_zero]; rfl
@[simp] theorem so3HatMatrix_neg (x : Fin 3 → ℝ) : so3HatMatrix (-x) = -so3HatMatrix x := by
  rw [so3HatMatrix_def, so3Hat_neg]; rfl
theorem so3HatMatrix_add (x y : Fin 3 → ℝ) :
    so3HatMatrix (x + y) = so3HatMatrix x + so3HatMatrix y := by
  rw [so3HatMatrix_def, so3Hat_add]; rfl
theorem so3HatMatrix_sub (x y : Fin 3 → ℝ) :
    so3HatMatrix (x - y) = so3HatMatrix x - so3HatMatrix y := by
  simp only [so3HatMatrix_eq_crossProductMatrix, map_sub]
@[simp] theorem so3HatMatrix_smul (c : ℝ) (x : Fin 3 → ℝ) :
    so3HatMatrix (c • x) = c • so3HatMatrix x := by rw [so3HatMatrix_def, so3Hat_smul]; rfl
@[simp] theorem so3HatMatrix_trace (x : Fin 3 → ℝ) : (so3HatMatrix x).trace = 0 := by
  simp [so3HatMatrix_apply, Matrix.trace, Fin.sum_univ_three]
theorem so3HatMatrix_injective : Function.Injective so3HatMatrix :=
  fun _ _ h ↦ so3Hat_injective (Subtype.ext h)
@[simp] theorem so3VeeMatrix_so3HatMatrix (x : Fin 3 → ℝ) :
    so3VeeMatrix (so3HatMatrix x) = x := by
  rw [← coe_so3Hat, ← so3Vee_eq_so3VeeMatrix (so3Hat x), so3Vee_so3Hat]
@[simp] theorem so3VeeMatrix_zero : so3VeeMatrix (0 : Matrix (Fin 3) (Fin 3) ℝ) = 0 := by
  ext i; fin_cases i <;> simp [so3VeeMatrix_def]
@[simp] theorem so3VeeMatrix_neg (A : Matrix (Fin 3) (Fin 3) ℝ) :
    so3VeeMatrix (-A) = -so3VeeMatrix A := by ext i; fin_cases i <;> simp [so3VeeMatrix_def]
theorem so3VeeMatrix_add (A B : Matrix (Fin 3) (Fin 3) ℝ) :
    so3VeeMatrix (A + B) = so3VeeMatrix A + so3VeeMatrix B := by
  ext i; fin_cases i <;> simp [so3VeeMatrix_def]
theorem so3VeeMatrix_sub (A B : Matrix (Fin 3) (Fin 3) ℝ) :
    so3VeeMatrix (A - B) = so3VeeMatrix A - so3VeeMatrix B := by
  ext i; fin_cases i <;> simp [so3VeeMatrix_def]
@[simp] theorem so3VeeMatrix_smul (c : ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ) :
    so3VeeMatrix (c • A) = c • so3VeeMatrix A := by ext i; fin_cases i <;> simp [so3VeeMatrix_def]
theorem so3HatMatrix_so3VeeMatrix_of_skew {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : Aᵀ = -A) :
    so3HatMatrix (so3VeeMatrix A) = A := by
  have hmem : A ∈ _root_.LieAlgebra.Orthogonal.so (Fin 3) ℝ :=
    (_root_.LieAlgebra.Orthogonal.mem_so (Fin 3) ℝ A).mpr hA
  rw [← so3Vee_eq_so3VeeMatrix ⟨A, hmem⟩, so3HatMatrix_def, so3Hat_so3Vee]

/-- Rank-one decomposition `u^ * v^ = v ⊗ u - (u · v) I` for `3 × 3` hat matrices. -/
theorem so3HatMatrix_mul_so3HatMatrix (u v : Fin 3 → ℝ) :
    so3HatMatrix u * so3HatMatrix v =
      Matrix.vecMulVec v u - (u ⬝ᵥ v) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  refine Matrix.toLin'.injective (LinearMap.ext fun w ↦ ?_)
  simp only [Matrix.toLin'_apply, ← Matrix.mulVec_mulVec, so3HatMatrix_mulVec,
    Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
  ext i; fin_cases i <;>
    simp [cross_apply, dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, Fin.sum_univ_three] <;>
    ring

/-- The standard Euclidean inner product on `so(3)` via the trace:
`(1 / 2) * tr(η^T * ξ^) = η · ξ`. -/
theorem half_trace_so3Hat_transpose_mul_so3Hat (η ξ : Fin 3 → ℝ) :
    (1 / 2 : ℝ) *
        ((so3Hat η : Matrix (Fin 3) (Fin 3) ℝ)ᵀ * (so3Hat ξ : Matrix (Fin 3) (Fin 3) ℝ)).trace =
      η ⬝ᵥ ξ := by
  rw [coe_so3Hat, coe_so3Hat, so3HatMatrix_transpose, neg_mul, Matrix.trace_neg,
    so3HatMatrix_mul_so3HatMatrix, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one,
    Fintype.card_fin, Matrix.trace_vecMulVec, dotProduct_comm ξ η]
  simp [smul_eq_mul]; ring

/-- Trace-vee pairing identity for any `3 × 3` matrix `A`: `tr(-x^ * A) = x · (A - Aᵀ)^∨`. -/
theorem trace_neg_so3Hat_mul (x : Fin 3 → ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ) :
    (-(so3Hat x : Matrix (Fin 3) (Fin 3) ℝ) * A).trace = x ⬝ᵥ so3VeeMatrix (A - Aᵀ) := by
  simp [coe_so3Hat, so3HatMatrix_apply, so3VeeMatrix_def, Matrix.trace, Matrix.diag,
    Matrix.mul_apply, Fin.sum_univ_three, dotProduct]; ring

/-- Companion trace-vee pairing identity `tr(x^ * A) = x · (Aᵀ - A)^∨`. -/
theorem trace_so3Hat_mul (x : Fin 3 → ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ) :
    ((so3Hat x : Matrix (Fin 3) (Fin 3) ℝ) * A).trace = x ⬝ᵥ so3VeeMatrix (Aᵀ - A) := by
  have h := trace_neg_so3Hat_mul x A
  rw [neg_mul, Matrix.trace_neg] at h
  have hneg : so3VeeMatrix (Aᵀ - A) = -so3VeeMatrix (A - Aᵀ) := by rw [← so3VeeMatrix_neg, neg_sub]
  rw [hneg, dotProduct_neg, ← h, neg_neg]

end HatVee

/-! ### 2. Nonstandard Inertia Matrix `J_d` -/

section InertiaMatrix

/-- Nonstandard inertia matrix `J_d = (1 / 2) * tr(J) * I - J` on `ℝ^{3×3}`. -/
def so3Jd (J : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (1 / 2 * J.trace) • (1 : Matrix (Fin 3) (Fin 3) ℝ) - J

theorem so3Jd_def (J : Matrix (Fin 3) (Fin 3) ℝ) :
    so3Jd J = (1 / 2 * J.trace) • (1 : Matrix (Fin 3) (Fin 3) ℝ) - J := by rfl

theorem so3Jd_transpose_eq (J : Matrix (Fin 3) (Fin 3) ℝ) : (so3Jd J)ᵀ = so3Jd Jᵀ := by
  simp only [so3Jd_def, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one,
    Matrix.trace_transpose]

theorem so3Jd_transpose {J : Matrix (Fin 3) (Fin 3) ℝ} (hJ : Jᵀ = J) :
    (so3Jd J)ᵀ = so3Jd J := by rw [so3Jd_transpose_eq, hJ]

@[simp] theorem so3Jd_one :
    so3Jd (1 : Matrix (Fin 3) (Fin 3) ℝ) = (1 / 2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  rw [so3Jd_def, Matrix.trace_one, Fintype.card_fin]
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num

private lemma trace_vecMulVec_mul (u v : Fin 3 → ℝ) (J : Matrix (Fin 3) (Fin 3) ℝ) :
    (Matrix.vecMulVec u v * J).trace = (J *ᵥ u) ⬝ᵥ v := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMulVec_apply, dotProduct,
    Matrix.mulVec]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Trace representation of the inertia pairing:
`tr(η^ᵀ * J_d * ξ^) = (J *ᵥ η) · ξ` for any `3 × 3` matrix `J`. -/
theorem trace_so3Hat_transpose_mul_so3Jd_mul_so3Hat (J : Matrix (Fin 3) (Fin 3) ℝ)
    (η ξ : Fin 3 → ℝ) :
    ((so3Hat η : Matrix (Fin 3) (Fin 3) ℝ)ᵀ * so3Jd J *
        (so3Hat ξ : Matrix (Fin 3) (Fin 3) ℝ)).trace = (J *ᵥ η) ⬝ᵥ ξ := by
  rw [coe_so3Hat, coe_so3Hat, so3HatMatrix_transpose, Matrix.trace_mul_cycle,
    Matrix.mul_neg, neg_mul, Matrix.trace_neg, so3HatMatrix_mul_so3HatMatrix,
    Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_sub, Matrix.trace_smul,
    so3Jd_def, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
    Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_sub, Matrix.trace_smul,
    Matrix.trace_vecMulVec, trace_vecMulVec_mul, dotProduct_comm ξ η]
  simp only [smul_eq_mul]; ring

end InertiaMatrix

/-! ### 3. `SO(3)` Lie Algebra Identification, Inertia Operator, `ad`, `ad*`, `Ad`, `Ad*` -/

section SO3LieAlgebra

attribute [local instance] Matrix.linftyOpTopologicalSpace Matrix.linftyOpContinuousStar

/-- Normed model space for `Matrix.specialOrthogonalGroup (Fin 3) ℝ`. -/
abbrev so3Model : Type _ := Matrix.glSpecialUnitaryLieModel (Fin 3) ℝ

/-- Model with corners for `Matrix.specialOrthogonalGroup (Fin 3) ℝ`. -/
abbrev so3I : ModelWithCorners ℝ so3Model so3Model := 𝓘(ℝ, so3Model)

/-- Continuous linear equivalence identifying `GroupLieAlgebra so3I SO(3)` with `ℝ³`. -/
def so3AlgEquiv :
    GroupLieAlgebra so3I (Matrix.specialOrthogonalGroup (Fin 3) ℝ) ≃L[ℝ] (Fin 3 → ℝ) :=
  ((Matrix.specialOrthogonalGroupLieAlgebraLieEquivSo (Fin 3)).toLinearEquiv.trans
    (TauCeti.soThreeEquiv ℝ).symm).toContinuousLinearEquiv

theorem so3AlgEquiv_def (η : GroupLieAlgebra so3I (Matrix.specialOrthogonalGroup (Fin 3) ℝ)) :
    so3AlgEquiv η =
      (TauCeti.soThreeEquiv ℝ).symm
        (Matrix.specialOrthogonalGroupLieAlgebraLieEquivSo (Fin 3) η) := by rfl

theorem so3AlgEquiv_symm_def (x : Fin 3 → ℝ) :
    so3AlgEquiv.symm x =
      (Matrix.specialOrthogonalGroupLieAlgebraLieEquivSo (Fin 3)).symm (so3Hat x) := by rfl

theorem coe_specialOrthogonalGroupLieAlgebraLieEquivSo_so3AlgEquiv_symm (x : Fin 3 → ℝ) :
    (Matrix.specialOrthogonalGroupLieAlgebraLieEquivSo (Fin 3) (so3AlgEquiv.symm x) :
        Matrix (Fin 3) (Fin 3) ℝ) = so3HatMatrix x := by
  rw [so3AlgEquiv_symm_def, LieEquiv.apply_symm_apply, coe_so3Hat]

theorem coe_specialOrthogonalGroupLieAlgebraLieEquivSo_eq_so3HatMatrix
    (η : GroupLieAlgebra so3I (Matrix.specialOrthogonalGroup (Fin 3) ℝ)) :
    (Matrix.specialOrthogonalGroupLieAlgebraLieEquivSo (Fin 3) η : Matrix (Fin 3) (Fin 3) ℝ) =
      so3HatMatrix (so3AlgEquiv η) := by
  conv_lhs => rw [← so3AlgEquiv.symm_apply_apply η]
  rw [coe_specialOrthogonalGroupLieAlgebraLieEquivSo_so3AlgEquiv_symm]

@[simp]
theorem coe_mulInvariantExp_so3AlgEquiv_symm (x : Fin 3 → ℝ) :
    ((mulInvariantExp (I := so3I) (so3AlgEquiv.symm x) :
        Matrix.specialOrthogonalGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) =
      NormedSpace.exp (so3HatMatrix x) := by
  rw [so3AlgEquiv_symm_def,
    Matrix.coe_mulInvariantExp_specialOrthogonalGroupLieAlgebraLieEquivSo_symm, coe_so3Hat]

private def so3DualLinearEquiv :
    StrongDual ℝ (GroupLieAlgebra so3I (Matrix.specialOrthogonalGroup (Fin 3) ℝ)) ≃ₗ[ℝ]
      (Fin 3 → ℝ) where
  toFun μ i := μ (so3AlgEquiv.symm (Pi.single i 1))
  invFun v :=
    (LinearMap.toContinuousLinearMap (dotProductEquiv ℝ (Fin 3) v)).comp
      so3AlgEquiv.toContinuousLinearMap
  map_add' _ _ := by ext i; rfl
  map_smul' _ _ := by ext i; rfl
  left_inv μ := by
    ext η
    change (fun i ↦ μ (so3AlgEquiv.symm (Pi.single i 1))) ⬝ᵥ so3AlgEquiv η = μ η
    have hsum : (∑ i : Fin 3, (so3AlgEquiv η i) • Pi.single i (1 : ℝ)) = so3AlgEquiv η := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    calc
      (fun i ↦ μ (so3AlgEquiv.symm (Pi.single i 1))) ⬝ᵥ so3AlgEquiv η
          = ∑ i : Fin 3, μ (so3AlgEquiv.symm (Pi.single i 1)) * so3AlgEquiv η i := rfl
      _ = ∑ i : Fin 3, so3AlgEquiv η i * μ (so3AlgEquiv.symm (Pi.single i 1)) :=
            Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      _ = μ (so3AlgEquiv.symm (∑ i : Fin 3, (so3AlgEquiv η i) • Pi.single i (1 : ℝ))) := by
            simp only [map_sum, map_smul, smul_eq_mul]
      _ = μ η := by rw [hsum, so3AlgEquiv.symm_apply_apply]
  right_inv v := by
    ext i
    change v ⬝ᵥ so3AlgEquiv (so3AlgEquiv.symm (Pi.single i 1)) = v i
    rw [so3AlgEquiv.apply_symm_apply, dotProduct_single, mul_one]

/-- Continuous linear equivalence identifying `StrongDual ℝ (GroupLieAlgebra so3I SO(3))` with
`ℝ³` via the Euclidean dot product pairing. -/
def so3DualEquiv :
    StrongDual ℝ (GroupLieAlgebra so3I (Matrix.specialOrthogonalGroup (Fin 3) ℝ)) ≃L[ℝ]
      (Fin 3 → ℝ) :=
  let _ : FiniteDimensional ℝ
      (StrongDual ℝ (GroupLieAlgebra so3I (Matrix.specialOrthogonalGroup (Fin 3) ℝ))) :=
    so3DualLinearEquiv.symm.finiteDimensional
  so3DualLinearEquiv.toContinuousLinearEquiv

@[simp]
theorem so3DualEquiv_symm_apply_apply (v : Fin 3 → ℝ)
    (η : GroupLieAlgebra so3I (Matrix.specialOrthogonalGroup (Fin 3) ℝ)) :
    (so3DualEquiv.symm v) η = v ⬝ᵥ so3AlgEquiv η := by
  simp only [so3DualEquiv]; rfl

theorem apply_eq_dotProduct_so3DualEquiv
    (μ : StrongDual ℝ (GroupLieAlgebra so3I (Matrix.specialOrthogonalGroup (Fin 3) ℝ)))
    (η : GroupLieAlgebra so3I (Matrix.specialOrthogonalGroup (Fin 3) ℝ)) :
    μ η = so3DualEquiv μ ⬝ᵥ so3AlgEquiv η := by
  conv_lhs => rw [← so3DualEquiv.symm_apply_apply μ]
  rw [so3DualEquiv_symm_apply_apply]

theorem so3DualEquiv_eq_iff
    (μ : StrongDual ℝ (GroupLieAlgebra so3I (Matrix.specialOrthogonalGroup (Fin 3) ℝ)))
    (v : Fin 3 → ℝ) :
    so3DualEquiv μ = v ↔ ∀ x : Fin 3 → ℝ, μ (so3AlgEquiv.symm x) = v ⬝ᵥ x := by
  refine ⟨fun h x ↦ ?_, fun h ↦ ?_⟩
  · rw [apply_eq_dotProduct_so3DualEquiv, h, so3AlgEquiv.apply_symm_apply]
  · apply so3DualEquiv.symm.injective; ext η
    rw [so3DualEquiv.symm_apply_apply, so3DualEquiv_symm_apply_apply]
    conv_lhs => rw [← so3AlgEquiv.symm_apply_apply η]
    exact h (so3AlgEquiv η)

/-- Inertia operator `so3InertiaOp J : g → g*` on `SO(3)` induced by `J : ℝ^{3×3}`. -/
def so3InertiaOp (J : Matrix (Fin 3) (Fin 3) ℝ) :
    GroupLieAlgebra so3I (Matrix.specialOrthogonalGroup (Fin 3) ℝ) →L[ℝ]
      StrongDual ℝ (GroupLieAlgebra so3I (Matrix.specialOrthogonalGroup (Fin 3) ℝ)) :=
  so3DualEquiv.symm.toContinuousLinearMap.comp
    ((LinearMap.toContinuousLinearMap J.mulVecLin).comp so3AlgEquiv.toContinuousLinearMap)

@[simp]
theorem so3InertiaOp_apply (J : Matrix (Fin 3) (Fin 3) ℝ)
    (η ξ : GroupLieAlgebra so3I (Matrix.specialOrthogonalGroup (Fin 3) ℝ)) :
    so3InertiaOp J η ξ = (J *ᵥ so3AlgEquiv η) ⬝ᵥ so3AlgEquiv ξ := by
  simp only [so3InertiaOp, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    so3DualEquiv_symm_apply_apply, LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply]

@[simp]
theorem so3DualEquiv_so3InertiaOp (J : Matrix (Fin 3) (Fin 3) ℝ)
    (η : GroupLieAlgebra so3I (Matrix.specialOrthogonalGroup (Fin 3) ℝ)) :
    so3DualEquiv (so3InertiaOp J η) = J *ᵥ so3AlgEquiv η :=
  (so3DualEquiv_eq_iff (so3InertiaOp J η) (J *ᵥ so3AlgEquiv η)).mpr fun x ↦ by
    rw [so3InertiaOp_apply, so3AlgEquiv.apply_symm_apply]

theorem so3InertiaOp_eq_trace (J : Matrix (Fin 3) (Fin 3) ℝ)
    (η ξ : GroupLieAlgebra so3I (Matrix.specialOrthogonalGroup (Fin 3) ℝ)) :
    so3InertiaOp J η ξ =
      ((so3Hat (so3AlgEquiv η) : Matrix (Fin 3) (Fin 3) ℝ)ᵀ * so3Jd J *
        (so3Hat (so3AlgEquiv ξ) : Matrix (Fin 3) (Fin 3) ℝ)).trace := by
  rw [so3InertiaOp_apply, trace_so3Hat_transpose_mul_so3Jd_mul_so3Hat]

/-- Any symmetric positive-definite `3 × 3` matrix `J` defines a valid `IsInertiaOperator` on
`SO(3)`. -/
theorem isInertiaOperator_so3InertiaOp {J : Matrix (Fin 3) (Fin 3) ℝ} (hJ : J.PosDef) :
    IsInertiaOperator (so3InertiaOp J) := by
  have hsymm : Jᵀ = J := hJ.isHermitian.eq
  refine (isInertiaOperator_iff (so3InertiaOp J)).mpr ⟨fun ξ ζ ↦ ?_, fun ξ hξ ↦ ?_⟩
  · simp only [so3InertiaOp_apply]
    rw [dotProduct_comm (J *ᵥ _), Matrix.dotProduct_mulVec]
    conv_lhs => rw [← Matrix.transpose_transpose J, Matrix.vecMul_transpose, hsymm]
  · simp only [so3InertiaOp_apply]
    have hne : so3AlgEquiv ξ ≠ 0 := fun h0 ↦
      hξ (so3AlgEquiv.injective (h0.trans (map_zero so3AlgEquiv).symm))
    simpa [star_trivial, dotProduct_comm] using hJ.dotProduct_mulVec_pos hne

/-- The Lie bracket on `GroupLieAlgebra so3I SO(3)` corresponds to the cross product:
`ad_η ξ = η × ξ`. -/
@[simp]
theorem so3AlgEquiv_lie
    (η ξ : GroupLieAlgebra so3I (Matrix.specialOrthogonalGroup (Fin 3) ℝ)) :
    so3AlgEquiv ⁅η, ξ⁆ = so3AlgEquiv η ⨯₃ so3AlgEquiv ξ := by
  refine (TauCeti.soThreeEquiv ℝ).injective ?_
  simp only [so3AlgEquiv_def, LinearEquiv.apply_symm_apply, LieEquiv.map_lie]
  rw [← TauCeti.lie_soThreeEquiv, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

/-- The infinitesimal coadjoint operator `ad^*_η μ` corresponds to `μ × η`. -/
@[simp]
theorem so3DualEquiv_dualInfAd
    (η : GroupLieAlgebra so3I (Matrix.specialOrthogonalGroup (Fin 3) ℝ))
    (μ : StrongDual ℝ (GroupLieAlgebra so3I (Matrix.specialOrthogonalGroup (Fin 3) ℝ))) :
    so3DualEquiv (dualInfAd so3I η μ) = so3DualEquiv μ ⨯₃ so3AlgEquiv η := by
  refine (so3DualEquiv_eq_iff _ _).mpr fun x ↦ ?_
  rw [dualInfAd_apply, apply_eq_dotProduct_so3DualEquiv, so3AlgEquiv_lie,
    so3AlgEquiv.apply_symm_apply]
  simp [dotProduct, cross_apply, Fin.sum_univ_three]; ring

/-- The tangent adjoint action `Ad_F η` on `GroupLieAlgebra so3I SO(3)` corresponds to left
multiplication `F *ᵥ η`. -/
theorem so3AlgEquiv_tangentAd (F : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (η : GroupLieAlgebra so3I (Matrix.specialOrthogonalGroup (Fin 3) ℝ)) :
    so3AlgEquiv (TauCeti.Lie.tangentAd F η) = F.1 *ᵥ so3AlgEquiv η := by
  apply so3HatMatrix_injective
  rw [← coe_specialOrthogonalGroupLieAlgebraLieEquivSo_eq_so3HatMatrix,
    Matrix.coe_specialOrthogonalGroupLieAlgebraLieEquivSo_tangentAd,
    coe_specialOrthogonalGroupLieAlgebraLieEquivSo_eq_so3HatMatrix]
  refine Matrix.toLin'.injective (LinearMap.ext fun w ↦ ?_)
  have hFF : F.1 * F.1ᵀ = 1 := by
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      F.2.1.2
  have hw : F.1 *ᵥ (F.1ᵀ *ᵥ w) = w := by rw [Matrix.mulVec_mulVec, hFF, Matrix.one_mulVec]
  simp only [Matrix.toLin'_apply, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, so3HatMatrix_mulVec]
  rw [← Matrix.mulVec_cross_mulVec_of_mem_specialOrthogonalGroup F.2, hw]

/-- The coadjoint action `Ad^*_F μ` corresponds to `Fᵀ *ᵥ μ`. -/
@[simp]
theorem so3DualEquiv_dualAd (F : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (μ : StrongDual ℝ (GroupLieAlgebra so3I (Matrix.specialOrthogonalGroup (Fin 3) ℝ))) :
    so3DualEquiv (dualAd so3I F μ) = F.1ᵀ *ᵥ so3DualEquiv μ := by
  refine (so3DualEquiv_eq_iff _ _).mpr fun x ↦ ?_
  rw [dualAd_apply, ← TauCeti.Lie.tangentAd_apply, apply_eq_dotProduct_so3DualEquiv,
    so3AlgEquiv_tangentAd, so3AlgEquiv.apply_symm_apply, Matrix.dotProduct_mulVec]
  congr 1; ext i
  simp only [Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.transpose_apply, mul_comm]

/-- Entrywise ambient matrix gradient of a differentiable function `Φ : Matrix (Fin 3) (Fin 3) ℝ →
ℝ` at `A`. -/
def so3AmbientGrad (Φ : Matrix (Fin 3) (Fin 3) ℝ → ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ fderiv ℝ Φ A (Matrix.single i j 1)

theorem so3AmbientGrad_def (Φ : Matrix (Fin 3) (Fin 3) ℝ → ℝ)
    (A : Matrix (Fin 3) (Fin 3) ℝ) :
    so3AmbientGrad Φ A = Matrix.of fun i j ↦ fderiv ℝ Φ A (Matrix.single i j 1) := by rfl

private lemma clm_matrix_apply_eq_trace
    (L : Matrix (Fin 3) (Fin 3) ℝ →L[ℝ] ℝ) (M : Matrix (Fin 3) (Fin 3) ℝ) :
    L M = ((Matrix.of fun i j ↦ L (Matrix.single i j 1))ᵀ * M).trace := by
  have hM : M = ∑ i : Fin 3, ∑ j : Fin 3, M i j • Matrix.single i j (1 : ℝ) := by
    ext a b; fin_cases a <;> fin_cases b <;>
      simp [Matrix.sum_apply, Matrix.single_apply, Fin.sum_univ_three]
  conv_lhs => rw [hM]
  simp only [map_sum, map_smul, smul_eq_mul, Matrix.trace, Matrix.diag, Matrix.mul_apply,
    Matrix.transpose_apply, Matrix.of_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring

theorem leftTrivializedDiff_comp_val_apply {Φ : Matrix (Fin 3) (Fin 3) ℝ → ℝ}
    {g : Matrix.specialOrthogonalGroup (Fin 3) ℝ} (hΦ : DifferentiableAt ℝ Φ g.1)
    (η : GroupLieAlgebra so3I (Matrix.specialOrthogonalGroup (Fin 3) ℝ)) :
    leftTrivializedDiff so3I (fun R : Matrix.specialOrthogonalGroup (Fin 3) ℝ ↦ Φ R.1) g η =
      fderiv ℝ Φ g.1 (g.1 * so3HatMatrix (so3AlgEquiv η)) := by
  rw [leftTrivializedDiff_apply, Matrix.mfderiv_comp_subtypeVal_specialOrthogonal (Fin 3) g hΦ η,
    coe_specialOrthogonalGroupLieAlgebraLieEquivSo_eq_so3HatMatrix]

/-- Left-trivialized differential on `SO(3)` of a differentiable ambient matrix function `Φ`:
`(T^*_I L_g (D_g Φ))^∨ = (gᵀ * DΦ - DΦᵀ * g)^∨`. -/
theorem so3DualEquiv_leftTrivializedDiff_comp_val {Φ : Matrix (Fin 3) (Fin 3) ℝ → ℝ}
    {g : Matrix.specialOrthogonalGroup (Fin 3) ℝ} (hΦ : DifferentiableAt ℝ Φ g.1) :
    so3DualEquiv
        (leftTrivializedDiff so3I (fun R : Matrix.specialOrthogonalGroup (Fin 3) ℝ ↦ Φ R.1) g) =
      so3VeeMatrix (g.1ᵀ * so3AmbientGrad Φ g.1 - (so3AmbientGrad Φ g.1)ᵀ * g.1) := by
  refine (so3DualEquiv_eq_iff _ _).mpr fun x ↦ ?_
  rw [leftTrivializedDiff_comp_val_apply hΦ, so3AlgEquiv.apply_symm_apply,
    clm_matrix_apply_eq_trace, ← so3AmbientGrad_def, ← coe_so3Hat x,
    ← Matrix.mul_assoc, Matrix.trace_mul_comm, trace_so3Hat_mul,
    Matrix.transpose_mul, Matrix.transpose_transpose, dotProduct_comm]

end SO3LieAlgebra

/-! ### 4. Rodrigues' Exponential Formula and Explicit `arcsin` Update -/

section Rodrigues

attribute [local instance] Matrix.linftyOpTopologicalSpace Matrix.linftyOpContinuousStar

/-- Cube law `(u^)^3 = -(u · u) • u^` for skew-symmetric `3 × 3` matrices. -/
theorem so3HatMatrix_pow_three (u : Fin 3 → ℝ) :
    (so3HatMatrix u) ^ 3 = -(u ⬝ᵥ u) • so3HatMatrix u := by
  refine Matrix.toLin'.injective (LinearMap.ext fun v ↦ ?_)
  simp only [pow_three, Matrix.toLin'_apply, ← Matrix.mulVec_mulVec, so3HatMatrix_mulVec,
    Matrix.smul_mulVec]
  ext i; fin_cases i <;> simp [cross_apply, dotProduct, Fin.sum_univ_three] <;> ring

/-- **Rodrigues' exponential formula**: for a unit vector `u ∈ ℝ³` (`u · u = 1`) and `θ ∈ ℝ`,
`exp(θ u^) = I + sin(θ) u^ + (1 - cos(θ)) (u^)^2`. -/
theorem rodrigues_exp {u : Fin 3 → ℝ} (hu : u ⬝ᵥ u = 1) (θ : ℝ) :
    NormedSpace.exp (θ • so3HatMatrix u) =
      (1 : Matrix (Fin 3) (Fin 3) ℝ) + Real.sin θ • so3HatMatrix u +
        (1 - Real.cos θ) • (so3HatMatrix u ^ 2) := by
  let S : Matrix (Fin 3) (Fin 3) ℝ := so3HatMatrix u
  have hS3 : S ^ 3 = -S := by simpa [S, hu] using so3HatMatrix_pow_three u
  let R : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun t ↦ 1 + Real.sin t • S + (1 - Real.cos t) • (S ^ 2)
  let f : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun t ↦ NormedSpace.exp (t • (-S)) * R t
  have hR_deriv : ∀ t : ℝ, HasDerivAt R (Real.cos t • S + Real.sin t • (S ^ 2)) t := by
    intro t
    have h1 : HasDerivAt (fun _ : ℝ ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ)) 0 t := hasDerivAt_const t _
    have h2 : HasDerivAt (fun τ : ℝ ↦ Real.sin τ • S) (Real.cos t • S) t :=
      (Real.hasDerivAt_sin t).smul_const S
    have h3 : HasDerivAt (fun τ : ℝ ↦ (1 - Real.cos τ) • (S ^ 2)) (Real.sin t • (S ^ 2)) t := by
      have hc : HasDerivAt (fun τ : ℝ ↦ 1 - Real.cos τ) (0 - -Real.sin t) t :=
        (hasDerivAt_const t (1 : ℝ)).sub (Real.hasDerivAt_cos t)
      simpa using hc.smul_const (S ^ 2)
    exact ((h1.add h2).add h3).congr_deriv (by rw [zero_add])
  have hf_deriv : ∀ t : ℝ, HasDerivAt f 0 t := by
    intro t
    have hexp : HasDerivAt (fun τ : ℝ ↦ NormedSpace.exp (τ • (-S)))
        (NormedSpace.exp (t • (-S)) * (-S)) t := hasDerivAt_exp_smul_const (-S) t
    refine (hexp.mul (hR_deriv t)).congr_deriv ?_
    have hSR : (-S) * R t = -(Real.cos t • S + Real.sin t • (S ^ 2)) := by
      have hS_pow : S * (S ^ 2) = -S := by rw [← pow_succ', hS3]
      simp only [R, neg_mul, mul_add, mul_one, mul_smul_comm, ← sq, hS_pow, smul_neg]
      module
    calc
      NormedSpace.exp (t • (-S)) * (-S) * R t +
          NormedSpace.exp (t • (-S)) * (Real.cos t • S + Real.sin t • (S ^ 2))
          = NormedSpace.exp (t • (-S)) *
              ((-S) * R t + (Real.cos t • S + Real.sin t • (S ^ 2))) := by
            simp only [mul_assoc, mul_add]
      _ = 0 := by rw [hSR, neg_add_cancel, mul_zero]
  have hf_const : f θ = f 0 := is_const_of_deriv_eq_zero
    (fun t ↦ (hf_deriv t).differentiableAt) (fun t ↦ (hf_deriv t).deriv) θ 0
  have hf0 : f 0 = 1 := by simp [f, R, NormedSpace.exp_zero]
  have hprod : NormedSpace.exp (-(θ • S)) * R θ = 1 := by
    have h := hf_const.trans hf0
    simpa [f, smul_neg] using h
  have hinv : NormedSpace.exp (θ • S) * NormedSpace.exp (-(θ • S)) = 1 := by
    let _ : NormedAlgebra ℚ (Matrix (Fin 3) (Fin 3) ℝ) := TauCeti.normedAlgebraRatOfReal
    rw [← NormedSpace.exp_add_of_commute (Commute.refl (θ • S)).neg_right,
      add_neg_cancel, NormedSpace.exp_zero]
  calc
    NormedSpace.exp (θ • S) = NormedSpace.exp (θ • S) * (NormedSpace.exp (-(θ • S)) * R θ) := by
      rw [hprod, mul_one]
    _ = (NormedSpace.exp (θ • S) * NormedSpace.exp (-(θ • S))) * R θ := (mul_assoc _ _ _).symm
    _ = R θ := by rw [hinv, one_mul]

/-- Explicit `arcsin` update map `F_k = exp((arcsin ‖a‖ / ‖a‖) a^) ∈ SO(3)` solving
`(F_k J_d - J_d F_k^T)^∨ = a` for `J = I` (`J_d = (1/2) I`). -/
def so3ExplicitUpdate (a : Fin 3 → ℝ) : Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  mulInvariantExp (I := so3I)
    (so3AlgEquiv.symm ((Real.arcsin ‖WithLp.toLp 2 a‖ / ‖WithLp.toLp 2 a‖) • a))

theorem so3ExplicitUpdate_def (a : Fin 3 → ℝ) :
    so3ExplicitUpdate a =
      mulInvariantExp (I := so3I)
        (so3AlgEquiv.symm ((Real.arcsin ‖WithLp.toLp 2 a‖ / ‖WithLp.toLp 2 a‖) • a)) := by rfl

theorem coe_so3ExplicitUpdate (a : Fin 3 → ℝ) :
    (so3ExplicitUpdate a : Matrix (Fin 3) (Fin 3) ℝ) =
      NormedSpace.exp ((Real.arcsin ‖WithLp.toLp 2 a‖ / ‖WithLp.toLp 2 a‖) • so3HatMatrix a) := by
  rw [so3ExplicitUpdate_def, coe_mulInvariantExp_so3AlgEquiv_symm, so3HatMatrix_smul]

private lemma dotProduct_self_eq_norm_toLp_sq (a : Fin 3 → ℝ) :
    a ⬝ᵥ a = ‖WithLp.toLp 2 a‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 ↦ ℝ) (WithLp.toLp 2 a)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change a i * a i = ‖a i‖ ^ 2
  rw [Real.norm_eq_abs, sq_abs, sq]

/-- Closed-form skew part of `so3ExplicitUpdate`: for any `a ∈ ℝ³` with `‖a‖ ≤ 1`,
`(1 / 2) * (F_k - F_kᵀ)^∨ = a`. -/
theorem so3ExplicitUpdate_eq_skewPart {a : Fin 3 → ℝ} (ha : ‖WithLp.toLp 2 a‖ ≤ 1) :
    (1 / 2 : ℝ) •
        so3VeeMatrix
          ((so3ExplicitUpdate a : Matrix (Fin 3) (Fin 3) ℝ) -
            (so3ExplicitUpdate a : Matrix (Fin 3) (Fin 3) ℝ)ᵀ) = a := by
  rw [coe_so3ExplicitUpdate]
  by_cases ha0 : a = 0
  · subst ha0; simp [NormedSpace.exp_zero]
  · have hnorm_pos : 0 < ‖WithLp.toLp 2 a‖ := by
      rw [norm_pos_iff]
      exact fun h0 ↦ ha0 (WithLp.toLp_injective 2 (h0.trans (WithLp.toLp_zero 2).symm))
    let r : ℝ := ‖WithLp.toLp 2 a‖
    have hr' : r ≠ 0 := hnorm_pos.ne'
    let u : Fin 3 → ℝ := r⁻¹ • a
    have hu : u ⬝ᵥ u = 1 := by
      simp only [u, dotProduct_smul, smul_dotProduct, smul_eq_mul, dotProduct_self_eq_norm_toLp_sq]
      change r⁻¹ * (r⁻¹ * r ^ 2) = 1
      field_simp [hr']
    have hsmul : (Real.arcsin r / r) • so3HatMatrix a = Real.arcsin r • so3HatMatrix u := by
      simp only [u, so3HatMatrix_smul, smul_smul, div_eq_mul_inv]
    rw [hsmul, rodrigues_exp hu (Real.arcsin r)]
    have hsqT : (so3HatMatrix u ^ 2)ᵀ = so3HatMatrix u ^ 2 := by
      rw [pow_two, Matrix.transpose_mul, so3HatMatrix_transpose, neg_mul_neg, ← pow_two]
    have hsub :
        ((1 : Matrix (Fin 3) (Fin 3) ℝ) + Real.sin (Real.arcsin r) • so3HatMatrix u +
            (1 - Real.cos (Real.arcsin r)) • (so3HatMatrix u ^ 2)) -
          ((1 : Matrix (Fin 3) (Fin 3) ℝ) + Real.sin (Real.arcsin r) • so3HatMatrix u +
            (1 - Real.cos (Real.arcsin r)) • (so3HatMatrix u ^ 2))ᵀ =
          (2 * Real.sin (Real.arcsin r)) • so3HatMatrix u := by
      simp only [Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_smul,
        so3HatMatrix_transpose, hsqT, smul_neg]
      module
    rw [hsub, Real.sin_arcsin (by linarith [norm_nonneg (WithLp.toLp 2 a)]) ha,
      so3VeeMatrix_smul, so3VeeMatrix_so3HatMatrix]
    ext i
    simp only [Pi.smul_apply, smul_eq_mul, u]
    dsimp only [r]
    field_simp [hr']

/-- Explicit momentum-equation solution for `J = I` (`J_d = (1/2) I`): for `‖a‖ ≤ 1`,
`(F_k J_d - J_d F_k^T)^∨ = a` for `F_k = so3ExplicitUpdate a`. -/
theorem so3ExplicitUpdate_solves_momentum {a : Fin 3 → ℝ} (ha : ‖WithLp.toLp 2 a‖ ≤ 1) :
    so3VeeMatrix
        ((so3ExplicitUpdate a : Matrix (Fin 3) (Fin 3) ℝ) * so3Jd 1 -
          so3Jd 1 * (so3ExplicitUpdate a : Matrix (Fin 3) (Fin 3) ℝ)ᵀ) = a := by
  rw [so3Jd_one, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul, ← smul_sub,
    so3VeeMatrix_smul]
  exact so3ExplicitUpdate_eq_skewPart ha

end Rodrigues

end Papers.arxiv_2103_14166
