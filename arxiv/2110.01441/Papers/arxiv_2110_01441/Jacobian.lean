/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luigi Negro, "Sample distribution theory
   using Coarea Formula", arXiv:2110.01441v1, https://arxiv.org/abs/2110.01441v1. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_01441.Preliminaries
public import TauCeti.Analysis.InnerProductSpace.NormDet
public import TauCeti.Analysis.InnerProductSpace.SingularValues

import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import TauCeti.LinearAlgebra.ExteriorPower.Plucker

/-!
# The `m`-Dimensional Jacobian (`\label{k-Jac}`, Definition 3.1)

This module formalizes Definition 3.1 (`\label{k-Jac}`) and the accompanying Jacobian identities in
Section 3 (`\label{Section AC}`, lines 268–331) of Luigi Negro, *"Sample distribution theory using
Coarea Formula"* (`arXiv:2110.01441`):

1. `mJacobianLinear L m` and `mJacobian m φ x` defined via singular values (`∏_{i < m} σ_i(L)`),
   with nonnegativity and rank characterization `J_m L = 0 ↔ rank L < m`.
2. Identification with `normDet` and `adjoint.normDet` at `m = k` and `m = n`, Cauchy–Binet Gram
   determinants `√(det (Jφᵀ Jφ))` and `√(det (Jφ Jφᵀ))`, Plücker minor-sum formulas, and the
   general rank-constrained minor-sum identity `J_m L = √(∑_{B : m×m} (det B)²)`.
3. Square specialization `J_k φ = |det Jφ|`, scalar gradient specialization `J_1 φ = ‖Dφ‖`, and
   Cartesian graph formulas `J_k (x, ψ(x)) = √(det (I_k + Jψᵀ Jψ)) = √(1 + ∑_B (det B)²)` (and
   `√(1 + ‖Dψ‖²)` for scalar `ψ`).

## Main declarations

* `Papers.arxiv_2110_01441.mJacobianLinear`
* `Papers.arxiv_2110_01441.mJacobian`
* `Papers.arxiv_2110_01441.mJacobianLinear_eq_zero_iff`
* `Papers.arxiv_2110_01441.mJacobianLinear_eq_sqrt_det_gram`
* `Papers.arxiv_2110_01441.mJacobianLinear_eq_sqrt_sum_minor_sq_of_finrank_le`
* `Papers.arxiv_2110_01441.mJacobian_cartesianGraph_det`
* `Papers.arxiv_2110_01441.mJacobian_cartesianGraph_sum_minor_sq`
* `Papers.arxiv_2110_01441.mJacobian_normalGraph`

## Source correspondence

* `SamplingDistrTheory.tex` (`\label{k-Jac}`, Definition 3.1 and
  Section 3 remarks, lines 268–331).
-/

public section

noncomputable section

open MeasureTheory Set Filter Metric Module Function
open scoped ENNReal NNReal Topology RealInnerProductSpace

namespace Papers.arxiv_2110_01441

section MJacobian

/-- The `m`-dimensional Jacobian `J_m L` of a linear map `L` between finite-dimensional real
inner product spaces, defined as the product `∏ i ∈ Finset.range m, L.singularValues i` of its
first `m` singular values (vanishing when `rank L < m`). -/
def mJacobianLinear {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] (L : E →ₗ[ℝ] F) (m : ℕ) : ℝ :=
  ∏ i ∈ Finset.range m, L.singularValues i

/-- Definitional unfolding of `mJacobianLinear`. -/
theorem mJacobianLinear_def {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] (L : E →ₗ[ℝ] F) (m : ℕ) :
    mJacobianLinear L m = ∏ i ∈ Finset.range m, L.singularValues i :=
  by rfl

/-- The `m`-dimensional Jacobian `J_m φ(x)` of a map `φ` at `x` (using the totalized Fréchet
derivative `fderiv ℝ φ x`, which exists `volume`-a.e. for locally Lipschitz maps by Rademacher's
theorem). -/
def mJacobian {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] (m : ℕ) (φ : E → F) (x : E) : ℝ :=
  mJacobianLinear (fderiv ℝ φ x).toLinearMap m

/-- Definitional unfolding of `mJacobian`. -/
theorem mJacobian_def {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] (m : ℕ) (φ : E → F) (x : E) :
    mJacobian m φ x = mJacobianLinear (fderiv ℝ φ x).toLinearMap m :=
  by rfl

/-- `mJacobianLinear` is always nonnegative. -/
theorem mJacobianLinear_nonneg {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] (L : E →ₗ[ℝ] F) (m : ℕ) :
    0 ≤ mJacobianLinear L m :=
  Finset.prod_nonneg fun i _ ↦ L.singularValues_nonneg i

/-- `mJacobian` is always nonnegative. -/
theorem mJacobian_nonneg {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] (m : ℕ) (φ : E → F) (x : E) :
    0 ≤ mJacobian m φ x :=
  mJacobianLinear_nonneg _ m

/-- `mJacobianLinear L 0 = 1`. -/
@[simp]
theorem mJacobianLinear_zero {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] (L : E →ₗ[ℝ] F) :
    mJacobianLinear L 0 = 1 := by
  simp [mJacobianLinear]

/-- `mJacobianLinear L m = 0` if and only if `rank L < m`. -/
theorem mJacobianLinear_eq_zero_iff {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] (L : E →ₗ[ℝ] F) (m : ℕ) :
    mJacobianLinear L m = 0 ↔ Module.finrank ℝ (LinearMap.range L) < m := by
  rw [mJacobianLinear_def, Finset.prod_eq_zero_iff]
  simp only [Finset.mem_range, LinearMap.singularValues_eq_zero_iff_le_finrank_range]
  constructor
  · rintro ⟨i, him, hri⟩
    exact lt_of_le_of_lt hri him
  · intro hm
    exact ⟨Module.finrank ℝ (LinearMap.range L), hm, le_rfl⟩

/-- `0 < mJacobianLinear L m` if and only if `m ≤ rank L`. -/
theorem mJacobianLinear_pos_iff {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] (L : E →ₗ[ℝ] F) (m : ℕ) :
    0 < mJacobianLinear L m ↔ m ≤ Module.finrank ℝ (LinearMap.range L) := by
  rw [(mJacobianLinear_nonneg L m).lt_iff_ne', ne_comm]
  constructor
  · intro hne
    by_contra hlt
    exact hne ((mJacobianLinear_eq_zero_iff L m).mpr (not_le.mp hlt)).symm
  · intro hle heq
    exact not_lt.mpr hle ((mJacobianLinear_eq_zero_iff L m).mp heq.symm)

/-- When `m = finrank ℝ E`, `mJacobianLinear L (finrank ℝ E)` coincides with `L.normDet`. -/
@[simp]
theorem mJacobianLinear_eq_normDet {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] (L : E →ₗ[ℝ] F) :
    mJacobianLinear L (finrank ℝ E) = L.normDet :=
  (L.normDet_eq_prod_singularValues).symm

/-- For `φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)`, `mJacobian k φ x` equals
`(fderiv ℝ φ x).normDet`. -/
@[simp]
theorem mJacobian_fin_source_eq_normDet {k n : ℕ}
    (φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin k)) :
    mJacobian k φ x = (fderiv ℝ φ x).normDet := by
  simpa [mJacobian_def, finrank_euclideanSpace_fin] using
    mJacobianLinear_eq_normDet (fderiv ℝ φ x).toLinearMap

/-- When `m = finrank ℝ F`, `mJacobianLinear L (finrank ℝ F)` coincides with `L.adjoint.normDet`. -/
@[simp]
theorem mJacobianLinear_eq_adjoint_normDet {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] (L : E →ₗ[ℝ] F) :
    mJacobianLinear L (finrank ℝ F) = L.adjoint.normDet := by
  rw [mJacobianLinear_def]
  simp_rw [← L.singularValues_adjoint]
  exact (L.adjoint.normDet_eq_prod_singularValues).symm

/-- For `φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)`, `mJacobian n φ x` equals
`(fderiv ℝ φ x).adjoint.normDet`. -/
@[simp]
theorem mJacobian_fin_target_eq_adjoint_normDet {k n : ℕ}
    (φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin k)) :
    mJacobian n φ x = (fderiv ℝ φ x).adjoint.normDet := by
  have h1 : mJacobian n φ x = (fderiv ℝ φ x).toLinearMap.adjoint.normDet := by
    simpa [mJacobian_def, finrank_euclideanSpace_fin] using
      mJacobianLinear_eq_adjoint_normDet (fderiv ℝ φ x).toLinearMap
  exact h1.trans (congrArg LinearMap.normDet (ContinuousLinearMap.adjoint_toLinearMap _).symm)

/-- Cauchy–Binet Gram determinant formula for `m = finrank ℝ E`:
`J_k L = √(det (Lᵀ L))` expressed via the standard orthonormal basis of `EuclideanSpace ℝ (Fin k)`.
-/
theorem mJacobianLinear_eq_sqrt_det_gram {k n : ℕ}
    (L : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) :
    mJacobianLinear L k =
      Real.sqrt (Matrix.gram ℝ fun i : Fin k ↦ L (EuclideanSpace.basisFun (Fin k) ℝ i)).det := by
  have hsq := L.normDet_sq_eq_det_gram (EuclideanSpace.basisFun (Fin k) ℝ)
  simp only [RCLike.ofReal_real_eq_id, id_eq] at hsq
  have h1 : mJacobianLinear L k = L.normDet := by
    simpa [finrank_euclideanSpace_fin] using mJacobianLinear_eq_normDet L
  rw [h1, ← Real.sqrt_sq L.normDet_nonneg, hsq]

/-- Cauchy–Binet Gram determinant formula for `m = finrank ℝ F`:
`J_n L = √(det (L Lᵀ))` expressed via the standard orthonormal basis of `EuclideanSpace ℝ (Fin n)`.
-/
theorem mJacobianLinear_adjoint_eq_sqrt_det_gram {k n : ℕ}
    (L : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) :
    mJacobianLinear L n =
      Real.sqrt
        (Matrix.gram ℝ fun i : Fin n ↦ L.adjoint (EuclideanSpace.basisFun (Fin n) ℝ i)).det := by
  have hsq := L.adjoint.normDet_sq_eq_det_gram (EuclideanSpace.basisFun (Fin n) ℝ)
  simp only [RCLike.ofReal_real_eq_id, id_eq] at hsq
  have h1 : mJacobianLinear L n = L.adjoint.normDet := by
    simpa [finrank_euclideanSpace_fin] using mJacobianLinear_eq_adjoint_normDet L
  rw [h1, ← Real.sqrt_sq L.adjoint.normDet_nonneg, hsq]

private lemma toMatrix_euclidean_apply {k n : ℕ}
    (L : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) (j : Fin n) (i : Fin k) :
    LinearMap.toMatrix (EuclideanSpace.basisFun (Fin k) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin n) ℝ).toBasis L j i =
      (L (EuclideanSpace.basisFun (Fin k) ℝ i)).ofLp j := by
  rw [LinearMap.toMatrix_apply]
  exact EuclideanSpace.basisFun_repr (Fin n) ℝ _ j

private lemma gram_eq_toMatrix_transpose_mul {k n : ℕ}
    (L : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) :
    let M := LinearMap.toMatrix (EuclideanSpace.basisFun (Fin k) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin n) ℝ).toBasis L
    Matrix.gram ℝ (fun i : Fin k ↦ L (EuclideanSpace.basisFun (Fin k) ℝ i)) = M.transpose * M := by
  intro M; ext i j
  simp [M, Matrix.gram_apply, Matrix.mul_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
    toMatrix_euclidean_apply, mul_comm]

private lemma gram_adjoint_eq_toMatrix_mul_transpose {k n : ℕ}
    (L : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) :
    let M := LinearMap.toMatrix (EuclideanSpace.basisFun (Fin k) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin n) ℝ).toBasis L
    Matrix.gram ℝ (fun i : Fin n ↦ L.adjoint (EuclideanSpace.basisFun (Fin n) ℝ i)) =
      M * M.transpose := by
  intro M
  have hadj (p : Fin n) (r : Fin k) :
      (L.adjoint (EuclideanSpace.basisFun (Fin n) ℝ p)).ofLp r = M p r := by
    have h1 : (L.adjoint (EuclideanSpace.basisFun (Fin n) ℝ p)).ofLp r =
        ⟪EuclideanSpace.basisFun (Fin k) ℝ r,
          L.adjoint (EuclideanSpace.basisFun (Fin n) ℝ p)⟫ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [EuclideanSpace.basisFun_apply]
    rw [h1, LinearMap.adjoint_inner_right, EuclideanSpace.inner_eq_star_dotProduct]
    simp [M, toMatrix_euclidean_apply, EuclideanSpace.basisFun_apply]
  ext i j
  rw [Matrix.gram_apply, Matrix.mul_apply, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, star_trivial, hadj, Matrix.transpose_apply, mul_comm]

private lemma det_submatrix_transpose_mul_eq_sum_minor_sq {k n m : ℕ}
    (M : Matrix (Fin n) (Fin k) ℝ) (t : Fin m ↪o Fin k) :
    ((M.transpose * M).submatrix t t).det =
      ∑ s : Fin m ↪o Fin n, (M.submatrix s t).det ^ 2 := by
  let B : Matrix (Fin m) (Fin n) ℝ := Matrix.of fun i r ↦ M r (t i)
  have hB : (M.transpose * M).submatrix t t = B * B.transpose := by
    ext i j; simp [B, Matrix.mul_apply]
  rw [hB, Matrix.det_mul_transpose_eq_sum_plucker_sq B]
  refine (Fintype.sum_equiv Set.powersetCard.ofFinEmbEquiv _ _ fun s ↦ ?_).symm
  rw [TauCeti.plucker_apply, ← Matrix.det_transpose]
  congr 2; ext a b; simp [B]

private lemma sum_powersetCard_eq_sum_orderEmb {k m : ℕ} (g : Finset (Fin k) → ℝ) :
    (∑ t ∈ Finset.powersetCard m (Finset.univ : Finset (Fin k)), g t) =
      ∑ t : Fin m ↪o Fin k, g (Set.powersetCard.ofFinEmbEquiv t).1 := by
  rw [← Finset.sum_coe_sort (Finset.powersetCard m Finset.univ)]
  exact (Fintype.sum_equiv (Set.powersetCard.ofFinEmbEquiv.trans
    (Equiv.subtypeEquivRight fun _ ↦ by simp [Set.powersetCard])) _ _ fun _ ↦ rfl).symm

private lemma sum_minor_sq_eq_coeff_det_one_add_X_smul {k p m : ℕ}
    (A : Matrix (Fin p) (Fin k) ℝ) :
    (∑ t : Fin m ↪o Fin k, ∑ s : Fin m ↪o Fin p, (A.submatrix s t).det ^ 2) =
      (1 + (Polynomial.X : Polynomial ℝ) • (A.transpose * A).map Polynomial.C).det.coeff m := by
  rw [Matrix.coeff_det_one_add_X_smul_eq_sum_minors, sum_powersetCard_eq_sum_orderEmb]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  let t₀ : Fin m ↪o Fin k := t
  let s₀ := (Set.powersetCard.ofFinEmbEquiv t₀).1
  have hcard : s₀.card = m := (Set.powersetCard.ofFinEmbEquiv t₀).2
  have heq : s₀.orderEmbOfFin hcard = t₀ := by
    rw [← Set.powersetCard.ofFinEmbEquiv_symm_apply, Equiv.symm_apply_apply]
  let e : Fin m ≃ ↥s₀ := (s₀.orderIsoOfFin hcard).toEquiv
  have hsub : ((A.transpose * A).submatrix (Subtype.val : ↥s₀ → Fin k) Subtype.val).det =
      ((A.transpose * A).submatrix t₀ t₀).det := by
    have h1 := (Matrix.det_submatrix_equiv_self e
      ((A.transpose * A).submatrix (Subtype.val : ↥s₀ → Fin k) Subtype.val)).symm
    have hfun : (Subtype.val ∘ e) = t₀ := by
      funext i
      change ((s₀.orderIsoOfFin hcard) i : Fin k) = t₀ i
      rw [Finset.coe_orderIsoOfFin_apply, heq]
    simpa [Matrix.submatrix_submatrix, hfun] using h1
  rw [hsub, det_submatrix_transpose_mul_eq_sum_minor_sq]

private lemma prod_one_add_C_mul_X_coeff {ι : Type*} (s : Finset ι) (a : ι → ℝ) :
    (∀ k, s.card < k → (∏ i ∈ s, (1 + Polynomial.C (a i) * Polynomial.X)).coeff k = 0) ∧
      (∏ i ∈ s, (1 + Polynomial.C (a i) * Polynomial.X)).coeff s.card = ∏ i ∈ s, a i := by
  classical
  induction s using Finset.induction with
  | empty =>
      simp only [Finset.prod_empty, Finset.card_empty, Polynomial.coeff_one]
      exact ⟨fun k hk ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hk.ne', rfl⟩
  | @insert x s hx ih =>
      rw [Finset.prod_insert hx, Finset.card_insert_of_notMem hx, Finset.prod_insert hx]
      have hmul (P : Polynomial ℝ) (k : ℕ) :
          ((1 + Polynomial.C (a x) * Polynomial.X) * P).coeff (k + 1) =
            P.coeff (k + 1) + a x * P.coeff k := by
        rw [add_mul, one_mul, Polynomial.coeff_add, mul_assoc, Polynomial.coeff_C_mul,
          Polynomial.coeff_X_mul]
      refine ⟨fun k hk ↦ ?_, ?_⟩
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
        rw [hmul, ih.1 (m + 1) (by omega), ih.1 m (by omega), mul_zero, add_zero]
      · rw [hmul, ih.1 (s.card + 1) (Nat.lt_succ_self _), ih.2, zero_add]

private lemma toMatrix_linearIsometryEquiv_ortho {n : ℕ}
    (U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) :
    let e := EuclideanSpace.basisFun (Fin n) ℝ
    let Q := LinearMap.toMatrix e.toBasis e.toBasis (U : _ →ₗ[ℝ] _)
    Q.transpose * Q = 1 ∧ Q * Q.transpose = 1 := by
  intro e Q
  let UL : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) := U.toLinearEquiv.toLinearMap
  let UsL : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    U.symm.toLinearEquiv.toLinearMap
  have hadj : LinearMap.adjoint UL = UsL :=
    ((LinearMap.eq_adjoint_iff UsL UL).mpr fun x y ↦
      (U.inner_map_map (U.symm x) y).symm.trans (by simp [UL])).symm
  have hconj := LinearMap.toMatrix_adjoint e e UL
  simp only [Matrix.conjTranspose_eq_transpose_of_trivial] at hconj
  constructor
  · rw [show Q = LinearMap.toMatrix e.toBasis e.toBasis UL from rfl, ← hconj, hadj,
      ← LinearMap.toMatrix_comp e.toBasis e.toBasis e.toBasis]
    have hid : UsL ∘ₗ UL = LinearMap.id := by ext x; simp [UsL, UL]
    rw [hid, LinearMap.toMatrix_id]
  · rw [show Q = LinearMap.toMatrix e.toBasis e.toBasis UL from rfl, ← hconj, hadj,
      ← LinearMap.toMatrix_comp e.toBasis e.toBasis e.toBasis]
    have hid : UL ∘ₗ UsL = LinearMap.id := by ext x; simp [UL, UsL]
    rw [hid, LinearMap.toMatrix_id]

/-- Cauchy–Binet Plücker minor-sum formula for `m = k` (`SamplingDistrTheory.tex`, lines 276–285):
`J_k L` equals `√(∑ s, (det M_{s, :})²)` over all `k × k` row minors of the Jacobian matrix `M`.
-/
theorem mJacobianLinear_eq_sqrt_sum_plucker_sq {k n : ℕ}
    (L : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) :
    let M := LinearMap.toMatrix (EuclideanSpace.basisFun (Fin k) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin n) ℝ).toBasis L
    mJacobianLinear L k = Real.sqrt (∑ s : Fin k ↪o Fin n, (M.submatrix s id).det ^ 2) := by
  intro M
  rw [mJacobianLinear_eq_sqrt_det_gram, gram_eq_toMatrix_transpose_mul]
  have hM := det_submatrix_transpose_mul_eq_sum_minor_sq M
    (RelEmbedding.refl (· ≤ · : Fin k → Fin k → Prop))
  simpa [Matrix.submatrix_id_id] using congrArg Real.sqrt hM

/-- Cauchy–Binet Plücker minor-sum formula for `m = n` (`SamplingDistrTheory.tex`, lines 276–285):
`J_n L` equals `√(∑ t, (det M_{:, t})²)` over all `n × n` column minors of `M`. -/
theorem mJacobianLinear_adjoint_eq_sqrt_sum_plucker_sq {k n : ℕ}
    (L : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) :
    let M := LinearMap.toMatrix (EuclideanSpace.basisFun (Fin k) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin n) ℝ).toBasis L
    mJacobianLinear L n = Real.sqrt (∑ t : Fin n ↪o Fin k, (M.submatrix id t).det ^ 2) := by
  intro M
  rw [mJacobianLinear_adjoint_eq_sqrt_det_gram, gram_adjoint_eq_toMatrix_mul_transpose]
  let B := M.transpose
  let idEmb : Fin n ↪o Fin n := RelEmbedding.refl (· ≤ · : Fin n → Fin n → Prop)
  have hB : M * M.transpose = (B.transpose * B).submatrix idEmb idEmb := by
    ext i j; simp [B, idEmb]
  rw [hB, det_submatrix_transpose_mul_eq_sum_minor_sq B idEmb]
  congr 1; refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [← Matrix.det_transpose]; congr 2

/-- Rank-constrained `m × m` minor sum formula (`SamplingDistrTheory.tex`, lines 276–285):
if `rank L ≤ m`, then `J_m L = √(∑ t, ∑ s, (det M_{s, t})²)`. -/
theorem mJacobianLinear_eq_sqrt_sum_minor_sq_of_finrank_le {k n m : ℕ}
    (L : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (hL : Module.finrank ℝ (LinearMap.range L) ≤ m) :
    let M := LinearMap.toMatrix (EuclideanSpace.basisFun (Fin k) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin n) ℝ).toBasis L
    mJacobianLinear L m =
      Real.sqrt (∑ t : Fin m ↪o Fin k, ∑ s : Fin m ↪o Fin n, (M.submatrix s t).det ^ 2) := by
  intro M
  let ek := EuclideanSpace.basisFun (Fin k) ℝ; let en := EuclideanSpace.basisFun (Fin n) ℝ
  obtain ⟨U, V, hUV⟩ := L.exists_linearIsometryEquiv_eq_comp_toLin_comp ek en
  simp only [RCLike.ofReal_real_eq_id, id_eq] at hUV
  let PU := LinearMap.toMatrix en.toBasis en.toBasis (U : _ →ₗ[ℝ] _)
  let PV := LinearMap.toMatrix ek.toBasis ek.toBasis (V : _ →ₗ[ℝ] _)
  let D : Matrix (Fin n) (Fin k) ℝ := Matrix.of fun j i ↦
    if (j : ℕ) = (i : ℕ) then L.singularValues (i : ℕ) else 0
  have hM_eq : M = PU * D * PV := by
    dsimp [M, PU, PV, D]
    nth_rw 1 [hUV]; rw [LinearMap.toMatrix_comp ek.toBasis en.toBasis en.toBasis,
      LinearMap.toMatrix_comp ek.toBasis ek.toBasis en.toBasis, LinearMap.toMatrix_toLin,
      Matrix.mul_assoc]
  obtain ⟨hPU, -⟩ := toMatrix_linearIsometryEquiv_ortho U
  obtain ⟨hPV2, -⟩ := toMatrix_linearIsometryEquiv_ortho V
  have hMTM : M.transpose * M = PV.transpose * (D.transpose * D) * PV := by
    rw [hM_eq, Matrix.transpose_mul, Matrix.transpose_mul]
    calc PV.transpose * (D.transpose * PU.transpose) * (PU * D * PV)
        = PV.transpose * (D.transpose * (PU.transpose * PU) * D) * PV := by
          simp only [Matrix.mul_assoc]
      _ = PV.transpose * (D.transpose * D) * PV := by rw [hPU, Matrix.mul_one]
  have hDTD : D.transpose * D = Matrix.diagonal (fun i : Fin k ↦ L.singularValues i ^ 2) := by
    ext i j; simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply, D,
      Matrix.of_apply]
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte]
      by_cases hin : (i : ℕ) < n
      · rw [Finset.sum_eq_single ⟨i, hin⟩ (fun r _ hr ↦ by
            have hne : (r : ℕ) ≠ i := fun h ↦ hr (Fin.ext h)
            simp [hne]) (fun h ↦ absurd (Finset.mem_univ _) h)]
        simp [sq]
      · have h0 : L.singularValues i = 0 := L.singularValues_of_finrank_le_right
          (by simpa [finrank_euclideanSpace_fin] using le_of_not_gt hin)
        simp [h0, fun r : Fin n ↦ show (r : ℕ) ≠ i from fun h ↦ hin (h ▸ r.isLt)]
    · simp only [hij, ↓reduceIte]; refine Finset.sum_eq_zero fun r _ ↦ ?_
      split_ifs with h1 h2
      · exact False.elim (hij (Fin.ext (h1.symm.trans h2)))
      all_goals ring
  have hpoly_det :
      (1 + (Polynomial.X : Polynomial ℝ) • (M.transpose * M).map Polynomial.C).det =
        ∏ i : Fin k, (1 + Polynomial.C (L.singularValues i ^ 2) * Polynomial.X) := by
    have h1 : PV.transpose.map Polynomial.C * PV.map Polynomial.C =
        (1 : Matrix (Fin k) (Fin k) _) := by
      simpa [Matrix.map_mul] using congrArg (Matrix.map · Polynomial.C) hPV2
    have hconj : 1 + (Polynomial.X : Polynomial ℝ) • (M.transpose * M).map Polynomial.C =
        PV.transpose.map Polynomial.C *
          (1 + (Polynomial.X : Polynomial ℝ) • (D.transpose * D).map Polynomial.C) *
          PV.map Polynomial.C := by
      calc 1 + (Polynomial.X : Polynomial ℝ) • (M.transpose * M).map Polynomial.C
          = PV.transpose.map Polynomial.C * PV.map Polynomial.C +
              (Polynomial.X : Polynomial ℝ) • (PV.transpose.map Polynomial.C *
                ((D.transpose * D).map Polynomial.C * PV.map Polynomial.C)) := by
            rw [h1, hMTM, Matrix.map_mul, Matrix.map_mul, Matrix.mul_assoc]
        _ = PV.transpose.map Polynomial.C * (PV.map Polynomial.C +
              (Polynomial.X : Polynomial ℝ) • ((D.transpose * D).map Polynomial.C *
                PV.map Polynomial.C)) := by
            rw [Matrix.mul_add, Matrix.mul_smul]
        _ = PV.transpose.map Polynomial.C *
              (1 + (Polynomial.X : Polynomial ℝ) • (D.transpose * D).map Polynomial.C) *
              PV.map Polynomial.C := by
            rw [Matrix.mul_assoc, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul]
    rw [hconj, Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, h1,
      Matrix.det_one, one_mul, hDTD]
    have hdiag : (1 + (Polynomial.X : Polynomial ℝ) • (Matrix.diagonal fun i : Fin k ↦
        L.singularValues i ^ 2).map Polynomial.C) =
        Matrix.diagonal fun i : Fin k ↦
          1 + Polynomial.C (L.singularValues i ^ 2) * Polynomial.X := by
      ext i j; by_cases hij : i = j <;> simp [hij, mul_comm Polynomial.X]
    rw [hdiag, Matrix.det_diagonal]
  let S : Finset (Fin k) := Finset.univ.filter fun i : Fin k ↦ (i : ℕ) < m
  have hprod_S : (∏ i : Fin k, (1 + Polynomial.C (L.singularValues i ^ 2) * Polynomial.X)) =
      ∏ i ∈ S, (1 + Polynomial.C (L.singularValues i ^ 2) * Polynomial.X) := by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin k ↦ (i : ℕ) < m)]
    have h1 : (∏ i ∈ Finset.univ.filter (fun i : Fin k ↦ ¬ (i : ℕ) < m),
        (1 + Polynomial.C (L.singularValues i ^ 2) * Polynomial.X)) = 1 :=
      Finset.prod_eq_one fun i hi ↦ by
        have him : m ≤ (i : ℕ) := by simpa using (Finset.mem_filter.mp hi).2
        have h0 : L.singularValues i = 0 :=
          (L.singularValues_eq_zero_iff_le_finrank_range).mpr (hL.trans him)
        simp [h0]
    rw [h1, mul_one]
  rw [sum_minor_sq_eq_coeff_det_one_add_X_smul M, hpoly_det, hprod_S]
  by_cases hmk : m ≤ k
  · have hScard : S.card = m := by
      have hbij : S = (Finset.range m).attach.image fun j ↦ ⟨j.1,
          (Finset.mem_range.mp j.2).trans_le hmk⟩ := by
        ext i; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_attach, Subtype.exists, Finset.mem_range]
        exact ⟨fun h ↦ ⟨i.1, h, Fin.ext rfl⟩, fun ⟨a, ha, haeq⟩ ↦ haeq ▸ ha⟩
      rw [hbij, Finset.card_image_of_injective _ (fun a b h ↦ Subtype.ext (congrArg Fin.val h)),
        Finset.card_attach, Finset.card_range]
    have hcoeff := hScard ▸ (prod_one_add_C_mul_X_coeff S fun i ↦ L.singularValues i ^ 2).2
    rw [hcoeff]
    have hprod_sq : (∏ i ∈ S, L.singularValues i ^ 2) = mJacobianLinear L m ^ 2 := by
      rw [mJacobianLinear_def, Finset.prod_pow]; congr 1
      refine Finset.prod_bij (fun i _ ↦ (i : ℕ)) (fun i hi ↦ Finset.mem_range.mpr
        (Finset.mem_filter.mp hi).2) (fun _ _ _ _ h ↦ Fin.ext h) (fun j hj ↦
          ⟨⟨j, (Finset.mem_range.mp hj).trans_le hmk⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hj⟩, rfl⟩)
        fun _ _ ↦ rfl
    rw [hprod_sq, Real.sqrt_sq (mJacobianLinear_nonneg L m)]
  · have hSlt : S.card < m := (Finset.card_filter_le _ _).trans_lt
      (by simpa using Nat.lt_of_not_ge hmk)
    rw [(prod_one_add_C_mul_X_coeff S _).1 m hSlt, Real.sqrt_zero, mJacobianLinear_eq_zero_iff]
    refine (LinearMap.finrank_range_le L).trans_lt ?_
    simpa [finrank_euclideanSpace_fin] using Nat.lt_of_not_ge hmk

/-- In the square case `k = n = m`, `mJacobian k φ x = |(fderiv ℝ φ x).det|`. -/
theorem mJacobian_eq_abs_det {k : ℕ}
    (φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)) (x : EuclideanSpace ℝ (Fin k)) :
    mJacobian k φ x = |(fderiv ℝ φ x).det| := by
  rw [mJacobian_fin_source_eq_normDet]
  exact LinearMap.normDet_eq_abs_det (fderiv ℝ φ x).toLinearMap

/-- In the one-dimensional codomain case `n = m = 1`, `mJacobian 1 φ x = ‖fderiv ℝ φ x‖`. -/
theorem mJacobian_one_eq_norm_fderiv {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (φ : E → ℝ) (x : E) :
    mJacobian 1 φ x = ‖fderiv ℝ φ x‖ := by
  have h1 : (1 : ℕ) = finrank ℝ ℝ := (finrank_self ℝ).symm
  have hadj : mJacobian 1 φ x = (fderiv ℝ φ x).adjoint.normDet := by
    change mJacobianLinear (fderiv ℝ φ x).toLinearMap 1 = (fderiv ℝ φ x).toLinearMap.adjoint.normDet
    rw [h1]; exact mJacobianLinear_eq_adjoint_normDet (fderiv ℝ φ x).toLinearMap
  rw [hadj, ContinuousLinearMap.normDet_adjoint_eq_norm]

/-- Cartesian graph Jacobian: for a linear functional `A : U →L[ℝ] ℝ`, the linear graph map
`x ↦ (A x, x)` has Jacobian `√(1 + ‖A‖ ^ 2)` (`SamplingDistrTheory.tex`, line 329). -/
theorem mJacobianLinear_normalGraphL {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [FiniteDimensional ℝ U] (A : U →L[ℝ] ℝ) :
    mJacobianLinear A.normalGraphL.toLinearMap (finrank ℝ U) = Real.sqrt (1 + ‖A‖ ^ 2) := by
  rw [mJacobianLinear_eq_normDet]; exact A.normDet_normalGraphL

private def inlGraphL (k p : ℕ) : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin (k + p)) :=
  ({ toFun := fun v ↦ WithLp.toLp 2 (Fin.append v.ofLp 0)
     map_add' := fun u v ↦ by ext i; refine Fin.addCases ?_ ?_ i <;> simp
     map_smul' := fun c u ↦ by ext i; refine Fin.addCases ?_ ?_ i <;> simp } :
    EuclideanSpace ℝ (Fin k) →ₗ[ℝ] EuclideanSpace ℝ (Fin (k + p))).toContinuousLinearMap

private def inrGraphL (k p : ℕ) : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin (k + p)) :=
  ({ toFun := fun w ↦ WithLp.toLp 2 (Fin.append 0 w.ofLp)
     map_add' := fun u v ↦ by ext i; refine Fin.addCases ?_ ?_ i <;> simp
     map_smul' := fun c u ↦ by ext i; refine Fin.addCases ?_ ?_ i <;> simp } :
    EuclideanSpace ℝ (Fin p) →ₗ[ℝ] EuclideanSpace ℝ (Fin (k + p))).toContinuousLinearMap

private lemma inner_append_eucl {k p : ℕ} (u u' : EuclideanSpace ℝ (Fin k))
    (v v' : EuclideanSpace ℝ (Fin p)) :
    ⟪(WithLp.toLp 2 (Fin.append u.ofLp v.ofLp) : EuclideanSpace ℝ (Fin (k + p))),
      WithLp.toLp 2 (Fin.append u'.ofLp v'.ofLp)⟫ = ⟪u, u'⟫ + ⟪v, v'⟫ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_trivial, Fin.sum_univ_add,
    Fin.append_left, Fin.append_right]

/-- General-codomain Cartesian graph Jacobian (`SamplingDistrTheory.tex`, lines 329–330):
for `ψ : ℝ^k → ℝ^p` differentiable at `x`, `φ(z) = (z, ψ(z))` has
`J_k φ(x) = √(det (I_k + Jψ(x)ᵀ Jψ(x)))`. -/
theorem mJacobian_cartesianGraph_det {k p : ℕ}
    {ψ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin p)} {x : EuclideanSpace ℝ (Fin k)}
    (hψ : DifferentiableAt ℝ ψ x) :
    let φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin (k + p)) :=
      fun z ↦ WithLp.toLp 2 (Fin.append z.ofLp (ψ z).ofLp)
    let A := LinearMap.toMatrix (EuclideanSpace.basisFun (Fin k) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin p) ℝ).toBasis (fderiv ℝ ψ x).toLinearMap
    mJacobian k φ x = Real.sqrt (1 + A.transpose * A).det := by
  intro φ A
  have hφ_eq (z : EuclideanSpace ℝ (Fin k)) : inlGraphL k p z + inrGraphL k p (ψ z) = φ z := by
    ext i; refine Fin.addCases ?_ ?_ i <;> simp [φ, inlGraphL, inrGraphL]
  have hfd : fderiv ℝ φ x = inlGraphL k p + (inrGraphL k p).comp (fderiv ℝ ψ x) :=
    (((inlGraphL k p).hasFDerivAt.add ((inrGraphL k p).hasFDerivAt.comp x
      hψ.hasFDerivAt)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun z ↦ (hφ_eq z).symm)).fderiv
  rw [mJacobian_def, mJacobianLinear_eq_sqrt_det_gram, hfd]
  let ek := EuclideanSpace.basisFun (Fin k) ℝ
  have happly (i : Fin k) :
      (inlGraphL k p + (inrGraphL k p).comp (fderiv ℝ ψ x)).toLinearMap (ek i) =
        WithLp.toLp 2 (Fin.append (ek i).ofLp ((fderiv ℝ ψ x) (ek i)).ofLp) := by
    ext r
    refine Fin.addCases ?_ ?_ r <;> simp [inlGraphL, inrGraphL]
  have hgram : Matrix.gram ℝ (fun i : Fin k ↦
      (inlGraphL k p + (inrGraphL k p).comp (fderiv ℝ ψ x)).toLinearMap (ek i)) =
      1 + A.transpose * A := by
    ext i j
    rw [Matrix.gram_apply, happly i, happly j, inner_append_eucl, Matrix.add_apply,
      Matrix.one_apply, Matrix.mul_apply]
    congr 1
    · exact ek.inner_eq_ite i j
    · rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [A, ek, toMatrix_euclidean_apply, dotProduct, mul_comm]
  rw [hgram]

/-- General-codomain Cartesian graph minor-sum formula (`SamplingDistrTheory.tex`, lines 329–330):
`J_k (z, ψ(z))(x) = √(1 + ∑_{r=1}^k ∑_{|s|=r, |t|=r} (det (Jψ(x))_{s, t})²)`. -/
theorem mJacobian_cartesianGraph_sum_minor_sq {k p : ℕ}
    {ψ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin p)} {x : EuclideanSpace ℝ (Fin k)}
    (hψ : DifferentiableAt ℝ ψ x) :
    let φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin (k + p)) :=
      fun z ↦ WithLp.toLp 2 (Fin.append z.ofLp (ψ z).ofLp)
    let A := LinearMap.toMatrix (EuclideanSpace.basisFun (Fin k) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin p) ℝ).toBasis (fderiv ℝ ψ x).toLinearMap
    mJacobian k φ x = Real.sqrt (1 + ∑ r ∈ Finset.Icc 1 k,
      ∑ t : Fin r ↪o Fin k, ∑ s : Fin r ↪o Fin p, (A.submatrix s t).det ^ 2) := by
  intro φ A
  rw [mJacobian_cartesianGraph_det hψ]
  let P : Polynomial ℝ :=
    (1 + (Polynomial.X : Polynomial ℝ) • (A.transpose * A).map Polynomial.C).det
  have hmap (r : ℝ) :
      (1 + (Polynomial.X : Polynomial ℝ) • (A.transpose * A).map Polynomial.C).map
        (Polynomial.evalRingHom r) = 1 + r • (A.transpose * A) := by
    ext i j
    simp only [Matrix.map_apply, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply,
      smul_eq_mul, Polynomial.coe_evalRingHom]
    split_ifs <;> (simp; ring)
  have heval : (1 + A.transpose * A).det = P.eval 1 := by
    have h1 := RingHom.map_det (Polynomial.evalRingHom (1 : ℝ))
      (1 + (Polynomial.X : Polynomial ℝ) • (A.transpose * A).map Polynomial.C)
    rw [RingHom.mapMatrix_apply, hmap 1, one_smul] at h1
    exact h1.symm
  have hdeg : P.natDegree ≤ k := Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun r hr ↦ by
    dsimp only [P]
    rw [Matrix.coeff_det_one_add_X_smul_eq_sum_minors]
    refine Finset.sum_eq_zero fun t ht ↦ False.elim ?_
    have hcard : t.card = r := (Finset.mem_powersetCard.mp ht).2
    have hle : t.card ≤ k := by simpa using Finset.card_le_univ t
    omega
  have hsum : P.eval 1 = ∑ r ∈ Finset.range (k + 1), P.coeff r := by
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg)]
    simp only [one_pow, mul_one]
  have h0 : P.coeff 0 = 1 := by
    rw [Polynomial.coeff_zero_eq_eval_zero]
    have h1 := RingHom.map_det (Polynomial.evalRingHom (0 : ℝ))
      (1 + (Polynomial.X : Polynomial ℝ) • (A.transpose * A).map Polynomial.C)
    rw [RingHom.mapMatrix_apply, hmap 0, zero_smul, add_zero, Matrix.det_one] at h1
    exact h1
  have hIco : Finset.Ico 1 (k + 1) = Finset.Icc 1 k := by
    ext r; simp only [Finset.mem_Ico, Finset.mem_Icc, Nat.lt_succ_iff]
  rw [heval, hsum, Finset.sum_range_eq_add_Ico _ (Nat.zero_lt_succ k), h0, hIco]
  congr 2
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  exact (sum_minor_sq_eq_coeff_det_one_add_X_smul A).symm

/-- Scalar Cartesian graph Jacobian (`SamplingDistrTheory.tex`, line 329): for a scalar
function `ψ : EuclideanSpace ℝ (Fin k) → ℝ` differentiable at `x`, `φ(z) = (z, ψ(z))` has
`J_k φ(x) = √(1 + ‖fderiv ℝ ψ x‖ ^ 2)`. -/
theorem mJacobian_normalGraph {k : ℕ}
    {ψ : EuclideanSpace ℝ (Fin k) → ℝ} {x : EuclideanSpace ℝ (Fin k)}
    (hψ : DifferentiableAt ℝ ψ x) :
    let φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin (k + 1)) :=
      fun z ↦ WithLp.toLp 2 (Fin.append z.ofLp (fun _ : Fin 1 ↦ ψ z))
    mJacobian k φ x = Real.sqrt (1 + ‖fderiv ℝ ψ x‖ ^ 2) := by
  intro φ
  let j1 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    ({ toFun := fun t ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ t)
       map_add' := fun _ _ ↦ rfl
       map_smul' := fun _ _ ↦ rfl } : ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin 1)).toContinuousLinearMap
  let ψ₁ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin 1) := j1 ∘ ψ
  have hψ₁ : DifferentiableAt ℝ ψ₁ x := j1.differentiableAt.comp x hψ
  have hsum := mJacobian_cartesianGraph_sum_minor_sq hψ₁
  change mJacobian k φ x = _ at hsum
  rw [hsum]
  congr 2
  let ek := EuclideanSpace.basisFun (Fin k) ℝ
  let A := LinearMap.toMatrix ek.toBasis (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis
    (fderiv ℝ ψ₁ x).toLinearMap
  have hfd₁ : (fderiv ℝ ψ₁ x).toLinearMap = j1.toLinearMap ∘ₗ (fderiv ℝ ψ x).toLinearMap :=
    congrArg ContinuousLinearMap.toLinearMap (j1.hasFDerivAt.comp x hψ.hasFDerivAt).fderiv
  have hA_apply (s : Fin 1 ↪o Fin 1) (t : Fin 1 ↪o Fin k) :
      (A.submatrix s t).det = fderiv ℝ ψ x (ek (t 0)) := by
    rw [Matrix.det_fin_one]
    simp only [Matrix.submatrix_apply, Subsingleton.elim (s 0) 0]
    have h1 : A 0 (t 0) = ((fderiv ℝ ψ₁ x).toLinearMap (ek (t 0))).ofLp 0 :=
      toMatrix_euclidean_apply _ 0 (t 0)
    rw [h1, hfd₁, LinearMap.comp_apply]
    rfl
  have hsum_minor :
      (∑ r ∈ Finset.Icc 1 k, ∑ t : Fin r ↪o Fin k, ∑ s : Fin r ↪o Fin 1,
          (A.submatrix s t).det ^ 2) =
        ∑ i : Fin k, (fderiv ℝ ψ x (ek i)) ^ 2 := by
    by_cases hk : 1 ≤ k
    · have h1_mem : 1 ∈ Finset.Icc 1 k := Finset.mem_Icc.mpr ⟨le_rfl, hk⟩
      rw [← Finset.add_sum_erase _ _ h1_mem]
      have hgt0 :
          (∑ r ∈ (Finset.Icc 1 k).erase 1, ∑ t : Fin r ↪o Fin k, ∑ s : Fin r ↪o Fin 1,
            (A.submatrix s t).det ^ 2) = 0 := by
        refine Finset.sum_eq_zero fun r hr ↦ Finset.sum_eq_zero fun t _ ↦ ?_
        have hr_ne : r ≠ 1 := (Finset.mem_erase.mp hr).1
        have hr_ge1 : 1 ≤ r := (Finset.mem_Icc.mp (Finset.mem_erase.mp hr).2).1
        have hlt1 : 1 < r := lt_of_le_of_ne hr_ge1 hr_ne.symm
        have hemp : IsEmpty (Fin r ↪o Fin 1) := ⟨fun s ↦ by
          have hlt := s.strictMono (show (⟨0, by omega⟩ : Fin r) < ⟨1, hlt1⟩ from
            Fin.mk_lt_mk.mpr zero_lt_one)
          have h0 : s ⟨0, by omega⟩ = 0 := Subsingleton.elim _ _
          have h1 : s ⟨1, hlt1⟩ = 0 := Subsingleton.elim _ _
          rw [h0, h1] at hlt
          exact lt_irrefl _ hlt⟩
        simp
      rw [hgt0, add_zero]
      let e1 : (Fin 1 ↪o Fin k) ≃ Fin k :=
        { toFun := fun t ↦ t 0
          invFun := fun i ↦
            ⟨⟨fun _ ↦ i, fun a b _ ↦ Subsingleton.elim a b⟩, fun {a b} ↦ by
              rw [Subsingleton.elim a b]; simp⟩
          left_inv := fun t ↦ by ext j; fin_cases j; rfl
          right_inv := fun _ ↦ rfl }
      have huniq : ∀ s : Fin 1 ↪o Fin 1, s = RelEmbedding.refl _ :=
        fun s ↦ RelEmbedding.ext fun j ↦ Subsingleton.elim _ _
      refine Fintype.sum_equiv e1 _ _ fun t ↦ ?_
      rw [Finset.sum_eq_single (RelEmbedding.refl _)
        (fun s _ hs ↦ absurd (huniq s) hs) (fun h ↦ absurd (Finset.mem_univ _) h)]
      dsimp only [e1]
      rw [hA_apply]
      rfl
    · have hk0 : k = 0 := by omega
      subst hk0
      simp
  rw [hsum_minor]
  let v := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin k))).symm (fderiv ℝ ψ x)
  have hnorm_v : ‖fderiv ℝ ψ x‖ = ‖v‖ := by simp [v]
  have happly_v (i : Fin k) : fderiv ℝ ψ x (ek i) = ⟪ek i, v⟫ := by
    have h1 := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin k))).apply_symm_apply
      (fderiv ℝ ψ x)
    have h2 : fderiv ℝ ψ x (ek i) = (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin k)) v)
        (ek i) := congrArg (fun f : StrongDual ℝ (EuclideanSpace ℝ (Fin k)) ↦ f (ek i)) h1.symm
    simpa [InnerProductSpace.toDual_apply_apply, real_inner_comm] using h2
  simp_rw [happly_v]
  rw [hnorm_v, ← ek.sum_sq_norm_inner_right v]
  simp [Real.norm_eq_abs, sq_abs]

end MJacobian

end Papers.arxiv_2110_01441
