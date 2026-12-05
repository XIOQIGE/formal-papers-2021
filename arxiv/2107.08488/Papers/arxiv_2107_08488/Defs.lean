module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
D. Maran, "A note on the article 'On Exploiting Spectral Properties for Solving MDP with Large
State Space'", arXiv:2107.08488 (v1), https://arxiv.org/abs/2107.08488. Original paper copyright
(c) 2021 D. Maran, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import PaperLib.Analysis.OperatorSpace.Defs
public import PaperLib.LinearAlgebra.Matrix.PerronSensitivity
public import PaperLib.LinearAlgebra.Matrix.Substochastic
public import PaperLib.LinearAlgebra.TensorProduct.ModeProduct
public import PaperLib.Probability.Control.MarkovDecisionProcess
public import Mathlib.Analysis.Convex.DoublyStochasticMatrix
public import Mathlib.LinearAlgebra.UnitaryGroup

import PaperLib.Analysis.Matrix.OperatorNormSchur
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Normed
import TauCeti.LinearAlgebra.Eigenspace.Matrix

/-!
# Spectral Norm, Orthonormal Projection, and MDP Value-Iteration Bridges

Canonical-carrier bridges and Algorithm (2) recurrence for D. Maran, *"A note on the article 'On
Exploiting Spectral Properties for Solving MDP with Large State Space'"* (`arXiv:2107.08488v1`).
Reuses `Matrix.l2OpNorm`, `Matrix.linftyOpNorm`, `Matrix.perronRoot`, `Matrix.IsOrthonormalCols`,
`Matrix.rowStochastic`, `doublyStochastic`, `Matrix.orthogonalGroup`,
`ProbabilityTheory.MarkovDecisionProcess`, and `ProbabilityTheory.IsMDPTransitionKernel` directly
without duplicating upstream definitions.

## Main declarations

- `Papers.arxiv_2107_08488.l2OpNorm_mulVec`,
  `Papers.arxiv_2107_08488.l2OpNorm_le_one_of_doublyStochastic`,
  `Papers.arxiv_2107_08488.linftyOpNorm_eq_one_of_rowStochastic`,
  `Papers.arxiv_2107_08488.l2OpNorm_le_linftyOpNorm_of_isSymm`: Euclidean (`Matrix.l2OpNorm`)
  and row-sum (`Matrix.linftyOpNorm`) operator norm bridges for stochastic and symmetric matrices.
- `Papers.arxiv_2107_08488.isOrthonormalCols_of_mem_orthogonalGroup`,
  `Papers.arxiv_2107_08488.isOrthonormalCols_l2OpNorm_le_one`,
  `Papers.arxiv_2107_08488.isOrthonormalCols_l2OpNorm_conj_le`: Euclidean isometry and operator
  norm contraction lemmas for `Matrix.IsOrthonormalCols`.
- `Papers.arxiv_2107_08488.norm_le_perronRoot_of_mem_spectrum`,
  `Papers.arxiv_2107_08488.exists_mem_spectrum_norm_eq_perronRoot`,
  `Papers.arxiv_2107_08488.exists_eigenvector_norm_eq_perronRoot`,
  `Papers.arxiv_2107_08488.perronRoot_smul`,
  `Papers.arxiv_2107_08488.perronRoot_le_l2OpNorm`,
  `Papers.arxiv_2107_08488.perronRoot_eq_l2OpNorm_of_isSymm`: complex eigenvalue characterization
  and Euclidean norm equality/bounds for `Matrix.perronRoot`.
- `Papers.arxiv_2107_08488.stateMatrix_mem_rowStochastic`,
  `Papers.arxiv_2107_08488.linftyOpNorm_stateMatrix`,
  `Papers.arxiv_2107_08488.stateMatrix_eq_mdpPolicyTransitionMatrix`: exact bridges between
  `ProbabilityTheory.MarkovDecisionProcess` and `ProbabilityTheory.IsMDPTransitionKernel`.
- `Papers.arxiv_2107_08488.spectralValueIter`,
  `Papers.arxiv_2107_08488.spectralValueIter_eq_sum`,
  `Papers.arxiv_2107_08488.spectralValueIter_succ_eq_sum_vec`: Algorithm (2) transform-domain
  value iteration recurrence and closed-form partial sum.

## Source correspondence

- Section 2, Definition 2.1 (`main.tex`, lines 136–140): `Matrix.perronRoot`,
  `Papers.arxiv_2107_08488.norm_le_perronRoot_of_mem_spectrum`,
  `Papers.arxiv_2107_08488.exists_mem_spectrum_norm_eq_perronRoot`,
  `Papers.arxiv_2107_08488.exists_eigenvector_norm_eq_perronRoot`.
- Section 3 (`main.tex`, lines 160–167): `Matrix.linftyOpNorm`,
  `Papers.arxiv_2107_08488.linftyOpNorm_eq_one_of_rowStochastic`,
  `Papers.arxiv_2107_08488.linftyOpNorm_stateMatrix`, `Matrix.IsOrthonormalCols`,
  `Papers.arxiv_2107_08488.spectralValueIter`,
  `Papers.arxiv_2107_08488.spectralValueIter_eq_sum`.
-/

public section

open Filter Finset Matrix ProbabilityTheory
open scoped Matrix NNReal Topology

namespace Papers.arxiv_2107_08488

/-! ### 1. Euclidean (`Matrix.l2OpNorm`) and Row-Sum (`Matrix.linftyOpNorm`) Norm Bridges -/

section OperatorNorms

variable {ι κ μ : Type*} [Fintype ι] [Fintype κ]

section L2API

open scoped Matrix.Norms.L2Operator

private lemma l2OpNorm_eq_l2_norm [DecidableEq κ] (A : Matrix ι κ ℝ) :
    Matrix.l2OpNorm A = ‖A‖ := by
  rw [Matrix.l2OpNorm_def, Matrix.l2_opNorm_def]

/-- Action of a matrix on a Euclidean vector is bounded by `Matrix.l2OpNorm A * ‖x‖`. -/
theorem l2OpNorm_mulVec [DecidableEq κ] (A : Matrix ι κ ℝ) (x : κ → ℝ) :
    ‖WithLp.toLp 2 (A *ᵥ x)‖ ≤ Matrix.l2OpNorm A * ‖WithLp.toLp 2 x‖ := by
  rw [l2OpNorm_eq_l2_norm]
  exact Matrix.l2_opNorm_mulVec A (WithLp.toLp 2 x)

/-- Characterization of `Matrix.l2OpNorm A ≤ r` for `r ≥ 0` via the Euclidean vector action. -/
theorem l2OpNorm_le_iff [DecidableEq κ] {r : ℝ} (hr : 0 ≤ r) (A : Matrix ι κ ℝ) :
    Matrix.l2OpNorm A ≤ r ↔
      ∀ x : κ → ℝ, ‖WithLp.toLp 2 (A *ᵥ x)‖ ≤ r * ‖WithLp.toLp 2 x‖ := by
  rw [l2OpNorm_eq_l2_norm, Matrix.l2_opNorm_def]
  refine ⟨fun h x ↦ (ContinuousLinearMap.le_opNorm _ (WithLp.toLp 2 x)).trans
    (mul_le_mul_of_nonneg_right h (norm_nonneg _)), fun h ↦ ?_⟩
  exact ContinuousLinearMap.opNorm_le_bound _ hr fun x ↦ h x.ofLp

/-- For any doubly stochastic matrix `P`, its Euclidean operator norm satisfies `‖P‖₂ ≤ 1`. -/
theorem l2OpNorm_le_one_of_doublyStochastic [DecidableEq ι] {P : Matrix ι ι ℝ}
    (hP : P ∈ doublyStochastic ℝ ι) : Matrix.l2OpNorm P ≤ 1 := by
  rw [l2OpNorm_eq_l2_norm]
  refine Matrix.l2_opNorm_le_of_rowL1_of_colL1 P zero_le_one (fun i ↦ ?_) (fun j ↦ ?_)
  · rw [Matrix.rowL1Norm_def]
    have hsum : ∑ k, ‖P i k‖ = ∑ k, P i k := Finset.sum_congr rfl fun k _ ↦
      Real.norm_of_nonneg (nonneg_of_mem_doublyStochastic hP)
    rw [hsum, sum_row_of_mem_doublyStochastic hP i]
  · rw [Matrix.colL1Norm_def]
    have hsum : ∑ k, ‖P k j‖ = ∑ k, P k j := Finset.sum_congr rfl fun k _ ↦
      Real.norm_of_nonneg (nonneg_of_mem_doublyStochastic hP)
    rw [hsum, sum_col_of_mem_doublyStochastic hP j]

end L2API

section LinftyAPI

/-- Characterization of `Matrix.linftyOpNorm A ≤ r` for `r ≥ 0` via row `ℓ¹` sums. -/
theorem linftyOpNorm_le_iff {r : ℝ} (hr : 0 ≤ r) (A : Matrix ι κ ℝ) :
    Matrix.linftyOpNorm A ≤ r ↔ ∀ i : ι, ∑ j : κ, |A i j| ≤ r := by
  rw [Matrix.linftyOpNorm_def]
  let rnn : ℝ≥0 := ⟨r, hr⟩
  change ((Finset.univ.sup fun i : ι ↦ ∑ j : κ, ‖A i j‖₊ : ℝ≥0) : ℝ) ≤ r ↔ _
  have hrnn : (rnn : ℝ) = r := rfl
  rw [← hrnn, NNReal.coe_le_coe, Finset.sup_le_iff]
  refine ⟨fun h i ↦ ?_, fun h i _ ↦ ?_⟩
  · have hi := NNReal.coe_le_coe.mpr (h i (Finset.mem_univ i))
    simpa [rnn, NNReal.coe_sum, Real.norm_eq_abs] using hi
  · rw [← NNReal.coe_le_coe]
    simpa [rnn, NNReal.coe_sum, Real.norm_eq_abs] using h i

/-- Every row-stochastic matrix `P` on a nonempty finite state space has `‖P‖_∞ = 1`. -/
theorem linftyOpNorm_eq_one_of_rowStochastic [DecidableEq ι] [Nonempty ι] {P : Matrix ι ι ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ ι) : Matrix.linftyOpNorm P = 1 := by
  refine le_antisymm ?_ ?_
  · refine (linftyOpNorm_le_iff zero_le_one P).mpr fun i ↦ ?_
    have hsum : ∑ j, |P i j| = ∑ j, P i j := Finset.sum_congr rfl fun j _ ↦
      abs_of_nonneg (Matrix.nonneg_of_mem_rowStochastic hP)
    rw [hsum, Matrix.sum_row_of_mem_rowStochastic hP i]
  · obtain ⟨i₀⟩ := ‹Nonempty ι›
    have hle := (linftyOpNorm_le_iff (Matrix.linftyOpNorm_nonneg P) P).mp le_rfl i₀
    have hsum : ∑ j, |P i₀ j| = ∑ j, P i₀ j := Finset.sum_congr rfl fun j _ ↦
      abs_of_nonneg (Matrix.nonneg_of_mem_rowStochastic hP)
    rwa [hsum, Matrix.sum_row_of_mem_rowStochastic hP i₀] at hle

end LinftyAPI

/-- For any symmetric square matrix `A`, `Matrix.l2OpNorm A ≤ Matrix.linftyOpNorm A`. -/
theorem l2OpNorm_le_linftyOpNorm_of_isSymm [DecidableEq ι] {A : Matrix ι ι ℝ} (hA : A.IsSymm) :
    Matrix.l2OpNorm A ≤ Matrix.linftyOpNorm A := by
  have hschur : Matrix.l2OpNorm A ≤ Matrix.maxRowL1Norm A := by
    rw [l2OpNorm_eq_l2_norm]
    let _ := Matrix.instL2OpNormedAddCommGroup (m := ι) (n := ι) (𝕜 := ℝ)
    exact Matrix.l2_opNorm_le_maxRowL1_of_isSymm hA
  refine hschur.trans ?_
  rw [Matrix.maxRowL1Norm_le_iff]
  refine ⟨Matrix.linftyOpNorm_nonneg A, fun i ↦ ?_⟩
  rw [Matrix.rowL1Norm_def]
  have hrow := (linftyOpNorm_le_iff (Matrix.linftyOpNorm_nonneg A) A).mp le_rfl i
  simpa [Real.norm_eq_abs] using hrow

end OperatorNorms

/-! ### 2. Matrices with Orthonormal Columns (`Matrix.IsOrthonormalCols`) -/

section OrthonormalCols

/-- Every square orthogonal matrix has orthonormal columns. -/
theorem isOrthonormalCols_of_mem_orthogonalGroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℝ} (hU : U ∈ Matrix.orthogonalGroup ι ℝ) : U.IsOrthonormalCols :=
  (Matrix.isOrthonormalCols_iff).mpr hU.1

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

/-- Multiplication by a matrix with orthonormal columns preserves the dot product. -/
theorem isOrthonormalCols_dotProduct_mulVec {U : Matrix ι κ ℝ} (hU : U.IsOrthonormalCols)
    (x y : κ → ℝ) : (U *ᵥ x) ⬝ᵥ (U *ᵥ y) = x ⬝ᵥ y := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
    (Matrix.isOrthonormalCols_iff).mp hU, Matrix.one_mulVec]

/-- Multiplication by a matrix with orthonormal columns preserves the Euclidean `ℓ²` norm. -/
theorem isOrthonormalCols_norm_toLp_mulVec {U : Matrix ι κ ℝ} (hU : U.IsOrthonormalCols)
    (x : κ → ℝ) : ‖WithLp.toLp 2 (U *ᵥ x)‖ = ‖WithLp.toLp 2 x‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  have hdot := isOrthonormalCols_dotProduct_mulVec hU x x
  simpa [dotProduct, sq, Real.norm_eq_abs, sq_abs] using hdot

omit [Fintype κ] in
/-- Complexification of a matrix with orthonormal columns satisfies `U_ℂᵀ * U_ℂ = 1`. -/
theorem isOrthonormalCols_map_ofReal {U : Matrix ι κ ℝ} (hU : U.IsOrthonormalCols) :
    (U.map Complex.ofReal)ᵀ * (U.map Complex.ofReal) = 1 := by
  have hmap : ((Uᵀ * U).map Complex.ofReal) = (1 : Matrix κ κ ℝ).map Complex.ofReal :=
    congrArg (Matrix.map · Complex.ofReal) ((Matrix.isOrthonormalCols_iff).mp hU)
  have hmul :
      (U.map Complex.ofReal)ᵀ * (U.map Complex.ofReal) = (Uᵀ * U).map Complex.ofReal := by
    ext i j
    simp [Matrix.mul_apply]
  have hone : (1 : Matrix κ κ ℝ).map Complex.ofReal = (1 : Matrix κ κ ℂ) := by
    ext i j
    by_cases h : i = j <;> simp [Matrix.one_apply, h]
  rw [hmul, hmap, hone]

/-- Multiplication by the complexification of a matrix with orthonormal columns is injective. -/
theorem isOrthonormalCols_map_ofReal_mulVec_injective {U : Matrix ι κ ℝ}
    (hU : U.IsOrthonormalCols) : Function.Injective ((U.map Complex.ofReal) *ᵥ ·) := by
  intro x y hxy
  have hxy' : U.map Complex.ofReal *ᵥ x = U.map Complex.ofReal *ᵥ y := hxy
  have h1 := congrArg ((U.map Complex.ofReal)ᵀ *ᵥ ·) hxy'
  simp only [Matrix.mulVec_mulVec, isOrthonormalCols_map_ofReal hU, Matrix.one_mulVec] at h1
  exact h1

/-- Any matrix with orthonormal columns has Euclidean operator norm at most `1`. -/
theorem isOrthonormalCols_l2OpNorm_le_one {U : Matrix ι κ ℝ} (hU : U.IsOrthonormalCols) :
    Matrix.l2OpNorm U ≤ 1 := by
  refine Matrix.l2OpNorm_le_one_of_conjTranspose_mul_self ?_
  simpa only [conjTranspose_eq_transpose_of_trivial] using (Matrix.isOrthonormalCols_iff).mp hU

/-- The transpose of a matrix with orthonormal columns has Euclidean operator norm at most `1`. -/
theorem isOrthonormalCols_l2OpNorm_transpose_le_one [DecidableEq ι] {U : Matrix ι κ ℝ}
    (hU : U.IsOrthonormalCols) : Matrix.l2OpNorm Uᵀ ≤ 1 := by
  rw [Matrix.l2OpNorm_transpose]
  exact isOrthonormalCols_l2OpNorm_le_one hU

/-- Orthonormal compression `Uᵀ * A * U` cannot increase the Euclidean operator norm. -/
theorem isOrthonormalCols_l2OpNorm_conj_le [DecidableEq ι] {U : Matrix ι κ ℝ}
    (hU : U.IsOrthonormalCols) (A : Matrix ι ι ℝ) :
    Matrix.l2OpNorm (Uᵀ * A * U) ≤ Matrix.l2OpNorm A := by
  have h12 : 0 ≤ 1 * Matrix.l2OpNorm A := mul_nonneg zero_le_one (Matrix.l2OpNorm_nonneg A)
  calc Matrix.l2OpNorm (Uᵀ * A * U)
      ≤ Matrix.l2OpNorm (Uᵀ * A) * Matrix.l2OpNorm U := Matrix.l2OpNorm_mul_le (Uᵀ * A) U
    _ ≤ (Matrix.l2OpNorm Uᵀ * Matrix.l2OpNorm A) * Matrix.l2OpNorm U :=
        mul_le_mul_of_nonneg_right (Matrix.l2OpNorm_mul_le Uᵀ A) (Matrix.l2OpNorm_nonneg U)
    _ ≤ (1 * Matrix.l2OpNorm A) * 1 :=
        mul_le_mul
          (mul_le_mul_of_nonneg_right (isOrthonormalCols_l2OpNorm_transpose_le_one hU)
            (Matrix.l2OpNorm_nonneg A))
          (isOrthonormalCols_l2OpNorm_le_one hU) (Matrix.l2OpNorm_nonneg U) h12
    _ = Matrix.l2OpNorm A := by ring

end OrthonormalCols

/-! ### 3. Spectral Radius (`Matrix.perronRoot`) Eigenvalue & Norm Characterizations -/

section SpectralRadiusAPI

/-- Matrix powers commute with entrywise coercion `Complex.ofReal`. -/
theorem map_ofReal_pow_mat {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (k : ℕ) :
    (A.map Complex.ofReal) ^ k = (A ^ k).map Complex.ofReal := by
  induction k with
  | zero =>
    ext i j
    by_cases h : i = j <;> simp [h]
  | succ k ih =>
    rw [pow_succ, pow_succ, ih]
    ext i j
    simp [Matrix.mul_apply]

private lemma map_ofReal_smul_mat {ι : Type*} (c : ℝ) (A : Matrix ι ι ℝ) :
    (c • A).map Complex.ofReal = (c : ℂ) • (A.map Complex.ofReal) := by
  ext i j
  simp

/-- Complexification preserves the row-sum `ℓ^∞` operator norm of a real square matrix. -/
theorem linftyOpNorm_map_ofReal {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) :
    @norm (Matrix ι ι ℂ) Matrix.linftyOpNormedAddCommGroup.toNorm (A.map Complex.ofReal) =
      Matrix.linftyOpNorm A := by
  let _ : NormedAddCommGroup (Matrix ι ι ℂ) := Matrix.linftyOpNormedAddCommGroup
  let _ : NormedAddCommGroup (Matrix ι ι ℝ) := Matrix.linftyOpNormedAddCommGroup
  rw [Matrix.linftyOpNorm_eq_norm, Matrix.linfty_opNorm_def, Matrix.linfty_opNorm_def]
  congr 1
  refine Finset.sup_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ext
  simp

private lemma norm_toLp_complex_ofReal {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    ‖WithLp.toLp 2 (fun j ↦ (x j : ℂ))‖ = ‖WithLp.toLp 2 x‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp

/-- Complexification preserves the Euclidean `ℓ²` operator norm of a real square matrix. -/
theorem l2OpNorm_map_ofReal {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) :
    @norm (Matrix ι ι ℂ) Matrix.instL2OpNormedAddCommGroup.toNorm (A.map Complex.ofReal) =
      Matrix.l2OpNorm A := by
  let _ : NormedAddCommGroup (Matrix ι ι ℂ) := Matrix.instL2OpNormedAddCommGroup
  let _ : NormedAddCommGroup (Matrix ι ι ℝ) := Matrix.instL2OpNormedAddCommGroup
  refine le_antisymm ?_ ?_
  · rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (Matrix.l2OpNorm_nonneg A) fun x ↦ ?_
    let u : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun j ↦ (x.ofLp j).re)
    let v : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun j ↦ (x.ofLp j).im)
    have hnormx : ‖x‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp [u, v, sq]
    have hmul : ‖(A.map Complex.ofReal).toEuclideanLin x‖ ^ 2 =
        ‖A.toEuclideanLin u‖ ^ 2 + ‖A.toEuclideanLin v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hre : (∑ j, (A i j : ℂ) * x.ofLp j).re = ∑ j, A i j * (x.ofLp j).re := by
        simp [Complex.re_sum]
      have him : (∑ j, (A i j : ℂ) * x.ofLp j).im = ∑ j, A i j * (x.ofLp j).im := by
        simp [Complex.im_sum]
      simp only [toLpLin_apply, mulVec, dotProduct, Matrix.map_apply, Real.norm_eq_abs, sq_abs,
        Complex.sq_norm, Complex.normSq_apply] at hre him ⊢
      rw [hre, him]
      simp only [u, v]
      ring
    have hu : ‖A.toEuclideanLin u‖ ≤ Matrix.l2OpNorm A * ‖u‖ := l2OpNorm_mulVec A u.ofLp
    have hv : ‖A.toEuclideanLin v‖ ≤ Matrix.l2OpNorm A * ‖v‖ := l2OpNorm_mulVec A v.ofLp
    have hsq :
        ‖(A.map Complex.ofReal).toEuclideanLin x‖ ^ 2 ≤ (Matrix.l2OpNorm A * ‖x‖) ^ 2 := by
      calc ‖(A.map Complex.ofReal).toEuclideanLin x‖ ^ 2
          = ‖A.toEuclideanLin u‖ ^ 2 + ‖A.toEuclideanLin v‖ ^ 2 := hmul
        _ ≤ (Matrix.l2OpNorm A * ‖u‖) ^ 2 + (Matrix.l2OpNorm A * ‖v‖) ^ 2 :=
            add_le_add (pow_le_pow_left₀ (norm_nonneg _) hu 2)
              (pow_le_pow_left₀ (norm_nonneg _) hv 2)
        _ = Matrix.l2OpNorm A ^ 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by ring
        _ = (Matrix.l2OpNorm A * ‖x‖) ^ 2 := by rw [← hnormx]; ring
    exact le_of_sq_le_sq hsq (mul_nonneg (Matrix.l2OpNorm_nonneg A) (norm_nonneg x))
  · refine (l2OpNorm_le_iff (norm_nonneg (A.map Complex.ofReal)) A).mpr fun x ↦ ?_
    let xc : EuclideanSpace ℂ ι := WithLp.toLp 2 (fun j ↦ (x j : ℂ))
    have hmul : (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (A.map Complex.ofReal)) xc =
        WithLp.toLp 2 (fun i ↦ ((A *ᵥ x) i : ℂ)) := by
      ext i
      simp [Matrix.toEuclideanCLM_toLp, mulVec, dotProduct, xc]
    have hnorm : ‖(Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (A.map Complex.ofReal)) xc‖ =
        ‖WithLp.toLp 2 (A *ᵥ x)‖ := by
      rw [hmul, norm_toLp_complex_ofReal]
    rw [← hnorm, ← norm_toLp_complex_ofReal x]
    exact (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (A.map Complex.ofReal)).le_opNorm xc

/-- Every complex eigenvalue `μ ∈ spectrum ℂ (A.map Complex.ofReal)` satisfies
`‖μ‖ ≤ Matrix.perronRoot A`. -/
theorem norm_le_perronRoot_of_mem_spectrum {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} {μ : ℂ} (hμ : μ ∈ spectrum ℂ (A.map Complex.ofReal)) :
    ‖μ‖ ≤ Matrix.perronRoot A := by
  by_contra! hlt
  have hpos : 0 < ‖μ‖ := lt_of_le_of_lt (Matrix.perronRoot_nonneg A) hlt
  have hlt' : ENNReal.ofReal (Matrix.perronRoot A) < ENNReal.ofReal ‖μ‖ :=
    (ENNReal.ofReal_lt_ofReal_iff hpos).mpr hlt
  rw [← coe_nnNorm μ, ENNReal.ofReal_coe_nnreal,
    Matrix.spectralRadius_map_ofReal_eq_ofReal_perronRoot] at hlt'
  exact hμ (spectrum.mem_resolventSet_of_spectralRadius_lt hlt')

/-- Every complex eigenvalue `μ` with nonzero eigenvector `v` satisfies
`‖μ‖ ≤ Matrix.perronRoot A`. -/
theorem norm_le_perronRoot_of_mulVec_eq {ι : Type*} [Fintype ι] {A : Matrix ι ι ℝ}
    {μ : ℂ} {v : ι → ℂ} (hv : v ≠ 0) (hAv : A.map Complex.ofReal *ᵥ v = μ • v) :
    ‖μ‖ ≤ Matrix.perronRoot A := by
  classical
  exact norm_le_perronRoot_of_mem_spectrum
    (Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨v, hv, hAv⟩)

/-- On a nonempty finite index type, some element of `spectrum ℂ (A.map Complex.ofReal)` attains
the spectral radius `Matrix.perronRoot A`. -/
theorem exists_mem_spectrum_norm_eq_perronRoot {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (A : Matrix ι ι ℝ) :
    ∃ μ ∈ spectrum ℂ (A.map Complex.ofReal), ‖μ‖ = Matrix.perronRoot A := by
  let _ : NormedRing (Matrix ι ι ℂ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℂ (Matrix ι ι ℂ) := Matrix.linftyOpNormedAlgebra
  let _ : CompleteSpace (Matrix ι ι ℂ) := Matrix.linftyOpCompleteSpace
  obtain ⟨μ, hμ, hnorm⟩ := spectrum.exists_nnNorm_eq_spectralRadius (A.map Complex.ofReal)
  refine ⟨μ, hμ, ?_⟩
  rw [Matrix.perronRoot_def, ← hnorm, ENNReal.coe_toReal, coe_nnNorm]

/-- On a nonempty finite index type, `A.map Complex.ofReal` has an eigenvector whose eigenvalue
has modulus `Matrix.perronRoot A`. -/
theorem exists_eigenvector_norm_eq_perronRoot {ι : Type*} [Fintype ι] [Nonempty ι]
    (A : Matrix ι ι ℝ) :
    ∃ (μ : ℂ) (v : ι → ℂ), v ≠ 0 ∧ A.map Complex.ofReal *ᵥ v = μ • v ∧
      ‖μ‖ = Matrix.perronRoot A := by
  classical
  obtain ⟨μ, hμ, hnorm⟩ := exists_mem_spectrum_norm_eq_perronRoot A
  obtain ⟨v, hv, hAv⟩ := Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mp hμ
  exact ⟨μ, v, hv, hAv, hnorm⟩

/-- Scaling a real matrix by `c : ℝ` multiplies its spectral radius by `|c|`. -/
theorem perronRoot_smul {ι : Type*} [Fintype ι] (c : ℝ) (A : Matrix ι ι ℝ) :
    Matrix.perronRoot (c • A) = |c| * Matrix.perronRoot A := by
  classical
  let _ : NormedRing (Matrix ι ι ℂ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℂ (Matrix ι ι ℂ) := Matrix.linftyOpNormedAlgebra
  rw [Matrix.perronRoot_eq_gelfandRadius, Matrix.perronRoot_eq_gelfandRadius,
    map_ofReal_smul_mat, gelfandRadius_smul, Complex.norm_real, Real.norm_eq_abs]

/-- For every finite real square matrix `A`, `Matrix.perronRoot A ≤ Matrix.l2OpNorm A`. -/
theorem perronRoot_le_l2OpNorm {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) :
    Matrix.perronRoot A ≤ Matrix.l2OpNorm A := by
  let _ : NormedRing (Matrix ι ι ℂ) := Matrix.instL2OpNormedRing
  let _ : NormedAlgebra ℂ (Matrix ι ι ℂ) := Matrix.instL2OpNormedAlgebra
  let _ : CompleteSpace (Matrix ι ι ℂ) := inferInstance
  have hspec := spectrum.spectralRadius_eq_gelfandRadius (A.map Complex.ofReal)
  rw [Matrix.perronRoot_def, hspec, ENNReal.toReal_ofReal (gelfandRadius_nonneg _)]
  exact (gelfandRadius_le_norm (A.map Complex.ofReal)).trans_eq (l2OpNorm_map_ofReal A)

/-- The spectral radius of the zero matrix is `0`. -/
theorem perronRoot_zero_mat {ι : Type*} [Fintype ι] :
    Matrix.perronRoot (0 : Matrix ι ι ℝ) = 0 := by
  classical
  exact le_antisymm ((perronRoot_le_l2OpNorm 0).trans_eq Matrix.l2OpNorm_zero)
    (Matrix.perronRoot_nonneg 0)

/-- For any symmetric real square matrix `A`, `Matrix.perronRoot A = Matrix.l2OpNorm A`. -/
theorem perronRoot_eq_l2OpNorm_of_isSymm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsSymm) : Matrix.perronRoot A = Matrix.l2OpNorm A := by
  refine le_antisymm (perronRoot_le_l2OpNorm A) ?_
  let _ : NormedRing (Matrix ι ι ℝ) := Matrix.instL2OpNormedRing
  let _ : NormedRing (Matrix ι ι ℂ) := Matrix.instL2OpNormedRing
  let _ : NormedAlgebra ℂ (Matrix ι ι ℂ) := Matrix.instL2OpNormedAlgebra
  let _ : CompleteSpace (Matrix ι ι ℂ) := inferInstance
  have hpow_symm : ∀ k : ℕ, (A ^ k)ᵀ = A ^ k := fun k ↦ by
    rw [Matrix.transpose_pow, hA.eq]
  have hpow_two_pow : ∀ m : ℕ, Matrix.l2OpNorm (A ^ 2 ^ m) = Matrix.l2OpNorm A ^ 2 ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hsq : A ^ 2 ^ (m + 1) = (A ^ 2 ^ m)ᴴ * (A ^ 2 ^ m) := by
        rw [conjTranspose_eq_transpose_of_trivial, hpow_symm (2 ^ m), ← pow_add, ← two_mul,
          ← pow_succ']
      have hcstar : Matrix.l2OpNorm ((A ^ 2 ^ m)ᴴ * (A ^ 2 ^ m)) =
          Matrix.l2OpNorm (A ^ 2 ^ m) * Matrix.l2OpNorm (A ^ 2 ^ m) := by
        rw [l2OpNorm_eq_l2_norm, l2OpNorm_eq_l2_norm]
        exact Matrix.l2_opNorm_conjTranspose_mul_self (A ^ 2 ^ m)
      rw [hsq, hcstar, ih, ← pow_add, ← two_mul, ← pow_succ']
  have htend :
      Tendsto (fun m : ℕ ↦ ‖(A.map Complex.ofReal) ^ (2 ^ m)‖ ^ ((2 ^ m : ℕ) : ℝ)⁻¹)
        atTop (𝓝 (gelfandRadius (A.map Complex.ofReal))) :=
    (tendsto_gelfandRadius (A.map Complex.ofReal)).comp
      (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  have hconst : (fun m : ℕ ↦ ‖(A.map Complex.ofReal) ^ (2 ^ m)‖ ^ ((2 ^ m : ℕ) : ℝ)⁻¹) =
      fun _ ↦ Matrix.l2OpNorm A := by
    ext m
    rw [map_ofReal_pow_mat, l2OpNorm_map_ofReal, hpow_two_pow m,
      Real.pow_rpow_inv_natCast (Matrix.l2OpNorm_nonneg A) (pow_ne_zero m two_ne_zero)]
  rw [hconst] at htend
  have hspec := spectrum.spectralRadius_eq_gelfandRadius (A.map Complex.ofReal)
  rw [Matrix.perronRoot_def, hspec, ENNReal.toReal_ofReal (gelfandRadius_nonneg _)]
  exact (tendsto_nhds_unique htend tendsto_const_nhds).ge

end SpectralRadiusAPI

/-! ### 4. MDP Policy Transition, Cost, and Algorithm (2) Bridges -/

section MDPBridges

/-- The state transition matrix `MarkovDecisionProcess.stateMatrix kernel μ` induced by a `PMF`
MDP kernel and stationary policy `μ` lies in `Matrix.rowStochastic ℝ S`. -/
theorem stateMatrix_mem_rowStochastic {S A : Type*} [Fintype S] [DecidableEq S]
    (kernel : S × A → PMF S) (μ : S → A) :
    MarkovDecisionProcess.stateMatrix kernel μ ∈ Matrix.rowStochastic ℝ S :=
  (isStochasticMatrix_iff_mem_rowStochastic
    (MarkovDecisionProcess.stateMatrix kernel μ)).mp
    (MarkovDecisionProcess.isStochasticMatrix_stateMatrix kernel μ)

/-- On a nonempty finite state space `S`, every policy-induced state transition matrix has
`Matrix.linftyOpNorm (MarkovDecisionProcess.stateMatrix kernel μ) = 1`. -/
theorem linftyOpNorm_stateMatrix {S A : Type*} [Fintype S] [Nonempty S]
    (kernel : S × A → PMF S) (μ : S → A) :
    Matrix.linftyOpNorm (MarkovDecisionProcess.stateMatrix kernel μ) = 1 := by
  classical
  exact linftyOpNorm_eq_one_of_rowStochastic (stateMatrix_mem_rowStochastic kernel μ)

/-- `MarkovDecisionProcess.stateMatrix kernel μ` equals `mdpPolicyTransitionMatrix` for the
canonical `pmfTransitionKernel` and `deterministicPolicyMatrix μ`. -/
theorem stateMatrix_eq_mdpPolicyTransitionMatrix {S A : Type*} [Fintype A]
    (kernel : S × A → PMF S) (μ : S → A) :
    MarkovDecisionProcess.stateMatrix kernel μ =
      mdpPolicyTransitionMatrix (MarkovDecisionProcess.pmfTransitionKernel kernel)
        (deterministicPolicyMatrix μ) := by
  ext s s'
  rw [MarkovDecisionProcess.stateMatrix_apply, mdpPolicyTransitionMatrix_deterministicPolicyMatrix,
    MarkovDecisionProcess.pmfTransitionKernel_apply]

/-- `MarkovDecisionProcess.policyReward` agrees with `mdpPolicyCost` under
`deterministicPolicyMatrix μ`. -/
theorem policyReward_eq_mdpPolicyCost {S A : Type*} [Fintype A]
    (c : S → A → ℝ) (μ : S → A) :
    MarkovDecisionProcess.policyReward (fun p : S × A ↦ c p.1 p.2) μ =
      mdpPolicyCost c (deterministicPolicyMatrix μ) := by
  ext s
  rw [MarkovDecisionProcess.policyReward_apply, mdpPolicyCost_deterministicPolicyMatrix]

end MDPBridges

/-! ### 5. Transform-Domain Value Iteration Recurrence (Algorithm (2)) -/

section SpectralValueIterationDef

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Transform-domain value iteration (Algorithm (2)): starting from
`spectralValueIter P U c α 0 = 0`, computes
`V^{(k+1)} = Uᵀ *ᵥ c + α • ((Uᵀ * P * U) *ᵥ V^{(k)})`. -/
@[expose] def spectralValueIter (P : Matrix ι ι ℝ) (U : Matrix ι κ ℝ) (c : ι → ℝ) (α : ℝ) :
    ℕ → (κ → ℝ)
  | 0 => 0
  | k + 1 => Uᵀ *ᵥ c + α • ((Uᵀ * P * U) *ᵥ spectralValueIter P U c α k)

/-- Initial step `k = 0` of `spectralValueIter` is `0`. -/
@[simp, grind =]
theorem spectralValueIter_zero (P : Matrix ι ι ℝ) (U : Matrix ι κ ℝ) (c : ι → ℝ) (α : ℝ) :
    spectralValueIter P U c α 0 = 0 := rfl

/-- Inductive step `k + 1` of `spectralValueIter`. -/
@[simp, grind =]
theorem spectralValueIter_succ (P : Matrix ι ι ℝ) (U : Matrix ι κ ℝ) (c : ι → ℝ) (α : ℝ)
    (k : ℕ) :
    spectralValueIter P U c α (k + 1) =
      Uᵀ *ᵥ c + α • ((Uᵀ * P * U) *ᵥ spectralValueIter P U c α k) := rfl

/-- Closed-form matrix geometric sum for `spectralValueIter P U c α k`:
`V^{(k)} = (∑ i ∈ range k, (α • (Uᵀ * P * U)) ^ i) *ᵥ (Uᵀ *ᵥ c)`. -/
theorem spectralValueIter_eq_sum [DecidableEq κ]
    (P : Matrix ι ι ℝ) (U : Matrix ι κ ℝ) (c : ι → ℝ) (α : ℝ) (k : ℕ) :
    spectralValueIter P U c α k =
      (∑ i ∈ Finset.range k, (α • (Uᵀ * P * U)) ^ i) *ᵥ (Uᵀ *ᵥ c) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [spectralValueIter_succ, ih, Finset.sum_range_succ']
    simp only [pow_zero, pow_succ', ← Finset.mul_sum]
    have hterm :
        ((α • (Uᵀ * P * U)) * ∑ i ∈ Finset.range k, (α • (Uᵀ * P * U)) ^ i) *ᵥ (Uᵀ *ᵥ c) =
          α • ((Uᵀ * P * U) *ᵥ
            ((∑ i ∈ Finset.range k, (α • (Uᵀ * P * U)) ^ i) *ᵥ (Uᵀ *ᵥ c))) := by
      simp only [Matrix.mulVec_mulVec, Matrix.smul_mul, Matrix.smul_mulVec, Matrix.mul_assoc]
    rw [Matrix.add_mulVec, Matrix.one_mulVec, hterm, add_comm]

/-- Term-by-term vector sum form of `spectralValueIter P U c α (k + 1)` matching
`∑_{i=0}^k α^i (Uᵀ P U)^i Uᵀ c`. -/
theorem spectralValueIter_succ_eq_sum_vec [DecidableEq κ]
    (P : Matrix ι ι ℝ) (U : Matrix ι κ ℝ) (c : ι → ℝ) (α : ℝ) (k : ℕ) :
    spectralValueIter P U c α (k + 1) =
      ∑ i ∈ Finset.range (k + 1), α ^ i • (((Uᵀ * P * U) ^ i) *ᵥ (Uᵀ *ᵥ c)) := by
  rw [spectralValueIter_eq_sum, Matrix.sum_mulVec]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_pow, Matrix.smul_mulVec]

end SpectralValueIterationDef

/-- Algorithm (2) on a `BellmanDuality` kernel and deterministic policy agrees identically with
Algorithm (2) on the `MarkovDecisionProcess` state matrix and policy reward. -/
theorem spectralValueIter_mdpPolicy_eq {S A κ : Type*} [Fintype S] [Fintype A] [Fintype κ]
    (kernel : S × A → PMF S) (c : S → A → ℝ) (μ : S → A) (U : Matrix S κ ℝ) (α : ℝ) :
    spectralValueIter
        (mdpPolicyTransitionMatrix (MarkovDecisionProcess.pmfTransitionKernel kernel)
          (deterministicPolicyMatrix μ))
        U (mdpPolicyCost c (deterministicPolicyMatrix μ)) α =
      spectralValueIter (MarkovDecisionProcess.stateMatrix kernel μ) U
        (MarkovDecisionProcess.policyReward (fun p : S × A ↦ c p.1 p.2) μ) α := by
  rw [← stateMatrix_eq_mdpPolicyTransitionMatrix, ← policyReward_eq_mdpPolicyCost]

end Papers.arxiv_2107_08488
