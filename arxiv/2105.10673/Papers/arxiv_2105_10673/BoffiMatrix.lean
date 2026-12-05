module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
V. Jain and M. Gerritsma, "Estimation and numerical validation of inf-sup constant for bilinear
form (p, div u)", arXiv:2105.10673 (v1), https://arxiv.org/abs/2105.10673. Original paper
copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.Analysis.Matrix.SpectralPseudoinverse
public import Papers.arxiv_2105_10673.DiscreteNorms

/-!
# Boffi–Brezzi–Fortin Matrix Square Roots, Moore–Penrose Normalized Matrix, and Orthogonal SVD

This module formalizes the matrix factorization and singular-value decomposition machinery of
Section 3 of V. Jain and M. Gerritsma,
*"Estimation and numerical validation of inf-sup constant for bilinear form `(p, div u)`"*,
`arXiv:2105.10673v1`:

1. **Symmetric square roots `S_x = (E21ᵀ M2 E21)^{1/2}` and `S_y = M2^{-1/2}` (Eqs. (9)–(12))**:
   - Proves `S_xᵀ * S_x = E21ᵀ * M2 * E21` (`transpose_matrixSx_mul_self`),
     `S_yᵀ * S_y = M2⁻¹` (`transpose_matrixSy_mul_self`), and the repaired norm identities
     `reducedVelNorm E21 M2 u = ‖S_x u‖_2` and `dualPresNorm M2 p = ‖S_y p‖_2`.
   - Proves exact kernel coincidence `S_x *ᵥ u = 0 ↔ E21 *ᵥ u = 0` (`matrixSx_mulVec_eq_zero_iff`),
     showing that `S_x` is singular (`det S_x = 0`, `¬ IsUnit S_x`, nontrivial null vector)
     whenever `Fintype.card m < Fintype.card n` (`not_isUnit_matrixSx_of_card_lt`).
2. **Moore–Penrose normalized matrix `M = S_y⁻¹ E21 S_x⁺`, recovery, and SVD**:
   - Defines
     `boffiMatrix E21 hM2 = (matrixSy hM2)⁻¹ * E21 * (matrixSx E21 M2).hermitianPseudoInverse`,
     proves exact recovery `E21 = S_y * M * S_x` (`eq_matrixSy_mul_boffiMatrix_mul_matrixSx`),
     constructs real orthogonal matrices `V ∈ orthogonalGroup m ℝ` and `U ∈ orthogonalGroup n ℝ`
     with `M = V * S * U` and `E21 = S_y * V * S * U * S_x` (`exists_orthogonal_svd_boffiMatrix`),
     proves partial isometry (`M * Mᵀ * M = M`) and row coisometry (`M * Mᵀ = 1` under full row
     rank), and proves that every positive singular value of `M` equals `1`
     (`singularValues_boffiMatrix_eq_one_of_lt_rank`).

## Main declarations

- `Papers.arxiv_2105_10673.matrixSx`, `Papers.arxiv_2105_10673.transpose_matrixSx_mul_self`,
  `Papers.arxiv_2105_10673.reducedVelNorm_eq_euclideanNorm_matrixSx`,
  `Papers.arxiv_2105_10673.matrixSx_mulVec_eq_zero_iff`,
  `Papers.arxiv_2105_10673.not_isUnit_matrixSx_of_card_lt`.
- `Papers.arxiv_2105_10673.matrixSy`, `Papers.arxiv_2105_10673.transpose_matrixSy_mul_self`,
  `Papers.arxiv_2105_10673.dualPresNorm_eq_euclideanNorm_matrixSy`.
- `Papers.arxiv_2105_10673.boffiMatrix`,
  `Papers.arxiv_2105_10673.eq_matrixSy_mul_boffiMatrix_mul_matrixSx`,
  `Papers.arxiv_2105_10673.exists_orthogonal_svd_boffiMatrix`,
  `Papers.arxiv_2105_10673.boffiMatrix_mul_transpose_mul_self`,
  `Papers.arxiv_2105_10673.boffiMatrix_mul_transpose_eq_one`,
  `Papers.arxiv_2105_10673.singularValues_boffiMatrix_eq_one_of_lt_rank`.

## Source correspondence

- `stability_constant3.tex`:
  - Section 3 (Eqs. (9)–(12), ``, ``, line 308):
    `matrixSx`, `matrixSy`, `transpose_matrixSx_mul_self`, `transpose_matrixSy_mul_self`,
    `reducedVelNorm_eq_euclideanNorm_matrixSx`, `dualPresNorm_eq_euclideanNorm_matrixSy`,
    `matrixSx_mulVec_eq_zero_iff`, `not_isUnit_matrixSx_of_card_lt`, `boffiMatrix`,
    `eq_matrixSy_mul_boffiMatrix_mul_matrixSx`, `exists_orthogonal_svd_boffiMatrix`,
    `singularValues_boffiMatrix_eq_one_of_lt_rank`.

## Formalization notes

- Equations ``, ``, ``, and line 308
  write `S_x⁻¹` even though `ker S_x = ker E^{2,1}` is nontrivial whenever `card m < card n`
  (`not_isUnit_matrixSx_of_card_lt`); replacing `S_x⁻¹` by
  `(matrixSx E21 M2).hermitianPseudoInverse` restores every identity
  (`eq_matrixSy_mul_boffiMatrix_mul_matrixSx`).
-/

public section

noncomputable section

namespace Papers.arxiv_2105_10673

open Matrix Module
open scoped InnerProductSpace MatrixOrder

/-! ### Private Helpers -/

section PrivateHelpers

private lemma posDef_mul_inv' {k : Type*} [Fintype k] [DecidableEq k] {A : Matrix k k ℝ}
    (hA : A.PosDef) : A * A⁻¹ = 1 :=
  Matrix.mul_nonsing_inv A (A.isUnit_iff_isUnit_det.mp hA.isUnit)

private lemma posDef_inv_mul' {k : Type*} [Fintype k] [DecidableEq k] {A : Matrix k k ℝ}
    (hA : A.PosDef) : A⁻¹ * A = 1 :=
  Matrix.nonsing_inv_mul A (A.isUnit_iff_isUnit_det.mp hA.isUnit)

private lemma isUnit_mulVec_eq_zero_iff' {k : Type*} [Fintype k] [DecidableEq k]
    {A : Matrix k k ℝ} (hA : IsUnit A) {x : k → ℝ} : A *ᵥ x = 0 ↔ x = 0 := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ by rw [hx, mulVec_zero]⟩
  obtain ⟨u, rfl⟩ := hA
  calc x = ((↑u⁻¹ : Matrix k k ℝ) * (↑u : Matrix k k ℝ)) *ᵥ x := by rw [Units.inv_mul, one_mulVec]
    _ = (↑u⁻¹ : Matrix k k ℝ) *ᵥ ((↑u : Matrix k k ℝ) *ᵥ x) := (mulVec_mulVec _ _ _).symm
    _ = 0 := by rw [hx, mulVec_zero]

private lemma norm_toLp_sq {k : Type*} [Fintype k] (x : k → ℝ) :
    ‖WithLp.toLp 2 x‖ ^ 2 = x ⬝ᵥ x := by
  rw [EuclideanSpace.real_norm_sq_eq]; simp only [dotProduct, sq]

private lemma norm_toLp_eq_sqrt_dotProduct {k : Type*} [Fintype k] (x : k → ℝ) :
    ‖WithLp.toLp 2 x‖ = Real.sqrt (x ⬝ᵥ x) := by
  rw [← norm_toLp_sq x, Real.sqrt_sq (norm_nonneg _)]

private lemma dotProduct_transpose_mulVec_eq' {k l : Type*} [Fintype k] [Fintype l]
    (B : Matrix k l ℝ) (p : k → ℝ) (u : l → ℝ) :
    u ⬝ᵥ (Bᵀ *ᵥ p) = p ⬝ᵥ (B *ᵥ u) := by
  rw [dotProduct_mulVec, vecMul_transpose, dotProduct_comm]

private lemma mulVec_self_dotProduct {k l : Type*} [Fintype k] [Fintype l]
    (B : Matrix k l ℝ) (u : l → ℝ) :
    (B *ᵥ u) ⬝ᵥ (B *ᵥ u) = u ⬝ᵥ ((Bᵀ * B) *ᵥ u) := by
  rw [← mulVec_mulVec, dotProduct_transpose_mulVec_eq']

end PrivateHelpers

/-! ### 1. Symmetric Matrix Square Roots `S_x` and `S_y` (Eqs. (9)–(12)) -/

section BoffiSquareRoots

section MatrixSx

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

/-- `matrixSx E21 M2` is positive semidefinite. -/
theorem posSemidef_matrixSx (E21 : Matrix m n ℝ) (M2 : Matrix m m ℝ) :
    (matrixSx E21 M2).PosSemidef := by
  rw [matrixSx_def]; exact Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)

/-- `matrixSx E21 M2` is symmetric. -/
theorem isSymm_matrixSx (E21 : Matrix m n ℝ) (M2 : Matrix m m ℝ) :
    (matrixSx E21 M2).IsSymm :=
  (posSemidef_matrixSx E21 M2).isHermitian.isSymm

/-- **Section 3 Equation (9) (line 281)**: `(matrixSx E21 M2)ᵀ * matrixSx E21 M2 = E21ᵀ * M2 * E21`
whenever `M2` is positive semidefinite. -/
theorem transpose_matrixSx_mul_self (E21 : Matrix m n ℝ) {M2 : Matrix m m ℝ}
    (hM2 : M2.PosSemidef) :
    (matrixSx E21 M2)ᵀ * matrixSx E21 M2 = E21ᵀ * M2 * E21 := by
  rw [(isSymm_matrixSx E21 M2).eq, matrixSx_def,
    CFC.sqrt_mul_sqrt_self _ (posSemidef_divGramMatrix E21 hM2).nonneg, divGramMatrix_def]

/-- **Section 3 Equation (11) Repaired (line 286)**:
`reducedVelNorm E21 M2 u ^ 2 = u ⬝ᵥ ((E21ᵀ * M2 * E21) *ᵥ u)`,
`u ⬝ᵥ ((E21ᵀ * M2 * E21) *ᵥ u) = u ⬝ᵥ (((matrixSx E21 M2)ᵀ * matrixSx E21 M2) *ᵥ u)`, and
`reducedVelNorm E21 M2 u = ‖WithLp.toLp 2 (matrixSx E21 M2 *ᵥ u)‖`. -/
theorem reducedVelNorm_eq_euclideanNorm_matrixSx (E21 : Matrix m n ℝ) {M2 : Matrix m m ℝ}
    (hM2 : M2.PosSemidef) (u : n → ℝ) :
    reducedVelNorm E21 M2 u ^ 2 = u ⬝ᵥ ((E21ᵀ * M2 * E21) *ᵥ u) ∧
      u ⬝ᵥ ((E21ᵀ * M2 * E21) *ᵥ u) = u ⬝ᵥ (((matrixSx E21 M2)ᵀ * matrixSx E21 M2) *ᵥ u) ∧
      reducedVelNorm E21 M2 u = ‖WithLp.toLp 2 (matrixSx E21 M2 *ᵥ u)‖ := by
  have h1 : reducedVelNorm E21 M2 u ^ 2 = u ⬝ᵥ ((E21ᵀ * M2 * E21) *ᵥ u) := by
    rw [reducedVelNorm_sq E21 hM2, divGramMatrix_def]
  have h2 : u ⬝ᵥ ((E21ᵀ * M2 * E21) *ᵥ u) =
      u ⬝ᵥ (((matrixSx E21 M2)ᵀ * matrixSx E21 M2) *ᵥ u) := by
    rw [transpose_matrixSx_mul_self E21 hM2]
  refine ⟨h1, h2, ?_⟩
  rw [norm_toLp_eq_sqrt_dotProduct, mulVec_self_dotProduct, ← h2, ← divGramMatrix_def,
    ← reducedVelNorm_def]

/-- **Exact Kernel Identity for `S_x`**: when `M2` is positive definite,
`matrixSx E21 M2 *ᵥ u = 0 ↔ E21 *ᵥ u = 0`. -/
theorem matrixSx_mulVec_eq_zero_iff {E21 : Matrix m n ℝ} {M2 : Matrix m m ℝ}
    (hM2 : M2.PosDef) (u : n → ℝ) :
    matrixSx E21 M2 *ᵥ u = 0 ↔ E21 *ᵥ u = 0 := by
  have ⟨_, _, hnorm⟩ := reducedVelNorm_eq_euclideanNorm_matrixSx E21 hM2.posSemidef u
  rw [← reducedVelNorm_eq_zero_iff hM2, hnorm, norm_eq_zero]
  exact ⟨fun h ↦ by rw [h]; rfl, fun h ↦ by ext j; exact congrFun (congrArg WithLp.ofLp h) j⟩

/-- Submodule kernel identity `ker (matrixSx E21 M2).mulVecLin = ker E21.mulVecLin`. -/
theorem ker_matrixSx_eq_ker {E21 : Matrix m n ℝ} {M2 : Matrix m m ℝ} (hM2 : M2.PosDef) :
    LinearMap.ker (matrixSx E21 M2).mulVecLin = LinearMap.ker E21.mulVecLin := by
  ext u; exact matrixSx_mulVec_eq_zero_iff hM2 u

/-- **Discrepancy #3 Non-Invertibility of `S_x`**: whenever `Fintype.card m < Fintype.card n`
(as holds on every 2D quadrilateral mesh where
`card m = K_x K_y N² < 2 K_x K_y N² + (K_x + K_y) N = card n`), `matrixSx E21 M2` has a nonzero
null vector `u ≠ 0` (`matrixSx E21 M2 *ᵥ u = 0`). -/
theorem exists_ne_zero_matrixSx_mulVec_eq_zero_of_card_lt {E21 : Matrix m n ℝ}
    {M2 : Matrix m m ℝ} (hM2 : M2.PosDef) (hcard : Fintype.card m < Fintype.card n) :
    ∃ u : n → ℝ, u ≠ 0 ∧ matrixSx E21 M2 *ᵥ u = 0 := by
  have hrn := LinearMap.finrank_range_add_finrank_ker E21.mulVecLin
  have hle : Module.finrank ℝ (LinearMap.range E21.mulVecLin) ≤ Fintype.card m :=
    (Submodule.finrank_le _).trans_eq (Module.finrank_pi (R := ℝ))
  have hfin_n : Module.finrank ℝ (n → ℝ) = Fintype.card n := Module.finrank_pi (R := ℝ)
  have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker E21.mulVecLin) := by omega
  have hne_bot : LinearMap.ker E21.mulVecLin ≠ ⊥ := fun hbot ↦ by
    rw [hbot, finrank_bot] at hker_pos; omega
  obtain ⟨u, hu_mem, hu_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
  exact ⟨u, hu_ne, (matrixSx_mulVec_eq_zero_iff hM2 u).mpr hu_mem⟩

/-- Whenever `Fintype.card m < Fintype.card n` and `M2.PosDef`, `(matrixSx E21 M2).det = 0`. -/
theorem det_matrixSx_eq_zero_of_card_lt {E21 : Matrix m n ℝ} {M2 : Matrix m m ℝ}
    (hM2 : M2.PosDef) (hcard : Fintype.card m < Fintype.card n) :
    (matrixSx E21 M2).det = 0 := by
  obtain ⟨u, hu_ne, hu0⟩ := exists_ne_zero_matrixSx_mulVec_eq_zero_of_card_lt hM2 hcard
  exact Matrix.exists_mulVec_eq_zero_iff.mp ⟨u, hu_ne, hu0⟩

/-- Whenever `Fintype.card m < Fintype.card n` and `M2.PosDef`, `matrixSx E21 M2` is not invertible
(`¬ IsUnit (matrixSx E21 M2)`). -/
theorem not_isUnit_matrixSx_of_card_lt {E21 : Matrix m n ℝ} {M2 : Matrix m m ℝ}
    (hM2 : M2.PosDef) (hcard : Fintype.card m < Fintype.card n) :
    ¬ IsUnit (matrixSx E21 M2) := by
  rw [isUnit_iff_isUnit_det, det_matrixSx_eq_zero_of_card_lt hM2 hcard]
  exact not_isUnit_zero

/-- Right range-projector absorption `E21 * (matrixSx E21 M2).hermitianRangeProj = E21` via
`ker (matrixSx E21 M2) = ker E21`. -/
theorem mul_hermitianRangeProj_matrixSx_eq (E21 : Matrix m n ℝ) {M2 : Matrix m m ℝ}
    (hM2 : M2.PosDef) :
    E21 * (matrixSx E21 M2).hermitianRangeProj = E21 := by
  classical
  have hSx_herm : (matrixSx E21 M2).IsHermitian := (posSemidef_matrixSx E21 M2).isHermitian
  apply toEuclideanLin.injective
  refine LinearMap.ext fun x ↦ ?_
  have hlhs : (E21 * (matrixSx E21 M2).hermitianRangeProj).toEuclideanLin x =
      E21.toEuclideanLin ((matrixSx E21 M2).hermitianRangeProj.toEuclideanLin x) := by
    simp only [toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply]
  rw [hlhs, toEuclideanLin_hermitianRangeProj hSx_herm]
  set r := x - (matrixSx E21 M2).toEuclideanLin.range.starProjection x
  have hdiff_orth : r ∈ (LinearMap.range (matrixSx E21 M2).toEuclideanLin)ᗮ :=
    Submodule.sub_starProjection_mem_orthogonal x
  have hSx_ker : (matrixSx E21 M2).toEuclideanLin r = 0 := by
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    rw [(isSymmetric_toEuclideanLin_iff.mpr hSx_herm) r ((matrixSx E21 M2).toEuclideanLin r),
      real_inner_comm]
    exact (Submodule.mem_orthogonal _ _).mp hdiff_orth
      ((matrixSx E21 M2).toEuclideanLin ((matrixSx E21 M2).toEuclideanLin r))
      ⟨(matrixSx E21 M2).toEuclideanLin r, rfl⟩
  have hSx_vec : matrixSx E21 M2 *ᵥ r.ofLp = 0 := by
    ext j
    exact congrFun (congrArg WithLp.ofLp hSx_ker) j
  have hE_vec : E21 *ᵥ r.ofLp = 0 := (matrixSx_mulVec_eq_zero_iff hM2 r.ofLp).mp hSx_vec
  have hE_zero : E21.toEuclideanLin r = 0 := by ext i; exact congrFun hE_vec i
  dsimp only [r] at hE_zero
  rw [map_sub, sub_eq_zero] at hE_zero
  exact hE_zero.symm

/-- Right absorption `E21 * ((matrixSx E21 M2).hermitianPseudoInverse * matrixSx E21 M2) = E21`. -/
theorem mul_hermitianPseudoInverse_mul_matrixSx_eq (E21 : Matrix m n ℝ) {M2 : Matrix m m ℝ}
    (hM2 : M2.PosDef) :
    E21 * ((matrixSx E21 M2).hermitianPseudoInverse * matrixSx E21 M2) = E21 := by
  rw [← (commute_hermitianPseudoInverse (matrixSx E21 M2)).eq, ← hermitianRangeProj_def]
  exact mul_hermitianRangeProj_matrixSx_eq E21 hM2

end MatrixSx

section MatrixSy

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- `matrixSy hM2` is symmetric. -/
theorem isSymm_matrixSy {M2 : Matrix m m ℝ} (hM2 : M2.PosDef) :
    (matrixSy hM2).IsSymm :=
  hM2.isSymm_invSqrt

/-- `matrixSy hM2` is positive definite. -/
theorem posDef_matrixSy {M2 : Matrix m m ℝ} (hM2 : M2.PosDef) :
    (matrixSy hM2).PosDef :=
  hM2.posDef_invSqrt

/-- `(matrixSy hM2)⁻¹ = CFC.sqrt M2`. -/
theorem inv_matrixSy {M2 : Matrix m m ℝ} (hM2 : M2.PosDef) :
    (matrixSy hM2)⁻¹ = CFC.sqrt M2 :=
  Matrix.inv_eq_right_inv hM2.invSqrt_mul_sqrt

/-- **Section 3 Equation (10) (line 282)**: `(matrixSy hM2)ᵀ * matrixSy hM2 = M2⁻¹`. -/
theorem transpose_matrixSy_mul_self {M2 : Matrix m m ℝ} (hM2 : M2.PosDef) :
    (matrixSy hM2)ᵀ * matrixSy hM2 = M2⁻¹ := by
  rw [(isSymm_matrixSy hM2).eq, matrixSy_def, hM2.invSqrt_mul_invSqrt]

/-- **Section 3 Equation (12) Repaired (line 287)**:
`dualPresNorm M2 p ^ 2 = p ⬝ᵥ (M2⁻¹ *ᵥ p)`,
`p ⬝ᵥ (M2⁻¹ *ᵥ p) = p ⬝ᵥ (((matrixSy hM2)ᵀ * matrixSy hM2) *ᵥ p)`, and
`dualPresNorm M2 p = ‖WithLp.toLp 2 (matrixSy hM2 *ᵥ p)‖`. -/
theorem dualPresNorm_eq_euclideanNorm_matrixSy {M2 : Matrix m m ℝ} (hM2 : M2.PosDef)
    (p : m → ℝ) :
    dualPresNorm M2 p ^ 2 = p ⬝ᵥ (M2⁻¹ *ᵥ p) ∧
      p ⬝ᵥ (M2⁻¹ *ᵥ p) = p ⬝ᵥ (((matrixSy hM2)ᵀ * matrixSy hM2) *ᵥ p) ∧
      dualPresNorm M2 p = ‖WithLp.toLp 2 (matrixSy hM2 *ᵥ p)‖ := by
  have h1 : dualPresNorm M2 p ^ 2 = p ⬝ᵥ (M2⁻¹ *ᵥ p) := dualPresNorm_sq hM2 p
  have h2 : p ⬝ᵥ (M2⁻¹ *ᵥ p) = p ⬝ᵥ (((matrixSy hM2)ᵀ * matrixSy hM2) *ᵥ p) := by
    rw [transpose_matrixSy_mul_self hM2]
  refine ⟨h1, h2, ?_⟩
  rw [norm_toLp_eq_sqrt_dotProduct, mulVec_self_dotProduct, ← h2, ← dualPresNorm_def]

end MatrixSy

end BoffiSquareRoots

/-! ### 2. Moore–Penrose Normalized Boffi Matrix, Recovery, and Orthogonal SVD -/

section BoffiDecomposition

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- Equivalent form `boffiMatrix E21 hM2 = CFC.sqrt M2 * E21 * (matrixSx E21 M2)⁺`. -/
theorem boffiMatrix_eq_sqrt_mul (E21 : Matrix m n ℝ) {M2 : Matrix m m ℝ} (hM2 : M2.PosDef) :
    boffiMatrix E21 hM2 =
      CFC.sqrt M2 * E21 * (matrixSx E21 M2).hermitianPseudoInverse := by
  rw [boffiMatrix_def, inv_matrixSy]

/-- **Section 3 Exact Recovery Equation (14) (``, line 297)**:
`E21 = matrixSy hM2 * boffiMatrix E21 hM2 * matrixSx E21 M2`. -/
theorem eq_matrixSy_mul_boffiMatrix_mul_matrixSx (E21 : Matrix m n ℝ) {M2 : Matrix m m ℝ}
    (hM2 : M2.PosDef) :
    E21 = matrixSy hM2 * boffiMatrix E21 hM2 * matrixSx E21 M2 := by
  calc E21
      = E21 * ((matrixSx E21 M2).hermitianPseudoInverse * matrixSx E21 M2) :=
        (mul_hermitianPseudoInverse_mul_matrixSx_eq E21 hM2).symm
    _ = (matrixSy hM2 * (matrixSy hM2)⁻¹) *
          (E21 * ((matrixSx E21 M2).hermitianPseudoInverse * matrixSx E21 M2)) := by
        rw [posDef_mul_inv' (posDef_matrixSy hM2), Matrix.one_mul]
    _ = matrixSy hM2 * boffiMatrix E21 hM2 * matrixSx E21 M2 := by
        rw [boffiMatrix_def]; simp only [Matrix.mul_assoc]

/-- `boffiMatrix E21 hM2 = 0` holds if and only if `E21 = 0`. -/
theorem boffiMatrix_eq_zero_iff (E21 : Matrix m n ℝ) {M2 : Matrix m m ℝ} (hM2 : M2.PosDef) :
    boffiMatrix E21 hM2 = 0 ↔ E21 = 0 := by
  refine ⟨fun h0 ↦ ?_, fun h0 ↦ by rw [boffiMatrix_def, h0, Matrix.mul_zero, Matrix.zero_mul]⟩
  rw [eq_matrixSy_mul_boffiMatrix_mul_matrixSx E21 hM2, h0, Matrix.mul_zero, Matrix.zero_mul]

/-- **Section 3 Singular Value Decomposition (`` & ``)**:
`boffiMatrix E21 hM2` admits real orthogonal matrices `V ∈ Matrix.orthogonalGroup m ℝ` and
`U ∈ Matrix.orthogonalGroup n ℝ` and the rectangular diagonal matrix `S` of singular values of
`(boffiMatrix E21 hM2).toEuclideanLin` (indexed via `Fintype.equivFin`) such that
`boffiMatrix E21 hM2 = V * S * U` and `E21 = matrixSy hM2 * V * S * U * matrixSx E21 M2`. -/
theorem exists_orthogonal_svd_boffiMatrix (E21 : Matrix m n ℝ) {M2 : Matrix m m ℝ}
    (hM2 : M2.PosDef) :
    let em := Fintype.equivFin m
    let en := Fintype.equivFin n
    let σ := (boffiMatrix E21 hM2).toEuclideanLin.singularValues
    let S : Matrix m n ℝ :=
      Matrix.of fun i j ↦ if (em i : ℕ) = (en j : ℕ) then σ (en j) else 0
    ∃ (V : Matrix.orthogonalGroup m ℝ) (U : Matrix.orthogonalGroup n ℝ),
      boffiMatrix E21 hM2 = (V : Matrix m m ℝ) * S * (U : Matrix n n ℝ) ∧
      E21 = matrixSy hM2 * (V : Matrix m m ℝ) * S * (U : Matrix n n ℝ) * matrixSx E21 M2 := by
  intro em en σ S
  let bm : OrthonormalBasis m ℝ (EuclideanSpace ℝ m) := EuclideanSpace.basisFun m ℝ
  let bn : OrthonormalBasis n ℝ (EuclideanSpace ℝ n) := EuclideanSpace.basisFun n ℝ
  let fm : OrthonormalBasis (Fin (Fintype.card m)) ℝ (EuclideanSpace ℝ m) := bm.reindex em
  let fn : OrthonormalBasis (Fin (Fintype.card n)) ℝ (EuclideanSpace ℝ n) := bn.reindex en
  obtain ⟨U_op, V_op, hfac⟩ :=
    (boffiMatrix E21 hM2).toEuclideanLin.exists_linearIsometryEquiv_eq_comp_toLin_comp fn fm
  have hcU : (U_op : EuclideanSpace ℝ m →ₗ[ℝ] EuclideanSpace ℝ m) =
      U_op.toLinearEquiv.toLinearMap := rfl
  have hcV : (V_op : EuclideanSpace ℝ n →ₗ[ℝ] EuclideanSpace ℝ n) =
      V_op.toLinearEquiv.toLinearMap := rfl
  rw [hcU, hcV] at hfac
  let V_mat : Matrix m m ℝ :=
    LinearMap.toMatrix bm.toBasis bm.toBasis U_op.toLinearEquiv.toLinearMap
  let U_mat : Matrix n n ℝ :=
    LinearMap.toMatrix bn.toBasis bn.toBasis V_op.toLinearEquiv.toLinearMap
  have hV_orth : V_mat ∈ Matrix.orthogonalGroup m ℝ := U_op.toMatrix_mem_unitaryGroup bm bm
  have hU_orth : U_mat ∈ Matrix.orthogonalGroup n ℝ := V_op.toMatrix_mem_unitaryGroup bn bn
  let D_fin : Matrix (Fin (Fintype.card m)) (Fin (Fintype.card n)) ℝ :=
    Matrix.of fun j i ↦ if (j : ℕ) = i then σ i else 0
  have hD_mat : LinearMap.toMatrix bn.toBasis bm.toBasis
      (Matrix.toLin fn.toBasis fm.toBasis D_fin) = S := by
    ext i j
    dsimp only [S]
    rw [Matrix.of_apply, LinearMap.toMatrix_apply]
    have hbn : bn.toBasis j = fn (en j) := by
      simp only [fn, OrthonormalBasis.coe_toBasis, OrthonormalBasis.reindex_apply,
        Equiv.symm_apply_apply]
    rw [hbn, Matrix.toLin_of_ite_val_eq_apply (d := fun k ↦ σ k)]
    split_ifs with hlt heq heq'
    · rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
      have hfm : fm ⟨↑(en j), hlt⟩ = bm.toBasis (em.symm ⟨↑(en j), hlt⟩) := by
        simp only [fm, OrthonormalBasis.coe_toBasis, OrthonormalBasis.reindex_apply]
      have hisym : em.symm ⟨↑(en j), hlt⟩ = i :=
        em.injective ((Equiv.apply_symm_apply _ _).trans (Fin.ext heq.symm))
      rw [hfm, hisym, Module.Basis.repr_self, Finsupp.single_eq_same, mul_one]
    · rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
      have hfm : fm ⟨↑(en j), hlt⟩ = bm.toBasis (em.symm ⟨↑(en j), hlt⟩) := by
        simp only [fm, OrthonormalBasis.coe_toBasis, OrthonormalBasis.reindex_apply]
      have hne : em.symm ⟨↑(en j), hlt⟩ ≠ i := fun h ↦ by
        have := congrArg (fun x ↦ (em x : ℕ)) h
        simp only [Equiv.apply_symm_apply] at this
        exact heq this.symm
      rw [hfm, Module.Basis.repr_self, Finsupp.single_eq_of_ne hne.symm, mul_zero]
    · exact absurd (heq' ▸ (em i).isLt) hlt
    · simp
  have hM_eq : boffiMatrix E21 hM2 = V_mat * S * U_mat := by
    have hmat := congrArg (LinearMap.toMatrix bn.toBasis bm.toBasis) hfac
    have hlhs : LinearMap.toMatrix bn.toBasis bm.toBasis (boffiMatrix E21 hM2).toEuclideanLin =
        boffiMatrix E21 hM2 := by
      rw [toEuclideanLin_eq_toLin_orthonormal]
      exact LinearMap.toMatrix_toLin bn.toBasis bm.toBasis (boffiMatrix E21 hM2)
    rw [hlhs, LinearMap.toMatrix_comp bn.toBasis bm.toBasis bm.toBasis,
      LinearMap.toMatrix_comp bn.toBasis bn.toBasis bm.toBasis, ← Matrix.mul_assoc] at hmat
    change boffiMatrix E21 hM2 =
      V_mat * LinearMap.toMatrix bn.toBasis bm.toBasis (Matrix.toLin fn.toBasis fm.toBasis D_fin) *
        U_mat at hmat
    rwa [hD_mat] at hmat
  refine ⟨⟨V_mat, hV_orth⟩, ⟨U_mat, hU_orth⟩, hM_eq, ?_⟩
  have hrec := eq_matrixSy_mul_boffiMatrix_mul_matrixSx E21 hM2
  rw [hM_eq] at hrec
  simpa only [Matrix.mul_assoc] using hrec

/-- Initial Gram identity
`(boffiMatrix E21 hM2)ᵀ * boffiMatrix E21 hM2 = (matrixSx E21 M2).hermitianRangeProj`. -/
theorem transpose_boffiMatrix_mul_self_eq_hermitianRangeProj (E21 : Matrix m n ℝ)
    {M2 : Matrix m m ℝ} (hM2 : M2.PosDef) :
    (boffiMatrix E21 hM2)ᵀ * boffiMatrix E21 hM2 =
      (matrixSx E21 M2).hermitianRangeProj := by
  have hSx_symm : (matrixSx E21 M2).hermitianPseudoInverseᵀ =
      (matrixSx E21 M2).hermitianPseudoInverse :=
    (isHermitian_hermitianPseudoInverse (matrixSx E21 M2)).isSymm.eq
  have hsqrt_symm : (CFC.sqrt M2)ᵀ = CFC.sqrt M2 :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg M2)).isHermitian.isSymm.eq
  calc (boffiMatrix E21 hM2)ᵀ * boffiMatrix E21 hM2
      = ((matrixSx E21 M2).hermitianPseudoInverse * E21ᵀ * CFC.sqrt M2) *
          (CFC.sqrt M2 * E21 * (matrixSx E21 M2).hermitianPseudoInverse) := by
        rw [boffiMatrix_eq_sqrt_mul, transpose_mul, transpose_mul, hSx_symm, hsqrt_symm]
        simp only [Matrix.mul_assoc]
    _ = (matrixSx E21 M2).hermitianPseudoInverse *
          (E21ᵀ * (CFC.sqrt M2 * CFC.sqrt M2) * E21) *
          (matrixSx E21 M2).hermitianPseudoInverse := by
        simp only [Matrix.mul_assoc]
    _ = (matrixSx E21 M2).hermitianPseudoInverse *
          ((matrixSx E21 M2) * (matrixSx E21 M2)) *
          (matrixSx E21 M2).hermitianPseudoInverse := by
        rw [CFC.sqrt_mul_sqrt_self M2 hM2.posSemidef.nonneg,
          ← transpose_matrixSx_mul_self E21 hM2.posSemidef, (isSymm_matrixSx E21 M2).eq]
    _ = ((matrixSx E21 M2).hermitianPseudoInverse * matrixSx E21 M2 *
          (matrixSx E21 M2).hermitianPseudoInverse) * matrixSx E21 M2 := by
        have hcomm := (commute_hermitianPseudoInverse (matrixSx E21 M2)).eq
        calc (matrixSx E21 M2).hermitianPseudoInverse *
              (matrixSx E21 M2 * matrixSx E21 M2) *
              (matrixSx E21 M2).hermitianPseudoInverse
            = (matrixSx E21 M2).hermitianPseudoInverse * matrixSx E21 M2 *
              (matrixSx E21 M2 * (matrixSx E21 M2).hermitianPseudoInverse) := by
                simp only [Matrix.mul_assoc]
          _ = ((matrixSx E21 M2).hermitianPseudoInverse * matrixSx E21 M2 *
              (matrixSx E21 M2).hermitianPseudoInverse) * matrixSx E21 M2 := by
                rw [hcomm]; simp only [Matrix.mul_assoc]
    _ = (matrixSx E21 M2).hermitianRangeProj := by
        rw [hermitianPseudoInverse_mul_self_mul,
          ← (commute_hermitianPseudoInverse (matrixSx E21 M2)).eq, hermitianRangeProj_def]

/-- Partial-isometry equation
`boffiMatrix E21 hM2 * (boffiMatrix E21 hM2)ᵀ * boffiMatrix E21 hM2 = boffiMatrix E21 hM2`. -/
theorem boffiMatrix_mul_transpose_mul_self (E21 : Matrix m n ℝ) {M2 : Matrix m m ℝ}
    (hM2 : M2.PosDef) :
    boffiMatrix E21 hM2 * (boffiMatrix E21 hM2)ᵀ * boffiMatrix E21 hM2 =
      boffiMatrix E21 hM2 := by
  have hpinv_range :
      (matrixSx E21 M2).hermitianPseudoInverse * (matrixSx E21 M2).hermitianRangeProj =
        (matrixSx E21 M2).hermitianPseudoInverse := by
    rw [hermitianRangeProj_def, ← Matrix.mul_assoc, hermitianPseudoInverse_mul_self_mul]
  calc boffiMatrix E21 hM2 * (boffiMatrix E21 hM2)ᵀ * boffiMatrix E21 hM2
      = boffiMatrix E21 hM2 * ((boffiMatrix E21 hM2)ᵀ * boffiMatrix E21 hM2) := by
        rw [Matrix.mul_assoc]
    _ = ((matrixSy hM2)⁻¹ * E21) *
          ((matrixSx E21 M2).hermitianPseudoInverse * (matrixSx E21 M2).hermitianRangeProj) := by
        rw [transpose_boffiMatrix_mul_self_eq_hermitianRangeProj, boffiMatrix_def, Matrix.mul_assoc]
    _ = boffiMatrix E21 hM2 := by rw [hpinv_range, ← boffiMatrix_def]

/-- `boffiMatrix E21 hM2 * (boffiMatrix E21 hM2)ᵀ` is symmetric. -/
theorem isSymm_boffiMatrix_mul_transpose (E21 : Matrix m n ℝ) {M2 : Matrix m m ℝ}
    (hM2 : M2.PosDef) :
    (boffiMatrix E21 hM2 * (boffiMatrix E21 hM2)ᵀ).IsSymm := by
  rw [IsSymm, transpose_mul, transpose_transpose]

/-- `boffiMatrix E21 hM2 * (boffiMatrix E21 hM2)ᵀ` is idempotent (an orthogonal projection). -/
theorem boffiMatrix_mul_transpose_mul_boffiMatrix_mul_transpose (E21 : Matrix m n ℝ)
    {M2 : Matrix m m ℝ} (hM2 : M2.PosDef) :
    (boffiMatrix E21 hM2 * (boffiMatrix E21 hM2)ᵀ) *
      (boffiMatrix E21 hM2 * (boffiMatrix E21 hM2)ᵀ) =
      boffiMatrix E21 hM2 * (boffiMatrix E21 hM2)ᵀ := by
  calc (boffiMatrix E21 hM2 * (boffiMatrix E21 hM2)ᵀ) *
          (boffiMatrix E21 hM2 * (boffiMatrix E21 hM2)ᵀ)
      = (boffiMatrix E21 hM2 * (boffiMatrix E21 hM2)ᵀ * boffiMatrix E21 hM2) *
          (boffiMatrix E21 hM2)ᵀ := by simp only [Matrix.mul_assoc]
    _ = boffiMatrix E21 hM2 * (boffiMatrix E21 hM2)ᵀ := by
        rw [boffiMatrix_mul_transpose_mul_self]

/-- **Row Coisometry of `boffiMatrix`**: when `E21` has full row rank,
`boffiMatrix E21 hM2 * (boffiMatrix E21 hM2)ᵀ = 1`. -/
theorem boffiMatrix_mul_transpose_eq_one {E21 : Matrix m n ℝ} {M2 : Matrix m m ℝ}
    (hE : E21.HasFullRowRank) (hM2 : M2.PosDef) :
    boffiMatrix E21 hM2 * (boffiMatrix E21 hM2)ᵀ = 1 := by
  have hM_surj : (boffiMatrix E21 hM2).HasFullRowRank := by
    rw [hasFullRowRank_def]
    intro y
    obtain ⟨u, hu⟩ := hE.surjective_mulVec (matrixSy hM2 *ᵥ y)
    refine ⟨matrixSx E21 M2 *ᵥ u, ?_⟩
    change boffiMatrix E21 hM2 *ᵥ (matrixSx E21 M2 *ᵥ u) = y
    have hrec : (matrixSy hM2 * boffiMatrix E21 hM2 * matrixSx E21 M2) *ᵥ u =
        matrixSy hM2 *ᵥ y := by
      rwa [← eq_matrixSy_mul_boffiMatrix_mul_matrixSx E21 hM2]
    have hrec' : matrixSy hM2 *ᵥ (boffiMatrix E21 hM2 *ᵥ (matrixSx E21 M2 *ᵥ u) - y) = 0 := by
      rw [mulVec_sub, ← hrec]; simp only [mulVec_mulVec, Matrix.mul_assoc, sub_self]
    exact sub_eq_zero.mp ((isUnit_mulVec_eq_zero_iff' (posDef_matrixSy hM2).isUnit).mp hrec')
  have hright : (boffiMatrix E21 hM2 * (boffiMatrix E21 hM2)ᵀ - 1) * boffiMatrix E21 hM2 = 0 := by
    rw [Matrix.sub_mul, Matrix.one_mul, boffiMatrix_mul_transpose_mul_self, sub_self]
  have htr : (boffiMatrix E21 hM2)ᵀ *
      (boffiMatrix E21 hM2 * (boffiMatrix E21 hM2)ᵀ - 1) = 0 := by
    have h0 := congrArg transpose hright
    rwa [transpose_zero, transpose_mul, transpose_sub, transpose_one,
      (isSymm_boffiMatrix_mul_transpose E21 hM2).eq] at h0
  rw [← sub_eq_zero]
  ext i j
  have hcol : (boffiMatrix E21 hM2 * (boffiMatrix E21 hM2)ᵀ - 1) *ᵥ Pi.single j 1 = 0 := by
    apply (hM_surj.transpose_mulVec_eq_zero_iff).mp
    rw [mulVec_mulVec, htr, zero_mulVec]
  simpa only [mulVec_single_one, col_apply, Pi.zero_apply, Matrix.zero_apply] using congrFun hcol i

/-- Every positive singular value of `(boffiMatrix E21 hM2).toEuclideanLin` equals `1`:
for every index `i < rank (boffiMatrix E21 hM2)`,
`(boffiMatrix E21 hM2).toEuclideanLin.singularValues i = 1`. -/
theorem singularValues_boffiMatrix_eq_one_of_lt_rank (E21 : Matrix m n ℝ) {M2 : Matrix m m ℝ}
    (hM2 : M2.PosDef) {i : ℕ}
    (hi : i < Module.finrank ℝ (LinearMap.range (boffiMatrix E21 hM2).toEuclideanLin)) :
    (boffiMatrix E21 hM2).toEuclideanLin.singularValues i = 1 := by
  let T := (boffiMatrix E21 hM2).toEuclideanLin
  have hle : i < Module.finrank ℝ (EuclideanSpace ℝ n) := hi.trans_le T.finrank_range_le
  let k : Fin (Module.finrank ℝ (EuclideanSpace ℝ n)) := ⟨i, hle⟩
  have hσ_pos : 0 < T.singularValues k := T.singularValues_pos_iff_lt_finrank_range.mpr hi
  have hadj : T.adjoint = (boffiMatrix E21 hM2)ᵀ.toEuclideanLin := by
    rw [← toEuclideanLin_conjTranspose_eq_adjoint, conjTranspose_eq_transpose_of_trivial]
  have hpi : T (T.adjoint (T (T.rightSingularBasis k))) = T (T.rightSingularBasis k) := by
    rw [hadj]
    have hmul := congrArg (fun A ↦ A.toEuclideanLin (T.rightSingularBasis k))
      (boffiMatrix_mul_transpose_mul_self E21 hM2)
    simpa only [T, toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply] using hmul
  have heig : T (T.adjoint (T (T.rightSingularBasis k))) =
      (T.singularValues k ^ 2) • T (T.rightSingularBasis k) := by
    have h := congrArg T (T.adjoint_comp_self_rightSingularBasis k)
    simpa only [LinearMap.comp_apply, map_smul, RCLike.ofReal_real_eq_id, id_eq] using h
  rw [hpi] at heig
  have hnorm := congrArg norm heig
  rw [norm_smul, Real.norm_of_nonneg (sq_nonneg _), T.norm_apply_rightSingularBasis k] at hnorm
  have hsq1 : T.singularValues k ^ 2 = 1 := mul_right_cancel₀ hσ_pos.ne' (by linarith)
  exact (sq_eq_one_iff.mp hsq1).resolve_right (by linarith)

end BoffiDecomposition

end Papers.arxiv_2105_10673
