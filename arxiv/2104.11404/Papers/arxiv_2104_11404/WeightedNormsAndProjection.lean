module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dylan Matthew Copeland, Siu Wun Cheung,
   Kevin Huynh, Youngsoo Choi, "Reduced order models for Lagrangian hydrodynamics",
   arXiv:2104.11404, https://arxiv.org/abs/2104.11404, DOI:
   https://doi.org/10.1016/j.cma.2021.114259. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.FractionalPower
public import PaperLib.NumericalAnalysis.ModelReduction.WeightedProj

/-!
# Weighted Norms, Cholesky Factorizations, and Projection Operators

Formalization of the finite-element weighted inner-product norms, lower-triangular outer Cholesky
factorizations, spectral fractional-power bridges, Galerkin mass-weighted orthogonal projectors,
and rectangular oversampled DEIM oblique projectors from Section 5 (`\label{sec:errorbound}`) of
Dylan Matthew Copeland, Siu Wun Cheung, Kevin Huynh, and Youngsoo Choi, *Reduced order models for
Lagrangian hydrodynamics* (`arXiv:2104.11404`, compiled source `pap_rev.tex`, lines 1499–1759).

## Main declarations

- **Outer Cholesky factorization (`\eqref{eq:cholesky}`)**: `choleskyOuterLower`,
  `choleskyOuterLower_def`, `choleskyOuterLower_apply`,
  `isLowerTriangular_choleskyOuterLower`,
  `choleskyOuterLower_diag_pos`, `isUnit_choleskyOuterLower`,
  `choleskyOuterLower_mul_transpose_self`,
  `transpose_choleskyOuterLower_inv_mul_inv`,
  `qNorm_eq_euclidean_transpose_choleskyOuterLower`,
  `qNorm_inv_eq_euclidean_inv_choleskyOuterLower`,
  `qNorm_inv_mulVec_eq`.
- **Fractional-power and Cholesky spectral norm bridges (`\eqref{eq:res4a}`, `\eqref{eq:res5a}`)**:
  `posSemidefRpow_neg_one_eq_inv`,
  `posSemidefRpow_neg_half_sq_eq_inv`, `posSemidefRpow_half_sq_eq`,
  `l2_opNorm_posSemidefRpow_neg_half_sq`,
  `l2_opNorm_posSemidefRpow_half_sq`,
  `l2_opNorm_choleskyOuterLower_inv_eq`,
  `l2_opNorm_choleskyOuterLower_inv_transpose_eq`,
  `qNorm_one_eq_norm_toLp`, `qNorm_one_mulVec_le_l2OpNorm`,
  `qOpNorm_one_eq_l2_opNorm`,
  `qNorm_inv_le_rpow_neg_half_mul_euclidean`,
  `qNorm_one_inv_choleskyOuterLower_le`,
  `qNorm_one_le_rpow_neg_half_mul_qNorm`,
  `qNorm_one_allOnesVec`, `qNorm_one_mulVec_eq`,
  `l2_opNorm_le_one_of_isQOrthonormal`,
  `l2_opNorm_transpose_le_one_of_isQOrthonormal`,
  `qNorm_one_transpose_mulVec_le`,
  `l2_opNorm_qOrthProj_one_le_one`.
- **Weighted product norm (`\eqref{eq:fullnorm}`)**: `fullInner`,
  `fullInner_def`, `fullNormSq`, `fullNormSq_def`,
  `fullNorm`, `fullNorm_def`, `fullNorm_nonneg`,
  `fullNorm_zero`, `fullNorm_neg`, `fullNorm_smul`,
  `fullNorm_sq`, `fullNorm_eq_zero_iff`,
  `abs_fullInner_le`, `fullNorm_add_le`,
  `fullNorm_sub_le`, `qNorm_fst_le_fullNorm`,
  `qNorm_snd_fst_le_fullNorm`, `qNorm_one_snd_snd_le_fullNorm`,
  `fullNorm_le_sqrt_three_mul`, `fullNorm_le_add`,
  `fullNorm_le_euclidean_mul`, `euclidean_le_fullNorm_mul`,
  `continuous_fullNorm`.
- **Weighted Galerkin orthogonal projector**: `galReducedMass`,
  `galReducedMass_def`, `isSymm_galReducedMass`,
  `posDef_galReducedMass`, `posDef_galReducedMass_of_isQOrthonormal`,
  `galOrthProj`, `galOrthProj_def`,
  `galOrthProj_mul_self`, `galOrthProj_mul_left`,
  `transpose_mul_galOrthProj_eq`, `transpose_mul_mass_mul_galOrthProj`,
  `qInner_mulVec_sub_galOrthProj`, `qNormSq_pythagorean_galOrthProj`,
  `qNorm_sub_galOrthProj_le`, `qNorm_sub_galOrthProj_eq_iff`,
  `qOpNorm_galOrthProj_le_one`, `qOpNorm_one_sub_galOrthProj_le_one`,
  `choleskyGalerkinProj`, `choleskyGalerkinProj_def`,
  `isSymm_choleskyGalerkinProj`, `choleskyGalerkinProj_mul_self`,
  `l2_opNorm_choleskyGalerkinProj_le_one`,
  `choleskyOuterLower_inv_mulVec_galerkinForce`,
  `qNorm_galerkinForce_le`.
- **Rectangular DEIM oblique projector (`\eqref{eq:DEIM_f}`, `\eqref{eq:rhsproj}`)**:
  `deimObliqProj`, `deimObliqProj_def`,
  `deimObliqProj_mul_self`, `deimObliqProj_mul_left`,
  `one_sub_deimObliqProj_mul_one_sub_orth`,
  `l2_opNorm_deimObliqProj_le`, `l2_opNorm_deimObliqProj_eq`,
  `l2_opNorm_one_sub_deimObliqProj_le`,
  `l2_opNorm_one_sub_deimObliqProj_fin_le`,
  `qNorm_one_sub_deimObliqProj_le`.

## Source correspondence

- `pap_rev.tex`, Section 5 (`\label{sec:errorbound}`,
  lines 1499–1759):
  - `\eqref{eq:cholesky}`: `choleskyOuterLower`,
    `isLowerTriangular_choleskyOuterLower`,
    `choleskyOuterLower_diag_pos`,
    `choleskyOuterLower_mul_transpose_self`.
  - `\eqref{eq:fullnorm}`: `fullInner`, `fullNormSq`,
    `fullNorm`, `fullNorm_le_sqrt_three_mul`.
  - `\eqref{eq:res2a}`, `\eqref{eq:res3a}`: `choleskyGalerkinProj`,
    `isSymm_choleskyGalerkinProj`, `choleskyGalerkinProj_mul_self`,
    `l2_opNorm_choleskyGalerkinProj_le_one`,
    `choleskyOuterLower_inv_mulVec_galerkinForce`,
    `l2_opNorm_qOrthProj_one_le_one`.
  - `\eqref{eq:res4a}`, `\eqref{eq:res5a}`:
    `l2_opNorm_choleskyOuterLower_inv_eq`,
    `l2_opNorm_choleskyOuterLower_inv_transpose_eq`,
    `qNorm_one_le_rpow_neg_half_mul_qNorm`,
    `qNorm_galerkinForce_le`.
  - `\eqref{eq:DEIM_f}`, `\eqref{eq:rhsproj}`, `\eqref{eq:errorbound_DEIM}`:
    `deimObliqProj`, `deimObliqProj_mul_self`,
    `deimObliqProj_mul_left`,
    `one_sub_deimObliqProj_mul_one_sub_orth`,
    `l2_opNorm_deimObliqProj_le`,
    `l2_opNorm_one_sub_deimObliqProj_le`,
    `qNorm_one_sub_deimObliqProj_le`.

## Formalization notes

None.
-/

public section

open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2104_11404

/-! ### 1. Outer Lower-Triangular Cholesky Factorization -/

section CholeskyOuter

variable {n : Type*} [Fintype n]

/-- Outer lower-triangular Cholesky factor `L` of a symmetric positive-definite real matrix `M`,
defined as the transpose of `hM.choleskyUpper` and satisfying `L * Lᵀ = M`. -/
noncomputable def choleskyOuterLower [LinearOrder n] {M : Matrix n n ℝ} (hM : M.PosDef) :
    Matrix n n ℝ :=
  hM.choleskyUpperᵀ

/-- Unfolded definition of `choleskyOuterLower`. -/
theorem choleskyOuterLower_def [LinearOrder n] {M : Matrix n n ℝ} (hM : M.PosDef) :
    choleskyOuterLower hM = hM.choleskyUpperᵀ := by rfl

/-- Entrywise evaluation of `choleskyOuterLower`. -/
@[simp, grind =]
theorem choleskyOuterLower_apply [LinearOrder n] {M : Matrix n n ℝ} (hM : M.PosDef)
    (i j : n) : choleskyOuterLower hM i j = hM.choleskyUpper j i := by rfl

/-- The outer Cholesky factor `choleskyOuterLower hM` is lower triangular. -/
theorem isLowerTriangular_choleskyOuterLower [LinearOrder n] {M : Matrix n n ℝ}
    (hM : M.PosDef) : (choleskyOuterLower hM).IsLowerTriangular :=
  hM.isUpperTriangular_choleskyUpper.transpose

/-- Every diagonal entry of `choleskyOuterLower hM` is strictly positive. -/
theorem choleskyOuterLower_diag_pos [LinearOrder n] {M : Matrix n n ℝ} (hM : M.PosDef)
    (i : n) : 0 < choleskyOuterLower hM i i :=
  hM.choleskyUpper_diag_pos i

/-- The outer Cholesky factor `choleskyOuterLower hM` is invertible. -/
theorem isUnit_choleskyOuterLower [LinearOrder n] {M : Matrix n n ℝ} (hM : M.PosDef) :
    IsUnit (choleskyOuterLower hM) := by
  rw [Matrix.isUnit_iff_isUnit_det, choleskyOuterLower_def, Matrix.det_transpose]
  exact (Matrix.isUnit_iff_isUnit_det _).mp hM.isUnit_choleskyUpper

/-- Outer Cholesky reconstruction `L * Lᵀ = M`. -/
@[simp, grind =]
theorem choleskyOuterLower_mul_transpose_self [LinearOrder n] {M : Matrix n n ℝ}
    (hM : M.PosDef) : choleskyOuterLower hM * (choleskyOuterLower hM)ᵀ = M := by
  rw [choleskyOuterLower_def, Matrix.transpose_transpose, hM.transpose_choleskyUpper_mul_self]

/-- Inverse outer Cholesky reconstruction `(L⁻¹)ᵀ * L⁻¹ = M⁻¹`. -/
theorem transpose_choleskyOuterLower_inv_mul_inv [LinearOrder n] {M : Matrix n n ℝ}
    (hM : M.PosDef) :
    ((choleskyOuterLower hM)⁻¹)ᵀ * (choleskyOuterLower hM)⁻¹ = M⁻¹ := by
  rw [Matrix.transpose_nonsing_inv, ← Matrix.mul_inv_rev, choleskyOuterLower_mul_transpose_self]

/-- Weighted norm equality `‖v‖_M = ‖Lᵀ v‖_2` via the outer Cholesky factor `L`. -/
theorem qNorm_eq_euclidean_transpose_choleskyOuterLower [LinearOrder n] {M : Matrix n n ℝ}
    (hM : M.PosDef) (v : n → ℝ) :
    Matrix.qNorm M v = Matrix.qNorm 1 ((choleskyOuterLower hM)ᵀ *ᵥ v) := by
  set L : Matrix n n ℝ := choleskyOuterLower hM
  have hLLT : L * Lᵀ = M := choleskyOuterLower_mul_transpose_self hM
  rw [Matrix.qNorm_def, Matrix.qNorm_def, Matrix.qNormSq_one, Matrix.qNormSq_def,
    Matrix.qInner_def, ← hLLT, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose]

/-- Dual weighted norm equality `‖r‖_{M⁻¹} = ‖L⁻¹ r‖_2` via the outer Cholesky factor `L`. -/
theorem qNorm_inv_eq_euclidean_inv_choleskyOuterLower [LinearOrder n] {M : Matrix n n ℝ}
    (hM : M.PosDef) (r : n → ℝ) :
    Matrix.qNorm M⁻¹ r = Matrix.qNorm 1 ((choleskyOuterLower hM)⁻¹ *ᵥ r) := by
  set L : Matrix n n ℝ := choleskyOuterLower hM
  have hL : (L⁻¹)ᵀ * L⁻¹ = M⁻¹ := transpose_choleskyOuterLower_inv_mul_inv hM
  rw [Matrix.qNorm_def, Matrix.qNorm_def, Matrix.qNormSq_one, Matrix.qNormSq_def,
    Matrix.qInner_def, ← hL, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose, Matrix.transpose_transpose]

/-- Dual norm identity `‖M v‖_{M⁻¹} = ‖v‖_M` for a positive-definite real matrix `M`. -/
theorem qNorm_inv_mulVec_eq [DecidableEq n] {M : Matrix n n ℝ} (hM : M.PosDef) (v : n → ℝ) :
    Matrix.qNorm M⁻¹ (M *ᵥ v) = Matrix.qNorm M v :=
  Matrix.qNorm_inv_mulVec hM v

end CholeskyOuter

/-! ### 2. Fractional-Power and Cholesky Spectral Norm Bridges -/

section SpectralBridges

variable {m n r : Type*}

/-- For positive-definite real `M`, the spectral fractional power `M^{-1}` coincides with `M⁻¹`. -/
theorem posSemidefRpow_neg_one_eq_inv [Fintype n] [DecidableEq n] {M : Matrix n n ℝ}
    (hM : M.PosDef) : Matrix.posSemidefRpow (-1) M = M⁻¹ := by
  have hmul : Matrix.posSemidefRpow (-1) M * M = 1 := by
    calc Matrix.posSemidefRpow (-1) M * M
        = Matrix.posSemidefRpow (-1) M * Matrix.posSemidefRpow 1 M := by
            rw [Matrix.posSemidefRpow_one hM.isHermitian]
      _ = Matrix.posSemidefRpow ((-1 : ℝ) + 1) M :=
            Matrix.posSemidefRpow_mul_posSemidefRpow hM.posSemidef (-1) 1
      _ = 1 := by
            rw [neg_add_cancel, Matrix.posSemidefRpow_zero_of_posDef hM]
  exact (Matrix.inv_eq_left_inv hmul).symm

/-- For positive-definite real `M`, `(M^{-1/2}) ^ 2 = M⁻¹`. -/
theorem posSemidefRpow_neg_half_sq_eq_inv [Fintype n] [DecidableEq n] {M : Matrix n n ℝ}
    (hM : M.PosDef) : Matrix.posSemidefRpow (-1 / 2) M ^ 2 = M⁻¹ := by
  rw [sq, Matrix.posSemidefRpow_mul_posSemidefRpow hM.posSemidef (-1 / 2) (-1 / 2),
    show (-1 / 2 : ℝ) + (-1 / 2 : ℝ) = -1 by norm_num, posSemidefRpow_neg_one_eq_inv hM]

/-- For positive-semidefinite real `M`, `(M^{1/2}) ^ 2 = M`. -/
theorem posSemidefRpow_half_sq_eq [Fintype n] [DecidableEq n] {M : Matrix n n ℝ}
    (hM : M.PosSemidef) : Matrix.posSemidefRpow (1 / 2) M ^ 2 = M := by
  rw [sq, Matrix.posSemidefRpow_mul_posSemidefRpow hM (1 / 2) (1 / 2),
    show (1 / 2 : ℝ) + (1 / 2 : ℝ) = 1 by norm_num, Matrix.posSemidefRpow_one hM.isHermitian]

/-- Squared Euclidean operator norm of `M^{-1/2}` equals `‖M⁻¹‖`. -/
theorem l2_opNorm_posSemidefRpow_neg_half_sq [Fintype n] [DecidableEq n] {M : Matrix n n ℝ}
    (hM : M.PosDef) : ‖Matrix.posSemidefRpow (-1 / 2) M‖ ^ 2 = ‖M⁻¹‖ := by
  have hgram : M⁻¹ =
      (Matrix.posSemidefRpow (-1 / 2) M)ᵀ * Matrix.posSemidefRpow (-1 / 2) M := by
    rw [(Matrix.isSymm_posSemidefRpow (-1 / 2) M).eq, ← sq,
      posSemidefRpow_neg_half_sq_eq_inv hM]
  exact Matrix.l2_opNorm_sq_eq_of_eq_transpose_mul_self hgram

/-- Squared Euclidean operator norm of `M^{1/2}` equals `‖M‖`. -/
theorem l2_opNorm_posSemidefRpow_half_sq [Fintype n] [DecidableEq n] {M : Matrix n n ℝ}
    (hM : M.PosSemidef) : ‖Matrix.posSemidefRpow (1 / 2) M‖ ^ 2 = ‖M‖ := by
  have hgram : M = (Matrix.posSemidefRpow (1 / 2) M)ᵀ * Matrix.posSemidefRpow (1 / 2) M := by
    rw [(Matrix.isSymm_posSemidefRpow (1 / 2) M).eq, ← sq, posSemidefRpow_half_sq_eq hM]
  exact Matrix.l2_opNorm_sq_eq_of_eq_transpose_mul_self hgram

/-- The Euclidean operator norm of the inverse outer Cholesky factor `L⁻¹` equals `‖M^{-1/2}‖`. -/
theorem l2_opNorm_choleskyOuterLower_inv_eq [Fintype n] [LinearOrder n] {M : Matrix n n ℝ}
    (hM : M.PosDef) : ‖(choleskyOuterLower hM)⁻¹‖ = ‖Matrix.posSemidefRpow (-1 / 2) M‖ := by
  have h1 : ‖(choleskyOuterLower hM)⁻¹‖ ^ 2 = ‖M⁻¹‖ :=
    Matrix.l2_opNorm_sq_eq_of_eq_transpose_mul_self
      (transpose_choleskyOuterLower_inv_mul_inv hM).symm
  have hsq : ‖(choleskyOuterLower hM)⁻¹‖ ^ 2 = ‖Matrix.posSemidefRpow (-1 / 2) M‖ ^ 2 :=
    h1.trans (l2_opNorm_posSemidefRpow_neg_half_sq hM).symm
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- The Euclidean operator norm of `(L⁻¹)ᵀ` equals `‖M^{-1/2}‖`. -/
theorem l2_opNorm_choleskyOuterLower_inv_transpose_eq [Fintype n] [LinearOrder n]
    {M : Matrix n n ℝ} (hM : M.PosDef) :
    ‖((choleskyOuterLower hM)⁻¹)ᵀ‖ = ‖Matrix.posSemidefRpow (-1 / 2) M‖ := by
  rw [Matrix.l2_opNorm_transpose, l2_opNorm_choleskyOuterLower_inv_eq hM]

/-- The unweighted `qNorm 1 v` coincides with the `EuclideanSpace` norm `‖WithLp.toLp 2 v‖`. -/
theorem qNorm_one_eq_norm_toLp [Fintype n] [DecidableEq n] (v : n → ℝ) :
    Matrix.qNorm (1 : Matrix n n ℝ) v = ‖WithLp.toLp 2 v‖ := by
  rw [Matrix.qNorm_eq_weightedNorm, Matrix.weightedNorm_one]

/-- Rectangular Euclidean operator-norm action bound `‖A v‖_2 ≤ ‖A‖ ‖v‖_2`. -/
theorem qNorm_one_mulVec_le_l2OpNorm [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (v : n → ℝ) :
    Matrix.qNorm (1 : Matrix m m ℝ) (A *ᵥ v) ≤ ‖A‖ * Matrix.qNorm (1 : Matrix n n ℝ) v := by
  rw [qNorm_one_eq_norm_toLp, qNorm_one_eq_norm_toLp]
  exact A.l2_opNorm_mulVec (WithLp.toLp 2 v)

/-- On square real matrices, `Matrix.qOpNorm 1 A` equals the `ℓ₂` operator norm `‖A‖`. -/
theorem qOpNorm_one_eq_l2_opNorm [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) :
    Matrix.qOpNorm (1 : Matrix n n ℝ) A = ‖A‖ := by
  refine le_antisymm
    (Matrix.qOpNorm_le_of_forall_le (norm_nonneg A) fun x ↦ qNorm_one_mulVec_le_l2OpNorm A x) ?_
  refine Matrix.l2_opNorm_le_of_forall_norm_toEuclideanLin_le (Matrix.qOpNorm_nonneg 1 A) fun x ↦ ?_
  have hact : A.toEuclideanLin x = WithLp.toLp 2 (A *ᵥ x.ofLp) := rfl
  rw [hact, ← qNorm_one_eq_norm_toLp, ← qNorm_one_eq_norm_toLp x.ofLp]
  exact Matrix.qNorm_mulVec_le_qOpNorm (Matrix.PosDef.one (n := n) (R := ℝ)) A x.ofLp

/-- Dual-norm bound `‖r‖_{M⁻¹} ≤ ‖M^{-1/2}‖ ‖r‖_2`. -/
theorem qNorm_inv_le_rpow_neg_half_mul_euclidean [Fintype n] [DecidableEq n] {M : Matrix n n ℝ}
    (hM : M.PosDef) (r : n → ℝ) :
    Matrix.qNorm M⁻¹ r ≤ ‖Matrix.posSemidefRpow (-1 / 2) M‖ * Matrix.qNorm 1 r := by
  have hnorm : Matrix.qNorm M⁻¹ r =
      Matrix.qNorm (1 : Matrix n n ℝ) (Matrix.posSemidefRpow (-1 / 2) M *ᵥ r) := by
    rw [Matrix.qNorm_def, Matrix.qNorm_def, Matrix.qNormSq_one, Matrix.qNormSq_def,
      Matrix.qInner_def, ← posSemidefRpow_neg_half_sq_eq_inv hM, sq, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      (Matrix.isSymm_posSemidefRpow (-1 / 2) M).eq]
  rw [hnorm]
  exact qNorm_one_mulVec_le_l2OpNorm (Matrix.posSemidefRpow (-1 / 2) M) r

/-- Cholesky-inverse action bound `‖L⁻¹ r‖_2 ≤ ‖M^{-1/2}‖ ‖r‖_2`. -/
theorem qNorm_one_inv_choleskyOuterLower_le [Fintype n] [LinearOrder n] {M : Matrix n n ℝ}
    (hM : M.PosDef) (r : n → ℝ) :
    Matrix.qNorm 1 ((choleskyOuterLower hM)⁻¹ *ᵥ r) ≤
      ‖Matrix.posSemidefRpow (-1 / 2) M‖ * Matrix.qNorm 1 r := by
  rw [← qNorm_inv_eq_euclidean_inv_choleskyOuterLower hM r]
  exact qNorm_inv_le_rpow_neg_half_mul_euclidean hM r

/-- Mass-to-Euclidean norm domination `‖v‖_2 ≤ ‖M^{-1/2}‖ ‖v‖_M`. -/
theorem qNorm_one_le_rpow_neg_half_mul_qNorm [Fintype n] [DecidableEq n] {M : Matrix n n ℝ}
    (hM : M.PosDef) (v : n → ℝ) :
    Matrix.qNorm 1 v ≤ ‖Matrix.posSemidefRpow (-1 / 2) M‖ * Matrix.qNorm M v := by
  have hprod : Matrix.posSemidefRpow (-1 / 2) M * Matrix.posSemidefRpow (1 / 2) M = 1 := by
    rw [Matrix.posSemidefRpow_mul_posSemidefRpow hM.posSemidef (-1 / 2) (1 / 2),
      show (-1 / 2 : ℝ) + 1 / 2 = 0 by norm_num, Matrix.posSemidefRpow_zero_of_posDef hM]
  have hv : v = Matrix.posSemidefRpow (-1 / 2) M *ᵥ (Matrix.posSemidefRpow (1 / 2) M *ᵥ v) := by
    rw [Matrix.mulVec_mulVec, hprod, Matrix.one_mulVec]
  have hdot : v ⬝ᵥ (M *ᵥ v) =
      (Matrix.posSemidefRpow (1 / 2) M *ᵥ v) ⬝ᵥ (Matrix.posSemidefRpow (1 / 2) M *ᵥ v) := by
    conv_lhs => rw [← posSemidefRpow_half_sq_eq hM.posSemidef, sq, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      (Matrix.isSymm_posSemidefRpow (1 / 2) M).eq]
  have hhalf : Matrix.qNorm 1 (Matrix.posSemidefRpow (1 / 2) M *ᵥ v) = Matrix.qNorm M v := by
    rw [Matrix.qNorm_def, Matrix.qNorm_def, Matrix.qNormSq_one, Matrix.qNormSq_def,
      Matrix.qInner_def, hdot]
  conv_lhs => rw [hv]
  exact (qNorm_one_mulVec_le_l2OpNorm (Matrix.posSemidefRpow (-1 / 2) M) _).trans_eq
    (by rw [hhalf])

/-- Euclidean norm of the all-ones vector in `Fin n → ℝ`. -/
theorem qNorm_one_allOnesVec (n : ℕ) :
    Matrix.qNorm (1 : Matrix (Fin n) (Fin n) ℝ) (fun _ ↦ 1) = Real.sqrt n := by
  simp [Matrix.qNorm_def, Matrix.qNormSq_one, dotProduct]

/-- A matrix `Φ` with Euclidean-orthonormal columns is isometric from `qNorm 1` to `qNorm 1`. -/
theorem qNorm_one_mulVec_eq [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r]
    {Φ : Matrix n r ℝ} (hΦ : Matrix.IsQOrthonormal (1 : Matrix n n ℝ) Φ) (a : r → ℝ) :
    Matrix.qNorm (1 : Matrix n n ℝ) (Φ *ᵥ a) = Matrix.qNorm (1 : Matrix r r ℝ) a := by
  rw [hΦ.qNorm_mulVec, Matrix.qNorm_def, Matrix.qNormSq_one]

/-- A matrix `Φ` with Euclidean-orthonormal columns satisfies `‖Φ‖ ≤ 1`. -/
theorem l2_opNorm_le_one_of_isQOrthonormal [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r]
    {Φ : Matrix n r ℝ} (hΦ : Matrix.IsQOrthonormal (1 : Matrix n n ℝ) Φ) : ‖Φ‖ ≤ 1 := by
  refine Matrix.l2_opNorm_le_of_forall_norm_toEuclideanLin_le zero_le_one fun x ↦ ?_
  have hact : Φ.toEuclideanLin x = WithLp.toLp 2 (Φ *ᵥ x.ofLp) := rfl
  rw [hact, ← qNorm_one_eq_norm_toLp, qNorm_one_mulVec_eq hΦ, qNorm_one_eq_norm_toLp, one_mul]

/-- The transpose of a matrix `Φ` with Euclidean-orthonormal columns satisfies `‖Φᵀ‖ ≤ 1`. -/
theorem l2_opNorm_transpose_le_one_of_isQOrthonormal [Fintype n] [DecidableEq n]
    [Fintype r] [DecidableEq r] {Φ : Matrix n r ℝ}
    (hΦ : Matrix.IsQOrthonormal (1 : Matrix n n ℝ) Φ) : ‖Φᵀ‖ ≤ 1 := by
  rw [Matrix.l2_opNorm_transpose]
  exact l2_opNorm_le_one_of_isQOrthonormal hΦ

/-- Transpose projection contraction `‖Φᵀ v‖_2 ≤ ‖v‖_2` for `IsQOrthonormal 1 Φ`. -/
theorem qNorm_one_transpose_mulVec_le [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r]
    {Φ : Matrix n r ℝ} (hΦ : Matrix.IsQOrthonormal (1 : Matrix n n ℝ) Φ) (v : n → ℝ) :
    Matrix.qNorm (1 : Matrix r r ℝ) (Φᵀ *ᵥ v) ≤ Matrix.qNorm (1 : Matrix n n ℝ) v :=
  (qNorm_one_mulVec_le_l2OpNorm Φᵀ v).trans
    (mul_le_of_le_one_left (Matrix.qNorm_nonneg 1 v)
      (l2_opNorm_transpose_le_one_of_isQOrthonormal hΦ))

/-- Euclidean orthogonal projector bound `‖Φ * Φᵀ‖ ≤ 1` for `IsQOrthonormal 1 Φ`. -/
theorem l2_opNorm_qOrthProj_one_le_one [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r]
    {Φ : Matrix n r ℝ} (hΦ : Matrix.IsQOrthonormal (1 : Matrix n n ℝ) Φ) :
    ‖Φ * Φᵀ‖ ≤ 1 :=
  calc ‖Φ * Φᵀ‖ ≤ ‖Φ‖ * ‖Φᵀ‖ := Matrix.l2_opNorm_mul Φ Φᵀ
    _ ≤ 1 * 1 :=
        mul_le_mul (l2_opNorm_le_one_of_isQOrthonormal hΦ)
          (l2_opNorm_transpose_le_one_of_isQOrthonormal hΦ) (norm_nonneg Φᵀ) zero_le_one
    _ = 1 := one_mul 1

end SpectralBridges

/-! ### 3. Weighted Product Norm on `(nV → ℝ) × (nE → ℝ) × (nV → ℝ)` -/

section ProductNorm

variable {nV nE : Type*} [Fintype nV] [DecidableEq nV] [Fintype nE]

/-- Weighted product bilinear inner pairing
`⟪v₁, v₂⟫_{M_V} + ⟪e₁, e₂⟫_{M_E} + ⟪x₁, x₂⟫_2` on `(nV → ℝ) × (nE → ℝ) × (nV → ℝ)`. -/
def fullInner (M_V : Matrix nV nV ℝ) (M_E : Matrix nE nE ℝ)
    (w₁ w₂ : (nV → ℝ) × (nE → ℝ) × (nV → ℝ)) : ℝ :=
  Matrix.qInner M_V w₁.1 w₂.1 + Matrix.qInner M_E w₁.2.1 w₂.2.1 +
    Matrix.qInner (1 : Matrix nV nV ℝ) w₁.2.2 w₂.2.2

/-- Unfolded definition of `fullInner`. -/
theorem fullInner_def (M_V : Matrix nV nV ℝ) (M_E : Matrix nE nE ℝ)
    (w₁ w₂ : (nV → ℝ) × (nE → ℝ) × (nV → ℝ)) :
    fullInner M_V M_E w₁ w₂ =
      Matrix.qInner M_V w₁.1 w₂.1 + Matrix.qInner M_E w₁.2.1 w₂.2.1 +
        Matrix.qInner (1 : Matrix nV nV ℝ) w₁.2.2 w₂.2.2 := by rfl

@[simp, grind =]
theorem fullInner_zero_left (M_V : Matrix nV nV ℝ) (M_E : Matrix nE nE ℝ)
    (w : (nV → ℝ) × (nE → ℝ) × (nV → ℝ)) : fullInner M_V M_E 0 w = 0 := by
  simp [fullInner_def]

@[simp, grind =]
theorem fullInner_zero_right (M_V : Matrix nV nV ℝ) (M_E : Matrix nE nE ℝ)
    (w : (nV → ℝ) × (nE → ℝ) × (nV → ℝ)) : fullInner M_V M_E w 0 = 0 := by
  simp [fullInner_def]

/-- Left additivity of `fullInner`. -/
theorem fullInner_add_left (M_V : Matrix nV nV ℝ) (M_E : Matrix nE nE ℝ)
    (w₁ w₂ w₃ : (nV → ℝ) × (nE → ℝ) × (nV → ℝ)) :
    fullInner M_V M_E (w₁ + w₂) w₃ = fullInner M_V M_E w₁ w₃ + fullInner M_V M_E w₂ w₃ := by
  simp only [fullInner_def, Prod.fst_add, Prod.snd_add, Matrix.qInner_add_left]
  ring

/-- Right additivity of `fullInner`. -/
theorem fullInner_add_right (M_V : Matrix nV nV ℝ) (M_E : Matrix nE nE ℝ)
    (w₁ w₂ w₃ : (nV → ℝ) × (nE → ℝ) × (nV → ℝ)) :
    fullInner M_V M_E w₁ (w₂ + w₃) = fullInner M_V M_E w₁ w₂ + fullInner M_V M_E w₁ w₃ := by
  simp only [fullInner_def, Prod.fst_add, Prod.snd_add, Matrix.qInner_add_right]
  ring

/-- Left subtractivity of `fullInner`. -/
theorem fullInner_sub_left (M_V : Matrix nV nV ℝ) (M_E : Matrix nE nE ℝ)
    (w₁ w₂ w₃ : (nV → ℝ) × (nE → ℝ) × (nV → ℝ)) :
    fullInner M_V M_E (w₁ - w₂) w₃ = fullInner M_V M_E w₁ w₃ - fullInner M_V M_E w₂ w₃ := by
  simp only [fullInner_def, Prod.fst_sub, Prod.snd_sub, Matrix.qInner_sub_left]
  ring

/-- Right subtractivity of `fullInner`. -/
theorem fullInner_sub_right (M_V : Matrix nV nV ℝ) (M_E : Matrix nE nE ℝ)
    (w₁ w₂ w₃ : (nV → ℝ) × (nE → ℝ) × (nV → ℝ)) :
    fullInner M_V M_E w₁ (w₂ - w₃) = fullInner M_V M_E w₁ w₂ - fullInner M_V M_E w₁ w₃ := by
  simp only [fullInner_def, Prod.fst_sub, Prod.snd_sub, Matrix.qInner_sub_right]
  ring

/-- Left homogeneity of `fullInner`. -/
theorem fullInner_smul_left (M_V : Matrix nV nV ℝ) (M_E : Matrix nE nE ℝ) (c : ℝ)
    (w₁ w₂ : (nV → ℝ) × (nE → ℝ) × (nV → ℝ)) :
    fullInner M_V M_E (c • w₁) w₂ = c * fullInner M_V M_E w₁ w₂ := by
  simp only [fullInner_def, Prod.smul_fst, Prod.smul_snd, Matrix.qInner_smul_left]
  ring

/-- Right homogeneity of `fullInner`. -/
theorem fullInner_smul_right (M_V : Matrix nV nV ℝ) (M_E : Matrix nE nE ℝ) (c : ℝ)
    (w₁ w₂ : (nV → ℝ) × (nE → ℝ) × (nV → ℝ)) :
    fullInner M_V M_E w₁ (c • w₂) = c * fullInner M_V M_E w₁ w₂ := by
  simp only [fullInner_def, Prod.smul_fst, Prod.smul_snd, Matrix.qInner_smul_right]
  ring

@[simp, grind =]
theorem fullInner_neg_left (M_V : Matrix nV nV ℝ) (M_E : Matrix nE nE ℝ)
    (w₁ w₂ : (nV → ℝ) × (nE → ℝ) × (nV → ℝ)) :
    fullInner M_V M_E (-w₁) w₂ = -fullInner M_V M_E w₁ w₂ := by
  simp only [fullInner_def, Prod.fst_neg, Prod.snd_neg, Matrix.qInner_neg_left]
  ring

@[simp, grind =]
theorem fullInner_neg_right (M_V : Matrix nV nV ℝ) (M_E : Matrix nE nE ℝ)
    (w₁ w₂ : (nV → ℝ) × (nE → ℝ) × (nV → ℝ)) :
    fullInner M_V M_E w₁ (-w₂) = -fullInner M_V M_E w₁ w₂ := by
  simp only [fullInner_def, Prod.fst_neg, Prod.snd_neg, Matrix.qInner_neg_right]
  ring

/-- Symmetry of `fullInner` when `M_V` and `M_E` are symmetric. -/
theorem fullInner_symm {M_V : Matrix nV nV ℝ} {M_E : Matrix nE nE ℝ}
    (hV : M_V.IsSymm) (hE : M_E.IsSymm) (w₁ w₂ : (nV → ℝ) × (nE → ℝ) × (nV → ℝ)) :
    fullInner M_V M_E w₁ w₂ = fullInner M_V M_E w₂ w₁ := by
  rw [fullInner_def, fullInner_def, Matrix.qInner_symm hV, Matrix.qInner_symm hE,
    Matrix.qInner_symm Matrix.isSymm_one]

/-- Squared weighted product norm `‖v‖_{M_V}^2 + ‖e‖_{M_E}^2 + ‖x‖_2^2`. -/
def fullNormSq (M_V : Matrix nV nV ℝ) (M_E : Matrix nE nE ℝ)
    (w : (nV → ℝ) × (nE → ℝ) × (nV → ℝ)) : ℝ :=
  fullInner M_V M_E w w

/-- Unfolded definition of `fullNormSq`. -/
theorem fullNormSq_def (M_V : Matrix nV nV ℝ) (M_E : Matrix nE nE ℝ)
    (w : (nV → ℝ) × (nE → ℝ) × (nV → ℝ)) :
    fullNormSq M_V M_E w = fullInner M_V M_E w w := by rfl

/-- Sum-of-squares expansion of `fullNormSq`. -/
theorem fullNormSq_eq_sum (M_V : Matrix nV nV ℝ) (M_E : Matrix nE nE ℝ)
    (w : (nV → ℝ) × (nE → ℝ) × (nV → ℝ)) :
    fullNormSq M_V M_E w =
      Matrix.qNormSq M_V w.1 + Matrix.qNormSq M_E w.2.1 +
        Matrix.qNormSq (1 : Matrix nV nV ℝ) w.2.2 := by
  rw [fullNormSq_def, fullInner_def, ← Matrix.qNormSq_def, ← Matrix.qNormSq_def,
    ← Matrix.qNormSq_def]

@[simp, grind =]
theorem fullNormSq_zero (M_V : Matrix nV nV ℝ) (M_E : Matrix nE nE ℝ) :
    fullNormSq M_V M_E 0 = 0 := by
  rw [fullNormSq_def, fullInner_zero_left]

@[simp, grind =]
theorem fullNormSq_neg (M_V : Matrix nV nV ℝ) (M_E : Matrix nE nE ℝ)
    (w : (nV → ℝ) × (nE → ℝ) × (nV → ℝ)) :
    fullNormSq M_V M_E (-w) = fullNormSq M_V M_E w := by
  rw [fullNormSq_def, fullInner_neg_left, fullInner_neg_right, neg_neg, fullNormSq_def]

@[simp, grind =]
theorem fullNormSq_smul (M_V : Matrix nV nV ℝ) (M_E : Matrix nE nE ℝ) (c : ℝ)
    (w : (nV → ℝ) × (nE → ℝ) × (nV → ℝ)) :
    fullNormSq M_V M_E (c • w) = c ^ 2 * fullNormSq M_V M_E w := by
  rw [fullNormSq_def, fullInner_smul_left, fullInner_smul_right, fullNormSq_def]
  ring

/-- Quadratic expansion of `fullNormSq M_V M_E (w₁ + w₂)` for symmetric `M_V, M_E`. -/
theorem fullNormSq_add {M_V : Matrix nV nV ℝ} {M_E : Matrix nE nE ℝ}
    (hV : M_V.IsSymm) (hE : M_E.IsSymm) (w₁ w₂ : (nV → ℝ) × (nE → ℝ) × (nV → ℝ)) :
    fullNormSq M_V M_E (w₁ + w₂) =
      fullNormSq M_V M_E w₁ + 2 * fullInner M_V M_E w₁ w₂ + fullNormSq M_V M_E w₂ := by
  rw [fullNormSq_def, fullInner_add_left, fullInner_add_right, fullInner_add_right,
    fullInner_symm hV hE w₂ w₁, ← fullNormSq_def, ← fullNormSq_def]
  ring

/-- Quadratic expansion of `fullNormSq M_V M_E (w₁ - w₂)` for symmetric `M_V, M_E`. -/
theorem fullNormSq_sub {M_V : Matrix nV nV ℝ} {M_E : Matrix nE nE ℝ}
    (hV : M_V.IsSymm) (hE : M_E.IsSymm) (w₁ w₂ : (nV → ℝ) × (nE → ℝ) × (nV → ℝ)) :
    fullNormSq M_V M_E (w₁ - w₂) =
      fullNormSq M_V M_E w₁ - 2 * fullInner M_V M_E w₁ w₂ + fullNormSq M_V M_E w₂ := by
  rw [fullNormSq_def, fullInner_sub_left, fullInner_sub_right, fullInner_sub_right,
    fullInner_symm hV hE w₂ w₁, ← fullNormSq_def, ← fullNormSq_def]
  ring

/-- Nonnegativity of `fullNormSq` for positive-semidefinite `M_V, M_E`. -/
theorem fullNormSq_nonneg {M_V : Matrix nV nV ℝ} {M_E : Matrix nE nE ℝ}
    (hV : M_V.PosSemidef) (hE : M_E.PosSemidef) (w : (nV → ℝ) × (nE → ℝ) × (nV → ℝ)) :
    0 ≤ fullNormSq M_V M_E w := by
  rw [fullNormSq_eq_sum]
  exact add_nonneg (add_nonneg (Matrix.qNormSq_nonneg hV w.1) (Matrix.qNormSq_nonneg hE w.2.1))
    (Matrix.qNormSq_nonneg (Matrix.PosDef.one (n := nV) (R := ℝ)).posSemidef w.2.2)

/-- Weighted product norm `√(‖v‖_{M_V}^2 + ‖e‖_{M_E}^2 + ‖x‖_2^2)`. -/
noncomputable def fullNorm (M_V : Matrix nV nV ℝ) (M_E : Matrix nE nE ℝ)
    (w : (nV → ℝ) × (nE → ℝ) × (nV → ℝ)) : ℝ :=
  Real.sqrt (fullNormSq M_V M_E w)

/-- Unfolded definition of `fullNorm`. -/
theorem fullNorm_def (M_V : Matrix nV nV ℝ) (M_E : Matrix nE nE ℝ)
    (w : (nV → ℝ) × (nE → ℝ) × (nV → ℝ)) :
    fullNorm M_V M_E w = Real.sqrt (fullNormSq M_V M_E w) := by rfl

/-- Nonnegativity of `fullNorm`. -/
theorem fullNorm_nonneg (M_V : Matrix nV nV ℝ) (M_E : Matrix nE nE ℝ)
    (w : (nV → ℝ) × (nE → ℝ) × (nV → ℝ)) : 0 ≤ fullNorm M_V M_E w :=
  Real.sqrt_nonneg _

/-- Zero-vector normalization `fullNorm M_V M_E 0 = 0`. -/
@[simp, grind =]
theorem fullNorm_zero (M_V : Matrix nV nV ℝ) (M_E : Matrix nE nE ℝ) :
    fullNorm M_V M_E 0 = 0 := by
  rw [fullNorm_def, fullNormSq_zero, Real.sqrt_zero]

/-- Negation invariance `fullNorm M_V M_E (-w) = fullNorm M_V M_E w`. -/
@[simp, grind =]
theorem fullNorm_neg (M_V : Matrix nV nV ℝ) (M_E : Matrix nE nE ℝ)
    (w : (nV → ℝ) × (nE → ℝ) × (nV → ℝ)) :
    fullNorm M_V M_E (-w) = fullNorm M_V M_E w := by
  rw [fullNorm_def, fullNormSq_neg, fullNorm_def]

/-- Positive homogeneity `fullNorm M_V M_E (c • w) = |c| * fullNorm M_V M_E w`. -/
@[simp, grind =]
theorem fullNorm_smul (M_V : Matrix nV nV ℝ) (M_E : Matrix nE nE ℝ) (c : ℝ)
    (w : (nV → ℝ) × (nE → ℝ) × (nV → ℝ)) :
    fullNorm M_V M_E (c • w) = |c| * fullNorm M_V M_E w := by
  rw [fullNorm_def, fullNormSq_smul, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs, fullNorm_def]

/-- Squared product norm identity `(fullNorm M_V M_E w) ^ 2 = fullNormSq M_V M_E w`. -/
theorem fullNorm_sq {M_V : Matrix nV nV ℝ} {M_E : Matrix nE nE ℝ}
    (hV : M_V.PosSemidef) (hE : M_E.PosSemidef) (w : (nV → ℝ) × (nE → ℝ) × (nV → ℝ)) :
    fullNorm M_V M_E w ^ 2 = fullNormSq M_V M_E w :=
  Real.sq_sqrt (fullNormSq_nonneg hV hE w)

/-- Definiteness `fullNorm M_V M_E w = 0 ↔ w = 0` for positive-definite `M_V, M_E`. -/
theorem fullNorm_eq_zero_iff {M_V : Matrix nV nV ℝ} {M_E : Matrix nE nE ℝ}
    (hV : M_V.PosDef) (hE : M_E.PosDef) {w : (nV → ℝ) × (nE → ℝ) × (nV → ℝ)} :
    fullNorm M_V M_E w = 0 ↔ w = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ fullNorm_zero M_V M_E⟩
  have hsq : fullNormSq M_V M_E w = 0 := by
    rw [← fullNorm_sq hV.posSemidef hE.posSemidef, h, zero_pow two_ne_zero]
  rw [fullNormSq_eq_sum] at hsq
  have h1 : Matrix.qNormSq M_V w.1 = 0 := by
    linarith [Matrix.qNormSq_nonneg hV.posSemidef w.1, Matrix.qNormSq_nonneg hE.posSemidef w.2.1,
      Matrix.qNormSq_nonneg (Matrix.PosDef.one (n := nV) (R := ℝ)).posSemidef w.2.2]
  have h2 : Matrix.qNormSq M_E w.2.1 = 0 := by
    linarith [Matrix.qNormSq_nonneg hV.posSemidef w.1, Matrix.qNormSq_nonneg hE.posSemidef w.2.1,
      Matrix.qNormSq_nonneg (Matrix.PosDef.one (n := nV) (R := ℝ)).posSemidef w.2.2]
  have h3 : Matrix.qNormSq (1 : Matrix nV nV ℝ) w.2.2 = 0 := by
    linarith [Matrix.qNormSq_nonneg hV.posSemidef w.1, Matrix.qNormSq_nonneg hE.posSemidef w.2.1,
      Matrix.qNormSq_nonneg (Matrix.PosDef.one (n := nV) (R := ℝ)).posSemidef w.2.2]
  rw [Matrix.qNormSq_eq_zero_iff hV] at h1
  rw [Matrix.qNormSq_eq_zero_iff hE] at h2
  rw [Matrix.qNormSq_eq_zero_iff (Matrix.PosDef.one (n := nV) (R := ℝ))] at h3
  ext <;> simp [h1, h2, h3]

/-- Cauchy–Schwarz inequality for `fullInner` and `fullNorm`. -/
theorem abs_fullInner_le {M_V : Matrix nV nV ℝ} {M_E : Matrix nE nE ℝ}
    (hV : M_V.PosSemidef) (hE : M_E.PosSemidef) (w₁ w₂ : (nV → ℝ) × (nE → ℝ) × (nV → ℝ)) :
    |fullInner M_V M_E w₁ w₂| ≤ fullNorm M_V M_E w₁ * fullNorm M_V M_E w₂ := by
  have h1 := Matrix.PosDef.one (n := nV) (R := ℝ)
  have hcs1 := Matrix.abs_qInner_le_qNorm_mul_qNorm hV w₁.1 w₂.1
  have hcs2 := Matrix.abs_qInner_le_qNorm_mul_qNorm hE w₁.2.1 w₂.2.1
  have hcs3 := Matrix.abs_qInner_le_qNorm_mul_qNorm h1.posSemidef w₁.2.2 w₂.2.2
  have htri : |fullInner M_V M_E w₁ w₂| ≤
      Matrix.qNorm M_V w₁.1 * Matrix.qNorm M_V w₂.1 +
        Matrix.qNorm M_E w₁.2.1 * Matrix.qNorm M_E w₂.2.1 +
        Matrix.qNorm 1 w₁.2.2 * Matrix.qNorm 1 w₂.2.2 := by
    rw [fullInner_def]
    exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hcs1 hcs2)) hcs3)
  have h3sq : (Matrix.qNorm M_V w₁.1 * Matrix.qNorm M_V w₂.1 +
      Matrix.qNorm M_E w₁.2.1 * Matrix.qNorm M_E w₂.2.1 +
      Matrix.qNorm 1 w₁.2.2 * Matrix.qNorm 1 w₂.2.2) ^ 2 ≤
      fullNormSq M_V M_E w₁ * fullNormSq M_V M_E w₂ := by
    rw [fullNormSq_eq_sum, fullNormSq_eq_sum, ← Matrix.qNorm_sq hV, ← Matrix.qNorm_sq hE,
      ← Matrix.qNorm_sq h1.posSemidef, ← Matrix.qNorm_sq hV, ← Matrix.qNorm_sq hE,
      ← Matrix.qNorm_sq h1.posSemidef]
    nlinarith [
      sq_nonneg (Matrix.qNorm M_V w₁.1 * Matrix.qNorm M_E w₂.2.1 -
        Matrix.qNorm M_E w₁.2.1 * Matrix.qNorm M_V w₂.1),
      sq_nonneg (Matrix.qNorm M_V w₁.1 * Matrix.qNorm 1 w₂.2.2 -
        Matrix.qNorm 1 w₁.2.2 * Matrix.qNorm M_V w₂.1),
      sq_nonneg (Matrix.qNorm M_E w₁.2.1 * Matrix.qNorm 1 w₂.2.2 -
        Matrix.qNorm 1 w₁.2.2 * Matrix.qNorm M_E w₂.2.1)]
  have hsum_nn : 0 ≤ Matrix.qNorm M_V w₁.1 * Matrix.qNorm M_V w₂.1 +
      Matrix.qNorm M_E w₁.2.1 * Matrix.qNorm M_E w₂.2.1 +
      Matrix.qNorm 1 w₁.2.2 * Matrix.qNorm 1 w₂.2.2 :=
    add_nonneg
      (add_nonneg (mul_nonneg (Matrix.qNorm_nonneg _ _) (Matrix.qNorm_nonneg _ _))
        (mul_nonneg (Matrix.qNorm_nonneg _ _) (Matrix.qNorm_nonneg _ _)))
      (mul_nonneg (Matrix.qNorm_nonneg _ _) (Matrix.qNorm_nonneg _ _))
  have h3 : Matrix.qNorm M_V w₁.1 * Matrix.qNorm M_V w₂.1 +
      Matrix.qNorm M_E w₁.2.1 * Matrix.qNorm M_E w₂.2.1 +
      Matrix.qNorm 1 w₁.2.2 * Matrix.qNorm 1 w₂.2.2 ≤
      fullNorm M_V M_E w₁ * fullNorm M_V M_E w₂ := by
    refine (sq_le_sq₀ hsum_nn
      (mul_nonneg (fullNorm_nonneg M_V M_E w₁) (fullNorm_nonneg M_V M_E w₂))).mp ?_
    rwa [mul_pow, fullNorm_sq hV hE, fullNorm_sq hV hE]
  exact htri.trans h3

/-- Triangle inequality `fullNorm M_V M_E (w₁ + w₂) ≤ fullNorm M_V M_E w₁ + fullNorm M_V M_E w₂`
for positive-semidefinite `M_V, M_E`. -/
theorem fullNorm_add_le {M_V : Matrix nV nV ℝ} {M_E : Matrix nE nE ℝ}
    (hV : M_V.PosSemidef) (hE : M_E.PosSemidef) (w₁ w₂ : (nV → ℝ) × (nE → ℝ) × (nV → ℝ)) :
    fullNorm M_V M_E (w₁ + w₂) ≤ fullNorm M_V M_E w₁ + fullNorm M_V M_E w₂ := by
  have hcs := (le_abs_self _).trans (abs_fullInner_le hV hE w₁ w₂)
  refine (sq_le_sq₀ (fullNorm_nonneg M_V M_E _)
    (add_nonneg (fullNorm_nonneg M_V M_E w₁) (fullNorm_nonneg M_V M_E w₂))).mp ?_
  rw [fullNorm_sq hV hE, fullNormSq_add hV.isHermitian.isSymm hE.isHermitian.isSymm,
    add_sq, fullNorm_sq hV hE, fullNorm_sq hV hE]
  linarith

/-- Subtractive triangle inequality for `fullNorm`. -/
theorem fullNorm_sub_le {M_V : Matrix nV nV ℝ} {M_E : Matrix nE nE ℝ}
    (hV : M_V.PosSemidef) (hE : M_E.PosSemidef) (w₁ w₂ : (nV → ℝ) × (nE → ℝ) × (nV → ℝ)) :
    fullNorm M_V M_E (w₁ - w₂) ≤ fullNorm M_V M_E w₁ + fullNorm M_V M_E w₂ := by
  rw [sub_eq_add_neg, ← fullNorm_neg M_V M_E w₂]
  exact fullNorm_add_le hV hE w₁ (-w₂)

/-- First component dominance `‖w.1‖_{M_V} ≤ fullNorm M_V M_E w`. -/
theorem qNorm_fst_le_fullNorm {M_V : Matrix nV nV ℝ} {M_E : Matrix nE nE ℝ}
    (hV : M_V.PosSemidef) (hE : M_E.PosSemidef) (w : (nV → ℝ) × (nE → ℝ) × (nV → ℝ)) :
    Matrix.qNorm M_V w.1 ≤ fullNorm M_V M_E w := by
  refine (sq_le_sq₀ (Matrix.qNorm_nonneg M_V w.1) (fullNorm_nonneg M_V M_E w)).mp ?_
  rw [Matrix.qNorm_sq hV, fullNorm_sq hV hE, fullNormSq_eq_sum]
  linarith [Matrix.qNormSq_nonneg hE w.2.1,
    Matrix.qNormSq_nonneg (Matrix.PosDef.one (n := nV) (R := ℝ)).posSemidef w.2.2]

/-- Second component dominance `‖w.2.1‖_{M_E} ≤ fullNorm M_V M_E w`. -/
theorem qNorm_snd_fst_le_fullNorm {M_V : Matrix nV nV ℝ} {M_E : Matrix nE nE ℝ}
    (hV : M_V.PosSemidef) (hE : M_E.PosSemidef) (w : (nV → ℝ) × (nE → ℝ) × (nV → ℝ)) :
    Matrix.qNorm M_E w.2.1 ≤ fullNorm M_V M_E w := by
  refine (sq_le_sq₀ (Matrix.qNorm_nonneg M_E w.2.1) (fullNorm_nonneg M_V M_E w)).mp ?_
  rw [Matrix.qNorm_sq hE, fullNorm_sq hV hE, fullNormSq_eq_sum]
  linarith [Matrix.qNormSq_nonneg hV w.1,
    Matrix.qNormSq_nonneg (Matrix.PosDef.one (n := nV) (R := ℝ)).posSemidef w.2.2]

/-- Third component dominance `‖w.2.2‖_2 ≤ fullNorm M_V M_E w`. -/
theorem qNorm_one_snd_snd_le_fullNorm {M_V : Matrix nV nV ℝ} {M_E : Matrix nE nE ℝ}
    (hV : M_V.PosSemidef) (hE : M_E.PosSemidef) (w : (nV → ℝ) × (nE → ℝ) × (nV → ℝ)) :
    Matrix.qNorm 1 w.2.2 ≤ fullNorm M_V M_E w := by
  have h1 := (Matrix.PosDef.one (n := nV) (R := ℝ)).posSemidef
  refine (sq_le_sq₀ (Matrix.qNorm_nonneg 1 w.2.2) (fullNorm_nonneg M_V M_E w)).mp ?_
  rw [Matrix.qNorm_sq h1, fullNorm_sq hV hE, fullNormSq_eq_sum]
  linarith [Matrix.qNormSq_nonneg hV w.1, Matrix.qNormSq_nonneg hE w.2.1]

/-- Component-wise bound `fullNorm M_V M_E w ≤ √3 * B` whenever each component norm is at most
`B`. -/
theorem fullNorm_le_sqrt_three_mul {M_V : Matrix nV nV ℝ} {M_E : Matrix nE nE ℝ}
    (hV : M_V.PosSemidef) (hE : M_E.PosSemidef) {w : (nV → ℝ) × (nE → ℝ) × (nV → ℝ)} {B : ℝ}
    (hv : Matrix.qNorm M_V w.1 ≤ B) (he : Matrix.qNorm M_E w.2.1 ≤ B)
    (hx : Matrix.qNorm 1 w.2.2 ≤ B) :
    fullNorm M_V M_E w ≤ Real.sqrt 3 * B := by
  have hB : 0 ≤ B := (Matrix.qNorm_nonneg M_V w.1).trans hv
  have h1 := (Matrix.PosDef.one (n := nV) (R := ℝ)).posSemidef
  refine (sq_le_sq₀ (fullNorm_nonneg M_V M_E w) (by positivity)).mp ?_
  rw [fullNorm_sq hV hE, fullNormSq_eq_sum, ← Matrix.qNorm_sq hV, ← Matrix.qNorm_sq hE,
    ← Matrix.qNorm_sq h1, mul_pow, Real.sq_sqrt (by norm_num)]
  have hv2 := pow_le_pow_left₀ (Matrix.qNorm_nonneg M_V w.1) hv 2
  have he2 := pow_le_pow_left₀ (Matrix.qNorm_nonneg M_E w.2.1) he 2
  have hx2 := pow_le_pow_left₀ (Matrix.qNorm_nonneg 1 w.2.2) hx 2
  linarith

/-- Additive bound `fullNorm M_V M_E w ≤ ‖w.1‖_{M_V} + ‖w.2.1‖_{M_E} + ‖w.2.2‖_2`. -/
theorem fullNorm_le_add {M_V : Matrix nV nV ℝ} {M_E : Matrix nE nE ℝ}
    (hV : M_V.PosSemidef) (hE : M_E.PosSemidef) (w : (nV → ℝ) × (nE → ℝ) × (nV → ℝ)) :
    fullNorm M_V M_E w ≤
      Matrix.qNorm M_V w.1 + Matrix.qNorm M_E w.2.1 + Matrix.qNorm 1 w.2.2 := by
  have h1 := (Matrix.PosDef.one (n := nV) (R := ℝ)).posSemidef
  have hnv := Matrix.qNorm_nonneg M_V w.1
  have hne := Matrix.qNorm_nonneg M_E w.2.1
  have hnx := Matrix.qNorm_nonneg 1 w.2.2
  refine (sq_le_sq₀ (fullNorm_nonneg M_V M_E w) (add_nonneg (add_nonneg hnv hne) hnx)).mp ?_
  rw [fullNorm_sq hV hE, fullNormSq_eq_sum, ← Matrix.qNorm_sq hV, ← Matrix.qNorm_sq hE,
    ← Matrix.qNorm_sq h1]
  nlinarith

private lemma qNormSq_le_l2_opNorm_mul_qNormSq_one {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) (v : n → ℝ) :
    Matrix.qNormSq M v ≤ ‖M‖ * Matrix.qNormSq 1 v := by
  have h1 := Matrix.PosDef.one (n := n) (R := ℝ)
  have h1inv : (1 : Matrix n n ℝ)⁻¹ = 1 := Matrix.inv_eq_left_inv (Matrix.one_mul 1)
  have hcs : |v ⬝ᵥ (M *ᵥ v)| ≤ Matrix.qNorm 1 v * Matrix.qNorm 1 (M *ᵥ v) := by
    have h := Matrix.abs_dotProduct_le_qNorm_mul_qNorm_inv h1 v (M *ᵥ v)
    rwa [h1inv] at h
  have hmul : Matrix.qNorm 1 v * Matrix.qNorm 1 (M *ᵥ v) ≤
      Matrix.qNorm 1 v * (‖M‖ * Matrix.qNorm 1 v) :=
    mul_le_mul_of_nonneg_left (qNorm_one_mulVec_le_l2OpNorm M v) (Matrix.qNorm_nonneg 1 v)
  rw [Matrix.qNormSq_def, Matrix.qInner_def, ← Matrix.qNorm_sq h1.posSemidef]
  nlinarith [le_abs_self (v ⬝ᵥ (M *ᵥ v)), hcs, hmul]

/-- Upper equivalence between `fullNorm M_V M_E` and the Euclidean product norm `fullNorm 1 1`. -/
theorem fullNorm_le_euclidean_mul [DecidableEq nE] (M_V : Matrix nV nV ℝ) (M_E : Matrix nE nE ℝ)
    (w : (nV → ℝ) × (nE → ℝ) × (nV → ℝ)) :
    fullNorm M_V M_E w ≤
      Real.sqrt (max ‖M_V‖ (max ‖M_E‖ 1)) * fullNorm 1 1 w := by
  have h1V := (Matrix.PosDef.one (n := nV) (R := ℝ)).posSemidef
  have h1E := (Matrix.PosDef.one (n := nE) (R := ℝ)).posSemidef
  set C := max ‖M_V‖ (max ‖M_E‖ 1)
  have hC1 : 1 ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  have hCV : ‖M_V‖ ≤ C := le_max_left _ _
  have hCE : ‖M_E‖ ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hqV : Matrix.qNormSq M_V w.1 ≤ C * Matrix.qNormSq 1 w.1 :=
    (qNormSq_le_l2_opNorm_mul_qNormSq_one M_V w.1).trans
      (mul_le_mul_of_nonneg_right hCV (Matrix.qNormSq_nonneg h1V w.1))
  have hqE : Matrix.qNormSq M_E w.2.1 ≤ C * Matrix.qNormSq 1 w.2.1 :=
    (qNormSq_le_l2_opNorm_mul_qNormSq_one M_E w.2.1).trans
      (mul_le_mul_of_nonneg_right hCE (Matrix.qNormSq_nonneg h1E w.2.1))
  have hqX : Matrix.qNormSq (1 : Matrix nV nV ℝ) w.2.2 ≤
      C * Matrix.qNormSq (1 : Matrix nV nV ℝ) w.2.2 :=
    le_mul_of_one_le_left (Matrix.qNormSq_nonneg h1V w.2.2) hC1
  have hsum : fullNormSq M_V M_E w ≤ C * fullNormSq 1 1 w := by
    rw [fullNormSq_eq_sum, fullNormSq_eq_sum]
    linarith
  rw [fullNorm_def, fullNorm_def, ← Real.sqrt_mul (by positivity : 0 ≤ C)]
  exact Real.sqrt_le_sqrt hsum

/-- Lower equivalence between the Euclidean product norm `fullNorm 1 1` and `fullNorm M_V M_E`
for positive-definite `M_V, M_E`. -/
theorem euclidean_le_fullNorm_mul [DecidableEq nE] {M_V : Matrix nV nV ℝ} {M_E : Matrix nE nE ℝ}
    (hV : M_V.PosDef) (hE : M_E.PosDef) (w : (nV → ℝ) × (nE → ℝ) × (nV → ℝ)) :
    fullNorm 1 1 w ≤
      Real.sqrt (max ‖M_V⁻¹‖ (max ‖M_E⁻¹‖ 1)) * fullNorm M_V M_E w := by
  have h1V := (Matrix.PosDef.one (n := nV) (R := ℝ)).posSemidef
  have h1E := (Matrix.PosDef.one (n := nE) (R := ℝ)).posSemidef
  set C := max ‖M_V⁻¹‖ (max ‖M_E⁻¹‖ 1)
  have hC1 : 1 ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  have hqV : Matrix.qNormSq (1 : Matrix nV nV ℝ) w.1 ≤ C * Matrix.qNormSq M_V w.1 := by
    have hle := pow_le_pow_left₀ (Matrix.qNorm_nonneg 1 w.1)
      (qNorm_one_le_rpow_neg_half_mul_qNorm hV w.1) 2
    rw [Matrix.qNorm_sq h1V, mul_pow, l2_opNorm_posSemidefRpow_neg_half_sq hV,
      Matrix.qNorm_sq hV.posSemidef] at hle
    exact hle.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Matrix.qNormSq_nonneg hV.posSemidef w.1))
  have hqE : Matrix.qNormSq (1 : Matrix nE nE ℝ) w.2.1 ≤ C * Matrix.qNormSq M_E w.2.1 := by
    have hle := pow_le_pow_left₀ (Matrix.qNorm_nonneg 1 w.2.1)
      (qNorm_one_le_rpow_neg_half_mul_qNorm hE w.2.1) 2
    rw [Matrix.qNorm_sq h1E, mul_pow, l2_opNorm_posSemidefRpow_neg_half_sq hE,
      Matrix.qNorm_sq hE.posSemidef] at hle
    exact hle.trans (mul_le_mul_of_nonneg_right
      ((le_max_left _ _).trans (le_max_right _ _))
      (Matrix.qNormSq_nonneg hE.posSemidef w.2.1))
  have hqX : Matrix.qNormSq (1 : Matrix nV nV ℝ) w.2.2 ≤
      C * Matrix.qNormSq (1 : Matrix nV nV ℝ) w.2.2 :=
    le_mul_of_one_le_left (Matrix.qNormSq_nonneg h1V w.2.2) hC1
  have hsum : fullNormSq 1 1 w ≤ C * fullNormSq M_V M_E w := by
    rw [fullNormSq_eq_sum, fullNormSq_eq_sum]
    linarith
  rw [fullNorm_def, fullNorm_def, ← Real.sqrt_mul (by positivity : 0 ≤ C)]
  exact Real.sqrt_le_sqrt hsum

private lemma continuous_qInner_self {n : Type*} [Fintype n] (Q : Matrix n n ℝ) :
    Continuous (fun x : n → ℝ ↦ Matrix.qInner Q x x) := by
  simp only [Matrix.qInner_def, dotProduct, Matrix.mulVec]
  fun_prop

/-- Continuity of the weighted product norm `fullNorm M_V M_E` on
`(nV → ℝ) × (nE → ℝ) × (nV → ℝ)`. -/
theorem continuous_fullNorm (M_V : Matrix nV nV ℝ) (M_E : Matrix nE nE ℝ) :
    Continuous (fullNorm M_V M_E) := by
  have hsq : Continuous (fullNormSq M_V M_E) := by
    have hsum : Continuous (fun w : (nV → ℝ) × (nE → ℝ) × (nV → ℝ) ↦
        Matrix.qInner M_V w.1 w.1 + Matrix.qInner M_E w.2.1 w.2.1 +
          Matrix.qInner (1 : Matrix nV nV ℝ) w.2.2 w.2.2) :=
      (((continuous_qInner_self M_V).comp continuous_fst).add
        ((continuous_qInner_self M_E).comp (continuous_fst.comp continuous_snd))).add
        ((continuous_qInner_self (1 : Matrix nV nV ℝ)).comp
          (continuous_snd.comp continuous_snd))
    have heq : fullNormSq M_V M_E = fun w ↦
        Matrix.qInner M_V w.1 w.1 + Matrix.qInner M_E w.2.1 w.2.1 +
          Matrix.qInner (1 : Matrix nV nV ℝ) w.2.2 w.2.2 := by
      ext w
      rw [fullNormSq_def, fullInner_def]
    rw [heq]
    exact hsum
  have hfn : fullNorm M_V M_E = fun w ↦ Real.sqrt (fullNormSq M_V M_E w) := by
    ext w
    rw [fullNorm_def]
  rw [hfn]
  exact hsq.sqrt

end ProductNorm

/-! ### 4. Weighted Galerkin Orthogonal Projector and Cholesky Congruence -/

section GalReducedMass

variable {n r : Type*} [Fintype n]

/-- Reduced mass matrix `Φᵀ * M * Φ` induced by a full-order weight `M` and basis `Φ`. -/
def galReducedMass (M : Matrix n n ℝ) (Φ : Matrix n r ℝ) : Matrix r r ℝ :=
  Φᵀ * M * Φ

/-- Unfolded definition of `galReducedMass`. -/
theorem galReducedMass_def (M : Matrix n n ℝ) (Φ : Matrix n r ℝ) :
    galReducedMass M Φ = Φᵀ * M * Φ := by rfl

/-- Symmetry of the reduced mass matrix `galReducedMass M Φ` whenever `M` is symmetric. -/
theorem isSymm_galReducedMass {M : Matrix n n ℝ} (hM : M.IsSymm) (Φ : Matrix n r ℝ) :
    (galReducedMass M Φ).IsSymm := by
  change (galReducedMass M Φ)ᵀ = galReducedMass M Φ
  rw [galReducedMass_def, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, hM.eq, Matrix.mul_assoc]

/-- Positive definiteness of `galReducedMass M Φ` when `M` is positive definite and `Φ.mulVec` is
injective. -/
theorem posDef_galReducedMass [Fintype r] {M : Matrix n n ℝ} (hM : M.PosDef) {Φ : Matrix n r ℝ}
    (hΦ : Function.Injective Φ.mulVec) : (galReducedMass M Φ).PosDef := by
  simpa only [galReducedMass_def, Matrix.conjTranspose_eq_transpose_of_trivial] using
    hM.conjTranspose_mul_mul_same hΦ

/-- Positive definiteness of `galReducedMass M Φ` when `M` is positive definite and `Φ` has
Euclidean-orthonormal columns. -/
theorem posDef_galReducedMass_of_isQOrthonormal [Finite r] [DecidableEq n] [DecidableEq r]
    {M : Matrix n n ℝ} (hM : M.PosDef) {Φ : Matrix n r ℝ}
    (hΦ : Matrix.IsQOrthonormal (1 : Matrix n n ℝ) Φ) :
    (galReducedMass M Φ).PosDef := by
  have _ : Fintype r := Fintype.ofFinite r
  exact posDef_galReducedMass hM hΦ.mulVec_injective

end GalReducedMass

section GalerkinProjector

variable {n r : Type*} [Fintype n] [Fintype r]

private lemma galReducedMass_isUnit_det [DecidableEq r] {M : Matrix n n ℝ} (hM : M.PosDef)
    {Φ : Matrix n r ℝ} (hΦ : Function.Injective Φ.mulVec) :
    IsUnit (galReducedMass M Φ).det :=
  (Matrix.isUnit_iff_isUnit_det _).mp (posDef_galReducedMass hM hΦ).isUnit

/-- Weighted Galerkin orthogonal projector `Φ * (Φᵀ * M * Φ)⁻¹ * Φᵀ * M` onto `range(Φ)`. -/
noncomputable def galOrthProj [DecidableEq r] (M : Matrix n n ℝ) (Φ : Matrix n r ℝ) :
    Matrix n n ℝ :=
  Φ * (galReducedMass M Φ)⁻¹ * Φᵀ * M

/-- Unfolded definition of `galOrthProj`. -/
theorem galOrthProj_def [DecidableEq r] (M : Matrix n n ℝ) (Φ : Matrix n r ℝ) :
    galOrthProj M Φ = Φ * (galReducedMass M Φ)⁻¹ * Φᵀ * M := by rfl

/-- Idempotence `galOrthProj M Φ * galOrthProj M Φ = galOrthProj M Φ` when `M` is positive
definite and `Φ.mulVec` is injective. -/
theorem galOrthProj_mul_self [DecidableEq r] {M : Matrix n n ℝ} (hM : M.PosDef)
    {Φ : Matrix n r ℝ} (hΦ : Function.Injective Φ.mulVec) :
    galOrthProj M Φ * galOrthProj M Φ = galOrthProj M Φ := by
  have hdet := galReducedMass_isUnit_det hM hΦ
  calc galOrthProj M Φ * galOrthProj M Φ
      = Φ * (galReducedMass M Φ)⁻¹ * (Φᵀ * M * Φ) * (galReducedMass M Φ)⁻¹ * Φᵀ * M := by
          simp only [galOrthProj_def, Matrix.mul_assoc]
    _ = Φ * ((galReducedMass M Φ)⁻¹ * galReducedMass M Φ) *
          (galReducedMass M Φ)⁻¹ * Φᵀ * M := by
          simp only [galReducedMass_def, Matrix.mul_assoc]
    _ = galOrthProj M Φ := by
          rw [Matrix.nonsing_inv_mul _ hdet, Matrix.mul_one, galOrthProj_def]

/-- Left invariance `galOrthProj M Φ * Φ = Φ` when `M` is positive definite and `Φ.mulVec` is
injective. -/
theorem galOrthProj_mul_left [DecidableEq r] {M : Matrix n n ℝ} (hM : M.PosDef)
    {Φ : Matrix n r ℝ} (hΦ : Function.Injective Φ.mulVec) :
    galOrthProj M Φ * Φ = Φ := by
  have hdet := galReducedMass_isUnit_det hM hΦ
  calc galOrthProj M Φ * Φ
      = Φ * ((galReducedMass M Φ)⁻¹ * (Φᵀ * M * Φ)) := by
          simp only [galOrthProj_def, Matrix.mul_assoc]
    _ = Φ * ((galReducedMass M Φ)⁻¹ * galReducedMass M Φ) := by
          simp only [galReducedMass_def, Matrix.mul_assoc]
    _ = Φ := by rw [Matrix.nonsing_inv_mul _ hdet, Matrix.mul_one]

/-- `M`-self-adjointness `(galOrthProj M Φ)ᵀ * M = M * galOrthProj M Φ` for symmetric `M`. -/
theorem transpose_mul_galOrthProj_eq [DecidableEq r] {M : Matrix n n ℝ} (hM : M.IsSymm)
    (Φ : Matrix n r ℝ) :
    (galOrthProj M Φ)ᵀ * M = M * galOrthProj M Φ := by
  have hinvT : ((galReducedMass M Φ)⁻¹)ᵀ = (galReducedMass M Φ)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, (isSymm_galReducedMass hM Φ).eq]
  rw [galOrthProj_def, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, hM.eq, hinvT]
  simp only [Matrix.mul_assoc]

/-- Left-transpose `M`-invariance `Φᵀ * M * galOrthProj M Φ = Φᵀ * M` when `M` is positive
definite and `Φ.mulVec` is injective. -/
theorem transpose_mul_mass_mul_galOrthProj [DecidableEq r] {M : Matrix n n ℝ} (hM : M.PosDef)
    {Φ : Matrix n r ℝ} (hΦ : Function.Injective Φ.mulVec) :
    Φᵀ * M * galOrthProj M Φ = Φᵀ * M := by
  have hdet := galReducedMass_isUnit_det hM hΦ
  calc Φᵀ * M * galOrthProj M Φ
      = ((Φᵀ * M * Φ) * (galReducedMass M Φ)⁻¹) * Φᵀ * M := by
          simp only [galOrthProj_def, Matrix.mul_assoc]
    _ = (galReducedMass M Φ * (galReducedMass M Φ)⁻¹) * Φᵀ * M := by
          simp only [galReducedMass_def, Matrix.mul_assoc]
    _ = Φᵀ * M := by rw [Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul]

/-- `M`-orthogonality of the Galerkin residual `(I - galOrthProj M Φ) x` to every `Φ a`. -/
theorem qInner_mulVec_sub_galOrthProj [DecidableEq r] {M : Matrix n n ℝ} (hM : M.PosDef)
    {Φ : Matrix n r ℝ} (hΦ : Function.Injective Φ.mulVec) (x : n → ℝ) (a : r → ℝ) :
    Matrix.qInner M (Φ *ᵥ a) (x - galOrthProj M Φ *ᵥ x) = 0 := by
  rw [Matrix.qInner_sub_right, Matrix.qInner_def, Matrix.qInner_def, Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec,
    Matrix.vecMul_mulVec, ← Matrix.mul_assoc, transpose_mul_mass_mul_galOrthProj hM hΦ, sub_self]

/-- Pythagorean decomposition `‖x - Φ a‖_M^2 = ‖x - P x‖_M^2 + ‖P x - Φ a‖_M^2` for
`P = galOrthProj M Φ`. -/
theorem qNormSq_pythagorean_galOrthProj [DecidableEq r] {M : Matrix n n ℝ} (hM : M.PosDef)
    {Φ : Matrix n r ℝ} (hΦ : Function.Injective Φ.mulVec) (x : n → ℝ) (a : r → ℝ) :
    Matrix.qNormSq M (x - Φ *ᵥ a) =
      Matrix.qNormSq M (x - galOrthProj M Φ *ᵥ x) +
        Matrix.qNormSq M (galOrthProj M Φ *ᵥ x - Φ *ᵥ a) := by
  have hdiff : x - Φ *ᵥ a =
      (x - galOrthProj M Φ *ᵥ x) + (galOrthProj M Φ *ᵥ x - Φ *ᵥ a) := by abel
  have hvec : galOrthProj M Φ *ᵥ x - Φ *ᵥ a =
      Φ *ᵥ (((galReducedMass M Φ)⁻¹ * Φᵀ * M) *ᵥ x - a) := by
    rw [galOrthProj_def, Matrix.mul_assoc Φ, Matrix.mul_assoc Φ, ← Matrix.mulVec_mulVec,
      Matrix.mulVec_sub]
  rw [hdiff, Matrix.qNormSq_add hM.isHermitian.isSymm, Matrix.qInner_symm hM.isHermitian.isSymm,
    hvec, qInner_mulVec_sub_galOrthProj hM hΦ x _, mul_zero, add_zero]

/-- Best-approximation optimality `‖x - galOrthProj M Φ x‖_M ≤ ‖x - Φ a‖_M` for all `a`. -/
theorem qNorm_sub_galOrthProj_le [DecidableEq r] {M : Matrix n n ℝ} (hM : M.PosDef)
    {Φ : Matrix n r ℝ} (hΦ : Function.Injective Φ.mulVec) (x : n → ℝ) (a : r → ℝ) :
    Matrix.qNorm M (x - galOrthProj M Φ *ᵥ x) ≤ Matrix.qNorm M (x - Φ *ᵥ a) := by
  rw [Matrix.qNorm_def, Matrix.qNorm_def]
  refine Real.sqrt_le_sqrt ?_
  rw [qNormSq_pythagorean_galOrthProj hM hΦ x a]
  linarith [Matrix.qNormSq_nonneg hM.posSemidef (galOrthProj M Φ *ᵥ x - Φ *ᵥ a)]

/-- Uniqueness of the Galerkin best-approximation minimizer when `M` is positive definite and
`Φ.mulVec` is injective. -/
theorem qNorm_sub_galOrthProj_eq_iff [DecidableEq r] {M : Matrix n n ℝ} (hM : M.PosDef)
    {Φ : Matrix n r ℝ} (hΦ : Function.Injective Φ.mulVec) (x : n → ℝ) (a : r → ℝ) :
    Matrix.qNorm M (x - Φ *ᵥ a) = Matrix.qNorm M (x - galOrthProj M Φ *ᵥ x) ↔
      a = ((galReducedMass M Φ)⁻¹ * Φᵀ * M) *ᵥ x := by
  have hproj : galOrthProj M Φ *ᵥ x = Φ *ᵥ (((galReducedMass M Φ)⁻¹ * Φᵀ * M) *ᵥ x) := by
    rw [galOrthProj_def, Matrix.mul_assoc Φ, Matrix.mul_assoc Φ, ← Matrix.mulVec_mulVec]
  constructor
  · intro heq
    have hsq : Matrix.qNormSq M (x - Φ *ᵥ a) = Matrix.qNormSq M (x - galOrthProj M Φ *ᵥ x) := by
      have h2 := congrArg (fun t : ℝ ↦ t ^ 2) heq
      simpa only [Matrix.qNorm_sq hM.posSemidef] using h2
    rw [qNormSq_pythagorean_galOrthProj hM hΦ x a] at hsq
    have hzero : Matrix.qNormSq M (galOrthProj M Φ *ᵥ x - Φ *ᵥ a) = 0 := by linarith
    have hvec : galOrthProj M Φ *ᵥ x = Φ *ᵥ a :=
      sub_eq_zero.mp ((Matrix.qNormSq_eq_zero_iff hM).mp hzero)
    exact hΦ (hvec.symm.trans hproj)
  · rintro rfl
    rw [← hproj]

/-- Operator norm contraction `‖galOrthProj M Φ‖_M ≤ 1`. -/
theorem qOpNorm_galOrthProj_le_one [DecidableEq r] {M : Matrix n n ℝ} (hM : M.PosDef)
    {Φ : Matrix n r ℝ} (hΦ : Function.Injective Φ.mulVec) :
    Matrix.qOpNorm M (galOrthProj M Φ) ≤ 1 := by
  refine Matrix.qOpNorm_le_of_forall_le zero_le_one fun x ↦ ?_
  rw [one_mul, Matrix.qNorm_def, Matrix.qNorm_def]
  refine Real.sqrt_le_sqrt ?_
  have hpyth := qNormSq_pythagorean_galOrthProj hM hΦ x 0
  rw [Matrix.mulVec_zero, sub_zero, sub_zero] at hpyth
  linarith [Matrix.qNormSq_nonneg hM.posSemidef (x - galOrthProj M Φ *ᵥ x)]

/-- Residual projector contraction `‖1 - galOrthProj M Φ‖_M ≤ 1`. -/
theorem qOpNorm_one_sub_galOrthProj_le_one [DecidableEq n] [DecidableEq r] {M : Matrix n n ℝ}
    (hM : M.PosDef) {Φ : Matrix n r ℝ} (hΦ : Function.Injective Φ.mulVec) :
    Matrix.qOpNorm M (1 - galOrthProj M Φ) ≤ 1 := by
  refine Matrix.qOpNorm_le_of_forall_le zero_le_one fun x ↦ ?_
  rw [one_mul, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.qNorm_def, Matrix.qNorm_def]
  refine Real.sqrt_le_sqrt ?_
  have hpyth := qNormSq_pythagorean_galOrthProj hM hΦ x 0
  rw [Matrix.mulVec_zero, sub_zero, sub_zero] at hpyth
  linarith [Matrix.qNormSq_nonneg hM.posSemidef (galOrthProj M Φ *ᵥ x)]

/-- Cholesky-congruence Galerkin projector `Lᵀ * Φ * (Φᵀ * M * Φ)⁻¹ * Φᵀ * L` associated with
`L = choleskyOuterLower hM`. -/
noncomputable def choleskyGalerkinProj [LinearOrder n] [DecidableEq r] {M : Matrix n n ℝ}
    (hM : M.PosDef) (Φ : Matrix n r ℝ) : Matrix n n ℝ :=
  (choleskyOuterLower hM)ᵀ * Φ * (galReducedMass M Φ)⁻¹ * Φᵀ * choleskyOuterLower hM

/-- Unfolded definition of `choleskyGalerkinProj`. -/
theorem choleskyGalerkinProj_def [LinearOrder n] [DecidableEq r] {M : Matrix n n ℝ}
    (hM : M.PosDef) (Φ : Matrix n r ℝ) :
    choleskyGalerkinProj hM Φ =
      (choleskyOuterLower hM)ᵀ * Φ * (galReducedMass M Φ)⁻¹ * Φᵀ * choleskyOuterLower hM := by
  rfl

/-- Symmetry of the Cholesky-congruence Galerkin projector `choleskyGalerkinProj hM Φ`. -/
theorem isSymm_choleskyGalerkinProj [LinearOrder n] [DecidableEq r] {M : Matrix n n ℝ}
    (hM : M.PosDef) (Φ : Matrix n r ℝ) : (choleskyGalerkinProj hM Φ).IsSymm := by
  have hinvT : ((galReducedMass M Φ)⁻¹)ᵀ = (galReducedMass M Φ)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, (isSymm_galReducedMass hM.isHermitian.isSymm Φ).eq]
  change (choleskyGalerkinProj hM Φ)ᵀ = choleskyGalerkinProj hM Φ
  rw [choleskyGalerkinProj_def, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.transpose_transpose, hinvT]
  simp only [Matrix.mul_assoc]

/-- Idempotence of the Cholesky-congruence Galerkin projector `choleskyGalerkinProj hM Φ` when
`Φ.mulVec` is injective. -/
theorem choleskyGalerkinProj_mul_self [LinearOrder n] [DecidableEq r] {M : Matrix n n ℝ}
    (hM : M.PosDef) {Φ : Matrix n r ℝ} (hΦ : Function.Injective Φ.mulVec) :
    choleskyGalerkinProj hM Φ * choleskyGalerkinProj hM Φ = choleskyGalerkinProj hM Φ := by
  have hdet := galReducedMass_isUnit_det hM hΦ
  calc choleskyGalerkinProj hM Φ * choleskyGalerkinProj hM Φ
      = (choleskyOuterLower hM)ᵀ * Φ * (galReducedMass M Φ)⁻¹ *
          (Φᵀ * (choleskyOuterLower hM * (choleskyOuterLower hM)ᵀ) * Φ) *
          (galReducedMass M Φ)⁻¹ * Φᵀ * choleskyOuterLower hM := by
          simp only [choleskyGalerkinProj_def, Matrix.mul_assoc]
    _ = (choleskyOuterLower hM)ᵀ * Φ *
          ((galReducedMass M Φ)⁻¹ * galReducedMass M Φ) *
          (galReducedMass M Φ)⁻¹ * Φᵀ * choleskyOuterLower hM := by
          rw [choleskyOuterLower_mul_transpose_self hM]
          simp only [galReducedMass_def, Matrix.mul_assoc]
    _ = choleskyGalerkinProj hM Φ := by
          rw [Matrix.nonsing_inv_mul _ hdet, Matrix.mul_one, choleskyGalerkinProj_def]

private lemma l2_opNorm_le_one_of_isSymm_mul_self {m : Type*} [Fintype m] [DecidableEq m]
    {P : Matrix m m ℝ} (hPsymm : P.IsSymm) (hPidem : P * P = P) : ‖P‖ ≤ 1 := by
  have h1 := (Matrix.PosDef.one (n := m) (R := ℝ)).posSemidef
  rw [← qOpNorm_one_eq_l2_opNorm]
  refine Matrix.qOpNorm_le_of_forall_le zero_le_one fun x ↦ ?_
  rw [one_mul, Matrix.qNorm_def, Matrix.qNorm_def]
  refine Real.sqrt_le_sqrt ?_
  have hdecomp : x = P *ᵥ x + (1 - P) *ᵥ x := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, add_sub_cancel]
  have hortho : Matrix.qInner (1 : Matrix m m ℝ) (P *ᵥ x) ((1 - P) *ᵥ x) = 0 := by
    rw [Matrix.qInner_one, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      Matrix.mulVec_mulVec, Matrix.transpose_sub, Matrix.transpose_one, hPsymm.eq,
      Matrix.sub_mul, Matrix.one_mul, hPidem, sub_self, Matrix.zero_mulVec, zero_dotProduct]
  have hpyth : Matrix.qNormSq (1 : Matrix m m ℝ) x =
      Matrix.qNormSq 1 (P *ᵥ x) + Matrix.qNormSq 1 ((1 - P) *ᵥ x) := by
    conv_lhs => rw [hdecomp]
    rw [Matrix.qNormSq_add Matrix.isSymm_one, hortho, mul_zero, add_zero]
  linarith [Matrix.qNormSq_nonneg h1 ((1 - P) *ᵥ x)]

/-- Euclidean operator norm bound `‖choleskyGalerkinProj hM Φ‖ ≤ 1` when `Φ.mulVec` is
injective. -/
theorem l2_opNorm_choleskyGalerkinProj_le_one [LinearOrder n] [DecidableEq r] {M : Matrix n n ℝ}
    (hM : M.PosDef) {Φ : Matrix n r ℝ} (hΦ : Function.Injective Φ.mulVec) :
    ‖choleskyGalerkinProj hM Φ‖ ≤ 1 :=
  l2_opNorm_le_one_of_isSymm_mul_self
    (isSymm_choleskyGalerkinProj hM Φ) (choleskyGalerkinProj_mul_self hM hΦ)

/-- Cholesky-residual factorization `L⁻¹ M Φ (Φᵀ M Φ)⁻¹ Φᵀ f = P (L⁻¹ f)` with
`P = choleskyGalerkinProj hM Φ`. -/
theorem choleskyOuterLower_inv_mulVec_galerkinForce [LinearOrder n] [DecidableEq r]
    {M : Matrix n n ℝ} (hM : M.PosDef) (Φ : Matrix n r ℝ) (f : n → ℝ) :
    (choleskyOuterLower hM)⁻¹ *ᵥ
        (M *ᵥ (Φ *ᵥ ((Φᵀ * M * Φ)⁻¹ *ᵥ (Φᵀ *ᵥ f)))) =
      choleskyGalerkinProj hM Φ *ᵥ ((choleskyOuterLower hM)⁻¹ *ᵥ f) := by
  simp only [Matrix.mulVec_mulVec, choleskyGalerkinProj_def, galReducedMass_def]
  set L : Matrix n n ℝ := choleskyOuterLower hM
  have hLLT : L * Lᵀ = M := choleskyOuterLower_mul_transpose_self hM
  have hLdet : IsUnit L.det := (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_choleskyOuterLower hM)
  have hleft : L⁻¹ * M = Lᵀ := by
    rw [← hLLT, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hLdet, Matrix.one_mul]
  have hright : Φᵀ = Φᵀ * L * L⁻¹ := by
    rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hLdet, Matrix.mul_one]
  calc (L⁻¹ * (M * (Φ * ((Φᵀ * M * Φ)⁻¹ * Φᵀ)))) *ᵥ f
      = ((L⁻¹ * M) * Φ * (Φᵀ * M * Φ)⁻¹ * Φᵀ) *ᵥ f := by simp only [Matrix.mul_assoc]
    _ = (Lᵀ * Φ * (Φᵀ * M * Φ)⁻¹ * (Φᵀ * L * L⁻¹)) *ᵥ f := by rw [hleft, ← hright]
    _ = (Lᵀ * Φ * (Φᵀ * M * Φ)⁻¹ * Φᵀ * L * L⁻¹) *ᵥ f := by simp only [Matrix.mul_assoc]

/-- Galerkin force projection bound
`‖Φ (Φᵀ M Φ)⁻¹ Φᵀ f‖_M ≤ ‖M^{-1/2}‖ ‖f‖_2` for positive-definite `M` and injective `Φ.mulVec`. -/
theorem qNorm_galerkinForce_le [DecidableEq n] [DecidableEq r] {M : Matrix n n ℝ} (hM : M.PosDef)
    {Φ : Matrix n r ℝ} (hΦ : Function.Injective Φ.mulVec) (f : n → ℝ) :
    Matrix.qNorm M (Φ *ᵥ ((Φᵀ * M * Φ)⁻¹ *ᵥ (Φᵀ *ᵥ f))) ≤
      ‖Matrix.posSemidefRpow (-1 / 2) M‖ * Matrix.qNorm 1 f := by
  have hMdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det _).mp hM.isUnit
  have hrewrite : Φ *ᵥ ((Φᵀ * M * Φ)⁻¹ *ᵥ (Φᵀ *ᵥ f)) =
      galOrthProj M Φ *ᵥ (M⁻¹ *ᵥ f) := by
    rw [galOrthProj_def, galReducedMass_def, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec, Matrix.mul_assoc (Φ * (Φᵀ * M * Φ)⁻¹ * Φᵀ) M M⁻¹,
      Matrix.mul_nonsing_inv M hMdet, Matrix.mul_one]
  have hdual : Matrix.qNorm M (M⁻¹ *ᵥ f) = Matrix.qNorm M⁻¹ f := by
    rw [← qNorm_inv_mulVec_eq hM (M⁻¹ *ᵥ f), Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv M hMdet, Matrix.one_mulVec]
  rw [hrewrite]
  exact (Matrix.qNorm_mulVec_le_qOpNorm hM (galOrthProj M Φ) (M⁻¹ *ᵥ f)).trans <|
    (mul_le_of_le_one_left (Matrix.qNorm_nonneg M _) (qOpNorm_galOrthProj_le_one hM hΦ)).trans <|
      hdual.symm ▸ qNorm_inv_le_rpow_neg_half_mul_euclidean hM f

end GalerkinProjector

/-! ### 5. Rectangular DEIM Oblique Projector -/

section DeimObliqueProjector

variable {n m s : Type*} [Fintype n] [Fintype m] [Fintype s]

/-- Rectangular oversampled DEIM oblique projector `U * (Zᵀ * U).pinv * Zᵀ` onto `range(U)`
along `ker((Zᵀ * U).pinv * Zᵀ)`. -/
noncomputable def deimObliqProj (U : Matrix n m ℝ) (Z : Matrix n s ℝ) : Matrix n n ℝ :=
  U * (Zᵀ * U).pinv * Zᵀ

/-- Unfolded definition of `deimObliqProj`. -/
theorem deimObliqProj_def (U : Matrix n m ℝ) (Z : Matrix n s ℝ) :
    deimObliqProj U Z = U * (Zᵀ * U).pinv * Zᵀ := by rfl

/-- Unconditional idempotence `deimObliqProj U Z * deimObliqProj U Z = deimObliqProj U Z` via
the second Penrose equation `(Zᵀ * U).pinv * (Zᵀ * U) * (Zᵀ * U).pinv = (Zᵀ * U).pinv`. -/
theorem deimObliqProj_mul_self (U : Matrix n m ℝ) (Z : Matrix n s ℝ) :
    deimObliqProj U Z * deimObliqProj U Z = deimObliqProj U Z := by
  calc deimObliqProj U Z * deimObliqProj U Z
      = U * ((Zᵀ * U).pinv * (Zᵀ * U) * (Zᵀ * U).pinv) * Zᵀ := by
          simp only [deimObliqProj_def, Matrix.mul_assoc]
    _ = deimObliqProj U Z := by
          rw [Matrix.pinv_mul_self_mul_pinv (Zᵀ * U), deimObliqProj_def]

private lemma pinv_mul_self_of_mulVec_injective [DecidableEq m] {A : Matrix s m ℝ}
    (hA : Function.Injective A.mulVec) : A.pinv * A = 1 := by
  rw [Matrix.pinv_eq_of_mulVec_injective hA, Matrix.mul_assoc]
  have hunit : IsUnit (Aᴴ * A).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp
      ((Matrix.isUnit_conjTranspose_mul_self_iff_mulVec_injective A).mpr hA)
  exact Matrix.nonsing_inv_mul _ hunit

/-- Left invariance `deimObliqProj U Z * U = U` when `(Zᵀ * U).mulVec` is injective. -/
theorem deimObliqProj_mul_left {U : Matrix n m ℝ} {Z : Matrix n s ℝ}
    (hZU : Function.Injective (Zᵀ * U).mulVec) :
    deimObliqProj U Z * U = U := by
  classical
  calc deimObliqProj U Z * U
      = U * ((Zᵀ * U).pinv * (Zᵀ * U)) := by simp only [deimObliqProj_def, Matrix.mul_assoc]
    _ = U := by rw [pinv_mul_self_of_mulVec_injective hZU, Matrix.mul_one]

/-- Residual factorization `(1 - deimObliqProj U Z) * (1 - qOrthProj 1 U) = 1 - deimObliqProj U Z`
when `(Zᵀ * U).mulVec` is injective. -/
theorem one_sub_deimObliqProj_mul_one_sub_orth [DecidableEq n] {U : Matrix n m ℝ}
    {Z : Matrix n s ℝ} (hZU : Function.Injective (Zᵀ * U).mulVec) :
    (1 - deimObliqProj U Z) * (1 - Matrix.qOrthProj 1 U) = 1 - deimObliqProj U Z := by
  have hPU : deimObliqProj U Z * Matrix.qOrthProj 1 U = Matrix.qOrthProj 1 U := by
    rw [Matrix.qOrthProj_def, Matrix.mul_one, ← Matrix.mul_assoc, deimObliqProj_mul_left hZU]
  rw [mul_sub, Matrix.mul_one, sub_mul, Matrix.one_mul, hPU, sub_self, sub_zero]

/-- Euclidean operator norm upper bound `‖deimObliqProj U Z‖ ≤ ‖(Zᵀ * U).pinv‖` when `U` and `Z`
have Euclidean-orthonormal columns. -/
theorem l2_opNorm_deimObliqProj_le [DecidableEq n] [DecidableEq m] [DecidableEq s]
    {U : Matrix n m ℝ} {Z : Matrix n s ℝ}
    (hU : Matrix.IsQOrthonormal (1 : Matrix n n ℝ) U)
    (hZ : Matrix.IsQOrthonormal (1 : Matrix n n ℝ) Z) :
    ‖deimObliqProj U Z‖ ≤ ‖(Zᵀ * U).pinv‖ := by
  rw [deimObliqProj_def]
  calc ‖U * (Zᵀ * U).pinv * Zᵀ‖
      ≤ ‖U * (Zᵀ * U).pinv‖ * ‖Zᵀ‖ := Matrix.l2_opNorm_mul _ Zᵀ
    _ ≤ (‖U‖ * ‖(Zᵀ * U).pinv‖) * ‖Zᵀ‖ :=
        mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul U _) (norm_nonneg Zᵀ)
    _ ≤ (1 * ‖(Zᵀ * U).pinv‖) * 1 :=
        mul_le_mul
          (mul_le_mul_of_nonneg_right (l2_opNorm_le_one_of_isQOrthonormal hU) (norm_nonneg _))
          (l2_opNorm_transpose_le_one_of_isQOrthonormal hZ) (norm_nonneg Zᵀ) (by positivity)
    _ = ‖(Zᵀ * U).pinv‖ := by ring

/-- Exact Euclidean operator norm identity `‖deimObliqProj U Z‖ = ‖(Zᵀ * U).pinv‖` when `U` and
`Z` have Euclidean-orthonormal columns. -/
theorem l2_opNorm_deimObliqProj_eq [DecidableEq n] [DecidableEq m] [DecidableEq s]
    {U : Matrix n m ℝ} {Z : Matrix n s ℝ}
    (hU : Matrix.IsQOrthonormal (1 : Matrix n n ℝ) U)
    (hZ : Matrix.IsQOrthonormal (1 : Matrix n n ℝ) Z) :
    ‖deimObliqProj U Z‖ = ‖(Zᵀ * U).pinv‖ := by
  refine le_antisymm (l2_opNorm_deimObliqProj_le hU hZ) ?_
  refine Matrix.l2_opNorm_le_of_forall_norm_toEuclideanLin_le (norm_nonneg _) fun y ↦ ?_
  have hactA : (Zᵀ * U).pinv.toEuclideanLin y = WithLp.toLp 2 ((Zᵀ * U).pinv *ᵥ y.ofLp) := rfl
  have hZtZ : Zᵀ * Z = 1 := by
    simpa only [Matrix.mul_one] using (Matrix.isQOrthonormal_def 1 Z).mp hZ
  have hPu : deimObliqProj U Z *ᵥ (Z *ᵥ y.ofLp) = U *ᵥ ((Zᵀ * U).pinv *ᵥ y.ofLp) := by
    rw [deimObliqProj_def, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc,
      Matrix.mul_assoc, hZtZ, Matrix.mul_one]
  rw [hactA, ← qNorm_one_eq_norm_toLp, ← qNorm_one_mulVec_eq hU, ← hPu]
  exact (qNorm_one_mulVec_le_l2OpNorm (deimObliqProj U Z) (Z *ᵥ y.ofLp)).trans_eq
    (by rw [qNorm_one_mulVec_eq hZ, qNorm_one_eq_norm_toLp])

private lemma deimObliqProj_ne_zero [Nonempty m] {U : Matrix n m ℝ}
    {Z : Matrix n s ℝ} (hZU : Function.Injective (Zᵀ * U).mulVec) :
    deimObliqProj U Z ≠ 0 := by
  classical
  intro h0
  have hU0 : U = 0 := by
    calc U = deimObliqProj U Z * U := (deimObliqProj_mul_left hZU).symm
      _ = 0 := by rw [h0, Matrix.zero_mul]
  obtain ⟨i⟩ := ‹Nonempty m›
  let e : m → ℝ := Pi.single i (1 : ℝ)
  have he : e ≠ 0 := fun h ↦ (one_ne_zero (α := ℝ)) (by simpa [e] using congr_fun h i)
  have hmul : (Zᵀ * U) *ᵥ e = (Zᵀ * U) *ᵥ 0 := by simp [hU0]
  exact he (hZU hmul)

/-- Szyld residual norm bound `‖1 - deimObliqProj U Z‖ ≤ ‖(Zᵀ * U).pinv‖` for nonempty `m` when
`U`, `Z` have Euclidean-orthonormal columns and `(Zᵀ * U).mulVec` is injective. -/
theorem l2_opNorm_one_sub_deimObliqProj_le [DecidableEq n] [DecidableEq m] [DecidableEq s]
    [Nonempty m] {U : Matrix n m ℝ} {Z : Matrix n s ℝ}
    (hU : Matrix.IsQOrthonormal (1 : Matrix n n ℝ) U)
    (hZ : Matrix.IsQOrthonormal (1 : Matrix n n ℝ) Z)
    (hZU : Function.Injective (Zᵀ * U).mulVec) :
    ‖1 - deimObliqProj U Z‖ ≤ ‖(Zᵀ * U).pinv‖ := by
  have hszyld := Matrix.qOpNorm_one_sub_le_of_isIdempotentElem
    (Matrix.PosDef.one (n := n) (R := ℝ))
    (deimObliqProj_mul_self U Z) (deimObliqProj_ne_zero hZU)
  simp_rw [qOpNorm_one_eq_l2_opNorm] at hszyld
  exact hszyld.trans (l2_opNorm_deimObliqProj_le hU hZ)

/-- `Fin`-indexed Szyld residual norm bound `‖1 - deimObliqProj U Z‖ ≤ ‖(Zᵀ * U).pinv‖` when
`1 ≤ m`. -/
theorem l2_opNorm_one_sub_deimObliqProj_fin_le {n m s : ℕ} (hm : 1 ≤ m)
    {U : Matrix (Fin n) (Fin m) ℝ} {Z : Matrix (Fin n) (Fin s) ℝ}
    (hU : Matrix.IsQOrthonormal (1 : Matrix (Fin n) (Fin n) ℝ) U)
    (hZ : Matrix.IsQOrthonormal (1 : Matrix (Fin n) (Fin n) ℝ) Z)
    (hZU : Function.Injective (Zᵀ * U).mulVec) :
    ‖1 - deimObliqProj U Z‖ ≤ ‖(Zᵀ * U).pinv‖ := by
  have _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  exact l2_opNorm_one_sub_deimObliqProj_le hU hZ hZU

/-- Oversampled DEIM projection error bound
`‖f - deimObliqProj U Z f‖_2 ≤ ‖(Zᵀ * U).pinv‖ * ‖(1 - U * Uᵀ) f‖_2`. -/
theorem qNorm_one_sub_deimObliqProj_le [DecidableEq n] [DecidableEq m] [DecidableEq s]
    [Nonempty m] {U : Matrix n m ℝ} {Z : Matrix n s ℝ}
    (hU : Matrix.IsQOrthonormal (1 : Matrix n n ℝ) U)
    (hZ : Matrix.IsQOrthonormal (1 : Matrix n n ℝ) Z)
    (hZU : Function.Injective (Zᵀ * U).mulVec) (f : n → ℝ) :
    Matrix.qNorm 1 (f - deimObliqProj U Z *ᵥ f) ≤
      ‖(Zᵀ * U).pinv‖ * Matrix.qNorm 1 ((1 - Matrix.qOrthProj 1 U) *ᵥ f) := by
  have hfac : f - deimObliqProj U Z *ᵥ f =
      (1 - deimObliqProj U Z) *ᵥ ((1 - Matrix.qOrthProj 1 U) *ᵥ f) := by
    rw [Matrix.mulVec_mulVec, one_sub_deimObliqProj_mul_one_sub_orth hZU,
      Matrix.sub_mulVec, Matrix.one_mulVec]
  rw [hfac]
  exact (qNorm_one_mulVec_le_l2OpNorm (1 - deimObliqProj U Z) _).trans
    (mul_le_mul_of_nonneg_right (l2_opNorm_one_sub_deimObliqProj_le hU hZ hZU)
      (Matrix.qNorm_nonneg 1 _))

end DeimObliqueProjector

end Papers.arxiv_2104_11404
