module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Monica Dessole, Fabio Marcuzzi, "Deviation
   Maximization for Rank-Revealing QR Factorizations", arXiv:2106.03138 (v1),
   https://arxiv.org/abs/2106.03138, DOI: https://doi.org/10.1007/s11075-022-01291-1. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_03138.DiagonalDominance
public import Papers.arxiv_2106_03138.SingularValueBounds

import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Subset Selection by Deviation Maximization

This module formalizes Section 2 (*Subset selection by Deviation Maximization*) and Section 4
(lines 666–693) of Monica Dessole and Fabio Marcuzzi, *"Deviation Maximization for Rank-Revealing
QR Factorizations"* (`arXiv:2106.03138v1`) under standard Lean axioms inside
`namespace Papers.arxiv_2106_03138`: cosine matrices and rescaling factorizations, the cosine
diagonal-dominance singular-value lower bound, greedy Deviation Maximization (`DM`) and its
`k_DM`-restricted variant, and a `3 × 4` rank-`3` rational witness for the punctured `k_max`
candidate-count off-by-one discrepancy.

## Main declarations

- `colNormDiag`, `colNormInvDiag`, `inv_colNormDiag_eq_colNormInvDiag`,
  `cosineMatrix`, `cosineMatrix_eq_transpose_mul_self`,
  `cosineMatrix_eq_inv_colNormDiag_mul`,
  `transpose_mul_self_eq_colNormDiag_mul_cosineMatrix`, `cosineMatrix_apply`,
  `isSymm_cosineMatrix`, `posSemidef_cosineMatrix`,
  `cosineMatrix_diag_of_ne_zero`, `abs_cosineMatrix_apply_le_one`,
  `cosineMatrix_apply_mem_Icc`, `cosineMatrix_submatrix`.
- `minSingularValue_transpose_mul_self`, `lemma_tau_gamma`,
  `minSingularValue_ge_of_cosineMatrix_sdd`,
  `rectMinSingularValue_ge_of_cosineMatrix_sdd`,
  `rectMinSingularValue_ge_of_cosineMatrix_sdd_fin`.
- `dmInitialPivot`, `dmCandidateFinset`, `dmPuncturedCandidateFinset`,
  `dmSelectedList`, `dmCount`, `dmSelectionEmb`, `dmSubmatrix`,
  `dmSubmatrix_satisfies_lemma_tau_gamma`,
  `dmSubmatrix_satisfies_lemma_tau_gamma_of_punctured`.
- `dmSelectedListCapped`, `dmCountCapped`, `dmSelectionEmbCapped`,
  `dmSubmatrixCapped`, `dmCountCapped_le_min`,
  `dmSubmatrixCapped_satisfies_lemma_tau_gamma`.
- `dmPuncturedWitness`, `counterexample_dm_punctured_delta_max`.

## Source correspondence

Anchored to Section 2 (lines 88–173) and Section 4 (lines 666–693) of `arXiv:2106.03138v1`:

- Definition 1 (`\label{eq:def_cosine_matrix}`, lines 91–100) and Section 4 factorizations
  (lines 668–678): `colNormDiag`, `colNormInvDiag`,
  `inv_colNormDiag_eq_colNormInvDiag`, `cosineMatrix`,
  `cosineMatrix_eq_transpose_mul_self`, `cosineMatrix_eq_inv_colNormDiag_mul`,
  `transpose_mul_self_eq_colNormDiag_mul_cosineMatrix`, `cosineMatrix_apply`,
  `isSymm_cosineMatrix`, `posSemidef_cosineMatrix`,
  `cosineMatrix_diag_of_ne_zero`, `abs_cosineMatrix_apply_le_one`,
  `cosineMatrix_apply_mem_Icc`, `cosineMatrix_submatrix`.
- Lemma 1 (`\label{lem:tau_gamma}`, lines 102–113):
  `colVec_ne_zero_of_isStrictlyRowDiagDominant_cosineMatrix`,
  `minSingularValue_transpose_mul_self`, `lemma_tau_gamma`,
  `minSingularValue_ge_of_cosineMatrix_sdd`,
  `rectMinSingularValue_ge_of_cosineMatrix_sdd`,
  `rectMinSingularValue_ge_of_cosineMatrix_sdd_fin`.
- Algorithm 1 (`\label{alg:DM}`, lines 117–165): `dmInitialPivot`,
  `dmCandidateFinset`, `dmPuncturedCandidateFinset`, `dmSelectedList`,
  `dmCount`, `dmCount_le_card_dmCandidateFinset`, `dmSelectionEmb`,
  `dmSubmatrix`, `dmSubmatrix_satisfies_lemma_tau_gamma`,
  `dmSubmatrix_satisfies_lemma_tau_gamma_of_punctured`, `dmPuncturedWitness`,
  `counterexample_dm_punctured_delta_max`.
- Section 4 `k_DM`-restricted candidate set (`\label{eq:candidate_set_limited_by_kDM}`,
  lines 680–685): `dmSelectedListCapped`, `dmCountCapped`,
  `dmSelectionEmbCapped`, `dmSubmatrixCapped`, `dmCountCapped_le_min`,
  `dmSubmatrixCapped_satisfies_lemma_tau_gamma`.

## Formalization Notes

One statement discrepancy in Section 2 of `arXiv:2106.03138v1` is recorded and repaired:

- **Algorithm 1 and eqs. (2)–(4) (`\label{alg:DM}`, lines 121–164)**:
  Step 2 and eq. (2) define $I = \{i : u_i \ge \tau \max \mathbf{u},\ i \neq j\}$ excluding the
  initial pivot $j$, and Step 3 sets $k_{\max} = \mathrm{card}(I)$, while line 146 writes
  $1 \le k \le k_{\max}$ and eq. (3) sets $\delta_{\max} = \tau^2 / (k_{\max} - 1)$. Since
  $J \subseteq \{j\} \cup I$, $J$ can reach size $\mathrm{card}(I) + 1$. On the $3 \times 4$
  rank-$3$ matrix `dmPuncturedWitness` with $\tau = 3 / 5$, column $0$ is the strictly
  unique column-norm maximizer, $\mathrm{card}(I) = 2$, and
  $\delta_{\mathrm{lit}} = (3 / 5)^2 / (2 - 1) = 9 / 25$ selects $k = 3 > 2$ columns with cosine
  dominance margin $\gamma = 11 / 25 < 16 / 25 = 1 - \tau^2$
  (`counterexample_dm_punctured_delta_max`). Using the unpunctured candidate count
  $\mathrm{card}(\{i : u_i \ge \tau \max \mathbf{u}\}) = \mathrm{card}(I) + 1$ (with no upper bound
  on $\delta$ needed when $\mathrm{card}(I) = 0$) restores both $k \le k_{\max}$
  (`dmCount_le_card_dmCandidateFinset`) and eq. (4)
  (`dmSubmatrix_satisfies_lemma_tau_gamma`,
  `dmSubmatrix_satisfies_lemma_tau_gamma_of_punctured`).
-/

public section

namespace Papers.arxiv_2106_03138

open Matrix
open scoped InnerProductSpace

/-! ### 1. Cosine Matrix and Section 4 Rescaling Factorizations -/

section CosineMatrix
section DiagDefs
variable {m k : Type*} [Fintype m] [DecidableEq k]

/-- Diagonal matrix `diag(‖colVec C j‖)` of Euclidean column norms of `C : Matrix m k ℝ`. -/
noncomputable def colNormDiag (C : Matrix m k ℝ) : Matrix k k ℝ := diagonal fun j ↦ ‖colVec C j‖
/-- Definitional expansion of `colNormDiag`. -/
theorem colNormDiag_def (C : Matrix m k ℝ) : colNormDiag C = diagonal fun j ↦ ‖colVec C j‖ := by
  rfl
@[simp, grind =] theorem colNormDiag_apply (C : Matrix m k ℝ) (i j : k) :
    colNormDiag C i j = if i = j then ‖colVec C i‖ else 0 := by rw [colNormDiag_def, diagonal_apply]
/-- `colNormDiag` is symmetric. -/
theorem isSymm_colNormDiag (C : Matrix m k ℝ) : (colNormDiag C).IsSymm := by
  rw [colNormDiag_def]; exact isSymm_diagonal _
@[simp] theorem transpose_colNormDiag (C : Matrix m k ℝ) : (colNormDiag C)ᵀ = colNormDiag C :=
  isSymm_colNormDiag C

/-- Diagonal matrix `diag(‖colVec C j‖⁻¹)` of inverse Euclidean column norms of `C`. -/
noncomputable def colNormInvDiag (C : Matrix m k ℝ) : Matrix k k ℝ :=
  diagonal fun j ↦ ‖colVec C j‖⁻¹
/-- Definitional expansion of `colNormInvDiag`. -/
theorem colNormInvDiag_def (C : Matrix m k ℝ) :
    colNormInvDiag C = diagonal fun j ↦ ‖colVec C j‖⁻¹ := by rfl
@[simp, grind =] theorem colNormInvDiag_apply (C : Matrix m k ℝ) (i j : k) :
    colNormInvDiag C i j = if i = j then ‖colVec C i‖⁻¹ else 0 := by
  rw [colNormInvDiag_def, diagonal_apply]
/-- `colNormInvDiag` is symmetric. -/
theorem isSymm_colNormInvDiag (C : Matrix m k ℝ) : (colNormInvDiag C).IsSymm := by
  rw [colNormInvDiag_def]; exact isSymm_diagonal _
@[simp] theorem transpose_colNormInvDiag (C : Matrix m k ℝ) :
    (colNormInvDiag C)ᵀ = colNormInvDiag C := isSymm_colNormInvDiag C
end DiagDefs

section CosineCore
variable {m k : Type*} [Fintype m] [Fintype k] [DecidableEq k]

/-- When every column of `C` is nonzero, `colNormDiag C * colNormInvDiag C = 1`. -/
theorem colNormDiag_mul_colNormInvDiag {C : Matrix m k ℝ} (hC : ∀ j, colVec C j ≠ 0) :
    colNormDiag C * colNormInvDiag C = 1 := by
  rw [colNormDiag_def, colNormInvDiag_def, diagonal_mul_diagonal, ← diagonal_one]
  congr 1; ext j; exact mul_inv_cancel₀ (norm_ne_zero_iff.mpr (hC j))
/-- When every column of `C` is nonzero, `colNormInvDiag C * colNormDiag C = 1`. -/
theorem colNormInvDiag_mul_colNormDiag {C : Matrix m k ℝ} (hC : ∀ j, colVec C j ≠ 0) :
    colNormInvDiag C * colNormDiag C = 1 := by
  rw [colNormInvDiag_def, colNormDiag_def, diagonal_mul_diagonal, ← diagonal_one]
  congr 1; ext j; exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hC j))
/-- When every column of `C` is nonzero, `colNormDiag C` is nonsingular (`IsUnit`). -/
theorem isUnit_colNormDiag {C : Matrix m k ℝ} (hC : ∀ j, colVec C j ≠ 0) :
    IsUnit (colNormDiag C) := by
  refine (colNormDiag C).isUnit_iff_isUnit_det.mpr (Ne.isUnit fun h0 ↦ ?_)
  have h1 : (colNormDiag C).det * (colNormInvDiag C).det = 1 := by
    rw [← det_mul, colNormDiag_mul_colNormInvDiag hC, det_one]
  rw [h0, zero_mul] at h1; exact zero_ne_one h1
/-- When every column of `C` is nonzero, `(colNormDiag C)⁻¹ = colNormInvDiag C`. -/
theorem inv_colNormDiag_eq_colNormInvDiag {C : Matrix m k ℝ} (hC : ∀ j, colVec C j ≠ 0) :
    (colNormDiag C)⁻¹ = colNormInvDiag C :=
  Matrix.inv_eq_right_inv (colNormDiag_mul_colNormInvDiag hC)

/-- The **cosine matrix** `Θ(C) = diag(‖c_j‖⁻¹) * (Cᵀ * C) * diag(‖c_j‖⁻¹)` associated to `C`. -/
noncomputable def cosineMatrix (C : Matrix m k ℝ) : Matrix k k ℝ :=
  colNormInvDiag C * (Cᵀ * C) * colNormInvDiag C
/-- Definitional expansion of `cosineMatrix`. -/
theorem cosineMatrix_def (C : Matrix m k ℝ) :
    cosineMatrix C = colNormInvDiag C * (Cᵀ * C) * colNormInvDiag C := by rfl
/-- **Normalized-column Gram factorization**: `cosineMatrix C = (C * D⁻¹)ᵀ * (C * D⁻¹)`. -/
theorem cosineMatrix_eq_transpose_mul_self (C : Matrix m k ℝ) :
    cosineMatrix C = (C * colNormInvDiag C)ᵀ * (C * colNormInvDiag C) := by
  rw [cosineMatrix_def, transpose_mul, transpose_colNormInvDiag]; simp only [Matrix.mul_assoc]
/-- **Inverse-diagonal Gram factorization** when every column of `C` is nonzero. -/
theorem cosineMatrix_eq_inv_colNormDiag_mul {C : Matrix m k ℝ} (hC : ∀ j, colVec C j ≠ 0) :
    cosineMatrix C = (colNormDiag C)⁻¹ * (Cᵀ * C) * (colNormDiag C)⁻¹ := by
  rw [cosineMatrix_def, inv_colNormDiag_eq_colNormInvDiag hC]
/-- **Gram rescaling recovery**: when every column is nonzero, `Cᵀ * C = D * Θ(C) * D`. -/
theorem transpose_mul_self_eq_colNormDiag_mul_cosineMatrix {C : Matrix m k ℝ}
    (hC : ∀ j, colVec C j ≠ 0) : Cᵀ * C = colNormDiag C * cosineMatrix C * colNormDiag C := by
  rw [cosineMatrix_def]
  calc Cᵀ * C = 1 * (Cᵀ * C) * 1 := by rw [Matrix.one_mul, Matrix.mul_one]
    _ = (colNormDiag C * colNormInvDiag C) * (Cᵀ * C) * (colNormInvDiag C * colNormDiag C) := by
        rw [colNormDiag_mul_colNormInvDiag hC, colNormInvDiag_mul_colNormDiag hC]
    _ = colNormDiag C * (colNormInvDiag C * (Cᵀ * C) * colNormInvDiag C) * colNormDiag C := by
        simp only [Matrix.mul_assoc]

/-- Entrywise cosine formula `Θ(C)_{i, j} = ⟪c_i, c_j⟫ / (‖c_i‖ * ‖c_j‖)`. -/
@[simp, grind =] theorem cosineMatrix_apply (C : Matrix m k ℝ) (i j : k) :
    cosineMatrix C i j = inner ℝ (colVec C i) (colVec C j) / (‖colVec C i‖ * ‖colVec C j‖) := by
  simp only [cosineMatrix_def, colNormInvDiag_def, mul_diagonal, diagonal_mul,
    ← inner_colVec_eq_dotProduct C i j, div_eq_mul_inv, mul_inv]; ring
/-- The cosine matrix `cosineMatrix C` is symmetric. -/
theorem isSymm_cosineMatrix (C : Matrix m k ℝ) : (cosineMatrix C).IsSymm := by
  rw [cosineMatrix_eq_transpose_mul_self]; exact isHermitian_transpose_mul_self _
@[simp] theorem transpose_cosineMatrix (C : Matrix m k ℝ) : (cosineMatrix C)ᵀ = cosineMatrix C :=
  isSymm_cosineMatrix C
/-- The cosine matrix `cosineMatrix C` is positive semidefinite. -/
theorem posSemidef_cosineMatrix (C : Matrix m k ℝ) : (cosineMatrix C).PosSemidef := by
  rw [cosineMatrix_eq_transpose_mul_self]
  simpa using posSemidef_conjTranspose_mul_self (C * colNormInvDiag C)
/-- Every nonzero column `i` of `C` has unit diagonal entry `cosineMatrix C i i = 1`. -/
theorem cosineMatrix_diag_of_ne_zero {C : Matrix m k ℝ} {i : k} (hi : colVec C i ≠ 0) :
    cosineMatrix C i i = 1 := by
  have hn : ‖colVec C i‖ ≠ 0 := norm_ne_zero_iff.mpr hi
  rw [cosineMatrix_apply, real_inner_self_eq_norm_sq, sq, div_self (mul_ne_zero hn hn)]
/-- Row dominance margin of `cosineMatrix C` at a nonzero column `i`. -/
theorem cosineMatrix_rowDomMargin_of_ne_zero {C : Matrix m k ℝ} {i : k} (hi : colVec C i ≠ 0) :
    (cosineMatrix C).rowDomMargin i = 1 - ∑ j ∈ Finset.univ.erase i, |cosineMatrix C i j| := by
  rw [rowDomMargin_def, offDiagRowSum_def, cosineMatrix_diag_of_ne_zero hi, norm_one]
  simp_rw [Real.norm_eq_abs]
/-- Cauchy–Schwarz bound `|cosineMatrix C i j| ≤ 1` for all column indices `i, j : k`. -/
theorem abs_cosineMatrix_apply_le_one (C : Matrix m k ℝ) (i j : k) : |cosineMatrix C i j| ≤ 1 := by
  rw [cosineMatrix_apply, abs_div]
  have hprod : 0 ≤ ‖colVec C i‖ * ‖colVec C j‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  rw [abs_of_nonneg hprod]
  rcases hprod.eq_or_lt with h0 | hpos
  · rw [← h0, div_zero]; exact zero_le_one
  · exact (div_le_one hpos).mpr (abs_real_inner_le_norm (colVec C i) (colVec C j))
/-- Every entry of `(cosineMatrix C)` lies in the closed interval `[-1, 1]`. -/
theorem cosineMatrix_apply_mem_Icc (C : Matrix m k ℝ) (i j : k) :
    -1 ≤ (cosineMatrix C) i j ∧ (cosineMatrix C) i j ≤ 1 :=
  abs_le.mp ((abs_cosineMatrix_apply_le_one C) i j)
end CosineCore

section CosineSubmatrix
variable {m k k' : Type*}

@[simp, grind =] theorem colVec_submatrix_id (C : Matrix m k ℝ) (f : k' → k) (p : k') :
    (colVec (C.submatrix id f)) p = (colVec C) (f p) := by ext r; simp [colVec_apply]
/-- Forming a column submatrix `C.submatrix id f` commutes with `cosineMatrix`. -/
@[simp] theorem cosineMatrix_submatrix [Fintype m] [Fintype k] [Fintype k']
    [DecidableEq k] [DecidableEq k'] (C : Matrix m k ℝ) (f : k' → k) :
    (cosineMatrix (C.submatrix id f)) = (cosineMatrix C).submatrix f f := by
  ext p q; simp [cosineMatrix_apply]
end CosineSubmatrix
end CosineMatrix

/-! ### 2. Singular-Value Lower Bound from Cosine Diagonal Dominance -/

section LemmaTauGamma
section GramSingularValues
variable {m k : Type*} [Fintype m] [Fintype k] [DecidableEq k]

/-- Strict row diagonal dominance of `(cosineMatrix C)` forces every column of `C` to be nonzero. -/
theorem colVec_ne_zero_of_isStrictlyRowDiagDominant_cosineMatrix
    {C : Matrix m k ℝ} (hSDD : (cosineMatrix C).IsStrictlyRowDiagDominant) (j : k) :
    (colVec C) j ≠ 0 := fun hj ↦ hSDD.diag_ne_zero j (by simp [cosineMatrix_apply, hj])

private lemma toEuclideanLin_transpose_mul_self_eq_adjoint_comp (C : Matrix m k ℝ) :
    (Cᵀ * C).toEuclideanLin = LinearMap.adjoint C.toEuclideanLin ∘ₗ C.toEuclideanLin := by
  let _ : DecidableEq m := Classical.decEq m; ext x
  have hmul : (Cᵀ * C).toEuclideanLin x = (Cᴴ).toEuclideanLin (C.toEuclideanLin x) := by
    apply WithLp.ofLp_injective 2; change (Cᵀ * C) *ᵥ x.ofLp = Cᴴ *ᵥ (C *ᵥ x.ofLp)
    rw [conjTranspose_eq_transpose_of_trivial, Matrix.mulVec_mulVec]
  rw [hmul, toEuclideanLin_conjTranspose_eq_adjoint]; rfl

@[scoped simp] theorem singularValues_toEuclideanLin_transpose_mul_self (C : Matrix m k ℝ) (i : ℕ) :
    (Cᵀ * C).toEuclideanLin.singularValues i = C.toEuclideanLin.singularValues i ^ 2 := by
  let _ : DecidableEq m := Classical.decEq m
  let T := C.toEuclideanLin; let G := (Cᵀ * C).toEuclideanLin
  have hG_eq : G = LinearMap.adjoint T ∘ₗ T := toEuclideanLin_transpose_mul_self_eq_adjoint_comp C
  have hG_adj : LinearMap.adjoint G = G := by
    have htr : (Cᵀ * C)ᴴ = Cᵀ * C := isHermitian_transpose_mul_self C
    rw [← toEuclideanLin_conjTranspose_eq_adjoint, htr]
  rcases lt_or_ge i (Fintype.card k) with hi | hi
  · have hfin : Module.finrank ℝ (EuclideanSpace ℝ k) = Fintype.card k := finrank_euclideanSpace
    let e := T.rightSingularBasis.reindex (finCongr hfin)
    let μ : Fin (Fintype.card k) → ℝ := fun j ↦ (T.singularValues j ^ 2) ^ 2
    have hμ_anti : Antitone μ := fun _ _ hab ↦
      pow_le_pow_left₀ (sq_nonneg _) (T.sq_singularValues_antitone hab) 2
    have heig : ∀ j : Fin (Fintype.card k), (LinearMap.adjoint G ∘ₗ G) (e j) = μ j • e j := by
      intro j; let j' := (finCongr hfin).symm j
      have hGe : G (e j) = (T.singularValues j ^ 2) • e j := by
        simpa [e, j', hG_eq] using T.adjoint_comp_self_rightSingularBasis j'
      rw [LinearMap.comp_apply, hG_adj, hGe, map_smul, hGe, smul_smul, ← sq]
    exact (sq_eq_sq₀ (G.singularValues_nonneg i) (sq_nonneg _)).mp
      (G.sq_singularValues_eq_of_adjoint_comp_self_eigenbasis e hμ_anti heig ⟨i, hi⟩)
  · have hge : Module.finrank ℝ (EuclideanSpace ℝ k) ≤ i := by rw [finrank_euclideanSpace]; exact hi
    rw [G.singularValues_of_finrank_le hge, T.singularValues_of_finrank_le hge,
      zero_pow two_ne_zero]

/-- The domain-minimum singular value of `Cᵀ * C` equals `C.minSingularValue ^ 2`. -/
@[scoped simp] theorem minSingularValue_transpose_mul_self (C : Matrix m k ℝ) :
    (Cᵀ * C).minSingularValue = C.minSingularValue ^ 2 := by
  rw [minSingularValue_def, minSingularValue_def, singularValues_toEuclideanLin_transpose_mul_self]
end GramSingularValues

section TauGammaBounds
variable {m k : Type*} [Fintype m] [Fintype k] [DecidableEq k] [Nonempty k]

/-- **Cosine diagonal-dominance singular-value theorem**: if column `j₀` of `C : Matrix m k ℝ`
attains `(maxColNorm C)`, every column satisfies `τ * ‖(colVec C) j₀‖ ≤ ‖(colVec C) j‖` (`0 < τ`),
and `(cosineMatrix C)` is strictly row diagonally dominant with minimum row margin `γ > 1 - τ ^ 2`,
then `Cᵀ * C` is strictly row diagonally dominant and positive definite, `C` has full column rank
`Fintype.card k ≤ Fintype.card m`, and both `C.minSingularValue` and `(rectMinSingularValue C)` are
at least `Real.sqrt (γ + τ ^ 2 - 1) * ‖(colVec C) j₀‖`. -/
theorem lemma_tau_gamma {C : Matrix m k ℝ} {j₀ : k} {τ : ℝ}
    (hj₀ : ‖(colVec C) j₀‖ = (maxColNorm C)) (hτ : 0 < τ)
    (hcol : ∀ j : k, τ * ‖(colVec C) j₀‖ ≤ ‖(colVec C) j‖)
    (hSDD : (cosineMatrix C).IsStrictlyRowDiagDominant)
    (hγ : 1 - τ ^ 2 < Finset.univ.inf' Finset.univ_nonempty (cosineMatrix C).rowDomMargin) :
    ((Cᵀ * C).IsStrictlyRowDiagDominant ∧ (Cᵀ * C).PosDef) ∧
      (C.rank = Fintype.card k ∧ Fintype.card k ≤ Fintype.card m) ∧
      Real.sqrt (Finset.univ.inf' Finset.univ_nonempty (cosineMatrix C).rowDomMargin + τ ^ 2 - 1) *
        ‖(colVec C) j₀‖ ≤ C.minSingularValue ∧
      Real.sqrt (Finset.univ.inf' Finset.univ_nonempty (cosineMatrix C).rowDomMargin + τ ^ 2 - 1) *
        ‖(colVec C) j₀‖ ≤ (rectMinSingularValue C) := by
  let γ := Finset.univ.inf' Finset.univ_nonempty (cosineMatrix C).rowDomMargin
  have hne := colVec_ne_zero_of_isStrictlyRowDiagDominant_cosineMatrix hSDD
  have hdiag1 : ∀ i : k, (cosineMatrix C) i i = 1 := fun i ↦ cosineMatrix_diag_of_ne_zero (hne i)
  have hj₀_pos : 0 < ‖(colVec C) j₀‖ := norm_pos_iff.mpr (hne j₀)
  have hgap_pos : 0 < γ + τ ^ 2 - 1 := by linarith
  let d : k → ℝ := fun j ↦ ‖(colVec C) j‖
  have hdBar : (Finset.univ.sup' Finset.univ_nonempty fun j ↦ |d j|) = ‖(colVec C) j₀‖ := by
    rw [show (fun j : k ↦ |d j|) = d from funext fun j ↦ abs_norm ((colVec C) j),
      ← (maxColNorm_eq_sup' C), hj₀]
  have hd_lb : ∀ j : k, τ * (Finset.univ.sup' Finset.univ_nonempty fun i ↦ |d i|) ≤ |d j| := by
    intro j; rw [hdBar, abs_norm]; exact hcol j
  have hnormGap : (normalizedRowDomGap (cosineMatrix C)) = γ :=
    normalizedRowDomGap_eq_inf'_rowDomMargin_of_diag_one hdiag1
  have hGram_eq : Cᵀ * C = diagonal d * (cosineMatrix C) * diagonal d := by
    rw [← colNormDiag_def]; exact transpose_mul_self_eq_colNormDiag_mul_cosineMatrix hne
  have hGram_margin : ∀ i : k, (γ + τ ^ 2 - 1) * ‖(colVec C) j₀‖ ^ 2 ≤ (Cᵀ * C).rowDomMargin i := by
    intro i; have hres := rowDomMargin_diagonal_mul_diagonal_ge hSDD hτ hd_lb i
    rwa [← hGram_eq, hdBar, hdiag1 i, abs_one, mul_one, hnormGap, mul_comm] at hres
  have hGram_SDD : (Cᵀ * C).IsStrictlyRowDiagDominant :=
    isStrictlyRowDiagDominant_iff_rowDomMargin_pos.mpr fun i ↦
      (mul_pos hgap_pos (sq_pos_of_pos hj₀_pos)).trans_le (hGram_margin i)
  have hGram_H : (Cᵀ * C).IsHermitian := isHermitian_transpose_mul_self C
  have hGram_PD : (Cᵀ * C).PosDef :=
    hGram_H.posDef_of_isStrictlyRowDiagDominant (fun i ↦ by
      change 0 ≤ (Cᵀ * C) i i
      rw [← (inner_colVec_eq_dotProduct C) i i, real_inner_self_eq_norm_sq]; exact sq_nonneg _)
      hGram_SDD
  have hGram_sv : (γ + τ ^ 2 - 1) * ‖(colVec C) j₀‖ ^ 2 ≤ C.minSingularValue ^ 2 := by
    rw [← minSingularValue_transpose_mul_self]
    exact le_minSingularValue_of_isSymm_of_le_rowDomMargin hGram_H hGram_margin
  have hmin_ge : Real.sqrt (γ + τ ^ 2 - 1) * ‖(colVec C) j₀‖ ≤ C.minSingularValue :=
    (sq_le_sq₀ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) C.minSingularValue_nonneg).mp
      (by rwa [mul_pow, Real.sq_sqrt hgap_pos.le])
  have hinj : Function.Injective C.toEuclideanLin :=
    (C.minSingularValue_pos_iff.mp
      ((mul_pos (Real.sqrt_pos.mpr hgap_pos) hj₀_pos).trans_le hmin_ge)).2
  have hrank : C.rank = Fintype.card k := by
    rw [Matrix.rank_eq_finrank_range_toEuclideanLin C, LinearMap.finrank_range_of_inj hinj,
      finrank_euclideanSpace]
  have hcard : Fintype.card k ≤ Fintype.card m := by
    have hle := Submodule.finrank_le (LinearMap.range C.toEuclideanLin)
    rwa [LinearMap.finrank_range_of_inj hinj, finrank_euclideanSpace, finrank_euclideanSpace] at hle
  exact ⟨⟨hGram_SDD, hGram_PD⟩, ⟨hrank, hcard⟩, hmin_ge,
    (rectMinSingularValue_eq_minSingularValue_of_card_le (A := C) hcard).symm ▸ hmin_ge⟩

/-- Domain-minimum singular-value lower bound from cosine diagonal dominance. -/
theorem minSingularValue_ge_of_cosineMatrix_sdd {C : Matrix m k ℝ} {j₀ : k} {τ : ℝ}
    (hj₀ : ‖(colVec C) j₀‖ = (maxColNorm C)) (hτ : 0 < τ)
    (hcol : ∀ j : k, τ * ‖(colVec C) j₀‖ ≤ ‖(colVec C) j‖)
    (hSDD : (cosineMatrix C).IsStrictlyRowDiagDominant)
    (hγ : 1 - τ ^ 2 < Finset.univ.inf' Finset.univ_nonempty (cosineMatrix C).rowDomMargin) :
    Real.sqrt (Finset.univ.inf' Finset.univ_nonempty (cosineMatrix C).rowDomMargin + τ ^ 2 - 1) *
      ‖(colVec C) j₀‖ ≤ C.minSingularValue := (lemma_tau_gamma hj₀ hτ hcol hSDD hγ).2.2.1
/-- Rectangular minimum singular-value lower bound from cosine diagonal dominance. -/
theorem rectMinSingularValue_ge_of_cosineMatrix_sdd {C : Matrix m k ℝ} {j₀ : k} {τ : ℝ}
    (hj₀ : ‖(colVec C) j₀‖ = (maxColNorm C)) (hτ : 0 < τ)
    (hcol : ∀ j : k, τ * ‖(colVec C) j₀‖ ≤ ‖(colVec C) j‖)
    (hSDD : (cosineMatrix C).IsStrictlyRowDiagDominant)
    (hγ : 1 - τ ^ 2 < Finset.univ.inf' Finset.univ_nonempty (cosineMatrix C).rowDomMargin) :
    Real.sqrt (Finset.univ.inf' Finset.univ_nonempty (cosineMatrix C).rowDomMargin + τ ^ 2 - 1) *
      ‖(colVec C) j₀‖ ≤ (rectMinSingularValue C) := (lemma_tau_gamma hj₀ hτ hcol hSDD hγ).2.2.2
end TauGammaBounds

/-- First-column `Fin`-indexed specialization of `rectMinSingularValue_ge_of_cosineMatrix_sdd`. -/
theorem rectMinSingularValue_ge_of_cosineMatrix_sdd_fin {m k : ℕ}
    {C : Matrix (Fin m) (Fin (k + 1)) ℝ} {τ : ℝ} (h0 : ‖(colVec C) 0‖ = (maxColNorm C)) (hτ : 0 < τ)
    (hcol : ∀ j : Fin (k + 1), τ * ‖(colVec C) 0‖ ≤ ‖(colVec C) j‖)
    (hSDD : (cosineMatrix C).IsStrictlyRowDiagDominant)
    (hγ : 1 - τ ^ 2 < Finset.univ.inf' Finset.univ_nonempty (cosineMatrix C).rowDomMargin) :
    Real.sqrt (Finset.univ.inf' Finset.univ_nonempty (cosineMatrix C).rowDomMargin + τ ^ 2 - 1) *
      ‖(colVec C) 0‖ ≤ (rectMinSingularValue C) :=
  rectMinSingularValue_ge_of_cosineMatrix_sdd h0 hτ hcol hSDD hγ
end LemmaTauGamma

/-! ### 3. Deviation Maximization Subset Selection and `k_DM`-Capped Variant -/

section DeviationMaximization
attribute [local instance 10] Classical.propDecidable
variable {m n : ℕ}

private lemma maximizer_finset_nonempty (A : Matrix (Fin m) (Fin n) ℝ) (hn : 0 < n) :
    (Finset.univ.filter fun j : Fin n ↦ ‖(colVec A) j‖ = (maxColNorm A)).Nonempty := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  obtain ⟨j, hj⟩ := (exists_norm_colVec_eq_maxColNorm A)
  exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩

/-- Deterministic initial pivot: least `j : Fin n` attaining `‖(colVec A) j‖ = (maxColNorm A)`. -/
noncomputable def dmInitialPivot (A : Matrix (Fin m) (Fin n) ℝ) (hn : 0 < n) : Fin n :=
  (Finset.univ.filter fun j : Fin n ↦ ‖(colVec A) j‖ = (maxColNorm A)).min'
    (maximizer_finset_nonempty A hn)
/-- Characterization of `dmInitialPivot` as `Finset.min'` of column-norm maximizers. -/
theorem dmInitialPivot_def (A : Matrix (Fin m) (Fin n) ℝ) (hn : 0 < n) :
    ∃ hne : (Finset.univ.filter fun j : Fin n ↦ ‖(colVec A) j‖ = (maxColNorm A)).Nonempty,
      dmInitialPivot A hn =
        (Finset.univ.filter fun j : Fin n ↦ ‖(colVec A) j‖ = (maxColNorm A)).min' hne :=
  ⟨maximizer_finset_nonempty A hn, rfl⟩
@[simp] theorem norm_colVec_dmInitialPivot (A : Matrix (Fin m) (Fin n) ℝ) (hn : 0 < n) :
    ‖(colVec A) (dmInitialPivot A hn)‖ = (maxColNorm A) :=
  (Finset.mem_filter.mp (Finset.min'_mem _ (maximizer_finset_nonempty A hn))).2
/-- `dmInitialPivot A hn` is at most every column index attaining `(maxColNorm A)`. -/
theorem dmInitialPivot_le {A : Matrix (Fin m) (Fin n) ℝ} {hn : 0 < n} {j : Fin n}
    (hj : ‖(colVec A) j‖ = (maxColNorm A)) : dmInitialPivot A hn ≤ j :=
  Finset.min'_le _ j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)
/-- If `j₀` is the strictly unique column-norm maximizer of `A`, `dmInitialPivot A hn = j₀`. -/
theorem dmInitialPivot_eq_of_forall_lt {A : Matrix (Fin m) (Fin n) ℝ} {hn : 0 < n} {j₀ : Fin n}
    (h : ∀ j ≠ j₀, ‖(colVec A) j‖ < ‖(colVec A) j₀‖) : dmInitialPivot A hn = j₀ := by
  by_contra hne; have hlt := h _ hne; rw [norm_colVec_dmInitialPivot] at hlt
  exact hlt.not_ge ((norm_colVec_le_maxColNorm A) j₀)

/-- Unpunctured candidate column index set `{i : Fin n | τ * (maxColNorm A) ≤ ‖(colVec A) i‖}`. -/
noncomputable def dmCandidateFinset (A : Matrix (Fin m) (Fin n) ℝ) (τ : ℝ) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ τ * (maxColNorm A) ≤ ‖(colVec A) i‖
/-- Definitional expansion of `dmCandidateFinset`. -/
theorem dmCandidateFinset_def (A : Matrix (Fin m) (Fin n) ℝ) (τ : ℝ) :
    dmCandidateFinset A τ = Finset.univ.filter fun i ↦ τ * (maxColNorm A) ≤ ‖(colVec A) i‖ := by rfl
@[simp, grind =] theorem mem_dmCandidateFinset {A : Matrix (Fin m) (Fin n) ℝ} {τ : ℝ} {i : Fin n} :
    i ∈ dmCandidateFinset A τ ↔ τ * maxColNorm A ≤ ‖colVec A i‖ := by simp [dmCandidateFinset_def]
/-- When `τ ≤ 1`, `dmInitialPivot A hn` belongs to `dmCandidateFinset A τ`. -/
theorem dmInitialPivot_mem_dmCandidateFinset {A : Matrix (Fin m) (Fin n) ℝ} (hn : 0 < n)
    {τ : ℝ} (hτ1 : τ ≤ 1) : dmInitialPivot A hn ∈ dmCandidateFinset A τ := by
  rw [mem_dmCandidateFinset, norm_colVec_dmInitialPivot]; nlinarith [(maxColNorm_nonneg A)]

/-- Punctured candidate column index set `(dmCandidateFinset A τ).erase (dmInitialPivot A hn)`. -/
noncomputable def dmPuncturedCandidateFinset (A : Matrix (Fin m) (Fin n) ℝ) (hn : 0 < n)
    (τ : ℝ) : Finset (Fin n) := (dmCandidateFinset A τ).erase (dmInitialPivot A hn)
/-- Definitional expansion of `dmPuncturedCandidateFinset`. -/
theorem dmPuncturedCandidateFinset_def (A : Matrix (Fin m) (Fin n) ℝ) (hn : 0 < n) (τ : ℝ) :
    dmPuncturedCandidateFinset A hn τ =
      (dmCandidateFinset A τ).erase (dmInitialPivot A hn) := by rfl
@[simp, grind =] theorem mem_dmPuncturedCandidateFinset {A : Matrix (Fin m) (Fin n) ℝ} {hn : 0 < n}
    {τ : ℝ} {i : Fin n} : i ∈ dmPuncturedCandidateFinset A hn τ ↔
      i ≠ dmInitialPivot A hn ∧ τ * (maxColNorm A) ≤ ‖(colVec A) i‖ := by
  rw [dmPuncturedCandidateFinset_def, Finset.mem_erase, mem_dmCandidateFinset]
/-- When `τ ≤ 1`, `dmCandidateFinset A τ` has one more element than the punctured set. -/
theorem card_dmCandidateFinset_eq_succ_punctured (A : Matrix (Fin m) (Fin n) ℝ) (hn : 0 < n)
    {τ : ℝ} (hτ1 : τ ≤ 1) :
    (dmCandidateFinset A τ).card = (dmPuncturedCandidateFinset A hn τ).card + 1 :=
  (Finset.card_erase_add_one (dmInitialPivot_mem_dmCandidateFinset hn hτ1)).symm

private lemma foldl_dm_prefix (A : Matrix (Fin m) (Fin n) ℝ) (δ : ℝ) :
    ∀ (L J : List (Fin n)),
      J <+: L.foldl (fun J i ↦ if ∀ j ∈ J, |(cosineMatrix A) i j| < δ then J ++ [i] else J) J
  | [], J => List.prefix_refl J
  | i :: L, J => by
    simp only [List.foldl_cons]; split_ifs
    · exact (List.prefix_append J [i]).trans (foldl_dm_prefix A δ L (J ++ [i]))
    · exact foldl_dm_prefix A δ L J

private lemma foldl_dm_length_le (A : Matrix (Fin m) (Fin n) ℝ) (δ : ℝ) :
    ∀ (L J : List (Fin n)),
      (L.foldl (fun J i ↦ if ∀ j ∈ J, |(cosineMatrix A) i j| < δ then J ++ [i] else J) J).length ≤
        J.length + L.length
  | [], _ => by simp
  | i :: L, J => by
    simp only [List.foldl_cons, List.length_cons]; split_ifs
    · exact (foldl_dm_length_le A δ L (J ++ [i])).trans (by simp [Nat.add_assoc, Nat.add_comm 1])
    · exact (foldl_dm_length_le A δ L J).trans (by omega)

private lemma foldl_dm_mem_or (A : Matrix (Fin m) (Fin n) ℝ) (δ : ℝ) :
    ∀ (L J : List (Fin n)) {x : Fin n},
      x ∈ L.foldl (fun J i ↦ if ∀ j ∈ J, |(cosineMatrix A) i j| < δ then J ++ [i] else J) J →
        x ∈ J ∨ x ∈ L
  | [], _, _, hx => Or.inl hx
  | i :: L, J, _, hx => by
    simp only [List.foldl_cons] at hx; split_ifs at hx
    · rcases foldl_dm_mem_or A δ L (J ++ [i]) hx with hJi | hL
      · exact (List.mem_append.mp hJi).imp_right fun hi ↦
          List.mem_cons.mpr (Or.inl (List.mem_singleton.mp hi))
      · exact Or.inr (List.mem_cons_of_mem i hL)
    · exact (foldl_dm_mem_or A δ L J hx).imp_right (List.mem_cons_of_mem i)

private lemma foldl_dm_nodup (A : Matrix (Fin m) (Fin n) ℝ) (δ : ℝ) :
    ∀ (L J : List (Fin n)), L.Nodup → J.Nodup → (∀ x ∈ J, x ∉ L) →
      (L.foldl (fun J i ↦ if ∀ j ∈ J, |(cosineMatrix A) i j| < δ then J ++ [i] else J) J).Nodup
  | [], _, _, hJ, _ => hJ
  | i :: L, J, hL, hJ, hdisj => by
    obtain ⟨_, hL_nd⟩ := List.nodup_cons.mp hL
    have hiJ : i ∉ J := fun hiJ ↦ hdisj i hiJ List.mem_cons_self
    have hdisj' : ∀ x ∈ J, x ∉ L := fun x hx hxL ↦ hdisj x hx (List.mem_cons_of_mem i hxL)
    simp only [List.foldl_cons]; split_ifs
    · refine foldl_dm_nodup A δ L (J ++ [i]) hL_nd
        (hJ.append (List.nodup_singleton i) fun x hxJ hxi ↦
          hiJ (List.mem_singleton.mp hxi ▸ hxJ)) fun x hx ↦
        (List.mem_append.mp hx).elim (hdisj' x) fun hxi ↦ List.mem_singleton.mp hxi ▸ ‹_›
    · exact foldl_dm_nodup A δ L J hL_nd hJ hdisj'

private lemma foldl_dm_pairwise (A : Matrix (Fin m) (Fin n) ℝ) (δ : ℝ) :
    ∀ (L J : List (Fin n)), J.Pairwise (fun x y ↦ |(cosineMatrix A) x y| < δ) →
      (L.foldl (fun J i ↦ if ∀ j ∈ J, |(cosineMatrix A) i j| < δ then J ++ [i] else J) J).Pairwise
        (fun x y ↦ |(cosineMatrix A) x y| < δ)
  | [], _, hJ => hJ
  | i :: L, J, hJ => by
    simp only [List.foldl_cons]; split_ifs with hcond
    · refine foldl_dm_pairwise A δ L (J ++ [i]) (List.pairwise_append.mpr ⟨hJ,
        List.pairwise_singleton _ i, fun x hx y hy ↦ ?_⟩)
      rw [List.mem_singleton.mp hy, (isSymm_cosineMatrix A).apply i x]; exact hcond x hx
    · exact foldl_dm_pairwise A δ L J hJ

private lemma abs_cosine_getElem_lt_of_pairwise {A : Matrix (Fin m) (Fin n) ℝ} {δ : ℝ}
    {J : List (Fin n)} (hpair : J.Pairwise (fun x y ↦ |(cosineMatrix A) x y| < δ))
    {p q : Fin J.length} (hpq : p ≠ q) : |(cosineMatrix A) J[p.1] J[q.1]| < δ := by
  rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hpq) with hlt | hgt
  · exact List.pairwise_iff_getElem.mp hpair p.1 q.1 p.2 q.2 hlt
  · rw [(isSymm_cosineMatrix A).apply J[q.1] J[p.1]]
    exact List.pairwise_iff_getElem.mp hpair q.1 p.1 q.2 p.2 hgt

private lemma submatrix_satisfies_lemma_tau_gamma_of_props {k M : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {hn : 0 < n} {τ δ : ℝ}
    (emb : Fin k ↪ Fin n) (hk_pos : 1 ≤ k) (h0 : emb ⟨0, hk_pos⟩ = dmInitialPivot A hn)
    (hcand : ∀ p : Fin k, emb p ∈ dmCandidateFinset A τ)
    (hcos : ∀ p q : Fin k, p ≠ q → |(cosineMatrix A) (emb p) (emb q)| < δ)
    (hkM : k ≤ M) (hA : A ≠ 0) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1)
    (hδ : M ≤ 1 ∨ δ ≤ τ ^ 2 / ((M : ℝ) - 1)) :
    let C := A.submatrix id emb; let hne : Nonempty (Fin k) := ⟨⟨0, hk_pos⟩⟩
    let γ := Finset.univ.inf' (@Finset.univ_nonempty _ _ hne) (cosineMatrix C).rowDomMargin
    ((cosineMatrix C).IsStrictlyRowDiagDominant ∧ 1 - τ ^ 2 < γ) ∧
      (C.rank = k ∧ k ≤ m) ∧ 0 < Real.sqrt (γ + τ ^ 2 - 1) * (maxColNorm A) ∧
      Real.sqrt (γ + τ ^ 2 - 1) * (maxColNorm A) ≤ C.minSingularValue ∧
      Real.sqrt (γ + τ ^ 2 - 1) * (maxColNorm A) ≤ (rectMinSingularValue C) := by
  intro C hne γ; let p₀ : Fin k := ⟨0, hk_pos⟩
  have hmax_pos : 0 < (maxColNorm A) :=
    lt_of_le_of_ne (maxColNorm_nonneg A) (Ne.symm (mt (maxColNorm_eq_zero_iff (A := A)).mp hA))
  have hp₀_norm : ‖(colVec C) p₀‖ = (maxColNorm A) := by
    rw [colVec_submatrix_id, h0, norm_colVec_dmInitialPivot]
  have hC_max : (maxColNorm C) = (maxColNorm A) :=
    le_antisymm ((maxColNorm_le_iff (maxColNorm_nonneg A)).mpr fun p ↦ by
      rw [colVec_submatrix_id]; exact (norm_colVec_le_maxColNorm A) (emb p))
      (hp₀_norm ▸ (norm_colVec_le_maxColNorm C) p₀)
  have hcol_lb : ∀ p : Fin k, τ * ‖(colVec C) p₀‖ ≤ ‖(colVec C) p‖ := fun p ↦ by
    rw [hp₀_norm, colVec_submatrix_id]; exact mem_dmCandidateFinset.mp (hcand p)
  have hcol_ne : ∀ p : Fin k, (colVec C) p ≠ 0 := fun p ↦
    norm_ne_zero_iff.mp ((mul_pos hτ0 hmax_pos).trans_le (hp₀_norm ▸ hcol_lb p)).ne'
  have hoff_lt : ∀ p : Fin k, (cosineMatrix C).offDiagRowSum p < τ ^ 2 := by
    intro p; rcases eq_or_lt_of_le hk_pos with hk1 | hk2
    · have hempty : Finset.univ.erase p = ∅ := by
        ext q; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.notMem_empty,
          iff_false, not_not]; exact Fin.ext (by omega)
      rw [offDiagRowSum_def, hempty, Finset.sum_empty]; exact sq_pos_of_pos hτ0
    · have hM2 : 2 ≤ M := hk2.trans_le hkM
      have hδ_le : δ ≤ τ ^ 2 / ((M : ℝ) - 1) := hδ.resolve_left (by omega)
      obtain ⟨q₀, hq₀_ne⟩ : ∃ q₀ : Fin k, q₀ ≠ p :=
        if hp0 : p.1 = 0 then ⟨⟨1, hk2⟩, fun h ↦ by have h1 : 1 = p.1 := congrArg Fin.val h; omega⟩
        else ⟨⟨0, hk_pos⟩, fun h ↦ hp0 (congrArg Fin.val h).symm⟩
      have hne_erase : (Finset.univ.erase p).Nonempty :=
        ⟨q₀, Finset.mem_erase.mpr ⟨hq₀_ne, Finset.mem_univ q₀⟩⟩
      have hterm_lt : ∀ q ∈ Finset.univ.erase p, ‖(cosineMatrix C) p q‖ < δ := fun q hq ↦ by
        rw [cosineMatrix_submatrix, submatrix_apply, Real.norm_eq_abs]
        exact hcos p q (Finset.ne_of_mem_erase hq).symm
      have hδ_pos : 0 < δ :=
        (norm_nonneg _).trans_lt (hterm_lt q₀ (Finset.mem_erase.mpr ⟨hq₀_ne, Finset.mem_univ q₀⟩))
      have hsum_lt : (cosineMatrix C).offDiagRowSum p < ((k - 1 : ℕ) : ℝ) * δ := by
        rw [offDiagRowSum_def]
        refine (Finset.sum_lt_sum_of_nonempty hne_erase hterm_lt).trans_eq ?_
        rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ p), Finset.card_fin,
          nsmul_eq_mul]
      have hkM_real : ((k - 1 : ℕ) : ℝ) ≤ (M : ℝ) - 1 := by
        rw [Nat.cast_sub hk_pos, Nat.cast_one]
        have : (k : ℝ) ≤ (M : ℝ) := by exact_mod_cast hkM
        linarith
      have hM1_pos : 0 < (M : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM2
        linarith
      calc (cosineMatrix C).offDiagRowSum p < ((k - 1 : ℕ) : ℝ) * δ := hsum_lt
        _ ≤ ((M : ℝ) - 1) * δ := mul_le_mul_of_nonneg_right hkM_real hδ_pos.le
        _ ≤ ((M : ℝ) - 1) * (τ ^ 2 / ((M : ℝ) - 1)) :=
            mul_le_mul_of_nonneg_left hδ_le hM1_pos.le
        _ = τ ^ 2 := mul_div_cancel₀ _ hM1_pos.ne'
  have hmargin_gt : ∀ p : Fin k, 1 - τ ^ 2 < (cosineMatrix C).rowDomMargin p := fun p ↦ by
    rw [rowDomMargin_def, cosineMatrix_diag_of_ne_zero (hcol_ne p), norm_one]; linarith [hoff_lt p]
  have hSDD : (cosineMatrix C).IsStrictlyRowDiagDominant :=
    isStrictlyRowDiagDominant_iff_rowDomMargin_pos.mpr fun p ↦ by nlinarith [hmargin_gt p]
  have hγ_gt : 1 - τ ^ 2 < γ := (Finset.lt_inf'_iff _).mpr fun p _ ↦ hmargin_gt p
  obtain ⟨-, ⟨hrank, hcard⟩, hmin, hrect⟩ :=
    @lemma_tau_gamma _ _ _ _ _ hne C p₀ τ (hp₀_norm.trans hC_max.symm) hτ0 hcol_lb hSDD hγ_gt
  rw [Fintype.card_fin] at hrank hcard; rw [Fintype.card_fin] at hcard; rw [hp₀_norm] at hmin hrect
  exact ⟨⟨hSDD, hγ_gt⟩, ⟨hrank, hcard⟩,
    mul_pos (Real.sqrt_pos.mpr (by linarith)) hmax_pos, hmin, hrect⟩

/-- Greedy column index list selected by Deviation Maximization. -/
noncomputable def dmSelectedList (A : Matrix (Fin m) (Fin n) ℝ) (hn : 0 < n) (τ δ : ℝ) :
    List (Fin n) :=
  ((dmPuncturedCandidateFinset A hn τ).sort (· ≤ ·)).foldl
    (fun J i ↦ if ∀ j ∈ J, |(cosineMatrix A) i j| < δ then J ++ [i] else J) [dmInitialPivot A hn]
/-- Definitional expansion of `dmSelectedList`. -/
theorem dmSelectedList_def (A : Matrix (Fin m) (Fin n) ℝ) (hn : 0 < n) (τ δ : ℝ) :
    dmSelectedList A hn τ δ = ((dmPuncturedCandidateFinset A hn τ).sort (· ≤ ·)).foldl
      (fun J i ↦ if ∀ j ∈ J, |(cosineMatrix A) i j| < δ then J ++ [i] else J)
      [dmInitialPivot A hn] := by rfl
/-- Number of columns `k = (dmSelectedList A hn τ δ).length` selected by Deviation Maximization. -/
noncomputable def dmCount (A : Matrix (Fin m) (Fin n) ℝ) (hn : 0 < n) (τ δ : ℝ) : ℕ :=
  (dmSelectedList A hn τ δ).length
/-- Definitional expansion of `dmCount`. -/
theorem dmCount_def (A : Matrix (Fin m) (Fin n) ℝ) (hn : 0 < n) (τ δ : ℝ) :
    dmCount A hn τ δ = (dmSelectedList A hn τ δ).length := by rfl
/-- Deviation Maximization always selects at least one column (`1 ≤ dmCount A hn τ δ`). -/
theorem dmCount_pos (A : Matrix (Fin m) (Fin n) ℝ) (hn : 0 < n) (τ δ : ℝ) :
    1 ≤ dmCount A hn τ δ := by
  rw [dmCount_def, dmSelectedList_def]
  exact (foldl_dm_prefix A δ _ [dmInitialPivot A hn]).length_le
/-- `dmSelectedList A hn τ δ` has no duplicate column indices. -/
theorem nodup_dmSelectedList (A : Matrix (Fin m) (Fin n) ℝ) (hn : 0 < n) (τ δ : ℝ) :
    (dmSelectedList A hn τ δ).Nodup :=
  foldl_dm_nodup A δ _ [dmInitialPivot A hn] (Finset.sort_nodup _ _) (List.nodup_singleton _)
    fun _ hx hxL ↦ ((mem_dmPuncturedCandidateFinset.mp ((Finset.mem_sort _).mp hxL)).1
      (List.mem_singleton.mp hx)).elim
/-- When `τ ≤ 1`, every index in `dmSelectedList A hn τ δ` belongs to `dmCandidateFinset A τ`. -/
theorem dmSelectedList_subset_dmCandidateFinset {A : Matrix (Fin m) (Fin n) ℝ} (hn : 0 < n)
    {τ : ℝ} (hτ1 : τ ≤ 1) (δ : ℝ) {i : Fin n} (hi : i ∈ dmSelectedList A hn τ δ) :
    i ∈ dmCandidateFinset A τ :=
  (foldl_dm_mem_or A δ _ [dmInitialPivot A hn] hi).elim
    (fun h ↦ List.mem_singleton.mp h ▸ dmInitialPivot_mem_dmCandidateFinset hn hτ1)
    fun h ↦ mem_dmCandidateFinset.mpr ((mem_dmPuncturedCandidateFinset.mp
      ((Finset.mem_sort _).mp h)).2)
/-- When `τ ≤ 1`, `dmCount A hn τ δ ≤ (dmCandidateFinset A τ).card`. -/
theorem dmCount_le_card_dmCandidateFinset {A : Matrix (Fin m) (Fin n) ℝ} (hn : 0 < n)
    {τ : ℝ} (hτ1 : τ ≤ 1) (δ : ℝ) : dmCount A hn τ δ ≤ (dmCandidateFinset A τ).card := by
  rw [dmCount_def, dmSelectedList_def, card_dmCandidateFinset_eq_succ_punctured A hn hτ1]
  have hle := foldl_dm_length_le A δ ((dmPuncturedCandidateFinset A hn τ).sort (· ≤ ·))
    [dmInitialPivot A hn]
  rw [List.length_singleton, Finset.length_sort] at hle; omega
/-- Deviation Maximization never selects more columns than the column count `n` of `A`. -/
theorem dmCount_le_cols (A : Matrix (Fin m) (Fin n) ℝ) (hn : 0 < n) (τ δ : ℝ) :
    dmCount A hn τ δ ≤ n := by
  simpa only [dmCount_def, Fintype.card_fin] using (nodup_dmSelectedList A hn τ δ).length_le_card

/-- Embedding `Fin (dmCount A hn τ δ) ↪ Fin n` enumerating `dmSelectedList A hn τ δ`. -/
noncomputable def dmSelectionEmb (A : Matrix (Fin m) (Fin n) ℝ) (hn : 0 < n) (τ δ : ℝ) :
    Fin (dmCount A hn τ δ) ↪ Fin n where
  toFun p := (dmSelectedList A hn τ δ)[p.1]'(by rw [← dmCount_def]; exact p.2)
  inj' _ _ hpq := Fin.ext ((nodup_dmSelectedList A hn τ δ).getElem_inj_iff.mp hpq)
/-- Definitional expansion of `dmSelectionEmb`. -/
theorem dmSelectionEmb_def (A : Matrix (Fin m) (Fin n) ℝ) (hn : 0 < n) (τ δ : ℝ) :
    (dmSelectionEmb A hn τ δ : Fin (dmCount A hn τ δ) → Fin n) =
      fun p ↦ (dmSelectedList A hn τ δ)[p.1]'(by rw [← dmCount_def]; exact p.2) := by rfl
@[simp, grind =] theorem dmSelectionEmb_apply (A : Matrix (Fin m) (Fin n) ℝ) (hn : 0 < n)
    (τ δ : ℝ) (p : Fin (dmCount A hn τ δ)) : dmSelectionEmb A hn τ δ p =
      (dmSelectedList A hn τ δ)[p.1]'(by rw [← dmCount_def]; exact p.2) := by rfl
/-- The leading index selected by `dmSelectionEmb` is `dmInitialPivot`. -/
theorem dmSelectionEmb_zero (A : Matrix (Fin m) (Fin n) ℝ) (hn : 0 < n) (τ δ : ℝ) :
    dmSelectionEmb A hn τ δ ⟨0, dmCount_pos A hn τ δ⟩ = dmInitialPivot A hn := by
  obtain ⟨tail, hEq⟩ : [dmInitialPivot A hn] <+: dmSelectedList A hn τ δ :=
    foldl_dm_prefix A δ _ [dmInitialPivot A hn]
  rw [dmSelectionEmb_apply]; simp [← hEq]

/-- Submatrix `A.submatrix id (dmSelectionEmb A hn τ δ)` selected by Deviation Maximization. -/
noncomputable def dmSubmatrix (A : Matrix (Fin m) (Fin n) ℝ) (hn : 0 < n) (τ δ : ℝ) :
    Matrix (Fin m) (Fin (dmCount A hn τ δ)) ℝ := A.submatrix id (dmSelectionEmb A hn τ δ)
/-- Definitional expansion of `dmSubmatrix`. -/
theorem dmSubmatrix_def (A : Matrix (Fin m) (Fin n) ℝ) (hn : 0 < n) (τ δ : ℝ) :
    dmSubmatrix A hn τ δ = A.submatrix id (dmSelectionEmb A hn τ δ) := by rfl
@[simp, grind =] theorem dmSubmatrix_apply (A : Matrix (Fin m) (Fin n) ℝ) (hn : 0 < n)
    (τ δ : ℝ) (r : Fin m) (p : Fin (dmCount A hn τ δ)) :
    dmSubmatrix A hn τ δ r p = A r (dmSelectionEmb A hn τ δ p) := by rfl
@[simp] theorem norm_colVec_dmSubmatrix_zero (A : Matrix (Fin m) (Fin n) ℝ) (hn : 0 < n)
    (τ δ : ℝ) : ‖(colVec (dmSubmatrix A hn τ δ)) ⟨0, dmCount_pos A hn τ δ⟩‖ = (maxColNorm A) := by
  rw [dmSubmatrix_def, colVec_submatrix_id, dmSelectionEmb_zero, norm_colVec_dmInitialPivot]
@[simp] theorem maxColNorm_dmSubmatrix (A : Matrix (Fin m) (Fin n) ℝ) (hn : 0 < n) (τ δ : ℝ) :
    (maxColNorm (dmSubmatrix A hn τ δ)) = (maxColNorm A) :=
  le_antisymm ((maxColNorm_le_iff (maxColNorm_nonneg A)).mpr fun _ ↦ by
    rw [dmSubmatrix_def, colVec_submatrix_id]; exact (norm_colVec_le_maxColNorm A) _)
    (norm_colVec_dmSubmatrix_zero A hn τ δ ▸ (norm_colVec_le_maxColNorm (dmSubmatrix A hn τ δ)) _)
/-- When `τ ≤ 1`, every column of `dmSubmatrix A hn τ δ` has norm at least `τ * (maxColNorm A)`. -/
theorem norm_colVec_dmSubmatrix_ge {A : Matrix (Fin m) (Fin n) ℝ} (hn : 0 < n)
    {τ : ℝ} (hτ1 : τ ≤ 1) (δ : ℝ) (p : Fin (dmCount A hn τ δ)) :
    τ * (maxColNorm A) ≤ ‖(colVec (dmSubmatrix A hn τ δ)) p‖ := by
  rw [dmSubmatrix_def, colVec_submatrix_id, ← mem_dmCandidateFinset]
  exact dmSelectedList_subset_dmCandidateFinset hn hτ1 δ (List.getElem_mem _)
/-- Every off-diagonal entry of `(cosineMatrix (dmSubmatrix A hn τ δ))` has magnitude `< δ`. -/
theorem abs_cosineMatrix_dmSubmatrix_lt (A : Matrix (Fin m) (Fin n) ℝ) (hn : 0 < n) (τ δ : ℝ)
    {p q : Fin (dmCount A hn τ δ)} (hpq : p ≠ q) :
    |(cosineMatrix (dmSubmatrix A hn τ δ)) p q| < δ := by
  rw [dmSubmatrix_def, cosineMatrix_submatrix, submatrix_apply, dmSelectionEmb_apply,
    dmSelectionEmb_apply]
  have hpair : (dmSelectedList A hn τ δ).Pairwise (fun x y ↦ |(cosineMatrix A) x y| < δ) :=
    foldl_dm_pairwise A δ _ [dmInitialPivot A hn] (List.pairwise_singleton _ _)
  let p' : Fin (dmSelectedList A hn τ δ).length := ⟨p.1, by rw [← dmCount_def]; exact p.2⟩
  let q' : Fin (dmSelectedList A hn τ δ).length := ⟨q.1, by rw [← dmCount_def]; exact q.2⟩
  exact abs_cosine_getElem_lt_of_pairwise hpair fun h ↦ hpq (Fin.ext (congrArg Fin.val h))

/-- **Deviation Maximization singular-value theorem (unpunctured candidate bound)**: if `A ≠ 0`,
`0 < τ ≤ 1`, and `(dmCandidateFinset A τ).card ≤ 1 ∨ δ ≤ τ ^ 2 / (card - 1)`, then
`C = dmSubmatrix A hn τ δ` has strictly diagonally dominant cosine matrix with margin `γ > 1 - τ^2`,
full column rank `dmCount A hn τ δ ≤ m`, and
`0 < Real.sqrt (γ + τ ^ 2 - 1) * (maxColNorm A) ≤ (rectMinSingularValue C)`. -/
theorem dmSubmatrix_satisfies_lemma_tau_gamma {A : Matrix (Fin m) (Fin n) ℝ} (hn : 0 < n)
    {τ δ : ℝ} (hA : A ≠ 0) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1)
    (hδ : (dmCandidateFinset A τ).card ≤ 1 ∨
      δ ≤ τ ^ 2 / (((dmCandidateFinset A τ).card : ℝ) - 1)) :
    let C := dmSubmatrix A hn τ δ; let hne : Nonempty (Fin (dmCount A hn τ δ)) :=
      ⟨⟨0, dmCount_pos A hn τ δ⟩⟩
    let γ := Finset.univ.inf' (@Finset.univ_nonempty _ _ hne) (cosineMatrix C).rowDomMargin
    ((cosineMatrix C).IsStrictlyRowDiagDominant ∧ 1 - τ ^ 2 < γ) ∧
      (C.rank = dmCount A hn τ δ ∧ dmCount A hn τ δ ≤ m) ∧
      0 < Real.sqrt (γ + τ ^ 2 - 1) * (maxColNorm A) ∧
      Real.sqrt (γ + τ ^ 2 - 1) * (maxColNorm A) ≤ C.minSingularValue ∧
      Real.sqrt (γ + τ ^ 2 - 1) * (maxColNorm A) ≤ (rectMinSingularValue C) :=
  submatrix_satisfies_lemma_tau_gamma_of_props (dmSelectionEmb A hn τ δ) (dmCount_pos A hn τ δ)
    (dmSelectionEmb_zero A hn τ δ)
    (fun _ ↦ dmSelectedList_subset_dmCandidateFinset hn hτ1 δ (List.getElem_mem _))
    (fun p q hpq ↦ by
      have h := abs_cosineMatrix_dmSubmatrix_lt A hn τ δ hpq
      rwa [dmSubmatrix_def, cosineMatrix_submatrix, submatrix_apply] at h)
    (dmCount_le_card_dmCandidateFinset hn hτ1 δ) hA hτ0 hτ1 hδ

/-- **Deviation Maximization singular-value theorem (punctured candidate form)**: equivalent
formulation in terms of `(dmPuncturedCandidateFinset A hn τ).card`. -/
theorem dmSubmatrix_satisfies_lemma_tau_gamma_of_punctured {A : Matrix (Fin m) (Fin n) ℝ}
    (hn : 0 < n) {τ δ : ℝ} (hA : A ≠ 0) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1)
    (hδ : (dmPuncturedCandidateFinset A hn τ).card = 0 ∨
      δ ≤ τ ^ 2 / ((dmPuncturedCandidateFinset A hn τ).card : ℝ)) :
    let C := dmSubmatrix A hn τ δ; let hne : Nonempty (Fin (dmCount A hn τ δ)) :=
      ⟨⟨0, dmCount_pos A hn τ δ⟩⟩
    let γ := Finset.univ.inf' (@Finset.univ_nonempty _ _ hne) (cosineMatrix C).rowDomMargin
    ((cosineMatrix C).IsStrictlyRowDiagDominant ∧ 1 - τ ^ 2 < γ) ∧
      (C.rank = dmCount A hn τ δ ∧ dmCount A hn τ δ ≤ m) ∧
      0 < Real.sqrt (γ + τ ^ 2 - 1) * (maxColNorm A) ∧
      Real.sqrt (γ + τ ^ 2 - 1) * (maxColNorm A) ≤ C.minSingularValue ∧
      Real.sqrt (γ + τ ^ 2 - 1) * (maxColNorm A) ≤ (rectMinSingularValue C) := by
  have hcard := card_dmCandidateFinset_eq_succ_punctured A hn hτ1
  refine dmSubmatrix_satisfies_lemma_tau_gamma hn hA hτ0 hτ1 ?_
  rcases hδ with h0 | hle
  · left; omega
  · right; rw [hcard]; push_cast; simpa using hle

/-- Block-size-capped greedy column index list inspecting at most `min k_max kDM` candidates. -/
noncomputable def dmSelectedListCapped (A : Matrix (Fin m) (Fin n) ℝ) (hn : 0 < n)
    (τ δ : ℝ) (kDM : ℕ) : List (Fin n) :=
  (((dmPuncturedCandidateFinset A hn τ).sort (· ≤ ·)).take (kDM - 1)).foldl
    (fun J i ↦ if ∀ j ∈ J, |(cosineMatrix A) i j| < δ then J ++ [i] else J) [dmInitialPivot A hn]
/-- Definitional expansion of `dmSelectedListCapped`. -/
theorem dmSelectedListCapped_def (A : Matrix (Fin m) (Fin n) ℝ) (hn : 0 < n) (τ δ : ℝ) (kDM : ℕ) :
    dmSelectedListCapped A hn τ δ kDM =
      (((dmPuncturedCandidateFinset A hn τ).sort (· ≤ ·)).take (kDM - 1)).foldl
        (fun J i ↦ if ∀ j ∈ J, |(cosineMatrix A) i j| < δ then J ++ [i] else J)
        [dmInitialPivot A hn] := by rfl
/-- Number of columns selected by `k_DM`-capped Deviation Maximization. -/
noncomputable def dmCountCapped (A : Matrix (Fin m) (Fin n) ℝ) (hn : 0 < n)
    (τ δ : ℝ) (kDM : ℕ) : ℕ := (dmSelectedListCapped A hn τ δ kDM).length
/-- Definitional expansion of `dmCountCapped`. -/
theorem dmCountCapped_def (A : Matrix (Fin m) (Fin n) ℝ) (hn : 0 < n) (τ δ : ℝ) (kDM : ℕ) :
    dmCountCapped A hn τ δ kDM = (dmSelectedListCapped A hn τ δ kDM).length := by rfl
/-- `k_DM`-capped Deviation Maximization always selects at least one column. -/
theorem dmCountCapped_pos (A : Matrix (Fin m) (Fin n) ℝ) (hn : 0 < n) (τ δ : ℝ) (kDM : ℕ) :
    1 ≤ dmCountCapped A hn τ δ kDM := by
  rw [dmCountCapped_def, dmSelectedListCapped_def]
  exact (foldl_dm_prefix A δ _ [dmInitialPivot A hn]).length_le
/-- `dmSelectedListCapped A hn τ δ kDM` has no duplicate column indices. -/
theorem nodup_dmSelectedListCapped (A : Matrix (Fin m) (Fin n) ℝ) (hn : 0 < n)
    (τ δ : ℝ) (kDM : ℕ) : (dmSelectedListCapped A hn τ δ kDM).Nodup :=
  foldl_dm_nodup A δ _ [dmInitialPivot A hn] ((Finset.sort_nodup _ _).take)
    (List.nodup_singleton _) fun _ hx hxL ↦ ((mem_dmPuncturedCandidateFinset.mp
      ((Finset.mem_sort _).mp (List.mem_of_mem_take hxL))).1 (List.mem_singleton.mp hx)).elim
/-- When `τ ≤ 1`, every index in `dmSelectedListCapped` lies in `dmCandidateFinset A τ`. -/
theorem dmSelectedListCapped_subset_dmCandidateFinset {A : Matrix (Fin m) (Fin n) ℝ}
    (hn : 0 < n) {τ : ℝ} (hτ1 : τ ≤ 1) (δ : ℝ) (kDM : ℕ) {i : Fin n}
    (hi : i ∈ dmSelectedListCapped A hn τ δ kDM) : i ∈ dmCandidateFinset A τ :=
  (foldl_dm_mem_or A δ _ [dmInitialPivot A hn] hi).elim
    (fun h ↦ List.mem_singleton.mp h ▸ dmInitialPivot_mem_dmCandidateFinset hn hτ1)
    fun h ↦ mem_dmCandidateFinset.mpr ((mem_dmPuncturedCandidateFinset.mp
      ((Finset.mem_sort _).mp (List.mem_of_mem_take h))).2)
/-- For `τ ≤ 1` and `1 ≤ kDM`, `dmCountCapped ≤ min (dmCandidateFinset A τ).card kDM`. -/
theorem dmCountCapped_le_min {A : Matrix (Fin m) (Fin n) ℝ} (hn : 0 < n)
    {τ : ℝ} (hτ1 : τ ≤ 1) (δ : ℝ) {kDM : ℕ} (hkDM : 1 ≤ kDM) :
    dmCountCapped A hn τ δ kDM ≤ min (dmCandidateFinset A τ).card kDM := by
  rw [dmCountCapped_def, dmSelectedListCapped_def,
    card_dmCandidateFinset_eq_succ_punctured A hn hτ1]
  have hle := foldl_dm_length_le A δ
    (((dmPuncturedCandidateFinset A hn τ).sort (· ≤ ·)).take (kDM - 1)) [dmInitialPivot A hn]
  rw [List.length_singleton, List.length_take, Finset.length_sort] at hle; omega

/-- Embedding `Fin (dmCountCapped A hn τ δ kDM) ↪ Fin n` enumerating `dmSelectedListCapped`. -/
noncomputable def dmSelectionEmbCapped (A : Matrix (Fin m) (Fin n) ℝ) (hn : 0 < n)
    (τ δ : ℝ) (kDM : ℕ) : Fin (dmCountCapped A hn τ δ kDM) ↪ Fin n where
  toFun p := (dmSelectedListCapped A hn τ δ kDM)[p.1]'(by rw [← dmCountCapped_def]; exact p.2)
  inj' _ _ hpq := Fin.ext ((nodup_dmSelectedListCapped A hn τ δ kDM).getElem_inj_iff.mp hpq)
/-- Definitional expansion of `dmSelectionEmbCapped`. -/
theorem dmSelectionEmbCapped_def (A : Matrix (Fin m) (Fin n) ℝ) (hn : 0 < n) (τ δ : ℝ) (kDM : ℕ) :
    (dmSelectionEmbCapped A hn τ δ kDM : Fin (dmCountCapped A hn τ δ kDM) → Fin n) =
      fun p ↦ (dmSelectedListCapped A hn τ δ kDM)[p.1]'(by rw [← dmCountCapped_def]; exact p.2) :=
  by rfl
@[simp, grind =] theorem dmSelectionEmbCapped_apply (A : Matrix (Fin m) (Fin n) ℝ) (hn : 0 < n)
    (τ δ : ℝ) (kDM : ℕ) (p : Fin (dmCountCapped A hn τ δ kDM)) :
    dmSelectionEmbCapped A hn τ δ kDM p =
      (dmSelectedListCapped A hn τ δ kDM)[p.1]'(by rw [← dmCountCapped_def]; exact p.2) := by rfl
/-- The leading index selected by `dmSelectionEmbCapped` is `dmInitialPivot`. -/
theorem dmSelectionEmbCapped_zero (A : Matrix (Fin m) (Fin n) ℝ) (hn : 0 < n)
    (τ δ : ℝ) (kDM : ℕ) :
    dmSelectionEmbCapped A hn τ δ kDM ⟨0, dmCountCapped_pos A hn τ δ kDM⟩ =
      dmInitialPivot A hn := by
  obtain ⟨tail, hEq⟩ : [dmInitialPivot A hn] <+: dmSelectedListCapped A hn τ δ kDM :=
    foldl_dm_prefix A δ _ [dmInitialPivot A hn]
  rw [dmSelectionEmbCapped_apply]; simp [← hEq]

/-- Submatrix `A.submatrix id (dmSelectionEmbCapped A hn τ δ kDM)` of `k_DM`-capped DM. -/
noncomputable def dmSubmatrixCapped (A : Matrix (Fin m) (Fin n) ℝ) (hn : 0 < n)
    (τ δ : ℝ) (kDM : ℕ) : Matrix (Fin m) (Fin (dmCountCapped A hn τ δ kDM)) ℝ :=
  A.submatrix id (dmSelectionEmbCapped A hn τ δ kDM)
/-- Definitional expansion of `dmSubmatrixCapped`. -/
theorem dmSubmatrixCapped_def (A : Matrix (Fin m) (Fin n) ℝ) (hn : 0 < n) (τ δ : ℝ) (kDM : ℕ) :
    dmSubmatrixCapped A hn τ δ kDM = A.submatrix id (dmSelectionEmbCapped A hn τ δ kDM) := by rfl
@[simp, grind =] theorem dmSubmatrixCapped_apply (A : Matrix (Fin m) (Fin n) ℝ) (hn : 0 < n)
    (τ δ : ℝ) (kDM : ℕ) (r : Fin m) (p : Fin (dmCountCapped A hn τ δ kDM)) :
    dmSubmatrixCapped A hn τ δ kDM r p = A r (dmSelectionEmbCapped A hn τ δ kDM p) := by rfl
@[simp] theorem norm_colVec_dmSubmatrixCapped_zero (A : Matrix (Fin m) (Fin n) ℝ) (hn : 0 < n)
    (τ δ : ℝ) (kDM : ℕ) :
    ‖(colVec (dmSubmatrixCapped A hn τ δ kDM)) ⟨0, dmCountCapped_pos A hn τ δ kDM⟩‖ =
      (maxColNorm A) := by
  rw [dmSubmatrixCapped_def, colVec_submatrix_id, dmSelectionEmbCapped_zero,
    norm_colVec_dmInitialPivot]
@[simp] theorem maxColNorm_dmSubmatrixCapped (A : Matrix (Fin m) (Fin n) ℝ) (hn : 0 < n)
    (τ δ : ℝ) (kDM : ℕ) : (maxColNorm (dmSubmatrixCapped A hn τ δ kDM)) = (maxColNorm A) :=
  le_antisymm ((maxColNorm_le_iff (maxColNorm_nonneg A)).mpr fun _ ↦ by
    rw [dmSubmatrixCapped_def, colVec_submatrix_id]; exact (norm_colVec_le_maxColNorm A) _)
    (norm_colVec_dmSubmatrixCapped_zero A hn τ δ kDM ▸
      (norm_colVec_le_maxColNorm (dmSubmatrixCapped A hn τ δ kDM)) _)
/-- When `τ ≤ 1`, every column of `dmSubmatrixCapped` has norm at least `τ * (maxColNorm A)`. -/
theorem norm_colVec_dmSubmatrixCapped_ge {A : Matrix (Fin m) (Fin n) ℝ} (hn : 0 < n)
    {τ : ℝ} (hτ1 : τ ≤ 1) (δ : ℝ) (kDM : ℕ) (p : Fin (dmCountCapped A hn τ δ kDM)) :
    τ * (maxColNorm A) ≤ ‖(colVec (dmSubmatrixCapped A hn τ δ kDM)) p‖ := by
  rw [dmSubmatrixCapped_def, colVec_submatrix_id, ← mem_dmCandidateFinset]
  exact dmSelectedListCapped_subset_dmCandidateFinset hn hτ1 δ kDM (List.getElem_mem _)
/-- Off-diagonal entries of `cosineMatrix (dmSubmatrixCapped A hn τ δ kDM)` have magnitude `< δ`. -/
theorem abs_cosineMatrix_dmSubmatrixCapped_lt (A : Matrix (Fin m) (Fin n) ℝ) (hn : 0 < n)
    (τ δ : ℝ) (kDM : ℕ) {p q : Fin (dmCountCapped A hn τ δ kDM)} (hpq : p ≠ q) :
    |(cosineMatrix (dmSubmatrixCapped A hn τ δ kDM)) p q| < δ := by
  rw [dmSubmatrixCapped_def, cosineMatrix_submatrix, submatrix_apply,
    dmSelectionEmbCapped_apply, dmSelectionEmbCapped_apply]
  have hpair : (dmSelectedListCapped A hn τ δ kDM).Pairwise
      (fun x y ↦ |(cosineMatrix A) x y| < δ) :=
    foldl_dm_pairwise A δ _ [dmInitialPivot A hn] (List.pairwise_singleton _ _)
  let p' : Fin (dmSelectedListCapped A hn τ δ kDM).length :=
    ⟨p.1, by rw [← dmCountCapped_def]; exact p.2⟩
  let q' : Fin (dmSelectedListCapped A hn τ δ kDM).length :=
    ⟨q.1, by rw [← dmCountCapped_def]; exact q.2⟩
  exact abs_cosine_getElem_lt_of_pairwise hpair fun h ↦ hpq (Fin.ext (congrArg Fin.val h))

/-- **`k_DM`-capped Deviation Maximization singular-value theorem**: if `A ≠ 0`, `0 < τ ≤ 1`,
`1 ≤ kDM`, and `min card kDM ≤ 1 ∨ δ ≤ τ ^ 2 / (min card kDM - 1)`, then
`C = dmSubmatrixCapped A hn τ δ kDM` satisfies strict cosine diagonal dominance with margin
`γ > 1 - τ ^ 2`, full column rank `C.rank = dmCountCapped A hn τ δ kDM ≤ m`, and
`0 < Real.sqrt (γ + τ ^ 2 - 1) * (maxColNorm A) ≤ (rectMinSingularValue C)`. -/
theorem dmSubmatrixCapped_satisfies_lemma_tau_gamma {A : Matrix (Fin m) (Fin n) ℝ} (hn : 0 < n)
    {τ δ : ℝ} {kDM : ℕ} (hA : A ≠ 0) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (hkDM : 1 ≤ kDM)
    (hδ : min (dmCandidateFinset A τ).card kDM ≤ 1 ∨
      δ ≤ τ ^ 2 / (((min (dmCandidateFinset A τ).card kDM : ℕ) : ℝ) - 1)) :
    let C := dmSubmatrixCapped A hn τ δ kDM
    let hne : Nonempty (Fin (dmCountCapped A hn τ δ kDM)) :=
      ⟨⟨0, dmCountCapped_pos A hn τ δ kDM⟩⟩
    let γ := Finset.univ.inf' (@Finset.univ_nonempty _ _ hne) (cosineMatrix C).rowDomMargin
    ((cosineMatrix C).IsStrictlyRowDiagDominant ∧ 1 - τ ^ 2 < γ) ∧
      (C.rank = dmCountCapped A hn τ δ kDM ∧ dmCountCapped A hn τ δ kDM ≤ m) ∧
      0 < Real.sqrt (γ + τ ^ 2 - 1) * (maxColNorm A) ∧
      Real.sqrt (γ + τ ^ 2 - 1) * (maxColNorm A) ≤ C.minSingularValue ∧
      Real.sqrt (γ + τ ^ 2 - 1) * (maxColNorm A) ≤ (rectMinSingularValue C) :=
  submatrix_satisfies_lemma_tau_gamma_of_props (dmSelectionEmbCapped A hn τ δ kDM)
    (dmCountCapped_pos A hn τ δ kDM) (dmSelectionEmbCapped_zero A hn τ δ kDM)
    (fun _ ↦ dmSelectedListCapped_subset_dmCandidateFinset hn hτ1 δ kDM (List.getElem_mem _))
    (fun p q hpq ↦ by
      have h := abs_cosineMatrix_dmSubmatrixCapped_lt A hn τ δ kDM hpq
      rwa [dmSubmatrixCapped_def, cosineMatrix_submatrix, submatrix_apply] at h)
    (dmCountCapped_le_min hn hτ1 δ hkDM) hA hτ0 hτ1 hδ

end DeviationMaximization

/-! ### 4. Counterexample to Punctured Candidate-Cardinality Threshold -/

section Counterexample

/-- Explicit `3 × 4` rank-`3` rational witness demonstrating that using the punctured candidate
cardinality `k_max = (dmPuncturedCandidateFinset A hn τ).card` in `δ_max = τ ^ 2 / (k_max - 1)`
can select `k = 3 > k_max` columns and produce cosine row-dominance margin `γ < 1 - τ ^ 2`. -/
noncomputable def dmPuncturedWitness : Matrix (Fin 3) (Fin 4) ℝ :=
  Matrix.of ![![1, 28 / 125, 28 / 125, 0], ![0, 96 / 125, 0, 0], ![0, 0, 96 / 125, 0]]
/-- Definitional expansion of `dmPuncturedWitness`. -/
theorem dmPuncturedWitness_def : dmPuncturedWitness = Matrix.of ![![(1 : ℝ), 28 / 125, 28 / 125, 0],
    ![0, 96 / 125, 0, 0], ![0, 0, 96 / 125, 0]] := by rfl
@[simp, grind =] theorem dmPuncturedWitness_apply (i : Fin 3) (j : Fin 4) :
    dmPuncturedWitness i j = ![![(1 : ℝ), 28 / 125, 28 / 125, 0],
      ![0, 96 / 125, 0, 0], ![0, 0, 96 / 125, 0]] i j := by rfl

private lemma norm_colVec_dmPuncturedWitness :
    ‖(colVec dmPuncturedWitness) 0‖ = 1 ∧ ‖(colVec dmPuncturedWitness) 1‖ = 4 / 5 ∧
      ‖(colVec dmPuncturedWitness) 2‖ = 4 / 5 ∧ ‖(colVec dmPuncturedWitness) 3‖ = 0 := by
  have hsq (j : Fin 4) (c : ℝ) (hc : 0 ≤ c)
      (h : ∑ i : Fin 3, (dmPuncturedWitness i j) ^ 2 = c ^ 2) :
      ‖(colVec dmPuncturedWitness) j‖ = c :=
    (sq_eq_sq₀ (norm_nonneg _) hc).mp (((norm_colVec_sq dmPuncturedWitness) j).trans h)
  refine ⟨hsq 0 1 zero_le_one ?_, hsq 1 (4 / 5) (by norm_num) ?_,
    hsq 2 (4 / 5) (by norm_num) ?_, hsq 3 0 le_rfl ?_⟩ <;> (rw [Fin.sum_univ_three]; norm_num)

private lemma cosineMatrix_dmPuncturedWitness_entries :
    cosineMatrix dmPuncturedWitness 1 0 = 7 / 25 ∧ cosineMatrix dmPuncturedWitness 2 0 = 7 / 25 ∧
      cosineMatrix dmPuncturedWitness 2 1 = 49 / 625 := by
  obtain ⟨h0, h1, h2, -⟩ := norm_colVec_dmPuncturedWitness
  refine ⟨?_, ?_, ?_⟩
  · rw [cosineMatrix_apply, h1, h0, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
  · rw [cosineMatrix_apply, h2, h0, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
  · rw [cosineMatrix_apply, h2, h1, PiLp.inner_apply, Fin.sum_univ_three]; norm_num

/-- **Counterexample to punctured `k_max` candidate-cardinality threshold**: on
`dmPuncturedWitness` of rank `3 < 4` with `τ = 3 / 5`, column `0` is the strictly unique
column-norm maximizer, `(dmPuncturedCandidateFinset dmPuncturedWitness hn (3 / 5)).card = 2`, and
setting `δ_lit = (3 / 5) ^ 2 / (2 - 1) = 9 / 25` yields `dmCount = 3 > 2` and cosine row-dominance
margin `γ = 11 / 25 < 16 / 25 = 1 - (3 / 5) ^ 2`. -/
theorem counterexample_dm_punctured_delta_max :
    let hn : 0 < 4 := Nat.zero_lt_succ 3; let τ : ℝ := 3 / 5
    let δ_lit : ℝ := τ ^ 2 / ((2 : ℝ) - 1); let C := dmSubmatrix dmPuncturedWitness hn τ δ_lit
    let hne : Nonempty (Fin (dmCount dmPuncturedWitness hn τ δ_lit)) :=
      ⟨⟨0, dmCount_pos dmPuncturedWitness hn τ δ_lit⟩⟩
    let γ := Finset.univ.inf' (@Finset.univ_nonempty _ _ hne) (cosineMatrix C).rowDomMargin
    dmPuncturedWitness.rank = 3 ∧
      (∀ j : Fin 4, j ≠ 0 → ‖(colVec dmPuncturedWitness) j‖ < ‖(colVec dmPuncturedWitness) 0‖) ∧
      (dmPuncturedCandidateFinset dmPuncturedWitness hn τ).card = 2 ∧
      dmCount dmPuncturedWitness hn τ δ_lit = 3 ∧ γ = 11 / 25 ∧ γ < 1 - τ ^ 2 := by
  intro hn τ δ_lit C hne γ
  obtain ⟨h0, h1, h2, h3⟩ := norm_colVec_dmPuncturedWitness
  obtain ⟨hc10, hc20, hc21⟩ := cosineMatrix_dmPuncturedWitness_entries
  have huniq : ∀ j : Fin 4, j ≠ 0 →
      ‖(colVec dmPuncturedWitness) j‖ < ‖(colVec dmPuncturedWitness) 0‖ := by
    intro j hj; fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hj ⊢
    · exact False.elim (hj rfl)
    · rw [h1, h0]; norm_num
    · rw [h2, h0]; norm_num
    · rw [h3, h0]; norm_num
  have hmax : (maxColNorm dmPuncturedWitness) = 1 := le_antisymm
    ((maxColNorm_le_iff zero_le_one).mpr fun j ↦ by
      fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, h0, h1, h2, h3] <;>
        norm_num)
    (h0 ▸ (norm_colVec_le_maxColNorm dmPuncturedWitness) 0)
  have hpivot : dmInitialPivot dmPuncturedWitness hn = 0 := dmInitialPivot_eq_of_forall_lt huniq
  have hpunct_eq : dmPuncturedCandidateFinset dmPuncturedWitness hn τ = {1, 2} := by
    ext j; rw [mem_dmPuncturedCandidateFinset, hpivot, hmax]
    fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, h0, h1, h2, h3, τ] <;>
      norm_num
  have hsort : (({1, 2} : Finset (Fin 4)).sort (· ≤ ·)) = [1, 2] := by
    rw [Finset.sort_insert (· ≤ ·) (by simp) (by decide), Finset.sort_singleton]
  have hlist : dmSelectedList dmPuncturedWitness hn τ δ_lit = [0, 1, 2] := by
    rw [dmSelectedList_def, hpunct_eq, hsort, hpivot]
    have hstep1 : ∀ j ∈ ([0] : List (Fin 4)), |(cosineMatrix dmPuncturedWitness) 1 j| < δ_lit :=
      fun j hj ↦ by rw [List.mem_singleton.mp hj, hc10]; norm_num [δ_lit, τ]
    have hstep2 : ∀ j ∈ ([0, 1] : List (Fin 4)), |(cosineMatrix dmPuncturedWitness) 2 j| < δ_lit :=
      fun j hj ↦ (List.mem_cons.mp hj).elim (fun h ↦ by rw [h, hc20]; norm_num [δ_lit, τ])
        fun hj1 ↦ by rw [List.mem_singleton.mp hj1, hc21]; norm_num [δ_lit, τ]
    simp only [List.foldl_cons, List.foldl_nil]; rw [ite_eq_left hstep1]; exact ite_eq_left hstep2
  have hcount : dmCount dmPuncturedWitness hn τ δ_lit = 3 := by rw [dmCount_def, hlist]; rfl
  have hrank : dmPuncturedWitness.rank = 3 := by
    let W₃ : Matrix (Fin 3) (Fin 3) ℝ := dmPuncturedWitness.submatrix id (Fin.castLE (by decide))
    have hinj : Function.Injective W₃.toEuclideanLin := fun x y hxy ↦ by
      have hsub : W₃.toEuclideanLin (x - y) = 0 := by rw [map_sub, hxy, sub_self]
      have hr (i : Fin 3) : W₃ i 0 * (x - y) 0 + W₃ i 1 * (x - y) 1 + W₃ i 2 * (x - y) 2 = 0 := by
        simpa [toLpLin_apply, mulVec, dotProduct, Fin.sum_univ_three] using
          congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v i) hsub
      have hr2 := hr 2; have hr1 := hr 1; have hr0 := hr 0
      simp only [W₃, submatrix_apply, id_eq, Fin.castLE, dmPuncturedWitness_apply] at hr2 hr1 hr0
      norm_num at hr2 hr1 hr0; exact sub_eq_zero.mp (by
        ext i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
          WithLp.ofLp_sub, Pi.sub_apply, WithLp.ofLp_zero, Pi.zero_apply] <;> linarith)
    have hrange_le : LinearMap.range W₃.toEuclideanLin ≤
        LinearMap.range dmPuncturedWitness.toEuclideanLin := by
      rintro _ ⟨x, rfl⟩; refine ⟨WithLp.toLp 2 ![x 0, x 1, x 2, 0], ?_⟩
      ext i; simp only [toLpLin_apply, mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_three,
        W₃, submatrix_apply, id_eq, Fin.castLE, WithLp.ofLp_toLp]; fin_cases i <;> simp
    have h3_eq : Module.finrank ℝ (LinearMap.range W₃.toEuclideanLin) = 3 := by
      rw [LinearMap.finrank_range_of_inj hinj, finrank_euclideanSpace, Fintype.card_fin]
    have hge3 : 3 ≤ dmPuncturedWitness.rank := by
      rw [Matrix.rank_eq_finrank_range_toEuclideanLin dmPuncturedWitness]
      have hmono := Submodule.finrank_mono hrange_le; omega
    have hle3 : dmPuncturedWitness.rank ≤ 3 := by
      rw [Matrix.rank_eq_finrank_range_toEuclideanLin dmPuncturedWitness]
      simpa [finrank_euclideanSpace] using
        Submodule.finrank_le (LinearMap.range dmPuncturedWitness.toEuclideanLin)
    omega
  let e3 : Fin 3 ≃ Fin (dmCount dmPuncturedWitness hn τ δ_lit) := finCongr hcount.symm
  let f3 : Fin 3 → Fin 4 := Fin.castLE (by decide)
  have hemb_e3 : ∀ q : Fin 3, dmSelectionEmb dmPuncturedWitness hn τ δ_lit (e3 q) = f3 q := by
    intro q; apply Fin.ext; rw [dmSelectionEmb_apply]
    fin_cases q <;> dsimp only [e3, f3, finCongr_apply, Fin.cast_mk, Fin.castLE] <;> simp [hlist]
  let M : Matrix (Fin 3) (Fin 3) ℝ := (cosineMatrix dmPuncturedWitness).submatrix f3 f3
  have hC_sub : (cosineMatrix C).submatrix e3 e3 = M := by
    ext a b; change (cosineMatrix (dmSubmatrix dmPuncturedWitness hn τ δ_lit)) (e3 a) (e3 b) =
      (cosineMatrix dmPuncturedWitness) (f3 a) (f3 b)
    rw [dmSubmatrix_def, cosineMatrix_submatrix, submatrix_apply, hemb_e3 a, hemb_e3 b]
  have hmargin_e3 : ∀ q : Fin 3,
      (cosineMatrix C).rowDomMargin (e3 q) = if q = 0 then 11 / 25 else 401 / 625 := fun q ↦ by
    have hM_sum : M.rowDomMargin q = 2 * ‖M q q‖ - (‖M q 0‖ + ‖M q 1‖ + ‖M q 2‖) := by
      have hsplit := Finset.add_sum_erase Finset.univ (fun r : Fin 3 ↦ ‖M q r‖) (Finset.mem_univ q)
      rw [Fin.sum_univ_three] at hsplit; rw [rowDomMargin_def, offDiagRowSum_def]; linarith
    rw [← rowDomMargin_submatrix_equiv (cosineMatrix C) e3 q, hC_sub, hM_sum]
    fin_cases q <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.val_zero,
      Fin.val_one, Fin.val_two, M, submatrix_apply, f3, Fin.castLE, cosineMatrix_apply, h0, h1,
      h2, PiLp.inner_apply, Fin.sum_univ_three, colVec_apply, dmPuncturedWitness_apply,
      Real.norm_eq_abs, ↓reduceIte] <;> norm_num
  have hγ_eq : γ = 11 / 25 := le_antisymm
    ((Finset.inf'_le (cosineMatrix C).rowDomMargin (Finset.mem_univ (e3 0))).trans_eq
      (by simpa using hmargin_e3 0))
    (Finset.le_inf' _ _ fun p _ ↦ by
      obtain ⟨q, rfl⟩ := e3.surjective p; rw [hmargin_e3 q]
      fin_cases q <;> dsimp only <;> norm_num)
  exact ⟨hrank, huniq, by rw [hpunct_eq]; decide, hcount, hγ_eq, by rw [hγ_eq]; norm_num [τ]⟩
end Counterexample
end Papers.arxiv_2106_03138
