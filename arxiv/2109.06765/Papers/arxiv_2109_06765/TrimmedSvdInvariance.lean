module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Heiland and Benjamin Unger,
   "Identification of linear time-invariant systems with Dynamic Mode Decomposition",
   arXiv:2109.06765 (HeiU21-ArXiv.tex), https://arxiv.org/abs/2109.06765.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import PaperLib.Analysis.Matrix.CompactSVD
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Papers.arxiv_2109_06765.DmdFrobenius

import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Trimmed SVD Realization and Data-Transformation Invariance of DMD

This module formalizes the trimmed singular value decomposition (SVD) realization of the
Moore–Penrose pseudoinverse and DMD matrix (`\eqref{eq:moore-penrose-def-svd}`,
`\eqref{eq:DMDrealization}`) together with the data-transformation invariance results of Section 3.1
(Proposition 3.1, Theorem 3.2, Example 3.3, and Remark 3.4) from Jan Heiland and Benjamin Unger,
*Identification of linear time-invariant systems with Dynamic Mode Decomposition*
(`arXiv:2109.06765`, `HeiU21-ArXiv.tex`), stated on the canonical
`Matrix.CompactSVD` carrier from `PaperLib.Analysis.Matrix.CompactSVD`.

## Main declarations

- **Trimmed SVD and Moore–Penrose formula**:
  `Papers.arxiv_2109_06765.IsTrimmedSVD`,
  `Papers.arxiv_2109_06765.exists_isTrimmedSVD`,
  `Papers.arxiv_2109_06765.pinv_eq_of_compactSVD`,
  `Papers.arxiv_2109_06765.IsTrimmedSVD.isUnit_diagonal`,
  `Papers.arxiv_2109_06765.IsTrimmedSVD.pinv_eq`,
  `Papers.arxiv_2109_06765.IsTrimmedSVD.mul_pinv_eq`,
  `Papers.arxiv_2109_06765.IsTrimmedSVD.pinv_mul_eq`,
  `Papers.arxiv_2109_06765.IsTrimmedSVD.dmdMatrix_eq`,
  `Papers.arxiv_2109_06765.IsTrimmedSVD.range_mulVecLin_eq`.
- **Transformation of the Moore–Penrose pseudoinverse and DMD invariance**:
  `Papers.arxiv_2109_06765.pinv_mul_left_mul_eq`,
  `Papers.arxiv_2109_06765.pinv_mul_of_mem_unitaryGroup`,
  `Papers.arxiv_2109_06765.pinv_mul_of_rank_eq`,
  `Papers.arxiv_2109_06765.transformedSnapshots`,
  `Papers.arxiv_2109_06765.dmdMatrix_invariance_on_image`,
  `Papers.arxiv_2109_06765.dmdMatrix_invariance_of_mem_unitaryGroup`,
  `Papers.arxiv_2109_06765.dmdMatrix_invariance_of_rank_eq`.
- **Analytical counterexample and conjugated minimizer**:
  `Papers.arxiv_2109_06765.example33Snapshots`,
  `Papers.arxiv_2109_06765.example33T`,
  `Papers.arxiv_2109_06765.pinv_mul_pinv_ne_pinv_mul_example33`,
  `Papers.arxiv_2109_06765.pinv_example33T_mul_snapshotMatrixX_ne_transpose`,
  `Papers.arxiv_2109_06765.dmdMatrix_example33Snapshots_ne_conj`,
  `Papers.arxiv_2109_06765.dmdMatrix_example33Snapshots_mul_eq_conj_mul`,
  `Papers.arxiv_2109_06765.isLeast_frobenius_norm_conj_dmdMatrix`,
  `Papers.arxiv_2109_06765.frobenius_norm_dmdMatrix_transformedSnapshots_lt_example33`.

## Source correspondence

- `\eqref{eq:moore-penrose-def-svd}`, `\eqref{eq:DMDrealization}`, and trimmed SVD
  (`HeiU21-ArXiv.tex`, lines 388–426):
  `IsTrimmedSVD`, `exists_isTrimmedSVD`, `pinv_eq_of_compactSVD`, `IsTrimmedSVD.pinv_eq`,
  `IsTrimmedSVD.dmdMatrix_eq`.
- Proposition 3.1 (``, `HeiU21-ArXiv.tex`, lines 455–458):
  `pinv_mul_left_mul_eq`, `pinv_mul_of_mem_unitaryGroup`, `pinv_mul_of_rank_eq`.
- Theorem 3.2 (``, `HeiU21-ArXiv.tex`, lines 462–484):
  `transformedSnapshots`, `dmdMatrix_invariance_on_image`,
  `dmdMatrix_invariance_of_mem_unitaryGroup`, `dmdMatrix_invariance_of_rank_eq`.
- Example 3.3 (`HeiU21-ArXiv.tex`, lines 506–543):
  `example33Snapshots`, `example33T`, `dmdMatrix_example33Snapshots`,
  `dmdMatrix_transformedSnapshots_example33`, `dmdMatrix_example33Snapshots_ne_conj`,
  `dmdMatrix_example33Snapshots_mul_eq_conj_mul`.
- Remark 3.4 (`HeiU21-ArXiv.tex`, lines 545–552):
  `isLeast_frobenius_norm_conj_dmdMatrix`,
  `frobenius_norm_dmdMatrix_transformedSnapshots_lt_example33`.

## Formalization Notes

- On `HeiU21-ArXiv.tex`, line 451, the proof of Proposition 3.1 writes `\pseudo{X}\pseudo{X}`
  instead of `\pseudo{X}X` (as stated in Proposition 3.1, line 457); the inequality
  `X.pinv * X.pinv ≠ X.pinv * X` is witnessed by `pinv_mul_pinv_ne_pinv_mul_example33`.
- On `HeiU21-ArXiv.tex`, line 522, `(TX)^†` is written as
  `\tfrac{1}{10}\begin{bmatrix} 1 & 2 \\ 1 & 2 \end{bmatrix}` due to a transpose typo; the actual
  Moore–Penrose pseudoinverse is `\tfrac{1}{10}\begin{bmatrix} 1 & 1 \\ 2 & 2 \end{bmatrix}`
  (`pinv_example33T_mul_snapshotMatrixX_example33Snapshots` and
  `pinv_example33T_mul_snapshotMatrixX_ne_transpose`).
- On `HeiU21-ArXiv.tex`, line 550, `\widehat{Z} - M\widehat{X}` refers to the transformed snapshot
  matrices `\tilde{Z}` and `\tilde{X}` (``).
- On `HeiU21-ArXiv.tex`, line 437, `\rank(RS)` is a minor notation slip for `\rank(R\Sigma)`.
-/

@[expose] public section

namespace Papers.arxiv_2109_06765

open scoped Matrix

/-! ### 1. Trimmed SVD and Moore–Penrose formula -/

section TrimmedSVD

/-- Predicate stating that `D : Matrix.CompactSVD n m r` is a trimmed SVD of `X` of exact rank
`r = X.rank` with strictly positive singular values `∀ i, 0 < D.s i`. -/
def IsTrimmedSVD {n m r : ℕ} (D : Matrix.CompactSVD n m r)
    (X : Matrix (Fin n) (Fin m) ℝ) : Prop :=
  D.IsCompactSVD X ∧ r = X.rank ∧ ∀ i : Fin r, 0 < D.s i

/-- Definitional equivalence for `IsTrimmedSVD`. -/
theorem isTrimmedSVD_def {n m r : ℕ} (D : Matrix.CompactSVD n m r)
    (X : Matrix (Fin n) (Fin m) ℝ) :
    IsTrimmedSVD D X ↔ D.IsCompactSVD X ∧ r = X.rank ∧ ∀ i : Fin r, 0 < D.s i :=
  Iff.rfl

/-- Characterization of `IsTrimmedSVD`. -/
@[simp, grind =]
theorem isTrimmedSVD_iff {n m r : ℕ} {D : Matrix.CompactSVD n m r}
    {X : Matrix (Fin n) (Fin m) ℝ} :
    IsTrimmedSVD D X ↔ D.IsCompactSVD X ∧ r = X.rank ∧ ∀ i : Fin r, 0 < D.s i :=
  Iff.rfl

/-- Every trimmed SVD is a compact SVD. -/
theorem IsTrimmedSVD.isCompactSVD {n m r : ℕ} {D : Matrix.CompactSVD n m r}
    {X : Matrix (Fin n) (Fin m) ℝ} (h : IsTrimmedSVD D X) : D.IsCompactSVD X :=
  h.1

/-- The inner dimension `r` of a trimmed SVD equals `X.rank`. -/
theorem IsTrimmedSVD.rank_eq {n m r : ℕ} {D : Matrix.CompactSVD n m r}
    {X : Matrix (Fin n) (Fin m) ℝ} (h : IsTrimmedSVD D X) : r = X.rank :=
  h.2.1

/-- Every singular value `D.s i` of a trimmed SVD is strictly positive. -/
theorem IsTrimmedSVD.s_pos {n m r : ℕ} {D : Matrix.CompactSVD n m r}
    {X : Matrix (Fin n) (Fin m) ℝ} (h : IsTrimmedSVD D X) (i : Fin r) : 0 < D.s i :=
  h.2.2 i

/-- The singular-value diagonal factor `Matrix.diagonal D.s` in a trimmed SVD is invertible. -/
theorem IsTrimmedSVD.isUnit_diagonal {n m r : ℕ} {D : Matrix.CompactSVD n m r}
    {X : Matrix (Fin n) (Fin m) ℝ} (h : IsTrimmedSVD D X) : IsUnit (Matrix.diagonal D.s) := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal]
  exact IsUnit.mk0 _ (Finset.prod_ne_zero_iff.mpr fun i _ ↦ (h.s_pos i).ne')

/-- Every real matrix `X` admits a trimmed SVD `D : Matrix.CompactSVD n m X.rank`. -/
theorem exists_isTrimmedSVD {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ) :
    ∃ D : Matrix.CompactSVD n m X.rank, IsTrimmedSVD D X := by
  obtain ⟨D₀, hD₀⟩ := Matrix.exists_orderedThinSVD X
  have hr : X.rank ≤ min n m :=
    le_min (by simpa only [Fintype.card_fin] using X.rank_le_card_height)
      (by simpa only [Fintype.card_fin] using X.rank_le_card_width)
  let emb : Fin X.rank → Fin (min n m) := Fin.castLE hr
  let D : Matrix.CompactSVD n m X.rank :=
    ⟨D₀.U.submatrix id emb, D₀.s ∘ emb, D₀.V.submatrix id emb⟩
  have hU_orth : D.U.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]
    have hD₀U : D₀.Uᵀ * D₀.U = 1 := Matrix.isOrthonormalCols_iff.mp hD₀.1.1
    ext a b
    have hab := congr_fun₂ hD₀U (emb a) (emb b)
    simpa only [D, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
      Matrix.one_apply, Fin.ext_iff, emb, Fin.val_castLE] using hab
  have hV_orth : D.V.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]
    have hD₀V : D₀.Vᵀ * D₀.V = 1 := Matrix.isOrthonormalCols_iff.mp hD₀.1.2.1
    ext a b
    have hab := congr_fun₂ hD₀V (emb a) (emb b)
    simpa only [D, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
      Matrix.one_apply, Fin.ext_iff, emb, Fin.val_castLE] using hab
  have hs_pos : ∀ i : Fin X.rank, 0 < D.s i := fun i ↦
    (hD₀.singularValues_pos_iff_lt_rank (emb i)).mpr i.isLt
  have hX_eq : X = D.eval := by
    conv_lhs => rw [hD₀.1.2.2.2]
    ext i j
    rw [Matrix.CompactSVD.eval_apply, Matrix.CompactSVD.eval_apply]
    let s : Finset (Fin (min n m)) := Finset.univ.map ⟨emb, Fin.castLE_injective hr⟩
    have hzero : ∀ k ∈ Finset.univ, k ∉ s → D₀.U i k * D₀.s k * D₀.V j k = 0 := by
      intro k _ hk
      have hge : X.rank ≤ (k : ℕ) := by
        by_contra hlt
        rw [not_le] at hlt
        exact hk (Finset.mem_map.mpr ⟨⟨k, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      have hnotpos : ¬ 0 < D₀.s k := by
        rw [hD₀.singularValues_pos_iff_lt_rank k]
        exact not_lt.mpr hge
      have hs0 : D₀.s k = 0 := le_antisymm (le_of_not_gt hnotpos) (hD₀.1.2.2.1 k)
      rw [hs0, mul_zero, zero_mul]
    rw [← Finset.sum_subset (Finset.subset_univ s) hzero, Finset.sum_map]
    rfl
  exact ⟨D, ⟨hU_orth, hV_orth, fun i ↦ (hs_pos i).le, hX_eq⟩, rfl, hs_pos⟩

/-- Explicit Moore–Penrose pseudoinverse formula `X.pinv = D.V * (Matrix.diagonal D.s)⁻¹ * D.Uᵀ`
for any compact SVD `D` of `X` with strictly positive singular values. -/
theorem pinv_eq_of_compactSVD {n m r : ℕ} {X : Matrix (Fin n) (Fin m) ℝ}
    {D : Matrix.CompactSVD n m r} (hD : D.IsCompactSVD X) (hs : ∀ i : Fin r, 0 < D.s i) :
    X.pinv = D.V * (Matrix.diagonal D.s)⁻¹ * D.Uᵀ := by
  have hU : D.Uᵀ * D.U = 1 := Matrix.isOrthonormalCols_iff.mp hD.1
  have hV : D.Vᵀ * D.V = 1 := Matrix.isOrthonormalCols_iff.mp hD.2.1
  have hS : IsUnit (Matrix.diagonal D.s) := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal]
    exact IsUnit.mk0 _ (Finset.prod_ne_zero_iff.mpr fun i _ ↦ (hs i).ne')
  have hSdet : IsUnit (Matrix.diagonal D.s).det := (Matrix.isUnit_iff_isUnit_det _).mp hS
  have hSS : Matrix.diagonal D.s * (Matrix.diagonal D.s)⁻¹ = 1 :=
    (Matrix.diagonal D.s).mul_nonsing_inv hSdet
  have hSS' : (Matrix.diagonal D.s)⁻¹ * Matrix.diagonal D.s = 1 :=
    (Matrix.diagonal D.s).nonsing_inv_mul hSdet
  have hX : X = D.U * Matrix.diagonal D.s * D.Vᵀ := hD.2.2.2.trans D.eval_def
  have hXG : X * (D.V * (Matrix.diagonal D.s)⁻¹ * D.Uᵀ) = D.U * D.Uᵀ := by
    calc
      X * (D.V * (Matrix.diagonal D.s)⁻¹ * D.Uᵀ)
          = D.U * Matrix.diagonal D.s * (D.Vᵀ * D.V) * (Matrix.diagonal D.s)⁻¹ * D.Uᵀ := by
            rw [hX]
            simp only [Matrix.mul_assoc]
      _ = D.U * (Matrix.diagonal D.s * (Matrix.diagonal D.s)⁻¹) * D.Uᵀ := by
            rw [hV, Matrix.mul_one, Matrix.mul_assoc D.U (Matrix.diagonal D.s) _]
      _ = D.U * D.Uᵀ := by rw [hSS, Matrix.mul_one]
  have hGX : (D.V * (Matrix.diagonal D.s)⁻¹ * D.Uᵀ) * X = D.V * D.Vᵀ := by
    calc
      (D.V * (Matrix.diagonal D.s)⁻¹ * D.Uᵀ) * X
          = D.V * (Matrix.diagonal D.s)⁻¹ * (D.Uᵀ * D.U) * Matrix.diagonal D.s * D.Vᵀ := by
            rw [hX]
            simp only [Matrix.mul_assoc]
      _ = D.V * ((Matrix.diagonal D.s)⁻¹ * Matrix.diagonal D.s) * D.Vᵀ := by
            rw [hU, Matrix.mul_one, Matrix.mul_assoc D.V (Matrix.diagonal D.s)⁻¹ _]
      _ = D.V * D.Vᵀ := by rw [hSS', Matrix.mul_one]
  refine Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr ⟨?_, ?_, ?_, ?_⟩
  · calc
      X * (D.V * (Matrix.diagonal D.s)⁻¹ * D.Uᵀ) * X
          = (D.U * D.Uᵀ) * (D.U * Matrix.diagonal D.s * D.Vᵀ) := by rw [hXG, ← hX]
      _ = D.U * (D.Uᵀ * D.U) * Matrix.diagonal D.s * D.Vᵀ := by simp only [Matrix.mul_assoc]
      _ = D.U * Matrix.diagonal D.s * D.Vᵀ := by rw [hU, Matrix.mul_one]
      _ = X := hX.symm
  · calc
      (D.V * (Matrix.diagonal D.s)⁻¹ * D.Uᵀ) * X * (D.V * (Matrix.diagonal D.s)⁻¹ * D.Uᵀ)
          = (D.V * D.Vᵀ) * (D.V * (Matrix.diagonal D.s)⁻¹ * D.Uᵀ) := by rw [hGX]
      _ = D.V * (D.Vᵀ * D.V) * (Matrix.diagonal D.s)⁻¹ * D.Uᵀ := by simp only [Matrix.mul_assoc]
      _ = D.V * (Matrix.diagonal D.s)⁻¹ * D.Uᵀ := by rw [hV, Matrix.mul_one]
  · rw [hXG, Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.transpose_mul, Matrix.transpose_transpose]
  · rw [hGX, Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.transpose_mul, Matrix.transpose_transpose]

/-- Moore–Penrose pseudoinverse formula `X.pinv = D.V * (Matrix.diagonal D.s)⁻¹ * D.Uᵀ` from a
trimmed SVD of `X`. -/
theorem IsTrimmedSVD.pinv_eq {n m r : ℕ} {D : Matrix.CompactSVD n m r}
    {X : Matrix (Fin n) (Fin m) ℝ} (h : IsTrimmedSVD D X) :
    X.pinv = D.V * (Matrix.diagonal D.s)⁻¹ * D.Uᵀ :=
  pinv_eq_of_compactSVD h.isCompactSVD h.s_pos

/-- Left range projector `X * X.pinv = D.U * D.Uᵀ` from a trimmed SVD of `X`. -/
theorem IsTrimmedSVD.mul_pinv_eq {n m r : ℕ} {D : Matrix.CompactSVD n m r}
    {X : Matrix (Fin n) (Fin m) ℝ} (h : IsTrimmedSVD D X) : X * X.pinv = D.U * D.Uᵀ := by
  have hSdet : IsUnit (Matrix.diagonal D.s).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp h.isUnit_diagonal
  have hV : D.Vᵀ * D.V = 1 := Matrix.isOrthonormalCols_iff.mp h.1.2.1
  have hX : X = D.U * Matrix.diagonal D.s * D.Vᵀ := h.1.2.2.2.trans D.eval_def
  rw [h.pinv_eq]
  conv_lhs => rw [hX]
  calc
    (D.U * Matrix.diagonal D.s * D.Vᵀ) * (D.V * (Matrix.diagonal D.s)⁻¹ * D.Uᵀ)
        = D.U * Matrix.diagonal D.s * (D.Vᵀ * D.V) * (Matrix.diagonal D.s)⁻¹ * D.Uᵀ := by
          simp only [Matrix.mul_assoc]
    _ = D.U * (Matrix.diagonal D.s * (Matrix.diagonal D.s)⁻¹) * D.Uᵀ := by
          rw [hV, Matrix.mul_one, Matrix.mul_assoc D.U (Matrix.diagonal D.s) _]
    _ = D.U * D.Uᵀ := by rw [(Matrix.diagonal D.s).mul_nonsing_inv hSdet, Matrix.mul_one]

/-- Right row-space projector `X.pinv * X = D.V * D.Vᵀ` from a trimmed SVD of `X`. -/
theorem IsTrimmedSVD.pinv_mul_eq {n m r : ℕ} {D : Matrix.CompactSVD n m r}
    {X : Matrix (Fin n) (Fin m) ℝ} (h : IsTrimmedSVD D X) : X.pinv * X = D.V * D.Vᵀ := by
  have hSdet : IsUnit (Matrix.diagonal D.s).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp h.isUnit_diagonal
  have hU : D.Uᵀ * D.U = 1 := Matrix.isOrthonormalCols_iff.mp h.1.1
  have hX : X = D.U * Matrix.diagonal D.s * D.Vᵀ := h.1.2.2.2.trans D.eval_def
  rw [h.pinv_eq]
  conv_lhs => rw [hX]
  calc
    (D.V * (Matrix.diagonal D.s)⁻¹ * D.Uᵀ) * (D.U * Matrix.diagonal D.s * D.Vᵀ)
        = D.V * (Matrix.diagonal D.s)⁻¹ * (D.Uᵀ * D.U) * Matrix.diagonal D.s * D.Vᵀ := by
          simp only [Matrix.mul_assoc]
    _ = D.V * ((Matrix.diagonal D.s)⁻¹ * Matrix.diagonal D.s) * D.Vᵀ := by
          rw [hU, Matrix.mul_one, Matrix.mul_assoc D.V (Matrix.diagonal D.s)⁻¹ _]
    _ = D.V * D.Vᵀ := by rw [(Matrix.diagonal D.s).nonsing_inv_mul hSdet, Matrix.mul_one]

/-- SVD realization `dmdMatrix x = snapshotMatrixZ x * D.V * (Matrix.diagonal D.s)⁻¹ * D.Uᵀ` from
a trimmed SVD `D` of `snapshotMatrixX x`. -/
theorem IsTrimmedSVD.dmdMatrix_eq {n m r : ℕ} {x : Fin (m + 1) → Fin n → ℝ}
    {D : Matrix.CompactSVD n m r} (h : IsTrimmedSVD D (snapshotMatrixX x)) :
    dmdMatrix x = snapshotMatrixZ x * D.V * (Matrix.diagonal D.s)⁻¹ * D.Uᵀ := by
  rw [dmdMatrix_def, h.pinv_eq]
  simp only [Matrix.mul_assoc]

/-- The column space of `X` equals the column space of its left singular vector factor `D.U`. -/
theorem IsTrimmedSVD.range_mulVecLin_eq {n m r : ℕ} {D : Matrix.CompactSVD n m r}
    {X : Matrix (Fin n) (Fin m) ℝ} (h : IsTrimmedSVD D X) :
    LinearMap.range X.mulVecLin = LinearMap.range D.U.mulVecLin := by
  have hSdet : IsUnit (Matrix.diagonal D.s).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp h.isUnit_diagonal
  have hV : D.Vᵀ * D.V = 1 := Matrix.isOrthonormalCols_iff.mp h.1.2.1
  have hX : X = D.U * Matrix.diagonal D.s * D.Vᵀ := h.1.2.2.2.trans D.eval_def
  refine le_antisymm ?_ ?_
  · rw [hX, Matrix.mul_assoc, Matrix.mulVecLin_mul]
    exact LinearMap.range_comp_le_range _ _
  · have hUeq : X * (D.V * (Matrix.diagonal D.s)⁻¹) = D.U := by
      calc
        X * (D.V * (Matrix.diagonal D.s)⁻¹)
            = D.U * Matrix.diagonal D.s * (D.Vᵀ * D.V) * (Matrix.diagonal D.s)⁻¹ := by
              rw [hX]
              simp only [Matrix.mul_assoc]
        _ = D.U * (Matrix.diagonal D.s * (Matrix.diagonal D.s)⁻¹) := by
              rw [hV, Matrix.mul_one, Matrix.mul_assoc]
        _ = D.U := by rw [(Matrix.diagonal D.s).mul_nonsing_inv hSdet, Matrix.mul_one]
    rw [← hUeq, Matrix.mulVecLin_mul]
    exact LinearMap.range_comp_le_range _ _

end TrimmedSVD

/-! ### 2. Transformation of the pseudoinverse and DMD invariance -/

section TransformationInvariance

/-- Left multiplication by an invertible matrix `T` preserves the orthogonal projector
`X.pinv * X`. -/
theorem pinv_mul_left_mul_eq {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ)
    {T : Matrix (Fin n) (Fin n) ℝ} (hT : IsUnit T) :
    (T * X).pinv * (T * X) = X.pinv * X := by
  let P : Matrix (Fin m) (Fin m) ℝ := X.pinv * X
  let Q : Matrix (Fin m) (Fin m) ℝ := (T * X).pinv * (T * X)
  have hTdet : IsUnit T.det := (Matrix.isUnit_iff_isUnit_det T).mp hT
  have hP_symm : Pᵀ = P := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using (X.isHermitian_pinv_mul).eq
  have hQ_symm : Qᵀ = Q := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      ((T * X).isHermitian_pinv_mul).eq
  have hQP : Q * P = Q := by
    have hTXP : (T * X) * P = T * X := by
      calc
        (T * X) * P = T * (X * X.pinv * X) := by simp only [P, Matrix.mul_assoc]
        _ = T * X := by rw [X.mul_pinv_mul_self]
    calc
      Q * P = (T * X).pinv * ((T * X) * P) := by simp only [Q, Matrix.mul_assoc]
      _ = Q := by rw [hTXP]
  have hPQ : P * Q = P := by
    have hXQ : X * Q = X := by
      calc
        X * Q = (T⁻¹ * T) * (X * Q) := by rw [T.nonsing_inv_mul hTdet, Matrix.one_mul]
        _ = T⁻¹ * ((T * X) * (T * X).pinv * (T * X)) := by simp only [Q, Matrix.mul_assoc]
        _ = T⁻¹ * (T * X) := by rw [(T * X).mul_pinv_mul_self]
        _ = (T⁻¹ * T) * X := (Matrix.mul_assoc _ _ _).symm
        _ = X := by rw [T.nonsing_inv_mul hTdet, Matrix.one_mul]
    calc
      P * Q = X.pinv * (X * Q) := by simp only [P, Matrix.mul_assoc]
      _ = P := by rw [hXQ]
  calc
    Q = Qᵀ := hQ_symm.symm
    _ = (Q * P)ᵀ := by rw [hQP]
    _ = Pᵀ * Qᵀ := Matrix.transpose_mul Q P
    _ = P * Q := by rw [hP_symm, hQ_symm]
    _ = P := hPQ

/-- Left multiplication by an orthogonal (real unitary) matrix `T` satisfies
`(T * X).pinv = X.pinv * T⁻¹`. -/
theorem pinv_mul_of_mem_unitaryGroup {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ)
    {T : Matrix (Fin n) (Fin n) ℝ} (hT : T ∈ Matrix.unitaryGroup (Fin n) ℝ) :
    (T * X).pinv = X.pinv * T⁻¹ := by
  have hTT' : T * Tᵀ = 1 := by
    simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.mem_unitaryGroup_iff.mp hT)
  have hT'T : Tᵀ * T = 1 := by
    simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.mem_unitaryGroup_iff'.mp hT)
  have hTinv : T⁻¹ = Tᵀ := Matrix.inv_eq_right_inv hTT'
  rw [hTinv]
  refine Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr ⟨?_, ?_, ?_, ?_⟩
  · calc
      (T * X) * (X.pinv * Tᵀ) * (T * X) = T * (X * X.pinv) * (Tᵀ * T) * X := by
        simp only [Matrix.mul_assoc]
      _ = T * (X * X.pinv * X) := by
        rw [hT'T, Matrix.mul_one, Matrix.mul_assoc T (X * X.pinv) X]
      _ = T * X := by rw [X.mul_pinv_mul_self]
  · calc
      (X.pinv * Tᵀ) * (T * X) * (X.pinv * Tᵀ) = X.pinv * (Tᵀ * T) * (X * X.pinv) * Tᵀ := by
        simp only [Matrix.mul_assoc]
      _ = (X.pinv * X * X.pinv) * Tᵀ := by
        rw [hT'T, Matrix.mul_one, ← Matrix.mul_assoc X.pinv X X.pinv]
      _ = X.pinv * Tᵀ := by rw [X.pinv_mul_self_mul_pinv]
  · have hsym : (X * X.pinv)ᵀ = X * X.pinv := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using (X.isHermitian_mul_pinv).eq
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    calc
      ((T * X) * (X.pinv * Tᵀ))ᵀ = (T * (X * X.pinv) * Tᵀ)ᵀ := by
        simp only [Matrix.mul_assoc]
      _ = T * (X * X.pinv)ᵀ * Tᵀ := by
        rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
          Matrix.mul_assoc]
      _ = (T * X) * (X.pinv * Tᵀ) := by
        rw [hsym]
        simp only [Matrix.mul_assoc]
  · have hmul : (X.pinv * Tᵀ) * (T * X) = X.pinv * X := by
      calc
        (X.pinv * Tᵀ) * (T * X) = X.pinv * (Tᵀ * T) * X := by simp only [Matrix.mul_assoc]
        _ = X.pinv * X := by rw [hT'T, Matrix.mul_one]
    rw [hmul]
    exact X.isHermitian_pinv_mul

/-- Left multiplication by an invertible matrix `T` on a full-row-rank matrix `X` (`X.rank = n`)
satisfies `(T * X).pinv = X.pinv * T⁻¹`. -/
theorem pinv_mul_of_rank_eq {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ)
    {T : Matrix (Fin n) (Fin n) ℝ} (hT : IsUnit T) (hX : X.rank = n) :
    (T * X).pinv = X.pinv * T⁻¹ := by
  have hTdet : IsUnit T.det := (Matrix.isUnit_iff_isUnit_det T).mp hT
  have hinj : Function.Injective X.vecMul :=
    (Matrix.rank_eq_card_iff_vecMul_injective X).mp (by simpa only [Fintype.card_fin] using hX)
  have hXXp : X * X.pinv = 1 := by
    have hmul : (X * X.pinv) * X = (1 : Matrix (Fin n) (Fin n) ℝ) * X := by
      rw [X.mul_pinv_mul_self, Matrix.one_mul]
    ext i j
    have hrow : X.vecMul ((X * X.pinv) i) = X.vecMul ((1 : Matrix (Fin n) (Fin n) ℝ) i) := by
      ext k
      have hij := congr_fun₂ hmul i k
      simpa only [Matrix.mul_apply, Matrix.vecMul, dotProduct] using hij
    exact congr_fun (hinj hrow) j
  have hleft : (T * X) * (X.pinv * T⁻¹) = 1 := by
    calc
      (T * X) * (X.pinv * T⁻¹) = T * (X * X.pinv) * T⁻¹ := by simp only [Matrix.mul_assoc]
      _ = T * T⁻¹ := by rw [hXXp, Matrix.mul_one]
      _ = 1 := T.mul_nonsing_inv hTdet
  have hright : (X.pinv * T⁻¹) * (T * X) = X.pinv * X := by
    calc
      (X.pinv * T⁻¹) * (T * X) = X.pinv * (T⁻¹ * T) * X := by simp only [Matrix.mul_assoc]
      _ = X.pinv * X := by rw [T.nonsing_inv_mul hTdet, Matrix.mul_one]
  refine Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr ⟨?_, ?_, ?_, ?_⟩
  · rw [hleft, Matrix.one_mul]
  · rw [hright, ← Matrix.mul_assoc, X.pinv_mul_self_mul_pinv]
  · rw [hleft]
    exact Matrix.isHermitian_one
  · rw [hright]
    exact X.isHermitian_pinv_mul

/-- Linear transformation `x i ↦ T *ᵥ x i` applied pointwise to a sequence of snapshots. -/
def transformedSnapshots {n m : ℕ} (T : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin (m + 1) → Fin n → ℝ) : Fin (m + 1) → Fin n → ℝ :=
  fun i ↦ T *ᵥ x i

/-- Definitional equation for `transformedSnapshots`. -/
theorem transformedSnapshots_def {n m : ℕ} (T : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin (m + 1) → Fin n → ℝ) :
    transformedSnapshots T x = fun i ↦ T *ᵥ x i :=
  rfl

/-- Evaluation of `transformedSnapshots` at snapshot index `i`. -/
@[simp, grind =]
theorem transformedSnapshots_apply {n m : ℕ} (T : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin (m + 1) → Fin n → ℝ) (i : Fin (m + 1)) :
    transformedSnapshots T x i = T *ᵥ x i :=
  rfl

/-- Transforming snapshots by `T` left-multiplies `snapshotMatrixX` by `T`. -/
theorem snapshotMatrixX_transformedSnapshots {n m : ℕ} (T : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin (m + 1) → Fin n → ℝ) :
    snapshotMatrixX (transformedSnapshots T x) = T * snapshotMatrixX x := by
  ext i j
  simp only [snapshotMatrixX_apply, transformedSnapshots_apply, Matrix.mul_apply]
  rfl

/-- Transforming snapshots by `T` left-multiplies `snapshotMatrixZ` by `T`. -/
theorem snapshotMatrixZ_transformedSnapshots {n m : ℕ} (T : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin (m + 1) → Fin n → ℝ) :
    snapshotMatrixZ (transformedSnapshots T x) = T * snapshotMatrixZ x := by
  ext i j
  simp only [snapshotMatrixZ_apply, transformedSnapshots_apply, Matrix.mul_apply]
  rfl

/-- For any invertible matrix `T`, the DMD matrix is invariant under the transformation `T` on
the image of the snapshot matrix `snapshotMatrixX x`. -/
theorem dmdMatrix_invariance_on_image {n m : ℕ} (x : Fin (m + 1) → Fin n → ℝ)
    {T : Matrix (Fin n) (Fin n) ℝ} (hT : IsUnit T) :
    dmdMatrix x * snapshotMatrixX x =
        T⁻¹ * dmdMatrix (transformedSnapshots T x) * T * snapshotMatrixX x ∧
      dmdMatrix x * snapshotMatrixX x =
        T⁻¹ * dmdMatrix (transformedSnapshots T x) *
          snapshotMatrixX (transformedSnapshots T x) := by
  have hTdet : IsUnit T.det := (Matrix.isUnit_iff_isUnit_det T).mp hT
  have h1 : dmdMatrix x * snapshotMatrixX x =
      T⁻¹ * dmdMatrix (transformedSnapshots T x) * T * snapshotMatrixX x := Eq.symm <| by
    calc
      T⁻¹ * dmdMatrix (transformedSnapshots T x) * T * snapshotMatrixX x
          = T⁻¹ * ((T * snapshotMatrixZ x) * (T * snapshotMatrixX x).pinv) *
              (T * snapshotMatrixX x) := by
        rw [dmdMatrix_def, snapshotMatrixZ_transformedSnapshots,
          snapshotMatrixX_transformedSnapshots]
        simp only [Matrix.mul_assoc]
      _ = (T⁻¹ * T) * snapshotMatrixZ x *
            ((T * snapshotMatrixX x).pinv * (T * snapshotMatrixX x)) := by
        simp only [Matrix.mul_assoc]
      _ = snapshotMatrixZ x * ((snapshotMatrixX x).pinv * snapshotMatrixX x) := by
        rw [T.nonsing_inv_mul hTdet, Matrix.one_mul, pinv_mul_left_mul_eq _ hT]
      _ = dmdMatrix x * snapshotMatrixX x := by rw [dmdMatrix_def, Matrix.mul_assoc]
  refine ⟨h1, ?_⟩
  simpa only [snapshotMatrixX_transformedSnapshots, Matrix.mul_assoc] using h1

/-- If `T` is orthogonal (in `Matrix.unitaryGroup (Fin n) ℝ`), then `dmdMatrix` is globally
conjugation-invariant: `dmdMatrix x = T⁻¹ * dmdMatrix (transformedSnapshots T x) * T`. -/
theorem dmdMatrix_invariance_of_mem_unitaryGroup {n m : ℕ} (x : Fin (m + 1) → Fin n → ℝ)
    {T : Matrix (Fin n) (Fin n) ℝ} (hT : T ∈ Matrix.unitaryGroup (Fin n) ℝ) :
    dmdMatrix x = T⁻¹ * dmdMatrix (transformedSnapshots T x) * T := by
  have hTT' : T * Tᵀ = 1 := by
    simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.mem_unitaryGroup_iff.mp hT)
  have hT'T : Tᵀ * T = 1 := by
    simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.mem_unitaryGroup_iff'.mp hT)
  have hTunit : IsUnit T := ⟨⟨T, Tᵀ, hTT', hT'T⟩, rfl⟩
  have hTdet : IsUnit T.det := (Matrix.isUnit_iff_isUnit_det T).mp hTunit
  exact Eq.symm <| calc
    T⁻¹ * dmdMatrix (transformedSnapshots T x) * T
        = (T⁻¹ * T) * snapshotMatrixZ x * ((snapshotMatrixX x).pinv * (T⁻¹ * T)) := by
      rw [dmdMatrix_def, snapshotMatrixZ_transformedSnapshots, snapshotMatrixX_transformedSnapshots,
        pinv_mul_of_mem_unitaryGroup _ hT]
      simp only [Matrix.mul_assoc]
    _ = dmdMatrix x := by
      rw [T.nonsing_inv_mul hTdet, Matrix.one_mul, Matrix.mul_one, dmdMatrix_def]

/-- If `T` is invertible and `snapshotMatrixX x` has full row rank `n`, then `dmdMatrix` is
globally conjugation-invariant: `dmdMatrix x = T⁻¹ * dmdMatrix (transformedSnapshots T x) * T`. -/
theorem dmdMatrix_invariance_of_rank_eq {n m : ℕ} (x : Fin (m + 1) → Fin n → ℝ)
    {T : Matrix (Fin n) (Fin n) ℝ} (hT : IsUnit T) (hX : (snapshotMatrixX x).rank = n) :
    dmdMatrix x = T⁻¹ * dmdMatrix (transformedSnapshots T x) * T := by
  have hTdet : IsUnit T.det := (Matrix.isUnit_iff_isUnit_det T).mp hT
  exact Eq.symm <| calc
    T⁻¹ * dmdMatrix (transformedSnapshots T x) * T
        = (T⁻¹ * T) * snapshotMatrixZ x * ((snapshotMatrixX x).pinv * (T⁻¹ * T)) := by
      rw [dmdMatrix_def, snapshotMatrixZ_transformedSnapshots, snapshotMatrixX_transformedSnapshots,
        pinv_mul_of_rank_eq _ hT hX]
      simp only [Matrix.mul_assoc]
    _ = dmdMatrix x := by
      rw [T.nonsing_inv_mul hTdet, Matrix.one_mul, Matrix.mul_one, dmdMatrix_def]

end TransformationInvariance

/-! ### 3. Explicit non-invariance witness and conjugated minimizer -/

section ExampleAndRemark

/-- Two-dimensional three-snapshot data sequence `i ↦ ![(i : ℝ) + 1, 0]` (`i : Fin 3`). -/
def example33Snapshots : Fin 3 → Fin 2 → ℝ :=
  fun i ↦ ![(i : ℝ) + 1, 0]

/-- Definitional equation for `example33Snapshots`. -/
theorem example33Snapshots_def :
    example33Snapshots = fun i : Fin 3 ↦ ![(i : ℝ) + 1, 0] :=
  rfl

/-- Evaluation of `example33Snapshots` at index `i`. -/
@[simp, grind =]
theorem example33Snapshots_apply (i : Fin 3) :
    example33Snapshots i = ![(i : ℝ) + 1, 0] :=
  rfl

/-- Invertible lower-triangular transformation matrix `Matrix.of ![![1, 0], ![1, 1]]`. -/
def example33T : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![1, 0], ![1, 1]]

/-- Definitional equation for `example33T`. -/
theorem example33T_def :
    example33T = Matrix.of ![![(1 : ℝ), 0], ![1, 1]] :=
  rfl

private lemma fin_two_eq_of_entries {A B : Matrix (Fin 2) (Fin 2) ℝ}
    (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1) (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) :
    A = B := by
  ext i j; fin_cases i <;> fin_cases j <;> assumption

private lemma isHermitian_fin_two_of_offdiag {A : Matrix (Fin 2) (Fin 2) ℝ}
    (h01 : A 1 0 = A 0 1) : A.IsHermitian := by
  refine Matrix.IsHermitian.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> simp [h01]

/-- Closed form of the inverse `example33T⁻¹`. -/
theorem example33T_inv : example33T⁻¹ = Matrix.of ![![(1 : ℝ), 0], ![-1, 1]] := by
  refine Matrix.inv_eq_right_inv ?_
  ext i j
  fin_cases i <;> fin_cases j <;> simp [example33T_def, Matrix.mul_apply, Fin.sum_univ_two]

/-- `example33T` is invertible (`IsUnit`). -/
theorem isUnit_example33T : IsUnit example33T := by
  refine ⟨⟨example33T, Matrix.of ![![(1 : ℝ), 0], ![-1, 1]], ?_, ?_⟩, rfl⟩ <;>
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [example33T_def, Matrix.mul_apply, Fin.sum_univ_two]

/-- Closed form of `snapshotMatrixX example33Snapshots`. -/
theorem snapshotMatrixX_example33Snapshots :
    snapshotMatrixX example33Snapshots = Matrix.of ![![(1 : ℝ), 2], ![0, 0]] := by
  refine fin_two_eq_of_entries ?_ ?_ ?_ ?_ <;> norm_num

/-- Closed form of `snapshotMatrixZ example33Snapshots`. -/
theorem snapshotMatrixZ_example33Snapshots :
    snapshotMatrixZ example33Snapshots = Matrix.of ![![(2 : ℝ), 3], ![0, 0]] := by
  refine fin_two_eq_of_entries ?_ ?_ ?_ ?_ <;> norm_num

/-- Closed form of `(snapshotMatrixX example33Snapshots).pinv`. -/
theorem pinv_snapshotMatrixX_example33Snapshots :
    (snapshotMatrixX example33Snapshots).pinv =
      (1 / 5 : ℝ) • Matrix.of ![![(1 : ℝ), 0], ![2, 0]] := by
  rw [snapshotMatrixX_example33Snapshots]
  let X : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 2], ![0, 0]]
  let G : Matrix (Fin 2) (Fin 2) ℝ := (1 / 5 : ℝ) • Matrix.of ![![1, 0], ![2, 0]]
  have hXG : X * G = Matrix.of ![![1, 0], ![0, 0]] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [X, G, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have hGX : G * X = Matrix.of ![![1 / 5, 2 / 5], ![2 / 5, 4 / 5]] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [X, G, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  refine Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr ⟨?_, ?_, ?_, ?_⟩
  · rw [hXG]; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · rw [hGX]; ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  · rw [hXG]; exact isHermitian_fin_two_of_offdiag (by simp)
  · rw [hGX]; exact isHermitian_fin_two_of_offdiag (by simp)

/-- Closed form of `example33T * snapshotMatrixX example33Snapshots`. -/
theorem example33T_mul_snapshotMatrixX_example33Snapshots :
    example33T * snapshotMatrixX example33Snapshots = Matrix.of ![![(1 : ℝ), 2], ![1, 2]] := by
  rw [snapshotMatrixX_example33Snapshots, example33T_def]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Closed form of `(example33T * snapshotMatrixX example33Snapshots).pinv`. -/
theorem pinv_example33T_mul_snapshotMatrixX_example33Snapshots :
    (example33T * snapshotMatrixX example33Snapshots).pinv =
      (1 / 10 : ℝ) • Matrix.of ![![(1 : ℝ), 1], ![2, 2]] := by
  rw [example33T_mul_snapshotMatrixX_example33Snapshots]
  let Y : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 2], ![1, 2]]
  let G : Matrix (Fin 2) (Fin 2) ℝ := (1 / 10 : ℝ) • Matrix.of ![![1, 1], ![2, 2]]
  have hYG : Y * G = Matrix.of ![![1 / 2, 1 / 2], ![1 / 2, 1 / 2]] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Y, G, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hGY : G * Y = Matrix.of ![![1 / 5, 2 / 5], ![2 / 5, 4 / 5]] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Y, G, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  refine Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr ⟨?_, ?_, ?_, ?_⟩
  · rw [hYG]; ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  · rw [hGY]; ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  · rw [hYG]; exact isHermitian_fin_two_of_offdiag (by simp)
  · rw [hGY]; exact isHermitian_fin_two_of_offdiag (by simp)

/-- Witness verifying that the transpose `(1 / 10) • ![![1, 2], ![1, 2]]` is not the
Moore–Penrose pseudoinverse of `example33T * snapshotMatrixX example33Snapshots`. -/
theorem pinv_example33T_mul_snapshotMatrixX_ne_transpose :
    (example33T * snapshotMatrixX example33Snapshots).pinv ≠
      (1 / 10 : ℝ) • Matrix.of ![![(1 : ℝ), 2], ![1, 2]] := by
  rw [pinv_example33T_mul_snapshotMatrixX_example33Snapshots]
  intro h
  have h01 := congr_fun₂ h 0 1
  norm_num at h01

/-- Witness verifying that `X.pinv * X.pinv ≠ X.pinv * X` on
`X = snapshotMatrixX example33Snapshots`. -/
theorem pinv_mul_pinv_ne_pinv_mul_example33 :
    (snapshotMatrixX example33Snapshots).pinv * (snapshotMatrixX example33Snapshots).pinv ≠
      (snapshotMatrixX example33Snapshots).pinv * snapshotMatrixX example33Snapshots := by
  rw [pinv_snapshotMatrixX_example33Snapshots, snapshotMatrixX_example33Snapshots]
  intro h
  have h01 := congr_fun₂ h 0 1
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h01

/-- Closed form of `dmdMatrix example33Snapshots`. -/
theorem dmdMatrix_example33Snapshots :
    dmdMatrix example33Snapshots = (1 / 5 : ℝ) • Matrix.of ![![(8 : ℝ), 0], ![0, 0]] := by
  rw [dmdMatrix_def, snapshotMatrixZ_example33Snapshots, pinv_snapshotMatrixX_example33Snapshots]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] ; norm_num

/-- Closed form of `dmdMatrix (transformedSnapshots example33T example33Snapshots)`. -/
theorem dmdMatrix_transformedSnapshots_example33 :
    dmdMatrix (transformedSnapshots example33T example33Snapshots) =
      (1 / 5 : ℝ) • Matrix.of ![![(4 : ℝ), 4], ![4, 4]] := by
  rw [dmdMatrix_def, snapshotMatrixZ_transformedSnapshots, snapshotMatrixX_transformedSnapshots,
    pinv_example33T_mul_snapshotMatrixX_example33Snapshots, snapshotMatrixZ_example33Snapshots,
    example33T_def]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

/-- Closed form of the conjugated transformed DMD matrix
`example33T⁻¹ * dmdMatrix (transformedSnapshots example33T example33Snapshots) * example33T`. -/
theorem example33T_inv_mul_dmdMatrix_transformedSnapshots_mul_example33T :
    example33T⁻¹ * dmdMatrix (transformedSnapshots example33T example33Snapshots) * example33T =
      (1 / 5 : ℝ) • Matrix.of ![![(8 : ℝ), 4], ![0, 0]] := by
  rw [example33T_inv, dmdMatrix_transformedSnapshots_example33, example33T_def]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] ; norm_num

/-- `dmdMatrix example33Snapshots` differs from its conjugated transformed DMD matrix on the
orthogonal complement of the snapshot range. -/
theorem dmdMatrix_example33Snapshots_ne_conj :
    dmdMatrix example33Snapshots ≠
      example33T⁻¹ * dmdMatrix (transformedSnapshots example33T example33Snapshots) *
        example33T := by
  rw [dmdMatrix_example33Snapshots,
    example33T_inv_mul_dmdMatrix_transformedSnapshots_mul_example33T]
  intro h
  have h01 := congr_fun₂ h 0 1
  norm_num at h01

/-- On the image of `snapshotMatrixX example33Snapshots`, `dmdMatrix example33Snapshots` agrees with
its conjugated transformed DMD matrix. -/
theorem dmdMatrix_example33Snapshots_mul_eq_conj_mul :
    dmdMatrix example33Snapshots * snapshotMatrixX example33Snapshots =
      example33T⁻¹ * dmdMatrix (transformedSnapshots example33T example33Snapshots) * example33T *
        snapshotMatrixX example33Snapshots :=
  (dmdMatrix_invariance_on_image example33Snapshots isUnit_example33T).1

section Remark34

open scoped Matrix.Norms.Frobenius

/-- For any invertible transformation `T`, the conjugated matrix `T * dmdMatrix x * T⁻¹` is a
Frobenius-norm minimizer for the transformed snapshot least-squares problem. -/
theorem isLeast_frobenius_norm_conj_dmdMatrix {n m : ℕ} (x : Fin (m + 1) → Fin n → ℝ)
    {T : Matrix (Fin n) (Fin n) ℝ} (hT : IsUnit T) (M : Matrix (Fin n) (Fin n) ℝ) :
    ‖snapshotMatrixZ (transformedSnapshots T x) -
        (T * dmdMatrix x * T⁻¹) * snapshotMatrixX (transformedSnapshots T x)‖ ≤
      ‖snapshotMatrixZ (transformedSnapshots T x) -
        M * snapshotMatrixX (transformedSnapshots T x)‖ := by
  refine (frobenius_norm_eq_min_iff_mul_eq (snapshotMatrixX (transformedSnapshots T x))
    (snapshotMatrixZ (transformedSnapshots T x)) (T * dmdMatrix x * T⁻¹)).mpr ?_ M
  have hTdet : IsUnit T.det := (Matrix.isUnit_iff_isUnit_det T).mp hT
  calc
    (T * dmdMatrix x * T⁻¹) * snapshotMatrixX (transformedSnapshots T x)
        = T * dmdMatrix x * (T⁻¹ * T) * snapshotMatrixX x := by
      rw [snapshotMatrixX_transformedSnapshots]; simp only [Matrix.mul_assoc]
    _ = T * snapshotMatrixZ x * (snapshotMatrixX x).pinv * snapshotMatrixX x := by
      rw [T.nonsing_inv_mul hTdet, Matrix.mul_one, dmdMatrix_def]; simp only [Matrix.mul_assoc]
    _ = (T * snapshotMatrixZ x) * ((T * snapshotMatrixX x).pinv * (T * snapshotMatrixX x)) := by
      rw [pinv_mul_left_mul_eq (snapshotMatrixX x) hT]; simp only [Matrix.mul_assoc]
    _ = (snapshotMatrixZ (transformedSnapshots T x) *
          (snapshotMatrixX (transformedSnapshots T x)).pinv) *
          snapshotMatrixX (transformedSnapshots T x) := by
      rw [snapshotMatrixZ_transformedSnapshots, snapshotMatrixX_transformedSnapshots]
      simp only [Matrix.mul_assoc]

private lemma frobenius_norm_sq_eq_trace {p q : ℕ} (A : Matrix (Fin p) (Fin q) ℝ) :
    ‖A‖ ^ 2 = (A * Aᵀ).trace := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
  simp only [Real.rpow_two, Real.norm_eq_abs, sq_abs]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, sq]

/-- In the explicit non-invariance witness, the minimum-norm DMD matrix of the transformed
snapshots has strictly smaller Frobenius norm than the conjugated minimizer
`example33T * dmdMatrix example33Snapshots * example33T⁻¹`. -/
theorem frobenius_norm_dmdMatrix_transformedSnapshots_lt_example33 :
    ‖dmdMatrix (transformedSnapshots example33T example33Snapshots)‖ <
      ‖example33T * dmdMatrix example33Snapshots * example33T⁻¹‖ := by
  have hconj : example33T * dmdMatrix example33Snapshots * example33T⁻¹ =
      (1 / 5 : ℝ) • Matrix.of ![![(8 : ℝ), 0], ![8, 0]] := by
    rw [example33T_inv, example33T_def, dmdMatrix_example33Snapshots]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  rw [dmdMatrix_transformedSnapshots_example33, hconj]
  have hsq1 : ‖(1 / 5 : ℝ) • Matrix.of ![![(4 : ℝ), 4], ![4, 4]]‖ ^ 2 = 64 / 25 := by
    rw [frobenius_norm_sq_eq_trace]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Fin.sum_univ_two, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hsq2 : ‖(1 / 5 : ℝ) • Matrix.of ![![(8 : ℝ), 0], ![8, 0]]‖ ^ 2 = 128 / 25 := by
    rw [frobenius_norm_sq_eq_trace]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Fin.sum_univ_two, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hlt : ‖(1 / 5 : ℝ) • Matrix.of ![![(4 : ℝ), 4], ![4, 4]]‖ ^ 2 <
      ‖(1 / 5 : ℝ) • Matrix.of ![![(8 : ℝ), 0], ![8, 0]]‖ ^ 2 := by rw [hsq1, hsq2]; norm_num
  nlinarith [norm_nonneg ((1 / 5 : ℝ) • Matrix.of ![![(4 : ℝ), 4], ![4, 4]]),
    norm_nonneg ((1 / 5 : ℝ) • Matrix.of ![![(8 : ℝ), 0], ![8, 0]])]

end Remark34

end ExampleAndRemark

end Papers.arxiv_2109_06765
