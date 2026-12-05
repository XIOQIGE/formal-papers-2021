module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacek Gondzio, Matti Lassas, Salla-Maaria
   Latva-Äijö, Samuli Siltanen, Filippo Zanetti, "Material-separating regularizer for
   multi-energy X-ray tomography", arXiv:2107.03535, https://arxiv.org/abs/2107.03535, DOI:
   https://doi.org/10.1088/1361-6420/ac4427. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteElement.StiffnessMatrix.Basic
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Papers.arxiv_2107_03535.DiscreteModel
public import Papers.arxiv_2107_03535.InteriorPoint

import PaperLib.LinearAlgebra.Charpoly.SylvesterResultant.Splits
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.LinearAlgebra.Eigenspace.Matrix

/-!
# Quadratic-Program Convexity and Preconditioned Normal-Equation Spectral Bounds

Formalization of Section 3 (Kronecker eigenvalue characterization, quadratic-program convexity,
normal-equation and block-preconditioner positive definiteness, and preconditioned eigenvalue
enclosure bounds for identical and distinct X-ray projection geometries) from
`main.tex` (lines 565-781).

## Main declarations

- **Kronecker eigenvalues & Rayleigh bounds**: `isSymm_kronecker`,
  `spectrum_kronecker_iff_of_splits`, `spectrum_kronecker_iff_isAlgClosed`,
  `exists_kronecker_eigenvector_of_mulVec_eq_smul`, `spectrum_kronecker_real_iff`,
  `kronecker_posSemidef_of_posSemidef`, `minEigenvalue_kronecker_mul_one_eq`,
  `maxEigenvalue_kronecker_mul_one_eq`, `dotProduct_mulVec_kronecker_one_mem_Icc`,
  `maxEigenvalue_kronecker_eq_of_posSemidef`, `dotProduct_mulVec_kronecker_mem_Icc_of_posSemidef`.
- **Kernel `K` spectrum & QP convexity**: `regKernelK_mulVec_one_one`,
  `regKernelK_mulVec_one_neg_one`, `eigenvalues_regKernelK`, `minEigenvalue_regKernelK`,
  `maxEigenvalue_regKernelK`, `minEigenvalue_regKernelK_of_nonneg`,
  `maxEigenvalue_regKernelK_of_nonneg`, `posSemidef_regKernelK_iff`, `posDef_regKernelK_iff`,
  `posSemidef_coeffMatrixL`, `posSemidef_coeffMatrixH`, `posSemidef_coeffMatrixF`,
  `isSymm_transpose_mul_self`, `posSemidef_transpose_mul_self`, `posSemidef_qpMatrixQ`,
  `posDef_qpMatrixQ`, `convexOn_qpObjective`, `convexOn_univ_qpObjective`,
  `convexOn_ipVariationalFunctional`, `convexOn_univ_ipVariationalFunctional`,
  `existsUnique_isMinOn_qpObjective`, `existsUnique_isMinOn_ipVariationalFunctional`.
- **Normal equations, preconditioner PD & Schur positivity**: `normalEqMatrix`,
  `normalEqMatrix_def`, `isSymm_normalEqMatrix`, `normalEqMatrix_eq_kronecker`,
  `normalEqMatrix_eq_kronecker_of_eq`, `preconditionerMatrix_eq_kronecker`,
  `preconditionerMatrix_eq_kronecker_of_eq`, `posDef_normalEqMatrix`, `isUnit_normalEqMatrix`,
  `posDef_preconditionerMatrix`, `isUnit_preconditionerMatrix`,
  `schurComplement_preconditionerMatrix_pos`, `preconditionerMatrix_mulVec_iff_schur_solve`.
- **Scalar ratio monotonicity & spectral norm**: `div_add_ge_div_iff_le`,
  `div_add_le_div_iff_le`, `maxEigenvalue_transpose_mul_eq_opNorm_sq`,
  `trace_transpose_mul_div_card_nonneg`, `trace_transpose_mul_div_card_le_opNorm_sq`.
- **Identical-geometry spectral bounds**: `det_coeffMatrixF`, `det_coeffMatrixF_nonneg`,
  `posDef_coeffMatrixF_iff`, `minEigenvalue_coeffMatrixF_nonneg`,
  `minEigenvalue_coeffMatrixF_pos_of_det_ne_zero`, `minEigenvalue_coeffMatrixL`,
  `maxEigenvalue_coeffMatrixL`, `minEigenvalue_coeffMatrixH`, `maxEigenvalue_coeffMatrixH`,
  `IsGenEigenpair`, `isGenEigenpair_def`, `isGenEigenpair_iff`,
  `isGenEigenpair_iff_inv_mul_mulVec`, `isGenEigenpair_iff_mem_spectrum`,
  `lemma_bound_rayleigh_mem_Icc`, `lemma_bound_eigenpair`, `lemma_bound_spectrum`.
- **Non-identical-geometry spectral bounds**: `mixedCoeffMatrix`, `mixedCoeffMatrix_def`,
  `isSymm_mixedCoeffMatrix`, `posSemidef_mixedCoeffMatrix`,
  `minEigenvalue_mixedCoeffMatrix_nonneg`, `maxEigenvalue_mixedCoeffMatrix_le`,
  `preconditionerMatrix_eq_mixedCoeffMatrix_kronecker`,
  `spectralBound_nonidentical_rayleigh_mem_Icc`, `spectralBound_nonidentical_eigenpair`,
  `spectralBound_nonidentical_spectrum`.

## Source correspondence

- Lemma 3.1 (lines 600-603): `spectrum_kronecker_iff_of_splits`,
  `spectrum_kronecker_iff_isAlgClosed`, `isSymm_kronecker`,
  `exists_kronecker_eigenvector_of_mulVec_eq_smul`, `spectrum_kronecker_real_iff`,
  `kronecker_posSemidef_of_posSemidef`, `minEigenvalue_kronecker_mul_one_eq`,
  `maxEigenvalue_kronecker_mul_one_eq`, `dotProduct_mulVec_kronecker_one_mem_Icc`,
  `maxEigenvalue_kronecker_eq_of_posSemidef`, `dotProduct_mulVec_kronecker_mem_Icc_of_posSemidef`.
- Lemma 3.2 (lines 606-613) and Equation (4) (line 150):
  `eigenvalues_regKernelK`, `posSemidef_regKernelK_iff`, `posDef_regKernelK_iff`,
  `posSemidef_coeffMatrixL`, `posSemidef_coeffMatrixH`, `posSemidef_coeffMatrixF`,
  `isSymm_transpose_mul_self`, `posSemidef_transpose_mul_self`, `posSemidef_qpMatrixQ`,
  `posDef_qpMatrixQ`, `convexOn_qpObjective`, `convexOn_univ_qpObjective`,
  `convexOn_ipVariationalFunctional`, `convexOn_univ_ipVariationalFunctional`,
  `existsUnique_isMinOn_qpObjective`, `existsUnique_isMinOn_ipVariationalFunctional`.
- Lemma 3.3 (lines 702-711) & Schur solver positivity (lines 688-693):
  `normalEqMatrix`, `normalEqMatrix_eq_kronecker`, `normalEqMatrix_eq_kronecker_of_eq`,
  `preconditionerMatrix_eq_kronecker`, `preconditionerMatrix_eq_kronecker_of_eq`,
  `posDef_normalEqMatrix`, `posDef_preconditionerMatrix`, `isUnit_preconditionerMatrix`,
  `schurComplement_preconditionerMatrix_pos`, `preconditionerMatrix_mulVec_iff_schur_solve`.
- Scalar ratio monotonicity & mean-eigenvalue bound (lines 747-749): `div_add_ge_div_iff_le`,
  `div_add_le_div_iff_le`, `maxEigenvalue_transpose_mul_eq_opNorm_sq`,
  `trace_transpose_mul_div_card_nonneg`, `trace_transpose_mul_div_card_le_opNorm_sq`.
- Lemma 3.4, Equations (26)–(27) (lines 717-751):
  `det_coeffMatrixF`, `det_coeffMatrixF_nonneg`, `minEigenvalue_coeffMatrixF_nonneg`,
  `IsGenEigenpair`, `isGenEigenpair_iff_mem_spectrum`, `lemma_bound_rayleigh_mem_Icc`,
  `lemma_bound_eigenpair`, `lemma_bound_spectrum`.
- Lemma 3.5 (lines 758-780): `mixedCoeffMatrix`,
  `minEigenvalue_mixedCoeffMatrix_nonneg`, `maxEigenvalue_mixedCoeffMatrix_le`,
  `preconditionerMatrix_eq_mixedCoeffMatrix_kronecker`,
  `spectralBound_nonidentical_rayleigh_mem_Icc`, `spectralBound_nonidentical_eigenpair`,
  `spectralBound_nonidentical_spectrum`.

## Formalization Notes

1. **Missing lower bound `-α ≤ β` in Lemma 3.2 (line 607) and Lemma 3.3 (line 703)**:
   `K = [[α, β], [β, α]]` has eigenvalues `α + β` and `α - β` (`eigenvalues_regKernelK`), so `K` is
   PSD iff `-α ≤ β ∧ β ≤ α` (`posSemidef_regKernelK_iff`), and PD of `P` also needs `0 ≤ ρL, ρH`
   and `0 < g, s`.
2. **Implicit parameter signs and positive denominator in Lemma 3.4 (line 719) and Lemma 3.5
   (line 760)**: ordering `vᵀ (K ⊗ I) v ∈ [α - β, α + β]` needs `0 ≤ β`, ratio monotonicity needs
   `0 ≤ ρ ≤ ‖A‖ ^ 2` (respectively `0 ≤ ρL ≤ ‖AL‖ ^ 2`, `0 ≤ ρH ≤ ‖AH‖ ^ 2`), and strict
   denominator positivity `0 < ρ * λ_F + α - β` (respectively `0 < λ_ρ + α - β`) is required.
-/

public section

noncomputable section

open scoped Matrix Kronecker Matrix.Norms.L2Operator

namespace Papers.arxiv_2107_03535

private lemma isHermitian_of_isSymm {ι : Type*} {A : Matrix ι ι ℝ} (hA : A.IsSymm) :
    A.IsHermitian := by
  rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]

/-! ### 1. Kronecker Product Eigenvalues and Rayleigh Bounds -/

section KroneckerSpectrum

/-- The Kronecker product of two symmetric matrices is symmetric. -/
theorem isSymm_kronecker {R m n : Type*} [Mul R] {T : Matrix m m R} {Z : Matrix n n R}
    (hT : T.IsSymm) (hZ : Z.IsSymm) : (T ⊗ₖ Z).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_kronecker, hT.eq, hZ.eq]

private lemma mem_spectrum_iff_mem_roots_charpoly {K ι : Type*} [Field K] [Fintype ι]
    [DecidableEq ι] (M : Matrix ι ι K) (μ : K) :
    μ ∈ spectrum K M ↔ μ ∈ M.charpoly.roots := by
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly,
    Polynomial.mem_roots (Matrix.charpoly_monic M).ne_zero]

/-- Over a field `K`, if the characteristic polynomials of `T` and `Z` split, the eigenvalues of
`T ⊗ₖ Z` are the products `t * z` of eigenvalues of `T` and `Z`. -/
theorem spectrum_kronecker_iff_of_splits {K m n : Type*} [Field K]
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {T : Matrix m m K} {Z : Matrix n n K}
    (hT : T.charpoly.Splits) (hZ : Z.charpoly.Splits) (lam : K) :
    lam ∈ spectrum K (T ⊗ₖ Z) ↔ ∃ t ∈ spectrum K T, ∃ z ∈ spectrum K Z, lam = t * z := by
  rw [mem_spectrum_iff_mem_roots_charpoly (T ⊗ₖ Z) lam, Matrix.charpoly_kronecker_of_splits hT hZ]
  have hprod : (((T.charpoly.roots ×ˢ Z.charpoly.roots).map
      fun pq : K × K ↦ Polynomial.X - Polynomial.C (pq.1 * pq.2)).prod) =
      (((T.charpoly.roots ×ˢ Z.charpoly.roots).map fun pq : K × K ↦ pq.1 * pq.2).map
        fun a : K ↦ Polynomial.X - Polynomial.C a).prod := by rw [Multiset.map_map]; rfl
  rw [hprod, Polynomial.roots_multiset_prod_X_sub_C, Multiset.mem_map]
  simp only [Multiset.mem_product, Prod.exists]
  exact ⟨fun ⟨t, z, ⟨ht, hz⟩, htz⟩ ↦ ⟨t, (mem_spectrum_iff_mem_roots_charpoly T t).mpr ht,
      z, (mem_spectrum_iff_mem_roots_charpoly Z z).mpr hz, htz.symm⟩,
    fun ⟨t, ht, z, hz, htz⟩ ↦ ⟨t, z, ⟨(mem_spectrum_iff_mem_roots_charpoly T t).mp ht,
      (mem_spectrum_iff_mem_roots_charpoly Z z).mp hz⟩, htz.symm⟩⟩

/-- Over an algebraically closed field `K`, `lam ∈ spectrum K (T ⊗ₖ Z)` iff `lam = t * z` for some
`t ∈ spectrum K T` and `z ∈ spectrum K Z`. -/
theorem spectrum_kronecker_iff_isAlgClosed {K m n : Type*} [Field K] [IsAlgClosed K]
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (T : Matrix m m K) (Z : Matrix n n K) (lam : K) :
    lam ∈ spectrum K (T ⊗ₖ Z) ↔ ∃ t ∈ spectrum K T, ∃ z ∈ spectrum K Z, lam = t * z :=
  spectrum_kronecker_iff_of_splits (IsAlgClosed.splits T.charpoly)
    (IsAlgClosed.splits Z.charpoly) lam

/-- Explicit tensor-product eigenvector of `T ⊗ₖ Z` with eigenvalue `t * z` constructed from
nonzero eigenvectors `u` of `T` and `v` of `Z`. -/
theorem exists_kronecker_eigenvector_of_mulVec_eq_smul {R m n : Type*} [CommRing R] [IsDomain R]
    [Fintype m] [Fintype n] {T : Matrix m m R} {Z : Matrix n n R}
    {u : m → R} {v : n → R} {t z : R}
    (hu_ne : u ≠ 0) (hu : T *ᵥ u = t • u) (hv_ne : v ≠ 0) (hv : Z *ᵥ v = z • v) :
    (fun ij : m × n ↦ u ij.1 * v ij.2) ≠ 0 ∧
      (T ⊗ₖ Z) *ᵥ (fun ij : m × n ↦ u ij.1 * v ij.2) =
        (t * z) • fun ij : m × n ↦ u ij.1 * v ij.2 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hu_ne
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hv_ne
  exact ⟨fun h0 ↦ mul_ne_zero hi hj (congrFun h0 (i, j)),
    Matrix.kronecker_mulVec_mul_of_mulVec_eq_smul hu hv⟩

/-- For real symmetric matrices `T` and `Z`, `lam ∈ spectrum ℝ (T ⊗ₖ Z)` iff `lam = t * z` for
some `t ∈ spectrum ℝ T` and `z ∈ spectrum ℝ Z`, with the reverse implication witnessed by an
explicit Kronecker-product eigenvector. -/
theorem spectrum_kronecker_real_iff {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {T : Matrix m m ℝ} {Z : Matrix n n ℝ}
    (hT : T.IsSymm) (hZ : Z.IsSymm) (lam : ℝ) :
    lam ∈ spectrum ℝ (T ⊗ₖ Z) ↔ ∃ t ∈ spectrum ℝ T, ∃ z ∈ spectrum ℝ Z, lam = t * z := by
  refine ⟨(spectrum_kronecker_iff_of_splits (isHermitian_of_isSymm hT).splits_charpoly
    (isHermitian_of_isSymm hZ).splits_charpoly lam).mp, fun ⟨t, ht, z, hz, hlam⟩ ↦ ?_⟩
  subst hlam
  obtain ⟨u, hu_ne, hu_eig⟩ := Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mp ht
  obtain ⟨v, hv_ne, hv_eig⟩ := Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mp hz
  exact Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mpr
    ⟨_, exists_kronecker_eigenvector_of_mulVec_eq_smul hu_ne hu_eig hv_ne hv_eig⟩

private lemma dotProduct_self_pos_of_ne_zero {ι : Type*} [Fintype ι] {v : ι → ℝ} (hv : v ≠ 0) :
    0 < v ⬝ᵥ v := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
  exact Finset.sum_pos' (fun j _ ↦ mul_self_nonneg (v j))
    ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩

private lemma posSemidef_eigenvalue_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosSemidef) {μ : ℝ} (hμ : μ ∈ spectrum ℝ A) : 0 ≤ μ := by
  obtain ⟨v, hv_ne, hv_eig⟩ := Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mp hμ
  have hnn : 0 ≤ v ⬝ᵥ (A *ᵥ v) := by simpa only [star_trivial] using hA.dotProduct_mulVec_nonneg v
  rw [hv_eig, dotProduct_smul, smul_eq_mul] at hnn
  exact nonneg_of_mul_nonneg_left hnn (dotProduct_self_pos_of_ne_zero hv_ne)

private lemma posSemidef_of_isSymm_spectrum_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsSymm) (hspec : ∀ μ ∈ spectrum ℝ A, 0 ≤ μ) : A.PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_of_isSymm hA) fun x ↦ ?_
  rw [star_trivial]
  by_cases hne : Nonempty ι
  · obtain ⟨v, hv1, heig⟩ := hA.exists_unit_eigenvector_minEigenvalue
    have hv_ne : v ≠ 0 := fun h0 ↦ by simp [h0] at hv1
    have hmin_mem : hA.minEigenvalue ∈ spectrum ℝ A :=
      Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨v, hv_ne, heig⟩
    have hxx : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (x i)
    exact le_trans (mul_nonneg (hspec _ hmin_mem) hxx) (hA.minEigenvalue_mul_dotProduct_le x)
  · rw [not_nonempty_iff] at hne; simp [dotProduct]

/-- The Kronecker product of two real positive-semidefinite matrices is positive semidefinite. -/
theorem kronecker_posSemidef_of_posSemidef {m n : Type*} [Finite m] [Finite n]
    {T : Matrix m m ℝ} {Z : Matrix n n ℝ} (hT : T.PosSemidef) (hZ : Z.PosSemidef) :
    (T ⊗ₖ Z).PosSemidef := by
  classical
  cases nonempty_fintype m; cases nonempty_fintype n
  refine posSemidef_of_isSymm_spectrum_nonneg
    (isSymm_kronecker hT.isHermitian.isSymm hZ.isHermitian.isSymm) fun lam hlam ↦ ?_
  obtain ⟨t, ht, z, hz, rfl⟩ :=
    (spectrum_kronecker_real_iff hT.isHermitian.isSymm hZ.isHermitian.isSymm lam).mp hlam
  exact mul_nonneg (posSemidef_eigenvalue_nonneg hT ht) (posSemidef_eigenvalue_nonneg hZ hz)

private lemma eq_one_of_mem_spectrum_one {n : Type*} [Fintype n] [DecidableEq n]
    {z : ℝ} (hz : z ∈ spectrum ℝ (1 : Matrix n n ℝ)) : z = 1 := by
  obtain ⟨v, hv_ne, hv_eig⟩ := Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mp hz
  rw [Matrix.one_mulVec] at hv_eig
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hv_ne
  have hj' := congrFun hv_eig j
  simp only [Pi.smul_apply, smul_eq_mul] at hj'
  exact mul_right_cancel₀ hj (by linarith)

private lemma exists_kronecker_one_eigenvector {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] [Nonempty n] {T : Matrix m m ℝ} {u : m → ℝ} {t : ℝ}
    (hu_ne : u ≠ 0) (hu : T *ᵥ u = t • u) :
    ∃ w : m × n → ℝ, w ≠ 0 ∧ (T ⊗ₖ (1 : Matrix n n ℝ)) *ᵥ w = t • w := by
  obtain ⟨j₀⟩ := ‹Nonempty n›
  let e : n → ℝ := Pi.single j₀ 1
  have he_ne : e ≠ 0 := fun h0 ↦ by simpa [e] using congrFun h0 j₀
  have he_eig : (1 : Matrix n n ℝ) *ᵥ e = (1 : ℝ) • e := by rw [Matrix.one_mulVec, one_smul]
  obtain ⟨hw_ne, hw_eig⟩ :=
    exists_kronecker_eigenvector_of_mulVec_eq_smul hu_ne hu he_ne he_eig
  exact ⟨_, hw_ne, by rwa [mul_one] at hw_eig⟩

/-- On nonempty finite index types, the minimum eigenvalue of `T ⊗ₖ 1` equals `hT.minEigenvalue`. -/
theorem minEigenvalue_kronecker_mul_one_eq {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    [Nonempty m] [Nonempty n] {T : Matrix m m ℝ} (hT : T.IsSymm) :
    (isSymm_kronecker hT (Matrix.isSymm_one (n := n) (α := ℝ))).minEigenvalue =
      hT.minEigenvalue := by
  classical
  let hTZ := isSymm_kronecker hT (Matrix.isSymm_one (n := n) (α := ℝ))
  refine le_antisymm ?_ ?_
  · obtain ⟨u, hu1, hu_eig⟩ := hT.exists_unit_eigenvector_minEigenvalue
    obtain ⟨w, hw_ne, hw_eig⟩ :=
      exists_kronecker_one_eigenvector (n := n) (fun h0 ↦ by simp [h0] at hu1) hu_eig
    exact (hTZ.eigenvalue_mem_Icc_of_mulVec_eq_smul hw_ne hw_eig).1
  · obtain ⟨w, hw1, hw_eig⟩ := hTZ.exists_unit_eigenvector_minEigenvalue
    have hmem : hTZ.minEigenvalue ∈ spectrum ℝ (T ⊗ₖ (1 : Matrix n n ℝ)) :=
      Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨w, fun h0 ↦ by simp [h0] at hw1, hw_eig⟩
    obtain ⟨t, ht, z, hz, htz⟩ :=
      (spectrum_kronecker_real_iff hT (Matrix.isSymm_one (n := n) (α := ℝ)) _).mp hmem
    rw [htz, eq_one_of_mem_spectrum_one hz, mul_one]
    obtain ⟨u, hu_ne, hu_eig⟩ := Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mp ht
    exact (hT.eigenvalue_mem_Icc_of_mulVec_eq_smul hu_ne hu_eig).1

/-- On nonempty finite index types, the maximum eigenvalue of `T ⊗ₖ 1` equals `hT.maxEigenvalue`. -/
theorem maxEigenvalue_kronecker_mul_one_eq {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    [Nonempty m] [Nonempty n] {T : Matrix m m ℝ} (hT : T.IsSymm) :
    (isSymm_kronecker hT (Matrix.isSymm_one (n := n) (α := ℝ))).maxEigenvalue =
      hT.maxEigenvalue := by
  classical
  let hTZ := isSymm_kronecker hT (Matrix.isSymm_one (n := n) (α := ℝ))
  refine le_antisymm ?_ ?_
  · obtain ⟨w, hw1, hw_eig⟩ := hTZ.exists_unit_eigenvector_maxEigenvalue
    have hmem : hTZ.maxEigenvalue ∈ spectrum ℝ (T ⊗ₖ (1 : Matrix n n ℝ)) :=
      Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨w, fun h0 ↦ by simp [h0] at hw1, hw_eig⟩
    obtain ⟨t, ht, z, hz, htz⟩ :=
      (spectrum_kronecker_real_iff hT (Matrix.isSymm_one (n := n) (α := ℝ)) _).mp hmem
    rw [htz, eq_one_of_mem_spectrum_one hz, mul_one]
    obtain ⟨u, hu_ne, hu_eig⟩ := Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mp ht
    exact (hT.eigenvalue_mem_Icc_of_mulVec_eq_smul hu_ne hu_eig).2
  · obtain ⟨u, hu1, hu_eig⟩ := hT.exists_unit_eigenvector_maxEigenvalue
    obtain ⟨w, hw_ne, hw_eig⟩ :=
      exists_kronecker_one_eigenvector (n := n) (fun h0 ↦ by simp [h0] at hu1) hu_eig
    exact (hTZ.eigenvalue_mem_Icc_of_mulVec_eq_smul hw_ne hw_eig).2

/-- Rayleigh quotient interval for `T ⊗ₖ 1` on nonempty finite index types. -/
theorem dotProduct_mulVec_kronecker_one_mem_Icc {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] [Nonempty m] [Nonempty n] {T : Matrix m m ℝ} (hT : T.IsSymm)
    (v : m × n → ℝ) :
    v ⬝ᵥ ((T ⊗ₖ (1 : Matrix n n ℝ)) *ᵥ v) ∈
      Set.Icc (hT.minEigenvalue * (v ⬝ᵥ v)) (hT.maxEigenvalue * (v ⬝ᵥ v)) := by
  let hTZ := isSymm_kronecker hT (Matrix.isSymm_one (n := n) (α := ℝ))
  exact ⟨by simpa only [minEigenvalue_kronecker_mul_one_eq hT] using
      hTZ.minEigenvalue_mul_dotProduct_le v,
    by simpa only [maxEigenvalue_kronecker_mul_one_eq hT] using
      hTZ.dotProduct_mulVec_le_maxEigenvalue_mul v⟩

/-- On nonempty finite index types, the maximum eigenvalue of `T ⊗ₖ Z` for positive-semidefinite
`T` and `Z` equals `hT.maxEigenvalue * hZ.maxEigenvalue`. -/
theorem maxEigenvalue_kronecker_eq_of_posSemidef {m n : Type*} [Fintype m] [Fintype n]
    [Nonempty m] [Nonempty n] {T : Matrix m m ℝ} {Z : Matrix n n ℝ}
    (hT : T.IsSymm) (hZ : Z.IsSymm) (hT_psd : T.PosSemidef) (hZ_psd : Z.PosSemidef) :
    (isSymm_kronecker hT hZ).maxEigenvalue = hT.maxEigenvalue * hZ.maxEigenvalue := by
  classical
  let hTZ := isSymm_kronecker hT hZ
  refine le_antisymm ?_ ?_
  · obtain ⟨w, hw1, hw_eig⟩ := hTZ.exists_unit_eigenvector_maxEigenvalue
    have hmem : hTZ.maxEigenvalue ∈ spectrum ℝ (T ⊗ₖ Z) :=
      Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨w, fun h0 ↦ by simp [h0] at hw1, hw_eig⟩
    obtain ⟨t, ht, z, hz, htz⟩ := (spectrum_kronecker_real_iff hT hZ _).mp hmem
    obtain ⟨u, hu_ne, hu_eig⟩ := Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mp ht
    obtain ⟨v, hv_ne, hv_eig⟩ := Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mp hz
    have ht_le := (hT.eigenvalue_mem_Icc_of_mulVec_eq_smul hu_ne hu_eig).2
    have hz_le := (hZ.eigenvalue_mem_Icc_of_mulVec_eq_smul hv_ne hv_eig).2
    rw [htz]
    exact mul_le_mul ht_le hz_le (posSemidef_eigenvalue_nonneg hZ_psd hz)
      (le_trans (posSemidef_eigenvalue_nonneg hT_psd ht) ht_le)
  · obtain ⟨u, hu1, hu_eig⟩ := hT.exists_unit_eigenvector_maxEigenvalue
    obtain ⟨v, hv1, hv_eig⟩ := hZ.exists_unit_eigenvector_maxEigenvalue
    obtain ⟨hw_ne, hw_eig⟩ := exists_kronecker_eigenvector_of_mulVec_eq_smul
      (fun h0 ↦ by simp [h0] at hu1) hu_eig (fun h0 ↦ by simp [h0] at hv1) hv_eig
    exact (hTZ.eigenvalue_mem_Icc_of_mulVec_eq_smul hw_ne hw_eig).2

/-- Rayleigh quotient interval `[0, (λ_max(T) * λ_max(Z)) * (v ⬝ᵥ v)]` for `T ⊗ₖ Z` when `T` and
`Z` are real positive-semidefinite matrices on nonempty finite index types. -/
theorem dotProduct_mulVec_kronecker_mem_Icc_of_posSemidef {m n : Type*} [Fintype m] [Fintype n]
    [Nonempty m] [Nonempty n] {T : Matrix m m ℝ} {Z : Matrix n n ℝ}
    (hT : T.IsSymm) (hZ : Z.IsSymm) (hT_psd : T.PosSemidef) (hZ_psd : Z.PosSemidef)
    (v : m × n → ℝ) :
    v ⬝ᵥ ((T ⊗ₖ Z) *ᵥ v) ∈ Set.Icc 0 ((hT.maxEigenvalue * hZ.maxEigenvalue) * (v ⬝ᵥ v)) :=
  ⟨by simpa only [star_trivial] using
      (kronecker_posSemidef_of_posSemidef hT_psd hZ_psd).dotProduct_mulVec_nonneg v,
    by simpa only [maxEigenvalue_kronecker_eq_of_posSemidef hT hZ hT_psd hZ_psd] using
      (isSymm_kronecker hT hZ).dotProduct_mulVec_le_maxEigenvalue_mul v⟩

end KroneckerSpectrum

/-! ### 2. Regularization Kernel Spectrum, PSD Hessian, and QP Convexity -/

section QPConvexity

/-- `![1, 1]` is an eigenvector of `regKernelK α β` with eigenvalue `α + β`. -/
theorem regKernelK_mulVec_one_one (α β : ℝ) :
    regKernelK α β *ᵥ ![1, 1] = (α + β) • ![1, 1] := by
  ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, add_comm]

/-- `![1, -1]` is an eigenvector of `regKernelK α β` with eigenvalue `α - β`. -/
theorem regKernelK_mulVec_one_neg_one (α β : ℝ) :
    regKernelK α β *ᵥ ![1, -1] = (α - β) • ![1, -1] := by
  ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

private lemma vec_one_one_ne_zero : (![1, 1] : Fin 2 → ℝ) ≠ 0 := fun h ↦ by
  simpa using congrFun h 0

private lemma vec_one_neg_one_ne_zero : (![1, -1] : Fin 2 → ℝ) ≠ 0 := fun h ↦ by
  simpa using congrFun h 0

/-- The real spectrum of `regKernelK α β = [[α, β], [β, α]]` is `{α + β, α - β}`. -/
theorem eigenvalues_regKernelK (α β : ℝ) :
    spectrum ℝ (regKernelK α β) = {α + β, α - β} := by
  ext lam
  rw [Matrix.mem_spectrum_iff_exists_mulVec_eq_smul, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨v, hv_ne, hv⟩ ↦ ?_, fun h ↦ ?_⟩
  · have h0 := congrFun hv 0
    have h1 := congrFun hv 1
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
      regKernelK_apply_zero_zero, regKernelK_apply_zero_one, regKernelK_apply_one_zero,
      regKernelK_apply_one_one, Pi.smul_apply, smul_eq_mul] at h0 h1
    by_contra hnot
    push Not at hnot
    have hv_sum : v 0 + v 1 = 0 :=
      (mul_eq_zero.mp (show (lam - (α + β)) * (v 0 + v 1) = 0 by linarith)).resolve_left
        (sub_ne_zero.mpr hnot.1)
    have hv_diff : v 0 - v 1 = 0 :=
      (mul_eq_zero.mp (show (lam - (α - β)) * (v 0 - v 1) = 0 by linarith)).resolve_left
        (sub_ne_zero.mpr hnot.2)
    have hv0 : v 0 = 0 := by linarith
    have hv1 : v 1 = 0 := by linarith
    exact hv_ne (by ext i; fin_cases i <;> simp [hv0, hv1])
  · rcases h with rfl | rfl
    · exact ⟨![1, 1], vec_one_one_ne_zero, regKernelK_mulVec_one_one α β⟩
    · exact ⟨![1, -1], vec_one_neg_one_ne_zero, regKernelK_mulVec_one_neg_one α β⟩

private lemma dotProduct_regKernelK (α β : ℝ) (x : Fin 2 → ℝ) :
    x ⬝ᵥ (regKernelK α β *ᵥ x) =
      ((α + β) / 2) * (x 0 + x 1) ^ 2 + ((α - β) / 2) * (x 0 - x 1) ^ 2 := by
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Fin.isValue, regKernelK_apply_zero_zero,
    regKernelK_apply_zero_one, regKernelK_apply_one_zero, regKernelK_apply_one_one]
  ring

/-- The minimum eigenvalue of `regKernelK α β` is `min (α + β) (α - β)`. -/
theorem minEigenvalue_regKernelK (α β : ℝ) :
    (isSymm_regKernelK α β).minEigenvalue = min (α + β) (α - β) := by
  refine le_antisymm
    (le_min ((isSymm_regKernelK α β).eigenvalue_mem_Icc_of_mulVec_eq_smul
        vec_one_one_ne_zero (regKernelK_mulVec_one_one α β)).1
      ((isSymm_regKernelK α β).eigenvalue_mem_Icc_of_mulVec_eq_smul
        vec_one_neg_one_ne_zero (regKernelK_mulVec_one_neg_one α β)).1) ?_
  refine (isSymm_regKernelK α β).le_minEigenvalue_of_forall_dotProduct_le fun x ↦ ?_
  rw [dotProduct_regKernelK]; simp only [dotProduct, Fin.sum_univ_two, Fin.isValue]
  have hsum_id : (x 0 + x 1) ^ 2 + (x 0 - x 1) ^ 2 = 2 * (x 0 * x 0 + x 1 * x 1) := by ring
  nlinarith [min_le_left (α + β) (α - β), min_le_right (α + β) (α - β),
    sq_nonneg (x 0 + x 1), sq_nonneg (x 0 - x 1)]

/-- The maximum eigenvalue of `regKernelK α β` is `max (α + β) (α - β)`. -/
theorem maxEigenvalue_regKernelK (α β : ℝ) :
    (isSymm_regKernelK α β).maxEigenvalue = max (α + β) (α - β) := by
  refine le_antisymm ?_
    (max_le ((isSymm_regKernelK α β).eigenvalue_mem_Icc_of_mulVec_eq_smul
        vec_one_one_ne_zero (regKernelK_mulVec_one_one α β)).2
      ((isSymm_regKernelK α β).eigenvalue_mem_Icc_of_mulVec_eq_smul
        vec_one_neg_one_ne_zero (regKernelK_mulVec_one_neg_one α β)).2)
  refine (isSymm_regKernelK α β).maxEigenvalue_le_of_forall_le_dotProduct fun x ↦ ?_
  rw [dotProduct_regKernelK]; simp only [dotProduct, Fin.sum_univ_two, Fin.isValue]
  have hsum_id : (x 0 + x 1) ^ 2 + (x 0 - x 1) ^ 2 = 2 * (x 0 * x 0 + x 1 * x 1) := by ring
  nlinarith [le_max_left (α + β) (α - β), le_max_right (α + β) (α - β),
    sq_nonneg (x 0 + x 1), sq_nonneg (x 0 - x 1)]

/-- For `0 ≤ β`, the minimum eigenvalue of `regKernelK α β` is `α - β`. -/
theorem minEigenvalue_regKernelK_of_nonneg (α : ℝ) {β : ℝ} (hβ : 0 ≤ β) :
    (isSymm_regKernelK α β).minEigenvalue = α - β := by
  rw [minEigenvalue_regKernelK, min_eq_right (by linarith)]

/-- For `0 ≤ β`, the maximum eigenvalue of `regKernelK α β` is `α + β`. -/
theorem maxEigenvalue_regKernelK_of_nonneg (α : ℝ) {β : ℝ} (hβ : 0 ≤ β) :
    (isSymm_regKernelK α β).maxEigenvalue = α + β := by
  rw [maxEigenvalue_regKernelK, max_eq_left (by linarith)]

/-- Sharp characterization: `regKernelK α β` is positive semidefinite iff `-α ≤ β ∧ β ≤ α`. -/
theorem posSemidef_regKernelK_iff (α β : ℝ) :
    (regKernelK α β).PosSemidef ↔ -α ≤ β ∧ β ≤ α := by
  refine ⟨fun h ↦ ?_, fun ⟨hlo, hhi⟩ ↦ ?_⟩
  · have h1 := posSemidef_eigenvalue_nonneg h
      (by rw [eigenvalues_regKernelK]; exact Set.mem_insert _ _)
    have h2 := posSemidef_eigenvalue_nonneg h
      (by rw [eigenvalues_regKernelK]; exact Set.mem_insert_of_mem _ rfl)
    exact ⟨by linarith, by linarith⟩
  · refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_regKernelK α β) fun x ↦ ?_
    rw [star_trivial, dotProduct_regKernelK]
    exact add_nonneg (mul_nonneg (by linarith) (sq_nonneg _))
      (mul_nonneg (by linarith) (sq_nonneg _))

/-- Sharp characterization: `regKernelK α β` is positive definite iff `-α < β ∧ β < α`. -/
theorem posDef_regKernelK_iff (α β : ℝ) :
    (regKernelK α β).PosDef ↔ -α < β ∧ β < α := by
  refine ⟨fun h ↦ ?_, fun ⟨hlo, hhi⟩ ↦
    Matrix.PosDef.of_dotProduct_mulVec_pos (isHermitian_regKernelK α β) fun x hx ↦ ?_⟩
  · have h1 : (0 : ℝ) < ![1, 1] ⬝ᵥ (regKernelK α β *ᵥ ![1, 1]) := by
      simpa only [star_trivial] using h.dotProduct_mulVec_pos vec_one_one_ne_zero
    have h2 : (0 : ℝ) < ![1, -1] ⬝ᵥ (regKernelK α β *ᵥ ![1, -1]) := by
      simpa only [star_trivial] using h.dotProduct_mulVec_pos vec_one_neg_one_ne_zero
    rw [regKernelK_mulVec_one_one, dotProduct_smul, smul_eq_mul] at h1
    rw [regKernelK_mulVec_one_neg_one, dotProduct_smul, smul_eq_mul] at h2
    have h1' : (![1, 1] : Fin 2 → ℝ) ⬝ᵥ ![1, 1] = 2 := by norm_num [dotProduct]
    have h2' : (![1, -1] : Fin 2 → ℝ) ⬝ᵥ ![1, -1] = 2 := by norm_num [dotProduct]
    rw [h1'] at h1; rw [h2'] at h2
    exact ⟨by linarith, by linarith⟩
  · rw [star_trivial, dotProduct_regKernelK]
    have hx0 : 0 < x ⬝ᵥ x := dotProduct_self_pos_of_ne_zero hx
    simp only [dotProduct, Fin.sum_univ_two, Fin.isValue] at hx0
    have hm : 0 < min ((α + β) / 2) ((α - β) / 2) := lt_min (by linarith) (by linarith)
    have hid : (x 0 + x 1) ^ 2 + (x 0 - x 1) ^ 2 = 2 * (x 0 * x 0 + x 1 * x 1) := by ring
    have hpos : 0 < min ((α + β) / 2) ((α - β) / 2) *
        ((x 0 + x 1) ^ 2 + (x 0 - x 1) ^ 2) := mul_pos hm (by linarith)
    linarith [mul_le_mul_of_nonneg_right (min_le_left ((α + β) / 2) ((α - β) / 2))
        (sq_nonneg (x 0 + x 1)),
      mul_le_mul_of_nonneg_right (min_le_right ((α + β) / 2) ((α - β) / 2))
        (sq_nonneg (x 0 - x 1))]

private lemma coeffMatrixH_eq_coeffMatrixL (a b : ℝ) : coeffMatrixH a b = coeffMatrixL a b := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- The low-energy outer-product matrix `coeffMatrixL c₁₁ c₁₂` is positive semidefinite. -/
theorem posSemidef_coeffMatrixL (c₁₁ c₁₂ : ℝ) : (coeffMatrixL c₁₁ c₁₂).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (isHermitian_of_isSymm (isSymm_coeffMatrixL c₁₁ c₁₂)) fun x ↦ ?_
  rw [star_trivial]
  have hsq : x ⬝ᵥ (coeffMatrixL c₁₁ c₁₂ *ᵥ x) = (c₁₁ * x 0 + c₁₂ * x 1) ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Fin.isValue,
      coeffMatrixL_apply_zero_zero, coeffMatrixL_apply_zero_one, coeffMatrixL_apply_one_zero,
      coeffMatrixL_apply_one_one]; ring
  rw [hsq]; exact sq_nonneg _

/-- The high-energy outer-product matrix `coeffMatrixH c₂₁ c₂₂` is positive semidefinite. -/
theorem posSemidef_coeffMatrixH (c₂₁ c₂₂ : ℝ) : (coeffMatrixH c₂₁ c₂₂).PosSemidef := by
  simpa only [coeffMatrixH_eq_coeffMatrixL] using posSemidef_coeffMatrixL c₂₁ c₂₂

/-- The combined attenuation matrix `coeffMatrixF c₁₁ c₁₂ c₂₁ c₂₂` is positive semidefinite. -/
theorem posSemidef_coeffMatrixF (c₁₁ c₁₂ c₂₁ c₂₂ : ℝ) :
    (coeffMatrixF c₁₁ c₁₂ c₂₁ c₂₂).PosSemidef := by
  rw [coeffMatrixF_def]
  exact (posSemidef_coeffMatrixL c₁₁ c₁₂).add (posSemidef_coeffMatrixH c₂₁ c₂₂)

/-- Every Gram matrix `Aᵀ * A` of a real rectangular matrix is symmetric. -/
theorem isSymm_transpose_mul_self {m n : Type*} [Fintype m] (A : Matrix m n ℝ) :
    (Aᵀ * A).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]

/-- Every Gram matrix `Aᵀ * A` of a real rectangular matrix on a finite column type is PSD. -/
theorem posSemidef_transpose_mul_self {m n : Type*} [Fintype m] [Finite n] (A : Matrix m n ℝ) :
    (Aᵀ * A).PosSemidef := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_conjTranspose_mul_self A

/-- Under `-α ≤ β ∧ β ≤ α`, the quadratic-program Hessian `qpMatrixQ` is positive semidefinite. -/
theorem posSemidef_qpMatrixQ {ιM ιN : Type*} [Fintype ιM] [Finite ιN] [DecidableEq ιN]
    (c₁₁ c₁₂ c₂₁ c₂₂ : ℝ) (AL AH : Matrix ιM ιN ℝ) {α β : ℝ} (hαβ : -α ≤ β ∧ β ≤ α) :
    (qpMatrixQ c₁₁ c₁₂ c₂₁ c₂₂ AL AH α β).PosSemidef := by
  rw [qpMatrixQ_eq_kronecker]
  exact ((kronecker_posSemidef_of_posSemidef (posSemidef_coeffMatrixL c₁₁ c₁₂)
      (posSemidef_transpose_mul_self AL)).add
    (kronecker_posSemidef_of_posSemidef (posSemidef_coeffMatrixH c₂₁ c₂₂)
      (posSemidef_transpose_mul_self AH))).add
    (kronecker_posSemidef_of_posSemidef ((posSemidef_regKernelK_iff α β).mpr hαβ)
      Matrix.PosSemidef.one)

private lemma dotProduct_qpMatrixQ2_eq {ιN : Type*} [Fintype ιN] [DecidableEq ιN]
    (α β : ℝ) (x : Fin 2 × ιN → ℝ) :
    x ⬝ᵥ (qpMatrixQ2 ιN α β *ᵥ x) =
      ∑ i : ιN, (((α + β) / 2) * (x (0, i) + x (1, i)) ^ 2 +
        ((α - β) / 2) * (x (0, i) - x (1, i)) ^ 2) := by
  rw [qpMatrixQ2_eq_smul_one_add, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    ← materialSepPenalty_eq_dotProduct_swapBlockMatrix, materialSepPenalty_eq_two_mul_sum]
  simp only [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.isValue, firstBlock_apply,
    secondBlock_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

private lemma sub_abs_mul_dotProduct_le_qpMatrixQ2 {ιN : Type*} [Fintype ιN] [DecidableEq ιN]
    (α β : ℝ) (x : Fin 2 × ιN → ℝ) :
    (α - |β|) * (x ⬝ᵥ x) ≤ x ⬝ᵥ (qpMatrixQ2 ιN α β *ᵥ x) := by
  have hdot : (α - |β|) * (x ⬝ᵥ x) =
      ∑ i : ιN, (α - |β|) * (x (0, i) * x (0, i) + x (1, i) * x (1, i)) := by
    simp only [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.isValue,
      ← Finset.sum_add_distrib, Finset.mul_sum]
  rw [dotProduct_qpMatrixQ2_eq, hdot]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have h1 : (α - |β|) / 2 ≤ (α + β) / 2 := by linarith [neg_le_abs β]
  have h2 : (α - |β|) / 2 ≤ (α - β) / 2 := by linarith [le_abs_self β]
  have hid : (α - |β|) * (x (0, i) * x (0, i) + x (1, i) * x (1, i)) =
      ((α - |β|) / 2) * (x (0, i) + x (1, i)) ^ 2 +
        ((α - |β|) / 2) * (x (0, i) - x (1, i)) ^ 2 := by ring
  rw [hid]
  exact add_le_add (mul_le_mul_of_nonneg_right h1 (sq_nonneg _))
    (mul_le_mul_of_nonneg_right h2 (sq_nonneg _))

/-- Under `-α < β ∧ β < α`, the quadratic-program Hessian `qpMatrixQ` is positive definite. -/
theorem posDef_qpMatrixQ {ιM ιN : Type*} [Fintype ιM] [Finite ιN] [DecidableEq ιN]
    (c₁₁ c₁₂ c₂₁ c₂₂ : ℝ) (AL AH : Matrix ιM ιN ℝ) {α β : ℝ} (hαβ : -α < β ∧ β < α) :
    (qpMatrixQ c₁₁ c₁₂ c₂₁ c₂₂ AL AH α β).PosDef := by
  cases nonempty_fintype ιN
  have hc : 0 < α - |β| := by linarith [abs_lt.mpr hαβ]
  have hQ1 : (qpMatrixQ1 c₁₁ c₁₂ c₂₁ c₂₂ AL AH).PosSemidef := by
    rw [qpMatrixQ1_eq_transpose_mul]; exact posSemidef_transpose_mul_self _
  have hQ2 : (qpMatrixQ2 ιN α β).PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos (isHermitian_qpMatrixQ2 ιN α β) fun x hx ↦ ?_
    rw [star_trivial]
    exact lt_of_lt_of_le (mul_pos hc (dotProduct_self_pos_of_ne_zero hx))
      (sub_abs_mul_dotProduct_le_qpMatrixQ2 α β x)
  rw [qpMatrixQ_def]
  exact Matrix.PosDef.posSemidef_add hQ1 hQ2

private lemma quadForm_convex_ineq {ι : Type*} [Fintype ι] {Q : Matrix ι ι ℝ}
    (hQ : Q.PosSemidef) (x y : ι → ℝ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    (a • x + b • y) ⬝ᵥ (Q *ᵥ (a • x + b • y)) ≤
      a * (x ⬝ᵥ (Q *ᵥ x)) + b * (y ⬝ᵥ (Q *ᵥ y)) := by
  have hsym : x ⬝ᵥ (Q *ᵥ y) = y ⬝ᵥ (Q *ᵥ x) := by
    rw [← hQ.isHermitian.isSymm.dotProduct_mulVec_comm, dotProduct_comm]
  have hdiff_nn : 0 ≤ (x - y) ⬝ᵥ (Q *ᵥ (x - y)) := by
    simpa only [star_trivial] using hQ.dotProduct_mulVec_nonneg (x - y)
  have hid : a * (x ⬝ᵥ (Q *ᵥ x)) + b * (y ⬝ᵥ (Q *ᵥ y)) -
      (a • x + b • y) ⬝ᵥ (Q *ᵥ (a • x + b • y)) =
      a * b * ((x - y) ⬝ᵥ (Q *ᵥ (x - y))) := by
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_sub, add_dotProduct,
      sub_dotProduct, dotProduct_add, dotProduct_sub, dotProduct_smul, smul_dotProduct,
      smul_eq_mul, hsym]
    have hb_eq : b = 1 - a := by linarith
    rw [hb_eq]; ring
  linarith [mul_nonneg (mul_nonneg ha hb) hdiff_nn]

private lemma convexOn_qpObjective_of_convex {ιM ιN : Type*} [Fintype ιM] [Fintype ιN]
    [DecidableEq ιN] (c₁₁ c₁₂ c₂₁ c₂₂ : ℝ) (AL AH : Matrix ιM ιN ℝ)
    (m : Fin 2 × ιM → ℝ) {α β : ℝ} (hαβ : -α ≤ β ∧ β ≤ α)
    {s : Set (Fin 2 × ιN → ℝ)} (hs : Convex ℝ s) :
    ConvexOn ℝ s (qpObjective c₁₁ c₁₂ c₂₁ c₂₂ AL AH m α β) := by
  refine ⟨hs, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hq := quadForm_convex_ineq (posSemidef_qpMatrixQ c₁₁ c₁₂ c₂₁ c₂₂ AL AH hαβ) x y ha hb hab
  have hlin : m ⬝ᵥ (attenuationMatrix c₁₁ c₁₂ c₂₁ c₂₂ AL AH *ᵥ (a • x + b • y)) =
      a * (m ⬝ᵥ (attenuationMatrix c₁₁ c₁₂ c₂₁ c₂₂ AL AH *ᵥ x)) +
        b * (m ⬝ᵥ (attenuationMatrix c₁₁ c₁₂ c₂₁ c₂₂ AL AH *ᵥ y)) := by
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, dotProduct_smul, smul_eq_mul]
  simp only [qpObjective_def, smul_eq_mul]
  rw [hlin]
  linarith

/-- Under `-α ≤ β ∧ β ≤ α`, `qpObjective` is convex on `Set.univ`. -/
theorem convexOn_univ_qpObjective {ιM ιN : Type*} [Fintype ιM] [Fintype ιN] [DecidableEq ιN]
    (c₁₁ c₁₂ c₂₁ c₂₂ : ℝ) (AL AH : Matrix ιM ιN ℝ) (m : Fin 2 × ιM → ℝ)
    {α β : ℝ} (hαβ : -α ≤ β ∧ β ≤ α) :
    ConvexOn ℝ Set.univ (qpObjective c₁₁ c₁₂ c₂₁ c₂₂ AL AH m α β) :=
  convexOn_qpObjective_of_convex c₁₁ c₁₂ c₂₁ c₂₂ AL AH m hαβ convex_univ

/-- Under `-α ≤ β ∧ β ≤ α`, `qpObjective` is convex on `nonnegCone (Fin 2 × ιN)`. -/
theorem convexOn_qpObjective {ιM ιN : Type*} [Fintype ιM] [Fintype ιN] [DecidableEq ιN]
    (c₁₁ c₁₂ c₂₁ c₂₂ : ℝ) (AL AH : Matrix ιM ιN ℝ) (m : Fin 2 × ιM → ℝ)
    {α β : ℝ} (hαβ : -α ≤ β ∧ β ≤ α) :
    ConvexOn ℝ (nonnegCone (Fin 2 × ιN)) (qpObjective c₁₁ c₁₂ c₂₁ c₂₂ AL AH m α β) :=
  convexOn_qpObjective_of_convex c₁₁ c₁₂ c₂₁ c₂₂ AL AH m hαβ (convex_nonnegCone _)

private lemma convexOn_ipVariationalFunctional_of_convex {ιM ιN : Type*} [Fintype ιM] [Fintype ιN]
    (c₁₁ c₁₂ c₂₁ c₂₂ : ℝ) (AL AH : Matrix ιM ιN ℝ) (m : Fin 2 × ιM → ℝ)
    {α β : ℝ} (hαβ : -α ≤ β ∧ β ≤ α) {s : Set (Fin 2 × ιN → ℝ)} (hs : Convex ℝ s) :
    ConvexOn ℝ s (ipVariationalFunctional c₁₁ c₁₂ c₂₁ c₂₂ AL AH m α β) := by
  classical
  refine ⟨hs, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hqp := (convexOn_qpObjective_of_convex c₁₁ c₁₂ c₂₁ c₂₂ AL AH m hαβ hs).2 hx hy ha hb hab
  have hm : a * (m ⬝ᵥ m) + b * (m ⬝ᵥ m) = m ⬝ᵥ m := by linear_combination (m ⬝ᵥ m) * hab
  simp only [ipVariationalFunctional_eq_add_two_mul_qpObjective, smul_eq_mul] at hqp ⊢
  linarith

/-- Under `-α ≤ β ∧ β ≤ α`, `ipVariationalFunctional` is convex on `Set.univ`. -/
theorem convexOn_univ_ipVariationalFunctional {ιM ιN : Type*} [Fintype ιM] [Fintype ιN]
    (c₁₁ c₁₂ c₂₁ c₂₂ : ℝ) (AL AH : Matrix ιM ιN ℝ) (m : Fin 2 × ιM → ℝ)
    {α β : ℝ} (hαβ : -α ≤ β ∧ β ≤ α) :
    ConvexOn ℝ Set.univ (ipVariationalFunctional c₁₁ c₁₂ c₂₁ c₂₂ AL AH m α β) :=
  convexOn_ipVariationalFunctional_of_convex c₁₁ c₁₂ c₂₁ c₂₂ AL AH m hαβ convex_univ

/-- Under `-α ≤ β ∧ β ≤ α`, `ipVariationalFunctional` is convex on `nonnegCone (Fin 2 × ιN)`. -/
theorem convexOn_ipVariationalFunctional {ιM ιN : Type*} [Fintype ιM] [Fintype ιN]
    (c₁₁ c₁₂ c₂₁ c₂₂ : ℝ) (AL AH : Matrix ιM ιN ℝ) (m : Fin 2 × ιM → ℝ)
    {α β : ℝ} (hαβ : -α ≤ β ∧ β ≤ α) :
    ConvexOn ℝ (nonnegCone (Fin 2 × ιN))
      (ipVariationalFunctional c₁₁ c₁₂ c₂₁ c₂₂ AL AH m α β) :=
  convexOn_ipVariationalFunctional_of_convex c₁₁ c₁₂ c₂₁ c₂₂ AL AH m hαβ (convex_nonnegCone _)

private lemma continuous_qpObjective {ιM ιN : Type*} [Fintype ιM] [Fintype ιN] [DecidableEq ιN]
    (c₁₁ c₁₂ c₂₁ c₂₂ : ℝ) (AL AH : Matrix ιM ιN ℝ) (m : Fin 2 × ιM → ℝ) (α β : ℝ) :
    Continuous (qpObjective c₁₁ c₁₂ c₂₁ c₂₂ AL AH m α β) := by
  have heq : qpObjective c₁₁ c₁₂ c₂₁ c₂₂ AL AH m α β = fun g ↦
      -(m ⬝ᵥ (attenuationMatrix c₁₁ c₁₂ c₂₁ c₂₂ AL AH *ᵥ g)) +
        (1 / 2 : ℝ) * (g ⬝ᵥ (qpMatrixQ c₁₁ c₁₂ c₂₁ c₂₂ AL AH α β *ᵥ g)) :=
    funext (qpObjective_def c₁₁ c₁₂ c₂₁ c₂₂ AL AH m α β)
  rw [heq]; simp only [dotProduct, Matrix.mulVec]
  exact (continuous_finsetSum Finset.univ fun _ _ ↦ continuous_const.mul
      (continuous_finsetSum Finset.univ fun j _ ↦
        continuous_const.mul (continuous_apply j))).neg.add
    (continuous_const.mul (continuous_finsetSum Finset.univ fun i _ ↦ (continuous_apply i).mul
      (continuous_finsetSum Finset.univ fun j _ ↦ continuous_const.mul (continuous_apply j))))

private lemma norm_sq_le_dotProduct {ι : Type*} [Fintype ι] (g : ι → ℝ) :
    ‖g‖ ^ 2 ≤ g ⬝ᵥ g := by
  have hle : ‖g‖ ≤ Real.sqrt (g ⬝ᵥ g) :=
    (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i ↦ by
      rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs, sq]
      exact Real.sqrt_le_sqrt
        (Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (g j)) (Finset.mem_univ i))
  exact (pow_le_pow_left₀ (norm_nonneg _) hle 2).trans_eq
    (Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (g i)))

/-- Under `-α < β ∧ β < α`, `qpObjective` admits a unique minimizer on `nonnegCone (Fin 2 × ιN)`. -/
theorem existsUnique_isMinOn_qpObjective {ιM ιN : Type*} [Fintype ιM] [Fintype ιN]
    [DecidableEq ιN] (c₁₁ c₁₂ c₂₁ c₂₂ : ℝ) (AL AH : Matrix ιM ιN ℝ) (m : Fin 2 × ιM → ℝ)
    {α β : ℝ} (hαβ : -α < β ∧ β < α) :
    ∃! gStar : Fin 2 × ιN → ℝ, gStar ∈ nonnegCone (Fin 2 × ιN) ∧
      IsMinOn (qpObjective c₁₁ c₁₂ c₂₁ c₂₂ AL AH m α β) (nonnegCone (Fin 2 × ιN)) gStar := by
  set 𝒜 := attenuationMatrix c₁₁ c₁₂ c₂₁ c₂₂ AL AH
  set Q := qpMatrixQ c₁₁ c₁₂ c₂₁ c₂₂ AL AH α β
  set f := qpObjective c₁₁ c₁₂ c₂₁ c₂₂ AL AH m α β
  set c : ℝ := α - |β|
  have hc : 0 < c := by dsimp [c]; linarith [abs_lt.mpr hαβ]
  set Atm : Fin 2 × ιN → ℝ := 𝒜ᵀ *ᵥ m
  set B : ℝ := (Atm ⬝ᵥ Atm) / c
  have hB : 0 ≤ B := div_nonneg (Finset.sum_nonneg fun p _ ↦ mul_self_nonneg (Atm p)) hc.le
  have hcoerc : ∀ g : Fin 2 × ιN → ℝ, (c / 4) * ‖g‖ ^ 2 - B ≤ f g := fun g ↦ by
    have hQ1 : (qpMatrixQ1 c₁₁ c₁₂ c₂₁ c₂₂ AL AH).PosSemidef := by
      rw [qpMatrixQ1_eq_transpose_mul]; exact posSemidef_transpose_mul_self _
    have hQ1_nn : 0 ≤ g ⬝ᵥ (qpMatrixQ1 c₁₁ c₁₂ c₂₁ c₂₂ AL AH *ᵥ g) := by
      simpa only [star_trivial] using hQ1.dotProduct_mulVec_nonneg g
    have hQ_lb : c * (g ⬝ᵥ g) ≤ g ⬝ᵥ (Q *ᵥ g) := by
      dsimp [Q]; rw [qpMatrixQ_def, Matrix.add_mulVec, dotProduct_add]
      linarith [sub_abs_mul_dotProduct_le_qpMatrixQ2 α β g]
    have hAtm : m ⬝ᵥ (𝒜 *ᵥ g) = Atm ⬝ᵥ g := by
      dsimp [Atm]
      rw [Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, Matrix.transpose_transpose]
    have hsq : 0 ≤ (c / 4) * (g ⬝ᵥ g) - Atm ⬝ᵥ g + B := by
      have hsum : (c / 4) * (g ⬝ᵥ g) - Atm ⬝ᵥ g + B =
          ∑ p : Fin 2 × ιN, ((c * g p - 2 * Atm p) ^ 2) / (4 * c) := by
        simp only [B, dotProduct, Finset.mul_sum, Finset.sum_div, ← Finset.sum_sub_distrib,
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        have hne : c ≠ 0 := hc.ne'; field_simp; ring
      rw [hsum]; exact Finset.sum_nonneg fun p _ ↦ div_nonneg (sq_nonneg _) (by linarith)
    have h1 : (c / 4) * ‖g‖ ^ 2 ≤ (c / 4) * (g ⬝ᵥ g) :=
      mul_le_mul_of_nonneg_left (norm_sq_le_dotProduct g) (by linarith)
    dsimp [f]; rw [qpObjective_def, hAtm]; linarith
  set R : ℝ := max 1 ((4 * B + 1) / c)
  have hR1 : 1 ≤ R := le_max_left _ _
  let K : Set (Fin 2 × ιN → ℝ) := nonnegCone (Fin 2 × ιN) ∩ Metric.closedBall 0 R
  have h0_mem : (0 : Fin 2 × ιN → ℝ) ∈ K :=
    ⟨zero_mem_nonnegCone _, Metric.mem_closedBall_self (by linarith)⟩
  obtain ⟨gStar, hgStar_K, hgStar_minK⟩ := ((isCompact_closedBall 0 R).inter_left
    (isClosed_nonnegCone _)).exists_isMinOn ⟨0, h0_mem⟩
      (continuous_qpObjective c₁₁ c₁₂ c₂₁ c₂₂ AL AH m α β).continuousOn
  have hgStar_min : IsMinOn f (nonnegCone (Fin 2 × ιN)) gStar := fun g hg ↦ by
    by_cases hgB : g ∈ Metric.closedBall 0 R
    · exact hgStar_minK ⟨hg, hgB⟩
    · have hnorm_gt : R < ‖g‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hgB
      have h1 : B + 1 / 4 ≤ (c / 4) * R ^ 2 := by
        have hne : c ≠ 0 := hc.ne'
        calc B + 1 / 4 = (c / 4) * ((4 * B + 1) / c) := by field_simp
          _ ≤ (c / 4) * R ^ 2 := mul_le_mul_of_nonneg_left
              ((le_max_right (1 : ℝ) _).trans (by nlinarith)) (by linarith)
      have h2 : (c / 4) * R ^ 2 < (c / 4) * ‖g‖ ^ 2 :=
        mul_lt_mul_of_pos_left (by nlinarith) (by linarith)
      have hf0 : f 0 = 0 := by simp [f, qpObjective_def]
      have hgStar_le0 : f gStar ≤ 0 := hf0 ▸ hgStar_minK h0_mem
      have hfg : (0 : ℝ) ≤ f g := by linarith [hcoerc g]
      exact hgStar_le0.trans hfg
  refine ⟨gStar, ⟨hgStar_K.1, hgStar_min⟩, fun g ⟨hg_cone, hg_min⟩ ↦ ?_⟩
  by_contra hne
  have hQ_pos : 0 < (g - gStar) ⬝ᵥ (Q *ᵥ (g - gStar)) := by
    simpa only [star_trivial] using
      (posDef_qpMatrixQ c₁₁ c₁₂ c₂₁ c₂₂ AL AH hαβ).dotProduct_mulVec_pos (sub_ne_zero.mpr hne)
  let gm : Fin 2 × ιN → ℝ := (1 / 2 : ℝ) • g + (1 / 2 : ℝ) • gStar
  have hgm_cone : gm ∈ nonnegCone (Fin 2 × ιN) :=
    (convex_nonnegCone _) hg_cone hgStar_K.1 (by norm_num) (by norm_num) (by norm_num)
  have hf_g : f g ≤ f gm := hg_min hgm_cone
  have hf_gStar : f gStar ≤ f gm := hgStar_min hgm_cone
  have hsym : g ⬝ᵥ (Q *ᵥ gStar) = gStar ⬝ᵥ (Q *ᵥ g) := by
    rw [← (isSymm_qpMatrixQ c₁₁ c₁₂ c₂₁ c₂₂ AL AH α β).dotProduct_mulVec_comm, dotProduct_comm]
  have hquad_mid : (1 / 2 : ℝ) * f g + (1 / 2 : ℝ) * f gStar - f gm =
      (1 / 8 : ℝ) * ((g - gStar) ⬝ᵥ (Q *ᵥ (g - gStar))) := by
    simp only [f, gm, Q, qpObjective_def, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_sub,
      add_dotProduct, sub_dotProduct, dotProduct_add, dotProduct_sub, dotProduct_smul,
      smul_dotProduct, smul_eq_mul] at hsym ⊢
    rw [hsym]; ring
  linarith


/-- Under `-α < β ∧ β < α`, `ipVariationalFunctional` admits a unique minimizer on
`nonnegCone (Fin 2 × ιN)`. -/
theorem existsUnique_isMinOn_ipVariationalFunctional {ιM ιN : Type*} [Fintype ιM] [Fintype ιN]
    (c₁₁ c₁₂ c₂₁ c₂₂ : ℝ) (AL AH : Matrix ιM ιN ℝ) (m : Fin 2 × ιM → ℝ)
    {α β : ℝ} (hαβ : -α < β ∧ β < α) :
    ∃! gStar : Fin 2 × ιN → ℝ, gStar ∈ nonnegCone (Fin 2 × ιN) ∧
      IsMinOn (ipVariationalFunctional c₁₁ c₁₂ c₂₁ c₂₂ AL AH m α β)
        (nonnegCone (Fin 2 × ιN)) gStar := by
  classical
  simpa only [isMinOn_ipVariationalFunctional_iff_isMinOn_qpObjective] using
    existsUnique_isMinOn_qpObjective c₁₁ c₁₂ c₂₁ c₂₂ AL AH m hαβ

end QPConvexity

/-! ### 3. Normal-Equation and Preconditioner Positive Definiteness and Schur Positivity -/

section NormalEquationsAndPreconditionerPD

/-- System matrix `M = Q + G⁻¹ S` of the interior-point normal equations. -/
def normalEqMatrix {ιM ιN : Type*} [Fintype ιM] [DecidableEq ιN]
    (c₁₁ c₁₂ c₂₁ c₂₂ : ℝ) (AL AH : Matrix ιM ιN ℝ) (α β : ℝ)
    (g s : Fin 2 × ιN → ℝ) : Matrix (Fin 2 × ιN) (Fin 2 × ιN) ℝ :=
  qpMatrixQ c₁₁ c₁₂ c₂₁ c₂₂ AL AH α β + invDiagMulDiag g s

/-- Definitional unfolding of `normalEqMatrix`. -/
theorem normalEqMatrix_def {ιM ιN : Type*} [Fintype ιM] [DecidableEq ιN]
    (c₁₁ c₁₂ c₂₁ c₂₂ : ℝ) (AL AH : Matrix ιM ιN ℝ) (α β : ℝ) (g s : Fin 2 × ιN → ℝ) :
    normalEqMatrix c₁₁ c₁₂ c₂₁ c₂₂ AL AH α β g s =
      qpMatrixQ c₁₁ c₁₂ c₂₁ c₂₂ AL AH α β + invDiagMulDiag g s := by rfl

/-- `normalEqMatrix` is symmetric. -/
theorem isSymm_normalEqMatrix {ιM ιN : Type*} [Fintype ιM] [DecidableEq ιN]
    (c₁₁ c₁₂ c₂₁ c₂₂ : ℝ) (AL AH : Matrix ιM ιN ℝ) (α β : ℝ) (g s : Fin 2 × ιN → ℝ) :
    (normalEqMatrix c₁₁ c₁₂ c₂₁ c₂₂ AL AH α β g s).IsSymm :=
  (isSymm_qpMatrixQ c₁₁ c₁₂ c₂₁ c₂₂ AL AH α β).add (isSymm_invDiagMulDiag g s)

/-- Kronecker decomposition of `normalEqMatrix` for general geometries `AL` and `AH`. -/
theorem normalEqMatrix_eq_kronecker {ιM ιN : Type*} [Fintype ιM] [DecidableEq ιN]
    (c₁₁ c₁₂ c₂₁ c₂₂ : ℝ) (AL AH : Matrix ιM ιN ℝ) (α β : ℝ) (g s : Fin 2 × ιN → ℝ) :
    normalEqMatrix c₁₁ c₁₂ c₂₁ c₂₂ AL AH α β g s =
      coeffMatrixL c₁₁ c₁₂ ⊗ₖ (ALᵀ * AL) + coeffMatrixH c₂₁ c₂₂ ⊗ₖ (AHᵀ * AH) +
        regKernelK α β ⊗ₖ (1 : Matrix ιN ιN ℝ) + invDiagMulDiag g s := by
  rw [normalEqMatrix_def, qpMatrixQ_eq_kronecker]

/-- Kronecker decomposition of `normalEqMatrix` when `AL = AH`. -/
theorem normalEqMatrix_eq_kronecker_of_eq {ιM ιN : Type*} [Fintype ιM] [DecidableEq ιN]
    (c₁₁ c₁₂ c₂₁ c₂₂ : ℝ) {AL AH : Matrix ιM ιN ℝ} (hA : AL = AH) (α β : ℝ)
    (g s : Fin 2 × ιN → ℝ) :
    normalEqMatrix c₁₁ c₁₂ c₂₁ c₂₂ AL AH α β g s =
      coeffMatrixF c₁₁ c₁₂ c₂₁ c₂₂ ⊗ₖ (ALᵀ * AL) +
        regKernelK α β ⊗ₖ (1 : Matrix ιN ιN ℝ) + invDiagMulDiag g s := by
  rw [normalEqMatrix_def, qpMatrixQ_eq_kronecker_of_eq c₁₁ c₁₂ c₂₁ c₂₂ hA α β]

/-- Kronecker decomposition of `preconditionerMatrix` for general diagonal estimates `ρL`, `ρH`. -/
theorem preconditionerMatrix_eq_kronecker {ιN : Type*} [DecidableEq ιN]
    (c₁₁ c₁₂ c₂₁ c₂₂ α β ρL ρH : ℝ) (g s : Fin 2 × ιN → ℝ) :
    preconditionerMatrix c₁₁ c₁₂ c₂₁ c₂₂ α β ρL ρH g s =
      coeffMatrixL c₁₁ c₁₂ ⊗ₖ (ρL • (1 : Matrix ιN ιN ℝ)) +
        coeffMatrixH c₂₁ c₂₂ ⊗ₖ (ρH • (1 : Matrix ιN ιN ℝ)) +
        regKernelK α β ⊗ₖ (1 : Matrix ιN ιN ℝ) + invDiagMulDiag g s := by
  rw [preconditionerMatrix_def]
  ext ⟨a, i⟩ ⟨b, j⟩; fin_cases a <;> fin_cases b <;> by_cases hij : i = j <;> simp [hij]

/-- Kronecker decomposition of `preconditionerMatrix` when `ρL = ρH`. -/
theorem preconditionerMatrix_eq_kronecker_of_eq {ιN : Type*} [DecidableEq ιN]
    (c₁₁ c₁₂ c₂₁ c₂₂ α β : ℝ) {ρL ρH : ℝ} (hρ : ρL = ρH) (g s : Fin 2 × ιN → ℝ) :
    preconditionerMatrix c₁₁ c₁₂ c₂₁ c₂₂ α β ρL ρH g s =
      coeffMatrixF c₁₁ c₁₂ c₂₁ c₂₂ ⊗ₖ (ρL • (1 : Matrix ιN ιN ℝ)) +
        regKernelK α β ⊗ₖ (1 : Matrix ιN ιN ℝ) + invDiagMulDiag g s := by
  subst hρ; rw [preconditionerMatrix_eq_kronecker, coeffMatrixF_def, Matrix.add_kronecker]

/-- Under `-α ≤ β ∧ β ≤ α` and `g, s > 0`, `normalEqMatrix` is symmetric positive definite. -/
theorem posDef_normalEqMatrix {ιM ιN : Type*} [Fintype ιM] [Finite ιN] [DecidableEq ιN]
    (c₁₁ c₁₂ c₂₁ c₂₂ : ℝ) (AL AH : Matrix ιM ιN ℝ) {α β : ℝ} (hαβ : -α ≤ β ∧ β ≤ α)
    {g s : Fin 2 × ιN → ℝ} (hg : ∀ p, 0 < g p) (hs : ∀ p, 0 < s p) :
    (normalEqMatrix c₁₁ c₁₂ c₂₁ c₂₂ AL AH α β g s).PosDef := by
  cases nonempty_fintype ιN; rw [normalEqMatrix_def, add_comm]
  exact (posDef_invDiagMulDiag hg hs).add_posSemidef
    (posSemidef_qpMatrixQ c₁₁ c₁₂ c₂₁ c₂₂ AL AH hαβ)

/-- Under `-α ≤ β ∧ β ≤ α` and `g, s > 0`, `normalEqMatrix` is invertible (`IsUnit`). -/
theorem isUnit_normalEqMatrix {ιM ιN : Type*} [Fintype ιM] [Fintype ιN] [DecidableEq ιN]
    (c₁₁ c₁₂ c₂₁ c₂₂ : ℝ) (AL AH : Matrix ιM ιN ℝ) {α β : ℝ} (hαβ : -α ≤ β ∧ β ≤ α)
    {g s : Fin 2 × ιN → ℝ} (hg : ∀ p, 0 < g p) (hs : ∀ p, 0 < s p) :
    IsUnit (normalEqMatrix c₁₁ c₁₂ c₂₁ c₂₂ AL AH α β g s) :=
  (posDef_normalEqMatrix c₁₁ c₁₂ c₂₁ c₂₂ AL AH hαβ hg hs).isUnit

/-- Under `-α ≤ β ∧ β ≤ α`, `0 ≤ ρL`, `0 ≤ ρH`, and `g, s > 0`, `preconditionerMatrix` is SPD. -/
theorem posDef_preconditionerMatrix {ιN : Type*} [Finite ιN] [DecidableEq ιN]
    (c₁₁ c₁₂ c₂₁ c₂₂ : ℝ) {α β ρL ρH : ℝ}
    (hαβ : -α ≤ β ∧ β ≤ α) (hρL : 0 ≤ ρL) (hρH : 0 ≤ ρH)
    {g s : Fin 2 × ιN → ℝ} (hg : ∀ p, 0 < g p) (hs : ∀ p, 0 < s p) :
    (preconditionerMatrix c₁₁ c₁₂ c₂₁ c₂₂ α β ρL ρH g s).PosDef := by
  cases nonempty_fintype ιN; rw [preconditionerMatrix_eq_kronecker, add_comm]
  exact (posDef_invDiagMulDiag hg hs).add_posSemidef
    (((kronecker_posSemidef_of_posSemidef (posSemidef_coeffMatrixL c₁₁ c₁₂)
        (Matrix.PosSemidef.one.smul hρL)).add
      (kronecker_posSemidef_of_posSemidef (posSemidef_coeffMatrixH c₂₁ c₂₂)
        (Matrix.PosSemidef.one.smul hρH))).add
      (kronecker_posSemidef_of_posSemidef ((posSemidef_regKernelK_iff α β).mpr hαβ)
        Matrix.PosSemidef.one))

/-- Under `-α ≤ β ∧ β ≤ α`, `0 ≤ ρL`, `0 ≤ ρH`, and `g, s > 0`, `preconditionerMatrix` is
invertible (`IsUnit`). -/
theorem isUnit_preconditionerMatrix {ιN : Type*} [Fintype ιN] [DecidableEq ιN]
    (c₁₁ c₁₂ c₂₁ c₂₂ : ℝ) {α β ρL ρH : ℝ}
    (hαβ : -α ≤ β ∧ β ≤ α) (hρL : 0 ≤ ρL) (hρH : 0 ≤ ρH)
    {g s : Fin 2 × ιN → ℝ} (hg : ∀ p, 0 < g p) (hs : ∀ p, 0 < s p) :
    IsUnit (preconditionerMatrix c₁₁ c₁₂ c₂₁ c₂₂ α β ρL ρH g s) :=
  (posDef_preconditionerMatrix c₁₁ c₁₂ c₂₁ c₂₂ hαβ hρL hρH hg hs).isUnit

/-- Positivity of the `(0, 0)` block pivot `d11` and diagonal Schur complement `d22 - d12^2 / d11`
of `preconditionerMatrix` under `-α ≤ β ∧ β ≤ α`, `0 ≤ ρL`, `0 ≤ ρH`, and `g, s > 0`. -/
theorem schurComplement_preconditionerMatrix_pos {ιN : Type*}
    (c₁₁ c₁₂ c₂₁ c₂₂ : ℝ) {α β ρL ρH : ℝ}
    (hαβ : -α ≤ β ∧ β ≤ α) (hρL : 0 ≤ ρL) (hρH : 0 ≤ ρH)
    {g s : Fin 2 × ιN → ℝ} (hg : ∀ p, 0 < g p) (hs : ∀ p, 0 < s p) (i : ιN) :
    let d11 := c₁₁ ^ 2 * ρL + c₂₁ ^ 2 * ρH + α + s (0, i) / g (0, i)
    let d12 := c₁₁ * c₁₂ * ρL + c₂₁ * c₂₂ * ρH + β
    let d22 := c₁₂ ^ 2 * ρL + c₂₂ ^ 2 * ρH + α + s (1, i) / g (1, i)
    0 < d11 ∧ 0 < d22 - d12 ^ 2 / d11 := by
  dsimp only
  set δ₁ := s (0, i) / g (0, i); set δ₂ := s (1, i) / g (1, i)
  have hδ₁ : 0 < δ₁ := div_pos (hs (0, i)) (hg (0, i))
  have hδ₂ : 0 < δ₂ := div_pos (hs (1, i)) (hg (1, i))
  set d11 := c₁₁ ^ 2 * ρL + c₂₁ ^ 2 * ρH + α + δ₁
  set d12 := c₁₁ * c₁₂ * ρL + c₂₁ * c₂₂ * ρH + β
  set d22 := c₁₂ ^ 2 * ρL + c₂₂ ^ 2 * ρH + α + δ₂
  have hd11 : 0 < d11 := by
    linarith [hαβ.1, hαβ.2, (by positivity : 0 ≤ c₁₁ ^ 2 * ρL + c₂₁ ^ 2 * ρH)]
  have hquad : d11 * (d11 * d22 - d12 ^ 2) =
      ρL * (c₁₁ * (-d12) + c₁₂ * d11) ^ 2 + ρH * (c₂₁ * (-d12) + c₂₂ * d11) ^ 2 +
        ((α + β) / 2) * (-d12 + d11) ^ 2 + ((α - β) / 2) * (-d12 - d11) ^ 2 +
        δ₁ * d12 ^ 2 + δ₂ * d11 ^ 2 := by simp only [d11, d12, d22]; ring
  have hpos_prod : 0 < d11 * (d11 * d22 - d12 ^ 2) := by
    rw [hquad]
    linarith [mul_nonneg hρL (sq_nonneg (c₁₁ * (-d12) + c₁₂ * d11)),
      mul_nonneg hρH (sq_nonneg (c₂₁ * (-d12) + c₂₂ * d11)),
      mul_nonneg (by linarith [hαβ.1] : 0 ≤ (α + β) / 2) (sq_nonneg (-d12 + d11)),
      mul_nonneg (by linarith [hαβ.2] : 0 ≤ (α - β) / 2) (sq_nonneg (-d12 - d11)),
      mul_nonneg hδ₁.le (sq_nonneg d12), mul_pos hδ₂ (sq_pos_of_pos hd11)]
  have heq : d22 - d12 ^ 2 / d11 = (d11 * d22 - d12 ^ 2) / d11 := by
    have hne : d11 ≠ 0 := hd11.ne'; field_simp
  exact ⟨hd11, heq ▸ div_pos (pos_of_mul_pos_right hpos_prod hd11.le) hd11⟩

/-- Unconditional Schur-complement linear solver characterization for `preconditionerMatrix` under
`-α ≤ β ∧ β ≤ α`, `0 ≤ ρL`, `0 ≤ ρH`, and `g, s > 0`. -/
theorem preconditionerMatrix_mulVec_iff_schur_solve {ιN : Type*} [Fintype ιN] [DecidableEq ιN]
    (c₁₁ c₁₂ c₂₁ c₂₂ : ℝ) {α β ρL ρH : ℝ}
    (hαβ : -α ≤ β ∧ β ≤ α) (hρL : 0 ≤ ρL) (hρH : 0 ≤ ρH)
    {g s : Fin 2 × ιN → ℝ} (hg : ∀ p, 0 < g p) (hs : ∀ p, 0 < s p)
    (x₁ x₂ y₁ y₂ : ιN → ℝ) :
    preconditionerMatrix c₁₁ c₁₂ c₂₁ c₂₂ α β ρL ρH g s *ᵥ stackBlocks x₁ x₂ =
        stackBlocks y₁ y₂ ↔
      ∀ i,
        let d11 := c₁₁ ^ 2 * ρL + c₂₁ ^ 2 * ρH + α + s (0, i) / g (0, i)
        let d12 := c₁₁ * c₁₂ * ρL + c₂₁ * c₂₂ * ρH + β
        let d22 := c₁₂ ^ 2 * ρL + c₂₂ ^ 2 * ρH + α + s (1, i) / g (1, i)
        x₂ i = (y₂ i - (d12 / d11) * y₁ i) / (d22 - d12 ^ 2 / d11) ∧
          x₁ i = (y₁ i - d12 * x₂ i) / d11 := by
  have hpos := schurComplement_preconditionerMatrix_pos c₁₁ c₁₂ c₂₁ c₂₂ hαβ hρL hρH hg hs
  have hstack : ∀ u v : ιN → ℝ, stackBlocks u v =
      fun p : Fin 2 × ιN ↦ Fin.cases (u p.2) (fun _ ↦ v p.2) p.1 := fun u v ↦ by
    ext ⟨a, i⟩; fin_cases a
    · simp only [Fin.zero_eta, Fin.isValue, stackBlocks_zero]; rfl
    · simp only [Fin.mk_one, Fin.isValue, stackBlocks_one]; rfl
  rw [preconditionerMatrix_def, hstack x₁ x₂, hstack y₁ y₂]
  exact diagBlockMatrix_mulVec_iff_schur_solve
    (fun i ↦ (hpos i).1.ne') (fun i ↦ (hpos i).2.ne') x₁ x₂ y₁ y₂

end NormalEquationsAndPreconditionerPD

/-! ### 4. Scalar Ratio Monotonicity and Squared Spectral Norm -/

section ScalarMonotonicityAndSpectralNorm

/-- For `0 < B` and `0 < C`, `A / B ≤ (A + C) / (B + C)` holds if and only if `A ≤ B`. -/
theorem div_add_ge_div_iff_le {A B C : ℝ} (hB : 0 < B) (hC : 0 < C) :
    A / B ≤ (A + C) / (B + C) ↔ A ≤ B := by
  rw [div_le_div_iff₀ hB (add_pos hB hC)]
  exact ⟨fun h ↦ le_of_mul_le_mul_right (by linarith) hC, fun h ↦ by nlinarith⟩

/-- For `0 < B` and `0 < C`, `(A + C) / (B + C) ≤ A / B` holds if and only if `B ≤ A`. -/
theorem div_add_le_div_iff_le {A B C : ℝ} (hB : 0 < B) (hC : 0 < C) :
    (A + C) / (B + C) ≤ A / B ↔ B ≤ A := by
  rw [div_le_div_iff₀ (add_pos hB hC) hB]
  exact ⟨fun h ↦ le_of_mul_le_mul_right (by linarith) hC, fun h ↦ by nlinarith⟩

private lemma dotProduct_transpose_mul_self {ιM ιN : Type*} [Fintype ιM] [Fintype ιN]
    (A : Matrix ιM ιN ℝ) (v : ιN → ℝ) :
    v ⬝ᵥ ((Aᵀ * A) *ᵥ v) = ‖WithLp.toLp 2 (A *ᵥ v)‖ ^ 2 := by
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
    EuclideanSpace.real_norm_sq_eq]; simp [dotProduct, sq]

private lemma dotProduct_transpose_mul_le_opNorm_sq {ιM ιN : Type*} [Fintype ιM] [Fintype ιN]
    [DecidableEq ιN] (A : Matrix ιM ιN ℝ) (v : ιN → ℝ) :
    v ⬝ᵥ ((Aᵀ * A) *ᵥ v) ≤ ‖A‖ ^ 2 * (v ⬝ᵥ v) := by
  rw [dotProduct_transpose_mul_self]
  have hvv : v ⬝ᵥ v = ‖WithLp.toLp 2 v‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]; simp [dotProduct, sq]
  rw [hvv, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (A.l2_opNorm_mulVec (WithLp.toLp 2 v)) 2

/-- On a nonempty column type, the maximum eigenvalue of `Aᵀ * A` equals `‖A‖ ^ 2` (`σ_max²(A)`). -/
theorem maxEigenvalue_transpose_mul_eq_opNorm_sq {ιM ιN : Type*}
    [Fintype ιM] [Fintype ιN] [DecidableEq ιN] [Nonempty ιN] (A : Matrix ιM ιN ℝ) :
    (isSymm_transpose_mul_self A).maxEigenvalue = ‖A‖ ^ 2 := by
  let hATA := isSymm_transpose_mul_self A
  refine le_antisymm
    (hATA.maxEigenvalue_le_of_forall_le_dotProduct (dotProduct_transpose_mul_le_opNorm_sq A)) ?_
  have hmax_nn : 0 ≤ hATA.maxEigenvalue := by
    obtain ⟨v, hv1, heig⟩ := hATA.exists_unit_eigenvector_maxEigenvalue
    have hnn : 0 ≤ v ⬝ᵥ ((Aᵀ * A) *ᵥ v) := by
      simpa only [star_trivial] using (posSemidef_transpose_mul_self A).dotProduct_mulVec_nonneg v
    rwa [heig, dotProduct_smul, smul_eq_mul, hv1, mul_one] at hnn
  let T := (Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) A
  have hT_le : ‖T‖ ≤ Real.sqrt hATA.maxEigenvalue := by
    refine T.opNorm_le_bound (Real.sqrt_nonneg _) fun x ↦ ?_
    have hTx : T x = WithLp.toLp 2 (A *ᵥ x.ofLp) := rfl
    have hsq : ‖T x‖ ^ 2 ≤ (Real.sqrt hATA.maxEigenvalue * ‖x‖) ^ 2 := by
      rw [hTx, ← dotProduct_transpose_mul_self, mul_pow, Real.sq_sqrt hmax_nn,
        EuclideanSpace.real_norm_sq_eq]
      simpa [dotProduct, sq] using hATA.dotProduct_mulVec_le_maxEigenvalue_mul x.ofLp
    exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg x))
  calc ‖A‖ ^ 2 = ‖T‖ ^ 2 := by rw [Matrix.l2_opNorm_def]
    _ ≤ (Real.sqrt hATA.maxEigenvalue) ^ 2 := pow_le_pow_left₀ (norm_nonneg T) hT_le 2
    _ = hATA.maxEigenvalue := Real.sq_sqrt hmax_nn

/-- The mean diagonal entry (mean eigenvalue) `(Aᵀ * A).trace / card ιN` is nonnegative. -/
theorem trace_transpose_mul_div_card_nonneg {ιM ιN : Type*} [Fintype ιM] [Fintype ιN]
    (A : Matrix ιM ιN ℝ) : 0 ≤ (Aᵀ * A).trace / (Fintype.card ιN : ℝ) := by
  refine div_nonneg (Finset.sum_nonneg fun j _ ↦ ?_) (Nat.cast_nonneg _)
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
  exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (A i j)

/-- On `[Nonempty ιN]`, the mean eigenvalue `(Aᵀ * A).trace / card ιN` is at most `‖A‖ ^ 2`. -/
theorem trace_transpose_mul_div_card_le_opNorm_sq {ιM ιN : Type*}
    [Fintype ιM] [Fintype ιN] [DecidableEq ιN] [Nonempty ιN] (A : Matrix ιM ιN ℝ) :
    (Aᵀ * A).trace / (Fintype.card ιN : ℝ) ≤ ‖A‖ ^ 2 := by
  rw [div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)]
  have hdiag : ∀ j : ιN, (Aᵀ * A) j j ≤ ‖A‖ ^ 2 := fun j ↦ by
    simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using
      dotProduct_transpose_mul_le_opNorm_sq A (Pi.single j 1)
  calc (Aᵀ * A).trace = ∑ j : ιN, (Aᵀ * A) j j := rfl
    _ ≤ ∑ _ : ιN, ‖A‖ ^ 2 := Finset.sum_le_sum fun j _ ↦ hdiag j
    _ = ‖A‖ ^ 2 * (Fintype.card ιN : ℝ) := by simp [mul_comm]

end ScalarMonotonicityAndSpectralNorm

/-! ### 5. Coefficient Matrix `F` Spectrum, Generalized Eigenpairs, and Identical-Geometry Bound -/

section IdenticalGeometrySpectralBound

/-- Determinant identity `det(coeffMatrixF c₁₁ c₁₂ c₂₁ c₂₂) = (c₁₁ * c₂₂ - c₁₂ * c₂₁) ^ 2`. -/
theorem det_coeffMatrixF (c₁₁ c₁₂ c₂₁ c₂₂ : ℝ) :
    (coeffMatrixF c₁₁ c₁₂ c₂₁ c₂₂).det = (c₁₁ * c₂₂ - c₁₂ * c₂₁) ^ 2 := by
  rw [Matrix.det_fin_two]
  simp only [Fin.isValue, coeffMatrixF_apply_zero_zero, coeffMatrixF_apply_zero_one,
    coeffMatrixF_apply_one_zero, coeffMatrixF_apply_one_one]; ring

/-- `det(coeffMatrixF c₁₁ c₁₂ c₂₁ c₂₂)` is nonnegative for all `c₁₁, c₁₂, c₂₁, c₂₂ : ℝ`. -/
theorem det_coeffMatrixF_nonneg (c₁₁ c₁₂ c₂₁ c₂₂ : ℝ) :
    0 ≤ (coeffMatrixF c₁₁ c₁₂ c₂₁ c₂₂).det := by rw [det_coeffMatrixF]; exact sq_nonneg _

/-- `coeffMatrixF c₁₁ c₁₂ c₂₁ c₂₂` is positive definite iff `c₁₁ * c₂₂ ≠ c₁₂ * c₂₁`. -/
theorem posDef_coeffMatrixF_iff (c₁₁ c₁₂ c₂₁ c₂₂ : ℝ) :
    (coeffMatrixF c₁₁ c₁₂ c₂₁ c₂₂).PosDef ↔ c₁₁ * c₂₂ ≠ c₁₂ * c₂₁ := by
  rw [(posSemidef_coeffMatrixF c₁₁ c₁₂ c₂₁ c₂₂).posDef_iff_isUnit,
    Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, det_coeffMatrixF, ne_eq,
    sq_eq_zero_iff, sub_eq_zero]

/-- The minimum eigenvalue `λ_F` of `coeffMatrixF c₁₁ c₁₂ c₂₁ c₂₂` is nonnegative. -/
theorem minEigenvalue_coeffMatrixF_nonneg (c₁₁ c₁₂ c₂₁ c₂₂ : ℝ) :
    0 ≤ (isSymm_coeffMatrixF c₁₁ c₁₂ c₂₁ c₂₂).minEigenvalue := by
  refine (isSymm_coeffMatrixF c₁₁ c₁₂ c₂₁ c₂₂).le_minEigenvalue_of_forall_dotProduct_le fun v ↦ ?_
  rw [zero_mul]
  simpa only [star_trivial] using
    (posSemidef_coeffMatrixF c₁₁ c₁₂ c₂₁ c₂₂).dotProduct_mulVec_nonneg v

/-- When `c₁₁ * c₂₂ ≠ c₁₂ * c₂₁`, the minimum eigenvalue `λ_F` of `coeffMatrixF` is positive. -/
theorem minEigenvalue_coeffMatrixF_pos_of_det_ne_zero {c₁₁ c₁₂ c₂₁ c₂₂ : ℝ}
    (hdet : c₁₁ * c₂₂ ≠ c₁₂ * c₂₁) :
    0 < (isSymm_coeffMatrixF c₁₁ c₁₂ c₂₁ c₂₂).minEigenvalue :=
  ((posDef_coeffMatrixF_iff c₁₁ c₁₂ c₂₁ c₂₂).mpr hdet).isSymm_minEigenvalue_pos

/-- Rank-one outer-product matrix `coeffMatrixL c₁₁ c₁₂` has minimum eigenvalue `0`. -/
theorem minEigenvalue_coeffMatrixL (c₁₁ c₁₂ : ℝ) :
    (isSymm_coeffMatrixL c₁₁ c₁₂).minEigenvalue = 0 := by
  refine le_antisymm ?_
    ((isSymm_coeffMatrixL c₁₁ c₁₂).le_minEigenvalue_of_forall_dotProduct_le fun v ↦ by
      rw [zero_mul]
      simpa only [star_trivial] using (posSemidef_coeffMatrixL c₁₁ c₁₂).dotProduct_mulVec_nonneg v)
  by_cases h0 : c₁₁ = 0 ∧ c₁₂ = 0
  · have heig : coeffMatrixL c₁₁ c₁₂ *ᵥ ![1, 0] = (0 : ℝ) • ![1, 0] := by
      ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h0.1, h0.2]
    exact ((isSymm_coeffMatrixL c₁₁ c₁₂).eigenvalue_mem_Icc_of_mulVec_eq_smul
      (fun h ↦ by simpa using congrFun h 0) heig).1
  · have hne : (![-c₁₂, c₁₁] : Fin 2 → ℝ) ≠ 0 := fun h ↦ h0 ⟨by simpa using congrFun h 1,
      neg_eq_zero.mp (by simpa only [Matrix.cons_val_zero, Pi.zero_apply] using congrFun h 0)⟩
    have heig : coeffMatrixL c₁₁ c₁₂ *ᵥ ![-c₁₂, c₁₁] = (0 : ℝ) • ![-c₁₂, c₁₁] := by
      ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring
    exact ((isSymm_coeffMatrixL c₁₁ c₁₂).eigenvalue_mem_Icc_of_mulVec_eq_smul hne heig).1

/-- `coeffMatrixL c₁₁ c₁₂` has maximum eigenvalue `c₁₁ ^ 2 + c₁₂ ^ 2`. -/
theorem maxEigenvalue_coeffMatrixL (c₁₁ c₁₂ : ℝ) :
    (isSymm_coeffMatrixL c₁₁ c₁₂).maxEigenvalue = c₁₁ ^ 2 + c₁₂ ^ 2 := by
  refine le_antisymm ?_ ?_
  · refine (isSymm_coeffMatrixL c₁₁ c₁₂).maxEigenvalue_le_of_forall_le_dotProduct fun x ↦ ?_
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Fin.isValue,
      coeffMatrixL_apply_zero_zero, coeffMatrixL_apply_zero_one, coeffMatrixL_apply_one_zero,
      coeffMatrixL_apply_one_one]
    nlinarith [sq_nonneg (c₁₁ * x 1 - c₁₂ * x 0)]
  · by_cases h0 : c₁₁ = 0 ∧ c₁₂ = 0
    · rw [h0.1, h0.2]; norm_num
      exact le_trans (by rw [minEigenvalue_coeffMatrixL])
        (isSymm_coeffMatrixL 0 0).minEigenvalue_le_maxEigenvalue
    · have hne : (![c₁₁, c₁₂] : Fin 2 → ℝ) ≠ 0 := fun h ↦
        h0 ⟨by simpa using congrFun h 0, by simpa using congrFun h 1⟩
      have heig : coeffMatrixL c₁₁ c₁₂ *ᵥ ![c₁₁, c₁₂] = (c₁₁ ^ 2 + c₁₂ ^ 2) • ![c₁₁, c₁₂] := by
        ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring
      exact ((isSymm_coeffMatrixL c₁₁ c₁₂).eigenvalue_mem_Icc_of_mulVec_eq_smul hne heig).2

/-- `coeffMatrixH c₂₁ c₂₂` has minimum eigenvalue `0`. -/
theorem minEigenvalue_coeffMatrixH (c₂₁ c₂₂ : ℝ) :
    (isSymm_coeffMatrixH c₂₁ c₂₂).minEigenvalue = 0 := by
  have heq : coeffMatrixH c₂₁ c₂₂ = coeffMatrixL c₂₁ c₂₂ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  simp_rw [heq]; exact minEigenvalue_coeffMatrixL c₂₁ c₂₂

/-- `coeffMatrixH c₂₁ c₂₂` has maximum eigenvalue `c₂₁ ^ 2 + c₂₂ ^ 2`. -/
theorem maxEigenvalue_coeffMatrixH (c₂₁ c₂₂ : ℝ) :
    (isSymm_coeffMatrixH c₂₁ c₂₂).maxEigenvalue = c₂₁ ^ 2 + c₂₂ ^ 2 := by
  have heq : coeffMatrixH c₂₁ c₂₂ = coeffMatrixL c₂₁ c₂₂ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  simp_rw [heq]; exact maxEigenvalue_coeffMatrixL c₂₁ c₂₂

/-- Generalized matrix eigenpair `v ≠ 0 ∧ M *ᵥ v = lam • (P *ᵥ v)`. -/
def IsGenEigenpair {ι : Type*} [Fintype ι] (M P : Matrix ι ι ℝ) (lam : ℝ) (v : ι → ℝ) : Prop :=
  v ≠ 0 ∧ M *ᵥ v = lam • (P *ᵥ v)

/-- Definitional unfolding of `IsGenEigenpair`. -/
theorem isGenEigenpair_def {ι : Type*} [Fintype ι] (M P : Matrix ι ι ℝ) (lam : ℝ) (v : ι → ℝ) :
    IsGenEigenpair M P lam v = (v ≠ 0 ∧ M *ᵥ v = lam • (P *ᵥ v)) := by rfl

@[simp, grind =] theorem isGenEigenpair_iff {ι : Type*} [Fintype ι]
    {M P : Matrix ι ι ℝ} {lam : ℝ} {v : ι → ℝ} :
    IsGenEigenpair M P lam v ↔ v ≠ 0 ∧ M *ᵥ v = lam • (P *ᵥ v) := by exact Iff.rfl

/-- When `IsUnit P`, `IsGenEigenpair M P lam v` iff `v ≠ 0 ∧ (P⁻¹ * M) *ᵥ v = lam • v`. -/
theorem isGenEigenpair_iff_inv_mul_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M P : Matrix ι ι ℝ} (hP : IsUnit P) {lam : ℝ} {v : ι → ℝ} :
    IsGenEigenpair M P lam v ↔ v ≠ 0 ∧ (P⁻¹ * M) *ᵥ v = lam • v := by
  have hdet : IsUnit P.det := P.isUnit_iff_isUnit_det.mp hP
  rw [isGenEigenpair_iff]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [← Matrix.mulVec_mulVec, h, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul P hdet, Matrix.one_mulVec]
  · have hmul := congrArg (P *ᵥ ·) h
    rwa [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv P hdet,
      Matrix.one_mul, Matrix.mulVec_smul] at hmul

/-- When `IsUnit P`, `(∃ v, IsGenEigenpair M P lam v)` iff `lam ∈ spectrum ℝ (P⁻¹ * M)`. -/
theorem isGenEigenpair_iff_mem_spectrum {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M P : Matrix ι ι ℝ} (hP : IsUnit P) (lam : ℝ) :
    (∃ v, IsGenEigenpair M P lam v) ↔ lam ∈ spectrum ℝ (P⁻¹ * M) := by
  rw [Matrix.mem_spectrum_iff_exists_mulVec_eq_smul]
  exact exists_congr fun _ ↦ isGenEigenpair_iff_inv_mul_mulVec hP

private lemma normalize_isGenEigenpair {ι : Type*} [Fintype ι] {M P : Matrix ι ι ℝ}
    {lam : ℝ} {v : ι → ℝ} (h : IsGenEigenpair M P lam v) :
    ∃ u : ι → ℝ, u ⬝ᵥ u = 1 ∧ IsGenEigenpair M P lam u := by
  have hv_pos := dotProduct_self_pos_of_ne_zero h.1
  have hsqrt_ne : Real.sqrt (v ⬝ᵥ v) ≠ 0 := (Real.sqrt_pos.mpr hv_pos).ne'
  let c := (Real.sqrt (v ⬝ᵥ v))⁻¹
  refine ⟨c • v, ?_, smul_ne_zero (inv_ne_zero hsqrt_ne) h.1, ?_⟩
  · rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc]
    have hc2 : c * c = (v ⬝ᵥ v)⁻¹ := by simp only [c, ← mul_inv, Real.mul_self_sqrt hv_pos.le]
    rw [hc2, inv_mul_cancel₀ hv_pos.ne']
  · rw [Matrix.mulVec_smul, h.2, Matrix.mulVec_smul, smul_comm]

private lemma rayleigh_eq_of_isGenEigenpair {ι : Type*} [Fintype ι] {M P : Matrix ι ι ℝ}
    (hP : P.PosDef) {lam : ℝ} {v : ι → ℝ} (heig : IsGenEigenpair M P lam v) :
    0 < v ⬝ᵥ (P *ᵥ v) ∧ lam = (v ⬝ᵥ (M *ᵥ v)) / (v ⬝ᵥ (P *ᵥ v)) := by
  have hPpos : 0 < v ⬝ᵥ (P *ᵥ v) := by
    simpa only [star_trivial] using hP.dotProduct_mulVec_pos heig.1
  exact ⟨hPpos, by rw [heig.2, dotProduct_smul, smul_eq_mul, mul_div_cancel_right₀ _ hPpos.ne']⟩

/-- Iterate-dependent Rayleigh quotient enclosure on a nonempty finite pixel index type for unit
generalized eigenvectors when `AL = AH = A`, `0 ≤ β ≤ α`, `0 ≤ ρ`, and `g, s > 0`. -/
theorem lemma_bound_rayleigh_mem_Icc {ιM ιN : Type*}
    [Fintype ιM] [Fintype ιN] [DecidableEq ιN] [Nonempty ιN]
    (c₁₁ c₁₂ c₂₁ c₂₂ : ℝ) (A : Matrix ιM ιN ℝ) {α β ρ : ℝ}
    (hβ0 : 0 ≤ β) (hβα : β ≤ α) (hρ0 : 0 ≤ ρ)
    {g s : Fin 2 × ιN → ℝ} (hg : ∀ p, 0 < g p) (hs : ∀ p, 0 < s p)
    {lam : ℝ} {v : Fin 2 × ιN → ℝ} (hv : v ⬝ᵥ v = 1)
    (heig : IsGenEigenpair (normalEqMatrix c₁₁ c₁₂ c₂₁ c₂₂ A A α β g s)
      (preconditionerMatrix c₁₁ c₁₂ c₂₁ c₂₂ α β ρ ρ g s) lam v) :
    let hF := isSymm_coeffMatrixF c₁₁ c₁₂ c₂₁ c₂₂
    let C := v ⬝ᵥ (invDiagMulDiag g s *ᵥ v)
    lam ∈ Set.Icc
      ((α - β + C) / (ρ * hF.maxEigenvalue + α + β + C))
      ((‖A‖ ^ 2 * hF.maxEigenvalue + α + β + C) / (ρ * hF.minEigenvalue + α - β + C)) := by
  dsimp only
  set hF := isSymm_coeffMatrixF c₁₁ c₁₂ c₂₁ c₂₂
  set C := v ⬝ᵥ (invDiagMulDiag g s *ᵥ v)
  have hP_pd := posDef_preconditionerMatrix c₁₁ c₁₂ c₂₁ c₂₂ ⟨by linarith, hβα⟩ hρ0 hρ0 hg hs
  obtain ⟨hPv_pos, hlam_eq⟩ := rayleigh_eq_of_isGenEigenpair hP_pd heig
  have hK_bounds := dotProduct_mulVec_kronecker_one_mem_Icc (isSymm_regKernelK α β) v
  rw [minEigenvalue_regKernelK_of_nonneg α hβ0, maxEigenvalue_regKernelK_of_nonneg α hβ0,
    hv, mul_one, mul_one] at hK_bounds
  have hF_one := dotProduct_mulVec_kronecker_one_mem_Icc hF v
  rw [hv, mul_one, mul_one] at hF_one
  have hF_rho : v ⬝ᵥ ((coeffMatrixF c₁₁ c₁₂ c₂₁ c₂₂ ⊗ₖ (ρ • (1 : Matrix ιN ιN ℝ))) *ᵥ v) ∈
      Set.Icc (ρ * hF.minEigenvalue) (ρ * hF.maxEigenvalue) := by
    rw [Matrix.kronecker_smul, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    exact ⟨mul_le_mul_of_nonneg_left hF_one.1 hρ0, mul_le_mul_of_nonneg_left hF_one.2 hρ0⟩
  have hFA_bounds := dotProduct_mulVec_kronecker_mem_Icc_of_posSemidef hF
    (isSymm_transpose_mul_self A) (posSemidef_coeffMatrixF c₁₁ c₁₂ c₂₁ c₂₂)
    (posSemidef_transpose_mul_self A) v
  rw [maxEigenvalue_transpose_mul_eq_opNorm_sq A, hv, mul_one,
    mul_comm hF.maxEigenvalue] at hFA_bounds
  have hMv : v ⬝ᵥ (normalEqMatrix c₁₁ c₁₂ c₂₁ c₂₂ A A α β g s *ᵥ v) =
      v ⬝ᵥ ((coeffMatrixF c₁₁ c₁₂ c₂₁ c₂₂ ⊗ₖ (Aᵀ * A)) *ᵥ v) +
        v ⬝ᵥ ((regKernelK α β ⊗ₖ (1 : Matrix ιN ιN ℝ)) *ᵥ v) + C := by
    rw [normalEqMatrix_eq_kronecker_of_eq c₁₁ c₁₂ c₂₁ c₂₂ rfl α β g s,
      Matrix.add_mulVec, Matrix.add_mulVec, dotProduct_add, dotProduct_add]
  have hPv : v ⬝ᵥ (preconditionerMatrix c₁₁ c₁₂ c₂₁ c₂₂ α β ρ ρ g s *ᵥ v) =
      v ⬝ᵥ ((coeffMatrixF c₁₁ c₁₂ c₂₁ c₂₂ ⊗ₖ (ρ • (1 : Matrix ιN ιN ℝ))) *ᵥ v) +
        v ⬝ᵥ ((regKernelK α β ⊗ₖ (1 : Matrix ιN ιN ℝ)) *ᵥ v) + C := by
    rw [preconditionerMatrix_eq_kronecker_of_eq c₁₁ c₁₂ c₂₁ c₂₂ α β rfl g s,
      Matrix.add_mulVec, Matrix.add_mulVec, dotProduct_add, dotProduct_add]
  have hC_pos : 0 < C := by
    simpa only [C, star_trivial] using (posDef_invDiagMulDiag hg hs).dotProduct_mulVec_pos heig.1
  have hlamF_nn := minEigenvalue_coeffMatrixF_nonneg c₁₁ c₁₂ c₂₁ c₂₂
  have hnum_lo : α - β + C ≤ v ⬝ᵥ (normalEqMatrix c₁₁ c₁₂ c₂₁ c₂₂ A A α β g s *ᵥ v) := by
    rw [hMv]; linarith [hFA_bounds.1, hK_bounds.1]
  have hnum_hi : v ⬝ᵥ (normalEqMatrix c₁₁ c₁₂ c₂₁ c₂₂ A A α β g s *ᵥ v) ≤
      ‖A‖ ^ 2 * hF.maxEigenvalue + α + β + C := by
    rw [hMv]; linarith [hFA_bounds.2, hK_bounds.2]
  have hden_lo : ρ * hF.minEigenvalue + α - β + C ≤
      v ⬝ᵥ (preconditionerMatrix c₁₁ c₁₂ c₂₁ c₂₂ α β ρ ρ g s *ᵥ v) := by
    rw [hPv]; linarith [hF_rho.1, hK_bounds.1]
  have hden_hi : v ⬝ᵥ (preconditionerMatrix c₁₁ c₁₂ c₂₁ c₂₂ α β ρ ρ g s *ᵥ v) ≤
      ρ * hF.maxEigenvalue + α + β + C := by
    rw [hPv]; linarith [hF_rho.2, hK_bounds.2]
  have hden_lo_pos : 0 < ρ * hF.minEigenvalue + α - β + C := by
    linarith [mul_nonneg hρ0 hlamF_nn]
  rw [hlam_eq]
  exact ⟨(div_le_div_of_nonneg_left (by linarith) hPv_pos hden_hi).trans
      (div_le_div_of_nonneg_right hnum_lo hPv_pos.le),
    (div_le_div_of_nonneg_right hnum_hi hPv_pos.le).trans
      (div_le_div_of_nonneg_left (by linarith [hnum_lo]) hden_lo_pos hden_lo)⟩

/-- **Identical-geometry preconditioned eigenvalue bound (generalized eigenpair form)**: on a
nonempty finite pixel index type, when `AL = AH = A`, `0 ≤ β ≤ α`, `0 ≤ ρ ≤ ‖A‖ ^ 2`,
`0 < ρ * λ_F + α - β`, and `g, s > 0`, every generalized eigenvalue `lam` of `(M, P)` lies in
`[(α - β) / (ρ * Λ_F + α + β), (‖A‖ ^ 2 * Λ_F + α + β) / (ρ * λ_F + α - β)]`. -/
theorem lemma_bound_eigenpair {ιM ιN : Type*}
    [Fintype ιM] [Fintype ιN] [DecidableEq ιN] [Nonempty ιN]
    (c₁₁ c₁₂ c₂₁ c₂₂ : ℝ) (A : Matrix ιM ιN ℝ) {α β ρ : ℝ}
    (hβ0 : 0 ≤ β) (hβα : β ≤ α) (hρ0 : 0 ≤ ρ) (hρ_hi : ρ ≤ ‖A‖ ^ 2)
    (hden : 0 < ρ * (isSymm_coeffMatrixF c₁₁ c₁₂ c₂₁ c₂₂).minEigenvalue + α - β)
    {g s : Fin 2 × ιN → ℝ} (hg : ∀ p, 0 < g p) (hs : ∀ p, 0 < s p)
    {lam : ℝ} {v : Fin 2 × ιN → ℝ}
    (heig : IsGenEigenpair (normalEqMatrix c₁₁ c₁₂ c₂₁ c₂₂ A A α β g s)
      (preconditionerMatrix c₁₁ c₁₂ c₂₁ c₂₂ α β ρ ρ g s) lam v) :
    let hF := isSymm_coeffMatrixF c₁₁ c₁₂ c₂₁ c₂₂
    lam ∈ Set.Icc
      ((α - β) / (ρ * hF.maxEigenvalue + α + β))
      ((‖A‖ ^ 2 * hF.maxEigenvalue + α + β) / (ρ * hF.minEigenvalue + α - β)) := by
  dsimp only
  set hF := isSymm_coeffMatrixF c₁₁ c₁₂ c₂₁ c₂₂
  obtain ⟨u, hu1, hu_eig⟩ := normalize_isGenEigenpair heig
  have hray := lemma_bound_rayleigh_mem_Icc c₁₁ c₁₂ c₂₁ c₂₂ A hβ0 hβα hρ0 hg hs hu1 hu_eig
  set C := u ⬝ᵥ (invDiagMulDiag g s *ᵥ u)
  have hC_pos : 0 < C := by
    simpa only [C, star_trivial] using (posDef_invDiagMulDiag hg hs).dotProduct_mulVec_pos hu_eig.1
  have hlamF_nn := minEigenvalue_coeffMatrixF_nonneg c₁₁ c₁₂ c₂₁ c₂₂
  have hF_le := hF.minEigenvalue_le_maxEigenvalue
  have hden_hi_pos : 0 < ρ * hF.maxEigenvalue + α + β := by
    linarith [mul_le_mul_of_nonneg_left hF_le hρ0]
  have hρ_le_op : ρ * hF.minEigenvalue ≤ ‖A‖ ^ 2 * hF.maxEigenvalue :=
    mul_le_mul hρ_hi hF_le hlamF_nn (sq_nonneg _)
  exact ⟨((div_add_ge_div_iff_le hden_hi_pos hC_pos).mpr
      (by linarith [mul_nonneg hρ0 (le_trans hlamF_nn hF_le)])).trans hray.1,
    hray.2.trans ((div_add_le_div_iff_le hden hC_pos).mpr (by linarith))⟩

/-- **Identical-geometry preconditioned eigenvalue bound (`spectrum` form)**: on a nonempty finite
pixel index type, when `AL = AH = A`, `0 ≤ β ≤ α`, `0 ≤ ρ ≤ ‖A‖ ^ 2`, `0 < ρ * λ_F + α - β`, and
`g, s > 0`, every eigenvalue of `P⁻¹ * M` lies in
`[(α - β) / (ρ * Λ_F + α + β), (‖A‖ ^ 2 * Λ_F + α + β) / (ρ * λ_F + α - β)]`. -/
theorem lemma_bound_spectrum {ιM ιN : Type*}
    [Fintype ιM] [Fintype ιN] [DecidableEq ιN] [Nonempty ιN]
    (c₁₁ c₁₂ c₂₁ c₂₂ : ℝ) (A : Matrix ιM ιN ℝ) {α β ρ : ℝ}
    (hβ0 : 0 ≤ β) (hβα : β ≤ α) (hρ0 : 0 ≤ ρ) (hρ_hi : ρ ≤ ‖A‖ ^ 2)
    (hden : 0 < ρ * (isSymm_coeffMatrixF c₁₁ c₁₂ c₂₁ c₂₂).minEigenvalue + α - β)
    {g s : Fin 2 × ιN → ℝ} (hg : ∀ p, 0 < g p) (hs : ∀ p, 0 < s p) {lam : ℝ}
    (hlam : lam ∈ spectrum ℝ
      ((preconditionerMatrix c₁₁ c₁₂ c₂₁ c₂₂ α β ρ ρ g s)⁻¹ *
        normalEqMatrix c₁₁ c₁₂ c₂₁ c₂₂ A A α β g s)) :
    let hF := isSymm_coeffMatrixF c₁₁ c₁₂ c₂₁ c₂₂
    lam ∈ Set.Icc
      ((α - β) / (ρ * hF.maxEigenvalue + α + β))
      ((‖A‖ ^ 2 * hF.maxEigenvalue + α + β) / (ρ * hF.minEigenvalue + α - β)) := by
  have hunit := isUnit_preconditionerMatrix c₁₁ c₁₂ c₂₁ c₂₂ ⟨by linarith, hβα⟩ hρ0 hρ0 hg hs
  obtain ⟨v, hv⟩ := (isGenEigenpair_iff_mem_spectrum hunit lam).mpr hlam
  exact lemma_bound_eigenpair c₁₁ c₁₂ c₂₁ c₂₂ A hβ0 hβα hρ0 hρ_hi hden hg hs hv

end IdenticalGeometrySpectralBound

/-! ### 6. Mixed Coefficient Matrix and Non-Identical Geometry Spectral Bounds -/

section NonidenticalGeometrySpectralBound

/-- Weighted `2 × 2` attenuation matrix `ρL • coeffMatrixL c₁₁ c₁₂ + ρH • coeffMatrixH c₂₁ c₂₂`. -/
def mixedCoeffMatrix (c₁₁ c₁₂ c₂₁ c₂₂ ρL ρH : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  ρL • coeffMatrixL c₁₁ c₁₂ + ρH • coeffMatrixH c₂₁ c₂₂

/-- Definitional unfolding of `mixedCoeffMatrix`. -/
theorem mixedCoeffMatrix_def (c₁₁ c₁₂ c₂₁ c₂₂ ρL ρH : ℝ) :
    mixedCoeffMatrix c₁₁ c₁₂ c₂₁ c₂₂ ρL ρH =
      ρL • coeffMatrixL c₁₁ c₁₂ + ρH • coeffMatrixH c₂₁ c₂₂ := by rfl

@[simp, grind =] theorem mixedCoeffMatrix_apply_zero_zero (c₁₁ c₁₂ c₂₁ c₂₂ ρL ρH : ℝ) :
    mixedCoeffMatrix c₁₁ c₁₂ c₂₁ c₂₂ ρL ρH 0 0 = ρL * c₁₁ ^ 2 + ρH * c₂₁ ^ 2 := by
  simp [mixedCoeffMatrix]

@[simp, grind =] theorem mixedCoeffMatrix_apply_zero_one (c₁₁ c₁₂ c₂₁ c₂₂ ρL ρH : ℝ) :
    mixedCoeffMatrix c₁₁ c₁₂ c₂₁ c₂₂ ρL ρH 0 1 = ρL * (c₁₁ * c₁₂) + ρH * (c₂₁ * c₂₂) := by
  simp [mixedCoeffMatrix]

@[simp, grind =] theorem mixedCoeffMatrix_apply_one_zero (c₁₁ c₁₂ c₂₁ c₂₂ ρL ρH : ℝ) :
    mixedCoeffMatrix c₁₁ c₁₂ c₂₁ c₂₂ ρL ρH 1 0 = ρL * (c₁₁ * c₁₂) + ρH * (c₂₁ * c₂₂) := by
  simp [mixedCoeffMatrix]

@[simp, grind =] theorem mixedCoeffMatrix_apply_one_one (c₁₁ c₁₂ c₂₁ c₂₂ ρL ρH : ℝ) :
    mixedCoeffMatrix c₁₁ c₁₂ c₂₁ c₂₂ ρL ρH 1 1 = ρL * c₁₂ ^ 2 + ρH * c₂₂ ^ 2 := by
  simp [mixedCoeffMatrix]

/-- `mixedCoeffMatrix` is symmetric for all real parameters. -/
theorem isSymm_mixedCoeffMatrix (c₁₁ c₁₂ c₂₁ c₂₂ ρL ρH : ℝ) :
    (mixedCoeffMatrix c₁₁ c₁₂ c₂₁ c₂₂ ρL ρH).IsSymm :=
  ((isSymm_coeffMatrixL c₁₁ c₁₂).smul ρL).add ((isSymm_coeffMatrixH c₂₁ c₂₂).smul ρH)

/-- For `0 ≤ ρL` and `0 ≤ ρH`, `mixedCoeffMatrix` is positive semidefinite. -/
theorem posSemidef_mixedCoeffMatrix (c₁₁ c₁₂ c₂₁ c₂₂ : ℝ) {ρL ρH : ℝ}
    (hρL : 0 ≤ ρL) (hρH : 0 ≤ ρH) :
    (mixedCoeffMatrix c₁₁ c₁₂ c₂₁ c₂₂ ρL ρH).PosSemidef := by
  rw [mixedCoeffMatrix_def]
  exact ((posSemidef_coeffMatrixL c₁₁ c₁₂).smul hρL).add
    ((posSemidef_coeffMatrixH c₂₁ c₂₂).smul hρH)

/-- For `0 ≤ ρL` and `0 ≤ ρH`, the minimum eigenvalue `λ_ρ` of `mixedCoeffMatrix` is nonnegative. -/
theorem minEigenvalue_mixedCoeffMatrix_nonneg (c₁₁ c₁₂ c₂₁ c₂₂ : ℝ) {ρL ρH : ℝ}
    (hρL : 0 ≤ ρL) (hρH : 0 ≤ ρH) :
    0 ≤ (isSymm_mixedCoeffMatrix c₁₁ c₁₂ c₂₁ c₂₂ ρL ρH).minEigenvalue := by
  refine (isSymm_mixedCoeffMatrix c₁₁ c₁₂ c₂₁ c₂₂ ρL ρH).le_minEigenvalue_of_forall_dotProduct_le
    fun v ↦ ?_
  rw [zero_mul]
  simpa only [star_trivial] using
    (posSemidef_mixedCoeffMatrix c₁₁ c₁₂ c₂₁ c₂₂ hρL hρH).dotProduct_mulVec_nonneg v

/-- Weyl upper bound `Λ_ρ ≤ ρL * Λ_FL + ρH * Λ_FH` on `mixedCoeffMatrix` for `0 ≤ ρL`, `0 ≤ ρH`. -/
theorem maxEigenvalue_mixedCoeffMatrix_le (c₁₁ c₁₂ c₂₁ c₂₂ : ℝ) {ρL ρH : ℝ}
    (hρL : 0 ≤ ρL) (hρH : 0 ≤ ρH) :
    (isSymm_mixedCoeffMatrix c₁₁ c₁₂ c₂₁ c₂₂ ρL ρH).maxEigenvalue ≤
      ρL * (isSymm_coeffMatrixL c₁₁ c₁₂).maxEigenvalue +
        ρH * (isSymm_coeffMatrixH c₂₁ c₂₂).maxEigenvalue := by
  refine (isSymm_mixedCoeffMatrix c₁₁ c₁₂ c₂₁ c₂₂ ρL ρH).maxEigenvalue_le_of_forall_le_dotProduct
    fun v ↦ ?_
  rw [mixedCoeffMatrix_def, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
    dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, add_mul,
    mul_assoc, mul_assoc]
  have hL := (isSymm_coeffMatrixL c₁₁ c₁₂).dotProduct_mulVec_le_maxEigenvalue_mul v
  have hH := (isSymm_coeffMatrixH c₂₁ c₂₂).dotProduct_mulVec_le_maxEigenvalue_mul v
  exact add_le_add (mul_le_mul_of_nonneg_left hL hρL) (mul_le_mul_of_nonneg_left hH hρH)

/-- Kronecker form `P = (ρL F_L + ρH F_H) ⊗ₖ 1 + K ⊗ₖ 1 + G⁻¹ S` of `preconditionerMatrix`. -/
theorem preconditionerMatrix_eq_mixedCoeffMatrix_kronecker {ιN : Type*} [DecidableEq ιN]
    (c₁₁ c₁₂ c₂₁ c₂₂ α β ρL ρH : ℝ) (g s : Fin 2 × ιN → ℝ) :
    preconditionerMatrix c₁₁ c₁₂ c₂₁ c₂₂ α β ρL ρH g s =
      mixedCoeffMatrix c₁₁ c₁₂ c₂₁ c₂₂ ρL ρH ⊗ₖ (1 : Matrix ιN ιN ℝ) +
        regKernelK α β ⊗ₖ (1 : Matrix ιN ιN ℝ) + invDiagMulDiag g s := by
  rw [preconditionerMatrix_eq_kronecker, mixedCoeffMatrix_def, Matrix.add_kronecker,
    Matrix.smul_kronecker, Matrix.smul_kronecker, Matrix.kronecker_smul, Matrix.kronecker_smul]

/-- Iterate-dependent Rayleigh quotient enclosure on a nonempty finite pixel index type for unit
generalized eigenvectors with general geometries `AL` and `AH`, `0 ≤ β ≤ α`, `0 ≤ ρL, ρH`, and
`g, s > 0`. -/
theorem spectralBound_nonidentical_rayleigh_mem_Icc {ιM ιN : Type*}
    [Fintype ιM] [Fintype ιN] [DecidableEq ιN] [Nonempty ιN]
    (c₁₁ c₁₂ c₂₁ c₂₂ : ℝ) (AL AH : Matrix ιM ιN ℝ) {α β ρL ρH : ℝ}
    (hβ0 : 0 ≤ β) (hβα : β ≤ α) (hρL0 : 0 ≤ ρL) (hρH0 : 0 ≤ ρH)
    {g s : Fin 2 × ιN → ℝ} (hg : ∀ p, 0 < g p) (hs : ∀ p, 0 < s p)
    {lam : ℝ} {v : Fin 2 × ιN → ℝ} (hv : v ⬝ᵥ v = 1)
    (heig : IsGenEigenpair (normalEqMatrix c₁₁ c₁₂ c₂₁ c₂₂ AL AH α β g s)
      (preconditionerMatrix c₁₁ c₁₂ c₂₁ c₂₂ α β ρL ρH g s) lam v) :
    let hFL := isSymm_coeffMatrixL c₁₁ c₁₂
    let hFH := isSymm_coeffMatrixH c₂₁ c₂₂
    let hMρ := isSymm_mixedCoeffMatrix c₁₁ c₁₂ c₂₁ c₂₂ ρL ρH
    let C := v ⬝ᵥ (invDiagMulDiag g s *ᵥ v)
    lam ∈ Set.Icc
      ((α - β + C) / (hMρ.maxEigenvalue + α + β + C))
      ((‖AL‖ ^ 2 * hFL.maxEigenvalue + ‖AH‖ ^ 2 * hFH.maxEigenvalue + α + β + C) /
        (hMρ.minEigenvalue + α - β + C)) := by
  dsimp only
  set hFL := isSymm_coeffMatrixL c₁₁ c₁₂
  set hFH := isSymm_coeffMatrixH c₂₁ c₂₂
  set hMρ := isSymm_mixedCoeffMatrix c₁₁ c₁₂ c₂₁ c₂₂ ρL ρH
  set C := v ⬝ᵥ (invDiagMulDiag g s *ᵥ v)
  have hP_pd := posDef_preconditionerMatrix c₁₁ c₁₂ c₂₁ c₂₂ ⟨by linarith, hβα⟩ hρL0 hρH0 hg hs
  obtain ⟨hPv_pos, hlam_eq⟩ := rayleigh_eq_of_isGenEigenpair hP_pd heig
  have hK_bounds := dotProduct_mulVec_kronecker_one_mem_Icc (isSymm_regKernelK α β) v
  rw [minEigenvalue_regKernelK_of_nonneg α hβ0, maxEigenvalue_regKernelK_of_nonneg α hβ0,
    hv, mul_one, mul_one] at hK_bounds
  have hMρ_bounds := dotProduct_mulVec_kronecker_one_mem_Icc hMρ v
  rw [hv, mul_one, mul_one] at hMρ_bounds
  have hFL_bounds := dotProduct_mulVec_kronecker_mem_Icc_of_posSemidef hFL
    (isSymm_transpose_mul_self AL) (posSemidef_coeffMatrixL c₁₁ c₁₂)
    (posSemidef_transpose_mul_self AL) v
  rw [maxEigenvalue_transpose_mul_eq_opNorm_sq AL, hv, mul_one,
    mul_comm hFL.maxEigenvalue] at hFL_bounds
  have hFH_bounds := dotProduct_mulVec_kronecker_mem_Icc_of_posSemidef hFH
    (isSymm_transpose_mul_self AH) (posSemidef_coeffMatrixH c₂₁ c₂₂)
    (posSemidef_transpose_mul_self AH) v
  rw [maxEigenvalue_transpose_mul_eq_opNorm_sq AH, hv, mul_one,
    mul_comm hFH.maxEigenvalue] at hFH_bounds
  have hMv : v ⬝ᵥ (normalEqMatrix c₁₁ c₁₂ c₂₁ c₂₂ AL AH α β g s *ᵥ v) =
      v ⬝ᵥ ((coeffMatrixL c₁₁ c₁₂ ⊗ₖ (ALᵀ * AL)) *ᵥ v) +
        v ⬝ᵥ ((coeffMatrixH c₂₁ c₂₂ ⊗ₖ (AHᵀ * AH)) *ᵥ v) +
        v ⬝ᵥ ((regKernelK α β ⊗ₖ (1 : Matrix ιN ιN ℝ)) *ᵥ v) + C := by
    rw [normalEqMatrix_eq_kronecker, Matrix.add_mulVec, Matrix.add_mulVec, Matrix.add_mulVec,
      dotProduct_add, dotProduct_add, dotProduct_add]
  have hPv : v ⬝ᵥ (preconditionerMatrix c₁₁ c₁₂ c₂₁ c₂₂ α β ρL ρH g s *ᵥ v) =
      v ⬝ᵥ ((mixedCoeffMatrix c₁₁ c₁₂ c₂₁ c₂₂ ρL ρH ⊗ₖ (1 : Matrix ιN ιN ℝ)) *ᵥ v) +
        v ⬝ᵥ ((regKernelK α β ⊗ₖ (1 : Matrix ιN ιN ℝ)) *ᵥ v) + C := by
    rw [preconditionerMatrix_eq_mixedCoeffMatrix_kronecker, Matrix.add_mulVec, Matrix.add_mulVec,
      dotProduct_add, dotProduct_add]
  have hC_pos : 0 < C := by
    simpa only [C, star_trivial] using (posDef_invDiagMulDiag hg hs).dotProduct_mulVec_pos heig.1
  have hlam_rho_nn := minEigenvalue_mixedCoeffMatrix_nonneg c₁₁ c₁₂ c₂₁ c₂₂ hρL0 hρH0
  have hnum_lo : α - β + C ≤ v ⬝ᵥ (normalEqMatrix c₁₁ c₁₂ c₂₁ c₂₂ AL AH α β g s *ᵥ v) := by
    rw [hMv]; linarith [hFL_bounds.1, hFH_bounds.1, hK_bounds.1]
  have hnum_hi : v ⬝ᵥ (normalEqMatrix c₁₁ c₁₂ c₂₁ c₂₂ AL AH α β g s *ᵥ v) ≤
      ‖AL‖ ^ 2 * hFL.maxEigenvalue + ‖AH‖ ^ 2 * hFH.maxEigenvalue + α + β + C := by
    rw [hMv]; linarith [hFL_bounds.2, hFH_bounds.2, hK_bounds.2]
  have hden_lo : hMρ.minEigenvalue + α - β + C ≤
      v ⬝ᵥ (preconditionerMatrix c₁₁ c₁₂ c₂₁ c₂₂ α β ρL ρH g s *ᵥ v) := by
    rw [hPv]; linarith [hMρ_bounds.1, hK_bounds.1]
  have hden_hi : v ⬝ᵥ (preconditionerMatrix c₁₁ c₁₂ c₂₁ c₂₂ α β ρL ρH g s *ᵥ v) ≤
      hMρ.maxEigenvalue + α + β + C := by
    rw [hPv]; linarith [hMρ_bounds.2, hK_bounds.2]
  have hden_lo_pos : 0 < hMρ.minEigenvalue + α - β + C := by linarith
  rw [hlam_eq]
  exact ⟨(div_le_div_of_nonneg_left (by linarith) hPv_pos hden_hi).trans
      (div_le_div_of_nonneg_right hnum_lo hPv_pos.le),
    (div_le_div_of_nonneg_right hnum_hi hPv_pos.le).trans
      (div_le_div_of_nonneg_left (by linarith [hnum_lo]) hden_lo_pos hden_lo)⟩

/-- **Non-identical geometry preconditioned eigenvalue bound (generalized eigenpair form)**: on a
nonempty finite pixel index type, for general `AL, AH`, `0 ≤ β ≤ α`, `0 ≤ ρL ≤ ‖AL‖ ^ 2`,
`0 ≤ ρH ≤ ‖AH‖ ^ 2`, `0 < λ_ρ + α - β`, and `g, s > 0`, every generalized eigenvalue `lam` of
`(M, P)` lies in
`[(α - β) / (Λ_ρ + α + β), (‖AL‖ ^ 2 * Λ_FL + ‖AH‖ ^ 2 * Λ_FH + α + β) / (λ_ρ + α - β)]`. -/
theorem spectralBound_nonidentical_eigenpair {ιM ιN : Type*}
    [Fintype ιM] [Fintype ιN] [DecidableEq ιN] [Nonempty ιN]
    (c₁₁ c₁₂ c₂₁ c₂₂ : ℝ) (AL AH : Matrix ιM ιN ℝ) {α β ρL ρH : ℝ}
    (hβ0 : 0 ≤ β) (hβα : β ≤ α) (hρL0 : 0 ≤ ρL) (hρL_hi : ρL ≤ ‖AL‖ ^ 2)
    (hρH0 : 0 ≤ ρH) (hρH_hi : ρH ≤ ‖AH‖ ^ 2)
    (hden : 0 < (isSymm_mixedCoeffMatrix c₁₁ c₁₂ c₂₁ c₂₂ ρL ρH).minEigenvalue + α - β)
    {g s : Fin 2 × ιN → ℝ} (hg : ∀ p, 0 < g p) (hs : ∀ p, 0 < s p)
    {lam : ℝ} {v : Fin 2 × ιN → ℝ}
    (heig : IsGenEigenpair (normalEqMatrix c₁₁ c₁₂ c₂₁ c₂₂ AL AH α β g s)
      (preconditionerMatrix c₁₁ c₁₂ c₂₁ c₂₂ α β ρL ρH g s) lam v) :
    let hFL := isSymm_coeffMatrixL c₁₁ c₁₂
    let hFH := isSymm_coeffMatrixH c₂₁ c₂₂
    let hMρ := isSymm_mixedCoeffMatrix c₁₁ c₁₂ c₂₁ c₂₂ ρL ρH
    lam ∈ Set.Icc
      ((α - β) / (hMρ.maxEigenvalue + α + β))
      ((‖AL‖ ^ 2 * hFL.maxEigenvalue + ‖AH‖ ^ 2 * hFH.maxEigenvalue + α + β) /
        (hMρ.minEigenvalue + α - β)) := by
  dsimp only
  set hFL := isSymm_coeffMatrixL c₁₁ c₁₂
  set hFH := isSymm_coeffMatrixH c₂₁ c₂₂
  set hMρ := isSymm_mixedCoeffMatrix c₁₁ c₁₂ c₂₁ c₂₂ ρL ρH
  obtain ⟨u, hu1, hu_eig⟩ := normalize_isGenEigenpair heig
  have hray := spectralBound_nonidentical_rayleigh_mem_Icc c₁₁ c₁₂ c₂₁ c₂₂ AL AH
    hβ0 hβα hρL0 hρH0 hg hs hu1 hu_eig
  set C := u ⬝ᵥ (invDiagMulDiag g s *ᵥ u)
  have hC_pos : 0 < C := by
    simpa only [C, star_trivial] using (posDef_invDiagMulDiag hg hs).dotProduct_mulVec_pos hu_eig.1
  have hlam_rho_nn := minEigenvalue_mixedCoeffMatrix_nonneg c₁₁ c₁₂ c₂₁ c₂₂ hρL0 hρH0
  have hMρ_le := hMρ.minEigenvalue_le_maxEigenvalue
  have hden_hi_pos : 0 < hMρ.maxEigenvalue + α + β := by linarith
  have hFL_nn : 0 ≤ hFL.maxEigenvalue := by rw [maxEigenvalue_coeffMatrixL]; positivity
  have hFH_nn : 0 ≤ hFH.maxEigenvalue := by rw [maxEigenvalue_coeffMatrixH]; positivity
  have hweyl : hMρ.minEigenvalue ≤
      ‖AL‖ ^ 2 * hFL.maxEigenvalue + ‖AH‖ ^ 2 * hFH.maxEigenvalue :=
    hMρ_le.trans ((maxEigenvalue_mixedCoeffMatrix_le c₁₁ c₁₂ c₂₁ c₂₂ hρL0 hρH0).trans
      (add_le_add (mul_le_mul_of_nonneg_right hρL_hi hFL_nn)
        (mul_le_mul_of_nonneg_right hρH_hi hFH_nn)))
  exact ⟨((div_add_ge_div_iff_le hden_hi_pos hC_pos).mpr
      (by linarith [le_trans hlam_rho_nn hMρ_le])).trans hray.1,
    hray.2.trans ((div_add_le_div_iff_le hden hC_pos).mpr (by linarith))⟩

/-- **Non-identical geometry preconditioned eigenvalue bound (`spectrum` form)**: on a nonempty
finite pixel index type, for general `AL, AH`, `0 ≤ β ≤ α`, `0 ≤ ρL ≤ ‖AL‖ ^ 2`,
`0 ≤ ρH ≤ ‖AH‖ ^ 2`, `0 < λ_ρ + α - β`, and `g, s > 0`, every eigenvalue of `P⁻¹ * M` lies in
`[(α - β) / (Λ_ρ + α + β), (‖AL‖ ^ 2 * Λ_FL + ‖AH‖ ^ 2 * Λ_FH + α + β) / (λ_ρ + α - β)]`. -/
theorem spectralBound_nonidentical_spectrum {ιM ιN : Type*}
    [Fintype ιM] [Fintype ιN] [DecidableEq ιN] [Nonempty ιN]
    (c₁₁ c₁₂ c₂₁ c₂₂ : ℝ) (AL AH : Matrix ιM ιN ℝ) {α β ρL ρH : ℝ}
    (hβ0 : 0 ≤ β) (hβα : β ≤ α) (hρL0 : 0 ≤ ρL) (hρL_hi : ρL ≤ ‖AL‖ ^ 2)
    (hρH0 : 0 ≤ ρH) (hρH_hi : ρH ≤ ‖AH‖ ^ 2)
    (hden : 0 < (isSymm_mixedCoeffMatrix c₁₁ c₁₂ c₂₁ c₂₂ ρL ρH).minEigenvalue + α - β)
    {g s : Fin 2 × ιN → ℝ} (hg : ∀ p, 0 < g p) (hs : ∀ p, 0 < s p) {lam : ℝ}
    (hlam : lam ∈ spectrum ℝ
      ((preconditionerMatrix c₁₁ c₁₂ c₂₁ c₂₂ α β ρL ρH g s)⁻¹ *
        normalEqMatrix c₁₁ c₁₂ c₂₁ c₂₂ AL AH α β g s)) :
    let hFL := isSymm_coeffMatrixL c₁₁ c₁₂
    let hFH := isSymm_coeffMatrixH c₂₁ c₂₂
    let hMρ := isSymm_mixedCoeffMatrix c₁₁ c₁₂ c₂₁ c₂₂ ρL ρH
    lam ∈ Set.Icc
      ((α - β) / (hMρ.maxEigenvalue + α + β))
      ((‖AL‖ ^ 2 * hFL.maxEigenvalue + ‖AH‖ ^ 2 * hFH.maxEigenvalue + α + β) /
        (hMρ.minEigenvalue + α - β)) := by
  have hunit := isUnit_preconditionerMatrix c₁₁ c₁₂ c₂₁ c₂₂ ⟨by linarith, hβα⟩ hρL0 hρH0 hg hs
  obtain ⟨v, hv⟩ := (isGenEigenpair_iff_mem_spectrum hunit lam).mpr hlam
  exact spectralBound_nonidentical_eigenpair c₁₁ c₁₂ c₂₁ c₂₂ AL AH
    hβ0 hβα hρL0 hρL_hi hρH0 hρH_hi hden hg hs hv

end NonidenticalGeometrySpectralBound

end Papers.arxiv_2107_03535
