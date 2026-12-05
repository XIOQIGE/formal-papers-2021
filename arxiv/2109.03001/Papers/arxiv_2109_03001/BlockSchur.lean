module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meijia Yang, Yong Xia, Shu Wang, "Unifying
   Farkas lemma and S-lemma: new theory and applications in nonquadratic nonconvex
   optimization", arXiv:2109.03001, https://arxiv.org/abs/2109.03001. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import PaperLib.NumericalAnalysis.FiniteElement.StiffnessMatrix.Basic
public import PaperLib.Optimization.Conic.YakubovichSLemma

/-!
# Homogenized Block LMIs, Generalized Schur Complements, and Spectral Resolvent Calculus

This module develops the matrix-analytic and spectral foundations for the hidden-convexity
reformulations in Yang, Xia, and Wang (`arXiv:2109.03001v1`), proved under standard Lean axioms:

1. **Homogenized block linear matrix inequality (LMI) characterization**: equivalence between
   nonnegativity of an inhomogeneous real quadratic function
   `x ↦ x ⬝ᵥ A *ᵥ x + 2 * (a ⬝ᵥ x) + c` on `n → ℝ` and positive semidefiniteness of the
   `(n ⊕ Unit) × (n ⊕ Unit)` homogenized block matrix `Matrix.homogQuadMatrix A a c`.
2. **Moore–Penrose quadratic minimization over positive semidefinite matrices**: symmetry and
   positive semidefiniteness of `P.pinv`, range-projector characterization
   `u ∈ Set.range P.mulVec ↔ (P * P.pinv) *ᵥ u = u`, isotropic kernel characterization
   `x ⬝ᵥ P *ᵥ x = 0 ↔ P *ᵥ x = 0`, completing the square via `P.pinv`, and exact optimality
   equation `P *ᵥ x + u = 0` for the quadratic minimum `-u ⬝ᵥ P.pinv *ᵥ u`.
3. **Albert's generalized Schur complement**: exact equivalence between
   `(Matrix.homogQuadMatrix P u c).PosSemidef` and
   `P.PosSemidef ∧ u ∈ Set.range P.mulVec ∧ u ⬝ᵥ P.pinv *ᵥ u ≤ c`, together with its strict
   positive-definite specialization using `P⁻¹`.
4. **Spectral shift, definiteness thresholds, and eigenbasis resolvent calculus**: identity shift
   formulas for `Matrix.IsSymm.minEigenvalue`, exact `PosSemidef` and `PosDef` thresholds for
   `A + lam • 1` and `A - lam • 1`, orthogonal-eigenvector diagonalization of `(A ± lam • 1).pinv`,
   range characterization of `A - hA.minEigenvalue • 1`, closed-form spectral series for
   `u ⬝ᵥ (A ± lam • 1)⁻¹ *ᵥ u`, `u ⬝ᵥ (A ± lam • 1).pinv *ᵥ u`, and
   `((A ± lam • 1).pinv *ᵥ u) ⬝ᵥ ((A ± lam • 1).pinv *ᵥ u)` up to the boundary eigenvalue
   `hA.minEigenvalue`, monotonicity along the resolvent ray, and lower blow-up bounds of order
   `c / (lam + hA.minEigenvalue)` and `c / (hA.minEigenvalue - lam)` outside the critical range.

## Main declarations

- `Papers.arxiv_2109_03001.homogQuadMatrix_posSemidef_iff_isSymm_and_forall`,
  `Papers.arxiv_2109_03001.homogQuadMatrix_posSemidef_iff`: block LMI equivalence for
  nonnegative inhomogeneous quadratic functions.
- `Papers.arxiv_2109_03001.isSymm_pinv`, `Papers.arxiv_2109_03001.posSemidef_pinv`,
  `Papers.arxiv_2109_03001.mem_range_mulVec_iff_mul_pinv_mulVec`,
  `Papers.arxiv_2109_03001.mul_pinv_mulVec_eq_self_of_mem_range`,
  `Papers.arxiv_2109_03001.dotProduct_pinv_mulVec_eq_zero_of_mulVec_eq_zero`,
  `Papers.arxiv_2109_03001.range_transpose_mul_self_mulVec`,
  `Papers.arxiv_2109_03001.dotProduct_pinv_mulVec_nonneg`,
  `Papers.arxiv_2109_03001.posSemidef_dotProduct_mulVec_eq_zero_iff`,
  `Papers.arxiv_2109_03001.quad_add_two_dotProduct_eq_sq_sub_pinv`,
  `Papers.arxiv_2109_03001.neg_dotProduct_pinv_le_quad_add_two_dotProduct`,
  `Papers.arxiv_2109_03001.quad_add_two_dotProduct_add_pinv_eq_zero_iff`: Moore–Penrose
  pseudoinverse calculus and completing the square on positive semidefinite matrices.
- `Papers.arxiv_2109_03001.homogQuadMatrix_posSemidef_iff_schur`,
  `Papers.arxiv_2109_03001.homogQuadMatrix_posSemidef_iff_of_posDef`: Albert's generalized
  Schur complement and its positive-definite specialization.
- `Papers.arxiv_2109_03001.minEigenvalue_add_smul_one`,
  `Papers.arxiv_2109_03001.minEigenvalue_sub_smul_one`,
  `Papers.arxiv_2109_03001.posSemidef_add_smul_one_iff`,
  `Papers.arxiv_2109_03001.posDef_add_smul_one_iff`,
  `Papers.arxiv_2109_03001.posSemidef_sub_smul_one_iff`,
  `Papers.arxiv_2109_03001.posDef_sub_smul_one_iff`: spectral shift and Loewner positivity
  thresholds in terms of `hA.minEigenvalue`.
- `Papers.arxiv_2109_03001.mem_range_sub_minEigenvalue_smul_one_iff`,
  `Papers.arxiv_2109_03001.dotProduct_add_smul_one_inv_mulVec`,
  `Papers.arxiv_2109_03001.dotProduct_add_smul_one_inv_mulVec_self`,
  `Papers.arxiv_2109_03001.mem_range_add_smul_one_of_mem_range_sub_minEigenvalue`,
  `Papers.arxiv_2109_03001.dotProduct_add_smul_one_pinv_mulVec_of_mem_range`,
  `Papers.arxiv_2109_03001.dotProduct_add_smul_one_pinv_mulVec_self_of_mem_range`,
  `Papers.arxiv_2109_03001.exists_div_le_dotProduct_add_smul_one_inv_of_not_mem_range`,
  `Papers.arxiv_2109_03001.dotProduct_sub_smul_one_inv_mulVec`,
  `Papers.arxiv_2109_03001.dotProduct_sub_smul_one_inv_mulVec_self`,
  `Papers.arxiv_2109_03001.mem_range_sub_smul_one_of_mem_range_sub_minEigenvalue`,
  `Papers.arxiv_2109_03001.dotProduct_sub_smul_one_pinv_mulVec_of_mem_range`,
  `Papers.arxiv_2109_03001.dotProduct_sub_smul_one_pinv_mulVec_self_of_mem_range`,
  `Papers.arxiv_2109_03001.exists_div_le_dotProduct_sub_smul_one_inv_of_not_mem_range`:
  eigenbasis expansions and boundary blow-up bounds for `(A ± lam • 1)⁻¹` and
  `(A ± lam • 1).pinv`.

## Source correspondence

- Section 4.1, Eq. (13) (`\label{prs:3}`, `main.tex` lines 411–415):
  `homogQuadMatrix_posSemidef_iff_isSymm_and_forall`, `homogQuadMatrix_posSemidef_iff`.
- Section 4.1, Eq. (12) (`\label{prs:hc}`, `main.tex` lines 394–416 and 430–434):
  `homogQuadMatrix_posSemidef_iff_schur`, `homogQuadMatrix_posSemidef_iff_of_posDef`,
  `quad_add_two_dotProduct_add_pinv_eq_zero_iff`, `posSemidef_add_smul_one_iff`,
  `posDef_add_smul_one_iff`, `mem_range_sub_minEigenvalue_smul_one_iff`,
  `dotProduct_add_smul_one_inv_mulVec`, `dotProduct_add_smul_one_pinv_mulVec_of_mem_range`,
  `exists_div_le_dotProduct_add_smul_one_inv_of_not_mem_range`.
- Section 4.2, Eq. (20) (`\label{cf:4}`, `main.tex` lines 458–485):
  `posSemidef_sub_smul_one_iff`, `posDef_sub_smul_one_iff`,
  `dotProduct_sub_smul_one_inv_mulVec`, `dotProduct_sub_smul_one_pinv_mulVec_of_mem_range`,
  `exists_div_le_dotProduct_sub_smul_one_inv_of_not_mem_range`.
-/

public section

open scoped Matrix MatrixOrder

namespace Papers.arxiv_2109_03001

/-! ### Homogenized Block LMI Characterization -/

section HomogQuadLMI

private lemma homogQuadMatrix_neg_eq {n : Type*} (A : Matrix n n ℝ) (a : n → ℝ) (c : ℝ) :
    -Matrix.homogQuadMatrix A a c = Matrix.homogQuadMatrix (-A) (-a) (-c) := by
  ext (i | u) (j | v) <;> simp

private lemma isSymm_neg_iff {n : Type*} (A : Matrix n n ℝ) :
    (-A).IsSymm ↔ A.IsSymm := by
  rw [Matrix.IsSymm, Matrix.IsSymm, Matrix.transpose_neg, neg_inj]

/-- The homogenized `(n ⊕ Unit) × (n ⊕ Unit)` block matrix `Matrix.homogQuadMatrix A a c` is
positive semidefinite if and only if `A` is symmetric and the inhomogeneous quadratic function
`x ↦ x ⬝ᵥ A *ᵥ x + 2 * (a ⬝ᵥ x) + c` is nonnegative on `n → ℝ`. -/
theorem homogQuadMatrix_posSemidef_iff_isSymm_and_forall {n : Type*} [Fintype n]
    {A : Matrix n n ℝ} {a : n → ℝ} {c : ℝ} :
    (Matrix.homogQuadMatrix A a c).PosSemidef ↔
      A.IsSymm ∧ ∀ x : n → ℝ, 0 ≤ x ⬝ᵥ A *ᵥ x + 2 * (a ⬝ᵥ x) + c := by
  have hneg : (Matrix.homogQuadMatrix A a c).PosSemidef ↔
      Matrix.homogQuadMatrix (-A) (-a) (-c) ≤ 0 := by
    rw [← homogQuadMatrix_neg_eq, Matrix.le_iff, zero_sub, neg_neg]
  rw [hneg, Matrix.homogQuadMatrix_le_zero_iff, isSymm_neg_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun x ↦ ?_
  rw [Matrix.inhomogQuad_neg, neg_nonpos, Matrix.inhomogQuad_apply]

/-- For a symmetric matrix `A : Matrix n n ℝ`, `0 ≤ x ⬝ᵥ A *ᵥ x + 2 * (a ⬝ᵥ x) + c` holds for
every `x : n → ℝ` if and only if `Matrix.homogQuadMatrix A a c` is positive semidefinite. -/
theorem homogQuadMatrix_posSemidef_iff {n : Type*} [Fintype n] {A : Matrix n n ℝ}
    (hA : A.IsSymm) (a : n → ℝ) (c : ℝ) :
    (∀ x : n → ℝ, 0 ≤ x ⬝ᵥ A *ᵥ x + 2 * (a ⬝ᵥ x) + c) ↔
      (Matrix.homogQuadMatrix A a c).PosSemidef := by
  rw [homogQuadMatrix_posSemidef_iff_isSymm_and_forall, and_iff_right hA]

end HomogQuadLMI

/-! ### Moore–Penrose Pseudoinverse and Quadratic Minimization on PSD Matrices -/

section MoorePenroseQuad

private lemma dotProduct_mulVec_comm_of_isSymm {n : Type*} [Fintype n]
    {P : Matrix n n ℝ} (hP : P.IsSymm) (x y : n → ℝ) :
    x ⬝ᵥ P *ᵥ y = y ⬝ᵥ P *ᵥ x := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hP.eq, dotProduct_comm]

private lemma dotProduct_self_nonneg {n : Type*} [Fintype n] (x : n → ℝ) :
    0 ≤ x ⬝ᵥ x := by
  simpa only [dotProduct] using Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (x i)

private lemma dotProduct_self_pos_of_ne_zero {n : Type*} [Fintype n] {x : n → ℝ} (hx : x ≠ 0) :
    0 < x ⬝ᵥ x := by
  simpa only [star_trivial] using (Matrix.dotProduct_self_star_pos_iff (v := x)).mpr hx

/-- If `P : Matrix n n ℝ` is symmetric, then its Moore–Penrose pseudoinverse `P.pinv` is
symmetric. -/
theorem isSymm_pinv {n : Type*} [Fintype n] {P : Matrix n n ℝ} (hP : P.IsSymm) :
    P.pinv.IsSymm := by
  rw [Matrix.IsSymm, ← Matrix.conjTranspose_eq_transpose_of_trivial, ← Matrix.pinv_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial, hP.eq]

/-- If `P : Matrix n n ℝ` is positive semidefinite, then its Moore–Penrose pseudoinverse `P.pinv`
is positive semidefinite. -/
theorem posSemidef_pinv {n : Type*} [Fintype n] {P : Matrix n n ℝ}
    (hP : P.PosSemidef) : P.pinv.PosSemidef := by
  have hH : P.pinvᴴ = P.pinv :=
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_pinv hP.isHermitian.isSymm)).eq
  have hfac : P.pinv = P.pinvᴴ * P * P.pinv := by
    rw [hH, Matrix.pinv_mul_self_mul_pinv]
  rw [hfac]
  exact hP.conjTranspose_mul_mul_same P.pinv

/-- A vector `u : m → ℝ` belongs to the column range `Set.range P.mulVec` of `P : Matrix m n ℝ`
if and only if it is fixed by the orthogonal range projector `P * P.pinv`. -/
theorem mem_range_mulVec_iff_mul_pinv_mulVec {m n : Type*} [Fintype m] [Fintype n]
    (P : Matrix m n ℝ) (u : m → ℝ) :
    u ∈ Set.range P.mulVec ↔ (P * P.pinv) *ᵥ u = u := by
  rw [Set.mem_range, (Matrix.isMoorePenroseInverse_pinv P).isInnerInverse.exists_mulVec_eq_iff,
    Matrix.mulVec_mulVec]

/-- If `u ∈ Set.range P.mulVec`, then `x = P.pinv *ᵥ u` solves `P *ᵥ x = u`. -/
theorem mul_pinv_mulVec_eq_self_of_mem_range {m n : Type*} [Fintype m] [Fintype n]
    {P : Matrix m n ℝ} {u : m → ℝ} (hu : u ∈ Set.range P.mulVec) :
    P *ᵥ (P.pinv *ᵥ u) = u := by
  rw [Matrix.mulVec_mulVec]
  exact (mem_range_mulVec_iff_mul_pinv_mulVec P u).mp hu

/-- Every vector `v` in the nullspace of `P : Matrix m n ℝ` is orthogonal to `P.pinv *ᵥ u` for
all `u : m → ℝ`. -/
theorem dotProduct_pinv_mulVec_eq_zero_of_mulVec_eq_zero {m n : Type*} [Fintype m] [Fintype n]
    {P : Matrix m n ℝ} {v : n → ℝ} (hv : P *ᵥ v = 0) (u : m → ℝ) :
    v ⬝ᵥ (P.pinv *ᵥ u) = 0 := by
  have hProjSymm : (P.pinv * P).IsSymm := (Matrix.isHermitian_pinv_mul P).isSymm
  calc v ⬝ᵥ (P.pinv *ᵥ u)
      = v ⬝ᵥ ((P.pinv * P * P.pinv) *ᵥ u) := by rw [Matrix.pinv_mul_self_mul_pinv]
    _ = v ⬝ᵥ (P.pinv * P) *ᵥ (P.pinv *ᵥ u) := by rw [← Matrix.mulVec_mulVec]
    _ = (P.pinv *ᵥ u) ⬝ᵥ (P.pinv * P) *ᵥ v := dotProduct_mulVec_comm_of_isSymm hProjSymm v _
    _ = (P.pinv *ᵥ u) ⬝ᵥ (P.pinv *ᵥ (P *ᵥ v)) := by rw [← Matrix.mulVec_mulVec]
    _ = 0 := by rw [hv, Matrix.mulVec_zero, dotProduct_zero]

/-- For any rectangular real matrix `B : Matrix m n ℝ`, the column range of the Gram matrix
`Bᵀ * B` coincides with the column range of `Bᵀ`. -/
theorem range_transpose_mul_self_mulVec {m n : Type*} [Fintype m] [Fintype n]
    (B : Matrix m n ℝ) :
    Set.range (Bᵀ * B).mulVec = Set.range Bᵀ.mulVec := by
  ext u
  refine ⟨?_, ?_⟩
  · rintro ⟨x, rfl⟩
    exact ⟨B *ᵥ x, Matrix.mulVec_mulVec x Bᵀ B⟩
  · rintro ⟨y, rfl⟩
    refine ⟨B.pinv *ᵥ y, ?_⟩
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.conjTranspose_mul_self_mulVec_pinv B y

/-- For a positive semidefinite matrix `P : Matrix n n ℝ` and any vector `u : n → ℝ`, the
Moore–Penrose quadratic form `u ⬝ᵥ P.pinv *ᵥ u` is nonnegative. -/
theorem dotProduct_pinv_mulVec_nonneg {n : Type*} [Fintype n] {P : Matrix n n ℝ}
    (hP : P.PosSemidef) (u : n → ℝ) :
    0 ≤ u ⬝ᵥ P.pinv *ᵥ u := by
  simpa only [star_trivial] using (posSemidef_pinv hP).dotProduct_mulVec_nonneg u

/-- For a positive semidefinite matrix `P : Matrix n n ℝ`, its quadratic form vanishes at `x`
if and only if `P *ᵥ x = 0`. -/
theorem posSemidef_dotProduct_mulVec_eq_zero_iff {n : Type*} [Fintype n]
    {P : Matrix n n ℝ} (hP : P.PosSemidef) (x : n → ℝ) :
    x ⬝ᵥ P *ᵥ x = 0 ↔ P *ᵥ x = 0 := by
  refine ⟨fun hx0 ↦ ?_, fun hx ↦ by rw [hx, dotProduct_zero]⟩
  by_contra hz
  set z : n → ℝ := P *ᵥ x
  have ha : 0 < z ⬝ᵥ z := dotProduct_self_pos_of_ne_zero hz
  have hb : 0 ≤ z ⬝ᵥ P *ᵥ z := by
    simpa only [star_trivial] using hP.dotProduct_mulVec_nonneg z
  have hsymm : P.IsSymm := hP.isHermitian.isSymm
  let t : ℝ := -(z ⬝ᵥ z) / (z ⬝ᵥ P *ᵥ z + 1)
  have hval : 0 ≤ (x + t • z) ⬝ᵥ P *ᵥ (x + t • z) := by
    simpa only [star_trivial] using hP.dotProduct_mulVec_nonneg (x + t • z)
  have hexp : (x + t • z) ⬝ᵥ P *ᵥ (x + t • z) =
      x ⬝ᵥ P *ᵥ x + 2 * t * (z ⬝ᵥ z) + t ^ 2 * (z ⬝ᵥ P *ᵥ z) := by
    have hxz : x ⬝ᵥ P *ᵥ z = z ⬝ᵥ z := dotProduct_mulVec_comm_of_isSymm hsymm x z
    have hzx : z ⬝ᵥ P *ᵥ x = z ⬝ᵥ z := rfl
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct,
      dotProduct_smul, smul_dotProduct, smul_eq_mul, hxz, hzx]
    ring
  rw [hexp, hx0, zero_add] at hval
  have hden : 0 < z ⬝ᵥ P *ᵥ z + 1 := by linarith
  have hscaled : 0 ≤ (z ⬝ᵥ P *ᵥ z + 1) ^ 2 * (2 * t * (z ⬝ᵥ z) + t ^ 2 * (z ⬝ᵥ P *ᵥ z)) :=
    mul_nonneg (sq_nonneg _) hval
  have hcalc : (z ⬝ᵥ P *ᵥ z + 1) ^ 2 * (2 * t * (z ⬝ᵥ z) + t ^ 2 * (z ⬝ᵥ P *ᵥ z)) =
      -(z ⬝ᵥ z) ^ 2 * (z ⬝ᵥ P *ᵥ z + 2) := by
    dsimp [t]
    field_simp [hden.ne']
    ring
  rw [hcalc] at hscaled
  nlinarith [sq_pos_of_pos ha]

/-- **Completing the square via `Matrix.pinv`**: for a symmetric matrix `P : Matrix n n ℝ` and
`u ∈ Set.range P.mulVec`, `x ⬝ᵥ P *ᵥ x + 2 * (u ⬝ᵥ x)` equals
`(x + P.pinv *ᵥ u) ⬝ᵥ P *ᵥ (x + P.pinv *ᵥ u) - u ⬝ᵥ P.pinv *ᵥ u`. -/
theorem quad_add_two_dotProduct_eq_sq_sub_pinv {n : Type*} [Fintype n]
    {P : Matrix n n ℝ} (hP : P.IsSymm) {u : n → ℝ} (hu : u ∈ Set.range P.mulVec) (x : n → ℝ) :
    x ⬝ᵥ P *ᵥ x + 2 * (u ⬝ᵥ x) =
      (x + P.pinv *ᵥ u) ⬝ᵥ P *ᵥ (x + P.pinv *ᵥ u) - u ⬝ᵥ P.pinv *ᵥ u := by
  have hPu : P *ᵥ (P.pinv *ᵥ u) = u := mul_pinv_mulVec_eq_self_of_mem_range hu
  have hcomm : (P.pinv *ᵥ u) ⬝ᵥ P *ᵥ x = u ⬝ᵥ x := by
    rw [dotProduct_mulVec_comm_of_isSymm hP, hPu, dotProduct_comm]
  simp only [Matrix.mulVec_add, dotProduct_add, add_dotProduct]
  rw [hPu, hcomm, dotProduct_comm x u, dotProduct_comm (P.pinv *ᵥ u) u]
  ring

/-- Global quadratic lower bound over a positive semidefinite matrix `P`: whenever
`u ∈ Set.range P.mulVec`, `-u ⬝ᵥ P.pinv *ᵥ u ≤ x ⬝ᵥ P *ᵥ x + 2 * (u ⬝ᵥ x)` for every `x`. -/
theorem neg_dotProduct_pinv_le_quad_add_two_dotProduct {n : Type*} [Fintype n]
    {P : Matrix n n ℝ} (hP : P.PosSemidef) {u : n → ℝ} (hu : u ∈ Set.range P.mulVec)
    (x : n → ℝ) :
    -(u ⬝ᵥ P.pinv *ᵥ u) ≤ x ⬝ᵥ P *ᵥ x + 2 * (u ⬝ᵥ x) := by
  rw [quad_add_two_dotProduct_eq_sq_sub_pinv hP.isHermitian.isSymm hu x]
  have hnn : 0 ≤ (x + P.pinv *ᵥ u) ⬝ᵥ P *ᵥ (x + P.pinv *ᵥ u) := by
    simpa only [star_trivial] using hP.dotProduct_mulVec_nonneg (x + P.pinv *ᵥ u)
  linarith

/-- Attainment characterization for positive-semidefinite quadratic minimization: when
`P.PosSemidef` and `u ∈ Set.range P.mulVec`, a vector `x : n → ℝ` achieves the minimum
`x ⬝ᵥ P *ᵥ x + 2 * (u ⬝ᵥ x) = -u ⬝ᵥ P.pinv *ᵥ u` if and only if `P *ᵥ x + u = 0`. -/
theorem quad_add_two_dotProduct_add_pinv_eq_zero_iff {n : Type*} [Fintype n]
    {P : Matrix n n ℝ} (hP : P.PosSemidef) {u : n → ℝ} (hu : u ∈ Set.range P.mulVec)
    (x : n → ℝ) :
    x ⬝ᵥ P *ᵥ x + 2 * (u ⬝ᵥ x) + u ⬝ᵥ P.pinv *ᵥ u = 0 ↔ P *ᵥ x + u = 0 := by
  rw [quad_add_two_dotProduct_eq_sq_sub_pinv hP.isHermitian.isSymm hu x, sub_add_cancel,
    posSemidef_dotProduct_mulVec_eq_zero_iff hP, Matrix.mulVec_add,
    mul_pinv_mulVec_eq_self_of_mem_range hu]

end MoorePenroseQuad

/-! ### Albert's Generalized Schur Complement -/

section AlbertSchur

private lemma nonneg_of_forall_quad_nonneg {p q k : ℝ}
    (h : ∀ r : ℝ, 0 ≤ p * r ^ 2 + q * r + k) : 0 ≤ p := by
  by_contra! hp
  let r : ℝ := max 1 ((|q| + |k| + 1) / (-p))
  have hr1 : 1 ≤ r := le_max_left _ _
  have hr0 : 0 ≤ r := by linarith
  have hpr : |q| + |k| + 1 ≤ (-p) * r := by
    have hdiv : (|q| + |k| + 1) / (-p) ≤ r := le_max_right _ _
    linarith [(div_le_iff₀ (neg_pos.mpr hp)).mp hdiv]
  have hq : q ≤ |q| := le_abs_self q
  have hk : k ≤ |k| := le_abs_self k
  have hval := h r
  have h1 : p * r + q ≤ -(|k| + 1) := by linarith
  have h2 : r * (p * r + q) ≤ r * (-(|k| + 1)) := mul_le_mul_of_nonneg_left h1 hr0
  nlinarith [abs_nonneg k]

/-- **Albert's generalized Schur complement**: for any square real matrix `P : Matrix n n ℝ`,
vector `u : n → ℝ`, and scalar `c : ℝ`, the homogenized block matrix
`Matrix.homogQuadMatrix P u c` is positive semidefinite if and only if `P` is positive
semidefinite, `u ∈ Set.range P.mulVec`, and `u ⬝ᵥ P.pinv *ᵥ u ≤ c`. -/
theorem homogQuadMatrix_posSemidef_iff_schur {n : Type*} [Fintype n]
    (P : Matrix n n ℝ) (u : n → ℝ) (c : ℝ) :
    (Matrix.homogQuadMatrix P u c).PosSemidef ↔
      P.PosSemidef ∧ u ∈ Set.range P.mulVec ∧ u ⬝ᵥ P.pinv *ᵥ u ≤ c := by
  rw [homogQuadMatrix_posSemidef_iff_isSymm_and_forall]
  refine ⟨fun ⟨hSymm, hAll⟩ ↦ ?_, fun ⟨hP, hu, hc⟩ ↦ ⟨hP.isHermitian.isSymm, fun x ↦ ?_⟩⟩
  · have hP : P.PosSemidef := by
      refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
        (Matrix.isHermitian_iff_isSymm.mpr hSymm) fun x ↦ ?_
      rw [star_trivial]
      refine nonneg_of_forall_quad_nonneg (q := 2 * (u ⬝ᵥ x)) (k := c) fun r ↦ ?_
      have hr := hAll (r • x)
      simp only [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul] at hr
      linarith
    have hProjSymm : (P * P.pinv).IsSymm := (Matrix.isHermitian_mul_pinv P).isSymm
    have hProjIdem : (P * P.pinv) * (P * P.pinv) = P * P.pinv := by
      rw [← Matrix.mul_assoc, Matrix.mul_pinv_mul_self]
    have hPMulProj : P * (P * P.pinv) = P := by
      calc P * (P * P.pinv)
          = Pᵀ * (P * P.pinv)ᵀ := by rw [hSymm.eq, hProjSymm.eq]
        _ = ((P * P.pinv) * P)ᵀ := (Matrix.transpose_mul _ _).symm
        _ = P := by rw [Matrix.mul_pinv_mul_self, hSymm.eq]
    have hu : u ∈ Set.range P.mulVec := by
      rw [mem_range_mulVec_iff_mul_pinv_mulVec]
      set q : n → ℝ := (P * P.pinv) *ᵥ u
      set w : n → ℝ := u - q
      suffices hw0 : w = 0 by exact (sub_eq_zero.mp hw0).symm
      by_contra hw
      have hPw : P *ᵥ w = 0 := by
        dsimp [w, q]
        rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, hPMulProj, sub_self]
      have hqw : q ⬝ᵥ w = 0 := by
        have hqq : ((P * P.pinv) *ᵥ u) ⬝ᵥ ((P * P.pinv) *ᵥ u) = ((P * P.pinv) *ᵥ u) ⬝ᵥ u := by
          calc ((P * P.pinv) *ᵥ u) ⬝ᵥ ((P * P.pinv) *ᵥ u)
              = u ⬝ᵥ (P * P.pinv) *ᵥ ((P * P.pinv) *ᵥ u) :=
                (dotProduct_mulVec_comm_of_isSymm hProjSymm u _).symm
            _ = u ⬝ᵥ ((P * P.pinv) *ᵥ u) := by rw [Matrix.mulVec_mulVec, hProjIdem]
            _ = ((P * P.pinv) *ᵥ u) ⬝ᵥ u := dotProduct_comm _ _
        dsimp [w, q]
        rw [dotProduct_sub, hqq, sub_self]
      have huw : u ⬝ᵥ w = w ⬝ᵥ w := by
        have hu_eq : u = q + w := by dsimp [w]; abel
        conv_lhs => rw [hu_eq]
        rw [add_dotProduct, hqw, zero_add]
      have hww_pos : 0 < w ⬝ᵥ w := dotProduct_self_pos_of_ne_zero hw
      let t : ℝ := -(|c| + 1) / (2 * (w ⬝ᵥ w))
      have ht_ineq := hAll (t • w)
      rw [Matrix.mulVec_smul, hPw, smul_zero, dotProduct_zero, zero_add, dotProduct_smul,
        smul_eq_mul, huw] at ht_ineq
      have hcalc : 2 * (t * (w ⬝ᵥ w)) = -(|c| + 1) := by
        dsimp [t]
        field_simp [hww_pos.ne']
      linarith [le_abs_self c]
    have hc : u ⬝ᵥ P.pinv *ᵥ u ≤ c := by
      have hmin := hAll (-(P.pinv *ᵥ u))
      have hsq := quad_add_two_dotProduct_eq_sq_sub_pinv hSymm hu (-(P.pinv *ᵥ u))
      rw [neg_add_cancel, zero_dotProduct, zero_sub] at hsq
      linarith
    exact ⟨hP, hu, hc⟩
  · have hlo := neg_dotProduct_pinv_le_quad_add_two_dotProduct hP hu x
    linarith

/-- Positive-definite specialization of Albert's Schur complement: when `P.PosDef`,
`Matrix.homogQuadMatrix P u c` is positive semidefinite if and only if `u ⬝ᵥ P⁻¹ *ᵥ u ≤ c`. -/
theorem homogQuadMatrix_posSemidef_iff_of_posDef {n : Type*} [Fintype n] [DecidableEq n]
    {P : Matrix n n ℝ} (hP : P.PosDef) (u : n → ℝ) (c : ℝ) :
    (Matrix.homogQuadMatrix P u c).PosSemidef ↔ u ⬝ᵥ P⁻¹ *ᵥ u ≤ c := by
  have hdet : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP.isUnit
  have hu : u ∈ Set.range P.mulVec :=
    ⟨P⁻¹ *ᵥ u, by rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv P hdet, Matrix.one_mulVec]⟩
  rw [homogQuadMatrix_posSemidef_iff_schur, Matrix.IsUnit.pinv_eq_inv hP.isUnit,
    and_iff_right hP.posSemidef, and_iff_right hu]

end AlbertSchur

/-! ### Spectral Shift, Loewner Thresholds, and Eigenbasis Resolvent Calculus -/

section SpectralShift

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Every spectral eigenvalue of a real symmetric matrix `A` is bounded below by
`hA.minEigenvalue`. -/
theorem minEigenvalue_le_eigenvalues {A : Matrix n n ℝ} (hA : A.IsSymm) (i : n) :
    hA.minEigenvalue ≤ (Matrix.isHermitian_iff_isSymm.mpr hA).eigenvalues i := by
  let hH := Matrix.isHermitian_iff_isSymm.mpr hA
  let v : n → ℝ := ⇑(hH.eigenvectorBasis i)
  have hv1 : v ⬝ᵥ v = 1 := by
    calc v ⬝ᵥ v
        = ∑ j, (hH.eigenvectorBasis i j) ^ 2 := by simp [v, dotProduct, sq]
      _ = ‖hH.eigenvectorBasis i‖ ^ 2 := (EuclideanSpace.real_norm_sq_eq _).symm
      _ = 1 := by rw [hH.eigenvectorBasis.orthonormal.1 i, one_pow]
  have h := hA.minEigenvalue_mul_dotProduct_le v
  rw [hH.mulVec_eigenvectorBasis i, dotProduct_smul, smul_eq_mul, hv1, mul_one, mul_one] at h
  exact h

section Nonempty

variable [Nonempty n]

/-- Shifting a real symmetric matrix `A` by `lam • 1` on a nonempty finite index type shifts its
smallest eigenvalue by `lam`. -/
theorem minEigenvalue_add_smul_one {A : Matrix n n ℝ} (hA : A.IsSymm) (lam : ℝ) :
    (hA.add (Matrix.isSymm_one.smul lam)).minEigenvalue = hA.minEigenvalue + lam := by
  refine le_antisymm ?_ ?_
  · obtain ⟨v, hv1, heig⟩ := hA.exists_unit_eigenvector_minEigenvalue
    have h := (hA.add (Matrix.isSymm_one.smul lam)).minEigenvalue_mul_dotProduct_le v
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, heig, dotProduct_add,
      dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, hv1, mul_one, mul_one,
      mul_one] at h
    exact h
  · refine (hA.add (Matrix.isSymm_one.smul lam)).le_minEigenvalue_of_forall_dotProduct_le fun c ↦ ?_
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add, dotProduct_smul,
      smul_eq_mul, add_mul]
    linarith [hA.minEigenvalue_mul_dotProduct_le c]

/-- Subtracting `lam • 1` from a real symmetric matrix `A` on a nonempty finite index type shifts
its smallest eigenvalue by `-lam`. -/
theorem minEigenvalue_sub_smul_one {A : Matrix n n ℝ} (hA : A.IsSymm) (lam : ℝ) :
    (hA.sub (Matrix.isSymm_one.smul lam)).minEigenvalue = hA.minEigenvalue - lam := by
  have hEq : A - lam • 1 = A + (-lam) • 1 := by rw [sub_eq_add_neg, neg_smul]
  have hcongr : (hA.sub (Matrix.isSymm_one.smul lam)).minEigenvalue =
      (hA.add (Matrix.isSymm_one.smul (-lam))).minEigenvalue := by
    congr 1
  rw [hcongr, minEigenvalue_add_smul_one, sub_eq_add_neg]

/-- On a nonempty finite index type, `A + lam • 1` is positive semidefinite if and only if
`-hA.minEigenvalue ≤ lam`. -/
theorem posSemidef_add_smul_one_iff {A : Matrix n n ℝ} (hA : A.IsSymm) (lam : ℝ) :
    (A + lam • 1).PosSemidef ↔ -hA.minEigenvalue ≤ lam := by
  refine ⟨fun hPSD ↦ ?_, fun hlam ↦ ?_⟩
  · obtain ⟨v, hv1, heig⟩ := hA.exists_unit_eigenvector_minEigenvalue
    have h := hPSD.dotProduct_mulVec_nonneg v
    rw [star_trivial, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, heig,
      dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, hv1,
      mul_one, mul_one] at h
    linarith
  · refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (Matrix.isHermitian_iff_isSymm.mpr (hA.add (Matrix.isSymm_one.smul lam))) fun c ↦ ?_
    rw [star_trivial, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add,
      dotProduct_smul, smul_eq_mul]
    have hlo := hA.minEigenvalue_mul_dotProduct_le c
    have hcc := dotProduct_self_nonneg c
    have hsum : 0 ≤ (hA.minEigenvalue + lam) * (c ⬝ᵥ c) := mul_nonneg (by linarith) hcc
    linarith

/-- On a nonempty finite index type, `A + lam • 1` is positive definite if and only if
`-hA.minEigenvalue < lam`. -/
theorem posDef_add_smul_one_iff {A : Matrix n n ℝ} (hA : A.IsSymm) (lam : ℝ) :
    (A + lam • 1).PosDef ↔ -hA.minEigenvalue < lam := by
  refine ⟨fun hPD ↦ ?_, fun hlam ↦ ?_⟩
  · obtain ⟨v, hv1, heig⟩ := hA.exists_unit_eigenvector_minEigenvalue
    have hv_ne : v ≠ 0 := fun h0 ↦ by simp [h0] at hv1
    have h := hPD.dotProduct_mulVec_pos hv_ne
    rw [star_trivial, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, heig,
      dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, hv1,
      mul_one, mul_one] at h
    linarith
  · rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨Matrix.isHermitian_iff_isSymm.mpr (hA.add (Matrix.isSymm_one.smul lam)),
      fun c hc ↦ ?_⟩
    rw [star_trivial, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add,
      dotProduct_smul, smul_eq_mul]
    have hlo := hA.minEigenvalue_mul_dotProduct_le c
    have hcc := dotProduct_self_pos_of_ne_zero hc
    have hprod : 0 < (hA.minEigenvalue + lam) * (c ⬝ᵥ c) := mul_pos (by linarith) hcc
    linarith

/-- On a nonempty finite index type, `A - lam • 1` is positive semidefinite if and only if
`lam ≤ hA.minEigenvalue`. -/
theorem posSemidef_sub_smul_one_iff {A : Matrix n n ℝ} (hA : A.IsSymm) (lam : ℝ) :
    (A - lam • 1).PosSemidef ↔ lam ≤ hA.minEigenvalue := by
  have hEq : A - lam • 1 = A + (-lam) • 1 := by rw [sub_eq_add_neg, neg_smul]
  rw [hEq, posSemidef_add_smul_one_iff hA (-lam)]
  constructor <;> intro h <;> linarith

/-- On a nonempty finite index type, `A - lam • 1` is positive definite if and only if
`lam < hA.minEigenvalue`. -/
theorem posDef_sub_smul_one_iff {A : Matrix n n ℝ} (hA : A.IsSymm) (lam : ℝ) :
    (A - lam • 1).PosDef ↔ lam < hA.minEigenvalue := by
  have hEq : A - lam • 1 = A + (-lam) • 1 := by rw [sub_eq_add_neg, neg_smul]
  rw [hEq, posDef_add_smul_one_iff hA (-lam)]
  constructor <;> intro h <;> linarith

end Nonempty

/-! ### Orthogonal-Eigenvector Diagonalization of `(A ± lam • 1).pinv` -/

private lemma orthogonal_diagonal_isMoorePenroseInverse {U : Matrix n n ℝ}
    (hUtU : Uᵀ * U = 1) (d : n → ℝ) :
    Matrix.IsMoorePenroseInverse (U * Matrix.diagonal d * Uᵀ)
      (U * Matrix.diagonal (fun i ↦ (d i)⁻¹) * Uᵀ) := by
  let p : n → ℝ := fun i ↦ if d i = 0 then 0 else 1
  have hp1 : (fun i ↦ d i * (d i)⁻¹) = p := by
    ext i; by_cases hi : d i = 0 <;> simp [p, hi]
  have hp2 : (fun i ↦ (d i)⁻¹ * d i) = p := by
    ext i; by_cases hi : d i = 0 <;> simp [p, hi]
  have hpd : (fun i ↦ p i * d i) = d := by
    ext i; by_cases hi : d i = 0 <;> simp [p, hi]
  have hpdi : (fun i ↦ p i * (d i)⁻¹) = fun i ↦ (d i)⁻¹ := by
    ext i; by_cases hi : d i = 0 <;> simp [p, hi]
  have hMG : (U * Matrix.diagonal d * Uᵀ) * (U * Matrix.diagonal (fun i ↦ (d i)⁻¹) * Uᵀ) =
      U * Matrix.diagonal p * Uᵀ := by
    calc (U * Matrix.diagonal d * Uᵀ) * (U * Matrix.diagonal (fun i ↦ (d i)⁻¹) * Uᵀ)
        = U * (Matrix.diagonal d * (Uᵀ * U) * Matrix.diagonal (fun i ↦ (d i)⁻¹)) * Uᵀ := by
          simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal d * Matrix.diagonal (fun i ↦ (d i)⁻¹)) * Uᵀ := by
          rw [hUtU, Matrix.mul_one]
      _ = U * Matrix.diagonal p * Uᵀ := by
          rw [Matrix.diagonal_mul_diagonal, hp1]
  have hGM : (U * Matrix.diagonal (fun i ↦ (d i)⁻¹) * Uᵀ) * (U * Matrix.diagonal d * Uᵀ) =
      U * Matrix.diagonal p * Uᵀ := by
    calc (U * Matrix.diagonal (fun i ↦ (d i)⁻¹) * Uᵀ) * (U * Matrix.diagonal d * Uᵀ)
        = U * (Matrix.diagonal (fun i ↦ (d i)⁻¹) * (Uᵀ * U) * Matrix.diagonal d) * Uᵀ := by
          simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal (fun i ↦ (d i)⁻¹) * Matrix.diagonal d) * Uᵀ := by
          rw [hUtU, Matrix.mul_one]
      _ = U * Matrix.diagonal p * Uᵀ := by
          rw [Matrix.diagonal_mul_diagonal, hp2]
  have hPH : (U * Matrix.diagonal p * Uᵀ).IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm, Matrix.transpose_mul,
      Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
      Matrix.mul_assoc]
  refine ⟨?_, ?_, hMG ▸ hPH, hGM ▸ hPH⟩
  · calc (U * Matrix.diagonal d * Uᵀ) * (U * Matrix.diagonal (fun i ↦ (d i)⁻¹) * Uᵀ) *
          (U * Matrix.diagonal d * Uᵀ)
        = (U * Matrix.diagonal p * Uᵀ) * (U * Matrix.diagonal d * Uᵀ) := by rw [hMG]
      _ = U * (Matrix.diagonal p * (Uᵀ * U) * Matrix.diagonal d) * Uᵀ := by
          simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal d * Uᵀ := by
          rw [hUtU, Matrix.mul_one, Matrix.diagonal_mul_diagonal, hpd]
  · calc (U * Matrix.diagonal (fun i ↦ (d i)⁻¹) * Uᵀ) * (U * Matrix.diagonal d * Uᵀ) *
          (U * Matrix.diagonal (fun i ↦ (d i)⁻¹) * Uᵀ)
        = (U * Matrix.diagonal p * Uᵀ) * (U * Matrix.diagonal (fun i ↦ (d i)⁻¹) * Uᵀ) := by
          rw [hGM]
      _ = U * (Matrix.diagonal p * (Uᵀ * U) * Matrix.diagonal (fun i ↦ (d i)⁻¹)) * Uᵀ := by
          simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun i ↦ (d i)⁻¹) * Uᵀ := by
          rw [hUtU, Matrix.mul_one, Matrix.diagonal_mul_diagonal, hpdi]

private lemma orthogonal_diagonal_pinv {U : Matrix n n ℝ} (hUtU : Uᵀ * U = 1) (d : n → ℝ) :
    (U * Matrix.diagonal d * Uᵀ).pinv = U * Matrix.diagonal (fun i ↦ (d i)⁻¹) * Uᵀ :=
  Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr (orthogonal_diagonal_isMoorePenroseInverse hUtU d)

private lemma eigenvectorUnitary_transpose_mul_self {A : Matrix n n ℝ} (hA : A.IsSymm) :
    let hH := Matrix.isHermitian_iff_isSymm.mpr hA
    ((hH.eigenvectorUnitary : Matrix n n ℝ))ᵀ * (hH.eigenvectorUnitary : Matrix n n ℝ) = 1 := by
  intro hH
  have h := Unitary.coe_star_mul_self hH.eigenvectorUnitary
  rwa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at h

private lemma eigenvectorUnitary_mul_transpose_self {A : Matrix n n ℝ} (hA : A.IsSymm) :
    let hH := Matrix.isHermitian_iff_isSymm.mpr hA
    (hH.eigenvectorUnitary : Matrix n n ℝ) * ((hH.eigenvectorUnitary : Matrix n n ℝ))ᵀ = 1 := by
  intro hH
  have h := Unitary.coe_mul_star_self hH.eigenvectorUnitary
  rwa [Unitary.coe_star, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial] at h

private lemma eigenvectorUnitary_transpose_mulVec {A : Matrix n n ℝ} (hA : A.IsSymm) (u : n → ℝ) :
    let hH := Matrix.isHermitian_iff_isSymm.mpr hA
    ((hH.eigenvectorUnitary : Matrix n n ℝ))ᵀ *ᵥ u =
      fun i ↦ hH.eigenvectorBasis.repr (WithLp.toLp 2 u) i := by
  intro hH
  ext i
  rw [hH.eigenvectorBasis.repr_apply_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    dotProduct_comm, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.transpose_apply, hH.eigenvectorUnitary_apply]

private lemma add_smul_one_eq_eigenvectorUnitary_diagonal {A : Matrix n n ℝ} (hA : A.IsSymm)
    (lam : ℝ) :
    let hH := Matrix.isHermitian_iff_isSymm.mpr hA
    let U : Matrix n n ℝ := hH.eigenvectorUnitary
    A + lam • 1 = U * Matrix.diagonal (fun i ↦ hH.eigenvalues i + lam) * Uᵀ := by
  intro hH U
  have hspec := hH.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hspec
  have hcoe : (RCLike.ofReal ∘ hH.eigenvalues : n → ℝ) = hH.eigenvalues := by
    ext i; simp
  have hstar : star (hH.eigenvectorUnitary : Matrix n n ℝ) = Uᵀ := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  rw [hcoe, hstar] at hspec
  have hUUt : U * Uᵀ = 1 := eigenvectorUnitary_mul_transpose_self hA
  have hdiag_lam : Matrix.diagonal (fun _ : n ↦ lam) = lam • (1 : Matrix n n ℝ) := by
    ext i j; by_cases hij : i = j <;> simp [Matrix.diagonal, hij]
  have hone : lam • (1 : Matrix n n ℝ) = U * Matrix.diagonal (fun _ : n ↦ lam) * Uᵀ := by
    rw [hdiag_lam, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUUt]
  calc A + lam • 1
      = U * Matrix.diagonal hH.eigenvalues * Uᵀ + U * Matrix.diagonal (fun _ : n ↦ lam) * Uᵀ := by
        conv_lhs => rw [hspec, hone]
    _ = U * (Matrix.diagonal hH.eigenvalues + Matrix.diagonal (fun _ : n ↦ lam)) * Uᵀ := by
        rw [← Matrix.add_mul, ← Matrix.mul_add]
    _ = U * Matrix.diagonal (fun i ↦ hH.eigenvalues i + lam) * Uᵀ := by
        rw [Matrix.diagonal_add]

private lemma add_smul_one_pinv_eq_eigenvectorUnitary_diagonal {A : Matrix n n ℝ} (hA : A.IsSymm)
    (lam : ℝ) :
    let hH := Matrix.isHermitian_iff_isSymm.mpr hA
    let U : Matrix n n ℝ := hH.eigenvectorUnitary
    (A + lam • 1).pinv = U * Matrix.diagonal (fun i ↦ (hH.eigenvalues i + lam)⁻¹) * Uᵀ := by
  intro hH U
  rw [add_smul_one_eq_eigenvectorUnitary_diagonal hA lam]
  exact orthogonal_diagonal_pinv (eigenvectorUnitary_transpose_mul_self hA) _

/-- Eigenbasis characterization of the column range of `A + lam • 1`: a vector `u : n → ℝ` lies in
`Set.range (A + lam • 1).mulVec` if and only if its coordinate along every eigenvector of `A` with
`hH.eigenvalues i + lam = 0` vanishes. -/
theorem mem_range_add_smul_one_mulVec_iff {A : Matrix n n ℝ} (hA : A.IsSymm) (lam : ℝ)
    (u : n → ℝ) :
    u ∈ Set.range (A + lam • 1).mulVec ↔
      ∀ i, (Matrix.isHermitian_iff_isSymm.mpr hA).eigenvalues i + lam = 0 →
        (Matrix.isHermitian_iff_isSymm.mpr hA).eigenvectorBasis.repr (WithLp.toLp 2 u) i = 0 := by
  let hH := Matrix.isHermitian_iff_isSymm.mpr hA
  let U : Matrix n n ℝ := hH.eigenvectorUnitary
  have hUtU : Uᵀ * U = 1 := eigenvectorUnitary_transpose_mul_self hA
  have hUUt : U * Uᵀ = 1 := eigenvectorUnitary_mul_transpose_self hA
  let d : n → ℝ := fun i ↦ hH.eigenvalues i + lam
  let p : n → ℝ := fun i ↦ d i * (d i)⁻¹
  have hproj : (A + lam • 1) * (A + lam • 1).pinv = U * Matrix.diagonal p * Uᵀ := by
    rw [add_smul_one_eq_eigenvectorUnitary_diagonal hA lam, orthogonal_diagonal_pinv hUtU d]
    calc (U * Matrix.diagonal d * Uᵀ) * (U * Matrix.diagonal (fun i ↦ (d i)⁻¹) * Uᵀ)
        = U * (Matrix.diagonal d * (Uᵀ * U) * Matrix.diagonal (fun i ↦ (d i)⁻¹)) * Uᵀ := by
          simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal p * Uᵀ := by
          rw [hUtU, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
  rw [mem_range_mulVec_iff_mul_pinv_mulVec, hproj]
  have hbij : (U * Matrix.diagonal p * Uᵀ) *ᵥ u = u ↔
      Matrix.diagonal p *ᵥ (Uᵀ *ᵥ u) = Uᵀ *ᵥ u := by
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have h1 := congrArg (Uᵀ *ᵥ ·) h
      rwa [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hUtU, Matrix.one_mul,
        ← Matrix.mulVec_mulVec] at h1
    · calc (U * Matrix.diagonal p * Uᵀ) *ᵥ u
          = U *ᵥ (Matrix.diagonal p *ᵥ (Uᵀ *ᵥ u)) := by
            rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
        _ = U *ᵥ (Uᵀ *ᵥ u) := by rw [h]
        _ = u := by rw [Matrix.mulVec_mulVec, hUUt, Matrix.one_mulVec]
  rw [hbij, eigenvectorUnitary_transpose_mulVec hA u, funext_iff]
  refine forall_congr' fun i ↦ ?_
  rw [Matrix.mulVec_diagonal]
  by_cases hi : d i = 0
  · simp [p, d, hi, eq_comm]
  · have h1 : d i * (d i)⁻¹ = 1 := mul_inv_cancel₀ hi
    simp only [p, h1, one_mul]
    exact ⟨fun _ h0 ↦ (hi h0).elim, fun _ ↦ trivial⟩

/-- Eigenbasis characterization of the column range of `A - lam • 1`: a vector `u : n → ℝ` lies in
`Set.range (A - lam • 1).mulVec` if and only if its coordinate along every eigenvector of `A` with
eigenvalue `lam` vanishes. -/
theorem mem_range_sub_smul_one_mulVec_iff {A : Matrix n n ℝ} (hA : A.IsSymm) (lam : ℝ)
    (u : n → ℝ) :
    u ∈ Set.range (A - lam • 1).mulVec ↔
      ∀ i, (Matrix.isHermitian_iff_isSymm.mpr hA).eigenvalues i = lam →
        (Matrix.isHermitian_iff_isSymm.mpr hA).eigenvectorBasis.repr (WithLp.toLp 2 u) i = 0 := by
  have hEq : A - lam • 1 = A + (-lam) • 1 := by rw [sub_eq_add_neg, neg_smul]
  rw [hEq, mem_range_add_smul_one_mulVec_iff hA (-lam) u]
  refine forall_congr' fun i ↦ imp_congr_left ?_
  constructor <;> intro h <;> linarith

/-- Eigenbasis characterization of `Set.range (A - hA.minEigenvalue • 1).mulVec`: `u` belongs to
the range of `A - hA.minEigenvalue • 1` if and only if `u` is orthogonal to the minimal eigenspace
of `A`. -/
theorem mem_range_sub_minEigenvalue_smul_one_iff {A : Matrix n n ℝ} (hA : A.IsSymm) (u : n → ℝ) :
    u ∈ Set.range (A - hA.minEigenvalue • 1).mulVec ↔
      ∀ i, (Matrix.isHermitian_iff_isSymm.mpr hA).eigenvalues i = hA.minEigenvalue →
        (Matrix.isHermitian_iff_isSymm.mpr hA).eigenvectorBasis.repr (WithLp.toLp 2 u) i = 0 :=
  mem_range_sub_smul_one_mulVec_iff hA hA.minEigenvalue u

/-- General spectral formula for the Moore–Penrose quadratic form `u ⬝ᵥ (A + lam • 1).pinv *ᵥ u`
at any shift `lam : ℝ`. -/
theorem dotProduct_add_smul_one_pinv_mulVec {A : Matrix n n ℝ} (hA : A.IsSymm) (lam : ℝ)
    (u : n → ℝ) :
    u ⬝ᵥ (A + lam • 1).pinv *ᵥ u =
      ∑ i, if (Matrix.isHermitian_iff_isSymm.mpr hA).eigenvalues i + lam = 0 then 0
        else ((Matrix.isHermitian_iff_isSymm.mpr hA).eigenvectorBasis.repr
          (WithLp.toLp 2 u) i) ^ 2 /
          ((Matrix.isHermitian_iff_isSymm.mpr hA).eigenvalues i + lam) := by
  let hH := Matrix.isHermitian_iff_isSymm.mpr hA
  let U : Matrix n n ℝ := hH.eigenvectorUnitary
  rw [add_smul_one_pinv_eq_eigenvectorUnitary_diagonal hA lam]
  calc u ⬝ᵥ (U * Matrix.diagonal (fun i ↦ (hH.eigenvalues i + lam)⁻¹) * Uᵀ) *ᵥ u
      = (Uᵀ *ᵥ u) ⬝ᵥ
          (Matrix.diagonal (fun i ↦ (hH.eigenvalues i + lam)⁻¹) *ᵥ (Uᵀ *ᵥ u)) := by
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
          ← Matrix.mulVec_transpose]
    _ = ∑ i, if hH.eigenvalues i + lam = 0 then 0
          else (hH.eigenvectorBasis.repr (WithLp.toLp 2 u) i) ^ 2 /
            (hH.eigenvalues i + lam) := by
        rw [eigenvectorUnitary_transpose_mulVec hA u]
        simp only [dotProduct, Matrix.mulVec_diagonal]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        split_ifs with hi
        · simp [hi]
        · field_simp [hi]

/-- General spectral formula for the squared Euclidean norm
`((A + lam • 1).pinv *ᵥ u) ⬝ᵥ ((A + lam • 1).pinv *ᵥ u)` at any shift `lam : ℝ`. -/
theorem dotProduct_add_smul_one_pinv_mulVec_self {A : Matrix n n ℝ} (hA : A.IsSymm) (lam : ℝ)
    (u : n → ℝ) :
    ((A + lam • 1).pinv *ᵥ u) ⬝ᵥ ((A + lam • 1).pinv *ᵥ u) =
      ∑ i, if (Matrix.isHermitian_iff_isSymm.mpr hA).eigenvalues i + lam = 0 then 0
        else ((Matrix.isHermitian_iff_isSymm.mpr hA).eigenvectorBasis.repr
          (WithLp.toLp 2 u) i) ^ 2 /
          ((Matrix.isHermitian_iff_isSymm.mpr hA).eigenvalues i + lam) ^ 2 := by
  let hH := Matrix.isHermitian_iff_isSymm.mpr hA
  let U : Matrix n n ℝ := hH.eigenvectorUnitary
  have hUtU : Uᵀ * U = 1 := eigenvectorUnitary_transpose_mul_self hA
  let w : n → ℝ := Matrix.diagonal (fun i ↦ (hH.eigenvalues i + lam)⁻¹) *ᵥ (Uᵀ *ᵥ u)
  have hmul : (A + lam • 1).pinv *ᵥ u = U *ᵥ w := by
    rw [add_smul_one_pinv_eq_eigenvectorUnitary_diagonal hA lam]
    dsimp [U, w]
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  rw [hmul, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hUtU,
    Matrix.one_mulVec]
  dsimp [w]
  rw [eigenvectorUnitary_transpose_mulVec hA u]
  simp only [dotProduct, Matrix.mulVec_diagonal]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs with hi
  · simp [hi]
  · field_simp [hi]

private lemma posDef_add_smul_one_of_gt {A : Matrix n n ℝ} (hA : A.IsSymm) {lam : ℝ}
    (hlam : -hA.minEigenvalue < lam) : (A + lam • 1).PosDef := by
  by_cases hne : Nonempty n
  · exact (posDef_add_smul_one_iff hA lam).mpr hlam
  · have _ : IsEmpty n := not_nonempty_iff.mp hne
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    exact ⟨Matrix.isHermitian_iff_isSymm.mpr (hA.add (Matrix.isSymm_one.smul lam)),
      fun x hx ↦ (hx (Subsingleton.elim x 0)).elim⟩

/-- Spectral resolvent expansion of `u ⬝ᵥ (A + lam • 1)⁻¹ *ᵥ u` for `-hA.minEigenvalue < lam`. -/
theorem dotProduct_add_smul_one_inv_mulVec {A : Matrix n n ℝ} (hA : A.IsSymm) {lam : ℝ}
    (hlam : -hA.minEigenvalue < lam) (u : n → ℝ) :
    u ⬝ᵥ (A + lam • 1)⁻¹ *ᵥ u =
      ∑ i, ((Matrix.isHermitian_iff_isSymm.mpr hA).eigenvectorBasis.repr
        (WithLp.toLp 2 u) i) ^ 2 /
        ((Matrix.isHermitian_iff_isSymm.mpr hA).eigenvalues i + lam) := by
  have hPD : (A + lam • 1).PosDef := posDef_add_smul_one_of_gt hA hlam
  rw [← Matrix.IsUnit.pinv_eq_inv hPD.isUnit, dotProduct_add_smul_one_pinv_mulVec hA lam u]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hpos : 0 < (Matrix.isHermitian_iff_isSymm.mpr hA).eigenvalues i + lam := by
    linarith [minEigenvalue_le_eigenvalues hA i]
  simp [hpos.ne']

/-- Spectral expansion of `((A + lam • 1)⁻¹ *ᵥ u) ⬝ᵥ ((A + lam • 1)⁻¹ *ᵥ u)` for
`-hA.minEigenvalue < lam`. -/
theorem dotProduct_add_smul_one_inv_mulVec_self {A : Matrix n n ℝ} (hA : A.IsSymm) {lam : ℝ}
    (hlam : -hA.minEigenvalue < lam) (u : n → ℝ) :
    ((A + lam • 1)⁻¹ *ᵥ u) ⬝ᵥ ((A + lam • 1)⁻¹ *ᵥ u) =
      ∑ i, ((Matrix.isHermitian_iff_isSymm.mpr hA).eigenvectorBasis.repr
        (WithLp.toLp 2 u) i) ^ 2 /
        ((Matrix.isHermitian_iff_isSymm.mpr hA).eigenvalues i + lam) ^ 2 := by
  have hPD : (A + lam • 1).PosDef := posDef_add_smul_one_of_gt hA hlam
  rw [← Matrix.IsUnit.pinv_eq_inv hPD.isUnit, dotProduct_add_smul_one_pinv_mulVec_self hA lam u]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hpos : 0 < (Matrix.isHermitian_iff_isSymm.mpr hA).eigenvalues i + lam := by
    linarith [minEigenvalue_le_eigenvalues hA i]
  simp [hpos.ne']

/-- If `u ∈ Set.range (A - hA.minEigenvalue • 1).mulVec`, then `u ∈ Set.range (A + lam • 1).mulVec`
for every `-hA.minEigenvalue ≤ lam`, including the boundary value `lam = -hA.minEigenvalue`. -/
theorem mem_range_add_smul_one_of_mem_range_sub_minEigenvalue {A : Matrix n n ℝ} (hA : A.IsSymm)
    {u : n → ℝ} (hu : u ∈ Set.range (A - hA.minEigenvalue • 1).mulVec) {lam : ℝ}
    (hlam : -hA.minEigenvalue ≤ lam) :
    u ∈ Set.range (A + lam • 1).mulVec := by
  rw [mem_range_sub_minEigenvalue_smul_one_iff hA u] at hu
  rw [mem_range_add_smul_one_mulVec_iff hA lam u]
  intro i hi
  apply hu i
  linarith [minEigenvalue_le_eigenvalues hA i]

/-- If `u ∈ Set.range (A - hA.minEigenvalue • 1).mulVec`, then for every `-hA.minEigenvalue ≤ lam`
(including `lam = -hA.minEigenvalue`), `u ⬝ᵥ (A + lam • 1).pinv *ᵥ u` is given by the spectral sum
over the non-minimal eigenspaces of `A`. -/
theorem dotProduct_add_smul_one_pinv_mulVec_of_mem_range {A : Matrix n n ℝ} (hA : A.IsSymm)
    {u : n → ℝ} (hu : u ∈ Set.range (A - hA.minEigenvalue • 1).mulVec) {lam : ℝ}
    (hlam : -hA.minEigenvalue ≤ lam) :
    u ⬝ᵥ (A + lam • 1).pinv *ᵥ u =
      ∑ i, if (Matrix.isHermitian_iff_isSymm.mpr hA).eigenvalues i = hA.minEigenvalue then 0
        else ((Matrix.isHermitian_iff_isSymm.mpr hA).eigenvectorBasis.repr
          (WithLp.toLp 2 u) i) ^ 2 /
          ((Matrix.isHermitian_iff_isSymm.mpr hA).eigenvalues i + lam) := by
  have hu' := (mem_range_sub_minEigenvalue_smul_one_iff hA u).mp hu
  rw [dotProduct_add_smul_one_pinv_mulVec hA lam u]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases heig : (Matrix.isHermitian_iff_isSymm.mpr hA).eigenvalues i = hA.minEigenvalue
  · simp [heig, hu' i heig]
  · have hlt : hA.minEigenvalue < (Matrix.isHermitian_iff_isSymm.mpr hA).eigenvalues i :=
      lt_of_le_of_ne (minEigenvalue_le_eigenvalues hA i) (Ne.symm heig)
    have hpos : 0 < (Matrix.isHermitian_iff_isSymm.mpr hA).eigenvalues i + lam := by linarith
    simp [heig, hpos.ne']

/-- If `u ∈ Set.range (A - hA.minEigenvalue • 1).mulVec`, then for every `-hA.minEigenvalue ≤ lam`
(including `lam = -hA.minEigenvalue`), the squared Euclidean norm
`((A + lam • 1).pinv *ᵥ u) ⬝ᵥ ((A + lam • 1).pinv *ᵥ u)` is given by the squared-resolvent
spectral sum over the non-minimal eigenspaces of `A`. -/
theorem dotProduct_add_smul_one_pinv_mulVec_self_of_mem_range {A : Matrix n n ℝ} (hA : A.IsSymm)
    {u : n → ℝ} (hu : u ∈ Set.range (A - hA.minEigenvalue • 1).mulVec) {lam : ℝ}
    (hlam : -hA.minEigenvalue ≤ lam) :
    ((A + lam • 1).pinv *ᵥ u) ⬝ᵥ ((A + lam • 1).pinv *ᵥ u) =
      ∑ i, if (Matrix.isHermitian_iff_isSymm.mpr hA).eigenvalues i = hA.minEigenvalue then 0
        else ((Matrix.isHermitian_iff_isSymm.mpr hA).eigenvectorBasis.repr
          (WithLp.toLp 2 u) i) ^ 2 /
          ((Matrix.isHermitian_iff_isSymm.mpr hA).eigenvalues i + lam) ^ 2 := by
  have hu' := (mem_range_sub_minEigenvalue_smul_one_iff hA u).mp hu
  rw [dotProduct_add_smul_one_pinv_mulVec_self hA lam u]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases heig : (Matrix.isHermitian_iff_isSymm.mpr hA).eigenvalues i = hA.minEigenvalue
  · simp [heig, hu' i heig]
  · have hlt : hA.minEigenvalue < (Matrix.isHermitian_iff_isSymm.mpr hA).eigenvalues i :=
      lt_of_le_of_ne (minEigenvalue_le_eigenvalues hA i) (Ne.symm heig)
    have hpos : 0 < (Matrix.isHermitian_iff_isSymm.mpr hA).eigenvalues i + lam := by linarith
    simp [heig, hpos.ne']

/-- Antitonicity of `lam ↦ u ⬝ᵥ (A + lam • 1).pinv *ᵥ u` on `[-hA.minEigenvalue, ∞)` when
`u ∈ Set.range (A - hA.minEigenvalue • 1).mulVec`. -/
theorem dotProduct_add_smul_one_pinv_mulVec_antitone_of_mem_range {A : Matrix n n ℝ}
    (hA : A.IsSymm) {u : n → ℝ} (hu : u ∈ Set.range (A - hA.minEigenvalue • 1).mulVec)
    {lam₁ lam₂ : ℝ} (hlam₁ : -hA.minEigenvalue ≤ lam₁) (hle : lam₁ ≤ lam₂) :
    u ⬝ᵥ (A + lam₂ • 1).pinv *ᵥ u ≤ u ⬝ᵥ (A + lam₁ • 1).pinv *ᵥ u := by
  rw [dotProduct_add_smul_one_pinv_mulVec_of_mem_range hA hu (hlam₁.trans hle),
    dotProduct_add_smul_one_pinv_mulVec_of_mem_range hA hu hlam₁]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  split_ifs with heig
  · exact le_rfl
  · have hlt : hA.minEigenvalue < (Matrix.isHermitian_iff_isSymm.mpr hA).eigenvalues i :=
      lt_of_le_of_ne (minEigenvalue_le_eigenvalues hA i) (Ne.symm heig)
    have hpos₁ : 0 < (Matrix.isHermitian_iff_isSymm.mpr hA).eigenvalues i + lam₁ := by linarith
    exact div_le_div_of_nonneg_left (sq_nonneg _) hpos₁ (by linarith)

/-- Boundary blow-up of the resolvent quadratic form `u ⬝ᵥ (A + lam • 1)⁻¹ *ᵥ u` when
`u ∉ Set.range (A - hA.minEigenvalue • 1).mulVec`: there exists `c > 0` such that
`c / (lam + hA.minEigenvalue) ≤ u ⬝ᵥ (A + lam • 1)⁻¹ *ᵥ u` for all `-hA.minEigenvalue < lam`. -/
theorem exists_div_le_dotProduct_add_smul_one_inv_of_not_mem_range {A : Matrix n n ℝ}
    (hA : A.IsSymm) {u : n → ℝ} (hu : u ∉ Set.range (A - hA.minEigenvalue • 1).mulVec) :
    ∃ c > 0, ∀ lam : ℝ, -hA.minEigenvalue < lam →
      c / (lam + hA.minEigenvalue) ≤ u ⬝ᵥ (A + lam • 1)⁻¹ *ᵥ u := by
  let hH := Matrix.isHermitian_iff_isSymm.mpr hA
  rw [mem_range_sub_minEigenvalue_smul_one_iff hA u] at hu
  push Not at hu
  obtain ⟨i₀, hi₀_eig, hi₀_ne⟩ := hu
  refine ⟨(hH.eigenvectorBasis.repr (WithLp.toLp 2 u) i₀) ^ 2, sq_pos_of_ne_zero hi₀_ne,
    fun lam hlam ↦ ?_⟩
  rw [dotProduct_add_smul_one_inv_mulVec hA hlam u]
  have hterm : (hH.eigenvectorBasis.repr (WithLp.toLp 2 u) i₀) ^ 2 / (lam + hA.minEigenvalue) =
      (hH.eigenvectorBasis.repr (WithLp.toLp 2 u) i₀) ^ 2 / (hH.eigenvalues i₀ + lam) := by
    rw [hi₀_eig, add_comm]
  rw [hterm]
  exact Finset.single_le_sum
    (f := fun i ↦ (hH.eigenvectorBasis.repr (WithLp.toLp 2 u) i) ^ 2 / (hH.eigenvalues i + lam))
    (fun i _ ↦ div_nonneg (sq_nonneg _)
      (by linarith [minEigenvalue_le_eigenvalues hA i] : 0 ≤ hH.eigenvalues i + lam))
    (Finset.mem_univ i₀)

/-- Spectral resolvent expansion of `u ⬝ᵥ (A - lam • 1)⁻¹ *ᵥ u` for `lam < hA.minEigenvalue`. -/
theorem dotProduct_sub_smul_one_inv_mulVec {A : Matrix n n ℝ} (hA : A.IsSymm) {lam : ℝ}
    (hlam : lam < hA.minEigenvalue) (u : n → ℝ) :
    u ⬝ᵥ (A - lam • 1)⁻¹ *ᵥ u =
      ∑ i, ((Matrix.isHermitian_iff_isSymm.mpr hA).eigenvectorBasis.repr
        (WithLp.toLp 2 u) i) ^ 2 /
        ((Matrix.isHermitian_iff_isSymm.mpr hA).eigenvalues i - lam) := by
  have hEq : A - lam • 1 = A + (-lam) • 1 := by rw [sub_eq_add_neg, neg_smul]
  rw [hEq, dotProduct_add_smul_one_inv_mulVec hA (by linarith : -hA.minEigenvalue < -lam) u]
  simp only [← sub_eq_add_neg]

/-- Spectral expansion of `((A - lam • 1)⁻¹ *ᵥ u) ⬝ᵥ ((A - lam • 1)⁻¹ *ᵥ u)` for
`lam < hA.minEigenvalue`. -/
theorem dotProduct_sub_smul_one_inv_mulVec_self {A : Matrix n n ℝ} (hA : A.IsSymm) {lam : ℝ}
    (hlam : lam < hA.minEigenvalue) (u : n → ℝ) :
    ((A - lam • 1)⁻¹ *ᵥ u) ⬝ᵥ ((A - lam • 1)⁻¹ *ᵥ u) =
      ∑ i, ((Matrix.isHermitian_iff_isSymm.mpr hA).eigenvectorBasis.repr
        (WithLp.toLp 2 u) i) ^ 2 /
        ((Matrix.isHermitian_iff_isSymm.mpr hA).eigenvalues i - lam) ^ 2 := by
  have hEq : A - lam • 1 = A + (-lam) • 1 := by rw [sub_eq_add_neg, neg_smul]
  rw [hEq, dotProduct_add_smul_one_inv_mulVec_self hA (by linarith : -hA.minEigenvalue < -lam) u]
  simp only [← sub_eq_add_neg]

/-- If `u ∈ Set.range (A - hA.minEigenvalue • 1).mulVec` and `lam ≤ hA.minEigenvalue`, then
`u ∈ Set.range (A - lam • 1).mulVec`. -/
theorem mem_range_sub_smul_one_of_mem_range_sub_minEigenvalue {A : Matrix n n ℝ} (hA : A.IsSymm)
    {u : n → ℝ} (hu : u ∈ Set.range (A - hA.minEigenvalue • 1).mulVec) {lam : ℝ}
    (hlam : lam ≤ hA.minEigenvalue) :
    u ∈ Set.range (A - lam • 1).mulVec := by
  have hEq : A - lam • 1 = A + (-lam) • 1 := by rw [sub_eq_add_neg, neg_smul]
  rw [hEq]
  exact mem_range_add_smul_one_of_mem_range_sub_minEigenvalue hA hu (by linarith)

/-- If `u ∈ Set.range (A - hA.minEigenvalue • 1).mulVec`, then for every `lam ≤ hA.minEigenvalue`
(including `lam = hA.minEigenvalue`), `u ⬝ᵥ (A - lam • 1).pinv *ᵥ u` is given by the spectral sum
over the non-minimal eigenspaces of `A`. -/
theorem dotProduct_sub_smul_one_pinv_mulVec_of_mem_range {A : Matrix n n ℝ} (hA : A.IsSymm)
    {u : n → ℝ} (hu : u ∈ Set.range (A - hA.minEigenvalue • 1).mulVec) {lam : ℝ}
    (hlam : lam ≤ hA.minEigenvalue) :
    u ⬝ᵥ (A - lam • 1).pinv *ᵥ u =
      ∑ i, if (Matrix.isHermitian_iff_isSymm.mpr hA).eigenvalues i = hA.minEigenvalue then 0
        else ((Matrix.isHermitian_iff_isSymm.mpr hA).eigenvectorBasis.repr
          (WithLp.toLp 2 u) i) ^ 2 /
          ((Matrix.isHermitian_iff_isSymm.mpr hA).eigenvalues i - lam) := by
  have hEq : A - lam • 1 = A + (-lam) • 1 := by rw [sub_eq_add_neg, neg_smul]
  rw [hEq, dotProduct_add_smul_one_pinv_mulVec_of_mem_range hA hu
    (by linarith : -hA.minEigenvalue ≤ -lam)]
  simp only [← sub_eq_add_neg]

/-- If `u ∈ Set.range (A - hA.minEigenvalue • 1).mulVec`, then for every `lam ≤ hA.minEigenvalue`
(including `lam = hA.minEigenvalue`), the squared Euclidean norm
`((A - lam • 1).pinv *ᵥ u) ⬝ᵥ ((A - lam • 1).pinv *ᵥ u)` is given by the squared-resolvent
spectral sum over the non-minimal eigenspaces of `A`. -/
theorem dotProduct_sub_smul_one_pinv_mulVec_self_of_mem_range {A : Matrix n n ℝ} (hA : A.IsSymm)
    {u : n → ℝ} (hu : u ∈ Set.range (A - hA.minEigenvalue • 1).mulVec) {lam : ℝ}
    (hlam : lam ≤ hA.minEigenvalue) :
    ((A - lam • 1).pinv *ᵥ u) ⬝ᵥ ((A - lam • 1).pinv *ᵥ u) =
      ∑ i, if (Matrix.isHermitian_iff_isSymm.mpr hA).eigenvalues i = hA.minEigenvalue then 0
        else ((Matrix.isHermitian_iff_isSymm.mpr hA).eigenvectorBasis.repr
          (WithLp.toLp 2 u) i) ^ 2 /
          ((Matrix.isHermitian_iff_isSymm.mpr hA).eigenvalues i - lam) ^ 2 := by
  have hEq : A - lam • 1 = A + (-lam) • 1 := by rw [sub_eq_add_neg, neg_smul]
  rw [hEq, dotProduct_add_smul_one_pinv_mulVec_self_of_mem_range hA hu
    (by linarith : -hA.minEigenvalue ≤ -lam)]
  simp only [← sub_eq_add_neg]

/-- Monotonicity of `lam ↦ u ⬝ᵥ (A - lam • 1).pinv *ᵥ u` on `(-∞, hA.minEigenvalue]` when
`u ∈ Set.range (A - hA.minEigenvalue • 1).mulVec`. -/
theorem dotProduct_sub_smul_one_pinv_mulVec_mono_of_mem_range {A : Matrix n n ℝ}
    (hA : A.IsSymm) {u : n → ℝ} (hu : u ∈ Set.range (A - hA.minEigenvalue • 1).mulVec)
    {lam₁ lam₂ : ℝ} (hle : lam₁ ≤ lam₂) (hlam₂ : lam₂ ≤ hA.minEigenvalue) :
    u ⬝ᵥ (A - lam₁ • 1).pinv *ᵥ u ≤ u ⬝ᵥ (A - lam₂ • 1).pinv *ᵥ u := by
  have hEq₁ : A - lam₁ • 1 = A + (-lam₁) • 1 := by rw [sub_eq_add_neg, neg_smul]
  have hEq₂ : A - lam₂ • 1 = A + (-lam₂) • 1 := by rw [sub_eq_add_neg, neg_smul]
  rw [hEq₁, hEq₂]
  exact dotProduct_add_smul_one_pinv_mulVec_antitone_of_mem_range hA hu
    (lam₁ := -lam₂) (lam₂ := -lam₁) (by linarith) (by linarith)

/-- Boundary blow-up of `u ⬝ᵥ (A - lam • 1)⁻¹ *ᵥ u` when
`u ∉ Set.range (A - hA.minEigenvalue • 1).mulVec`: there exists `c > 0` such that
`c / (hA.minEigenvalue - lam) ≤ u ⬝ᵥ (A - lam • 1)⁻¹ *ᵥ u` for all `lam < hA.minEigenvalue`. -/
theorem exists_div_le_dotProduct_sub_smul_one_inv_of_not_mem_range {A : Matrix n n ℝ}
    (hA : A.IsSymm) {u : n → ℝ} (hu : u ∉ Set.range (A - hA.minEigenvalue • 1).mulVec) :
    ∃ c > 0, ∀ lam : ℝ, lam < hA.minEigenvalue →
      c / (hA.minEigenvalue - lam) ≤ u ⬝ᵥ (A - lam • 1)⁻¹ *ᵥ u := by
  obtain ⟨c, hc_pos, hc⟩ := exists_div_le_dotProduct_add_smul_one_inv_of_not_mem_range hA hu
  refine ⟨c, hc_pos, fun lam hlam ↦ ?_⟩
  have hEq : A - lam • 1 = A + (-lam) • 1 := by rw [sub_eq_add_neg, neg_smul]
  have hsub : hA.minEigenvalue - lam = -lam + hA.minEigenvalue := by ring
  rw [hEq, hsub]
  exact hc (-lam) (by linarith)

end SpectralShift

end Papers.arxiv_2109_03001

end
