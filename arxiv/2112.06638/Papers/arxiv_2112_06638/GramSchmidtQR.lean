module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun Lu, "On the Column and Row Ranks of a
   Matrix", arXiv:2112.06638 (v1), https://arxiv.org/abs/2112.06638. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.Householder
public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
public import Papers.arxiv_2112_06638.ElementaryRankNullity

import TauCeti.LinearAlgebra.Matrix.OrthogonalGroup.Basic
import TauCeti.LinearAlgebra.Matrix.Triangular

/-!
# Vector Projection, Gram-Schmidt Process, QR Decomposition, and LQ Decomposition

This module formalizes Subsections 3.1.1–3.1.4 of Jun Lu, *On the Column and Row Ranks of a
Matrix* (`arXiv:2112.06638v1`):
1. Orthogonal projection of a vector onto a line (`projOntoVec`,
   `sub_projOntoVec_dotProduct_eq_zero`, `norm_sub_projOntoVec_le`) and the normal equation for
   projection onto a column space (`normal_equation_least_squares`).
2. The Gram-Schmidt orthogonalization and orthonormalization process (`gsOrthogonalCols`,
   `gsOrthonormalCols`), its explicit projection-sum expansion (`gsOrthogonalCols_eq_sub_proj`),
   nested column-space invariance (`span_gsOrthogonalCols_Iic`, `span_gsOrthonormalCols_Iic`),
   and constructive reduced QR factorization (`exists_reduced_qr_gramSchmidt_of_fullColRank`).
3. General reduced and full QR decompositions for $m \times n$ matrices with $m \ge n$
   (`exists_reduced_qr`, `exists_full_qr`), together with the counterexample and repair for the
   block size of $\mathbf{R}_0$ (`full_qr_m_by_m_block_counterexample`).
4. Reduced and full LQ decompositions (`exists_reduced_lq`, `exists_full_lq`) obtained by
   transposing the QR decomposition of $\mathbf{B}^\top$.

## Main declarations

- `Papers.arxiv_2112_06638.projCoeff`, `Papers.arxiv_2112_06638.projOntoVec`,
  `Papers.arxiv_2112_06638.projOntoVec_eq_outerProduct_mulVec`,
  `Papers.arxiv_2112_06638.sub_projOntoVec_dotProduct_eq_zero`,
  `Papers.arxiv_2112_06638.norm_sub_projOntoVec_le`,
  `Papers.arxiv_2112_06638.normal_equation_least_squares`: vector and subspace projections.
- `Papers.arxiv_2112_06638.gsOrthogonalCols`, `Papers.arxiv_2112_06638.gsOrthonormalCols`,
  `Papers.arxiv_2112_06638.gsOrthogonalCols_eq_sub_proj`,
  `Papers.arxiv_2112_06638.span_gsOrthogonalCols_Iic`,
  `Papers.arxiv_2112_06638.exists_reduced_qr_gramSchmidt_of_fullColRank`: Gram-Schmidt
  process and constructive QR.
- `Papers.arxiv_2112_06638.exists_reduced_qr`, `Papers.arxiv_2112_06638.exists_full_qr`,
  `Papers.arxiv_2112_06638.full_qr_m_by_m_block_counterexample`: reduced and full QR
  decompositions and block-dimension counterexample.
- `Papers.arxiv_2112_06638.exists_reduced_lq`, `Papers.arxiv_2112_06638.exists_full_lq`:
  reduced and full LQ decompositions.

## Source correspondence

Corresponds to `matrixRank.tex` (`arXiv:2112.06638v1`):
- Section 3.1.1 (`QR Decomposition`, lines 480–515): `exists_reduced_qr`, `exists_full_qr`,
  `full_qr_m_by_m_block_counterexample`.
- Section 3.1.2 (lines 516–552): `projCoeff`,
  `projOntoVec`, `projOntoVec_eq_outerProduct_mulVec`, `sub_projOntoVec_dotProduct_eq_zero`,
  `norm_sub_projOntoVec_le`, `normal_equation_least_squares`.
- Section 3.1.3 (lines 554–625): `gsOrthogonalCols`,
  `gsOrthonormalCols`, `gsOrthogonalCols_eq_sub_proj`, `span_gsOrthogonalCols_Iic`,
  `span_gsOrthonormalCols_Iic`, `exists_reduced_qr_gramSchmidt_of_fullColRank`.
- Section 3.1.4 (`LQ Decomposition`, lines 627–642): `exists_reduced_lq`, `exists_full_lq`.

## Formalization Notes

In Section 3.1.1 (`Theorem [QR Decomposition]`, lines 502–510 of `matrixRank.tex`), the block form
of the full QR decomposition of an $m \times n$ matrix ($m \ge n$) writes
$\mathbf{A} = \mathbf{Q} \begin{bmatrix} \mathbf{R}_0 \\ \mathbf{0} \end{bmatrix}$ "where
$\mathbf{R}_0$ is an $m \times m$ upper triangular matrix." When $m > n$, $\mathbf{R}_0$ must be
$n \times n$ (with $\mathbf{0}$ of size $(m - n) \times n$) so that the block matrix has dimensions
$m \times n$ matching $\mathbf{Q} \in \mathbb{R}^{m \times m}$ and
$\mathbf{A} \in \mathbb{R}^{m \times n}$. Formalized in `full_qr_m_by_m_block_counterexample` and
repaired in `exists_full_qr`. See `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2112_06638

open Matrix Submodule

section VectorProjection

variable {m n : ℕ}

/-- Scalar projection coefficient $\hat{x} = \frac{\mathbf{a}^\top \mathbf{b}}{\mathbf{b}^\top
\mathbf{b}}$ of $\mathbf{a} \in \mathbb{R}^m$ onto $\mathbf{b} \in \mathbb{R}^m$. -/
noncomputable def projCoeff (a b : Fin m → ℝ) : ℝ :=
  (a ⬝ᵥ b) / (b ⬝ᵥ b)

/-- Definitional expansion of `projCoeff`. -/
theorem projCoeff_def (a b : Fin m → ℝ) : projCoeff a b = (a ⬝ᵥ b) / (b ⬝ᵥ b) := rfl

/-- Orthogonal projection $\hat{\mathbf{a}} = \frac{\mathbf{a}^\top \mathbf{b}}{\mathbf{b}^\top
\mathbf{b}} \mathbf{b}$ of $\mathbf{a} \in \mathbb{R}^m$ onto the line spanned by $\mathbf{b}$. -/
noncomputable def projOntoVec (a b : Fin m → ℝ) : Fin m → ℝ :=
  projCoeff a b • b

/-- Definitional expansion of `projOntoVec`. -/
theorem projOntoVec_def (a b : Fin m → ℝ) : projOntoVec a b = projCoeff a b • b := rfl

/-- Matrix-vector outer-product form $\hat{\mathbf{a}} = \frac{\mathbf{b}\mathbf{b}^\top}
{\mathbf{b}^\top \mathbf{b}} \mathbf{a}$ of orthogonal projection onto a vector. -/
theorem projOntoVec_eq_outerProduct_mulVec (a b : Fin m → ℝ) :
    projOntoVec a b = ((1 / (b ⬝ᵥ b)) • Matrix.vecMulVec b b) *ᵥ a := by
  ext i
  simp only [projOntoVec_def, projCoeff_def, Pi.smul_apply, smul_eq_mul, Matrix.mulVec,
    dotProduct, Matrix.smul_apply, Matrix.vecMulVec_apply]
  have hsum : ∑ j : Fin m, (1 / (b ⬝ᵥ b)) * (b i * b j) * a j =
      ((∑ j : Fin m, a j * b j) / (b ⬝ᵥ b)) * b i := by
    rw [div_eq_mul_inv, div_eq_mul_inv, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  exact hsum.symm

/-- For $\mathbf{b} \neq \mathbf{0}$, the residual $\mathbf{a} - \hat{\mathbf{a}}$ is orthogonal
to $\mathbf{b}$. -/
theorem sub_projOntoVec_dotProduct_eq_zero {b : Fin m → ℝ} (hb : b ≠ 0) (a : Fin m → ℝ) :
    (a - projOntoVec a b) ⬝ᵥ b = 0 := by
  have hbb : b ⬝ᵥ b ≠ 0 := mt dotProduct_self_eq_zero.mp hb
  rw [sub_dotProduct, projOntoVec_def, smul_dotProduct, projCoeff_def, smul_eq_mul,
    div_mul_cancel₀ _ hbb, sub_self]

/-- Closest-point optimality of orthogonal projection: for any $\mathbf{b} \neq \mathbf{0}$ and
$x \in \mathbb{R}$, $\|\mathbf{a} - \hat{\mathbf{a}}\|_2 \le \|\mathbf{a} - x \mathbf{b}\|_2$. -/
theorem norm_sub_projOntoVec_le {b : Fin m → ℝ} (hb : b ≠ 0) (a : Fin m → ℝ) (x : ℝ) :
    ‖WithLp.toLp 2 (a - projOntoVec a b)‖ ≤ ‖WithLp.toLp 2 (a - x • b)‖ := by
  let r : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (a - projOntoVec a b)
  let d : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 ((projCoeff a b - x) • b)
  have hdecomp : WithLp.toLp 2 (a - x • b) = r + d := by
    ext i
    simp only [r, d, WithLp.ofLp_add, Pi.sub_apply, Pi.add_apply,
      projOntoVec_def, Pi.smul_apply, smul_eq_mul]
    ring
  have horth : inner ℝ r d = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
    change (a - projOntoVec a b) ⬝ᵥ ((projCoeff a b - x) • b) = 0
    rw [dotProduct_smul, sub_projOntoVec_dotProduct_eq_zero hb a, smul_zero]
  have hsq : ‖r‖ ^ 2 ≤ ‖r + d‖ ^ 2 := by
    rw [norm_add_sq_real, horth]
    nlinarith [sq_nonneg ‖d‖]
  rw [hdecomp]
  nlinarith [norm_nonneg r, norm_nonneg (r + d)]

/-- Normal equation characterization of projection onto the column space of $\mathbf{B}$:
if $\mathbf{B}^\top \mathbf{B} \hat{\mathbf{x}} = \mathbf{B}^\top \mathbf{a}$, then the residual
$\mathbf{a} - \mathbf{B} \hat{\mathbf{x}}$ is orthogonal to every column of $\mathbf{B}$. -/
theorem normal_equation_least_squares (B : Matrix (Fin m) (Fin n) ℝ) (a : Fin m → ℝ)
    (x_hat : Fin n → ℝ) (h : (Bᵀ * B) *ᵥ x_hat = Bᵀ *ᵥ a) :
    Bᵀ *ᵥ (a - B *ᵥ x_hat) = 0 := by
  rw [mulVec_sub, mulVec_mulVec, h, sub_self]

end VectorProjection

section GramSchmidtProcess

variable {m n : ℕ}

/-- Unnormalized Gram-Schmidt orthogonal vectors $\mathbf{b}_1, \dots, \mathbf{b}_n \in
\mathbb{R}^m$ constructed from the columns of $\mathbf{A} \in \mathbb{R}^{m \times n}$. -/
noncomputable def gsOrthogonalCols (A : Matrix (Fin m) (Fin n) ℝ) (k : Fin n) :
    EuclideanSpace ℝ (Fin m) :=
  InnerProductSpace.gramSchmidt ℝ (fun j ↦ WithLp.toLp 2 (A.col j)) k

/-- Definitional expansion of `gsOrthogonalCols`. -/
theorem gsOrthogonalCols_def (A : Matrix (Fin m) (Fin n) ℝ) (k : Fin n) :
    gsOrthogonalCols A k =
      InnerProductSpace.gramSchmidt ℝ (fun j ↦ WithLp.toLp 2 (A.col j)) k := rfl

/-- Normalized Gram-Schmidt orthonormal vectors $\mathbf{q}_1, \dots, \mathbf{q}_n \in
\mathbb{R}^m$ constructed from the columns of $\mathbf{A} \in \mathbb{R}^{m \times n}$. -/
noncomputable def gsOrthonormalCols (A : Matrix (Fin m) (Fin n) ℝ) (k : Fin n) :
    EuclideanSpace ℝ (Fin m) :=
  InnerProductSpace.gramSchmidtNormed ℝ (fun j ↦ WithLp.toLp 2 (A.col j)) k

/-- Definitional expansion of `gsOrthonormalCols`. -/
theorem gsOrthonormalCols_def (A : Matrix (Fin m) (Fin n) ℝ) (k : Fin n) :
    gsOrthonormalCols A k =
      InnerProductSpace.gramSchmidtNormed ℝ (fun j ↦ WithLp.toLp 2 (A.col j)) k := rfl

/-- Explicit projection-subtraction formula for the $k$-th Gram-Schmidt orthogonal vector:
$\mathbf{b}_k = \mathbf{a}_k - \sum_{i < k} \frac{\mathbf{b}_i^\top \mathbf{a}_k}
{\mathbf{b}_i^\top \mathbf{b}_i} \mathbf{b}_i$. -/
theorem gsOrthogonalCols_eq_sub_proj (A : Matrix (Fin m) (Fin n) ℝ) (k : Fin n) :
    gsOrthogonalCols A k =
      WithLp.toLp 2 (A.col k) -
        ∑ i ∈ Finset.Iio k,
          (((gsOrthogonalCols A i).ofLp ⬝ᵥ A.col k) /
            ((gsOrthogonalCols A i).ofLp ⬝ᵥ (gsOrthogonalCols A i).ofLp)) •
            gsOrthogonalCols A i := by
  rw [gsOrthogonalCols_def]
  have h := InnerProductSpace.gramSchmidt_def'' ℝ (fun j ↦ WithLp.toLp 2 (A.col j)) k
  rw [eq_sub_iff_add_eq]
  refine (congrArg
    (InnerProductSpace.gramSchmidt ℝ (fun j ↦ WithLp.toLp 2 (A.col j)) k + ·) ?_).trans h.symm
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, WithLp.ofLp_toLp,
    RCLike.ofReal_real_eq_id, id_eq, EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs, dotProduct, gsOrthogonalCols_def, mul_comm]
  simp only [sq]

/-- Distinct Gram-Schmidt vectors are pairwise orthogonal. -/
theorem gsOrthogonalCols_orthogonal (A : Matrix (Fin m) (Fin n) ℝ) {i j : Fin n} (hij : i ≠ j) :
    inner ℝ (gsOrthogonalCols A i) (gsOrthogonalCols A j) = 0 := by
  rw [gsOrthogonalCols_def, gsOrthogonalCols_def]
  exact InnerProductSpace.gramSchmidt_orthogonal ℝ (fun l ↦ WithLp.toLp 2 (A.col l)) hij

/-- Nested column-space equality for unnormalized Gram-Schmidt vectors:
$\mathcal{C}([\mathbf{b}_1, \dots, \mathbf{b}_k]) = \mathcal{C}([\mathbf{a}_1, \dots,
\mathbf{a}_k])$. -/
theorem span_gsOrthogonalCols_Iic (A : Matrix (Fin m) (Fin n) ℝ) (k : Fin n) :
    Submodule.span ℝ (gsOrthogonalCols A '' Set.Iic k) =
      Submodule.span ℝ ((fun j ↦ WithLp.toLp 2 (A.col j)) '' Set.Iic k) :=
  InnerProductSpace.span_gramSchmidt_Iic ℝ (fun j ↦ WithLp.toLp 2 (A.col j)) k

/-- Nested column-space equality for orthonormalized Gram-Schmidt vectors:
$\mathcal{C}([\mathbf{q}_1, \dots, \mathbf{q}_k]) = \mathcal{C}([\mathbf{a}_1, \dots,
\mathbf{a}_k])$. -/
theorem span_gsOrthonormalCols_Iic (A : Matrix (Fin m) (Fin n) ℝ) (k : Fin n) :
    Submodule.span ℝ (gsOrthonormalCols A '' Set.Iic k) =
      Submodule.span ℝ ((fun j ↦ WithLp.toLp 2 (A.col j)) '' Set.Iic k) :=
  (InnerProductSpace.span_gramSchmidtNormed (fun j ↦ WithLp.toLp 2 (A.col j))
    (Set.Iic k)).trans (InnerProductSpace.span_gramSchmidt_Iic ℝ
      (fun j ↦ WithLp.toLp 2 (A.col j)) k)

private lemma linearIndependent_toLp_col {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : LinearIndependent ℝ A.col) :
    LinearIndependent ℝ (fun j : Fin n ↦ (WithLp.toLp 2 (A.col j) : EuclideanSpace ℝ (Fin m))) := by
  rw [Fintype.linearIndependent_iff] at hA ⊢
  intro g hg
  apply hA g
  ext i
  have hi := congrArg (fun v : EuclideanSpace ℝ (Fin m) ↦ v.ofLp i) hg
  simpa using hi

/-- **Constructive Reduced QR Decomposition via Gram-Schmidt**: for any matrix
$\mathbf{A} \in \mathbb{R}^{m \times n}$ with linearly independent columns, the normalized
Gram-Schmidt vectors form $\mathbf{Q} \in \mathbb{R}^{m \times n}$ with orthonormal columns
($\mathbf{Q}^\top \mathbf{Q} = \mathbf{I}_n$) and an invertible upper-triangular matrix
$\mathbf{R} \in \mathbb{R}^{n \times n}$ with strictly positive diagonal such that
$\mathbf{A} = \mathbf{Q} \mathbf{R}$. -/
theorem exists_reduced_qr_gramSchmidt_of_fullColRank (A : Matrix (Fin m) (Fin n) ℝ)
    (hA : LinearIndependent ℝ A.col) :
    ∃ (Q : Matrix (Fin m) (Fin n) ℝ) (R : Matrix (Fin n) (Fin n) ℝ),
      Q.IsUnitaryCols ∧ Qᵀ * Q = 1 ∧ R.IsUpperTriangular ∧
      (∀ j : Fin n, 0 < R j j) ∧ IsUnit R ∧ A = Q * R := by
  let f : Fin n → EuclideanSpace ℝ (Fin m) := fun j ↦ WithLp.toLp 2 (A.col j)
  have hf_li : LinearIndependent ℝ f := linearIndependent_toLp_col hA
  let q : Fin n → EuclideanSpace ℝ (Fin m) := InnerProductSpace.gramSchmidtNormed ℝ f
  have hq_ortho : Orthonormal ℝ q := InnerProductSpace.gramSchmidtNormed_orthonormal hf_li
  let Q : Matrix (Fin m) (Fin n) ℝ := Matrix.of fun i j ↦ (q j).ofLp i
  let R : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ if i ≤ j then inner ℝ (q i) (f j) else 0
  have hQ_ortho : Qᵀ * Q = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hdot : (∑ k : Fin m, Qᵀ i k * Q k j) = inner ℝ (q i) (q j) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
      simp [Q, dotProduct, mul_comm]
    rw [hdot]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      rw [real_inner_self_eq_norm_sq, hq_ortho.1 i, one_pow]
    · simp only [hij, ↓reduceIte]
      exact hq_ortho.2 hij
  have hQ_unitary : Q.IsUnitaryCols := by
    rw [Matrix.isUnitaryCols_iff, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hQ_ortho
  have hR_tri : R.IsUpperTriangular := by
    intro i j hij
    have hij' : ¬ i ≤ j := not_le.mpr hij
    simp only [R, Matrix.of_apply, hij', ↓reduceIte]
  have hR_pos : ∀ j : Fin n, 0 < R j j := by
    intro j
    simp only [R, Matrix.of_apply, le_refl, ↓reduceIte]
    let b := InnerProductSpace.gramSchmidt ℝ f
    have hb_ne : b j ≠ 0 := InnerProductSpace.gramSchmidt_ne_zero j hf_li
    have hf_decomp := InnerProductSpace.gramSchmidt_def' ℝ f j
    have horth_sum : inner ℝ (b j) (∑ i ∈ Finset.Iio j, (ℝ ∙ b i).starProjection (f j)) = 0 := by
      rw [inner_sum]
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      rw [Submodule.starProjection_singleton, inner_smul_right,
        InnerProductSpace.gramSchmidt_orthogonal ℝ f (Finset.mem_Iio.mp hi).ne', mul_zero]
    have hinner_eq : inner ℝ (b j) (f j) = ‖b j‖ ^ 2 := by
      conv_rhs => rw [← real_inner_self_eq_norm_sq (b j)]
      conv_lhs => rw [hf_decomp]
      rw [inner_add_right, horth_sum, add_zero]
    have hq_def : q j = (‖b j‖)⁻¹ • b j := rfl
    rw [hq_def, inner_smul_left, RCLike.conj_to_real, hinner_eq, sq, ← mul_assoc,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hb_ne), one_mul]
    exact norm_pos_iff.mpr hb_ne
  have hR_unit : IsUnit R := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_of_isUpperTriangular hR_tri, isUnit_iff_ne_zero]
    exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ (hR_pos j).ne'
  have hA_eq : A = Q * R := by
    ext a j
    have hfj_mem : f j ∈ Submodule.span ℝ (q '' Set.Iic j) := by
      rw [InnerProductSpace.span_gramSchmidtNormed f (Set.Iic j),
        InnerProductSpace.span_gramSchmidt_Iic ℝ f j]
      exact Submodule.subset_span ⟨j, Set.mem_Iic.mpr le_rfl, rfl⟩
    rw [Submodule.mem_span_image_iff_exists_fun] at hfj_mem
    obtain ⟨t, ht, c, hc_sum⟩ := hfj_mem
    let c' : Fin n → ℝ := fun i ↦ if hi : i ∈ t then c ⟨i, hi⟩ else 0
    have hc'_sum : ∑ i ∈ t, c' i • q i = f j := by
      rw [← Finset.sum_attach t (fun i ↦ c' i • q i)]
      refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans hc_sum
      simp [c', i.2]
    have hcoord : ∀ l ∈ t, c' l = inner ℝ (q l) (f j) := by
      intro l hl
      rw [← hc'_sum, inner_sum]
      rw [Finset.sum_eq_single l]
      · rw [inner_smul_right, real_inner_self_eq_norm_sq, hq_ortho.1 l, one_pow, mul_one]
      · intro i _ hil
        rw [inner_smul_right, hq_ortho.2 hil.symm, mul_zero]
      · intro hnot
        exact absurd hl hnot
    have hcoord_out : ∀ l ∉ t, inner ℝ (q l) (f j) = 0 := by
      intro l hl
      rw [← hc'_sum, inner_sum]
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hne : l ≠ i := fun h ↦ hl (h ▸ hi)
      rw [inner_smul_right, hq_ortho.2 hne, mul_zero]
    have hfj_eq : f j = ∑ i : Fin n, R i j • q i := by
      rw [← hc'_sum, ← Finset.sum_subset (Finset.subset_univ t)]
      · refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hij : i ≤ j := Set.mem_Iic.mp (ht hi)
        simp only [R, Matrix.of_apply, hij, ↓reduceIte, hcoord i hi]
      · intro i _ hi
        by_cases hij : i ≤ j
        · simp only [R, Matrix.of_apply, hij, ↓reduceIte, hcoord_out i hi, zero_smul]
        · simp only [R, Matrix.of_apply, hij, ↓reduceIte, zero_smul]
    have ha := congrArg (fun v : EuclideanSpace ℝ (Fin m) ↦ v.ofLp a) hfj_eq
    simpa [f, Q, Matrix.mul_apply, mul_comm] using ha
  exact ⟨Q, R, hQ_unitary, hQ_ortho, hR_tri, hR_pos, hR_unit, hA_eq⟩

end GramSchmidtProcess

section QRAndLQ

/-- **Reduced QR Decomposition** (Section 3.1.1, Part 1): every $m \times n$ real matrix
$\mathbf{A}$ with $m \ge n$ factors as $\mathbf{A} = \mathbf{Q} \mathbf{R}$, where
$\mathbf{Q} \in \mathbb{R}^{m \times n}$ has orthonormal columns ($\mathbf{Q}^\top \mathbf{Q} =
\mathbf{I}_n$) and $\mathbf{R} \in \mathbb{R}^{n \times n}$ is upper triangular; moreover, when
$\mathbf{A}$ has linearly independent columns, $\mathbf{R}$ is nonsingular with nonzero diagonal. -/
theorem exists_reduced_qr {m n : ℕ} (hmn : n ≤ m) (A : Matrix (Fin m) (Fin n) ℝ) :
    ∃ (Q : Matrix (Fin m) (Fin n) ℝ) (R : Matrix (Fin n) (Fin n) ℝ),
      Q.IsUnitaryCols ∧ Qᵀ * Q = 1 ∧ R.IsUpperTriangular ∧ A = Q * R ∧
      (LinearIndependent ℝ A.col → IsUnit R ∧ ∀ j : Fin n, R j j ≠ 0) := by
  obtain ⟨Q, R, hQ, hR_tri, -, hA, hfull⟩ := Matrix.exists_thin_qr_factorization hmn A
  have hQ_ortho : Qᵀ * Q = 1 := by
    simpa only [Matrix.isUnitaryCols_iff, Matrix.conjTranspose_eq_transpose_of_trivial] using hQ
  refine ⟨Q, R, hQ, hQ_ortho, hR_tri, hA, fun hcol ↦ ?_⟩
  have hrank : A.rank = n := by
    rw [Matrix.rank_eq_finrank_span_cols, ← Set.finrank,
      ← linearIndependent_iff_card_eq_finrank_span.mp hcol, Fintype.card_fin]
  have hpos := hfull hrank
  have hunit : IsUnit R := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_of_isUpperTriangular hR_tri, isUnit_iff_ne_zero]
    exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ (hpos j).ne'
  exact ⟨hunit, fun j ↦ (hpos j).ne'⟩

/-- **Full QR Decomposition** (Section 3.1.1, Part 2, repaired block form): every $m \times n$
real matrix $\mathbf{A}$ with $m \ge n$ factors as $\mathbf{A} = \mathbf{Q} \mathbf{R} =
\mathbf{Q} \begin{bmatrix} \mathbf{R}_0 \\ \mathbf{0} \end{bmatrix}$, where
$\mathbf{Q} \in \mathbb{R}^{m \times m}$ is orthogonal ($\mathbf{Q} \in O(m)$),
$\mathbf{R} \in \mathbb{R}^{m \times n}$ is upper trapezoidal, and
$\mathbf{R}_0 \in \mathbb{R}^{n \times n}$ is upper triangular; moreover, when $\mathbf{A}$ has
linearly independent columns, $\mathbf{R}$ has linearly independent columns and $\mathbf{R}_0$ is
nonsingular with nonzero diagonal. -/
theorem exists_full_qr {m n : ℕ} (hmn : n ≤ m) (A : Matrix (Fin m) (Fin n) ℝ) :
    ∃ (Q : Matrix (Fin m) (Fin m) ℝ) (R : Matrix (Fin m) (Fin n) ℝ)
      (R₀ : Matrix (Fin n) (Fin n) ℝ),
      Q ∈ Matrix.orthogonalGroup (Fin m) ℝ ∧
      R.IsUpperTrapezoidal ∧ R₀.IsUpperTriangular ∧
      R = blockPadRows hmn R₀ ∧ A = Q * R ∧
      (LinearIndependent ℝ A.col →
        LinearIndependent ℝ R.col ∧ IsUnit R₀ ∧ ∀ j : Fin n, R₀ j j ≠ 0) := by
  obtain ⟨Q, hQ_unitary, R, hR_trap, -, hA⟩ := Matrix.exists_qr_factorization A
  have hQ_orth : Q ∈ Matrix.orthogonalGroup (Fin m) ℝ := by
    rwa [Matrix.mem_orthogonalGroup_iff, ← Matrix.conjTranspose_eq_transpose_of_trivial,
      ← star_eq_conjTranspose, ← Matrix.mem_unitaryGroup_iff]
  let R₀ : Matrix (Fin n) (Fin n) ℝ := R.submatrix (Fin.castLE hmn) id
  have hR₀_tri : R₀.IsUpperTriangular := by
    intro i j hij
    exact Matrix.isUpperTrapezoidal_iff.mp hR_trap (Fin.castLE hmn i) j hij
  have hR_block : R = blockPadRows hmn R₀ := by
    ext i j
    by_cases hi : (i : ℕ) < n
    · simp [blockPadRows_apply_lt hmn R₀ hi j, R₀]
    · have hge : n ≤ (i : ℕ) := Nat.not_lt.mp hi
      rw [blockPadRows_apply_of_ge hmn R₀ hge j]
      exact Matrix.isUpperTrapezoidal_iff.mp hR_trap i j (lt_of_lt_of_le j.isLt hge)
  refine ⟨Q, R, R₀, hQ_orth, hR_trap, hR₀_tri, hR_block, hA, fun hcol ↦ ?_⟩
  have hQ_det : IsUnit Q.det := by
    have hmul := congrArg Matrix.det ((Matrix.mem_orthogonalGroup_iff (Fin m) ℝ).mp hQ_orth)
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at hmul
    exact isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul_eq_one hmul)
  have hA_rank : A.rank = n := by
    rw [Matrix.rank_eq_finrank_span_cols, ← Set.finrank,
      ← linearIndependent_iff_card_eq_finrank_span.mp hcol, Fintype.card_fin]
  have hR_rank : R.rank = n := by
    calc R.rank = (Q * R).rank := (Matrix.rank_mul_eq_right_of_isUnit_det Q R hQ_det).symm
      _ = A.rank := by rw [← hA]
      _ = n := hA_rank
  have hR_col : LinearIndependent ℝ R.col := by
    rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, Fintype.card_fin,
      ← Matrix.rank_eq_finrank_span_cols, hR_rank]
  have hR₀_col : LinearIndependent ℝ R₀.col := by
    rw [Fintype.linearIndependent_iff] at hR_col ⊢
    intro g hg
    apply hR_col g
    ext i
    by_cases hi : (i : ℕ) < n
    · have hi' := congrFun hg ⟨i.1, hi⟩
      simpa [R₀, Matrix.col_apply] using hi'
    · have hge : n ≤ (i : ℕ) := Nat.not_lt.mp hi
      simp only [Matrix.col_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      exact Finset.sum_eq_zero fun c _ ↦ by
        rw [Matrix.isUpperTrapezoidal_iff.mp hR_trap i c (lt_of_lt_of_le c.isLt hge), mul_zero]
  have hR₀_unit : IsUnit R₀ := Matrix.linearIndependent_col_iff_isUnit.mp hR₀_col
  have hR₀_diag : ∀ j : Fin n, R₀ j j ≠ 0 := by
    have hdet : R₀.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det R₀).mp hR₀_unit).ne_zero
    rw [Matrix.det_of_isUpperTriangular hR₀_tri] at hdet
    exact fun j ↦ Finset.prod_ne_zero_iff.mp hdet j (Finset.mem_univ j)
  exact ⟨hR_col, hR₀_unit, hR₀_diag⟩

/-- **Counterexample to the $m \times m$ block size in Section 3.1.1**: for $m = 2$, $n = 1$
($n \le m$), stacking an $m \times m$ upper-triangular matrix $\mathbf{R}_0$ above an
$(m - n) \times m$ zero block produces an $(m + (m - n)) \times m = 3 \times 2$ block matrix,
whose row and column dimensions cannot match $m \times n = 2 \times 1$ (nor can a square
$2 \times 2$ product $\mathbf{Q} \mathbf{R}_0$ represent a $2 \times 1$ matrix). -/
theorem full_qr_m_by_m_block_counterexample :
    let m := 2
    let n := 1
    n ≤ m ∧
      (∀ (_R₀ : Matrix (Fin m) (Fin m) ℝ) (_Z : Matrix (Fin (m - n)) (Fin m) ℝ),
        m + (m - n) ≠ m ∧ m ≠ n) ∧
      (∀ (_R₀ : Matrix (Fin m) (Fin m) ℝ) (_Z : Matrix (Fin (m - n)) (Fin n) ℝ),
        m + (m - n) ≠ m) := by
  dsimp only
  exact ⟨by omega, fun _ _ ↦ ⟨by omega, by omega⟩, fun _ _ ↦ by omega⟩

/-- **Reduced LQ Decomposition** (Section 3.1.4): every $m \times n$ real matrix $\mathbf{B}$
with $n \ge m$ factors as $\mathbf{B} = \mathbf{L} \mathbf{Q}$, where
$\mathbf{L} \in \mathbb{R}^{m \times m}$ is lower triangular and
$\mathbf{Q} \in \mathbb{R}^{m \times n}$ has orthonormal rows ($\mathbf{Q} \mathbf{Q}^\top =
\mathbf{I}_m$); moreover, when $\mathbf{B}$ has linearly independent rows, $\mathbf{L}$ is
nonsingular with nonzero diagonal. -/
theorem exists_reduced_lq {m n : ℕ} (hmn : m ≤ n) (B : Matrix (Fin m) (Fin n) ℝ) :
    ∃ (L : Matrix (Fin m) (Fin m) ℝ) (Q : Matrix (Fin m) (Fin n) ℝ),
      L.IsLowerTriangular ∧ Qᵀ.IsUnitaryCols ∧ Q * Qᵀ = 1 ∧ B = L * Q ∧
      (LinearIndependent ℝ B.row → IsUnit L ∧ ∀ i : Fin m, L i i ≠ 0) := by
  obtain ⟨Q₀, R₀, hQ₀, hQ₀_ortho, hR₀_tri, hBT, hfull⟩ := exists_reduced_qr hmn Bᵀ
  refine ⟨R₀ᵀ, Q₀ᵀ, hR₀_tri.transpose, ?_, ?_, ?_, fun hrow ↦ ?_⟩
  · simpa only [transpose_transpose] using hQ₀
  · simpa only [transpose_transpose] using hQ₀_ortho
  · calc B = Bᵀᵀ := (transpose_transpose B).symm
      _ = (Q₀ * R₀)ᵀ := by rw [hBT]
      _ = R₀ᵀ * Q₀ᵀ := transpose_mul Q₀ R₀
  · obtain ⟨hR₀_unit, hR₀_diag⟩ := hfull hrow
    have hL_unit : IsUnit R₀ᵀ := (Matrix.isUnit_iff_isUnit_det R₀ᵀ).mpr
      (by simpa [Matrix.det_transpose] using (Matrix.isUnit_iff_isUnit_det R₀).mp hR₀_unit)
    exact ⟨hL_unit, fun i ↦ hR₀_diag i⟩

/-- **Full LQ Decomposition** (Section 3.1.4): every $m \times n$ real matrix $\mathbf{B}$ with
$n \ge m$ factors as $\mathbf{B} = \mathbf{L} \mathbf{Q} =
\begin{bmatrix} \mathbf{L}_0 & \mathbf{0} \end{bmatrix} \mathbf{Q}$, where
$\mathbf{Q} \in \mathbb{R}^{n \times n}$ is orthogonal ($\mathbf{Q} \in O(n)$),
$\mathbf{L} \in \mathbb{R}^{m \times n}$ has upper-trapezoidal transpose, and
$\mathbf{L}_0 \in \mathbb{R}^{m \times m}$ is lower triangular; moreover, when $\mathbf{B}$ has
linearly independent rows, $\mathbf{L}$ has linearly independent rows and $\mathbf{L}_0$ is
nonsingular with nonzero diagonal. -/
theorem exists_full_lq {m n : ℕ} (hmn : m ≤ n) (B : Matrix (Fin m) (Fin n) ℝ) :
    ∃ (L : Matrix (Fin m) (Fin n) ℝ) (L₀ : Matrix (Fin m) (Fin m) ℝ)
      (Q : Matrix (Fin n) (Fin n) ℝ),
      Lᵀ.IsUpperTrapezoidal ∧ L₀.IsLowerTriangular ∧
      L = blockPadCols hmn L₀ ∧ Q ∈ Matrix.orthogonalGroup (Fin n) ℝ ∧ B = L * Q ∧
      (LinearIndependent ℝ B.row →
        LinearIndependent ℝ L.row ∧ IsUnit L₀ ∧ ∀ i : Fin m, L₀ i i ≠ 0) := by
  obtain ⟨Q₀, R, R₀, hQ₀_orth, hR_trap, hR₀_tri, hR_block, hBT, hfull⟩ := exists_full_qr hmn Bᵀ
  have hQ_orth : Q₀ᵀ ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff, transpose_transpose]
    exact (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hQ₀_orth
  refine ⟨Rᵀ, R₀ᵀ, Q₀ᵀ, ?_, hR₀_tri.transpose, ?_, hQ_orth, ?_, fun hrow ↦ ?_⟩
  · simpa only [transpose_transpose] using hR_trap
  · rw [hR_block, blockPadRows_transpose]
  · calc B = Bᵀᵀ := (transpose_transpose B).symm
      _ = (Q₀ * R)ᵀ := by rw [hBT]
      _ = Rᵀ * Q₀ᵀ := transpose_mul Q₀ R
  · obtain ⟨hR_col, hR₀_unit, hR₀_diag⟩ := hfull hrow
    have hL₀_unit : IsUnit R₀ᵀ := (Matrix.isUnit_iff_isUnit_det R₀ᵀ).mpr
      (by simpa [Matrix.det_transpose] using (Matrix.isUnit_iff_isUnit_det R₀).mp hR₀_unit)
    exact ⟨hR_col, hL₀_unit, fun i ↦ hR₀_diag i⟩

end QRAndLQ

end Papers.arxiv_2112_06638
