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

public import PaperLib.NumericalAnalysis.LinearAlgebra.RandomizedSketching

import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Normed

/-!
# Strictly Diagonally Dominant Matrices: Neumann Inverses, Varah Bounds, and Diagonal Rescaling

This module formalizes Appendix A.2 (*About Strictly Diagonally Dominant matrices*) of Monica
Dessole and Fabio Marcuzzi, *"Deviation Maximization for Rank-Revealing QR Factorizations"*
(`arXiv:2106.03138v1`) under standard Lean axioms inside `namespace Papers.arxiv_2106_03138`,
providing the matrix-analytic results on strict diagonal dominance used in Section 2 and
throughout the paper:

1. **Varah's `ℓ_∞` inverse operator-norm bound**: for `A : Matrix n n ℝ` with uniform positive row
   dominance margin `0 < α ≤ A.rowDomMargin i`, `A` is invertible with `‖A⁻¹‖_∞ ≤ 1 / α`
   (`linfty_opNorm_inv_le_of_pos_le_rowDomMargin`, `linfty_opNorm_inv_le_inv_inf'_rowDomMargin`),
   attained with equality at `A = 1` (`linfty_opNorm_inv_one_eq_inv_margin`).
2. **Neumann-series inverse diagonal dominance (Radons 2016)**: for `S : Matrix n n ℝ` with
   `‖S‖_∞ < 1 / 2`, `1 - S` is invertible with convergent Neumann series
   `(1 - S)⁻¹ = ∑' k : ℕ, S ^ k`, strictly positive diagonal entries, and strict row diagonal
   dominance (`isUnit_and_pos_diag_and_isStrictlyRowDiagDominant_inv_one_sub`), extending to
   positively scaled perturbations `α • (1 - S)` for `0 < α`
   (`isUnit_and_pos_diag_and_isStrictlyRowDiagDominant_inv_smul_one_sub`).
3. **Varah's two-sided Euclidean `2`-norm bound and symmetric minimum-singular-value bound**:
   under both strict row and column diagonal dominance with row margin `α` and column margin `β`,
   `Real.sqrt (α * β) ≤ A.minSingularValue` and `‖A⁻¹‖_2 ≤ 1 / Real.sqrt (α * β)`
   (`sqrt_rowDomMargin_mul_colDomMargin_le_minSingularValue`,
   `l2_opNorm_inv_le_inv_sqrt_rowDomMargin_mul_colDomMargin`). Specializing to symmetric matrices
   repairs the minimum-singular-value lower bound `α ≤ A.minSingularValue` and `‖A⁻¹‖_2 ≤ 1 / α`
   (`rowDomMargin_le_minSingularValue_of_isSymm`,
   `le_minSingularValue_of_isSymm_of_le_rowDomMargin`,
   `l2_opNorm_inv_le_inv_rowDomMargin_of_isSymm`), complemented by an explicit `2 × 2` asymmetric
   counterexample (`counterexample_row_sdd_minSingularValue_lt_margin`).
4. **Feingold–Varga / Varah block diagonal dominance**: on sigma-indexed block matrices
   `sigmaBlockMatrix B` with invertible diagonal blocks `B i i` and positive block dominance margin
   `α = inf_i (‖(B i i)⁻¹‖_∞⁻¹ - ∑_{j ≠ i} ‖B i j‖_∞) > 0`, `sigmaBlockMatrix B` is invertible with
   `‖(sigmaBlockMatrix B)⁻¹‖_∞ ≤ 1 / α` (`isUnit_and_linfty_opNorm_inv_le_of_blockDiagDominant`),
   complemented by a block-diagonal counterexample to the uninverted `‖B i i‖_∞⁻¹` expression
   (`counterexample_block_sdd_uninverted_norm`).
5. **Symmetric diagonal rescaling of strictly diagonally dominant matrices**: via the normalized
   row dominance gap `normalizedRowDomGap`, if `A` is strictly row diagonally dominant and
   `d : n → ℝ` satisfies `τ * sup_j |d j| ≤ |d i|` (`0 < τ`), then `diagonal d * A * diagonal d`
   satisfies the quantitative row-margin lower bound
   `dBar ^ 2 * |A i i| * (normalizedRowDomGap A + τ ^ 2 - 1) ≤
     (diagonal d * A * diagonal d).rowDomMargin i`
   (`rowDomMargin_diagonal_mul_diagonal_ge`) and remains strictly row diagonally dominant whenever
   `0 < dBar` and `1 - τ ^ 2 < normalizedRowDomGap A`
   (`isStrictlyRowDiagDominant_diagonal_mul_diagonal`).

## Main declarations

- `linfty_opNorm_inv_le_of_pos_le_rowDomMargin`, `linfty_opNorm_inv_le_inv_inf'_rowDomMargin`,
  `linfty_opNorm_inv_one_eq_inv_margin`.
- `isUnit_one_sub_of_linfty_opNorm_lt_half`, `summable_pow_of_linfty_opNorm_lt_half`,
  `inv_one_sub_eq_tsum_pow`, `pos_diag_inv_one_sub_of_linfty_opNorm_lt_half`,
  `isStrictlyRowDiagDominant_inv_one_sub_of_linfty_opNorm_lt_half`,
  `isUnit_and_pos_diag_and_isStrictlyRowDiagDominant_inv_one_sub`,
  `isUnit_and_pos_diag_and_isStrictlyRowDiagDominant_inv_smul_one_sub`.
- `sqrt_rowDomMargin_mul_colDomMargin_le_minSingularValue`,
  `l2_opNorm_inv_le_inv_sqrt_rowDomMargin_mul_colDomMargin`,
  `le_minSingularValue_of_isSymm_of_le_rowDomMargin`,
  `rowDomMargin_le_minSingularValue_of_isSymm`,
  `l2_opNorm_inv_le_inv_rowDomMargin_of_isSymm`,
  `l2_opNorm_inv_and_minSingularValue_one_eq_margin`,
  `asymmRowSDDWitness`, `counterexample_row_sdd_minSingularValue_lt_margin`.
- `sigmaBlockMatrix`, `isUnit_and_linfty_opNorm_inv_le_of_blockDiagDominant`,
  `counterexample_block_sdd_uninverted_norm`.
- `normalizedRowDomGap`, `normalizedRowDomGap_pos_of_isStrictlyRowDiagDominant`,
  `normalizedRowDomGap_eq_inf'_rowDomMargin_of_diag_one`,
  `rowDomMargin_diagonal_mul_diagonal_ge`, `isStrictlyRowDiagDominant_diagonal_mul_diagonal`.

## Source correspondence

Anchored to Appendix A.2 (lines 976–1067) of `arXiv:2106.03138v1`
(`Deviation_Maximization_for_Rank-Revealing_QR_Factorizations.tex`):

- Lemma 4 (`\label{lem:inverse_SDD}`, eq. `\label{eq:neumann_series}`, lines 983–1017):
  `isUnit_one_sub_of_linfty_opNorm_lt_half`, `summable_pow_of_linfty_opNorm_lt_half`,
  `inv_one_sub_eq_tsum_pow`, `pos_diag_inv_one_sub_of_linfty_opNorm_lt_half`,
  `isStrictlyRowDiagDominant_inv_one_sub_of_linfty_opNorm_lt_half`,
  `isUnit_and_pos_diag_and_isStrictlyRowDiagDominant_inv_one_sub`.
- Corollary 3 (`\label{cor:inverse_SDD}`, lines 1018–1023):
  `isUnit_and_pos_diag_and_isStrictlyRowDiagDominant_inv_smul_one_sub`.
- Varah bounds and eq. (19) (`\label{eq:bound_sigma_min_SDD}`, lines 1024–1033):
  `linfty_opNorm_inv_le_of_pos_le_rowDomMargin`, `linfty_opNorm_inv_le_inv_inf'_rowDomMargin`,
  `linfty_opNorm_inv_one_eq_inv_margin`,
  `sqrt_rowDomMargin_mul_colDomMargin_le_minSingularValue`,
  `l2_opNorm_inv_le_inv_sqrt_rowDomMargin_mul_colDomMargin`,
  `le_minSingularValue_of_isSymm_of_le_rowDomMargin`,
  `rowDomMargin_le_minSingularValue_of_isSymm`,
  `l2_opNorm_inv_le_inv_rowDomMargin_of_isSymm`,
  `l2_opNorm_inv_and_minSingularValue_one_eq_margin`,
  `asymmRowSDDWitness`, `counterexample_row_sdd_minSingularValue_lt_margin`.
- Block diagonal dominance bound (lines 1034–1041):
  `sigmaBlockMatrix`, `sigmaBlockMatrix_def`, `sigmaBlockMatrix_apply`,
  `isUnit_and_linfty_opNorm_inv_le_of_blockDiagDominant`,
  `counterexample_block_sdd_uninverted_norm`.
- Lemma 5 (`\label{lem:SDD_rescaled_matrix}`, lines 1043–1066):
  `normalizedRowDomGap`, `normalizedRowDomGap_def`, `normalizedRowDomGap_eq_inf'`,
  `normalizedRowDomGap_pos_of_isStrictlyRowDiagDominant`,
  `normalizedRowDomGap_eq_inf'_rowDomMargin_of_diag_one`,
  `rowDomMargin_diagonal_mul_diagonal_ge`, `isStrictlyRowDiagDominant_diagonal_mul_diagonal`.

## Formalization Notes

Two statement discrepancies in Appendix A.2 of `arXiv:2106.03138v1` are recorded and repaired:

1. **Appendix A.2, eq. (19) (`\label{eq:bound_sigma_min_SDD}`, lines 1024–1029)**: Under the paper's
   standing notation (`\Vert \cdot \Vert = \Vert \cdot \Vert_2`, line 86), eq. (19) states that row
   strict diagonal dominance with $\alpha = \min_i (|a_{ii}| - \sum_{j \neq i} |a_{ij}|) > 0$
   implies $\Vert A^{-1} \Vert < 1 / \alpha$ and $\sigma_{\min}(A) > \alpha$. In Varah (1975,
   Theorem 1), row strict diagonal dominance alone bounds the $\ell_\infty$ operator norm
   non-strictly via $\Vert A^{-1} \Vert_\infty \le 1 / \alpha$ (equality holds at $A = I_2$,
   `linfty_opNorm_inv_one_eq_inv_margin`), whereas the Euclidean $2$-norm inequality
   $\sigma_{\min}(A) \ge \alpha$ does not hold for general asymmetric row-strictly diagonally
   dominant matrices: $A = \begin{pmatrix} 1 & 0 \\ 1 & 2 \end{pmatrix}$ satisfies row strict
   diagonal dominance with $\alpha = 1$, yet $\sigma_{\min}(A) < 1$ and $\Vert A^{-1} \Vert_2 > 1$
   (`counterexample_row_sdd_minSingularValue_lt_margin`). When $A$ is symmetric (as is the
   Gram matrix $C^T C = D \Theta D$ in Lemma 1 `\label{lem:tau_gamma}` where eq. (19) is applied),
   row and column margins coincide, so Varah's two-sided bound yields the sharp non-strict
   inequalities $\sigma_{\min}(A) \ge \alpha$ and $\Vert A^{-1} \Vert_2 \le 1 / \alpha$
   (`rowDomMargin_le_minSingularValue_of_isSymm`, `l2_opNorm_inv_le_inv_rowDomMargin_of_isSymm`,
   with equality at $A = I_2$ in `l2_opNorm_inv_and_minSingularValue_one_eq_margin`).
2. **Appendix A.2, block diagonal dominance display (lines 1034–1041)**: Lines 1036–1040 write the
   block dominance margin using
   $\Vert A_{ii} \Vert_\infty^{-1} - \sum_{j \neq i} \Vert A_{ij} \Vert_\infty$
   and strict inequality $\Vert A^{-1} \Vert_\infty < 1 / \alpha$. In Feingold–Varga (1962) and
   Varah (1975, Section 3), the diagonal term is $\Vert A_{ii}^{-1} \Vert_\infty^{-1}$ (requiring
   invertible diagonal blocks $A_{ii}$) and the inverse bound is non-strict
   $\Vert A^{-1} \Vert_\infty \le 1 / \alpha$. For the block-diagonal matrix with diagonal blocks
   $\mathrm{diag}(1, 1/10)$, $\Vert A_{ii} \Vert_\infty^{-1} = 1$ gives uninverted margin $1$, yet
   $\Vert A^{-1} \Vert_\infty = 10 > 1$ (`counterexample_block_sdd_uninverted_norm`). The repaired
   Feingold–Varga / Varah bound is proved in
   `isUnit_and_linfty_opNorm_inv_le_of_blockDiagDominant`.
-/

public section

namespace Papers.arxiv_2106_03138

open Matrix

/-! ### Varah's `ℓ_∞` inverse operator-norm bound and entrywise inverse row/column sums -/

section VarahLinfty

open scoped Matrix.Norms.Operator

private lemma sum_norm_row_le_linfty_opNorm {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℝ) (i : m) :
    ∑ j : n, ‖M i j‖ ≤ ‖M‖ := by
  have hnn : (∑ j : n, ‖M i j‖₊) ≤ ‖M‖₊ := by
    rw [linfty_opNNNorm_def]
    exact Finset.le_sup (f := fun r : m ↦ ∑ j : n, ‖M r j‖₊) (Finset.mem_univ i)
  have hreal : ((∑ j : n, ‖M i j‖₊ : NNReal) : ℝ) ≤ (‖M‖₊ : ℝ) := NNReal.coe_le_coe.mpr hnn
  simpa only [NNReal.coe_sum, coe_nnNorm] using hreal

section Fintype

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Varah's `ℓ_∞` inverse operator-norm bound**: if `0 < α` and every row diagonal-dominance
margin of `A : Matrix n n ℝ` is at least `α`, then `A` is a unit and `‖A⁻¹‖ ≤ 1 / α` in the `ℓ_∞`
operator norm. -/
theorem linfty_opNorm_inv_le_of_pos_le_rowDomMargin {A : Matrix n n ℝ} {α : ℝ}
    (hα : 0 < α) (hA : ∀ i, α ≤ A.rowDomMargin i) :
    IsUnit A ∧ ‖A⁻¹‖ ≤ 1 / α := by
  refine ⟨isUnit_of_pos_le_rowDomMargin hα hA, ?_⟩
  rw [linfty_opNorm_eq_opNorm, one_div]
  refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hα.le) fun y ↦ ?_
  exact norm_inv_mulVec_le_of_pos_le_rowDomMargin hα hA y

private lemma inf'_rowDomMargin_pos [Nonempty n] {A : Matrix n n ℝ}
    (hA : A.IsStrictlyRowDiagDominant) :
    0 < Finset.univ.inf' Finset.univ_nonempty A.rowDomMargin := by
  rw [Finset.lt_inf'_iff]
  exact fun i _ ↦ isStrictlyRowDiagDominant_iff_rowDomMargin_pos.mp hA i

/-- **Varah's `ℓ_∞` inverse bound at the minimum row margin**: on a nonempty finite index type `n`,
every strictly row diagonally dominant matrix `A : Matrix n n ℝ` has positive minimum row margin
`α = inf_i A.rowDomMargin i > 0`, is a unit, and satisfies `‖A⁻¹‖ ≤ 1 / α` in the `ℓ_∞` operator
norm. -/
theorem linfty_opNorm_inv_le_inv_inf'_rowDomMargin [Nonempty n] {A : Matrix n n ℝ}
    (hA : A.IsStrictlyRowDiagDominant) :
    let α := Finset.univ.inf' Finset.univ_nonempty A.rowDomMargin
    0 < α ∧ IsUnit A ∧ ‖A⁻¹‖ ≤ 1 / α := by
  dsimp only
  have hα := inf'_rowDomMargin_pos hA
  exact ⟨hα, linfty_opNorm_inv_le_of_pos_le_rowDomMargin hα fun i ↦
    Finset.inf'_le _ (Finset.mem_univ i)⟩

private lemma sum_abs_inv_row_le_of_pos_le_rowDomMargin {A : Matrix n n ℝ} {α : ℝ}
    (hα : 0 < α) (hA : ∀ i, α ≤ A.rowDomMargin i) (i : n) :
    ∑ j : n, |A⁻¹ i j| ≤ α⁻¹ := by
  have hinv := (linfty_opNorm_inv_le_of_pos_le_rowDomMargin hα hA).2
  simpa only [Real.norm_eq_abs, one_div] using (sum_norm_row_le_linfty_opNorm A⁻¹ i).trans hinv

private lemma sum_abs_inv_col_le_of_pos_le_transpose_rowDomMargin {A : Matrix n n ℝ} {β : ℝ}
    (hβ : 0 < β) (hA : ∀ j, β ≤ Aᵀ.rowDomMargin j) (j : n) :
    ∑ i : n, |A⁻¹ i j| ≤ β⁻¹ := by
  have h := sum_abs_inv_row_le_of_pos_le_rowDomMargin hβ hA j
  simpa only [← transpose_nonsing_inv, transpose_apply] using h

end Fintype

/-- **Sharpness of `≤ 1 / α` in Varah's `ℓ_∞` bound**: for `A = (1 : Matrix (Fin 2) (Fin 2) ℝ)`,
`A` is strictly row diagonally dominant with minimum row margin `α = 1` and `‖A⁻¹‖ = 1 = 1 / α`, so
strict inequality `< 1 / α` does not hold. -/
theorem linfty_opNorm_inv_one_eq_inv_margin :
    let A : Matrix (Fin 2) (Fin 2) ℝ := 1
    let α : ℝ := Finset.univ.inf' Finset.univ_nonempty A.rowDomMargin
    A.IsStrictlyRowDiagDominant ∧ α = 1 ∧ ‖A⁻¹‖ = 1 ∧ ‖A⁻¹‖ = 1 / α := by
  dsimp only
  set A : Matrix (Fin 2) (Fin 2) ℝ := 1
  have hdiag : A = diagonal 1 := diagonal_one.symm
  have hSDD : A.IsStrictlyRowDiagDominant :=
    hdiag ▸ (isStrictlyRowDiagDominant_diagonal_iff _).mpr fun _ ↦ one_ne_zero
  have hmargin : A.rowDomMargin = fun _ ↦ 1 :=
    funext fun i ↦ by rw [hdiag, rowDomMargin_diagonal, Pi.one_apply, norm_one]
  have hα : Finset.univ.inf' Finset.univ_nonempty A.rowDomMargin = 1 := by
    rw [hmargin, Finset.inf'_const]
  have hnorm : ‖A⁻¹‖ = 1 := by rw [show A⁻¹ = (1 : Matrix (Fin 2) (Fin 2) ℝ) from inv_one, norm_one]
  exact ⟨hSDD, hα, hnorm, by rw [hnorm, hα, div_one]⟩

end VarahLinfty

/-! ### Radons's Neumann-series inverse strict diagonal dominance -/

section NeumannInverseSDD

open scoped Matrix.Norms.Operator

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- If `S : Matrix n n ℝ` satisfies `‖S‖ < 1 / 2` in the `ℓ_∞` operator norm, then `1 - S` is a
unit. -/
theorem isUnit_one_sub_of_linfty_opNorm_lt_half {S : Matrix n n ℝ} (hS : ‖S‖ < 1 / 2) :
    IsUnit (1 - S) :=
  isUnit_one_sub_of_norm_lt_one (by linarith)

/-- If `S : Matrix n n ℝ` satisfies `‖S‖ < 1 / 2` in the `ℓ_∞` operator norm, then the geometric
Neumann series `fun k : ℕ ↦ S ^ k` is summable. -/
theorem summable_pow_of_linfty_opNorm_lt_half {S : Matrix n n ℝ} (hS : ‖S‖ < 1 / 2) :
    Summable fun k : ℕ ↦ S ^ k :=
  summable_geometric_of_norm_lt_one (by linarith)

/-- **Neumann series representation**: if `S : Matrix n n ℝ` satisfies `‖S‖ < 1 / 2` in the `ℓ_∞`
operator norm, then `(1 - S)⁻¹ = ∑' k : ℕ, S ^ k`. -/
theorem inv_one_sub_eq_tsum_pow {S : Matrix n n ℝ} (hS : ‖S‖ < 1 / 2) :
    (1 - S)⁻¹ = ∑' k : ℕ, S ^ k :=
  Matrix.inv_eq_right_inv (mul_neg_geom_series S (by linarith))

private lemma linfty_opNorm_inv_one_sub_sub_one_lt_one {S : Matrix n n ℝ} (hS : ‖S‖ < 1 / 2) :
    ‖(1 - S)⁻¹ - 1‖ < 1 := by
  have h1S_pos : 0 < 1 - ‖S‖ := by linarith
  have hmargin : ∀ i : n, 1 - ‖S‖ ≤ (1 - S).rowDomMargin i := fun i ↦ by
    have hrow : ‖S i i‖ + S.offDiagRowSum i ≤ ‖S‖ := by
      rw [offDiagRowSum_def,
        Finset.add_sum_erase Finset.univ (fun j ↦ ‖S i j‖) (Finset.mem_univ i)]
      exact sum_norm_row_le_linfty_opNorm S i
    have hoff : (1 - S).offDiagRowSum i = S.offDiagRowSum i := by
      rw [offDiagRowSum_def, offDiagRowSum_def]
      exact Finset.sum_congr rfl fun j hj ↦ by simp [one_apply_ne (Finset.mem_erase.mp hj).1.symm]
    have hdiag : 1 - ‖S i i‖ ≤ ‖(1 - S) i i‖ := by
      have htri : (1 : ℝ) ≤ ‖1 - S i i‖ + ‖S i i‖ := by simpa using norm_add_le (1 - S i i) (S i i)
      simpa [sub_apply] using sub_le_iff_le_add.mpr htri
    rw [rowDomMargin_def, hoff]; linarith
  obtain ⟨hu, hinv_le⟩ := linfty_opNorm_inv_le_of_pos_le_rowDomMargin h1S_pos hmargin
  have hdet : IsUnit (1 - S).det := (1 - S).isUnit_iff_isUnit_det.mp hu
  have hT_eq : (1 - S)⁻¹ - 1 = S * (1 - S)⁻¹ := by
    have hmul : (1 - S) * (1 - S)⁻¹ = 1 := mul_nonsing_inv (1 - S) hdet
    rw [sub_mul, one_mul, sub_eq_iff_eq_add] at hmul
    conv_lhs => rw [hmul]
    exact add_sub_cancel_left 1 (S * (1 - S)⁻¹)
  calc
    ‖(1 - S)⁻¹ - 1‖ = ‖S * (1 - S)⁻¹‖ := congr_arg norm hT_eq
    _ ≤ ‖S‖ * ‖(1 - S)⁻¹‖ := linfty_opNorm_mul S (1 - S)⁻¹
    _ ≤ ‖S‖ * (1 / (1 - ‖S‖)) := mul_le_mul_of_nonneg_left hinv_le (norm_nonneg S)
    _ = ‖S‖ / (1 - ‖S‖) := mul_one_div ‖S‖ (1 - ‖S‖)
    _ < 1 := (div_lt_one h1S_pos).mpr (by linarith)

/-- If `S : Matrix n n ℝ` satisfies `‖S‖ < 1 / 2` in the `ℓ_∞` operator norm, then every diagonal
entry of `(1 - S)⁻¹` is strictly positive. -/
theorem pos_diag_inv_one_sub_of_linfty_opNorm_lt_half {S : Matrix n n ℝ} (hS : ‖S‖ < 1 / 2)
    (i : n) : 0 < (1 - S)⁻¹ i i := by
  let T : Matrix n n ℝ := (1 - S)⁻¹ - 1
  have hTi : |T i i| < 1 := by
    simpa only [Real.norm_eq_abs] using (norm_apply_le_linfty_opNorm T i i).trans_lt
      (linfty_opNorm_inv_one_sub_sub_one_lt_one hS)
  have hentry : (1 - S)⁻¹ i i = 1 + T i i := by simp [T]
  linarith [(abs_lt.mp hTi).1]

/-- **Radons's inverse strict diagonal dominance**: if `S : Matrix n n ℝ` satisfies `‖S‖ < 1 / 2`
in the `ℓ_∞` operator norm, then `(1 - S)⁻¹` is strictly row diagonally dominant. -/
theorem isStrictlyRowDiagDominant_inv_one_sub_of_linfty_opNorm_lt_half {S : Matrix n n ℝ}
    (hS : ‖S‖ < 1 / 2) : ((1 - S)⁻¹).IsStrictlyRowDiagDominant := fun i ↦ by
  let T : Matrix n n ℝ := (1 - S)⁻¹ - 1
  have hT_lt : ‖T‖ < 1 := linfty_opNorm_inv_one_sub_sub_one_lt_one hS
  have hrow : |T i i| + T.offDiagRowSum i < 1 := by
    have hsum : ‖T i i‖ + T.offDiagRowSum i = ∑ j : n, ‖T i j‖ := by
      rw [offDiagRowSum_def]
      exact Finset.add_sum_erase Finset.univ (fun j ↦ ‖T i j‖) (Finset.mem_univ i)
    simpa only [Real.norm_eq_abs] using (hsum ▸ sum_norm_row_le_linfty_opNorm T i).trans_lt hT_lt
  have hoff : ((1 - S)⁻¹).offDiagRowSum i = T.offDiagRowSum i := by
    rw [offDiagRowSum_def, offDiagRowSum_def]
    exact Finset.sum_congr rfl fun j hj ↦ by
      simp [T, one_apply_ne (Finset.mem_erase.mp hj).1.symm]
  have hdiag : ‖(1 - S)⁻¹ i i‖ = 1 + T i i := by
    rw [Real.norm_eq_abs, abs_of_pos (pos_diag_inv_one_sub_of_linfty_opNorm_lt_half hS i)]; simp [T]
  rw [hoff, hdiag]; linarith [neg_abs_le (T i i)]

/-- **Combined Neumann-inverse theorem**: for `S : Matrix n n ℝ` with `‖S‖ < 1 / 2` in the `ℓ_∞`
operator norm, `1 - S` is a unit and `(1 - S)⁻¹` has strictly positive diagonal entries and is
strictly row diagonally dominant. -/
theorem isUnit_and_pos_diag_and_isStrictlyRowDiagDominant_inv_one_sub {S : Matrix n n ℝ}
    (hS : ‖S‖ < 1 / 2) :
    IsUnit (1 - S) ∧ (∀ i : n, 0 < (1 - S)⁻¹ i i) ∧ ((1 - S)⁻¹).IsStrictlyRowDiagDominant :=
  ⟨isUnit_one_sub_of_linfty_opNorm_lt_half hS,
    pos_diag_inv_one_sub_of_linfty_opNorm_lt_half hS,
    isStrictlyRowDiagDominant_inv_one_sub_of_linfty_opNorm_lt_half hS⟩

/-- **Positively scaled Neumann-inverse corollary**: for `0 < α` and `S : Matrix n n ℝ` with
`‖S‖ < 1 / 2` in the `ℓ_∞` operator norm, `α • (1 - S)` is a unit whose inverse has strictly
positive diagonal entries and is strictly row diagonally dominant. -/
theorem isUnit_and_pos_diag_and_isStrictlyRowDiagDominant_inv_smul_one_sub
    {S : Matrix n n ℝ} {α : ℝ} (hα : 0 < α) (hS : ‖S‖ < 1 / 2) :
    IsUnit (α • (1 - S)) ∧ (∀ i : n, 0 < (α • (1 - S))⁻¹ i i) ∧
      ((α • (1 - S))⁻¹).IsStrictlyRowDiagDominant := by
  obtain ⟨hu, hpos, hSDD⟩ := isUnit_and_pos_diag_and_isStrictlyRowDiagDominant_inv_one_sub hS
  have hdet : IsUnit (1 - S).det := (1 - S).isUnit_iff_isUnit_det.mp hu
  have hmul : (α • (1 - S)) * (α⁻¹ • (1 - S)⁻¹) = 1 := by
    rw [smul_mul_smul_comm, mul_inv_cancel₀ hα.ne', mul_nonsing_inv (1 - S) hdet, one_smul]
  have huA : IsUnit (α • (1 - S)) := by
    refine (α • (1 - S)).isUnit_iff_isUnit_det.mpr (Ne.isUnit fun h0 ↦ ?_)
    have hdet1 : (α • (1 - S)).det * (α⁻¹ • (1 - S)⁻¹).det = 1 := by
      rw [← det_mul, hmul, det_one]
    rw [h0, zero_mul] at hdet1; exact zero_ne_one hdet1
  have hinv_eq : (α • (1 - S))⁻¹ = α⁻¹ • (1 - S)⁻¹ := Matrix.inv_eq_right_inv hmul
  have hdiag_eq : α⁻¹ • (1 - S)⁻¹ = diagonal (fun _ : n ↦ α⁻¹) * (1 - S)⁻¹ := by ext i j; simp
  refine ⟨huA, fun i ↦ ?_, ?_⟩
  · rw [hinv_eq]; change 0 < α⁻¹ * (1 - S)⁻¹ i i; exact mul_pos (inv_pos.mpr hα) (hpos i)
  · rw [hinv_eq, hdiag_eq]; exact hSDD.diagonal_mul fun _ ↦ inv_ne_zero hα.ne'

end NeumannInverseSDD

/-! ### Varah's two-sided `2`-norm bound and symmetric eq. (19) repair -/

section VarahL2AndSymmRepair

open scoped Matrix.Norms.L2Operator

section Fintype

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma norm_inv_toEuclideanLin_le_of_pos_le_margins {A : Matrix n n ℝ} {α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hRow : ∀ i, α ≤ A.rowDomMargin i)
    (hCol : ∀ j, β ≤ Aᵀ.rowDomMargin j) (v : EuclideanSpace ℝ n) :
    ‖A⁻¹.toEuclideanLin v‖ ≤ (Real.sqrt (α * β))⁻¹ * ‖v‖ := by
  let B : Matrix n n ℝ := A⁻¹
  have hrow_sum : ∀ i : n, ∑ j : n, |B i j| ≤ α⁻¹ :=
    sum_abs_inv_row_le_of_pos_le_rowDomMargin hα hRow
  have hcol_sum : ∀ j : n, ∑ i : n, |B i j| ≤ β⁻¹ :=
    sum_abs_inv_col_le_of_pos_le_transpose_rowDomMargin hβ hCol
  have hpoint : ∀ i : n, ((B *ᵥ v.ofLp) i) ^ 2 ≤ α⁻¹ * ∑ j : n, |B i j| * (v.ofLp j) ^ 2 := by
    intro i
    have htri : |∑ j : n, B i j * v.ofLp j| ≤ ∑ j : n, |B i j| * |v.ofLp j| := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      simp_rw [abs_mul]
      exact le_rfl
    have hsq1 : (∑ j : n, B i j * v.ofLp j) ^ 2 ≤ (∑ j : n, |B i j| * |v.ofLp j|) ^ 2 := by
      rw [← sq_abs (∑ j : n, B i j * v.ofLp j)]
      exact pow_le_pow_left₀ (abs_nonneg _) htri 2
    have hcs : (∑ j : n, |B i j| * |v.ofLp j|) ^ 2 ≤
        (∑ j : n, |B i j|) * ∑ j : n, |B i j| * (v.ofLp j) ^ 2 :=
      Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
        (fun j _ ↦ abs_nonneg _)
        (fun j _ ↦ mul_nonneg (abs_nonneg _) (sq_nonneg _))
        (fun j _ ↦ by rw [mul_pow, sq_abs (v.ofLp j), sq |B i j|, mul_assoc])
    calc
      ((B *ᵥ v.ofLp) i) ^ 2 = (∑ j : n, B i j * v.ofLp j) ^ 2 := rfl
      _ ≤ (∑ j : n, |B i j|) * ∑ j : n, |B i j| * (v.ofLp j) ^ 2 := hsq1.trans hcs
      _ ≤ α⁻¹ * ∑ j : n, |B i j| * (v.ofLp j) ^ 2 :=
        mul_le_mul_of_nonneg_right (hrow_sum i)
          (Finset.sum_nonneg fun j _ ↦ mul_nonneg (abs_nonneg _) (sq_nonneg _))
  have hsum_sq : ‖B.toEuclideanLin v‖ ^ 2 ≤ (α * β)⁻¹ * ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs]
    have hBv : ∀ i : n, (B.toEuclideanLin v).ofLp i = (B *ᵥ v.ofLp) i := fun _ ↦ rfl
    simp_rw [hBv]
    calc
      ∑ i : n, ((B *ᵥ v.ofLp) i) ^ 2
        ≤ ∑ i : n, α⁻¹ * ∑ j : n, |B i j| * (v.ofLp j) ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ hpoint i
      _ = α⁻¹ * ∑ j : n, (∑ i : n, |B i j|) * (v.ofLp j) ^ 2 := by
          rw [← Finset.mul_sum, Finset.sum_comm]
          congr 1
          exact Finset.sum_congr rfl fun j _ ↦ (Finset.sum_mul _ _ _).symm
      _ ≤ α⁻¹ * ∑ j : n, β⁻¹ * (v.ofLp j) ^ 2 := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) (inv_nonneg.mpr hα.le)
          exact mul_le_mul_of_nonneg_right (hcol_sum j) (sq_nonneg _)
      _ = (α * β)⁻¹ * ∑ j : n, (v.ofLp j) ^ 2 := by
          rw [← Finset.mul_sum, ← mul_assoc, mul_inv]
  have hsqrt_pos : 0 < Real.sqrt (α * β) := Real.sqrt_pos.mpr (mul_pos hα hβ)
  have hrhs_sq : ((Real.sqrt (α * β))⁻¹ * ‖v‖) ^ 2 = (α * β)⁻¹ * ‖v‖ ^ 2 := by
    rw [mul_pow, inv_pow, Real.sq_sqrt (mul_pos hα hβ).le]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _)
    (mul_nonneg (inv_nonneg.mpr hsqrt_pos.le) (norm_nonneg v)) two_ne_zero).mp
    (hrhs_sq ▸ hsum_sq)

private lemma le_minSingularValue_of_mul_norm_le [Nonempty n] {A : Matrix n n ℝ} {c : ℝ}
    (h : ∀ x : EuclideanSpace ℝ n, c * ‖x‖ ≤ ‖A.toEuclideanLin x‖) :
    c ≤ A.minSingularValue := by
  have hcard : 0 < Fintype.card n := Fintype.card_pos
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ n) = Fintype.card n := finrank_euclideanSpace
  let k : Fin (Module.finrank ℝ (EuclideanSpace ℝ n)) :=
    ⟨Fintype.card n - 1, by rw [hfin]; exact Nat.sub_lt hcard Nat.one_pos⟩
  let u : EuclideanSpace ℝ n := A.toEuclideanLin.rightSingularBasis k
  have hu_norm : ‖u‖ = 1 := A.toEuclideanLin.rightSingularBasis.norm_eq_one k
  have hAu : ‖A.toEuclideanLin u‖ = A.minSingularValue := by
    rw [LinearMap.norm_apply_rightSingularBasis, minSingularValue_def]
  have hbound := h u
  rwa [hu_norm, mul_one, hAu] at hbound

private lemma inv_toEuclideanLin_apply {A : Matrix n n ℝ} (hA : IsUnit A)
    (x : EuclideanSpace ℝ n) :
    A⁻¹.toEuclideanLin (A.toEuclideanLin x) = x := by
  apply WithLp.ofLp_injective 2
  change A⁻¹ *ᵥ (A *ᵥ x.ofLp) = x.ofLp
  rw [mulVec_mulVec, nonsing_inv_mul A (A.isUnit_iff_isUnit_det.mp hA), one_mulVec]

/-- **Varah's two-sided minimum-singular-value bound**: on a nonempty finite index type `n`, if
`A : Matrix n n ℝ` is strictly diagonally dominant by both rows and columns with minimum row margin
`α = inf_i A.rowDomMargin i` and minimum column margin `β = inf_j Aᵀ.rowDomMargin j`, then
`Real.sqrt (α * β) ≤ A.minSingularValue`. -/
theorem sqrt_rowDomMargin_mul_colDomMargin_le_minSingularValue [Nonempty n] {A : Matrix n n ℝ}
    (hRow : A.IsStrictlyRowDiagDominant) (hCol : A.IsStrictlyColDiagDominant) :
    Real.sqrt ((Finset.univ.inf' Finset.univ_nonempty A.rowDomMargin) *
      (Finset.univ.inf' Finset.univ_nonempty Aᵀ.rowDomMargin)) ≤ A.minSingularValue := by
  have hα := inf'_rowDomMargin_pos hRow
  have hβ := inf'_rowDomMargin_pos (isStrictlyColDiagDominant_iff_transpose.mp hCol)
  refine le_minSingularValue_of_mul_norm_le fun x ↦
    (le_inv_mul_iff₀ (Real.sqrt_pos.mpr (mul_pos hα hβ))).mp ?_
  have hinv := norm_inv_toEuclideanLin_le_of_pos_le_margins hα hβ
    (fun i ↦ Finset.inf'_le _ (Finset.mem_univ i))
    (fun j ↦ Finset.inf'_le _ (Finset.mem_univ j)) (A.toEuclideanLin x)
  rwa [inv_toEuclideanLin_apply hRow.isUnit x] at hinv

/-- **Varah's two-sided Euclidean inverse operator-norm bound**: on a nonempty finite index type
`n`, if `A : Matrix n n ℝ` is strictly diagonally dominant by both rows and columns with minimum row
margin `α = inf_i A.rowDomMargin i` and minimum column margin `β = inf_j Aᵀ.rowDomMargin j`, then
`‖A⁻¹‖ ≤ 1 / Real.sqrt (α * β)` in the Euclidean `2`-norm. -/
theorem l2_opNorm_inv_le_inv_sqrt_rowDomMargin_mul_colDomMargin [Nonempty n] {A : Matrix n n ℝ}
    (hRow : A.IsStrictlyRowDiagDominant) (hCol : A.IsStrictlyColDiagDominant) :
    ‖A⁻¹‖ ≤ 1 / Real.sqrt ((Finset.univ.inf' Finset.univ_nonempty A.rowDomMargin) *
      (Finset.univ.inf' Finset.univ_nonempty Aᵀ.rowDomMargin)) := by
  have hα := inf'_rowDomMargin_pos hRow
  have hβ := inf'_rowDomMargin_pos (isStrictlyColDiagDominant_iff_transpose.mp hCol)
  rw [← l2_opNorm_toEuclideanCLM, one_div]
  refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr (Real.sqrt_nonneg _)) fun v ↦ ?_
  exact norm_inv_toEuclideanLin_le_of_pos_le_margins hα hβ
    (fun i ↦ Finset.inf'_le _ (Finset.mem_univ i))
    (fun j ↦ Finset.inf'_le _ (Finset.mem_univ j)) v

/-- **Symmetric minimum-singular-value lower bound (uniform margin form)**: on a nonempty finite
index type `n`, if `A : Matrix n n ℝ` is symmetric and `α ≤ A.rowDomMargin i` for every `i : n`,
then `α ≤ A.minSingularValue`. -/
theorem le_minSingularValue_of_isSymm_of_le_rowDomMargin [Nonempty n] {A : Matrix n n ℝ}
    (hSymm : A.IsSymm) {α : ℝ} (hA : ∀ i, α ≤ A.rowDomMargin i) :
    α ≤ A.minSingularValue := by
  rcases le_or_gt α 0 with hα0 | hα_pos
  · exact hα0.trans A.minSingularValue_nonneg
  · have hRow := isStrictlyRowDiagDominant_of_pos_le_rowDomMargin hα_pos hA
    refine le_minSingularValue_of_mul_norm_le fun x ↦ (le_inv_mul_iff₀ hα_pos).mp ?_
    have hinv := norm_inv_toEuclideanLin_le_of_pos_le_margins hα_pos hα_pos hA
      (hSymm.eq ▸ hA) (A.toEuclideanLin x)
    rwa [inv_toEuclideanLin_apply hRow.isUnit x, ← sq, Real.sqrt_sq hα_pos.le] at hinv

/-- **Repaired symmetric minimum-singular-value bound**: on a nonempty finite index type `n`, if
`A : Matrix n n ℝ` is symmetric and strictly row diagonally dominant, then
`inf_i A.rowDomMargin i ≤ A.minSingularValue`. -/
theorem rowDomMargin_le_minSingularValue_of_isSymm [Nonempty n] {A : Matrix n n ℝ}
    (hSymm : A.IsSymm) (hA : A.IsStrictlyRowDiagDominant) :
    Finset.univ.inf' Finset.univ_nonempty A.rowDomMargin ≤ A.minSingularValue := by
  have hCol : A.IsStrictlyColDiagDominant :=
    isStrictlyColDiagDominant_iff_transpose.mpr (hSymm.eq ▸ hA)
  have h := sqrt_rowDomMargin_mul_colDomMargin_le_minSingularValue hA hCol
  rwa [hSymm.eq, ← sq, Real.sqrt_sq (inf'_rowDomMargin_pos hA).le] at h

/-- **Repaired symmetric Euclidean inverse operator-norm bound**: on a nonempty finite index type
`n`, if `A : Matrix n n ℝ` is symmetric and strictly row diagonally dominant, then
`‖A⁻¹‖ ≤ 1 / inf_i A.rowDomMargin i` in the Euclidean `2`-norm. -/
theorem l2_opNorm_inv_le_inv_rowDomMargin_of_isSymm [Nonempty n] {A : Matrix n n ℝ}
    (hSymm : A.IsSymm) (hA : A.IsStrictlyRowDiagDominant) :
    ‖A⁻¹‖ ≤ 1 / Finset.univ.inf' Finset.univ_nonempty A.rowDomMargin := by
  have hCol : A.IsStrictlyColDiagDominant :=
    isStrictlyColDiagDominant_iff_transpose.mpr (hSymm.eq ▸ hA)
  have h := l2_opNorm_inv_le_inv_sqrt_rowDomMargin_mul_colDomMargin hA hCol
  rwa [hSymm.eq, ← sq, Real.sqrt_sq (inf'_rowDomMargin_pos hA).le] at h

end Fintype

/-- **Equality witness for the repaired symmetric `2`-norm bounds**: for
`A = (1 : Matrix (Fin 2) (Fin 2) ℝ)`, `A` is symmetric and strictly row diagonally dominant with
minimum row margin `α = 1`, `A.minSingularValue = 1 = α`, and `‖A⁻¹‖ = 1 = 1 / α` in the Euclidean
`2`-norm. -/
theorem l2_opNorm_inv_and_minSingularValue_one_eq_margin :
    let A : Matrix (Fin 2) (Fin 2) ℝ := 1
    let α : ℝ := Finset.univ.inf' Finset.univ_nonempty A.rowDomMargin
    A.IsSymm ∧ A.IsStrictlyRowDiagDominant ∧ α = 1 ∧ A.minSingularValue = α ∧ ‖A⁻¹‖ = 1 / α := by
  dsimp only
  set A : Matrix (Fin 2) (Fin 2) ℝ := 1
  have hdiag : A = diagonal 1 := diagonal_one.symm
  have hSymm : A.IsSymm := isSymm_one
  have hSDD : A.IsStrictlyRowDiagDominant :=
    hdiag ▸ (isStrictlyRowDiagDominant_diagonal_iff _).mpr fun _ ↦ one_ne_zero
  have hα : Finset.univ.inf' Finset.univ_nonempty A.rowDomMargin = 1 := by
    have hmargin : A.rowDomMargin = fun _ ↦ 1 :=
      funext fun i ↦ by rw [hdiag, rowDomMargin_diagonal, Pi.one_apply, norm_one]
    rw [hmargin, Finset.inf'_const]
  have hnorm1 : ‖A‖ = 1 := by rw [hdiag, l2_opNorm_diagonal]; simp
  have hσ : A.minSingularValue = 1 := le_antisymm
    (A.minSingularValue_le_opNorm.trans_eq hnorm1)
    (hα ▸ rowDomMargin_le_minSingularValue_of_isSymm hSymm hSDD)
  have hinv : ‖A⁻¹‖ = 1 := by rw [show A⁻¹ = A from inv_one, hnorm1]
  exact ⟨hSymm, hSDD, hα, by rw [hσ, hα], by rw [hinv, hα, div_one]⟩

/-- Concrete `2 × 2` asymmetric strictly row diagonally dominant witness
`Matrix.of ![![1, 0], ![1, 2]]` whose minimum singular value is strictly below its minimum row
dominance margin `1`. -/
def asymmRowSDDWitness : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![1, 2]]

/-- Definitional expansion of `Matrix.asymmRowSDDWitness`. -/
theorem asymmRowSDDWitness_def :
    asymmRowSDDWitness = Matrix.of ![![(1 : ℝ), 0], ![1, 2]] := by rfl

/-- Entrywise evaluation of `Matrix.asymmRowSDDWitness`. -/
@[simp, grind =]
theorem asymmRowSDDWitness_apply (i j : Fin 2) :
    asymmRowSDDWitness i j = ![![(1 : ℝ), 0], ![1, 2]] i j := by rfl

/-- **Counterexample to asymmetric `2`-norm minimum-singular-value dominance**:
`asymmRowSDDWitness = Matrix.of ![![1, 0], ![1, 2]]` is strictly row diagonally dominant with
minimum row margin `1`, yet `asymmRowSDDWitness.minSingularValue < 1` and
`1 < ‖asymmRowSDDWitness⁻¹‖` in the Euclidean `2`-norm. -/
theorem counterexample_row_sdd_minSingularValue_lt_margin :
    asymmRowSDDWitness.IsStrictlyRowDiagDominant ∧
      Finset.univ.inf' Finset.univ_nonempty asymmRowSDDWitness.rowDomMargin = 1 ∧
      asymmRowSDDWitness.minSingularValue < 1 ∧
      1 < ‖asymmRowSDDWitness⁻¹‖ := by
  have hmargin : ∀ i : Fin 2, asymmRowSDDWitness.rowDomMargin i = 1 := fun i ↦ by
    fin_cases i
    · simp [rowDomMargin_def, offDiagRowSum_def, Fin.sum_univ_two]
    · simp [rowDomMargin_def, offDiagRowSum_def, Fin.sum_univ_two]; norm_num
  have hSDD : asymmRowSDDWitness.IsStrictlyRowDiagDominant :=
    isStrictlyRowDiagDominant_iff_rowDomMargin_pos.mpr fun i ↦ by rw [hmargin i]; norm_num
  have hinf : Finset.univ.inf' Finset.univ_nonempty asymmRowSDDWitness.rowDomMargin = 1 := by
    rw [show asymmRowSDDWitness.rowDomMargin = fun _ ↦ 1 from funext hmargin, Finset.inf'_const]
  let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(2 : ℝ), -1]
  let y : EuclideanSpace ℝ (Fin 2) := asymmRowSDDWitness.toEuclideanLin x
  have hy_eq : y.ofLp = ![(2 : ℝ), 0] := by
    ext i; fin_cases i <;>
      · change (asymmRowSDDWitness *ᵥ ![(2 : ℝ), -1]) _ = _
        simp [mulVec, dotProduct, Fin.sum_univ_two]
  have hx_sq : ‖x‖ ^ 2 = 5 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [x]; norm_num
  have hy_sq : ‖y‖ ^ 2 = 4 := by
    rw [EuclideanSpace.norm_sq_eq, hy_eq, Fin.sum_univ_two]; simp; norm_num
  have hσ_lt : asymmRowSDDWitness.minSingularValue < 1 := by
    have hcoerc := asymmRowSDDWitness.sq_minSingularValue_mul_norm_sq_le x
    change asymmRowSDDWitness.minSingularValue ^ 2 * ‖x‖ ^ 2 ≤ ‖y‖ ^ 2 at hcoerc
    rw [hx_sq, hy_sq] at hcoerc
    nlinarith [asymmRowSDDWitness.minSingularValue_nonneg]
  have hinv_gt : 1 < ‖asymmRowSDDWitness⁻¹‖ := by
    have hop : ‖x‖ ≤ ‖asymmRowSDDWitness⁻¹‖ * ‖y‖ := by
      have h := asymmRowSDDWitness⁻¹.l2_opNorm_mulVec y
      have heq : (EuclideanSpace.equiv (Fin 2) ℝ).symm (asymmRowSDDWitness⁻¹ *ᵥ y.ofLp) =
          asymmRowSDDWitness⁻¹.toEuclideanLin y := rfl
      rwa [heq, inv_toEuclideanLin_apply hSDD.isUnit x] at h
    have hsq : ‖x‖ ^ 2 ≤ ‖asymmRowSDDWitness⁻¹‖ ^ 2 * ‖y‖ ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg x) hop 2
    rw [hx_sq, hy_sq] at hsq
    nlinarith [norm_nonneg asymmRowSDDWitness⁻¹]
  exact ⟨hSDD, hinf, hσ_lt, hinv_gt⟩

end VarahL2AndSymmRepair

/-! ### Feingold–Varga / Varah block diagonal dominance and uninverted-norm counterexample -/

section BlockDiagDominant

open scoped Matrix.Norms.Operator

/-- The sigma-indexed block matrix on `Σ i, κ i` assembled from a family of rectangular blocks
`B : ∀ i j : ι, Matrix (κ i) (κ j) ℝ`. -/
def sigmaBlockMatrix {ι : Type*} {κ : ι → Type*} (B : ∀ i j : ι, Matrix (κ i) (κ j) ℝ) :
    Matrix (Σ i, κ i) (Σ i, κ i) ℝ :=
  Matrix.of fun x y ↦ B x.1 y.1 x.2 y.2

/-- Definitional expansion of `Matrix.sigmaBlockMatrix`. -/
theorem sigmaBlockMatrix_def {ι : Type*} {κ : ι → Type*} (B : ∀ i j : ι, Matrix (κ i) (κ j) ℝ) :
    sigmaBlockMatrix B = Matrix.of fun x y ↦ B x.1 y.1 x.2 y.2 := by rfl

/-- Entrywise evaluation of `Matrix.sigmaBlockMatrix`. -/
@[simp, grind =]
theorem sigmaBlockMatrix_apply {ι : Type*} {κ : ι → Type*} (B : ∀ i j : ι, Matrix (κ i) (κ j) ℝ)
    (x y : Σ i, κ i) :
    sigmaBlockMatrix B x y = B x.1 y.1 x.2 y.2 := by rfl

/-- **Feingold–Varga / Varah block diagonal-dominance inverse bound**: for a nonempty finite block
index type `ι` and nonempty finite fiber types `κ i` (`i : ι`), if every diagonal block `B i i` is a
unit and `α = inf_i (‖(B i i)⁻¹‖⁻¹ - ∑_{j ≠ i} ‖B i j‖) > 0` in the `ℓ_∞` operator norm, then
`sigmaBlockMatrix B` is a unit and `‖(sigmaBlockMatrix B)⁻¹‖ ≤ 1 / α`. -/
theorem isUnit_and_linfty_opNorm_inv_le_of_blockDiagDominant {ι : Type*} {κ : ι → Type*}
    [Fintype ι] [DecidableEq ι] [Nonempty ι] [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
    [∀ i, Nonempty (κ i)] {B : ∀ i j : ι, Matrix (κ i) (κ j) ℝ} (hUnit : ∀ i, IsUnit (B i i))
    (hα : 0 < Finset.univ.inf' Finset.univ_nonempty
      (fun i ↦ ‖(B i i)⁻¹‖⁻¹ - ∑ j ∈ Finset.univ.erase i, ‖B i j‖)) :
    IsUnit (sigmaBlockMatrix B) ∧
      ‖(sigmaBlockMatrix B)⁻¹‖ ≤
        1 / Finset.univ.inf' Finset.univ_nonempty
          (fun i ↦ ‖(B i i)⁻¹‖⁻¹ - ∑ j ∈ Finset.univ.erase i, ‖B i j‖) := by
  let M := sigmaBlockMatrix B
  let α := Finset.univ.inf' Finset.univ_nonempty
    (fun i ↦ ‖(B i i)⁻¹‖⁻¹ - ∑ j ∈ Finset.univ.erase i, ‖B i j‖)
  have hSigmaNe : Nonempty (Σ i, κ i) :=
    let ⟨i₀⟩ := ‹Nonempty ι›; let ⟨r₀⟩ := ‹∀ i, Nonempty (κ i)› i₀; ⟨⟨i₀, r₀⟩⟩
  have hcoerc : ∀ x : (Σ i, κ i) → ℝ, α * ‖x‖ ≤ ‖M *ᵥ x‖ := fun x ↦ by
    obtain ⟨⟨⟨i, r⟩, hmax⟩, -⟩ := IsGreatest.pi_norm x
    dsimp only at hmax
    let xSlice : ∀ j : ι, κ j → ℝ := fun j s ↦ x ⟨j, s⟩
    have hslice_le : ∀ j : ι, ‖xSlice j‖ ≤ ‖x‖ := fun j ↦
      (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr fun s ↦ norm_le_pi_norm x ⟨j, s⟩
    have hslice_i : ‖xSlice i‖ = ‖x‖ := le_antisymm (hslice_le i) <| by
      rw [← hmax]
      exact norm_le_pi_norm (xSlice i) r
    have hrow : (B i i) *ᵥ xSlice i =
        (fun s : κ i ↦ (M *ᵥ x) ⟨i, s⟩) - ∑ j ∈ Finset.univ.erase i, (B i j) *ᵥ xSlice j := by
      ext s
      have hexp : (M *ᵥ x) ⟨i, s⟩ = ∑ j : ι, ((B i j) *ᵥ xSlice j) s := by
        simp only [M, mulVec, dotProduct, sigmaBlockMatrix_apply]
        exact Fintype.sum_sigma (fun y : Σ j, κ j ↦ B i y.1 s y.2 * x y)
      have hsplit := Finset.add_sum_erase Finset.univ (fun j : ι ↦ ((B i j) *ᵥ xSlice j) s)
        (Finset.mem_univ i)
      simp only [Pi.sub_apply, Finset.sum_apply, hexp, ← hsplit]
      ring
    have hBii_mul_le : ‖(B i i) *ᵥ xSlice i‖ ≤
        ‖M *ᵥ x‖ + (∑ j ∈ Finset.univ.erase i, ‖B i j‖) * ‖x‖ := by
      calc
        ‖(B i i) *ᵥ xSlice i‖
          = ‖(fun s : κ i ↦ (M *ᵥ x) ⟨i, s⟩) -
              ∑ j ∈ Finset.univ.erase i, (B i j) *ᵥ xSlice j‖ := congr_arg norm hrow
        _ ≤ ‖fun s : κ i ↦ (M *ᵥ x) ⟨i, s⟩‖ +
              ‖∑ j ∈ Finset.univ.erase i, (B i j) *ᵥ xSlice j‖ := norm_sub_le _ _
        _ ≤ ‖M *ᵥ x‖ + ∑ j ∈ Finset.univ.erase i, ‖(B i j) *ᵥ xSlice j‖ :=
          add_le_add
            ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun s ↦ norm_le_pi_norm (M *ᵥ x) ⟨i, s⟩)
            (norm_sum_le _ _)
        _ ≤ ‖M *ᵥ x‖ + ∑ j ∈ Finset.univ.erase i, ‖B i j‖ * ‖x‖ := by
          gcongr with j
          exact (linfty_opNorm_mulVec (B i j) (xSlice j)).trans
            (mul_le_mul_of_nonneg_left (hslice_le j) (norm_nonneg _))
        _ = ‖M *ᵥ x‖ + (∑ j ∈ Finset.univ.erase i, ‖B i j‖) * ‖x‖ := by rw [Finset.sum_mul]
    have hdet_i : IsUnit (B i i).det := (B i i).isUnit_iff_isUnit_det.mp (hUnit i)
    have hBinv_pos : 0 < ‖(B i i)⁻¹‖ := by
      have h1 : (1 : ℝ) ≤ ‖B i i‖ * ‖(B i i)⁻¹‖ := by
        calc
          (1 : ℝ) = ‖(1 : Matrix (κ i) (κ i) ℝ)‖ := norm_one.symm
          _ = ‖B i i * (B i i)⁻¹‖ := by rw [mul_nonsing_inv (B i i) hdet_i]
          _ ≤ ‖B i i‖ * ‖(B i i)⁻¹‖ := linfty_opNorm_mul _ _
      by_contra hle
      rw [le_antisymm (not_lt.mp hle) (norm_nonneg _), mul_zero] at h1
      linarith
    have hlow_i : ‖(B i i)⁻¹‖⁻¹ * ‖x‖ ≤ ‖(B i i) *ᵥ xSlice i‖ := by
      refine (inv_mul_le_iff₀ hBinv_pos).mpr ?_
      calc
        ‖x‖ = ‖xSlice i‖ := hslice_i.symm
        _ = ‖(B i i)⁻¹ *ᵥ ((B i i) *ᵥ xSlice i)‖ := by
          rw [mulVec_mulVec, nonsing_inv_mul (B i i) hdet_i, one_mulVec]
        _ ≤ ‖(B i i)⁻¹‖ * ‖(B i i) *ᵥ xSlice i‖ := linfty_opNorm_mulVec _ _
    have hmargin_i : (‖(B i i)⁻¹‖⁻¹ - ∑ j ∈ Finset.univ.erase i, ‖B i j‖) * ‖x‖ ≤ ‖M *ᵥ x‖ := by
      rw [sub_mul]
      linarith
    exact (mul_le_mul_of_nonneg_right (Finset.inf'_le _ (Finset.mem_univ i))
      (norm_nonneg x)).trans hmargin_i
  have hinj : Function.Injective M.mulVec := fun u w huw ↦ by
    have h0 : M *ᵥ (u - w) = 0 := by rw [mulVec_sub, huw, sub_self]
    have hle := hcoerc (u - w)
    rw [h0, norm_zero] at hle
    have hnorm0 : ‖u - w‖ = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right hle hα) (norm_nonneg _)
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)
  have huM : IsUnit M := mulVec_injective_iff_isUnit.mp hinj
  have hdetM : IsUnit M.det := M.isUnit_iff_isUnit_det.mp huM
  refine ⟨huM, ?_⟩
  rw [linfty_opNorm_eq_opNorm, one_div]
  refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hα.le) fun y ↦ ?_
  have h := hcoerc (M⁻¹ *ᵥ y)
  rw [mulVec_mulVec, mul_nonsing_inv M hdetM, one_mulVec] at h
  exact (le_inv_mul_iff₀ hα).mpr h

/-- **Counterexample to block diagonal dominance with uninverted `‖B i i‖⁻¹`**: on `ι = Fin 2` and
`κ _ = Fin 2`, the block-diagonal family `B i j = if i = j then diagonal ![1, 1 / 10] else 0` has
invertible diagonal blocks and uninverted block margin
`inf_i (‖B i i‖⁻¹ - ∑_{j ≠ i} ‖B i j‖) = 1 > 0`, yet `‖(sigmaBlockMatrix B)⁻¹‖ = 10 > 1 / 1` in
the `ℓ_∞` operator norm. -/
theorem counterexample_block_sdd_uninverted_norm :
    let B : Fin 2 → Fin 2 → Matrix (Fin 2) (Fin 2) ℝ :=
      fun i j ↦ if i = j then diagonal ![(1 : ℝ), 1 / 10] else 0
    (∀ i : Fin 2, IsUnit (B i i)) ∧
      Finset.univ.inf' Finset.univ_nonempty
        (fun i : Fin 2 ↦ ‖B i i‖⁻¹ - ∑ j ∈ Finset.univ.erase i, ‖B i j‖) = 1 ∧
      ‖(sigmaBlockMatrix B)⁻¹‖ = 10 := by
  dsimp only
  let D : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![(1 : ℝ), 1 / 10]
  let B : Fin 2 → Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun i j ↦ if i = j then D else 0
  have hD_unit : IsUnit D := by
    have hmul : D * diagonal ![(1 : ℝ), 10] = 1 := by
      rw [diagonal_mul_diagonal]
      have h1 : (fun k : Fin 2 ↦ ![(1 : ℝ), 1 / 10] k * ![(1 : ℝ), 10] k) = 1 := by
        ext k; fin_cases k <;> norm_num
      rw [h1]; rfl
    refine D.isUnit_iff_isUnit_det.mpr (Ne.isUnit fun h0 ↦ ?_)
    have hdet1 : D.det * (diagonal ![(1 : ℝ), 10]).det = 1 := by rw [← det_mul, hmul, det_one]
    rw [h0, zero_mul] at hdet1; exact zero_ne_one hdet1
  have hD_norm : ‖D‖ = 1 := by
    rw [linfty_opNorm_diagonal]
    refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun k ↦ ?_) ?_
    · fin_cases k <;> norm_num
    · simpa using norm_le_pi_norm ![(1 : ℝ), 1 / 10] 0
  have hinf : Finset.univ.inf' Finset.univ_nonempty
      (fun i : Fin 2 ↦ ‖B i i‖⁻¹ - ∑ j ∈ Finset.univ.erase i, ‖B i j‖) = 1 := by
    have hfun : (fun i : Fin 2 ↦ ‖B i i‖⁻¹ - ∑ j ∈ Finset.univ.erase i, ‖B i j‖) = fun _ ↦ 1 := by
      ext i
      have hoff : ∑ j ∈ Finset.univ.erase i, ‖B i j‖ = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by simp [B, (Finset.mem_erase.mp hj).1.symm]
      simp [B, hD_norm, hoff]
    rw [hfun, Finset.inf'_const]
  let d : (Σ _ : Fin 2, Fin 2) → ℝ := fun x ↦ ![(1 : ℝ), 1 / 10] x.2
  let dInv : (Σ _ : Fin 2, Fin 2) → ℝ := fun x ↦ ![(1 : ℝ), 10] x.2
  have hM_eq : sigmaBlockMatrix B = diagonal d := by
    ext ⟨i₁, r₁⟩ ⟨i₂, r₂⟩
    by_cases hi : i₁ = i₂
    · subst hi
      by_cases hr : r₁ = r₂
      · subst hr; simp [B, D, d]
      · have hne : (⟨i₁, r₁⟩ : Σ _ : Fin 2, Fin 2) ≠ ⟨i₁, r₂⟩ := fun h ↦ hr (congr_arg Sigma.snd h)
        simp [B, D, hr, hne]
    · have hne : (⟨i₁, r₁⟩ : Σ _ : Fin 2, Fin 2) ≠ ⟨i₂, r₂⟩ := fun h ↦ hi (congr_arg Sigma.fst h)
      simp [B, hi, hne]
  have hMinv : (sigmaBlockMatrix B)⁻¹ = diagonal dInv := by
    rw [hM_eq]; refine Matrix.inv_eq_right_inv ?_; rw [diagonal_mul_diagonal]
    have h1 : (fun x : Σ _ : Fin 2, Fin 2 ↦ d x * dInv x) = 1 := by
      ext ⟨_, k⟩; fin_cases k <;> simp [d, dInv]
    rw [h1]; rfl
  have hMinv_norm : ‖(sigmaBlockMatrix B)⁻¹‖ = 10 := by
    rw [hMinv, linfty_opNorm_diagonal]
    refine le_antisymm ((pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun ⟨_, k⟩ ↦ ?_) ?_
    · fin_cases k <;> simp [dInv]
    · simpa [dInv] using norm_le_pi_norm dInv ⟨0, 1⟩
  exact ⟨fun i ↦ by simp only [↓reduceIte]; exact hD_unit, hinf, hMinv_norm⟩

end BlockDiagDominant

/-! ### Normalized row dominance gap and rescaled diagonal dominance -/

section RescaledDiagDominant

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The normalized row diagonal-dominance gap
`inf_i (1 - ∑_{j ≠ i} |A i j / A i i|)` on a nonempty finite index type `n`, and `0` when `n` is
empty. -/
noncomputable def normalizedRowDomGap (A : Matrix n n ℝ) : ℝ :=
  if h : (Finset.univ : Finset n).Nonempty then
    Finset.univ.inf' h (fun i ↦ 1 - ∑ j ∈ Finset.univ.erase i, |A i j / A i i|)
  else 0

/-- Definitional expansion of `normalizedRowDomGap`. -/
theorem normalizedRowDomGap_def (A : Matrix n n ℝ) :
    normalizedRowDomGap A =
      if h : (Finset.univ : Finset n).Nonempty then
        Finset.univ.inf' h (fun i ↦ 1 - ∑ j ∈ Finset.univ.erase i, |A i j / A i i|)
      else 0 := by rfl

/-- On a nonempty finite index type `n`, `normalizedRowDomGap A` equals
`Finset.univ.inf' Finset.univ_nonempty (fun i ↦ 1 - ∑ j ∈ Finset.univ.erase i, |A i j / A i i|)`. -/
theorem normalizedRowDomGap_eq_inf' [Nonempty n] (A : Matrix n n ℝ) :
    normalizedRowDomGap A =
      Finset.univ.inf' Finset.univ_nonempty
        (fun i ↦ 1 - ∑ j ∈ Finset.univ.erase i, |A i j / A i i|) := by
  rw [normalizedRowDomGap_def]; split_ifs with h
  · rfl
  · exact (h Finset.univ_nonempty).elim

private lemma sum_abs_div_diag_eq (A : Matrix n n ℝ) (i : n) :
    (∑ j ∈ Finset.univ.erase i, |A i j / A i i|) = A.offDiagRowSum i / |A i i| := by
  rw [offDiagRowSum_def, Finset.sum_div]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [abs_div, Real.norm_eq_abs]

/-- On a nonempty index type `n`, every strictly row diagonally dominant matrix `A : Matrix n n ℝ`
has `0 < normalizedRowDomGap A`. -/
theorem normalizedRowDomGap_pos_of_isStrictlyRowDiagDominant [Nonempty n] {A : Matrix n n ℝ}
    (hA : A.IsStrictlyRowDiagDominant) :
    0 < normalizedRowDomGap A := by
  rw [normalizedRowDomGap_eq_inf' A, Finset.lt_inf'_iff]
  intro i _
  have hdiag_pos : 0 < |A i i| := by simpa only [Real.norm_eq_abs] using hA.norm_diag_pos i
  rw [sum_abs_div_diag_eq, sub_pos, div_lt_one hdiag_pos]
  simpa only [Real.norm_eq_abs] using hA i

/-- When every diagonal entry of `A : Matrix n n ℝ` equals `1` on `[Nonempty n]`,
`normalizedRowDomGap A` coincides with `Finset.univ.inf' Finset.univ_nonempty A.rowDomMargin`. -/
@[simp]
theorem normalizedRowDomGap_eq_inf'_rowDomMargin_of_diag_one [Nonempty n] {A : Matrix n n ℝ}
    (hdiag : ∀ i, A i i = 1) :
    normalizedRowDomGap A = Finset.univ.inf' Finset.univ_nonempty A.rowDomMargin := by
  rw [normalizedRowDomGap_eq_inf' A]; congr 1; ext i
  rw [rowDomMargin_def, offDiagRowSum_def, hdiag i, norm_one]
  simp_rw [div_one, Real.norm_eq_abs]

/-- **Quantitative row-margin lower bound under symmetric diagonal rescaling**: on `[Nonempty n]`,
if `A : Matrix n n ℝ` is strictly row diagonally dominant, `0 < τ`, and every entry of `d : n → ℝ`
satisfies `τ * sup_j |d j| ≤ |d i|`, then for every `i : n`,
`dBar ^ 2 * |A i i| * (normalizedRowDomGap A + τ ^ 2 - 1) ≤
  (diagonal d * A * diagonal d).rowDomMargin i`, where `dBar = sup_j |d j|`. -/
theorem rowDomMargin_diagonal_mul_diagonal_ge [Nonempty n] {A : Matrix n n ℝ}
    (hA : A.IsStrictlyRowDiagDominant) {d : n → ℝ} {τ : ℝ} (hτ : 0 < τ)
    (hd : ∀ i, τ * (Finset.univ.sup' Finset.univ_nonempty fun j ↦ |d j|) ≤ |d i|) (i : n) :
    (Finset.univ.sup' Finset.univ_nonempty fun j ↦ |d j|) ^ 2 * |A i i| *
      (normalizedRowDomGap A + τ ^ 2 - 1) ≤
      (diagonal d * A * diagonal d).rowDomMargin i := by
  let dBar : ℝ := Finset.univ.sup' Finset.univ_nonempty fun j ↦ |d j|
  obtain ⟨i₀⟩ := ‹Nonempty n›
  have hdBar_nonneg : 0 ≤ dBar :=
    (abs_nonneg (d i₀)).trans (Finset.le_sup' (fun j ↦ |d j|) (Finset.mem_univ i₀))
  have hd_ub : ∀ j : n, |d j| ≤ dBar := fun j ↦
    Finset.le_sup' (fun k ↦ |d k|) (Finset.mem_univ j)
  have hdiag_pos : 0 < |A i i| := by simpa only [Real.norm_eq_abs] using hA.norm_diag_pos i
  have hgap_le : normalizedRowDomGap A ≤ 1 - A.offDiagRowSum i / |A i i| := by
    rw [normalizedRowDomGap_eq_inf' A, ← sum_abs_div_diag_eq]
    exact Finset.inf'_le _ (Finset.mem_univ i)
  have hoff_A : A.offDiagRowSum i ≤ |A i i| * (1 - normalizedRowDomGap A) := by
    have h2 := (div_le_iff₀ hdiag_pos).mp (show A.offDiagRowSum i / |A i i| ≤
      1 - normalizedRowDomGap A by linarith)
    linarith
  have hDAD_diag : τ ^ 2 * dBar ^ 2 * |A i i| ≤ ‖(diagonal d * A * diagonal d) i i‖ := by
    have hsq : (τ * dBar) ^ 2 ≤ |d i| ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg hτ.le hdBar_nonneg) (hd i) 2
    have hentry : ‖(diagonal d * A * diagonal d) i i‖ = |d i| ^ 2 * |A i i| := by
      simp only [diagonal_mul, mul_diagonal, Real.norm_eq_abs, abs_mul]; ring
    rw [hentry]; nlinarith
  have hDAD_off : (diagonal d * A * diagonal d).offDiagRowSum i ≤ dBar ^ 2 * A.offDiagRowSum i := by
    rw [offDiagRowSum_def, offDiagRowSum_def, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    simp only [diagonal_mul, mul_diagonal, Real.norm_eq_abs, abs_mul]
    have hprod : |d i| * |d j| ≤ dBar * dBar :=
      mul_le_mul (hd_ub i) (hd_ub j) (abs_nonneg _) hdBar_nonneg
    calc
      |d i| * |A i j| * |d j| = (|d i| * |d j|) * |A i j| := by ring
      _ ≤ (dBar * dBar) * |A i j| := mul_le_mul_of_nonneg_right hprod (abs_nonneg _)
      _ = dBar ^ 2 * |A i j| := by ring
  rw [rowDomMargin_def]
  nlinarith [sq_nonneg dBar]

/-- **Strict diagonal dominance under symmetric diagonal rescaling**: on `[Nonempty n]`, if
`A : Matrix n n ℝ` is strictly row diagonally dominant, `0 < τ`, `0 < sup_j |d j|`,
`τ * sup_j |d j| ≤ |d i|` for every `i : n`, and `1 - τ ^ 2 < normalizedRowDomGap A`, then
`diagonal d * A * diagonal d` is strictly row diagonally dominant. -/
theorem isStrictlyRowDiagDominant_diagonal_mul_diagonal [Nonempty n] {A : Matrix n n ℝ}
    (hA : A.IsStrictlyRowDiagDominant) {d : n → ℝ} {τ : ℝ} (hτ : 0 < τ)
    (hdBar : 0 < Finset.univ.sup' Finset.univ_nonempty fun j ↦ |d j|)
    (hd : ∀ i, τ * (Finset.univ.sup' Finset.univ_nonempty fun j ↦ |d j|) ≤ |d i|)
    (hgap : 1 - τ ^ 2 < normalizedRowDomGap A) :
    (diagonal d * A * diagonal d).IsStrictlyRowDiagDominant := by
  refine isStrictlyRowDiagDominant_iff_rowDomMargin_pos.mpr fun i ↦ ?_
  have hdiag_pos : 0 < |A i i| := by simpa only [Real.norm_eq_abs] using hA.norm_diag_pos i
  have hpos : 0 < (Finset.univ.sup' Finset.univ_nonempty fun j ↦ |d j|) ^ 2 * |A i i| *
      (normalizedRowDomGap A + τ ^ 2 - 1) :=
    mul_pos (mul_pos (pow_pos hdBar 2) hdiag_pos) (by linarith)
  exact hpos.trans_le (rowDomMargin_diagonal_mul_diagonal_ge hA hτ hd i)

end RescaledDiagDominant

end Papers.arxiv_2106_03138
