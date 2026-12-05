module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adem Kaya, "Multigrid as an exact solver",
   arXiv:2101.12005 (v1), https://arxiv.org/abs/2101.12005. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import «Papers».arxiv_2101_12005.TwoGridExactSolver
public import PaperLib.NumericalAnalysis.LinearAlgebra.Splitting
public import PaperLib.NumericalAnalysis.LinearAlgebra.RugeStubenMultigrid.Convergence

/-!
# Iterative Updates, Splitting Formulation, and Eigenbasis Completeness

Formalizes the boundary coordinates `x₀ = 0` and `x_{n-1} = 1`, non-vanishing of fine, coarse,
and two-grid eigenvectors, the stationary matrix-splitting bridge to `Matrix.IsMatrixSplitting`,
`Matrix.weightedJacobiMatrix`, and `Matrix.twoGridErrorMatrix`, the multi-step weighted-Jacobi and
two-grid iterative updates (including 2-step exact convergence at `(ω₁, ω₂) = (1, 1 / 2)`), the
unreduced two-grid eigenvalue formula (with factor-2 discrepancy witness) and single-step optimal
weight `ω = 2 / 3` bounds, and Section 4 eigenbasis completeness for the modal error expansion.

## Main declarations

- `Papers.arxiv_2101_12005.gridPoint_zero`, `Papers.arxiv_2101_12005.gridPoint_last`,
  `Papers.arxiv_2101_12005.isUnit_fineStiffness`,
  `Papers.arxiv_2101_12005.fineSineMode_ne_zero`,
  `Papers.arxiv_2101_12005.coarseSineMode_ne_zero`,
  `Papers.arxiv_2101_12005.twoGridEigenvector_ne_zero`,
  `Papers.arxiv_2101_12005.twoGridEigenvectorReduced_ne_zero`: grid boundary points, invertibility
  of `A^h`, and eigenvector non-vanishing.
- `Papers.arxiv_2101_12005.isUnit_stiffnessDiag`,
  `Papers.arxiv_2101_12005.isMatrixSplitting_weightedJacobi`,
  `Papers.arxiv_2101_12005.weightedJacobiStep_eq_splittingIterMatrix`,
  `Papers.arxiv_2101_12005.weightedJacobiStep_eq_weightedJacobiMatrix`,
  `Papers.arxiv_2101_12005.weightedJacobiUpdate_eq_splittingStep`,
  `Papers.arxiv_2101_12005.weightedJacobiUpdate_fixedPoint`,
  `Papers.arxiv_2101_12005.sub_weightedJacobiUpdate`,
  `Papers.arxiv_2101_12005.weightedJacobiMultiUpdate`,
  `Papers.arxiv_2101_12005.sub_weightedJacobiMultiUpdate`: Section 2 weighted-Jacobi matrix
  splitting and iterative error recurrences.
- `Papers.arxiv_2101_12005.twoGridMatrix_eq_twoGridErrorMatrix`,
  `Papers.arxiv_2101_12005.twoGridUpdate`,
  `Papers.arxiv_2101_12005.sub_twoGridUpdate`,
  `Papers.arxiv_2101_12005.twoGridUpdate_fixedPoint`,
  `Papers.arxiv_2101_12005.sub_iterate_twoGridUpdate`,
  `Papers.arxiv_2101_12005.twoGridUpdate_exact_weights_two_iter`: two-grid iterative update,
  bridge to `Matrix.twoGridErrorMatrix`, and 2-step exact solve for `(ω₁, ω₂) = (1, 1 / 2)`.
- `Papers.arxiv_2101_12005.twoGridEig_eq_div_coarseEig`,
  `Papers.arxiv_2101_12005.twoGridEig_unscaled_div_coarseEig`,
  `Papers.arxiv_2101_12005.unscaled_twogrideigenvalue_ne_twoGridEig`,
  `Papers.arxiv_2101_12005.sin_pow_four_add_cos_pow_four_lt_one`,
  `Papers.arxiv_2101_12005.sin_pow_four_add_cos_pow_four_le_first`,
  `Papers.arxiv_2101_12005.twoGridEig_oneStep_two_thirds_mid`,
  `Papers.arxiv_2101_12005.abs_twoGridEig_oneStep_two_thirds_lt_of_lt`: unreduced two-grid
  eigenvalue quotient (with factor-2 discrepancy witness) and single-step `ω = 2 / 3` bounds.
- `Papers.arxiv_2101_12005.twoGridEigenvector_first_eq`,
  `Papers.arxiv_2101_12005.mulVec_twoGridMatrix_mid`,
  `Papers.arxiv_2101_12005.error_expansion_iter_reduced`,
  `Papers.arxiv_2101_12005.exists_error_expansion_in_twoGridEigenvectors`,
  `Papers.arxiv_2101_12005.not_exists_error_expansion_exact_weights`,
  `Papers.arxiv_2101_12005.error_expansion_iter_arbitrary_osc_coeff_false`,
  `Papers.arxiv_2101_12005.error_equation_of_error`: Section 4 eigenbasis completeness and
  reduced modal error expansion.

## Source correspondence

- `manuscript.tex` (`arXiv:2101.12005v1`):
  - Section 1 (``): `gridPoint_zero`, `gridPoint_last`,
    `isUnit_fineStiffness`, `fineSineMode_ne_zero`.
  - Section 2 (``): `isUnit_stiffnessDiag`,
    `isMatrixSplitting_weightedJacobi`, `weightedJacobiStep_eq_splittingIterMatrix`,
    `weightedJacobiStep_eq_weightedJacobiMatrix`, `weightedJacobiUpdate_eq_splittingStep`,
    `weightedJacobiUpdate_fixedPoint`, `sub_weightedJacobiUpdate`, `weightedJacobiMultiUpdate`,
    `sub_weightedJacobiMultiUpdate`.
  - Section 3 (``, ``,
    ``): `coarseSineMode_ne_zero`, `twoGridEigenvector_ne_zero`,
    `twoGridEigenvectorReduced_ne_zero`, `twoGridMatrix_eq_twoGridErrorMatrix`, `twoGridUpdate`,
    `sub_twoGridUpdate`, `twoGridUpdate_fixedPoint`, `sub_iterate_twoGridUpdate`,
    `twoGridUpdate_exact_weights_two_iter`, `twoGridEig_eq_div_coarseEig`,
    `twoGridEig_unscaled_div_coarseEig`, `unscaled_twogrideigenvalue_ne_twoGridEig`,
    `sin_pow_four_add_cos_pow_four_lt_one`, `sin_pow_four_add_cos_pow_four_le_first`,
    `twoGridEig_oneStep_two_thirds_mid`, `abs_twoGridEig_oneStep_two_thirds_lt_of_lt`.
  - Section 4 (`The error equation`): `twoGridEigenvector_first_eq`,
    `mulVec_twoGridMatrix_mid`, `error_expansion_iter_reduced`,
    `exists_error_expansion_in_twoGridEigenvectors`, `not_exists_error_expansion_exact_weights`,
    `error_expansion_iter_arbitrary_osc_coeff_false`, `error_equation_of_error`.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2101_12005

/-! ### 1. Grid Boundary Coordinates and Eigenvector Non-Vanishing -/

/-- Left Dirichlet boundary point `x₀ = 0`. -/
theorem gridPoint_zero (p : ℕ) : gridPoint p 0 = 0 := by
  rw [gridPoint_def, Nat.cast_zero, zero_mul]

/-- Right Dirichlet boundary point `x_{n-1} = x_{2p+2} = 1`. -/
theorem gridPoint_last (p : ℕ) : gridPoint p (2 * p + 2) = 1 := by
  rw [gridPoint_def, gridSpacing_def]
  have hden : 2 * (p : ℝ) + 2 ≠ 0 := by positivity
  push_cast
  field_simp

/-- The fine-grid Dirichlet stiffness matrix `A^h` is invertible (`IsUnit`). -/
theorem isUnit_fineStiffness (p : ℕ) : IsUnit (fineStiffness p) :=
  (posDef_fineStiffness p).isUnit

/-- Every fine-grid discrete sine eigenvector `v_k^h` is nonzero (`‖v_k^h‖₂² = p + 1 > 0`). -/
theorem fineSineMode_ne_zero (p : ℕ) (k : Fin (2 * p + 1)) : fineSineMode p k ≠ 0 := by
  intro h
  have hdot := Matrix.dotProduct_discreteSineMode_self (2 * p + 1) k
  rw [← fineSineMode_def, h, dotProduct_zero] at hdot
  have hpos : (0 : ℝ) < ((2 * p + 1 : ℕ) + 1) / 2 := by positivity
  linarith

/-- Every coarse-grid discrete sine eigenvector `v_k^{2h}` is nonzero
(`‖v_k^{2h}‖₂² = (p + 1) / 2 > 0`). -/
theorem coarseSineMode_ne_zero (p : ℕ) (k : Fin p) : coarseSineMode p k ≠ 0 := by
  intro h
  have hdot := Matrix.dotProduct_discreteSineMode_self p k
  rw [← coarseSineMode_def, h, dotProduct_zero] at hdot
  have hpos : (0 : ℝ) < ((p : ℕ) + 1) / 2 := by positivity
  linarith

private lemma fineSineMode_add_smul_compMode_ne_zero (p : ℕ) (k : Fin (2 * p + 1)) (c : ℝ)
    (hc : k.1 = p → c ≠ -1) :
    fineSineMode p k + c • fineSineMode p (compMode p k) ≠ 0 := by
  intro hzero
  by_cases hkp : k.1 = p
  · have hcomp : compMode p k = k := Fin.ext (by rw [val_compMode]; omega)
    rw [hcomp] at hzero
    conv_lhs at hzero =>
      arg 1
      rw [← one_smul ℝ (fineSineMode p k)]
    rw [← add_smul] at hzero
    have h1c : (1 : ℝ) + c ≠ 0 := by
      have hne := hc hkp
      intro heq
      apply hne
      linarith
    exact fineSineMode_ne_zero p k ((smul_eq_zero.mp hzero).resolve_left h1c)
  · have hne : compMode p k ≠ k := by
      intro h
      have hval := congrArg Fin.val h
      rw [val_compMode] at hval
      omega
    have hdot := congrArg (fun v ↦ dotProduct v (fineSineMode p k)) hzero
    rw [add_dotProduct, smul_dotProduct, smul_eq_mul, zero_dotProduct, fineSineMode_def,
      fineSineMode_def, Matrix.dotProduct_discreteSineMode_self,
      Matrix.dotProduct_discreteSineMode_eq_zero hne, mul_zero, add_zero] at hdot
    have hpos : (0 : ℝ) < ((2 * p + 1 : ℕ) + 1) / 2 := by positivity
    linarith

/-- Every two-grid eigenvector `b_k` is nonzero. -/
theorem twoGridEigenvector_ne_zero (p : ℕ) (ωs : List ℝ) (k : Fin (2 * p + 1)) :
    twoGridEigenvector p ωs k ≠ 0 := by
  rw [twoGridEigenvector_def]
  split_ifs with hk
  · exact fineSineMode_add_smul_compMode_ne_zero p k _ fun _ ↦ by
      rw [twoGridCoeffOne_eq_one]
      norm_num
  · exact fineSineMode_add_smul_compMode_ne_zero p k _ fun hkp ↦ by omega

/-- Every compact two-grid eigenvector `twoGridEigenvectorReduced p ωs k` is nonzero. -/
theorem twoGridEigenvectorReduced_ne_zero (p : ℕ) (ωs : List ℝ) (k : Fin (2 * p + 1)) :
    twoGridEigenvectorReduced p ωs k ≠ 0 := by
  rw [twoGridEigenvectorReduced_eq]
  exact twoGridEigenvector_ne_zero p ωs k

/-! ### 2. Weighted-Jacobi Matrix Splitting and Iterative Error Recurrence -/

/-- The diagonal part `D` of `A^h` is invertible (`IsUnit`). -/
theorem isUnit_stiffnessDiag (p : ℕ) : IsUnit (stiffnessDiag p) := by
  rw [stiffnessDiag_eq_smul_one]
  refine isUnit_iff_exists_inv.mpr ⟨(gridSpacing p ^ 2 / 2) • 1, ?_⟩
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]
  have h1 : (2 / gridSpacing p ^ 2) * (gridSpacing p ^ 2 / 2) = 1 := by
    field_simp [gridSpacing_ne_zero p]
  rw [h1, one_smul]

private lemma inv_smul_matrix {n : ℕ} {c : ℝ} (hc : c ≠ 0) (X : Matrix (Fin n) (Fin n) ℝ) :
    (c • X)⁻¹ = c⁻¹ • X⁻¹ := by
  by_cases hX : IsUnit X
  · refine Matrix.inv_eq_right_inv ?_
    rw [smul_mul_smul_comm, mul_inv_cancel₀ hc,
      Matrix.mul_nonsing_inv X (X.isUnit_iff_isUnit_det.mp hX), one_smul]
  · have hnotX : ¬ IsUnit X.det := mt X.isUnit_iff_isUnit_det.mpr hX
    have hdet0 : X.det = 0 := by
      by_contra hne
      exact hnotX (Ne.isUnit hne)
    rw [Matrix.nonsing_inv_apply_not_isUnit X hnotX,
      Matrix.nonsing_inv_apply_not_isUnit (c • X)
        (by rw [Matrix.det_smul, hdet0, mul_zero]; exact not_isUnit_zero),
      smul_zero]

/-- For `ω ≠ 0`, `(ω⁻¹ • D, ω⁻¹ • D - A^h)` is a nonsingular matrix splitting of `A^h`. -/
theorem isMatrixSplitting_weightedJacobi (p : ℕ) {ω : ℝ} (hω : ω ≠ 0) :
    (fineStiffness p).IsMatrixSplitting (ω⁻¹ • stiffnessDiag p)
      (ω⁻¹ • stiffnessDiag p - fineStiffness p) := by
  obtain ⟨uD, huD⟩ := isUnit_stiffnessDiag p
  refine Matrix.isMatrixSplitting_iff.mpr ⟨?_, (sub_sub_cancel _ _).symm⟩
  rw [← huD]
  refine ⟨⟨ω⁻¹ • (uD : Matrix (Fin (2 * p + 1)) (Fin (2 * p + 1)) ℝ),
      ω • ((uD⁻¹ : Units _) : Matrix (Fin (2 * p + 1)) (Fin (2 * p + 1)) ℝ), ?_, ?_⟩, rfl⟩
  · rw [smul_mul_smul_comm, inv_mul_cancel₀ hω, one_smul, Units.mul_inv]
  · rw [smul_mul_smul_comm, mul_inv_cancel₀ hω, one_smul, Units.inv_mul]

/-- For `ω ≠ 0`, the single-step weighted-Jacobi matrix `R_J^ω` coincides with
`Matrix.splittingIterMatrix (ω⁻¹ • D) (ω⁻¹ • D - A^h)`. -/
theorem weightedJacobiStep_eq_splittingIterMatrix (p : ℕ) {ω : ℝ} (hω : ω ≠ 0) :
    weightedJacobiStep p ω =
      Matrix.splittingIterMatrix (ω⁻¹ • stiffnessDiag p)
        (ω⁻¹ • stiffnessDiag p - fineStiffness p) := by
  have hdet : IsUnit (stiffnessDiag p).det :=
    (stiffnessDiag p).isUnit_iff_isUnit_det.mp (isUnit_stiffnessDiag p)
  rw [Matrix.splittingIterMatrix_def, inv_smul_matrix (inv_ne_zero hω), inv_inv,
    Matrix.mul_sub, smul_mul_smul_comm, mul_inv_cancel₀ hω, one_smul,
    Matrix.nonsing_inv_mul _ hdet, smul_mul_assoc, weightedJacobiStep_def]

/-- `weightedJacobiStep p ω` coincides with the canonical `Matrix.weightedJacobiMatrix` of
`fineStiffness p`. -/
theorem weightedJacobiStep_eq_weightedJacobiMatrix (p : ℕ) (ω : ℝ) :
    weightedJacobiStep p ω = Matrix.weightedJacobiMatrix (fineStiffness p) ω := by
  rw [weightedJacobiStep_def, stiffnessDiag_def, Matrix.diagPart_def,
    Matrix.weightedJacobiMatrix_def]

/-- For `ω ≠ 0`, `weightedJacobiUpdate p ω f x` agrees with
`Matrix.splittingStep (ω⁻¹ • D) (ω⁻¹ • D - A^h) f x`. -/
theorem weightedJacobiUpdate_eq_splittingStep (p : ℕ) {ω : ℝ} (hω : ω ≠ 0)
    (f x : Fin (2 * p + 1) → ℝ) :
    weightedJacobiUpdate p ω f x =
      Matrix.splittingStep (ω⁻¹ • stiffnessDiag p)
        (ω⁻¹ • stiffnessDiag p - fineStiffness p) f x := by
  rw [Matrix.splittingStep_eq_splittingIterMatrix_mulVec_add,
    ← weightedJacobiStep_eq_splittingIterMatrix p hω, inv_smul_matrix (inv_ne_zero hω), inv_inv,
    Matrix.smul_mulVec, weightedJacobiUpdate_def]

/-- Any solution `u` of `A^h u = f` is a fixed point of `weightedJacobiUpdate p ω (A^h u)`. -/
theorem weightedJacobiUpdate_fixedPoint (p : ℕ) (ω : ℝ) (u : Fin (2 * p + 1) → ℝ) :
    weightedJacobiUpdate p ω (fineStiffness p *ᵥ u) u = u := by
  rw [weightedJacobiUpdate_def, weightedJacobiStep_def, Matrix.sub_mulVec, Matrix.one_mulVec,
    Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, sub_add_cancel]

/-- Single-step weighted-Jacobi error propagation `u - x^{(1)} = R_J^ω (u - x)`. -/
theorem sub_weightedJacobiUpdate (p : ℕ) (ω : ℝ) (u x : Fin (2 * p + 1) → ℝ) :
    u - weightedJacobiUpdate p ω (fineStiffness p *ᵥ u) x =
      weightedJacobiStep p ω *ᵥ (u - x) := by
  conv_lhs =>
    arg 1
    rw [← weightedJacobiUpdate_fixedPoint p ω u]
  rw [weightedJacobiUpdate_def, weightedJacobiUpdate_def, add_sub_add_right_eq_sub,
    ← Matrix.mulVec_sub]

/-- Multi-step weighted-Jacobi relaxation update applying weights `ω₁, …, ω_m` from right to
left (`x ↦ R_J^{ω₁} ⋯ R_J^{ω_m} x + …`). -/
@[expose] noncomputable def weightedJacobiMultiUpdate (p : ℕ) (ωs : List ℝ)
    (f x : Fin (2 * p + 1) → ℝ) : Fin (2 * p + 1) → ℝ :=
  ωs.foldr (fun ω y ↦ weightedJacobiUpdate p ω f y) x

/-- Definitional unfolding of `weightedJacobiMultiUpdate`. -/
theorem weightedJacobiMultiUpdate_def (p : ℕ) (ωs : List ℝ) (f x : Fin (2 * p + 1) → ℝ) :
    weightedJacobiMultiUpdate p ωs f x = ωs.foldr (fun ω y ↦ weightedJacobiUpdate p ω f y) x := by
  rfl

@[simp]
theorem weightedJacobiMultiUpdate_nil (p : ℕ) (f x : Fin (2 * p + 1) → ℝ) :
    weightedJacobiMultiUpdate p [] f x = x := by rfl

@[simp]
theorem weightedJacobiMultiUpdate_cons (p : ℕ) (ω : ℝ) (ωs : List ℝ)
    (f x : Fin (2 * p + 1) → ℝ) :
    weightedJacobiMultiUpdate p (ω :: ωs) f x =
      weightedJacobiUpdate p ω f (weightedJacobiMultiUpdate p ωs f x) := by rfl

/-- Multi-step weighted-Jacobi error propagation `u - S_J^{(m)}(x) = S_J(ω₁, …, ω_m) (u - x)`. -/
theorem sub_weightedJacobiMultiUpdate (p : ℕ) (ωs : List ℝ) (u x : Fin (2 * p + 1) → ℝ) :
    u - weightedJacobiMultiUpdate p ωs (fineStiffness p *ᵥ u) x =
      weightedJacobiSmoother p ωs *ᵥ (u - x) := by
  induction ωs with
  | nil => simp
  | cons ω ωs ih =>
    rw [weightedJacobiMultiUpdate_cons, sub_weightedJacobiUpdate, ih, Matrix.mulVec_mulVec,
      weightedJacobiSmoother_cons]

/-! ### 3. Two-Grid Iterative Update and Connection to `Matrix.twoGridErrorMatrix` -/

/-- `twoGridMatrix p ωs` is the `ν = 1` pre-smoothed two-grid error propagator
`Matrix.twoGridErrorMatrix (fineStiffness p) (prolongation1D p) (weightedJacobiSmoother p ωs) 1 1`
with trivial post-smoother `1`. -/
theorem twoGridMatrix_eq_twoGridErrorMatrix (p : ℕ) (ωs : List ℝ) :
    twoGridMatrix p ωs =
      Matrix.twoGridErrorMatrix (fineStiffness p) (prolongation1D p)
        (weightedJacobiSmoother p ωs) 1 1 := by
  rw [Matrix.twoGridErrorMatrix_one, Matrix.one_mul, ← restriction1D_def, ← twoGridMatrix_def]

/-- One two-grid V-cycle update with pre-smoothing `weightedJacobiMultiUpdate p ωs` followed by
Galerkin coarse-grid correction `I_{2h}^h (A^{2h})⁻¹ I_h^{2h} (f - A^h x_{\mathrm{smooth}})`. -/
@[expose] noncomputable def twoGridUpdate (p : ℕ) (ωs : List ℝ) (f x : Fin (2 * p + 1) → ℝ) :
    Fin (2 * p + 1) → ℝ :=
  let xSmooth := weightedJacobiMultiUpdate p ωs f x
  xSmooth +
    prolongation1D p *ᵥ
      ((coarseStiffness p)⁻¹ *ᵥ (restriction1D p *ᵥ (f - fineStiffness p *ᵥ xSmooth)))

/-- Definitional unfolding of `twoGridUpdate`. -/
theorem twoGridUpdate_def (p : ℕ) (ωs : List ℝ) (f x : Fin (2 * p + 1) → ℝ) :
    twoGridUpdate p ωs f x =
      let xSmooth := weightedJacobiMultiUpdate p ωs f x
      xSmooth +
        prolongation1D p *ᵥ
          ((coarseStiffness p)⁻¹ *ᵥ (restriction1D p *ᵥ (f - fineStiffness p *ᵥ xSmooth))) := by
  rfl

/-- Single-cycle two-grid error propagation `u - x^{(1)} = R^{TG} (u - x)`. -/
theorem sub_twoGridUpdate (p : ℕ) (ωs : List ℝ) (u x : Fin (2 * p + 1) → ℝ) :
    u - twoGridUpdate p ωs (fineStiffness p *ᵥ u) x = twoGridMatrix p ωs *ᵥ (u - x) := by
  let xSmooth := weightedJacobiMultiUpdate p ωs (fineStiffness p *ᵥ u) x
  have hres : fineStiffness p *ᵥ u - fineStiffness p *ᵥ xSmooth =
      fineStiffness p *ᵥ (u - xSmooth) := (Matrix.mulVec_sub _ _ _).symm
  rw [twoGridUpdate_def]
  dsimp only
  change u - (xSmooth + prolongation1D p *ᵥ
      ((coarseStiffness p)⁻¹ *ᵥ (restriction1D p *ᵥ
        (fineStiffness p *ᵥ u - fineStiffness p *ᵥ xSmooth)))) =
    twoGridMatrix p ωs *ᵥ (u - x)
  rw [hres, ← sub_sub, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, coarseStiffness_def,
    ← Matrix.amgCoarseCorrection_def, Matrix.mulVec_mulVec]
  conv_lhs =>
    arg 1
    rw [← Matrix.one_mulVec (u - xSmooth)]
  rw [← Matrix.sub_mulVec, ← Matrix.amgErrorPropagation_def,
    sub_weightedJacobiMultiUpdate, Matrix.mulVec_mulVec, ← twoGridMatrix_def]

/-- Any exact solution `u` of `A^h u = f` is a fixed point of `twoGridUpdate p ωs (A^h u)`. -/
theorem twoGridUpdate_fixedPoint (p : ℕ) (ωs : List ℝ) (u : Fin (2 * p + 1) → ℝ) :
    twoGridUpdate p ωs (fineStiffness p *ᵥ u) u = u := by
  have hsub := sub_twoGridUpdate p ωs u u
  rw [sub_self, Matrix.mulVec_zero, sub_eq_zero] at hsub
  exact hsub.symm

/-- `m`-cycle two-grid error propagation `u - x^{(m)} = (R^{TG})^m (u - x)`. -/
theorem sub_iterate_twoGridUpdate (p : ℕ) (ωs : List ℝ) (u x : Fin (2 * p + 1) → ℝ) (m : ℕ) :
    u - (twoGridUpdate p ωs (fineStiffness p *ᵥ u))^[m] x =
      (twoGridMatrix p ωs ^ m) *ᵥ (u - x) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', sub_twoGridUpdate, ih, Matrix.mulVec_mulVec, ← pow_succ']

/-- Two iterations of `twoGridUpdate` with weights `(ω₁, ω₂) = (1, 1 / 2)` recover the exact
discrete solution `(A^h)⁻¹ f` from an arbitrary initial vector `x`. -/
theorem twoGridUpdate_exact_weights_two_iter (p : ℕ) (f x : Fin (2 * p + 1) → ℝ) :
    (twoGridUpdate p [1, 1 / 2] f)^[2] x = (fineStiffness p)⁻¹ *ᵥ f := by
  let u := (fineStiffness p)⁻¹ *ᵥ f
  have hdet : IsUnit (fineStiffness p).det :=
    (fineStiffness p).isUnit_iff_isUnit_det.mp (isUnit_fineStiffness p)
  have hAu : fineStiffness p *ᵥ u = f := by
    dsimp only [u]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  have hsub := sub_iterate_twoGridUpdate p [1, 1 / 2] u x 2
  rw [hAu, (twoGridMatrix_exact_weights_sq_eq_zero p).2, Matrix.zero_mulVec, sub_eq_zero] at hsub
  exact hsub.symm

/-! ### 4. Unreduced Two-Grid Eigenvalue Quotient and Single-Step `ω = 2 / 3` Bounds -/

private lemma sin_modeAngle_pos' (p : ℕ) (k : Fin (2 * p + 1)) : 0 < Real.sin (modeAngle p k) := by
  have hpos : 0 < modeAngle p k := by
    rw [modeAngle_def]
    positivity
  have hlt : modeAngle p k < Real.pi := by
    rw [modeAngle_def, div_lt_iff₀ (by positivity)]
    have hk : (k.1 : ℝ) + 1 < (2 * p + 1 : ℕ) + 1 := by
      exact_mod_cast Nat.succ_lt_succ k.isLt
    nlinarith [Real.pi_pos]
  exact Real.sin_pos_of_pos_of_lt_pi hpos hlt

private lemma cos_modeAngle_pos' (p : ℕ) (k : Fin (2 * p + 1)) : 0 < Real.cos (modeAngle p k) := by
  rw [← sin_modeAngle_compMode]
  exact sin_modeAngle_pos' p (compMode p k)

/-- **Unreduced two-grid eigenvalue formula** (`manuscript.tex` §3, corrected factor `2` in
numerator): for `1 ≤ k ≤ (n - 3) / 2` (`k : Fin p`), `λ_k(R^{TG}) =`
`(2 sin⁴ θ_k λ_{n-1-k}(A^h) λ_k(S_J^m) + 2 cos⁴ θ_k λ_k(A^h) λ_{n-1-k}(S_J^m)) / λ_k(A^{2h})`. -/
theorem twoGridEig_eq_div_coarseEig (p : ℕ) (ωs : List ℝ) (k : Fin p) :
    let kf : Fin (2 * p + 1) := ⟨k.1, by omega⟩
    twoGridEig p ωs kf =
      (2 * Real.sin (modeAngle p kf) ^ 4 * fineEig p (compMode p kf) *
          weightedJacobiSmootherEig p ωs kf +
        2 * Real.cos (modeAngle p kf) ^ 4 * fineEig p kf *
          weightedJacobiSmootherEig p ωs (compMode p kf)) / coarseEig p k := by
  intro kf
  have hle : kf.1 ≤ p := Nat.le_of_lt k.isLt
  have hs : Real.sin (modeAngle p ⟨k.1, by omega⟩) ≠ 0 := ne_of_gt (sin_modeAngle_pos' p kf)
  have hc : Real.cos (modeAngle p ⟨k.1, by omega⟩) ≠ 0 := ne_of_gt (cos_modeAngle_pos' p kf)
  have hh : gridSpacing p ≠ 0 := gridSpacing_ne_zero p
  rw [twoGridEig_def]
  simp only [hle, ↓reduceIte]
  rw [(coarseEig_eq p k).1, fineEig_eq_four_div_sq_mul_sin_sq, fineEig_eq_four_div_sq_mul_sin_sq,
    sin_modeAngle_compMode]
  dsimp only [kf]
  field_simp
  ring

/-- Without the factor `2` in the numerator of `\eqref{eqn:twogrideigenvalue}`
(`manuscript.tex:442`), the unscaled quotient equals `(1 / 2) * twoGridEig p ωs kf`. -/
theorem twoGridEig_unscaled_div_coarseEig (p : ℕ) (ωs : List ℝ) (k : Fin p) :
    let kf : Fin (2 * p + 1) := ⟨k.1, by omega⟩
    (Real.sin (modeAngle p kf) ^ 4 * fineEig p (compMode p kf) *
        weightedJacobiSmootherEig p ωs kf +
      Real.cos (modeAngle p kf) ^ 4 * fineEig p kf *
        weightedJacobiSmootherEig p ωs (compMode p kf)) / coarseEig p k =
      (1 / 2) * twoGridEig p ωs kf := by
  intro kf
  rw [twoGridEig_eq_div_coarseEig p ωs k]
  ring

/-- Concrete `n = 5` (`p = 1`), `ω = 0` counterexample showing that the unscaled quotient in
`\eqref{eqn:twogrideigenvalue}` (`manuscript.tex:442`, `1 / 2`) differs from the true eigenvalue
`twoGridEig 1 [0] ⟨0, by omega⟩ = 1`. -/
theorem unscaled_twogrideigenvalue_ne_twoGridEig :
    let p : ℕ := 1
    let kf : Fin (2 * p + 1) := ⟨0, by omega⟩
    let k : Fin p := ⟨0, by omega⟩
    (Real.sin (modeAngle p kf) ^ 4 * fineEig p (compMode p kf) *
        weightedJacobiSmootherEig p [0] kf +
      Real.cos (modeAngle p kf) ^ 4 * fineEig p kf *
        weightedJacobiSmootherEig p [0] (compMode p kf)) / coarseEig p k ≠
      twoGridEig p [0] kf := by
  intro p kf k
  rw [twoGridEig_unscaled_div_coarseEig p [0] k]
  have heig : twoGridEig p [0] kf = 1 := by
    rw [twoGridEig_oneStep p 0 kf (by decide)]
    ring
  rw [heig]
  norm_num

/-- Strict upper bound `sin⁴(θ_k) + cos⁴(θ_k) < 1` for every interior fine mode `k`. -/
theorem sin_pow_four_add_cos_pow_four_lt_one (p : ℕ) (k : Fin (2 * p + 1)) :
    Real.sin (modeAngle p k) ^ 4 + Real.cos (modeAngle p k) ^ 4 < 1 := by
  have hpyth := Real.sin_sq_add_cos_sq (modeAngle p k)
  have hs : 0 < Real.sin (modeAngle p k) := sin_modeAngle_pos' p k
  have hc : 0 < Real.cos (modeAngle p k) := cos_modeAngle_pos' p k
  have hprod_pos : 0 < (Real.sin (modeAngle p k) * Real.cos (modeAngle p k)) ^ 2 :=
    sq_pos_of_pos (mul_pos hs hc)
  have hid : Real.sin (modeAngle p k) ^ 4 + Real.cos (modeAngle p k) ^ 4 =
      1 - 2 * (Real.sin (modeAngle p k) * Real.cos (modeAngle p k)) ^ 2 := by
    calc Real.sin (modeAngle p k) ^ 4 + Real.cos (modeAngle p k) ^ 4
        = (Real.sin (modeAngle p k) ^ 2 + Real.cos (modeAngle p k) ^ 2) ^ 2 -
            2 * (Real.sin (modeAngle p k) * Real.cos (modeAngle p k)) ^ 2 := by ring
      _ = 1 - 2 * (Real.sin (modeAngle p k) * Real.cos (modeAngle p k)) ^ 2 := by
            rw [hpyth, one_pow]
  linarith

/-- Monotonicity bound on the low band `k.1 ≤ p`: `sin⁴(θ_k) + cos⁴(θ_k)` is maximized at the
first mode `k = 0` (`1`-based `k = 1`). -/
theorem sin_pow_four_add_cos_pow_four_le_first (p : ℕ) (k : Fin (2 * p + 1)) (hk : k.1 ≤ p) :
    Real.sin (modeAngle p k) ^ 4 + Real.cos (modeAngle p k) ^ 4 ≤
      Real.sin (modeAngle p ⟨0, by omega⟩) ^ 4 + Real.cos (modeAngle p ⟨0, by omega⟩) ^ 4 := by
  have hid : ∀ θ : ℝ,
      Real.sin θ ^ 4 + Real.cos θ ^ 4 = 1 - (1 / 2) * Real.sin (2 * θ) ^ 2 := fun θ ↦ by
    have hpyth := Real.sin_sq_add_cos_sq θ
    rw [Real.sin_two_mul]
    calc Real.sin θ ^ 4 + Real.cos θ ^ 4
        = (Real.sin θ ^ 2 + Real.cos θ ^ 2) ^ 2 - 2 * (Real.sin θ * Real.cos θ) ^ 2 := by ring
      _ = 1 - (1 / 2) * (2 * Real.sin θ * Real.cos θ) ^ 2 := by rw [hpyth]; ring
  rw [hid, hid]
  have hle_ang : 2 * modeAngle p ⟨0, by omega⟩ ≤ 2 * modeAngle p k := by
    rw [modeAngle_def, modeAngle_def]
    refine mul_le_mul_of_nonneg_left ?_ zero_le_two
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    refine mul_le_mul_of_nonneg_right ?_ Real.pi_pos.le
    norm_num
  have hle_pi2 : 2 * modeAngle p k ≤ Real.pi / 2 := by
    rw [modeAngle_def]
    have hden : 2 * ((2 * p + 1 : ℕ) + 1 : ℝ) ≠ 0 := by positivity
    rw [show 2 * (((k.1 + 1 : ℝ) * Real.pi) / (2 * ((2 * p + 1 : ℕ) + 1))) =
        ((k.1 + 1 : ℝ) * Real.pi) / ((2 * p + 1 : ℕ) + 1) by field_simp,
      div_le_div_iff₀ (by positivity) two_pos]
    have hk_cast : (k.1 : ℝ) ≤ (p : ℝ) := Nat.cast_le.mpr hk
    push_cast
    nlinarith [Real.pi_pos]
  have h0_nonneg : -(Real.pi / 2) ≤ 2 * modeAngle p ⟨0, by omega⟩ := by
    have hpos : 0 < modeAngle p ⟨0, by omega⟩ := by
      rw [modeAngle_def]
      positivity
    linarith [Real.pi_pos]
  have hsin_le : Real.sin (2 * modeAngle p ⟨0, by omega⟩) ≤ Real.sin (2 * modeAngle p k) :=
    Real.sin_le_sin_of_le_of_le_pi_div_two h0_nonneg hle_pi2 hle_ang
  have hsin0_nonneg : 0 ≤ Real.sin (2 * modeAngle p ⟨0, by omega⟩) := by
    refine Real.sin_nonneg_of_nonneg_of_le_pi ?_ (by linarith [Real.pi_pos])
    rw [modeAngle_def]
    positivity
  have hsq_le : Real.sin (2 * modeAngle p ⟨0, by omega⟩) ^ 2 ≤
      Real.sin (2 * modeAngle p k) ^ 2 :=
    pow_le_pow_left₀ hsin0_nonneg hsin_le 2
  linarith

/-- At the middle mode `k.1 = p` (`k = (n - 1) / 2`) with `ω = 2 / 3`,
`λ_{(n-1)/2}(R^{TG}) = 1 / 3`. -/
theorem twoGridEig_oneStep_two_thirds_mid (p : ℕ) :
    twoGridEig p [2 / 3] ⟨p, by omega⟩ = 1 / 3 := by
  rw [twoGridEig_oneStep p (2 / 3) ⟨p, by omega⟩ le_rfl,
    (sin_pow_four_add_cos_pow_four_mid p).2]
  norm_num

/-- Strict spectral radius bound `|λ_k(R^{TG})| < 1 / 3` at `ω = 2 / 3` for every low mode
`k.1 < p`. -/
theorem abs_twoGridEig_oneStep_two_thirds_lt_of_lt (p : ℕ) (k : Fin (2 * p + 1)) (hk : k.1 < p) :
    |twoGridEig p [2 / 3] k| < 1 / 3 := by
  have hpyth := Real.sin_sq_add_cos_sq (modeAngle p k)
  have hdiff_ne : Real.sin (modeAngle p k) ^ 2 - Real.cos (modeAngle p k) ^ 2 ≠ 0 := by
    intro hdiff
    have hsin2 : Real.sin (modeAngle p k) ^ 2 = 1 / 2 := by linarith
    have hcos2 : Real.cos (modeAngle p k) ^ 2 = 1 / 2 := by linarith
    have hs_pos := sin_modeAngle_pos' p k
    have hc_pos := cos_modeAngle_pos' p k
    have hsin_eq_cos : Real.sin (modeAngle p k) = Real.cos (modeAngle p k) := by nlinarith
    have hang_pos : 0 < modeAngle p k := by
      rw [modeAngle_def]
      positivity
    have hang_lt : modeAngle p k < Real.pi / 2 := by
      rw [modeAngle_def, div_lt_div_iff₀ (by positivity) two_pos]
      have hk_lt : (k.1 : ℝ) + 1 < (2 * p + 1 : ℕ) + 1 := by
        exact_mod_cast Nat.succ_lt_succ k.isLt
      nlinarith [Real.pi_pos]
    have hmem1 : modeAngle p k ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
      Set.mem_Icc.mpr ⟨by linarith [Real.pi_pos], le_of_lt hang_lt⟩
    have hmem2 : modeAngle p (compMode p k) ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
      rw [modeAngle_compMode]
      exact Set.mem_Icc.mpr ⟨by linarith [Real.pi_pos], by linarith⟩
    have hang_eq := Real.injOn_sin hmem1 hmem2 (by rwa [sin_modeAngle_compMode])
    rw [modeAngle_compMode] at hang_eq
    have hang_val : modeAngle p k = Real.pi / 4 := by linarith
    rw [modeAngle_def] at hang_val
    have hden : (2 : ℝ) * ((2 * p + 1 : ℕ) + 1) ≠ 0 := by positivity
    have hmul := (div_eq_div_iff hden four_ne_zero).mp hang_val
    have hpi_eq : (((k.1 : ℝ) + 1) * 4) * Real.pi =
        (2 * ((2 * p + 1 : ℕ) + 1 : ℝ)) * Real.pi := by linarith
    have hcast : ((k.1 : ℝ) + 1) * 4 = 2 * ((2 * p + 1 : ℕ) + 1 : ℝ) :=
      mul_right_cancel₀ Real.pi_ne_zero hpi_eq
    push_cast at hcast
    have hnat : (k.1 + 1) * 4 = 2 * (2 * p + 1 + 1) := by exact_mod_cast hcast
    omega
  have hgt_half : 1 / 2 < Real.sin (modeAngle p k) ^ 4 + Real.cos (modeAngle p k) ^ 4 := by
    have hsq_pos : 0 < (Real.sin (modeAngle p k) ^ 2 - Real.cos (modeAngle p k) ^ 2) ^ 2 :=
      sq_pos_of_ne_zero hdiff_ne
    have hid : 2 * (Real.sin (modeAngle p k) ^ 4 + Real.cos (modeAngle p k) ^ 4) =
        (Real.sin (modeAngle p k) ^ 2 + Real.cos (modeAngle p k) ^ 2) ^ 2 +
          (Real.sin (modeAngle p k) ^ 2 - Real.cos (modeAngle p k) ^ 2) ^ 2 := by ring
    rw [hpyth, one_pow] at hid
    linarith
  have hlt_one := sin_pow_four_add_cos_pow_four_lt_one p k
  rw [twoGridEig_oneStep p (2 / 3) k (Nat.le_of_lt hk), abs_lt]
  constructor <;> linarith

/-! ### 5. Section 4 Eigenbasis Completeness and Reduced Modal Error Expansion -/

/-- The first two-grid eigenvector `b₁` (`k = 0` in 0-based indexing) couples the smoothest and
most oscillatory fine sine modes: `b₁ = v₁^h + v_{n-2}^h`. -/
theorem twoGridEigenvector_first_eq (p : ℕ) (ωs : List ℝ) :
    twoGridEigenvector p ωs ⟨0, by omega⟩ =
      fineSineMode p ⟨0, by omega⟩ + fineSineMode p ⟨2 * p, by omega⟩ := by
  rw [twoGridEigenvector_def]
  have h0 : (⟨0, by omega⟩ : Fin (2 * p + 1)).1 ≤ p := Nat.zero_le p
  have hcomp : compMode p ⟨0, by omega⟩ = ⟨2 * p, by omega⟩ := by
    apply Fin.ext
    rw [val_compMode]
    dsimp only
    omega
  simp only [h0, ↓reduceIte, twoGridCoeffOne_eq_one, one_smul, hcomp]

/-- The middle fine sine mode `v_{(n-1)/2}^h` (`k.1 = p`) is itself an eigenvector of `R^{TG}`
with eigenvalue `λ_{(n-1)/2}(R^{TG})`. -/
theorem mulVec_twoGridMatrix_mid (p : ℕ) (ωs : List ℝ) :
    twoGridMatrix p ωs *ᵥ fineSineMode p ⟨p, by omega⟩ =
      twoGridEig p ωs ⟨p, by omega⟩ • fineSineMode p ⟨p, by omega⟩ := by
  have hcomp_self : compMode p ⟨p, by omega⟩ = ⟨p, by omega⟩ := by
    apply Fin.ext
    rw [val_compMode]
    dsimp only
    omega
  have h := mulVec_twoGridMatrix_twoGridEigenvector p ωs ⟨p, by omega⟩ (fun hlt ↦ by
    dsimp only at hlt
    omega)
  rw [twoGridEigenvector_def] at h
  simp only [le_rfl, ↓reduceIte, twoGridCoeffOne_eq_one, one_smul, hcomp_self] at h
  ext i
  have hi := congrFun h i
  rw [Matrix.mulVec_add, Pi.add_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul] at hi
  simp only [Pi.smul_apply, smul_eq_mul]
  linarith

/-- Reduced form of the Section 4 error equation using `twoGridEigenvectorReduced` and
`c₁ = 1`. -/
theorem error_expansion_iter_reduced (p : ℕ) (ωs : List ℝ) (d : Fin (2 * p + 1) → ℝ)
    (hdenom : ∀ k : Fin (2 * p + 1), p < k.1 → weightedJacobiSmootherEig p ωs (compMode p k) ≠ 0)
    {m : ℕ} (hm : 1 ≤ m) :
    (twoGridMatrix p ωs ^ m) *ᵥ
        (∑ k : Fin (2 * p + 1), d k • twoGridEigenvectorReduced p ωs k) =
      (∑ k ∈ Finset.univ.filter (fun k : Fin (2 * p + 1) ↦ k.1 ≤ p),
        (d k * twoGridEig p ωs k ^ m) • fineSineMode p k) +
      (∑ k ∈ Finset.univ.filter (fun k : Fin (2 * p + 1) ↦ p ≤ k.1),
        (d (compMode p k) * twoGridEig p ωs (compMode p k) ^ m) • fineSineMode p k) := by
  simp_rw [twoGridEigenvectorReduced_eq]
  rw [error_expansion_iter p ωs d hdenom hm]
  simp only [twoGridCoeffOne_eq_one, mul_one]

private lemma fineSineMode_expansion (p : ℕ) (e : Fin (2 * p + 1) → ℝ) :
    e = ∑ k : Fin (2 * p + 1),
      ((2 / ((2 * p + 1 : ℝ) + 1)) * dotProduct e (fineSineMode p k)) • fineSineMode p k := by
  ext r
  rw [Finset.sum_apply]
  have hterm : ∀ k : Fin (2 * p + 1),
      (((2 / ((2 * p + 1 : ℝ) + 1)) * dotProduct e (fineSineMode p k)) • fineSineMode p k) r =
        ∑ j : Fin (2 * p + 1),
          (Matrix.dstOneMatrix (2 * p + 1) r k * Matrix.dstOneMatrix (2 * p + 1) k j) * e j := by
    intro k
    have hcast : ((2 * p + 1 : ℕ) : ℝ) + 1 = (2 * p + 1 : ℝ) + 1 := by push_cast; ring
    have hcomm1 : Matrix.discreteSineMode (2 * p + 1) k r =
        Matrix.discreteSineMode (2 * p + 1) r k := by
      simp only [Matrix.discreteSineMode_apply, mul_comm (k.1 + 1)]
    have hsq : Real.sqrt (2 / ((2 * p + 1 : ℝ) + 1)) * Real.sqrt (2 / ((2 * p + 1 : ℝ) + 1)) =
        2 / ((2 * p + 1 : ℝ) + 1) := Real.mul_self_sqrt (by positivity)
    simp only [Pi.smul_apply, smul_eq_mul, dotProduct, fineSineMode_def]
    rw [mul_comm _ (Matrix.discreteSineMode (2 * p + 1) k r), ← mul_assoc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hcomm2 : Matrix.discreteSineMode (2 * p + 1) j k =
        Matrix.discreteSineMode (2 * p + 1) k j := by
      simp only [Matrix.discreteSineMode_apply, mul_comm (j.1 + 1)]
    calc Matrix.discreteSineMode (2 * p + 1) k r * (2 / ((2 * p + 1 : ℝ) + 1)) *
            (e j * Matrix.discreteSineMode (2 * p + 1) k j)
        = (Real.sqrt (2 / ((2 * p + 1 : ℝ) + 1)) * Real.sqrt (2 / ((2 * p + 1 : ℝ) + 1))) *
            (Matrix.discreteSineMode (2 * p + 1) r k *
              Matrix.discreteSineMode (2 * p + 1) k j) * e j := by
            rw [hsq, hcomm1]
            ring
      _ = (Matrix.dstOneMatrix (2 * p + 1) r k * Matrix.dstOneMatrix (2 * p + 1) k j) * e j := by
            simp only [Matrix.dstOneMatrix_apply, hcast]
            rw [hcomm1, hcomm2]
            ring
  rw [Finset.sum_congr rfl fun k _ ↦ hterm k, Finset.sum_comm]
  have hinner : ∀ j : Fin (2 * p + 1),
      (∑ k : Fin (2 * p + 1),
        (Matrix.dstOneMatrix (2 * p + 1) r k * Matrix.dstOneMatrix (2 * p + 1) k j) * e j) =
        if r = j then e j else 0 := fun j ↦ by
    rw [← Finset.sum_mul]
    have hmul := congrFun (congrFun (Matrix.dstOneMatrix_mul_self (2 * p + 1)) r) j
    rw [Matrix.mul_apply, Matrix.one_apply] at hmul
    rw [hmul]
    split_ifs <;> ring
  rw [Finset.sum_congr rfl fun j _ ↦ hinner j]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

private lemma sum_fin_split_compMode {V : Type*} [AddCommMonoid V] (p : ℕ)
    (f : Fin (2 * p + 1) → V) :
    (∑ k : Fin (2 * p + 1), f k) =
      (∑ k ∈ Finset.univ.filter (fun k : Fin (2 * p + 1) ↦ k.1 < p),
        (f k + f (compMode p k))) + f ⟨p, by omega⟩ := by
  let S_lo := Finset.univ.filter (fun k : Fin (2 * p + 1) ↦ k.1 < p)
  let S_hi := Finset.univ.filter (fun k : Fin (2 * p + 1) ↦ p < k.1)
  have hpart : (Finset.univ : Finset (Fin (2 * p + 1))) =
      insert ⟨p, by omega⟩ (S_lo ∪ S_hi) := by
    ext k
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, Finset.mem_filter,
      true_and, S_lo, S_hi]
    constructor
    · intro _
      by_cases h1 : k.1 < p
      · exact Or.inr (Or.inl h1)
      · by_cases h2 : k.1 = p
        · exact Or.inl (Fin.ext h2)
        · exact Or.inr (Or.inr (by omega))
    · intro _
      trivial
  have hnotmem : (⟨p, by omega⟩ : Fin (2 * p + 1)) ∉ S_lo ∪ S_hi := by
    simp [S_lo, S_hi]
  have hdisj : Disjoint S_lo S_hi := by
    rw [Finset.disjoint_filter]
    intro k _ h1 h2
    omega
  have hbij : ∑ k ∈ S_hi, f k = ∑ k ∈ S_lo, f (compMode p k) := by
    refine Finset.sum_bij (fun k _ ↦ compMode p k) ?_ ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, val_compMode, S_hi, S_lo] at hk ⊢
      omega
    · intro k₁ _ k₂ _ h
      calc k₁ = compMode p (compMode p k₁) := (compMode_compMode p k₁).symm
        _ = compMode p (compMode p k₂) := by rw [h]
        _ = k₂ := compMode_compMode p k₂
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, S_lo] at hk
      refine ⟨compMode p k, ?_, compMode_compMode p k⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, val_compMode, S_hi]
      omega
    · intro k _
      exact congrArg f (compMode_compMode p k).symm
  conv_lhs => rw [hpart]
  rw [Finset.sum_insert hnotmem, Finset.sum_union hdisj, hbij, ← Finset.sum_add_distrib, add_comm]

/-- **Section 4 Eigenbasis Completeness**: when `λ_k(S_J^m) ≠ 0` and `λ_k(R^{TG}) ≠ 0` for all
`1 ≤ k ≤ (n - 3) / 2` (`k : Fin p`), every error vector `e ∈ ℝ^{2p+1}` is a linear combination
`e = ∑ k, d k • twoGridEigenvector p ωs k` of the two-grid eigenvectors. -/
theorem exists_error_expansion_in_twoGridEigenvectors (p : ℕ) (ωs : List ℝ)
    (hdenom : ∀ k : Fin p, weightedJacobiSmootherEig p ωs ⟨k.1, by omega⟩ ≠ 0)
    (heig : ∀ k : Fin p, twoGridEig p ωs ⟨k.1, by omega⟩ ≠ 0)
    (e : Fin (2 * p + 1) → ℝ) :
    ∃ d : Fin (2 * p + 1) → ℝ, e = ∑ k : Fin (2 * p + 1), d k • twoGridEigenvector p ωs k := by
  let α : Fin (2 * p + 1) → ℝ := fun k ↦
    (2 / ((2 * p + 1 : ℝ) + 1)) * dotProduct e (fineSineMode p k)
  let d : Fin (2 * p + 1) → ℝ := fun k ↦
    if hk : k.1 < p then
      (α k - twoGridCoeffTwo p ωs (compMode p k) * α (compMode p k)) /
        (1 - twoGridCoeffTwo p ωs (compMode p k))
    else if k.1 = p then
      α k / 2
    else
      (α k - α (compMode p k)) / (1 - twoGridCoeffTwo p ωs k)
  refine ⟨d, ?_⟩
  rw [fineSineMode_expansion p e, sum_fin_split_compMode p (fun k ↦ α k • fineSineMode p k),
    sum_fin_split_compMode p (fun k ↦ d k • twoGridEigenvector p ωs k)]
  congr 1
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    let k' := compMode p k
    have hk'_gt : p < k'.1 := by
      dsimp only [k']
      rw [val_compMode]
      omega
    have hk_le : k.1 ≤ p := Nat.le_of_lt hk
    have hk'_not_le : ¬ k'.1 ≤ p := Nat.not_le.mpr hk'_gt
    have hk'_not_lt : ¬ k'.1 < p := Nat.not_lt.mpr (Nat.le_of_lt hk'_gt)
    have hk'_ne_p : k'.1 ≠ p := Nat.ne_of_gt hk'_gt
    have hcomp_k' : compMode p k' = k := compMode_compMode p k
    have hsin_k : Real.sin (modeAngle p k) ≠ 0 := ne_of_gt (sin_modeAngle_pos' p k)
    have hμ_k : weightedJacobiSmootherEig p ωs k ≠ 0 := hdenom ⟨k.1, hk⟩
    have heig_k : twoGridEig p ωs k ≠ 0 := heig ⟨k.1, hk⟩
    rw [twoGridEig_def] at heig_k
    simp only [hk_le, ↓reduceIte] at heig_k
    have h1mc : 1 - twoGridCoeffTwo p ωs k' ≠ 0 := by
      rw [twoGridCoeffTwo_def]
      dsimp only [k']
      rw [hcomp_k', sin_modeAngle_compMode, cos_modeAngle_compMode]
      have hden_c2 : Real.sin (modeAngle p k) ^ 2 * weightedJacobiSmootherEig p ωs k ≠ 0 :=
        mul_ne_zero (pow_ne_zero 2 hsin_k) hμ_k
      rw [sub_neg_eq_add, one_add_div hden_c2]
      refine div_ne_zero (fun hnum ↦ heig_k ?_) hden_c2
      linear_combination hnum
    have hdk : d k =
        (α k - twoGridCoeffTwo p ωs k' * α k') / (1 - twoGridCoeffTwo p ωs k') := by
      dsimp only [d]
      split_ifs
      rfl
    have hdk' : d k' = (α k' - α k) / (1 - twoGridCoeffTwo p ωs k') := by
      dsimp only [d]
      split_ifs
      rw [hcomp_k']
    have hbk : twoGridEigenvector p ωs k = fineSineMode p k + fineSineMode p k' := by
      rw [twoGridEigenvector_def]
      simp only [hk_le, ↓reduceIte, twoGridCoeffOne_eq_one, one_smul, k']
    have hbk' : twoGridEigenvector p ωs k' =
        fineSineMode p k' + twoGridCoeffTwo p ωs k' • fineSineMode p k := by
      rw [twoGridEigenvector_def]
      simp only [hk'_not_le, ↓reduceIte, hcomp_k']
    rw [hdk, hdk', hbk, hbk', smul_add, smul_add, smul_smul,
      add_comm (((α k' - α k) / (1 - twoGridCoeffTwo p ωs k')) • fineSineMode p k'),
      add_add_add_comm, ← add_smul, ← add_smul]
    congr 1
    · congr 1
      field_simp [h1mc]
      ring
    · congr 1
      field_simp [h1mc]
      ring
  · have hdp : d ⟨p, by omega⟩ = α ⟨p, by omega⟩ / 2 := by
      change (if hk : (⟨p, by omega⟩ : Fin (2 * p + 1)).1 < p then _
        else if (⟨p, by omega⟩ : Fin (2 * p + 1)).1 = p then α ⟨p, by omega⟩ / 2
        else _) = α ⟨p, by omega⟩ / 2
      split_ifs with h1 h2
      · dsimp only at h1; omega
      · rfl
      · exact absurd rfl h2
    have hcomp_p : compMode p ⟨p, by omega⟩ = ⟨p, by omega⟩ := by
      apply Fin.ext
      rw [val_compMode]
      dsimp only
      omega
    have hbp : twoGridEigenvector p ωs ⟨p, by omega⟩ =
        (2 : ℝ) • fineSineMode p ⟨p, by omega⟩ := by
      rw [twoGridEigenvector_def]
      simp only [le_rfl, ↓reduceIte, twoGridCoeffOne_eq_one, one_smul, hcomp_p, ← two_smul ℝ]
    rw [hdp, hbp, smul_smul, div_mul_cancel₀ _ two_ne_zero]

/-- At `(ω₁, ω₂) = (1, 1 / 2)` for every odd `n = 2p + 3 ≥ 5` (`1 ≤ p`), eigenvector
coalescence prevents expanding the antisymmetric mode `v₁^h - v_{n-2}^h` as a linear
combination of `{twoGridEigenvector p [1, 1 / 2] k}`. -/
theorem not_exists_error_expansion_exact_weights (p : ℕ) (hp : 1 ≤ p) :
    ¬ ∃ d : Fin (2 * p + 1) → ℝ,
      fineSineMode p ⟨0, by omega⟩ - fineSineMode p (compMode p ⟨0, by omega⟩) =
        ∑ k : Fin (2 * p + 1), d k • twoGridEigenvector p [1, 1 / 2] k := by
  rintro ⟨d, hd⟩
  let kf : Fin (2 * p + 1) := ⟨0, by omega⟩
  let k0 : Fin p := ⟨0, hp⟩
  have hmul := congrArg (twoGridMatrix p [1, 1 / 2] *ᵥ ·) hd
  rw [Matrix.mulVec_sum] at hmul
  have hrhs : (∑ k : Fin (2 * p + 1),
      twoGridMatrix p [1, 1 / 2] *ᵥ (d k • twoGridEigenvector p [1, 1 / 2] k)) = 0 := by
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [Matrix.mulVec_smul, (twoGridMatrix_exact_weights_sq_eq_zero p).1 k, smul_zero]
  have hsym : twoGridMatrix p [1, 1 / 2] *ᵥ
      (fineSineMode p kf + fineSineMode p (compMode p kf)) = 0 := by
    have h0 := (twoGridMatrix_exact_weights_sq_eq_zero p).1 kf
    rw [twoGridEigenvector_def] at h0
    have hle : kf.1 ≤ p := Nat.zero_le p
    simp only [hle, ↓reduceIte, twoGridCoeffOne_eq_one, one_smul] at h0
    exact h0
  have hlhs_sub : twoGridMatrix p [1, 1 / 2] *ᵥ
      (fineSineMode p kf - fineSineMode p (compMode p kf)) =
      (2 : ℝ) • (twoGridMatrix p [1, 1 / 2] *ᵥ fineSineMode p kf) := by
    have hvec : fineSineMode p kf - fineSineMode p (compMode p kf) =
        (2 : ℝ) • fineSineMode p kf - (fineSineMode p kf + fineSineMode p (compMode p kf)) := by
      ext i
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hvec, Matrix.mulVec_sub, hsym, sub_zero, Matrix.mulVec_smul]
  have hpair := mulVec_twoGridMatrix_coupled_pair p [1, 1 / 2] k0 0
  simp only [zero_smul, add_zero, zero_mul] at hpair
  have hk0_eq : (⟨k0.1, by omega⟩ : Fin (2 * p + 1)) = kf := Fin.ext rfl
  rw [hk0_eq] at hpair
  have hce : coarseEig p k0 ≠ 0 := ne_of_gt (coarseEig_pos p k0)
  have hce_expand : coarseEig p k0 =
      2 * fineEig p kf * Real.cos (modeAngle p kf) ^ 4 +
        2 * fineEig p (compMode p kf) * Real.sin (modeAngle p kf) ^ 4 := by
    rw [coarseEig_def, hk0_eq]
  have hrel_eig : fineEig p (compMode p kf) * Real.sin (modeAngle p kf) ^ 2 =
      fineEig p kf * Real.cos (modeAngle p kf) ^ 2 := by
    rw [fineEig_eq_four_div_sq_mul_sin_sq, fineEig_eq_four_div_sq_mul_sin_sq,
      sin_modeAngle_compMode]
    ring
  have heq_coeff :
      weightedJacobiSmootherEig p [1, 1 / 2] kf -
          2 * Real.cos (modeAngle p kf) ^ 4 * fineEig p kf *
            weightedJacobiSmootherEig p [1, 1 / 2] kf / coarseEig p k0 =
        2 * Real.sin (modeAngle p kf) ^ 2 * Real.cos (modeAngle p kf) ^ 2 *
          fineEig p kf * weightedJacobiSmootherEig p [1, 1 / 2] kf / coarseEig p k0 := by
    rw [hce_expand]
    have hden : 2 * fineEig p kf * Real.cos (modeAngle p kf) ^ 4 +
        2 * fineEig p (compMode p kf) * Real.sin (modeAngle p kf) ^ 4 ≠ 0 := by
      rw [← hce_expand]; exact hce
    rw [sub_div' hden, div_eq_div_iff hden hden]
    linear_combination
      2 * (2 * fineEig p kf * Real.cos (modeAngle p kf) ^ 4 +
        2 * fineEig p (compMode p kf) * Real.sin (modeAngle p kf) ^ 4) *
      weightedJacobiSmootherEig p [1, 1 / 2] kf * Real.sin (modeAngle p kf) ^ 2 * hrel_eig
  let c : ℝ := 2 * Real.sin (modeAngle p kf) ^ 2 * Real.cos (modeAngle p kf) ^ 2 *
    fineEig p kf * weightedJacobiSmootherEig p [1, 1 / 2] kf / coarseEig p k0
  have hlow : twoGridMatrix p [1, 1 / 2] *ᵥ fineSineMode p kf =
      c • (fineSineMode p kf + fineSineMode p (compMode p kf)) := by
    rw [hpair, heq_coeff]
    simp only [zero_add]
    rw [← smul_add]
  have hc_ne : c ≠ 0 := by
    have hs : Real.sin (modeAngle p kf) ≠ 0 := ne_of_gt (sin_modeAngle_pos' p kf)
    have hc_cos : Real.cos (modeAngle p kf) ≠ 0 := ne_of_gt (cos_modeAngle_pos' p kf)
    have hfe : fineEig p kf ≠ 0 := ne_of_gt (fineEig_pos p kf)
    have hcomp_ne : (compMode p kf).1 ≠ p := by
      rw [val_compMode]
      dsimp only [kf]
      omega
    have hμ : weightedJacobiSmootherEig p [1, 1 / 2] kf ≠ 0 := by
      have h := (smootherEig_exact_weights_compMode_ne_zero p (compMode p kf) hcomp_ne).1
      rwa [compMode_compMode] at h
    refine div_ne_zero ?_ hce
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero
      (mul_ne_zero two_ne_zero (pow_ne_zero 2 hs)) (pow_ne_zero 2 hc_cos)) hfe) hμ
  have hvec_ne : fineSineMode p kf + fineSineMode p (compMode p kf) ≠ 0 := by
    have hb := twoGridEigenvector_ne_zero p [1, 1 / 2] kf
    rw [twoGridEigenvector_def] at hb
    have hle : kf.1 ≤ p := Nat.zero_le p
    simp only [hle, ↓reduceIte, twoGridCoeffOne_eq_one, one_smul] at hb
    exact hb
  rw [hlhs_sub, hlow, smul_smul, hrhs] at hmul
  exact smul_ne_zero (mul_ne_zero two_ne_zero hc_ne) hvec_ne hmul

/-- Counterexample showing that in the Section 4 error equation (`manuscript.tex:570-572`),
the oscillatory-band coefficients `l_k` cannot be chosen independently of `d` (choosing
`l_k = 0` fails already at `n = 3`, `p = 0`, `m = 1`). -/
theorem error_expansion_iter_arbitrary_osc_coeff_false :
    ∃ (p : ℕ) (ωs : List ℝ) (d l : Fin (2 * p + 1) → ℝ) (m : ℕ), 1 ≤ m ∧
      (twoGridMatrix p ωs ^ m) *ᵥ
          (∑ k : Fin (2 * p + 1), d k • twoGridEigenvector p ωs k) ≠
        (∑ k ∈ Finset.univ.filter (fun k : Fin (2 * p + 1) ↦ k.1 ≤ p),
          (d k * twoGridEig p ωs k ^ m) • fineSineMode p k) +
        (∑ k ∈ Finset.univ.filter (fun k : Fin (2 * p + 1) ↦ p ≤ k.1),
          (l k * twoGridEig p ωs (compMode p k) ^ m *
            twoGridCoeffOne p (compMode p k)) • fineSineMode p k) := by
  refine ⟨0, [0], fun _ ↦ 1, fun _ ↦ 0, 1, le_rfl, ?_⟩
  have heig_val : twoGridEig 0 [0] ⟨0, by omega⟩ = 1 := by
    rw [twoGridEig_oneStep 0 0 ⟨0, by omega⟩ le_rfl]
    ring
  have hmul_eq : (twoGridMatrix 0 [0] ^ 1) *ᵥ
      (∑ k : Fin 1, (1 : ℝ) • twoGridEigenvector 0 [0] k) =
      (2 : ℝ) • fineSineMode 0 ⟨0, by omega⟩ := by
    have hsum1 : (∑ k : Fin 1, (1 : ℝ) • twoGridEigenvector 0 [0] k) =
        twoGridEigenvector 0 [0] ⟨0, by omega⟩ := by
      rw [Fin.sum_univ_one, one_smul]
      rfl
    rw [pow_one, hsum1,
      mulVec_twoGridMatrix_twoGridEigenvector 0 [0] ⟨0, by omega⟩ (fun h ↦ by omega),
      heig_val, one_smul, twoGridEigenvector_def]
    have hcomp : compMode 0 ⟨0, by omega⟩ = ⟨0, by omega⟩ := Fin.ext (by simp)
    simp only [le_rfl, ↓reduceIte, twoGridCoeffOne_eq_one, one_smul, hcomp, ← two_smul ℝ]
  have hrhs_eq :
      (∑ k ∈ Finset.univ.filter (fun k : Fin 1 ↦ k.1 ≤ 0),
        ((1 : ℝ) * twoGridEig 0 [0] k ^ 1) • fineSineMode 0 k) +
      (∑ k ∈ Finset.univ.filter (fun k : Fin 1 ↦ 0 ≤ k.1),
        ((0 : ℝ) * twoGridEig 0 [0] (compMode 0 k) ^ 1 *
          twoGridCoeffOne 0 (compMode 0 k)) • fineSineMode 0 k) =
      fineSineMode 0 ⟨0, by omega⟩ := by
    have hf1 : Finset.univ.filter (fun k : Fin 1 ↦ k.1 ≤ 0) = {⟨0, by omega⟩} := by
      ext k; fin_cases k; simp
    have hf2 : Finset.univ.filter (fun k : Fin 1 ↦ 0 ≤ k.1) = {⟨0, by omega⟩} := by
      ext k; fin_cases k; simp
    rw [hf1, hf2, Finset.sum_singleton, Finset.sum_singleton, heig_val]
    simp
  rw [hmul_eq, hrhs_eq]
  intro heq
  have hzero : fineSineMode 0 ⟨0, by omega⟩ = 0 := by
    ext i
    have hi := congrFun heq i
    simp only [Pi.smul_apply, smul_eq_mul] at hi
    rw [Pi.zero_apply]
    linarith
  exact fineSineMode_ne_zero 0 ⟨0, by omega⟩ hzero

/-- Combined Section 4 modal error theorem: under the non-vanishing conditions on
`λ_k(S_J^m)` and `λ_k(R^{TG})`, every error vector `e` expands in `{b_k}` and satisfies
the smooth-plus-oscillatory modal decomposition after `m ≥ 1` iterations. -/
theorem error_equation_of_error (p : ℕ) (ωs : List ℝ)
    (hdenom : ∀ k : Fin p, weightedJacobiSmootherEig p ωs ⟨k.1, by omega⟩ ≠ 0)
    (heig : ∀ k : Fin p, twoGridEig p ωs ⟨k.1, by omega⟩ ≠ 0)
    (e : Fin (2 * p + 1) → ℝ) :
    ∃ d : Fin (2 * p + 1) → ℝ,
      (e = ∑ k : Fin (2 * p + 1), d k • twoGridEigenvector p ωs k) ∧
      ∀ m : ℕ, 1 ≤ m →
        (twoGridMatrix p ωs ^ m) *ᵥ e =
          (∑ k ∈ Finset.univ.filter (fun k : Fin (2 * p + 1) ↦ k.1 ≤ p),
            (d k * twoGridEig p ωs k ^ m) • fineSineMode p k) +
          (∑ k ∈ Finset.univ.filter (fun k : Fin (2 * p + 1) ↦ p ≤ k.1),
            (d (compMode p k) * twoGridEig p ωs (compMode p k) ^ m) • fineSineMode p k) := by
  obtain ⟨d, hd⟩ := exists_error_expansion_in_twoGridEigenvectors p ωs hdenom heig e
  refine ⟨d, hd, fun m hm ↦ ?_⟩
  rw [hd, error_expansion_iter p ωs d _ hm]
  · simp only [twoGridCoeffOne_eq_one, mul_one]
  · intro k hk
    have hlt : (compMode p k).1 < p := by
      rw [val_compMode]
      omega
    have heq : (⟨(compMode p k).1, by omega⟩ : Fin (2 * p + 1)) = compMode p k := Fin.ext rfl
    simpa only [heq] using hdenom ⟨(compMode p k).1, hlt⟩

end Papers.arxiv_2101_12005
