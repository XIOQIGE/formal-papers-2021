module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sven Klaassen, "A Note on High-Dimensional Confidence Regions", arXiv:2105.09028 (2021-05-19,
manuscript version August 2020), https://arxiv.org/abs/2105.09028. Original paper copyright (c)
2021 Sven Klaassen, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2105_09028.ConfidenceRegions

import PaperLib.Probability.GaussianTail.MillsRatio
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Pi

/-!
# Matrix Operator-Norm and Quantile-Bound Errata Counterexamples

Compiling counterexamples documenting matrix operator-norm and quantile upper-bound discrepancies in
Sven Klaassen, *A Note on High-Dimensional Confidence Regions* (`arXiv:2105.09028`, manuscript
version August 2020), `HDCR/main_section.tex`:

1. **Line 83 (matrix $\ell_p$ operator norm vs. $\ell_2$ operator norm)**:
   - `Papers.arxiv_2105_09028.errata_line83_matrix_lp_opNorm_counterexample`: for the
     positive-definite covariance matrix $S = (I_4 + \frac{3}{8} H_4)^2$,
     $\|\Sigma_k^{1/2}\|_2 = \sqrt{\lambda_{\max}} = 7/4$ while $\|\Sigma_k^{1/2}\|_4 > 7/4$.
2. **Lines 91--93 (matrix $(2, p)$ operator norm bound)**:
   - `Papers.arxiv_2105_09028.errata_line93_opNorm_two_p_counterexample`:
     $\|I_2\|_{2, 4} = 1 > 2^{1/4 - 1/2}$.
3. **Lines 110 and 114 ($c_\alpha^{(p)}$ upper bounds for $p > 2$)**:
   - `Papers.arxiv_2105_09028.errata_line110_bound_counterexample`: for $s = 16, p = 4,
     \alpha = 1/4, \Sigma = I_{16l}$, eventually $c_\alpha^{(4)}$ exceeds the line 110 bound.
   - `Papers.arxiv_2105_09028.errata_line114_uniform_C_counterexample`: for any $C > 0$, choosing
     $s$ large makes $C s^{1/4 - 1/2}\sqrt{\log(sl)} < c_{1/4}^{(4)}$ eventually in $l$.

## Main declarations

- `Papers.arxiv_2105_09028.hadamard4`, `Papers.arxiv_2105_09028.hadamardSqrtMatrix`,
  `Papers.arxiv_2105_09028.errata_line83_matrix_lp_opNorm_counterexample`
- `Papers.arxiv_2105_09028.errata_line93_opNorm_two_p_counterexample`
- `Papers.arxiv_2105_09028.errata_line110_bound_counterexample`
- `Papers.arxiv_2105_09028.errata_line114_uniform_C_counterexample`

## Source correspondence

Corresponds to `HDCR/main_section.tex` (lines 83, 91--93, 110, 114).

## Source notes

All counterexamples above address printed claims in
`HDCR/main_section.tex`; see `Papers/arxiv_2105_09028/README.md`
(`## Formalization Notes`).
-/

public section

noncomputable section

namespace Papers.arxiv_2105_09028

open Filter Finset Function Matrix MeasureTheory ProbabilityTheory Real Set
open scoped MatrixOrder NNReal

/-! ### Matrix operator-norm counterexamples (lines 83 and 93) -/

/-- The `4 × 4` symmetric Walsh--Hadamard matrix with entries `(-1) ^ (i₀ j₀ + i₁ j₁)`. -/
@[expose] def hadamard4 : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦ (-1 : ℝ) ^ ((i.1 % 2) * (j.1 % 2) + (i.1 / 2) * (j.1 / 2))

/-- Definitional expansion of `hadamard4`. -/
theorem hadamard4_def :
    hadamard4 =
      Matrix.of fun (i j : Fin 4) ↦
        (-1 : ℝ) ^ ((i.1 % 2) * (j.1 % 2) + (i.1 / 2) * (j.1 / 2)) :=
  rfl

/-- Entrywise evaluation of `hadamard4`. -/
@[simp, grind =]
theorem hadamard4_apply (i j : Fin 4) :
    hadamard4 i j = (-1 : ℝ) ^ ((i.1 % 2) * (j.1 % 2) + (i.1 / 2) * (j.1 / 2)) :=
  rfl

/-- `hadamard4` is symmetric. -/
theorem isSymm_hadamard4 : hadamard4.IsSymm := by
  refine IsSymm.ext fun i j ↦ ?_
  simp only [hadamard4_apply]
  rw [mul_comm (i.1 % 2), mul_comm (i.1 / 2)]

/-- `hadamard4` satisfies `H₄ * H₄ = 4 • 1`. -/
theorem hadamard4_mul_self : hadamard4 * hadamard4 = (4 : ℝ) • 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four, hadamard4_apply] <;> norm_num

/-- `hadamard4` has zero trace. -/
theorem trace_hadamard4 : hadamard4.trace = 0 := by
  simp [Matrix.trace, Fin.sum_univ_four, hadamard4_apply]

/-- Positive definite symmetric square-root matrix `A = I₄ + (3 / 8) • H₄`, whose square `S = A^2`
has eigenvalues `{1/16, 49/16}`, `‖A‖_2 = 7/4`, and `‖A‖_4 > 7/4`. -/
@[expose] def hadamardSqrtMatrix : Matrix (Fin 4) (Fin 4) ℝ :=
  1 + (3 / 8 : ℝ) • hadamard4

/-- Definitional expansion of `hadamardSqrtMatrix`. -/
theorem hadamardSqrtMatrix_def :
    hadamardSqrtMatrix = 1 + (3 / 8 : ℝ) • hadamard4 :=
  rfl

/-- `hadamardSqrtMatrix` is symmetric and hence Hermitian. -/
theorem isHermitian_hadamardSqrtMatrix : hadamardSqrtMatrix.IsHermitian := by
  rw [isHermitian_iff_isSymm, IsSymm, hadamardSqrtMatrix_def, transpose_add, transpose_one,
    transpose_smul, isSymm_hadamard4.eq]

private def hadamardProjMinus : Matrix (Fin 4) (Fin 4) ℝ :=
  (1 / 4 : ℝ) • ((2 : ℝ) • 1 - hadamard4)

private def hadamardProjPlus : Matrix (Fin 4) (Fin 4) ℝ :=
  (1 / 4 : ℝ) • ((2 : ℝ) • 1 + hadamard4)

private lemma hadamardProjMinus_isSymm : hadamardProjMinus.IsSymm := by
  rw [IsSymm, hadamardProjMinus, transpose_smul, transpose_sub, transpose_smul, transpose_one,
    isSymm_hadamard4.eq]

private lemma hadamardProjPlus_isSymm : hadamardProjPlus.IsSymm := by
  rw [IsSymm, hadamardProjPlus, transpose_smul, transpose_add, transpose_smul, transpose_one,
    isSymm_hadamard4.eq]

private lemma hadamardProjMinus_sq : hadamardProjMinus * hadamardProjMinus = hadamardProjMinus := by
  simp only [hadamardProjMinus, smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub,
    Matrix.mul_one, Matrix.one_mul, hadamard4_mul_self, smul_smul]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

private lemma hadamardProjPlus_sq : hadamardProjPlus * hadamardProjPlus = hadamardProjPlus := by
  simp only [hadamardProjPlus, smul_mul_assoc, mul_smul_comm, add_mul, mul_add,
    Matrix.mul_one, Matrix.one_mul, hadamard4_mul_self, smul_smul]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

private lemma hadamardProjPlus_mul_minus : hadamardProjPlus * hadamardProjMinus = 0 := by
  simp only [hadamardProjPlus, hadamardProjMinus, smul_mul_assoc, mul_smul_comm, add_mul, mul_sub,
    Matrix.mul_one, Matrix.one_mul, hadamard4_mul_self, smul_smul]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

private lemma hadamardProjPlus_add_minus : hadamardProjPlus + hadamardProjMinus = 1 := by
  dsimp only [hadamardProjPlus, hadamardProjMinus]
  module

private lemma hadamardSqrtMatrix_eq_proj :
    hadamardSqrtMatrix = (7 / 4 : ℝ) • hadamardProjPlus + (1 / 4 : ℝ) • hadamardProjMinus := by
  rw [hadamardSqrtMatrix_def]
  dsimp only [hadamardProjPlus, hadamardProjMinus]
  module

private lemma hadamardSqrtMatrix_sq_eq_proj :
    hadamardSqrtMatrix * hadamardSqrtMatrix =
      (49 / 16 : ℝ) • hadamardProjPlus + (1 / 16 : ℝ) • hadamardProjMinus := by
  rw [hadamardSqrtMatrix_eq_proj]
  have hm_plus : hadamardProjMinus * hadamardProjPlus = 0 := by
    have h := congrArg Matrix.transpose hadamardProjPlus_mul_minus
    simpa [transpose_mul, hadamardProjMinus_isSymm.eq, hadamardProjPlus_isSymm.eq] using h
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, hadamardProjPlus_sq,
    hadamardProjMinus_sq, hadamardProjPlus_mul_minus, hm_plus, smul_zero, add_zero, zero_add,
    smul_smul]
  norm_num

private lemma hadamardProj_posSemidef (P : Matrix (Fin 4) (Fin 4) ℝ)
    (hsym : P.IsSymm) (hsq : P * P = P) : P.PosSemidef := by
  have heq : P = Pᴴ * P := by
    rw [conjTranspose_eq_transpose_of_trivial, hsym.eq, hsq]
  rw [heq]
  exact posSemidef_conjTranspose_mul_self P

/-- `hadamardSqrtMatrix` is positive definite. -/
theorem posDef_hadamardSqrtMatrix : hadamardSqrtMatrix.PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos isHermitian_hadamardSqrtMatrix fun x hx ↦ ?_
  have h1 : hadamardSqrtMatrix = (1 / 4 : ℝ) • 1 + (3 / 2 : ℝ) • hadamardProjPlus := by
    rw [hadamardSqrtMatrix_eq_proj, ← hadamardProjPlus_add_minus]
    module
  have hpos_p : hadamardProjPlus.PosSemidef :=
    hadamardProj_posSemidef hadamardProjPlus hadamardProjPlus_isSymm hadamardProjPlus_sq
  have hdot_nn : 0 ≤ star x ⬝ᵥ hadamardProjPlus *ᵥ x := hpos_p.dotProduct_mulVec_nonneg x
  have hxx : 0 < star x ⬝ᵥ x := Matrix.dotProduct_star_self_pos_iff.mpr hx
  rw [h1, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  positivity

/-- The square `hadamardSqrtMatrix * hadamardSqrtMatrix` is positive definite. -/
theorem posDef_hadamardSqrtMatrix_sq : (hadamardSqrtMatrix * hadamardSqrtMatrix).PosDef := by
  have h1 : hadamardSqrtMatrix * hadamardSqrtMatrix =
      (1 / 16 : ℝ) • 1 + (3 : ℝ) • hadamardProjPlus := by
    rw [hadamardSqrtMatrix_sq_eq_proj, ← hadamardProjPlus_add_minus]
    module
  have hsym : (hadamardSqrtMatrix * hadamardSqrtMatrix).IsHermitian := by
    rw [isHermitian_iff_isSymm, IsSymm, transpose_mul,
      (isHermitian_iff_isSymm.mp isHermitian_hadamardSqrtMatrix).eq]
  refine PosDef.of_dotProduct_mulVec_pos hsym fun x hx ↦ ?_
  have hpos_p : hadamardProjPlus.PosSemidef :=
    hadamardProj_posSemidef hadamardProjPlus hadamardProjPlus_isSymm hadamardProjPlus_sq
  have hdot_nn : 0 ≤ star x ⬝ᵥ hadamardProjPlus *ᵥ x := hpos_p.dotProduct_mulVec_nonneg x
  have hxx : 0 < star x ⬝ᵥ x := Matrix.dotProduct_star_self_pos_iff.mpr hx
  rw [h1, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  positivity

/-- Spectral characterization of `hadamardSqrtMatrix * hadamardSqrtMatrix`: every eigenvalue lies in
`{1 / 16, 49 / 16}`. -/
theorem eigenvalues_hadamardSqrtMatrix_sq (i : Fin 4) :
    posDef_hadamardSqrtMatrix_sq.isHermitian.eigenvalues i ∈ ({1 / 16, 49 / 16} : Set ℝ) := by
  set S := hadamardSqrtMatrix * hadamardSqrtMatrix
  set hS := posDef_hadamardSqrtMatrix_sq.isHermitian
  have hpoly : (S - (49 / 16 : ℝ) • 1) * (S - (1 / 16 : ℝ) • 1) = 0 := by
    have h1 : S - (49 / 16 : ℝ) • 1 = (-3 : ℝ) • hadamardProjMinus := by
      dsimp only [S]
      rw [hadamardSqrtMatrix_sq_eq_proj, ← hadamardProjPlus_add_minus]
      module
    have h2 : S - (1 / 16 : ℝ) • 1 = (3 : ℝ) • hadamardProjPlus := by
      dsimp only [S]
      rw [hadamardSqrtMatrix_sq_eq_proj, ← hadamardProjPlus_add_minus]
      module
    have hm_plus : hadamardProjMinus * hadamardProjPlus = 0 := by
      have h := congrArg Matrix.transpose hadamardProjPlus_mul_minus
      simpa [transpose_mul, hadamardProjMinus_isSymm.eq, hadamardProjPlus_isSymm.eq] using h
    rw [h1, h2, smul_mul_assoc, mul_smul_comm, hm_plus, smul_zero, smul_zero]
  let v : Fin 4 → ℝ := hS.eigenvectorBasis i
  have hv_mul : S *ᵥ v = hS.eigenvalues i • v := hS.mulVec_eigenvectorBasis i
  have hv_ne : v ≠ 0 := by
    intro hv0
    have hn : ‖hS.eigenvectorBasis i‖ = 1 := hS.eigenvectorBasis.orthonormal.1 i
    have hzero : hS.eigenvectorBasis i = 0 := by
      ext j
      exact congrFun hv0 j
    rw [hzero, norm_zero] at hn
    norm_num at hn
  have hstep1 : (S - (1 / 16 : ℝ) • 1) *ᵥ v = (hS.eigenvalues i - 1 / 16) • v := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hv_mul, ← sub_smul]
  have hact : ((S - (49 / 16 : ℝ) • 1) * (S - (1 / 16 : ℝ) • 1)) *ᵥ v =
      ((hS.eigenvalues i - 49 / 16) * (hS.eigenvalues i - 1 / 16)) • v := by
    rw [← Matrix.mulVec_mulVec, hstep1, Matrix.mulVec_smul, Matrix.sub_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, hv_mul, ← sub_smul, smul_smul, mul_comm]
  rw [hpoly, Matrix.zero_mulVec] at hact
  have hzero_coeff : (hS.eigenvalues i - 49 / 16) * (hS.eigenvalues i - 1 / 16) = 0 := by
    by_contra hne
    exact hv_ne ((smul_eq_zero.mp hact.symm).resolve_left hne)
  rcases mul_eq_zero.mp hzero_coeff with h1 | h2
  · exact Set.mem_insert_of_mem _ (Set.mem_singleton_iff.mpr (sub_eq_zero.mp h1))
  · exact Set.mem_insert_iff.mpr (Or.inl (sub_eq_zero.mp h2))

/-- `CFC.sqrt (hadamardSqrtMatrix * hadamardSqrtMatrix) = hadamardSqrtMatrix`. -/
theorem cfc_sqrt_hadamardSqrtMatrix_sq :
    CFC.sqrt (hadamardSqrtMatrix * hadamardSqrtMatrix) = hadamardSqrtMatrix :=
  (CFC.sqrt_eq_iff (hadamardSqrtMatrix * hadamardSqrtMatrix) hadamardSqrtMatrix
    posDef_hadamardSqrtMatrix_sq.posSemidef.nonneg
    posDef_hadamardSqrtMatrix.posSemidef.nonneg).mpr rfl

/-- The Euclidean `(2, 2)` operator norm of `hadamardSqrtMatrix` equals `7 / 4`. -/
theorem matrixLpOpNorm_two_two_hadamardSqrtMatrix :
    matrixLpOpNorm 2 2 hadamardSqrtMatrix = 7 / 4 := by
  open scoped Matrix.Norms.L2Operator in
  rw [matrixLpOpNorm_two_two_eq_opNorm]
  refine le_antisymm ?_ ?_
  · rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun x ↦ ?_
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    have hsq_left :
        ‖(toEuclideanLin hadamardSqrtMatrix).toContinuousLinearMap x‖ ^ 2 =
          (x : Fin 4 → ℝ) ⬝ᵥ
            ((hadamardSqrtMatrix * hadamardSqrtMatrix) *ᵥ (x : Fin 4 → ℝ)) := by
      rw [EuclideanSpace.norm_sq_eq]
      have h1 : ∀ i, ‖(toEuclideanLin hadamardSqrtMatrix).toContinuousLinearMap x i‖ ^ 2 =
          ((hadamardSqrtMatrix *ᵥ (x : Fin 4 → ℝ)) i) ^ 2 := fun i ↦ by
        simp [Real.norm_eq_abs]
      simp_rw [h1, sq]
      change (hadamardSqrtMatrix *ᵥ (x : Fin 4 → ℝ)) ⬝ᵥ
          (hadamardSqrtMatrix *ᵥ (x : Fin 4 → ℝ)) = _
      rw [dotProduct_mulVec, ← mulVec_transpose,
        (isHermitian_iff_isSymm.mp isHermitian_hadamardSqrtMatrix).eq, mulVec_mulVec,
        dotProduct_comm]
    have hsq_right :
        ((7 / 4 : ℝ) * ‖x‖) ^ 2 =
          (49 / 16 : ℝ) * ((x : Fin 4 → ℝ) ⬝ᵥ (x : Fin 4 → ℝ)) := by
      rw [mul_pow, EuclideanSpace.norm_sq_eq]
      have hx_sq : ∑ i : Fin 4, ‖x i‖ ^ 2 = (x : Fin 4 → ℝ) ⬝ᵥ (x : Fin 4 → ℝ) := by
        simp [dotProduct, sq, Real.norm_eq_abs]
      rw [hx_sq]
      norm_num
    change ‖(toEuclideanLin hadamardSqrtMatrix).toContinuousLinearMap x‖ ^ 2 ≤
        ((7 / 4 : ℝ) * ‖x‖) ^ 2
    rw [hsq_left, hsq_right]
    have hsplit : hadamardSqrtMatrix * hadamardSqrtMatrix =
        (49 / 16 : ℝ) • 1 - (3 : ℝ) • hadamardProjMinus := by
      rw [hadamardSqrtMatrix_sq_eq_proj, ← hadamardProjPlus_add_minus]
      module
    have hpos_m : hadamardProjMinus.PosSemidef :=
      hadamardProj_posSemidef hadamardProjMinus hadamardProjMinus_isSymm hadamardProjMinus_sq
    have hdot_nn : 0 ≤ (x : Fin 4 → ℝ) ⬝ᵥ hadamardProjMinus *ᵥ (x : Fin 4 → ℝ) := by
      simpa using hpos_m.dotProduct_mulVec_nonneg (x : Fin 4 → ℝ)
    rw [hsplit, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_sub, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    linarith
  · let u : Fin 4 → ℝ := ![3, 1, 1, 1]
    have hu_vec : hadamardSqrtMatrix *ᵥ u = (7 / 4 : ℝ) • u := by
      ext i
      fin_cases i <;> simp [u, hadamardSqrtMatrix_def, hadamard4_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_four] <;> norm_num
    let uLp : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 u
    have hu_pos : 0 < ‖uLp‖ := by
      refine norm_pos_iff.mpr fun h ↦ ?_
      have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 4) ↦ z 0) h
      simp [uLp, u] at h0
    have hbound := hadamardSqrtMatrix.l2_opNorm_mulVec uLp
    have heq : (EuclideanSpace.equiv (Fin 4) ℝ).symm (hadamardSqrtMatrix *ᵥ uLp) =
        (7 / 4 : ℝ) • uLp := by
      ext i
      exact congrFun hu_vec i
    rw [heq, norm_smul, Real.norm_of_nonneg (by norm_num)] at hbound
    exact le_of_mul_le_mul_right hbound hu_pos

/-- Counterexample to the matrix-norm step $\|\Sigma_k^{1/2}\|_p \le \|\Sigma_k^{1/2}\|_2 \le
\sqrt{\lambda_{\max}}$ in line 83 of `HDCR/main_section.tex`, witnessed by the positive-definite
$4 \times 4$ covariance matrix $S = (I_4 + \frac{3}{8} H_4)^2$ at $p = 4$. -/
theorem errata_line83_matrix_lp_opNorm_counterexample :
    ∃ (S : Matrix (Fin 4) (Fin 4) ℝ) (hS : S.PosDef),
      (∀ i, hS.isHermitian.eigenvalues i ∈ ({1 / 16, 49 / 16} : Set ℝ)) ∧
      Finset.univ.sup' Finset.univ_nonempty hS.isHermitian.eigenvalues = 49 / 16 ∧
      Real.sqrt (Finset.univ.sup' Finset.univ_nonempty hS.isHermitian.eigenvalues) = 7 / 4 ∧
      matrixLpOpNorm 2 2 (CFC.sqrt S) = 7 / 4 ∧
      matrixLpOpNorm 2 2 (CFC.sqrt S) <
        matrixLpOpNorm (ENNReal.ofReal 4) (ENNReal.ofReal 4) (CFC.sqrt S) := by
  let A := hadamardSqrtMatrix
  let S := A * A
  have hS : S.PosDef := posDef_hadamardSqrtMatrix_sq
  have heig : ∀ i, hS.isHermitian.eigenvalues i ∈ ({1 / 16, 49 / 16} : Set ℝ) :=
    eigenvalues_hadamardSqrtMatrix_sq
  have hsup_le : Finset.univ.sup' Finset.univ_nonempty hS.isHermitian.eigenvalues ≤ 49 / 16 := by
    refine Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_
    rcases heig i with h | h
    · rw [h]; norm_num
    · rw [Set.mem_singleton_iff] at h; rw [h]
  have hsup_ge : 49 / 16 ≤ Finset.univ.sup' Finset.univ_nonempty hS.isHermitian.eigenvalues := by
    by_contra hlt
    push Not at hlt
    have hall : ∀ i : Fin 4, hS.isHermitian.eigenvalues i = 1 / 16 := fun i ↦ by
      rcases heig i with h | h
      · exact h
      · exfalso
        rw [Set.mem_singleton_iff] at h
        have hle := Finset.le_sup' hS.isHermitian.eigenvalues (Finset.mem_univ i)
        linarith
    have htr : S.trace = ∑ i : Fin 4, hS.isHermitian.eigenvalues i :=
      hS.isHermitian.trace_eq_sum_eigenvalues
    have htr_val : S.trace = 25 / 4 := by
      have hS_eq : S = (25 / 16 : ℝ) • 1 + (3 / 4 : ℝ) • hadamard4 := by
        dsimp only [S, A]
        rw [hadamardSqrtMatrix_def]
        simp only [add_mul, mul_add, Matrix.one_mul, Matrix.mul_one, smul_mul_assoc, mul_smul_comm,
          hadamard4_mul_self]
        module
      rw [hS_eq, trace_add, trace_smul, trace_smul, trace_one, Fintype.card_fin,
        trace_hadamard4, smul_eq_mul, smul_eq_mul]
      norm_num
    simp_rw [hall] at htr
    norm_num at htr
    linarith
  have hsup_eq : Finset.univ.sup' Finset.univ_nonempty hS.isHermitian.eigenvalues = 49 / 16 :=
    le_antisymm hsup_le hsup_ge
  have hsqrt_sup :
      Real.sqrt (Finset.univ.sup' Finset.univ_nonempty hS.isHermitian.eigenvalues) = 7 / 4 := by
    rw [hsup_eq, show (49 / 16 : ℝ) = (7 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hcfc : CFC.sqrt S = A := cfc_sqrt_hadamardSqrtMatrix_sq
  have h22 : matrixLpOpNorm 2 2 (CFC.sqrt S) = 7 / 4 := by
    rw [hcfc]
    exact matrixLpOpNorm_two_two_hadamardSqrtMatrix
  have h44 : 7 / 4 < matrixLpOpNorm (ENNReal.ofReal 4) (ENNReal.ofReal 4) (CFC.sqrt S) := by
    rw [hcfc]
    let v : Fin 4 → ℝ := fun _ ↦ 1
    have hv_norm : lpNorm 4 v = (4 : ℝ) ^ (1 / (4 : ℝ)) := by
      rw [lpNorm_def]
      simp [v]
    have hv_pos : 0 < lpNorm 4 v := by
      rw [hv_norm]
      positivity
    have hAv : A *ᵥ v = ![5 / 2, 1, 1, 1] := by
      ext i
      fin_cases i <;>
        simp [A, v, hadamardSqrtMatrix_def, hadamard4_apply, Matrix.mulVec, dotProduct,
          Fin.sum_univ_four] <;> norm_num
    have hAv_norm : lpNorm 4 (A *ᵥ v) = (2692 / 64 : ℝ) ^ (1 / (4 : ℝ)) := by
      rw [hAv, lpNorm_def, Fin.sum_univ_four]
      congr 1
      norm_num
    have hpow_lhs : ((7 / 4 : ℝ) * lpNorm 4 v) ^ 4 = 2401 / 64 := by
      rw [mul_pow, hv_norm, ← Real.rpow_natCast ((4 : ℝ) ^ (1 / (4 : ℝ))) 4,
        ← Real.rpow_mul zero_le_four, show (1 / (4 : ℝ)) * ((4 : ℕ) : ℝ) = 1 by norm_num,
        Real.rpow_one]
      norm_num
    have hpow_rhs : (lpNorm 4 (A *ᵥ v)) ^ 4 = 2692 / 64 := by
      rw [hAv_norm, ← Real.rpow_natCast ((2692 / 64 : ℝ) ^ (1 / (4 : ℝ))) 4,
        ← Real.rpow_mul (by norm_num),
        show (1 / (4 : ℝ)) * ((4 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]
    have hlt_pow : ((7 / 4 : ℝ) * lpNorm 4 v) ^ 4 < (lpNorm 4 (A *ᵥ v)) ^ 4 := by
      rw [hpow_lhs, hpow_rhs]
      norm_num
    have hlt_mul : (7 / 4 : ℝ) * lpNorm 4 v < lpNorm 4 (A *ᵥ v) :=
      (pow_lt_pow_iff_left₀ (by positivity) (lpNorm_nonneg 4 _) (by norm_num)).mp hlt_pow
    have hop := lpNorm_mulVec_le_matrixLpOpNorm (by norm_num : (1 : ℝ) ≤ 4)
      (by norm_num : (1 : ℝ) ≤ 4) A v
    exact lt_of_mul_lt_mul_right (hlt_mul.trans_le hop) hv_pos.le
  refine ⟨S, hS, heig, hsup_eq, hsqrt_sup, h22, ?_⟩
  rw [h22]
  exact h44

/-- Counterexample to the $(2, p)$ matrix operator-norm bound in lines 91--93 of
`HDCR/main_section.tex`, at $s = 2, p = 4, \Sigma = I_2$:
$2^{1/4 - 1/2} \cdot 1 < \|I_2\|_{2, 4}$. -/
theorem errata_line93_opNorm_two_p_counterexample :
    (2 : ℝ) ^ (1 / (4 : ℝ) - 1 / 2) * 1 <
      matrixLpOpNorm 2 (ENNReal.ofReal 4) (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  let v : Fin 2 → ℝ := ![1, 0]
  have hv2 : lpNorm 2 v = 1 := by
    rw [lpNorm_def, Fin.sum_univ_two]
    simp [v, Real.zero_rpow (by norm_num : (2 : ℝ) ≠ 0)]
  have hv4 : lpNorm 4 ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v) = 1 := by
    rw [Matrix.one_mulVec, lpNorm_def, Fin.sum_univ_two]
    simp [v, Real.zero_rpow (by norm_num : (4 : ℝ) ≠ 0)]
  have hop := lpNorm_mulVec_le_matrixLpOpNorm (by norm_num : (1 : ℝ) ≤ 2)
    (by norm_num : (1 : ℝ) ≤ 4) (1 : Matrix (Fin 2) (Fin 2) ℝ) v
  rw [hv4, hv2, mul_one, ENNReal.ofReal_ofNat] at hop
  have hlt : (2 : ℝ) ^ (1 / (4 : ℝ) - 1 / 2) * 1 < 1 := by
    rw [mul_one]
    exact Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by norm_num)
  exact hlt.trans_le hop

/-! ### Upper bounds on $c_\alpha^{(p)}$ for $p > 2$ (lines 110 and 114) -/

private lemma sqrt_log_lt_hypercubeRadius (d : ℕ) (hd : 625 ≤ d) :
    Real.sqrt (Real.log (d : ℝ)) <
      hypercubeRadius (1 : Matrix (Fin d) (Fin d) ℝ) (1 / 4) := by
  let P := multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) (1 : Matrix (Fin d) (Fin d) ℝ)
  let x₀ : ℝ := Real.sqrt (Real.log (d : ℝ))
  have hd_real : (625 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith
  have hexp1 : Real.exp 1 < 625 := Real.exp_one_lt_d9.trans (by norm_num)
  have hlog_gt1 : 1 < Real.log (d : ℝ) := by
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ < Real.log 625 := Real.log_lt_log (Real.exp_pos 1) hexp1
      _ ≤ Real.log (d : ℝ) := Real.log_le_log (by norm_num) hd_real
  have hx₀_gt1 : 1 < x₀ := by
    dsimp only [x₀]
    rwa [Real.lt_sqrt zero_le_one, one_pow]
  have hx₀_pos : 0 < x₀ := zero_lt_one.trans hx₀_gt1
  have hx₀_sq : x₀ ^ 2 = Real.log (d : ℝ) := Real.sq_sqrt (by linarith)
  have hsingle_eq : (gaussianReal 0 1).real (Set.Icc (-x₀) x₀) = 1 - 2 * gaussianQ x₀ := by
    have hcdf := TauCeti.Probability.measureReal_gaussianReal_eq_cdf_zero_one 0 one_ne_zero
      (by linarith : -x₀ ≤ x₀) Set.Ioo_subset_Icc_self Subset.rfl
    simp only [sub_zero, NNReal.coe_one, Real.sqrt_one, div_one] at hcdf
    have hq1 : cdf (gaussianReal 0 1) x₀ = 1 - gaussianQ x₀ := by
      rw [gaussianQ_eq_one_sub_cdf]; ring
    have hq2 : cdf (gaussianReal 0 1) (-x₀) = gaussianQ x₀ := (gaussianQ_eq_cdf_neg x₀).symm
    rw [hcdf, hq1, hq2]
    ring
  have hprob_eq :
      P.real {x : EuclideanSpace ℝ (Fin d) | ‖x.ofLp‖ ≤ x₀} =
        (1 - 2 * gaussianQ x₀) ^ d := by
    have hpre : (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) ⁻¹'
        {x | ‖x.ofLp‖ ≤ x₀} = Set.univ.pi fun _ : Fin d ↦ Set.Icc (-x₀) x₀ := by
      ext y
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ,
        Set.mem_Icc, forall_true_left, pi_norm_le_iff_of_nonneg hx₀_pos.le, Real.norm_eq_abs,
        abs_le]
    have hmeas : MeasurableSet {x : EuclideanSpace ℝ (Fin d) | ‖x.ofLp‖ ≤ x₀} :=
      ((continuous_norm.comp (PiLp.continuous_ofLp 2 _)).measurable) measurableSet_Iic
    have hP_eq : P = (Measure.pi fun _ : Fin d ↦ gaussianReal 0 1).map (WithLp.toLp 2) := by
      dsimp only [P]
      rw [TauCeti.Probability.multivariateGaussian_one_eq_map_pi]
      simp only [PiLp.zero_apply]
    rw [hP_eq,
      MeasureTheory.map_measureReal_apply
        (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).measurable hmeas,
      hpre, measureReal_def, Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ENNReal.toReal_pow, ← measureReal_def, hsingle_eq]
  have hsingle_nn : 0 ≤ 1 - 2 * gaussianQ x₀ := by
    rw [← hsingle_eq]
    exact measureReal_nonneg
  have hexp_bound : (1 - 2 * gaussianQ x₀) ^ d ≤ Real.exp (-(2 * (d : ℝ) * gaussianQ x₀)) := by
    have h1 : 1 - 2 * gaussianQ x₀ ≤ Real.exp (-2 * gaussianQ x₀) := by
      linarith [Real.add_one_le_exp (-2 * gaussianQ x₀)]
    calc (1 - 2 * gaussianQ x₀) ^ d
        ≤ (Real.exp (-2 * gaussianQ x₀)) ^ d := pow_le_pow_left₀ hsingle_nn h1 d
      _ = Real.exp ((d : ℝ) * (-2 * gaussianQ x₀)) := (Real.exp_nat_mul _ d).symm
      _ = Real.exp (-(2 * (d : ℝ) * gaussianQ x₀)) := by ring_nf
  have hmills := div_add_one_lt_millsRatio x₀
  have hφ_pos : 0 < gaussianPDFReal 0 1 x₀ := gaussianPDFReal_pos 0 1 x₀ one_ne_zero
  have hQ_lb : (x₀ / (x₀ ^ 2 + 1)) * gaussianPDFReal 0 1 x₀ < gaussianQ x₀ := by
    rwa [millsRatio_def, lt_div_iff₀ hφ_pos] at hmills
  have hrat_lb : 1 / (2 * x₀) ≤ x₀ / (x₀ ^ 2 + 1) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [hx₀_gt1]
  have hφ_eq : gaussianPDFReal 0 1 x₀ =
      (Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (d : ℝ))⁻¹ := by
    rw [TauCeti.Probability.gaussianPDFReal_zero_one, hx₀_sq,
      show -(Real.log (d : ℝ) / 2) = Real.log ((d : ℝ) ^ (-(1 / 2 : ℝ))) by
        rw [Real.log_rpow hd_pos]; ring,
      Real.exp_log (Real.rpow_pos_of_pos hd_pos _), Real.rpow_neg hd_pos.le,
      ← Real.sqrt_eq_rpow]
  have hsqrt2pi_lt : Real.sqrt (2 * Real.pi) < 3 := by
    rw [Real.sqrt_lt' (by norm_num)]
    linarith [Real.pi_lt_four]
  have hinv_gt : (1 / 3 : ℝ) < (Real.sqrt (2 * Real.pi))⁻¹ := by
    have h2pi_pos : 0 < 2 * Real.pi := by positivity [Real.pi_pos]
    rw [one_div, inv_lt_inv₀ (by norm_num) (Real.sqrt_pos.mpr h2pi_pos)]
    exact hsqrt2pi_lt
  have hlog_ub : x₀ < Real.sqrt 2 * Real.sqrt (Real.sqrt (d : ℝ)) := by
    have hlog_eq : Real.log (d : ℝ) = 2 * Real.log (Real.sqrt (d : ℝ)) := by
      have hsq : Real.sqrt (d : ℝ) ^ 2 = (d : ℝ) := Real.sq_sqrt hd_pos.le
      calc Real.log (d : ℝ) = Real.log (Real.sqrt (d : ℝ) ^ 2) := by rw [hsq]
        _ = 2 * Real.log (Real.sqrt (d : ℝ)) := by rw [Real.log_pow]; norm_num
    have hlog_sqrt : Real.log (Real.sqrt (d : ℝ)) < Real.sqrt (d : ℝ) := by
      linarith [Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hd_pos)]
    have hlt_sq : Real.log (d : ℝ) < 2 * Real.sqrt (d : ℝ) := by linarith
    dsimp only [x₀]
    rw [← Real.sqrt_mul zero_le_two]
    exact Real.sqrt_lt_sqrt (by linarith) hlt_sq
  have hsqrt_sqrt_ge5 : 5 ≤ Real.sqrt (Real.sqrt (d : ℝ)) := by
    have h25 : (5 : ℝ) ^ 2 ≤ Real.sqrt (d : ℝ) := by
      rw [show (5 : ℝ) ^ 2 = 25 by norm_num, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 25)]
      exact Real.sqrt_le_sqrt (by linarith)
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5)]
    exact Real.sqrt_le_sqrt h25
  have hprod_gt1 : 1 < 2 * (d : ℝ) * gaussianQ x₀ := by
    have hs_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hd_pos
    have hss_pos : 0 < Real.sqrt (Real.sqrt (d : ℝ)) := Real.sqrt_pos.mpr hs_pos
    have hq1 : (1 / (2 * x₀)) * ((Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (d : ℝ))⁻¹) <
        gaussianQ x₀ := by
      rw [← hφ_eq]
      exact (mul_le_mul_of_nonneg_right hrat_lb hφ_pos.le).trans_lt hQ_lb
    have hq2 : (1 / (2 * x₀)) * ((1 / 3 : ℝ) * (Real.sqrt (d : ℝ))⁻¹) < gaussianQ x₀ := by
      refine (mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right hinv_gt (inv_pos.mpr hs_pos))
        (by positivity)).trans hq1
    have hlb : 2 * (d : ℝ) * ((1 / (2 * x₀)) * ((1 / 3 : ℝ) * (Real.sqrt (d : ℝ))⁻¹)) =
        Real.sqrt (d : ℝ) / (3 * x₀) := by
      have hs_sq : Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ) = (d : ℝ) :=
        Real.mul_self_sqrt hd_pos.le
      field_simp [hs_pos.ne', hx₀_pos.ne']
      linarith [hs_sq]
    have hgt1 : 1 < Real.sqrt (d : ℝ) / (3 * x₀) := by
      rw [one_lt_div (by positivity)]
      have h1 : 3 * x₀ < 3 * Real.sqrt 2 * Real.sqrt (Real.sqrt (d : ℝ)) := by nlinarith
      have h3s2 : 3 * Real.sqrt 2 < 5 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5),
          show 3 * Real.sqrt 2 = Real.sqrt (3 ^ 2 * 2) by
            rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]]
        exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      have h2 : 3 * Real.sqrt 2 * Real.sqrt (Real.sqrt (d : ℝ)) <
          5 * Real.sqrt (Real.sqrt (d : ℝ)) :=
        mul_lt_mul_of_pos_right h3s2 hss_pos
      have h3 : 5 * Real.sqrt (Real.sqrt (d : ℝ)) ≤
          Real.sqrt (Real.sqrt (d : ℝ)) * Real.sqrt (Real.sqrt (d : ℝ)) :=
        mul_le_mul_of_nonneg_right hsqrt_sqrt_ge5 hss_pos.le
      rw [Real.mul_self_sqrt hs_pos.le] at h3
      linarith
    have hmul := mul_lt_mul_of_pos_left hq2 (by positivity : 0 < 2 * (d : ℝ))
    linarith
  have hexp_lt : Real.exp (-(2 * (d : ℝ) * gaussianQ x₀)) < 1 - 1 / 4 := by
    have h1 : Real.exp (-(2 * (d : ℝ) * gaussianQ x₀)) < Real.exp (-1) :=
      Real.exp_lt_exp.mpr (by linarith)
    have h2 : Real.exp (-1 : ℝ) ≤ 2 / 5 := by
      have hq := Real.quadratic_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)
      have hprod : Real.exp (1 : ℝ) * Real.exp (-1 : ℝ) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      nlinarith [Real.exp_pos (-1 : ℝ)]
    linarith
  have hmeas_norm : AEMeasurable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x.ofLp‖) P :=
    (continuous_norm.comp (PiLp.continuous_ofLp 2 _)).measurable.aemeasurable
  rw [hypercubeRadius_def, lt_quantileRV_iff P _ hmeas_norm ⟨by norm_num, by norm_num⟩]
  rw [hprob_eq]
  exact hexp_bound.trans_lt hexp_lt

/-- Counterexample to the upper bound on $c_\alpha^{(p)}$ in line 110 of `HDCR/main_section.tex`
for $p > 2$, at $s = 16, p = 4, \alpha = 1 / 4, \Sigma = I_{16l}$ for all sufficiently large $l$. -/
theorem errata_line110_bound_counterexample :
    ∀ᶠ l : ℕ in Filter.atTop,
      let S : Matrix (Fin (16 * l)) (Fin (16 * l)) ℝ := 1
      (16 : ℝ) ^ (1 / (4 : ℝ) - 1 / 2) *
          Real.sqrt (2 * 1 * Real.log ((16 * l : ℝ) / ((1 / 4 : ℝ) * 16))) +
        (16 : ℝ) ^ (1 / (4 : ℝ)) * 1 <
        blockLpRadius 16 l S 4 (1 / 4) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (Real.exp 64)
  filter_upwards [eventually_ge_atTop (max 40 N)] with l hl
  have hl40 : 40 ≤ l := (le_max_left 40 N).trans hl
  have hlN : N ≤ l := (le_max_right 40 N).trans hl
  have hl_pos : 0 < l := by omega
  have hd625 : 625 ≤ 16 * l := by omega
  have hl_real : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr hl_pos
  have hexp64 : Real.exp 64 < (16 : ℝ) * (l : ℝ) := by
    have hNl : (N : ℝ) ≤ (l : ℝ) := by exact_mod_cast hlN
    linarith
  have hlog64 : 64 < Real.log ((16 : ℝ) * (l : ℝ)) := by
    calc (64 : ℝ) = Real.log (Real.exp 64) := (Real.log_exp 64).symm
      _ < Real.log ((16 : ℝ) * (l : ℝ)) := Real.log_lt_log (Real.exp_pos 64) hexp64
  set u := Real.sqrt (Real.log ((16 : ℝ) * (l : ℝ)))
  have hu_ge8 : 8 < u := by
    dsimp only [u]
    rwa [Real.lt_sqrt (by norm_num), show (8 : ℝ) ^ 2 = 64 by norm_num]
  have h16_m : (16 : ℝ) ^ (1 / (4 : ℝ) - 1 / 2) = 1 / 2 := by
    rw [show (1 / (4 : ℝ) - 1 / 2) = -(1 / 4) by norm_num,
      show (16 : ℝ) = (2 : ℝ) ^ (4 : ℝ) by norm_num,
      ← Real.rpow_mul zero_le_two, show (4 : ℝ) * -(1 / 4) = -1 by norm_num,
      Real.rpow_neg zero_le_two, Real.rpow_one]
    norm_num
  have h16_p : (16 : ℝ) ^ (1 / (4 : ℝ)) = 2 := by
    rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℝ) by norm_num,
      ← Real.rpow_mul zero_le_two, show (4 : ℝ) * (1 / 4) = 1 by norm_num, Real.rpow_one]
  have hlog_le : Real.log ((16 * l : ℝ) / ((1 / 4 : ℝ) * 16)) ≤ Real.log ((16 : ℝ) * (l : ℝ)) := by
    refine Real.log_le_log (by positivity) ?_
    rw [show (1 / 4 : ℝ) * 16 = 4 by norm_num]
    linarith
  have hsqrt_le : Real.sqrt (2 * 1 * Real.log ((16 * l : ℝ) / ((1 / 4 : ℝ) * 16))) ≤
      Real.sqrt 2 * u := by
    rw [← Real.sqrt_mul zero_le_two]
    refine Real.sqrt_le_sqrt ?_
    have hu_sq : u ^ 2 = Real.log ((16 : ℝ) * (l : ℝ)) := Real.sq_sqrt (by linarith)
    linarith [hu_sq]
  have hs2_lt : Real.sqrt 2 < 3 / 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hlhs_lt : (16 : ℝ) ^ (1 / (4 : ℝ) - 1 / 2) *
        Real.sqrt (2 * 1 * Real.log ((16 * l : ℝ) / ((1 / 4 : ℝ) * 16))) +
      (16 : ℝ) ^ (1 / (4 : ℝ)) * 1 < u := by
    rw [h16_m, h16_p]
    calc (1 / 2 : ℝ) * Real.sqrt (2 * 1 * Real.log ((16 * l : ℝ) / ((1 / 4 : ℝ) * 16))) + 2 * 1
        ≤ (1 / 2 : ℝ) * (Real.sqrt 2 * u) + 2 := by linarith
      _ < (1 / 2 : ℝ) * ((3 / 2 : ℝ) * u) + 2 := by nlinarith [hu_ge8]
      _ < u := by linarith
  have hhyper : u < hypercubeRadius (1 : Matrix (Fin (16 * l)) (Fin (16 * l)) ℝ) (1 / 4) := by
    simpa [u, Nat.cast_mul, Nat.cast_ofNat] using sqrt_log_lt_hypercubeRadius (16 * l) hd625
  have hblk := hypercubeRadius_le_blockLpRadius (s := 16) (l := l) (by norm_num) hl_pos
    (1 : Matrix (Fin (16 * l)) (Fin (16 * l)) ℝ) (p := 4) (α := 1 / 4) (by norm_num)
    ⟨by norm_num, by norm_num⟩
  exact hlhs_lt.trans (hhyper.trans_le hblk)

/-- Counterexample to the uniform-$C$ upper bound in line 114 of `HDCR/main_section.tex` for
$p > 2$: for any $C > 0$, choosing $s \ge 2$ with $s > C^4$ gives
$C s^{1/4 - 1/2} \sqrt{\log(sl)} < c_{1/4}^{(4)}$ for $\Sigma = I_{sl}$ and all sufficiently
large $l$. -/
theorem errata_line114_uniform_C_counterexample (C : ℝ) (hC : 0 < C) :
    ∃ s : ℕ, 2 ≤ s ∧
      ∀ᶠ l : ℕ in Filter.atTop,
        let S : Matrix (Fin (s * l)) (Fin (s * l)) ℝ := 1
        C * (s : ℝ) ^ (1 / (4 : ℝ) - 1 / 2) * Real.sqrt (Real.log ((s * l : ℝ))) <
          blockLpRadius s l S 4 (1 / 4) := by
  let s : ℕ := Nat.ceil (C ^ 4) + 2
  have hs2 : 2 ≤ s := by omega
  have hs_pos : 0 < s := by omega
  have hs_real_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs_pos
  have hCs : C ^ 4 < (s : ℝ) := by
    have hceil : C ^ 4 ≤ (Nat.ceil (C ^ 4) : ℝ) := Nat.le_ceil _
    have hcast : (s : ℝ) = (Nat.ceil (C ^ 4) : ℝ) + 2 := by simp [s]
    linarith
  have hcoeff_lt : C * (s : ℝ) ^ (1 / (4 : ℝ) - 1 / 2) < 1 := by
    have hlt_rpow : C < (s : ℝ) ^ (1 / (4 : ℝ)) := by
      have hpow : C ^ 4 < ((s : ℝ) ^ (1 / (4 : ℝ))) ^ 4 := by
        rw [← Real.rpow_natCast ((s : ℝ) ^ (1 / (4 : ℝ))) 4,
          ← Real.rpow_mul hs_real_pos.le,
          show (1 / (4 : ℝ)) * ((4 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]
        exact hCs
      exact (pow_lt_pow_iff_left₀ hC.le (Real.rpow_nonneg hs_real_pos.le _) (by norm_num)).mp hpow
    have hm : (s : ℝ) ^ (1 / (4 : ℝ) - 1 / 2) = (s : ℝ) ^ (-(1 / 4 : ℝ)) := by
      congr 1; norm_num
    have hrpow_pos : 0 < (s : ℝ) ^ (-(1 / 4 : ℝ)) := Real.rpow_pos_of_pos hs_real_pos _
    rw [hm]
    calc C * (s : ℝ) ^ (-(1 / 4 : ℝ))
        < (s : ℝ) ^ (1 / (4 : ℝ)) * (s : ℝ) ^ (-(1 / 4 : ℝ)) :=
          mul_lt_mul_of_pos_right hlt_rpow hrpow_pos
      _ = (s : ℝ) ^ ((1 / 4 : ℝ) + -(1 / 4 : ℝ)) := (Real.rpow_add hs_real_pos _ _).symm
      _ = 1 := by norm_num
  refine ⟨s, hs2, ?_⟩
  filter_upwards [eventually_ge_atTop 625] with l hl
  have hl_pos : 0 < l := by omega
  have hd625 : 625 ≤ s * l := Nat.le_trans hl (Nat.le_mul_of_pos_left l hs_pos)
  have hlog_pos : 0 < Real.log ((s * l : ℝ)) := by
    have hd_ge : (625 : ℝ) ≤ (s * l : ℝ) := by
      have hcast : ((s * l : ℕ) : ℝ) = (s * l : ℝ) := by push_cast; rfl
      rw [← hcast]
      exact_mod_cast hd625
    exact Real.log_pos (by linarith)
  have hsqrt_pos : 0 < Real.sqrt (Real.log ((s * l : ℝ))) := Real.sqrt_pos.mpr hlog_pos
  have hlhs_lt : C * (s : ℝ) ^ (1 / (4 : ℝ) - 1 / 2) * Real.sqrt (Real.log ((s * l : ℝ))) <
      Real.sqrt (Real.log ((s * l : ℝ))) := by
    nlinarith
  have hhyper : Real.sqrt (Real.log ((s * l : ℝ))) <
      hypercubeRadius (1 : Matrix (Fin (s * l)) (Fin (s * l)) ℝ) (1 / 4) := by
    simpa [Nat.cast_mul] using sqrt_log_lt_hypercubeRadius (s * l) hd625
  have hblk := hypercubeRadius_le_blockLpRadius hs_pos hl_pos
    (1 : Matrix (Fin (s * l)) (Fin (s * l)) ℝ) (p := 4) (α := 1 / 4) (by norm_num)
    ⟨by norm_num, by norm_num⟩
  exact hlhs_lt.trans (hhyper.trans_le hblk)

end Papers.arxiv_2105_09028

end
