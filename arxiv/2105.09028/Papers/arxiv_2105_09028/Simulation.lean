module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sven Klaassen, "A Note on High-Dimensional Confidence Regions", arXiv:2105.09028 (2021-05-19,
manuscript version August 2020), https://arxiv.org/abs/2105.09028. Original paper copyright (c)
2021 Sven Klaassen, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Analysis.Matrix.OperatorNormSchur
public import PaperLib.LinearAlgebra.Matrix.KacMurdockSzego
public import Mathlib.Analysis.Matrix.PosDef

/-!
# AR(1) Correlation Matrices and Spectral Bounds (`arXiv:2105.09028`)

Formalizes the Toeplitz AR(1) correlation matrices `Σ = (c^{|i-j|})_{i,j}` used in the simulation
study of Sven Klaassen's *A Note on High-Dimensional Confidence Regions* (`arXiv:2105.09028`,
Section `Simulation`), reusing the canonical Kac–Murdock–Szegő carrier `Matrix.kacMurdockSzego`:

1. **AR(1) Toeplitz correlation matrix API**: `Papers.arxiv_2105_09028.ar1CorrMatrix` (an
   abbreviation for `Matrix.kacMurdockSzego`), entrywise evaluation, identity specialization at
   `c = 0`, symmetry, and Hermitianness.
2. **Row/column `ℓ¹` bounds and Schur operator norm bound**: uniform row `ℓ¹` bound
   `(1 + c) / (1 - c)` for `c ∈ [0, 1)`, symmetry of row/column max `ℓ¹` norms, and
   `‖ar1CorrMatrix d c‖ ≤ (1 + c) / (1 - c)` via Schur's test
   (`Matrix.l2_opNorm_le_sqrt_maxRowL1_mul_maxColL1`).
3. **Two-sided sharp spectral enclosure and positive definiteness**: upper eigenvalue bound
   `λ_i ≤ (1 + c) / (1 - c)` from the Euclidean operator norm, lower Rayleigh and eigenvalue bound
   `(1 - c) / (1 + c) ≤ λ_i` via the explicit lower-bidiagonal Cholesky inverse
   `Papers.arxiv_2105_09028.ar1CholeskyInv` (`B * Σ * Bᵀ = 1` and
   `‖Bᵀ *ᵥ u‖^2 ≤ ((1 + c) / (1 - c)) * ‖u‖^2`), and
   `Papers.arxiv_2105_09028.posDef_ar1CorrMatrix`.

Asymptotic sharpness as `d → ∞` and the concrete parameter specializations `c₁ = 0`, `c₂ = 1 / 2`,
`c₃ = 9 / 10` are proved in `Papers.arxiv_2105_09028.SimulationLimits`.

## Main declarations

- `Papers.arxiv_2105_09028.ar1CorrMatrix`, `Papers.arxiv_2105_09028.ar1CorrMatrix_def`,
  `Papers.arxiv_2105_09028.ar1CorrMatrix_apply`, `Papers.arxiv_2105_09028.ar1CorrMatrix_zero`,
  `Papers.arxiv_2105_09028.isSymm_ar1CorrMatrix`,
  `Papers.arxiv_2105_09028.isHermitian_ar1CorrMatrix`.
- `Papers.arxiv_2105_09028.sum_ar1CorrMatrix_row`, `Papers.arxiv_2105_09028.geom_sum_succ_eq`,
  `Papers.arxiv_2105_09028.rowL1Norm_ar1CorrMatrix_le`,
  `Papers.arxiv_2105_09028.maxRowL1Norm_ar1CorrMatrix_le`,
  `Papers.arxiv_2105_09028.maxColL1Norm_ar1CorrMatrix_eq`,
  `Papers.arxiv_2105_09028.l2_opNorm_ar1CorrMatrix_le`.
- `Papers.arxiv_2105_09028.abs_eigenvalue_le_l2_opNorm`,
  `Papers.arxiv_2105_09028.eigenvalues_ar1CorrMatrix_le`,
  `Papers.arxiv_2105_09028.ar1CholeskyInv`, `Papers.arxiv_2105_09028.ar1CholeskyInv_def`,
  `Papers.arxiv_2105_09028.ar1CholeskyInv_apply`,
  `Papers.arxiv_2105_09028.ar1CholeskyInv_mul_ar1CorrMatrix_mul_transpose`,
  `Papers.arxiv_2105_09028.dotProduct_transpose_ar1CholeskyInv_mulVec_le`,
  `Papers.arxiv_2105_09028.norm_sq_transpose_ar1CholeskyInv_mulVec_le`,
  `Papers.arxiv_2105_09028.rayleigh_lower_ar1CorrMatrix`,
  `Papers.arxiv_2105_09028.le_eigenvalues_ar1CorrMatrix`,
  `Papers.arxiv_2105_09028.eigenvalues_ar1CorrMatrix_mem_Icc`,
  `Papers.arxiv_2105_09028.posDef_ar1CorrMatrix`.

## Source correspondence

- `HDCR/simulation.tex` (`\section{Simulation}`, lines 5–16):
  - Definition `\Sigma_l = (c_l^{|i-j|})_{i,j}`: `Papers.arxiv_2105_09028.ar1CorrMatrix`.
  - Schur operator norm bound `\|\Sigma_l\|_2 \le \sqrt{\|\Sigma_l\|_1 \|\Sigma_l\|_\infty} =
    \|\Sigma_l\|_1 \le (1 + c_l)/(1 - c_l)`:
    `Papers.arxiv_2105_09028.rowL1Norm_ar1CorrMatrix_le`,
    `Papers.arxiv_2105_09028.maxRowL1Norm_ar1CorrMatrix_le`,
    `Papers.arxiv_2105_09028.maxColL1Norm_ar1CorrMatrix_eq`,
    `Papers.arxiv_2105_09028.l2_opNorm_ar1CorrMatrix_le`, and
    `Papers.arxiv_2105_09028.eigenvalues_ar1CorrMatrix_le`.
  - Uniform lower spectral bound `(1 - c_l)/(1 + c_l) \le \lambda_{\min}(\Sigma_l)` and positive
    definiteness: `Papers.arxiv_2105_09028.le_eigenvalues_ar1CorrMatrix`,
    `Papers.arxiv_2105_09028.posDef_ar1CorrMatrix`.

## Source notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2105_09028

open Filter Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology

/-! ### AR(1) correlation matrices and basic symmetry properties -/

/-- The `d × d` AR(1) Toeplitz correlation matrix `(c ^ |i - j|)_{i,j : Fin d}`, realized as
`Matrix.kacMurdockSzego d c`. -/
abbrev ar1CorrMatrix (d : ℕ) (c : ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.kacMurdockSzego d c

/-- Definitional expansion of `ar1CorrMatrix`. -/
theorem ar1CorrMatrix_def (d : ℕ) (c : ℝ) :
    ar1CorrMatrix d c = Matrix.of fun (i j : Fin d) ↦ c ^ Int.natAbs ((i : ℤ) - (j : ℤ)) :=
  Matrix.kacMurdockSzego_def d c

@[simp, grind =]
theorem ar1CorrMatrix_apply (d : ℕ) (c : ℝ) (i j : Fin d) :
    ar1CorrMatrix d c i j = c ^ Int.natAbs ((i : ℤ) - (j : ℤ)) :=
  Matrix.kacMurdockSzego_apply d c i j

@[grind =]
theorem ar1CorrMatrix_zero (d : ℕ) : ar1CorrMatrix d 0 = 1 :=
  Matrix.kacMurdockSzego_zero d

/-- Every AR(1) correlation matrix is symmetric. -/
theorem isSymm_ar1CorrMatrix (d : ℕ) (c : ℝ) : (ar1CorrMatrix d c).IsSymm :=
  Matrix.isSymm_kacMurdockSzego d c

/-- Every AR(1) correlation matrix is Hermitian over `ℝ`. -/
theorem isHermitian_ar1CorrMatrix (d : ℕ) (c : ℝ) : (ar1CorrMatrix d c).IsHermitian :=
  isHermitian_iff_isSymm.mpr (isSymm_ar1CorrMatrix d c)

/-! ### Row/column `ℓ¹` sums and Schur operator norm bound -/

/-- Decomposition of the `i`-th row sum of `ar1CorrMatrix d c` into the diagonal entry plus left
and right geometric tails. -/
theorem sum_ar1CorrMatrix_row (d : ℕ) (c : ℝ) (i : Fin d) :
    ∑ j : Fin d, ar1CorrMatrix d c i j =
      1 + (∑ m ∈ Finset.range i.1, c ^ (m + 1)) +
        ∑ m ∈ Finset.range (d - 1 - i.1), c ^ (m + 1) := by
  have hcast :
      ∑ j : Fin d, ar1CorrMatrix d c i j =
        ∑ j : Fin d, c ^ Int.natAbs ((i.1 : ℤ) - (j.1 : ℤ)) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rfl
  rw [hcast, Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ c ^ Int.natAbs ((i.1 : ℤ) - (j : ℤ))) d]
  have hd : d = i.1 + 1 + (d - 1 - i.1) := by omega
  have hrange : Finset.range d = Finset.range (i.1 + 1 + (d - 1 - i.1)) :=
    congrArg Finset.range hd
  rw [hrange, Finset.sum_range_add, Finset.sum_range_add, Finset.sum_range_succ]
  have hleft :
      ∑ j ∈ Finset.range i.1, c ^ Int.natAbs ((i.1 : ℤ) - (j : ℤ)) =
        ∑ m ∈ Finset.range i.1, c ^ (m + 1) := by
    rw [← Finset.sum_range_reflect (fun m ↦ c ^ (m + 1)) i.1]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjlt : j < i.1 := Finset.mem_range.mp hj
    have hnat : Int.natAbs ((i.1 : ℤ) - (j : ℤ)) = i.1 - 1 - j + 1 := by omega
    rw [hnat]
  have hmid :
      (∑ x ∈ Finset.range 0, c ^ Int.natAbs ((i.1 : ℤ) - ((i.1 + x : ℕ) : ℤ))) +
          c ^ Int.natAbs ((i.1 : ℤ) - ((i.1 + 0 : ℕ) : ℤ)) = 1 := by simp
  have hright :
      ∑ m ∈ Finset.range (d - 1 - i.1), c ^ Int.natAbs ((i.1 : ℤ) - ((i.1 + 1 + m : ℕ) : ℤ)) =
        ∑ m ∈ Finset.range (d - 1 - i.1), c ^ (m + 1) := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hnat : Int.natAbs ((i.1 : ℤ) - ((i.1 + 1 + m : ℕ) : ℤ)) = m + 1 := by omega
    rw [hnat]
  rw [hleft, hmid, hright]
  ring

/-- Closed form for the shifted finite geometric sum `∑ m ∈ Finset.range k, c ^ (m + 1)`. -/
theorem geom_sum_succ_eq (c : ℝ) (hc : c ≠ 1) (k : ℕ) :
    ∑ m ∈ Finset.range k, c ^ (m + 1) = c * ((1 - c ^ k) / (1 - c)) := by
  simp_rw [pow_succ', ← Finset.mul_sum, geom_sum_eq hc]
  have h1c : 1 - c ≠ 0 := sub_ne_zero.mpr hc.symm
  have hc1 : c - 1 ≠ 0 := sub_ne_zero.mpr hc
  field_simp
  ring

private lemma geom_sum_succ_le {c : ℝ} (hc : c ∈ Set.Ico (0 : ℝ) 1) (k : ℕ) :
    ∑ m ∈ Finset.range k, c ^ (m + 1) ≤ c / (1 - c) := by
  rw [geom_sum_succ_eq c hc.2.ne]
  have h1c : 0 < 1 - c := sub_pos.mpr hc.2
  have hnum : 1 - c ^ k ≤ 1 := sub_le_self 1 (pow_nonneg hc.1 k)
  calc
    c * ((1 - c ^ k) / (1 - c)) ≤ c * (1 / (1 - c)) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hnum h1c.le) hc.1
    _ = c / (1 - c) := by ring

/-- Every row `ℓ¹` norm of `ar1CorrMatrix d c` for `c ∈ [0, 1)` is at most `(1 + c) / (1 - c)`. -/
theorem rowL1Norm_ar1CorrMatrix_le (d : ℕ) {c : ℝ} (hc : c ∈ Set.Ico (0 : ℝ) 1) (i : Fin d) :
    rowL1Norm (ar1CorrMatrix d c) i ≤ (1 + c) / (1 - c) := by
  rw [rowL1Norm_def]
  have hnorm :
      ∑ j : Fin d, ‖ar1CorrMatrix d c i j‖ = ∑ j : Fin d, ar1CorrMatrix d c i j := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [ar1CorrMatrix_apply, Real.norm_of_nonneg (pow_nonneg hc.1 _)]
  rw [hnorm, sum_ar1CorrMatrix_row]
  have h1c : 1 - c ≠ 0 := (sub_pos.mpr hc.2).ne'
  have hle1 := geom_sum_succ_le hc i.1
  have hle2 := geom_sum_succ_le hc (d - 1 - i.1)
  have hid : 1 + c / (1 - c) + c / (1 - c) = (1 + c) / (1 - c) := by
    field_simp
    ring
  linarith

/-- The maximum row `ℓ¹` norm of `ar1CorrMatrix d c` for `c ∈ [0, 1)` is at most
`(1 + c) / (1 - c)`. -/
theorem maxRowL1Norm_ar1CorrMatrix_le (d : ℕ) {c : ℝ} (hc : c ∈ Set.Ico (0 : ℝ) 1) :
    maxRowL1Norm (ar1CorrMatrix d c) ≤ (1 + c) / (1 - c) := by
  refine (maxRowL1Norm_le_iff _).mpr ⟨?_, rowL1Norm_ar1CorrMatrix_le d hc⟩
  exact div_nonneg (by linarith [hc.1]) (sub_pos.mpr hc.2).le

/-- By symmetry of `ar1CorrMatrix d c`, its maximum column `ℓ¹` norm equals its maximum row `ℓ¹`
norm. -/
theorem maxColL1Norm_ar1CorrMatrix_eq (d : ℕ) (c : ℝ) :
    maxColL1Norm (ar1CorrMatrix d c) = maxRowL1Norm (ar1CorrMatrix d c) :=
  maxColL1Norm_eq_maxRowL1Norm_of_isSymm (isSymm_ar1CorrMatrix d c)

/-- Schur's bound for `ar1CorrMatrix d c`: for `c ∈ [0, 1)`, the Euclidean operator norm satisfies
`‖ar1CorrMatrix d c‖ ≤ (1 + c) / (1 - c)`. -/
theorem l2_opNorm_ar1CorrMatrix_le (d : ℕ) {c : ℝ} (hc : c ∈ Set.Ico (0 : ℝ) 1) :
    ‖ar1CorrMatrix d c‖ ≤ (1 + c) / (1 - c) := by
  calc
    ‖ar1CorrMatrix d c‖ ≤
        Real.sqrt (maxRowL1Norm (ar1CorrMatrix d c) * maxColL1Norm (ar1CorrMatrix d c)) :=
      l2_opNorm_le_sqrt_maxRowL1_mul_maxColL1 (ar1CorrMatrix d c)
    _ = maxRowL1Norm (ar1CorrMatrix d c) := by
      rw [maxColL1Norm_ar1CorrMatrix_eq, Real.sqrt_mul_self (maxRowL1Norm_nonneg _)]
    _ ≤ (1 + c) / (1 - c) := maxRowL1Norm_ar1CorrMatrix_le d hc

/-! ### Sharp spectral enclosure and positive definiteness -/

/-- Every eigenvalue of a real Hermitian matrix is bounded in absolute value by its Euclidean
operator norm. -/
theorem abs_eigenvalue_le_l2_opNorm {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) (i : n) : |hA.eigenvalues i| ≤ ‖A‖ := by
  let v : EuclideanSpace ℝ n := hA.eigenvectorBasis i
  have hv : ‖v‖ = 1 := hA.eigenvectorBasis.orthonormal.1 i
  have hmul :
      (EuclideanSpace.equiv n ℝ).symm (A *ᵥ v) = hA.eigenvalues i • v := by
    ext k
    simpa [v] using congr_fun (hA.mulVec_eigenvectorBasis i) k
  have hnorm :
      ‖(EuclideanSpace.equiv n ℝ).symm (A *ᵥ v)‖ = |hA.eigenvalues i| := by
    rw [hmul, norm_smul, Real.norm_eq_abs, hv, mul_one]
  calc
    |hA.eigenvalues i| = ‖(EuclideanSpace.equiv n ℝ).symm (A *ᵥ v)‖ := hnorm.symm
    _ ≤ ‖A‖ * ‖v‖ := A.l2_opNorm_mulVec v
    _ = ‖A‖ := by rw [hv, mul_one]

/-- Every eigenvalue of `ar1CorrMatrix d c` for `c ∈ [0, 1)` is bounded above by
`(1 + c) / (1 - c)`. -/
theorem eigenvalues_ar1CorrMatrix_le (d : ℕ) {c : ℝ} (hc : c ∈ Set.Ico (0 : ℝ) 1) (i : Fin d) :
    (isHermitian_ar1CorrMatrix d c).eigenvalues i ≤ (1 + c) / (1 - c) :=
  (le_abs_self _).trans
    ((abs_eigenvalue_le_l2_opNorm (isHermitian_ar1CorrMatrix d c) i).trans
      (l2_opNorm_ar1CorrMatrix_le d hc))

/-- The explicit lower-bidiagonal Cholesky inverse `B` satisfying `B * ar1CorrMatrix d c * Bᵀ = 1`
for `c ∈ [0, 1)`. -/
@[expose] def ar1CholeskyInv (d : ℕ) (c : ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦
    if i = j then (if i.1 = 0 then 1 else 1 / Real.sqrt (1 - c ^ 2))
    else if i.1 = j.1 + 1 then -c / Real.sqrt (1 - c ^ 2) else 0

/-- Definitional expansion of `ar1CholeskyInv`. -/
theorem ar1CholeskyInv_def (d : ℕ) (c : ℝ) :
    ar1CholeskyInv d c =
      Matrix.of fun (i j : Fin d) ↦
        if i = j then (if i.1 = 0 then 1 else 1 / Real.sqrt (1 - c ^ 2))
        else if i.1 = j.1 + 1 then -c / Real.sqrt (1 - c ^ 2) else 0 := rfl

@[simp, grind =]
theorem ar1CholeskyInv_apply (d : ℕ) (c : ℝ) (i j : Fin d) :
    ar1CholeskyInv d c i j =
      if i = j then (if i.1 = 0 then 1 else 1 / Real.sqrt (1 - c ^ 2))
      else if i.1 = j.1 + 1 then -c / Real.sqrt (1 - c ^ 2) else 0 := rfl

private lemma one_sub_sq_pos {c : ℝ} (hc : c ∈ Set.Ico (0 : ℝ) 1) : 0 < 1 - c ^ 2 := by
  have h1 : 0 < 1 - c := sub_pos.mpr hc.2
  have h2 : 0 < 1 + c := by linarith [hc.1]
  nlinarith

private lemma ar1CholeskyInv_eq_diagonal_mul_kmsLowerBidiag (d : ℕ) (c : ℝ) :
    ar1CholeskyInv d c =
      Matrix.diagonal (fun i : Fin d ↦ if i.1 = 0 then 1 else 1 / Real.sqrt (1 - c ^ 2)) *
        Matrix.kmsLowerBidiag d c := by
  ext i j
  rw [Matrix.diagonal_mul, ar1CholeskyInv_apply, Matrix.kmsLowerBidiag_apply]
  by_cases hij : i = j
  · subst hij
    simp
  · by_cases hstep : i.1 = j.1 + 1
    · simp [hij, hstep, div_eq_inv_mul, mul_comm]
    · simp [hij, hstep]

/-- The lower-bidiagonal Cholesky inverse `B` whitens `ar1CorrMatrix d c`:
`B * ar1CorrMatrix d c * Bᵀ = 1` for `c ∈ [0, 1)`. -/
theorem ar1CholeskyInv_mul_ar1CorrMatrix_mul_transpose (d : ℕ) {c : ℝ}
    (hc : c ∈ Set.Ico (0 : ℝ) 1) :
    ar1CholeskyInv d c * ar1CorrMatrix d c * (ar1CholeskyInv d c)ᵀ = 1 := by
  let w : Fin d → ℝ := fun i ↦ if i.1 = 0 then 1 else 1 / Real.sqrt (1 - c ^ 2)
  have hB : ar1CholeskyInv d c = Matrix.diagonal w * Matrix.kmsLowerBidiag d c :=
    ar1CholeskyInv_eq_diagonal_mul_kmsLowerBidiag d c
  have hcong := Matrix.kmsLowerBidiag_mul_kacMurdockSzego_mul_transpose d c
  have hsq : Real.sqrt (1 - c ^ 2) ^ 2 = 1 - c ^ 2 := Real.sq_sqrt (one_sub_sq_pos hc).le
  calc
    ar1CholeskyInv d c * ar1CorrMatrix d c * (ar1CholeskyInv d c)ᵀ
        = Matrix.diagonal w *
            (Matrix.kmsLowerBidiag d c * Matrix.kacMurdockSzego d c *
              (Matrix.kmsLowerBidiag d c)ᵀ) *
            Matrix.diagonal w := by
          rw [hB, Matrix.transpose_mul, Matrix.diagonal_transpose]
          simp only [Matrix.mul_assoc]
    _ = Matrix.diagonal w * Matrix.diagonal (Matrix.kmsDiag d c) * Matrix.diagonal w := by
          rw [hcong]
    _ = Matrix.diagonal (fun i ↦ w i * Matrix.kmsDiag d c i * w i) := by
          simp only [Matrix.diagonal_mul_diagonal]
    _ = 1 := by
          rw [← Matrix.diagonal_one]
          congr 1
          ext i
          by_cases hi0 : i.1 = 0
          · simp [w, Matrix.kmsDiag_apply, hi0]
          · simp only [w, Matrix.kmsDiag_apply, hi0, ↓reduceIte]
            calc
              (1 / Real.sqrt (1 - c ^ 2)) * (1 - c ^ 2) * (1 / Real.sqrt (1 - c ^ 2))
                  = (1 - c ^ 2) / Real.sqrt (1 - c ^ 2) ^ 2 := by ring
              _ = (1 - c ^ 2) / (1 - c ^ 2) := by rw [hsq]
              _ = 1 := div_self (one_sub_sq_pos hc).ne'

private lemma sub_mul_sq_le (c a b : ℝ) (hc : 0 ≤ c) :
    (a - c * b) ^ 2 ≤ (1 + c) * (a ^ 2 + c * b ^ 2) := by
  have hdiff : (1 + c) * (a ^ 2 + c * b ^ 2) - (a - c * b) ^ 2 = c * (a + b) ^ 2 := by ring
  nlinarith [sq_nonneg (a + b)]

private lemma fin_sum_shift_add_one (d : ℕ) (f : Fin d → ℝ) :
    (∑ j : Fin d, if h : j.1 + 1 < d then f ⟨j.1 + 1, h⟩ else 0) =
      ∑ k : Fin d, if k.1 = 0 then 0 else f k := by
  cases d with
  | zero => simp
  | succ m =>
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ]
    have hlast : ¬ (Fin.last m).1 + 1 < m + 1 := by simp
    have h0 : (0 : Fin (m + 1)).1 = 0 := rfl
    simp only [hlast, ↓reduceDIte, h0, ↓reduceIte, add_zero, zero_add]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj : (Fin.castSucc j).1 + 1 < m + 1 := by simp [Fin.val_castSucc, j.isLt]
    have hsucc : (Fin.succ j).1 ≠ 0 := by simp
    split_ifs
    rfl

private lemma transpose_ar1CholeskyInv_mulVec_apply (d : ℕ) (c : ℝ) (u : Fin d → ℝ)
    (j : Fin d) :
    ((ar1CholeskyInv d c)ᵀ *ᵥ u) j =
      (if j.1 = 0 then u j else (1 / Real.sqrt (1 - c ^ 2)) * u j) +
        if h : j.1 + 1 < d then
          (-c / Real.sqrt (1 - c ^ 2)) * u ⟨j.1 + 1, h⟩
        else 0 := by
  rw [mulVec, dotProduct]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
  have hdiag :
      (ar1CholeskyInv d c)ᵀ j j * u j =
        if j.1 = 0 then u j else (1 / Real.sqrt (1 - c ^ 2)) * u j := by
    simp only [transpose_apply, ar1CholeskyInv_apply, ↓reduceIte]
    split_ifs <;> simp
  by_cases hj : j.1 + 1 < d
  · let j' : Fin d := ⟨j.1 + 1, hj⟩
    have hj'ne : j' ≠ j := by
      intro h
      have hv := congrArg Fin.val h
      dsimp [j'] at hv
      omega
    rw [← Finset.add_sum_erase (Finset.univ.erase j) _
      (Finset.mem_erase.mpr ⟨hj'ne, Finset.mem_univ j'⟩)]
    have hsub :
        (ar1CholeskyInv d c)ᵀ j j' * u j' =
          (-c / Real.sqrt (1 - c ^ 2)) * u ⟨j.1 + 1, hj⟩ := by
      have hne' : (⟨j.1 + 1, hj⟩ : Fin d) ≠ j := hj'ne
      simp [j', transpose_apply, ar1CholeskyInv_apply, hne']
    have hrest :
        ∑ i ∈ (Finset.univ.erase j).erase j', (ar1CholeskyInv d c)ᵀ j i * u i = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hi1 : i ≠ j' := Finset.ne_of_mem_erase hi
      have hi2 : i ≠ j := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hi)
      have hneq : i.1 ≠ j.1 + 1 := by
        intro h
        apply hi1
        ext
        exact h
      simp [transpose_apply, ar1CholeskyInv_apply, hi2, hneq]
    rw [hdiag, hsub, hrest, add_zero]
    simp [hj]
  · have hrest : ∑ i ∈ Finset.univ.erase j, (ar1CholeskyInv d c)ᵀ j i * u i = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hij : i ≠ j := Finset.ne_of_mem_erase hi
      have hneq : i.1 ≠ j.1 + 1 := fun h ↦ hj (h ▸ i.isLt)
      simp [transpose_apply, ar1CholeskyInv_apply, hij, hneq]
    rw [hdiag, hrest, add_zero]
    simp [hj]

/-- Quadratic-form bound for the transpose of `ar1CholeskyInv d c`: for `c ∈ [0, 1)` and any
`u : Fin d → ℝ`, `‖Bᵀ *ᵥ u‖^2 ≤ ((1 + c) / (1 - c)) * ‖u‖^2`. -/
theorem dotProduct_transpose_ar1CholeskyInv_mulVec_le (d : ℕ) {c : ℝ}
    (hc : c ∈ Set.Ico (0 : ℝ) 1) (u : Fin d → ℝ) :
    ((ar1CholeskyInv d c)ᵀ *ᵥ u) ⬝ᵥ ((ar1CholeskyInv d c)ᵀ *ᵥ u) ≤
      ((1 + c) / (1 - c)) * (u ⬝ᵥ u) := by
  set s := Real.sqrt (1 - c ^ 2)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (one_sub_sq_pos hc)
  have hs_ne : s ≠ 0 := hs_pos.ne'
  have hs_sq : s ^ 2 = 1 - c ^ 2 := Real.sq_sqrt (one_sub_sq_pos hc).le
  have h1c_pos : 0 < 1 - c := sub_pos.mpr hc.2
  have h1pc_pos : 0 < 1 + c := by linarith [hc.1]
  have h1pc_ge : 1 ≤ 1 + c := by linarith [hc.1]
  have h1c_le : 1 - c ≤ 1 := by linarith [hc.1]
  have hpoint : ∀ j : Fin d,
      (((ar1CholeskyInv d c)ᵀ *ᵥ u) j) ^ 2 ≤
        (if j.1 = 0 then (1 + c) / (1 - c) else 1 / (1 - c)) * u j ^ 2 +
          if h : j.1 + 1 < d then (c / (1 - c)) * u ⟨j.1 + 1, h⟩ ^ 2 else 0 := by
    intro j
    rw [transpose_ar1CholeskyInv_mulVec_apply]
    by_cases hj0 : j.1 = 0 <;> by_cases hj : j.1 + 1 < d
    · split_ifs
      have hrewrite :
          u j + (-c / s) * u ⟨j.1 + 1, hj⟩ = (s * u j - c * u ⟨j.1 + 1, hj⟩) / s := by
        field_simp
        ring
      rw [hrewrite, div_pow, hs_sq]
      have hsq := sub_mul_sq_le c (s * u j) (u ⟨j.1 + 1, hj⟩) hc.1
      have hdiv :
          (s * u j - c * u ⟨j.1 + 1, hj⟩) ^ 2 / (1 - c ^ 2) ≤
            (1 + c) * ((s * u j) ^ 2 + c * u ⟨j.1 + 1, hj⟩ ^ 2) / ((1 - c) * (1 + c)) := by
        have hfac : 1 - c ^ 2 = (1 - c) * (1 + c) := by ring
        rw [hfac]
        exact div_le_div_of_nonneg_right hsq (mul_pos h1c_pos h1pc_pos).le
      have hsimp :
          (1 + c) * ((s * u j) ^ 2 + c * u ⟨j.1 + 1, hj⟩ ^ 2) / ((1 - c) * (1 + c)) =
            (1 + c) * u j ^ 2 + (c / (1 - c)) * u ⟨j.1 + 1, hj⟩ ^ 2 := by
        have hmul : (s * u j) ^ 2 = (1 - c) * (1 + c) * u j ^ 2 := by
          rw [mul_pow, hs_sq]
          ring
        rw [hmul]
        field_simp
      have hcoeff : 1 + c ≤ (1 + c) / (1 - c) :=
        (le_div_iff₀ h1c_pos).mpr (mul_le_of_le_one_right h1pc_pos.le h1c_le)
      have hle_uj : (1 + c) * u j ^ 2 ≤ ((1 + c) / (1 - c)) * u j ^ 2 :=
        mul_le_mul_of_nonneg_right hcoeff (sq_nonneg _)
      linarith
    · split_ifs
      rw [add_zero, add_zero]
      have hcoeff : 1 ≤ (1 + c) / (1 - c) :=
        (one_le_div h1c_pos).mpr (by linarith [hc.1])
      simpa using mul_le_mul_of_nonneg_right hcoeff (sq_nonneg (u j))
    · split_ifs
      have hrewrite :
          (1 / s) * u j + (-c / s) * u ⟨j.1 + 1, hj⟩ =
            (u j - c * u ⟨j.1 + 1, hj⟩) / s := by
        field_simp
        ring
      rw [hrewrite, div_pow, hs_sq]
      have hsq := sub_mul_sq_le c (u j) (u ⟨j.1 + 1, hj⟩) hc.1
      have hdiv :
          (u j - c * u ⟨j.1 + 1, hj⟩) ^ 2 / (1 - c ^ 2) ≤
            (1 + c) * (u j ^ 2 + c * u ⟨j.1 + 1, hj⟩ ^ 2) / ((1 - c) * (1 + c)) := by
        have hfac : 1 - c ^ 2 = (1 - c) * (1 + c) := by ring
        rw [hfac]
        exact div_le_div_of_nonneg_right hsq (mul_pos h1c_pos h1pc_pos).le
      have hsimp :
          (1 + c) * (u j ^ 2 + c * u ⟨j.1 + 1, hj⟩ ^ 2) / ((1 - c) * (1 + c)) =
            (1 / (1 - c)) * u j ^ 2 + (c / (1 - c)) * u ⟨j.1 + 1, hj⟩ ^ 2 := by
        field_simp
      exact hdiv.trans_eq hsimp
    · split_ifs
      rw [add_zero, add_zero, mul_pow, div_pow, one_pow, hs_sq]
      have hinv : 1 / (1 - c ^ 2) ≤ 1 / (1 - c) := by
        rw [one_div_le_one_div (one_sub_sq_pos hc) h1c_pos]
        nlinarith [hc.1]
      exact mul_le_mul_of_nonneg_right hinv (sq_nonneg (u j))
  calc
    ((ar1CholeskyInv d c)ᵀ *ᵥ u) ⬝ᵥ ((ar1CholeskyInv d c)ᵀ *ᵥ u)
        = ∑ j : Fin d, (((ar1CholeskyInv d c)ᵀ *ᵥ u) j) ^ 2 := by
          simp only [dotProduct, sq]
    _ ≤ ∑ j : Fin d,
          ((if j.1 = 0 then (1 + c) / (1 - c) else 1 / (1 - c)) * u j ^ 2 +
            if h : j.1 + 1 < d then (c / (1 - c)) * u ⟨j.1 + 1, h⟩ ^ 2 else 0) :=
        Finset.sum_le_sum fun j _ ↦ hpoint j
    _ = (∑ j : Fin d, (if j.1 = 0 then (1 + c) / (1 - c) else 1 / (1 - c)) * u j ^ 2) +
          ∑ j : Fin d,
            if h : j.1 + 1 < d then (c / (1 - c)) * u ⟨j.1 + 1, h⟩ ^ 2 else 0 :=
        Finset.sum_add_distrib
    _ = (∑ j : Fin d, (if j.1 = 0 then (1 + c) / (1 - c) else 1 / (1 - c)) * u j ^ 2) +
          ∑ k : Fin d, if k.1 = 0 then 0 else (c / (1 - c)) * u k ^ 2 := by
        congr 1
        exact fin_sum_shift_add_one d (fun k ↦ (c / (1 - c)) * u k ^ 2)
    _ = ∑ j : Fin d, ((1 + c) / (1 - c)) * u j ^ 2 := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hj0 : j.1 = 0
        · simp [hj0]
        · simp [hj0]
          ring
    _ = ((1 + c) / (1 - c)) * (u ⬝ᵥ u) := by
        rw [← Finset.mul_sum]
        simp only [dotProduct, sq]

/-- Euclidean `L²` norm-squared version of `dotProduct_transpose_ar1CholeskyInv_mulVec_le`. -/
theorem norm_sq_transpose_ar1CholeskyInv_mulVec_le (d : ℕ) {c : ℝ}
    (hc : c ∈ Set.Ico (0 : ℝ) 1) (u : EuclideanSpace ℝ (Fin d)) :
    ‖(EuclideanSpace.equiv (Fin d) ℝ).symm ((ar1CholeskyInv d c)ᵀ *ᵥ u)‖ ^ 2 ≤
      ((1 + c) / (1 - c)) * ‖u‖ ^ 2 := by
  have h1 :
      ‖(EuclideanSpace.equiv (Fin d) ℝ).symm ((ar1CholeskyInv d c)ᵀ *ᵥ u)‖ ^ 2 =
        ((ar1CholeskyInv d c)ᵀ *ᵥ u) ⬝ᵥ ((ar1CholeskyInv d c)ᵀ *ᵥ u) := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Real.norm_eq_abs, sq]
  have h2 : ‖u‖ ^ 2 = (u : Fin d → ℝ) ⬝ᵥ (u : Fin d → ℝ) := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Real.norm_eq_abs, sq]
  rw [h1, h2]
  exact dotProduct_transpose_ar1CholeskyInv_mulVec_le d hc u

/-- Uniform Rayleigh lower bound for `ar1CorrMatrix d c` (`c ∈ [0, 1)`):
`((1 - c) / (1 + c)) * (v ⬝ᵥ v) ≤ v ⬝ᵥ (ar1CorrMatrix d c *ᵥ v)`. -/
theorem rayleigh_lower_ar1CorrMatrix (d : ℕ) {c : ℝ} (hc : c ∈ Set.Ico (0 : ℝ) 1)
    (v : Fin d → ℝ) :
    ((1 - c) / (1 + c)) * (v ⬝ᵥ v) ≤ v ⬝ᵥ (ar1CorrMatrix d c *ᵥ v) := by
  set B := ar1CholeskyInv d c
  set A := ar1CorrMatrix d c
  have hBAB : (B * A) * Bᵀ = 1 := ar1CholeskyInv_mul_ar1CorrMatrix_mul_transpose d hc
  have hBtBA : Bᵀ * (B * A) = 1 := _root_.mul_eq_one_comm.mp hBAB
  let u : Fin d → ℝ := (B * A) *ᵥ v
  have hBu : Bᵀ *ᵥ u = v := by
    dsimp [u]
    rw [mulVec_mulVec, hBtBA, one_mulVec]
  have huv : u ⬝ᵥ u = v ⬝ᵥ (A *ᵥ v) := by
    calc
      u ⬝ᵥ u = u ⬝ᵥ ((B * A) *ᵥ v) := rfl
      _ = u ⬝ᵥ (B *ᵥ (A *ᵥ v)) := by rw [mulVec_mulVec]
      _ = (u ᵥ* B) ⬝ᵥ (A *ᵥ v) := by rw [dotProduct_mulVec]
      _ = (Bᵀ *ᵥ u) ⬝ᵥ (A *ᵥ v) := by rw [mulVec_transpose]
      _ = v ⬝ᵥ (A *ᵥ v) := by rw [hBu]
  have hbound : v ⬝ᵥ v ≤ ((1 + c) / (1 - c)) * (v ⬝ᵥ (A *ᵥ v)) := by
    calc
      v ⬝ᵥ v = (Bᵀ *ᵥ u) ⬝ᵥ (Bᵀ *ᵥ u) := by rw [hBu]
      _ ≤ ((1 + c) / (1 - c)) * (u ⬝ᵥ u) :=
        dotProduct_transpose_ar1CholeskyInv_mulVec_le d hc u
      _ = ((1 + c) / (1 - c)) * (v ⬝ᵥ (A *ᵥ v)) := by rw [huv]
  have h1c_pos : 0 < 1 - c := sub_pos.mpr hc.2
  have h1pc_pos : 0 < 1 + c := by linarith [hc.1]
  have hratio_pos : 0 < (1 - c) / (1 + c) := div_pos h1c_pos h1pc_pos
  calc
    ((1 - c) / (1 + c)) * (v ⬝ᵥ v)
        ≤ ((1 - c) / (1 + c)) * (((1 + c) / (1 - c)) * (v ⬝ᵥ (A *ᵥ v))) :=
          mul_le_mul_of_nonneg_left hbound hratio_pos.le
    _ = v ⬝ᵥ (A *ᵥ v) := by
          have h1c_ne : 1 - c ≠ 0 := h1c_pos.ne'
          have h1pc_ne : 1 + c ≠ 0 := h1pc_pos.ne'
          field_simp

/-- Every eigenvalue of `ar1CorrMatrix d c` for `c ∈ [0, 1)` is bounded below by
`(1 - c) / (1 + c)`. -/
theorem le_eigenvalues_ar1CorrMatrix (d : ℕ) {c : ℝ} (hc : c ∈ Set.Ico (0 : ℝ) 1) (i : Fin d) :
    (1 - c) / (1 + c) ≤ (isHermitian_ar1CorrMatrix d c).eigenvalues i := by
  let hA := isHermitian_ar1CorrMatrix d c
  let v : EuclideanSpace ℝ (Fin d) := hA.eigenvectorBasis i
  have hv : ‖v‖ = 1 := hA.eigenvectorBasis.orthonormal.1 i
  have hvv : (v : Fin d → ℝ) ⬝ᵥ (v : Fin d → ℝ) = 1 := by
    have hsq : ‖v‖ ^ 2 = (v : Fin d → ℝ) ⬝ᵥ (v : Fin d → ℝ) := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [Real.norm_eq_abs, sq]
    rw [← hsq, hv, one_pow]
  have heig : hA.eigenvalues i = (v : Fin d → ℝ) ⬝ᵥ (ar1CorrMatrix d c *ᵥ (v : Fin d → ℝ)) := by
    have he := hA.eigenvalues_eq i
    simpa [v] using he
  calc
    (1 - c) / (1 + c) = ((1 - c) / (1 + c)) * ((v : Fin d → ℝ) ⬝ᵥ (v : Fin d → ℝ)) := by
      rw [hvv, mul_one]
    _ ≤ (v : Fin d → ℝ) ⬝ᵥ (ar1CorrMatrix d c *ᵥ (v : Fin d → ℝ)) :=
      rayleigh_lower_ar1CorrMatrix d hc v
    _ = hA.eigenvalues i := heig.symm

/-- Two-sided sharp spectral enclosure for `ar1CorrMatrix d c` when `c ∈ [0, 1)`:
all eigenvalues lie in `[(1 - c) / (1 + c), (1 + c) / (1 - c)]`. -/
theorem eigenvalues_ar1CorrMatrix_mem_Icc (d : ℕ) {c : ℝ} (hc : c ∈ Set.Ico (0 : ℝ) 1)
    (i : Fin d) :
    (isHermitian_ar1CorrMatrix d c).eigenvalues i ∈
      Set.Icc ((1 - c) / (1 + c)) ((1 + c) / (1 - c)) :=
  ⟨le_eigenvalues_ar1CorrMatrix d hc i, eigenvalues_ar1CorrMatrix_le d hc i⟩

/-- For every `c ∈ [0, 1)` and dimension `d`, `ar1CorrMatrix d c` is positive definite. -/
theorem posDef_ar1CorrMatrix (d : ℕ) {c : ℝ} (hc : c ∈ Set.Ico (0 : ℝ) 1) :
    (ar1CorrMatrix d c).PosDef :=
  Matrix.posDef_kacMurdockSzego d (abs_lt.mpr ⟨by linarith [hc.1], hc.2⟩)

end Papers.arxiv_2105_09028
