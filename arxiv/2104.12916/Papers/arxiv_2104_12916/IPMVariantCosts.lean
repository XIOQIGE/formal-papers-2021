module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samah Karim, Edgar Solomonik, "Efficient
   Preconditioners for Interior Point Methods via a New Schur Complement-Based Strategy",
   arXiv:2104.12916, https://arxiv.org/abs/2104.12916, DOI: https://doi.org/10.1137/21m1416552.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2104_12916.InequalityReducedSystem
public import Papers.arxiv_2104_12916.SparseKernelCosts

/-!
# IPM Variant Flop Cost Models, Theoretical PCG Bounds, and Speedup Metrics

Formalization of Sections 5.1, 5.2 (``, ``), and 6.3
(``) of Samah Karim and Edgar Solomonik, *Efficient Preconditioners for Interior
Point Methods via a New Schur Complement-Based Strategy*, `arXiv:2104.12916`, *SIAM Journal on
Matrix Analysis and Applications* (2022), under standard Lean axioms.

1. **Seven IPM variant flop models**: `costDKC`, `costUKC`, `costCPKC`, `costRGKC`, `costUKF`,
   `costPLKF`, `costPHKF`; matrix specializations `costDKCMatrix`, `costUKFMatrix`,
   `costPLKFMatrix`, `costPHKFMatrix`; simple-bound (`C = 1`) closed forms; zero-iteration lemmas;
   `` component breakdowns; and `PL-KF` vs. `U-KF`.
2. **Exact-arithmetic PCG bounds, triangular factors, and variant comparisons**: iteration
   monotonicity, `costPLKFMatrix_le_dof_bound`, `costPHKFMatrix_le_eqCard_bound`, Cholesky and
   block-$LDL^\top$ factor predicates (`IsCholeskyFactor`, `IsBlockLDLTFactor`) on
   `highDofDiagPrecond` and `kktSubsystem`, and crossover inequalities across the variants.
3. **Speedup metrics & `[Nontrivial]` witnesses**: `speedupVsDirectUnprecond`,
   `speedupSingleFactVsAlt`, `geomMeanOver` criteria, and concrete scalar and `Fin 2` IPM matrix
   witnesses.

## Main declarations

- Variant costs: `costDKC`, `costUKC`, `costCPKC`, `costRGKC`, `costUKF`, `costPLKF`, `costPHKF`,
  `costDKCMatrix`, `costUKFMatrix`, `costPLKFMatrix`, `costPHKFMatrix`,
  `costPLKFMatrix_one_bounds`, `costPHKFMatrix_one_bounds`, `costPLKF_lt_costUKF_of_lt_iter`.
- PCG bounds, triangular factors & comparisons: `costPLKF_mono_iter`, `costPHKF_mono_iter`,
  `costPLKFMatrix_le_dof_bound`, `costPHKFMatrix_le_eqCard_bound`, `IsCholeskyFactor`,
  `IsBlockLDLTFactor`, `isCholeskyFactor_highDofDiagPrecond_diagonal_one`,
  `kktSubsystem_isBlockLDLTFactor_fromBlocks`, `costFact_PLKF_le_mul_NI`,
  `costSpmm_PHKF_le_mul_NI`, `costCPKC_le_costRGKC_of_le`, `costPHKF_lt_costPLKF_iff`,
  `costPLKF_lt_costDKC_of_fact_savings`, `costPLKF_lt_costDKC_of_large_NI`.
- Speedup metrics & witnesses: `speedupVsDirectUnprecond`, `speedupSingleFactVsAlt`,
  `max_speedupVsDirectUnprecond_eq_div_min`, `speedupSingleFactVsAlt_eq_ratio_of_best`,
  `logb_two_speedupSingleFactVsAlt`, `geomMeanOver_speedupSingleFactVsAlt_pos`,
  `one_lt_geomMeanOver_speedupSingleFactVsAlt_iff`, `exists_costPLKF_lt_costDKC_witness`,
  `exists_costPHKF_lt_costPLKF_witness`, `exists_speedupSingleFactVsAlt_gt_one_witness`,
  `exists_ipm_matrix_cost_witness_fin2`.

## Source correspondence

- `performance-analysis.tex` (``): ``,
  ``, lines 104--206, ``, lines 244--250.
- `results.tex` (lines 1, 110--120) and `results-cutest.tex` (``, lines 45--83).

## Formalization Notes

None in the cost formulas and speedup metrics formalized in this module.
-/

public section

open Matrix
open scoped BigOperators

namespace Papers.arxiv_2104_12916

/-! ### 1. Seven IPM Variant Flop Cost Models and `` Decompositions -/

section IPMVariantCosts

/-- Flop cost of direct augmented-system variant **D-KC** (`performance-analysis.tex:108`). -/
def costDKC (N_I cFactKC cTrsvLKC cSpmvC cSpmmCTDC : ℕ) : ℕ :=
  N_I * (cFactKC + 2 * cTrsvLKC + 2 * cSpmvC + cSpmmCTDC)
theorem costDKC_def (N_I cFactKC cTrsvLKC cSpmvC cSpmmCTDC : ℕ) :
    costDKC N_I cFactKC cTrsvLKC cSpmvC cSpmmCTDC =
      N_I * (cFactKC + 2 * cTrsvLKC + 2 * cSpmvC + cSpmmCTDC) := by rfl

/-- Flop cost of unpreconditioned BiCGSTAB variant **U-KC** (`performance-analysis.tex:121`). -/
def costUKC (N_I n_kr cSpmvKC cSpmvC cSpmmCTDC : ℕ) : ℕ :=
  N_I * (n_kr * (2 * cSpmvKC) + 2 * cSpmvC + cSpmmCTDC)
theorem costUKC_def (N_I n_kr cSpmvKC cSpmvC cSpmmCTDC : ℕ) :
    costUKC N_I n_kr cSpmvKC cSpmvC cSpmmCTDC =
      N_I * (n_kr * (2 * cSpmvKC) + 2 * cSpmvC + cSpmmCTDC) := by rfl

/-- Flop cost of constraint-preconditioned variant **CP-KC** (`performance-analysis.tex:130`). -/
def costCPKC (N_I n_kr cFactPCP cTrsvLPCP cSpmvKC cSpmvC cSpmmCTDC : ℕ) : ℕ :=
  N_I * (cFactPCP + n_kr * (4 * cTrsvLPCP) + n_kr * (2 * cSpmvKC) + 2 * cSpmvC + cSpmmCTDC)
theorem costCPKC_def (N_I n_kr cFactPCP cTrsvLPCP cSpmvKC cSpmvC cSpmmCTDC : ℕ) :
    costCPKC N_I n_kr cFactPCP cTrsvLPCP cSpmvKC cSpmvC cSpmmCTDC = N_I * (cFactPCP +
      n_kr * (4 * cTrsvLPCP) + n_kr * (2 * cSpmvKC) + 2 * cSpmvC + cSpmmCTDC) := by rfl

/-- Flop cost of Rees--Greif block-diagonal variant **RG-KC** (`performance-analysis.tex:143`). -/
def costRGKC (N_I n_kr cFactPRG cTrsvLPRG cSpmvKC cSpmmATDWA cNormG cSpmvC cSpmmCTDC : ℕ) : ℕ :=
  N_I * (cFactPRG + n_kr * (4 * cTrsvLPRG) + n_kr * (2 * cSpmvKC) +
    cSpmmATDWA + cNormG + 2 * cSpmvC + cSpmmCTDC)
theorem costRGKC_def (N_I n_kr cFactPRG cTrsvLPRG cSpmvKC cSpmmATDWA cNormG cSpmvC cSpmmCTDC : ℕ) :
    costRGKC N_I n_kr cFactPRG cTrsvLPRG cSpmvKC cSpmmATDWA cNormG cSpmvC cSpmmCTDC =
      N_I * (cFactPRG + n_kr * (4 * cTrsvLPRG) + n_kr * (2 * cSpmvKC) +
        cSpmmATDWA + cNormG + 2 * cSpmvC + cSpmmCTDC) := by rfl

/-- Flop cost of unpreconditioned CG variant **U-KF** on $K_F$ (``). -/
def costUKF (N_I n_kr cFactF cTrsvLF cSpmvC : ℕ) : ℕ :=
  cFactF + N_I * (4 * cTrsvLF + 2 * cSpmvC + 2 * n_kr * cTrsvLF + 2 * n_kr * cSpmvC)
theorem costUKF_def (N_I n_kr cFactF cTrsvLF cSpmvC : ℕ) :
    costUKF N_I n_kr cFactF cTrsvLF cSpmvC =
      cFactF + N_I * (4 * cTrsvLF + 2 * cSpmvC + 2 * n_kr * cTrsvLF + 2 * n_kr * cSpmvC) := by rfl

/-- Flop cost of low-d.o.f. PCG variant **PL-KF** (`performance-analysis.tex:182`). -/
def costPLKF (N_I n_kr cFactF cTrsvLF cSpmvC : ℕ) : ℕ :=
  cFactF + N_I * (4 * cTrsvLF + 2 * cSpmvC + 2 * n_kr * cTrsvLF + 2 * n_kr * cSpmvC)
theorem costPLKF_def (N_I n_kr cFactF cTrsvLF cSpmvC : ℕ) :
    costPLKF N_I n_kr cFactF cTrsvLF cSpmvC =
      cFactF + N_I * (4 * cTrsvLF + 2 * cSpmvC + 2 * n_kr * cTrsvLF + 2 * n_kr * cSpmvC) := by rfl

/-- Flop cost of high-d.o.f. PCG variant **PH-KF** (`performance-analysis.tex:199-200`). -/
def costPHKF (N_I n_kr cFactF cSpmmCDHCT cFactPH cTrsvLF cTrsvLPH cSpmvC : ℕ) : ℕ :=
  cFactF + cSpmmCDHCT + N_I * (4 * cTrsvLF + 2 * cSpmvC + 2 * n_kr * cTrsvLF +
    2 * n_kr * cSpmvC + cFactPH + 2 * n_kr * cTrsvLPH)
theorem costPHKF_def (N_I n_kr cFactF cSpmmCDHCT cFactPH cTrsvLF cTrsvLPH cSpmvC : ℕ) :
    costPHKF N_I n_kr cFactF cSpmmCDHCT cFactPH cTrsvLF cTrsvLPH cSpmvC =
      cFactF + cSpmmCDHCT + N_I * (4 * cTrsvLF + 2 * cSpmvC + 2 * n_kr * cTrsvLF +
        2 * n_kr * cSpmvC + cFactPH + 2 * n_kr * cTrsvLPH) := by rfl

section MatrixSpecializations
variable {n m₁ m₂ α : Type*} [Fintype n] [Fintype m₁] [Zero α]

/-- Matrix-level specialization of `costUKF` on triangular factor `L_F` of $F$ and matrix `C`. -/
noncomputable def costUKFMatrix (N_I n_kr : ℕ) (L_F : Matrix (n ⊕ m₁) (n ⊕ m₁) α)
    (C : Matrix m₂ n α) : ℕ := costUKF N_I n_kr (costFact L_F) (costTrsv L_F) (costSpmv C)
theorem costUKFMatrix_def (N_I n_kr : ℕ) (L_F : Matrix (n ⊕ m₁) (n ⊕ m₁) α) (C : Matrix m₂ n α) :
    costUKFMatrix N_I n_kr L_F C = costUKF N_I n_kr (costFact L_F) (costTrsv L_F) (costSpmv C) := by
  rfl

/-- Matrix-level specialization of `costPLKF` on triangular factor `L_F` of $F$ and matrix `C`. -/
noncomputable def costPLKFMatrix (N_I n_kr : ℕ) (L_F : Matrix (n ⊕ m₁) (n ⊕ m₁) α)
    (C : Matrix m₂ n α) : ℕ := costPLKF N_I n_kr (costFact L_F) (costTrsv L_F) (costSpmv C)
theorem costPLKFMatrix_def (N_I n_kr : ℕ) (L_F : Matrix (n ⊕ m₁) (n ⊕ m₁) α) (C : Matrix m₂ n α) :
    costPLKFMatrix N_I n_kr L_F C =
      costPLKF N_I n_kr (costFact L_F) (costTrsv L_F) (costSpmv C) := by rfl

section WithFintypeM2
variable [Fintype m₂]

/-- Matrix-level specialization of `costDKC` on triangular factor `L_KC` of $K_C$ and matrix `C`. -/
noncomputable def costDKCMatrix (N_I : ℕ) (L_KC : Matrix (n ⊕ m₁) (n ⊕ m₁) α)
    (C : Matrix m₂ n α) : ℕ :=
  costDKC N_I (costFact L_KC) (costTrsv L_KC) (costSpmv C) (costSpmmTransLeft C)
theorem costDKCMatrix_def (N_I : ℕ) (L_KC : Matrix (n ⊕ m₁) (n ⊕ m₁) α) (C : Matrix m₂ n α) :
    costDKCMatrix N_I L_KC C =
      costDKC N_I (costFact L_KC) (costTrsv L_KC) (costSpmv C) (costSpmmTransLeft C) := by rfl

/-- Matrix-level specialization of `costPHKF` on factors `L_F` of $F$, `L_PH` of $P_H$, and `C`. -/
noncomputable def costPHKFMatrix (N_I n_kr : ℕ) (L_F : Matrix (n ⊕ m₁) (n ⊕ m₁) α)
    (L_PH : Matrix m₂ m₂ α) (C : Matrix m₂ n α) : ℕ := costPHKF N_I n_kr (costFact L_F)
  (costSpmmTransRight C) (costFact L_PH) (costTrsv L_F) (costTrsv L_PH) (costSpmv C)
theorem costPHKFMatrix_def (N_I n_kr : ℕ) (L_F : Matrix (n ⊕ m₁) (n ⊕ m₁) α)
    (L_PH : Matrix m₂ m₂ α) (C : Matrix m₂ n α) :
    costPHKFMatrix N_I n_kr L_F L_PH C = costPHKF N_I n_kr (costFact L_F) (costSpmmTransRight C)
      (costFact L_PH) (costTrsv L_F) (costTrsv L_PH) (costSpmv C) := by rfl

end WithFintypeM2

section SimpleBoundsMatrixCosts
variable [DecidableEq n] [One α] [NeZero (1 : α)]

/-- Closed-form **PL-KF** flop count under simple bounds `C = 1` (`performance-analysis.tex:249`).
-/
theorem costPLKFMatrix_one_bounds (N_I n_kr : ℕ) (L_F : Matrix (n ⊕ m₁) (n ⊕ m₁) α) :
    costPLKFMatrix N_I n_kr L_F (1 : Matrix n n α) = costFact L_F +
      2 * N_I * (2 + n_kr) * costTrsv L_F + 4 * N_I * (1 + n_kr) * Fintype.card n := by
  rw [costPLKFMatrix_def, costPLKF_def, costSpmv_one]; ring

/-- Closed-form **PH-KF** flop count under simple bounds `C = 1` (`performance-analysis.tex:249`).
-/
theorem costPHKFMatrix_one_bounds (N_I n_kr : ℕ) (L_F : Matrix (n ⊕ m₁) (n ⊕ m₁) α)
    (L_PH : Matrix n n α) : costPHKFMatrix N_I n_kr L_F L_PH (1 : Matrix n n α) =
      (costFact L_F + N_I * costFact L_PH) + 2 * N_I * ((2 + n_kr) * costTrsv L_F +
        n_kr * costTrsv L_PH) + 4 * N_I * (1 + n_kr) * Fintype.card n + Fintype.card n := by
  rw [costPHKFMatrix_def, costPHKF_def, costSpmv_one, costSpmmTransRight_one]; ring

end SimpleBoundsMatrixCosts
end MatrixSpecializations

@[simp, grind =] theorem costDKC_zero_iter (cFactKC cTrsvLKC cSpmvC cSpmmCTDC : ℕ) :
    costDKC 0 cFactKC cTrsvLKC cSpmvC cSpmmCTDC = 0 := by simp [costDKC_def]
@[simp, grind =] theorem costUKC_zero_iter (n_kr cSpmvKC cSpmvC cSpmmCTDC : ℕ) :
    costUKC 0 n_kr cSpmvKC cSpmvC cSpmmCTDC = 0 := by simp [costUKC_def]
@[simp, grind =] theorem costCPKC_zero_iter (n_kr cFactPCP cTrsvLPCP cSpmvKC cSpmvC cSpmmCTDC : ℕ) :
    costCPKC 0 n_kr cFactPCP cTrsvLPCP cSpmvKC cSpmvC cSpmmCTDC = 0 := by simp [costCPKC_def]
@[simp, grind =] theorem costRGKC_zero_iter
    (n_kr cFactPRG cTrsvLPRG cSpmvKC cSpmmATDWA cNormG cSpmvC cSpmmCTDC : ℕ) :
    costRGKC 0 n_kr cFactPRG cTrsvLPRG cSpmvKC cSpmmATDWA cNormG cSpmvC cSpmmCTDC = 0 := by
  simp [costRGKC_def]
@[simp, grind =] theorem costUKF_zero_iter (n_kr cFactF cTrsvLF cSpmvC : ℕ) :
    costUKF 0 n_kr cFactF cTrsvLF cSpmvC = cFactF := by simp [costUKF_def]
@[simp, grind =] theorem costPLKF_zero_iter (n_kr cFactF cTrsvLF cSpmvC : ℕ) :
    costPLKF 0 n_kr cFactF cTrsvLF cSpmvC = cFactF := by simp [costPLKF_def]
@[simp, grind =] theorem costPHKF_zero_iter
    (n_kr cFactF cSpmmCDHCT cFactPH cTrsvLF cTrsvLPH cSpmvC : ℕ) :
    costPHKF 0 n_kr cFactF cSpmmCDHCT cFactPH cTrsvLF cTrsvLPH cSpmvC = cFactF + cSpmmCDHCT := by
  simp [costPHKF_def]

/-- Component breakdown of **D-KC** matching ``. -/
theorem costDKC_eq_table (N_I cFactKC cTrsvLKC cSpmvC cSpmmCTDC : ℕ) :
    costDKC N_I cFactKC cTrsvLKC cSpmvC cSpmmCTDC =
      N_I * cFactKC + 2 * N_I * cTrsvLKC + 2 * N_I * cSpmvC + N_I * cSpmmCTDC := by
  rw [costDKC_def]; ring
/-- Component breakdown of **U-KC** matching ``. -/
theorem costUKC_eq_table (N_I n_kr cSpmvKC cSpmvC cSpmmCTDC : ℕ) :
    costUKC N_I n_kr cSpmvKC cSpmvC cSpmmCTDC =
      2 * N_I * (n_kr * cSpmvKC + cSpmvC) + N_I * cSpmmCTDC := by rw [costUKC_def]; ring
/-- Component breakdown of **CP-KC** matching ``. -/
theorem costCPKC_eq_table (N_I n_kr cFactPCP cTrsvLPCP cSpmvKC cSpmvC cSpmmCTDC : ℕ) :
    costCPKC N_I n_kr cFactPCP cTrsvLPCP cSpmvKC cSpmvC cSpmmCTDC = N_I * cFactPCP +
      4 * N_I * n_kr * cTrsvLPCP + 2 * N_I * (n_kr * cSpmvKC + cSpmvC) + N_I * cSpmmCTDC := by
  rw [costCPKC_def]; ring
/-- Component breakdown of **RG-KC** matching ``. -/
theorem costRGKC_eq_table
    (N_I n_kr cFactPRG cTrsvLPRG cSpmvKC cSpmmATDWA cNormG cSpmvC cSpmmCTDC : ℕ) :
    costRGKC N_I n_kr cFactPRG cTrsvLPRG cSpmvKC cSpmmATDWA cNormG cSpmvC cSpmmCTDC =
      N_I * cFactPRG + 4 * N_I * n_kr * cTrsvLPRG + 2 * N_I * (n_kr * cSpmvKC + cSpmvC) +
        N_I * (cSpmmCTDC + cSpmmATDWA) + N_I * cNormG := by rw [costRGKC_def]; ring
/-- Component breakdown of **U-KF** into Factorization, TRSV, SpMV, and SpMM (`0`) costs. -/
theorem costUKF_eq_table (N_I n_kr cFactF cTrsvLF cSpmvC : ℕ) :
    costUKF N_I n_kr cFactF cTrsvLF cSpmvC =
      cFactF + 2 * N_I * (2 + n_kr) * cTrsvLF + 2 * N_I * (1 + n_kr) * cSpmvC := by
  rw [costUKF_def]; ring
/-- Component breakdown of **PL-KF** matching ``. -/
theorem costPLKF_eq_table (N_I n_kr cFactF cTrsvLF cSpmvC : ℕ) :
    costPLKF N_I n_kr cFactF cTrsvLF cSpmvC =
      cFactF + 2 * N_I * (2 + n_kr) * cTrsvLF + 2 * N_I * (1 + n_kr) * cSpmvC := by
  rw [costPLKF_def]; ring
/-- Component breakdown of **PH-KF** matching ``. -/
theorem costPHKF_eq_table (N_I n_kr cFactF cSpmmCDHCT cFactPH cTrsvLF cTrsvLPH cSpmvC : ℕ) :
    costPHKF N_I n_kr cFactF cSpmmCDHCT cFactPH cTrsvLF cTrsvLPH cSpmvC =
      (cFactF + N_I * cFactPH) + 2 * N_I * ((2 + n_kr) * cTrsvLF + n_kr * cTrsvLPH) +
        2 * N_I * (1 + n_kr) * cSpmvC + cSpmmCDHCT := by rw [costPHKF_def]; ring
/-- **PL-KF** and **U-KF** share the same flop formula at equal CG iteration counts `n_kr`. -/
theorem costPLKF_eq_costUKF_at_equal_iter (N_I n_kr cFactF cTrsvLF cSpmvC : ℕ) :
    costPLKF N_I n_kr cFactF cTrsvLF cSpmvC = costUKF N_I n_kr cFactF cTrsvLF cSpmvC := by rfl

/-- **PL-KF** saves flops over **U-KF** whenever `n_kr_PL < n_kr_U`, `0 < N_I`, and
`0 < cTrsvLF + cSpmvC` (`results.tex:112-118`). -/
theorem costPLKF_lt_costUKF_of_lt_iter {N_I n_kr_PL n_kr_U cFactF cTrsvLF cSpmvC : ℕ}
    (hNI : 0 < N_I) (hCost : 0 < cTrsvLF + cSpmvC) (hkr : n_kr_PL < n_kr_U) :
    costPLKF N_I n_kr_PL cFactF cTrsvLF cSpmvC < costUKF N_I n_kr_U cFactF cTrsvLF cSpmvC := by
  rw [costPLKF_def, costUKF_def]
  have hmul := Nat.mul_lt_mul_of_pos_left hkr (Nat.mul_pos (Nat.mul_pos Nat.zero_lt_two hNI) hCost)
  have hL : cFactF + N_I * (4 * cTrsvLF + 2 * cSpmvC + 2 * n_kr_PL * cTrsvLF +
      2 * n_kr_PL * cSpmvC) = cFactF + N_I * (4 * cTrsvLF + 2 * cSpmvC) +
      2 * N_I * (cTrsvLF + cSpmvC) * n_kr_PL := by ring
  have hU : cFactF + N_I * (4 * cTrsvLF + 2 * cSpmvC + 2 * n_kr_U * cTrsvLF +
      2 * n_kr_U * cSpmvC) = cFactF + N_I * (4 * cTrsvLF + 2 * cSpmvC) +
      2 * N_I * (cTrsvLF + cSpmvC) * n_kr_U := by ring
  rw [hL, hU]; exact Nat.add_lt_add_left hmul _

/-! ### 2. Exact-Arithmetic PCG Cost Bounds, Triangular Factors, and Variant Comparisons -/

/-- Monotonicity of `costPLKF` in the Krylov iteration count `n_kr`. -/
theorem costPLKF_mono_iter {n₁ n₂ : ℕ} (hn : n₁ ≤ n₂) (N_I cFactF cTrsvLF cSpmvC : ℕ) :
    costPLKF N_I n₁ cFactF cTrsvLF cSpmvC ≤ costPLKF N_I n₂ cFactF cTrsvLF cSpmvC := by
  rw [costPLKF_def, costPLKF_def]
  have h1 := Nat.mul_le_mul_right cTrsvLF (Nat.mul_le_mul_left 2 hn)
  have h2 := Nat.mul_le_mul_right cSpmvC (Nat.mul_le_mul_left 2 hn)
  exact Nat.add_le_add_left (Nat.mul_le_mul_left N_I (by omega)) cFactF

/-- Monotonicity of `costPHKF` in the Krylov iteration count `n_kr`. -/
theorem costPHKF_mono_iter {n₁ n₂ : ℕ} (hn : n₁ ≤ n₂)
    (N_I cFactF cSpmmCDHCT cFactPH cTrsvLF cTrsvLPH cSpmvC : ℕ) :
    costPHKF N_I n₁ cFactF cSpmmCDHCT cFactPH cTrsvLF cTrsvLPH cSpmvC ≤
      costPHKF N_I n₂ cFactF cSpmmCDHCT cFactPH cTrsvLF cTrsvLPH cSpmvC := by
  rw [costPHKF_def, costPHKF_def]
  have h1 := Nat.mul_le_mul_right cTrsvLF (Nat.mul_le_mul_left 2 hn)
  have h2 := Nat.mul_le_mul_right cSpmvC (Nat.mul_le_mul_left 2 hn)
  have h3 := Nat.mul_le_mul_right cTrsvLPH (Nat.mul_le_mul_left 2 hn)
  exact Nat.add_le_add_left (Nat.mul_le_mul_left N_I (by omega)) (cFactF + cSpmmCDHCT)

section MatrixPCGBounds
variable {n m₁ m₂ α : Type*} [Fintype n] [Fintype m₁] [Zero α]

/-- Matrix-level monotonicity of `costPLKFMatrix` in `n_kr`. -/
theorem costPLKFMatrix_mono_iter {n₁ n₂ : ℕ} (hn : n₁ ≤ n₂) (N_I : ℕ)
    (L_F : Matrix (n ⊕ m₁) (n ⊕ m₁) α) (C : Matrix m₂ n α) :
    costPLKFMatrix N_I n₁ L_F C ≤ costPLKFMatrix N_I n₂ L_F C :=
  costPLKF_mono_iter hn N_I (costFact L_F) (costTrsv L_F) (costSpmv C)

/-- Matrix-level monotonicity of `costPHKFMatrix` in `n_kr`. -/
theorem costPHKFMatrix_mono_iter [Fintype m₂] {n₁ n₂ : ℕ} (hn : n₁ ≤ n₂) (N_I : ℕ)
    (L_F : Matrix (n ⊕ m₁) (n ⊕ m₁) α) (L_PH : Matrix m₂ m₂ α) (C : Matrix m₂ n α) :
    costPHKFMatrix N_I n₁ L_F L_PH C ≤ costPHKFMatrix N_I n₂ L_F L_PH C :=
  costPHKF_mono_iter hn N_I (costFact L_F) (costSpmmTransRight C) (costFact L_PH)
    (costTrsv L_F) (costTrsv L_PH) (costSpmv C)

/-- Exact-arithmetic PCG flop bound for **PL-KF** (``). -/
theorem costPLKFMatrix_le_dof_bound {n_kr : ℕ} (hkr : n_kr ≤ degreesOfFreedom n m₁ + 1)
    (N_I : ℕ) (L_F : Matrix (n ⊕ m₁) (n ⊕ m₁) α) (C : Matrix m₂ n α) :
    costPLKFMatrix N_I n_kr L_F C ≤ costPLKFMatrix N_I (degreesOfFreedom n m₁ + 1) L_F C :=
  costPLKFMatrix_mono_iter hkr N_I L_F C

/-- Exact-arithmetic PCG flop bound for **PH-KF** (``). -/
theorem costPHKFMatrix_le_eqCard_bound [Fintype m₂] {n_kr : ℕ}
    (hkr : n_kr ≤ Fintype.card m₁ + 1) (N_I : ℕ) (L_F : Matrix (n ⊕ m₁) (n ⊕ m₁) α)
    (L_PH : Matrix m₂ m₂ α) (C : Matrix m₂ n α) :
    costPHKFMatrix N_I n_kr L_F L_PH C ≤ costPHKFMatrix N_I (Fintype.card m₁ + 1) L_F L_PH C :=
  costPHKFMatrix_mono_iter hkr N_I L_F L_PH C

end MatrixPCGBounds

section TriangularFactorizations

/-- Lower-triangular Cholesky factor predicate `L.IsLowerTriangular ∧ L * Lᵀ = M`. -/
def IsCholeskyFactor {ι : Type*} [Fintype ι] [LT ι] (M L : Matrix ι ι ℝ) : Prop :=
  L.IsLowerTriangular ∧ L * Lᵀ = M
theorem isCholeskyFactor_def {ι : Type*} [Fintype ι] [LT ι] (M L : Matrix ι ι ℝ) :
    IsCholeskyFactor M L ↔ L.IsLowerTriangular ∧ L * Lᵀ = M := by rfl
@[simp, grind =] theorem isCholeskyFactor_iff {ι : Type*} [Fintype ι] [LT ι]
    {M L : Matrix ι ι ℝ} : IsCholeskyFactor M L ↔ L.IsLowerTriangular ∧ L * Lᵀ = M := by rfl

/-- Block-lower-triangular $LDL^\top$ factor predicate for symmetric indefinite systems. -/
def IsBlockLDLTFactor {ι β : Type*} [Fintype ι] [DecidableEq ι] [LT β]
    (b : ι → β) (M L : Matrix ι ι ℝ) (d : ι → ℝ) : Prop :=
  L.BlockTriangular (OrderDual.toDual ∘ b) ∧ L * Matrix.diagonal d * Lᵀ = M
theorem isBlockLDLTFactor_def {ι β : Type*} [Fintype ι] [DecidableEq ι] [LT β]
    (b : ι → β) (M L : Matrix ι ι ℝ) (d : ι → ℝ) : IsBlockLDLTFactor b M L d ↔
      L.BlockTriangular (OrderDual.toDual ∘ b) ∧ L * Matrix.diagonal d * Lᵀ = M := by rfl
@[simp, grind =] theorem isBlockLDLTFactor_iff {ι β : Type*} [Fintype ι] [DecidableEq ι] [LT β]
    {b : ι → β} {M L : Matrix ι ι ℝ} {d : ι → ℝ} : IsBlockLDLTFactor b M L d ↔
      L.BlockTriangular (OrderDual.toDual ∘ b) ∧ L * Matrix.diagonal d * Lᵀ = M := by rfl

/-- Explicit Cholesky factor of `highDofDiagPrecond H 1 (ipmDiagMatrix s nu)` for `H` with positive
diagonal and `s, nu > 0`. -/
theorem isCholeskyFactor_highDofDiagPrecond_diagonal_one {n : Type*} [Fintype n] [LinearOrder n]
    {H : Matrix n n ℝ} {s nu : n → ℝ} (hH : ∀ i, 0 < H i i)
    (hs : ∀ i, 0 < s i) (hnu : ∀ i, 0 < nu i) :
    IsCholeskyFactor (highDofDiagPrecond H (1 : Matrix n n ℝ) (ipmDiagMatrix s nu))
      (Matrix.diagonal fun i ↦ Real.sqrt (s i / nu i + (H i i)⁻¹)) := by
  have hdiag_inv : (Matrix.diagonal (Matrix.diag H))⁻¹ = Matrix.diagonal fun i ↦ (H i i)⁻¹ := by
    apply Matrix.inv_eq_right_inv; rw [Matrix.diagonal_mul_diagonal]
    convert Matrix.diagonal_one with i; exact mul_inv_cancel₀ (hH i).ne'
  refine ⟨fun i j hij ↦ Matrix.diagonal_apply_ne _ (OrderDual.toDual_lt_toDual.mp hij).ne, ?_⟩
  rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal, highDofDiagPrecond_def,
    ipmDiagMatrix_eq_diagonal fun i ↦ (hnu i).ne', hdiag_inv, Matrix.one_mul, Matrix.transpose_one,
    Matrix.mul_one]
  ext i j; by_cases h : i = j
  · subst h; simp only [Matrix.diagonal_apply_eq, Matrix.add_apply]
    exact Real.mul_self_sqrt
      (add_nonneg (div_nonneg (hs i).le (hnu i).le) (inv_nonneg.mpr (hH i).le))
  · simp [h]

/-- Exact block-$LDL^\top$ factorization of `kktSubsystem H A` from Cholesky factors `L_H` of `H`
and `L_S` of `A * H⁻¹ * Aᵀ`. -/
theorem kktSubsystem_isBlockLDLTFactor_fromBlocks {n m₁ : Type*} [Fintype n] [Fintype m₁]
    [LinearOrder n] [LinearOrder m₁] {H L_H : Matrix n n ℝ} {A : Matrix m₁ n ℝ}
    {L_S : Matrix m₁ m₁ ℝ} (hLH : IsCholeskyFactor H L_H) (hUnit : IsUnit L_H)
    (hLS : IsCholeskyFactor (A * H⁻¹ * Aᵀ) L_S) :
    IsBlockLDLTFactor (Sum.elim (fun _ : n ↦ (0 : ℕ)) (fun _ : m₁ ↦ 1))
      (kktSubsystem H A) (Matrix.fromBlocks L_H 0 (-A * (L_Hᵀ)⁻¹) L_S)
      (Sum.elim (fun _ : n ↦ (-1 : ℝ)) (fun _ : m₁ ↦ (1 : ℝ))) := by
  have hdetT : IsUnit L_Hᵀ.det := Matrix.det_transpose L_H ▸ L_H.isUnit_iff_isUnit_det.mp hUnit
  have hLH_mul_inv := Matrix.mul_nonsing_inv L_H (L_H.isUnit_iff_isUnit_det.mp hUnit)
  have hLHT_inv_mul := Matrix.nonsing_inv_mul L_Hᵀ hdetT
  have hLHT_mul_inv := Matrix.mul_nonsing_inv L_Hᵀ hdetT
  have hT_inv : ((L_Hᵀ)⁻¹)ᵀ = L_H⁻¹ := (Matrix.inv_eq_left_inv (by
    simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_one] using
      congrArg Matrix.transpose hLHT_mul_inv)).symm
  have hH_inv : H⁻¹ = (L_Hᵀ)⁻¹ * L_H⁻¹ := Matrix.inv_eq_right_inv (by
    rw [← hLH.2, Matrix.mul_assoc L_H L_Hᵀ, ← Matrix.mul_assoc L_Hᵀ, hLHT_mul_inv,
      Matrix.one_mul, hLH_mul_inv])
  have hdiag : Matrix.diagonal (Sum.elim (fun _ : n ↦ (-1 : ℝ)) (fun _ : m₁ ↦ (1 : ℝ))) =
      Matrix.fromBlocks (-1 : Matrix n n ℝ) 0 0 (1 : Matrix m₁ m₁ ℝ) := by
    ext (i | i) (j | j) <;> first | (simp; done) | (by_cases h : i = j <;> simp [h])
  refine ⟨?_, ?_⟩
  · rintro (i | i) (j | j) hij <;>
      first | rfl | exact absurd (OrderDual.toDual_lt_toDual.mp hij) (by simp)
  · have hmid : Matrix.fromBlocks L_H 0 (-A * (L_Hᵀ)⁻¹) L_S *
        Matrix.fromBlocks (-1 : Matrix n n ℝ) 0 0 (1 : Matrix m₁ m₁ ℝ) =
        Matrix.fromBlocks (-L_H) 0 (A * (L_Hᵀ)⁻¹) L_S := by rw [Matrix.fromBlocks_multiply]; simp
    have h21T : (-A * (L_Hᵀ)⁻¹)ᵀ = -(L_H⁻¹ * Aᵀ) := by
      rw [Matrix.neg_mul, Matrix.transpose_neg, Matrix.transpose_mul, hT_inv]
    rw [hdiag, hmid, Matrix.fromBlocks_transpose, h21T, Matrix.fromBlocks_multiply,
      kktSubsystem_def, Matrix.saddlePointMatrix_def]
    congr 1
    · rw [Matrix.neg_mul, Matrix.transpose_zero, Matrix.mul_zero, add_zero, hLH.2]
    · rw [Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.zero_mul, add_zero, ← Matrix.mul_assoc,
        hLH_mul_inv, Matrix.one_mul]
    · rw [Matrix.transpose_zero, Matrix.mul_zero, add_zero, Matrix.mul_assoc, hLHT_inv_mul,
        Matrix.mul_one]
    · rw [Matrix.mul_neg, hLS.2, hH_inv]; simp only [Matrix.mul_assoc, neg_add_cancel]

end TriangularFactorizations

/-- **Single-factorization advantage** (`performance-analysis.tex:245-246`): for `1 ≤ N_I` and
`costFact L_F ≤ costFact L_Alt`, the single setup factorization of `L_F` in **PL-KF** costs at
most the `N_I` repeated factorizations in **D-KC**, **CP-KC**, or **RG-KC**. -/
theorem costFact_PLKF_le_mul_NI {ι₁ ι₂ α : Type*} [Fintype ι₁] [Fintype ι₂] [Zero α]
    {N_I : ℕ} {L_F : Matrix ι₁ ι₁ α} {L_Alt : Matrix ι₂ ι₂ α}
    (hNI : 1 ≤ N_I) (hFact : costFact L_F ≤ costFact L_Alt) :
    costFact L_F ≤ N_I * costFact L_Alt := by
  simpa only [one_mul] using Nat.mul_le_mul hNI hFact

/-- **Setup-only SpMM advantage** (`performance-analysis.tex:248`): for `1 ≤ N_I` and
`costSpmmTransRight C ≤ costSpmmTransLeft C`, the one-time setup SpMM cost of **PH-KF** is
bounded by the `N_I` per-iteration SpMM updates paid by all augmented-system variants. -/
theorem costSpmm_PHKF_le_mul_NI {m₂ n α : Type*} [Fintype m₂] [Fintype n] [Zero α]
    {N_I : ℕ} {C : Matrix m₂ n α}
    (hNI : 1 ≤ N_I) (hSpmm : costSpmmTransRight C ≤ costSpmmTransLeft C) :
    costSpmmTransRight C ≤ N_I * costSpmmTransLeft C := by
  simpa only [one_mul] using Nat.mul_le_mul hNI hSpmm

/-- At equal `n_kr`, **U-KC** never exceeds **CP-KC**. -/
theorem costUKC_le_costCPKC (N_I n_kr cFactPCP cTrsvLPCP cSpmvKC cSpmvC cSpmmCTDC : ℕ) :
    costUKC N_I n_kr cSpmvKC cSpmvC cSpmmCTDC ≤
      costCPKC N_I n_kr cFactPCP cTrsvLPCP cSpmvKC cSpmvC cSpmmCTDC := by
  rw [costUKC_def, costCPKC_def]; exact Nat.mul_le_mul_left N_I (by omega)

/-- At equal `n_kr`, **CP-KC** costs at most **RG-KC** when `cFactPCP ≤ cFactPRG` and
`cTrsvLPCP ≤ cTrsvLPRG` (`performance-analysis.tex:137-145`). -/
theorem costCPKC_le_costRGKC_of_le
    {N_I n_kr cFactPCP cFactPRG cTrsvLPCP cTrsvLPRG cSpmvKC cSpmmATDWA cNormG cSpmvC cSpmmCTDC : ℕ}
    (hFact : cFactPCP ≤ cFactPRG) (hTrsv : cTrsvLPCP ≤ cTrsvLPRG) :
    costCPKC N_I n_kr cFactPCP cTrsvLPCP cSpmvKC cSpmvC cSpmmCTDC ≤
      costRGKC N_I n_kr cFactPRG cTrsvLPRG cSpmvKC cSpmmATDWA cNormG cSpmvC cSpmmCTDC := by
  rw [costCPKC_def, costRGKC_def]
  have htr := Nat.mul_le_mul_left n_kr (Nat.mul_le_mul_left 4 hTrsv)
  exact Nat.mul_le_mul_left N_I (by omega)

/-- Exact overhead of **PH-KF** over **PL-KF** at equal Krylov iteration counts `n_kr`. -/
theorem costPHKF_eq_costPLKF_add (N_I n_kr cFactF cSpmmCDHCT cFactPH cTrsvLF cTrsvLPH cSpmvC : ℕ) :
    costPHKF N_I n_kr cFactF cSpmmCDHCT cFactPH cTrsvLF cTrsvLPH cSpmvC = costPLKF N_I n_kr cFactF
      cTrsvLF cSpmvC + cSpmmCDHCT + N_I * (cFactPH + 2 * n_kr * cTrsvLPH) := by
  rw [costPHKF_def, costPLKF_def]; ring

/-- At equal `n_kr`, **PL-KF** has total cost at most **PH-KF**. -/
theorem costPLKF_le_costPHKF (N_I n_kr cFactF cSpmmCDHCT cFactPH cTrsvLF cTrsvLPH cSpmvC : ℕ) :
    costPLKF N_I n_kr cFactF cTrsvLF cSpmvC ≤
      costPHKF N_I n_kr cFactF cSpmmCDHCT cFactPH cTrsvLF cTrsvLPH cSpmvC := by
  rw [costPHKF_eq_costPLKF_add]; omega

/-- Exact crossover criterion between **PH-KF** and **PL-KF** when `n_kr_H ≤ n_kr_L`. -/
theorem costPHKF_lt_costPLKF_iff
    {N_I n_kr_L n_kr_H cFactF cSpmmCDHCT cFactPH cTrsvLF cTrsvLPH cSpmvC : ℕ}
    (hkr : n_kr_H ≤ n_kr_L) :
    costPHKF N_I n_kr_H cFactF cSpmmCDHCT cFactPH cTrsvLF cTrsvLPH cSpmvC <
        costPLKF N_I n_kr_L cFactF cTrsvLF cSpmvC ↔
      cSpmmCDHCT + N_I * (cFactPH + 2 * n_kr_H * cTrsvLPH) <
        2 * N_I * (n_kr_L - n_kr_H) * (cTrsvLF + cSpmvC) := by
  rw [costPHKF_eq_table, costPLKF_eq_table]
  have hsub : n_kr_L = n_kr_H + (n_kr_L - n_kr_H) := (Nat.add_sub_cancel' hkr).symm
  have hL : cFactF + 2 * N_I * (2 + n_kr_L) * cTrsvLF + 2 * N_I * (1 + n_kr_L) * cSpmvC =
      (cFactF + 2 * N_I * (2 + n_kr_H) * cTrsvLF + 2 * N_I * (1 + n_kr_H) * cSpmvC) +
        2 * N_I * (n_kr_L - n_kr_H) * (cTrsvLF + cSpmvC) := by (conv_lhs => rw [hsub]); ring
  have hH : (cFactF + N_I * cFactPH) + 2 * N_I * ((2 + n_kr_H) * cTrsvLF + n_kr_H * cTrsvLPH) +
      2 * N_I * (1 + n_kr_H) * cSpmvC + cSpmmCDHCT =
      (cFactF + 2 * N_I * (2 + n_kr_H) * cTrsvLF + 2 * N_I * (1 + n_kr_H) * cSpmvC) +
        (cSpmmCDHCT + N_I * (cFactPH + 2 * n_kr_H * cTrsvLPH)) := by ring
  rw [hL, hH]; exact Nat.add_lt_add_iff_left

/-- Sufficient condition for **PL-KF** to outperform **D-KC** via factorization-reuse savings. -/
theorem costPLKF_lt_costDKC_of_fact_savings
    {N_I n_kr cFactF cFactKC cTrsvLF cTrsvLKC cSpmvC cSpmmCTDC : ℕ}
    (hNI : 1 ≤ N_I) (hFact : cFactF ≤ cFactKC)
    (hSave : N_I * (2 * (2 + n_kr) * cTrsvLF + 2 * n_kr * cSpmvC) <
      (N_I - 1) * cFactKC + N_I * (2 * cTrsvLKC + cSpmmCTDC)) :
    costPLKF N_I n_kr cFactF cTrsvLF cSpmvC < costDKC N_I cFactKC cTrsvLKC cSpmvC cSpmmCTDC := by
  rw [costPLKF_eq_table, costDKC_eq_table]
  have hN : N_I * cFactKC = (N_I - 1) * cFactKC + cFactKC := by
    (conv_lhs => rw [← Nat.sub_add_cancel hNI]); ring
  have hDKC : N_I * cFactKC + 2 * N_I * cTrsvLKC + 2 * N_I * cSpmvC + N_I * cSpmmCTDC =
      cFactKC + 2 * N_I * cSpmvC + ((N_I - 1) * cFactKC + N_I * (2 * cTrsvLKC + cSpmmCTDC)) := by
    rw [hN]; ring
  have hPL : cFactF + 2 * N_I * (2 + n_kr) * cTrsvLF + 2 * N_I * (1 + n_kr) * cSpmvC =
      cFactF + 2 * N_I * cSpmvC + N_I * (2 * (2 + n_kr) * cTrsvLF + 2 * n_kr * cSpmvC) := by ring
  rw [hDKC, hPL]; omega

/-- Asymptotic-in-`N_I` crossover criterion for **PL-KF** vs. **D-KC**. -/
theorem costPLKF_lt_costDKC_of_large_NI
    {N_I n_kr cFactF cFactKC cTrsvLF cTrsvLKC cSpmvC cSpmmCTDC : ℕ}
    (hStep : 2 * (2 + n_kr) * cTrsvLF + 2 * n_kr * cSpmvC < cFactKC + 2 * cTrsvLKC + cSpmmCTDC)
    (hNI : cFactF < N_I * ((cFactKC + 2 * cTrsvLKC + cSpmmCTDC) -
      (2 * (2 + n_kr) * cTrsvLF + 2 * n_kr * cSpmvC))) :
    costPLKF N_I n_kr cFactF cTrsvLF cSpmvC < costDKC N_I cFactKC cTrsvLKC cSpmvC cSpmmCTDC := by
  rw [costPLKF_eq_table, costDKC_eq_table]
  set extra := 2 * (2 + n_kr) * cTrsvLF + 2 * n_kr * cSpmvC
  set base := cFactKC + 2 * cTrsvLKC + cSpmmCTDC
  have hdecomp : base = extra + (base - extra) := (Nat.add_sub_cancel' hStep.le).symm
  have hPL : cFactF + 2 * N_I * (2 + n_kr) * cTrsvLF + 2 * N_I * (1 + n_kr) * cSpmvC =
      cFactF + 2 * N_I * cSpmvC + N_I * extra := by dsimp [extra]; ring
  have hDK : N_I * cFactKC + 2 * N_I * cTrsvLKC + 2 * N_I * cSpmvC + N_I * cSpmmCTDC =
      N_I * extra + N_I * (base - extra) + 2 * N_I * cSpmvC := by
    calc N_I * cFactKC + 2 * N_I * cTrsvLKC + 2 * N_I * cSpmvC + N_I * cSpmmCTDC =
          N_I * base + 2 * N_I * cSpmvC := by dsimp [base]; ring
      _ = N_I * extra + N_I * (base - extra) + 2 * N_I * cSpmvC := by rw [← Nat.mul_add, ← hdecomp]
  rw [hPL, hDK]; omega

end IPMVariantCosts

/-! ### 3. Section 6.3 Speedup and Geometric-Mean Benchmark Metrics -/

section SpeedupMetrics

/-- Speedup `min cDKC cUKC / cMethod` relative to the faster of **D-KC** and **U-KC**
(``). -/
noncomputable def speedupVsDirectUnprecond (cDKC cUKC cMethod : ℝ) : ℝ :=
  Optimization.relativeSpeedup (min cDKC cUKC) cMethod
theorem speedupVsDirectUnprecond_def (cDKC cUKC cMethod : ℝ) :
    speedupVsDirectUnprecond cDKC cUKC cMethod = min cDKC cUKC / cMethod := by rfl

/-- Speedup `min cUKC (min cCPKC cRGKC) / min cPLKF cPHKF` (`results-cutest.tex:78`). -/
noncomputable def speedupSingleFactVsAlt (cUKC cCPKC cRGKC cPLKF cPHKF : ℝ) : ℝ :=
  Optimization.relativeSpeedup (min cUKC (min cCPKC cRGKC)) (min cPLKF cPHKF)
theorem speedupSingleFactVsAlt_def (cUKC cCPKC cRGKC cPLKF cPHKF : ℝ) :
    speedupSingleFactVsAlt cUKC cCPKC cRGKC cPLKF cPHKF =
      min cUKC (min cCPKC cRGKC) / min cPLKF cPHKF := by rfl

/-- Positivity of `speedupVsDirectUnprecond` for strictly positive costs. -/
theorem speedupVsDirectUnprecond_pos {cDKC cUKC cMethod : ℝ}
    (hD : 0 < cDKC) (hU : 0 < cUKC) (hM : 0 < cMethod) :
    0 < speedupVsDirectUnprecond cDKC cUKC cMethod :=
  Optimization.relativeSpeedup_pos (lt_min hD hU) hM

/-- Strict speedup characterization (`1 < speedupVsDirectUnprecond`) for `0 < cMethod`. -/
theorem speedupVsDirectUnprecond_gt_one_iff {cDKC cUKC cMethod : ℝ} (hM : 0 < cMethod) :
    1 < speedupVsDirectUnprecond cDKC cUKC cMethod ↔ cMethod < cDKC ∧ cMethod < cUKC := by
  rw [speedupVsDirectUnprecond, Optimization.one_lt_relativeSpeedup_iff hM, lt_min_iff]

/-- Non-strict speedup characterization (`1 ≤ speedupVsDirectUnprecond`) for `0 < cMethod`. -/
theorem speedupVsDirectUnprecond_ge_one_iff {cDKC cUKC cMethod : ℝ} (hM : 0 < cMethod) :
    1 ≤ speedupVsDirectUnprecond cDKC cUKC cMethod ↔ cMethod ≤ cDKC ∧ cMethod ≤ cUKC := by
  rw [speedupVsDirectUnprecond, Optimization.one_le_relativeSpeedup_iff hM, le_min_iff]

/-- Positivity of `speedupSingleFactVsAlt` when all five variant costs are strictly positive. -/
theorem speedupSingleFactVsAlt_pos {cUKC cCPKC cRGKC cPLKF cPHKF : ℝ}
    (hU : 0 < cUKC) (hCP : 0 < cCPKC) (hRG : 0 < cRGKC) (hPL : 0 < cPLKF) (hPH : 0 < cPHKF) :
    0 < speedupSingleFactVsAlt cUKC cCPKC cRGKC cPLKF cPHKF :=
  Optimization.relativeSpeedup_pos (lt_min hU (lt_min hCP hRG)) (lt_min hPL hPH)

/-- For positive `cPLKF` and `cPHKF`, `1 < speedupSingleFactVsAlt` iff `min cPLKF cPHKF` beats all
three augmented-system baselines. -/
theorem speedupSingleFactVsAlt_gt_one_iff {cUKC cCPKC cRGKC cPLKF cPHKF : ℝ}
    (hPL : 0 < cPLKF) (hPH : 0 < cPHKF) :
    1 < speedupSingleFactVsAlt cUKC cCPKC cRGKC cPLKF cPHKF ↔
      min cPLKF cPHKF < cUKC ∧ min cPLKF cPHKF < cCPKC ∧ min cPLKF cPHKF < cRGKC := by
  rw [speedupSingleFactVsAlt, Optimization.one_lt_relativeSpeedup_iff (lt_min hPL hPH),
    lt_min_iff, lt_min_iff]

/-- Maximum speedup of two candidates equals the speedup of their minimum cost
(`results-cutest.tex:45`). -/
theorem max_speedupVsDirectUnprecond_eq_div_min {cD cU c₁ c₂ : ℝ}
    (hD : 0 < cD) (hU : 0 < cU) (h₁ : 0 < c₁) (h₂ : 0 < c₂) :
    max (speedupVsDirectUnprecond cD cU c₁) (speedupVsDirectUnprecond cD cU c₂) =
      min cD cU / min c₁ c₂ := by
  have hnum : 0 < min cD cU := lt_min hD hU
  rw [speedupVsDirectUnprecond_def, speedupVsDirectUnprecond_def]
  rcases le_total c₁ c₂ with hle | hle
  · rw [min_eq_left hle, max_eq_left (div_le_div_of_nonneg_left hnum.le h₁ hle)]
  · rw [min_eq_right hle, max_eq_right (div_le_div_of_nonneg_left hnum.le h₂ hle)]

/-- `speedupSingleFactVsAlt` equals the ratio of maximum speedups relative to any common positive
baseline `(cD, cU)`. -/
theorem speedupSingleFactVsAlt_eq_ratio_of_best {cD cU cUKC cCPKC cRGKC cPLKF cPHKF : ℝ}
    (hD : 0 < cD) (hU : 0 < cU) (hUKC : 0 < cUKC) (hCP : 0 < cCPKC) (hRG : 0 < cRGKC)
    (hPL : 0 < cPLKF) (hPH : 0 < cPHKF) :
    speedupSingleFactVsAlt cUKC cCPKC cRGKC cPLKF cPHKF =
      max (speedupVsDirectUnprecond cD cU cPLKF) (speedupVsDirectUnprecond cD cU cPHKF) /
        max (speedupVsDirectUnprecond cD cU cUKC)
          (max (speedupVsDirectUnprecond cD cU cCPKC) (speedupVsDirectUnprecond cD cU cRGKC)) := by
  have hnum_pos : 0 < min cD cU := lt_min hD hU
  have hCPRG_pos : 0 < min cCPKC cRGKC := lt_min hCP hRG
  have hAlt_pos : 0 < min cUKC (min cCPKC cRGKC) := lt_min hUKC hCPRG_pos
  have hSF_pos : 0 < min cPLKF cPHKF := lt_min hPL hPH
  rw [max_speedupVsDirectUnprecond_eq_div_min hD hU hPL hPH,
    max_speedupVsDirectUnprecond_eq_div_min hD hU hCP hRG,
    ← speedupVsDirectUnprecond_def cD cU (min cCPKC cRGKC),
    max_speedupVsDirectUnprecond_eq_div_min hD hU hUKC hCPRG_pos, speedupSingleFactVsAlt_def]
  field_simp [ne_of_gt hnum_pos, ne_of_gt hAlt_pos, ne_of_gt hSF_pos]

/-- Base-2 logarithmic speedup identity (`results-cutest.tex:81`). -/
theorem logb_two_speedupSingleFactVsAlt {cUKC cCPKC cRGKC cPLKF cPHKF : ℝ}
    (hU : 0 < cUKC) (hCP : 0 < cCPKC) (hRG : 0 < cRGKC) (hPL : 0 < cPLKF) (hPH : 0 < cPHKF) :
    Real.logb 2 (speedupSingleFactVsAlt cUKC cCPKC cRGKC cPLKF cPHKF) =
      Real.logb 2 (min cUKC (min cCPKC cRGKC)) - Real.logb 2 (min cPLKF cPHKF) := by
  rw [speedupSingleFactVsAlt_def, Real.logb, Real.logb, Real.logb,
    Real.log_div (lt_min hU (lt_min hCP hRG)).ne' (lt_min hPL hPH).ne', sub_div]

/-- Geometric-mean speedup across benchmark problems is strictly positive (`results-cutest.tex:82`).
-/
theorem geomMeanOver_speedupSingleFactVsAlt_pos {ι : Type*} [Fintype ι]
    {cUKC cCPKC cRGKC cPLKF cPHKF : ι → ℝ} (hU : ∀ q, 0 < cUKC q) (hCP : ∀ q, 0 < cCPKC q)
    (hRG : ∀ q, 0 < cRGKC q) (hPL : ∀ q, 0 < cPLKF q) (hPH : ∀ q, 0 < cPHKF q) :
    0 < geomMeanOver (fun q ↦
      speedupSingleFactVsAlt (cUKC q) (cCPKC q) (cRGKC q) (cPLKF q) (cPHKF q)) :=
  geomMeanOver_pos fun q ↦ speedupSingleFactVsAlt_pos (hU q) (hCP q) (hRG q) (hPL q) (hPH q)

/-- On a nonempty finite benchmark set, geometric-mean speedup exceeds `1` iff the product of
per-problem speedups exceeds `1` (`results-cutest.tex:82`). -/
theorem one_lt_geomMeanOver_speedupSingleFactVsAlt_iff {ι : Type*} [Fintype ι] [Nonempty ι]
    {cUKC cCPKC cRGKC cPLKF cPHKF : ι → ℝ} (hU : ∀ q, 0 < cUKC q) (hCP : ∀ q, 0 < cCPKC q)
    (hRG : ∀ q, 0 < cRGKC q) (hPL : ∀ q, 0 < cPLKF q) (hPH : ∀ q, 0 < cPHKF q) :
    1 < geomMeanOver (fun q ↦
        speedupSingleFactVsAlt (cUKC q) (cCPKC q) (cRGKC q) (cPLKF q) (cPHKF q)) ↔
      1 < ∏ q : ι, speedupSingleFactVsAlt (cUKC q) (cCPKC q) (cRGKC q) (cPLKF q) (cPHKF q) := by
  have hprod := Finset.prod_pos fun q (_ : q ∈ Finset.univ) ↦
    speedupSingleFactVsAlt_pos (hU q) (hCP q) (hRG q) (hPL q) (hPH q)
  have hexp : 0 < (Fintype.card ι : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  rw [geomMeanOver_def, Real.one_lt_rpow_iff_of_pos hprod]
  exact ⟨fun h ↦ h.elim And.left fun ⟨_, hn⟩ ↦ absurd hn (not_lt_of_gt hexp),
    fun h1 ↦ Or.inl ⟨h1, hexp⟩⟩

end SpeedupMetrics

/-! ### 4. Concrete `[Nontrivial]` Cost, Speedup, and Matrix Factorization Witnesses -/

section ConcreteWitnesses

private lemma fin2_lower_nnz_costs {M : Matrix (Fin 2) (Fin 2) ℝ}
    (h00 : M 0 0 ≠ 0) (h10 : M 1 0 ≠ 0) (h01 : M 0 1 = 0) (h11 : M 1 1 ≠ 0) :
    M.nnz = 3 ∧ costFact M = 5 ∧ costSpmmTransRight M = 5 := by
  have hc0 : M.colNnz 0 = 2 := by
    have hs : M.colSupport 0 = Set.univ := by ext i; fin_cases i <;> simp [h00, h10]
    rw [Matrix.colNnz_def, hs, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
  have hc1 : M.colNnz 1 = 1 := by
    have hs : M.colSupport 1 = {1} := by ext i; fin_cases i <;> simp [h01, h11]
    rw [Matrix.colNnz_def, hs, Set.ncard_singleton]
  refine ⟨by rw [← Matrix.sum_colNnz_eq_nnz M, Fin.sum_univ_two, hc0, hc1],
    by rw [costFact_def, Fin.sum_univ_two, hc0, hc1]; norm_num,
    by rw [costSpmmTransRight_def, Fin.sum_univ_two, hc0, hc1]; norm_num⟩

/-- Concrete witness demonstrating **PL-KF** `<` **D-KC** (`12200 < 28800`). -/
theorem exists_costPLKF_lt_costDKC_witness :
    ∃ N_I n_kr cFactF cFactKC cTrsvLF cTrsvLKC cSpmvC cSpmmCTDC : ℕ,
      1 ≤ N_I ∧ costPLKF N_I n_kr cFactF cTrsvLF cSpmvC <
        costDKC N_I cFactKC cTrsvLKC cSpmvC cSpmmCTDC :=
  ⟨20, 3, 1000, 1200, 40, 50, 20, 100, by omega,
    costPLKF_lt_costDKC_of_fact_savings (by omega) (by omega) (by omega)⟩

/-- High-d.o.f. regime witness (`n_kr_H = 2 < 30 = n_kr_L`) where **PH-KF** `<` **PL-KF**. -/
theorem exists_costPHKF_lt_costPLKF_witness :
    ∃ N_I n_kr_L n_kr_H cFactF cSpmmCDHCT cFactPH cTrsvLF cTrsvLPH cSpmvC : ℕ,
      1 ≤ N_I ∧ n_kr_H < n_kr_L ∧
      costPHKF N_I n_kr_H cFactF cSpmmCDHCT cFactPH cTrsvLF cTrsvLPH cSpmvC <
        costPLKF N_I n_kr_L cFactF cTrsvLF cSpmvC := by
  refine ⟨20, 30, 2, 500, 64, 64, 128, 128, 128, by omega, by omega, ?_⟩
  rw [costPHKF_lt_costPLKF_iff (by omega)]; omega

/-- Concrete speedup witness where both `speedupVsDirectUnprecond` and `speedupSingleFactVsAlt`
exceed `1`. -/
theorem exists_speedupSingleFactVsAlt_gt_one_witness :
    ∃ cDKC cUKC cCPKC cRGKC cPLKF cPHKF : ℝ,
      0 < cDKC ∧ 0 < cUKC ∧ 0 < cCPKC ∧ 0 < cRGKC ∧ 0 < cPLKF ∧ 0 < cPHKF ∧
      1 < speedupVsDirectUnprecond cDKC cUKC cPHKF ∧
      1 < speedupSingleFactVsAlt cUKC cCPKC cRGKC cPLKF cPHKF := by
  refine ⟨28800, 40000, 30000, 35000, 15000, 12000,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · rw [speedupVsDirectUnprecond_gt_one_iff (by norm_num)]; norm_num
  · rw [speedupSingleFactVsAlt_gt_one_iff (by norm_num) (by norm_num)]; norm_num

/-- Genuine `Fin 2` / `Fin 1` / `Fin 2` IPM matrix cost witness with explicit block-$LDL^\top$
factor `L_F` of `kktSubsystem H A` and Cholesky factor `L_PH` of
`highDofDiagPrecond H C (ipmDiagMatrix s nu)`. -/
theorem exists_ipm_matrix_cost_witness_fin2 :
    ∃ (H : Matrix (Fin 2) (Fin 2) ℝ) (A : Matrix (Fin 1) (Fin 2) ℝ)
      (C : Matrix (Fin 2) (Fin 2) ℝ) (s nu : Fin 2 → ℝ)
      (L_F : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℝ) (d_F : Fin 2 ⊕ Fin 1 → ℝ)
      (L_PH : Matrix (Fin 2) (Fin 2) ℝ),
      H.PosDef ∧ A.HasFullRowRank ∧ (∀ i, 0 < s i) ∧ (∀ i, 0 < nu i) ∧
      IsBlockLDLTFactor (Sum.elim (fun _ : Fin 2 ↦ (0 : ℕ)) (fun _ : Fin 1 ↦ 1))
        (kktSubsystem H A) L_F d_F ∧
      IsCholeskyFactor (highDofDiagPrecond H C (ipmDiagMatrix s nu)) L_PH ∧
      costPLKFMatrix 10 2 L_F C = 1006 ∧ costPHKFMatrix 10 2 L_F L_PH C = 1301 := by
  let H : Matrix (Fin 2) (Fin 2) ℝ := 1
  let A : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 0 then 1 else 0
  let C : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 1 else 0) else (if j = 0 then 2 else 1)
  let s : Fin 2 → ℝ := ![3, 5]; let nu : Fin 2 → ℝ := ![1, 1]
  let L_F : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℝ := Matrix.fromBlocks 1 0 (-A) 1
  let d_F : Fin 2 ⊕ Fin 1 → ℝ := Sum.elim (fun _ : Fin 2 ↦ (-1 : ℝ)) (fun _ : Fin 1 ↦ (1 : ℝ))
  let L_PH : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 2 else 0) else (if j = 0 then 1 else 3)
  have hA : A.HasFullRowRank := Matrix.hasFullRowRank_iff_surjective_mulVec.mpr fun y ↦
    ⟨fun j ↦ if j = 0 then y 0 else 0, by ext i; fin_cases i; simp [A, mulVec, dotProduct]⟩
  have hs : ∀ i, 0 < s i := fun i ↦ by fin_cases i <;> norm_num [s]
  have hnu : ∀ i, 0 < nu i := fun i ↦ by fin_cases i <;> norm_num [nu]
  have hLF : IsBlockLDLTFactor (Sum.elim (fun _ : Fin 2 ↦ (0 : ℕ)) (fun _ : Fin 1 ↦ 1))
      (kktSubsystem H A) L_F d_F := by
    have hLH : IsCholeskyFactor H (1 : Matrix (Fin 2) (Fin 2) ℝ) :=
      ⟨Matrix.blockTriangular_one, by simp [H]⟩
    have hLS : IsCholeskyFactor (A * H⁻¹ * Aᵀ) (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      refine ⟨Matrix.blockTriangular_one, ?_⟩
      rw [show H = 1 from rfl, inv_one, Matrix.mul_one]
      ext i j; fin_cases i; fin_cases j; simp [A, Matrix.mul_apply]
    have hL_eq : Matrix.fromBlocks (1 : Matrix (Fin 2) (Fin 2) ℝ) 0
        (-A * ((1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ)⁻¹) (1 : Matrix (Fin 1) (Fin 1) ℝ) = L_F := by
      simp [L_F]
    simpa only [hL_eq] using kktSubsystem_isBlockLDLTFactor_fromBlocks hLH isUnit_one hLS
  have hLPH : IsCholeskyFactor (highDofDiagPrecond H C (ipmDiagMatrix s nu)) L_PH := by
    refine ⟨fun i j hij ↦ ?_, ?_⟩
    · have hij' : i < j := OrderDual.toDual_lt_toDual.mp hij
      fin_cases i <;> fin_cases j <;> simp [L_PH] at hij' ⊢
    · have hD : ipmDiagMatrix s nu = Matrix.diagonal ![3, 5] := by
        rw [ipmDiagMatrix_eq_diagonal fun i ↦ (hnu i).ne']
        congr 1; ext i; fin_cases i <;> norm_num [s, nu]
      have hd : Matrix.diagonal (Matrix.diag H) = 1 := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [H]
      rw [highDofDiagPrecond_def, hD, hd, inv_one, Matrix.mul_one]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [L_PH, C, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hLF_c0 : L_F.colNnz (Sum.inl 0) = 2 := by
    rw [Matrix.colNnz_def, show L_F.colSupport (Sum.inl 0) = {Sum.inl 0, Sum.inr 0} by
      ext (i | i) <;> fin_cases i <;> simp [L_F, A], Set.ncard_pair (by decide)]
  have hLF_c1 : L_F.colNnz (Sum.inl 1) = 1 := by
    rw [Matrix.colNnz_def, show L_F.colSupport (Sum.inl 1) = {Sum.inl 1} by
      ext (i | i) <;> fin_cases i <;> simp [L_F, A], Set.ncard_singleton]
  have hLF_c2 : L_F.colNnz (Sum.inr 0) = 1 := by
    rw [Matrix.colNnz_def, show L_F.colSupport (Sum.inr 0) = {Sum.inr 0} by
      ext (i | i) <;> fin_cases i <;> simp [L_F], Set.ncard_singleton]
  have hLF_nnz : L_F.nnz = 4 := by
    rw [← Matrix.sum_colNnz_eq_nnz L_F, Fintype.sum_sum_type, Fin.sum_univ_two, Fin.sum_univ_one,
      hLF_c0, hLF_c1, hLF_c2]
  have hLF_fact : costFact L_F = 6 := by
    rw [costFact_def, Fintype.sum_sum_type, Fin.sum_univ_two, Fin.sum_univ_one,
      hLF_c0, hLF_c1, hLF_c2]; norm_num
  obtain ⟨hC_nnz, _, hC_spmm⟩ := fin2_lower_nnz_costs (M := C)
    (by simp [C]) (by simp [C]) (by simp [C]) (by simp [C])
  obtain ⟨hLPH_nnz, hLPH_fact, _⟩ := fin2_lower_nnz_costs (M := L_PH)
    (by simp [L_PH]) (by simp [L_PH]) (by simp [L_PH]) (by simp [L_PH])
  refine ⟨H, A, C, s, nu, L_F, d_F, L_PH, Matrix.PosDef.one, hA, hs, hnu, hLF, hLPH, ?_, ?_⟩
  · rw [costPLKFMatrix_def, costPLKF_def, hLF_fact, costTrsv_def, hLF_nnz, costSpmv_def, hC_nnz]
  · rw [costPHKFMatrix_def, costPHKF_def, hLF_fact, hC_spmm, hLPH_fact, costTrsv_def, hLF_nnz,
      costTrsv_def, hLPH_nnz, costSpmv_def, hC_nnz]
end ConcreteWitnesses
end Papers.arxiv_2104_12916
