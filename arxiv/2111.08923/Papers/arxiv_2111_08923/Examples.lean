module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chun-Yueh Chiang, Hung-Yuan Fan, "An
   efficient iteration for the extremal solutions of discrete-time algebraic Riccati equations",
   arXiv:2111.08923, https://arxiv.org/abs/2111.08923. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_08923.PositiveExtremal
public import Papers.arxiv_2111_08923.SemigroupFPI

import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.LinearAlgebra.Eigenspace.Matrix

/-!
# Normalized DARE Residual and Numerical Examples 5.1–5.3

Section 5 introduction and Examples 5.1–5.3 of Chiang and Fan (`arXiv:2111.08923v1`) under
standard Lean axioms:

1. **Normalized DARE residual (`L1349`)**: `dareNormalizedResidual`, its definitional expansion
   `dareNormalizedResidual_def`, nonnegativity `dareNormalizedResidual_nonneg`, and vanishing on
   `dareSolSet` (`dareNormalizedResidual_eq_zero_of_mem_dareSolSet`).
2. **Example 5.1**: a `2 × 2` stabilizable, non-detectable DARE whose positive
   semidefinite solutions are completely classified as `{ex1XpM, ex1Xpm}`, with `ex1XpM` maximal
   and stabilizing (`ρ = 1/2`) and `ex1Xpm` minimal positive semidefinite with `ρ = 3`.
3. **Example 5.2**: a `5 × 5` stabilizable DARE with `R = I`, explicit stabilizing
   feedback `ex2F`, and minimal positive semidefinite solution `ex2Xpm` realized as the Loewner
   limit of `dareFPI` from `0`.
4. **Example 5.3**: a parametric `8 × 8` stabilizable DARE with `H = 0`, unique
   positive semidefinite (almost stabilizing) solution `0`, spectral radius `1` (`ε`-independent
   Schur-stabilizing feedback `ex3F`), vanishing `AFPI(r)` iterates `(afpiAlgTriple ...).H = 0`,
   and explicit `2 × 2` Jordan chain at `1` for `ε = 1`.

## Main declarations

- `Papers.arxiv_2111_08923.dareNormalizedResidual`,
  `Papers.arxiv_2111_08923.dareNormalizedResidual_def`,
  `Papers.arxiv_2111_08923.dareNormalizedResidual_nonneg`,
  `Papers.arxiv_2111_08923.dareNormalizedResidual_eq_zero_of_mem_dareSolSet`.
- `Papers.arxiv_2111_08923.ex1A`, `Papers.arxiv_2111_08923.ex1B`,
  `Papers.arxiv_2111_08923.ex1C`, `Papers.arxiv_2111_08923.ex1H`,
  `Papers.arxiv_2111_08923.ex1XpM`, `Papers.arxiv_2111_08923.ex1Xpm`,
  `Papers.arxiv_2111_08923.ex1F`, `Papers.arxiv_2111_08923.ex1`.
- `Papers.arxiv_2111_08923.ex2A`, `Papers.arxiv_2111_08923.ex2B`,
  `Papers.arxiv_2111_08923.ex2H`, `Papers.arxiv_2111_08923.ex2Xpm`,
  `Papers.arxiv_2111_08923.ex2F`, `Papers.arxiv_2111_08923.ex2`.
- `Papers.arxiv_2111_08923.ex3A`, `Papers.arxiv_2111_08923.ex3B`,
  `Papers.arxiv_2111_08923.ex3F`, `Papers.arxiv_2111_08923.ex3`.

## Source correspondence

Anchored to `MaxSolDARE_1022_arxiv.tex`:
- `L1347–1352`: Normalized residual `NRes(Z)`.
- `\label{ex1}` (`L1361–1415`): Example 5.1.
- `\label{ex2}` (`L1417–1488`): Example 5.2.
- `\label{ex3}` (`L1490–1576`): Example 5.3.

## Formalization notes

None in this module; see `Papers/arxiv_2111_08923/README.md`.
-/

public section

open Filter Set
open scoped Topology Matrix MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace Papers.arxiv_2111_08923

/-! ### 1. Normalized DARE Residual (`L1349`) -/

section NormalizedResidual

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- Normalized DARE residual
`NRes(Z) := ‖Z - R(Z)‖ / (‖Z‖ + ‖Aᴴ * Z * (1 + G * Z)⁻¹ * A‖ + ‖H‖)` (`L1349`). -/
noncomputable def dareNormalizedResidual (A : Matrix n n ℂ) (B : Matrix n m ℂ)
    (R : Matrix m m ℂ) (H Z : Matrix n n ℂ) : ℝ :=
  ‖Z - dareOp A B R H Z‖ / (‖Z‖ + ‖Aᴴ * Z * (1 + dareG B R * Z)⁻¹ * A‖ + ‖H‖)

/-- Definitional unfolding of `dareNormalizedResidual`. -/
theorem dareNormalizedResidual_def (A : Matrix n n ℂ) (B : Matrix n m ℂ)
    (R : Matrix m m ℂ) (H Z : Matrix n n ℂ) :
    dareNormalizedResidual A B R H Z =
      ‖Z - dareOp A B R H Z‖ / (‖Z‖ + ‖Aᴴ * Z * (1 + dareG B R * Z)⁻¹ * A‖ + ‖H‖) := by
  rfl

/-- The normalized residual `dareNormalizedResidual A B R H Z` is always nonnegative. -/
theorem dareNormalizedResidual_nonneg (A : Matrix n n ℂ) (B : Matrix n m ℂ)
    (R : Matrix m m ℂ) (H Z : Matrix n n ℂ) :
    0 ≤ dareNormalizedResidual A B R H Z := by
  rw [dareNormalizedResidual_def]
  exact div_nonneg (norm_nonneg _) (by positivity)

/-- Every DARE solution `Z ∈ dareSolSet A B R H` has zero normalized residual. -/
theorem dareNormalizedResidual_eq_zero_of_mem_dareSolSet {A : Matrix n n ℂ} {B : Matrix n m ℂ}
    {R : Matrix m m ℂ} {H Z : Matrix n n ℂ} (hZ : Z ∈ dareSolSet A B R H) :
    dareNormalizedResidual A B R H Z = 0 := by
  rw [dareNormalizedResidual_def, ← (mem_dareSolSet_iff.mp hZ).2, sub_self, norm_zero, zero_div]

/-- Every compact DARE solution `Z ∈ dareCompactSolSet A (dareG B R) H` has zero normalized
residual. -/
theorem dareNormalizedResidual_eq_zero_of_mem_dareCompactSolSet {A : Matrix n n ℂ}
    {B : Matrix n m ℂ} {R : Matrix m m ℂ} {H Z : Matrix n n ℂ}
    (hZ : Z ∈ dareCompactSolSet A (dareG B R) H) :
    dareNormalizedResidual A B R H Z = 0 := by
  rw [dareNormalizedResidual_def, dareOp_def, ← (mem_dareCompactSolSet_iff.mp hZ).2.2,
    sub_self, norm_zero, zero_div]

end NormalizedResidual

/-! ### 2. Private Spectral and Block-Triangular Helpers -/

section PrivateHelpers

private lemma mem_spectrum_iff_det_sub_eq_zero {k : Type*} [Fintype k] [DecidableEq k]
    (M : Matrix k k ℂ) (lam : ℂ) :
    lam ∈ spectrum ℂ M ↔ (lam • (1 : Matrix k k ℂ) - M).det = 0 := by
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, Algebra.algebraMap_eq_smul_one,
    isUnit_iff_ne_zero, not_not]

private lemma spectrum_diagonal_fin_two (a b : ℂ) :
    spectrum ℂ (Matrix.diagonal ![a, b]) = {a, b} := by
  ext lam
  rw [mem_spectrum_iff_det_sub_eq_zero]
  have hmat : lam • (1 : Matrix (Fin 2) (Fin 2) ℂ) - Matrix.diagonal ![a, b] =
      Matrix.diagonal ![lam - a, lam - b] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  rw [hmat, Matrix.det_diagonal, Fin.prod_univ_two]
  simp [sub_eq_zero]

private lemma spectralRadiusReal_diagonal_fin_two (a b : ℂ) :
    spectralRadiusReal (Matrix.diagonal ![a, b]) = max ‖a‖ ‖b‖ := by
  have hspec := spectrum_diagonal_fin_two a b
  refine le_antisymm ?_ ?_
  · rw [spectralRadiusReal_le_iff]
    intro lam hlam
    rw [hspec] at hlam
    rcases hlam with rfl | rfl
    · exact le_max_left _ _
    · exact le_max_right _ _
  · refine max_le ?_ ?_
    · exact norm_le_spectralRadiusReal (hspec ▸ Set.mem_insert a {b})
    · exact norm_le_spectralRadiusReal (hspec ▸ Set.mem_insert_of_mem a (Set.mem_singleton b))

private lemma spectrum_of_isUpperTriangular {k : Type*} [Fintype k] [LinearOrder k]
    {M : Matrix k k ℂ} (hM : M.IsUpperTriangular) (lam : ℂ) :
    lam ∈ spectrum ℂ M ↔ ∃ i : k, lam = M i i := by
  rw [mem_spectrum_iff_det_sub_eq_zero]
  have htri : (lam • (1 : Matrix k k ℂ) - M).IsUpperTriangular := by
    rw [Matrix.smul_one_eq_diagonal]
    exact (Matrix.blockTriangular_diagonal (fun _ ↦ lam)).sub hM
  rw [Matrix.det_of_isUpperTriangular htri, Finset.prod_eq_zero_iff]
  simp [sub_eq_zero]

private lemma posSemidef_sub_symm_eq_zero {k : Type*}
    {X Y : Matrix k k ℂ} (hXY : (X - Y).PosSemidef) (hYX : (Y - X).PosSemidef) : X = Y :=
  le_antisymm (Matrix.le_iff.mpr hYX) (Matrix.le_iff.mpr hXY)

end PrivateHelpers

/-! ### 3. Example 5.1 -/

section Example1

/-- State matrix $A$ in Example 5.1. -/
noncomputable def ex1A : Matrix (Fin 2) (Fin 2) ℂ := !![(3 : ℂ), 0; 0, (1 / 2 : ℂ)]

/-- Definitional unfolding of `ex1A`. -/
theorem ex1A_def : ex1A = !![(3 : ℂ), 0; 0, (1 / 2 : ℂ)] := by rfl

/-- Input matrix $B$ in Example 5.1. -/
def ex1B : Matrix (Fin 2) (Fin 1) ℂ := !![1; 0]

/-- Definitional unfolding of `ex1B`. -/
theorem ex1B_def : ex1B = !![1; 0] := by rfl

/-- Output matrix $C$ in Example 5.1. -/
def ex1C : Matrix (Fin 1) (Fin 2) ℂ := !![0, 1]

/-- Definitional unfolding of `ex1C`. -/
theorem ex1C_def : ex1C = !![0, 1] := by rfl

/-- Cost matrix $H = C^{\mathrm{H}} C$ in Example 5.1. -/
def ex1H : Matrix (Fin 2) (Fin 2) ℂ := ex1Cᴴ * ex1C

/-- Definitional unfolding of `ex1H`. -/
theorem ex1H_def : ex1H = ex1Cᴴ * ex1C := by rfl

/-- Maximal stabilizing solution $X_{+,M}$ in Example 5.1. -/
noncomputable def ex1XpM : Matrix (Fin 2) (Fin 2) ℂ := !![8, 0; 0, (4 / 3 : ℂ)]

/-- Definitional unfolding of `ex1XpM`. -/
theorem ex1XpM_def : ex1XpM = !![8, 0; 0, (4 / 3 : ℂ)] := by rfl

/-- Minimal positive semidefinite solution $X_{+,m}$ in Example 5.1. -/
noncomputable def ex1Xpm : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 0, (4 / 3 : ℂ)]

/-- Definitional unfolding of `ex1Xpm`. -/
theorem ex1Xpm_def : ex1Xpm = !![0, 0; 0, (4 / 3 : ℂ)] := by rfl

/-- Stabilizing state-feedback gain $F = [3, 0]$ in Example 5.1. -/
def ex1F : Matrix (Fin 1) (Fin 2) ℂ := !![3, 0]

/-- Definitional unfolding of `ex1F`. -/
theorem ex1F_def : ex1F = !![3, 0] := by rfl

private lemma ex1A_eq_diag : ex1A = Matrix.diagonal ![(3 : ℂ), ((1 / 2 : ℝ) : ℂ)] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ex1A]

private lemma ex1H_eq : ex1H = !![(0 : ℂ), 0; 0, 1] := by
  rw [ex1H_def]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ex1C, Matrix.mul_apply]

private lemma ex1H_psd : ex1H.PosSemidef := by
  rw [ex1H_def]
  exact Matrix.posSemidef_conjTranspose_mul_self ex1C

private lemma ex1G_eq : dareG ex1B (1 : Matrix (Fin 1) (Fin 1) ℂ) = !![(1 : ℂ), 0; 0, 0] := by
  rw [dareG_one_right]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ex1B, Matrix.mul_apply]

private lemma ex1AF_schur : (dareFeedbackMat ex1A ex1B ex1F).IsComplexSchurStable := by
  have hAF : dareFeedbackMat ex1A ex1B ex1F = Matrix.diagonal ![0, ((1 / 2 : ℝ) : ℂ)] := by
    rw [dareFeedbackMat_def]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ex1A, ex1B, ex1F]
  rw [isComplexSchurStable_iff_spectralRadiusReal_lt_one, hAF,
    spectralRadiusReal_diagonal_fin_two]
  norm_num

private lemma ex1_not_detectable : ¬ Matrix.IsComplexDetectable ex1A ex1C := by
  rw [Matrix.isComplexDetectable_iff_forall_eigenvector]
  push Not
  refine ⟨3, ![1, 0], by norm_num, fun h0 ↦ one_ne_zero (congrFun h0 0), ?_, ?_⟩
  · ext i
    fin_cases i <;> simp [ex1A, Matrix.mulVec, dotProduct]
  · ext i
    fin_cases i
    simp [ex1C, Matrix.mulVec, dotProduct]

private lemma ex1_fin2_psd_diag {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (Matrix.diagonal ![(a : ℂ), (b : ℂ)]).PosSemidef :=
  Matrix.PosSemidef.diagonal fun i ↦ by
    fin_cases i
    · exact Complex.nonneg_iff.mpr ⟨ha, rfl⟩
    · exact Complex.nonneg_iff.mpr ⟨hb, rfl⟩

private lemma ex1XpM_psd : ex1XpM.PosSemidef := by
  have heq : ex1XpM = Matrix.diagonal ![((8 : ℝ) : ℂ), ((4 / 3 : ℝ) : ℂ)] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ex1XpM]
  exact heq ▸ ex1_fin2_psd_diag (by norm_num) (by norm_num)

private lemma ex1Xpm_psd : ex1Xpm.PosSemidef := by
  have heq : ex1Xpm = Matrix.diagonal ![((0 : ℝ) : ℂ), ((4 / 3 : ℝ) : ℂ)] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ex1Xpm]
  exact heq ▸ ex1_fin2_psd_diag (by norm_num) (by norm_num)

private lemma ex1XpM_sol : ex1XpM ∈ dareSolSet ex1A ex1B 1 ex1H := by
  rw [mem_dareSolSet_iff]
  refine ⟨inDareDom_of_posSemidef Matrix.PosDef.one ex1B ex1XpM_psd, ?_⟩
  have hinv : (1 + dareG ex1B 1 * ex1XpM)⁻¹ = Matrix.diagonal ![((1 / 9 : ℝ) : ℂ), 1] := by
    refine (isUnit_and_inv_eq_of_mul_eq_one ?_).2
    rw [ex1G_eq]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [ex1XpM, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
  rw [dareOp_def, dareMap_def, hinv, ex1H_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ex1A, ex1XpM, Matrix.mul_apply, Fin.sum_univ_two] <;>
    norm_num [map_div₀, map_ofNat]

private lemma ex1Xpm_sol : ex1Xpm ∈ dareSolSet ex1A ex1B 1 ex1H := by
  rw [mem_dareSolSet_iff]
  refine ⟨inDareDom_of_posSemidef Matrix.PosDef.one ex1B ex1Xpm_psd, ?_⟩
  have hinv : (1 + dareG ex1B 1 * ex1Xpm)⁻¹ = 1 := by
    refine (isUnit_and_inv_eq_of_mul_eq_one ?_).2
    rw [ex1G_eq]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ex1Xpm, Matrix.mul_apply, Fin.sum_univ_two]
  rw [dareOp_def, dareMap_def, hinv, Matrix.mul_one, ex1H_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ex1A, ex1Xpm, Matrix.mul_apply, Fin.sum_univ_two]
  norm_num [map_div₀, map_ofNat]

private lemma ex1_classify_psd (X : Matrix (Fin 2) (Fin 2) ℂ)
    (hX_sol : X ∈ dareSolSet ex1A ex1B 1 ex1H) (hX_psd : X.PosSemidef) :
    X = ex1XpM ∨ X = ex1Xpm := by
  have h00_nn : 0 ≤ (X 0 0).re ∧ 0 = (X 0 0).im :=
    Complex.nonneg_iff.mp (hX_psd.diag_nonneg (i := 0))
  have h1x00 : 1 + X 0 0 ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at hre
    linarith [h00_nn.1]
  have hGX : 1 + dareG ex1B 1 * X = !![1 + X 0 0, X 0 1; 0, 1] := by
    rw [ex1G_eq]
    ext i j
    rw [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp
  let M : Matrix (Fin 2) (Fin 2) ℂ := !![(1 + X 0 0)⁻¹, -X 0 1 * (1 + X 0 0)⁻¹; 0, 1]
  have hinv : (1 + dareG ex1B 1 * X)⁻¹ = M := by
    refine (isUnit_and_inv_eq_of_mul_eq_one ?_).2
    rw [hGX]
    have h00 : (1 + X 0 0) * (1 + X 0 0)⁻¹ = 1 := mul_inv_cancel₀ h1x00
    have h01 : -((1 + X 0 0) * (X 0 1 * (1 + X 0 0)⁻¹)) + X 0 1 = 0 := by
      calc -((1 + X 0 0) * (X 0 1 * (1 + X 0 0)⁻¹)) + X 0 1
          = -(X 0 1 * ((1 + X 0 0) * (1 + X 0 0)⁻¹)) + X 0 1 := by ring
        _ = 0 := by rw [h00, mul_one, neg_add_cancel]
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;>
      simp [M, h00, h01]
  have hsol := (mem_dareSolSet_iff.mp hX_sol).2
  rw [dareOp_def, dareMap_def, hinv, ex1H_eq] at hsol
  have he00 : X 0 0 = 9 * X 0 0 * (1 + X 0 0)⁻¹ := by
    have h := congrFun (congrFun hsol 0) 0
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Fin.sum_univ_two, Fin.isValue, ex1A, M] at h
    norm_num [map_div₀, map_ofNat] at h
    linear_combination h
  have hx00_cases : X 0 0 = 0 ∨ X 0 0 = 8 := by
    have hmul := congrArg (· * (1 + X 0 0)) he00
    rw [mul_assoc, inv_mul_cancel₀ h1x00, mul_one] at hmul
    have hfac : X 0 0 * (X 0 0 - 8) = 0 := by linear_combination hmul
    rcases mul_eq_zero.mp hfac with h0 | h8
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp h8)
  have h2x_ne : 2 * (1 + X 0 0) - 3 ≠ 0 := by
    rcases hx00_cases with h0 | h8 <;> [rw [h0]; rw [h8]] <;> norm_num
  have h01_raw : X 0 1 = (3 / 2 : ℂ) * (X 0 1 - X 0 0 * X 0 1 * (1 + X 0 0)⁻¹) := by
    have h := congrFun (congrFun hsol 0) 1
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Fin.sum_univ_two, Fin.isValue, ex1A, M] at h
    norm_num [map_div₀, map_ofNat] at h
    linear_combination h
  have h01_mul : X 0 1 * (1 + X 0 0) = (3 / 2 : ℂ) * X 0 1 := by
    calc X 0 1 * (1 + X 0 0)
        = (3 / 2 : ℂ) * (X 0 1 - X 0 0 * X 0 1 * (1 + X 0 0)⁻¹) * (1 + X 0 0) := by
            rw [← h01_raw]
      _ = (3 / 2 : ℂ) * (X 0 1 * (1 + X 0 0) - X 0 0 * X 0 1 * ((1 + X 0 0)⁻¹ * (1 + X 0 0))) := by
            ring
      _ = (3 / 2 : ℂ) * X 0 1 := by
            rw [inv_mul_cancel₀ h1x00, mul_one]; ring
  have hx01 : X 0 1 = 0 := by
    have h2 : X 0 1 * (2 * (1 + X 0 0) - 3) = 0 := by linear_combination 2 * h01_mul
    exact (mul_eq_zero.mp h2).resolve_right h2x_ne
  have hx10 : X 1 0 = 0 := by
    have hher := hX_psd.isHermitian.apply 1 0
    rw [hx01, star_zero] at hher
    exact hher.symm
  have he11 : X 1 1 = (1 / 4 : ℂ) * X 1 1 + 1 := by
    have h := congrFun (congrFun hsol 1) 1
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Fin.sum_univ_two, Fin.isValue, ex1A, M] at h
    simp only [hx01, hx10, mul_zero, add_zero, zero_add] at h
    norm_num [map_div₀, map_ofNat] at h
    linear_combination h
  have hx11 : X 1 1 = (4 / 3 : ℂ) := by linear_combination (4 / 3 : ℂ) * he11
  rcases hx00_cases with h0 | h8
  · refine Or.inr ?_
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ex1Xpm, h0, hx01, hx10, hx11]
  · refine Or.inl ?_
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ex1XpM, h8, hx01, hx10, hx11]

/-- **Example 5.1** (`\label{ex1}`, `MaxSolDARE_1022_arxiv.tex` lines 1361–1415):
for `(ex1A, ex1B, 1, ex1H)`, the pair `(ex1A, ex1B)` is stabilizable via `ex1F = [3, 0]`,
`(ex1A, ex1C)` is not detectable, the positive semidefinite DARE solutions are exactly `ex1XpM`
and `ex1Xpm`, `ex1XpM` is maximal and stabilizing (`ρ(T_{X_{+,M}}) = 1/2 < 1`), and `ex1Xpm` is the
minimal positive semidefinite solution (`ρ(T_{X_{+,m}}) = 3 > 1`). -/
theorem ex1 :
    (dareFeedbackMat ex1A ex1B ex1F).IsComplexSchurStable ∧
      Matrix.IsComplexStabilizable ex1A ex1B ∧
      ¬ Matrix.IsComplexDetectable ex1A ex1C ∧
      (ex1XpM ∈ dareSolSet ex1A ex1B 1 ex1H ∧ ex1XpM.PosSemidef) ∧
      (ex1Xpm ∈ dareSolSet ex1A ex1B 1 ex1H ∧ ex1Xpm.PosSemidef) ∧
      (∀ X ∈ dareSolSet ex1A ex1B 1 ex1H, X.PosSemidef → X = ex1XpM ∨ X = ex1Xpm) ∧
      dareClosedLoop ex1A ex1B 1 ex1XpM = !![(1 / 3 : ℂ), 0; 0, (1 / 2 : ℂ)] ∧
      spectrum ℂ (dareClosedLoop ex1A ex1B 1 ex1XpM) =
        {((1 / 3 : ℝ) : ℂ), ((1 / 2 : ℝ) : ℂ)} ∧
      spectralRadiusReal (dareClosedLoop ex1A ex1B 1 ex1XpM) = 1 / 2 ∧
      IsAlmostStabilizingSol ex1A ex1B 1 ex1H ex1XpM ∧
      (∀ S ∈ dareSolSet ex1A ex1B 1 ex1H, (ex1XpM - S).PosSemidef) ∧
      dareClosedLoop ex1A ex1B 1 ex1Xpm = ex1A ∧
      spectrum ℂ (dareClosedLoop ex1A ex1B 1 ex1Xpm) = spectrum ℂ ex1A ∧
      spectrum ℂ ex1A = {(3 : ℂ), ((1 / 2 : ℝ) : ℂ)} ∧
      spectralRadiusReal (dareClosedLoop ex1A ex1B 1 ex1Xpm) = 3 ∧
      Matrix.hermitianLoewnerLim (dareFPI ex1A (dareG ex1B 1) ex1H 0) = ex1Xpm ∧
      (∀ S ∈ dareSuperSet ex1A ex1B 1 ex1H, S.PosSemidef → (S - ex1Xpm).PosSemidef) := by
  have hstab : Matrix.IsComplexStabilizable ex1A ex1B :=
    Matrix.isComplexStabilizable_iff.mpr
      ⟨ex1F, dareFeedbackMat_def ex1A ex1B ex1F ▸ Matrix.isComplexSchurStable_iff.mp ex1AF_schur⟩
  have hcl_XpM : dareClosedLoop ex1A ex1B 1 ex1XpM =
      Matrix.diagonal ![((1 / 3 : ℝ) : ℂ), ((1 / 2 : ℝ) : ℂ)] := by
    have hinv : (1 + dareG ex1B 1 * ex1XpM)⁻¹ = Matrix.diagonal ![((1 / 9 : ℝ) : ℂ), 1] := by
      refine (isUnit_and_inv_eq_of_mul_eq_one ?_).2
      rw [ex1G_eq]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [ex1XpM, Matrix.mul_apply, Fin.sum_univ_two]
      norm_num
    rw [dareClosedLoop_eq_inv_one_add_dareG_mul ex1A Matrix.PosDef.one
      (inDareDom_of_posSemidef Matrix.PosDef.one ex1B ex1XpM_psd), hinv]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [ex1A, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
  have hcl_XpM_mat : dareClosedLoop ex1A ex1B 1 ex1XpM = !![(1 / 3 : ℂ), 0; 0, (1 / 2 : ℂ)] := by
    rw [hcl_XpM]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have hspec_XpM : spectrum ℂ (dareClosedLoop ex1A ex1B 1 ex1XpM) =
      {((1 / 3 : ℝ) : ℂ), ((1 / 2 : ℝ) : ℂ)} := by
    rw [hcl_XpM, spectrum_diagonal_fin_two]
  have hrho_XpM : spectralRadiusReal (dareClosedLoop ex1A ex1B 1 ex1XpM) = 1 / 2 := by
    rw [hcl_XpM, spectralRadiusReal_diagonal_fin_two]
    norm_num
  have hXpM_almost : IsAlmostStabilizingSol ex1A ex1B 1 ex1H ex1XpM :=
    isAlmostStabilizingSol_iff.mpr ⟨ex1XpM_sol, by rw [hrho_XpM]; norm_num⟩
  have huniq : ∀ X : Matrix (Fin 2) (Fin 2) ℂ,
      IsAlmostStabilizingSol ex1A ex1B 1 ex1H X → X = ex1XpM := by
    obtain ⟨Xs, _, hXs_uniq⟩ := (thm3p3_i_iff_iii Matrix.PosDef.one ex1H_psd).mp hstab
    intro X hX
    exact (hXs_uniq X hX).trans (hXs_uniq ex1XpM hXpM_almost).symm
  obtain ⟨_, hXpM_max, _, hlim_sol, hlim_psd, hlim_min, _, _⟩ :=
    prop_positiveExtremal_comparison Matrix.PosDef.one ex1H_psd huniq hXpM_almost
  have hlim_eq : Matrix.hermitianLoewnerLim (dareFPI ex1A (dareG ex1B 1) ex1H 0) = ex1Xpm := by
    rcases ex1_classify_psd _ hlim_sol hlim_psd with heq | heq
    · exfalso
      have hge := hlim_min ex1Xpm (dareSolSet_subset_dareSuperSet _ _ _ _ ex1Xpm_sol) ex1Xpm_psd
      rw [heq] at hge
      have h00 := (Complex.nonneg_iff.mp (hge.diag_nonneg (i := 0))).1
      simp only [Matrix.sub_apply, ex1Xpm, ex1XpM, Matrix.of_apply, Matrix.cons_val_zero,
        Complex.sub_re] at h00
      norm_num at h00
    · exact heq
  have hcl_Xpm : dareClosedLoop ex1A ex1B 1 ex1Xpm = ex1A := by
    rw [dareClosedLoop_def]
    have hgain0 : dareGain ex1A ex1B 1 ex1Xpm = 0 := by
      rw [dareGain_def]
      have hBXA : ex1Bᴴ * ex1Xpm * ex1A = 0 := by
        ext i j
        fin_cases i
        fin_cases j <;>
          simp [ex1B, ex1Xpm, ex1A, Matrix.mul_apply, Fin.sum_univ_two]
      rw [Matrix.mul_assoc _ ex1Bᴴ ex1Xpm, Matrix.mul_assoc _ (ex1Bᴴ * ex1Xpm) ex1A, hBXA,
        Matrix.mul_zero]
    rw [hgain0, Matrix.mul_zero, sub_zero]
  have hspec_A : spectrum ℂ ex1A = {(3 : ℂ), ((1 / 2 : ℝ) : ℂ)} := by
    rw [ex1A_eq_diag, spectrum_diagonal_fin_two]
  have hrho_Xpm : spectralRadiusReal (dareClosedLoop ex1A ex1B 1 ex1Xpm) = 3 := by
    rw [hcl_Xpm, ex1A_eq_diag, spectralRadiusReal_diagonal_fin_two]
    norm_num
  refine ⟨ex1AF_schur, hstab, ex1_not_detectable, ⟨ex1XpM_sol, ex1XpM_psd⟩,
    ⟨ex1Xpm_sol, ex1Xpm_psd⟩, ex1_classify_psd, hcl_XpM_mat, hspec_XpM, hrho_XpM,
    hXpM_almost, hXpM_max, hcl_Xpm, by rw [hcl_Xpm], hspec_A, hrho_Xpm, hlim_eq, ?_⟩
  simpa only [hlim_eq] using hlim_min

end Example1

/-! ### 4. Example 5.2 -/

section Example2

/-- State matrix $A$ in Example 5.2. -/
noncomputable def ex2A : Matrix (Fin 5) (Fin 5) ℂ :=
  !![(29 / 10 : ℂ), 1, 0, 0, 0;
     0, (29 / 10 : ℂ), 0, 0, 0;
     0, 0, 0, 0, 0;
     0, 0, 0, 0, 0;
     0, 0, 0, 0, 1]

/-- Definitional unfolding of `ex2A`. -/
theorem ex2A_def :
    ex2A =
      !![(29 / 10 : ℂ), 1, 0, 0, 0;
         0, (29 / 10 : ℂ), 0, 0, 0;
         0, 0, 0, 0, 0;
         0, 0, 0, 0, 0;
         0, 0, 0, 0, 1] := by rfl

/-- Input matrix $B = \mathrm{diag}(\sqrt{2}, 1, 0, 0, 1)$ in Example 5.2. -/
noncomputable def ex2B : Matrix (Fin 5) (Fin 5) ℂ :=
  Matrix.diagonal ![(Real.sqrt 2 : ℂ), 1, 0, 0, 1]

/-- Definitional unfolding of `ex2B`. -/
theorem ex2B_def : ex2B = Matrix.diagonal ![(Real.sqrt 2 : ℂ), 1, 0, 0, 1] := by rfl

/-- Cost matrix $H$ in Example 5.2. -/
noncomputable def ex2H : Matrix (Fin 5) (Fin 5) ℂ :=
  !![0, 0, 0, 0, 0;
     0, 0, 0, 0, 0;
     0, 0, 200, (-1 / 2 : ℂ), 0;
     0, 0, (-1 / 2 : ℂ), 200, 0;
     0, 0, 0, 0, 1]

/-- Definitional unfolding of `ex2H`. -/
theorem ex2H_def :
    ex2H =
      !![0, 0, 0, 0, 0;
         0, 0, 0, 0, 0;
         0, 0, 200, (-1 / 2 : ℂ), 0;
         0, 0, (-1 / 2 : ℂ), 200, 0;
         0, 0, 0, 0, 1] := by rfl

/-- Minimal positive semidefinite solution $X_{+,m}$ in Example 5.2. -/
noncomputable def ex2Xpm : Matrix (Fin 5) (Fin 5) ℂ :=
  !![0, 0, 0, 0, 0;
     0, 0, 0, 0, 0;
     0, 0, 200, (-1 / 2 : ℂ), 0;
     0, 0, (-1 / 2 : ℂ), 200, 0;
     0, 0, 0, 0, (((1 + Real.sqrt 5) / 2 : ℝ) : ℂ)]

/-- Definitional unfolding of `ex2Xpm`. -/
theorem ex2Xpm_def :
    ex2Xpm =
      !![0, 0, 0, 0, 0;
         0, 0, 0, 0, 0;
         0, 0, 200, (-1 / 2 : ℂ), 0;
         0, 0, (-1 / 2 : ℂ), 200, 0;
         0, 0, 0, 0, (((1 + Real.sqrt 5) / 2 : ℝ) : ℂ)] := by rfl

/-- Stabilizing state-feedback gain $F = \mathrm{diag}(2, 3, 0, 0, 1/2)$ in Example 5.2. -/
noncomputable def ex2F : Matrix (Fin 5) (Fin 5) ℂ :=
  Matrix.diagonal ![2, 3, 0, 0, (1 / 2 : ℂ)]

/-- Definitional unfolding of `ex2F`. -/
theorem ex2F_def : ex2F = Matrix.diagonal ![2, 3, 0, 0, (1 / 2 : ℂ)] := by rfl

private noncomputable def ex2BlockMat (z : ℂ) : Matrix (Fin 5) (Fin 5) ℂ :=
  Matrix.of fun i j ↦
    match i, j with
    | 2, 2 => 200
    | 2, 3 => (-1 / 2 : ℂ)
    | 3, 2 => (-1 / 2 : ℂ)
    | 3, 3 => 200
    | 4, 4 => z
    | _, _ => 0

private lemma ex2BlockMat_one : ex2BlockMat 1 = ex2H := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

private lemma ex2BlockMat_phi :
    ex2BlockMat (((1 + Real.sqrt 5) / 2 : ℝ) : ℂ) = ex2Xpm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

private lemma ex2BlockMat_posSemidef {r : ℝ} (hr : 0 ≤ r) : (ex2BlockMat (r : ℂ)).PosSemidef := by
  have hher : (ex2BlockMat (r : ℂ)).IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ex2BlockMat]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hher fun x ↦ ?_
  have hid : star x ⬝ᵥ (ex2BlockMat (r : ℂ) *ᵥ x) =
      ((399 / 2 : ℝ) : ℂ) * (star (x 2) * x 2) +
      ((399 / 2 : ℝ) : ℂ) * (star (x 3) * x 3) +
      ((1 / 2 : ℝ) : ℂ) * (star (x 2 - x 3) * (x 2 - x 3)) +
      (r : ℂ) * (star (x 4) * x 4) := by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_five, Pi.star_apply, star_sub]
    dsimp [ex2BlockMat]
    push_cast
    ring
  rw [hid]
  have hterm : ∀ (c : ℝ) (w : ℂ), 0 ≤ c → (0 : ℂ) ≤ (c : ℂ) * (star w * w) := by
    intro c w hc
    rw [Complex.nonneg_iff]
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      RCLike.star_def, Complex.conj_re, Complex.conj_im, zero_mul, sub_zero, add_zero,
      neg_mul, sub_neg_eq_add]
    exact ⟨mul_nonneg hc (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)), by ring⟩
  exact add_nonneg
    (add_nonneg
      (add_nonneg (hterm (399 / 2) (x 2) (by norm_num)) (hterm (399 / 2) (x 3) (by norm_num)))
      (hterm (1 / 2) (x 2 - x 3) (by norm_num)))
    (hterm r (x 4) hr)

private lemma ex2H_psd : ex2H.PosSemidef :=
  ex2BlockMat_one ▸ ex2BlockMat_posSemidef (r := 1) zero_le_one

private lemma ex2Xpm_psd : ex2Xpm.PosSemidef :=
  ex2BlockMat_phi ▸ ex2BlockMat_posSemidef (by positivity)

private lemma ex2AF_schur : (dareFeedbackMat ex2A ex2B ex2F).IsComplexSchurStable := by
  have hAF : dareFeedbackMat ex2A ex2B ex2F =
      !![((29 / 10 - 2 * Real.sqrt 2 : ℝ) : ℂ), 1, 0, 0, 0;
         0, ((-1 / 10 : ℝ) : ℂ), 0, 0, 0;
         0, 0, 0, 0, 0;
         0, 0, 0, 0, 0;
         0, 0, 0, 0, ((1 / 2 : ℝ) : ℂ)] := by
    rw [dareFeedbackMat_def, ex2A_def, ex2B_def, ex2F_def, Matrix.diagonal_mul_diagonal]
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> ring
  have htri : (dareFeedbackMat ex2A ex2B ex2F).IsUpperTriangular := by
    rw [hAF]
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢
  rw [Matrix.isComplexSchurStable_iff_forall_mem_spectrum_norm_lt_one]
  intro lam hlam
  obtain ⟨i, rfl⟩ := (spectrum_of_isUpperTriangular htri lam).mp hlam
  rw [hAF]
  fin_cases i
  · dsimp
    rw [Complex.norm_real, Real.norm_eq_abs, abs_lt]
    have hsq2 : (28 / 10 : ℝ) < 2 * Real.sqrt 2 ∧ 2 * Real.sqrt 2 < 29 / 10 := by
      have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hnn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
      constructor <;> nlinarith
    constructor <;> linarith
  · dsimp
    norm_num
  · simp
  · simp
  · dsimp
    norm_num

private lemma ex2G_eq :
    dareG ex2B (1 : Matrix (Fin 5) (Fin 5) ℂ) = Matrix.diagonal ![2, 1, 0, 0, 1] := by
  rw [dareG_one_right, ex2B_def, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  congr 1
  ext i
  fin_cases i
  · simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.zero_eta, Fin.isValue,
      Matrix.cons_val_zero, Pi.star_apply, RCLike.star_def, Complex.conj_ofReal]
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  · simp
  · simp
  · simp
  · simp

private lemma dareMap_ex2BlockMat {r : ℝ} (hr : 0 ≤ r) :
    dareMap ex2A (dareG ex2B 1) ex2H (ex2BlockMat (r : ℂ)) =
      ex2BlockMat ((r / (1 + r) + 1 : ℝ) : ℂ) := by
  have hr1 : (1 + r : ℝ) ≠ 0 := by linarith
  have hinv : (1 + dareG ex2B 1 * ex2BlockMat (r : ℂ))⁻¹ =
      Matrix.diagonal ![1, 1, 1, 1, (((1 + r)⁻¹ : ℝ) : ℂ)] := by
    refine (isUnit_and_inv_eq_of_mul_eq_one ?_).2
    rw [ex2G_eq]
    have h44 : (1 + (r : ℂ)) * (1 + (r : ℂ))⁻¹ = 1 :=
      mul_inv_cancel₀ (by exact_mod_cast hr1)
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [ex2BlockMat, Matrix.diagonal_mul, Matrix.mul_diagonal, h44]
  rw [dareMap_def, hinv]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ex2A, ex2H, ex2BlockMat, Matrix.mul_apply, Fin.sum_univ_five]
  ring

private lemma ex2Xpm_sol : ex2Xpm ∈ dareSolSet ex2A ex2B 1 ex2H := by
  rw [mem_dareSolSet_iff]
  refine ⟨inDareDom_of_posSemidef Matrix.PosDef.one ex2B ex2Xpm_psd, ?_⟩
  rw [dareOp_def, ← ex2BlockMat_phi, dareMap_ex2BlockMat (r := (1 + Real.sqrt 5) / 2)
    (by positivity)]
  congr 2
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hpos : (0 : ℝ) < 1 + (1 + Real.sqrt 5) / 2 := by positivity
  field_simp [hpos.ne']
  linarith

/-- **Example 5.2** (`\label{ex2}`, `MaxSolDARE_1022_arxiv.tex` lines 1417–1488):
for `(ex2A, ex2B, 1, ex2H)`, `ex2H ≥ 0`, `(ex2A, ex2B)` is stabilizable via `ex2F`, `ex2Xpm` is a
positive semidefinite DARE solution, `dareFPI ex2A (dareG ex2B 1) ex2H 0` converges in the Loewner
order to `ex2Xpm`, and `ex2Xpm` is minimal among all positive semidefinite supersolutions. -/
theorem ex2 :
    ex2H.PosSemidef ∧
      (dareFeedbackMat ex2A ex2B ex2F).IsComplexSchurStable ∧
      Matrix.IsComplexStabilizable ex2A ex2B ∧
      (ex2Xpm ∈ dareSolSet ex2A ex2B 1 ex2H ∧ ex2Xpm.PosSemidef) ∧
      Matrix.hermitianLoewnerLim (dareFPI ex2A (dareG ex2B 1) ex2H 0) = ex2Xpm ∧
      (∀ S ∈ dareSuperSet ex2A ex2B 1 ex2H, S.PosSemidef → (S - ex2Xpm).PosSemidef) := by
  have hstab : Matrix.IsComplexStabilizable ex2A ex2B :=
    Matrix.isComplexStabilizable_iff.mpr
      ⟨ex2F, dareFeedbackMat_def ex2A ex2B ex2F ▸ Matrix.isComplexSchurStable_iff.mp ex2AF_schur⟩
  have hnonempty :
      ∃ S : Matrix (Fin 5) (Fin 5) ℂ, S ∈ dareSuperSet ex2A ex2B 1 ex2H ∧ S.PosSemidef :=
    ⟨ex2Xpm, dareSolSet_subset_dareSuperSet _ _ _ _ ex2Xpm_sol, ex2Xpm_psd⟩
  let X := dareFPI ex2A (dareG ex2B 1) ex2H 0
  let Xlim := Matrix.hermitianLoewnerLim X
  obtain ⟨_, _, hlim, hXlim_sol, hXlim_psd, hXlim_min, _⟩ :=
    thm3p1 Matrix.PosDef.one ex2H_psd hnonempty Matrix.PosSemidef.zero (by simpa using ex2H_psd)
  have hlim' : Tendsto X atTop (𝓝 Xlim) := hlim
  have hXlim_sol' : Xlim ∈ dareSolSet ex2A ex2B 1 ex2H := hXlim_sol
  have hXlim_psd' : Xlim.PosSemidef := hXlim_psd
  have hXlim_min' : ∀ S ∈ dareSuperSet ex2A ex2B 1 ex2H, S.PosSemidef → (S - Xlim).PosSemidef :=
    hXlim_min
  have hblock : ∀ k : ℕ, ∃ r : ℝ, 0 ≤ r ∧ X (k + 1) = ex2BlockMat (r : ℂ) := by
    intro k
    induction k with
    | zero =>
      refine ⟨1, zero_le_one, ?_⟩
      simp [X, dareFPI_succ, dareFPI_zero, dareMap_zero, ex2BlockMat_one]
    | succ k ih =>
      rcases ih with ⟨r, hr, hk⟩
      refine ⟨r / (1 + r) + 1, by positivity, ?_⟩
      dsimp [X] at hk ⊢
      rw [dareFPI_succ, hk, dareMap_ex2BlockMat hr]
  have hlim_shift : Tendsto (fun k : ℕ ↦ X (k + 1)) atTop (𝓝 Xlim) :=
    hlim'.comp (tendsto_add_atTop_nat 1)
  have hentry : ∀ i j : Fin 5, (i, j) ≠ (4, 4) → Xlim i j = ex2Xpm i j := by
    intro i j hij
    have hconst : ∀ k : ℕ, X (k + 1) i j = ex2Xpm i j := fun k ↦ by
      rcases hblock k with ⟨r, _, hk⟩
      rw [hk, ← ex2BlockMat_phi]
      fin_cases i <;> fin_cases j <;> first | rfl | exact absurd rfl hij
    have ht := (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hlim_shift i) j).congr
      fun k ↦ hconst k
    exact (tendsto_nhds_unique ht tendsto_const_nhds)
  have h44_nn : 0 ≤ (Xlim 4 4).re ∧ 0 = (Xlim 4 4).im :=
    Complex.nonneg_iff.mp (hXlim_psd'.diag_nonneg (i := 4))
  let z : ℝ := (Xlim 4 4).re
  have hXlim_eq : Xlim = ex2BlockMat (z : ℂ) := by
    ext i j
    by_cases hij : (i, j) = (4, 4)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hij
      rw [show ex2BlockMat (z : ℂ) 4 4 = (z : ℂ) by rfl]
      exact Complex.ext rfl h44_nn.2.symm
    · rw [hentry i j hij, ← ex2BlockMat_phi]
      fin_cases i <;> fin_cases j <;> first | rfl | exact absurd rfl hij
  have hsol_z : ex2BlockMat (z : ℂ) = ex2BlockMat ((z / (1 + z) + 1 : ℝ) : ℂ) := by
    have h : Xlim = dareOp ex2A ex2B 1 ex2H Xlim := (mem_dareSolSet_iff.mp hXlim_sol').2
    rw [dareOp_def, hXlim_eq, dareMap_ex2BlockMat h44_nn.1] at h
    exact h
  have hz_eq : z = z / (1 + z) + 1 := by
    have h := congrArg Complex.re (congrFun (congrFun hsol_z 4) 4)
    dsimp [ex2BlockMat] at h
    simpa only [Complex.ofReal_re] using h
  have hz_val : z = (1 + Real.sqrt 5) / 2 := by
    have h1z : (0 : ℝ) < 1 + z := by linarith [h44_nn.1]
    have hquad : (z - (1 + Real.sqrt 5) / 2) * (z - (1 - Real.sqrt 5) / 2) = 0 := by
      have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
      have hmul : z * (1 + z) = z + (1 + z) := by
        calc z * (1 + z) = (z / (1 + z) + 1) * (1 + z) := by rw [← hz_eq]
          _ = z + (1 + z) := by field_simp [h1z.ne']
      nlinarith
    have hsqrt5_gt1 : (1 : ℝ) < Real.sqrt 5 := by
      have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
      nlinarith [Real.sqrt_nonneg 5]
    have hpos_factor : 0 < z - (1 - Real.sqrt 5) / 2 := by linarith [h44_nn.1]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hquad).resolve_right hpos_factor.ne')
  have hlim_eq_Xpm : Xlim = ex2Xpm := by
    rw [hXlim_eq, hz_val, ex2BlockMat_phi]
  refine ⟨ex2H_psd, ex2AF_schur, hstab, ⟨ex2Xpm_sol, ex2Xpm_psd⟩, hlim_eq_Xpm, ?_⟩
  intro S hS_super hS_psd
  rw [← hlim_eq_Xpm]
  exact hXlim_min' S hS_super hS_psd

end Example2

/-! ### 5. Example 5.3 -/

section Example3

/-- Parametric state matrix $A(\varepsilon)$ in Example 5.3. -/
noncomputable def ex3A (ε : ℝ) : Matrix (Fin 8) (Fin 8) ℂ :=
  !![(-1 : ℂ), 0, 0, 0, 0, 0, 0, 0;
     0, 1, (ε : ℂ), 0, 0, 0, 0, 0;
     0, 0, 1, 0, 0, 0, 0, 0;
     0, 0, 0, ((Real.sqrt 3 / 2 : ℝ) : ℂ), (1 / 2 : ℂ), 0, 0, 0;
     0, 0, 0, (-1 / 2 : ℂ), ((Real.sqrt 3 / 2 : ℝ) : ℂ), 0, 0, 0;
     0, 0, 0, 0, 0, (1 / 2 : ℂ), 1, 0;
     0, 0, 0, 0, 0, 0, (1 / 2 : ℂ), 1;
     0, 0, 0, 0, 0, 0, 0, (1 / 2 : ℂ)]

/-- Definitional unfolding of `ex3A`. -/
theorem ex3A_def (ε : ℝ) :
    ex3A ε =
      !![(-1 : ℂ), 0, 0, 0, 0, 0, 0, 0;
         0, 1, (ε : ℂ), 0, 0, 0, 0, 0;
         0, 0, 1, 0, 0, 0, 0, 0;
         0, 0, 0, ((Real.sqrt 3 / 2 : ℝ) : ℂ), (1 / 2 : ℂ), 0, 0, 0;
         0, 0, 0, (-1 / 2 : ℂ), ((Real.sqrt 3 / 2 : ℝ) : ℂ), 0, 0, 0;
         0, 0, 0, 0, 0, (1 / 2 : ℂ), 1, 0;
         0, 0, 0, 0, 0, 0, (1 / 2 : ℂ), 1;
         0, 0, 0, 0, 0, 0, 0, (1 / 2 : ℂ)] := by rfl

/-- Parametric input matrix $B(\varepsilon)$ in Example 5.3. -/
noncomputable def ex3B (ε : ℝ) : Matrix (Fin 8) (Fin 8) ℂ :=
  !![1, 0, 0, 0, 0, 0, 0, 0;
     1, 1, (ε : ℂ), 0, 0, 0, 0, 0;
     0, 1, 1, 0, 0, 0, 0, 0;
     0, 0, 1, 1, 0, 0, 0, 0;
     0, 0, 0, 1, 1, 0, 0, 0;
     0, 0, 0, 0, 1, 1, 0, 0;
     0, 0, 0, 0, 0, 1, 1, 0;
     0, 0, 0, 0, 0, 0, 1, 1]

/-- Definitional unfolding of `ex3B`. -/
theorem ex3B_def (ε : ℝ) :
    ex3B ε =
      !![1, 0, 0, 0, 0, 0, 0, 0;
         1, 1, (ε : ℂ), 0, 0, 0, 0, 0;
         0, 1, 1, 0, 0, 0, 0, 0;
         0, 0, 1, 1, 0, 0, 0, 0;
         0, 0, 0, 1, 1, 0, 0, 0;
         0, 0, 0, 0, 1, 1, 0, 0;
         0, 0, 0, 0, 0, 1, 1, 0;
         0, 0, 0, 0, 0, 0, 1, 1] := by rfl

/-- Stabilizing state-feedback gain $F = \mathrm{diag}(-1, 1, 1, 1, 1, 1/10, 1/10, 1/10)$ in
Example 5.3. -/
noncomputable def ex3F : Matrix (Fin 8) (Fin 8) ℂ :=
  Matrix.diagonal ![-1, 1, 1, 1, 1, (1 / 10 : ℂ), (1 / 10 : ℂ), (1 / 10 : ℂ)]

/-- Definitional unfolding of `ex3F`. -/
theorem ex3F_def :
    ex3F = Matrix.diagonal ![-1, 1, 1, 1, 1, (1 / 10 : ℂ), (1 / 10 : ℂ), (1 / 10 : ℂ)] := by rfl

private def emb3_0 : Fin 3 → Fin 8 := fun i ↦ ⟨i.1, by omega⟩
private def emb3_1 : Fin 2 → Fin 8 := fun i ↦ ⟨i.1 + 3, by omega⟩
private def emb3_2 : Fin 3 → Fin 8 := fun i ↦ ⟨i.1 + 5, by omega⟩

private def equiv3_0 : { i : Fin 8 // i.1 < 3 } ≃ Fin 3 where
  toFun i := ⟨i.1.1, i.2⟩
  invFun j := ⟨emb3_0 j, by simp [emb3_0]⟩
  left_inv i := by ext; rfl
  right_inv j := by ext; rfl

private def equiv3_1 : { i : { x : Fin 8 // ¬ x.1 < 3 } // i.1.1 < 5 } ≃ Fin 2 where
  toFun i := ⟨i.1.1.1 - 3, by have := i.1.2; have := i.2; omega⟩
  invFun j := ⟨⟨emb3_1 j, by simp [emb3_1]⟩, by simp [emb3_1]; omega⟩
  left_inv i := by
    ext
    have := i.1.2
    simp [emb3_1]
    omega
  right_inv j := by
    ext
    simp [emb3_1]

private def equiv3_2 : { i : { x : Fin 8 // ¬ x.1 < 3 } // ¬ i.1.1 < 5 } ≃ Fin 3 where
  toFun i := ⟨i.1.1.1 - 5, by have := i.1.1.2; have := i.2; omega⟩
  invFun j := ⟨⟨emb3_2 j, by simp [emb3_2]⟩, by simp [emb3_2]⟩
  left_inv i := by
    ext
    have := i.2
    simp [emb3_2]
    omega
  right_inv j := by
    ext
    simp [emb3_2]

private lemma det_fin8_block_lower (M : Matrix (Fin 8) (Fin 8) ℂ)
    (h0 : ∀ i j : Fin 8, i.1 < 3 → 3 ≤ j.1 → M i j = 0)
    (h1 : ∀ i j : Fin 8, i.1 < 5 → 5 ≤ j.1 → M i j = 0) :
    M.det = (M.submatrix emb3_0 emb3_0).det *
      (M.submatrix emb3_1 emb3_1).det * (M.submatrix emb3_2 emb3_2).det := by
  have ht1 := Matrix.twoBlockTriangular_det' M (fun i : Fin 8 ↦ i.1 < 3)
    (fun i hi j hj ↦ h0 i j hi (not_lt.mp hj))
  let M_rest := Matrix.toSquareBlockProp M (fun i : Fin 8 ↦ ¬ i.1 < 3)
  have ht2 := Matrix.twoBlockTriangular_det' M_rest (fun i ↦ i.1.1 < 5)
    (fun i hi j hj ↦ h1 i.1 j.1 hi (not_lt.mp hj))
  have hd0 : (Matrix.toSquareBlockProp M (fun i : Fin 8 ↦ i.1 < 3)).det =
      (M.submatrix emb3_0 emb3_0).det := by
    rw [← Matrix.det_reindex_self equiv3_0]
    rfl
  have hd1 : (Matrix.toSquareBlockProp M_rest (fun i ↦ i.1.1 < 5)).det =
      (M.submatrix emb3_1 emb3_1).det := by
    rw [← Matrix.det_reindex_self equiv3_1]
    rfl
  have hd2 : (Matrix.toSquareBlockProp M_rest (fun i ↦ ¬ i.1.1 < 5)).det =
      (M.submatrix emb3_2 emb3_2).det := by
    rw [← Matrix.det_reindex_self equiv3_2]
    rfl
  rw [ht1, ht2, hd0, hd1, hd2, mul_assoc]

private lemma ex3AF_schur (ε : ℝ) :
    (dareFeedbackMat (ex3A ε) (ex3B ε) ex3F).IsComplexSchurStable := by
  let AF := dareFeedbackMat (ex3A ε) (ex3B ε) ex3F
  have hAF_eq : ∀ i j : Fin 8, AF i j = ex3A ε i j - ex3B ε i j * ex3F j j := fun i j ↦ by
    simp [AF, dareFeedbackMat_def, ex3F_def, Matrix.mul_diagonal]
  have hupper0 : ∀ i j : Fin 8, i.1 < 3 → 3 ≤ j.1 → AF i j = 0 := by
    intro i j hi hj
    rw [hAF_eq]
    fin_cases i <;> fin_cases j <;> simp at hi hj <;> simp [ex3A, ex3B, ex3F]
  have hupper1 : ∀ i j : Fin 8, i.1 < 5 → 5 ≤ j.1 → AF i j = 0 := by
    intro i j hi hj
    rw [hAF_eq]
    fin_cases i <;> fin_cases j <;> simp at hi hj <;> simp [ex3A, ex3B, ex3F]
  rw [Matrix.isComplexSchurStable_iff_forall_mem_spectrum_norm_lt_one]
  intro lam hlam
  rw [mem_spectrum_iff_det_sub_eq_zero] at hlam
  let N := lam • (1 : Matrix (Fin 8) (Fin 8) ℂ) - AF
  have hN0 : ∀ i j : Fin 8, i.1 < 3 → 3 ≤ j.1 → N i j = 0 := fun i j hi hj ↦ by
    have hne : i ≠ j := fun h ↦ by subst h; omega
    simp [N, hne, hupper0 i j hi hj]
  have hN1 : ∀ i j : Fin 8, i.1 < 5 → 5 ≤ j.1 → N i j = 0 := fun i j hi hj ↦ by
    have hne : i ≠ j := fun h ↦ by subst h; omega
    simp [N, hne, hupper1 i j hi hj]
  change N.det = 0 at hlam
  rw [det_fin8_block_lower N hN0 hN1, mul_eq_zero, mul_eq_zero] at hlam
  have hblk0 : N.submatrix emb3_0 emb3_0 = !![lam, 0, 0; -1, lam, 0; 0, 1, lam] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [N, emb3_0, hAF_eq, ex3A, ex3B, ex3F]
  have hblk1 : N.submatrix emb3_1 emb3_1 =
      !![lam - (((Real.sqrt 3 / 2 - 1 : ℝ) : ℂ)), (-1 / 2 : ℂ);
         (3 / 2 : ℂ), lam - (((Real.sqrt 3 / 2 - 1 : ℝ) : ℂ))] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [N, emb3_1, hAF_eq, ex3A, ex3B, ex3F] <;> ring
  have hblk2 : N.submatrix emb3_2 emb3_2 =
      !![lam - (2 / 5 : ℂ), -1, 0;
         (1 / 10 : ℂ), lam - (2 / 5 : ℂ), -1;
         0, (1 / 10 : ℂ), lam - (2 / 5 : ℂ)] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [N, emb3_2, hAF_eq, ex3A, ex3B, ex3F] <;> norm_num
  rcases hlam with (h0 | h1) | h2
  · rw [hblk0, Matrix.det_fin_three] at h0
    simp only [Fin.isValue, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_fin_one, Matrix.cons_val_one, Matrix.cons_val] at h0
    have hlam0 : lam = 0 := by
      have hpow : lam ^ 3 = 0 := by linear_combination h0
      exact eq_zero_of_pow_eq_zero hpow
    rw [hlam0, norm_zero]
    exact zero_lt_one
  · rw [hblk1, Matrix.det_fin_two] at h1
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue] at h1
    have hsq : (lam - (((Real.sqrt 3 / 2 - 1 : ℝ) : ℂ))) ^ 2 =
        ((((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I)) ^ 2 := by
      rw [mul_pow, Complex.I_sq]
      push_cast at h1 ⊢
      have h3 : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
        rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
        norm_num
      linear_combination h1 + (1 / 4 : ℂ) * h3
    have hns : ‖lam‖ ^ 2 = 5 / 2 - Real.sqrt 3 := by
      have hsub : lam - (((Real.sqrt 3 / 2 - 1 : ℝ) : ℂ)) =
            ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I ∨
          lam - (((Real.sqrt 3 / 2 - 1 : ℝ) : ℂ)) =
            -(((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I) :=
        sq_eq_sq_iff_eq_or_eq_neg.mp hsq
      have hre : lam.re = Real.sqrt 3 / 2 - 1 := by
        rcases hsub with h | h <;>
          have hr := congrArg Complex.re h <;>
          simp only [Complex.sub_re, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re,
            Complex.I_re, Complex.I_im, Complex.neg_re, mul_zero, mul_one] at hr <;>
          linarith
      have him : lam.im = Real.sqrt 3 / 2 ∨ lam.im = -(Real.sqrt 3 / 2) := by
        rcases hsub with h | h <;>
          have hi := congrArg Complex.im h <;>
          simp only [Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_im,
            Complex.I_re, Complex.I_im, Complex.neg_im, mul_zero, mul_one] at hi
        · exact Or.inl (by linarith)
        · exact Or.inr (by linarith)
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre]
      have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      rcases him with hi | hi <;> rw [hi] <;> nlinarith
    have hsqrt3_gt : (3 / 2 : ℝ) < Real.sqrt 3 := by
      have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      nlinarith [Real.sqrt_nonneg 3]
    have hlt1 : ‖lam‖ ^ 2 < 1 := by linarith
    nlinarith [norm_nonneg lam]
  · rw [hblk2, Matrix.det_fin_three] at h2
    simp only [Fin.isValue, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_fin_one, Matrix.cons_val_one, Matrix.cons_val] at h2
    have hfac : (lam - (2 / 5 : ℂ)) * ((lam - (2 / 5 : ℂ)) ^ 2 + 1 / 5) = 0 := by
      linear_combination h2
    rcases mul_eq_zero.mp hfac with ht0 | ht2
    · have heq : lam = (2 / 5 : ℂ) := sub_eq_zero.mp ht0
      rw [heq]
      norm_num
    · have hsq : (lam - ((2 / 5 : ℝ) : ℂ)) ^ 2 =
          (((Real.sqrt 5⁻¹ : ℝ) : ℂ) * Complex.I) ^ 2 := by
        rw [mul_pow, Complex.I_sq]
        have h5 : (Real.sqrt 5⁻¹ : ℝ) ^ 2 = 5⁻¹ := Real.sq_sqrt (by norm_num)
        have h5c : ((Real.sqrt 5⁻¹ : ℝ) : ℂ) ^ 2 = (1 / 5 : ℂ) := by
          rw [← Complex.ofReal_pow, h5]
          norm_num
        push_cast
        linear_combination ht2 + h5c
      have hsub := sq_eq_sq_iff_eq_or_eq_neg.mp hsq
      have hre : lam.re = 2 / 5 := by
        rcases hsub with h | h <;>
          have hr := congrArg Complex.re h <;>
          simp only [Complex.sub_re, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re,
            Complex.I_re, Complex.I_im, Complex.neg_re, mul_zero, mul_one] at hr <;>
          linarith
      have him_sq : lam.im ^ 2 = 1 / 5 := by
        have h5 : Real.sqrt 5⁻¹ ^ 2 = 5⁻¹ := Real.sq_sqrt (by norm_num)
        rcases hsub with h | h <;>
          have hi := congrArg Complex.im h <;>
          simp only [Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_im,
            Complex.I_re, Complex.I_im, Complex.neg_im, mul_zero, mul_one] at hi
        · have : lam.im = Real.sqrt 5⁻¹ := by linarith
          rw [this, h5]; norm_num
        · have : lam.im = -Real.sqrt 5⁻¹ := by linarith
          rw [this, neg_sq, h5]; norm_num
      have hns : ‖lam‖ ^ 2 = 9 / 25 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre]
        nlinarith
      nlinarith [norm_nonneg lam]

private lemma ex3A_spectralRadiusReal (ε : ℝ) : spectralRadiusReal (ex3A ε) = 1 := by
  refine le_antisymm ?_ ?_
  · rw [spectralRadiusReal_le_iff]
    intro lam hlam
    rw [mem_spectrum_iff_det_sub_eq_zero] at hlam
    let N := lam • (1 : Matrix (Fin 8) (Fin 8) ℂ) - ex3A ε
    have hN0 : ∀ i j : Fin 8, i.1 < 3 → 3 ≤ j.1 → N i j = 0 := fun i j hi hj ↦ by
      have hne : i ≠ j := fun h ↦ by subst h; omega
      simp only [N, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_ne hne, smul_zero,
        zero_sub, neg_eq_zero]
      fin_cases i <;> fin_cases j <;> simp at hi hj <;> simp [ex3A]
    have hN1 : ∀ i j : Fin 8, i.1 < 5 → 5 ≤ j.1 → N i j = 0 := fun i j hi hj ↦ by
      have hne : i ≠ j := fun h ↦ by subst h; omega
      simp only [N, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_ne hne, smul_zero,
        zero_sub, neg_eq_zero]
      fin_cases i <;> fin_cases j <;> simp at hi hj <;> simp [ex3A]
    change N.det = 0 at hlam
    rw [det_fin8_block_lower N hN0 hN1, mul_eq_zero, mul_eq_zero] at hlam
    have hblk0 : N.submatrix emb3_0 emb3_0 =
        !![lam + 1, 0, 0; 0, lam - 1, -(ε : ℂ); 0, 0, lam - 1] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [N, emb3_0, ex3A]
    have hblk1 : N.submatrix emb3_1 emb3_1 =
        !![lam - ((Real.sqrt 3 / 2 : ℝ) : ℂ), (-1 / 2 : ℂ);
           (1 / 2 : ℂ), lam - ((Real.sqrt 3 / 2 : ℝ) : ℂ)] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [N, emb3_1, ex3A] <;> norm_num
    have hblk2 : N.submatrix emb3_2 emb3_2 =
        !![lam - (1 / 2 : ℂ), -1, 0; 0, lam - (1 / 2 : ℂ), -1; 0, 0, lam - (1 / 2 : ℂ)] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [N, emb3_2, ex3A]
    rcases hlam with (h0 | h1) | h2
    · rw [hblk0, Matrix.det_fin_three] at h0
      simp only [Fin.isValue, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_fin_one, Matrix.cons_val_one, Matrix.cons_val] at h0
      have hfac : (lam + 1) * (lam - 1) ^ 2 = 0 := by linear_combination h0
      rcases mul_eq_zero.mp hfac with hm | hp
      · rw [add_eq_zero_iff_eq_neg.mp hm, norm_neg, norm_one]
      · rw [sub_eq_zero.mp (eq_zero_of_pow_eq_zero hp), norm_one]
    · rw [hblk1, Matrix.det_fin_two] at h1
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue] at h1
      have hsq : (lam - ((Real.sqrt 3 / 2 : ℝ) : ℂ)) ^ 2 =
          (((1 / 2 : ℝ) : ℂ) * Complex.I) ^ 2 := by
        rw [mul_pow, Complex.I_sq]
        push_cast at h1 ⊢
        linear_combination h1
      have hsub := sq_eq_sq_iff_eq_or_eq_neg.mp hsq
      have hre : lam.re = Real.sqrt 3 / 2 := by
        rcases hsub with h | h <;>
          have hr := congrArg Complex.re h <;>
          simp only [Complex.sub_re, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re,
            Complex.I_re, Complex.I_im, Complex.neg_re, mul_zero, mul_one] at hr <;>
          linarith
      have him_sq : lam.im ^ 2 = 1 / 4 := by
        rcases hsub with h | h <;>
          have hi := congrArg Complex.im h <;>
          simp only [Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_im,
            Complex.I_re, Complex.I_im, Complex.neg_im, mul_zero, mul_one] at hi
        · have : lam.im = 1 / 2 := by linarith
          rw [this]; norm_num
        · have : lam.im = -(1 / 2) := by linarith
          rw [this]; norm_num
      have hns : ‖lam‖ ^ 2 = 1 := by
        have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre]
        nlinarith
      nlinarith [norm_nonneg lam]
    · rw [hblk2, Matrix.det_fin_three] at h2
      simp only [Fin.isValue, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_fin_one, Matrix.cons_val_one, Matrix.cons_val] at h2
      have hpow : (lam - 1 / 2) ^ 3 = 0 := by linear_combination h2
      rw [sub_eq_zero.mp (eq_zero_of_pow_eq_zero hpow)]
      norm_num
  · have hmem1 : (1 : ℂ) ∈ spectrum ℂ (ex3A ε) := by
      refine Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mpr
        ⟨![0, 1, 0, 0, 0, 0, 0, 0], fun h0 ↦ one_ne_zero (congrFun h0 1), ?_⟩
      ext i
      fin_cases i <;> simp [ex3A, Matrix.mulVec, dotProduct, Fin.sum_univ_eight]
    simpa only [norm_one] using norm_le_spectralRadiusReal hmem1

/-- **Example 5.3** (`\label{ex3}`, `MaxSolDARE_1022_arxiv.tex` lines 1490–1576):
for every `ε : ℝ`, `(ex3A ε, ex3B ε)` is stabilizable via the `ε`-independent gain `ex3F`, `0` is
the unique positive semidefinite (almost stabilizing) DARE solution at `H = 0, R = 1` with
`ρ(T_0) = ρ(ex3A ε) = 1`, `afpiAlgTriple` at `H = 0` produces `H_k = 0` for all `r ≥ 2`, and at
`ε = 1` the matrix `ex3A 1` has a `2 × 2` Jordan block at eigenvalue `1`. -/
theorem ex3 (ε : ℝ) :
    (dareFeedbackMat (ex3A ε) (ex3B ε) ex3F).IsComplexSchurStable ∧
      Matrix.IsComplexStabilizable (ex3A ε) (ex3B ε) ∧
      IsAlmostStabilizingSol (ex3A ε) (ex3B ε) 1 0 0 ∧
      spectrum ℂ (dareClosedLoop (ex3A ε) (ex3B ε) 1 0) = spectrum ℂ (ex3A ε) ∧
      spectralRadiusReal (ex3A ε) = 1 ∧
      (∀ S ∈ dareSolSet (ex3A ε) (ex3B ε) 1 0, S.PosSemidef → S = 0) ∧
      (∀ r k : ℕ, 2 ≤ r → (afpiAlgTriple r ⟨ex3A ε, dareG (ex3B ε) 1, 0⟩ k).H = 0) ∧
      ((ex3A 1 - 1) ≠ 0 ∧
        ((ex3A 1 - 1) ^ 2) *ᵥ ![0, 0, 1, 0, 0, 0, 0, 0] = 0 ∧
        (ex3A 1 - 1) *ᵥ ![0, 0, 1, 0, 0, 0, 0, 0] ≠ 0) := by
  have hschur := ex3AF_schur ε
  have hstab : Matrix.IsComplexStabilizable (ex3A ε) (ex3B ε) :=
    Matrix.isComplexStabilizable_iff.mpr
      ⟨ex3F, dareFeedbackMat_def (ex3A ε) (ex3B ε) ex3F ▸ Matrix.isComplexSchurStable_iff.mp hschur⟩
  have hrho : spectralRadiusReal (ex3A ε) = 1 := ex3A_spectralRadiusReal ε
  have h0_sol : (0 : Matrix (Fin 8) (Fin 8) ℂ) ∈ dareSolSet (ex3A ε) (ex3B ε) 1 0 := by
    rw [mem_dareSolSet_iff]
    exact ⟨inDareDom_zero Matrix.PosDef.one _, by simp⟩
  have h0_cl : dareClosedLoop (ex3A ε) (ex3B ε) 1 0 = ex3A ε := dareClosedLoop_zero _ _ _
  have h0_almost : IsAlmostStabilizingSol (ex3A ε) (ex3B ε) 1 0 0 :=
    isAlmostStabilizingSol_iff.mpr ⟨h0_sol, by rw [h0_cl, hrho]⟩
  have huniq : ∀ X : Matrix (Fin 8) (Fin 8) ℂ,
      IsAlmostStabilizingSol (ex3A ε) (ex3B ε) 1 0 X → X = 0 := by
    obtain ⟨Xs, _, hXs_uniq⟩ :=
      (thm3p3_i_iff_iii Matrix.PosDef.one Matrix.PosSemidef.zero).mp hstab
    intro X hX
    exact (hXs_uniq X hX).trans (hXs_uniq 0 h0_almost).symm
  have hmax := (prop_positiveExtremal_comparison Matrix.PosDef.one Matrix.PosSemidef.zero
    huniq h0_almost).2.1
  have hS_uniq : ∀ S ∈ dareSolSet (ex3A ε) (ex3B ε) 1 0, S.PosSemidef → S = 0 := by
    intro S hS_sol hS_psd
    have hle : (0 - S).PosSemidef := hmax S hS_sol
    have hge : (S - 0).PosSemidef := by simpa only [sub_zero] using hS_psd
    exact posSemidef_sub_symm_eq_zero hge hle
  have hafpi_H : ∀ r k : ℕ, 2 ≤ r →
      (afpiAlgTriple r ⟨ex3A ε, dareG (ex3B ε) 1, 0⟩ k).H = 0 := by
    intro r k hr
    let X₀ : DareTriple (Fin 8) := ⟨ex3A ε, dareG (ex3B ε) 1, 0⟩
    have hX₀ : X₀.IsPsd :=
      DareTriple.isPsd_iff.mpr ⟨posSemidef_dareG _ Matrix.PosSemidef.one, Matrix.PosSemidef.zero⟩
    rw [afpiAlgTriple_eq_seqF hr hX₀ k, seqF_H_eq_dareFPI_zero hX₀]
    have hd0 : ∀ m : ℕ, dareFPI X₀.A X₀.G 0 0 m = 0 := fun m ↦ by
      induction m with
      | zero => simp
      | succ m ih => rw [dareFPI_succ, ih, dareMap_zero]
    exact hd0 _
  have hjordan : (ex3A 1 - 1) ≠ 0 ∧
      ((ex3A 1 - 1) ^ 2) *ᵥ ![0, 0, 1, 0, 0, 0, 0, 0] = 0 ∧
      (ex3A 1 - 1) *ᵥ ![0, 0, 1, 0, 0, 0, 0, 0] ≠ 0 := by
    let v : Fin 8 → ℂ := ![0, 0, 1, 0, 0, 0, 0, 0]
    have hAv : (ex3A 1 - 1) *ᵥ v = ![0, 1, 0, 0, 0, 0, 0, 0] := by
      ext i
      fin_cases i <;> simp [v, ex3A, Matrix.mulVec, dotProduct, Fin.sum_univ_eight]
    refine ⟨fun h0 ↦ ?_, ?_, ?_⟩
    · have h00 := congrFun (congrFun h0 0) 0
      simp [ex3A] at h00
      norm_num at h00
    · rw [sq, ← Matrix.mulVec_mulVec, hAv]
      ext i
      fin_cases i <;> simp [ex3A, Matrix.mulVec, dotProduct, Fin.sum_univ_eight]
    · intro h0
      have h1 := congrFun h0 1
      rw [hAv] at h1
      simp at h1
  refine ⟨hschur, hstab, h0_almost, by rw [h0_cl], hrho, hS_uniq, hafpi_H, hjordan⟩

end Example3

end Papers.arxiv_2111_08923
