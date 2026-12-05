module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Stefan Bilbao,
"Lyapunov Function for the Nonlinear Moog Voltage Controlled Filter",
arXiv:2104.04376 (v1), https://arxiv.org/abs/2104.04376.
Original paper copyright (c) 2021 Stefan Bilbao, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied.
See README.md. -/

public import Mathlib.Analysis.Matrix.PosDef
public import Papers.arxiv_2104_04376.LyapunovStability
public import Papers.arxiv_2104_04376.NonlinearLyapunov

import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Nonlinear Moog VCF: Spectral Analysis, Stability, Global Convergence, and Endpoint Repairs
(`arXiv:2104.04376v1`)

This module formalizes the second half of Section 3 of Stefan Bilbao, *Lyapunov Function for the
Nonlinear Moog Voltage Controlled Filter* (`arXiv:2104.04376v1`), establishing the symmetric matrix
`G(f)` in `Q_s = -I_4 + (d / 2) G(f)`, its exact characteristic polynomial and maximal eigenvalue
`\lambda_{G, \max}`, spectral equivalences for positive definiteness and semidefiniteness of `-Q_s`,
Bilbao's scaling choice `d(\alpha) = \max(1, \alpha)` across Cases I and II, Lyapunov stability on
`0 \le r \le 1`, global asymptotic stability on `0 \le r < 1`, LaSalle global convergence at the
upper resonance endpoint `r = 1`, zero-resonance stability and convergence at `r = 0` via the
triangular logarithmic-cosine Lyapunov function, endpoint disproofs at `r = 1`
(`\alpha = \sqrt{2}`), and concrete non-vacuity flow witnesses.

## Main declarations

- **Matrix `G(f)` and spectral characterization (`Q_s = -I_4 + (d / 2) G(f)`)**:
  `Papers.arxiv_2104_04376.nlF`, `Papers.arxiv_2104_04376.nlGMatrix`,
  `Papers.arxiv_2104_04376.lambdaGMax`, `Papers.arxiv_2104_04376.nlQSymmMatrix_eq`,
  `Papers.arxiv_2104_04376.isHermitian_nlGMatrix`,
  `Papers.arxiv_2104_04376.charpoly_nlGMatrix`,
  `Papers.arxiv_2104_04376.aeval_lambdaGMax_charpoly_nlGMatrix`,
  `Papers.arxiv_2104_04376.eigenvalues_nlGMatrix_le_lambdaGMax`,
  `Papers.arxiv_2104_04376.exists_eigenvalue_nlGMatrix_eq_lambdaGMax`,
  `Papers.arxiv_2104_04376.lambdaGMax_eq_sqrt_two_of_nonpos`,
  `Papers.arxiv_2104_04376.sqrt_two_lt_lambdaGMax_of_pos`,
  `Papers.arxiv_2104_04376.posDef_neg_nlQSymmMatrix_iff`,
  `Papers.arxiv_2104_04376.posSemidef_neg_nlQSymmMatrix_iff`.
- **Bilbao scaling, stability, and global convergence (`0 \le r \le 1`)**:
  `Papers.arxiv_2104_04376.bilbaoScale`, `Papers.arxiv_2104_04376.bilbaoCond_caseI`,
  `Papers.arxiv_2104_04376.bilbaoCond_caseII_strict`,
  `Papers.arxiv_2104_04376.bilbaoCond_le_of_le_sqrt_two`,
  `Papers.arxiv_2104_04376.moogLyapunov_isLyapunovC3Prime_of_lt_one`,
  `Papers.arxiv_2104_04376.moogLyapunov_isLyapunovC3_of_le_one`,
  `Papers.arxiv_2104_04376.moogVCF_lyapunovStable_of_pos_le_one`,
  `Papers.arxiv_2104_04376.isLyapunovStable_moogVCF_of_pos_le_one`,
  `Papers.arxiv_2104_04376.moogVCF_globallyAsymptoticallyStable_of_pos_lt_one`,
  `Papers.arxiv_2104_04376.isGloballyAsymptoticallyStableIn_moogVCF_of_pos_lt_one`,
  `Papers.arxiv_2104_04376.moogVCF_tendsto_zero_at_r_one`,
  `Papers.arxiv_2104_04376.isGloballyAsymptoticallyStableIn_moogVCF_at_r_one`,
  `Papers.arxiv_2104_04376.moogZeroLyapunov`,
  `Papers.arxiv_2104_04376.moogVCF_lyapunovStable_at_zero`,
  `Papers.arxiv_2104_04376.moogVCF_globallyAsymptoticallyStable_at_zero`,
  `Papers.arxiv_2104_04376.moogVCF_tendsto_zero_of_zero`,
  `Papers.arxiv_2104_04376.moogVCF_lyapunovStable_full_range`,
  `Papers.arxiv_2104_04376.isLyapunovStable_moogVCF_full_range`,
  `Papers.arxiv_2104_04376.isLocallyAsymptoticallyStable_moogVCF_of_nonneg_lt_one`,
  `Papers.arxiv_2104_04376.moogVCF_globallyAsymptoticallyStable_of_nonneg_lt_one`,
  `Papers.arxiv_2104_04376.isGloballyAsymptoticallyStableIn_moogVCF_of_nonneg_lt_one`,
  `Papers.arxiv_2104_04376.moogVCF_tendsto_zero_full_range`,
  `Papers.arxiv_2104_04376.moogVCF_globallyAsymptoticallyStable_full_range`,
  `Papers.arxiv_2104_04376.isGloballyAsymptoticallyStableIn_moogVCF_full_range`.
- **Endpoint disproofs at `r = 1` (`\alpha = \sqrt{2}`) and non-vacuity witnesses**:
  `Papers.arxiv_2104_04376.not_lambdaGMax_lt_two_div_at_sqrt_two`,
  `Papers.arxiv_2104_04376.not_exists_pos_lambdaGMax_lt_two_div_at_sqrt_two`,
  `Papers.arxiv_2104_04376.not_isLyapunovC3Prime_moogLyapunov_at_one`,
  `Papers.arxiv_2104_04376.moogVCFFlow_nonvacuity_witnesses`.

## Source correspondence

From `arxiv_techreport_vcf.tex` (Section 3.1, lines 204–243):
- Matrix `G`, parameter `f`, characteristic polynomial, `\lambda_{G, \max}`, and spectral
  characterization of `Q_s` (lines 204–219): `Papers.arxiv_2104_04376.nlF`,
  `Papers.arxiv_2104_04376.nlGMatrix`, `Papers.arxiv_2104_04376.lambdaGMax`,
  `Papers.arxiv_2104_04376.charpoly_nlGMatrix`,
  `Papers.arxiv_2104_04376.posDef_neg_nlQSymmMatrix_iff`.
- Condition `\eqref{cond}`, Cases I & II (`d = \max(1, \alpha)`), stability, and global convergence
  (lines 220–243): `Papers.arxiv_2104_04376.bilbaoScale`,
  `Papers.arxiv_2104_04376.bilbaoCond_caseI`,
  `Papers.arxiv_2104_04376.bilbaoCond_caseII_strict`,
  `Papers.arxiv_2104_04376.moogVCF_tendsto_zero_at_r_one`,
  `Papers.arxiv_2104_04376.moogVCF_tendsto_zero_full_range`.

## Formalization notes

In Section 3.1 (`\eqref{cond}`, lines 220–224; Case II, lines 229–234; and conclusion,
lines 236–243 of `arxiv_techreport_vcf.tex`, `arXiv:2104.04376v1`), the paper seeks
`\lambda_{G, \max} < 2 / d` for `0 < \alpha \le \sqrt{2}` (`0 < r \le 1`) to obtain strict descent
`(C3)'`. At the upper boundary `\alpha = \sqrt{2}` (`r = 1`), we have
`\lambda_{G, \max} = \sqrt{2} = 2 / d` (proven impossible to strengthen for any `d > 0` in
`Papers.arxiv_2104_04376.not_exists_pos_lambdaGMax_lt_two_div_at_sqrt_two`), and `(C3)'` fails on
the 1-dimensional zero-dissipation line `z_4 = 0`, `z_1 = z_3 = (\sqrt{2}/2) z_2` (spanned by
`(1, \sqrt{2}, 1, 0)^T`, witnessed in
`Papers.arxiv_2104_04376.not_isLyapunovC3Prime_moogLyapunov_at_one`). Global convergence and
global asymptotic stability at `r = 1` still hold via non-strict descent `(C3)` and LaSalle's
invariance principle (`Papers.arxiv_2104_04376.moogVCF_tendsto_zero_at_r_one`,
`Papers.arxiv_2104_04376.isGloballyAsymptoticallyStableIn_moogVCF_at_r_one`).
-/

public section

namespace Papers.arxiv_2104_04376

open Filter Matrix Metric Set Topology
open scoped ComplexOrder NNReal RealInnerProductSpace

/-! ### 1. Matrix `G` and Maximal Eigenvalue `\lambda_{G, \max}` -/

section MatrixGSpectrum

/-- Parameter `f = (2 / d) * (1 - g)` appearing in the `(4,4)` entry of `G`. -/
noncomputable def nlF (d g : ℝ) : ℝ :=
  (2 / d) * (1 - g)

/-- Definitional equation for `Papers.arxiv_2104_04376.nlF`. -/
theorem nlF_def (d g : ℝ) : nlF d g = (2 / d) * (1 - g) := by rfl

/-- Symmetric matrix `G(f)` in the decomposition `Q_s = -I_4 + (d / 2) G(f)`. -/
def nlGMatrix (f : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦ match i.1, j.1 with
    | 0, 1 => 1  | 0, 3 => -1
    | 1, 0 => 1  | 1, 2 => 1
    | 2, 1 => 1  | 2, 3 => 1
    | 3, 0 => -1 | 3, 2 => 1  | 3, 3 => f
    | _, _ => 0

/-- Definitional equation for `Papers.arxiv_2104_04376.nlGMatrix`. -/
theorem nlGMatrix_def (f : ℝ) :
    nlGMatrix f = Matrix.of fun i j ↦ match i.1, j.1 with
      | 0, 1 => 1  | 0, 3 => -1
      | 1, 0 => 1  | 1, 2 => 1
      | 2, 1 => 1  | 2, 3 => 1
      | 3, 0 => -1 | 3, 2 => 1  | 3, 3 => f
      | _, _ => 0 := by rfl

/-- Entrywise evaluation of `Papers.arxiv_2104_04376.nlGMatrix`. -/
@[simp, grind =]
theorem nlGMatrix_apply (f : ℝ) (i j : Fin 4) :
    nlGMatrix f i j = match i.1, j.1 with
      | 0, 1 => 1  | 0, 3 => -1
      | 1, 0 => 1  | 1, 2 => 1
      | 2, 1 => 1  | 2, 3 => 1
      | 3, 0 => -1 | 3, 2 => 1  | 3, 3 => f
      | _, _ => 0 := by rfl

/-- Maximal eigenvalue `\lambda_{G, \max} = \max(\sqrt{2}, (f + \sqrt{f^2 + 8}) / 2)`. -/
noncomputable def lambdaGMax (f : ℝ) : ℝ :=
  max (Real.sqrt 2) ((1 / 2 : ℝ) * (f + Real.sqrt (f ^ 2 + 8)))

/-- Definitional equation for `Papers.arxiv_2104_04376.lambdaGMax`. -/
theorem lambdaGMax_def (f : ℝ) :
    lambdaGMax f = max (Real.sqrt 2) ((1 / 2 : ℝ) * (f + Real.sqrt (f ^ 2 + 8))) := by rfl

private lemma nlGMatrix_eval (f : ℝ) :
    nlGMatrix f 0 0 = 0 ∧ nlGMatrix f 0 1 = 1 ∧ nlGMatrix f 0 2 = 0 ∧ nlGMatrix f 0 3 = -1 ∧
      nlGMatrix f 1 0 = 1 ∧ nlGMatrix f 1 1 = 0 ∧ nlGMatrix f 1 2 = 1 ∧ nlGMatrix f 1 3 = 0 ∧
      nlGMatrix f 2 0 = 0 ∧ nlGMatrix f 2 1 = 1 ∧ nlGMatrix f 2 2 = 0 ∧ nlGMatrix f 2 3 = 1 ∧
      nlGMatrix f 3 0 = -1 ∧ nlGMatrix f 3 1 = 0 ∧ nlGMatrix f 3 2 = 1 ∧ nlGMatrix f 3 3 = f := by
  repeat' first | rfl | constructor

/-- Decomposition `Q_s = -I_4 + (d / 2) • G(f)` for `d ≠ 0`. -/
theorem nlQSymmMatrix_eq {d : ℝ} (hd : d ≠ 0) (g : ℝ) :
    nlQSymmMatrix d g = -(1 : Matrix (Fin 4) (Fin 4) ℝ) + (d / 2) • nlGMatrix (nlF d g) := by
  ext i j
  rw [nlQSymmMatrix_def, nlF_def]
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.neg_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.transpose_apply,
      Matrix.one_apply, smul_eq_mul, one_div] <;>
    dsimp <;>
    simp only [nlQMatrix_eval, nlGMatrix_eval] <;>
    first | ring1 | (field_simp [hd]; ring)

/-- Symmetry (Hermiticity) of `Papers.arxiv_2104_04376.nlGMatrix f`. -/
theorem isHermitian_nlGMatrix (f : ℝ) : (nlGMatrix f).IsHermitian := by
  rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [nlGMatrix_def]

private lemma charmatrix_nlGMatrix_eval (f : ℝ) :
    (nlGMatrix f).charmatrix 0 0 = Polynomial.X ∧ (nlGMatrix f).charmatrix 0 1 = -1 ∧
      (nlGMatrix f).charmatrix 0 2 = 0 ∧ (nlGMatrix f).charmatrix 0 3 = 1 ∧
      (nlGMatrix f).charmatrix 1 0 = -1 ∧ (nlGMatrix f).charmatrix 1 1 = Polynomial.X ∧
      (nlGMatrix f).charmatrix 1 2 = -1 ∧ (nlGMatrix f).charmatrix 1 3 = 0 ∧
      (nlGMatrix f).charmatrix 2 0 = 0 ∧ (nlGMatrix f).charmatrix 2 1 = -1 ∧
      (nlGMatrix f).charmatrix 2 2 = Polynomial.X ∧ (nlGMatrix f).charmatrix 2 3 = -1 ∧
      (nlGMatrix f).charmatrix 3 0 = 1 ∧ (nlGMatrix f).charmatrix 3 1 = 0 ∧
      (nlGMatrix f).charmatrix 3 2 = -1 ∧
      (nlGMatrix f).charmatrix 3 3 = Polynomial.X - Polynomial.C f := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [nlGMatrix_def]

/-- Exact characteristic polynomial `(X^2 - 2) * (X^2 - C f * X - 2)` of
`Papers.arxiv_2104_04376.nlGMatrix f`. -/
theorem charpoly_nlGMatrix (f : ℝ) :
    (nlGMatrix f).charpoly =
      (Polynomial.X ^ 2 - 2) * (Polynomial.X ^ 2 - Polynomial.C f * Polynomial.X - 2) := by
  have h00 : Fin.succAbove (0 : Fin 4) 0 = 1 := by decide
  have h01 : Fin.succAbove (0 : Fin 4) 1 = 2 := by decide
  have h02 : Fin.succAbove (0 : Fin 4) 2 = 3 := by decide
  have h10 : Fin.succAbove (1 : Fin 4) 0 = 0 := by decide
  have h11 : Fin.succAbove (1 : Fin 4) 1 = 2 := by decide
  have h12 : Fin.succAbove (1 : Fin 4) 2 = 3 := by decide
  have h20 : Fin.succAbove (2 : Fin 4) 0 = 0 := by decide
  have h21 : Fin.succAbove (2 : Fin 4) 1 = 1 := by decide
  have h22 : Fin.succAbove (2 : Fin 4) 2 = 3 := by decide
  have h30 : Fin.succAbove (3 : Fin 4) 0 = 0 := by decide
  have h31 : Fin.succAbove (3 : Fin 4) 1 = 1 := by decide
  have h32 : Fin.succAbove (3 : Fin 4) 2 = 2 := by decide
  have hs2 : Fin.succ (2 : Fin 3) = 3 := rfl
  have hm1 : ((-1 : Polynomial ℝ) ^ (1 : ℕ)) = -1 := by norm_num
  have hm2 : ((-1 : Polynomial ℝ) ^ (2 : ℕ)) = 1 := by norm_num
  have hm3 : ((-1 : Polynomial ℝ) ^ (3 : ℕ)) = -1 := by norm_num
  rw [Matrix.charpoly, Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply,
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two, hs2,
    h00, h01, h02, h10, h11, h12, h20, h21, h22, h30, h31, h32,
    Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).val = 3 from rfl,
    pow_zero, hm1, hm2, hm3, charmatrix_nlGMatrix_eval]
  ring

/-- `Papers.arxiv_2104_04376.lambdaGMax f` is a root of
`(Papers.arxiv_2104_04376.nlGMatrix f).charpoly`. -/
theorem aeval_lambdaGMax_charpoly_nlGMatrix (f : ℝ) :
    Polynomial.aeval (lambdaGMax f) (nlGMatrix f).charpoly = 0 := by
  rw [charpoly_nlGMatrix, map_mul, mul_eq_zero, lambdaGMax_def]
  rcases le_total (Real.sqrt 2) ((1 / 2 : ℝ) * (f + Real.sqrt (f ^ 2 + 8))) with h | h
  · right
    rw [max_eq_right h]
    simp only [map_sub, map_pow, map_mul, Polynomial.aeval_X, Polynomial.aeval_C, map_ofNat,
      Algebra.algebraMap_self, RingHom.id_apply]
    have hsq : Real.sqrt (f ^ 2 + 8) ^ 2 = f ^ 2 + 8 := Real.sq_sqrt (by positivity)
    linarith [show ((1 / 2 : ℝ) * (f + Real.sqrt (f ^ 2 + 8))) ^ 2 -
        f * ((1 / 2 : ℝ) * (f + Real.sqrt (f ^ 2 + 8))) - 2 =
        (1 / 4 : ℝ) * (Real.sqrt (f ^ 2 + 8) ^ 2 - (f ^ 2 + 8)) by ring]
  · left
    rw [max_eq_left h]
    simp [Real.sq_sqrt zero_le_two]

/-- Every eigenvalue of `Papers.arxiv_2104_04376.nlGMatrix f` is bounded above by
`Papers.arxiv_2104_04376.lambdaGMax f`. -/
theorem eigenvalues_nlGMatrix_le_lambdaGMax (f : ℝ) (i : Fin 4) :
    (isHermitian_nlGMatrix f).eigenvalues i ≤ lambdaGMax f := by
  let μ := (isHermitian_nlGMatrix f).eigenvalues i
  have hroot : Polynomial.aeval μ (nlGMatrix f).charpoly = 0 := by
    have hev := congrArg (Polynomial.eval μ) (isHermitian_nlGMatrix f).charpoly_eq
    rw [Polynomial.eval_prod, Finset.prod_eq_zero (Finset.mem_univ i) (by simp [μ])] at hev
    simpa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] using hev
  rw [charpoly_nlGMatrix, map_mul, mul_eq_zero] at hroot
  rw [lambdaGMax_def]
  rcases hroot with h1 | h2
  · simp only [map_sub, map_pow, Polynomial.aeval_X, map_ofNat] at h1
    have hsq : μ ^ 2 = 2 := by linarith
    have habs : |μ| = Real.sqrt 2 := by rw [← Real.sqrt_sq_eq_abs, hsq]
    exact le_trans (le_abs_self μ) (habs.le.trans (le_max_left _ _))
  · simp only [map_sub, map_pow, map_mul, Polynomial.aeval_X, Polynomial.aeval_C, map_ofNat,
      Algebra.algebraMap_self, RingHom.id_apply] at h2
    have hsq_eq : (2 * μ - f) ^ 2 = f ^ 2 + 8 := by linarith
    have hle_sqrt : 2 * μ - f ≤ Real.sqrt (f ^ 2 + 8) :=
      (le_abs_self _).trans ((Real.sqrt_sq_eq_abs _).symm.trans (by rw [hsq_eq])).le
    have hle_plus : μ ≤ (1 / 2 : ℝ) * (f + Real.sqrt (f ^ 2 + 8)) := by linarith
    exact hle_plus.trans (le_max_right _ _)

/-- `Papers.arxiv_2104_04376.lambdaGMax f` is attained as an eigenvalue of
`Papers.arxiv_2104_04376.nlGMatrix f`. -/
theorem exists_eigenvalue_nlGMatrix_eq_lambdaGMax (f : ℝ) :
    ∃ i : Fin 4, (isHermitian_nlGMatrix f).eigenvalues i = lambdaGMax f := by
  have hroot := aeval_lambdaGMax_charpoly_nlGMatrix f
  rw [(isHermitian_nlGMatrix f).charpoly_eq] at hroot
  simp only [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, Polynomial.map_prod,
    Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, Polynomial.eval_prod,
    Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, Finset.prod_eq_zero_iff,
    Finset.mem_univ, true_and] at hroot
  obtain ⟨i, hi⟩ := hroot
  exact ⟨i, (sub_eq_zero.mp hi).symm⟩

/-- For `f ≤ 0`, `Papers.arxiv_2104_04376.lambdaGMax f = Real.sqrt 2`. -/
theorem lambdaGMax_eq_sqrt_two_of_nonpos {f : ℝ} (hf : f ≤ 0) :
    lambdaGMax f = Real.sqrt 2 := by
  rw [lambdaGMax_def, max_eq_left]
  have hnonneg : 0 ≤ 2 * Real.sqrt 2 - f := by linarith [Real.sqrt_nonneg 2]
  have hsq : f ^ 2 + 8 ≤ (2 * Real.sqrt 2 - f) ^ 2 := by
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
    nlinarith [Real.sqrt_nonneg 2]
  have hrt : Real.sqrt (f ^ 2 + 8) ≤ 2 * Real.sqrt 2 - f :=
    (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq hnonneg)
  linarith

/-- For `0 < f`, `Real.sqrt 2 < Papers.arxiv_2104_04376.lambdaGMax f`. -/
theorem sqrt_two_lt_lambdaGMax_of_pos {f : ℝ} (hf : 0 < f) :
    Real.sqrt 2 < lambdaGMax f := by
  rw [lambdaGMax_def, lt_max_iff]
  right
  by_cases h2 : 2 * Real.sqrt 2 ≤ f
  · have hrt : 0 < Real.sqrt (f ^ 2 + 8) := Real.sqrt_pos.mpr (by positivity)
    linarith
  · have hpos : 0 < 2 * Real.sqrt 2 - f := by linarith
    have hsq : (2 * Real.sqrt 2 - f) ^ 2 < f ^ 2 + 8 := by
      have h2sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
      have hrt2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
      nlinarith
    have hrt : 2 * Real.sqrt 2 - f < Real.sqrt (f ^ 2 + 8) := by
      rw [← Real.sqrt_sq hpos.le]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq
    linarith

private lemma neg_nlQSymmMatrix_spectral {d : ℝ} (hd : d ≠ 0) (g : ℝ) :
    -nlQSymmMatrix d g =
      Unitary.conjStarAlgAut ℝ (Matrix (Fin 4) (Fin 4) ℝ)
        (isHermitian_nlGMatrix (nlF d g)).eigenvectorUnitary
        (Matrix.diagonal fun i ↦
          1 - (d / 2) * (isHermitian_nlGMatrix (nlF d g)).eigenvalues i) := by
  let hG := isHermitian_nlGMatrix (nlF d g)
  have hdiag : Matrix.diagonal (fun i : Fin 4 ↦ 1 - (d / 2) * hG.eigenvalues i) =
      (1 : Matrix (Fin 4) (Fin 4) ℝ) - (d / 2) • Matrix.diagonal hG.eigenvalues := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  rw [nlQSymmMatrix_eq hd, neg_add, neg_neg, hdiag, map_sub, map_one, map_smul]
  have hspec : nlGMatrix (nlF d g) =
      Unitary.conjStarAlgAut ℝ (Matrix (Fin 4) (Fin 4) ℝ) hG.eigenvectorUnitary
        (Matrix.diagonal hG.eigenvalues) := by
    simpa [RCLike.ofReal_real_eq_id] using hG.spectral_theorem
  rw [← hspec]
  abel

/-- Exact spectral characterization of positive definiteness of `-Q_s`:
`(-nlQSymmMatrix d g).PosDef ↔ lambdaGMax (nlF d g) < 2 / d` for `0 < d`. -/
theorem posDef_neg_nlQSymmMatrix_iff {d : ℝ} (hd : 0 < d) (g : ℝ) :
    (-nlQSymmMatrix d g).PosDef ↔ lambdaGMax (nlF d g) < 2 / d := by
  let hG := isHermitian_nlGMatrix (nlF d g)
  rw [neg_nlQSymmMatrix_spectral hd.ne' g, Unitary.conjStarAlgAut_apply]
  rw [Unitary.isUnit_coe.posDef_star_right_conjugate_iff, Matrix.posDef_diagonal_iff]
  constructor
  · intro h
    obtain ⟨i, hi⟩ := exists_eigenvalue_nlGMatrix_eq_lambdaGMax (nlF d g)
    rw [← hi, lt_div_iff₀ hd]
    linarith [h i]
  · intro h i
    have hlt : hG.eigenvalues i < 2 / d :=
      (eigenvalues_nlGMatrix_le_lambdaGMax (nlF d g) i).trans_lt h
    rw [lt_div_iff₀ hd] at hlt
    linarith

/-- Exact spectral characterization of positive semidefiniteness of `-Q_s`:
`(-nlQSymmMatrix d g).PosSemidef ↔ lambdaGMax (nlF d g) ≤ 2 / d` for `0 < d`. -/
theorem posSemidef_neg_nlQSymmMatrix_iff {d : ℝ} (hd : 0 < d) (g : ℝ) :
    (-nlQSymmMatrix d g).PosSemidef ↔ lambdaGMax (nlF d g) ≤ 2 / d := by
  let hG := isHermitian_nlGMatrix (nlF d g)
  rw [neg_nlQSymmMatrix_spectral hd.ne' g, Unitary.conjStarAlgAut_apply]
  rw [Unitary.isUnit_coe.posSemidef_star_right_conjugate_iff, Matrix.posSemidef_diagonal_iff]
  constructor
  · intro h
    obtain ⟨i, hi⟩ := exists_eigenvalue_nlGMatrix_eq_lambdaGMax (nlF d g)
    rw [← hi, le_div_iff₀ hd]
    linarith [h i]
  · intro h i
    have hle : hG.eigenvalues i ≤ 2 / d :=
      (eigenvalues_nlGMatrix_le_lambdaGMax (nlF d g) i).trans h
    rw [le_div_iff₀ hd] at hle
    linarith

end MatrixGSpectrum

/-! ### 2. Bilbao Scaling `d = max(1, α)`, Cases I & II, Stability, and Global Convergence -/

section StabilityAndConvergence

/-- Bilbao's scaling choice `d(α) = max 1 α`. -/
def bilbaoScale (α : ℝ) : ℝ :=
  max 1 α

/-- Definitional equation for `Papers.arxiv_2104_04376.bilbaoScale`. -/
theorem bilbaoScale_def (α : ℝ) : bilbaoScale α = max 1 α := by rfl

private lemma bilbaoScale_pos (α : ℝ) : 0 < bilbaoScale α :=
  zero_lt_one.trans_le (by rw [bilbaoScale_def]; exact le_max_left 1 α)

/-- Case I (`0 < α ≤ 1`): `d = 1`, `g ≥ 1`, `f ≤ 0`, and `\lambda_{G, max} = \sqrt{2} < 2 = 2/d`. -/
theorem bilbaoCond_caseI {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (w4 : ℝ) :
    lambdaGMax (nlF (bilbaoScale α) (nlG α (bilbaoScale α) w4)) < 2 / bilbaoScale α := by
  rw [bilbaoScale_def, max_eq_left hα1]
  have hg : 1 ≤ nlG α 1 w4 := by simpa using (nlG_bounds_of_le_one hα0 hα1 zero_lt_one w4).1
  have hf : nlF 1 (nlG α 1 w4) ≤ 0 := by rw [nlF_def]; linarith
  rw [lambdaGMax_eq_sqrt_two_of_nonpos hf, div_one, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

private lemma bilbaoCond_gt_one {α : ℝ} (hα1 : 1 < α) (w4 : ℝ) :
    lambdaGMax (nlF α (nlG α α w4)) = Real.sqrt 2 := by
  have hα0 : 0 < α := zero_lt_one.trans hα1
  have hg : 1 ≤ nlG α α w4 := by
    simpa [div_self (pow_ne_zero 4 hα0.ne')] using (nlG_bounds_of_one_le hα1.le hα0 w4).1
  have hf : nlF α (nlG α α w4) ≤ 0 := by
    rw [nlF_def]
    exact mul_nonpos_of_nonneg_of_nonpos (div_nonneg zero_le_two hα0.le) (sub_nonpos.mpr hg)
  exact lambdaGMax_eq_sqrt_two_of_nonpos hf

/-- Strict Case II (`1 < α < \sqrt{2}`): `d = α`, `g ≥ 1`, `f ≤ 0`, and
`\lambda_{G, max} = \sqrt{2} < 2/\alpha = 2/d`. -/
theorem bilbaoCond_caseII_strict {α : ℝ} (hα1 : 1 < α) (hα2 : α < Real.sqrt 2) (w4 : ℝ) :
    lambdaGMax (nlF (bilbaoScale α) (nlG α (bilbaoScale α) w4)) < 2 / bilbaoScale α := by
  have hα0 : 0 < α := zero_lt_one.trans hα1
  rw [bilbaoScale_def, max_eq_right hα1.le, bilbaoCond_gt_one hα1 w4, lt_div_iff₀ hα0]
  have hsq : Real.sqrt 2 * α < Real.sqrt 2 * Real.sqrt 2 :=
    mul_lt_mul_of_pos_left hα2 (Real.sqrt_pos.mpr two_pos)
  rwa [← sq, Real.sq_sqrt zero_le_two] at hsq

/-- Non-strict bound `\lambda_{G, max} ≤ 2 / d` across the entire positive range `0 < α ≤ \sqrt{2}`.
-/
theorem bilbaoCond_le_of_le_sqrt_two {α : ℝ} (hα0 : 0 < α) (hα2 : α ≤ Real.sqrt 2) (w4 : ℝ) :
    lambdaGMax (nlF (bilbaoScale α) (nlG α (bilbaoScale α) w4)) ≤ 2 / bilbaoScale α := by
  rcases le_or_gt α 1 with hα1 | hα1
  · exact (bilbaoCond_caseI hα0 hα1 w4).le
  · rw [bilbaoScale_def, max_eq_right hα1.le, bilbaoCond_gt_one hα1 w4, le_div_iff₀ hα0]
    have hsq : Real.sqrt 2 * α ≤ Real.sqrt 2 * Real.sqrt 2 :=
      mul_le_mul_of_nonneg_left hα2 (Real.sqrt_nonneg 2)
    rwa [← sq, Real.sq_sqrt zero_le_two] at hsq

/-- All four Lyapunov conditions `(C1)`, `(C2)`, `(C3)'`, and `(C4)` hold for `0 < ω₀` and
`0 < r < 1`. -/
theorem moogLyapunov_isLyapunovC3Prime_of_lt_one {ω₀ r : ℝ}
    (hω₀ : 0 < ω₀) (hr0 : 0 < r) (hr1 : r < 1) :
    let V := moogLyapunov (moogAlpha r) (bilbaoScale (moogAlpha r))
    IsLyapunovC1 V ∧ IsLyapunovC2 V ∧ IsLyapunovC3Prime (moogVCF ω₀ r) V ∧ IsLyapunovC4 V := by
  intro V
  have hα_pos : 0 < moogAlpha r := moogAlpha_pos hr0
  have hα_lt : moogAlpha r < Real.sqrt 2 := (moogAlpha_lt_sqrt_two_iff hr0.le).2 hr1
  have hd_pos : 0 < bilbaoScale (moogAlpha r) := bilbaoScale_pos _
  refine ⟨moogLyapunov_isLyapunovC1 _ _, moogLyapunov_isLyapunovC2 hα_pos hd_pos, ?_,
    moogLyapunov_isLyapunovC4 hα_pos hd_pos⟩
  rw [isLyapunovC3Prime_iff]
  intro x hx
  rw [moogVCF_def, fderiv_moogLyapunov_apply hα_pos.ne' hd_pos.ne' ω₀ x]
  let w := (nlScaleMatrix (bilbaoScale (moogAlpha r))).toEuclideanLin x
  let z := nlZVec (moogAlpha r) (bilbaoScale (moogAlpha r)) w
  have hw0 : w ≠ 0 := fun hw ↦ hx ((nlScaleMatrix_toEuclideanLin_eq_zero_iff hd_pos.ne' x).mp hw)
  have hz0 : z ≠ 0 := fun hz ↦ hw0 ((nlZVec_eq_zero_iff hα_pos.ne' hd_pos.ne' w).mp hz)
  have hcond := (le_or_gt (moogAlpha r) 1).elim
    (fun h1 ↦ bilbaoCond_caseI hα_pos h1 (w 3))
    (fun h1 ↦ bilbaoCond_caseII_strict h1 hα_lt (w 3))
  have hpd := (posDef_neg_nlQSymmMatrix_iff hd_pos
    (nlG (moogAlpha r) (bilbaoScale (moogAlpha r)) (w 3))).2 hcond
  have hpos : 0 < z ⬝ᵥ ((-nlQSymmMatrix (bilbaoScale (moogAlpha r))
      (nlG (moogAlpha r) (bilbaoScale (moogAlpha r)) (w 3))) *ᵥ z) := by
    simpa only [star_trivial] using hpd.dotProduct_mulVec_pos hz0
  have hneg : z ⬝ᵥ (nlQSymmMatrix (bilbaoScale (moogAlpha r))
      (nlG (moogAlpha r) (bilbaoScale (moogAlpha r)) (w 3)) *ᵥ z) < 0 := by
    simpa [Matrix.neg_mulVec, dotProduct_neg] using neg_lt_zero.mpr hpos
  exact mul_neg_of_pos_of_neg hω₀ hneg

/-- All four non-strict Lyapunov conditions `(C1)`, `(C2)`, `(C3)`, and `(C4)` hold for `0 < ω₀`
and `0 < r ≤ 1`. -/
theorem moogLyapunov_isLyapunovC3_of_le_one {ω₀ r : ℝ}
    (hω₀ : 0 < ω₀) (hr0 : 0 < r) (hr1 : r ≤ 1) :
    let V := moogLyapunov (moogAlpha r) (bilbaoScale (moogAlpha r))
    IsLyapunovC1 V ∧ IsLyapunovC2 V ∧ IsLyapunovC3 (moogVCF ω₀ r) V ∧ IsLyapunovC4 V := by
  intro V
  have hα_pos : 0 < moogAlpha r := moogAlpha_pos hr0
  have hα_le : moogAlpha r ≤ Real.sqrt 2 := (moogAlpha_le_sqrt_two_iff hr0.le).2 hr1
  have hd_pos : 0 < bilbaoScale (moogAlpha r) := bilbaoScale_pos _
  refine ⟨moogLyapunov_isLyapunovC1 _ _, moogLyapunov_isLyapunovC2 hα_pos hd_pos, ?_,
    moogLyapunov_isLyapunovC4 hα_pos hd_pos⟩
  rw [isLyapunovC3_iff]
  intro x _
  rw [moogVCF_def, fderiv_moogLyapunov_apply hα_pos.ne' hd_pos.ne' ω₀ x]
  let w := (nlScaleMatrix (bilbaoScale (moogAlpha r))).toEuclideanLin x
  let z := nlZVec (moogAlpha r) (bilbaoScale (moogAlpha r)) w
  have hpsd := (posSemidef_neg_nlQSymmMatrix_iff hd_pos
    (nlG (moogAlpha r) (bilbaoScale (moogAlpha r)) (w 3))).2
    (bilbaoCond_le_of_le_sqrt_two hα_pos hα_le (w 3))
  have hnn : 0 ≤ z ⬝ᵥ ((-nlQSymmMatrix (bilbaoScale (moogAlpha r))
      (nlG (moogAlpha r) (bilbaoScale (moogAlpha r)) (w 3))) *ᵥ z) := by
    simpa only [star_trivial] using hpsd.dotProduct_mulVec_nonneg z
  have hnp : z ⬝ᵥ (nlQSymmMatrix (bilbaoScale (moogAlpha r))
      (nlG (moogAlpha r) (bilbaoScale (moogAlpha r)) (w 3)) *ᵥ z) ≤ 0 := by
    simpa [Matrix.neg_mulVec, dotProduct_neg] using neg_nonpos.mpr hnn
  exact mul_nonpos_of_nonneg_of_nonpos hω₀.le hnp

/-- **Lyapunov stability** of the nonlinear Moog VCF at `0` for all `0 < ω₀` and `0 < r ≤ 1`. -/
theorem moogVCF_lyapunovStable_of_pos_le_one {ω₀ r : ℝ}
    (hω₀ : 0 < ω₀) (hr0 : 0 < r) (hr1 : r ≤ 1) :
    ∀ ε > 0, ∃ δ > 0, ∀ x : ℝ → EuclideanSpace ℝ (Fin 4),
      (∀ t ≥ 0, HasDerivAt x (moogVCF ω₀ r (x t)) t) → ‖x 0‖ < δ → ∀ t ≥ 0, ‖x t‖ < ε := by
  obtain ⟨hC1, hC2, hC3, _⟩ := moogLyapunov_isLyapunovC3_of_le_one hω₀ hr0 hr1
  have hcd := contDiff_moogLyapunov (n := 1) (moogAlpha r) (bilbaoScale (moogAlpha r))
  exact lyapunovStable_of_isLyapunov hcd.continuous (hcd.differentiable one_ne_zero)
    hC1 hC2 (moogVCF_zero ω₀ r) hC3

/-- **Lyapunov stability (canonical `ODE.IsLyapunovStable` form)** of the nonlinear Moog VCF at
`0` for all `0 < ω₀` and `0 < r ≤ 1`. -/
theorem isLyapunovStable_moogVCF_of_pos_le_one {ω₀ r : ℝ}
    (hω₀ : 0 < ω₀) (hr0 : 0 < r) (hr1 : r ≤ 1) :
    ODE.IsLyapunovStable (moogVCF ω₀ r) 0 := by
  obtain ⟨hC1, hC2, hC3, _⟩ := moogLyapunov_isLyapunovC3_of_le_one hω₀ hr0 hr1
  have hcd := contDiff_moogLyapunov (n := 1) (moogAlpha r) (bilbaoScale (moogAlpha r))
  exact isLyapunovStable_of_isLyapunov hcd.continuous (hcd.differentiable one_ne_zero)
    hC1 hC2 (moogVCF_zero ω₀ r) hC3

/-- **Global asymptotic stability** of the nonlinear Moog VCF at `0` for all `0 < ω₀` and
`0 < r < 1`. -/
theorem moogVCF_globallyAsymptoticallyStable_of_pos_lt_one {ω₀ r : ℝ}
    (hω₀ : 0 < ω₀) (hr0 : 0 < r) (hr1 : r < 1) :
    (∀ ε > 0, ∃ δ > 0, ∀ x : ℝ → EuclideanSpace ℝ (Fin 4),
      (∀ t ≥ 0, HasDerivAt x (moogVCF ω₀ r (x t)) t) → ‖x 0‖ < δ → ∀ t ≥ 0, ‖x t‖ < ε) ∧
    (∀ x : ℝ → EuclideanSpace ℝ (Fin 4),
      (∀ t ≥ 0, HasDerivAt x (moogVCF ω₀ r (x t)) t) → Tendsto x atTop (𝓝 0)) := by
  obtain ⟨hC1, hC2, hC3p, hC4⟩ := moogLyapunov_isLyapunovC3Prime_of_lt_one hω₀ hr0 hr1
  exact globallyAsymptoticallyStable_of_isLyapunovC3Prime (continuous_moogVCF ω₀ r)
    (contDiff_moogLyapunov (moogAlpha r) (bilbaoScale (moogAlpha r))) hC1 hC2
    (moogVCF_zero ω₀ r) hC3p hC4

/-- **Global asymptotic stability (canonical `ODE.IsGloballyAsymptoticallyStableIn` form)** of
the nonlinear Moog VCF at `0` in `Set.univ` for all `0 < ω₀` and `0 < r < 1`. -/
theorem isGloballyAsymptoticallyStableIn_moogVCF_of_pos_lt_one {ω₀ r : ℝ}
    (hω₀ : 0 < ω₀) (hr0 : 0 < r) (hr1 : r < 1) :
    ODE.IsGloballyAsymptoticallyStableIn (moogVCF ω₀ r) Set.univ 0 := by
  obtain ⟨hC1, hC2, hC3p, hC4⟩ := moogLyapunov_isLyapunovC3Prime_of_lt_one hω₀ hr0 hr1
  exact isGloballyAsymptoticallyStableIn_univ_of_isLyapunovC3Prime
    (lipschitzWith_moogVCF ω₀ r).locallyLipschitz.locallyLipschitzOn
    (contDiff_moogLyapunov (moogAlpha r) (bilbaoScale (moogAlpha r))) hC1 hC2
    (moogVCF_zero ω₀ r) hC3p hC4

private lemma dotProduct_neg_nlQSymmMatrix_sqrt_two (g : ℝ) (v : Fin 4 → ℝ) :
    v ⬝ᵥ (-nlQSymmMatrix (Real.sqrt 2) g *ᵥ v) =
      (v 0 - (Real.sqrt 2 / 2) * v 1 + (Real.sqrt 2 / 2) * v 3) ^ 2 +
        (v 2 - (Real.sqrt 2 / 2) * v 1 - (Real.sqrt 2 / 2) * v 3) ^ 2 +
        (g - 1) * v 3 ^ 2 := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  simp only [nlQSymmMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
    Matrix.neg_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply,
    nlQMatrix_eval, smul_eq_mul]
  linear_combination -(1 / 2 : ℝ) * v 1 ^ 2 * hsq - (1 / 2 : ℝ) * v 3 ^ 2 * hsq

private lemma bilbaoScale_sqrt_two : bilbaoScale (Real.sqrt 2) = Real.sqrt 2 := by
  rw [bilbaoScale_def, max_eq_right (Real.one_le_sqrt.mpr (by norm_num))]

private lemma eq_zero_of_moogVCF_r_one_invariant {ω₀ : ℝ} (hω₀ : 0 < ω₀)
    {z : ℝ → EuclideanSpace ℝ (Fin 4)}
    (hz_deriv : ∀ t ≥ 0, HasDerivAt z (moogVCF ω₀ 1 (z t)) t)
    (hz_diss : ∀ t ≥ 0,
      (fderiv ℝ (moogLyapunov (moogAlpha 1) (bilbaoScale (moogAlpha 1))) (z t))
        (moogVCF ω₀ 1 (z t)) = 0) :
    ∀ t ≥ 0, z t = 0 := by
  intro t ht
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  have hsqrt2_gt1 : 1 < Real.sqrt 2 := Real.sqrt_one ▸ Real.sqrt_lt_sqrt zero_le_one one_lt_two
  have hq0 : ∀ s ≥ 0,
      nlZVec (Real.sqrt 2) (Real.sqrt 2) ((nlScaleMatrix (Real.sqrt 2)).toEuclideanLin (z s)) ⬝ᵥ
        (-nlQSymmMatrix (Real.sqrt 2)
          (nlG (Real.sqrt 2) (Real.sqrt 2)
            (((nlScaleMatrix (Real.sqrt 2)).toEuclideanLin (z s)) 3)) *ᵥ
          nlZVec (Real.sqrt 2) (Real.sqrt 2)
            ((nlScaleMatrix (Real.sqrt 2)).toEuclideanLin (z s))) = 0 := fun s hs ↦ by
    have hfd := hz_diss s hs
    rw [moogAlpha_one, bilbaoScale_sqrt_two, moogVCF_def, moogAlpha_one,
      fderiv_moogLyapunov_apply hsqrt2_pos.ne' hsqrt2_pos.ne' ω₀ (z s)] at hfd
    have hmul0 := (mul_eq_zero.mp hfd).resolve_left hω₀.ne'
    simpa [Matrix.neg_mulVec, dotProduct_neg] using neg_eq_zero.mpr hmul0
  have hw3_zero : ∀ s ≥ 0,
      ((nlScaleMatrix (Real.sqrt 2)).toEuclideanLin (z s)) 3 = 0 := fun s hs ↦ by
    by_contra hw3
    let w := (nlScaleMatrix (Real.sqrt 2)).toEuclideanLin (z s)
    let v := nlZVec (Real.sqrt 2) (Real.sqrt 2) w
    let g := nlG (Real.sqrt 2) (Real.sqrt 2) (w 3)
    have hsum := dotProduct_neg_nlQSymmMatrix_sqrt_two g v
    rw [hq0 s hs] at hsum
    have hg_gt : 1 < g := by
      have hgt := nlG_strict_gt_one_of_one_lt_of_ne_zero hsqrt2_gt1 hsqrt2_pos hw3
      simpa [g, w, div_self (pow_ne_zero 4 hsqrt2_pos.ne')] using hgt
    have hv3_ne : v 3 ≠ 0 := by
      dsimp [v]
      rw [nlZVec_three, one_div]
      refine mul_ne_zero (inv_ne_zero hsqrt2_pos.ne') ?_
      rw [ne_eq, tanh_eq_zero_iff]
      exact div_ne_zero (mul_ne_zero (pow_ne_zero 4 hsqrt2_pos.ne') hw3)
        (pow_ne_zero 3 hsqrt2_pos.ne')
    have hsq0 : 0 ≤ (v 0 - (Real.sqrt 2 / 2) * v 1 + (Real.sqrt 2 / 2) * v 3) ^ 2 := sq_nonneg _
    have hsq1 : 0 ≤ (v 2 - (Real.sqrt 2 / 2) * v 1 - (Real.sqrt 2 / 2) * v 3) ^ 2 := sq_nonneg _
    have hterm3 : 0 < (g - 1) * v 3 ^ 2 :=
      mul_pos (sub_pos.mpr hg_gt) (sq_pos_iff.mpr hv3_ne)
    linarith
  have hz3_zero : ∀ s ≥ 0, z s 3 = 0 := fun s hs ↦ by
    have h := hw3_zero s hs
    rw [nlScaleMatrix_toEuclideanLin_three] at h
    exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero 3 hsqrt2_pos.ne')
  have hz2_pos_zero : ∀ s > 0, z s 2 = 0 := fun s hs ↦ by
    have hev : (fun r ↦ z r 3) =ᶠ[𝓝 s] fun _ ↦ (0 : ℝ) :=
      Eventually.mono (Ioi_mem_nhds hs) fun r hr ↦ hz3_zero r hr.le
    have hdz0 : HasDerivAt (fun r ↦ z r 3) 0 s :=
      (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq hev
    have hdz1 : HasDerivAt (fun r ↦ z r 3) (moogVCF ω₀ 1 (z s) 3) s := by
      simpa [Function.comp_def] using
        (EuclideanSpace.proj (𝕜 := ℝ) 3).hasFDerivAt.comp_hasDerivAt s (hz_deriv s hs.le)
    have heq := hdz0.unique hdz1
    rw [moogVCF_apply_three, hz3_zero s hs.le, Real.tanh_zero, neg_zero, zero_add,
      eq_comm, mul_eq_zero] at heq
    exact tanh_eq_zero_iff.mp (heq.resolve_left hω₀.ne')
  have hz2_zero : ∀ s ≥ 0, z s 2 = 0 := fun s hs ↦ by
    rcases hs.eq_or_lt with rfl | hs_pos
    · have hcont : ContinuousAt (fun r ↦ z r 2) 0 :=
        ((EuclideanSpace.proj (𝕜 := ℝ) 2).continuous.continuousAt).comp
          (hz_deriv 0 le_rfl).continuousAt
      exact tendsto_nhds_unique (hcont.tendsto.mono_left nhdsWithin_le_nhds)
        (tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall (s := Set.Ioi 0)
          fun r hr ↦ (hz2_pos_zero r hr).symm))
    · exact hz2_pos_zero s hs_pos
  let w := (nlScaleMatrix (Real.sqrt 2)).toEuclideanLin (z t)
  let v := nlZVec (Real.sqrt 2) (Real.sqrt 2) w
  have hv3 : v 3 = 0 := by simp [v, w, hw3_zero t ht]
  have hv2 : v 2 = 0 := by
    have hw2 : w 2 = 0 := by simp [w, hz2_zero t ht]
    simp [v, hw2]
  have hsum := dotProduct_neg_nlQSymmMatrix_sqrt_two (nlG (Real.sqrt 2) (Real.sqrt 2) (w 3)) v
  rw [hq0 t ht, hv3, hv2] at hsum
  simp only [mul_zero, add_zero, zero_sub, sub_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow] at hsum
  have hv1 : v 1 = 0 := by
    have hsq : (-(Real.sqrt 2 / 2 * v 1)) ^ 2 = 0 := by
      nlinarith [sq_nonneg (v 0 - (Real.sqrt 2 / 2) * v 1)]
    have h1 : -(Real.sqrt 2 / 2 * v 1) = 0 := sq_eq_zero_iff.mp hsq
    exact (mul_eq_zero.mp (neg_eq_zero.mp h1)).resolve_left (by positivity)
  have hv0 : v 0 = 0 := by
    have hsq : (v 0 - (Real.sqrt 2 / 2) * v 1) ^ 2 = 0 := by
      nlinarith [sq_nonneg (-(Real.sqrt 2 / 2 * v 1))]
    have h0 := sq_eq_zero_iff.mp hsq
    rwa [hv1, mul_zero, sub_zero] at h0
  have hv_zero : v = 0 := by
    ext i
    fin_cases i <;> assumption
  have hw_zero : w = 0 := (nlZVec_eq_zero_iff hsqrt2_pos.ne' hsqrt2_pos.ne' w).mp hv_zero
  exact (nlScaleMatrix_toEuclideanLin_eq_zero_iff hsqrt2_pos.ne' (z t)).mp hw_zero

/-- **Global convergence at the upper resonance endpoint `r = 1`** via LaSalle's invariance
principle (`Papers.arxiv_2104_04376.tendsto_zero_of_isLyapunovC3_lasalle`). -/
theorem moogVCF_tendsto_zero_at_r_one {ω₀ : ℝ} (hω₀ : 0 < ω₀)
    (x : ℝ → EuclideanSpace ℝ (Fin 4))
    (hx : ∀ t ≥ 0, HasDerivAt x (moogVCF ω₀ 1 (x t)) t) :
    Tendsto x atTop (𝓝 0) := by
  obtain ⟨_, _, hC3, hC4⟩ := moogLyapunov_isLyapunovC3_of_le_one hω₀ zero_lt_one le_rfl
  exact tendsto_zero_of_isLyapunovC3_lasalle (continuous_moogVCF ω₀ 1)
    (contDiff_moogLyapunov (moogAlpha 1) (bilbaoScale (moogAlpha 1)))
    (moogVCF_zero ω₀ 1) hC3 hC4 hx fun z hz_deriv hz_in ↦
      eq_zero_of_moogVCF_r_one_invariant hω₀ hz_deriv fun s hs ↦ (hz_in s hs).2

/-- **Global asymptotic stability at the upper resonance endpoint `r = 1` (canonical
`ODE.IsGloballyAsymptoticallyStableIn` form)** via LaSalle's invariance principle. -/
theorem isGloballyAsymptoticallyStableIn_moogVCF_at_r_one {ω₀ : ℝ} (hω₀ : 0 < ω₀) :
    ODE.IsGloballyAsymptoticallyStableIn (moogVCF ω₀ 1) Set.univ 0 := by
  obtain ⟨hC1, hC2, hC3, hC4⟩ := moogLyapunov_isLyapunovC3_of_le_one hω₀ zero_lt_one le_rfl
  exact isGloballyAsymptoticallyStableIn_univ_of_isLyapunovC3_lasalle (continuous_moogVCF ω₀ 1)
    (contDiff_moogLyapunov (moogAlpha 1) (bilbaoScale (moogAlpha 1)))
    hC1 hC2 (moogVCF_zero ω₀ 1) hC3 hC4 fun z hz_deriv hz_in ↦
      eq_zero_of_moogVCF_r_one_invariant hω₀ hz_deriv fun s hs ↦ (hz_in s hs).2

/-- Triangular Lyapunov function `ln(cosh x_0) + (1/2) ln(cosh x_1) + (1/4) ln(cosh x_2) +
(1/8) ln(cosh x_3)` tailored to the zero-feedback Moog VCF (`r = 0`). -/
noncomputable def moogZeroLyapunov (x : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  Real.log (Real.cosh (x 0)) +
    (1 / 2 : ℝ) * Real.log (Real.cosh (x 1)) +
    (1 / 4 : ℝ) * Real.log (Real.cosh (x 2)) +
    (1 / 8 : ℝ) * Real.log (Real.cosh (x 3))

/-- Definitional equation for `Papers.arxiv_2104_04376.moogZeroLyapunov`. -/
theorem moogZeroLyapunov_def (x : EuclideanSpace ℝ (Fin 4)) :
    moogZeroLyapunov x =
      Real.log (Real.cosh (x 0)) +
        (1 / 2 : ℝ) * Real.log (Real.cosh (x 1)) +
        (1 / 4 : ℝ) * Real.log (Real.cosh (x 2)) +
        (1 / 8 : ℝ) * Real.log (Real.cosh (x 3)) := by rfl

private lemma contDiff_moogZeroLyapunov {n : WithTop ℕ∞} : ContDiff ℝ n moogZeroLyapunov := by
  rw [show moogZeroLyapunov = fun x : EuclideanSpace ℝ (Fin 4) ↦
      Real.log (Real.cosh (1 * x 0)) +
        (1 / 2 : ℝ) * Real.log (Real.cosh (1 * x 1)) +
        (1 / 4 : ℝ) * Real.log (Real.cosh (1 * x 2)) +
        (1 / 8 : ℝ) * Real.log (Real.cosh (1 * x 3)) from funext fun x ↦ by
    simp [moogZeroLyapunov_def]]
  exact (((contDiff_log_cosh_linear 1 0).add
    (contDiff_const.mul (contDiff_log_cosh_linear 1 1))).add
    (contDiff_const.mul (contDiff_log_cosh_linear 1 2))).add
    (contDiff_const.mul (contDiff_log_cosh_linear 1 3))

private lemma hasFDerivAt_moogZeroLyapunov (x : EuclideanSpace ℝ (Fin 4)) :
    HasFDerivAt moogZeroLyapunov
      (Real.tanh (x 0) • (EuclideanSpace.proj (𝕜 := ℝ) 0) +
        (1 / 2 : ℝ) • (Real.tanh (x 1) • (EuclideanSpace.proj (𝕜 := ℝ) 1)) +
        (1 / 4 : ℝ) • (Real.tanh (x 2) • (EuclideanSpace.proj (𝕜 := ℝ) 2)) +
        (1 / 8 : ℝ) • (Real.tanh (x 3) • (EuclideanSpace.proj (𝕜 := ℝ) 3)))
      x := by
  have h0 := hasFDerivAt_log_cosh_coord 1 0 x
  have h1 := (hasFDerivAt_log_cosh_coord 1 1 x).const_mul (1 / 2 : ℝ)
  have h2 := (hasFDerivAt_log_cosh_coord 1 2 x).const_mul (1 / 4 : ℝ)
  have h3 := (hasFDerivAt_log_cosh_coord 1 3 x).const_mul (1 / 8 : ℝ)
  have hsum := ((h0.add h1).add h2).add h3
  convert hsum using 1
  · funext u
    simp [moogZeroLyapunov_def]
  · simp only [one_mul, mul_one]

/-- Condition `(C1)`: `moogZeroLyapunov 0 = 0`. -/
theorem moogZeroLyapunov_isLyapunovC1 : IsLyapunovC1 moogZeroLyapunov := by
  rw [isLyapunovC1_iff, moogZeroLyapunov_def]
  simp

/-- Condition `(C2)`: `0 < moogZeroLyapunov x` for all `x ≠ 0`. -/
theorem moogZeroLyapunov_isLyapunovC2 : IsLyapunovC2 moogZeroLyapunov := by
  rw [isLyapunovC2_iff]
  intro x hx
  rw [moogZeroLyapunov_def]
  have hnn0 : 0 ≤ Real.log (Real.cosh (x 0)) := Real.log_nonneg (Real.one_le_cosh _)
  have hnn1 : 0 ≤ (1 / 2 : ℝ) * Real.log (Real.cosh (x 1)) :=
    mul_nonneg (by positivity) (Real.log_nonneg (Real.one_le_cosh _))
  have hnn2 : 0 ≤ (1 / 4 : ℝ) * Real.log (Real.cosh (x 2)) :=
    mul_nonneg (by positivity) (Real.log_nonneg (Real.one_le_cosh _))
  have hnn3 : 0 ≤ (1 / 8 : ℝ) * Real.log (Real.cosh (x 3)) :=
    mul_nonneg (by positivity) (Real.log_nonneg (Real.one_le_cosh _))
  have hne : ∃ i : Fin 4, x i ≠ 0 := by
    by_contra hall; push Not at hall; exact hx (PiLp.ext hall)
  obtain ⟨i, hi⟩ := hne
  fin_cases i <;> dsimp at hi
  · linarith [Real.log_pos (Real.one_lt_cosh.mpr hi)]
  · linarith [mul_pos (by positivity : (0 : ℝ) < 1 / 2)
      (Real.log_pos (Real.one_lt_cosh.mpr hi))]
  · linarith [mul_pos (by positivity : (0 : ℝ) < 1 / 4)
      (Real.log_pos (Real.one_lt_cosh.mpr hi))]
  · linarith [mul_pos (by positivity : (0 : ℝ) < 1 / 8)
      (Real.log_pos (Real.one_lt_cosh.mpr hi))]

private lemma moogZeroLyapunov_isLyapunovC3Prime {ω₀ : ℝ} (hω₀ : 0 < ω₀) :
    IsLyapunovC3Prime (moogVCF ω₀ 0) moogZeroLyapunov := by
  rw [isLyapunovC3Prime_iff]
  intro y hy
  rw [(hasFDerivAt_moogZeroLyapunov y).fderiv]
  simp only [add_apply, smul_apply, EuclideanSpace.coe_proj, smul_eq_mul,
    moogVCF_apply_zero, moogVCF_apply_one, moogVCF_apply_two, moogVCF_apply_three,
    moogAlpha_zero, zero_pow (by norm_num : 4 ≠ 0), zero_mul, Real.tanh_zero, sub_zero]
  let t0 := Real.tanh (y 0)
  let t1 := Real.tanh (y 1)
  let t2 := Real.tanh (y 2)
  let t3 := Real.tanh (y 3)
  let Q : ℝ := (1 / 2 : ℝ) * t0 ^ 2 + (1 / 2 : ℝ) * (t0 - 1 / 2 * t1) ^ 2 +
    (1 / 8 : ℝ) * t1 ^ 2 + (1 / 4 : ℝ) * (t1 - 1 / 2 * t2) ^ 2 +
    (1 / 16 : ℝ) * t2 ^ 2 + (1 / 8 : ℝ) * (t2 - 1 / 2 * t3) ^ 2 + (3 / 32 : ℝ) * t3 ^ 2
  have hquad : t0 * (ω₀ * -t0) + 1 / 2 * (t1 * (ω₀ * (-t1 + t0))) +
      1 / 4 * (t2 * (ω₀ * (-t2 + t1))) + 1 / 8 * (t3 * (ω₀ * (-t3 + t2))) =
      -ω₀ * Q := by dsimp [Q]; ring
  change t0 * (ω₀ * -t0) + 1 / 2 * (t1 * (ω₀ * (-t1 + t0))) +
      1 / 4 * (t2 * (ω₀ * (-t2 + t1))) + 1 / 8 * (t3 * (ω₀ * (-t3 + t2))) < 0
  rw [hquad]
  have hne : ∃ i : Fin 4, y i ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hy (PiLp.ext hall)
  obtain ⟨i, hi⟩ := hne
  have hsq_pos : 0 < Q := by
    have hs : 0 < Real.tanh (y i) ^ 2 := sq_pos_iff.mpr (mt tanh_eq_zero_iff.mp hi)
    dsimp [Q, t0, t1, t2, t3] at hs ⊢
    have hn0 := sq_nonneg (Real.tanh (y 0))
    have hn01 := sq_nonneg (Real.tanh (y 0) - 1 / 2 * Real.tanh (y 1))
    have hn1 := sq_nonneg (Real.tanh (y 1))
    have hn12 := sq_nonneg (Real.tanh (y 1) - 1 / 2 * Real.tanh (y 2))
    have hn2 := sq_nonneg (Real.tanh (y 2))
    have hn23 := sq_nonneg (Real.tanh (y 2) - 1 / 2 * Real.tanh (y 3))
    have hn3 := sq_nonneg (Real.tanh (y 3))
    fin_cases i <;> dsimp at hs <;> nlinarith
  nlinarith

private lemma moogZeroLyapunov_isLyapunovC4 : IsLyapunovC4 moogZeroLyapunov := by
  rw [isLyapunovC4_iff_forall_exists_norm_le]
  intro M
  refine ⟨max (8 * (M + (15 / 8 : ℝ) * Real.log 2)) 0, fun y hy ↦ ?_⟩
  have hRy : 8 * (M + (15 / 8 : ℝ) * Real.log 2) ≤ ‖y‖ := (le_max_left _ 0).trans hy
  have hnorm := norm_le_sum_abs_fin4 y
  have h0 := Real.abs_sub_log_two_le_log_cosh (y 0)
  have h1 := Real.abs_sub_log_two_le_log_cosh (y 1)
  have h2 := Real.abs_sub_log_two_le_log_cosh (y 2)
  have h3 := Real.abs_sub_log_two_le_log_cosh (y 3)
  rw [moogZeroLyapunov_def]
  linarith [abs_nonneg (y 0), abs_nonneg (y 1), abs_nonneg (y 2), abs_nonneg (y 3)]

/-- **Lyapunov stability** of the nonlinear Moog VCF at `0` for zero resonance `r = 0` and any
`0 < ω₀`. -/
theorem moogVCF_lyapunovStable_at_zero {ω₀ : ℝ} (hω₀ : 0 < ω₀) :
    ∀ ε > 0, ∃ δ > 0, ∀ x : ℝ → EuclideanSpace ℝ (Fin 4),
      (∀ t ≥ 0, HasDerivAt x (moogVCF ω₀ 0 (x t)) t) → ‖x 0‖ < δ → ∀ t ≥ 0, ‖x t‖ < ε := by
  have hcd := contDiff_moogZeroLyapunov (n := 1)
  exact lyapunovStable_of_isLyapunov hcd.continuous (hcd.differentiable one_ne_zero)
    moogZeroLyapunov_isLyapunovC1 moogZeroLyapunov_isLyapunovC2 (moogVCF_zero ω₀ 0)
    (moogZeroLyapunov_isLyapunovC3Prime hω₀).isLyapunovC3

/-- **Global asymptotic stability** of the nonlinear Moog VCF at `0` for zero resonance `r = 0`
and any `0 < ω₀`. -/
theorem moogVCF_globallyAsymptoticallyStable_at_zero {ω₀ : ℝ} (hω₀ : 0 < ω₀) :
    (∀ ε > 0, ∃ δ > 0, ∀ x : ℝ → EuclideanSpace ℝ (Fin 4),
      (∀ t ≥ 0, HasDerivAt x (moogVCF ω₀ 0 (x t)) t) → ‖x 0‖ < δ → ∀ t ≥ 0, ‖x t‖ < ε) ∧
    (∀ x : ℝ → EuclideanSpace ℝ (Fin 4),
      (∀ t ≥ 0, HasDerivAt x (moogVCF ω₀ 0 (x t)) t) → Tendsto x atTop (𝓝 0)) :=
  globallyAsymptoticallyStable_of_isLyapunovC3Prime (continuous_moogVCF ω₀ 0)
    contDiff_moogZeroLyapunov moogZeroLyapunov_isLyapunovC1
    moogZeroLyapunov_isLyapunovC2 (moogVCF_zero ω₀ 0)
    (moogZeroLyapunov_isLyapunovC3Prime hω₀) moogZeroLyapunov_isLyapunovC4

/-- **Global convergence at zero resonance `r = 0`** via
`Papers.arxiv_2104_04376.moogZeroLyapunov`. -/
theorem moogVCF_tendsto_zero_of_zero {ω₀ : ℝ} (hω₀ : 0 < ω₀)
    (x : ℝ → EuclideanSpace ℝ (Fin 4))
    (hx : ∀ t ≥ 0, HasDerivAt x (moogVCF ω₀ 0 (x t)) t) :
    Tendsto x atTop (𝓝 0) :=
  (moogVCF_globallyAsymptoticallyStable_at_zero hω₀).2 x hx

/-- **Full-range Lyapunov stability**: for ALL `0 < ω₀` and ALL `0 ≤ r ≤ 1`, the equilibrium `0`
of `Papers.arxiv_2104_04376.moogVCF ω₀ r` is Lyapunov stable. -/
theorem moogVCF_lyapunovStable_full_range {ω₀ r : ℝ} (hω₀ : 0 < ω₀) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    ∀ ε > 0, ∃ δ > 0, ∀ x : ℝ → EuclideanSpace ℝ (Fin 4),
      (∀ t ≥ 0, HasDerivAt x (moogVCF ω₀ r (x t)) t) → ‖x 0‖ < δ → ∀ t ≥ 0, ‖x t‖ < ε := by
  rcases hr0.eq_or_lt with rfl | hr0_pos
  · exact moogVCF_lyapunovStable_at_zero hω₀
  · exact moogVCF_lyapunovStable_of_pos_le_one hω₀ hr0_pos hr1

/-- **Full-range Lyapunov stability (canonical `ODE.IsLyapunovStable` form)**: for ALL `0 < ω₀`
and ALL `0 ≤ r ≤ 1`, `ODE.IsLyapunovStable (moogVCF ω₀ r) 0`. -/
theorem isLyapunovStable_moogVCF_full_range {ω₀ r : ℝ}
    (hω₀ : 0 < ω₀) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    ODE.IsLyapunovStable (moogVCF ω₀ r) 0 := by
  rcases hr0.eq_or_lt with rfl | hr0_pos
  · have hcd := contDiff_moogZeroLyapunov (n := 1)
    exact isLyapunovStable_of_isLyapunov hcd.continuous (hcd.differentiable one_ne_zero)
      moogZeroLyapunov_isLyapunovC1 moogZeroLyapunov_isLyapunovC2 (moogVCF_zero ω₀ 0)
      (moogZeroLyapunov_isLyapunovC3Prime hω₀).isLyapunovC3
  · exact isLyapunovStable_moogVCF_of_pos_le_one hω₀ hr0_pos hr1

/-- **Full-range sub-threshold local asymptotic stability (canonical
`ODE.IsLocallyAsymptoticallyStable` form)**: for ALL `0 < ω₀` and ALL `0 ≤ r < 1`,
`ODE.IsLocallyAsymptoticallyStable (moogVCF ω₀ r) 0`. -/
theorem isLocallyAsymptoticallyStable_moogVCF_of_nonneg_lt_one {ω₀ r : ℝ}
    (hω₀ : 0 < ω₀) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ODE.IsLocallyAsymptoticallyStable (moogVCF ω₀ r) 0 := by
  rcases hr0.eq_or_lt with rfl | hr0_pos
  · exact isLocallyAsymptoticallyStable_of_isLyapunovC3Prime (continuous_moogVCF ω₀ 0)
      contDiff_moogZeroLyapunov moogZeroLyapunov_isLyapunovC1
      moogZeroLyapunov_isLyapunovC2 (moogVCF_zero ω₀ 0)
      (moogZeroLyapunov_isLyapunovC3Prime hω₀)
  · obtain ⟨hC1, hC2, hC3p, _⟩ := moogLyapunov_isLyapunovC3Prime_of_lt_one hω₀ hr0_pos hr1
    exact isLocallyAsymptoticallyStable_of_isLyapunovC3Prime (continuous_moogVCF ω₀ r)
      (contDiff_moogLyapunov (moogAlpha r) (bilbaoScale (moogAlpha r))) hC1 hC2
      (moogVCF_zero ω₀ r) hC3p

/-- **Full-range sub-threshold global asymptotic stability**: for ALL `0 < ω₀` and ALL
`0 ≤ r < 1`, the equilibrium `0` of `Papers.arxiv_2104_04376.moogVCF ω₀ r` is globally
asymptotically stable. -/
theorem moogVCF_globallyAsymptoticallyStable_of_nonneg_lt_one {ω₀ r : ℝ}
    (hω₀ : 0 < ω₀) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (∀ ε > 0, ∃ δ > 0, ∀ x : ℝ → EuclideanSpace ℝ (Fin 4),
      (∀ t ≥ 0, HasDerivAt x (moogVCF ω₀ r (x t)) t) → ‖x 0‖ < δ → ∀ t ≥ 0, ‖x t‖ < ε) ∧
    (∀ x : ℝ → EuclideanSpace ℝ (Fin 4),
      (∀ t ≥ 0, HasDerivAt x (moogVCF ω₀ r (x t)) t) → Tendsto x atTop (𝓝 0)) := by
  rcases hr0.eq_or_lt with rfl | hr0_pos
  · exact moogVCF_globallyAsymptoticallyStable_at_zero hω₀
  · exact moogVCF_globallyAsymptoticallyStable_of_pos_lt_one hω₀ hr0_pos hr1

/-- **Full-range sub-threshold global asymptotic stability (canonical
`ODE.IsGloballyAsymptoticallyStableIn` form)**: for ALL `0 < ω₀` and ALL `0 ≤ r < 1`,
`ODE.IsGloballyAsymptoticallyStableIn (moogVCF ω₀ r) Set.univ 0`. -/
theorem isGloballyAsymptoticallyStableIn_moogVCF_of_nonneg_lt_one {ω₀ r : ℝ}
    (hω₀ : 0 < ω₀) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ODE.IsGloballyAsymptoticallyStableIn (moogVCF ω₀ r) Set.univ 0 := by
  rcases hr0.eq_or_lt with rfl | hr0_pos
  · exact isGloballyAsymptoticallyStableIn_univ_of_isLyapunovC3Prime
      (lipschitzWith_moogVCF ω₀ 0).locallyLipschitz.locallyLipschitzOn
      contDiff_moogZeroLyapunov moogZeroLyapunov_isLyapunovC1
      moogZeroLyapunov_isLyapunovC2 (moogVCF_zero ω₀ 0)
      (moogZeroLyapunov_isLyapunovC3Prime hω₀) moogZeroLyapunov_isLyapunovC4
  · exact isGloballyAsymptoticallyStableIn_moogVCF_of_pos_lt_one hω₀ hr0_pos hr1

/-- **Full-range global convergence**: for ALL `0 < ω₀` and ALL `0 ≤ r ≤ 1`, every forward
trajectory of `Papers.arxiv_2104_04376.moogVCF ω₀ r` converges to `0` as `t → ∞`. -/
theorem moogVCF_tendsto_zero_full_range {ω₀ r : ℝ} (hω₀ : 0 < ω₀) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (x : ℝ → EuclideanSpace ℝ (Fin 4))
    (hx : ∀ t ≥ 0, HasDerivAt x (moogVCF ω₀ r (x t)) t) :
    Tendsto x atTop (𝓝 0) := by
  rcases hr0.eq_or_lt with rfl | hr0_pos
  · exact moogVCF_tendsto_zero_of_zero hω₀ x hx
  · rcases hr1.eq_or_lt with rfl | hr1_lt
    · exact moogVCF_tendsto_zero_at_r_one hω₀ x hx
    · exact (moogVCF_globallyAsymptoticallyStable_of_pos_lt_one hω₀ hr0_pos hr1_lt).2 x hx

/-- **Full-range global asymptotic stability**: for ALL `0 < ω₀` and ALL `0 ≤ r ≤ 1`, the
equilibrium `0` of `Papers.arxiv_2104_04376.moogVCF ω₀ r` is globally asymptotically stable. -/
theorem moogVCF_globallyAsymptoticallyStable_full_range {ω₀ r : ℝ}
    (hω₀ : 0 < ω₀) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    (∀ ε > 0, ∃ δ > 0, ∀ x : ℝ → EuclideanSpace ℝ (Fin 4),
      (∀ t ≥ 0, HasDerivAt x (moogVCF ω₀ r (x t)) t) → ‖x 0‖ < δ → ∀ t ≥ 0, ‖x t‖ < ε) ∧
    (∀ x : ℝ → EuclideanSpace ℝ (Fin 4),
      (∀ t ≥ 0, HasDerivAt x (moogVCF ω₀ r (x t)) t) → Tendsto x atTop (𝓝 0)) :=
  ⟨moogVCF_lyapunovStable_full_range hω₀ hr0 hr1,
    fun x hx ↦ moogVCF_tendsto_zero_full_range hω₀ hr0 hr1 x hx⟩

/-- **Full-range global asymptotic stability (canonical `ODE.IsGloballyAsymptoticallyStableIn`
form)**: for ALL `0 < ω₀` and ALL `0 ≤ r ≤ 1`,
`ODE.IsGloballyAsymptoticallyStableIn (moogVCF ω₀ r) Set.univ 0`. -/
theorem isGloballyAsymptoticallyStableIn_moogVCF_full_range {ω₀ r : ℝ}
    (hω₀ : 0 < ω₀) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    ODE.IsGloballyAsymptoticallyStableIn (moogVCF ω₀ r) Set.univ 0 := by
  rcases hr1.eq_or_lt with rfl | hr1_lt
  · exact isGloballyAsymptoticallyStableIn_moogVCF_at_r_one hω₀
  · exact isGloballyAsymptoticallyStableIn_moogVCF_of_nonneg_lt_one hω₀ hr0 hr1_lt

end StabilityAndConvergence

/-! ### 3. Endpoint Resonance Disproofs & Concrete Non-Vacuity Witnesses -/

section EndpointNotesAndWitnesses

/-- At `\alpha = \sqrt{2}`, Bilbao's choice `d = bilbaoScale (\sqrt{2}) = \sqrt{2}` fails the
strict spectral inequality `\lambda_{G, max} < 2 / d` for EVERY `w_4 : ℝ`. -/
theorem not_lambdaGMax_lt_two_div_at_sqrt_two (w4 : ℝ) :
    ¬ (lambdaGMax (nlF (bilbaoScale (Real.sqrt 2))
        (nlG (Real.sqrt 2) (bilbaoScale (Real.sqrt 2)) w4)) <
      2 / bilbaoScale (Real.sqrt 2)) := by
  rw [bilbaoScale_sqrt_two]
  have h2div : 2 / Real.sqrt 2 = Real.sqrt 2 := by
    rw [div_eq_iff (Real.sqrt_pos.mpr two_pos).ne', ← sq, Real.sq_sqrt zero_le_two]
  rw [h2div, lambdaGMax_def]
  exact not_lt_of_ge (le_max_left _ _)

/-- For ANY scaling `d > 0`, the strict inequality `\lambda_{G, max} < 2 / d` fails at `\alpha =
\sqrt{2}` and `w_4 = 0`. -/
theorem not_exists_pos_lambdaGMax_lt_two_div_at_sqrt_two {d : ℝ} (hd : 0 < d) :
    ¬ (∀ w4 : ℝ, lambdaGMax (nlF d (nlG (Real.sqrt 2) d w4)) < 2 / d) := by
  intro hall
  have h0 := hall 0
  rw [nlG_zero, show Real.sqrt 2 ^ 4 = 4 by
    calc Real.sqrt 2 ^ 4 = (Real.sqrt 2 ^ 2) ^ 2 := by ring
      _ = 4 := by rw [Real.sq_sqrt zero_le_two]; norm_num] at h0
  rcases le_or_gt (Real.sqrt 2) d with hd_ge | hd_lt
  · have h2d : 2 / d ≤ Real.sqrt 2 := by
      rw [div_le_iff₀ hd]
      calc 2 = Real.sqrt 2 * Real.sqrt 2 := by rw [← sq, Real.sq_sqrt zero_le_two]
        _ ≤ Real.sqrt 2 * d := mul_le_mul_of_nonneg_left hd_ge (Real.sqrt_nonneg 2)
    have hlam : Real.sqrt 2 ≤ lambdaGMax (nlF d (d ^ 4 / 4)) := by
      rw [lambdaGMax_def]; exact le_max_left _ _
    linarith
  · have hsub : (2 / d) ^ 2 - nlF d (d ^ 4 / 4) * (2 / d) - 2 = d ^ 2 - 2 := by
      rw [nlF_def]; field_simp [hd.ne']; ring
    have hsq_d : d ^ 2 < 2 := by
      have : d ^ 2 < Real.sqrt 2 ^ 2 := by nlinarith
      rwa [Real.sq_sqrt zero_le_two] at this
    have hquad_eq : (4 / d - nlF d (d ^ 4 / 4)) ^ 2 =
        nlF d (d ^ 4 / 4) ^ 2 + 8 + 4 * ((2 / d) ^ 2 - nlF d (d ^ 4 / 4) * (2 / d) - 2) := by
      rw [show (4 : ℝ) / d = 2 * (2 / d) by ring]
      ring
    rw [hsub] at hquad_eq
    have hquad : (4 / d - nlF d (d ^ 4 / 4)) ^ 2 < nlF d (d ^ 4 / 4) ^ 2 + 8 := by linarith
    have hrad : 4 / d - nlF d (d ^ 4 / 4) < Real.sqrt (nlF d (d ^ 4 / 4) ^ 2 + 8) := by
      by_cases hneg : 4 / d - nlF d (d ^ 4 / 4) ≤ 0
      · exact hneg.trans_lt (Real.sqrt_pos.mpr (by positivity))
      · rw [← Real.sqrt_sq (not_le.mp hneg).le]
        exact Real.sqrt_lt_sqrt (sq_nonneg _) hquad
    have h2d_lt : 2 / d < (1 / 2 : ℝ) * (nlF d (d ^ 4 / 4) +
        Real.sqrt (nlF d (d ^ 4 / 4) ^ 2 + 8)) := by
      rw [show (4 : ℝ) / d = 2 * (2 / d) by ring] at hrad; linarith
    have hle_max : (1 / 2 : ℝ) * (nlF d (d ^ 4 / 4) +
        Real.sqrt (nlF d (d ^ 4 / 4) ^ 2 + 8)) ≤ lambdaGMax (nlF d (d ^ 4 / 4)) := by
      rw [lambdaGMax_def]; exact le_max_right _ _
    linarith

/-- Strict descent `(C3)'` fails for `Papers.arxiv_2104_04376.moogLyapunov` at `r = 1` for
every `ω₀ : ℝ` (and in particular for `0 < ω₀`), explicitly witnessed by
`x = ![artanh(1/2), artanh(1/2), artanh(1/4), 0] ≠ 0`. -/
theorem not_isLyapunovC3Prime_moogLyapunov_at_one (ω₀ : ℝ) :
    ¬ IsLyapunovC3Prime (moogVCF ω₀ 1)
      (moogLyapunov (moogAlpha 1) (bilbaoScale (moogAlpha 1))) := by
  intro hC3p
  rw [isLyapunovC3Prime_iff] at hC3p
  let x : EuclideanSpace ℝ (Fin 4) :=
    WithLp.toLp 2 ![Real.artanh (1 / 2), Real.artanh (1 / 2), Real.artanh (1 / 4), 0]
  have hx0_pos : 0 < x 0 := Real.artanh_pos (by norm_num)
  have hx_ne : x ≠ 0 := fun hx0 ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) ↦ v 0) hx0
    simp only [PiLp.zero_apply] at h0; linarith
  have hlt := hC3p x hx_ne
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  rw [moogVCF_def, moogAlpha_one, bilbaoScale_sqrt_two,
    fderiv_moogLyapunov_apply hsqrt2_pos.ne' hsqrt2_pos.ne' ω₀ x] at hlt
  let w := (nlScaleMatrix (Real.sqrt 2)).toEuclideanLin x
  have hw0 : w 0 = Real.artanh (1 / 2) := by
    rw [nlScaleMatrix_toEuclideanLin_zero]; rfl
  have hw1 : w 1 = Real.sqrt 2 * Real.artanh (1 / 2) := by
    rw [nlScaleMatrix_toEuclideanLin_one]; rfl
  have hw2 : w 2 = Real.sqrt 2 ^ 2 * Real.artanh (1 / 4) := by
    rw [nlScaleMatrix_toEuclideanLin_two]; rfl
  have hw3 : w 3 = 0 := by
    rw [nlScaleMatrix_toEuclideanLin_three]; dsimp [x]; simp
  have hz0 : nlZVec (Real.sqrt 2) (Real.sqrt 2) w 0 = 1 / 2 := by
    rw [nlZVec_zero, hw0, Real.tanh_artanh (by norm_num)]
  have hz1 : nlZVec (Real.sqrt 2) (Real.sqrt 2) w 1 = Real.sqrt 2 / 2 := by
    rw [nlZVec_one, hw1, mul_div_cancel_left₀ _ hsqrt2_pos.ne', Real.tanh_artanh (by norm_num)]
    ring
  have hz2 : nlZVec (Real.sqrt 2) (Real.sqrt 2) w 2 = 1 / 2 := by
    rw [nlZVec_two, hw2, mul_div_cancel_left₀ _ (pow_ne_zero 2 hsqrt2_pos.ne'),
      Real.tanh_artanh (by norm_num), Real.sq_sqrt zero_le_two]
    norm_num
  have hz3 : nlZVec (Real.sqrt 2) (Real.sqrt 2) w 3 = 0 := by rw [nlZVec_three, hw3]; simp
  have hg : nlG (Real.sqrt 2) (Real.sqrt 2) (w 3) = 1 := by
    rw [hw3, nlG_zero, div_self (pow_ne_zero 4 hsqrt2_pos.ne')]
  have hquad : nlZVec (Real.sqrt 2) (Real.sqrt 2) w ⬝ᵥ
      (nlQSymmMatrix (Real.sqrt 2) (nlG (Real.sqrt 2) (Real.sqrt 2) (w 3)) *ᵥ
        nlZVec (Real.sqrt 2) (Real.sqrt 2) w) = 0 := by
    have hneg := dotProduct_neg_nlQSymmMatrix_sqrt_two
      (nlG (Real.sqrt 2) (Real.sqrt 2) (w 3)) (nlZVec (Real.sqrt 2) (Real.sqrt 2) w)
    rw [hg, hz0, hz1, hz2, hz3] at hneg
    have hsq2 : (Real.sqrt 2 / 2) * (Real.sqrt 2 / 2) = 1 / 2 := by
      have : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two; nlinarith
    have hzero : (1 / 2 - Real.sqrt 2 / 2 * (Real.sqrt 2 / 2) + Real.sqrt 2 / 2 * 0) ^ 2 +
        (1 / 2 - Real.sqrt 2 / 2 * (Real.sqrt 2 / 2) - Real.sqrt 2 / 2 * 0) ^ 2 +
        (1 - 1) * 0 ^ 2 = 0 := by rw [hsq2]; norm_num
    rw [hzero, Matrix.neg_mulVec, dotProduct_neg, neg_eq_zero] at hneg
    rw [hg]; exact hneg
  change ω₀ * (nlZVec (Real.sqrt 2) (Real.sqrt 2) w ⬝ᵥ
    (nlQSymmMatrix (Real.sqrt 2) (nlG (Real.sqrt 2) (Real.sqrt 2) (w 3)) *ᵥ
      nlZVec (Real.sqrt 2) (Real.sqrt 2) w)) < 0 at hlt
  rw [hquad, mul_zero] at hlt; exact lt_irrefl 0 hlt

/-- **Intended-domain non-vacuity witnesses**: for `ω₀ = 1`, `x₀ = WithLp.toLp 2 ![1, 0, 0, 0] ≠ 0`,
and `r ∈ {0, 1/8, 1/4, 1/2, 1}` (covering zero resonance, Case I interior, Case I boundary
`α = 1`, Case II interior, and the upper resonance endpoint `r = 1`), the canonical flow
`Papers.arxiv_2104_04376.moogVCFFlow 1 r t x₀` converges to `0` as `t → ∞`. -/
theorem moogVCFFlow_nonvacuity_witnesses :
    let x₀ : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![1, 0, 0, 0]
    x₀ ≠ 0 ∧
      Tendsto (fun t ↦ moogVCFFlow 1 0 t x₀) atTop (𝓝 0) ∧
      Tendsto (fun t ↦ moogVCFFlow 1 (1 / 8) t x₀) atTop (𝓝 0) ∧
      Tendsto (fun t ↦ moogVCFFlow 1 (1 / 4) t x₀) atTop (𝓝 0) ∧
      Tendsto (fun t ↦ moogVCFFlow 1 (1 / 2) t x₀) atTop (𝓝 0) ∧
      Tendsto (fun t ↦ moogVCFFlow 1 1 t x₀) atTop (𝓝 0) := by
  intro x₀
  have hx0 : x₀ ≠ 0 := by
    intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) ↦ v 0) h
    simp [x₀] at h0
  refine ⟨hx0, ?_, ?_, ?_, ?_, ?_⟩
  · exact moogVCF_tendsto_zero_full_range one_pos le_rfl zero_le_one _
      fun t _ ↦ hasDerivAt_moogVCFFlow 1 0 x₀ t
  · exact moogVCF_tendsto_zero_full_range one_pos (by norm_num) (by norm_num) _
      fun t _ ↦ hasDerivAt_moogVCFFlow 1 (1 / 8) x₀ t
  · exact moogVCF_tendsto_zero_full_range one_pos (by norm_num) (by norm_num) _
      fun t _ ↦ hasDerivAt_moogVCFFlow 1 (1 / 4) x₀ t
  · exact moogVCF_tendsto_zero_full_range one_pos (by norm_num) (by norm_num) _
      fun t _ ↦ hasDerivAt_moogVCFFlow 1 (1 / 2) x₀ t
  · exact moogVCF_tendsto_zero_full_range one_pos zero_le_one le_rfl _
      fun t _ ↦ hasDerivAt_moogVCFFlow 1 1 x₀ t

end EndpointNotesAndWitnesses

end Papers.arxiv_2104_04376
