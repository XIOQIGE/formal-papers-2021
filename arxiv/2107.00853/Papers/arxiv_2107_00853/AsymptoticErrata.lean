module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Evgeny Bobrov, Boris Chinyaev, Viktor Kuznetsov, Hao Lu, Dmitrii Minenkov, Sergey Troshin, Daniil
Yudakov, and Danila Zaev, "Adaptive Regularized Zero-Forcing Beamforming in Massive MIMO with
Multi-Antenna Users", arXiv:2107.00853 (v6), https://arxiv.org/abs/2107.00853. Original paper
copyright (c) 2021-2023 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2107_00853.AdaptivePrecoding

import Mathlib.Topology.Order.Basic

/-!
# Counterexamples for Asymptotic Statements in `arXiv:2107.00853v6`

Formal counterexamples on non-degenerate 2-user, 2-antenna `Matrix` carriers satisfying all
standing and local hypotheses of Bobrov, Chinyaev, Kuznetsov, Lu, Minenkov, Troshin, Yudakov, and
Zaev (`arXiv:2107.00853v6`, `interacttfssample_cond.tex`):

1. **High-noise asymptotic limit in Theorem 2.12 (`\label{theorem_as}`, lines 765–776)**:
   Line 771 states $\bm W_{ARZF}(\bm V) = \bm W_{MRT}(\bm V) \bm S^2 + O(\lambda^{-1})$ as
   $\lambda \to +\infty$. Without power normalization, $\bm W_{ARZF}^0(\bm V, \lambda) \to 0$
   whereas $\bm W_{MRT}^0(\bm V) \bm S^2 \neq 0$, omitting the leading $\lambda^{-1}$ factor
   (`errata_theorem_as_unnorm_not_isBigO`). With total-power normalization (`\eqref{mu}`, line 458)
   at $P = 1$, $\|\bm W_{ARZF}(\bm V, \lambda)\|^2 = 1$ for all $\lambda \ge 0$ while right
   multiplication by $\bm S^2$ leaves $\bm W_{MRT}(\bm V) \bm S^2$ unnormalized with squared
   Frobenius norm $17 / 2 \neq 1$ (`errata_theorem_as_norm_not_isBigO`).
2. **Remainder norm scaling in Lemma 2.11 (`\label{lem_as}`, lines 749–763)**:
   Lines 751–754 state $(\bm A + \varepsilon \bm B)^{-1} = \bm A^{-1}(\bm I - \varepsilon \bm B
   \bm A^{-1} + \Xi_1)$ with $\|\Xi_1\| \sim \varepsilon^2 \|\bm B\|^2 \|\bm A\|^{-2}$ as
   $\varepsilon \to 0$. Although `v6` fixed the proof coefficient sign $\bm A_1 = -\bm A^{-1}\bm B
   \bm A^{-1}$ at line 761, the statement norm scaling remains $\|\bm A\|^{-2}$. The exact remainder
   is $\Xi_1(\varepsilon) = \varepsilon^2 (\bm B \bm A^{-1})^2 (\bm I + \varepsilon \bm B
   \bm A^{-1})^{-1}$ (`errata_lem_as_resolvent`), whose norm scales with $\|\bm A^{-1}\|^2$ rather
   than $\|\bm A\|^{-2}$. For $\bm A = \mathrm{diag}(1, 2)$ and $\bm B = \bm I_2$, $\varepsilon^2
   \|\bm B\|^2 \|\bm A\|^{-2} < \|\Xi_1(\varepsilon)\|$ holds strictly for every $0 < \varepsilon
   \le 1$ and the asymptotic equivalence ratio fails to converge to $1$ as $\varepsilon \to 0^+$
   in both the Frobenius norm (`errata_lem_as_frobenius_lt`,
   `errata_lem_as_not_tendsto_one_frobenius`) and the $\ell^2$ operator norm
   (`errata_lem_as_l2_opNorm_lt`, `errata_lem_as_not_tendsto_one_l2_opNorm`).

## Main declarations

- **Diagonal 2×2 matrix helpers**:
  `Papers.arxiv_2107_00853.diag2_conjTranspose`,
  `Papers.arxiv_2107_00853.diag2_inv`,
  `Papers.arxiv_2107_00853.diag2_frobenius_normSq`,
  `Papers.arxiv_2107_00853.diag2_totalPowerScale`,
  `Papers.arxiv_2107_00853.diag2_totalPowerNormalize`,
  `Papers.arxiv_2107_00853.diag2_arzfMatrix`.
- **Concrete 2-user, 2-antenna channel carriers**:
  `Papers.arxiv_2107_00853.errataV` (`_def`, `_apply`),
  `Papers.arxiv_2107_00853.isUnit_errataV_mul_conjTranspose`,
  `Papers.arxiv_2107_00853.errataSing` (`_def`, `_apply`, `_pos`),
  `Papers.arxiv_2107_00853.errataS` (`_def`, `_apply`),
  `Papers.arxiv_2107_00853.errataF` (`_def`, `_apply`),
  `Papers.arxiv_2107_00853.errataUserRightSing` (`_def`, `_apply`, `_eq_errataV`),
  `Papers.arxiv_2107_00853.errataUserChannel` (`_def`, `_apply`, `_eq_errataF`),
  `Papers.arxiv_2107_00853.errata_isUserReducedSVD`.
- **Discrepancy 1 (Theorem 2.12 high-noise limit)**:
  `Papers.arxiv_2107_00853.errata_theorem_as_unnorm_not_isBigO`,
  `Papers.arxiv_2107_00853.errata_arzfPrecoder_normSq`,
  `Papers.arxiv_2107_00853.errata_mrtPrecoder_mul_diagSq_normSq`,
  `Papers.arxiv_2107_00853.errata_theorem_as_norm_not_isBigO`.
- **Discrepancy 2 (Lemma 2.11 remainder norm)**:
  `Papers.arxiv_2107_00853.errataA` (`_def`, `_apply`, `_isHermitian`),
  `Papers.arxiv_2107_00853.isUnit_errataA`,
  `Papers.arxiv_2107_00853.errataB` (`_def`, `_apply`, `_isHermitian`),
  `Papers.arxiv_2107_00853.isUnit_errataB`,
  `Papers.arxiv_2107_00853.errataXi1` (`_def`, `_apply`),
  `Papers.arxiv_2107_00853.errata_lem_as_resolvent`,
  `Papers.arxiv_2107_00853.errata_lem_as_frobenius_lt`,
  `Papers.arxiv_2107_00853.errata_lem_as_not_tendsto_one_frobenius`,
  `Papers.arxiv_2107_00853.errata_lem_as_l2_opNorm_lt`,
  `Papers.arxiv_2107_00853.errata_lem_as_not_tendsto_one_l2_opNorm`.

## Source correspondence

Corresponds to `interacttfssample_cond.tex`
(`arXiv:2107.00853v6`), Section 2.3.2:
- Lemma 2.11 (`\label{lem_as}`, lines 749–763): `errata_lem_as_resolvent`,
  `errata_lem_as_frobenius_lt`, `errata_lem_as_not_tendsto_one_frobenius`,
  `errata_lem_as_l2_opNorm_lt`, `errata_lem_as_not_tendsto_one_l2_opNorm`.
- Theorem 2.12 (`\label{theorem_as}`, lines 765–776): `errata_theorem_as_unnorm_not_isBigO`,
  `errata_theorem_as_norm_not_isBigO`.

## Formalization notes

All results in this module are formal counterexamples on non-degenerate `Matrix` carriers; see
`ResolventAsymptotics.lean` and `PrecodingAsymptotics.lean` for the repaired theorems.
-/

@[expose] public section

namespace Papers.arxiv_2107_00853

open scoped ComplexConjugate Matrix

/-! ### Diagonal 2×2 matrix helpers -/

section DiagonalHelpers

open scoped Matrix.Norms.Frobenius

/-- Conjugate transpose of a real `2 × 2` diagonal matrix. -/
theorem diag2_conjTranspose (d : Fin 2 → ℝ) :
    (Matrix.diagonal (fun l : Fin 2 ↦ (d l : ℂ)))ᴴ =
      Matrix.diagonal (fun l : Fin 2 ↦ (d l : ℂ)) := by
  rw [Matrix.diagonal_conjTranspose]
  simp

/-- Inverse of an invertible real `2 × 2` diagonal matrix. -/
theorem diag2_inv {d : Fin 2 → ℝ} (hd : ∀ l, d l ≠ 0) :
    (Matrix.diagonal (fun l : Fin 2 ↦ (d l : ℂ)))⁻¹ =
      Matrix.diagonal (fun l : Fin 2 ↦ (((d l)⁻¹ : ℝ) : ℂ)) := by
  obtain ⟨u, hu⟩ := Pi.isUnit_iff.mpr fun l ↦ Ne.isUnit (Complex.ofReal_ne_zero.mpr (hd l))
  rw [← hu, Matrix.inv_diagonal, Ring.inverse_unit]
  congr 1
  ext l
  rw [eq_inv_of_mul_eq_one_right (congr_fun u.mul_inv l), hu, Complex.ofReal_inv]

/-- Squared Frobenius norm of a real `2 × 2` diagonal matrix. -/
theorem diag2_frobenius_normSq (d : Fin 2 → ℝ) :
    ‖Matrix.diagonal (fun l : Fin 2 ↦ (d l : ℂ))‖ ^ 2 = d 0 ^ 2 + d 1 ^ 2 := by
  rw [Matrix.frobenius_norm_sq_eq_sum_normSq, Fin.sum_univ_two]
  simp [Complex.normSq_ofReal, sq]

/-- Total-power scaling scalar `totalPowerScale` on a real `2 × 2` diagonal matrix. -/
theorem diag2_totalPowerScale (d : Fin 2 → ℝ) (P : ℝ) :
    totalPowerScale (Matrix.diagonal (fun l : Fin 2 ↦ (d l : ℂ))) P =
      Real.sqrt P / Real.sqrt (d 0 ^ 2 + d 1 ^ 2) := by
  rw [totalPowerScale_eq_div_frobenius, ← Real.sqrt_sq (norm_nonneg _), diag2_frobenius_normSq]

/-- Total-power normalization `totalPowerNormalize` on a real `2 × 2` diagonal matrix. -/
theorem diag2_totalPowerNormalize (d : Fin 2 → ℝ) (P : ℝ) :
    totalPowerNormalize (Matrix.diagonal (fun l : Fin 2 ↦ (d l : ℂ))) P =
      Matrix.diagonal
        (fun l : Fin 2 ↦ (((Real.sqrt P / Real.sqrt (d 0 ^ 2 + d 1 ^ 2)) * d l : ℝ) : ℂ)) := by
  rw [totalPowerNormalize_def, diag2_totalPowerScale, ← Matrix.diagonal_smul]
  congr 1
  ext l
  simp [smul_eq_mul]

/-- Closed-form diagonal evaluation of `arzfMatrix 1 s lam` for `2 × 2` matrices and `0 ≤ lam`. -/
theorem diag2_arzfMatrix (s : Fin 2 → ℝ) {lam : ℝ} (hlam : 0 ≤ lam) :
    arzfMatrix (1 : Matrix (Fin 2) (Fin 2) ℂ) s lam =
      Matrix.diagonal (fun l : Fin 2 ↦ (((1 + lam * (s l ^ 2)⁻¹)⁻¹ : ℝ) : ℂ)) := by
  rw [arzfMatrix_def, Matrix.conjTranspose_one, Matrix.mul_one, arzfRegMatrix_def]
  have hAdd : (1 : Matrix (Fin 2) (Fin 2) ℂ) +
      Matrix.diagonal (fun l ↦ ((lam * (s l ^ 2)⁻¹ : ℝ) : ℂ)) =
      Matrix.diagonal (fun l ↦ ((1 + lam * (s l ^ 2)⁻¹ : ℝ) : ℂ)) := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  rw [hAdd, diag2_inv (fun l ↦ by positivity), Matrix.one_mul]

end DiagonalHelpers

/-! ### Concrete 2-user, 2-antenna channel carriers -/

section Carriers

/-- Concrete full-rank 2-user, 2-antenna right singular matrix `V = I₂`. -/
def errataV : Matrix (Fin 2) (Fin 2) ℂ := 1

/-- Definitional equality for `errataV`. -/
theorem errataV_def : errataV = 1 := rfl

/-- Entrywise evaluation of `errataV`. -/
@[simp, grind =]
theorem errataV_apply (i j : Fin 2) : errataV i j = if i = j then 1 else 0 :=
  Matrix.one_apply

/-- The Gram matrix `errataV * errataVᴴ` is invertible (`IsUnit`). -/
theorem isUnit_errataV_mul_conjTranspose : IsUnit (errataV * errataVᴴ) := by
  rw [errataV_def, Matrix.conjTranspose_one, Matrix.mul_one]
  exact isUnit_one

/-- Concrete distinct positive singular values `![2, 1]` for the 2-user counterexamples. -/
def errataSing : Fin 2 → ℝ := ![2, 1]

/-- Definitional equality for `errataSing`. -/
theorem errataSing_def : errataSing = ![2, 1] := rfl

/-- Evaluation of `errataSing` at stream index `l`. -/
@[simp, grind =]
theorem errataSing_apply (l : Fin 2) : errataSing l = ![2, 1] l := rfl

/-- Both singular values in `errataSing` are strictly positive. -/
theorem errataSing_pos : ∀ l : Fin 2, 0 < errataSing l := by
  intro l
  fin_cases l <;> simp

/-- Diagonal singular-value matrix `S = diag(2, 1)` for the 2-user counterexamples. -/
noncomputable def errataS : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal fun l ↦ (errataSing l : ℂ)

/-- Definitional equality for `errataS`. -/
theorem errataS_def : errataS = Matrix.diagonal fun l ↦ (errataSing l : ℂ) := rfl

/-- Entrywise evaluation of `errataS`. -/
@[simp, grind =]
theorem errataS_apply (i j : Fin 2) :
    errataS i j = if i = j then (errataSing i : ℂ) else 0 :=
  Matrix.diagonal_apply _ i j

/-- Reduced effective channel `F = S * V = diag(2, 1)` for the 2-user counterexamples. -/
noncomputable def errataF : Matrix (Fin 2) (Fin 2) ℂ :=
  errataS * errataV

/-- Definitional equality for `errataF`. -/
theorem errataF_def : errataF = errataS * errataV := rfl

/-- Entrywise evaluation of `errataF`. -/
@[simp, grind =]
theorem errataF_apply (i j : Fin 2) :
    errataF i j = if i = j then (errataSing i : ℂ) else 0 := by
  rw [errataF_def, errataV_def, Matrix.mul_one, errataS_apply]

/-- Per-user `1 × 2` right singular factor `V_k` for the 2-user, 2-antenna counterexample
(`K = 2`, `R_k = L_k = 1`, `T = 2`). -/
def errataUserRightSing (k : Fin 2) : Matrix (Fin 1) (Fin 2) ℂ :=
  Matrix.of fun _ t ↦ if t = k then 1 else 0

/-- Definitional equality for `errataUserRightSing`. -/
theorem errataUserRightSing_def (k : Fin 2) :
    errataUserRightSing k = Matrix.of fun _ t ↦ if t = k then 1 else 0 := rfl

/-- Entrywise evaluation of `errataUserRightSing`. -/
@[simp, grind =]
theorem errataUserRightSing_apply (k : Fin 2) (r : Fin 1) (t : Fin 2) :
    errataUserRightSing k r t = if t = k then 1 else 0 := rfl

/-- Stacking `errataUserRightSing` across both users recovers `errataV`. -/
theorem errataUserRightSing_eq_errataV (k t : Fin 2) :
    rowStackChannel errataUserRightSing ⟨k, 0⟩ t = errataV k t := by
  simp [eq_comm]

/-- Per-user `1 × 2` channel matrix `H_k` for the 2-user, 2-antenna counterexample. -/
noncomputable def errataUserChannel (k : Fin 2) : Matrix (Fin 1) (Fin 2) ℂ :=
  Matrix.of fun _ t ↦ if t = k then (errataSing k : ℂ) else 0

/-- Definitional equality for `errataUserChannel`. -/
theorem errataUserChannel_def (k : Fin 2) :
    errataUserChannel k = Matrix.of fun _ t ↦ if t = k then (errataSing k : ℂ) else 0 := rfl

/-- Entrywise evaluation of `errataUserChannel`. -/
@[simp, grind =]
theorem errataUserChannel_apply (k : Fin 2) (r : Fin 1) (t : Fin 2) :
    errataUserChannel k r t = if t = k then (errataSing k : ℂ) else 0 := rfl

/-- Stacking `errataUserChannel` across both users recovers `errataF`. -/
theorem errataUserChannel_eq_errataF (k t : Fin 2) :
    rowStackChannel errataUserChannel ⟨k, 0⟩ t = errataF k t := by
  rw [rowStackChannel_apply, errataUserChannel_apply, errataF_apply]
  by_cases htk : t = k
  · subst htk; simp
  · have hkt : k ≠ t := Ne.symm htk
    simp [htk, hkt]

/-- Every user `k : Fin 2` in the 2-user, 2-antenna counterexample satisfies `IsUserReducedSVD`. -/
theorem errata_isUserReducedSVD (k : Fin 2) :
    IsUserReducedSVD (errataUserChannel k) (1 : Matrix (Fin 1) (Fin 1) ℂ)
      (fun _ : Fin 1 ↦ errataSing k) (errataUserRightSing k) := by
  rw [isUserReducedSVD_iff]
  refine ⟨Submonoid.one_mem _, fun _ ↦ (errataSing_pos k).le, fun i j _ ↦ ?_, ?_, ?_⟩
  · fin_cases i; fin_cases j; exact le_rfl
  · ext i j
    fin_cases i; fin_cases j
    fin_cases k <;> simp [Matrix.mul_apply]
  · ext i t
    fin_cases i
    simp [Matrix.mul_apply, Finset.univ_unique]

end Carriers

/-! ### Discrepancy 1: High-noise asymptotic limit in Theorem 2.12 -/

section ErratumAsymptotic

open scoped Matrix.Norms.Frobenius

/-- Without power normalization, `arzfMatrix errataV errataSing lam → 0` as `λ → +∞` whereas
`mrtMatrix errataV * diag(4, 1) ≠ 0`, so their difference is not `O(λ⁻¹)`. -/
theorem errata_theorem_as_unnorm_not_isBigO :
    ¬ ((fun lam : ℝ ↦ arzfMatrix errataV errataSing lam -
        mrtMatrix errataV * Matrix.diagonal (fun l ↦ ((errataSing l ^ 2 : ℝ) : ℂ)))
      =O[Filter.atTop] (fun lam : ℝ ↦ lam⁻¹)) := by
  intro hBigO
  rw [Asymptotics.isBigO_iff] at hBigO
  obtain ⟨C, hEv⟩ := hBigO
  rw [Filter.eventually_atTop] at hEv
  obtain ⟨M, hM⟩ := hEv
  set lam : ℝ := max 1 (max M (|C| + 1))
  have hlam1 : 1 ≤ lam := le_max_left _ _
  have hlamM : M ≤ lam := (le_max_left _ _).trans (le_max_right _ _)
  have hlamC : |C| + 1 ≤ lam := (le_max_right _ _).trans (le_max_right _ _)
  have hlam_pos : 0 < lam := lt_of_lt_of_le zero_lt_one hlam1
  have hBound := hM lam hlamM
  have hEntry :
      ‖(arzfMatrix errataV errataSing lam -
          mrtMatrix errataV * Matrix.diagonal (fun l ↦ ((errataSing l ^ 2 : ℝ) : ℂ))) 0 0‖ ≤
        ‖arzfMatrix errataV errataSing lam -
          mrtMatrix errataV * Matrix.diagonal (fun l ↦ ((errataSing l ^ 2 : ℝ) : ℂ))‖ :=
    Matrix.norm_apply_le_frobenius_norm _ 0 0
  have hDiff00 :
      (arzfMatrix errataV errataSing lam -
          mrtMatrix errataV * Matrix.diagonal (fun l ↦ ((errataSing l ^ 2 : ℝ) : ℂ))) 0 0 =
        (((1 + lam * (2 ^ 2 : ℝ)⁻¹)⁻¹ - 4 : ℝ) : ℂ) := by
    rw [Matrix.sub_apply, errataV_def, diag2_arzfMatrix errataSing hlam_pos.le,
      mrtMatrix_def, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.diagonal_apply_eq,
      Matrix.diagonal_apply_eq]
    simp [errataSing_apply]
    norm_num
  have hNorm00 :
      3 ≤ ‖(arzfMatrix errataV errataSing lam -
          mrtMatrix errataV * Matrix.diagonal (fun l ↦ ((errataSing l ^ 2 : ℝ) : ℂ))) 0 0‖ := by
    rw [hDiff00, Complex.norm_real, Real.norm_eq_abs]
    have hpos : 0 < 1 + lam * (2 ^ 2 : ℝ)⁻¹ := by positivity
    have hle1 : (1 + lam * (2 ^ 2 : ℝ)⁻¹)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    rw [abs_of_nonpos (by linarith)]
    linarith
  have hRHS : C * ‖lam⁻¹‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hlam_pos)]
    calc C * lam⁻¹ ≤ |C| * lam⁻¹ :=
          mul_le_mul_of_nonneg_right (le_abs_self C) (inv_nonneg.mpr hlam_pos.le)
      _ ≤ |C| * (|C| + 1)⁻¹ :=
          mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hlamC) (abs_nonneg C)
      _ < 1 := by
          rw [mul_inv_lt_iff₀ (by positivity)]
          linarith
  linarith

/-- For every `0 ≤ lam`, the total-power normalized ARZF precoder on `(errataV, errataSing)` at
`P = 1` has unit squared Frobenius norm. -/
theorem errata_arzfPrecoder_normSq {lam : ℝ} (hlam : 0 ≤ lam) :
    ‖arzfPrecoder errataV errataSing lam 1‖ ^ 2 = 1 := by
  rw [arzfPrecoder_def, totalPowerNormalize_def]
  refine totalPowerScale_smul_normSq_eq ?_ zero_le_one
  intro hzero
  have h11 : arzfMatrix errataV errataSing lam 1 1 = 0 := by rw [hzero, Matrix.zero_apply]
  rw [errataV_def, diag2_arzfMatrix errataSing hlam, Matrix.diagonal_apply_eq] at h11
  simp only [errataSing_apply, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    one_pow, inv_one, mul_one, Complex.ofReal_eq_zero, inv_eq_zero] at h11
  linarith

/-- Right-multiplying the unit-power MRT precoder `mrtPrecoder errataV 1` by `diag(4, 1)` yields
squared Frobenius norm `17 / 2 ≠ 1`. -/
theorem errata_mrtPrecoder_mul_diagSq_normSq :
    ‖mrtPrecoder errataV 1 * Matrix.diagonal (fun l ↦ ((errataSing l ^ 2 : ℝ) : ℂ))‖ ^ 2 =
      17 / 2 := by
  have hV1 : (1 : Matrix (Fin 2) (Fin 2) ℂ) =
      Matrix.diagonal (fun _ : Fin 2 ↦ ((1 : ℝ) : ℂ)) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp
    · simp [hij]
  have hEq :
      mrtPrecoder errataV 1 * Matrix.diagonal (fun l ↦ ((errataSing l ^ 2 : ℝ) : ℂ)) =
        Matrix.diagonal
          (fun l : Fin 2 ↦ (((1 / Real.sqrt 2) * errataSing l ^ 2 : ℝ) : ℂ)) := by
    rw [mrtPrecoder_def, mrtMatrix_def, errataV_def, Matrix.conjTranspose_one, hV1,
      diag2_totalPowerNormalize, Matrix.diagonal_mul_diagonal]
    congr 1
    ext l
    simp only [Real.sqrt_one, one_pow, mul_one, ← Complex.ofReal_mul]
    congr 1
    norm_num
  rw [hEq, diag2_frobenius_normSq, errataSing_apply, errataSing_apply]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [mul_pow, one_div, inv_pow, Real.sq_sqrt (by norm_num)]
  norm_num

/-- With total-power normalization at `P = 1`, `‖arzfPrecoder errataV errataSing lam 1‖ = 1` for
all `lam ≥ 0` whereas `‖mrtPrecoder errataV 1 * diag(4, 1)‖ = √(17 / 2)`, so their difference is
bounded away from `0` and cannot be `O(λ⁻¹)` as `λ → +∞`. -/
theorem errata_theorem_as_norm_not_isBigO :
    ¬ ((fun lam : ℝ ↦ arzfPrecoder errataV errataSing lam 1 -
        mrtPrecoder errataV 1 * Matrix.diagonal (fun l ↦ ((errataSing l ^ 2 : ℝ) : ℂ)))
      =O[Filter.atTop] (fun lam : ℝ ↦ lam⁻¹)) := by
  intro hBigO
  rw [Asymptotics.isBigO_iff] at hBigO
  obtain ⟨C, hEv⟩ := hBigO
  rw [Filter.eventually_atTop] at hEv
  obtain ⟨M, hM⟩ := hEv
  set lam : ℝ := max 0 (max M (|C| + 1))
  have hlam0 : 0 ≤ lam := le_max_left _ _
  have hlamM : M ≤ lam := (le_max_left _ _).trans (le_max_right _ _)
  have hlamC : |C| + 1 ≤ lam := (le_max_right _ _).trans (le_max_right _ _)
  have hlam_pos : 0 < lam := lt_of_lt_of_le (by positivity) hlamC
  have hBound := hM lam hlamM
  set W1 := arzfPrecoder errataV errataSing lam 1
  set W2 := mrtPrecoder errataV 1 * Matrix.diagonal (fun l ↦ ((errataSing l ^ 2 : ℝ) : ℂ))
  have hNorm1_sq : ‖W1‖ ^ 2 = 1 := errata_arzfPrecoder_normSq hlam0
  have hNorm1 : ‖W1‖ = 1 := by nlinarith [norm_nonneg W1]
  have hNorm2_gt : 2 < ‖W2‖ := by
    rw [← Real.sqrt_sq (norm_nonneg W2), errata_mrtPrecoder_mul_diagSq_normSq]
    exact Real.lt_sqrt_of_sq_lt (by norm_num)
  have hRev : ‖W2‖ - ‖W1‖ ≤ ‖W1 - W2‖ := by
    rw [norm_sub_rev]
    exact sub_le_iff_le_add.mpr ((norm_le_norm_add_norm_sub' W2 W1).trans_eq (add_comm _ _))
  have hRHS : C * ‖lam⁻¹‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hlam_pos)]
    calc C * lam⁻¹ ≤ |C| * lam⁻¹ :=
          mul_le_mul_of_nonneg_right (le_abs_self C) (inv_nonneg.mpr hlam_pos.le)
      _ ≤ |C| * (|C| + 1)⁻¹ :=
          mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hlamC) (abs_nonneg C)
      _ < 1 := by
          rw [mul_inv_lt_iff₀ (by positivity)]
          linarith
  linarith

end ErratumAsymptotic

/-! ### Discrepancy 2: Remainder norm scaling in Lemma 2.11 -/

section ErratumResolvent

/-- Concrete full-rank Hermitian matrix `A = diag(1, 2)` for the resolvent remainder bound. -/
def errataA : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal ![1, 2]

/-- Definitional equality for `errataA`. -/
theorem errataA_def : errataA = Matrix.diagonal ![1, 2] := rfl

/-- Entrywise evaluation of `errataA`. -/
@[simp, grind =]
theorem errataA_apply (i j : Fin 2) :
    errataA i j = if i = j then (![1, 2] : Fin 2 → ℂ) i else 0 :=
  Matrix.diagonal_apply _ i j

/-- `errataA` is Hermitian. -/
theorem errataA_isHermitian : errataA.IsHermitian := by
  rw [errataA_def, Matrix.isHermitian_diagonal_iff]
  intro i
  fin_cases i <;> simp

/-- `errataA` is invertible (`IsUnit`). -/
theorem isUnit_errataA : IsUnit errataA := by
  rw [errataA_def, Matrix.isUnit_diagonal, Pi.isUnit_iff]
  intro i
  fin_cases i <;> simp

/-- Concrete full-rank Hermitian perturbation `B = I₂` for the resolvent remainder bound. -/
def errataB : Matrix (Fin 2) (Fin 2) ℂ := 1

/-- Definitional equality for `errataB`. -/
theorem errataB_def : errataB = 1 := rfl

/-- Entrywise evaluation of `errataB`. -/
@[simp, grind =]
theorem errataB_apply (i j : Fin 2) : errataB i j = if i = j then 1 else 0 :=
  Matrix.one_apply

/-- `errataB` is Hermitian. -/
theorem errataB_isHermitian : errataB.IsHermitian := by
  rw [errataB_def]
  exact Matrix.isHermitian_one

/-- `errataB` is invertible (`IsUnit`). -/
theorem isUnit_errataB : IsUnit errataB := by
  rw [errataB_def]
  exact isUnit_one

/-- Exact second-order resolvent remainder `Ξ₁(ε) = ε² (B A⁻¹)² (I + ε B A⁻¹)⁻¹`. -/
noncomputable def errataXi1 (ε : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (ε : ℂ) ^ 2 • ((errataB * errataA⁻¹) ^ 2 * (1 + (ε : ℂ) • (errataB * errataA⁻¹))⁻¹)

/-- Definitional equality for `errataXi1`. -/
theorem errataXi1_def (ε : ℝ) :
    errataXi1 ε =
      (ε : ℂ) ^ 2 • ((errataB * errataA⁻¹) ^ 2 * (1 + (ε : ℂ) • (errataB * errataA⁻¹))⁻¹) :=
  rfl

/-- Entrywise evaluation of `errataXi1`. -/
@[simp, grind =]
theorem errataXi1_apply (ε : ℝ) (i j : Fin 2) :
    errataXi1 ε i j =
      (ε : ℂ) ^ 2 *
        ((errataB * errataA⁻¹) ^ 2 * (1 + (ε : ℂ) • (errataB * errataA⁻¹))⁻¹) i j :=
  rfl

private lemma errataA_eq_diag_real :
    errataA = Matrix.diagonal (fun l : Fin 2 ↦ ((![1, 2] : Fin 2 → ℝ) l : ℂ)) := by
  rw [errataA_def]
  congr 1
  ext l
  fin_cases l <;> simp

private lemma errataXi1_eq_diagonal {ε : ℝ} (h1 : 1 + ε ≠ 0) (h2 : 2 + ε ≠ 0) :
    errataXi1 ε =
      Matrix.diagonal
        (fun l : Fin 2 ↦
          ((if l = 0 then ε ^ 2 / (1 + ε) else ε ^ 2 / (4 + 2 * ε) : ℝ) : ℂ)) := by
  have hA_ne : ∀ l : Fin 2, (![1, 2] : Fin 2 → ℝ) l ≠ 0 := by
    intro l
    fin_cases l <;> norm_num
  rw [errataXi1_def, errataB_def, Matrix.one_mul, errataA_eq_diag_real, diag2_inv hA_ne,
    pow_two (Matrix.diagonal _), Matrix.diagonal_mul_diagonal]
  have hAdd :
      (1 : Matrix (Fin 2) (Fin 2) ℂ) +
        (ε : ℂ) • Matrix.diagonal (fun l : Fin 2 ↦ ((((![1, 2] : Fin 2 → ℝ) l)⁻¹ : ℝ) : ℂ)) =
        Matrix.diagonal fun l : Fin 2 ↦ ((1 + ε * ((![1, 2] : Fin 2 → ℝ) l)⁻¹ : ℝ) : ℂ) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp
    · simp [hij]
  have hDen : ∀ l : Fin 2, 1 + ε * ((![1, 2] : Fin 2 → ℝ) l)⁻¹ ≠ 0 := by
    intro l
    fin_cases l
    · simpa using h1
    · intro hzero
      apply h2
      have hval : (![1, 2] : Fin 2 → ℝ) ⟨1, by norm_num⟩ = 2 := rfl
      rw [hval] at hzero
      linarith
  rw [hAdd, diag2_inv hDen, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_smul]
  congr 1
  ext l
  fin_cases l
  · simp [smul_eq_mul]
    ring
  · have h2C : (2 : ℂ) + ε ≠ 0 := by exact_mod_cast h2
    have h4R : (4 : ℝ) + ε * 2 ≠ 0 := fun h ↦ h2 (by linarith)
    have h4C : (4 : ℂ) + ε * 2 ≠ 0 := by exact_mod_cast h4R
    simp [smul_eq_mul]
    field_simp
    ring

/-- Exact second-order resolvent identity `(A + ε B)⁻¹ = A⁻¹ (I - ε B A⁻¹ + Ξ₁(ε))` for
`|ε| < 1`. -/
theorem errata_lem_as_resolvent {ε : ℝ} (hε : |ε| < 1) :
    (errataA + (ε : ℂ) • errataB)⁻¹ =
      errataA⁻¹ * (1 - (ε : ℂ) • (errataB * errataA⁻¹) + errataXi1 ε) := by
  have h1 : 1 + ε ≠ 0 := by linarith [(abs_lt.mp hε).1]
  have h2 : 2 + ε ≠ 0 := by linarith [(abs_lt.mp hε).1]
  have hA_ne : ∀ l : Fin 2, (![1, 2] : Fin 2 → ℝ) l ≠ 0 := by
    intro l
    fin_cases l <;> norm_num
  have hLHS : (errataA + (ε : ℂ) • errataB)⁻¹ =
      Matrix.diagonal (fun l : Fin 2 ↦ ((((![1, 2] : Fin 2 → ℝ) l + ε)⁻¹ : ℝ) : ℂ)) := by
    have hAdd : errataA + (ε : ℂ) • errataB =
        Matrix.diagonal (fun l : Fin 2 ↦ (((![1, 2] : Fin 2 → ℝ) l + ε : ℝ) : ℂ)) := by
      ext i j
      by_cases hij : i = j
      · subst hij
        fin_cases i <;> simp
      · simp [hij]
    have hDen : ∀ l : Fin 2, (![1, 2] : Fin 2 → ℝ) l + ε ≠ 0 := by
      intro l
      fin_cases l
      · simpa using h1
      · simpa using h2
    rw [hAdd, diag2_inv hDen]
  have hRHS : errataA⁻¹ * (1 - (ε : ℂ) • (errataB * errataA⁻¹) + errataXi1 ε) =
      Matrix.diagonal (fun l : Fin 2 ↦
        ((((![1, 2] : Fin 2 → ℝ) l)⁻¹ *
          (1 - ε * ((![1, 2] : Fin 2 → ℝ) l)⁻¹ +
            if l = 0 then ε ^ 2 / (1 + ε) else ε ^ 2 / (4 + 2 * ε)) : ℝ) : ℂ)) := by
    rw [errataXi1_eq_diagonal h1 h2, errataA_eq_diag_real, errataB_def, diag2_inv hA_ne,
      Matrix.one_mul]
    have hMid : (1 : Matrix (Fin 2) (Fin 2) ℂ) -
        (ε : ℂ) • Matrix.diagonal (fun l : Fin 2 ↦ ((((![1, 2] : Fin 2 → ℝ) l)⁻¹ : ℝ) : ℂ)) +
        Matrix.diagonal (fun l : Fin 2 ↦
          ((if l = 0 then ε ^ 2 / (1 + ε) else ε ^ 2 / (4 + 2 * ε) : ℝ) : ℂ)) =
        Matrix.diagonal (fun l : Fin 2 ↦
          ((1 - ε * ((![1, 2] : Fin 2 → ℝ) l)⁻¹ +
            if l = 0 then ε ^ 2 / (1 + ε) else ε ^ 2 / (4 + 2 * ε) : ℝ) : ℂ)) := by
      ext i j
      by_cases hij : i = j
      · subst hij
        simp
      · simp [hij]
    rw [hMid, Matrix.diagonal_mul_diagonal]
    congr 1
    ext l
    push_cast
    rfl
  rw [hLHS, hRHS]
  congr 1
  ext l
  fin_cases l
  · congr 1
    norm_num
    field_simp
    ring
  · congr 1
    have h4 : (4 : ℝ) + 2 * ε ≠ 0 := by linarith [(abs_lt.mp hε).1]
    norm_num
    field_simp
    ring

section FrobeniusNorm

open scoped Matrix.Norms.Frobenius

/-- In the Frobenius norm, `ε² ‖B‖² ‖A‖⁻² = (2 / 5) ε²` is strictly smaller than
`(1 / 2) ε² ≤ ‖Ξ₁(ε)‖` for every `0 < ε ≤ 1`. -/
theorem errata_lem_as_frobenius_lt {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    ε ^ 2 * ‖errataB‖ ^ 2 * ‖errataA‖⁻¹ ^ 2 < ‖errataXi1 ε‖ := by
  have h1 : 1 + ε ≠ 0 := by linarith
  have h2 : 2 + ε ≠ 0 := by linarith
  have hA_sq : ‖errataA‖ ^ 2 = 5 := by
    rw [errataA_eq_diag_real, diag2_frobenius_normSq]
    norm_num
  have hB_eq : errataB = Matrix.diagonal (fun _ : Fin 2 ↦ ((1 : ℝ) : ℂ)) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp
    · simp [hij]
  have hB_sq : ‖errataB‖ ^ 2 = 2 := by
    rw [hB_eq, diag2_frobenius_normSq]
    norm_num
  have hLHS : ε ^ 2 * ‖errataB‖ ^ 2 * ‖errataA‖⁻¹ ^ 2 = (2 / 5) * ε ^ 2 := by
    rw [inv_pow, hA_sq, hB_sq]
    ring
  have hEntry00 : ‖errataXi1 ε 0 0‖ ≤ ‖errataXi1 ε‖ :=
    Matrix.norm_apply_le_frobenius_norm (errataXi1 ε) 0 0
  have hXi00 : ‖errataXi1 ε 0 0‖ = ε ^ 2 / (1 + ε) := by
    rw [errataXi1_eq_diagonal h1 h2, Matrix.diagonal_apply_eq]
    simp only [↓reduceIte, Complex.norm_real, Real.norm_eq_abs]
    exact abs_of_pos (div_pos (sq_pos_of_pos hε0) (by linarith))
  have hLower : (1 / 2) * ε ^ 2 ≤ ‖errataXi1 ε‖ := by
    rw [hXi00] at hEntry00
    have hle : (1 / 2) * ε ^ 2 ≤ ε ^ 2 / (1 + ε) := by
      rw [le_div_iff₀ (by linarith)]
      nlinarith [sq_nonneg ε]
    exact hle.trans hEntry00
  have hStrict : (2 / 5) * ε ^ 2 < (1 / 2) * ε ^ 2 := by
    nlinarith [sq_pos_of_pos hε0]
  linarith

/-- In the Frobenius norm, the asymptotic equivalence `‖Ξ₁(ε)‖ ~ ε² ‖B‖² ‖A‖⁻²` as `ε → 0⁺`
fails: the ratio `‖Ξ₁(ε)‖ / (ε² ‖B‖² ‖A‖⁻²)` does not converge to `1`
(`lim = 5 √17 / 8 > 5 / 2 > 1`). -/
theorem errata_lem_as_not_tendsto_one_frobenius :
    ¬ Filter.Tendsto
        (fun ε : ℝ ↦ ‖errataXi1 ε‖ / (ε ^ 2 * ‖errataB‖ ^ 2 * ‖errataA‖⁻¹ ^ 2))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  intro hTend
  obtain ⟨ε, hLt, hIoc⟩ :=
    ((hTend.eventually (Iio_mem_nhds (by norm_num : (1 : ℝ) < 5 / 4))).and
      (Ioc_mem_nhdsGT zero_lt_one)).exists
  have hε0 : 0 < ε := hIoc.1
  have hε1 : ε ≤ 1 := hIoc.2
  have h1 : 1 + ε ≠ 0 := by linarith
  have h2 : 2 + ε ≠ 0 := by linarith
  have hA_sq : ‖errataA‖ ^ 2 = 5 := by
    rw [errataA_eq_diag_real, diag2_frobenius_normSq]; norm_num
  have hB_eq : errataB = Matrix.diagonal (fun _ : Fin 2 ↦ ((1 : ℝ) : ℂ)) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  have hB_sq : ‖errataB‖ ^ 2 = 2 := by
    rw [hB_eq, diag2_frobenius_normSq]; norm_num
  have hDen : ε ^ 2 * ‖errataB‖ ^ 2 * ‖errataA‖⁻¹ ^ 2 = (2 / 5) * ε ^ 2 := by
    rw [inv_pow, hA_sq, hB_sq]; ring
  have hEntry00 : ‖errataXi1 ε 0 0‖ ≤ ‖errataXi1 ε‖ :=
    Matrix.norm_apply_le_frobenius_norm (errataXi1 ε) 0 0
  have hXi00 : ‖errataXi1 ε 0 0‖ = ε ^ 2 / (1 + ε) := by
    rw [errataXi1_eq_diagonal h1 h2, Matrix.diagonal_apply_eq]
    simp only [↓reduceIte, Complex.norm_real, Real.norm_eq_abs]
    exact abs_of_pos (div_pos (sq_pos_of_pos hε0) (by linarith))
  have hLower : (1 / 2) * ε ^ 2 ≤ ‖errataXi1 ε‖ := by
    rw [hXi00] at hEntry00
    exact ((le_div_iff₀ (by linarith)).mpr (by nlinarith [sq_nonneg ε])).trans hEntry00
  have hGe : 5 / 4 ≤ ‖errataXi1 ε‖ / (ε ^ 2 * ‖errataB‖ ^ 2 * ‖errataA‖⁻¹ ^ 2) := by
    rw [hDen, le_div_iff₀ (mul_pos (by norm_num) (sq_pos_of_pos hε0))]
    linarith
  exact not_lt_of_ge hGe hLt

end FrobeniusNorm

section OperatorNorm

open scoped Matrix.Norms.L2Operator

/-- In the `ℓ²` operator norm, `ε² ‖B‖² ‖A‖⁻² = (1 / 4) ε²` is strictly smaller than
`(1 / 2) ε² ≤ ‖Ξ₁(ε)‖` for every `0 < ε ≤ 1`. -/
theorem errata_lem_as_l2_opNorm_lt {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    ε ^ 2 * ‖errataB‖ ^ 2 * ‖errataA‖⁻¹ ^ 2 < ‖errataXi1 ε‖ := by
  have h1 : 1 + ε ≠ 0 := by linarith
  have h2 : 2 + ε ≠ 0 := by linarith
  have hA_norm : ‖errataA‖ = 2 := by
    rw [errataA_def, Matrix.l2_opNorm_diagonal]
    apply le_antisymm
    · refine (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i ↦ ?_
      fin_cases i <;> norm_num
    · simpa using norm_le_pi_norm (![1, 2] : Fin 2 → ℂ) 1
  have hB_norm : ‖errataB‖ = 1 := by
    rw [errataB_def, ← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
    apply le_antisymm
    · exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ ↦ by norm_num
    · simp
  have hLHS : ε ^ 2 * ‖errataB‖ ^ 2 * ‖errataA‖⁻¹ ^ 2 = (1 / 4) * ε ^ 2 := by
    rw [hA_norm, hB_norm]
    ring
  have hXi_norm : ε ^ 2 / (1 + ε) ≤ ‖errataXi1 ε‖ := by
    rw [errataXi1_eq_diagonal h1 h2, Matrix.l2_opNorm_diagonal]
    have h0 := norm_le_pi_norm
      (fun l : Fin 2 ↦
        ((if l = 0 then ε ^ 2 / (1 + ε) else ε ^ 2 / (4 + 2 * ε) : ℝ) : ℂ)) 0
    simp only [↓reduceIte, Complex.norm_real, Real.norm_eq_abs] at h0
    rw [abs_of_pos (div_pos (sq_pos_of_pos hε0) (by linarith))] at h0
    exact h0
  have hLower : (1 / 2) * ε ^ 2 ≤ ‖errataXi1 ε‖ := by
    have hle : (1 / 2) * ε ^ 2 ≤ ε ^ 2 / (1 + ε) := by
      rw [le_div_iff₀ (by linarith)]
      nlinarith [sq_nonneg ε]
    exact hle.trans hXi_norm
  have hStrict : (1 / 4) * ε ^ 2 < (1 / 2) * ε ^ 2 := by
    nlinarith [sq_pos_of_pos hε0]
  linarith

/-- In the `ℓ²` operator norm, the asymptotic equivalence `‖Ξ₁(ε)‖ ~ ε² ‖B‖² ‖A‖⁻²` as `ε → 0⁺`
fails: the ratio `‖Ξ₁(ε)‖ / (ε² ‖B‖² ‖A‖⁻²)` does not converge to `1` (`lim = 4 ≠ 1`). -/
theorem errata_lem_as_not_tendsto_one_l2_opNorm :
    ¬ Filter.Tendsto
        (fun ε : ℝ ↦ ‖errataXi1 ε‖ / (ε ^ 2 * ‖errataB‖ ^ 2 * ‖errataA‖⁻¹ ^ 2))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  intro hTend
  obtain ⟨ε, hLt, hIoc⟩ :=
    ((hTend.eventually (Iio_mem_nhds (by norm_num : (1 : ℝ) < 2))).and
      (Ioc_mem_nhdsGT zero_lt_one)).exists
  have hε0 : 0 < ε := hIoc.1
  have hε1 : ε ≤ 1 := hIoc.2
  have h1 : 1 + ε ≠ 0 := by linarith
  have h2 : 2 + ε ≠ 0 := by linarith
  have hA_norm : ‖errataA‖ = 2 := by
    rw [errataA_def, Matrix.l2_opNorm_diagonal]
    apply le_antisymm
    · refine (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i ↦ ?_
      fin_cases i <;> norm_num
    · simpa using norm_le_pi_norm (![1, 2] : Fin 2 → ℂ) 1
  have hB_norm : ‖errataB‖ = 1 := by
    rw [errataB_def, ← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
    apply le_antisymm
    · exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ ↦ by norm_num
    · simp
  have hDen : ε ^ 2 * ‖errataB‖ ^ 2 * ‖errataA‖⁻¹ ^ 2 = (1 / 4) * ε ^ 2 := by
    rw [hA_norm, hB_norm]; ring
  have hXi_norm : ε ^ 2 / (1 + ε) ≤ ‖errataXi1 ε‖ := by
    rw [errataXi1_eq_diagonal h1 h2, Matrix.l2_opNorm_diagonal]
    have h0 := norm_le_pi_norm
      (fun l : Fin 2 ↦
        ((if l = 0 then ε ^ 2 / (1 + ε) else ε ^ 2 / (4 + 2 * ε) : ℝ) : ℂ)) 0
    simp only [↓reduceIte, Complex.norm_real, Real.norm_eq_abs] at h0
    rw [abs_of_pos (div_pos (sq_pos_of_pos hε0) (by linarith))] at h0
    exact h0
  have hLower : (1 / 2) * ε ^ 2 ≤ ‖errataXi1 ε‖ :=
    ((le_div_iff₀ (by linarith)).mpr (by nlinarith [sq_nonneg ε])).trans hXi_norm
  have hGe : 2 ≤ ‖errataXi1 ε‖ / (ε ^ 2 * ‖errataB‖ ^ 2 * ‖errataA‖⁻¹ ^ 2) := by
    rw [hDen, le_div_iff₀ (mul_pos (by norm_num) (sq_pos_of_pos hε0))]
    linarith
  exact not_lt_of_ge hGe hLt

end OperatorNorm

end ErratumResolvent

end Papers.arxiv_2107_00853
