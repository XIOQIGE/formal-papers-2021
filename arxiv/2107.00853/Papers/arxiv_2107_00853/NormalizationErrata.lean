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

public import Papers.arxiv_2107_00853.AsymptoticErrata

/-!
# Counterexamples for Power Normalization and Receiver Scaling in `arXiv:2107.00853v6`

Formal counterexamples on non-degenerate 2-user, 2-antenna `Matrix` carriers (`errataV`,
`errataSing`, `errataS`, `errataF`) for normalization and receiver-scaling discrepancies in
Sections 2.2.2–2.2.4 and 2.3.1 of Bobrov, Chinyaev, Kuznetsov, Lu, Minenkov, Troshin, Yudakov,
and Zaev (`arXiv:2107.00853v6`, `interacttfssample_cond.tex`):

1. **Power normalization scalar $\mu$ in Theorems 2.6–2.9 (lines 521–694)**:
   While `\eqref{Zero-Forcing}` (line 504), `\eqref{RZF}` (line 541), and `\eqref{ARZF}`
   (line 621) include the scalar transmit power normalization factor $\mu$ (`\eqref{mu}`, line 458),
   Theorems 2.6 (`\label{theorem_ZF}`, lines 521–526), 2.7 (`\label{theorem_RZF}`,
   lines 559–564), 2.8 (`\label{theorem_ARZF}`, lines 654–661), and 2.9 (`\eqref{ARZF-RZF}`,
   lines 689–694) keep the unnormalized precoding convention $\bm W_{ZF}^0, \bm W_{RZF}^0,
   \bm W_{ARZF}^0$ (`LinearPrecoding.lean`, `WienerPrecoding.lean`, `AdaptivePrecoding.lean`).
   In `v6`, Theorem 2.7 was updated from $\bm W_{RZF}(\bm F)$ to $\bm W_{RZF}(\bm V)$, while
   literal substitution of total-power normalized precoders at $P = 1$ still fails
   (`errata_theorem_ZF_normalized_ne`, `errata_theorem_RZF_normalized_not_min`,
   `errata_theorem_ARZF_normalized_not_min`, `errata_ARZF_RZF_normalized_ne`).
2. **Receiver gain scaling in Remark 4 `\eqref{prob_constr_opt}` (lines 589–596)**:
   In `v6`, Remark 4 `\eqref{prob_constr_opt}` was also updated from $\bm W_{RZF}(\bm F)$ to
   $\bm W_{RZF}(\bm V)$ (with $\bm G \bm H = \bm V$), while still omitting the scalar receiver
   equalization factor $\mu^{-1}$ inside the expectation of `\eqref{prob_constr_opt}`, leaving
   $\bm W_{RZF}(\bm V)$ strictly suboptimal for the literal MSE objective under $\|\bm W\|^2 \le P$
   (`errata_prob_constr_opt_literal`).

## Main declarations

- `Papers.arxiv_2107_00853.errata_theorem_ZF_normalized_ne`
- `Papers.arxiv_2107_00853.errata_theorem_RZF_normalized_not_min`
- `Papers.arxiv_2107_00853.errata_theorem_ARZF_normalized_not_min`
- `Papers.arxiv_2107_00853.errata_ARZF_RZF_normalized_ne`
- `Papers.arxiv_2107_00853.errata_prob_constr_opt_literal`

## Source correspondence

Corresponds to `interacttfssample_cond.tex` (`arXiv:2107.00853v6`):
- Theorem 2.6 (`\label{theorem_ZF}`, lines 521–526): `errata_theorem_ZF_normalized_ne`.
- Theorem 2.7 (`\label{theorem_RZF}`, lines 559–564, updated from `F` to `V` in `v6`):
  `errata_theorem_RZF_normalized_not_min`.
- Remark 4 and `\eqref{prob_constr_opt}` (lines 589–596, updated from `F` to `V` in `v6`):
  `errata_prob_constr_opt_literal`.
- Theorem 2.8 (`\label{theorem_ARZF}`, lines 654–661): `errata_theorem_ARZF_normalized_not_min`.
- Theorem 2.9 (`\eqref{ARZF-RZF}`, lines 689–694): `errata_ARZF_RZF_normalized_ne`.

## Formalization notes

All results in this module are formal counterexamples on non-degenerate `Matrix` carriers; see
`LinearPrecoding.lean`, `WienerPrecoding.lean`, and `AdaptivePrecoding.lean` for the repaired
theorems.
-/

@[expose] public section

namespace Papers.arxiv_2107_00853

open scoped ComplexConjugate Matrix Matrix.Norms.Frobenius

/-! ### Discrepancy 3: Power normalization μ in Theorems 2.6–2.9 and `\eqref{prob_constr_opt}` -/

section ErratumNormalization

private lemma diag2_zfMatrix {d : Fin 2 → ℝ} (hd : ∀ l, d l ≠ 0) :
    zfMatrix (Matrix.diagonal (fun l : Fin 2 ↦ (d l : ℂ))) =
      Matrix.diagonal (fun l : Fin 2 ↦ (((d l)⁻¹ : ℝ) : ℂ)) := by
  rw [zfMatrix_def, diag2_conjTranspose, Matrix.diagonal_mul_diagonal]
  have hSq : (Matrix.diagonal fun i ↦ (d i : ℂ) * (d i : ℂ)) =
      Matrix.diagonal fun i ↦ ((d i ^ 2 : ℝ) : ℂ) := by
    congr 1
    ext i
    push_cast
    ring
  rw [hSq, diag2_inv (fun l ↦ pow_ne_zero 2 (hd l)), Matrix.diagonal_mul_diagonal]
  congr 1
  ext l
  rw [← Complex.ofReal_mul]
  congr 1
  have hdl : d l ≠ 0 := hd l
  field_simp

private lemma diag2_rzfMatrix (d : Fin 2 → ℝ) {lam : ℝ} (hlam : 0 < lam) :
    rzfMatrix (Matrix.diagonal (fun l : Fin 2 ↦ (d l : ℂ))) lam =
      Matrix.diagonal (fun l : Fin 2 ↦ ((d l * (d l ^ 2 + lam)⁻¹ : ℝ) : ℂ)) := by
  rw [rzfMatrix_def, diag2_conjTranspose, Matrix.diagonal_mul_diagonal]
  have hAdd : (Matrix.diagonal fun i ↦ (d i : ℂ) * (d i : ℂ)) +
      (lam : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) =
      Matrix.diagonal fun i ↦ ((d i ^ 2 + lam : ℝ) : ℂ) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [sq]
    · simp [hij]
  rw [hAdd, diag2_inv (fun l ↦ by positivity), Matrix.diagonal_mul_diagonal]
  congr 1
  ext l
  simp

private lemma errataS_eq_diag_real :
    errataS = Matrix.diagonal (fun l : Fin 2 ↦ (errataSing l : ℂ)) := rfl

private lemma errataF_eq_diag_real :
    errataF = Matrix.diagonal (fun l : Fin 2 ↦ (errataSing l : ℂ)) := by
  rw [errataF_def, errataV_def, Matrix.mul_one, errataS_eq_diag_real]

private lemma errataV_eq_diag_real :
    errataV = Matrix.diagonal (fun _ : Fin 2 ↦ ((1 : ℝ) : ℂ)) := by
  ext i j
  by_cases hij : i = j
  · subst hij
    simp
  · simp [hij]

/-- With total-power normalization at `P = 1`, `‖zfPrecoder errataF 1 * errataS‖² = 8 / 5 ≠ 1 =
‖zfPrecoder errataV 1‖²`, so right multiplication by `errataS` does not preserve the normalized
ZF precoder. -/
theorem errata_theorem_ZF_normalized_ne :
    zfPrecoder errataF 1 * errataS ≠ zfPrecoder errataV 1 := by
  have hLHS : ‖zfPrecoder errataF 1 * errataS‖ ^ 2 = 8 / 5 := by
    rw [zfPrecoder_def, errataF_eq_diag_real,
      diag2_zfMatrix (fun l ↦ (errataSing_pos l).ne'), diag2_totalPowerNormalize,
      errataS_eq_diag_real]
    rw [Matrix.diagonal_mul_diagonal]
    have hDiag :
        Matrix.diagonal (fun l : Fin 2 ↦
          (((Real.sqrt 1 /
              Real.sqrt ((errataSing 0)⁻¹ ^ 2 + (errataSing 1)⁻¹ ^ 2)) *
              (errataSing l)⁻¹ : ℝ) : ℂ) * (errataSing l : ℂ)) =
          Matrix.diagonal (fun l : Fin 2 ↦
            (((Real.sqrt 1 /
                Real.sqrt ((errataSing 0)⁻¹ ^ 2 + (errataSing 1)⁻¹ ^ 2)) *
                ((errataSing l)⁻¹ * errataSing l) : ℝ) : ℂ)) := by
      congr 1
      ext l
      push_cast
      ring
    rw [hDiag, diag2_frobenius_normSq, errataSing_apply, errataSing_apply]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hSqrt5 :
        Real.sqrt ((2 : ℝ)⁻¹ ^ 2 + (1 : ℝ)⁻¹ ^ 2) = Real.sqrt 5 / 2 := by
      rw [show (2 : ℝ)⁻¹ ^ 2 + (1 : ℝ)⁻¹ ^ 2 = 5 / 4 by norm_num,
        Real.sqrt_div (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    rw [Real.sqrt_one, hSqrt5]
    have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have hne5 : Real.sqrt 5 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp
    rw [hsq5]
    norm_num
  have hRHS : ‖zfPrecoder errataV 1‖ ^ 2 = 1 := by
    rw [zfPrecoder_def, errataV_eq_diag_real, diag2_zfMatrix (fun _ ↦ one_ne_zero),
      diag2_totalPowerNormalize, diag2_frobenius_normSq]
    norm_num
  intro hEq
  rw [hEq, hRHS] at hLHS
  norm_num at hLHS

/-- With total-power normalization at `P = 1`, `rzfPrecoder errataV 1 1` has unit squared
Frobenius norm whereas `rzfMatrix errataV 1` has squared Frobenius norm `1 / 2`, so
`rzfPrecoder errataV 1 1` does not minimize `rzfObjective errataV · 1`. -/
theorem errata_theorem_RZF_normalized_not_min :
    rzfObjective errataV (rzfMatrix errataV 1) 1 <
      rzfObjective errataV (rzfPrecoder errataV 1 1) 1 := by
  have hMat_normSq : ‖rzfMatrix errataV 1‖ ^ 2 = 1 / 2 := by
    rw [errataV_eq_diag_real, diag2_rzfMatrix _ zero_lt_one, diag2_frobenius_normSq]
    norm_num
  have hMat_ne : rzfMatrix errataV 1 ≠ 0 := by
    intro h0
    rw [h0, norm_zero, sq, mul_zero] at hMat_normSq
    norm_num at hMat_normSq
  have hPrec_normSq : ‖rzfPrecoder errataV 1 1‖ ^ 2 = 1 :=
    totalPowerScale_smul_normSq_eq hMat_ne zero_le_one
  have hNe : rzfPrecoder errataV 1 1 ≠ rzfMatrix errataV 1 := by
    intro hEq
    rw [hEq, hMat_normSq] at hPrec_normSq
    norm_num at hPrec_normSq
  have hDiff_pos : 0 < ‖rzfPrecoder errataV 1 1 - rzfMatrix errataV 1‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hNe))
  have hSub := rzfObjective_sub_eq errataV (rzfPrecoder errataV 1 1) zero_lt_one
  have hTerm1 : 0 ≤ ‖errataV * (rzfPrecoder errataV 1 1 - rzfMatrix errataV 1)‖ ^ 2 :=
    sq_nonneg _
  linarith

/-- With total-power normalization at `P = 1`, `arzfPrecoder errataV errataSing 1 1` has unit
squared Frobenius norm whereas `arzfMatrix errataV errataSing 1` has squared Frobenius norm
`89 / 100`, so `arzfPrecoder errataV errataSing 1 1` does not minimize
`arzfObjective errataV errataSing · 1`. -/
theorem errata_theorem_ARZF_normalized_not_min :
    arzfObjective errataV errataSing (arzfMatrix errataV errataSing 1) 1 <
      arzfObjective errataV errataSing (arzfPrecoder errataV errataSing 1 1) 1 := by
  have hMat_normSq : ‖arzfMatrix errataV errataSing 1‖ ^ 2 = 89 / 100 := by
    rw [errataV_def, diag2_arzfMatrix errataSing zero_le_one, diag2_frobenius_normSq,
      errataSing_apply, errataSing_apply]
    norm_num
  have hPrec_normSq : ‖arzfPrecoder errataV errataSing 1 1‖ ^ 2 = 1 :=
    errata_arzfPrecoder_normSq zero_le_one
  have hNe : arzfPrecoder errataV errataSing 1 1 ≠ arzfMatrix errataV errataSing 1 := by
    intro hEq
    rw [hEq, hMat_normSq] at hPrec_normSq
    norm_num at hPrec_normSq
  have hDiff_pos :
      0 < ‖arzfPrecoder errataV errataSing 1 1 - arzfMatrix errataV errataSing 1‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hNe))
  have hSub := arzfObjective_sub_eq errataV (fun l ↦ (errataSing_pos l).ne')
    (arzfPrecoder errataV errataSing 1 1) zero_lt_one
  have hTerm1 :
      0 ≤ ‖Matrix.diagonal (fun l ↦ (errataSing l : ℂ)) *
        (errataV * (arzfPrecoder errataV errataSing 1 1 -
          arzfMatrix errataV errataSing 1))‖ ^ 2 :=
    sq_nonneg _
  linarith

/-- With total-power normalization at `P = 1`, `‖arzfPrecoder errataV errataSing 1 1‖² = 1 ≠
89 / 41 = ‖rzfPrecoder errataF 1 1 * errataS‖²`. -/
theorem errata_ARZF_RZF_normalized_ne :
    arzfPrecoder errataV errataSing 1 1 ≠ rzfPrecoder errataF 1 1 * errataS := by
  have hLHS : ‖arzfPrecoder errataV errataSing 1 1‖ ^ 2 = 1 :=
    errata_arzfPrecoder_normSq zero_le_one
  have hRHS : ‖rzfPrecoder errataF 1 1 * errataS‖ ^ 2 = 89 / 41 := by
    rw [rzfPrecoder_def, errataF_eq_diag_real, diag2_rzfMatrix _ zero_lt_one,
      diag2_totalPowerNormalize, errataS_eq_diag_real, Matrix.diagonal_mul_diagonal]
    set d : Fin 2 → ℝ := fun l ↦ errataSing l * (errataSing l ^ 2 + 1)⁻¹
    have hDiag :
        Matrix.diagonal (fun l : Fin 2 ↦
          (((Real.sqrt 1 / Real.sqrt (d 0 ^ 2 + d 1 ^ 2)) * d l : ℝ) : ℂ) *
            (errataSing l : ℂ)) =
          Matrix.diagonal (fun l : Fin 2 ↦
            (((Real.sqrt 1 / Real.sqrt (d 0 ^ 2 + d 1 ^ 2)) *
              (d l * errataSing l) : ℝ) : ℂ)) := by
      congr 1
      ext l
      push_cast
      ring
    have hSum : d 0 ^ 2 + d 1 ^ 2 = 41 / 100 := by
      simp only [d, errataSing_apply]
      norm_num
    have hSqrt : Real.sqrt (d 0 ^ 2 + d 1 ^ 2) = Real.sqrt 41 / 10 := by
      rw [hSum, Real.sqrt_div (by norm_num), show (100 : ℝ) = 10 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    rw [hDiag, diag2_frobenius_normSq, Real.sqrt_one, hSqrt]
    have hd0 : d 0 * errataSing 0 = 4 / 5 := by simp only [d, errataSing_apply]; norm_num
    have hd1 : d 1 * errataSing 1 = 1 / 2 := by simp only [d, errataSing_apply]; norm_num
    rw [hd0, hd1]
    have hsq41 : Real.sqrt 41 ^ 2 = 41 := Real.sq_sqrt (by norm_num)
    have hne41 : Real.sqrt 41 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp
    rw [hsq41]
    norm_num
  intro hEq
  rw [hEq, hRHS] at hLHS
  norm_num at hLHS

/-- For `G = I₂`, `H = errataV = I₂`, `P = 4`, and `σ = 1` (so `λ = L σ² / P = 1 / 2`), the
feasible precoder `W' = I₂` satisfies `HasTotalPower W' 4` and achieves strictly smaller
unscaled MSE `2 < 8 - 4 √2` than `rzfPrecoder errataV (1 / 2) 4`. -/
theorem errata_prob_constr_opt_literal :
    let G : Matrix (Fin 2) (Fin 2) ℂ := 1
    let H : Matrix (Fin 2) (Fin 2) ℂ := errataV
    let W' : Matrix (Fin 2) (Fin 2) ℂ := 1
    HasTotalPower W' 4 ∧
      mseObjective G H W' 1 < mseObjective G H (rzfPrecoder errataV (1 / 2) 4) 1 := by
  intro G H W'
  have hW'_diag : W' = Matrix.diagonal (fun _ : Fin 2 ↦ ((1 : ℝ) : ℂ)) :=
    errataV_eq_diag_real
  have hW'_normSq : ‖W'‖ ^ 2 = 2 := by
    rw [hW'_diag, diag2_frobenius_normSq]
    norm_num
  have hPow : HasTotalPower W' 4 :=
    (hasTotalPower_iff_frobenius_sq_le W' 4).mpr (by linarith)
  have hG_normSq : ‖G‖ ^ 2 = 2 := hW'_normSq
  have hErrW' : ‖G * H * W' - 1‖ ^ 2 = 0 := by
    have hProd : G * H * W' - 1 = 0 := by
      simp [G, H, W', errataV_def]
    rw [hProd, norm_zero, sq, mul_zero]
  have hRZF :
      rzfPrecoder errataV (1 / 2) 4 =
        Matrix.diagonal (fun _ : Fin 2 ↦ (Real.sqrt 2 : ℂ)) := by
    have hSum : ((1 : ℝ) * (1 ^ 2 + (1 / 2 : ℝ))⁻¹) ^ 2 +
        ((1 : ℝ) * (1 ^ 2 + (1 / 2 : ℝ))⁻¹) ^ 2 = 8 / 9 := by
      norm_num
    have h89 : Real.sqrt (((1 : ℝ) * (1 ^ 2 + (1 / 2 : ℝ))⁻¹) ^ 2 +
        ((1 : ℝ) * (1 ^ 2 + (1 / 2 : ℝ))⁻¹) ^ 2) = 2 * Real.sqrt 2 / 3 := by
      rw [hSum, Real.sqrt_div (by norm_num), show (8 : ℝ) = 2 ^ 2 * 2 by norm_num,
        Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num),
        show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have h4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [rzfPrecoder_def, errataV_eq_diag_real, diag2_rzfMatrix _ (by norm_num),
      diag2_totalPowerNormalize, h4, h89]
    congr 1
    ext _
    congr 1
    have h23 : (1 : ℝ) * (1 ^ 2 + (1 / 2 : ℝ))⁻¹ = 2 / 3 := by norm_num
    have hne2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    rw [h23]
    field_simp
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hErrRZF :
      ‖G * H * rzfPrecoder errataV (1 / 2) 4 - 1‖ ^ 2 = 6 - 4 * Real.sqrt 2 := by
    have hProd :
        G * H * rzfPrecoder errataV (1 / 2) 4 - 1 =
          Matrix.diagonal (fun _ : Fin 2 ↦ ((Real.sqrt 2 - 1 : ℝ) : ℂ)) := by
      have hG1 : G = 1 := rfl
      have hH1 : H = errataV := rfl
      rw [hG1, Matrix.one_mul, hH1, hRZF, errataV_def, Matrix.one_mul]
      ext i j
      by_cases hij : i = j
      · subst hij
        simp
      · simp [hij]
    rw [hProd, diag2_frobenius_normSq]
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    linarith
  have hMSE_W' : mseObjective G H W' 1 = 2 := by
    rw [mseObjective_eq_frobenius, hErrW', hG_normSq]
    ring
  have hMSE_RZF :
      mseObjective G H (rzfPrecoder errataV (1 / 2) 4) 1 = 8 - 4 * Real.sqrt 2 := by
    rw [mseObjective_eq_frobenius, hErrRZF, hG_normSq]
    ring
  have hSqrt2_ub : Real.sqrt 2 < 3 / 2 :=
    Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
  refine ⟨hPow, ?_⟩
  linarith

end ErratumNormalization

end Papers.arxiv_2107_00853
