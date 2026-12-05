module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John W. Simpson-Porco, Nima Monshizadeh,
   "Diagonal Stability of Systems with Rank-1 Interconnections and Application to Automatic
   Generation Control in Power Systems", arXiv:2105.09912v1, https://arxiv.org/abs/2105.09912.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.DiagonalStability
public import Mathlib.Analysis.Matrix.Spectrum

import PaperLib.Analysis.Matrix.RayleighBound

/-!
# Automatic Generation Control: Ideal Bias Tuning and Stability Margins

This module formalizes Sections III-E1 and III-E2 of John W. Simpson-Porco and Nima Monshizadeh,
*Diagonal Stability of Systems with Rank-1 Interconnections and Application to Automatic Generation
Control in Power Systems*, `arXiv:2105.09912v1`, including the counterexample and sharp repaired
lower bound for the uniform-bias stability margin.

For `N` control areas (`[NeZero N]`) with frequency-response characteristics `βv : Fin N → ℝ`
(`∀ k, 0 < βv k`, aggregate `β = ∑ k, βv k`) and frequency-bias gains `b : Fin N → ℝ`, the reduced
slow-timescale AGC interconnection matrix is
`B = -1 + ((∑ k, βv k)⁻¹ • (βv - b)) ⊗ᵥ (fun _ ↦ 1)`.

1. **Ideal bias tuning for non-interaction (Section III-E1)**: when area `k` sets `b k = βv k`, the
   `k`-th row of `B` reduces to `-Pi.single k 1`, decoupling `(B *ᵥ (φ - ΔPL)) k = -φ k + ΔPL k`
   from all other areas; when `b = βv` everywhere, `B = -1`.
2. **Stability margin under uniform proportional bias tuning (`b = κ • βv`, `κ > 0`, Section
   III-E2)**: with diagonal Lyapunov weights `d k = β / βv k`, the Lyapunov matrix
   `Q = -(1 / 2) • (diagonal d * B + Bᵀ * diagonal d)` satisfies the exact algebraic identities
   `Q = β • diagonal (fun k ↦ (βv k)⁻¹) - (1 - κ) • vecMulVec 1 1`
   `= (β • diagonal (fun k ↦ (βv k)⁻¹)) * (1 - ((1 - κ) / β) • vecMulVec βv 1)`, is symmetric and
   positive definite (witnessing `IsDiagonallyStableWith B d`), and the bracketed factor has
   spectrum `{1, κ}`. We prove both a concrete `Fin 2` counterexample refuting the paper's literal
   bound `(β / min_k β_k) * min κ 1` and the sharp repaired bound
   `(β / max_k β_k) * min κ 1` for Rayleigh quotients and all eigenvalues (including `λ_min(Q)`).

## Main declarations

- **Section III-E1 (Ideal Bias Tuning)**:
  `Papers.arxiv_2105_09912.agcInterconnection_row_eq_neg_single_of_eq`,
  `Papers.arxiv_2105_09912.agcInterconnection_offDiag_eq_zero_of_eq`,
  `Papers.arxiv_2105_09912.agcInterconnection_diag_eq_neg_one_of_eq`,
  `Papers.arxiv_2105_09912.agcInterconnection_mulVec_sub_apply_of_eq`,
  `Papers.arxiv_2105_09912.agcInterconnection_eq_neg_one_of_eq`.
- **Section III-E2 (Uniform Overbiasing vs. Underbiasing Stability Margin)**:
  `Papers.arxiv_2105_09912.agcUniform_diagonal_mul`,
  `Papers.arxiv_2105_09912.agcUniform_lyapunovMatrix_eq_sub`,
  `Papers.arxiv_2105_09912.agcUniform_lyapunovMatrix_eq_mul`,
  `Papers.arxiv_2105_09912.agcUniform_lyapunovMatrix_isHermitian`,
  `Papers.arxiv_2105_09912.agcUniform_lyapunovMatrix_posDef`,
  `Papers.arxiv_2105_09912.agcUniform_isDiagonallyStableWith`,
  `Papers.arxiv_2105_09912.agcUniform_bracket_mulVec_beta`,
  `Papers.arxiv_2105_09912.agcUniform_bracket_mulVec_orthog`,
  `Papers.arxiv_2105_09912.agcUniform_bracket_eigenvalue_mem`,
  `Papers.arxiv_2105_09912.agcUniform_bracket_exists_eigenvector_one`,
  `Papers.arxiv_2105_09912.agcUniform_lyapunovMatrix_quadForm_ge`,
  `Papers.arxiv_2105_09912.agcUniform_lyapunovMatrix_eigenvalue_ge`,
  `Papers.arxiv_2105_09912.agcUniform_lyapunovMatrix_min_eigenvalue_ge`,
  `Papers.arxiv_2105_09912.agcUniform_min_beta_bound_counterexample`.

## Source correspondence

Corresponds to Sections III-E1–III-E2 of `arXiv:2105.09912v1`:
- Section III-E1, Eq. (41):
  `agcInterconnection_row_eq_neg_single_of_eq`,
  `agcInterconnection_offDiag_eq_zero_of_eq`,
  `agcInterconnection_diag_eq_neg_one_of_eq`,
  `agcInterconnection_mulVec_sub_apply_of_eq`,
  `agcInterconnection_eq_neg_one_of_eq`.
- Section III-E2:
  `agcUniform_diagonal_mul`, `agcUniform_lyapunovMatrix_eq_sub`,
  `agcUniform_lyapunovMatrix_eq_mul`, `agcUniform_lyapunovMatrix_isHermitian`,
  `agcUniform_lyapunovMatrix_posDef`, `agcUniform_isDiagonallyStableWith`,
  `agcUniform_bracket_mulVec_beta`, `agcUniform_bracket_mulVec_orthog`,
  `agcUniform_bracket_eigenvalue_mem`, `agcUniform_bracket_exists_eigenvector_one`,
  `agcUniform_lyapunovMatrix_quadForm_ge`, `agcUniform_lyapunovMatrix_eigenvalue_ge`,
  `agcUniform_lyapunovMatrix_min_eigenvalue_ge`,
  `agcUniform_min_beta_bound_counterexample`.
-/

public section

namespace Papers.arxiv_2105_09912

open Matrix
open scoped Matrix ComplexOrder InnerProductSpace

/-! ### Helper lemma on strict positivity of sums over nonempty finite types -/

private lemma sum_pos_of_pos {N : ℕ} [NeZero N] {βv : Fin N → ℝ} (hβ : ∀ k, 0 < βv k) :
    0 < ∑ k, βv k :=
  Finset.sum_pos (fun k _ ↦ hβ k) Finset.univ_nonempty

/-! ### 1. Section 3.5.1 — Ideal Bias Tuning for Non-Interaction -/

section IdealTuning

variable {N : ℕ}

/-- If area `k` selects ideal frequency bias `b k = βv k`, then the `k`-th row of the reduced AGC
interconnection matrix `B = -1 + ((∑ j, βv j)⁻¹ • (βv - b)) ⊗ᵥ 1` equals `-Pi.single k 1`. -/
theorem agcInterconnection_row_eq_neg_single_of_eq {βv b : Fin N → ℝ} {k : Fin N}
    (hk : b k = βv k) :
    (-1 + vecMulVec ((∑ j, βv j)⁻¹ • (βv - b)) (fun _ : Fin N ↦ (1 : ℝ))) k =
      -Pi.single k 1 := by
  ext j
  simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.one_apply, vecMulVec_apply, Pi.smul_apply,
    Pi.sub_apply, smul_eq_mul, hk, sub_self, mul_zero, zero_mul, add_zero, Pi.neg_apply,
    Pi.single_apply]
  by_cases hkj : k = j <;> simp [hkj, eq_comm]

/-- If area `k` selects ideal frequency bias `b k = βv k`, then every off-diagonal entry in row `k`
of the reduced AGC interconnection matrix vanishes. -/
theorem agcInterconnection_offDiag_eq_zero_of_eq {βv b : Fin N → ℝ} {k j : Fin N}
    (hk : b k = βv k) (hkj : k ≠ j) :
    (-1 + vecMulVec ((∑ i, βv i)⁻¹ • (βv - b)) (fun _ : Fin N ↦ (1 : ℝ))) k j = 0 := by
  have hrow := congrFun (agcInterconnection_row_eq_neg_single_of_eq (βv := βv) (b := b) hk) j
  simpa only [Pi.neg_apply, Pi.single_eq_of_ne (Ne.symm hkj), neg_zero] using hrow

/-- If area `k` selects ideal frequency bias `b k = βv k`, then the `(k, k)` diagonal entry of the
reduced AGC interconnection matrix equals `-1`. -/
theorem agcInterconnection_diag_eq_neg_one_of_eq {βv b : Fin N → ℝ} {k : Fin N}
    (hk : b k = βv k) :
    (-1 + vecMulVec ((∑ i, βv i)⁻¹ • (βv - b)) (fun _ : Fin N ↦ (1 : ℝ))) k k = -1 := by
  have hrow := congrFun (agcInterconnection_row_eq_neg_single_of_eq (βv := βv) (b := b) hk) k
  simpa only [Pi.neg_apply, Pi.single_eq_same] using hrow

/-- Decoupling of the `k`-th reduced AGC equation under ideal bias tuning `b k = βv k`: the `k`-th
entry of `B *ᵥ (φ - ΔPL)` equals `-φ k + ΔPL k`, independent of all other areas. -/
theorem agcInterconnection_mulVec_sub_apply_of_eq {βv b φ ΔPL : Fin N → ℝ} {k : Fin N}
    (hk : b k = βv k) :
    ((-1 + vecMulVec ((∑ i, βv i)⁻¹ • (βv - b)) (fun _ : Fin N ↦ (1 : ℝ))) *ᵥ (φ - ΔPL)) k =
      -φ k + ΔPL k := by
  rw [mulVec, dotProduct]
  have hrow := agcInterconnection_row_eq_neg_single_of_eq (βv := βv) (b := b) hk
  simp only [hrow, Pi.neg_apply, Pi.sub_apply, neg_mul, Finset.sum_neg_distrib,
    Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  ring

/-- If every area selects ideal frequency bias `b k = βv k`, then the reduced AGC interconnection
matrix equals `-1`, rendering all AGC loops mutually non-interacting. -/
theorem agcInterconnection_eq_neg_one_of_eq {βv b : Fin N → ℝ} (hb : ∀ k, b k = βv k) :
    (-1 + vecMulVec ((∑ i, βv i)⁻¹ • (βv - b)) (fun _ : Fin N ↦ (1 : ℝ))) =
      (-1 : Matrix (Fin N) (Fin N) ℝ) := by
  ext k j
  have hrow := congrFun (agcInterconnection_row_eq_neg_single_of_eq (βv := βv) (b := b) (hb k)) j
  rw [hrow]
  simp only [Pi.neg_apply, Pi.single_apply, Matrix.neg_apply, Matrix.one_apply]
  by_cases hkj : k = j <;> simp [hkj, eq_comm]

end IdealTuning

/-! ### 2. Section 3.5.2 — Stability Margin with Overbiasing vs. Underbiasing -/

section Overbiasing

variable {N : ℕ}

/-- Under uniform proportional bias tuning `b = κ • βv` and Lyapunov weight vector
`d k = (∑ j, βv j) / βv k`, the product `diagonal d * B` equals
`-(β • diagonal (fun k ↦ (βv k)⁻¹)) + (1 - κ) • (1 ⊗ᵥ 1)`. -/
theorem agcUniform_diagonal_mul [NeZero N] {βv : Fin N → ℝ} (hβ : ∀ k, 0 < βv k) (κ : ℝ) :
    let β := ∑ k, βv k
    let B : Matrix (Fin N) (Fin N) ℝ :=
      -1 + vecMulVec (β⁻¹ • (βv - κ • βv)) (fun _ ↦ 1)
    diagonal (fun k ↦ β / βv k) * B =
      -(β • diagonal (fun k ↦ (βv k)⁻¹)) +
        (1 - κ) • vecMulVec (fun _ : Fin N ↦ (1 : ℝ)) (fun _ : Fin N ↦ (1 : ℝ)) := by
  intro β B
  have hβpos : 0 < β := sum_pos_of_pos hβ
  have hβne : β ≠ 0 := hβpos.ne'
  ext i j
  have hi : βv i ≠ 0 := (hβ i).ne'
  simp only [B, diagonal_mul, Matrix.add_apply, Matrix.neg_apply, Matrix.one_apply, vecMulVec_apply,
    Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Matrix.smul_apply, diagonal_apply]
  split_ifs with hij
  · subst hij
    field_simp [hβne, hi]
  · field_simp [hβne, hi]
    ring

/-- Under uniform proportional bias tuning `b = κ • βv`, the symmetric Lyapunov matrix
`Q = -(1 / 2) • (diagonal d * B + Bᵀ * diagonal d)` with `d k = β / βv k` simplifies to
`β • diagonal (fun k ↦ (βv k)⁻¹) - (1 - κ) • (1 ⊗ᵥ 1)`. -/
theorem agcUniform_lyapunovMatrix_eq_sub [NeZero N] {βv : Fin N → ℝ} (hβ : ∀ k, 0 < βv k)
    (κ : ℝ) :
    let β := ∑ k, βv k
    let B : Matrix (Fin N) (Fin N) ℝ :=
      -1 + vecMulVec (β⁻¹ • (βv - κ • βv)) (fun _ ↦ 1)
    let D := diagonal (fun k ↦ β / βv k)
    (-(1 / 2 : ℝ)) • (D * B + Bᵀ * D) =
      β • diagonal (fun k ↦ (βv k)⁻¹) -
        (1 - κ) • vecMulVec (fun _ : Fin N ↦ (1 : ℝ)) (fun _ : Fin N ↦ (1 : ℝ)) := by
  intro β B D
  have hDB : D * B =
      -(β • diagonal (fun k ↦ (βv k)⁻¹)) +
        (1 - κ) • vecMulVec (fun _ : Fin N ↦ (1 : ℝ)) (fun _ : Fin N ↦ (1 : ℝ)) :=
    agcUniform_diagonal_mul hβ κ
  have hBT : Bᵀ * D = (D * B)ᵀ := by
    rw [transpose_mul, diagonal_transpose]
  have hsymm : (D * B)ᵀ = D * B := by
    rw [hDB]
    ext i j
    simp only [transpose_apply, Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply,
      diagonal_apply, vecMulVec_apply]
    by_cases hij : i = j
    · subst hij; rfl
    · simp [hij, Ne.symm hij]
  rw [hBT, hsymm, hDB]
  ext i j
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.neg_apply, Matrix.sub_apply, smul_eq_mul]
  ring

/-- Factorization of the uniform-tuning Lyapunov matrix `Q` as the product of
`β • diagonal (fun k ↦ (βv k)⁻¹)` and the rank-one perturbation
`1 - ((1 - κ) / β) • (βv ⊗ᵥ 1)`. -/
theorem agcUniform_lyapunovMatrix_eq_mul [NeZero N] {βv : Fin N → ℝ} (hβ : ∀ k, 0 < βv k)
    (κ : ℝ) :
    let β := ∑ k, βv k
    let Q : Matrix (Fin N) (Fin N) ℝ :=
      β • diagonal (fun k ↦ (βv k)⁻¹) -
        (1 - κ) • vecMulVec (fun _ : Fin N ↦ (1 : ℝ)) (fun _ : Fin N ↦ (1 : ℝ))
    Q = (β • diagonal (fun k ↦ (βv k)⁻¹)) *
      (1 - ((1 - κ) / β) • vecMulVec βv (fun _ : Fin N ↦ (1 : ℝ))) := by
  intro β Q
  have hβne : β ≠ 0 := (sum_pos_of_pos hβ).ne'
  rw [smul_mul]
  ext i j
  have hi : βv i ≠ 0 := (hβ i).ne'
  simp only [Q, Matrix.sub_apply, Matrix.smul_apply, diagonal_apply, vecMulVec_apply, diagonal_mul,
    Matrix.one_apply, smul_eq_mul]
  split_ifs with hij
  · subst hij
    field_simp [hβne, hi]
  · field_simp [hβne, hi]
    ring

/-- The uniform-tuning Lyapunov matrix `Q = β • diagonal (fun k ↦ (βv k)⁻¹) - (1 - κ) • (1 ⊗ᵥ 1)`
is symmetric (`IsHermitian`). -/
theorem agcUniform_lyapunovMatrix_isHermitian (βv : Fin N → ℝ) (κ : ℝ) :
    ((∑ k, βv k) • diagonal (fun k ↦ (βv k)⁻¹) -
      (1 - κ) • vecMulVec (fun _ : Fin N ↦ (1 : ℝ)) (fun _ : Fin N ↦ (1 : ℝ))).IsHermitian := by
  rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]
  ext i j
  simp only [transpose_apply, Matrix.sub_apply, Matrix.smul_apply, diagonal_apply, vecMulVec_apply]
  by_cases hij : i = j
  · subst hij; rfl
  · simp [hij, Ne.symm hij]

/-- Weighted Cauchy–Schwarz bound for the uniform-tuning quadratic form:
`(∑ k, v k) ^ 2 ≤ (∑ k, βv k) * ∑ k, (v k) ^ 2 / βv k` whenever every `βv k > 0`. -/
private lemma sq_sum_le_sum_mul_sum_sq_div {βv : Fin N → ℝ} (hβ : ∀ k, 0 < βv k)
    (v : Fin N → ℝ) :
    (∑ k, v k) ^ 2 ≤ (∑ k, βv k) * ∑ k, (v k) ^ 2 / βv k := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (s := Finset.univ)
    (f := fun k : Fin N ↦ Real.sqrt (βv k))
    (g := fun k : Fin N ↦ v k / Real.sqrt (βv k))
  have hlhs : ∑ k : Fin N, Real.sqrt (βv k) * (v k / Real.sqrt (βv k)) = ∑ k, v k := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hsqrt : Real.sqrt (βv k) ≠ 0 := (Real.sqrt_pos.mpr (hβ k)).ne'
    field_simp [hsqrt]
  have hrhs₁ : ∑ k : Fin N, Real.sqrt (βv k) ^ 2 = ∑ k, βv k :=
    Finset.sum_congr rfl fun k _ ↦ Real.sq_sqrt (hβ k).le
  have hrhs₂ : ∑ k : Fin N, (v k / Real.sqrt (βv k)) ^ 2 = ∑ k, (v k) ^ 2 / βv k := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [div_pow, Real.sq_sqrt (hβ k).le]
  simpa only [hlhs, hrhs₁, hrhs₂] using hcs

private lemma agcUniform_lyapunovMatrix_quadForm_eq (βv : Fin N → ℝ) (κ : ℝ) (v : Fin N → ℝ) :
    let β := ∑ k, βv k
    let Q : Matrix (Fin N) (Fin N) ℝ :=
      β • diagonal (fun k ↦ (βv k)⁻¹) -
        (1 - κ) • vecMulVec (fun _ : Fin N ↦ (1 : ℝ)) (fun _ : Fin N ↦ (1 : ℝ))
    v ⬝ᵥ (Q *ᵥ v) = β * (∑ k, (v k) ^ 2 / βv k) - (1 - κ) * (∑ k, v k) ^ 2 := by
  intro β Q
  simp only [Q, sub_mulVec, smul_mulVec, vecMulVec_mulVec, op_smul_eq_smul, dotProduct_sub,
    dotProduct_smul, smul_eq_mul]
  have h1 : v ⬝ᵥ ((diagonal (fun k ↦ (βv k)⁻¹)) *ᵥ v) = ∑ k, (v k) ^ 2 / βv k := by
    simp only [mulVec_diagonal, dotProduct]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  have h2 : ((fun _ : Fin N ↦ (1 : ℝ)) ⬝ᵥ v) * (v ⬝ᵥ fun _ : Fin N ↦ (1 : ℝ)) =
      (∑ k, v k) ^ 2 := by
    simp only [dotProduct, one_mul, mul_one, sq]
  rw [h1, h2]

/-- **Repaired stability-margin quadratic-form lower bound**: under uniform proportional bias tuning
`b = κ • βv` with `κ > 0` and `∀ k, 0 < βv k`, the Lyapunov matrix
`Q = β • diagonal (fun k ↦ (βv k)⁻¹) - (1 - κ) • (1 ⊗ᵥ 1)` satisfies
`((β / max_k βv k) * min κ 1) * (v ⬝ᵥ v) ≤ v ⬝ᵥ (Q *ᵥ v)` for every `v : Fin N → ℝ`. -/
theorem agcUniform_lyapunovMatrix_quadForm_ge [NeZero N] {βv : Fin N → ℝ} (hβ : ∀ k, 0 < βv k)
    {κ : ℝ} (hκ : 0 < κ) (v : Fin N → ℝ) :
    let β := ∑ k, βv k
    let βmax := Finset.univ.sup' Finset.univ_nonempty βv
    let Q : Matrix (Fin N) (Fin N) ℝ :=
      β • diagonal (fun k ↦ (βv k)⁻¹) -
        (1 - κ) • vecMulVec (fun _ : Fin N ↦ (1 : ℝ)) (fun _ : Fin N ↦ (1 : ℝ))
    ((β / βmax) * min κ 1) * (v ⬝ᵥ v) ≤ v ⬝ᵥ (Q *ᵥ v) := by
  intro β βmax Q
  have hβpos : 0 < β := sum_pos_of_pos hβ
  have hβmax_pos : 0 < βmax :=
    lt_of_lt_of_le (hβ 0) (Finset.le_sup' (f := βv) (Finset.mem_univ (0 : Fin N)))
  have hdiag : (v ⬝ᵥ v) / βmax ≤ ∑ k, (v k) ^ 2 / βv k := by
    rw [dotProduct, Finset.sum_div]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    rw [← sq]
    have hle : βv k ≤ βmax := Finset.le_sup' (f := βv) (Finset.mem_univ k)
    exact div_le_div_of_nonneg_left (sq_nonneg (v k)) (hβ k) hle
  rw [agcUniform_lyapunovMatrix_quadForm_eq]
  have hstep : min κ 1 * (β * ∑ k, (v k) ^ 2 / βv k) ≤
      β * (∑ k, (v k) ^ 2 / βv k) - (1 - κ) * (∑ k, v k) ^ 2 := by
    by_cases hκ1 : 1 ≤ κ
    · rw [min_eq_right hκ1, one_mul]
      have hneg : (1 - κ) * (∑ k, v k) ^ 2 ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
      linarith
    · push Not at hκ1
      rw [min_eq_left hκ1.le]
      have hcs := sq_sum_le_sum_mul_sum_sq_div hβ v
      have hmul : (1 - κ) * (∑ k, v k) ^ 2 ≤
          (1 - κ) * (β * ∑ k, (v k) ^ 2 / βv k) :=
        mul_le_mul_of_nonneg_left hcs (by linarith)
      linarith
  have hmin_pos : 0 ≤ min κ 1 := le_min hκ.le zero_le_one
  have hmul2 : (β / βmax) * min κ 1 * (v ⬝ᵥ v) ≤ min κ 1 * (β * ∑ k, (v k) ^ 2 / βv k) := by
    have h1 : β * ((v ⬝ᵥ v) / βmax) ≤ β * ∑ k, (v k) ^ 2 / βv k :=
      mul_le_mul_of_nonneg_left hdiag hβpos.le
    have h2 : min κ 1 * (β * ((v ⬝ᵥ v) / βmax)) ≤ min κ 1 * (β * ∑ k, (v k) ^ 2 / βv k) :=
      mul_le_mul_of_nonneg_left h1 hmin_pos
    calc
      (β / βmax) * min κ 1 * (v ⬝ᵥ v) = min κ 1 * (β * ((v ⬝ᵥ v) / βmax)) := by ring
      _ ≤ min κ 1 * (β * ∑ k, (v k) ^ 2 / βv k) := h2
  exact hmul2.trans hstep

/-- The uniform-tuning Lyapunov matrix `Q` is positive definite for all `κ > 0` and positive
frequency characteristics `βv`. -/
theorem agcUniform_lyapunovMatrix_posDef [NeZero N] {βv : Fin N → ℝ} (hβ : ∀ k, 0 < βv k)
    {κ : ℝ} (hκ : 0 < κ) :
    ((∑ k, βv k) • diagonal (fun k ↦ (βv k)⁻¹) -
      (1 - κ) • vecMulVec (fun _ : Fin N ↦ (1 : ℝ)) (fun _ : Fin N ↦ (1 : ℝ))).PosDef := by
  refine (posDef_iff_dotProduct_mulVec).2
    ⟨agcUniform_lyapunovMatrix_isHermitian βv κ, fun v hv ↦ ?_⟩
  have hβpos : 0 < ∑ k, βv k := sum_pos_of_pos hβ
  have hβmax_pos : 0 < Finset.univ.sup' Finset.univ_nonempty βv :=
    lt_of_lt_of_le (hβ 0) (Finset.le_sup' (f := βv) (Finset.mem_univ (0 : Fin N)))
  have hcoef : 0 < ((∑ k, βv k) / Finset.univ.sup' Finset.univ_nonempty βv) * min κ 1 :=
    mul_pos (div_pos hβpos hβmax_pos) (lt_min hκ zero_lt_one)
  have hvv : 0 < v ⬝ᵥ v := by
    have ⟨k, hk⟩ : ∃ k, v k ≠ 0 := Function.ne_iff.mp hv
    exact Finset.sum_pos' (fun j _ ↦ mul_self_nonneg (v j))
      ⟨k, Finset.mem_univ k, mul_self_pos.mpr hk⟩
  have hbound := agcUniform_lyapunovMatrix_quadForm_ge hβ hκ v
  simpa only [star_trivial] using lt_of_lt_of_le (mul_pos hcoef hvv) hbound

/-- Under uniform proportional bias tuning `b = κ • βv` (`κ > 0`), the reduced AGC interconnection
matrix `B` is diagonally stable with explicit weight vector `d k = β / βv k`. -/
theorem agcUniform_isDiagonallyStableWith [NeZero N] {βv : Fin N → ℝ} (hβ : ∀ k, 0 < βv k)
    {κ : ℝ} (hκ : 0 < κ) :
    let β := ∑ k, βv k
    let B : Matrix (Fin N) (Fin N) ℝ :=
      -1 + vecMulVec (β⁻¹ • (βv - κ • βv)) (fun _ ↦ 1)
    B.IsDiagonallyStableWith (fun k ↦ β / βv k) := by
  intro β B
  have hβpos : 0 < β := sum_pos_of_pos hβ
  rw [isDiagonallyStableWith_iff]
  refine ⟨fun k ↦ div_pos hβpos (hβ k), ?_⟩
  have hQ : -(Bᵀ * diagonal (fun k ↦ β / βv k) + diagonal (fun k ↦ β / βv k) * B) =
      (2 : ℝ) • (β • diagonal (fun k ↦ (βv k)⁻¹) -
        (1 - κ) • vecMulVec (fun _ : Fin N ↦ (1 : ℝ)) (fun _ : Fin N ↦ (1 : ℝ))) := by
    have hhalf := agcUniform_lyapunovMatrix_eq_sub hβ κ
    have hmul : (2 : ℝ) • ((-(1 / 2 : ℝ)) •
        (diagonal (fun k ↦ β / βv k) * B + Bᵀ * diagonal (fun k ↦ β / βv k))) =
        (2 : ℝ) • (β • diagonal (fun k ↦ (βv k)⁻¹) -
          (1 - κ) • vecMulVec (fun _ : Fin N ↦ (1 : ℝ)) (fun _ : Fin N ↦ (1 : ℝ))) :=
      congrArg (fun M : Matrix (Fin N) (Fin N) ℝ ↦ (2 : ℝ) • M) hhalf
    have h2 : (2 : ℝ) • ((-(1 / 2 : ℝ)) •
        (diagonal (fun k ↦ β / βv k) * B + Bᵀ * diagonal (fun k ↦ β / βv k))) =
        -(Bᵀ * diagonal (fun k ↦ β / βv k) + diagonal (fun k ↦ β / βv k) * B) := by
      rw [smul_smul]
      norm_num
    rw [← h2, hmul]
  rw [hQ]
  exact (agcUniform_lyapunovMatrix_posDef hβ hκ).smul zero_lt_two

/-- The frequency-characteristic vector `βv` is an eigenvector of the bracketed factor
`M = 1 - ((1 - κ) / β) • (βv ⊗ᵥ 1)` with eigenvalue `κ`. -/
theorem agcUniform_bracket_mulVec_beta [NeZero N] {βv : Fin N → ℝ} (hβ : ∀ k, 0 < βv k) (κ : ℝ) :
    let β := ∑ k, βv k
    (1 - ((1 - κ) / β) • vecMulVec βv (fun _ : Fin N ↦ (1 : ℝ))) *ᵥ βv = κ • βv := by
  intro β
  have hβne : β ≠ 0 := (sum_pos_of_pos hβ).ne'
  ext i
  have hdot : (fun _ : Fin N ↦ (1 : ℝ)) ⬝ᵥ βv = β := by
    simp only [β, dotProduct, one_mul]
  simp only [sub_mulVec, one_mulVec, smul_mulVec, vecMulVec_mulVec, op_smul_eq_smul, hdot,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  field_simp [hβne]
  ring

/-- Every vector `v` with zero coordinate sum (`∑ k, v k = 0`) is fixed by the bracketed factor
`M = 1 - ((1 - κ) / β) • (βv ⊗ᵥ 1)`, i.e., is an eigenvector with eigenvalue `1` when nonzero. -/
theorem agcUniform_bracket_mulVec_orthog (βv : Fin N → ℝ) (κ : ℝ) {v : Fin N → ℝ}
    (hv : ∑ k, v k = 0) :
    let β := ∑ k, βv k
    (1 - ((1 - κ) / β) • vecMulVec βv (fun _ : Fin N ↦ (1 : ℝ))) *ᵥ v = v := by
  intro β
  have hdot : (fun _ : Fin N ↦ (1 : ℝ)) ⬝ᵥ v = 0 := by
    simpa only [dotProduct, one_mul] using hv
  simp only [sub_mulVec, one_mulVec, smul_mulVec, vecMulVec_mulVec, op_smul_eq_smul, hdot,
    zero_smul, smul_zero, sub_zero]

/-- Every real eigenvalue `μ` of the bracketed factor `M = 1 - ((1 - κ) / β) • (βv ⊗ᵥ 1)` equals
either `1` or `κ`. -/
theorem agcUniform_bracket_eigenvalue_mem [NeZero N] {βv : Fin N → ℝ} (hβ : ∀ k, 0 < βv k)
    (κ μ : ℝ) {v : Fin N → ℝ} (hv : v ≠ 0)
    (heig : (1 - ((1 - κ) / ∑ k, βv k) • vecMulVec βv (fun _ : Fin N ↦ (1 : ℝ))) *ᵥ v = μ • v) :
    μ = 1 ∨ μ = κ := by
  set β := ∑ k, βv k
  have hβne : β ≠ 0 := (sum_pos_of_pos hβ).ne'
  by_cases hsum : ∑ k, v k = 0
  · left
    have hfix := agcUniform_bracket_mulVec_orthog βv κ hsum
    rw [hfix] at heig
    have ⟨k, hk⟩ : ∃ k, v k ≠ 0 := Function.ne_iff.mp hv
    have hk' := congrFun heig k
    simp only [Pi.smul_apply, smul_eq_mul] at hk'
    exact mul_right_cancel₀ hk (by linarith)
  · right
    have hsum_eq : ∑ i, ((1 - ((1 - κ) / β) • vecMulVec βv (fun _ : Fin N ↦ (1 : ℝ))) *ᵥ v) i =
        ∑ i, (μ • v) i := by
      rw [heig]
    have hlhs : ∑ i, ((1 - ((1 - κ) / β) • vecMulVec βv (fun _ : Fin N ↦ (1 : ℝ))) *ᵥ v) i =
        κ * ∑ k, v k := by
      have hdot : (fun _ : Fin N ↦ (1 : ℝ)) ⬝ᵥ v = ∑ k, v k := by
        simp only [dotProduct, one_mul]
      simp only [sub_mulVec, one_mulVec, smul_mulVec, vecMulVec_mulVec, op_smul_eq_smul, hdot,
        Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
      change (∑ x, v x) - ((1 - κ) / β) * ((∑ x, v x) * β) = κ * ∑ x, v x
      field_simp [hβne]
      ring
    have hrhs : ∑ i, (μ • v) i = μ * ∑ k, v k := by
      simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    rw [hlhs, hrhs] at hsum_eq
    exact mul_right_cancel₀ hsum hsum_eq.symm

/-- For `2 ≤ N`, the bracketed factor `M = 1 - ((1 - κ) / β) • (βv ⊗ᵥ 1)` admits an explicit
nonzero eigenvector with eigenvalue `1`. -/
theorem agcUniform_bracket_exists_eigenvector_one (hN : 2 ≤ N) (βv : Fin N → ℝ) (κ : ℝ) :
    ∃ v : Fin N → ℝ, v ≠ 0 ∧
      (1 - ((1 - κ) / ∑ k, βv k) • vecMulVec βv (fun _ : Fin N ↦ (1 : ℝ))) *ᵥ v = v := by
  let i0 : Fin N := ⟨0, by omega⟩
  let i1 : Fin N := ⟨1, by omega⟩
  have hne : i0 ≠ i1 := by
    intro h
    have := congrArg Fin.val h
    simp [i0, i1] at this
  refine ⟨Pi.single i0 (1 : ℝ) - Pi.single i1 1, ?_, ?_⟩
  · intro hv
    have h0 := congrFun hv i0
    simp only [Pi.sub_apply, Pi.single_eq_same, Pi.single_eq_of_ne hne, sub_zero,
      Pi.zero_apply, one_ne_zero] at h0
  · apply agcUniform_bracket_mulVec_orthog
    simp only [Pi.sub_apply, Finset.sum_sub_distrib, Finset.sum_pi_single', Finset.mem_univ,
      ↓reduceIte, sub_self]

/-- **Repaired spectral lower bound (all eigenvalues)**: every real eigenvalue `μ` of the
uniform-tuning Lyapunov matrix `Q` satisfies `(β / max_k βv k) * min κ 1 ≤ μ`. -/
theorem agcUniform_lyapunovMatrix_eigenvalue_ge [NeZero N] {βv : Fin N → ℝ} (hβ : ∀ k, 0 < βv k)
    {κ : ℝ} (hκ : 0 < κ) {μ : ℝ} {v : Fin N → ℝ} (hv : v ≠ 0)
    (heig : ((∑ k, βv k) • diagonal (fun k ↦ (βv k)⁻¹) -
      (1 - κ) • vecMulVec (fun _ : Fin N ↦ (1 : ℝ)) (fun _ : Fin N ↦ (1 : ℝ))) *ᵥ v = μ • v) :
    ((∑ k, βv k) / Finset.univ.sup' Finset.univ_nonempty βv) * min κ 1 ≤ μ := by
  have hbound := agcUniform_lyapunovMatrix_quadForm_ge hβ hκ v
  dsimp only at hbound
  rw [heig, dotProduct_smul, smul_eq_mul] at hbound
  have hvv : 0 < v ⬝ᵥ v := by
    have ⟨k, hk⟩ : ∃ k, v k ≠ 0 := Function.ne_iff.mp hv
    exact Finset.sum_pos' (fun j _ ↦ mul_self_nonneg (v j))
      ⟨k, Finset.mem_univ k, mul_self_pos.mpr hk⟩
  exact le_of_mul_le_mul_right hbound hvv

/-- **Repaired minimum-eigenvalue stability margin**: the smallest eigenvalue `λ_min(Q)` of the
symmetric uniform-tuning Lyapunov matrix `Q` (in Mathlib's decreasing `IsHermitian.eigenvalues₀`
enumeration) satisfies `(β / max_k βv k) * min κ 1 ≤ λ_min(Q)`. -/
theorem agcUniform_lyapunovMatrix_min_eigenvalue_ge [NeZero N] {βv : Fin N → ℝ}
    (hβ : ∀ k, 0 < βv k) {κ : ℝ} (hκ : 0 < κ) :
    let Q : Matrix (Fin N) (Fin N) ℝ :=
      (∑ k, βv k) • diagonal (fun k ↦ (βv k)⁻¹) -
        (1 - κ) • vecMulVec (fun _ : Fin N ↦ (1 : ℝ)) (fun _ : Fin N ↦ (1 : ℝ))
    let hQ : Q.IsHermitian := agcUniform_lyapunovMatrix_isHermitian βv κ
    ((∑ k, βv k) / Finset.univ.sup' Finset.univ_nonempty βv) * min κ 1 ≤
      hQ.eigenvalues₀ ⟨Fintype.card (Fin N) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := by
  intro Q hQ
  set idx : Fin (Fintype.card (Fin N)) :=
    ⟨Fintype.card (Fin N) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  let u : EuclideanSpace ℝ (Fin N) := hQ.eigenvectorBasis (Fintype.equivOfCardEq
    (Fintype.card_fin (Fintype.card (Fin N))) idx)
  have hu_norm : ‖u‖ = 1 :=
    hQ.eigenvectorBasis.orthonormal.1 _
  have hu_ne : (u : Fin N → ℝ) ≠ 0 := by
    intro h0
    have : ‖u‖ = 0 := by
      rw [EuclideanSpace.norm_eq]
      simp [h0]
    linarith
  have heig_vec : Q *ᵥ (u : Fin N → ℝ) = hQ.eigenvalues₀ idx • (u : Fin N → ℝ) := by
    have hmul := hQ.mulVec_eigenvectorBasis
      (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin N))) idx)
    have hev : hQ.eigenvalues
        (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin N))) idx) =
        hQ.eigenvalues₀ idx := by
      simp only [IsHermitian.eigenvalues, Equiv.symm_apply_apply]
    simpa only [hev] using hmul
  exact agcUniform_lyapunovMatrix_eigenvalue_ge hβ hκ hu_ne heig_vec

/-- **Counterexample to the literal `min_k β_k` lower bound**: for `N = 2`,
`βv = ![1, 3]`, and `κ = 2`, the uniform-tuning Lyapunov matrix `Q` has unit vector `v = ![0, 1]`
with Rayleigh quotient `v ⬝ᵥ (Q *ᵥ v) = 7 / 3`, strictly smaller than
`(β / min_k βv k) * min κ 1 = 4`, so `λ_min(Q) ≤ 7 / 3 < 4`. -/
theorem agcUniform_min_beta_bound_counterexample :
    let βv : Fin 2 → ℝ := ![1, 3]
    let κ : ℝ := 2
    let β := ∑ k, βv k
    let βmin := Finset.univ.inf' Finset.univ_nonempty βv
    let Q : Matrix (Fin 2) (Fin 2) ℝ :=
      β • diagonal (fun k ↦ (βv k)⁻¹) -
        (1 - κ) • vecMulVec (fun _ : Fin 2 ↦ (1 : ℝ)) (fun _ : Fin 2 ↦ (1 : ℝ))
    let hQ : Q.IsHermitian := agcUniform_lyapunovMatrix_isHermitian βv κ
    (∀ k, 0 < βv k) ∧ 0 < κ ∧
      hQ.eigenvalues₀ ⟨Fintype.card (Fin 2) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ ≤
        (7 / 3 : ℝ) ∧
      (7 / 3 : ℝ) < (β / βmin) * min κ 1 := by
  intro βv κ β βmin Q hQ
  have hβpos : ∀ k : Fin 2, 0 < βv k := by
    intro k
    fin_cases k <;> norm_num [βv]
  have hβ_eq : β = 4 := by
    simp only [β, Fin.sum_univ_two, βv, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hβmin_eq : βmin = 1 := by
    have h1 : βmin ≤ 1 := by
      simpa [βv] using Finset.inf'_le (f := βv) (Finset.mem_univ (0 : Fin 2))
    have h2 : (1 : ℝ) ≤ βmin := by
      refine Finset.le_inf' Finset.univ_nonempty βv fun k _ ↦ ?_
      fin_cases k <;> norm_num [βv]
    linarith
  have hrhs : (β / βmin) * min κ 1 = 4 := by
    rw [hβ_eq, hβmin_eq]
    norm_num [κ]
  let x : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![0, 1]
  have hx_norm : ‖x‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_two, x, WithLp.equiv_symm_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Real.norm_eq_abs, abs_zero, abs_one]
    norm_num
  have hray := hQ.eigenvalues₀_last_mul_norm_sq_le_inner_toEuclideanLin x
  rw [hx_norm, mul_one] at hray
  have hinner : ⟪x, Q.toEuclideanLin x⟫_ℝ = 7 / 3 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    have hlin : (Q.toEuclideanLin x).ofLp = Q *ᵥ ![0, 1] := rfl
    have hx : x.ofLp = ![0, 1] := rfl
    rw [hlin, hx]
    simp only [star_trivial, dotProduct, mulVec, Fin.sum_univ_two, Q, Matrix.sub_apply,
      Matrix.smul_apply, diagonal_apply, vecMulVec_apply, hβ_eq, κ, βv, Matrix.cons_val_zero,
      Matrix.cons_val_one, smul_eq_mul]
    norm_num
  refine ⟨hβpos, by norm_num [κ], ?_, ?_⟩
  · linarith
  · rw [hrhs]; norm_num

end Overbiasing

end Papers.arxiv_2105_09912
