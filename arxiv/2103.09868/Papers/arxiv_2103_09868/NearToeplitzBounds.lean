module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bakytzhan Kurmanbek, Yogi Erlangga, and
   Yerlan Amanbek, "Inverse properties of a class of seven-diagonal (near) Toeplitz matrices",
   arXiv:2103.09868 (v1), https://arxiv.org/abs/2103.09868. Original paper copyright (c) 2021
   Bakytzhan Kurmanbek, Yogi Erlangga, and Yerlan Amanbek, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5, see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   licensors is implied. See README.md.
-/

public import Papers.arxiv_2103_09868.NearToeplitz
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Near-Toeplitz Induced `ℓ_p` Norm Bounds and Clamped-Beam Non-Vacuity

Row-sum decomposition, induced `ℓ_p` operator-norm bounds (`p ∈ {1, 2, ⊤}`), and clamped-beam
fixed-point convergence at `n = 7` for the near-Toeplitz seven-diagonal matrix
`Ã_n = nearToeplitzSevenDiagMat n` (`a₀ = 68`, `a₁ = -40`).

## Main declarations

- `SevenDiagToeplitz.thetaTildeOne`, `thetaTildeTwo`, `gTildeSeq`, `piTildeOne`–`piTildeThree`,
  `thetaTildeOne_eq`, `thetaTildeTwo_eq`, `gTildeSeq_eq_sum_tridiagCMat_inv_row`,
  `gTildeSeq_eq_closed`, `gTildeSeq_pos`, `gTildeSeq_lt_bound`, `piTildeThree_le`,
  `gTildeSeq_seven_ne_literal`, `piTildeTwo_eq`, `piTildeTwo_pos`, `piTildeTwo_le`,
  `piTildeTwo_seven_ne_literal`, `sum_abs_nearToeplitzSevenDiagMat_inv_row`,
  `nearToeplitzSevenDiagMat_inv_lpOpNorm_le_sharp`, `nearToeplitzSevenDiagMat_inv_lpOpNorm_le`,
  `nonvacuity_clampedBeam_seven`.

## Source correspondence

`seven_diag_man.tex` (`arXiv:2103.09868v1`), Section 4.2
(`\label{eq:invAtd}`, lines 910–1068, `\label{thm:norminv}`) and Section 1 (`\label{eq:fixedpoint}`)
at `n = 7` (`nonvacuity_clampedBeam_seven`).

## Formalization notes

Two intermediate display formulas in Section 4.2 of `arXiv:2103.09868v1` contain minor slips,
isolated from `\label{thm:norminv}`: (1) line 952 omits the minus sign on
`-(n^2 + 2n + 2) / (12 γ_{n+1})` (`piTildeTwo_seven_ne_literal`); (2) line 1044 prints
`\gamma_{n+i-1}` for `\gamma_{n+1-i}` (`gTildeSeq_seven_ne_literal`).
-/

@[expose] public section

open Filter
open scoped ENNReal Matrix NNReal Real Topology

namespace Papers.arxiv_2103_09868.SevenDiagToeplitz

private lemma dTildeDen_ne_zero (n : ℕ) :
    gamma ((n : ℤ) + 1) * ((n : ℝ) + 1) * ((n : ℝ) ^ 2 + 2 * (n : ℝ) + 3) ≠ 0 :=
  mul_ne_zero (mul_ne_zero (gamma_pos_of_pos (by omega)).ne' (by positivity)) (by positivity)

private lemma mul_cornerUMat_zero_local {n : ℕ} (hn : 2 ≤ n) (M : Matrix (Fin n) (Fin n) ℝ)
    (i : Fin n) :
    (M * cornerUMat n) i 0 = 4 * M i ⟨0, by omega⟩ - M i ⟨1, by omega⟩ := by
  let k₀ : Fin n := ⟨0, by omega⟩; let k₁ : Fin n := ⟨1, by omega⟩
  rw [Matrix.mul_apply, ← Finset.sum_subset (s₁ := {k₀, k₁}) (Finset.subset_univ _)]
  · rw [Finset.sum_pair (Fin.ne_of_val_ne (by dsimp [k₀, k₁]; omega))]
    simp [cornerUMat_apply, k₀, k₁]; ring
  · intro k _ hk
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or, Fin.ext_iff, k₀, k₁] at hk
    simp [cornerUMat_apply, hk.1, hk.2]

private lemma mul_cornerUMat_one_local {n : ℕ} (hn : 2 ≤ n) (M : Matrix (Fin n) (Fin n) ℝ)
    (i : Fin n) :
    (M * cornerUMat n) i 1 = 4 * M i ⟨n - 1, by omega⟩ - M i ⟨n - 2, by omega⟩ := by
  let kn2 : Fin n := ⟨n - 2, by omega⟩; let kn1 : Fin n := ⟨n - 1, by omega⟩
  rw [Matrix.mul_apply, ← Finset.sum_subset (s₁ := {kn2, kn1}) (Finset.subset_univ _)]
  · rw [Finset.sum_pair (Fin.ne_of_val_ne (by dsimp [kn2, kn1]; omega))]
    simp [cornerUMat_apply, kn2, kn1, show n - 2 + 1 ≠ n by omega, show n - 2 + 2 = n by omega,
      show n - 1 + 1 = n by omega]; ring
  · intro k _ hk
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or, Fin.ext_iff, kn2, kn1] at hk
    simp [cornerUMat_apply, show (k : ℕ) + 1 ≠ n by omega, show (k : ℕ) + 2 ≠ n by omega]

/-! ### Auxiliary quantities, Theorem 13 (`\label{thm:norminv}`), and `n = 7` non-vacuity -/

section NormBoundsAndNonVacuity

/-- Auxiliary sum `θ̃₁(i) = (D̃_n⁻¹)_{i, n-1} + (D̃_n⁻¹)_{i, 0}` for `2 ≤ n`. -/
noncomputable def thetaTildeOne {n : ℕ} (hn : 2 ≤ n) (i : Fin n) : ℝ :=
  (prodDTildeMat n)⁻¹ i ⟨n - 1, by omega⟩ + (prodDTildeMat n)⁻¹ i ⟨0, by omega⟩

/-- Definitional expansion of `SevenDiagToeplitz.thetaTildeOne`. -/
theorem thetaTildeOne_def {n : ℕ} (hn : 2 ≤ n) (i : Fin n) : thetaTildeOne hn i =
    (prodDTildeMat n)⁻¹ i ⟨n - 1, by omega⟩ + (prodDTildeMat n)⁻¹ i ⟨0, by omega⟩ := rfl

/-- Auxiliary sum `θ̃₂(i) = (D̃_n⁻¹)_{i, n-2} + (D̃_n⁻¹)_{i, 1}` for `2 ≤ n`. -/
noncomputable def thetaTildeTwo {n : ℕ} (hn : 2 ≤ n) (i : Fin n) : ℝ :=
  (prodDTildeMat n)⁻¹ i ⟨n - 2, by omega⟩ + (prodDTildeMat n)⁻¹ i ⟨1, by omega⟩

/-- Definitional expansion of `SevenDiagToeplitz.thetaTildeTwo`. -/
theorem thetaTildeTwo_def {n : ℕ} (hn : 2 ≤ n) (i : Fin n) : thetaTildeTwo hn i =
    (prodDTildeMat n)⁻¹ i ⟨n - 2, by omega⟩ + (prodDTildeMat n)⁻¹ i ⟨1, by omega⟩ := rfl

/-- Auxiliary combination `g̃(i) = 4 θ̃₁(i) - θ̃₂(i)` for `2 ≤ n`. -/
noncomputable def gTildeSeq {n : ℕ} (hn : 2 ≤ n) (i : Fin n) : ℝ :=
  4 * thetaTildeOne hn i - thetaTildeTwo hn i

/-- Definitional expansion of `SevenDiagToeplitz.gTildeSeq`. -/
theorem gTildeSeq_def {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    gTildeSeq hn i = 4 * thetaTildeOne hn i - thetaTildeTwo hn i := rfl

/-- Maximum row sum `π̃₁ = max_i ∑_j (D̃_n⁻¹)_{i, j}` for `2 ≤ n`. -/
noncomputable def piTildeOne {n : ℕ} (hn : 2 ≤ n) : ℝ :=
  Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ fun i : Fin n ↦
    ∑ j : Fin n, (prodDTildeMat n)⁻¹ i j

/-- Definitional expansion of `SevenDiagToeplitz.piTildeOne`. -/
theorem piTildeOne_def {n : ℕ} (hn : 2 ≤ n) : piTildeOne hn =
    Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ fun i : Fin n ↦
      ∑ j : Fin n, (prodDTildeMat n)⁻¹ i j := rfl

/-- Last-row sum `π̃₂ = ∑_j (D̃_n⁻¹)_{n-1, j}` for `2 ≤ n`. -/
noncomputable def piTildeTwo {n : ℕ} (hn : 2 ≤ n) : ℝ :=
  ∑ j : Fin n, (prodDTildeMat n)⁻¹ ⟨n - 1, by omega⟩ j

/-- Definitional expansion of `SevenDiagToeplitz.piTildeTwo`. -/
theorem piTildeTwo_def {n : ℕ} (hn : 2 ≤ n) :
    piTildeTwo hn = ∑ j : Fin n, (prodDTildeMat n)⁻¹ ⟨n - 1, by omega⟩ j := rfl

/-- Maximum `π̃₃ = max_i g̃(i)` for `2 ≤ n`. -/
noncomputable def piTildeThree {n : ℕ} (hn : 2 ≤ n) : ℝ :=
  Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ fun i : Fin n ↦ gTildeSeq hn i

/-- Definitional expansion of `SevenDiagToeplitz.piTildeThree`. -/
theorem piTildeThree_def {n : ℕ} (hn : 2 ≤ n) : piTildeThree hn =
    Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ fun i : Fin n ↦ gTildeSeq hn i := rfl

/-- `thetaTildeOne hn i` expressed as a `C_n⁻¹`-weighted sum of `bTildeColSumOne` (`2 ≤ n`). -/
theorem thetaTildeOne_eq {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    thetaTildeOne hn i = ∑ k : Fin n, (tridiagCMat n)⁻¹ i k * bTildeColSumOne hn k := by
  rw [thetaTildeOne_def, prodDTildeMat_inv_eq, Matrix.mul_apply, Matrix.mul_apply,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hsym0 : (pentadiagBTildeMat n)⁻¹ k ⟨0, by omega⟩ =
      (pentadiagBTildeMat n)⁻¹ ⟨0, by omega⟩ k :=
    (pentadiagBTildeMat_inv_isSymm n).apply ⟨0, by omega⟩ k
  have hsymN : (pentadiagBTildeMat n)⁻¹ k ⟨n - 1, by omega⟩ =
      (pentadiagBTildeMat n)⁻¹ ⟨0, by omega⟩ k.rev := by
    rw [(pentadiagBTildeMat_inv_isCentrosymmetric n).apply k ⟨n - 1, by omega⟩,
      show (⟨n - 1, by omega⟩ : Fin n).rev = ⟨0, by omega⟩ by ext; rw [Fin.val_rev]; simp; omega,
      (pentadiagBTildeMat_inv_isSymm n).apply ⟨0, by omega⟩ k.rev]
  rw [bTildeColSumOne_def, hsym0, hsymN, ← (pentadiagBTildeMat_inv_isSymm n).apply ⟨0, by omega⟩ k,
    ← (pentadiagBTildeMat_inv_isSymm n).apply ⟨0, by omega⟩ k.rev]; ring

/-- `thetaTildeTwo hn i` expressed as a `C_n⁻¹`-weighted sum of `bTildeColSumTwo` (`2 ≤ n`). -/
theorem thetaTildeTwo_eq {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    thetaTildeTwo hn i = ∑ k : Fin n, (tridiagCMat n)⁻¹ i k * bTildeColSumTwo hn k := by
  rw [thetaTildeTwo_def, prodDTildeMat_inv_eq, Matrix.mul_apply, Matrix.mul_apply,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hsym1 : (pentadiagBTildeMat n)⁻¹ k ⟨1, by omega⟩ =
      (pentadiagBTildeMat n)⁻¹ ⟨1, by omega⟩ k :=
    (pentadiagBTildeMat_inv_isSymm n).apply ⟨1, by omega⟩ k
  have hsymN2 : (pentadiagBTildeMat n)⁻¹ k ⟨n - 2, by omega⟩ =
      (pentadiagBTildeMat n)⁻¹ ⟨1, by omega⟩ k.rev := by
    rw [(pentadiagBTildeMat_inv_isCentrosymmetric n).apply k ⟨n - 2, by omega⟩,
      show (⟨n - 2, by omega⟩ : Fin n).rev = ⟨1, by omega⟩ by ext; simp; omega,
      (pentadiagBTildeMat_inv_isSymm n).apply ⟨1, by omega⟩ k.rev]
  rw [bTildeColSumTwo_def, hsym1, hsymN2, ← (pentadiagBTildeMat_inv_isSymm n).apply ⟨1, by omega⟩ k,
    ← (pentadiagBTildeMat_inv_isSymm n).apply ⟨1, by omega⟩ k.rev]; ring

/-- Identity `gTildeSeq hn i = ∑ k, (tridiagCMat n)⁻¹ i k` for `2 ≤ n`. -/
theorem gTildeSeq_eq_sum_tridiagCMat_inv_row {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    gTildeSeq hn i = ∑ k : Fin n, (tridiagCMat n)⁻¹ i k := by
  rw [gTildeSeq_def, thetaTildeOne_eq hn i, thetaTildeTwo_eq hn i, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  linear_combination (tridiagCMat n)⁻¹ i k * four_mul_bTildeColSumOne_sub_bTildeColSumTwo hn k

/-- Exact closed forms of `gTildeSeq hn i` matching both `sum_tridiagCMat_inv_row` and the
repaired four-term formula of Section 4.2 (`2 ≤ n`). -/
theorem gTildeSeq_eq_closed {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    gTildeSeq hn i =
      (gamma ((n : ℤ) + 1) - gamma ((i : ℤ) + 1) - gamma ((n : ℤ) - (i : ℤ))) /
        (6 * gamma ((n : ℤ) + 1)) ∧
    gTildeSeq hn i =
      (4 / 3 : ℝ) * (gamma ((i : ℤ) + 1) * gamma ((n : ℤ) - (i : ℤ)) / gamma ((n : ℤ) + 1)) -
        (1 / 6 : ℝ) *
          (gamma ((i : ℤ) + 1) * gamma ((n : ℤ) - 1 - (i : ℤ)) / gamma ((n : ℤ) + 1)) -
        (1 / 6 : ℝ) * (gamma (i : ℤ) * gamma ((n : ℤ) - (i : ℤ)) / gamma ((n : ℤ) + 1)) -
        (gamma ((i : ℤ) + 1) + gamma ((n : ℤ) - (i : ℤ))) / (6 * gamma ((n : ℤ) + 1)) := by
  have h1 : gTildeSeq hn i =
      (gamma ((n : ℤ) + 1) - gamma ((i : ℤ) + 1) - gamma ((n : ℤ) - (i : ℤ))) /
        (6 * gamma ((n : ℤ) + 1)) := by
    rw [gTildeSeq_eq_sum_tridiagCMat_inv_row hn i, sum_tridiagCMat_inv_row]
  refine ⟨h1, ?_⟩; rw [h1]
  have hrec_n : gamma ((n : ℤ) + 1 - (i : ℤ)) + gamma ((n : ℤ) - 1 - (i : ℤ)) =
      8 * gamma ((n : ℤ) - (i : ℤ)) := by
    have h := gamma_succ_add_pred ((n : ℤ) - (i : ℤ))
    rwa [show (n : ℤ) - (i : ℤ) + 1 = (n : ℤ) + 1 - (i : ℤ) by ring,
      show (n : ℤ) - (i : ℤ) - 1 = (n : ℤ) - 1 - (i : ℤ) by ring] at h
  have hdoc2 := gamma_sub_mul_gamma_succ_sub (n : ℤ) (i : ℤ)
  have hnum : (gamma ((n : ℤ) + 1) - gamma ((i : ℤ) + 1) - gamma ((n : ℤ) - (i : ℤ))) -
      (8 * gamma ((i : ℤ) + 1) * gamma ((n : ℤ) - (i : ℤ)) -
        gamma ((i : ℤ) + 1) * gamma ((n : ℤ) - 1 - (i : ℤ)) -
        gamma (i : ℤ) * gamma ((n : ℤ) - (i : ℤ)) -
        (gamma ((i : ℤ) + 1) + gamma ((n : ℤ) - (i : ℤ)))) = 0 := by
    linear_combination gamma ((i : ℤ) + 1) * hrec_n - hdoc2
  rw [← sub_eq_zero, show (gamma ((n : ℤ) + 1) - gamma ((i : ℤ) + 1) - gamma ((n : ℤ) - (i : ℤ))) /
        (6 * gamma ((n : ℤ) + 1)) -
      ((4 / 3 : ℝ) * (gamma ((i : ℤ) + 1) * gamma ((n : ℤ) - (i : ℤ)) / gamma ((n : ℤ) + 1)) -
        (1 / 6 : ℝ) * (gamma ((i : ℤ) + 1) * gamma ((n : ℤ) - 1 - (i : ℤ)) /
          gamma ((n : ℤ) + 1)) -
        (1 / 6 : ℝ) * (gamma (i : ℤ) * gamma ((n : ℤ) - (i : ℤ)) / gamma ((n : ℤ) + 1)) -
        (gamma ((i : ℤ) + 1) + gamma ((n : ℤ) - (i : ℤ))) / (6 * gamma ((n : ℤ) + 1))) =
      ((gamma ((n : ℤ) + 1) - gamma ((i : ℤ) + 1) - gamma ((n : ℤ) - (i : ℤ))) -
        (8 * gamma ((i : ℤ) + 1) * gamma ((n : ℤ) - (i : ℤ)) -
          gamma ((i : ℤ) + 1) * gamma ((n : ℤ) - 1 - (i : ℤ)) -
          gamma (i : ℤ) * gamma ((n : ℤ) - (i : ℤ)) -
          (gamma ((i : ℤ) + 1) + gamma ((n : ℤ) - (i : ℤ))))) /
        (6 * gamma ((n : ℤ) + 1)) by ring, hnum, zero_div]

/-- Strict positivity `0 < gTildeSeq hn i` for `2 ≤ n`. -/
theorem gTildeSeq_pos {n : ℕ} (hn : 2 ≤ n) (i : Fin n) : 0 < gTildeSeq hn i := by
  rw [gTildeSeq_eq_sum_tridiagCMat_inv_row]
  exact Finset.sum_pos (fun k _ ↦ tridiagCMat_inv_pos n i k) ⟨i, Finset.mem_univ i⟩

/-- Sharp upper bound `gTildeSeq hn i < 31 / (48 * √15)` for `2 ≤ n`. -/
theorem gTildeSeq_lt_bound {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    gTildeSeq hn i < 31 / (48 * √15) := by
  rw [gTildeSeq_eq_sum_tridiagCMat_inv_row]
  have hrow : (∑ k : Fin n, (tridiagCMat n)⁻¹ i k) < 1 / 6 := by
    rw [show (∑ k : Fin n, (tridiagCMat n)⁻¹ i k) = ∑ k : Fin n, |(tridiagCMat n)⁻¹ i k| from
      Finset.sum_congr rfl fun k _ ↦ (abs_of_pos (tridiagCMat_inv_pos n i k)).symm]
    exact sum_abs_tridiagCMat_inv_row_lt n i
  have h15_pos : 0 < √15 := Real.sqrt_pos.mpr (by norm_num)
  have h8sqrt : 8 * √15 < 31 := lt_of_pow_lt_pow_left₀ 2 (by norm_num) (by
    have h15 : (√15) ^ 2 = 15 := Real.sq_sqrt (by norm_num); linear_combination 64 * h15)
  have hcmp : (1 / 6 : ℝ) < 31 / (48 * √15) := by
    rw [div_lt_div_iff₀ (by norm_num) (by positivity)]; linarith
  linarith

/-- Upper bound `piTildeThree hn ≤ 31 / (48 * √15)` for `2 ≤ n`. -/
theorem piTildeThree_le {n : ℕ} (hn : 2 ≤ n) : piTildeThree hn ≤ 31 / (48 * √15) := by
  rw [piTildeThree_def]; exact Finset.sup'_le _ _ fun i _ ↦ (gTildeSeq_lt_bound hn i).le

/-- Discrepancy witness at `n = 7`, `i = ⟨2, _⟩` (1-based `i = 3`) showing the literal line-1044
subscript `gamma (n + i - 1)` in `arXiv:2103.09868v1` differs from `gTildeSeq`. -/
theorem gTildeSeq_seven_ne_literal :
    gTildeSeq (n := 7) (by omega) ⟨2, by omega⟩ ≠
      (4 / 3 : ℝ) * (gamma 3 * gamma 5 / gamma 8) - (1 / 6 : ℝ) * (gamma 3 * gamma 4 / gamma 8) -
        (1 / 6 : ℝ) * (gamma 2 * gamma 5 / gamma 8) - (gamma 3 + gamma 9) / (6 * gamma 8) := by
  rw [(gTildeSeq_eq_closed (n := 7) (by omega) ⟨2, by omega⟩).2]
  norm_num [show (7 : ℤ) - 2 = 5 by rfl, show (7 : ℤ) - 1 - 2 = 4 by rfl,
    show (7 : ℤ) + 1 = 8 by rfl]
  intro heq; have hg8 := gamma_pos_of_pos (by omega : (0 : ℤ) < 8)
  have h59 : gamma 5 < gamma 9 :=
    gamma_strictMono_nonneg (by simp) (by simp) (by norm_num : (5 : ℤ) < 9)
  have heq' : (gamma 3 + gamma 5) / (6 * gamma 8) = (gamma 3 + gamma 9) / (6 * gamma 8) := by
    linarith
  have := mul_left_cancel₀ (by positivity : (6 * gamma 8)⁻¹ ≠ 0)
    (by simpa [div_eq_mul_inv] using heq')
  linarith

private lemma sum_fin_pows (m : ℕ) :
    (∑ j : Fin m, ((j : ℝ) + 1)) = (m : ℝ) * ((m : ℝ) + 1) / 2 ∧
    (∑ j : Fin m, ((j : ℝ) + 1) ^ 2) = (m : ℝ) * ((m : ℝ) + 1) * (2 * (m : ℝ) + 1) / 6 ∧
    (∑ j : Fin m, ((j : ℝ) + 1) ^ 3) = (m : ℝ) ^ 2 * ((m : ℝ) + 1) ^ 2 / 4 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rcases ih with ⟨h1, h2, h3⟩; refine ⟨?_, ?_, ?_⟩
    · rw [Fin.sum_univ_castSucc, show (∑ i : Fin m, (((i.castSucc : Fin (m + 1)) : ℝ) + 1)) =
        ∑ i : Fin m, ((i : ℝ) + 1) from rfl, h1]; simp; ring
    · rw [Fin.sum_univ_castSucc, show (∑ i : Fin m, (((i.castSucc : Fin (m + 1)) : ℝ) + 1) ^ 2) =
        ∑ i : Fin m, ((i : ℝ) + 1) ^ 2 from rfl, h2]; simp; ring
    · rw [Fin.sum_univ_castSucc, show (∑ i : Fin m, (((i.castSucc : Fin (m + 1)) : ℝ) + 1) ^ 3) =
        ∑ i : Fin m, ((i : ℝ) + 1) ^ 3 from rfl, h3]; simp; ring

/-- Exact closed form of `piTildeTwo hn` for `2 ≤ n`. -/
theorem piTildeTwo_eq {n : ℕ} (hn : 2 ≤ n) :
    piTildeTwo hn =
      (2 * (n : ℝ) ^ 2 + (n : ℝ) + 1) / 216 -
        ((n : ℝ) ^ 2 + 2 * (n : ℝ) + 2) * (gamma n + 1) / (432 * gamma ((n : ℤ) + 1)) := by
  rw [piTildeTwo_def]
  simp_rw [prodDTildeMat_inv_last_eq hn, dTildeLastEntry_def, ← Finset.mul_sum,
    Finset.sum_add_distrib, ← Finset.mul_sum]
  obtain ⟨h1, h2, h3⟩ := sum_fin_pows n
  have hg : (∑ j : Fin n, gamma ((j : ℤ) + 1)) = (gamma ((n : ℤ) + 1) - gamma n - 1) / 6 := by
    have hidx : (∑ j : Fin n, gamma ((j : ℤ) + 1)) = ∑ k ∈ Finset.Icc 1 n, gamma k := by
      rw [Fin.sum_univ_eq_sum_range (fun j ↦ gamma ((j : ℤ) + 1))]
      refine Finset.sum_bij (fun j _ ↦ j + 1)
        (fun j hj ↦ by simp only [Finset.mem_range] at hj; simp [Finset.mem_Icc]; omega)
        (fun _ _ _ _ h ↦ by omega)
        (fun k hk ↦ ⟨k - 1, by simp only [Finset.mem_Icc] at hk; simp [Finset.mem_range]; omega,
          by simp only [Finset.mem_Icc] at hk; omega⟩) fun _ _ ↦ by push_cast; rfl
    exact hidx.trans (sum_gamma_Icc n)
  rw [h1, h2, h3, hg, dTildeMu_def, dTildeNu3_def, dTildeNu2_def, dTildeNu1_def, dTildeNu0_def]
  have hgn1 : gamma ((n : ℤ) + 1) ≠ 0 := (gamma_pos_of_pos (by omega)).ne'
  field_simp [dTildeDen_ne_zero n, hgn1]; ring

/-- Strict positivity `0 < piTildeTwo hn` for `2 ≤ n`. -/
theorem piTildeTwo_pos {n : ℕ} (hn : 2 ≤ n) : 0 < piTildeTwo hn := by
  rw [piTildeTwo_def]
  exact Finset.sum_pos (fun j _ ↦ prodDTildeMat_inv_pos n ⟨n - 1, by omega⟩ j)
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩

/-- Upper bound `piTildeTwo hn ≤ (31 * n ^ 2 + 14 * n + 15) / 3456` for `2 ≤ n`. -/
theorem piTildeTwo_le {n : ℕ} (hn : 2 ≤ n) :
    piTildeTwo hn ≤ (31 * (n : ℝ) ^ 2 + 14 * (n : ℝ) + 15) / 3456 := by
  rw [piTildeTwo_eq hn]
  have hgn := gamma_pos_of_pos (show (0 : ℤ) < n by omega)
  have hgn1 := gamma_pos_of_pos (show (0 : ℤ) < n + 1 by omega)
  have h8g : gamma ((n : ℤ) + 1) ≤ 8 * gamma n :=
    (div_le_iff₀ hgn).mp (four_le_gamma_succ_div_and_le_eight (by omega : 1 ≤ n)).2
  have hdiv_ge : (1 / 8 : ℝ) ≤ (gamma n + 1) / gamma ((n : ℤ) + 1) := by
    rw [le_div_iff₀ hgn1]; linarith
  have hmul : ((n : ℝ) ^ 2 + 2 * (n : ℝ) + 2) * (1 / 8 : ℝ) / 432 ≤
      ((n : ℝ) ^ 2 + 2 * (n : ℝ) + 2) * (gamma n + 1) / (432 * gamma ((n : ℤ) + 1)) := by
    have h1 := mul_le_mul_of_nonneg_left hdiv_ge (by positivity : 0 ≤ (n : ℝ) ^ 2 + 2 * (n : ℝ) + 2)
    rw [show ((n : ℝ) ^ 2 + 2 * (n : ℝ) + 2) * (gamma n + 1) / (432 * gamma ((n : ℤ) + 1)) =
      ((n : ℝ) ^ 2 + 2 * (n : ℝ) + 2) * ((gamma n + 1) / gamma ((n : ℤ) + 1)) / 432 by ring]
    exact div_le_div_of_nonneg_right h1 (by norm_num)
  linarith

/-- Discrepancy witness at `n = 7` showing the literal line-952 display of `arXiv:2103.09868v1`
differs from `piTildeTwo`. -/
theorem piTildeTwo_seven_ne_literal :
    piTildeTwo (n := 7) (by omega) ≠
      (1 / (36 * gamma 8)) *
        ((1 / 6 : ℝ) * (2 * (7 : ℝ) ^ 2 + 7 + 1) * (gamma 8 - 1) +
          (7 : ℝ) ^ 2 / (2 * ((7 : ℝ) ^ 2 + 2 * 7 + 3)) -
          (1 / 12 : ℝ) * ((7 : ℝ) ^ 2 + 2 * 7 + 2) * gamma 7) := by
  rw [piTildeTwo_eq (n := 7) (by omega)]
  have hg7 := gamma_pos_of_pos (by omega : (0 : ℤ) < 7)
  have hg8 := gamma_pos_of_pos (by omega : (0 : ℤ) < 8)
  intro heq; rw [show ((7 : ℕ) : ℤ) + 1 = 8 by rfl] at heq
  simp only [Nat.cast_ofNat] at heq; field_simp [hg8.ne'] at heq; linarith

/-- Exact row-sum identity for `(nearToeplitzSevenDiagMat n)⁻¹` when `3 ≤ n`. -/
theorem sum_abs_nearToeplitzSevenDiagMat_inv_row {n : ℕ} (hn : 3 ≤ n) (i : Fin n) :
    (∑ j : Fin n, |(nearToeplitzSevenDiagMat n)⁻¹ i j|) =
      (∑ j : Fin n, (prodDTildeMat n)⁻¹ i j) -
        2 * piTildeTwo (n := n) (by omega) / (capMTildeMat n 0 0 + capMTildeMat n 0 1) *
          gTildeSeq (by omega) i := by
  rw [show (∑ j : Fin n, |(nearToeplitzSevenDiagMat n)⁻¹ i j|) =
      ∑ j : Fin n, (nearToeplitzSevenDiagMat n)⁻¹ i j from
    Finset.sum_congr rfl fun j _ ↦ abs_of_pos (nearToeplitzSevenDiagMat_inv_pos n i j)]
  simp_rw [nearToeplitzSevenDiagMat_inv_apply hn i, Finset.sum_sub_distrib, ← Finset.sum_div,
    ← Finset.mul_sum]
  have hsum0 : (∑ j : Fin n, (prodDTildeMat n)⁻¹ ⟨0, by omega⟩ j) =
      piTildeTwo (n := n) (by omega) := by
    rw [piTildeTwo_def,
      ← isCentrosymmetric_sum_row_rev (prodDTildeMat_inv_isCentrosymmetric n) ⟨0, by omega⟩,
      show (⟨0, by omega⟩ : Fin n).rev = ⟨n - 1, by omega⟩ by ext; simp]
  have hsum1 : (∑ j : Fin n, (prodDTildeMat n)⁻¹ ⟨n - 1, by omega⟩ j) =
      piTildeTwo (n := n) (by omega) := rfl
  have hm_sub : capMTildeMat n 0 0 - capMTildeMat n 0 1 ≠ 0 := by
    linarith [one_lt_capMTildeMat_sub (n := n) (by omega)]
  have hm_add : capMTildeMat n 0 0 + capMTildeMat n 0 1 ≠ 0 := by
    linarith [five_fourths_le_capMTildeMat_add (n := n) (by omega)]
  have hsum_in :
      (∑ x : Fin n, (capMTildeMat n 0 0 *
            (((prodDTildeMat n)⁻¹ * cornerUMat n) i 0 * (prodDTildeMat n)⁻¹ ⟨0, by omega⟩ x +
              ((prodDTildeMat n)⁻¹ * cornerUMat n) i 1 *
                (prodDTildeMat n)⁻¹ ⟨n - 1, by omega⟩ x) -
          capMTildeMat n 0 1 *
            (((prodDTildeMat n)⁻¹ * cornerUMat n) i 0 *
                (prodDTildeMat n)⁻¹ ⟨n - 1, by omega⟩ x +
              ((prodDTildeMat n)⁻¹ * cornerUMat n) i 1 *
                (prodDTildeMat n)⁻¹ ⟨0, by omega⟩ x))) =
        (capMTildeMat n 0 0 - capMTildeMat n 0 1) * piTildeTwo (n := n) (by omega) *
          gTildeSeq (by omega) i := by
    simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
      hsum0, hsum1]
    rw [gTildeSeq_def (by omega) i, thetaTildeOne_def (by omega) i,
      thetaTildeTwo_def (by omega) i, mul_cornerUMat_zero_local (by omega),
      mul_cornerUMat_one_local (by omega)]; ring
  rw [hsum_in, show (capMTildeMat n 0 0) ^ 2 - (capMTildeMat n 0 1) ^ 2 =
    (capMTildeMat n 0 0 - capMTildeMat n 0 1) * (capMTildeMat n 0 0 + capMTildeMat n 0 1) by ring]
  field_simp [hm_sub, hm_add]

/-- Sharp `ℓ_p` inverse-norm bound (`p ∈ {1, 2, ⊤}`) for `(nearToeplitzSevenDiagMat n)⁻¹`:
`Matrix.lpOpNorm p (nearToeplitzSevenDiagMat n)⁻¹ ≤
((n : ℝ) + 1) ^ 2 * (((n : ℝ) + 1) ^ 2 + 8) / 2304`. -/
theorem nearToeplitzSevenDiagMat_inv_lpOpNorm_le_sharp (n : ℕ) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ∈ ({1, 2, ⊤} : Set ℝ≥0∞)) :
    Matrix.lpOpNorm p (nearToeplitzSevenDiagMat n)⁻¹ ≤
      ((n : ℝ) + 1) ^ 2 * (((n : ℝ) + 1) ^ 2 + 8) / 2304 := by
  refine isSymm_lpOpNorm_le_of_rowSum_le (nearToeplitzSevenDiagMat_inv_isSymm n) (by positivity)
    (fun i ↦ ?_) hp
  rcases n with _ | _ | _ | m
  · exact i.elim0
  · have hinv : (nearToeplitzSevenDiagMat 1)⁻¹ = Matrix.of (fun _ _ ↦ (1 / 68 : ℝ)) :=
      Matrix.inv_eq_right_inv (by
        ext a b; fin_cases a; fin_cases b; simp [Matrix.mul_apply, nearToeplitzSevenDiagMat_apply])
    rw [hinv]; fin_cases i; simp; norm_num
  · have hinv : (nearToeplitzSevenDiagMat 2)⁻¹ =
        Matrix.of (fun a b : Fin 2 ↦ if a = b then (68 / 3024 : ℝ) else 40 / 3024) := by
      refine Matrix.inv_eq_right_inv (by
        ext a b; rw [Matrix.mul_apply, Fin.sum_univ_two]
        fin_cases a <;> fin_cases b <;> simp [nearToeplitzSevenDiagMat_apply] <;> norm_num)
    rw [hinv, Fin.sum_univ_two]; fin_cases i <;> simp <;> norm_num
  · let N := m + 3
    change (∑ j : Fin N, |(nearToeplitzSevenDiagMat N)⁻¹ i j|) ≤
      ((N : ℝ) + 1) ^ 2 * (((N : ℝ) + 1) ^ 2 + 8) / 2304
    rw [sum_abs_nearToeplitzSevenDiagMat_inv_row (by omega) i]
    have hm_add := five_fourths_le_capMTildeMat_add (n := N) (by omega)
    have hpi2 := piTildeTwo_pos (n := N) (by omega); have hg := gTildeSeq_pos (n := N) (by omega) i
    have hcorr : 0 ≤ 2 * piTildeTwo (n := N) (by omega) /
        (capMTildeMat N 0 0 + capMTildeMat N 0 1) * gTildeSeq (by omega) i := by positivity
    have hD_row : (∑ j : Fin N, (prodDTildeMat N)⁻¹ i j) ≤
        ((N : ℝ) + 1) ^ 2 * (((N : ℝ) + 1) ^ 2 + 8) / 2304 := by
      rw [show (∑ j : Fin N, (prodDTildeMat N)⁻¹ i j) = ∑ j : Fin N, |(prodDTildeMat N)⁻¹ i j| from
        Finset.sum_congr rfl fun j _ ↦ (abs_of_pos (prodDTildeMat_inv_pos N i j)).symm]
      exact ((lpOpNorm_top_le_iff (Matrix.lpOpNorm_nonneg ⊤ (prodDTildeMat N)⁻¹)).mp
        le_rfl i).trans (prodDTildeMat_inv_lpOpNorm_top_le (n := N) (by omega))
    linarith

/-- **Induced `ℓ_p` inverse-norm bound for the clamped-beam matrix (`p ∈ {1, 2, ⊤}`)**:
`Matrix.lpOpNorm p (nearToeplitzSevenDiagMat n)⁻¹ ≤
((n : ℝ) + 1) ^ 2 * (((n : ℝ) + 1) ^ 2 + 14) / 2304` for every `n : ℕ`. -/
theorem nearToeplitzSevenDiagMat_inv_lpOpNorm_le (n : ℕ) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ∈ ({1, 2, ⊤} : Set ℝ≥0∞)) :
    Matrix.lpOpNorm p (nearToeplitzSevenDiagMat n)⁻¹ ≤
      ((n : ℝ) + 1) ^ 2 * (((n : ℝ) + 1) ^ 2 + 14) / 2304 :=
  (nearToeplitzSevenDiagMat_inv_lpOpNorm_le_sharp n hp).trans (by gcongr; norm_num)

private lemma piLp_norm_sin_sub_le {n : ℕ} {p : ℝ≥0∞} (hp : p ∈ ({1, 2, ⊤} : Set ℝ≥0∞))
    (u v : Fin n → ℝ) :
    ‖WithLp.toLp p (fun i ↦ Real.sin (u i) - Real.sin (v i))‖ ≤
      1 * ‖WithLp.toLp p (u - v)‖ := by
  rw [one_mul]
  have hpt : ∀ i : Fin n, |Real.sin (u i) - Real.sin (v i)| ≤ |u i - v i| := fun i ↦
    Real.abs_sin_sub_sin_le (u i) (v i)
  rcases hp with rfl | rfl | rfl
  · rw [PiLp.norm_eq_of_L1, PiLp.norm_eq_of_L1]
    exact Finset.sum_le_sum fun i _ ↦ by simpa [Real.norm_eq_abs] using hpt i
  · rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
    refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
    have hsq : |Real.sin (u i) - Real.sin (v i)| ^ 2 ≤ |u i - v i| ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) (hpt i) 2
    simpa [Real.norm_eq_abs, sq_abs] using hsq
  · rw [PiLp.norm_toLp, PiLp.norm_toLp]
    exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i ↦
      le_trans (by simpa [Real.norm_eq_abs] using hpt i)
        (by simpa [Real.norm_eq_abs] using norm_le_pi_norm (u - v) i)

private lemma one_le_of_mem_one_two_top {p : ℝ≥0∞} (hp : p ∈ ({1, 2, ⊤} : Set ℝ≥0∞)) :
    1 ≤ p := by
  rcases hp with rfl | rfl | rfl
  · exact le_rfl
  · exact one_le_two
  · exact le_top

/-- **Joint intended-domain non-vacuity witness at `n = 7`**: for `nearToeplitzSevenDiagMat 7`
with nonlinear Lipschitz forcing `f u i = Real.sin (u i)`, meshsize `h = 1 / 8`, and `C_EI = 1`,
row diagonal dominance and the M-matrix property both fail, positive definiteness, entrywise
inverse positivity, and the `p ∈ {1, 2, ⊤}` inverse-norm bound all hold simultaneously, and the
fixed-point iteration converges globally to a unique solution in `PiLp p`. -/
theorem nonvacuity_clampedBeam_seven :
    ¬ (nearToeplitzSevenDiagMat 7).IsRowDiagDominant ∧
    ¬ (nearToeplitzSevenDiagMat 7).IsMMatrix ∧
    (nearToeplitzSevenDiagMat 7).PosDef ∧
    (∀ i j : Fin 7, 0 < (nearToeplitzSevenDiagMat 7)⁻¹ i j) ∧
    (∀ p ∈ ({1, 2, ⊤} : Set ℝ≥0∞), ∃ _ : Fact (1 ≤ p),
      Matrix.lpOpNorm p (nearToeplitzSevenDiagMat 7)⁻¹ ≤
        (7 + 1 : ℝ) ^ 2 * ((7 + 1 : ℝ) ^ 2 + 14) / 2304 ∧
      ∃! u_star : Fin 7 → ℝ,
        nearToeplitzSevenDiagMat 7 *ᵥ u_star =
          ((1 / 8 : ℝ) ^ 4 * 1) • (fun i ↦ Real.sin (u_star i)) ∧
        ∀ u₀ : Fin 7 → ℝ, Tendsto (fun ℓ ↦ (beamFixedPointStep (nearToeplitzSevenDiagMat 7)
            (1 / 8) 1 (fun u i ↦ Real.sin (u i)))^[ℓ] u₀) atTop (𝓝 u_star)) := by
  refine ⟨not_isRowDiagDominant_sevenDiagMat (by omega) 68 (-40),
    not_isMMatrix_sevenDiagMat (by omega) 68 (-40),
    posDef_nearToeplitzSevenDiagMat 7, nearToeplitzSevenDiagMat_inv_pos 7, fun p hp ↦ ?_⟩
  have : Fact (1 ≤ p) := ⟨one_le_of_mem_one_two_top hp⟩
  have hnorm := nearToeplitzSevenDiagMat_inv_lpOpNorm_le 7 hp
  have hK : |(1 / 8 : ℝ) ^ 4 * 1| * 1 * Matrix.lpOpNorm p (nearToeplitzSevenDiagMat 7)⁻¹ < 1 := by
    have hnum : |(1 / 8 : ℝ) ^ 4 * 1| * 1 *
        ((7 + 1 : ℝ) ^ 2 * ((7 + 1 : ℝ) ^ 2 + 14) / 2304) < 1 := by norm_num
    have hmul : |(1 / 8 : ℝ) ^ 4 * 1| * 1 * Matrix.lpOpNorm p (nearToeplitzSevenDiagMat 7)⁻¹ ≤
        |(1 / 8 : ℝ) ^ 4 * 1| * 1 * ((7 + 1 : ℝ) ^ 2 * ((7 + 1 : ℝ) ^ 2 + 14) / 2304) :=
      mul_le_mul_of_nonneg_left hnorm (by positivity)
    linarith
  exact ⟨⟨one_le_of_mem_one_two_top hp⟩, hnorm,
    beamFixedPointStep_convergence_of_mem (isUnit_nearToeplitzSevenDiagMat 7)
      (1 / 8) 1 zero_le_one (fun u v ↦ piLp_norm_sin_sub_le hp u v) hK⟩

end NormBoundsAndNonVacuity

end Papers.arxiv_2103_09868.SevenDiagToeplitz
