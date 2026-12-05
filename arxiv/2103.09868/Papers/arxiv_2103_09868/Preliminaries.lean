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

public import Papers.arxiv_2103_09868.Section1Properties
public import Papers.arxiv_2103_09868.WoodburyChebyshev

/-!
# Preliminaries: Capacitance Determinants and Tridiagonal Inverse Bounds

Section 2 tridiagonal preliminaries for the explicit inversion, positive definiteness, and induced
`ℓ_p` norm estimation of the seven-diagonal Toeplitz and near-Toeplitz matrices (building on
`Section1Properties` and `WoodburyChebyshev`):

1. **Capacitance matrix determinants**: determinant factorizations `capMMat_det` and
   `capMTildeMat_det` for the symmetric centrosymmetric `2 × 2` capacitance matrices `capMMat` and
   `capMTildeMat`.
2. **Positive definiteness and closed-form inverse of `tridiagCMat`**: strict row diagonal
   dominance, positive definiteness, unit and determinant positivity, and the exact symmetric
   centrosymmetric entrywise positive inverse `(tridiagCMat n)⁻¹ = Matrix.of (cInvEntry n)`.
3. **Row sums, `ℓ_p` norm bounds (`p ∈ {1, 2, ⊤}`), and statement-discrepancy witnesses**: exact
   row-sum formula for `(tridiagCMat n)⁻¹`, sharp upper bound
   `Matrix.lpOpNorm p (tridiagCMat n)⁻¹ ≤ 1 / 6` for `p ∈ {1, 2, ⊤}`, and concrete counterexamples
   documenting the `p = 0` Hamming-support ratio `l0SupportRatio (tridiagCMat n)⁻¹ = n` and the
   literal infinity-norm display in the proof of the tridiagonal norm lemma.

## Main declarations

- `SevenDiagToeplitz.capMMat_det`, `SevenDiagToeplitz.capMTildeMat_det`.
- `SevenDiagToeplitz.cInvEntry`, `SevenDiagToeplitz.cInvEntry_pos`,
  `SevenDiagToeplitz.isStrictlyRowDiagDominant_tridiagCMat`,
  `SevenDiagToeplitz.posDef_tridiagCMat`, `SevenDiagToeplitz.isUnit_tridiagCMat`,
  `SevenDiagToeplitz.det_tridiagCMat_pos`, `SevenDiagToeplitz.tridiagCMat_inv_eq`,
  `SevenDiagToeplitz.tridiagCMat_inv_apply`, `SevenDiagToeplitz.tridiagCMat_inv_apply_of_ge`,
  `SevenDiagToeplitz.tridiagCMat_inv_isSymm`,
  `SevenDiagToeplitz.tridiagCMat_inv_isCentrosymmetric`, `SevenDiagToeplitz.tridiagCMat_inv_pos`.
- `SevenDiagToeplitz.sum_tridiagCMat_inv_row`,
  `SevenDiagToeplitz.sum_abs_tridiagCMat_inv_row_lt`,
  `SevenDiagToeplitz.sum_abs_tridiagCMat_inv_row_le`,
  `SevenDiagToeplitz.tridiagCMat_inv_lpOpNorm_le`,
  `SevenDiagToeplitz.tridiagCMat_inv_l0SupportRatio_eq`,
  `SevenDiagToeplitz.not_tridiagCMat_inv_l0SupportRatio_le_one_sixth`,
  `SevenDiagToeplitz.not_tridiagCMat_inv_seven_l0SupportRatio_le_one_sixth`,
  `SevenDiagToeplitz.tridiagCMat_lpOpNorm_top_eq_ten`,
  `SevenDiagToeplitz.tridiagCMat_seven_lpOpNorm_top_ne`,
  `SevenDiagToeplitz.tridiagCMat_inv_lpOpNorm_top_seven_ne`.

## Source correspondence

Corresponds to `seven_diag_man.tex` (`arXiv:2103.09868v1`),
Section 2 (`\label{sec:prelim}`):
- `\label{rankdecom}` and `\label{Aninv}`: `capMMat_det`, `capMTildeMat_det`.
- `\label{lem:C}`: `cInvEntry`, `isStrictlyRowDiagDominant_tridiagCMat`, `posDef_tridiagCMat`,
  `isUnit_tridiagCMat`, `det_tridiagCMat_pos`, `tridiagCMat_inv_eq`, `tridiagCMat_inv_apply`,
  `tridiagCMat_inv_apply_of_ge`, `tridiagCMat_inv_isSymm`, `tridiagCMat_inv_isCentrosymmetric`,
  `tridiagCMat_inv_pos`.
- `\label{lem:invCn}`: `sum_tridiagCMat_inv_row`, `sum_abs_tridiagCMat_inv_row_lt`,
  `sum_abs_tridiagCMat_inv_row_le`, `tridiagCMat_inv_lpOpNorm_le`,
  `tridiagCMat_inv_l0SupportRatio_eq`, `not_tridiagCMat_inv_l0SupportRatio_le_one_sixth`,
  `not_tridiagCMat_inv_seven_l0SupportRatio_le_one_sixth`, `tridiagCMat_lpOpNorm_top_eq_ten`,
  `tridiagCMat_seven_lpOpNorm_top_ne`, `tridiagCMat_inv_lpOpNorm_top_seven_ne`.

## Formalization notes

In `arXiv:2103.09868v1`, Section 2 (`\label{lem:invCn}`, lines 319–329):
1. The statement writes `p ∈ {0, 1, ∞}` rather than `p ∈ {1, 2, ∞}` (as used in Sections 1, 3, and
   4). Because `(tridiagCMat n)⁻¹` is entrywise strictly positive, its `p = 0` Hamming-support ratio
   equals `n` for every `n ≥ 1` (`tridiagCMat_inv_l0SupportRatio_eq`), exceeding `1 / 6`
   (`not_tridiagCMat_inv_l0SupportRatio_le_one_sixth`,
   `not_tridiagCMat_inv_seven_l0SupportRatio_le_one_sixth`); the repaired `p ∈ {1, 2, ⊤}` bound is
   proved in `tridiagCMat_inv_lpOpNorm_le`.
2. The proof display on line 326 writes `‖T_n‖_∞ = 1 / (b - 2) - 2 / r_b^{(n + 1) / 2}` (omitting
   the inverse superscript and writing `2 / r_b^{(n + 1) / 2}`). At `n = 7` and `b = 8`, this
   expression equals neither `Matrix.lpOpNorm ⊤ (tridiagCMat 7) = 10`
   (`tridiagCMat_seven_lpOpNorm_top_ne`) nor `Matrix.lpOpNorm ⊤ (tridiagCMat 7)⁻¹`
   (`tridiagCMat_inv_lpOpNorm_top_seven_ne`); the exact row sums of `(tridiagCMat n)⁻¹` are given
   in `sum_tridiagCMat_inv_row`.
-/

@[expose] public section

namespace Papers.arxiv_2103_09868.SevenDiagToeplitz

open scoped ENNReal Matrix NNReal Real

/-! ### 1. `2 × 2` capacitance matrix determinants -/

section CapacitanceDeterminants

/-- Determinant identity `(capMMat n).det = (capMMat n 0 0) ^ 2 - (capMMat n 0 1) ^ 2` for the
Toeplitz capacitance matrix. -/
theorem capMMat_det (n : ℕ) :
    (capMMat n).det = (capMMat n 0 0) ^ 2 - (capMMat n 0 1) ^ 2 :=
  det_fin_two_eq_sq_sub_sq (capMMat_one_one n) (capMMat_one_zero n)

/-- Determinant `(capMTildeMat n).det = (capMTildeMat n 0 0) ^ 2 - (capMTildeMat n 0 1) ^ 2` for
the near-Toeplitz capacitance matrix. -/
theorem capMTildeMat_det (n : ℕ) :
    (capMTildeMat n).det = (capMTildeMat n 0 0) ^ 2 - (capMTildeMat n 0 1) ^ 2 :=
  det_fin_two_eq_sq_sub_sq (capMTildeMat_one_one n) (capMTildeMat_one_zero n)

end CapacitanceDeterminants

/-! ### 2. Positive definiteness and closed-form inverse of `tridiagCMat` -/

section TridiagInverse

/-- Closed-form `(i, j)` entry of `(tridiagCMat n)⁻¹`:
`gamma (min i j + 1) * gamma (n - max i j) / gamma (n + 1)`. -/
noncomputable def cInvEntry (n : ℕ) (i j : Fin n) : ℝ :=
  if j ≤ i then
    gamma ((j : ℤ) + 1) * gamma ((n : ℤ) - (i : ℤ)) / gamma ((n : ℤ) + 1)
  else
    gamma ((i : ℤ) + 1) * gamma ((n : ℤ) - (j : ℤ)) / gamma ((n : ℤ) + 1)

/-- Definitional expansion of `SevenDiagToeplitz.cInvEntry`. -/
theorem cInvEntry_def (n : ℕ) (i j : Fin n) :
    cInvEntry n i j =
      if j ≤ i then
        gamma ((j : ℤ) + 1) * gamma ((n : ℤ) - (i : ℤ)) / gamma ((n : ℤ) + 1)
      else
        gamma ((i : ℤ) + 1) * gamma ((n : ℤ) - (j : ℤ)) / gamma ((n : ℤ) + 1) := rfl

/-- Evaluation of `cInvEntry n i j` on the lower triangle `j ≤ i`. -/
theorem cInvEntry_of_le {n : ℕ} {i j : Fin n} (hij : j ≤ i) :
    cInvEntry n i j =
      gamma ((j : ℤ) + 1) * gamma ((n : ℤ) - (i : ℤ)) / gamma ((n : ℤ) + 1) := by
  rw [cInvEntry_def, ite_eq_left_iff]; exact fun h ↦ absurd hij h

/-- Evaluation of `cInvEntry n i j` on the strict upper triangle `i < j`. -/
theorem cInvEntry_of_lt {n : ℕ} {i j : Fin n} (hij : i < j) :
    cInvEntry n i j =
      gamma ((i : ℤ) + 1) * gamma ((n : ℤ) - (j : ℤ)) / gamma ((n : ℤ) + 1) := by
  rw [cInvEntry_def, ite_eq_right_iff]; exact fun h ↦ absurd h hij.not_ge

/-- Symmetry `cInvEntry n i j = cInvEntry n j i` for all `i, j : Fin n`. -/
theorem cInvEntry_symm {n : ℕ} (i j : Fin n) : cInvEntry n i j = cInvEntry n j i := by
  rcases lt_trichotomy i j with hij | rfl | hij
  · rw [cInvEntry_of_lt hij, cInvEntry_of_le hij.le]
  · rfl
  · rw [cInvEntry_of_le hij.le, cInvEntry_of_lt hij]

/-- Unified `min`/`max` representation of `cInvEntry n i j`. -/
theorem cInvEntry_eq_min_max {n : ℕ} (i j : Fin n) :
    cInvEntry n i j =
      gamma (min (i : ℤ) (j : ℤ) + 1) * gamma ((n : ℤ) - max (i : ℤ) (j : ℤ)) /
        gamma ((n : ℤ) + 1) := by
  by_cases hij : j ≤ i
  · have hijZ : (j : ℤ) ≤ (i : ℤ) := by exact_mod_cast hij
    rw [cInvEntry_of_le hij, min_eq_right hijZ, max_eq_left hijZ]
  · have hij' : i < j := lt_of_not_ge hij
    have hijZ : (i : ℤ) ≤ (j : ℤ) := by exact_mod_cast hij'.le
    rw [cInvEntry_of_lt hij', min_eq_left hijZ, max_eq_right hijZ]

/-- Centrosymmetry `cInvEntry n i.rev j.rev = cInvEntry n i j` for all `i, j : Fin n`. -/
theorem cInvEntry_rev {n : ℕ} (i j : Fin n) : cInvEntry n i.rev j.rev = cInvEntry n i j := by
  have hi : (i.rev : ℤ) + 1 = (n : ℤ) - (i : ℤ) := by have := Fin.val_rev i; have := i.isLt; omega
  have hj : (j.rev : ℤ) + 1 = (n : ℤ) - (j : ℤ) := by have := Fin.val_rev j; have := j.isLt; omega
  have hi' : (n : ℤ) - (i.rev : ℤ) = (i : ℤ) + 1 := by omega
  have hj' : (n : ℤ) - (j.rev : ℤ) = (j : ℤ) + 1 := by omega
  rcases lt_trichotomy i j with hij | rfl | hij
  · rw [cInvEntry_of_le (Fin.rev_lt_rev.mpr hij).le, cInvEntry_of_lt hij, hj, hi', mul_comm]
  · rw [cInvEntry_of_le le_rfl, cInvEntry_of_le le_rfl, hi, hi', mul_comm]
  · rw [cInvEntry_of_lt (Fin.rev_lt_rev.mpr hij), cInvEntry_of_le hij.le, hi, hj', mul_comm]

/-- Strict positivity `0 < cInvEntry n i j` for all `i, j : Fin n`. -/
theorem cInvEntry_pos {n : ℕ} (i j : Fin n) : 0 < cInvEntry n i j := by
  have := i.isLt; have := j.isLt
  by_cases hij : j ≤ i
  · rw [cInvEntry_of_le hij]
    exact div_pos (mul_pos (gamma_pos_of_pos (by omega)) (gamma_pos_of_pos (by omega)))
      (gamma_pos_of_pos (by omega))
  · rw [cInvEntry_of_lt (lt_of_not_ge hij)]
    exact div_pos (mul_pos (gamma_pos_of_pos (by omega)) (gamma_pos_of_pos (by omega)))
      (gamma_pos_of_pos (by omega))

private lemma offDiagRowSum_tridiagCMat_le_two (n : ℕ) (i : Fin n) :
    (tridiagCMat n).offDiagRowSum i ≤ 2 := by
  rw [Matrix.offDiagRowSum_def]
  let S : Finset (Fin n) := (Finset.univ.erase i).filter fun j ↦ ((i : ℤ) - (j : ℤ)).natAbs = 1
  have hsum : (∑ j ∈ Finset.univ.erase i, ‖tridiagCMat n i j‖) = (S.card : ℝ) := by
    have hrewrite : ∀ j ∈ Finset.univ.erase i,
        ‖tridiagCMat n i j‖ = if ((i : ℤ) - (j : ℤ)).natAbs = 1 then (1 : ℝ) else 0 := fun j hj ↦ by
      rw [tridiagCMat_apply]; simp only [(Finset.mem_erase.mp hj).1.symm, ↓reduceIte]
      split_ifs <;> norm_num
    rw [Finset.sum_congr rfl hrewrite, ← Finset.sum_filter]; simp [S]
  rw [hsum]
  let T : Finset ℕ := {(i : ℕ) - 1, (i : ℕ) + 1}
  have hmap : S.image Fin.val ⊆ T := fun x hx ↦ by
    rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
    have := (Finset.mem_filter.mp hj).2
    simp only [T, Finset.mem_insert, Finset.mem_singleton]; omega
  have hcard : S.card ≤ 2 :=
    (Finset.card_image_of_injective S Fin.val_injective).symm.trans_le
      ((Finset.card_le_card hmap).trans Finset.card_le_two)
  exact_mod_cast hcard

/-- `tridiagCMat n` is strictly row diagonally dominant for every `n : ℕ`. -/
theorem isStrictlyRowDiagDominant_tridiagCMat (n : ℕ) :
    (tridiagCMat n).IsStrictlyRowDiagDominant := fun i ↦ by
  have hdiag : ‖tridiagCMat n i i‖ = 8 := by simp [tridiagCMat_apply]
  linarith [offDiagRowSum_tridiagCMat_le_two n i]

/-- `tridiagCMat n` is symmetric positive definite for every `n : ℕ`. -/
theorem posDef_tridiagCMat (n : ℕ) : (tridiagCMat n).PosDef := by
  have hHerm : (tridiagCMat n).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact tridiagCMat_isSymm n
  exact hHerm.posDef_of_isStrictlyRowDiagDominant (fun i ↦ by simp [tridiagCMat_apply])
    (isStrictlyRowDiagDominant_tridiagCMat n)

/-- `tridiagCMat n` is invertible (`IsUnit`) for every `n : ℕ`. -/
theorem isUnit_tridiagCMat (n : ℕ) : IsUnit (tridiagCMat n) :=
  (posDef_tridiagCMat n).isUnit

/-- The determinant of `tridiagCMat n` is strictly positive for every `n : ℕ`. -/
theorem det_tridiagCMat_pos (n : ℕ) : 0 < (tridiagCMat n).det :=
  (posDef_tridiagCMat n).det_pos

private lemma tridiagCMat_mulVec_of_boundary_zero {n : ℕ} {w : Fin n → ℝ} {W : ℤ → ℝ}
    (hW0 : W 0 = 0) (hWn : W ((n : ℤ) + 1) = 0) (hw : ∀ k : Fin n, w k = W ((k : ℤ) + 1))
    (i : Fin n) :
    (tridiagCMat n *ᵥ w) i = 8 * W ((i : ℤ) + 1) - W (i : ℤ) - W ((i : ℤ) + 2) := by
  have hi_lt := i.isLt
  rw [Matrix.mulVec, dotProduct]
  have hterm : ∀ k : Fin n,
      tridiagCMat n i k * w k = (if k = i then 8 * w k else 0) +
        ((if (k : ℤ) + 1 = (i : ℤ) then -w k else 0) +
          (if (k : ℤ) = (i : ℤ) + 1 then -w k else 0)) := fun k ↦ by
    rw [tridiagCMat_apply]
    have hik_eq : ∀ a b : Fin n, a = b ↔ (a : ℤ) = (b : ℤ) := fun a b ↦ by simp [Fin.ext_iff]
    split_ifs <;> first | (exfalso; simp only [hik_eq] at *; omega) | ring
  simp_rw [hterm, Finset.sum_add_distrib]
  have hdiag : (∑ k : Fin n, if k = i then 8 * w k else 0) = 8 * W ((i : ℤ) + 1) := by simp [hw]
  have hleft : (∑ k : Fin n, if (k : ℤ) + 1 = (i : ℤ) then -w k else 0) = -W (i : ℤ) := by
    by_cases hi0 : (i : ℕ) = 0
    · rw [Finset.sum_eq_zero fun k _ ↦ by simp [show ¬ ((k : ℤ) + 1 = (i : ℤ)) by omega],
        show (i : ℤ) = 0 by omega, hW0, neg_zero]
    · let k₁ : Fin n := ⟨(i : ℕ) - 1, by omega⟩
      have heq : ∀ k : Fin n, ((k : ℤ) + 1 = (i : ℤ)) ↔ k = k₁ := fun k ↦ by
        simp only [Fin.ext_iff, k₁]; omega
      simp [heq, hw, show (k₁ : ℤ) + 1 = (i : ℤ) by dsimp [k₁]; omega]
  have hright : (∑ k : Fin n, if (k : ℤ) = (i : ℤ) + 1 then -w k else 0) = -W ((i : ℤ) + 2) := by
    by_cases hin : (i : ℕ) + 1 = n
    · rw [Finset.sum_eq_zero fun k _ ↦ by
          have := k.isLt; simp [show ¬ ((k : ℤ) = (i : ℤ) + 1) by omega],
        show (i : ℤ) + 2 = (n : ℤ) + 1 by omega, hWn, neg_zero]
    · let k₂ : Fin n := ⟨(i : ℕ) + 1, by omega⟩
      have heq : ∀ k : Fin n, ((k : ℤ) = (i : ℤ) + 1) ↔ k = k₂ := fun k ↦ by
        simp only [Fin.ext_iff, k₂]; omega
      simp [heq, hw, show (k₂ : ℤ) + 1 = (i : ℤ) + 2 by dsimp [k₂]; omega]
  rw [hdiag, hleft, hright]; ring

private lemma tridiagCMat_mul_cInvEntry (n : ℕ) :
    tridiagCMat n * Matrix.of (cInvEntry n) = 1 := by
  ext i j
  have hi_lt := i.isLt; have hj_lt := j.isLt
  have hn_ne : gamma ((n : ℤ) + 1) ≠ 0 := (gamma_pos_of_pos (by omega)).ne'
  let W : ℤ → ℝ := fun t ↦
    if t ≤ (j : ℤ) + 1 then gamma t * gamma ((n : ℤ) - (j : ℤ)) / gamma ((n : ℤ) + 1)
    else gamma ((j : ℤ) + 1) * gamma ((n : ℤ) + 1 - t) / gamma ((n : ℤ) + 1)
  have hW0 : W 0 = 0 := by simp [W, show (0 : ℤ) ≤ (j : ℤ) + 1 by omega]
  have hWn : W ((n : ℤ) + 1) = 0 := by simp [W, show ¬ ((n : ℤ) + 1 ≤ (j : ℤ) + 1) by omega]
  have hw : ∀ k : Fin n, cInvEntry n k j = W ((k : ℤ) + 1) := fun k ↦ by
    dsimp only [W]
    by_cases hkj : k ≤ j
    · simp only [show (k : ℤ) + 1 ≤ (j : ℤ) + 1 by exact_mod_cast Nat.add_le_add_right hkj 1,
        ↓reduceIte]
      rw [cInvEntry_symm, cInvEntry_of_le hkj]
    · simp only [show ¬ ((k : ℤ) + 1 ≤ (j : ℤ) + 1) by omega, ↓reduceIte,
        show (n : ℤ) + 1 - ((k : ℤ) + 1) = (n : ℤ) - (k : ℤ) by ring]
      rw [cInvEntry_of_le (lt_of_not_ge hkj).le]
  have hmul : (tridiagCMat n * Matrix.of (cInvEntry n)) i j =
      (tridiagCMat n *ᵥ fun k ↦ cInvEntry n k j) i := by
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
  rw [hmul, tridiagCMat_mulVec_of_boundary_zero hW0 hWn hw i]
  have hW_ge : ∀ t : ℤ, (j : ℤ) + 1 ≤ t →
      W t = gamma ((j : ℤ) + 1) * gamma ((n : ℤ) + 1 - t) / gamma ((n : ℤ) + 1) := fun t ht ↦ by
    dsimp only [W]
    rcases ht.eq_or_lt with hteq | htlt
    · rw [← hteq]; simp [show (n : ℤ) + 1 - ((j : ℤ) + 1) = (n : ℤ) - (j : ℤ) by ring]
    · simp [htlt.not_ge]
  rcases lt_trichotomy i j with hij | rfl | hij
  · have hrec := gamma_succ_add_pred ((i : ℤ) + 1)
    rw [show (i : ℤ) + 1 + 1 = (i : ℤ) + 2 by ring, add_sub_cancel_right] at hrec
    simp only [Matrix.one_apply, hij.ne, ↓reduceIte, W, show (i : ℤ) + 1 ≤ (j : ℤ) + 1 by omega,
      show (i : ℤ) ≤ (j : ℤ) + 1 by omega, show (i : ℤ) + 2 ≤ (j : ℤ) + 1 by omega]
    field_simp [hn_ne]; linear_combination -gamma ((n : ℤ) - (j : ℤ)) * hrec
  · have hrec := gamma_succ_add_pred ((n : ℤ) - (i : ℤ))
    have hdoc := gamma_sub_mul_gamma_succ_sub n i
    rw [show (n : ℤ) - (i : ℤ) + 1 = (n : ℤ) + 1 - (i : ℤ) by ring] at hrec
    simp only [Matrix.one_apply, ↓reduceIte, W, le_rfl, show (i : ℤ) ≤ (i : ℤ) + 1 by omega,
      show ¬ ((i : ℤ) + 2 ≤ (i : ℤ) + 1) by omega,
      show (n : ℤ) + 1 - ((i : ℤ) + 2) = (n : ℤ) - (i : ℤ) - 1 by ring]
    field_simp [hn_ne]; linear_combination -gamma ((i : ℤ) + 1) * hrec + hdoc
  · rw [Matrix.one_apply_ne hij.ne', hW_ge _ (by omega), hW_ge _ (by omega), hW_ge _ (by omega),
      show (n : ℤ) + 1 - ((i : ℤ) + 1) = (n : ℤ) - (i : ℤ) by ring,
      show (n : ℤ) + 1 - ((i : ℤ) + 2) = (n : ℤ) - (i : ℤ) - 1 by ring]
    have hrec := gamma_succ_add_pred ((n : ℤ) - (i : ℤ))
    rw [show (n : ℤ) - (i : ℤ) + 1 = (n : ℤ) + 1 - (i : ℤ) by ring] at hrec
    field_simp [hn_ne]; linear_combination -gamma ((j : ℤ) + 1) * hrec

/-- Exact matrix inverse `(tridiagCMat n)⁻¹ = Matrix.of (cInvEntry n)` for every `n : ℕ`. -/
theorem tridiagCMat_inv_eq (n : ℕ) : (tridiagCMat n)⁻¹ = Matrix.of (cInvEntry n) :=
  Matrix.inv_eq_right_inv (tridiagCMat_mul_cInvEntry n)

/-- Entrywise evaluation `(tridiagCMat n)⁻¹ i j = cInvEntry n i j`. -/
@[simp, grind =] theorem tridiagCMat_inv_apply (n : ℕ) (i j : Fin n) :
    (tridiagCMat n)⁻¹ i j = cInvEntry n i j := by
  rw [tridiagCMat_inv_eq, Matrix.of_apply]

/-- Lower-triangular closed form of `(tridiagCMat n)⁻¹ i j` for `j ≤ i`. -/
theorem tridiagCMat_inv_apply_of_ge {n : ℕ} {i j : Fin n} (hij : j ≤ i) :
    (tridiagCMat n)⁻¹ i j =
      gamma ((j : ℤ) + 1) * gamma ((n : ℤ) - (i : ℤ)) / gamma ((n : ℤ) + 1) := by
  rw [tridiagCMat_inv_apply, cInvEntry_of_le hij]

/-- `(tridiagCMat n)⁻¹` is symmetric for every `n : ℕ`. -/
theorem tridiagCMat_inv_isSymm (n : ℕ) : ((tridiagCMat n)⁻¹).IsSymm := by
  ext i j; simp [cInvEntry_symm j i]

/-- `(tridiagCMat n)⁻¹` is centrosymmetric for every `n : ℕ`. -/
theorem tridiagCMat_inv_isCentrosymmetric (n : ℕ) : (tridiagCMat n)⁻¹.IsCentrosymmetric :=
  isCentrosymmetric_inv (tridiagCMat_isCentrosymmetric n)

/-- Every entry of `(tridiagCMat n)⁻¹` is strictly positive. -/
theorem tridiagCMat_inv_pos (n : ℕ) (i j : Fin n) : 0 < (tridiagCMat n)⁻¹ i j := by
  rw [tridiagCMat_inv_apply]; exact cInvEntry_pos i j

end TridiagInverse

/-! ### 5. Row sums, `ℓ_p` norm bounds for `(tridiagCMat n)⁻¹`, and statement-discrepancy checks -/

section TridiagNormBounds

/-- Exact closed-form `i`-th row sum of `(tridiagCMat n)⁻¹` in terms of `gamma (n + 1)`,
`gamma (i + 1)`, and `gamma (n - i)`. -/
theorem sum_tridiagCMat_inv_row (n : ℕ) (i : Fin n) :
    (∑ j : Fin n, (tridiagCMat n)⁻¹ i j) =
      (gamma ((n : ℤ) + 1) - gamma ((i : ℤ) + 1) - gamma ((n : ℤ) - (i : ℤ))) /
        (6 * gamma ((n : ℤ) + 1)) := by
  let W : ℤ → ℝ := fun t ↦
    (gamma ((n : ℤ) + 1) - gamma t - gamma ((n : ℤ) + 1 - t)) / (6 * gamma ((n : ℤ) + 1))
  let w : Fin n → ℝ := fun k ↦ W ((k : ℤ) + 1)
  have hCw : tridiagCMat n *ᵥ w = fun _ ↦ 1 := by
    ext k
    have hn_ne : gamma ((n : ℤ) + 1) ≠ 0 := (gamma_pos_of_pos (by omega)).ne'
    rw [tridiagCMat_mulVec_of_boundary_zero (by simp [W]) (by simp [W]) (fun _ ↦ rfl) k]
    dsimp only [W]
    have hrec1 := gamma_succ_add_pred ((k : ℤ) + 1)
    have hrec2 := gamma_succ_add_pred ((n : ℤ) - (k : ℤ))
    rw [show (k : ℤ) + 1 + 1 = (k : ℤ) + 2 by ring, add_sub_cancel_right] at hrec1
    rw [show (n : ℤ) - (k : ℤ) + 1 = (n : ℤ) + 1 - (k : ℤ) by ring] at hrec2
    rw [show (n : ℤ) + 1 - ((k : ℤ) + 1) = (n : ℤ) - (k : ℤ) by ring,
      show (n : ℤ) + 1 - ((k : ℤ) + 2) = (n : ℤ) - (k : ℤ) - 1 by ring]
    field_simp [hn_ne]
    linear_combination hrec1 + hrec2
  have hdet : IsUnit (tridiagCMat n).det :=
    (tridiagCMat n).isUnit_iff_isUnit_det.mp (isUnit_tridiagCMat n)
  have hinv_one : (tridiagCMat n)⁻¹ *ᵥ (fun _ : Fin n ↦ (1 : ℝ)) = w := by
    rw [← hCw, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul (tridiagCMat n) hdet, Matrix.one_mulVec]
  have hrow : (∑ j : Fin n, (tridiagCMat n)⁻¹ i j) = w i := by
    simpa [Matrix.mulVec, dotProduct] using congr_fun hinv_one i
  rw [hrow]
  dsimp only [w, W]
  rw [show (n : ℤ) + 1 - ((i : ℤ) + 1) = (n : ℤ) - (i : ℤ) by ring]

/-- Every absolute row sum of `(tridiagCMat n)⁻¹` is strictly bounded above by `1 / 6`. -/
theorem sum_abs_tridiagCMat_inv_row_lt (n : ℕ) (i : Fin n) :
    (∑ j : Fin n, |(tridiagCMat n)⁻¹ i j|) < 1 / 6 := by
  have hi_lt := i.isLt
  have habs : (∑ j : Fin n, |(tridiagCMat n)⁻¹ i j|) = ∑ j : Fin n, (tridiagCMat n)⁻¹ i j :=
    Finset.sum_congr rfl fun j _ ↦ abs_of_pos (tridiagCMat_inv_pos n i j)
  rw [habs, sum_tridiagCMat_inv_row]
  have hn_pos : 0 < gamma ((n : ℤ) + 1) := gamma_pos_of_pos (by omega)
  have hi_pos : 0 < gamma ((i : ℤ) + 1) := gamma_pos_of_pos (by omega)
  have hni_pos : 0 < gamma ((n : ℤ) - (i : ℤ)) := gamma_pos_of_pos (by omega)
  rw [div_lt_iff₀ (by positivity)]
  linarith

/-- Every absolute row sum of `(tridiagCMat n)⁻¹` is at most `1 / 6`. -/
theorem sum_abs_tridiagCMat_inv_row_le (n : ℕ) (i : Fin n) :
    (∑ j : Fin n, |(tridiagCMat n)⁻¹ i j|) ≤ 1 / 6 :=
  (sum_abs_tridiagCMat_inv_row_lt n i).le

/-- **Induced `p`-norm bound for `(tridiagCMat n)⁻¹`**: for every `n : ℕ` and every
`p ∈ ({1, 2, ⊤} : Set ℝ≥0∞)`, `Matrix.lpOpNorm p (tridiagCMat n)⁻¹ ≤ 1 / 6`. -/
theorem tridiagCMat_inv_lpOpNorm_le (n : ℕ) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ∈ ({1, 2, ⊤} : Set ℝ≥0∞)) :
    Matrix.lpOpNorm p (tridiagCMat n)⁻¹ ≤ 1 / 6 :=
  isSymm_lpOpNorm_le_of_rowSum_le (tridiagCMat_inv_isSymm n) (by norm_num)
    (sum_abs_tridiagCMat_inv_row_le n) hp

/-- At `p = 0`, for `1 ≤ n`, strict entrywise positivity of `(tridiagCMat n)⁻¹` yields
`l0SupportRatio (tridiagCMat n)⁻¹ = n`. -/
theorem tridiagCMat_inv_l0SupportRatio_eq {n : ℕ} (hn : 1 ≤ n) :
    l0SupportRatio (tridiagCMat n)⁻¹ = n := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  simpa using
    l0SupportRatio_eq_card_of_forall_ne_zero (fun i j ↦ (tridiagCMat_inv_pos n i j).ne')

/-- For `1 ≤ n`, the `p = 0` Hamming-support ratio of `(tridiagCMat n)⁻¹` is strictly larger than
`1 / 6`. -/
theorem not_tridiagCMat_inv_l0SupportRatio_le_one_sixth {n : ℕ} (hn : 1 ≤ n) :
    ¬ l0SupportRatio (tridiagCMat n)⁻¹ ≤ 1 / 6 := by
  rw [tridiagCMat_inv_l0SupportRatio_eq hn]
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  linarith

/-- Concrete `n = 7` counterexample to the literal `p = 0` bound
`l0SupportRatio (tridiagCMat 7)⁻¹ ≤ 1 / 6`. -/
theorem not_tridiagCMat_inv_seven_l0SupportRatio_le_one_sixth :
    ¬ l0SupportRatio (tridiagCMat 7)⁻¹ ≤ 1 / 6 :=
  not_tridiagCMat_inv_l0SupportRatio_le_one_sixth (by omega)

/-- For `3 ≤ n`, the infinity operator norm of `tridiagCMat n` equals `10`
(`|-1| + |8| + |-1|`). -/
theorem tridiagCMat_lpOpNorm_top_eq_ten {n : ℕ} (hn : 3 ≤ n) :
    Matrix.lpOpNorm ⊤ (tridiagCMat n) = 10 := by
  apply le_antisymm
  · refine (lpOpNorm_top_le_iff (by norm_num)).mpr fun i ↦ ?_
    have hsplit := Finset.add_sum_erase Finset.univ (fun j ↦ |tridiagCMat n i j|)
      (Finset.mem_univ i)
    have hdiag : |tridiagCMat n i i| = 8 := by simp [tridiagCMat_apply]
    have hoff : (∑ j ∈ Finset.univ.erase i, |tridiagCMat n i j|) ≤ 2 := by
      simpa only [Matrix.offDiagRowSum_def, Real.norm_eq_abs] using
        offDiagRowSum_tridiagCMat_le_two n i
    linarith
  · let j₀ : Fin n := ⟨0, by omega⟩
    let i₁ : Fin n := ⟨1, by omega⟩; let j₂ : Fin n := ⟨2, by omega⟩
    have hrow_le :=
      (lpOpNorm_top_le_iff (Matrix.lpOpNorm_nonneg ⊤ (tridiagCMat n))).mp le_rfl i₁
    have h01 : j₀ ≠ i₁ := fun h ↦ by simpa [j₀, i₁] using congrArg Fin.val h
    have h12 : i₁ ≠ j₂ := fun h ↦ by simpa [i₁, j₂] using congrArg Fin.val h
    have h02 : j₀ ≠ j₂ := fun h ↦ by simpa [j₀, j₂] using congrArg Fin.val h
    have hv0 : |tridiagCMat n i₁ j₀| = 1 := by simp [tridiagCMat_apply, h01.symm, j₀, i₁]
    have hv1 : |tridiagCMat n i₁ i₁| = 8 := by simp [tridiagCMat_apply]
    have hv2 : |tridiagCMat n i₁ j₂| = 1 := by simp [tridiagCMat_apply, h12, i₁, j₂]
    have hnot0 : j₀ ∉ ({i₁, j₂} : Finset (Fin n)) := by simp [h01, h02]
    calc
      (10 : ℝ) = |tridiagCMat n i₁ j₀| + (|tridiagCMat n i₁ i₁| + |tridiagCMat n i₁ j₂|) := by
        rw [hv0, hv1, hv2]; norm_num
      _ = ∑ j ∈ ({j₀, i₁, j₂} : Finset (Fin n)), |tridiagCMat n i₁ j| := by
        rw [Finset.sum_insert hnot0, Finset.sum_pair h12]
      _ ≤ ∑ j : Fin n, |tridiagCMat n i₁ j| :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ abs_nonneg _
      _ ≤ Matrix.lpOpNorm ⊤ (tridiagCMat n) := hrow_le

/-- At `n = 7`, `Matrix.lpOpNorm ⊤ (tridiagCMat 7) = 10` differs from the literal display
`1 / 6 - 2 / r₁ ^ 4`. -/
theorem tridiagCMat_seven_lpOpNorm_top_ne :
    Matrix.lpOpNorm ⊤ (tridiagCMat 7) ≠ 1 / 6 - 2 / r₁ ^ 4 := by
  rw [tridiagCMat_lpOpNorm_top_eq_ten (by omega)]
  have := r₁_pos; have hpos : 0 < 2 / r₁ ^ 4 := by positivity
  linarith

/-- At `n = 7`, `Matrix.lpOpNorm ⊤ (tridiagCMat 7)⁻¹` is strictly greater than (and hence unequal
to) `1 / 6 - 2 / r₁ ^ 4`. -/
theorem tridiagCMat_inv_lpOpNorm_top_seven_ne :
    Matrix.lpOpNorm ⊤ (tridiagCMat 7)⁻¹ ≠ 1 / 6 - 2 / r₁ ^ 4 := by
  apply ne_of_gt
  let i₃ : Fin 7 := ⟨3, by omega⟩
  have hrow_le :=
    (lpOpNorm_top_le_iff (Matrix.lpOpNorm_nonneg ⊤ (tridiagCMat 7)⁻¹)).mp le_rfl i₃
  have habs : (∑ j : Fin 7, |(tridiagCMat 7)⁻¹ i₃ j|) = ∑ j : Fin 7, (tridiagCMat 7)⁻¹ i₃ j :=
    Finset.sum_congr rfl fun j _ ↦ abs_of_pos (tridiagCMat_inv_pos 7 i₃ j)
  rw [habs, sum_tridiagCMat_inv_row] at hrow_le
  norm_num [i₃] at hrow_le
  have hg8 : gamma 8 = 2 * gamma 4 * alpha 4 := by simpa using gamma_two_mul 4
  have hg4_pos : 0 < gamma 4 := gamma_pos_of_pos (by omega)
  have ha4_pos : 0 < alpha 4 := alpha_pos 4
  have hr₁_pos : 0 < r₁ ^ 4 := pow_pos r₁_pos 4
  have hr₂_pos : 0 < r₂ ^ 4 := pow_pos r₂_pos 4
  have hrow_simp : (gamma 8 - gamma 4 - gamma 4) / (6 * gamma 8) = 1 / 6 - 1 / (6 * alpha 4) := by
    rw [hg8]; field_simp [hg4_pos.ne', ha4_pos.ne']; ring
  rw [hrow_simp] at hrow_le
  have ha4_gt : r₁ ^ 4 < 2 * alpha 4 := by
    have ha := alpha_eq_half_add 4; norm_cast at ha; linarith
  have hfrac_lt : 1 / (6 * alpha 4) < 2 / r₁ ^ 4 := by
    rw [div_lt_div_iff₀ (by positivity) hr₁_pos]; linarith
  linarith

end TridiagNormBounds

end Papers.arxiv_2103_09868.SevenDiagToeplitz
