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

public import Papers.arxiv_2103_09868.Pentadiagonal

/-!
# The Seven-Diagonal Toeplitz Case: Explicit Inverse, Positive Definiteness, and Norm Bounds

Complete formalization of Section 3 of Kurmanbek, Erlangga, and Amanbek (`arXiv:2103.09868v1`) for
the pure symmetric seven-diagonal Toeplitz matrix
`toeplitzSevenDiagMat n = sevenDiagMat n 56 (-39)`:

1. **Three-sum representation and closed-form inverse of `prodDMat n`**: splitting `(prodDMat n)⁻¹`
   on the lower triangle `j ≤ i` into lower, middle, and reversed upper sums, and proving the exact
   centrosymmetric closed form `(prodDMat n)⁻¹ = Matrix.of (dInvEntry n)`.
2. **Closed-form capacitance entries and determinant positivity**: exact rational–Chebyshev formulas
   for `capMMat n 0 0` and `capMMat n 0 1`, strict inequalities `0 < capMMat n 0 1 < capMMat n 0 0`,
   `1 < capMMat n 0 0 - capMMat n 0 1` (`2 ≤ n`), `1 < capMMat n 0 0 + capMMat n 0 1` (`1 ≤ n`), and
   `0 < (capMMat n).det` for all `n : ℕ`.
3. **Explicit inverse, positive definiteness, and entrywise positivity of `A_n`**:
   Woodbury inverse formula and explicit entrywise formula for `(toeplitzSevenDiagMat n)⁻¹`,
   symmetric positive definiteness of `toeplitzSevenDiagMat n` for every `n : ℕ` via an exact
   `(n + 3) × n` banded Gram factorization, and strict entrywise positivity
   `0 < (toeplitzSevenDiagMat n)⁻¹ i j`.
4. **Row-sum decomposition and induced `ℓ_p` norm bounds (`p ∈ {1, 2, ⊤}`)**: closed forms and
   estimates for the auxiliary quantities `thetaOne`, `thetaTwo`, `gSeq`, `piOne`, `piTwo`, and
   `piThree`, the exact row-sum identity for `(toeplitzSevenDiagMat n)⁻¹`, the sharp bound
   `((toeplitzSevenDiagMat n)⁻¹).lpOpNorm p ≤ ((n + 1) ^ 2 * (n + 3) ^ 2) / 2304`, and the stated
   upper bound of the paper for every `n : ℕ` and `p ∈ {1, 2, ⊤}`.

## Main declarations

- `SevenDiagToeplitz.prodDMat_inv_eq_three_sum`, `SevenDiagToeplitz.dInvEta`,
  `SevenDiagToeplitz.dInvZeta1`, `SevenDiagToeplitz.dInvZeta2`, `SevenDiagToeplitz.dInvZeta3`,
  `SevenDiagToeplitz.dInvLowerFormula`, `SevenDiagToeplitz.dInvEntry`,
  `SevenDiagToeplitz.dInvEntry_rev`, `SevenDiagToeplitz.prodDMat_inv_eq_dInvEntry`,
  `SevenDiagToeplitz.prodDMat_inv_apply_dInvEntry`, `SevenDiagToeplitz.prodDMat_inv_apply_of_ge`.
- `SevenDiagToeplitz.capMMat_zero_zero_eq_dInv`, `SevenDiagToeplitz.capMMat_zero_one_eq_dInv`,
  `SevenDiagToeplitz.capMMat_zero_zero_eq`, `SevenDiagToeplitz.capMMat_zero_one_eq`,
  `SevenDiagToeplitz.capMMat_zero_one_pos`, `SevenDiagToeplitz.one_lt_capMMat_sub`,
  `SevenDiagToeplitz.capMMat_zero_one_lt_zero_zero`, `SevenDiagToeplitz.one_lt_capMMat_add`,
  `SevenDiagToeplitz.det_capMMat_pos`, `SevenDiagToeplitz.isUnit_capMMat`.
- `SevenDiagToeplitz.toeplitzSevenDiagMat_det_eq`,
  `SevenDiagToeplitz.det_toeplitzSevenDiagMat_pos`,
  `SevenDiagToeplitz.isUnit_toeplitzSevenDiagMat`,
  `SevenDiagToeplitz.toeplitzSevenDiagMat_inv_eq_woodbury`,
  `SevenDiagToeplitz.toeplitzSevenDiagMat_inv_apply`,
  `SevenDiagToeplitz.toeplitzSevenDiagMat_inv_isSymm`,
  `SevenDiagToeplitz.toeplitzSevenDiagMat_inv_isCentrosymmetric`,
  `SevenDiagToeplitz.posDef_toeplitzSevenDiagMat`,
  `SevenDiagToeplitz.toeplitzSevenDiagMat_inv_pos`.
- `SevenDiagToeplitz.thetaOne`, `SevenDiagToeplitz.thetaTwo`, `SevenDiagToeplitz.gSeq`,
  `SevenDiagToeplitz.piOne`, `SevenDiagToeplitz.piTwo`, `SevenDiagToeplitz.piThree`,
  `SevenDiagToeplitz.thetaOne_eq`, `SevenDiagToeplitz.thetaTwo_eq`, `SevenDiagToeplitz.gSeq_eq`,
  `SevenDiagToeplitz.gSeq_pos`, `SevenDiagToeplitz.gSeq_le`, `SevenDiagToeplitz.piThree_le`,
  `SevenDiagToeplitz.sum_abs_toeplitzSevenDiagMat_inv_row`,
  `SevenDiagToeplitz.sum_prodDMat_inv_row`, `SevenDiagToeplitz.piTwo_eq`,
  `SevenDiagToeplitz.piTwo_le`, `SevenDiagToeplitz.piTwo_le_seven_mul_sq`,
  `SevenDiagToeplitz.not_piTwo_seven_le_sq_div_432`,
  `SevenDiagToeplitz.toeplitzSevenDiagMat_inv_lpOpNorm_le_sharp`,
  `SevenDiagToeplitz.toeplitzSevenDiagMat_inv_lpOpNorm_le`.

## Source correspondence

Corresponds to `seven_diag_man.tex` (`arXiv:2103.09868v1`),
Section 3 (`\label{sec:Toeplitz}`):
- `\label{eq:dinv}` and `\label{eq:Dinv}`: `prodDMat_inv_eq_three_sum`, `dInvEta`, `dInvZeta1`,
  `dInvZeta2`, `dInvZeta3`, `dInvLowerFormula`, `dInvEntry`, `prodDMat_inv_eq_dInvEntry`,
  `prodDMat_inv_apply_dInvEntry`, `prodDMat_inv_apply_of_ge`.
- `\label{eq:a}`, `\label{eq:b}`, and `\label{lem:M}`: `capMMat_zero_zero_eq_dInv`,
  `capMMat_zero_one_eq_dInv`, `capMMat_zero_zero_eq`, `capMMat_zero_one_eq`,
  `capMMat_zero_one_pos`, `one_lt_capMMat_sub`, `capMMat_zero_one_lt_zero_zero`,
  `one_lt_capMMat_add`, `det_capMMat_pos`, `isUnit_capMMat`.
- `\label{Aninv}`, `\label{eq:aijinv}`, and `\label{Ainvspd}`: `toeplitzSevenDiagMat_det_eq`,
  `det_toeplitzSevenDiagMat_pos`, `isUnit_toeplitzSevenDiagMat`,
  `toeplitzSevenDiagMat_inv_eq_woodbury`, `toeplitzSevenDiagMat_inv_apply`,
  `posDef_toeplitzSevenDiagMat`, `toeplitzSevenDiagMat_inv_pos`.
- `\label{theo:1}` (Section 3.2): `thetaOne_eq`, `thetaTwo_eq`, `gSeq_eq`, `gSeq_le`, `piThree_le`,
  `sum_abs_toeplitzSevenDiagMat_inv_row`, `piTwo_eq`, `piTwo_le`, `piTwo_le_seven_mul_sq`,
  `not_piTwo_seven_le_sq_div_432`, `piOne_le`, `toeplitzSevenDiagMat_inv_lpOpNorm_le_sharp`,
  `toeplitzSevenDiagMat_inv_lpOpNorm_le`.

## Formalization notes

In `arXiv:2103.09868v1`, Section 3.2 (line 623, in the proof of `\label{theo:1}`), the display
writes `56 (n + 1) ^ 2 / 3456 ≤ (n + 1) ^ 2 / 432`; since `56 / 3456 = 7 / 432`, the ratio is
`7 / 432` rather than `1 / 432`, and at `n = 7` one has `π₂ > (7 + 1) ^ 2 / 432`
(`not_piTwo_seven_le_sq_div_432`). The valid bounds `π₂ ≤ (55 n ^ 2 + 7 n + 14) / 3456` and
`π₂ ≤ 7 (n + 1) ^ 2 / 432` are formalized in `piTwo_le` and `piTwo_le_seven_mul_sq`. Because the
perturbation term `-π₂ / (m₁₁ + m₁₂) * g(i)` in `sum_abs_toeplitzSevenDiagMat_inv_row` is
nonpositive (`0 < π₂`, `0 < m₁₁ + m₁₂`, `0 < g(i)`), every absolute row sum of `A_n⁻¹` is bounded
above by the corresponding row sum of `D_n⁻¹`, so both the sharper bound
`toeplitzSevenDiagMat_inv_lpOpNorm_le_sharp` and the stated bound
`toeplitzSevenDiagMat_inv_lpOpNorm_le` of `\label{theo:1}` remain true for all `n : ℕ`.
-/

@[expose] public section

open scoped ENNReal Matrix NNReal Real

namespace Papers.arxiv_2103_09868.SevenDiagToeplitz

private lemma cast_fin_rev_real {n : ℕ} (i : Fin n) : (i.rev : ℝ) = (n : ℝ) - 1 - (i : ℝ) := by
  have hi := Fin.val_rev i; have hi_lt := i.isLt
  have hcast : ((i.rev : ℕ) : ℝ) + (i : ℝ) + 1 = (n : ℝ) := by
    exact_mod_cast (by omega : (i.rev : ℕ) + (i : ℕ) + 1 = n)
  linarith

private lemma cast_fin_rev_int {n : ℕ} (i : Fin n) : (i.rev : ℤ) = (n : ℤ) - 1 - (i : ℤ) := by
  have hi := Fin.val_rev i; have hi_lt := i.isLt; omega

private lemma tridiagCMat_mulVec_stencil {n : ℕ} {w : Fin n → ℝ} {W : ℤ → ℝ}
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

/-! ### 1. Three-sum representation and closed-form inverse of `prodDMat` -/

section ProdDMatInverse

/-- Three-sum decomposition of `(prodDMat n)⁻¹ i j` on the lower triangle `j ≤ i` into sums over
`k ≤ j`, `j < k ≤ i`, and reversed upper indices `k < i.rev`. -/
theorem prodDMat_inv_eq_three_sum {n : ℕ} {i j : Fin n} (hij : j ≤ i) :
    (prodDMat n)⁻¹ i j =
      (∑ k ∈ Finset.Iic j,
          gamma ((k : ℤ) + 1) * gamma ((n : ℤ) - (i : ℤ)) / gamma ((n : ℤ) + 1) *
            (pentadiagBMat n)⁻¹ j k) +
        (∑ k ∈ Finset.Ioc j i,
          gamma ((k : ℤ) + 1) * gamma ((n : ℤ) - (i : ℤ)) / gamma ((n : ℤ) + 1) *
            (pentadiagBMat n)⁻¹ k j) +
        (∑ k ∈ Finset.Iio i.rev,
          gamma ((i : ℤ) + 1) * gamma ((k : ℤ) + 1) / gamma ((n : ℤ) + 1) *
            (pentadiagBMat n)⁻¹ k.rev j) := by
  rw [prodDMat_inv_eq, Matrix.mul_apply]
  have hpart : (Finset.univ : Finset (Fin n)) =
      (Finset.Iic j ∪ Finset.Ioc j i) ∪ Finset.Ioi i := by
    ext k
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_Iic, Finset.mem_Ioc,
      Finset.mem_Ioi, true_iff]
    rcases le_or_gt k j with hkj | hjk
    · exact Or.inl (Or.inl hkj)
    · rcases le_or_gt k i with hki | hik
      · exact Or.inl (Or.inr ⟨hjk, hki⟩)
      · exact Or.inr hik
  have hdisj1 : Disjoint (Finset.Iic j) (Finset.Ioc j i) :=
    Finset.disjoint_left.mpr fun k hk1 hk2 ↦
      (Finset.mem_Ioc.mp hk2).1.not_ge (Finset.mem_Iic.mp hk1)
  have hdisj2 : Disjoint (Finset.Iic j ∪ Finset.Ioc j i) (Finset.Ioi i) := by
    refine Finset.disjoint_left.mpr fun k hk1 hk2 ↦ ?_
    have hik : i < k := Finset.mem_Ioi.mp hk2
    rcases Finset.mem_union.mp hk1 with hle | hoc
    · exact hik.not_ge ((Finset.mem_Iic.mp hle).trans hij)
    · exact hik.not_ge (Finset.mem_Ioc.mp hoc).2
  rw [hpart, Finset.sum_union hdisj2, Finset.sum_union hdisj1]
  congr 1
  · congr 1
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [tridiagCMat_inv_apply_of_ge ((Finset.mem_Iic.mp hk).trans hij),
        (pentadiagBMat_inv_isSymm n).apply k j]
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [tridiagCMat_inv_apply_of_ge (Finset.mem_Ioc.mp hk).2]
  · refine Finset.sum_nbij Fin.rev (fun k hk ↦ ?_) Fin.rev_injective.injOn (fun m hm ↦ ?_)
      fun k hk ↦ ?_
    · exact Finset.mem_Iio.mpr (Fin.rev_lt_rev.mpr (Finset.mem_Ioi.mp hk))
    · refine ⟨m.rev, Finset.mem_Ioi.mpr ?_, Fin.rev_rev m⟩
      simpa using Fin.rev_lt_rev.mpr (Finset.mem_Iio.mp hm)
    · have hik : i < k := Finset.mem_Ioi.mp hk
      rw [(tridiagCMat_inv_isSymm n).apply k i, tridiagCMat_inv_apply_of_ge hik.le, Fin.rev_rev]
      have hnk : (n : ℤ) - (k : ℤ) = (k.rev : ℤ) + 1 := by
        rw [cast_fin_rev_int k]; ring
      rw [hnk]

/-- Scaling factor `η = -1 / (6 * (n + 1) * (n + 2) * (n + 3))` in the closed-form inverse of
`prodDMat n`. -/
noncomputable def dInvEta (n : ℕ) : ℝ :=
  -1 / (6 * ((n : ℝ) + 1) * ((n : ℝ) + 2) * ((n : ℝ) + 3))

/-- Definitional expansion of `SevenDiagToeplitz.dInvEta`. -/
theorem dInvEta_def (n : ℕ) :
    dInvEta n = -1 / (6 * ((n : ℝ) + 1) * ((n : ℝ) + 2) * ((n : ℝ) + 3)) := rfl

/-- Polynomial coefficient `ζ₁(n, i, j)` (in 1-based real arguments `i, j`) in the lower-triangular
closed form of `(prodDMat n)⁻¹`. -/
noncomputable def dInvZeta1 (n : ℕ) (i j : ℝ) : ℝ :=
  j * (j + 1) *
    ((j - 3 * i - 1) * (n : ℝ) ^ 3 +
      (6 * j + 6 * i ^ 2 - 12 * i - 4) * (n : ℝ) ^ 2 +
      ((-3 * i ^ 2 - 3 * i + 10) * j - 3 * i ^ 3 + 18 * i ^ 2 - 15 * i - 5) * (n : ℝ) +
      (2 * i ^ 3 - 3 * i ^ 2 - 3 * i + 5) * j - 5 * i ^ 3 + 12 * i ^ 2 - 6 * i - 2) / 6

/-- Definitional expansion of `SevenDiagToeplitz.dInvZeta1`. -/
theorem dInvZeta1_def (n : ℕ) (i j : ℝ) :
    dInvZeta1 n i j =
      j * (j + 1) *
        ((j - 3 * i - 1) * (n : ℝ) ^ 3 +
          (6 * j + 6 * i ^ 2 - 12 * i - 4) * (n : ℝ) ^ 2 +
          ((-3 * i ^ 2 - 3 * i + 10) * j - 3 * i ^ 3 + 18 * i ^ 2 - 15 * i - 5) * (n : ℝ) +
          (2 * i ^ 3 - 3 * i ^ 2 - 3 * i + 5) * j - 5 * i ^ 3 + 12 * i ^ 2 - 6 * i - 2) / 6 :=
  rfl

/-- Polynomial coefficient `ζ₂(n, j) = (n + 1) * j * (n + 1 - j) * (n + 2 - j) / 6` (in 1-based
real argument `j`) in the closed form of `(prodDMat n)⁻¹`. -/
noncomputable def dInvZeta2 (n : ℕ) (j : ℝ) : ℝ :=
  ((n : ℝ) + 1) * j * ((n : ℝ) + 1 - j) * ((n : ℝ) + 2 - j) / 6

/-- Definitional expansion of `SevenDiagToeplitz.dInvZeta2`. -/
theorem dInvZeta2_def (n : ℕ) (j : ℝ) :
    dInvZeta2 n j = ((n : ℝ) + 1) * j * ((n : ℝ) + 1 - j) * ((n : ℝ) + 2 - j) / 6 := rfl

/-- Polynomial coefficient `ζ₃(n, j) = (n + 1) * j * (j + 1) * (n + 1 - j) / 6` (in 1-based real
argument `j`) in the closed form of `(prodDMat n)⁻¹`. -/
noncomputable def dInvZeta3 (n : ℕ) (j : ℝ) : ℝ :=
  ((n : ℝ) + 1) * j * (j + 1) * ((n : ℝ) + 1 - j) / 6

/-- Definitional expansion of `SevenDiagToeplitz.dInvZeta3`. -/
theorem dInvZeta3_def (n : ℕ) (j : ℝ) :
    dInvZeta3 n j = ((n : ℝ) + 1) * j * (j + 1) * ((n : ℝ) + 1 - j) / 6 := rfl

/-- Lower-triangular closed-form expression for `(prodDMat n)⁻¹ i j` (`j ≤ i`), retaining the
explicit D'Ocagne quotient `(gamma (n - i) * gamma (i + 2) - gamma (n - 1 - i) * gamma (i + 1)) /
gamma (n + 1)`. -/
noncomputable def dInvLowerFormula (n : ℕ) (i j : Fin n) : ℝ :=
  let ii : ℝ := (i : ℝ) + 1
  let jj : ℝ := (j : ℝ) + 1
  gamma ((j : ℤ) + 1) * gamma ((n : ℤ) - (i : ℤ)) / (36 * gamma ((n : ℤ) + 1)) +
    dInvEta n * dInvZeta1 n ii jj *
      ((gamma ((n : ℤ) - (i : ℤ)) * gamma ((i : ℤ) + 2) -
          gamma ((n : ℤ) - 1 - (i : ℤ)) * gamma ((i : ℤ) + 1)) /
        gamma ((n : ℤ) + 1)) +
    dInvEta n *
      (dInvZeta2 n jj * (gamma ((n : ℤ) - (i : ℤ)) / gamma ((n : ℤ) + 1)) +
        dInvZeta3 n jj * (gamma ((i : ℤ) + 1) / gamma ((n : ℤ) + 1)))

/-- Definitional expansion of `SevenDiagToeplitz.dInvLowerFormula`. -/
theorem dInvLowerFormula_def (n : ℕ) (i j : Fin n) :
    dInvLowerFormula n i j =
      gamma ((j : ℤ) + 1) * gamma ((n : ℤ) - (i : ℤ)) / (36 * gamma ((n : ℤ) + 1)) +
        dInvEta n * dInvZeta1 n ((i : ℝ) + 1) ((j : ℝ) + 1) *
          ((gamma ((n : ℤ) - (i : ℤ)) * gamma ((i : ℤ) + 2) -
              gamma ((n : ℤ) - 1 - (i : ℤ)) * gamma ((i : ℤ) + 1)) /
            gamma ((n : ℤ) + 1)) +
        dInvEta n *
          (dInvZeta2 n ((j : ℝ) + 1) * (gamma ((n : ℤ) - (i : ℤ)) / gamma ((n : ℤ) + 1)) +
            dInvZeta3 n ((j : ℝ) + 1) * (gamma ((i : ℤ) + 1) / gamma ((n : ℤ) + 1))) := rfl

private lemma dInvLowerFormula_eq_simplified (n : ℕ) (i j : Fin n) :
    dInvLowerFormula n i j =
      gamma ((j : ℤ) + 1) * gamma ((n : ℤ) - (i : ℤ)) / (36 * gamma ((n : ℤ) + 1)) +
        dInvEta n * dInvZeta1 n ((i : ℝ) + 1) ((j : ℝ) + 1) +
        dInvEta n *
          (dInvZeta2 n ((j : ℝ) + 1) * (gamma ((n : ℤ) - (i : ℤ)) / gamma ((n : ℤ) + 1)) +
            dInvZeta3 n ((j : ℝ) + 1) * (gamma ((i : ℤ) + 1) / gamma ((n : ℤ) + 1))) := by
  have hn_ne : gamma ((n : ℤ) + 1) ≠ 0 := (gamma_pos_of_pos (by omega)).ne'
  have hdoc := gamma_sub_mul_gamma_succ_sub (n : ℤ) ((i : ℤ) + 1)
  rw [show (n : ℤ) + 1 - ((i : ℤ) + 1) = (n : ℤ) - (i : ℤ) by ring,
    show (i : ℤ) + 1 + 1 = (i : ℤ) + 2 by ring,
    show (n : ℤ) - ((i : ℤ) + 1) = (n : ℤ) - 1 - (i : ℤ) by ring] at hdoc
  rw [dInvLowerFormula_def, hdoc, div_self hn_ne, mul_one]

private lemma dInvLowerFormula_diag_rev (n : ℕ) (j : Fin n) :
    dInvLowerFormula n j.rev j.rev = dInvLowerFormula n j j := by
  rw [dInvLowerFormula_eq_simplified, dInvLowerFormula_eq_simplified,
    show (j.rev : ℤ) + 1 = (n : ℤ) - (j : ℤ) by rw [cast_fin_rev_int]; ring,
    show (n : ℤ) - (j.rev : ℤ) = (j : ℤ) + 1 by rw [cast_fin_rev_int]; ring,
    cast_fin_rev_real]
  simp only [dInvZeta1_def, dInvZeta2_def, dInvZeta3_def]
  ring

/-- Closed-form `(i, j)` entry of the centrosymmetric inverse `(prodDMat n)⁻¹`, equal to
`dInvLowerFormula n i j` for `j ≤ i` and `dInvLowerFormula n i.rev j.rev` for `i < j`. -/
noncomputable def dInvEntry (n : ℕ) (i j : Fin n) : ℝ :=
  if j ≤ i then dInvLowerFormula n i j else dInvLowerFormula n i.rev j.rev

/-- Definitional expansion of `SevenDiagToeplitz.dInvEntry`. -/
theorem dInvEntry_def (n : ℕ) (i j : Fin n) :
    dInvEntry n i j =
      if j ≤ i then dInvLowerFormula n i j else dInvLowerFormula n i.rev j.rev := rfl

/-- Evaluation of `dInvEntry n i j` on the lower triangle `j ≤ i`. -/
theorem dInvEntry_of_le {n : ℕ} {i j : Fin n} (hij : j ≤ i) :
    dInvEntry n i j = dInvLowerFormula n i j := by
  rw [dInvEntry_def]; exact ite_eq_left_iff.mpr fun h ↦ absurd hij h

/-- Evaluation of `dInvEntry n i j` on the strict upper triangle `i < j`. -/
theorem dInvEntry_of_lt {n : ℕ} {i j : Fin n} (hij : i < j) :
    dInvEntry n i j = dInvLowerFormula n i.rev j.rev := by
  rw [dInvEntry_def]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hij.not_ge

/-- Centrosymmetry `dInvEntry n i.rev j.rev = dInvEntry n i j` for all `i, j : Fin n`. -/
theorem dInvEntry_rev (n : ℕ) (i j : Fin n) :
    dInvEntry n i.rev j.rev = dInvEntry n i j := by
  rcases lt_trichotomy i j with hij | rfl | hij
  · rw [dInvEntry_of_le (Fin.rev_lt_rev.mpr hij).le, dInvEntry_of_lt hij]
  · rw [dInvEntry_of_le le_rfl, dInvEntry_of_le le_rfl, dInvLowerFormula_diag_rev]
  · rw [dInvEntry_of_lt (Fin.rev_lt_rev.mpr hij), dInvEntry_of_le hij.le,
      Fin.rev_rev, Fin.rev_rev]

private lemma tridiagCMat_mul_dInvEntry (n : ℕ) :
    tridiagCMat n * Matrix.of (dInvEntry n) = Matrix.of (bInvEntry n) := by
  ext i j
  have hi_lt := i.isLt; have hj_lt := j.isLt
  have hn_ne : gamma ((n : ℤ) + 1) ≠ 0 := (gamma_pos_of_pos (by omega)).ne'
  have hden : 6 * ((n : ℝ) + 1) * ((n : ℝ) + 2) * ((n : ℝ) + 3) ≠ 0 := by positivity
  let J : ℝ := (j : ℝ) + 1
  let G : ℤ → ℝ := fun t ↦
    dInvEta n *
      (dInvZeta2 n J * (gamma ((n : ℤ) + 1 - t) / gamma ((n : ℤ) + 1)) +
        dInvZeta3 n J * (gamma t / gamma ((n : ℤ) + 1)))
  let Z : ℤ → ℝ := fun t ↦
    if t ≤ (j : ℤ) + 1 then
      dInvEta n * dInvZeta1 n ((n : ℝ) + 1 - (t : ℝ)) ((n : ℝ) + 1 - J)
    else
      dInvEta n * dInvZeta1 n (t : ℝ) J
  let W : ℤ → ℝ := fun t ↦ G t + Z t
  let R : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun k c ↦
    dInvEntry n k c - (1 / 36 : ℝ) * (tridiagCMat n)⁻¹ k c
  have hdecomp : Matrix.of (dInvEntry n) = (1 / 36 : ℝ) • (tridiagCMat n)⁻¹ + R := by
    ext k c; simp [R]
  have hw : ∀ k : Fin n, R k j = W ((k : ℤ) + 1) := fun k ↦ by
    dsimp only [R, W, G, Z, J]
    rw [Matrix.of_apply, tridiagCMat_inv_apply]
    by_cases hkj : k ≤ j
    · have hkZ : (k : ℤ) + 1 ≤ (j : ℤ) + 1 := by exact_mod_cast Nat.add_le_add_right hkj 1
      simp only [hkZ, ↓reduceIte]
      rcases hkj.eq_or_lt with rfl | hklt
      · rw [dInvEntry_of_le le_rfl, dInvLowerFormula_eq_simplified, cInvEntry_of_le le_rfl,
          show (n : ℤ) + 1 - ((k : ℤ) + 1) = (n : ℤ) - (k : ℤ) by ring]
        push_cast; simp only [dInvZeta1_def]; ring
      · rw [dInvEntry_of_lt hklt, dInvLowerFormula_eq_simplified, cInvEntry_of_lt hklt,
          show (k.rev : ℤ) + 1 = (n : ℤ) - (k : ℤ) by rw [cast_fin_rev_int]; ring,
          show (n : ℤ) - (k.rev : ℤ) = (k : ℤ) + 1 by rw [cast_fin_rev_int]; ring,
          show (j.rev : ℤ) + 1 = (n : ℤ) - (j : ℤ) by rw [cast_fin_rev_int]; ring,
          show (n : ℤ) + 1 - ((k : ℤ) + 1) = (n : ℤ) - (k : ℤ) by ring,
          cast_fin_rev_real k, cast_fin_rev_real j]
        push_cast; simp only [dInvZeta1_def, dInvZeta2_def, dInvZeta3_def]; ring
    · have hkZ : ¬ ((k : ℤ) + 1 ≤ (j : ℤ) + 1) := by omega
      have hjk : j ≤ k := (lt_of_not_ge hkj).le
      simp only [hkZ, ↓reduceIte]
      rw [dInvEntry_of_le hjk, dInvLowerFormula_eq_simplified, cInvEntry_of_le hjk,
        show (n : ℤ) + 1 - ((k : ℤ) + 1) = (n : ℤ) - (k : ℤ) by ring]
      push_cast; ring
  have hW0 : W 0 = 0 := by
    dsimp only [W, G, Z]
    simp only [show (0 : ℤ) ≤ (j : ℤ) + 1 by omega, ↓reduceIte, sub_zero, gamma_zero, zero_div,
      mul_zero, add_zero, div_self hn_ne, mul_one, Int.cast_zero]
    simp only [dInvZeta1_def, dInvZeta2_def, J]; ring
  have hWn : W ((n : ℤ) + 1) = 0 := by
    dsimp only [W, G, Z]
    simp only [show ¬ ((n : ℤ) + 1 ≤ (j : ℤ) + 1) by omega, ↓reduceIte, sub_self, gamma_zero,
      zero_div, mul_zero, zero_add, div_self hn_ne, mul_one]
    push_cast; simp only [dInvZeta1_def, dInvZeta3_def, J]; ring
  have hCdet : IsUnit (tridiagCMat n).det :=
    (tridiagCMat n).isUnit_iff_isUnit_det.mp (isUnit_tridiagCMat n)
  rw [hdecomp, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_nonsing_inv _ hCdet, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul,
    show (tridiagCMat n * R) i j = (tridiagCMat n *ᵥ fun k ↦ R k j) i by
      simp [Matrix.mul_apply, Matrix.mulVec, dotProduct],
    tridiagCMat_mulVec_stencil hW0 hWn hw i, Matrix.of_apply]
  have hG_stencil : 8 * G ((i : ℤ) + 1) - G (i : ℤ) - G ((i : ℤ) + 2) = 0 := by
    dsimp only [G]
    have hrec1 := gamma_succ_add_pred ((i : ℤ) + 1)
    have hrec2 := gamma_succ_add_pred ((n : ℤ) - (i : ℤ))
    rw [show (i : ℤ) + 1 + 1 = (i : ℤ) + 2 by ring, add_sub_cancel_right] at hrec1
    rw [show (n : ℤ) - (i : ℤ) + 1 = (n : ℤ) + 1 - (i : ℤ) by ring] at hrec2
    rw [show (n : ℤ) + 1 - ((i : ℤ) + 1) = (n : ℤ) - (i : ℤ) by ring,
      show (n : ℤ) + 1 - ((i : ℤ) + 2) = (n : ℤ) - (i : ℤ) - 1 by ring]
    field_simp [hn_ne]
    linear_combination -dInvEta n * dInvZeta3 n J * hrec1 - dInvEta n * dInvZeta2 n J * hrec2
  have hW_stencil : 8 * W ((i : ℤ) + 1) - W (i : ℤ) - W ((i : ℤ) + 2) =
      8 * Z ((i : ℤ) + 1) - Z (i : ℤ) - Z ((i : ℤ) + 2) := by
    dsimp only [W]; linarith [hG_stencil]
  rw [hW_stencil]
  have hZ_ge : ∀ t : ℤ, (j : ℤ) + 1 ≤ t → Z t = dInvEta n * dInvZeta1 n (t : ℝ) J := fun t ht ↦ by
    dsimp only [Z]
    rcases ht.eq_or_lt with rfl | htlt
    · simp only [le_rfl, ↓reduceIte]; push_cast; simp only [dInvZeta1_def, J]; ring
    · simp [htlt.not_ge]
  rcases lt_trichotomy i j with hij | rfl | hij
  · rw [Matrix.one_apply_ne hij.ne, mul_zero, zero_add, bInvEntry_of_lt hij]
    dsimp only [Z]
    simp only [show (i : ℤ) + 1 ≤ (j : ℤ) + 1 by omega, show (i : ℤ) ≤ (j : ℤ) + 1 by omega,
      show (i : ℤ) + 2 ≤ (j : ℤ) + 1 by omega, ↓reduceIte]
    push_cast; simp only [dInvEta_def, dInvZeta1_def, J]; field_simp [hden]; ring
  · rw [Matrix.one_apply_eq, mul_one, bInvEntry_of_le le_rfl, hZ_ge ((i : ℤ) + 1) le_rfl,
      hZ_ge ((i : ℤ) + 2) (by omega)]
    have hZ_prev : Z (i : ℤ) =
        dInvEta n * dInvZeta1 n ((n : ℝ) + 1 - (i : ℝ)) ((n : ℝ) + 1 - J) := by
      dsimp only [Z]; simp [show (i : ℤ) ≤ (i : ℤ) + 1 by omega]
    rw [hZ_prev]
    push_cast; simp only [dInvEta_def, dInvZeta1_def, J]; field_simp [hden]; ring
  · rw [Matrix.one_apply_ne hij.ne', mul_zero, zero_add, bInvEntry_of_le hij.le,
      hZ_ge ((i : ℤ) + 1) (by omega), hZ_ge (i : ℤ) (by omega), hZ_ge ((i : ℤ) + 2) (by omega)]
    push_cast; simp only [dInvEta_def, dInvZeta1_def, J]; field_simp [hden]; ring

/-- Exact matrix inverse `(prodDMat n)⁻¹ = Matrix.of (dInvEntry n)` for every `n : ℕ`. -/
theorem prodDMat_inv_eq_dInvEntry (n : ℕ) : (prodDMat n)⁻¹ = Matrix.of (dInvEntry n) := by
  have hCdet : IsUnit (tridiagCMat n).det :=
    (tridiagCMat n).isUnit_iff_isUnit_det.mp (isUnit_tridiagCMat n)
  rw [prodDMat_inv_eq, pentadiagBMat_inv_eq, ← tridiagCMat_mul_dInvEntry n, ← Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ hCdet, Matrix.one_mul]

/-- Entrywise evaluation `(prodDMat n)⁻¹ i j = dInvEntry n i j` for all `i, j : Fin n`. -/
theorem prodDMat_inv_apply_dInvEntry (n : ℕ) (i j : Fin n) :
    (prodDMat n)⁻¹ i j = dInvEntry n i j := by
  rw [prodDMat_inv_eq_dInvEntry, Matrix.of_apply]

/-- Closed-form formula for `(prodDMat n)⁻¹ i j` on the lower triangle `j ≤ i`. -/
theorem prodDMat_inv_apply_of_ge {n : ℕ} {i j : Fin n} (hij : j ≤ i) :
    (prodDMat n)⁻¹ i j =
      gamma ((j : ℤ) + 1) * gamma ((n : ℤ) - (i : ℤ)) / (36 * gamma ((n : ℤ) + 1)) +
        dInvEta n * dInvZeta1 n ((i : ℝ) + 1) ((j : ℝ) + 1) *
          ((gamma ((n : ℤ) - (i : ℤ)) * gamma ((i : ℤ) + 2) -
              gamma ((n : ℤ) - 1 - (i : ℤ)) * gamma ((i : ℤ) + 1)) /
            gamma ((n : ℤ) + 1)) +
        dInvEta n *
          (dInvZeta2 n ((j : ℝ) + 1) * (gamma ((n : ℤ) - (i : ℤ)) / gamma ((n : ℤ) + 1)) +
            dInvZeta3 n ((j : ℝ) + 1) * (gamma ((i : ℤ) + 1) / gamma ((n : ℤ) + 1))) := by
  rw [prodDMat_inv_apply_dInvEntry, dInvEntry_of_le hij, dInvLowerFormula_def]

end ProdDMatInverse

/-! ### 2. Closed-form capacitance entries and positivity of `det (capMMat n)` -/

section CapacitanceMatrix

private lemma mul_cornerUMat_zero_eq {n : ℕ} (hn : 2 ≤ n) (M : Matrix (Fin n) (Fin n) ℝ)
    (i : Fin n) : (M * cornerUMat n) i 0 = 4 * M i ⟨0, by omega⟩ - M i ⟨1, by omega⟩ := by
  let k₀ : Fin n := ⟨0, by omega⟩; let k₁ : Fin n := ⟨1, by omega⟩
  have h01 : k₀ ≠ k₁ := fun h ↦ by simpa [k₀, k₁] using congrArg Fin.val h
  rw [Matrix.mul_apply, ← Finset.sum_subset (s₁ := {k₀, k₁}) (Finset.subset_univ _)]
  · rw [Finset.sum_pair h01]; simp [cornerUMat_apply, k₀, k₁]; ring
  · intro k _ hk
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or, Fin.ext_iff, k₀, k₁] at hk
    simp [cornerUMat_apply, hk.1, hk.2]

private lemma mul_cornerUMat_one_eq {n : ℕ} (hn : 2 ≤ n) (M : Matrix (Fin n) (Fin n) ℝ)
    (i : Fin n) :
    (M * cornerUMat n) i 1 = 4 * M i ⟨n - 1, by omega⟩ - M i ⟨n - 2, by omega⟩ := by
  let k₀ : Fin n := ⟨n - 1, by omega⟩; let k₁ : Fin n := ⟨n - 2, by omega⟩
  have h01 : k₀ ≠ k₁ := fun h ↦ by have hv := congrArg Fin.val h; dsimp [k₀, k₁] at hv; omega
  rw [Matrix.mul_apply, ← Finset.sum_subset (s₁ := {k₀, k₁}) (Finset.subset_univ _)]
  · rw [Finset.sum_pair h01]
    simp only [cornerUMat_apply, Fin.val_one, one_ne_zero, ↓reduceIte, k₀, k₁]
    simp only [show n - 1 + 1 = n by omega, show ¬ (n - 2 + 1 = n) by omega,
      show n - 2 + 2 = n by omega, ↓reduceIte]
    ring
  · intro k _ hk
    have hk_lt := k.isLt
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or, Fin.ext_iff, k₀, k₁] at hk
    simp [cornerUMat_apply, show ¬ ((k : ℕ) + 1 = n) by omega, show ¬ ((k : ℕ) + 2 = n) by omega]

private lemma cornerVMat_transpose_mul_zero {n : ℕ} {α : Type*} (hn : 1 ≤ n)
    (M : Matrix (Fin n) α ℝ) (c : α) : ((cornerVMat n)ᵀ * M) 0 c = M ⟨0, by omega⟩ c := by
  rw [Matrix.mul_apply, Finset.sum_eq_single ⟨0, by omega⟩]
  · simp [cornerVMat_apply]
  · intro k _ hk
    have hk0 : (k : ℕ) ≠ 0 := fun h ↦ hk (Fin.ext h)
    simp [cornerVMat_apply, hk0]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma cornerVMat_transpose_mul_one {n : ℕ} {α : Type*} (hn : 1 ≤ n)
    (M : Matrix (Fin n) α ℝ) (c : α) : ((cornerVMat n)ᵀ * M) 1 c = M ⟨n - 1, by omega⟩ c := by
  rw [Matrix.mul_apply, Finset.sum_eq_single ⟨n - 1, by omega⟩]
  · simp [cornerVMat_apply, show n - 1 + 1 = n by omega]
  · intro k _ hk
    have hk_lt := k.isLt
    have hkn : (k : ℕ) + 1 ≠ n := fun h ↦ hk (Fin.ext (by dsimp; omega))
    simp [cornerVMat_apply, hkn]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Expression `capMMat n 0 0 = 1 + 4 * d⁻¹_{0, 0} - d⁻¹_{0, 1}` for `2 ≤ n`. -/
theorem capMMat_zero_zero_eq_dInv {n : ℕ} (hn : 2 ≤ n) :
    capMMat n 0 0 =
      1 + 4 * (prodDMat n)⁻¹ ⟨0, by omega⟩ ⟨0, by omega⟩ -
        (prodDMat n)⁻¹ ⟨0, by omega⟩ ⟨1, by omega⟩ := by
  rw [capMMat_def, Matrix.add_apply, Matrix.one_apply_eq, Matrix.mul_assoc,
    cornerVMat_transpose_mul_zero (by omega), mul_cornerUMat_zero_eq hn]
  ring

/-- Expression `capMMat n 0 1 = 4 * d⁻¹_{n - 1, 0} - d⁻¹_{n - 1, 1}` for `2 ≤ n`. -/
theorem capMMat_zero_one_eq_dInv {n : ℕ} (hn : 2 ≤ n) :
    capMMat n 0 1 =
      4 * (prodDMat n)⁻¹ ⟨n - 1, by omega⟩ ⟨0, by omega⟩ -
        (prodDMat n)⁻¹ ⟨n - 1, by omega⟩ ⟨1, by omega⟩ := by
  have hsymm : capMMat n 0 1 = capMMat n 1 0 := (capMMat_one_zero n).symm
  rw [hsymm, capMMat_def, Matrix.add_apply, Matrix.one_apply_ne one_ne_zero, zero_add,
    Matrix.mul_assoc, cornerVMat_transpose_mul_one (by omega), mul_cornerUMat_zero_eq hn]

/-- Closed-form evaluation of `capMMat n 0 0` in terms of `n`, `gamma n`, `gamma (n + 1)`, and
`alpha n` for every `n : ℕ`. -/
theorem capMMat_zero_zero_eq (n : ℕ) :
    capMMat n 0 0 =
      1 + (11 * (n : ℝ) ^ 2 + 5 * (n : ℝ)) / (36 * ((n : ℝ) + 1) * ((n : ℝ) + 2)) +
        (alpha n - (2 + 2 * (n : ℝ) * gamma n) / ((n : ℝ) + 2)) /
          (36 * gamma ((n : ℤ) + 1)) := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp [capMMat_def]
  · rcases eq_or_ne n 1 with rfl | hn1
    · have hD1 : (prodDMat 1)⁻¹ = Matrix.of (fun _ _ ↦ (1 / 48 : ℝ)) :=
        Matrix.inv_eq_right_inv (by
          ext a b; fin_cases a; fin_cases b
          simp [prodDMat_def, Matrix.mul_apply, pentadiagBMat_apply, tridiagCMat_apply]
          norm_num)
      have hcap : capMMat 1 0 0 = 13 / 12 := by
        simp [capMMat_def, hD1, Matrix.mul_apply, cornerVMat_apply, cornerUMat_apply]
        norm_num
      rw [hcap]; norm_num
    · have hn : 2 ≤ n := by omega
      have hn_ne : gamma ((n : ℤ) + 1) ≠ 0 := (gamma_pos_of_pos (by omega)).ne'
      have hden : 36 * ((n : ℝ) + 1) * ((n : ℝ) + 2) * ((n : ℝ) + 3) ≠ 0 := by positivity
      rw [capMMat_zero_zero_eq_dInv hn, prodDMat_inv_apply_dInvEntry, prodDMat_inv_apply_dInvEntry,
        dInvEntry_of_le le_rfl,
        dInvEntry_of_lt (show (⟨0, by omega⟩ : Fin n) < ⟨1, by omega⟩ by simp),
        dInvLowerFormula_eq_simplified, dInvLowerFormula_eq_simplified]
      have hrev0 : ((⟨0, by omega⟩ : Fin n).rev : ℕ) = n - 1 := by simp
      have hrev1 : ((⟨1, by omega⟩ : Fin n).rev : ℕ) = n - 2 := by simp [Fin.val_rev]
      simp only [hrev0, hrev1, Nat.cast_zero, sub_zero, zero_add, gamma_one]
      rw [show ((n - 1 : ℕ) : ℤ) + 1 = (n : ℤ) by omega,
        show (n : ℤ) - ((n - 1 : ℕ) : ℤ) = 1 by omega,
        show ((n - 2 : ℕ) : ℤ) + 1 = (n : ℤ) - 1 by omega,
        show ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) by rw [Nat.cast_sub (by omega)]; push_cast; ring,
        show ((n - 2 : ℕ) : ℝ) + 1 = (n : ℝ) - 1 by rw [Nat.cast_sub (by omega)]; push_cast; ring,
        gamma_one, alpha_eq_gamma_succ_sub_four_mul n]
      have hgm1 : gamma ((n : ℤ) - 1) = 8 * gamma n - gamma ((n : ℤ) + 1) := by
        linarith [gamma_succ_add_pred n]
      rw [hgm1]
      simp only [dInvEta_def, dInvZeta1_def, dInvZeta2_def, dInvZeta3_def]
      field_simp [hn_ne, hden]; ring

/-- Closed-form evaluation of `capMMat n 0 1` in terms of `n`, `gamma n`, and `gamma (n + 1)` for
every `n : ℕ`. -/
theorem capMMat_zero_one_eq (n : ℕ) :
    capMMat n 0 1 =
      (7 * (n : ℝ) + 4) / (18 * ((n : ℝ) + 1) * ((n : ℝ) + 2)) -
        (2 + ((n : ℝ) + gamma n) / ((n : ℝ) + 2)) / (18 * gamma ((n : ℤ) + 1)) := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp [capMMat_def]
    norm_num
  · rcases eq_or_ne n 1 with rfl | hn1
    · have hD1 : (prodDMat 1)⁻¹ = Matrix.of (fun _ _ ↦ (1 / 48 : ℝ)) :=
        Matrix.inv_eq_right_inv (by
          ext a b; fin_cases a; fin_cases b
          simp [prodDMat_def, Matrix.mul_apply, pentadiagBMat_apply, tridiagCMat_apply]
          norm_num)
      have hcap : capMMat 1 0 1 = 1 / 12 := by
        simp [capMMat_def, hD1, Matrix.mul_apply, cornerVMat_apply, cornerUMat_apply]
        norm_num
      rw [hcap]; norm_num
    · have hn : 2 ≤ n := by omega
      have hn_ne : gamma ((n : ℤ) + 1) ≠ 0 := (gamma_pos_of_pos (by omega)).ne'
      have hden : 18 * ((n : ℝ) + 1) * ((n : ℝ) + 2) * ((n : ℝ) + 3) ≠ 0 := by positivity
      rw [capMMat_zero_one_eq_dInv hn, prodDMat_inv_apply_dInvEntry, prodDMat_inv_apply_dInvEntry,
        dInvEntry_of_le (show (⟨0, by omega⟩ : Fin n) ≤ ⟨n - 1, by omega⟩ by simp),
        dInvEntry_of_le (show (⟨1, by omega⟩ : Fin n) ≤ ⟨n - 1, by omega⟩ by
          simp only [Fin.le_def]; omega),
        dInvLowerFormula_eq_simplified, dInvLowerFormula_eq_simplified]
      simp only [Nat.cast_zero, Nat.cast_one, zero_add]
      rw [show ((n - 1 : ℕ) : ℤ) + 1 = (n : ℤ) by omega,
        show (n : ℤ) - ((n - 1 : ℕ) : ℤ) = 1 by omega,
        show ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) by rw [Nat.cast_sub (by omega)]; push_cast; ring,
        show (1 : ℤ) + 1 = 2 by rfl, gamma_one, gamma_two]
      simp only [dInvEta_def, dInvZeta1_def, dInvZeta2_def, dInvZeta3_def]
      field_simp [hn_ne, hden]; ring

/-- Strict positivity `0 < capMMat n 0 1` for every `1 ≤ n`. -/
theorem capMMat_zero_one_pos {n : ℕ} (hn : 1 ≤ n) : 0 < capMMat n 0 1 := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · rw [capMMat_zero_one_eq]; norm_num
  · have hg1_pos : 0 < gamma ((n : ℤ) + 1) := gamma_pos_of_pos (by omega)
    have hmono : gamma n < gamma ((n : ℤ) + 1) :=
      gamma_strictMono_nonneg (Set.mem_Ici.mpr (by omega)) (Set.mem_Ici.mpr (by omega)) (by omega)
    have hlin : (n : ℝ) < gamma ((n : ℤ) + 1) := nat_lt_gamma_succ n
    have hn2R : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    have hcomb : capMMat n 0 1 =
        (((n : ℝ) + 1) * (gamma ((n : ℤ) + 1) - gamma n) +
          (6 * (n : ℝ) + 3) * gamma ((n : ℤ) + 1) - (3 * (n : ℝ) ^ 2 + 7 * (n : ℝ) + 4)) /
          (18 * ((n : ℝ) + 1) * ((n : ℝ) + 2) * gamma ((n : ℤ) + 1)) := by
      rw [capMMat_zero_one_eq]; field_simp [hg1_pos.ne']; ring
    rw [hcomb]
    refine div_pos ?_ (by positivity)
    have hquad : 0 ≤ ((n : ℝ) - 2) * (3 * (n : ℝ) + 2) := mul_nonneg (by linarith) (by positivity)
    nlinarith

/-- Strict lower bound `1 < capMMat n 0 0 - capMMat n 0 1` for every `2 ≤ n`. -/
theorem one_lt_capMMat_sub {n : ℕ} (hn : 2 ≤ n) : 1 < capMMat n 0 0 - capMMat n 0 1 := by
  have hg1_pos : 0 < gamma ((n : ℤ) + 1) := gamma_pos_of_pos (by omega)
  have hg_pos : 0 < gamma n := gamma_pos_of_pos (by omega)
  have hgm1_lt : gamma ((n : ℤ) - 1) < gamma n :=
    gamma_strictMono_nonneg (Set.mem_Ici.mpr (by omega)) (Set.mem_Ici.mpr (by omega)) (by omega)
  have halp : 3 * gamma n < alpha n := by
    rw [alpha_eq_four_mul_gamma_sub n]; linarith
  have hn2R : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hdiff : capMMat n 0 0 - capMMat n 0 1 - 1 =
      (11 * (n : ℝ) ^ 2 - 9 * (n : ℝ) - 8) / (36 * ((n : ℝ) + 1) * ((n : ℝ) + 2)) +
        (alpha n * ((n : ℝ) + 2) + 6 * (n : ℝ) + 6 - (2 * (n : ℝ) - 2) * gamma n) /
          (36 * ((n : ℝ) + 2) * gamma ((n : ℤ) + 1)) := by
    rw [capMMat_zero_zero_eq, capMMat_zero_one_eq]
    field_simp [hg1_pos.ne']; ring
  suffices hpos : 0 < capMMat n 0 0 - capMMat n 0 1 - 1 by linarith
  rw [hdiff]
  have h1 : 0 < 11 * (n : ℝ) ^ 2 - 9 * (n : ℝ) - 8 := by
    nlinarith [sq_nonneg ((n : ℝ) - 2)]
  have h2 : 0 < alpha n * ((n : ℝ) + 2) + 6 * (n : ℝ) + 6 - (2 * (n : ℝ) - 2) * gamma n := by
    have hmul : 3 * gamma n * ((n : ℝ) + 2) < alpha n * ((n : ℝ) + 2) :=
      mul_lt_mul_of_pos_right halp (by positivity)
    nlinarith
  exact add_pos (div_pos h1 (by positivity)) (div_pos h2 (by positivity))

private lemma one_le_capMMat_sub (n : ℕ) : 1 ≤ capMMat n 0 0 - capMMat n 0 1 := by
  rcases n with _ | _ | m
  · rw [capMMat_zero_zero_eq, capMMat_zero_one_eq]; norm_num
  · rw [capMMat_zero_zero_eq, capMMat_zero_one_eq]; norm_num
  · exact (one_lt_capMMat_sub (by omega)).le

/-- Strict dominance `capMMat n 0 1 < capMMat n 0 0` for every `n : ℕ`. -/
theorem capMMat_zero_one_lt_zero_zero (n : ℕ) : capMMat n 0 1 < capMMat n 0 0 := by
  linarith [one_le_capMMat_sub n]

/-- Strict lower bound `1 < capMMat n 0 0 + capMMat n 0 1` for every `1 ≤ n`. -/
theorem one_lt_capMMat_add {n : ℕ} (hn : 1 ≤ n) : 1 < capMMat n 0 0 + capMMat n 0 1 := by
  linarith [one_le_capMMat_sub n, capMMat_zero_one_pos hn]

/-- Strict positivity `0 < (capMMat n).det` of the `2 × 2` capacitance determinant for every
`n : ℕ`. -/
theorem det_capMMat_pos (n : ℕ) : 0 < (capMMat n).det := by
  rw [capMMat_det, show (capMMat n 0 0) ^ 2 - (capMMat n 0 1) ^ 2 =
    (capMMat n 0 0 - capMMat n 0 1) * (capMMat n 0 0 + capMMat n 0 1) by ring]
  have hsub : 0 < capMMat n 0 0 - capMMat n 0 1 := by linarith [one_le_capMMat_sub n]
  have hadd : 0 < capMMat n 0 0 + capMMat n 0 1 := by
    rcases n with _ | m
    · rw [capMMat_zero_zero_eq, capMMat_zero_one_eq]; norm_num
    · linarith [one_lt_capMMat_add (Nat.succ_pos m)]
  exact mul_pos hsub hadd

/-- The `2 × 2` capacitance matrix `capMMat n` is invertible (`IsUnit`) for every `n : ℕ`. -/
theorem isUnit_capMMat (n : ℕ) : IsUnit (capMMat n) :=
  (capMMat n).isUnit_iff_isUnit_det.mpr (det_capMMat_pos n).ne'.isUnit

end CapacitanceMatrix

/-! ### 3. Explicit inverse, positive definiteness, and entrywise positivity of `A_n` -/

section ToeplitzInverseAndPosDef

/-- Determinant factorization `(toeplitzSevenDiagMat n).det =
(capMMat n).det * (pentadiagBMat n).det * (tridiagCMat n).det` for every `n : ℕ`. -/
theorem toeplitzSevenDiagMat_det_eq (n : ℕ) :
    (toeplitzSevenDiagMat n).det =
      (capMMat n).det * (pentadiagBMat n).det * (tridiagCMat n).det := by
  rw [toeplitzSevenDiagMat_eq_lowRank, prodDMat_def,
    lowRank_det_eq_one (isUnit_pentadiagBMat n) (isUnit_tridiagCMat n), ← prodDMat_def,
    ← capMMat_def]

/-- Strict determinant positivity `0 < (toeplitzSevenDiagMat n).det` for every `n : ℕ`. -/
theorem det_toeplitzSevenDiagMat_pos (n : ℕ) : 0 < (toeplitzSevenDiagMat n).det := by
  rw [toeplitzSevenDiagMat_det_eq]
  exact mul_pos (mul_pos (det_capMMat_pos n) (det_pentadiagBMat_pos n)) (det_tridiagCMat_pos n)

/-- `toeplitzSevenDiagMat n` is invertible (`IsUnit`) for every `n : ℕ`. -/
theorem isUnit_toeplitzSevenDiagMat (n : ℕ) : IsUnit (toeplitzSevenDiagMat n) :=
  (toeplitzSevenDiagMat n).isUnit_iff_isUnit_det.mpr (det_toeplitzSevenDiagMat_pos n).ne'.isUnit

/-- **Sherman–Morrison–Woodbury inverse decomposition** of `toeplitzSevenDiagMat n` for every
`n : ℕ`. -/
theorem toeplitzSevenDiagMat_inv_eq_woodbury (n : ℕ) :
    (toeplitzSevenDiagMat n)⁻¹ =
      (prodDMat n)⁻¹ -
        (prodDMat n)⁻¹ * cornerUMat n * (capMMat n)⁻¹ * (cornerVMat n)ᵀ * (prodDMat n)⁻¹ := by
  rw [toeplitzSevenDiagMat_eq_lowRank, prodDMat_def,
    lowRank_inv_eq_one (isUnit_pentadiagBMat n) (isUnit_tridiagCMat n)
      (by rw [← prodDMat_def, ← capMMat_def]; exact isUnit_capMMat n),
    ← prodDMat_def, ← capMMat_def]

/-- `(toeplitzSevenDiagMat n)⁻¹` is symmetric for every `n : ℕ`. -/
theorem toeplitzSevenDiagMat_inv_isSymm (n : ℕ) : ((toeplitzSevenDiagMat n)⁻¹).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, (toeplitzSevenDiagMat_isSymm n).eq]

/-- `(toeplitzSevenDiagMat n)⁻¹` is centrosymmetric for every `n : ℕ`. -/
theorem toeplitzSevenDiagMat_inv_isCentrosymmetric (n : ℕ) :
    (toeplitzSevenDiagMat n)⁻¹.IsCentrosymmetric :=
  isCentrosymmetric_inv (toeplitzSevenDiagMat_isCentrosymmetric n)

private lemma mul_fin_two_mul_apply {n : ℕ} (X : Matrix (Fin n) (Fin 2) ℝ)
    (Y : Matrix (Fin 2) (Fin 2) ℝ) (Z : Matrix (Fin 2) (Fin n) ℝ) (i j : Fin n) :
    (X * Y * Z) i j =
      (X i 0 * Y 0 0 + X i 1 * Y 1 0) * Z 0 j + (X i 0 * Y 0 1 + X i 1 * Y 1 1) * Z 1 j := by
  rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.mul_apply, Fin.sum_univ_two]

/-- **Explicit entrywise inverse formula** for `(toeplitzSevenDiagMat n)⁻¹ i j` (`2 ≤ n`), valid for
all `i, j : Fin n`. -/
theorem toeplitzSevenDiagMat_inv_apply {n : ℕ} (hn : 2 ≤ n) (i j : Fin n) :
    (toeplitzSevenDiagMat n)⁻¹ i j =
      (prodDMat n)⁻¹ i j +
        (((capMMat n 0 1 * (prodDMat n)⁻¹ ⟨0, by omega⟩ j -
            capMMat n 0 0 * (prodDMat n)⁻¹ ⟨n - 1, by omega⟩ j) *
          (4 * (prodDMat n)⁻¹ i ⟨n - 1, by omega⟩ - (prodDMat n)⁻¹ i ⟨n - 2, by omega⟩) +
          (capMMat n 0 1 * (prodDMat n)⁻¹ ⟨n - 1, by omega⟩ j -
            capMMat n 0 0 * (prodDMat n)⁻¹ ⟨0, by omega⟩ j) *
          (4 * (prodDMat n)⁻¹ i ⟨0, by omega⟩ - (prodDMat n)⁻¹ i ⟨1, by omega⟩)) /
        ((capMMat n 0 0) ^ 2 - (capMMat n 0 1) ^ 2)) := by
  have hdet_ne : (capMMat n).det ≠ 0 := (det_capMMat_pos n).ne'
  rw [toeplitzSevenDiagMat_inv_eq_woodbury, Matrix.sub_apply]
  have hpert : ((prodDMat n)⁻¹ * cornerUMat n * (capMMat n)⁻¹ * (cornerVMat n)ᵀ *
      (prodDMat n)⁻¹) i j =
      (((prodDMat n)⁻¹ * cornerUMat n) * (capMMat n)⁻¹ * ((cornerVMat n)ᵀ * (prodDMat n)⁻¹)) i j :=
    by simp only [Matrix.mul_assoc]
  rw [hpert, mul_fin_two_mul_apply, mul_cornerUMat_zero_eq hn, mul_cornerUMat_one_eq hn,
    cornerVMat_transpose_mul_zero (by omega), cornerVMat_transpose_mul_one (by omega),
    inv_fin_two_zero_zero (capMMat_one_one n) (capMMat_one_zero n) hdet_ne,
    inv_fin_two_zero_one (capMMat_one_one n) (capMMat_one_zero n) hdet_ne,
    inv_fin_two_one_zero (capMMat_one_one n) (capMMat_one_zero n) hdet_ne,
    inv_fin_two_one_one (capMMat_one_one n) (capMMat_one_zero n) hdet_ne,
    capMMat_det n]
  have hden : (capMMat n 0 0) ^ 2 - (capMMat n 0 1) ^ 2 ≠ 0 := by
    rw [← capMMat_det n]; exact hdet_ne
  field_simp [hden]; ring

private noncomputable def cholCoeff : ℕ → ℝ
  | 0 => √r₂
  | 1 => -(6 + √15) * √r₂
  | 2 => (9 + 2 * √15) * √r₂
  | 3 => -(4 + √15) * √r₂
  | _ => 0

private lemma cholCoeff_of_ge_four {k : ℕ} (hk : 4 ≤ k) : cholCoeff k = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 4 := ⟨k - 4, by omega⟩
  rfl

private noncomputable def cholBandMat (n : ℕ) : Matrix (Fin (n + 3)) (Fin n) ℝ :=
  Matrix.of fun r j ↦ if (j : ℕ) ≤ (r : ℕ) then cholCoeff ((r : ℕ) - (j : ℕ)) else 0

private lemma cholBandMat_transpose_mul_self (n : ℕ) :
    (cholBandMat n)ᵀ * cholBandMat n = toeplitzSevenDiagMat n := by
  have ha2 : (√r₂) ^ 2 = 4 - √15 := by rw [Real.sq_sqrt r₂_pos.le, r₂_def]
  have h15 : (√15) ^ 2 = 15 := Real.sq_sqrt (by norm_num)
  have hb0 : cholCoeff 0 * cholCoeff 0 + cholCoeff 1 * cholCoeff 1 +
      cholCoeff 2 * cholCoeff 2 + cholCoeff 3 * cholCoeff 3 = 56 := by
    dsimp only [cholCoeff]
    calc √r₂ * √r₂ + -(6 + √15) * √r₂ * (-(6 + √15) * √r₂) +
          (9 + 2 * √15) * √r₂ * ((9 + 2 * √15) * √r₂) +
          -(4 + √15) * √r₂ * (-(4 + √15) * √r₂)
        = (134 + 56 * √15 + 6 * (√15) ^ 2) * (√r₂) ^ 2 := by ring
      _ = (134 + 56 * √15 + 6 * 15) * (4 - √15) := by rw [h15, ha2]
      _ = 896 - 56 * (√15) ^ 2 := by ring
      _ = 56 := by rw [h15]; norm_num
  have hb1 : cholCoeff 0 * cholCoeff 1 + cholCoeff 1 * cholCoeff 2 +
      cholCoeff 2 * cholCoeff 3 + cholCoeff 3 * cholCoeff 4 = -39 := by
    dsimp only [cholCoeff]
    calc √r₂ * (-(6 + √15) * √r₂) + -(6 + √15) * √r₂ * ((9 + 2 * √15) * √r₂) +
          (9 + 2 * √15) * √r₂ * (-(4 + √15) * √r₂) + -(4 + √15) * √r₂ * 0
        = (-96 - 39 * √15 - 4 * (√15) ^ 2) * (√r₂) ^ 2 := by ring
      _ = (-96 - 39 * √15 - 4 * 15) * (4 - √15) := by rw [h15, ha2]
      _ = -624 + 39 * (√15) ^ 2 := by ring
      _ = -39 := by rw [h15]; norm_num
  have hb2 : cholCoeff 0 * cholCoeff 2 + cholCoeff 1 * cholCoeff 3 +
      cholCoeff 2 * cholCoeff 4 + cholCoeff 3 * cholCoeff 5 = 12 := by
    dsimp only [cholCoeff]
    calc √r₂ * ((9 + 2 * √15) * √r₂) + -(6 + √15) * √r₂ * (-(4 + √15) * √r₂) +
          (9 + 2 * √15) * √r₂ * 0 + -(4 + √15) * √r₂ * 0
        = (33 + 12 * √15 + (√15) ^ 2) * (√r₂) ^ 2 := by ring
      _ = (33 + 12 * √15 + 15) * (4 - √15) := by rw [h15, ha2]
      _ = 192 - 12 * (√15) ^ 2 := by ring
      _ = 12 := by rw [h15]; norm_num
  have hb3 : cholCoeff 0 * cholCoeff 3 + cholCoeff 1 * cholCoeff 4 +
      cholCoeff 2 * cholCoeff 5 + cholCoeff 3 * cholCoeff 6 = -1 := by
    dsimp only [cholCoeff]
    calc √r₂ * (-(4 + √15) * √r₂) + -(6 + √15) * √r₂ * 0 +
          (9 + 2 * √15) * √r₂ * 0 + -(4 + √15) * √r₂ * 0
        = -(4 + √15) * (√r₂) ^ 2 := by ring
      _ = -(4 + √15) * (4 - √15) := by rw [ha2]
      _ = -16 + (√15) ^ 2 := by ring
      _ = -1 := by rw [h15]; norm_num
  have aux : ∀ i j : Fin n, j ≤ i →
      ((cholBandMat n)ᵀ * cholBandMat n) i j = toeplitzSevenDiagMat n i j := fun i j hij ↦ by
    have hi_lt := i.isLt; have hj_lt := j.isLt
    have hij_nat : (j : ℕ) ≤ (i : ℕ) := hij
    let r₀ : Fin (n + 3) := ⟨(i : ℕ), by omega⟩
    let r₁' : Fin (n + 3) := ⟨(i : ℕ) + 1, by omega⟩
    let r₂' : Fin (n + 3) := ⟨(i : ℕ) + 2, by omega⟩
    let r₃ : Fin (n + 3) := ⟨(i : ℕ) + 3, by omega⟩
    let S : Finset (Fin (n + 3)) := {r₀, r₁', r₂', r₃}
    rw [Matrix.mul_apply, ← Finset.sum_subset (s₁ := S) (Finset.subset_univ _)]
    · have h01 : r₀ ∉ ({r₁', r₂', r₃} : Finset (Fin (n + 3))) := by
        simp [Fin.ext_iff, r₀, r₁', r₂', r₃]
      have h12 : r₁' ∉ ({r₂', r₃} : Finset (Fin (n + 3))) := by
        simp [Fin.ext_iff, r₁', r₂', r₃]
      have h23 : r₂' ≠ r₃ := by simp [Fin.ext_iff, r₂', r₃]
      rw [Finset.sum_insert h01, Finset.sum_insert h12, Finset.sum_pair h23]
      simp only [Matrix.transpose_apply, cholBandMat, Matrix.of_apply, r₀, r₁', r₂', r₃, le_rfl,
        Nat.le_add_right, hij_nat, hij_nat.trans (Nat.le_add_right _ _), ↓reduceIte,
        Nat.sub_self, Nat.add_sub_cancel_left]
      rw [show (i : ℕ) + 1 - (j : ℕ) = ((i : ℕ) - (j : ℕ)) + 1 by omega,
        show (i : ℕ) + 2 - (j : ℕ) = ((i : ℕ) - (j : ℕ)) + 2 by omega,
        show (i : ℕ) + 3 - (j : ℕ) = ((i : ℕ) - (j : ℕ)) + 3 by omega,
        toeplitzSevenDiagMat_apply, show ((i : ℤ) - (j : ℤ)).natAbs = (i : ℕ) - (j : ℕ) by omega]
      rcases (i : ℕ) - (j : ℕ) with _ | _ | _ | _ | m
      · simpa only [zero_add, ← add_assoc] using hb0
      · simpa only [← add_assoc] using hb1
      · simpa only [← add_assoc] using hb2
      · simpa only [← add_assoc] using hb3
      · rw [cholCoeff_of_ge_four (k := m + 1 + 1 + 1 + 1) (by omega),
          cholCoeff_of_ge_four (k := m + 1 + 1 + 1 + 1 + 1) (by omega),
          cholCoeff_of_ge_four (k := m + 1 + 1 + 1 + 1 + 2) (by omega),
          cholCoeff_of_ge_four (k := m + 1 + 1 + 1 + 1 + 3) (by omega)]
        simp only [mul_zero, add_zero]
    · intro r _ hr
      simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or, Fin.ext_iff,
        r₀, r₁', r₂', r₃] at hr
      rcases hr with ⟨h0, h1, h2, h3⟩
      have hri0 : cholBandMat n r i = 0 := by
        simp only [cholBandMat, Matrix.of_apply]
        split_ifs with hle
        · exact cholCoeff_of_ge_four (by omega)
        · rfl
      simp [Matrix.transpose_apply, hri0]
  ext i j
  by_cases hij : j ≤ i
  · exact aux i j hij
  · have hji : i ≤ j := (lt_of_not_ge hij).le
    have hsymmL : ((cholBandMat n)ᵀ * cholBandMat n) i j =
        ((cholBandMat n)ᵀ * cholBandMat n) j i := by
      simp [Matrix.mul_apply, mul_comm]
    rw [hsymmL, aux j i hji, (toeplitzSevenDiagMat_isSymm n).apply i j]

private lemma cholBandMat_mulVec_eq_zero {n : ℕ} {x : Fin n → ℝ}
    (hx : cholBandMat n *ᵥ x = 0) : x = 0 := by
  have ha_ne : √r₂ ≠ 0 := (Real.sqrt_pos.mpr r₂_pos).ne'
  have hstep : ∀ m : ℕ, (hm : m < n) → x ⟨m, hm⟩ = 0 := fun m ↦ by
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm
      have hrow := congr_fun hx ⟨m, by omega⟩
      rw [Matrix.mulVec, dotProduct, Pi.zero_apply, Finset.sum_eq_single ⟨m, hm⟩] at hrow
      · simp only [cholBandMat, Matrix.of_apply, le_rfl, ↓reduceIte, Nat.sub_self,
          cholCoeff] at hrow
        exact (mul_eq_zero.mp hrow).resolve_left ha_ne
      · intro k _ hkm
        by_cases hlt : (k : ℕ) < m
        · rw [ih k hlt k.isLt, mul_zero]
        · have hgt : m < (k : ℕ) := lt_of_le_of_ne (not_lt.mp hlt) fun h ↦ hkm (Fin.ext h.symm)
          simp only [cholBandMat, Matrix.of_apply, not_le.mpr hgt, ↓reduceIte, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
  ext j; exact hstep j j.isLt

/-- **Positive definiteness of `toeplitzSevenDiagMat n`**: `A_n` is symmetric positive definite for
every `n : ℕ`. -/
theorem posDef_toeplitzSevenDiagMat (n : ℕ) : (toeplitzSevenDiagMat n).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr (toeplitzSevenDiagMat_isSymm n)) fun x hx ↦ ?_
  rw [star_trivial, ← cholBandMat_transpose_mul_self, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  obtain ⟨r, hr⟩ := Function.ne_iff.mp fun h0 : cholBandMat n *ᵥ x = 0 ↦
    hx (cholBandMat_mulVec_eq_zero h0)
  exact Finset.sum_pos' (fun _ _ ↦ mul_self_nonneg _) ⟨r, Finset.mem_univ r, mul_self_pos.mpr hr⟩

/-- `(toeplitzSevenDiagMat n)⁻¹` is symmetric positive definite for every `n : ℕ`. -/
theorem posDef_toeplitzSevenDiagMat_inv (n : ℕ) : ((toeplitzSevenDiagMat n)⁻¹).PosDef :=
  (posDef_toeplitzSevenDiagMat n).inv

private lemma bInvEntry_sub_seven_twenty_sevenths_pos {n : ℕ} (hn : 2 ≤ n) {k j : Fin n}
    (hjk : j ≤ k) :
    (7 / 27 : ℝ) * (((pentadiagBMat n)⁻¹ * cornerUMat n) k 0 * bInvEntry n ⟨0, by omega⟩ j +
        ((pentadiagBMat n)⁻¹ * cornerUMat n) k 1 * bInvEntry n ⟨n - 1, by omega⟩ j) <
      bInvEntry n k j := by
  have hk_lt : (k : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast k.isLt
  have hjkR : (j : ℝ) ≤ (k : ℝ) := by exact_mod_cast hjk
  let u : ℝ := (j : ℝ)
  let v : ℝ := (k : ℝ) - (j : ℝ)
  let w : ℝ := (n : ℝ) - 1 - (k : ℝ)
  have hu : 0 ≤ u := Nat.cast_nonneg j
  have hv : 0 ≤ v := by dsimp [v]; linarith
  have hw : 0 ≤ w := by dsimp [w]; linarith
  have hd1 : ((n : ℝ) + 1) * ((n : ℝ) + 2) ≠ 0 := by positivity
  have hd2 : ((n : ℝ) + 2) * ((n : ℝ) + 3) ≠ 0 := by positivity
  have hd3 : 6 * ((n : ℝ) + 1) * ((n : ℝ) + 2) * ((n : ℝ) + 3) ≠ 0 := by positivity
  let S : ℝ := 162 * ((n : ℝ) + 1) * ((n : ℝ) + 2) ^ 2 * ((n : ℝ) + 3)
  have hS_pos : 0 < S := by dsimp [S]; positivity
  let diff : ℝ :=
    bInvEntry n k j -
      (7 / 27 : ℝ) * (((pentadiagBMat n)⁻¹ * cornerUMat n) k 0 * bInvEntry n ⟨0, by omega⟩ j +
        ((pentadiagBMat n)⁻¹ * cornerUMat n) k 1 * bInvEntry n ⟨n - 1, by omega⟩ j)
  have hpoly : diff * S =
      (u + 1) * (w + 2) *
        (636 + 1194 * w + 636 * w ^ 2 + 78 * w ^ 3 + 1026 * v + 2034 * v * w +
          960 * v * w ^ 2 + 120 * v * w ^ 3 + 426 * v ^ 2 + 918 * v ^ 2 * w +
          240 * v ^ 2 * w ^ 2 + 36 * v ^ 3 + 120 * v ^ 3 * w + 876 * u + 1803 * u * w +
          1074 * u * w ^ 2 + 147 * u * w ^ 3 + 1269 * u * v + 2520 * u * v * w +
          996 * u * v * w ^ 2 + 81 * u * v * w ^ 3 + 432 * u * v ^ 2 + 888 * u * v ^ 2 * w +
          162 * u * v ^ 2 * w ^ 2 + 39 * u * v ^ 3 + 81 * u * v ^ 3 * w + 357 * u ^ 2 +
          789 * u ^ 2 * w + 486 * u ^ 2 * w ^ 2 + 54 * u ^ 2 * w ^ 3 + 435 * u ^ 2 * v +
          861 * u ^ 2 * v * w + 216 * u ^ 2 * v * w ^ 2 + 78 * u ^ 2 * v ^ 2 +
          162 * u ^ 2 * v ^ 2 * w + 39 * u ^ 3 + 93 * u ^ 3 * w + 54 * u ^ 3 * w ^ 2 +
          39 * u ^ 3 * v + 81 * u ^ 3 * v * w) := by
    have hn_eq : (n : ℝ) = u + v + w + 1 := by dsimp [u, v, w]; ring
    have hk_eq : (k : ℝ) = u + v := by dsimp [u, v]; ring
    dsimp only [diff, S]
    rw [bInvEntry_of_le hjk, pentadiagBMat_inv_mul_cornerUMat_zero hn k,
      pentadiagBMat_inv_mul_cornerUMat_one hn k, bInvEntry_first_apply (by omega) j,
      bInvEntry_last_apply (by omega) j]
    field_simp [hd1, hd2, hd3]
    rw [hn_eq, hk_eq, show (j : ℝ) = u from rfl]; ring
  have hprod_pos : 0 < diff * S := by rw [hpoly]; positivity
  have hdiff_pos : 0 < diff := by nlinarith
  dsimp only [diff] at hdiff_pos
  linarith

/-- **Strict entrywise positivity of `(toeplitzSevenDiagMat n)⁻¹`**: every entry of `A_n⁻¹` is
strictly positive for all `n : ℕ`. -/
theorem toeplitzSevenDiagMat_inv_pos (n : ℕ) (i j : Fin n) :
    0 < (toeplitzSevenDiagMat n)⁻¹ i j := by
  rcases eq_or_ne n 0 with rfl | hn0
  · exact i.elim0
  · rcases eq_or_ne n 1 with rfl | hn1
    · fin_cases i; fin_cases j
      have hinv : (toeplitzSevenDiagMat 1)⁻¹ = Matrix.of (fun _ _ ↦ (1 / 56 : ℝ)) :=
        Matrix.inv_eq_right_inv (by
          ext a b; fin_cases a; fin_cases b
          simp [Matrix.mul_apply, toeplitzSevenDiagMat_apply])
      rw [hinv, Matrix.of_apply]; norm_num
    · have hn : 2 ≤ n := by omega
      let K : Matrix (Fin n) (Fin n) ℝ :=
        (pentadiagBMat n)⁻¹ -
          ((pentadiagBMat n)⁻¹ * cornerUMat n) * (capMMat n)⁻¹ * (cornerVMat n)ᵀ * (prodDMat n)⁻¹
      have hfact : (toeplitzSevenDiagMat n)⁻¹ = (tridiagCMat n)⁻¹ * K := by
        rw [toeplitzSevenDiagMat_inv_eq_woodbury]
        dsimp only [K]
        rw [Matrix.mul_sub, prodDMat_inv_eq n]
        simp only [Matrix.mul_assoc]
      have hCdet : IsUnit (tridiagCMat n).det :=
        (tridiagCMat n).isUnit_iff_isUnit_det.mp (isUnit_tridiagCMat n)
      have hK_eq : K = tridiagCMat n * (toeplitzSevenDiagMat n)⁻¹ := by
        rw [hfact, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hCdet, Matrix.one_mul]
      have hK_centro : K.IsCentrosymmetric := by
        rw [hK_eq]
        exact (tridiagCMat_isCentrosymmetric n).mul (toeplitzSevenDiagMat_inv_isCentrosymmetric n)
      have hK_le : ∀ k c : Fin n, c ≤ k → 0 < K k c := fun k c hck ↦ by
        dsimp only [K]
        rw [Matrix.sub_apply]
        have hdet_pos : 0 < (capMMat n).det := det_capMMat_pos n
        have hexp : (((pentadiagBMat n)⁻¹ * cornerUMat n) * (capMMat n)⁻¹ * (cornerVMat n)ᵀ *
            (prodDMat n)⁻¹) k c =
            (((pentadiagBMat n)⁻¹ * cornerUMat n) * (capMMat n)⁻¹ *
              ((cornerVMat n)ᵀ * (prodDMat n)⁻¹)) k c := by simp only [Matrix.mul_assoc]
        rw [hexp, mul_fin_two_mul_apply, cornerVMat_transpose_mul_zero (by omega),
          cornerVMat_transpose_mul_one (by omega),
          inv_fin_two_zero_zero (capMMat_one_one n) (capMMat_one_zero n) hdet_pos.ne',
          inv_fin_two_zero_one (capMMat_one_one n) (capMMat_one_zero n) hdet_pos.ne',
          inv_fin_two_one_zero (capMMat_one_one n) (capMMat_one_zero n) hdet_pos.ne',
          inv_fin_two_one_one (capMMat_one_one n) (capMMat_one_zero n) hdet_pos.ne']
        let u₀ : ℝ := ((pentadiagBMat n)⁻¹ * cornerUMat n) k 0
        let u₁ : ℝ := ((pentadiagBMat n)⁻¹ * cornerUMat n) k 1
        let v₀ : ℝ := (prodDMat n)⁻¹ ⟨0, by omega⟩ c
        let v₁ : ℝ := (prodDMat n)⁻¹ ⟨n - 1, by omega⟩ c
        have hu₀ : 0 < u₀ := pentadiagBMat_inv_mul_cornerUMat_pos hn k 0
        have hu₁ : 0 < u₁ := pentadiagBMat_inv_mul_cornerUMat_pos hn k 1
        have hv₀ : 0 < v₀ := prodDMat_inv_pos n _ c
        have hv₁ : 0 < v₁ := prodDMat_inv_pos n _ c
        have hm1_pos : 0 < capMMat n 0 1 := capMMat_zero_one_pos (by omega)
        have hsub1 : 1 < capMMat n 0 0 - capMMat n 0 1 := one_lt_capMMat_sub hn
        have hm0_lt_det : capMMat n 0 0 < (capMMat n).det := by
          rw [capMMat_det]; nlinarith
        have hdiv_lt : capMMat n 0 0 / (capMMat n).det < 1 :=
          (div_lt_one hdet_pos).mpr hm0_lt_det
        have hdiv_pos : 0 < capMMat n 0 1 / (capMMat n).det := div_pos hm1_pos hdet_pos
        have hpert_lt :
            (u₀ * (capMMat n 0 0 / (capMMat n).det) + u₁ * (-capMMat n 0 1 / (capMMat n).det)) *
                v₀ +
              (u₀ * (-capMMat n 0 1 / (capMMat n).det) + u₁ * (capMMat n 0 0 / (capMMat n).det)) *
                v₁ < u₀ * v₀ + u₁ * v₁ := by
          have hrew :
              (u₀ * (capMMat n 0 0 / (capMMat n).det) + u₁ * (-capMMat n 0 1 / (capMMat n).det)) *
                  v₀ +
                (u₀ * (-capMMat n 0 1 / (capMMat n).det) +
                  u₁ * (capMMat n 0 0 / (capMMat n).det)) * v₁ =
              (capMMat n 0 0 / (capMMat n).det) * (u₀ * v₀ + u₁ * v₁) -
                (capMMat n 0 1 / (capMMat n).det) * (u₀ * v₁ + u₁ * v₀) := by ring
          rw [hrew]
          have hpos1 : 0 < u₀ * v₀ + u₁ * v₁ := by positivity
          have hpos2 : 0 < (capMMat n 0 1 / (capMMat n).det) * (u₀ * v₁ + u₁ * v₀) := by positivity
          nlinarith
        have hv₀_lt : v₀ < (7 / 27 : ℝ) * bInvEntry n ⟨0, by omega⟩ c :=
          prodDMat_inv_first_lt (by omega) c
        have hv₁_lt : v₁ < (7 / 27 : ℝ) * bInvEntry n ⟨n - 1, by omega⟩ c :=
          prodDMat_inv_last_lt (by omega) c
        have huv_lt : u₀ * v₀ + u₁ * v₁ <
            (7 / 27 : ℝ) * (u₀ * bInvEntry n ⟨0, by omega⟩ c +
              u₁ * bInvEntry n ⟨n - 1, by omega⟩ c) := by nlinarith
        have hmain := bInvEntry_sub_seven_twenty_sevenths_pos hn hck
        rw [pentadiagBMat_inv_apply]
        change 0 < bInvEntry n k c -
          ((u₀ * (capMMat n 0 0 / (capMMat n).det) + u₁ * (-capMMat n 0 1 / (capMMat n).det)) * v₀ +
            (u₀ * (-capMMat n 0 1 / (capMMat n).det) + u₁ * (capMMat n 0 0 / (capMMat n).det)) * v₁)
        linarith
      have hK_pos : ∀ k c : Fin n, 0 < K k c := fun k c ↦ by
        by_cases hck : c ≤ k
        · exact hK_le k c hck
        · rw [hK_centro.apply k c]
          exact hK_le k.rev c.rev (Fin.rev_le_rev.mpr (lt_of_not_ge hck).le)
      rw [hfact, Matrix.mul_apply]
      exact Finset.sum_pos (fun k _ ↦ mul_pos (tridiagCMat_inv_pos n i k) (hK_pos k j))
        ⟨i, Finset.mem_univ i⟩

end ToeplitzInverseAndPosDef

/-! ### 4. Row-sum decomposition and induced `ℓ_p` norm bounds (`p ∈ {1, 2, ⊤}`) -/

section NormBounds

/-- Auxiliary boundary-column sum `θ₁(i) = d⁻¹_{i, n - 1} + d⁻¹_{i, 0}` for `2 ≤ n`. -/
noncomputable def thetaOne {n : ℕ} (hn : 2 ≤ n) (i : Fin n) : ℝ :=
  (prodDMat n)⁻¹ i ⟨n - 1, by omega⟩ + (prodDMat n)⁻¹ i ⟨0, by omega⟩

/-- Definitional expansion of `SevenDiagToeplitz.thetaOne`. -/
theorem thetaOne_def {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    thetaOne hn i = (prodDMat n)⁻¹ i ⟨n - 1, by omega⟩ + (prodDMat n)⁻¹ i ⟨0, by omega⟩ := rfl

/-- Auxiliary near-boundary column sum `θ₂(i) = d⁻¹_{i, n - 2} + d⁻¹_{i, 1}` for `2 ≤ n`. -/
noncomputable def thetaTwo {n : ℕ} (hn : 2 ≤ n) (i : Fin n) : ℝ :=
  (prodDMat n)⁻¹ i ⟨n - 2, by omega⟩ + (prodDMat n)⁻¹ i ⟨1, by omega⟩

/-- Definitional expansion of `SevenDiagToeplitz.thetaTwo`. -/
theorem thetaTwo_def {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    thetaTwo hn i = (prodDMat n)⁻¹ i ⟨n - 2, by omega⟩ + (prodDMat n)⁻¹ i ⟨1, by omega⟩ := rfl

/-- Auxiliary row perturbation factor `g(i) = 4 * θ₁(i) - θ₂(i)` for `2 ≤ n`. -/
noncomputable def gSeq {n : ℕ} (hn : 2 ≤ n) (i : Fin n) : ℝ :=
  4 * thetaOne hn i - thetaTwo hn i

/-- Definitional expansion of `SevenDiagToeplitz.gSeq`. -/
theorem gSeq_def {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    gSeq hn i = 4 * thetaOne hn i - thetaTwo hn i := rfl

/-- Maximum row sum `π₁ = max_i ∑_j d⁻¹_{i, j}` of `(prodDMat n)⁻¹` for `2 ≤ n`. -/
noncomputable def piOne {n : ℕ} (hn : 2 ≤ n) : ℝ :=
  Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ fun i : Fin n ↦
    ∑ j : Fin n, (prodDMat n)⁻¹ i j

/-- Definitional expansion of `SevenDiagToeplitz.piOne`. -/
theorem piOne_def {n : ℕ} (hn : 2 ≤ n) :
    piOne hn = Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ fun i : Fin n ↦
      ∑ j : Fin n, (prodDMat n)⁻¹ i j := rfl

/-- Last-row sum `π₂ = ∑_j d⁻¹_{n - 1, j}` of `(prodDMat n)⁻¹` for `2 ≤ n`. -/
noncomputable def piTwo {n : ℕ} (hn : 2 ≤ n) : ℝ :=
  ∑ j : Fin n, (prodDMat n)⁻¹ ⟨n - 1, by omega⟩ j

/-- Definitional expansion of `SevenDiagToeplitz.piTwo`. -/
theorem piTwo_def {n : ℕ} (hn : 2 ≤ n) :
    piTwo hn = ∑ j : Fin n, (prodDMat n)⁻¹ ⟨n - 1, by omega⟩ j := rfl

/-- Maximum `π₃ = max_i g(i)` of the row perturbation factor `gSeq` for `2 ≤ n`. -/
noncomputable def piThree {n : ℕ} (hn : 2 ≤ n) : ℝ :=
  Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ fun i : Fin n ↦ gSeq hn i

/-- Definitional expansion of `SevenDiagToeplitz.piThree`. -/
theorem piThree_def {n : ℕ} (hn : 2 ≤ n) :
    piThree hn = Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ fun i : Fin n ↦ gSeq hn i :=
  rfl

private lemma gSeq_eq_mul_cornerUMat_sum {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    gSeq hn i =
      ((prodDMat n)⁻¹ * cornerUMat n) i 0 + ((prodDMat n)⁻¹ * cornerUMat n) i 1 := by
  rw [gSeq_def, thetaOne_def, thetaTwo_def, mul_cornerUMat_zero_eq hn, mul_cornerUMat_one_eq hn]
  ring

/-- Strict positivity `0 < gSeq hn i` for `2 ≤ n` and every `i : Fin n`. -/
theorem gSeq_pos {n : ℕ} (hn : 2 ≤ n) (i : Fin n) : 0 < gSeq hn i := by
  rw [gSeq_eq_mul_cornerUMat_sum]
  exact add_pos (prodDMat_inv_mul_cornerUMat_pos hn i 0) (prodDMat_inv_mul_cornerUMat_pos hn i 1)

/-- Closed-form expression for `thetaOne hn i` in terms of `gamma (i + 1)`, `gamma (n - i)`, and
`gamma (n + 1)` (`2 ≤ n`). -/
theorem thetaOne_eq {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    thetaOne hn i =
      gamma 1 * (gamma ((i : ℤ) + 1) + gamma ((n : ℤ) - (i : ℤ))) /
          (36 * gamma ((n : ℤ) + 1)) -
        ((n : ℝ) * (gamma ((i : ℤ) + 1) + gamma ((n : ℤ) - (i : ℤ))) /
            gamma ((n : ℤ) + 1) +
          2 * (1 - 3 * ((i : ℝ) + 1) * ((n : ℝ) - (i : ℝ)))) /
          (36 * ((n : ℝ) + 2)) := by
  have hn_ne : gamma ((n : ℤ) + 1) ≠ 0 := (gamma_pos_of_pos (by omega)).ne'
  have hden : 36 * ((n : ℝ) + 1) * ((n : ℝ) + 2) * ((n : ℝ) + 3) ≠ 0 := by positivity
  rw [thetaOne_def, (prodDMat_inv_isCentrosymmetric n).apply i ⟨n - 1, by omega⟩,
    show (⟨n - 1, by omega⟩ : Fin n).rev = ⟨0, by omega⟩ by ext; simp [Fin.val_rev]; omega,
    prodDMat_inv_apply_dInvEntry, prodDMat_inv_apply_dInvEntry,
    dInvEntry_of_le (Nat.zero_le _), dInvEntry_of_le (Nat.zero_le _),
    dInvLowerFormula_eq_simplified, dInvLowerFormula_eq_simplified,
    show (i.rev : ℤ) + 1 = (n : ℤ) - (i : ℤ) by rw [cast_fin_rev_int]; ring,
    show (n : ℤ) - (i.rev : ℤ) = (i : ℤ) + 1 by rw [cast_fin_rev_int]; ring,
    cast_fin_rev_real i]
  simp only [Nat.cast_zero, zero_add, gamma_one, dInvEta_def, dInvZeta1_def, dInvZeta2_def,
    dInvZeta3_def]
  field_simp [hn_ne, hden]; ring

/-- Closed-form expression for `gSeq hn i` in terms of `gamma (i + 1)`, `gamma (n - i)`, and
`gamma (n + 1)` (`2 ≤ n`). -/
theorem gSeq_eq {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    gSeq hn i =
      (6 * (n : ℝ) + 10) *
          (gamma ((n : ℤ) + 1) - gamma ((i : ℤ) + 1) - gamma ((n : ℤ) - (i : ℤ))) /
          (36 * ((n : ℝ) + 2) * gamma ((n : ℤ) + 1)) +
        ((i : ℝ) + 1) * ((n : ℝ) - (i : ℝ)) / (6 * ((n : ℝ) + 2)) := by
  have hn_ne : gamma ((n : ℤ) + 1) ≠ 0 := (gamma_pos_of_pos (by omega)).ne'
  let W : ℤ → ℝ := fun t ↦
    (6 * (n : ℝ) + 10) * (gamma ((n : ℤ) + 1) - gamma t - gamma ((n : ℤ) + 1 - t)) /
        (36 * ((n : ℝ) + 2) * gamma ((n : ℤ) + 1)) +
      (t : ℝ) * ((n : ℝ) + 1 - (t : ℝ)) / (6 * ((n : ℝ) + 2))
  let w : Fin n → ℝ := fun k ↦ W ((k : ℤ) + 1)
  let rB : Fin n → ℝ := fun k ↦
    ((pentadiagBMat n)⁻¹ * cornerUMat n) k 0 + ((pentadiagBMat n)⁻¹ * cornerUMat n) k 1
  have hCw : tridiagCMat n *ᵥ w = rB := by
    ext k
    have hd1 : ((n : ℝ) + 2) ≠ 0 := by positivity
    have hd2 : ((n : ℝ) + 1) * ((n : ℝ) + 2) ≠ 0 := by positivity
    rw [tridiagCMat_mulVec_stencil (by simp [W]) (by simp [W]) (fun _ ↦ rfl) k]
    dsimp only [W, rB]
    rw [pentadiagBMat_inv_mul_cornerUMat_zero hn k, pentadiagBMat_inv_mul_cornerUMat_one hn k]
    have hg1 : gamma ((k : ℤ) + 2) = 8 * gamma ((k : ℤ) + 1) - gamma (k : ℤ) := by
      have h := gamma_succ_add_pred ((k : ℤ) + 1)
      rw [show (k : ℤ) + 1 + 1 = (k : ℤ) + 2 by ring, add_sub_cancel_right] at h; linarith
    have hg2 : gamma ((n : ℤ) - (k : ℤ) - 1) =
        8 * gamma ((n : ℤ) - (k : ℤ)) - gamma ((n : ℤ) + 1 - (k : ℤ)) := by
      have h := gamma_succ_add_pred ((n : ℤ) - (k : ℤ))
      rw [show (n : ℤ) - (k : ℤ) + 1 = (n : ℤ) + 1 - (k : ℤ) by ring] at h; linarith
    rw [show (n : ℤ) + 1 - ((k : ℤ) + 1) = (n : ℤ) - (k : ℤ) by ring,
      show (n : ℤ) + 1 - ((k : ℤ) + 2) = (n : ℤ) - (k : ℤ) - 1 by ring, hg1, hg2]
    push_cast
    field_simp [hn_ne, hd1, hd2]; ring
  have hCdet : IsUnit (tridiagCMat n).det :=
    (tridiagCMat n).isUnit_iff_isUnit_det.mp (isUnit_tridiagCMat n)
  have hinv_rB : (tridiagCMat n)⁻¹ *ᵥ rB = w := by
    rw [← hCw, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hCdet, Matrix.one_mulVec]
  have hg_eq : gSeq hn i = ((tridiagCMat n)⁻¹ *ᵥ rB) i := by
    rw [gSeq_eq_mul_cornerUMat_sum hn i, prodDMat_inv_eq, Matrix.mul_assoc, Matrix.mul_apply,
      Matrix.mul_apply, ← Finset.sum_add_distrib]
    simp [Matrix.mulVec, dotProduct, rB, mul_add]
  rw [hg_eq, congr_fun hinv_rB i]
  dsimp only [w, W]
  rw [show (n : ℤ) + 1 - ((i : ℤ) + 1) = (n : ℤ) - (i : ℤ) by ring]
  push_cast; ring

/-- Closed-form expression for `thetaTwo hn i` in terms of `gamma (i + 1)`, `gamma (n - i)`, and
`gamma (n + 1)` (`2 ≤ n`). -/
theorem thetaTwo_eq {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    thetaTwo hn i =
      gamma 2 * (gamma ((i : ℤ) + 1) + gamma ((n : ℤ) - (i : ℤ))) /
          (36 * gamma ((n : ℤ) + 1)) -
        (2 * ((n : ℝ) - 1) * (gamma ((i : ℤ) + 1) + gamma ((n : ℤ) - (i : ℤ))) /
            gamma ((n : ℤ) + 1) +
          6 * ((n : ℝ) + 3 - 3 * ((i : ℝ) + 1) * ((n : ℝ) - (i : ℝ)))) /
          (36 * ((n : ℝ) + 2)) := by
  have hn_ne : gamma ((n : ℤ) + 1) ≠ 0 := (gamma_pos_of_pos (by omega)).ne'
  have hd : 36 * ((n : ℝ) + 2) ≠ 0 := by positivity
  have hrel : thetaTwo hn i = 4 * thetaOne hn i - gSeq hn i := by rw [gSeq_def]; ring
  rw [hrel, thetaOne_eq hn i, gSeq_eq hn i, gamma_one, gamma_two]
  field_simp [hn_ne, hd]; ring

/-- Pointwise upper bound `gSeq hn i ≤ ((n : ℝ) + 4) / 24` for `2 ≤ n` and every `i : Fin n`. -/
theorem gSeq_le {n : ℕ} (hn : 2 ≤ n) (i : Fin n) : gSeq hn i ≤ ((n : ℝ) + 4) / 24 := by
  have hi_lt := i.isLt
  have hg1_pos : 0 < gamma ((n : ℤ) + 1) := gamma_pos_of_pos (by omega)
  have hgi_pos : 0 < gamma ((i : ℤ) + 1) := gamma_pos_of_pos (by omega)
  have hgni_pos : 0 < gamma ((n : ℤ) - (i : ℤ)) := gamma_pos_of_pos (by omega)
  rw [gSeq_eq hn i]
  have ht1 : (6 * (n : ℝ) + 10) *
      (gamma ((n : ℤ) + 1) - gamma ((i : ℤ) + 1) - gamma ((n : ℤ) - (i : ℤ))) /
      (36 * ((n : ℝ) + 2) * gamma ((n : ℤ) + 1)) ≤
      (6 * (n : ℝ) + 10) / (36 * ((n : ℝ) + 2)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [show 0 < 36 * ((n : ℝ) + 2) * (6 * (n : ℝ) + 10) by positivity]
  have ht2 : ((i : ℝ) + 1) * ((n : ℝ) - (i : ℝ)) / (6 * ((n : ℝ) + 2)) ≤
      ((n : ℝ) + 1) ^ 2 / (24 * ((n : ℝ) + 2)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hquad : 4 * (((i : ℝ) + 1) * ((n : ℝ) - (i : ℝ))) ≤ ((n : ℝ) + 1) ^ 2 := by
      nlinarith [sq_nonneg (((n : ℝ) + 1) - 2 * ((i : ℝ) + 1))]
    nlinarith [show 0 < (n : ℝ) + 2 by positivity]
  have hmid : (6 * (n : ℝ) + 10) / (36 * ((n : ℝ) + 2)) +
      ((n : ℝ) + 1) ^ 2 / (24 * ((n : ℝ) + 2)) ≤ ((n : ℝ) + 4) / 24 := by
    rw [div_add_div _ _ (by positivity) (by positivity),
      div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [show 0 ≤ (n : ℝ) from Nat.cast_nonneg n]
  linarith

/-- Uniform upper bound `piThree hn ≤ ((n : ℝ) + 4) / 24` for `2 ≤ n`. -/
theorem piThree_le {n : ℕ} (hn : 2 ≤ n) : piThree hn ≤ ((n : ℝ) + 4) / 24 := by
  rw [piThree_def]
  exact Finset.sup'_le _ _ fun i _ ↦ gSeq_le hn i

/-- Exact row-sum decomposition of `(toeplitzSevenDiagMat n)⁻¹` (`2 ≤ n`):
`∑_j |a⁻¹_{i, j}| = (∑_j d⁻¹_{i, j}) - π₂ / (m₁₁ + m₁₂) * g(i)`. -/
theorem sum_abs_toeplitzSevenDiagMat_inv_row {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    (∑ j : Fin n, |(toeplitzSevenDiagMat n)⁻¹ i j|) =
      (∑ j : Fin n, (prodDMat n)⁻¹ i j) -
        piTwo hn / (capMMat n 0 0 + capMMat n 0 1) * gSeq hn i := by
  have habs : (∑ j : Fin n, |(toeplitzSevenDiagMat n)⁻¹ i j|) =
      ∑ j : Fin n, (toeplitzSevenDiagMat n)⁻¹ i j :=
    Finset.sum_congr rfl fun j _ ↦ abs_of_pos (toeplitzSevenDiagMat_inv_pos n i j)
  rw [habs]
  simp_rw [toeplitzSevenDiagMat_inv_apply hn i, Finset.sum_add_distrib, ← Finset.sum_div,
    Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hfirst_sum : (∑ j : Fin n, (prodDMat n)⁻¹ ⟨0, by omega⟩ j) = piTwo hn := by
    have hrev : (⟨n - 1, by omega⟩ : Fin n).rev = ⟨0, by omega⟩ := by
      ext; simp [Fin.val_rev]; omega
    rw [piTwo_def, ← isCentrosymmetric_sum_row_rev (prodDMat_inv_isCentrosymmetric n)
      ⟨n - 1, by omega⟩, hrev]
  rw [hfirst_sum, ← piTwo_def hn]
  have hsub_ne : capMMat n 0 0 - capMMat n 0 1 ≠ 0 := by linarith [one_lt_capMMat_sub hn]
  have hadd_ne : capMMat n 0 0 + capMMat n 0 1 ≠ 0 := by
    linarith [one_lt_capMMat_add (n := n) (by omega)]
  have hdet_ne : (capMMat n 0 0) ^ 2 - (capMMat n 0 1) ^ 2 ≠ 0 := by
    have : (capMMat n 0 0) ^ 2 - (capMMat n 0 1) ^ 2 =
        (capMMat n 0 0 - capMMat n 0 1) * (capMMat n 0 0 + capMMat n 0 1) := by ring
    rw [this]; exact mul_ne_zero hsub_ne hadd_ne
  rw [gSeq_def, thetaOne_def, thetaTwo_def]
  field_simp [hdet_ne, hadd_ne]; ring

/-- Exact closed-form `i`-th row sum of `(prodDMat n)⁻¹` for every `n : ℕ` and `i : Fin n`. -/
theorem sum_prodDMat_inv_row (n : ℕ) (i : Fin n) :
    (∑ j : Fin n, (prodDMat n)⁻¹ i j) =
      ((((i : ℝ) + 1) * ((n : ℝ) - (i : ℝ))) ^ 2 +
          (n : ℝ) * (((i : ℝ) + 1) * ((n : ℝ) - (i : ℝ)))) / 144 +
        ((n : ℝ) ^ 2 + (n : ℝ) + 2) *
          (gamma ((n : ℤ) + 1) - gamma ((i : ℤ) + 1) - gamma ((n : ℤ) - (i : ℤ))) /
          (432 * gamma ((n : ℤ) + 1)) := by
  have hn_ne : gamma ((n : ℤ) + 1) ≠ 0 := (gamma_pos_of_pos (by omega)).ne'
  let W : ℤ → ℝ := fun t ↦
    (((t : ℝ) * ((n : ℝ) + 1 - (t : ℝ))) ^ 2 +
        (n : ℝ) * ((t : ℝ) * ((n : ℝ) + 1 - (t : ℝ)))) / 144 +
      ((n : ℝ) ^ 2 + (n : ℝ) + 2) *
        (gamma ((n : ℤ) + 1) - gamma t - gamma ((n : ℤ) + 1 - t)) /
        (432 * gamma ((n : ℤ) + 1))
  let w : Fin n → ℝ := fun k ↦ W ((k : ℤ) + 1)
  let rB : Fin n → ℝ := fun k ↦ ∑ j : Fin n, (pentadiagBMat n)⁻¹ k j
  have hCw : tridiagCMat n *ᵥ w = rB := by
    ext k
    rw [tridiagCMat_mulVec_stencil (by simp [W]) (by simp [W]) (fun _ ↦ rfl) k]
    dsimp only [W, rB]
    rw [sum_pentadiagBMat_inv_row n k]
    have hg1 : gamma ((k : ℤ) + 2) = 8 * gamma ((k : ℤ) + 1) - gamma (k : ℤ) := by
      have h := gamma_succ_add_pred ((k : ℤ) + 1)
      rw [show (k : ℤ) + 1 + 1 = (k : ℤ) + 2 by ring, add_sub_cancel_right] at h; linarith
    have hg2 : gamma ((n : ℤ) - (k : ℤ) - 1) =
        8 * gamma ((n : ℤ) - (k : ℤ)) - gamma ((n : ℤ) + 1 - (k : ℤ)) := by
      have h := gamma_succ_add_pred ((n : ℤ) - (k : ℤ))
      rw [show (n : ℤ) - (k : ℤ) + 1 = (n : ℤ) + 1 - (k : ℤ) by ring] at h; linarith
    rw [show (n : ℤ) + 1 - ((k : ℤ) + 1) = (n : ℤ) - (k : ℤ) by ring,
      show (n : ℤ) + 1 - ((k : ℤ) + 2) = (n : ℤ) - (k : ℤ) - 1 by ring, hg1, hg2]
    push_cast
    field_simp [hn_ne]; ring
  have hCdet : IsUnit (tridiagCMat n).det :=
    (tridiagCMat n).isUnit_iff_isUnit_det.mp (isUnit_tridiagCMat n)
  have hinv_rB : (tridiagCMat n)⁻¹ *ᵥ rB = w := by
    rw [← hCw, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hCdet, Matrix.one_mulVec]
  have hrow : (∑ j : Fin n, (prodDMat n)⁻¹ i j) = ((tridiagCMat n)⁻¹ *ᵥ rB) i := by
    rw [prodDMat_inv_eq]
    simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, rB, Finset.mul_sum]
    exact Finset.sum_comm
  rw [hrow, congr_fun hinv_rB i]
  dsimp only [w, W]
  rw [show (n : ℤ) + 1 - ((i : ℤ) + 1) = (n : ℤ) - (i : ℤ) by ring]
  push_cast; ring

/-- Strict positivity `0 < piTwo hn` for `2 ≤ n`. -/
theorem piTwo_pos {n : ℕ} (hn : 2 ≤ n) : 0 < piTwo hn := by
  rw [piTwo_def]
  exact Finset.sum_pos (fun j _ ↦ prodDMat_inv_pos n _ j) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩

/-- Exact closed form of `piTwo hn` (`2 ≤ n`). -/
theorem piTwo_eq {n : ℕ} (hn : 2 ≤ n) :
    piTwo hn =
      1 / 216 + (n : ℝ) * (7 * (n : ℝ) + 1) / 432 -
        ((n : ℝ) ^ 2 + (n : ℝ) + 2) * (gamma n + 1) / (432 * gamma ((n : ℤ) + 1)) := by
  have hn_ne : gamma ((n : ℤ) + 1) ≠ 0 := (gamma_pos_of_pos (by omega)).ne'
  rw [piTwo_def, sum_prodDMat_inv_row n ⟨n - 1, by omega⟩,
    show ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) by rw [Nat.cast_sub (by omega)]; push_cast; ring,
    show (n : ℝ) - ((n - 1 : ℕ) : ℝ) = 1 by rw [Nat.cast_sub (by omega)]; push_cast; ring,
    show ((n - 1 : ℕ) : ℤ) + 1 = (n : ℤ) by omega,
    show (n : ℤ) - ((n - 1 : ℕ) : ℤ) = 1 by omega, gamma_one]
  field_simp [hn_ne]; ring

/-- Quadratic upper bound `piTwo hn ≤ (55 * (n : ℝ) ^ 2 + 7 * (n : ℝ) + 14) / 3456` (`2 ≤ n`). -/
theorem piTwo_le {n : ℕ} (hn : 2 ≤ n) :
    piTwo hn ≤ (55 * (n : ℝ) ^ 2 + 7 * (n : ℝ) + 14) / 3456 := by
  have hg1_pos : 0 < gamma ((n : ℤ) + 1) := gamma_pos_of_pos (by omega)
  have hg_pos : 0 < gamma n := gamma_pos_of_pos (by omega)
  have h8 : gamma ((n : ℤ) + 1) ≤ 8 * gamma n :=
    (div_le_iff₀ hg_pos).mp (four_le_gamma_succ_div_and_le_eight (k := n) (by omega)).2
  have hlow : ((n : ℝ) ^ 2 + (n : ℝ) + 2) / (432 * 8) ≤
      ((n : ℝ) ^ 2 + (n : ℝ) + 2) * (gamma n + 1) / (432 * gamma ((n : ℤ) + 1)) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    have hcoeff : 0 ≤ (n : ℝ) ^ 2 + (n : ℝ) + 2 := by positivity
    nlinarith
  rw [piTwo_eq hn]; linarith

/-- Simplified quadratic upper bound `piTwo hn ≤ 7 * ((n : ℝ) + 1) ^ 2 / 432` (`2 ≤ n`). -/
theorem piTwo_le_seven_mul_sq {n : ℕ} (hn : 2 ≤ n) :
    piTwo hn ≤ 7 * ((n : ℝ) + 1) ^ 2 / 432 := by
  refine (piTwo_le hn).trans ?_
  have : 0 ≤ (n : ℝ) ^ 2 + 105 * (n : ℝ) + 42 := by positivity
  linarith

/-- Concrete `n = 7` witness showing that `π₂` exceeds `((n : ℝ) + 1) ^ 2 / 432` (since
`56 / 3456 = 7 / 432 > 1 / 432`). -/
theorem not_piTwo_seven_le_sq_div_432 :
    ¬ piTwo (n := 7) (by omega) ≤ ((7 : ℝ) + 1) ^ 2 / 432 := by
  have hg7_pos : 0 < gamma (7 : ℕ) := gamma_pos_of_pos (by omega)
  have hg8_pos : 0 < gamma ((7 : ℤ) + 1) := gamma_pos_of_pos (by omega)
  have h7 : 7 * gamma (7 : ℕ) ≤ gamma ((7 : ℤ) + 1) :=
    (le_div_iff₀ hg7_pos).mp (seven_le_gamma_succ_div (k := 7) (by omega))
  have hlin : (7 : ℝ) < gamma ((7 : ℤ) + 1) := nat_lt_gamma_succ 7
  have hup : ((7 : ℝ) ^ 2 + (7 : ℝ) + 2) * (gamma (7 : ℕ) + 1) / (432 * gamma ((7 : ℤ) + 1)) ≤
      116 / (7 * 432) := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hpi := piTwo_eq (n := 7) (by omega)
  norm_num at hpi hup ⊢
  linarith

/-- Identification `piOne hn = Matrix.lpOpNorm ⊤ (prodDMat n)⁻¹` for `2 ≤ n`. -/
theorem piOne_eq_lpOpNorm_top {n : ℕ} (hn : 2 ≤ n) :
    piOne hn = Matrix.lpOpNorm ⊤ (prodDMat n)⁻¹ := by
  let _ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  rw [piOne_def, Matrix.lpOpNorm_top_eq_linftyOpNorm, Matrix.linftyOpNorm_eq_sup'_rowSum]
  apply le_antisymm
  · exact Finset.sup'_le _ _ fun i _ ↦ by
      have h := Finset.le_sup' (fun k : Fin n ↦ ∑ j : Fin n, |(prodDMat n)⁻¹ k j|)
        (Finset.mem_univ i)
      rwa [Finset.sum_congr rfl fun j _ ↦ abs_of_pos (prodDMat_inv_pos n i j)] at h
  · exact Finset.sup'_le _ _ fun i _ ↦ by
      rw [Finset.sum_congr rfl fun j _ ↦ abs_of_pos (prodDMat_inv_pos n i j)]
      exact Finset.le_sup' (fun k : Fin n ↦ ∑ j : Fin n, (prodDMat n)⁻¹ k j) (Finset.mem_univ i)

/-- Quartic upper bound `piOne hn ≤ ((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 3) ^ 2 / 2304` (`2 ≤ n`). -/
theorem piOne_le {n : ℕ} (hn : 2 ≤ n) :
    piOne hn ≤ ((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 3) ^ 2 / 2304 := by
  rw [piOne_eq_lpOpNorm_top hn]
  exact prodDMat_inv_lpOpNorm_top_le n

/-- **Sharp induced `p`-norm bound for `(toeplitzSevenDiagMat n)⁻¹`**: for every `n : ℕ` and every
`p ∈ ({1, 2, ⊤} : Set ℝ≥0∞)`,
`Matrix.lpOpNorm p (toeplitzSevenDiagMat n)⁻¹ ≤ ((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 3) ^ 2 / 2304`. -/
theorem toeplitzSevenDiagMat_inv_lpOpNorm_le_sharp (n : ℕ) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ∈ ({1, 2, ⊤} : Set ℝ≥0∞)) :
    Matrix.lpOpNorm p (toeplitzSevenDiagMat n)⁻¹ ≤
      ((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 3) ^ 2 / 2304 := by
  refine isSymm_lpOpNorm_le_of_rowSum_le (toeplitzSevenDiagMat_inv_isSymm n) (by positivity)
    (fun i ↦ ?_) hp
  rcases eq_or_ne n 0 with rfl | hn0
  · exact i.elim0
  · rcases eq_or_ne n 1 with rfl | hn1
    · fin_cases i
      have hinv : (toeplitzSevenDiagMat 1)⁻¹ = Matrix.of (fun _ _ ↦ (1 / 56 : ℝ)) :=
        Matrix.inv_eq_right_inv (by
          ext a b; fin_cases a; fin_cases b
          simp [Matrix.mul_apply, toeplitzSevenDiagMat_apply])
      simp [hinv]
      norm_num
    · have hn : 2 ≤ n := by omega
      rw [sum_abs_toeplitzSevenDiagMat_inv_row hn i]
      have hnonneg : 0 ≤ piTwo hn / (capMMat n 0 0 + capMMat n 0 1) * gSeq hn i :=
        mul_nonneg (div_nonneg (piTwo_pos hn).le
          (by linarith [one_lt_capMMat_add (n := n) (by omega)])) (gSeq_pos hn i).le
      have hD_le : (∑ j : Fin n, (prodDMat n)⁻¹ i j) ≤ Matrix.lpOpNorm ⊤ (prodDMat n)⁻¹ := by
        have habs : (∑ j : Fin n, (prodDMat n)⁻¹ i j) = ∑ j : Fin n, |(prodDMat n)⁻¹ i j| :=
          Finset.sum_congr rfl fun j _ ↦ (abs_of_pos (prodDMat_inv_pos n i j)).symm
        rw [habs]
        exact (lpOpNorm_top_le_iff (Matrix.lpOpNorm_nonneg ⊤ _)).mp le_rfl i
      linarith [prodDMat_inv_lpOpNorm_top_le n]

/-- **Induced `p`-norm bound for `(toeplitzSevenDiagMat n)⁻¹`**: for every `n : ℕ` and every
`p ∈ ({1, 2, ⊤} : Set ℝ≥0∞)`,
`Matrix.lpOpNorm p (toeplitzSevenDiagMat n)⁻¹ ≤ ((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 3) ^ 2 / 2304 +
((n : ℝ) + 1) ^ 2 / 432 + ((n : ℝ) + 4) / 24`. -/
theorem toeplitzSevenDiagMat_inv_lpOpNorm_le (n : ℕ) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ∈ ({1, 2, ⊤} : Set ℝ≥0∞)) :
    Matrix.lpOpNorm p (toeplitzSevenDiagMat n)⁻¹ ≤
      ((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 3) ^ 2 / 2304 +
        ((n : ℝ) + 1) ^ 2 / 432 + ((n : ℝ) + 4) / 24 :=
  (toeplitzSevenDiagMat_inv_lpOpNorm_le_sharp n hp).trans
    (by linarith [show 0 ≤ ((n : ℝ) + 1) ^ 2 / 432 + ((n : ℝ) + 4) / 24 by positivity])

end NormBounds

end Papers.arxiv_2103_09868.SevenDiagToeplitz
