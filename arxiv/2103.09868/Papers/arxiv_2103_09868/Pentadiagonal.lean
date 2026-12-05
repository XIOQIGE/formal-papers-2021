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

public import Papers.arxiv_2103_09868.PentadiagonalFactors

/-!
# Pentadiagonal Explicit Inverses, Product Norm Bounds, and Corner Actions

Closed-form entrywise inverses of the pentadiagonal factors `pentadiagBMat` (`B_n`) and
`pentadiagBTildeMat` (`B̃_n`), induced `ℓ_p` operator-norm bounds (`p ∈ {1, 2, ⊤}`), product
inverses `D_n⁻¹` and `D̃_n⁻¹`, corner actions `B_n⁻¹ U` and `B̃_n⁻¹ U`, boundary column-pair
polynomials, and first/last-row comparison estimates.

## Main declarations

- `SevenDiagToeplitz.bInvEntry`, `SevenDiagToeplitz.bInvEntry_pos`,
  `SevenDiagToeplitz.pentadiagBMat_inv_eq`, `SevenDiagToeplitz.pentadiagBMat_inv_apply`,
  `SevenDiagToeplitz.pentadiagBMat_inv_apply_of_ge`, `SevenDiagToeplitz.pentadiagBMat_inv_isSymm`,
  `SevenDiagToeplitz.pentadiagBMat_inv_isCentrosymmetric`,
  `SevenDiagToeplitz.pentadiagBMat_inv_pos`, `SevenDiagToeplitz.sum_pentadiagBMat_inv_row`,
  `SevenDiagToeplitz.pentadiagBMat_inv_lpOpNorm_le`, `SevenDiagToeplitz.bTildeInvEntry`,
  `SevenDiagToeplitz.bTildeInvEntry_pos`, `SevenDiagToeplitz.pentadiagBTildeMat_inv_eq`,
  `SevenDiagToeplitz.pentadiagBTildeMat_inv_apply`,
  `SevenDiagToeplitz.pentadiagBTildeMat_inv_apply_of_ge`,
  `SevenDiagToeplitz.pentadiagBTildeMat_inv_isSymm`,
  `SevenDiagToeplitz.pentadiagBTildeMat_inv_isCentrosymmetric`,
  `SevenDiagToeplitz.pentadiagBTildeMat_inv_pos`,
  `SevenDiagToeplitz.sum_pentadiagBTildeMat_inv_row`,
  `SevenDiagToeplitz.pentadiagBTildeMat_inv_lpOpNorm_le`, `SevenDiagToeplitz.prodDMat_inv_pos`,
  `SevenDiagToeplitz.prodDTildeMat_inv_pos`, `SevenDiagToeplitz.prodDMat_inv_lpOpNorm_top_le`,
  `SevenDiagToeplitz.prodDTildeMat_inv_lpOpNorm_top_le`,
  `SevenDiagToeplitz.pentadiagBMat_inv_mul_cornerUMat_zero`,
  `SevenDiagToeplitz.pentadiagBMat_inv_mul_cornerUMat_one`,
  `SevenDiagToeplitz.pentadiagBMat_inv_mul_cornerUMat_pos`,
  `SevenDiagToeplitz.prodDMat_inv_mul_cornerUMat_pos`,
  `SevenDiagToeplitz.pentadiagBTildeMat_inv_mul_cornerUMat_zero`,
  `SevenDiagToeplitz.pentadiagBTildeMat_inv_mul_cornerUMat_one`,
  `SevenDiagToeplitz.pentadiagBTildeMat_inv_mul_cornerUMat_pos`,
  `SevenDiagToeplitz.prodDTildeMat_inv_mul_cornerUMat_pos`,
  `SevenDiagToeplitz.bInvEntry_last_apply`, `SevenDiagToeplitz.bInvEntry_first_apply`,
  `SevenDiagToeplitz.bTildeInvEntry_last_apply`, `SevenDiagToeplitz.bTildeInvEntry_first_apply`,
  `SevenDiagToeplitz.bTildeColSumOne`, `SevenDiagToeplitz.bTildeColSumTwo`,
  `SevenDiagToeplitz.bTildeColSumOne_eq`, `SevenDiagToeplitz.bTildeColSumTwo_eq`,
  `SevenDiagToeplitz.four_mul_bTildeColSumOne_sub_bTildeColSumTwo`,
  `SevenDiagToeplitz.prodDMat_inv_last_lt`, `SevenDiagToeplitz.prodDMat_inv_first_lt`,
  `SevenDiagToeplitz.prodDTildeMat_inv_last_lt`, `SevenDiagToeplitz.prodDTildeMat_inv_first_lt`.

## Source correspondence

`seven_diag_man.tex` (`arXiv:2103.09868v1`), Sections 3–4
(`\label{sec:Toeplitz}`, lines 371–374, 628–639; `\label{sec:Toeplitznear}`,
`\label{form:btilde}`, lines 704–714, 925–928, 987–992).

## Formalization notes

None in this module; see `Papers/arxiv-2103.09868/README.md` (`## Formalization Notes`).
-/

@[expose] public section

open scoped ENNReal Matrix NNReal Real

namespace Papers.arxiv_2103_09868.SevenDiagToeplitz

private lemma sum_fin_ite_int_eq {n : ℕ} (f : Fin n → ℝ) (t : ℤ) (d : ℝ)
    (hin : ∀ k : Fin n, (k : ℤ) = t → f k = d) (hout : (t < 0 ∨ (n : ℤ) ≤ t) → d = 0) :
    (∑ k : Fin n, if (k : ℤ) = t then f k else 0) = d := by
  by_cases ht : 0 ≤ t ∧ t < (n : ℤ)
  · let k₀ : Fin n := ⟨t.toNat, by omega⟩
    have heq : ∀ k : Fin n, ((k : ℤ) = t) ↔ k = k₀ := fun k ↦ by simp only [Fin.ext_iff, k₀]; omega
    simp [heq, hin k₀ (by dsimp [k₀]; omega)]
  · rw [hout (by omega)]
    exact Finset.sum_eq_zero fun k _ ↦ by have := k.isLt; simp [show (k : ℤ) ≠ t by omega]

private lemma inv_row_sum_eq_of_mulVec_one {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsUnit A)
    {w : Fin n → ℝ} (hw : A *ᵥ w = fun _ ↦ 1) (i : Fin n) : (∑ j : Fin n, A⁻¹ i j) = w i := by
  have hinv : A⁻¹ *ᵥ (fun _ : Fin n ↦ (1 : ℝ)) = w := by
    rw [← hw, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A (A.isUnit_iff_isUnit_det.mp hA),
      Matrix.one_mulVec]
  simpa [Matrix.mulVec, dotProduct] using congr_fun hinv i

/-! ### 1. Hoskins–Ponzo closed-form inverse of `pentadiagBMat` and induced `ℓ_p` norm bound -/

section PentadiagInverse

/-- Closed-form `(i, j)` entry of `(pentadiagBMat n)⁻¹` derived by Hoskins and Ponzo. -/
noncomputable def bInvEntry (n : ℕ) (i j : Fin n) : ℝ :=
  let N : ℝ := n
  if j ≤ i then -((N - (i : ℝ)) * (N + 1 - (i : ℝ)) * ((j : ℝ) + 1) * ((j : ℝ) + 2)) /
    (6 * (N + 1) * (N + 2) * (N + 3)) * (((i : ℝ) + 2) * (j : ℝ) * (N + 3) -
      ((i : ℝ) + 1) * ((j : ℝ) + 3) * (N + 1))
  else -((N - (j : ℝ)) * (N + 1 - (j : ℝ)) * ((i : ℝ) + 1) * ((i : ℝ) + 2)) /
    (6 * (N + 1) * (N + 2) * (N + 3)) * (((j : ℝ) + 2) * (i : ℝ) * (N + 3) -
      ((j : ℝ) + 1) * ((i : ℝ) + 3) * (N + 1))

/-- Definitional expansion of `SevenDiagToeplitz.bInvEntry`. -/
theorem bInvEntry_def (n : ℕ) (i j : Fin n) :
    bInvEntry n i j =
      let N : ℝ := n
      if j ≤ i then -((N - (i : ℝ)) * (N + 1 - (i : ℝ)) * ((j : ℝ) + 1) * ((j : ℝ) + 2)) /
        (6 * (N + 1) * (N + 2) * (N + 3)) * (((i : ℝ) + 2) * (j : ℝ) * (N + 3) -
          ((i : ℝ) + 1) * ((j : ℝ) + 3) * (N + 1))
      else -((N - (j : ℝ)) * (N + 1 - (j : ℝ)) * ((i : ℝ) + 1) * ((i : ℝ) + 2)) /
        (6 * (N + 1) * (N + 2) * (N + 3)) * (((j : ℝ) + 2) * (i : ℝ) * (N + 3) -
          ((j : ℝ) + 1) * ((i : ℝ) + 3) * (N + 1)) := rfl

/-- Evaluation of `bInvEntry n i j` on the lower triangle `j ≤ i`. -/
theorem bInvEntry_of_le {n : ℕ} {i j : Fin n} (hij : j ≤ i) :
    bInvEntry n i j = -(((n : ℝ) - (i : ℝ)) * ((n : ℝ) + 1 - (i : ℝ)) * ((j : ℝ) + 1) *
      ((j : ℝ) + 2)) / (6 * ((n : ℝ) + 1) * ((n : ℝ) + 2) * ((n : ℝ) + 3)) *
      (((i : ℝ) + 2) * (j : ℝ) * ((n : ℝ) + 3) -
        ((i : ℝ) + 1) * ((j : ℝ) + 3) * ((n : ℝ) + 1)) := by
  rw [bInvEntry_def]; dsimp only; exact ite_eq_left_iff.mpr fun h ↦ absurd hij h

/-- Evaluation of `bInvEntry n i j` on the strict upper triangle `i < j`. -/
theorem bInvEntry_of_lt {n : ℕ} {i j : Fin n} (hij : i < j) :
    bInvEntry n i j = -(((n : ℝ) - (j : ℝ)) * ((n : ℝ) + 1 - (j : ℝ)) * ((i : ℝ) + 1) *
      ((i : ℝ) + 2)) / (6 * ((n : ℝ) + 1) * ((n : ℝ) + 2) * ((n : ℝ) + 3)) *
      (((j : ℝ) + 2) * (i : ℝ) * ((n : ℝ) + 3) -
        ((j : ℝ) + 1) * ((i : ℝ) + 3) * ((n : ℝ) + 1)) := by
  rw [bInvEntry_def]; dsimp only; exact ite_eq_right_iff.mpr fun h ↦ absurd h hij.not_ge

/-- Symmetry `bInvEntry n i j = bInvEntry n j i` for all `i, j : Fin n`. -/
theorem bInvEntry_symm {n : ℕ} (i j : Fin n) : bInvEntry n i j = bInvEntry n j i := by
  rcases lt_trichotomy i j with hij | rfl | hij
  · rw [bInvEntry_of_lt hij, bInvEntry_of_le hij.le]
  · rfl
  · rw [bInvEntry_of_le hij.le, bInvEntry_of_lt hij]

private lemma cast_fin_rev {n : ℕ} (i : Fin n) : (i.rev : ℝ) = (n : ℝ) - 1 - (i : ℝ) := by
  have hi := Fin.val_rev i; have hi_lt := i.isLt
  have hcast : ((i.rev : ℕ) : ℝ) + (i : ℝ) + 1 = (n : ℝ) := by
    exact_mod_cast (by omega : (i.rev : ℕ) + (i : ℕ) + 1 = n)
  linarith

/-- Centrosymmetry `bInvEntry n i.rev j.rev = bInvEntry n i j` for all `i, j : Fin n`. -/
theorem bInvEntry_rev {n : ℕ} (i j : Fin n) : bInvEntry n i.rev j.rev = bInvEntry n i j := by
  have aux : ∀ a b : Fin n, b ≤ a → bInvEntry n a.rev b.rev = bInvEntry n a b := fun a b hab ↦ by
    rw [bInvEntry_symm a.rev b.rev, bInvEntry_of_le (Fin.rev_le_rev.mpr hab), bInvEntry_of_le hab,
      cast_fin_rev a, cast_fin_rev b]; ring
  by_cases hij : j ≤ i
  · exact aux i j hij
  · rw [bInvEntry_symm i.rev j.rev, bInvEntry_symm i j]; exact aux j i (lt_of_not_ge hij).le

/-- Strict positivity `0 < bInvEntry n i j` for all `i, j : Fin n`. -/
theorem bInvEntry_pos {n : ℕ} (i j : Fin n) : 0 < bInvEntry n i j := by
  have aux : ∀ a b : Fin n, b ≤ a → 0 < bInvEntry n a b := fun a b hab ↦ by
    have ha_lt : (a : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast a.isLt
    have habR : (b : ℝ) ≤ (a : ℝ) := by exact_mod_cast hab
    let u : ℝ := (b : ℝ); let v : ℝ := (a : ℝ) - (b : ℝ); let w : ℝ := (n : ℝ) - 1 - (a : ℝ)
    have hu : 0 ≤ u := Nat.cast_nonneg b
    have hv : 0 ≤ v := by dsimp [v]; linarith
    have hw : 0 ≤ w := by dsimp [w]; linarith
    rw [bInvEntry_of_le hab, div_mul_eq_mul_div, show
      -(((n : ℝ) - (a : ℝ)) * ((n : ℝ) + 1 - (a : ℝ)) * ((b : ℝ) + 1) * ((b : ℝ) + 2)) *
        (((a : ℝ) + 2) * (b : ℝ) * ((n : ℝ) + 3) -
          ((a : ℝ) + 1) * ((b : ℝ) + 3) * ((n : ℝ) + 1)) =
      (w + 1) * (w + 2) * (u + 1) * (u + 2) *
        (3 * u * v + 2 * u * w + 3 * u + 3 * v ^ 2 + 3 * v * w + 9 * v + 3 * w + 6) by
        dsimp [u, v, w]; ring]
    positivity
  by_cases hij : j ≤ i
  · exact aux i j hij
  · rw [bInvEntry_symm]; exact aux j i (lt_of_not_ge hij).le

private lemma pentadiagBMat_mulVec_of_boundary_zero {n : ℕ} {w : Fin n → ℝ} {W : ℤ → ℝ}
    (hWm1 : W (-1) = 0) (hW0 : W 0 = 0) (hWn1 : W ((n : ℤ) + 1) = 0)
    (hWn2 : W ((n : ℤ) + 2) = 0) (hw : ∀ k : Fin n, w k = W ((k : ℤ) + 1)) (i : Fin n) :
    (pentadiagBMat n *ᵥ w) i =
      W ((i : ℤ) - 1) - 4 * W (i : ℤ) + 6 * W ((i : ℤ) + 1) -
        4 * W ((i : ℤ) + 2) + W ((i : ℤ) + 3) := by
  have hi_lt := i.isLt; rw [Matrix.mulVec, dotProduct]
  have hterm : ∀ k : Fin n, pentadiagBMat n i k * w k =
      (if (k : ℤ) = (i : ℤ) - 2 then w k else 0) +
        ((if (k : ℤ) = (i : ℤ) - 1 then -4 * w k else 0) +
          ((if k = i then 6 * w k else 0) +
            ((if (k : ℤ) = (i : ℤ) + 1 then -4 * w k else 0) +
              (if (k : ℤ) = (i : ℤ) + 2 then w k else 0)))) := fun k ↦ by
    rw [pentadiagBMat_apply]
    have hik : i = k ↔ (k : ℤ) = (i : ℤ) := by simp [Fin.ext_iff, eq_comm]
    have hki : k = i ↔ (k : ℤ) = (i : ℤ) := by simp [Fin.ext_iff]
    have h1 : (((i : ℤ) - (k : ℤ)).natAbs = 1) ↔
        ((k : ℤ) = (i : ℤ) - 1 ∨ (k : ℤ) = (i : ℤ) + 1) := by omega
    have h2 : (((i : ℤ) - (k : ℤ)).natAbs = 2) ↔
        ((k : ℤ) = (i : ℤ) - 2 ∨ (k : ℤ) = (i : ℤ) + 2) := by omega
    simp only [hik, hki, h1, h2]; split_ifs <;> first | (exfalso; omega) | ring
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq']
  have hs0 : (if i ∈ Finset.univ then 6 * w i else 0) = 6 * W ((i : ℤ) + 1) := by simp [hw]
  have hs1 := sum_fin_ite_int_eq w ((i : ℤ) - 2) (W ((i : ℤ) - 1))
    (fun k hk ↦ by rw [hw k, hk]; ring_nf) (fun h ↦ by
      rcases (by omega : (i : ℤ) - 1 = -1 ∨ (i : ℤ) - 1 = 0) with he | he
      · rw [he, hWm1]
      · rw [he, hW0])
  have hs2 := sum_fin_ite_int_eq (fun k ↦ -4 * w k) ((i : ℤ) - 1) (-4 * W (i : ℤ))
    (fun k hk ↦ by rw [hw k, hk, sub_add_cancel])
    (fun h ↦ by rw [show (i : ℤ) = 0 by omega, hW0, mul_zero])
  have hs3 := sum_fin_ite_int_eq (fun k ↦ -4 * w k) ((i : ℤ) + 1) (-4 * W ((i : ℤ) + 2))
    (fun k hk ↦ by rw [hw k, hk]; ring_nf)
    (fun h ↦ by rw [show (i : ℤ) + 2 = (n : ℤ) + 1 by omega, hWn1, mul_zero])
  have hs4 := sum_fin_ite_int_eq w ((i : ℤ) + 2) (W ((i : ℤ) + 3))
    (fun k hk ↦ by rw [hw k, hk]; ring_nf) (fun h ↦ by
      rcases (by omega : (i : ℤ) + 3 = (n : ℤ) + 1 ∨ (i : ℤ) + 3 = (n : ℤ) + 2) with he | he
      · rw [he, hWn1]
      · rw [he, hWn2])
  rw [hs0, hs1, hs2, hs3, hs4]; ring

private lemma stencil_piecewise_cubic {n : ℕ} (i j : Fin n) (P_le P_ge : ℝ → ℝ)
    (hdiff : ∀ t : ℝ, P_ge t - P_le t =
      (t - ((j : ℝ) + 1) - 1) * (t - ((j : ℝ) + 1)) * (t - ((j : ℝ) + 1) + 1) / 6)
    (h4_le : ∀ t : ℝ, P_le (t - 1) - 4 * P_le t + 6 * P_le (t + 1) -
      4 * P_le (t + 2) + P_le (t + 3) = 0)
    (h4_ge : ∀ t : ℝ, P_ge (t - 1) - 4 * P_ge t + 6 * P_ge (t + 1) -
      4 * P_ge (t + 2) + P_ge (t + 3) = 0) :
    let W : ℤ → ℝ := fun m ↦ if m ≤ (j : ℤ) + 1 then P_le m else P_ge m
    W ((i : ℤ) - 1) - 4 * W (i : ℤ) + 6 * W ((i : ℤ) + 1) -
      4 * W ((i : ℤ) + 2) + W ((i : ℤ) + 3) = (1 : Matrix (Fin n) (Fin n) ℝ) i j := by
  intro W
  have hW_le : ∀ m : ℤ, m ≤ (j : ℤ) + 2 → W m = P_le m := fun m hm ↦ by
    dsimp only [W]; split_ifs with h
    · rfl
    · have hm_eq : (m : ℝ) = (j : ℝ) + 2 := by rw [show m = (j : ℤ) + 2 by omega]; push_cast; ring
      have h0 : ((m : ℝ) - ((j : ℝ) + 1) - 1) * ((m : ℝ) - ((j : ℝ) + 1)) *
          ((m : ℝ) - ((j : ℝ) + 1) + 1) / 6 = 0 := by rw [hm_eq]; ring
      linarith [hdiff m, h0]
  have hW_ge : ∀ m : ℤ, (j : ℤ) ≤ m → W m = P_ge m := fun m hm ↦ by
    dsimp only [W]; split_ifs with h
    · have h0 : ((m : ℝ) - ((j : ℝ) + 1) - 1) * ((m : ℝ) - ((j : ℝ) + 1)) *
          ((m : ℝ) - ((j : ℝ) + 1) + 1) / 6 = 0 := by
        rcases (by omega : m = (j : ℤ) ∨ m = (j : ℤ) + 1) with rfl | rfl <;> (push_cast; ring)
      linarith [hdiff m, h0]
    · rfl
  have hc_m1 : (((i : ℤ) - 1 : ℤ) : ℝ) = (i : ℝ) - 1 := by push_cast; ring
  have hc_0 : ((i : ℤ) : ℝ) = (i : ℝ) := by push_cast; rfl
  have hc_1 : (((i : ℤ) + 1 : ℤ) : ℝ) = (i : ℝ) + 1 := by push_cast; ring
  have hc_2 : (((i : ℤ) + 2 : ℤ) : ℝ) = (i : ℝ) + 2 := by push_cast; ring
  have hc_3 : (((i : ℤ) + 3 : ℤ) : ℝ) = (i : ℝ) + 3 := by push_cast; ring
  rcases lt_trichotomy i j with hij | rfl | hij
  · rw [Matrix.one_apply_ne hij.ne, hW_le _ (by omega), hW_le _ (by omega), hW_le _ (by omega),
      hW_le _ (by omega), hW_le _ (by omega), hc_m1, hc_0, hc_1, hc_2, hc_3]
    exact h4_le (i : ℝ)
  · rw [Matrix.one_apply_eq, hW_le _ (by omega), hW_le _ (by omega), hW_le _ (by omega),
      hW_le _ (by omega)]
    have hlast : W ((i : ℤ) + 3) = P_le ((i : ℝ) + 3) + 1 := by
      rw [hW_ge _ (by omega), hc_3]
      have h1 : ((i : ℝ) + 3 - ((i : ℝ) + 1) - 1) * ((i : ℝ) + 3 - ((i : ℝ) + 1)) *
          ((i : ℝ) + 3 - ((i : ℝ) + 1) + 1) / 6 = 1 := by ring
      linarith [hdiff ((i : ℝ) + 3), h1]
    rw [hlast, hc_m1, hc_0, hc_1, hc_2]; linarith [h4_le (i : ℝ)]
  · rw [Matrix.one_apply_ne hij.ne', hW_ge _ (by omega), hW_ge _ (by omega), hW_ge _ (by omega),
      hW_ge _ (by omega), hW_ge _ (by omega), hc_m1, hc_0, hc_1, hc_2, hc_3]
    exact h4_ge (i : ℝ)

private lemma pentadiagBMat_mul_bInvEntry (n : ℕ) :
    pentadiagBMat n * Matrix.of (bInvEntry n) = 1 := by
  ext i j; have hj_lt := j.isLt
  let N : ℝ := n; let J : ℝ := (j : ℝ) + 1
  have hden : 6 * (N + 1) * (N + 2) * (N + 3) ≠ 0 := by dsimp [N]; positivity
  let P_ge : ℝ → ℝ := fun t ↦
    -((N + 1 - t) * (N + 2 - t) * J * (J + 1)) / (6 * (N + 1) * (N + 2) * (N + 3)) *
      ((t + 1) * (J - 1) * (N + 3) - t * (J + 2) * (N + 1))
  let P_le : ℝ → ℝ := fun t ↦
    -((N + 1 - J) * (N + 2 - J) * t * (t + 1)) / (6 * (N + 1) * (N + 2) * (N + 3)) *
      ((J + 1) * (t - 1) * (N + 3) - J * (t + 2) * (N + 1))
  let W : ℤ → ℝ := fun m ↦ if m ≤ (j : ℤ) + 1 then P_le m else P_ge m
  have hW_le : ∀ m : ℤ, m ≤ (j : ℤ) + 1 → W m = P_le m := fun _ hm ↦
    ite_eq_left_iff.mpr fun h ↦ absurd hm h
  have hW_ge : ∀ m : ℤ, (j : ℤ) + 1 < m → W m = P_ge m := fun _ hm ↦
    ite_eq_right_iff.mpr fun h ↦ absurd h hm.not_ge
  have hw : ∀ k : Fin n, bInvEntry n k j = W ((k : ℤ) + 1) := fun k ↦ by
    by_cases hkj : k ≤ j
    · rw [hW_le _ (by exact_mod_cast Nat.add_le_add_right hkj 1), bInvEntry_symm,
        bInvEntry_of_le hkj]; dsimp only [P_le, N, J]; push_cast; ring
    · rw [hW_ge _ (by omega), bInvEntry_of_le (lt_of_not_ge hkj).le]
      dsimp only [P_ge, N, J]; push_cast; ring
  have hmul : (pentadiagBMat n * Matrix.of (bInvEntry n)) i j =
      (pentadiagBMat n *ᵥ fun k ↦ bInvEntry n k j) i := by
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
  rw [hmul, pentadiagBMat_mulVec_of_boundary_zero
    (by rw [hW_le _ (by omega)]; dsimp [P_le]; push_cast; ring)
    (by rw [hW_le _ (by omega)]; dsimp [P_le]; push_cast; ring)
    (by rw [hW_ge _ (by omega)]; dsimp [P_ge, N]; push_cast; ring)
    (by rw [hW_ge _ (by omega)]; dsimp [P_ge, N]; push_cast; ring) hw i]
  refine stencil_piecewise_cubic i j P_le P_ge (fun t ↦ ?_)
    (fun t ↦ by dsimp [P_le]; ring) (fun t ↦ by dsimp [P_ge]; ring)
  dsimp only [P_ge, P_le, J]
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← sub_div, div_eq_div_iff hden (by norm_num)]; ring

/-- Exact matrix inverse `(pentadiagBMat n)⁻¹ = Matrix.of (bInvEntry n)` for every `n : ℕ`. -/
theorem pentadiagBMat_inv_eq (n : ℕ) : (pentadiagBMat n)⁻¹ = Matrix.of (bInvEntry n) :=
  Matrix.inv_eq_right_inv (pentadiagBMat_mul_bInvEntry n)

/-- Entrywise evaluation `(pentadiagBMat n)⁻¹ i j = bInvEntry n i j`. -/
@[simp, grind =] theorem pentadiagBMat_inv_apply (n : ℕ) (i j : Fin n) :
    (pentadiagBMat n)⁻¹ i j = bInvEntry n i j := by rw [pentadiagBMat_inv_eq, Matrix.of_apply]

/-- Lower-triangular closed form of `(pentadiagBMat n)⁻¹ i j` for `j ≤ i`. -/
theorem pentadiagBMat_inv_apply_of_ge {n : ℕ} {i j : Fin n} (hij : j ≤ i) :
    (pentadiagBMat n)⁻¹ i j =
      -(((n : ℝ) - (i : ℝ)) * ((n : ℝ) + 1 - (i : ℝ)) * ((j : ℝ) + 1) * ((j : ℝ) + 2)) /
        (6 * ((n : ℝ) + 1) * ((n : ℝ) + 2) * ((n : ℝ) + 3)) *
        (((i : ℝ) + 2) * (j : ℝ) * ((n : ℝ) + 3) -
          ((i : ℝ) + 1) * ((j : ℝ) + 3) * ((n : ℝ) + 1)) := by
  rw [pentadiagBMat_inv_apply, bInvEntry_of_le hij]

/-- `(pentadiagBMat n)⁻¹` is symmetric for every `n : ℕ`. -/
theorem pentadiagBMat_inv_isSymm (n : ℕ) : ((pentadiagBMat n)⁻¹).IsSymm := by
  rw [← Matrix.isHermitian_iff_isSymm]; exact (posDef_pentadiagBMat n).inv.isHermitian

/-- `(pentadiagBMat n)⁻¹` is centrosymmetric for every `n : ℕ`. -/
theorem pentadiagBMat_inv_isCentrosymmetric (n : ℕ) :
    (pentadiagBMat n)⁻¹.IsCentrosymmetric :=
  isCentrosymmetric_inv (pentadiagBMat_isCentrosymmetric n)

/-- Every entry of `(pentadiagBMat n)⁻¹` is strictly positive. -/
theorem pentadiagBMat_inv_pos (n : ℕ) (i j : Fin n) : 0 < (pentadiagBMat n)⁻¹ i j := by
  rw [pentadiagBMat_inv_apply]; exact bInvEntry_pos i j

/-- Exact quartic row-sum formula for `(pentadiagBMat n)⁻¹`. -/
theorem sum_pentadiagBMat_inv_row (n : ℕ) (i : Fin n) :
    (∑ j : Fin n, (pentadiagBMat n)⁻¹ i j) =
      ((i : ℝ) + 1) * ((i : ℝ) + 2) * ((n : ℝ) - (i : ℝ)) * ((n : ℝ) + 1 - (i : ℝ)) / 24 := by
  let W : ℤ → ℝ := fun m ↦
    (m : ℝ) * ((m : ℝ) + 1) * ((n : ℝ) + 1 - (m : ℝ)) * ((n : ℝ) + 2 - (m : ℝ)) / 24
  have hrow := inv_row_sum_eq_of_mulVec_one (isUnit_pentadiagBMat n)
    (w := fun k ↦ W ((k : ℤ) + 1)) (by
      ext k; rw [pentadiagBMat_mulVec_of_boundary_zero (by dsimp [W]; push_cast; ring)
        (by dsimp [W]; push_cast; ring) (by dsimp [W]; push_cast; ring)
        (by dsimp [W]; push_cast; ring) (fun _ ↦ rfl) k]
      dsimp only [W]; push_cast; ring) i
  rw [hrow]; dsimp only [W]; push_cast; ring

/-- **Induced `p`-norm bound for `(pentadiagBMat n)⁻¹`** (`p ∈ {1, 2, ⊤}`):
`Matrix.lpOpNorm p (pentadiagBMat n)⁻¹ ≤ ((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 3) ^ 2 / 384`. -/
theorem pentadiagBMat_inv_lpOpNorm_le (n : ℕ) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ∈ ({1, 2, ⊤} : Set ℝ≥0∞)) :
    Matrix.lpOpNorm p (pentadiagBMat n)⁻¹ ≤ ((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 3) ^ 2 / 384 := by
  refine isSymm_lpOpNorm_le_of_rowSum_le (pentadiagBMat_inv_isSymm n) (by positivity)
    (fun i ↦ ?_) hp
  rw [Finset.sum_congr rfl fun j _ ↦ abs_of_pos (pentadiagBMat_inv_pos n i j),
    sum_pentadiagBMat_inv_row]
  have hi_lt : (i : ℝ) < (n : ℝ) := by exact_mod_cast i.isLt
  have hni1 : 0 ≤ (n : ℝ) + 1 - (i : ℝ) := by linarith
  have h1 : ((i : ℝ) + 1) * ((n : ℝ) - (i : ℝ)) ≤ ((n : ℝ) + 1) ^ 2 / 4 := by
    nlinarith [sq_nonneg (((n : ℝ) + 1) - 2 * ((i : ℝ) + 1))]
  have h2 : ((i : ℝ) + 2) * ((n : ℝ) + 1 - (i : ℝ)) ≤ ((n : ℝ) + 3) ^ 2 / 4 := by
    nlinarith [sq_nonneg (((n : ℝ) + 3) - 2 * ((i : ℝ) + 2))]
  have hmul := mul_le_mul h1 h2 (by positivity) (by positivity)
  linarith

end PentadiagInverse

/-! ### 2. Closed-form inverse of `pentadiagBTildeMat` and induced `ℓ_p` norm bound -/

section PentadiagTildeInverse

/-- Closed-form `(i, j)` entry of `(pentadiagBTildeMat n)⁻¹` for `2 ≤ n`. -/
noncomputable def bTildeInvEntry (n : ℕ) (i j : Fin n) : ℝ :=
  let N : ℝ := n
  if j ≤ i then
    let ii : ℝ := (i : ℝ) + 1; let jj : ℝ := (j : ℝ) + 1; let δ : ℝ := N - (i : ℝ)
    (δ * jj) / (6 * (N + 1) * (N ^ 2 + 2 * N + 3)) *
      (3 * (1 + δ * (N + 1)) * (1 + (ii - jj) * jj) + (jj ^ 2 - 1) * (2 * δ ^ 2 + 1))
  else
    let jj : ℝ := (j : ℝ) + 1; let ii : ℝ := (i : ℝ) + 1; let δ : ℝ := N - (j : ℝ)
    (δ * ii) / (6 * (N + 1) * (N ^ 2 + 2 * N + 3)) *
      (3 * (1 + δ * (N + 1)) * (1 + (jj - ii) * ii) + (ii ^ 2 - 1) * (2 * δ ^ 2 + 1))

/-- Definitional expansion of `SevenDiagToeplitz.bTildeInvEntry`. -/
theorem bTildeInvEntry_def (n : ℕ) (i j : Fin n) :
    bTildeInvEntry n i j =
      let N : ℝ := n
      if j ≤ i then
        let ii : ℝ := (i : ℝ) + 1; let jj : ℝ := (j : ℝ) + 1; let δ : ℝ := N - (i : ℝ)
        (δ * jj) / (6 * (N + 1) * (N ^ 2 + 2 * N + 3)) *
          (3 * (1 + δ * (N + 1)) * (1 + (ii - jj) * jj) + (jj ^ 2 - 1) * (2 * δ ^ 2 + 1))
      else
        let jj : ℝ := (j : ℝ) + 1; let ii : ℝ := (i : ℝ) + 1; let δ : ℝ := N - (j : ℝ)
        (δ * ii) / (6 * (N + 1) * (N ^ 2 + 2 * N + 3)) * (3 * (1 + δ * (N + 1)) *
          (1 + (jj - ii) * ii) + (ii ^ 2 - 1) * (2 * δ ^ 2 + 1)) := rfl

/-- Evaluation of `bTildeInvEntry n i j` on the lower triangle `j ≤ i`. -/
theorem bTildeInvEntry_of_le {n : ℕ} {i j : Fin n} (hij : j ≤ i) :
    bTildeInvEntry n i j = (((n : ℝ) - (i : ℝ)) * ((j : ℝ) + 1)) /
      (6 * ((n : ℝ) + 1) * ((n : ℝ) ^ 2 + 2 * (n : ℝ) + 3)) *
      (3 * (1 + ((n : ℝ) - (i : ℝ)) * ((n : ℝ) + 1)) *
        (1 + (((i : ℝ) + 1) - ((j : ℝ) + 1)) * ((j : ℝ) + 1)) +
        (((j : ℝ) + 1) ^ 2 - 1) * (2 * ((n : ℝ) - (i : ℝ)) ^ 2 + 1)) := by
  rw [bTildeInvEntry_def]; dsimp only; exact ite_eq_left_iff.mpr fun h ↦ absurd hij h

/-- Evaluation of `bTildeInvEntry n i j` on the strict upper triangle `i < j`. -/
theorem bTildeInvEntry_of_lt {n : ℕ} {i j : Fin n} (hij : i < j) :
    bTildeInvEntry n i j = (((n : ℝ) - (j : ℝ)) * ((i : ℝ) + 1)) /
      (6 * ((n : ℝ) + 1) * ((n : ℝ) ^ 2 + 2 * (n : ℝ) + 3)) *
      (3 * (1 + ((n : ℝ) - (j : ℝ)) * ((n : ℝ) + 1)) *
        (1 + (((j : ℝ) + 1) - ((i : ℝ) + 1)) * ((i : ℝ) + 1)) +
        (((i : ℝ) + 1) ^ 2 - 1) * (2 * ((n : ℝ) - (j : ℝ)) ^ 2 + 1)) := by
  rw [bTildeInvEntry_def]; dsimp only; exact ite_eq_right_iff.mpr fun h ↦ absurd h hij.not_ge

/-- Symmetry `bTildeInvEntry n i j = bTildeInvEntry n j i` for all `i, j : Fin n`. -/
theorem bTildeInvEntry_symm {n : ℕ} (i j : Fin n) :
    bTildeInvEntry n i j = bTildeInvEntry n j i := by
  rcases lt_trichotomy i j with hij | rfl | hij
  · rw [bTildeInvEntry_of_lt hij, bTildeInvEntry_of_le hij.le]
  · rfl
  · rw [bTildeInvEntry_of_le hij.le, bTildeInvEntry_of_lt hij]

/-- Centrosymmetry `bTildeInvEntry n i.rev j.rev = bTildeInvEntry n i j` for all `i, j : Fin n`. -/
theorem bTildeInvEntry_rev {n : ℕ} (i j : Fin n) :
    bTildeInvEntry n i.rev j.rev = bTildeInvEntry n i j := by
  have aux : ∀ a b : Fin n, b ≤ a → bTildeInvEntry n a.rev b.rev = bTildeInvEntry n a b :=
      fun a b hab ↦ by
    rw [bTildeInvEntry_symm a.rev b.rev, bTildeInvEntry_of_le (Fin.rev_le_rev.mpr hab),
      bTildeInvEntry_of_le hab, cast_fin_rev a, cast_fin_rev b]; ring
  by_cases hij : j ≤ i
  · exact aux i j hij
  · rw [bTildeInvEntry_symm i.rev j.rev, bTildeInvEntry_symm i j]
    exact aux j i (lt_of_not_ge hij).le

/-- Strict positivity `0 < bTildeInvEntry n i j` for all `i, j : Fin n`. -/
theorem bTildeInvEntry_pos {n : ℕ} (i j : Fin n) : 0 < bTildeInvEntry n i j := by
  have aux : ∀ a b : Fin n, b ≤ a → 0 < bTildeInvEntry n a b := fun a b hab ↦ by
    have ha_lt : (a : ℝ) < (n : ℝ) := by exact_mod_cast a.isLt
    have habR : (b : ℝ) ≤ (a : ℝ) := by exact_mod_cast hab
    have hδ : 0 < (n : ℝ) - (a : ℝ) := sub_pos.mpr ha_lt
    have hdiff : 0 ≤ ((a : ℝ) + 1) - ((b : ℝ) + 1) := by linarith
    rw [bTildeInvEntry_of_le hab, show ((b : ℝ) + 1) ^ 2 - 1 = (b : ℝ) * ((b : ℝ) + 2) by ring]
    positivity
  by_cases hij : j ≤ i
  · exact aux i j hij
  · rw [bTildeInvEntry_symm]; exact aux j i (lt_of_not_ge hij).le

private lemma pentadiagBTildeMat_mulVec_of_clamped {n : ℕ} (hn : 2 ≤ n) {w : Fin n → ℝ}
    {W : ℤ → ℝ} (hW0 : W 0 = 0) (hWm1 : W (-1) = W 1) (hWn1 : W ((n : ℤ) + 1) = 0)
    (hWn2 : W ((n : ℤ) + 2) = W n) (hw : ∀ k : Fin n, w k = W ((k : ℤ) + 1)) (i : Fin n) :
    (pentadiagBTildeMat n *ᵥ w) i =
      W ((i : ℤ) - 1) - 4 * W (i : ℤ) + 6 * W ((i : ℤ) + 1) -
        4 * W ((i : ℤ) + 2) + W ((i : ℤ) + 3) := by
  have hi_lt := i.isLt
  let W₀ : ℤ → ℝ := fun m ↦ if m = -1 ∨ m = (n : ℤ) + 2 then 0 else W m
  have hW₀ : ∀ m : ℤ, m ≠ -1 → m ≠ (n : ℤ) + 2 → W₀ m = W m := fun m h1 h2 ↦
    ite_eq_right_iff.mpr fun h ↦ absurd h (not_or.mpr ⟨h1, h2⟩)
  have hB := pentadiagBMat_mulVec_of_boundary_zero (w := w) (W := W₀) (by simp [W₀])
    (by rw [hW₀ 0 (by omega) (by omega), hW0]) (by rw [hW₀ _ (by omega) (by omega), hWn1])
    (by simp [W₀]) (fun k ↦ by have := k.isLt; rw [hw k, hW₀ _ (by omega) (by omega)]) i
  have hs : ∀ p : Fin n, (Matrix.single p p (1 : ℝ) *ᵥ w) i = if i = p then w p else 0 := fun p ↦ by
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single p]
    · by_cases hip : i = p <;> simp [hip, eq_comm]
    · intro k _ hkp; simp [Ne.symm hkp]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [pentadiagBTildeMat_eq_add_single hn, Matrix.add_mulVec, Matrix.add_mulVec, Pi.add_apply,
    Pi.add_apply, hB, hs ⟨0, by omega⟩, hs ⟨n - 1, by omega⟩]
  have hleft : W₀ ((i : ℤ) - 1) + (if i = ⟨0, by omega⟩ then w ⟨0, by omega⟩ else 0) =
      W ((i : ℤ) - 1) := by
    by_cases hi0 : (i : ℕ) = 0
    · have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi0
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hi_eq h, show (i : ℤ) - 1 = -1 by omega,
        hw ⟨0, by omega⟩]; simp [W₀, hWm1]
    · have hi_ne : i ≠ ⟨0, by omega⟩ := fun h ↦ hi0 (congrArg Fin.val h)
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi_ne, add_zero]
      exact hW₀ _ (by omega) (by omega)
  have hright : W₀ ((i : ℤ) + 3) + (if i = ⟨n - 1, by omega⟩ then w ⟨n - 1, by omega⟩ else 0) =
      W ((i : ℤ) + 3) := by
    by_cases hin : (i : ℕ) = n - 1
    · have hi_eq : i = ⟨n - 1, by omega⟩ := Fin.ext hin
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hi_eq h, show (i : ℤ) + 3 = (n : ℤ) + 2 by omega,
        hw ⟨n - 1, by omega⟩]
      simp [W₀, show ((n - 1 : ℕ) : ℤ) + 1 = (n : ℤ) by omega, hWn2]
    · have hi_ne : i ≠ ⟨n - 1, by omega⟩ := fun h ↦ hin (congrArg Fin.val h)
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi_ne, add_zero]
      exact hW₀ _ (by omega) (by omega)
  rw [hW₀ (i : ℤ) (by omega) (by omega), hW₀ ((i : ℤ) + 1) (by omega) (by omega),
    hW₀ ((i : ℤ) + 2) (by omega) (by omega)]
  linarith

private lemma pentadiagBTildeMat_mul_bTildeInvEntry {n : ℕ} (hn : 2 ≤ n) :
    pentadiagBTildeMat n * Matrix.of (bTildeInvEntry n) = 1 := by
  ext i j; have hj_lt := j.isLt
  let N : ℝ := n; let J : ℝ := (j : ℝ) + 1
  have hden : 6 * (N + 1) * (N ^ 2 + 2 * N + 3) ≠ 0 := by dsimp [N]; positivity
  let Pt_ge : ℝ → ℝ := fun t ↦
    ((N + 1 - t) * J) / (6 * (N + 1) * (N ^ 2 + 2 * N + 3)) *
      (3 * (1 + (N + 1 - t) * (N + 1)) * (1 + (t - J) * J) +
        (J ^ 2 - 1) * (2 * (N + 1 - t) ^ 2 + 1))
  let Pt_le : ℝ → ℝ := fun t ↦
    ((N + 1 - J) * t) / (6 * (N + 1) * (N ^ 2 + 2 * N + 3)) *
      (3 * (1 + (N + 1 - J) * (N + 1)) * (1 + (J - t) * t) +
        (t ^ 2 - 1) * (2 * (N + 1 - J) ^ 2 + 1))
  have hdiff : ∀ t : ℝ, Pt_ge t - Pt_le t =
      (t - ((j : ℝ) + 1) - 1) * (t - ((j : ℝ) + 1)) * (t - ((j : ℝ) + 1) + 1) / 6 := fun t ↦ by
    dsimp only [Pt_ge, Pt_le, J]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← sub_div, div_eq_div_iff hden (by norm_num)]; ring
  let W : ℤ → ℝ := fun m ↦ if m ≤ (j : ℤ) + 1 then Pt_le m else Pt_ge m
  have hW_le : ∀ m : ℤ, m ≤ (j : ℤ) + 1 → W m = Pt_le m := fun _ hm ↦
    ite_eq_left_iff.mpr fun h ↦ absurd hm h
  have hW_ge : ∀ m : ℤ, (j : ℤ) + 1 < m → W m = Pt_ge m := fun _ hm ↦
    ite_eq_right_iff.mpr fun h ↦ absurd h hm.not_ge
  have hWn2 : W ((n : ℤ) + 2) = W n := by
    have hWn_eq : W n = Pt_ge (n : ℝ) := by
      by_cases h : (n : ℤ) ≤ (j : ℤ) + 1
      · have hnJ : (n : ℝ) = (j : ℝ) + 1 := by exact_mod_cast (by omega : (n : ℤ) = (j : ℤ) + 1)
        have hd := hdiff (n : ℝ)
        rw [show ((n : ℝ) - ((j : ℝ) + 1) - 1) * ((n : ℝ) - ((j : ℝ) + 1)) *
            ((n : ℝ) - ((j : ℝ) + 1) + 1) / 6 = 0 by rw [hnJ]; ring] at hd
        rw [hW_le _ h, Int.cast_natCast]; linarith
      · rw [hW_ge _ (lt_of_not_ge h), Int.cast_natCast]
    rw [hWn_eq, hW_ge _ (by omega)]; dsimp only [Pt_ge, N]; push_cast; ring
  have hw : ∀ k : Fin n, bTildeInvEntry n k j = W ((k : ℤ) + 1) := fun k ↦ by
    by_cases hkj : k ≤ j
    · rw [hW_le _ (by exact_mod_cast Nat.add_le_add_right hkj 1), bTildeInvEntry_symm,
        bTildeInvEntry_of_le hkj]; dsimp only [Pt_le, N, J]; push_cast; ring
    · rw [hW_ge _ (by omega), bTildeInvEntry_of_le (lt_of_not_ge hkj).le]
      dsimp only [Pt_ge, N, J]; push_cast; ring
  have hmul : (pentadiagBTildeMat n * Matrix.of (bTildeInvEntry n)) i j =
      (pentadiagBTildeMat n *ᵥ fun k ↦ bTildeInvEntry n k j) i := by
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
  rw [hmul, pentadiagBTildeMat_mulVec_of_clamped hn
    (by rw [hW_le _ (by omega)]; dsimp [Pt_le]; push_cast; ring)
    (by rw [hW_le _ (by omega), hW_le _ (by omega)]; dsimp [Pt_le]; push_cast; ring)
    (by rw [hW_ge _ (by omega)]; dsimp [Pt_ge, N]; push_cast; ring) hWn2 hw i]
  exact stencil_piecewise_cubic i j Pt_le Pt_ge hdiff
    (fun t ↦ by dsimp [Pt_le]; ring) (fun t ↦ by dsimp [Pt_ge]; ring)

/-- Exact matrix inverse `(pentadiagBTildeMat n)⁻¹ = Matrix.of (bTildeInvEntry n)` for `2 ≤ n`. -/
theorem pentadiagBTildeMat_inv_eq {n : ℕ} (hn : 2 ≤ n) :
    (pentadiagBTildeMat n)⁻¹ = Matrix.of (bTildeInvEntry n) :=
  Matrix.inv_eq_right_inv (pentadiagBTildeMat_mul_bTildeInvEntry hn)

/-- Entrywise evaluation `(pentadiagBTildeMat n)⁻¹ i j = bTildeInvEntry n i j` for `2 ≤ n`. -/
theorem pentadiagBTildeMat_inv_apply {n : ℕ} (hn : 2 ≤ n) (i j : Fin n) :
    (pentadiagBTildeMat n)⁻¹ i j = bTildeInvEntry n i j := by
  rw [pentadiagBTildeMat_inv_eq hn, Matrix.of_apply]

/-- Lower-triangular closed form of `(pentadiagBTildeMat n)⁻¹ i j` for `2 ≤ n` and `j ≤ i`. -/
theorem pentadiagBTildeMat_inv_apply_of_ge {n : ℕ} (hn : 2 ≤ n) {i j : Fin n} (hij : j ≤ i) :
    (pentadiagBTildeMat n)⁻¹ i j = (((n : ℝ) - (i : ℝ)) * ((j : ℝ) + 1)) /
      (6 * ((n : ℝ) + 1) * ((n : ℝ) ^ 2 + 2 * (n : ℝ) + 3)) *
      (3 * (1 + ((n : ℝ) - (i : ℝ)) * ((n : ℝ) + 1)) *
        (1 + (((i : ℝ) + 1) - ((j : ℝ) + 1)) * ((j : ℝ) + 1)) +
        (((j : ℝ) + 1) ^ 2 - 1) * (2 * ((n : ℝ) - (i : ℝ)) ^ 2 + 1)) := by
  rw [pentadiagBTildeMat_inv_apply hn, bTildeInvEntry_of_le hij]

/-- `(pentadiagBTildeMat n)⁻¹` is symmetric for every `n : ℕ`. -/
theorem pentadiagBTildeMat_inv_isSymm (n : ℕ) : ((pentadiagBTildeMat n)⁻¹).IsSymm := by
  rw [← Matrix.isHermitian_iff_isSymm]; exact (posDef_pentadiagBTildeMat n).inv.isHermitian

/-- `(pentadiagBTildeMat n)⁻¹` is centrosymmetric for every `n : ℕ`. -/
theorem pentadiagBTildeMat_inv_isCentrosymmetric (n : ℕ) :
    (pentadiagBTildeMat n)⁻¹.IsCentrosymmetric :=
  isCentrosymmetric_inv (pentadiagBTildeMat_isCentrosymmetric n)

/-- Every entry of `(pentadiagBTildeMat n)⁻¹` is strictly positive for all `n : ℕ`. -/
theorem pentadiagBTildeMat_inv_pos (n : ℕ) (i j : Fin n) : 0 < (pentadiagBTildeMat n)⁻¹ i j := by
  rcases n with _ | _ | m
  · exact i.elim0
  · fin_cases i; fin_cases j
    have hinv : (pentadiagBTildeMat 1)⁻¹ = Matrix.of (fun _ _ ↦ (1 / 7 : ℝ)) :=
      Matrix.inv_eq_right_inv (by ext a b; fin_cases a; fin_cases b; simp [Matrix.mul_apply,
        pentadiagBTildeMat_apply])
    rw [hinv, Matrix.of_apply]; norm_num
  · rw [pentadiagBTildeMat_inv_apply (by omega)]; exact bTildeInvEntry_pos i j

/-- Exact quartic row-sum formula for `(pentadiagBTildeMat n)⁻¹` when `2 ≤ n`. -/
theorem sum_pentadiagBTildeMat_inv_row {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    (∑ j : Fin n, (pentadiagBTildeMat n)⁻¹ i j) = (((i : ℝ) + 1) * ((n : ℝ) - (i : ℝ))) *
      ((((i : ℝ) + 1) * ((n : ℝ) - (i : ℝ))) + 2) / 24 := by
  let W : ℤ → ℝ := fun m ↦
    ((m : ℝ) * ((n : ℝ) + 1 - (m : ℝ))) * (((m : ℝ) * ((n : ℝ) + 1 - (m : ℝ))) + 2) / 24
  have hrow := inv_row_sum_eq_of_mulVec_one (isUnit_pentadiagBTildeMat n)
    (w := fun k ↦ W ((k : ℤ) + 1)) (by
      ext k; rw [pentadiagBTildeMat_mulVec_of_clamped hn (by dsimp [W]; push_cast; ring)
        (by dsimp [W]; push_cast; ring) (by dsimp [W]; push_cast; ring)
        (by dsimp [W]; push_cast; ring) (fun _ ↦ rfl) k]
      dsimp only [W]; push_cast; ring) i
  rw [hrow]; dsimp only [W]; push_cast; ring

/-- **Induced `p`-norm bound for `(pentadiagBTildeMat n)⁻¹`** (`2 ≤ n`, `p ∈ {1, 2, ⊤}`):
`Matrix.lpOpNorm p (pentadiagBTildeMat n)⁻¹ ≤ ((n : ℝ) + 1) ^ 2 * (((n : ℝ) + 1) ^ 2 + 8) / 384`. -/
theorem pentadiagBTildeMat_inv_lpOpNorm_le {n : ℕ} (hn : 2 ≤ n) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ∈ ({1, 2, ⊤} : Set ℝ≥0∞)) :
    Matrix.lpOpNorm p (pentadiagBTildeMat n)⁻¹ ≤
      ((n : ℝ) + 1) ^ 2 * (((n : ℝ) + 1) ^ 2 + 8) / 384 := by
  refine isSymm_lpOpNorm_le_of_rowSum_le (pentadiagBTildeMat_inv_isSymm n) (by positivity)
    (fun i ↦ ?_) hp
  rw [Finset.sum_congr rfl fun j _ ↦ abs_of_pos (pentadiagBTildeMat_inv_pos n i j),
    sum_pentadiagBTildeMat_inv_row hn]
  have hi_lt : (i : ℝ) < (n : ℝ) := by exact_mod_cast i.isLt
  let s : ℝ := ((i : ℝ) + 1) * ((n : ℝ) - (i : ℝ))
  have hs_nn : 0 ≤ s := mul_nonneg (by positivity) (by linarith)
  have hs_le : s ≤ ((n : ℝ) + 1) ^ 2 / 4 := by
    dsimp [s]; nlinarith [sq_nonneg (((n : ℝ) + 1) - 2 * ((i : ℝ) + 1))]
  have hmul : s * (s + 2) ≤ (((n : ℝ) + 1) ^ 2 / 4) * (((n : ℝ) + 1) ^ 2 / 4 + 2) :=
    mul_le_mul hs_le (by linarith) (by positivity) (by positivity)
  change s * (s + 2) / 24 ≤ _; linarith

end PentadiagTildeInverse

/-! ### 3. Product inverses, corner actions, column-pair sums, and comparison bounds -/

section ProductAndCornerBounds

/-- Every entry of `(prodDMat n)⁻¹` is strictly positive for all `n : ℕ`. -/
theorem prodDMat_inv_pos (n : ℕ) (i j : Fin n) : 0 < (prodDMat n)⁻¹ i j := by
  rw [prodDMat_inv_eq, Matrix.mul_apply]
  exact Finset.sum_pos (fun k _ ↦ mul_pos (tridiagCMat_inv_pos n i k)
    (pentadiagBMat_inv_pos n k j)) ⟨i, Finset.mem_univ i⟩

/-- Every entry of `(prodDTildeMat n)⁻¹` is strictly positive for all `n : ℕ`. -/
theorem prodDTildeMat_inv_pos (n : ℕ) (i j : Fin n) : 0 < (prodDTildeMat n)⁻¹ i j := by
  rw [prodDTildeMat_inv_eq, Matrix.mul_apply]
  exact Finset.sum_pos (fun k _ ↦ mul_pos (tridiagCMat_inv_pos n i k)
    (pentadiagBTildeMat_inv_pos n k j)) ⟨i, Finset.mem_univ i⟩

/-- **Infinity operator-norm bound for `(prodDMat n)⁻¹`**:
`Matrix.lpOpNorm ⊤ (prodDMat n)⁻¹ ≤ ((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 3) ^ 2 / 2304` for every
`n : ℕ`. -/
theorem prodDMat_inv_lpOpNorm_top_le (n : ℕ) :
    Matrix.lpOpNorm ⊤ (prodDMat n)⁻¹ ≤ ((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 3) ^ 2 / 2304 := by
  rw [prodDMat_inv_eq]
  have hsub := Matrix.lpOpNorm_mul_le ⊤ (tridiagCMat n)⁻¹ (pentadiagBMat n)⁻¹
  have hmul := mul_le_mul (tridiagCMat_inv_lpOpNorm_le n (p := ⊤) (by simp))
    (pentadiagBMat_inv_lpOpNorm_le n (p := ⊤) (by simp))
    (Matrix.lpOpNorm_nonneg ⊤ _) (by norm_num)
  linarith

/-- **Infinity operator-norm bound for `(prodDTildeMat n)⁻¹`** (`2 ≤ n`):
`Matrix.lpOpNorm ⊤ (prodDTildeMat n)⁻¹ ≤ ((n : ℝ) + 1) ^ 2 * (((n : ℝ) + 1) ^ 2 + 8) / 2304`. -/
theorem prodDTildeMat_inv_lpOpNorm_top_le {n : ℕ} (hn : 2 ≤ n) :
    Matrix.lpOpNorm ⊤ (prodDTildeMat n)⁻¹ ≤
      ((n : ℝ) + 1) ^ 2 * (((n : ℝ) + 1) ^ 2 + 8) / 2304 := by
  rw [prodDTildeMat_inv_eq]
  have hsub := Matrix.lpOpNorm_mul_le ⊤ (tridiagCMat n)⁻¹ (pentadiagBTildeMat n)⁻¹
  have hmul := mul_le_mul (tridiagCMat_inv_lpOpNorm_le n (p := ⊤) (by simp))
    (pentadiagBTildeMat_inv_lpOpNorm_le hn (p := ⊤) (by simp))
    (Matrix.lpOpNorm_nonneg ⊤ _) (by norm_num)
  linarith

private lemma mul_cornerUMat_zero_apply {n : ℕ} (hn : 2 ≤ n) (M : Matrix (Fin n) (Fin n) ℝ)
    (i : Fin n) : (M * cornerUMat n) i 0 = 4 * M i ⟨0, by omega⟩ - M i ⟨1, by omega⟩ := by
  let k₀ : Fin n := ⟨0, by omega⟩; let k₁ : Fin n := ⟨1, by omega⟩
  have h01 : k₀ ≠ k₁ := fun h ↦ by simpa [k₀, k₁] using congrArg Fin.val h
  rw [Matrix.mul_apply, ← Finset.sum_subset (s₁ := {k₀, k₁}) (Finset.subset_univ _)]
  · rw [Finset.sum_pair h01]; simp [cornerUMat_apply, k₀, k₁]; ring
  · intro k _ hk
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or, Fin.ext_iff, k₀, k₁] at hk
    simp [cornerUMat_apply, hk.1, hk.2]

private lemma mul_cornerUMat_one_eq_rev_zero {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsCentrosymmetric) (i : Fin n) :
    (M * cornerUMat n) i 1 = (M * cornerUMat n) i.rev 0 := by
  rw [Matrix.mul_apply, Matrix.mul_apply, ← Equiv.sum_comp Fin.revPerm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  change M i k.rev * cornerUMat n k.rev 1 = M i.rev k * cornerUMat n k 0
  rw [hM.apply i.rev k, Fin.rev_rev, cornerUMat_rev_one]

/-- Exact closed form of the first column of `(pentadiagBMat n)⁻¹ * cornerUMat n` for `2 ≤ n`. -/
theorem pentadiagBMat_inv_mul_cornerUMat_zero {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    ((pentadiagBMat n)⁻¹ * cornerUMat n) i 0 =
      ((i : ℝ) + 2) * ((n : ℝ) - (i : ℝ)) * ((n : ℝ) + 1 - (i : ℝ)) /
        (((n : ℝ) + 1) * ((n : ℝ) + 2)) := by
  have hden : 6 * ((n : ℝ) + 1) * ((n : ℝ) + 2) * ((n : ℝ) + 3) ≠ 0 := by positivity
  rw [mul_cornerUMat_zero_apply hn, pentadiagBMat_inv_apply, pentadiagBMat_inv_apply]
  by_cases hi0 : (i : ℕ) = 0
  · have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi0
    rw [hi_eq, bInvEntry_of_le le_rfl,
      bInvEntry_of_lt (show (⟨0, by omega⟩ : Fin n) < ⟨1, by omega⟩ by simp [Fin.lt_def])]
    simp only [Nat.cast_zero, Nat.cast_one]
    rw [div_mul_eq_mul_div, mul_div_assoc', div_mul_eq_mul_div, ← sub_div,
      div_eq_div_iff hden (by positivity)]; ring
  · rw [bInvEntry_of_le (by simp [Fin.le_def]), bInvEntry_of_le (by simp only [Fin.le_def]; omega)]
    simp only [Nat.cast_zero, Nat.cast_one]
    rw [div_mul_eq_mul_div, mul_div_assoc', div_mul_eq_mul_div, ← sub_div,
      div_eq_div_iff hden (by positivity)]; ring

/-- Exact closed form of the second column of `(pentadiagBMat n)⁻¹ * cornerUMat n` for `2 ≤ n`. -/
theorem pentadiagBMat_inv_mul_cornerUMat_one {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    ((pentadiagBMat n)⁻¹ * cornerUMat n) i 1 =
      ((n : ℝ) + 1 - (i : ℝ)) * ((i : ℝ) + 1) * ((i : ℝ) + 2) /
        (((n : ℝ) + 1) * ((n : ℝ) + 2)) := by
  rw [mul_cornerUMat_one_eq_rev_zero (pentadiagBMat_inv_isCentrosymmetric n) i,
    pentadiagBMat_inv_mul_cornerUMat_zero hn i.rev, cast_fin_rev]; ring

/-- Every entry of `(pentadiagBMat n)⁻¹ * cornerUMat n` is strictly positive when `2 ≤ n`. -/
theorem pentadiagBMat_inv_mul_cornerUMat_pos {n : ℕ} (hn : 2 ≤ n) (i : Fin n) (c : Fin 2) :
    0 < ((pentadiagBMat n)⁻¹ * cornerUMat n) i c := by
  have h0 : ∀ k : Fin n, 0 < ((pentadiagBMat n)⁻¹ * cornerUMat n) k 0 := fun k ↦ by
    have hk_lt : (k : ℝ) < (n : ℝ) := by exact_mod_cast k.isLt
    have hni : 0 < (n : ℝ) - (k : ℝ) := sub_pos.mpr hk_lt
    have hni1 : 0 < (n : ℝ) + 1 - (k : ℝ) := by linarith
    rw [pentadiagBMat_inv_mul_cornerUMat_zero hn k]; positivity
  fin_cases c
  · exact h0 i
  · change 0 < ((pentadiagBMat n)⁻¹ * cornerUMat n) i 1
    rw [mul_cornerUMat_one_eq_rev_zero (pentadiagBMat_inv_isCentrosymmetric n) i]; exact h0 i.rev

/-- Every entry of `(prodDMat n)⁻¹ * cornerUMat n` is strictly positive when `2 ≤ n`. -/
theorem prodDMat_inv_mul_cornerUMat_pos {n : ℕ} (hn : 2 ≤ n) (i : Fin n) (c : Fin 2) :
    0 < ((prodDMat n)⁻¹ * cornerUMat n) i c := by
  rw [prodDMat_inv_eq, Matrix.mul_assoc, Matrix.mul_apply]
  exact Finset.sum_pos (fun k _ ↦ mul_pos (tridiagCMat_inv_pos n i k)
    (pentadiagBMat_inv_mul_cornerUMat_pos hn k c)) ⟨i, Finset.mem_univ i⟩

/-- Exact closed form of column `0` of `(pentadiagBTildeMat n)⁻¹ * cornerUMat n` (`2 ≤ n`). -/
theorem pentadiagBTildeMat_inv_mul_cornerUMat_zero {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    ((pentadiagBTildeMat n)⁻¹ * cornerUMat n) i 0 =
      ((n : ℝ) - (i : ℝ)) * (2 + ((n : ℝ) - (i : ℝ)) * ((n : ℝ) + 3 + 2 * (i : ℝ))) /
        (((n : ℝ) + 1) * ((n : ℝ) ^ 2 + 2 * (n : ℝ) + 3)) := by
  have hden : 6 * ((n : ℝ) + 1) * ((n : ℝ) ^ 2 + 2 * (n : ℝ) + 3) ≠ 0 := by positivity
  rw [mul_cornerUMat_zero_apply hn, pentadiagBTildeMat_inv_apply hn,
    pentadiagBTildeMat_inv_apply hn]
  by_cases hi0 : (i : ℕ) = 0
  · have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi0
    rw [hi_eq, bTildeInvEntry_of_le le_rfl,
      bTildeInvEntry_of_lt (show (⟨0, by omega⟩ : Fin n) < ⟨1, by omega⟩ by simp [Fin.lt_def])]
    simp only [Nat.cast_zero, Nat.cast_one]
    rw [div_mul_eq_mul_div, mul_div_assoc', div_mul_eq_mul_div, ← sub_div,
      div_eq_div_iff hden (by positivity)]; ring
  · rw [bTildeInvEntry_of_le (by simp [Fin.le_def]),
      bTildeInvEntry_of_le (by simp only [Fin.le_def]; omega)]
    simp only [Nat.cast_zero, Nat.cast_one]
    rw [div_mul_eq_mul_div, mul_div_assoc', div_mul_eq_mul_div, ← sub_div,
      div_eq_div_iff hden (by positivity)]; ring

/-- Exact closed form of column `1` of `(pentadiagBTildeMat n)⁻¹ * cornerUMat n` (`2 ≤ n`). -/
theorem pentadiagBTildeMat_inv_mul_cornerUMat_one {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    ((pentadiagBTildeMat n)⁻¹ * cornerUMat n) i 1 =
      ((i : ℝ) + 1) * (2 + ((i : ℝ) + 1) * (3 * (n : ℝ) + 1 - 2 * (i : ℝ))) /
        (((n : ℝ) + 1) * ((n : ℝ) ^ 2 + 2 * (n : ℝ) + 3)) := by
  rw [mul_cornerUMat_one_eq_rev_zero (pentadiagBTildeMat_inv_isCentrosymmetric n) i,
    pentadiagBTildeMat_inv_mul_cornerUMat_zero hn i.rev, cast_fin_rev]; ring

/-- Every entry of `(pentadiagBTildeMat n)⁻¹ * cornerUMat n` is strictly positive when `2 ≤ n`. -/
theorem pentadiagBTildeMat_inv_mul_cornerUMat_pos {n : ℕ} (hn : 2 ≤ n) (i : Fin n) (c : Fin 2) :
    0 < ((pentadiagBTildeMat n)⁻¹ * cornerUMat n) i c := by
  have h0 : ∀ k : Fin n, 0 < ((pentadiagBTildeMat n)⁻¹ * cornerUMat n) k 0 := fun k ↦ by
    have hni : 0 < (n : ℝ) - (k : ℝ) := sub_pos.mpr (by exact_mod_cast k.isLt)
    rw [pentadiagBTildeMat_inv_mul_cornerUMat_zero hn k]; positivity
  fin_cases c
  · exact h0 i
  · change 0 < ((pentadiagBTildeMat n)⁻¹ * cornerUMat n) i 1
    rw [mul_cornerUMat_one_eq_rev_zero (pentadiagBTildeMat_inv_isCentrosymmetric n) i]
    exact h0 i.rev

/-- Every entry of `(prodDTildeMat n)⁻¹ * cornerUMat n` is strictly positive when `2 ≤ n`. -/
theorem prodDTildeMat_inv_mul_cornerUMat_pos {n : ℕ} (hn : 2 ≤ n) (i : Fin n) (c : Fin 2) :
    0 < ((prodDTildeMat n)⁻¹ * cornerUMat n) i c := by
  rw [prodDTildeMat_inv_eq, Matrix.mul_assoc, Matrix.mul_apply]
  exact Finset.sum_pos (fun k _ ↦ mul_pos (tridiagCMat_inv_pos n i k)
    (pentadiagBTildeMat_inv_mul_cornerUMat_pos hn k c)) ⟨i, Finset.mem_univ i⟩

/-- Closed-form evaluation of the last row `bInvEntry n ⟨n - 1, _⟩ j` for `1 ≤ n`. -/
theorem bInvEntry_last_apply {n : ℕ} (hn : 1 ≤ n) (j : Fin n) :
    bInvEntry n ⟨n - 1, by omega⟩ j = ((j : ℝ) + 1) * ((j : ℝ) + 2) * ((n : ℝ) - (j : ℝ)) /
      (((n : ℝ) + 2) * ((n : ℝ) + 3)) := by
  have hle : j ≤ ⟨n - 1, by omega⟩ := by simp only [Fin.le_def]; have := j.isLt; omega
  have hcast : (((⟨n - 1, by omega⟩ : Fin n) : ℕ) : ℝ) = (n : ℝ) - 1 := by
    dsimp only; rw [Nat.cast_sub hn, Nat.cast_one]
  rw [bInvEntry_of_le hle, hcast, div_mul_eq_mul_div,
    div_eq_div_iff (by positivity) (by positivity)]; ring

/-- Closed-form evaluation of the first row `bInvEntry n ⟨0, _⟩ j` for `1 ≤ n`. -/
theorem bInvEntry_first_apply {n : ℕ} (hn : 1 ≤ n) (j : Fin n) :
    bInvEntry n ⟨0, by omega⟩ j = ((n : ℝ) - (j : ℝ)) * ((n : ℝ) + 1 - (j : ℝ)) *
      ((j : ℝ) + 1) / (((n : ℝ) + 2) * ((n : ℝ) + 3)) := by
  rw [← bInvEntry_rev, show (⟨0, by omega⟩ : Fin n).rev = ⟨n - 1, by omega⟩ by ext; simp,
    bInvEntry_last_apply hn j.rev, cast_fin_rev]; ring

/-- Closed-form evaluation of the last row `bTildeInvEntry n ⟨n - 1, _⟩ j` for `2 ≤ n`. -/
theorem bTildeInvEntry_last_apply {n : ℕ} (hn : 2 ≤ n) (j : Fin n) :
    bTildeInvEntry n ⟨n - 1, by omega⟩ j = ((j : ℝ) + 1) * ((n : ℝ) - (j : ℝ)) *
      (1 + ((n : ℝ) + 1) * ((j : ℝ) + 1)) /
      (2 * ((n : ℝ) + 1) * ((n : ℝ) ^ 2 + 2 * (n : ℝ) + 3)) := by
  have hle : j ≤ ⟨n - 1, by omega⟩ := by simp only [Fin.le_def]; have := j.isLt; omega
  have hcast : (((⟨n - 1, by omega⟩ : Fin n) : ℕ) : ℝ) = (n : ℝ) - 1 := by
    dsimp only; rw [Nat.cast_sub (by omega), Nat.cast_one]
  rw [bTildeInvEntry_of_le hle, hcast, div_mul_eq_mul_div,
    div_eq_div_iff (by positivity) (by positivity)]; ring

/-- Closed-form evaluation of the first row `bTildeInvEntry n ⟨0, _⟩ j` for `2 ≤ n`. -/
theorem bTildeInvEntry_first_apply {n : ℕ} (hn : 2 ≤ n) (j : Fin n) :
    bTildeInvEntry n ⟨0, by omega⟩ j = ((n : ℝ) - (j : ℝ)) * ((j : ℝ) + 1) *
      (1 + ((n : ℝ) + 1) * ((n : ℝ) - (j : ℝ))) /
      (2 * ((n : ℝ) + 1) * ((n : ℝ) ^ 2 + 2 * (n : ℝ) + 3)) := by
  rw [← bTildeInvEntry_rev, show (⟨0, by omega⟩ : Fin n).rev = ⟨n - 1, by omega⟩ by ext; simp,
    bTildeInvEntry_last_apply hn j.rev, cast_fin_rev]; ring

/-- Symmetric boundary-column sum `b̃⁻¹_{k, 0} + b̃⁻¹_{k.rev, 0}` for `2 ≤ n`. -/
noncomputable def bTildeColSumOne {n : ℕ} (hn : 2 ≤ n) (k : Fin n) : ℝ :=
  (pentadiagBTildeMat n)⁻¹ k ⟨0, by omega⟩ + (pentadiagBTildeMat n)⁻¹ k.rev ⟨0, by omega⟩

/-- Definitional expansion of `SevenDiagToeplitz.bTildeColSumOne`. -/
theorem bTildeColSumOne_def {n : ℕ} (hn : 2 ≤ n) (k : Fin n) : bTildeColSumOne hn k =
    (pentadiagBTildeMat n)⁻¹ k ⟨0, by omega⟩ + (pentadiagBTildeMat n)⁻¹ k.rev ⟨0, by omega⟩ := rfl

/-- Symmetric second-column sum `b̃⁻¹_{k, 1} + b̃⁻¹_{k.rev, 1}` for `2 ≤ n`. -/
noncomputable def bTildeColSumTwo {n : ℕ} (hn : 2 ≤ n) (k : Fin n) : ℝ :=
  (pentadiagBTildeMat n)⁻¹ k ⟨1, by omega⟩ + (pentadiagBTildeMat n)⁻¹ k.rev ⟨1, by omega⟩

/-- Definitional expansion of `SevenDiagToeplitz.bTildeColSumTwo`. -/
theorem bTildeColSumTwo_def {n : ℕ} (hn : 2 ≤ n) (k : Fin n) : bTildeColSumTwo hn k =
    (pentadiagBTildeMat n)⁻¹ k ⟨1, by omega⟩ + (pentadiagBTildeMat n)⁻¹ k.rev ⟨1, by omega⟩ := rfl

/-- Exact quadratic closed form of `bTildeColSumOne hn k` for `2 ≤ n`. -/
theorem bTildeColSumOne_eq {n : ℕ} (hn : 2 ≤ n) (k : Fin n) :
    bTildeColSumOne hn k =
      (-(((k : ℝ) + 1) ^ 2) + ((n : ℝ) + 1) * ((k : ℝ) + 1)) / (2 * ((n : ℝ) + 1)) := by
  rw [bTildeColSumOne_def, pentadiagBTildeMat_inv_apply hn, pentadiagBTildeMat_inv_apply hn,
    bTildeInvEntry_symm k _, bTildeInvEntry_symm k.rev _, bTildeInvEntry_first_apply hn k,
    bTildeInvEntry_first_apply hn k.rev, cast_fin_rev, ← add_div,
    div_eq_div_iff (by positivity) (by positivity)]; ring

/-- Exact linear combination `4 * bTildeColSumOne hn k - bTildeColSumTwo hn k = 1` (`2 ≤ n`). -/
theorem four_mul_bTildeColSumOne_sub_bTildeColSumTwo {n : ℕ} (hn : 2 ≤ n) (k : Fin n) :
    4 * bTildeColSumOne hn k - bTildeColSumTwo hn k = 1 := by
  have hcomb : 4 * bTildeColSumOne hn k - bTildeColSumTwo hn k =
      ((pentadiagBTildeMat n)⁻¹ * cornerUMat n) k 0 +
        ((pentadiagBTildeMat n)⁻¹ * cornerUMat n) k 1 := by
    rw [mul_cornerUMat_one_eq_rev_zero (pentadiagBTildeMat_inv_isCentrosymmetric n) k,
      mul_cornerUMat_zero_apply hn, mul_cornerUMat_zero_apply hn, bTildeColSumOne_def,
      bTildeColSumTwo_def]; ring
  rw [hcomb, pentadiagBTildeMat_inv_mul_cornerUMat_zero hn k,
    pentadiagBTildeMat_inv_mul_cornerUMat_one hn k, ← add_div, div_eq_iff (by positivity)]; ring

/-- Exact quadratic closed form of `bTildeColSumTwo hn k` for `2 ≤ n`. -/
theorem bTildeColSumTwo_eq {n : ℕ} (hn : 2 ≤ n) (k : Fin n) :
    bTildeColSumTwo hn k = (-2 * (((k : ℝ) + 1) ^ 2) +
      2 * ((n : ℝ) + 1) * ((k : ℝ) + 1) - ((n : ℝ) + 1)) / ((n : ℝ) + 1) := by
  have hd2 : 2 * ((n : ℝ) + 1) ≠ 0 := by positivity
  have hrel : bTildeColSumTwo hn k = 4 * bTildeColSumOne hn k - 1 := by
    linarith [four_mul_bTildeColSumOne_sub_bTildeColSumTwo hn k]
  rw [hrel, bTildeColSumOne_eq hn k, eq_div_iff (by positivity), sub_mul, mul_div_assoc',
    div_mul_eq_mul_div]
  have hdiv : 4 * (-(((k : ℝ) + 1) ^ 2) + ((n : ℝ) + 1) * ((k : ℝ) + 1)) * ((n : ℝ) + 1) /
      (2 * ((n : ℝ) + 1)) =
      2 * (-(((k : ℝ) + 1) ^ 2) + ((n : ℝ) + 1) * ((k : ℝ) + 1)) := by
    rw [div_eq_iff hd2]; ring
  rw [hdiv]; ring

private lemma bInvEntry_le_sq_mul_last {n : ℕ} (hn : 1 ≤ n) (k j : Fin n) :
    bInvEntry n k j ≤ ((n - (k : ℕ) : ℕ) : ℝ) ^ 2 * bInvEntry n ⟨n - 1, by omega⟩ j := by
  have hk_lt := k.isLt; have hj_lt := j.isLt
  rw [Nat.cast_sub hk_lt.le, bInvEntry_last_apply hn j]
  have hd2 : ((n : ℝ) + 2) * ((n : ℝ) + 3) ≠ 0 := by positivity
  have hrhs : ((n : ℝ) - (k : ℝ)) ^ 2 *
      (((j : ℝ) + 1) * ((j : ℝ) + 2) * ((n : ℝ) - (j : ℝ)) / (((n : ℝ) + 2) * ((n : ℝ) + 3))) *
      (6 * ((n : ℝ) + 1) * ((n : ℝ) + 2) * ((n : ℝ) + 3)) =
      6 * ((n : ℝ) + 1) * ((n : ℝ) - (k : ℝ)) ^ 2 * ((j : ℝ) + 1) * ((j : ℝ) + 2) *
        ((n : ℝ) - (j : ℝ)) := by
    rw [← mul_div_assoc, div_mul_eq_mul_div, div_eq_iff hd2]; ring
  by_cases hjk : j ≤ k
  · rw [bInvEntry_of_le hjk, div_mul_eq_mul_div, div_le_iff₀ (by positivity), hrhs]
    let u : ℝ := (j : ℝ); let a : ℝ := (k : ℝ) - (j : ℝ); let b : ℝ := (n : ℝ) - 1 - (k : ℝ)
    have hu : 0 ≤ u := Nat.cast_nonneg j
    have ha : 0 ≤ a := sub_nonneg.mpr (by exact_mod_cast hjk)
    have hk1 : (k : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hk_lt
    have hb : 0 ≤ b := by dsimp [b]; linarith
    exact le_of_sub_nonneg <| (by positivity : 0 ≤ (b + 1) * (u + 1) * (u + 2) * b *
      (6 * b ^ 2 + (4 * u + 9 * a + 21) * b +
        (3 * u * a + 5 * u + 3 * a ^ 2 + 15 * a + 18))).trans_eq (by dsimp [u, a, b]; ring)
  · have hkj : k < j := lt_of_not_ge hjk
    rw [bInvEntry_of_lt hkj, div_mul_eq_mul_div, div_le_iff₀ (by positivity), hrhs]
    let c : ℝ := (k : ℝ); let a : ℝ := (j : ℝ) - (k : ℝ); let b : ℝ := (n : ℝ) - 1 - (j : ℝ)
    have hc_nn : 0 ≤ c := Nat.cast_nonneg k
    have ha : 0 ≤ a := sub_nonneg.mpr (by exact_mod_cast hkj.le)
    have hj1 : (j : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hj_lt
    have hb : 0 ≤ b := by dsimp [b]; linarith
    let mid : ℝ := ((b + 1) * (c + 1) * (c + 2)) * (6 * (b + 1) * (c + a + b + 2) * (a + b + 1))
    refine le_trans (b := mid) (le_of_sub_nonneg ?_) (le_of_sub_nonneg ?_)
    · exact (by positivity : 0 ≤ (b + 1) * (c + 1) * (c + 2) * b *
        (6 * b ^ 2 + (4 * c + 9 * a + 21) * b +
          (3 * c * a + 5 * c + 3 * a ^ 2 + 15 * a + 18))).trans_eq (by dsimp [mid, c, a, b]; ring)
    · have hprod : (b + 1) * ((c + 1) * (c + 2)) ≤ (a + b + 1) * ((c + a + 1) * (c + a + 2)) :=
        mul_le_mul (by linarith)
          (mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity))
          (by positivity) (by positivity)
      have hmul := mul_le_mul_of_nonneg_left hprod
        (by positivity : 0 ≤ 6 * (b + 1) * (a + b + 1) * (c + a + b + 2))
      exact (sub_nonneg.mpr hmul).trans_eq (by dsimp [mid, c, a, b]; ring)

private lemma bTildeInvEntry_le_sq_mul_last {n : ℕ} (hn : 2 ≤ n) (k j : Fin n) :
    bTildeInvEntry n k j ≤ ((n - (k : ℕ) : ℕ) : ℝ) ^ 2 * bTildeInvEntry n ⟨n - 1, by omega⟩ j := by
  have hk_lt := k.isLt; have hj_lt := j.isLt
  rw [Nat.cast_sub hk_lt.le, bTildeInvEntry_last_apply hn j]
  have hd2 : 2 * ((n : ℝ) + 1) * ((n : ℝ) ^ 2 + 2 * (n : ℝ) + 3) ≠ 0 := by positivity
  have hrhs : ((n : ℝ) - (k : ℝ)) ^ 2 *
      (((j : ℝ) + 1) * ((n : ℝ) - (j : ℝ)) * (1 + ((n : ℝ) + 1) * ((j : ℝ) + 1)) /
        (2 * ((n : ℝ) + 1) * ((n : ℝ) ^ 2 + 2 * (n : ℝ) + 3))) *
      (6 * ((n : ℝ) + 1) * ((n : ℝ) ^ 2 + 2 * (n : ℝ) + 3)) =
      3 * ((n : ℝ) - (k : ℝ)) ^ 2 * ((j : ℝ) + 1) * ((n : ℝ) - (j : ℝ)) *
        (1 + ((n : ℝ) + 1) * ((j : ℝ) + 1)) := by
    rw [← mul_div_assoc, div_mul_eq_mul_div, div_eq_iff hd2]; ring
  by_cases hjk : j ≤ k
  · rw [bTildeInvEntry_of_le hjk, div_mul_eq_mul_div, div_le_iff₀ (by positivity), hrhs]
    let u : ℝ := (j : ℝ); let a : ℝ := (k : ℝ) - (j : ℝ); let b : ℝ := (n : ℝ) - 1 - (k : ℝ)
    have hu : 0 ≤ u := Nat.cast_nonneg j
    have ha : 0 ≤ a := sub_nonneg.mpr (by exact_mod_cast hjk)
    have hk1 : (k : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hk_lt
    have hb : 0 ≤ b := by dsimp [b]; linarith
    exact le_of_sub_nonneg <| (by positivity : 0 ≤ (b + 1) * (u + 1) * b *
      (3 * (u + 1) * b ^ 2 + (u ^ 2 + (3 * a + 11) * u + (3 * a + 12)) * b +
        (2 * u ^ 2 + (6 * a + 10) * u + (6 * a + 12)))).trans_eq (by dsimp [u, a, b]; ring)
  · have hkj : k < j := lt_of_not_ge hjk
    rw [bTildeInvEntry_of_lt hkj, div_mul_eq_mul_div, div_le_iff₀ (by positivity), hrhs]
    let c : ℝ := (k : ℝ); let a : ℝ := (j : ℝ) - (k : ℝ); let b : ℝ := (n : ℝ) - 1 - (j : ℝ)
    have hc_nn : 0 ≤ c := Nat.cast_nonneg k
    have ha : 0 ≤ a := sub_nonneg.mpr (by exact_mod_cast hkj.le)
    have hj1 : (j : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hj_lt
    have hb : 0 ≤ b := by dsimp [b]; linarith
    let mid : ℝ :=
      ((b + 1) * (c + 1)) * (3 * (b + 1) * (a + b + 1) * (1 + (c + a + b + 2) * (c + 1)))
    refine le_trans (b := mid) (le_of_sub_nonneg ?_) (le_of_sub_nonneg ?_)
    · exact (by positivity : 0 ≤ (b + 1) * (c + 1) * b *
        (3 * (c + 1) * b ^ 2 + (c ^ 2 + (3 * a + 11) * c + (3 * a + 12)) * b +
          (2 * c ^ 2 + (6 * a + 10) * c + (6 * a + 12)))).trans_eq (by dsimp [mid, c, a, b]; ring)
    · have hprod : (c + 1) * ((b + 1) * (1 + (c + a + b + 2) * (c + 1))) ≤
          (c + a + 1) * ((a + b + 1) * (1 + (c + a + b + 2) * (c + a + 1))) := by
        refine mul_le_mul (by linarith) (mul_le_mul (by linarith) ?_ (by positivity)
          (by positivity)) (by positivity) (by positivity)
        linarith [mul_le_mul_of_nonneg_left (show c + 1 ≤ c + a + 1 by linarith)
          (by positivity : 0 ≤ c + a + b + 2)]
      have hmul := mul_le_mul_of_nonneg_left hprod (by positivity : 0 ≤ 3 * (b + 1) * (a + b + 1))
      exact (sub_nonneg.mpr hmul).trans_eq (by dsimp [mid, c, a, b]; ring)

private lemma sum_sq_succ_mul_one_seventh_pow_lt (n : ℕ) :
    (∑ m ∈ Finset.range n, (((m + 1 : ℕ) : ℝ) ^ 2) * (1 / 7 : ℝ) ^ (m + 1)) < 7 / 27 := by
  have hexact : ∀ d : ℕ, (∑ m ∈ Finset.range d, (((m + 1 : ℕ) : ℝ) ^ 2) * (1 / 7 : ℝ) ^ (m + 1)) =
      7 / 27 - (9 * (d : ℝ) ^ 2 + 21 * (d : ℝ) + 14) / (54 * (7 : ℝ) ^ d) := fun d ↦ by
    induction d with
    | zero => norm_num
    | succ m ih =>
      rw [Finset.sum_range_succ, ih, one_div_pow, mul_one_div]
      have hstep : (((m + 1 : ℕ) : ℝ) ^ 2) / (7 : ℝ) ^ (m + 1) =
          (9 * (m : ℝ) ^ 2 + 21 * (m : ℝ) + 14) / (54 * (7 : ℝ) ^ m) -
            (9 * ((m + 1 : ℕ) : ℝ) ^ 2 + 21 * ((m + 1 : ℕ) : ℝ) + 14) /
              (54 * (7 : ℝ) ^ (m + 1)) := by
        rw [div_sub_div _ _ (by positivity) (by positivity),
          div_eq_div_iff (by positivity) (by positivity), pow_succ]
        push_cast; ring
      linarith
  rw [hexact n]
  linarith [show 0 < (9 * (n : ℝ) ^ 2 + 21 * (n : ℝ) + 14) / (54 * (7 : ℝ) ^ n) by positivity]

private lemma sum_tridiagCMat_inv_last_mul_lt {n : ℕ} (hn : 1 ≤ n) {v : Fin n → ℝ}
    (hv_nonneg : ∀ k, 0 ≤ v k) (hv_pos : 0 < v ⟨n - 1, by omega⟩)
    (hv_le : ∀ k : Fin n, v k ≤ ((n - (k : ℕ) : ℕ) : ℝ) ^ 2 * v ⟨n - 1, by omega⟩) :
    (∑ k : Fin n, (tridiagCMat n)⁻¹ ⟨n - 1, by omega⟩ k * v k) <
      (7 / 27 : ℝ) * v ⟨n - 1, by omega⟩ := by
  let i_last : Fin n := ⟨n - 1, by omega⟩
  have hterm_le : ∀ k : Fin n, (tridiagCMat n)⁻¹ i_last k * v k ≤
      ((((k.rev : ℕ) + 1 : ℕ) : ℝ) ^ 2 * (1 / 7 : ℝ) ^ ((k.rev : ℕ) + 1)) * v i_last := fun k ↦ by
    have hkle : k ≤ i_last := by simp only [Fin.le_def, i_last]; have := k.isLt; omega
    have hC : (tridiagCMat n)⁻¹ i_last k = gamma ((k : ℤ) + 1) / gamma ((n : ℤ) + 1) := by
      rw [tridiagCMat_inv_apply_of_ge hkle,
        show (n : ℤ) - (i_last : ℤ) = 1 by dsimp [i_last]; omega, gamma_one, mul_one]
    have hrev_add : ((k : ℕ) + 1) + ((k.rev : ℕ) + 1) = n + 1 := by have := Fin.val_rev k; omega
    have hexp := seven_pow_mul_gamma_le ((k : ℕ) + 1) ((k.rev : ℕ) + 1) (by omega)
    rw [hrev_add, Nat.cast_add, Nat.cast_one] at hexp
    have hC_le : (tridiagCMat n)⁻¹ i_last k ≤ (1 / 7 : ℝ) ^ ((k.rev : ℕ) + 1) := by
      rw [hC, one_div_pow, div_le_div_iff₀ (gamma_pos_of_pos (by omega)) (by positivity), one_mul]
      simpa [Nat.cast_add, Nat.cast_one, mul_comm] using hexp
    have hnk : n - (k : ℕ) = (k.rev : ℕ) + 1 := by have := Fin.val_rev k; omega
    calc (tridiagCMat n)⁻¹ i_last k * v k ≤
          (1 / 7 : ℝ) ^ ((k.rev : ℕ) + 1) * ((((k.rev : ℕ) + 1 : ℕ) : ℝ) ^ 2 * v i_last) :=
        mul_le_mul hC_le (by simpa [hnk] using hv_le k) (hv_nonneg k) (by positivity)
      _ = ((((k.rev : ℕ) + 1 : ℕ) : ℝ) ^ 2 * (1 / 7 : ℝ) ^ ((k.rev : ℕ) + 1)) * v i_last := by ring
  let F : ℕ → ℝ := fun m ↦ (((m + 1 : ℕ) : ℝ) ^ 2) * (1 / 7 : ℝ) ^ (m + 1)
  have hsum_eq : (∑ k : Fin n, F (k.rev : ℕ)) = ∑ m ∈ Finset.range n, F m := by
    rw [← Equiv.sum_comp Fin.revPerm]
    refine (Finset.sum_congr rfl fun k _ ↦ ?_).trans (Fin.sum_univ_eq_sum_range F n)
    change F (k.rev.rev : ℕ) = F (k : ℕ); rw [Fin.rev_rev]
  calc (∑ k : Fin n, (tridiagCMat n)⁻¹ i_last k * v k) ≤
        ∑ k : Fin n, F (k.rev : ℕ) * v i_last := Finset.sum_le_sum fun k _ ↦ hterm_le k
    _ = (∑ m ∈ Finset.range n, F m) * v i_last := by rw [← Finset.sum_mul, hsum_eq]
    _ < (7 / 27 : ℝ) * v i_last :=
      mul_lt_mul_of_pos_right (sum_sq_succ_mul_one_seventh_pow_lt n) hv_pos

/-- Strict comparison `(prodDMat n)⁻¹ ⟨n - 1, _⟩ j < (7 / 27) * bInvEntry n ⟨n - 1, _⟩ j` for the
last row of `D_n⁻¹` (`1 ≤ n`). -/
theorem prodDMat_inv_last_lt {n : ℕ} (hn : 1 ≤ n) (j : Fin n) :
    (prodDMat n)⁻¹ ⟨n - 1, by omega⟩ j < (7 / 27 : ℝ) * bInvEntry n ⟨n - 1, by omega⟩ j := by
  rw [prodDMat_inv_eq, Matrix.mul_apply]; simp_rw [pentadiagBMat_inv_apply]
  exact sum_tridiagCMat_inv_last_mul_lt hn (fun k ↦ (bInvEntry_pos k j).le)
    (bInvEntry_pos _ j) (fun k ↦ bInvEntry_le_sq_mul_last hn k j)

/-- Strict comparison `(prodDMat n)⁻¹ ⟨0, _⟩ j < (7 / 27) * bInvEntry n ⟨0, _⟩ j` for the first row
of `D_n⁻¹` (`1 ≤ n`). -/
theorem prodDMat_inv_first_lt {n : ℕ} (hn : 1 ≤ n) (j : Fin n) :
    (prodDMat n)⁻¹ ⟨0, by omega⟩ j < (7 / 27 : ℝ) * bInvEntry n ⟨0, by omega⟩ j := by
  rw [(prodDMat_inv_isCentrosymmetric n).apply ⟨0, by omega⟩ j,
    ← bInvEntry_rev ⟨0, by omega⟩ j,
    show (⟨0, by omega⟩ : Fin n).rev = ⟨n - 1, by omega⟩ by ext; simp]
  exact prodDMat_inv_last_lt hn j.rev

/-- Strict comparison `(prodDTildeMat n)⁻¹ ⟨n - 1, _⟩ j < (7 / 27) * bTildeInvEntry n ⟨n - 1, _⟩ j`
for the last row of `D̃_n⁻¹` (`2 ≤ n`). -/
theorem prodDTildeMat_inv_last_lt {n : ℕ} (hn : 2 ≤ n) (j : Fin n) :
    (prodDTildeMat n)⁻¹ ⟨n - 1, by omega⟩ j <
      (7 / 27 : ℝ) * bTildeInvEntry n ⟨n - 1, by omega⟩ j := by
  rw [prodDTildeMat_inv_eq, Matrix.mul_apply]; simp_rw [pentadiagBTildeMat_inv_apply hn]
  exact sum_tridiagCMat_inv_last_mul_lt (by omega) (fun k ↦ (bTildeInvEntry_pos k j).le)
    (bTildeInvEntry_pos _ j) (fun k ↦ bTildeInvEntry_le_sq_mul_last hn k j)

/-- Strict comparison `(prodDTildeMat n)⁻¹ ⟨0, _⟩ j < (7 / 27) * bTildeInvEntry n ⟨0, _⟩ j` for the
first row of `D̃_n⁻¹` (`2 ≤ n`). -/
theorem prodDTildeMat_inv_first_lt {n : ℕ} (hn : 2 ≤ n) (j : Fin n) :
    (prodDTildeMat n)⁻¹ ⟨0, by omega⟩ j <
      (7 / 27 : ℝ) * bTildeInvEntry n ⟨0, by omega⟩ j := by
  rw [(prodDTildeMat_inv_isCentrosymmetric n).apply ⟨0, by omega⟩ j,
    ← bTildeInvEntry_rev ⟨0, by omega⟩ j,
    show (⟨0, by omega⟩ : Fin n).rev = ⟨n - 1, by omega⟩ by ext; simp]
  exact prodDTildeMat_inv_last_lt hn j.rev

end ProductAndCornerBounds

end Papers.arxiv_2103_09868.SevenDiagToeplitz
