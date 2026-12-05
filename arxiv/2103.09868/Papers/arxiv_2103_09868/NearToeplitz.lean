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
# Near-Toeplitz Seven-Diagonal Explicit Inverses and Positive Definiteness

Explicit Sherman–Morrison inverse, capacitance matrix properties, symmetric positive definiteness,
and entrywise inverse positivity for the clamped-beam near-Toeplitz seven-diagonal matrix
`Ã_n = nearToeplitzSevenDiagMat n` (`a₀ = 68`, `a₁ = -40`).

## Main declarations

- `SevenDiagToeplitz.dTildeMu`, `dTildeNu0`–`dTildeNu3`, `dTildeLastEntry`,
  `prodDTildeMat_inv_last_eq`, `prodDTildeMat_inv_first_eq`.
- `SevenDiagToeplitz.capMTildeMat_zero_zero_eq_dTilde`, `capMTildeMat_zero_one_eq_dTilde`,
  `capMTildeMat_zero_zero_eq`, `capMTildeMat_zero_one_eq`, `capMTildeMat_pos`,
  `one_lt_capMTildeMat_sub`, `isStrictlyRowDiagDominant_capMTildeMat`, `capMTildeMat_add_eq`,
  `five_fourths_le_capMTildeMat_add`, `capMTildeMat_seven_add_ne_literal`, `det_capMTildeMat_pos`,
  `isUnit_capMTildeMat`.
- `SevenDiagToeplitz.nearToeplitzSevenDiagMat_det_eq`, `nearToeplitzSevenDiagMat_inv_eq_woodbury`,
  `nearToeplitzSevenDiagMat_inv_apply`, `posDef_nearToeplitzSevenDiagMat`,
  `isUnit_nearToeplitzSevenDiagMat`, `det_nearToeplitzSevenDiagMat_pos`,
  `nearToeplitzSevenDiagMat_inv_isSymm`, `nearToeplitzSevenDiagMat_inv_isCentrosymmetric`,
  `nearToeplitzSevenDiagMat_inv_pos`.

## Source correspondence

`seven_diag_man.tex` (`arXiv:2103.09868v1`), Section 4.1
(`\label{sec:Toeplitznear}`): `\label{eq:mt11}`–`\label{eq:mt12}`, `\label{lem:mtspd}`,
`\label{Antilde_spd}`, and lines 730–902, 938–947, 1079–1083.

## Formalization notes

Line 1079 in Section 4.2 of `arXiv:2103.09868v1` prints an unsimplified numerator for
`m̃₁₁ + m̃₁₂` (`capMTildeMat_seven_add_ne_literal`).
-/

@[expose] public section

namespace Papers.arxiv_2103_09868.SevenDiagToeplitz

open scoped Matrix Real

/-! ### 1. Closed-form last and first rows of `(prodDTildeMat n)⁻¹` -/

section ProdDTildeRow

/-- Normalization factor `μ` for the last row of `(prodDTildeMat n)⁻¹`. -/
noncomputable def dTildeMu (n : ℕ) : ℝ :=
  1 / (36 * gamma ((n : ℤ) + 1) * ((n : ℝ) + 1) * ((n : ℝ) ^ 2 + 2 * (n : ℝ) + 3))

/-- Definitional expansion of `SevenDiagToeplitz.dTildeMu`. -/
theorem dTildeMu_def (n : ℕ) : dTildeMu n =
    1 / (36 * gamma ((n : ℤ) + 1) * ((n : ℝ) + 1) * ((n : ℝ) ^ 2 + 2 * (n : ℝ) + 3)) := rfl

/-- Coefficient `ν₀` multiplying `gamma ((j : ℤ) + 1)` in `dTildeLastEntry`. -/
def dTildeNu0 (n : ℕ) : ℝ := (n : ℝ) ^ 3 + 3 * (n : ℝ) ^ 2 + 5 * (n : ℝ) + 3

/-- Definitional expansion of `SevenDiagToeplitz.dTildeNu0`. -/
theorem dTildeNu0_def (n : ℕ) :
    dTildeNu0 n = (n : ℝ) ^ 3 + 3 * (n : ℝ) ^ 2 + 5 * (n : ℝ) + 3 := rfl

/-- Coefficient `ν₁` multiplying `(j : ℝ) + 1` in `dTildeLastEntry`. -/
noncomputable def dTildeNu1 (n : ℕ) : ℝ :=
  2 * (2 * (n : ℝ) + 1) * gamma ((n : ℤ) + 1) - ((n : ℝ) + 1) * gamma n -
    ((n : ℝ) ^ 3 + 3 * (n : ℝ) ^ 2 + 4 * (n : ℝ) + 2)

/-- Definitional expansion of `SevenDiagToeplitz.dTildeNu1`. -/
theorem dTildeNu1_def (n : ℕ) : dTildeNu1 n =
    2 * (2 * (n : ℝ) + 1) * gamma ((n : ℤ) + 1) - ((n : ℝ) + 1) * gamma n -
      ((n : ℝ) ^ 3 + 3 * (n : ℝ) ^ 2 + 4 * (n : ℝ) + 2) := rfl

/-- Coefficient `ν₂` multiplying `((j : ℝ) + 1) ^ 2` in `dTildeLastEntry`. -/
noncomputable def dTildeNu2 (n : ℕ) : ℝ :=
  (4 * (n : ℝ) ^ 2 + 5 * (n : ℝ) - 3) * gamma ((n : ℤ) + 1) -
    (n : ℝ) * ((n : ℝ) + 2) * gamma n + 2 * (n : ℝ) ^ 2 + 4 * (n : ℝ) + 3

/-- Definitional expansion of `SevenDiagToeplitz.dTildeNu2`. -/
theorem dTildeNu2_def (n : ℕ) : dTildeNu2 n =
    (4 * (n : ℝ) ^ 2 + 5 * (n : ℝ) - 3) * gamma ((n : ℤ) + 1) -
      (n : ℝ) * ((n : ℝ) + 2) * gamma n + 2 * (n : ℝ) ^ 2 + 4 * (n : ℝ) + 3 := rfl

/-- Coefficient `ν₃` multiplying `((j : ℝ) + 1) ^ 3` in `dTildeLastEntry`. -/
noncomputable def dTildeNu3 (n : ℕ) : ℝ :=
  -2 * (2 * (n : ℝ) + 1) * gamma ((n : ℤ) + 1) + ((n : ℝ) + 1) * gamma n - ((n : ℝ) + 1)

/-- Definitional expansion of `SevenDiagToeplitz.dTildeNu3`. -/
theorem dTildeNu3_def (n : ℕ) : dTildeNu3 n =
    -2 * (2 * (n : ℝ) + 1) * gamma ((n : ℤ) + 1) + ((n : ℝ) + 1) * gamma n - ((n : ℝ) + 1) := rfl

/-- Closed-form entry `j` of the last row of `(prodDTildeMat n)⁻¹`. -/
noncomputable def dTildeLastEntry (n : ℕ) (j : Fin n) : ℝ :=
  dTildeMu n * (dTildeNu3 n * ((j : ℝ) + 1) ^ 3 + dTildeNu2 n * ((j : ℝ) + 1) ^ 2 +
    dTildeNu1 n * ((j : ℝ) + 1) + dTildeNu0 n * gamma ((j : ℤ) + 1))

/-- Definitional expansion of `SevenDiagToeplitz.dTildeLastEntry`. -/
theorem dTildeLastEntry_def (n : ℕ) (j : Fin n) : dTildeLastEntry n j =
    dTildeMu n * (dTildeNu3 n * ((j : ℝ) + 1) ^ 3 + dTildeNu2 n * ((j : ℝ) + 1) ^ 2 +
      dTildeNu1 n * ((j : ℝ) + 1) + dTildeNu0 n * gamma ((j : ℤ) + 1)) := rfl

private lemma dTildeDen_ne_zero (n : ℕ) :
    gamma ((n : ℤ) + 1) * ((n : ℝ) + 1) * ((n : ℝ) ^ 2 + 2 * (n : ℝ) + 3) ≠ 0 :=
  mul_ne_zero (mul_ne_zero (gamma_pos_of_pos (by omega)).ne' (by positivity)) (by positivity)

private lemma sum_fin_ite_int_eq_local {n : ℕ} (f : Fin n → ℝ) (t : ℤ) (d : ℝ)
    (hin : ∀ k : Fin n, (k : ℤ) = t → f k = d) (hout : (t < 0 ∨ (n : ℤ) ≤ t) → d = 0) :
    (∑ k : Fin n, if (k : ℤ) = t then f k else 0) = d := by
  by_cases ht : 0 ≤ t ∧ t < (n : ℤ)
  · let k₀ : Fin n := ⟨t.toNat, by omega⟩
    have heq : ∀ k : Fin n, ((k : ℤ) = t) ↔ k = k₀ := fun k ↦ by simp [Fin.ext_iff, k₀]; omega
    simp [heq, hin k₀ (by dsimp [k₀]; omega)]
  · rw [hout (by omega)]; exact Finset.sum_eq_zero fun k _ ↦ by
      have := k.isLt; simp [show (k : ℤ) ≠ t by omega]

private lemma pentadiagBTildeMat_mulVec_of_stencil {n : ℕ} (hn : 2 ≤ n) {w : Fin n → ℝ}
    {W : ℤ → ℝ} (hW0 : W 0 = 0) (hWm1 : W (-1) = W 1) (hWn1 : W ((n : ℤ) + 1) = 0)
    (hWn2 : W ((n : ℤ) + 2) = W n) (hw : ∀ k : Fin n, w k = W ((k : ℤ) + 1)) (i : Fin n) :
    (pentadiagBTildeMat n *ᵥ w) i = W ((i : ℤ) - 1) - 4 * W (i : ℤ) + 6 * W ((i : ℤ) + 1) -
      4 * W ((i : ℤ) + 2) + W ((i : ℤ) + 3) := by
  have hi_lt := i.isLt; rw [Matrix.mulVec, dotProduct]
  have hterm : ∀ k : Fin n, pentadiagBTildeMat n i k * w k =
      (if (k : ℤ) = (i : ℤ) - 2 then w k else 0) +
        ((if (k : ℤ) = (i : ℤ) - 1 then -4 * w k else 0) +
          ((if k = i then (if (i : ℕ) = 0 ∨ (i : ℕ) + 1 = n then 7 * w k else 6 * w k) else 0) +
            ((if (k : ℤ) = (i : ℤ) + 1 then -4 * w k else 0) +
              (if (k : ℤ) = (i : ℤ) + 2 then w k else 0)))) := fun k ↦ by
    rw [pentadiagBTildeMat_apply]; simp only [Fin.ext_iff,
      show (((i : ℤ) - (k : ℤ)).natAbs = 1) ↔
        ((k : ℤ) = (i : ℤ) - 1 ∨ (k : ℤ) = (i : ℤ) + 1) by omega,
      show (((i : ℤ) - (k : ℤ)).natAbs = 2) ↔
        ((k : ℤ) = (i : ℤ) - 2 ∨ (k : ℤ) = (i : ℤ) + 2) by omega]
    split_ifs <;> first | (exfalso; omega) | ring
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq']
  have hs0 : (if i ∈ Finset.univ then
      if (i : ℕ) = 0 ∨ (i : ℕ) + 1 = n then 7 * w i else 6 * w i else 0) =
      6 * W ((i : ℤ) + 1) + (if (i : ℕ) = 0 then W (-1) else 0) +
        (if (i : ℕ) + 1 = n then W ((n : ℤ) + 2) else 0) := by
    simp only [Finset.mem_univ, ↓reduceIte, hw]
    by_cases hi0 : (i : ℕ) = 0
    · simp [hi0, show (0 : ℕ) + 1 ≠ n by omega, hWm1]; ring
    · by_cases hin : (i : ℕ) + 1 = n
      · simp [hi0, hin, hWn2, show (i : ℤ) + 1 = (n : ℤ) by omega]; ring
      · simp [hi0, hin]
  have hs1 := sum_fin_ite_int_eq_local w ((i : ℤ) - 2)
    (if (i : ℕ) = 0 then 0 else W ((i : ℤ) - 1))
    (fun k hk ↦ by simp [show (i : ℕ) ≠ 0 by omega, hw k, hk,
      show (i : ℤ) - 2 + 1 = (i : ℤ) - 1 by ring])
    (fun h ↦ if hi0 : (i : ℕ) = 0 then by simp [hi0]
      else by simp [hi0, show (i : ℤ) - 1 = 0 by omega, hW0])
  have hs2 := sum_fin_ite_int_eq_local (fun k ↦ -4 * w k) ((i : ℤ) - 1) (-4 * W (i : ℤ))
    (fun k hk ↦ by rw [hw k, hk, sub_add_cancel])
    (fun h ↦ by rw [show (i : ℤ) = 0 by omega, hW0, mul_zero])
  have hs3 := sum_fin_ite_int_eq_local (fun k ↦ -4 * w k) ((i : ℤ) + 1) (-4 * W ((i : ℤ) + 2))
    (fun k hk ↦ by rw [hw k, hk, show (i : ℤ) + 1 + 1 = (i : ℤ) + 2 by ring])
    (fun h ↦ by rw [show (i : ℤ) + 2 = (n : ℤ) + 1 by omega, hWn1, mul_zero])
  have hs4 := sum_fin_ite_int_eq_local w ((i : ℤ) + 2)
    (if (i : ℕ) + 1 = n then 0 else W ((i : ℤ) + 3))
    (fun k hk ↦ by simp [show (i : ℕ) + 1 ≠ n by omega, hw k, hk,
      show (i : ℤ) + 2 + 1 = (i : ℤ) + 3 by ring])
    (fun h ↦ if hin : (i : ℕ) + 1 = n then by simp [hin]
      else by simp [hin, show (i : ℤ) + 3 = (n : ℤ) + 1 by omega, hWn1])
  rw [hs0, hs1, hs2, hs3, hs4]
  by_cases hi0 : (i : ℕ) = 0 <;> by_cases hin : (i : ℕ) + 1 = n
  · exfalso; omega
  · simp only [hi0, show (0 : ℕ) + 1 ≠ n by omega, ↓reduceIte]; norm_num; ring
  · simp only [hi0, hin, ↓reduceIte]; rw [show (i : ℤ) + 3 = (n : ℤ) + 2 by omega]; ring
  · simp only [hi0, hin, ↓reduceIte]; ring

/-- Closed-form last row `(prodDTildeMat n)⁻¹ ⟨n - 1, _⟩ j = dTildeLastEntry n j` for `2 ≤ n`. -/
theorem prodDTildeMat_inv_last_eq {n : ℕ} (hn : 2 ≤ n) (j : Fin n) :
    (prodDTildeMat n)⁻¹ ⟨n - 1, by omega⟩ j = dTildeLastEntry n j := by
  let i_last : Fin n := ⟨n - 1, by omega⟩
  have hrow : (fun k : Fin n ↦ (prodDTildeMat n)⁻¹ i_last k) = dTildeLastEntry n := by
    have hfact : (fun k : Fin n ↦ (prodDTildeMat n)⁻¹ i_last k) =
        (pentadiagBTildeMat n)⁻¹ *ᵥ (fun m : Fin n ↦ (tridiagCMat n)⁻¹ i_last m) := by
      ext k; rw [prodDTildeMat_inv_eq, Matrix.mul_apply, Matrix.mulVec, dotProduct]
      exact Finset.sum_congr rfl fun m _ ↦ by rw [mul_comm, (pentadiagBTildeMat_inv_isSymm n).apply]
    have hmul : pentadiagBTildeMat n *ᵥ dTildeLastEntry n =
        fun m : Fin n ↦ (tridiagCMat n)⁻¹ i_last m := by
      let W : ℤ → ℝ := fun t ↦ dTildeMu n * (dTildeNu3 n * (t : ℝ) ^ 3 +
        dTildeNu2 n * (t : ℝ) ^ 2 + dTildeNu1 n * (t : ℝ) + dTildeNu0 n * gamma t)
      have hWm1 : W (-1) = W 1 := by
        dsimp only [W]; rw [gamma_neg 1, gamma_one]; push_cast
        rw [dTildeNu3_def, dTildeNu1_def, dTildeNu0_def]; ring
      have hWn1 : W ((n : ℤ) + 1) = 0 := by
        dsimp only [W]; push_cast; rw [dTildeNu3_def, dTildeNu2_def, dTildeNu1_def, dTildeNu0_def]
        ring
      have hWn2 : W ((n : ℤ) + 2) = W n := by
        have hrec := gamma_succ_add_pred ((n : ℤ) + 1)
        rw [show (n : ℤ) + 1 + 1 = (n : ℤ) + 2 by ring, add_sub_cancel_right] at hrec
        have hg : gamma ((n : ℤ) + 2) = 8 * gamma ((n : ℤ) + 1) - gamma n := by linarith
        dsimp only [W]; rw [hg]; push_cast
        rw [dTildeNu3_def, dTildeNu2_def, dTildeNu1_def, dTildeNu0_def]; ring
      ext k; rw [pentadiagBTildeMat_mulVec_of_stencil hn (by simp [W]) hWm1 hWn1 hWn2
        (fun m ↦ by dsimp [W, dTildeLastEntry]; push_cast; rfl) k]
      have hkle : k ≤ i_last := by simp only [Fin.le_def, i_last]; have := k.isLt; omega
      rw [tridiagCMat_inv_apply_of_ge hkle,
        show (n : ℤ) - (i_last : ℤ) = 1 by dsimp [i_last]; omega, gamma_one, mul_one]
      have h0 := gamma_succ_add_pred (k : ℤ); have h1 := gamma_succ_add_pred ((k : ℤ) + 1)
      have h2 := gamma_succ_add_pred ((k : ℤ) + 2)
      rw [show (k : ℤ) + 1 + 1 = (k : ℤ) + 2 by ring, add_sub_cancel_right] at h1
      rw [show (k : ℤ) + 2 + 1 = (k : ℤ) + 3 by ring,
        show (k : ℤ) + 2 - 1 = (k : ℤ) + 1 by ring] at h2
      have hgam : gamma ((k : ℤ) - 1) - 4 * gamma (k : ℤ) + 6 * gamma ((k : ℤ) + 1) -
          4 * gamma ((k : ℤ) + 2) + gamma ((k : ℤ) + 3) = 36 * gamma ((k : ℤ) + 1) := by linarith
      dsimp only [W]; push_cast
      rw [show dTildeMu n * (dTildeNu3 n * ((k : ℝ) - 1) ^ 3 + dTildeNu2 n * ((k : ℝ) - 1) ^ 2 +
          dTildeNu1 n * ((k : ℝ) - 1) + dTildeNu0 n * gamma ((k : ℤ) - 1)) -
          4 * (dTildeMu n * (dTildeNu3 n * (k : ℝ) ^ 3 + dTildeNu2 n * (k : ℝ) ^ 2 +
            dTildeNu1 n * (k : ℝ) + dTildeNu0 n * gamma (k : ℤ))) +
          6 * (dTildeMu n * (dTildeNu3 n * ((k : ℝ) + 1) ^ 3 + dTildeNu2 n * ((k : ℝ) + 1) ^ 2 +
            dTildeNu1 n * ((k : ℝ) + 1) + dTildeNu0 n * gamma ((k : ℤ) + 1))) -
          4 * (dTildeMu n * (dTildeNu3 n * ((k : ℝ) + 2) ^ 3 + dTildeNu2 n * ((k : ℝ) + 2) ^ 2 +
            dTildeNu1 n * ((k : ℝ) + 2) + dTildeNu0 n * gamma ((k : ℤ) + 2))) +
          dTildeMu n * (dTildeNu3 n * ((k : ℝ) + 3) ^ 3 + dTildeNu2 n * ((k : ℝ) + 3) ^ 2 +
            dTildeNu1 n * ((k : ℝ) + 3) + dTildeNu0 n * gamma ((k : ℤ) + 3)) =
          dTildeMu n * dTildeNu0 n * (gamma ((k : ℤ) - 1) - 4 * gamma (k : ℤ) +
            6 * gamma ((k : ℤ) + 1) - 4 * gamma ((k : ℤ) + 2) + gamma ((k : ℤ) + 3)) by ring,
        hgam, dTildeMu_def, dTildeNu0_def]; field_simp [dTildeDen_ne_zero n]; ring
    rw [hfact, ← hmul, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _
      ((pentadiagBTildeMat n).isUnit_iff_isUnit_det.mp (isUnit_pentadiagBTildeMat n)),
      Matrix.one_mulVec]
  exact congr_fun hrow j

/-- Closed-form first row `(prodDTildeMat n)⁻¹ ⟨0, _⟩ j = dTildeLastEntry n j.rev` for `2 ≤ n`. -/
theorem prodDTildeMat_inv_first_eq {n : ℕ} (hn : 2 ≤ n) (j : Fin n) :
    (prodDTildeMat n)⁻¹ ⟨0, by omega⟩ j = dTildeLastEntry n j.rev := by
  rw [(prodDTildeMat_inv_isCentrosymmetric n).apply ⟨0, by omega⟩ j,
    show (⟨0, by omega⟩ : Fin n).rev = ⟨n - 1, by omega⟩ by ext; simp]
  exact prodDTildeMat_inv_last_eq hn j.rev

end ProdDTildeRow

/-! ### 2. Near-Toeplitz `2 × 2` capacitance matrix `capMTildeMat` -/

section CapMTilde

private lemma mul_cornerUMat_zero_local {n : ℕ} (hn : 2 ≤ n) (M : Matrix (Fin n) (Fin n) ℝ)
    (i : Fin n) : (M * cornerUMat n) i 0 = 4 * M i ⟨0, by omega⟩ - M i ⟨1, by omega⟩ := by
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

private lemma cornerV_transpose_mul_apply {n : ℕ} (hn : 2 ≤ n) {k : ℕ}
    (M : Matrix (Fin n) (Fin k) ℝ) (b : Fin k) :
    ((cornerVMat n)ᵀ * M) 0 b = M ⟨0, by omega⟩ b := by
  let e₀ : Fin n := ⟨0, by omega⟩; rw [Matrix.mul_apply, Finset.sum_eq_single e₀]
  · simp [Matrix.transpose_apply, cornerVMat_apply, e₀]
  · intro m _ hm; simp [Matrix.transpose_apply, cornerVMat_apply,
      show (m : ℕ) ≠ 0 from fun h ↦ hm (Fin.ext h)]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- First corner representation of `capMTildeMat n 0 0` and last-row equivalent for `2 ≤ n`. -/
theorem capMTildeMat_zero_zero_eq_dTilde {n : ℕ} (hn : 2 ≤ n) :
    capMTildeMat n 0 0 =
      1 + 8 * (prodDTildeMat n)⁻¹ ⟨0, by omega⟩ ⟨0, by omega⟩ -
        2 * (prodDTildeMat n)⁻¹ ⟨0, by omega⟩ ⟨1, by omega⟩ ∧
    capMTildeMat n 0 0 =
      1 - 2 * (prodDTildeMat n)⁻¹ ⟨n - 1, by omega⟩ ⟨n - 2, by omega⟩ +
        8 * (prodDTildeMat n)⁻¹ ⟨n - 1, by omega⟩ ⟨n - 1, by omega⟩ := by
  let e₀ : Fin n := ⟨0, by omega⟩; let e₁ : Fin n := ⟨1, by omega⟩
  have hbase : capMTildeMat n 0 0 =
      1 + 8 * (prodDTildeMat n)⁻¹ e₀ e₀ - 2 * (prodDTildeMat n)⁻¹ e₀ e₁ := by
    rw [capMTildeMat_def, Matrix.add_apply, Matrix.one_apply_eq, Matrix.smul_apply, smul_eq_mul,
      Matrix.mul_assoc, cornerV_transpose_mul_apply hn, mul_cornerUMat_zero_local hn]; ring
  refine ⟨hbase, ?_⟩
  rw [hbase, (prodDTildeMat_inv_isCentrosymmetric n).apply e₀ e₀,
    (prodDTildeMat_inv_isCentrosymmetric n).apply e₀ e₁,
    show e₀.rev = ⟨n - 1, by omega⟩ by ext; simp [e₀],
    show e₁.rev = ⟨n - 2, by omega⟩ by ext; simp [e₁]]; ring

/-- Off-diagonal corner representation of `capMTildeMat n 0 1` for `2 ≤ n`. -/
theorem capMTildeMat_zero_one_eq_dTilde {n : ℕ} (hn : 2 ≤ n) :
    capMTildeMat n 0 1 =
      -2 * (prodDTildeMat n)⁻¹ ⟨0, by omega⟩ ⟨n - 2, by omega⟩ +
        8 * (prodDTildeMat n)⁻¹ ⟨0, by omega⟩ ⟨n - 1, by omega⟩ ∧
    capMTildeMat n 0 1 =
      8 * (prodDTildeMat n)⁻¹ ⟨n - 1, by omega⟩ ⟨0, by omega⟩ -
        2 * (prodDTildeMat n)⁻¹ ⟨n - 1, by omega⟩ ⟨1, by omega⟩ := by
  let e₀ : Fin n := ⟨0, by omega⟩; let en2 : Fin n := ⟨n - 2, by omega⟩
  let en1 : Fin n := ⟨n - 1, by omega⟩
  have hbase : capMTildeMat n 0 1 =
      -2 * (prodDTildeMat n)⁻¹ e₀ en2 + 8 * (prodDTildeMat n)⁻¹ e₀ en1 := by
    rw [capMTildeMat_def, Matrix.add_apply, Matrix.one_apply_ne (by decide), zero_add,
      Matrix.smul_apply, smul_eq_mul, Matrix.mul_assoc, cornerV_transpose_mul_apply hn,
      mul_cornerUMat_one_local hn]; ring
  refine ⟨hbase, ?_⟩
  rw [hbase, (prodDTildeMat_inv_isCentrosymmetric n).apply e₀ en2,
    (prodDTildeMat_inv_isCentrosymmetric n).apply e₀ en1,
    show e₀.rev = en1 by ext; simp [e₀, en1],
    show en2.rev = ⟨1, by omega⟩ by ext; simp [en2]; omega,
    show en1.rev = e₀ by ext; simp [en1, e₀]; omega]; ring

/-- Closed-form formula for the diagonal entry `capMTildeMat n 0 0` when `2 ≤ n`. -/
theorem capMTildeMat_zero_zero_eq {n : ℕ} (hn : 2 ≤ n) :
    capMTildeMat n 0 0 = 1 +
      (3 * ((n : ℝ) ^ 3 + 3 * (n : ℝ) ^ 2 + (n : ℝ) + 1) * gamma ((n : ℤ) + 1) -
        3 * ((n : ℝ) ^ 3 + 3 * (n : ℝ) ^ 2 + 4 * (n : ℝ) + 2) * gamma n - 3 * ((n : ℝ) + 1)) /
      (9 * gamma ((n : ℤ) + 1) * ((n : ℝ) + 1) * ((n : ℝ) ^ 2 + 2 * (n : ℝ) + 3)) := by
  rw [(capMTildeMat_zero_zero_eq_dTilde hn).2, prodDTildeMat_inv_last_eq hn,
    prodDTildeMat_inv_last_eq hn, dTildeLastEntry_def, dTildeLastEntry_def]
  have hcast1 : (((⟨n - 2, by omega⟩ : Fin n) : ℕ) : ℝ) = (n : ℝ) - 2 := by
    dsimp; rw [Nat.cast_sub hn]; norm_num
  have hcast2 : (((⟨n - 1, by omega⟩ : Fin n) : ℕ) : ℝ) = (n : ℝ) - 1 := by
    dsimp; rw [Nat.cast_sub (by omega)]; norm_num
  have hgam1 : gamma ((((⟨n - 2, by omega⟩ : Fin n) : ℤ) + 1)) =
      8 * gamma n - gamma ((n : ℤ) + 1) := by
    have hrec := gamma_succ_add_pred (n : ℤ)
    rw [show (((⟨n - 2, by omega⟩ : Fin n) : ℤ) + 1) = (n : ℤ) - 1 by dsimp; omega]; linarith
  have hgam2 : gamma ((((⟨n - 1, by omega⟩ : Fin n) : ℤ) + 1)) = gamma n := by
    rw [show (((⟨n - 1, by omega⟩ : Fin n) : ℤ) + 1) = (n : ℤ) by dsimp; omega]
  rw [hcast1, hcast2, hgam1, hgam2, dTildeMu_def, dTildeNu3_def, dTildeNu2_def, dTildeNu1_def,
    dTildeNu0_def]; field_simp [dTildeDen_ne_zero n]; ring

/-- Closed-form formula for the off-diagonal entry `capMTildeMat n 0 1` when `2 ≤ n`. -/
theorem capMTildeMat_zero_one_eq {n : ℕ} (hn : 2 ≤ n) :
    capMTildeMat n 0 1 =
      (6 * (2 * (n : ℝ) + 1) * gamma ((n : ℤ) + 1) - 3 * ((n : ℝ) + 1) * gamma n -
        3 * ((n : ℝ) + 1) * (((n : ℝ) + 1) ^ 2 + 1)) /
      (9 * gamma ((n : ℤ) + 1) * ((n : ℝ) + 1) * ((n : ℝ) ^ 2 + 2 * (n : ℝ) + 3)) := by
  rw [(capMTildeMat_zero_one_eq_dTilde hn).2, prodDTildeMat_inv_last_eq hn,
    prodDTildeMat_inv_last_eq hn, dTildeLastEntry_def, dTildeLastEntry_def]
  rw [show gamma ((((⟨0, by omega⟩ : Fin n) : ℤ) + 1)) = 1 by simp,
    show gamma ((((⟨1, by omega⟩ : Fin n) : ℤ) + 1)) = 8 by
      rw [show (((⟨1, by omega⟩ : Fin n) : ℤ) + 1) = 2 by rfl, gamma_two]]
  simp only [Nat.cast_zero, Nat.cast_one]
  rw [dTildeMu_def, dTildeNu3_def, dTildeNu2_def, dTildeNu1_def, dTildeNu0_def]
  field_simp [dTildeDen_ne_zero n]; ring

private lemma capMTildeMat_one_eq : capMTildeMat 1 0 0 = 8 / 7 ∧ capMTildeMat 1 0 1 = 1 / 7 := by
  have hB : (pentadiagBTildeMat 1)⁻¹ = Matrix.of (fun _ _ ↦ (1 / 7 : ℝ)) :=
    Matrix.inv_eq_right_inv (by
      ext a b; fin_cases a; fin_cases b; simp [Matrix.mul_apply, pentadiagBTildeMat_apply])
  have hC : (tridiagCMat 1)⁻¹ = Matrix.of (fun _ _ ↦ (1 / 8 : ℝ)) :=
    Matrix.inv_eq_right_inv (by
      ext a b; fin_cases a; fin_cases b; simp [Matrix.mul_apply, tridiagCMat_apply])
  rw [capMTildeMat_def, prodDTildeMat_inv_eq, hB, hC]
  constructor <;> (simp [Matrix.mul_apply, cornerVMat_apply, cornerUMat_apply]; norm_num)

/-- Every entry of `capMTildeMat n` is strictly positive for `1 ≤ n`. -/
theorem capMTildeMat_pos {n : ℕ} (hn : 1 ≤ n) (i j : Fin 2) : 0 < capMTildeMat n i j := by
  have h00_01 : 0 < capMTildeMat n 0 0 ∧ 0 < capMTildeMat n 0 1 := by
    rcases eq_or_lt_of_le hn with rfl | hn2
    · rw [capMTildeMat_one_eq.1, capMTildeMat_one_eq.2]; constructor <;> norm_num
    · have hgn := gamma_pos_of_pos (show (0 : ℤ) < n by omega)
      have hgn1 := gamma_pos_of_pos (show (0 : ℤ) < n + 1 by omega)
      have h4g : 4 * gamma n ≤ gamma ((n : ℤ) + 1) :=
        (le_div_iff₀ hgn).mp (four_le_gamma_succ_div_and_le_eight (by omega : 1 ≤ n)).1
      have hquad := sq_succ_add_one_lt_gamma_succ (by omega : 1 ≤ n)
      have hg8 : (8 : ℝ) ≤ gamma n := by
        simpa using gamma_mono_nonneg (show (2 : ℤ) ∈ Set.Ici 0 by simp)
          (show (n : ℤ) ∈ Set.Ici 0 by simp) (by omega : (2 : ℤ) ≤ n)
      have hn2R : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
      have hden : 0 < 9 * gamma ((n : ℤ) + 1) * ((n : ℝ) + 1) *
          ((n : ℝ) ^ 2 + 2 * (n : ℝ) + 3) := by positivity
      refine ⟨?_, ?_⟩
      · rw [capMTildeMat_zero_zero_eq hn2]
        have hnum : 0 < 3 * ((n : ℝ) ^ 3 + 3 * (n : ℝ) ^ 2 + (n : ℝ) + 1) * gamma ((n : ℤ) + 1) -
            3 * ((n : ℝ) ^ 3 + 3 * (n : ℝ) ^ 2 + 4 * (n : ℝ) + 2) * gamma n -
            3 * ((n : ℝ) + 1) := by
          nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ 3 + 3 * (n : ℝ) ^ 2 +
            (n : ℝ) + 1) (sub_nonneg.mpr h4g)]
        linarith [div_pos hnum hden]
      · rw [capMTildeMat_zero_one_eq hn2]
        have hnum : 0 < 6 * (2 * (n : ℝ) + 1) * gamma ((n : ℤ) + 1) -
            3 * ((n : ℝ) + 1) * gamma n - 3 * ((n : ℝ) + 1) * (((n : ℝ) + 1) ^ 2 + 1) := by
          nlinarith [mul_le_mul_of_nonneg_left hquad.le (by positivity : 0 ≤ (n : ℝ) + 1)]
        exact div_pos hnum hden
  fin_cases i <;> fin_cases j <;> simp_all [capMTildeMat_one_zero, capMTildeMat_one_one]

/-- Strict gap `1 < capMTildeMat n 0 0 - capMTildeMat n 0 1` for every `2 ≤ n`. -/
theorem one_lt_capMTildeMat_sub {n : ℕ} (hn : 2 ≤ n) :
    1 < capMTildeMat n 0 0 - capMTildeMat n 0 1 := by
  rcases eq_or_lt_of_le hn with rfl | hn3
  · rw [capMTildeMat_zero_zero_eq (by omega), capMTildeMat_zero_one_eq (by omega)]
    have hg3 : gamma 3 = 63 := by
      have h := gamma_succ_add_pred 2
      rw [show (2 : ℤ) + 1 = 3 by rfl, show (2 : ℤ) - 1 = 1 by rfl] at h
      linarith [gamma_two, gamma_one]
    norm_num [show (3 : ℤ) = 2 + 1 by rfl, gamma_two, hg3]
  · rw [capMTildeMat_zero_zero_eq (by omega), capMTildeMat_zero_one_eq (by omega)]
    have hgn := gamma_pos_of_pos (show (0 : ℤ) < n by omega)
    have hgn1 := gamma_pos_of_pos (show (0 : ℤ) < n + 1 by omega)
    have h4g : 4 * gamma n ≤ gamma ((n : ℤ) + 1) :=
      (le_div_iff₀ hgn).mp (four_le_gamma_succ_div_and_le_eight (by omega : 1 ≤ n)).1
    have hn3R : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
    have hden : 0 < 9 * gamma ((n : ℤ) + 1) * ((n : ℝ) + 1) *
        ((n : ℝ) ^ 2 + 2 * (n : ℝ) + 3) := by positivity
    have hsub_num : 0 <
        (3 * ((n : ℝ) ^ 3 + 3 * (n : ℝ) ^ 2 + (n : ℝ) + 1) * gamma ((n : ℤ) + 1) -
          3 * ((n : ℝ) ^ 3 + 3 * (n : ℝ) ^ 2 + 4 * (n : ℝ) + 2) * gamma n - 3 * ((n : ℝ) + 1)) -
        (6 * (2 * (n : ℝ) + 1) * gamma ((n : ℤ) + 1) - 3 * ((n : ℝ) + 1) * gamma n -
          3 * ((n : ℝ) + 1) * (((n : ℝ) + 1) ^ 2 + 1)) := by
      rw [show (3 * ((n : ℝ) ^ 3 + 3 * (n : ℝ) ^ 2 + (n : ℝ) + 1) * gamma ((n : ℤ) + 1) -
            3 * ((n : ℝ) ^ 3 + 3 * (n : ℝ) ^ 2 + 4 * (n : ℝ) + 2) * gamma n - 3 * ((n : ℝ) + 1)) -
          (6 * (2 * (n : ℝ) + 1) * gamma ((n : ℤ) + 1) - 3 * ((n : ℝ) + 1) * gamma n -
            3 * ((n : ℝ) + 1) * (((n : ℝ) + 1) ^ 2 + 1)) =
          3 * ((n : ℝ) ^ 3 + 3 * (n : ℝ) ^ 2 - 3 * (n : ℝ) - 1) * gamma ((n : ℤ) + 1) -
            3 * ((n : ℝ) + 1) ^ 3 * gamma n + 3 * ((n : ℝ) + 1) ^ 3 by ring]
      have hpos : 0 < 3 * (3 * (n : ℝ) ^ 3 + 9 * (n : ℝ) ^ 2 - 15 * (n : ℝ) - 5) := by nlinarith
      nlinarith
    have hdiv_pos := div_pos hsub_num hden; rw [sub_div] at hdiv_pos; linarith

/-- `capMTildeMat n` is strictly row diagonally dominant for every `n : ℕ`. -/
theorem isStrictlyRowDiagDominant_capMTildeMat (n : ℕ) :
    (capMTildeMat n).IsStrictlyRowDiagDominant := by
  intro i; rw [Matrix.offDiagRowSum_def]
  have hsum : ∀ a : Fin 2, ∑ j ∈ Finset.univ.erase a, ‖capMTildeMat n a j‖ =
      |capMTildeMat n 0 1| := fun a ↦ by
    fin_cases a
    · simp [show Finset.univ.erase (0 : Fin 2) = {1} by decide, Real.norm_eq_abs]
    · simp [show Finset.univ.erase (1 : Fin 2) = {0} by decide, Real.norm_eq_abs,
        capMTildeMat_one_zero]
  have hdiag : ‖capMTildeMat n i i‖ = |capMTildeMat n 0 0| := by
    fin_cases i <;> simp [Real.norm_eq_abs, capMTildeMat_one_one]
  rw [hsum i, hdiag]
  rcases n with _ | _ | m
  · have hm : capMTildeMat 0 = 1 := by ext a b; simp [capMTildeMat_def]
    rw [hm]; norm_num
  · rw [capMTildeMat_one_eq.1, capMTildeMat_one_eq.2]; norm_num
  · have h01 := capMTildeMat_pos (n := m + 2) (by omega) 0 1
    have hsub := one_lt_capMTildeMat_sub (n := m + 2) (by omega)
    rw [abs_of_pos h01, abs_of_pos (by linarith)]; linarith

/-- Exact closed form `capMTildeMat n 0 0 + capMTildeMat n 0 1 = 4/3 - (γ_n + 1)/(3 γ_{n+1})` for
`2 ≤ n`. -/
theorem capMTildeMat_add_eq {n : ℕ} (hn : 2 ≤ n) :
    capMTildeMat n 0 0 + capMTildeMat n 0 1 =
      4 / 3 - (gamma n + 1) / (3 * gamma ((n : ℤ) + 1)) := by
  rw [capMTildeMat_zero_zero_eq hn, capMTildeMat_zero_one_eq hn]
  have hgn1 : gamma ((n : ℤ) + 1) ≠ 0 := (gamma_pos_of_pos (by omega)).ne'
  field_simp [dTildeDen_ne_zero n, hgn1]; ring

/-- Lower bound `5 / 4 ≤ capMTildeMat n 0 0 + capMTildeMat n 0 1` for every `1 ≤ n`. -/
theorem five_fourths_le_capMTildeMat_add {n : ℕ} (hn : 1 ≤ n) :
    (5 / 4 : ℝ) ≤ capMTildeMat n 0 0 + capMTildeMat n 0 1 := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · rw [capMTildeMat_one_eq.1, capMTildeMat_one_eq.2]; norm_num
  · rw [capMTildeMat_add_eq hn2]
    have hgn : (8 : ℝ) ≤ gamma n := by
      simpa using gamma_mono_nonneg (show (2 : ℤ) ∈ Set.Ici 0 by simp)
        (show (n : ℤ) ∈ Set.Ici 0 by simp) (by omega : (2 : ℤ) ≤ n)
    have hgn1 := gamma_pos_of_pos (show (0 : ℤ) < n + 1 by omega)
    have h7g : 7 * gamma n ≤ gamma ((n : ℤ) + 1) :=
      (le_div_iff₀ (by linarith)).mp (seven_le_gamma_succ_div (by omega))
    have hfrac : (gamma n + 1) / (3 * gamma ((n : ℤ) + 1)) ≤ 1 / 12 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith

/-- Discrepancy witness at `n = 7` showing the literal line-1079 display of `arXiv:2103.09868v1`
differs from `capMTildeMat 7 0 0 + capMTildeMat 7 0 1`. -/
theorem capMTildeMat_seven_add_ne_literal :
    capMTildeMat 7 0 0 + capMTildeMat 7 0 1 ≠
      1 + (3 * ((7 : ℝ) ^ 3 + 3 * (7 : ℝ) ^ 2 + 15 * 7 + 9) * gamma 8 -
        3 * ((7 : ℝ) ^ 3 + 3 * (7 : ℝ) ^ 2 + 5 * 7 + 3) * gamma 7 +
        3 * ((7 : ℝ) + 1) * ((7 : ℝ) ^ 2 + 2 * 7 + 3)) /
        (9 * gamma 8 * ((7 : ℝ) + 1) * ((7 : ℝ) ^ 2 + 2 * 7 + 3)) := by
  rw [capMTildeMat_add_eq (by omega)]
  have hg7 := gamma_pos_of_pos (by omega : (0 : ℤ) < 7)
  have hg8 := gamma_pos_of_pos (by omega : (0 : ℤ) < 8)
  intro heq; rw [show ((7 : ℕ) : ℤ) + 1 = 8 by rfl] at heq
  simp only [Nat.cast_ofNat] at heq; field_simp [hg8.ne'] at heq; nlinarith

/-- Strictly positive determinant `0 < (capMTildeMat n).det` for every `n : ℕ`. -/
theorem det_capMTildeMat_pos (n : ℕ) : 0 < (capMTildeMat n).det := by
  rw [capMTildeMat_det]
  rcases n with _ | _ | m
  · have hm : capMTildeMat 0 = 1 := by ext a b; simp [capMTildeMat_def]
    rw [hm]; norm_num
  · rw [capMTildeMat_one_eq.1, capMTildeMat_one_eq.2]; norm_num
  · have hpos := capMTildeMat_pos (n := m + 2) (by omega) 0 1
    have hsub := one_lt_capMTildeMat_sub (n := m + 2) (by omega); nlinarith

/-- `capMTildeMat n` is invertible (`IsUnit`) for every `n : ℕ`. -/
theorem isUnit_capMTildeMat (n : ℕ) : IsUnit (capMTildeMat n) :=
  (capMTildeMat n).isUnit_iff_isUnit_det.mpr (det_capMTildeMat_pos n).ne'.isUnit

end CapMTilde

/-! ### 3. Sherman–Morrison inverse, positive definiteness, and entrywise positivity of `Ã_n⁻¹` -/

section NearToeplitzSPDFAndInv

/-- Determinant factorization for `nearToeplitzSevenDiagMat n` when `3 ≤ n`. -/
theorem nearToeplitzSevenDiagMat_det_eq {n : ℕ} (hn : 3 ≤ n) :
    (nearToeplitzSevenDiagMat n).det =
      (capMTildeMat n).det * (pentadiagBTildeMat n).det * (tridiagCMat n).det := by
  rw [nearToeplitzSevenDiagMat_eq_lowRank hn, prodDTildeMat_def, capMTildeMat_def,
    ← prodDTildeMat_def]
  exact lowRank_det_eq (isUnit_pentadiagBTildeMat n) (isUnit_tridiagCMat n)
    (cornerUMat n) (cornerVMat n) 2

/-- Sherman–Morrison explicit inverse formula for `(nearToeplitzSevenDiagMat n)⁻¹` when `3 ≤ n`. -/
theorem nearToeplitzSevenDiagMat_inv_eq_woodbury {n : ℕ} (hn : 3 ≤ n) :
    (nearToeplitzSevenDiagMat n)⁻¹ =
      (prodDTildeMat n)⁻¹ -
        (2 : ℝ) • ((prodDTildeMat n)⁻¹ * cornerUMat n * (capMTildeMat n)⁻¹ *
          (cornerVMat n)ᵀ * (prodDTildeMat n)⁻¹) := by
  rw [nearToeplitzSevenDiagMat_eq_lowRank hn, prodDTildeMat_def, capMTildeMat_def,
    ← prodDTildeMat_def]
  exact lowRank_inv_eq (isUnit_pentadiagBTildeMat n) (isUnit_tridiagCMat n) (isUnit_capMTildeMat n)

/-- Entrywise Woodbury formula for `(nearToeplitzSevenDiagMat n)⁻¹ i j` when `3 ≤ n`. -/
theorem nearToeplitzSevenDiagMat_inv_apply {n : ℕ} (hn : 3 ≤ n) (i j : Fin n) :
    (nearToeplitzSevenDiagMat n)⁻¹ i j =
      (prodDTildeMat n)⁻¹ i j -
        2 * (capMTildeMat n 0 0 *
            (((prodDTildeMat n)⁻¹ * cornerUMat n) i 0 * (prodDTildeMat n)⁻¹ ⟨0, by omega⟩ j +
              ((prodDTildeMat n)⁻¹ * cornerUMat n) i 1 *
                (prodDTildeMat n)⁻¹ ⟨n - 1, by omega⟩ j) -
          capMTildeMat n 0 1 *
            (((prodDTildeMat n)⁻¹ * cornerUMat n) i 0 *
                (prodDTildeMat n)⁻¹ ⟨n - 1, by omega⟩ j +
              ((prodDTildeMat n)⁻¹ * cornerUMat n) i 1 *
                (prodDTildeMat n)⁻¹ ⟨0, by omega⟩ j)) /
          ((capMTildeMat n 0 0) ^ 2 - (capMTildeMat n 0 1) ^ 2) := by
  let eₙ : Fin n := ⟨n - 1, by omega⟩; have hdet := (det_capMTildeMat_pos n).ne'
  have hV : ∀ a : Fin 2, ∀ k : Fin n, ((cornerVMat n)ᵀ * (prodDTildeMat n)⁻¹) a k =
      if (a : ℕ) = 0 then (prodDTildeMat n)⁻¹ ⟨0, by omega⟩ k else (prodDTildeMat n)⁻¹ eₙ k :=
    fun a k ↦ by
      fin_cases a
      · exact cornerV_transpose_mul_apply (by omega) (prodDTildeMat n)⁻¹ k
      · rw [Matrix.mul_apply, Finset.sum_eq_single eₙ]
        · simp [Matrix.transpose_apply, cornerVMat_apply, eₙ, show n - 1 + 1 = n by omega]
        · intro m _ hm; simp [Matrix.transpose_apply, cornerVMat_apply,
            show (m : ℕ) + 1 ≠ n from fun h ↦ hm (Fin.ext (by dsimp [eₙ]; omega))]
        · intro h; exact absurd (Finset.mem_univ _) h
  rw [nearToeplitzSevenDiagMat_inv_eq_woodbury hn, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  have hmul : ((prodDTildeMat n)⁻¹ * cornerUMat n * (capMTildeMat n)⁻¹ * (cornerVMat n)ᵀ *
      (prodDTildeMat n)⁻¹) i j = ∑ a : Fin 2, ∑ b : Fin 2,
        ((prodDTildeMat n)⁻¹ * cornerUMat n) i a * (capMTildeMat n)⁻¹ a b *
          ((cornerVMat n)ᵀ * (prodDTildeMat n)⁻¹) b j := by
    rw [Matrix.mul_assoc ((prodDTildeMat n)⁻¹ * cornerUMat n * (capMTildeMat n)⁻¹),
      Matrix.mul_apply, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_; rw [Matrix.mul_apply]; simp_rw [Finset.sum_mul]
  rw [hmul, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two,
    inv_fin_two_zero_zero (capMTildeMat_one_one n) (capMTildeMat_one_zero n) hdet,
    inv_fin_two_zero_one (capMTildeMat_one_one n) (capMTildeMat_one_zero n) hdet,
    inv_fin_two_one_zero (capMTildeMat_one_one n) (capMTildeMat_one_zero n) hdet,
    inv_fin_two_one_one (capMTildeMat_one_one n) (capMTildeMat_one_zero n) hdet,
    hV 0 j, hV 1 j, capMTildeMat_det]
  simp only [Fin.val_zero, Fin.val_one, ↓reduceIte, one_ne_zero]; ring

private def d2Coeff : ℕ → ℝ | 0 => 1 | 1 => -2 | 2 => 1 | _ => 0
private def d3Coeff : ℕ → ℝ | 0 => 1 | 1 => -3 | 2 => 3 | 3 => -1 | _ => 0

private lemma d2Coeff_ge {k : ℕ} (hk : 3 ≤ k) : d2Coeff k = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 3 := ⟨k - 3, by omega⟩; rfl

private lemma d3Coeff_ge {k : ℕ} (hk : 4 ≤ k) : d3Coeff k = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 4 := ⟨k - 4, by omega⟩; rfl

private def d2Mat (n : ℕ) : Matrix (Fin (n + 2)) (Fin n) ℝ :=
  Matrix.of fun r j ↦ if (j : ℕ) ≤ (r : ℕ) then d2Coeff ((r : ℕ) - (j : ℕ)) else 0

private def d3Mat (n : ℕ) : Matrix (Fin (n + 3)) (Fin n) ℝ :=
  Matrix.of fun r j ↦ if (j : ℕ) ≤ (r : ℕ) then d3Coeff ((r : ℕ) - (j : ℕ)) else 0

private lemma d2_d3_gram_eq_toeplitz (n : ℕ) :
    (6 : ℝ) • ((d2Mat n)ᵀ * d2Mat n) + (d3Mat n)ᵀ * d3Mat n = toeplitzSevenDiagMat n := by
  have hle : ∀ i j : Fin n, i ≤ j →
      ((6 : ℝ) • ((d2Mat n)ᵀ * d2Mat n) + (d3Mat n)ᵀ * d3Mat n) i j =
        toeplitzSevenDiagMat n i j := fun i j hij ↦ by
    have hi_lt := i.isLt; have hij_nat : (i : ℕ) ≤ (j : ℕ) := hij
    let x₀ : Fin (n + 3) := ⟨(i : ℕ), by omega⟩; let x₁ : Fin (n + 3) := ⟨(i : ℕ) + 1, by omega⟩
    let x₂ : Fin (n + 3) := ⟨(i : ℕ) + 2, by omega⟩; let x₃ : Fin (n + 3) := ⟨(i : ℕ) + 3, by omega⟩
    let y₀ : Fin (n + 2) := ⟨(i : ℕ), by omega⟩; let y₁ : Fin (n + 2) := ⟨(i : ℕ) + 1, by omega⟩
    let y₂ : Fin (n + 2) := ⟨(i : ℕ) + 2, by omega⟩
    rw [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.mul_apply,
      ← Finset.sum_subset (s₁ := {y₀, y₁, y₂}) (Finset.subset_univ _),
      ← Finset.sum_subset (s₁ := {x₀, x₁, x₂, x₃}) (Finset.subset_univ _)]
    · rw [Finset.sum_insert (by simp [Fin.ext_iff, y₀, y₁, y₂]),
        Finset.sum_pair (by simp [Fin.ext_iff, y₁, y₂]),
        Finset.sum_insert (by simp [Fin.ext_iff, x₀, x₁, x₂, x₃]),
        Finset.sum_insert (by simp [Fin.ext_iff, x₁, x₂, x₃]),
        Finset.sum_pair (by simp [Fin.ext_iff, x₂, x₃])]
      simp only [Matrix.transpose_apply, d2Mat, d3Mat, Matrix.of_apply, y₀, y₁, y₂, x₀, x₁, x₂,
        x₃, le_rfl, Nat.le_add_right, ↓reduceIte, Nat.sub_self, Nat.add_sub_cancel_left]
      rw [toeplitzSevenDiagMat_apply, show ((i : ℤ) - (j : ℤ)).natAbs = (j : ℕ) - (i : ℕ) by omega]
      rcases hsub : (j : ℕ) - (i : ℕ) with _ | _ | _ | _ | m
      · simp [show (j : ℕ) = (i : ℕ) by omega, d2Coeff, d3Coeff]; norm_num
      · simp [show (j : ℕ) = (i : ℕ) + 1 by omega, show ¬ ((i : ℕ) + 1 ≤ (i : ℕ)) by omega,
          show (i : ℕ) + 1 ≤ (i : ℕ) + 2 by omega, show (i : ℕ) + 1 ≤ (i : ℕ) + 3 by omega,
          d2Coeff, d3Coeff]; norm_num
      · simp [show (j : ℕ) = (i : ℕ) + 2 by omega, show ¬ ((i : ℕ) + 2 ≤ (i : ℕ)) by omega,
          show ¬ ((i : ℕ) + 2 ≤ (i : ℕ) + 1) by omega,
          show (i : ℕ) + 2 ≤ (i : ℕ) + 3 by omega, d2Coeff, d3Coeff]; norm_num
      · simp [show (j : ℕ) = (i : ℕ) + 3 by omega, show ¬ ((i : ℕ) + 3 ≤ (i : ℕ)) by omega,
          show ¬ ((i : ℕ) + 3 ≤ (i : ℕ) + 1) by omega,
          show ¬ ((i : ℕ) + 3 ≤ (i : ℕ) + 2) by omega, d2Coeff, d3Coeff]
      · have hgt : (i : ℕ) + 3 < (j : ℕ) := by omega
        simp [show ¬ ((j : ℕ) ≤ (i : ℕ)) by omega, show ¬ ((j : ℕ) ≤ (i : ℕ) + 1) by omega,
          show ¬ ((j : ℕ) ≤ (i : ℕ) + 2) by omega, show ¬ ((j : ℕ) ≤ (i : ℕ) + 3) by omega]
    · intro r _ hr; simp only [Finset.mem_insert, Finset.mem_singleton, not_or, Fin.ext_iff,
        x₀, x₁, x₂, x₃] at hr
      have hri0 : d3Mat n r i = 0 := by
        simp only [d3Mat, Matrix.of_apply]; split_ifs with h'; exacts [d3Coeff_ge (by omega), rfl]
      simp [Matrix.transpose_apply, hri0]
    · intro r _ hr; simp only [Finset.mem_insert, Finset.mem_singleton, not_or, Fin.ext_iff,
        y₀, y₁, y₂] at hr
      have hri0 : d2Mat n r i = 0 := by
        simp only [d2Mat, Matrix.of_apply]; split_ifs with h'; exacts [d2Coeff_ge (by omega), rfl]
      simp [Matrix.transpose_apply, hri0]
  ext i j; by_cases hij : i ≤ j; · exact hle i j hij
  · have hsymL : ((6 : ℝ) • ((d2Mat n)ᵀ * d2Mat n) + (d3Mat n)ᵀ * d3Mat n) i j =
        ((6 : ℝ) • ((d2Mat n)ᵀ * d2Mat n) + (d3Mat n)ᵀ * d3Mat n) j i := by
      simp [Matrix.mul_apply, mul_comm]
    rw [hsymL, hle j i (lt_of_not_ge hij).le, (toeplitzSevenDiagMat_isSymm n).apply i j]

private def padVec {N : ℕ} (x : Fin N → ℝ) (t : ℤ) : ℝ :=
  if ht : 0 ≤ t ∧ t < (N : ℤ) then x ⟨t.toNat, by omega⟩ else 0

private lemma padVec_cast {N : ℕ} (x : Fin N → ℝ) (j : Fin N) : padVec x (j : ℤ) = x j := by
  have h : 0 ≤ ((j : ℕ) : ℤ) ∧ ((j : ℕ) : ℤ) < (N : ℤ) :=
    ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr j.isLt⟩
  dsimp only [padVec]; simp only [h]; exact congrArg x (Fin.ext (by simp))

private lemma padVec_out {N : ℕ} (x : Fin N → ℝ) {t : ℤ} (ht : t < 0 ∨ (N : ℤ) ≤ t) :
    padVec x t = 0 := by
  have h : ¬ (0 ≤ t ∧ t < (N : ℤ)) := by omega
  dsimp only [padVec]; simp only [h, ↓reduceDIte]

private lemma sum_pad_ite {N : ℕ} (x : Fin N → ℝ) (c : ℝ) (t : ℤ) :
    (∑ j : Fin N, if (j : ℤ) = t then c * x j else 0) = c * padVec x t :=
  sum_fin_ite_int_eq_local (fun j ↦ c * x j) t (c * padVec x t)
    (fun j hj ↦ by rw [← padVec_cast x j, hj]) (fun ht ↦ by rw [padVec_out x ht, mul_zero])

private lemma d2Mat_mulVec_eq {N : ℕ} (x : Fin N → ℝ) (r : ℕ) (hr : r < N + 2) :
    (d2Mat N *ᵥ x) ⟨r, hr⟩ = padVec x (r : ℤ) - 2 * padVec x ((r : ℤ) - 1) +
      padVec x ((r : ℤ) - 2) := by
  rw [Matrix.mulVec, dotProduct]
  have hterm : ∀ j : Fin N, d2Mat N ⟨r, hr⟩ j * x j =
      (if (j : ℤ) = (r : ℤ) then 1 * x j else 0) +
        ((if (j : ℤ) = (r : ℤ) - 1 then -2 * x j else 0) +
          (if (j : ℤ) = (r : ℤ) - 2 then 1 * x j else 0)) := fun j ↦ by
    rw [d2Mat, Matrix.of_apply]; by_cases hle : (j : ℕ) ≤ r
    · simp only [hle, ↓reduceIte]; rcases hd : r - (j : ℕ) with _ | _ | _ | k
      · rw [show (j : ℤ) = r by omega]; simp [d2Coeff, show (r : ℤ) ≠ r - 1 by omega,
          show (r : ℤ) ≠ r - 2 by omega]
      · rw [show (j : ℤ) = r - 1 by omega]; simp [d2Coeff, show (r : ℤ) - 1 ≠ r by omega,
          show (r : ℤ) - 1 ≠ r - 2 by omega]
      · rw [show (j : ℤ) = r - 2 by omega]; simp [d2Coeff, show (r : ℤ) - 2 ≠ r by omega,
          show (r : ℤ) - 2 ≠ r - 1 by omega]
      · rw [d2Coeff_ge (by omega)]; simp [show (j : ℤ) ≠ r by omega,
          show (j : ℤ) ≠ r - 1 by omega, show (j : ℤ) ≠ r - 2 by omega]
    · simp [hle, show (j : ℤ) ≠ r by omega, show (j : ℤ) ≠ r - 1 by omega,
        show (j : ℤ) ≠ r - 2 by omega]
  simp_rw [hterm, Finset.sum_add_distrib, sum_pad_ite]; ring

private lemma d3Mat_mulVec_eq {N : ℕ} (x : Fin N → ℝ) (r : ℕ) (hr : r < N + 3) :
    (d3Mat N *ᵥ x) ⟨r, hr⟩ = padVec x (r : ℤ) - 3 * padVec x ((r : ℤ) - 1) +
      3 * padVec x ((r : ℤ) - 2) - padVec x ((r : ℤ) - 3) := by
  rw [Matrix.mulVec, dotProduct]
  have hterm : ∀ j : Fin N, d3Mat N ⟨r, hr⟩ j * x j =
      (if (j : ℤ) = (r : ℤ) then 1 * x j else 0) +
        ((if (j : ℤ) = (r : ℤ) - 1 then -3 * x j else 0) +
          ((if (j : ℤ) = (r : ℤ) - 2 then 3 * x j else 0) +
            (if (j : ℤ) = (r : ℤ) - 3 then -1 * x j else 0))) := fun j ↦ by
    rw [d3Mat, Matrix.of_apply]; by_cases hle : (j : ℕ) ≤ r
    · simp only [hle, ↓reduceIte]; rcases hd : r - (j : ℕ) with _ | _ | _ | _ | k
      · rw [show (j : ℤ) = r by omega]; simp [d3Coeff, show (r : ℤ) ≠ r - 1 by omega,
          show (r : ℤ) ≠ r - 2 by omega, show (r : ℤ) ≠ r - 3 by omega]
      · rw [show (j : ℤ) = r - 1 by omega]; simp [d3Coeff, show (r : ℤ) - 1 ≠ r by omega,
          show (r : ℤ) - 1 ≠ r - 2 by omega, show (r : ℤ) - 1 ≠ r - 3 by omega]
      · rw [show (j : ℤ) = r - 2 by omega]; simp [d3Coeff, show (r : ℤ) - 2 ≠ r by omega,
          show (r : ℤ) - 2 ≠ r - 1 by omega, show (r : ℤ) - 2 ≠ r - 3 by omega]
      · rw [show (j : ℤ) = r - 3 by omega]; simp [d3Coeff, show (r : ℤ) - 3 ≠ r by omega,
          show (r : ℤ) - 3 ≠ r - 1 by omega, show (r : ℤ) - 3 ≠ r - 2 by omega]
      · rw [d3Coeff_ge (by omega)]; simp [show (j : ℤ) ≠ r by omega,
          show (j : ℤ) ≠ r - 1 by omega, show (j : ℤ) ≠ r - 2 by omega,
          show (j : ℤ) ≠ r - 3 by omega]
    · simp [hle, show (j : ℤ) ≠ r by omega, show (j : ℤ) ≠ r - 1 by omega,
        show (j : ℤ) ≠ r - 2 by omega, show (j : ℤ) ≠ r - 3 by omega]
  simp_rw [hterm, Finset.sum_add_distrib, sum_pad_ite]; ring

private lemma nearToeplitz_sub_toeplitz_quad (N : ℕ) (hN : 3 ≤ N) (x : Fin N → ℝ) :
    x ⬝ᵥ (nearToeplitzSevenDiagMat N *ᵥ x) - x ⬝ᵥ (toeplitzSevenDiagMat N *ᵥ x) =
      12 * (x ⟨0, by omega⟩) ^ 2 + 12 * (x ⟨N - 1, by omega⟩) ^ 2 -
        2 * x ⟨0, by omega⟩ * x ⟨1, by omega⟩ -
        2 * x ⟨N - 2, by omega⟩ * x ⟨N - 1, by omega⟩ := by
  let e₀ : Fin N := ⟨0, by omega⟩; let e₁ : Fin N := ⟨1, by omega⟩
  let en2 : Fin N := ⟨N - 2, by omega⟩; let en1 : Fin N := ⟨N - 1, by omega⟩
  have hentry : ∀ k m : Fin N, nearToeplitzSevenDiagMat N k m - toeplitzSevenDiagMat N k m =
      (if k = e₀ ∧ m = e₀ then (12 : ℝ) else 0) + (if k = en1 ∧ m = en1 then (12 : ℝ) else 0) +
        (if (k = e₀ ∧ m = e₁) ∨ (k = e₁ ∧ m = e₀) then (-1 : ℝ) else 0) +
        (if (k = en2 ∧ m = en1) ∨ (k = en1 ∧ m = en2) then (-1 : ℝ) else 0) := fun k m ↦ by
    rw [nearToeplitzSevenDiagMat_apply, toeplitzSevenDiagMat_apply]
    by_cases hkm : k = m
    · subst hkm
      simp only [Fin.ext_iff, e₀, e₁, en2, en1, ↓reduceIte, sub_self, Int.natAbs_zero, and_self]
      split_ifs <;> first | (exfalso; omega) | norm_num
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hkm]
      by_cases h1 : ((k : ℤ) - (m : ℤ)).natAbs = 1
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd h1 h, show ((k : ℤ) - (m : ℤ)).natAbs = 1 from h1]
        simp only [Fin.ext_iff, e₀, e₁, en2, en1]
        split_ifs <;> first | (exfalso; omega) | norm_num
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1]
        have he0 : ¬ (k = e₀ ∧ m = e₀) := fun h ↦ hkm (h.1.trans h.2.symm)
        have hen : ¬ (k = en1 ∧ m = en1) := fun h ↦ hkm (h.1.trans h.2.symm)
        have he01 : ¬ ((k = e₀ ∧ m = e₁) ∨ (k = e₁ ∧ m = e₀)) := fun h ↦
          h1 (by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [e₀, e₁])
        have hen21 : ¬ ((k = en2 ∧ m = en1) ∨ (k = en1 ∧ m = en2)) := fun h ↦
          h1 (by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [en2, en1] <;> omega)
        simp only [he0, hen, he01, hen21, ↓reduceIte, add_zero]
        rcases hd : ((k : ℤ) - (m : ℤ)).natAbs with _ | _ | _ | _ | d
        · exfalso; exact hkm (Fin.ext (by omega))
        · exfalso; exact h1 hd
        · simp
        · simp
        · simp
  have hcomb : x ⬝ᵥ (nearToeplitzSevenDiagMat N *ᵥ x) - x ⬝ᵥ (toeplitzSevenDiagMat N *ᵥ x) =
      ∑ k : Fin N, ∑ m : Fin N,
        x k * (nearToeplitzSevenDiagMat N k m - toeplitzSevenDiagMat N k m) * x m := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun m _ ↦ by ring
  rw [hcomb]
  simp only [hentry, mul_add, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul, mul_zero, zero_mul]
  have hpair : ∀ (a b : Fin N) (c : ℝ),
      (∑ k : Fin N, ∑ m : Fin N, if k = a ∧ m = b then x k * c * x m else 0) =
        c * x a * x b := fun a b c ↦ by
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single b]; · simp only [true_and, ↓reduceIte]; ring
      · intro m _ hm; simp [hm]
      · intro h0; exact absurd (Finset.mem_univ _) h0
    · intro k _ hk; exact Finset.sum_eq_zero fun m _ ↦ ite_eq_right_iff.mpr fun h0 ↦ absurd h0.1 hk
    · intro h0; exact absurd (Finset.mem_univ _) h0
  have hsym_pair : ∀ (a b : Fin N) (hab : a ≠ b) (c : ℝ),
      (∑ k : Fin N, ∑ m : Fin N,
        if (k = a ∧ m = b) ∨ (k = b ∧ m = a) then x k * c * x m else 0) =
        2 * c * x a * x b := fun a b hab c ↦ by
    have hsp : ∀ k m : Fin N,
        (if (k = a ∧ m = b) ∨ (k = b ∧ m = a) then x k * c * x m else 0) =
          (if k = a ∧ m = b then x k * c * x m else 0) +
            (if k = b ∧ m = a then x k * c * x m else 0) := fun k m ↦ by
      by_cases h1 : k = a ∧ m = b <;> by_cases h2 : k = b ∧ m = a
      · exact absurd (h1.1.symm.trans h2.1) hab
      · simp [h1, hab]
      · simp [h2, hab.symm]
      · simp [h1, h2]
    simp_rw [hsp, Finset.sum_add_distrib, hpair a b c, hpair b a c]; ring
  rw [hpair e₀ e₀ 12, hpair en1 en1 12,
    hsym_pair e₀ e₁ (Fin.ne_of_val_ne (by dsimp [e₀, e₁]; omega)) (-1),
    hsym_pair en2 en1 (Fin.ne_of_val_ne (by dsimp [en2, en1]; omega)) (-1)]; ring

/-- `nearToeplitzSevenDiagMat n` is symmetric positive definite for every `n : ℕ`. -/
theorem posDef_nearToeplitzSevenDiagMat (n : ℕ) : (nearToeplitzSevenDiagMat n).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr (nearToeplitzSevenDiagMat_isSymm n)) fun x hx ↦ ?_
  rw [star_trivial]
  rcases n with _ | _ | _ | m
  · exact absurd (Subsingleton.elim x 0) hx
  · have hx0 : x 0 ≠ 0 := fun h0 ↦ hx (funext fun i ↦ by fin_cases i; exact h0)
    rw [show x ⬝ᵥ (nearToeplitzSevenDiagMat 1 *ᵥ x) = 68 * (x 0) ^ 2 by
      simp [dotProduct, Matrix.mulVec, nearToeplitzSevenDiagMat_apply]; ring]; positivity
  · rw [show x ⬝ᵥ (nearToeplitzSevenDiagMat 2 *ᵥ x) =
        28 * (x 0) ^ 2 + 40 * (x 0 - x 1) ^ 2 + 28 * (x 1) ^ 2 by
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, nearToeplitzSevenDiagMat_apply]; ring]
    refine lt_of_le_of_ne (by positivity) fun heq ↦ hx (funext fun i ↦ ?_)
    have hx0 : x 0 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (x 0 - x 1), sq_nonneg (x 1)])
    have hx1 : x 1 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (x 0 - x 1), sq_nonneg (x 0)])
    fin_cases i <;> assumption
  · let N := m + 3; have hN : 3 ≤ N := by omega
    let y2 := d2Mat N *ᵥ x; let y3 := d3Mat N *ᵥ x
    have hgram : ∀ {M : ℕ} (A : Matrix (Fin M) (Fin N) ℝ),
        x ⬝ᵥ ((Aᵀ * A) *ᵥ x) = ∑ r : Fin M, (A *ᵥ x) r ^ 2 := fun A ↦ by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct]
      simp_rw [← sq]
    have hT_gram : x ⬝ᵥ (toeplitzSevenDiagMat N *ᵥ x) =
        6 * (∑ r : Fin (N + 2), y2 r ^ 2) + ∑ r : Fin (N + 3), y3 r ^ 2 := by
      rw [← d2_d3_gram_eq_toeplitz, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add,
        dotProduct_smul, smul_eq_mul, hgram (d2Mat N), hgram (d3Mat N)]
    let r2_0 : Fin (N + 2) := ⟨0, by omega⟩; let r2_n : Fin (N + 2) := ⟨N + 1, by omega⟩
    let r3_0 : Fin (N + 3) := ⟨0, by omega⟩; let r3_1 : Fin (N + 3) := ⟨1, by omega⟩
    let r3_n1 : Fin (N + 3) := ⟨N + 1, by omega⟩; let r3_n2 : Fin (N + 3) := ⟨N + 2, by omega⟩
    have hy2_0 : y2 r2_0 = x ⟨0, by omega⟩ := by
      change (d2Mat N *ᵥ x) ⟨0, by omega⟩ = _; rw [d2Mat_mulVec_eq]
      rw [show ((0 : ℕ) : ℤ) = (⟨0, by omega⟩ : Fin N) from rfl,
        show ((0 : ℕ) : ℤ) - 1 = -1 by rfl, show ((0 : ℕ) : ℤ) - 2 = -2 by rfl,
        padVec_cast, padVec_out x (Or.inl (by omega)), padVec_out x (Or.inl (by omega))]; ring
    have hy2_n : y2 r2_n = x ⟨N - 1, by omega⟩ := by
      change (d2Mat N *ᵥ x) ⟨N + 1, by omega⟩ = _; rw [d2Mat_mulVec_eq]
      rw [padVec_out x (Or.inr (by omega)), padVec_out x (Or.inr (by omega)),
        show ((N + 1 : ℕ) : ℤ) - 2 = (⟨N - 1, by omega⟩ : Fin N) by dsimp; omega, padVec_cast]
      ring
    have hy3_0 : y3 r3_0 = x ⟨0, by omega⟩ := by
      change (d3Mat N *ᵥ x) ⟨0, by omega⟩ = _; rw [d3Mat_mulVec_eq]
      rw [show ((0 : ℕ) : ℤ) = (⟨0, by omega⟩ : Fin N) from rfl,
        show ((0 : ℕ) : ℤ) - 1 = -1 by rfl, show ((0 : ℕ) : ℤ) - 2 = -2 by rfl,
        show ((0 : ℕ) : ℤ) - 3 = -3 by rfl, padVec_cast, padVec_out x (Or.inl (by omega)),
        padVec_out x (Or.inl (by omega)), padVec_out x (Or.inl (by omega))]; ring
    have hy3_1 : y3 r3_1 = -3 * x ⟨0, by omega⟩ + x ⟨1, by omega⟩ := by
      change (d3Mat N *ᵥ x) ⟨1, by omega⟩ = _; rw [d3Mat_mulVec_eq]
      rw [show ((1 : ℕ) : ℤ) = (⟨1, by omega⟩ : Fin N) from rfl,
        show ((1 : ℕ) : ℤ) - 1 = (⟨0, by omega⟩ : Fin N) from rfl,
        show ((1 : ℕ) : ℤ) - 2 = -1 by rfl, show ((1 : ℕ) : ℤ) - 3 = -2 by rfl,
        padVec_cast, padVec_cast, padVec_out x (Or.inl (by omega)),
        padVec_out x (Or.inl (by omega))]; ring
    have hy3_n1 : y3 r3_n1 = -x ⟨N - 2, by omega⟩ + 3 * x ⟨N - 1, by omega⟩ := by
      change (d3Mat N *ᵥ x) ⟨N + 1, by omega⟩ = _; rw [d3Mat_mulVec_eq]
      rw [padVec_out x (Or.inr (by omega)), padVec_out x (Or.inr (by omega)),
        show ((N + 1 : ℕ) : ℤ) - 2 = (⟨N - 1, by omega⟩ : Fin N) by dsimp; omega,
        show ((N + 1 : ℕ) : ℤ) - 3 = (⟨N - 2, by omega⟩ : Fin N) by dsimp; omega,
        padVec_cast, padVec_cast]; ring
    have hy3_n2 : y3 r3_n2 = -x ⟨N - 1, by omega⟩ := by
      change (d3Mat N *ᵥ x) ⟨N + 2, by omega⟩ = _; rw [d3Mat_mulVec_eq]
      rw [padVec_out x (Or.inr (by omega)), padVec_out x (Or.inr (by omega)),
        padVec_out x (Or.inr (by omega)),
        show ((N + 2 : ℕ) : ℤ) - 3 = (⟨N - 1, by omega⟩ : Fin N) by dsimp; omega, padVec_cast]
      ring
    let S2 := (Finset.univ.erase r2_0).erase r2_n
    let S3 := (((Finset.univ.erase r3_0).erase r3_1).erase r3_n1).erase r3_n2
    have hsplit2 : (∑ r : Fin (N + 2), y2 r ^ 2) =
        y2 r2_0 ^ 2 + y2 r2_n ^ 2 + ∑ r ∈ S2, y2 r ^ 2 := by
      have hsub : (∑ r ∈ S2, y2 r ^ 2) =
          (∑ r : Fin (N + 2), y2 r ^ 2) - y2 r2_0 ^ 2 - y2 r2_n ^ 2 := by
        rw [Finset.sum_erase_eq_sub (Finset.mem_erase.mpr
          ⟨Fin.ne_of_val_ne (by change N + 1 ≠ 0; omega), Finset.mem_univ _⟩),
          Finset.sum_erase_eq_sub (Finset.mem_univ _)]
      linarith
    have hsplit3 : (∑ r : Fin (N + 3), y3 r ^ 2) =
        y3 r3_0 ^ 2 + y3 r3_1 ^ 2 + y3 r3_n1 ^ 2 + y3 r3_n2 ^ 2 + ∑ r ∈ S3, y3 r ^ 2 := by
      have hsub : (∑ r ∈ S3, y3 r ^ 2) = (∑ r : Fin (N + 3), y3 r ^ 2) -
          y3 r3_0 ^ 2 - y3 r3_1 ^ 2 - y3 r3_n1 ^ 2 - y3 r3_n2 ^ 2 := by
        rw [Finset.sum_erase_eq_sub (Finset.mem_erase.mpr
            ⟨Fin.ne_of_val_ne (by change N + 2 ≠ N + 1; omega), Finset.mem_erase.mpr
              ⟨Fin.ne_of_val_ne (by change N + 2 ≠ 1; omega), Finset.mem_erase.mpr
                ⟨Fin.ne_of_val_ne (by change N + 2 ≠ 0; omega), Finset.mem_univ _⟩⟩⟩),
          Finset.sum_erase_eq_sub (Finset.mem_erase.mpr
            ⟨Fin.ne_of_val_ne (by change N + 1 ≠ 1; omega), Finset.mem_erase.mpr
              ⟨Fin.ne_of_val_ne (by change N + 1 ≠ 0; omega), Finset.mem_univ _⟩⟩),
          Finset.sum_erase_eq_sub (Finset.mem_erase.mpr
            ⟨Fin.ne_of_val_ne (by change (1 : ℕ) ≠ 0; omega), Finset.mem_univ _⟩),
          Finset.sum_erase_eq_sub (Finset.mem_univ _)]
      linarith
    have hquad : x ⬝ᵥ (nearToeplitzSevenDiagMat N *ᵥ x) =
        12 * x ⟨0, by omega⟩ ^ 2 + (4 * x ⟨0, by omega⟩ - x ⟨1, by omega⟩) ^ 2 +
          12 * x ⟨N - 1, by omega⟩ ^ 2 + (x ⟨N - 2, by omega⟩ - 4 * x ⟨N - 1, by omega⟩) ^ 2 +
          6 * ∑ r ∈ S2, y2 r ^ 2 + ∑ r ∈ S3, y3 r ^ 2 := by
      have hdiff := nearToeplitz_sub_toeplitz_quad N hN x
      rw [hT_gram, hsplit2, hsplit3, hy2_0, hy2_n, hy3_0, hy3_1, hy3_n1, hy3_n2] at hdiff
      linarith
    have hS2_nn : 0 ≤ ∑ r ∈ S2, y2 r ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hS3_nn : 0 ≤ ∑ r ∈ S3, y3 r ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    refine lt_of_le_of_ne (by rw [hquad]; positivity) fun heq ↦ ?_
    have hz := hquad.symm.trans heq.symm
    have hx0 : x ⟨0, by omega⟩ = 0 := sq_eq_zero_iff.mp (by nlinarith)
    have hx1 : x ⟨1, by omega⟩ = 0 := by
      have hsq : (4 * x ⟨0, by omega⟩ - x ⟨1, by omega⟩) ^ 2 = 0 := by nlinarith
      rw [hx0] at hsq; linarith [sq_eq_zero_iff.mp hsq]
    have hS2_zero : (∑ r ∈ S2, y2 r ^ 2) = 0 := by nlinarith
    have hy2_zero : ∀ r ∈ S2, y2 r = 0 := fun r hr ↦
      sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hS2_zero r hr)
    have hx_all : ∀ k : ℕ, (hk : k < N) → x ⟨k, hk⟩ = 0 := fun k ↦ by
      induction k using Nat.strong_induction_on with
      | ind k ih =>
        intro hk; rcases k with _ | _ | k
        · exact hx0
        · exact hx1
        · let r₀ : Fin (N + 2) := ⟨k + 2, by omega⟩
          have hr₀ : r₀ ∈ S2 := Finset.mem_erase.mpr
            ⟨Fin.ne_of_val_ne (by change k + 2 ≠ N + 1; omega), Finset.mem_erase.mpr
              ⟨Fin.ne_of_val_ne (by change k + 2 ≠ 0; omega), Finset.mem_univ _⟩⟩
          have hy := hy2_zero r₀ hr₀
          change (d2Mat N *ᵥ x) ⟨k + 2, by omega⟩ = 0 at hy
          rw [d2Mat_mulVec_eq, show ((k + 2 : ℕ) : ℤ) = (⟨k + 2, hk⟩ : Fin N) by rfl,
            show ((k + 2 : ℕ) : ℤ) - 1 = (⟨k + 1, by omega⟩ : Fin N) by dsimp; omega,
            show ((k + 2 : ℕ) : ℤ) - 2 = (⟨k, by omega⟩ : Fin N) by dsimp; omega,
            padVec_cast, padVec_cast, padVec_cast,
            ih k (by omega) (by omega), ih (k + 1) (by omega) (by omega)] at hy
          linarith
    exact hx (funext fun ⟨k, hk⟩ ↦ hx_all k hk)

/-- `nearToeplitzSevenDiagMat n` is invertible (`IsUnit`) for every `n : ℕ`. -/
theorem isUnit_nearToeplitzSevenDiagMat (n : ℕ) : IsUnit (nearToeplitzSevenDiagMat n) :=
  (posDef_nearToeplitzSevenDiagMat n).isUnit

/-- The determinant of `nearToeplitzSevenDiagMat n` is strictly positive for every `n : ℕ`. -/
theorem det_nearToeplitzSevenDiagMat_pos (n : ℕ) : 0 < (nearToeplitzSevenDiagMat n).det :=
  (posDef_nearToeplitzSevenDiagMat n).det_pos

/-- `(nearToeplitzSevenDiagMat n)⁻¹` is symmetric for every `n : ℕ`. -/
theorem nearToeplitzSevenDiagMat_inv_isSymm (n : ℕ) :
    ((nearToeplitzSevenDiagMat n)⁻¹).IsSymm := by
  rw [← Matrix.isHermitian_iff_isSymm]; exact (posDef_nearToeplitzSevenDiagMat n).inv.isHermitian

/-- `(nearToeplitzSevenDiagMat n)⁻¹` is centrosymmetric for every `n : ℕ`. -/
theorem nearToeplitzSevenDiagMat_inv_isCentrosymmetric (n : ℕ) :
    Matrix.IsCentrosymmetric (nearToeplitzSevenDiagMat n)⁻¹ :=
  isCentrosymmetric_inv (nearToeplitzSevenDiagMat_isCentrosymmetric n)

private lemma bTilde_sub_bl_poly_nonneg (u v w : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) :
    (w + 1 + v) * (1 + (u + v + w + 2) * (u + 1)) ≤
      (w + 1) * ((1 + (w + 1) * (u + v + w + 2)) * (1 + v * (u + 1)) + ((u + 1) ^ 2 - 1)) := by
  have hid : (w + 1) * ((1 + (w + 1) * (u + v + w + 2)) * (1 + v * (u + 1)) +
      ((u + 1) ^ 2 - 1)) - (w + 1 + v) * (1 + (u + v + w + 2) * (u + 1)) =
      2 * w + 6 * v * w + 6 * u * v * w + u ^ 2 * v * w ^ 2 + 5 * u * v * w ^ 2 +
        5 * v * w ^ 2 + u * v ^ 2 * w ^ 2 + v ^ 2 * w ^ 2 + w ^ 3 + u * v * w ^ 3 +
        v * w ^ 3 + 3 * w ^ 2 + 2 * u ^ 2 * v * w + 2 * u * v ^ 2 * w + 2 * v ^ 2 * w := by ring
  linarith only [hid, show (0 : ℝ) ≤ 2 * w + 6 * v * w + 6 * u * v * w + u ^ 2 * v * w ^ 2 +
      5 * u * v * w ^ 2 + 5 * v * w ^ 2 + u * v ^ 2 * w ^ 2 + v ^ 2 * w ^ 2 + w ^ 3 +
      u * v * w ^ 3 + v * w ^ 3 + 3 * w ^ 2 + 2 * u ^ 2 * v * w + 2 * u * v ^ 2 * w +
      2 * v ^ 2 * w by positivity]

private lemma nj_mul_le_n1_mul (d v jj N1 Nj : ℝ) (hd : 1 ≤ d) (hjj : 1 ≤ jj) (hv : 0 ≤ v)
    (hN1 : N1 = jj + v + d) (hNj : Nj = d + v) :
    Nj * (1 + N1 * Nj) ≤ N1 * (1 + d * N1) * (1 + v * jj) := by
  have hN1_pos : (0 : ℝ) ≤ N1 := by linarith only [hN1, hd, hjj, hv]
  have hd0 : (0 : ℝ) ≤ d := by linarith only [hd]
  have hid : N1 * (1 + d * N1) * (1 + v * jj) - Nj * (1 + N1 * Nj) =
      jj + N1 * v + N1 * (d * jj + d * v * (jj + d - 1) + v ^ 2 * (d - 1)) +
        N1 * (1 + d * N1) * v * (jj - 1) := by rw [hN1, hNj]; ring
  have h0 : (0 : ℝ) ≤ jj + N1 * v := add_nonneg (by linarith only [hjj]) (mul_nonneg hN1_pos hv)
  have h1 : (0 : ℝ) ≤ N1 * (d * jj + d * v * (jj + d - 1) + v ^ 2 * (d - 1)) :=
    mul_nonneg hN1_pos (add_nonneg (add_nonneg (mul_nonneg hd0 (by linarith only [hjj]))
      (mul_nonneg (mul_nonneg hd0 hv) (by linarith only [hd, hjj])))
      (mul_nonneg (sq_nonneg v) (by linarith only [hd])))
  have h2a : (0 : ℝ) ≤ N1 * (1 + d * N1) * v :=
    mul_nonneg (mul_nonneg hN1_pos (add_nonneg zero_le_one (mul_nonneg hd0 hN1_pos))) hv
  linarith only [hid, h0, h1, mul_nonneg h2a (by linarith only [hjj] : (0 : ℝ) ≤ jj - 1)]

private lemma bTilde_small_d_poly (d v jj N1 Nj : ℝ) (hd : 2 ≤ d) (hv : 0 ≤ v) (hjj : 1 ≤ jj)
    (hN1 : N1 = jj + v + d) (hNj : Nj = d + v) (hsplit : 2 * d ≤ N1) :
    4 * Nj * (1 + N1 * Nj) ≤ 3 * N1 * (1 + d * N1) * (1 + v * jj) := by
  have hN1_pos : (0 : ℝ) ≤ N1 := by linarith only [hd, hv, hjj, hN1]
  have hN1_4 : 4 ≤ N1 := by linarith only [hd, hsplit]
  have hvv : 3 * N1 * (1 + d * N1) * (1 + v) ≤ 3 * N1 * (1 + d * N1) * (1 + v * jj) :=
    mul_le_mul_of_nonneg_left (by nlinarith only [hv, hjj])
      (mul_nonneg (by linarith only [hN1_pos]) (add_nonneg zero_le_one
        (mul_nonneg (by linarith only [hd]) hN1_pos)))
  have hcore : 0 ≤ 3 * N1 * d * (1 + v) - 4 * Nj ^ 2 := by
    have h1 : 0 ≤ d * (3 * N1 - 4 * d) :=
      mul_nonneg (by linarith only [hd]) (by linarith only [hsplit, hN1_4])
    have h2 : 0 ≤ v * ((d - 2) * (3 * N1 - 4) + 2 * N1 - 8 + 4 * (N1 - d - v)) :=
      mul_nonneg hv (by nlinarith only [hd, hN1_4, hN1, hjj])
    have hid : 3 * N1 * d * (1 + v) - 4 * Nj ^ 2 = d * (3 * N1 - 4 * d) +
        v * ((d - 2) * (3 * N1 - 4) + 2 * N1 - 8 + 4 * (N1 - d - v)) := by rw [hNj]; ring
    linarith only [hid, h1, h2]
  have hlin : 4 * Nj ≤ 3 * N1 * (1 + v) := by nlinarith only [hNj, hN1, hd, hv, hjj, hsplit]
  have hmain : 4 * Nj * (1 + N1 * Nj) ≤ 3 * N1 * (1 + d * N1) * (1 + v) := by
    have hid : 3 * N1 * (1 + d * N1) * (1 + v) - 4 * Nj * (1 + N1 * Nj) =
        (3 * N1 * (1 + v) - 4 * Nj) + N1 * (3 * N1 * d * (1 + v) - 4 * Nj ^ 2) := by ring
    linarith only [hid, hlin, mul_nonneg hN1_pos hcore]
  exact hmain.trans hvv

private lemma u_bound_div_Q {N1 Q x : ℝ} (hN1 : 0 < N1) (hQ : 0 < Q) (hx : 1 ≤ x) :
    x * (2 + x * (3 * N1 - 2 * x)) / (N1 * Q) ≤ 3 * x ^ 2 / Q := by
  have hx2 : 1 ≤ x ^ 2 := by nlinarith only [hx]
  have hid : 3 * x ^ 2 * N1 - x * (2 + x * (3 * N1 - 2 * x)) = 2 * x * (x ^ 2 - 1) := by ring
  have hnn : 0 ≤ 2 * x * (x ^ 2 - 1) := mul_nonneg (by linarith only [hx]) (by linarith only [hx2])
  rw [div_le_div_iff₀ (mul_pos hN1 hQ) hQ, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith only [hid, hnn]) hQ.le

private lemma bTilde_ineq_common (d jj v : ℝ) (hd1 : 1 ≤ d) (hjj1 : 1 ≤ jj) (hv : 0 ≤ v)
    (hsmall : 2 * d ≤ jj + v + d → jj + v + d < 4 * d →
      4 * (d + v) * (1 + (jj + v + d) * (d + v)) ≤
        3 * (jj + v + d) * (1 + d * (jj + v + d)) * (1 + v * jj))
    (hlarge : jj + v + d < 2 * d → v + 2 ≤ d) :
    let N1 := jj + v + d; let Q := N1 ^ 2 + 2; let Nj := d + v; let ii := jj + v
    let B := d * jj / (6 * N1 * Q) *
      (3 * (1 + d * N1) * (1 + v * jj) + (jj ^ 2 - 1) * (2 * d ^ 2 + 1))
    let bf := Nj * jj * (1 + N1 * Nj) / (2 * N1 * Q)
    let bl := jj * Nj * (1 + N1 * jj) / (2 * N1 * Q)
    let u0 := d * (2 + d * (3 * N1 - 2 * d)) / (N1 * Q)
    let u1 := ii * (2 + ii * (3 * N1 - 2 * ii)) / (N1 * Q)
    (14 / 27 : ℝ) * (u0 * bf + u1 * bl) < B := by
  intro N1 Q Nj ii B bf bl u0 u1
  let B1 := d * jj * (1 + d * N1) * (1 + v * jj) / (2 * N1 * Q)
  have hN1 : N1 = jj + v + d := rfl; have hQ : Q = N1 ^ 2 + 2 := rfl
  have hNj : Nj = d + v := rfl; have hii : ii = jj + v := rfl
  have hN1_pos : 0 < N1 := by linarith only [hN1, hd1, hjj1, hv]
  have hQ_pos : 0 < Q := by rw [hQ]; positivity
  have hNj_pos : 0 < Nj := by linarith only [hNj, hd1, hv]
  have hii1 : 1 ≤ ii := by linarith only [hii, hjj1, hv]
  have hdii : d + ii = N1 := by linarith only [hN1, hii]
  have hB1_pos : 0 < B1 := by dsimp only [B1]; positivity
  have hjj_sq : 1 ≤ jj ^ 2 := by nlinarith only [hjj1]
  have hd_sq : 1 ≤ d ^ 2 := by nlinarith only [hd1]
  have hB1_le_B : B1 ≤ B := by
    have h2 : 0 ≤ (jj ^ 2 - 1) * (2 * d ^ 2 + 1) :=
      mul_nonneg (by linarith only [hjj_sq]) (by positivity)
    rw [show B = B1 + d * jj / (6 * N1 * Q) * ((jj ^ 2 - 1) * (2 * d ^ 2 + 1)) by
      dsimp only [B, B1]; field_simp [hN1_pos.ne', hQ_pos.ne']; ring]
    linarith only [mul_nonneg (by positivity : 0 ≤ d * jj / (6 * N1 * Q)) h2]
  have hbf_pos : 0 < bf := by dsimp only [bf]; positivity
  have hbl_pos : 0 < bl := by dsimp only [bl]; positivity
  have hu0_nn : 0 ≤ u0 := by
    dsimp only [u0]; have hd0 : 0 ≤ d := by linarith only [hd1]
    have h3 : 0 ≤ 3 * N1 - 2 * d := by linarith only [hdii, hd1, hii1]
    positivity
  have hu1_nn : 0 ≤ u1 := by
    dsimp only [u1]; have hii0 : 0 ≤ ii := by linarith only [hii1]
    have h3 : 0 ≤ 3 * N1 - 2 * ii := by linarith only [hdii, hd1, hii1]
    positivity
  have hsum_u : u0 + u1 = 1 := by
    dsimp only [u0, u1]; rw [← add_div, div_eq_one_iff_eq (mul_pos hN1_pos hQ_pos).ne', hQ,
      show ii = N1 - d by linarith only [hdii]]; ring
  have hu0_le_q : u0 ≤ 3 * d ^ 2 / Q := u_bound_div_Q hN1_pos hQ_pos hd1
  have hu1_le_q : u1 ≤ 3 * ii ^ 2 / Q := u_bound_div_Q hN1_pos hQ_pos hii1
  have hbl_le_B : bl ≤ B := by
    have hdiff := bTilde_sub_bl_poly_nonneg (jj - 1) v (d - 1)
      (by linarith only [hjj1]) hv (by linarith only [hd1])
    have h' : Nj * (1 + N1 * jj) ≤ d * ((1 + d * N1) * (1 + v * jj) + (jj ^ 2 - 1)) := by
      have heq1 : (d - 1) + 1 + v = Nj := by linarith only [hNj]
      have heq2 : (jj - 1) + v + (d - 1) + 2 = N1 := by linarith only [hN1]
      rwa [heq1, heq2, show (jj - 1) + 1 = jj by ring, show (d - 1) + 1 = d by ring] at hdiff
    have h2d : 0 ≤ d * ((jj ^ 2 - 1) * (2 * d ^ 2 - 2)) := mul_nonneg (by linarith only [hd1])
      (mul_nonneg (by linarith only [hjj_sq]) (by linarith only [hd_sq]))
    have hid : d * (3 * (1 + d * N1) * (1 + v * jj) + (jj ^ 2 - 1) * (2 * d ^ 2 + 1)) -
        3 * Nj * (1 + N1 * jj) = 3 * (d * ((1 + d * N1) * (1 + v * jj) + (jj ^ 2 - 1)) -
        Nj * (1 + N1 * jj)) + d * ((jj ^ 2 - 1) * (2 * d ^ 2 - 2)) := by ring
    rw [show bl = jj / (6 * N1 * Q) * (3 * Nj * (1 + N1 * jj)) by
        dsimp only [bl]; field_simp [hN1_pos.ne', hQ_pos.ne']; ring,
      show B = jj / (6 * N1 * Q) * (d * (3 * (1 + d * N1) * (1 + v * jj) +
        (jj ^ 2 - 1) * (2 * d ^ 2 + 1))) by
        dsimp only [B]; field_simp [hN1_pos.ne', hQ_pos.ne']]
    exact mul_le_mul_of_nonneg_left (by linarith only [hid, h', h2d]) (by positivity)
  have hbf_le_d_N1 : d / N1 * bf ≤ B1 := by
    have hpoly := nj_mul_le_n1_mul d v jj N1 Nj hd1 hjj1 hv hN1 hNj
    rw [show d / N1 * bf = (d * jj / (2 * N1 * Q)) * (Nj * (1 + N1 * Nj) / N1) by
        dsimp only [bf]; field_simp [hN1_pos.ne', hQ_pos.ne'],
      show B1 = (d * jj / (2 * N1 * Q)) * ((1 + d * N1) * (1 + v * jj)) by dsimp only [B1]; ring]
    exact mul_le_mul_of_nonneg_left ((div_le_iff₀ hN1_pos).mpr (by linarith only [hpoly]))
      (by positivity)
  by_cases hsplit : 2 * d ≤ N1
  · have hu0_le_d : u0 ≤ d / N1 := by
      have hid : d * Q - d * (2 + d * (3 * N1 - 2 * d)) = d * ((N1 - d) * (N1 - 2 * d)) := by
        rw [hQ]; ring
      have hnn : 0 ≤ d * ((N1 - d) * (N1 - 2 * d)) := mul_nonneg (by linarith only [hd1])
        (mul_nonneg (by linarith only [hdii, hii1]) (by linarith only [hsplit]))
      have hnum : d * (2 + d * (3 * N1 - 2 * d)) ≤ d * Q := by linarith only [hid, hnn]
      dsimp only [u0]; rw [div_le_div_iff₀ (mul_pos hN1_pos hQ_pos) hN1_pos]
      calc d * (2 + d * (3 * N1 - 2 * d)) * N1 ≤ d * Q * N1 :=
          mul_le_mul_of_nonneg_right hnum hN1_pos.le
        _ = d * (N1 * Q) := by ring
    have hu0_bf : u0 * bf ≤ (3 / 4 : ℝ) * B1 := by
      by_cases h4d : 4 * d ≤ N1
      · have hfac : 3 * d * N1 / Q ≤ 3 / 4 := by
          rw [div_le_div_iff₀ hQ_pos (by norm_num), hQ]; nlinarith only [h4d, hd1, hN1_pos]
        calc u0 * bf ≤ (3 * d ^ 2 / Q) * bf := mul_le_mul_of_nonneg_right hu0_le_q hbf_pos.le
          _ = (3 * d * N1 / Q) * (d / N1 * bf) := by
              dsimp only [bf]; field_simp [hN1_pos.ne', hQ_pos.ne']
          _ ≤ (3 / 4 : ℝ) * B1 := mul_le_mul hfac hbf_le_d_N1 (by positivity) (by norm_num)
      · push Not at h4d; have hpoly34 := hsmall hsplit h4d
        calc u0 * bf ≤ (d / N1) * bf := mul_le_mul_of_nonneg_right hu0_le_d hbf_pos.le
          _ = (d * jj / (2 * N1 * Q)) * (Nj * (1 + N1 * Nj) / N1) := by dsimp only [bf]; ring
          _ ≤ (d * jj / (2 * N1 * Q)) * ((3 / 4 : ℝ) * ((1 + d * N1) * (1 + v * jj))) :=
              mul_le_mul_of_nonneg_left ((div_le_iff₀ hN1_pos).mpr (by linarith only [hpoly34]))
                (by positivity)
          _ = (3 / 4 : ℝ) * B1 := by dsimp only [B1]; ring
    have hu1_bl : u1 * bl ≤ B :=
      (mul_le_mul_of_nonneg_right (by linarith only [hsum_u, hu0_nn] : u1 ≤ 1)
        hbl_pos.le).trans (by rw [one_mul]; exact hbl_le_B)
    linarith only [hu0_bf, hu1_bl, hB1_le_B, hB1_pos]
  · push Not at hsplit; have hv2 : v + 2 ≤ d := hlarge hsplit
    have hbf_le_B1 : bf ≤ B1 := by
      have hpoly : Nj * (1 + N1 * Nj) ≤ d * (1 + d * N1) * (1 + v * jj) := by
        have hvv : d * (1 + d * N1) * (1 + v) ≤ d * (1 + d * N1) * (1 + v * jj) :=
          mul_le_mul_of_nonneg_left (by nlinarith only [hv, hjj1]) (by positivity)
        have hid : d * (1 + d * N1) * (1 + v) - Nj * (1 + N1 * Nj) =
            v * (d - 1) + N1 * v * (d * (d - 2) - v) := by rw [hNj]; ring
        have hmain : 0 ≤ v * (d - 1) + N1 * v * (d * (d - 2) - v) := add_nonneg
          (mul_nonneg hv (by linarith only [hd1]))
          (mul_nonneg (mul_nonneg hN1_pos.le hv) (by nlinarith only [hv, hv2]))
        linarith only [hid, hmain, hvv]
      rw [show bf = jj / (2 * N1 * Q) * (Nj * (1 + N1 * Nj)) by dsimp only [bf]; ring,
        show B1 = jj / (2 * N1 * Q) * (d * (1 + d * N1) * (1 + v * jj)) by dsimp only [B1]; ring]
      exact mul_le_mul_of_nonneg_left hpoly (by positivity)
    have hu1_bl : u1 * bl ≤ (3 / 4 : ℝ) * B1 := by
      have h4ii : 4 * ii ^ 2 ≤ Q := by rw [hQ]; nlinarith only [hdii, hsplit, hii1]
      have hjj_le_d : jj ≤ d := by linarith only [hii, hdii, hsplit, hv]
      have hpoly : Nj * (1 + N1 * jj) ≤ d * (1 + d * N1) * (1 + v * jj) := by
        have h1 : Nj * (1 + N1 * jj) ≤ (d + v) * (1 + d * N1) := by
          rw [hNj]; exact mul_le_mul_of_nonneg_left
            (by nlinarith only [hjj_le_d, hN1_pos]) (by linarith only [hd1, hv])
        have h2 : (d + v) * (1 + d * N1) ≤ d * (1 + d * N1) * (1 + v) := by
          rw [mul_right_comm]
          exact mul_le_mul_of_nonneg_right (by nlinarith only [hd1, hv]) (by positivity)
        exact h1.trans (h2.trans (mul_le_mul_of_nonneg_left
          (by nlinarith only [hv, hjj1]) (by positivity)))
      calc u1 * bl ≤ (3 * ii ^ 2 / Q) * bl := mul_le_mul_of_nonneg_right hu1_le_q hbl_pos.le
        _ = (3 * ii ^ 2 / Q) * (jj / (2 * N1 * Q) * (Nj * (1 + N1 * jj))) := by
            dsimp only [bl]; ring
        _ ≤ (3 / 4 : ℝ) * (jj / (2 * N1 * Q) * (d * (1 + d * N1) * (1 + v * jj))) :=
            mul_le_mul ((div_le_div_iff₀ hQ_pos (by norm_num)).mpr (by linarith only [h4ii]))
              (mul_le_mul_of_nonneg_left hpoly (by positivity)) (by positivity) (by norm_num)
        _ = (3 / 4 : ℝ) * B1 := by dsimp only [B1]; ring
    have hu0_bf : u0 * bf ≤ B :=
      (mul_le_mul_of_nonneg_right (by linarith only [hsum_u, hu1_nn] : u0 ≤ 1)
        hbf_pos.le).trans (by rw [one_mul]; exact hbf_le_B1.trans hB1_le_B)
    linarith only [hu0_bf, hu1_bl, hB1_le_B, hB1_pos]

private lemma bTilde_sub_fourteen_twentysevenths_pos {n : ℕ} (hn2 : 2 ≤ n) (k j : Fin n)
    (hjk : j ≤ k) :
    0 < bTildeInvEntry n k j - (14 / 27 : ℝ) *
      (((pentadiagBTildeMat n)⁻¹ * cornerUMat n) k 0 * bTildeInvEntry n ⟨0, by omega⟩ j +
        ((pentadiagBTildeMat n)⁻¹ * cornerUMat n) k 1 * bTildeInvEntry n ⟨n - 1, by omega⟩ j) := by
  have hk_lt := k.isLt; have hj_lt := j.isLt
  have hnk : ((n - (k : ℕ) : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) := Nat.cast_sub hk_lt.le
  have hkj : (((k : ℕ) - (j : ℕ) : ℕ) : ℝ) = (k : ℝ) - (j : ℝ) := Nat.cast_sub hjk
  have hd1 : (1 : ℝ) ≤ (n : ℝ) - (k : ℝ) := by rw [← hnk]; exact_mod_cast (by omega : 1 ≤ n - k)
  have hj1 : (1 : ℝ) ≤ (j : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hv0 : (0 : ℝ) ≤ (k : ℝ) - (j : ℝ) := sub_nonneg.mpr (by exact_mod_cast hjk)
  rw [pentadiagBTildeMat_inv_mul_cornerUMat_zero hn2 k,
    pentadiagBTildeMat_inv_mul_cornerUMat_one hn2 k, bTildeInvEntry_of_le hjk,
    bTildeInvEntry_first_apply hn2 j, bTildeInvEntry_last_apply hn2 j]
  refine sub_pos.mpr ?_
  have hline := bTilde_ineq_common ((n : ℝ) - (k : ℝ)) ((j : ℝ) + 1) ((k : ℝ) - (j : ℝ)) hd1 hj1 hv0
    (fun h2d h4d ↦ by
      by_cases hd2 : (2 : ℝ) ≤ (n : ℝ) - (k : ℝ)
      · exact bTilde_small_d_poly _ _ _ _ _ hd2 hv0 hj1 rfl rfl h2d
      · have hnk_lt : n - (k : ℕ) < 2 := by
          have : (n : ℝ) - (k : ℝ) < 2 := lt_of_not_ge hd2; rw [← hnk] at this; exact_mod_cast this
        have h2d_nat : 2 * (n - (k : ℕ)) ≤ n + 1 := by
          rw [show (j : ℝ) + 1 + ((k : ℝ) - (j : ℝ)) + ((n : ℝ) - (k : ℝ)) = (n : ℝ) + 1 by ring,
            ← hnk] at h2d; exact_mod_cast h2d
        have h4d_nat : n + 1 < 4 * (n - (k : ℕ)) := by
          rw [show (j : ℝ) + 1 + ((k : ℝ) - (j : ℝ)) + ((n : ℝ) - (k : ℝ)) = (n : ℝ) + 1 by ring,
            ← hnk] at h4d; exact_mod_cast h4d
        have hn2_eq : n = 2 := by omega
        subst hn2_eq; have hk1' : (k : ℕ) = 1 := by omega
        rcases (by omega : (j : ℕ) = 0 ∨ (j : ℕ) = 1) with hj | hj <;> (simp [hk1', hj]; norm_num))
    (fun hlarge ↦ by
      have hnat : n + 1 < 2 * (n - (k : ℕ)) := by
        rw [show (j : ℝ) + 1 + ((k : ℝ) - (j : ℝ)) + ((n : ℝ) - (k : ℝ)) = (n : ℝ) + 1 by ring,
          ← hnk] at hlarge; exact_mod_cast hlarge
      have hgapR : ((((k : ℕ) - (j : ℕ)) : ℕ) : ℝ) + 2 ≤ ((n - (k : ℕ) : ℕ) : ℝ) := by
        exact_mod_cast (by omega : ((k : ℕ) - (j : ℕ)) + 2 ≤ n - (k : ℕ))
      rwa [hkj, hnk] at hgapR)
  dsimp only at hline
  rw [show (j : ℝ) + 1 + ((k : ℝ) - (j : ℝ)) + ((n : ℝ) - (k : ℝ)) = (n : ℝ) + 1 by ring,
    show ((n : ℝ) + 1) ^ 2 + 2 = (n : ℝ) ^ 2 + 2 * (n : ℝ) + 3 by ring,
    show (n : ℝ) - (k : ℝ) + ((k : ℝ) - (j : ℝ)) = (n : ℝ) - (j : ℝ) by ring,
    show (j : ℝ) + 1 + ((k : ℝ) - (j : ℝ)) = (k : ℝ) + 1 by ring,
    show 3 * ((n : ℝ) + 1) - 2 * ((n : ℝ) - (k : ℝ)) = (n : ℝ) + 3 + 2 * (k : ℝ) by ring,
    show 3 * ((n : ℝ) + 1) - 2 * ((k : ℝ) + 1) = 3 * (n : ℝ) + 1 - 2 * (k : ℝ) by ring] at hline
  simpa only [show ((k : ℝ) + 1) - ((j : ℝ) + 1) = (k : ℝ) - (j : ℝ) by ring] using hline

private noncomputable def nearToeplitzKernel (N : ℕ) (hN : 3 ≤ N) (k j : Fin N) : ℝ :=
  (pentadiagBTildeMat N)⁻¹ k j -
    2 * (capMTildeMat N 0 0 *
        (((pentadiagBTildeMat N)⁻¹ * cornerUMat N) k 0 * (prodDTildeMat N)⁻¹ ⟨0, by omega⟩ j +
          ((pentadiagBTildeMat N)⁻¹ * cornerUMat N) k 1 *
            (prodDTildeMat N)⁻¹ ⟨N - 1, by omega⟩ j) -
      capMTildeMat N 0 1 *
        (((pentadiagBTildeMat N)⁻¹ * cornerUMat N) k 0 *
            (prodDTildeMat N)⁻¹ ⟨N - 1, by omega⟩ j +
          ((pentadiagBTildeMat N)⁻¹ * cornerUMat N) k 1 *
            (prodDTildeMat N)⁻¹ ⟨0, by omega⟩ j)) /
      ((capMTildeMat N 0 0) ^ 2 - (capMTildeMat N 0 1) ^ 2)

private lemma nearToeplitzKernel_pos_of_le (N : ℕ) (hN : 3 ≤ N) (k j : Fin N) (hjk : j ≤ k) :
    0 < nearToeplitzKernel N hN k j := by
  dsimp only [nearToeplitzKernel]
  have hm11 := capMTildeMat_pos (n := N) (by omega) 0 0
  have hm12 := capMTildeMat_pos (n := N) (by omega) 0 1
  have hm_sub := one_lt_capMTildeMat_sub (n := N) (by omega)
  have hm_det : 0 < (capMTildeMat N 0 0) ^ 2 - (capMTildeMat N 0 1) ^ 2 := by nlinarith
  have hU0 := pentadiagBTildeMat_inv_mul_cornerUMat_pos (n := N) (by omega) k 0
  have hU1 := pentadiagBTildeMat_inv_mul_cornerUMat_pos (n := N) (by omega) k 1
  have hcap_le : (2 : ℝ) * capMTildeMat N 0 0 /
      ((capMTildeMat N 0 0) ^ 2 - (capMTildeMat N 0 1) ^ 2) ≤ 2 := by
    rw [div_le_iff₀ hm_det]; nlinarith [sq_nonneg (capMTildeMat N 0 1)]
  let s0 := ((pentadiagBTildeMat N)⁻¹ * cornerUMat N) k 0 * (prodDTildeMat N)⁻¹ ⟨0, by omega⟩ j +
    ((pentadiagBTildeMat N)⁻¹ * cornerUMat N) k 1 * (prodDTildeMat N)⁻¹ ⟨N - 1, by omega⟩ j
  let s1 := ((pentadiagBTildeMat N)⁻¹ * cornerUMat N) k 0 *
      (prodDTildeMat N)⁻¹ ⟨N - 1, by omega⟩ j +
    ((pentadiagBTildeMat N)⁻¹ * cornerUMat N) k 1 * (prodDTildeMat N)⁻¹ ⟨0, by omega⟩ j
  have hD0 := prodDTildeMat_inv_pos N ⟨0, by omega⟩ j
  have hDn := prodDTildeMat_inv_pos N ⟨N - 1, by omega⟩ j
  have hs0_nn : 0 ≤ s0 := by dsimp only [s0]; positivity
  have hs1_nn : 0 ≤ s1 := by dsimp only [s1]; positivity
  have hs0_lt : s0 < ((pentadiagBTildeMat N)⁻¹ * cornerUMat N) k 0 *
        ((7 / 27 : ℝ) * bTildeInvEntry N ⟨0, by omega⟩ j) +
      ((pentadiagBTildeMat N)⁻¹ * cornerUMat N) k 1 *
        ((7 / 27 : ℝ) * bTildeInvEntry N ⟨N - 1, by omega⟩ j) :=
    add_lt_add (mul_lt_mul_of_pos_left (prodDTildeMat_inv_first_lt (by omega) j) hU0)
      (mul_lt_mul_of_pos_left (prodDTildeMat_inv_last_lt (by omega) j) hU1)
  have hfrac_le :
      2 * (capMTildeMat N 0 0 * s0 - capMTildeMat N 0 1 * s1) /
        ((capMTildeMat N 0 0) ^ 2 - (capMTildeMat N 0 1) ^ 2) <
      (14 / 27 : ℝ) * (((pentadiagBTildeMat N)⁻¹ * cornerUMat N) k 0 *
          bTildeInvEntry N ⟨0, by omega⟩ j +
        ((pentadiagBTildeMat N)⁻¹ * cornerUMat N) k 1 *
          bTildeInvEntry N ⟨N - 1, by omega⟩ j) := by
    calc 2 * (capMTildeMat N 0 0 * s0 - capMTildeMat N 0 1 * s1) /
          ((capMTildeMat N 0 0) ^ 2 - (capMTildeMat N 0 1) ^ 2)
          ≤ (2 * capMTildeMat N 0 0 / ((capMTildeMat N 0 0) ^ 2 - (capMTildeMat N 0 1) ^ 2)) *
              s0 := by
            rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hm_det]
            linarith [mul_nonneg hm12.le hs1_nn]
      _ ≤ 2 * s0 := mul_le_mul_of_nonneg_right hcap_le hs0_nn
      _ < 2 * (((pentadiagBTildeMat N)⁻¹ * cornerUMat N) k 0 *
                  ((7 / 27 : ℝ) * bTildeInvEntry N ⟨0, by omega⟩ j) +
                ((pentadiagBTildeMat N)⁻¹ * cornerUMat N) k 1 *
                  ((7 / 27 : ℝ) * bTildeInvEntry N ⟨N - 1, by omega⟩ j)) :=
            mul_lt_mul_of_pos_left hs0_lt (by norm_num)
      _ = (14 / 27 : ℝ) * (((pentadiagBTildeMat N)⁻¹ * cornerUMat N) k 0 *
              bTildeInvEntry N ⟨0, by omega⟩ j +
            ((pentadiagBTildeMat N)⁻¹ * cornerUMat N) k 1 *
              bTildeInvEntry N ⟨N - 1, by omega⟩ j) := by ring
  rw [pentadiagBTildeMat_inv_apply (by omega)]
  linarith [bTilde_sub_fourteen_twentysevenths_pos (by omega) k j hjk]

/-- Every entry of `(nearToeplitzSevenDiagMat n)⁻¹` is strictly positive for all `n : ℕ`. -/
theorem nearToeplitzSevenDiagMat_inv_pos (n : ℕ) (i j : Fin n) :
    0 < (nearToeplitzSevenDiagMat n)⁻¹ i j := by
  rcases n with _ | _ | _ | m
  · exact i.elim0
  · fin_cases i; fin_cases j
    have hinv : (nearToeplitzSevenDiagMat 1)⁻¹ = Matrix.of (fun _ _ ↦ (1 / 68 : ℝ)) :=
      Matrix.inv_eq_right_inv (by
        ext a b; fin_cases a; fin_cases b; simp [Matrix.mul_apply, nearToeplitzSevenDiagMat_apply])
    rw [hinv, Matrix.of_apply]; norm_num
  · have hinv : (nearToeplitzSevenDiagMat 2)⁻¹ =
        Matrix.of (fun a b : Fin 2 ↦ if a = b then (68 / 3024 : ℝ) else 40 / 3024) := by
      refine Matrix.inv_eq_right_inv (by
        ext a b; rw [Matrix.mul_apply, Fin.sum_univ_two]
        fin_cases a <;> fin_cases b <;> simp [nearToeplitzSevenDiagMat_apply] <;> norm_num)
    rw [hinv, Matrix.of_apply]; split_ifs <;> norm_num
  · let N := m + 3; have hN : 3 ≤ N := by omega
    have hK_pos : ∀ k j' : Fin N, 0 < nearToeplitzKernel N hN k j' := fun k j' ↦ by
      by_cases hjk : j' ≤ k; · exact nearToeplitzKernel_pos_of_le N hN k j' hjk
      · have hrev : j'.rev ≤ k.rev := Fin.rev_le_rev.mpr (lt_of_not_ge hjk).le
        have hsym := pentadiagBTildeMat_inv_isCentrosymmetric N
        have hr0 : (⟨0, by omega⟩ : Fin N) = (⟨N - 1, by omega⟩ : Fin N).rev := by
          ext; rw [Fin.val_rev]; simp [N]
        have hr1 : (⟨1, by omega⟩ : Fin N) = (⟨N - 2, by omega⟩ : Fin N).rev := by
          ext; rw [Fin.val_rev]; simp [N]
        have hrn1 : (⟨N - 1, by omega⟩ : Fin N) = (⟨0, by omega⟩ : Fin N).rev := by
          ext; rw [Fin.val_rev]
        have hrn2 : (⟨N - 2, by omega⟩ : Fin N) = (⟨1, by omega⟩ : Fin N).rev := by
          ext; rw [Fin.val_rev]
        have h1 : ((pentadiagBTildeMat N)⁻¹ * cornerUMat N) k.rev 0 =
            ((pentadiagBTildeMat N)⁻¹ * cornerUMat N) k 1 := by
          rw [mul_cornerUMat_zero_local (by omega), mul_cornerUMat_one_local (by omega),
            hr0, hr1, hsym.apply k ⟨N - 1, by omega⟩, hsym.apply k ⟨N - 2, by omega⟩]
        have h2 : ((pentadiagBTildeMat N)⁻¹ * cornerUMat N) k.rev 1 =
            ((pentadiagBTildeMat N)⁻¹ * cornerUMat N) k 0 := by
          rw [mul_cornerUMat_one_local (by omega), mul_cornerUMat_zero_local (by omega),
            hrn1, hrn2, hsym.apply k ⟨0, by omega⟩, hsym.apply k ⟨1, by omega⟩]
        have hd0 : (prodDTildeMat N)⁻¹ ⟨0, by omega⟩ j'.rev =
            (prodDTildeMat N)⁻¹ ⟨N - 1, by omega⟩ j' := by
          rw [(prodDTildeMat_inv_isCentrosymmetric N).apply ⟨0, by omega⟩ j'.rev,
            Fin.rev_rev, ← hrn1]
        have hdn : (prodDTildeMat N)⁻¹ ⟨N - 1, by omega⟩ j'.rev =
            (prodDTildeMat N)⁻¹ ⟨0, by omega⟩ j' := by
          rw [(prodDTildeMat_inv_isCentrosymmetric N).apply ⟨N - 1, by omega⟩ j'.rev,
            Fin.rev_rev, ← hr0]
        have heq_rev := nearToeplitzKernel_pos_of_le N hN k.rev j'.rev hrev
        dsimp only [nearToeplitzKernel] at heq_rev ⊢
        rw [← hsym.apply k j', h1, h2, hd0, hdn] at heq_rev
        rw [add_comm (((pentadiagBTildeMat N)⁻¹ * cornerUMat N) k 1 *
            (prodDTildeMat N)⁻¹ ⟨N - 1, by omega⟩ j'),
          add_comm (((pentadiagBTildeMat N)⁻¹ * cornerUMat N) k 1 *
            (prodDTildeMat N)⁻¹ ⟨0, by omega⟩ j')] at heq_rev
        exact heq_rev
    have hfac : (nearToeplitzSevenDiagMat N)⁻¹ i j =
        ∑ k : Fin N, (tridiagCMat N)⁻¹ i k * nearToeplitzKernel N hN k j := by
      rw [nearToeplitzSevenDiagMat_inv_apply hN i j]
      have hD : (prodDTildeMat N)⁻¹ i j =
          ∑ k : Fin N, (tridiagCMat N)⁻¹ i k * (pentadiagBTildeMat N)⁻¹ k j := by
        rw [prodDTildeMat_inv_eq, Matrix.mul_apply]
      have hU0 : ((prodDTildeMat N)⁻¹ * cornerUMat N) i 0 =
          ∑ k : Fin N, (tridiagCMat N)⁻¹ i k * ((pentadiagBTildeMat N)⁻¹ * cornerUMat N) k 0 := by
        rw [prodDTildeMat_inv_eq, Matrix.mul_assoc, Matrix.mul_apply]
      have hU1 : ((prodDTildeMat N)⁻¹ * cornerUMat N) i 1 =
          ∑ k : Fin N, (tridiagCMat N)⁻¹ i k * ((pentadiagBTildeMat N)⁻¹ * cornerUMat N) k 1 := by
        rw [prodDTildeMat_inv_eq, Matrix.mul_assoc, Matrix.mul_apply]
      have hlin : ∀ f : Fin N → ℝ, ∀ d : ℝ,
          (∑ k : Fin N, (tridiagCMat N)⁻¹ i k * (f k / d)) =
            (∑ k : Fin N, (tridiagCMat N)⁻¹ i k * f k) / d := fun f d ↦ by
        rw [Finset.sum_div]; exact Finset.sum_congr rfl fun k _ ↦ by ring
      dsimp only [nearToeplitzKernel]; simp_rw [mul_sub, Finset.sum_sub_distrib]
      rw [hD, hlin]; congr 1; congr 1; rw [hU0, hU1]
      simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    change 0 < (nearToeplitzSevenDiagMat N)⁻¹ i j; rw [hfac]
    exact Finset.sum_pos (fun k _ ↦ mul_pos (tridiagCMat_inv_pos N i k) (hK_pos k j))
      ⟨i, Finset.mem_univ i⟩

end NearToeplitzSPDFAndInv

end Papers.arxiv_2103_09868.SevenDiagToeplitz
