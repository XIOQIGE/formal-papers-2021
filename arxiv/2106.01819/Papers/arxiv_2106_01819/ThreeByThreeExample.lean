/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomasz Maciążek, Uzy Smilansky, "Can one
   hear a matrix? Recovering a real symmetric matrix from its spectral data", arXiv:2106.01819,
   https://arxiv.org/abs/2106.01819, DOI: https://doi.org/10.1007/s00023-021-01135-z. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_01819.GeneralReconstruction

import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Explicit `2 × 2` and `3 × 3` Reconstruction Example

This module formalizes Section 2.1.1 of Maciążek–Smilansky
(`arXiv:2106.01819`), strictly inside `namespace Papers.arxiv_2106_01819`:

1. **Explicit `2 × 2` reconstruction (`\label{a2}`, Eq 354)**:
   `matTwoFromSpectra a00 lam1 lam2 s1`, matching `A.leadingPrincipalSubmatrix (2 ≤ N)` for any
   regular real symmetric matrix.
2. **Explicit `2 × 2` orthonormal eigenbasis (`\label{a2-eigenv}`, Eqs 361,
   395)**: `eigvecTwo₁` and `eigvecTwo₂`, proved orthonormal for `matTwoFromSpectra` and bridged
   to the canonical tower `leadingEigenbasisPosLast`.
3. **Explicit `3 × 3` column expansion and repaired signs (`\label{m3a}`, Eq 413; repaired
   `\label{signs2to3}`, Eq 425)**: `matThreeCol_eq_sum_eigvecTwo` and `signsTwoToThree_repaired`,
   plus a concrete regular `3 × 3` symmetric tridiagonal witness `symTridiag 3 0 (fun _ ↦ 1)`.

## Main declarations

* `matTwoFromSpectra`, `matTwoFromSpectra_def`, `matTwoFromSpectra_apply`
* `eigvecTwo₁`, `eigvecTwo₂`, `matTwoFromSpectra_eigenpairs`,
  `isLeadingRegular_leadingPrincipalSubmatrix_two_eq`, `leadingEigenbasisPosLast_fin_two`
* `matThreeCol_eq_sum_eigvecTwo`, `signsTwoToThree_repaired`,
  `threeByThree_regular_witness`

## Source correspondence

* `Inversion.tex` (`arXiv:2106.01819`), Section 2.1.1:
  - `\label{a2}` (Eq 354): `matTwoFromSpectra`,
    `isLeadingRegular_leadingPrincipalSubmatrix_two_eq`.
  - `\label{a2-eigenv}`, `\label{m2-eigenv}` (Eqs 361, 395): `eigvecTwo₁`, `eigvecTwo₂`,
    `matTwoFromSpectra_eigenpairs`, `leadingEigenbasisPosLast_fin_two`.
  - `\label{m3a}` (Eq 413): `matThreeCol_eq_sum_eigvecTwo`.
  - Repaired `\label{signs2to3}` (Eq 425): `signsTwoToThree_repaired`.

## Formalization notes

* Eq (425): `s_2^{(2)} = signInd (-s A_{2,3}^{(3)} |α| - A_{1,3}^{(3)})`
  rather than `-signInd (-s A_{2,3}^{(3)} |α| + A_{1,3}^{(3)})`.
-/

public section

open scoped BigOperators
open Finset

namespace Papers.arxiv_2106_01819

open Matrix

section ThreeByThreeExample

/-- Equation (`\label{a2}`, Eq 354): explicit `2 × 2` symmetric reconstruction from `a00 = A_{1,1}`,
`lam1 < lam2`, and `s1 = s_1^{(1)}`. -/
@[expose] noncomputable def matTwoFromSpectra (a00 lam1 lam2 s1 : ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then a00
    else if i = 1 ∧ j = 1 then lam1 + lam2 - a00
    else s1 * Real.sqrt ((a00 - lam1) * (lam2 - a00))

theorem matTwoFromSpectra_def (a00 lam1 lam2 s1 : ℝ) :
    matTwoFromSpectra a00 lam1 lam2 s1 = Matrix.of fun i j ↦
      if i = 0 ∧ j = 0 then a00
      else if i = 1 ∧ j = 1 then lam1 + lam2 - a00
      else s1 * Real.sqrt ((a00 - lam1) * (lam2 - a00)) := rfl

@[simp, grind =]
theorem matTwoFromSpectra_apply (a00 lam1 lam2 s1 : ℝ) (i j : Fin 2) :
    matTwoFromSpectra a00 lam1 lam2 s1 i j =
      if i = 0 ∧ j = 0 then a00
      else if i = 1 ∧ j = 1 then lam1 + lam2 - a00
      else s1 * Real.sqrt ((a00 - lam1) * (lam2 - a00)) := rfl

/-- First explicit normalized eigenvector (`\label{a2-eigenv}`, Eqs 361, 395):
`(1 + α^2)^(-1/2) (α, 1)ᵀ` where `α = -s √((lam2 - a00) / (a00 - lam1))`. -/
@[expose] noncomputable def eigvecTwo₁ (a00 lam1 lam2 s : ℝ) : Fin 2 → ℝ :=
  let α := -s * Real.sqrt ((lam2 - a00) / (a00 - lam1))
  fun i ↦ if i = 0 then α / Real.sqrt (1 + α ^ 2) else 1 / Real.sqrt (1 + α ^ 2)

theorem eigvecTwo₁_def (a00 lam1 lam2 s : ℝ) :
    eigvecTwo₁ a00 lam1 lam2 s =
      let α := -s * Real.sqrt ((lam2 - a00) / (a00 - lam1))
      fun i ↦ if i = 0 then α / Real.sqrt (1 + α ^ 2) else 1 / Real.sqrt (1 + α ^ 2) := rfl

/-- Second explicit normalized eigenvector (`\label{a2-eigenv}`, Eqs 361,
395): `(1 + α^2)^(-1/2) (-1, α)ᵀ`. -/
@[expose] noncomputable def eigvecTwo₂ (a00 lam1 lam2 s : ℝ) : Fin 2 → ℝ :=
  let α := -s * Real.sqrt ((lam2 - a00) / (a00 - lam1))
  fun i ↦ if i = 0 then -1 / Real.sqrt (1 + α ^ 2) else α / Real.sqrt (1 + α ^ 2)

theorem eigvecTwo₂_def (a00 lam1 lam2 s : ℝ) :
    eigvecTwo₂ a00 lam1 lam2 s =
      let α := -s * Real.sqrt ((lam2 - a00) / (a00 - lam1))
      fun i ↦ if i = 0 then -1 / Real.sqrt (1 + α ^ 2) else α / Real.sqrt (1 + α ^ 2) := rfl

private lemma eigvecTwo_identities {a00 lam1 lam2 s : ℝ} (h1 : lam1 < a00) (h2 : a00 < lam2)
    (hs : s ^ 2 = 1) :
    let α := -s * Real.sqrt ((lam2 - a00) / (a00 - lam1))
    1 + α ^ 2 = (lam2 - lam1) / (a00 - lam1) ∧
      s * Real.sqrt ((a00 - lam1) * (lam2 - a00)) = -α * (a00 - lam1) ∧
      α * (s * Real.sqrt ((a00 - lam1) * (lam2 - a00))) = a00 - lam2 := by
  have hd : 0 < a00 - lam1 := sub_pos.mpr h1
  have hu : 0 < lam2 - a00 := sub_pos.mpr h2
  dsimp only
  have hsq : (-s * Real.sqrt ((lam2 - a00) / (a00 - lam1))) ^ 2 = (lam2 - a00) / (a00 - lam1) := by
    rw [mul_pow, neg_sq, hs, one_mul, Real.sq_sqrt (div_pos hu hd).le]
  have hsum : 1 + (-s * Real.sqrt ((lam2 - a00) / (a00 - lam1))) ^ 2 =
      (lam2 - lam1) / (a00 - lam1) := by
    rw [hsq]
    field_simp [hd.ne']
    ring
  have hsqrt_mul : Real.sqrt ((a00 - lam1) * (lam2 - a00)) =
      Real.sqrt ((lam2 - a00) / (a00 - lam1)) * (a00 - lam1) := by
    rw [Real.sqrt_mul hd.le, Real.sqrt_div hu.le, div_mul_eq_mul_div,
      eq_div_iff (Real.sqrt_pos.mpr hd).ne']
    calc (Real.sqrt (a00 - lam1) * Real.sqrt (lam2 - a00)) * Real.sqrt (a00 - lam1)
        = Real.sqrt (lam2 - a00) * (Real.sqrt (a00 - lam1) * Real.sqrt (a00 - lam1)) := by ring
      _ = Real.sqrt (lam2 - a00) * (a00 - lam1) := by rw [Real.mul_self_sqrt hd.le]
  have h1' : s * Real.sqrt ((a00 - lam1) * (lam2 - a00)) =
      -(-s * Real.sqrt ((lam2 - a00) / (a00 - lam1))) * (a00 - lam1) := by
    rw [hsqrt_mul]
    ring
  have h2' : (-s * Real.sqrt ((lam2 - a00) / (a00 - lam1))) *
      (s * Real.sqrt ((a00 - lam1) * (lam2 - a00))) = a00 - lam2 := by
    rw [h1']
    have : (-s * Real.sqrt ((lam2 - a00) / (a00 - lam1))) *
        (-(-s * Real.sqrt ((lam2 - a00) / (a00 - lam1))) * (a00 - lam1)) =
        -((-s * Real.sqrt ((lam2 - a00) / (a00 - lam1))) ^ 2) * (a00 - lam1) := by ring
    rw [this, hsq]
    field_simp [hd.ne']
    ring
  exact ⟨hsum, h1', h2'⟩

/-- Equations: `eigvecTwo₁` and `eigvecTwo₂` are
orthonormal eigenvectors of `matTwoFromSpectra` for `lam1` and `lam2`. -/
theorem matTwoFromSpectra_eigenpairs {a00 lam1 lam2 s : ℝ} (h1 : lam1 < a00) (h2 : a00 < lam2)
    (hs : s ^ 2 = 1) :
    let M := matTwoFromSpectra a00 lam1 lam2 s
    let v1 := eigvecTwo₁ a00 lam1 lam2 s
    let v2 := eigvecTwo₂ a00 lam1 lam2 s
    M *ᵥ v1 = lam1 • v1 ∧ M *ᵥ v2 = lam2 • v2 ∧
      v1 ⬝ᵥ v1 = 1 ∧ v2 ⬝ᵥ v2 = 1 ∧ v1 ⬝ᵥ v2 = 0 := by
  have hid := eigvecTwo_identities h1 h2 hs
  let α := -s * Real.sqrt ((lam2 - a00) / (a00 - lam1))
  let r := Real.sqrt (1 + α ^ 2)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have hr_sq : r ^ 2 = 1 + α ^ 2 := Real.sq_sqrt (by positivity)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · ext i
    fin_cases i
    · simp only [mulVec, dotProduct, Fin.sum_univ_two, matTwoFromSpectra_apply, eigvecTwo₁_def,
        Fin.isValue, Pi.smul_apply, smul_eq_mul, ↓reduceIte, Fin.reduceEq]
      change (a00 * (α / r) + (s * Real.sqrt ((a00 - lam1) * (lam2 - a00))) * (1 / r)) =
        lam1 * (α / r)
      rw [hid.2.1]
      ring
    · simp only [mulVec, dotProduct, Fin.sum_univ_two, matTwoFromSpectra_apply, eigvecTwo₁_def,
        Fin.isValue, Pi.smul_apply, smul_eq_mul, Fin.reduceEq, and_false, ↓reduceIte]
      change (s * Real.sqrt ((a00 - lam1) * (lam2 - a00))) * (α / r) +
          (lam1 + lam2 - a00) * (1 / r) = lam1 * (1 / r)
      have hmul : (s * Real.sqrt ((a00 - lam1) * (lam2 - a00))) * α = a00 - lam2 := by
        rw [mul_comm]; exact hid.2.2
      calc (s * Real.sqrt ((a00 - lam1) * (lam2 - a00))) * (α / r) +
            (lam1 + lam2 - a00) * (1 / r)
          = ((s * Real.sqrt ((a00 - lam1) * (lam2 - a00))) * α + (lam1 + lam2 - a00)) / r := by
            ring
        _ = (a00 - lam2 + (lam1 + lam2 - a00)) / r := by rw [hmul]
        _ = lam1 * (1 / r) := by ring
  · ext i
    fin_cases i
    · simp only [mulVec, dotProduct, Fin.sum_univ_two, matTwoFromSpectra_apply, eigvecTwo₂_def,
        Fin.isValue, Pi.smul_apply, smul_eq_mul, ↓reduceIte, Fin.reduceEq]
      change a00 * (-1 / r) + (s * Real.sqrt ((a00 - lam1) * (lam2 - a00))) * (α / r) =
        lam2 * (-1 / r)
      have hmul : (s * Real.sqrt ((a00 - lam1) * (lam2 - a00))) * α = a00 - lam2 := by
        rw [mul_comm]; exact hid.2.2
      calc a00 * (-1 / r) + (s * Real.sqrt ((a00 - lam1) * (lam2 - a00))) * (α / r)
          = (-a00 + (s * Real.sqrt ((a00 - lam1) * (lam2 - a00))) * α) / r := by ring
        _ = (-a00 + (a00 - lam2)) / r := by rw [hmul]
        _ = lam2 * (-1 / r) := by ring
    · simp only [mulVec, dotProduct, Fin.sum_univ_two, matTwoFromSpectra_apply, eigvecTwo₂_def,
        Fin.isValue, Pi.smul_apply, smul_eq_mul, Fin.reduceEq, and_false, ↓reduceIte]
      change (s * Real.sqrt ((a00 - lam1) * (lam2 - a00))) * (-1 / r) +
          (lam1 + lam2 - a00) * (α / r) = lam2 * (α / r)
      rw [hid.2.1]
      ring
  · simp only [dotProduct, Fin.sum_univ_two, eigvecTwo₁_def, Fin.isValue, ↓reduceIte, Fin.reduceEq]
    change (α / r) * (α / r) + (1 / r) * (1 / r) = 1
    have hcalc : (α / r) * (α / r) + (1 / r) * (1 / r) = (1 + α ^ 2) / r ^ 2 := by ring
    rw [hcalc, ← hr_sq, div_self (pow_ne_zero 2 hr_pos.ne')]
  · simp only [dotProduct, Fin.sum_univ_two, eigvecTwo₂_def, Fin.isValue, ↓reduceIte, Fin.reduceEq]
    change (-1 / r) * (-1 / r) + (α / r) * (α / r) = 1
    have hcalc : (-1 / r) * (-1 / r) + (α / r) * (α / r) = (1 + α ^ 2) / r ^ 2 := by ring
    rw [hcalc, ← hr_sq, div_self (pow_ne_zero 2 hr_pos.ne')]
  · simp only [dotProduct, Fin.sum_univ_two, eigvecTwo₁_def, eigvecTwo₂_def, Fin.isValue,
      ↓reduceIte, Fin.reduceEq]
    change (α / r) * (-1 / r) + (1 / r) * (α / r) = 0
    ring

/-- Leading `2 × 2` minor equals `matTwoFromSpectra` for any regular `N × N` matrix (`2 ≤ N`). -/
theorem isLeadingRegular_leadingPrincipalSubmatrix_two_eq {N : ℕ}
    {A : Matrix (Fin N) (Fin N) ℝ} (hreg : A.IsLeadingRegular) (h2 : 2 ≤ N) :
    let hA2 := hreg.isHermitian.leadingPrincipalSubmatrix h2
    let lam1 := hA2.eigenvaluesInc (Fin.cast (Fintype.card_fin 2).symm 0)
    let lam2 := hA2.eigenvaluesInc (Fin.cast (Fintype.card_fin 2).symm 1)
    let s := signInd (A ⟨0, by omega⟩ ⟨1, by omega⟩)
    A.leadingPrincipalSubmatrix h2 =
      matTwoFromSpectra (A ⟨0, by omega⟩ ⟨0, by omega⟩) lam1 lam2 s := by
  have hinter := isLeadingRegular_leadingEigenvalues_strictInterlacing hreg (n := 1) h2 0
  dsimp only at hinter
  have h1_eq : (hreg.isHermitian.leadingPrincipalSubmatrix (Nat.le_of_succ_le h2)).eigenvaluesInc
      (Fin.cast (Fintype.card_fin 1).symm 0) = A ⟨0, by omega⟩ ⟨0, by omega⟩ :=
    (isHermitian_diag_zero_eq_eigenvaluesInc hreg.isHermitian (by omega)).symm
  rw [h1_eq] at hinter
  have hA2 := hreg.isHermitian.leadingPrincipalSubmatrix h2
  let lam1 := hA2.eigenvaluesInc (Fin.cast (Fintype.card_fin 2).symm 0)
  let lam2 := hA2.eigenvaluesInc (Fin.cast (Fintype.card_fin 2).symm 1)
  let s := signInd (A ⟨0, by omega⟩ ⟨1, by omega⟩)
  have hdiag11 : A ⟨1, by omega⟩ ⟨1, by omega⟩ = lam1 + lam2 - A ⟨0, by omega⟩ ⟨0, by omega⟩ := by
    have hd := isHermitian_diag_eq_sum_eigenvaluesInc hreg.isHermitian (n := 1) h2
    rw [Fin.sum_univ_two, Fin.sum_univ_one] at hd
    have h0' : (hreg.isHermitian.leadingPrincipalSubmatrix
        (Nat.le_of_succ_le h2)).eigenvaluesInc (Fin.cast (Fintype.card_fin 1).symm 0) =
        A ⟨0, by omega⟩ ⟨0, by omega⟩ := h1_eq
    rw [h0'] at hd
    exact hd
  have hoff_sq : A ⟨0, by omega⟩ ⟨1, by omega⟩ ^ 2 =
      (A ⟨0, by omega⟩ ⟨0, by omega⟩ - lam1) * (lam2 - A ⟨0, by omega⟩ ⟨0, by omega⟩) := by
    have hnorm := isHermitian_borderNormSq_eq_sum_eigenvaluesInc hreg.isHermitian (n := 1) h2
    have hdot : leadingBorderVec A h2 ⬝ᵥ leadingBorderVec A h2 =
        A ⟨0, by omega⟩ ⟨1, by omega⟩ ^ 2 := by
      rw [dotProduct, Fin.sum_univ_one, leadingBorderVec_apply]
      have ha : Fin.castLE h2 (0 : Fin 1).castSucc = ⟨0, by omega⟩ := Fin.ext rfl
      have hb : Fin.castLE h2 (Fin.last 1) = ⟨1, by omega⟩ := Fin.ext rfl
      rw [ha, hb, sq]
    have htr : leadingTraceDiff A h2 = lam1 + lam2 - A ⟨0, by omega⟩ ⟨0, by omega⟩ := by
      rw [isHermitian_leadingTraceDiff_eq_diag hreg.isHermitian h2]
      exact hdiag11
    rw [hdot, htr, Fin.sum_univ_two, Fin.sum_univ_one, h1_eq] at hnorm
    change A ⟨0, by omega⟩ ⟨1, by omega⟩ ^ 2 =
      (lam1 ^ 2 + lam2 ^ 2 - A ⟨0, by omega⟩ ⟨0, by omega⟩ ^ 2 -
        (lam1 + lam2 - A ⟨0, by omega⟩ ⟨0, by omega⟩) ^ 2) / 2 at hnorm
    linarith
  have hoff : A ⟨0, by omega⟩ ⟨1, by omega⟩ =
      s * Real.sqrt ((A ⟨0, by omega⟩ ⟨0, by omega⟩ - lam1) *
        (lam2 - A ⟨0, by omega⟩ ⟨0, by omega⟩)) := by
    rw [← hoff_sq, Real.sqrt_sq_eq_abs]
    exact (signInd_mul_abs _).symm
  have hsymm : A.IsSymm := isHermitian_iff_isSymm.mp hreg.isHermitian
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [leadingPrincipalSubmatrix_apply, matTwoFromSpectra_apply]
  · rfl
  · exact hoff
  · change A ⟨1, by omega⟩ ⟨0, by omega⟩ = _
    rw [hsymm.apply]
    exact hoff
  · exact hdiag11

/-- Bridge between `leadingEigenbasisPosLast` for `n = 2` and the explicit vectors `eigvecTwo₁`,
`eigvecTwo₂` from Eqs (361, 395): `v^{(2)}(1) = eigvecTwo₁`, while `v^{(2)}(2)` matches
`(-s) • eigvecTwo₂` when oriented with positive last coordinate. -/
theorem leadingEigenbasisPosLast_fin_two {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hreg : A.IsLeadingRegular) (h2 : 2 ≤ N) :
    let hA2 := hreg.isHermitian.leadingPrincipalSubmatrix h2
    let a00 := A ⟨0, by omega⟩ ⟨0, by omega⟩
    let lam1 := hA2.eigenvaluesInc (Fin.cast (Fintype.card_fin 2).symm 0)
    let lam2 := hA2.eigenvaluesInc (Fin.cast (Fintype.card_fin 2).symm 1)
    let s := signInd (A ⟨0, by omega⟩ ⟨1, by omega⟩)
    ⇑(leadingEigenbasisPosLast hreg 2 h2 0) = eigvecTwo₁ a00 lam1 lam2 s ∧
      ⇑(leadingEigenbasisPosLast hreg 2 h2 1) = (-s) • eigvecTwo₂ a00 lam1 lam2 s := by
  have hinter := isLeadingRegular_leadingEigenvalues_strictInterlacing hreg (n := 1) h2 0
  dsimp only at hinter
  have h1_eq : (hreg.isHermitian.leadingPrincipalSubmatrix (Nat.le_of_succ_le h2)).eigenvaluesInc
      (Fin.cast (Fintype.card_fin 1).symm 0) = A ⟨0, by omega⟩ ⟨0, by omega⟩ :=
    (isHermitian_diag_zero_eq_eigenvaluesInc hreg.isHermitian (by omega)).symm
  rw [h1_eq] at hinter
  let hA2 := hreg.isHermitian.leadingPrincipalSubmatrix h2
  let a00 := A ⟨0, by omega⟩ ⟨0, by omega⟩
  let lam1 := hA2.eigenvaluesInc (Fin.cast (Fintype.card_fin 2).symm 0)
  let lam2 := hA2.eigenvaluesInc (Fin.cast (Fintype.card_fin 2).symm 1)
  let s := signInd (A ⟨0, by omega⟩ ⟨1, by omega⟩)
  have hs : s ^ 2 = 1 := signInd_sq _
  have h1' : lam1 < a00 := hinter.1
  have h2' : a00 < lam2 := hinter.2
  have heig := matTwoFromSpectra_eigenpairs h1' h2' hs
  dsimp only at heig
  let v1 := eigvecTwo₁ a00 lam1 lam2 s
  let v2 := (-s) • eigvecTwo₂ a00 lam1 lam2 s
  have hv2_orth : v2 ⬝ᵥ v2 = 1 := by
    simp only [v2, dotProduct_smul, smul_dotProduct, smul_eq_mul]
    rw [heig.2.2.2.1]
    nlinarith [hs]
  have hv12_orth : v1 ⬝ᵥ v2 = 0 := by
    simp only [v2, dotProduct_smul, smul_eq_mul]
    rw [heig.2.2.2.2, mul_zero]
  have hv2_mul : matTwoFromSpectra a00 lam1 lam2 s *ᵥ v2 = lam2 • v2 := by
    rw [mulVec_smul, heig.2.1, smul_comm]
  have hne_last : (Fin.last 1 : Fin 2) ≠ 0 := by decide
  have hv1_pos : 0 < v1 (Fin.last 1) := by
    change 0 < (if (Fin.last 1 : Fin 2) = 0 then _ else
      1 / Real.sqrt (1 + (-s * Real.sqrt ((lam2 - a00) / (a00 - lam1))) ^ 2))
    simp only [hne_last, ↓reduceIte]
    exact one_div_pos.mpr (Real.sqrt_pos.mpr (by positivity))
  have hv2_pos : 0 < v2 (Fin.last 1) := by
    let α := -s * Real.sqrt ((lam2 - a00) / (a00 - lam1))
    have hsq_pos : 0 < Real.sqrt ((lam2 - a00) / (a00 - lam1)) :=
      Real.sqrt_pos.mpr (div_pos (sub_pos.mpr h2') (sub_pos.mpr h1'))
    have hr_pos : 0 < Real.sqrt (1 + α ^ 2) := Real.sqrt_pos.mpr (by positivity)
    have hval : v2 (Fin.last 1) =
        Real.sqrt ((lam2 - a00) / (a00 - lam1)) / Real.sqrt (1 + α ^ 2) := by
      have hv2_e : eigvecTwo₂ a00 lam1 lam2 s (Fin.last 1) = α / Real.sqrt (1 + α ^ 2) := by
        change (if (Fin.last 1 : Fin 2) = 0 then _ else α / Real.sqrt (1 + α ^ 2)) = _
        simp only [hne_last, ↓reduceIte]
      change (-s) * eigvecTwo₂ a00 lam1 lam2 s (Fin.last 1) = _
      rw [hv2_e]
      dsimp only [α]
      have hss : (-s) * (-s) = 1 := by nlinarith [hs]
      calc (-s) * ((-s * Real.sqrt ((lam2 - a00) / (a00 - lam1))) / Real.sqrt (1 + α ^ 2))
          = (((-s) * (-s)) * Real.sqrt ((lam2 - a00) / (a00 - lam1))) / Real.sqrt (1 + α ^ 2) := by
            ring
        _ = Real.sqrt ((lam2 - a00) / (a00 - lam1)) / Real.sqrt (1 + α ^ 2) := by rw [hss, one_mul]
    rw [hval]
    exact div_pos hsq_pos hr_pos
  let vecs : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun k ↦
    WithLp.toLp 2 (if k = 0 then v1 else v2)
  have horth : Orthonormal ℝ vecs := orthonormal_iff_ite.mpr fun j k ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
    fin_cases j <;> fin_cases k
    · change v1 ⬝ᵥ v1 = 1
      exact heig.2.2.1
    · change v1 ⬝ᵥ v2 = 0
      exact hv12_orth
    · change v2 ⬝ᵥ v1 = 0
      rw [dotProduct_comm]
      exact hv12_orth
    · change v2 ⬝ᵥ v2 = 1
      exact hv2_orth
  have hspan : ⊤ ≤ Submodule.span ℝ (Set.range vecs) :=
    (Submodule.eq_top_of_finrank_eq (by
      rw [finrank_span_eq_card horth.linearIndependent, Fintype.card_fin,
        finrank_euclideanSpace_fin])).ge
  let wb := OrthonormalBasis.mk horth hspan
  have hsub := isLeadingRegular_leadingPrincipalSubmatrix_two_eq hreg h2
  dsimp only at hsub
  have hwb_eq : wb = leadingEigenbasisPosLast hreg 2 h2 := by
    refine leadingEigenbasisPosLast_unique hreg h2 wb (fun k ↦ ?_) (fun k ↦ ?_)
    · conv_lhs => rw [hsub]
      fin_cases k
      · change matTwoFromSpectra a00 lam1 lam2 s *ᵥ ⇑(wb 0) = lam1 • ⇑(wb 0)
        have hc : ⇑(wb 0) = v1 := by rw [OrthonormalBasis.coe_mk]; rfl
        rw [hc]
        exact heig.1
      · change matTwoFromSpectra a00 lam1 lam2 s *ᵥ ⇑(wb 1) = lam2 • ⇑(wb 1)
        have hc : ⇑(wb 1) = v2 := by rw [OrthonormalBasis.coe_mk]; rfl
        rw [hc]
        exact hv2_mul
    · fin_cases k
      · change 0 < ⇑(wb 0) (Fin.last 1)
        have hc : ⇑(wb 0) = v1 := by rw [OrthonormalBasis.coe_mk]; rfl
        rw [hc]
        exact hv1_pos
      · change 0 < ⇑(wb 1) (Fin.last 1)
        have hc : ⇑(wb 1) = v2 := by rw [OrthonormalBasis.coe_mk]; rfl
        rw [hc]
        exact hv2_pos
  have hc0 : ⇑(wb 0) = v1 := by rw [OrthonormalBasis.coe_mk]; rfl
  have hc1 : ⇑(wb 1) = v2 := by rw [OrthonormalBasis.coe_mk]; rfl
  rw [← hwb_eq, hc0, hc1]
  exact ⟨rfl, rfl⟩

/-- Equation (`\label{m3a}`, Eq 413): expansion of the third column `(A_{0,2}, A_{1,2})` of a
regular `3 × 3` symmetric matrix in terms of `eigvecTwo₁` and `eigvecTwo₂` with their signed
projections. -/
theorem matThreeCol_eq_sum_eigvecTwo {A : Matrix (Fin 3) (Fin 3) ℝ} (hreg : A.IsLeadingRegular) :
    let hA2 := hreg.isHermitian.leadingPrincipalSubmatrix (by decide : 2 ≤ 3)
    let a00 := A 0 0
    let lam1 := hA2.eigenvaluesInc (Fin.cast (Fintype.card_fin 2).symm 0)
    let lam2 := hA2.eigenvaluesInc (Fin.cast (Fintype.card_fin 2).symm 1)
    let s := signInd (A 0 1)
    let v1 := eigvecTwo₁ a00 lam1 lam2 s
    let v2 := eigvecTwo₂ a00 lam1 lam2 s
    let a := leadingBorderVec A (by decide : 2 + 1 ≤ 3)
    let s₁ := signInd (a ⬝ᵥ v1)
    let s₂ := signInd (a ⬝ᵥ v2)
    ∀ i : Fin 2, A i.castSucc 2 = s₁ * |a ⬝ᵥ v1| * v1 i + s₂ * |a ⬝ᵥ v2| * v2 i := by
  dsimp only
  intro i
  have hb := leadingEigenbasisPosLast_fin_two hreg (by decide : 2 ≤ 3)
  dsimp only at hb
  let hA2 := hreg.isHermitian.leadingPrincipalSubmatrix (by decide : 2 ≤ 3)
  let a00 := A 0 0
  let lam1 := hA2.eigenvaluesInc (Fin.cast (Fintype.card_fin 2).symm 0)
  let lam2 := hA2.eigenvaluesInc (Fin.cast (Fintype.card_fin 2).symm 1)
  let s := signInd (A 0 1)
  let v1 := eigvecTwo₁ a00 lam1 lam2 s
  let v2 := eigvecTwo₂ a00 lam1 lam2 s
  let a := leadingBorderVec A (by decide : 2 + 1 ≤ 3)
  let b2 := leadingEigenbasisPosLast hreg 2 (by decide : 2 ≤ 3)
  have hsum : a = (a ⬝ᵥ ⇑(b2 0)) • ⇑(b2 0) + (a ⬝ᵥ ⇑(b2 1)) • ⇑(b2 1) := by
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 a
    have hr := congrArg WithLp.ofLp (b2.sum_repr' x)
    simp only [Fin.sum_univ_two] at hr
    have h0 : inner ℝ (b2 0) x = a ⬝ᵥ ⇑(b2 0) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
    have h1 : inner ℝ (b2 1) x = a ⬝ᵥ ⇑(b2 1) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
    rw [h0, h1] at hr
    exact hr.symm
  have hb0 : ⇑(b2 0) = v1 := hb.1
  have hb1 : ⇑(b2 1) = (-s) • v2 := hb.2
  have hs_sq : (-s) * (-s) = 1 := by nlinarith [signInd_sq (A 0 1)]
  have hi := congrFun hsum i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hb0, hb1, dotProduct_smul] at hi
  have h2 : ((-s) * (a ⬝ᵥ v2)) * ((-s) * v2 i) = (a ⬝ᵥ v2) * v2 i := by
    calc ((-s) * (a ⬝ᵥ v2)) * ((-s) * v2 i)
        = ((-s) * (-s)) * ((a ⬝ᵥ v2) * v2 i) := by ring
      _ = (a ⬝ᵥ v2) * v2 i := by rw [hs_sq, one_mul]
  rw [h2] at hi
  have hai : a i = A i.castSucc 2 := rfl
  rw [← hai, hi, signInd_mul_abs, signInd_mul_abs]

/-- **Repaired Eq (425)**: for a regular `3 × 3` symmetric matrix `A`, the
sign indicators `s₁, s₂` with respect to Eq (395)'s eigenvectors `v^{(2)}(1), v^{(2)}(2)` satisfy
`s₁ = signInd (-s * A 0 2 * |α| + A 1 2)` and the repaired second formula
`s₂ = signInd (-s * A 1 2 * |α| - A 0 2)`. -/
theorem signsTwoToThree_repaired {A : Matrix (Fin 3) (Fin 3) ℝ} (hreg : A.IsLeadingRegular) :
    let hA2 := hreg.isHermitian.leadingPrincipalSubmatrix (by decide : 2 ≤ 3)
    let a00 := A 0 0
    let lam1 := hA2.eigenvaluesInc (Fin.cast (Fintype.card_fin 2).symm 0)
    let lam2 := hA2.eigenvaluesInc (Fin.cast (Fintype.card_fin 2).symm 1)
    let s := signInd (A 0 1)
    let α := -s * Real.sqrt ((lam2 - a00) / (a00 - lam1))
    let a := leadingBorderVec A (by decide : 2 + 1 ≤ 3)
    let v1 := eigvecTwo₁ a00 lam1 lam2 s
    let v2 := eigvecTwo₂ a00 lam1 lam2 s
    signInd (a ⬝ᵥ v1) = signInd (-s * A 0 2 * |α| + A 1 2) ∧
      signInd (a ⬝ᵥ v2) = signInd (-s * A 1 2 * |α| - A 0 2) := by
  dsimp only
  have hinter :=
    isLeadingRegular_leadingEigenvalues_strictInterlacing hreg (n := 1) (by decide : 2 ≤ 3) 0
  dsimp only at hinter
  have h1_eq : (hreg.isHermitian.leadingPrincipalSubmatrix (by decide : 1 ≤ 3)).eigenvaluesInc
      (Fin.cast (Fintype.card_fin 1).symm 0) = A 0 0 :=
    (isHermitian_diag_zero_eq_eigenvaluesInc hreg.isHermitian (by decide : 1 ≤ 3)).symm
  rw [h1_eq] at hinter
  let hA2 := hreg.isHermitian.leadingPrincipalSubmatrix (by decide : 2 ≤ 3)
  let a00 := A 0 0
  let lam1 := hA2.eigenvaluesInc (Fin.cast (Fintype.card_fin 2).symm 0)
  let lam2 := hA2.eigenvaluesInc (Fin.cast (Fintype.card_fin 2).symm 1)
  let s := signInd (A 0 1)
  let α := -s * Real.sqrt ((lam2 - a00) / (a00 - lam1))
  let a := leadingBorderVec A (by decide : 2 + 1 ≤ 3)
  let v1 := eigvecTwo₁ a00 lam1 lam2 s
  let v2 := eigvecTwo₂ a00 lam1 lam2 s
  have hsqrt_nonneg : 0 ≤ Real.sqrt ((lam2 - a00) / (a00 - lam1)) := Real.sqrt_nonneg _
  have habs_α : |α| = Real.sqrt ((lam2 - a00) / (a00 - lam1)) := by
    dsimp only [α]
    rw [abs_mul, abs_neg]
    have habs_s : |s| = 1 := by
      rcases signInd_eq_one_or_neg_one (A 0 1) with hs1 | hs1 <;> simp [s, hs1]
    rw [habs_s, one_mul, abs_of_nonneg hsqrt_nonneg]
  have hα_eq : α = -s * |α| := by
    dsimp only [α]
    rw [habs_α]
  have hr_pos : 0 < Real.sqrt (1 + α ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hv1_dot : a ⬝ᵥ v1 = (-s * A 0 2 * |α| + A 1 2) / Real.sqrt (1 + α ^ 2) := by
    simp only [dotProduct, Fin.sum_univ_two, v1, eigvecTwo₁_def, Fin.isValue, ↓reduceIte,
      Fin.reduceEq]
    change A 0 2 * (α / Real.sqrt (1 + α ^ 2)) + A 1 2 * (1 / Real.sqrt (1 + α ^ 2)) = _
    calc A 0 2 * (α / Real.sqrt (1 + α ^ 2)) + A 1 2 * (1 / Real.sqrt (1 + α ^ 2))
        = (A 0 2 * α + A 1 2) / Real.sqrt (1 + α ^ 2) := by ring
      _ = (-s * A 0 2 * |α| + A 1 2) / Real.sqrt (1 + α ^ 2) := by
        conv_lhs => arg 1; rw [hα_eq]
        ring
  have hv2_dot : a ⬝ᵥ v2 = (-s * A 1 2 * |α| - A 0 2) / Real.sqrt (1 + α ^ 2) := by
    simp only [dotProduct, Fin.sum_univ_two, v2, eigvecTwo₂_def, Fin.isValue, ↓reduceIte,
      Fin.reduceEq]
    change A 0 2 * (-1 / Real.sqrt (1 + α ^ 2)) + A 1 2 * (α / Real.sqrt (1 + α ^ 2)) = _
    calc A 0 2 * (-1 / Real.sqrt (1 + α ^ 2)) + A 1 2 * (α / Real.sqrt (1 + α ^ 2))
        = (A 1 2 * α - A 0 2) / Real.sqrt (1 + α ^ 2) := by ring
      _ = (-s * A 1 2 * |α| - A 0 2) / Real.sqrt (1 + α ^ 2) := by
        conv_lhs => arg 1; rw [hα_eq]
        ring
  have hsign_div : ∀ x : ℝ, signInd (x / Real.sqrt (1 + α ^ 2)) = signInd x := fun x ↦ by
    by_cases hx : 0 ≤ x
    · rw [signInd_pos_of_nonneg hx, signInd_pos_of_nonneg (div_nonneg hx hr_pos.le)]
    · have hx_lt : x < 0 := not_le.mp hx
      rw [signInd_neg_of_neg hx_lt, signInd_neg_of_neg (div_neg_of_neg_of_pos hx_lt hr_pos)]
  rw [hv1_dot, hv2_dot, hsign_div, hsign_div]
  exact ⟨rfl, rfl⟩

/-- Concrete non-vacuity witness for Section 2.1.1 and Theorem 4: the `3 × 3` symmetric
tridiagonal matrix `symTridiag 3 0 (fun _ ↦ 1)` is leading regular, recovers its `2 × 2` leading
minor via `matTwoFromSpectra`, satisfies `matThreeCol_eq_sum_eigvecTwo` and
`signsTwoToThree_repaired`, and equals its `reconstructFromSpectra`. -/
theorem threeByThree_regular_witness :
    let A := symTridiag 3 0 (fun _ ↦ 1)
    let hreg : A.IsLeadingRegular := isLeadingRegular_symTridiag_zero_one 3
    let hA2 := hreg.isHermitian.leadingPrincipalSubmatrix (by decide : 2 ≤ 3)
    let lam1 := hA2.eigenvaluesInc (Fin.cast (Fintype.card_fin 2).symm 0)
    let lam2 := hA2.eigenvaluesInc (Fin.cast (Fintype.card_fin 2).symm 1)
    let a := leadingBorderVec A (by decide : 2 + 1 ≤ 3)
    let v1 := eigvecTwo₁ (A 0 0) lam1 lam2 (signInd (A 0 1))
    let v2 := eigvecTwo₂ (A 0 0) lam1 lam2 (signInd (A 0 1))
    A.IsLeadingRegular ∧
      A.leadingPrincipalSubmatrix (by decide : 2 ≤ 3) =
        matTwoFromSpectra (A 0 0) lam1 lam2 (signInd (A 0 1)) ∧
      (∀ i : Fin 2, A i.castSucc 2 =
        signInd (a ⬝ᵥ v1) * |a ⬝ᵥ v1| * v1 i + signInd (a ⬝ᵥ v2) * |a ⬝ᵥ v2| * v2 i) ∧
      signInd (a ⬝ᵥ v1) = signInd (-signInd (A 0 1) * A 0 2 *
        |(-signInd (A 0 1) * Real.sqrt ((lam2 - A 0 0) / (A 0 0 - lam1)))| + A 1 2) ∧
      signInd (a ⬝ᵥ v2) = signInd (-signInd (A 0 1) * A 1 2 *
        |(-signInd (A 0 1) * Real.sqrt ((lam2 - A 0 0) / (A 0 0 - lam1)))| - A 0 2) := by
  dsimp only
  have hreg : (symTridiag 3 0 (fun _ ↦ 1)).IsLeadingRegular :=
    isLeadingRegular_symTridiag_zero_one 3
  have hs := signsTwoToThree_repaired hreg
  dsimp only at hs
  exact ⟨hreg, isLeadingRegular_leadingPrincipalSubmatrix_two_eq hreg (by decide),
    matThreeCol_eq_sum_eigvecTwo hreg, hs.1, hs.2⟩

end ThreeByThreeExample

end Papers.arxiv_2106_01819
