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

public import Papers.arxiv_2106_01819.PentadiagonalLines

import PaperLib.Analysis.Analytic.ZeroSet
import Mathlib.Analysis.Analytic.Constructions

/-!
# Pentadiagonal Conic-Section Reconstruction, Genericity, and Commuting Subtleties

This module formalizes Section 3.2.2 (`\label{subsec:pentaconicsection}`, lines 565–599,
Figs. `conic.pdf` and `comparison.pdf`) of Maciążek–Smilansky (`arXiv:2106.01819`) under standard
Lean axioms on canonical `Matrix`, `OrthonormalBasis`, `Matrix.bandedSymmSubmodule`,
`conicFirstForm`, `conicInvForm`, `pentaCommutesCondition`, `pentaLineSolutions`, and
`stepAlgSolutions` carriers:

1. **Conic equations**:
   `isBanded_two_conic_equations`, `pentaConicSolutions`, antipodal invariance,
   `pentaLineSolutions ⊆ pentaConicSolutions`, and regular diagonal shifts.
2. **Non-commuting uniqueness & commuting classification (Fig. `conic.pdf`)**:
   `single_conic_circle_card_le_four`, `noncommute_symm_conic_circle_eq_antipodal`,
   `pentaConicSolutions_eq_antipodal_of_not_commute`, `repaired_conic_noncommute_unique`,
   `commute_nonscalar_symm_eq_smul_add_smul_one`, and `{0, 2, 4}` cardinality when `Q₁` or `Q₂`
   is non-scalar (`counterexample_eq590_commuting_conics_two_points` treats `2`).
3. **`n = 2` four-point intersection and `n ≥ 3` genericity**:
   `pentaCommutesCondition_fin_two`, `pentaConicSolutions_fin_two_eq_pentaLineSolutions`, and
   real-analytic genericity (`addHaar_pentaCommutesCondition_eq_zero`,
   `conic_noncommute_generic_banded`).
4. **Strict inclusion `PentaAlphaCondition → pentaCommutesCondition` (`comparison.pdf`)**:
   `pentaCommutesCondition_of_pentaAlphaCondition` and the `5 × 5` integer witness
   `pentaComparisonFive` (`det A^{(4)} = 9`, `Q₁ = diag(2, 5)`, `Q₂ = diag(1, 2 / 9)`).

## Source correspondence & formalization notes

* `Inversion.tex` (`arXiv:2106.01819`), Section 3.2.2 (lines
  565–599): `\label{circle}`, Fig. `\ref{fig:conic}`,
  `\label{penta-degenerate}` (Eq 590), line 592, and Fig. `\ref{fig:penta-comparison}`.
* Commuting conics need not yield four intersection points
  (`counterexample_eq590_commuting_conics_two_points` in
  `Papers/arxiv_2106_01819/Counterexamples.lean`), and two scalar conics degenerate to the circle;
  `pentaConicSolutions_card_le_four_of_nonscalar` assumes `Q₁` or `Q₂` is non-scalar.
-/

public section

open scoped BigOperators
open Finset MeasureTheory Polynomial

namespace Papers.arxiv_2106_01819

open Matrix

/-! ### Internal Basis and Quadratic-Form Helpers -/

private lemma sum_basis_apply_smul_eq {n : ℕ}
    (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) (x : Fin n → ℝ) :
    ∑ r : Fin n, (x ⬝ᵥ ⇑(b r)) • (⇑(b r) : Fin n → ℝ) = x := by
  have hlp := congrArg WithLp.ofLp (b.sum_repr' (WithLp.toLp 2 x))
  simp only [WithLp.ofLp_sum, WithLp.ofLp_smul] at hlp
  exact (Finset.sum_congr rfl fun r _ ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]).symm.trans hlp

private lemma fin_two_repr_basis (b : OrthonormalBasis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)))
    (w : Fin 2 → ℝ) : w = (w ⬝ᵥ ⇑(b 0)) • ⇑(b 0) + (w ⬝ᵥ ⇑(b 1)) • ⇑(b 1) := by
  have hs := (sum_basis_apply_smul_eq b w).symm; rwa [Fin.sum_univ_two] at hs

private lemma dotProduct_self_eq_sum_padTailTwo {n : ℕ} (h2 : 2 ≤ n)
    (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) (u : Fin 2 → ℝ) :
    u ⬝ᵥ u = ∑ r : Fin n, (padTailTwo h2 u ⬝ᵥ ⇑(b r)) ^ 2 := by
  have hs := dotProduct_self_eq_sum_orthonormalBasis b (padTailTwo h2 u)
  rw [padTailTwo_dotProduct h2 u _, tailVecTwo_padTailTwo h2 u] at hs
  simpa [dotProduct, Fin.sum_univ_two] using hs

private lemma ne_neg_of_ne_zero {m : ℕ} {u : Fin m → ℝ} (hu : u ≠ 0) : u ≠ -u := fun h ↦ hu <| by
  ext i; have hi := congrFun h i; simp only [Pi.neg_apply, Pi.zero_apply] at hi ⊢; linarith

private def tailSubTwo {n : ℕ} (h2 : 2 ≤ n) (M : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  M.submatrix (fun i : Fin 2 ↦ ⟨n - 2 + i.1, by omega⟩) fun j : Fin 2 ↦ ⟨n - 2 + j.1, by omega⟩

private lemma dotProduct_tailSubTwo_mulVec {n : ℕ} (h2 : 2 ≤ n) (M : Matrix (Fin n) (Fin n) ℝ)
    (u : Fin 2 → ℝ) :
    u ⬝ᵥ (tailSubTwo h2 M *ᵥ u) = padTailTwo h2 u ⬝ᵥ (M *ᵥ padTailTwo h2 u) := by
  have hidx : (⟨n - 2 + 1, by omega⟩ : Fin n) = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp; omega)
  rw [padTailTwo_dotProduct h2]; simp only [tailVecTwo_apply, mulVec]
  simp_rw [dotProduct_comm _ (padTailTwo h2 u), padTailTwo_dotProduct h2, tailVecTwo_apply]
  simp only [dotProduct, Fin.sum_univ_two, mulVec, tailSubTwo, submatrix_apply,
    Fin.val_zero, add_zero, Fin.val_one, hidx]; ring

private lemma conicFirstForm_eq_tailSubTwo_add {N n : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (hn : n + 1 ≤ N) (h2 : 2 ≤ n) :
    conicFirstForm A hn h2 = tailSubTwo h2 (A.leadingPrincipalSubmatrix (Nat.le_of_succ_le hn)) +
      A ⟨n, hn⟩ ⟨n, hn⟩ • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [conicFirstForm_apply, tailSubTwo, leadingPrincipalSubmatrix_apply]

private lemma conicFirstForm_isHermitian {N n : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : A.IsHermitian) (hn : n + 1 ≤ N) (h2 : 2 ≤ n) :
    (conicFirstForm A hn h2).IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [conicFirstForm_apply, (isHermitian_iff_isSymm.mp hA).apply]

private lemma conicInvForm_isHermitian {N n : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : A.IsHermitian) (hn : n ≤ N) (h2 : 2 ≤ n) : (conicInvForm A hn h2).IsHermitian := by
  have hinv := (hA.leadingPrincipalSubmatrix hn).inv
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [conicInvForm_apply, (isHermitian_iff_isSymm.mp hinv).apply]

private lemma eigenvalues_ne_zero_of_det_ne_zero {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hdet : M.det ≠ 0) {b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))}
    {lam : Fin n → ℝ} (hb : ∀ r : Fin n, M *ᵥ ⇑(b r) = lam r • ⇑(b r)) (r : Fin n) :
    lam r ≠ 0 := fun hz ↦ (b.orthonormal.ne_zero r) <| WithLp.ofLp_injective 2 <| by
  have h := congrArg (M⁻¹ *ᵥ ·) (by rw [hb r, hz, zero_smul] : M *ᵥ ⇑(b r) = 0)
  rwa [mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet), one_mulVec,
    mulVec_zero] at h

/-! ### 1. Pentadiagonal Conic Equations -/

section ConicEquations

private lemma dotProduct_conicFirstForm_eq_sum_eigenbasis {N n : ℕ}
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsHermitian) (hn : n + 1 ≤ N) (h2 : 2 ≤ n)
    {b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))} {lam : Fin n → ℝ}
    (hb : ∀ r : Fin n, A.leadingPrincipalSubmatrix (Nat.le_of_succ_le hn) *ᵥ ⇑(b r) =
      lam r • ⇑(b r)) (u : Fin 2 → ℝ) :
    u ⬝ᵥ (conicFirstForm A hn h2 *ᵥ u) =
      ∑ r : Fin n, (lam r + leadingTraceDiff A hn) * (padTailTwo h2 u ⬝ᵥ ⇑(b r)) ^ 2 := by
  rw [conicFirstForm_eq_tailSubTwo_add, ← isHermitian_leadingTraceDiff_eq_diag hA hn, add_mulVec,
    smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul,
    dotProduct_tailSubTwo_mulVec, dotProduct_mulVec_eq_sum_eigenbasis hb,
    dotProduct_self_eq_sum_padTailTwo h2 b u, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun r _ ↦ by ring

private lemma dotProduct_conicInvForm_eq_sum_eigenbasis {N n : ℕ}
    {A : Matrix (Fin N) (Fin N) ℝ} (hn : n + 1 ≤ N) (h2 : 2 ≤ n)
    (hdet : (A.leadingPrincipalSubmatrix (Nat.le_of_succ_le hn)).det ≠ 0)
    {b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))} {lam : Fin n → ℝ}
    (hb : ∀ r : Fin n, A.leadingPrincipalSubmatrix (Nat.le_of_succ_le hn) *ᵥ ⇑(b r) =
      lam r • ⇑(b r)) (u : Fin 2 → ℝ) :
    u ⬝ᵥ (conicInvForm A (Nat.le_of_succ_le hn) h2 *ᵥ u) =
      ∑ r : Fin n, (padTailTwo h2 u ⬝ᵥ ⇑(b r)) ^ 2 / lam r := by
  rw [show conicInvForm A (Nat.le_of_succ_le hn) h2 =
      tailSubTwo h2 ((A.leadingPrincipalSubmatrix (Nat.le_of_succ_le hn))⁻¹) from rfl,
    dotProduct_tailSubTwo_mulVec]
  exact (dotProduct_inv_mulVec_eq_sum_eigenbasis hb
    (eigenvalues_ne_zero_of_det_ne_zero hdet hb) (padTailTwo h2 u)).2

/-- **Conic equations**:
for a `(2, 2)`-banded real symmetric matrix `A` with `2 ≤ n`, `n + 1 ≤ N`, and invertible
`A^{(n)}`, the trailing 2-tail `u = tailVecTwo h2 (leadingBorderVec A hn)` satisfies the circle
and both conic quadratic equations, in both trace/determinant form and spectral eigenbasis
form. -/
theorem isBanded_two_conic_equations {N n : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : A.IsHermitian) (hAb : A.IsBanded 2 2) (h2 : 2 ≤ n) (hn : n + 1 ≤ N)
    (hdet : (A.leadingPrincipalSubmatrix (Nat.le_of_succ_le hn)).det ≠ 0)
    {b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))} {lam : Fin n → ℝ}
    (hb : ∀ r : Fin n, A.leadingPrincipalSubmatrix (Nat.le_of_succ_le hn) *ᵥ ⇑(b r) =
      lam r • ⇑(b r)) :
    let u := tailVecTwo h2 (leadingBorderVec A hn); let h := leadingTraceDiff A hn
    let Rsq := leadingBorderNormSq A hn; let Q₁ := conicFirstForm A hn h2
    let Q₂ := conicInvForm A (Nat.le_of_succ_le hn) h2
    let ρ₁ := ((A.leadingPrincipalSubmatrix hn ^ 3).trace -
      (A.leadingPrincipalSubmatrix (Nat.le_of_succ_le hn) ^ 3).trace - h ^ 3) / 3
    let ρ₂ := h - (A.leadingPrincipalSubmatrix hn).det /
      (A.leadingPrincipalSubmatrix (Nat.le_of_succ_le hn)).det
    (∀ r : Fin n, lam r ≠ 0) ∧ u ⬝ᵥ u = Rsq ∧ u ⬝ᵥ (Q₁ *ᵥ u) = ρ₁ ∧
      u ⬝ᵥ (Q₁ *ᵥ u) = ∑ r : Fin n, (lam r + h) * (padTailTwo h2 u ⬝ᵥ ⇑(b r)) ^ 2 ∧
      u ⬝ᵥ (Q₂ *ᵥ u) = ρ₂ ∧
      u ⬝ᵥ (Q₂ *ᵥ u) = ∑ r : Fin n, (padTailTwo h2 u ⬝ᵥ ⇑(b r)) ^ 2 / lam r := by
  dsimp only; have hpad := (isBanded_two_leadingBorderVec_eq_padTailTwo hAb h2 hn).symm
  have hcircle : tailVecTwo h2 (leadingBorderVec A hn) ⬝ᵥ
      tailVecTwo h2 (leadingBorderVec A hn) = leadingBorderNormSq A hn := by
    simpa [dotProduct, Fin.sum_univ_two, sq] using isBanded_two_tailVecTwo_normSq_eq hA hAb h2 hn
  refine ⟨eigenvalues_ne_zero_of_det_ne_zero hdet hb, hcircle, ?_,
    dotProduct_conicFirstForm_eq_sum_eigenbasis hA hn h2 hb _, ?_,
    dotProduct_conicInvForm_eq_sum_eigenbasis hn h2 hdet hb _⟩
  · rw [conicFirstForm_eq_tailSubTwo_add, ← isHermitian_leadingTraceDiff_eq_diag hA hn,
      add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul,
      dotProduct_tailSubTwo_mulVec, hpad, hcircle]
    have hcub := isHermitian_leadingBorderVec_cubic_eq_trace hA hn; dsimp only at hcub
    rw [← isHermitian_leadingBorderNormSq_eq_dotProduct hA hn] at hcub; linarith
  · rw [show conicInvForm A (Nat.le_of_succ_le hn) h2 =
        tailSubTwo h2 ((A.leadingPrincipalSubmatrix (Nat.le_of_succ_le hn))⁻¹) from rfl,
      dotProduct_tailSubTwo_mulVec, hpad]
    exact isHermitian_leadingBorderVec_inv_eq_det hA hn hdet

/-- Planar solution set of the pentadiagonal circle and two conic equations at step `n` (`2 ≤
n`, `n + 1 ≤ N`). -/
noncomputable def pentaConicSolutions {N n : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (hn : n + 1 ≤ N) (h2 : 2 ≤ n) : Set (Fin 2 → ℝ) :=
  let hn₀ : n ≤ N := Nat.le_of_succ_le hn; let h := leadingTraceDiff A hn
  {u : Fin 2 → ℝ | u ⬝ᵥ u = leadingBorderNormSq A hn ∧
    u ⬝ᵥ (conicFirstForm A hn h2 *ᵥ u) = ((A.leadingPrincipalSubmatrix hn ^ 3).trace -
      (A.leadingPrincipalSubmatrix hn₀ ^ 3).trace - h ^ 3) / 3 ∧
    u ⬝ᵥ (conicInvForm A hn₀ h2 *ᵥ u) =
      h - (A.leadingPrincipalSubmatrix hn).det / (A.leadingPrincipalSubmatrix hn₀).det}

theorem pentaConicSolutions_def {N n : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (hn : n + 1 ≤ N) (h2 : 2 ≤ n) :
    pentaConicSolutions A hn h2 =
      {u : Fin 2 → ℝ | u ⬝ᵥ u = leadingBorderNormSq A hn ∧
        u ⬝ᵥ (conicFirstForm A hn h2 *ᵥ u) = ((A.leadingPrincipalSubmatrix hn ^ 3).trace -
          (A.leadingPrincipalSubmatrix (Nat.le_of_succ_le hn) ^ 3).trace -
          leadingTraceDiff A hn ^ 3) / 3 ∧
        u ⬝ᵥ (conicInvForm A (Nat.le_of_succ_le hn) h2 *ᵥ u) = leadingTraceDiff A hn -
          (A.leadingPrincipalSubmatrix hn).det /
            (A.leadingPrincipalSubmatrix (Nat.le_of_succ_le hn)).det} := by rfl

@[simp, grind =]
theorem mem_pentaConicSolutions_iff {N n : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    {hn : n + 1 ≤ N} {h2 : 2 ≤ n} {u : Fin 2 → ℝ} :
    u ∈ pentaConicSolutions A hn h2 ↔ u ⬝ᵥ u = leadingBorderNormSq A hn ∧
      u ⬝ᵥ (conicFirstForm A hn h2 *ᵥ u) = ((A.leadingPrincipalSubmatrix hn ^ 3).trace -
        (A.leadingPrincipalSubmatrix (Nat.le_of_succ_le hn) ^ 3).trace -
        leadingTraceDiff A hn ^ 3) / 3 ∧
      u ⬝ᵥ (conicInvForm A (Nat.le_of_succ_le hn) h2 *ᵥ u) = leadingTraceDiff A hn -
        (A.leadingPrincipalSubmatrix hn).det /
          (A.leadingPrincipalSubmatrix (Nat.le_of_succ_le hn)).det := by rfl

/-- Antipodal symmetry of `pentaConicSolutions`: `-u` solves the circle and conic equations if
and only if `u` does. -/
theorem neg_mem_pentaConicSolutions_iff {N n : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    {hn : n + 1 ≤ N} {h2 : 2 ≤ n} {u : Fin 2 → ℝ} :
    -u ∈ pentaConicSolutions A hn h2 ↔ u ∈ pentaConicSolutions A hn h2 := by
  simp only [mem_pentaConicSolutions_iff, neg_dotProduct, dotProduct_neg, mulVec_neg, neg_neg]

/-- For a `(2, 2)`-banded real symmetric matrix `A` with invertible `A^{(n)}`, the true trailing
2-tail `tailVecTwo h2 (leadingBorderVec A hn)` lies in `pentaConicSolutions A hn h2`. -/
theorem tailVecTwo_mem_pentaConicSolutions {N n : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : A.IsHermitian) (hAb : A.IsBanded 2 2) (h2 : 2 ≤ n) (hn : n + 1 ≤ N)
    (hdet : (A.leadingPrincipalSubmatrix (Nat.le_of_succ_le hn)).det ≠ 0) :
    tailVecTwo h2 (leadingBorderVec A hn) ∈ pentaConicSolutions A hn h2 := by
  have heq := isBanded_two_conic_equations hA hAb h2 hn hdet
    (hA.leadingPrincipalSubmatrix (Nat.le_of_succ_le hn)).mulVec_eigenvectorBasisInc
  exact mem_pentaConicSolutions_iff.mpr ⟨heq.2.1, heq.2.2.1, heq.2.2.2.2.1⟩

/-- Every solution of `pentaLineSolutions h2 b xi` (for any eigenbasis `b` of `A^{(n)}` and
`xi r = |leadingBorderVec A hn ⬝ᵥ ⇑(b r)|`) lies in `pentaConicSolutions A hn h2`. -/
theorem pentaLineSolutions_subset_pentaConicSolutions {N n : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : A.IsHermitian) (hAb : A.IsBanded 2 2) (h2 : 2 ≤ n) (hn : n + 1 ≤ N)
    (hdet : (A.leadingPrincipalSubmatrix (Nat.le_of_succ_le hn)).det ≠ 0)
    (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) {lam : Fin n → ℝ}
    (hb : ∀ r : Fin n, A.leadingPrincipalSubmatrix (Nat.le_of_succ_le hn) *ᵥ ⇑(b r) =
      lam r • ⇑(b r)) :
    pentaLineSolutions h2 b (fun r ↦ |leadingBorderVec A hn ⬝ᵥ ⇑(b r)|) ⊆
      pentaConicSolutions A hn h2 := fun u hu ↦ by
  have hsq (r : Fin n) : (padTailTwo h2 u ⬝ᵥ ⇑(b r)) ^ 2 =
      (leadingBorderVec A hn ⬝ᵥ ⇑(b r)) ^ 2 := by
    rw [padTailTwo_dotProduct h2 u ⇑(b r), ← sq_abs, mem_pentaLineSolutions_iff.mp hu r, sq_abs]
  have hsq₀ (r : Fin n) : (padTailTwo h2 u ⬝ᵥ ⇑(b r)) ^ 2 =
      (padTailTwo h2 (tailVecTwo h2 (leadingBorderVec A hn)) ⬝ᵥ ⇑(b r)) ^ 2 := by
    rw [← isBanded_two_leadingBorderVec_eq_padTailTwo hAb h2 hn, hsq r]
  have heq := isBanded_two_conic_equations hA hAb h2 hn hdet hb
  refine mem_pentaConicSolutions_iff.mpr ⟨?_, ?_, ?_⟩
  · rw [dotProduct_self_eq_sum_padTailTwo h2 b u, Finset.sum_congr rfl fun r _ ↦ hsq r,
      ← dotProduct_self_eq_sum_orthonormalBasis b (leadingBorderVec A hn),
      ← isHermitian_leadingBorderNormSq_eq_dotProduct hA hn]
  · rw [dotProduct_conicFirstForm_eq_sum_eigenbasis hA hn h2 hb u,
      Finset.sum_congr rfl fun r _ ↦ congrArg _ (hsq₀ r), ← heq.2.2.2.1, heq.2.2.1]
  · rw [dotProduct_conicInvForm_eq_sum_eigenbasis hn h2 hdet hb u,
      Finset.sum_congr rfl fun r _ ↦ congrArg (· / lam r) (hsq₀ r), ← heq.2.2.2.2.2,
      heq.2.2.2.2.1]

/-- Diagonal shift preserving `(2, 2)`-bandedness: for any `(2, 2)`-banded real symmetric matrix
`A`, there exists a scalar shift `c : ℝ` such that `A + c • 1` remains Hermitian and
`(2, 2)`-banded, preserves `leadingBorderVec` and `IsLeadingRegular`, and has nonzero determinant
on every leading principal minor `n ≤ N`. -/
theorem isBanded_two_exists_shift_all_leading_det_ne_zero {N : ℕ}
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsHermitian) (hAb : A.IsBanded 2 2) :
    ∃ c : ℝ,
      (A + c • (1 : Matrix (Fin N) (Fin N) ℝ)).IsHermitian ∧
        (A + c • (1 : Matrix (Fin N) (Fin N) ℝ)).IsBanded 2 2 ∧
        (∀ (n : ℕ) (hn : n + 1 ≤ N), leadingBorderVec (A + c • 1) hn = leadingBorderVec A hn) ∧
        ((A + c • 1).IsLeadingRegular ↔ A.IsLeadingRegular) ∧
        (∀ (n : ℕ) (hn : n ≤ N), ((A + c • 1).leadingPrincipalSubmatrix hn).det ≠ 0) := by
  obtain ⟨c, hAc, hreg, hdet⟩ := isHermitian_exists_shift_all_leading_det_ne_zero hA
  exact ⟨c, hAc, fun i j hgt ↦ by
      simp [hAb i j hgt, Matrix.one_apply_ne (show i ≠ j by rintro rfl; omega)],
    (isHermitian_shift_smul_one_props hA c).1, hreg, fun n hn ↦ (hdet n hn).2⟩

end ConicEquations

/-! ### 2. Single-Conic, Non-Commuting Uniqueness, and Commuting Classification -/

section ConicClassification

/-- A `2 × 2` real symmetric matrix `Q` is non-scalar (`¬ ∃ c : ℝ, Q = c • 1`) if and only if
`Q 0 0 ≠ Q 1 1 ∨ Q 0 1 ≠ 0`. -/
theorem isHermitian_fin_two_nonscalar_iff {Q : Matrix (Fin 2) (Fin 2) ℝ} (hQ : Q.IsHermitian) :
    (¬ ∃ c : ℝ, Q = c • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ↔ Q 0 0 ≠ Q 1 1 ∨ Q 0 1 ≠ 0 := by
  have h10 : Q 1 0 = Q 0 1 := (isHermitian_iff_isSymm.mp hQ).apply 0 1
  refine ⟨fun hns ↦ ?_, fun h ⟨c, hc⟩ ↦ by subst hc; simp at h⟩
  by_contra h; push Not at h
  exact hns ⟨Q 0 0, by ext i j; fin_cases i <;> fin_cases j <;> simp [h10, h.1, h.2]⟩

private lemma eigenvalues_ne_of_nonscalar {Q : Matrix (Fin 2) (Fin 2) ℝ} (hQ : Q.IsHermitian)
    (hns : ¬ ∃ c : ℝ, Q = c • (1 : Matrix (Fin 2) (Fin 2) ℝ)) :
    hQ.eigenvaluesInc (Fin.cast (Fintype.card_fin 2).symm 0) ≠
      hQ.eigenvaluesInc (Fin.cast (Fintype.card_fin 2).symm 1) := fun heq ↦ by
  let lam := hQ.eigenvaluesInc (Fin.cast (Fintype.card_fin 2).symm 0)
  refine hns ⟨lam, ?_⟩; ext i j
  have hcol : Q *ᵥ Pi.single j (1 : ℝ) = lam • Pi.single j (1 : ℝ) := by
    have hsum := fin_two_repr_basis hQ.eigenvectorBasisInc (Pi.single j (1 : ℝ))
    conv_lhs => rw [hsum, mulVec_add, mulVec_smul, mulVec_smul, hQ.mulVec_eigenvectorBasisInc 0,
      hQ.mulVec_eigenvectorBasisInc 1, ← heq, smul_comm _ lam, smul_comm _ lam, ← smul_add,
      ← hsum]
  simpa [mulVec, dotProduct, Pi.single_apply, Matrix.one_apply, eq_comm] using congrFun hcol i

private lemma fin_two_eigen_coords_sq {Q : Matrix (Fin 2) (Fin 2) ℝ} (hQ : Q.IsHermitian)
    (hns : ¬ ∃ c : ℝ, Q = c • (1 : Matrix (Fin 2) (Fin 2) ℝ))
    {Rsq ρ : ℝ} {u : Fin 2 → ℝ} (hu_norm : u ⬝ᵥ u = Rsq) (hu_q : u ⬝ᵥ (Q *ᵥ u) = ρ) :
    let b := hQ.eigenvectorBasisInc
    let lam0 : ℝ := hQ.eigenvaluesInc (Fin.cast (Fintype.card_fin 2).symm 0)
    let lam1 : ℝ := hQ.eigenvaluesInc (Fin.cast (Fintype.card_fin 2).symm 1)
    (u ⬝ᵥ ⇑(b 0)) ^ 2 = (ρ - lam1 * Rsq) / (lam0 - lam1) ∧
      (u ⬝ᵥ ⇑(b 1)) ^ 2 = (lam0 * Rsq - ρ) / (lam0 - lam1) := by
  dsimp only; let b := hQ.eigenvectorBasisInc
  let lam0 : ℝ := hQ.eigenvaluesInc (Fin.cast (Fintype.card_fin 2).symm 0)
  let lam1 : ℝ := hQ.eigenvaluesInc (Fin.cast (Fintype.card_fin 2).symm 1)
  have hd : lam0 - lam1 ≠ 0 := sub_ne_zero.mpr (eigenvalues_ne_of_nonscalar hQ hns)
  have hnorm : (u ⬝ᵥ ⇑(b 0)) ^ 2 + (u ⬝ᵥ ⇑(b 1)) ^ 2 = Rsq := by
    have hs := (dotProduct_self_eq_sum_orthonormalBasis b u).symm
    rwa [Fin.sum_univ_two, hu_norm] at hs
  have hquad : lam0 * (u ⬝ᵥ ⇑(b 0)) ^ 2 + lam1 * (u ⬝ᵥ ⇑(b 1)) ^ 2 = ρ := by
    have hq := (dotProduct_mulVec_eq_sum_eigenbasis hQ.mulVec_eigenvectorBasisInc u).symm
    rwa [Fin.sum_univ_two, hu_q] at hq
  exact ⟨(eq_div_iff hd).mpr (by linear_combination hquad - lam1 * hnorm),
    (eq_div_iff hd).mpr (by linear_combination lam0 * hnorm - hquad)⟩

/-- Intersecting a circle `u ⬝ᵥ u = Rsq` with a single symmetric non-scalar conic
`u ⬝ᵥ (Q *ᵥ u) = ρ` (`¬ ∃ c : ℝ, Q = c • 1`) produces at most `4` points (`Fig. conic`). -/
theorem single_conic_circle_card_le_four {Q : Matrix (Fin 2) (Fin 2) ℝ} (hQ : Q.IsHermitian)
    (hns : ¬ ∃ c : ℝ, Q = c • (1 : Matrix (Fin 2) (Fin 2) ℝ)) (Rsq ρ : ℝ) :
    ∃ F : Finset (Fin 2 → ℝ),
      (↑F : Set (Fin 2 → ℝ)) = {u : Fin 2 → ℝ | u ⬝ᵥ u = Rsq ∧ u ⬝ᵥ (Q *ᵥ u) = ρ} ∧
      F.card ≤ 4 := by
  classical
  let b := hQ.eigenvectorBasisInc; let c₀ : Fin 2 → ℝ := ⇑(b 0); let c₁ : Fin 2 → ℝ := ⇑(b 1)
  let lam0 : ℝ := hQ.eigenvaluesInc (Fin.cast (Fintype.card_fin 2).symm 0)
  let lam1 : ℝ := hQ.eigenvaluesInc (Fin.cast (Fintype.card_fin 2).symm 1)
  let sx := Real.sqrt ((ρ - lam1 * Rsq) / (lam0 - lam1))
  let sy := Real.sqrt ((lam0 * Rsq - ρ) / (lam0 - lam1))
  let F₀ : Finset (Fin 2 → ℝ) :=
    {sx • c₀ + sy • c₁, sx • c₀ + (-sy) • c₁, (-sx) • c₀ + sy • c₁, (-sx) • c₀ + (-sy) • c₁}
  refine ⟨F₀.filter fun u ↦ u ⬝ᵥ u = Rsq ∧ u ⬝ᵥ (Q *ᵥ u) = ρ, ?_, ?_⟩
  · ext u; simp only [Finset.mem_coe, Finset.mem_filter, Set.mem_ofPred_eq, and_iff_right_iff_imp]
    rintro ⟨hu_norm, hu_q⟩; obtain ⟨hx_sq, hy_sq⟩ := fin_two_eigen_coords_sq hQ hns hu_norm hu_q
    have hx : u ⬝ᵥ c₀ = sx ∨ u ⬝ᵥ c₀ = -sx :=
      sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [Real.sq_sqrt (hx_sq ▸ sq_nonneg _), hx_sq])
    have hy : u ⬝ᵥ c₁ = sy ∨ u ⬝ᵥ c₁ = -sy :=
      sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [Real.sq_sqrt (hy_sq ▸ sq_nonneg _), hy_sq])
    have hu' : u = (u ⬝ᵥ c₀) • c₀ + (u ⬝ᵥ c₁) • c₁ := fin_two_repr_basis b u
    rw [hu']; rcases hx with h | h <;> rcases hy with k | k <;> { rw [h, k]; simp [F₀] }
  · exact (Finset.card_filter_le _ _).trans <| (Finset.card_insert_le _ _).trans <|
      Nat.succ_le_succ <| (Finset.card_insert_le _ _).trans <| Nat.succ_le_succ <|
        (Finset.card_insert_le _ _).trans <| by rw [Finset.card_singleton]

/-- **Non-commuting conic uniqueness (`\label{penta-degenerate}`, Fig. `conic`)**: if symmetric
`2 × 2` matrices `Q₁` and `Q₂` do not commute, any two common solutions `u₀, u` of the circle and
both conics satisfy `u = u₀ ∨ u = -u₀`. -/
theorem noncommute_symm_conic_circle_eq_antipodal {Q₁ Q₂ : Matrix (Fin 2) (Fin 2) ℝ}
    (hQ₁ : Q₁.IsHermitian) (hQ₂ : Q₂.IsHermitian) (hnc : ¬ Commute Q₁ Q₂)
    {Rsq ρ₁ ρ₂ : ℝ} {u₀ u : Fin 2 → ℝ}
    (hu₀ : u₀ ⬝ᵥ u₀ = Rsq ∧ u₀ ⬝ᵥ (Q₁ *ᵥ u₀) = ρ₁ ∧ u₀ ⬝ᵥ (Q₂ *ᵥ u₀) = ρ₂)
    (hu : u ⬝ᵥ u = Rsq ∧ u ⬝ᵥ (Q₁ *ᵥ u) = ρ₁ ∧ u ⬝ᵥ (Q₂ *ᵥ u) = ρ₂) :
    u = u₀ ∨ u = -u₀ := by
  have hns : ¬ ∃ c : ℝ, Q₁ = c • (1 : Matrix (Fin 2) (Fin 2) ℝ) :=
    fun ⟨c, hc⟩ ↦ hnc (by rw [hc]; simp [Commute, SemiconjBy])
  let b := hQ₁.eigenvectorBasisInc; let c₀ : Fin 2 → ℝ := ⇑(b 0); let c₁ : Fin 2 → ℝ := ⇑(b 1)
  have hc0 := fin_two_eigen_coords_sq hQ₁ hns hu₀.1 hu₀.2.1
  have hc1 := fin_two_eigen_coords_sq hQ₁ hns hu.1 hu.2.1
  have hx_sq : (u ⬝ᵥ c₀) ^ 2 = (u₀ ⬝ᵥ c₀) ^ 2 := hc1.1.trans hc0.1.symm
  have hy_sq : (u ⬝ᵥ c₁) ^ 2 = (u₀ ⬝ᵥ c₁) ^ 2 := hc1.2.trans hc0.2.symm
  have hx_or := sq_eq_sq_iff_eq_or_eq_neg.mp hx_sq
  have hy_or := sq_eq_sq_iff_eq_or_eq_neg.mp hy_sq
  have hsym : c₁ ⬝ᵥ (Q₂ *ᵥ c₀) = c₀ ⬝ᵥ (Q₂ *ᵥ c₁) := by
    simp only [dotProduct, mulVec, Fin.sum_univ_two, (isHermitian_iff_isSymm.mp hQ₂).apply 0 1]
    ring
  have hq2 (w : Fin 2 → ℝ) : w ⬝ᵥ (Q₂ *ᵥ w) = (w ⬝ᵥ c₀) ^ 2 * (c₀ ⬝ᵥ (Q₂ *ᵥ c₀)) +
      2 * (w ⬝ᵥ c₀) * (w ⬝ᵥ c₁) * (c₀ ⬝ᵥ (Q₂ *ᵥ c₁)) + (w ⬝ᵥ c₁) ^ 2 * (c₁ ⬝ᵥ (Q₂ *ᵥ c₁)) := by
    have hw : w = (w ⬝ᵥ c₀) • c₀ + (w ⬝ᵥ c₁) • c₁ := fin_two_repr_basis b w
    conv_lhs => rw [hw]
    simp only [mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
      dotProduct_smul, smul_eq_mul, hsym]; ring
  have hsame : (u ⬝ᵥ c₀ = u₀ ⬝ᵥ c₀ ∧ u ⬝ᵥ c₁ = u₀ ⬝ᵥ c₁) ∨
      (u ⬝ᵥ c₀ = -(u₀ ⬝ᵥ c₀) ∧ u ⬝ᵥ c₁ = -(u₀ ⬝ᵥ c₁)) := by
    by_contra hneg
    have hxy : (u ⬝ᵥ c₀) * (u ⬝ᵥ c₁) = -((u₀ ⬝ᵥ c₀) * (u₀ ⬝ᵥ c₁)) := by
      rcases hx_or with hx | hx <;> rcases hy_or with hy | hy
      · exact absurd (Or.inl ⟨hx, hy⟩) hneg
      · rw [hx, hy]; ring
      · rw [hx, hy]; ring
      · exact absurd (Or.inr ⟨hx, hy⟩) hneg
    have hdiff : 4 * (u₀ ⬝ᵥ c₀) * (u₀ ⬝ᵥ c₁) * (c₀ ⬝ᵥ (Q₂ *ᵥ c₁)) = 0 := by
      have h0 := hq2 u₀; have h1 := hq2 u; rw [hu₀.2.2] at h0
      rw [hu.2.2, mul_assoc 2 (u ⬝ᵥ c₀), hx_sq, hy_sq, hxy] at h1; linarith
    rcases mul_eq_zero.mp hdiff with hz | hcross
    · rcases (by simpa [mul_eq_zero] using hz : u₀ ⬝ᵥ c₀ = 0 ∨ u₀ ⬝ᵥ c₁ = 0) with h | h
      · have hx : u ⬝ᵥ c₀ = 0 := sq_eq_zero_iff.mp (by rw [hx_sq, h]; norm_num)
        rcases hy_or with hy | hy <;> exact hneg (by simp [hx, h, hy])
      · have hy : u ⬝ᵥ c₁ = 0 := sq_eq_zero_iff.mp (by rw [hy_sq, h]; norm_num)
        rcases hx_or with hx | hx <;> exact hneg (by simp [hx, hy, h])
    · apply hnc
      have hQ₂_c0 : Q₂ *ᵥ c₀ = (c₀ ⬝ᵥ (Q₂ *ᵥ c₀)) • c₀ := by
        have h := fin_two_repr_basis b (Q₂ *ᵥ c₀)
        rwa [dotProduct_comm _ c₀, dotProduct_comm _ c₁, hsym, hcross, zero_smul, add_zero] at h
      have hQ₂_c1 : Q₂ *ᵥ c₁ = (c₁ ⬝ᵥ (Q₂ *ᵥ c₁)) • c₁ := by
        have h := fin_two_repr_basis b (Q₂ *ᵥ c₁)
        rwa [dotProduct_comm _ c₀, hcross, zero_smul, zero_add, dotProduct_comm] at h
      have hcc (v : Fin 2 → ℝ) {l α : ℝ} (h1 : Q₁ *ᵥ v = l • v) (h2 : Q₂ *ᵥ v = α • v) :
          (Q₁ * Q₂) *ᵥ v = (Q₂ * Q₁) *ᵥ v := by
        rw [← mulVec_mulVec, ← mulVec_mulVec, h1, h2, mulVec_smul, mulVec_smul, h1, h2,
          smul_smul, smul_smul, mul_comm]
      ext i j
      have hcol : (Q₁ * Q₂) *ᵥ Pi.single j (1 : ℝ) = (Q₂ * Q₁) *ᵥ Pi.single j (1 : ℝ) := by
        conv_lhs => rw [fin_two_repr_basis b (Pi.single j 1), mulVec_add, mulVec_smul,
          mulVec_smul, hcc c₀ (hQ₁.mulVec_eigenvectorBasisInc 0) hQ₂_c0,
          hcc c₁ (hQ₁.mulVec_eigenvectorBasisInc 1) hQ₂_c1]
        conv_rhs => rw [fin_two_repr_basis b (Pi.single j 1), mulVec_add, mulVec_smul,
          mulVec_smul]
      simpa [mulVec, dotProduct, Pi.single_apply] using congrFun hcol i
  rw [fin_two_repr_basis b u, fin_two_repr_basis b u₀]
  rcases hsame with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · left; rw [hx, hy]
  · right; rw [hx, hy, neg_smul, neg_smul, neg_add]

/-- When `Q₁` and `Q₂` fail to commute (`¬ pentaCommutesCondition A hn h2`), the conic
solution set `pentaConicSolutions A hn h2` equals the antipodal pair `{u₀, -u₀}` around
`u₀ = tailVecTwo h2 (leadingBorderVec A hn)`, of exact cardinality `2` whenever `u₀ ≠ 0`. -/
theorem pentaConicSolutions_eq_antipodal_of_not_commute {N n : ℕ}
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsHermitian) (hAb : A.IsBanded 2 2)
    (h2 : 2 ≤ n) (hn : n + 1 ≤ N)
    (hdet : (A.leadingPrincipalSubmatrix (Nat.le_of_succ_le hn)).det ≠ 0)
    (hnc : ¬ pentaCommutesCondition A hn h2) :
    let u₀ := tailVecTwo h2 (leadingBorderVec A hn)
    pentaConicSolutions A hn h2 = ({u₀, -u₀} : Set (Fin 2 → ℝ)) ∧
      (u₀ ≠ 0 → ∃ F : Finset (Fin 2 → ℝ),
        (↑F : Set (Fin 2 → ℝ)) = pentaConicSolutions A hn h2 ∧ F.card = 2) := by
  dsimp only; let u₀ := tailVecTwo h2 (leadingBorderVec A hn)
  have hu₀ := tailVecTwo_mem_pentaConicSolutions hA hAb h2 hn hdet
  have hnc' : ¬ Commute (conicFirstForm A hn h2) (conicInvForm A (Nat.le_of_succ_le hn) h2) :=
    fun hc ↦ hnc ((pentaCommutesCondition_iff_commute hA hn h2).mpr hc)
  have hset : pentaConicSolutions A hn h2 = ({u₀, -u₀} : Set (Fin 2 → ℝ)) := by
    ext u; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨fun hu ↦ noncommute_symm_conic_circle_eq_antipodal
        (conicFirstForm_isHermitian hA hn h2)
        (conicInvForm_isHermitian hA (Nat.le_of_succ_le hn) h2) hnc'
        (mem_pentaConicSolutions_iff.mp hu₀) (mem_pentaConicSolutions_iff.mp hu),
      fun h ↦ h.elim (· ▸ hu₀) (· ▸ neg_mem_pentaConicSolutions_iff.mpr hu₀)⟩
  classical
  exact ⟨hset, fun hu0 ↦ ⟨{u₀, -u₀}, by simp [hset], Finset.card_pair (ne_neg_of_ne_zero hu0)⟩⟩

/-- Unique pentadiagonal recovery in the non-commuting conic case: under `A.IsLeadingRegular`,
`A.IsBanded 2 2`, `det A^{(n)} ≠ 0`, `¬ pentaCommutesCondition A hn h2`, and nonzero entry
`A ⟨n - 2, _⟩ ⟨n, hn⟩ ≠ 0`, the conic intersection has exact cardinality `2`, `signInd (u 0)`
uniquely selects `u₀ = tailVecTwo h2 (leadingBorderVec A hn)`, and `padTailTwo h2 u₀` equals
`leadingBorderVec A hn`. -/
theorem repaired_conic_noncommute_unique {N n : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hreg : A.IsLeadingRegular) (hAb : A.IsBanded 2 2) (h2 : 2 ≤ n) (hn : n + 1 ≤ N)
    (hdet : (A.leadingPrincipalSubmatrix (Nat.le_of_succ_le hn)).det ≠ 0)
    (hnc : ¬ pentaCommutesCondition A hn h2) (hAne : A ⟨n - 2, by omega⟩ ⟨n, hn⟩ ≠ 0) :
    let u₀ := tailVecTwo h2 (leadingBorderVec A hn)
    u₀ ≠ 0 ∧ u₀ ≠ -u₀ ∧
      pentaConicSolutions A hn h2 = ({u₀, -u₀} : Set (Fin 2 → ℝ)) ∧
      (∃ F : Finset (Fin 2 → ℝ),
        (↑F : Set (Fin 2 → ℝ)) = pentaConicSolutions A hn h2 ∧ F.card = 2) ∧
      (∀ u : Fin 2 → ℝ,
        (u ∈ pentaConicSolutions A hn h2 ∧
            signInd (u 0) = signInd (A ⟨n - 2, by omega⟩ ⟨n, hn⟩)) ↔ u = u₀) ∧
      padTailTwo h2 u₀ = leadingBorderVec A hn := by
  dsimp only
  have hu0_entry : tailVecTwo h2 (leadingBorderVec A hn) 0 = A ⟨n - 2, by omega⟩ ⟨n, hn⟩ := by
    rw [tailVecTwo_apply]; rfl
  have hu0_ne : tailVecTwo h2 (leadingBorderVec A hn) ≠ 0 :=
    fun hz ↦ hAne (by rw [← hu0_entry, hz]; rfl)
  obtain ⟨hset, hcard⟩ := pentaConicSolutions_eq_antipodal_of_not_commute
    hreg.isHermitian hAb h2 hn hdet hnc
  refine ⟨hu0_ne, ne_neg_of_ne_zero hu0_ne, hset, hcard hu0_ne, fun u ↦ ?_,
    (isBanded_two_leadingBorderVec_eq_padTailTwo hAb h2 hn).symm⟩
  rw [hset, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨?_, fun hu ↦ by subst hu; exact ⟨Or.inl rfl, by rw [hu0_entry]⟩⟩
  rintro ⟨rfl | rfl, hsgn⟩
  · rfl
  · exfalso; simp only [Pi.neg_apply, hu0_entry] at hsgn
    rcases lt_or_gt_of_ne hAne with hlt | hgt
    · rw [signInd_neg_of_neg hlt, signInd_pos_of_nonneg (by linarith)] at hsgn; norm_num at hsgn
    · rw [signInd_pos_of_nonneg hgt.le, signInd_neg_of_neg (by linarith)] at hsgn
      norm_num at hsgn

/-- Commuting characterization of `2 × 2` symmetric quadratic forms:
if `Q₁, Q₂ : Matrix (Fin 2) (Fin 2) ℝ` are symmetric, `Q₂` is non-scalar, and `Commute Q₁ Q₂`,
then `Q₁` is an affine-linear pencil `a • Q₂ + b • 1`. -/
theorem commute_nonscalar_symm_eq_smul_add_smul_one {Q₁ Q₂ : Matrix (Fin 2) (Fin 2) ℝ}
    (hQ₁ : Q₁.IsHermitian) (hQ₂ : Q₂.IsHermitian)
    (hns₂ : ¬ ∃ c : ℝ, Q₂ = c • (1 : Matrix (Fin 2) (Fin 2) ℝ)) (hcomm : Commute Q₁ Q₂) :
    ∃ a b : ℝ, Q₁ = a • Q₂ + b • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  have h10 : Q₁ 1 0 = Q₁ 0 1 := (isHermitian_iff_isSymm.mp hQ₁).apply 0 1
  have h20 : Q₂ 1 0 = Q₂ 0 1 := (isHermitian_iff_isSymm.mp hQ₂).apply 0 1
  have h01 : (Q₁ * Q₂) 0 1 = (Q₂ * Q₁) 0 1 := congrFun (congrFun hcomm 0) 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two] at h01
  by_cases h2_01 : Q₂ 0 1 = 0
  · have hdiag : Q₂ 0 0 ≠ Q₂ 1 1 :=
      ((isHermitian_fin_two_nonscalar_iff hQ₂).mp hns₂).resolve_right (not_not.mpr h2_01)
    have h1_01 : Q₁ 0 1 = 0 := (mul_eq_zero.mp (by rw [h2_01] at h01; linear_combination -h01 :
      (Q₂ 0 0 - Q₂ 1 1) * Q₁ 0 1 = 0)).resolve_left (sub_ne_zero.mpr hdiag)
    let a := (Q₁ 0 0 - Q₁ 1 1) / (Q₂ 0 0 - Q₂ 1 1); refine ⟨a, Q₁ 0 0 - a * Q₂ 0 0, ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [a, h10, h20, h1_01, h2_01]
    field_simp [sub_ne_zero.mpr hdiag]; ring
  · let a := Q₁ 0 1 / Q₂ 0 1; refine ⟨a, Q₁ 0 0 - a * Q₂ 0 0, ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [a, h10, h20] <;> field_simp [h2_01]
    linear_combination -h01

/-- For commuting symmetric `2 × 2` matrices `Q₁, Q₂`, as long as at least one of `Q₁, Q₂` is
non-scalar, their common intersection with any circle `u ⬝ᵥ u = Rsq` is finite of cardinality
`≤ 4` (and if `Rsq ≠ 0`, its cardinality is `0`, `2`, or `4`). -/
theorem conic_commute_card_le_four_of_nonscalar {Q₁ Q₂ : Matrix (Fin 2) (Fin 2) ℝ}
    (hQ₁ : Q₁.IsHermitian) (hQ₂ : Q₂.IsHermitian)
    (hns : (¬ ∃ c : ℝ, Q₁ = c • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ∨
      (¬ ∃ c : ℝ, Q₂ = c • (1 : Matrix (Fin 2) (Fin 2) ℝ)))
    (Rsq ρ₁ ρ₂ : ℝ) :
    let S : Set (Fin 2 → ℝ) :=
      {u : Fin 2 → ℝ | u ⬝ᵥ u = Rsq ∧ u ⬝ᵥ (Q₁ *ᵥ u) = ρ₁ ∧ u ⬝ᵥ (Q₂ *ᵥ u) = ρ₂}
    ∃ F : Finset (Fin 2 → ℝ),
      (↑F : Set (Fin 2 → ℝ)) = S ∧ F.card ≤ 4 ∧
        (Rsq ≠ 0 → F.card = 0 ∨ F.card = 2 ∨ F.card = 4) := by
  dsimp only; classical
  let S : Set (Fin 2 → ℝ) :=
    {u : Fin 2 → ℝ | u ⬝ᵥ u = Rsq ∧ u ⬝ᵥ (Q₁ *ᵥ u) = ρ₁ ∧ u ⬝ᵥ (Q₂ *ᵥ u) = ρ₂}
  obtain ⟨F₀, hF₀_sup, hF₀_card⟩ :
      ∃ F₀ : Finset (Fin 2 → ℝ), (∀ u ∈ S, u ∈ F₀) ∧ F₀.card ≤ 4 := by
    rcases hns with hns1 | hns2
    · obtain ⟨F₁, h1, h1c⟩ := single_conic_circle_card_le_four hQ₁ hns1 Rsq ρ₁
      exact ⟨F₁, fun u hu ↦ by rw [← Finset.mem_coe, h1]; exact ⟨hu.1, hu.2.1⟩, h1c⟩
    · obtain ⟨F₂, h2, h2c⟩ := single_conic_circle_card_le_four hQ₂ hns2 Rsq ρ₂
      exact ⟨F₂, fun u hu ↦ by rw [← Finset.mem_coe, h2]; exact ⟨hu.1, hu.2.2⟩, h2c⟩
  let F := F₀.filter (· ∈ S)
  have hF_coe : (↑F : Set (Fin 2 → ℝ)) = S := by
    ext u; simp only [Finset.mem_coe, F, Finset.mem_filter, and_iff_right_iff_imp]
    exact hF₀_sup u
  have hF_le : F.card ≤ 4 := (Finset.card_filter_le _ _).trans hF₀_card
  refine ⟨F, hF_coe, hF_le, fun hRsq ↦ ?_⟩
  have hneg : ∀ u ∈ F, -u ∈ F := fun u hu ↦ by
    have huS : u ∈ S := hF_coe ▸ hu; rw [← Finset.mem_coe, hF_coe]
    simpa only [S, Set.mem_ofPred_eq, neg_dotProduct, dotProduct_neg, mulVec_neg,
      neg_neg] using huS
  have hne0 : ∀ u ∈ F, u ≠ -u := fun u hu ↦ ne_neg_of_ne_zero fun hz ↦ by
    have huS : u ∈ S := hF_coe ▸ hu; rw [hz] at huS
    exact hRsq (huS.1.symm.trans (zero_dotProduct 0))
  rcases F.eq_empty_or_nonempty with hFe | ⟨u₀, hu₀⟩
  · exact Or.inl (Finset.card_eq_zero.mpr hFe)
  · have hsub2 : {u₀, -u₀} ⊆ F := by simp [Finset.insert_subset_iff, hu₀, hneg u₀ hu₀]
    by_cases honly : F = {u₀, -u₀}
    · exact Or.inr (Or.inl (by rw [honly, Finset.card_pair (hne0 u₀ hu₀)]))
    · obtain ⟨u₁, hu₁, hu₁_not⟩ := Finset.not_subset.mp (fun h ↦ honly (h.antisymm hsub2))
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu₁_not
      have h4 : ({u₀, -u₀, u₁, -u₁} : Finset (Fin 2 → ℝ)).card = 4 := by
        have h1 : u₀ ≠ -u₁ := fun h ↦ hu₁_not.2 (by rw [h, neg_neg])
        have h2 : -u₀ ≠ -u₁ := fun h ↦ hu₁_not.1 (neg_inj.mp h.symm)
        rw [Finset.card_insert_of_notMem (by simp [hne0 u₀ hu₀, Ne.symm hu₁_not.1, h1]),
          Finset.card_insert_of_notMem (by simp [Ne.symm hu₁_not.2, h2]),
          Finset.card_pair (hne0 u₁ hu₁)]
      exact Or.inr (Or.inr (le_antisymm hF_le (h4 ▸ Finset.card_le_card (by
        simp [Finset.insert_subset_iff, hu₀, hneg u₀ hu₀, hu₁, hneg u₁ hu₁]))))

/-- Under `pentaCommutesCondition`, if at least one of `conicFirstForm` or `conicInvForm` is
non-scalar, then `pentaConicSolutions A hn h2` has cardinality `0`, `2`, or `4` (and `2` or `4`
under `A.IsLeadingRegular` and `A.IsBanded 2 2`). -/
theorem pentaConicSolutions_card_le_four_of_nonscalar {N n : ℕ}
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsHermitian) (hn : n + 1 ≤ N) (h2 : 2 ≤ n)
    (hns : (¬ ∃ c : ℝ, conicFirstForm A hn h2 = c • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ∨
      (¬ ∃ c : ℝ,
        conicInvForm A (Nat.le_of_succ_le hn) h2 = c • (1 : Matrix (Fin 2) (Fin 2) ℝ))) :
    ∃ F : Finset (Fin 2 → ℝ),
      (↑F : Set (Fin 2 → ℝ)) = pentaConicSolutions A hn h2 ∧ F.card ≤ 4 ∧
        (A.IsLeadingRegular → A.IsBanded 2 2 →
          (A.leadingPrincipalSubmatrix (Nat.le_of_succ_le hn)).det ≠ 0 →
          F.card = 2 ∨ F.card = 4) := by
  obtain ⟨F, hF_coe, hF_le, hF_even⟩ := conic_commute_card_le_four_of_nonscalar
    (conicFirstForm_isHermitian hA hn h2) (conicInvForm_isHermitian hA (Nat.le_of_succ_le hn) h2)
    hns (leadingBorderNormSq A hn) (((A.leadingPrincipalSubmatrix hn ^ 3).trace -
      (A.leadingPrincipalSubmatrix (Nat.le_of_succ_le hn) ^ 3).trace -
      leadingTraceDiff A hn ^ 3) / 3) (leadingTraceDiff A hn -
        (A.leadingPrincipalSubmatrix hn).det /
        (A.leadingPrincipalSubmatrix (Nat.le_of_succ_le hn)).det)
  refine ⟨F, hF_coe, hF_le, fun hreg hAb hdet ↦ ?_⟩
  have hRsq_ne : leadingBorderNormSq A hn ≠ 0 := fun hz ↦ (thm_penta_main hreg hAb h2 hn).1 <| by
    have hdot : leadingBorderVec A hn ⬝ᵥ leadingBorderVec A hn = 0 := by
      rw [← isHermitian_leadingBorderNormSq_eq_dotProduct hA hn, hz]
    ext k; exact mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ)
      fun i _ ↦ mul_self_nonneg (leadingBorderVec A hn i)).mp hdot k (Finset.mem_univ k))
  have hne0 : F.card ≠ 0 := fun hc ↦ by
    have hmem : tailVecTwo h2 (leadingBorderVec A hn) ∈ F := by
      rw [← Finset.mem_coe, hF_coe, ← pentaConicSolutions_def]
      exact tailVecTwo_mem_pentaConicSolutions hA hAb h2 hn hdet
    rw [Finset.card_eq_zero.mp hc] at hmem; exact Finset.notMem_empty _ hmem
  exact (hF_even hRsq_ne).resolve_left hne0

end ConicClassification

/-! ### 3. Unconditional 4-Point Intersection at `n = 2` and Generic Uniqueness for `n ≥ 3` -/

section FinTwoAndGenericity

/-- For `n = 2`, `conicFirstForm` and `conicInvForm` commute unconditionally and
`pentaCommutesCondition` always holds for every real symmetric matrix `A`. -/
theorem pentaCommutesCondition_fin_two {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : A.IsHermitian) (hn : 2 + 1 ≤ N) :
    pentaCommutesCondition A hn le_rfl ∧
      Commute (conicFirstForm A hn le_rfl)
        (conicInvForm A (Nat.le_of_succ_le hn) le_rfl) := by
  let B : Matrix (Fin 2) (Fin 2) ℝ := A.leadingPrincipalSubmatrix (Nat.le_of_succ_le hn)
  have hQ₁ : conicFirstForm A hn le_rfl = B + A ⟨2, hn⟩ ⟨2, hn⟩ • 1 := by
    rw [conicFirstForm_eq_tailSubTwo_add]; congr 1
    ext i j; fin_cases i <;> fin_cases j <;> simp [tailSubTwo, B, leadingPrincipalSubmatrix_apply]
  have hQ₂ : conicInvForm A (Nat.le_of_succ_le hn) le_rfl = B⁻¹ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [conicInvForm_apply, B]
  have hcomm_B : Commute B B⁻¹ := by
    rw [Commute, SemiconjBy, Matrix.inv_def, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_adjugate, Matrix.adjugate_mul]
  have hcomm : Commute (conicFirstForm A hn le_rfl)
      (conicInvForm A (Nat.le_of_succ_le hn) le_rfl) := by
    rw [hQ₁, hQ₂]; exact hcomm_B.add_left (Commute.smul_left (Commute.one_left _) _)
  exact ⟨(pentaCommutesCondition_iff_commute hA hn le_rfl).mpr hcomm, hcomm⟩

/-- At `n = 2`, for any leading-regular real symmetric matrix `A` with `det A^{(2)} ≠ 0`,
the conic solution set equals `pentaLineSolutions`, has exact cardinality `4`, and each of the
four intersection points gives a valid `(2, 2)`-banded symmetric extension realizing
`σ(A^{(3)})`. -/
theorem pentaConicSolutions_fin_two_eq_pentaLineSolutions {N : ℕ}
    {A : Matrix (Fin N) (Fin N) ℝ} (hreg : A.IsLeadingRegular) (hn : 2 + 1 ≤ N)
    (hdet : (A.leadingPrincipalSubmatrix (Nat.le_of_succ_le hn)).det ≠ 0) :
    let b := leadingEigenbasisPosLast hreg 2 (Nat.le_of_succ_le hn)
    let xi : Fin 2 → ℝ := fun r ↦ |leadingBorderVec A hn ⬝ᵥ ⇑(b r)|
    let h := leadingTraceDiff A hn
    pentaConicSolutions A hn le_rfl = pentaLineSolutions le_rfl b xi ∧
      (∃ F : Finset (Fin 2 → ℝ),
        (↑F : Set (Fin 2 → ℝ)) = pentaConicSolutions A hn le_rfl ∧ F.card = 4) ∧
      (∀ u ∈ pentaConicSolutions A hn le_rfl,
        let M := symBorderMatrix (A.leadingPrincipalSubmatrix (Nat.le_of_succ_le hn))
          (padTailTwo le_rfl u) h
        M.IsBanded 2 2 ∧ ∃ hM : M.IsHermitian,
          ∀ k : Fin (Fintype.card (Fin 3)),
            hM.eigenvaluesInc k =
              (hreg.isHermitian.leadingPrincipalSubmatrix hn).eigenvaluesInc k) := by
  dsimp only; let hn₀ : 2 ≤ N := Nat.le_of_succ_le hn
  let A2 := A.leadingPrincipalSubmatrix hn₀; let A3 := A.leadingPrincipalSubmatrix hn
  have hreg3 : A3.IsLeadingRegular := hreg.leadingPrincipalSubmatrix hn
  have hAb3 : A3.IsBanded 2 2 := fun _ _ h ↦ by rcases h with _ | _ <;> omega
  have hAb2 : A2.IsBanded 2 2 := fun _ _ h ↦ by rcases h with _ | _ <;> omega
  let hA2 := hreg.isHermitian.leadingPrincipalSubmatrix hn₀
  let hA3 := hreg.isHermitian.leadingPrincipalSubmatrix hn
  let b := leadingEigenbasisPosLast hreg 2 hn₀
  let lam : Fin 2 → ℝ := fun r ↦ hA2.eigenvaluesInc (Fin.cast (Fintype.card_fin 2).symm r)
  let mu : Fin 3 → ℝ := fun k ↦ hA3.eigenvaluesInc (Fin.cast (Fintype.card_fin 3).symm k)
  let xi : Fin 2 → ℝ := fun r ↦ |leadingBorderVec A hn ⬝ᵥ ⇑(b r)|
  have hb : ∀ r : Fin 2, A2 *ᵥ ⇑(b r) = lam r • ⇑(b r) := leadingEigenbasisPosLast_mulVec hreg hn₀
  have hlam : StrictMono lam := isLeadingRegular_strictMono_eigenvaluesInc_fin hreg hn₀
  have hRsq : leadingBorderNormSq A hn = ∑ r : Fin 2, xi r ^ 2 := by
    rw [isHermitian_leadingBorderNormSq_eq_dotProduct hreg.isHermitian hn,
      dotProduct_self_eq_sum_orthonormalBasis b]
    exact Finset.sum_congr rfl fun _ _ ↦ (sq_abs _).symm
  have hsub1 : pentaLineSolutions le_rfl b xi ⊆ pentaConicSolutions A hn le_rfl :=
    pentaLineSolutions_subset_pentaConicSolutions hreg3.isHermitian hAb3 le_rfl
      (by decide : 2 + 1 ≤ 3) hdet b hb
  have hsub2 : pentaConicSolutions A hn le_rfl ⊆ pentaLineSolutions le_rfl b xi := fun u hu ↦ by
    obtain ⟨hu_norm, hu_q1, -⟩ := mem_pentaConicSolutions_iff.mp hu
    have hcub := isHermitian_leadingBorderVec_cubic_eq_trace hreg.isHermitian hn
    dsimp only at hcub
    rw [← isHermitian_leadingBorderNormSq_eq_dotProduct hreg.isHermitian hn] at hcub
    have hsp := isHermitian_leadingBorderVec_cubic_eq_sum_eigenbasis hreg.isHermitian hn hb
    have hdot_u := dotProduct_self_eq_sum_padTailTwo le_rfl b u
    have hsum_sq : (padTailTwo le_rfl u ⬝ᵥ ⇑(b 0)) ^ 2 + (padTailTwo le_rfl u ⬝ᵥ ⇑(b 1)) ^ 2 =
        xi 0 ^ 2 + xi 1 ^ 2 := by rw [Fin.sum_univ_two] at hdot_u hRsq; linarith
    have hsum_lam : lam 0 * (padTailTwo le_rfl u ⬝ᵥ ⇑(b 0)) ^ 2 +
        lam 1 * (padTailTwo le_rfl u ⬝ᵥ ⇑(b 1)) ^ 2 = lam 0 * xi 0 ^ 2 + lam 1 * xi 1 ^ 2 := by
      have h1 := dotProduct_conicFirstForm_eq_sum_eigenbasis hreg.isHermitian hn le_rfl hb u
      rw [hu_q1, Fin.sum_univ_two] at h1; rw [Fin.sum_univ_two] at hRsq hsp; rw [hRsq] at hcub
      rw [sq_abs, sq_abs]; rw [sq_abs, sq_abs] at hcub hsum_sq
      linear_combination -h1 - hcub + hsp - leadingTraceDiff A hn * hsum_sq
    have h0_sq : (padTailTwo le_rfl u ⬝ᵥ ⇑(b 0)) ^ 2 = xi 0 ^ 2 := sub_eq_zero.mp
      ((mul_eq_zero.mp (by linear_combination hsum_lam - lam 1 * hsum_sq :
        (lam 0 - lam 1) * ((padTailTwo le_rfl u ⬝ᵥ ⇑(b 0)) ^ 2 - xi 0 ^ 2) = 0)).resolve_left
        (sub_ne_zero.mpr (hlam (by decide : (0 : Fin 2) < 1)).ne))
    refine mem_pentaLineSolutions_iff.mpr fun r ↦ ?_
    rw [← padTailTwo_dotProduct le_rfl u ⇑(b r)]
    refine (sq_eq_sq₀ (abs_nonneg _) (abs_nonneg _)).mp ?_
    rw [sq_abs]; fin_cases r
    · exact h0_sq
    · change (padTailTwo le_rfl u ⬝ᵥ ⇑(b 1)) ^ 2 = xi 1 ^ 2; linarith
  have hset := Set.Subset.antisymm hsub2 hsub1
  have hb3_eq : leadingEigenbasisPosLast hreg3 2 (by decide : 2 ≤ 3) = b :=
    leadingEigenbasisPosLast_unique hreg hn₀ _
      (leadingEigenbasisPosLast_mulVec hreg3 _) (leadingEigenbasisPosLast_last_pos hreg3 _)
  have hcardS : (stepAlgSolutions 2 b xi (leadingBorderNormSq A hn) 0).card = 4 := by
    have hc := (thm_penta_main hreg3 hAb3 le_rfl (by decide : 2 + 1 ≤ 3)).2.2.2.2.2.2.1.mp
      (isLeadingRegular_fin_two_pentaAlphaCondition hreg3 (by decide : 2 ≤ 3))
    dsimp only at hc; rwa [hb3_eq] at hc
  have hbij := bijOn_padTailTwo_pentaLineSolutions le_rfl b (xi := xi) fun _ ↦ abs_nonneg _
  rw [← hRsq] at hbij; classical
  let F := (stepAlgSolutions 2 b xi (leadingBorderNormSq A hn) 0).image (tailVecTwo le_rfl)
  have hF_coe : (↑F : Set (Fin 2 → ℝ)) = pentaConicSolutions A hn le_rfl := by
    rw [hset]; ext u; simp only [Finset.mem_coe, F, Finset.mem_image]
    refine ⟨fun ⟨v, hv, e⟩ ↦ ?_, fun hu ↦ ⟨_, Finset.mem_coe.mp (hbij.mapsTo hu),
      tailVecTwo_padTailTwo le_rfl u⟩⟩
    obtain ⟨w, hw, rfl⟩ := hbij.surjOn (Finset.mem_coe.mpr hv); rwa [← e, tailVecTwo_padTailTwo]
  have hF_card : F.card = 4 := hcardS ▸ Finset.card_image_of_injOn fun v₁ hv₁ v₂ hv₂ heq ↦ by
    obtain ⟨_, _, rfl⟩ := hbij.surjOn (Finset.mem_coe.mpr hv₁)
    obtain ⟨_, _, rfl⟩ := hbij.surjOn (Finset.mem_coe.mpr hv₂)
    rw [tailVecTwo_padTailTwo, tailVecTwo_padTailTwo] at heq; rw [heq]
  refine ⟨hset, ⟨F, hF_coe, hF_card⟩, fun u hu ↦ ?_⟩
  have huS : padTailTwo le_rfl u ∈ stepAlgSolutions 2 b xi (∑ r : Fin 2, xi r ^ 2) 0 :=
    (mem_pentaLineSolutions_iff_padTailTwo_mem le_rfl b (fun _ ↦ abs_nonneg _) u).mp (hset ▸ hu)
  have hh_eq : leadingTraceDiff A hn = borderedDiag lam mu := by
    rw [isHermitian_leadingTraceDiff_eq_sum_eigenvaluesInc hreg.isHermitian hn, borderedDiag_def]
  exact (stepAlgSolutions_iff_symBorderMatrix_isBanded hA2 hAb2 b hb hlam
    (isLeadingRegular_strictMono_eigenvaluesInc_fin hreg hn)
    (isLeadingRegular_leadingEigenvalues_strictInterlacing hreg hn)
    (fun r ↦ (isLeadingRegular_abs_border_dotProduct_pos hreg hn r).1) rfl
    (padTailTwo le_rfl u) (leadingTraceDiff A hn)).mpr ⟨hh_eq, huS⟩

private noncomputable def bandedToMatrixCLM (N : ℕ) :
    bandedSymmSubmodule N 2 →L[ℝ] Matrix (Fin N) (Fin N) ℝ :=
  { toFun := fun w ↦ ((w : selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℝ)) :
      Matrix (Fin N) (Fin N) ℝ)
    map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
    cont := continuous_subtype_val.comp continuous_subtype_val }

private noncomputable def adjConicCommutatorPoly {N n : ℕ} (h2 : 2 ≤ n) (hn : n + 1 ≤ N)
    (w : bandedSymmSubmodule N 2) : ℝ :=
  let A := bandedToMatrixCLM N w; let Q₁ := conicFirstForm A hn h2
  let Qadj := (A.leadingPrincipalSubmatrix (Nat.le_of_succ_le hn)).adjugate.submatrix
    (fun i : Fin 2 ↦ ⟨n - 2 + i.1, by omega⟩) (fun j : Fin 2 ↦ ⟨n - 2 + j.1, by omega⟩)
  Q₁ 0 0 * Qadj 0 1 - Qadj 0 0 * Q₁ 0 1 + Qadj 1 1 * Q₁ 0 1 - Q₁ 1 1 * Qadj 0 1

private lemma analyticOnNhd_bandedEntry {N : ℕ} (i j : Fin N) :
    AnalyticOnNhd ℝ (fun w : bandedSymmSubmodule N 2 ↦ bandedToMatrixCLM N w i j) Set.univ :=
  ({ toFun := fun M : Matrix (Fin N) (Fin N) ℝ ↦ M i j, map_add' := fun _ _ ↦ rfl,
     map_smul' := fun _ _ ↦ rfl,
     cont := (continuous_apply j).comp (continuous_apply i) :
      Matrix (Fin N) (Fin N) ℝ →L[ℝ] ℝ}.comp (bandedToMatrixCLM N)).analyticOnNhd Set.univ

private lemma analyticOnNhd_matrix_det {N m : ℕ}
    {M : bandedSymmSubmodule N 2 → Matrix (Fin m) (Fin m) ℝ}
    (hM : ∀ i j : Fin m, AnalyticOnNhd ℝ (fun w ↦ M w i j) Set.univ) :
    AnalyticOnNhd ℝ (fun w ↦ (M w).det) Set.univ := by
  simp_rw [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  exact Finset.analyticOnNhd_fun_sum _ fun σ _ ↦
    analyticOnNhd_const.mul (Finset.analyticOnNhd_fun_prod _ fun i _ ↦ hM (σ i) i)

private lemma analyticOnNhd_leadingDet {N n : ℕ} (hn : n ≤ N) :
    AnalyticOnNhd ℝ (fun w : bandedSymmSubmodule N 2 ↦
      ((bandedToMatrixCLM N w).leadingPrincipalSubmatrix hn).det) Set.univ :=
  analyticOnNhd_matrix_det fun i j ↦ analyticOnNhd_bandedEntry (Fin.castLE hn i) (Fin.castLE hn j)

private lemma analyticOnNhd_adjConicCommutatorPoly {N n : ℕ} (h2 : 2 ≤ n) (hn : n + 1 ≤ N) :
    AnalyticOnNhd ℝ (adjConicCommutatorPoly h2 hn) Set.univ := by
  let hn₀ := Nat.le_of_succ_le hn
  have hQ₁ (i j : Fin 2) : AnalyticOnNhd ℝ (fun w : bandedSymmSubmodule N 2 ↦
      conicFirstForm (bandedToMatrixCLM N w) hn h2 i j) Set.univ := by
    simp only [conicFirstForm_apply]; split_ifs
    · exact (analyticOnNhd_bandedEntry _ _).fun_add (analyticOnNhd_bandedEntry _ _)
    · exact analyticOnNhd_bandedEntry _ _
  have hQadj (i j : Fin 2) : AnalyticOnNhd ℝ (fun w : bandedSymmSubmodule N 2 ↦
      ((bandedToMatrixCLM N w).leadingPrincipalSubmatrix hn₀).adjugate
        ⟨n - 2 + i.1, by omega⟩ ⟨n - 2 + j.1, by omega⟩) Set.univ := by
    simp_rw [Matrix.adjugate_apply]; refine analyticOnNhd_matrix_det fun r c ↦ ?_
    simp only [Matrix.updateRow_apply, leadingPrincipalSubmatrix_apply]; split_ifs
    · exact analyticOnNhd_const
    · exact analyticOnNhd_bandedEntry _ _
  exact ((((hQ₁ 0 0).mul (hQadj 0 1)).fun_sub ((hQadj 0 0).mul (hQ₁ 0 1))).fun_add
    ((hQadj 1 1).mul (hQ₁ 0 1))).fun_sub ((hQ₁ 1 1).mul (hQadj 0 1))

private lemma adjConicCommutatorPoly_eq_zero_iff {N n : ℕ} (h2 : 2 ≤ n) (hn : n + 1 ≤ N)
    {w : bandedSymmSubmodule N 2}
    (hdet : ((bandedToMatrixCLM N w).leadingPrincipalSubmatrix (Nat.le_of_succ_le hn)).det ≠ 0) :
    adjConicCommutatorPoly h2 hn w = 0 ↔
      pentaCommutesCondition (bandedToMatrixCLM N w) hn h2 := by
  let d := ((bandedToMatrixCLM N w).leadingPrincipalSubmatrix (Nat.le_of_succ_le hn)).det
  have hinv (i j : Fin 2) : conicInvForm (bandedToMatrixCLM N w) (Nat.le_of_succ_le hn) h2 i j =
      d⁻¹ * ((bandedToMatrixCLM N w).leadingPrincipalSubmatrix
        (Nat.le_of_succ_le hn)).adjugate ⟨n - 2 + i.1, by omega⟩ ⟨n - 2 + j.1, by omega⟩ := by
    rw [conicInvForm_apply, Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv, smul_eq_mul]
  rw [pentaCommutesCondition_def]; dsimp only; rw [hinv 0 1, hinv 0 0, hinv 1 1]
  refine ⟨fun h ↦ by
      dsimp only [adjConicCommutatorPoly, submatrix_apply] at h; linear_combination d⁻¹ * h,
    fun h ↦ (mul_eq_zero.mp (show d⁻¹ * adjConicCommutatorPoly h2 hn w = 0 by
      dsimp only [adjConicCommutatorPoly, submatrix_apply]; linear_combination h)).resolve_left
      (inv_ne_zero hdet)⟩

private lemma exists_banded_det_ne_zero_and_adjCommutator_ne_zero {N n : ℕ}
    (h3 : 3 ≤ n) (hn : n + 1 ≤ N) :
    ∃ w₀ : bandedSymmSubmodule N 2,
      ((bandedToMatrixCLM N w₀).leadingPrincipalSubmatrix (Nat.le_of_succ_le hn)).det ≠ 0 ∧
      adjConicCommutatorPoly (by omega : 2 ≤ n) hn w₀ ≠ 0 := by
  let hn₀ : n ≤ N := Nat.le_of_succ_le hn
  let f (k l : ℕ) : ℝ :=
    if k = l then (if k = n - 2 ∨ k = n - 1 then 2 else 1)
    else if (k + 1 = l ∨ l + 1 = k) ∧ (k = n - 2 ∨ l = n - 2) then 1 else 0
  let M₀ : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun i j ↦ f i.1 j.1
  have hsymm : M₀.IsHermitian := by
    ext i j; simp only [conjTranspose_apply, star_trivial, M₀, Matrix.of_apply, f]
    by_cases hij : i.1 = j.1 <;> simp [hij, Ne.symm, or_comm]
  have hband : M₀.IsBanded 2 2 := by
    rw [isBanded_def]; intro i j hgt
    have h1 : i.1 ≠ j.1 ∧ ¬ (i.1 + 1 = j.1 ∨ j.1 + 1 = i.1) := by omega
    simp [M₀, f, h1.1, h1.2]
  let w₀ : bandedSymmSubmodule N 2 := ⟨⟨M₀, Matrix.isHermitian_iff_isSelfAdjoint.mp hsymm⟩, hband⟩
  let j0 : Fin n := ⟨n - 3, by omega⟩; let j1 : Fin n := ⟨n - 2, by omega⟩
  let j2 : Fin n := ⟨n - 1, by omega⟩; let B₀ := M₀.leadingPrincipalSubmatrix hn₀
  let C : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦
    if i = j0 then (if j = j0 then 3 else if j = j1 then -2 else if j = j2 then 1 else 0)
    else if i = j1 then (if j = j0 then -2 else if j = j1 then 2 else if j = j2 then -1 else 0)
    else if i = j2 then (if j = j0 then 1 else if j = j1 then -1 else if j = j2 then 1 else 0)
    else if i = j then 1 else 0
  have hj01 : j0 ≠ j1 := Fin.ne_of_val_ne (by dsimp [j0, j1]; omega)
  have hj12 : j1 ≠ j2 := Fin.ne_of_val_ne (by dsimp [j1, j2]; omega)
  have hj02 : j0 ≠ j2 := Fin.ne_of_val_ne (by dsimp [j0, j2]; omega)
  have hm_eq (k l : Fin N) : M₀ k l = f k.1 l.1 := rfl
  have hB_eq (a b : Fin n) : B₀ a b = f a.1 b.1 := rfl
  have hjv : j0.1 = n - 3 ∧ j1.1 = n - 2 ∧ j2.1 = n - 1 := ⟨rfl, rfl, rfl⟩
  have hf_diag {k : ℕ} : f k k = if k = n - 2 ∨ k = n - 1 then 2 else 1 :=
    ite_eq_left_iff.mpr fun h ↦ absurd rfl h
  have hf_off1 {k l : ℕ} (hne : k ≠ l) (h1 : k + 1 = l ∨ l + 1 = k)
      (h2 : k = n - 2 ∨ l = n - 2) : f k l = 1 :=
    (ite_eq_right_iff.mpr fun h ↦ absurd h hne).trans
      (ite_eq_left_iff.mpr fun hn ↦ absurd ⟨h1, h2⟩ hn)
  have hf_off0 {k l : ℕ} (hne : k ≠ l)
      (hn : ¬ ((k + 1 = l ∨ l + 1 = k) ∧ (k = n - 2 ∨ l = n - 2))) : f k l = 0 :=
    (ite_eq_right_iff.mpr fun h ↦ absurd h hne).trans (ite_eq_right_iff.mpr fun h ↦ absurd h hn)
  have hB_vals : (B₀ j0 j0 = 1 ∧ B₀ j0 j1 = 1 ∧ B₀ j0 j2 = 0) ∧
      (B₀ j1 j0 = 1 ∧ B₀ j1 j1 = 2 ∧ B₀ j1 j2 = 1) ∧
      (B₀ j2 j0 = 0 ∧ B₀ j2 j1 = 1 ∧ B₀ j2 j2 = 2) := by
    simp only [hB_eq, hjv.1, hjv.2.1, hjv.2.2]
    refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
    · exact hf_diag.trans (ite_eq_right_iff.mpr (by omega))
    · exact hf_off1 (by omega) (Or.inl (by omega)) (Or.inr rfl)
    · exact hf_off0 (by omega) (by omega)
    · exact hf_off1 (by omega) (Or.inr (by omega)) (Or.inl rfl)
    · exact hf_diag.trans (ite_eq_left_iff.mpr fun h ↦ absurd (Or.inl rfl) h)
    · exact hf_off1 (by omega) (Or.inl (by omega)) (Or.inl rfl)
    · exact hf_off0 (by omega) (by omega)
    · exact hf_off1 (by omega) (Or.inr (by omega)) (Or.inr rfl)
    · exact hf_diag.trans (ite_eq_left_iff.mpr fun h ↦ absurd (Or.inr rfl) h)
  have hBC : B₀ * C = 1 := by
    ext a b; rw [Matrix.mul_apply, Matrix.one_apply]; let S : Finset (Fin n) := {j0, j1, j2}
    by_cases ha : a.1 < n - 3
    · have hBk (k : Fin n) : B₀ a k = if k = a then 1 else 0 := by
        simp only [hB_eq, f, Fin.ext_iff]; split_ifs <;> first | rfl | omega
      rw [Finset.sum_eq_single a
          (fun k _ hka ↦ by rw [hBk k, ite_eq_right_iff.mpr (fun h ↦ absurd h hka), zero_mul])
          (fun h ↦ absurd (Finset.mem_univ a) h),
        hBk a, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), one_mul]
      have ha0 : a ≠ j0 := Fin.ne_of_val_ne (by dsimp [j0]; omega)
      have ha1 : a ≠ j1 := Fin.ne_of_val_ne (by dsimp [j1]; omega)
      have ha2 : a ≠ j2 := Fin.ne_of_val_ne (by dsimp [j2]; omega)
      simp [C, ha0, ha1, ha2]
    · have hzero : ∀ k ∈ Finset.univ, k ∉ S → B₀ a k * C k b = 0 := fun k _ hk ↦ by
        have hklt : k.1 < n - 3 := by
          simp only [S, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, j0, j1, j2] at hk
          omega
        have hBk : B₀ a k = 0 := by
          simp only [hB_eq, f]; split_ifs <;> first | rfl | omega
        rw [hBk, zero_mul]
      rw [← Finset.sum_subset (Finset.subset_univ S) hzero,
        Finset.sum_insert (by simp [hj01, hj02]), Finset.sum_pair hj12]
      by_cases hb : b.1 < n - 3
      · have hab : a ≠ b := Fin.ne_of_val_ne (by omega)
        have hb0 : b ≠ j0 := Fin.ne_of_val_ne (by dsimp [j0]; omega)
        have hb1 : b ≠ j1 := Fin.ne_of_val_ne (by dsimp [j1]; omega)
        have hb2 : b ≠ j2 := Fin.ne_of_val_ne (by dsimp [j2]; omega)
        simp [hab, C, hj01.symm, hj12.symm, hj02.symm, hb0, hb1, hb2]
      · rcases hB_vals with ⟨⟨hb00, hb01, hb02⟩, ⟨hb10, hb11, hb12⟩, ⟨hb20, hb21, hb22⟩⟩
        rcases (show a = j0 ∨ a = j1 ∨ a = j2 by
            simp only [Fin.ext_iff, j0, j1, j2]; omega) with rfl | rfl | rfl <;>
          rcases (show b = j0 ∨ b = j1 ∨ b = j2 by
            simp only [Fin.ext_iff, j0, j1, j2]; omega) with rfl | rfl | rfl <;>
          simp [hb00, hb01, hb02, hb10, hb11, hb12, hb20, hb21, hb22, C,
            hj01, hj01.symm, hj12, hj12.symm, hj02, hj02.symm] <;> norm_num
  have hdet : B₀.det ≠ 0 := fun hz ↦ by
    have h1 := congrArg Matrix.det hBC
    rw [Matrix.det_mul, hz, zero_mul, Matrix.det_one] at h1; norm_num at h1
  have hnc : ¬ pentaCommutesCondition M₀ hn (by omega : 2 ≤ n) := by
    rw [pentaCommutesCondition_def]; dsimp only
    have hfn : f n n = 1 := hf_diag.trans (ite_eq_right_iff.mpr (by omega))
    have hq1_00 : conicFirstForm M₀ hn (by omega : 2 ≤ n) 0 0 = 3 := by
      simp only [conicFirstForm_apply, ↓reduceIte, hm_eq, Fin.val_zero, add_zero]
      rw [show f (n - 2) (n - 2) = B₀ j1 j1 from rfl, hB_vals.2.1.2.1, hfn]; norm_num
    have hq1_01 : conicFirstForm M₀ hn (by omega : 2 ≤ n) 0 1 = 1 := by
      simp only [conicFirstForm_apply, Fin.zero_ne_one, ↓reduceIte, hm_eq, Fin.val_zero,
        add_zero, Fin.val_one]
      exact hf_off1 (by omega) (Or.inl (by omega)) (Or.inl (by omega))
    have hq1_11 : conicFirstForm M₀ hn (by omega : 2 ≤ n) 1 1 = 3 := by
      simp only [conicFirstForm_apply, ↓reduceIte, hm_eq, Fin.val_one]
      rw [show n - 2 + 1 = n - 1 by omega, show f (n - 1) (n - 1) = B₀ j2 j2 from rfl,
        hB_vals.2.2.2.2, hfn]; norm_num
    have hj1 : (⟨n - 2 + (0 : Fin 2).1, by omega⟩ : Fin n) = j1 := Fin.ext (by simp [j1])
    have hj2 : (⟨n - 2 + (1 : Fin 2).1, by omega⟩ : Fin n) = j2 := Fin.ext (by dsimp [j2]; omega)
    have hinv (r c : Fin 2) : conicInvForm M₀ hn₀ (by omega : 2 ≤ n) r c =
        C ⟨n - 2 + r.1, by omega⟩ ⟨n - 2 + c.1, by omega⟩ := by
      rw [conicInvForm_apply, Matrix.inv_eq_right_inv hBC]
    rw [hq1_00, hq1_01, hq1_11, hinv 0 0, hinv 0 1, hinv 1 1, hj1, hj2]
    simp [C, hj01.symm, hj02.symm, hj12.symm]; norm_num
  exact ⟨w₀, hdet, (adjConicCommutatorPoly_eq_zero_iff (by omega : 2 ≤ n) hn hdet).not.mpr hnc⟩

/-- For every `3 ≤ n` and `n + 1 ≤ N`, the set of pentadiagonal symmetric matrices in
`bandedSymmSubmodule N 2` where `det A^{(n)} = 0 ∨ pentaCommutesCondition A hn h2` has measure
zero for every additive Haar measure `μ` on `bandedSymmSubmodule N 2`. -/
theorem addHaar_pentaCommutesCondition_eq_zero {N n : ℕ} (h3 : 3 ≤ n) (hn : n + 1 ≤ N)
    (μ : Measure (bandedSymmSubmodule N 2)) [μ.IsAddHaarMeasure] :
    μ {w : bandedSymmSubmodule N 2 |
      let A := ((w : selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℝ)) :
        Matrix (Fin N) (Fin N) ℝ)
      (A.leadingPrincipalSubmatrix (Nat.le_of_succ_le hn)).det = 0 ∨
        pentaCommutesCondition A hn (by omega)} = 0 := by
  have h2 : 2 ≤ n := by omega
  obtain ⟨w₀, hw₀_det, hw₀_adj⟩ := exists_banded_det_ne_zero_and_adjCommutator_ne_zero h3 hn
  refine measure_mono_null (fun w hw ↦ ?_) (measure_union_null
    ((analyticOnNhd_leadingDet (Nat.le_of_succ_le hn)).measure_setOf_eq_zero isPreconnected_univ
      ⟨w₀, Set.mem_univ w₀, hw₀_det⟩)
    ((analyticOnNhd_adjConicCommutatorPoly h2 hn).measure_setOf_eq_zero isPreconnected_univ
      ⟨w₀, Set.mem_univ w₀, hw₀_adj⟩))
  simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_univ, true_and] at hw ⊢
  by_cases hdet :
      ((bandedToMatrixCLM N w).leadingPrincipalSubmatrix (Nat.le_of_succ_le hn)).det = 0
  · exact Or.inl hdet
  · exact Or.inr ((adjConicCommutatorPoly_eq_zero_iff h2 hn hdet).mpr (hw.resolve_left hdet))

private lemma dense_inter_of_isOpen {X : Type*} [TopologicalSpace X] {U V : Set X}
    (hUo : IsOpen U) (hUd : Dense U) (hVd : Dense V) : Dense (U ∩ V) := by
  rw [dense_iff_inter_open]; intro W hWo hWne
  obtain ⟨x, hxW, hxU⟩ := dense_iff_inter_open.mp hUd W hWo hWne
  obtain ⟨y, ⟨hyW, hyU⟩, hyV⟩ := dense_iff_inter_open.mp hVd (W ∩ U) (hWo.inter hUo) ⟨x, hxW, hxU⟩
  exact ⟨y, hyW, hyU, hyV⟩

private lemma analytic_ne_zero_open_dense_full {N : ℕ}
    {f : bandedSymmSubmodule N 2 → ℝ} (hf : AnalyticOnNhd ℝ f Set.univ) (hne : ∃ w₀, f w₀ ≠ 0) :
    IsOpen {w : bandedSymmSubmodule N 2 | f w ≠ 0} ∧
      Dense {w : bandedSymmSubmodule N 2 | f w ≠ 0} ∧
      ∀ (μ : Measure (bandedSymmSubmodule N 2)) [μ.IsAddHaarMeasure],
        μ {w : bandedSymmSubmodule N 2 | f w ≠ 0}ᶜ = 0 := by
  obtain ⟨w₀, hw₀⟩ := hne
  have hc : {w : bandedSymmSubmodule N 2 | f w ≠ 0}ᶜ = {w ∈ Set.univ | f w = 0} := by ext; simp
  refine ⟨isOpen_ne.preimage (continuousOn_univ.mp hf.continuousOn), ?_,
    fun μ _ ↦ hc ▸ hf.measure_setOf_eq_zero isPreconnected_univ ⟨w₀, Set.mem_univ w₀, hw₀⟩⟩
  rw [dense_iff_closure_eq, closure_eq_compl_interior_compl, hc,
    hf.interior_setOf_eq_zero_eq_empty isPreconnected_univ ⟨w₀, Set.mem_univ w₀, hw₀⟩,
    Set.compl_empty]

/-- Generic non-commutativity of the pentadiagonal conic forms for `n ≥ 3`: in
`bandedSymmSubmodule N 2`, there exists an open, dense subset `U` of full additive Haar measure on
which every matrix is leading regular and every step `3 ≤ n` (`n + 1 ≤ N`) satisfies
`det A^{(n)} ≠ 0` and `¬ pentaCommutesCondition A hn (by omega)`; consequently that generic set
itself is dense and its complement is Haar-null. -/
theorem conic_noncommute_generic_banded (N : ℕ) :
    let Generic : Set (bandedSymmSubmodule N 2) :=
      {w : bandedSymmSubmodule N 2 |
        let A := ((w : selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℝ)) :
          Matrix (Fin N) (Fin N) ℝ)
        A.IsLeadingRegular ∧
          ∀ (n : ℕ) (h3 : 3 ≤ n) (hn : n + 1 ≤ N),
            (A.leadingPrincipalSubmatrix (Nat.le_of_succ_le hn)).det ≠ 0 ∧
              ¬ pentaCommutesCondition A hn (by omega)}
    (∃ U : Set (bandedSymmSubmodule N 2),
      IsOpen U ∧ Dense U ∧
        (∀ (μ : Measure (bandedSymmSubmodule N 2)) [μ.IsAddHaarMeasure], μ Uᶜ = 0) ∧
        U ⊆ Generic) ∧
      Dense Generic ∧
      (∀ (μ : Measure (bandedSymmSubmodule N 2)) [μ.IsAddHaarMeasure], μ Genericᶜ = 0) := by
  dsimp only
  let Reg : Set (bandedSymmSubmodule N 2) :=
    {w : bandedSymmSubmodule N 2 | (bandedToMatrixCLM N w).IsLeadingRegular}
  let StepOpen (k : Fin N) : Set (bandedSymmSubmodule N 2) :=
    if hk : 3 ≤ k.1 then
      {w | ((bandedToMatrixCLM N w).leadingPrincipalSubmatrix (Nat.le_of_lt k.isLt)).det ≠ 0} ∩
        {w | adjConicCommutatorPoly (by omega : 2 ≤ k.1) k.isLt w ≠ 0}
    else Set.univ
  let U : Set (bandedSymmSubmodule N 2) := Reg ∩ ⋂ k : Fin N, StepOpen k
  have hStep (k : Fin N) : IsOpen (StepOpen k) ∧ Dense (StepOpen k) ∧
      ∀ (μ : Measure (bandedSymmSubmodule N 2)) [μ.IsAddHaarMeasure], μ (StepOpen k)ᶜ = 0 := by
    dsimp only [StepOpen]; split_ifs with hk
    · obtain ⟨w₀, hw₀_det, hw₀_adj⟩ :=
        exists_banded_det_ne_zero_and_adjCommutator_ne_zero hk k.isLt
      have hA := analytic_ne_zero_open_dense_full
        (analyticOnNhd_leadingDet (Nat.le_of_lt k.isLt)) ⟨w₀, hw₀_det⟩
      have hB := analytic_ne_zero_open_dense_full
        (analyticOnNhd_adjConicCommutatorPoly (by omega : 2 ≤ k.1) k.isLt) ⟨w₀, hw₀_adj⟩
      exact ⟨hA.1.inter hB.1, dense_inter_of_isOpen hA.1 hA.2.1 hB.2.1, fun μ _ ↦ by
        rw [Set.compl_inter]; exact measure_union_null (hA.2.2 μ) (hB.2.2 μ)⟩
    · exact ⟨isOpen_univ, dense_univ, fun μ _ ↦ by simp⟩
  have hInter_dense (s : Finset (Fin N)) :
      IsOpen (⋂ k ∈ s, StepOpen k) ∧ Dense (⋂ k ∈ s, StepOpen k) := by
    classical
    induction s using Finset.induction_on with
    | empty => simp [isOpen_univ, dense_univ]
    | insert a t _ ih =>
      rw [Finset.set_biInter_insert]
      exact ⟨(hStep a).1.inter ih.1, dense_inter_of_isOpen (hStep a).1 (hStep a).2.1 ih.2⟩
  have hU_dense : Dense U := by
    rw [show U = Reg ∩ ⋂ k ∈ (Finset.univ : Finset (Fin N)), StepOpen k by simp [U]]
    exact dense_inter_of_isOpen (isOpen_isLeadingRegular_bandedSymmSubmodule N 2)
      (dense_isLeadingRegular_bandedSymmSubmodule (Or.inl (by decide)))
      (hInter_dense Finset.univ).2
  have hU_null : ∀ (μ : Measure (bandedSymmSubmodule N 2)) [μ.IsAddHaarMeasure], μ Uᶜ = 0 :=
    fun μ _ ↦ by
      rw [show Uᶜ = Regᶜ ∪ ⋃ k : Fin N, (StepOpen k)ᶜ by simp [U, Set.compl_iInter]]
      exact measure_union_null
        (addHaar_not_isLeadingRegular_bandedSymmSubmodule_eq_zero (Or.inl (by decide)) μ)
        (measure_iUnion_null fun k ↦ (hStep k).2.2 μ)
  have hU_sub : U ⊆
      {w : bandedSymmSubmodule N 2 |
        let A := bandedToMatrixCLM N w
        A.IsLeadingRegular ∧ ∀ (n : ℕ) (h3 : 3 ≤ n) (hn : n + 1 ≤ N),
          (A.leadingPrincipalSubmatrix (Nat.le_of_succ_le hn)).det ≠ 0 ∧
            ¬ pentaCommutesCondition A hn (by omega)} := by
    rintro w ⟨hwReg, hwInter⟩; refine ⟨hwReg, fun n h3 hn ↦ ?_⟩
    have hwk := Set.mem_iInter.mp hwInter ⟨n, by omega⟩
    dsimp only [StepOpen] at hwk; simp only [h3, ↓reduceDIte] at hwk
    exact ⟨hwk.1, fun hc ↦
      hwk.2 ((adjConicCommutatorPoly_eq_zero_iff (by omega : 2 ≤ n) hn hwk.1).mpr hc)⟩
  exact ⟨⟨U, (isOpen_isLeadingRegular_bandedSymmSubmodule N 2).inter
      (isOpen_iInter_of_finite fun k ↦ (hStep k).1), hU_dense, hU_null, hU_sub⟩,
    hU_dense.mono hU_sub,
    fun μ _ ↦ measure_mono_null (Set.compl_subset_compl.mpr hU_sub) (hU_null μ)⟩

end FinTwoAndGenericity

/-! ### 4. Strict Inclusion `PentaAlphaCondition → pentaCommutesCondition` (`comparison.pdf`) -/

section AlphaAndComparisonWitness

private lemma matrix_entry_eq_sum_eigenbasis {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    {b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))} {μ : Fin n → ℝ}
    (hb : ∀ r : Fin n, M *ᵥ ⇑(b r) = μ r • ⇑(b r)) (k l : Fin n) :
    M k l = ∑ r : Fin n, μ r * ⇑(b r) k * ⇑(b r) l := by
  rw [show M k l = (M *ᵥ Pi.single l (1 : ℝ)) k by simp [mulVec, dotProduct, Pi.single_apply],
    ← sum_basis_apply_smul_eq b (Pi.single l (1 : ℝ)), mulVec_sum]
  simp only [Finset.sum_apply, mulVec_smul, hb, Pi.smul_apply, smul_eq_mul, dotProduct,
    Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma tailSubTwo_decomp_of_pentaAlpha {n : ℕ} (h2 : 2 ≤ n) {M : Matrix (Fin n) (Fin n) ℝ}
    {b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))} {μ : Fin n → ℝ}
    (hb : ∀ r : Fin n, M *ᵥ ⇑(b r) = μ r • ⇑(b r)) {I : Finset (Fin n)} {α : ℝ}
    (hr : ∀ r : Fin n, tailVecTwo h2 ⇑(b r) 1 ≠ 0 ∧
      if r ∈ I then tailVecTwo h2 ⇑(b r) 0 / tailVecTwo h2 ⇑(b r) 1 = α
      else tailVecTwo h2 ⇑(b r) 0 / tailVecTwo h2 ⇑(b r) 1 = -1 / α) :
    ∃ cI cJ : ℝ,
      tailSubTwo h2 M 0 0 = α ^ 2 * cI + (1 / α ^ 2) * cJ ∧
      tailSubTwo h2 M 0 1 = α * cI - (1 / α) * cJ ∧
      tailSubTwo h2 M 1 0 = α * cI - (1 / α) * cJ ∧
      tailSubTwo h2 M 1 1 = cI + cJ := by
  classical
  have hvI (r : Fin n) (hm : r ∈ I) : tailVecTwo h2 ⇑(b r) 0 = α * tailVecTwo h2 ⇑(b r) 1 :=
    (div_eq_iff (hr r).1).mp (by simpa [hm] using (hr r).2)
  have hvIc (r : Fin n) (hm : r ∈ Iᶜ) :
      tailVecTwo h2 ⇑(b r) 0 = (-1 / α) * tailVecTwo h2 ⇑(b r) 1 :=
    (div_eq_iff (hr r).1).mp (by simpa [Finset.mem_compl.mp hm] using (hr r).2)
  have hentry (i j : Fin 2) : tailSubTwo h2 M i j =
      (∑ r ∈ I, μ r * tailVecTwo h2 ⇑(b r) i * tailVecTwo h2 ⇑(b r) j) +
        ∑ r ∈ Iᶜ, μ r * tailVecTwo h2 ⇑(b r) i * tailVecTwo h2 ⇑(b r) j := by
    rw [tailSubTwo, submatrix_apply, matrix_entry_eq_sum_eigenbasis hb,
      ← Finset.sum_add_sum_compl I]; simp only [tailVecTwo_apply]
  have h01 : tailSubTwo h2 M 0 1 = α * (∑ r ∈ I, μ r * tailVecTwo h2 ⇑(b r) 1 ^ 2) -
      (1 / α) * ∑ r ∈ Iᶜ, μ r * tailVecTwo h2 ⇑(b r) 1 ^ 2 := by
    rw [hentry 0 1, sub_eq_add_neg, Finset.mul_sum, ← neg_mul, Finset.mul_sum]
    exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun r hm ↦ by rw [hvI r hm]; ring)
      (Finset.sum_congr rfl fun r hm ↦ by rw [hvIc r hm]; ring)
  have h10 : tailSubTwo h2 M 1 0 = tailSubTwo h2 M 0 1 := by
    simp only [tailSubTwo, submatrix_apply, matrix_entry_eq_sum_eigenbasis hb]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  refine ⟨∑ r ∈ I, μ r * tailVecTwo h2 ⇑(b r) 1 ^ 2,
    ∑ r ∈ Iᶜ, μ r * tailVecTwo h2 ⇑(b r) 1 ^ 2, ?_, h01, h10.trans h01, ?_⟩
  · rw [hentry 0 0, Finset.mul_sum, Finset.mul_sum]; exact congrArg₂ (· + ·)
      (Finset.sum_congr rfl fun r hm ↦ by rw [hvI r hm]; ring)
      (Finset.sum_congr rfl fun r hm ↦ by rw [hvIc r hm]; ring)
  · rw [hentry 1 1]; exact congrArg₂ (· + ·)
      (Finset.sum_congr rfl fun _ _ ↦ by ring) (Finset.sum_congr rfl fun _ _ ↦ by ring)

/-- Whenever `A.IsLeadingRegular`, `det A^{(n)} ≠ 0`, and `PentaAlphaCondition` holds at step
`n`, both conic forms `conicFirstForm` and `conicInvForm` commute and `pentaCommutesCondition`
holds. -/
theorem pentaCommutesCondition_of_pentaAlphaCondition {N n : ℕ}
    {A : Matrix (Fin N) (Fin N) ℝ} (hreg : A.IsLeadingRegular) (h2 : 2 ≤ n) (hn : n + 1 ≤ N)
    (hdet : (A.leadingPrincipalSubmatrix (Nat.le_of_succ_le hn)).det ≠ 0)
    (hα : PentaAlphaCondition h2 (leadingEigenbasisPosLast hreg n (Nat.le_of_succ_le hn))) :
    pentaCommutesCondition A hn h2 ∧
      Commute (conicFirstForm A hn h2)
        (conicInvForm A (Nat.le_of_succ_le hn) h2) := by
  let hn₀ := Nat.le_of_succ_le hn; let B := A.leadingPrincipalSubmatrix hn₀
  let b := leadingEigenbasisPosLast hreg n hn₀
  let lam : Fin n → ℝ := fun r ↦ (hreg.isHermitian.leadingPrincipalSubmatrix hn₀).eigenvaluesInc
    (Fin.cast (Fintype.card_fin n).symm r)
  have hb : ∀ r : Fin n, B *ᵥ ⇑(b r) = lam r • ⇑(b r) := leadingEigenbasisPosLast_mulVec hreg hn₀
  have hlam : ∀ r : Fin n, lam r ≠ 0 := eigenvalues_ne_zero_of_det_ne_zero hdet hb
  have hb_inv : ∀ r : Fin n, B⁻¹ *ᵥ ⇑(b r) = (lam r)⁻¹ • ⇑(b r) := fun r ↦ by
    have hmul : B⁻¹ *ᵥ (B *ᵥ ⇑(b r)) = ⇑(b r) := by
      rw [mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet), one_mulVec]
    rw [hb r, mulVec_smul] at hmul
    have hsc := congrArg ((lam r)⁻¹ • ·) hmul
    rwa [smul_smul, inv_mul_cancel₀ (hlam r), one_smul] at hsc
  obtain ⟨I, -, -, -, -, α, hα0, -, hr⟩ := (pentaAlphaCondition_def h2 b).mp hα
  obtain ⟨c₁, d₁, h1_00, h1_01, h1_10, h1_11⟩ := tailSubTwo_decomp_of_pentaAlpha h2 hb hr
  obtain ⟨c₂, d₂, h2_00, h2_01, h2_10, h2_11⟩ := tailSubTwo_decomp_of_pentaAlpha h2 hb_inv hr
  have hkey (x y z w : ℝ) :
      (α ^ 2 * x + 1 / α ^ 2 * y) * (α * z - 1 / α * w) + (α * x - 1 / α * y) * (z + w) =
      (α ^ 2 * z + 1 / α ^ 2 * w) * (α * x - 1 / α * y) + (α * z - 1 / α * w) * (x + y) := by
    have hi : α * (1 / α) = 1 := mul_one_div_cancel hα0
    have hi2 : α * (1 / α ^ 2) = 1 / α := by
      rw [mul_one_div, div_eq_div_iff (pow_ne_zero 2 hα0) hα0]; ring
    linear_combination (α * z * y - α * x * w) * hi + (y * z - x * w) * hi2
  have hcomm_tail : Commute (tailSubTwo h2 B) (tailSubTwo h2 B⁻¹) := by
    rw [Commute, SemiconjBy]; ext i j
    rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1) with rfl | rfl <;>
      rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1) with rfl | rfl <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_two, h1_00, h1_01, h1_10, h1_11,
        h2_00, h2_01, h2_10, h2_11]
    · ring
    · exact hkey c₁ d₁ c₂ d₂
    · linear_combination hkey c₂ d₂ c₁ d₁
    · ring
  have hcomm : Commute (conicFirstForm A hn h2) (conicInvForm A hn₀ h2) := by
    rw [conicFirstForm_eq_tailSubTwo_add, show conicInvForm A hn₀ h2 = tailSubTwo h2 B⁻¹ from rfl]
    exact hcomm_tail.add_left (Commute.smul_left (Commute.one_left _) _)
  exact ⟨(pentaCommutesCondition_iff_commute hreg.isHermitian hn h2).mpr hcomm, hcomm⟩

/-- Concrete all-integer `5 × 5` regular `(2, 2)`-banded symmetric matrix witnessing that
`pentaCommutesCondition` holds and yields `4` conic intersections while `¬ PentaAlphaCondition`
restricts `pentaLineSolutions` and `stepAlgSolutions` to `2` antipodal points
(`comparison.pdf`). -/
def pentaComparisonFive : Matrix (Fin 5) (Fin 5) ℝ :=
  ![![1, 1, 1, 0, 0], ![1, 3, 1, 1, 0], ![1, 1, 2, 0, 2], ![0, 1, 0, 5, 1], ![0, 0, 2, 1, 0]]

theorem pentaComparisonFive_def :
    pentaComparisonFive =
      ![![1, 1, 1, 0, 0], ![1, 3, 1, 1, 0], ![1, 1, 2, 0, 2], ![0, 1, 0, 5, 1],
        ![0, 0, 2, 1, 0]] := by rfl

@[simp, grind =]
theorem pentaComparisonFive_apply (i j : Fin 5) :
    pentaComparisonFive i j =
      (![![1, 1, 1, 0, 0], ![1, 3, 1, 1, 0], ![1, 1, 2, 0, 2], ![0, 1, 0, 5, 1],
        ![0, 0, 2, 1, 0]] : Matrix (Fin 5) (Fin 5) ℝ) i j := by rfl

theorem pentaComparisonFive_isHermitian : pentaComparisonFive.IsHermitian := by
  ext i j; simp only [conjTranspose_apply, star_trivial, pentaComparisonFive_apply]
  fin_cases i <;> fin_cases j <;> rfl

theorem pentaComparisonFive_isBanded :
    pentaComparisonFive.IsBanded 2 2 ∧ ¬ pentaComparisonFive.IsBanded 1 1 := by
  refine ⟨fun i j hgt ↦ ?_, fun h1 ↦ by simpa using h1 0 2 (by decide)⟩
  fin_cases i <;> fin_cases j <;> first | exact absurd hgt (by decide) | rfl

private noncomputable def pentaChar5 : Matrix (Fin 5) (Fin 5) ℝ[X] :=
  ![![X - 1, -1, -1, 0, 0], ![-1, X - 3, -1, -1, 0], ![-1, -1, X - 2, 0, -2],
    ![0, -1, 0, X - 5, -1], ![0, 0, -2, -1, X]]

private lemma det3 {M : Matrix (Fin 3) (Fin 3) ℝ[X]} (a b c d e f g h k p : ℝ[X])
    (hp : a * e * k + b * f * g + c * d * h - c * e * g - b * d * k - a * f * h = p)
    (hm : M 0 0 = a ∧ M 0 1 = b ∧ M 0 2 = c ∧ M 1 0 = d ∧ M 1 1 = e ∧ M 1 2 = f ∧
      M 2 0 = g ∧ M 2 1 = h ∧ M 2 2 = k := by
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) : M.det = p := by
  rw [det_fin_three, hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2.1, hm.2.2.2.2.2.1,
    hm.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.2]; linear_combination hp

private lemma charmatrix_leading_pentaChar5 {n : ℕ} (hn : n ≤ 5) :
    (pentaComparisonFive.leadingPrincipalSubmatrix hn).charmatrix =
      pentaChar5.submatrix (Fin.castLE hn) (Fin.castLE hn) := by
  have h5 : pentaComparisonFive.charmatrix = pentaChar5 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [charmatrix, pentaChar5, map_ofNat]
  ext i j; rw [← h5, submatrix_apply]
  by_cases hij : i = j
  · subst hij; simp [charmatrix_apply_eq]
  · simp [hij]

private lemma fin4_vals : ((0 : Fin 4) : ℕ) = 0 ∧ ((1 : Fin 4) : ℕ) = 1 ∧
    ((2 : Fin 4) : ℕ) = 2 ∧ ((3 : Fin 4) : ℕ) = 3 := ⟨rfl, rfl, rfl, rfl⟩

private lemma fin5_vals : ((0 : Fin 5) : ℕ) = 0 ∧ ((1 : Fin 5) : ℕ) = 1 ∧
    ((2 : Fin 5) : ℕ) = 2 ∧ ((3 : Fin 5) : ℕ) = 3 ∧ ((4 : Fin 5) : ℕ) = 4 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

private lemma det4_row3 {N : Matrix (Fin 4) (Fin 4) ℝ[X]} (b d d1 d3 p : ℝ[X])
    (hr : N 3 0 = 0 ∧ N 3 1 = b ∧ N 3 2 = 0 ∧ N 3 3 = d)
    (h1 : (N.submatrix (Fin.succAbove 3) (Fin.succAbove 1)).det = d1)
    (h3 : (N.submatrix (Fin.succAbove 3) (Fin.succAbove 3)).det = d3)
    (hp : b * d1 + d * d3 = p) : N.det = p := by
  rw [Matrix.det_succ_row N 3, Fin.sum_univ_four, hr.1, hr.2.1, hr.2.2.1, hr.2.2.2, h1, h3]
  simp only [fin4_vals.1, fin4_vals.2.1, fin4_vals.2.2.1, fin4_vals.2.2.2]; linear_combination hp

private lemma pentaComparisonFive_charpolys :
    (pentaComparisonFive.leadingPrincipalSubmatrix (by decide : 1 ≤ 5)).charpoly = X - 1 ∧
    (pentaComparisonFive.leadingPrincipalSubmatrix (by decide : 2 ≤ 5)).charpoly =
      X ^ 2 - 4 * X + 2 ∧
    (pentaComparisonFive.leadingPrincipalSubmatrix (by decide : 3 ≤ 5)).charpoly =
      X ^ 3 - 6 * X ^ 2 + 8 * X - 2 ∧
    (pentaComparisonFive.leadingPrincipalSubmatrix (by decide : 4 ≤ 5)).charpoly =
      X ^ 4 - 11 * X ^ 3 + 37 * X ^ 2 - 39 * X + 9 ∧
    (pentaComparisonFive.leadingPrincipalSubmatrix (by decide : 5 ≤ 5)).charpoly =
      X ^ 5 - 11 * X ^ 4 + 32 * X ^ 3 + 3 * X ^ 2 - 87 * X + 38 := by
  have hp1 : (pentaComparisonFive.leadingPrincipalSubmatrix (by decide : 1 ≤ 5)).charpoly =
      X - 1 := by rw [charpoly, charmatrix_leading_pentaChar5, det_fin_one]; rfl
  have hp2 : (pentaComparisonFive.leadingPrincipalSubmatrix (by decide : 2 ≤ 5)).charpoly =
      X ^ 2 - 4 * X + 2 := by
    rw [charpoly, charmatrix_leading_pentaChar5, det_fin_two]
    change ((X : ℝ[X]) - 1) * (X - 3) - (-1) * (-1) = _; ring
  have hp3 : (pentaComparisonFive.leadingPrincipalSubmatrix (by decide : 3 ≤ 5)).charpoly =
      X ^ 3 - 6 * X ^ 2 + 8 * X - 2 := by
    rw [charpoly, charmatrix_leading_pentaChar5]
    exact det3 (X - 1) (-1) (-1) (-1) (X - 3) (-1) (-1) (-1) (X - 2) _ (by ring)
  have hp4 : (pentaComparisonFive.leadingPrincipalSubmatrix (by decide : 4 ≤ 5)).charpoly =
      X ^ 4 - 11 * X ^ 3 + 37 * X ^ 2 - 39 * X + 9 := by
    rw [charpoly, charmatrix_leading_pentaChar5]
    exact det4_row3 (-1) (X - 5) (X ^ 2 - 3 * X + 1) (X ^ 3 - 6 * X ^ 2 + 8 * X - 2) _
      ⟨rfl, rfl, rfl, rfl⟩ (det3 (X - 1) (-1) 0 (-1) (-1) (-1) (-1) (X - 2) 0 _ (by ring))
      (det3 (X - 1) (-1) (-1) (-1) (X - 3) (-1) (-1) (-1) (X - 2) _ (by ring)) (by ring)
  have hp5 : (pentaComparisonFive.leadingPrincipalSubmatrix (by decide : 5 ≤ 5)).charpoly =
      X ^ 5 - 11 * X ^ 4 + 32 * X ^ 3 + 3 * X ^ 2 - 87 * X + 38 := by
    rw [charpoly, charmatrix_leading_pentaChar5]
    let M := pentaChar5.submatrix
      (Fin.castLE (by decide : 5 ≤ 5)) (Fin.castLE (by decide : 5 ≤ 5))
    have hd2 : (M.submatrix (Fin.succAbove 4) (Fin.succAbove 2)).det =
        2 * X ^ 3 - 18 * X ^ 2 + 43 * X - 18 := by
      let N2 := M.submatrix (Fin.succAbove 4) (Fin.succAbove 2)
      have h0 : (N2.submatrix Fin.succ (Fin.succAbove 0)).det = 2 * X ^ 2 - 16 * X + 29 :=
        det3 (X - 3) (-1) 0 (-1) 0 (-2) (-1) (X - 5) (-1) _ (by ring)
      have h1 : (N2.submatrix Fin.succ (Fin.succAbove 1)).det = 11 - 2 * X :=
        det3 (-1) (-1) 0 (-1) 0 (-2) 0 (X - 5) (-1) _ (by ring)
      change N2.det = _
      rw [Matrix.det_succ_row_zero, Fin.sum_univ_four, show N2 0 0 = X - 1 from rfl,
        show N2 0 1 = -1 from rfl, show N2 0 2 = 0 from rfl, show N2 0 3 = 0 from rfl, h0, h1]
      simp only [fin4_vals.1, fin4_vals.2.1, fin4_vals.2.2.1, fin4_vals.2.2.2]; ring
    have hd3 : (M.submatrix (Fin.succAbove 4) (Fin.succAbove 3)).det =
        -X ^ 3 + 6 * X ^ 2 - 10 * X + 2 :=
      det4_row3 (-1) (-1) (2 * X) (X ^ 3 - 6 * X ^ 2 + 8 * X - 2) _ ⟨rfl, rfl, rfl, rfl⟩
        (det3 (X - 1) (-1) 0 (-1) (-1) 0 (-1) (X - 2) (-2) _ (by ring))
        (det3 (X - 1) (-1) (-1) (-1) (X - 3) (-1) (-1) (-1) (X - 2) _ (by ring)) (by ring)
    have hd4 : (M.submatrix (Fin.succAbove 4) (Fin.succAbove 4)).det =
        X ^ 4 - 11 * X ^ 3 + 37 * X ^ 2 - 39 * X + 9 := by
      rw [← hp4, charpoly, charmatrix_leading_pentaChar5]
      congr 1; ext i j; fin_cases i <;> fin_cases j <;> rfl
    change M.det = _; rw [Matrix.det_succ_row M 4, Fin.sum_univ_five, show M 4 0 = 0 from rfl,
      show M 4 1 = 0 from rfl, show M 4 2 = -2 from rfl, show M 4 3 = -1 from rfl,
      show M 4 4 = X from rfl, hd2, hd3, hd4]
    simp only [fin5_vals.1, fin5_vals.2.1, fin5_vals.2.2.1, fin5_vals.2.2.2.1,
      fin5_vals.2.2.2.2]; ring
  exact ⟨hp1, hp2, hp3, hp4, hp5⟩

private lemma isCoprime_of_mul_eq_C {p q u v : ℝ[X]} {c : ℝ} (hc : c ≠ 0)
    (h : u * p + v * q = C c) : IsCoprime p q :=
  ⟨C c⁻¹ * u, C c⁻¹ * v, by
    rw [show C c⁻¹ * u * p + C c⁻¹ * v * q = C c⁻¹ * (u * p + v * q) by ring, h, ← C_mul,
      inv_mul_cancel₀ hc, C_1]⟩

theorem pentaComparisonFive_isLeadingRegular : pentaComparisonFive.IsLeadingRegular := by
  obtain ⟨hp1, hp2, hp3, hp4, hp5⟩ := pentaComparisonFive_charpolys
  rw [isLeadingRegular_iff_isCoprime_charpoly pentaComparisonFive_isHermitian]; intro n hn
  rcases (show n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 by omega) with rfl | rfl | rfl | rfl | rfl
  · rw [show (pentaComparisonFive.leadingPrincipalSubmatrix (Nat.le_of_succ_le hn)).charpoly = 1
      from charpoly_isEmpty]; exact isCoprime_one_left
  · rw [hp1, hp2]; exact ⟨X - 3, -1, by ring⟩
  · rw [hp2, hp3]; exact isCoprime_of_mul_eq_C (by norm_num : (2 : ℝ) ≠ 0)
      (by rw [map_ofNat C 2]; ring) (u := X ^ 2 - 5 * X + 4) (v := -X + 3)
  · rw [hp3, hp4]
    exact ⟨2 * X ^ 3 - 21 * X ^ 2 + 64 * X - 50, -2 * X ^ 2 + 11 * X - 11, by ring⟩
  · rw [hp4, hp5]; exact isCoprime_of_mul_eq_C (by norm_num : (30603 : ℝ) ≠ 0)
      (by rw [map_ofNat C 30603]; ring)
      (u := 650 * X ^ 4 - 5407 * X ^ 3 + 7886 * X ^ 2 + 12927 * X - 20489)
      (v := -650 * X ^ 3 + 5407 * X ^ 2 - 11136 * X + 5658)

/-- **Strict inclusion witness (`comparison.pdf`)**: on `pentaComparisonFive` at step `n = 4`,
`det A^{(4)} = 9 ≠ 0`, `Q₁ = diag(2, 5)` and `Q₂ = diag(1, 2 / 9)` are non-scalar and commute
(`pentaCommutesCondition`), so `pentaConicSolutions` has exact cardinality `4` (`{![2, 1],
![-2, -1], ![2, -1], ![-2, 1]}`); yet `¬ PentaAlphaCondition` holds (`[tailSubTwo A^{(4)},
tailSubTwo (A^{(4)}^2)]_{0,1} = -3 ≠ 0`), restricting `stepAlgSolutions` and `pentaLineSolutions`
to `{![2, 1], ![-2, -1]}`. -/
theorem pentaComparisonFive_strict_inclusion_witness :
    let A := pentaComparisonFive
    let hreg := pentaComparisonFive_isLeadingRegular
    let hn : 4 + 1 ≤ 5 := by decide
    let hn0 : 4 ≤ 5 := by decide
    let h2 : 2 ≤ 4 := by decide
    let Q₁ := conicFirstForm A hn h2
    let Q₂ := conicInvForm A hn0 h2
    let b := leadingEigenbasisPosLast hreg 4 hn0
    let a := leadingBorderVec A hn
    let xi : Fin 4 → ℝ := fun r ↦ |a ⬝ᵥ ⇑(b r)|
    let Rsq := leadingBorderNormSq A hn
    A.IsLeadingRegular ∧ A.IsBanded 2 2 ∧ ¬ A.IsBanded 1 1 ∧
      (A.leadingPrincipalSubmatrix hn0).det = 9 ∧
      Q₁ = ![![2, 0], ![0, 5]] ∧ (¬ ∃ c : ℝ, Q₁ = c • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ∧
      Q₂ = ![![1, 0], ![0, 2 / 9]] ∧ (¬ ∃ c : ℝ, Q₂ = c • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ∧
      Commute Q₁ Q₂ ∧ pentaCommutesCondition A hn h2 ∧ Rsq = 5 ∧
      ((A.leadingPrincipalSubmatrix hn ^ 3).trace -
        (A.leadingPrincipalSubmatrix hn0 ^ 3).trace - leadingTraceDiff A hn ^ 3) / 3 = 13 ∧
      leadingTraceDiff A hn -
        (A.leadingPrincipalSubmatrix hn).det / (A.leadingPrincipalSubmatrix hn0).det = 38 / 9 ∧
      pentaConicSolutions A hn h2 =
        ({![2, 1], ![-2, -1], ![2, -1], ![-2, 1]} : Set (Fin 2 → ℝ)) ∧
      (∃ F : Finset (Fin 2 → ℝ),
        (↑F : Set (Fin 2 → ℝ)) = pentaConicSolutions A hn h2 ∧ F.card = 4) ∧
      ¬ PentaAlphaCondition h2 b ∧
      (stepAlgSolutions 2 b xi Rsq 0 : Set (Fin 4 → ℝ)) = {a, -a} ∧
      (stepAlgSolutions 2 b xi Rsq 0).card = 2 ∧
      pentaLineSolutions h2 b xi = ({![2, 1], ![-2, -1]} : Set (Fin 2 → ℝ)) ∧
      (∃ F : Finset (Fin 2 → ℝ),
        (↑F : Set (Fin 2 → ℝ)) = pentaLineSolutions h2 b xi ∧ F.card = 2) := by
  dsimp only; let A := pentaComparisonFive; let hreg := pentaComparisonFive_isLeadingRegular
  let hn : 4 + 1 ≤ 5 := (by decide); let hn0 : 4 ≤ 5 := (by decide); let h2 : 2 ≤ 4 := (by decide)
  let A4 := A.leadingPrincipalSubmatrix hn0
  let B4 : Matrix (Fin 4) (Fin 4) ℝ :=
    ![![23 / 9, -5 / 9, -1, 1 / 9], ![-5 / 9, 5 / 9, 0, -1 / 9],
      ![-1, 0, 1, 0], ![1 / 9, -1 / 9, 0, 2 / 9]]
  have hinv4 : A4⁻¹ = B4 := Matrix.inv_eq_right_inv (by
    ext i j; rw [Matrix.mul_apply, Fin.sum_univ_four]
    fin_cases i <;> fin_cases j <;>
      simp [A4, B4, A, leadingPrincipalSubmatrix_apply] <;> norm_num)
  have hdet4 : A4.det = 9 := by
    have hev := congrArg (eval (0 : ℝ)) pentaComparisonFive_charpolys.2.2.2.1
    simp only [eval_charpoly, scalar_apply, diagonal_zero, zero_sub, det_neg, Fintype.card_fin,
      eval_add, eval_sub, eval_pow, eval_mul, eval_X, eval_ofNat] at hev
    norm_num at hev; exact hev
  have hQ₁ : conicFirstForm A hn h2 = ![![2, 0], ![0, 5]] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [conicFirstForm_apply, A]
  have hQ₂ : conicInvForm A hn0 h2 = ![![1, 0], ![0, 2 / 9]] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      · rw [conicInvForm_apply, show (A.leadingPrincipalSubmatrix hn0)⁻¹ = B4 from hinv4]
        simp [B4]
  have hns_diag (Q : Matrix (Fin 2) (Fin 2) ℝ) (hne : Q 0 0 ≠ Q 1 1) :
      ¬ ∃ c : ℝ, Q = c • 1 := fun ⟨c, hc⟩ ↦ hne (by rw [hc]; simp)
  have hcomm_Q : Commute (conicFirstForm A hn h2) (conicInvForm A hn0 h2) := by
    rw [Commute, SemiconjBy]; ext i j
    rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, hQ₁, hQ₂]
    fin_cases i <;> fin_cases j <;> simp [mul_comm]
  have ha_eq : leadingBorderVec A hn = ![0, 0, 2, 1] := by ext i; fin_cases i <;> simp [A]
  have hh_eq : leadingTraceDiff A hn = 0 := by
    rw [isHermitian_leadingTraceDiff_eq_diag pentaComparisonFive_isHermitian hn]; simp
  have hRsq : leadingBorderNormSq A hn = 5 := by
    rw [isHermitian_leadingBorderNormSq_eq_dotProduct pentaComparisonFive_isHermitian hn, ha_eq]
    simp [dotProduct, Fin.sum_univ_four]; norm_num
  have hρ₁ : ((A.leadingPrincipalSubmatrix hn ^ 3).trace -
      (A4 ^ 3).trace - leadingTraceDiff A hn ^ 3) / 3 = 13 := by
    have hcub := isHermitian_leadingBorderVec_cubic_eq_trace pentaComparisonFive_isHermitian hn
    have hmul_a : leadingBorderVec A hn ⬝ᵥ (A4 *ᵥ leadingBorderVec A hn) = 13 := by
      rw [ha_eq]
      simp [A4, A, mulVec, dotProduct, Fin.sum_univ_four, leadingPrincipalSubmatrix_apply]
      norm_num
    dsimp only at hcub; rw [hh_eq] at hcub ⊢; linarith
  have hρ₂ : leadingTraceDiff A hn - (A.leadingPrincipalSubmatrix hn).det / A4.det = 38 / 9 := by
    rw [← isHermitian_leadingBorderVec_inv_eq_det pentaComparisonFive_isHermitian hn
        (by rw [hdet4]; norm_num),
      show (A.leadingPrincipalSubmatrix hn0)⁻¹ = B4 from hinv4, ha_eq]
    simp [B4, mulVec, dotProduct, Fin.sum_univ_four]; norm_num
  have hS_eq : pentaConicSolutions A hn h2 =
      ({![2, 1], ![-2, -1], ![2, -1], ![-2, 1]} : Set (Fin 2 → ℝ)) := by
    rw [pentaConicSolutions_def, hRsq, hρ₁, hρ₂, hQ₁, hQ₂]; ext u
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨hu0, hu1, _⟩ ↦ ?_, fun h ↦ by rcases h with rfl | rfl | rfl | rfl <;>
      simp [dotProduct, mulVec, Fin.sum_univ_two] <;> norm_num⟩
    simp only [dotProduct, Fin.sum_univ_two, mulVec, Matrix.cons_val_zero,
      Matrix.cons_val_one] at hu0 hu1
    have hy : u 1 = 1 ∨ u 1 = -1 := sq_eq_one_iff.mp (by linarith)
    have hx : u 0 = 2 ∨ u 0 = -2 :=
      sq_eq_sq_iff_eq_or_eq_neg.mp (show u 0 ^ 2 = 2 ^ 2 by linarith)
    rw [show u = ![u 0, u 1] by ext i; fin_cases i <;> rfl]
    rcases hx with h0 | h0 <;> rcases hy with h1 | h1 <;> simp [h0, h1]
  classical
  have hne2 (a b c d : ℝ) (h : a ≠ c ∨ b ≠ d) : (![a, b] : Fin 2 → ℝ) ≠ ![c, d] :=
    fun heq ↦ h.elim (· (congrFun heq 0)) (· (congrFun heq 1))
  let F4 : Finset (Fin 2 → ℝ) := {![2, 1], ![-2, -1], ![2, -1], ![-2, 1]}
  have hF4_card : F4.card = 4 := by
    have h2n2 : (2 : ℝ) ≠ -2 := by norm_num
    have h1n1 : (1 : ℝ) ≠ -1 := by norm_num
    rw [Finset.card_insert_of_notMem (by simp [hne2, h2n2, h1n1]),
      Finset.card_insert_of_notMem (by simp [hne2, h2n2.symm, h1n1.symm]),
      Finset.card_pair (hne2 _ _ _ _ (Or.inl h2n2))]
  have hnot_α : ¬ PentaAlphaCondition h2 (leadingEigenbasisPosLast hreg 4 hn0) := fun hα ↦ by
    have h01 := congrFun (congrFun (commute_tailTwo_sq_of_pentaAlphaCondition h2
      (leadingEigenbasisPosLast_mulVec hreg hn0) hα) 0) 1
    simp only [Matrix.mul_apply, Fin.sum_univ_two, submatrix_apply, sq, Fin.sum_univ_four,
      leadingPrincipalSubmatrix_apply, pentaComparisonFive_apply] at h01; norm_num at h01
  obtain ⟨hstep_set, hstep_card⟩ :=
    (thm_penta_main hreg pentaComparisonFive_isBanded.1 h2 hn).2.2.2.2.1.mp hnot_α
  let b := leadingEigenbasisPosLast hreg 4 hn0
  let xi : Fin 4 → ℝ := fun r ↦ |leadingBorderVec A hn ⬝ᵥ ⇑(b r)|
  let Rsq := leadingBorderNormSq A hn
  have hRsq_sum : Rsq = ∑ r : Fin 4, xi r ^ 2 := by
    rw [show Rsq = leadingBorderVec A hn ⬝ᵥ leadingBorderVec A hn from
        isHermitian_leadingBorderNormSq_eq_dotProduct pentaComparisonFive_isHermitian hn,
      dotProduct_self_eq_sum_orthonormalBasis b]
    exact Finset.sum_congr rfl fun _ _ ↦ (sq_abs _).symm
  have hline_set : pentaLineSolutions h2 b xi = ({![2, 1], ![-2, -1]} : Set (Fin 2 → ℝ)) := by
    ext u; rw [mem_pentaLineSolutions_iff_padTailTwo_mem h2 b (fun _ ↦ abs_nonneg _) u,
      ← hRsq_sum, ← Finset.mem_coe, hstep_set, Set.mem_insert_iff, Set.mem_singleton_iff,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    have hp1 : padTailTwo h2 (![2, 1] : Fin 2 → ℝ) = leadingBorderVec A hn := by
      rw [ha_eq]; ext k; fin_cases k <;> simp [padTailTwo_apply]
    have hp2 : padTailTwo h2 (![-2, -1] : Fin 2 → ℝ) = -leadingBorderVec A hn := by
      rw [show (![-2, -1] : Fin 2 → ℝ) = -![2, 1] by ext i; fin_cases i <;> simp,
        padTailTwo_neg, hp1]
    rw [← hp2, ← hp1, (padTailTwo_injective h2).eq_iff, (padTailTwo_injective h2).eq_iff]
  let F2 : Finset (Fin 2 → ℝ) := {![2, 1], ![-2, -1]}
  exact ⟨hreg, pentaComparisonFive_isBanded.1, pentaComparisonFive_isBanded.2, hdet4, hQ₁,
    hns_diag _ (by rw [hQ₁]; norm_num), hQ₂, hns_diag _ (by rw [hQ₂]; norm_num), hcomm_Q,
    (pentaCommutesCondition_iff_commute pentaComparisonFive_isHermitian hn h2).mpr hcomm_Q,
    hRsq, hρ₁, hρ₂, hS_eq, ⟨F4, by rw [hS_eq]; simp [F4], hF4_card⟩, hnot_α, hstep_set,
    hstep_card, hline_set, ⟨F2, by rw [hline_set]; simp [F2],
      Finset.card_pair (hne2 _ _ _ _ (Or.inl (by norm_num)))⟩⟩

end AlphaAndComparisonWitness

end Papers.arxiv_2106_01819
