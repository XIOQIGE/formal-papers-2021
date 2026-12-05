module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Silvia Noschese, Lothar Reichel,
   "Estimating and increasing the structural robustness of a network", arXiv:2103.00247,
   https://arxiv.org/abs/2103.00247. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.TridiagonalSpectrum
public import PaperLib.LinearAlgebra.Matrix.PerronSensitivity
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Symmetric and General Zero-Diagonal Tridiagonal Toeplitz Networks

This module formalizes zero-diagonal tridiagonal matrices (`zeroDiagTridiag`), general
zero-diagonal tridiagonal Toeplitz matrices (`tridiagToeplitz`), symmetric tridiagonal Toeplitz
matrices (`symmTridiagToeplitz`), irreducibility criteria, the closed-form Perron root, Perron
eigenvectors, middle-node and middle-edge centrality maximizers, and the full characteristic
polynomial under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2103.00247».zeroDiagTridiag`, `Papers.«arxiv-2103.00247».tridiagToeplitz`,
  `Papers.«arxiv-2103.00247».symmTridiagToeplitz`,
  `Papers.«arxiv-2103.00247».isIrreducible_zeroDiagTridiag_iff`,
  `Papers.«arxiv-2103.00247».not_isIrreducible_zeroDiagTridiag_of_zero_edge`,
  `Papers.«arxiv-2103.00247».isIrreducible_tridiagToeplitz`,
  `Papers.«arxiv-2103.00247».isIrreducible_symmTridiagToeplitz`
* `Papers.«arxiv-2103.00247».symmTridiagPerronVec`,
  `Papers.«arxiv-2103.00247».mulVec_symmTridiagMode`,
  `Papers.«arxiv-2103.00247».mulVec_symmTridiagPerronVec`,
  `Papers.«arxiv-2103.00247».dotProduct_symmTridiagPerronVec_self`,
  `Papers.«arxiv-2103.00247».perronRoot_symmTridiagToeplitz`,
  `Papers.«arxiv-2103.00247».perronVec_symmTridiagToeplitz`,
  `Papers.«arxiv-2103.00247».symmTridiagPerronVec_lt_mid_of_odd`,
  `Papers.«arxiv-2103.00247».symmTridiagPerronVec_lt_mid_of_even`,
  `Papers.«arxiv-2103.00247».symmTridiagEdgeProd_lt_mid_of_even`,
  `Papers.«arxiv-2103.00247».symmTridiagEdgeProd_lt_mid_of_odd`,
  `Papers.«arxiv-2103.00247».charpoly_symmTridiagToeplitz`

## Source correspondence

Corresponds to `paper.tex`, Section 2 (`\label{sec2}`),
lines 263–315:
* `\label{Tmat}` (lines 268–284, 312–315): `zeroDiagTridiag`, `tridiagToeplitz`,
  `symmTridiagToeplitz`, `isIrreducible_zeroDiagTridiag_iff`, `isIrreducible_tridiagToeplitz`,
  `isIrreducible_symmTridiagToeplitz`, `not_isIrreducible_zeroDiagTridiag_of_zero_edge`.
* `\label{peig}` (Proposition 2.1 and lines 285–311): `symmTridiagPerronVec`,
  `mulVec_symmTridiagMode`, `mulVec_symmTridiagPerronVec`, `dotProduct_symmTridiagPerronVec_self`,
  `perronRoot_symmTridiagToeplitz`, `perronVec_symmTridiagToeplitz`,
  `symmTridiagPerronVec_lt_mid_of_odd`, `symmTridiagPerronVec_mid_eq_of_even`,
  `symmTridiagPerronVec_lt_mid_of_even`, `symmTridiagEdgeProd_lt_mid_of_even`,
  `symmTridiagEdgeProd_mid_eq_of_odd`, `symmTridiagEdgeProd_lt_mid_of_odd`,
  `charpoly_symmTridiagToeplitz`.

## Formalization notes

None.
-/

@[expose] public section

open scoped BigOperators Matrix Matrix.Norms.Frobenius InnerProductSpace

namespace Papers.arxiv_2103_00247

/-! ### 1. Zero-diagonal tridiagonal and tridiagonal Toeplitz matrices and irreducibility -/

/-- Real `n × n` zero-diagonal tridiagonal matrix with subdiagonal entries `sub : Fin (n - 1) → ℝ`
at `(j + 1, j)` and superdiagonal entries `sup : Fin (n - 1) → ℝ` at `(i, i + 1)`. -/
def zeroDiagTridiag (n : ℕ) (sub sup : Fin (n - 1) → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    if h₁ : i.1 + 1 = j.1 then sup ⟨i.1, by omega⟩
    else if h₂ : j.1 + 1 = i.1 then sub ⟨j.1, by omega⟩
    else 0

theorem zeroDiagTridiag_def (n : ℕ) (sub sup : Fin (n - 1) → ℝ) :
    zeroDiagTridiag n sub sup = Matrix.of fun i j ↦
      if h₁ : i.1 + 1 = j.1 then sup ⟨i.1, by omega⟩
      else if h₂ : j.1 + 1 = i.1 then sub ⟨j.1, by omega⟩
      else 0 := rfl

@[simp, grind =]
theorem zeroDiagTridiag_apply (n : ℕ) (sub sup : Fin (n - 1) → ℝ) (i j : Fin n) :
    zeroDiagTridiag n sub sup i j =
      if h₁ : i.1 + 1 = j.1 then sup ⟨i.1, by omega⟩
      else if h₂ : j.1 + 1 = i.1 then sub ⟨j.1, by omega⟩
      else 0 := rfl

/-- Every diagonal entry of `zeroDiagTridiag n sub sup` vanishes. -/
@[grind =]
theorem zeroDiagTridiag_diag {n : ℕ} (sub sup : Fin (n - 1) → ℝ) (i : Fin n) :
    zeroDiagTridiag n sub sup i i = 0 := by
  rw [zeroDiagTridiag_apply]; simp

/-- Superdiagonal entry `(i, i + 1)` of `zeroDiagTridiag n sub sup` equals `sup i`. -/
@[grind =]
theorem zeroDiagTridiag_superdiag {n : ℕ} (sub sup : Fin (n - 1) → ℝ) (i : Fin (n - 1)) :
    zeroDiagTridiag n sub sup ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩ = sup i := by
  rw [zeroDiagTridiag_apply]
  split_ifs with h1
  · rfl
  · exact (h1 rfl).elim
  · exact (h1 rfl).elim

/-- Subdiagonal entry `(i + 1, i)` of `zeroDiagTridiag n sub sup` equals `sub i`. -/
@[grind =]
theorem zeroDiagTridiag_subdiag {n : ℕ} (sub sup : Fin (n - 1) → ℝ) (i : Fin (n - 1)) :
    zeroDiagTridiag n sub sup ⟨i.1 + 1, by omega⟩ ⟨i.1, by omega⟩ = sub i := by
  rw [zeroDiagTridiag_apply]
  split_ifs with h1 h2
  · dsimp at h1; omega
  · rfl
  · exact (h2 rfl).elim

/-- Entries of `zeroDiagTridiag` outside the first superdiagonal and first subdiagonal vanish. -/
theorem zeroDiagTridiag_eq_zero_of_ne {n : ℕ} (sub sup : Fin (n - 1) → ℝ) {i j : Fin n}
    (h1 : i.1 + 1 ≠ j.1) (h2 : j.1 + 1 ≠ i.1) :
    zeroDiagTridiag n sub sup i j = 0 := by
  rw [zeroDiagTridiag_apply]; simp [h1, h2]

@[simp, grind =]
theorem zeroDiagTridiag_transpose {n : ℕ} (sub sup : Fin (n - 1) → ℝ) :
    (zeroDiagTridiag n sub sup)ᵀ = zeroDiagTridiag n sup sub := by
  ext i j
  rw [Matrix.transpose_apply, zeroDiagTridiag_apply, zeroDiagTridiag_apply]
  by_cases h1 : j.1 + 1 = i.1
  · have h2 : i.1 + 1 ≠ j.1 := by omega
    rw [dite_eq_left h1, dite_eq_right h2, dite_eq_left h1]
  · by_cases h2 : i.1 + 1 = j.1 <;> simp [h1, h2]

@[simp]
theorem zeroDiagTridiag_zero (n : ℕ) :
    zeroDiagTridiag n (0 : Fin (n - 1) → ℝ) (0 : Fin (n - 1) → ℝ) = 0 := by
  ext i j; rw [Matrix.zero_apply, zeroDiagTridiag_apply]; split_ifs <;> rfl

/-- Additivity of `zeroDiagTridiag` in the subdiagonal and superdiagonal entry vectors. -/
theorem zeroDiagTridiag_add {n : ℕ} (sub₁ sub₂ sup₁ sup₂ : Fin (n - 1) → ℝ) :
    zeroDiagTridiag n sub₁ sup₁ + zeroDiagTridiag n sub₂ sup₂ =
      zeroDiagTridiag n (sub₁ + sub₂) (sup₁ + sup₂) := by
  ext i j
  rw [Matrix.add_apply, zeroDiagTridiag_apply, zeroDiagTridiag_apply, zeroDiagTridiag_apply]
  split_ifs <;> simp

/-- Scalar multiplication compatibility for `zeroDiagTridiag`. -/
theorem zeroDiagTridiag_smul {n : ℕ} (c : ℝ) (sub sup : Fin (n - 1) → ℝ) :
    c • zeroDiagTridiag n sub sup = zeroDiagTridiag n (c • sub) (c • sup) := by
  ext i j
  rw [Matrix.smul_apply, smul_eq_mul, zeroDiagTridiag_apply, zeroDiagTridiag_apply]
  split_ifs <;> simp

/-- Subtractivity of `zeroDiagTridiag` in the subdiagonal and superdiagonal entry vectors. -/
theorem zeroDiagTridiag_sub {n : ℕ} (sub₁ sub₂ sup₁ sup₂ : Fin (n - 1) → ℝ) :
    zeroDiagTridiag n sub₁ sup₁ - zeroDiagTridiag n sub₂ sup₂ =
      zeroDiagTridiag n (sub₁ - sub₂) (sup₁ - sup₂) := by
  ext i j
  rw [Matrix.sub_apply, zeroDiagTridiag_apply, zeroDiagTridiag_apply, zeroDiagTridiag_apply]
  split_ifs <;> simp

/-- Entrywise nonnegativity of `zeroDiagTridiag` when `sub` and `sup` are nonnegative. -/
theorem zeroDiagTridiag_nonneg {n : ℕ} {sub sup : Fin (n - 1) → ℝ}
    (hsub : ∀ i, 0 ≤ sub i) (hsup : ∀ i, 0 ≤ sup i) (i j : Fin n) :
    0 ≤ zeroDiagTridiag n sub sup i j := by
  rw [zeroDiagTridiag_apply]; split_ifs
  · exact hsup _
  · exact hsub _
  · exact le_rfl

private lemma sum_zeroDiagTridiag_row {n : ℕ} (sub sup : Fin (n - 1) → ℝ) (f : Fin n → ℝ)
    (i : Fin n) :
    ∑ j : Fin n, zeroDiagTridiag n sub sup i j * f j =
      (if h2 : 0 < i.1 then sub ⟨i.1 - 1, by omega⟩ * f ⟨i.1 - 1, by omega⟩ else 0) +
      (if h1 : i.1 + 1 < n then sup ⟨i.1, by omega⟩ * f ⟨i.1 + 1, by omega⟩ else 0) := by
  have hsplit (j : Fin n) :
      zeroDiagTridiag n sub sup i j * f j =
        (if h2 : j.1 + 1 = i.1 then sub ⟨j.1, by omega⟩ * f j else 0) +
        (if h1 : i.1 + 1 = j.1 then sup ⟨i.1, by omega⟩ * f j else 0) := by
    rw [zeroDiagTridiag_apply]
    by_cases h1 : i.1 + 1 = j.1
    · have h2 : j.1 + 1 ≠ i.1 := by omega
      rw [dite_eq_left h1, dite_eq_right h2, dite_eq_left h1, zero_add]
    · by_cases h2 : j.1 + 1 = i.1 <;> simp [h1, h2]
  simp_rw [hsplit, Finset.sum_add_distrib]
  congr 1
  · by_cases h2 : 0 < i.1
    · rw [dite_eq_left h2, Finset.sum_eq_single ⟨i.1 - 1, by omega⟩]
      · exact dite_eq_left (by dsimp; omega)
      · exact fun j _ hj ↦ dite_eq_right fun heq ↦ hj (Fin.ext (by dsimp; omega))
      · exact fun hmem ↦ (hmem (Finset.mem_univ _)).elim
    · rw [dite_eq_right h2]; exact Finset.sum_eq_zero fun j _ ↦ dite_eq_right (by omega)
  · by_cases h1 : i.1 + 1 < n
    · rw [dite_eq_left h1, Finset.sum_eq_single ⟨i.1 + 1, h1⟩]
      · exact dite_eq_left rfl
      · exact fun j _ hj ↦ dite_eq_right fun heq ↦ hj (Fin.ext (by dsimp; omega))
      · exact fun hmem ↦ (hmem (Finset.mem_univ _)).elim
    · rw [dite_eq_right h1]; exact Finset.sum_eq_zero fun j _ ↦ dite_eq_right (by omega)

/-- Matrix-vector product with `zeroDiagTridiag` evaluated at row `i`. -/
theorem zeroDiagTridiag_mulVec_apply {n : ℕ} (sub sup : Fin (n - 1) → ℝ) (v : Fin n → ℝ)
    (i : Fin n) :
    (zeroDiagTridiag n sub sup *ᵥ v) i =
      (if h2 : 0 < i.1 then sub ⟨i.1 - 1, by omega⟩ * v ⟨i.1 - 1, by omega⟩ else 0) +
      (if h1 : i.1 + 1 < n then sup ⟨i.1, by omega⟩ * v ⟨i.1 + 1, by omega⟩ else 0) :=
  sum_zeroDiagTridiag_row sub sup v i

/-- Frobenius inner product of an arbitrary `n × n` real matrix with `zeroDiagTridiag n sub sup`. -/
theorem frobenius_inner_zeroDiagTridiag {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (sub sup : Fin (n - 1) → ℝ) :
    ⟪M, zeroDiagTridiag n sub sup⟫_ℝ =
      (∑ k : Fin (n - 1), M ⟨k.1 + 1, by omega⟩ ⟨k.1, by omega⟩ * sub k) +
        (∑ k : Fin (n - 1), M ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩ * sup k) := by
  rw [Matrix.frobenius_real_inner_eq_sum_mul]
  have hrow (i : Fin n) :
      ∑ j : Fin n, M i j * zeroDiagTridiag n sub sup i j =
        (if h2 : 0 < i.1 then
          M ⟨(i.1 - 1) + 1, by omega⟩ ⟨i.1 - 1, by omega⟩ * sub ⟨i.1 - 1, by omega⟩ else 0) +
        (if h1 : i.1 + 1 < n then
          M ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩ * sup ⟨i.1, by omega⟩ else 0) := by
    rw [Finset.sum_congr rfl (fun j _ ↦ mul_comm (M i j) _), sum_zeroDiagTridiag_row]
    congr 1
    · by_cases h2 : 0 < i.1
      · rw [dite_eq_left h2, dite_eq_left h2, mul_comm,
          (Fin.ext (by dsimp; omega) : (⟨(i.1 - 1) + 1, by omega⟩ : Fin n) = i)]
      · simp [h2]
    · by_cases h1 : i.1 + 1 < n <;> simp [h1, mul_comm]
  simp_rw [hrow, Finset.sum_add_distrib]
  rcases n with _ | m
  · simp
  · congr 1
    · rw [Fin.sum_univ_succ]; simp
    · rw [Fin.sum_univ_castSucc, dite_eq_right (by simp : ¬ ((Fin.last m).1 + 1 < m + 1)),
        add_zero]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [dite_eq_left (by rw [Fin.val_castSucc]; exact Nat.add_lt_add_right k.isLt 1)]
      simp [Fin.val_castSucc]

/-- Squared Frobenius norm of `zeroDiagTridiag n sub sup`. -/
theorem frobenius_norm_sq_zeroDiagTridiag (n : ℕ) (sub sup : Fin (n - 1) → ℝ) :
    ‖zeroDiagTridiag n sub sup‖ ^ 2 = (∑ i, sub i ^ 2) + (∑ i, sup i ^ 2) := by
  rw [← real_inner_self_eq_norm_sq, frobenius_inner_zeroDiagTridiag]
  congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ ?_
  · rw [zeroDiagTridiag_subdiag, sq]
  · rw [zeroDiagTridiag_superdiag, sq]

/-- Real `n × n` zero-diagonal tridiagonal Toeplitz matrix with constant subdiagonal `tSub` and
constant superdiagonal `tSup`. -/
def tridiagToeplitz (n : ℕ) (tSub tSup : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  zeroDiagTridiag n (fun _ ↦ tSub) (fun _ ↦ tSup)

theorem tridiagToeplitz_def (n : ℕ) (tSub tSup : ℝ) :
    tridiagToeplitz n tSub tSup = zeroDiagTridiag n (fun _ ↦ tSub) (fun _ ↦ tSup) := rfl

@[simp, grind =]
theorem tridiagToeplitz_apply (n : ℕ) (tSub tSup : ℝ) (i j : Fin n) :
    tridiagToeplitz n tSub tSup i j =
      if i.1 + 1 = j.1 then tSup else if j.1 + 1 = i.1 then tSub else 0 := by
  rw [tridiagToeplitz_def, zeroDiagTridiag_apply]; split_ifs <;> rfl

/-- Every diagonal entry of `tridiagToeplitz n tSub tSup` vanishes. -/
@[grind =]
theorem tridiagToeplitz_diag (n : ℕ) (tSub tSup : ℝ) (i : Fin n) :
    tridiagToeplitz n tSub tSup i i = 0 := zeroDiagTridiag_diag _ _ i

/-- Superdiagonal entry `(i, i + 1)` of `tridiagToeplitz n tSub tSup` equals `tSup`. -/
@[grind =]
theorem tridiagToeplitz_superdiag (n : ℕ) (tSub tSup : ℝ) (i : Fin (n - 1)) :
    tridiagToeplitz n tSub tSup ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩ = tSup :=
  zeroDiagTridiag_superdiag _ _ i

/-- Subdiagonal entry `(i + 1, i)` of `tridiagToeplitz n tSub tSup` equals `tSub`. -/
@[grind =]
theorem tridiagToeplitz_subdiag (n : ℕ) (tSub tSup : ℝ) (i : Fin (n - 1)) :
    tridiagToeplitz n tSub tSup ⟨i.1 + 1, by omega⟩ ⟨i.1, by omega⟩ = tSub :=
  zeroDiagTridiag_subdiag _ _ i

/-- Entries of `tridiagToeplitz` outside the first superdiagonal and first subdiagonal vanish. -/
theorem tridiagToeplitz_eq_zero_of_ne {n : ℕ} (tSub tSup : ℝ) {i j : Fin n}
    (h1 : i.1 + 1 ≠ j.1) (h2 : j.1 + 1 ≠ i.1) :
    tridiagToeplitz n tSub tSup i j = 0 := zeroDiagTridiag_eq_zero_of_ne _ _ h1 h2

@[simp, grind =]
theorem tridiagToeplitz_transpose (n : ℕ) (tSub tSup : ℝ) :
    (tridiagToeplitz n tSub tSup)ᵀ = tridiagToeplitz n tSup tSub :=
  zeroDiagTridiag_transpose _ _

/-- Additivity of `tridiagToeplitz` in its off-diagonal scalars. -/
theorem tridiagToeplitz_add (n : ℕ) (a₁ a₂ b₁ b₂ : ℝ) :
    tridiagToeplitz n a₁ b₁ + tridiagToeplitz n a₂ b₂ =
      tridiagToeplitz n (a₁ + a₂) (b₁ + b₂) := zeroDiagTridiag_add _ _ _ _

/-- Scalar multiplication compatibility for `tridiagToeplitz`. -/
theorem tridiagToeplitz_smul (n : ℕ) (c a b : ℝ) :
    c • tridiagToeplitz n a b = tridiagToeplitz n (c * a) (c * b) := zeroDiagTridiag_smul _ _ _

/-- Subtractivity of `tridiagToeplitz` in its off-diagonal scalars. -/
theorem tridiagToeplitz_sub (n : ℕ) (a₁ a₂ b₁ b₂ : ℝ) :
    tridiagToeplitz n a₁ b₁ - tridiagToeplitz n a₂ b₂ =
      tridiagToeplitz n (a₁ - a₂) (b₁ - b₂) := zeroDiagTridiag_sub _ _ _ _

/-- Entrywise nonnegativity of `tridiagToeplitz n tSub tSup` for nonnegative off-diagonal
entries. -/
theorem tridiagToeplitz_nonneg {n : ℕ} {tSub tSup : ℝ} (hSub : 0 ≤ tSub) (hSup : 0 ≤ tSup)
    (i j : Fin n) : 0 ≤ tridiagToeplitz n tSub tSup i j :=
  zeroDiagTridiag_nonneg (fun _ ↦ hSub) (fun _ ↦ hSup) i j

/-- Squared Frobenius norm of `tridiagToeplitz n tSub tSup`. -/
theorem frobenius_norm_sq_tridiagToeplitz (n : ℕ) (tSub tSup : ℝ) :
    ‖tridiagToeplitz n tSub tSup‖ ^ 2 = ((n - 1 : ℕ) : ℝ) * (tSub ^ 2 + tSup ^ 2) := by
  rw [tridiagToeplitz_def, frobenius_norm_sq_zeroDiagTridiag]; simp [mul_add]

/-- Real `n × n` symmetric zero-diagonal tridiagonal Toeplitz matrix with off-diagonal weight `σ`.
-/
def symmTridiagToeplitz (n : ℕ) (σ : ℝ) : Matrix (Fin n) (Fin n) ℝ := tridiagToeplitz n σ σ

theorem symmTridiagToeplitz_def (n : ℕ) (σ : ℝ) :
    symmTridiagToeplitz n σ = tridiagToeplitz n σ σ := rfl

@[simp, grind =]
theorem symmTridiagToeplitz_apply (n : ℕ) (σ : ℝ) (i j : Fin n) :
    symmTridiagToeplitz n σ i j = if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then σ else 0 := by
  rw [symmTridiagToeplitz_def, tridiagToeplitz_apply]
  by_cases h1 : i.1 + 1 = j.1
  · simp [h1]
  · by_cases h2 : j.1 + 1 = i.1 <;> simp [h1, h2]

/-- Agreement of `symmTridiagToeplitz` with `Matrix.symTridiag` with zero diagonal. -/
theorem symmTridiagToeplitz_eq_symTridiag (n : ℕ) (σ : ℝ) :
    symmTridiagToeplitz n σ = Matrix.symTridiag n 0 (fun _ ↦ σ) := by
  ext i j
  by_cases hij : i = j
  · subst hij
    rw [symmTridiagToeplitz_def, tridiagToeplitz_diag, Matrix.symTridiag_apply_self, Pi.zero_apply]
  · rw [symmTridiagToeplitz_def, tridiagToeplitz_apply, Matrix.symTridiag_def, Matrix.of_apply]
    simp only [hij, ↓reduceIte]; split_ifs <;> rfl

@[simp, grind =]
theorem symmTridiagToeplitz_transpose (n : ℕ) (σ : ℝ) :
    (symmTridiagToeplitz n σ)ᵀ = symmTridiagToeplitz n σ := tridiagToeplitz_transpose n σ σ

/-- Symmetry of `symmTridiagToeplitz n σ`. -/
theorem isSymm_symmTridiagToeplitz (n : ℕ) (σ : ℝ) :
    (symmTridiagToeplitz n σ).IsSymm := symmTridiagToeplitz_transpose n σ

/-- Hermiticity of `symmTridiagToeplitz n σ` over `ℝ`. -/
theorem isHermitian_symmTridiagToeplitz (n : ℕ) (σ : ℝ) :
    (symmTridiagToeplitz n σ).IsHermitian := symmTridiagToeplitz_transpose n σ

/-- Entrywise nonnegativity of `symmTridiagToeplitz n σ` when `0 ≤ σ`. -/
theorem symmTridiagToeplitz_nonneg {n : ℕ} {σ : ℝ} (hσ : 0 ≤ σ) (i j : Fin n) :
    0 ≤ symmTridiagToeplitz n σ i j := tridiagToeplitz_nonneg hσ hσ i j

private lemma exists_forward_path {n : ℕ} (sub : Fin (n - 1) → ℝ) {sup : Fin (n - 1) → ℝ}
    (hsup : ∀ i, 0 < sup i) :
    ∀ k : ℕ, ∀ i j : Fin n, i.1 + k = j.1 →
      ∃ p : @Quiver.Path (Fin n) (zeroDiagTridiag n sub sup).toQuiver i j,
        @Quiver.Path.length (Fin n) (zeroDiagTridiag n sub sup).toQuiver i j p = k
  | 0, i, j, hij => by
    obtain rfl : i = j := Fin.ext (by omega)
    exact ⟨@Quiver.Path.nil (Fin n) (zeroDiagTridiag n sub sup).toQuiver i, rfl⟩
  | k + 1, i, j, hij => by
    let : Quiver (Fin n) := (zeroDiagTridiag n sub sup).toQuiver
    let b : Fin n := ⟨i.1 + k, by omega⟩
    obtain ⟨p, hp⟩ := exists_forward_path sub hsup k i b rfl
    have hedge : 0 < zeroDiagTridiag n sub sup b j := by
      rw [(Fin.ext (by dsimp [b]; omega) : j = ⟨b.1 + 1, by dsimp [b]; omega⟩),
        zeroDiagTridiag_superdiag sub sup ⟨b.1, by dsimp [b]; omega⟩]
      exact hsup _
    exact ⟨p.cons (PLift.up hedge), by rw [Quiver.Path.length_cons, hp]⟩

private lemma exists_backward_path {n : ℕ} {sub : Fin (n - 1) → ℝ} (sup : Fin (n - 1) → ℝ)
    (hsub : ∀ i, 0 < sub i) :
    ∀ k : ℕ, ∀ i j : Fin n, j.1 + k = i.1 →
      ∃ p : @Quiver.Path (Fin n) (zeroDiagTridiag n sub sup).toQuiver i j,
        @Quiver.Path.length (Fin n) (zeroDiagTridiag n sub sup).toQuiver i j p = k
  | 0, i, j, hij => by
    obtain rfl : i = j := Fin.ext (by omega)
    exact ⟨@Quiver.Path.nil (Fin n) (zeroDiagTridiag n sub sup).toQuiver i, rfl⟩
  | k + 1, i, j, hij => by
    let : Quiver (Fin n) := (zeroDiagTridiag n sub sup).toQuiver
    let b : Fin n := ⟨j.1 + 1, by omega⟩
    obtain ⟨p, hp⟩ := exists_backward_path sup hsub k i b (by dsimp [b]; omega)
    have hedge : 0 < zeroDiagTridiag n sub sup b j := by
      change 0 < zeroDiagTridiag n sub sup ⟨j.1 + 1, by omega⟩ ⟨j.1, j.isLt⟩
      rw [zeroDiagTridiag_subdiag sub sup ⟨j.1, by omega⟩]; exact hsub _
    exact ⟨p.cons (PLift.up hedge), by rw [Quiver.Path.length_cons, hp]⟩

private lemma path_le_of_sup_nonpos {n : ℕ} {sub sup : Fin (n - 1) → ℝ} {m : Fin (n - 1)}
    (hm : sup m ≤ 0) {u v : Fin n}
    (p : @Quiver.Path (Fin n) (zeroDiagTridiag n sub sup).toQuiver u v) (hu : u.1 ≤ m.1) :
    v.1 ≤ m.1 := by
  let : Quiver (Fin n) := (zeroDiagTridiag n sub sup).toQuiver
  induction p with
  | nil => exact hu
  | @cons b c _ e ih =>
    have hpos : 0 < zeroDiagTridiag n sub sup b c := e.down
    rw [zeroDiagTridiag_apply] at hpos
    by_cases h1 : b.1 + 1 = c.1
    · rw [dite_eq_left h1] at hpos
      by_cases hbm : b.1 = m.1
      · rw [(Fin.ext hbm : (⟨b.1, by omega⟩ : Fin (n - 1)) = m)] at hpos; linarith
      · omega
    · rw [dite_eq_right h1] at hpos
      by_cases h2 : c.1 + 1 = b.1
      · omega
      · rw [dite_eq_right h2] at hpos; exact absurd hpos (lt_irrefl 0)

/-- For `2 ≤ n` and nonnegative subdiagonal and superdiagonal weights, `zeroDiagTridiag n sub sup`
is irreducible if and only if every subdiagonal weight and every superdiagonal weight is strictly
positive. -/
theorem isIrreducible_zeroDiagTridiag_iff {n : ℕ} (hn : 2 ≤ n)
    {sub sup : Fin (n - 1) → ℝ} (hsub : ∀ i, 0 ≤ sub i) (hsup : ∀ i, 0 ≤ sup i) :
    (zeroDiagTridiag n sub sup).IsIrreducible ↔ (∀ i, 0 < sub i) ∧ (∀ i, 0 < sup i) := by
  let : Quiver (Fin n) := (zeroDiagTridiag n sub sup).toQuiver
  have hsup_of_irr {a b : Fin (n - 1) → ℝ} (hirr : (zeroDiagTridiag n a b).IsIrreducible)
      (m : Fin (n - 1)) : 0 < b m := by
    by_contra hm; push Not at hm
    obtain ⟨p, _⟩ := hirr.connected ⟨m.1, by omega⟩ ⟨m.1 + 1, by omega⟩
    have hle := path_le_of_sup_nonpos (sub := a) hm p le_rfl
    dsimp at hle; omega
  constructor
  · intro hirr
    refine ⟨fun m ↦ ?_, hsup_of_irr hirr⟩
    have hirrT := hirr.transpose
    rw [zeroDiagTridiag_transpose] at hirrT
    exact hsup_of_irr hirrT m
  · rintro ⟨hsub_pos, hsup_pos⟩
    refine ⟨zeroDiagTridiag_nonneg hsub hsup, fun i j ↦ ?_⟩
    rcases lt_trichotomy i.1 j.1 with hij | hij | hij
    · obtain ⟨p, hp⟩ := exists_forward_path sub hsup_pos (j.1 - i.1) i j (by omega)
      exact ⟨p, by omega⟩
    · obtain rfl : i = j := Fin.ext hij
      by_cases hi1 : i.1 + 1 < n
      · let b : Fin n := ⟨i.1 + 1, hi1⟩
        obtain ⟨p1, hp1⟩ := exists_forward_path sub hsup_pos 1 i b rfl
        obtain ⟨p2, hp2⟩ := exists_backward_path sup hsub_pos 1 b i rfl
        exact ⟨p1.comp p2, by rw [Quiver.Path.length_comp, hp1, hp2]; omega⟩
      · let b : Fin n := ⟨i.1 - 1, by omega⟩
        obtain ⟨p1, hp1⟩ := exists_backward_path sup hsub_pos 1 i b (by dsimp [b]; omega)
        obtain ⟨p2, hp2⟩ := exists_forward_path sub hsup_pos 1 b i (by dsimp [b]; omega)
        exact ⟨p1.comp p2, by rw [Quiver.Path.length_comp, hp1, hp2]; omega⟩
    · obtain ⟨p, hp⟩ := exists_backward_path sup hsub_pos (i.1 - j.1) i j (by omega)
      exact ⟨p, by omega⟩

/-- Setting any subdiagonal or superdiagonal weight to zero in `zeroDiagTridiag` for `2 ≤ n`
breaks irreducibility. -/
theorem not_isIrreducible_zeroDiagTridiag_of_zero_edge {n : ℕ} (hn : 2 ≤ n)
    {sub sup : Fin (n - 1) → ℝ} (m : Fin (n - 1)) (hzero : sub m = 0 ∨ sup m = 0) :
    ¬ (zeroDiagTridiag n sub sup).IsIrreducible := by
  intro hirr
  have hsub (i : Fin (n - 1)) : 0 ≤ sub i := by
    have h := hirr.nonneg ⟨i.1 + 1, by omega⟩ ⟨i.1, by omega⟩
    rwa [zeroDiagTridiag_subdiag] at h
  have hsup (i : Fin (n - 1)) : 0 ≤ sup i := by
    have h := hirr.nonneg ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩
    rwa [zeroDiagTridiag_superdiag] at h
  obtain ⟨hsub_pos, hsup_pos⟩ := (isIrreducible_zeroDiagTridiag_iff hn hsub hsup).mp hirr
  exact hzero.elim (hsub_pos m).ne' (hsup_pos m).ne'

/-- `tridiagToeplitz n tSub tSup` is irreducible when `2 ≤ n`, `0 < tSub`, and `0 < tSup`. -/
theorem isIrreducible_tridiagToeplitz {n : ℕ} (hn : 2 ≤ n) {tSub tSup : ℝ}
    (hSub : 0 < tSub) (hSup : 0 < tSup) :
    (tridiagToeplitz n tSub tSup).IsIrreducible := by
  rw [tridiagToeplitz_def,
    isIrreducible_zeroDiagTridiag_iff hn (fun _ ↦ hSub.le) (fun _ ↦ hSup.le)]
  exact ⟨fun _ ↦ hSub, fun _ ↦ hSup⟩

/-- `symmTridiagToeplitz n σ` is irreducible when `2 ≤ n` and `0 < σ`. -/
theorem isIrreducible_symmTridiagToeplitz {n : ℕ} (hn : 2 ≤ n) {σ : ℝ} (hσ : 0 < σ) :
    (symmTridiagToeplitz n σ).IsIrreducible := isIrreducible_tridiagToeplitz hn hσ hσ

/-! ### 2. Perron eigenpair, centrality maximizers, and spectrum of symmetric Toeplitz -/

/-- Unnormalized positive Perron eigenvector of `symmTridiagToeplitz n σ` with entries
`sin ((k + 1) π / (n + 1))`. -/
noncomputable def symmTridiagPerronVec (n : ℕ) : Fin n → ℝ :=
  fun k ↦ Real.sin (((k.1 : ℝ) + 1) * Real.pi / ((n : ℝ) + 1))

theorem symmTridiagPerronVec_def (n : ℕ) :
    symmTridiagPerronVec n =
      fun k ↦ Real.sin (((k.1 : ℝ) + 1) * Real.pi / ((n : ℝ) + 1)) := rfl

@[simp, grind =]
theorem symmTridiagPerronVec_apply (n : ℕ) (k : Fin n) :
    symmTridiagPerronVec n k = Real.sin (((k.1 : ℝ) + 1) * Real.pi / ((n : ℝ) + 1)) := rfl

/-- Strict positivity of every coordinate of `symmTridiagPerronVec n`. -/
theorem symmTridiagPerronVec_pos {n : ℕ} (k : Fin n) : 0 < symmTridiagPerronVec n k := by
  rw [symmTridiagPerronVec_apply]
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  refine Real.sin_pos_of_pos_of_lt_pi (div_pos (mul_pos (by positivity) Real.pi_pos) hn1) ?_
  rw [div_lt_iff₀ hn1, mul_comm Real.pi]
  exact mul_lt_mul_of_pos_right (by exact_mod_cast Nat.add_lt_add_right k.isLt 1) Real.pi_pos

/-- Reversal (palindrome) symmetry of `symmTridiagPerronVec n`. -/
theorem symmTridiagPerronVec_rev {n : ℕ} (k : Fin n) :
    symmTridiagPerronVec n ⟨n - 1 - k.1, by omega⟩ = symmTridiagPerronVec n k := by
  rw [symmTridiagPerronVec_apply, symmTridiagPerronVec_apply]
  have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
  have hcast : ((n - 1 - k.1 : ℕ) : ℝ) + 1 = (n : ℝ) - (k.1 : ℝ) := by
    have hreal : ((n - 1 - k.1 : ℕ) : ℝ) + ((k.1 : ℝ) + 1) = (n : ℝ) := by
      exact_mod_cast (by omega : (n - 1 - k.1) + (k.1 + 1) = n)
    linarith
  rw [show (((n - 1 - k.1 : ℕ) : ℝ) + 1) * Real.pi / ((n : ℝ) + 1) =
    Real.pi - ((k.1 : ℝ) + 1) * Real.pi / ((n : ℝ) + 1) by rw [hcast]; field_simp; ring,
    Real.sin_pi_sub]

/-- General Chebyshev sine mode `sin ((k + 1) (j + 1) π / (n + 1))` is an exact eigenvector of
`symmTridiagToeplitz n σ` with eigenvalue `2 * σ * cos ((j + 1) π / (n + 1))`. -/
theorem mulVec_symmTridiagMode (n : ℕ) (σ : ℝ) (j : ℕ) :
    (symmTridiagToeplitz n σ) *ᵥ
        (fun k : Fin n ↦ Real.sin (((k.1 : ℝ) + 1) * ((j : ℝ) + 1) * Real.pi / ((n : ℝ) + 1))) =
      (2 * σ * Real.cos (((j : ℝ) + 1) * Real.pi / ((n : ℝ) + 1))) •
        (fun k : Fin n ↦ Real.sin (((k.1 : ℝ) + 1) * ((j : ℝ) + 1) * Real.pi / ((n : ℝ) + 1))) := by
  ext i
  rw [symmTridiagToeplitz_def, tridiagToeplitz_def, zeroDiagTridiag_mulVec_apply, Pi.smul_apply,
    smul_eq_mul]
  set θ : ℝ := ((j : ℝ) + 1) * Real.pi / ((n : ℝ) + 1)
  have harg (m : ℕ) : ((m : ℝ) + 1) * ((j : ℝ) + 1) * Real.pi / ((n : ℝ) + 1) =
      ((m : ℝ) + 1) * θ := by simp only [θ]; ring
  have htrig : Real.sin ((i.1 : ℝ) * θ) + Real.sin (((i.1 : ℝ) + 2) * θ) =
      2 * Real.cos θ * Real.sin (((i.1 : ℝ) + 1) * θ) := by
    rw [show (i.1 : ℝ) * θ = ((i.1 : ℝ) + 1) * θ - θ by ring,
      show ((i.1 : ℝ) + 2) * θ = ((i.1 : ℝ) + 1) * θ + θ by ring, Real.sin_sub, Real.sin_add]
    ring
  have hleft :
      (if h2 : 0 < i.1 then
        σ * Real.sin ((((i.1 - 1 : ℕ) : ℝ) + 1) * ((j : ℝ) + 1) * Real.pi / ((n : ℝ) + 1))
      else 0) = σ * Real.sin ((i.1 : ℝ) * θ) := by
    by_cases h2 : 0 < i.1
    · rw [dite_eq_left h2, harg, show ((i.1 - 1 : ℕ) : ℝ) + 1 = (i.1 : ℝ) by
        exact_mod_cast Nat.sub_add_cancel h2]
    · rw [dite_eq_right h2, show i.1 = 0 by omega]; simp
  have hright :
      (if h1 : i.1 + 1 < n then
        σ * Real.sin ((((i.1 + 1 : ℕ) : ℝ) + 1) * ((j : ℝ) + 1) * Real.pi / ((n : ℝ) + 1))
      else 0) = σ * Real.sin (((i.1 : ℝ) + 2) * θ) := by
    by_cases h1 : i.1 + 1 < n
    · rw [dite_eq_left h1, harg]; push_cast; ring_nf
    · rw [dite_eq_right h1]
      have hmul : ((i.1 : ℝ) + 2) * θ = 0 + ((j + 1 : ℕ) : ℝ) * Real.pi := by
        have hinR : (i.1 : ℝ) + 2 = (n : ℝ) + 1 := by exact_mod_cast (by omega : i.1 + 2 = n + 1)
        have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
        rw [hinR]; dsimp [θ]; push_cast; field_simp; ring
      rw [hmul, Real.sin_add_nat_mul_pi, Real.sin_zero, mul_zero, mul_zero]
  rw [hleft, hright, harg i.1]
  linear_combination σ * htrig

/-- Exact trigonometric eigenvector equation for `symmTridiagPerronVec n` and
`symmTridiagToeplitz n σ`. -/
theorem mulVec_symmTridiagPerronVec (n : ℕ) (σ : ℝ) :
    (symmTridiagToeplitz n σ) *ᵥ symmTridiagPerronVec n =
      (2 * σ * Real.cos (Real.pi / ((n : ℝ) + 1))) • symmTridiagPerronVec n := by
  simpa [symmTridiagPerronVec_def] using mulVec_symmTridiagMode n σ 0

private lemma sum_cos_two_mul_mul_sin (θ : ℝ) :
    ∀ m : ℕ,
      ∑ k ∈ Finset.range m, 2 * Real.cos (2 * ((k : ℝ) + 1) * θ) * Real.sin θ =
        Real.sin ((2 * (m : ℝ) + 1) * θ) - Real.sin θ
  | 0 => by simp
  | m + 1 => by
    rw [Finset.sum_range_succ, sum_cos_two_mul_mul_sin θ m]
    have hstep :
        2 * Real.cos (2 * ((m : ℝ) + 1) * θ) * Real.sin θ =
          Real.sin ((2 * (m : ℝ) + 3) * θ) - Real.sin ((2 * (m : ℝ) + 1) * θ) := by
      rw [show (2 * (m : ℝ) + 3) * θ = 2 * ((m : ℝ) + 1) * θ + θ by ring,
        show (2 * (m : ℝ) + 1) * θ = 2 * ((m : ℝ) + 1) * θ - θ by ring, Real.sin_add, Real.sin_sub]
      ring
    rw [show (2 * ((m + 1 : ℕ) : ℝ) + 1) * θ = (2 * (m : ℝ) + 3) * θ by push_cast; ring]
    linarith [hstep]

private lemma sum_sq_symmTridiagMode {n : ℕ} (j : Fin n) :
    (∑ k : Fin n,
        Real.sin (((k.1 : ℝ) + 1) * ((j.1 : ℝ) + 1) * Real.pi / ((n : ℝ) + 1)) ^ 2) =
      ((n : ℝ) + 1) / 2 := by
  set θ : ℝ := ((j.1 : ℝ) + 1) * Real.pi / ((n : ℝ) + 1)
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hθ_lt : θ < Real.pi := by
    rw [div_lt_iff₀ hn1, mul_comm Real.pi]
    exact mul_lt_mul_of_pos_right (by exact_mod_cast Nat.add_lt_add_right j.isLt 1) Real.pi_pos
  have hsin_pos : 0 < Real.sin θ :=
    Real.sin_pos_of_pos_of_lt_pi (div_pos (mul_pos (by positivity) Real.pi_pos) hn1) hθ_lt
  have hsum :
      (∑ k : Fin n, Real.sin (((k.1 : ℝ) + 1) * ((j.1 : ℝ) + 1) * Real.pi / ((n : ℝ) + 1)) ^ 2) =
        ∑ k ∈ Finset.range n, Real.sin (((k : ℝ) + 1) * θ) ^ 2 := by
    rw [← Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ Real.sin (((k : ℝ) + 1) * θ) ^ 2)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [θ]
    rw [mul_div_assoc, mul_div_assoc, ← mul_assoc]
  have hdouble (x : ℝ) : 2 * Real.sin x ^ 2 = 1 - Real.cos (2 * x) := by
    have hcos2 : Real.cos (2 * x) = Real.cos x * Real.cos x - Real.sin x * Real.sin x := by
      rw [two_mul, Real.cos_add]
    nlinarith [Real.sin_sq_add_cos_sq x]
  have hcos_sum : ∑ k ∈ Finset.range n, Real.cos (2 * ((k : ℝ) + 1) * θ) = -1 := by
    have htel := sum_cos_two_mul_mul_sin θ n
    have hmul_sum :
        (∑ k ∈ Finset.range n, Real.cos (2 * ((k : ℝ) + 1) * θ)) * (2 * Real.sin θ) =
          ∑ k ∈ Finset.range n, 2 * Real.cos (2 * ((k : ℝ) + 1) * θ) * Real.sin θ := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have h2n1 : (2 * (n : ℝ) + 1) * θ = -θ + ((j.1 + 1 : ℕ) : ℝ) * (2 * Real.pi) := by
      dsimp [θ]; push_cast; field_simp; ring
    rw [h2n1, Real.sin_add_nat_mul_two_pi, Real.sin_neg] at htel
    exact mul_right_cancel₀ (by positivity : 2 * Real.sin θ ≠ 0) (by linarith)
  rw [hsum]
  have hsum2 :
      2 * ∑ k ∈ Finset.range n, Real.sin (((k : ℝ) + 1) * θ) ^ 2 = (n : ℝ) + 1 := by
    rw [Finset.mul_sum]
    simp_rw [hdouble, ← mul_assoc]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
      hcos_sum]
    ring
  linarith

/-- Squared Euclidean norm `symmTridiagPerronVec n ⬝ᵥ symmTridiagPerronVec n` equals `(n + 1) / 2`
for `1 ≤ n` (and `0` for `n = 0`). -/
theorem dotProduct_symmTridiagPerronVec_self (n : ℕ) :
    symmTridiagPerronVec n ⬝ᵥ symmTridiagPerronVec n =
      if n = 0 then 0 else ((n : ℝ) + 1) / 2 := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp [dotProduct]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hn0, dotProduct,
      ← sum_sq_symmTridiagMode ⟨0, Nat.pos_of_ne_zero hn0⟩]
    exact Finset.sum_congr rfl fun k _ ↦ by simp [symmTridiagPerronVec_apply, sq]

private lemma perronRoot_eq_zero_of_isLowerTriangular_diag_zero {n : ℕ} (hn : 1 ≤ n)
    {L : Matrix (Fin n) (Fin n) ℝ} (hL : L.IsEntrywiseNonneg) (htri : L.IsLowerTriangular)
    (hdiag : ∀ i, L i i = 0) : Matrix.perronRoot L = 0 := by
  have _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [Matrix.perronRoot_of_isLowerTriangular hL htri]
  refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ (hdiag i).le) ?_
  have hmem := Finset.le_sup' (fun i : Fin n ↦ L i i) (Finset.mem_univ ⟨0, hn⟩)
  rwa [hdiag] at hmem

private lemma cos_pi_div_add_one_nonneg {n : ℕ} (hn : 1 ≤ n) :
    0 ≤ Real.cos (Real.pi / ((n : ℝ) + 1)) := by
  have hpos_arg : 0 ≤ Real.pi / ((n : ℝ) + 1) := by positivity
  refine Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], ?_⟩
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  have hn2 : (2 : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast (by omega : 2 ≤ n + 1)
  nlinarith [Real.pi_pos]

/-- Perron root of the nonnegative symmetric tridiagonal Toeplitz matrix
`symmTridiagToeplitz n σ`: for `1 ≤ n` and `0 ≤ σ`,
`perronRoot (symmTridiagToeplitz n σ) = 2 * σ * cos (π / (n + 1))`. -/
theorem perronRoot_symmTridiagToeplitz {n : ℕ} (hn : 1 ≤ n) {σ : ℝ} (hσ : 0 ≤ σ) :
    Matrix.perronRoot (symmTridiagToeplitz n σ) =
      2 * σ * Real.cos (Real.pi / ((n : ℝ) + 1)) := by
  have _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rcases eq_or_lt_of_le hn with rfl | hn2
  · have htri : (symmTridiagToeplitz 1 σ).IsLowerTriangular := fun i j _ ↦ by
      rw [Subsingleton.elim i j]; simp
    rw [perronRoot_eq_zero_of_isLowerTriangular_diag_zero le_rfl (symmTridiagToeplitz_nonneg hσ)
        htri (tridiagToeplitz_diag 1 σ σ),
      show ((1 : ℕ) : ℝ) + 1 = 2 by norm_num, Real.cos_pi_div_two, mul_zero]
  · rcases eq_or_lt_of_le hσ with rfl | hσ_pos
    · have htri : (symmTridiagToeplitz n 0).IsLowerTriangular := fun _ _ _ ↦ by
        simp [symmTridiagToeplitz_apply]
      rw [perronRoot_eq_zero_of_isLowerTriangular_diag_zero hn (symmTridiagToeplitz_nonneg le_rfl)
        htri (tridiagToeplitz_diag n 0 0)]; ring
    · have hcos_nn := cos_pi_div_add_one_nonneg hn
      exact Matrix.perronRoot_eq_of_isIrreducible_mulVec
        (isIrreducible_symmTridiagToeplitz hn2 hσ_pos) (by positivity)
        symmTridiagPerronVec_pos (mulVec_symmTridiagPerronVec n σ)

/-- Canonical L2-unit Perron eigenvector of `symmTridiagToeplitz n σ` for `2 ≤ n` and `0 < σ`. -/
theorem perronVec_symmTridiagToeplitz {n : ℕ} (hn : 2 ≤ n) {σ : ℝ} (hσ : 0 < σ) :
    Matrix.perronVec (symmTridiagToeplitz n σ) =
      Real.sqrt (2 / ((n : ℝ) + 1)) • symmTridiagPerronVec n := by
  have hirr := isIrreducible_symmTridiagToeplitz hn hσ
  set c : ℝ := Real.sqrt (2 / ((n : ℝ) + 1))
  have hnn : 0 ≤ c • symmTridiagPerronVec n := fun i ↦
    mul_nonneg (Real.sqrt_nonneg _) (symmTridiagPerronVec_pos i).le
  have hnorm : (c • symmTridiagPerronVec n) ⬝ᵥ (c • symmTridiagPerronVec n) = 1 := by
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      dotProduct_symmTridiagPerronVec_self, ite_eq_right_iff.mpr (by omega),
      ← mul_assoc, Real.mul_self_sqrt (by positivity)]
    have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
    field_simp
  have heig :
      symmTridiagToeplitz n σ *ᵥ (c • symmTridiagPerronVec n) =
        (2 * σ * Real.cos (Real.pi / ((n : ℝ) + 1))) • (c • symmTridiagPerronVec n) := by
    rw [Matrix.mulVec_smul, mulVec_symmTridiagPerronVec, smul_comm]
  exact (Matrix.eq_perronVec_of_mulVec_eq_of_nonneg_norm hirr hnn hnorm heig).symm

private lemma symmTridiagPerronVec_strictMono_left {n : ℕ} {a b : Fin n} (hab : a.1 < b.1)
    (hb : 2 * (b.1 + 1) ≤ n + 1) : symmTridiagPerronVec n a < symmTridiagPerronVec n b := by
  rw [symmTridiagPerronVec_apply, symmTridiagPerronVec_apply]
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  set x : ℝ := ((a.1 : ℝ) + 1) * Real.pi / ((n : ℝ) + 1)
  set y : ℝ := ((b.1 : ℝ) + 1) * Real.pi / ((n : ℝ) + 1)
  have hx_nn : 0 ≤ x := by positivity
  have hy_nn : 0 ≤ y := by positivity
  have hy_le : y ≤ Real.pi / 2 := by
    dsimp [y]; rw [div_le_div_iff₀ hn1 (by norm_num)]
    have hbR : (2 : ℝ) * ((b.1 : ℝ) + 1) ≤ (n : ℝ) + 1 := by exact_mod_cast hb
    nlinarith [Real.pi_pos]
  have hxy : x < y := div_lt_div_of_pos_right
    (mul_lt_mul_of_pos_right (by exact_mod_cast Nat.add_lt_add_right hab 1) Real.pi_pos) hn1
  exact Real.strictMonoOn_sin ⟨by linarith [Real.pi_pos], hxy.le.trans hy_le⟩
    ⟨by linarith [Real.pi_pos], hy_le⟩ hxy

/-- When `n` is odd, the middle coordinate `⟨n / 2, _⟩` of `symmTridiagPerronVec n` equals `1`. -/
theorem symmTridiagPerronVec_mid_of_odd {n : ℕ} (hodd : Odd n) :
    symmTridiagPerronVec n ⟨n / 2, by obtain ⟨m, rfl⟩ := hodd; omega⟩ = 1 := by
  obtain ⟨m, rfl⟩ := hodd
  rw [symmTridiagPerronVec_apply]
  have hm : (2 * m + 1) / 2 = m := by omega
  have harg : (((⟨(2 * m + 1) / 2, by omega⟩ : Fin (2 * m + 1)).1 : ℝ) + 1) * Real.pi /
      (((2 * m + 1 : ℕ) : ℝ) + 1) = Real.pi / 2 := by
    dsimp; rw [hm, show ((2 * m + 1 : ℕ) : ℝ) + 1 = 2 * ((m : ℝ) + 1) by push_cast; ring]
    have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
    field_simp
  rw [harg, Real.sin_pi_div_two]

/-- When `n` is odd, `symmTridiagPerronVec n` is strictly maximized at the unique middle vertex
`⟨n / 2, _⟩` (corresponding to 1-indexed `(n + 1) / 2`). -/
theorem symmTridiagPerronVec_lt_mid_of_odd {n : ℕ} (hodd : Odd n) (k : Fin n)
    (hk : k ≠ ⟨n / 2, by obtain ⟨m, rfl⟩ := hodd; omega⟩) :
    symmTridiagPerronVec n k <
      symmTridiagPerronVec n ⟨n / 2, by obtain ⟨m, rfl⟩ := hodd; omega⟩ := by
  obtain ⟨m, rfl⟩ := hodd
  have hkm : k.1 ≠ m := fun h ↦ hk (Fin.ext (by dsimp; omega))
  rcases lt_or_gt_of_ne hkm with hlt | hgt
  · exact symmTridiagPerronVec_strictMono_left (by dsimp; omega) (by dsimp; omega)
  · rw [← symmTridiagPerronVec_rev k]
    exact symmTridiagPerronVec_strictMono_left (by dsimp; omega) (by dsimp; omega)

/-- When `n` is even and `2 ≤ n`, the two middle entries `⟨n / 2 - 1, _⟩` and `⟨n / 2, _⟩`
(1-indexed `n / 2` and `n / 2 + 1`) of `symmTridiagPerronVec n` are equal. -/
theorem symmTridiagPerronVec_mid_eq_of_even {n : ℕ} (heven : Even n) (hn : 2 ≤ n) :
    symmTridiagPerronVec n ⟨n / 2 - 1, by obtain ⟨m, rfl⟩ := heven; omega⟩ =
      symmTridiagPerronVec n ⟨n / 2, by obtain ⟨m, rfl⟩ := heven; omega⟩ := by
  obtain ⟨m, _⟩ := heven
  have hrev := symmTridiagPerronVec_rev (n := n) ⟨n / 2, by omega⟩
  rwa [(Fin.ext (by dsimp; omega) : (⟨n - 1 - n / 2, by omega⟩ : Fin n) = ⟨n / 2 - 1, by omega⟩)]
    at hrev

/-- When `n` is even and `2 ≤ n`, every coordinate outside the two middle vertices
`⟨n / 2 - 1, _⟩` and `⟨n / 2, _⟩` is strictly smaller than `symmTridiagPerronVec n ⟨n / 2 - 1, _⟩`.
-/
theorem symmTridiagPerronVec_lt_mid_of_even {n : ℕ} (heven : Even n) (hn : 2 ≤ n) (k : Fin n)
    (hk : k ∉ ({⟨n / 2 - 1, by obtain ⟨m, rfl⟩ := heven; omega⟩,
      ⟨n / 2, by obtain ⟨m, rfl⟩ := heven; omega⟩} : Set (Fin n))) :
    symmTridiagPerronVec n k <
      symmTridiagPerronVec n ⟨n / 2 - 1, by obtain ⟨m, rfl⟩ := heven; omega⟩ := by
  rw [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hk
  obtain ⟨m, rfl⟩ := heven
  have hk_ne1 : k.1 ≠ m - 1 := fun h ↦ hk.1 (Fin.ext (by dsimp; omega))
  have hk_ne2 : k.1 ≠ m := fun h ↦ hk.2 (Fin.ext (by dsimp; omega))
  by_cases hlt : k.1 < m - 1
  · exact symmTridiagPerronVec_strictMono_left (by dsimp; omega) (by dsimp; omega)
  · rw [← symmTridiagPerronVec_rev k]
    exact symmTridiagPerronVec_strictMono_left (by dsimp; omega) (by dsimp; omega)

/-- Product of adjacent Perron vector entries `u_i u_{i+1}` along edge `(i, i + 1)`. -/
noncomputable def symmTridiagEdgeProd (n : ℕ) (i : Fin (n - 1)) : ℝ :=
  symmTridiagPerronVec n ⟨i.1, by omega⟩ * symmTridiagPerronVec n ⟨i.1 + 1, by omega⟩

theorem symmTridiagEdgeProd_def (n : ℕ) (i : Fin (n - 1)) :
    symmTridiagEdgeProd n i =
      symmTridiagPerronVec n ⟨i.1, by omega⟩ * symmTridiagPerronVec n ⟨i.1 + 1, by omega⟩ := rfl

@[simp, grind =]
theorem symmTridiagEdgeProd_apply (n : ℕ) (i : Fin (n - 1)) :
    symmTridiagEdgeProd n i =
      symmTridiagPerronVec n ⟨i.1, by omega⟩ * symmTridiagPerronVec n ⟨i.1 + 1, by omega⟩ := rfl

/-- Product-to-sum formula for adjacent Perron vector entries:
`2 * u_i * u_{i+1} = cos (π / (n + 1)) - cos ((2 i + 3) π / (n + 1))`. -/
theorem two_mul_symmTridiagEdgeProd (n : ℕ) (i : Fin (n - 1)) :
    2 * symmTridiagEdgeProd n i =
      Real.cos (Real.pi / ((n : ℝ) + 1)) -
        Real.cos ((2 * (i.1 : ℝ) + 3) * Real.pi / ((n : ℝ) + 1)) := by
  rw [symmTridiagEdgeProd_apply, symmTridiagPerronVec_apply, symmTridiagPerronVec_apply]
  set θ : ℝ := Real.pi / ((n : ℝ) + 1)
  rw [show ((i.1 : ℝ) + 1) * Real.pi / ((n : ℝ) + 1) = ((i.1 : ℝ) + 1) * θ by dsimp [θ]; ring,
    show (((i.1 + 1 : ℕ) : ℝ) + 1) * Real.pi / ((n : ℝ) + 1) = ((i.1 : ℝ) + 2) * θ by
      dsimp [θ]; push_cast; ring,
    show (2 * (i.1 : ℝ) + 3) * Real.pi / ((n : ℝ) + 1) = (2 * (i.1 : ℝ) + 3) * θ by
      dsimp [θ]; ring]
  have hcos_sub := Real.cos_sub (((i.1 : ℝ) + 2) * θ) (((i.1 : ℝ) + 1) * θ)
  have hcos_add := Real.cos_add (((i.1 : ℝ) + 2) * θ) (((i.1 : ℝ) + 1) * θ)
  rw [show ((i.1 : ℝ) + 2) * θ - ((i.1 : ℝ) + 1) * θ = θ by ring] at hcos_sub
  rw [show ((i.1 : ℝ) + 2) * θ + ((i.1 : ℝ) + 1) * θ =
      (2 * (i.1 : ℝ) + 3) * θ by ring] at hcos_add
  linarith

/-- Reversal symmetry of `symmTridiagEdgeProd n` across the middle of the path. -/
theorem symmTridiagEdgeProd_rev {n : ℕ} (i : Fin (n - 1)) :
    symmTridiagEdgeProd n ⟨n - 2 - i.1, by omega⟩ = symmTridiagEdgeProd n i := by
  rw [symmTridiagEdgeProd_apply, symmTridiagEdgeProd_apply]
  have h1 := symmTridiagPerronVec_rev (n := n) ⟨i.1 + 1, by omega⟩
  have h2 := symmTridiagPerronVec_rev (n := n) ⟨i.1, by omega⟩
  have heq1 : (⟨n - 1 - (i.1 + 1), by omega⟩ : Fin n) = ⟨n - 2 - i.1, by omega⟩ :=
    Fin.ext (by dsimp; omega)
  have heq2 : (⟨n - 1 - i.1, by omega⟩ : Fin n) = ⟨(n - 2 - i.1) + 1, by omega⟩ :=
    Fin.ext (by dsimp; omega)
  rw [heq1] at h1; rw [heq2] at h2; rw [h1, h2, mul_comm]

private lemma symmTridiagEdgeProd_strictMono_left {n : ℕ} {a b : Fin (n - 1)} (hab : a.1 < b.1)
    (hb : 2 * b.1 + 3 ≤ n + 1) : symmTridiagEdgeProd n a < symmTridiagEdgeProd n b := by
  have h2a := two_mul_symmTridiagEdgeProd n a
  have h2b := two_mul_symmTridiagEdgeProd n b
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hyle : (2 * (b.1 : ℝ) + 3) * Real.pi / ((n : ℝ) + 1) ≤ Real.pi := by
    rw [div_le_iff₀ hn1]
    have hbR : 2 * (b.1 : ℝ) + 3 ≤ (n : ℝ) + 1 := by exact_mod_cast hb
    nlinarith [Real.pi_pos]
  have hlt : (2 * (a.1 : ℝ) + 3) * Real.pi / ((n : ℝ) + 1) <
      (2 * (b.1 : ℝ) + 3) * Real.pi / ((n : ℝ) + 1) := by
    refine div_lt_div_of_pos_right (mul_lt_mul_of_pos_right ?_ Real.pi_pos) hn1
    have habR : (a.1 : ℝ) < (b.1 : ℝ) := by exact_mod_cast hab
    linarith
  have hcos := Real.strictAntiOn_cos ⟨by positivity, hlt.le.trans hyle⟩ ⟨by positivity, hyle⟩ hlt
  linarith

/-- When `n` is even and `2 ≤ n`, the adjacent-entry product `symmTridiagEdgeProd n` is strictly
maximized at the unique middle edge `⟨n / 2 - 1, _⟩` (1-indexed edge `(n / 2, (n + 2) / 2)`). -/
theorem symmTridiagEdgeProd_lt_mid_of_even {n : ℕ} (heven : Even n) (hn : 2 ≤ n)
    (i : Fin (n - 1)) (hi : i ≠ ⟨n / 2 - 1, by obtain ⟨m, rfl⟩ := heven; omega⟩) :
    symmTridiagEdgeProd n i <
      symmTridiagEdgeProd n ⟨n / 2 - 1, by obtain ⟨m, rfl⟩ := heven; omega⟩ := by
  obtain ⟨m, rfl⟩ := heven
  have hi_ne : i.1 ≠ m - 1 := fun h ↦ hi (Fin.ext (by dsimp; omega))
  rcases lt_or_gt_of_ne hi_ne with hlt | hgt
  · exact symmTridiagEdgeProd_strictMono_left (by dsimp; omega) (by dsimp; omega)
  · rw [← symmTridiagEdgeProd_rev i]
    exact symmTridiagEdgeProd_strictMono_left (by dsimp; omega) (by dsimp; omega)

/-- When `n` is odd and `3 ≤ n`, the two middle edges `⟨(n - 3) / 2, _⟩` and `⟨(n - 1) / 2, _⟩`
(1-indexed edges `((n - 1) / 2, (n + 1) / 2)` and `((n + 1) / 2, (n + 3) / 2)`) have equal
adjacent-entry product. -/
theorem symmTridiagEdgeProd_mid_eq_of_odd {n : ℕ} (hodd : Odd n) (hn : 3 ≤ n) :
    symmTridiagEdgeProd n ⟨(n - 3) / 2, by obtain ⟨m, rfl⟩ := hodd; omega⟩ =
      symmTridiagEdgeProd n ⟨(n - 1) / 2, by obtain ⟨m, rfl⟩ := hodd; omega⟩ := by
  obtain ⟨m, rfl⟩ := hodd
  have hrev := symmTridiagEdgeProd_rev (n := 2 * m + 1) ⟨(2 * m + 1 - 1) / 2, by omega⟩
  rwa [(Fin.ext (by dsimp; omega) :
    (⟨(2 * m + 1) - 2 - (2 * m + 1 - 1) / 2, by omega⟩ : Fin (2 * m + 1 - 1)) =
      ⟨(2 * m + 1 - 3) / 2, by omega⟩)] at hrev

/-- When `n` is odd and `3 ≤ n`, every edge outside the two middle indices `⟨(n - 3) / 2, _⟩` and
`⟨(n - 1) / 2, _⟩` has strictly smaller adjacent-entry product. -/
theorem symmTridiagEdgeProd_lt_mid_of_odd {n : ℕ} (hodd : Odd n) (hn : 3 ≤ n) (i : Fin (n - 1))
    (hi : i ∉ ({⟨(n - 3) / 2, by obtain ⟨m, rfl⟩ := hodd; omega⟩,
      ⟨(n - 1) / 2, by obtain ⟨m, rfl⟩ := hodd; omega⟩} : Set (Fin (n - 1)))) :
    symmTridiagEdgeProd n i <
      symmTridiagEdgeProd n ⟨(n - 3) / 2, by obtain ⟨m, rfl⟩ := hodd; omega⟩ := by
  rw [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hi
  obtain ⟨m, rfl⟩ := hodd
  have hi_ne1 : i.1 ≠ m - 1 := fun h ↦ hi.1 (Fin.ext (by dsimp; omega))
  have hi_ne2 : i.1 ≠ m := fun h ↦ hi.2 (Fin.ext (by dsimp; omega))
  by_cases hlt : i.1 < m - 1
  · exact symmTridiagEdgeProd_strictMono_left (by dsimp; omega) (by dsimp; omega)
  · rw [← symmTridiagEdgeProd_rev i]
    exact symmTridiagEdgeProd_strictMono_left (by dsimp; omega) (by dsimp; omega)

/-- Characteristic polynomial of `symmTridiagToeplitz n σ`. -/
theorem charpoly_symmTridiagToeplitz (n : ℕ) (σ : ℝ) :
    (symmTridiagToeplitz n σ).charpoly =
      ∏ j : Fin n,
        (Polynomial.X -
          Polynomial.C (2 * σ * Real.cos (((j.1 : ℝ) + 1) * Real.pi / ((n : ℝ) + 1)))) := by
  classical
  rcases eq_or_ne σ 0 with rfl | hσ
  · have hzero : symmTridiagToeplitz n 0 = 0 := by ext i j; simp [symmTridiagToeplitz_apply]
    simp [hzero]
  · set lam : Fin n → ℝ :=
      fun j ↦ 2 * σ * Real.cos (((j.1 : ℝ) + 1) * Real.pi / ((n : ℝ) + 1))
    have hinj : Function.Injective lam := by
      intro j₁ j₂ heq
      have hcos_eq :
          Real.cos (((j₁.1 : ℝ) + 1) * Real.pi / ((n : ℝ) + 1)) =
            Real.cos (((j₂.1 : ℝ) + 1) * Real.pi / ((n : ℝ) + 1)) :=
        mul_left_cancel₀ (mul_ne_zero two_ne_zero hσ) heq
      have hmem (j : Fin n) :
          ((j.1 : ℝ) + 1) * Real.pi / ((n : ℝ) + 1) ∈ Set.Icc 0 Real.pi := by
        refine ⟨by positivity, le_of_lt ?_⟩
        rw [div_lt_iff₀ (by positivity), mul_comm Real.pi]
        exact mul_lt_mul_of_pos_right (by exact_mod_cast Nat.add_lt_add_right j.isLt 1) Real.pi_pos
      have harg := Real.strictAntiOn_cos.injOn (hmem j₁) (hmem j₂) hcos_eq
      have hn1_ne : ((n : ℝ) + 1) ≠ 0 := by positivity
      have hmul : ((j₁.1 : ℝ) + 1) * Real.pi = ((j₂.1 : ℝ) + 1) * Real.pi := by
        have := congrArg (· * ((n : ℝ) + 1)) harg
        simpa [div_mul_cancel₀ _ hn1_ne] using this
      have hlin := mul_right_cancel₀ Real.pi_ne_zero hmul
      exact Fin.ext (by exact_mod_cast (by linarith : (j₁.1 : ℝ) = (j₂.1 : ℝ)))
    have hroot (j : Fin n) : (symmTridiagToeplitz n σ).charpoly.IsRoot (lam j) := by
      rw [← Matrix.mem_spectrum_iff_isRoot_charpoly, spectrum.mem_iff]
      intro hu
      set v : Fin n → ℝ :=
        fun k ↦ Real.sin (((k.1 : ℝ) + 1) * ((j.1 : ℝ) + 1) * Real.pi / ((n : ℝ) + 1))
      have hv_eig : symmTridiagToeplitz n σ *ᵥ v = lam j • v := mulVec_symmTridiagMode n σ j.1
      have hker :
          (algebraMap ℝ (Matrix (Fin n) (Fin n) ℝ) (lam j) - symmTridiagToeplitz n σ) *ᵥ v =
            0 := by
        rw [Algebra.algebraMap_eq_smul_one, Matrix.sub_mulVec, Matrix.smul_mulVec,
          Matrix.one_mulVec, hv_eig, sub_self]
      obtain ⟨M_inv, hinv⟩ := hu.exists_left_inv
      have hv0 : v = 0 := by
        calc v = 1 *ᵥ v := (Matrix.one_mulVec v).symm
          _ = M_inv *ᵥ ((algebraMap ℝ _ (lam j) - symmTridiagToeplitz n σ) *ᵥ v) := by
              rw [← hinv, Matrix.mulVec_mulVec]
          _ = 0 := by rw [hker, Matrix.mulVec_zero]
      have hnorm := sum_sq_symmTridiagMode j
      have h0 : (∑ k : Fin n, v k ^ 2) = 0 := by simp [hv0]
      dsimp [v] at h0; rw [h0] at hnorm
      linarith [show (0 : ℝ) < (n : ℝ) + 1 by positivity]
    have hdvd :
        (∏ j : Fin n, (Polynomial.X - Polynomial.C (lam j))) ∣
          (symmTridiagToeplitz n σ).charpoly :=
      Finset.prod_dvd_of_coprime
        (fun _ _ _ _ hab ↦ Polynomial.pairwise_coprime_X_sub_C hinj hab)
        (fun j _ ↦ Polynomial.dvd_iff_isRoot.mpr (hroot j))
    have hmonic_prod : (∏ j : Fin n, (Polynomial.X - Polynomial.C (lam j))).Monic :=
      Polynomial.monic_prod_of_monic _ _ fun j _ ↦ Polynomial.monic_X_sub_C (lam j)
    have hdeg_prod : (∏ j : Fin n, (Polynomial.X - Polynomial.C (lam j))).natDegree = n := by
      rw [Polynomial.natDegree_prod_of_monic (h := fun j _ ↦ Polynomial.monic_X_sub_C (lam j))]
      simp
    have hdeg_char : (symmTridiagToeplitz n σ).charpoly.natDegree = n := by simp
    exact Polynomial.eq_of_monic_of_dvd_of_natDegree_le hmonic_prod
      (Matrix.charpoly_monic _) hdvd (by rw [hdeg_prod, hdeg_char])

end Papers.arxiv_2103_00247
