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

public import Papers.arxiv_2103_00247.TridiagonalToeplitz
public import TauCeti.Analysis.Matrix.Frobenius
public import TauCeti.Analysis.Matrix.HoffmanWielandt

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Facial-Mask Tridiagonal Networks, Toeplitz Projections, and Nonsymmetric Eigenpairs

This module formalizes the nonsymmetric facial-mask tridiagonal adjacency model, orthogonal
Frobenius projections onto tridiagonal Toeplitz subspaces, the relative Hoffman–Wielandt / Bhatia
spectral distance bound, diagonal similarity symmetrization, closed-form Perron roots and left/right
Perron vectors for nonsymmetric tridiagonal Toeplitz matrices, full paired real spectra, and
arithmetic–geometric mean symmetrization comparisons under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2103.00247».maskAdjMatrix`,
  `Papers.«arxiv-2103.00247».isIrreducible_maskAdjMatrix`,
  `Papers.«arxiv-2103.00247».isSymm_maskAdjMatrix_of_eq`,
  `Papers.«arxiv-2103.00247».exists_nonsymm_maskAdjMatrix_finTwo`
* `Papers.«arxiv-2103.00247».subdiagMean`, `Papers.«arxiv-2103.00247».superdiagMean`,
  `Papers.«arxiv-2103.00247».tridiagToeplitzProj`,
  `Papers.«arxiv-2103.00247».zeroDiagTridiagToeplitzSubspace`,
  `Papers.«arxiv-2103.00247».fullTridiagToeplitzSubspace`,
  `Papers.«arxiv-2103.00247».frobenius_norm_sq_sub_tridiagToeplitz_eq`,
  `Papers.«arxiv-2103.00247».frobenius_norm_sub_tridiagToeplitzProj_le_and_eq_iff`,
  `Papers.«arxiv-2103.00247».frobenius_norm_sq_sub_fullTridiagToeplitz_eq_of_diag_zero`,
  `Papers.«arxiv-2103.00247».frobenius_norm_sub_fullTridiagToeplitz_le_and_eq_iff_of_diag_zero`,
  `Papers.«arxiv-2103.00247».isIrreducible_tridiagToeplitzProj_maskAdjMatrix`
* `Papers.«arxiv-2103.00247».relFrobeniusDist`,
  `Papers.«arxiv-2103.00247».sqrt_sum_sq_eigenvalues₀_sub_div_le_relFrobeniusDist`,
  `Papers.«arxiv-2103.00247».exists_symm_tridiag_perronRoot_proj_lt`
* `Papers.«arxiv-2103.00247».nonsymmTridiagRightVec`,
  `Papers.«arxiv-2103.00247».nonsymmTridiagLeftVec`,
  `Papers.«arxiv-2103.00247».diag_inv_mul_tridiagToeplitz_mul_diag`,
  `Papers.«arxiv-2103.00247».mulVec_nonsymmTridiagRightVec`,
  `Papers.«arxiv-2103.00247».vecMul_nonsymmTridiagLeftVec`,
  `Papers.«arxiv-2103.00247».perronVec_tridiagToeplitz`,
  `Papers.«arxiv-2103.00247».perronVec_tridiagToeplitz_transpose`,
  `Papers.«arxiv-2103.00247».perronRoot_tridiagToeplitz`,
  `Papers.«arxiv-2103.00247».charpoly_tridiagToeplitz`,
  `Papers.«arxiv-2103.00247».spectrum_complex_tridiagToeplitz`,
  `Papers.«arxiv-2103.00247».spectrum_complex_tridiagToeplitz_real_and_neg_paired`,
  `Papers.«arxiv-2103.00247».symmetrized_tridiagToeplitz`,
  `Papers.«arxiv-2103.00247».perronRoot_symmetrized_tridiagToeplitz`,
  `Papers.«arxiv-2103.00247».perronRoot_tridiagToeplitz_le_symmetrized`,
  `Papers.«arxiv-2103.00247».perronRoot_tridiagToeplitz_lt_symmetrized`

## Source correspondence

Corresponds to `paper.tex`, Section 2 (`\label{sec2}`),
lines 383–505:
* `\label{Amat}`, `\label{Tmath}`, `\label{ex1}` (lines 383–476): `maskAdjMatrix`,
  `subdiagMean`, `superdiagMean`, `tridiagToeplitzProj`, `zeroDiagTridiagToeplitzSubspace`,
  `fullTridiagToeplitzSubspace`, `frobenius_norm_sq_sub_tridiagToeplitz_eq`,
  `frobenius_norm_sub_tridiagToeplitzProj_le_and_eq_iff`,
  `frobenius_norm_sub_fullTridiagToeplitz_le_and_eq_iff_of_diag_zero`, `relFrobeniusDist`,
  `sqrt_sum_sq_eigenvalues₀_sub_div_le_relFrobeniusDist`,
  `exists_symm_tridiag_perronRoot_proj_lt`.
* `\label{peig2}` and Remark 2 (Proposition 2.2, lines 481–505): `nonsymmTridiagRightVec`,
  `nonsymmTridiagLeftVec`, `diag_inv_mul_tridiagToeplitz_mul_diag`,
  `mulVec_nonsymmTridiagRightVec`, `vecMul_nonsymmTridiagLeftVec`,
  `perronVec_tridiagToeplitz`, `perronVec_tridiagToeplitz_transpose`,
  `perronRoot_tridiagToeplitz`, `charpoly_tridiagToeplitz`, `spectrum_complex_tridiagToeplitz`,
  `spectrum_complex_tridiagToeplitz_real_and_neg_paired`, `symmetrized_tridiagToeplitz`,
  `perronRoot_symmetrized_tridiagToeplitz`, `perronRoot_tridiagToeplitz_le_symmetrized`,
  `perronRoot_tridiagToeplitz_lt_symmetrized`.

## Formalization notes

None.
-/

@[expose] public section

open scoped BigOperators Matrix Matrix.Norms.Frobenius InnerProductSpace

namespace Papers.arxiv_2103_00247

/-! ### 1. Facial-mask tridiagonal matrices, Toeplitz projections, and Bhatia spectral bound -/

/-- Asymmetric tridiagonal facial-mask adjacency matrix with inward penetration fractions `wIn`
and outward penetration fractions `wOut`: superdiagonal entry `(i, i + 1)` equals
`wIn i * wOut (i + 1)` and subdiagonal entry `(i + 1, i)` equals `wIn (i + 1) * wOut i`. -/
def maskAdjMatrix (n : ℕ) (wIn wOut : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  zeroDiagTridiag n
    (fun i ↦ wIn ⟨i.1 + 1, by omega⟩ * wOut ⟨i.1, by omega⟩)
    (fun i ↦ wIn ⟨i.1, by omega⟩ * wOut ⟨i.1 + 1, by omega⟩)

theorem maskAdjMatrix_def (n : ℕ) (wIn wOut : Fin n → ℝ) :
    maskAdjMatrix n wIn wOut =
      zeroDiagTridiag n
        (fun i ↦ wIn ⟨i.1 + 1, by omega⟩ * wOut ⟨i.1, by omega⟩)
        (fun i ↦ wIn ⟨i.1, by omega⟩ * wOut ⟨i.1 + 1, by omega⟩) := rfl

@[simp, grind =]
theorem maskAdjMatrix_apply (n : ℕ) (wIn wOut : Fin n → ℝ) (i j : Fin n) :
    maskAdjMatrix n wIn wOut i j =
      if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then wIn i * wOut j else 0 := by
  rw [maskAdjMatrix_def, zeroDiagTridiag_apply]
  by_cases h1 : i.1 + 1 = j.1
  · rw [dite_eq_left h1, ite_eq_left_iff.mpr fun h ↦ absurd (Or.inl h1) h]
    exact congrArg₂ (· * ·) (congrArg wIn (Fin.ext rfl)) (congrArg wOut (Fin.ext h1))
  · by_cases h2 : j.1 + 1 = i.1
    · rw [dite_eq_right h1, dite_eq_left h2, ite_eq_left_iff.mpr fun h ↦ absurd (Or.inr h2) h]
      exact congrArg₂ (· * ·) (congrArg wIn (Fin.ext h2)) (congrArg wOut (Fin.ext rfl))
    · simp [h1, h2]

/-- Every diagonal entry of `maskAdjMatrix n wIn wOut` vanishes. -/
@[grind =]
theorem maskAdjMatrix_diag (n : ℕ) (wIn wOut : Fin n → ℝ) (i : Fin n) :
    maskAdjMatrix n wIn wOut i i = 0 := zeroDiagTridiag_diag _ _ i

/-- Superdiagonal entry `(i, i + 1)` of `maskAdjMatrix n wIn wOut`. -/
@[grind =]
theorem maskAdjMatrix_superdiag (n : ℕ) (wIn wOut : Fin n → ℝ) (i : Fin (n - 1)) :
    maskAdjMatrix n wIn wOut ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩ =
      wIn ⟨i.1, by omega⟩ * wOut ⟨i.1 + 1, by omega⟩ :=
  zeroDiagTridiag_superdiag _ _ i

/-- Subdiagonal entry `(i + 1, i)` of `maskAdjMatrix n wIn wOut`. -/
@[grind =]
theorem maskAdjMatrix_subdiag (n : ℕ) (wIn wOut : Fin n → ℝ) (i : Fin (n - 1)) :
    maskAdjMatrix n wIn wOut ⟨i.1 + 1, by omega⟩ ⟨i.1, by omega⟩ =
      wIn ⟨i.1 + 1, by omega⟩ * wOut ⟨i.1, by omega⟩ :=
  zeroDiagTridiag_subdiag _ _ i

@[simp, grind =]
theorem maskAdjMatrix_transpose (n : ℕ) (wIn wOut : Fin n → ℝ) :
    (maskAdjMatrix n wIn wOut)ᵀ = maskAdjMatrix n wOut wIn := by
  ext i j
  rw [Matrix.transpose_apply, maskAdjMatrix_apply, maskAdjMatrix_apply]
  by_cases h : j.1 + 1 = i.1 ∨ i.1 + 1 = j.1
  · simp [h, h.symm, mul_comm]
  · simp [h, show ¬ (i.1 + 1 = j.1 ∨ j.1 + 1 = i.1) from fun hor ↦ h hor.symm]

/-- Entrywise nonnegativity of `maskAdjMatrix` for nonnegative penetration fractions. -/
theorem maskAdjMatrix_nonneg {n : ℕ} {wIn wOut : Fin n → ℝ}
    (hIn : ∀ i, 0 ≤ wIn i) (hOut : ∀ i, 0 ≤ wOut i) (i j : Fin n) :
    0 ≤ maskAdjMatrix n wIn wOut i j :=
  zeroDiagTridiag_nonneg (fun _ ↦ mul_nonneg (hIn _) (hOut _))
    (fun _ ↦ mul_nonneg (hIn _) (hOut _)) i j

/-- Irreducibility of `maskAdjMatrix` for `2 ≤ n` and strictly positive penetration fractions. -/
theorem isIrreducible_maskAdjMatrix {n : ℕ} (hn : 2 ≤ n) {wIn wOut : Fin n → ℝ}
    (hIn : ∀ i, 0 < wIn i) (hOut : ∀ i, 0 < wOut i) :
    (maskAdjMatrix n wIn wOut).IsIrreducible := by
  rw [maskAdjMatrix_def,
    isIrreducible_zeroDiagTridiag_iff hn
      (fun _ ↦ mul_nonneg (hIn _).le (hOut _).le)
      (fun _ ↦ mul_nonneg (hIn _).le (hOut _).le)]
  exact ⟨fun _ ↦ mul_pos (hIn _) (hOut _), fun _ ↦ mul_pos (hIn _) (hOut _)⟩

/-- When inward and outward mask penetration fractions coincide (`wIn = wOut`), `maskAdjMatrix`
is symmetric. -/
theorem isSymm_maskAdjMatrix_of_eq {n : ℕ} {wIn wOut : Fin n → ℝ} (h : wIn = wOut) :
    (maskAdjMatrix n wIn wOut).IsSymm := by subst h; exact maskAdjMatrix_transpose n wIn wIn

/-- Explicit `2 × 2` witness with penetration fractions in `(0, 1]` whose `maskAdjMatrix` is
irreducible and nonsymmetric. -/
theorem exists_nonsymm_maskAdjMatrix_finTwo :
    ∃ wIn wOut : Fin 2 → ℝ,
      (∀ i, 0 < wIn i ∧ wIn i ≤ 1) ∧ (∀ i, 0 < wOut i ∧ wOut i ≤ 1) ∧
      (maskAdjMatrix 2 wIn wOut).IsIrreducible ∧ ¬ (maskAdjMatrix 2 wIn wOut).IsSymm := by
  refine ⟨![1 / 2, 1], ![1, 1 / 2], fun i ↦ by fin_cases i <;> norm_num,
    fun i ↦ by fin_cases i <;> norm_num, isIrreducible_maskAdjMatrix (by decide)
      (fun i ↦ by fin_cases i <;> norm_num) (fun i ↦ by fin_cases i <;> norm_num), fun hsymm ↦ ?_⟩
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 1) hsymm.eq
  simp [Matrix.transpose_apply, maskAdjMatrix_apply] at h01
  norm_num at h01

/-- Arithmetic mean of the first subdiagonal entries of an `n × n` real matrix `M`. -/
noncomputable def subdiagMean {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (∑ i : Fin (n - 1), M ⟨i.1 + 1, by omega⟩ ⟨i.1, by omega⟩) / ((n - 1 : ℕ) : ℝ)

theorem subdiagMean_def {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    subdiagMean M =
      (∑ i : Fin (n - 1), M ⟨i.1 + 1, by omega⟩ ⟨i.1, by omega⟩) / ((n - 1 : ℕ) : ℝ) := rfl

/-- Arithmetic mean of the first superdiagonal entries of an `n × n` real matrix `M`. -/
noncomputable def superdiagMean {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (∑ i : Fin (n - 1), M ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩) / ((n - 1 : ℕ) : ℝ)

theorem superdiagMean_def {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    superdiagMean M =
      (∑ i : Fin (n - 1), M ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩) / ((n - 1 : ℕ) : ℝ) := rfl

@[simp, grind =]
theorem subdiagMean_transpose {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    subdiagMean Mᵀ = superdiagMean M := rfl

@[simp, grind =]
theorem superdiagMean_transpose {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    superdiagMean Mᵀ = subdiagMean M := rfl

/-- Orthogonal Frobenius projection of `M` onto zero-diagonal tridiagonal Toeplitz matrices. -/
noncomputable def tridiagToeplitzProj {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  tridiagToeplitz n (subdiagMean M) (superdiagMean M)

theorem tridiagToeplitzProj_def {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    tridiagToeplitzProj M = tridiagToeplitz n (subdiagMean M) (superdiagMean M) := rfl

@[simp, grind =]
theorem tridiagToeplitzProj_apply {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    tridiagToeplitzProj M i j =
      if i.1 + 1 = j.1 then superdiagMean M
      else if j.1 + 1 = i.1 then subdiagMean M
      else 0 :=
  tridiagToeplitz_apply n (subdiagMean M) (superdiagMean M) i j

@[simp, grind =]
theorem tridiagToeplitzProj_transpose {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    (tridiagToeplitzProj M)ᵀ = tridiagToeplitzProj Mᵀ :=
  tridiagToeplitz_transpose n (subdiagMean M) (superdiagMean M)

/-- Symmetry preservation under orthogonal tridiagonal Toeplitz projection. -/
theorem isSymm_tridiagToeplitzProj {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsSymm) :
    (tridiagToeplitzProj M).IsSymm := by
  rw [Matrix.IsSymm, tridiagToeplitzProj_transpose, hM.eq]

/-- Linear subspace of zero-diagonal tridiagonal Toeplitz matrices in `Matrix (Fin n) (Fin n) ℝ`. -/
def zeroDiagTridiagToeplitzSubspace (n : ℕ) : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ) where
  carrier := {T | ∃ tSub tSup : ℝ, T = tridiagToeplitz n tSub tSup}
  add_mem' := by
    rintro _ _ ⟨a₁, b₁, rfl⟩ ⟨a₂, b₂, rfl⟩
    exact ⟨a₁ + a₂, b₁ + b₂, tridiagToeplitz_add n a₁ a₂ b₁ b₂⟩
  zero_mem' := ⟨0, 0, (zeroDiagTridiag_zero n).symm⟩
  smul_mem' := by
    rintro c _ ⟨a, b, rfl⟩; exact ⟨c * a, c * b, tridiagToeplitz_smul n c a b⟩

theorem zeroDiagTridiagToeplitzSubspace_def (n : ℕ) :
    (zeroDiagTridiagToeplitzSubspace n : Set (Matrix (Fin n) (Fin n) ℝ)) =
      {T | ∃ tSub tSup : ℝ, T = tridiagToeplitz n tSub tSup} := rfl

@[simp, grind =]
theorem mem_zeroDiagTridiagToeplitzSubspace_iff {n : ℕ} (T : Matrix (Fin n) (Fin n) ℝ) :
    T ∈ zeroDiagTridiagToeplitzSubspace n ↔ ∃ tSub tSup : ℝ, T = tridiagToeplitz n tSub tSup :=
  Iff.rfl

/-- Linear subspace of all tridiagonal Toeplitz matrices (allowing constant main diagonal `d`). -/
def fullTridiagToeplitzSubspace (n : ℕ) : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ) where
  carrier := {T | ∃ d tSub tSup : ℝ, T = Matrix.diagonal (fun _ ↦ d) + tridiagToeplitz n tSub tSup}
  add_mem' := by
    rintro _ _ ⟨d₁, a₁, b₁, rfl⟩ ⟨d₂, a₂, b₂, rfl⟩
    refine ⟨d₁ + d₂, a₁ + a₂, b₁ + b₂, ?_⟩
    rw [← tridiagToeplitz_add]
    ext i j
    by_cases hij : i = j <;> simp [hij]
  zero_mem' := ⟨0, 0, 0, by
    rw [← zeroDiagTridiag_zero n]
    ext i j; simp⟩
  smul_mem' := by
    rintro c _ ⟨d, a, b, rfl⟩
    refine ⟨c * d, c * a, c * b, ?_⟩
    rw [smul_add, tridiagToeplitz_smul]
    congr 1; ext i j; by_cases hij : i = j <;> simp [hij]

theorem fullTridiagToeplitzSubspace_def (n : ℕ) :
    (fullTridiagToeplitzSubspace n : Set (Matrix (Fin n) (Fin n) ℝ)) =
      {T | ∃ d tSub tSup : ℝ, T = Matrix.diagonal (fun _ ↦ d) + tridiagToeplitz n tSub tSup} :=
  rfl

@[simp, grind =]
theorem mem_fullTridiagToeplitzSubspace_iff {n : ℕ} (T : Matrix (Fin n) (Fin n) ℝ) :
    T ∈ fullTridiagToeplitzSubspace n ↔
      ∃ d tSub tSup : ℝ, T = Matrix.diagonal (fun _ ↦ d) + tridiagToeplitz n tSub tSup :=
  Iff.rfl

/-- Containment of zero-diagonal tridiagonal Toeplitz matrices inside all tridiagonal Toeplitz
matrices. -/
theorem zeroDiagTridiagToeplitzSubspace_le_full (n : ℕ) :
    zeroDiagTridiagToeplitzSubspace n ≤ fullTridiagToeplitzSubspace n := by
  rintro T ⟨a, b, rfl⟩
  exact ⟨0, a, b, by ext i j; simp⟩

/-- Residual `M - tridiagToeplitzProj M` is Frobenius-orthogonal to every zero-diagonal tridiagonal
Toeplitz matrix when `2 ≤ n`. -/
theorem frobenius_inner_sub_tridiagToeplitzProj_eq_zero {n : ℕ} (hn : 2 ≤ n)
    (M : Matrix (Fin n) (Fin n) ℝ) (a b : ℝ) :
    ⟪M - tridiagToeplitzProj M, tridiagToeplitz n a b⟫_ℝ = 0 := by
  rw [tridiagToeplitz_def, frobenius_inner_zeroDiagTridiag]
  have hn1 : ((n - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : n - 1 ≠ 0)
  have h1 :
      ∑ k : Fin (n - 1),
          (M - tridiagToeplitzProj M) ⟨k.1 + 1, by omega⟩ ⟨k.1, by omega⟩ * a = 0 := by
    rw [← Finset.sum_mul, Finset.sum_congr rfl fun k _ ↦ by
        rw [Matrix.sub_apply, tridiagToeplitzProj_def, tridiagToeplitz_subdiag],
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      subdiagMean_def, mul_div_cancel₀ _ hn1, sub_self, zero_mul]
  have h2 :
      ∑ k : Fin (n - 1),
          (M - tridiagToeplitzProj M) ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩ * b = 0 := by
    rw [← Finset.sum_mul, Finset.sum_congr rfl fun k _ ↦ by
        rw [Matrix.sub_apply, tridiagToeplitzProj_def, tridiagToeplitz_superdiag],
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      superdiagMean_def, mul_div_cancel₀ _ hn1, sub_self, zero_mul]
  rw [h1, h2, add_zero]

/-- Pythagorean Frobenius decomposition for `tridiagToeplitzProj` on zero-diagonal tridiagonal
Toeplitz matrices when `2 ≤ n`. -/
theorem frobenius_norm_sq_sub_tridiagToeplitz_eq {n : ℕ} (hn : 2 ≤ n)
    (M : Matrix (Fin n) (Fin n) ℝ) (sSub sSup : ℝ) :
    ‖M - tridiagToeplitz n sSub sSup‖ ^ 2 =
      ‖M - tridiagToeplitzProj M‖ ^ 2 +
        ‖tridiagToeplitzProj M - tridiagToeplitz n sSub sSup‖ ^ 2 := by
  have horth :
      ⟪M - tridiagToeplitzProj M, tridiagToeplitzProj M - tridiagToeplitz n sSub sSup⟫_ℝ = 0 := by
    rw [tridiagToeplitzProj_def, tridiagToeplitz_sub]
    exact frobenius_inner_sub_tridiagToeplitzProj_eq_zero hn M _ _
  rw [show M - tridiagToeplitz n sSub sSup =
      (M - tridiagToeplitzProj M) + (tridiagToeplitzProj M - tridiagToeplitz n sSub sSup) by abel,
    norm_add_sq_real, horth]
  ring

/-- `tridiagToeplitzProj M` is the unique closest matrix to `M` in
`zeroDiagTridiagToeplitzSubspace n` in Frobenius norm for `2 ≤ n`. -/
theorem frobenius_norm_sub_tridiagToeplitzProj_le_and_eq_iff {n : ℕ} (hn : 2 ≤ n)
    (M : Matrix (Fin n) (Fin n) ℝ) {T : Matrix (Fin n) (Fin n) ℝ}
    (hT : T ∈ zeroDiagTridiagToeplitzSubspace n) :
    ‖M - tridiagToeplitzProj M‖ ≤ ‖M - T‖ ∧
      (‖M - T‖ = ‖M - tridiagToeplitzProj M‖ ↔ T = tridiagToeplitzProj M) := by
  obtain ⟨a, b, rfl⟩ := hT
  have hpyth := frobenius_norm_sq_sub_tridiagToeplitz_eq hn M a b
  have hle_sq : ‖M - tridiagToeplitzProj M‖ ^ 2 ≤ ‖M - tridiagToeplitz n a b‖ ^ 2 := by
    nlinarith [sq_nonneg ‖tridiagToeplitzProj M - tridiagToeplitz n a b‖]
  refine ⟨by nlinarith [norm_nonneg (M - tridiagToeplitzProj M),
      norm_nonneg (M - tridiagToeplitz n a b)], ⟨fun heq ↦ ?_, fun heq ↦ by rw [heq]⟩⟩
  have h0_sq : ‖tridiagToeplitzProj M - tridiagToeplitz n a b‖ ^ 2 = 0 := by
    rw [heq] at hpyth; linarith
  exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h0_sq))).symm

/-- When `M` has zero diagonal (`∀ i, M i i = 0`) and `2 ≤ n`, the Pythagorean Frobenius
decomposition holds over the full `fullTridiagToeplitzSubspace n` as well. -/
theorem frobenius_norm_sq_sub_fullTridiagToeplitz_eq_of_diag_zero {n : ℕ} (hn : 2 ≤ n)
    {M : Matrix (Fin n) (Fin n) ℝ} (hdiag : ∀ i, M i i = 0) (d sSub sSup : ℝ) :
    ‖M - (Matrix.diagonal (fun _ ↦ d) + tridiagToeplitz n sSub sSup)‖ ^ 2 =
      ‖M - tridiagToeplitzProj M‖ ^ 2 +
        ‖tridiagToeplitzProj M -
            (Matrix.diagonal (fun _ ↦ d) + tridiagToeplitz n sSub sSup)‖ ^ 2 := by
  set D : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal (fun _ ↦ d)
  have horthD : ⟪M - tridiagToeplitzProj M, D⟫_ℝ = 0 := by
    rw [Matrix.frobenius_real_inner_eq_sum_mul]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [Finset.sum_eq_single i]
    · simp [D, hdiag i, tridiagToeplitzProj_def]
    · exact fun j _ hji ↦ by simp [D, Matrix.diagonal_apply_ne _ (Ne.symm hji)]
    · exact fun hmem ↦ (hmem (Finset.mem_univ i)).elim
  have horth :
      ⟪M - tridiagToeplitzProj M,
          tridiagToeplitzProj M - (D + tridiagToeplitz n sSub sSup)⟫_ℝ = 0 := by
    rw [show tridiagToeplitzProj M - (D + tridiagToeplitz n sSub sSup) =
        -D + tridiagToeplitz n (subdiagMean M - sSub) (superdiagMean M - sSup) by
      rw [tridiagToeplitzProj_def, ← tridiagToeplitz_sub]; abel,
      inner_add_right, inner_neg_right, horthD,
      frobenius_inner_sub_tridiagToeplitzProj_eq_zero hn]
    ring
  rw [show M - (D + tridiagToeplitz n sSub sSup) =
      (M - tridiagToeplitzProj M) +
        (tridiagToeplitzProj M - (D + tridiagToeplitz n sSub sSup)) by abel,
    norm_add_sq_real, horth]
  ring

/-- When `M` has zero diagonal and `2 ≤ n`, `tridiagToeplitzProj M` is the unique closest matrix to
`M` in `fullTridiagToeplitzSubspace n` in Frobenius norm. -/
theorem frobenius_norm_sub_fullTridiagToeplitz_le_and_eq_iff_of_diag_zero {n : ℕ} (hn : 2 ≤ n)
    {M : Matrix (Fin n) (Fin n) ℝ} (hdiag : ∀ i, M i i = 0)
    {T : Matrix (Fin n) (Fin n) ℝ} (hT : T ∈ fullTridiagToeplitzSubspace n) :
    ‖M - tridiagToeplitzProj M‖ ≤ ‖M - T‖ ∧
      (‖M - T‖ = ‖M - tridiagToeplitzProj M‖ ↔ T = tridiagToeplitzProj M) := by
  obtain ⟨d, a, b, rfl⟩ := hT
  have hpyth := frobenius_norm_sq_sub_fullTridiagToeplitz_eq_of_diag_zero hn hdiag d a b
  set Z := Matrix.diagonal (fun _ ↦ d) + tridiagToeplitz n a b
  have hle_sq : ‖M - tridiagToeplitzProj M‖ ^ 2 ≤ ‖M - Z‖ ^ 2 := by
    nlinarith [sq_nonneg ‖tridiagToeplitzProj M - Z‖]
  refine ⟨by nlinarith [norm_nonneg (M - tridiagToeplitzProj M), norm_nonneg (M - Z)],
    ⟨fun heq ↦ ?_, fun heq ↦ by rw [heq]⟩⟩
  have h0_sq : ‖tridiagToeplitzProj M - Z‖ ^ 2 = 0 := by rw [heq] at hpyth; linarith
  exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h0_sq))).symm

/-- Strict positivity of `subdiagMean (maskAdjMatrix n wIn wOut)` for `2 ≤ n` and positive weights.
-/
theorem subdiagMean_maskAdjMatrix_pos {n : ℕ} (hn : 2 ≤ n) {wIn wOut : Fin n → ℝ}
    (hIn : ∀ i, 0 < wIn i) (hOut : ∀ i, 0 < wOut i) :
    0 < subdiagMean (maskAdjMatrix n wIn wOut) := by
  rw [subdiagMean_def]
  have _ : Nonempty (Fin (n - 1)) := ⟨⟨0, by omega⟩⟩
  refine div_pos (Finset.sum_pos (fun i _ ↦ ?_) Finset.univ_nonempty)
    (by exact_mod_cast (by omega : 0 < n - 1))
  rw [maskAdjMatrix_subdiag]; exact mul_pos (hIn _) (hOut _)

/-- Strict positivity of `superdiagMean (maskAdjMatrix n wIn wOut)` for `2 ≤ n` and positive
weights. -/
theorem superdiagMean_maskAdjMatrix_pos {n : ℕ} (hn : 2 ≤ n) {wIn wOut : Fin n → ℝ}
    (hIn : ∀ i, 0 < wIn i) (hOut : ∀ i, 0 < wOut i) :
    0 < superdiagMean (maskAdjMatrix n wIn wOut) := by
  rw [← subdiagMean_transpose, maskAdjMatrix_transpose]
  exact subdiagMean_maskAdjMatrix_pos hn hOut hIn

/-- Irreducibility of the Toeplitz orthogonal projection `tridiagToeplitzProj (maskAdjMatrix ...)`
for `2 ≤ n` and positive penetration fractions. -/
theorem isIrreducible_tridiagToeplitzProj_maskAdjMatrix {n : ℕ} (hn : 2 ≤ n)
    {wIn wOut : Fin n → ℝ} (hIn : ∀ i, 0 < wIn i) (hOut : ∀ i, 0 < wOut i) :
    (tridiagToeplitzProj (maskAdjMatrix n wIn wOut)).IsIrreducible :=
  isIrreducible_tridiagToeplitz hn (subdiagMean_maskAdjMatrix_pos hn hIn hOut)
    (superdiagMean_maskAdjMatrix_pos hn hIn hOut)

/-- Relative Frobenius distance `‖M₁ - M₂‖_F / ‖M₁‖_F` between two square real matrices. -/
noncomputable def relFrobeniusDist {ι : Type*} [Fintype ι] (M₁ M₂ : Matrix ι ι ℝ) : ℝ :=
  ‖M₁ - M₂‖ / ‖M₁‖

theorem relFrobeniusDist_def {ι : Type*} [Fintype ι] (M₁ M₂ : Matrix ι ι ℝ) :
    relFrobeniusDist M₁ M₂ = ‖M₁ - M₂‖ / ‖M₁‖ := rfl

@[simp, grind =]
theorem relFrobeniusDist_apply {ι : Type*} [Fintype ι] (M₁ M₂ : Matrix ι ι ℝ) :
    relFrobeniusDist M₁ M₂ = ‖M₁ - M₂‖ / ‖M₁‖ := rfl

/-- Nonnegativity of `relFrobeniusDist`. -/
theorem relFrobeniusDist_nonneg {ι : Type*} [Fintype ι] (M₁ M₂ : Matrix ι ι ℝ) :
    0 ≤ relFrobeniusDist M₁ M₂ := div_nonneg (norm_nonneg _) (norm_nonneg _)

/-- For a real Hermitian matrix `M`, the Euclidean norm of its sorted eigenvalue vector equals its
Frobenius norm `‖M‖`. -/
theorem sqrt_sum_sq_eigenvalues₀_eq_frobenius_norm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.IsHermitian) :
    Real.sqrt (∑ i, (hM.eigenvalues₀ i) ^ 2) = ‖M‖ := by
  have hsq : ∑ i, (hM.eigenvalues₀ i) ^ 2 = ‖M‖ ^ 2 := by
    rw [← hM.trace_mul_self_eq_sum_sq_eigenvalues₀, ← real_inner_self_eq_norm_sq,
      Matrix.frobenius_inner_eq_trace_conjTranspose_mul, hM.eq]
  rw [hsq, Real.sqrt_sq (norm_nonneg M)]

/-- Relative Hoffman–Wielandt / Bhatia spectral distance bound for real symmetric (Hermitian)
matrices: the relative Euclidean distance between sorted eigenvalue vectors is at most
`relFrobeniusDist M₁ M₂`. -/
theorem sqrt_sum_sq_eigenvalues₀_sub_div_le_relFrobeniusDist
    {ι : Type*} [Fintype ι] [DecidableEq ι] {M₁ M₂ : Matrix ι ι ℝ}
    (hM₁ : M₁.IsHermitian) (hM₂ : M₂.IsHermitian) :
    Real.sqrt (∑ i, (hM₁.eigenvalues₀ i - hM₂.eigenvalues₀ i) ^ 2) /
        Real.sqrt (∑ i, (hM₁.eigenvalues₀ i) ^ 2) ≤
      relFrobeniusDist M₁ M₂ := by
  rw [sqrt_sum_sq_eigenvalues₀_eq_frobenius_norm hM₁, relFrobeniusDist_def]
  have hhw := Real.sqrt_le_sqrt (hM₁.sum_sq_eigenvalues₀_sub_le_frobenius_norm_sub_sq hM₂)
  rw [Real.sqrt_sq (norm_nonneg (M₁ - M₂))] at hhw
  exact div_le_div_of_nonneg_right hhw (norm_nonneg M₁)

/-- Explicit `3 × 3` symmetric tridiagonal irreducible nonnegative witness `A` whose closest
tridiagonal Toeplitz projection `T = tridiagToeplitzProj A` satisfies `perronRoot T < perronRoot A`
(`3 √2 / 2 < √5`). -/
theorem exists_symm_tridiag_perronRoot_proj_lt :
    ∃ A : Matrix (Fin 3) (Fin 3) ℝ,
      A.IsSymm ∧ A.IsIrreducible ∧ (∀ i, A i i = 0) ∧
      (tridiagToeplitzProj A).IsSymm ∧ (tridiagToeplitzProj A).IsIrreducible ∧
      Matrix.perronRoot (tridiagToeplitzProj A) < Matrix.perronRoot A := by
  let A : Matrix (Fin 3) (Fin 3) ℝ := zeroDiagTridiag 3 ![2, 1] ![2, 1]
  have hAsymm : A.IsSymm := zeroDiagTridiag_transpose _ _
  have hpos : ∀ i : Fin 2, (0 : ℝ) < (![2, 1] : Fin 2 → ℝ) i := fun i ↦ by fin_cases i <;> norm_num
  have hAirr : A.IsIrreducible :=
    (isIrreducible_zeroDiagTridiag_iff (n := 3) (by decide) (fun i ↦ (hpos i).le)
      (fun i ↦ (hpos i).le)).mpr ⟨hpos, hpos⟩
  have hproj : tridiagToeplitzProj A = symmTridiagToeplitz 3 (3 / 2) := by
    rw [tridiagToeplitzProj_def, symmTridiagToeplitz_def]
    have hsub : subdiagMean A = 3 / 2 := by
      rw [subdiagMean_def, Fin.sum_univ_two]; simp [A]; norm_num
    have hsup : superdiagMean A = 3 / 2 := by
      rw [superdiagMean_def, Fin.sum_univ_two]; simp [A]; norm_num
    rw [hsub, hsup]
  have hT_root : Matrix.perronRoot (tridiagToeplitzProj A) = 3 * (Real.sqrt 2 / 2) := by
    rw [hproj, perronRoot_symmTridiagToeplitz (by decide) (by norm_num),
      show ((3 : ℕ) : ℝ) + 1 = 4 by norm_num, Real.cos_pi_div_four]; ring
  have hA_root : Matrix.perronRoot A = Real.sqrt 5 := by
    let u : Fin 3 → ℝ := ![2, Real.sqrt 5, 1]
    have hu_pos : ∀ i : Fin 3, 0 < u i := fun i ↦ by
      fin_cases i
      · norm_num [u]
      · exact Real.sqrt_pos.mpr (by norm_num)
      · norm_num [u]
    have hAu : A *ᵥ u = Real.sqrt 5 • u := by
      ext i; rw [zeroDiagTridiag_mulVec_apply, Pi.smul_apply, smul_eq_mul]
      fin_cases i
      · simp [u]; ring
      · simp [u]; linarith [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
      · simp [u]
    exact Matrix.perronRoot_eq_of_isIrreducible_mulVec hAirr (by positivity) hu_pos hAu
  refine ⟨A, hAsymm, hAirr, fun i ↦ zeroDiagTridiag_diag _ _ i,
    isSymm_tridiagToeplitzProj hAsymm, ?_, ?_⟩
  · rw [hproj]; exact isIrreducible_symmTridiagToeplitz (by decide) (by norm_num)
  · rw [hT_root, hA_root]
    have hlt_sq : (3 * (Real.sqrt 2 / 2)) ^ 2 < (Real.sqrt 5) ^ 2 := by
      rw [Real.sq_sqrt (by norm_num)]
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    nlinarith [Real.sqrt_nonneg 2, Real.sqrt_nonneg 5]

/-! ### 2. Nonsymmetric tridiagonal Toeplitz Perron vectors, spectrum, and symmetrization -/

/-- Unnormalized positive right Perron eigenvector of `tridiagToeplitz n tSub tSup` with entries
`(tSub / tSup) ^ ((k + 1) / 2) * sin ((k + 1) π / (n + 1))`. -/
noncomputable def nonsymmTridiagRightVec (n : ℕ) (tSub tSup : ℝ) : Fin n → ℝ :=
  fun k ↦ (tSub / tSup) ^ (((k.1 : ℝ) + 1) / 2) *
    Real.sin (((k.1 : ℝ) + 1) * Real.pi / ((n : ℝ) + 1))

theorem nonsymmTridiagRightVec_def (n : ℕ) (tSub tSup : ℝ) :
    nonsymmTridiagRightVec n tSub tSup =
      fun k ↦ (tSub / tSup) ^ (((k.1 : ℝ) + 1) / 2) *
        Real.sin (((k.1 : ℝ) + 1) * Real.pi / ((n : ℝ) + 1)) := rfl

@[simp, grind =]
theorem nonsymmTridiagRightVec_apply (n : ℕ) (tSub tSup : ℝ) (k : Fin n) :
    nonsymmTridiagRightVec n tSub tSup k =
      (tSub / tSup) ^ (((k.1 : ℝ) + 1) / 2) *
        Real.sin (((k.1 : ℝ) + 1) * Real.pi / ((n : ℝ) + 1)) := rfl

/-- Unnormalized positive left Perron eigenvector of `tridiagToeplitz n tSub tSup` with entries
`(tSup / tSub) ^ ((k + 1) / 2) * sin ((k + 1) π / (n + 1))`. -/
noncomputable def nonsymmTridiagLeftVec (n : ℕ) (tSub tSup : ℝ) : Fin n → ℝ :=
  fun k ↦ (tSup / tSub) ^ (((k.1 : ℝ) + 1) / 2) *
    Real.sin (((k.1 : ℝ) + 1) * Real.pi / ((n : ℝ) + 1))

theorem nonsymmTridiagLeftVec_def (n : ℕ) (tSub tSup : ℝ) :
    nonsymmTridiagLeftVec n tSub tSup =
      fun k ↦ (tSup / tSub) ^ (((k.1 : ℝ) + 1) / 2) *
        Real.sin (((k.1 : ℝ) + 1) * Real.pi / ((n : ℝ) + 1)) := rfl

@[simp, grind =]
theorem nonsymmTridiagLeftVec_apply (n : ℕ) (tSub tSup : ℝ) (k : Fin n) :
    nonsymmTridiagLeftVec n tSub tSup k =
      (tSup / tSub) ^ (((k.1 : ℝ) + 1) / 2) *
        Real.sin (((k.1 : ℝ) + 1) * Real.pi / ((n : ℝ) + 1)) := rfl

/-- Symmetry relation `nonsymmTridiagLeftVec n tSub tSup = nonsymmTridiagRightVec n tSup tSub`. -/
theorem nonsymmTridiagLeftVec_eq_rightVec_swap (n : ℕ) (tSub tSup : ℝ) :
    nonsymmTridiagLeftVec n tSub tSup = nonsymmTridiagRightVec n tSup tSub := rfl

/-- Strict positivity of `nonsymmTridiagRightVec` for `0 < tSub` and `0 < tSup`. -/
theorem nonsymmTridiagRightVec_pos {n : ℕ} {tSub tSup : ℝ} (hSub : 0 < tSub) (hSup : 0 < tSup)
    (k : Fin n) : 0 < nonsymmTridiagRightVec n tSub tSup k :=
  mul_pos (Real.rpow_pos_of_pos (div_pos hSub hSup) _) (symmTridiagPerronVec_pos k)

/-- Strict positivity of `nonsymmTridiagLeftVec` for `0 < tSub` and `0 < tSup`. -/
theorem nonsymmTridiagLeftVec_pos {n : ℕ} {tSub tSup : ℝ} (hSub : 0 < tSub) (hSup : 0 < tSup)
    (k : Fin n) : 0 < nonsymmTridiagLeftVec n tSub tSup k :=
  nonsymmTridiagRightVec_pos hSup hSub k

/-- Diagonal similarity symmetrization of `tridiagToeplitz n tSub tSup` for `0 < tSub` and
`0 < tSup`: `D⁻¹ * tridiagToeplitz n tSub tSup * D = symmTridiagToeplitz n (√(tSub * tSup))`
where `D = diagonal (k ↦ (tSub / tSup) ^ ((k + 1) / 2))`. -/
theorem diag_inv_mul_tridiagToeplitz_mul_diag (n : ℕ) {tSub tSup : ℝ}
    (hSub : 0 < tSub) (hSup : 0 < tSup) :
    (Matrix.diagonal (fun k : Fin n ↦ (tSub / tSup) ^ (((k.1 : ℝ) + 1) / 2)))⁻¹ *
        tridiagToeplitz n tSub tSup *
        Matrix.diagonal (fun k : Fin n ↦ (tSub / tSup) ^ (((k.1 : ℝ) + 1) / 2)) =
      symmTridiagToeplitz n (Real.sqrt (tSub * tSup)) := by
  classical
  set r : ℝ := tSub / tSup
  have hr : 0 < r := div_pos hSub hSup
  set d : Fin n → ℝ := fun k ↦ r ^ (((k.1 : ℝ) + 1) / 2)
  have hinv_mul : Matrix.diagonal d * Matrix.diagonal (fun k ↦ (d k)⁻¹) = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij
      have hd_ne : d i ≠ 0 := (Real.rpow_pos_of_pos hr _).ne'
      simp [hd_ne]
    · simp [hij]
  have hinv : (Matrix.diagonal d)⁻¹ = Matrix.diagonal (fun k ↦ (d k)⁻¹) :=
    Matrix.inv_eq_right_inv hinv_mul
  rw [hinv]
  ext i j
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, tridiagToeplitz_apply, symmTridiagToeplitz_apply]
  have hs_pos : 0 < Real.sqrt tSub := Real.sqrt_pos.mpr hSub
  have hp_pos : 0 < Real.sqrt tSup := Real.sqrt_pos.mpr hSup
  have hsq_sub : Real.sqrt tSub * Real.sqrt tSub = tSub := Real.mul_self_sqrt hSub.le
  have hsq_sup : Real.sqrt tSup * Real.sqrt tSup = tSup := Real.mul_self_sqrt hSup.le
  have ht_sup : tSup / Real.sqrt tSup = Real.sqrt tSup := by
    rw [div_eq_iff hp_pos.ne', hsq_sup]
  have ht_sub : tSub / Real.sqrt tSub = Real.sqrt tSub := by
    rw [div_eq_iff hs_pos.ne', hsq_sub]
  by_cases h1 : i.1 + 1 = j.1
  · have hdj : d j = d i * Real.sqrt r := by
      dsimp [d]
      rw [show (j.1 : ℝ) = (i.1 : ℝ) + 1 by exact_mod_cast h1.symm,
        show ((i.1 : ℝ) + 1 + 1) / 2 = ((i.1 : ℝ) + 1) / 2 + 1 / 2 by ring,
        Real.rpow_add hr, Real.sqrt_eq_rpow]
    have hdi_ne : d i ≠ 0 := (Real.rpow_pos_of_pos hr _).ne'
    have hval : (d i)⁻¹ * tSup * d j = Real.sqrt (tSub * tSup) := by
      calc (d i)⁻¹ * tSup * d j
          = ((d i)⁻¹ * d i) * (Real.sqrt tSub * (tSup / Real.sqrt tSup)) := by
              rw [hdj, Real.sqrt_div hSub.le]; ring
        _ = 1 * (Real.sqrt tSub * Real.sqrt tSup) := by
              rw [inv_mul_cancel₀ hdi_ne, ht_sup]
        _ = Real.sqrt (tSub * tSup) := by rw [one_mul, ← Real.sqrt_mul hSub.le tSup]
    simp [h1, hval]
  · by_cases h2 : j.1 + 1 = i.1
    · have hdi : d i = d j * Real.sqrt r := by
        dsimp [d]
        rw [show (i.1 : ℝ) = (j.1 : ℝ) + 1 by exact_mod_cast h2.symm,
          show ((j.1 : ℝ) + 1 + 1) / 2 = ((j.1 : ℝ) + 1) / 2 + 1 / 2 by ring,
          Real.rpow_add hr, Real.sqrt_eq_rpow]
      have hdj_ne : d j ≠ 0 := (Real.rpow_pos_of_pos hr _).ne'
      have hval : (d i)⁻¹ * tSub * d j = Real.sqrt (tSub * tSup) := by
        calc (d i)⁻¹ * tSub * d j
            = ((d j)⁻¹ * d j) * ((tSub / Real.sqrt tSub) * Real.sqrt tSup) := by
                rw [hdi, mul_inv_rev, Real.sqrt_div hSub.le, inv_div]; ring
          _ = 1 * (Real.sqrt tSub * Real.sqrt tSup) := by
                rw [inv_mul_cancel₀ hdj_ne, ht_sub]
          _ = Real.sqrt (tSub * tSup) := by rw [one_mul, ← Real.sqrt_mul hSub.le tSup]
      simp [h1, h2, hval]
    · simp [h1, h2]

private lemma tridiagToeplitz_mul_diag (n : ℕ) {tSub tSup : ℝ} (hSub : 0 < tSub) (hSup : 0 < tSup) :
    tridiagToeplitz n tSub tSup *
        Matrix.diagonal (fun k : Fin n ↦ (tSub / tSup) ^ (((k.1 : ℝ) + 1) / 2)) =
      Matrix.diagonal (fun k : Fin n ↦ (tSub / tSup) ^ (((k.1 : ℝ) + 1) / 2)) *
        symmTridiagToeplitz n (Real.sqrt (tSub * tSup)) := by
  classical
  set d : Fin n → ℝ := fun k ↦ (tSub / tSup) ^ (((k.1 : ℝ) + 1) / 2)
  have hinv_mul : Matrix.diagonal d * Matrix.diagonal (fun k ↦ (d k)⁻¹) = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij
      have hd_ne : d i ≠ 0 := (Real.rpow_pos_of_pos (div_pos hSub hSup) _).ne'
      simp [hd_ne]
    · simp [hij]
  have hmul : Matrix.diagonal d * (Matrix.diagonal d)⁻¹ = 1 := by
    rwa [Matrix.inv_eq_right_inv hinv_mul]
  calc tridiagToeplitz n tSub tSup * Matrix.diagonal d
      = 1 * (tridiagToeplitz n tSub tSup * Matrix.diagonal d) := (Matrix.one_mul _).symm
    _ = Matrix.diagonal d * ((Matrix.diagonal d)⁻¹ * tridiagToeplitz n tSub tSup *
          Matrix.diagonal d) := by rw [← hmul]; simp only [Matrix.mul_assoc]
    _ = Matrix.diagonal d * symmTridiagToeplitz n (Real.sqrt (tSub * tSup)) := by
        rw [diag_inv_mul_tridiagToeplitz_mul_diag n hSub hSup]

/-- Right Perron eigenvector equation for `nonsymmTridiagRightVec n tSub tSup` when
`0 < tSub` and `0 < tSup`. -/
theorem mulVec_nonsymmTridiagRightVec (n : ℕ) {tSub tSup : ℝ}
    (hSub : 0 < tSub) (hSup : 0 < tSup) :
    (tridiagToeplitz n tSub tSup) *ᵥ nonsymmTridiagRightVec n tSub tSup =
      (2 * Real.sqrt (tSub * tSup) * Real.cos (Real.pi / ((n : ℝ) + 1))) •
        nonsymmTridiagRightVec n tSub tSup := by
  classical
  set D := Matrix.diagonal (fun k : Fin n ↦ (tSub / tSup) ^ (((k.1 : ℝ) + 1) / 2))
  have hvec : nonsymmTridiagRightVec n tSub tSup = D *ᵥ symmTridiagPerronVec n := by
    ext k
    simp [D, Matrix.mulVec_diagonal, nonsymmTridiagRightVec_apply, symmTridiagPerronVec_apply]
  rw [hvec, Matrix.mulVec_mulVec, tridiagToeplitz_mul_diag n hSub hSup, ← Matrix.mulVec_mulVec,
    mulVec_symmTridiagPerronVec, Matrix.mulVec_smul]

/-- Left Perron eigenvector equation for `nonsymmTridiagLeftVec n tSub tSup` when
`0 < tSub` and `0 < tSup`. -/
theorem vecMul_nonsymmTridiagLeftVec (n : ℕ) {tSub tSup : ℝ}
    (hSub : 0 < tSub) (hSup : 0 < tSup) :
    nonsymmTridiagLeftVec n tSub tSup ᵥ* tridiagToeplitz n tSub tSup =
      (2 * Real.sqrt (tSub * tSup) * Real.cos (Real.pi / ((n : ℝ) + 1))) •
        nonsymmTridiagLeftVec n tSub tSup := by
  rw [← Matrix.mulVec_transpose, tridiagToeplitz_transpose, nonsymmTridiagLeftVec_eq_rightVec_swap,
    mul_comm tSub tSup]
  exact mulVec_nonsymmTridiagRightVec n hSup hSub

/-- Entrywise cancellation of `(tSup / tSub)` and `(tSub / tSup)` powers in the left-right Perron
inner product: `v ⬝ᵥ u = symmTridiagPerronVec n ⬝ᵥ symmTridiagPerronVec n`. -/
theorem dotProduct_nonsymmTridiagLeftVec_rightVec (n : ℕ) {tSub tSup : ℝ}
    (hSub : 0 < tSub) (hSup : 0 < tSup) :
    nonsymmTridiagLeftVec n tSub tSup ⬝ᵥ nonsymmTridiagRightVec n tSub tSup =
      symmTridiagPerronVec n ⬝ᵥ symmTridiagPerronVec n := by
  rw [dotProduct, dotProduct]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [nonsymmTridiagLeftVec_apply, nonsymmTridiagRightVec_apply, symmTridiagPerronVec_apply]
  set p : ℝ := ((k.1 : ℝ) + 1) / 2
  have hprod : (tSup / tSub) ^ p * (tSub / tSup) ^ p = 1 := by
    rw [← Real.mul_rpow (div_nonneg hSup.le hSub.le) (div_nonneg hSub.le hSup.le)]
    have : tSub ≠ 0 := hSub.ne'; have : tSup ≠ 0 := hSup.ne'
    rw [show (tSup / tSub) * (tSub / tSup) = 1 by field_simp, Real.one_rpow]
  calc ((tSup / tSub) ^ p * Real.sin (((k.1 : ℝ) + 1) * Real.pi / ((n : ℝ) + 1))) *
        ((tSub / tSup) ^ p * Real.sin (((k.1 : ℝ) + 1) * Real.pi / ((n : ℝ) + 1)))
      = ((tSup / tSub) ^ p * (tSub / tSup) ^ p) *
          (Real.sin (((k.1 : ℝ) + 1) * Real.pi / ((n : ℝ) + 1)) *
            Real.sin (((k.1 : ℝ) + 1) * Real.pi / ((n : ℝ) + 1))) := by ring
    _ = _ := by rw [hprod, one_mul]

/-- Unit right Perron eigenvector of `tridiagToeplitz n tSub tSup` for `2 ≤ n`, `0 < tSub`,
`0 < tSup`. -/
theorem perronVec_tridiagToeplitz {n : ℕ} (hn : 2 ≤ n) {tSub tSup : ℝ}
    (hSub : 0 < tSub) (hSup : 0 < tSup) :
    Matrix.perronVec (tridiagToeplitz n tSub tSup) =
      (Real.sqrt (nonsymmTridiagRightVec n tSub tSup ⬝ᵥ
        nonsymmTridiagRightVec n tSub tSup))⁻¹ • nonsymmTridiagRightVec n tSub tSup := by
  have hirr := isIrreducible_tridiagToeplitz hn hSub hSup
  set u := nonsymmTridiagRightVec n tSub tSup
  have _ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hdot_pos : 0 < u ⬝ᵥ u := Finset.sum_pos
    (fun k _ ↦ mul_pos (nonsymmTridiagRightVec_pos hSub hSup k)
      (nonsymmTridiagRightVec_pos hSub hSup k)) Finset.univ_nonempty
  set c := (Real.sqrt (u ⬝ᵥ u))⁻¹
  have hnn : 0 ≤ c • u := fun k ↦
    mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (nonsymmTridiagRightVec_pos hSub hSup k).le
  have hnorm : (c • u) ⬝ᵥ (c • u) = 1 := by
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    have hs_ne : Real.sqrt (u ⬝ᵥ u) ≠ 0 := (Real.sqrt_pos.mpr hdot_pos).ne'
    have hsq : Real.sqrt (u ⬝ᵥ u) ^ 2 = u ⬝ᵥ u := Real.sq_sqrt hdot_pos.le
    dsimp [c]
    field_simp [hs_ne]
    exact hsq.symm
  have heig : tridiagToeplitz n tSub tSup *ᵥ (c • u) =
      (2 * Real.sqrt (tSub * tSup) * Real.cos (Real.pi / ((n : ℝ) + 1))) • (c • u) := by
    rw [Matrix.mulVec_smul, mulVec_nonsymmTridiagRightVec n hSub hSup, smul_comm]
  exact (Matrix.eq_perronVec_of_mulVec_eq_of_nonneg_norm hirr hnn hnorm heig).symm

/-- Unit left Perron eigenvector (`perronVec (tridiagToeplitz n tSub tSup)ᵀ`) for `2 ≤ n`,
`0 < tSub`, `0 < tSup`. -/
theorem perronVec_tridiagToeplitz_transpose {n : ℕ} (hn : 2 ≤ n) {tSub tSup : ℝ}
    (hSub : 0 < tSub) (hSup : 0 < tSup) :
    Matrix.perronVec (tridiagToeplitz n tSub tSup)ᵀ =
      (Real.sqrt (nonsymmTridiagLeftVec n tSub tSup ⬝ᵥ
        nonsymmTridiagLeftVec n tSub tSup))⁻¹ • nonsymmTridiagLeftVec n tSub tSup := by
  rw [tridiagToeplitz_transpose, nonsymmTridiagLeftVec_eq_rightVec_swap]
  exact perronVec_tridiagToeplitz hn hSup hSub

private lemma isLowerTriangular_tridiagToeplitz_zero_sup (n : ℕ) (tSub : ℝ) :
    (tridiagToeplitz n tSub 0).IsLowerTriangular := by
  intro i j hij
  have hij_lt : i.1 < j.1 := hij
  rw [tridiagToeplitz_apply]
  have h2 : j.1 + 1 ≠ i.1 := by omega
  split_ifs <;> simp_all

private lemma perronRoot_eq_zero_of_isLowerTriangular_diag_zero_aux {n : ℕ} (hn : 1 ≤ n)
    {L : Matrix (Fin n) (Fin n) ℝ} (hL : L.IsEntrywiseNonneg) (htri : L.IsLowerTriangular)
    (hdiag : ∀ i, L i i = 0) : Matrix.perronRoot L = 0 := by
  have _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [Matrix.perronRoot_of_isLowerTriangular hL htri]
  refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ (hdiag i).le) ?_
  have hmem := Finset.le_sup' (fun i : Fin n ↦ L i i) (Finset.mem_univ ⟨0, hn⟩)
  rwa [hdiag] at hmem

private lemma cos_pi_div_add_one_nonneg_aux {n : ℕ} (hn : 1 ≤ n) :
    0 ≤ Real.cos (Real.pi / ((n : ℝ) + 1)) := by
  have hpos_arg : 0 ≤ Real.pi / ((n : ℝ) + 1) := by positivity
  refine Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], ?_⟩
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  have hn2 : (2 : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast (by omega : 2 ≤ n + 1)
  nlinarith [Real.pi_pos]

/-- Perron root of the nonnegative tridiagonal Toeplitz matrix `tridiagToeplitz n tSub tSup`:
for `1 ≤ n`, `0 ≤ tSub`, and `0 ≤ tSup`,
`perronRoot (tridiagToeplitz n tSub tSup) = 2 * √(tSub * tSup) * cos (π / (n + 1))`. -/
theorem perronRoot_tridiagToeplitz {n : ℕ} (hn : 1 ≤ n) {tSub tSup : ℝ}
    (hSub : 0 ≤ tSub) (hSup : 0 ≤ tSup) :
    Matrix.perronRoot (tridiagToeplitz n tSub tSup) =
      2 * Real.sqrt (tSub * tSup) * Real.cos (Real.pi / ((n : ℝ) + 1)) := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · have htri : (tridiagToeplitz 1 tSub tSup).IsLowerTriangular := fun i j _ ↦ by
      rw [Subsingleton.elim i j]; simp
    rw [perronRoot_eq_zero_of_isLowerTriangular_diag_zero_aux le_rfl
        (tridiagToeplitz_nonneg hSub hSup) htri (tridiagToeplitz_diag 1 tSub tSup),
      show ((1 : ℕ) : ℝ) + 1 = 2 by norm_num, Real.cos_pi_div_two, mul_zero]
  · rcases eq_or_lt_of_le hSup with rfl | hSup_pos
    · rw [perronRoot_eq_zero_of_isLowerTriangular_diag_zero_aux hn
          (tridiagToeplitz_nonneg hSub le_rfl)
          (isLowerTriangular_tridiagToeplitz_zero_sup n tSub)
          (tridiagToeplitz_diag n tSub 0), mul_zero, Real.sqrt_zero, mul_zero, zero_mul]
    · rcases eq_or_lt_of_le hSub with rfl | hSub_pos
      · rw [← Matrix.perronRoot_transpose, tridiagToeplitz_transpose,
          perronRoot_eq_zero_of_isLowerTriangular_diag_zero_aux hn
            (tridiagToeplitz_nonneg hSup le_rfl)
            (isLowerTriangular_tridiagToeplitz_zero_sup n tSup)
            (tridiagToeplitz_diag n tSup 0), zero_mul, Real.sqrt_zero, mul_zero, zero_mul]
      · have _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
        have hcos_nn := cos_pi_div_add_one_nonneg_aux hn
        exact Matrix.perronRoot_eq_of_isIrreducible_mulVec
          (isIrreducible_tridiagToeplitz hn2 hSub_pos hSup_pos) (by positivity)
          (nonsymmTridiagRightVec_pos hSub_pos hSup_pos)
          (mulVec_nonsymmTridiagRightVec n hSub_pos hSup_pos)

/-- Characteristic polynomial of `tridiagToeplitz n tSub tSup` for `0 ≤ tSub` and `0 ≤ tSup`. -/
theorem charpoly_tridiagToeplitz (n : ℕ) {tSub tSup : ℝ} (hSub : 0 ≤ tSub) (hSup : 0 ≤ tSup) :
    (tridiagToeplitz n tSub tSup).charpoly =
      ∏ j : Fin n,
        (Polynomial.X - Polynomial.C
          (2 * Real.sqrt (tSub * tSup) *
            Real.cos (((j.1 : ℝ) + 1) * Real.pi / ((n : ℝ) + 1)))) := by
  classical
  rw [← charpoly_symmTridiagToeplitz n (Real.sqrt (tSub * tSup))]
  have hzero_symm : symmTridiagToeplitz n 0 = 0 := by ext i j; simp [symmTridiagToeplitz_apply]
  rcases eq_or_lt_of_le hSup with rfl | hSup_pos
  · have hUT : (tridiagToeplitz n tSub 0)ᵀ.IsUpperTriangular := by
      intro i j hij
      rw [Matrix.transpose_apply]
      exact isLowerTriangular_tridiagToeplitz_zero_sup n tSub hij
    rw [← Matrix.charpoly_transpose, Matrix.charpoly_of_isUpperTriangular _ hUT, mul_zero,
      Real.sqrt_zero, hzero_symm]; simp
  · rcases eq_or_lt_of_le hSub with rfl | hSub_pos
    · have hUT : (tridiagToeplitz n 0 tSup).IsUpperTriangular := by
        intro i j hij
        rw [tridiagToeplitz_apply]
        have hij_lt : j.1 < i.1 := hij
        split_ifs <;> first | omega | rfl
      rw [Matrix.charpoly_of_isUpperTriangular _ hUT, zero_mul, Real.sqrt_zero, hzero_symm]; simp
    · set D := Matrix.diagonal (fun k : Fin n ↦ (tSub / tSup) ^ (((k.1 : ℝ) + 1) / 2))
      have hdet : D.det ≠ 0 := by
        rw [Matrix.det_diagonal]
        exact Finset.prod_ne_zero_iff.mpr fun k _ ↦
          (Real.rpow_pos_of_pos (div_pos hSub_pos hSup_pos) _).ne'
      exact Matrix.charpoly_eq_of_mul_eq_mul hdet (tridiagToeplitz_mul_diag n hSub_pos hSup_pos)

/-- Exact complex spectrum of `tridiagToeplitz n tSub tSup` for `0 ≤ tSub` and `0 ≤ tSup`:
all eigenvalues are real and given by `2 √(tSub * tSup) cos ((j + 1) π / (n + 1))`. -/
theorem spectrum_complex_tridiagToeplitz (n : ℕ) {tSub tSup : ℝ}
    (hSub : 0 ≤ tSub) (hSup : 0 ≤ tSup) :
    spectrum ℂ ((tridiagToeplitz n tSub tSup).map Complex.ofReal) =
      {(2 * Real.sqrt (tSub * tSup) *
          Real.cos (((j.1 : ℝ) + 1) * Real.pi / ((n : ℝ) + 1)) : ℂ) | j : Fin n} := by
  classical
  ext z
  have hmap : ((tridiagToeplitz n tSub tSup).map Complex.ofReal).charpoly =
      ((tridiagToeplitz n tSub tSup).charpoly).map Complex.ofRealHom := by
    rw [← Matrix.charpoly_map (tridiagToeplitz n tSub tSup) Complex.ofRealHom]
    rfl
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, hmap, charpoly_tridiagToeplitz n hSub hSup,
    Polynomial.map_prod]
  simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, Complex.ofRealHom_eq_coe,
    Polynomial.IsRoot, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C, Finset.prod_eq_zero_iff, Finset.mem_univ, true_and, sub_eq_zero]
  rw [Set.mem_ofPred_eq]
  exact ⟨fun ⟨j, hj⟩ ↦ ⟨j, by simpa only [Complex.ofReal_mul, Complex.ofReal_ofNat] using hj.symm⟩,
    fun ⟨j, hj⟩ ↦ ⟨j, by simpa only [Complex.ofReal_mul, Complex.ofReal_ofNat] using hj.symm⟩⟩

/-- Every complex eigenvalue of `tridiagToeplitz n tSub tSup` (`0 ≤ tSub, 0 ≤ tSup`) is real and
its negation also belongs to the spectrum (`±` eigenvalue pairing). -/
theorem spectrum_complex_tridiagToeplitz_real_and_neg_paired (n : ℕ) {tSub tSup : ℝ}
    (hSub : 0 ≤ tSub) (hSup : 0 ≤ tSup) {z : ℂ}
    (hz : z ∈ spectrum ℂ ((tridiagToeplitz n tSub tSup).map Complex.ofReal)) :
    z.im = 0 ∧ -z ∈ spectrum ℂ ((tridiagToeplitz n tSub tSup).map Complex.ofReal) := by
  rw [spectrum_complex_tridiagToeplitz n hSub hSup] at hz ⊢
  obtain ⟨j, rfl⟩ := hz
  refine ⟨by norm_cast, ⟨⟨n - 1 - j.1, by omega⟩, ?_⟩⟩
  have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
  have hcast : ((n - 1 - j.1 : ℕ) : ℝ) + 1 = (n : ℝ) - (j.1 : ℝ) := by
    have hreal : ((n - 1 - j.1 : ℕ) : ℝ) + ((j.1 : ℝ) + 1) = (n : ℝ) := by
      exact_mod_cast (by omega : (n - 1 - j.1) + (j.1 + 1) = n)
    linarith
  have hcos : Real.cos ((((n - 1 - j.1 : ℕ) : ℝ) + 1) * Real.pi / ((n : ℝ) + 1)) =
      -Real.cos (((j.1 : ℝ) + 1) * Real.pi / ((n : ℝ) + 1)) := by
    rw [show (((n - 1 - j.1 : ℕ) : ℝ) + 1) * Real.pi / ((n : ℝ) + 1) =
      Real.pi - ((j.1 : ℝ) + 1) * Real.pi / ((n : ℝ) + 1) by rw [hcast]; field_simp; ring,
      Real.cos_pi_sub]
  dsimp; rw [hcos]; push_cast; ring

/-- Symmetrizing `tridiagToeplitz n tSub tSup` yields `symmTridiagToeplitz n ((tSub + tSup) / 2)`.
-/
theorem symmetrized_tridiagToeplitz (n : ℕ) (tSub tSup : ℝ) :
    (1 / 2 : ℝ) • (tridiagToeplitz n tSub tSup + (tridiagToeplitz n tSub tSup)ᵀ) =
      symmTridiagToeplitz n ((tSub + tSup) / 2) := by
  rw [tridiagToeplitz_transpose, tridiagToeplitz_add, tridiagToeplitz_smul, symmTridiagToeplitz_def]
  congr 1 <;> ring

/-- Perron root of the symmetrized tridiagonal Toeplitz matrix `(1 / 2) • (T + Tᵀ)` is governed by
the arithmetic mean `(tSub + tSup) / 2`. -/
theorem perronRoot_symmetrized_tridiagToeplitz {n : ℕ} (hn : 1 ≤ n) {tSub tSup : ℝ}
    (hSub : 0 ≤ tSub) (hSup : 0 ≤ tSup) :
    Matrix.perronRoot
        ((1 / 2 : ℝ) • (tridiagToeplitz n tSub tSup + (tridiagToeplitz n tSub tSup)ᵀ)) =
      2 * ((tSub + tSup) / 2) * Real.cos (Real.pi / ((n : ℝ) + 1)) := by
  rw [symmetrized_tridiagToeplitz, perronRoot_symmTridiagToeplitz hn (by linarith)]

/-- Arithmetic–geometric mean comparison between the Perron root of `tridiagToeplitz n tSub tSup`
and that of its symmetrization `(1 / 2) • (T + Tᵀ)`. -/
theorem perronRoot_tridiagToeplitz_le_symmetrized {n : ℕ} (hn : 1 ≤ n) {tSub tSup : ℝ}
    (hSub : 0 ≤ tSub) (hSup : 0 ≤ tSup) :
    Matrix.perronRoot (tridiagToeplitz n tSub tSup) ≤
      Matrix.perronRoot
        ((1 / 2 : ℝ) • (tridiagToeplitz n tSub tSup + (tridiagToeplitz n tSub tSup)ᵀ)) := by
  rw [perronRoot_tridiagToeplitz hn hSub hSup, perronRoot_symmetrized_tridiagToeplitz hn hSub hSup]
  have hamgm : Real.sqrt (tSub * tSup) ≤ (tSub + tSup) / 2 :=
    Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith [sq_nonneg (tSub - tSup)]⟩
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hamgm zero_le_two)
    (cos_pi_div_add_one_nonneg_aux hn)

/-- Strict arithmetic–geometric mean inequality: when `2 ≤ n` and `tSub ≠ tSup`, symmetrizing
`tridiagToeplitz n tSub tSup` strictly increases the Perron root. -/
theorem perronRoot_tridiagToeplitz_lt_symmetrized {n : ℕ} (hn : 2 ≤ n) {tSub tSup : ℝ}
    (hSub : 0 ≤ tSub) (hSup : 0 ≤ tSup) (hne : tSub ≠ tSup) :
    Matrix.perronRoot (tridiagToeplitz n tSub tSup) <
      Matrix.perronRoot
        ((1 / 2 : ℝ) • (tridiagToeplitz n tSub tSup + (tridiagToeplitz n tSub tSup)ᵀ)) := by
  have hn1 : 1 ≤ n := by omega
  rw [perronRoot_tridiagToeplitz hn1 hSub hSup,
    perronRoot_symmetrized_tridiagToeplitz hn1 hSub hSup]
  have hcos_pos : 0 < Real.cos (Real.pi / ((n : ℝ) + 1)) := by
    have hpos_arg : 0 < Real.pi / ((n : ℝ) + 1) := by positivity
    refine Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], ?_⟩
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    have hn3 : (2 : ℝ) < (n : ℝ) + 1 := by exact_mod_cast (by omega : 2 < n + 1)
    nlinarith [Real.pi_pos]
  have hpos_sum : 0 < (tSub + tSup) / 2 := by
    rcases eq_or_lt_of_le hSub with rfl | h1
    · have : 0 < tSup := lt_of_le_of_ne hSup hne
      linarith
    · linarith
  have hamgm : Real.sqrt (tSub * tSup) < (tSub + tSup) / 2 := by
    rw [Real.sqrt_lt' hpos_sum]
    nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hne)]
  exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hamgm two_pos) hcos_pos

end Papers.arxiv_2103_00247
