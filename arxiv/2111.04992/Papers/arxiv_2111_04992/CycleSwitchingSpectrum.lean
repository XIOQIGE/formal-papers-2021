/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sho Kubota, Sho Suda, Akane Urano,
   "Mutually orthogonal Sudoku Latin squares and their graphs", arXiv:2111.04992,
   https://arxiv.org/abs/2111.04992, DOI: https://doi.org/10.1007/s00373-023-02718-9. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_04992.CycleSwitching

import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Spectrum of Cycle-Switched Sudoku Latin Square Graphs and Non-Isomorphism

This module formalizes the main spectral theorem and non-isomorphism corollary of Section 5
(`\section{Cycle switching for a Sudoku Latin square}`) of `arXiv:2111.04992` (S. Kubota,
S. Suda, and A. Urano, *Mutually orthogonal Sudoku Latin squares and their graphs*):

1. **Rank-2 determinant lemma and `E₂, E₃` eigenspace dichotomy (`main.tex:730-785`)**:
   `det_add_vecMulVec_add_vecMulVec` and `molsProj_cycleSwitchVec_dichotomy`, proving that
   `E₂, E₃` act on `u, v` via one of the two explicit rank-`1` projections (`main.tex:780-783`).
2. **Characteristic polynomial and spectrum under cycle switching (`main.tex:687-702`,
   `788-856`)**: `cycleSwitchQuarticPoly`, `cycleSwitchNewEigenvalues`,
   `charpoly_moslsGraph_blockRowTranspositionSwitch`, and
   `spectrumMultiset_moslsGraph_blockRowTranspositionSwitch`.
3. **Non-cospectrality and non-isomorphism (`main.tex:682-683`)**:
   `spectrumMultiset_moslsGraph_blockRowTranspositionSwitch_ne` and
   `not_isIso_moslsGraph_blockRowTranspositionSwitch`, proving that for all `q, r ≥ 2`, the
   cycle-switched Sudoku graph is never cospectral (hence never isomorphic) to the original graph.

## Main declarations

- `det_add_vecMulVec_add_vecMulVec`: rank-`2` matrix determinant formula
  `det (M + uvᵀ + vuᵀ) = det M * ((1 + vᵀ M⁻¹ u)(1 + uᵀ M⁻¹ v) - (vᵀ M⁻¹ v)(uᵀ M⁻¹ u))`.
- `molsProj_cycleSwitchVec_dichotomy`: dichotomy (`(i)` or `(ii)`, `main.tex:780-783`) for the
  action of `molsProj2` and `molsProj3` on `u, v`.
- `cycleSwitchQuarticPoly`, `cycleSwitchNewEigenvalues`: quartic perturbation polynomial `f(t)`
  and its four real roots `Y` (`main.tex:700`, `843-845`).
- `charpoly_moslsGraph_blockRowTranspositionSwitch`,
  `spectrumMultiset_moslsGraph_blockRowTranspositionSwitch`: main spectrum theorem for
  cycle-switched Sudoku Latin squares (`main.tex:687-702`).
- `spectrumMultiset_moslsGraph_blockRowTranspositionSwitch_ne`,
  `not_isIso_moslsGraph_blockRowTranspositionSwitch`: non-cospectrality and non-isomorphism
  corollary (`main.tex:682-683`).

## Source correspondence

Corresponds to `main.tex`, Section 5:
- Eigenspace projections `E₂ u, E₂ v, E₃ u, E₃ v` (`main.tex:730-785`):
  `det_add_vecMulVec_add_vecMulVec`, `molsProj_cycleSwitchVec_dichotomy`.
- Characteristic polynomial `det(A_{L'} + B - t I)` and main theorem (`main.tex:687-702`,
  `788-856`): `cycleSwitchQuarticPoly`, `cycleSwitchNewEigenvalues`,
  `charpoly_moslsGraph_blockRowTranspositionSwitch`,
  `spectrumMultiset_moslsGraph_blockRowTranspositionSwitch`.
- Non-isomorphism corollary (`main.tex:682-683`):
  `spectrumMultiset_moslsGraph_blockRowTranspositionSwitch_ne`,
  `not_isIso_moslsGraph_blockRowTranspositionSwitch`.

## Formalization notes

In `main.tex:782`, the proof prose swaps the signs of `E₂ u` and `E₂ v` when solving
`E₂(u + v) = 0, E₂(u - (r - 1)v) = u - (r - 1)v`; `molsProj_cycleSwitchVec_dichotomy` records
the exact signs `E₂ u = (1/r)(u - (r - 1)v)` and `E₂ v = -(1/r)(u - (r - 1)v)` matching
`main.tex:776, 828-831`.
-/

@[expose] public section

open scoped Kronecker _root_.Matrix Polynomial

namespace Papers.arxiv_2111_04992

open SimpleGraph _root_.Matrix LatinSquare

/-! ### 1. Rank-2 Determinant Lemma and `E₂, E₃` Dichotomy (`main.tex:730-785`) -/

section RankTwoDeterminant

private lemma det_one_add_vecMulVec {V : Type*} [Fintype V] [DecidableEq V] (u v : V → ℝ) :
    (1 + Matrix.vecMulVec u v).det = 1 + v ⬝ᵥ u := by
  have h : Matrix.vecMulVec u v = Matrix.replicateCol Unit u * Matrix.replicateRow Unit v := by
    ext i j; simp [Matrix.vecMulVec_apply, Matrix.mul_apply]
  rw [h, Matrix.det_one_add_replicateCol_mul_replicateRow]

private lemma det_one_add_vecMulVec_add_vecMulVec_of_ne_zero {V : Type*} [Fintype V] [DecidableEq V]
    (a v b u : V → ℝ) (h1 : 1 + v ⬝ᵥ a ≠ 0) :
    (1 + Matrix.vecMulVec a v + Matrix.vecMulVec b u).det =
      (1 + v ⬝ᵥ a) * (1 + u ⬝ᵥ b) - (v ⬝ᵥ b) * (u ⬝ᵥ a) := by
  let A : Matrix V V ℝ := 1 + Matrix.vecMulVec a v
  let Ainv : Matrix V V ℝ := 1 - (1 / (1 + v ⬝ᵥ a)) • Matrix.vecMulVec a v
  have hAAinv : A * Ainv = 1 := by
    ext i j
    simp only [A, Ainv, Matrix.mul_sub, Matrix.add_mul, Matrix.one_mul, Matrix.mul_one,
      Matrix.mul_smul, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    have hvv : (Matrix.vecMulVec a v * Matrix.vecMulVec a v) i j =
        (v ⬝ᵥ a) * Matrix.vecMulVec a v i j := by
      simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, dotProduct]
      calc ∑ k : V, a i * v k * (a k * v j)
          = (∑ k : V, v k * a k) * (a i * v j) := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ ↦ by ring
        _ = _ := rfl
    rw [hvv]; field_simp [h1]; ring
  have hA_det : A.det = 1 + v ⬝ᵥ a := by
    simpa [A] using det_one_add_vecMulVec a v
  have hfac : A + Matrix.vecMulVec b u = A * (1 + Matrix.vecMulVec (Ainv.mulVec b) u) := by
    calc A + Matrix.vecMulVec b u
        = A + Matrix.vecMulVec ((A * Ainv).mulVec b) u := by rw [hAAinv, Matrix.one_mulVec]
      _ = A + Matrix.vecMulVec (A.mulVec (Ainv.mulVec b)) u := by rw [Matrix.mulVec_mulVec]
      _ = A + A * Matrix.vecMulVec (Ainv.mulVec b) u := by
          congr 1; ext i j
          simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct,
            Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [mul_assoc, ← Finset.sum_mul]
      _ = A * (1 + Matrix.vecMulVec (Ainv.mulVec b) u) := by rw [Matrix.mul_add, Matrix.mul_one]
  have hAinv_b : u ⬝ᵥ Ainv.mulVec b =
      (u ⬝ᵥ b) - ((v ⬝ᵥ b) * (u ⬝ᵥ a)) / (1 + v ⬝ᵥ a) := by
    simp only [Ainv, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul]
    have hdot : u ⬝ᵥ (Matrix.vecMulVec a v).mulVec b = (v ⬝ᵥ b) * (u ⬝ᵥ a) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply]
      calc ∑ i : V, u i * ∑ k : V, a i * v k * b k
          = ∑ i : V, (u i * a i) * ∑ k : V, v k * b k := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ by ring
        _ = (∑ i : V, u i * a i) * (∑ k : V, v k * b k) := by rw [Finset.sum_mul]
        _ = (v ⬝ᵥ b) * (u ⬝ᵥ a) := by
            simp only [dotProduct]; exact mul_comm (∑ i : V, u i * a i) _
    rw [hdot]; ring
  rw [hfac, Matrix.det_mul, hA_det, det_one_add_vecMulVec, hAinv_b]
  field_simp [h1]; ring

private lemma det_one_add_vecMulVec_add_vecMulVec {V : Type*} [Fintype V] [DecidableEq V]
    (a v b u : V → ℝ) :
    (1 + Matrix.vecMulVec a v + Matrix.vecMulVec b u).det =
      (1 + v ⬝ᵥ a) * (1 + u ⬝ᵥ b) - (v ⬝ᵥ b) * (u ⬝ᵥ a) := by
  by_cases h1 : 1 + v ⬝ᵥ a = 0
  · have hpoly : ∀ t : ℝ, t ≠ 1 →
        (1 + Matrix.vecMulVec (t • a) v + Matrix.vecMulVec b u).det =
          (1 + v ⬝ᵥ (t • a)) * (1 + u ⬝ᵥ b) - (v ⬝ᵥ b) * (u ⬝ᵥ (t • a)) := by
      intro t ht
      have hne : 1 + v ⬝ᵥ (t • a) ≠ 0 := by
        rw [dotProduct_smul, smul_eq_mul]
        have hva : v ⬝ᵥ a = -1 := by linarith
        rw [hva]; intro h; apply ht; linarith
      exact det_one_add_vecMulVec_add_vecMulVec_of_ne_zero (t • a) v b u hne
    have hcontL : Continuous (fun t : ℝ ↦
        (1 + Matrix.vecMulVec (t • a) v + Matrix.vecMulVec b u).det) := by
      refine Continuous.matrix_det (continuous_matrix fun i j ↦ ?_)
      simp only [Matrix.add_apply, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
      fun_prop
    have hcontR : Continuous (fun t : ℝ ↦
        (1 + v ⬝ᵥ (t • a)) * (1 + u ⬝ᵥ b) - (v ⬝ᵥ b) * (u ⬝ᵥ (t • a))) := by
      simp only [dotProduct_smul, smul_eq_mul]
      fun_prop
    have hlim : Filter.Tendsto (fun t : ℝ ↦ t) (nhdsWithin 1 {(1 : ℝ)}ᶜ) (nhds 1) :=
      tendsto_nhdsWithin_of_tendsto_nhds Filter.tendsto_id
    have hev : (fun t : ℝ ↦ (1 + Matrix.vecMulVec (t • a) v + Matrix.vecMulVec b u).det) =ᶠ[
        nhdsWithin 1 {(1 : ℝ)}ᶜ]
        (fun t : ℝ ↦ (1 + v ⬝ᵥ (t • a)) * (1 + u ⬝ᵥ b) - (v ⬝ᵥ b) * (u ⬝ᵥ (t • a))) :=
      Filter.eventually_of_mem self_mem_nhdsWithin fun t ht ↦ hpoly t ht
    have heq1 := tendsto_nhds_unique
      ((hcontL.continuousAt.tendsto.comp hlim).congr' hev)
      (hcontR.continuousAt.tendsto.comp hlim)
    simpa only [one_smul] using heq1
  · exact det_one_add_vecMulVec_add_vecMulVec_of_ne_zero a v b u h1

/-- **Rank-2 Matrix Determinant Lemma**: for any invertible matrix `M : Matrix V V ℝ` and vectors
`u, v : V → ℝ`,
`det (M + uvᵀ + vuᵀ) = det M * ((1 + vᵀ M⁻¹ u)(1 + uᵀ M⁻¹ v) - (vᵀ M⁻¹ v)(uᵀ M⁻¹ u))`. -/
theorem det_add_vecMulVec_add_vecMulVec {V : Type*} [Fintype V] [DecidableEq V]
    {M : Matrix V V ℝ} (hM : IsUnit M) (u v : V → ℝ) :
    (M + Matrix.vecMulVec u v + Matrix.vecMulVec v u).det =
      M.det * ((1 + v ⬝ᵥ M⁻¹.mulVec u) * (1 + u ⬝ᵥ M⁻¹.mulVec v) -
        (v ⬝ᵥ M⁻¹.mulVec v) * (u ⬝ᵥ M⁻¹.mulVec u)) := by
  have hmul_inv_vec : ∀ w : V → ℝ, M.mulVec (M⁻¹.mulVec w) = w := fun w ↦ by
    rw [Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det M).mp hM), Matrix.one_mulVec]
  have hfac : M + Matrix.vecMulVec u v + Matrix.vecMulVec v u =
      M * (1 + Matrix.vecMulVec (M⁻¹.mulVec u) v + Matrix.vecMulVec (M⁻¹.mulVec v) u) := by
    calc M + Matrix.vecMulVec u v + Matrix.vecMulVec v u
        = M + Matrix.vecMulVec (M.mulVec (M⁻¹.mulVec u)) v +
            Matrix.vecMulVec (M.mulVec (M⁻¹.mulVec v)) u := by
          rw [hmul_inv_vec, hmul_inv_vec]
      _ = M + M * Matrix.vecMulVec (M⁻¹.mulVec u) v + M * Matrix.vecMulVec (M⁻¹.mulVec v) u := by
          congr 1
          · congr 1; ext i j
            simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct,
              Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [mul_assoc, ← Finset.sum_mul]
          · ext i j
            simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct,
              Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [mul_assoc, ← Finset.sum_mul]
      _ = M * (1 + Matrix.vecMulVec (M⁻¹.mulVec u) v + Matrix.vecMulVec (M⁻¹.mulVec v) u) := by
          rw [Matrix.mul_add, Matrix.mul_add, Matrix.mul_one]
  rw [hfac, Matrix.det_mul, det_one_add_vecMulVec_add_vecMulVec]

private lemma inv_sub_scalar_smul_one_of_idempotents {V κ : Type*} [Fintype V] [DecidableEq V]
    [Fintype κ] [DecidableEq κ] (P : κ → Matrix V V ℝ)
    (hMul : ∀ i j, P i * P j = if i = j then P i else 0) (hSum : ∑ i, P i = 1)
    (c : κ → ℝ) {t : ℝ} (ht : ∀ i, c i - t ≠ 0) :
    IsUnit (∑ i, c i • P i - t • (1 : Matrix V V ℝ)) ∧
      (∑ i, c i • P i - t • (1 : Matrix V V ℝ))⁻¹ =
        ∑ i, (1 / (c i - t)) • P i := by
  let M := ∑ i, c i • P i - t • (1 : Matrix V V ℝ)
  let N := ∑ i, (1 / (c i - t)) • P i
  have hMN : M * N = 1 := by
    have hM_eq : M = ∑ i, (c i - t) • P i := by
      dsimp only [M]
      rw [← hSum, Finset.smul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ (sub_smul (c i) t (P i)).symm
    rw [hM_eq]
    simp only [N, Finset.sum_mul, Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      one_div]
    simp_rw [hMul]
    have hrow : ∀ i : κ,
        (∑ j : κ, ((c i - t)⁻¹ * (c j - t)) • if j = i then P j else 0) = P i := fun i ↦ by
      rw [Finset.sum_eq_single i]
      · simp only [↓reduceIte]
        rw [inv_mul_cancel₀ (ht i), one_smul]
      · intro j _ hij; simp [hij]
      · intro h; exact absurd (Finset.mem_univ i) h
    rw [Finset.sum_congr rfl fun i _ ↦ hrow i]
    exact hSum
  have hNM : N * M = 1 := mul_eq_one_comm.mp hMN
  have hu : IsUnit M := ⟨⟨M, N, hMN, hNM⟩, rfl⟩
  exact ⟨hu, Matrix.inv_eq_right_inv hMN⟩

private lemma mulVec_eq_zero_of_isSymm_idemp_dotProduct {V : Type*} [Fintype V]
    {E : Matrix V V ℝ} (hSymm : E.IsSymm) (hIdemp : E * E = E) (w : V → ℝ)
    (hdot : w ⬝ᵥ E.mulVec w = 0) : E.mulVec w = 0 := by
  have hsq : ∑ x : V, (E.mulVec w x) ^ 2 = 0 := by
    have h1 : ∑ x : V, (E.mulVec w x) ^ 2 = w ⬝ᵥ (Eᵀ * E).mulVec w := by
      calc ∑ x : V, (E.mulVec w x) ^ 2
          = (E.mulVec w) ⬝ᵥ (E.mulVec w) := by simp only [dotProduct, sq]
        _ = (w ᵥ* Eᵀ) ⬝ᵥ (E.mulVec w) := by
            rw [← Matrix.mulVec_transpose, Matrix.transpose_transpose]
        _ = w ⬝ᵥ Eᵀ.mulVec (E.mulVec w) := (Matrix.dotProduct_mulVec w Eᵀ (E.mulVec w)).symm
        _ = w ⬝ᵥ (Eᵀ * E).mulVec w := by rw [Matrix.mulVec_mulVec]
    rw [h1, hSymm.eq, hIdemp, hdot]
  rw [Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦ sq_nonneg _] at hsq
  funext x
  exact sq_eq_zero_iff.mp (hsq x (Finset.mem_univ x))

/-- **Eigenspace projection dichotomy** (`main.tex:780-783`): for a block-permutational Sudoku
Latin square `L` of type `(q, r)` (`2 ≤ q, 2 ≤ r`), the spectral projections `E₂ = molsProj2` and
`E₃ = molsProj3` of `A_L` satisfy either Case `(i)` or Case `(ii)` on `u, v`. -/
theorem molsProj_cycleSwitchVec_dichotomy {q r : ℕ} (hq : 2 ≤ q) (hr : 2 ≤ r)
    {L : LatinSquare (Fin (q * r))} (hSud : IsSudoku L (q := q) (r := r))
    (hBP : IsBlockPermutational L (q := q) (r := r)) {k₁ k₂ : Fin (q * r)} (hk_ne : k₁ ≠ k₂)
    (hk_col : SameFirstBlockCol L k₁ k₂) :
    let u := cycleSwitchVecU L k₁ k₂
    let v := cycleSwitchVecV L k₁ k₂
    let E₂ := molsProj2 (fun _ : Fin 1 ↦ L)
    let E₃ := molsProj3 (fun _ : Fin 1 ↦ L)
    (E₂.mulVec u = (((r : ℝ) - 1) / (r : ℝ)) • (u - v) ∧
     E₂.mulVec v = (-(1 : ℝ) / (r : ℝ)) • (u - v) ∧
     E₃.mulVec u = ((1 : ℝ) / (r : ℝ)) • (u + ((r : ℝ) - 1) • v) ∧
     E₃.mulVec v = ((1 : ℝ) / (r : ℝ)) • (u + ((r : ℝ) - 1) • v)) ∨
    (E₂.mulVec u = ((1 : ℝ) / (r : ℝ)) • (u - ((r : ℝ) - 1) • v) ∧
     E₂.mulVec v = (-(1 : ℝ) / (r : ℝ)) • (u - ((r : ℝ) - 1) • v) ∧
     E₃.mulVec u = (((r : ℝ) - 1) / (r : ℝ)) • (u + v) ∧
     E₃.mulVec v = ((1 : ℝ) / (r : ℝ)) • (u + v)) := by
  intro u v E₂ E₃
  have hq0 : 0 < q := by omega
  have hr0 : 0 < r := by omega
  have : NeZero q := ⟨hq0.ne'⟩
  have : NeZero r := ⟨hr0.ne'⟩
  have : Nonempty (Fin (q * r)) := ⟨⟨0, Nat.mul_pos hq0 hr0⟩⟩
  have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq0.ne'
  have hr_ne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr0.ne'
  have hr1_ne : (r : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by omega : r ≠ 1))
  have hqr_gt1 : 1 < q * r := by nlinarith
  let L₁ : Fin 1 → LatinSquare (Fin (q * r)) := fun _ ↦ L
  let L' := blockRowTranspositionSwitch L hSud hBP k₁ k₂ hk_col
  let L₁' : Fin 1 → LatinSquare (Fin (q * r)) := fun _ ↦ L'
  have hL_orth : AreMutuallyOrthogonal L₁ := fun i j hij ↦ by
    fin_cases i; fin_cases j; exact absurd rfl hij
  have hL'_orth : AreMutuallyOrthogonal L₁' := fun i j hij ↦ by
    fin_cases i; fin_cases j; exact absurd rfl hij
  have hchar_eq : (molsAdjMatrixFinset L₁' Finset.univ).charpoly =
      (molsAdjMatrixFinset L₁ Finset.univ).charpoly := by
    have hsrg1 := isSRGWith_molsGraph hL'_orth
    have hsrg2 := isSRGWith_molsGraph hL_orth
    simp only [Fintype.card_fin] at hsrg1 hsrg2
    have hqr_ge4 : 4 ≤ q * r := by nlinarith
    have hkn : (1 + 2) * (q * r - 1) + 1 < (q * r) ^ 2 := by
      zify [show 1 ≤ q * r by omega]; nlinarith
    have ht1 := hsrg1.hasThreeEigenvalues (by omega : 0 < 1 * (1 + 1) + 4) hkn
    have ht2 := hsrg2.hasThreeEigenvalues (by omega : 0 < 1 * (1 + 1) + 4) hkn
    have hm_pos : (molsGraph L₁' Finset.univ).eigenvalueMultiplicity
        (srgEigPos ((1 + 2) * (q * r - 1)) (q * r - 2 + 1 * (1 + 1)) ((1 + 1) * (1 + 2))) =
        (molsGraph L₁ Finset.univ).eigenvalueMultiplicity
        (srgEigPos ((1 + 2) * (q * r - 1)) (q * r - 2 + 1 * (1 + 1)) ((1 + 1) * (1 + 2))) :=
      Nat.cast_injective (R := ℝ)
        ((hsrg1.eigenvalueMultiplicity_srgEigPos_eq (by omega) hkn).trans
          (hsrg2.eigenvalueMultiplicity_srgEigPos_eq (by omega) hkn).symm)
    have hm_neg : (molsGraph L₁' Finset.univ).eigenvalueMultiplicity
        (srgEigNeg ((1 + 2) * (q * r - 1)) (q * r - 2 + 1 * (1 + 1)) ((1 + 1) * (1 + 2))) =
        (molsGraph L₁ Finset.univ).eigenvalueMultiplicity
        (srgEigNeg ((1 + 2) * (q * r - 1)) (q * r - 2 + 1 * (1 + 1)) ((1 + 1) * (1 + 2))) :=
      Nat.cast_injective (R := ℝ)
        ((hsrg1.eigenvalueMultiplicity_srgEigNeg_eq (by omega) hkn).trans
          (hsrg2.eigenvalueMultiplicity_srgEigNeg_eq (by omega) hkn).symm)
    change ((molsGraph L₁' Finset.univ).adjMatrix ℝ).charpoly =
      ((molsGraph L₁ Finset.univ).adjMatrix ℝ).charpoly
    rw [ht1.charpoly_eq, ht2.charpoly_eq, hm_pos, hm_neg]
  let E : Fin 3 → Matrix (Fin (q * r) × Fin (q * r)) (Fin (q * r) × Fin (q * r)) ℝ :=
    ![molsProj1 (Fin (q * r)), E₂, E₃]
  let θ : Fin 3 → ℝ :=
    ![3 * ((q : ℝ) * (r : ℝ) - 1), (q : ℝ) * (r : ℝ) - 3, -3]
  have hE_mul : ∀ i j, E i * E j = if i = j then E i else 0 := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp only [E, Matrix.cons_val_zero, Matrix.cons_val_one,
      ↓reduceIte, Fin.zero_eta, Fin.mk_one, Fin.reduceEq]
    exacts [molsProj1_mul_self _, molsProj1_mul_molsProj2 hL_orth, molsProj1_mul_molsProj3 hL_orth,
      molsProj2_mul_molsProj1 hL_orth, molsProj2_mul_self hL_orth, molsProj2_mul_molsProj3 hL_orth,
      molsProj3_mul_molsProj1 hL_orth, molsProj3_mul_molsProj2 hL_orth, molsProj3_mul_self hL_orth]
  have hE_sum : ∑ i : Fin 3, E i = 1 := by
    rw [Fin.sum_univ_three]; exact molsProj1_add_molsProj2_add_molsProj3 L₁
  have hA_decomp : ∑ i : Fin 3, θ i • E i = molsAdjMatrixFinset L₁ Finset.univ := by
    rw [Fin.sum_univ_three, ← molsAdjMatrix_def]
    have hs := spectral_decomp_molsAdjMatrix L₁
    simp only [Fintype.card_fin, Nat.cast_one, Nat.cast_mul] at hs
    convert hs using 2 <;> simp [θ, E, E₂, E₃] <;> module
  let nR : ℝ := (q : ℝ) * (r : ℝ)
  let a₁₁ := v ⬝ᵥ E₂.mulVec u
  let a₁₂ := v ⬝ᵥ E₂.mulVec v
  let a₂₁ := u ⬝ᵥ E₂.mulVec u
  have hE2_symm : u ⬝ᵥ E₂.mulVec v = a₁₁ := by
    have hs : E₂ᵀ = E₂ := transpose_molsProj2 L₁
    calc u ⬝ᵥ E₂.mulVec v
        = (u ᵥ* E₂) ⬝ᵥ v := Matrix.dotProduct_mulVec u E₂ v
      _ = E₂ᵀ.mulVec u ⬝ᵥ v := by rw [Matrix.mulVec_transpose]
      _ = v ⬝ᵥ E₂ᵀ.mulVec u := dotProduct_comm _ _
      _ = a₁₁ := by rw [hs]
  have hE1u : (molsProj1 (Fin (q * r))).mulVec u = 0 :=
    molsProj1_mulVec_cycleSwitchVecU hq0 hr0 hSud hk_ne
  have hE1v : (molsProj1 (Fin (q * r))).mulVec v = 0 :=
    molsProj1_mulVec_cycleSwitchVecV hq0 hr0 hSud hk_ne
  have hE3u_vec : E₃.mulVec u = u - E₂.mulVec u := by
    have h1 := congrArg (fun M ↦ M.mulVec u) (molsProj1_add_molsProj2_add_molsProj3 L₁)
    simp only [Matrix.add_mulVec, Matrix.one_mulVec, hE1u, zero_add] at h1
    exact eq_sub_of_add_eq' h1
  have hE3v_vec : E₃.mulVec v = v - E₂.mulVec v := by
    have h1 := congrArg (fun M ↦ M.mulVec v) (molsProj1_add_molsProj2_add_molsProj3 L₁)
    simp only [Matrix.add_mulVec, Matrix.one_mulVec, hE1v, zero_add] at h1
    exact eq_sub_of_add_eq' h1
  have hE3_vu : v ⬝ᵥ E₃.mulVec u = -a₁₁ := by
    rw [hE3u_vec, dotProduct_sub, dotProduct_comm, dotProduct_cycleSwitchVecU_cycleSwitchVecV,
      zero_sub]
  have hE3_uv : u ⬝ᵥ E₃.mulVec v = -a₁₁ := by
    rw [hE3v_vec, dotProduct_sub, dotProduct_cycleSwitchVecU_cycleSwitchVecV, hE2_symm, zero_sub]
  have hE3_vv : v ⬝ᵥ E₃.mulVec v = 2 * (q : ℝ) - a₁₂ := by
    rw [hE3v_vec, dotProduct_sub, dotProduct_cycleSwitchVecV hq0 hr0 hSud hk_ne]
  have hE3_uu : u ⬝ᵥ E₃.mulVec u = 2 * (q : ℝ) * ((r : ℝ) - 1) - a₂₁ := by
    rw [hE3u_vec, dotProduct_sub, dotProduct_cycleSwitchVecU hq0 hr0 hSud hk_ne]
  let c₂ : ℝ := -2 * nR * a₁₁ - 4 * (q : ℝ) ^ 2 * ((r : ℝ) - 1)
  let c₁ : ℝ := 2 * nR * (nR - 6) * a₁₁ + 8 * (q : ℝ) ^ 2 * ((r : ℝ) - 1) * (nR - 3) -
    2 * (q : ℝ) * nR * a₂₁ - 2 * (q : ℝ) * ((r : ℝ) - 1) * nR * a₁₂
  let c₀ : ℝ := (-nR * a₁₁) * (2 * (9 - 3 * nR) + (-nR * a₁₁)) -
    (2 * (q : ℝ) * (nR - 3) - nR * a₁₂) * (2 * (q : ℝ) * ((r : ℝ) - 1) * (nR - 3) - nR * a₂₁)
  let P : ℝ[X] :=
    Polynomial.C c₂ * Polynomial.X ^ 2 + Polynomial.C c₁ * Polynomial.X + Polynomial.C c₀
  have hP_eval : ∀ t : ℝ, θ 0 + 1 < t → P.eval t = 0 := by
    intro t ht
    have hti : ∀ i : Fin 3, θ i - t ≠ 0 := fun i ↦ by
      dsimp only [θ] at ht ⊢
      fin_cases i <;> norm_num at ht ⊢ <;> nlinarith
    obtain ⟨hu, hinv⟩ := inv_sub_scalar_smul_one_of_idempotents E hE_mul hE_sum θ hti
    rw [hA_decomp] at hu hinv
    let M := molsAdjMatrixFinset L₁ Finset.univ - t • (1 : Matrix (Fin (q * r) × Fin (q * r)) _ ℝ)
    have hsub : molsAdjMatrixFinset L₁' Finset.univ - t • (1 : Matrix _ _ ℝ) =
        M + Matrix.vecMulVec u v + Matrix.vecMulVec v u := by
      have hd := molsAdjMatrixFinset_blockRowTranspositionSwitch_sub L hSud hBP hk_ne hk_col
      dsimp only at hd
      dsimp only [M]
      calc molsAdjMatrixFinset L₁' Finset.univ - t • 1
          = (molsAdjMatrixFinset L₁ Finset.univ - t • 1) +
              (molsAdjMatrixFinset L₁' Finset.univ - molsAdjMatrixFinset L₁ Finset.univ) := by abel
        _ = (molsAdjMatrixFinset L₁ Finset.univ - t • 1) +
              Matrix.vecMulVec u v + Matrix.vecMulVec v u := by rw [hd]; abel
    have hneg_det : ∀ B : Matrix (Fin (q * r) × Fin (q * r)) (Fin (q * r) × Fin (q * r)) ℝ,
        B.charpoly.eval t =
          (-1 : ℝ) ^ Fintype.card (Fin (q * r) × Fin (q * r)) * (B - t • 1).det := by
      intro B
      rw [Matrix.eval_charpoly,
        show Matrix.scalar (Fin (q * r) × Fin (q * r)) t - B = -(B - t • 1) by
          ext i j; simp [Matrix.scalar_apply, Matrix.one_apply, Matrix.diagonal_apply],
        Matrix.det_neg]
    have hdet_eq : (M + Matrix.vecMulVec u v + Matrix.vecMulVec v u).det = M.det := by
      rw [← hsub]
      have hc := congrArg (Polynomial.eval t) hchar_eq
      rw [hneg_det, hneg_det] at hc
      have hsign : ((-1 : ℝ) ^ Fintype.card (Fin (q * r) × Fin (q * r))) ≠ 0 := by positivity
      exact mul_left_cancel₀ hsign hc
    rw [det_add_vecMulVec_add_vecMulVec hu u v] at hdet_eq
    have hMdet_ne : M.det ≠ 0 := (Matrix.isUnit_iff_isUnit_det M).mp hu |>.ne_zero
    have hquad : (1 + v ⬝ᵥ M⁻¹.mulVec u) * (1 + u ⬝ᵥ M⁻¹.mulVec v) -
        (v ⬝ᵥ M⁻¹.mulVec v) * (u ⬝ᵥ M⁻¹.mulVec u) = 1 :=
      mul_left_cancel₀ hMdet_ne (hdet_eq.trans (mul_one M.det).symm)
    have hMinv : ∀ (x y : Fin (q * r) × Fin (q * r) → ℝ),
        (molsProj1 (Fin (q * r))).mulVec y = 0 →
        x ⬝ᵥ M⁻¹.mulVec y =
          (1 / (θ 1 - t)) * (x ⬝ᵥ E₂.mulVec y) + (1 / (θ 2 - t)) * (x ⬝ᵥ E₃.mulVec y) := by
      intro x y hy0
      change x ⬝ᵥ (molsAdjMatrixFinset L₁ Finset.univ - t • 1)⁻¹.mulVec y = _
      rw [hinv, Fin.sum_univ_three]
      simp only [E, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
        smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, hy0, dotProduct_zero, mul_zero, zero_add]
    rw [hMinv v u hE1u, hMinv u v hE1v, hMinv v v hE1v, hMinv u u hE1u,
      hE2_symm, hE3_vu, hE3_uv, hE3_vv, hE3_uu] at hquad
    have hθ1 : θ 1 - t = nR - 3 - t := by dsimp only [θ, nR]; norm_num
    have hθ2 : θ 2 - t = -3 - t := by dsimp only [θ]; norm_num
    have ht1' : nR - 3 - t ≠ 0 := hθ1 ▸ hti 1
    have ht2' : -3 - t ≠ 0 := hθ2 ▸ hti 2
    rw [hθ1, hθ2] at hquad
    have hcleared : ((nR - 3 - t) * (-3 - t)) ^ 2 *
        (((1 + ((1 / (nR - 3 - t)) * a₁₁ + (1 / (-3 - t)) * (-a₁₁))) *
          (1 + ((1 / (nR - 3 - t)) * a₁₁ + (1 / (-3 - t)) * (-a₁₁))) -
          ((1 / (nR - 3 - t)) * a₁₂ + (1 / (-3 - t)) * (2 * (q : ℝ) - a₁₂)) *
          ((1 / (nR - 3 - t)) * a₂₁ + (1 / (-3 - t)) * (2 * (q : ℝ) * ((r : ℝ) - 1) - a₂₁))) - 1) =
        0 := by
      rw [hquad, sub_self, mul_zero]
    have hident : P.eval t = ((nR - 3 - t) * (-3 - t)) ^ 2 *
        (((1 + ((1 / (nR - 3 - t)) * a₁₁ + (1 / (-3 - t)) * (-a₁₁))) *
          (1 + ((1 / (nR - 3 - t)) * a₁₁ + (1 / (-3 - t)) * (-a₁₁))) -
          ((1 / (nR - 3 - t)) * a₁₂ + (1 / (-3 - t)) * (2 * (q : ℝ) - a₁₂)) *
          ((1 / (nR - 3 - t)) * a₂₁ +
            (1 / (-3 - t)) * (2 * (q : ℝ) * ((r : ℝ) - 1) - a₂₁))) - 1) := by
      simp only [P, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, c₂, c₁, c₀]
      field_simp [ht1', ht2']
      ring
    exact hident.trans hcleared
  have hP_zero : P = 0 := by
    by_contra hne
    have hsub_roots : Set.Ioi (θ 0 + 1) ⊆ {t : ℝ | t ∈ P.roots} := fun t ht ↦ by
      rw [Set.mem_ofPred_eq, Polynomial.mem_roots hne, Polynomial.IsRoot]
      exact hP_eval t ht
    exact Set.Ioi_infinite (θ 0 + 1) (P.roots.finite_toSet.subset hsub_roots)
  have hc2 : c₂ = 0 := by
    have h := congrArg (fun Q : ℝ[X] ↦ Q.coeff 2) hP_zero; simpa [P] using h
  have hc1 : c₁ = 0 := by
    have h := congrArg (fun Q : ℝ[X] ↦ Q.coeff 1) hP_zero; simpa [P] using h
  have hc0 : c₀ = 0 := by
    have h := congrArg (fun Q : ℝ[X] ↦ Q.coeff 0) hP_zero; simpa [P] using h
  have ha11 : a₁₁ = -2 * (q : ℝ) * ((r : ℝ) - 1) / (r : ℝ) := by
    have h1 : (q : ℝ) * (r : ℝ) * (r : ℝ) *
        (a₁₁ - (-2 * (q : ℝ) * ((r : ℝ) - 1) / (r : ℝ))) = 0 := by
      have hid : 2 * ((q : ℝ) * (r : ℝ) * (r : ℝ) *
          (a₁₁ - (-2 * (q : ℝ) * ((r : ℝ) - 1) / (r : ℝ)))) = -(r : ℝ) * c₂ := by
        dsimp only [c₂, nR]; field_simp [hr_ne]; ring
      rw [hc2, mul_zero] at hid
      exact mul_left_cancel₀ (by norm_num : (2 : ℝ) ≠ 0) (hid.trans (mul_zero 2).symm)
    rcases mul_eq_zero.mp h1 with hqrr | hdiff
    · exfalso; exact mul_ne_zero (mul_ne_zero hq_ne hr_ne) hr_ne hqrr
    · exact sub_eq_zero.mp hdiff
  have ha21 : a₂₁ = ((r : ℝ) - 1) * (2 * (q : ℝ) - a₁₂) := by
    have h1 : 2 * (q : ℝ) * nR * (((r : ℝ) - 1) * (2 * (q : ℝ) - a₁₂) - a₂₁) = 0 := by
      have hid : 2 * (q : ℝ) * nR * (((r : ℝ) - 1) * (2 * (q : ℝ) - a₁₂) - a₂₁) = c₁ := by
        dsimp only [c₁, nR]; rw [ha11]; field_simp [hr_ne]; ring
      rwa [hc1] at hid
    rcases mul_eq_zero.mp h1 with hqn | hdiff
    · exfalso
      have hn_ne : nR ≠ 0 := mul_ne_zero hq_ne hr_ne
      exact mul_ne_zero (mul_ne_zero (by norm_num) hq_ne) hn_ne hqn
    · exact (sub_eq_zero.mp hdiff).symm
  have hquad_a12 :
      (a₁₂ - 2 * (q : ℝ) / (r : ℝ)) * (a₁₂ - 2 * (q : ℝ) * ((r : ℝ) - 1) / (r : ℝ)) = 0 := by
    have h1 : nR ^ 2 * ((r : ℝ) - 1) *
        ((a₁₂ - 2 * (q : ℝ) / (r : ℝ)) * (a₁₂ - 2 * (q : ℝ) * ((r : ℝ) - 1) / (r : ℝ))) = 0 := by
      have hid : nR ^ 2 * ((r : ℝ) - 1) *
          ((a₁₂ - 2 * (q : ℝ) / (r : ℝ)) * (a₁₂ - 2 * (q : ℝ) * ((r : ℝ) - 1) / (r : ℝ))) = c₀ := by
        dsimp only [c₀, nR]; rw [ha11, ha21]; field_simp [hr_ne]; ring
      rwa [hc0] at hid
    rcases mul_eq_zero.mp h1 with hnr | hprod
    · exfalso
      have hn_ne : nR ≠ 0 := mul_ne_zero hq_ne hr_ne
      exact mul_ne_zero (pow_ne_zero 2 hn_ne) hr1_ne hnr
    · exact hprod
  have hE2_symm_mat : E₂.IsSymm := transpose_molsProj2 L₁
  have hE3_symm_mat : E₃.IsSymm := transpose_molsProj3 L₁
  have hE2_idemp : E₂ * E₂ = E₂ := molsProj2_mul_self hL_orth
  have hE3_idemp : E₃ * E₃ = E₃ := molsProj3_mul_self hL_orth
  rcases mul_eq_zero.mp hquad_a12 with hcase1 | hcase2
  · left
    have ha12 : a₁₂ = 2 * (q : ℝ) / (r : ℝ) := sub_eq_zero.mp hcase1
    have ha21' : a₂₁ = 2 * (q : ℝ) * ((r : ℝ) - 1) ^ 2 / (r : ℝ) := by
      rw [ha21, ha12]; field_simp [hr_ne]
    have ha11_v : v ⬝ᵥ E₂.mulVec u = -2 * (q : ℝ) * ((r : ℝ) - 1) / (r : ℝ) := ha11
    have ha12_v : v ⬝ᵥ E₂.mulVec v = 2 * (q : ℝ) / (r : ℝ) := ha12
    have ha21_v : u ⬝ᵥ E₂.mulVec u = 2 * (q : ℝ) * ((r : ℝ) - 1) ^ 2 / (r : ℝ) := ha21'
    have hE3_umv : E₃.mulVec (u - v) = 0 := by
      refine mulVec_eq_zero_of_isSymm_idemp_dotProduct hE3_symm_mat hE3_idemp (u - v) ?_
      rw [Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct, sub_dotProduct,
        hE3_uu, hE3_uv, hE3_vu, hE3_vv, ha11, ha12, ha21']
      field_simp [hr_ne]; ring
    have hE2_uprv : E₂.mulVec (u + ((r : ℝ) - 1) • v) = 0 := by
      refine mulVec_eq_zero_of_isSymm_idemp_dotProduct hE2_symm_mat hE2_idemp _ ?_
      simp only [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct,
        dotProduct_smul, smul_dotProduct, smul_eq_mul, hE2_symm, ha11, ha11_v, ha12_v, ha21_v]
      field_simp [hr_ne]; ring
    have hE3_u_eq_v : E₃.mulVec u = E₃.mulVec v :=
      sub_eq_zero.mp (by simpa [Matrix.mulVec_sub] using hE3_umv)
    have hE3v : E₃.mulVec v = ((1 : ℝ) / (r : ℝ)) • (u + ((r : ℝ) - 1) • v) := by
      have h1 : E₃.mulVec (u + ((r : ℝ) - 1) • v) = u + ((r : ℝ) - 1) • v := by
        have hs := congrArg (fun M ↦ M.mulVec (u + ((r : ℝ) - 1) • v))
          (molsProj1_add_molsProj2_add_molsProj3 L₁)
        have hE1_comb : (molsProj1 (Fin (q * r))).mulVec (u + ((r : ℝ) - 1) • v) = 0 := by
          rw [Matrix.mulVec_add, Matrix.mulVec_smul, hE1u, hE1v, smul_zero, add_zero]
        simp only [Matrix.add_mulVec, Matrix.one_mulVec, hE1_comb, zero_add] at hs
        dsimp only [E₂, E₃] at hs ⊢
        rw [hE2_uprv, zero_add] at hs
        exact hs
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, hE3_u_eq_v] at h1
      have h2 : E₃.mulVec v + ((r : ℝ) - 1) • E₃.mulVec v = (r : ℝ) • E₃.mulVec v := by
        ext x; dsimp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      rw [h2] at h1
      calc E₃.mulVec v = ((1 : ℝ) / (r : ℝ)) • ((r : ℝ) • E₃.mulVec v) := by
            rw [smul_smul, one_div_mul_cancel hr_ne, one_smul]
        _ = ((1 : ℝ) / (r : ℝ)) • (u + ((r : ℝ) - 1) • v) := by rw [h1]
    have hE3u : E₃.mulVec u = ((1 : ℝ) / (r : ℝ)) • (u + ((r : ℝ) - 1) • v) := hE3_u_eq_v.trans hE3v
    refine ⟨?_, ?_, hE3u, hE3v⟩
    · ext x
      have h1 := congrFun hE3u_vec x; have h2 := congrFun hE3u x
      dsimp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul] at h1 h2 ⊢
      calc (E₂.mulVec u) x = u x - (E₃.mulVec u) x := by linarith
        _ = u x - (1 / (r : ℝ)) * (u x + ((r : ℝ) - 1) * v x) := by rw [h2]
        _ = (((r : ℝ) - 1) / (r : ℝ)) * (u x - v x) := by field_simp [hr_ne]; ring
    · ext x
      have h1 := congrFun hE3v_vec x; have h2 := congrFun hE3v x
      dsimp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul] at h1 h2 ⊢
      calc (E₂.mulVec v) x = v x - (E₃.mulVec v) x := by linarith
        _ = v x - (1 / (r : ℝ)) * (u x + ((r : ℝ) - 1) * v x) := by rw [h2]
        _ = (-(1 : ℝ) / (r : ℝ)) * (u x - v x) := by field_simp [hr_ne]; ring
  · right
    have ha12 : a₁₂ = 2 * (q : ℝ) * ((r : ℝ) - 1) / (r : ℝ) := sub_eq_zero.mp hcase2
    have ha21' : a₂₁ = 2 * (q : ℝ) * ((r : ℝ) - 1) / (r : ℝ) := by
      rw [ha21, ha12]; field_simp [hr_ne]; ring
    have ha11_v : v ⬝ᵥ E₂.mulVec u = -2 * (q : ℝ) * ((r : ℝ) - 1) / (r : ℝ) := ha11
    have ha12_v : v ⬝ᵥ E₂.mulVec v = 2 * (q : ℝ) * ((r : ℝ) - 1) / (r : ℝ) := ha12
    have ha21_v : u ⬝ᵥ E₂.mulVec u = 2 * (q : ℝ) * ((r : ℝ) - 1) / (r : ℝ) := ha21'
    have hE2_upv : E₂.mulVec (u + v) = 0 := by
      refine mulVec_eq_zero_of_isSymm_idemp_dotProduct hE2_symm_mat hE2_idemp (u + v) ?_
      rw [Matrix.mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct,
        hE2_symm, ha11, ha11_v, ha12_v, ha21_v]
      field_simp [hr_ne]; ring
    have hE3_umrv : E₃.mulVec (u - ((r : ℝ) - 1) • v) = 0 := by
      refine mulVec_eq_zero_of_isSymm_idemp_dotProduct hE3_symm_mat hE3_idemp _ ?_
      simp only [Matrix.mulVec_sub, Matrix.mulVec_smul, dotProduct_sub, sub_dotProduct,
        dotProduct_smul, smul_dotProduct, smul_eq_mul, hE3_uu, hE3_uv, hE3_vu, hE3_vv,
        ha11, ha12, ha21']
      field_simp [hr_ne]; ring
    have hE2_u_eq_neg_v : E₂.mulVec u = -E₂.mulVec v :=
      eq_neg_of_add_eq_zero_left (by simpa [Matrix.mulVec_add] using hE2_upv)
    have hE2v : E₂.mulVec v = (-(1 : ℝ) / (r : ℝ)) • (u - ((r : ℝ) - 1) • v) := by
      have h1 : E₂.mulVec (u - ((r : ℝ) - 1) • v) = u - ((r : ℝ) - 1) • v := by
        have hs := congrArg (fun M ↦ M.mulVec (u - ((r : ℝ) - 1) • v))
          (molsProj1_add_molsProj2_add_molsProj3 L₁)
        have hE1_comb : (molsProj1 (Fin (q * r))).mulVec (u - ((r : ℝ) - 1) • v) = 0 := by
          rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hE1u, hE1v, smul_zero, sub_zero]
        simp only [Matrix.add_mulVec, Matrix.one_mulVec, hE1_comb, zero_add] at hs
        dsimp only [E₂, E₃] at hs ⊢
        rw [hE3_umrv, add_zero] at hs
        exact hs
      rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hE2_u_eq_neg_v] at h1
      ext x
      have hx := congrFun h1 x
      dsimp only [Pi.neg_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at hx ⊢
      have hx' : (r : ℝ) * (E₂.mulVec v) x = -(u x - ((r : ℝ) - 1) * v x) := by linarith
      calc (E₂.mulVec v) x = ((r : ℝ) * (E₂.mulVec v) x) / (r : ℝ) := by
            rw [mul_div_cancel_left₀ _ hr_ne]
        _ = (-(u x - ((r : ℝ) - 1) * v x)) / (r : ℝ) := by rw [hx']
        _ = (-(1 : ℝ) / (r : ℝ)) * (u x - ((r : ℝ) - 1) * v x) := by ring
    have hE2u : E₂.mulVec u = ((1 : ℝ) / (r : ℝ)) • (u - ((r : ℝ) - 1) • v) := by
      ext x
      have hx1 := congrFun hE2_u_eq_neg_v x; have hx2 := congrFun hE2v x
      dsimp only [Pi.neg_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at hx1 hx2 ⊢
      rw [hx1, hx2]; ring
    refine ⟨hE2u, hE2v, ?_, ?_⟩
    · ext x
      have h1 := congrFun hE3u_vec x; have h2 := congrFun hE2u x
      dsimp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul] at h1 h2 ⊢
      calc (E₃.mulVec u) x = u x - (E₂.mulVec u) x := h1
        _ = u x - ((1 : ℝ) / (r : ℝ)) * (u x - ((r : ℝ) - 1) * v x) := by rw [h2]
        _ = (((r : ℝ) - 1) / (r : ℝ)) * (u x + v x) := by field_simp [hr_ne]; ring
    · ext x
      have h1 := congrFun hE3v_vec x; have h2 := congrFun hE2v x
      dsimp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul] at h1 h2 ⊢
      calc (E₃.mulVec v) x = v x - (E₂.mulVec v) x := h1
        _ = v x - (-(1 : ℝ) / (r : ℝ)) * (u x - ((r : ℝ) - 1) * v x) := by rw [h2]
        _ = ((1 : ℝ) / (r : ℝ)) * (u x + v x) := by field_simp [hr_ne]; ring

end RankTwoDeterminant

/-! ### 2. Characteristic Polynomial and Spectrum of `G_{L'}` (`main.tex:687-702`, `788-856`) -/

section CycleSwitchingSpectrum

/-- Quartic perturbation polynomial `f(t)` (`main.tex:843-845`). -/
noncomputable def cycleSwitchQuarticPoly (q r : ℕ) : ℝ[X] :=
  let qR : ℝ := q
  let rR : ℝ := r
  Polynomial.X ^ 4 +
  Polynomial.C (-2 * qR * rR + 2 * rR + 8) * Polynomial.X ^ 3 +
  Polynomial.C (qR ^ 2 * rR ^ 2 - 3 * qR * rR ^ 2 - 12 * qR * rR +
    rR ^ 2 + 12 * rR + 24) * Polynomial.X ^ 2 +
  Polynomial.C (qR ^ 2 * rR ^ 3 + 4 * qR ^ 2 * rR ^ 2 - qR * rR ^ 3 - 12 * qR * rR ^ 2 -
    24 * qR * rR + 4 * rR ^ 2 + 24 * rR + 32) * Polynomial.X +
  Polynomial.C (2 * qR ^ 2 * rR ^ 3 + 8 * qR ^ 2 * rR ^ 2 - 8 * qR ^ 2 * rR + 4 * qR ^ 2 -
    2 * qR * rR ^ 3 - 12 * qR * rR ^ 2 - 16 * qR * rR + 4 * rR ^ 2 + 16 * rR + 16)

/-- The four replacement eigenvalues `Y` (`main.tex:700`):
`((q - 1)r - 4 ± √((q² + 1)r² ± 2q(r - 2)√(r² + 4r - 4))) / 2`. -/
noncomputable def cycleSwitchNewEigenvalues (q r : ℕ) : Multiset ℝ :=
  let qR : ℝ := q
  let rR : ℝ := r
  let d₀ := Real.sqrt (rR ^ 2 + 4 * rR - 4)
  let dPos := Real.sqrt ((qR ^ 2 + 1) * rR ^ 2 + 2 * qR * (rR - 2) * d₀)
  let dNeg := Real.sqrt ((qR ^ 2 + 1) * rR ^ 2 - 2 * qR * (rR - 2) * d₀)
  {((qR - 1) * rR - 4 + dPos) / 2, ((qR - 1) * rR - 4 - dPos) / 2,
   ((qR - 1) * rR - 4 + dNeg) / 2, ((qR - 1) * rR - 4 - dNeg) / 2}

/-- Definitional expansion of `cycleSwitchNewEigenvalues`. -/
theorem cycleSwitchNewEigenvalues_def (q r : ℕ) :
    cycleSwitchNewEigenvalues q r =
      let qR : ℝ := q
      let rR : ℝ := r
      let d₀ := Real.sqrt (rR ^ 2 + 4 * rR - 4)
      let dPos := Real.sqrt ((qR ^ 2 + 1) * rR ^ 2 + 2 * qR * (rR - 2) * d₀)
      let dNeg := Real.sqrt ((qR ^ 2 + 1) * rR ^ 2 - 2 * qR * (rR - 2) * d₀)
      {((qR - 1) * rR - 4 + dPos) / 2, ((qR - 1) * rR - 4 - dPos) / 2,
       ((qR - 1) * rR - 4 + dNeg) / 2, ((qR - 1) * rR - 4 - dNeg) / 2} :=
  rfl

private lemma cycleSwitchNewEigenvalues_radicands_pos {q r : ℕ} (hq : 2 ≤ q) (hr : 2 ≤ r) :
    let qR : ℝ := q
    let rR : ℝ := r
    let d₀ := Real.sqrt (rR ^ 2 + 4 * rR - 4)
    0 < rR ^ 2 + 4 * rR - 4 ∧
    0 < (qR ^ 2 + 1) * rR ^ 2 + 2 * qR * (rR - 2) * d₀ ∧
    0 < (qR ^ 2 + 1) * rR ^ 2 - 2 * qR * (rR - 2) * d₀ := by
  intro qR rR d₀
  have hqR : (2 : ℝ) ≤ qR := Nat.ofNat_le_cast.mpr hq
  have hrR : (2 : ℝ) ≤ rR := Nat.ofNat_le_cast.mpr hr
  have hr1_pos : 0 < rR - 1 := by linarith
  have h0 : 0 < rR ^ 2 + 4 * rR - 4 := by nlinarith
  have hd₀_nonneg : 0 ≤ d₀ := Real.sqrt_nonneg _
  have hd₀_sq : d₀ ^ 2 = rR ^ 2 + 4 * rR - 4 := Real.sq_sqrt h0.le
  have hpos : 0 < (qR ^ 2 + 1) * rR ^ 2 + 2 * qR * (rR - 2) * d₀ := by
    have h1 : 0 < (qR ^ 2 + 1) * rR ^ 2 := by positivity
    have h2 : 0 ≤ 2 * qR * (rR - 2) * d₀ := by positivity
    linarith
  have hneg : 0 < (qR ^ 2 + 1) * rR ^ 2 - 2 * qR * (rR - 2) * d₀ := by
    have hdiff : ((qR ^ 2 + 1) * rR ^ 2) ^ 2 - (2 * qR * (rR - 2) * d₀) ^ 2 > 0 := by
      calc ((qR ^ 2 + 1) * rR ^ 2) ^ 2 - (2 * qR * (rR - 2) * d₀) ^ 2
          = ((qR ^ 2 + 1) * rR ^ 2) ^ 2 - 4 * qR ^ 2 * (rR - 2) ^ 2 * d₀ ^ 2 := by ring
        _ = ((qR ^ 2 + 1) * rR ^ 2) ^ 2 - 4 * qR ^ 2 * (rR - 2) ^ 2 * (rR ^ 2 + 4 * rR - 4) := by
            rw [hd₀_sq]
        _ = (qR ^ 2 - 1) ^ 2 * rR ^ 4 + 64 * qR ^ 2 * (rR - 1) ^ 2 := by ring
        _ > 0 := by positivity
    nlinarith
  exact ⟨h0, hpos, hneg⟩

/-- Factorization of `cycleSwitchQuarticPoly q r` over `ℝ[X]` into the four linear factors
corresponding to `cycleSwitchNewEigenvalues q r` (`main.tex:852-855`). -/
theorem cycleSwitchQuarticPoly_eq_prod {q r : ℕ} (hq : 2 ≤ q) (hr : 2 ≤ r) :
    cycleSwitchQuarticPoly q r =
      ((cycleSwitchNewEigenvalues q r).map fun y ↦ Polynomial.X - Polynomial.C y).prod := by
  obtain ⟨h0, hpos, hneg⟩ := cycleSwitchNewEigenvalues_radicands_pos hq hr
  let qR : ℝ := q
  let rR : ℝ := r
  let d₀ := Real.sqrt (rR ^ 2 + 4 * rR - 4)
  let dPos := Real.sqrt ((qR ^ 2 + 1) * rR ^ 2 + 2 * qR * (rR - 2) * d₀)
  let dNeg := Real.sqrt ((qR ^ 2 + 1) * rR ^ 2 - 2 * qR * (rR - 2) * d₀)
  have hd₀_sq : d₀ ^ 2 = rR ^ 2 + 4 * rR - 4 := Real.sq_sqrt h0.le
  have hdPos_sq : dPos ^ 2 = (qR ^ 2 + 1) * rR ^ 2 + 2 * qR * (rR - 2) * d₀ := Real.sq_sqrt hpos.le
  have hdNeg_sq : dNeg ^ 2 = (qR ^ 2 + 1) * rR ^ 2 - 2 * qR * (rR - 2) * d₀ := Real.sq_sqrt hneg.le
  have hprod_eval : ∀ t : ℝ,
      (((cycleSwitchNewEigenvalues q r).map fun y ↦ Polynomial.X - Polynomial.C y).prod).eval t =
        (cycleSwitchQuarticPoly q r).eval t := by
    intro t
    simp only [cycleSwitchNewEigenvalues, Multiset.insert_eq_cons, Multiset.map_cons,
      Multiset.map_singleton, Multiset.prod_cons, Multiset.prod_singleton, Polynomial.eval_mul,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, cycleSwitchQuarticPoly,
      Polynomial.eval_add, Polynomial.eval_pow]
    change (t - ((qR - 1) * rR - 4 + dPos) / 2) *
        ((t - ((qR - 1) * rR - 4 - dPos) / 2) *
          ((t - ((qR - 1) * rR - 4 + dNeg) / 2) *
            (t - ((qR - 1) * rR - 4 - dNeg) / 2))) = _
    have hq1 : (t - ((qR - 1) * rR - 4 + dPos) / 2) * (t - ((qR - 1) * rR - 4 - dPos) / 2) =
        (t - ((qR - 1) * rR - 4) / 2) ^ 2 - dPos ^ 2 / 4 := by ring
    have hq2 : (t - ((qR - 1) * rR - 4 + dNeg) / 2) * (t - ((qR - 1) * rR - 4 - dNeg) / 2) =
        (t - ((qR - 1) * rR - 4) / 2) ^ 2 - dNeg ^ 2 / 4 := by ring
    rw [← mul_assoc, hq1, hq2, hdPos_sq, hdNeg_sq]
    have hexpand : ((t - ((qR - 1) * rR - 4) / 2) ^ 2 -
        ((qR ^ 2 + 1) * rR ^ 2 + 2 * qR * (rR - 2) * d₀) / 4) *
        ((t - ((qR - 1) * rR - 4) / 2) ^ 2 -
        ((qR ^ 2 + 1) * rR ^ 2 - 2 * qR * (rR - 2) * d₀) / 4) =
        ((t - ((qR - 1) * rR - 4) / 2) ^ 2 - (qR ^ 2 + 1) * rR ^ 2 / 4) ^ 2 -
        (qR * (rR - 2)) ^ 2 / 4 * d₀ ^ 2 := by ring
    rw [hexpand, hd₀_sq]; ring
  exact (Polynomial.funext hprod_eval).symm

private lemma commute_molsAdjMatrixFinset_moslsBProj {q r : ℕ}
    {L : LatinSquare (Fin (q * r))} (hSud : IsSudoku L (q := q) (r := r))
    (hBP : IsBlockPermutational L (q := q) (r := r)) (j : Fin 4) :
    Commute (molsAdjMatrixFinset (fun _ : Fin 1 ↦ L) Finset.univ) (moslsBProj q r j) := by
  let L₁ : Fin 1 → LatinSquare (Fin (q * r)) := fun _ ↦ L
  have hL_orth : AreMutuallyOrthogonal L₁ := fun i k hik ↦ by
    fin_cases i; fin_cases k; exact absurd rfl hik
  rw [molsAdjMatrixFinset_eq_rook_add_sum_symbol hL_orth Finset.univ, Finset.univ_unique,
    Finset.sum_singleton, moslsBProj_def]
  let e := sudokuBlockCoordEquiv q r
  let K := moslsBBlockProj q r j
  have hcomm_lift : ∀ M : Matrix (Fin (q * r) × Fin (q * r)) (Fin (q * r) × Fin (q * r)) ℝ,
      (∀ b₁ b₂ : Fin r × Fin q,
        Commute (Matrix.of fun p₁ p₂ : Fin q × Fin r ↦ M (e (b₁, p₁)) (e (b₂, p₂))) K) →
      Commute M (Matrix.reindex e e ((1 : Matrix (Fin r × Fin q) (Fin r × Fin q) ℝ) ⊗ₖ K)) := by
    intro M hblk
    have hL : ∀ b₁ p₁ b₂ p₂,
        (M * Matrix.reindex e e ((1 : Matrix (Fin r × Fin q) (Fin r × Fin q) ℝ) ⊗ₖ K))
          (e (b₁, p₁)) (e (b₂, p₂)) =
          ∑ p : Fin q × Fin r, M (e (b₁, p₁)) (e (b₂, p)) * K p p₂ := fun b₁ p₁ b₂ p₂ ↦ by
      rw [Matrix.mul_apply, Fintype.sum_equiv e.symm
        (fun x ↦ M (e (b₁, p₁)) x *
          Matrix.reindex e e ((1 : Matrix (Fin r × Fin q) (Fin r × Fin q) ℝ) ⊗ₖ K) x (e (b₂, p₂)))
        (fun bp ↦ M (e (b₁, p₁)) (e bp) *
          ((1 : Matrix (Fin r × Fin q) (Fin r × Fin q) ℝ) ⊗ₖ K) bp (b₂, p₂))
        (fun x ↦ by simp [Matrix.reindex_apply]), Fintype.sum_prod_type]
      rw [Finset.sum_eq_single b₂]
      · simp
      · intro x _ hx; simp [hx]
      · intro h; exact absurd (Finset.mem_univ b₂) h
    have hR : ∀ b₁ p₁ b₂ p₂,
        (Matrix.reindex e e ((1 : Matrix (Fin r × Fin q) (Fin r × Fin q) ℝ) ⊗ₖ K) * M)
          (e (b₁, p₁)) (e (b₂, p₂)) =
          ∑ p : Fin q × Fin r, K p₁ p * M (e (b₁, p)) (e (b₂, p₂)) := fun b₁ p₁ b₂ p₂ ↦ by
      rw [Matrix.mul_apply, Fintype.sum_equiv e.symm
        (fun x ↦ Matrix.reindex e e ((1 : Matrix (Fin r × Fin q) (Fin r × Fin q) ℝ) ⊗ₖ K)
          (e (b₁, p₁)) x * M x (e (b₂, p₂)))
        (fun bp ↦ ((1 : Matrix (Fin r × Fin q) (Fin r × Fin q) ℝ) ⊗ₖ K) (b₁, p₁) bp *
          M (e bp) (e (b₂, p₂)))
        (fun x ↦ by simp [Matrix.reindex_apply]), Fintype.sum_prod_type]
      rw [Finset.sum_eq_single b₁]
      · simp
      · intro x _ hx; simp [hx.symm]
      · intro h; exact absurd (Finset.mem_univ b₁) h
    rw [Commute, SemiconjBy]; ext u v
    rw [← e.apply_symm_apply u, ← e.apply_symm_apply v]
    obtain ⟨b₁, p₁⟩ := e.symm u; obtain ⟨b₂, p₂⟩ := e.symm v
    rw [hL, hR]
    simpa [Matrix.mul_apply] using
      congrArg (fun N : Matrix (Fin q × Fin r) (Fin q × Fin r) ℝ ↦ N p₁ p₂) (hblk b₁ b₂).eq
  have hperm_comm : ∀ {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}, IsPermMatrix P →
      Commute P (allOnesProj n) ∧ Commute P (allOnesPerp n) := by
    intro n P hP
    have hJ : Commute P (allOnesProj n) := by
      rw [allOnesProj_def]; exact hP.commute_allOnes.smul_right _
    exact ⟨hJ, (Commute.one_right P).sub_right hJ⟩
  have hall_comm : ∀ (n : ℕ), Commute (allOnes (Fin n) ℝ) (allOnesProj n) ∧
      Commute (allOnes (Fin n) ℝ) (allOnesPerp n) := by
    intro n
    have hJ : Commute (allOnes (Fin n) ℝ) (allOnesProj n) := by
      rw [allOnesProj_def, Commute, SemiconjBy, Matrix.mul_smul, Matrix.smul_mul]
    exact ⟨hJ, (Commute.one_right _).sub_right hJ⟩
  have hPQ_K : ∀ {P : Matrix (Fin q) (Fin q) ℝ} {Q : Matrix (Fin r) (Fin r) ℝ},
      IsPermMatrix P → IsPermMatrix Q → Commute (P ⊗ₖ Q) K := by
    intro P Q hP hQ
    obtain ⟨hP0, hP1⟩ := hperm_comm hP
    obtain ⟨hQ0, hQ1⟩ := hperm_comm hQ
    dsimp only [K]
    rw [moslsBBlockProj_def]
    fin_cases j <;>
      dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three] <;>
      exact commute_kronecker (by first | exact hP0 | exact hP1)
        (by first | exact hQ0 | exact hQ1)
  refine (hcomm_lift (molsRookAdjMatrix q r) fun b₁ b₂ ↦ ?_).add_left
    (hcomm_lift (molsSymbolOnlyAdjMatrix L) fun b₁ b₂ ↦ ?_)
  · have hB_eq : (Matrix.of fun p₁ p₂ : Fin q × Fin r ↦
          molsRookAdjMatrix q r (e (b₁, p₁)) (e (b₂, p₂))) =
        if b₁ = b₂ then
          (1 : Matrix (Fin q) (Fin q) ℝ) ⊗ₖ (allOnes (Fin r) ℝ - 1) +
            (allOnes (Fin q) ℝ - 1) ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℝ)
        else if b₁.1 = b₂.1 then (1 : Matrix (Fin q) (Fin q) ℝ) ⊗ₖ allOnes (Fin r) ℝ
        else if b₁.2 = b₂.2 then allOnes (Fin q) ℝ ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℝ)
        else 0 := by
      ext ⟨k₁, l₁⟩ ⟨k₂, l₂⟩
      simp only [Matrix.of_apply, molsRookAdjMatrix_apply, e, sudokuBlockCoordEquiv_apply]
      have hrow : sudokuRowEquiv q r (b₁.1, k₁) = sudokuRowEquiv q r (b₂.1, k₂) ↔
          b₁.1 = b₂.1 ∧ k₁ = k₂ := by
        rw [(sudokuRowEquiv q r).injective.eq_iff, Prod.ext_iff]
      have hcol : sudokuColEquiv q r (b₁.2, l₁) = sudokuColEquiv q r (b₂.2, l₂) ↔
          b₁.2 = b₂.2 ∧ l₁ = l₂ := by
        rw [(sudokuColEquiv q r).injective.eq_iff, Prod.ext_iff]
      have hne : (sudokuRowEquiv q r (b₁.1, k₁), sudokuColEquiv q r (b₁.2, l₁)) ≠
            (sudokuRowEquiv q r (b₂.1, k₂), sudokuColEquiv q r (b₂.2, l₂)) ↔
          b₁ ≠ b₂ ∨ k₁ ≠ k₂ ∨ l₁ ≠ l₂ := by
        rw [ne_eq, Prod.ext_iff, hrow, hcol, ne_eq, Prod.ext_iff]; tauto
      by_cases hb : b₁ = b₂
      · subst hb; by_cases hk : k₁ = k₂ <;> by_cases hl : l₁ = l₂ <;> simp [hne, hrow, hcol, hk, hl]
      · by_cases hb1 : b₁.1 = b₂.1
        · have hb2 : b₁.2 ≠ b₂.2 := fun h ↦ hb (Prod.ext hb1 h)
          by_cases hk : k₁ = k₂ <;> simp [hb, hb1, hb2, hk]
        · by_cases hb2 : b₁.2 = b₂.2
          · by_cases hl : l₁ = l₂ <;> simp [hb, hb1, hb2, hl]
          · simp [hb, hb1, hb2, hrow, hcol]
    rw [hB_eq]
    obtain ⟨h1q0, h1q1⟩ := hperm_comm (isPermMatrix_one (α := Fin q) (R := ℝ))
    obtain ⟨h1r0, h1r1⟩ := hperm_comm (isPermMatrix_one (α := Fin r) (R := ℝ))
    obtain ⟨hJq0, hJq1⟩ := hall_comm q
    obtain ⟨hJr0, hJr1⟩ := hall_comm r
    have hJq'_0 : Commute (allOnes (Fin q) ℝ - 1) (allOnesProj q) := hJq0.sub_left h1q0
    have hJq'_1 : Commute (allOnes (Fin q) ℝ - 1) (allOnesPerp q) := hJq1.sub_left h1q1
    have hJr'_0 : Commute (allOnes (Fin r) ℝ - 1) (allOnesProj r) := hJr0.sub_left h1r0
    have hJr'_1 : Commute (allOnes (Fin r) ℝ - 1) (allOnesPerp r) := hJr1.sub_left h1r1
    dsimp only [K]
    rw [moslsBBlockProj_def]
    split_ifs
    · fin_cases j <;>
        dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.cons_val_three] <;>
        exact (commute_kronecker (by first | exact h1q0 | exact h1q1)
          (by first | exact hJr'_0 | exact hJr'_1)).add_left
          (commute_kronecker (by first | exact hJq'_0 | exact hJq'_1)
            (by first | exact h1r0 | exact h1r1))
    · fin_cases j <;>
        dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.cons_val_three] <;>
        exact commute_kronecker (by first | exact h1q0 | exact h1q1)
          (by first | exact hJr0 | exact hJr1)
    · fin_cases j <;>
        dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.cons_val_three] <;>
        exact commute_kronecker (by first | exact hJq0 | exact hJq1)
          (by first | exact h1r0 | exact h1r1)
    · exact Commute.zero_left _
  · have hS_eq : (Matrix.of fun p₁ p₂ : Fin q × Fin r ↦
          molsSymbolOnlyAdjMatrix L (e (b₁, p₁)) (e (b₂, p₂))) =
        if b₁ = b₂ then 0
        else blockComparisonMatrix (sudokuBlock L b₁.1 b₁.2) (sudokuBlock L b₂.1 b₂.2) := by
      ext ⟨k₁, l₁⟩ ⟨k₂, l₂⟩
      simp only [Matrix.of_apply, molsSymbolOnlyAdjMatrix_apply, e, sudokuBlockCoordEquiv_apply]
      have hrow : sudokuRowEquiv q r (b₁.1, k₁) = sudokuRowEquiv q r (b₂.1, k₂) ↔
          b₁.1 = b₂.1 ∧ k₁ = k₂ := by
        rw [(sudokuRowEquiv q r).injective.eq_iff, Prod.ext_iff]
      have hcol : sudokuColEquiv q r (b₁.2, l₁) = sudokuColEquiv q r (b₂.2, l₂) ↔
          b₁.2 = b₂.2 ∧ l₁ = l₂ := by
        rw [(sudokuColEquiv q r).injective.eq_iff, Prod.ext_iff]
      by_cases hb : b₁ = b₂
      · subst hb; simp only [↓reduceIte, Matrix.zero_apply]
        split_ifs with h
        · exfalso
          have hblk_eq :
              Function.uncurry (sudokuBlock L b₁.1 b₁.2) (k₁, l₁) =
              Function.uncurry (sudokuBlock L b₁.1 b₁.2) (k₂, l₂) := h.2.2
          have hinj := (hSud b₁.1 b₁.2).injective hblk_eq
          exact h.1 (hrow.mpr ⟨rfl, (Prod.ext_iff.mp hinj).1⟩)
        · rfl
      · simp only [hb, ↓reduceIte, blockComparisonMatrix_apply, sudokuBlock_apply]
        by_cases he : L (sudokuRowEquiv q r (b₁.1, k₁)) (sudokuColEquiv q r (b₁.2, l₁)) =
            L (sudokuRowEquiv q r (b₂.1, k₂)) (sudokuColEquiv q r (b₂.2, l₂))
        · have hr : sudokuRowEquiv q r (b₁.1, k₁) ≠ sudokuRowEquiv q r (b₂.1, k₂) := fun hr ↦
            hb (Prod.ext (hrow.mp hr).1 (hcol.mp (L.row_injective _ (hr ▸ he))).1)
          have hc : sudokuColEquiv q r (b₁.2, l₁) ≠ sudokuColEquiv q r (b₂.2, l₂) := fun hc ↦
            hb (Prod.ext (hrow.mp (L.col_injective _ (hc ▸ he))).1 (hcol.mp hc).1)
          simp [he, hr, hc]
        · simp [he]
    rw [hS_eq]
    by_cases hb : b₁ = b₂
    · simp [hb]
    · obtain ⟨σ, τ, hblk⟩ :=
        ((isBlockPermutational_iff_exists_perm (q := q) (r := r) L).mp hBP) b₁.1 b₂.1 b₁.2 b₂.2
      have hPQ : blockComparisonMatrix (sudokuBlock L b₁.1 b₁.2) (sudokuBlock L b₂.1 b₂.2) =
          σ.permMatrix ℝ ⊗ₖ τ.permMatrix ℝ := by
        ext ⟨k₁, l₁⟩ ⟨k₂, l₂⟩
        simp only [blockComparisonMatrix_apply, hblk k₁ l₁, Matrix.kroneckerMap_apply,
          PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq]
        have hiff : sudokuBlock L b₂.1 b₂.2 (σ k₁) (τ l₁) = sudokuBlock L b₂.1 b₂.2 k₂ l₂ ↔
            σ k₁ = k₂ ∧ τ l₁ = l₂ := by
          rw [← Prod.mk.injEq,
            ← (hSud b₂.1 b₂.2).injective.eq_iff
              (f := Function.uncurry (sudokuBlock L b₂.1 b₂.2))]
          rfl
        simp only [hiff]
        by_cases hk : σ k₁ = k₂ <;> by_cases hl : τ l₁ = l₂ <;> simp [hk, hl]
      simp only [hb, ↓reduceIte, hPQ]
      exact hPQ_K (isPermMatrix_permMatrix σ) (isPermMatrix_permMatrix τ)

private lemma cycleSwitch_schur_ratio_left (qR rR t : ℝ) (hr_ne : rR ≠ 0)
    (hden1 : qR * rR - 2 - t ≠ 0) (hden2 : qR * rR - rR - 2 - t ≠ 0)
    (hden3 : -2 - t ≠ 0) (hden4 : -rR - 2 - t ≠ 0) :
    let uF2u := 2 * qR * (rR - 1) ^ 2 / rR
    let vF2v := 2 * qR * (rR - 1) / rR
    let uF4u := 2 * qR * (rR - 1) / rR
    let vF4v := 2 * qR / rR
    let m11 := (1 / (qR * rR - 2 - t)) * ((-1 / rR) * uF2u) +
      (1 / (qR * rR - rR - 2 - t)) * ((-1 / rR) * uF4u) +
      (1 / (-2 - t)) * ((1 / rR) * uF2u) + (1 / (-rR - 2 - t)) * ((1 / rR) * uF4u)
    let m22 := (1 / (qR * rR - 2 - t)) * (((rR - 1) / rR) * (-vF2v)) +
      (1 / (qR * rR - rR - 2 - t)) * (((rR - 1) / rR) * (-vF4v)) +
      (1 / (-2 - t)) * ((1 / rR) * ((rR - 1) * vF2v)) +
      (1 / (-rR - 2 - t)) * ((1 / rR) * ((rR - 1) * vF4v))
    let m12 := (1 / (qR * rR - 2 - t)) * ((-1 / rR) * (-vF2v)) +
      (1 / (qR * rR - rR - 2 - t)) * ((-1 / rR) * (-vF4v)) +
      (1 / (-2 - t)) * ((1 / rR) * ((rR - 1) * vF2v)) +
      (1 / (-rR - 2 - t)) * ((1 / rR) * ((rR - 1) * vF4v))
    let m21 := (1 / (qR * rR - 2 - t)) * (((rR - 1) / rR) * uF2u) +
      (1 / (qR * rR - rR - 2 - t)) * (((rR - 1) / rR) * uF4u) +
      (1 / (-2 - t)) * ((1 / rR) * uF2u) + (1 / (-rR - 2 - t)) * ((1 / rR) * uF4u)
    ((1 + m11) * (1 + m22) - m12 * m21) *
      ((t + 2) * (t + rR + 2) * (t - qR * rR + 2) * (t - qR * rR + rR + 2)) =
    t ^ 4 + (-2 * qR * rR + 2 * rR + 8) * t ^ 3 +
      (qR ^ 2 * rR ^ 2 - 3 * qR * rR ^ 2 - 12 * qR * rR + rR ^ 2 + 12 * rR + 24) * t ^ 2 +
      (qR ^ 2 * rR ^ 3 + 4 * qR ^ 2 * rR ^ 2 - qR * rR ^ 3 - 12 * qR * rR ^ 2 -
        24 * qR * rR + 4 * rR ^ 2 + 24 * rR + 32) * t +
      (2 * qR ^ 2 * rR ^ 3 + 8 * qR ^ 2 * rR ^ 2 - 8 * qR ^ 2 * rR + 4 * qR ^ 2 -
        2 * qR * rR ^ 3 - 12 * qR * rR ^ 2 - 16 * qR * rR + 4 * rR ^ 2 + 16 * rR + 16) := by
  intro uF2u vF2v uF4u vF4v m11 m22 m12 m21
  have hm_eq : m11 = m22 := by dsimp only [m11, m22, uF2u, vF2v, uF4u, vF4v]; field_simp [hr_ne]
  have hm11 : m11 = ((-2 * qR * (rR - 1) ^ 2) / (qR * rR - 2 - t) +
      (-2 * qR * (rR - 1)) / (qR * rR - rR - 2 - t) +
      (2 * qR * (rR - 1) ^ 2) / (-2 - t) + (2 * qR * (rR - 1)) / (-rR - 2 - t)) / rR ^ 2 := by
    dsimp only [m11, uF2u, uF4u]; field_simp [hr_ne]
  have hm12 : m12 = ((2 * qR * (rR - 1)) / (qR * rR - 2 - t) + (2 * qR) / (qR * rR - rR - 2 - t) +
      (2 * qR * (rR - 1) ^ 2) / (-2 - t) + (2 * qR * (rR - 1)) / (-rR - 2 - t)) / rR ^ 2 := by
    dsimp only [m12, vF2v, vF4v]; field_simp [hr_ne]
  have hm21 : m21 = ((2 * qR * (rR - 1) ^ 3) / (qR * rR - 2 - t) +
      (2 * qR * (rR - 1) ^ 2) / (qR * rR - rR - 2 - t) +
      (2 * qR * (rR - 1) ^ 2) / (-2 - t) + (2 * qR * (rR - 1)) / (-rR - 2 - t)) / rR ^ 2 := by
    dsimp only [m21, uF2u, uF4u]; field_simp [hr_ne]
  have hden2' : rR * (qR - 1) - 2 - t ≠ 0 := by intro h; apply hden2; linear_combination h
  have hprod_den : (t + 2) * (t + rR + 2) * (t - qR * rR + 2) * (t - qR * rR + rR + 2) =
      (qR * rR - 2 - t) * (qR * rR - rR - 2 - t) * (-2 - t) * (-rR - 2 - t) := by ring
  rw [← hm_eq, hm11, hm12, hm21, hprod_den]
  field_simp [hr_ne, hden1, hden2, hden2', hden3, hden4]; ring

private lemma cycleSwitch_schur_ratio_right (qR rR t : ℝ) (hr_ne : rR ≠ 0)
    (hden1 : qR * rR - 2 - t ≠ 0) (hden2 : qR * rR - rR - 2 - t ≠ 0)
    (hden3 : -2 - t ≠ 0) (hden4 : -rR - 2 - t ≠ 0) :
    let uF2u := 2 * qR * (rR - 1) ^ 2 / rR
    let vF2v := 2 * qR * (rR - 1) / rR
    let uF4u := 2 * qR * (rR - 1) / rR
    let vF4v := 2 * qR / rR
    let m11 := (1 / (qR * rR - 2 - t)) * ((-1 / rR) * uF2u) +
      (1 / (qR * rR - rR - 2 - t)) * ((-1 / rR) * uF4u) +
      (1 / (-2 - t)) * ((1 / rR) * uF2u) + (1 / (-rR - 2 - t)) * ((1 / rR) * uF4u)
    let m22 := (1 / (qR * rR - 2 - t)) * ((1 / rR) * (-((rR - 1) * vF2v))) +
      (1 / (qR * rR - rR - 2 - t)) * ((1 / rR) * (-((rR - 1) * vF4v))) +
      (1 / (-2 - t)) * (((rR - 1) / rR) * vF2v) + (1 / (-rR - 2 - t)) * (((rR - 1) / rR) * vF4v)
    let m12 := (1 / (qR * rR - 2 - t)) * ((-1 / rR) * (-((rR - 1) * vF2v))) +
      (1 / (qR * rR - rR - 2 - t)) * ((-1 / rR) * (-((rR - 1) * vF4v))) +
      (1 / (-2 - t)) * ((1 / rR) * vF2v) + (1 / (-rR - 2 - t)) * ((1 / rR) * vF4v)
    let m21 := (1 / (qR * rR - 2 - t)) * ((1 / rR) * uF2u) +
      (1 / (qR * rR - rR - 2 - t)) * ((1 / rR) * uF4u) +
      (1 / (-2 - t)) * (((rR - 1) / rR) * uF2u) + (1 / (-rR - 2 - t)) * (((rR - 1) / rR) * uF4u)
    ((1 + m11) * (1 + m22) - m12 * m21) *
      ((t + 2) * (t + rR + 2) * (t - qR * rR + 2) * (t - qR * rR + rR + 2)) =
    t ^ 4 + (-2 * qR * rR + 2 * rR + 8) * t ^ 3 +
      (qR ^ 2 * rR ^ 2 - 3 * qR * rR ^ 2 - 12 * qR * rR + rR ^ 2 + 12 * rR + 24) * t ^ 2 +
      (qR ^ 2 * rR ^ 3 + 4 * qR ^ 2 * rR ^ 2 - qR * rR ^ 3 - 12 * qR * rR ^ 2 -
        24 * qR * rR + 4 * rR ^ 2 + 24 * rR + 32) * t +
      (2 * qR ^ 2 * rR ^ 3 + 8 * qR ^ 2 * rR ^ 2 - 8 * qR ^ 2 * rR + 4 * qR ^ 2 -
        2 * qR * rR ^ 3 - 12 * qR * rR ^ 2 - 16 * qR * rR + 4 * rR ^ 2 + 16 * rR + 16) := by
  intro uF2u vF2v uF4u vF4v m11 m22 m12 m21
  have hm_eq : m11 = m22 := by dsimp only [m11, m22, uF2u, vF2v, uF4u, vF4v]; field_simp [hr_ne]
  have hm11 : m11 = ((-2 * qR * (rR - 1) ^ 2) / (qR * rR - 2 - t) +
      (-2 * qR * (rR - 1)) / (qR * rR - rR - 2 - t) +
      (2 * qR * (rR - 1) ^ 2) / (-2 - t) + (2 * qR * (rR - 1)) / (-rR - 2 - t)) / rR ^ 2 := by
    dsimp only [m11, uF2u, uF4u]; field_simp [hr_ne]
  have hm12 : m12 = ((2 * qR * (rR - 1) ^ 2) / (qR * rR - 2 - t) +
      (2 * qR * (rR - 1)) / (qR * rR - rR - 2 - t) +
      (2 * qR * (rR - 1)) / (-2 - t) + (2 * qR) / (-rR - 2 - t)) / rR ^ 2 := by
    dsimp only [m12, vF2v, vF4v]; field_simp [hr_ne]
  have hm21 : m21 = ((2 * qR * (rR - 1) ^ 2) / (qR * rR - 2 - t) +
      (2 * qR * (rR - 1)) / (qR * rR - rR - 2 - t) +
      (2 * qR * (rR - 1) ^ 3) / (-2 - t) + (2 * qR * (rR - 1) ^ 2) / (-rR - 2 - t)) / rR ^ 2 := by
    dsimp only [m21, uF2u, uF4u]; field_simp [hr_ne]
  have hden2' : rR * (qR - 1) - 2 - t ≠ 0 := by intro h; apply hden2; linear_combination h
  have hprod_den : (t + 2) * (t + rR + 2) * (t - qR * rR + 2) * (t - qR * rR + rR + 2) =
      (qR * rR - 2 - t) * (qR * rR - rR - 2 - t) * (-2 - t) * (-rR - 2 - t) := by ring
  rw [← hm_eq, hm11, hm12, hm21, hprod_den]
  field_simp [hr_ne, hden1, hden2, hden2', hden3, hden4]; ring

/-- **Characteristic polynomial identity** (`main.tex:850`): for a block-permutational Sudoku
Latin square `L` of type `(q, r)` (`2 ≤ q, 2 ≤ r`) and its transposition switch `L'`,
`(X + 2)(X + r + 2)(X - qr + 2)(X - qr + r + 2) * charpoly(A_{L'} + B) =
  charpoly(A_L + B) * cycleSwitchQuarticPoly q r`. -/
theorem charpoly_moslsGraph_blockRowTranspositionSwitch {q r : ℕ} (hq : 2 ≤ q) (hr : 2 ≤ r)
    {L : LatinSquare (Fin (q * r))} (hSud : IsSudoku L (q := q) (r := r))
    (hBP : IsBlockPermutational L (q := q) (r := r)) {k₁ k₂ : Fin (q * r)} (hk_ne : k₁ ≠ k₂)
    (hk_col : SameFirstBlockCol L k₁ k₂) :
    let L' := blockRowTranspositionSwitch L hSud hBP k₁ k₂ hk_col
    let qR : ℝ := q
    let rR : ℝ := r
    ((Polynomial.X + Polynomial.C 2) * (Polynomial.X + Polynomial.C (rR + 2)) *
      (Polynomial.X - Polynomial.C (qR * rR - 2)) *
      (Polynomial.X - Polynomial.C (qR * rR - rR - 2))) *
      ((moslsGraph (fun _ : Fin 1 ↦ L') Finset.univ).adjMatrix ℝ).charpoly =
    ((moslsGraph (fun _ : Fin 1 ↦ L) Finset.univ).adjMatrix ℝ).charpoly *
      cycleSwitchQuarticPoly q r := by
  intro L' qR rR
  have hq0 : 0 < q := by omega
  have hr0 : 0 < r := by omega
  have : NeZero q := ⟨hq0.ne'⟩
  have : NeZero r := ⟨hr0.ne'⟩
  have : Nonempty (Fin (q * r)) := ⟨⟨0, Nat.mul_pos hq0 hr0⟩⟩
  have hr_ne : rR ≠ 0 := Nat.cast_ne_zero.mpr hr0.ne'
  let L₁ : Fin 1 → LatinSquare (Fin (q * r)) := fun _ ↦ L
  let L₁' : Fin 1 → LatinSquare (Fin (q * r)) := fun _ ↦ L'
  have hSud' : IsSudoku L' (q := q) (r := r) :=
    isSudoku_blockRowTranspositionSwitch L hSud hBP k₁ k₂ hk_col
  have hA_eq : (moslsGraph L₁ Finset.univ).adjMatrix ℝ =
      molsAdjMatrixFinset L₁ Finset.univ + moslsB q r := by
    rw [← molsAdjMatrix_def]
    exact adjMatrix_moslsGraph_eq_molsAdjMatrixFinset_add_moslsB fun m _ ↦ by
      fin_cases m; exact hSud
  have hA'_eq : (moslsGraph L₁' Finset.univ).adjMatrix ℝ =
      molsAdjMatrixFinset L₁' Finset.univ + moslsB q r := by
    rw [← molsAdjMatrix_def]
    exact adjMatrix_moslsGraph_eq_molsAdjMatrixFinset_add_moslsB fun m _ ↦ by
      fin_cases m; exact hSud'
  let u := cycleSwitchVecU L k₁ k₂
  let v := cycleSwitchVecV L k₁ k₂
  let E₂ := molsProj2 L₁
  let E₃ := molsProj3 L₁
  let E : Fin 3 → Matrix (Fin (q * r) × Fin (q * r)) (Fin (q * r) × Fin (q * r)) ℝ :=
    ![molsProj1 (Fin (q * r)), E₂, E₃]
  let θ : Fin 3 → ℝ := ![3 * (qR * rR - 1), qR * rR - 3, -3]
  have hL_orth : AreMutuallyOrthogonal L₁ := fun i j hij ↦ by
    fin_cases i; fin_cases j; exact absurd rfl hij
  have hE_mul : ∀ i j, E i * E j = if i = j then E i else 0 := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp only [E, Matrix.cons_val_zero, Matrix.cons_val_one,
      ↓reduceIte, Fin.zero_eta, Fin.mk_one, Fin.reduceEq]
    exacts [molsProj1_mul_self _, molsProj1_mul_molsProj2 hL_orth, molsProj1_mul_molsProj3 hL_orth,
      molsProj2_mul_molsProj1 hL_orth, molsProj2_mul_self hL_orth, molsProj2_mul_molsProj3 hL_orth,
      molsProj3_mul_molsProj1 hL_orth, molsProj3_mul_molsProj2 hL_orth, molsProj3_mul_self hL_orth]
  have hE_sum : ∑ i : Fin 3, E i = 1 := by
    rw [Fin.sum_univ_three]; exact molsProj1_add_molsProj2_add_molsProj3 L₁
  have hA_decomp : ∑ i : Fin 3, θ i • E i = molsAdjMatrixFinset L₁ Finset.univ := by
    rw [Fin.sum_univ_three, ← molsAdjMatrix_def]
    have hs := spectral_decomp_molsAdjMatrix L₁
    simp only [Fintype.card_fin, Nat.cast_one, Nat.cast_mul] at hs
    rw [← hs]
    simp only [θ, E, E₂, E₃, qR, rR, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    congr 1
    · congr 1
      · congr 1; ring
      · congr 1; ring
    · congr 1; ring
  have hCommAB : Commute (molsAdjMatrixFinset L₁ Finset.univ) (moslsB q r) := by
    rw [← molsAdjMatrix_def]
    exact commute_molsAdjMatrix_moslsB_of_isBlockPermutational hL_orth
      (fun m ↦ by fin_cases m; exact hSud) (fun m ↦ by fin_cases m; exact hBP)
  have hCommEB : ∀ (i : Fin 3) (j : Fin 4), Commute (E i) (moslsBProj q r j) := by
    have hG_comm : ∀ j : Fin 4, Commute (molsAdjMatrixFinset L₁ Finset.univ) (moslsBProj q r j) :=
      commute_molsAdjMatrixFinset_moslsBProj hSud hBP
    intro i j
    have h0 : Commute (E 0) (moslsBProj q r j) := by
      change Commute (molsProj1 (Fin (q * r))) (moslsBProj q r j)
      rw [Commute, SemiconjBy, molsProj1_mul_moslsBProj, moslsBProj_mul_molsProj1]
    have h1 : Commute (E 1) (moslsBProj q r j) := by
      change Commute (molsProj2 L₁) (moslsBProj q r j)
      rw [molsProj2_def]
      exact ((hG_comm j).add_left (Commute.smul_left (Commute.one_left _) _)).smul_left _
        |>.sub_left (Commute.smul_left h0 _)
    fin_cases i
    · exact h0
    · exact h1
    · change Commute (molsProj3 L₁) (moslsBProj q r j)
      rw [molsProj3_def]
      exact ((Commute.one_left _).sub_left h0).sub_left h1
  let P : (Fin 3 × Fin 4) →
      Matrix (Fin (q * r) × Fin (q * r)) (Fin (q * r) × Fin (q * r)) ℝ :=
    fun ij ↦ E ij.1 * moslsBProj q r ij.2
  let c : Fin 3 × Fin 4 → ℝ := fun ij ↦ θ ij.1 + moslsBEig q r ij.2
  have hP_mul : ∀ ij₁ ij₂, P ij₁ * P ij₂ = if ij₁ = ij₂ then P ij₁ else 0 := by
    rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
    calc (E i₁ * moslsBProj q r j₁) * (E i₂ * moslsBProj q r j₂)
        = (E i₁ * (moslsBProj q r j₁ * E i₂)) * moslsBProj q r j₂ := by simp only [Matrix.mul_assoc]
      _ = (E i₁ * (E i₂ * moslsBProj q r j₁)) * moslsBProj q r j₂ := by
          rw [(hCommEB i₂ j₁).eq]
      _ = (E i₁ * E i₂) * (moslsBProj q r j₁ * moslsBProj q r j₂) := by simp only [Matrix.mul_assoc]
      _ = if (i₁, j₁) = (i₂, j₂) then P (i₁, j₁) else 0 := by
          rw [hE_mul i₁ i₂, moslsBProj_mul_moslsBProj]
          by_cases hi : i₁ = i₂ <;> by_cases hj : j₁ = j₂ <;> simp [P, hi, hj, Prod.ext_iff]
  have hP_sum : ∑ ij : Fin 3 × Fin 4, P ij = 1 := by
    rw [Fintype.sum_prod_type]
    calc ∑ i : Fin 3, ∑ j : Fin 4, E i * moslsBProj q r j
        = ∑ i : Fin 3, E i * ∑ j : Fin 4, moslsBProj q r j :=
          Finset.sum_congr rfl fun i _ ↦ (Matrix.mul_sum _ _ _).symm
      _ = ∑ i : Fin 3, E i := by simp [sum_moslsBProj]
      _ = 1 := hE_sum
  have hAB_decomp : ∑ ij : Fin 3 × Fin 4, c ij • P ij =
      molsAdjMatrixFinset L₁ Finset.univ + moslsB q r := by
    rw [Fintype.sum_prod_type]
    have hsplit : ∀ (i : Fin 3) (j : Fin 4),
        c (i, j) • P (i, j) =
          θ i • E i * moslsBProj q r j + E i * (moslsBEig q r j • moslsBProj q r j) :=
      fun i j ↦ by dsimp only [c, P]; rw [add_smul, Matrix.smul_mul, Matrix.mul_smul]
    simp_rw [hsplit, Finset.sum_add_distrib]
    have h1 : ∑ i : Fin 3, ∑ j : Fin 4, θ i • E i * moslsBProj q r j =
        molsAdjMatrixFinset L₁ Finset.univ := by
      have hh : ∀ i : Fin 3, ∑ j : Fin 4, θ i • E i * moslsBProj q r j = θ i • E i := fun i ↦ by
        rw [← Matrix.mul_sum, sum_moslsBProj, Matrix.mul_one]
      simp_rw [hh, hA_decomp]
    have h2 : ∑ i : Fin 3, ∑ j : Fin 4, E i * (moslsBEig q r j • moslsBProj q r j) =
        moslsB q r := by
      rw [Finset.sum_comm]
      have hh : ∀ j : Fin 4,
          ∑ i : Fin 3, E i * (moslsBEig q r j • moslsBProj q r j) =
            moslsBEig q r j • moslsBProj q r j := fun j ↦ by
        rw [← Matrix.sum_mul, hE_sum, Matrix.one_mul]
      simp_rw [hh, spectral_decomp_moslsB]
    rw [h1, h2]
  -- Evaluate the polynomial identity at all large `t` (`B_bound < t`)
  let B_bound : ℝ := 4 * qR * rR + 10
  have hpoly_eval : ∀ t : ℝ, B_bound < t →
      (((Polynomial.X + Polynomial.C 2) * (Polynomial.X + Polynomial.C (rR + 2)) *
        (Polynomial.X - Polynomial.C (qR * rR - 2)) *
        (Polynomial.X - Polynomial.C (qR * rR - rR - 2))) *
        ((moslsGraph L₁' Finset.univ).adjMatrix ℝ).charpoly).eval t =
      (((moslsGraph L₁ Finset.univ).adjMatrix ℝ).charpoly *
        cycleSwitchQuarticPoly q r).eval t := by
    intro t ht
    have hqR : (2 : ℝ) ≤ qR := Nat.ofNat_le_cast.mpr hq
    have hrR : (2 : ℝ) ≤ rR := Nat.ofNat_le_cast.mpr hr
    have hci : ∀ ij : Fin 3 × Fin 4, c ij - t ≠ 0 := by
      rintro ⟨i, j⟩
      have hθ_le : θ i ≤ 3 * (qR * rR - 1) := by
        fin_cases i <;> simp [θ] <;> nlinarith
      have hb_le : moslsBEig q r j ≤ (qR - 1) * (rR - 1) := by
        rw [moslsBEig_def]
        fin_cases j <;> simp [qR, rR] <;> nlinarith
      have hc_lt : c (i, j) < t := by
        dsimp only [c, B_bound] at ht ⊢; nlinarith
      exact sub_ne_zero.mpr hc_lt.ne
    obtain ⟨hu, hinv⟩ := inv_sub_scalar_smul_one_of_idempotents P hP_mul hP_sum c hci
    rw [hAB_decomp, ← hA_eq] at hu hinv
    let M := (moslsGraph L₁ Finset.univ).adjMatrix ℝ -
      t • (1 : Matrix (Fin (q * r) × Fin (q * r)) _ ℝ)
    have hsub : (moslsGraph L₁' Finset.univ).adjMatrix ℝ - t • (1 : Matrix _ _ ℝ) =
        M + Matrix.vecMulVec u v + Matrix.vecMulVec v u := by
      have hd := molsAdjMatrixFinset_blockRowTranspositionSwitch_sub L hSud hBP hk_ne hk_col
      dsimp only at hd
      dsimp only [M]
      rw [hA'_eq, hA_eq]
      calc (molsAdjMatrixFinset L₁' Finset.univ + moslsB q r) - t • 1
          = ((molsAdjMatrixFinset L₁ Finset.univ + moslsB q r) - t • 1) +
              (molsAdjMatrixFinset L₁' Finset.univ - molsAdjMatrixFinset L₁ Finset.univ) := by abel
        _ = (molsAdjMatrixFinset L₁ Finset.univ + moslsB q r - t • 1) +
              Matrix.vecMulVec u v + Matrix.vecMulVec v u := by rw [hd]; abel
    have hneg_det : ∀ B : Matrix (Fin (q * r) × Fin (q * r)) (Fin (q * r) × Fin (q * r)) ℝ,
        B.charpoly.eval t =
          (-1 : ℝ) ^ Fintype.card (Fin (q * r) × Fin (q * r)) * (B - t • 1).det := by
      intro B
      rw [Matrix.eval_charpoly,
        show Matrix.scalar (Fin (q * r) × Fin (q * r)) t - B = -(B - t • 1) by
          ext i j; simp [Matrix.scalar_apply, Matrix.one_apply, Matrix.diagonal_apply],
        Matrix.det_neg]
    have hdet' : ((moslsGraph L₁' Finset.univ).adjMatrix ℝ).charpoly.eval t =
        ((moslsGraph L₁ Finset.univ).adjMatrix ℝ).charpoly.eval t *
          ((1 + v ⬝ᵥ M⁻¹.mulVec u) * (1 + u ⬝ᵥ M⁻¹.mulVec v) -
            (v ⬝ᵥ M⁻¹.mulVec v) * (u ⬝ᵥ M⁻¹.mulVec u)) := by
      rw [hneg_det, hneg_det, hsub, det_add_vecMulVec_add_vecMulVec hu u v]
      ring
    -- Reduce `x ⬝ᵥ M⁻¹.mulVec y` to `(i, j) ∈ {1, 2} × {1, 3}`
    have hE1u : (E 0).mulVec u = 0 := molsProj1_mulVec_cycleSwitchVecU hq0 hr0 hSud hk_ne
    have hE1v : (E 0).mulVec v = 0 := molsProj1_mulVec_cycleSwitchVecV hq0 hr0 hSud hk_ne
    have hF1u : (moslsBProj q r 0).mulVec u = 0 :=
      moslsBProj_mulVec_cycleSwitchVecU_zero hq0 hr0 hSud hBP hk_ne hk_col
    have hF3u : (moslsBProj q r 2).mulVec u = 0 :=
      moslsBProj_mulVec_cycleSwitchVecU_two hq0 hr0 hSud hBP hk_ne hk_col
    have hF1v : (moslsBProj q r 0).mulVec v = 0 :=
      moslsBProj_mulVec_cycleSwitchVecV_zero hq0 hr0 hSud hBP hk_ne hk_col
    have hF3v : (moslsBProj q r 2).mulVec v = 0 :=
      moslsBProj_mulVec_cycleSwitchVecV_two hq0 hr0 hSud hBP hk_ne hk_col
    have hMinv_term : ∀ (x y : Fin (q * r) × Fin (q * r) → ℝ),
        (E 0).mulVec y = 0 → (moslsBProj q r 0).mulVec y = 0 → (moslsBProj q r 2).mulVec y = 0 →
        x ⬝ᵥ M⁻¹.mulVec y =
          (1 / (qR * rR - 2 - t)) * (x ⬝ᵥ (E₂ * moslsBProj q r 1).mulVec y) +
          (1 / (qR * rR - rR - 2 - t)) * (x ⬝ᵥ (E₂ * moslsBProj q r 3).mulVec y) +
          (1 / (-2 - t)) * (x ⬝ᵥ (E₃ * moslsBProj q r 1).mulVec y) +
          (1 / (-rR - 2 - t)) * (x ⬝ᵥ (E₃ * moslsBProj q r 3).mulVec y) := by
      intro x y hE0y hF0y hF2y
      change x ⬝ᵥ ((moslsGraph L₁ Finset.univ).adjMatrix ℝ - t • 1)⁻¹.mulVec y = _
      rw [hinv, Fintype.sum_prod_type]
      simp only [Fin.sum_univ_three, Fin.sum_univ_four, Matrix.add_mulVec, Matrix.smul_mulVec,
        dotProduct_add, dotProduct_smul, smul_eq_mul]
      have hP0 : ∀ j : Fin 4, (E 0 * moslsBProj q r j).mulVec y = 0 := fun j ↦ by
        rw [(hCommEB 0 j).eq, ← Matrix.mulVec_mulVec, hE0y, Matrix.mulVec_zero]
      have hPj0 : ∀ i : Fin 3, (E i * moslsBProj q r 0).mulVec y = 0 := fun i ↦ by
        rw [← Matrix.mulVec_mulVec, hF0y, Matrix.mulVec_zero]
      have hPj2 : ∀ i : Fin 3, (E i * moslsBProj q r 2).mulVec y = 0 := fun i ↦ by
        rw [← Matrix.mulVec_mulVec, hF2y, Matrix.mulVec_zero]
      simp only [P, hP0, hPj0, hPj2, dotProduct_zero, mul_zero, zero_add, add_zero]
      have hc11 : 1 / (c (1, 1) - t) = 1 / (qR * rR - 2 - t) := by
        simp [c, θ, moslsBEig_def, qR, rR]; ring
      have hc13 : 1 / (c (1, 3) - t) = 1 / (qR * rR - rR - 2 - t) := by
        simp [c, θ, moslsBEig_def, qR, rR]; ring
      have hc21 : 1 / (c (2, 1) - t) = 1 / (-2 - t) := by
        simp [c, θ, moslsBEig_def, qR, rR]; ring
      have hc23 : 1 / (c (2, 3) - t) = 1 / (-rR - 2 - t) := by
        simp [c, θ, moslsBEig_def, qR, rR]; ring
      rw [hc11, hc13, hc21, hc23]
      simp [E]
      ring
    -- Evaluate all 16 inner products `x ⬝ᵥ (Eᵢ * Fⱼ).mulVec y` in both Cases `(i)` and `(ii)`
    obtain ⟨hFu2, hFv2, hFuv2, hFu4, hFv4, hFuv4⟩ :=
      dotProduct_moslsBProj_cycleSwitchVec hq0 hr0 hSud hBP hk_ne hk_col
    have hFvu2 : v ⬝ᵥ (moslsBProj q r 1).mulVec u = 0 := by
      have hs := isSymm_moslsBProj q r 1
      rw [Matrix.dotProduct_mulVec, dotProduct_comm, ← Matrix.mulVec_transpose, hs.eq]
      exact hFuv2
    have hFvu4 : v ⬝ᵥ (moslsBProj q r 3).mulVec u = 0 := by
      have hs := isSymm_moslsBProj q r 3
      rw [Matrix.dotProduct_mulVec, dotProduct_comm, ← Matrix.mulVec_transpose, hs.eq]
      exact hFuv4
    have hadj_EF : ∀ (i : Fin 3) (j : Fin 4) (x y : Fin (q * r) × Fin (q * r) → ℝ),
        x ⬝ᵥ (E i * moslsBProj q r j).mulVec y = (E i).mulVec x ⬝ᵥ (moslsBProj q r j).mulVec y := by
      intro i j x y
      have hs : (E i)ᵀ = E i := by
        fin_cases i
        exacts [transpose_molsProj1 _, transpose_molsProj2 _, transpose_molsProj3 _]
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hs]
    have hden1 : qR * rR - 2 - t ≠ 0 := by dsimp only [B_bound] at ht; nlinarith
    have hden2 : qR * rR - rR - 2 - t ≠ 0 := by dsimp only [B_bound] at ht; nlinarith
    have hden3 : -2 - t ≠ 0 := by dsimp only [B_bound] at ht; nlinarith
    have hden4 : -rR - 2 - t ≠ 0 := by dsimp only [B_bound] at ht; nlinarith
    have hratio : ((1 + v ⬝ᵥ M⁻¹.mulVec u) * (1 + u ⬝ᵥ M⁻¹.mulVec v) -
          (v ⬝ᵥ M⁻¹.mulVec v) * (u ⬝ᵥ M⁻¹.mulVec u)) *
        ((t + 2) * (t + rR + 2) * (t - qR * rR + 2) * (t - qR * rR + rR + 2)) =
        (cycleSwitchQuarticPoly q r).eval t := by
      rw [hMinv_term v u hE1u hF1u hF3u, hMinv_term u v hE1v hF1v hF3v,
        hMinv_term v v hE1v hF1v hF3v, hMinv_term u u hE1u hF1u hF3u]
      have hE1_eq : E₂ = E 1 := rfl
      have hE2_eq : E₃ = E 2 := rfl
      rw [hE1_eq, hE2_eq]
      simp only [hadj_EF]
      have hE1_val : E 1 = molsProj2 (fun _ ↦ L) := rfl
      have hE2_val : E 2 = molsProj3 (fun _ ↦ L) := rfl
      rw [hE1_val, hE2_val]
      dsimp only [u, v] at *
      have hdot_sub : ∀ (a : ℝ) (x y z : Fin (q * r) × Fin (q * r) → ℝ),
          (a • (x - y)) ⬝ᵥ z = a * (x ⬝ᵥ z - y ⬝ᵥ z) := fun a x y z ↦ by
        simp [sub_dotProduct, smul_dotProduct, smul_eq_mul]
      have hdot_add : ∀ (a : ℝ) (x y z : Fin (q * r) × Fin (q * r) → ℝ),
          (a • (x + y)) ⬝ᵥ z = a * (x ⬝ᵥ z + y ⬝ᵥ z) := fun a x y z ↦ by
        simp [add_dotProduct, smul_dotProduct, smul_eq_mul]; ring
      have hdot_add_smul : ∀ (a b : ℝ) (x y z : Fin (q * r) × Fin (q * r) → ℝ),
          (a • (x + b • y)) ⬝ᵥ z = a * (x ⬝ᵥ z + b * (y ⬝ᵥ z)) := fun a b x y z ↦ by
        simp [add_dotProduct, smul_dotProduct, smul_eq_mul]; ring
      have hdot_sub_smul : ∀ (a b : ℝ) (x y z : Fin (q * r) × Fin (q * r) → ℝ),
          (a • (x - b • y)) ⬝ᵥ z = a * (x ⬝ᵥ z - b * (y ⬝ᵥ z)) := fun a b x y z ↦ by
        simp [sub_dotProduct, smul_dotProduct, smul_eq_mul]
      rcases molsProj_cycleSwitchVec_dichotomy hq hr hSud hBP hk_ne hk_col with
        ⟨hE2u, hE2v, hE3u, hE3v⟩ | ⟨hE2u, hE2v, hE3u, hE3v⟩
      · rw [hE2u, hE2v, hE3u, hE3v]
        simp_rw [hdot_sub, hdot_add_smul, hFu2, hFv2, hFuv2, hFvu2, hFu4, hFv4, hFuv4, hFvu4]
        simp only [sub_zero, zero_sub, mul_zero, zero_add, add_zero, neg_mul,
          cycleSwitchQuarticPoly, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
        convert cycleSwitch_schur_ratio_left qR rR t hr_ne hden1 hden2 hden3 hden4 using 2
        dsimp only [qR, rR]; ring
      · rw [hE2u, hE2v, hE3u, hE3v]
        simp_rw [hdot_add, hdot_sub_smul, hFu2, hFv2, hFuv2, hFvu2, hFu4, hFv4, hFuv4, hFvu4]
        simp only [sub_zero, zero_sub, mul_zero, zero_add, add_zero, neg_mul,
          cycleSwitchQuarticPoly, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
        convert cycleSwitch_schur_ratio_right qR rR t hr_ne hden1 hden2 hden3 hden4 using 2
        dsimp only [qR, rR]; ring
    simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C]
    rw [hdet']
    calc ((t + 2) * (t + (rR + 2)) * (t - (qR * rR - 2)) * (t - (qR * rR - rR - 2))) *
          (((moslsGraph L₁ Finset.univ).adjMatrix ℝ).charpoly.eval t *
            ((1 + v ⬝ᵥ M⁻¹.mulVec u) * (1 + u ⬝ᵥ M⁻¹.mulVec v) -
              (v ⬝ᵥ M⁻¹.mulVec v) * (u ⬝ᵥ M⁻¹.mulVec u)))
        = ((moslsGraph L₁ Finset.univ).adjMatrix ℝ).charpoly.eval t *
            (((1 + v ⬝ᵥ M⁻¹.mulVec u) * (1 + u ⬝ᵥ M⁻¹.mulVec v) -
              (v ⬝ᵥ M⁻¹.mulVec v) * (u ⬝ᵥ M⁻¹.mulVec u)) *
              ((t + 2) * (t + rR + 2) * (t - qR * rR + 2) *
                (t - qR * rR + rR + 2))) := by ring
      _ = ((moslsGraph L₁ Finset.univ).adjMatrix ℝ).charpoly.eval t *
            (cycleSwitchQuarticPoly q r).eval t := by rw [hratio]
  let p :=
    ((Polynomial.X + Polynomial.C 2) * (Polynomial.X + Polynomial.C (rR + 2)) *
      (Polynomial.X - Polynomial.C (qR * rR - 2)) *
      (Polynomial.X - Polynomial.C (qR * rR - rR - 2))) *
      ((moslsGraph L₁' Finset.univ).adjMatrix ℝ).charpoly -
    ((moslsGraph L₁ Finset.univ).adjMatrix ℝ).charpoly *
      cycleSwitchQuarticPoly q r
  have hdiff_zero : p = 0 := by
    by_contra hne
    have hsub_roots : Set.Ioi B_bound ⊆ {t : ℝ | t ∈ p.roots} := fun t ht ↦ by
      rw [Set.mem_ofPred_eq, Polynomial.mem_roots hne, Polynomial.IsRoot,
        Polynomial.eval_sub, sub_eq_zero]
      exact hpoly_eval t ht
    exact Set.Ioi_infinite B_bound (p.roots.finite_toSet.subset hsub_roots)
  exact sub_eq_zero.mp hdiff_zero

/-- **Main Theorem of Section 5** (`main.tex:687-702`): for a block-permutational Sudoku Latin
square `L` of type `(q, r)` (`2 ≤ q, 2 ≤ r`) and its cycle-switched square `L'`, the adjacency
spectrum of `G_{L'}` satisfies
`Spec(G_{L'}) + {-2, -r - 2, qr - 2, qr - r - 2} = Spec(G_L) + cycleSwitchNewEigenvalues q r`,
so
`Spec(G_{L'}) = (Spec(G_L) - {-2, -r - 2, qr - 2, qr - r - 2}) + cycleSwitchNewEigenvalues q r`. -/
theorem spectrumMultiset_moslsGraph_blockRowTranspositionSwitch {q r : ℕ} (hq : 2 ≤ q) (hr : 2 ≤ r)
    {L : LatinSquare (Fin (q * r))} (hSud : IsSudoku L (q := q) (r := r))
    (hBP : IsBlockPermutational L (q := q) (r := r)) {k₁ k₂ : Fin (q * r)} (hk_ne : k₁ ≠ k₂)
    (hk_col : SameFirstBlockCol L k₁ k₂) :
    let L' := blockRowTranspositionSwitch L hSud hBP k₁ k₂ hk_col
    let qR : ℝ := q
    let rR : ℝ := r
    (moslsGraph (fun _ : Fin 1 ↦ L') Finset.univ).spectrumMultiset +
        {-2, -rR - 2, qR * rR - 2, qR * rR - rR - 2} =
      (moslsGraph (fun _ : Fin 1 ↦ L) Finset.univ).spectrumMultiset +
        cycleSwitchNewEigenvalues q r := by
  intro L' qR rR
  let L₁ : Fin 1 → LatinSquare (Fin (q * r)) := fun _ ↦ L
  let L₁' : Fin 1 → LatinSquare (Fin (q * r)) := fun _ ↦ L'
  have hchar := charpoly_moslsGraph_blockRowTranspositionSwitch hq hr hSud hBP hk_ne hk_col
  dsimp only at hchar
  rw [cycleSwitchQuarticPoly_eq_prod hq hr] at hchar
  have h1 : Polynomial.X + Polynomial.C (2 : ℝ) = Polynomial.X - Polynomial.C (-2 : ℝ) := by
    simp [sub_eq_add_neg]
  have h2 : Polynomial.X + Polynomial.C (rR + 2) = Polynomial.X - Polynomial.C (-rR - 2) := by
    simp [sub_eq_add_neg]; ring
  have hroots := congrArg Polynomial.roots hchar
  have hne_lhs : ((Polynomial.X + Polynomial.C 2) * (Polynomial.X + Polynomial.C (rR + 2)) *
      (Polynomial.X - Polynomial.C (qR * rR - 2)) *
      (Polynomial.X - Polynomial.C (qR * rR - rR - 2))) *
      ((moslsGraph L₁' Finset.univ).adjMatrix ℝ).charpoly ≠ 0 := by
    rw [h1, h2]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (Polynomial.X_sub_C_ne_zero _)
      (Polynomial.X_sub_C_ne_zero _)) (Polynomial.X_sub_C_ne_zero _))
      (Polynomial.X_sub_C_ne_zero _)) (Matrix.charpoly_monic _).ne_zero
  have hne_rhs : ((moslsGraph L₁ Finset.univ).adjMatrix ℝ).charpoly *
      ((cycleSwitchNewEigenvalues q r).map fun y ↦ Polynomial.X - Polynomial.C y).prod ≠ 0 :=
    mul_ne_zero (Matrix.charpoly_monic _).ne_zero
      (Multiset.prod_ne_zero fun h0 ↦ by
        obtain ⟨y, _, hy0⟩ := Multiset.mem_map.mp h0
        exact Polynomial.X_sub_C_ne_zero y hy0)
  rw [Polynomial.roots_mul hne_lhs, Polynomial.roots_mul hne_rhs] at hroots
  have hlin4 : ((Polynomial.X + Polynomial.C 2) * (Polynomial.X + Polynomial.C (rR + 2)) *
      (Polynomial.X - Polynomial.C (qR * rR - 2)) *
      (Polynomial.X - Polynomial.C (qR * rR - rR - 2))).roots =
      {-2, -rR - 2, qR * rR - 2, qR * rR - rR - 2} := by
    rw [h1, h2, Polynomial.roots_mul (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _))
      (Polynomial.X_sub_C_ne_zero _)) (Polynomial.X_sub_C_ne_zero _)),
      Polynomial.roots_mul (mul_ne_zero (mul_ne_zero (Polynomial.X_sub_C_ne_zero _)
        (Polynomial.X_sub_C_ne_zero _)) (Polynomial.X_sub_C_ne_zero _)),
      Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero _)
        (Polynomial.X_sub_C_ne_zero _)),
      Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C,
      Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
    simp only [Multiset.insert_eq_cons, Multiset.singleton_add, Multiset.cons_add]
  have hprod_roots :
      ((cycleSwitchNewEigenvalues q r).map fun y ↦ Polynomial.X - Polynomial.C y).prod.roots =
        cycleSwitchNewEigenvalues q r := by
    simp only [cycleSwitchNewEigenvalues, Multiset.insert_eq_cons, Multiset.map_cons,
      Multiset.map_singleton, Multiset.prod_cons, Multiset.prod_singleton]
    have hnz : ∀ a : ℝ, Polynomial.X - Polynomial.C a ≠ 0 := Polynomial.X_sub_C_ne_zero
    rw [Polynomial.roots_mul
          (mul_ne_zero (hnz _) (mul_ne_zero (hnz _) (mul_ne_zero (hnz _) (hnz _)))),
      Polynomial.roots_mul (mul_ne_zero (hnz _) (mul_ne_zero (hnz _) (hnz _))),
      Polynomial.roots_mul (mul_ne_zero (hnz _) (hnz _)),
      Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C,
      Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
    simp only [Multiset.singleton_add]
  rw [hlin4, hprod_roots, ← SimpleGraph.spectrumMultiset_def, ← SimpleGraph.spectrumMultiset_def,
    add_comm] at hroots
  exact hroots

end CycleSwitchingSpectrum

/-! ### 3. Non-Cospectrality and Non-Isomorphism Corollary (`main.tex:682-683`) -/

section NonIsomorphism

/-- Every element of `cycleSwitchNewEigenvalues q r` is strictly less than `q * r - 2` when
`2 ≤ q` and `2 ≤ r`. -/
theorem lt_mul_sub_two_of_mem_cycleSwitchNewEigenvalues {q r : ℕ} (hq : 2 ≤ q) (hr : 2 ≤ r)
    {y : ℝ} (hy : y ∈ cycleSwitchNewEigenvalues q r) :
    y < (q : ℝ) * (r : ℝ) - 2 := by
  obtain ⟨h0, hpos, hneg⟩ := cycleSwitchNewEigenvalues_radicands_pos hq hr
  let qR : ℝ := q; let rR : ℝ := r
  have hqR : (2 : ℝ) ≤ qR := Nat.ofNat_le_cast.mpr hq
  have hrR : (2 : ℝ) ≤ rR := Nat.ofNat_le_cast.mpr hr
  let d₀ := Real.sqrt (rR ^ 2 + 4 * rR - 4)
  have hd₀_nonneg : 0 ≤ d₀ := Real.sqrt_nonneg _
  have hd₀_lt : d₀ < rR + 2 := by rw [Real.sqrt_lt' (by positivity)]; nlinarith
  have hprod_ub : 2 * qR * (rR - 2) * d₀ ≤ 2 * qR * (rR - 2) * (rR + 2) :=
    mul_le_mul_of_nonneg_left hd₀_lt.le (by nlinarith)
  have hrad_lt : ∀ s : ℝ, s ^ 2 = (qR ^ 2 + 1) * rR ^ 2 + 2 * qR * (rR - 2) * d₀ ∨
      s ^ 2 = (qR ^ 2 + 1) * rR ^ 2 - 2 * qR * (rR - 2) * d₀ → s < (qR + 1) * rR := by
    intro s hs
    have hsq_lt : s ^ 2 < ((qR + 1) * rR) ^ 2 := by
      rcases hs with h1 | h2
      · rw [h1]; nlinarith
      · rw [h2]; nlinarith
    have hrhs_pos : 0 ≤ (qR + 1) * rR := by positivity
    by_contra hge; push Not at hge; nlinarith
  have hd_pos_lt := hrad_lt _ (Or.inl (Real.sq_sqrt hpos.le))
  have hd_neg_lt := hrad_lt _ (Or.inr (Real.sq_sqrt hneg.le))
  have hd_pos_nonneg : 0 ≤ Real.sqrt ((qR ^ 2 + 1) * rR ^ 2 + 2 * qR * (rR - 2) * d₀) :=
    Real.sqrt_nonneg _
  have hd_neg_nonneg : 0 ≤ Real.sqrt ((qR ^ 2 + 1) * rR ^ 2 - 2 * qR * (rR - 2) * d₀) :=
    Real.sqrt_nonneg _
  dsimp only [cycleSwitchNewEigenvalues] at hy
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hy
  rcases hy with rfl | rfl | rfl | rfl <;> change _ < qR * rR - 2 <;> linarith

/-- **Non-cospectrality under cycle switching** (`main.tex:682`): for `2 ≤ q, 2 ≤ r`, the graph
`G_{L'}` never has the same adjacency spectrum as `G_L`. -/
theorem spectrumMultiset_moslsGraph_blockRowTranspositionSwitch_ne {q r : ℕ} (hq : 2 ≤ q)
    (hr : 2 ≤ r) {L : LatinSquare (Fin (q * r))} (hSud : IsSudoku L (q := q) (r := r))
    (hBP : IsBlockPermutational L (q := q) (r := r)) {k₁ k₂ : Fin (q * r)} (hk_ne : k₁ ≠ k₂)
    (hk_col : SameFirstBlockCol L k₁ k₂) :
    let L' := blockRowTranspositionSwitch L hSud hBP k₁ k₂ hk_col
    (moslsGraph (fun _ : Fin 1 ↦ L') Finset.univ).spectrumMultiset ≠
      (moslsGraph (fun _ : Fin 1 ↦ L) Finset.univ).spectrumMultiset := by
  intro L' hspec_eq
  have hmain := spectrumMultiset_moslsGraph_blockRowTranspositionSwitch hq hr hSud hBP hk_ne hk_col
  dsimp only at hmain
  rw [hspec_eq] at hmain
  have hcancel : ({-2, -(r : ℝ) - 2, (q : ℝ) * (r : ℝ) - 2, (q : ℝ) * (r : ℝ) - (r : ℝ) - 2} :
      Multiset ℝ) = cycleSwitchNewEigenvalues q r :=
    add_left_cancel hmain
  have hmem : (q : ℝ) * (r : ℝ) - 2 ∈ cycleSwitchNewEigenvalues q r := by
    rw [← hcancel]; simp
  exact (lt_mul_sub_two_of_mem_cycleSwitchNewEigenvalues hq hr hmem).false

/-- **Non-isomorphism corollary** (`main.tex:682-683`): for `2 ≤ q, 2 ≤ r`, the cycle-switched
Sudoku graph `G_{L'}` is not isomorphic to `G_L` (hence `L'` is not equivalent to `L`). -/
theorem not_isIso_moslsGraph_blockRowTranspositionSwitch {q r : ℕ} (hq : 2 ≤ q) (hr : 2 ≤ r)
    {L : LatinSquare (Fin (q * r))} (hSud : IsSudoku L (q := q) (r := r))
    (hBP : IsBlockPermutational L (q := q) (r := r)) {k₁ k₂ : Fin (q * r)} (hk_ne : k₁ ≠ k₂)
    (hk_col : SameFirstBlockCol L k₁ k₂) :
    let L' := blockRowTranspositionSwitch L hSud hBP k₁ k₂ hk_col
    IsEmpty (moslsGraph (fun _ : Fin 1 ↦ L') Finset.univ ≃g
      moslsGraph (fun _ : Fin 1 ↦ L) Finset.univ) := by
  intro L'
  refine ⟨fun iso ↦ ?_⟩
  exact spectrumMultiset_moslsGraph_blockRowTranspositionSwitch_ne hq hr hSud hBP hk_ne hk_col
    iso.spectrumMultiset_eq

end NonIsomorphism

end Papers.arxiv_2111_04992
