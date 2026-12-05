module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Beridze, L. Davitadze, "On the subgroup
   of $B_4$ that contains the kernel of Burau representation", arXiv:2109.01787,
   https://arxiv.org/abs/2109.01787. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_01787.Defs

import Mathlib.Tactic.Group

/-!
# Burau Matrix Identities, Braid Conjugacy Relations, and Subgroup Structure in `B_4`

This module formalizes the explicit Burau matrix evaluations, Lemmas `2.1` and `2.2`, center and
subgroup inclusions `Z ≤ G`, `H ≤ G`, `τ H τ⁻¹ = H`, and the proof-line errata witnesses and
repairs for `(12.1)` and `(13.1)` in Beridze and Davitadze's paper on `B_4`.
All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- Matrix identities: `matT_pow_four`, `matT_inv`, `matA_eq_conj`, `matA_inv_eq_conj`,
  `matB_inv_eq_conj`, `rhoMatrix_alpha`, `rhoMatrix_beta`, `rhoMatrix_tau`, `rhoMatrix_delta`,
  `rhoMatrix_theta`, `rhoMatrix_theta_zpow`.
- Lemma `2.1` and conjugacy identities: `alpha_eq_conj_beta`, `alpha_inv_eq_conj_beta`,
  `beta_inv_eq_conj_beta`, `lemma_2_1`, `tau_mul_alpha_mul_tau_inv`, `tau_mul_beta_mul_tau_inv`,
  `tau_inv_mul_alpha_mul_tau`, `tau_inv_mul_beta_mul_tau`.
- Lemma `2.2` and center/subgroup relations: `beta_eq_delta_inv_mul_tau_sq`,
  `alpha_eq_tau_inv_delta_inv_tau_cube`, `alpha_inv_eq_tau_delta_inv_tau`,
  `beta_inv_eq_tau_sq_delta_inv`, `lemma_2_2`, `tau_pow_four_eq_theta`, `delta_sq_eq_theta`,
  `theta_mem_Z`, `Z_eq_zpowers_theta`, `Z_le_G`, `instNormalZInG`,
  `delta_eq_tau_sq_mul_beta_inv`, `delta_eq_beta_mul_tau_sq`, `alpha_mem_G`, `beta_mem_G`,
  `H_le_G`, `tau_conj_mem_H`.
- Errata witnesses and repairs: `errata_12_1_counterexample`, `errata_12_1_repair`,
  `errata_13_1_counterexample`, `errata_13_1_repair`.

## Source correspondence

- `main.tex`:
  - Equations `(6)`–`(10)` (`lines 222–257`).
  - Lemma `2.1` (``, `lines 250–559`) and equations `(11)`–`(15.1)`.
  - Lemma `2.2` (``, `lines 561–699`) and subgroup/center properties used in
    Theorem `2.3` (`lines 701–711`).

## Formalization Notes

- In `(12.1)` (`line 287`), the second relation prints `σ_{i+1} σ_i⁻¹ σ_{i+1}⁻¹ = σ_i⁻¹
  σ_{i+1}⁻¹ σ_{i+1}`; the final generator should be `σ_i` (`errata_12_1_counterexample`,
  `errata_12_1_repair`).
- In `(13.1)` (`line 290`), the second relation prints `σ_{i+1} σ_i σ_{i+1}⁻¹ = σ_i⁻¹
  σ_{i+1} σ_{i+1}`; the final generator should be `σ_i` (`errata_13_1_counterexample`,
  `errata_13_1_repair`).
-/

public section

namespace Papers.arxiv_2109_01787

open TauCeti TauCeti.BraidGroup TauCeti.KnotTheory LaurentPolynomial Matrix

/-! ### 1. Matrix Helpers and Burau Matrix Evaluations -/

private lemma mat3x3_mul {R : Type*} [CommRing R]
    (a00 a01 a02 a10 a11 a12 a20 a21 a22
      b00 b01 b02 b10 b11 b12 b20 b21 b22 : R) :
    mat3x3 a00 a01 a02 a10 a11 a12 a20 a21 a22 *
        mat3x3 b00 b01 b02 b10 b11 b12 b20 b21 b22 =
      mat3x3
        (a00 * b00 + a01 * b10 + a02 * b20)
        (a00 * b01 + a01 * b11 + a02 * b21)
        (a00 * b02 + a01 * b12 + a02 * b22)
        (a10 * b00 + a11 * b10 + a12 * b20)
        (a10 * b01 + a11 * b11 + a12 * b21)
        (a10 * b02 + a11 * b12 + a12 * b22)
        (a20 * b00 + a21 * b10 + a22 * b20)
        (a20 * b01 + a21 * b11 + a22 * b21)
        (a20 * b02 + a21 * b12 + a22 * b22) := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three]

private lemma one_eq_mat3x3 {R : Type*} [Zero R] [One R] :
    (1 : Matrix (Fin 3) (Fin 3) R) = mat3x3 1 0 0 0 1 0 0 0 1 := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp

private lemma smul_mat3x3 {R : Type*} [Mul R]
    (c a00 a01 a02 a10 a11 a12 a20 a21 a22 : R) :
    c • mat3x3 a00 a01 a02 a10 a11 a12 a20 a21 a22 =
      mat3x3 (c * a00) (c * a01) (c * a02)
        (c * a10) (c * a11) (c * a12)
        (c * a20) (c * a21) (c * a22) := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [smul_eq_mul]

private lemma mat3x3_eq_of_entries {R : Type*}
    {a00 a01 a02 a10 a11 a12 a20 a21 a22
      b00 b01 b02 b10 b11 b12 b20 b21 b22 : R}
    (h00 : a00 = b00) (h01 : a01 = b01) (h02 : a02 = b02)
    (h10 : a10 = b10) (h11 : a11 = b11) (h12 : a12 = b12)
    (h20 : a20 = b20) (h21 : a21 = b21) (h22 : a22 = b22) :
    mat3x3 a00 a01 a02 a10 a11 a12 a20 a21 a22 =
      mat3x3 b00 b01 b02 b10 b11 b12 b20 b21 b22 := by
  subst h00 h01 h02 h10 h11 h12 h20 h21 h22
  rfl

private lemma matT_sq :
    matT ^ 2 = mat3x3 0 (-1) 1 0 (-1) 0 1 (-1) 0 := by
  rw [sq, matT_def, mat3x3_mul]
  apply mat3x3_eq_of_entries <;> norm_num

private lemma matT_cube :
    matT ^ 3 = mat3x3 0 0 (-1) 1 0 (-1) 0 1 (-1) := by
  rw [pow_succ, matT_sq, matT_def, mat3x3_mul]
  apply mat3x3_eq_of_entries <;> norm_num

/-- The conjugating matrix `matT` satisfies `matT ^ 4 = 1`. -/
theorem matT_pow_four : matT ^ 4 = 1 := by
  rw [pow_succ, matT_cube, matT_def, mat3x3_mul, one_eq_mat3x3]
  apply mat3x3_eq_of_entries <;> norm_num

/-- The inverse of `matT` equals `matT ^ 3`. -/
theorem matT_inv : matT⁻¹ = matT ^ 3 := by
  apply Matrix.inv_eq_right_inv
  rw [← pow_succ', matT_pow_four]

/-- The Burau matrix `matA` satisfies `matA = matT * matB * matT⁻¹`. -/
theorem matA_eq_conj : matA = matT * matB * matT⁻¹ := by
  rw [matT_inv, matA_def, matT_cube, matT_def, matB_def, mat3x3_mul, mat3x3_mul]
  apply mat3x3_eq_of_entries <;> ring

/-- The inverse of `matB` equals `matT ^ 2 * matB * matT ^ 2`. -/
theorem matB_inv_eq_conj : matB⁻¹ = matT ^ 2 * matB * matT ^ 2 := by
  apply Matrix.inv_eq_right_inv
  rw [matB_def, matT_sq, mat3x3_mul, mat3x3_mul, mat3x3_mul, one_eq_mat3x3]
  simp only [mul_add, mul_neg, neg_mul, neg_neg, zero_mul, mul_zero,
    one_mul, mul_one, add_zero, zero_add, ← LaurentPolynomial.T_add]
  norm_num

/-- The inverse of `matA` equals `matT⁻¹ * matB * matT`. -/
theorem matA_inv_eq_conj : matA⁻¹ = matT⁻¹ * matB * matT := by
  apply Matrix.inv_eq_right_inv
  rw [matT_inv, matA_def, matT_cube, matB_def, matT_def,
    mat3x3_mul, mat3x3_mul, mat3x3_mul, one_eq_mat3x3]
  simp only [mul_add, add_mul, mul_neg, neg_mul, neg_neg, zero_mul, mul_zero,
    one_mul, mul_one, add_zero, zero_add, ← LaurentPolynomial.T_add]
  norm_num

private lemma rhoMatrix_inv (b : BraidGroup 4) :
    rhoMatrix b⁻¹ = (rhoMatrix b)⁻¹ := by
  symm
  apply Matrix.inv_eq_right_inv
  rw [← rhoMatrix_mul, inv_mul_cancel, rhoMatrix_one]

private lemma rhoMatrix_sigma1_inv :
    rhoMatrix sigma1⁻¹ = mat3x3 (-T (-1)) 1 0 0 1 0 0 0 1 := by
  rw [rhoMatrix_inv]
  apply Matrix.inv_eq_right_inv
  rw [rhoMatrix_sigma1, mat3x3_mul, one_eq_mat3x3]
  simp only [mul_neg, neg_mul, neg_neg, ← LaurentPolynomial.T_add]
  norm_num

private lemma rhoMatrix_sigma2_inv :
    rhoMatrix sigma2⁻¹ = mat3x3 1 0 0 (T (-1)) (-T (-1)) 1 0 0 1 := by
  rw [rhoMatrix_inv]
  apply Matrix.inv_eq_right_inv
  rw [rhoMatrix_sigma2, mat3x3_mul, one_eq_mat3x3]
  simp only [mul_neg, neg_mul, neg_neg, ← LaurentPolynomial.T_add]
  norm_num

private lemma rhoMatrix_sigma3_inv :
    rhoMatrix sigma3⁻¹ = mat3x3 1 0 0 0 1 0 0 (T (-1)) (-T (-1)) := by
  rw [rhoMatrix_inv]
  apply Matrix.inv_eq_right_inv
  rw [rhoMatrix_sigma3, mat3x3_mul, one_eq_mat3x3]
  simp only [mul_neg, neg_mul, neg_neg, ← LaurentPolynomial.T_add]
  norm_num

/-- The reduced Burau matrix of `alpha` equals `matA`. -/
theorem rhoMatrix_alpha : rhoMatrix alpha = matA := by
  rw [alpha_def, rhoMatrix_mul, rhoMatrix_mul, rhoMatrix_mul, rhoMatrix_mul,
    rhoMatrix_mul, rhoMatrix_sigma1_inv, rhoMatrix_sigma2_inv, rhoMatrix_sigma1,
    rhoMatrix_sigma3_inv, rhoMatrix_sigma2, matA_def,
    mat3x3_mul, mat3x3_mul, mat3x3_mul, mat3x3_mul, mat3x3_mul]
  simp only [mul_add, mul_neg, neg_mul, neg_neg, zero_mul, mul_zero,
    one_mul, mul_one, add_zero, zero_add, ← LaurentPolynomial.T_add]
  norm_num
  apply mat3x3_eq_of_entries <;> ring

/-- The reduced Burau matrix of `beta` equals `matB`. -/
theorem rhoMatrix_beta : rhoMatrix beta = matB := by
  rw [beta_def, rhoMatrix_mul, rhoMatrix_sigma1_inv, rhoMatrix_sigma3,
    matB_def, mat3x3_mul]
  apply mat3x3_eq_of_entries <;> ring

/-- The reduced Burau matrix of `tau` equals `matTBar`. -/
theorem rhoMatrix_tau : rhoMatrix tau = matTBar := by
  rw [tau_def, rhoMatrix_mul, rhoMatrix_mul, rhoMatrix_sigma3, rhoMatrix_sigma2,
    rhoMatrix_sigma1, matTBar_def, mat3x3_mul, mat3x3_mul]
  apply mat3x3_eq_of_entries <;> ring

/-- The reduced Burau matrix of `delta` equals `matD`. -/
theorem rhoMatrix_delta : rhoMatrix delta = matD := by
  have hdelta : delta = tau * sigma1 * sigma2 * sigma1 := by
    rw [delta_def, tau_def]
  rw [hdelta, rhoMatrix_mul, rhoMatrix_mul, rhoMatrix_mul, rhoMatrix_sigma1,
    rhoMatrix_sigma2, rhoMatrix_tau, matTBar_def, matD_def,
    mat3x3_mul, mat3x3_mul, mat3x3_mul]
  simp only [mul_add, mul_neg, neg_mul, neg_neg, zero_mul, mul_zero,
    one_mul, add_zero, zero_add, ← LaurentPolynomial.T_add]
  norm_num

/-- The reduced Burau matrix of `theta` is the scalar matrix `T 4 • 1`. -/
theorem rhoMatrix_theta :
    rhoMatrix theta =
      (LaurentPolynomial.T (R := ℤ) 4) •
        (1 : Matrix (Fin 3) (Fin 3) ℤ[T;T⁻¹]) := by
  rw [theta_def, rhoMatrix_pow, rhoMatrix_delta, sq, matD_def, mat3x3_mul,
    one_eq_mat3x3, smul_mat3x3]
  simp only [mul_neg, neg_mul, neg_neg, zero_mul, mul_zero, add_zero, zero_add,
    ← LaurentPolynomial.T_add]
  norm_num

private lemma val_tUnit_zpow (k : ℤ) :
    ((tUnit ^ k : (ℤ[T;T⁻¹])ˣ) : ℤ[T;T⁻¹]) = LaurentPolynomial.T k := by
  induction k using Int.induction_on with
  | zero => simp [LaurentPolynomial.T_zero]
  | succ i hi =>
    rw [_root_.zpow_add_one, Units.val_mul, hi, val_tUnit, ← LaurentPolynomial.T_add]
  | pred i hi =>
    rw [_root_.zpow_sub_one, Units.val_mul, hi, val_tUnit_inv,
      ← LaurentPolynomial.T_add, sub_eq_add_neg]

private lemma diagonal_eq_smul_one {R : Type*} [CommRing R] (a : R) :
    Matrix.diagonal (fun _ : Fin 3 ↦ a) =
      a • (1 : Matrix (Fin 3) (Fin 3) R) := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp

/-- For every `m : ℤ`, `rhoMatrix (theta ^ m) = T (4 * m) • 1`. -/
theorem rhoMatrix_theta_zpow (m : ℤ) :
    rhoMatrix (theta ^ m) =
      (LaurentPolynomial.T (R := ℤ) (4 * m)) •
        (1 : Matrix (Fin 3) (Fin 3) ℤ[T;T⁻¹]) := by
  have htheta :
      rhoPaper theta =
        Units.map (Matrix.scalar (Fin 3)).toMonoidHom (tUnit ^ (4 : ℤ)) := by
    apply Units.ext
    rw [← rhoMatrix_def, rhoMatrix_theta, Units.coe_map]
    dsimp
    rw [val_tUnit_zpow, diagonal_eq_smul_one]
  rw [rhoMatrix_zpow, htheta, ← map_zpow, ← _root_.zpow_mul, Units.coe_map]
  dsimp
  rw [val_tUnit_zpow, diagonal_eq_smul_one]

/-! ### 2. Proof-Line Errata Witnesses and Repairs -/

private lemma braid_conj_inv_right {n : ℕ} {i j : Fin (n - 1)}
    (h : (i : ℕ) + 1 = j) :
    (BraidGroup.sigma j)⁻¹ * (BraidGroup.sigma i)⁻¹ * BraidGroup.sigma j =
      BraidGroup.sigma i * (BraidGroup.sigma j)⁻¹ * (BraidGroup.sigma i)⁻¹ := by
  calc
    (BraidGroup.sigma j)⁻¹ * (BraidGroup.sigma i)⁻¹ * BraidGroup.sigma j
        = BraidGroup.sigma i *
            (BraidGroup.sigma i * BraidGroup.sigma j * BraidGroup.sigma i)⁻¹ *
            BraidGroup.sigma j := by group
    _ = BraidGroup.sigma i *
          (BraidGroup.sigma j * BraidGroup.sigma i * BraidGroup.sigma j)⁻¹ *
          BraidGroup.sigma j := by rw [sigma_braid (Or.inl h)]
    _ = BraidGroup.sigma i * (BraidGroup.sigma j)⁻¹ *
          (BraidGroup.sigma i)⁻¹ := by group

/-- The second relation printed in `(12.1)` fails in `BraidGroup 4`. -/
theorem errata_12_1_counterexample :
    sigma2 * sigma1⁻¹ * sigma2⁻¹ ≠ sigma1⁻¹ * sigma2⁻¹ * sigma2 := by
  intro h
  have hp := congrArg (fun b ↦ (permHom 4 b (0 : Fin 4) : ℕ)) h
  have hinv : ∀ k : Fin (4 - 1), (transposition k)⁻¹ = transposition k :=
    fun k ↦ inv_eq_of_mul_eq_one_right (transposition_mul_self k)
  simp only [sigma1_def, sigma2_def, map_mul, map_inv, permHom_sigma, hinv,
    Equiv.Perm.coe_mul, Function.comp_apply, val_transposition_apply] at hp
  revert hp
  decide

/-- Corrected second relation for `(13.1)` in `BraidGroup n`. -/
theorem errata_13_1_repair {n : ℕ} {i j : Fin (n - 1)} (h : (i : ℕ) + 1 = j) :
    BraidGroup.sigma j * BraidGroup.sigma i * (BraidGroup.sigma j)⁻¹ =
      (BraidGroup.sigma i)⁻¹ * BraidGroup.sigma j * BraidGroup.sigma i := by
  calc
    BraidGroup.sigma j * BraidGroup.sigma i * (BraidGroup.sigma j)⁻¹
        = (BraidGroup.sigma i)⁻¹ *
            (BraidGroup.sigma i * BraidGroup.sigma j * BraidGroup.sigma i) *
            (BraidGroup.sigma j)⁻¹ := by group
    _ = (BraidGroup.sigma i)⁻¹ *
          (BraidGroup.sigma j * BraidGroup.sigma i * BraidGroup.sigma j) *
          (BraidGroup.sigma j)⁻¹ := by rw [sigma_braid (Or.inl h)]
    _ = (BraidGroup.sigma i)⁻¹ * BraidGroup.sigma j *
          BraidGroup.sigma i := by group

/-- Corrected second relation for `(12.1)` in `BraidGroup n`. -/
theorem errata_12_1_repair {n : ℕ} {i j : Fin (n - 1)} (h : (i : ℕ) + 1 = j) :
    BraidGroup.sigma j * (BraidGroup.sigma i)⁻¹ * (BraidGroup.sigma j)⁻¹ =
      (BraidGroup.sigma i)⁻¹ * (BraidGroup.sigma j)⁻¹ * BraidGroup.sigma i := by
  have hinv := congrArg (·⁻¹) (errata_13_1_repair h)
  simpa [mul_assoc] using hinv

/-- The second relation printed in `(13.1)` fails in `BraidGroup 4`. -/
theorem errata_13_1_counterexample :
    sigma2 * sigma1 * sigma2⁻¹ ≠ sigma1⁻¹ * sigma2 * sigma2 := by
  intro h
  have hp := congrArg (fun b ↦ (permHom 4 b (0 : Fin 4) : ℕ)) h
  have hinv : ∀ k : Fin (4 - 1), (transposition k)⁻¹ = transposition k :=
    fun k ↦ inv_eq_of_mul_eq_one_right (transposition_mul_self k)
  simp only [sigma1_def, sigma2_def, map_mul, map_inv, permHom_sigma, hinv,
    Equiv.Perm.coe_mul, Function.comp_apply, val_transposition_apply] at hp
  revert hp
  decide

/-! ### 3. Conjugacy Relations for `α` and `β` under `τ` -/

private lemma sigma1_mul_sigma3 : sigma1 * sigma3 = sigma3 * sigma1 := by
  rw [sigma1_def, sigma3_def]
  exact sigma_mul_sigma_comm (Or.inl (by decide))

private lemma sigma3_inv_mul_sigma1 :
    sigma3⁻¹ * sigma1 = sigma1 * sigma3⁻¹ := by
  calc
    sigma3⁻¹ * sigma1 = sigma3⁻¹ * (sigma1 * sigma3) * sigma3⁻¹ := by group
    _ = sigma3⁻¹ * (sigma3 * sigma1) * sigma3⁻¹ := by rw [sigma1_mul_sigma3]
    _ = sigma1 * sigma3⁻¹ := by group

private lemma sigma1_inv_mul_sigma3 :
    sigma1⁻¹ * sigma3 = sigma3 * sigma1⁻¹ := by
  calc
    sigma1⁻¹ * sigma3 = sigma1⁻¹ * (sigma3 * sigma1) * sigma1⁻¹ := by group
    _ = sigma1⁻¹ * (sigma1 * sigma3) * sigma1⁻¹ := by rw [sigma1_mul_sigma3]
    _ = sigma3 * sigma1⁻¹ := by group

private lemma sigma1_inv_mul_sigma3_inv :
    sigma1⁻¹ * sigma3⁻¹ = sigma3⁻¹ * sigma1⁻¹ := by
  calc
    sigma1⁻¹ * sigma3⁻¹ = (sigma3 * sigma1)⁻¹ := by group
    _ = (sigma1 * sigma3)⁻¹ := by rw [sigma1_mul_sigma3]
    _ = sigma3⁻¹ * sigma1⁻¹ := by group

/-- Conjugating `beta` by `tau` yields `alpha = tau⁻¹ * beta * tau`. -/
theorem alpha_eq_conj_beta : alpha = tau⁻¹ * beta * tau := by
  have h12 : sigma2 * sigma3 * sigma2 = sigma3 * sigma2 * sigma3 := by
    rw [sigma2_def, sigma3_def]
    exact sigma_braid (Or.inl (by decide))
  have h21_inv : sigma2⁻¹ * sigma1⁻¹ * sigma2 = sigma1 * sigma2⁻¹ * sigma1⁻¹ := by
    rw [sigma1_def, sigma2_def]
    exact braid_conj_inv_right (by decide)
  have h32_inv : sigma3⁻¹ * sigma2⁻¹ * sigma3 = sigma2 * sigma3⁻¹ * sigma2⁻¹ := by
    rw [sigma2_def, sigma3_def]
    exact braid_conj_inv_right (by decide)
  symm
  calc
    tau⁻¹ * beta * tau
        = sigma3⁻¹ * sigma2⁻¹ * sigma1⁻¹ * (sigma3 * sigma1⁻¹) *
            (sigma1 * sigma2 * sigma3) := by
          rw [tau_def, beta_def]
          group
    _ = sigma3⁻¹ * sigma2⁻¹ * sigma1⁻¹ * (sigma3 * sigma2 * sigma3) := by group
    _ = sigma3⁻¹ * sigma2⁻¹ * sigma1⁻¹ * (sigma2 * sigma3 * sigma2) := by
          rw [h12]
    _ = sigma3⁻¹ * (sigma2⁻¹ * sigma1⁻¹ * sigma2) * sigma3 * sigma2 := by group
    _ = sigma3⁻¹ * (sigma1 * sigma2⁻¹ * sigma1⁻¹) * sigma3 * sigma2 := by
          rw [h21_inv]
    _ = (sigma3⁻¹ * sigma1) * sigma2⁻¹ * (sigma1⁻¹ * sigma3) * sigma2 := by group
    _ = (sigma1 * sigma3⁻¹) * sigma2⁻¹ * (sigma3 * sigma1⁻¹) * sigma2 := by
          rw [sigma3_inv_mul_sigma1, sigma1_inv_mul_sigma3]
    _ = sigma1 * (sigma3⁻¹ * sigma2⁻¹ * sigma3) * sigma1⁻¹ * sigma2 := by group
    _ = sigma1 * (sigma2 * sigma3⁻¹ * sigma2⁻¹) * sigma1⁻¹ * sigma2 := by
          rw [h32_inv]
    _ = sigma1 * sigma2 * sigma3⁻¹ * (sigma2⁻¹ * sigma1⁻¹ * sigma2) := by group
    _ = sigma1 * sigma2 * sigma3⁻¹ * (sigma1 * sigma2⁻¹ * sigma1⁻¹) := by
          rw [h21_inv]
    _ = alpha := by
          rw [alpha_def]
          group

/-- Conjugating `beta` by `tau⁻¹` yields `alpha⁻¹ = tau * beta * tau⁻¹`. -/
theorem alpha_inv_eq_conj_beta : alpha⁻¹ = tau * beta * tau⁻¹ := by
  symm
  calc
    tau * beta * tau⁻¹
        = sigma1 * sigma2 * sigma3 * (sigma3 * sigma1⁻¹) *
            (sigma3⁻¹ * sigma2⁻¹ * sigma1⁻¹) := by
          rw [tau_def, beta_def]
          group
    _ = sigma1 * sigma2 * sigma3 * sigma3 * (sigma1⁻¹ * sigma3⁻¹) *
          sigma2⁻¹ * sigma1⁻¹ := by group
    _ = sigma1 * sigma2 * sigma3 * sigma3 * (sigma3⁻¹ * sigma1⁻¹) *
          sigma2⁻¹ * sigma1⁻¹ := by rw [sigma1_inv_mul_sigma3_inv]
    _ = sigma1 * sigma2 * (sigma3 * sigma1⁻¹) * sigma2⁻¹ * sigma1⁻¹ := by group
    _ = sigma1 * sigma2 * (sigma1⁻¹ * sigma3) * sigma2⁻¹ * sigma1⁻¹ := by
          rw [← sigma1_inv_mul_sigma3]
    _ = alpha⁻¹ := by
          rw [alpha_def]
          group

/-- Conjugating `beta` by `tau ^ (-2 : ℤ)` yields `beta⁻¹ = tau ^ 2 * beta * tau ^ (-2 : ℤ)`. -/
theorem beta_inv_eq_conj_beta : beta⁻¹ = tau ^ 2 * beta * tau ^ (-2 : ℤ) := by
  have h1 : tau * alpha * tau⁻¹ = beta := by
    rw [alpha_eq_conj_beta]
    group
  calc
    beta⁻¹ = (tau * alpha * tau⁻¹)⁻¹ := by rw [h1]
    _ = tau * alpha⁻¹ * tau⁻¹ := by group
    _ = tau * (tau * beta * tau⁻¹) * tau⁻¹ := by rw [alpha_inv_eq_conj_beta]
    _ = tau ^ 2 * beta * tau ^ (-2 : ℤ) := by
          rw [sq, show (-2 : ℤ) = -(2 : ℕ) from rfl, _root_.zpow_neg,
            zpow_natCast, sq]
          group

/-- Bundled statement of the reduced Burau matrix of `tau` and its conjugacy relations. -/
theorem lemma_2_1 :
    rhoMatrix tau = matTBar ∧
      alpha = tau⁻¹ * beta * tau ∧
      alpha⁻¹ = tau * beta * tau⁻¹ ∧
      beta⁻¹ = tau ^ 2 * beta * tau ^ (-2 : ℤ) :=
  ⟨rhoMatrix_tau, alpha_eq_conj_beta, alpha_inv_eq_conj_beta, beta_inv_eq_conj_beta⟩

/-- Conjugacy identity `tau * alpha * tau⁻¹ = beta`. -/
theorem tau_mul_alpha_mul_tau_inv : tau * alpha * tau⁻¹ = beta := by
  rw [alpha_eq_conj_beta]
  group

/-- Conjugacy identity `tau * beta * tau⁻¹ = alpha⁻¹`. -/
theorem tau_mul_beta_mul_tau_inv : tau * beta * tau⁻¹ = alpha⁻¹ :=
  alpha_inv_eq_conj_beta.symm

/-- Conjugacy identity `tau⁻¹ * alpha * tau = beta⁻¹`. -/
theorem tau_inv_mul_alpha_mul_tau : tau⁻¹ * alpha * tau = beta⁻¹ := by
  have h : alpha = (tau * beta * tau⁻¹)⁻¹ := by
    rw [← alpha_inv_eq_conj_beta, inv_inv]
  rw [h]
  group

/-- Conjugacy identity `tau⁻¹ * beta * tau = alpha`. -/
theorem tau_inv_mul_beta_mul_tau : tau⁻¹ * beta * tau = alpha :=
  alpha_eq_conj_beta.symm

/-! ### 4. Expressions via `Δ` and Center/Subgroup Relations -/

/-- Expression of `beta` in terms of `delta` and `tau`. -/
theorem beta_eq_delta_inv_mul_tau_sq : beta = delta⁻¹ * tau ^ 2 := by
  have hdelta : delta = tau * sigma1 * sigma2 * sigma1 := by
    rw [delta_def, tau_def]
  symm
  calc
    delta⁻¹ * tau ^ 2
        = (tau * sigma1 * sigma2 * sigma1)⁻¹ * (tau * tau) := by
          rw [hdelta, sq]
    _ = sigma1⁻¹ * sigma2⁻¹ * sigma1⁻¹ * tau := by group
    _ = sigma1⁻¹ * sigma2⁻¹ * sigma1⁻¹ * (sigma1 * sigma2 * sigma3) := by
          rw [tau_def]
    _ = sigma1⁻¹ * sigma3 := by group
    _ = sigma3 * sigma1⁻¹ := sigma1_inv_mul_sigma3
    _ = beta := beta_def.symm

/-- Expression of `alpha` in terms of `delta` and `tau`. -/
theorem alpha_eq_tau_inv_delta_inv_tau_cube :
    alpha = tau⁻¹ * delta⁻¹ * tau ^ 3 := by
  calc
    alpha = tau⁻¹ * beta * tau := alpha_eq_conj_beta
    _ = tau⁻¹ * (delta⁻¹ * tau ^ 2) * tau := by rw [beta_eq_delta_inv_mul_tau_sq]
    _ = tau⁻¹ * delta⁻¹ * tau ^ 3 := by group

/-- Expression of `alpha⁻¹` in terms of `delta` and `tau`. -/
theorem alpha_inv_eq_tau_delta_inv_tau :
    alpha⁻¹ = tau * delta⁻¹ * tau := by
  calc
    alpha⁻¹ = tau * beta * tau⁻¹ := alpha_inv_eq_conj_beta
    _ = tau * (delta⁻¹ * tau ^ 2) * tau⁻¹ := by rw [beta_eq_delta_inv_mul_tau_sq]
    _ = tau * delta⁻¹ * tau := by group

/-- Expression of `beta⁻¹` in terms of `delta` and `tau`. -/
theorem beta_inv_eq_tau_sq_delta_inv :
    beta⁻¹ = tau ^ 2 * delta⁻¹ := by
  calc
    beta⁻¹ = tau ^ 2 * beta * tau ^ (-2 : ℤ) := beta_inv_eq_conj_beta
    _ = tau ^ 2 * (delta⁻¹ * tau ^ 2) * tau ^ (-2 : ℤ) := by
          rw [beta_eq_delta_inv_mul_tau_sq]
    _ = tau ^ 2 * delta⁻¹ := by group

/-- Bundled expressions of `beta`, `alpha`, `alpha⁻¹`, and `beta⁻¹` in `τ` and `Δ`. -/
theorem lemma_2_2 :
    beta = delta⁻¹ * tau ^ 2 ∧
      alpha = tau⁻¹ * delta⁻¹ * tau ^ 3 ∧
      alpha⁻¹ = tau * delta⁻¹ * tau ∧
      beta⁻¹ = tau ^ 2 * delta⁻¹ :=
  ⟨beta_eq_delta_inv_mul_tau_sq, alpha_eq_tau_inv_delta_inv_tau_cube,
    alpha_inv_eq_tau_delta_inv_tau, beta_inv_eq_tau_sq_delta_inv⟩

/-- The fourth power of `tau` is the full twist `theta`. -/
theorem tau_pow_four_eq_theta : tau ^ 4 = theta := by
  rw [tau_eq_torusBraid, theta_eq_fullTwist, torusBraid_pow_eq_fullTwist]

/-- The square of `delta` is the full twist `theta`. -/
theorem delta_sq_eq_theta : delta ^ 2 = theta :=
  theta_def.symm

/-- The full twist `theta` lies in the center `Z` of `BraidGroup 4`. -/
theorem theta_mem_Z : theta ∈ Z := by
  rw [Z_def, theta_eq_fullTwist]
  exact fullTwist_mem_center 4

/-- The center `Z` of `BraidGroup 4` is generated by `theta`. -/
theorem Z_eq_zpowers_theta : Z = Subgroup.zpowers theta := by
  rw [Z_def, theta_eq_fullTwist]
  exact center_eq_zpowers_fullTwist (by decide)

/-- The center `Z` is contained in `G = ⟨τ, Δ⟩`. -/
theorem Z_le_G : Z ≤ G := by
  rw [Z_eq_zpowers_theta, Subgroup.zpowers_le]
  exact theta_mem_G

/-- The center `Z` regarded as a subgroup of `G` is normal in `G`. -/
instance instNormalZInG : Z_in_G.Normal where
  conj_mem n hn g := by
    rw [Z_in_G_def, Subgroup.mem_subgroupOf, Z_def, Subgroup.mem_center_iff] at hn ⊢
    intro b
    have hc : (g : BraidGroup 4) * (n : BraidGroup 4) =
        (n : BraidGroup 4) * (g : BraidGroup 4) := hn (g : BraidGroup 4)
    have hconj : ((g * n * g⁻¹ : G) : BraidGroup 4) = (n : BraidGroup 4) := by
      simp only [Subgroup.coe_mul, Subgroup.coe_inv]
      calc
        (g : BraidGroup 4) * (n : BraidGroup 4) * (g : BraidGroup 4)⁻¹
            = (n : BraidGroup 4) * (g : BraidGroup 4) * (g : BraidGroup 4)⁻¹ := by
              rw [hc]
        _ = (n : BraidGroup 4) := by group
    rw [hconj]
    exact hn b

/-- Expression of `delta` as `tau ^ 2 * beta⁻¹`. -/
theorem delta_eq_tau_sq_mul_beta_inv : delta = tau ^ 2 * beta⁻¹ := by
  calc
    delta = delta ^ 2 * delta⁻¹ := by group
    _ = tau ^ 4 * delta⁻¹ := by rw [delta_sq_eq_theta, ← tau_pow_four_eq_theta]
    _ = tau ^ 2 * (tau ^ 2 * delta⁻¹) := by group
    _ = tau ^ 2 * beta⁻¹ := by rw [beta_inv_eq_tau_sq_delta_inv]

/-- Expression of `delta` as `beta * tau ^ 2`. -/
theorem delta_eq_beta_mul_tau_sq : delta = beta * tau ^ 2 := by
  calc
    delta = delta⁻¹ * delta ^ 2 := by group
    _ = delta⁻¹ * tau ^ 4 := by rw [delta_sq_eq_theta, ← tau_pow_four_eq_theta]
    _ = (delta⁻¹ * tau ^ 2) * tau ^ 2 := by group
    _ = beta * tau ^ 2 := by rw [beta_eq_delta_inv_mul_tau_sq]

/-- The generator `alpha` belongs to `G`. -/
theorem alpha_mem_G : alpha ∈ G := by
  rw [alpha_eq_tau_inv_delta_inv_tau_cube]
  exact mul_mem (mul_mem (inv_mem tau_mem_G) (inv_mem delta_mem_G))
    (pow_mem tau_mem_G 3)

/-- The generator `beta` belongs to `G`. -/
theorem beta_mem_G : beta ∈ G := by
  rw [beta_eq_delta_inv_mul_tau_sq]
  exact mul_mem (inv_mem delta_mem_G) (pow_mem tau_mem_G 2)

/-- The free subgroup `H = ⟨α, β⟩` is contained in `G = ⟨τ, Δ⟩`. -/
theorem H_le_G : H ≤ G := by
  rw [H_def, Subgroup.closure_le]
  intro x hx
  rcases hx with rfl | rfl
  · exact alpha_mem_G
  · exact beta_mem_G

/-- The subgroup `H` is closed under conjugation by `tau` and `tau⁻¹`. -/
theorem tau_conj_mem_H {h : BraidGroup 4} (hh : h ∈ H) :
    tau * h * tau⁻¹ ∈ H ∧ tau⁻¹ * h * tau ∈ H := by
  rw [H_def] at hh
  induction hh using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with rfl | rfl
    · rw [tau_mul_alpha_mul_tau_inv, tau_inv_mul_alpha_mul_tau]
      exact ⟨beta_mem_H, inv_mem beta_mem_H⟩
    · rw [tau_mul_beta_mul_tau_inv, tau_inv_mul_beta_mul_tau]
      exact ⟨inv_mem alpha_mem_H, alpha_mem_H⟩
  | one =>
    simp only [mul_one, mul_inv_cancel, inv_mul_cancel]
    exact ⟨one_mem H, one_mem H⟩
  | mul x y _ _ hx hy =>
    have h1 : tau * (x * y) * tau⁻¹ =
        (tau * x * tau⁻¹) * (tau * y * tau⁻¹) := by group
    have h2 : tau⁻¹ * (x * y) * tau =
        (tau⁻¹ * x * tau) * (tau⁻¹ * y * tau) := by group
    rw [h1, h2]
    exact ⟨mul_mem hx.1 hy.1, mul_mem hx.2 hy.2⟩
  | inv x _ hx =>
    have h1 : tau * x⁻¹ * tau⁻¹ = (tau * x * tau⁻¹)⁻¹ := by group
    have h2 : tau⁻¹ * x⁻¹ * tau = (tau⁻¹ * x * tau)⁻¹ := by group
    rw [h1, h2]
    exact ⟨inv_mem hx.1, inv_mem hx.2⟩

end Papers.arxiv_2109_01787
