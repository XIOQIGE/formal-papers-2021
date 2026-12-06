module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from: Carl
Mueller, Eyal Neuman, "The Effective Radius of Self Repelling Elastic Manifolds", arXiv:2112.13007
(staged source; published in The Annals of Applied Probability, 2023,
https://doi.org/10.1214/23-aap1956), https://arxiv.org/abs/2112.13007. Original paper copyright (c)
2021-2023 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: definitions, statements, and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.NumericalAnalysis.FiniteDifference.NeumannLaplacian
public import Papers.arxiv_2112_13007.DiscreteCube

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Orthonormal Cosine-Sine Eigenbasis and Zero-Sum Subspace

This module formalizes Sections 2.2--2.3 of Mueller and Neuman (*The Effective Radius of Self
Repelling Elastic Manifolds*, `arXiv:2112.13007`):

1. **Orthonormal cosine-sine eigenbasis**: `eigMode1D`, `eigVal1D`,
   `eigMode` $\varphi_{\mathbf{k}}$, and `eigVal` $\lambda_{\mathbf{k}}$, bridged directly to
   `Matrix.dctTwoMatrix` and `Matrix.neumannLaplacian1D` to establish exact orthonormality,
   completeness, eigenvalue bounds $0 < \lambda_{\mathbf{k}} < 4d$ on `NonzeroMode`, and
   diagonalization of `dirichletBilin` and `dirichletEnergy`.
2. **Zero-sum subspace $\mathbf{V}_{N,d}$**: `L2FieldSpace`, `zeroSumSubspace`, and the linear
   isometric equivalence `modeSynthesisEquiv` from nonzero-mode coordinates onto `zeroSumSubspace`.

## Main declarations

* `Papers.arxiv_2112_13007.eigMode1D`, `Papers.arxiv_2112_13007.eigVal1D`,
  `Papers.arxiv_2112_13007.eigMode`, `Papers.arxiv_2112_13007.eigVal`,
  `Papers.arxiv_2112_13007.NonzeroMode`, `Papers.arxiv_2112_13007.sum_eigMode_mul_eq_ite`,
  `Papers.arxiv_2112_13007.sum_eigMode_dual_eq_ite`,
  `Papers.arxiv_2112_13007.dirichletEnergy_eq_sum_eigVal`:
  orthonormal cosine-sine eigenbasis and spectral diagonalization of $H(\mathbf{f})$.
* `Papers.arxiv_2112_13007.L2FieldSpace`, `Papers.arxiv_2112_13007.zeroSumSubspace`,
  `Papers.arxiv_2112_13007.modeSynthesisEquiv`:
  zero-sum subspace $\mathbf{V}_{N,d}^D$ and isometric synthesis from nonzero Fourier modes.

## Source correspondence

* Section 2.2 (`main.tex` lines 398--415): `L2FieldSpace`,
  `zeroSumSubspace`, `modeSynthesisEquiv`.
* Section 2.3 (`main.tex` lines 423--485): `eigMode1D`, `eigVal1D`, `eigMode`,
  `eigVal`, `NonzeroMode`, `sum_eigMode_mul_eq_ite`, `sum_eigMode_dual_eq_ite`,
  `dirichletEnergy_eq_sum_eigVal`.
-/

public section

noncomputable section

open Finset
open scoped BigOperators RealInnerProductSpace Matrix

namespace Papers.arxiv_2112_13007

/-! ### 1. Orthonormal Cosine-Sine Eigenbasis -/

section Eigenbasis

/-- Frequency ordering equivalence `S_N^1 = {-N, ..., N} ≃ Fin (2 * N + 1)`:
`0 ↦ 0`, `k > 0 ↦ 2 * k - 1`, and `-k < 0 ↦ 2 * k`. -/
@[expose] def modeIndexEquivFin (N : ℕ) : {k : ℤ // k ∈ cube1D N} ≃ Fin (2 * N + 1) where
  toFun k :=
    if hk0 : k.1 = 0 then ⟨0, by omega⟩
    else if hkpos : 0 < k.1 then
      ⟨(2 * k.1 - 1).toNat, by obtain ⟨h1, h2⟩ := (mem_cube1D_iff N k.1).mp k.2; omega⟩
    else
      ⟨(2 * (-k.1)).toNat, by obtain ⟨h1, h2⟩ := (mem_cube1D_iff N k.1).mp k.2; omega⟩
  invFun r :=
    if hr0 : r.1 = 0 then ⟨0, (mem_cube1D_iff N 0).mpr ⟨by omega, by omega⟩⟩
    else if hrodd : r.1 % 2 = 1 then
      ⟨((r.1 : ℤ) + 1) / 2, (mem_cube1D_iff N _).mpr ⟨by omega, by omega⟩⟩
    else
      ⟨-((r.1 : ℤ) / 2), (mem_cube1D_iff N _).mpr ⟨by omega, by omega⟩⟩
  left_inv k := by
    obtain ⟨hk1, hk2⟩ := (mem_cube1D_iff N k.1).mp k.2
    ext
    by_cases hk0 : k.1 = 0
    · simp [hk0]
    · by_cases hkpos : 0 < k.1
      · simp only [dite_eq_right hk0, dite_eq_left hkpos]
        have hne : (2 * k.1 - 1).toNat ≠ 0 := by omega
        have hmod : (2 * k.1 - 1).toNat % 2 = 1 := by omega
        simp only [dite_eq_right hne, dite_eq_left hmod]
        omega
      · have hkneg : k.1 < 0 := lt_of_le_of_ne (not_lt.mp hkpos) hk0
        simp only [dite_eq_right hk0, dite_eq_right hkpos]
        have hne : (2 * (-k.1)).toNat ≠ 0 := by omega
        have hmod : ¬ (2 * (-k.1)).toNat % 2 = 1 := by omega
        simp only [dite_eq_right hne, dite_eq_right hmod]
        omega
  right_inv r := by
    have hr_lt := r.isLt
    ext
    by_cases hr0 : r.1 = 0
    · simp [hr0]
    · by_cases hrodd : r.1 % 2 = 1
      · simp only [dite_eq_right hr0, dite_eq_left hrodd]
        have hne : ((r.1 : ℤ) + 1) / 2 ≠ 0 := by omega
        have hpos : (0 : ℤ) < ((r.1 : ℤ) + 1) / 2 := by omega
        simp only [dite_eq_right hne, dite_eq_left hpos]
        omega
      · simp only [dite_eq_right hr0, dite_eq_right hrodd]
        have hne : -((r.1 : ℤ) / 2) ≠ 0 := by omega
        have hnpos : ¬ (0 : ℤ) < -((r.1 : ℤ) / 2) := by omega
        simp only [dite_eq_right hne, dite_eq_right hnpos]
        omega

/-- Zero frequency maps to index `0` under `modeIndexEquivFin`. -/
@[simp]
theorem modeIndexEquivFin_zero (N : ℕ) :
    modeIndexEquivFin N ⟨0, (mem_cube1D_iff N 0).mpr ⟨by omega, by omega⟩⟩ = ⟨0, by omega⟩ := by
  ext; simp [modeIndexEquivFin]

/-- Positive frequency formula for `modeIndexEquivFin`. -/
theorem modeIndexEquivFin_of_pos (N : ℕ) {k : {k : ℤ // k ∈ cube1D N}} (hk : 0 < k.1) :
    (modeIndexEquivFin N k).1 = (2 * k.1 - 1).toNat := by
  have hk0 : k.1 ≠ 0 := hk.ne'
  simp only [modeIndexEquivFin, Equiv.coe_fn_mk, dite_eq_right hk0, dite_eq_left hk]

/-- Negative frequency formula for `modeIndexEquivFin`. -/
theorem modeIndexEquivFin_of_neg (N : ℕ) {k : {k : ℤ // k ∈ cube1D N}} (hk : k.1 < 0) :
    (modeIndexEquivFin N k).1 = (2 * (-k.1)).toNat := by
  have hk0 : k.1 ≠ 0 := hk.ne
  have hnpos : ¬ 0 < k.1 := not_lt.mpr hk.le
  simp only [modeIndexEquivFin, Equiv.coe_fn_mk, dite_eq_right hk0, dite_eq_right hnpos]

/-- Sign factor `(-1)^|k|` relating the paper's 1D cosine-sine eigenfunctions to DCT-II columns. -/
@[expose] def modeSign (N : ℕ) (k : {k : ℤ // k ∈ cube1D N}) : ℝ :=
  (-1 : ℝ) ^ k.1.natAbs

/-- Definitional unfolding of `modeSign`. -/
theorem modeSign_def (N : ℕ) (k : {k : ℤ // k ∈ cube1D N}) :
    modeSign N k = (-1 : ℝ) ^ k.1.natAbs :=
  rfl

@[simp]
theorem modeSign_mul_self (N : ℕ) (k : {k : ℤ // k ∈ cube1D N}) :
    modeSign N k * modeSign N k = 1 := by
  rw [modeSign_def, ← mul_pow]
  norm_num

/-- One-dimensional Neumann Laplacian eigenfunctions `ϕ_k` on `S_N^1 = {-N, ..., N}` (Section 2.3):
`ϕ_0(n) = (2 N + 1)^(-1/2)`, `ϕ_k(n) = (N + 1/2)^(-1/2) sin((2k - 1)π n / (2N + 1))` for `k > 0`,
and `ϕ_{-k}(n) = (N + 1/2)^(-1/2) cos(2kπ n / (2N + 1))` for `k > 0`. -/
@[expose] def eigMode1D (N : ℕ) (k n : {m : ℤ // m ∈ cube1D N}) : ℝ :=
  if k.1 = 0 then
    Real.sqrt (1 / (2 * (N : ℝ) + 1))
  else if 0 < k.1 then
    Real.sqrt (2 / (2 * (N : ℝ) + 1)) *
      Real.sin (((2 * (k.1 : ℝ) - 1) * Real.pi / (2 * (N : ℝ) + 1)) * (n.1 : ℝ))
  else
    Real.sqrt (2 / (2 * (N : ℝ) + 1)) *
      Real.cos (((2 * (-k.1 : ℝ)) * Real.pi / (2 * (N : ℝ) + 1)) * (n.1 : ℝ))

/-- Definitional unfolding of `eigMode1D`. -/
theorem eigMode1D_def (N : ℕ) (k n : {m : ℤ // m ∈ cube1D N}) :
    eigMode1D N k n =
      if k.1 = 0 then
        Real.sqrt (1 / (2 * (N : ℝ) + 1))
      else if 0 < k.1 then
        Real.sqrt (2 / (2 * (N : ℝ) + 1)) *
          Real.sin (((2 * (k.1 : ℝ) - 1) * Real.pi / (2 * (N : ℝ) + 1)) * (n.1 : ℝ))
      else
        Real.sqrt (2 / (2 * (N : ℝ) + 1)) *
          Real.cos (((2 * (-k.1 : ℝ)) * Real.pi / (2 * (N : ℝ) + 1)) * (n.1 : ℝ)) :=
  rfl

/-- Zero-mode evaluation of `eigMode1D`. -/
@[simp]
theorem eigMode1D_zero (N : ℕ) (n : {m : ℤ // m ∈ cube1D N}) :
    eigMode1D N ⟨0, (mem_cube1D_iff N 0).mpr ⟨by omega, by omega⟩⟩ n =
      Real.sqrt (1 / (2 * (N : ℝ) + 1)) := by
  simp [eigMode1D_def]

/-- Positive-frequency sine formula for `eigMode1D`. -/
theorem eigMode1D_of_pos (N : ℕ) {k : {m : ℤ // m ∈ cube1D N}} (hk : 0 < k.1)
    (n : {m : ℤ // m ∈ cube1D N}) :
    eigMode1D N k n =
      Real.sqrt (2 / (2 * (N : ℝ) + 1)) *
        Real.sin (((2 * (k.1 : ℝ) - 1) * Real.pi / (2 * (N : ℝ) + 1)) * (n.1 : ℝ)) := by
  rw [eigMode1D_def, ite_eq_right hk.ne', ite_eq_left hk]

/-- Negative-frequency cosine formula for `eigMode1D`. -/
theorem eigMode1D_of_neg (N : ℕ) {k : {m : ℤ // m ∈ cube1D N}} (hk : k.1 < 0)
    (n : {m : ℤ // m ∈ cube1D N}) :
    eigMode1D N k n =
      Real.sqrt (2 / (2 * (N : ℝ) + 1)) *
        Real.cos (((2 * (-k.1 : ℝ)) * Real.pi / (2 * (N : ℝ) + 1)) * (n.1 : ℝ)) := by
  rw [eigMode1D_def, ite_eq_right hk.ne, ite_eq_right (not_lt.mpr hk.le)]

/-- Exact bridge between `eigMode1D` and `Matrix.dctTwoMatrix`:
`eigMode1D N k n` equals `modeSign N k * dctTwoMatrix (2 * N + 1) ...`. -/
theorem eigMode1D_eq_modeSign_mul_dctTwoMatrix (N : ℕ) (k n : {m : ℤ // m ∈ cube1D N}) :
    eigMode1D N k n =
      modeSign N k *
        Matrix.dctTwoMatrix (2 * N + 1) (cube1DEquivFin N n) (modeIndexEquivFin N k) := by
  obtain ⟨hk1, hk2⟩ := (mem_cube1D_iff N k.1).mp k.2
  obtain ⟨hn1, hn2⟩ := (mem_cube1D_iff N n.1).mp n.2
  have hM_ne : (2 * (N : ℝ) + 1) ≠ 0 := by positivity
  have hj_cast : ((cube1DEquivFin N n).1 : ℝ) = (n.1 : ℝ) + (N : ℝ) := by
    rw [cube1DEquivFin_apply_val, ← Int.cast_natCast, Int.toNat_of_nonneg (by omega),
      Int.cast_add, Int.cast_natCast]
  by_cases hk0 : k.1 = 0
  · have hidx : modeIndexEquivFin N k = ⟨0, by omega⟩ := by
      ext; simp [modeIndexEquivFin, hk0]
    rw [eigMode1D_def, ite_eq_left hk0, modeSign_def, hk0, Int.natAbs_zero, pow_zero, one_mul,
      hidx, Matrix.dctTwoMatrix_apply, Matrix.discreteCosineMode_apply]
    simp
  · by_cases hkpos : 0 < k.1
    · obtain ⟨m, hm⟩ : ∃ m : ℕ, k.1 = (m : ℤ) ∧ 1 ≤ m :=
        ⟨k.1.toNat, (Int.toNat_of_nonneg hkpos.le).symm, by omega⟩
      have hidx_val : (modeIndexEquivFin N k).1 = 2 * m - 1 := by
        rw [modeIndexEquivFin_of_pos N hkpos]
        omega
      have hidx_ne : (modeIndexEquivFin N k).1 ≠ 0 := by omega
      have hnatAbs : k.1.natAbs = m := by
        rw [hm.1]
        exact Int.natAbs_natCast m
      rw [eigMode1D_of_pos N hkpos, modeSign_def, hnatAbs, Matrix.dctTwoMatrix_apply,
        ite_eq_right hidx_ne, Matrix.discreteCosineMode_apply, hidx_val, hj_cast]
      have hcast_idx : ((2 * m - 1 : ℕ) : ℝ) = 2 * (m : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      have hk_real : (k.1 : ℝ) = (m : ℝ) := by rw [hm.1]; norm_cast
      rw [hcast_idx, hk_real, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
      let θ : ℝ := ((2 * (m : ℝ) - 1) * Real.pi / (2 * (N : ℝ) + 1)) * (n.1 : ℝ)
      have harg :
          ((2 * ((n.1 : ℝ) + (N : ℝ)) + 1) * (2 * (m : ℝ) - 1) * Real.pi) /
            (2 * (2 * (N : ℝ) + 1)) =
          ((m - 1 : ℕ) : ℝ) * Real.pi + (Real.pi / 2 + θ) := by
        rw [Nat.cast_sub hm.2, Nat.cast_one]
        dsimp [θ]
        field_simp [hM_ne]
        ring
      have hcos_shift :
          Real.cos (((m - 1 : ℕ) : ℝ) * Real.pi + (Real.pi / 2 + θ)) =
            (-1 : ℝ) ^ m * Real.sin θ := by
        rw [Real.cos_add, Real.cos_nat_mul_pi, Real.sin_nat_mul_pi,
          Real.cos_add (Real.pi / 2) θ, Real.cos_pi_div_two, Real.sin_pi_div_two]
        have hp : (-1 : ℝ) ^ (m - 1) * (-Real.sin θ) = (-1 : ℝ) ^ m * Real.sin θ := by
          obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
          simp [pow_succ]
        linarith
      rw [harg, hcos_shift]
      have hsq : (-1 : ℝ) ^ m * ((-1 : ℝ) ^ m * Real.sin θ) = Real.sin θ := by
        rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul]
        norm_num
      change Real.sqrt (2 / (2 * (N : ℝ) + 1)) * Real.sin θ =
        (-1 : ℝ) ^ m * (Real.sqrt (2 / (2 * (N : ℝ) + 1)) * ((-1 : ℝ) ^ m * Real.sin θ))
      rw [mul_left_comm, hsq]
    · have hkneg : k.1 < 0 := lt_of_le_of_ne (not_lt.mp hkpos) hk0
      obtain ⟨m, hm⟩ : ∃ m : ℕ, k.1 = -(m : ℤ) ∧ 1 ≤ m :=
        ⟨(-k.1).toNat, by omega, by omega⟩
      have hidx_val : (modeIndexEquivFin N k).1 = 2 * m := by
        rw [modeIndexEquivFin_of_neg N hkneg]
        omega
      have hidx_ne : (modeIndexEquivFin N k).1 ≠ 0 := by omega
      have hnatAbs : k.1.natAbs = m := by
        rw [hm.1, Int.natAbs_neg, Int.natAbs_natCast]
      rw [eigMode1D_of_neg N hkneg, modeSign_def, hnatAbs, Matrix.dctTwoMatrix_apply,
        ite_eq_right hidx_ne, Matrix.discreteCosineMode_apply, hidx_val, hj_cast]
      have hcast_idx : ((2 * m : ℕ) : ℝ) = 2 * (m : ℝ) := by push_cast; ring
      have hk_real : (-k.1 : ℝ) = (m : ℝ) := by
        have : -k.1 = (m : ℤ) := by omega
        exact_mod_cast this
      rw [hcast_idx, hk_real, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
      let θ : ℝ := (2 * (m : ℝ) * Real.pi / (2 * (N : ℝ) + 1)) * (n.1 : ℝ)
      have harg :
          ((2 * ((n.1 : ℝ) + (N : ℝ)) + 1) * (2 * (m : ℝ)) * Real.pi) /
            (2 * (2 * (N : ℝ) + 1)) =
          (m : ℝ) * Real.pi + θ := by
        dsimp [θ]
        field_simp [hM_ne]
        ring
      have hcos_shift :
          Real.cos ((m : ℝ) * Real.pi + θ) = (-1 : ℝ) ^ m * Real.cos θ := by
        rw [Real.cos_add, Real.cos_nat_mul_pi, Real.sin_nat_mul_pi]
        ring
      rw [harg, hcos_shift]
      have hsq : (-1 : ℝ) ^ m * ((-1 : ℝ) ^ m * Real.cos θ) = Real.cos θ := by
        rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul]
        norm_num
      change Real.sqrt (2 / (2 * (N : ℝ) + 1)) * Real.cos θ =
        (-1 : ℝ) ^ m * (Real.sqrt (2 / (2 * (N : ℝ) + 1)) * ((-1 : ℝ) ^ m * Real.cos θ))
      rw [mul_left_comm, hsq]

/-- Pointwise bound on `eigMode1D`: `|eigMode1D N k n| ≤ √(2 / (2 N + 1))`. -/
theorem abs_eigMode1D_le (N : ℕ) (k n : {m : ℤ // m ∈ cube1D N}) :
    |eigMode1D N k n| ≤ Real.sqrt (2 / (2 * (N : ℝ) + 1)) := by
  rw [eigMode1D_def]
  have h12 : Real.sqrt (1 / (2 * (N : ℝ) + 1)) ≤ Real.sqrt (2 / (2 * (N : ℝ) + 1)) :=
    Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (by norm_num) (by positivity))
  split_ifs
  · rwa [abs_of_nonneg (Real.sqrt_nonneg _)]
  · rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_of_le_one_right (Real.sqrt_nonneg _) (Real.abs_sin_le_one _)
  · rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_of_le_one_right (Real.sqrt_nonneg _) (Real.abs_cos_le_one _)

/-- 1D eigenmode orthonormality: `∑_{n ∈ S_N^1} ϕ_k(n) ϕ_l(n) = δ_{k, l}`. -/
theorem sum_eigMode1D_mul_eq_ite (N : ℕ) (k l : {m : ℤ // m ∈ cube1D N}) :
    (∑ n : {m : ℤ // m ∈ cube1D N}, eigMode1D N k n * eigMode1D N l n) =
      if k = l then 1 else 0 := by
  simp_rw [eigMode1D_eq_modeSign_mul_dctTwoMatrix]
  have hfactor :
      (∑ n : {m : ℤ // m ∈ cube1D N},
        (modeSign N k *
          Matrix.dctTwoMatrix (2 * N + 1) (cube1DEquivFin N n) (modeIndexEquivFin N k)) *
        (modeSign N l *
          Matrix.dctTwoMatrix (2 * N + 1) (cube1DEquivFin N n) (modeIndexEquivFin N l))) =
      (modeSign N k * modeSign N l) *
        ∑ j : Fin (2 * N + 1),
          (Matrix.dctTwoMatrix (2 * N + 1))ᵀ (modeIndexEquivFin N k) j *
            Matrix.dctTwoMatrix (2 * N + 1) j (modeIndexEquivFin N l) := by
    rw [← (cube1DEquivFin N).sum_comp, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.transpose_apply]
    ring
  rw [hfactor]
  have horth :
      (∑ j : Fin (2 * N + 1),
        (Matrix.dctTwoMatrix (2 * N + 1))ᵀ (modeIndexEquivFin N k) j *
          Matrix.dctTwoMatrix (2 * N + 1) j (modeIndexEquivFin N l)) =
      if modeIndexEquivFin N k = modeIndexEquivFin N l then 1 else 0 := by
    have h := congrFun (congrFun (Matrix.dctTwoMatrix_transpose_mul_self (2 * N + 1))
      (modeIndexEquivFin N k)) (modeIndexEquivFin N l)
    simpa [Matrix.mul_apply, Matrix.one_apply] using h
  rw [horth]
  by_cases hkl : k = l
  · subst hkl
    simp
  · have hne : modeIndexEquivFin N k ≠ modeIndexEquivFin N l :=
      fun h ↦ hkl ((modeIndexEquivFin N).injective h)
    simp [hkl, hne]

/-- 1D eigenmode completeness: `∑_{k ∈ S_N^1} ϕ_k(m) ϕ_k(n) = δ_{m, n}`. -/
theorem sum_eigMode1D_dual_eq_ite (N : ℕ) (m n : {m : ℤ // m ∈ cube1D N}) :
    (∑ k : {m : ℤ // m ∈ cube1D N}, eigMode1D N k m * eigMode1D N k n) =
      if m = n then 1 else 0 := by
  simp_rw [eigMode1D_eq_modeSign_mul_dctTwoMatrix]
  have hfactor :
      (∑ k : {m : ℤ // m ∈ cube1D N},
        (modeSign N k *
          Matrix.dctTwoMatrix (2 * N + 1) (cube1DEquivFin N m) (modeIndexEquivFin N k)) *
        (modeSign N k *
          Matrix.dctTwoMatrix (2 * N + 1) (cube1DEquivFin N n) (modeIndexEquivFin N k))) =
      ∑ r : Fin (2 * N + 1),
        Matrix.dctTwoMatrix (2 * N + 1) (cube1DEquivFin N m) r *
          (Matrix.dctTwoMatrix (2 * N + 1))ᵀ r (cube1DEquivFin N n) := by
    rw [← (modeIndexEquivFin N).sum_comp (fun r : Fin (2 * N + 1) ↦
      Matrix.dctTwoMatrix (2 * N + 1) (cube1DEquivFin N m) r *
        (Matrix.dctTwoMatrix (2 * N + 1))ᵀ r (cube1DEquivFin N n))]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hs := modeSign_mul_self N k
    rw [Matrix.transpose_apply]
    calc
      (modeSign N k *
          Matrix.dctTwoMatrix (2 * N + 1) (cube1DEquivFin N m) (modeIndexEquivFin N k)) *
        (modeSign N k *
          Matrix.dctTwoMatrix (2 * N + 1) (cube1DEquivFin N n) (modeIndexEquivFin N k))
        = (modeSign N k * modeSign N k) *
            (Matrix.dctTwoMatrix (2 * N + 1) (cube1DEquivFin N m) (modeIndexEquivFin N k) *
              Matrix.dctTwoMatrix (2 * N + 1) (cube1DEquivFin N n) (modeIndexEquivFin N k)) := by
          ring
      _ = Matrix.dctTwoMatrix (2 * N + 1) (cube1DEquivFin N m) (modeIndexEquivFin N k) *
            Matrix.dctTwoMatrix (2 * N + 1) (cube1DEquivFin N n) (modeIndexEquivFin N k) := by
          rw [hs, one_mul]
  rw [hfactor]
  have hcomp :
      (∑ r : Fin (2 * N + 1),
        Matrix.dctTwoMatrix (2 * N + 1) (cube1DEquivFin N m) r *
          (Matrix.dctTwoMatrix (2 * N + 1))ᵀ r (cube1DEquivFin N n)) =
      if cube1DEquivFin N m = cube1DEquivFin N n then 1 else 0 := by
    have h := congrFun (congrFun (Matrix.dctTwoMatrix_mul_transpose (2 * N + 1))
      (cube1DEquivFin N m)) (cube1DEquivFin N n)
    simpa [Matrix.mul_apply, Matrix.one_apply] using h
  rw [hcomp]
  by_cases hmn : m = n
  · subst hmn; simp
  · have hne : cube1DEquivFin N m ≠ cube1DEquivFin N n :=
      fun h ↦ hmn ((cube1DEquivFin N).injective h)
    simp [hmn, hne]

/-- One-dimensional Neumann Laplacian eigenvalue `λ_k` for `k ∈ S_N^1`. -/
@[expose] def eigVal1D (N : ℕ) (k : {k : ℤ // k ∈ cube1D N}) : ℝ :=
  Matrix.neumannLaplacian1DEig (2 * N + 1) (modeIndexEquivFin N k)

/-- Definitional unfolding of `eigVal1D`. -/
theorem eigVal1D_def (N : ℕ) (k : {k : ℤ // k ∈ cube1D N}) :
    eigVal1D N k = Matrix.neumannLaplacian1DEig (2 * N + 1) (modeIndexEquivFin N k) :=
  rfl

/-- Zero-frequency eigenvalue vanishes: `λ_0 = 0`. -/
@[simp]
theorem eigVal1D_zero (N : ℕ) :
    eigVal1D N ⟨0, (mem_cube1D_iff N 0).mpr ⟨by omega, by omega⟩⟩ = 0 := by
  rw [eigVal1D_def, modeIndexEquivFin_zero]
  change Matrix.neumannLaplacian1DEig (2 * N + 1) 0 = 0
  exact Matrix.neumannLaplacian1DEig_zero (2 * N + 1)

/-- Nonnegativity of `eigVal1D`. -/
theorem eigVal1D_nonneg (N : ℕ) (k : {k : ℤ // k ∈ cube1D N}) : 0 ≤ eigVal1D N k :=
  Matrix.neumannLaplacian1DEig_nonneg (2 * N + 1) (modeIndexEquivFin N k)

/-- Positivity of `eigVal1D` for `k ≠ 0`. -/
theorem eigVal1D_pos_of_ne_zero (N : ℕ) {k : {k : ℤ // k ∈ cube1D N}} (hk : k.1 ≠ 0) :
    0 < eigVal1D N k := by
  have hidx : modeIndexEquivFin N k ≠ 0 := by
    intro h
    have hv := congrArg Fin.val h
    obtain ⟨hk1, hk2⟩ := (mem_cube1D_iff N k.1).mp k.2
    by_cases hkpos : 0 < k.1
    · rw [modeIndexEquivFin_of_pos N hkpos, Fin.val_zero] at hv
      omega
    · have hkneg : k.1 < 0 := lt_of_le_of_ne (not_lt.mp hkpos) hk
      rw [modeIndexEquivFin_of_neg N hkneg, Fin.val_zero] at hv
      omega
  exact Matrix.neumannLaplacian1DEig_pos_of_ne_zero hidx

/-- Strict spectral upper bound `eigVal1D N k < 4`. -/
theorem eigVal1D_lt_four (N : ℕ) (k : {k : ℤ // k ∈ cube1D N}) : eigVal1D N k < 4 :=
  Matrix.neumannLaplacian1DEig_lt_four (2 * N + 1) (modeIndexEquivFin N k)

/-- Upper bound `λ_k ≤ ((2k - 1)π / (2N + 1))^2` for `k > 0` (eq. (4.10)). -/
theorem eigVal1D_le_sq_of_pos (N : ℕ) {k : {k : ℤ // k ∈ cube1D N}} (hk : 0 < k.1) :
    eigVal1D N k ≤ (((2 * (k.1 : ℝ) - 1) * Real.pi) / (2 * (N : ℝ) + 1)) ^ 2 := by
  rw [eigVal1D_def, Matrix.neumannLaplacian1DEig_def]
  have hidx : ((modeIndexEquivFin N k).1 : ℝ) = 2 * (k.1 : ℝ) - 1 := by
    rw [modeIndexEquivFin_of_pos N hk, ← Int.cast_natCast, Int.toNat_of_nonneg (by omega),
      Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_one]
  rw [hidx]
  have hcastM : ((2 * N + 1 : ℕ) : ℝ) = 2 * (N : ℝ) + 1 := by push_cast; ring
  rw [hcastM]
  let x : ℝ := (2 * (k.1 : ℝ) - 1) * Real.pi / (2 * (N : ℝ) + 1)
  have hx_nn : 0 ≤ x := by
    have hk1 : (1 : ℝ) ≤ (k.1 : ℝ) := by exact_mod_cast hk
    have h2k : (0 : ℝ) ≤ 2 * (k.1 : ℝ) - 1 := by linarith
    dsimp [x]
    positivity
  have hsin_le : Real.sin (x / 2) ≤ x / 2 := Real.sin_le (by positivity)
  have hsin_nn : 0 ≤ Real.sin (x / 2) := by
    refine Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) ?_
    dsimp [x]
    have hk_le : (k.1 : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast ((mem_cube1D_iff N k.1).mp k.2).2
    rw [div_div, div_le_iff₀ (by positivity)]
    nlinarith [Real.pi_pos]
  have harg : (2 * (k.1 : ℝ) - 1) * Real.pi / (2 * (2 * (N : ℝ) + 1)) = x / 2 := by
    dsimp [x]
    field_simp
  rw [harg]
  have hsq : Real.sin (x / 2) ^ 2 ≤ (x / 2) ^ 2 := by nlinarith
  nlinarith

/-- Jordan lower bound on 1D eigenvalues: `4 k^2 / (2 N + 1)^2 ≤ λ_k` for all `k ∈ S_N^1`. -/
theorem eigVal1D_ge_four_mul_sq_div (N : ℕ) (k : {k : ℤ // k ∈ cube1D N}) :
    4 * (k.1 : ℝ) ^ 2 / (2 * (N : ℝ) + 1) ^ 2 ≤ eigVal1D N k := by
  obtain ⟨hk1, hk2⟩ := (mem_cube1D_iff N k.1).mp k.2
  have hr_ge : k.1.natAbs ≤ (modeIndexEquivFin N k).1 := by
    by_cases hk0 : k.1 = 0
    · simp [hk0]
    · by_cases hkpos : 0 < k.1
      · rw [modeIndexEquivFin_of_pos N hkpos]; omega
      · have hkneg : k.1 < 0 := lt_of_le_of_ne (not_lt.mp hkpos) hk0
        rw [modeIndexEquivFin_of_neg N hkneg]; omega
  have hr_lt : (modeIndexEquivFin N k).1 < 2 * N + 1 := (modeIndexEquivFin N k).isLt
  have hM_pos : (0 : ℝ) < 2 * (N : ℝ) + 1 := by positivity
  let θ : ℝ := ((modeIndexEquivFin N k).1 : ℝ) * Real.pi / (2 * (2 * (N : ℝ) + 1))
  have hθ_nn : 0 ≤ θ := by dsimp [θ]; positivity
  have hθ_le : θ ≤ Real.pi / 2 := by
    dsimp [θ]
    rw [div_le_div_iff₀ (by positivity) two_pos]
    have hr_le : ((modeIndexEquivFin N k).1 : ℝ) ≤ 2 * (N : ℝ) + 1 := by exact_mod_cast hr_lt.le
    nlinarith [Real.pi_pos]
  have hjordan : (2 / Real.pi) * θ ≤ Real.sin θ := Real.mul_le_sin hθ_nn hθ_le
  have h2pi_eq : (2 / Real.pi) * θ = ((modeIndexEquivFin N k).1 : ℝ) / (2 * (N : ℝ) + 1) := by
    dsimp [θ]
    field_simp [Real.pi_pos.ne', hM_pos.ne']
  have habs_le : |(k.1 : ℝ)| / (2 * (N : ℝ) + 1) ≤ Real.sin θ := by
    have hnat : |(k.1 : ℝ)| = (k.1.natAbs : ℝ) := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    have hle1 : |(k.1 : ℝ)| / (2 * (N : ℝ) + 1) ≤
        ((modeIndexEquivFin N k).1 : ℝ) / (2 * (N : ℝ) + 1) := by
      rw [hnat]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hr_ge) hM_pos.le
    linarith [h2pi_eq, hjordan]
  have hratio_nn : 0 ≤ |(k.1 : ℝ)| / (2 * (N : ℝ) + 1) := by positivity
  have hsq : (|(k.1 : ℝ)| / (2 * (N : ℝ) + 1)) ^ 2 ≤ Real.sin θ ^ 2 := by nlinarith
  rw [eigVal1D_def, Matrix.neumannLaplacian1DEig_def]
  have hcastM : ((2 * N + 1 : ℕ) : ℝ) = 2 * (N : ℝ) + 1 := by push_cast; ring
  rw [hcastM]
  change 4 * (k.1 : ℝ) ^ 2 / (2 * (N : ℝ) + 1) ^ 2 ≤ 4 * Real.sin θ ^ 2
  have hsq_id : 4 * (k.1 : ℝ) ^ 2 / (2 * (N : ℝ) + 1) ^ 2 =
      4 * (|(k.1 : ℝ)| / (2 * (N : ℝ) + 1)) ^ 2 := by
    rw [div_pow, sq_abs]; ring
  rw [hsq_id]
  linarith

/-- `d`-dimensional tensor-product Neumann Laplacian eigenfunction `φ_k(x) = ∏_{i=1}^d ϕ_{k_i}(x_i)`
(eq. (2.2)). -/
@[expose] def eigMode {d N : ℕ} (k x : CubePoint d N) : ℝ :=
  ∏ i : Fin d, eigMode1D N (k.coord i) (x.coord i)

/-- Definitional unfolding of `eigMode`. -/
theorem eigMode_def {d N : ℕ} (k x : CubePoint d N) :
    eigMode k x = ∏ i : Fin d, eigMode1D N (k.coord i) (x.coord i) :=
  rfl

/-- Constant zero-mode eigenfunction `φ_0(x) = (2 N + 1)^(-d/2)`. -/
theorem eigMode_zero_left (d N : ℕ) (x : CubePoint d N) :
    eigMode (CubePoint.zero d N) x = (Real.sqrt (1 / (2 * (N : ℝ) + 1))) ^ d := by
  rw [eigMode_def]
  have hterm : ∀ i : Fin d,
      eigMode1D N ((CubePoint.zero d N).coord i) (x.coord i) =
        Real.sqrt (1 / (2 * (N : ℝ) + 1)) := fun i ↦ by
    have hc : (CubePoint.zero d N).coord i =
        ⟨0, (mem_cube1D_iff N 0).mpr ⟨by omega, by omega⟩⟩ := by
      ext; rfl
    rw [hc, eigMode1D_zero]
  simp_rw [hterm, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Pointwise bound on `eigMode`: `|φ_k(x)| ≤ (√(2 / (2 N + 1)))^d`. -/
theorem abs_eigMode_le {d N : ℕ} (k x : CubePoint d N) :
    |eigMode k x| ≤ (Real.sqrt (2 / (2 * (N : ℝ) + 1))) ^ d := by
  rw [eigMode_def, Finset.abs_prod]
  calc
    ∏ i : Fin d, |eigMode1D N (k.coord i) (x.coord i)|
      ≤ ∏ _i : Fin d, Real.sqrt (2 / (2 * (N : ℝ) + 1)) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) (fun i _ ↦ abs_eigMode1D_le N _ _)
    _ = (Real.sqrt (2 / (2 * (N : ℝ) + 1))) ^ d := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Orthonormality of `eigMode` on `S_N^d`: `∑_{x ∈ S_N^d} φ_k(x) φ_l(x) = δ_{k, l}`. -/
theorem sum_eigMode_mul_eq_ite {d N : ℕ} (k l : CubePoint d N) :
    (∑ x : CubePoint d N, eigMode k x * eigMode l x) = if k = l then 1 else 0 := by
  simp_rw [eigMode_def, ← Finset.prod_mul_distrib]
  let e : CubePoint d N ≃ (Fin d → {m : ℤ // m ∈ cube1D N}) :=
    { toFun := fun x i ↦ x.coord i
      invFun := fun p ↦ ⟨fun i ↦ (p i).1,
        (mem_cube_iff d N _).mpr fun i ↦ (mem_cube1D_iff N _).mp (p i).2⟩
      left_inv := fun x ↦ by ext i; rfl
      right_inv := fun p ↦ by ext i; rfl }
  have hreindex :
      (∑ x : CubePoint d N, ∏ i : Fin d, eigMode1D N (k.coord i) (x.coord i) *
        eigMode1D N (l.coord i) (x.coord i)) =
      ∑ p : Fin d → {m : ℤ // m ∈ cube1D N},
        ∏ i : Fin d, eigMode1D N (k.coord i) (p i) * eigMode1D N (l.coord i) (p i) := by
    rw [← e.sum_comp (fun p : Fin d → {m : ℤ // m ∈ cube1D N} ↦
      ∏ i : Fin d, eigMode1D N (k.coord i) (p i) * eigMode1D N (l.coord i) (p i))]
    rfl
  rw [hreindex, ← Fintype.prod_sum
    (fun i m ↦ eigMode1D N (k.coord i) m * eigMode1D N (l.coord i) m)]
  simp_rw [sum_eigMode1D_mul_eq_ite]
  by_cases hkl : k = l
  · subst hkl
    simp
  · have hex : ∃ i : Fin d, k.coord i ≠ l.coord i := by
      by_contra hall
      push Not at hall
      apply hkl
      ext i
      exact congrArg Subtype.val (hall i)
    obtain ⟨i, hi⟩ := hex
    rw [ite_eq_right hkl]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

/-- Completeness of `eigMode` on `S_N^d`: `∑_{k ∈ S_N^d} φ_k(x) φ_k(y) = δ_{x, y}`. -/
theorem sum_eigMode_dual_eq_ite {d N : ℕ} (x y : CubePoint d N) :
    (∑ k : CubePoint d N, eigMode k x * eigMode k y) = if x = y then 1 else 0 := by
  simp_rw [eigMode_def, ← Finset.prod_mul_distrib]
  let e : CubePoint d N ≃ (Fin d → {m : ℤ // m ∈ cube1D N}) :=
    { toFun := fun k i ↦ k.coord i
      invFun := fun p ↦ ⟨fun i ↦ (p i).1,
        (mem_cube_iff d N _).mpr fun i ↦ (mem_cube1D_iff N _).mp (p i).2⟩
      left_inv := fun k ↦ by ext i; rfl
      right_inv := fun p ↦ by ext i; rfl }
  have hreindex :
      (∑ k : CubePoint d N, ∏ i : Fin d, eigMode1D N (k.coord i) (x.coord i) *
        eigMode1D N (k.coord i) (y.coord i)) =
      ∑ p : Fin d → {m : ℤ // m ∈ cube1D N},
        ∏ i : Fin d, eigMode1D N (p i) (x.coord i) * eigMode1D N (p i) (y.coord i) := by
    rw [← e.sum_comp (fun p : Fin d → {m : ℤ // m ∈ cube1D N} ↦
      ∏ i : Fin d, eigMode1D N (p i) (x.coord i) * eigMode1D N (p i) (y.coord i))]
    rfl
  rw [hreindex, ← Fintype.prod_sum
    (fun i m ↦ eigMode1D N m (x.coord i) * eigMode1D N m (y.coord i))]
  simp_rw [sum_eigMode1D_dual_eq_ite]
  by_cases hxy : x = y
  · subst hxy
    simp
  · have hex : ∃ i : Fin d, x.coord i ≠ y.coord i := by
      by_contra hall
      push Not at hall
      apply hxy
      ext i
      exact congrArg Subtype.val (hall i)
    obtain ⟨i, hi⟩ := hex
    rw [ite_eq_right hxy]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

/-- Every nonzero eigenmode has zero sum over `S_N^d`: `∑_{x ∈ S_N^d} φ_k(x) = 0` for `k ≠ 0`. -/
theorem sum_eigMode_eq_zero_of_ne_zero {d N : ℕ} {k : CubePoint d N}
    (hk : k ≠ CubePoint.zero d N) :
    (∑ x : CubePoint d N, eigMode k x) = 0 := by
  let c : ℝ := (Real.sqrt (1 / (2 * (N : ℝ) + 1))) ^ d
  have hc_pos : 0 < c := by positivity
  have horth := sum_eigMode_mul_eq_ite k (CubePoint.zero d N)
  rw [ite_eq_right hk] at horth
  have hmul : (∑ x : CubePoint d N, eigMode k x) * c = 0 := by
    rw [Finset.sum_mul]
    simpa only [c, eigMode_zero_left] using horth
  exact (mul_eq_zero.mp hmul).resolve_right hc_pos.ne'

/-- `d`-dimensional Neumann Laplacian eigenvalue `λ_k = ∑_{i=1}^d λ_{k_i}` (eq. (2.3)). -/
@[expose] def eigVal {d N : ℕ} (k : CubePoint d N) : ℝ :=
  ∑ i : Fin d, eigVal1D N (k.coord i)

/-- Definitional unfolding of `eigVal`. -/
theorem eigVal_def {d N : ℕ} (k : CubePoint d N) :
    eigVal k = ∑ i : Fin d, eigVal1D N (k.coord i) :=
  rfl

/-- Zero-frequency eigenvalue vanishes: `λ_0 = 0`. -/
@[simp]
theorem eigVal_zero (d N : ℕ) : eigVal (CubePoint.zero d N) = 0 := by
  rw [eigVal_def]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hc : (CubePoint.zero d N).coord i =
      ⟨0, (mem_cube1D_iff N 0).mpr ⟨by omega, by omega⟩⟩ := by
    ext; rfl
  rw [hc, eigVal1D_zero]

/-- Nonnegativity of `eigVal`. -/
theorem eigVal_nonneg {d N : ℕ} (k : CubePoint d N) : 0 ≤ eigVal k :=
  Finset.sum_nonneg fun i _ ↦ eigVal1D_nonneg N (k.coord i)

/-- Nonzero mode index set `I_{N,d} \ {0} = S_N^d \ {0}`. -/
abbrev NonzeroMode (d N : ℕ) : Type :=
  {k : CubePoint d N // k ≠ CubePoint.zero d N}

/-- Cardinality of `NonzeroMode d N`: `N(d) = (2 N + 1)^d - 1`. -/
theorem card_nonzeroMode (d N : ℕ) : Fintype.card (NonzeroMode d N) = (2 * N + 1) ^ d - 1 := by
  classical
  rw [Fintype.card_subtype_compl, card_cubePoint]
  have h1 : Fintype.card {k : CubePoint d N // k = CubePoint.zero d N} = 1 :=
    Fintype.card_eq_one_iff.mpr ⟨⟨CubePoint.zero d N, rfl⟩, fun ⟨x, hx⟩ ↦ Subtype.ext hx⟩
  rw [h1]

/-- Strict positivity of `eigVal` on `NonzeroMode`: `0 < λ_k` for `k ≠ 0`. -/
theorem eigVal_pos_of_ne_zero {d N : ℕ} {k : CubePoint d N} (hk : k ≠ CubePoint.zero d N) :
    0 < eigVal k := by
  have hex : ∃ i : Fin d, (k.coord i).1 ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hk
    ext i
    exact hall i
  obtain ⟨i, hi⟩ := hex
  rw [eigVal_def]
  exact Finset.sum_pos' (fun j _ ↦ eigVal1D_nonneg N _)
    ⟨i, Finset.mem_univ i, eigVal1D_pos_of_ne_zero N hi⟩

/-- Strict positivity of `eigVal k.1` for `k : NonzeroMode d N`. -/
theorem eigVal_nonzeroMode_pos {d N : ℕ} (k : NonzeroMode d N) : 0 < eigVal k.1 :=
  eigVal_pos_of_ne_zero k.2

/-- Strict spectral upper bound `λ_k < 4 d` for `k : NonzeroMode d N`. -/
theorem eigVal_nonzeroMode_lt_four_mul {d N : ℕ} (k : NonzeroMode d N) :
    eigVal k.1 < 4 * (d : ℝ) := by
  have hd_pos : 0 < d := by
    by_contra hd0
    have h0 : d = 0 := by omega
    subst h0
    exact k.2 (Subsingleton.elim _ _)
  have hne : (Finset.univ : Finset (Fin d)).Nonempty :=
    ⟨⟨0, hd_pos⟩, Finset.mem_univ _⟩
  rw [eigVal_def]
  calc
    (∑ i : Fin d, eigVal1D N (k.1.coord i))
      < ∑ _i : Fin d, (4 : ℝ) :=
        Finset.sum_lt_sum_of_nonempty hne fun i _ ↦ eigVal1D_lt_four N _
    _ = 4 * (d : ℝ) := by simp [mul_comm]

/-- Fourier coefficient `f̂_k = ∑_{x ∈ S_N^d} φ_k(x) • f(x) ∈ ℝ^D` of a field `f`. -/
@[expose] def modeCoeff {d D N : ℕ} (f : FieldSpace d D N) (k : CubePoint d N) :
    EuclideanSpace ℝ (Fin D) :=
  ∑ x : CubePoint d N, eigMode k x • f x

/-- Definitional unfolding of `modeCoeff`. -/
theorem modeCoeff_def {d D N : ℕ} (f : FieldSpace d D N) (k : CubePoint d N) :
    modeCoeff f k = ∑ x : CubePoint d N, eigMode k x • f x :=
  rfl

/-- Fourier inversion on `FieldSpace`: `f(x) = ∑_{k ∈ S_N^d} φ_k(x) • f̂_k`. -/
theorem eq_sum_modeCoeff {d D N : ℕ} (f : FieldSpace d D N) (x : CubePoint d N) :
    f x = ∑ k : CubePoint d N, eigMode k x • modeCoeff f k := by
  simp_rw [modeCoeff_def, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  have hinner : ∀ y : CubePoint d N,
      (∑ k : CubePoint d N, (eigMode k x * eigMode k y) • f y) =
        if y = x then f x else 0 := fun y ↦ by
    simp_rw [mul_comm (eigMode _ x) (eigMode _ y)]
    rw [← Finset.sum_smul, sum_eigMode_dual_eq_ite]
    split_ifs with hyx
    · subst hyx; simp
    · simp
  simp_rw [hinner, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- Parseval identity for `fieldInner`: `(f, g) = ∑_{k ∈ S_N^d} f̂_k · ĝ_k`. -/
theorem fieldInner_eq_sum_modeCoeff {d D N : ℕ} (f g : FieldSpace d D N) :
    fieldInner f g =
      ∑ k : CubePoint d N,
        @inner ℝ (EuclideanSpace ℝ (Fin D)) _ (modeCoeff f k) (modeCoeff g k) := by
  rw [fieldInner_def]
  conv_lhs =>
    arg 2; ext x
    rw [eq_sum_modeCoeff f x, eq_sum_modeCoeff g x]
  simp_rw [sum_inner, inner_sum, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_comm]
  have hl : ∀ l : CubePoint d N,
      (∑ x : CubePoint d N,
        eigMode k x * (eigMode l x * @inner ℝ _ _ (modeCoeff f k) (modeCoeff g l))) =
      if l = k then @inner ℝ _ _ (modeCoeff f k) (modeCoeff g k) else 0 := fun l ↦ by
    have hfactor :
        (∑ x : CubePoint d N,
          eigMode k x * (eigMode l x * @inner ℝ _ _ (modeCoeff f k) (modeCoeff g l))) =
        (∑ x : CubePoint d N, eigMode k x * eigMode l x) *
          @inner ℝ _ _ (modeCoeff f k) (modeCoeff g l) := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun x _ ↦ by ring
    rw [hfactor, sum_eigMode_mul_eq_ite]
    by_cases hlk : l = k
    · subst hlk; simp
    · rw [ite_eq_right (Ne.symm hlk), ite_eq_right hlk, zero_mul]
  simp_rw [hl, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private lemma sum_step_1D_eq_sum_eigVal1D {D N : ℕ}
    (u v : {m : ℤ // m ∈ cube1D N} → EuclideanSpace ℝ (Fin D)) :
    (∑ j : Fin (2 * N + 1),
      if h : j.1 < 2 * N then
        @inner ℝ (EuclideanSpace ℝ (Fin D)) _
          (u ((cube1DEquivFin N).symm ⟨j.1 + 1, by omega⟩) - u ((cube1DEquivFin N).symm j))
          (v ((cube1DEquivFin N).symm ⟨j.1 + 1, by omega⟩) - v ((cube1DEquivFin N).symm j))
      else 0) =
    ∑ k : {m : ℤ // m ∈ cube1D N},
      eigVal1D N k *
        @inner ℝ (EuclideanSpace ℝ (Fin D)) _
          (∑ n : {m : ℤ // m ∈ cube1D N}, eigMode1D N k n • u n)
          (∑ n : {m : ℤ // m ∈ cube1D N}, eigMode1D N k n • v n) := by
  let M := 2 * N + 1
  let u' : Fin M → EuclideanSpace ℝ (Fin D) := fun j ↦ u ((cube1DEquivFin N).symm j)
  let v' : Fin M → EuclideanSpace ℝ (Fin D) := fun j ↦ v ((cube1DEquivFin N).symm j)
  have hlhs_coord :
      (∑ j : Fin M,
        if h : j.1 < 2 * N then
          @inner ℝ (EuclideanSpace ℝ (Fin D)) _
            (u' ⟨j.1 + 1, by omega⟩ - u' j) (v' ⟨j.1 + 1, by omega⟩ - v' j)
        else 0) =
      ∑ c : Fin D,
        dotProduct (fun j : Fin M ↦ u' j c)
          (Matrix.neumannLaplacian1D M *ᵥ (fun j : Fin M ↦ v' j c)) := by
    have hinner_coord : ∀ j : Fin M,
        (if h : j.1 < 2 * N then
          @inner ℝ (EuclideanSpace ℝ (Fin D)) _
            (u' ⟨j.1 + 1, by omega⟩ - u' j) (v' ⟨j.1 + 1, by omega⟩ - v' j)
        else 0) =
        ∑ c : Fin D,
          if h : j.1 < 2 * N then
            (u' ⟨j.1 + 1, by omega⟩ c - u' j c) * (v' ⟨j.1 + 1, by omega⟩ c - v' j c)
          else 0 := fun j ↦ by
      split_ifs
      · rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
        exact Finset.sum_congr rfl fun c _ ↦ by simp [mul_comm]
      · simp
    simp_rw [hinner_coord]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [Matrix.neumannLaplacian1D_eq_diff_transpose_mul_diff, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct]
    simp_rw [Matrix.neumannDiffMatrix_mulVec]
    have hsplit :
        (∑ j : Fin M,
          if h : j.1 < 2 * N then
            (u' ⟨j.1 + 1, by omega⟩ c - u' j c) * (v' ⟨j.1 + 1, by omega⟩ c - v' j c)
          else 0) =
        ∑ r : Fin (M - 1),
          (u' ⟨r.1 + 1, by omega⟩ c - u' ⟨r.1, by omega⟩ c) *
            (v' ⟨r.1 + 1, by omega⟩ c - v' ⟨r.1, by omega⟩ c) := by
      rw [← Finset.sum_subset (Finset.filter_subset (fun j : Fin M ↦ j.1 < 2 * N) Finset.univ)]
      · refine Finset.sum_bij (fun j hj ↦ ⟨j.1, by
          have := (Finset.mem_filter.mp hj).2; omega⟩) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro j₁ hj₁ j₂ hj₂ h
          exact Fin.ext (Fin.mk.inj h)
        · intro r _
          refine ⟨⟨r.1, by dsimp [M]; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [M]; omega⟩, by ext; rfl⟩
        · intro j hj
          have hlt : j.1 < 2 * N := (Finset.mem_filter.mp hj).2
          rw [dite_eq_left hlt]
      · intro j _ hj
        have hnot : ¬ j.1 < 2 * N := fun hlt ↦
          hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
        exact dite_eq_right hnot
    exact hsplit
  have hrhs_coord :
      (∑ k : {m : ℤ // m ∈ cube1D N},
        eigVal1D N k *
          @inner ℝ (EuclideanSpace ℝ (Fin D)) _
            (∑ n : {m : ℤ // m ∈ cube1D N}, eigMode1D N k n • u n)
            (∑ n : {m : ℤ // m ∈ cube1D N}, eigMode1D N k n • v n)) =
      ∑ c : Fin D,
        ∑ r : Fin M,
          Matrix.neumannLaplacian1DEig M r *
            ((Matrix.dctTwoMatrix M)ᵀ *ᵥ fun j : Fin M ↦ u' j c) r *
            ((Matrix.dctTwoMatrix M)ᵀ *ᵥ fun j : Fin M ↦ v' j c) r := by
    have hterm : ∀ k : {m : ℤ // m ∈ cube1D N},
        eigVal1D N k *
          @inner ℝ (EuclideanSpace ℝ (Fin D)) _
            (∑ n : {m : ℤ // m ∈ cube1D N}, eigMode1D N k n • u n)
            (∑ n : {m : ℤ // m ∈ cube1D N}, eigMode1D N k n • v n) =
        ∑ c : Fin D,
          Matrix.neumannLaplacian1DEig M (modeIndexEquivFin N k) *
            ((Matrix.dctTwoMatrix M)ᵀ *ᵥ fun j : Fin M ↦ u' j c) (modeIndexEquivFin N k) *
            ((Matrix.dctTwoMatrix M)ᵀ *ᵥ fun j : Fin M ↦ v' j c) (modeIndexEquivFin N k) := by
      intro k
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      have hc_u :
          (∑ n : {m : ℤ // m ∈ cube1D N}, eigMode1D N k n • u n) c =
            modeSign N k * ((Matrix.dctTwoMatrix M)ᵀ *ᵥ fun j : Fin M ↦ u' j c)
              (modeIndexEquivFin N k) := by
        rw [WithLp.ofLp_sum, Finset.sum_apply]
        simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
          eigMode1D_eq_modeSign_mul_dctTwoMatrix, Matrix.mulVec, dotProduct,
          Matrix.transpose_apply]
        rw [← (cube1DEquivFin N).sum_comp, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp [M, u']
        rw [Equiv.symm_apply_apply]
        ring
      have hc_v :
          (∑ n : {m : ℤ // m ∈ cube1D N}, eigMode1D N k n • v n) c =
            modeSign N k * ((Matrix.dctTwoMatrix M)ᵀ *ᵥ fun j : Fin M ↦ v' j c)
              (modeIndexEquivFin N k) := by
        rw [WithLp.ofLp_sum, Finset.sum_apply]
        simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
          eigMode1D_eq_modeSign_mul_dctTwoMatrix, Matrix.mulVec, dotProduct,
          Matrix.transpose_apply]
        rw [← (cube1DEquivFin N).sum_comp, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp [M, v']
        rw [Equiv.symm_apply_apply]
        ring
      have hs := modeSign_mul_self N k
      simp only [star_trivial]
      rw [hc_u, hc_v, eigVal1D_def]
      calc
        Matrix.neumannLaplacian1DEig M (modeIndexEquivFin N k) *
            ((modeSign N k *
                ((Matrix.dctTwoMatrix M)ᵀ *ᵥ fun j : Fin M ↦ v' j c) (modeIndexEquivFin N k)) *
              (modeSign N k *
                ((Matrix.dctTwoMatrix M)ᵀ *ᵥ fun j : Fin M ↦ u' j c) (modeIndexEquivFin N k)))
          = (modeSign N k * modeSign N k) *
              (Matrix.neumannLaplacian1DEig M (modeIndexEquivFin N k) *
                ((Matrix.dctTwoMatrix M)ᵀ *ᵥ fun j : Fin M ↦ u' j c) (modeIndexEquivFin N k) *
                ((Matrix.dctTwoMatrix M)ᵀ *ᵥ fun j : Fin M ↦ v' j c) (modeIndexEquivFin N k)) := by
              ring
        _ = Matrix.neumannLaplacian1DEig M (modeIndexEquivFin N k) *
              ((Matrix.dctTwoMatrix M)ᵀ *ᵥ fun j : Fin M ↦ u' j c) (modeIndexEquivFin N k) *
              ((Matrix.dctTwoMatrix M)ᵀ *ᵥ fun j : Fin M ↦ v' j c) (modeIndexEquivFin N k) := by
              rw [hs, one_mul]
    simp_rw [hterm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    exact (modeIndexEquivFin N).sum_comp (fun r : Fin M ↦
      Matrix.neumannLaplacian1DEig M r *
        ((Matrix.dctTwoMatrix M)ᵀ *ᵥ fun j : Fin M ↦ u' j c) r *
        ((Matrix.dctTwoMatrix M)ᵀ *ᵥ fun j : Fin M ↦ v' j c) r)
  rw [hlhs_coord, hrhs_coord]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [Matrix.neumannLaplacian1D_eq_dctTwoMatrix_mul_diagonal M, Matrix.mul_assoc,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose, dotProduct]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Matrix.mulVec_diagonal]
  ring

/-- Spectral diagonalization of `dirichletBilin`:
`H(f, g) = ∑_{k ∈ NonzeroMode d N} λ_k (f̂_k · ĝ_k)`. -/
theorem dirichletBilin_eq_sum_eigVal {d D N : ℕ} (f g : FieldSpace d D N) :
    dirichletBilin f g =
      ∑ k : NonzeroMode d N,
        eigVal k.1 * @inner ℝ (EuclideanSpace ℝ (Fin D)) _ (modeCoeff f k.1) (modeCoeff g k.1) := by
  rw [dirichletBilin_eq_sum_coord_steps]
  have hcoord : ∀ i : Fin d,
      (∑ p : Fin d → Fin (2 * N + 1),
        if h : (p i).1 < 2 * N then
          @inner ℝ (EuclideanSpace ℝ (Fin D)) _
            (f ((cubeEquivFinPi d N).symm (Function.update p i ⟨(p i).1 + 1, by omega⟩)) -
              f ((cubeEquivFinPi d N).symm p))
            (g ((cubeEquivFinPi d N).symm (Function.update p i ⟨(p i).1 + 1, by omega⟩)) -
              g ((cubeEquivFinPi d N).symm p))
        else 0) =
      ∑ k : CubePoint d N,
        eigVal1D N (k.coord i) *
          @inner ℝ (EuclideanSpace ℝ (Fin D)) _ (modeCoeff f k) (modeCoeff g k) := by
    intro i
    let Idx1 := {m : ℤ // m ∈ cube1D N}
    let Rest := {r : Fin d // r ≠ i} → Idx1
    let combineCube : Idx1 → Rest → CubePoint d N := fun m q ↦
      ⟨fun r ↦ if hr : r = i then m.1 else (q ⟨r, hr⟩).1,
        (mem_cube_iff d N _).mpr fun r ↦ by
          split_ifs with hr
          · exact (mem_cube1D_iff N _).mp m.2
          · exact (mem_cube1D_iff N _).mp (q ⟨r, hr⟩).2⟩
    let splitCube : CubePoint d N ≃ Idx1 × Rest :=
      { toFun := fun x ↦ (x.coord i, fun r ↦ x.coord r.1)
        invFun := fun p ↦ combineCube p.1 p.2
        left_inv := fun x ↦ by
          ext r
          simp only [combineCube]
          split_ifs with hr
          · subst hr; rfl
          · rfl
        right_inv := fun p ↦ by
          rcases p with ⟨m, q⟩
          refine Prod.ext (Subtype.ext ?_) (funext fun r ↦ Subtype.ext ?_)
          · simp [combineCube]
          · simp [combineCube, r.2] }
    let splitFin : (Fin d → Fin (2 * N + 1)) ≃ Fin (2 * N + 1) × Rest :=
      { toFun := fun p ↦ (p i, fun r ↦ (cube1DEquivFin N).symm (p r.1))
        invFun := fun jq r ↦ if hr : r = i then jq.1 else cube1DEquivFin N (jq.2 ⟨r, hr⟩)
        left_inv := fun p ↦ by
          ext r
          by_cases hr : r = i
          · subst hr; simp
          · simp [hr]
        right_inv := fun jq ↦ by
          rcases jq with ⟨j, q⟩
          refine Prod.ext ?_ (funext fun r ↦ ?_)
          · simp
          · simp [r.2] }
    have hsymm_eq : ∀ (j : Fin (2 * N + 1)) (q : Rest),
        (cubeEquivFinPi d N).symm (splitFin.symm (j, q)) =
          combineCube ((cube1DEquivFin N).symm j) q := by
      intro j q
      ext r
      simp only [cubeEquivFinPi_symm_apply, splitFin, Equiv.coe_fn_symm_mk, combineCube]
      by_cases hr : r = i
      · subst hr; simp
      · simp [hr]
    have hupd_eq : ∀ (j : Fin (2 * N + 1)) (q : Rest) (hj : j.1 < 2 * N),
        Function.update (splitFin.symm (j, q)) i ⟨j.1 + 1, by omega⟩ =
          splitFin.symm (⟨j.1 + 1, by omega⟩, q) := by
      intro j q hj
      ext r
      by_cases hr : r = i
      · subst hr; simp [splitFin]
      · simp [hr, splitFin]
    have hlhs :
        (∑ p : Fin d → Fin (2 * N + 1),
          if h : (p i).1 < 2 * N then
            @inner ℝ (EuclideanSpace ℝ (Fin D)) _
              (f ((cubeEquivFinPi d N).symm (Function.update p i ⟨(p i).1 + 1, by omega⟩)) -
                f ((cubeEquivFinPi d N).symm p))
              (g ((cubeEquivFinPi d N).symm (Function.update p i ⟨(p i).1 + 1, by omega⟩)) -
                g ((cubeEquivFinPi d N).symm p))
          else 0) =
        ∑ q : Rest, ∑ k₁ : Idx1,
          eigVal1D N k₁ *
            @inner ℝ (EuclideanSpace ℝ (Fin D)) _
              (∑ n : Idx1, eigMode1D N k₁ n • f (combineCube n q))
              (∑ n : Idx1, eigMode1D N k₁ n • g (combineCube n q)) := by
      rw [← splitFin.symm.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      have hinner_eq :
          (∑ j : Fin (2 * N + 1),
            if h : (splitFin.symm (j, q) i).1 < 2 * N then
              @inner ℝ (EuclideanSpace ℝ (Fin D)) _
                (f ((cubeEquivFinPi d N).symm
                    (Function.update (splitFin.symm (j, q)) i
                      ⟨(splitFin.symm (j, q) i).1 + 1, by omega⟩)) -
                  f ((cubeEquivFinPi d N).symm (splitFin.symm (j, q))))
                (g ((cubeEquivFinPi d N).symm
                    (Function.update (splitFin.symm (j, q)) i
                      ⟨(splitFin.symm (j, q) i).1 + 1, by omega⟩)) -
                  g ((cubeEquivFinPi d N).symm (splitFin.symm (j, q))))
            else 0) =
          ∑ j : Fin (2 * N + 1),
            if h : j.1 < 2 * N then
              @inner ℝ (EuclideanSpace ℝ (Fin D)) _
                (f (combineCube ((cube1DEquivFin N).symm ⟨j.1 + 1, by omega⟩) q) -
                  f (combineCube ((cube1DEquivFin N).symm j) q))
                (g (combineCube ((cube1DEquivFin N).symm ⟨j.1 + 1, by omega⟩) q) -
                  g (combineCube ((cube1DEquivFin N).symm j) q))
            else 0 := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hpi : splitFin.symm (j, q) i = j := by simp [splitFin]
        by_cases hj : j.1 < 2 * N
        · have hj' : (splitFin.symm (j, q) i).1 < 2 * N := by rw [hpi]; exact hj
          rw [dite_eq_left hj', dite_eq_left hj]
          have hfin_eq :
              (⟨(splitFin.symm (j, q) i).1 + 1, by omega⟩ : Fin (2 * N + 1)) =
                ⟨j.1 + 1, by omega⟩ :=
            Fin.ext (by simp [hpi])
          rw [hfin_eq, hupd_eq j q hj, hsymm_eq, hsymm_eq]
        · have hj' : ¬ (splitFin.symm (j, q) i).1 < 2 * N := by rw [hpi]; exact hj
          rw [dite_eq_right hj', dite_eq_right hj]
      rw [hinner_eq]
      exact sum_step_1D_eq_sum_eigVal1D (fun n ↦ f (combineCube n q)) (fun n ↦ g (combineCube n q))
    let restMode : Rest → Rest → ℝ :=
      fun k_rest q ↦ ∏ r : {r : Fin d // r ≠ i}, eigMode1D N (k_rest r) (q r)
    have hrest_orth : ∀ q q' : Rest,
        (∑ k_rest : Rest, restMode k_rest q * restMode k_rest q') = if q = q' then 1 else 0 := by
      intro q q'
      simp_rw [restMode, ← Finset.prod_mul_distrib]
      rw [← Fintype.prod_sum (fun r m ↦ eigMode1D N m (q r) * eigMode1D N m (q' r))]
      simp_rw [sum_eigMode1D_dual_eq_ite]
      by_cases hqq' : q = q'
      · subst hqq'; simp
      · have hex : ∃ r : {r : Fin d // r ≠ i}, q r ≠ q' r := by
          by_contra hall
          push Not at hall
          exact hqq' (funext hall)
        obtain ⟨r, hr⟩ := hex
        rw [ite_eq_right hqq']
        exact Finset.prod_eq_zero (Finset.mem_univ r) (ite_eq_right hr)
    have hcoeff_split : ∀ (h : FieldSpace d D N) (k₁ : Idx1) (k_rest : Rest),
        modeCoeff h (combineCube k₁ k_rest) =
          ∑ q : Rest, restMode k_rest q • (∑ n : Idx1, eigMode1D N k₁ n • h (combineCube n q)) := by
      intro h k₁ k_rest
      rw [modeCoeff_def, ← splitCube.symm.sum_comp, Fintype.sum_prod_type]
      simp only [splitCube, Equiv.coe_fn_symm_mk]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [smul_smul, mul_comm (restMode k_rest q)]
      congr 1
      rw [eigMode_def, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      have hi_coord : (combineCube k₁ k_rest).coord i = k₁ := by
        ext; simp [combineCube]
      have hn_coord : (combineCube n q).coord i = n := by
        ext; simp [combineCube]
      rw [hi_coord, hn_coord]
      congr 1
      have herase :
          (∏ r ∈ Finset.univ.erase i,
            eigMode1D N ((combineCube k₁ k_rest).coord r) ((combineCube n q).coord r)) =
          ∏ r : {r : Fin d // r ≠ i},
            eigMode1D N ((combineCube k₁ k_rest).coord r.1) ((combineCube n q).coord r.1) := by
        refine Finset.prod_subtype (Finset.univ.erase i) (fun r ↦ ?_)
          (fun r ↦ eigMode1D N ((combineCube k₁ k_rest).coord r)
            ((combineCube n q).coord r))
        simp
      rw [herase]
      refine Finset.prod_congr rfl fun r _ ↦ ?_
      have hkr : (combineCube k₁ k_rest).coord r.1 = k_rest r := by
        ext; simp [combineCube, r.2]
      have hnr : (combineCube n q).coord r.1 = q r := by
        ext; simp [combineCube, r.2]
      rw [hkr, hnr]
    have hrhs :
        (∑ k : CubePoint d N,
          eigVal1D N (k.coord i) *
            @inner ℝ (EuclideanSpace ℝ (Fin D)) _ (modeCoeff f k) (modeCoeff g k)) =
        ∑ k₁ : Idx1,
          eigVal1D N k₁ *
            ∑ q : Rest,
              @inner ℝ (EuclideanSpace ℝ (Fin D)) _
                (∑ n : Idx1, eigMode1D N k₁ n • f (combineCube n q))
                (∑ n : Idx1, eigMode1D N k₁ n • g (combineCube n q)) := by
      rw [← splitCube.symm.sum_comp, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
      have hcoord_eq : ∀ k_rest : Rest, (splitCube.symm (k₁, k_rest)).coord i = k₁ := fun _ ↦ by
        ext; simp [splitCube, combineCube]
      simp_rw [hcoord_eq, ← Finset.mul_sum]
      congr 1
      simp only [splitCube, Equiv.coe_fn_symm_mk]
      let F : Rest → EuclideanSpace ℝ (Fin D) :=
        fun q ↦ ∑ n : Idx1, eigMode1D N k₁ n • f (combineCube n q)
      let G : Rest → EuclideanSpace ℝ (Fin D) :=
        fun q ↦ ∑ n : Idx1, eigMode1D N k₁ n • g (combineCube n q)
      have hfg : ∀ k_rest : Rest,
          @inner ℝ (EuclideanSpace ℝ (Fin D)) _
            (modeCoeff f (combineCube k₁ k_rest)) (modeCoeff g (combineCube k₁ k_rest)) =
          @inner ℝ (EuclideanSpace ℝ (Fin D)) _
            (∑ q : Rest, restMode k_rest q • F q) (∑ q' : Rest, restMode k_rest q' • G q') :=
        fun k_rest ↦ by rw [hcoeff_split f k₁ k_rest, hcoeff_split g k₁ k_rest]
      change (∑ k_rest : Rest,
          @inner ℝ (EuclideanSpace ℝ (Fin D)) _
            (modeCoeff f (combineCube k₁ k_rest)) (modeCoeff g (combineCube k₁ k_rest))) =
        ∑ q : Rest, @inner ℝ (EuclideanSpace ℝ (Fin D)) _ (F q) (G q)
      simp_rw [hfg, sum_inner, inner_sum, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [Finset.sum_comm]
      have hq' : ∀ q' : Rest,
          (∑ k_rest : Rest,
            restMode k_rest q * (restMode k_rest q' * @inner ℝ _ _ (F q) (G q'))) =
          if q' = q then @inner ℝ _ _ (F q) (G q) else 0 := fun q' ↦ by
        have hfac :
            (∑ k_rest : Rest,
              restMode k_rest q * (restMode k_rest q' * @inner ℝ _ _ (F q) (G q'))) =
            (∑ k_rest : Rest, restMode k_rest q * restMode k_rest q') *
              @inner ℝ _ _ (F q) (G q') := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [hfac, hrest_orth]
        by_cases hqq' : q' = q
        · subst hqq'; simp
        · rw [ite_eq_right (Ne.symm hqq'), ite_eq_right hqq', zero_mul]
      simp_rw [hq', Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [hlhs, hrhs, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
    rw [Finset.mul_sum]
  simp_rw [hcoord]
  rw [Finset.sum_comm]
  have hsum_all :
      (∑ k : CubePoint d N, ∑ i : Fin d,
        eigVal1D N (k.coord i) *
          @inner ℝ (EuclideanSpace ℝ (Fin D)) _ (modeCoeff f k) (modeCoeff g k)) =
      ∑ k : CubePoint d N,
        eigVal k * @inner ℝ (EuclideanSpace ℝ (Fin D)) _ (modeCoeff f k) (modeCoeff g k) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.sum_mul, eigVal_def]
  rw [hsum_all]
  rw [← Finset.add_sum_erase Finset.univ
    (fun k : CubePoint d N ↦
      eigVal k * @inner ℝ (EuclideanSpace ℝ (Fin D)) _ (modeCoeff f k) (modeCoeff g k))
    (Finset.mem_univ (CubePoint.zero d N)), eigVal_zero, zero_mul, zero_add]
  refine Finset.sum_subtype (Finset.univ.erase (CubePoint.zero d N)) (fun k ↦ ?_)
    (fun k ↦ eigVal k * @inner ℝ (EuclideanSpace ℝ (Fin D)) _ (modeCoeff f k) (modeCoeff g k))
  simp

/-- Spectral diagonalization of `dirichletEnergy`:
`H(f) = ∑_{k ∈ NonzeroMode d N} λ_k ‖f̂_k‖^2`. -/
theorem dirichletEnergy_eq_sum_eigVal {d D N : ℕ} (f : FieldSpace d D N) :
    dirichletEnergy f =
      ∑ k : NonzeroMode d N, eigVal k.1 * ‖modeCoeff f k.1‖ ^ 2 := by
  rw [dirichletEnergy_def, dirichletBilin_eq_sum_eigVal]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [real_inner_self_eq_norm_sq]

end Eigenbasis

/-! ### 2. Zero-Sum Subspace and Isometric Mode Synthesis -/

section ZeroSumSubspace

/-- `L²(S_N^d; ℝ^D)` Hilbert space `V^+_{N,d}` equipped with `fieldInner`. -/
abbrev L2FieldSpace (d D N : ℕ) : Type :=
  PiLp 2 (fun _ : CubePoint d N ↦ EuclideanSpace ℝ (Fin D))

/-- Coordinate-sum-zero subspace `V = {v ∈ V^+ : ∑_{x ∈ S_N^d} v(x) = 0}` (eq. (2.1)). -/
@[expose] def zeroSumSubspace (d D N : ℕ) : Submodule ℝ (L2FieldSpace d D N) where
  carrier := {f | ∑ x : CubePoint d N, f x = 0}
  zero_mem' := by simp
  add_mem' {f g} hf hg := by
    change (∑ x : CubePoint d N, (f + g) x) = 0
    simp only [PiLp.add_apply, Finset.sum_add_distrib]
    change (∑ x : CubePoint d N, f x) + (∑ x : CubePoint d N, g x) = 0
    rw [hf, hg, add_zero]
  smul_mem' c {f} hf := by
    change (∑ x : CubePoint d N, (c • f) x) = 0
    simp only [PiLp.smul_apply, ← Finset.smul_sum]
    change c • (∑ x : CubePoint d N, f x) = 0
    rw [hf, smul_zero]

/-- Membership criterion for `zeroSumSubspace d D N`. -/
@[simp, grind =]
theorem mem_zeroSumSubspace_iff {d D N : ℕ} (f : L2FieldSpace d D N) :
    f ∈ zeroSumSubspace d D N ↔ ∑ x : CubePoint d N, f x = 0 :=
  Iff.rfl

/-- `L²` space of nonzero-mode Fourier coefficients `(c_k)_{k ∈ NonzeroMode d N}`. -/
abbrev ModeCoordSpace (d D N : ℕ) : Type :=
  PiLp 2 (fun _ : NonzeroMode d N ↦ EuclideanSpace ℝ (Fin D))

/-- Synthesize a field `u(x) = ∑_{k ∈ NonzeroMode d N} φ_k(x) • c_k` from nonzero-mode coordinates
(`u^{(i)} = ∑_{k ∈ I \ {0}} X_k^{(i)} φ_k`, eq. (1.3)). -/
@[expose] def modeSynthesisField {d D N : ℕ} (c : NonzeroMode d N → EuclideanSpace ℝ (Fin D)) :
    FieldSpace d D N :=
  fun x ↦ ∑ k : NonzeroMode d N, eigMode k.1 x • c k

/-- Definitional unfolding of `modeSynthesisField`. -/
theorem modeSynthesisField_def {d D N : ℕ}
    (c : NonzeroMode d N → EuclideanSpace ℝ (Fin D)) :
    modeSynthesisField c = fun x ↦ ∑ k : NonzeroMode d N, eigMode k.1 x • c k :=
  rfl

/-- Pointwise evaluation of `modeSynthesisField`. -/
@[simp, grind =]
theorem modeSynthesisField_apply {d D N : ℕ}
    (c : NonzeroMode d N → EuclideanSpace ℝ (Fin D)) (x : CubePoint d N) :
    modeSynthesisField c x = ∑ k : NonzeroMode d N, eigMode k.1 x • c k :=
  rfl

/-- Every synthesized field lies in `zeroSumSubspace d D N`. -/
theorem toLp_modeSynthesisField_mem_zeroSumSubspace {d D N : ℕ}
    (c : NonzeroMode d N → EuclideanSpace ℝ (Fin D)) :
    WithLp.toLp 2 (modeSynthesisField c) ∈ zeroSumSubspace d D N := by
  rw [mem_zeroSumSubspace_iff]
  simp only [modeSynthesisField_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [← Finset.sum_smul, sum_eigMode_eq_zero_of_ne_zero k.2, zero_smul]

/-- Fourier coefficients of `modeSynthesisField c`: `modeCoeff (modeSynthesisField c) k = c k`
for `k ≠ 0` and `0` for `k = 0`. -/
@[simp]
theorem modeCoeff_modeSynthesisField_nonzero {d D N : ℕ}
    (c : NonzeroMode d N → EuclideanSpace ℝ (Fin D)) (k : NonzeroMode d N) :
    modeCoeff (modeSynthesisField c) k.1 = c k := by
  rw [modeCoeff_def]
  simp_rw [modeSynthesisField_apply, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  have hinner : ∀ l : NonzeroMode d N,
      (∑ x : CubePoint d N, (eigMode k.1 x * eigMode l.1 x) • c l) =
        if l = k then c k else 0 := fun l ↦ by
    rw [← Finset.sum_smul, sum_eigMode_mul_eq_ite]
    by_cases hlk : l = k
    · subst hlk; simp
    · have hne : k.1 ≠ l.1 := fun h ↦ hlk (Subtype.ext h.symm)
      rw [ite_eq_right hne, ite_eq_right hlk, zero_smul]
  simp_rw [hinner, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- Dirichlet energy of `modeSynthesisField c`:
`H(modeSynthesisField c) = ∑_{k ∈ NonzeroMode d N} λ_k ‖c_k‖^2`. -/
theorem dirichletEnergy_modeSynthesisField {d D N : ℕ}
    (c : NonzeroMode d N → EuclideanSpace ℝ (Fin D)) :
    dirichletEnergy (modeSynthesisField c) =
      ∑ k : NonzeroMode d N, eigVal k.1 * ‖c k‖ ^ 2 := by
  rw [dirichletEnergy_eq_sum_eigVal]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [modeCoeff_modeSynthesisField_nonzero]

/-- Linear isometric equivalence between nonzero-mode Fourier coordinates `ModeCoordSpace d D N`
and the zero-sum field subspace `zeroSumSubspace d D N`. -/
@[expose] def modeSynthesisEquiv (d D N : ℕ) :
    ModeCoordSpace d D N ≃ₗᵢ[ℝ] zeroSumSubspace d D N where
  toFun c :=
    ⟨WithLp.toLp 2 (modeSynthesisField (WithLp.ofLp c)),
      toLp_modeSynthesisField_mem_zeroSumSubspace (WithLp.ofLp c)⟩
  invFun f :=
    WithLp.toLp 2 (fun k : NonzeroMode d N ↦ modeCoeff (WithLp.ofLp f.1) k.1)
  map_add' c₁ c₂ := by
    refine Subtype.ext (PiLp.ext fun x ↦ ?_)
    change modeSynthesisField (WithLp.ofLp (c₁ + c₂)) x =
      modeSynthesisField (WithLp.ofLp c₁) x + modeSynthesisField (WithLp.ofLp c₂) x
    simp only [modeSynthesisField_apply, WithLp.ofLp_add, Pi.add_apply, smul_add,
      Finset.sum_add_distrib]
  map_smul' r c := by
    refine Subtype.ext (PiLp.ext fun x ↦ ?_)
    change modeSynthesisField (WithLp.ofLp (r • c)) x = r • modeSynthesisField (WithLp.ofLp c) x
    simp only [modeSynthesisField_apply, WithLp.ofLp_smul, Pi.smul_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ smul_comm (eigMode k.1 x) r (WithLp.ofLp c k)
  left_inv c := by
    refine PiLp.ext fun k ↦ ?_
    exact modeCoeff_modeSynthesisField_nonzero (WithLp.ofLp c) k
  right_inv f := by
    refine Subtype.ext (PiLp.ext fun x ↦ ?_)
    simp only [modeSynthesisField_apply]
    have hmc : modeCoeff (WithLp.ofLp f.1) (CubePoint.zero d N) = 0 := by
      rw [modeCoeff_def]
      simp_rw [eigMode_zero_left, ← Finset.smul_sum]
      have hf0 : ∑ y : CubePoint d N, (WithLp.ofLp f.1) y = 0 :=
        (mem_zeroSumSubspace_iff f.1).mp f.2
      rw [hf0, smul_zero]
    have hzero :
        eigMode (CubePoint.zero d N) x • modeCoeff (WithLp.ofLp f.1) (CubePoint.zero d N) = 0 := by
      rw [hmc, smul_zero]
    have hsplit :
        (∑ k : CubePoint d N, eigMode k x • modeCoeff (WithLp.ofLp f.1) k) =
          eigMode (CubePoint.zero d N) x • modeCoeff (WithLp.ofLp f.1) (CubePoint.zero d N) +
            ∑ k : NonzeroMode d N, eigMode k.1 x • modeCoeff (WithLp.ofLp f.1) k.1 := by
      rw [← Finset.add_sum_erase Finset.univ
        (fun k : CubePoint d N ↦ eigMode k x • modeCoeff (WithLp.ofLp f.1) k)
        (Finset.mem_univ (CubePoint.zero d N))]
      congr 1
      refine Finset.sum_subtype (Finset.univ.erase (CubePoint.zero d N)) (fun k ↦ ?_)
        (fun k ↦ eigMode k x • modeCoeff (WithLp.ofLp f.1) k)
      simp
    have heq := eq_sum_modeCoeff (WithLp.ofLp f.1) x
    rw [hsplit, hzero, zero_add] at heq
    exact heq.symm
  norm_map' c := by
    have hsq :
        ‖(⟨WithLp.toLp 2 (modeSynthesisField (WithLp.ofLp c)),
          toLp_modeSynthesisField_mem_zeroSumSubspace (WithLp.ofLp c)⟩ :
          zeroSumSubspace d D N)‖ ^ 2 = ‖c‖ ^ 2 := by
      change ‖WithLp.toLp 2 (modeSynthesisField (WithLp.ofLp c))‖ ^ 2 = ‖c‖ ^ 2
      rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
      have h1 :
          (∑ x : CubePoint d N, ‖modeSynthesisField (WithLp.ofLp c) x‖ ^ 2) =
            fieldInner (modeSynthesisField (WithLp.ofLp c))
              (modeSynthesisField (WithLp.ofLp c)) := by
        rw [fieldInner_def]
        exact Finset.sum_congr rfl fun x _ ↦ (real_inner_self_eq_norm_sq _).symm
      rw [h1, fieldInner_eq_sum_modeCoeff]
      have hmc : modeCoeff (modeSynthesisField (WithLp.ofLp c)) (CubePoint.zero d N) = 0 := by
        rw [modeCoeff_def]
        simp_rw [eigMode_zero_left, ← Finset.smul_sum]
        have hf0 : ∑ y : CubePoint d N, modeSynthesisField (WithLp.ofLp c) y = 0 :=
          (mem_zeroSumSubspace_iff _).mp
            (toLp_modeSynthesisField_mem_zeroSumSubspace (WithLp.ofLp c))
        rw [hf0, smul_zero]
      have h0 :
          @inner ℝ (EuclideanSpace ℝ (Fin D)) _
            (modeCoeff (modeSynthesisField (WithLp.ofLp c)) (CubePoint.zero d N))
            (modeCoeff (modeSynthesisField (WithLp.ofLp c)) (CubePoint.zero d N)) = 0 := by
        rw [hmc, inner_zero_left]
      rw [← Finset.add_sum_erase Finset.univ
        (fun k : CubePoint d N ↦
          @inner ℝ (EuclideanSpace ℝ (Fin D)) _
            (modeCoeff (modeSynthesisField (WithLp.ofLp c)) k)
            (modeCoeff (modeSynthesisField (WithLp.ofLp c)) k))
        (Finset.mem_univ (CubePoint.zero d N)), h0, zero_add]
      rw [Finset.sum_subtype (Finset.univ.erase (CubePoint.zero d N))
        (p := fun k : CubePoint d N ↦ k ≠ CubePoint.zero d N) (fun k ↦ by simp)
        (fun k ↦ @inner ℝ (EuclideanSpace ℝ (Fin D)) _
          (modeCoeff (modeSynthesisField (WithLp.ofLp c)) k)
          (modeCoeff (modeSynthesisField (WithLp.ofLp c)) k))]
      exact Finset.sum_congr rfl fun k _ ↦ by
        rw [modeCoeff_modeSynthesisField_nonzero, real_inner_self_eq_norm_sq]
    change ‖(⟨WithLp.toLp 2 (modeSynthesisField (WithLp.ofLp c)),
      toLp_modeSynthesisField_mem_zeroSumSubspace (WithLp.ofLp c)⟩ :
      zeroSumSubspace d D N)‖ = ‖c‖
    nlinarith [norm_nonneg c,
      norm_nonneg (⟨WithLp.toLp 2 (modeSynthesisField (WithLp.ofLp c)),
        toLp_modeSynthesisField_mem_zeroSumSubspace (WithLp.ofLp c)⟩ : zeroSumSubspace d D N)]

end ZeroSumSubspace

end Papers.arxiv_2112_13007
