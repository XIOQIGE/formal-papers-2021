module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yiannis Hadjimichael, David I. Ketcheson,
   Lajos Lóczi, "Positivity preservation of implicit discretizations of the advection equation",
   arXiv:2105.07403 (v1), https://arxiv.org/abs/2105.07403. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_07403.HigherOrderSpectral

import Mathlib.Algebra.BigOperators.Fin

/-!
# Fourier Spectral Collocation Discretizations and the `θ`-Method

This module formalizes Section 4.2 (``) of Yiannis Hadjimichael, David I.
Ketcheson, and Lajos Lóczi, *Positivity preservation of implicit discretizations of the advection
equation* (`arXiv:2105.07403v1`), covering the cotangent/cosecant Fourier spectral collocation
matrices, unitary discrete Fourier eigendecomposition, even-grid large-CFL negativity, small-even
(`m ∈ {4, 6, 8, 10}`) unconditional negativity and `p_8(y)`, and odd-grid large-CFL asymptotic
positivity, under standard Lean axioms.

## Main declarations

- `spectralCollocationMatrix`, `spectralCollocationFirstRow`, `spectralThetaMatrix`, `spectralMode`.
- `spectralCollocationMatrix_eq_rowCirculant`, `transpose_spectralCollocationMatrix`,
  `not_isMetzler_spectralCollocationMatrix`,
  `not_isSemiDiscretePosPreserving_spectralCollocationMatrix`,
  `not_isEntrywiseNonneg_spectralThetaMatrix_theta_zero`.
- `rowCirculantEigenvalues_spectralCollocationFirstRow`,
  `spectralCollocationMatrix_map_ofReal_eq_dftUnitary_conj`,
  `spectralThetaMatrix_firstRow_eq_sum_trig`, `spectralThetaMatrix_firstRow_last_eq_sum_trig`.
- `exists_cfl_spectralThetaMatrix_last_lt_zero_of_even`,
  `exists_cfl_exists_spectralThetaMatrix_lt_zero_of_even`,
  `exists_cfl_forall_not_isFullyDiscretePosPreserving_spectralThetaMatrix_of_even`,
  `spectralThetaMatrix_last_lt_zero_small_even`,
  `not_isEntrywiseNonneg_spectralThetaMatrix_small_even`,
  `not_isFullyDiscretePosPreserving_spectralThetaMatrix_small_even`,
  `spectralPolyP8`, `spectralPolyP8_lt_zero`, `spectralThetaMatrix_eight_last_eq_spectralPolyP8`.
- `spectralThetaMatrix_odd_zero_zero_eq`, `spectralThetaMatrix_odd_firstRow_eq`,
  `tendsto_spectralThetaMatrix_zero_zero_atTop`, `tendsto_spectralThetaMatrix_firstRow_atTop`,
  `strictAntiOn_spectralThetaMatrix_zero_zero_boundary`,
  `spectralThetaMatrix_zero_zero_pos_of_boundary`,
  `exists_cfl_forall_isEntrywiseNonneg_spectralThetaMatrix_of_odd`,
  `exists_cfl_forall_isFullyDiscretePosPreserving_spectralThetaMatrix_of_odd`,
  `exists_spectralThetaMatrix_isEntrywiseNonneg_witness`.

## Source correspondence

- Section 4.2 (``, `positivity.tex`, lines 1567–1829):
  cotangent/cosecant collocation matrices, ``, ``,
  ``, Proposition 2 (``), symbolic
  `m ∈ {4, 6, 8, 10}` claims and `p_8(y)`, and Case 2 odd-`m` (``).

## Formalization Notes

None.
-/

public section

open Filter Fin.NatCast
open scoped BigOperators Matrix Topology

namespace Papers.arxiv_2105_07403

private lemma sum_Ico_reflect_sub {α : Type*} [AddCommMonoid α] (f : ℕ → α) {a b M : ℕ}
    (hab : a ≤ b) (hbM : b ≤ M) :
    ∑ s ∈ Finset.Ico a b, f s = ∑ r ∈ Finset.Ico (M + 1 - b) (M + 1 - a), f (M - r) :=
  Finset.sum_bij (fun s _ ↦ M - s)
    (fun s hs ↦ by have := Finset.mem_Ico.mp hs; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
    (fun s₁ hs₁ s₂ hs₂ h ↦ by
      have := Finset.mem_Ico.mp hs₁; have := Finset.mem_Ico.mp hs₂; omega)
    (fun r hr ↦ ⟨M - r, by
      have := Finset.mem_Ico.mp hr; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩,
      by have := Finset.mem_Ico.mp hr; omega⟩)
    (fun s hs ↦ by have := Finset.mem_Ico.mp hs; congr 1; omega)

private lemma quad_pos_of_disc_lt (A B C : ℝ) (hA : 0 < A) (hd : B ^ 2 < 4 * A * C) (t : ℝ) :
    0 < A * t ^ 2 + B * t + C := by
  have h4 : 0 < 4 * A * (A * t ^ 2 + B * t + C) := by
    nlinarith [sq_nonneg (2 * A * t + B),
      show 4 * A * (A * t ^ 2 + B * t + C) = (2 * A * t + B) ^ 2 + (4 * A * C - B ^ 2) by ring]
  nlinarith

/-- Periodic Fourier spectral collocation spatial differentiation matrix `L ∈ ℝ^{m × m}`:
cotangent formula for even `m` and cosecant formula for odd `m`. -/
noncomputable def spectralCollocationMatrix (m : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  fun i j ↦
    if i = j then 0
    else if Even m then
      (Real.pi / (m : ℝ)) * (-1 : ℝ) ^ ((i : ℕ) + (j : ℕ)) *
        Real.cot (((i : ℝ) - (j : ℝ)) * Real.pi / (m : ℝ))
    else
      (Real.pi / (m : ℝ)) * (-1 : ℝ) ^ ((i : ℕ) + (j : ℕ)) *
        (Real.sin (((i : ℝ) - (j : ℝ)) * Real.pi / (m : ℝ)))⁻¹

/-- Definitional expansion of `spectralCollocationMatrix`. -/
theorem spectralCollocationMatrix_def (m : ℕ) (i j : Fin m) :
    spectralCollocationMatrix m i j =
      if i = j then 0
      else if Even m then
        (Real.pi / (m : ℝ)) * (-1 : ℝ) ^ ((i : ℕ) + (j : ℕ)) *
          Real.cot (((i : ℝ) - (j : ℝ)) * Real.pi / (m : ℝ))
      else
        (Real.pi / (m : ℝ)) * (-1 : ℝ) ^ ((i : ℕ) + (j : ℕ)) *
          (Real.sin (((i : ℝ) - (j : ℝ)) * Real.pi / (m : ℝ)))⁻¹ := by rfl

/-- Entrywise evaluation of `spectralCollocationMatrix`. -/
@[simp, grind =]
theorem spectralCollocationMatrix_apply (m : ℕ) (i j : Fin m) :
    spectralCollocationMatrix m i j =
      if i = j then 0
      else if Even m then
        (Real.pi / (m : ℝ)) * (-1 : ℝ) ^ ((i : ℕ) + (j : ℕ)) *
          Real.cot (((i : ℝ) - (j : ℝ)) * Real.pi / (m : ℝ))
      else
        (Real.pi / (m : ℝ)) * (-1 : ℝ) ^ ((i : ℕ) + (j : ℕ)) *
          (Real.sin (((i : ℝ) - (j : ℝ)) * Real.pi / (m : ℝ)))⁻¹ := by rfl

/-- First row of the Fourier spectral collocation matrix `spectralCollocationMatrix m`. -/
noncomputable def spectralCollocationFirstRow (m : ℕ) [NeZero m] (r : Fin m) : ℝ :=
  spectralCollocationMatrix m 0 r

/-- Definitional expansion of `spectralCollocationFirstRow`. -/
theorem spectralCollocationFirstRow_def (m : ℕ) [NeZero m] (r : Fin m) :
    spectralCollocationFirstRow m r = spectralCollocationMatrix m 0 r := by rfl

/-- Pointwise evaluation of `spectralCollocationFirstRow`. -/
@[simp, grind =]
theorem spectralCollocationFirstRow_apply (m : ℕ) [NeZero m] (r : Fin m) :
    spectralCollocationFirstRow m r = spectralCollocationMatrix m 0 r := by rfl

/-- Full `θ`-method discretization matrix for the Fourier spectral collocation spatial method. -/
noncomputable def spectralThetaMatrix (m : ℕ) (θ ν : ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  thetaStepMatrix (spectralCollocationMatrix m) θ ν

/-- Definitional expansion of `spectralThetaMatrix`. -/
theorem spectralThetaMatrix_def (m : ℕ) (θ ν : ℝ) :
    spectralThetaMatrix m θ ν = thetaStepMatrix (spectralCollocationMatrix m) θ ν := by rfl

/-- Entrywise evaluation of `spectralThetaMatrix`. -/
@[simp, grind =]
theorem spectralThetaMatrix_apply (m : ℕ) (θ ν : ℝ) (i j : Fin m) :
    spectralThetaMatrix m θ ν i j = thetaStepMatrix (spectralCollocationMatrix m) θ ν i j := by rfl

/-- Real wavenumber eigenvalue factor `λ_ℓ / i` of the Fourier spectral collocation matrix
(`0`-based index `ℓ : Fin m`): `ξ_ℓ` for `2 ℓ < m`, `0` for `2 ℓ = m`, and `ξ_ℓ - 2π` for
`m < 2 ℓ`. -/
noncomputable def spectralMode (m : ℕ) (ℓ : Fin m) : ℝ :=
  if 2 * (ℓ : ℕ) < m then fourierAngle m ℓ
  else if 2 * (ℓ : ℕ) = m then 0
  else fourierAngle m ℓ - 2 * Real.pi

/-- Definitional expansion of `spectralMode`. -/
theorem spectralMode_def (m : ℕ) (ℓ : Fin m) :
    spectralMode m ℓ =
      if 2 * (ℓ : ℕ) < m then fourierAngle m ℓ
      else if 2 * (ℓ : ℕ) = m then 0
      else fourierAngle m ℓ - 2 * Real.pi := by rfl

/-- Pointwise evaluation of `spectralMode`. -/
@[simp, grind =]
theorem spectralMode_apply (m : ℕ) (ℓ : Fin m) :
    spectralMode m ℓ =
      if 2 * (ℓ : ℕ) < m then fourierAngle m ℓ
      else if 2 * (ℓ : ℕ) = m then 0
      else fourierAngle m ℓ - 2 * Real.pi := by rfl

private lemma neg_one_pow_sub_parity {m : ℕ} (i j : Fin m) (heven : Even m) :
    (-1 : ℝ) ^ ((i : ℕ) + (j : ℕ)) = (-1 : ℝ) ^ ((j - i : Fin m) : ℕ) := by
  rcases heven with ⟨q, hq⟩
  have hlt_i := i.isLt; have hlt_j := j.isLt
  have hid : ((i : ℕ) + (j : ℕ)) % 2 = (((j - i : Fin m) : ℕ)) % 2 := by
    by_cases hij : (i : ℕ) ≤ (j : ℕ)
    · have hv : ((j - i : Fin m) : ℕ) = (j : ℕ) - (i : ℕ) := by
        rw [Fin.val_sub, show m - (i : ℕ) + (j : ℕ) = (j : ℕ) - (i : ℕ) + m by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hv]; omega
    · have hv : ((j - i : Fin m) : ℕ) = m + (j : ℕ) - (i : ℕ) := by
        rw [Fin.val_sub, show m - (i : ℕ) + (j : ℕ) = m + (j : ℕ) - (i : ℕ) by omega,
          Nat.mod_eq_of_lt (by omega)]
      rw [hv]; omega
  rw [← Nat.div_add_mod ((i : ℕ) + (j : ℕ)) 2, ← Nat.div_add_mod ((j - i : Fin m) : ℕ) 2,
    pow_add, pow_add, pow_mul, pow_mul, hid]; norm_num

private lemma real_cot_sub_pi_eq (x : ℝ) : Real.cot (x - Real.pi) = Real.cot x := by
  rw [Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin, Real.cos_sub_pi, Real.sin_sub_pi]; ring

private lemma real_cot_neg (x : ℝ) : Real.cot (-x) = -Real.cot x := by
  rw [Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin, Real.cos_neg, Real.sin_neg]; ring

/-- Row-circulant identification `spectralCollocationMatrix m = rowCirculant (firstRow m)` for
every `m ≥ 1`. -/
theorem spectralCollocationMatrix_eq_rowCirculant {m : ℕ} [NeZero m] :
    spectralCollocationMatrix m = Matrix.rowCirculant (spectralCollocationFirstRow m) := by
  ext i j
  rw [Matrix.rowCirculant_apply, spectralCollocationFirstRow_apply,
    spectralCollocationMatrix_apply, spectralCollocationMatrix_apply]
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  by_cases hij : i = j
  · simp [hij]
  · have hsub_ne : (0 : Fin m) ≠ j - i := fun h ↦ hij (sub_eq_zero.mp h.symm).symm
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hij, ite_eq_right_iff.mpr fun h ↦ absurd h hsub_ne]
    set r : Fin m := j - i
    by_cases heven : Even m
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd heven h, ite_eq_left_iff.mpr fun h ↦ absurd heven h]
      simp only [Fin.val_zero, CharP.cast_eq_zero, zero_add, zero_sub]
      rw [neg_one_pow_sub_parity i j heven]
      by_cases hle : (i : ℕ) ≤ (j : ℕ)
      · have hv : (r : ℕ) = (j : ℕ) - (i : ℕ) := by
          have := i.isLt; have := j.isLt
          rw [Fin.val_sub, show m - (i : ℕ) + (j : ℕ) = (j : ℕ) - (i : ℕ) + m by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hv, Nat.cast_sub hle, show ((i : ℝ) - (j : ℝ)) = -((j : ℝ) - (i : ℝ)) by ring,
          neg_mul, neg_div]
      · push Not at hle
        have hv : (r : ℕ) = m + (j : ℕ) - (i : ℕ) := by
          have := i.isLt; have := j.isLt
          rw [Fin.val_sub, show m - (i : ℕ) + (j : ℕ) = m + (j : ℕ) - (i : ℕ) by omega,
            Nat.mod_eq_of_lt (by omega)]
        rw [hv, Nat.cast_sub (by have := i.isLt; omega), Nat.cast_add]
        have harg : -(((m : ℝ) + (j : ℝ) - (i : ℝ)) * Real.pi / (m : ℝ)) =
            ((i : ℝ) - (j : ℝ)) * Real.pi / (m : ℝ) - Real.pi := by
          field_simp [hm_ne]; ring
        rw [show -((m : ℝ) + (j : ℝ) - (i : ℝ)) * Real.pi / (m : ℝ) =
            -(((m : ℝ) + (j : ℝ) - (i : ℝ)) * Real.pi / (m : ℝ)) by ring, harg, real_cot_sub_pi_eq]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h heven, ite_eq_right_iff.mpr fun h ↦ absurd h heven]
      rcases Nat.not_even_iff_odd.mp heven with ⟨q, hq⟩
      simp only [Fin.val_zero, CharP.cast_eq_zero, zero_add, zero_sub]
      by_cases hle : (i : ℕ) ≤ (j : ℕ)
      · have hv : (r : ℕ) = (j : ℕ) - (i : ℕ) := by
          have := i.isLt; have := j.isLt
          rw [Fin.val_sub, show m - (i : ℕ) + (j : ℕ) = (j : ℕ) - (i : ℕ) + m by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have hpar : (-1 : ℝ) ^ ((i : ℕ) + (j : ℕ)) = (-1 : ℝ) ^ (r : ℕ) := by
          have hid : ((i : ℕ) + (j : ℕ)) % 2 = (r : ℕ) % 2 := by omega
          rw [← Nat.div_add_mod ((i : ℕ) + (j : ℕ)) 2, ← Nat.div_add_mod (r : ℕ) 2,
            pow_add, pow_add, pow_mul, pow_mul, hid]; norm_num
        rw [hpar, hv, Nat.cast_sub hle, show ((i : ℝ) - (j : ℝ)) = -((j : ℝ) - (i : ℝ)) by ring,
          neg_mul, neg_div]
      · push Not at hle
        have hv : (r : ℕ) = m + (j : ℕ) - (i : ℕ) := by
          have := i.isLt; have := j.isLt
          rw [Fin.val_sub, show m - (i : ℕ) + (j : ℕ) = m + (j : ℕ) - (i : ℕ) by omega,
            Nat.mod_eq_of_lt (by omega)]
        have hpar : (-1 : ℝ) ^ ((i : ℕ) + (j : ℕ)) = -(-1 : ℝ) ^ (r : ℕ) := by
          rw [← Nat.div_add_mod ((i : ℕ) + (j : ℕ)) 2, ← Nat.div_add_mod (r : ℕ) 2,
            pow_add, pow_add, pow_mul, pow_mul]
          rcases Nat.mod_two_eq_zero_or_one (r : ℕ) with hr0 | hr1
          · rw [hr0, show ((i : ℕ) + (j : ℕ)) % 2 = 1 by omega]; norm_num
          · rw [hr1, show ((i : ℕ) + (j : ℕ)) % 2 = 0 by omega]; norm_num
        rw [hpar, hv, Nat.cast_sub (by have := i.isLt; omega), Nat.cast_add]
        have harg : -(((m : ℝ) + (j : ℝ) - (i : ℝ)) * Real.pi / (m : ℝ)) =
            ((i : ℝ) - (j : ℝ)) * Real.pi / (m : ℝ) - Real.pi := by
          field_simp [hm_ne]; ring
        rw [show -((m : ℝ) + (j : ℝ) - (i : ℝ)) * Real.pi / (m : ℝ) =
            -(((m : ℝ) + (j : ℝ) - (i : ℝ)) * Real.pi / (m : ℝ)) by ring, harg,
          Real.sin_sub_pi, inv_neg]
        ring

/-- Skew-symmetry `(spectralCollocationMatrix m)ᵀ = -spectralCollocationMatrix m` for all `m`. -/
theorem transpose_spectralCollocationMatrix (m : ℕ) :
    (spectralCollocationMatrix m)ᵀ = -spectralCollocationMatrix m := by
  ext i j
  simp only [Matrix.transpose_apply, Matrix.neg_apply, spectralCollocationMatrix_apply]
  by_cases hij : j = i
  · subst hij; simp
  · have hji : i ≠ j := fun h ↦ hij h.symm
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hij, ite_eq_right_iff.mpr fun h ↦ absurd h hji]
    by_cases heven : Even m
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd heven h, ite_eq_left_iff.mpr fun h ↦ absurd heven h,
        add_comm (j : ℕ) (i : ℕ), show ((j : ℝ) - (i : ℝ)) * Real.pi / (m : ℝ) =
          -(((i : ℝ) - (j : ℝ)) * Real.pi / (m : ℝ)) by ring, real_cot_neg]; ring
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h heven, ite_eq_right_iff.mpr fun h ↦ absurd h heven,
        add_comm (j : ℕ) (i : ℕ), show ((j : ℝ) - (i : ℝ)) * Real.pi / (m : ℝ) =
          -(((i : ℝ) - (j : ℝ)) * Real.pi / (m : ℝ)) by ring, Real.sin_neg, inv_neg]; ring

private lemma spectralCollocation_zero_one_ne_zero {m : ℕ} (hm : 4 ≤ m) :
    spectralCollocationMatrix m ⟨0, by omega⟩ ⟨1, by omega⟩ ≠ 0 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hm_ge : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hne : (⟨0, by omega⟩ : Fin m) ≠ ⟨1, by omega⟩ := fun h ↦ by
    have hv := congrArg Fin.val h; dsimp at hv; omega
  rw [spectralCollocationMatrix_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hne]
  have harg : (((⟨0, by omega⟩ : Fin m) : ℝ) - ((⟨1, by omega⟩ : Fin m) : ℝ)) *
      Real.pi / (m : ℝ) = -(Real.pi / (m : ℝ)) := by simp; ring
  rw [harg]
  have hsin_pos : 0 < Real.sin (Real.pi / (m : ℝ)) :=
    Real.sin_pos_of_pos_of_lt_pi (div_pos Real.pi_pos hm_pos)
      ((div_lt_iff₀ hm_pos).mpr (by nlinarith [Real.pi_pos]))
  have hcos_pos : 0 < Real.cos (Real.pi / (m : ℝ)) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [div_pos Real.pi_pos hm_pos, Real.pi_pos],
      (div_lt_div_iff₀ hm_pos (by norm_num)).mpr (by nlinarith [Real.pi_pos])⟩
  by_cases heven : Even m
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd heven h, real_cot_neg, Real.cot_eq_cos_div_sin]
    exact mul_ne_zero (mul_ne_zero (div_pos Real.pi_pos hm_pos).ne' (by norm_num))
      (neg_ne_zero.mpr (div_pos hcos_pos hsin_pos).ne')
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h heven, Real.sin_neg, inv_neg]
    exact mul_ne_zero (mul_ne_zero (div_pos Real.pi_pos hm_pos).ne' (by norm_num))
      (neg_ne_zero.mpr (inv_ne_zero hsin_pos.ne'))

/-- For `m ≥ 4`, `spectralCollocationMatrix m` is not Metzler. -/
theorem not_isMetzler_spectralCollocationMatrix {m : ℕ} (hm : 4 ≤ m) :
    ¬ (spectralCollocationMatrix m).IsMetzler :=
  not_isMetzler_of_transpose_eq_neg (transpose_spectralCollocationMatrix m)
    ⟨⟨0, by omega⟩, ⟨1, by omega⟩,
      fun h ↦ by have hv := congrArg Fin.val h; dsimp at hv; omega,
      spectralCollocation_zero_one_ne_zero hm⟩

/-- For `m ≥ 4`, `a > 0`, and `Δx > 0`, spectral collocation spatial semi-discretization is not
positivity preserving. -/
theorem not_isSemiDiscretePosPreserving_spectralCollocationMatrix {m : ℕ} (hm : 4 ≤ m)
    {a Δx : ℝ} (ha : 0 < a) (hΔx : 0 < Δx) :
    ¬ IsSemiDiscretePosPreserving a Δx (spectralCollocationMatrix m) :=
  not_isSemiDiscretePosPreserving_of_transpose_eq_neg (transpose_spectralCollocationMatrix m)
    ⟨⟨0, by omega⟩, ⟨1, by omega⟩,
      fun h ↦ by have hv := congrArg Fin.val h; dsimp at hv; omega,
      spectralCollocation_zero_one_ne_zero hm⟩ ha hΔx

/-- At `θ = 0` and `ν > 0`, `spectralThetaMatrix m 0 ν` (`m ≥ 4`) is never entrywise
non-negative. -/
theorem not_isEntrywiseNonneg_spectralThetaMatrix_theta_zero {m : ℕ} (hm : 4 ≤ m) {ν : ℝ}
    (hν : 0 < ν) : ¬ (spectralThetaMatrix m 0 ν).IsEntrywiseNonneg := by
  rw [spectralThetaMatrix_def]
  exact not_isEntrywiseNonneg_thetaStepMatrix_zero_of_transpose_eq_neg
    (transpose_spectralCollocationMatrix m)
    ⟨⟨0, by omega⟩, ⟨1, by omega⟩,
      fun h ↦ by have hv := congrArg Fin.val h; dsimp at hv; omega,
      spectralCollocation_zero_one_ne_zero hm⟩ hν

private lemma spectralMode_neg {m : ℕ} [NeZero m] (ℓ : Fin m) :
    spectralMode m (-ℓ) = -spectralMode m ℓ := by
  by_cases hℓ0 : (ℓ : ℕ) = 0
  · rw [show ℓ = 0 from Fin.ext hℓ0, neg_zero, spectralMode_apply,
      ite_eq_left_iff.mpr fun h ↦ absurd (by simpa using Nat.pos_of_ne_zero (NeZero.ne m)) h,
      fourierAngle_zero, neg_zero]
  · have hneg_val : ((-ℓ : Fin m) : ℕ) = m - (ℓ : ℕ) := by
      rw [Fin.val_neg', Nat.mod_eq_of_lt (by have := ℓ.isLt; omega)]
    have hlt := ℓ.isLt
    rw [spectralMode_apply, spectralMode_apply, hneg_val]
    rcases lt_trichotomy (2 * (ℓ : ℕ)) m with hlt2 | heq2 | hgt2
    · have h1 : ¬ 2 * (m - (ℓ : ℕ)) < m := by omega
      have h2 : ¬ 2 * (m - (ℓ : ℕ)) = m := by omega
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1, ite_eq_right_iff.mpr fun h ↦ absurd h h2,
        ite_eq_left_iff.mpr fun h ↦ absurd hlt2 h, fourierAngle_neg_eq_sub hℓ0]; ring
    · have h1 : ¬ 2 * (m - (ℓ : ℕ)) < m := by omega
      have h2 : 2 * (m - (ℓ : ℕ)) = m := by omega
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1, ite_eq_left_iff.mpr fun h ↦ absurd h2 h,
        ite_eq_right_iff.mpr fun h ↦ absurd h (by omega),
        ite_eq_left_iff.mpr fun h ↦ absurd heq2 h, neg_zero]
    · have h1 : 2 * (m - (ℓ : ℕ)) < m := by omega
      have h2 : ¬ 2 * (ℓ : ℕ) < m := by omega
      have h3 : ¬ 2 * (ℓ : ℕ) = m := by omega
      rw [ite_eq_left_iff.mpr fun h ↦ absurd h1 h, ite_eq_right_iff.mpr fun h ↦ absurd h h2,
        ite_eq_right_iff.mpr fun h ↦ absurd h h3, fourierAngle_neg_eq_sub hℓ0]; ring

private lemma ring_telescope_sin_weighted (z : ℂ) (hz : z ≠ 0) :
    ∀ N : ℕ, (z - z⁻¹) ^ 2 * ∑ s ∈ Finset.Ico 1 (N + 1), (s : ℂ) * (z ^ (2 * s) - z⁻¹ ^ (2 * s)) =
      (N : ℂ) * (z ^ (2 * N + 2) - z⁻¹ ^ (2 * N + 2)) -
        (N + 1 : ℂ) * (z ^ (2 * N) - z⁻¹ ^ (2 * N))
  | 0 => by simp
  | n + 1 => by
      rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ n + 1), mul_add,
        ring_telescope_sin_weighted z hz n]
      have h1 : z * z⁻¹ = 1 := mul_inv_cancel₀ hz
      have h2 : z ^ 2 * z⁻¹ ^ 2 = 1 := by rw [← mul_pow, h1, one_pow]
      have h3 : z * z⁻¹ ^ 2 = z⁻¹ := by rw [sq, ← mul_assoc, h1, one_mul]
      have h4 : z⁻¹ * z ^ 2 = z := by rw [sq, ← mul_assoc, mul_comm z⁻¹ z, h1, one_mul]
      have h5 : z ^ (2 * n + 2) * z⁻¹ ^ 2 = z ^ (2 * n) := by
        rw [pow_add, mul_assoc, h2, mul_one]
      have h6 : z⁻¹ ^ (2 * n + 2) * z ^ 2 = z⁻¹ ^ (2 * n) := by
        rw [pow_add, mul_assoc, mul_comm (z⁻¹ ^ 2) (z ^ 2), h2, mul_one]
      have hstep : (z - z⁻¹) ^ 2 = z ^ 2 - 2 + z⁻¹ ^ 2 := by rw [sub_sq, mul_assoc, h1]; ring
      rw [hstep, show 2 * (n + 1) + 2 = (2 * n + 2) + 2 by ring,
        show 2 * (n + 1) = 2 * n + 2 by ring, pow_add _ (2 * n + 2) 2, pow_add _ (2 * n + 2) 2,
        pow_add _ (2 * n) 2, pow_add _ (2 * n) 2, Nat.cast_add, Nat.cast_one]
      linear_combination (n + 1 : ℂ) * h5 - (n + 1 : ℂ) * h6

private lemma sum_spectralMode_exp_eq {m : ℕ} [NeZero m] (hm : 4 ≤ m) (r : Fin m) :
    ∑ ℓ : Fin m, (spectralMode m ℓ : ℂ) * Complex.exp (-Complex.I * (r : ℂ) * fourierAngle m ℓ) =
      -Complex.I * (m : ℂ) * (spectralCollocationFirstRow m r : ℂ) := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmc_ne : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm_ne
  by_cases hr0 : (r : ℕ) = 0
  · have hr_eq : r = 0 := Fin.ext hr0; subst hr_eq
    simp only [Fin.val_zero, CharP.cast_eq_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one]
    have hfirst0 : spectralCollocationFirstRow m 0 = 0 := by
      simp [spectralCollocationFirstRow_apply, spectralCollocationMatrix_apply]
    rw [hfirst0, Complex.ofReal_zero, mul_zero]
    have hsum_neg :
        (∑ ℓ : Fin m, (spectralMode m ℓ : ℂ)) = ∑ ℓ : Fin m, -(spectralMode m ℓ : ℂ) := by
      refine Fintype.sum_equiv (Equiv.neg (Fin m)) _ _ fun ℓ ↦ ?_
      change (spectralMode m ℓ : ℂ) = -(spectralMode m (-ℓ) : ℂ)
      rw [spectralMode_neg, Complex.ofReal_neg, neg_neg]
    rw [Finset.sum_neg_distrib] at hsum_neg
    have h2 : (∑ ℓ : Fin m, (spectralMode m ℓ : ℂ)) + ∑ ℓ : Fin m, (spectralMode m ℓ : ℂ) = 0 := by
      linear_combination hsum_neg
    linear_combination h2 / 2
  · have hr_pos : 0 < (r : ℕ) := Nat.pos_of_ne_zero hr0
    have hr_lt : (r : ℕ) < m := r.isLt
    set N : ℕ := (m - 1) / 2
    set z : ℂ := Complex.exp (-Complex.I * (Real.pi : ℂ) * (r : ℂ) / (m : ℂ))
    have hz_ne : z ≠ 0 := Complex.exp_ne_zero _
    have hexp_eq : ∀ s : ℕ,
        Complex.exp (-Complex.I * (r : ℂ) * fourierAngle m (↑s : Fin m)) = z ^ (2 * s) := fun s ↦ by
      dsimp [z]; rw [← Complex.exp_nat_mul, fourierAngle_apply]
      by_cases hs : s < m
      · rw [Fin.val_natCast, Nat.mod_eq_of_lt hs]; congr 1; push_cast; ring
      · rw [Fin.val_natCast]
        have hs' : s % m + m * (s / m) = s := Nat.mod_add_div s m
        have harg : -Complex.I * (r : ℂ) * ((2 * Real.pi * ((s % m : ℕ) : ℝ) / (m : ℝ) : ℝ) : ℂ) =
            (2 * s : ℕ) * (-Complex.I * (Real.pi : ℂ) * (r : ℂ) / (m : ℂ)) +
              (((r : ℕ) * (s / m) : ℕ) : ℂ) * (2 * Real.pi * Complex.I) := by
          have hsub : ((s % m : ℕ) : ℂ) = (s : ℂ) - (m : ℂ) * ((s / m : ℕ) : ℂ) := by
            have := congrArg (Nat.cast (R := ℂ)) hs'; push_cast at this; linear_combination this
          push_cast; rw [hsub]; field_simp [hmc_ne]; ring
        rw [harg, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]
    have hz_m : z ^ m = ((-1 : ℂ) ^ (r : ℕ)) := by
      dsimp [z]; rw [← Complex.exp_nat_mul]
      have harg : (m : ℂ) * (-Complex.I * (Real.pi : ℂ) * (r : ℂ) / (m : ℂ)) =
          (((-1 : ℤ) * ((r : ℕ) : ℤ) : ℤ) : ℂ) * (Real.pi * Complex.I) := by
        push_cast; field_simp [hmc_ne]
      rw [harg, Complex.exp_int_mul, Complex.exp_pi_mul_I]
      simp [zpow_neg, zpow_natCast, show ((-1 : ℂ) ^ (r : ℕ))⁻¹ = (-1 : ℂ) ^ (r : ℕ) by
        rw [← inv_pow, show (-1 : ℂ)⁻¹ = -1 by norm_num]]
    have hsin_ne : Real.sin ((r : ℝ) * Real.pi / (m : ℝ)) ≠ 0 := by
      refine (Real.sin_pos_of_pos_of_lt_pi ?_ ?_).ne'
      · positivity
      · exact (div_lt_iff₀ (by positivity : (0 : ℝ) < (m : ℝ))).mpr
          (by nlinarith [Real.pi_pos, show ((r : ℕ) : ℝ) < (m : ℝ) from by exact_mod_cast hr_lt])
    have hz_inv : z⁻¹ = Complex.exp (Complex.I * (Real.pi : ℂ) * (r : ℂ) / (m : ℂ)) := by
      dsimp [z]; rw [← Complex.exp_neg]; congr 1; ring
    have hz_add : z + z⁻¹ = 2 * (Real.cos ((r : ℝ) * Real.pi / (m : ℝ)) : ℂ) := by
      rw [hz_inv]
      change Complex.exp (-Complex.I * (Real.pi : ℂ) * (r : ℂ) / (m : ℂ)) +
          Complex.exp (Complex.I * (Real.pi : ℂ) * (r : ℂ) / (m : ℂ)) = _
      rw [show -Complex.I * (Real.pi : ℂ) * (r : ℂ) / (m : ℂ) =
          (-(((r : ℝ) * Real.pi / (m : ℝ) : ℝ) : ℂ)) * Complex.I by push_cast; ring,
        show Complex.I * (Real.pi : ℂ) * (r : ℂ) / (m : ℂ) =
          (((r : ℝ) * Real.pi / (m : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Complex.cos_neg, Complex.sin_neg]; push_cast; ring
    have hz_diff : z - z⁻¹ = -2 * Complex.I * (Real.sin ((r : ℝ) * Real.pi / (m : ℝ)) : ℂ) := by
      rw [hz_inv]
      change Complex.exp (-Complex.I * (Real.pi : ℂ) * (r : ℂ) / (m : ℂ)) -
          Complex.exp (Complex.I * (Real.pi : ℂ) * (r : ℂ) / (m : ℂ)) = _
      rw [show -Complex.I * (Real.pi : ℂ) * (r : ℂ) / (m : ℂ) =
          (-(((r : ℝ) * Real.pi / (m : ℝ) : ℝ) : ℂ)) * Complex.I by push_cast; ring,
        show Complex.I * (Real.pi : ℂ) * (r : ℂ) / (m : ℂ) =
          (((r : ℝ) * Real.pi / (m : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Complex.cos_neg, Complex.sin_neg]; push_cast; ring
    have hz_diff_ne : z - z⁻¹ ≠ 0 := by
      rw [hz_diff]; exact mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero)
        (Complex.ofReal_ne_zero.mpr hsin_ne)
    have hfold_lhs :
        ∑ ℓ : Fin m, (spectralMode m ℓ : ℂ) *
            Complex.exp (-Complex.I * (r : ℂ) * fourierAngle m ℓ) =
          (2 * (Real.pi : ℂ) / (m : ℂ)) *
            ∑ s ∈ Finset.Ico 1 (N + 1), (s : ℂ) * (z ^ (2 * s) - z⁻¹ ^ (2 * s)) := by
      set g : Fin m → ℂ := fun ℓ ↦
        (spectralMode m ℓ : ℂ) * Complex.exp (-Complex.I * (r : ℂ) * fourierAngle m ℓ)
      have hfin : (∑ ℓ : Fin m, g ℓ) = ∑ s ∈ Finset.Ico 0 m, g (↑s : Fin m) :=
        Finset.sum_bij (fun ℓ _ ↦ (ℓ : ℕ))
          (fun ℓ _ ↦ Finset.mem_Ico.mpr ⟨Nat.zero_le _, ℓ.isLt⟩) (fun _ _ _ _ h ↦ Fin.ext h)
          (fun s hs ↦ ⟨(↑s : Fin m), Finset.mem_univ _,
            by rw [Fin.val_natCast, Nat.mod_eq_of_lt (Finset.mem_Ico.mp hs).2]⟩)
          (fun ℓ _ ↦ by dsimp [g]; rw [show (↑(ℓ : ℕ) : Fin m) = ℓ by ext; simp])
      have hg0 : g (↑(0 : ℕ) : Fin m) = 0 := by
        simp [g, spectralMode_apply, show 0 < m by omega]
      change (∑ ℓ : Fin m, g ℓ) = _
      rw [hfin, ← Finset.sum_Ico_consecutive (fun s ↦ g (↑s : Fin m)) (by omega : 0 ≤ 1)
          (by omega : 1 ≤ m), Nat.Ico_succ_singleton, Finset.sum_singleton, hg0, zero_add,
        ← Finset.sum_Ico_consecutive (fun s ↦ g (↑s : Fin m))
          (by omega : 1 ≤ N + 1) (by omega : N + 1 ≤ m)]
      have hpair_top : ∀ s ∈ Finset.Ico 1 (N + 1),
          g (↑s : Fin m) + g (↑(m - s) : Fin m) =
            (2 * (Real.pi : ℂ) / (m : ℂ)) * ((s : ℂ) * (z ^ (2 * s) - z⁻¹ ^ (2 * s))) := by
        intro s hs
        have hs_bds := Finset.mem_Ico.mp hs
        have hs1 : 1 ≤ s := hs_bds.1
        have hs_lt : s < m := by omega
        have hlt_2s : 2 * s < m := by omega
        have hms_lt : m - s < m := by omega
        have hneg_fin : (-(↑s : Fin m)) = (↑(m - s) : Fin m) := by
          apply Fin.ext
          rw [Fin.val_neg', Fin.val_natCast, Fin.val_natCast, Nat.mod_eq_of_lt hs_lt,
            Nat.mod_eq_of_lt hms_lt]
        have hexp_neg : Complex.exp (-Complex.I * (r : ℂ) * fourierAngle m (↑(m - s) : Fin m)) =
            z⁻¹ ^ (2 * s) := by
          rw [fourierAngle_apply, Fin.val_natCast, Nat.mod_eq_of_lt hms_lt, Nat.cast_sub (by omega)]
          have harg :
              -Complex.I * (r : ℂ) * ((2 * Real.pi * ((m : ℝ) - (s : ℝ)) / (m : ℝ) : ℝ) : ℂ) =
              (2 * s : ℕ) * (Complex.I * (Real.pi : ℂ) * (r : ℂ) / (m : ℂ)) +
                ((-((r : ℕ) : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
            push_cast; field_simp [hmc_ne]; ring
          rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one,
            Complex.exp_nat_mul, ← hz_inv]
        have hmod_s : spectralMode m (↑s : Fin m) = 2 * Real.pi * (s : ℝ) / (m : ℝ) := by
          rw [spectralMode_apply, Fin.val_natCast, Nat.mod_eq_of_lt hs_lt,
            ite_eq_left_iff.mpr fun h ↦ absurd hlt_2s h,
            fourierAngle_apply, Fin.val_natCast, Nat.mod_eq_of_lt hs_lt]
        have hmod_ms : spectralMode m (↑(m - s) : Fin m) = -(2 * Real.pi * (s : ℝ) / (m : ℝ)) := by
          rw [← hneg_fin, spectralMode_neg, hmod_s]
        dsimp [g]; rw [hmod_s, hmod_ms, hexp_eq, hexp_neg]; push_cast; ring
      by_cases heven : Even m
      · have hN : 2 * (N + 1) = m := by rcases heven with ⟨q, hq⟩; omega
        rw [← Finset.sum_Ico_consecutive (fun s ↦ g (↑s : Fin m)) (by omega : N + 1 ≤ N + 2)
            (by omega : N + 2 ≤ m), Nat.Ico_succ_singleton, Finset.sum_singleton]
        have hmid_val : 2 * ((↑(N + 1) : Fin m) : ℕ) = m := by
          rw [Fin.val_natCast, Nat.mod_eq_of_lt (by omega)]; omega
        have hmid_g : g (↑(N + 1) : Fin m) = 0 := by
          have hsm : spectralMode m (↑(N + 1) : Fin m) = 0 := by
            rw [spectralMode_apply, ite_eq_right_iff.mpr fun h ↦ absurd h (by omega),
              ite_eq_left_iff.mpr fun h ↦ absurd hmid_val h]
          dsimp [g]; rw [hsm, Complex.ofReal_zero, zero_mul]
        have hrefl : ∑ k ∈ Finset.Ico (N + 2) m, g (↑k : Fin m) =
            ∑ s ∈ Finset.Ico 1 (N + 1), g (↑(m - s) : Fin m) := by
          rw [sum_Ico_reflect_sub (fun k ↦ g (↑k : Fin m)) (M := m) (by omega) (by omega),
            show m + 1 - m = 1 by omega, show m + 1 - (N + 2) = N + 1 by omega]
        rw [hmid_g, zero_add, hrefl, ← Finset.sum_add_distrib, Finset.mul_sum]
        exact Finset.sum_congr rfl hpair_top
      · have hN : 2 * N + 1 = m := by
          rcases Nat.not_even_iff_odd.mp heven with ⟨q, hq⟩; omega
        have hrefl : ∑ k ∈ Finset.Ico (N + 1) m, g (↑k : Fin m) =
            ∑ s ∈ Finset.Ico 1 (N + 1), g (↑(m - s) : Fin m) := by
          rw [sum_Ico_reflect_sub (fun k ↦ g (↑k : Fin m)) (M := m) (by omega) (by omega),
            show m + 1 - m = 1 by omega, show m + 1 - (N + 1) = N + 1 by omega]
        rw [hrefl, ← Finset.sum_add_distrib, Finset.mul_sum]
        exact Finset.sum_congr rfl hpair_top
    rw [hfold_lhs]
    have hsum_val :
        ∑ s ∈ Finset.Ico 1 (N + 1), (s : ℂ) * (z ^ (2 * s) - z⁻¹ ^ (2 * s)) =
          ((N : ℂ) * (z ^ (2 * N + 2) - z⁻¹ ^ (2 * N + 2)) -
            (N + 1 : ℂ) * (z ^ (2 * N) - z⁻¹ ^ (2 * N))) / (z - z⁻¹) ^ 2 :=
      eq_div_of_mul_eq (pow_ne_zero 2 hz_diff_ne)
        (by rw [mul_comm]; exact ring_telescope_sin_weighted z hz_ne N)
    rw [hsum_val]
    have hcol_ne : (0 : Fin m) ≠ r := fun h ↦ hr0 (congrArg Fin.val h).symm
    rw [spectralCollocationFirstRow_apply, spectralCollocationMatrix_apply,
      ite_eq_right_iff.mpr fun h ↦ absurd h hcol_ne]
    simp only [Fin.val_zero, CharP.cast_eq_zero, zero_add, zero_sub]
    have hz_inv_m : z⁻¹ ^ m = (-1 : ℂ) ^ (r : ℕ) := by
      rw [inv_pow, hz_m, ← inv_pow, show (-1 : ℂ)⁻¹ = -1 by norm_num]
    by_cases heven : Even m
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd heven h]
      have hN : 2 * N + 2 = m := by rcases heven with ⟨q, hq⟩; omega
      have hz2 : z ^ 2 * z⁻¹ ^ 2 = 1 := by rw [← mul_pow, mul_inv_cancel₀ hz_ne, one_pow]
      have hz_2N2 : z ^ (2 * N + 2) = (-1 : ℂ) ^ (r : ℕ) := by rw [hN, hz_m]
      have hz_inv_2N2 : z⁻¹ ^ (2 * N + 2) = (-1 : ℂ) ^ (r : ℕ) := by rw [hN, hz_inv_m]
      have hz_2N : z ^ (2 * N) = (-1 : ℂ) ^ (r : ℕ) * z⁻¹ ^ 2 := by
        have := congrArg (· * z⁻¹ ^ 2) hz_2N2
        rwa [pow_add, mul_assoc, hz2, mul_one] at this
      have hz_inv_2N : z⁻¹ ^ (2 * N) = (-1 : ℂ) ^ (r : ℕ) * z ^ 2 := by
        have := congrArg (· * z ^ 2) hz_inv_2N2
        rwa [pow_add, mul_assoc, mul_comm (z⁻¹ ^ 2) (z ^ 2), hz2, mul_one] at this
      have hcot : Real.cot (-(r : ℝ) * Real.pi / (m : ℝ)) =
          -Real.cos ((r : ℝ) * Real.pi / (m : ℝ)) / Real.sin ((r : ℝ) * Real.pi / (m : ℝ)) := by
        rw [show -(r : ℝ) * Real.pi / (m : ℝ) = -((r : ℝ) * Real.pi / (m : ℝ)) by ring,
          real_cot_neg, Real.cot_eq_cos_div_sin, neg_div]
      have hnum : (N : ℂ) * (z ^ (2 * N + 2) - z⁻¹ ^ (2 * N + 2)) -
          (N + 1 : ℂ) * (z ^ (2 * N) - z⁻¹ ^ (2 * N)) =
          ((m : ℂ) / 2) * (-1 : ℂ) ^ (r : ℕ) * (z - z⁻¹) * (z + z⁻¹) := by
        rw [hz_2N2, hz_inv_2N2, hz_2N, hz_inv_2N,
          show (N + 1 : ℂ) = (m : ℂ) / 2 from by
            have := congrArg (Nat.cast (R := ℂ)) hN; push_cast at this; linear_combination this / 2]
        ring
      rw [hnum, hz_add, hz_diff, hcot]
      simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_pow,
        Complex.ofReal_one, Complex.ofReal_natCast]
      set S : ℂ := (Real.sin ((r : ℝ) * Real.pi / (m : ℝ)) : ℂ)
      have hsin_c : S ≠ 0 := Complex.ofReal_ne_zero.mpr hsin_ne
      have hden : (-2 * Complex.I * S) ^ 2 = -4 * S ^ 2 := by
        linear_combination 4 * S ^ 2 * Complex.I_sq
      rw [hden]
      field_simp [hmc_ne, hsin_c]
      ring
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h heven]
      have hN : 2 * N + 1 = m := by rcases Nat.not_even_iff_odd.mp heven with ⟨q, hq⟩; omega
      have hz_inv_one : z * z⁻¹ = 1 := mul_inv_cancel₀ hz_ne
      have hz_2N2 : z ^ (2 * N + 2) = (-1 : ℂ) ^ (r : ℕ) * z := by
        rw [show 2 * N + 2 = m + 1 by omega, pow_succ, hz_m]
      have hz_inv_2N2 : z⁻¹ ^ (2 * N + 2) = (-1 : ℂ) ^ (r : ℕ) * z⁻¹ := by
        rw [show 2 * N + 2 = m + 1 by omega, pow_succ, hz_inv_m]
      have hz_2N : z ^ (2 * N) = (-1 : ℂ) ^ (r : ℕ) * z⁻¹ := by
        have hm1 : z ^ (2 * N + 1) = (-1 : ℂ) ^ (r : ℕ) := by rwa [hN]
        have := congrArg (· * z⁻¹) hm1
        rwa [pow_succ, mul_assoc, hz_inv_one, mul_one] at this
      have hz_inv_2N : z⁻¹ ^ (2 * N) = (-1 : ℂ) ^ (r : ℕ) * z := by
        have hm1 : z⁻¹ ^ (2 * N + 1) = (-1 : ℂ) ^ (r : ℕ) := by rwa [hN]
        have := congrArg (· * z) hm1
        rwa [pow_succ, mul_assoc, mul_comm z⁻¹ z, hz_inv_one, mul_one] at this
      have hnum : (N : ℂ) * (z ^ (2 * N + 2) - z⁻¹ ^ (2 * N + 2)) -
          (N + 1 : ℂ) * (z ^ (2 * N) - z⁻¹ ^ (2 * N)) =
          (m : ℂ) * (-1 : ℂ) ^ (r : ℕ) * (z - z⁻¹) := by
        rw [hz_2N2, hz_inv_2N2, hz_2N, hz_inv_2N,
          show (m : ℂ) = 2 * (N : ℂ) + 1 from by exact_mod_cast hN.symm]; ring
      have hsin_neg : Real.sin (-(r : ℝ) * Real.pi / (m : ℝ)) =
          -Real.sin ((r : ℝ) * Real.pi / (m : ℝ)) := by
        rw [show -(r : ℝ) * Real.pi / (m : ℝ) = -((r : ℝ) * Real.pi / (m : ℝ)) by ring,
          Real.sin_neg]
      rw [hnum, hz_diff, hsin_neg]
      simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_inv, Complex.ofReal_neg,
        Complex.ofReal_pow, Complex.ofReal_one, Complex.ofReal_natCast]
      set S : ℂ := (Real.sin ((r : ℝ) * Real.pi / (m : ℝ)) : ℂ)
      have hsin_c : S ≠ 0 := Complex.ofReal_ne_zero.mpr hsin_ne
      have hden : (-2 * Complex.I * S) ^ 2 = -4 * S ^ 2 := by
        linear_combination 4 * S ^ 2 * Complex.I_sq
      rw [hden]
      field_simp [hmc_ne, hsin_c]
      ring

/-- **Exact DFT eigenvalues of the Fourier spectral collocation matrix** (`m ≥ 4`):
`rowCirculantEigenvalues (spectralCollocationFirstRow m) ℓ = i * spectralMode m ℓ`. -/
theorem rowCirculantEigenvalues_spectralCollocationFirstRow {m : ℕ} [NeZero m] (hm : 4 ≤ m)
    (ℓ : Fin m) :
    rowCirculantEigenvalues (spectralCollocationFirstRow m) ℓ =
      Complex.I * (spectralMode m ℓ : ℂ) := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmc_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [rowCirculantEigenvalues_apply]
  have hcol_eq : ∀ r : Fin m,
      (spectralCollocationFirstRow m r : ℂ) =
        (1 / (m : ℂ)) * ∑ k : Fin m,
          (Complex.I * (spectralMode m k : ℂ)) *
            Complex.exp (-Complex.I * (r : ℂ) * fourierAngle m k) := fun r ↦ by
    have hsum := congrArg (fun w ↦ (Complex.I / (m : ℂ)) * w) (sum_spectralMode_exp_eq hm r)
    have hrhs : (Complex.I / (m : ℂ)) *
        (-Complex.I * (m : ℂ) * (spectralCollocationFirstRow m r : ℂ)) =
        (spectralCollocationFirstRow m r : ℂ) := by
      field_simp [hmc_ne]
      linear_combination -(spectralCollocationFirstRow m r : ℂ) * Complex.I_sq
    rw [hrhs, Finset.mul_sum] at hsum
    rw [← hsum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  simp_rw [hcol_eq, Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
  have hdelta : ∀ k : Fin m,
      (∑ r : Fin m, (1 / (m : ℂ)) *
          ((Complex.I * (spectralMode m k : ℂ)) *
            Complex.exp (-Complex.I * (r : ℂ) * fourierAngle m k)) *
          Complex.exp (Complex.I * (r : ℂ) * fourierAngle m ℓ)) =
        if k = ℓ then Complex.I * (spectralMode m ℓ : ℂ) else 0 := fun k ↦ by
    have hfactor : ∀ r : Fin m,
        (1 / (m : ℂ)) * ((Complex.I * (spectralMode m k : ℂ)) *
            Complex.exp (-Complex.I * (r : ℂ) * fourierAngle m k)) *
          Complex.exp (Complex.I * (r : ℂ) * fourierAngle m ℓ) =
        ((Complex.I * (spectralMode m k : ℂ)) / (m : ℂ)) *
          (Complex.exp (Complex.I * (fourierAngle m ℓ - fourierAngle m k))) ^ (r : ℕ) := fun r ↦ by
      rw [← Complex.exp_nat_mul]
      have harg : -Complex.I * (r : ℂ) * fourierAngle m k +
          Complex.I * (r : ℂ) * fourierAngle m ℓ =
          (r : ℕ) * (Complex.I * ((fourierAngle m ℓ : ℂ) - (fourierAngle m k : ℂ))) := by ring
      calc
        1 / (m : ℂ) * (Complex.I * (spectralMode m k : ℂ) *
            Complex.exp (-Complex.I * (r : ℂ) * fourierAngle m k)) *
            Complex.exp (Complex.I * (r : ℂ) * fourierAngle m ℓ) =
            (Complex.I * (spectralMode m k : ℂ) / (m : ℂ)) *
            (Complex.exp (-Complex.I * (r : ℂ) * fourierAngle m k) *
              Complex.exp (Complex.I * (r : ℂ) * fourierAngle m ℓ)) := by ring
        _ = _ := by rw [← Complex.exp_add, harg]
    simp_rw [hfactor, ← Finset.mul_sum]
    by_cases hkℓ : k = ℓ
    · subst hkℓ
      simp only [ite_true, sub_self, mul_zero, Complex.exp_zero, one_pow, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      field_simp [hmc_ne]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hkℓ]
      set ω : ℂ := Complex.exp (Complex.I * (fourierAngle m ℓ - fourierAngle m k))
      have hω_m : ω ^ m = 1 := by
        dsimp [ω]; rw [← Complex.exp_nat_mul, fourierAngle_apply, fourierAngle_apply]
        have harg :
            (m : ℂ) * (Complex.I * (((2 * Real.pi * (ℓ : ℝ) / (m : ℝ) : ℝ) : ℂ) -
              ((2 * Real.pi * (k : ℝ) / (m : ℝ) : ℝ) : ℂ))) =
              (((ℓ : ℕ) : ℤ) - ((k : ℕ) : ℤ) : ℤ) * (2 * Real.pi * Complex.I) := by
          push_cast; field_simp [hmc_ne]
        rw [harg, Complex.exp_int_mul_two_pi_mul_I]
      have hω_ne : ω ≠ 1 := fun h1 ↦ by
        rcases Complex.exp_eq_one_iff.mp h1 with ⟨n, hn⟩
        have him := congrArg Complex.im hn
        simp only [Complex.mul_im, Complex.I_re, zero_mul, Complex.I_im, one_mul,
          Complex.ofReal_re, Complex.ofReal_im, zero_add, Complex.intCast_re,
          Complex.intCast_im, mul_zero, add_zero] at him
        have him' : 2 * Real.pi * ((ℓ : ℕ) : ℝ) / (m : ℝ) -
            2 * Real.pi * ((k : ℕ) : ℝ) / (m : ℝ) = (n : ℝ) * (2 * Real.pi) := by
          rw [fourierAngle_apply, fourierAngle_apply] at him; simpa using him
        have hpi_ne : (2 * Real.pi : ℝ) ≠ 0 := by positivity
        have hdiff : ((ℓ : ℕ) : ℝ) - ((k : ℕ) : ℝ) = (n : ℝ) * (m : ℝ) := by
          have hm_mul := congrArg (· * (m : ℝ)) him'
          rw [sub_mul, div_mul_cancel₀ _ hm_ne, div_mul_cancel₀ _ hm_ne] at hm_mul
          have h1' : (2 * Real.pi) * (((ℓ : ℕ) : ℝ) - ((k : ℕ) : ℝ)) =
              (2 * Real.pi) * ((n : ℝ) * (m : ℝ)) := by linear_combination hm_mul
          exact mul_left_cancel₀ hpi_ne h1'
        have hmod : (((ℓ : ℕ) : ℤ) - ((k : ℕ) : ℤ)) = n * (m : ℤ) := by exact_mod_cast hdiff
        have hlt1 := ℓ.isLt; have hlt2 := k.isLt
        have hn0 : n = 0 := by
          by_contra hn
          rcases lt_or_gt_of_ne hn with hlt | hgt
          · have hle := mul_le_mul_of_nonneg_right (by omega : n ≤ -1) (by omega : (0 : ℤ) ≤ m)
            omega
          · have hge := mul_le_mul_of_nonneg_right (by omega : 1 ≤ n) (by omega : (0 : ℤ) ≤ m)
            omega
        rw [hn0, zero_mul] at hmod
        exact hkℓ (Fin.ext (by omega))
      have hsum0 : ∑ r : Fin m, ω ^ (r : ℕ) = 0 := by
        rw [Fin.sum_univ_eq_sum_range (fun r ↦ ω ^ r), geom_sum_eq hω_ne, hω_m, sub_self,
          zero_div]
      rw [hsum0, mul_zero]
  simp_rw [hdelta, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- **Unitary DFT eigendecomposition of `spectralCollocationMatrix m`** (`m ≥ 4`). -/
theorem spectralCollocationMatrix_map_ofReal_eq_dftUnitary_conj {m : ℕ} (hm : 4 ≤ m) :
    (spectralCollocationMatrix m).map Complex.ofReal =
      dftUnitary m * Matrix.diagonal (fun ℓ ↦ Complex.I * (spectralMode m ℓ : ℂ)) *
        (dftUnitary m)ᴴ := by
  have : NeZero m := ⟨by omega⟩
  rw [spectralCollocationMatrix_eq_rowCirculant, rowCirculant_map_ofReal_eq_dftUnitary_conj]
  congr 2; ext i j
  simp only [Matrix.diagonal_apply]
  split_ifs with hij
  · subst hij; exact rowCirculantEigenvalues_spectralCollocationFirstRow hm i
  · rfl

/-- Real trigonometric formula for the first row of `spectralThetaMatrix` (`m ≥ 4`). -/
theorem spectralThetaMatrix_firstRow_eq_sum_trig {m : ℕ} (hm : 4 ≤ m) (θ ν : ℝ) (j : Fin m) :
    spectralThetaMatrix m θ ν ⟨0, by omega⟩ j =
      (1 / (m : ℝ)) * ∑ ℓ : Fin m,
        (((1 - θ * (1 - θ) * ν ^ 2 * (spectralMode m ℓ) ^ 2) *
            Real.cos ((j : ℝ) * fourierAngle m ℓ) +
            ν * spectralMode m ℓ * Real.sin ((j : ℝ) * fourierAngle m ℓ)) /
          (1 + θ ^ 2 * ν ^ 2 * (spectralMode m ℓ) ^ 2)) := by
  have : NeZero m := ⟨by omega⟩
  have hskew : (Matrix.rowCirculant (spectralCollocationFirstRow m))ᵀ =
      -Matrix.rowCirculant (spectralCollocationFirstRow m) := by
    rw [← spectralCollocationMatrix_eq_rowCirculant]; exact transpose_spectralCollocationMatrix m
  rw [spectralThetaMatrix_apply, spectralCollocationMatrix_eq_rowCirculant]
  exact thetaStepMatrix_firstRow_eq_sum_trig hskew
    (rowCirculantEigenvalues_spectralCollocationFirstRow hm) θ ν j

/-- Wrap-around trigonometric formula for `M_{0, m - 1}` of `spectralThetaMatrix` (`m ≥ 4`). -/
theorem spectralThetaMatrix_firstRow_last_eq_sum_trig {m : ℕ} (hm : 4 ≤ m) (θ ν : ℝ) :
    spectralThetaMatrix m θ ν ⟨0, by omega⟩ ⟨m - 1, by omega⟩ =
      (1 / (m : ℝ)) * ∑ ℓ : Fin m,
        (((1 - θ * (1 - θ) * ν ^ 2 * (spectralMode m ℓ) ^ 2) * Real.cos (fourierAngle m ℓ) -
            ν * spectralMode m ℓ * Real.sin (fourierAngle m ℓ)) /
          (1 + θ ^ 2 * ν ^ 2 * (spectralMode m ℓ) ^ 2)) := by
  have : NeZero m := ⟨by omega⟩
  have hskew : (Matrix.rowCirculant (spectralCollocationFirstRow m))ᵀ =
      -Matrix.rowCirculant (spectralCollocationFirstRow m) := by
    rw [← spectralCollocationMatrix_eq_rowCirculant]; exact transpose_spectralCollocationMatrix m
  rw [spectralThetaMatrix_apply, spectralCollocationMatrix_eq_rowCirculant]
  exact thetaStepMatrix_firstRow_last_eq_sum_trig (by omega) hskew
    (rowCirculantEigenvalues_spectralCollocationFirstRow hm) θ ν

private lemma spectralMode_even_props {m : ℕ} [NeZero m] (hm : 4 ≤ m) (heven : Even m) :
    spectralMode m 0 = 0 ∧ spectralMode m (↑(m / 2) : Fin m) = 0 ∧
      (∀ ℓ : Fin m, 1 ≤ (ℓ : ℕ) → (ℓ : ℕ) < m / 2 → 0 < spectralMode m ℓ) := by
  rcases heven with ⟨q, hq⟩
  refine ⟨by simp [spectralMode_apply, show 0 < m by omega], ?_, ?_⟩
  · have hhalf : 2 * ((↑(m / 2) : Fin m) : ℕ) = m := by
      rw [Fin.val_natCast, Nat.mod_eq_of_lt (by omega)]; omega
    rw [spectralMode_apply, ite_eq_right_iff.mpr fun h ↦ absurd h (by omega),
      ite_eq_left_iff.mpr fun h ↦ absurd hhalf h]
  · intro ℓ h1 h2
    rw [spectralMode_apply, ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h, fourierAngle_apply]
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
    have hℓ_pos : (0 : ℝ) < ((ℓ : ℕ) : ℝ) := by exact_mod_cast h1
    positivity

/-- **Large-CFL negativity of `M_{0, m - 1}` for even-grid Fourier spectral collocation**
(`m ≥ 4` even, `0 < θ`). -/
theorem exists_cfl_spectralThetaMatrix_last_lt_zero_of_even {m : ℕ} [NeZero m] (hm : 4 ≤ m)
    (heven : Even m) {θ : ℝ} (hθ : 0 < θ) :
    ∃ ν₀ : ℝ, 0 < ν₀ ∧ ∀ ν : ℝ, ν₀ < ν → spectralThetaMatrix m θ ν 0 ⟨m - 1, by omega⟩ < 0 := by
  have hskew : (Matrix.rowCirculant (spectralCollocationFirstRow m))ᵀ =
      -Matrix.rowCirculant (spectralCollocationFirstRow m) := by
    rw [← spectralCollocationMatrix_eq_rowCirculant]; exact transpose_spectralCollocationMatrix m
  have hp := spectralMode_even_props hm heven
  rcases exists_cfl_thetaStepMatrix_last_lt_zero_of_even hm heven hskew
    (rowCirculantEigenvalues_spectralCollocationFirstRow hm) hp.1 hp.2.1 spectralMode_neg hp.2.2
    hθ with ⟨ν₀, hν₀_pos, hν₀⟩
  exact ⟨ν₀, hν₀_pos, fun ν hν ↦ by
    rw [spectralThetaMatrix_apply, spectralCollocationMatrix_eq_rowCirculant]
    exact hν₀ ν hν⟩

/-- **Even-grid large-CFL negativity for Fourier spectral collocation** (`m ≥ 4` even,
`θ ∈ [0, 1]`): there exists `ν₀ > 0` such that `spectralThetaMatrix m θ ν` has a strictly negative
entry for every `ν > ν₀`. -/
theorem exists_cfl_exists_spectralThetaMatrix_lt_zero_of_even {m : ℕ} (hm : 4 ≤ m) (heven : Even m)
    {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    ∃ ν₀ : ℝ, 0 < ν₀ ∧ ∀ ν : ℝ, ν₀ < ν → ∃ i j : Fin m, spectralThetaMatrix m θ ν i j < 0 := by
  have : NeZero m := ⟨by omega⟩
  have hskew : (Matrix.rowCirculant (spectralCollocationFirstRow m))ᵀ =
      -Matrix.rowCirculant (spectralCollocationFirstRow m) := by
    rw [← spectralCollocationMatrix_eq_rowCirculant]; exact transpose_spectralCollocationMatrix m
  have hp := spectralMode_even_props hm heven
  rcases exists_cfl_exists_thetaStepMatrix_lt_zero_of_even hm heven hskew
    (rowCirculantEigenvalues_spectralCollocationFirstRow hm) hp.1 hp.2.1 spectralMode_neg hp.2.2
    hθ.1 with ⟨ν₀, hν₀_pos, hν₀⟩
  exact ⟨ν₀, hν₀_pos, fun ν hν ↦ by
    rcases hν₀ ν hν with ⟨i, j, hij⟩
    exact ⟨i, j, by rwa [spectralThetaMatrix_apply, spectralCollocationMatrix_eq_rowCirculant]⟩⟩

/-- For even `m ≥ 4` and `θ ∈ [0, 1]`, there exists `ν₀ > 0` such that the Fourier spectral
collocation `θ`-method is not positivity preserving for all `ν > ν₀`. -/
theorem exists_cfl_forall_not_isFullyDiscretePosPreserving_spectralThetaMatrix_of_even {m : ℕ}
    (hm : 4 ≤ m) (heven : Even m) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    ∃ ν₀ : ℝ, 0 < ν₀ ∧
      ∀ ν : ℝ, ν₀ < ν → ¬ IsFullyDiscretePosPreserving (spectralThetaMatrix m θ ν) := by
  rcases exists_cfl_exists_spectralThetaMatrix_lt_zero_of_even hm heven hθ with
    ⟨ν₀, hν₀_pos, hν₀⟩
  refine ⟨ν₀, hν₀_pos, fun ν hν hP ↦ ?_⟩
  rw [isFullyDiscretePosPreserving_iff_isEntrywiseNonneg] at hP
  rcases hν₀ ν hν with ⟨i, j, hij⟩
  linarith [hP.apply i j]

private lemma spectral_disc_lt_of_eight_le {m r : ℕ} [NeZero m] (hm : 4 ≤ m) (hm8 : m ≤ 8)
    (heven : Even m) (hr1 : 1 ≤ r) (hr4 : 2 * r < m / 2) :
    (spectralMode m (↑r : Fin m) - spectralMode m (↑(m / 2 - r) : Fin m)) ^ 2 *
        (Real.cos (fourierAngle m (↑r : Fin m))) ^ 2 <
      4 * spectralMode m (↑r : Fin m) * spectralMode m (↑(m / 2 - r) : Fin m) *
        (Real.sin (fourierAngle m (↑r : Fin m))) ^ 2 := by
  have hm_cases : m = 6 ∨ m = 8 := by rcases heven with ⟨q, hq⟩; omega
  have hr_eq : r = 1 := by omega
  subst hr_eq
  rcases hm_cases with rfl | rfl
  · have hm1 : spectralMode 6 (1 : Fin 6) = Real.pi / 3 := by
      have hlt : 2 * ((1 : Fin 6) : ℕ) < 6 := by simp
      rw [spectralMode_apply, ite_eq_left_iff.mpr fun h ↦ absurd hlt h,
        fourierAngle_apply, Fin.val_one]; norm_num; ring
    have hm2 : spectralMode 6 (2 : Fin 6) = 2 * Real.pi / 3 := by
      have hlt : 2 * ((2 : Fin 6) : ℕ) < 6 := by simp
      rw [spectralMode_apply, ite_eq_left_iff.mpr fun h ↦ absurd hlt h, fourierAngle_apply]
      change 2 * Real.pi * ((2 : ℕ) : ℝ) / 6 = _; norm_num; ring
    have ha1 : fourierAngle 6 (1 : Fin 6) = Real.pi / 3 := by
      rw [fourierAngle_apply, Fin.val_one]; norm_num; ring
    rw [show (↑(1 : ℕ) : Fin 6) = 1 from rfl, show (6 / 2 - 1 : ℕ) = 2 by decide,
      show (↑(2 : ℕ) : Fin 6) = 2 from rfl, hm1, hm2, ha1, Real.cos_pi_div_three,
      Real.sin_pi_div_three]
    have hpi : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
    have hr3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    rw [show ((Real.pi / 3 - 2 * Real.pi / 3) ^ 2 * (1 / 2) ^ 2 : ℝ) = Real.pi ^ 2 / 36 by ring,
      show (4 * (Real.pi / 3) * (2 * Real.pi / 3) * (Real.sqrt 3 / 2) ^ 2 : ℝ) =
        2 * Real.pi ^ 2 * Real.sqrt 3 ^ 2 / 9 by ring, hr3]
    linarith
  · have hm1 : spectralMode 8 (1 : Fin 8) = Real.pi / 4 := by
      have hlt : 2 * ((1 : Fin 8) : ℕ) < 8 := by simp
      rw [spectralMode_apply, ite_eq_left_iff.mpr fun h ↦ absurd hlt h,
        fourierAngle_apply, Fin.val_one]; norm_num; ring
    have hm3 : spectralMode 8 (3 : Fin 8) = 3 * Real.pi / 4 := by
      have hlt : 2 * ((3 : Fin 8) : ℕ) < 8 := by simp
      rw [spectralMode_apply, ite_eq_left_iff.mpr fun h ↦ absurd hlt h, fourierAngle_apply]
      change 2 * Real.pi * ((3 : ℕ) : ℝ) / 8 = _; norm_num; ring
    have ha1 : fourierAngle 8 (1 : Fin 8) = Real.pi / 4 := by
      rw [fourierAngle_apply, Fin.val_one]; norm_num; ring
    rw [show (↑(1 : ℕ) : Fin 8) = 1 from rfl, show (8 / 2 - 1 : ℕ) = 3 by decide,
      show (↑(3 : ℕ) : Fin 8) = 3 from rfl, hm1, hm3, ha1, Real.cos_pi_div_four,
      Real.sin_pi_div_four]
    have hpi : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
    have hr2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    rw [show ((Real.pi / 4 - 3 * Real.pi / 4) ^ 2 * (Real.sqrt 2 / 2) ^ 2 : ℝ) =
        Real.pi ^ 2 * Real.sqrt 2 ^ 2 / 16 by ring,
      show (4 * (Real.pi / 4) * (3 * Real.pi / 4) * (Real.sqrt 2 / 2) ^ 2 : ℝ) =
        3 * Real.pi ^ 2 * Real.sqrt 2 ^ 2 / 16 by ring, hr2]
    linarith

private lemma spectral_ten_last_lt_zero (θ : ℝ) {ν : ℝ} (hν : 0 < ν) :
    spectralThetaMatrix 10 θ ν 0 ⟨9, by omega⟩ < 0 := by
  have heven : Even 10 := ⟨5, rfl⟩
  have hskew : (Matrix.rowCirculant (spectralCollocationFirstRow 10))ᵀ =
      -Matrix.rowCirculant (spectralCollocationFirstRow 10) := by
    rw [← spectralCollocationMatrix_eq_rowCirculant]; exact transpose_spectralCollocationMatrix 10
  have hp := spectralMode_even_props (m := 10) (by omega) heven
  rw [spectralThetaMatrix_apply, spectralCollocationMatrix_eq_rowCirculant,
    thetaStepMatrix_last_eq_half_sum_of_even (m := 10) (by omega) heven hskew
      (rowCirculantEigenvalues_spectralCollocationFirstRow (m := 10) (by omega))
      hp.1 hp.2.1 spectralMode_neg θ ν]
  have hhalf : 2 * ∑ r ∈ Finset.Ico (1 : ℕ) (10 / 2),
      (spectralMode 10 (↑r : Fin 10) * (Real.sin (fourierAngle 10 (↑r : Fin 10)) +
        θ * ν * spectralMode 10 (↑r : Fin 10) * Real.cos (fourierAngle 10 (↑r : Fin 10)))) /
        (1 + θ ^ 2 * ν ^ 2 * (spectralMode 10 (↑r : Fin 10)) ^ 2) =
      2 * (modePairSummand 10 (spectralMode 10) (θ * ν) 1 +
        modePairSummand 10 (spectralMode 10) (θ * ν) 2) := by
    rw [two_mul_half_sum_eq_sum_pairs (m := 10) (by omega) heven (spectralMode 10) θ ν,
      show Finset.Ico (1 : ℕ) (10 / 2) = {1, 2, 3, 4} by decide,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton]
    have h14 : modePairSummand 10 (spectralMode 10) (θ * ν) 4 =
        modePairSummand 10 (spectralMode 10) (θ * ν) 1 := by
      rw [modePairSummand_apply, modePairSummand_apply]
      have ha : fourierAngle 10 (4 : Fin 10) = Real.pi - fourierAngle 10 (1 : Fin 10) := by
        simpa using fourierAngle_sub_from_half (m := 10) (by omega) heven 1 (by omega)
      dsimp; simp only [Nat.cast_one]; rw [ha, Real.sin_pi_sub, Real.cos_pi_sub]; ring
    have h23 : modePairSummand 10 (spectralMode 10) (θ * ν) 3 =
        modePairSummand 10 (spectralMode 10) (θ * ν) 2 := by
      rw [modePairSummand_apply, modePairSummand_apply]
      have ha : fourierAngle 10 (3 : Fin 10) = Real.pi - fourierAngle 10 (2 : Fin 10) := by
        simpa using fourierAngle_sub_from_half (m := 10) (by omega) heven 2 (by omega)
      dsimp; rw [ha, Real.sin_pi_sub, Real.cos_pi_sub]; ring
    rw [h14, h23]; ring
  set u : ℝ := (Real.pi / 5 * (θ * ν)) ^ 2
  have hu : 0 ≤ u := sq_nonneg _
  have hr5 : (Real.sqrt 5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h5_lo : (11 / 5 : ℝ) < Real.sqrt 5 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have h5_hi : Real.sqrt 5 < (9 / 4 : ℝ) := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  set s₁ := Real.sin (Real.pi / 5); set c₁ := Real.cos (Real.pi / 5)
  set s₂ := Real.sin (2 * Real.pi / 5); set c₂ := Real.cos (2 * Real.pi / 5)
  have ha1 : fourierAngle 10 (1 : Fin 10) = Real.pi / 5 := by
    rw [fourierAngle_apply, Fin.val_one]; norm_num; ring
  have ha2 : fourierAngle 10 (2 : Fin 10) = 2 * Real.pi / 5 := by
    rw [fourierAngle_apply]; change 2 * Real.pi * ((2 : ℕ) : ℝ) / 10 = _; norm_num; ring
  have hc1_eq : c₁ = (1 + Real.sqrt 5) / 4 := Real.cos_pi_div_five
  have hc2_eq : c₂ = (-1 + Real.sqrt 5) / 4 := by
    dsimp [c₂]; rw [show 2 * Real.pi / 5 = 2 * (Real.pi / 5) by ring, Real.cos_two_mul,
      Real.cos_pi_div_five]
    linear_combination (1 / 8 : ℝ) * hr5
  have hs1_pos : 0 < s₁ :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have hs2_pos : 0 < s₂ :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have hs1_sq : s₁ ^ 2 = (5 - Real.sqrt 5) / 8 := by
    have hsc : s₁ ^ 2 + c₁ ^ 2 = 1 := Real.sin_sq_add_cos_sq (Real.pi / 5)
    rw [hc1_eq] at hsc; linear_combination hsc - (1 / 16 : ℝ) * hr5
  have hs2_sq : s₂ ^ 2 = (5 + Real.sqrt 5) / 8 := by
    have hsc : s₂ ^ 2 + c₂ ^ 2 = 1 := Real.sin_sq_add_cos_sq (2 * Real.pi / 5)
    rw [hc2_eq] at hsc; linear_combination hsc - (1 / 16 : ℝ) * hr5
  have hs1_lo : (7 / 12 : ℝ) < s₁ := by
    by_contra! hle
    have := mul_self_le_mul_self hs1_pos.le hle
    linarith [show s₁ * s₁ = s₁ ^ 2 by ring]
  have hs2_lo : (9 / 10 : ℝ) < s₂ := by
    by_contra! hle
    have := mul_self_le_mul_self hs2_pos.le hle
    linarith [show s₂ * s₂ = s₂ ^ 2 by ring]
  have hc1_hi : c₁ < 13 / 16 := by linarith
  have hc2_hi : c₂ < 5 / 16 := by linarith
  have hc1_pos : 0 < c₁ := by linarith
  have hc2_pos : 0 < c₂ := by linarith
  have hm1 : spectralMode 10 (1 : Fin 10) = Real.pi / 5 := by
    have hlt1 : 2 * ((1 : Fin 10) : ℕ) < 10 := by decide
    rw [spectralMode_apply, ite_eq_left_iff.mpr fun h ↦ absurd hlt1 h, ha1]
  have hm4 : spectralMode 10 (4 : Fin 10) = 4 * Real.pi / 5 := by
    have hlt4 : 2 * ((4 : Fin 10) : ℕ) < 10 := by decide
    rw [spectralMode_apply, ite_eq_left_iff.mpr fun h ↦ absurd hlt4 h, fourierAngle_apply]
    change 2 * Real.pi * ((4 : ℕ) : ℝ) / 10 = _; norm_num; ring
  have hm2 : spectralMode 10 (2 : Fin 10) = 2 * Real.pi / 5 := by
    have hlt2 : 2 * ((2 : Fin 10) : ℕ) < 10 := by decide
    rw [spectralMode_apply, ite_eq_left_iff.mpr fun h ↦ absurd hlt2 h, ha2]
  have hm3 : spectralMode 10 (3 : Fin 10) = 3 * Real.pi / 5 := by
    have hlt3 : 2 * ((3 : Fin 10) : ℕ) < 10 := by decide
    rw [spectralMode_apply, ite_eq_left_iff.mpr fun h ↦ absurd hlt3 h, fourierAngle_apply]
    change 2 * Real.pi * ((3 : ℕ) : ℝ) / 10 = _; norm_num; ring
  have hp1_eq : modePairSummand 10 (spectralMode 10) (θ * ν) 1 =
      (Real.pi * (4 * s₁ * (Real.pi / 5 * (θ * ν)) ^ 2 - 3 * c₁ * (Real.pi / 5 * (θ * ν)) + s₁)) /
        ((1 + u) * (1 + 16 * u)) := by
    rw [modePairSummand_apply]; dsimp [u]; simp only [Nat.cast_one]; rw [hm1, hm4, ha1]; ring
  have hp2_eq : modePairSummand 10 (spectralMode 10) (θ * ν) 2 =
      (Real.pi * (6 * s₂ * (Real.pi / 5 * (θ * ν)) ^ 2 - c₂ * (Real.pi / 5 * (θ * ν)) + s₂)) /
        ((1 + 4 * u) * (1 + 9 * u)) := by
    rw [modePairSummand_apply]; dsimp [u]; rw [hm2, hm3, ha2]; ring
  set t : ℝ := Real.pi / 5 * (θ * ν)
  have ht_sq : t ^ 2 = u := rfl
  have hp1_lb : -((Real.pi / 20) / (1 + u)) ≤ modePairSummand 10 (spectralMode 10) (θ * ν) 1 := by
    rw [← neg_div, hp1_eq, div_le_div_iff₀ (by positivity) (by positivity)]
    have hc1_sq : (-3 * c₁) ^ 2 < 6 := by
      have := mul_self_lt_mul_self hc1_pos.le hc1_hi
      linarith [show (-3 * c₁) ^ 2 = 9 * (c₁ * c₁) by ring]
    have hrhs1 : 6 < 4 * (4 * s₁ + 4 / 5) * (s₁ + 1 / 20) := by
      have := mul_lt_mul'' (by linarith : (3 : ℝ) < 4 * s₁ + 4 / 5)
        (by linarith : (3 / 5 : ℝ) < s₁ + 1 / 20) (by norm_num) (by norm_num)
      linarith
    have hq := quad_pos_of_disc_lt (4 * s₁ + 4 / 5) (-3 * c₁) (s₁ + 1 / 20)
      (by linarith) (lt_trans hc1_sq hrhs1) t
    have hlin1 : -(1 / 20 : ℝ) * (1 + 16 * u) ≤ 4 * s₁ * t ^ 2 - 3 * c₁ * t + s₁ := by
      rw [← ht_sq]; linarith
    have hmul1 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hlin1 Real.pi_pos.le) (by positivity : 0 ≤ 1 + u)
    linarith [show Real.pi * (-(1 / 20 : ℝ) * (1 + 16 * u)) * (1 + u) =
      -(Real.pi / 20) * ((1 + u) * (1 + 16 * u)) by ring]
  have hp2_lb : Real.pi * ((9 / 10 : ℝ) * (1 / 2 + 5 * u)) / ((1 + 4 * u) * (1 + 9 * u)) <
      modePairSummand 10 (spectralMode 10) (θ * ν) 2 := by
    rw [hp2_eq, div_lt_div_iff₀ (by positivity) (by positivity)]
    have hc2_sq : (-c₂) ^ 2 < 1 / 9 := by
      have := mul_self_lt_mul_self hc2_pos.le (by linarith : c₂ < 1 / 3)
      linarith [show (-c₂) ^ 2 = c₂ * c₂ by ring]
    have hq := quad_pos_of_disc_lt s₂ (-c₂) (s₂ / 2) hs2_pos (by linarith [hs2_sq, h5_lo]) t
    have hq' : (9 / 10 : ℝ) * (1 / 2 + 5 * u) < 6 * s₂ * t ^ 2 - c₂ * t + s₂ := by
      have hs2_lt : s₂ * (1 / 2 + 5 * u) < 6 * s₂ * t ^ 2 - c₂ * t + s₂ := by
        rw [← ht_sq]; linarith
      exact lt_trans (mul_lt_mul_of_pos_right hs2_lo (by positivity)) hs2_lt
    exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hq' Real.pi_pos) (by positivity)
  have hcomp : (Real.pi / 20) / (1 + u) ≤
      Real.pi * ((9 / 10 : ℝ) * (1 / 2 + 5 * u)) / ((1 + 4 * u) * (1 + 9 * u)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hpoly : (1 / 20 : ℝ) * ((1 + 4 * u) * (1 + 9 * u)) ≤
        (9 / 10 : ℝ) * (1 / 2 + 5 * u) * (1 + u) := by
      linarith [hu, sq_nonneg u]
    have hmul := mul_le_mul_of_nonneg_left hpoly Real.pi_pos.le
    linarith [show Real.pi * ((1 / 20 : ℝ) * ((1 + 4 * u) * (1 + 9 * u))) =
        Real.pi / 20 * ((1 + 4 * u) * (1 + 9 * u)) by ring,
      show Real.pi * ((9 / 10 : ℝ) * (1 / 2 + 5 * u) * (1 + u)) =
        Real.pi * (9 / 10 * (1 / 2 + 5 * u)) * (1 + u) by ring]
  have hpair_pos : 0 < modePairSummand 10 (spectralMode 10) (θ * ν) 1 +
      modePairSummand 10 (spectralMode 10) (θ * ν) 2 := by linarith
  have hsum_pos : 0 < ∑ r ∈ Finset.Ico (1 : ℕ) (10 / 2),
      (spectralMode 10 (↑r : Fin 10) * (Real.sin (fourierAngle 10 (↑r : Fin 10)) +
        θ * ν * spectralMode 10 (↑r : Fin 10) * Real.cos (fourierAngle 10 (↑r : Fin 10)))) /
        (1 + θ ^ 2 * ν ^ 2 * (spectralMode 10 (↑r : Fin 10)) ^ 2) := by
    linarith
  exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr (by positivity)) hsum_pos

/-- For `m ∈ {4, 6, 8, 10}`, arbitrary `θ : ℝ`, and `ν > 0`, the last first-row entry of
`spectralThetaMatrix m θ ν` is strictly negative. -/
theorem spectralThetaMatrix_last_lt_zero_small_even {m : ℕ} [NeZero m]
    (hm : m ∈ ({4, 6, 8, 10} : Set ℕ)) (θ : ℝ) {ν : ℝ} (hν : 0 < ν) :
    spectralThetaMatrix m θ ν 0 ⟨m - 1, by
      rcases hm with rfl | rfl | rfl | rfl <;> omega⟩ < 0 := by
  rcases hm with rfl | rfl | rfl | rfl
  · have heven : Even 4 := ⟨2, rfl⟩
    have hskew : (Matrix.rowCirculant (spectralCollocationFirstRow 4))ᵀ =
        -Matrix.rowCirculant (spectralCollocationFirstRow 4) := by
      rw [← spectralCollocationMatrix_eq_rowCirculant]; exact transpose_spectralCollocationMatrix 4
    have hp := spectralMode_even_props (m := 4) (by omega) heven
    rw [spectralThetaMatrix_apply, spectralCollocationMatrix_eq_rowCirculant]
    exact thetaStepMatrix_last_lt_zero_of_even_of_disc_lt (m := 4) (by omega) heven hskew
      (rowCirculantEigenvalues_spectralCollocationFirstRow (m := 4) (by omega))
      hp.1 hp.2.1 spectralMode_neg hp.2.2
      (fun r hr1 hr4 ↦ spectral_disc_lt_of_eight_le (by omega) (by omega) heven hr1 hr4) θ hν
  · have heven : Even 6 := ⟨3, rfl⟩
    have hskew : (Matrix.rowCirculant (spectralCollocationFirstRow 6))ᵀ =
        -Matrix.rowCirculant (spectralCollocationFirstRow 6) := by
      rw [← spectralCollocationMatrix_eq_rowCirculant]; exact transpose_spectralCollocationMatrix 6
    have hp := spectralMode_even_props (m := 6) (by omega) heven
    rw [spectralThetaMatrix_apply, spectralCollocationMatrix_eq_rowCirculant]
    exact thetaStepMatrix_last_lt_zero_of_even_of_disc_lt (m := 6) (by omega) heven hskew
      (rowCirculantEigenvalues_spectralCollocationFirstRow (m := 6) (by omega))
      hp.1 hp.2.1 spectralMode_neg hp.2.2
      (fun r hr1 hr4 ↦ spectral_disc_lt_of_eight_le (by omega) (by omega) heven hr1 hr4) θ hν
  · have heven : Even 8 := ⟨4, rfl⟩
    have hskew : (Matrix.rowCirculant (spectralCollocationFirstRow 8))ᵀ =
        -Matrix.rowCirculant (spectralCollocationFirstRow 8) := by
      rw [← spectralCollocationMatrix_eq_rowCirculant]; exact transpose_spectralCollocationMatrix 8
    have hp := spectralMode_even_props (m := 8) (by omega) heven
    rw [spectralThetaMatrix_apply, spectralCollocationMatrix_eq_rowCirculant]
    exact thetaStepMatrix_last_lt_zero_of_even_of_disc_lt (m := 8) (by omega) heven hskew
      (rowCirculantEigenvalues_spectralCollocationFirstRow (m := 8) (by omega))
      hp.1 hp.2.1 spectralMode_neg hp.2.2
      (fun r hr1 hr4 ↦ spectral_disc_lt_of_eight_le (by omega) (by omega) heven hr1 hr4) θ hν
  · exact spectral_ten_last_lt_zero θ hν

/-- Unconditional impossibility of entrywise non-negativity for `spectralThetaMatrix m θ ν`
when `m ∈ {4, 6, 8, 10}`, arbitrary `θ : ℝ`, and `ν > 0`. -/
theorem not_isEntrywiseNonneg_spectralThetaMatrix_small_even {m : ℕ}
    (hm : m ∈ ({4, 6, 8, 10} : Set ℕ)) (θ : ℝ) {ν : ℝ} (hν : 0 < ν) :
    ¬ (spectralThetaMatrix m θ ν).IsEntrywiseNonneg := by
  have hm4 : 4 ≤ m := by rcases hm with rfl | rfl | rfl | rfl <;> omega
  have : NeZero m := ⟨by omega⟩
  exact fun hM ↦ by
    linarith [spectralThetaMatrix_last_lt_zero_small_even hm θ hν, hM.apply 0 ⟨m - 1, by omega⟩]

/-- For `m ∈ {4, 6, 8, 10}`, arbitrary `θ : ℝ`, and `ν > 0`, the Fourier spectral collocation
`θ`-method is never positivity preserving. -/
theorem not_isFullyDiscretePosPreserving_spectralThetaMatrix_small_even {m : ℕ}
    (hm : m ∈ ({4, 6, 8, 10} : Set ℕ)) (θ : ℝ) {ν : ℝ} (hν : 0 < ν) :
    ¬ IsFullyDiscretePosPreserving (spectralThetaMatrix m θ ν) := by
  rw [isFullyDiscretePosPreserving_iff_isEntrywiseNonneg]
  exact not_isEntrywiseNonneg_spectralThetaMatrix_small_even hm θ hν

/-- Quartic numerator polynomial `p_8(y)` appearing in `spectralThetaMatrix 8 θ ν 0 7`. -/
noncomputable def spectralPolyP8 (y : ℝ) : ℝ :=
  -3 * (8 + 3 * Real.sqrt 2) * y ^ 4 + 64 * y ^ 3 - 32 * (7 + 5 * Real.sqrt 2) * y ^ 2 +
    256 * y - 256 * (2 + Real.sqrt 2)

/-- Definitional expansion of `spectralPolyP8`. -/
theorem spectralPolyP8_def (y : ℝ) :
    spectralPolyP8 y =
      -3 * (8 + 3 * Real.sqrt 2) * y ^ 4 + 64 * y ^ 3 - 32 * (7 + 5 * Real.sqrt 2) * y ^ 2 +
        256 * y - 256 * (2 + Real.sqrt 2) := by rfl

/-- Pointwise evaluation of `spectralPolyP8`. -/
@[simp, grind =]
theorem spectralPolyP8_apply (y : ℝ) :
    spectralPolyP8 y =
      -3 * (8 + 3 * Real.sqrt 2) * y ^ 4 + 64 * y ^ 3 - 32 * (7 + 5 * Real.sqrt 2) * y ^ 2 +
        256 * y - 256 * (2 + Real.sqrt 2) := by rfl

/-- Strict negativity `p_8(y) < 0` for every `y : ℝ` (hence in particular for all `y ≥ 0`). -/
theorem spectralPolyP8_lt_zero (y : ℝ) : spectralPolyP8 y < 0 := by
  rw [spectralPolyP8_apply]
  have hrt2 : (7 / 5 : ℝ) < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hq1 : 0 < 3 * (8 + 3 * Real.sqrt 2) * y ^ 2 - 64 * y + 100 := by
    have := quad_pos_of_disc_lt (3 * (8 + 3 * Real.sqrt 2)) (-64) 100 (by linarith)
      (by nlinarith) y
    linarith
  have hq2 :
      0 < (32 * (7 + 5 * Real.sqrt 2) - 100) * y ^ 2 - 256 * y + 256 * (2 + Real.sqrt 2) := by
    have := quad_pos_of_disc_lt (32 * (7 + 5 * Real.sqrt 2) - 100) (-256)
      (256 * (2 + Real.sqrt 2)) (by linarith) (by nlinarith) y
    linarith
  have hy2 : 0 ≤ y ^ 2 := sq_nonneg y
  nlinarith

/-- Exact rational identity relating `spectralThetaMatrix 8 θ ν 0 7` to `spectralPolyP8 (π θ ν)`. -/
theorem spectralThetaMatrix_eight_last_eq_spectralPolyP8 (θ ν : ℝ) :
    spectralThetaMatrix 8 θ ν 0 ⟨7, by omega⟩ =
      (Real.pi * Real.sqrt 2 * ν * spectralPolyP8 (Real.pi * θ * ν)) /
        (4 * (((Real.pi * θ * ν) ^ 2 + 4) * ((Real.pi * θ * ν) ^ 2 + 16) *
          (9 * (Real.pi * θ * ν) ^ 2 + 16))) := by
  have heven : Even 8 := ⟨4, rfl⟩
  have hskew : (Matrix.rowCirculant (spectralCollocationFirstRow 8))ᵀ =
      -Matrix.rowCirculant (spectralCollocationFirstRow 8) := by
    rw [← spectralCollocationMatrix_eq_rowCirculant]; exact transpose_spectralCollocationMatrix 8
  have hp := spectralMode_even_props (m := 8) (by omega) heven
  rw [spectralThetaMatrix_apply, spectralCollocationMatrix_eq_rowCirculant]
  change thetaStepMatrix (Matrix.rowCirculant (spectralCollocationFirstRow 8)) θ ν 0 ⟨8 - 1, by
      omega⟩ = _
  rw [thetaStepMatrix_last_eq_half_sum_of_even (m := 8) (by omega) heven hskew
      (rowCirculantEigenvalues_spectralCollocationFirstRow (m := 8) (by omega))
      hp.1 hp.2.1 spectralMode_neg θ ν,
    show Finset.Ico (1 : ℕ) (8 / 2) = {1, 2, 3} by decide,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  have hm1 : spectralMode 8 (↑(1 : ℕ) : Fin 8) = Real.pi / 4 := by
    rw [spectralMode_apply, Fin.val_natCast, Nat.mod_eq_of_lt (by omega),
      ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h,
      fourierAngle_apply, Fin.val_natCast, Nat.mod_eq_of_lt (by omega)]; norm_num; ring
  have hm2 : spectralMode 8 (↑(2 : ℕ) : Fin 8) = Real.pi / 2 := by
    rw [spectralMode_apply, Fin.val_natCast, Nat.mod_eq_of_lt (by omega),
      ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h,
      fourierAngle_apply, Fin.val_natCast, Nat.mod_eq_of_lt (by omega)]; norm_num; ring
  have hm3 : spectralMode 8 (↑(3 : ℕ) : Fin 8) = 3 * Real.pi / 4 := by
    rw [spectralMode_apply, Fin.val_natCast, Nat.mod_eq_of_lt (by omega),
      ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h,
      fourierAngle_apply, Fin.val_natCast, Nat.mod_eq_of_lt (by omega)]; norm_num; ring
  have ha1 : fourierAngle 8 (↑(1 : ℕ) : Fin 8) = Real.pi / 4 := by
    rw [fourierAngle_apply, Fin.val_natCast, Nat.mod_eq_of_lt (by omega)]; norm_num; ring
  have ha2 : fourierAngle 8 (↑(2 : ℕ) : Fin 8) = Real.pi / 2 := by
    rw [fourierAngle_apply, Fin.val_natCast, Nat.mod_eq_of_lt (by omega)]; norm_num; ring
  have ha3 : fourierAngle 8 (↑(3 : ℕ) : Fin 8) = 3 * Real.pi / 4 := by
    rw [fourierAngle_apply, Fin.val_natCast, Nat.mod_eq_of_lt (by omega)]; norm_num; ring
  have hs3 : Real.sin (3 * Real.pi / 4) = Real.sqrt 2 / 2 := by
    rw [show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring, Real.sin_pi_sub, Real.sin_pi_div_four]
  have hc3 : Real.cos (3 * Real.pi / 4) = -(Real.sqrt 2 / 2) := by
    rw [show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring, Real.cos_pi_sub, Real.cos_pi_div_four]
  rw [hm1, hm2, hm3, ha1, ha2, ha3, Real.sin_pi_div_four, Real.cos_pi_div_four,
    Real.sin_pi_div_two, Real.cos_pi_div_two, hs3, hc3, spectralPolyP8_apply]
  have hr2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  set y : ℝ := Real.pi * θ * ν
  set D : ℝ := (y ^ 2 + 4) * (y ^ 2 + 16) * (9 * y ^ 2 + 16)
  have hD_pos : 0 < D := by dsimp [D]; positivity
  have h2D : 2 * D ≠ 0 := by positivity
  have h4D : 4 * D ≠ 0 := by positivity
  have ht1 : Real.pi / 4 * (Real.sqrt 2 / 2 + θ * ν * (Real.pi / 4) * (Real.sqrt 2 / 2)) /
      (1 + θ ^ 2 * ν ^ 2 * (Real.pi / 4) ^ 2) =
      (Real.pi * Real.sqrt 2 * (4 + y) * (y ^ 2 + 4) * (9 * y ^ 2 + 16)) / (2 * D) := by
    have hd : 1 + θ ^ 2 * ν ^ 2 * (Real.pi / 4) ^ 2 ≠ 0 := by positivity
    rw [div_eq_div_iff hd h2D]; dsimp [y, D]; ring
  have ht2 : Real.pi / 2 * (1 + θ * ν * (Real.pi / 2) * 0) /
      (1 + θ ^ 2 * ν ^ 2 * (Real.pi / 2) ^ 2) =
      (4 * Real.pi * (y ^ 2 + 16) * (9 * y ^ 2 + 16)) / (2 * D) := by
    have hd : 1 + θ ^ 2 * ν ^ 2 * (Real.pi / 2) ^ 2 ≠ 0 := by positivity
    rw [div_eq_div_iff hd h2D]; dsimp [y, D]; ring
  have ht3 : 3 * Real.pi / 4 *
        (Real.sqrt 2 / 2 + θ * ν * (3 * Real.pi / 4) * -(Real.sqrt 2 / 2)) /
      (1 + θ ^ 2 * ν ^ 2 * (3 * Real.pi / 4) ^ 2) =
      (3 * Real.pi * Real.sqrt 2 * (4 - 3 * y) * (y ^ 2 + 4) * (y ^ 2 + 16)) / (2 * D) := by
    have hd : 1 + θ ^ 2 * ν ^ 2 * (3 * Real.pi / 4) ^ 2 ≠ 0 := by positivity
    rw [div_eq_div_iff hd h2D]; dsimp [y, D]; ring
  rw [ht1, ht2, ht3, ← add_div, ← add_div, show ((8 : ℕ) : ℝ) = 8 by norm_num, mul_div_assoc']
  change _ / (2 * D) = _ / (4 * D)
  rw [div_eq_div_iff h2D h4D]
  linear_combination 2 * Real.pi * ν * D * (9 * y ^ 4 + 160 * y ^ 2 + 256) * hr2

private lemma spectralMode_odd_props {m : ℕ} [NeZero m] (hodd : Odd m) :
    spectralMode m 0 = 0 ∧ ∀ ℓ : Fin m, ℓ ≠ 0 → spectralMode m ℓ ≠ 0 := by
  refine ⟨by simp [spectralMode_apply, Nat.pos_of_ne_zero (NeZero.ne m)], ?_⟩
  intro ℓ hℓ0
  have hℓ_pos : 0 < (ℓ : ℕ) := Nat.pos_of_ne_zero fun h ↦ hℓ0 (Fin.ext h)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne m))
  have hℓ_lt : (ℓ : ℕ) < m := ℓ.isLt
  rw [spectralMode_apply]
  rcases Nat.lt_or_ge (2 * (ℓ : ℕ)) m with hlt | hge
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt h, fourierAngle_apply]; positivity
  · have hne : 2 * (ℓ : ℕ) ≠ m := by rcases hodd with ⟨q, hq⟩; omega
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega),
      ite_eq_right_iff.mpr fun h ↦ absurd h hne, fourierAngle_apply]
    have hlt_real : ((ℓ : ℕ) : ℝ) < (m : ℝ) := by exact_mod_cast hℓ_lt
    have hdiv_lt : 2 * Real.pi * (ℓ : ℝ) / (m : ℝ) < 2 * Real.pi := by
      rw [div_lt_iff₀ hm_pos]; nlinarith [Real.pi_pos]
    linarith

private lemma transpose_rowCirculant_spectralCollocationFirstRow (m : ℕ) [NeZero m] :
    (Matrix.rowCirculant (spectralCollocationFirstRow m))ᵀ =
      -Matrix.rowCirculant (spectralCollocationFirstRow m) := by
  rw [← spectralCollocationMatrix_eq_rowCirculant]
  exact transpose_spectralCollocationMatrix m

/-- Odd-`m` formula for the diagonal entry `M_{0, 0}` of `spectralThetaMatrix` (`m ≥ 5` odd). -/
theorem spectralThetaMatrix_odd_zero_zero_eq {m : ℕ} [NeZero m] (hm : 5 ≤ m) (hodd : Odd m)
    (θ ν : ℝ) :
    spectralThetaMatrix m θ ν 0 0 =
      (1 / (m : ℝ)) * (1 + ∑ ℓ ∈ Finset.univ.erase (0 : Fin m),
        (1 - θ * (1 - θ) * ν ^ 2 * (spectralMode m ℓ) ^ 2) /
          (1 + θ ^ 2 * ν ^ 2 * (spectralMode m ℓ) ^ 2)) := by
  have hzero : (⟨0, by omega⟩ : Fin m) = (0 : Fin m) := rfl
  have htrig := spectralThetaMatrix_firstRow_eq_sum_trig (by omega) θ ν (0 : Fin m)
  rw [hzero] at htrig
  rw [htrig, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin m))]
  have h0 : spectralMode m 0 = 0 := (spectralMode_odd_props hodd).1
  simp only [Fin.val_zero, CharP.cast_eq_zero, zero_mul, Real.cos_zero, Real.sin_zero,
    mul_one, mul_zero, add_zero, sub_zero, h0, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, div_one]

/-- Odd-`m` formula for first-row entries `M_{0, j}` of `spectralThetaMatrix` (`m ≥ 5` odd). -/
theorem spectralThetaMatrix_odd_firstRow_eq {m : ℕ} [NeZero m] (hm : 5 ≤ m) (hodd : Odd m)
    (θ ν : ℝ) (j : Fin m) :
    spectralThetaMatrix m θ ν 0 j =
      (1 / (m : ℝ)) * (1 + ∑ ℓ ∈ Finset.univ.erase (0 : Fin m),
        (((1 - θ * (1 - θ) * ν ^ 2 * (spectralMode m ℓ) ^ 2) *
            Real.cos ((j : ℝ) * fourierAngle m ℓ) +
            ν * spectralMode m ℓ * Real.sin ((j : ℝ) * fourierAngle m ℓ)) /
          (1 + θ ^ 2 * ν ^ 2 * (spectralMode m ℓ) ^ 2))) := by
  have hzero : (⟨0, by omega⟩ : Fin m) = (0 : Fin m) := rfl
  have htrig := spectralThetaMatrix_firstRow_eq_sum_trig (by omega) θ ν j
  rw [hzero] at htrig
  rw [htrig, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin m))]
  have h0 : spectralMode m 0 = 0 := (spectralMode_odd_props hodd).1
  simp only [fourierAngle_zero, mul_zero, Real.cos_zero, Real.sin_zero, mul_one, add_zero, h0,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, div_one]
  congr 2; ring

/-- Large-CFL limit `lim_{ν → +∞} M_{0, 0} = 1 - (m - 1) / (m θ)` for odd-grid spectral
collocation (`m ≥ 5` odd, `θ > 0`). -/
theorem tendsto_spectralThetaMatrix_zero_zero_atTop {m : ℕ} [NeZero m] (hm : 5 ≤ m) (hodd : Odd m)
    {θ : ℝ} (hθ : 0 < θ) :
    Tendsto (fun ν ↦ spectralThetaMatrix m θ ν 0 0) atTop
      (𝓝 (1 - ((m : ℝ) - 1) / ((m : ℝ) * θ))) := by
  have hp := spectralMode_odd_props hodd
  simpa only [spectralThetaMatrix_apply, spectralCollocationMatrix_eq_rowCirculant] using
    tendsto_thetaStepMatrix_zero_zero_atTop (by omega)
      (transpose_rowCirculant_spectralCollocationFirstRow m)
      (rowCirculantEigenvalues_spectralCollocationFirstRow (by omega)) hp.1 hp.2 hθ

/-- Large-CFL limit `lim_{ν → +∞} M_{0, j} = 1 / (m θ)` for every off-diagonal first-row entry
(`m ≥ 5` odd, `j ≠ 0`, `θ > 0`). -/
theorem tendsto_spectralThetaMatrix_firstRow_atTop {m : ℕ} [NeZero m] (hm : 5 ≤ m) (hodd : Odd m)
    {θ : ℝ} (hθ : 0 < θ) {j : Fin m} (hj : j ≠ 0) :
    Tendsto (fun ν ↦ spectralThetaMatrix m θ ν 0 j) atTop (𝓝 (1 / ((m : ℝ) * θ))) := by
  have hp := spectralMode_odd_props hodd
  simpa only [spectralThetaMatrix_apply, spectralCollocationMatrix_eq_rowCirculant] using
    tendsto_thetaStepMatrix_firstRow_atTop (by omega)
      (transpose_rowCirculant_spectralCollocationFirstRow m)
      (rowCirculantEigenvalues_spectralCollocationFirstRow (by omega)) hp.1 hp.2 hθ hj

/-- Strict decrease of `ν ↦ spectralThetaMatrix m ((m - 1) / m) ν 0 0` on `[0, ∞)`
(`m ≥ 5` odd). -/
theorem strictAntiOn_spectralThetaMatrix_zero_zero_boundary {m : ℕ} [NeZero m] (hm : 5 ≤ m)
    (hodd : Odd m) :
    StrictAntiOn (fun ν ↦ spectralThetaMatrix m (((m : ℝ) - 1) / (m : ℝ)) ν 0 0)
      (Set.Ici 0) := by
  have hp := spectralMode_odd_props hodd
  simpa only [spectralThetaMatrix_apply, spectralCollocationMatrix_eq_rowCirculant] using
    strictAntiOn_thetaStepMatrix_zero_zero_boundary (by omega)
      (transpose_rowCirculant_spectralCollocationFirstRow m)
      (rowCirculantEigenvalues_spectralCollocationFirstRow (by omega)) hp.1 hp.2

/-- Strict positivity `0 < spectralThetaMatrix m ((m - 1) / m) ν 0 0` for all `ν ≥ 0`
(`m ≥ 5` odd). -/
theorem spectralThetaMatrix_zero_zero_pos_of_boundary {m : ℕ} [NeZero m] (hm : 5 ≤ m)
    (hodd : Odd m) {ν : ℝ} (hν : 0 ≤ ν) :
    0 < spectralThetaMatrix m (((m : ℝ) - 1) / (m : ℝ)) ν 0 0 := by
  have hp := spectralMode_odd_props hodd
  simpa only [spectralThetaMatrix_apply, spectralCollocationMatrix_eq_rowCirculant] using
    thetaStepMatrix_zero_zero_pos_of_boundary (by omega)
      (transpose_rowCirculant_spectralCollocationFirstRow m)
      (rowCirculantEigenvalues_spectralCollocationFirstRow (by omega)) hp.1 hp.2 hν

/-- **Odd-grid large-CFL positivity for Fourier spectral collocation** (`m ≥ 5` odd,
`θ ∈ [(m - 1) / m, 1]`): there exists `ν₀ > 0` such that `spectralThetaMatrix m θ ν` is
entrywise non-negative for all `ν ≥ ν₀`. -/
theorem exists_cfl_forall_isEntrywiseNonneg_spectralThetaMatrix_of_odd {m : ℕ} (hm : 5 ≤ m)
    (hodd : Odd m) {θ : ℝ} (hθ : θ ∈ Set.Icc (((m : ℝ) - 1) / (m : ℝ)) 1) :
    ∃ ν₀ : ℝ, 0 < ν₀ ∧ ∀ ν : ℝ, ν₀ ≤ ν → (spectralThetaMatrix m θ ν).IsEntrywiseNonneg := by
  have : NeZero m := ⟨by omega⟩
  have hp := spectralMode_odd_props hodd
  simpa only [spectralThetaMatrix_def, spectralCollocationMatrix_eq_rowCirculant] using
    exists_cfl_forall_isEntrywiseNonneg_thetaStepMatrix_of_nonzero_modes (by omega)
      (transpose_rowCirculant_spectralCollocationFirstRow m)
      (rowCirculantEigenvalues_spectralCollocationFirstRow (by omega)) hp.1 hp.2 hθ.1

/-- For odd `m ≥ 5` and `θ ∈ [(m - 1) / m, 1]`, there exists `ν₀ > 0` such that the Fourier
spectral collocation `θ`-method is positivity preserving for all `ν ≥ ν₀`. -/
theorem exists_cfl_forall_isFullyDiscretePosPreserving_spectralThetaMatrix_of_odd {m : ℕ}
    (hm : 5 ≤ m) (hodd : Odd m) {θ : ℝ} (hθ : θ ∈ Set.Icc (((m : ℝ) - 1) / (m : ℝ)) 1) :
    ∃ ν₀ : ℝ, 0 < ν₀ ∧
      ∀ ν : ℝ, ν₀ ≤ ν → IsFullyDiscretePosPreserving (spectralThetaMatrix m θ ν) := by
  simp_rw [isFullyDiscretePosPreserving_iff_isEntrywiseNonneg]
  exact exists_cfl_forall_isEntrywiseNonneg_spectralThetaMatrix_of_odd hm hodd hθ

/-- Concrete non-vacuity witness on `m = 5` and backward Euler `θ = 1`: there exists `ν > 0` for
which `spectralThetaMatrix 5 1 ν` is entrywise non-negative. -/
theorem exists_spectralThetaMatrix_isEntrywiseNonneg_witness :
    ∃ ν : ℝ, 0 < ν ∧ (spectralThetaMatrix 5 1 ν).IsEntrywiseNonneg := by
  rcases exists_cfl_forall_isEntrywiseNonneg_spectralThetaMatrix_of_odd (m := 5) (by omega)
    ⟨2, rfl⟩ (θ := 1) ⟨by norm_num, le_rfl⟩ with ⟨ν₀, hν₀_pos, hν₀⟩
  exact ⟨ν₀, hν₀_pos, hν₀ ν₀ le_rfl⟩

end Papers.arxiv_2105_07403
