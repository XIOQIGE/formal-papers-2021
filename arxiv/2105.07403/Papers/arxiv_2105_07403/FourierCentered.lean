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

public import Papers.arxiv_2105_07403.Defs

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.Basic

/-!
# Fourier Positivity Analysis of the Second-Order Centered `θ`-Method Discretization

This module formalizes the discrete Fourier symmetry analysis, even/odd grid-size parity
dichotomy, large-CFL asymptotic positivity engine, eigenvalue power-sum necessary conditions, and
negative-speed symmetry from Section 2.1 of Yiannis Hadjimichael, David I. Ketcheson, and Lajos
Lóczi, *Positivity preservation of implicit discretizations of the advection equation*
(`arXiv:2105.07403v1`), under standard Lean axioms.

## Main declarations

- **Angle wrap-around, Fourier symmetry sums, and special first-row entries**:
  `cos_pred_mul_fourierAngle`, `sin_pred_mul_fourierAngle`, `sum_sin_mul_fourierAngle_eq_zero`,
  `sum_sin_mul_cos_fourierAngle_eq_zero`, `sum_cos_mul_fourierAngle_eq_zero`,
  `sum_centeredThetaMatrix_imag_eq_zero`, `centeredThetaMatrix_firstRow_zero`,
  `centeredThetaMatrix_firstRow_one`, `centeredThetaMatrix_firstRow_last`.
- **Even grid-size parity analysis**: `centeredThetaMatrix_firstRow_of_even_evenIdx`,
  `centeredThetaMatrix_firstRow_of_even_oddIdx`, `centeredThetaMatrix_firstRow_last_of_even`,
  `centeredThetaMatrix_firstRow_last_lt_zero_of_even`,
  `centeredThetaMatrix_firstRow_one_eq_neg_last_of_even`.
- **General skew-symmetric nonzero-mode asymptotic engine and odd-grid specialization**:
  `tendsto_thetaStepMatrix_zero_zero_atTop`, `tendsto_thetaStepMatrix_firstRow_atTop`,
  `thetaStepMatrix_zero_zero_limit_pos_iff`, `boundaryModeSummand`,
  `hasDerivAt_boundaryModeSummand`, `deriv_boundaryModeSummand_lt_zero`,
  `strictAntiOn_thetaStepMatrix_zero_zero_boundary`, `thetaStepMatrix_zero_zero_pos_of_boundary`,
  `exists_cfl_forall_thetaStepMatrix_pos_of_nonzero_modes`,
  `exists_cfl_forall_isEntrywiseNonneg_thetaStepMatrix_of_nonzero_modes`,
  `sin_fourierAngle_ne_zero_of_odd`, `tendsto_centeredThetaMatrix_zero_zero_atTop`,
  `tendsto_centeredThetaMatrix_firstRow_atTop`,
  `strictAntiOn_centeredThetaMatrix_zero_zero_boundary`,
  `centeredThetaMatrix_zero_zero_pos_of_boundary`.
- **Parity dichotomy for positivity preservation of the centered `θ`-method**:
  `exists_centeredThetaMatrix_entry_lt_zero_of_even`,
  `not_isEntrywiseNonneg_centeredThetaMatrix_of_even`,
  `not_isFullyDiscretePosPreserving_centeredThetaMatrix_of_even`,
  `not_isFullyDiscretePosPreserving_centeredThetaMatrix_cflNumber_of_even`,
  `exists_cfl_forall_isEntrywiseNonneg_centeredThetaMatrix_of_odd`,
  `exists_dt_forall_isEntrywiseNonneg_centeredThetaMatrix_of_odd`,
  `exists_dt_forall_isFullyDiscretePosPreserving_centeredThetaMatrix_of_odd`.
- **Eigenvalue power-sum trace bounds and negative-speed symmetry**:
  `nonneg_matrix_trace_pow_bounds`, `centeredThetaEigenvalue`,
  `sum_centeredThetaEigenvalue_pow_eq_trace`, `centeredThetaMatrix_eigenvalue_power_sum_bounds`,
  `centeredThetaMatrix_neg_nu_firstRow_symm`, `isEntrywiseNonneg_centeredThetaMatrix_neg_nu_iff`.

## Source correspondence

- Section 2.1 (``, `positivity.tex`, lines 455–772):
  - ``, `` (lines 531–579): angle wrap-around,
    vanishing imaginary/sine sums, and special first-row formulas (`M_{1,1}`, `M_{1,2}`, `M_{1,m}`).
  - Case 1, even `m` (lines 581–612): odd/even column reductions, `M_{1,m} < 0`, and
    `M_{1,2} = -M_{1,m}`.
  - Case 2, odd `m` (lines 613–675): large-CFL limits, `boundaryModeSummand` derivative and strict
    monotonicity at `θ = (m - 1) / m`, and strict/non-negative asymptotic positivity.
  - Theorem 1 (``, lines 676–685): even-`m` negativity and odd-`m` large-`Δt`/`ν`
    positivity preservation.
  - Remark 4 (``, lines 695–729): `nonneg_matrix_trace_pow_bounds`,
    `centeredThetaEigenvalue`, `sum_centeredThetaEigenvalue_pow_eq_trace`,
    `centeredThetaMatrix_eigenvalue_power_sum_bounds`.
  - Remark 5 (lines 769–772): `centeredThetaMatrix_neg_nu_firstRow_symm`,
    `isEntrywiseNonneg_centeredThetaMatrix_neg_nu_iff`.

## Formalization Notes

None.
-/

public section

open Filter
open scoped BigOperators Matrix Topology

namespace Papers.arxiv_2105_07403

/-! ### 1. Symmetry identities, vanishing imaginary sums, and special first-row entries -/

private lemma pred_mul_fourierAngle_eq {m : ℕ} (hm : 1 ≤ m) (ℓ : Fin m) :
    ((m - 1 : ℕ) : ℝ) * fourierAngle m ℓ = (ℓ : ℕ) * (2 * Real.pi) - fourierAngle m ℓ := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [Nat.cast_sub hm, Nat.cast_one, fourierAngle_apply]
  field_simp [hm_ne]

/-- Wrap-around cosine identity `cos((m - 1) ξ_ℓ) = cos(ξ_ℓ)` for discrete Fourier angles. -/
theorem cos_pred_mul_fourierAngle {m : ℕ} (hm : 1 ≤ m) (ℓ : Fin m) :
    Real.cos (((m - 1 : ℕ) : ℝ) * fourierAngle m ℓ) = Real.cos (fourierAngle m ℓ) := by
  rw [pred_mul_fourierAngle_eq hm, Real.cos_nat_mul_two_pi_sub]

/-- Wrap-around sine identity `sin((m - 1) ξ_ℓ) = -sin(ξ_ℓ)` for discrete Fourier angles. -/
theorem sin_pred_mul_fourierAngle {m : ℕ} (hm : 1 ≤ m) (ℓ : Fin m) :
    Real.sin (((m - 1 : ℕ) : ℝ) * fourierAngle m ℓ) = -Real.sin (fourierAngle m ℓ) := by
  rw [pred_mul_fourierAngle_eq hm, Real.sin_nat_mul_two_pi_sub]

private lemma mul_fourierAngle_neg_eq {m : ℕ} [NeZero m] (j : ℕ) {ℓ : Fin m} (hℓ0 : (ℓ : ℕ) ≠ 0) :
    (j : ℝ) * fourierAngle m (-ℓ) = (j : ℕ) * (2 * Real.pi) - (j : ℝ) * fourierAngle m ℓ := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  have hneg_val : ((-ℓ : Fin m) : ℕ) = m - (ℓ : ℕ) := by
    rw [Fin.val_neg', Nat.mod_eq_of_lt (by have := ℓ.isLt; omega)]
  rw [fourierAngle_apply, fourierAngle_apply, hneg_val, Nat.cast_sub (by have := ℓ.isLt; omega)]
  field_simp [hm_ne]

private lemma cos_mul_fourierAngle_neg {m : ℕ} (j : ℕ) (ℓ : Fin m) :
    Real.cos ((j : ℝ) * fourierAngle m (-ℓ)) = Real.cos ((j : ℝ) * fourierAngle m ℓ) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · exact Fin.elim0 ℓ
  · have : NeZero m := ⟨hm_pos.ne'⟩
    by_cases hℓ0 : (ℓ : ℕ) = 0
    · rw [show ℓ = 0 from Fin.ext hℓ0, neg_zero]
    · rw [mul_fourierAngle_neg_eq j hℓ0, Real.cos_nat_mul_two_pi_sub]

private lemma sin_mul_fourierAngle_neg {m : ℕ} (j : ℕ) (ℓ : Fin m) :
    Real.sin ((j : ℝ) * fourierAngle m (-ℓ)) = -Real.sin ((j : ℝ) * fourierAngle m ℓ) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · exact Fin.elim0 ℓ
  · have : NeZero m := ⟨hm_pos.ne'⟩
    by_cases hℓ0 : (ℓ : ℕ) = 0
    · rw [show ℓ = 0 from Fin.ext hℓ0, neg_zero, fourierAngle_zero, mul_zero, Real.sin_zero,
        neg_zero]
    · rw [mul_fourierAngle_neg_eq j hℓ0, Real.sin_nat_mul_two_pi_sub]

private lemma sin_fourierAngle_neg {m : ℕ} (ℓ : Fin m) :
    Real.sin (fourierAngle m (-ℓ)) = -Real.sin (fourierAngle m ℓ) := by
  simpa using sin_mul_fourierAngle_neg 1 ℓ

private lemma sum_eq_zero_of_neg_eq_neg {m : ℕ} {f : Fin m → ℝ}
    (hf : ∀ ℓ : Fin m, f (-ℓ) = -f ℓ) : (∑ ℓ : Fin m, f ℓ) = 0 := by
  have hsum : (∑ ℓ : Fin m, f ℓ) = -(∑ ℓ : Fin m, f ℓ) := by
    calc
      (∑ ℓ : Fin m, f ℓ) = ∑ ℓ : Fin m, f (-ℓ) := (Equiv.sum_comp (Equiv.neg (Fin m)) f).symm
      _ = ∑ ℓ : Fin m, -f ℓ := Finset.sum_congr rfl fun ℓ _ ↦ hf ℓ
      _ = -(∑ ℓ : Fin m, f ℓ) := Finset.sum_neg_distrib f
  linarith

/-- Odd-symmetry cancellation `∑_ℓ sin(j ξ_ℓ) = 0` for any grid size `m` and frequency `j`. -/
theorem sum_sin_mul_fourierAngle_eq_zero {m : ℕ} (j : ℕ) :
    (∑ ℓ : Fin m, Real.sin ((j : ℝ) * fourierAngle m ℓ)) = 0 :=
  sum_eq_zero_of_neg_eq_neg (sin_mul_fourierAngle_neg j)

/-- Odd-symmetry cancellation `∑_ℓ sin(ξ_ℓ) cos(j ξ_ℓ) = 0` for any grid size `m` and
frequency `j`. -/
theorem sum_sin_mul_cos_fourierAngle_eq_zero {m : ℕ} (j : ℕ) :
    (∑ ℓ : Fin m, Real.sin (fourierAngle m ℓ) * Real.cos ((j : ℝ) * fourierAngle m ℓ)) = 0 :=
  sum_eq_zero_of_neg_eq_neg fun ℓ ↦ by
    rw [sin_fourierAngle_neg, cos_mul_fourierAngle_neg, neg_mul]

/-- Discrete Fourier cosine orthogonality `∑_ℓ cos(j ξ_ℓ) = 0` for `1 ≤ j < m`. -/
theorem sum_cos_mul_fourierAngle_eq_zero {m : ℕ} {j : ℕ} (hj : 1 ≤ j) (hjm : j < m) :
    (∑ ℓ : Fin m, Real.cos ((j : ℝ) * fourierAngle m ℓ)) = 0 := by
  have : NeZero m := ⟨by omega⟩
  have hsqrt_sq : (Real.sqrt m : ℂ) * (Real.sqrt m : ℂ) = (m : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg m), Complex.ofReal_natCast]
  set jFin : Fin m := ⟨j, hjm⟩
  have hj_ne : jFin ≠ 0 := fun heq ↦ by have hv := congrArg Fin.val heq; dsimp [jFin] at hv; omega
  have horth : (dftUnitary m * (dftUnitary m)ᴴ) jFin 0 = 0 := by
    rw [dftUnitary_mul_conjTranspose_self, Matrix.one_apply_ne hj_ne]
  rw [Matrix.mul_apply] at horth
  have hterm : ∀ ℓ : Fin m, dftUnitary m jFin ℓ * (dftUnitary m)ᴴ ℓ 0 =
      (1 / (m : ℂ)) * Complex.exp ((((j : ℝ) * fourierAngle m ℓ : ℝ) : ℂ) * Complex.I) := by
    intro ℓ
    rw [Matrix.conjTranspose_apply, dftUnitary_apply, dftUnitary_apply]
    simp only [Fin.val_zero, Nat.cast_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one,
      RCLike.star_def, map_inv₀, Complex.conj_ofReal]
    have hexp : Complex.exp (Complex.I * (jFin : ℂ) * fourierAngle m ℓ) =
        Complex.exp ((((j : ℝ) * fourierAngle m ℓ : ℝ) : ℂ) * Complex.I) := by
      congr 1; dsimp [jFin]; push_cast; ring
    rw [hexp]
    calc
      (Real.sqrt m : ℂ)⁻¹ * Complex.exp ((((j : ℝ) * fourierAngle m ℓ : ℝ) : ℂ) * Complex.I) *
          (Real.sqrt m : ℂ)⁻¹
        = ((Real.sqrt m : ℂ)⁻¹ * (Real.sqrt m : ℂ)⁻¹) *
            Complex.exp ((((j : ℝ) * fourierAngle m ℓ : ℝ) : ℂ) * Complex.I) := by ring
      _ = (1 / (m : ℂ)) *
            Complex.exp ((((j : ℝ) * fourierAngle m ℓ : ℝ) : ℂ) * Complex.I) := by
          rw [← mul_inv, hsqrt_sq, one_div]
  simp_rw [hterm, ← Finset.mul_sum] at horth
  have hm_ne : (1 / (m : ℂ)) ≠ 0 := one_div_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne m))
  have hre := congrArg Complex.re ((mul_eq_zero.mp horth).resolve_left hm_ne)
  rw [Complex.zero_re, Complex.re_sum] at hre
  have hterm_re : ∀ ℓ : Fin m,
      (Complex.exp ((((j : ℝ) * fourierAngle m ℓ : ℝ) : ℂ) * Complex.I)).re =
        Real.cos ((j : ℝ) * fourierAngle m ℓ) := fun _ ↦ Complex.exp_ofReal_mul_I_re _
  simp_rw [hterm_re] at hre
  exact hre

/-- Vanishing of the imaginary-part sum in the discrete Fourier expansion of the first row of
`centeredThetaMatrix`. -/
theorem sum_centeredThetaMatrix_imag_eq_zero {m : ℕ} (θ ν : ℝ) (j : Fin m) :
    (∑ ℓ : Fin m,
      (((1 - θ * (1 - θ) * ν ^ 2 * (Real.sin (fourierAngle m ℓ)) ^ 2) *
          Real.sin ((j : ℝ) * fourierAngle m ℓ) -
          ν * Real.sin (fourierAngle m ℓ) * Real.cos ((j : ℝ) * fourierAngle m ℓ)) /
        (1 + θ ^ 2 * ν ^ 2 * (Real.sin (fourierAngle m ℓ)) ^ 2))) = 0 :=
  sum_eq_zero_of_neg_eq_neg fun ℓ ↦ by
    rw [sin_fourierAngle_neg, sin_mul_fourierAngle_neg, cos_mul_fourierAngle_neg]; ring

/-- Explicit trigonometric formula for the diagonal first-row entry
`centeredThetaMatrix m θ ν 0 0` (`m ≥ 3`). -/
theorem centeredThetaMatrix_firstRow_zero {m : ℕ} [NeZero m] (hm : 3 ≤ m) (θ ν : ℝ) :
    centeredThetaMatrix m θ ν 0 0 =
      (1 / (m : ℝ)) * ∑ ℓ : Fin m,
        (1 - θ * (1 - θ) * ν ^ 2 * (Real.sin (fourierAngle m ℓ)) ^ 2) /
          (1 + θ ^ 2 * ν ^ 2 * (Real.sin (fourierAngle m ℓ)) ^ 2) := by
  rw [centeredThetaMatrix_firstRow_eq_sum_trig hm θ ν 0]
  congr 1; exact Finset.sum_congr rfl fun ℓ _ ↦ by simp

/-- Explicit trigonometric formula for the superdiagonal first-row entry
`centeredThetaMatrix m θ ν 0 1` (`m ≥ 3`). -/
theorem centeredThetaMatrix_firstRow_one {m : ℕ} [NeZero m] (hm : 3 ≤ m) (θ ν : ℝ) :
    centeredThetaMatrix m θ ν 0 ⟨1, by omega⟩ =
      (1 / (m : ℝ)) * ∑ ℓ : Fin m,
        (((1 - θ * (1 - θ) * ν ^ 2 * (Real.sin (fourierAngle m ℓ)) ^ 2) *
            Real.cos (fourierAngle m ℓ) + ν * (Real.sin (fourierAngle m ℓ)) ^ 2) /
          (1 + θ ^ 2 * ν ^ 2 * (Real.sin (fourierAngle m ℓ)) ^ 2)) := by
  rw [centeredThetaMatrix_firstRow_eq_sum_trig hm θ ν ⟨1, by omega⟩]
  congr 1
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  dsimp
  rw [Nat.cast_one, one_mul]
  ring

/-- Explicit trigonometric formula for the last first-row entry
`centeredThetaMatrix m θ ν 0 (m - 1)` (`m ≥ 3`). -/
theorem centeredThetaMatrix_firstRow_last {m : ℕ} [NeZero m] (hm : 3 ≤ m) (θ ν : ℝ) :
    centeredThetaMatrix m θ ν 0 ⟨m - 1, by omega⟩ =
      (1 / (m : ℝ)) * ∑ ℓ : Fin m,
        (((1 - θ * (1 - θ) * ν ^ 2 * (Real.sin (fourierAngle m ℓ)) ^ 2) *
            Real.cos (fourierAngle m ℓ) - ν * (Real.sin (fourierAngle m ℓ)) ^ 2) /
          (1 + θ ^ 2 * ν ^ 2 * (Real.sin (fourierAngle m ℓ)) ^ 2)) := by
  have hm1 : 1 ≤ m := by omega
  rw [centeredThetaMatrix_firstRow_eq_sum_trig hm θ ν ⟨m - 1, by omega⟩]
  congr 1
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  dsimp
  rw [cos_pred_mul_fourierAngle hm1, sin_pred_mul_fourierAngle hm1]
  ring

/-! ### 2. Even grid-size parity analysis -/

private lemma fourierAngle_add_half_cases {m : ℕ} (hm : 2 ≤ m) (heven : Even m) (ℓ : Fin m) :
    fourierAngle m (ℓ + ⟨m / 2, by omega⟩) = fourierAngle m ℓ + Real.pi ∨
      fourierAngle m (ℓ + ⟨m / 2, by omega⟩) = fourierAngle m ℓ - Real.pi := by
  rcases heven with ⟨k, hk⟩
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hdiv : m / 2 = k := by omega
  have h2k : (m : ℝ) = 2 * (k : ℝ) := by rw [hk]; push_cast; ring
  have hk_ne : (k : ℝ) ≠ 0 := fun hk0 ↦ hm_ne (by rw [h2k, hk0, mul_zero])
  set half : Fin m := ⟨m / 2, by omega⟩
  by_cases hlt : (ℓ : ℕ) + m / 2 < m
  · left
    have hval : ((ℓ + half : Fin m) : ℕ) = (ℓ : ℕ) + k := by
      rw [Fin.val_add, Nat.mod_eq_of_lt hlt, hdiv]
    rw [fourierAngle_apply, fourierAngle_apply, hval, Nat.cast_add, h2k]; field_simp [hk_ne]
  · right
    have hval : ((ℓ + half : Fin m) : ℕ) = (ℓ : ℕ) + k - m := by
      have hsub_lt : (ℓ : ℕ) + m / 2 - m < m := by have := ℓ.isLt; omega
      rw [Fin.val_add, show (ℓ : ℕ) + (half : ℕ) = ((ℓ : ℕ) + m / 2 - m) + m by
        dsimp [half]; omega, Nat.add_mod_right, Nat.mod_eq_of_lt hsub_lt, hdiv]
    rw [fourierAngle_apply, fourierAngle_apply, hval, Nat.cast_sub (by omega), Nat.cast_add, h2k]
    field_simp [hk_ne]; ring

private lemma sin_fourierAngle_add_half {m : ℕ} (hm : 2 ≤ m) (heven : Even m) (ℓ : Fin m) :
    Real.sin (fourierAngle m (ℓ + ⟨m / 2, by omega⟩)) = -Real.sin (fourierAngle m ℓ) := by
  rcases fourierAngle_add_half_cases hm heven ℓ with h | h <;> rw [h]
  · exact Real.sin_add_pi _
  · exact Real.sin_sub_pi _

private lemma sin_mul_fourierAngle_add_half_of_even {m : ℕ} (hm : 2 ≤ m) (heven : Even m)
    {j : ℕ} (hj : Even j) (ℓ : Fin m) :
    Real.sin ((j : ℝ) * fourierAngle m (ℓ + ⟨m / 2, by omega⟩)) =
      Real.sin ((j : ℝ) * fourierAngle m ℓ) := by
  rcases hj with ⟨r, rfl⟩
  rcases fourierAngle_add_half_cases hm heven ℓ with h | h <;> rw [h]
  · rw [show ((r + r : ℕ) : ℝ) * (fourierAngle m ℓ + Real.pi) =
      ((r + r : ℕ) : ℝ) * fourierAngle m ℓ + (r : ℕ) * (2 * Real.pi) by push_cast; ring,
      Real.sin_add_nat_mul_two_pi]
  · rw [show ((r + r : ℕ) : ℝ) * (fourierAngle m ℓ - Real.pi) =
      ((r + r : ℕ) : ℝ) * fourierAngle m ℓ - (r : ℕ) * (2 * Real.pi) by push_cast; ring,
      Real.sin_sub_nat_mul_two_pi]

private lemma cos_mul_fourierAngle_add_half_of_odd {m : ℕ} (hm : 2 ≤ m) (heven : Even m)
    {j : ℕ} (hj : Odd j) (ℓ : Fin m) :
    Real.cos ((j : ℝ) * fourierAngle m (ℓ + ⟨m / 2, by omega⟩)) =
      -Real.cos ((j : ℝ) * fourierAngle m ℓ) := by
  rcases hj with ⟨r, rfl⟩
  rcases fourierAngle_add_half_cases hm heven ℓ with h | h <;> rw [h]
  · rw [show ((2 * r + 1 : ℕ) : ℝ) * (fourierAngle m ℓ + Real.pi) =
      (((2 * r + 1 : ℕ) : ℝ) * fourierAngle m ℓ + Real.pi) + (r : ℕ) * (2 * Real.pi) by
        push_cast; ring, Real.cos_add_nat_mul_two_pi, Real.cos_add_pi]
  · rw [show ((2 * r + 1 : ℕ) : ℝ) * (fourierAngle m ℓ - Real.pi) =
      (((2 * r + 1 : ℕ) : ℝ) * fourierAngle m ℓ - Real.pi) - (r : ℕ) * (2 * Real.pi) by
        push_cast; ring, Real.cos_sub_nat_mul_two_pi, Real.cos_sub_pi]

private lemma sum_eq_zero_of_shift_eq_neg {m : ℕ} [NeZero m] (s : Fin m) {f : Fin m → ℝ}
    (hf : ∀ ℓ : Fin m, f (ℓ + s) = -f ℓ) : (∑ ℓ : Fin m, f ℓ) = 0 := by
  have hsum : (∑ ℓ : Fin m, f ℓ) = -(∑ ℓ : Fin m, f ℓ) := by
    calc
      (∑ ℓ : Fin m, f ℓ) = ∑ ℓ : Fin m, f (ℓ + s) := (Equiv.sum_comp (Equiv.addRight s) f).symm
      _ = ∑ ℓ : Fin m, -f ℓ := Finset.sum_congr rfl fun ℓ _ ↦ hf ℓ
      _ = -(∑ ℓ : Fin m, f ℓ) := Finset.sum_neg_distrib f
  linarith

private lemma centeredThetaMatrix_firstRow_split_cos_sin {m : ℕ} [NeZero m] (hm : 3 ≤ m)
    (θ ν : ℝ) (j : Fin m) :
    centeredThetaMatrix m θ ν 0 j =
      (1 / (m : ℝ)) *
        ((∑ ℓ : Fin m,
            ((1 - θ * (1 - θ) * ν ^ 2 * (Real.sin (fourierAngle m ℓ)) ^ 2) *
                Real.cos ((j : ℝ) * fourierAngle m ℓ)) /
              (1 + θ ^ 2 * ν ^ 2 * (Real.sin (fourierAngle m ℓ)) ^ 2)) +
          ∑ ℓ : Fin m,
            (ν * Real.sin (fourierAngle m ℓ) * Real.sin ((j : ℝ) * fourierAngle m ℓ)) /
              (1 + θ ^ 2 * ν ^ 2 * (Real.sin (fourierAngle m ℓ)) ^ 2)) := by
  rw [centeredThetaMatrix_firstRow_eq_sum_trig hm θ ν j, ← Finset.sum_add_distrib]
  congr 1; exact Finset.sum_congr rfl fun ℓ _ ↦ add_div _ _ _

/-- For even `m ≥ 4` and even `0`-based column index `j` (corresponding to odd `1`-based column
indices), the sine-product contribution vanishes and `M_{0, j}` reduces to the pure cosine sum. -/
theorem centeredThetaMatrix_firstRow_of_even_evenIdx {m : ℕ} [NeZero m] (hm : 4 ≤ m)
    (heven : Even m) (θ ν : ℝ) {j : Fin m} (hj : Even (j : ℕ)) :
    centeredThetaMatrix m θ ν 0 j =
      (1 / (m : ℝ)) * ∑ ℓ : Fin m,
        ((1 - θ * (1 - θ) * ν ^ 2 * (Real.sin (fourierAngle m ℓ)) ^ 2) *
            Real.cos ((j : ℝ) * fourierAngle m ℓ)) /
          (1 + θ ^ 2 * ν ^ 2 * (Real.sin (fourierAngle m ℓ)) ^ 2) := by
  have hm2 : 2 ≤ m := by omega
  rw [centeredThetaMatrix_firstRow_split_cos_sin (by omega) θ ν j]
  have hzero : (∑ ℓ : Fin m,
      (ν * Real.sin (fourierAngle m ℓ) * Real.sin ((j : ℝ) * fourierAngle m ℓ)) /
        (1 + θ ^ 2 * ν ^ 2 * (Real.sin (fourierAngle m ℓ)) ^ 2)) = 0 :=
    sum_eq_zero_of_shift_eq_neg ⟨m / 2, by omega⟩ fun ℓ ↦ by
      rw [sin_fourierAngle_add_half hm2 heven ℓ,
        sin_mul_fourierAngle_add_half_of_even hm2 heven hj ℓ]; ring
  rw [hzero, add_zero]

/-- For even `m ≥ 4` and odd `0`-based column index `j` (corresponding to even `1`-based column
indices), the cosine contribution vanishes and `M_{0, j}` reduces to the pure sine-product sum. -/
theorem centeredThetaMatrix_firstRow_of_even_oddIdx {m : ℕ} [NeZero m] (hm : 4 ≤ m)
    (heven : Even m) (θ ν : ℝ) {j : Fin m} (hj : Odd (j : ℕ)) :
    centeredThetaMatrix m θ ν 0 j =
      (1 / (m : ℝ)) * ∑ ℓ : Fin m,
        (ν * Real.sin (fourierAngle m ℓ) * Real.sin ((j : ℝ) * fourierAngle m ℓ)) /
          (1 + θ ^ 2 * ν ^ 2 * (Real.sin (fourierAngle m ℓ)) ^ 2) := by
  have hm2 : 2 ≤ m := by omega
  rw [centeredThetaMatrix_firstRow_split_cos_sin (by omega) θ ν j]
  have hzero : (∑ ℓ : Fin m,
      ((1 - θ * (1 - θ) * ν ^ 2 * (Real.sin (fourierAngle m ℓ)) ^ 2) *
          Real.cos ((j : ℝ) * fourierAngle m ℓ)) /
        (1 + θ ^ 2 * ν ^ 2 * (Real.sin (fourierAngle m ℓ)) ^ 2)) = 0 :=
    sum_eq_zero_of_shift_eq_neg ⟨m / 2, by omega⟩ fun ℓ ↦ by
      rw [sin_fourierAngle_add_half hm2 heven ℓ,
        cos_mul_fourierAngle_add_half_of_odd hm2 heven hj ℓ]; ring
  rw [hzero, zero_add]

/-- Simplified negative-definite sum representation of the last first-row entry
`centeredThetaMatrix m θ ν 0 (m - 1)` when `m ≥ 4` is even. -/
theorem centeredThetaMatrix_firstRow_last_of_even {m : ℕ} [NeZero m] (hm : 4 ≤ m)
    (heven : Even m) (θ ν : ℝ) :
    centeredThetaMatrix m θ ν 0 ⟨m - 1, by omega⟩ =
      (1 / (m : ℝ)) * ∑ ℓ : Fin m,
        (-ν * (Real.sin (fourierAngle m ℓ)) ^ 2) /
          (1 + θ ^ 2 * ν ^ 2 * (Real.sin (fourierAngle m ℓ)) ^ 2) := by
  have hodd_last : Odd ((⟨m - 1, by omega⟩ : Fin m) : ℕ) := by
    rcases heven with ⟨k, hk⟩; exact ⟨k - 1, by dsimp; omega⟩
  rw [centeredThetaMatrix_firstRow_of_even_oddIdx hm heven θ ν hodd_last]
  congr 1; refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  dsimp; rw [sin_pred_mul_fourierAngle (by omega)]; ring

/-- For even `m ≥ 4`, arbitrary `θ : ℝ`, and `ν > 0`, the last first-row entry
`centeredThetaMatrix m θ ν 0 (m - 1)` is strictly negative. -/
theorem centeredThetaMatrix_firstRow_last_lt_zero_of_even {m : ℕ} [NeZero m] (hm : 4 ≤ m)
    (heven : Even m) (θ : ℝ) {ν : ℝ} (hν : 0 < ν) :
    centeredThetaMatrix m θ ν 0 ⟨m - 1, by omega⟩ < 0 := by
  rw [centeredThetaMatrix_firstRow_last_of_even hm heven θ ν]
  set f : Fin m → ℝ := fun ℓ ↦
    (-ν * (Real.sin (fourierAngle m ℓ)) ^ 2) /
      (1 + θ ^ 2 * ν ^ 2 * (Real.sin (fourierAngle m ℓ)) ^ 2)
  set ℓ₁ : Fin m := ⟨1, by omega⟩
  have hf_nonpos : ∀ ℓ : Fin m, f ℓ ≤ 0 := fun ℓ ↦
    div_nonpos_of_nonpos_of_nonneg
      (by nlinarith [sq_nonneg (Real.sin (fourierAngle m ℓ)), hν]) (by positivity)
  have hm_ge : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hangle_pos : 0 < fourierAngle m ℓ₁ := by rw [fourierAngle_apply]; dsimp [ℓ₁]; positivity
  have hangle_lt_pi : fourierAngle m ℓ₁ < Real.pi := by
    rw [fourierAngle_apply]; dsimp [ℓ₁]
    rw [Nat.cast_one, mul_one, div_lt_iff₀ (by positivity)]; nlinarith [Real.pi_pos]
  have hsin_pos : 0 < Real.sin (fourierAngle m ℓ₁) :=
    Real.sin_pos_of_pos_of_lt_pi hangle_pos hangle_lt_pi
  have hf₁_neg : f ℓ₁ < 0 :=
    div_neg_of_neg_of_pos (by nlinarith [sq_pos_of_pos hsin_pos, hν]) (by positivity)
  have hsum_neg : (∑ ℓ : Fin m, f ℓ) < 0 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ℓ₁)]
    linarith [Finset.sum_nonpos fun ℓ (_ : ℓ ∈ Finset.univ.erase ℓ₁) ↦ hf_nonpos ℓ]
  exact mul_neg_of_pos_of_neg (by positivity) hsum_neg

/-- Skew-symmetry between the second and last first-row entries `M_{0, 1} = -M_{0, m - 1}` when
`m ≥ 4` is even. -/
theorem centeredThetaMatrix_firstRow_one_eq_neg_last_of_even {m : ℕ} [NeZero m] (hm : 4 ≤ m)
    (heven : Even m) (θ ν : ℝ) :
    centeredThetaMatrix m θ ν 0 ⟨1, by omega⟩ =
      -centeredThetaMatrix m θ ν 0 ⟨m - 1, by omega⟩ := by
  have hodd_one : Odd ((⟨1, by omega⟩ : Fin m) : ℕ) := odd_one
  rw [centeredThetaMatrix_firstRow_of_even_oddIdx hm heven θ ν hodd_one,
    centeredThetaMatrix_firstRow_last_of_even hm heven θ ν, ← mul_neg, ← Finset.sum_neg_distrib]
  congr 1; refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  simp only [Nat.cast_one, one_mul]; ring

/-! ### 3. General skew-symmetric nonzero-mode asymptotic engine and odd-grid specialization -/

private lemma thetaStepMatrix_firstRow_split_zero {m : ℕ} [NeZero m] {c : Fin m → ℝ}
    (hskew : (Matrix.rowCirculant c)ᵀ = -Matrix.rowCirculant c) {ψ : Fin m → ℝ}
    (heig : ∀ ℓ : Fin m, rowCirculantEigenvalues c ℓ = Complex.I * (ψ ℓ : ℂ))
    (hψ0 : ψ 0 = 0) (θ ν : ℝ) (j : Fin m) :
    thetaStepMatrix (Matrix.rowCirculant c) θ ν 0 j =
      (1 / (m : ℝ)) *
        (1 + ∑ ℓ ∈ Finset.univ.erase (0 : Fin m),
          (((1 - θ * (1 - θ) * ν ^ 2 * (ψ ℓ) ^ 2) * Real.cos ((j : ℝ) * fourierAngle m ℓ) +
              ν * ψ ℓ * Real.sin ((j : ℝ) * fourierAngle m ℓ)) /
            (1 + θ ^ 2 * ν ^ 2 * (ψ ℓ) ^ 2))) := by
  rw [thetaStepMatrix_firstRow_eq_sum_trig hskew heig θ ν j,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin m))]
  congr 1; simp [hψ0]

private lemma tendsto_mode_trig_summand_atTop {θ s : ℝ} (hθ : θ ≠ 0) (hs : s ≠ 0) (C S : ℝ) :
    Tendsto
      (fun ν : ℝ ↦
        (((1 - θ * (1 - θ) * ν ^ 2 * s ^ 2) * C + ν * s * S) / (1 + θ ^ 2 * ν ^ 2 * s ^ 2)))
      atTop (𝓝 (-((1 - θ) / θ) * C)) := by
  have hinv : Tendsto (fun ν : ℝ ↦ ν⁻¹) atTop (𝓝 (0 : ℝ)) := tendsto_inv_atTop_zero
  have hinv_sq : Tendsto (fun ν : ℝ ↦ ν⁻¹ ^ 2) atTop (𝓝 ((0 : ℝ) ^ 2)) := hinv.pow 2
  have hnum :
      Tendsto (fun ν : ℝ ↦ C * ν⁻¹ ^ 2 - θ * (1 - θ) * s ^ 2 * C + s * S * ν⁻¹) atTop
        (𝓝 (C * (0 : ℝ) ^ 2 - θ * (1 - θ) * s ^ 2 * C + s * S * 0)) :=
    ((hinv_sq.const_mul C).sub_const _).add (hinv.const_mul (s * S))
  have hden :
      Tendsto (fun ν : ℝ ↦ ν⁻¹ ^ 2 + θ ^ 2 * s ^ 2) atTop (𝓝 ((0 : ℝ) ^ 2 + θ ^ 2 * s ^ 2)) :=
    hinv_sq.add_const _
  have hden_ne : (0 : ℝ) ^ 2 + θ ^ 2 * s ^ 2 ≠ 0 := by
    rw [zero_pow two_ne_zero, zero_add]; exact mul_ne_zero (pow_ne_zero 2 hθ) (pow_ne_zero 2 hs)
  have hdiv := hnum.div hden hden_ne
  have hlim_eq :
      (C * (0 : ℝ) ^ 2 - θ * (1 - θ) * s ^ 2 * C + s * S * 0) /
          ((0 : ℝ) ^ 2 + θ ^ 2 * s ^ 2) = -((1 - θ) / θ) * C := by field_simp [hθ, hs]; ring
  rw [hlim_eq] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [eventually_ne_atTop (0 : ℝ)] with ν hν
  dsimp only [Pi.div_apply]
  have hd_pos : 0 < 1 + θ ^ 2 * ν ^ 2 * s ^ 2 := by positivity
  have hd_inv_pos : 0 < ν⁻¹ ^ 2 + θ ^ 2 * s ^ 2 := by positivity
  rw [div_eq_div_iff hd_inv_pos.ne' hd_pos.ne']; field_simp [hν]

private lemma tendsto_thetaStepMatrix_firstRow_sum_atTop {m : ℕ} [NeZero m]
    {c : Fin m → ℝ} (hskew : (Matrix.rowCirculant c)ᵀ = -Matrix.rowCirculant c)
    {ψ : Fin m → ℝ} (heig : ∀ ℓ : Fin m, rowCirculantEigenvalues c ℓ = Complex.I * (ψ ℓ : ℂ))
    (hψ0 : ψ 0 = 0) (hψ_ne : ∀ ℓ : Fin m, ℓ ≠ 0 → ψ ℓ ≠ 0) {θ : ℝ} (hθ : 0 < θ) (j : Fin m) :
    Tendsto (fun ν : ℝ ↦ thetaStepMatrix (Matrix.rowCirculant c) θ ν 0 j) atTop
      (𝓝 ((1 / (m : ℝ)) *
        (1 + ∑ ℓ ∈ Finset.univ.erase (0 : Fin m),
          (-((1 - θ) / θ) * Real.cos ((j : ℝ) * fourierAngle m ℓ))))) := by
  have hfun :
      (fun ν : ℝ ↦ thetaStepMatrix (Matrix.rowCirculant c) θ ν 0 j) =
        fun ν : ℝ ↦
          (1 / (m : ℝ)) *
            (1 + ∑ ℓ ∈ Finset.univ.erase (0 : Fin m),
              (((1 - θ * (1 - θ) * ν ^ 2 * (ψ ℓ) ^ 2) * Real.cos ((j : ℝ) * fourierAngle m ℓ) +
                  ν * ψ ℓ * Real.sin ((j : ℝ) * fourierAngle m ℓ)) /
                (1 + θ ^ 2 * ν ^ 2 * (ψ ℓ) ^ 2))) :=
    funext fun ν ↦ thetaStepMatrix_firstRow_split_zero hskew heig hψ0 θ ν j
  rw [hfun]
  have hsum :=
    tendsto_finsetSum (Finset.univ.erase (0 : Fin m)) fun ℓ hℓ ↦
      tendsto_mode_trig_summand_atTop hθ.ne' (hψ_ne ℓ (Finset.ne_of_mem_erase hℓ))
        (Real.cos ((j : ℝ) * fourierAngle m ℓ)) (Real.sin ((j : ℝ) * fourierAngle m ℓ))
  exact (hsum.const_add 1).const_mul (1 / (m : ℝ))

/-- Large-CFL limit `lim_{ν → +∞} M_{0, 0} = 1 - (m - 1) / (m θ)` for any skew-symmetric
row-circulant discretization whose nonzero Fourier modes all have nonzero imaginary eigenvalues. -/
theorem tendsto_thetaStepMatrix_zero_zero_atTop {m : ℕ} [NeZero m] (hm : 2 ≤ m)
    {c : Fin m → ℝ} (hskew : (Matrix.rowCirculant c)ᵀ = -Matrix.rowCirculant c)
    {ψ : Fin m → ℝ} (heig : ∀ ℓ : Fin m, rowCirculantEigenvalues c ℓ = Complex.I * (ψ ℓ : ℂ))
    (hψ0 : ψ 0 = 0) (hψ_ne : ∀ ℓ : Fin m, ℓ ≠ 0 → ψ ℓ ≠ 0) {θ : ℝ} (hθ : 0 < θ) :
    Tendsto (fun ν : ℝ ↦ thetaStepMatrix (Matrix.rowCirculant c) θ ν 0 0)
      atTop (𝓝 (1 - ((m : ℝ) - 1) / ((m : ℝ) * θ))) := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hfull := tendsto_thetaStepMatrix_firstRow_sum_atTop hskew heig hψ0 hψ_ne hθ 0
  have hcard : (((Finset.univ.erase (0 : Fin m)).card : ℕ) : ℝ) = (m : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
      Nat.cast_sub (by omega), Nat.cast_one]
  have hlim_eq :
      (1 / (m : ℝ)) * (1 + ∑ ℓ ∈ Finset.univ.erase (0 : Fin m),
          (-((1 - θ) / θ) * Real.cos (((0 : Fin m) : ℝ) * fourierAngle m ℓ))) =
        1 - ((m : ℝ) - 1) / ((m : ℝ) * θ) := by
    simp only [Fin.val_zero, Nat.cast_zero, zero_mul, Real.cos_zero, mul_one, Finset.sum_const,
      nsmul_eq_mul, hcard]
    field_simp [hm_ne, hθ.ne']; ring
  rwa [hlim_eq] at hfull

/-- Large-CFL limit `lim_{ν → +∞} M_{0, j} = 1 / (m θ)` for every off-diagonal first-row entry
`j ≠ 0` of a skew-symmetric row-circulant discretization with nonzero imaginary eigenvalues on all
nonzero Fourier modes. -/
theorem tendsto_thetaStepMatrix_firstRow_atTop {m : ℕ} [NeZero m] (hm : 2 ≤ m)
    {c : Fin m → ℝ} (hskew : (Matrix.rowCirculant c)ᵀ = -Matrix.rowCirculant c)
    {ψ : Fin m → ℝ} (heig : ∀ ℓ : Fin m, rowCirculantEigenvalues c ℓ = Complex.I * (ψ ℓ : ℂ))
    (hψ0 : ψ 0 = 0) (hψ_ne : ∀ ℓ : Fin m, ℓ ≠ 0 → ψ ℓ ≠ 0) {θ : ℝ} (hθ : 0 < θ)
    {j : Fin m} (hj : j ≠ 0) :
    Tendsto (fun ν : ℝ ↦ thetaStepMatrix (Matrix.rowCirculant c) θ ν 0 j)
      atTop (𝓝 (1 / ((m : ℝ) * θ))) := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hfull := tendsto_thetaStepMatrix_firstRow_sum_atTop hskew heig hψ0 hψ_ne hθ j
  have hj_pos : 1 ≤ (j : ℕ) := Nat.one_le_iff_ne_zero.mpr fun h0 ↦ hj (Fin.ext h0)
  have hcos_all := sum_cos_mul_fourierAngle_eq_zero hj_pos j.isLt
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin m)),
    fourierAngle_zero, mul_zero, Real.cos_zero] at hcos_all
  have hcos_erase :
      (∑ ℓ ∈ Finset.univ.erase (0 : Fin m), Real.cos ((j : ℝ) * fourierAngle m ℓ)) = -1 := by
    linarith
  have hlim_eq :
      (1 / (m : ℝ)) * (1 + ∑ ℓ ∈ Finset.univ.erase (0 : Fin m),
          (-((1 - θ) / θ) * Real.cos ((j : ℝ) * fourierAngle m ℓ))) =
        1 / ((m : ℝ) * θ) := by
    rw [← Finset.mul_sum, hcos_erase]; field_simp [hm_ne, hθ.ne']; ring
  rwa [hlim_eq] at hfull

/-- Equivalence `1 - (m - 1) / (m θ) > 0 ↔ θ > (m - 1) / m` for `m ≥ 2` and `θ > 0`. -/
theorem thetaStepMatrix_zero_zero_limit_pos_iff {m : ℕ} (hm : 2 ≤ m) {θ : ℝ} (hθ : 0 < θ) :
    0 < 1 - ((m : ℝ) - 1) / ((m : ℝ) * θ) ↔ ((m : ℝ) - 1) / (m : ℝ) < θ := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  rw [sub_pos, div_lt_one (mul_pos hm_pos hθ), div_lt_iff₀ hm_pos, mul_comm θ (m : ℝ)]

/-- Single-mode summand `(m² - (m - 1) ν² s²) / (m² + (m - 1)² ν² s²)` appearing in the diagonal
entry `M_{0, 0}` at the critical implicitness parameter `θ = (m - 1) / m`. -/
noncomputable def boundaryModeSummand (m : ℕ) (s ν : ℝ) : ℝ :=
  ((m : ℝ) ^ 2 - ((m : ℝ) - 1) * ν ^ 2 * s ^ 2) /
    ((m : ℝ) ^ 2 + ((m : ℝ) - 1) ^ 2 * ν ^ 2 * s ^ 2)

/-- Definitional expansion of `boundaryModeSummand`. -/
theorem boundaryModeSummand_def (m : ℕ) (s ν : ℝ) :
    boundaryModeSummand m s ν =
      ((m : ℝ) ^ 2 - ((m : ℝ) - 1) * ν ^ 2 * s ^ 2) /
        ((m : ℝ) ^ 2 + ((m : ℝ) - 1) ^ 2 * ν ^ 2 * s ^ 2) := by rfl

/-- Pointwise evaluation of `boundaryModeSummand`. -/
@[simp, grind =]
theorem boundaryModeSummand_apply (m : ℕ) (s ν : ℝ) :
    boundaryModeSummand m s ν =
      ((m : ℝ) ^ 2 - ((m : ℝ) - 1) * ν ^ 2 * s ^ 2) /
        ((m : ℝ) ^ 2 + ((m : ℝ) - 1) ^ 2 * ν ^ 2 * s ^ 2) := by rfl

private lemma boundaryModeSummand_eq_theta_summand {m : ℕ} (hm : 1 ≤ m) (s ν : ℝ) :
    (1 - (((m : ℝ) - 1) / (m : ℝ)) * (1 - (((m : ℝ) - 1) / (m : ℝ))) * ν ^ 2 * s ^ 2) /
        (1 + (((m : ℝ) - 1) / (m : ℝ)) ^ 2 * ν ^ 2 * s ^ 2) =
      boundaryModeSummand m s ν := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hd1 : 1 + (((m : ℝ) - 1) / (m : ℝ)) ^ 2 * ν ^ 2 * s ^ 2 ≠ 0 := by positivity
  have hd2 : (m : ℝ) ^ 2 + ((m : ℝ) - 1) ^ 2 * ν ^ 2 * s ^ 2 ≠ 0 := by positivity
  rw [boundaryModeSummand_apply, div_eq_div_iff hd1 hd2]; field_simp [hm_ne]; ring

/-- Derivative of `ν ↦ boundaryModeSummand m s ν` (`m ≥ 1`), showing exact cancellation to
`-2 (m - 1) m³ ν s² / (m² + (m - 1)² ν² s²)²`. -/
theorem hasDerivAt_boundaryModeSummand {m : ℕ} (hm : 1 ≤ m) (s ν : ℝ) :
    HasDerivAt (boundaryModeSummand m s)
      (-(2 * ((m : ℝ) - 1) * (m : ℝ) ^ 3 * ν * s ^ 2) /
        (((m : ℝ) ^ 2 + ((m : ℝ) - 1) ^ 2 * ν ^ 2 * s ^ 2) ^ 2)) ν := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hsq : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * ν) ν := by
    simpa [pow_one] using (hasDerivAt_pow 2 ν)
  have hnum := ((hsq.const_mul ((m : ℝ) - 1)).mul_const (s ^ 2)).const_sub ((m : ℝ) ^ 2)
  have hden := ((hsq.const_mul (((m : ℝ) - 1) ^ 2)).mul_const (s ^ 2)).const_add ((m : ℝ) ^ 2)
  have hden_ne : (m : ℝ) ^ 2 + ((m : ℝ) - 1) ^ 2 * ν ^ 2 * s ^ 2 ≠ 0 := by positivity
  have hquot := hnum.div hden hden_ne
  have hfun_eq :
      ((fun x : ℝ ↦ (m : ℝ) ^ 2 - ((m : ℝ) - 1) * x ^ 2 * s ^ 2) /
          fun x : ℝ ↦ (m : ℝ) ^ 2 + ((m : ℝ) - 1) ^ 2 * x ^ 2 * s ^ 2) =
        boundaryModeSummand m s := funext fun x ↦ (boundaryModeSummand_apply m s x).symm
  have hderiv_eq :
      (-(((m : ℝ) - 1) * (2 * ν) * s ^ 2) *
            ((m : ℝ) ^ 2 + ((m : ℝ) - 1) ^ 2 * ν ^ 2 * s ^ 2) -
          ((m : ℝ) ^ 2 - ((m : ℝ) - 1) * ν ^ 2 * s ^ 2) *
            (((m : ℝ) - 1) ^ 2 * (2 * ν) * s ^ 2)) /
          ((m : ℝ) ^ 2 + ((m : ℝ) - 1) ^ 2 * ν ^ 2 * s ^ 2) ^ 2 =
        -(2 * ((m : ℝ) - 1) * (m : ℝ) ^ 3 * ν * s ^ 2) /
          (((m : ℝ) ^ 2 + ((m : ℝ) - 1) ^ 2 * ν ^ 2 * s ^ 2) ^ 2) := by congr 1; ring
  rwa [hfun_eq, hderiv_eq] at hquot

/-- Strict negativity of the derivative of `boundaryModeSummand m s` on `(0, ∞)` when `m ≥ 2` and
`s ≠ 0`. -/
theorem deriv_boundaryModeSummand_lt_zero {m : ℕ} (hm : 2 ≤ m) {s ν : ℝ}
    (hs : s ≠ 0) (hν : 0 < ν) :
    deriv (boundaryModeSummand m s) ν < 0 := by
  rw [(hasDerivAt_boundaryModeSummand (by omega) s ν).deriv]
  have hm_ge : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by linarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hs_pos : 0 < s ^ 2 := sq_pos_of_ne_zero hs
  exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (by positivity)) (by positivity)

/-- Strict decrease of `ν ↦ thetaStepMatrix (rowCirculant c) ((m - 1) / m) ν 0 0` on `[0, ∞)`
whenever `m ≥ 2` and all nonzero Fourier modes have nonzero imaginary eigenvalues. -/
theorem strictAntiOn_thetaStepMatrix_zero_zero_boundary {m : ℕ} [NeZero m] (hm : 2 ≤ m)
    {c : Fin m → ℝ} (hskew : (Matrix.rowCirculant c)ᵀ = -Matrix.rowCirculant c)
    {ψ : Fin m → ℝ} (heig : ∀ ℓ : Fin m, rowCirculantEigenvalues c ℓ = Complex.I * (ψ ℓ : ℂ))
    (hψ0 : ψ 0 = 0) (hψ_ne : ∀ ℓ : Fin m, ℓ ≠ 0 → ψ ℓ ≠ 0) :
    StrictAntiOn
      (fun ν : ℝ ↦
        thetaStepMatrix (Matrix.rowCirculant c) (((m : ℝ) - 1) / (m : ℝ)) ν 0 0)
      (Set.Ici 0) := by
  have hm1 : 1 ≤ m := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
  set g : ℝ → ℝ := fun ν ↦
    (1 / (m : ℝ)) * (1 + ∑ ℓ ∈ Finset.univ.erase (0 : Fin m), boundaryModeSummand m (ψ ℓ) ν)
  have hfg :
      (fun ν : ℝ ↦
          thetaStepMatrix (Matrix.rowCirculant c) (((m : ℝ) - 1) / (m : ℝ)) ν 0 0) = g := by
    funext ν
    rw [thetaStepMatrix_firstRow_split_zero hskew heig hψ0 (((m : ℝ) - 1) / (m : ℝ)) ν 0]
    dsimp [g]; congr 2; refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    rw [Nat.cast_zero, zero_mul, Real.cos_zero, Real.sin_zero, mul_one, mul_zero, add_zero]
    exact boundaryModeSummand_eq_theta_summand hm1 (ψ ℓ) ν
  rw [hfg]
  have hderiv : ∀ ν : ℝ,
      HasDerivAt g
        ((1 / (m : ℝ)) *
          ∑ ℓ ∈ Finset.univ.erase (0 : Fin m), deriv (boundaryModeSummand m (ψ ℓ)) ν) ν := by
    intro ν
    have hsum :
        HasDerivAt
          (fun x : ℝ ↦ ∑ ℓ ∈ Finset.univ.erase (0 : Fin m), boundaryModeSummand m (ψ ℓ) x)
          (∑ ℓ ∈ Finset.univ.erase (0 : Fin m), deriv (boundaryModeSummand m (ψ ℓ)) ν) ν :=
      HasDerivAt.fun_sum fun ℓ _ ↦ by
        have hd := hasDerivAt_boundaryModeSummand hm1 (ψ ℓ) ν; rwa [← hd.deriv] at hd
    simpa [g] using (hsum.const_add 1).const_mul (1 / (m : ℝ))
  have hdiff : Differentiable ℝ g := fun ν ↦ (hderiv ν).differentiableAt
  refine strictAntiOn_of_deriv_neg (convex_Ici 0) hdiff.continuous.continuousOn fun ν hν ↦ ?_
  rw [interior_Ici, Set.mem_Ioi] at hν
  rw [(hderiv ν).deriv]
  set ℓ₁ : Fin m := ⟨1, by omega⟩
  have hℓ₁_ne : ℓ₁ ≠ 0 := fun heq ↦ by have hv := congrArg Fin.val heq; dsimp [ℓ₁] at hv; omega
  have hℓ₁_mem : ℓ₁ ∈ Finset.univ.erase (0 : Fin m) :=
    Finset.mem_erase.mpr ⟨hℓ₁_ne, Finset.mem_univ _⟩
  have hsum_neg :
      (∑ ℓ ∈ Finset.univ.erase (0 : Fin m), deriv (boundaryModeSummand m (ψ ℓ)) ν) < 0 := by
    rw [← Finset.add_sum_erase _ _ hℓ₁_mem]
    have hd₁ := deriv_boundaryModeSummand_lt_zero hm (hψ_ne ℓ₁ hℓ₁_ne) hν
    have hrest : ∑ ℓ ∈ (Finset.univ.erase (0 : Fin m)).erase ℓ₁,
        deriv (boundaryModeSummand m (ψ ℓ)) ν ≤ 0 :=
      Finset.sum_nonpos fun ℓ hℓ ↦
        (deriv_boundaryModeSummand_lt_zero hm
          (hψ_ne ℓ (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hℓ))) hν).le
    linarith
  exact mul_neg_of_pos_of_neg (by positivity) hsum_neg

/-- Global strict positivity `0 < M_{0, 0}` for all `ν ≥ 0` at the boundary parameter
`θ = (m - 1) / m` whenever `m ≥ 2` and all nonzero Fourier modes have nonzero imaginary
eigenvalues. -/
theorem thetaStepMatrix_zero_zero_pos_of_boundary {m : ℕ} [NeZero m] (hm : 2 ≤ m)
    {c : Fin m → ℝ} (hskew : (Matrix.rowCirculant c)ᵀ = -Matrix.rowCirculant c)
    {ψ : Fin m → ℝ} (heig : ∀ ℓ : Fin m, rowCirculantEigenvalues c ℓ = Complex.I * (ψ ℓ : ℂ))
    (hψ0 : ψ 0 = 0) (hψ_ne : ∀ ℓ : Fin m, ℓ ≠ 0 → ψ ℓ ≠ 0) {ν : ℝ} (hν : 0 ≤ ν) :
    0 < thetaStepMatrix (Matrix.rowCirculant c) (((m : ℝ) - 1) / (m : ℝ)) ν 0 0 := by
  set θ₀ : ℝ := ((m : ℝ) - 1) / (m : ℝ)
  set f : ℝ → ℝ := fun x ↦ thetaStepMatrix (Matrix.rowCirculant c) θ₀ x 0 0
  have hm_ge : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by linarith
  have hlim :=
    tendsto_thetaStepMatrix_zero_zero_atTop hm hskew heig hψ0 hψ_ne (div_pos hm1_pos hm_pos)
  have hlim_zero : 1 - ((m : ℝ) - 1) / ((m : ℝ) * θ₀) = 0 := by
    dsimp [θ₀]; field_simp [hm_pos.ne', hm1_pos.ne']; ring
  rw [hlim_zero] at hlim
  have hanti := strictAntiOn_thetaStepMatrix_zero_zero_boundary hm hskew heig hψ0 hψ_ne
  have hlt : f (ν + 1) < f ν :=
    hanti (Set.mem_Ici.mpr hν) (Set.mem_Ici.mpr (by linarith)) (by linarith)
  have hle_ev : ∀ᶠ t in atTop, f t ≤ f (ν + 1) := by
    filter_upwards [eventually_ge_atTop (ν + 1)] with t ht
    exact hanti.antitoneOn (Set.mem_Ici.mpr (by linarith)) (Set.mem_Ici.mpr (by linarith)) ht
  linarith [le_of_tendsto hlim hle_ev]

/-- **General large-CFL strict entrywise positivity**: for any `m ≥ 2` and any skew-symmetric
row-circulant discretization with `ψ 0 = 0` and `ψ ℓ ≠ 0` for `ℓ ≠ 0`, if `(m - 1) / m ≤ θ`, then
there exists `ν₀ > 0` such that every entry of `thetaStepMatrix (rowCirculant c) θ ν` is strictly
positive for all `ν ≥ ν₀`. -/
theorem exists_cfl_forall_thetaStepMatrix_pos_of_nonzero_modes {m : ℕ} [NeZero m] (hm : 2 ≤ m)
    {c : Fin m → ℝ} (hskew : (Matrix.rowCirculant c)ᵀ = -Matrix.rowCirculant c)
    {ψ : Fin m → ℝ} (heig : ∀ ℓ : Fin m, rowCirculantEigenvalues c ℓ = Complex.I * (ψ ℓ : ℂ))
    (hψ0 : ψ 0 = 0) (hψ_ne : ∀ ℓ : Fin m, ℓ ≠ 0 → ψ ℓ ≠ 0)
    {θ : ℝ} (hθ : ((m : ℝ) - 1) / (m : ℝ) ≤ θ) :
    ∃ ν₀ : ℝ, 0 < ν₀ ∧
      ∀ ν : ℝ, ν₀ ≤ ν → ∀ i j : Fin m, 0 < thetaStepMatrix (Matrix.rowCirculant c) θ ν i j := by
  have hm_ge : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by linarith
  have hθ_pos : 0 < θ := lt_of_lt_of_le (div_pos hm1_pos hm_pos) hθ
  have hj_ev : ∀ j : Fin m,
      ∀ᶠ ν in atTop, 0 < thetaStepMatrix (Matrix.rowCirculant c) θ ν 0 j := by
    intro j
    by_cases hj0 : j = 0
    · subst hj0
      rcases eq_or_lt_of_le hθ with rfl | hθ_gt
      · filter_upwards [eventually_ge_atTop (0 : ℝ)] with ν hν
        exact thetaStepMatrix_zero_zero_pos_of_boundary hm hskew heig hψ0 hψ_ne hν
      · have hlim_pos := (thetaStepMatrix_zero_zero_limit_pos_iff hm hθ_pos).mpr hθ_gt
        exact (tendsto_thetaStepMatrix_zero_zero_atTop hm hskew heig hψ0 hψ_ne hθ_pos).eventually
          (Ioi_mem_nhds hlim_pos)
    · have hlim_pos : 0 < 1 / ((m : ℝ) * θ) := by positivity
      exact (tendsto_thetaStepMatrix_firstRow_atTop hm hskew heig hψ0 hψ_ne hθ_pos hj0).eventually
        (Ioi_mem_nhds hlim_pos)
  rcases eventually_atTop.mp (eventually_all.mpr hj_ev) with ⟨ν₁, hν₁⟩
  refine ⟨max 1 ν₁, by positivity, fun ν hν i j ↦ ?_⟩
  rw [thetaStepMatrix_eq_rowCirculant hskew heig θ ν, Matrix.rowCirculant_apply]
  exact hν₁ ν (le_trans (le_max_right 1 ν₁) hν) (j - i)

/-- **General large-CFL entrywise non-negativity**: under the hypotheses of
`exists_cfl_forall_thetaStepMatrix_pos_of_nonzero_modes`, if `(m - 1) / m ≤ θ`, then there exists
`ν₀ > 0` such that `thetaStepMatrix (rowCirculant c) θ ν` is entrywise non-negative for all
`ν ≥ ν₀`. -/
theorem exists_cfl_forall_isEntrywiseNonneg_thetaStepMatrix_of_nonzero_modes {m : ℕ} [NeZero m]
    (hm : 2 ≤ m) {c : Fin m → ℝ} (hskew : (Matrix.rowCirculant c)ᵀ = -Matrix.rowCirculant c)
    {ψ : Fin m → ℝ} (heig : ∀ ℓ : Fin m, rowCirculantEigenvalues c ℓ = Complex.I * (ψ ℓ : ℂ))
    (hψ0 : ψ 0 = 0) (hψ_ne : ∀ ℓ : Fin m, ℓ ≠ 0 → ψ ℓ ≠ 0)
    {θ : ℝ} (hθ : ((m : ℝ) - 1) / (m : ℝ) ≤ θ) :
    ∃ ν₀ : ℝ, 0 < ν₀ ∧
      ∀ ν : ℝ, ν₀ ≤ ν → (thetaStepMatrix (Matrix.rowCirculant c) θ ν).IsEntrywiseNonneg := by
  rcases exists_cfl_forall_thetaStepMatrix_pos_of_nonzero_modes hm hskew heig hψ0 hψ_ne hθ with
    ⟨ν₀, hν₀_pos, hν₀⟩
  exact ⟨ν₀, hν₀_pos, fun ν hν ↦ Matrix.isEntrywiseNonneg_iff.mpr fun i j ↦ (hν₀ ν hν i j).le⟩

/-- For odd grid size `m`, `sin(ξ_ℓ) ≠ 0` for every nonzero discrete Fourier mode `ℓ ≠ 0`. -/
theorem sin_fourierAngle_ne_zero_of_odd {m : ℕ} [NeZero m] (hodd : Odd m) {ℓ : Fin m}
    (hℓ : ℓ ≠ 0) : Real.sin (fourierAngle m ℓ) ≠ 0 := by
  intro hsin
  rcases Real.sin_eq_zero_iff.mp hsin with ⟨k, hk⟩
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  rw [fourierAngle_apply] at hk
  have hreal : (k : ℝ) * (m : ℝ) = 2 * ((ℓ : ℕ) : ℝ) := by
    have hmul : (k : ℝ) * Real.pi * (m : ℝ) = 2 * Real.pi * ((ℓ : ℕ) : ℝ) := by
      rw [hk, div_mul_cancel₀ _ hm_ne]
    exact mul_left_cancel₀ Real.pi_ne_zero (by linarith)
  have hint : k * (m : ℤ) = 2 * ((ℓ : ℕ) : ℤ) := by exact_mod_cast hreal
  have hℓ_pos : 0 < (ℓ : ℕ) := Nat.pos_of_ne_zero fun h0 ↦ hℓ (Fin.ext h0)
  have hℓ_lt : (ℓ : ℕ) < m := ℓ.isLt
  have hk_pos : 0 < k := by nlinarith
  have hk_lt2 : k < 2 := by nlinarith
  rw [show k = 1 by omega, one_mul] at hint
  rcases hodd with ⟨r, hr⟩
  omega

private lemma transpose_rowCirculant_centeredDiff2FirstRow (m : ℕ) :
    (Matrix.rowCirculant (centeredDiff2FirstRow m))ᵀ =
      -Matrix.rowCirculant (centeredDiff2FirstRow m) := by
  simpa [centeredDiff2Matrix_def] using transpose_centeredDiff2Matrix m

/-- Large-CFL limit `lim_{ν → +∞} M_{0, 0} = 1 - (m - 1) / (m θ)` for `centeredThetaMatrix` when
`m ≥ 3` is odd and `θ > 0`. -/
theorem tendsto_centeredThetaMatrix_zero_zero_atTop {m : ℕ} [NeZero m] (hm : 3 ≤ m)
    (hodd : Odd m) {θ : ℝ} (hθ : 0 < θ) :
    Tendsto (fun ν : ℝ ↦ centeredThetaMatrix m θ ν 0 0)
      atTop (𝓝 (1 - ((m : ℝ) - 1) / ((m : ℝ) * θ))) := by
  simp_rw [centeredThetaMatrix_def, centeredDiff2Matrix_def]
  exact tendsto_thetaStepMatrix_zero_zero_atTop (by omega)
    (transpose_rowCirculant_centeredDiff2FirstRow m)
    (rowCirculantEigenvalues_centeredDiff2FirstRow hm)
    (by rw [fourierAngle_zero, Real.sin_zero])
    (fun _ hℓ ↦ sin_fourierAngle_ne_zero_of_odd hodd hℓ) hθ

/-- Large-CFL limit `lim_{ν → +∞} M_{0, j} = 1 / (m θ)` for off-diagonal first-row entries `j ≠ 0`
of `centeredThetaMatrix` when `m ≥ 3` is odd and `θ > 0`. -/
theorem tendsto_centeredThetaMatrix_firstRow_atTop {m : ℕ} [NeZero m] (hm : 3 ≤ m)
    (hodd : Odd m) {θ : ℝ} (hθ : 0 < θ) {j : Fin m} (hj : j ≠ 0) :
    Tendsto (fun ν : ℝ ↦ centeredThetaMatrix m θ ν 0 j) atTop (𝓝 (1 / ((m : ℝ) * θ))) := by
  simp_rw [centeredThetaMatrix_def, centeredDiff2Matrix_def]
  exact tendsto_thetaStepMatrix_firstRow_atTop (by omega)
    (transpose_rowCirculant_centeredDiff2FirstRow m)
    (rowCirculantEigenvalues_centeredDiff2FirstRow hm)
    (by rw [fourierAngle_zero, Real.sin_zero])
    (fun _ hℓ ↦ sin_fourierAngle_ne_zero_of_odd hodd hℓ) hθ hj

/-- Strict decrease of `ν ↦ centeredThetaMatrix m ((m - 1) / m) ν 0 0` on `[0, ∞)` for odd
`m ≥ 3`. -/
theorem strictAntiOn_centeredThetaMatrix_zero_zero_boundary {m : ℕ} [NeZero m] (hm : 3 ≤ m)
    (hodd : Odd m) :
    StrictAntiOn (fun ν : ℝ ↦ centeredThetaMatrix m (((m : ℝ) - 1) / (m : ℝ)) ν 0 0)
      (Set.Ici 0) := by
  simp_rw [centeredThetaMatrix_def, centeredDiff2Matrix_def]
  exact strictAntiOn_thetaStepMatrix_zero_zero_boundary (by omega)
    (transpose_rowCirculant_centeredDiff2FirstRow m)
    (rowCirculantEigenvalues_centeredDiff2FirstRow hm)
    (by rw [fourierAngle_zero, Real.sin_zero])
    (fun _ hℓ ↦ sin_fourierAngle_ne_zero_of_odd hodd hℓ)

/-- Strict positivity `0 < centeredThetaMatrix m ((m - 1) / m) ν 0 0` for all `ν ≥ 0` and odd
`m ≥ 3`. -/
theorem centeredThetaMatrix_zero_zero_pos_of_boundary {m : ℕ} [NeZero m] (hm : 3 ≤ m)
    (hodd : Odd m) {ν : ℝ} (hν : 0 ≤ ν) :
    0 < centeredThetaMatrix m (((m : ℝ) - 1) / (m : ℝ)) ν 0 0 := by
  rw [centeredThetaMatrix_def, centeredDiff2Matrix_def]
  exact thetaStepMatrix_zero_zero_pos_of_boundary (by omega)
    (transpose_rowCirculant_centeredDiff2FirstRow m)
    (rowCirculantEigenvalues_centeredDiff2FirstRow hm)
    (by rw [fourierAngle_zero, Real.sin_zero])
    (fun _ hℓ ↦ sin_fourierAngle_ne_zero_of_odd hodd hℓ) hν

/-! ### 4. Parity dichotomy for positivity preservation of the centered `θ`-method -/

/-- **Even-grid negativity for the centered `θ`-method**: if `m ≥ 3` is even, then for every
`θ : ℝ` and every `ν > 0`, `centeredThetaMatrix m θ ν` has at least one strictly negative entry. -/
theorem exists_centeredThetaMatrix_entry_lt_zero_of_even {m : ℕ} (hm : 3 ≤ m) (heven : Even m)
    (θ : ℝ) {ν : ℝ} (hν : 0 < ν) :
    ∃ i j : Fin m, centeredThetaMatrix m θ ν i j < 0 := by
  have hm4 : 4 ≤ m := by rcases heven with ⟨k, rfl⟩; omega
  have : NeZero m := ⟨by omega⟩
  exact ⟨0, ⟨m - 1, by omega⟩, centeredThetaMatrix_firstRow_last_lt_zero_of_even hm4 heven θ hν⟩

/-- Corollary of `exists_centeredThetaMatrix_entry_lt_zero_of_even`: for even `m ≥ 3`, arbitrary
`θ : ℝ`, and `ν > 0`, `centeredThetaMatrix m θ ν` is not entrywise non-negative. -/
theorem not_isEntrywiseNonneg_centeredThetaMatrix_of_even {m : ℕ} (hm : 3 ≤ m) (heven : Even m)
    (θ : ℝ) {ν : ℝ} (hν : 0 < ν) :
    ¬ (centeredThetaMatrix m θ ν).IsEntrywiseNonneg := by
  intro hM
  rcases exists_centeredThetaMatrix_entry_lt_zero_of_even hm heven θ hν with ⟨i, j, hlt⟩
  linarith [hM.apply i j]

/-- For even `m ≥ 3`, arbitrary `θ : ℝ`, and `ν > 0`, the centered `θ`-method iteration is not
positivity preserving. -/
theorem not_isFullyDiscretePosPreserving_centeredThetaMatrix_of_even {m : ℕ} (hm : 3 ≤ m)
    (heven : Even m) (θ : ℝ) {ν : ℝ} (hν : 0 < ν) :
    ¬ IsFullyDiscretePosPreserving (centeredThetaMatrix m θ ν) := by
  rw [isFullyDiscretePosPreserving_iff_isEntrywiseNonneg]
  exact not_isEntrywiseNonneg_centeredThetaMatrix_of_even hm heven θ hν

/-- Time-step form of even-grid non-positivity: for even `m ≥ 3`, `a > 0`, `Δt > 0`, `Δx > 0`, and
arbitrary `θ : ℝ`, `centeredThetaMatrix m θ (cflNumber a Δt Δx)` is not positivity preserving. -/
theorem not_isFullyDiscretePosPreserving_centeredThetaMatrix_cflNumber_of_even {m : ℕ}
    (hm : 3 ≤ m) (heven : Even m) (θ : ℝ) {a Δt Δx : ℝ} (ha : 0 < a) (hΔt : 0 < Δt)
    (hΔx : 0 < Δx) :
    ¬ IsFullyDiscretePosPreserving (centeredThetaMatrix m θ (cflNumber a Δt Δx)) :=
  not_isFullyDiscretePosPreserving_centeredThetaMatrix_of_even hm heven θ
    (cflNumber_pos ha hΔt hΔx)

/-- **Odd-grid large-CFL positivity for the centered `θ`-method**: if `m ≥ 3` is odd and
`θ ∈ [(m - 1) / m, 1]`, then there exists `ν₀ > 0` such that `centeredThetaMatrix m θ ν` is
entrywise non-negative for all `ν ≥ ν₀`. -/
theorem exists_cfl_forall_isEntrywiseNonneg_centeredThetaMatrix_of_odd {m : ℕ} (hm : 3 ≤ m)
    (hodd : Odd m) {θ : ℝ} (hθ : θ ∈ Set.Icc (((m : ℝ) - 1) / (m : ℝ)) 1) :
    ∃ ν₀ : ℝ, 0 < ν₀ ∧ ∀ ν : ℝ, ν₀ ≤ ν → (centeredThetaMatrix m θ ν).IsEntrywiseNonneg := by
  have : NeZero m := ⟨by omega⟩
  rcases exists_cfl_forall_isEntrywiseNonneg_thetaStepMatrix_of_nonzero_modes (by omega)
    (transpose_rowCirculant_centeredDiff2FirstRow m)
    (rowCirculantEigenvalues_centeredDiff2FirstRow hm)
    (by rw [fourierAngle_zero, Real.sin_zero])
    (fun _ hℓ ↦ sin_fourierAngle_ne_zero_of_odd hodd hℓ) hθ.1 with ⟨ν₀, hν₀_pos, hν₀⟩
  refine ⟨ν₀, hν₀_pos, fun ν hν ↦ ?_⟩
  rw [centeredThetaMatrix_def, centeredDiff2Matrix_def]; exact hν₀ ν hν

/-- **Odd-grid large-time-step positivity for the centered `θ`-method**: if `m ≥ 3` is odd,
`θ ∈ [(m - 1) / m, 1]`, `a > 0`, and `Δx > 0`, then there exists `Δt₀ > 0` such that
`centeredThetaMatrix m θ (cflNumber a Δt Δx)` is entrywise non-negative for all `Δt ≥ Δt₀`. -/
theorem exists_dt_forall_isEntrywiseNonneg_centeredThetaMatrix_of_odd {m : ℕ} (hm : 3 ≤ m)
    (hodd : Odd m) {θ : ℝ} (hθ : θ ∈ Set.Icc (((m : ℝ) - 1) / (m : ℝ)) 1)
    {a Δx : ℝ} (ha : 0 < a) (hΔx : 0 < Δx) :
    ∃ Δt₀ : ℝ, 0 < Δt₀ ∧
      ∀ Δt : ℝ, Δt₀ ≤ Δt → (centeredThetaMatrix m θ (cflNumber a Δt Δx)).IsEntrywiseNonneg := by
  rcases exists_cfl_forall_isEntrywiseNonneg_centeredThetaMatrix_of_odd hm hodd hθ with
    ⟨ν₀, hν₀_pos, hν₀⟩
  refine ⟨ν₀ * Δx / a, by positivity, fun Δt hΔt ↦ hν₀ (cflNumber a Δt Δx) ?_⟩
  rw [cflNumber_apply]
  simpa [mul_div_assoc] using (le_div_iff₀ hΔx).mpr ((div_le_iff₀' ha).mp hΔt)

/-- Fully discrete positivity-preservation form of
`exists_dt_forall_isEntrywiseNonneg_centeredThetaMatrix_of_odd`. -/
theorem exists_dt_forall_isFullyDiscretePosPreserving_centeredThetaMatrix_of_odd {m : ℕ}
    (hm : 3 ≤ m) (hodd : Odd m) {θ : ℝ} (hθ : θ ∈ Set.Icc (((m : ℝ) - 1) / (m : ℝ)) 1)
    {a Δx : ℝ} (ha : 0 < a) (hΔx : 0 < Δx) :
    ∃ Δt₀ : ℝ, 0 < Δt₀ ∧
      ∀ Δt : ℝ, Δt₀ ≤ Δt →
        IsFullyDiscretePosPreserving (centeredThetaMatrix m θ (cflNumber a Δt Δx)) := by
  rcases exists_dt_forall_isEntrywiseNonneg_centeredThetaMatrix_of_odd hm hodd hθ ha hΔx with
    ⟨Δt₀, hΔt₀_pos, hΔt₀⟩
  refine ⟨Δt₀, hΔt₀_pos, fun Δt hΔt ↦ ?_⟩
  rw [isFullyDiscretePosPreserving_iff_isEntrywiseNonneg]; exact hΔt₀ Δt hΔt

/-! ### 5. Eigenvalue power-sum trace bounds and negative-speed symmetry -/

private lemma pow_diag_le_matrix_pow_diag {m : ℕ} {B : Matrix (Fin m) (Fin m) ℝ}
    (hB : B.IsEntrywiseNonneg) (i : Fin m) : ∀ q : ℕ, (B i i) ^ q ≤ (B ^ q) i i
  | 0 => by simp
  | q + 1 => by
    rw [pow_succ, pow_succ, Matrix.mul_apply]
    exact (mul_le_mul_of_nonneg_right (pow_diag_le_matrix_pow_diag hB i q) (hB.apply i i)).trans
      (Finset.single_le_sum (fun k _ ↦ mul_nonneg ((hB.pow q).apply i k) (hB.apply k i))
        (Finset.mem_univ i))

/-- **Loewy–London–Johnson trace-power inequality for entrywise non-negative matrices**: if
`A ∈ ℝ^{m × m}` is entrywise non-negative, then for every `p : ℕ` and `q ≥ 1`,
`0 ≤ (trace(A^p))^q ≤ m^{q - 1} trace(A^{p q})`. -/
theorem nonneg_matrix_trace_pow_bounds {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : A.IsEntrywiseNonneg) (p : ℕ) {q : ℕ} (hq : 1 ≤ q) :
    0 ≤ (Matrix.trace (A ^ p)) ^ q ∧
      (Matrix.trace (A ^ p)) ^ q ≤ (m : ℝ) ^ (q - 1) * Matrix.trace (A ^ (p * q)) := by
  set B : Matrix (Fin m) (Fin m) ℝ := A ^ p
  have hB : B.IsEntrywiseNonneg := hA.pow p
  refine ⟨pow_nonneg (Finset.sum_nonneg fun i _ ↦ hB.apply i i) q, ?_⟩
  have hq_eq : (q - 1) + 1 = q := by omega
  have hjensen :=
    pow_sum_le_card_mul_sum_pow (s := (Finset.univ : Finset (Fin m)))
      (f := fun i : Fin m ↦ B i i) (fun i _ ↦ hB.apply i i) (q - 1)
  rw [hq_eq, Finset.card_univ, Fintype.card_fin] at hjensen
  have hsum_le : (∑ i : Fin m, (B i i) ^ q) ≤ Matrix.trace (B ^ q) :=
    Finset.sum_le_sum fun i _ ↦ pow_diag_le_matrix_pow_diag hB i q
  change (∑ i : Fin m, B i i) ^ q ≤ _
  calc
    (∑ i : Fin m, B i i) ^ q ≤ (m : ℝ) ^ (q - 1) * ∑ i : Fin m, (B i i) ^ q := hjensen
    _ ≤ (m : ℝ) ^ (q - 1) * Matrix.trace (B ^ q) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = (m : ℝ) ^ (q - 1) * Matrix.trace (A ^ (p * q)) := by rw [← pow_mul]

/-- Complex discrete Fourier eigenvalue `σ_ℓ = R(ν i sin(ξ_ℓ))` of `centeredThetaMatrix m θ ν`. -/
noncomputable def centeredThetaEigenvalue (m : ℕ) (θ ν : ℝ) (ℓ : Fin m) : ℂ :=
  thetaStabilityFun θ ((ν : ℂ) * (Complex.I * (Real.sin (fourierAngle m ℓ) : ℂ)))

/-- Definitional expansion of `centeredThetaEigenvalue`. -/
theorem centeredThetaEigenvalue_def (m : ℕ) (θ ν : ℝ) (ℓ : Fin m) :
    centeredThetaEigenvalue m θ ν ℓ =
      thetaStabilityFun θ ((ν : ℂ) * (Complex.I * (Real.sin (fourierAngle m ℓ) : ℂ))) := by rfl

/-- Pointwise evaluation of `centeredThetaEigenvalue`. -/
@[simp, grind =]
theorem centeredThetaEigenvalue_apply (m : ℕ) (θ ν : ℝ) (ℓ : Fin m) :
    centeredThetaEigenvalue m θ ν ℓ =
      thetaStabilityFun θ ((ν : ℂ) * (Complex.I * (Real.sin (fourierAngle m ℓ) : ℂ))) := by rfl

private lemma centeredThetaMatrix_pow_map_ofReal_eq_dftUnitary_conj {m : ℕ} (hm : 3 ≤ m)
    (θ ν : ℝ) :
    ∀ r : ℕ, ((centeredThetaMatrix m θ ν ^ r).map Complex.ofReal) =
      dftUnitary m * Matrix.diagonal (fun ℓ ↦ (centeredThetaEigenvalue m θ ν ℓ) ^ r) *
        (dftUnitary m)ᴴ
  | 0 => by
    have : NeZero m := ⟨by omega⟩
    have h1 :
        ((1 : Matrix (Fin m) (Fin m) ℝ).map Complex.ofReal) = (1 : Matrix (Fin m) (Fin m) ℂ) := by
      ext i j; by_cases hij : i = j; · subst hij; simp
      · simp [hij]
    simp only [pow_zero, h1, Matrix.diagonal_one, Matrix.mul_one, dftUnitary_mul_conjTranspose_self]
  | r + 1 => by
    have : NeZero m := ⟨by omega⟩
    set M := centeredThetaMatrix m θ ν
    set F := dftUnitary m
    set d := centeredThetaEigenvalue m θ ν
    have hmul_map : ((M ^ r * M).map Complex.ofReal) =
        (M ^ r).map Complex.ofReal * M.map Complex.ofReal := by ext i j; simp [Matrix.mul_apply]
    have hM1 : M.map Complex.ofReal = F * Matrix.diagonal d * Fᴴ := by
      rw [centeredThetaMatrix_map_ofReal_eq_dftUnitary_conj hm θ ν]; rfl
    rw [pow_succ, hmul_map, centeredThetaMatrix_pow_map_ofReal_eq_dftUnitary_conj hm θ ν r, hM1]
    calc
      (F * Matrix.diagonal (fun ℓ ↦ d ℓ ^ r) * Fᴴ) * (F * Matrix.diagonal d * Fᴴ)
        = (F * Matrix.diagonal (fun ℓ ↦ d ℓ ^ r)) * (Fᴴ * F) * Matrix.diagonal d * Fᴴ := by
          simp only [Matrix.mul_assoc]
      _ = F * (Matrix.diagonal (fun ℓ ↦ d ℓ ^ r) * Matrix.diagonal d) * Fᴴ := by
          rw [dftUnitary_conjTranspose_mul_self, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = F * Matrix.diagonal (fun ℓ ↦ d ℓ ^ (r + 1)) * Fᴴ := by
          rw [Matrix.diagonal_mul_diagonal]; simp only [pow_succ]

/-- Spectral trace identity `∑_ℓ σ_ℓ^r = trace(M^r)` for `centeredThetaMatrix m θ ν` (`m ≥ 3`). -/
theorem sum_centeredThetaEigenvalue_pow_eq_trace {m : ℕ} (hm : 3 ≤ m) (θ ν : ℝ) (r : ℕ) :
    (∑ ℓ : Fin m, (centeredThetaEigenvalue m θ ν ℓ) ^ r) =
      ((Matrix.trace ((centeredThetaMatrix m θ ν) ^ r) : ℝ) : ℂ) := by
  have : NeZero m := ⟨by omega⟩
  have htr := congrArg Matrix.trace (centeredThetaMatrix_pow_map_ofReal_eq_dftUnitary_conj hm θ ν r)
  have hlhs : Matrix.trace (((centeredThetaMatrix m θ ν) ^ r).map Complex.ofReal) =
      ((Matrix.trace ((centeredThetaMatrix m θ ν) ^ r) : ℝ) : ℂ) := by simp [Matrix.trace]
  have hrhs : Matrix.trace (dftUnitary m *
      Matrix.diagonal (fun ℓ ↦ (centeredThetaEigenvalue m θ ν ℓ) ^ r) * (dftUnitary m)ᴴ) =
        ∑ ℓ : Fin m, (centeredThetaEigenvalue m θ ν ℓ) ^ r := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, dftUnitary_conjTranspose_mul_self,
      Matrix.one_mul, Matrix.trace_diagonal]
  exact hrhs.symm.trans (htr.symm.trans hlhs)

/-- Necessary eigenvalue power-sum inequalities for entrywise non-negativity of
`centeredThetaMatrix m θ ν` (`m ≥ 3`, `q ≥ 1`). -/
theorem centeredThetaMatrix_eigenvalue_power_sum_bounds {m : ℕ} (hm : 3 ≤ m) {θ ν : ℝ}
    (hM : (centeredThetaMatrix m θ ν).IsEntrywiseNonneg) (p : ℕ) {q : ℕ} (hq : 1 ≤ q) :
    (∑ ℓ : Fin m, (centeredThetaEigenvalue m θ ν ℓ) ^ p).im = 0 ∧
      0 ≤ ((∑ ℓ : Fin m, (centeredThetaEigenvalue m θ ν ℓ) ^ p).re) ^ q ∧
      ((∑ ℓ : Fin m, (centeredThetaEigenvalue m θ ν ℓ) ^ p).re) ^ q ≤
        (m : ℝ) ^ (q - 1) * (∑ ℓ : Fin m, (centeredThetaEigenvalue m θ ν ℓ) ^ (p * q)).re := by
  rw [sum_centeredThetaEigenvalue_pow_eq_trace hm θ ν p,
    sum_centeredThetaEigenvalue_pow_eq_trace hm θ ν (p * q)]
  simpa using nonneg_matrix_trace_pow_bounds hM p hq

/-- Reversal symmetry under `ν ↦ -ν` (`a < 0` vs `a > 0`) for the superdiagonal, last, and
diagonal first-row entries of `centeredThetaMatrix` (`m ≥ 3`). -/
theorem centeredThetaMatrix_neg_nu_firstRow_symm {m : ℕ} [NeZero m] (hm : 3 ≤ m) (θ ν : ℝ) :
    centeredThetaMatrix m θ (-ν) 0 ⟨1, by omega⟩ =
        centeredThetaMatrix m θ ν 0 ⟨m - 1, by omega⟩ ∧
      centeredThetaMatrix m θ (-ν) 0 0 = centeredThetaMatrix m θ ν 0 0 := by
  constructor
  · rw [centeredThetaMatrix_firstRow_one hm θ (-ν), centeredThetaMatrix_firstRow_last hm θ ν]
    congr 1; exact Finset.sum_congr rfl fun ℓ _ ↦ by ring
  · rw [centeredThetaMatrix_firstRow_zero hm θ (-ν), centeredThetaMatrix_firstRow_zero hm θ ν]
    congr 1; exact Finset.sum_congr rfl fun ℓ _ ↦ by ring

private lemma centeredThetaMatrix_neg_nu_firstRow_eq_neg_idx {m : ℕ} [NeZero m] (hm : 3 ≤ m)
    (θ ν : ℝ) (j : Fin m) :
    centeredThetaMatrix m θ (-ν) 0 j = centeredThetaMatrix m θ ν 0 (-j) := by
  rw [centeredThetaMatrix_firstRow_eq_sum_trig hm θ (-ν) j,
    centeredThetaMatrix_firstRow_eq_sum_trig hm θ ν (-j)]
  congr 1
  by_cases hj0 : (j : ℕ) = 0
  · rw [show j = 0 from Fin.ext hj0, neg_zero]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    simp only [Fin.val_zero, Nat.cast_zero, zero_mul, Real.cos_zero, Real.sin_zero, mul_zero,
      add_zero]; ring
  · have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hneg_val : ((-j : Fin m) : ℕ) = m - (j : ℕ) := by
      rw [Fin.val_neg', Nat.mod_eq_of_lt (by have := j.isLt; omega)]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    have harg : ((-j : Fin m) : ℝ) * fourierAngle m ℓ =
        (ℓ : ℕ) * (2 * Real.pi) - (j : ℝ) * fourierAngle m ℓ := by
      rw [hneg_val, Nat.cast_sub (by have := j.isLt; omega), fourierAngle_apply]
      field_simp [hm_ne]
    rw [harg, Real.cos_nat_mul_two_pi_sub, Real.sin_nat_mul_two_pi_sub]; ring

/-- Entrywise non-negativity of `centeredThetaMatrix m θ (-ν)` (`a < 0`) is equivalent to
entrywise non-negativity of `centeredThetaMatrix m θ ν` (`a > 0`) for `m ≥ 3`. -/
theorem isEntrywiseNonneg_centeredThetaMatrix_neg_nu_iff {m : ℕ} (hm : 3 ≤ m) (θ ν : ℝ) :
    (centeredThetaMatrix m θ (-ν)).IsEntrywiseNonneg ↔
      (centeredThetaMatrix m θ ν).IsEntrywiseNonneg := by
  have : NeZero m := ⟨by omega⟩
  rw [isEntrywiseNonneg_centeredThetaMatrix_iff_firstRow hm,
    isEntrywiseNonneg_centeredThetaMatrix_iff_firstRow hm]
  refine ⟨fun h j ↦ ?_, fun h j ↦ ?_⟩
  · have hneg := h (-j)
    rwa [centeredThetaMatrix_neg_nu_firstRow_eq_neg_idx hm θ ν (-j), neg_neg] at hneg
  · rw [centeredThetaMatrix_neg_nu_firstRow_eq_neg_idx hm θ ν j]
    exact h (-j)

end Papers.arxiv_2105_07403
