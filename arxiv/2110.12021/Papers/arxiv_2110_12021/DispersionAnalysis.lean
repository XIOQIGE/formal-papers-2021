module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew McMillan, Yin Lu Young, Mary
   Robinson, "Stability of a Parametrically Driven, Coupled Oscillator System: An Auxillary
   Function Method Approach", arXiv:2110.12021, https://arxiv.org/abs/2110.12021, DOI:
   https://doi.org/10.1063/5.0076248. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_12021.FloquetTheory
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Order.IntermediateValue

/-!
# Fourier Harmonic Balance and Dispersion Matrix Analysis

Formalization of the second half of Section 4 (Eqs. (23)–(27)) and Section 5.1 of
McMillan–Young–Robinson (`arXiv:2110.12021v1`). All theorems are proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `bilateralFourierEval`, `onesidedFourierEval`, `bilateralFourierPoly`, `extendNatToInt`,
  `periodic_bilateralFourierEval`, `periodic_onesidedFourierEval`,
  `bilateralFourierEval_extendNatToInt`.
* `liouvilleDispersionDiag`, `directDispersionDiag`,
  `liouvilleDispersionDiag_eq_directDispersionDiag`,
  `directDispersionDiag_eq_liouvilleDispersionDiag`, `floquetFourierMode`,
  `fourierMode_ode_residual`, `harmonic_balance_recurrence_of_isComplexHillSol`,
  `counterexample_line_274_coupling_coeff`, `counterexample_line_278_dispersion_diag`.
* `blockD`, `blockM`, `dispersionMatrix6`, `dispersionMatrix6Paper`, `tridiagScalar3`,
  `tridiagScalar3Paper`, `det_dispersionMatrix6`, `det_dispersionMatrix6Paper`,
  `det_tridiagScalar3`, `det_tridiagScalar3Paper`, `counterexample_line_284_block_sign`.
* `simplifiedMatrix2`, `det_simplifiedMatrix2`, `det_simplifiedMatrix2_biquadratic`,
  `det_simplifiedMatrix2_eq_zero_iff`, `simplifiedMatrix2_all_roots_real_iff`,
  `exists_unstable_root_simplifiedMatrix2_of_lt`,
  `simplifiedMatrix2_unconservative_vs_dispersionMatrix6`.

## Source correspondence

- Source: `template.tex` (Section 4, lines 266–311; Section 5.1,
  lines 314–324).
- Eq. (23) (`\label{fourier}`, line 267): `bilateralFourierEval`, `onesidedFourierEval`,
  `periodic_bilateralFourierEval`, `periodic_onesidedFourierEval`,
  `bilateralFourierEval_extendNatToInt`.
- Eq. (24) (`\label{recursion}`, lines 272–278): `liouvilleDispersionDiag`,
  `directDispersionDiag`, `liouvilleDispersionDiag_eq_directDispersionDiag`,
  `fourierMode_ode_residual`, `harmonic_balance_recurrence_of_isComplexHillSol`,
  `counterexample_line_274_coupling_coeff`, `counterexample_line_278_dispersion_diag`.
- Eqs. (25)–(26) (`\label{matrix2}`, lines 280–301): `blockD`, `blockM`,
  `dispersionMatrix6`, `dispersionMatrix6Paper`, `tridiagScalar3`, `tridiagScalar3Paper`,
  `det_dispersionMatrix6`, `det_dispersionMatrix6Paper`, `det_tridiagScalar3`,
  `det_tridiagScalar3Paper`, `counterexample_line_284_block_sign`.
- Eq. (27) (`\label{matrix3}`, lines 303–310): `simplifiedMatrix2`, `det_simplifiedMatrix2`,
  `det_simplifiedMatrix2_biquadratic`, `det_simplifiedMatrix2_eq_zero_iff`,
  `simplifiedMatrix2_all_roots_real_iff`, `exists_unstable_root_simplifiedMatrix2_of_lt`.
- Section 5.1 (lines 314–324): `simplifiedMatrix2_roots_real_on_unit_box`,
  `exists_unstable_root_dispersionMatrix6_in_unit_box`,
  `simplifiedMatrix2_unconservative_vs_dispersionMatrix6`.

## Formalization Notes

- In `arXiv:2110.12021v1` (`template.tex`, Section 4, line 274, Eq. (24)), the coupling
  coefficient is printed as `i \omega_0 h^2 / 2` instead of `i \omega_0^2 h / 2` (whereas Eq. (25)
  on line 297 prints `i h \omega_0^2 / 2`); see `counterexample_line_274_coupling_coeff`.
- In `arXiv:2110.12021v1` (`template.tex`, Section 4, line 278), the dispersion diagonal is
  printed with `(n \gamma - \mu^2)` instead of `(n \gamma - \mu)^2`; see
  `counterexample_line_278_dispersion_diag`.
- In `arXiv:2110.12021v1` (`template.tex`, Section 4, line 284, Eq. (25)), the `(3,2)` block is
  printed as `-\mathbf{M}^*(h)` rather than `\mathbf{M}^*(h)` (an extra minus sign given that
  `\mathbf{M}^*(h) = -(i h \omega_0^2 / 2) I_2` already carries the conjugate sign); see
  `counterexample_line_284_block_sign`.
-/

public section

open Filter Set Topology
open scoped Matrix

namespace Papers.arxiv_2110_12021

/-! ### Fourier Series Expansion of Periodic Floquet Factors (Eq. (23)) -/

section FourierExpansion

/-- Bilateral Fourier series evaluation `∑_{n ∈ ℤ} A_n exp(i n γ t)`. -/
noncomputable def bilateralFourierEval (A : ℤ → ℂ) (γ t : ℝ) : ℂ :=
  ∑' n : ℤ, A n * Complex.exp (Complex.I * (n : ℂ) * (γ : ℂ) * (t : ℂ))

/-- Unfolded `tsum` formula for `bilateralFourierEval`. -/
theorem bilateralFourierEval_def (A : ℤ → ℂ) (γ t : ℝ) :
    bilateralFourierEval A γ t =
      ∑' n : ℤ, A n * Complex.exp (Complex.I * (n : ℂ) * (γ : ℂ) * (t : ℂ)) := by rfl

/-- One-sided Fourier series evaluation `∑_{n ∈ ℕ} A_n exp(i n γ t)` as printed in Eq. (23). -/
noncomputable def onesidedFourierEval (A : ℕ → ℂ) (γ t : ℝ) : ℂ :=
  ∑' n : ℕ, A n * Complex.exp (Complex.I * (n : ℂ) * (γ : ℂ) * (t : ℂ))

/-- Unfolded `tsum` formula for `onesidedFourierEval`. -/
theorem onesidedFourierEval_def (A : ℕ → ℂ) (γ t : ℝ) :
    onesidedFourierEval A γ t =
      ∑' n : ℕ, A n * Complex.exp (Complex.I * (n : ℂ) * (γ : ℂ) * (t : ℂ)) := by rfl

/-- Finite symmetric bilateral Fourier polynomial `∑_{n = -N}^{N} A_n exp(i n γ t)`. -/
noncomputable def bilateralFourierPoly (N : ℕ) (A : ℤ → ℂ) (γ t : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
    A n * Complex.exp (Complex.I * (n : ℂ) * (γ : ℂ) * (t : ℂ))

/-- Unfolded finite-sum formula for `bilateralFourierPoly`. -/
theorem bilateralFourierPoly_def (N : ℕ) (A : ℤ → ℂ) (γ t : ℝ) :
    bilateralFourierPoly N A γ t =
      ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        A n * Complex.exp (Complex.I * (n : ℂ) * (γ : ℂ) * (t : ℂ)) := by rfl

/-- Zero-extension of a one-sided Fourier coefficient sequence `ℕ → ℂ` to `ℤ → ℂ`. -/
@[expose] def extendNatToInt (A : ℕ → ℂ) (n : ℤ) : ℂ :=
  match n with
  | Int.ofNat k => A k
  | Int.negSucc _ => 0

/-- Evaluation of `extendNatToInt` on nonnegative integers `k : ℕ`. -/
@[simp, grind =]
theorem extendNatToInt_natCast (A : ℕ → ℂ) (k : ℕ) : extendNatToInt A (k : ℤ) = A k := rfl

/-- Evaluation of `extendNatToInt` on negative integers `Int.negSucc k`. -/
@[simp, grind =]
theorem extendNatToInt_negSucc (A : ℕ → ℂ) (k : ℕ) : extendNatToInt A (Int.negSucc k) = 0 := rfl

/-- Exact `(2 * π / γ)`-periodicity of each Fourier harmonic `t ↦ exp(i n γ t)` for `γ ≠ 0`. -/
theorem cexp_int_mul_gamma_periodic (n : ℤ) {γ : ℝ} (hγ : γ ≠ 0) :
    Function.Periodic (fun t : ℝ ↦ Complex.exp (Complex.I * (n : ℂ) * (γ : ℂ) * (t : ℂ)))
      (2 * Real.pi / γ) := fun t ↦ by
  dsimp only
  have hγc : (γ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hγ
  have harg :
      Complex.I * (n : ℂ) * (γ : ℂ) * ((t + 2 * Real.pi / γ : ℝ) : ℂ) =
        Complex.I * (n : ℂ) * (γ : ℂ) * (t : ℂ) + (n : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast
    calc Complex.I * (n : ℂ) * (γ : ℂ) * ((t : ℂ) + 2 * (Real.pi : ℂ) / (γ : ℂ))
        = Complex.I * (n : ℂ) * (γ : ℂ) * (t : ℂ) +
            Complex.I * (n : ℂ) * 2 * (Real.pi : ℂ) * ((γ : ℂ) / (γ : ℂ)) := by ring
      _ = Complex.I * (n : ℂ) * (γ : ℂ) * (t : ℂ) +
            (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
          rw [div_self hγc]; ring
  rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Exact `(2 * π / γ)`-periodicity of `bilateralFourierEval` whenever `γ ≠ 0`. -/
theorem periodic_bilateralFourierEval (A : ℤ → ℂ) {γ : ℝ} (hγ : γ ≠ 0) :
    Function.Periodic (bilateralFourierEval A γ) (2 * Real.pi / γ) := fun t ↦ by
  dsimp only [bilateralFourierEval]
  exact tsum_congr fun n ↦ congrArg (A n * ·) (cexp_int_mul_gamma_periodic n hγ t)

/-- Exact `(2 * π / γ)`-periodicity of `onesidedFourierEval` whenever `γ ≠ 0`. -/
theorem periodic_onesidedFourierEval (A : ℕ → ℂ) {γ : ℝ} (hγ : γ ≠ 0) :
    Function.Periodic (onesidedFourierEval A γ) (2 * Real.pi / γ) := fun t ↦ by
  dsimp only [onesidedFourierEval]
  exact tsum_congr fun n ↦ congrArg (A n * ·) (cexp_int_mul_gamma_periodic (n : ℤ) hγ t)

/-- Exact `(2 * π / γ)`-periodicity of `bilateralFourierPoly` whenever `γ ≠ 0`. -/
theorem periodic_bilateralFourierPoly (N : ℕ) (A : ℤ → ℂ) {γ : ℝ} (hγ : γ ≠ 0) :
    Function.Periodic (bilateralFourierPoly N A γ) (2 * Real.pi / γ) := fun t ↦ by
  dsimp only [bilateralFourierPoly]
  exact Finset.sum_congr rfl fun n _ ↦ congrArg (A n * ·) (cexp_int_mul_gamma_periodic n hγ t)

private theorem norm_mul_cexp_int_gamma (c : ℂ) (n : ℤ) (γ t : ℝ) :
    ‖c * Complex.exp (Complex.I * (n : ℂ) * (γ : ℂ) * (t : ℂ))‖ = ‖c‖ := by
  rw [norm_mul, Complex.norm_exp]
  have hre : (Complex.I * (n : ℂ) * (γ : ℂ) * (t : ℂ)).re = 0 := by
    simp [Complex.mul_re, Complex.mul_im]
  simp [hre]

/-- Summability of the bilateral Fourier series at any `t : ℝ` is equivalent to `Summable A`. -/
theorem summable_bilateralFourierEval_iff (A : ℤ → ℂ) (γ t : ℝ) :
    Summable (fun n : ℤ ↦ A n * Complex.exp (Complex.I * (n : ℂ) * (γ : ℂ) * (t : ℂ))) ↔
      Summable A := by
  rw [← summable_norm_iff, ← summable_norm_iff (f := A)]
  simp_rw [norm_mul_cexp_int_gamma]

/-- Summability of the one-sided Fourier series at any `t : ℝ` is equivalent to `Summable A`. -/
theorem summable_onesidedFourierEval_iff (A : ℕ → ℂ) (γ t : ℝ) :
    Summable (fun n : ℕ ↦ A n * Complex.exp (Complex.I * (n : ℂ) * (γ : ℂ) * (t : ℂ))) ↔
      Summable A := by
  rw [← summable_norm_iff, ← summable_norm_iff (f := A)]
  simp_rw [show ∀ n : ℕ, ‖A n * Complex.exp (Complex.I * (n : ℂ) * (γ : ℂ) * (t : ℂ))‖ = ‖A n‖ from
    fun n ↦ by simpa using norm_mul_cexp_int_gamma (A n) (n : ℤ) γ t]

/-- Embedding `ℕ → ℤ` via `extendNatToInt` identifies `bilateralFourierEval` with
`onesidedFourierEval`. -/
theorem bilateralFourierEval_extendNatToInt (A : ℕ → ℂ) (γ t : ℝ) :
    bilateralFourierEval (extendNatToInt A) γ t = onesidedFourierEval A γ t := by
  dsimp only [bilateralFourierEval, onesidedFourierEval]
  symm
  refine (tsum_congr fun k : ℕ ↦ ?_).trans
    (Function.Injective.tsum_eq (α := ℂ) (fun _ _ ↦ Int.ofNat.inj) fun z hz ↦ ?_)
  · simp [Int.ofNat_eq_natCast]
  · cases z with
    | ofNat k => exact ⟨k, rfl⟩
    | negSucc k => simp at hz

/-- When `A` is supported on `[-N, N]`, `bilateralFourierEval` reduces to `bilateralFourierPoly`.
-/
theorem bilateralFourierEval_eq_bilateralFourierPoly {N : ℕ} {A : ℤ → ℂ}
    (hsupp : ∀ n : ℤ, N < n.natAbs → A n = 0) (γ t : ℝ) :
    bilateralFourierEval A γ t = bilateralFourierPoly N A γ t := by
  dsimp only [bilateralFourierEval, bilateralFourierPoly]
  refine tsum_eq_sum fun n hn ↦ ?_
  rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hn
  have hgt : N < n.natAbs := by
    cases n with
    | ofNat k => simp only [Int.ofNat_eq_natCast, Int.natAbs_natCast] at hn ⊢; omega
    | negSucc k => simp only [Int.natAbs_negSucc] at hn ⊢; omega
  simp [hsupp n hgt]

end FourierExpansion

/-! ### Harmonic Balance Recursion and Dispersion Diagonals (Eq. (24)) -/

section HarmonicBalance

/-- Diagonal dispersion coefficient `D_{s, n}(μ)` for the Liouville-reduced Hill equation
(Eq. (22)): `ω₀² (1 - (g + s i r)² / 4) - (n γ - μ)²`. -/
@[expose] noncomputable def liouvilleDispersionDiag (ω₀ g r s γ : ℝ) (n : ℤ) (μ : ℂ) : ℂ :=
  (ω₀ : ℂ) ^ 2 * (1 - ((g : ℂ) + (s : ℂ) * Complex.I * (r : ℂ)) ^ 2 / 4) -
    ((n : ℂ) * (γ : ℂ) - μ) ^ 2

/-- Unfolded formula for `liouvilleDispersionDiag`. -/
theorem liouvilleDispersionDiag_def (ω₀ g r s γ : ℝ) (n : ℤ) (μ : ℂ) :
    liouvilleDispersionDiag ω₀ g r s γ n μ =
      (ω₀ : ℂ) ^ 2 * (1 - ((g : ℂ) + (s : ℂ) * Complex.I * (r : ℂ)) ^ 2 / 4) -
        ((n : ℂ) * (γ : ℂ) - μ) ^ 2 := by rfl

/-- Diagonal dispersion coefficient `D_{s, n}(μ)` directly in original decoupled coordinates
(Eq. (20)): `ω₀² - (n γ - μ)² + i ω₀ (g + s i r) (n γ - μ)`. -/
@[expose] noncomputable def directDispersionDiag (ω₀ g r s γ : ℝ) (n : ℤ) (μ : ℂ) : ℂ :=
  (ω₀ : ℂ) ^ 2 - ((n : ℂ) * (γ : ℂ) - μ) ^ 2 +
    Complex.I * (ω₀ : ℂ) * ((g : ℂ) + (s : ℂ) * Complex.I * (r : ℂ)) * ((n : ℂ) * (γ : ℂ) - μ)

/-- Unfolded formula for `directDispersionDiag`. -/
theorem directDispersionDiag_def (ω₀ g r s γ : ℝ) (n : ℤ) (μ : ℂ) :
    directDispersionDiag ω₀ g r s γ n μ =
      (ω₀ : ℂ) ^ 2 - ((n : ℂ) * (γ : ℂ) - μ) ^ 2 +
        Complex.I * (ω₀ : ℂ) * ((g : ℂ) + (s : ℂ) * Complex.I * (r : ℂ)) *
          ((n : ℂ) * (γ : ℂ) - μ) := by rfl

/-- Exact Liouville frequency shift relating `liouvilleDispersionDiag` at `μ` to
`directDispersionDiag` at `μ - i (g + s i r) ω₀ / 2`. -/
theorem liouvilleDispersionDiag_eq_directDispersionDiag (ω₀ g r s γ : ℝ) (n : ℤ) (μ : ℂ) :
    liouvilleDispersionDiag ω₀ g r s γ n μ =
      directDispersionDiag ω₀ g r s γ n
        (μ - Complex.I * ((g : ℂ) + (s : ℂ) * Complex.I * (r : ℂ)) * (ω₀ : ℂ) / 2) := by
  dsimp only [liouvilleDispersionDiag, directDispersionDiag]
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  linear_combination -((ω₀ : ℂ) ^ 2 * ((g : ℂ) + (s : ℂ) * Complex.I * (r : ℂ)) ^ 2 / 4) * hI2

/-- Inverse Liouville frequency shift relating `directDispersionDiag` at `μ` to
`liouvilleDispersionDiag` at `μ + i (g + s i r) ω₀ / 2`. -/
theorem directDispersionDiag_eq_liouvilleDispersionDiag (ω₀ g r s γ : ℝ) (n : ℤ) (μ : ℂ) :
    directDispersionDiag ω₀ g r s γ n μ =
      liouvilleDispersionDiag ω₀ g r s γ n
        (μ + Complex.I * ((g : ℂ) + (s : ℂ) * Complex.I * (r : ℂ)) * (ω₀ : ℂ) / 2) := by
  have h := liouvilleDispersionDiag_eq_directDispersionDiag ω₀ g r s γ n
    (μ + Complex.I * ((g : ℂ) + (s : ℂ) * Complex.I * (r : ℂ)) * (ω₀ : ℂ) / 2)
  rw [add_sub_cancel_right] at h
  exact h.symm

/-- Single Floquet-Fourier basis mode `e_n(t) = exp(i (n γ - μ) t)`. -/
@[expose] noncomputable def floquetFourierMode (γ : ℝ) (n : ℤ) (μ : ℂ) (t : ℝ) : ℂ :=
  Complex.exp (Complex.I * ((n : ℂ) * (γ : ℂ) - μ) * (t : ℂ))

private theorem hasDerivAt_cexp_const_mul (α : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Complex.exp (α * (s : ℂ))) (α * Complex.exp (α * (t : ℂ))) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ α * (s : ℂ)) α t := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul α
  exact ((Complex.hasDerivAt_exp (α * (t : ℂ))).scomp t hlin).congr_deriv (by simp [smul_eq_mul])

/-- First derivative of `floquetFourierMode γ n μ`. -/
theorem hasDerivAt_floquetFourierMode (γ : ℝ) (n : ℤ) (μ : ℂ) (t : ℝ) :
    HasDerivAt (floquetFourierMode γ n μ)
      (Complex.I * ((n : ℂ) * (γ : ℂ) - μ) * floquetFourierMode γ n μ t) t :=
  hasDerivAt_cexp_const_mul (Complex.I * ((n : ℂ) * (γ : ℂ) - μ)) t

/-- Second derivative of `floquetFourierMode γ n μ`. -/
theorem hasDerivAt_deriv_floquetFourierMode (γ : ℝ) (n : ℤ) (μ : ℂ) (t : ℝ) :
    HasDerivAt (fun τ ↦ Complex.I * ((n : ℂ) * (γ : ℂ) - μ) * floquetFourierMode γ n μ τ)
      (-((n : ℂ) * (γ : ℂ) - μ) ^ 2 * floquetFourierMode γ n μ t) t := by
  refine ((hasDerivAt_floquetFourierMode γ n μ t).const_mul
    (Complex.I * ((n : ℂ) * (γ : ℂ) - μ))).congr_deriv ?_
  ring_nf
  rw [Complex.I_sq]
  ring

private theorem csin_eq_cexp_sub (θ : ℝ) :
    (Real.sin θ : ℂ) =
      -(Complex.I / 2) *
        (Complex.exp (Complex.I * (θ : ℂ)) - Complex.exp (-Complex.I * (θ : ℂ))) := by
  have h1 :
      Complex.exp (Complex.I * (θ : ℂ)) = (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
    rw [mul_comm, Complex.exp_mul_I]
    simp
  have h2 :
      Complex.exp (-Complex.I * (θ : ℂ)) = (Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I := by
    rw [show -Complex.I * (θ : ℂ) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I]
    simp [sub_eq_add_neg]
  rw [h1, h2]
  linear_combination (Real.sin θ : ℂ) * Complex.I_sq

private lemma complexHillCoeff_eq (ω₀ h γ g r s t : ℝ) :
    complexHillCoeff ω₀ h γ g r s t =
      (ω₀ : ℂ) ^ 2 *
        (1 - ((g : ℂ) + (s : ℂ) * Complex.I * (r : ℂ)) ^ 2 / 4 +
          (h : ℂ) * (Real.sin (γ * t) : ℂ)) := rfl

/-- **Single-mode ODE substitution identity for Eq. (22):** substituting
`e_n(t) = exp(i (n γ - μ) t)` into `y'' + complexHillCoeff ω₀ h γ g r s t * y` produces
`liouvilleDispersionDiag ω₀ g r s γ n μ * e_n(t) - (i ω₀² h / 2) (e_{n+1}(t) - e_{n-1}(t))`. -/
theorem fourierMode_ode_residual (ω₀ h γ g r s : ℝ) (n : ℤ) (μ : ℂ) (t : ℝ) :
    -((n : ℂ) * (γ : ℂ) - μ) ^ 2 * floquetFourierMode γ n μ t +
        complexHillCoeff ω₀ h γ g r s t * floquetFourierMode γ n μ t =
      liouvilleDispersionDiag ω₀ g r s γ n μ * floquetFourierMode γ n μ t -
        (Complex.I * (ω₀ : ℂ) ^ 2 * (h : ℂ) / 2) *
          (floquetFourierMode γ (n + 1) μ t - floquetFourierMode γ (n - 1) μ t) := by
  have hep :
      Complex.exp (Complex.I * ((γ * t : ℝ) : ℂ)) * floquetFourierMode γ n μ t =
        floquetFourierMode γ (n + 1) μ t := by
    dsimp only [floquetFourierMode]
    rw [← Complex.exp_add]
    congr 1; push_cast; ring
  have hem :
      Complex.exp (-Complex.I * ((γ * t : ℝ) : ℂ)) * floquetFourierMode γ n μ t =
        floquetFourierMode γ (n - 1) μ t := by
    dsimp only [floquetFourierMode]
    rw [← Complex.exp_add]
    congr 1; push_cast; ring
  rw [complexHillCoeff_eq, liouvilleDispersionDiag_def, csin_eq_cexp_sub (γ * t)]
  linear_combination
    -(Complex.I * (ω₀ : ℂ) ^ 2 * (h : ℂ) / 2) * hep +
      (Complex.I * (ω₀ : ℂ) ^ 2 * (h : ℂ) / 2) * hem

private theorem fourier_trig_poly_coeff_zero {K : ℕ} {γ : ℝ} (hγ : γ ≠ 0) {c : ℤ → ℂ}
    (hsum : ∀ t : ℝ,
      ∑ n ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
        c n * Complex.exp (Complex.I * (n : ℂ) * (γ : ℂ) * (t : ℂ)) = 0)
    {m : ℤ} (hm : m ∈ Finset.Icc (-(K : ℤ)) (K : ℤ)) :
    c m = 0 := by
  let M : ℕ := 2 * K + 3
  have hM_ne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  let t : ℕ → ℝ := fun k ↦ 2 * Real.pi * (k : ℝ) / ((M : ℝ) * γ)
  let ζ : ℤ → ℂ := fun n ↦
    Complex.exp (2 * Real.pi * Complex.I * ((n - m : ℤ) : ℂ) / (M : ℂ))
  have hterm (k : ℕ) (n : ℤ) :
      Complex.exp (-Complex.I * (m : ℂ) * (γ : ℂ) * (t k : ℂ)) *
          (c n * Complex.exp (Complex.I * (n : ℂ) * (γ : ℂ) * (t k : ℂ))) =
        c n * (ζ n) ^ k := by
    dsimp only [t, ζ]
    rw [← Complex.exp_nat_mul, ← mul_left_comm, ← Complex.exp_add]
    congr 2
    have hγc : (γ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hγ
    push_cast
    calc -Complex.I * (m : ℂ) * (γ : ℂ) * (2 * (Real.pi : ℂ) * (k : ℂ) / ((M : ℂ) * (γ : ℂ))) +
            Complex.I * (n : ℂ) * (γ : ℂ) * (2 * (Real.pi : ℂ) * (k : ℂ) / ((M : ℂ) * (γ : ℂ)))
        = (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I * ((n : ℂ) - (m : ℂ)) / (M : ℂ)) *
            ((γ : ℂ) / (γ : ℂ)) := by ring
      _ = (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I * ((n : ℂ) - (m : ℂ)) / (M : ℂ)) := by
          rw [div_self hγc, mul_one]
  have htot :
      ∑ k ∈ Finset.range M,
        Complex.exp (-Complex.I * (m : ℂ) * (γ : ℂ) * (t k : ℂ)) *
          (∑ n ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
            c n * Complex.exp (Complex.I * (n : ℂ) * (γ : ℂ) * (t k : ℂ))) = 0 := by
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [hsum (t k), mul_zero]
  simp_rw [Finset.mul_sum, hterm] at htot
  rw [Finset.sum_comm] at htot
  have horth (n : ℤ) (hn : n ∈ Finset.Icc (-(K : ℤ)) (K : ℤ)) :
      ∑ k ∈ Finset.range M, (ζ n) ^ k = if n = m then (M : ℂ) else 0 := by
    split_ifs with hnm
    · subst hnm
      have hζ1 : ζ n = 1 := by simp [ζ]
      simp [hζ1]
    · have hζ_ne : ζ n ≠ 1 := by
        intro h1
        rw [Complex.exp_eq_one_iff] at h1
        obtain ⟨r, hr⟩ := h1
        have him := congrArg Complex.im hr
        simp only [Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, Complex.I_im,
          Complex.I_re, mul_zero, mul_one, Complex.intCast_im] at him
        have hpi : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
        have hMr : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
        have hreal : ((n - m : ℤ) : ℝ) = (r : ℝ) * (M : ℝ) := by
          have hdiv : 2 * Real.pi * ((n - m : ℤ) : ℝ) / (M : ℝ) = (r : ℝ) * (2 * Real.pi) := by
            simpa using him
          calc ((n - m : ℤ) : ℝ)
              = (2 * Real.pi * ((n - m : ℤ) : ℝ) / (M : ℝ)) * (M : ℝ) / (2 * Real.pi) := by
                field_simp [hpi, hMr]
            _ = ((r : ℝ) * (2 * Real.pi)) * (M : ℝ) / (2 * Real.pi) := by rw [hdiv]
            _ = (r : ℝ) * (M : ℝ) := by field_simp [hpi]
        have hint : n - m = r * (M : ℤ) := by exact_mod_cast hreal
        rw [Finset.mem_Icc] at hm hn
        have hM_int : (M : ℤ) = 2 * (K : ℤ) + 3 := by dsimp only [M]; omega
        rw [hM_int] at hint
        have hr0 : r = 0 := by
          rcases lt_trichotomy r 0 with hneg | rfl | hpos
          · nlinarith
          · rfl
          · nlinarith
        subst hr0; omega
      have hgeom := geom_sum_mul (ζ n) M
      have hpow : (ζ n) ^ M = 1 := by
        dsimp only [ζ]
        rw [← Complex.exp_nat_mul]
        have harg :
            (M : ℂ) * (2 * Real.pi * Complex.I * ((n - m : ℤ) : ℂ) / (M : ℂ)) =
              ((n - m : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
          calc (M : ℂ) * (2 * Real.pi * Complex.I * ((n - m : ℤ) : ℂ) / (M : ℂ))
              = (2 * Real.pi * Complex.I * ((n - m : ℤ) : ℂ)) * ((M : ℂ) / (M : ℂ)) := by ring
            _ = ((n - m : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by rw [div_self hM_ne]; ring
        rw [harg, Complex.exp_int_mul_two_pi_mul_I]
      rw [hpow, sub_self, mul_eq_zero] at hgeom
      exact hgeom.resolve_right (sub_ne_zero.2 hζ_ne)
  have hsingle : c m * (M : ℂ) = 0 := by
    calc c m * (M : ℂ)
        = ∑ n ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
            c n * (if n = m then (M : ℂ) else 0) := by
          rw [Finset.sum_eq_single (f := fun n ↦ c n * (if n = m then (M : ℂ) else 0)) m]
          · simp
          · intro b _ hbm; simp [hbm]
          · intro hm'; exact absurd hm hm'
      _ = ∑ n ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
            c n * ∑ k ∈ Finset.range M, (ζ n) ^ k := by
          refine Finset.sum_congr rfl fun n hn ↦ ?_
          rw [horth n hn]
      _ = 0 := by
          simp_rw [← Finset.mul_sum] at htot
          exact htot
  exact (mul_eq_zero.1 hsingle).resolve_right hM_ne

/-- **Three-term harmonic balance recurrence (Eq. (24)) for finite Fourier polynomials:**
if `A : ℤ → ℂ` is supported on `[-N, N]` and `y(t) = exp(-i μ t) ∑_{n = -N}^N A_n exp(i n γ t)`
solves Eq. (22) with `γ ≠ 0`, then for every `n : ℤ`,
`liouvilleDispersionDiag ω₀ g r s γ n μ * A n + (i ω₀² h / 2) * (A (n + 1) - A (n - 1)) = 0`. -/
theorem harmonic_balance_recurrence_of_isComplexHillSol {ω₀ h γ : ℝ} (hγ : γ ≠ 0) {g r s : ℝ}
    {N : ℕ} {A : ℤ → ℂ} (hsupp : ∀ n : ℤ, N < n.natAbs → A n = 0) {μ : ℂ}
    (hsol : IsComplexHillSol (complexHillCoeff ω₀ h γ g r s)
      (fun t ↦ Complex.exp (-Complex.I * μ * (t : ℂ)) * bilateralFourierPoly N A γ t))
    (n : ℤ) :
    liouvilleDispersionDiag ω₀ g r s γ n μ * A n +
      (Complex.I * (ω₀ : ℂ) ^ 2 * (h : ℂ) / 2) * (A (n + 1) - A (n - 1)) = 0 := by
  let K : ℕ := N + 1
  let c : ℤ → ℂ := fun m ↦
    liouvilleDispersionDiag ω₀ g r s γ m μ * A m +
      (Complex.I * (ω₀ : ℂ) ^ 2 * (h : ℂ) / 2) * (A (m + 1) - A (m - 1))
  change c n = 0
  have hnatAbs_gt (z : ℤ) (hz : ¬(-(N : ℤ) ≤ z ∧ z ≤ (N : ℤ))) : N < z.natAbs := by
    cases z with
    | ofNat k => simp only [Int.ofNat_eq_natCast, Int.natAbs_natCast] at hz ⊢; omega
    | negSucc k => simp only [Int.natAbs_negSucc] at hz ⊢; omega
  by_cases hnK : n ∈ Finset.Icc (-(K : ℤ)) (K : ℤ)
  · obtain ⟨v, hy, hv⟩ := hsol
    let y : ℝ → ℂ := fun t ↦
      Complex.exp (-Complex.I * μ * (t : ℂ)) * bilateralFourierPoly N A γ t
    let v₁ : ℝ → ℂ := fun t ↦
      ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        A k * (Complex.I * ((k : ℂ) * (γ : ℂ) - μ) * floquetFourierMode γ k μ t)
    have hy_eq (t : ℝ) :
        y t = ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), A k * floquetFourierMode γ k μ t := by
      dsimp only [y, bilateralFourierPoly, floquetFourierMode]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← mul_left_comm, ← Complex.exp_add]
      congr 2; ring
    have hy₁ (t : ℝ) : HasDerivAt y (v₁ t) t := by
      refine (HasDerivAt.sum fun k _ ↦
        (hasDerivAt_floquetFourierMode γ k μ t).const_mul (A k)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun τ ↦ by simp [hy_eq τ])
    have hv_eq : v = v₁ := funext fun t ↦ (hy t).unique (hy₁ t)
    have hv₁ (t : ℝ) :
        HasDerivAt v₁
          (∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
            A k * (-((k : ℂ) * (γ : ℂ) - μ) ^ 2 * floquetFourierMode γ k μ t)) t :=
      (HasDerivAt.sum fun k _ ↦
        (hasDerivAt_deriv_floquetFourierMode γ k μ t).const_mul (A k)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun τ ↦ by simp [v₁])
    have htrig : ∀ t : ℝ,
        ∑ m ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
          c m * Complex.exp (Complex.I * (m : ℂ) * (γ : ℂ) * (t : ℂ)) = 0 := by
      intro t
      have h2 := (hv₁ t).unique (hv_eq ▸ hv t)
      have hres :
          ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
            A k * (-((k : ℂ) * (γ : ℂ) - μ) ^ 2 * floquetFourierMode γ k μ t +
              complexHillCoeff ω₀ h γ g r s t * floquetFourierMode γ k μ t) = 0 := by
        simp_rw [mul_add, Finset.sum_add_distrib]
        rw [h2]
        simp_rw [← mul_left_comm (complexHillCoeff ω₀ h γ g r s t)]
        rw [← Finset.mul_sum, ← hy_eq t]
        ring
      simp_rw [fourierMode_ode_residual, mul_sub, Finset.sum_sub_distrib] at hres
      let S₀ := Finset.Icc (-(N : ℤ)) (N : ℤ)
      let S₁ := Finset.Icc (-(K : ℤ)) (K : ℤ)
      let α : ℂ := Complex.I * (ω₀ : ℂ) ^ 2 * (h : ℂ) / 2
      have hdiag_ext :
          ∑ k ∈ S₀, A k * (liouvilleDispersionDiag ω₀ g r s γ k μ * floquetFourierMode γ k μ t) =
            ∑ m ∈ S₁, (liouvilleDispersionDiag ω₀ g r s γ m μ * A m) *
              floquetFourierMode γ m μ t := by
        refine (Finset.sum_subset (fun k hk ↦ ?_) (fun k _ hk₀ ↦ ?_)).trans
          (Finset.sum_congr rfl fun m _ ↦ by ring)
        · rw [Finset.mem_Icc] at hk ⊢; dsimp only [K]; omega
        · rw [Finset.mem_Icc] at hk₀
          simp [hsupp k (hnatAbs_gt k hk₀)]
      have hplus_ext :
          ∑ k ∈ S₀, A k * (α * floquetFourierMode γ (k + 1) μ t) =
            ∑ m ∈ S₁, (α * A (m - 1)) * floquetFourierMode γ m μ t := by
        have hshift :
            ∑ k ∈ S₀, A k * (α * floquetFourierMode γ (k + 1) μ t) =
              ∑ m ∈ Finset.Icc (-(N : ℤ) + 1) ((N : ℤ) + 1),
                (α * A (m - 1)) * floquetFourierMode γ m μ t := by
          refine Finset.sum_bij (fun k _ ↦ k + 1) ?_ ?_ ?_ ?_
          · intro k hk; rw [Finset.mem_Icc] at hk ⊢; omega
          · intro a _ b _ hab; omega
          · intro m hm; refine ⟨m - 1, ?_, by ring⟩
            rw [Finset.mem_Icc] at hm ⊢; omega
          · intro k _; rw [add_sub_cancel_right]; ring
        rw [hshift]
        refine Finset.sum_subset (fun m hm ↦ ?_) (fun m _ hm₀ ↦ ?_)
        · rw [Finset.mem_Icc] at hm ⊢; dsimp only [K]; omega
        · rw [Finset.mem_Icc] at hm₀
          simp [hsupp (m - 1) (hnatAbs_gt (m - 1) (by omega))]
      have hminus_ext :
          ∑ k ∈ S₀, A k * (α * floquetFourierMode γ (k - 1) μ t) =
            ∑ m ∈ S₁, (α * A (m + 1)) * floquetFourierMode γ m μ t := by
        have hshift :
            ∑ k ∈ S₀, A k * (α * floquetFourierMode γ (k - 1) μ t) =
              ∑ m ∈ Finset.Icc (-(N : ℤ) - 1) ((N : ℤ) - 1),
                (α * A (m + 1)) * floquetFourierMode γ m μ t := by
          refine Finset.sum_bij (fun k _ ↦ k - 1) ?_ ?_ ?_ ?_
          · intro k hk; rw [Finset.mem_Icc] at hk ⊢; omega
          · intro a _ b _ hab; omega
          · intro m hm; refine ⟨m + 1, ?_, by ring⟩
            rw [Finset.mem_Icc] at hm ⊢; omega
          · intro k _; rw [sub_add_cancel]; ring
        rw [hshift]
        refine Finset.sum_subset (fun m hm ↦ ?_) (fun m _ hm₀ ↦ ?_)
        · rw [Finset.mem_Icc] at hm ⊢; dsimp only [K]; omega
        · rw [Finset.mem_Icc] at hm₀
          simp [hsupp (m + 1) (hnatAbs_gt (m + 1) (by omega))]
      rw [hdiag_ext, hplus_ext, hminus_ext] at hres
      have hcomb :
          ∑ m ∈ S₁, c m * floquetFourierMode γ m μ t = 0 := by
        have hlin :
            ∑ m ∈ S₁,
              ((liouvilleDispersionDiag ω₀ g r s γ m μ * A m) * floquetFourierMode γ m μ t -
                ((α * A (m - 1)) * floquetFourierMode γ m μ t -
                  (α * A (m + 1)) * floquetFourierMode γ m μ t)) = 0 := by
          simpa only [Finset.sum_sub_distrib] using hres
        refine (Finset.sum_congr rfl fun m _ ↦ ?_).symm.trans hlin
        dsimp only [c, α]; ring
      have hexp0 : Complex.exp (-Complex.I * μ * (t : ℂ)) ≠ 0 := Complex.exp_ne_zero _
      refine (mul_eq_zero.1 ?_).resolve_left hexp0
      rw [Finset.mul_sum]
      refine (Finset.sum_congr rfl fun m _ ↦ ?_).trans hcomb
      dsimp only [floquetFourierMode]
      rw [← mul_left_comm, ← Complex.exp_add]
      congr 2; ring
    exact fourier_trig_poly_coeff_zero hγ htrig hnK
  · rw [Finset.mem_Icc] at hnK
    dsimp only [c, K] at hnK ⊢
    rw [hsupp n (hnatAbs_gt n (by omega)), hsupp (n + 1) (hnatAbs_gt (n + 1) (by omega)),
      hsupp (n - 1) (hnatAbs_gt (n - 1) (by omega))]
    ring

/-- **Counterexample to Eq. (24) line 274 coupling coefficient (`i ω₀ h² / 2` vs `i ω₀² h / 2`):**
for `ω₀ = 2, h = 1`, the true harmonic-balance coupling factor `i ω₀² h / 2 = 2 i` differs from
the printed `i ω₀ h² / 2 = i`. -/
theorem counterexample_line_274_coupling_coeff :
    let ω₀ : ℝ := 2
    let h : ℝ := 1
    Complex.I * (ω₀ : ℂ) * (h : ℂ) ^ 2 / 2 ≠ Complex.I * (ω₀ : ℂ) ^ 2 * (h : ℂ) / 2 := by
  intro ω₀ h h_eq
  have him := congrArg Complex.im h_eq
  norm_num [ω₀, h] at him

/-- **Counterexample to Eq. (24) line 278 dispersion diagonal (`n γ - μ²` vs `(n γ - μ)²`):**
for `ω₀ = 1, h = 0, γ = 1, g = 0, r = 0, s = 1, n = 1, μ = 2`, the mode `y(t) = exp(-i t)` solves
Eq. (22) with `directDispersionDiag 1 0 0 1 1 2 = 0`, whereas the printed `n γ - μ²` formula
evaluates to `4 ≠ 0`. -/
theorem counterexample_line_278_dispersion_diag :
    let ω₀ : ℝ := 1
    let h : ℝ := 0
    let γ : ℝ := 1
    let g : ℝ := 0
    let r : ℝ := 0
    let s : ℝ := 1
    let n : ℤ := 1
    let μ : ℂ := 2
    let y : ℝ → ℂ := floquetFourierMode γ n μ
    IsComplexHillSol (complexHillCoeff ω₀ h γ g r s) y ∧
      directDispersionDiag ω₀ g r s γ n μ = 0 ∧
      (ω₀ : ℂ) ^ 2 - ((n : ℂ) * (γ : ℂ) - μ ^ 2) +
        Complex.I * (ω₀ : ℂ) * ((g : ℂ) + (s : ℂ) * Complex.I * (r : ℂ)) *
          ((n : ℂ) * (γ : ℂ) - μ) = 4 ∧
      (4 : ℂ) ≠ 0 := by
  intro ω₀ h γ g r s n μ y
  have hy_eq (t : ℝ) : y t = Complex.exp (-Complex.I * (t : ℂ)) := by
    dsimp only [y, floquetFourierMode, γ, n, μ]
    congr 1; push_cast; ring
  have hsol : IsComplexHillSol (complexHillCoeff ω₀ h γ g r s) y := by
    refine ⟨fun t ↦ -Complex.I * y t, fun t ↦ ?_, fun t ↦ ?_⟩
    · refine ((hasDerivAt_cexp_const_mul (-Complex.I) t).congr_of_eventuallyEq
        (Filter.Eventually.of_forall hy_eq)).congr_deriv ?_
      rw [← hy_eq t]
    · refine (((hasDerivAt_cexp_const_mul (-Complex.I) t).const_mul
        (-Complex.I)).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun τ ↦ by simp [hy_eq τ])).congr_deriv ?_
      have hq : complexHillCoeff ω₀ h γ g r s t = 1 := by
        rw [complexHillCoeff_eq]
        simp [ω₀, h, γ, g, r, s]
      rw [hq, hy_eq t]
      linear_combination Complex.exp (-Complex.I * (t : ℂ)) * Complex.I_sq
  refine ⟨hsol, ?_, ?_, by norm_num⟩
  · dsimp only [directDispersionDiag, ω₀, g, r, s, γ, n, μ]; norm_num
  · dsimp only [ω₀, g, r, s, γ, n, μ]; norm_num

end HarmonicBalance

/-! ### Three-Mode 6×6 Dispersion Matrix and Polarization Decoupling (Eqs. (25)–(26)) -/

section ThreeModeDispersion

/-- `2 × 2` diagonal block `D_n(μ) = diag(D_{+,n}(μ), D_{-,n}(μ))` from Eq. (26). -/
@[expose] def blockD (diag : ℝ → ℤ → ℂ → ℂ) (n : ℤ) (μ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦
    if i = j then (if i = 0 then diag 1 n μ else diag (-1) n μ) else 0

/-- Entrywise evaluation of `blockD`. -/
@[simp, grind =]
theorem blockD_apply (diag : ℝ → ℤ → ℂ → ℂ) (n : ℤ) (μ : ℂ) (i j : Fin 2) :
    blockD diag n μ i j =
      if i = j then (if i = 0 then diag 1 n μ else diag (-1) n μ) else 0 := rfl

/-- `2 × 2` scalar-diagonal off-diagonal coupling block `M(h) = (i h ω₀² / 2) I₂` from Eq. (26). -/
@[expose] noncomputable def blockM (ω₀ h : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦
    if i = j then Complex.I * (h : ℂ) * (ω₀ : ℂ) ^ 2 / 2 else 0

/-- Entrywise evaluation of `blockM`. -/
@[simp, grind =]
theorem blockM_apply (ω₀ h : ℝ) (i j : Fin 2) :
    blockM ω₀ h i j =
      if i = j then Complex.I * (h : ℂ) * (ω₀ : ℂ) ^ 2 / 2 else 0 := rfl

/-- Entrywise conjugate `M*(h)` of `blockM` for real `ω₀, h`. -/
theorem star_blockM_apply (ω₀ h : ℝ) (i j : Fin 2) :
    star (blockM ω₀ h) i j =
      if i = j then -Complex.I * (h : ℂ) * (ω₀ : ℂ) ^ 2 / 2 else 0 := by
  rw [Matrix.star_apply, blockM_apply]
  fin_cases i <;> fin_cases j <;> simp

private def block3x3To6x6 (B : Fin 3 → Fin 3 → Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 6) (Fin 6) ℂ :=
  Matrix.of fun i j ↦
    B ⟨i.val / 2, by omega⟩ ⟨j.val / 2, by omega⟩ ⟨i.val % 2, by omega⟩ ⟨j.val % 2, by omega⟩

/-- Three-mode `6 × 6` tridiagonal dispersion matrix truncated from Eq. (24) with `(3,2)` block
`M*(h) = star (blockM ω₀ h)`. -/
noncomputable def dispersionMatrix6 (diag : ℝ → ℤ → ℂ → ℂ) (ω₀ h : ℝ) (μ : ℂ) :
    Matrix (Fin 6) (Fin 6) ℂ :=
  block3x3To6x6 fun r c ↦
    if r = 0 then
      if c = 0 then blockD diag (-1) μ else if c = 1 then blockM ω₀ h else 0
    else if r = 1 then
      if c = 0 then star (blockM ω₀ h) else if c = 1 then blockD diag 0 μ else blockM ω₀ h
    else
      if c = 0 then 0 else if c = 1 then star (blockM ω₀ h) else blockD diag 1 μ

/-- Literal Eq. (25) `6 × 6` dispersion matrix with `(3,2)` block `-M*(h) = -star (blockM ω₀ h)`.
-/
noncomputable def dispersionMatrix6Paper (diag : ℝ → ℤ → ℂ → ℂ) (ω₀ h : ℝ) (μ : ℂ) :
    Matrix (Fin 6) (Fin 6) ℂ :=
  block3x3To6x6 fun r c ↦
    if r = 0 then
      if c = 0 then blockD diag (-1) μ else if c = 1 then blockM ω₀ h else 0
    else if r = 1 then
      if c = 0 then star (blockM ω₀ h) else if c = 1 then blockD diag 0 μ else blockM ω₀ h
    else
      if c = 0 then 0 else if c = 1 then -star (blockM ω₀ h) else blockD diag 1 μ

/-- Scalar `3 × 3` tridiagonal dispersion matrix for polarization `s` corresponding to
`dispersionMatrix6`. -/
noncomputable def tridiagScalar3 (diag : ℝ → ℤ → ℂ → ℂ) (ω₀ h s : ℝ) (μ : ℂ) :
    Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun r c ↦
    if r = 0 then
      if c = 0 then diag s (-1) μ else if c = 1 then Complex.I * (h : ℂ) * (ω₀ : ℂ) ^ 2 / 2 else 0
    else if r = 1 then
      if c = 0 then -Complex.I * (h : ℂ) * (ω₀ : ℂ) ^ 2 / 2
      else if c = 1 then diag s 0 μ
      else Complex.I * (h : ℂ) * (ω₀ : ℂ) ^ 2 / 2
    else
      if c = 0 then 0
      else if c = 1 then -Complex.I * (h : ℂ) * (ω₀ : ℂ) ^ 2 / 2
      else diag s 1 μ

/-- Scalar `3 × 3` dispersion matrix for polarization `s` corresponding to literal Eq. (25)
`dispersionMatrix6Paper`. -/
noncomputable def tridiagScalar3Paper (diag : ℝ → ℤ → ℂ → ℂ) (ω₀ h s : ℝ) (μ : ℂ) :
    Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun r c ↦
    if r = 0 then
      if c = 0 then diag s (-1) μ else if c = 1 then Complex.I * (h : ℂ) * (ω₀ : ℂ) ^ 2 / 2 else 0
    else if r = 1 then
      if c = 0 then -Complex.I * (h : ℂ) * (ω₀ : ℂ) ^ 2 / 2
      else if c = 1 then diag s 0 μ
      else Complex.I * (h : ℂ) * (ω₀ : ℂ) ^ 2 / 2
    else
      if c = 0 then 0
      else if c = 1 then Complex.I * (h : ℂ) * (ω₀ : ℂ) ^ 2 / 2
      else diag s 1 μ

private def paritySplitEquiv : Fin 3 ⊕ Fin 3 ≃ Fin 6 where
  toFun
    | Sum.inl i => ⟨2 * i.val, by omega⟩
    | Sum.inr i => ⟨2 * i.val + 1, by omega⟩
  invFun j :=
    if hj : j.val % 2 = 0 then Sum.inl ⟨j.val / 2, by omega⟩ else Sum.inr ⟨j.val / 2, by omega⟩
  left_inv := by
    rintro (i | i)
    · simp only [Nat.mul_div_right, Nat.zero_lt_two, Nat.mul_mod_right, ↓reduceDIte, Fin.eta]
    · simp only [Nat.mul_add_mod_self_left, Nat.mod_succ, one_ne_zero, ↓reduceDIte, Sum.inr.injEq]
      apply Fin.ext
      simp only
      omega
  right_inv := by
    intro j; ext; by_cases hj : j.val % 2 = 0 <;> simp [hj] <;> omega

private theorem det_block3x3To6x6_diag_blocks (B : Fin 3 → Fin 3 → Matrix (Fin 2) (Fin 2) ℂ)
    (hdiag : ∀ r c i j, i ≠ j → B r c i j = 0) :
    (block3x3To6x6 B).det =
      (Matrix.of fun r c : Fin 3 ↦ B r c 0 0).det *
        (Matrix.of fun r c : Fin 3 ↦ B r c 1 1).det := by
  let M := block3x3To6x6 B
  have hreidx : (M.submatrix paritySplitEquiv paritySplitEquiv).det = M.det := by
    simp
  let A₁₁ : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun r c ↦ B r c 0 0
  let A₂₂ : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun r c ↦ B r c 1 1
  have hblocks : M.submatrix paritySplitEquiv paritySplitEquiv = Matrix.fromBlocks A₁₁ 0 0 A₂₂ := by
    ext r c
    rcases r with r | r <;> rcases c with c | c
    · fin_cases r <;> fin_cases c <;> simp [M, A₁₁, block3x3To6x6, paritySplitEquiv]
    · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, M,
        block3x3To6x6, paritySplitEquiv, Matrix.of_apply]
      fin_cases r <;> fin_cases c <;> exact hdiag _ _ _ _ (by decide)
    · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, M,
        block3x3To6x6, paritySplitEquiv, Matrix.of_apply]
      fin_cases r <;> fin_cases c <;> exact hdiag _ _ _ _ (by decide)
    · fin_cases r <;> fin_cases c <;> simp [M, A₂₂, block3x3To6x6, paritySplitEquiv]
  change M.det = A₁₁.det * A₂₂.det
  rw [← hreidx, hblocks, Matrix.det_fromBlocks_zero₁₂]

/-- **Polarization decoupling determinant theorem for `dispersionMatrix6`:** the `6 × 6`
determinant factors into the product of the `s = +1` and `s = -1` scalar `3 × 3` determinants. -/
theorem det_dispersionMatrix6 (diag : ℝ → ℤ → ℂ → ℂ) (ω₀ h : ℝ) (μ : ℂ) :
    (dispersionMatrix6 diag ω₀ h μ).det =
      (tridiagScalar3 diag ω₀ h 1 μ).det * (tridiagScalar3 diag ω₀ h (-1) μ).det := by
  dsimp only [dispersionMatrix6]
  rw [det_block3x3To6x6_diag_blocks]
  · congr 1
    · dsimp only [tridiagScalar3]; congr 1; funext r c; fin_cases r <;> fin_cases c <;> simp
    · dsimp only [tridiagScalar3]; congr 1; funext r c; fin_cases r <;> fin_cases c <;> simp
  · intro r c i j hij
    fin_cases r <;> fin_cases c <;> fin_cases i <;> fin_cases j <;> simp_all

/-- **Polarization decoupling determinant theorem for literal Eq. (25) `dispersionMatrix6Paper`:**
the `6 × 6` determinant factors into the product of the `s = +1` and `s = -1` scalar `3 × 3`
determinants. -/
theorem det_dispersionMatrix6Paper (diag : ℝ → ℤ → ℂ → ℂ) (ω₀ h : ℝ) (μ : ℂ) :
    (dispersionMatrix6Paper diag ω₀ h μ).det =
      (tridiagScalar3Paper diag ω₀ h 1 μ).det * (tridiagScalar3Paper diag ω₀ h (-1) μ).det := by
  dsimp only [dispersionMatrix6Paper]
  rw [det_block3x3To6x6_diag_blocks]
  · congr 1
    · dsimp only [tridiagScalar3Paper]; congr 1; funext r c
      fin_cases r <;> fin_cases c <;> simp; ring
    · dsimp only [tridiagScalar3Paper]; congr 1; funext r c
      fin_cases r <;> fin_cases c <;> simp; ring
  · intro r c i j hij
    fin_cases r <;> fin_cases c <;> fin_cases i <;> fin_cases j <;> simp_all

/-- **Closed-form cubic-in-`D` expansion of `tridiagScalar3`:**
`det = D_{-1} D_0 D_1 - (h ω₀² / 2)² (D_{-1} + D_1)` (degree 6 in `μ`, yielding six roots per
polarization as noted in Section 5.1, line 315). -/
theorem det_tridiagScalar3 (diag : ℝ → ℤ → ℂ → ℂ) (ω₀ h s : ℝ) (μ : ℂ) :
    (tridiagScalar3 diag ω₀ h s μ).det =
      diag s (-1) μ * diag s 0 μ * diag s 1 μ -
        ((h : ℂ) * (ω₀ : ℂ) ^ 2 / 2) ^ 2 * (diag s (-1) μ + diag s 1 μ) := by
  rw [Matrix.det_fin_three]
  simp only [tridiagScalar3, Matrix.of_apply, Fin.isValue, ↓reduceIte, Fin.reduceEq,
    one_ne_zero, zero_mul, mul_zero, add_zero, sub_zero]
  ring_nf
  rw [Complex.I_sq]
  ring

/-- **Closed-form cubic-in-`D` expansion of literal Eq. (25) `tridiagScalar3Paper`:**
`det = D_{-1} D_0 D_1 + (h ω₀² / 2)² (D_{-1} - D_1)`. -/
theorem det_tridiagScalar3Paper (diag : ℝ → ℤ → ℂ → ℂ) (ω₀ h s : ℝ) (μ : ℂ) :
    (tridiagScalar3Paper diag ω₀ h s μ).det =
      diag s (-1) μ * diag s 0 μ * diag s 1 μ +
        ((h : ℂ) * (ω₀ : ℂ) ^ 2 / 2) ^ 2 * (diag s (-1) μ - diag s 1 μ) := by
  rw [Matrix.det_fin_three]
  simp only [tridiagScalar3Paper, Matrix.of_apply, Fin.isValue, ↓reduceIte,
    Fin.reduceEq, one_ne_zero, zero_mul, mul_zero, add_zero, sub_zero]
  ring_nf
  rw [Complex.I_sq]
  ring

/-- **Counterexample to Eq. (25) line 284 `(3,2)` block sign (`-M*(h)` vs `M*(h)`):**
for `ω₀ = 1, h = 2`, `-star (blockM ω₀ h) ≠ star (blockM ω₀ h)` and `det_tridiagScalar3` differs
from `det_tridiagScalar3Paper` at `μ = 1`. -/
theorem counterexample_line_284_block_sign :
    -star (blockM 1 2) ≠ star (blockM 1 2) ∧
      (tridiagScalar3 (fun s ↦ directDispersionDiag 1 0 0 s 1) 1 2 1 1).det ≠
        (tridiagScalar3Paper (fun s ↦ directDispersionDiag 1 0 0 s 1) 1 2 1 1).det := by
  refine ⟨fun h_eq ↦ ?_, ?_⟩
  · have h00 := congrFun (congrFun h_eq 0) 0
    simp only [Matrix.neg_apply, star_blockM_apply, ↓reduceIte, Complex.ofReal_ofNat,
      Complex.ofReal_one, one_pow, mul_one] at h00
    have him := congrArg Complex.im h00
    norm_num at him
  · rw [det_tridiagScalar3, det_tridiagScalar3Paper]
    dsimp only [directDispersionDiag]
    norm_num

end ThreeModeDispersion

/-! ### Simplified 2×2 Dispersion Matrix (Eq. (27)) and Section 5.1 Un-Conservativeness -/

section SimplifiedDispersionAndResults

/-- Simplified `2 × 2` uncoupled dispersion matrix from Eq. (27) (`r = g = 0`, `D_{+1}` omitted).
-/
noncomputable def simplifiedMatrix2 (ω₀ h γ : ℝ) (μ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦
    if i = 0 then
      if j = 0 then (ω₀ : ℂ) ^ 2 - ((γ : ℂ) - μ) ^ 2
      else Complex.I * (h : ℂ) * (ω₀ : ℂ) ^ 2 / 2
    else
      if j = 0 then -Complex.I * (h : ℂ) * (ω₀ : ℂ) ^ 2 / 2
      else (ω₀ : ℂ) ^ 2 - μ ^ 2

/-- Entrywise evaluation of `simplifiedMatrix2`. -/
@[simp, grind =]
theorem simplifiedMatrix2_apply (ω₀ h γ : ℝ) (μ : ℂ) (i j : Fin 2) :
    simplifiedMatrix2 ω₀ h γ μ i j =
      if i = 0 then
        if j = 0 then (ω₀ : ℂ) ^ 2 - ((γ : ℂ) - μ) ^ 2
        else Complex.I * (h : ℂ) * (ω₀ : ℂ) ^ 2 / 2
      else
        if j = 0 then -Complex.I * (h : ℂ) * (ω₀ : ℂ) ^ 2 / 2
        else (ω₀ : ℂ) ^ 2 - μ ^ 2 := by
  simp [simplifiedMatrix2]

/-- Closed-form determinant of `simplifiedMatrix2` (Eq. (27)):
`det = (ω₀² - (γ - μ)²)(ω₀² - μ²) - (h ω₀² / 2)²`. -/
theorem det_simplifiedMatrix2 (ω₀ h γ : ℝ) (μ : ℂ) :
    (simplifiedMatrix2 ω₀ h γ μ).det =
      ((ω₀ : ℂ) ^ 2 - ((γ : ℂ) - μ) ^ 2) * ((ω₀ : ℂ) ^ 2 - μ ^ 2) -
        ((h : ℂ) * (ω₀ : ℂ) ^ 2 / 2) ^ 2 := by
  rw [Matrix.det_fin_two]
  simp only [simplifiedMatrix2_apply, Fin.isValue, ↓reduceIte, one_ne_zero]
  ring_nf
  rw [Complex.I_sq]
  ring

/-- Biquadratic normal form of `(simplifiedMatrix2 ω₀ h γ μ).det` in `ν = μ - γ / 2`:
`det = (ν² - (ω₀² + γ² / 4))² - ω₀² (γ² + h² ω₀² / 4)`. -/
theorem det_simplifiedMatrix2_biquadratic (ω₀ h γ : ℝ) (μ : ℂ) :
    (simplifiedMatrix2 ω₀ h γ μ).det =
      ((μ - (γ : ℂ) / 2) ^ 2 - ((ω₀ : ℂ) ^ 2 + (γ : ℂ) ^ 2 / 4)) ^ 2 -
        ((ω₀ : ℂ) ^ 2 * ((γ : ℂ) ^ 2 + (h : ℂ) ^ 2 * (ω₀ : ℂ) ^ 2 / 4)) := by
  rw [det_simplifiedMatrix2]; ring

/-- Exact root characterization of `(simplifiedMatrix2 ω₀ h γ μ).det = 0` via the two real
biquadratic branches for `(μ - γ / 2)²`. -/
theorem det_simplifiedMatrix2_eq_zero_iff (ω₀ h γ : ℝ) (μ : ℂ) :
    (simplifiedMatrix2 ω₀ h γ μ).det = 0 ↔
      (μ - (γ : ℂ) / 2) ^ 2 =
          ((ω₀ ^ 2 + γ ^ 2 / 4 + Real.sqrt (ω₀ ^ 2 * (γ ^ 2 + h ^ 2 * ω₀ ^ 2 / 4)) : ℝ) : ℂ) ∨
        (μ - (γ : ℂ) / 2) ^ 2 =
          ((ω₀ ^ 2 + γ ^ 2 / 4 - Real.sqrt (ω₀ ^ 2 * (γ ^ 2 + h ^ 2 * ω₀ ^ 2 / 4)) : ℝ) : ℂ) := by
  have hnonneg : 0 ≤ ω₀ ^ 2 * (γ ^ 2 + h ^ 2 * ω₀ ^ 2 / 4) := by positivity
  have hsqR :
      (((Real.sqrt (ω₀ ^ 2 * (γ ^ 2 + h ^ 2 * ω₀ ^ 2 / 4)) : ℝ) : ℂ)) ^ 2 =
        (ω₀ : ℂ) ^ 2 * ((γ : ℂ) ^ 2 + (h : ℂ) ^ 2 * (ω₀ : ℂ) ^ 2 / 4) := by
    exact_mod_cast Real.sq_sqrt hnonneg
  rw [det_simplifiedMatrix2_biquadratic, ← hsqR, sq_sub_sq, mul_eq_zero,
    add_eq_zero_iff_eq_neg, sub_eq_zero]
  push_cast
  constructor
  · rintro (h1 | h2)
    · right; linear_combination h1
    · left; linear_combination h2
  · rintro (h1 | h2)
    · right; linear_combination h1
    · left; linear_combination h2

private lemma sq_eq_ofReal_im_eq_zero_iff {x : ℝ} :
    (∀ z : ℂ, z ^ 2 = (x : ℂ) → z.im = 0) ↔ 0 ≤ x := by
  constructor
  · intro hall
    by_contra hx; rw [not_le] at hx
    let z : ℂ := Complex.I * (Real.sqrt (-x) : ℂ)
    have hz_sq : z ^ 2 = (x : ℂ) := by
      have hsq : (Real.sqrt (-x) : ℂ) ^ 2 = ((-x : ℝ) : ℂ) := by
        exact_mod_cast Real.sq_sqrt (by linarith)
      calc z ^ 2 = (Complex.I ^ 2) * (Real.sqrt (-x) : ℂ) ^ 2 := by dsimp only [z]; ring
        _ = (-1) * ((-x : ℝ) : ℂ) := by rw [Complex.I_sq, hsq]
        _ = (x : ℂ) := by push_cast; ring
    have him := hall z hz_sq
    simp only [z, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, one_mul] at him
    linarith [Real.sqrt_pos.2 (by linarith : 0 < -x)]
  · intro hx z hz
    have hre := congrArg Complex.re hz
    have him := congrArg Complex.im hz
    simp only [sq, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im] at hre him
    have hmul : z.re = 0 ∨ z.im = 0 := by
      have : z.re * z.im = 0 := by linarith
      exact mul_eq_zero.1 this
    rcases hmul with h0 | h0
    · rw [h0] at hre; nlinarith
    · exact h0

private lemma exists_sq_eq_ofReal_im_pos {x : ℝ} (hx : x < 0) :
    ∃ z : ℂ, 0 < z.im ∧ z ^ 2 = (x : ℂ) := by
  refine ⟨Complex.I * (Real.sqrt (-x) : ℂ), ?_, ?_⟩
  · simp [Real.sqrt_pos.2 (by linarith : 0 < -x)]
  · have hsq : (Real.sqrt (-x) : ℂ) ^ 2 = ((-x : ℝ) : ℂ) := by
      exact_mod_cast Real.sq_sqrt (by linarith)
    calc (Complex.I * (Real.sqrt (-x) : ℂ)) ^ 2
        = (Complex.I ^ 2) * (Real.sqrt (-x) : ℂ) ^ 2 := by ring
      _ = (-1) * ((-x : ℝ) : ℂ) := by rw [Complex.I_sq, hsq]
      _ = (x : ℂ) := by push_cast; ring

private lemma arnold_tongue_disc_nonneg_iff (ω₀ h γ : ℝ) :
    0 ≤ ω₀ ^ 2 + γ ^ 2 / 4 - Real.sqrt (ω₀ ^ 2 * (γ ^ 2 + h ^ 2 * ω₀ ^ 2 / 4)) ↔
      2 * |h| * ω₀ ^ 2 ≤ |γ ^ 2 - 4 * ω₀ ^ 2| := by
  set C : ℝ := ω₀ ^ 2 + γ ^ 2 / 4
  set R : ℝ := Real.sqrt (ω₀ ^ 2 * (γ ^ 2 + h ^ 2 * ω₀ ^ 2 / 4))
  have hC : 0 < C ∨ C = 0 := by
    simpa [eq_comm] using lt_or_eq_of_le (by positivity : 0 ≤ C)
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  have hR_sq : R ^ 2 = ω₀ ^ 2 * (γ ^ 2 + h ^ 2 * ω₀ ^ 2 / 4) := Real.sq_sqrt (by positivity)
  have h1 : 0 ≤ C - R ↔ R ^ 2 ≤ C ^ 2 := by
    rw [sub_nonneg]
    rcases hC with hC_pos | hC_zero
    · constructor <;> intro hle <;> nlinarith
    · rw [hC_zero]; constructor <;> intro hle <;> nlinarith
  have h2 : R ^ 2 ≤ C ^ 2 ↔ (2 * |h| * ω₀ ^ 2) ^ 2 ≤ |γ ^ 2 - 4 * ω₀ ^ 2| ^ 2 := by
    rw [hR_sq, sq_abs]
    have habs_h : (2 * |h| * ω₀ ^ 2) ^ 2 = (2 * h * ω₀ ^ 2) ^ 2 := by
      calc (2 * |h| * ω₀ ^ 2) ^ 2 = 4 * |h| ^ 2 * ω₀ ^ 4 := by ring
        _ = 4 * h ^ 2 * ω₀ ^ 4 := by rw [sq_abs]
        _ = (2 * h * ω₀ ^ 2) ^ 2 := by ring
    rw [habs_h]
    dsimp only [C]
    constructor <;> intro hle <;> nlinarith
  have h3 :
      (2 * |h| * ω₀ ^ 2) ^ 2 ≤ |γ ^ 2 - 4 * ω₀ ^ 2| ^ 2 ↔
        2 * |h| * ω₀ ^ 2 ≤ |γ ^ 2 - 4 * ω₀ ^ 2| := by
    have ha : 0 ≤ 2 * |h| * ω₀ ^ 2 := by positivity
    have hb : 0 ≤ |γ ^ 2 - 4 * ω₀ ^ 2| := abs_nonneg _
    constructor
    · intro hsq; nlinarith
    · intro hle; nlinarith
  exact h1.trans (h2.trans h3)

/-- **Exact Arnold tongue stability characterization for Eq. (27):** for `ω₀ > 0`, every root `μ`
of `(simplifiedMatrix2 ω₀ h γ μ).det = 0` is purely real (`μ.im = 0`) if and only if
`2 * |h| * ω₀² ≤ |γ² - 4 * ω₀²|`. -/
theorem simplifiedMatrix2_all_roots_real_iff {ω₀ : ℝ} (hω₀ : 0 < ω₀) (h γ : ℝ) :
    (∀ μ : ℂ, (simplifiedMatrix2 ω₀ h γ μ).det = 0 → μ.im = 0) ↔
      2 * |h| * ω₀ ^ 2 ≤ |γ ^ 2 - 4 * ω₀ ^ 2| := by
  have _ := hω₀
  rw [← arnold_tongue_disc_nonneg_iff ω₀ h γ, ← sq_eq_ofReal_im_eq_zero_iff]
  constructor
  · intro hall z hz
    have hdet : (simplifiedMatrix2 ω₀ h γ (z + (γ : ℂ) / 2)).det = 0 := by
      rw [det_simplifiedMatrix2_eq_zero_iff]
      right
      simpa only [add_sub_cancel_right] using hz
    simpa using hall (z + (γ : ℂ) / 2) hdet
  · intro hbranch μ hdet
    rw [det_simplifiedMatrix2_eq_zero_iff] at hdet
    have him_eq : μ.im = (μ - (γ : ℂ) / 2).im := by simp
    rw [him_eq]
    rcases hdet with hplus | hminus
    · refine (sq_eq_ofReal_im_eq_zero_iff.2 ?_) (μ - (γ : ℂ) / 2) hplus
      have : 0 ≤ Real.sqrt (ω₀ ^ 2 * (γ ^ 2 + h ^ 2 * ω₀ ^ 2 / 4)) := Real.sqrt_nonneg _
      positivity
    · exact hbranch (μ - (γ : ℂ) / 2) hminus

/-- **Explicit unstable root inside the Arnold tongue of Eq. (27):** whenever
`|γ² - 4 * ω₀²| < 2 * |h| * ω₀²`, there exists a root `μ` of `(simplifiedMatrix2 ω₀ h γ μ).det = 0`
with `0 < μ.im`. -/
theorem exists_unstable_root_simplifiedMatrix2_of_lt {ω₀ h γ : ℝ}
    (hlt : |γ ^ 2 - 4 * ω₀ ^ 2| < 2 * |h| * ω₀ ^ 2) :
    ∃ μ : ℂ, 0 < μ.im ∧ (simplifiedMatrix2 ω₀ h γ μ).det = 0 := by
  have hx : ω₀ ^ 2 + γ ^ 2 / 4 - Real.sqrt (ω₀ ^ 2 * (γ ^ 2 + h ^ 2 * ω₀ ^ 2 / 4)) < 0 := by
    rw [← not_le, arnold_tongue_disc_nonneg_iff ω₀ h γ]; linarith
  obtain ⟨z, hzim, hzsq⟩ := exists_sq_eq_ofReal_im_pos hx
  refine ⟨z + (γ : ℂ) / 2, by simpa using hzim, ?_⟩
  rw [det_simplifiedMatrix2_eq_zero_iff]
  right; simpa only [add_sub_cancel_right] using hzsq

/-- **Section 5.1 stability prediction of Eq. (27) on `|γ| ≤ 1`, `h ∈ [0, 1]` at `ω₀ = 1`:**
every root `μ` of `(simplifiedMatrix2 1 h γ μ).det = 0` has `μ.im = 0`. -/
theorem simplifiedMatrix2_roots_real_on_unit_box {h γ : ℝ} (hh : h ∈ Set.Icc 0 1)
    (hγ : γ ∈ Set.Icc (-1) 1) {μ : ℂ} (hdet : (simplifiedMatrix2 1 h γ μ).det = 0) :
    μ.im = 0 := by
  refine (simplifiedMatrix2_all_roots_real_iff zero_lt_one h γ).2 ?_ μ hdet
  have hh_abs : |h| ≤ 1 := abs_le.2 ⟨by linarith [hh.1], hh.2⟩
  have hγ_sq : γ ^ 2 ≤ 1 := by nlinarith [hγ.1, hγ.2]
  have habs : |γ ^ 2 - 4 * 1 ^ 2| = 4 - γ ^ 2 := by
    rw [abs_of_nonpos (by linarith)]
    ring
  rw [habs]
  nlinarith

/-- **Section 5.1 instability witness for Eq. (25) inside `|γ| ≤ 1`, `h ∈ [0, 1]`:**
at `(ω₀, g, r, γ, h) = (1, 0, 1, 1, 1)`, the three-mode dispersion matrix
`dispersionMatrix6 (fun s ↦ directDispersionDiag 1 0 1 s 1) 1 1` admits a root `μ` with
`0 < μ.im`. -/
theorem exists_unstable_root_dispersionMatrix6_in_unit_box :
    ∃ μ : ℂ, 0 < μ.im ∧
      (dispersionMatrix6 (fun s ↦ directDispersionDiag 1 0 1 s 1) 1 1 μ).det = 0 := by
  let P : ℝ → ℝ := fun u ↦
    ((1 / 4 + u) ^ 2 + 4 * u) * (5 / 4 + u) - 1 / 2 * (1 / 4 + u)
  have hP_cont : Continuous P := by dsimp only [P]; fun_prop
  have hP0 : P 0 < 0 := by dsimp only [P]; norm_num
  have hP1 : 0 < P 1 := by dsimp only [P]; norm_num
  have h0_mem : (0 : ℝ) ∈ Set.Icc (P 0) (P 1) := ⟨hP0.le, hP1.le⟩
  obtain ⟨u, hu_mem, hPu⟩ :=
    intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1) hP_cont.continuousOn h0_mem
  have hu_pos : 0 < u := by
    rcases eq_or_lt_of_le hu_mem.1 with rfl | hpos
    · linarith
    · exact hpos
  let α : ℝ := Real.sqrt u
  have hα_pos : 0 < α := Real.sqrt_pos.2 hu_pos
  have hα_sq : α ^ 2 = u := Real.sq_sqrt hu_pos.le
  have hα_sq_c : (α : ℂ) ^ 2 = (u : ℂ) := by exact_mod_cast hα_sq
  let μ : ℂ := (1 / 2 : ℂ) + Complex.I * (α : ℂ)
  refine ⟨μ, by simp [μ, hα_pos], ?_⟩
  rw [det_dispersionMatrix6, mul_eq_zero]
  left
  rw [det_tridiagScalar3]
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have hd_shift (n : ℤ) :
      directDispersionDiag 1 0 1 1 1 n μ =
        (5 / 4 : ℂ) - ((n : ℂ) - Complex.I * (α : ℂ)) ^ 2 := by
    simp only [directDispersionDiag, Complex.ofReal_one, one_pow, Complex.ofReal_zero, zero_add,
      one_mul, mul_one]
    dsimp only [μ]
    linear_combination ((n : ℂ) - 1 / 2 - Complex.I * (α : ℂ)) * hI2
  have hdm1 : directDispersionDiag 1 0 1 1 1 (-1) μ =
      (((1 / 4 + u : ℝ) : ℂ) - Complex.I * ((2 * α : ℝ) : ℂ)) := by
    rw [hd_shift (-1)]
    push_cast
    linear_combination -(α : ℂ) ^ 2 * hI2 + hα_sq_c
  have hd0 : directDispersionDiag 1 0 1 1 1 0 μ = (((5 / 4 + u : ℝ) : ℂ)) := by
    rw [hd_shift 0]
    push_cast
    linear_combination -(α : ℂ) ^ 2 * hI2 + hα_sq_c
  have hdp1 : directDispersionDiag 1 0 1 1 1 1 μ =
      (((1 / 4 + u : ℝ) : ℂ) + Complex.I * ((2 * α : ℝ) : ℂ)) := by
    rw [hd_shift 1]
    push_cast
    linear_combination -(α : ℂ) ^ 2 * hI2 + hα_sq_c
  have hPu_c : (P u : ℂ) = 0 := by exact_mod_cast hPu
  rw [hdm1, hd0, hdp1]
  simp only [Complex.ofReal_one, one_pow, mul_one]
  dsimp only [P] at hPu_c
  push_cast at hPu_c ⊢
  calc (((1 : ℂ) / 4 + (u : ℂ)) - Complex.I * (2 * (α : ℂ))) * ((5 : ℂ) / 4 + (u : ℂ)) *
          (((1 : ℂ) / 4 + (u : ℂ)) + Complex.I * (2 * (α : ℂ))) -
        ((1 : ℂ) / 2) ^ 2 *
          (((1 : ℂ) / 4 + (u : ℂ)) - Complex.I * (2 * (α : ℂ)) +
            (((1 : ℂ) / 4 + (u : ℂ)) + Complex.I * (2 * (α : ℂ))))
      = (((1 : ℂ) / 4 + (u : ℂ)) ^ 2 - Complex.I ^ 2 * (2 * (α : ℂ)) ^ 2) *
          ((5 : ℂ) / 4 + (u : ℂ)) - (1 : ℂ) / 2 * ((1 : ℂ) / 4 + (u : ℂ)) := by ring
    _ = (((1 : ℂ) / 4 + (u : ℂ)) ^ 2 + 4 * (u : ℂ)) * ((5 : ℂ) / 4 + (u : ℂ)) -
          (1 : ℂ) / 2 * ((1 : ℂ) / 4 + (u : ℂ)) := by
        rw [hI2]
        linear_combination (5 + 4 * (u : ℂ)) * hα_sq_c
    _ = 0 := hPu_c

/-- **Section 5.1 un-conservativeness of the simplified dispersion relation (Eq. (27)) relative to
the three-mode dispersion relation (Eq. (25)):** for `ω₀ = 1`, every `h ∈ [0, 1]`, and every
`γ ∈ [-1, 1]`, every root `μ` of Eq. (27) satisfies `μ.im = 0` (predicted stability), whereas at
`(ω₀, g, r, γ, h) = (1, 0, 1, 1, 1)` (inside `|γ| ≤ 1` and `h ∈ [0, 1]`), Eq. (25) admits a root
`μ` with `0 < μ.im` (instability). -/
theorem simplifiedMatrix2_unconservative_vs_dispersionMatrix6 :
    (∀ (h γ : ℝ) (μ : ℂ), h ∈ Set.Icc 0 1 → γ ∈ Set.Icc (-1) 1 →
      (simplifiedMatrix2 1 h γ μ).det = 0 → μ.im = 0) ∧
    ∃ μ : ℂ, 0 < μ.im ∧
      (dispersionMatrix6 (fun s ↦ directDispersionDiag 1 0 1 s 1) 1 1 μ).det = 0 :=
  ⟨fun _ _ _ hh hγ hdet ↦ simplifiedMatrix2_roots_real_on_unit_box hh hγ hdet,
   exists_unstable_root_dispersionMatrix6_in_unit_box⟩

end SimplifiedDispersionAndResults

end Papers.arxiv_2110_12021

end
