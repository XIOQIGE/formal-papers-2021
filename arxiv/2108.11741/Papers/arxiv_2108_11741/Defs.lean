module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yong Zhang, Fei Xu, Fengquan Li, "The
   singularities for a periodic transport equation", arXiv:2108.11741,
   https://arxiv.org/abs/2108.11741. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Sobolev.CircleHilbert.IntervalParseval
public import PaperLib.Analysis.Sobolev.CircleHilbert.PrincipalValue

/-!
# Definitions for the Periodic Nonlocal Transport Equation with Fractional Dissipation

This module defines the general periodic transport family `\eqref{e11}`, its four
`(a, b) ∈ {0, 1}^2` specializations including `\eqref{e12}` and `\eqref{e13}`, local-in-time `H³`
solutions, odd sine-series initial data, real odd mode amplitudes, and concrete `H³` initial-data
witnesses (including general Remark 2.5 decay exponents `r ≥ 5`) for the periodic transport equation

`u_t - (H u)_x u_x + κ Λ^α u = 0` on `AddCircle (2 * π)` (`[-\pi, \pi]` with periodic boundary
conditions), where `κ ≥ 0` and `0 < α ≤ 1`.

## Main declarations

* `Papers.arxiv_2108_11741.generalTransportRHS`,
  `Papers.arxiv_2108_11741.generalTransportRHS_zero_zero`,
  `Papers.arxiv_2108_11741.generalTransportRHS_one_zero`,
  `Papers.arxiv_2108_11741.generalTransportRHS_zero_one`,
  `Papers.arxiv_2108_11741.generalTransportRHS_one_one`: the general family
  `(H^a ∂_x^b u) u_x - κ Λ^α u` (`\eqref{e11}`, `a, b ∈ {0, 1}`, `0 < α ≤ 2`) and its four
  specializations.
* `Papers.arxiv_2108_11741.nonlocalTransportRHS`: the nonlinear and fractional-dissipation
  right-hand side `(H u)_x u_x - κ Λ^α u` mapping `CircleSobolev 3 ℂ` to `CircleSobolev 2 ℂ`, plus
  its real-scalar homogeneity `Papers.arxiv_2108_11741.nonlocalTransportRHS_real_smul`.
* `Papers.arxiv_2108_11741.IsLocalH3Solution`: predicate stating that `u : ℝ → CircleSobolev 3 ℂ`
  is a continuous `H³` solution on `[0, T)` with initial datum `φ` whose `H²` time derivative
  equals `nonlocalTransportRHS κ α hα hα1 (u t)`.
* `Papers.arxiv_2108_11741.IsOddSineData`,
  `Papers.arxiv_2108_11741.IsOddSineData.real_smul`: predicate characterizing real, odd `H³`
  initial data `φ(x) = ∑_{n=1}^∞ A_n sin(n x)` with Fourier coefficients `φ_n = -i A_n / 2` for
  `n ≥ 1`, and its closure under real scalar multiplication.
* `Papers.arxiv_2108_11741.modeAmp`: real odd Fourier amplitude `w_n(t) = Re(i u_n(t))`.
* `Papers.arxiv_2108_11741.oddSineProfile`,
  `Papers.arxiv_2108_11741.exampleOddSineData`,
  `Papers.arxiv_2108_11741.exampleOddSineDataR`: explicit constructions of `H³` odd sine-series
  initial data and the algebraic-decay profiles `A_n = (2 δ + 1) / n^5` and `(2 δ + 1) / n^r`
  (`r ≥ 5`).

## Source correspondence

* `main.tex`:
  - `\eqref{e11}` (lines 84–104): `Papers.arxiv_2108_11741.generalTransportRHS`,
    `Papers.arxiv_2108_11741.generalTransportRHS_zero_zero`,
    `Papers.arxiv_2108_11741.generalTransportRHS_one_zero`,
    `Papers.arxiv_2108_11741.generalTransportRHS_zero_one`,
    `Papers.arxiv_2108_11741.generalTransportRHS_one_one`.
  - `\eqref{e13}` (lines 118–124): `Papers.arxiv_2108_11741.nonlocalTransportRHS`,
    `Papers.arxiv_2108_11741.nonlocalTransportRHS_real_smul`,
    `Papers.arxiv_2108_11741.IsLocalH3Solution`.
  - `\eqref{e24}`, `\eqref{e25}` (lines 166–172): `Papers.arxiv_2108_11741.IsOddSineData`,
    `Papers.arxiv_2108_11741.IsOddSineData.real_smul`,
    `Papers.arxiv_2108_11741.oddSineProfile`.
  - Remark 2.5 (line 199): `Papers.arxiv_2108_11741.exampleOddSineData`,
    `Papers.arxiv_2108_11741.exampleOddSineDataR`.
  - Section 3 (`w_n(t) = i u_n(t)`, line 294): `Papers.arxiv_2108_11741.modeAmp`.

## Formalization Notes

* Remark 2.5 (line 199) exhibits `A_n = (2 δ + 1) / n^5` (and exponents `r ≥ 5`) as `H³` initial
  data for Theorems 2.2–2.4. While `exampleOddSineData δ` and `exampleOddSineDataR hr δ` confirm
  that `IsOddSineData A φ` and `A_n ≥ 2 δ / n^r` are jointly satisfiable in `CircleSobolev 3 ℂ`,
  no local-in-time `H³` solution exists under `A_n ≥ 2 δ / n^r` (`δ > 0`) when `0 ≤ κ < δ`
  (`0 < α ≤ 1`) or when `κ ≥ 0` and `0 < α < 1`; see
  `Papers.arxiv_2108_11741.InviscidBlowUp` and `Papers.arxiv_2108_11741.ViscousBlowUp`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Topology Real
open TauCeti TauCeti.CircleSobolev
open scoped TauCeti.CircleSobolev

namespace Papers.arxiv_2108_11741

open scoped Papers.arxiv_2108_11741

/-- Scoped `Fact (1 / 2 < (2 : ℝ))` instance so `CircleSobolev 2 ℂ` carries its Banach algebra
multiplication when `Papers.arxiv_2108_11741` is opened scoped. -/
scoped instance instFactHalfLtTwo : Fact ((1 / 2 : ℝ) < 2) := ⟨by norm_num⟩

/-- Scoped `Fact (0 < 2 * Real.pi)` instance for `AddCircle (2 * π)` operations inside
`Papers.arxiv_2108_11741`. -/
scoped instance instFactTwoPiPos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-- Spatial derivative power `∂_x^b` (`b ∈ {0, 1}`) from `CircleSobolev 3 ℂ` to
`CircleSobolev 2 ℂ`. -/
def derivPow23 (b : Fin 2) : CircleSobolev 3 ℂ →L[ℂ] CircleSobolev 2 ℂ :=
  match b with
  | 0 => inclusion (by norm_num : (2 : ℝ) ≤ 3)
  | 1 => derivative (2 * π) (by norm_num : (2 : ℝ) + 1 ≤ 3)

/-- Hilbert transform power `H^a` (`a ∈ {0, 1}`) on `CircleSobolev 2 ℂ`. -/
def hilbertPow2 (a : Fin 2) : CircleSobolev 2 ℂ →L[ℂ] CircleSobolev 2 ℂ :=
  match a with
  | 0 => ContinuousLinearMap.id ℂ (CircleSobolev 2 ℂ)
  | 1 => hilbertTransform

/-- Right-hand side `(H^a ∂_x^b u) u_x - κ Λ^α u` of the general periodic transport family
`\eqref{e11}` (`a, b ∈ {0, 1}`, `κ ≥ 0`, `0 < α ≤ 2`), mapping `CircleSobolev 3 ℂ` into
`CircleSobolev 1 ℂ`. -/
def generalTransportRHS (a b : Fin 2) (κ α : ℝ) (hα : 0 < α) (hα2 : α ≤ 2)
    (u : CircleSobolev 3 ℂ) : CircleSobolev 1 ℂ :=
  inclusion (by norm_num : (1 : ℝ) ≤ 2)
      (hilbertPow2 a (derivPow23 b u) *
        derivative (2 * π) (by norm_num : (2 : ℝ) + 1 ≤ 3) u) -
    (κ : ℂ) • fracLaplacian (2 * π) hα (by linarith : (1 : ℝ) + α ≤ 3) u

/-- Unfolding formula for `generalTransportRHS`. -/
theorem generalTransportRHS_def (a b : Fin 2) (κ α : ℝ) (hα : 0 < α) (hα2 : α ≤ 2)
    (u : CircleSobolev 3 ℂ) :
    generalTransportRHS a b κ α hα hα2 u =
      inclusion (by norm_num : (1 : ℝ) ≤ 2)
          (hilbertPow2 a (derivPow23 b u) *
            derivative (2 * π) (by norm_num : (2 : ℝ) + 1 ≤ 3) u) -
        (κ : ℂ) • fracLaplacian (2 * π) hα (by linarith : (1 : ℝ) + α ≤ 3) u :=
  (rfl)

/-- Case `a = 0, b = 0` of `\eqref{e11}` (lines 101–102): classical fractal Burgers equation
`u_t - u u_x + κ Λ^α u = 0`. -/
theorem generalTransportRHS_zero_zero (κ α : ℝ) (hα : 0 < α) (hα2 : α ≤ 2)
    (u : CircleSobolev 3 ℂ) :
    generalTransportRHS 0 0 κ α hα hα2 u =
      inclusion (by norm_num : (1 : ℝ) ≤ 2)
          (inclusion (by norm_num : (2 : ℝ) ≤ 3) u *
            derivative (2 * π) (by norm_num : (2 : ℝ) + 1 ≤ 3) u) -
        (κ : ℂ) • fracLaplacian (2 * π) hα (by linarith : (1 : ℝ) + α ≤ 3) u :=
  (rfl)

/-- Case `a = 1, b = 0` of `\eqref{e11}` (lines 103–104): Córdoba--Córdoba--Fontelos nonlocal
transport equation `u_t - (H u) u_x + κ Λ^α u = 0`. -/
theorem generalTransportRHS_one_zero (κ α : ℝ) (hα : 0 < α) (hα2 : α ≤ 2)
    (u : CircleSobolev 3 ℂ) :
    generalTransportRHS 1 0 κ α hα hα2 u =
      inclusion (by norm_num : (1 : ℝ) ≤ 2)
          (hilbertTransform (inclusion (by norm_num : (2 : ℝ) ≤ 3) u) *
            derivative (2 * π) (by norm_num : (2 : ℝ) + 1 ≤ 3) u) -
        (κ : ℂ) • fracLaplacian (2 * π) hα (by linarith : (1 : ℝ) + α ≤ 3) u :=
  (rfl)

/-- Case `a = 0, b = 1` of `\eqref{e11}` (`\eqref{e12}`, lines 105–116): potential Burgers
equation `u_t - u_x^2 + κ Λ^α u = 0`. -/
theorem generalTransportRHS_zero_one (κ α : ℝ) (hα : 0 < α) (hα2 : α ≤ 2)
    (u : CircleSobolev 3 ℂ) :
    generalTransportRHS 0 1 κ α hα hα2 u =
      inclusion (by norm_num : (1 : ℝ) ≤ 2)
          (derivative (2 * π) (by norm_num : (2 : ℝ) + 1 ≤ 3) u *
            derivative (2 * π) (by norm_num : (2 : ℝ) + 1 ≤ 3) u) -
        (κ : ℂ) • fracLaplacian (2 * π) hα (by linarith : (1 : ℝ) + α ≤ 3) u :=
  (rfl)

/-- The right-hand side `(H u)_x u_x - κ Λ^α u` of the periodic nonlocal transport equation
`u_t - (H u)_x u_x + κ Λ^α u = 0` on `AddCircle (2 * π)`, mapping `u ∈ H³` into `H²`. -/
def nonlocalTransportRHS (κ α : ℝ) (hα : 0 < α) (hα1 : α ≤ 1)
    (u : CircleSobolev 3 ℂ) : CircleSobolev 2 ℂ :=
  derivative (2 * π) (by norm_num : (2 : ℝ) + 1 ≤ 3) (hilbertTransform u) *
      derivative (2 * π) (by norm_num : (2 : ℝ) + 1 ≤ 3) u -
    (κ : ℂ) • fracLaplacian (2 * π) hα (by linarith : (2 : ℝ) + α ≤ 3) u

/-- Unfolding formula for `nonlocalTransportRHS`. -/
theorem nonlocalTransportRHS_def (κ α : ℝ) (hα : 0 < α) (hα1 : α ≤ 1)
    (u : CircleSobolev 3 ℂ) :
    nonlocalTransportRHS κ α hα hα1 u =
      derivative (2 * π) (by norm_num : (2 : ℝ) + 1 ≤ 3) (hilbertTransform u) *
          derivative (2 * π) (by norm_num : (2 : ℝ) + 1 ≤ 3) u -
        (κ : ℂ) • fracLaplacian (2 * π) hα (by linarith : (2 : ℝ) + α ≤ 3) u :=
  (rfl)

/-- Case `a = 1, b = 1` of `\eqref{e11}` (`\eqref{e13}`, lines 118–124): `generalTransportRHS 1 1`
coincides with `nonlocalTransportRHS` composed with the `H² → H¹` Sobolev inclusion. -/
theorem generalTransportRHS_one_one (κ α : ℝ) (hα : 0 < α) (hα1 : α ≤ 1)
    (u : CircleSobolev 3 ℂ) :
    generalTransportRHS 1 1 κ α hα (by linarith) u =
      inclusion (by norm_num : (1 : ℝ) ≤ 2) (nonlocalTransportRHS κ α hα hα1 u) := by
  ext k
  simp [generalTransportRHS_def, nonlocalTransportRHS_def, hilbertPow2, derivPow23,
    derivative_hilbertTransform]

/-- The zero Fourier coefficient of `nonlocalTransportRHS` always vanishes. -/
@[simp]
theorem coeff_nonlocalTransportRHS_zero (κ α : ℝ) (hα : 0 < α) (hα1 : α ≤ 1)
    (u : CircleSobolev 3 ℂ) :
    (nonlocalTransportRHS κ α hα hα1 u).coeff 0 = 0 := by
  rw [nonlocalTransportRHS_def, coeff_sub, coeff_smul, Pi.sub_apply, Pi.smul_apply,
    coeff_derivative_hilbertTransform_mul_derivative_zero _ 2,
    coeff_fracLaplacian_zero _ hα]
  simp

/-- For `n : ℕ`, the `n`-th Fourier coefficient of `nonlocalTransportRHS κ α hα hα1 u` equals
`i ∑_{l=1}^{n-1} l u_l (n - l) u_{n - l} - κ n^α u_n`. -/
theorem coeff_nonlocalTransportRHS_natCast (κ α : ℝ) (hα : 0 < α) (hα1 : α ≤ 1)
    (u : CircleSobolev 3 ℂ) (n : ℕ) :
    (nonlocalTransportRHS κ α hα hα1 u).coeff n =
      Complex.I * ∑ l ∈ Finset.Ico 1 n,
          (l : ℂ) * u.coeff l * ((n - l : ℕ) : ℂ) * u.coeff (n - l : ℕ) -
        (κ : ℂ) * (((n : ℝ) ^ α : ℝ) : ℂ) * u.coeff n := by
  rw [nonlocalTransportRHS_def, coeff_sub, coeff_smul, Pi.sub_apply, Pi.smul_apply,
    coeff_derivative_hilbertTransform_mul_derivative_two_pi_natCast 2 _ u n,
    coeff_fracLaplacian_two_pi]
  have hcast : (((n : ℤ) : ℝ)) = (n : ℝ) := Int.cast_natCast n
  rw [hcast, abs_of_nonneg (Nat.cast_nonneg n), smul_eq_mul]
  ring

/-- For `-n` (`n : ℕ`), the `(-n)`-th Fourier coefficient of `nonlocalTransportRHS κ α hα hα1 u`
equals `-i ∑_{l=1}^{n-1} l u_{-l} (n - l) u_{-(n - l)} - κ n^α u_{-n}`. -/
theorem coeff_nonlocalTransportRHS_neg_natCast (κ α : ℝ) (hα : 0 < α) (hα1 : α ≤ 1)
    (u : CircleSobolev 3 ℂ) (n : ℕ) :
    (nonlocalTransportRHS κ α hα hα1 u).coeff (-(n : ℤ)) =
      -Complex.I * ∑ l ∈ Finset.Ico 1 n,
          (l : ℂ) * u.coeff (-(l : ℤ)) * ((n - l : ℕ) : ℂ) *
            u.coeff (-((n - l : ℕ) : ℤ)) -
        (κ : ℂ) * (((n : ℝ) ^ α : ℝ) : ℂ) * u.coeff (-(n : ℤ)) := by
  rw [nonlocalTransportRHS_def, coeff_sub, coeff_smul, Pi.sub_apply, Pi.smul_apply,
    coeff_derivative_hilbertTransform_mul_derivative_two_pi_neg_natCast 2 _ u n,
    coeff_fracLaplacian_two_pi]
  simp [smul_eq_mul]
  ring

/-- Quadratic-linear scaling of `nonlocalTransportRHS` under nonzero real scalar multiplication
`c • u`: `nonlocalTransportRHS κ α hα hα1 (c • u) =`
`(c ^ 2) • nonlocalTransportRHS (κ / c) α hα hα1 u`. -/
theorem nonlocalTransportRHS_real_smul {κ α c : ℝ} (hc : c ≠ 0) (hα : 0 < α) (hα1 : α ≤ 1)
    (u : CircleSobolev 3 ℂ) :
    nonlocalTransportRHS κ α hα hα1 (c • u) =
      (c ^ 2) • nonlocalTransportRHS (κ / c) α hα hα1 u := by
  ext k
  rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
  · simp only [coeff_real_smul, Pi.smul_apply, Complex.real_smul,
      coeff_nonlocalTransportRHS_natCast, Complex.ofReal_pow, Complex.ofReal_div, mul_sub,
      Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun l _ ↦ ?_
      ring
    · have hcC : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hc
      field_simp [hcC]
  · rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · simp only [coeff_real_smul, Pi.smul_apply, Complex.real_smul,
        coeff_nonlocalTransportRHS_neg_natCast, Complex.ofReal_pow, Complex.ofReal_div,
        mul_sub, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun l _ ↦ ?_
        ring
      · have hcC : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hc
        field_simp [hcC]

/-- Local-in-time `H³` solution predicate on `[0, T)` for `u_t - (H u)_x u_x + κ Λ^α u = 0` with
initial condition `u(0) = φ`: `0 < T`, `u(0) = φ`, `u` is continuous into `H³` on `[0, T)`, and
`t ↦ ι_{2, 3}(u(t))` is differentiable within `[0, T)` into `H²` with derivative
`nonlocalTransportRHS κ α hα hα1 (u(t))` (hence `u ∈ C([0, T), H³) ∩ C¹([0, T), H²)`). -/
@[expose] def IsLocalH3Solution (κ α : ℝ) (hα : 0 < α) (hα1 : α ≤ 1)
    (φ : CircleSobolev 3 ℂ) (T : ℝ) (u : ℝ → CircleSobolev 3 ℂ) : Prop :=
  0 < T ∧
    u 0 = φ ∧
    ContinuousOn u (Set.Ico 0 T) ∧
    ∀ t ∈ Set.Ico 0 T,
      HasDerivWithinAt (fun s ↦ inclusion (by norm_num : (2 : ℝ) ≤ 3) (u s))
        (nonlocalTransportRHS κ α hα hα1 (u t)) (Set.Ico 0 T) t

/-- Unfolding lemma for `IsLocalH3Solution`. -/
theorem isLocalH3Solution_iff (κ α : ℝ) (hα : 0 < α) (hα1 : α ≤ 1)
    (φ : CircleSobolev 3 ℂ) (T : ℝ) (u : ℝ → CircleSobolev 3 ℂ) :
    IsLocalH3Solution κ α hα hα1 φ T u ↔
      0 < T ∧
        u 0 = φ ∧
        ContinuousOn u (Set.Ico 0 T) ∧
        ∀ t ∈ Set.Ico 0 T,
          HasDerivWithinAt (fun s ↦ inclusion (by norm_num : (2 : ℝ) ≤ 3) (u s))
            (nonlocalTransportRHS κ α hα hα1 (u t)) (Set.Ico 0 T) t :=
  (Iff.rfl)

/-- Odd sine-series initial data `φ(x) = ∑_{n=1}^∞ A_n sin(n x)` in `H³(AddCircle (2 * π); ℂ)`:
`φ` is a real, odd profile whose `n`-th complex Fourier coefficient (`n ≥ 1`) equals
`-i A_n / 2`. -/
@[expose] def IsOddSineData (A : ℕ → ℝ) (φ : CircleSobolev 3 ℂ) : Prop :=
  IsRealProfile φ ∧ IsOddProfile φ ∧
    ∀ n : ℕ, 1 ≤ n → φ.coeff n = -Complex.I * ((A n : ℂ) / 2)

/-- Unfolding lemma for `IsOddSineData`. -/
theorem isOddSineData_iff (A : ℕ → ℝ) (φ : CircleSobolev 3 ℂ) :
    IsOddSineData A φ ↔
      IsRealProfile φ ∧ IsOddProfile φ ∧
        ∀ n : ℕ, 1 ≤ n → φ.coeff n = -Complex.I * ((A n : ℂ) / 2) :=
  (Iff.rfl)

/-- For `IsOddSineData A φ`, the zero Fourier coefficient of `φ` vanishes. -/
theorem IsOddSineData.coeff_zero {A : ℕ → ℝ} {φ : CircleSobolev 3 ℂ} (hφ : IsOddSineData A φ) :
    φ.coeff 0 = 0 :=
  hφ.2.1.coeff_zero

/-- For `IsOddSineData A φ` and `n ≥ 1`, `φ.coeff (-n) = i A_n / 2`. -/
theorem IsOddSineData.coeff_neg_natCast {A : ℕ → ℝ} {φ : CircleSobolev 3 ℂ}
    (hφ : IsOddSineData A φ) {n : ℕ} (hn : 1 ≤ n) :
    φ.coeff (-(n : ℤ)) = Complex.I * ((A n : ℂ) / 2) := by
  rw [(isOddProfile_iff φ).1 hφ.2.1 n, hφ.2.2 n hn]
  ring

/-- Real scalar multiplication preserves `IsOddSineData`, scaling the sine-series amplitudes
by `c`. -/
theorem IsOddSineData.real_smul {A : ℕ → ℝ} {φ : CircleSobolev 3 ℂ}
    (hφ : IsOddSineData A φ) (c : ℝ) :
    IsOddSineData (fun n ↦ c * A n) (c • φ) := by
  refine ⟨(isRealProfile_iff _).2 fun k ↦ ?_, (isOddProfile_iff _).2 fun k ↦ ?_, fun n hn ↦ ?_⟩
  · simp only [coeff_real_smul, Pi.smul_apply, Complex.real_smul, map_mul, Complex.conj_ofReal,
      (isRealProfile_iff φ).1 hφ.1 k]
  · simp only [coeff_real_smul, Pi.smul_apply, Complex.real_smul, (isOddProfile_iff φ).1 hφ.2.1 k]
    ring
  · simp only [coeff_real_smul, Pi.smul_apply, Complex.real_smul, hφ.2.2 n hn, Complex.ofReal_mul]
    ring

/-- The continuous `2π`-periodic representative of `IsOddSineData A φ` has the pointwise sine-series
expansion `φ(x) = ∑' n : ℕ, A n * sin (n * x)` (with `n = 0` term zero). -/
theorem IsOddSineData.toContinuousMap_eq_tsum_sin {A : ℕ → ℝ} {φ : CircleSobolev 3 ℂ}
    (hφ : IsOddSineData A φ) (x : ℝ) :
    toContinuousMap (2 * π) (by norm_num : (1 / 2 : ℝ) < 3) φ (x : AddCircle (2 * π)) =
      ∑' n : ℕ, ((A n * Real.sin ((n : ℕ) * x) : ℝ) : ℂ) := by
  rw [toContinuousMap_two_pi_eq_tsum_sin_of_isOddProfile
    (by norm_num : (1 / 2 : ℝ) < 3) hφ.2.1 x]
  refine tsum_congr fun n ↦ ?_
  rcases n with _ | m
  · simp
  · have hn : 1 ≤ m + 1 := Nat.succ_le_succ (Nat.zero_le m)
    rw [hφ.2.2 (m + 1) hn]
    have hmul : (2 : ℂ) * Complex.I * (-Complex.I * ((A (m + 1) : ℂ) / 2)) =
        (A (m + 1) : ℂ) := by
      calc (2 : ℂ) * Complex.I * (-Complex.I * ((A (m + 1) : ℂ) / 2))
          = (-(Complex.I * Complex.I)) * (A (m + 1) : ℂ) := by ring
        _ = (A (m + 1) : ℂ) := by simp
    rw [hmul]
    norm_cast

/-- The real odd Fourier amplitude `w_n(t) = Re(i u_n(t))` (`n : ℕ`) of
`u : ℝ → CircleSobolev 3 ℂ`. -/
@[expose] def modeAmp (u : ℝ → CircleSobolev 3 ℂ) (n : ℕ) (t : ℝ) : ℝ :=
  (Complex.I * (u t).coeff n).re

/-- Unfolding formula for `modeAmp`. -/
theorem modeAmp_def (u : ℝ → CircleSobolev 3 ℂ) (n : ℕ) (t : ℝ) :
    modeAmp u n t = (Complex.I * (u t).coeff n).re :=
  (rfl)

/-- At `t = 0`, an `H³` solution with `IsOddSineData A φ` has `modeAmp u n 0 = A n / 2` for
`n ≥ 1`. -/
theorem modeAmp_zero_of_isOddSineData {κ α : ℝ} {hα : 0 < α} {hα1 : α ≤ 1}
    {A : ℕ → ℝ} {φ : CircleSobolev 3 ℂ} {T : ℝ} {u : ℝ → CircleSobolev 3 ℂ}
    (hu : IsLocalH3Solution κ α hα hα1 φ T u) (hφ : IsOddSineData A φ)
    {n : ℕ} (hn : 1 ≤ n) :
    modeAmp u n 0 = A n / 2 := by
  rw [modeAmp_def, hu.2.1, hφ.2.2 n hn]
  have hprod : Complex.I * (-Complex.I * ((A n : ℂ) / 2)) = ((A n / 2 : ℝ) : ℂ) := by
    calc Complex.I * (-Complex.I * ((A n : ℂ) / 2))
        = (-(Complex.I * Complex.I)) * ((A n : ℂ) / 2) := by ring
      _ = ((A n / 2 : ℝ) : ℂ) := by simp
  rw [hprod, ofReal_re]

/-- Fourier coefficient sequence `k ↦ -i A_k / 2` for `k > 0`, `i A_{-k} / 2` for `k < 0`, `0` at
`k = 0`. -/
def oddSineCoeff (A : ℕ → ℝ) (k : ℤ) : ℂ :=
  if 0 < k then -Complex.I * ((A k.natAbs : ℂ) / 2)
  else if k < 0 then Complex.I * ((A k.natAbs : ℂ) / 2)
  else 0

private lemma norm_oddSineCoeff_of_ne_zero (A : ℕ → ℝ) {k : ℤ} (hk : k ≠ 0) :
    ‖oddSineCoeff A k‖ = |A k.natAbs| / 2 := by
  unfold oddSineCoeff
  split_ifs with h1 h2
  · simp [Complex.norm_real]
  · simp [Complex.norm_real]
  · omega

private lemma weight_three_mul_norm_oddSineCoeff_sq (A : ℕ → ℝ) {k : ℤ} (hk : k ≠ 0) :
    (weight 3 k * ‖oddSineCoeff A k‖) ^ 2 =
      (1 / 4 : ℝ) * ((1 + (k.natAbs : ℝ)) ^ 3 * |A k.natAbs|) ^ 2 := by
  have habs : |(k : ℝ)| = (k.natAbs : ℝ) := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  rw [norm_oddSineCoeff_of_ne_zero A hk, weight_def, habs]
  norm_cast
  ring

/-- Construct an explicit element of `CircleSobolev 3 ℂ` representing `∑_{n=1}^∞ A_n sin(n x)`
whenever `∑_{n=1}^∞ ((1 + n)^3 |A_n|)^2 < ∞`. -/
def oddSineProfile (A : ℕ → ℝ)
    (hA : Summable fun n : ℕ ↦ ((1 + (n : ℝ)) ^ 3 * |A n|) ^ 2) :
    CircleSobolev 3 ℂ where
  coeff := oddSineCoeff A
  memℓp_weight_smul_coeff := by
    rw [memℓp_weight_smul_iff]
    have hshift : Summable fun n : ℕ ↦
        (1 / 4 : ℝ) * ((1 + ((n + 1 : ℕ) : ℝ)) ^ 3 * |A (n + 1)|) ^ 2 :=
      ((summable_nat_add_iff 1).2 hA).mul_left (1 / 4)
    rw [summable_int_iff_summable_nat_and_neg]
    refine ⟨?_, ?_⟩
    · rw [← summable_nat_add_iff 1]
      refine hshift.congr fun n ↦ ?_
      have hne : ((n + 1 : ℕ) : ℤ) ≠ 0 := by positivity
      exact (weight_three_mul_norm_oddSineCoeff_sq A hne).symm
    · rw [← summable_nat_add_iff 1]
      refine hshift.congr fun n ↦ ?_
      have hne : -((n + 1 : ℕ) : ℤ) ≠ 0 := by omega
      have heq := (weight_three_mul_norm_oddSineCoeff_sq A hne).symm
      rw [Int.natAbs_neg, Int.natAbs_natCast] at heq
      exact heq

/-- `oddSineProfile A hA` satisfies `IsOddSineData A`. -/
theorem isOddSineData_oddSineProfile (A : ℕ → ℝ)
    (hA : Summable fun n : ℕ ↦ ((1 + (n : ℝ)) ^ 3 * |A n|) ^ 2) :
    IsOddSineData A (oddSineProfile A hA) := by
  refine ⟨(isRealProfile_iff _).2 fun k ↦ ?_, (isOddProfile_iff _).2 fun k ↦ ?_, fun n hn ↦ ?_⟩
  · change oddSineCoeff A (-k) = star (oddSineCoeff A k)
    unfold oddSineCoeff
    simp only [Int.natAbs_neg]
    split_ifs <;> simp at * <;> omega
  · change oddSineCoeff A (-k) = -oddSineCoeff A k
    unfold oddSineCoeff
    simp only [Int.natAbs_neg]
    split_ifs <;> simp at * <;> omega
  · change oddSineCoeff A n = -Complex.I * ((A n : ℂ) / 2)
    unfold oddSineCoeff
    split_ifs <;> simp at * <;> omega

/-- Summability of `((1 + n)^3 |A_n|)^2` for `A_n = (2 δ + 1) / n^5` (`n ≥ 1`), proving that the
algebraic-decay odd sine series lies in `H³(AddCircle (2 * π); ℂ)`. -/
theorem summable_exampleOddSineCoeff (δ : ℝ) :
    Summable fun n : ℕ ↦ ((1 + (n : ℝ)) ^ 3 * |(2 * δ + 1) / ((n : ℝ) ^ 5)|) ^ 2 := by
  rw [← summable_nat_add_iff 1]
  have hp : Summable fun n : ℕ ↦ (64 * (2 * δ + 1) ^ 2) * (((n + 1 : ℕ) : ℝ) ^ (-4 : ℝ)) := by
    have h4 : Summable fun n : ℕ ↦ ((n : ℝ) ^ (-4 : ℝ)) :=
      Real.summable_nat_rpow.2 (by norm_num)
    exact ((summable_nat_add_iff 1).2 h4).mul_left (64 * (2 * δ + 1) ^ 2)
  refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun n ↦ ?_) hp
  have hn1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
  have hn0 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := lt_of_lt_of_le zero_lt_one hn1
  have h1n : 1 + ((n + 1 : ℕ) : ℝ) ≤ 2 * ((n + 1 : ℕ) : ℝ) := by linarith
  have hpow3 : (1 + ((n + 1 : ℕ) : ℝ)) ^ 3 ≤ 8 * ((n + 1 : ℕ) : ℝ) ^ 3 := by
    calc (1 + ((n + 1 : ℕ) : ℝ)) ^ 3 ≤ (2 * ((n + 1 : ℕ) : ℝ)) ^ 3 := by gcongr
      _ = 8 * ((n + 1 : ℕ) : ℝ) ^ 3 := by ring
  have habs : |(2 * δ + 1) / (((n + 1 : ℕ) : ℝ) ^ 5)| =
      |2 * δ + 1| / ((n + 1 : ℕ) : ℝ) ^ 5 := by
    rw [abs_div, abs_of_pos (pow_pos hn0 5)]
  rw [habs]
  have hterm : ((1 + ((n + 1 : ℕ) : ℝ)) ^ 3 * (|2 * δ + 1| / ((n + 1 : ℕ) : ℝ) ^ 5)) ^ 2 ≤
      64 * (2 * δ + 1) ^ 2 * (((n + 1 : ℕ) : ℝ) ^ (-4 : ℝ)) := by
    have hinner : (1 + ((n + 1 : ℕ) : ℝ)) ^ 3 * (|2 * δ + 1| / ((n + 1 : ℕ) : ℝ) ^ 5) ≤
        8 * |2 * δ + 1| / ((n + 1 : ℕ) : ℝ) ^ 2 := by
      calc (1 + ((n + 1 : ℕ) : ℝ)) ^ 3 * (|2 * δ + 1| / ((n + 1 : ℕ) : ℝ) ^ 5)
          ≤ (8 * ((n + 1 : ℕ) : ℝ) ^ 3) * (|2 * δ + 1| / ((n + 1 : ℕ) : ℝ) ^ 5) := by gcongr
        _ = 8 * |2 * δ + 1| / ((n + 1 : ℕ) : ℝ) ^ 2 := by field_simp [hn0.ne']
    have hsq : ((1 + ((n + 1 : ℕ) : ℝ)) ^ 3 * (|2 * δ + 1| / ((n + 1 : ℕ) : ℝ) ^ 5)) ^ 2 ≤
        (8 * |2 * δ + 1| / ((n + 1 : ℕ) : ℝ) ^ 2) ^ 2 := by gcongr
    have hrpow : (((n + 1 : ℕ) : ℝ) ^ (-4 : ℝ)) = (((n + 1 : ℕ) : ℝ) ^ 4)⁻¹ := by
      rw [show (-4 : ℝ) = -((4 : ℕ) : ℝ) by norm_num, Real.rpow_neg hn0.le, Real.rpow_natCast]
    rw [hrpow]
    calc ((1 + ((n + 1 : ℕ) : ℝ)) ^ 3 * (|2 * δ + 1| / ((n + 1 : ℕ) : ℝ) ^ 5)) ^ 2
        ≤ (8 * |2 * δ + 1| / ((n + 1 : ℕ) : ℝ) ^ 2) ^ 2 := hsq
      _ = 64 * (2 * δ + 1) ^ 2 * (((n + 1 : ℕ) : ℝ) ^ 4)⁻¹ := by
          rw [div_pow, mul_pow, sq_abs]
          field_simp [hn0.ne']
          ring
  exact hterm

/-- Concrete `H³` odd sine-series profile `φ(x) = ∑_{n=1}^∞ ((2 δ + 1) / n^5) sin(n x)`,
jointly satisfying `IsOddSineData A φ` and `A n ≥ 2 δ / n^5` for all `n ≥ 1`. -/
def exampleOddSineData (δ : ℝ) : CircleSobolev 3 ℂ :=
  oddSineProfile (fun n : ℕ ↦ (2 * δ + 1) / ((n : ℝ) ^ 5)) (summable_exampleOddSineCoeff δ)

/-- `exampleOddSineData δ` satisfies `IsOddSineData` and the algebraic lower bound
`A n ≥ 2 δ / n^5` for all `n ≥ 1`, confirming joint satisfiability in `CircleSobolev 3 ℂ` of the
initial-data hypotheses (whereas local-in-time `H³` solutions from such algebraic-tail data fail
to exist for `0 ≤ κ < δ` with `0 < α ≤ 1` and for all `κ ≥ 0` with `0 < α < 1`). -/
theorem isOddSineData_exampleOddSineData (δ : ℝ) :
    IsOddSineData (fun n : ℕ ↦ (2 * δ + 1) / ((n : ℝ) ^ 5)) (exampleOddSineData δ) ∧
      ∀ n : ℕ, 1 ≤ n → 2 * δ / ((n : ℝ) ^ 5) ≤ (2 * δ + 1) / ((n : ℝ) ^ 5) := by
  refine ⟨isOddSineData_oddSineProfile _ (summable_exampleOddSineCoeff δ), fun n hn ↦ ?_⟩
  have hn0 : (0 : ℝ) < ((n : ℝ) ^ 5) :=
    pow_pos (by exact_mod_cast Nat.pos_of_ne_zero (by omega)) 5
  exact div_le_div_of_nonneg_right (by linarith) hn0.le

/-- Summability of `((1 + n)^3 |A_n|)^2` for algebraic decay `A_n = (2 δ + 1) / n^r`
(`5 ≤ r`). -/
theorem summable_exampleOddSineCoeffR {r : ℝ} (hr : 5 ≤ r) (δ : ℝ) :
    Summable fun n : ℕ ↦ ((1 + (n : ℝ)) ^ 3 * |(2 * δ + 1) / ((n : ℝ) ^ r)|) ^ 2 := by
  rw [← summable_nat_add_iff 1]
  refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun n ↦ ?_)
    ((summable_nat_add_iff 1).2 (summable_exampleOddSineCoeff δ))
  have hn1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
  have hn0 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := lt_of_lt_of_le zero_lt_one hn1
  have hpow5 : (((n + 1 : ℕ) : ℝ) ^ 5) ≤ ((n + 1 : ℕ) : ℝ) ^ r := by
    calc (((n + 1 : ℕ) : ℝ) ^ 5) = ((n + 1 : ℕ) : ℝ) ^ (5 : ℝ) :=
          (Real.rpow_natCast _ 5).symm
      _ ≤ ((n + 1 : ℕ) : ℝ) ^ r := Real.rpow_le_rpow_of_exponent_le hn1 hr
  have hr_pos : 0 < ((n + 1 : ℕ) : ℝ) ^ r := Real.rpow_pos_of_pos hn0 r
  have habs_le : |(2 * δ + 1) / (((n + 1 : ℕ) : ℝ) ^ r)| ≤
      |(2 * δ + 1) / (((n + 1 : ℕ) : ℝ) ^ 5)| := by
    rw [abs_div, abs_div, abs_of_pos hr_pos, abs_of_pos (pow_pos hn0 5)]
    exact div_le_div_of_nonneg_left (abs_nonneg _) (pow_pos hn0 5) hpow5
  gcongr

/-- General `H³` odd sine-series profile `φ(x) = ∑_{n=1}^∞ ((2 δ + 1) / n^r) sin(n x)` for any
real exponent `r ≥ 5`. -/
def exampleOddSineDataR {r : ℝ} (hr : 5 ≤ r) (δ : ℝ) : CircleSobolev 3 ℂ :=
  oddSineProfile (fun n : ℕ ↦ (2 * δ + 1) / ((n : ℝ) ^ r)) (summable_exampleOddSineCoeffR hr δ)

/-- `exampleOddSineDataR hr δ` satisfies `IsOddSineData` and `2 δ / n^r ≤ (2 δ + 1) / n^r` for all
`n ≥ 1`, confirming joint satisfiability in `CircleSobolev 3 ℂ` of the algebraic-decay initial-data
hypotheses for `r ≥ 5`. -/
theorem isOddSineData_exampleOddSineDataR {r : ℝ} (hr : 5 ≤ r) (δ : ℝ) :
    IsOddSineData (fun n : ℕ ↦ (2 * δ + 1) / ((n : ℝ) ^ r)) (exampleOddSineDataR hr δ) ∧
      ∀ n : ℕ, 1 ≤ n → 2 * δ / ((n : ℝ) ^ r) ≤ (2 * δ + 1) / ((n : ℝ) ^ r) := by
  refine ⟨isOddSineData_oddSineProfile _ (summable_exampleOddSineCoeffR hr δ), fun n hn ↦ ?_⟩
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (by omega)
  exact div_le_div_of_nonneg_right (by linarith) (Real.rpow_pos_of_pos hn0 r).le

end Papers.arxiv_2108_11741
