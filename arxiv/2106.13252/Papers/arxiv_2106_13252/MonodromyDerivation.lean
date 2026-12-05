module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert F. Penna, "Einstein–Rosen waves and
   the Geroch group", arXiv:2106.13252 (arXiv:2106.13252v1), https://arxiv.org/abs/2106.13252,
   DOI: https://doi.org/10.1063/5.0061929. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2106_13252.DiagonalMonodromy
public import Papers.arxiv_2106_13252.SpectralPDERecovery

import PaperLib.Analysis.SpecialFunctions.JacobiAnger

/-!
# Laurent Splitting and Cauchy Residue Derivation for Einstein–Rosen Waves

This module formalizes the core Section 3 Laurent-series calculation of Robert F. Penna's
*Einstein–Rosen waves and the Geroch group* (`arXiv:2106.13252v1`), deriving the three-way
spectral splitting and Breitenlohner–Maison loop-cocycle series directly from
`einsteinRosenMonodromy k τ = cos(k τ)`. All results hold under standard Lean axioms.

1. **Spectral-parameter substitution**: substitutes `τ = (ρ / 2)(ζ + ζ⁻¹) - t` (`spectralParam`)
   into `cos(k τ)` (`cos_mul_spectralParam_eq`).
2. **Bessel generating function and Laurent expansion on `ℂ \ {0}`**: evaluates
   `exp(± i (k ρ / 2)(ζ + ζ⁻¹))` via `Complex.hasSum_besselJ_mul_zpow` at `λ = ± i ζ`, defines
   `einsteinRosenLaurentCoeff`, proves reflection evenness `einsteinRosenLaurentCoeff_neg`,
   establishes `hasLaurentSeriesOnAnnulus_einsteinRosenMonodromy`, and identifies
   `einsteinRosenLaurentCoeff` with `spectralLaurentCoeff`.
3. **Three-way Laurent split `m = m_+ + m_0 + m_-` and zero-mode recovery of `ψ`**: defines
   `erPlus`, `erZero`, and `erMinus`, proves
   `einsteinRosenMonodromy_eq_erPlus_add_erZero_add_erMinus`, recovers `ψ_k(t, ρ) = m_0`
   (`erZero_eq_psi`, `erZero_eq_spectralRecoveredPsi`), and derives explicit `n ≥ 1` series
   (`hasSum_erPlus`, `hasSum_erMinus`, `hasSum_deriv_erPlus`).
4. **Four-double-sum product and Breitenlohner–Maison loop-cocycle residue**: expands
   `m_- ∂_ζ m_+` into four double sums (`erMinus_mul_deriv_erPlus_eq_four_mul_tsums`,
   `erMinus_mul_deriv_erPlus_eq_four_sums`) and evaluates `2 Res_{ζ = 0}(m_- ∂_ζ m_+)` into three
   quadratic Bessel series (`hasSum_two_mul_annularResidue_er_gseries`,
   `two_mul_annularResidue_er_eq_gseries`).

## Main declarations

In `namespace Papers.arxiv_2106_13252`:

* `cos_mul_spectralParam_eq`, `einsteinRosenMonodromy_spectralParam_eq`, `cos_spectralParam_eq`,
  `hasSum_cexp_I_mul_half_add_inv`, `hasSum_cexp_neg_I_mul_half_add_inv`,
  `einsteinRosenLaurentCoeff`, `einsteinRosenLaurentCoeff_neg`,
  `hasLaurentSeriesOnAnnulus_einsteinRosenMonodromy`,
  `einsteinRosenLaurentCoeff_eq_spectralLaurentCoeff`.
* `erPlus`, `erZero`, `erMinus`, `einsteinRosenMonodromy_eq_erPlus_add_erZero_add_erMinus`,
  `erZero_eq_psi`, `erZero_eq_spectralRecoveredPsi`, `hasSum_erPlus`, `erPlus_eq_two_tsums`,
  `hasSum_erMinus`, `erMinus_eq_two_tsums`, `hasSum_deriv_erPlus`, `deriv_erPlus_eq_two_tsums`.
* `erMinus_mul_deriv_erPlus_eq_four_mul_tsums`, `erMinus_mul_deriv_erPlus_eq_four_sums`,
  `two_mul_annularResidue_er_eq_spectralRecoveredGamma`,
  `hasSum_two_mul_annularResidue_er_gseries`, `two_mul_annularResidue_er_eq_gseries`.

## Source correspondence

* `einsteinrosen.tex` (`arXiv:2106.13252v1`):
  - Section 3 (`\eqref{eq:tau}`–`\eqref{eq:mzeta}`, lines 147–159): `cos_mul_spectralParam_eq`,
    `einsteinRosenMonodromy_spectralParam_eq`, `cos_spectralParam_eq`.
  - Section 3 (`\eqref{eq:mseries}`, lines 161–174): `hasSum_cexp_I_mul_half_add_inv`,
    `hasSum_cexp_neg_I_mul_half_add_inv`, `einsteinRosenLaurentCoeff`,
    `einsteinRosenLaurentCoeff_neg`, `hasLaurentSeriesOnAnnulus_einsteinRosenMonodromy`,
    `einsteinRosenLaurentCoeff_eq_spectralLaurentCoeff`.
  - Section 3 (lines 176–211): `erPlus`, `erZero`, `erMinus`,
    `einsteinRosenMonodromy_eq_erPlus_add_erZero_add_erMinus`, `erZero_eq_psi`,
    `erZero_eq_spectralRecoveredPsi`, `hasSum_erPlus`, `erPlus_eq_two_tsums`, `hasSum_erMinus`,
    `erMinus_eq_two_tsums`, `hasSum_deriv_erPlus`, `deriv_erPlus_eq_two_tsums`.
  - Section 3 (`\eqref{eq:res}`–`\eqref{eq:gseries}`, lines 201–226):
    `erMinus_mul_deriv_erPlus_eq_four_mul_tsums`, `erMinus_mul_deriv_erPlus_eq_four_sums`,
    `two_mul_annularResidue_er_eq_spectralRecoveredGamma`,
    `hasSum_two_mul_annularResidue_er_gseries`, `two_mul_annularResidue_er_eq_gseries`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2106_13252

open Set TauCeti
open scoped Topology

/-! ### 1. Spectral-Parameter Substitution and Exponential Factorization -/

/-- Substituting `τ = spectralParam t ρ ζ = (ρ / 2)(ζ + ζ⁻¹) - t` into `cos(k τ)` yields
`(1/2) e^{-i k t} e^{i (k ρ / 2)(ζ + ζ⁻¹)} + (1/2) e^{i k t} e^{-i (k ρ / 2)(ζ + ζ⁻¹)}`. -/
theorem cos_mul_spectralParam_eq (k t ρ : ℝ) (ζ : ℂ) :
    Complex.cos (k * spectralParam t ρ ζ) =
      (1 / 2 : ℂ) * Complex.exp (-Complex.I * (k * t)) *
          Complex.exp (Complex.I * (k * ρ / 2) * (ζ + ζ⁻¹)) +
        (1 / 2 : ℂ) * Complex.exp (Complex.I * (k * t)) *
          Complex.exp (-Complex.I * (k * ρ / 2) * (ζ + ζ⁻¹)) := by
  rw [spectralParam_def, Complex.cos]
  have h1 : ((k : ℂ) * ((ρ : ℂ) / 2 * (ζ + ζ⁻¹) - (t : ℂ))) * Complex.I =
      (-Complex.I * ((k : ℂ) * (t : ℂ))) +
        (Complex.I * ((k : ℂ) * (ρ : ℂ) / 2) * (ζ + ζ⁻¹)) := by ring
  have h2 : -((k : ℂ) * ((ρ : ℂ) / 2 * (ζ + ζ⁻¹) - (t : ℂ))) * Complex.I =
      (Complex.I * ((k : ℂ) * (t : ℂ))) +
        (-Complex.I * ((k : ℂ) * (ρ : ℂ) / 2) * (ζ + ζ⁻¹)) := by ring
  rw [h1, h2, Complex.exp_add, Complex.exp_add]
  ring

/-- Factored exponential form of `einsteinRosenMonodromy k (spectralParam t ρ ζ)`. -/
theorem einsteinRosenMonodromy_spectralParam_eq (k t ρ : ℝ) (ζ : ℂ) :
    einsteinRosenMonodromy k (spectralParam t ρ ζ) =
      (1 / 2 : ℂ) * Complex.exp (-Complex.I * (k * t)) *
          Complex.exp (Complex.I * (k * ρ / 2) * (ζ + ζ⁻¹)) +
        (1 / 2 : ℂ) * Complex.exp (Complex.I * (k * t)) *
          Complex.exp (-Complex.I * (k * ρ / 2) * (ζ + ζ⁻¹)) := by
  rw [einsteinRosenMonodromy_def]
  exact cos_mul_spectralParam_eq k t ρ ζ

/-- Unit-wave-number (`k = 1`) specialization of `cos_mul_spectralParam_eq`. -/
theorem cos_spectralParam_eq (t ρ : ℝ) (ζ : ℂ) :
    Complex.cos (spectralParam t ρ ζ) =
      (1 / 2 : ℂ) * Complex.exp (-Complex.I * t) *
          Complex.exp (Complex.I * (ρ / 2) * (ζ + ζ⁻¹)) +
        (1 / 2 : ℂ) * Complex.exp (Complex.I * t) *
          Complex.exp (-Complex.I * (ρ / 2) * (ζ + ζ⁻¹)) := by
  simpa using cos_mul_spectralParam_eq 1 t ρ ζ

/-! ### 2. Bessel Generating Function (`λ = ± i ζ`) and Full Laurent Series -/

/-- Laurent generating expansion `exp(i (z / 2)(ζ + ζ⁻¹)) = ∑_{n ∈ ℤ} i^n J_n(z) ζ^n` for `ζ ≠ 0`,
obtained from `Complex.hasSum_besselJ_mul_zpow` at `λ = i ζ`. -/
theorem hasSum_cexp_I_mul_half_add_inv (z : ℂ) {ζ : ℂ} (hζ : ζ ≠ 0) :
    HasSum (fun n : ℤ ↦ Complex.I ^ n * Complex.besselJ n z * ζ ^ n)
      (Complex.exp (Complex.I * (z / 2) * (ζ + ζ⁻¹))) := by
  have ht : Complex.I * ζ ≠ 0 := mul_ne_zero Complex.I_ne_zero hζ
  have h := Complex.hasSum_besselJ_mul_zpow z ht
  have hexp : z / 2 * (Complex.I * ζ - (Complex.I * ζ)⁻¹) =
      Complex.I * (z / 2) * (ζ + ζ⁻¹) := by
    rw [mul_inv, Complex.inv_I]
    ring
  rw [hexp] at h
  refine h.congr_fun fun n ↦ ?_
  rw [mul_zpow]
  ring

/-- Conjugate-sign Laurent generating expansion
`exp(-i (z / 2)(ζ + ζ⁻¹)) = ∑_{n ∈ ℤ} (-1)^n i^n J_n(z) ζ^n` for `ζ ≠ 0`, obtained from
`Complex.hasSum_besselJ_mul_zpow` at `λ = -i ζ`. -/
theorem hasSum_cexp_neg_I_mul_half_add_inv (z : ℂ) {ζ : ℂ} (hζ : ζ ≠ 0) :
    HasSum (fun n : ℤ ↦ (-1 : ℂ) ^ n * Complex.I ^ n * Complex.besselJ n z * ζ ^ n)
      (Complex.exp (-Complex.I * (z / 2) * (ζ + ζ⁻¹))) := by
  have ht : -Complex.I * ζ ≠ 0 := mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hζ
  have h := Complex.hasSum_besselJ_mul_zpow z ht
  have hexp : z / 2 * (-Complex.I * ζ - (-Complex.I * ζ)⁻¹) =
      -Complex.I * (z / 2) * (ζ + ζ⁻¹) := by
    rw [mul_inv, inv_neg, Complex.inv_I, neg_neg]
    ring
  rw [hexp] at h
  refine h.congr_fun fun n ↦ ?_
  rw [show -Complex.I * ζ = (-1 : ℂ) * Complex.I * ζ by ring, mul_zpow, mul_zpow]
  ring

/-- Explicit `n`-th Laurent coefficient (`n : ℤ`) of
`ζ ↦ einsteinRosenMonodromy k (spectralParam t ρ ζ)`:
`a_n(t, ρ) = ((1/2) e^{-i k t} + (1/2) e^{i k t} (-1)^n) i^n J_n(k ρ)`. -/
def einsteinRosenLaurentCoeff (k t ρ : ℝ) (n : ℤ) : ℂ :=
  ((1 / 2 : ℂ) * Complex.exp (-Complex.I * (k * t)) +
      (1 / 2 : ℂ) * Complex.exp (Complex.I * (k * t)) * (-1 : ℂ) ^ n) *
    Complex.I ^ n * Complex.besselJ n (k * ρ)

/-- Unfolding equation for `einsteinRosenLaurentCoeff`. -/
theorem einsteinRosenLaurentCoeff_def (k t ρ : ℝ) (n : ℤ) :
    einsteinRosenLaurentCoeff k t ρ n =
      ((1 / 2 : ℂ) * Complex.exp (-Complex.I * (k * t)) +
          (1 / 2 : ℂ) * Complex.exp (Complex.I * (k * t)) * (-1 : ℂ) ^ n) *
        Complex.I ^ n * Complex.besselJ n (k * ρ) := by
  rfl

/-- Evenness `a_{-n}(t, ρ) = a_n(t, ρ)` of `einsteinRosenLaurentCoeff` under `n ↦ -n`, proved via
`Complex.besselJ_neg_int` (`J_{-n}(z) = (-1)^n J_n(z)`) and `i^{-n} = (-1)^n i^n`. -/
@[simp] theorem einsteinRosenLaurentCoeff_neg (k t ρ : ℝ) (n : ℤ) :
    einsteinRosenLaurentCoeff k t ρ (-n) = einsteinRosenLaurentCoeff k t ρ n := by
  rw [einsteinRosenLaurentCoeff_def, einsteinRosenLaurentCoeff_def]
  have h1 : (-1 : ℂ) ^ (-n) = (-1 : ℂ) ^ n := by
    rw [zpow_neg, ← inv_zpow, show (-1 : ℂ)⁻¹ = -1 by norm_num]
  have hI : Complex.I ^ (-n) = (-1 : ℂ) ^ n * Complex.I ^ n := by
    rw [zpow_neg, ← inv_zpow, Complex.inv_I, show (-Complex.I : ℂ) = (-1 : ℂ) * Complex.I by ring,
      mul_zpow]
  have hb : Complex.besselJ ((-n : ℤ) : ℂ) (k * ρ) =
      (-1 : ℂ) ^ n * Complex.besselJ n (k * ρ) := by
    rw [Int.cast_neg]
    exact Complex.besselJ_neg_int n (k * ρ)
  have hsq : (-1 : ℂ) ^ n * (-1 : ℂ) ^ n = 1 := by
    rw [← mul_zpow]
    norm_num
  rw [h1, hI, hb]
  linear_combination
    (((1 / 2 : ℂ) * Complex.exp (-Complex.I * (k * t)) +
      (1 / 2 : ℂ) * Complex.exp (Complex.I * (k * t)) * (-1 : ℂ) ^ n) *
      Complex.I ^ n * Complex.besselJ n (k * ρ)) * hsq

/-- Convergent Laurent series expansion of `ζ ↦ einsteinRosenMonodromy k (spectralParam t ρ ζ)` on
the punctured complex plane `Metric.eball 0 ⊤ \ Metric.closedBall 0 0 = ℂ \ {0}`. -/
theorem hasLaurentSeriesOnAnnulus_einsteinRosenMonodromy (k t ρ : ℝ) :
    TauCeti.HasLaurentSeriesOnAnnulus
      (fun ζ ↦ einsteinRosenMonodromy k (spectralParam t ρ ζ))
      (einsteinRosenLaurentCoeff k t ρ) 0 0 ⊤ where
  r_nonneg := le_rfl
  r_lt := by simp
  hasSum {ζ} hζ := by
    have hζ0 : ζ ≠ 0 := by simpa using hζ.2
    have hpos := (hasSum_cexp_I_mul_half_add_inv ((k : ℂ) * (ρ : ℂ)) hζ0).mul_left
      ((1 / 2 : ℂ) * Complex.exp (-Complex.I * ((k : ℂ) * (t : ℂ))))
    have hneg := (hasSum_cexp_neg_I_mul_half_add_inv ((k : ℂ) * (ρ : ℂ)) hζ0).mul_left
      ((1 / 2 : ℂ) * Complex.exp (Complex.I * ((k : ℂ) * (t : ℂ))))
    rw [einsteinRosenMonodromy_spectralParam_eq]
    refine (hpos.add hneg).congr_fun fun n ↦ ?_
    rw [sub_zero, smul_eq_mul, einsteinRosenLaurentCoeff_def]
    ring

/-- Uniqueness identification of `einsteinRosenLaurentCoeff k t ρ n` with
`spectralLaurentCoeff (einsteinRosenMonodromy k) t ρ n`. -/
theorem einsteinRosenLaurentCoeff_eq_spectralLaurentCoeff (k t ρ : ℝ) (n : ℤ) :
    einsteinRosenLaurentCoeff k t ρ n =
      spectralLaurentCoeff (einsteinRosenMonodromy k) t ρ n :=
  congrFun ((hasLaurentSeriesOnAnnulus_einsteinRosenMonodromy k t ρ).coeff_unique
    (hasLaurentSeriesOnAnnulus_comp_spectralParam
      (differentiable_einsteinRosenMonodromy k) t ρ)) n

/-! ### 3. Three-Way Laurent Split `m_+ + m_0 + m_-` and Zero-Mode Recovery of `ψ` -/

/-- Strictly positive-degree Laurent part `m_+(t, ρ, ζ) = ∑_{n=1}^∞ a_n(t, ρ) ζ^n`. -/
def erPlus (k t ρ : ℝ) (ζ : ℂ) : ℂ :=
  Complex.laurentStrictPosPart (einsteinRosenLaurentCoeff k t ρ) 0 ζ

/-- Unfolding equation for `erPlus`. -/
theorem erPlus_def (k t ρ : ℝ) (ζ : ℂ) :
    erPlus k t ρ ζ = Complex.laurentStrictPosPart (einsteinRosenLaurentCoeff k t ρ) 0 ζ := by
  rfl

/-- Zero-degree Laurent term `m_0(t, ρ) = a_0(t, ρ)`. -/
def erZero (k t ρ : ℝ) : ℂ :=
  einsteinRosenLaurentCoeff k t ρ 0

/-- Unfolding equation for `erZero`. -/
theorem erZero_def (k t ρ : ℝ) : erZero k t ρ = einsteinRosenLaurentCoeff k t ρ 0 := by
  rfl

/-- Strictly negative-degree Laurent part `m_-(t, ρ, ζ) = ∑_{m=1}^∞ a_{-m}(t, ρ) ζ^{-m}`. -/
def erMinus (k t ρ : ℝ) (ζ : ℂ) : ℂ :=
  TauCeti.laurentNegPart (einsteinRosenLaurentCoeff k t ρ) 0 ζ

/-- Unfolding equation for `erMinus`. -/
theorem erMinus_def (k t ρ : ℝ) (ζ : ℂ) :
    erMinus k t ρ ζ = TauCeti.laurentNegPart (einsteinRosenLaurentCoeff k t ρ) 0 ζ := by
  rfl

/-- Three-way Laurent splitting `m_k(spectralParam t ρ ζ) = m_+ + m_0 + m_-` for `ζ ≠ 0`. -/
theorem einsteinRosenMonodromy_eq_erPlus_add_erZero_add_erMinus (k t ρ : ℝ) {ζ : ℂ} (hζ : ζ ≠ 0) :
    einsteinRosenMonodromy k (spectralParam t ρ ζ) =
      erPlus k t ρ ζ + erZero k t ρ + erMinus k t ρ ζ := by
  have hmem : ζ ∈ Metric.eball (0 : ℂ) ⊤ \ Metric.closedBall (0 : ℂ) 0 := by simp [hζ]
  rw [erPlus_def, erZero_def, erMinus_def]
  exact (hasLaurentSeriesOnAnnulus_einsteinRosenMonodromy k t ρ
    ).eq_laurentStrictPosPart_add_const_add_laurentNegPart hmem

/-- Zero-mode potential recovery `m_0(t, ρ) = ψ_k(t, ρ) = J_0(k ρ) cos(k t)`. -/
theorem erZero_eq_psi (k t ρ : ℝ) : erZero k t ρ = (einsteinRosenPsi k t ρ : ℂ) := by
  rw [erZero_def, einsteinRosenLaurentCoeff_def, einsteinRosenPsi_def]
  have hb0 : Complex.besselJ 0 ((k : ℂ) * (ρ : ℂ)) = (Real.besselJ 0 (k * ρ) : ℂ) := by
    rw [← Complex.ofReal_mul]
    simpa using (Real.ofReal_besselJ_intCast 0 (k * ρ)).symm
  have hcos : ((Real.cos (k * t) : ℝ) : ℂ) =
      (1 / 2 : ℂ) * Complex.exp (-Complex.I * ((k : ℂ) * (t : ℂ))) +
        (1 / 2 : ℂ) * Complex.exp (Complex.I * ((k : ℂ) * (t : ℂ))) := by
    rw [Complex.ofReal_cos, Complex.ofReal_mul, Complex.cos,
      show (k : ℂ) * (t : ℂ) * Complex.I = Complex.I * ((k : ℂ) * (t : ℂ)) by ring,
      show -((k : ℂ) * (t : ℂ)) * Complex.I = -Complex.I * ((k : ℂ) * (t : ℂ)) by ring]
    ring
  simp only [Int.cast_zero, zpow_zero, mul_one]
  rw [hb0, Complex.ofReal_mul, hcos]
  ring

/-- Identification of `erZero k t ρ` with `spectralRecoveredPsi (einsteinRosenMonodromy k) t ρ`. -/
theorem erZero_eq_spectralRecoveredPsi (k t ρ : ℝ) :
    erZero k t ρ = spectralRecoveredPsi (einsteinRosenMonodromy k) t ρ := by
  rw [erZero_def, spectralRecoveredPsi_def,
    einsteinRosenLaurentCoeff_eq_spectralLaurentCoeff]

private lemma summable_norm_besselJ_succ_pow (z w : ℂ) :
    Summable fun n : ℕ ↦ ‖Complex.besselJ (n + 1) z * w ^ (n + 1)‖ := by
  set R : ℝ := ‖z‖ / 2
  have hdom : Summable fun n : ℕ ↦ Real.exp (R ^ 2) * ((R * ‖w‖) ^ (n + 1) / (n + 1).factorial) :=
    ((summable_nat_add_iff 1).2 (Real.summable_pow_div_factorial (R * ‖w‖))).mul_left _
  refine .of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hdom
  have hb : ‖Complex.besselJ ((n : ℂ) + 1) z‖ ≤
      Real.exp (R ^ 2) * (R ^ (n + 1) / (n + 1).factorial) := by
    simpa [R, Nat.cast_add, Nat.cast_one] using Complex.norm_besselJ_natCast_le (n + 1) z
  rw [norm_mul, norm_pow]
  calc ‖Complex.besselJ ((n : ℂ) + 1) z‖ * ‖w‖ ^ (n + 1)
      ≤ (Real.exp (R ^ 2) * (R ^ (n + 1) / (n + 1).factorial)) * ‖w‖ ^ (n + 1) := by gcongr
    _ = Real.exp (R ^ 2) * ((R * ‖w‖) ^ (n + 1) / (n + 1).factorial) := by rw [mul_pow]; ring

private lemma summable_norm_succ_mul_besselJ_pow (z w : ℂ) :
    Summable fun n : ℕ ↦ ‖((n : ℂ) + 1) * Complex.besselJ (n + 1) z * w ^ n‖ := by
  set R : ℝ := ‖z‖ / 2
  set C : ℝ := Real.exp (R ^ 2) * R
  have hdom : Summable fun n : ℕ ↦ C * ((R * ‖w‖) ^ n / n.factorial) :=
    (Real.summable_pow_div_factorial (R * ‖w‖)).mul_left C
  refine .of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hdom
  have hb : ‖Complex.besselJ ((n : ℂ) + 1) z‖ ≤
      Real.exp (R ^ 2) * (R ^ (n + 1) / (n + 1).factorial) := by
    simpa [R, Nat.cast_add, Nat.cast_one] using Complex.norm_besselJ_natCast_le (n + 1) z
  have hfac : ((n + 1 : ℕ) : ℝ) / ((n + 1).factorial : ℝ) = (n.factorial : ℝ)⁻¹ := by
    rw [Nat.factorial_succ]; push_cast; field_simp
  rw [norm_mul, norm_mul, show ((n : ℂ) + 1) = ((n + 1 : ℕ) : ℂ) by push_cast; ring,
    Complex.norm_natCast, norm_pow]
  calc ((n + 1 : ℕ) : ℝ) * ‖Complex.besselJ (((n + 1 : ℕ) : ℂ)) z‖ * ‖w‖ ^ n
      ≤ ((n + 1 : ℕ) : ℝ) *
          (Real.exp (R ^ 2) * (R ^ (n + 1) / (n + 1).factorial)) * ‖w‖ ^ n := by
        have hb' : ‖Complex.besselJ (((n + 1 : ℕ) : ℂ)) z‖ ≤
            Real.exp (R ^ 2) * (R ^ (n + 1) / (n + 1).factorial) := by
          simpa [Nat.cast_add, Nat.cast_one] using hb
        gcongr
    _ = C * (((n + 1 : ℕ) : ℝ) / (n + 1).factorial) * (R ^ n * ‖w‖ ^ n) := by
        dsimp [C]; rw [pow_succ']; ring
    _ = C * ((R * ‖w‖) ^ n / n.factorial) := by rw [hfac, ← mul_pow]; ring

private lemma summable_norm_er_branch {c : ℕ → ℂ} (hc : ∀ n, ‖c n‖ = 1) (z w : ℂ) :
    Summable fun n : ℕ ↦ ‖c n * Complex.besselJ (n + 1) z * w ^ (n + 1)‖ :=
  (summable_norm_besselJ_succ_pow z w).congr fun n ↦ by
    simp only [norm_mul, hc n, one_mul]

private lemma summable_norm_er_deriv_branch {c : ℕ → ℂ} (hc : ∀ n, ‖c n‖ = 1) (z w : ℂ) :
    Summable fun n : ℕ ↦ ‖((n : ℂ) + 1) * c n * Complex.besselJ (n + 1) z * w ^ n‖ :=
  (summable_norm_succ_mul_besselJ_pow z w).congr fun n ↦ by
    simp only [norm_mul, hc n, mul_one]

/-- Explicit `n ≥ 1` (`n + 1`) series expansion of `erPlus k t ρ ζ` valid for every `ζ : ℂ`. -/
theorem hasSum_erPlus (k t ρ : ℝ) (ζ : ℂ) :
    HasSum (fun n : ℕ ↦
        (1 / 2 : ℂ) * Complex.exp (-Complex.I * (k * t)) *
            (Complex.I ^ (n + 1) * Complex.besselJ (n + 1) (k * ρ) * ζ ^ (n + 1)) +
          (1 / 2 : ℂ) * Complex.exp (Complex.I * (k * t)) *
            ((-1 : ℂ) ^ (n + 1) * Complex.I ^ (n + 1) *
              Complex.besselJ (n + 1) (k * ρ) * ζ ^ (n + 1)))
      (erPlus k t ρ ζ) := by
  have hs := (hasLaurentSeriesOnAnnulus_einsteinRosenMonodromy k t ρ).hasSum_laurentStrictPosPart
    (by simp : ζ ∈ Metric.eball (0 : ℂ) ⊤)
  rw [← erPlus_def] at hs
  refine hs.congr_fun fun n ↦ ?_
  rw [sub_zero, smul_eq_mul, einsteinRosenLaurentCoeff_def]
  have hcast : (((n : ℤ) + 1 : ℤ) : ℂ) = (n : ℂ) + 1 := by push_cast; ring
  have hexp : ((n : ℤ) + 1 : ℤ) = ((n + 1 : ℕ) : ℤ) := by omega
  rw [hcast, hexp, zpow_natCast, zpow_natCast]
  ring

/-- Decomposition of `erPlus k t ρ ζ` into its two `e^{∓ i k t}` Bessel power series. -/
theorem erPlus_eq_two_tsums (k t ρ : ℝ) (ζ : ℂ) :
    erPlus k t ρ ζ =
      (1 / 2 : ℂ) * Complex.exp (-Complex.I * (k * t)) *
          (∑' n : ℕ, Complex.I ^ (n + 1) * Complex.besselJ (n + 1) (k * ρ) * ζ ^ (n + 1)) +
        (1 / 2 : ℂ) * Complex.exp (Complex.I * (k * t)) *
          (∑' n : ℕ, (-1 : ℂ) ^ (n + 1) * Complex.I ^ (n + 1) *
            Complex.besselJ (n + 1) (k * ρ) * ζ ^ (n + 1)) := by
  have hs1 : Summable fun n : ℕ ↦
      Complex.I ^ (n + 1) * Complex.besselJ (n + 1) (k * ρ) * ζ ^ (n + 1) :=
    (summable_norm_er_branch (c := fun n ↦ Complex.I ^ (n + 1)) (fun _ ↦ by simp) (k * ρ) ζ).of_norm
  have hs2 : Summable fun n : ℕ ↦
      (-1 : ℂ) ^ (n + 1) * Complex.I ^ (n + 1) *
        Complex.besselJ (n + 1) (k * ρ) * ζ ^ (n + 1) :=
    (summable_norm_er_branch (c := fun n ↦ (-1 : ℂ) ^ (n + 1) * Complex.I ^ (n + 1))
      (fun _ ↦ by simp) (k * ρ) ζ).of_norm
  exact (hasSum_erPlus k t ρ ζ).unique
    ((hs1.hasSum.mul_left ((1 / 2 : ℂ) * Complex.exp (-Complex.I * (k * t)))).add
      (hs2.hasSum.mul_left ((1 / 2 : ℂ) * Complex.exp (Complex.I * (k * t)))))

/-- Explicit `m ≥ 1` (`m + 1`) series expansion of `erMinus k t ρ ζ` for `ζ ≠ 0`, reindexed using
`a_{-(m+1)} = a_{m+1}` (`J_{-(m+1)}(k ρ) = (-1)^{m+1} J_{m+1}(k ρ)`). -/
theorem hasSum_erMinus (k t ρ : ℝ) {ζ : ℂ} (hζ : ζ ≠ 0) :
    HasSum (fun m : ℕ ↦
        (1 / 2 : ℂ) * Complex.exp (-Complex.I * (k * t)) *
            (Complex.I ^ (m + 1) * Complex.besselJ (m + 1) (k * ρ) * ζ ^ (-((m : ℤ) + 1))) +
          (1 / 2 : ℂ) * Complex.exp (Complex.I * (k * t)) *
            ((-1 : ℂ) ^ (m + 1) * Complex.I ^ (m + 1) *
              Complex.besselJ (m + 1) (k * ρ) * ζ ^ (-((m : ℤ) + 1))))
      (erMinus k t ρ ζ) := by
  have hmem : ζ ∈ (Metric.closedBall (0 : ℂ) 0)ᶜ := by simp [hζ]
  have hs := (hasLaurentSeriesOnAnnulus_einsteinRosenMonodromy k t ρ).hasSum_laurentNegPart hmem
  rw [← erMinus_def] at hs
  refine hs.congr_fun fun m ↦ ?_
  rw [sub_zero, smul_eq_mul, einsteinRosenLaurentCoeff_neg, einsteinRosenLaurentCoeff_def]
  have hcast : (((m : ℤ) + 1 : ℤ) : ℂ) = (m : ℂ) + 1 := by push_cast; ring
  have hexp : ((m : ℤ) + 1 : ℤ) = ((m + 1 : ℕ) : ℤ) := by omega
  rw [hcast, hexp, zpow_natCast, zpow_natCast]
  ring

/-- Decomposition of `erMinus k t ρ ζ` (`ζ ≠ 0`) into its two `e^{∓ i k t}` negative-power series.
-/
theorem erMinus_eq_two_tsums (k t ρ : ℝ) {ζ : ℂ} (hζ : ζ ≠ 0) :
    erMinus k t ρ ζ =
      (1 / 2 : ℂ) * Complex.exp (-Complex.I * (k * t)) *
          (∑' m : ℕ, Complex.I ^ (m + 1) * Complex.besselJ (m + 1) (k * ρ) *
            ζ ^ (-((m : ℤ) + 1))) +
        (1 / 2 : ℂ) * Complex.exp (Complex.I * (k * t)) *
          (∑' m : ℕ, (-1 : ℂ) ^ (m + 1) * Complex.I ^ (m + 1) *
            Complex.besselJ (m + 1) (k * ρ) * ζ ^ (-((m : ℤ) + 1))) := by
  have hzpow : ∀ m : ℕ, ζ ^ (-((m : ℤ) + 1)) = (ζ⁻¹) ^ (m + 1) := fun m ↦ by
    rw [show -((m : ℤ) + 1) = -((m + 1 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast, inv_pow]
  have hs1 : Summable fun m : ℕ ↦
      Complex.I ^ (m + 1) * Complex.besselJ (m + 1) (k * ρ) * ζ ^ (-((m : ℤ) + 1)) :=
    (summable_norm_er_branch (c := fun m ↦ Complex.I ^ (m + 1)) (fun _ ↦ by simp)
      (k * ρ) ζ⁻¹).of_norm.congr fun m ↦ by rw [hzpow]
  have hs2 : Summable fun m : ℕ ↦
      (-1 : ℂ) ^ (m + 1) * Complex.I ^ (m + 1) *
        Complex.besselJ (m + 1) (k * ρ) * ζ ^ (-((m : ℤ) + 1)) :=
    (summable_norm_er_branch (c := fun m ↦ (-1 : ℂ) ^ (m + 1) * Complex.I ^ (m + 1))
      (fun _ ↦ by simp) (k * ρ) ζ⁻¹).of_norm.congr fun m ↦ by rw [hzpow]
  exact (hasSum_erMinus k t ρ hζ).unique
    ((hs1.hasSum.mul_left ((1 / 2 : ℂ) * Complex.exp (-Complex.I * (k * t)))).add
      (hs2.hasSum.mul_left ((1 / 2 : ℂ) * Complex.exp (Complex.I * (k * t)))))

/-- Term-by-term `n ≥ 1` (`n + 1`) series expansion of `deriv (erPlus k t ρ) ζ` for every `ζ : ℂ`.
-/
theorem hasSum_deriv_erPlus (k t ρ : ℝ) (ζ : ℂ) :
    HasSum (fun n : ℕ ↦
        (1 / 2 : ℂ) * Complex.exp (-Complex.I * (k * t)) *
            (((n : ℂ) + 1) * Complex.I ^ (n + 1) * Complex.besselJ (n + 1) (k * ρ) * ζ ^ n) +
          (1 / 2 : ℂ) * Complex.exp (Complex.I * (k * t)) *
            (((n : ℂ) + 1) * (-1 : ℂ) ^ (n + 1) * Complex.I ^ (n + 1) *
              Complex.besselJ (n + 1) (k * ρ) * ζ ^ n))
      (deriv (erPlus k t ρ) ζ) := by
  have hs := (hasLaurentSeriesOnAnnulus_einsteinRosenMonodromy k t ρ
    ).hasSum_deriv_laurentStrictPosPart (by simp : ζ ∈ Metric.eball (0 : ℂ) ⊤)
  have hfun : Complex.laurentStrictPosPart (einsteinRosenLaurentCoeff k t ρ) 0 = erPlus k t ρ :=
    funext fun w ↦ (erPlus_def k t ρ w).symm
  rw [hfun] at hs
  refine hs.congr_fun fun n ↦ ?_
  rw [sub_zero, smul_eq_mul, einsteinRosenLaurentCoeff_def]
  have hcast : (((n : ℤ) + 1 : ℤ) : ℂ) = (n : ℂ) + 1 := by push_cast; ring
  have hn_cast : ((n + 1 : ℕ) : ℂ) = (n : ℂ) + 1 := by push_cast; ring
  have hexp : ((n : ℤ) + 1 : ℤ) = ((n + 1 : ℕ) : ℤ) := by omega
  rw [hcast, hn_cast, hexp, zpow_natCast, zpow_natCast]
  ring

/-- Decomposition of `deriv (erPlus k t ρ) ζ` into its two `e^{∓ i k t}` differentiated Bessel
series. -/
theorem deriv_erPlus_eq_two_tsums (k t ρ : ℝ) (ζ : ℂ) :
    deriv (erPlus k t ρ) ζ =
      (1 / 2 : ℂ) * Complex.exp (-Complex.I * (k * t)) *
          (∑' n : ℕ, ((n : ℂ) + 1) * Complex.I ^ (n + 1) *
            Complex.besselJ (n + 1) (k * ρ) * ζ ^ n) +
        (1 / 2 : ℂ) * Complex.exp (Complex.I * (k * t)) *
          (∑' n : ℕ, ((n : ℂ) + 1) * (-1 : ℂ) ^ (n + 1) * Complex.I ^ (n + 1) *
            Complex.besselJ (n + 1) (k * ρ) * ζ ^ n) := by
  have hs1 : Summable fun n : ℕ ↦
      ((n : ℂ) + 1) * Complex.I ^ (n + 1) * Complex.besselJ (n + 1) (k * ρ) * ζ ^ n :=
    (summable_norm_er_deriv_branch (c := fun n ↦ Complex.I ^ (n + 1)) (fun _ ↦ by simp)
      (k * ρ) ζ).of_norm
  have hs2 : Summable fun n : ℕ ↦
      ((n : ℂ) + 1) * (-1 : ℂ) ^ (n + 1) * Complex.I ^ (n + 1) *
        Complex.besselJ (n + 1) (k * ρ) * ζ ^ n := by
    refine (summable_norm_er_deriv_branch
      (c := fun n ↦ (-1 : ℂ) ^ (n + 1) * Complex.I ^ (n + 1)) (fun _ ↦ by simp)
      (k * ρ) ζ).of_norm.congr fun n ↦ by ring
  exact (hasSum_deriv_erPlus k t ρ ζ).unique
    ((hs1.hasSum.mul_left ((1 / 2 : ℂ) * Complex.exp (-Complex.I * (k * t)))).add
      (hs2.hasSum.mul_left ((1 / 2 : ℂ) * Complex.exp (Complex.I * (k * t)))))

/-! ### 4. Four-Double-Sum Expansion, Cauchy Annular Residue, and the `γ`-Series -/

/-- Factored four-product expansion of `m_-(ζ) · ∂_ζ m_+(ζ)` for `ζ ≠ 0` into four products of
single `tsum`s with prefactors `(1/4) e^{-2 i k t}`, `1/4`, `1/4`, and `(1/4) e^{2 i k t}`. -/
theorem erMinus_mul_deriv_erPlus_eq_four_mul_tsums (k t ρ : ℝ) {ζ : ℂ} (hζ : ζ ≠ 0) :
    erMinus k t ρ ζ * deriv (erPlus k t ρ) ζ =
      (1 / 4 : ℂ) * Complex.exp (-2 * Complex.I * (k * t)) *
          ((∑' m : ℕ, Complex.I ^ (m + 1) * Complex.besselJ (m + 1) (k * ρ) *
            ζ ^ (-((m : ℤ) + 1))) *
          (∑' n : ℕ, ((n : ℂ) + 1) * Complex.I ^ (n + 1) *
            Complex.besselJ (n + 1) (k * ρ) * ζ ^ n)) +
        (1 / 4 : ℂ) *
          ((∑' m : ℕ, Complex.I ^ (m + 1) * Complex.besselJ (m + 1) (k * ρ) *
            ζ ^ (-((m : ℤ) + 1))) *
          (∑' n : ℕ, ((n : ℂ) + 1) * (-1 : ℂ) ^ (n + 1) * Complex.I ^ (n + 1) *
            Complex.besselJ (n + 1) (k * ρ) * ζ ^ n)) +
        (1 / 4 : ℂ) *
          ((∑' m : ℕ, (-1 : ℂ) ^ (m + 1) * Complex.I ^ (m + 1) *
            Complex.besselJ (m + 1) (k * ρ) * ζ ^ (-((m : ℤ) + 1))) *
          (∑' n : ℕ, ((n : ℂ) + 1) * Complex.I ^ (n + 1) *
            Complex.besselJ (n + 1) (k * ρ) * ζ ^ n)) +
        (1 / 4 : ℂ) * Complex.exp (2 * Complex.I * (k * t)) *
          ((∑' m : ℕ, (-1 : ℂ) ^ (m + 1) * Complex.I ^ (m + 1) *
            Complex.besselJ (m + 1) (k * ρ) * ζ ^ (-((m : ℤ) + 1))) *
          (∑' n : ℕ, ((n : ℂ) + 1) * (-1 : ℂ) ^ (n + 1) * Complex.I ^ (n + 1) *
            Complex.besselJ (n + 1) (k * ρ) * ζ ^ n)) := by
  rw [erMinus_eq_two_tsums k t ρ hζ, deriv_erPlus_eq_two_tsums k t ρ ζ]
  have hexp_neg : Complex.exp (-Complex.I * ((k : ℂ) * (t : ℂ))) *
      Complex.exp (-Complex.I * ((k : ℂ) * (t : ℂ))) =
      Complex.exp (-2 * Complex.I * ((k : ℂ) * (t : ℂ))) := by
    rw [← Complex.exp_add]; congr 1; ring
  have hexp_pos : Complex.exp (Complex.I * ((k : ℂ) * (t : ℂ))) *
      Complex.exp (Complex.I * ((k : ℂ) * (t : ℂ))) =
      Complex.exp (2 * Complex.I * ((k : ℂ) * (t : ℂ))) := by
    rw [← Complex.exp_add]; congr 1; ring
  have hexp_mid : Complex.exp (-Complex.I * ((k : ℂ) * (t : ℂ))) *
      Complex.exp (Complex.I * ((k : ℂ) * (t : ℂ))) = 1 := by
    rw [← Complex.exp_add]; simp
  set A₁ := ∑' m : ℕ, Complex.I ^ (m + 1) * Complex.besselJ (m + 1) (k * ρ) * ζ ^ (-((m : ℤ) + 1))
  set A₂ := ∑' m : ℕ, (-1 : ℂ) ^ (m + 1) * Complex.I ^ (m + 1) *
    Complex.besselJ (m + 1) (k * ρ) * ζ ^ (-((m : ℤ) + 1))
  set B₁ := ∑' n : ℕ, ((n : ℂ) + 1) * Complex.I ^ (n + 1) *
    Complex.besselJ (n + 1) (k * ρ) * ζ ^ n
  set B₂ := ∑' n : ℕ, ((n : ℂ) + 1) * (-1 : ℂ) ^ (n + 1) * Complex.I ^ (n + 1) *
    Complex.besselJ (n + 1) (k * ρ) * ζ ^ n
  linear_combination
    (1 / 4 : ℂ) * A₁ * B₁ * hexp_neg +
      (1 / 4 : ℂ) * (A₁ * B₂ + A₂ * B₁) * hexp_mid +
      (1 / 4 : ℂ) * A₂ * B₂ * hexp_pos

private lemma mul_tsum_er_branch {c₁ c₂ : ℕ → ℂ} {z ζ : ℂ}
    (hc₁ : ∀ m, ‖c₁ m‖ = 1) (hc₂ : ∀ n, ‖c₂ n‖ = 1) (hζ : ζ ≠ 0) :
    (∑' m : ℕ, c₁ m * Complex.besselJ (m + 1) z * ζ ^ (-((m : ℤ) + 1))) *
        (∑' n : ℕ, ((n : ℂ) + 1) * c₂ n * Complex.besselJ (n + 1) z * ζ ^ n) =
      ∑' m : ℕ, ∑' n : ℕ,
        ((n : ℂ) + 1) * c₁ m * c₂ n *
          Complex.besselJ (m + 1) z * Complex.besselJ (n + 1) z * ζ ^ ((n : ℤ) - m - 1) := by
  have hu : Summable fun m : ℕ ↦ ‖c₁ m * Complex.besselJ (m + 1) z * ζ ^ (-((m : ℤ) + 1))‖ :=
    (summable_norm_er_branch hc₁ z ζ⁻¹).congr fun m ↦ by
      rw [show -((m : ℤ) + 1) = -((m + 1 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast, inv_pow]
  have hv : Summable fun n : ℕ ↦
      ‖((n : ℂ) + 1) * c₂ n * Complex.besselJ (n + 1) z * ζ ^ n‖ :=
    summable_norm_er_deriv_branch hc₂ z ζ
  have hprod := summable_mul_of_summable_norm hu hv
  rw [← (hu.of_norm.hasSum.mul hv.of_norm.hasSum hprod).tsum_eq, hprod.tsum_prod]
  refine tsum_congr fun m ↦ tsum_congr fun n ↦ ?_
  rw [← zpow_natCast ζ n, show ((n : ℤ) - (m : ℤ) - 1) = (-((m : ℤ) + 1)) + (n : ℤ) by omega,
    zpow_add₀ hζ]
  ring

/-- Explicit four-term nested double `tsum` expansion of `erMinus k t ρ ζ * deriv (erPlus k t ρ) ζ`
for `ζ ≠ 0`, displaying the Laurent exponent `ζ ^ (n - m - 1)` whose `ζ⁻¹` residue selects `m = n`.
-/
theorem erMinus_mul_deriv_erPlus_eq_four_sums (k t ρ : ℝ) {ζ : ℂ} (hζ : ζ ≠ 0) :
    erMinus k t ρ ζ * deriv (erPlus k t ρ) ζ =
      (1 / 4 : ℂ) * Complex.exp (-2 * Complex.I * (k * t)) *
          (∑' m : ℕ, ∑' n : ℕ, ((n : ℂ) + 1) * Complex.I ^ (m + 1) * Complex.I ^ (n + 1) *
            Complex.besselJ (m + 1) (k * ρ) * Complex.besselJ (n + 1) (k * ρ) *
            ζ ^ ((n : ℤ) - m - 1)) +
        (1 / 4 : ℂ) *
          (∑' m : ℕ, ∑' n : ℕ, ((n : ℂ) + 1) * Complex.I ^ (m + 1) *
            ((-1 : ℂ) ^ (n + 1) * Complex.I ^ (n + 1)) *
            Complex.besselJ (m + 1) (k * ρ) * Complex.besselJ (n + 1) (k * ρ) *
            ζ ^ ((n : ℤ) - m - 1)) +
        (1 / 4 : ℂ) *
          (∑' m : ℕ, ∑' n : ℕ, ((n : ℂ) + 1) * ((-1 : ℂ) ^ (m + 1) * Complex.I ^ (m + 1)) *
            Complex.I ^ (n + 1) *
            Complex.besselJ (m + 1) (k * ρ) * Complex.besselJ (n + 1) (k * ρ) *
            ζ ^ ((n : ℤ) - m - 1)) +
        (1 / 4 : ℂ) * Complex.exp (2 * Complex.I * (k * t)) *
          (∑' m : ℕ, ∑' n : ℕ, ((n : ℂ) + 1) * ((-1 : ℂ) ^ (m + 1) * Complex.I ^ (m + 1)) *
            ((-1 : ℂ) ^ (n + 1) * Complex.I ^ (n + 1)) *
            Complex.besselJ (m + 1) (k * ρ) * Complex.besselJ (n + 1) (k * ρ) *
            ζ ^ ((n : ℤ) - m - 1)) := by
  let cPos : ℕ → ℂ := fun q ↦ Complex.I ^ (q + 1)
  let cNeg : ℕ → ℂ := fun q ↦ (-1 : ℂ) ^ (q + 1) * Complex.I ^ (q + 1)
  have hcPos : ∀ q, ‖cPos q‖ = 1 := fun _ ↦ by simp [cPos]
  have hcNeg : ∀ q, ‖cNeg q‖ = 1 := fun _ ↦ by simp [cNeg]
  have h1 := mul_tsum_er_branch (z := (k * ρ : ℂ)) hcPos hcPos hζ
  have h2 := mul_tsum_er_branch (z := (k * ρ : ℂ)) hcPos hcNeg hζ
  have h3 := mul_tsum_er_branch (z := (k * ρ : ℂ)) hcNeg hcPos hζ
  have h4 := mul_tsum_er_branch (z := (k * ρ : ℂ)) hcNeg hcNeg hζ
  dsimp only [cPos, cNeg] at h1 h2 h3 h4
  have h2' : (∑' m : ℕ, Complex.I ^ (m + 1) * Complex.besselJ (m + 1) (k * ρ) *
        ζ ^ (-((m : ℤ) + 1))) *
      (∑' n : ℕ, ((n : ℂ) + 1) * (-1 : ℂ) ^ (n + 1) * Complex.I ^ (n + 1) *
        Complex.besselJ (n + 1) (k * ρ) * ζ ^ n) =
      ∑' m : ℕ, ∑' n : ℕ, ((n : ℂ) + 1) * Complex.I ^ (m + 1) *
        ((-1 : ℂ) ^ (n + 1) * Complex.I ^ (n + 1)) *
        Complex.besselJ (m + 1) (k * ρ) * Complex.besselJ (n + 1) (k * ρ) *
        ζ ^ ((n : ℤ) - m - 1) := by
    simpa only [mul_assoc] using h2
  have h4' : (∑' m : ℕ, (-1 : ℂ) ^ (m + 1) * Complex.I ^ (m + 1) *
        Complex.besselJ (m + 1) (k * ρ) * ζ ^ (-((m : ℤ) + 1))) *
      (∑' n : ℕ, ((n : ℂ) + 1) * (-1 : ℂ) ^ (n + 1) * Complex.I ^ (n + 1) *
        Complex.besselJ (n + 1) (k * ρ) * ζ ^ n) =
      ∑' m : ℕ, ∑' n : ℕ, ((n : ℂ) + 1) * ((-1 : ℂ) ^ (m + 1) * Complex.I ^ (m + 1)) *
        ((-1 : ℂ) ^ (n + 1) * Complex.I ^ (n + 1)) *
        Complex.besselJ (m + 1) (k * ρ) * Complex.besselJ (n + 1) (k * ρ) *
        ζ ^ ((n : ℤ) - m - 1) := by
    simpa only [mul_assoc] using h4
  rw [erMinus_mul_deriv_erPlus_eq_four_mul_tsums k t ρ hζ, h1, h2', h3, h4']

/-- For every circle radius `r > 0`, twice the annular Cauchy residue of `m_- · ∂_ζ m_+` around `0`
equals `spectralRecoveredGamma (einsteinRosenMonodromy k) t ρ`. -/
theorem two_mul_annularResidue_er_eq_spectralRecoveredGamma (k t ρ : ℝ) {r : ℝ} (hr : 0 < r) :
    2 * Complex.annularResidue (fun ζ ↦ erMinus k t ρ ζ * deriv (erPlus k t ρ) ζ) 0 r =
      spectralRecoveredGamma (einsteinRosenMonodromy k) t ρ := by
  have hser := hasLaurentSeriesOnAnnulus_einsteinRosenMonodromy k t ρ
  have hp : erPlus k t ρ = Complex.laurentStrictPosPart (einsteinRosenLaurentCoeff k t ρ) 0 :=
    funext (erPlus_def k t ρ)
  have hm : erMinus k t ρ = TauCeti.laurentNegPart (einsteinRosenLaurentCoeff k t ρ) 0 :=
    funext (erMinus_def k t ρ)
  have ha : einsteinRosenLaurentCoeff k t ρ =
      spectralLaurentCoeff (einsteinRosenMonodromy k) t ρ :=
    funext (einsteinRosenLaurentCoeff_eq_spectralLaurentCoeff k t ρ)
  rw [hp, hm,
    hser.annularResidue_laurentNegPart_mul_deriv_laurentStrictPosPart_self_eq_tsum hr
      ENNReal.ofReal_lt_top,
    ← hser.annularResidue_laurentNegPart_mul_deriv_laurentStrictPosPart_self_eq_tsum one_pos
      ENNReal.ofReal_lt_top,
    ha, ← spectralRecoveredGamma_def]

private lemma two_mul_erLaurent_sq_eq (k t ρ : ℝ) (n : ℕ) :
    2 * (((n + 1 : ℕ) : ℂ) * einsteinRosenLaurentCoeff k t ρ (-((n : ℤ) + 1)) *
        einsteinRosenLaurentCoeff k t ρ (n + 1)) =
      (1 / 2 : ℂ) * Complex.exp (-2 * Complex.I * (k * t)) *
          (((n : ℂ) + 1) * (-1 : ℂ) ^ (n + 1) * Complex.besselJ (n + 1) (k * ρ) ^ 2) +
        (((n : ℂ) + 1) * Complex.besselJ (n + 1) (k * ρ) ^ 2) +
        (1 / 2 : ℂ) * Complex.exp (2 * Complex.I * (k * t)) *
          (((n : ℂ) + 1) * (-1 : ℂ) ^ (n + 1) * Complex.besselJ (n + 1) (k * ρ) ^ 2) := by
  rw [einsteinRosenLaurentCoeff_neg]
  have hcast : ((n : ℤ) + 1 : ℤ) = ((n + 1 : ℕ) : ℤ) := by omega
  rw [hcast, einsteinRosenLaurentCoeff_def, Int.cast_natCast, zpow_natCast, zpow_natCast,
    Nat.cast_add, Nat.cast_one]
  have hI2 : (Complex.I ^ (n + 1)) ^ 2 = (-1 : ℂ) ^ (n + 1) := by
    rw [← pow_mul, mul_comm, pow_mul, Complex.I_sq]
  have hneg2 : ((-1 : ℂ) ^ (n + 1)) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hexp_mid : Complex.exp (-Complex.I * (k * t)) * Complex.exp (Complex.I * (k * t)) = 1 := by
    rw [← Complex.exp_add]; simp
  have hexp_neg : Complex.exp (-Complex.I * (k * t)) ^ 2 =
      Complex.exp (-2 * Complex.I * (k * t)) := by
    rw [sq, ← Complex.exp_add]; congr 1; ring
  have hexp_pos : Complex.exp (Complex.I * (k * t)) ^ 2 =
      Complex.exp (2 * Complex.I * (k * t)) := by
    rw [sq, ← Complex.exp_add]; congr 1; ring
  calc 2 * (((n : ℂ) + 1) *
        (((1 / 2 : ℂ) * Complex.exp (-Complex.I * (k * t)) +
            (1 / 2 : ℂ) * Complex.exp (Complex.I * (k * t)) * (-1 : ℂ) ^ (n + 1)) *
          Complex.I ^ (n + 1) * Complex.besselJ ((n : ℂ) + 1) (k * ρ)) *
        (((1 / 2 : ℂ) * Complex.exp (-Complex.I * (k * t)) +
            (1 / 2 : ℂ) * Complex.exp (Complex.I * (k * t)) * (-1 : ℂ) ^ (n + 1)) *
          Complex.I ^ (n + 1) * Complex.besselJ ((n : ℂ) + 1) (k * ρ)))
      = 2 * ((n : ℂ) + 1) *
          ((1 / 4 : ℂ) * Complex.exp (-Complex.I * (k * t)) ^ 2 +
            (1 / 2 : ℂ) * (Complex.exp (-Complex.I * (k * t)) *
              Complex.exp (Complex.I * (k * t))) * (-1 : ℂ) ^ (n + 1) +
            (1 / 4 : ℂ) * Complex.exp (Complex.I * (k * t)) ^ 2 * ((-1 : ℂ) ^ (n + 1)) ^ 2) *
          (Complex.I ^ (n + 1)) ^ 2 * Complex.besselJ ((n : ℂ) + 1) (k * ρ) ^ 2 := by ring
    _ = 2 * ((n : ℂ) + 1) *
          ((1 / 4 : ℂ) * Complex.exp (-2 * Complex.I * (k * t)) +
            (1 / 2 : ℂ) * 1 * (-1 : ℂ) ^ (n + 1) +
            (1 / 4 : ℂ) * Complex.exp (2 * Complex.I * (k * t)) * 1) *
          (-1 : ℂ) ^ (n + 1) * Complex.besselJ ((n : ℂ) + 1) (k * ρ) ^ 2 := by
        rw [hexp_neg, hexp_mid, hexp_pos, hneg2, hI2]
    _ = (1 / 2 : ℂ) * Complex.exp (-2 * Complex.I * (k * t)) *
          (((n : ℂ) + 1) * (-1 : ℂ) ^ (n + 1) * Complex.besselJ ((n : ℂ) + 1) (k * ρ) ^ 2) +
        (((n : ℂ) + 1) * ((-1 : ℂ) ^ (n + 1)) ^ 2 * Complex.besselJ ((n : ℂ) + 1) (k * ρ) ^ 2) +
        (1 / 2 : ℂ) * Complex.exp (2 * Complex.I * (k * t)) *
          (((n : ℂ) + 1) * (-1 : ℂ) ^ (n + 1) * Complex.besselJ ((n : ℂ) + 1) (k * ρ) ^ 2) := by
        ring
    _ = _ := by rw [hneg2, mul_one]

/-- Single-series `HasSum` evaluation of `2 * Res_{ζ = 0}(m_- ∂_ζ m_+)` (`r > 0`) obtained after
the Cauchy residue selects the diagonal `m = n` terms of the four double sums. -/
theorem hasSum_two_mul_annularResidue_er_gseries (k t ρ : ℝ) {r : ℝ} (hr : 0 < r) :
    HasSum (fun n : ℕ ↦
        (1 / 2 : ℂ) * Complex.exp (-2 * Complex.I * (k * t)) *
            (((n : ℂ) + 1) * (-1 : ℂ) ^ (n + 1) * Complex.besselJ (n + 1) (k * ρ) ^ 2) +
          (((n : ℂ) + 1) * Complex.besselJ (n + 1) (k * ρ) ^ 2) +
          (1 / 2 : ℂ) * Complex.exp (2 * Complex.I * (k * t)) *
            (((n : ℂ) + 1) * (-1 : ℂ) ^ (n + 1) * Complex.besselJ (n + 1) (k * ρ) ^ 2))
      (2 * Complex.annularResidue (fun ζ ↦ erMinus k t ρ ζ * deriv (erPlus k t ρ) ζ) 0 r) := by
  have hser := hasLaurentSeriesOnAnnulus_einsteinRosenMonodromy k t ρ
  have hs := (hser.hasSum_annularResidue_laurentNegPart_mul_deriv_laurentStrictPosPart_self hr
    ENNReal.ofReal_lt_top).mul_left 2
  have hp : Complex.laurentStrictPosPart (einsteinRosenLaurentCoeff k t ρ) 0 = erPlus k t ρ :=
    funext fun w ↦ (erPlus_def k t ρ w).symm
  have hm : TauCeti.laurentNegPart (einsteinRosenLaurentCoeff k t ρ) 0 = erMinus k t ρ :=
    funext fun w ↦ (erMinus_def k t ρ w).symm
  rw [hp, hm] at hs
  exact hs.congr_fun fun n ↦ (two_mul_erLaurent_sq_eq k t ρ n).symm

/-- Decomposition of `2 * Res_{ζ = 0}(m_- ∂_ζ m_+)` (`r > 0`) into three linear-weighted quadratic
Bessel sums: `(1/2) e^{-2 i k t} ∑ (n+1)(-1)^{n+1} J_{n+1}(kρ)² + ∑ (n+1) J_{n+1}(kρ)² +
(1/2) e^{2 i k t} ∑ (n+1)(-1)^{n+1} J_{n+1}(kρ)²`. -/
theorem two_mul_annularResidue_er_eq_gseries (k t ρ : ℝ) {r : ℝ} (hr : 0 < r) :
    2 * Complex.annularResidue (fun ζ ↦ erMinus k t ρ ζ * deriv (erPlus k t ρ) ζ) 0 r =
      (1 / 2 : ℂ) * Complex.exp (-2 * Complex.I * (k * t)) *
          (∑' n : ℕ, ((n : ℂ) + 1) * (-1 : ℂ) ^ (n + 1) *
            Complex.besselJ (n + 1) (k * ρ) ^ 2) +
        (∑' n : ℕ, ((n : ℂ) + 1) * Complex.besselJ (n + 1) (k * ρ) ^ 2) +
        (1 / 2 : ℂ) * Complex.exp (2 * Complex.I * (k * t)) *
          (∑' n : ℕ, ((n : ℂ) + 1) * (-1 : ℂ) ^ (n + 1) *
            Complex.besselJ (n + 1) (k * ρ) ^ 2) := by
  have halt := (Complex.hasSum_succ_mul_neg_one_pow_besselJ_sq (k * ρ)).summable.hasSum
  have huns := (Complex.hasSum_succ_mul_besselJ_sq (k * ρ)).summable.hasSum
  exact (hasSum_two_mul_annularResidue_er_gseries k t ρ hr).unique
    (((halt.mul_left ((1 / 2 : ℂ) * Complex.exp (-2 * Complex.I * (k * t)))).add huns).add
      (halt.mul_left ((1 / 2 : ℂ) * Complex.exp (2 * Complex.I * (k * t)))))

end Papers.arxiv_2106_13252

end
