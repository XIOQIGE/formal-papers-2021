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

public import PaperLib.Analysis.Complex.LaurentResidue
public import Mathlib.Analysis.Asymptotics.Defs

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.PSeries
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.Topology.MetricSpace.EBall

/-!
# Twistor/Weyl Spectral Parameter and Laurent Differential Recurrences

Formalizes the universal spacetime-dependent twistor/Weyl spectral parameter substitution
$$\tau = \frac{\rho}{2}(\zeta + \zeta^{-1}) - t$$
and the analytic, decay, smoothness, and differential-recurrence properties of the unit-circle
Laurent coefficients of $m(\tau(\zeta))$ for an arbitrary entire monodromy function
$m : \mathbb{C} \to \mathbb{C}$ in Section 3 of Robert F. Penna, *Einstein–Rosen waves and the
Geroch group* (`arXiv:2106.13252v1`):

1. **Universal spectral parameter (`spectralParam`)**: defines
   `spectralParam t ρ ζ = (ρ / 2) * (ζ + ζ⁻¹) - t`, proving inversion symmetry `ζ ↦ ζ⁻¹`, axis
   evaluation `spectralParam t 0 ζ = -t`, and unit-circle specialization `ρ cos θ - t` at
   `ζ = exp(θ I)`.
2. **Spectral Laurent coefficients (`spectralLaurentCoeff`)**: defines the `n`-th unit-circle
   Laurent coefficient of `ζ ↦ m (spectralParam t ρ ζ)`, proving global Laurent convergence on
   `ℂ \ {0}` for entire `m`, the `[0, 2π]` Fourier-integral representation, reflection evenness
   `a(t, ρ, -n) = a(t, ρ, n)`, concentration at `n = 0` on the symmetry axis `ρ = 0`, reality when
   `m` maps `ℝ` into `ℝ`, and uniform exponential and arbitrary polynomial decay (`O(n⁻³)` and
   arbitrary moment summability).
3. **Smoothness and differential recurrences**: proves `C^∞` joint smoothness of
   `(t, ρ) ↦ spectralLaurentCoeff m t ρ n` on `ℝ × ℝ`, explicit `t`- and `ρ`-partial derivatives in
   terms of `deriv m`, and the two universal differential-recurrence identities linking `∂_ρ a`,
   `2 n a`, and `∂_t a(n ± 1)`.

All results hold under standard Lean axioms.

## Main declarations

In `namespace Papers.arxiv_2106_13252`:

* `spectralParam`, `spectralParam_def`, `spectralParam_inv`, `spectralParam_zero_right`,
  `spectralParam_exp_mul_I`: universal twistor/Weyl spectral-parameter substitution and its
  symmetries and unit-circle evaluation.
* `spectralLaurentCoeff`, `spectralLaurentCoeff_def`,
  `hasLaurentSeriesOnAnnulus_comp_spectralParam`, `spectralLaurentCoeff_eq_integral`,
  `spectralLaurentCoeff_neg`, `spectralLaurentCoeff_zero_right`, `spectralLaurentCoeff_im_eq_zero`:
  unit-circle Laurent coefficients of `ζ ↦ m (spectralParam t ρ ζ)`, convergent Laurent expansion on
  `ℂ \ {0}`, Fourier integral, index evenness, axis value, and reality.
* `exists_bound_norm_spectralLaurentCoeff_mul_pow`,
  `exists_bound_nat_pow_mul_norm_spectralLaurentCoeff`, `isBigO_spectralLaurentCoeff_inv_cube`,
  `summable_nat_pow_mul_norm_spectralLaurentCoeff`: uniform exponential and arbitrary polynomial
  decay and moment summability in the Laurent mode index.
* `contDiff_spectralLaurentCoeff`, `hasDerivAt_spectralLaurentCoeff_t`,
  `hasDerivAt_spectralLaurentCoeff_rho`, `two_mul_deriv_spectralLaurentCoeff_rho`,
  `two_mul_int_mul_spectralLaurentCoeff`: joint `C^∞` smoothness, partial derivatives, and
  differential-recurrence identities for spectral Laurent coefficients.

## Source correspondence

In `einsteinrosen.tex` (`arXiv:2106.13252v1`):

* Section 3 (`\eqref{eq:tau}`, lines 147–152): universal relation between the constant spectral
  parameter `τ` and the spacetime-dependent twistor spectral parameter `ζ`, formalized by
  `spectralParam`, `spectralParam_def`, `spectralParam_inv`, `spectralParam_zero_right`, and
  `spectralParam_exp_mul_I`.
* Section 3 (lines 142–145, 161–199): Laurent expansion of `ζ ↦ m (spectralParam t ρ ζ)` on
  `ℂ \ {0}`, reflection symmetry `n ↔ -n`, symmetry-axis evaluation at `ρ = 0`, decay, and
  differential recurrences governing the mode coefficients, formalized by `spectralLaurentCoeff`,
  `hasLaurentSeriesOnAnnulus_comp_spectralParam`, `spectralLaurentCoeff_eq_integral`,
  `spectralLaurentCoeff_neg`, `spectralLaurentCoeff_zero_right`, `spectralLaurentCoeff_im_eq_zero`,
  `exists_bound_norm_spectralLaurentCoeff_mul_pow`,
  `exists_bound_nat_pow_mul_norm_spectralLaurentCoeff`, `isBigO_spectralLaurentCoeff_inv_cube`,
  `summable_nat_pow_mul_norm_spectralLaurentCoeff`, `contDiff_spectralLaurentCoeff`,
  `hasDerivAt_spectralLaurentCoeff_t`, `hasDerivAt_spectralLaurentCoeff_rho`,
  `two_mul_deriv_spectralLaurentCoeff_rho`, and `two_mul_int_mul_spectralLaurentCoeff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2106_13252

open Complex Set Metric Filter Asymptotics MeasureTheory TauCeti
open scoped Real NNReal ENNReal ContDiff Topology Interval

/-! ### Spectral-parameter generating substitution and Laurent coefficients -/

section SpectralParam

/-- The spectral-parameter generating substitution `ζ ↦ (ρ / 2) * (ζ + ζ⁻¹) - t`. -/
noncomputable def spectralParam (t ρ : ℝ) (ζ : ℂ) : ℂ := (ρ : ℂ) / 2 * (ζ + ζ⁻¹) - t

/-- Defining formula for `spectralParam`. -/
theorem spectralParam_def (t ρ : ℝ) (ζ : ℂ) :
    spectralParam t ρ ζ = (ρ : ℂ) / 2 * (ζ + ζ⁻¹) - t := by rfl

/-- Inversion symmetry `spectralParam t ρ ζ⁻¹ = spectralParam t ρ ζ`. -/
@[simp] theorem spectralParam_inv (t ρ : ℝ) (ζ : ℂ) :
    spectralParam t ρ ζ⁻¹ = spectralParam t ρ ζ := by simp [spectralParam_def, add_comm]

/-- Zero-radius evaluation `spectralParam t 0 ζ = -t`. -/
@[simp] theorem spectralParam_zero_right (t : ℝ) (ζ : ℂ) :
    spectralParam t 0 ζ = -t := by simp [spectralParam_def]

/-- Evaluation of `spectralParam` on the unit circle `ζ = exp (θ * I)`. -/
theorem spectralParam_exp_mul_I (t ρ θ : ℝ) :
    spectralParam t ρ (Complex.exp ((θ : ℂ) * Complex.I)) = ((ρ * Real.cos θ - t : ℝ) : ℂ) := by
  rw [spectralParam_def, ← Complex.exp_neg,
    show -((θ : ℂ) * Complex.I) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_mul_I, Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg,
    show (Complex.cos θ + Complex.sin θ * I) + (Complex.cos θ + -Complex.sin θ * I) =
      2 * Complex.cos θ by ring]
  push_cast; ring

/-- The `n`-th unit-circle Laurent coefficient of `ζ ↦ m (spectralParam t ρ ζ)`. -/
noncomputable def spectralLaurentCoeff (m : ℂ → ℂ) (t ρ : ℝ) (n : ℤ) : ℂ :=
  circleLaurentCoeff (fun ζ ↦ m (spectralParam t ρ ζ)) 0 1 n

/-- Defining formula for `spectralLaurentCoeff`. -/
theorem spectralLaurentCoeff_def (m : ℂ → ℂ) (t ρ : ℝ) (n : ℤ) :
    spectralLaurentCoeff m t ρ n = circleLaurentCoeff (fun ζ ↦ m (spectralParam t ρ ζ)) 0 1 n := by
  rfl

/-- For entire `m`, `ζ ↦ m (spectralParam t ρ ζ)` has a convergent Laurent series on `ℂ \ {0}`. -/
theorem hasLaurentSeriesOnAnnulus_comp_spectralParam {m : ℂ → ℂ} (hm : Differentiable ℂ m)
    (t ρ : ℝ) : HasLaurentSeriesOnAnnulus (fun ζ ↦ m (spectralParam t ρ ζ))
      (spectralLaurentCoeff m t ρ) 0 0 ⊤ := by
  refine DifferentiableOn.hasLaurentSeriesOnAnnulus (fun ζ hζ ↦ ?_) le_rfl one_pos
    ENNReal.ofReal_lt_top
  have hζ0 : ζ ≠ 0 := by simpa using hζ.2
  exact ((hm _).comp ζ
    (by unfold spectralParam; fun_prop (disch := exact hζ0))).differentiableWithinAt

/-- Fourier-integral representation of `spectralLaurentCoeff m t ρ n` over `[0, 2π]`. -/
theorem spectralLaurentCoeff_eq_integral (m : ℂ → ℂ) (t ρ : ℝ) (n : ℤ) :
    spectralLaurentCoeff m t ρ n = (2 * Real.pi : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
      m (((ρ * Real.cos θ - t : ℝ) : ℂ)) * Complex.exp (-Complex.I * n * θ) := by
  rw [spectralLaurentCoeff_def, circleLaurentCoeff_def, smul_eq_mul, circleIntegral]
  have hcongr : (∫ θ in (0 : ℝ)..(2 * Real.pi), deriv (circleMap 0 1) θ •
      ((circleMap 0 1 θ - 0) ^ (-n - 1) • m (spectralParam t ρ (circleMap 0 1 θ)))) =
      Complex.I * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        m (((ρ * Real.cos θ - t : ℝ) : ℂ)) * Complex.exp (-Complex.I * n * θ) := by
    rw [← intervalIntegral.integral_const_mul]; refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    rw [deriv_circleMap, smul_eq_mul, smul_eq_mul, sub_zero,
      show circleMap 0 1 θ = Complex.exp ((θ : ℂ) * Complex.I) by simp [circleMap],
      spectralParam_exp_mul_I]
    have hpow : Complex.exp ((θ : ℂ) * Complex.I) *
        (Complex.exp ((θ : ℂ) * Complex.I)) ^ (-n - 1) = Complex.exp (-Complex.I * n * θ) := by
      calc Complex.exp ((θ : ℂ) * Complex.I) * (Complex.exp ((θ : ℂ) * Complex.I)) ^ (-n - 1)
          = (Complex.exp ((θ : ℂ) * Complex.I)) ^ (1 + (-n - 1)) := by
            nth_rw 1 [← zpow_one (Complex.exp ((θ : ℂ) * Complex.I))]
            exact (zpow_add₀ (Complex.exp_ne_zero _) _ _).symm
        _ = Complex.exp ((-n : ℤ) * ((θ : ℂ) * Complex.I)) := by
          rw [show 1 + (-n - 1) = -n by ring, Complex.exp_int_mul]
        _ = _ := by congr 1; push_cast; ring
    rw [← hpow]; ring
  rw [hcongr, mul_inv, mul_assoc, ← mul_assoc Complex.I⁻¹ Complex.I,
    inv_mul_cancel₀ Complex.I_ne_zero, one_mul]

/-- Evenness of `spectralLaurentCoeff m t ρ` in the integer index `n`. -/
theorem spectralLaurentCoeff_neg {m : ℂ → ℂ} (hm : Differentiable ℂ m) (t ρ : ℝ) (n : ℤ) :
    spectralLaurentCoeff m t ρ (-n) = spectralLaurentCoeff m t ρ n := by
  have h1 := hasLaurentSeriesOnAnnulus_comp_spectralParam hm t ρ
  have h2 : HasLaurentSeriesOnAnnulus (fun ζ ↦ m (spectralParam t ρ ζ))
      (fun k : ℤ ↦ spectralLaurentCoeff m t ρ (-k)) 0 0 ⊤ := ⟨le_rfl, by simp, fun {ζ} hζ ↦ by
    have hζ0 : ζ ≠ 0 := by simpa using hζ.2
    have hs := h1.hasSum (by simp [hζ0] : ζ⁻¹ ∈ eball (0 : ℂ) ⊤ \ closedBall (0 : ℂ) 0)
    rw [spectralParam_inv, ← (Equiv.neg ℤ).hasSum_iff] at hs
    exact hs.congr_fun fun k ↦ by simp [zpow_neg]⟩
  exact congrFun (h2.coeff_unique h1) n

/-- At `ρ = 0`, `spectralLaurentCoeff m t 0` is concentrated at index `0` with value `m (-t)`. -/
@[simp] theorem spectralLaurentCoeff_zero_right (m : ℂ → ℂ) (t : ℝ) (n : ℤ) :
    spectralLaurentCoeff m t 0 n = if n = 0 then m (-t) else 0 := by
  rw [spectralLaurentCoeff_def, show (fun ζ ↦ m (spectralParam t 0 ζ)) =
      fun ζ ↦ (ζ - 0) ^ (0 : ℤ) • m (-t) from funext fun ζ ↦ by simp,
    circleLaurentCoeff_sub_zpow_smul _ 0 one_pos 0 n]

/-- When `m` maps `ℝ` into `ℝ`, every `spectralLaurentCoeff m t ρ n` is purely real. -/
theorem spectralLaurentCoeff_im_eq_zero {m : ℂ → ℂ}
    (hm_cont : Continuous fun x : ℝ ↦ m x) (hm_real : ∀ x : ℝ, (m x).im = 0)
    (t ρ : ℝ) (n : ℤ) : (spectralLaurentCoeff m t ρ n).im = 0 := by
  rw [spectralLaurentCoeff_eq_integral]
  let g : ℝ → ℝ := fun θ ↦ (m (((ρ * Real.cos θ - t : ℝ) : ℂ))).re
  have hg_cont : Continuous g := Complex.continuous_re.comp
    (hm_cont.comp ((continuous_const.mul Real.continuous_cos).sub continuous_const))
  have hint_im : ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ * Real.sin (n * θ) = 0 := by
    have hcomp := intervalIntegral.integral_comp_sub_left
      (fun θ ↦ g θ * Real.sin (n * θ)) (2 * Real.pi) (a := 0) (b := 2 * Real.pi)
    simp only [sub_zero, sub_self] at hcomp
    have hneg : ∫ θ in (0 : ℝ)..(2 * Real.pi),
        g (2 * Real.pi - θ) * Real.sin (n * (2 * Real.pi - θ)) =
        -∫ θ in (0 : ℝ)..(2 * Real.pi), g θ * Real.sin (n * θ) := by
      rw [← intervalIntegral.integral_neg]; refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      rw [show g (2 * Real.pi - θ) = g θ by dsimp [g]; rw [Real.cos_two_pi_sub],
        mul_sub, Real.sin_int_mul_two_pi_sub, mul_neg]
    linarith
  have h1 : IntervalIntegrable (fun θ ↦ ((g θ * Real.cos (n * θ) : ℝ) : ℂ))
      volume 0 (2 * Real.pi) := Continuous.intervalIntegrable (by fun_prop) 0 (2 * Real.pi)
  have h2 : IntervalIntegrable (fun θ ↦ ((g θ * Real.sin (n * θ) : ℝ) : ℂ) * Complex.I)
      volume 0 (2 * Real.pi) := Continuous.intervalIntegrable (by fun_prop) 0 (2 * Real.pi)
  have hpt : ∀ θ : ℝ, m (((ρ * Real.cos θ - t : ℝ) : ℂ)) * Complex.exp (-Complex.I * n * θ) =
      ((g θ * Real.cos (n * θ) : ℝ) : ℂ) - ((g θ * Real.sin (n * θ) : ℝ) : ℂ) * Complex.I := by
    intro θ
    rw [show m (((ρ * Real.cos θ - t : ℝ) : ℂ)) = (g θ : ℂ) from Complex.ext rfl (hm_real _),
      show Complex.exp (-Complex.I * n * θ) =
          Complex.cos ((n * θ : ℝ)) - Complex.sin ((n * θ : ℝ)) * Complex.I by
        rw [show (-Complex.I * n * θ : ℂ) = ((-(n * θ : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg]; ring]
    push_cast; ring
  simp_rw [hpt, intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_mul_const,
    intervalIntegral.integral_ofReal, hint_im, Complex.ofReal_zero, zero_mul, sub_zero]
  rw [show (2 * Real.pi : ℂ)⁻¹ = ((2 * Real.pi)⁻¹ : ℝ) by push_cast; rfl, ← Complex.ofReal_mul,
    Complex.ofReal_im]

/-- Uniform exponential decay of `spectralLaurentCoeff m t ρ n` on compact parameter balls. -/
theorem exists_bound_norm_spectralLaurentCoeff_mul_pow {m : ℂ → ℂ} (hm : Differentiable ℂ m)
    (t₀ ρ₀ : ℝ) {R : ℝ} (hR : 0 < R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t ρ : ℝ), (t, ρ) ∈ Metric.closedBall (t₀, ρ₀) 1 →
      ∀ n : ℤ, ‖spectralLaurentCoeff m t ρ n‖ ≤ C * R ^ (-|n|) := by
  have hF_cont : ContinuousOn (fun p : (ℝ × ℝ) × ℂ ↦ m (spectralParam p.1.1 p.1.2 p.2))
      (closedBall (t₀, ρ₀) 1 ×ˢ sphere (0 : ℂ) R) := hm.continuous.comp_continuousOn fun p hp ↦
    ContinuousAt.continuousWithinAt (by
      have hp2 : p.2 ≠ 0 := ne_of_mem_sphere hp.2 hR.ne'
      unfold spectralParam; fun_prop (disch := exact hp2))
  obtain ⟨C, hC⟩ := ((isCompact_closedBall (t₀, ρ₀) 1).prod
    (isCompact_sphere 0 R)).exists_bound_of_continuousOn hF_cont
  refine ⟨max C 0, le_max_right _ _, fun t ρ htp n ↦ ?_⟩
  have hnonneg : ∀ k : ℤ, 0 ≤ k →
      ‖spectralLaurentCoeff m t ρ k‖ ≤ max C 0 * R ^ (-k) := fun k _ ↦ by
    have hdiff : DifferentiableOn ℂ (fun ζ ↦ m (spectralParam t ρ ζ))
        (eball (0 : ℂ) ⊤ \ closedBall (0 : ℂ) 0) := fun ζ hζ ↦ by
      have hζ0 : ζ ≠ 0 := by simpa using hζ.2
      exact ((hm _).comp ζ (by
        unfold spectralParam; fun_prop (disch := exact hζ0))).differentiableWithinAt
    rw [spectralLaurentCoeff_def,
      circleLaurentCoeff_eq_of_differentiable_on_open_annulus_off_countable le_rfl one_pos hR
        ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top countable_empty hdiff.continuousOn
        (fun z hz ↦ (hdiff z hz.1).differentiableAt
          ((isOpen_eball.sdiff isClosed_closedBall).mem_nhds hz.1)) k]
    exact norm_circleLaurentCoeff_le hR.le
      (fun z hz ↦ (hC ((t, ρ), z) ⟨htp, hz⟩).trans (le_max_left _ _)) k
  rcases le_or_gt 0 n with hn | hn
  · simpa [abs_of_nonneg hn] using hnonneg n hn
  · rw [← spectralLaurentCoeff_neg hm, abs_of_neg hn]; exact hnonneg (-n) (neg_nonneg.2 hn.le)

/-- Arbitrary-order polynomial decay `‖spectralLaurentCoeff m t ρ n‖ ≤ C / n ^ k` for `n ≥ 1`. -/
theorem exists_bound_nat_pow_mul_norm_spectralLaurentCoeff {m : ℂ → ℂ}
    (hm : Differentiable ℂ m) (t ρ : ℝ) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n → ‖spectralLaurentCoeff m t ρ n‖ ≤ C / (n : ℝ) ^ k := by
  obtain ⟨C₀, hC₀_nn, hC₀⟩ := exists_bound_norm_spectralLaurentCoeff_mul_pow hm t ρ (R := 2) two_pos
  have hsum_k : Summable (fun n : ℕ ↦ (n : ℝ) ^ k * (2 : ℝ) ^ (-(n : ℤ))) :=
    (summable_norm_pow_mul_geometric_of_norm_lt_one (R := ℝ) k (r := 2⁻¹)
      (by norm_num)).congr fun n ↦ by simp
  obtain ⟨M, hM⟩ := hsum_k.tendsto_atTop_zero.bddAbove_range
  refine ⟨C₀ * max M 0, mul_nonneg hC₀_nn (le_max_right _ _), fun n hn ↦ ?_⟩
  have h1 := hC₀ t ρ (mem_closedBall_self zero_le_one) (n : ℤ)
  simp only [abs_of_nonneg (Int.natCast_nonneg n)] at h1
  rw [le_div_iff₀ (pow_pos (Nat.cast_pos.2 hn) k)]
  calc ‖spectralLaurentCoeff m t ρ n‖ * (n : ℝ) ^ k ≤ C₀ * (2 : ℝ) ^ (-(n : ℤ)) * (n : ℝ) ^ k :=
        by gcongr
    _ = C₀ * ((n : ℝ) ^ k * (2 : ℝ) ^ (-(n : ℤ))) := by ring
    _ ≤ C₀ * max M 0 := by gcongr; exact (hM ⟨n, rfl⟩).trans (le_max_left _ _)

/-- Explicit `O(n⁻³)` decay of `spectralLaurentCoeff m t ρ n` as `n → ∞`. -/
theorem isBigO_spectralLaurentCoeff_inv_cube {m : ℂ → ℂ} (hm : Differentiable ℂ m) (t ρ : ℝ) :
    (fun n : ℕ ↦ spectralLaurentCoeff m t ρ n) =O[atTop] fun n : ℕ ↦ ((n : ℝ) ^ 3)⁻¹ := by
  obtain ⟨C, _, hC⟩ := exists_bound_nat_pow_mul_norm_spectralLaurentCoeff hm t ρ 3
  exact IsBigO.of_bound C (Filter.Eventually.mono (eventually_ge_atTop 1) fun n hn ↦ by
    simpa [div_eq_mul_inv, Real.norm_of_nonneg (inv_nonneg.2 (pow_nonneg (Nat.cast_nonneg n) 3))]
      using hC n hn)

/-- Arbitrary polynomial-moment summability of `spectralLaurentCoeff m t ρ n`. -/
theorem summable_nat_pow_mul_norm_spectralLaurentCoeff {m : ℂ → ℂ} (hm : Differentiable ℂ m)
    (t ρ : ℝ) (k : ℕ) : Summable (fun n : ℕ ↦ (n : ℝ) ^ k * ‖spectralLaurentCoeff m t ρ n‖) := by
  obtain ⟨C, _, hC⟩ := exists_bound_nat_pow_mul_norm_spectralLaurentCoeff hm t ρ (k + 2)
  rw [← summable_nat_add_iff 1]
  refine .of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_) ((summable_nat_add_iff 1
    (f := fun n : ℕ ↦ C / (n : ℝ) ^ 2)).2
      ((Real.summable_one_div_nat_pow.2 one_lt_two).mul_left C |>.congr fun n ↦ by ring))
  have hn_pos : (0 : ℝ) < (n + 1 : ℕ) := Nat.cast_pos.2 (Nat.succ_pos n)
  calc ((n + 1 : ℕ) : ℝ) ^ k * ‖spectralLaurentCoeff m t ρ (n + 1 : ℕ)‖
        ≤ ((n + 1 : ℕ) : ℝ) ^ k * (C / ((n + 1 : ℕ) : ℝ) ^ (k + 2)) := by
          gcongr; exact hC (n + 1) (Nat.succ_pos n)
    _ = C / ((n + 1 : ℕ) : ℝ) ^ 2 := by rw [pow_add]; field_simp [hn_pos.ne']

end SpectralParam

/-! ### Smoothness and differential-recurrence identities for spectral Laurent coefficients -/

section DiffRecurrence

private lemma hasDerivAt_prod_fst {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ × ℝ → E} {p : ℝ × ℝ} (hf : DifferentiableAt ℝ f p) :
    HasDerivAt (fun s ↦ f (s, p.2)) (fderiv ℝ f p (1, 0)) p.1 := by
  rcases p with ⟨t, ρ⟩
  exact hf.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id' t).prodMk (hasDerivAt_const t ρ))

private lemma hasDerivAt_ofReal_cos_sub (ρ θ t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ ((ρ * Real.cos θ - s : ℝ) : ℂ)) (-1 : ℂ) t := by
  have hr : HasDerivAt (fun s : ℝ ↦ ρ * Real.cos θ - s) (-1 : ℝ) t :=
    ((hasDerivAt_const t (ρ * Real.cos θ)).sub (hasDerivAt_id' t)).congr_deriv (by ring)
  simpa [Function.comp_def] using Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hr

private lemma hasDerivAt_ofReal_mul_cos_sub (t θ ρ : ℝ) :
    HasDerivAt (fun r : ℝ ↦ ((r * Real.cos θ - t : ℝ) : ℂ)) (Real.cos θ : ℂ) ρ := by
  have hr : HasDerivAt (fun r : ℝ ↦ r * Real.cos θ - t) (Real.cos θ) ρ :=
    (((hasDerivAt_id' ρ).mul_const (Real.cos θ)).sub_const t).congr_deriv (by ring)
  simpa [Function.comp_def] using Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt ρ hr

private lemma contDiff_spectral_integrand {m : ℂ → ℂ} (hm : Differentiable ℂ m) (n : ℤ) :
    ContDiff ℝ ∞ (fun p : (ℝ × ℝ) × ℝ ↦
      m (((p.1.2 * Real.cos p.2 - p.1.1 : ℝ) : ℂ)) * Complex.exp (-Complex.I * n * p.2)) :=
  (((hm.contDiff (n := ∞)).restrict_scalars ℝ).comp (Complex.ofRealCLM.contDiff.comp
    (((contDiff_snd.comp contDiff_fst).mul (Real.contDiff_cos.comp contDiff_snd)).sub
      (contDiff_fst.comp contDiff_fst)))).mul
    (((Complex.differentiable_exp.contDiff (n := ∞)).restrict_scalars ℝ).comp
      (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp contDiff_snd)))

/-- `C^∞` joint smoothness in `(t, ρ)` of `spectralLaurentCoeff m t ρ n` for any entire `m`. -/
theorem contDiff_spectralLaurentCoeff {m : ℂ → ℂ} (hm : Differentiable ℂ m) (n : ℤ) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ spectralLaurentCoeff m p.1 p.2 n) := by
  rw [show (fun p : ℝ × ℝ ↦ spectralLaurentCoeff m p.1 p.2 n) =
      fun p : ℝ × ℝ ↦ (2 * Real.pi : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        m (((p.2 * Real.cos θ - p.1 : ℝ) : ℂ)) * Complex.exp (-Complex.I * n * θ) from
      funext fun p ↦ spectralLaurentCoeff_eq_integral m p.1 p.2 n]
  exact contDiff_const.mul ((contDiff_spectral_integrand hm n).parametric_intervalIntegral (n := ⊤))

/-- Partial derivative of `spectralLaurentCoeff m t ρ n` with respect to `t`. -/
theorem hasDerivAt_spectralLaurentCoeff_t {m : ℂ → ℂ} (hm : Differentiable ℂ m)
    (t ρ : ℝ) (n : ℤ) : HasDerivAt (fun s ↦ spectralLaurentCoeff m s ρ n)
      (-spectralLaurentCoeff (deriv m) t ρ n) t := by
  let G : ℝ × ℝ → ℂ := fun q ↦
    m (((ρ * Real.cos q.2 - q.1 : ℝ) : ℂ)) * Complex.exp (-Complex.I * n * q.2)
  have hG : ContDiff ℝ 1 G := ((contDiff_spectral_integrand hm n).comp
    ((contDiff_fst.prodMk contDiff_const).prodMk contDiff_snd)).of_le (by norm_num)
  have hpt : ∀ θ : ℝ, fderiv ℝ G (t, θ) (1, 0) =
      -(deriv m (((ρ * Real.cos θ - t : ℝ) : ℂ)) * Complex.exp (-Complex.I * n * θ)) := fun θ ↦
    (hasDerivAt_prod_fst (hG.differentiable one_ne_zero (t, θ))).unique (by
      simpa [G, smul_eq_mul, mul_neg, neg_mul] using
        (((hm _).hasDerivAt).scomp t (hasDerivAt_ofReal_cos_sub ρ θ t)).mul_const
          (Complex.exp (-Complex.I * n * θ)))
  rw [show (fun s ↦ spectralLaurentCoeff m s ρ n) =
      fun s ↦ (2 * Real.pi : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), G (s, θ) from
        funext fun s ↦ spectralLaurentCoeff_eq_integral m s ρ n,
    show -spectralLaurentCoeff (deriv m) t ρ n =
      (2 * Real.pi : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), fderiv ℝ G (t, θ) (1, 0) from by
        rw [spectralLaurentCoeff_eq_integral]; simp_rw [hpt, intervalIntegral.integral_neg]; ring]
  exact (hasDerivAt_intervalIntegral_of_contDiffOn isOpen_univ hG.contDiffOn
    (subset_univ _) (x₀ := t) (a := 0) (b := 2 * Real.pi)).2.const_mul _

/-- Partial derivative of `spectralLaurentCoeff m t ρ n` with respect to `ρ`. -/
theorem hasDerivAt_spectralLaurentCoeff_rho {m : ℂ → ℂ} (hm : Differentiable ℂ m)
    (t ρ : ℝ) (n : ℤ) : HasDerivAt (fun r ↦ spectralLaurentCoeff m t r n)
      ((spectralLaurentCoeff (deriv m) t ρ (n - 1) +
        spectralLaurentCoeff (deriv m) t ρ (n + 1)) / 2) ρ := by
  let G : ℝ × ℝ → ℂ := fun q ↦
    m (((q.1 * Real.cos q.2 - t : ℝ) : ℂ)) * Complex.exp (-Complex.I * n * q.2)
  have hG : ContDiff ℝ 1 G := ((contDiff_spectral_integrand hm n).comp
    ((contDiff_const.prodMk contDiff_fst).prodMk contDiff_snd)).of_le (by norm_num)
  have hpt : ∀ θ : ℝ, fderiv ℝ G (ρ, θ) (1, 0) = (2 : ℂ)⁻¹ *
      (deriv m (((ρ * Real.cos θ - t : ℝ) : ℂ)) * Complex.exp (-Complex.I * (n - 1 : ℤ) * θ) +
        deriv m (((ρ * Real.cos θ - t : ℝ) : ℂ)) *
          Complex.exp (-Complex.I * (n + 1 : ℤ) * θ)) := fun θ ↦ by
    rw [(hasDerivAt_prod_fst (hG.differentiable one_ne_zero (ρ, θ))).unique
      ((((hm _).hasDerivAt).scomp ρ (hasDerivAt_ofReal_mul_cos_sub t θ ρ)).mul_const
        (Complex.exp (-Complex.I * n * θ)))]
    have hcos_exp : (Real.cos θ : ℂ) = (2 : ℂ)⁻¹ *
        (Complex.exp ((θ : ℂ) * Complex.I) + Complex.exp (-(θ : ℂ) * Complex.I)) := by
      rw [Complex.exp_mul_I, show -(θ : ℂ) * Complex.I = ((-θ : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg,
        ← Complex.ofReal_cos]; ring
    rw [smul_eq_mul, hcos_exp, ← show Complex.exp ((θ : ℂ) * Complex.I) *
        Complex.exp (-Complex.I * n * θ) = Complex.exp (-Complex.I * (n - 1 : ℤ) * θ) by
          rw [← Complex.exp_add]; congr 1; push_cast; ring,
      ← show Complex.exp (-(θ : ℂ) * Complex.I) * Complex.exp (-Complex.I * n * θ) =
        Complex.exp (-Complex.I * (n + 1 : ℤ) * θ) by
          rw [← Complex.exp_add]; congr 1; push_cast; ring]; ring
  have hdm := hm.deriv.continuous
  have hint1 : IntervalIntegrable (fun θ : ℝ ↦ deriv m (((ρ * Real.cos θ - t : ℝ) : ℂ)) *
      Complex.exp (-Complex.I * (n - 1 : ℤ) * θ)) volume 0 (2 * Real.pi) :=
    Continuous.intervalIntegrable (by fun_prop) 0 (2 * Real.pi)
  have hint2 : IntervalIntegrable (fun θ : ℝ ↦ deriv m (((ρ * Real.cos θ - t : ℝ) : ℂ)) *
      Complex.exp (-Complex.I * (n + 1 : ℤ) * θ)) volume 0 (2 * Real.pi) :=
    Continuous.intervalIntegrable (by fun_prop) 0 (2 * Real.pi)
  rw [show (fun r ↦ spectralLaurentCoeff m t r n) =
      fun r ↦ (2 * Real.pi : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), G (r, θ) from
        funext fun r ↦ spectralLaurentCoeff_eq_integral m t r n,
    show (spectralLaurentCoeff (deriv m) t ρ (n - 1) +
        spectralLaurentCoeff (deriv m) t ρ (n + 1)) / 2 =
      (2 * Real.pi : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), fderiv ℝ G (ρ, θ) (1, 0) from by
        rw [spectralLaurentCoeff_eq_integral, spectralLaurentCoeff_eq_integral]
        simp_rw [hpt, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_add hint1 hint2]
        push_cast; ring]
  exact (hasDerivAt_intervalIntegral_of_contDiffOn isOpen_univ hG.contDiffOn
    (subset_univ _) (x₀ := ρ) (a := 0) (b := 2 * Real.pi)).2.const_mul _

/-- First differential-recurrence identity:
`2 * ∂_ρ a(t, ρ, n) = -(∂_t a(t, ρ, n - 1) + ∂_t a(t, ρ, n + 1))`. -/
theorem two_mul_deriv_spectralLaurentCoeff_rho {m : ℂ → ℂ} (hm : Differentiable ℂ m)
    (t ρ : ℝ) (n : ℤ) :
    2 * deriv (fun r ↦ spectralLaurentCoeff m t r n) ρ =
      -(deriv (fun s ↦ spectralLaurentCoeff m s ρ (n - 1)) t +
        deriv (fun s ↦ spectralLaurentCoeff m s ρ (n + 1)) t) := by
  rw [(hasDerivAt_spectralLaurentCoeff_rho hm t ρ n).deriv,
    (hasDerivAt_spectralLaurentCoeff_t hm t ρ (n - 1)).deriv,
    (hasDerivAt_spectralLaurentCoeff_t hm t ρ (n + 1)).deriv]; ring

private lemma circleIntegrable_zpow_deriv_spectralParam {m : ℂ → ℂ} (hm : Differentiable ℂ m)
    (t ρ : ℝ) (k : ℤ) :
    CircleIntegrable (fun ζ ↦ (ζ - 0) ^ k • deriv m (spectralParam t ρ ζ)) 0 1 :=
  ContinuousOn.circleIntegrable zero_le_one fun ζ hζ ↦ by
    have hζ0 : ζ ≠ 0 := ne_of_mem_sphere hζ one_ne_zero
    exact (((continuous_sub_right (0 : ℂ)).continuousAt.zpow₀ k
      (Or.inl (by simpa using hζ0))).smul (hm.deriv.continuous.continuousAt.comp
        (by unfold spectralParam; fun_prop (disch := exact hζ0)))).continuousWithinAt

/-- Second differential-recurrence identity:
`2 * n * a(t, ρ, n) = ρ * (∂_t a(t, ρ, n + 1) - ∂_t a(t, ρ, n - 1))`. -/
theorem two_mul_int_mul_spectralLaurentCoeff {m : ℂ → ℂ} (hm : Differentiable ℂ m)
    (t ρ : ℝ) (n : ℤ) :
    2 * (n : ℂ) * spectralLaurentCoeff m t ρ n =
      (ρ : ℂ) * (deriv (fun s ↦ spectralLaurentCoeff m s ρ (n + 1)) t -
        deriv (fun s ↦ spectralLaurentCoeff m s ρ (n - 1)) t) := by
  rw [(hasDerivAt_spectralLaurentCoeff_t hm t ρ (n + 1)).deriv,
    (hasDerivAt_spectralLaurentCoeff_t hm t ρ (n - 1)).deriv]
  let g : ℂ → ℂ := fun ζ ↦ m (spectralParam t ρ ζ)
  have hg : DifferentiableOn ℂ g (eball (0 : ℂ) ⊤ \ closedBall (0 : ℂ) 0) := fun ζ hζ ↦ by
    have hζ0 : ζ ≠ 0 := by simpa using hζ.2
    exact ((hm _).comp ζ
      (by unfold spectralParam; fun_prop (disch := exact hζ0))).differentiableWithinAt
  have hder := circleLaurentCoeff_deriv hg le_rfl one_pos ENNReal.ofReal_lt_top (n - 1)
  rw [show ((n - 1 + 1 : ℤ) : ℂ) • circleLaurentCoeff g 0 1 (n - 1 + 1) =
      (n : ℂ) * spectralLaurentCoeff m t ρ n by
        rw [sub_add_cancel, smul_eq_mul, spectralLaurentCoeff_def],
    ← circleLaurentCoeff_sub_zpow_smul_apply (deriv g) 0 1 1 n] at hder
  have hcongr : circleLaurentCoeff (fun ζ ↦ (ζ - 0) ^ (1 : ℤ) • deriv g ζ) 0 1 n =
      circleLaurentCoeff (fun ζ ↦ ((ρ : ℂ) / 2) •
        ((ζ - 0) ^ (1 : ℤ) • deriv m (spectralParam t ρ ζ) -
          (ζ - 0) ^ (-1 : ℤ) • deriv m (spectralParam t ρ ζ))) 0 1 n := by
    refine circleLaurentCoeff_congr zero_le_one (fun ζ hζ ↦ ?_) n
    have hζ0 : ζ ≠ 0 := ne_of_mem_sphere hζ one_ne_zero
    have hg_at : HasDerivAt g (deriv m (spectralParam t ρ ζ) *
        ((ρ : ℂ) / 2 * (1 - ζ ^ (-2 : ℤ)))) ζ := (hm _).hasDerivAt.comp ζ
      (((((hasDerivAt_id' ζ).add (hasDerivAt_inv hζ0)).const_mul ((ρ : ℂ) / 2)).sub_const
        (t : ℂ)).congr_deriv (by
          rw [show (1 + -(ζ ^ 2)⁻¹ : ℂ) = 1 - ζ ^ (-2 : ℤ) by rw [zpow_neg, zpow_two]; ring]))
    rw [hg_at.deriv, sub_zero, zpow_one, zpow_neg_one, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, ← show ζ * ζ ^ (-2 : ℤ) = ζ⁻¹ by
        nth_rw 1 [← zpow_one ζ]; rw [← zpow_add₀ hζ0]; norm_num]; ring
  have hsplit : circleLaurentCoeff (fun ζ ↦
      (ζ - 0) ^ (1 : ℤ) • deriv m (spectralParam t ρ ζ) -
        (ζ - 0) ^ (-1 : ℤ) • deriv m (spectralParam t ρ ζ)) 0 1 n =
      spectralLaurentCoeff (deriv m) t ρ (n - 1) - spectralLaurentCoeff (deriv m) t ρ (n + 1) := by
    rw [show (fun ζ ↦ (ζ - 0) ^ (1 : ℤ) • deriv m (spectralParam t ρ ζ) -
        (ζ - 0) ^ (-1 : ℤ) • deriv m (spectralParam t ρ ζ)) = fun ζ ↦ (ζ - 0) ^ (1 : ℤ) •
          deriv m (spectralParam t ρ ζ) +
          (-fun ζ ↦ (ζ - 0) ^ (-1 : ℤ) • deriv m (spectralParam t ρ ζ)) ζ
        from funext fun _ ↦ sub_eq_add_neg _ _,
      circleLaurentCoeff_add (circleIntegrable_zpow_deriv_spectralParam hm t ρ 1)
        (circleIntegrable_zpow_deriv_spectralParam hm t ρ (-1)).neg n,
      show circleLaurentCoeff (-fun ζ ↦ (ζ - 0) ^ (-1 : ℤ) •
          deriv m (spectralParam t ρ ζ)) 0 1 n = -circleLaurentCoeff
          (fun ζ ↦ (ζ - 0) ^ (-1 : ℤ) • deriv m (spectralParam t ρ ζ)) 0 1 n from by
        rw [show (-fun ζ ↦ (ζ - 0) ^ (-1 : ℤ) • deriv m (spectralParam t ρ ζ)) =
            fun ζ ↦ (-1 : ℂ) • ((ζ - 0) ^ (-1 : ℤ) • deriv m (spectralParam t ρ ζ)) from
          funext fun _ ↦ by simp, circleLaurentCoeff_smul]; ring,
      circleLaurentCoeff_sub_zpow_smul_apply, circleLaurentCoeff_sub_zpow_smul_apply,
      sub_neg_eq_add, spectralLaurentCoeff_def, spectralLaurentCoeff_def]; ring
  rw [hcongr, circleLaurentCoeff_smul, smul_eq_mul, hsplit] at hder
  rw [mul_assoc (2 : ℂ), ← hder]; ring

end DiffRecurrence

end Papers.arxiv_2106_13252
