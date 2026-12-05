module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Caleb Deen Bastian, Grzegorz Rempala,
   Herschel Rabitz, "The Jacobi Theta Distribution", arXiv:2111.05336,
   https://arxiv.org/abs/2111.05336. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.HyperbolicSecant
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.Probability.CDF

import PaperLib.NumberTheory.Harmonic.OddHarmonic
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Trigonometric.EulerSineProd
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues

/-!
# Analytic Kernel of the Jacobi Theta Distribution

This module develops the special-function, analytic, and measure-theoretic foundation for the
Jacobi theta distribution in Lean with standard axioms, following Section 3 of Caleb Deen Bastian,
Grzegorz A. Rempala, and Herschel Rabitz, *"The Jacobi theta distribution"*, `arXiv:2111.05336`.

## Main declarations

* `Real.csch`, `Complex.csch`, `Complex.hasProd_inv_one_add_sq_div_nat_add_one_sq`,
  `Complex.tprod_inv_one_add_sq_div_nat_add_one_sq`,
  `Real.hasProd_inv_one_add_mul_div_nat_add_one_sq`,
  `Real.tprod_inv_one_add_mul_div_nat_add_one_sq`,
  `Real.hasProd_inv_one_sub_mul_div_nat_add_one_sq`,
  `Real.tprod_inv_one_sub_mul_div_nat_add_one_sq`: hyperbolic cosecant and Euler infinite products.
* `Real.riemannZeta_two_mul_eq_ofReal_tsum`, `Real.hasSum_one_div_nat_add_one_sq`,
  `Real.tsum_one_div_nat_add_one_sq`, `Real.hasSum_one_div_nat_add_one_pow_four`,
  `Real.tsum_one_div_nat_add_one_pow_four`, `Real.hasSum_one_div_nat_add_one_pow_six`,
  `Real.tsum_one_div_nat_add_one_pow_six`, `Real.hasSum_one_div_nat_add_one_pow_eight`,
  `Real.tsum_one_div_nat_add_one_pow_eight`, `Real.riemannZeta_six`, `Real.riemannZeta_eight`:
  explicit even zeta values `ζ(2)`, `ζ(4)`, `ζ(6)`, and `ζ(8)`.
* `Real.jacobiTheta2`, `Real.integrableOn_one_div_sqrt_pi_mul_exp_neg_div_sub_mul`,
  `Real.integral_one_div_sqrt_pi_mul_exp_neg_div_sub_mul`: Jacobi theta function `θ₂(z, q)` and
  Laplace transform of the heat-kernel factor.
* `ProbabilityTheory.jacobiThetaCDFReal`, `ProbabilityTheory.jacobiThetaPDFReal`,
  `ProbabilityTheory.tsum_nat_add_one_mul_add_two_rpow_sub_three_fourths`,
  `ProbabilityTheory.jacobiThetaPDF`, `ProbabilityTheory.jacobiThetaMeasure`: cumulative
  distribution function, density, and canonical probability measure on `ℝ`.

## Source correspondence

* Definition `` (`\eqref{eq:jacobi}`): `Real.jacobiTheta2`.
* Theorem `` (analytic kernel, cumulative distribution function, density, and
  Laplace transform): `ProbabilityTheory.jacobiThetaCDFReal`,
  `ProbabilityTheory.jacobiThetaPDFReal`, `ProbabilityTheory.jacobiThetaMeasure`,
  `ProbabilityTheory.cdf_jacobiThetaMeasure_eq`, and
  `ProbabilityTheory.integral_exp_neg_mul_jacobiThetaMeasure`.

## Source discrepancies

None.
-/

public section
noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Real Topology

namespace Papers.arxiv_2111_05336

/-! ### Complex hyperbolic cosecant and Euler infinite product -/

section ComplexCsch

open Complex

namespace Complex

/-- Complex hyperbolic cosecant `(sinh z)⁻¹` (recalled from
`PaperLib.Analysis.SpecialFunctions.HyperbolicSecant`). -/
abbrev csch : ℂ → ℂ := _root_.Complex.csch

theorem csch_def (z : ℂ) : csch z = (sinh z)⁻¹ := _root_.Complex.csch_def z

theorem csch_zero : csch 0 = 0 := _root_.Complex.csch_zero

theorem csch_neg (z : ℂ) : csch (-z) = -csch z := _root_.Complex.csch_neg z

private lemma summable_norm_div_nat_add_one_sq (w : ℂ) :
    Summable fun k : ℕ ↦ ‖w / ((k : ℂ) + 1) ^ 2‖ := by
  refine (((summable_nat_add_iff 1).mpr
    (Real.summable_one_div_nat_pow.mpr one_lt_two)).mul_left ‖w‖).congr fun k ↦ ?_
  rw [norm_div, norm_pow, show ‖((k : ℂ) + 1)‖ = (k : ℝ) + 1 by
    rw [show ((k : ℂ) + 1) = (((k : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]]
  push_cast; ring

/-- Complex Euler product for the hyperbolic cosecant: for `sinh (π * z) ≠ 0`,
`∏_{k ≥ 0} (1 + z^2 / (k + 1)^2)⁻¹ = π * z * csch (π * z)`. -/
theorem hasProd_inv_one_add_sq_div_nat_add_one_sq {z : ℂ} (hz : sinh (π * z) ≠ 0) :
    HasProd (fun k : ℕ ↦ (1 + z ^ 2 / ((k : ℂ) + 1) ^ 2)⁻¹) (π * z * csch (π * z)) := by
  have hpz : (π : ℂ) * z ≠ 0 := fun h0 ↦ hz (by simp [h0])
  have h_mult := multipliable_one_add_of_summable (summable_norm_div_nat_add_one_sq (z ^ 2))
  have h_sin := Complex.tendsto_euler_sin_prod (z * I)
  have h_prod_eq : (fun n : ℕ ↦
      (π : ℂ) * (z * I) * ∏ j ∈ Finset.range n, (1 - (z * I) ^ 2 / ((j : ℂ) + 1) ^ 2)) =
      fun n : ℕ ↦ ((π : ℂ) * z * ∏ j ∈ Finset.range n, (1 + z ^ 2 / ((j : ℂ) + 1) ^ 2)) * I := by
    ext n; simp_rw [show ∀ j : ℕ, (1 : ℂ) - (z * I) ^ 2 / ((j : ℂ) + 1) ^ 2 =
      1 + z ^ 2 / ((j : ℂ) + 1) ^ 2 from fun _ ↦ by rw [mul_pow, I_sq]; ring]; ring
  rw [h_prod_eq, show sin (π * (z * I)) = sinh (π * z) * I by rw [← mul_assoc, sin_mul_I]] at h_sin
  have h_sinh := (tendsto_mul_iff_of_ne_zero tendsto_const_nhds I_ne_zero).mp h_sin
  have h_tendsto : Tendsto (fun n : ℕ ↦ ∏ j ∈ Finset.range n, (1 + z ^ 2 / ((j : ℂ) + 1) ^ 2))
      atTop (𝓝 (sinh (π * z) / (π * z))) := by
    simpa [mul_div_cancel_left₀ _ hpz] using h_sinh.div_const ((π : ℂ) * z)
  convert (h_mult.hasProd_iff_tendsto_nat.mpr h_tendsto).inv₀ (div_ne_zero hz hpz) using 1
  rw [inv_div, csch_def, div_eq_mul_inv]

/-- Topological infinite product identity for `π * z * csch (π * z)` when `sinh (π * z) ≠ 0`. -/
theorem tprod_inv_one_add_sq_div_nat_add_one_sq {z : ℂ} (hz : sinh (π * z) ≠ 0) :
    ∏' k : ℕ, (1 + z ^ 2 / ((k : ℂ) + 1) ^ 2)⁻¹ = π * z * csch (π * z) :=
  (hasProd_inv_one_add_sq_div_nat_add_one_sq hz).tprod_eq

end Complex

end ComplexCsch

/-! ### Real hyperbolic cosecant, Euler products, even zeta values, and Jacobi theta function -/

open Real ProbabilityTheory

namespace Real

/-- Real hyperbolic cosecant `(sinh x)⁻¹` (recalled from
`PaperLib.Analysis.SpecialFunctions.HyperbolicSecant`). -/
abbrev csch : ℝ → ℝ := _root_.Real.csch

theorem csch_def (x : ℝ) : csch x = (sinh x)⁻¹ := _root_.Real.csch_def x

theorem csch_zero : csch 0 = 0 := _root_.Real.csch_zero

theorem csch_neg (x : ℝ) : csch (-x) = -csch x := _root_.Real.csch_neg x

private lemma sinh_pos_iff_pos {x : ℝ} : 0 < sinh x ↔ 0 < x := by
  rw [sinh_eq, div_pos_iff_of_pos_right zero_lt_two, sub_pos, exp_lt_exp]
  constructor <;> intro h <;> linarith

/-- Hyperbolic cosecant is strictly positive on `(0, ∞)`. -/
theorem csch_pos {x : ℝ} (hx : 0 < x) : 0 < csch x := inv_pos.mpr (sinh_pos_iff_pos.mpr hx)

theorem csch_pos_iff {x : ℝ} : 0 < csch x ↔ 0 < x := by rw [csch_def, inv_pos, sinh_pos_iff_pos]

private lemma summable_norm_div_nat_add_one_sq_real (c : ℝ) :
    Summable fun k : ℕ ↦ ‖c / ((k : ℝ) + 1) ^ 2‖ :=
  (((summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)).mul_left
    |c|).congr fun k ↦ by
      rw [Real.norm_eq_abs, abs_div, abs_pow, abs_of_pos (by positivity : 0 < (k : ℝ) + 1)]
      push_cast; ring

/-- Real hyperbolic Euler product: for `0 < α` and `0 < m`,
`∏_{k ≥ 0} (1 + α * m / (k + 1)^2)⁻¹ = √(α * m) * π * csch (√(α * m) * π)`. -/
theorem hasProd_inv_one_add_mul_div_nat_add_one_sq {α m : ℝ} (hα : 0 < α) (hm : 0 < m) :
    HasProd (fun k : ℕ ↦ (1 + α * m / ((k : ℝ) + 1) ^ 2)⁻¹)
      (√(α * m) * π * csch (√(α * m) * π)) := by
  set s := √(α * m)
  have hs : 0 < s := Real.sqrt_pos.mpr (mul_pos hα hm)
  have hsinh_c : Complex.sinh (π * (s : ℂ)) ≠ 0 := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_sinh]
    exact Complex.ofReal_ne_zero.mpr (sinh_pos_iff_pos.mpr (mul_pos pi_pos hs)).ne'
  have hre : Tendsto (fun t : Finset ℕ ↦ (∏ k ∈ t, (1 + (s : ℂ) ^ 2 / ((k : ℂ) + 1) ^ 2)⁻¹).re)
      atTop (𝓝 ((π : ℂ) * (s : ℂ) * Complex.csch (π * (s : ℂ))).re) :=
    (Complex.continuous_re.tendsto _).comp
      (Complex.hasProd_inv_one_add_sq_div_nat_add_one_sq hsinh_c)
  rw [show ((π : ℂ) * (s : ℂ) * Complex.csch (π * (s : ℂ))).re = s * π * csch (s * π) by
    rw [show (π : ℂ) * (s : ℂ) * Complex.csch (π * (s : ℂ)) =
      ((s * π * csch (s * π) : ℝ) : ℂ) by
        rw [mul_comm s π, Complex.ofReal_mul, Complex.ofReal_mul]
        rw [show ((csch (π * s) : ℝ) : ℂ) = Complex.csch (π * (s : ℂ)) from by
          rw [← Complex.ofReal_mul]; exact _root_.Complex.ofReal_csch (π * s)],
      Complex.ofReal_re]]
      at hre
  refine hre.congr fun t ↦ ?_
  rw [show (∏ k ∈ t, (1 + (s : ℂ) ^ 2 / ((k : ℂ) + 1) ^ 2)⁻¹) =
      ((∏ k ∈ t, (1 + α * m / ((k : ℝ) + 1) ^ 2)⁻¹ : ℝ) : ℂ) by
    rw [Complex.ofReal_prod]; refine Finset.prod_congr rfl fun _ _ ↦ ?_
    rw [← Real.sq_sqrt (mul_pos hα hm).le]; push_cast; rfl, Complex.ofReal_re]

/-- Topological infinite product identity for `√(α * m) * π * csch (√(α * m) * π)`
when `0 < α` and `0 < m`. -/
theorem tprod_inv_one_add_mul_div_nat_add_one_sq {α m : ℝ} (hα : 0 < α) (hm : 0 < m) :
    ∏' k : ℕ, (1 + α * m / ((k : ℝ) + 1) ^ 2)⁻¹ = √(α * m) * π * csch (√(α * m) * π) :=
  (hasProd_inv_one_add_mul_div_nat_add_one_sq hα hm).tprod_eq

/-- Real circular Euler product: for `0 < t`, `0 < m`, and `t * m < 1`,
`∏_{k ≥ 0} (1 - t * m / (k + 1)^2)⁻¹ = √(t * m) * π / sin (√(t * m) * π)`. -/
theorem hasProd_inv_one_sub_mul_div_nat_add_one_sq {t m : ℝ}
    (ht : 0 < t) (hm : 0 < m) (htm : t * m < 1) :
    HasProd (fun k : ℕ ↦ (1 - t * m / ((k : ℝ) + 1) ^ 2)⁻¹)
      (√(t * m) * π / sin (√(t * m) * π)) := by
  set s := √(t * m)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (mul_pos ht hm)
  have hs_lt_one : s < 1 := by
    rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_lt_sqrt (mul_pos ht hm).le htm
  have hps_pos : 0 < π * s := mul_pos pi_pos hs_pos
  have hsin_pos : 0 < sin (π * s) := sin_pos_of_pos_of_lt_pi hps_pos (by nlinarith [pi_pos])
  have h_mult := multipliable_one_sub_of_summable (summable_norm_div_nat_add_one_sq_real (t * m))
  have h_euler := Real.tendsto_euler_sin_prod s
  have hsq : s ^ 2 = t * m := Real.sq_sqrt (mul_pos ht hm).le
  simp_rw [hsq] at h_euler
  have h_tendsto : Tendsto (fun n : ℕ ↦ ∏ j ∈ Finset.range n, (1 - t * m / ((j : ℝ) + 1) ^ 2))
      atTop (𝓝 (sin (π * s) / (π * s))) := by
    simpa [mul_div_cancel_left₀ _ hps_pos.ne'] using h_euler.div_const (π * s)
  convert (h_mult.hasProd_iff_tendsto_nat.mpr h_tendsto).inv₀
    (div_ne_zero hsin_pos.ne' hps_pos.ne') using 1
  rw [inv_div, mul_comm π s]

/-- Topological infinite product identity for `√(t * m) * π / sin (√(t * m) * π)`
when `0 < t`, `0 < m`, and `t * m < 1`. -/
theorem tprod_inv_one_sub_mul_div_nat_add_one_sq {t m : ℝ}
    (ht : 0 < t) (hm : 0 < m) (htm : t * m < 1) :
    ∏' k : ℕ, (1 - t * m / ((k : ℝ) + 1) ^ 2)⁻¹ = √(t * m) * π / sin (√(t * m) * π) :=
  (hasProd_inv_one_sub_mul_div_nat_add_one_sq ht hm htm).tprod_eq

/-! ### Explicit even zeta values `ζ(2)`, `ζ(4)`, `ζ(6)`, and `ζ(8)` -/

private lemma hasSum_one_div_nat_add_one_pow_even {r : ℕ} (hr : r ≠ 0) :
    HasSum (fun k : ℕ ↦ 1 / ((k : ℝ) + 1) ^ (2 * r))
      ((-1 : ℝ) ^ (r + 1) * (2 : ℝ) ^ (2 * r - 1) * π ^ (2 * r) *
        bernoulli (2 * r) / (2 * r).factorial) := by
  simpa [Finset.sum_range_one, zero_pow (mul_ne_zero two_ne_zero hr)] using
    (hasSum_nat_add_iff' 1 (f := fun n : ℕ ↦ 1 / (n : ℝ) ^ (2 * r))).mpr (hasSum_zeta_nat hr)

/-- Bridge between `riemannZeta (2 * r)` and the real series `∑' k : ℕ, 1 / (k + 1) ^ (2 * r)`. -/
theorem riemannZeta_two_mul_eq_ofReal_tsum {r : ℕ} (hr : r ≠ 0) :
    riemannZeta (2 * r) = ((∑' k : ℕ, 1 / ((k : ℝ) + 1) ^ (2 * r) : ℝ) : ℂ) := by
  rw [(hasSum_one_div_nat_add_one_pow_even hr).tsum_eq, riemannZeta_two_mul_nat hr]; push_cast; rfl

/-- Evaluation of `∑_{k ≥ 0} 1 / (k + 1)^2 = π^2 / 6`. -/
theorem hasSum_one_div_nat_add_one_sq : HasSum (fun k : ℕ ↦ 1 / ((k : ℝ) + 1) ^ 2) (π ^ 2 / 6) := by
  simpa [Finset.sum_range_one] using
    (hasSum_nat_add_iff' 1 (f := fun n : ℕ ↦ 1 / (n : ℝ) ^ 2)).mpr hasSum_zeta_two

/-- Series identity `∑' k : ℕ, 1 / (k + 1)^2 = π^2 / 6`. -/
theorem tsum_one_div_nat_add_one_sq : (∑' k : ℕ, 1 / ((k : ℝ) + 1) ^ 2) = π ^ 2 / 6 :=
  hasSum_one_div_nat_add_one_sq.tsum_eq

/-- Evaluation of `∑_{k ≥ 0} 1 / (k + 1)^4 = π^4 / 90`. -/
theorem hasSum_one_div_nat_add_one_pow_four :
    HasSum (fun k : ℕ ↦ 1 / ((k : ℝ) + 1) ^ 4) (π ^ 4 / 90) := by
  simpa [Finset.sum_range_one] using
    (hasSum_nat_add_iff' 1 (f := fun n : ℕ ↦ 1 / (n : ℝ) ^ 4)).mpr hasSum_zeta_four

/-- Series identity `∑' k : ℕ, 1 / (k + 1)^4 = π^4 / 90`. -/
theorem tsum_one_div_nat_add_one_pow_four : (∑' k : ℕ, 1 / ((k : ℝ) + 1) ^ 4) = π ^ 4 / 90 :=
  hasSum_one_div_nat_add_one_pow_four.tsum_eq

/-- Evaluation of `∑_{k ≥ 0} 1 / (k + 1)^6 = π^6 / 945`. -/
theorem hasSum_one_div_nat_add_one_pow_six :
    HasSum (fun k : ℕ ↦ 1 / ((k : ℝ) + 1) ^ 6) (π ^ 6 / 945) := by
  simpa [Harmonic.riemannZeta_six_re] using
    Harmonic.hasSum_one_div_nat_add_one_pow (n := 6) (by decide)

/-- Series identity `∑' k : ℕ, 1 / (k + 1)^6 = π^6 / 945`. -/
theorem tsum_one_div_nat_add_one_pow_six : (∑' k : ℕ, 1 / ((k : ℝ) + 1) ^ 6) = π ^ 6 / 945 :=
  hasSum_one_div_nat_add_one_pow_six.tsum_eq

/-- Evaluation of `ζ(6) = π^6 / 945`. -/
theorem riemannZeta_six : riemannZeta 6 = (π : ℂ) ^ 6 / 945 := by
  have h := Harmonic.coe_re_riemannZeta_nat (n := 6) (by decide)
  norm_num at h
  rw [← h, Harmonic.riemannZeta_six_re]
  push_cast; rfl

/-- Evaluation of `∑_{k ≥ 0} 1 / (k + 1)^8 = π^8 / 9450`. -/
theorem hasSum_one_div_nat_add_one_pow_eight :
    HasSum (fun k : ℕ ↦ 1 / ((k : ℝ) + 1) ^ 8) (π ^ 8 / 9450) := by
  simpa [Harmonic.riemannZeta_eight_re] using
    Harmonic.hasSum_one_div_nat_add_one_pow (n := 8) (by decide)

/-- Series identity `∑' k : ℕ, 1 / (k + 1)^8 = π^8 / 9450`. -/
theorem tsum_one_div_nat_add_one_pow_eight : (∑' k : ℕ, 1 / ((k : ℝ) + 1) ^ 8) = π ^ 8 / 9450 :=
  hasSum_one_div_nat_add_one_pow_eight.tsum_eq

/-- Evaluation of `ζ(8) = π^8 / 9450`. -/
theorem riemannZeta_eight : riemannZeta 8 = (π : ℂ) ^ 8 / 9450 := by
  have h := Harmonic.coe_re_riemannZeta_nat (n := 8) (by decide)
  norm_num at h
  rw [← h, Harmonic.riemannZeta_eight_re]
  push_cast; rfl

/-! ### Jacobi theta function `θ₂(z, q)` -/

/-- Jacobi theta function
`θ₂(z, q) = 2 * q ^ (1 / 4) * ∑' k, q ^ (k * (k + 1)) * cos ((2k + 1) z)`
(recalled from `PaperLib.NumberTheory.ModularForms.RogersRamanujan.ClassInvariants`). -/
abbrev jacobiTheta2 : ℝ → ℝ → ℝ := fun z q ↦
  2 * q ^ (1 / 4 : ℝ) * ∑' k : ℕ, q ^ (k * (k + 1)) * cos ((2 * (k : ℝ) + 1) * z)

theorem jacobiTheta2_def (z q : ℝ) :
    jacobiTheta2 z q =
      2 * q ^ (1 / 4 : ℝ) * ∑' k : ℕ, q ^ (k * (k + 1)) * cos ((2 * (k : ℝ) + 1) * z) :=
  rfl

theorem jacobiTheta2_neg_left (z q : ℝ) : jacobiTheta2 (-z) q = jacobiTheta2 z q := by
  simp_rw [jacobiTheta2_def, mul_neg, cos_neg]

theorem jacobiTheta2_zero_right (z : ℝ) : jacobiTheta2 z 0 = 0 := by
  simp [jacobiTheta2]

/-- The series defining `jacobiTheta2 z q` converges absolutely for `|q| < 1`. -/
theorem summable_jacobiTheta2_term (z : ℝ) {q : ℝ} (hq : |q| < 1) :
    Summable fun k : ℕ ↦ q ^ (k * (k + 1)) * cos ((2 * (k : ℝ) + 1) * z) := by
  refine Summable.of_norm_bounded (summable_geometric_of_lt_one (abs_nonneg q) hq) fun k ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_pow]
  calc
    |q| ^ (k * (k + 1)) * |cos ((2 * (k : ℝ) + 1) * z)|
      ≤ |q| ^ (k * (k + 1)) * 1 :=
        mul_le_mul_of_nonneg_left (abs_cos_le_one _) (pow_nonneg (abs_nonneg q) _)
    _ = |q| ^ (k * (k + 1)) := mul_one _
    _ ≤ |q| ^ k :=
        pow_le_pow_of_le_one (abs_nonneg q) hq.le (Nat.le_mul_of_pos_right k (Nat.succ_pos k))

/-- At `z = 0` and `0 < q`, `jacobiTheta2 0 q = 2 * ∑' k, q ^ ((2k + 1)^2 / 4)`. -/
theorem jacobiTheta2_zero_left {q : ℝ} (hq0 : 0 < q) :
    jacobiTheta2 0 q = 2 * ∑' k : ℕ, q ^ ((2 * (k : ℝ) + 1) ^ 2 / 4) := by
  rw [jacobiTheta2_def, mul_assoc, ← tsum_mul_left]
  refine congrArg (2 * ·) (tsum_congr fun k ↦ ?_)
  rw [mul_zero, cos_zero, mul_one, ← rpow_natCast q (k * (k + 1)), ← rpow_add hq0]
  congr 1; push_cast; ring

/-- At `z = 0` and `0 < q < 1`, `jacobiTheta2 0 q` is strictly positive. -/
theorem jacobiTheta2_zero_left_pos {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    0 < jacobiTheta2 0 q := by
  rw [jacobiTheta2_def]
  have hsum : Summable fun k : ℕ ↦ q ^ (k * (k + 1)) := by
    simpa using summable_jacobiTheta2_term 0 (by rwa [abs_of_pos hq0])
  have hpos : 0 < ∑' k : ℕ, q ^ (k * (k + 1)) :=
    hsum.tsum_pos (fun k ↦ pow_nonneg hq0.le _) 0 (by simp)
  simpa using mul_pos (mul_pos zero_lt_two (rpow_pos_of_pos hq0 _)) hpos

/-! ### Laplace transform of the heat-kernel factor -/

private lemma integral_exp_neg_mul_sub_inv_sq {γ : ℝ} (hγ : 0 < γ) :
    IntegrableOn (fun s : ℝ ↦ exp (-γ ^ 2 * (s - s⁻¹) ^ 2)) (Ioi 0) ∧
      ∫ s in Ioi 0, exp (-γ ^ 2 * (s - s⁻¹) ^ 2) = √π / (2 * γ) := by
  let φ : ℝ → ℝ := fun s ↦ s - s⁻¹
  let φ' : ℝ → ℝ := fun s ↦ 1 + (s ^ 2)⁻¹
  let g : ℝ → ℝ := fun y ↦ exp (-γ ^ 2 * y ^ 2)
  have hderiv : ∀ s ∈ Ioi (0 : ℝ), HasDerivWithinAt φ (φ' s) (Ioi 0) s := fun s hs ↦ by
    convert ((hasDerivAt_id s).fun_sub (hasDerivAt_inv (mem_Ioi.mp hs).ne')).hasDerivWithinAt
      using 1
    · rfl
    · dsimp [φ']; ring
  have hinj : InjOn φ (Ioi 0) := by
    intro s (hs0 : 0 < s) t (ht0 : 0 < t) hst
    have hmul : (s - t) * (s * t + 1) = 0 := by
      have h1 : (s - s⁻¹) * (s * t) = (t - t⁻¹) * (s * t) := congrArg (· * (s * t)) hst
      have h2 : (s - s⁻¹) * (s * t) = s ^ 2 * t - t := by field_simp [hs0.ne']
      have h3 : (t - t⁻¹) * (s * t) = t ^ 2 * s - s := by field_simp [ht0.ne']
      linarith
    rcases mul_eq_zero.mp hmul with hsub | hpos
    · linarith
    · exfalso; nlinarith
  have himg : φ '' Ioi 0 = univ := by
    ext y
    simp only [mem_image, mem_Ioi, mem_univ, iff_true]
    have hlt : -y < √(y ^ 2 + 4) :=
      (neg_le_abs y).trans_lt ((sqrt_sq_eq_abs y).symm ▸ sqrt_lt_sqrt (sq_nonneg y) (by linarith))
    refine ⟨(y + √(y ^ 2 + 4)) / 2, by linarith, ?_⟩
    set s := (y + √(y ^ 2 + 4)) / 2
    have hs_pos : 0 < s := by dsimp [s]; linarith
    have hsq : s ^ 2 - 1 = y * s := by
      dsimp [s]; nlinarith [sq_sqrt (by positivity : 0 ≤ y ^ 2 + 4)]
    dsimp [φ]; field_simp [hs_pos.ne']; linarith
  have hg_int : IntegrableOn g (φ '' Ioi 0) := by
    rw [himg, integrableOn_univ]; exact integrable_exp_neg_mul_sq (sq_pos_of_pos hγ)
  have h_sum_int : IntegrableOn (fun s ↦ (1 + (s ^ 2)⁻¹) * g (φ s)) (Ioi 0) := by
    have hiff :=
      (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hderiv hinj g).mp hg_int
    refine hiff.congr_fun (fun s (hs : 0 < s) ↦ ?_) measurableSet_Ioi
    simp [φ', smul_eq_mul, abs_of_pos (by positivity : 0 < 1 + (s ^ 2)⁻¹)]
  have h_int1 : IntegrableOn (fun s ↦ g (φ s)) (Ioi 0) := by
    refine h_sum_int.mono'
      (by dsimp [g, φ]; fun_prop : Measurable fun s : ℝ ↦ g (φ s)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
    rw [Real.norm_of_nonneg (exp_pos _).le]
    have hle : (1 : ℝ) ≤ 1 + (s ^ 2)⁻¹ := le_add_of_nonneg_right (by positivity)
    nlinarith [exp_pos (-γ ^ 2 * (φ s) ^ 2)]
  have h_int2 : IntegrableOn (fun s ↦ (s ^ 2)⁻¹ * g (φ s)) (Ioi 0) := by
    refine h_sum_int.mono' (by dsimp [g, φ]; fun_prop :
        Measurable fun s : ℝ ↦ (s ^ 2)⁻¹ * g (φ s)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (exp_pos _).le)]
    nlinarith [exp_pos (-γ ^ 2 * (φ s) ^ 2)]
  refine ⟨h_int1, ?_⟩
  have h_jac := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj g
  rw [himg, setIntegral_univ, integral_gaussian (γ ^ 2), sqrt_div pi_pos.le, sqrt_sq hγ.le] at h_jac
  have h_jac_rhs : (∫ s in Ioi 0, |φ' s| • g (φ s)) =
      (∫ s in Ioi 0, g (φ s)) + ∫ s in Ioi 0, (s ^ 2)⁻¹ * g (φ s) := by
    rw [← integral_add h_int1 h_int2]
    refine setIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) ↦ ?_
    simp only [φ', smul_eq_mul, abs_of_pos (by positivity : 0 < 1 + (s ^ 2)⁻¹), add_mul, one_mul]
  have h_inv_sub : (∫ s in Ioi 0, (s ^ 2)⁻¹ * g (φ s)) = ∫ u in Ioi 0, g (φ u) := by
    rw [← integral_comp_rpow_Ioi (fun u ↦ g (φ u)) (p := (-1 : ℝ)) (by norm_num)]
    refine setIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) ↦ ?_
    have hs_rpow2 : s ^ (-1 - 1 : ℝ) = (s ^ 2)⁻¹ := by
      rw [show (-1 - 1 : ℝ) = -(2 : ℕ) by norm_num, rpow_neg hs.le, rpow_natCast]
    simp only [abs_neg, abs_one, one_mul, rpow_neg_one, hs_rpow2, smul_eq_mul]
    dsimp [g]; rw [show φ s⁻¹ = -φ s by simp [φ], neg_sq]
  rw [h_jac_rhs, h_inv_sub] at h_jac
  dsimp [g, φ] at h_jac
  rw [show √π / (2 * γ) = (√π / γ) / 2 by ring]; linarith

private lemma exp_neg_div_sub_mul_sq_eq {c α t : ℝ} (hc : 0 < c) (hα : 0 < α) (ht : 0 < t) :
    exp (-(c / (4 * t ^ 2)) - α * t ^ 2) =
      exp (-√(α * c)) *
        exp (-√(√α * (√c / 2)) ^ 2 *
          ((√((√c / 2) / √α))⁻¹ * t - ((√((√c / 2) / √α))⁻¹ * t)⁻¹) ^ 2) := by
  set a := √α; set b := √c / 2; set r := √(b / a)
  have ha : 0 < a := sqrt_pos.mpr hα
  have hb : 0 < b := by dsimp [b]; positivity
  have hr : 0 < r := sqrt_pos.mpr (div_pos hb ha)
  have ha2 : a ^ 2 = α := sq_sqrt hα.le
  have hb2 : 4 * b ^ 2 = c := by dsimp [b]; linarith [sq_sqrt hc.le]
  have hr2 : r ^ 2 = b / a := sq_sqrt (div_pos hb ha).le
  rw [← show 2 * a * b = √(α * c) by dsimp [a, b]; rw [sqrt_mul hα.le]; ring, ← exp_add,
    sq_sqrt (mul_pos ha hb).le]; congr 1
  field_simp [ht.ne', hr.ne']; rw [hr2, ← hb2, ← ha2]; field_simp [ha.ne']; ring

/-- Integrability of `x ↦ 1 / √(π * x) * exp (-(c / (4 * x)) - α * x)` on `(0, ∞)`
for `0 < c` and `0 < α`. -/
theorem integrableOn_one_div_sqrt_pi_mul_exp_neg_div_sub_mul {c α : ℝ}
    (hc : 0 < c) (hα : 0 < α) :
    IntegrableOn (fun x : ℝ ↦ 1 / √(π * x) * exp (-(c / (4 * x)) - α * x)) (Ioi 0) := by
  set a := √α; set b := √c / 2; set r := √(b / a); set γ := √(a * b)
  have ha : 0 < a := sqrt_pos.mpr hα
  have hb : 0 < b := by dsimp [b]; positivity
  have hr : 0 < r := sqrt_pos.mpr (div_pos hb ha)
  have hγ : 0 < γ := sqrt_pos.mpr (mul_pos ha hb)
  have h_scaled : IntegrableOn
      (fun t : ℝ ↦ (1 / √π) * exp (-(c / (4 * t ^ 2)) - α * t ^ 2)) (Ioi 0) := by
    have h1 : IntegrableOn
        (fun s : ℝ ↦ (1 / √π * exp (-√(α * c))) * exp (-γ ^ 2 * (s - s⁻¹) ^ 2)) (Ioi 0) :=
      (integral_exp_neg_mul_sub_inv_sq hγ).1.const_mul _
    rw [show (0 : ℝ) = r⁻¹ * 0 by simp,
      ← integrableOn_Ioi_comp_mul_left_iff _ 0 (inv_pos.mpr hr)] at h1
    exact h1.congr_fun (fun t (ht : 0 < t) ↦ by
      rw [exp_neg_div_sub_mul_sq_eq hc hα ht]; dsimp [a, b, r, γ]; ring) measurableSet_Ioi
  rw [← integrableOn_Ioi_comp_rpow_iff' _ (two_ne_zero' ℝ)]
  refine h_scaled.congr_fun (fun t (ht : 0 < t) ↦ ?_) measurableSet_Ioi
  rw [smul_eq_mul, show t ^ (2 - 1 : ℝ) = t by rw [show (2 - 1 : ℝ) = 1 by norm_num, rpow_one],
    rpow_two t, sqrt_mul pi_pos.le, sqrt_sq ht.le]
  field_simp [ht.ne', (sqrt_pos.mpr pi_pos).ne']

/-- Laplace transform of the heat-kernel factor: for `0 < c` and `0 < α`,
`∫ x in (0, ∞), 1 / √(π * x) * exp (-(c / (4 * x)) - α * x) = 1 / √α * exp (-√(α * c))`. -/
theorem integral_one_div_sqrt_pi_mul_exp_neg_div_sub_mul {c α : ℝ}
    (hc : 0 < c) (hα : 0 < α) :
    ∫ x in Ioi 0, 1 / √(π * x) * exp (-(c / (4 * x)) - α * x) =
      1 / √α * exp (-√(α * c)) := by
  set a := √α; set b := √c / 2; set r := √(b / a); set γ := √(a * b)
  have ha : 0 < a := sqrt_pos.mpr hα
  have hb : 0 < b := by dsimp [b]; positivity
  have hr : 0 < r := sqrt_pos.mpr (div_pos hb ha)
  have hγ : 0 < γ := sqrt_pos.mpr (mul_pos ha hb)
  rw [← integral_comp_rpow_Ioi_of_pos
    (g := fun x ↦ 1 / √(π * x) * exp (-(c / (4 * x)) - α * x)) two_pos]
  have h_step1 : (∫ t in Ioi 0, (2 * t ^ (2 - 1 : ℝ)) •
      (1 / √(π * t ^ (2 : ℝ)) * exp (-(c / (4 * t ^ (2 : ℝ))) - α * t ^ (2 : ℝ)))) =
      (2 / √π * exp (-√(α * c))) *
        ∫ t in Ioi 0, exp (-γ ^ 2 * (r⁻¹ * t - (r⁻¹ * t)⁻¹) ^ 2) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    rw [smul_eq_mul, show t ^ (2 - 1 : ℝ) = t by rw [show (2 - 1 : ℝ) = 1 by norm_num, rpow_one],
      rpow_two t, sqrt_mul pi_pos.le, sqrt_sq ht.le, exp_neg_div_sub_mul_sq_eq hc hα ht]
    dsimp [a, b, r, γ]; field_simp [ht.ne', (sqrt_pos.mpr pi_pos).ne']
  have h_scale := integral_comp_mul_left_Ioi
    (fun s ↦ exp (-γ ^ 2 * (s - s⁻¹) ^ 2)) 0 (inv_pos.mpr hr)
  rw [mul_zero, inv_inv, smul_eq_mul] at h_scale
  rw [h_step1, h_scale, (integral_exp_neg_mul_sub_inv_sq hγ).2]
  have hr_gamma : r / γ = 1 / a := by
    dsimp [r, γ]
    rw [← sqrt_div (div_pos hb ha).le,
      show (b / a) / (a * b) = (1 / a) ^ 2 by field_simp [ha.ne', hb.ne'],
      sqrt_sq (by positivity)]
  have h_rg : r * (√π / (2 * γ)) = √π / (2 * a) := by
    rw [show r * (√π / (2 * γ)) = √π / 2 * (r / γ) by ring, hr_gamma]; ring
  rw [h_rg]; dsimp [a]; field_simp [(sqrt_pos.mpr pi_pos).ne', ha.ne']

end Real

/-! ### Jacobi theta cumulative distribution function, density, and measure -/

namespace ProbabilityTheory

/-- Real cumulative distribution function of the Jacobi theta distribution with parameter `m`:
`√(m * π / x) * θ₂(0, exp (-m * π^2 / x))` for `0 < x`, and `0` for `x ≤ 0`. -/
def jacobiThetaCDFReal (m x : ℝ) : ℝ :=
  if 0 < x then √(m * π / x) * Real.jacobiTheta2 0 (Real.exp (-(m * π ^ 2 / x))) else 0

theorem jacobiThetaCDFReal_def (m x : ℝ) :
    jacobiThetaCDFReal m x =
      if 0 < x then √(m * π / x) * Real.jacobiTheta2 0 (Real.exp (-(m * π ^ 2 / x))) else 0 := by
  rfl

theorem jacobiThetaCDFReal_of_pos {m x : ℝ} (hx : 0 < x) :
    jacobiThetaCDFReal m x =
      √(m * π / x) * Real.jacobiTheta2 0 (Real.exp (-(m * π ^ 2 / x))) := by
  rw [jacobiThetaCDFReal_def, ite_eq_left hx]

@[simp, grind =]
theorem jacobiThetaCDFReal_of_nonpos {m x : ℝ} (hx : x ≤ 0) : jacobiThetaCDFReal m x = 0 := by
  rw [jacobiThetaCDFReal_def, ite_eq_right (not_lt.mpr hx)]

/-- Real probability density function of the Jacobi theta distribution with parameter `m`, defined
on `(0, ∞)` by the exact `θ₂` derivative formula and `0` on `(-∞, 0]`. -/
def jacobiThetaPDFReal (m x : ℝ) : ℝ :=
  if 0 < x then
    let q := Real.exp (-(m * π ^ 2 / x))
    √(m * π) / (2 * x ^ (5 / 2 : ℝ)) * (2 * m * π ^ 2 * (Real.jacobiTheta2 0 q / 4 +
      2 * q * ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ) *
        q ^ ((((k + 1) * (k + 2) : ℕ) : ℝ) - 3 / 4)) - x * Real.jacobiTheta2 0 q)
  else 0

theorem jacobiThetaPDFReal_def (m x : ℝ) :
    jacobiThetaPDFReal m x =
      if 0 < x then
        let q := Real.exp (-(m * π ^ 2 / x))
        √(m * π) / (2 * x ^ (5 / 2 : ℝ)) * (2 * m * π ^ 2 * (Real.jacobiTheta2 0 q / 4 +
          2 * q * ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ) *
            q ^ ((((k + 1) * (k + 2) : ℕ) : ℝ) - 3 / 4)) - x * Real.jacobiTheta2 0 q)
      else 0 := by rfl

theorem jacobiThetaPDFReal_of_pos {m x : ℝ} (hx : 0 < x) :
    jacobiThetaPDFReal m x =
      let q := Real.exp (-(m * π ^ 2 / x))
      √(m * π) / (2 * x ^ (5 / 2 : ℝ)) * (2 * m * π ^ 2 * (Real.jacobiTheta2 0 q / 4 +
        2 * q * ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ) *
          q ^ ((((k + 1) * (k + 2) : ℕ) : ℝ) - 3 / 4)) - x * Real.jacobiTheta2 0 q) := by
  rw [jacobiThetaPDFReal_def, ite_eq_left hx]

@[simp, grind =]
theorem jacobiThetaPDFReal_of_nonpos {m x : ℝ} (hx : x ≤ 0) : jacobiThetaPDFReal m x = 0 := by
  rw [jacobiThetaPDFReal_def, ite_eq_right (not_lt.mpr hx)]

/-- Equivalence of the `1`-indexed shifted series `(k + 1)(k + 2) q^{(k + 1)(k + 2) - 3/4}` and
the `0`-indexed series `k(k + 1) q^{k(k + 1) - 3/4}`, whose `k = 0` term vanishes. -/
theorem tsum_nat_add_one_mul_add_two_rpow_sub_three_fourths (q : ℝ) :
    (∑' k : ℕ, ((k + 1 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ) *
        q ^ ((((k + 1) * (k + 2) : ℕ) : ℝ) - 3 / 4)) =
      ∑' k : ℕ, (k : ℝ) * ((k : ℝ) + 1) * q ^ ((k : ℝ) * ((k : ℝ) + 1) - 3 / 4) := by
  let f : ℕ → ℝ := fun k ↦ (k : ℝ) * ((k : ℝ) + 1) * q ^ ((k : ℝ) * ((k : ℝ) + 1) - 3 / 4)
  rw [show (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ) *
      q ^ ((((k + 1) * (k + 2) : ℕ) : ℝ) - 3 / 4)) = fun k : ℕ ↦ f (k + 1) by
    ext k; dsimp [f]; push_cast; congr 1
    · ring
    · congr 1; ring]
  by_cases hf : Summable f
  · rw [hf.tsum_eq_zero_add]; simp [f]
  · have hf1 : ¬Summable fun k : ℕ ↦ f (k + 1) := by rwa [summable_nat_add_iff 1]
    rw [tsum_eq_zero_of_not_summable hf1, tsum_eq_zero_of_not_summable hf]

/-- Unshifted `0`-indexed representation of `jacobiThetaPDFReal m x` for `0 < x`. -/
theorem jacobiThetaPDFReal_of_pos_unshifted {m x : ℝ} (hx : 0 < x) :
    jacobiThetaPDFReal m x =
      let q := Real.exp (-(m * π ^ 2 / x))
      √(m * π) / (2 * x ^ (5 / 2 : ℝ)) * (2 * m * π ^ 2 * (Real.jacobiTheta2 0 q / 4 +
        2 * q * ∑' k : ℕ, (k : ℝ) * ((k : ℝ) + 1) * q ^ ((k : ℝ) * ((k : ℝ) + 1) - 3 / 4)) -
          x * Real.jacobiTheta2 0 q) := by
  rw [jacobiThetaPDFReal_of_pos hx]; dsimp only
  rw [tsum_nat_add_one_mul_add_two_rpow_sub_three_fourths]

/-- `jacobiThetaCDFReal m` is Borel-measurable on `ℝ`. -/
@[fun_prop] theorem measurable_jacobiThetaCDFReal (m : ℝ) : Measurable (jacobiThetaCDFReal m) := by
  unfold jacobiThetaCDFReal
  simp_rw [Real.jacobiTheta2_def]
  refine Measurable.ite measurableSet_Ioi ?_ measurable_const
  exact Measurable.mul (by fun_prop) (Measurable.mul (by fun_prop)
    (Measurable.tsum fun _ ↦ by fun_prop))

/-- `jacobiThetaPDFReal m` is Borel-measurable on `ℝ`. -/
@[fun_prop] theorem measurable_jacobiThetaPDFReal (m : ℝ) : Measurable (jacobiThetaPDFReal m) := by
  unfold jacobiThetaPDFReal
  simp_rw [Real.jacobiTheta2_def]
  refine Measurable.ite measurableSet_Ioi ?_ measurable_const
  have hm1 : Measurable fun x : ℝ ↦
      ∑' k : ℕ, Real.exp (-(m * π ^ 2 / x)) ^ (k * (k + 1)) * Real.cos ((2 * (k : ℝ) + 1) * 0) :=
    Measurable.tsum fun _ ↦ by fun_prop
  have hm2 : Measurable fun x : ℝ ↦ ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ) *
      Real.exp (-(m * π ^ 2 / x)) ^ ((((k + 1) * (k + 2) : ℕ) : ℝ) - 3 / 4) :=
    Measurable.tsum fun _ ↦ by fun_prop
  fun_prop

/-! ### Summability and Gaussian-series expansions -/

private lemma summable_exp_neg_odd_sq_mul {c : ℝ} (hc : 0 < c) :
    Summable fun k : ℕ ↦ Real.exp (-((2 * (k : ℝ) + 1) ^ 2 * c)) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ Real.exp_nonneg _) (fun k ↦ ?_)
    (summable_geometric_of_lt_one (Real.exp_nonneg (-c)) (Real.exp_lt_one_iff.mpr (by linarith)))
  rw [← Real.exp_nat_mul]; apply Real.exp_le_exp.mpr
  have hk : (k : ℝ) ≤ (2 * (k : ℝ) + 1) ^ 2 := by nlinarith
  nlinarith

private lemma mul_exp_neg_mul_le {y c : ℝ} (hc : 0 < c) :
    y * Real.exp (-(y * c)) ≤ (2 / c) * Real.exp (-(y * (c / 2))) := by
  have h1 : y * (c / 2) ≤ Real.exp (y * (c / 2)) :=
    (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp (y * (c / 2)))
  have h2 : (y * (c / 2)) * Real.exp (-(y * c)) ≤ Real.exp (-(y * (c / 2))) :=
    (mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg _)).trans_eq
      (by rw [← Real.exp_add]; congr 1; ring)
  calc
    y * Real.exp (-(y * c)) = (2 / c) * ((y * (c / 2)) * Real.exp (-(y * c))) := by
      field_simp [hc.ne']
    _ ≤ (2 / c) * Real.exp (-(y * (c / 2))) := mul_le_mul_of_nonneg_left h2 (by positivity)

private lemma summable_odd_sq_mul_exp_neg_odd_sq_mul {c : ℝ} (hc : 0 < c) :
    Summable fun k : ℕ ↦ (2 * (k : ℝ) + 1) ^ 2 * Real.exp (-((2 * (k : ℝ) + 1) ^ 2 * c)) :=
  Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun _ ↦ mul_exp_neg_mul_le hc)
    ((summable_exp_neg_odd_sq_mul (half_pos hc)).mul_left (2 / c))

private lemma summable_succ_sq_mul_exp_neg_succ_sq_mul {c : ℝ} (hc : 0 < c) :
    Summable fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-(((n + 1 : ℕ) : ℝ) ^ 2 * c)) := by
  have hgeom := (summable_geometric_of_lt_one (Real.exp_nonneg _)
    (Real.exp_lt_one_iff.mpr (by linarith : -(c / 2) < 0))).mul_left (2 / c)
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) hgeom
  refine (mul_exp_neg_mul_le hc).trans ?_
  gcongr; rw [← Real.exp_nat_mul]; apply Real.exp_le_exp.mpr
  have hn0 : (0 : ℝ) ≤ n := n.cast_nonneg
  have hn : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ 2 := by push_cast; nlinarith
  nlinarith

private lemma summable_exp_neg_succ_sq_mul {c : ℝ} (hc : 0 < c) :
    Summable fun n : ℕ ↦ Real.exp (-(((n + 1 : ℕ) : ℝ) ^ 2 * c)) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ Real.exp_nonneg _) (fun n ↦ ?_)
    (summable_succ_sq_mul_exp_neg_succ_sq_mul hc)
  have hn0 : (0 : ℝ) ≤ n := n.cast_nonneg
  have h1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ 2 := by push_cast; nlinarith
  nlinarith [Real.exp_pos (-(((n + 1 : ℕ) : ℝ) ^ 2 * c))]

/-- Expanded Gaussian-series representation of `jacobiThetaCDFReal m x` for `0 < x`. -/
theorem jacobiThetaCDFReal_eq_gaussian_tsum {m x : ℝ} (hx : 0 < x) :
    jacobiThetaCDFReal m x =
      2 * √(m * π / x) *
        ∑' k : ℕ, Real.exp (-((2 * (k : ℝ) + 1) ^ 2 * m * π ^ 2 / (4 * x))) := by
  rw [jacobiThetaCDFReal_of_pos hx, Real.jacobiTheta2_zero_left (Real.exp_pos _),
    ← mul_assoc, mul_comm √(m * π / x) 2]
  refine congrArg ((2 * √(m * π / x)) * ·) (tsum_congr fun k ↦ ?_)
  rw [← Real.exp_mul]; congr 1; ring

/-- Expanded Gaussian-series representation of `jacobiThetaPDFReal m x` for `0 < m` and `0 < x`. -/
theorem jacobiThetaPDFReal_eq_gaussian_tsum {m x : ℝ} (hm : 0 < m) (hx : 0 < x) :
    jacobiThetaPDFReal m x =
      √(m * π) / (2 * x ^ (5 / 2 : ℝ)) *
        ∑' k : ℕ, ((2 * (k : ℝ) + 1) ^ 2 * m * π ^ 2 - 2 * x) *
          Real.exp (-((2 * (k : ℝ) + 1) ^ 2 * m * π ^ 2 / (4 * x))) := by
  rw [jacobiThetaPDFReal_of_pos_unshifted hx]; dsimp only
  set q := Real.exp (-(m * π ^ 2 / x))
  set c := m * π ^ 2 / (4 * x)
  have hc : 0 < c := by dsimp [c]; positivity
  have hq_pos : 0 < q := Real.exp_pos _
  have h_pow_eq : ∀ k : ℕ, q ^ ((2 * (k : ℝ) + 1) ^ 2 / 4) =
      Real.exp (-((2 * (k : ℝ) + 1) ^ 2 * c)) := fun k ↦ by
    dsimp [q, c]; rw [← Real.exp_mul]; congr 1; ring
  have h_deriv_eq : ∀ k : ℕ,
      q * ((k : ℝ) * ((k : ℝ) + 1) * q ^ ((k : ℝ) * ((k : ℝ) + 1) - 3 / 4)) =
        (k : ℝ) * ((k : ℝ) + 1) * Real.exp (-((2 * (k : ℝ) + 1) ^ 2 * c)) := fun k ↦ by
    rw [← mul_assoc, mul_comm q _, mul_assoc,
      show q * q ^ ((k : ℝ) * ((k : ℝ) + 1) - 3 / 4) =
        q ^ ((1 : ℝ) + ((k : ℝ) * ((k : ℝ) + 1) - 3 / 4)) by
          rw [Real.rpow_add hq_pos, Real.rpow_one],
      show (1 : ℝ) + ((k : ℝ) * ((k : ℝ) + 1) - 3 / 4) = (2 * (k : ℝ) + 1) ^ 2 / 4 by ring,
      h_pow_eq k]
  have hs0 := summable_exp_neg_odd_sq_mul hc
  have hs2 := summable_odd_sq_mul_exp_neg_odd_sq_mul hc
  have hsk : Summable fun k : ℕ ↦
      (k : ℝ) * ((k : ℝ) + 1) * Real.exp (-((2 * (k : ℝ) + 1) ^ 2 * c)) :=
    ((hs2.sub hs0).mul_left (1 / 4 : ℝ)).congr fun _ ↦ by ring
  congr 1
  rw [Real.jacobiTheta2_zero_left hq_pos]
  simp_rw [h_pow_eq]
  rw [mul_assoc 2 q, ← tsum_mul_left (a := q)]
  simp_rw [h_deriv_eq]
  rw [show (2 * ∑' k : ℕ, Real.exp (-((2 * (k : ℝ) + 1) ^ 2 * c))) / 4 =
      ∑' k : ℕ, (1 / 2 : ℝ) * Real.exp (-((2 * (k : ℝ) + 1) ^ 2 * c)) by rw [tsum_mul_left]; ring,
    ← tsum_mul_left (a := (2 : ℝ)), ← (hs0.mul_left (1 / 2 : ℝ)).tsum_add (hsk.mul_left 2),
    ← tsum_mul_left (a := 2 * m * π ^ 2),
    show x * (2 * ∑' k : ℕ, Real.exp (-((2 * (k : ℝ) + 1) ^ 2 * c))) =
      ∑' k : ℕ, (2 * x) * Real.exp (-((2 * (k : ℝ) + 1) ^ 2 * c)) by rw [tsum_mul_left]; ring,
    ← (((hs0.mul_left (1 / 2 : ℝ)).add (hsk.mul_left 2)).mul_left (2 * m * π ^ 2)).tsum_sub
      (hs0.mul_left (2 * x))]
  refine tsum_congr fun k ↦ ?_
  rw [show Real.exp (-((2 * (k : ℝ) + 1) ^ 2 * m * π ^ 2 / (4 * x))) =
      Real.exp (-((2 * (k : ℝ) + 1) ^ 2 * c)) from congrArg Real.exp (by dsimp [c]; ring)]
  ring

/-! ### Poisson modular transformation identity -/

/-- Modular transformation identity for `jacobiThetaCDFReal`: for `0 < m` and `0 < x`,
`jacobiThetaCDFReal m x = 1 + 2 * ∑' n, (-1) ^ (n + 1) * exp (-(n + 1)^2 * x / m)`. -/
theorem jacobiThetaCDFReal_eq_one_add_alternating_tsum {m x : ℝ} (hm : 0 < m) (hx : 0 < x) :
    jacobiThetaCDFReal m x =
      1 + 2 * ∑' n : ℕ, (-1 : ℝ) ^ (n + 1) * Real.exp (-(((n + 1 : ℕ) : ℝ) ^ 2 * x / m)) := by
  set a_R : ℝ := x / (m * π)
  have ha_pos : 0 < a_R := by dsimp [a_R]; positivity
  have h_poisson := Complex.tsum_exp_neg_quadratic (by simpa using ha_pos : 0 < (a_R : ℂ).re)
    (-Complex.I / 2)
  let f : ℤ → ℂ := fun n ↦
    Complex.exp (-π * (a_R : ℂ) * (n : ℂ) ^ 2 + 2 * π * (-Complex.I / 2) * (n : ℂ))
  let g : ℤ → ℂ := fun n ↦
    Complex.exp (-π / (a_R : ℂ) * ((n : ℂ) + Complex.I * (-Complex.I / 2)) ^ 2)
  change (∑' n : ℤ, f n) = 1 / (a_R : ℂ) ^ (1 / 2 : ℂ) * ∑' n : ℤ, g n at h_poisson
  let term_alt : ℕ → ℝ := fun n ↦
    (-1 : ℝ) ^ (n + 1) * Real.exp (-(((n + 1 : ℕ) : ℝ) ^ 2 * x / m))
  have h_sum_alt : Summable term_alt := by
    refine Summable.of_norm_bounded (summable_exp_neg_succ_sq_mul (div_pos hx hm)) fun n ↦ ?_
    rw [Real.norm_eq_abs]; dsimp [term_alt]
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos (Real.exp_pos _),
      mul_div_assoc]
  have hf_pos : ∀ n : ℕ, f ((n : ℤ) + 1) = (term_alt n : ℂ) := fun n ↦ by
    dsimp [f, term_alt, a_R]
    have hexp_neg_pi : Complex.exp (-(π * Complex.I)) = -1 := by
      rw [Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
    rw [show -(π : ℂ) * ((x / (m * π) : ℝ) : ℂ) * (((n : ℤ) + 1 : ℤ) : ℂ) ^ 2 =
        ((-(((n + 1 : ℕ) : ℝ) ^ 2 * x / m) : ℝ) : ℂ) by
          push_cast; field_simp [Real.pi_pos.ne', hm.ne'],
      show 2 * (π : ℂ) * (-Complex.I / 2) * (((n : ℤ) + 1 : ℤ) : ℂ) =
        ((n + 1 : ℕ) : ℂ) * (-(π * Complex.I)) by push_cast; ring,
      Complex.exp_add, Complex.exp_nat_mul, hexp_neg_pi, ← Complex.ofReal_exp]
    push_cast; ring
  have hf_neg : ∀ n : ℕ, f (-((n : ℤ) + 1)) = (term_alt n : ℂ) := fun n ↦ by
    dsimp [f, term_alt, a_R]
    rw [show -(π : ℂ) * ((x / (m * π) : ℝ) : ℂ) * ((-((n : ℤ) + 1) : ℤ) : ℂ) ^ 2 =
        ((-(((n + 1 : ℕ) : ℝ) ^ 2 * x / m) : ℝ) : ℂ) by
          push_cast; field_simp [Real.pi_pos.ne', hm.ne'],
      show 2 * (π : ℂ) * (-Complex.I / 2) * ((-((n : ℤ) + 1) : ℤ) : ℂ) =
        ((n + 1 : ℕ) : ℂ) * (π * Complex.I) by push_cast; ring,
      Complex.exp_add, Complex.exp_nat_mul, Complex.exp_pi_mul_I, ← Complex.ofReal_exp]
    push_cast; ring
  have h_lhs : (∑' n : ℤ, f n) = ((1 + 2 * ∑' n : ℕ, term_alt n : ℝ) : ℂ) := by
    rw [tsum_of_add_one_of_neg_add_one
        (by simp_rw [hf_pos]; exact Complex.summable_ofReal.mpr h_sum_alt)
        (by simp_rw [hf_neg]; exact Complex.summable_ofReal.mpr h_sum_alt),
      show f 0 = 1 by simp [f]]
    simp_rw [hf_pos, hf_neg, ← Complex.ofReal_tsum]; push_cast; ring
  let term_gauss : ℕ → ℝ := fun k ↦ Real.exp (-((2 * (k : ℝ) + 1) ^ 2 * m * π ^ 2 / (4 * x)))
  have h_sum_gauss : Summable term_gauss :=
    (summable_exp_neg_odd_sq_mul (c := m * π ^ 2 / (4 * x)) (by positivity)).congr fun k ↦ by
      dsimp [term_gauss]; congr 1; ring
  have hIb : Complex.I * (-Complex.I / 2) = (1 / 2 : ℂ) := by
    calc
      Complex.I * (-Complex.I / 2) = -(Complex.I ^ 2) / 2 := by ring
      _ = 1 / 2 := by rw [Complex.I_sq]; norm_num
  have hg_pos : ∀ k : ℕ, g (k : ℤ) = (term_gauss k : ℂ) := fun k ↦ by
    dsimp [g, term_gauss, a_R]; rw [hIb, Complex.ofReal_exp]; congr 1
    push_cast; field_simp [Real.pi_pos.ne', hx.ne', hm.ne']; ring
  have hg_neg : ∀ k : ℕ, g (-((k : ℤ) + 1)) = (term_gauss k : ℂ) := fun k ↦ by
    dsimp [g, term_gauss, a_R]; rw [hIb, Complex.ofReal_exp]; congr 1
    push_cast; field_simp [Real.pi_pos.ne', hx.ne', hm.ne']; ring
  have h_rhs_sum : (∑' n : ℤ, g n) = ((2 * ∑' k : ℕ, term_gauss k : ℝ) : ℂ) := by
    rw [tsum_of_nat_of_neg_add_one
      (by simp_rw [hg_pos]; exact Complex.summable_ofReal.mpr h_sum_gauss)
      (by simp_rw [hg_neg]; exact Complex.summable_ofReal.mpr h_sum_gauss)]
    simp_rw [hg_pos, hg_neg, ← Complex.ofReal_tsum]; push_cast; ring
  have h_pref : 1 / (a_R : ℂ) ^ (1 / 2 : ℂ) = ((√(m * π / x) : ℝ) : ℂ) := by
    have hcpow : (a_R : ℂ) ^ (1 / 2 : ℂ) = ((√a_R : ℝ) : ℂ) := by
      rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow ha_pos.le]; push_cast; rfl
    have hsqrt_inv : 1 / √a_R = √(m * π / x) := by
      dsimp [a_R]
      rw [Real.sqrt_div hx.le, one_div_div, ← Real.sqrt_div (mul_pos hm Real.pi_pos).le]
    rw [hcpow, ← hsqrt_inv]; push_cast; rfl
  rw [h_lhs, h_rhs_sum, h_pref, ← Complex.ofReal_mul] at h_poisson
  have h_real := Complex.ofReal_inj.mp h_poisson
  rw [jacobiThetaCDFReal_eq_gaussian_tsum hx]
  dsimp [term_alt, term_gauss] at h_real ⊢; linarith

/-! ### Term-by-term differentiation and strict positivity of the PDF -/

/-- On `(0, ∞)`, `jacobiThetaCDFReal m` has derivative `jacobiThetaPDFReal m x` at every `x > 0`
whenever `0 < m`. -/
theorem hasDerivAt_jacobiThetaCDFReal {m x : ℝ} (hm : 0 < m) (hx : 0 < x) :
    HasDerivAt (jacobiThetaCDFReal m) (jacobiThetaPDFReal m x) x := by
  let g : ℕ → ℝ → ℝ := fun k y ↦
    2 * √(m * π) * y ^ (-1 / 2 : ℝ) * Real.exp (-((2 * (k : ℝ) + 1) ^ 2 * m * π ^ 2 / (4 * y)))
  let g' : ℕ → ℝ → ℝ := fun k y ↦
    √(m * π) / (2 * y ^ (5 / 2 : ℝ)) *
      (((2 * (k : ℝ) + 1) ^ 2 * m * π ^ 2 - 2 * y) *
        Real.exp (-((2 * (k : ℝ) + 1) ^ 2 * m * π ^ 2 / (4 * y))))
  have hg_deriv : ∀ k : ℕ, ∀ y ∈ Ioo (x / 2) (2 * x), HasDerivAt (g k) (g' k y) y := by
    intro k y hy
    have hy0 : 0 < y := by linarith [hy.1]
    set ck := (2 * (k : ℝ) + 1) ^ 2 * m * π ^ 2 / 4
    have hd1 : HasDerivAt (fun z : ℝ ↦ 2 * √(m * π) * z ^ (-1 / 2 : ℝ))
        (2 * √(m * π) * (-1 / 2 * y ^ (-1 / 2 - 1 : ℝ))) y :=
      (Real.hasDerivAt_rpow_const (p := -1 / 2) (Or.inl hy0.ne')).const_mul (2 * √(m * π))
    have hd2 : HasDerivAt (fun z : ℝ ↦ Real.exp (-(ck * z⁻¹)))
        (Real.exp (-(ck * y⁻¹)) * (ck * (y ^ 2)⁻¹)) y := by
      convert (((hasDerivAt_inv hy0.ne').const_mul (-ck)).exp) using 1
      · ext z; simp [neg_mul]
      · rw [show Real.exp (-ck * y⁻¹) = Real.exp (-(ck * y⁻¹)) from
          congrArg Real.exp (by ring)]; ring
    have hd := hd1.fun_mul hd2
    rw [show (fun z : ℝ ↦ 2 * √(m * π) * z ^ (-1 / 2 : ℝ) * Real.exp (-(ck * z⁻¹))) = g k by
      ext z; dsimp [g, ck]; congr 2; ring] at hd
    convert hd using 1; dsimp [g']
    have hy52 : 2 * y ^ (5 / 2 : ℝ) ≠ 0 := by positivity
    apply mul_right_cancel₀ hy52
    have hr1 : y ^ (-1 / 2 - 1 : ℝ) * y ^ (5 / 2 : ℝ) = y := by
      rw [← Real.rpow_add hy0, show (-1 / 2 - 1 : ℝ) + 5 / 2 = 1 by norm_num, Real.rpow_one]
    have hr2 : y ^ (-1 / 2 : ℝ) * (y ^ 2)⁻¹ * y ^ (5 / 2 : ℝ) = 1 := by
      rw [show y ^ (-1 / 2 : ℝ) * (y ^ 2)⁻¹ * y ^ (5 / 2 : ℝ) =
        (y ^ (-1 / 2 : ℝ) * y ^ (5 / 2 : ℝ)) * (y ^ 2)⁻¹ by ring, ← Real.rpow_add hy0,
        show (-1 / 2 : ℝ) + 5 / 2 = 2 by norm_num, Real.rpow_two]
      exact mul_inv_cancel₀ (pow_ne_zero 2 hy0.ne')
    rw [show (2 * (k : ℝ) + 1) ^ 2 * m * π ^ 2 = 4 * ck by dsimp [ck]; ring]
    calc
      √(m * π) / (2 * y ^ (5 / 2 : ℝ)) *
          ((4 * ck - 2 * y) * Real.exp (-((4 * ck) / (4 * y)))) * (2 * y ^ (5 / 2 : ℝ))
        = √(m * π) * ((4 * ck - 2 * y) * Real.exp (-(ck * y⁻¹))) := by
          rw [show -((4 * ck) / (4 * y)) = -(ck * y⁻¹) by ring]; field_simp [hy52]
      _ = (2 * √(m * π) * (-1 / 2 * (y ^ (-1 / 2 - 1 : ℝ) * y ^ (5 / 2 : ℝ))) *
              Real.exp (-(ck * y⁻¹)) +
            2 * √(m * π) * (y ^ (-1 / 2 : ℝ) * (y ^ 2)⁻¹ * y ^ (5 / 2 : ℝ)) * ck *
              Real.exp (-(ck * y⁻¹))) * 2 := by rw [hr1, hr2]; ring
      _ = (2 * √(m * π) * (-1 / 2 * y ^ (-1 / 2 - 1 : ℝ)) * Real.exp (-(ck * y⁻¹)) +
            2 * √(m * π) * y ^ (-1 / 2 : ℝ) * (Real.exp (-(ck * y⁻¹)) * (ck * (y ^ 2)⁻¹))) *
            (2 * y ^ (5 / 2 : ℝ)) := by ring
  set C0 := √(m * π) / (2 * (x / 2) ^ (5 / 2 : ℝ)); set c0 := m * π ^ 2 / (8 * x)
  have hc0 : 0 < c0 := by dsimp [c0]; positivity
  let u : ℕ → ℝ := fun k ↦
    C0 * (((2 * (k : ℝ) + 1) ^ 2 * m * π ^ 2 + 4 * x) * Real.exp (-((2 * (k : ℝ) + 1) ^ 2 * c0)))
  have hu : Summable u :=
    (((summable_odd_sq_mul_exp_neg_odd_sq_mul hc0).mul_left (m * π ^ 2)).add
      ((summable_exp_neg_odd_sq_mul hc0).mul_left (4 * x))).mul_left C0 |>.congr fun k ↦ by
        dsimp [u]; ring
  have hg'_bound : ∀ k : ℕ, ∀ y ∈ Ioo (x / 2) (2 * x), ‖g' k y‖ ≤ u k := by
    intro k y hy
    have hy0 : 0 < y := by linarith [hy.1]
    rw [Real.norm_eq_abs]; dsimp [g', u]
    rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < √(m * π) / (2 * y ^ (5 / 2 : ℝ))),
      abs_of_pos (Real.exp_pos _)]
    have h_pref : √(m * π) / (2 * y ^ (5 / 2 : ℝ)) ≤ C0 := by dsimp [C0]; gcongr; exact hy.1.le
    have h_poly : |(2 * (k : ℝ) + 1) ^ 2 * m * π ^ 2 - 2 * y| ≤
        (2 * (k : ℝ) + 1) ^ 2 * m * π ^ 2 + 4 * x := by
      have ha_nn : 0 ≤ (2 * (k : ℝ) + 1) ^ 2 * m * π ^ 2 := by positivity
      rw [abs_le]; constructor <;> linarith [hy.1, hy.2]
    have h_exp : Real.exp (-((2 * (k : ℝ) + 1) ^ 2 * m * π ^ 2 / (4 * y))) ≤
        Real.exp (-((2 * (k : ℝ) + 1) ^ 2 * c0)) := by
      apply Real.exp_le_exp.mpr; dsimp [c0]
      have hdiv : 1 / (8 * x) ≤ 1 / (4 * y) :=
        one_div_le_one_div_of_le (by positivity) (by linarith [hy.2])
      have ha_nn : 0 ≤ (2 * (k : ℝ) + 1) ^ 2 * m * π ^ 2 := by positivity
      have hmul := mul_le_mul_of_nonneg_left hdiv ha_nn
      linarith [show (2 * (k : ℝ) + 1) ^ 2 * m * π ^ 2 * (1 / (8 * x)) =
          (2 * (k : ℝ) + 1) ^ 2 * (m * π ^ 2 / (8 * x)) by ring,
        show (2 * (k : ℝ) + 1) ^ 2 * m * π ^ 2 * (1 / (4 * y)) =
          (2 * (k : ℝ) + 1) ^ 2 * m * π ^ 2 / (4 * y) by ring]
    exact mul_le_mul h_pref (mul_le_mul h_poly h_exp (Real.exp_nonneg _) (by positivity))
      (by positivity) (by positivity)
  have hx_mem : x ∈ Ioo (x / 2) (2 * x) := ⟨by linarith, by linarith⟩
  have hg0 : Summable fun k : ℕ ↦ g k x :=
    ((summable_exp_neg_odd_sq_mul (c := m * π ^ 2 / (4 * x)) (by positivity)).mul_left
      (2 * √(m * π) * x ^ (-1 / 2 : ℝ))).congr fun k ↦ by dsimp [g]; congr 2; ring
  have hd_tsum := hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo
    hg_deriv hg'_bound hx_mem hg0 hx_mem
  have h_eq_nhds : (fun z ↦ ∑' k : ℕ, g k z) =ᶠ[𝓝 x] jacobiThetaCDFReal m := by
    filter_upwards [Ioo_mem_nhds (by linarith : x / 2 < x) (by linarith : x < 2 * x)] with z hz
    have hz0 : 0 < z := by linarith [hz.1]
    rw [jacobiThetaCDFReal_eq_gaussian_tsum hz0]
    simp only [g, show z ^ (-1 / 2 : ℝ) = (√z)⁻¹ by
      rw [Real.sqrt_eq_rpow, show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hz0.le]]
    rw [tsum_mul_left, Real.sqrt_div (mul_pos hm Real.pi_pos).le]; ring
  rw [show (∑' k : ℕ, g' k x) = jacobiThetaPDFReal m x by
    rw [jacobiThetaPDFReal_eq_gaussian_tsum hm hx]; dsimp [g']; rw [tsum_mul_left]] at hd_tsum
  exact hd_tsum.congr_of_eventuallyEq h_eq_nhds.symm

/-- For `0 < m` and `0 < x`, `deriv (jacobiThetaCDFReal m) x = jacobiThetaPDFReal m x`. -/
theorem deriv_jacobiThetaCDFReal {m x : ℝ} (hm : 0 < m) (hx : 0 < x) :
    deriv (jacobiThetaCDFReal m) x = jacobiThetaPDFReal m x :=
  (hasDerivAt_jacobiThetaCDFReal hm hx).deriv

/-- Alternating-series representation of `jacobiThetaPDFReal m x` for `0 < m` and `0 < x`,
obtained by differentiating the modular transformation identity on `(0, ∞)`. -/
theorem jacobiThetaPDFReal_eq_alternating_tsum {m x : ℝ} (hm : 0 < m) (hx : 0 < x) :
    jacobiThetaPDFReal m x =
      2 / m * ∑' n : ℕ, (-1 : ℝ) ^ n * ((n + 1 : ℕ) : ℝ) ^ 2 *
        Real.exp (-(((n + 1 : ℕ) : ℝ) ^ 2 * x / m)) := by
  let h : ℕ → ℝ → ℝ := fun n y ↦
    (-1 : ℝ) ^ (n + 1) * Real.exp (-(((n + 1 : ℕ) : ℝ) ^ 2 * y / m))
  let h' : ℕ → ℝ → ℝ := fun n y ↦
    (1 / m) * ((-1 : ℝ) ^ n * ((n + 1 : ℕ) : ℝ) ^ 2 *
      Real.exp (-(((n + 1 : ℕ) : ℝ) ^ 2 * y / m)))
  have hh_deriv : ∀ n : ℕ, ∀ y ∈ Ioi (x / 2), HasDerivAt (h n) (h' n y) y := by
    intro n y _
    convert (((hasDerivAt_id y).const_mul (-(((n + 1 : ℕ) : ℝ) ^ 2 / m))).exp).const_mul
      ((-1 : ℝ) ^ (n + 1)) using 1
    · ext z; dsimp [h]; congr 2; ring
    · dsimp [h']
      rw [pow_succ (-1 : ℝ) n, show Real.exp (-(((n + 1 : ℕ) : ℝ) ^ 2 / m) * y) =
          Real.exp (-(((n + 1 : ℕ) : ℝ) ^ 2 * y / m)) from congrArg Real.exp (by ring)]
      ring
  set c0 := x / (2 * m)
  have hc0 : 0 < c0 := by dsimp [c0]; positivity
  let u : ℕ → ℝ := fun n ↦
    (1 / m) * (((n + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-(((n + 1 : ℕ) : ℝ) ^ 2 * c0)))
  have hu : Summable u := (summable_succ_sq_mul_exp_neg_succ_sq_mul hc0).mul_left (1 / m)
  have hh'_bound : ∀ n : ℕ, ∀ y ∈ Ioi (x / 2), ‖h' n y‖ ≤ u n := by
    intro n y (hy : x / 2 < y)
    rw [Real.norm_eq_abs]; dsimp [h', u]
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (one_div_pos.mpr hm), abs_pow, abs_neg, abs_one,
      one_pow, one_mul, abs_of_nonneg (sq_nonneg _), abs_of_pos (Real.exp_pos _)]
    gcongr; dsimp [c0]
    have hdiv : x / (2 * m) ≤ y / m := by
      rw [show x / (2 * m) = (x / 2) / m by ring]; exact div_le_div_of_nonneg_right hy.le hm.le
    nlinarith [mul_le_mul_of_nonneg_left hdiv (sq_nonneg ((n + 1 : ℕ) : ℝ)),
      show ((n + 1 : ℕ) : ℝ) ^ 2 * (y / m) = ((n + 1 : ℕ) : ℝ) ^ 2 * y / m by ring]
  have hx_mem : x ∈ Ioi (x / 2) := by simp; linarith
  have hh0 : Summable fun n : ℕ ↦ h n x := by
    refine Summable.of_norm_bounded (summable_exp_neg_succ_sq_mul (div_pos hx hm)) fun n ↦ ?_
    rw [Real.norm_eq_abs]; dsimp [h]
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos (Real.exp_pos _),
      mul_div_assoc]
  have hd_tsum := hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioi isPreconnected_Ioi
    hh_deriv hh'_bound hx_mem hh0 hx_mem
  have hd_full : HasDerivAt (fun y ↦ 1 + 2 * ∑' n : ℕ, h n y) (2 * ∑' n : ℕ, h' n x) x := by
    have h_add := (hasDerivAt_const x (1 : ℝ)).fun_add (hd_tsum.const_mul 2)
    rwa [zero_add] at h_add
  have h_eq_nhds : (fun y ↦ 1 + 2 * ∑' n : ℕ, h n y) =ᶠ[𝓝 x] jacobiThetaCDFReal m := by
    filter_upwards [Ioi_mem_nhds (by linarith : x / 2 < x)] with y (hy : x / 2 < y)
    exact (jacobiThetaCDFReal_eq_one_add_alternating_tsum hm (by linarith)).symm
  rw [(hasDerivAt_jacobiThetaCDFReal hm hx).unique (hd_full.congr_of_eventuallyEq h_eq_nhds.symm)]
  dsimp [h']; rw [tsum_mul_left]; ring

private lemma mul_exp_neg_mul_strictAnti {s t u : ℝ} (hs : 1 ≤ s) (hst : s < t) (hu : 1 ≤ u) :
    t * Real.exp (-t * u) < s * Real.exp (-s * u) := by
  set d := t - s
  have hd : 0 < d := sub_pos.mpr hst
  have hdu : 0 < d * u := mul_pos hd (by linarith)
  have hs0 : 0 < s := by linarith
  have h1 : t / s ≤ 1 + d := by
    rw [show t = s + d by dsimp [d]; ring, add_div, div_self hs0.ne']
    linarith [div_le_self hd.le hs]
  have h2 : 1 + d ≤ 1 + d * u := by nlinarith
  have h3 : 1 + d * u < Real.exp (d * u) := by
    have hhalf : 1 + d * u / 2 ≤ Real.exp (d * u / 2) := by
      linarith [Real.add_one_le_exp (d * u / 2)]
    calc
      1 + d * u < 1 + d * u + (d * u) ^ 2 / 4 := by linarith [sq_pos_of_pos hdu]
      _ = (1 + d * u / 2) * (1 + d * u / 2) := by ring
      _ ≤ Real.exp (d * u / 2) * Real.exp (d * u / 2) :=
          mul_le_mul hhalf hhalf (by linarith) (Real.exp_nonneg _)
      _ = Real.exp (d * u) := by rw [← Real.exp_add]; congr 1; ring
  have hmul : t < s * Real.exp ((t - s) * u) := by
    linarith [(div_lt_iff₀ hs0).mp (h1.trans_lt (h2.trans_lt h3))]
  calc
    t * Real.exp (-t * u)
      < (s * Real.exp ((t - s) * u)) * Real.exp (-t * u) :=
        mul_lt_mul_of_pos_right hmul (Real.exp_pos _)
    _ = s * Real.exp (-s * u) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring

/-- Strict positivity of `jacobiThetaPDFReal m x` for all `0 < m` and `0 < x`. -/
theorem jacobiThetaPDFReal_pos {m x : ℝ} (hm : 0 < m) (hx : 0 < x) :
    0 < jacobiThetaPDFReal m x := by
  by_cases hsmall : x ≤ m * π ^ 2 / 2
  · rw [jacobiThetaPDFReal_eq_gaussian_tsum hm hx]
    refine mul_pos (by positivity) ?_
    let a : ℕ → ℝ := fun k ↦
      ((2 * (k : ℝ) + 1) ^ 2 * m * π ^ 2 - 2 * x) *
        Real.exp (-((2 * (k : ℝ) + 1) ^ 2 * m * π ^ 2 / (4 * x)))
    have ha_sum : Summable a := by
      set c := m * π ^ 2 / (4 * x)
      have hc : 0 < c := by dsimp [c]; positivity
      refine (((summable_odd_sq_mul_exp_neg_odd_sq_mul hc).mul_left (m * π ^ 2)).sub
        ((summable_exp_neg_odd_sq_mul hc).mul_left (2 * x))).congr fun k ↦ ?_
      dsimp [a]
      rw [show Real.exp (-((2 * (k : ℝ) + 1) ^ 2 * m * π ^ 2 / (4 * x))) =
          Real.exp (-((2 * (k : ℝ) + 1) ^ 2 * c)) from congrArg Real.exp (by dsimp [c]; ring)]
      ring
    have ha_nonneg : ∀ k : ℕ, 0 ≤ a k := fun k ↦ by
      dsimp [a]; refine mul_nonneg ?_ (Real.exp_nonneg _)
      have hk0 : (0 : ℝ) ≤ k := k.cast_nonneg
      have hk1 : (1 : ℝ) ≤ (2 * (k : ℝ) + 1) ^ 2 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_right hk1 (by positivity : 0 ≤ m * π ^ 2)]
    have ha1_pos : 0 < a 1 := by
      dsimp [a]; refine mul_pos ?_ (Real.exp_pos _)
      have hm_pos : 0 < m * π ^ 2 := by positivity
      norm_num; linarith
    exact ha1_pos.trans_le (le_hasSum ha_sum.hasSum 1 fun j _ ↦ ha_nonneg j)
  · push Not at hsmall
    have hpi : 2 < π ^ 2 := by nlinarith [Real.pi_gt_three]
    have hmx : m ≤ x := by nlinarith
    rw [jacobiThetaPDFReal_eq_alternating_tsum hm hx]
    set u := x / m
    have hu1 : 1 ≤ u := (one_le_div hm).mpr hmx
    let b : ℕ → ℝ := fun n ↦
      (-1 : ℝ) ^ n * ((n + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-(((n + 1 : ℕ) : ℝ) ^ 2 * u))
    have hb_eq : (fun n : ℕ ↦ (-1 : ℝ) ^ n * ((n + 1 : ℕ) : ℝ) ^ 2 *
        Real.exp (-(((n + 1 : ℕ) : ℝ) ^ 2 * x / m))) = b := by
      ext n; dsimp [b, u]; rw [mul_div_assoc]
    rw [hb_eq]
    have hb_sum : Summable b := by
      refine Summable.of_norm_bounded
        (summable_succ_sq_mul_exp_neg_succ_sq_mul (by linarith : 0 < u)) fun n ↦ ?_
      rw [Real.norm_eq_abs]; dsimp [b]
      rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_nonneg (sq_nonneg _), abs_of_pos (Real.exp_pos _)]
    have he := hb_sum.comp_injective (mul_right_injective₀ (two_ne_zero' ℕ))
    have ho := hb_sum.comp_injective
      ((add_left_injective 1).comp (mul_right_injective₀ (two_ne_zero' ℕ)))
    rw [(he.hasSum.even_add_odd ho.hasSum).tsum_eq.trans (he.hasSum.add ho.hasSum).tsum_eq.symm]
    have hpair_pos : ∀ j : ℕ, 0 < b (2 * j) + b (2 * j + 1) := fun j ↦ by
      have hj0 : (0 : ℝ) ≤ j := j.cast_nonneg
      set s := ((2 * j + 1 : ℕ) : ℝ) ^ 2
      set t := ((2 * j + 1 + 1 : ℕ) : ℝ) ^ 2
      have hs1 : 1 ≤ s := by dsimp [s]; push_cast; nlinarith
      have hst : s < t := by dsimp [s, t]; push_cast; nlinarith
      have hanti := mul_exp_neg_mul_strictAnti hs1 hst hu1
      have hb_even : b (2 * j) = s * Real.exp (-s * u) := by
        dsimp [b, s]; rw [Even.neg_one_pow ⟨j, by ring⟩, one_mul, neg_mul]
      have hb_odd : b (2 * j + 1) = -(t * Real.exp (-t * u)) := by
        dsimp [b, t]; rw [Odd.neg_one_pow ⟨j, rfl⟩, neg_one_mul, neg_mul, neg_mul]
      rw [hb_even, hb_odd]; linarith
    exact mul_pos (div_pos zero_lt_two hm)
      ((hpair_pos 0).trans_le (le_hasSum (he.add ho).hasSum 0 fun j _ ↦ (hpair_pos j).le))

/-- Nonnegativity of `jacobiThetaPDFReal m x` for all `x : ℝ` when `0 < m`. -/
theorem jacobiThetaPDFReal_nonneg {m : ℝ} (hm : 0 < m) (x : ℝ) : 0 ≤ jacobiThetaPDFReal m x := by
  rcases le_or_gt x 0 with hx | hx
  · simp [hx]
  · exact (jacobiThetaPDFReal_pos hm hx).le

/-! ### Boundary limits, continuity, monotonicity, and FTC normalization -/

/-- As `x → 0⁺`, `jacobiThetaCDFReal m x → 0` for `0 < m`. -/
theorem tendsto_jacobiThetaCDFReal_nhdsGT_zero {m : ℝ} (hm : 0 < m) :
    Tendsto (jacobiThetaCDFReal m) (𝓝[>] 0) (𝓝 0) := by
  have h_upper : Tendsto (fun x : ℝ ↦
      (4 / √π / (1 - Real.exp (-1))) * Real.exp (-(m * π ^ 2 / (8 * x)))) (𝓝[>] 0) (𝓝 0) := by
    have h_neg : Tendsto (fun x : ℝ ↦ -(m * π ^ 2 / (8 * x))) (𝓝[>] 0) atBot :=
      (tendsto_neg_atTop_atBot.comp
        (Tendsto.const_mul_atTop (by positivity : 0 < m * π ^ 2 / 8)
          tendsto_inv_nhdsGT_zero)).congr fun _ ↦ by simp only [Function.comp_apply]; ring
    simpa only [Function.comp_def, mul_zero] using
      (Real.tendsto_exp_atBot.comp h_neg).const_mul (4 / √π / (1 - Real.exp (-1)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_upper ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    rw [jacobiThetaCDFReal_of_pos hx]
    exact mul_nonneg (Real.sqrt_nonneg _) (Real.jacobiTheta2_zero_left_pos (Real.exp_pos _)
      (Real.exp_lt_one_iff.mpr (neg_neg_of_pos (by positivity)))).le
  · filter_upwards [Ioo_mem_nhdsGT (by positivity : 0 < m * π ^ 2)] with x ⟨hx0, hx1⟩
    rw [jacobiThetaCDFReal_eq_gaussian_tsum hx0]
    set u := m * π ^ 2 / (4 * x)
    have hu_pos : 0 < u := by dsimp [u]; positivity
    have h4u : 1 ≤ 4 * u := by
      dsimp [u]
      linarith [(one_le_div hx0).mpr hx1.le, show 4 * (m * π ^ 2 / (4 * x)) = m * π ^ 2 / x by ring]
    have he1 : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    have h_tsum_le : (∑' k : ℕ, Real.exp (-((2 * (k : ℝ) + 1) ^ 2 * u))) ≤
        Real.exp (-u) / (1 - Real.exp (-1)) := by
      have hs_rhs := (hasSum_geometric_of_lt_one (Real.exp_nonneg (-1)) he1).mul_left
        (Real.exp (-u))
      rw [← div_eq_mul_inv] at hs_rhs
      refine hasSum_le (fun k ↦ ?_) (summable_exp_neg_odd_sq_mul hu_pos).hasSum hs_rhs
      rw [← Real.exp_nat_mul, ← Real.exp_add]; apply Real.exp_le_exp.mpr
      have hk0 : (0 : ℝ) ≤ k := k.cast_nonneg
      have hk : 1 + 4 * (k : ℝ) ≤ (2 * (k : ℝ) + 1) ^ 2 := by nlinarith
      nlinarith
    have h_sqrt_u : √u * Real.exp (-u) ≤ Real.exp (-(u / 2)) := by
      have h_lin : √u ≤ 1 + u / 2 := by nlinarith [sq_nonneg (√u - 1), Real.sq_sqrt hu_pos.le]
      have h_exp : 1 + u / 2 ≤ Real.exp (u / 2) := by linarith [Real.add_one_le_exp (u / 2)]
      calc
        √u * Real.exp (-u) ≤ Real.exp (u / 2) * Real.exp (-u) :=
          mul_le_mul_of_nonneg_right (h_lin.trans h_exp) (Real.exp_nonneg _)
        _ = Real.exp (-(u / 2)) := by rw [← Real.exp_add]; congr 1; ring
    rw [show (∑' k : ℕ, Real.exp (-((2 * (k : ℝ) + 1) ^ 2 * m * π ^ 2 / (4 * x)))) =
        ∑' k : ℕ, Real.exp (-((2 * (k : ℝ) + 1) ^ 2 * u)) from
          tsum_congr fun k ↦ by dsimp [u]; congr 1; ring,
      show 2 * √(m * π / x) = (4 / √π) * √u by
        rw [show m * π / x = (4 / π) * u by dsimp [u]; field_simp [Real.pi_pos.ne'],
          Real.sqrt_mul (by positivity), Real.sqrt_div (by positivity),
          show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]; ring]
    have h1_sub : 0 < 1 - Real.exp (-1) := sub_pos.mpr he1
    calc
      4 / √π * √u * ∑' k : ℕ, Real.exp (-((2 * (k : ℝ) + 1) ^ 2 * u))
        ≤ 4 / √π * √u * (Real.exp (-u) / (1 - Real.exp (-1))) :=
          mul_le_mul_of_nonneg_left h_tsum_le (by positivity)
      _ = (4 / √π / (1 - Real.exp (-1))) * (√u * Real.exp (-u)) := by ring
      _ ≤ (4 / √π / (1 - Real.exp (-1))) * Real.exp (-(u / 2)) :=
          mul_le_mul_of_nonneg_left h_sqrt_u (by positivity)
      _ = (4 / √π / (1 - Real.exp (-1))) * Real.exp (-(m * π ^ 2 / (8 * x))) := by
          congr 2; dsimp [u]; ring

/-- As `x → +∞`, `jacobiThetaCDFReal m x → 1` for `0 < m`. -/
theorem tendsto_jacobiThetaCDFReal_atTop {m : ℝ} (hm : 0 < m) :
    Tendsto (jacobiThetaCDFReal m) atTop (𝓝 1) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h_upper : Tendsto (fun x : ℝ ↦ (2 / (1 - Real.exp (-1))) * Real.exp (-(x / m)))
      atTop (𝓝 0) := by
    have h_bot : Tendsto (fun x : ℝ ↦ -(x / m)) atTop atBot :=
      (tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_div_const hm)).congr fun _ ↦ rfl
    simpa only [Function.comp_def, mul_zero] using
      (Real.tendsto_exp_atBot.comp h_bot).const_mul (2 / (1 - Real.exp (-1)))
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ h_upper
  filter_upwards [Ici_mem_atTop m] with x (hmx : m ≤ x)
  have hx : 0 < x := hm.trans_le hmx
  rw [jacobiThetaCDFReal_eq_one_add_alternating_tsum hm hx, add_sub_cancel_left,
    Real.norm_eq_abs, abs_mul, abs_of_pos zero_lt_two]
  have hu1 : 1 ≤ x / m := (one_le_div hm).mpr hmx
  have he1 : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hs_norm : Summable fun n : ℕ ↦
      ‖(-1 : ℝ) ^ (n + 1) * Real.exp (-(((n + 1 : ℕ) : ℝ) ^ 2 * x / m))‖ :=
    (summable_exp_neg_succ_sq_mul (div_pos hx hm)).congr fun n ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_pos (Real.exp_pos _), mul_div_assoc]
  have h_norm_le := norm_tsum_le_tsum_norm hs_norm
  rw [Real.norm_eq_abs] at h_norm_le
  have hs_geom := (hasSum_geometric_of_lt_one (Real.exp_nonneg (-1)) he1).mul_left
    (Real.exp (-(x / m)))
  rw [← div_eq_mul_inv] at hs_geom
  have h_tsum_le : (∑' n : ℕ,
      ‖(-1 : ℝ) ^ (n + 1) * Real.exp (-(((n + 1 : ℕ) : ℝ) ^ 2 * x / m))‖) ≤
      Real.exp (-(x / m)) / (1 - Real.exp (-1)) := by
    refine hasSum_le (fun n ↦ ?_) hs_norm.hasSum hs_geom
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_pos (Real.exp_pos _), ← Real.exp_nat_mul, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hn0 : (0 : ℝ) ≤ n := n.cast_nonneg
    have hn1 : ((n + 1 : ℕ) : ℝ) ^ 2 - 1 ≥ (n : ℝ) := by push_cast; nlinarith
    nlinarith [show ((n + 1 : ℕ) : ℝ) ^ 2 * (x / m) = ((n + 1 : ℕ) : ℝ) ^ 2 * x / m by ring]
  calc
    2 * |∑' n : ℕ, (-1 : ℝ) ^ (n + 1) * Real.exp (-(((n + 1 : ℕ) : ℝ) ^ 2 * x / m))|
      ≤ 2 * (Real.exp (-(x / m)) / (1 - Real.exp (-1))) :=
        mul_le_mul_of_nonneg_left (h_norm_le.trans h_tsum_le) zero_le_two
    _ = 2 / (1 - Real.exp (-1)) * Real.exp (-(x / m)) := by ring

/-- As `x → -∞`, `jacobiThetaCDFReal m x → 0`. -/
theorem tendsto_jacobiThetaCDFReal_atBot (m : ℝ) :
    Tendsto (jacobiThetaCDFReal m) atBot (𝓝 0) :=
  tendsto_const_nhds.congr' <| by
    filter_upwards [Iic_mem_atBot 0] with _ hx using (jacobiThetaCDFReal_of_nonpos hx).symm

/-- Continuity of `jacobiThetaCDFReal m` on the entire real line for `0 < m`. -/
theorem continuous_jacobiThetaCDFReal {m : ℝ} (hm : 0 < m) :
    Continuous (jacobiThetaCDFReal m) := by
  rw [continuous_iff_continuousAt]; intro x
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · refine (continuous_const : Continuous fun _ : ℝ ↦ (0 : ℝ)).continuousAt.congr ?_
    filter_upwards [Iio_mem_nhds hx] with _ hy using (jacobiThetaCDFReal_of_nonpos hy.le).symm
  · rw [continuousAt_iff_continuous_left_right]
    have h0 : jacobiThetaCDFReal m 0 = 0 := jacobiThetaCDFReal_of_nonpos le_rfl
    refine ⟨(continuous_const : Continuous fun _ : ℝ ↦ (0 : ℝ)).continuousWithinAt.congr
      (fun _ hy ↦ jacobiThetaCDFReal_of_nonpos hy) h0, ?_⟩
    rw [← continuousWithinAt_Ioi_iff_Ici, ContinuousWithinAt, h0]
    exact tendsto_jacobiThetaCDFReal_nhdsGT_zero hm
  · exact (hasDerivAt_jacobiThetaCDFReal hm hx).continuousAt

/-- Strict monotonicity of `jacobiThetaCDFReal m` on `[0, ∞)` for `0 < m`. -/
theorem strictMonoOn_jacobiThetaCDFReal {m : ℝ} (hm : 0 < m) :
    StrictMonoOn (jacobiThetaCDFReal m) (Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0) (continuous_jacobiThetaCDFReal hm).continuousOn
    fun x hx ↦ ?_
  rw [interior_Ici] at hx; rw [deriv_jacobiThetaCDFReal hm hx]; exact jacobiThetaPDFReal_pos hm hx

/-- Monotonicity of `jacobiThetaCDFReal m` on `ℝ` for `0 < m`. -/
theorem monotone_jacobiThetaCDFReal {m : ℝ} (hm : 0 < m) : Monotone (jacobiThetaCDFReal m) := by
  intro x y hxy; rcases le_or_gt x 0 with hx | hx
  · rcases le_or_gt y 0 with hy | hy
    · simp [hx, hy]
    · rw [jacobiThetaCDFReal_of_nonpos hx, ← jacobiThetaCDFReal_of_nonpos (m := m) le_rfl]
      exact (strictMonoOn_jacobiThetaCDFReal hm self_mem_Ici hy.le hy).le
  · exact (strictMonoOn_jacobiThetaCDFReal hm).monotoneOn hx.le (hx.trans_le hxy).le hxy

/-- Strict positivity `0 < jacobiThetaCDFReal m x` for `0 < m` and `0 < x`. -/
theorem jacobiThetaCDFReal_pos {m x : ℝ} (hm : 0 < m) (hx : 0 < x) :
    0 < jacobiThetaCDFReal m x := by
  rw [← jacobiThetaCDFReal_of_nonpos (m := m) le_rfl]
  exact strictMonoOn_jacobiThetaCDFReal hm self_mem_Ici hx.le hx

/-- Nonnegativity `0 ≤ jacobiThetaCDFReal m x` for `0 < m` and all `x : ℝ`. -/
theorem jacobiThetaCDFReal_nonneg {m : ℝ} (hm : 0 < m) (x : ℝ) : 0 ≤ jacobiThetaCDFReal m x := by
  rcases le_or_gt x 0 with hx | hx
  · simp [hx]
  · exact (jacobiThetaCDFReal_pos hm hx).le

/-- Upper bound `jacobiThetaCDFReal m x ≤ 1` for `0 < m` and all `x : ℝ`. -/
theorem jacobiThetaCDFReal_le_one {m : ℝ} (hm : 0 < m) (x : ℝ) : jacobiThetaCDFReal m x ≤ 1 :=
  (monotone_jacobiThetaCDFReal hm).ge_of_tendsto (tendsto_jacobiThetaCDFReal_atTop hm) x

/-- Strict upper bound `jacobiThetaCDFReal m x < 1` for `0 < m` and `0 < x`. -/
theorem jacobiThetaCDFReal_lt_one {m x : ℝ} (hm : 0 < m) (hx : 0 < x) :
    jacobiThetaCDFReal m x < 1 :=
  (strictMonoOn_jacobiThetaCDFReal hm hx.le (by linarith : (0 : ℝ) ≤ x + 1)
    (by linarith)).trans_le (jacobiThetaCDFReal_le_one hm (x + 1))

/-- Integrability of `jacobiThetaPDFReal m` on `ℝ` for `0 < m`. -/
theorem integrable_jacobiThetaPDFReal {m : ℝ} (hm : 0 < m) :
    Integrable (jacobiThetaPDFReal m) := by
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
  exact ((integrableOn_zero (s := Iic (0 : ℝ))).congr_fun
      (fun _ hx ↦ (jacobiThetaPDFReal_of_nonpos hx).symm) measurableSet_Iic).union
    (integrableOn_Ioi_deriv_of_nonneg (continuous_jacobiThetaCDFReal hm).continuousWithinAt
      (fun x hx ↦ hasDerivAt_jacobiThetaCDFReal hm hx)
      (fun x hx ↦ (jacobiThetaPDFReal_pos hm hx).le) (tendsto_jacobiThetaCDFReal_atTop hm))

/-- For `0 < m`, `∫ t in Ioi 0, jacobiThetaPDFReal m t = 1`. -/
theorem integral_Ioi_jacobiThetaPDFReal {m : ℝ} (hm : 0 < m) :
    ∫ t in Ioi 0, jacobiThetaPDFReal m t = 1 := by
  simpa using integral_Ioi_of_hasDerivAt_of_nonneg
    (continuous_jacobiThetaCDFReal hm).continuousWithinAt
    (fun x hx ↦ hasDerivAt_jacobiThetaCDFReal hm hx)
    (fun x hx ↦ (jacobiThetaPDFReal_pos hm hx).le) (tendsto_jacobiThetaCDFReal_atTop hm)

/-- Total-mass normalization: `∫ t, jacobiThetaPDFReal m t = 1` for `0 < m`. -/
theorem integral_jacobiThetaPDFReal {m : ℝ} (hm : 0 < m) :
    ∫ t, jacobiThetaPDFReal m t = 1 := by
  have hint := integrable_jacobiThetaPDFReal hm
  rw [← setIntegral_univ, ← Iic_union_Ioi (a := (0 : ℝ)),
    setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
      hint.integrableOn hint.integrableOn, integral_Ioi_jacobiThetaPDFReal hm,
    setIntegral_congr_fun measurableSet_Iic fun _ ht ↦ jacobiThetaPDFReal_of_nonpos ht]
  simp

/-- Fundamental theorem of calculus for the Jacobi theta density:
`∫ t in Iic x, jacobiThetaPDFReal m t = jacobiThetaCDFReal m x` for all `x : ℝ` when `0 < m`. -/
theorem integral_Iic_jacobiThetaPDFReal {m : ℝ} (hm : 0 < m) (x : ℝ) :
    ∫ t in Iic x, jacobiThetaPDFReal m t = jacobiThetaCDFReal m x := by
  rcases le_or_gt x 0 with hx | hx
  · rw [jacobiThetaCDFReal_of_nonpos hx, setIntegral_congr_fun measurableSet_Iic
      fun t (ht : t ≤ x) ↦ jacobiThetaPDFReal_of_nonpos (ht.trans hx)]; simp
  · have hint := integrable_jacobiThetaPDFReal hm
    have h_tail : ∫ t in Ioi x, jacobiThetaPDFReal m t = 1 - jacobiThetaCDFReal m x :=
      integral_Ioi_of_hasDerivAt_of_nonneg (continuous_jacobiThetaCDFReal hm).continuousWithinAt
        (fun y hy ↦ hasDerivAt_jacobiThetaCDFReal hm (hx.trans hy))
        (fun y hy ↦ (jacobiThetaPDFReal_pos hm (hx.trans hy)).le)
        (tendsto_jacobiThetaCDFReal_atTop hm)
    have h_tot := integral_jacobiThetaPDFReal hm
    rw [← setIntegral_univ, ← Iic_union_Ioi (a := x), setIntegral_union (Iic_disjoint_Ioi le_rfl)
      measurableSet_Ioi hint.integrableOn hint.integrableOn, h_tail] at h_tot
    linarith

/-! ### Laplace transforms of the CDF and PDF -/

/-- Laplace transform of `jacobiThetaCDFReal m` on `(0, ∞)` for `0 < m` and `0 < α`. -/
theorem integral_Ioi_exp_neg_mul_jacobiThetaCDFReal {m α : ℝ} (hm : 0 < m) (hα : 0 < α) :
    ∫ x in Ioi 0, Real.exp (-α * x) * jacobiThetaCDFReal m x =
      √(m / α) * π * Real.csch (√(α * m) * π) := by
  let F : ℕ → ℝ → ℝ := fun k x ↦ (2 * √m * π) *
    (1 / √(π * x) * Real.exp (-(((2 * (k : ℝ) + 1) ^ 2 * m * π ^ 2) / (4 * x)) - α * x))
  have hF_eq : ∀ x ∈ Ioi (0 : ℝ),
      Real.exp (-α * x) * jacobiThetaCDFReal m x = ∑' k : ℕ, F k x := by
    intro x (hx : 0 < x)
    rw [jacobiThetaCDFReal_eq_gaussian_tsum hx, ← mul_assoc, ← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_; dsimp [F]
    have hpref : 2 * √(m * π / x) = 2 * √m * π * (1 / √(π * x)) := by
      rw [Real.sqrt_div (mul_pos hm Real.pi_pos).le, Real.sqrt_mul hm.le,
        Real.sqrt_mul Real.pi_pos.le]
      field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne', (Real.sqrt_pos.mpr hx).ne']
      rw [Real.sq_sqrt Real.pi_pos.le]
    have hexp : Real.exp (-α * x) * Real.exp (-((2 * (k : ℝ) + 1) ^ 2 * m * π ^ 2 / (4 * x))) =
        Real.exp (-(((2 * (k : ℝ) + 1) ^ 2 * m * π ^ 2) / (4 * x)) - α * x) := by
      rw [← Real.exp_add]; congr 1; ring
    calc
      Real.exp (-α * x) * (2 * √(m * π / x)) *
          Real.exp (-((2 * (k : ℝ) + 1) ^ 2 * m * π ^ 2 / (4 * x)))
        = (2 * √(m * π / x)) *
            (Real.exp (-α * x) * Real.exp (-((2 * (k : ℝ) + 1) ^ 2 * m * π ^ 2 / (4 * x)))) := by
          ring
      _ = 2 * √m * π * (1 / √(π * x) *
            Real.exp (-(((2 * (k : ℝ) + 1) ^ 2 * m * π ^ 2) / (4 * x)) - α * x)) := by
          rw [hpref, hexp]; ring
  have hF_int : ∀ k : ℕ, IntegrableOn (F k) (Ioi 0) := fun k ↦
    (Real.integrableOn_one_div_sqrt_pi_mul_exp_neg_div_sub_mul
      (by positivity : 0 < (2 * (k : ℝ) + 1) ^ 2 * m * π ^ 2) hα).const_mul (2 * √m * π)
  set w := √(α * m) * π
  have hw : 0 < w := by dsimp [w]; positivity
  have hF_val : ∀ k : ℕ, ∫ x in Ioi 0, F k x =
      (2 * √(m / α) * π) * Real.exp (-((2 * (k : ℝ) + 1) * w)) := fun k ↦ by
    set ck := (2 * (k : ℝ) + 1) ^ 2 * m * π ^ 2; dsimp [F]
    rw [integral_const_mul,
      Real.integral_one_div_sqrt_pi_mul_exp_neg_div_sub_mul (by positivity) hα,
      show √(α * ck) = (2 * (k : ℝ) + 1) * w by
        dsimp [ck, w]
        rw [show α * ((2 * (k : ℝ) + 1) ^ 2 * m * π ^ 2) =
            (α * m) * ((2 * (k : ℝ) + 1) * π) ^ 2 by ring, Real.sqrt_mul (mul_pos hα hm).le,
          Real.sqrt_sq (by positivity : 0 ≤ (2 * (k : ℝ) + 1) * π)]; ring,
      ← mul_assoc, show 2 * √m * π * (1 / √α) = 2 * √(m / α) * π by rw [Real.sqrt_div hm.le]; ring]
  have hF_norm_val : ∀ k : ℕ, ∫ x in Ioi 0, ‖F k x‖ = ∫ x in Ioi 0, F k x := fun k ↦
    setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ by
      dsimp [F]; exact Real.norm_of_nonneg (by positivity)
  have h_geom := (hasSum_geometric_of_lt_one (Real.exp_nonneg (-2 * w))
    (Real.exp_lt_one_iff.mpr (by linarith))).mul_left (Real.exp (-w))
  have h_geom_congr : ∀ k : ℕ, Real.exp (-((2 * (k : ℝ) + 1) * w)) =
      Real.exp (-w) * (Real.exp (-2 * w)) ^ k := fun k ↦ by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
  have hF_sum : Summable fun k : ℕ ↦ ∫ x in Ioi 0, ‖F k x‖ :=
    (h_geom.summable.mul_left (2 * √(m / α) * π)).congr fun k ↦ by
      rw [hF_norm_val k, hF_val k, h_geom_congr k]
  rw [setIntegral_congr_fun measurableSet_Ioi hF_eq,
    ← integral_tsum_of_summable_integral_norm hF_int hF_sum,
    show (fun k : ℕ ↦ ∫ x in Ioi 0, F k x) =
      fun k ↦ (2 * √(m / α) * π) * (Real.exp (-w) * (Real.exp (-2 * w)) ^ k) from
        funext fun k ↦ by rw [hF_val k, h_geom_congr k],
    tsum_mul_left, h_geom.tsum_eq]
  have hcsch : Real.exp (-w) * (1 - Real.exp (-2 * w))⁻¹ = Real.csch w / 2 := by
    rw [Real.csch_def, Real.sinh_eq]
    have hexp_ne : Real.exp w ≠ 0 := (Real.exp_pos w).ne'
    have hlt : (Real.exp w)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (Real.one_lt_exp_iff.mpr hw)
    have hsinh_ne : Real.exp w - (Real.exp w)⁻¹ ≠ 0 := by linarith [Real.one_lt_exp_iff.mpr hw]
    have h1_ne : 1 - (Real.exp w)⁻¹ * (Real.exp w)⁻¹ ≠ 0 := by
      nlinarith [inv_pos.mpr (Real.exp_pos w)]
    rw [show Real.exp (-2 * w) = Real.exp (-w) * Real.exp (-w) by
      rw [← Real.exp_add]; congr 1; ring, Real.exp_neg w]
    field_simp [hexp_ne, hsinh_ne, h1_ne]
  rw [hcsch]; ring

/-- Laplace transform of `jacobiThetaPDFReal m` on `(0, ∞)` for `0 < m` and `0 < α`. -/
theorem integral_Ioi_exp_neg_mul_jacobiThetaPDFReal {m α : ℝ} (hm : 0 < m) (hα : 0 < α) :
    ∫ x in Ioi 0, Real.exp (-α * x) * jacobiThetaPDFReal m x =
      √(α * m) * π * Real.csch (√(α * m) * π) := by
  let u : ℝ → ℝ := fun x ↦ Real.exp (-α * x)
  let u' : ℝ → ℝ := fun x ↦ -α * Real.exp (-α * x)
  have hu : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt u (u' x) x := fun x _ ↦ by
    simpa [u, u', mul_comm] using ((hasDerivAt_id x).const_mul (-α)).exp
  have hv : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt (jacobiThetaCDFReal m) (jacobiThetaPDFReal m x) x :=
    fun _ hx ↦ hasDerivAt_jacobiThetaCDFReal hm hx
  have huv' : IntegrableOn (u * jacobiThetaPDFReal m) (Ioi 0) := by
    refine (integrable_jacobiThetaPDFReal hm).integrableOn.mono'
      (((measurable_id.const_mul (-α)).exp.mul
        (measurable_jacobiThetaPDFReal m)).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
    change ‖u x * jacobiThetaPDFReal m x‖ ≤ jacobiThetaPDFReal m x
    rw [Real.norm_of_nonneg (mul_nonneg (by dsimp [u]; positivity)
      (jacobiThetaPDFReal_nonneg hm x))]
    exact mul_le_of_le_one_left (jacobiThetaPDFReal_nonneg hm x)
      (Real.exp_le_one_iff.mpr (by nlinarith))
  have hu'v : IntegrableOn (u' * jacobiThetaCDFReal m) (Ioi 0) := by
    refine ((exp_neg_integrableOn_Ioi 0 hα).const_mul α).mono'
      ((((measurable_id.const_mul (-α)).exp.const_mul (-α)).mul
        (measurable_jacobiThetaCDFReal m)).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _
    change ‖u' x * jacobiThetaCDFReal m x‖ ≤ α * Real.exp (-α * x)
    rw [Real.norm_eq_abs]; dsimp [u']
    rw [abs_mul, abs_mul, abs_neg, abs_of_pos hα, abs_of_pos (Real.exp_pos _),
      abs_of_nonneg (jacobiThetaCDFReal_nonneg hm x)]
    exact mul_le_of_le_one_right (by positivity) (jacobiThetaCDFReal_le_one hm x)
  have h_zero : Tendsto (u * jacobiThetaCDFReal m) (𝓝[>] 0) (𝓝 0) := by
    have hu0 : Tendsto u (𝓝[>] 0) (𝓝 1) := by
      simpa [u] using ((by dsimp [u]; fun_prop : Continuous u).tendsto 0).mono_left
        nhdsWithin_le_nhds
    change Tendsto (fun x ↦ u x * jacobiThetaCDFReal m x) (𝓝[>] 0) (𝓝 0)
    simpa using hu0.mul (tendsto_jacobiThetaCDFReal_nhdsGT_zero hm)
  have h_infty : Tendsto (u * jacobiThetaCDFReal m) atTop (𝓝 0) := by
    change Tendsto (fun x ↦ u x * jacobiThetaCDFReal m x) atTop (𝓝 0)
    simpa [u] using (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hα))).mul
        (tendsto_jacobiThetaCDFReal_atTop hm)
  have hibp := integral_Ioi_mul_deriv_eq_deriv_mul hu hv huv' hu'v h_zero h_infty
  dsimp [u, u'] at hibp
  rw [hibp, show 0 - 0 - (∫ x in Ioi 0, (-α * Real.exp (-α * x)) * jacobiThetaCDFReal m x) =
      α * ∫ x in Ioi 0, Real.exp (-α * x) * jacobiThetaCDFReal m x by
    rw [show (fun x : ℝ ↦ (-α * Real.exp (-α * x)) * jacobiThetaCDFReal m x) =
        fun x : ℝ ↦ (-α) * (Real.exp (-α * x) * jacobiThetaCDFReal m x) by ext x; ring,
      integral_const_mul]; ring,
    integral_Ioi_exp_neg_mul_jacobiThetaCDFReal hm hα, ← mul_assoc, ← mul_assoc,
    show α * √(m / α) = √(α * m) by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ α * √(m / α)), mul_pow,
        Real.sq_sqrt (div_pos hm hα).le]; congr 1; field_simp [hα.ne']]

/-! ### Canonical `ℝ≥0∞` density and `jacobiThetaMeasure` -/

/-- `ℝ≥0∞`-valued probability density of the Jacobi theta distribution. -/
def jacobiThetaPDF (m x : ℝ) : ℝ≥0∞ := ENNReal.ofReal (jacobiThetaPDFReal m x)

theorem jacobiThetaPDF_def (m x : ℝ) :
    jacobiThetaPDF m x = ENNReal.ofReal (jacobiThetaPDFReal m x) := by rfl

@[simp, grind =]
theorem jacobiThetaPDF_of_nonpos {m x : ℝ} (hx : x ≤ 0) : jacobiThetaPDF m x = 0 := by
  simp [jacobiThetaPDF, hx]

/-- `jacobiThetaPDF m` is Borel-measurable into `ℝ≥0∞`. -/
@[fun_prop]
theorem measurable_jacobiThetaPDF (m : ℝ) : Measurable (jacobiThetaPDF m) :=
  (measurable_jacobiThetaPDFReal m).ennreal_ofReal

/-- The `ℝ≥0∞` Jacobi theta density integrates to `1` for `0 < m`. -/
@[simp]
theorem lintegral_jacobiThetaPDF_eq_one {m : ℝ} (hm : 0 < m) : ∫⁻ x, jacobiThetaPDF m x = 1 := by
  dsimp [jacobiThetaPDF]
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_jacobiThetaPDFReal hm)
      (Eventually.of_forall (jacobiThetaPDFReal_nonneg hm)),
    integral_jacobiThetaPDFReal hm, ENNReal.ofReal_one]

/-- Canonical measure of the Jacobi theta distribution with parameter `m`:
`volume.withDensity (jacobiThetaPDF m)` when `0 < m`, and `0` when `m ≤ 0`. -/
def jacobiThetaMeasure (m : ℝ) : Measure ℝ :=
  if 0 < m then volume.withDensity (jacobiThetaPDF m) else 0

theorem jacobiThetaMeasure_def (m : ℝ) :
    jacobiThetaMeasure m = if 0 < m then volume.withDensity (jacobiThetaPDF m) else 0 := by rfl

theorem jacobiThetaMeasure_of_pos {m : ℝ} (hm : 0 < m) :
    jacobiThetaMeasure m = volume.withDensity (jacobiThetaPDF m) := by
  rw [jacobiThetaMeasure_def, ite_eq_left hm]

@[simp, grind =]
theorem jacobiThetaMeasure_of_nonpos {m : ℝ} (hm : m ≤ 0) : jacobiThetaMeasure m = 0 := by
  rw [jacobiThetaMeasure_def, ite_eq_right (not_lt.mpr hm)]

/-- For `0 < m`, `jacobiThetaMeasure m` is a probability measure on `ℝ`. -/
theorem isProbabilityMeasure_jacobiThetaMeasure {m : ℝ} (hm : 0 < m) :
    IsProbabilityMeasure (jacobiThetaMeasure m) where
  measure_univ := by
    rw [jacobiThetaMeasure_of_pos hm, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ, lintegral_jacobiThetaPDF_eq_one hm]

/-- `jacobiThetaMeasure m` assigns measure zero to singletons. -/
instance instNullSingletonClassJacobiThetaMeasure (m : ℝ) :
    NullSingletonClass (jacobiThetaMeasure m) where
  measure_singleton x := by
    by_cases hm : 0 < m
    · rw [jacobiThetaMeasure_of_pos hm, withDensity_apply _ (measurableSet_singleton x),
        setLIntegral_measure_zero {x} _ (measure_singleton x)]
    · simp [jacobiThetaMeasure_of_nonpos (not_lt.mp hm)]

/-- `jacobiThetaMeasure m` is supported on `(0, ∞)` almost everywhere when `0 < m`. -/
theorem ae_pos_jacobiThetaMeasure {m : ℝ} (hm : 0 < m) : ∀ᵐ x ∂jacobiThetaMeasure m, 0 < x := by
  rw [ae_iff, show {x : ℝ | ¬0 < x} = Iic 0 by ext x; simp, jacobiThetaMeasure_of_pos hm,
    withDensity_apply _ measurableSet_Iic,
    setLIntegral_congr_fun measurableSet_Iic fun _ (hx : _ ≤ 0) ↦ jacobiThetaPDF_of_nonpos hx,
    lintegral_zero]

/-- The cumulative distribution function of `jacobiThetaMeasure m` equals `jacobiThetaCDFReal m`
when `0 < m`. -/
theorem cdf_jacobiThetaMeasure_eq {m : ℝ} (hm : 0 < m) (x : ℝ) :
    cdf (jacobiThetaMeasure m) x = jacobiThetaCDFReal m x := by
  have : IsProbabilityMeasure (jacobiThetaMeasure m) := isProbabilityMeasure_jacobiThetaMeasure hm
  rw [cdf_eq_real, jacobiThetaMeasure_of_pos hm, measureReal_def,
    withDensity_apply _ measurableSet_Iic, ← integral_Iic_jacobiThetaPDFReal hm x]
  exact (integral_eq_lintegral_of_nonneg_ae
    (Eventually.of_forall fun y ↦ jacobiThetaPDFReal_nonneg hm y)
    (measurable_jacobiThetaPDFReal m).aestronglyMeasurable).symm

/-- Bochner integration against `jacobiThetaMeasure m` (`0 < m`) reduces to integration against
`jacobiThetaPDFReal m` over `(0, ∞)`. -/
theorem integral_jacobiThetaMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℝ} (hm : 0 < m) (g : ℝ → E) :
    ∫ x, g x ∂jacobiThetaMeasure m = ∫ x in Ioi 0, jacobiThetaPDFReal m x • g x := by
  rw [jacobiThetaMeasure_of_pos hm,
    integral_withDensity_eq_integral_toReal_smul (measurable_jacobiThetaPDF m)
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  simp_rw [show ∀ x : ℝ, (jacobiThetaPDF m x).toReal = jacobiThetaPDFReal m x from fun x ↦
    ENNReal.toReal_ofReal (jacobiThetaPDFReal_nonneg hm x)]
  have h_ind : (fun x : ℝ ↦ jacobiThetaPDFReal m x • g x) =
      (Ioi (0 : ℝ)).indicator (fun x : ℝ ↦ jacobiThetaPDFReal m x • g x) := by
    ext x; rcases le_or_gt x 0 with hx | hx
    · rw [indicator_of_notMem (by simp [hx]), jacobiThetaPDFReal_of_nonpos hx, zero_smul]
    · rw [indicator_of_mem (mem_Ioi.mpr hx)]
  conv_lhs => rw [h_ind]; exact integral_indicator measurableSet_Ioi

/-- Laplace transform of `jacobiThetaMeasure m` for `0 < m` and `0 < α`:
`∫ x, exp (-α * x) ∂jacobiThetaMeasure m = √(α * m) * π * csch (√(α * m) * π)`. -/
theorem integral_exp_neg_mul_jacobiThetaMeasure {m : ℝ} (hm : 0 < m) {α : ℝ} (hα : 0 < α) :
    ∫ x, Real.exp (-α * x) ∂jacobiThetaMeasure m =
      √(α * m) * π * Real.csch (√(α * m) * π) := by
  rw [integral_jacobiThetaMeasure hm]
  simp_rw [smul_eq_mul, mul_comm (jacobiThetaPDFReal m _) _]
  exact integral_Ioi_exp_neg_mul_jacobiThetaPDFReal hm hα

/-- Value of the Laplace transform of `jacobiThetaMeasure m` at `α = 0` when `0 < m`. -/
theorem integral_exp_neg_zero_mul_jacobiThetaMeasure {m : ℝ} (hm : 0 < m) :
    ∫ x, Real.exp (-0 * x) ∂jacobiThetaMeasure m = 1 := by
  have : IsProbabilityMeasure (jacobiThetaMeasure m) := isProbabilityMeasure_jacobiThetaMeasure hm
  simp

end ProbabilityTheory

end Papers.arxiv_2111_05336

end
