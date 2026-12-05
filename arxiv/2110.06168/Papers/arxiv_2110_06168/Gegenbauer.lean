module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Karanasos, A. Paraskevopoulos,
   T. Magdalinos, and A. Canepa, "A unified theory for ARMA models with varying coefficients:
   One solution fits all", arXiv:2110.06168 (v1), https://arxiv.org/abs/2110.06168. Original
   paper copyright (c) 2021 M. Karanasos, A. Paraskevopoulos, T. Magdalinos, and A. Canepa,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md. -/

public import PaperLib.Analysis.OrthogonalPolynomials.GegenbauerClassical

import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.PSeries

/-!
# Gegenbauer Functions as Banded Hessenbergians

Formalizes Section 3.4 ("Gegenbauer Functions as Hessenbergians") of Karanasos, Paraskevopoulos,
Magdalinos, and Canepa (`arXiv:2110.06168v1`):

1. **Gegenbauer coefficients and three-term recurrence**: defines `gegenbauerCoeff d phi j` via
   the classical ultraspherical polynomials `Polynomial.gegenbauerPoly ℝ d j` evaluated at `phi`,
   and derives `c₀ = 1`, `c₁ = 2 * phi * d`, and the second-order difference equation
   `c_j = 2 * phi * ((d - 1) / j + 1) * c_{j - 1} - (2 * (d - 1) / j + 1) * c_{j - 2}` for
   `j ≥ 2`.
2. **Analytic generating function and boundary divergence**: establishes
   `HasSum (fun j ↦ gegenbauerCoeff d phi j * z ^ j) ((1 - 2 * phi * z + z ^ 2) ^ (-d))` for
   all `d : ℝ`, `|phi| ≤ 1`, and `|z| < 1` via complex binomial series and Cauchy products, along
   with coefficient uniqueness, uniform coefficient bounds `|c_j| ≤ 1` for `0 < d < 1 / 2`, and
   divergence at `(phi, z) = (1, 1)` for `0 < d`.
3. **Banded Hessenbergian (tridiagonal) representations**: defines the Gegenbauer AR(2)
   coefficients `gegenbauerArCoeff`, the principal tridiagonal matrix `gegenbauerPrincipalMatrix`
   (`ξ(j, 1)`), the shifted submatrix `gegenbauerSubMatrix` (`ξ(j, 2)`), the second fundamental
   matrix `gegenbauerSecondFundMatrix` (`ξ^(2)(j, 1) = -d * ξ(j, 2)`), and the single
   `(j - 1) × (j - 1)` tridiagonal matrix `gegenbauerSingleMatrix`, proving both the two-term
   principal-determinant formula and the single-determinant representation for all `j ≥ 2`.

## Main declarations

All declarations below live in `namespace Papers.arxiv_2110_06168`:

* `gegenbauerCoeff`, `gegenbauerCoeff_zero`, `gegenbauerCoeff_one`, `gegenbauerCoeff_two`,
  `gegenbauerCoeff_add_two`, `gegenbauerCoeff_recurrence`.
* `hasSum_gegenbauerCoeff_mul_pow`, `tsum_gegenbauerCoeff_mul_pow`, `eq_gegenbauerCoeff_of_hasSum`,
  `gegenbauerCoeff_one_strictAnti`, `abs_gegenbauerCoeff_le_one`,
  `gegenbauer_example_generating_and_bound`, `gegenbauerCoeff_one_ge_div`,
  `not_summable_gegenbauerCoeff_one_at_one`.
* `gegenbauerArCoeff`, `gegenbauerPrincipalMatrix`, `gegenbauerSubMatrix`,
  `gegenbauerSecondFundMatrix`, `det_gegenbauerSecondFundMatrix`.
* `gegenbauerCoeff_eq_principal_det_sub`, `gegenbauerCoeff_eq_principal_det_add_second`,
  `gegenbauerSingleMatrix`, `gegenbauerCoeff_eq_single_det`.

## Source correspondence

* `TimeVarying_Sept21.tex` (`arXiv:2110.06168v1`), Section 3.4:
  - Example 2: `hasSum_gegenbauerCoeff_mul_pow`,
    `eq_gegenbauerCoeff_of_hasSum`, `gegenbauer_example_generating_and_bound`.
  - Equation: `gegenbauerCoeff_add_two`, `gegenbauerCoeff_recurrence`.
  - Proposition 2: `gegenbauerPrincipalMatrix`, `gegenbauerSubMatrix`,
    `gegenbauerSecondFundMatrix`, `det_gegenbauerSecondFundMatrix`,
    `gegenbauerCoeff_eq_principal_det_sub`, `gegenbauerCoeff_eq_principal_det_add_second`.
  - Corollary 1: `gegenbauerSingleMatrix`, `gegenbauerCoeff_eq_single_det`.

## Formalization Notes

* In Example 2 (`\label{ex. Gegenbauer}`, `arXiv:2110.06168v1`), the power-series identity
  `(1 - 2 * phi * z + z ^ 2) ^ (-d) = ∑_{j=0}^∞ c_j z^j` is stated for `|z| ≤ 1`, `|phi| ≤ 1`,
  and `0 < d < 1 / 2`. On the boundary `|z| = 1`, at `phi = 1` and `z = 1` (or `phi = -1` and
  `z = -1`), `1 - 2 * phi * z + z ^ 2 = 0` so `(1 - 2 * phi * z + z ^ 2) ^ (-d)` is singular and
  the series diverges because `c_j^(d)(1) ≥ 2d / j` for `j ≥ 1`
  (`not_summable_gegenbauerCoeff_one_at_one`). The identity holds unconditionally on the open disk
  `|z| < 1` for all `|phi| ≤ 1` and all `d : ℝ` (`hasSum_gegenbauerCoeff_mul_pow`).
-/

@[expose] public section

noncomputable section

open Finset

namespace Papers.arxiv_2110_06168

/-! ### 1. Gegenbauer Coefficients and Three-Term Recurrence -/

section Coefficients

/-- The `j`-th Gegenbauer (ultraspherical) coefficient `c_j^{(d)}(phi)`, defined via the
classical Gegenbauer polynomial `Polynomial.gegenbauerPoly ℝ d j` evaluated at `phi`. -/
def gegenbauerCoeff (d phi : ℝ) (j : ℕ) : ℝ :=
  (Polynomial.gegenbauerPoly ℝ d j).eval phi

/-- Definitional expansion of `gegenbauerCoeff`. -/
theorem gegenbauerCoeff_def (d phi : ℝ) (j : ℕ) :
    gegenbauerCoeff d phi j = (Polynomial.gegenbauerPoly ℝ d j).eval phi := rfl

@[simp, grind =]
theorem gegenbauerCoeff_zero (d phi : ℝ) : gegenbauerCoeff d phi 0 = 1 := by
  simp [gegenbauerCoeff_def]

@[simp, grind =]
theorem gegenbauerCoeff_one (d phi : ℝ) : gegenbauerCoeff d phi 1 = 2 * phi * d := by
  simp [gegenbauerCoeff_def]; ring

/-- Explicit degree-two Gegenbauer coefficient `c₂ = 2 d (d + 1) phi² - d`. -/
theorem gegenbauerCoeff_two (d phi : ℝ) :
    gegenbauerCoeff d phi 2 = 2 * d * (d + 1) * phi ^ 2 - d := by
  rw [gegenbauerCoeff_def, Polynomial.gegenbauerPoly_add_two]
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.gegenbauerPoly_one, Polynomial.gegenbauerPoly_zero,
    Nat.cast_zero, zero_add, mul_one]
  ring

/-- Three-term recurrence for `gegenbauerCoeff` in shifted `n + 2` form:
`c_{n+2} = 2 * phi * ((d - 1) / (n + 2) + 1) * c_{n+1} - (2 * (d - 1) / (n + 2) + 1) * c_n`. -/
theorem gegenbauerCoeff_add_two (d phi : ℝ) (n : ℕ) :
    gegenbauerCoeff d phi (n + 2) =
      2 * phi * ((d - 1) / ((n : ℝ) + 2) + 1) * gegenbauerCoeff d phi (n + 1) -
        (2 * (d - 1) / ((n : ℝ) + 2) + 1) * gegenbauerCoeff d phi n := by
  rw [gegenbauerCoeff_def, gegenbauerCoeff_def, gegenbauerCoeff_def]
  have hrec := Polynomial.eval_gegenbauerPoly_recurrence ℝ d n phi
  have hn2 : (n : ℝ) + 2 ≠ 0 := by positivity
  field_simp [hn2]
  linear_combination -hrec

/-- Second-order linear difference equation for `gegenbauerCoeff` (`j ≥ 2`):
`c_j = 2 * phi * ((d - 1) / j + 1) * c_{j - 1} - (2 * (d - 1) / j + 1) * c_{j - 2}`. -/
theorem gegenbauerCoeff_recurrence (d phi : ℝ) {j : ℕ} (hj : 2 ≤ j) :
    gegenbauerCoeff d phi j =
      2 * phi * ((d - 1) / (j : ℝ) + 1) * gegenbauerCoeff d phi (j - 1) -
        (2 * (d - 1) / (j : ℝ) + 1) * gegenbauerCoeff d phi (j - 2) := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, j = n + 2 := ⟨j - 2, by omega⟩
  rw [show n + 2 - 1 = n + 1 by omega, show n + 2 - 2 = n by omega]
  simpa only [Nat.cast_add, Nat.cast_ofNat] using gegenbauerCoeff_add_two d phi n

end Coefficients

/-! ### 2. Generating Function Expansion and Boundary Divergence -/

section GeneratingFunction

private lemma one_sub_two_mul_add_sq_pos {phi z : ℝ} (hphi : |phi| ≤ 1) (hz : |z| < 1) :
    0 < 1 - 2 * phi * z + z ^ 2 := by
  have hphiz : phi * z ≤ |z| := (le_abs_self _).trans <| by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right hphi (abs_nonneg z)).trans_eq (one_mul _)
  have hsq : (1 - |z|) ^ 2 = 1 - 2 * |z| + z ^ 2 := by rw [sub_sq, sq_abs]; ring
  nlinarith [sq_pos_of_pos (sub_pos.mpr hz)]

private lemma cpow_binomial_unit (d θ z : ℝ) (hz : |z| < 1) :
    HasSum (fun n : ℕ ↦ Ring.choose ((d : ℂ) + (n : ℂ) - 1) n *
        (Complex.exp (↑θ * Complex.I) * (z : ℂ)) ^ n)
        (1 / (1 - Complex.exp (↑θ * Complex.I) * (z : ℂ)) ^ (d : ℂ)) ∧
      Summable (fun n : ℕ ↦ ‖Ring.choose ((d : ℂ) + (n : ℂ) - 1) n *
        (Complex.exp (↑θ * Complex.I) * (z : ℂ)) ^ n‖) := by
  let w : ℂ := Complex.exp (↑θ * Complex.I) * (z : ℂ)
  have hw_norm : ‖w‖ = |z| := by simp [w, Complex.norm_exp_ofReal_mul_I]
  have hw_ball : w ∈ Metric.eball (0 : ℂ) 1 := by
    rw [Metric.mem_eball, edist_dist, dist_zero_right, hw_norm]
    exact ENNReal.ofReal_lt_one.mpr hz
  let p : FormalMultilinearSeries ℂ ℂ ℂ :=
    FormalMultilinearSeries.ofScalars ℂ fun n : ℕ ↦ Ring.choose ((d : ℂ) + (n : ℂ) - 1) n
  have hp := Complex.one_div_one_sub_cpow_hasFPowerSeriesOnBall_zero (d : ℂ)
  let rz : NNReal := ⟨|z|, abs_nonneg z⟩
  have hrz : (rz : ENNReal) < p.radius :=
    (ENNReal.coe_lt_one_iff.mpr hz).trans_le hp.r_le
  refine ⟨by simpa [p, FormalMultilinearSeries.ofScalars] using hp.hasSum hw_ball,
    (p.summable_norm_mul_pow hrz).congr fun n ↦ ?_⟩
  have hpn : ‖p n‖ = ‖Ring.choose ((d : ℂ) + (n : ℂ) - 1) n‖ := by
    dsimp only [p]; rw [FormalMultilinearSeries.ofScalars_norm]
  rw [hpn, norm_mul, norm_pow, hw_norm]; rfl

/-- Generating-function power series for Gegenbauer coefficients: for every `d : ℝ`,
`|phi| ≤ 1`, and `|z| < 1`,
`HasSum (fun j ↦ gegenbauerCoeff d phi j * z ^ j) ((1 - 2 * phi * z + z ^ 2) ^ (-d))`. -/
theorem hasSum_gegenbauerCoeff_mul_pow (d : ℝ) {phi z : ℝ} (hphi : |phi| ≤ 1) (hz : |z| < 1) :
    HasSum (fun j : ℕ ↦ gegenbauerCoeff d phi j * z ^ j) ((1 - 2 * phi * z + z ^ 2) ^ (-d)) := by
  set θ : ℝ := Real.arccos phi
  have hcos : Real.cos θ = phi := Real.cos_arccos (abs_le.mp hphi).1 (abs_le.mp hphi).2
  let u₁ : ℂ := Complex.exp (↑θ * Complex.I)
  let u₂ : ℂ := Complex.exp (↑(-θ) * Complex.I)
  let w₁ : ℂ := u₁ * (z : ℂ)
  let w₂ : ℂ := u₂ * (z : ℂ)
  obtain ⟨hs₁, hnorm₁⟩ := cpow_binomial_unit d θ z hz
  obtain ⟨hs₂, hnorm₂⟩ := cpow_binomial_unit d (-θ) z hz
  have hprod := hasSum_sum_range_mul_of_summable_norm hnorm₁ hnorm₂
  rw [hs₁.tsum_eq, hs₂.tsum_eq] at hprod
  have hw_conj : 1 - w₂ = star (1 - w₁) := by
    have hu₂ : star u₁ = u₂ := by
      dsimp only [u₁, u₂]; rw [RCLike.star_def, ← Complex.exp_conj]; simp [Complex.conj_ofReal]
    simp [w₁, w₂, hu₂, Complex.conj_ofReal, RCLike.star_def]
  have harg_ne : (1 - w₁).arg ≠ Real.pi := fun hpi ↦ by
    have hneg := (Complex.arg_eq_pi_iff.mp hpi).1
    have hle : w₁.re ≤ |z| := (Complex.re_le_norm w₁).trans_eq
      (by simp [w₁, u₁, Complex.norm_exp_ofReal_mul_I])
    simp only [Complex.sub_re, Complex.one_re] at hneg; linarith
  have hcpow_conj : (1 - w₂) ^ (d : ℂ) = star ((1 - w₁) ^ (d : ℂ)) := by
    rw [hw_conj, RCLike.star_def, Complex.conj_cpow _ _ harg_ne, Complex.conj_ofReal]
  have h1w_normsq : ‖1 - w₁‖ ^ 2 = 1 - 2 * phi * z + z ^ 2 := by
    have hu12 : u₁ * u₂ = 1 := by dsimp only [u₁, u₂]; rw [← Complex.exp_add]; simp
    have hu_add : u₁ + u₂ = 2 * (phi : ℂ) := by
      dsimp only [u₁, u₂]; rw [Complex.ofReal_neg, neg_mul]
      refine Complex.ext ?_ ?_
      · simp only [Complex.add_re, Complex.exp_ofReal_mul_I_re, ← neg_mul, ← Complex.ofReal_neg,
          Real.cos_neg, hcos, Complex.mul_re, Complex.re_ofNat, Complex.ofReal_re,
          Complex.im_ofNat, Complex.ofReal_im, mul_zero, sub_zero]; ring
      · rw [Complex.add_im, ← neg_mul, ← Complex.ofReal_neg, Complex.exp_ofReal_mul_I_im,
          Complex.exp_ofReal_mul_I_im, Real.sin_neg]; simp
    have h12 : (1 - w₁) * (1 - w₂) = ((1 - 2 * phi * z + z ^ 2 : ℝ) : ℂ) := by
      calc (1 - w₁) * (1 - w₂)
          = 1 - (u₁ + u₂) * (z : ℂ) + (u₁ * u₂) * (z : ℂ) ^ 2 := by dsimp only [w₁, w₂]; ring
        _ = ((1 - 2 * phi * z + z ^ 2 : ℝ) : ℂ) := by rw [hu_add, hu12]; push_cast; ring
    have hns : ((‖1 - w₁‖ ^ 2 : ℝ) : ℂ) = (1 - w₁) * star (1 - w₁) := by
      rw [← Complex.normSq_eq_norm_sq, RCLike.star_def, Complex.mul_conj]
    rw [← hw_conj, h12] at hns
    exact Complex.ofReal_injective hns
  have hrhs : (1 / (1 - w₁) ^ (d : ℂ)) * (1 / (1 - w₂) ^ (d : ℂ)) =
      (((1 - 2 * phi * z + z ^ 2) ^ (-d) : ℝ) : ℂ) := by
    have hcpow_ns : ((1 - w₁) ^ (d : ℂ)) * star ((1 - w₁) ^ (d : ℂ)) =
        (((1 - 2 * phi * z + z ^ 2) ^ d : ℝ) : ℂ) := by
      rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.norm_cpow_real,
        ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _), mul_comm d, Real.rpow_mul
        (norm_nonneg _), Real.rpow_natCast, h1w_normsq]
    rw [hcpow_conj, one_div_mul_one_div, hcpow_ns,
      Real.rpow_neg (one_sub_two_mul_add_sq_pos hphi hz).le, one_div, ← Complex.ofReal_inv]
  rw [hrhs] at hprod
  have hre_sum := Complex.reCLM.hasSum hprod
  simp only [Complex.reCLM_apply, Complex.ofReal_re] at hre_sum
  refine hre_sum.congr_fun fun n ↦ ?_
  have hsum_eq : ∑ k ∈ range (n + 1),
      (Ring.choose ((d : ℂ) + (k : ℕ) - 1) k * w₁ ^ k) *
        (Ring.choose ((d : ℂ) + (n - k : ℕ) - 1) (n - k) * w₂ ^ (n - k)) =
      (∑ k ∈ range (n + 1),
        ((Ring.choose ((k : ℝ) + d - 1) k *
          Ring.choose (((n - k : ℕ) : ℝ) + d - 1) (n - k) : ℝ) : ℂ) *
          Complex.exp (↑(((2 * (k : ℤ) - (n : ℤ)) : ℤ) * θ) * Complex.I)) *
        ((z ^ n : ℝ) : ℂ) := by
    rw [sum_mul]
    refine sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
    have hc1 : Ring.choose ((d : ℂ) + (k : ℕ) - 1) k =
        ((Ring.choose ((k : ℝ) + d - 1) k : ℝ) : ℂ) := by
      rw [Complex.ofReal_choose]; congr 1; push_cast; ring
    have hc2 : Ring.choose ((d : ℂ) + ((n - k : ℕ) : ℕ) - 1) (n - k) =
        ((Ring.choose (((n - k : ℕ) : ℝ) + d - 1) (n - k) : ℝ) : ℂ) := by
      rw [Complex.ofReal_choose]; congr 1; push_cast; ring
    have hu_pow : u₁ ^ k * u₂ ^ (n - k) =
        Complex.exp (↑(((2 * (k : ℤ) - (n : ℤ)) : ℤ) * θ) * Complex.I) := by
      dsimp only [u₁, u₂]; rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
      congr 1; push_cast [Int.cast_sub, Int.cast_mul, Int.cast_natCast, Nat.cast_sub hkn]; ring
    have hzp : (z : ℂ) ^ k * (z : ℂ) ^ (n - k) = ((z ^ n : ℝ) : ℂ) := by
      rw [← pow_add, Nat.add_sub_cancel' hkn]; push_cast; rfl
    calc (Ring.choose ((d : ℂ) + (k : ℕ) - 1) k * w₁ ^ k) *
            (Ring.choose ((d : ℂ) + (n - k : ℕ) - 1) (n - k) * w₂ ^ (n - k))
        = (Ring.choose ((d : ℂ) + (k : ℕ) - 1) k *
            Ring.choose ((d : ℂ) + (n - k : ℕ) - 1) (n - k)) *
            (u₁ ^ k * u₂ ^ (n - k)) * ((z : ℂ) ^ k * (z : ℂ) ^ (n - k)) := by
            dsimp only [w₁, w₂]; rw [mul_pow, mul_pow]; ring
      _ = _ := by rw [hc1, hc2, hu_pow, hzp]; push_cast; ring
  have hterm : (∑ k ∈ range (n + 1),
      (Ring.choose ((d : ℂ) + (k : ℕ) - 1) k * w₁ ^ k) *
        (Ring.choose ((d : ℂ) + (n - k : ℕ) - 1) (n - k) * w₂ ^ (n - k))).re =
      gegenbauerCoeff d phi n * z ^ n := by
    rw [hsum_eq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
      Complex.re_sum, gegenbauerCoeff_def, ← hcos, Polynomial.gegenbauerPoly_eval_cos_eq_sum]
    congr 1; refine sum_congr rfl fun k _ ↦ ?_
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.exp_ofReal_mul_I_re]
    congr 1; rw [← Real.cos_neg]; congr 1; push_cast; ring
  exact hterm.symm

/-- `tsum` form of the generating-function identity for `gegenbauerCoeff`. -/
theorem tsum_gegenbauerCoeff_mul_pow (d : ℝ) {phi z : ℝ} (hphi : |phi| ≤ 1) (hz : |z| < 1) :
    ∑' j : ℕ, gegenbauerCoeff d phi j * z ^ j = (1 - 2 * phi * z + z ^ 2) ^ (-d) :=
  (hasSum_gegenbauerCoeff_mul_pow d hphi hz).tsum_eq

private lemma hasFPowerSeriesAt_of_hasSum {f : ℝ → ℝ} {c : ℕ → ℝ} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hc : ∀ y : ℝ, |y| < r₀ → HasSum (fun n : ℕ ↦ c n * y ^ n) (f y)) :
    HasFPowerSeriesAt f (FormalMultilinearSeries.ofScalars ℝ c) 0 := by
  let p := FormalMultilinearSeries.ofScalars ℝ c
  set r₁ : ℝ := r₀ / 2
  have hr₁ : 0 < r₁ := by positivity
  have htend : Filter.Tendsto (fun n : ℕ ↦ c n * r₁ ^ n) Filter.atTop (nhds 0) :=
    (hc r₁ (by rw [abs_of_pos hr₁]; dsimp only [r₁]; linarith)).summable.tendsto_atTop_zero
  have hnorm : Filter.Tendsto (fun n : ℕ ↦ ‖p n‖ * ((⟨r₁, hr₁.le⟩ : NNReal) : ℝ) ^ n)
      Filter.atTop (nhds 0) := by
    have habs : Filter.Tendsto (fun n : ℕ ↦ |c n * r₁ ^ n|) Filter.atTop (nhds 0) := by
      simpa only [abs_zero] using htend.abs
    refine habs.congr fun n ↦ ?_
    dsimp only [p]
    rw [FormalMultilinearSeries.ofScalars_norm, Real.norm_eq_abs, abs_mul, abs_pow,
      abs_of_pos hr₁]
  have hrad : ENNReal.ofReal r₁ ≤ p.radius := by
    rw [ENNReal.ofReal_eq_coe_nnreal hr₁.le]
    exact p.le_radius_of_tendsto hnorm
  refine ⟨ENNReal.ofReal r₁, hrad, ENNReal.ofReal_pos.mpr hr₁, fun {y} hy ↦ ?_⟩
  rw [Metric.mem_eball, edist_dist, dist_zero_right, Real.norm_eq_abs] at hy
  have hy' : |y| < r₁ := (ENNReal.ofReal_lt_ofReal_iff hr₁).mp hy
  simpa [p, FormalMultilinearSeries.ofScalars, zero_add] using
    hc y (by dsimp only [r₁] at hy'; linarith)

/-- Uniqueness of the generating power-series coefficients: any real sequence `a : ℕ → ℝ`
whose power series sums to `(1 - 2 * phi * z + z ^ 2) ^ (-d)` on a nonempty open interval
`|z| < r` coincides pointwise with `gegenbauerCoeff d phi`. -/
theorem eq_gegenbauerCoeff_of_hasSum (d : ℝ) {phi r : ℝ} (hphi : |phi| ≤ 1) (hr : 0 < r)
    {a : ℕ → ℝ}
    (ha : ∀ z : ℝ, |z| < r → HasSum (fun j : ℕ ↦ a j * z ^ j) ((1 - 2 * phi * z + z ^ 2) ^ (-d)))
    (j : ℕ) :
    a j = gegenbauerCoeff d phi j := by
  set r₀ : ℝ := min r 1 / 2
  have hr₀_pos : 0 < r₀ := by positivity
  have hfps_a := hasFPowerSeriesAt_of_hasSum hr₀_pos fun y hy ↦
    ha y (lt_of_lt_of_le hy (by dsimp only [r₀]; linarith [min_le_left r 1]))
  have hfps_c := hasFPowerSeriesAt_of_hasSum hr₀_pos fun y hy ↦
    hasSum_gegenbauerCoeff_mul_pow d hphi
      (lt_of_lt_of_le hy (by dsimp only [r₀]; linarith [min_le_right r 1]))
  have heq := hfps_a.eq_formalMultilinearSeries hfps_c
  have hterm := congrArg (fun p : FormalMultilinearSeries ℝ ℝ ℝ ↦ p j fun _ ↦ (1 : ℝ)) heq
  simpa [FormalMultilinearSeries.ofScalars] using hterm

private lemma gegenbauerCoeff_one_step (d : ℝ) (k : ℕ) :
    ((k : ℝ) + 1) * gegenbauerCoeff d 1 (k + 1) =
      ((k : ℝ) + 2 * d) * gegenbauerCoeff d 1 k := by
  rw [gegenbauerCoeff_def, gegenbauerCoeff_def, Polynomial.eval_one_gegenbauerPoly,
    Polynomial.eval_one_gegenbauerPoly]
  have hch := Ring.choose_smul_choose (((k : ℝ) + 1) + 2 * d - 1) (show 1 ≤ k + 1 by omega)
  simp only [Nat.choose_one_right, nsmul_eq_mul, Ring.choose_one_right,
    show k + 1 - 1 = k by omega, Nat.cast_add, Nat.cast_one] at hch
  rw [show ((k + 1 : ℕ) : ℝ) + 2 * d - 1 = (k : ℝ) + 1 + 2 * d - 1 by push_cast; ring, hch,
    show (k : ℝ) + 1 + 2 * d - 1 - 1 = (k : ℝ) + 2 * d - 1 by ring,
    show (k : ℝ) + 1 + 2 * d - 1 = (k : ℝ) + 2 * d by ring]

/-- Strict monotonicity (decreasing) of `j ↦ gegenbauerCoeff d 1 j` for `0 < d < 1 / 2`. -/
theorem gegenbauerCoeff_one_strictAnti {d : ℝ} (hd0 : 0 < d) (hd1 : d < 1 / 2) :
    StrictAnti (gegenbauerCoeff d 1) := by
  refine strictAnti_nat_of_succ_lt fun k ↦ ?_
  have hpos : 0 < gegenbauerCoeff d 1 k := by
    rw [gegenbauerCoeff_def]
    exact Polynomial.eval_one_gegenbauerPoly_pos hd0 k
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hstep := gegenbauerCoeff_one_step d k
  nlinarith

/-- Uniform bound `|gegenbauerCoeff d phi j| ≤ 1` for `0 < d < 1 / 2`, `|phi| ≤ 1`, and
`j : ℕ`. -/
theorem abs_gegenbauerCoeff_le_one {d : ℝ} (hd0 : 0 < d) (hd1 : d < 1 / 2) {phi : ℝ}
    (hphi : |phi| ≤ 1) (j : ℕ) :
    |gegenbauerCoeff d phi j| ≤ 1 := by
  have hle : |gegenbauerCoeff d phi j| ≤ gegenbauerCoeff d 1 j := by
    rw [gegenbauerCoeff_def, gegenbauerCoeff_def]
    exact Polynomial.abs_gegenbauerPoly_eval_le_eval_one hd0 j (abs_le.mp hphi)
  have hanti : gegenbauerCoeff d 1 j ≤ gegenbauerCoeff d 1 0 :=
    (gegenbauerCoeff_one_strictAnti hd0 hd1).antitone (Nat.zero_le j)
  rw [gegenbauerCoeff_zero] at hanti
  exact hle.trans hanti

/-- Example 2 summary for `0 < d < 1 / 2`, `|phi| ≤ 1`, and `|z| < 1`: generating power series
expansion and uniform coefficient bound `|c_j^{(d)}(phi)| ≤ 1`. -/
theorem gegenbauer_example_generating_and_bound {d phi z : ℝ} (hd0 : 0 < d) (hd1 : d < 1 / 2)
    (hphi : |phi| ≤ 1) (hz : |z| < 1) :
    HasSum (fun j : ℕ ↦ gegenbauerCoeff d phi j * z ^ j) ((1 - 2 * phi * z + z ^ 2) ^ (-d)) ∧
      ∀ j : ℕ, |gegenbauerCoeff d phi j| ≤ 1 :=
  ⟨hasSum_gegenbauerCoeff_mul_pow d hphi hz, fun j ↦ abs_gegenbauerCoeff_le_one hd0 hd1 hphi j⟩

/-- Lower bound `2 * d / j ≤ gegenbauerCoeff d 1 j` for `0 < d` and `1 ≤ j`. -/
theorem gegenbauerCoeff_one_ge_div {d : ℝ} (hd : 0 < d) :
    ∀ {j : ℕ}, 1 ≤ j → 2 * d / (j : ℝ) ≤ gegenbauerCoeff d 1 j
  | 0, hj => by omega
  | 1, _ => by simp
  | k + 2, _ => by
    have ih := gegenbauerCoeff_one_ge_div hd (j := k + 1) (by omega)
    have hpos : 0 < gegenbauerCoeff d 1 (k + 1) := by
      rw [gegenbauerCoeff_def]
      exact Polynomial.eval_one_gegenbauerPoly_pos hd (k + 1)
    have hstep := gegenbauerCoeff_one_step d (k + 1)
    have hk1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have h1 : 2 * d ≤ ((k + 1 : ℕ) : ℝ) * gegenbauerCoeff d 1 (k + 1) :=
      (div_le_iff₀' hk1).mp ih
    have hk2 : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
    rw [div_le_iff₀' hk2]
    push_cast at hstep h1 ⊢
    nlinarith

/-- Failure of convergence on `|z| = 1` at `phi = 1`, `z = 1` for every `0 < d`:
`1 - 2 * phi * z + z ^ 2 = 0` and the power series `∑' j, c_j^{(d)}(1) * 1^j` is not summable. -/
theorem not_summable_gegenbauerCoeff_one_at_one {d : ℝ} (hd : 0 < d) :
    ¬ Summable (fun j : ℕ ↦ gegenbauerCoeff d 1 j * (1 : ℝ) ^ j) := by
  intro hsum
  have hharm : Summable (fun j : ℕ ↦ (1 : ℝ) / (j : ℝ)) := by
    have hle : ∀ j : ℕ, 1 ≤ j →
        (1 : ℝ) / (j : ℝ) ≤ (2 * d)⁻¹ * (gegenbauerCoeff d 1 j * (1 : ℝ) ^ j) := by
      intro j hj
      rw [one_pow, mul_one, ← div_eq_inv_mul, le_div_iff₀ (by positivity : 0 < 2 * d)]
      linarith [show (1 : ℝ) / (j : ℝ) * (2 * d) = 2 * d / (j : ℝ) by ring,
        gegenbauerCoeff_one_ge_div hd hj]
    have hshifted : Summable (fun j : ℕ ↦ (1 : ℝ) / ((j + 1 : ℕ) : ℝ)) := by
      refine Summable.of_nonneg_of_le (fun j ↦ by positivity) (fun j ↦ hle (j + 1) (by omega))
        (((hsum.mul_left (2 * d)⁻¹)).comp_injective Nat.succ_injective)
    exact (summable_nat_add_iff 1).mp hshifted
  exact Real.not_summable_one_div_natCast hharm

end GeneratingFunction

/-! ### 3. Gegenbauer AR(2) Coefficients and Tridiagonal Hessenbergians -/

section Hessenbergians

private def unitSuperTridiag (a b : ℕ → ℝ) (k : ℕ) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun i l ↦
    if i.1 = l.1 then a i.1
    else if i.1 + 1 = l.1 then -1
    else if i.1 = l.1 + 1 then b i.1
    else 0

private lemma unitSuperTridiag_det_zero (a b : ℕ → ℝ) :
    (unitSuperTridiag a b 0).det = 1 :=
  Matrix.det_fin_zero

private lemma unitSuperTridiag_det_one (a b : ℕ → ℝ) :
    (unitSuperTridiag a b 1).det = a 0 := by
  rw [Matrix.det_fin_one]
  simp [unitSuperTridiag]

private lemma unitSuperTridiag_det_add_two (a b : ℕ → ℝ) (k : ℕ) :
    (unitSuperTridiag a b (k + 2)).det =
      a (k + 1) * (unitSuperTridiag a b (k + 1)).det +
        b (k + 1) * (unitSuperTridiag a b k).det := by
  let A := unitSuperTridiag a b (k + 2)
  change A.det = _
  rw [Matrix.det_succ_row A (Fin.last (k + 1)), Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  have hzero : ∀ i : Fin k, (-1 : ℝ) ^ ((Fin.last (k + 1) : ℕ) + (i.castSucc.castSucc : ℕ)) *
      A (Fin.last (k + 1)) i.castSucc.castSucc *
      (A.submatrix (Fin.last (k + 1)).succAbove i.castSucc.castSucc.succAbove).det = 0 := fun i ↦ by
    have hi : i.1 < k := i.isLt
    have hA : A (Fin.last (k + 1)) i.castSucc.castSucc = 0 := by
      dsimp only [A, unitSuperTridiag]
      rw [Matrix.of_apply, Fin.val_last, Fin.val_castSucc, Fin.val_castSucc]
      split_ifs <;> first | omega | rfl
    rw [hA, mul_zero, zero_mul]
  simp only [hzero, Finset.sum_const_zero, zero_add]
  have hsub1 : A.submatrix (Fin.last (k + 1)).succAbove (Fin.last (k + 1)).succAbove =
      unitSuperTridiag a b (k + 1) := by ext i l; simp [A, unitSuperTridiag, Fin.succAbove_last]
  have hpow1 : (-1 : ℝ) ^ ((Fin.last (k + 1) : ℕ) + (Fin.last (k + 1) : ℕ)) = 1 := by
    rw [Fin.val_last, ← two_mul, pow_mul, neg_one_sq, one_pow]
  have hA1 : A (Fin.last (k + 1)) (Fin.last (k + 1)) = a (k + 1) := by simp [A, unitSuperTridiag]
  have hpow2 : (-1 : ℝ) ^ ((Fin.last (k + 1) : ℕ) + ((Fin.last k).castSucc : ℕ)) = -1 := by
    rw [Fin.val_last, Fin.val_castSucc, Fin.val_last, show k + 1 + k = 2 * k + 1 by ring,
      pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one]
  have hA2 : A (Fin.last (k + 1)) (Fin.last k).castSucc = b (k + 1) := by
    dsimp only [A, unitSuperTridiag]
    rw [Matrix.of_apply, Fin.val_last, Fin.val_castSucc, Fin.val_last]
    split_ifs <;> first | omega | rfl
  let M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
    A.submatrix (Fin.last (k + 1)).succAbove ((Fin.last k).castSucc).succAbove
  have hM_det : M.det = -(unitSuperTridiag a b k).det := by
    rw [Matrix.det_succ_column M (Fin.last k)]
    have hM_zero : ∀ i : Fin (k + 1), i ≠ Fin.last k →
        (-1 : ℝ) ^ ((i : ℕ) + (Fin.last k : ℕ)) * M i (Fin.last k) *
          (M.submatrix i.succAbove (Fin.last k).succAbove).det = 0 := fun i hi ↦ by
      have hil : i.1 ≠ k := fun h ↦ hi (Fin.ext h)
      have hM_ij : M i (Fin.last k) = 0 := by
        dsimp only [M, A, unitSuperTridiag]
        rw [Matrix.submatrix_apply, Matrix.of_apply, Fin.succAbove_last, Fin.val_castSucc,
          Fin.succAbove_of_le_castSucc _ _ (by simp)]
        have hi_lt : i.1 < k := lt_of_le_of_ne (Nat.lt_succ_iff.mp i.isLt) hil
        simp only [Fin.val_succ, Fin.val_last]
        split_ifs <;> first | omega | rfl
      rw [hM_ij, mul_zero, zero_mul]
    rw [Finset.sum_eq_single (Fin.last k) (fun i _ hi ↦ hM_zero i hi)
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    have hM_pow : (-1 : ℝ) ^ ((Fin.last k : ℕ) + (Fin.last k : ℕ)) = 1 := by
      rw [Fin.val_last, ← two_mul, pow_mul, neg_one_sq, one_pow]
    have hM_entry : M (Fin.last k) (Fin.last k) = -1 := by
      dsimp only [M, A, unitSuperTridiag]
      rw [Matrix.submatrix_apply, Matrix.of_apply, Fin.succAbove_last, Fin.val_castSucc,
        Fin.succAbove_of_le_castSucc _ _ (by simp)]
      simp only [Fin.val_last, Fin.val_succ]
      split_ifs <;> first | omega | rfl
    have hM_sub : M.submatrix (Fin.last k).succAbove (Fin.last k).succAbove =
        unitSuperTridiag a b k := by
      ext i l; dsimp only [M, A, unitSuperTridiag]
      rw [Matrix.submatrix_apply, Matrix.submatrix_apply, Matrix.of_apply, Matrix.of_apply,
        Fin.succAbove_last, Fin.succAbove_last, Fin.val_castSucc, Fin.val_castSucc,
        Fin.succAbove_of_castSucc_lt _ _ (by simp [Fin.lt_def])]; rfl
    rw [hM_pow, one_mul, hM_entry, hM_sub]; ring
  change (-1 : ℝ) ^ _ * _ * M.det + _ = _
  rw [hpow1, hA1, hsub1, hpow2, hA2, hM_det]; ring

/-- Time-varying AR(2) coefficients for the Gegenbauer recurrence:
`phi₁(t) = 2 * phi * ((d - 1) / t + 1)` and `phi₂(t) = -(2 * (d - 1) / t + 1)`, and `0`
otherwise. -/
def gegenbauerArCoeff (d phi : ℝ) : ℕ → ℤ → ℝ
  | 1, t => 2 * phi * ((d - 1) / (t : ℝ) + 1)
  | 2, t => -(2 * (d - 1) / (t : ℝ) + 1)
  | _, _ => 0

/-- Definitional case split of `gegenbauerArCoeff`. -/
theorem gegenbauerArCoeff_def (d phi : ℝ) (m : ℕ) (t : ℤ) :
    gegenbauerArCoeff d phi m t =
      match m with
      | 1 => 2 * phi * ((d - 1) / (t : ℝ) + 1)
      | 2 => -(2 * (d - 1) / (t : ℝ) + 1)
      | _ => 0 := by
  rcases m with _ | _ | _ | _ <;> rfl

@[simp, grind =]
theorem gegenbauerArCoeff_zero (d phi : ℝ) (t : ℤ) : gegenbauerArCoeff d phi 0 t = 0 := rfl

@[simp, grind =]
theorem gegenbauerArCoeff_one (d phi : ℝ) (t : ℤ) :
    gegenbauerArCoeff d phi 1 t = 2 * phi * ((d - 1) / (t : ℝ) + 1) := rfl

@[simp, grind =]
theorem gegenbauerArCoeff_two (d phi : ℝ) (t : ℤ) :
    gegenbauerArCoeff d phi 2 t = -(2 * (d - 1) / (t : ℝ) + 1) := rfl

@[simp, grind =]
theorem gegenbauerArCoeff_of_two_lt (d phi : ℝ) {m : ℕ} (hm : 2 < m) (t : ℤ) :
    gegenbauerArCoeff d phi m t = 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 3 := ⟨m - 3, by omega⟩
  rfl

/-- Concrete evaluation `phi₁(2) = phi * (d + 1)`. -/
theorem gegenbauerArCoeff_one_at_two (d phi : ℝ) :
    gegenbauerArCoeff d phi 1 2 = phi * (d + 1) := by
  rw [gegenbauerArCoeff_one, Int.cast_ofNat]; ring

/-- Concrete evaluation `phi₂(2) = -d`. -/
theorem gegenbauerArCoeff_two_at_two (d phi : ℝ) : gegenbauerArCoeff d phi 2 2 = -d := by
  rw [gegenbauerArCoeff_two, Int.cast_ofNat]; ring

/-- Concrete evaluation `phi₁(3) = 2 * phi * (d + 2) / 3`. -/
theorem gegenbauerArCoeff_one_at_three (d phi : ℝ) :
    gegenbauerArCoeff d phi 1 3 = 2 * phi * ((d + 2) / 3) := by
  rw [gegenbauerArCoeff_one, Int.cast_ofNat]; ring

/-- Concrete evaluation `phi₂(3) = -(2 * d + 1) / 3`. -/
theorem gegenbauerArCoeff_two_at_three (d phi : ℝ) :
    gegenbauerArCoeff d phi 2 3 = -((2 * d + 1) / 3) := by
  rw [gegenbauerArCoeff_two, Int.cast_ofNat]; ring

/-- Principal tridiagonal Hessenberg matrix `Φ_{j,1}` of order `j - 1` associated with the
Gegenbauer AR(2) coefficients. -/
def gegenbauerPrincipalMatrix (d phi : ℝ) (j : ℕ) : Matrix (Fin (j - 1)) (Fin (j - 1)) ℝ :=
  Matrix.of fun i l ↦
    if i.1 = l.1 then gegenbauerArCoeff d phi 1 ((i.1 + 2 : ℕ) : ℤ)
    else if i.1 + 1 = l.1 then -1
    else if i.1 = l.1 + 1 then gegenbauerArCoeff d phi 2 ((i.1 + 2 : ℕ) : ℤ)
    else 0

/-- Definitional expansion of `gegenbauerPrincipalMatrix`. -/
theorem gegenbauerPrincipalMatrix_def (d phi : ℝ) (j : ℕ) :
    gegenbauerPrincipalMatrix d phi j = Matrix.of fun i l ↦
      if i.1 = l.1 then gegenbauerArCoeff d phi 1 ((i.1 + 2 : ℕ) : ℤ)
      else if i.1 + 1 = l.1 then -1
      else if i.1 = l.1 + 1 then gegenbauerArCoeff d phi 2 ((i.1 + 2 : ℕ) : ℤ)
      else 0 := rfl

@[simp, grind =]
theorem gegenbauerPrincipalMatrix_apply_diag (d phi : ℝ) (j : ℕ) (i : Fin (j - 1)) :
    gegenbauerPrincipalMatrix d phi j i i =
      gegenbauerArCoeff d phi 1 ((i.1 + 2 : ℕ) : ℤ) := by simp [gegenbauerPrincipalMatrix]

@[simp, grind =]
theorem gegenbauerPrincipalMatrix_apply_superdiag (d phi : ℝ) (j : ℕ) (i : Fin (j - 2)) :
    gegenbauerPrincipalMatrix d phi j ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩ = -1 := by
  simp [gegenbauerPrincipalMatrix]

@[simp, grind =]
theorem gegenbauerPrincipalMatrix_apply_subdiag (d phi : ℝ) (j : ℕ) (i : Fin (j - 2)) :
    gegenbauerPrincipalMatrix d phi j ⟨i.1 + 1, by omega⟩ ⟨i.1, by omega⟩ =
      gegenbauerArCoeff d phi 2 ((i.1 + 3 : ℕ) : ℤ) := by
  rw [gegenbauerPrincipalMatrix, Matrix.of_apply]; dsimp only
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]

/-- Off-tridiagonal entries of `gegenbauerPrincipalMatrix` vanish. -/
theorem gegenbauerPrincipalMatrix_apply_eq_zero (d phi : ℝ) (j : ℕ) {i l : Fin (j - 1)}
    (h0 : i.1 ≠ l.1) (h1 : i.1 + 1 ≠ l.1) (h2 : i.1 ≠ l.1 + 1) :
    gegenbauerPrincipalMatrix d phi j i l = 0 := by
  simp [gegenbauerPrincipalMatrix, h0, h1, h2]

private lemma gegenbauerPrincipalMatrix_eq_unitSuperTridiag (d phi : ℝ) (j : ℕ) :
    gegenbauerPrincipalMatrix d phi j =
      unitSuperTridiag (fun i ↦ gegenbauerArCoeff d phi 1 ((i + 2 : ℕ) : ℤ))
        (fun i ↦ gegenbauerArCoeff d phi 2 ((i + 2 : ℕ) : ℤ)) (j - 1) := rfl

/-- Shifted principal tridiagonal matrix `Φ_{j,2}` of order `j - 2`, whose determinant is
`ξ(j, 2)`. -/
def gegenbauerSubMatrix (d phi : ℝ) (j : ℕ) : Matrix (Fin (j - 2)) (Fin (j - 2)) ℝ :=
  Matrix.of fun i l ↦
    if i.1 = l.1 then gegenbauerArCoeff d phi 1 ((i.1 + 3 : ℕ) : ℤ)
    else if i.1 + 1 = l.1 then -1
    else if i.1 = l.1 + 1 then gegenbauerArCoeff d phi 2 ((i.1 + 3 : ℕ) : ℤ)
    else 0

/-- Definitional expansion of `gegenbauerSubMatrix`. -/
theorem gegenbauerSubMatrix_def (d phi : ℝ) (j : ℕ) :
    gegenbauerSubMatrix d phi j = Matrix.of fun i l ↦
      if i.1 = l.1 then gegenbauerArCoeff d phi 1 ((i.1 + 3 : ℕ) : ℤ)
      else if i.1 + 1 = l.1 then -1
      else if i.1 = l.1 + 1 then gegenbauerArCoeff d phi 2 ((i.1 + 3 : ℕ) : ℤ)
      else 0 := rfl

@[simp, grind =]
theorem gegenbauerSubMatrix_apply_diag (d phi : ℝ) (j : ℕ) (i : Fin (j - 2)) :
    gegenbauerSubMatrix d phi j i i =
      gegenbauerArCoeff d phi 1 ((i.1 + 3 : ℕ) : ℤ) := by simp [gegenbauerSubMatrix]

@[simp, grind =]
theorem gegenbauerSubMatrix_apply_superdiag (d phi : ℝ) (j : ℕ) (i : Fin (j - 3)) :
    gegenbauerSubMatrix d phi j ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩ = -1 := by
  simp [gegenbauerSubMatrix]

@[simp, grind =]
theorem gegenbauerSubMatrix_apply_subdiag (d phi : ℝ) (j : ℕ) (i : Fin (j - 3)) :
    gegenbauerSubMatrix d phi j ⟨i.1 + 1, by omega⟩ ⟨i.1, by omega⟩ =
      gegenbauerArCoeff d phi 2 ((i.1 + 4 : ℕ) : ℤ) := by
  rw [gegenbauerSubMatrix, Matrix.of_apply]; dsimp only
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]

/-- Off-tridiagonal entries of `gegenbauerSubMatrix` vanish. -/
theorem gegenbauerSubMatrix_apply_eq_zero (d phi : ℝ) (j : ℕ) {i l : Fin (j - 2)}
    (h0 : i.1 ≠ l.1) (h1 : i.1 + 1 ≠ l.1) (h2 : i.1 ≠ l.1 + 1) :
    gegenbauerSubMatrix d phi j i l = 0 := by simp [gegenbauerSubMatrix, h0, h1, h2]

private lemma gegenbauerSubMatrix_eq_unitSuperTridiag (d phi : ℝ) (j : ℕ) :
    gegenbauerSubMatrix d phi j =
      unitSuperTridiag (fun i ↦ gegenbauerArCoeff d phi 1 ((i + 3 : ℕ) : ℤ))
        (fun i ↦ gegenbauerArCoeff d phi 2 ((i + 3 : ℕ) : ℤ)) (j - 2) := rfl

/-- Second fundamental solution matrix `Φ^{(2)}_{j,1}` of order `j - 1`, agreeing with
`gegenbauerPrincipalMatrix d phi j` off column `0` and having `-d` at `(0, 0)` and `0` in the
remaining entries of column `0`. -/
def gegenbauerSecondFundMatrix (d phi : ℝ) (j : ℕ) : Matrix (Fin (j - 1)) (Fin (j - 1)) ℝ :=
  Matrix.of fun i l ↦
    if l.1 = 0 then (if i.1 = 0 then -d else 0) else gegenbauerPrincipalMatrix d phi j i l

/-- Definitional expansion of `gegenbauerSecondFundMatrix`. -/
theorem gegenbauerSecondFundMatrix_def (d phi : ℝ) (j : ℕ) :
    gegenbauerSecondFundMatrix d phi j = Matrix.of fun i l ↦
      if l.1 = 0 then (if i.1 = 0 then -d else 0)
      else gegenbauerPrincipalMatrix d phi j i l := rfl

/-- Entry `(0, 0)` of `gegenbauerSecondFundMatrix d phi j` equals `-d` for `2 ≤ j`. -/
theorem gegenbauerSecondFundMatrix_apply_zero_zero (d phi : ℝ) {j : ℕ} (hj : 2 ≤ j) :
    gegenbauerSecondFundMatrix d phi j ⟨0, by omega⟩ ⟨0, by omega⟩ = -d := by
  simp [gegenbauerSecondFundMatrix]

/-- Entries `(i, 0)` for `1 ≤ i` in `gegenbauerSecondFundMatrix d phi j` equal `0`. -/
theorem gegenbauerSecondFundMatrix_apply_col_zero_of_pos (d phi : ℝ) {j : ℕ}
    {i : Fin (j - 1)} (hi : 0 < i.1) :
    gegenbauerSecondFundMatrix d phi j i ⟨0, Nat.zero_lt_of_ne_zero (by have := i.isLt; omega)⟩ =
      0 := by simp [gegenbauerSecondFundMatrix, hi.ne']

/-- Off column `0`, `gegenbauerSecondFundMatrix d phi j` agrees with
`gegenbauerPrincipalMatrix`. -/
theorem gegenbauerSecondFundMatrix_apply_of_pos (d phi : ℝ) (j : ℕ) {i l : Fin (j - 1)}
    (hl : 0 < l.1) :
    gegenbauerSecondFundMatrix d phi j i l = gegenbauerPrincipalMatrix d phi j i l := by
  simp [gegenbauerSecondFundMatrix, hl.ne']

/-- Determinant identity `ξ^{(2)}(j, 1) = -d * ξ(j, 2)` for `2 ≤ j`. -/
theorem det_gegenbauerSecondFundMatrix (d phi : ℝ) {j : ℕ} (hj : 2 ≤ j) :
    (gegenbauerSecondFundMatrix d phi j).det = -d * (gegenbauerSubMatrix d phi j).det := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, j = k + 2 := ⟨j - 2, by omega⟩
  rcases k with _ | k'
  · simp [gegenbauerSecondFundMatrix, gegenbauerSubMatrix]
  · let B : Matrix (Fin (k' + 2)) (Fin (k' + 2)) ℝ := gegenbauerSecondFundMatrix d phi (k' + 3)
    change B.det = -d * (gegenbauerSubMatrix d phi (k' + 3)).det
    rw [Matrix.det_succ_column_zero B]
    have hzero : ∀ i : Fin (k' + 2), i ≠ 0 →
        (-1 : ℝ) ^ (i : ℕ) * B i 0 * (B.submatrix i.succAbove Fin.succ).det = 0 := by
      intro i hi
      have hB : B i 0 = 0 := by
        dsimp only [B, gegenbauerSecondFundMatrix]
        rw [Matrix.of_apply, ite_eq_left (by rfl : (0 : Fin (k' + 2)).1 = 0),
          ite_eq_right (fun h : i.1 = 0 ↦ hi (Fin.ext h))]
      rw [hB, mul_zero, zero_mul]
    rw [Finset.sum_eq_single 0 (fun i _ hi ↦ hzero i hi) (fun h ↦ absurd (Finset.mem_univ _) h)]
    have hB0 : B 0 0 = -d := by simp [B, gegenbauerSecondFundMatrix]
    have hsub : B.submatrix (0 : Fin (k' + 2)).succAbove Fin.succ =
        gegenbauerSubMatrix d phi (k' + 3) := by
      ext i l; rw [Matrix.submatrix_apply, Fin.succAbove_zero]; dsimp only [B]
      rw [gegenbauerSecondFundMatrix, Matrix.of_apply, Fin.val_succ,
        ite_eq_right (Nat.succ_ne_zero _), gegenbauerPrincipalMatrix, Matrix.of_apply,
        gegenbauerSubMatrix, Matrix.of_apply, Fin.val_succ, Fin.val_succ]
      simp only [Nat.add_right_cancel_iff, show i.1 + 1 + 2 = i.1 + 3 by omega]
    rw [Fin.val_zero, pow_zero, one_mul, hB0, hsub]

end Hessenbergians

/-! ### 4. Proposition 2 and Corollary 1 -/

section PropositionAndCorollary

private lemma det_gegenbauerPrincipalMatrix_recurrence (d phi : ℝ) (n : ℕ) :
    (gegenbauerPrincipalMatrix d phi (n + 3)).det =
      gegenbauerArCoeff d phi 1 ((n + 3 : ℕ) : ℤ) * (gegenbauerPrincipalMatrix d phi (n + 2)).det +
        gegenbauerArCoeff d phi 2 ((n + 3 : ℕ) : ℤ) *
          (gegenbauerPrincipalMatrix d phi (n + 1)).det := by
  rw [gegenbauerPrincipalMatrix_eq_unitSuperTridiag,
    gegenbauerPrincipalMatrix_eq_unitSuperTridiag,
    gegenbauerPrincipalMatrix_eq_unitSuperTridiag,
    show n + 3 - 1 = n + 2 by omega, show n + 2 - 1 = n + 1 by omega, show n + 1 - 1 = n by omega,
    unitSuperTridiag_det_add_two]

private lemma det_gegenbauerSubMatrix_recurrence (d phi : ℝ) (n : ℕ) :
    (gegenbauerSubMatrix d phi (n + 4)).det =
      gegenbauerArCoeff d phi 1 ((n + 4 : ℕ) : ℤ) * (gegenbauerSubMatrix d phi (n + 3)).det +
        gegenbauerArCoeff d phi 2 ((n + 4 : ℕ) : ℤ) *
          (gegenbauerSubMatrix d phi (n + 2)).det := by
  rw [gegenbauerSubMatrix_eq_unitSuperTridiag, gegenbauerSubMatrix_eq_unitSuperTridiag,
    gegenbauerSubMatrix_eq_unitSuperTridiag,
    show n + 4 - 2 = n + 2 by omega, show n + 3 - 2 = n + 1 by omega, show n + 2 - 2 = n by omega,
    unitSuperTridiag_det_add_two]

private lemma gegenbauerCoeff_eq_ar_recurrence (d phi : ℝ) (n : ℕ) :
    gegenbauerCoeff d phi (n + 2) =
      gegenbauerArCoeff d phi 1 ((n + 2 : ℕ) : ℤ) * gegenbauerCoeff d phi (n + 1) +
        gegenbauerArCoeff d phi 2 ((n + 2 : ℕ) : ℤ) * gegenbauerCoeff d phi n := by
  rw [gegenbauerCoeff_add_two, gegenbauerArCoeff_one, gegenbauerArCoeff_two]; push_cast; ring

/-- **Proposition 2** (`\label{Gegenbauer2}`, two-determinant form): for all `j ≥ 2`,
`c_j^{(d)}(phi) = ξ(j, 1) * (2 * phi * d) - d * ξ(j, 2)`. -/
theorem gegenbauerCoeff_eq_principal_det_sub (d phi : ℝ) :
    ∀ {j : ℕ}, 2 ≤ j →
      gegenbauerCoeff d phi j =
        (gegenbauerPrincipalMatrix d phi j).det * (2 * phi * d) -
          d * (gegenbauerSubMatrix d phi j).det
  | 0, hj => by omega
  | 1, hj => by omega
  | 2, _ => by
    rw [gegenbauerCoeff_two, gegenbauerPrincipalMatrix_eq_unitSuperTridiag,
      gegenbauerSubMatrix_eq_unitSuperTridiag, show 2 - 1 = 1 by rfl, show 2 - 2 = 0 by rfl,
      unitSuperTridiag_det_one, unitSuperTridiag_det_zero, zero_add]
    norm_num [gegenbauerArCoeff_one_at_two]; ring
  | 3, _ => by
    have h2 := gegenbauerCoeff_eq_principal_det_sub d phi (j := 2) (by omega)
    have hp1 : (gegenbauerPrincipalMatrix d phi 1).det = 1 := by
      rw [gegenbauerPrincipalMatrix_eq_unitSuperTridiag, show 1 - 1 = 0 by rfl,
        unitSuperTridiag_det_zero]
    have hs2 : (gegenbauerSubMatrix d phi 2).det = 1 := by
      rw [gegenbauerSubMatrix_eq_unitSuperTridiag, show 2 - 2 = 0 by rfl,
        unitSuperTridiag_det_zero]
    have hs3 : (gegenbauerSubMatrix d phi 3).det = gegenbauerArCoeff d phi 1 3 := by
      rw [gegenbauerSubMatrix_eq_unitSuperTridiag, show 3 - 2 = 1 by rfl,
        unitSuperTridiag_det_one]; rfl
    rw [gegenbauerCoeff_eq_ar_recurrence d phi 1, h2,
      det_gegenbauerPrincipalMatrix_recurrence d phi 0, hp1, hs2, hs3, gegenbauerCoeff_one]
    simp only [Nat.cast_ofNat, show (1 + 2 : ℕ) = 3 by rfl]
    rw [show gegenbauerPrincipalMatrix d phi (0 + 2) = gegenbauerPrincipalMatrix d phi 2 by rfl]
    ring
  | n + 4, _ => by
    have ih1 := gegenbauerCoeff_eq_principal_det_sub d phi (j := n + 3) (by omega)
    have ih2 := gegenbauerCoeff_eq_principal_det_sub d phi (j := n + 2) (by omega)
    rw [gegenbauerCoeff_eq_ar_recurrence d phi (n + 2), ih1, ih2,
      det_gegenbauerPrincipalMatrix_recurrence d phi (n + 1),
      det_gegenbauerSubMatrix_recurrence d phi n]
    simp only [show n + 2 + 2 = n + 4 by omega]; ring

/-- **Proposition 2** (`\label{Gegenbauer2}`, fundamental-solution form): for all `j ≥ 2`,
`c_j^{(d)}(phi) = ξ(j, 1) * (2 * phi * d) + ξ^{(2)}(j, 1)`. -/
theorem gegenbauerCoeff_eq_principal_det_add_second (d phi : ℝ) {j : ℕ} (hj : 2 ≤ j) :
    gegenbauerCoeff d phi j =
      (gegenbauerPrincipalMatrix d phi j).det * (2 * phi * d) +
        (gegenbauerSecondFundMatrix d phi j).det := by
  rw [gegenbauerCoeff_eq_principal_det_sub d phi hj, det_gegenbauerSecondFundMatrix d phi hj]; ring

/-- Single `(j - 1) × (j - 1)` tridiagonal Hessenberg matrix from Corollary 1 whose determinant
equals the `j`-th Gegenbauer coefficient `c_j^{(d)}(phi)` for all `j ≥ 2`. -/
def gegenbauerSingleMatrix (d phi : ℝ) (j : ℕ) : Matrix (Fin (j - 1)) (Fin (j - 1)) ℝ :=
  Matrix.of fun i l ↦
    if l.1 = 0 then
      if i.1 = 0 then d * (2 * phi ^ 2 * (d + 1) - 1)
      else if i.1 = 1 then -2 * phi * d * ((2 * d + 1) / 3)
      else 0
    else if i.1 = l.1 then 2 * phi * ((d - 1) / (i.1 + 2 : ℝ) + 1)
    else if i.1 + 1 = l.1 then -1
    else if i.1 = l.1 + 1 then -(2 * (d - 1) / (i.1 + 2 : ℝ) + 1)
    else 0

/-- Definitional expansion of `gegenbauerSingleMatrix`. -/
theorem gegenbauerSingleMatrix_def (d phi : ℝ) (j : ℕ) :
    gegenbauerSingleMatrix d phi j = Matrix.of fun i l ↦
      if l.1 = 0 then
        if i.1 = 0 then d * (2 * phi ^ 2 * (d + 1) - 1)
        else if i.1 = 1 then -2 * phi * d * ((2 * d + 1) / 3)
        else 0
      else if i.1 = l.1 then 2 * phi * ((d - 1) / (i.1 + 2 : ℝ) + 1)
      else if i.1 + 1 = l.1 then -1
      else if i.1 = l.1 + 1 then -(2 * (d - 1) / (i.1 + 2 : ℝ) + 1)
      else 0 := rfl

/-- Entry `(0, 0)` of `gegenbauerSingleMatrix d phi j` equals
`d * (2 * phi^2 * (d + 1) - 1)`. -/
theorem gegenbauerSingleMatrix_apply_zero_zero (d phi : ℝ) {j : ℕ} (hj : 2 ≤ j) :
    gegenbauerSingleMatrix d phi j ⟨0, by omega⟩ ⟨0, by omega⟩ =
      d * (2 * phi ^ 2 * (d + 1) - 1) := by simp [gegenbauerSingleMatrix]

/-- Entry `(1, 0)` of `gegenbauerSingleMatrix d phi j` equals
`-2 * phi * d * ((2 * d + 1) / 3)`. -/
theorem gegenbauerSingleMatrix_apply_one_zero (d phi : ℝ) {j : ℕ} (hj : 3 ≤ j) :
    gegenbauerSingleMatrix d phi j ⟨1, by omega⟩ ⟨0, by omega⟩ =
      -2 * phi * d * ((2 * d + 1) / 3) := by simp [gegenbauerSingleMatrix]

/-- Entries `(i, 0)` for `2 ≤ i` in `gegenbauerSingleMatrix d phi j` equal `0`. -/
theorem gegenbauerSingleMatrix_apply_col_zero_of_two_le (d phi : ℝ) {j : ℕ}
    {i : Fin (j - 1)} (hi : 2 ≤ i.1) :
    gegenbauerSingleMatrix d phi j i ⟨0, Nat.zero_lt_of_ne_zero (by have := i.isLt; omega)⟩ =
      0 := by simp [gegenbauerSingleMatrix, show i.1 ≠ 0 by omega, show i.1 ≠ 1 by omega]

@[simp, grind =]
theorem gegenbauerSingleMatrix_apply_diag_of_pos (d phi : ℝ) (j : ℕ) {i : Fin (j - 1)}
    (hi : 0 < i.1) :
    gegenbauerSingleMatrix d phi j i i = 2 * phi * ((d - 1) / (i.1 + 2 : ℝ) + 1) := by
  simp [gegenbauerSingleMatrix, hi.ne']

@[simp, grind =]
theorem gegenbauerSingleMatrix_apply_superdiag (d phi : ℝ) (j : ℕ) (i : Fin (j - 2)) :
    gegenbauerSingleMatrix d phi j ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩ = -1 := by
  simp [gegenbauerSingleMatrix]

@[simp, grind =]
theorem gegenbauerSingleMatrix_apply_subdiag_of_pos (d phi : ℝ) (j : ℕ) {i : Fin (j - 2)}
    (hi : 0 < i.1) :
    gegenbauerSingleMatrix d phi j ⟨i.1 + 1, by omega⟩ ⟨i.1, by omega⟩ =
      -(2 * (d - 1) / ((i.1 + 1 : ℕ) + 2 : ℝ) + 1) := by
  rw [gegenbauerSingleMatrix, Matrix.of_apply]; dsimp only
  rw [ite_eq_right (fun h ↦ absurd h hi.ne'), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_left rfl]

/-- Off-tridiagonal entries of `gegenbauerSingleMatrix` vanish. -/
theorem gegenbauerSingleMatrix_apply_eq_zero (d phi : ℝ) (j : ℕ) {i l : Fin (j - 1)}
    (h0 : i.1 ≠ l.1) (h1 : i.1 + 1 ≠ l.1) (h2 : i.1 ≠ l.1 + 1) :
    gegenbauerSingleMatrix d phi j i l = 0 := by
  rcases eq_or_ne l.1 0 with hl0 | hl0
  · simp [gegenbauerSingleMatrix, hl0, show i.1 ≠ 0 by omega, show i.1 ≠ 1 by omega]
  · simp [gegenbauerSingleMatrix, hl0, h0, h1, h2]

/-- **Corollary 1**: for every `j ≥ 2`, the `j`-th Gegenbauer coefficient equals the determinant
of the single `(j - 1) × (j - 1)` banded Hessenberg (tridiagonal) matrix
`gegenbauerSingleMatrix d phi j`. -/
theorem gegenbauerCoeff_eq_single_det (d phi : ℝ) {j : ℕ} (hj : 2 ≤ j) :
    (gegenbauerSingleMatrix d phi j).det = gegenbauerCoeff d phi j := by
  let c₀ : Fin (j - 1) := ⟨0, by omega⟩
  let A := gegenbauerPrincipalMatrix d phi j
  let B := gegenbauerSecondFundMatrix d phi j
  let u : Fin (j - 1) → ℝ := fun i ↦ A i c₀
  let v : Fin (j - 1) → ℝ := fun i ↦ B i c₀
  have hcol : gegenbauerSingleMatrix d phi j = A.updateCol c₀ ((2 * phi * d) • u + v) := by
    ext i l; rw [Matrix.updateCol_apply]
    by_cases hl : l = c₀
    · subst hl
      simp only [↓reduceIte, Pi.add_apply, Pi.smul_apply, smul_eq_mul, u, v, A, B, c₀,
        gegenbauerSingleMatrix, gegenbauerSecondFundMatrix, gegenbauerPrincipalMatrix,
        Matrix.of_apply]
      rcases eq_or_ne i.1 0 with hi0 | hi0
      · simp [hi0, gegenbauerArCoeff]; ring
      · rcases eq_or_ne i.1 1 with hi1 | hi1
        · simp [hi1, gegenbauerArCoeff]; ring
        · simp [hi0, hi1]
    · have hl0 : l.1 ≠ 0 := fun h ↦ hl (Fin.ext h)
      simp [hl, hl0, A, gegenbauerSingleMatrix, gegenbauerPrincipalMatrix, gegenbauerArCoeff]
  have hA : A.updateCol c₀ u = A := Matrix.updateCol_eq_self A c₀
  have hB : A.updateCol c₀ v = B := by
    ext i l; rw [Matrix.updateCol_apply]
    by_cases hl : l = c₀
    · subst hl; simp [v]
    · have hl0 : l.1 ≠ 0 := fun h ↦ hl (Fin.ext h)
      simp [hl, B, gegenbauerSecondFundMatrix, hl0, A]
  rw [hcol, Matrix.det_updateCol_add, Matrix.det_updateCol_smul, hA, hB]
  dsimp only [A, B]; rw [gegenbauerCoeff_eq_principal_det_add_second d phi hj]; ring

end PropositionAndCorollary

/-! ### 5. Concrete Witnesses and Sharpness -/

section Witnesses

/-- Concrete `j = 2` verification of Proposition 2 and Corollary 1. -/
theorem gegenbauer_witness_j2 (d phi : ℝ) :
    (gegenbauerPrincipalMatrix d phi 2).det * (2 * phi * d) -
        d * (gegenbauerSubMatrix d phi 2).det = 2 * d * (d + 1) * phi ^ 2 - d ∧
      (gegenbauerSingleMatrix d phi 2).det = 2 * d * (d + 1) * phi ^ 2 - d ∧
      (gegenbauerSingleMatrix d phi 2).det = gegenbauerCoeff d phi 2 := by
  refine ⟨?_, ?_, gegenbauerCoeff_eq_single_det d phi (by decide : 2 ≤ 2)⟩
  · rw [← gegenbauerCoeff_eq_principal_det_sub d phi (by decide : 2 ≤ 2), gegenbauerCoeff_two]
  · rw [gegenbauerCoeff_eq_single_det d phi (by decide : 2 ≤ 2), gegenbauerCoeff_two]

/-- Concrete `j = 3` verification of Proposition 2 and Corollary 1. -/
theorem gegenbauer_witness_j3 (d phi : ℝ) :
    (gegenbauerPrincipalMatrix d phi 3).det * (2 * phi * d) -
        d * (gegenbauerSubMatrix d phi 3).det = gegenbauerCoeff d phi 3 ∧
      (gegenbauerSingleMatrix d phi 3).det = gegenbauerCoeff d phi 3 :=
  ⟨(gegenbauerCoeff_eq_principal_det_sub d phi (by decide : 2 ≤ 3)).symm,
    gegenbauerCoeff_eq_single_det d phi (by decide : 2 ≤ 3)⟩

/-- Numeric witness for Example 2 at `d = 1 / 4`, `phi = 1 / 2`, `z = 1 / 2`:
`∑' j, c_j^{(1/4)}(1/2) * (1/2)^j = (3/4)^(-1/4)`. -/
theorem gegenbauer_generating_witness :
    HasSum (fun j : ℕ ↦ gegenbauerCoeff (1 / 4) (1 / 2) j * (1 / 2 : ℝ) ^ j)
      ((3 / 4 : ℝ) ^ (-(1 / 4 : ℝ))) := by
  have h := (gegenbauer_example_generating_and_bound (d := 1 / 4) (phi := 1 / 2) (z := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1
  norm_num at h ⊢
  exact h

/-- Boundary sharpness witness for Example 2 at `d = 1 / 4 ∈ (0, 1 / 2)`, `phi = 1`, `z = 1`:
`1 - 2 * phi * z + z ^ 2 = 0` and the power series diverges. -/
theorem gegenbauer_boundary_sharpness_witness :
    (1 - 2 * (1 : ℝ) * 1 + 1 ^ 2 = 0) ∧
      ¬ Summable (fun j : ℕ ↦ gegenbauerCoeff (1 / 4) 1 j * (1 : ℝ) ^ j) :=
  ⟨by norm_num, not_summable_gegenbauerCoeff_one_at_one (by norm_num)⟩

end Witnesses

end Papers.arxiv_2110_06168
