module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Molla Basir Ahamed, Vasudevarao Allu,
   "Bohr-Rogosinski and improved Bohr type inequalities for certain fully starlike harmonic
   mappings", arXiv:2104.04509, https://arxiv.org/abs/2104.04509. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Papers.arxiv_2104_04509.Defs

import PaperLib.Analysis.Complex.PositiveRealPart
import PaperLib.Analysis.HarmonicMapping.BoundaryDisc
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Function.Jacobian
import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain
import TauCeti.Analysis.SpecialFunctions.Log.NegLogOneSub
import TauCeti.LinearAlgebra.Complex.Determinant

/-!
# Coefficient Bounds, Growth Theorem, Univalence Radius, and Area Formula

Sharp Maclaurin coefficient inequalities, derivative and radial growth bounds, univalence and
boundary distance estimates, and the subdisk area formula for the harmonic mapping class
$\mathcal{P}_{\mathcal{H}}^0(M)$.

## Main declarations

* `Papers.arxiv_2104_04509.IsClassPH0.norm_holCoeff_add_mul_antiHolCoeff_le`,
  `Papers.arxiv_2104_04509.IsClassPH0.norm_holCoeff_add_norm_antiHolCoeff_le`,
  `Papers.arxiv_2104_04509.IsClassPH0.abs_norm_holCoeff_sub_norm_antiHolCoeff_le`,
  `Papers.arxiv_2104_04509.IsClassPH0.norm_holCoeff_le`,
  `Papers.arxiv_2104_04509.IsClassPH0.norm_antiHolCoeff_le`,
  `Papers.arxiv_2104_04509.IsClassPH0.summable_norm_holCoeff_add_antiHolCoeff_mul_pow`,
  `Papers.arxiv_2104_04509.IsClassPH0.tsum_norm_holCoeff_add_antiHolCoeff_mul_pow_le`:
  sharp Maclaurin coefficient bounds and radial majorant summability.
* `Papers.arxiv_2104_04509.IsClassPH0.le_re_deriv_holPart_add_mul`,
  `Papers.arxiv_2104_04509.IsClassPH0.norm_deriv_holPart_add_norm_deriv_antiHolPart_le`,
  `Papers.arxiv_2104_04509.IsClassPH0.le_norm_deriv_holPart_sub_norm_deriv_antiHolPart`,
  `Papers.arxiv_2104_04509.IsClassPH0.norm_apply_le`,
  `Papers.arxiv_2104_04509.IsClassPH0.le_norm_apply`:
  sharp derivative and growth bounds on `Metric.ball (0 : ℂ) 1`.
* `Papers.arxiv_2104_04509.critRadius`,
  `Papers.arxiv_2104_04509.IsClassPH0.injOn_critRadius`,
  `Papers.arxiv_2104_04509.IsClassPH0.nonempty_frontier_image`,
  `Papers.arxiv_2104_04509.IsClassPH0.le_infDist_frontier`,
  `Papers.arxiv_2104_04509.infDist_frontier_extremalHarmonic`:
  univalence radius $\min(1, e^{1/(2M)} - 1)$ and sharp boundary distance bound.
* `Papers.arxiv_2104_04509.harmonicSubdiskArea`,
  `Papers.arxiv_2104_04509.IsClassH.harmonicSubdiskArea_eq_toReal_volume_image`,
  `Papers.arxiv_2104_04509.IsClassPH0.harmonicSubdiskArea_div_pi_eq_tsum`,
  `Papers.arxiv_2104_04509.IsClassPH0.harmonicSubdiskArea_div_pi_le`,
  `Papers.arxiv_2104_04509.harmonicSubdiskArea_extremalHarmonic_div_pi_eq`,
  `Papers.arxiv_2104_04509.IsClassPH0.complexJacobian_le`:
  harmonic subdisk area identity, sharp area upper bound, and pointwise Jacobian estimate.

## Source correspondence

* `Ahamed-Allu-P3-06-04-2021.tex`: Lemma 1.8, Lemma 1.9,
  boundary distance bound `\eqref{e-3.3}` and extremal equality `\eqref{e-3.8}`, harmonic subdisk
  area formula `\eqref{e-3.18}`–`\eqref{e-3.21}`, and Jacobian bound `\eqref{e-3.13}`.

## Formalization Notes

None for the statements in this module. (The pointwise Jacobian estimate in `\eqref{e-3.13}` holds
for $|J_f(z)|$ without assuming $|h'(z)| \ge |g'(z)|$.)
-/

@[expose] public section

namespace Papers.arxiv_2104_04509

open Filter MeasureTheory Metric Real Set Topology
open scoped ComplexConjugate

/-! ### Auxiliary Carathéodory Transform and Coefficient Estimates -/

section CoefficientEstimates

private noncomputable def auxCaratheodory (M : ℝ) (f : ℂ → ℂ) (ε w : ℂ) : ℂ :=
  1 + (M : ℂ)⁻¹ * w * (deriv (deriv (holPart f)) w + ε * deriv (deriv (antiHolPart f)) w)

private lemma auxCaratheodory_apply (M : ℝ) (f : ℂ → ℂ) (ε w : ℂ) :
    auxCaratheodory M f ε w =
      1 + (M : ℂ)⁻¹ * w *
        (deriv (deriv (holPart f)) w + ε * deriv (deriv (antiHolPart f)) w) := rfl

private lemma isNormalizedCaratheodory_auxCaratheodory {M : ℝ} {f : ℂ → ℂ}
    (hf : IsClassPH0 M f) {ε : ℂ} (hε : ‖ε‖ ≤ 1) :
    Complex.IsNormalizedCaratheodory (auxCaratheodory M f ε) := by
  have hM : 0 < M := hf.pos
  have hh := hf.isClassH0.isClassH.analyticOnNhd_holPart
  have hg := hf.isClassH0.isClassH.analyticOnNhd_antiHolPart
  have hdiff : DifferentiableOn ℂ (auxCaratheodory M f ε) (ball (0 : ℂ) 1) := by
    rw [show auxCaratheodory M f ε = fun w ↦
        1 + (M : ℂ)⁻¹ * w * (deriv (deriv (holPart f)) w + ε * deriv (deriv (antiHolPart f)) w)
      from rfl]
    exact (differentiableOn_const 1).add
      (((differentiableOn_const _).mul differentiableOn_id).mul
        (hh.deriv.deriv.differentiableOn.add
          ((differentiableOn_const ε).mul hg.deriv.deriv.differentiableOn)))
  rw [Complex.isNormalizedCaratheodory_iff, Complex.isCaratheodoryOnDisc_iff]
  refine ⟨⟨hdiff, fun w hw ↦ ?_⟩, by simp [auxCaratheodory_apply]⟩
  have hineq := hf.re_mul_deriv_deriv_holPart hw
  have hre_le : -(ε * (w * deriv (deriv (antiHolPart f)) w)).re ≤
      ‖w * deriv (deriv (antiHolPart f)) w‖ := by
    have h1 : |(ε * (w * deriv (deriv (antiHolPart f)) w)).re| ≤
        ‖ε * (w * deriv (deriv (antiHolPart f)) w)‖ := Complex.abs_re_le_norm _
    have h2 : ‖ε * (w * deriv (deriv (antiHolPart f)) w)‖ ≤
        ‖w * deriv (deriv (antiHolPart f)) w‖ := by
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) hε
    linarith [(abs_le.mp (h1.trans h2)).1]
  have hid : auxCaratheodory M f ε w =
      1 + ((M⁻¹ : ℝ) : ℂ) * (w * deriv (deriv (holPart f)) w +
        ε * (w * deriv (deriv (antiHolPart f)) w)) := by
    rw [auxCaratheodory_apply, Complex.ofReal_inv]; ring
  rw [hid, Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, Complex.add_re]
  have hsum_gt : -M < (w * deriv (deriv (holPart f)) w).re +
      (ε * (w * deriv (deriv (antiHolPart f)) w)).re := by linarith
  have h1 := mul_lt_mul_of_pos_left hsum_gt (inv_pos.mpr hM)
  rw [mul_neg, inv_mul_cancel₀ hM.ne'] at h1
  linarith

private lemma taylorCoeffAtZero_eq_of_hasSum_ball {F : ℂ → ℂ} {c : ℕ → ℂ}
    (h : ∀ w ∈ ball (0 : ℂ) 1, HasSum (fun k : ℕ ↦ c k * w ^ k) (F w)) (k : ℕ) :
    Complex.taylorCoeffAtZero F k = c k := by
  let p : FormalMultilinearSeries ℂ ℂ ℂ := FormalMultilinearSeries.ofScalars ℂ c
  have hp : HasFPowerSeriesAt F p 0 := hasFPowerSeriesAt_iff.mpr <|
    (eventually_of_mem (ball_mem_nhds (0 : ℂ) zero_lt_one) h).mono fun z hz ↦ by
      rw [zero_add]
      exact hz.congr_fun fun n ↦ by simp [p, mul_comm]
  simpa [p, Complex.taylorCoeffAtZero_def, div_eq_inv_mul, mul_comm] using congrArg
    (fun q : FormalMultilinearSeries ℂ ℂ ℂ ↦ q.coeff k)
    (hp.analyticAt.hasFPowerSeriesAt.eq_formalMultilinearSeries hp)

private lemma taylorCoeffAtZero_auxCaratheodory {M : ℝ} {f : ℂ → ℂ}
    (hf : IsClassPH0 M f) (ε : ℂ) (n : ℕ) :
    Complex.taylorCoeffAtZero (auxCaratheodory M f ε) (n + 1) =
      (M : ℂ)⁻¹ * (((n + 2 : ℕ) : ℂ) * ((n + 1 : ℕ) : ℂ) *
        (holCoeff f (n + 2) + ε * antiHolCoeff f (n + 2))) := by
  have hh := hf.isClassH0.isClassH.analyticOnNhd_holPart
  have hg := hf.isClassH0.isClassH.analyticOnNhd_antiHolPart
  let d : ℕ → ℂ := fun k ↦ (M : ℂ)⁻¹ * (((k + 2 : ℕ) : ℂ) * ((k + 1 : ℕ) : ℂ) *
    (holCoeff f (k + 2) + ε * antiHolCoeff f (k + 2)))
  let c : ℕ → ℂ := fun k ↦ match k with
    | 0 => 1
    | k + 1 => d k
  refine taylorCoeffAtZero_eq_of_hasSum_ball (c := c) (fun w hw ↦ ?_) (n + 1)
  have hadd := ((Complex.hasSum_taylorCoeffAtZero_mul_pow hh.deriv.deriv.differentiableOn hw).add
    ((Complex.hasSum_taylorCoeffAtZero_mul_pow hg.deriv.deriv.differentiableOn hw).mul_left
      ε)).mul_left ((M : ℂ)⁻¹ * w)
  have hd_eq : ∀ k : ℕ,
      (M : ℂ)⁻¹ * (Complex.taylorCoeffAtZero (deriv (deriv (holPart f))) k +
        ε * Complex.taylorCoeffAtZero (deriv (deriv (antiHolPart f))) k) = d k := fun k ↦ by
    have htc_h : Complex.taylorCoeffAtZero (deriv (deriv (holPart f))) k =
        ((k + 2 : ℕ) : ℂ) * ((k + 1 : ℕ) : ℂ) * holCoeff f (k + 2) := by
      rw [Complex.taylorCoeffAtZero_deriv hh.deriv.differentiableOn k,
        Complex.taylorCoeffAtZero_deriv hh.differentiableOn (k + 1), holCoeff_def]
      push_cast; ring
    have htc_g : Complex.taylorCoeffAtZero (deriv (deriv (antiHolPart f))) k =
        ((k + 2 : ℕ) : ℂ) * ((k + 1 : ℕ) : ℂ) * antiHolCoeff f (k + 2) := by
      rw [Complex.taylorCoeffAtZero_deriv hg.deriv.differentiableOn k,
        Complex.taylorCoeffAtZero_deriv hg.differentiableOn (k + 1), antiHolCoeff_def]
      push_cast; ring
    rw [htc_h, htc_g]; dsimp only [d]; ring
  have hshift : HasSum (fun k : ℕ ↦ c (k + 1) * w ^ (k + 1)) (auxCaratheodory M f ε w - 1) := by
    rw [show auxCaratheodory M f ε w - 1 = (M : ℂ)⁻¹ * w *
        (deriv (deriv (holPart f)) w + ε * deriv (deriv (antiHolPart f)) w) by
      rw [auxCaratheodory_apply]; ring]
    exact hadd.congr_fun fun k ↦ by dsimp only [c]; rw [← hd_eq k]; ring
  exact (hasSum_nat_add_iff' (f := fun k ↦ c k * w ^ k) 1).mp
    (by simpa [c, Finset.sum_range_one] using hshift)

/-- Sharp rotated coefficient bound for `f ∈ IsClassPH0 M`: for any `ε : ℂ` with `‖ε‖ ≤ 1` and
any `n : ℕ`, `‖a_{n+2} + ε b_{n+2}‖ ≤ 2 M / ((n + 2)(n + 1))`. -/
theorem IsClassPH0.norm_holCoeff_add_mul_antiHolCoeff_le {M : ℝ} {f : ℂ → ℂ}
    (hf : IsClassPH0 M f) {ε : ℂ} (hε : ‖ε‖ ≤ 1) (n : ℕ) :
    ‖holCoeff f (n + 2) + ε * antiHolCoeff f (n + 2)‖ ≤
      2 * M / (((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ)) := by
  have hP := isNormalizedCaratheodory_auxCaratheodory hf hε
  have hbound := hP.norm_iteratedDeriv_zero_div_factorial_le (n := n + 1) (by omega)
  have hcoeff : iteratedDeriv (n + 1) (auxCaratheodory M f ε) 0 / ((n + 1).factorial : ℂ) =
      Complex.taylorCoeffAtZero (auxCaratheodory M f ε) (n + 1) := by
    rw [Complex.taylorCoeffAtZero_def, div_eq_inv_mul]
  rw [hcoeff, taylorCoeffAtZero_auxCaratheodory hf ε n, norm_mul, norm_mul, norm_mul, norm_inv,
    Complex.norm_of_nonneg hf.pos.le, Complex.norm_natCast, Complex.norm_natCast] at hbound
  have hM : 0 < M := hf.pos
  have hden : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) := by positivity
  rw [le_div_iff₀ hden]
  have hmul := mul_le_mul_of_nonneg_left hbound hM.le
  rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hM.ne', one_mul] at hmul
  linarith

private lemma exists_norm_eq_one_norm_add_mul (a b : ℂ) :
    ∃ ε : ℂ, ‖ε‖ = 1 ∧ ‖a + ε * b‖ = ‖a‖ + ‖b‖ := by
  by_cases ha : a = 0
  · subst ha; exact ⟨1, norm_one, by simp⟩
  · by_cases hb : b = 0
    · subst hb; exact ⟨1, norm_one, by simp⟩
    · refine ⟨(a / (‖a‖ : ℂ)) * ((‖b‖ : ℂ) / b), ?_, ?_⟩
      · rw [norm_mul, norm_div, norm_div, Complex.norm_of_nonneg (norm_nonneg a),
          Complex.norm_of_nonneg (norm_nonneg b), div_self (norm_ne_zero_iff.mpr ha),
          div_self (norm_ne_zero_iff.mpr hb), one_mul]
      · have heq : a + ((a / (‖a‖ : ℂ)) * ((‖b‖ : ℂ) / b)) * b =
            a * (((1 + ‖b‖ / ‖a‖ : ℝ) : ℂ)) := by
          have ha_ne : (‖a‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr ha)
          push_cast; field_simp [ha_ne, hb]
        rw [heq, norm_mul, Complex.norm_of_nonneg (by positivity)]
        field_simp [(norm_pos_iff.mpr ha).ne']

/-- Coefficient sum estimate for `f ∈ IsClassPH0 M`: for every `n : ℕ`,
`‖holCoeff f (n + 2)‖ + ‖antiHolCoeff f (n + 2)‖ ≤ 2 * M / (((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ))`.
-/
theorem IsClassPH0.norm_holCoeff_add_norm_antiHolCoeff_le {M : ℝ} {f : ℂ → ℂ}
    (hf : IsClassPH0 M f) (n : ℕ) :
    ‖holCoeff f (n + 2)‖ + ‖antiHolCoeff f (n + 2)‖ ≤
      2 * M / (((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ)) := by
  obtain ⟨ε, hε, heq⟩ :=
    exists_norm_eq_one_norm_add_mul (holCoeff f (n + 2)) (antiHolCoeff f (n + 2))
  simpa only [heq] using hf.norm_holCoeff_add_mul_antiHolCoeff_le hε.le n

/-- Coefficient modulus-difference estimate for `f ∈ IsClassPH0 M`: for every `n : ℕ`,
`|‖holCoeff f (n + 2)‖ - ‖antiHolCoeff f (n + 2)‖|`
`≤ 2 * M / (((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ))`. -/
theorem IsClassPH0.abs_norm_holCoeff_sub_norm_antiHolCoeff_le {M : ℝ} {f : ℂ → ℂ}
    (hf : IsClassPH0 M f) (n : ℕ) :
    |‖holCoeff f (n + 2)‖ - ‖antiHolCoeff f (n + 2)‖| ≤
      2 * M / (((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ)) := by
  have h1 : |‖holCoeff f (n + 2)‖ - ‖antiHolCoeff f (n + 2)‖| ≤
      ‖holCoeff f (n + 2)‖ + ‖antiHolCoeff f (n + 2)‖ := by
    rw [abs_le]
    constructor <;>
      linarith [norm_nonneg (holCoeff f (n + 2)), norm_nonneg (antiHolCoeff f (n + 2))]
  exact h1.trans (hf.norm_holCoeff_add_norm_antiHolCoeff_le n)

/-- Individual holomorphic coefficient estimate for `f ∈ IsClassPH0 M`: for every `n : ℕ`,
`‖holCoeff f (n + 2)‖ ≤ 2 * M / (((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ))`. -/
theorem IsClassPH0.norm_holCoeff_le {M : ℝ} {f : ℂ → ℂ} (hf : IsClassPH0 M f) (n : ℕ) :
    ‖holCoeff f (n + 2)‖ ≤ 2 * M / (((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ)) := by
  linarith [hf.norm_holCoeff_add_norm_antiHolCoeff_le n, norm_nonneg (antiHolCoeff f (n + 2))]

/-- Individual antiholomorphic coefficient estimate for `f ∈ IsClassPH0 M`: for every `n : ℕ`,
`‖antiHolCoeff f (n + 2)‖ ≤ 2 * M / (((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ))`. -/
theorem IsClassPH0.norm_antiHolCoeff_le {M : ℝ} {f : ℂ → ℂ} (hf : IsClassPH0 M f) (n : ℕ) :
    ‖antiHolCoeff f (n + 2)‖ ≤ 2 * M / (((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ)) := by
  linarith [hf.norm_holCoeff_add_norm_antiHolCoeff_le n, norm_nonneg (holCoeff f (n + 2))]

/-- Summability of the radial coefficient-sum series for `f ∈ IsClassPH0 M` and `|r| ≤ 1`
(covering both `|r| < 1` and `r = 1`). -/
theorem IsClassPH0.summable_norm_holCoeff_add_antiHolCoeff_mul_pow {M : ℝ} {f : ℂ → ℂ}
    (hf : IsClassPH0 M f) {r : ℝ} (hr : |r| ≤ 1) :
    Summable fun n : ℕ ↦ (‖holCoeff f (n + 2)‖ + ‖antiHolCoeff f (n + 2)‖) * r ^ (n + 2) := by
  have hM : 0 ≤ M := hf.pos.le
  refine Summable.of_norm_bounded (hasSum_one_div_mul_pred.summable.mul_left (2 * M)) fun n ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_pow,
    abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)), mul_one_div]
  have h1 : (‖holCoeff f (n + 2)‖ + ‖antiHolCoeff f (n + 2)‖) * |r| ^ (n + 2) ≤
      (2 * M / (((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ))) * 1 :=
    mul_le_mul (hf.norm_holCoeff_add_norm_antiHolCoeff_le n) (pow_le_one₀ (abs_nonneg r) hr)
      (by positivity) (div_nonneg (by linarith) (by positivity))
  simpa [div_eq_mul_inv] using h1

/-- Summability of the boundary coefficient-sum series `∑' n, (‖a_{n+2}‖ + ‖b_{n+2}‖)` for
`f ∈ IsClassPH0 M`. -/
theorem IsClassPH0.summable_norm_holCoeff_add_antiHolCoeff {M : ℝ} {f : ℂ → ℂ}
    (hf : IsClassPH0 M f) :
    Summable fun n : ℕ ↦ ‖holCoeff f (n + 2)‖ + ‖antiHolCoeff f (n + 2)‖ := by
  simpa using hf.summable_norm_holCoeff_add_antiHolCoeff_mul_pow (r := 1) (by norm_num)

/-- Sharp upper bound on the radial coefficient-sum majorant for `f ∈ IsClassPH0 M` and
`0 ≤ r < 1`. -/
theorem IsClassPH0.tsum_norm_holCoeff_add_antiHolCoeff_mul_pow_le {M : ℝ} {f : ℂ → ℂ}
    (hf : IsClassPH0 M f) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∑' n : ℕ, (‖holCoeff f (n + 2)‖ + ‖antiHolCoeff f (n + 2)‖) * r ^ (n + 2) ≤
      2 * M * (r + (1 - r) * Real.log (1 - r)) := by
  have hr_abs : |r| < 1 := by rwa [abs_of_nonneg hr0]
  have hmaj := (hasSum_pow_div_mul_pred hr_abs).mul_left (2 * M)
  rw [← hmaj.tsum_eq]
  refine (hf.summable_norm_holCoeff_add_antiHolCoeff_mul_pow hr_abs.le).tsum_le_tsum
    (fun n ↦ ?_) hmaj.summable
  rw [show 2 * M * (r ^ (n + 2) / (((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ))) =
      (2 * M / (((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ))) * r ^ (n + 2) by ring]
  exact mul_le_mul_of_nonneg_right (hf.norm_holCoeff_add_norm_antiHolCoeff_le n) (pow_nonneg hr0 _)

/-- Sharp upper bound `∑' n, (‖a_{n+2}‖ + ‖b_{n+2}‖) ≤ 2 * M` at the boundary `r = 1`. -/
theorem IsClassPH0.tsum_norm_holCoeff_add_antiHolCoeff_le {M : ℝ} {f : ℂ → ℂ}
    (hf : IsClassPH0 M f) :
    ∑' n : ℕ, (‖holCoeff f (n + 2)‖ + ‖antiHolCoeff f (n + 2)‖) ≤ 2 * M := by
  have hmaj := hasSum_one_div_mul_pred.mul_left (2 * M)
  rw [mul_one] at hmaj
  rw [← hmaj.tsum_eq]
  refine hf.summable_norm_holCoeff_add_antiHolCoeff.tsum_le_tsum (fun n ↦ ?_) hmaj.summable
  rw [mul_one_div]
  exact hf.norm_holCoeff_add_norm_antiHolCoeff_le n

end CoefficientEstimates

/-! ### Derivative Estimates and Growth Theorem -/

section GrowthAndDerivatives

private lemma ofReal_mul_mem_unitBall {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) : (u : ℂ) * z ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hu.1]
  exact (mul_le_of_le_one_left (norm_nonneg z) hu.2).trans_lt (mem_ball_zero_iff.mp hz)

private lemma hasDerivAt_radial_log_lower (M r : ℝ) {u : ℝ} (hu : 0 ≤ u) (hr : 0 ≤ r) :
    HasDerivAt (fun t : ℝ ↦ -2 * M * Real.log (1 + t * r))
      (-2 * M * r / (1 + u * r)) u := by
  have hpos : 0 < 1 + u * r := by positivity
  have hlin : HasDerivAt (fun t : ℝ ↦ 1 + t * r) r u := by
    simpa using ((hasDerivAt_id u).mul_const r).const_add (1 : ℝ)
  refine ((hlin.log hpos.ne').const_mul (-2 * M)).congr_deriv ?_
  ring

private lemma hasDerivAt_radial_growth_lower (M r : ℝ) {u : ℝ} (hu : 0 ≤ u) (hr : 0 ≤ r) :
    HasDerivAt (fun t : ℝ ↦ t * r + 2 * M * (t * r - (1 + t * r) * Real.log (1 + t * r)))
      (r * (1 - 2 * M * Real.log (1 + u * r))) u := by
  have hpos : 0 < 1 + u * r := by positivity
  have htr : HasDerivAt (fun t : ℝ ↦ t * r) r u := by simpa using (hasDerivAt_id u).mul_const r
  have h1tr : HasDerivAt (fun t : ℝ ↦ 1 + t * r) r u := by simpa using htr.const_add (1 : ℝ)
  have hd := htr.add ((htr.sub (h1tr.mul (h1tr.log hpos.ne'))).const_mul (2 * M))
  refine hd.congr_deriv ?_
  field_simp [hpos.ne']; ring

/-- Sharp radial derivative real-part lower bound for `f ∈ IsClassPH0 M`: for `z ∈ ball 0 1` and
`‖ε‖ ≤ 1`,
`1 - 2 * M * Real.log (1 + ‖z‖) ≤ (deriv (holPart f) z + ε * deriv (antiHolPart f) z).re`. -/
theorem IsClassPH0.le_re_deriv_holPart_add_mul {M : ℝ} {f : ℂ → ℂ} (hf : IsClassPH0 M f)
    {z ε : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (hε : ‖ε‖ ≤ 1) :
    1 - 2 * M * Real.log (1 + ‖z‖) ≤
      (deriv (holPart f) z + ε * deriv (antiHolPart f) z).re := by
  have hf0 := hf.isClassH0
  have hfH := hf0.isClassH
  have hh := hfH.analyticOnNhd_holPart
  have hg := hfH.analyticOnNhd_antiHolPart
  have hftc_h := Complex.deriv_sub_deriv_zero_eq_radial_integral hh hz
  have hftc_g := Complex.deriv_sub_deriv_zero_eq_radial_integral hg hz
  rw [hfH.deriv_holPart_zero] at hftc_h
  rw [hf0.deriv_antiHolPart_zero, sub_zero] at hftc_g
  let F : ℝ → ℂ := fun u ↦
    (deriv (deriv (holPart f)) ((u : ℂ) * z) + ε * deriv (deriv (antiHolPart f)) ((u : ℂ) * z)) * z
  have hmap : ContinuousOn (fun u : ℝ ↦ (u : ℂ) * z) (Icc (0 : ℝ) 1) := by fun_prop
  have hseg : MapsTo (fun u : ℝ ↦ (u : ℂ) * z) (Icc (0 : ℝ) 1) (ball (0 : ℂ) 1) :=
    fun _ hu ↦ ofReal_mul_mem_unitBall hz hu
  have hcont_h : ContinuousOn (fun u : ℝ ↦ deriv (deriv (holPart f)) ((u : ℂ) * z) * z)
      (Icc (0 : ℝ) 1) := (hh.deriv.deriv.continuousOn.comp hmap hseg).mul continuousOn_const
  have hcont_g : ContinuousOn (fun u : ℝ ↦ deriv (deriv (antiHolPart f)) ((u : ℂ) * z) * z)
      (Icc (0 : ℝ) 1) := (hg.deriv.deriv.continuousOn.comp hmap hseg).mul continuousOn_const
  have hcontF : ContinuousOn F (Icc (0 : ℝ) 1) :=
    (hcont_h.add ((continuousOn_const (c := ε)).mul hcont_g)).congr fun u _ ↦ by
      dsimp only [F]; simp only [Pi.add_apply, Pi.mul_apply]; ring
  have hint_eq : (deriv (holPart f) z + ε * deriv (antiHolPart f) z) - 1 =
      ∫ u in (0 : ℝ)..1, F u := by
    have hce : ε * deriv (antiHolPart f) z =
        ∫ u in (0 : ℝ)..1, ε * (deriv (deriv (antiHolPart f)) ((u : ℂ) * z) * z) := by
      rw [hftc_g, ← intervalIntegral.integral_const_mul]
    have hcont_εg : ContinuousOn
        (fun u : ℝ ↦ ε * (deriv (deriv (antiHolPart f)) ((u : ℂ) * z) * z)) (Icc (0 : ℝ) 1) :=
      continuousOn_const.mul hcont_g
    rw [show (deriv (holPart f) z + ε * deriv (antiHolPart f) z) - 1 =
        (deriv (holPart f) z - 1) + ε * deriv (antiHolPart f) z by ring, hftc_h, hce,
      ← intervalIntegral.integral_add (hcont_h.intervalIntegrable_of_Icc (μ := volume) zero_le_one)
        (hcont_εg.intervalIntegrable_of_Icc (μ := volume) zero_le_one)]
    exact intervalIntegral.integral_congr fun u _ ↦ by dsimp only [F]; ring
  have hre_eq : (deriv (holPart f) z + ε * deriv (antiHolPart f) z).re - 1 =
      ∫ u in (0 : ℝ)..1, (F u).re := by
    have h1 := congrArg Complex.re hint_eq
    have h2 := Complex.reCLM.intervalIntegral_comp_comm
      (hcontF.intervalIntegrable_of_Icc (μ := volume) zero_le_one)
    simp only [Complex.sub_re, Complex.one_re] at h1
    simp only [Complex.reCLM_apply] at h2
    rw [h1, ← h2]
  let lb : ℝ → ℝ := fun u ↦ -2 * M * ‖z‖ / (1 + u * ‖z‖)
  have hlb_cont : ContinuousOn lb (Icc (0 : ℝ) 1) :=
    continuousOn_const.div (continuousOn_const.add (continuousOn_id.mul continuousOn_const))
      fun u hu ↦ by have := hu.1; positivity
  have hpt : ∀ u ∈ Icc (0 : ℝ) 1, lb u ≤ (F u).re := fun u hu ↦ by
    rcases eq_or_lt_of_le hu.1 with rfl | hu_pos
    · have h0_h : deriv (deriv (holPart f)) 0 = 2 * holCoeff f 2 := by
        have ht := Complex.taylorCoeffAtZero_deriv hh.deriv.differentiableOn 0
        rw [Complex.taylorCoeffAtZero_deriv hh.differentiableOn 1, Complex.taylorCoeffAtZero_zero,
          ← holCoeff_def] at ht
        simpa [show (1 + 1 : ℂ) = 2 by norm_num] using ht
      have h0_g : deriv (deriv (antiHolPart f)) 0 = 2 * antiHolCoeff f 2 := by
        have ht := Complex.taylorCoeffAtZero_deriv hg.deriv.differentiableOn 0
        rw [Complex.taylorCoeffAtZero_deriv hg.differentiableOn 1, Complex.taylorCoeffAtZero_zero,
          ← antiHolCoeff_def] at ht
        simpa [show (1 + 1 : ℂ) = 2 by norm_num] using ht
      have hF0 : ‖F 0‖ ≤ 2 * M * ‖z‖ := by
        dsimp only [F]
        rw [Complex.ofReal_zero, zero_mul, h0_h, h0_g, norm_mul,
          show (2 : ℂ) * holCoeff f 2 + ε * (2 * antiHolCoeff f 2) =
            2 * (holCoeff f 2 + ε * antiHolCoeff f 2) by ring,
          norm_mul, Complex.norm_ofNat]
        have hcoeff := hf.norm_holCoeff_add_mul_antiHolCoeff_le hε 0
        norm_num at hcoeff
        exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg z)
      have hre0 : -‖F 0‖ ≤ (F 0).re := (abs_le.mp (Complex.abs_re_le_norm (F 0))).1
      dsimp only [lb]; simp only [zero_mul, add_zero, div_one]; linarith
    · have hP' := Complex.isNormalizedCaratheodory_iff.mp
        (isNormalizedCaratheodory_auxCaratheodory hf hε)
      have hlow := hP'.1.re_zero_mul_one_sub_div_one_add_le_re (ofReal_mul_mem_unitBall hz hu)
      rw [hP'.2, Complex.one_re, one_mul, norm_mul, Complex.norm_of_nonneg hu.1] at hlow
      have hid : (u : ℂ) * F u =
          ((M : ℝ) : ℂ) * (auxCaratheodory M f ε ((u : ℂ) * z) - 1) := by
        dsimp only [F]; rw [auxCaratheodory_apply]
        have hMne : (M : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hf.pos.ne'
        field_simp [hMne]; ring
      have hid_re := congrArg Complex.re hid
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        Complex.sub_re, Complex.one_re] at hid_re
      have h1uz : 0 < 1 + u * ‖z‖ := by positivity
      have hP_sub : -2 * u * ‖z‖ / (1 + u * ‖z‖) ≤
          (auxCaratheodory M f ε ((u : ℂ) * z)).re - 1 := by
        have hcalc : (1 - u * ‖z‖) / (1 + u * ‖z‖) - 1 = -2 * u * ‖z‖ / (1 + u * ‖z‖) := by
          field_simp [h1uz.ne']; ring
        linarith
      have hM_mul : M * (-2 * u * ‖z‖ / (1 + u * ‖z‖)) ≤ u * (F u).re := by
        rw [hid_re]; exact mul_le_mul_of_nonneg_left hP_sub hf.pos.le
      exact le_of_mul_le_mul_left (le_trans (le_of_eq (by dsimp only [lb]; ring)) hM_mul) hu_pos
  have hint_lb : ∫ u in (0 : ℝ)..1, lb u = -2 * M * Real.log (1 + ‖z‖) := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u hu ↦ by
        rw [uIcc_of_le zero_le_one] at hu
        exact hasDerivAt_radial_log_lower M ‖z‖ hu.1 (norm_nonneg z))
      (hlb_cont.intervalIntegrable_of_Icc (μ := volume) zero_le_one)
    simpa only [one_mul, zero_mul, add_zero, Real.log_one, mul_zero, sub_zero] using hftc
  have hmono := intervalIntegral.integral_mono_on zero_le_one
    (hlb_cont.intervalIntegrable_of_Icc (μ := volume) zero_le_one)
    ((Complex.continuous_re.comp_continuousOn hcontF).intervalIntegrable_of_Icc
      (μ := volume) zero_le_one) hpt
  rw [hint_lb] at hmono
  change -2 * M * Real.log (1 + ‖z‖) ≤ ∫ u in (0 : ℝ)..1, (F u).re at hmono
  rw [← hre_eq] at hmono
  linarith

private lemma deriv_tail_norm_le_of_coeff_bound {u : ℂ → ℂ}
    (hu : AnalyticOnNhd ℂ u (ball (0 : ℂ) 1)) {M : ℝ}
    (hc : ∀ n : ℕ, ‖Complex.taylorCoeffAtZero u (n + 2)‖ ≤
      2 * M / (((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ)))
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    Summable (fun n : ℕ ↦ ((n + 2 : ℕ) : ℝ) * ‖Complex.taylorCoeffAtZero u (n + 2)‖ *
      ‖z‖ ^ (n + 1)) ∧
    ‖deriv u z - deriv u 0‖ ≤ ∑' n : ℕ, ((n + 2 : ℕ) : ℝ) *
      ‖Complex.taylorCoeffAtZero u (n + 2)‖ * ‖z‖ ^ (n + 1) := by
  have hz1 : |‖z‖| < 1 := by rw [abs_norm]; exact mem_ball_zero_iff.mp hz
  have hlog : HasSum (fun n : ℕ ↦ 2 * M * (‖z‖ ^ (n + 1) / ((n + 1 : ℕ) : ℝ)))
      (-2 * M * Real.log (1 - ‖z‖)) := by
    have h1 := (hasSum_nat_add_iff' 1).mpr (Real.hasSum_pow_div_natCast hz1)
    simp only [Finset.sum_range_one, pow_zero, Nat.cast_zero, div_zero, sub_zero] at h1
    simpa [mul_neg, neg_mul] using h1.mul_left (2 * M)
  have hs : Summable fun n : ℕ ↦
      ((n + 2 : ℕ) : ℝ) * ‖Complex.taylorCoeffAtZero u (n + 2)‖ * ‖z‖ ^ (n + 1) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) hlog.summable
    have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hn2 : ((n + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    have h1 : ((n + 2 : ℕ) : ℝ) * ‖Complex.taylorCoeffAtZero u (n + 2)‖ ≤
        2 * M / ((n + 1 : ℕ) : ℝ) :=
      calc ((n + 2 : ℕ) : ℝ) * ‖Complex.taylorCoeffAtZero u (n + 2)‖
          ≤ ((n + 2 : ℕ) : ℝ) * (2 * M / (((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ))) :=
            mul_le_mul_of_nonneg_left (hc n) (by positivity)
        _ = 2 * M / ((n + 1 : ℕ) : ℝ) := by field_simp [hn2, hn1]
    rw [show 2 * M * (‖z‖ ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) =
        (2 * M / ((n + 1 : ℕ) : ℝ)) * ‖z‖ ^ (n + 1) by ring]
    exact mul_le_mul_of_nonneg_right h1 (pow_nonneg (norm_nonneg z) _)
  have hsum : HasSum (fun n : ℕ ↦
      ((n + 2 : ℕ) : ℂ) * Complex.taylorCoeffAtZero u (n + 2) * z ^ (n + 1))
      (deriv u z - deriv u 0) := by
    have h1 := (hasSum_nat_add_iff' 1).mpr
      (Complex.hasSum_taylorCoeffAtZero_mul_pow hu.deriv.differentiableOn hz)
    simp only [Finset.sum_range_one, pow_zero, mul_one, Complex.taylorCoeffAtZero_zero] at h1
    refine h1.congr_fun fun n ↦ ?_
    rw [Complex.taylorCoeffAtZero_deriv hu.differentiableOn (n + 1)]; push_cast; ring
  refine ⟨hs, ?_⟩
  rw [← hsum.tsum_eq]
  refine (norm_tsum_le_tsum_norm (hs.congr fun n ↦ by
    simp only [norm_mul, norm_pow, Complex.norm_natCast])).trans_eq (tsum_congr fun n ↦ ?_)
  simp only [norm_mul, norm_pow, Complex.norm_natCast]

/-- Sharp derivative-sum upper bound for `f ∈ IsClassPH0 M`: for `z ∈ ball 0 1`,
`‖deriv (holPart f) z‖ + ‖deriv (antiHolPart f) z‖ ≤ 1 - 2 * M * Real.log (1 - ‖z‖)`. -/
theorem IsClassPH0.norm_deriv_holPart_add_norm_deriv_antiHolPart_le {M : ℝ} {f : ℂ → ℂ}
    (hf : IsClassPH0 M f) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖deriv (holPart f) z‖ + ‖deriv (antiHolPart f) z‖ ≤ 1 - 2 * M * Real.log (1 - ‖z‖) := by
  have hf0 := hf.isClassH0
  have hfH := hf0.isClassH
  obtain ⟨hs_h, hbd_h⟩ := deriv_tail_norm_le_of_coeff_bound hfH.analyticOnNhd_holPart
    (fun n ↦ by simpa [holCoeff_def] using hf.norm_holCoeff_le n) hz
  obtain ⟨hs_g, hbd_g⟩ := deriv_tail_norm_le_of_coeff_bound hfH.analyticOnNhd_antiHolPart
    (fun n ↦ by simpa [antiHolCoeff_def] using hf.norm_antiHolCoeff_le n) hz
  rw [hfH.deriv_holPart_zero] at hbd_h
  rw [hf0.deriv_antiHolPart_zero, sub_zero] at hbd_g
  have hb_h : ‖deriv (holPart f) z‖ ≤ 1 + ∑' n : ℕ,
      ((n + 2 : ℕ) : ℝ) * ‖holCoeff f (n + 2)‖ * ‖z‖ ^ (n + 1) := by
    have htri : ‖deriv (holPart f) z‖ ≤ 1 + ‖deriv (holPart f) z - 1‖ := by
      simpa using norm_add_le (1 : ℂ) (deriv (holPart f) z - 1)
    have heq : (∑' n : ℕ, ((n + 2 : ℕ) : ℝ) * ‖Complex.taylorCoeffAtZero (holPart f) (n + 2)‖ *
        ‖z‖ ^ (n + 1)) =
        ∑' n : ℕ, ((n + 2 : ℕ) : ℝ) * ‖holCoeff f (n + 2)‖ * ‖z‖ ^ (n + 1) :=
      tsum_congr fun n ↦ by rw [holCoeff_def]
    linarith
  have hb_g : ‖deriv (antiHolPart f) z‖ ≤ ∑' n : ℕ,
      ((n + 2 : ℕ) : ℝ) * ‖antiHolCoeff f (n + 2)‖ * ‖z‖ ^ (n + 1) := by
    simpa only [antiHolCoeff_def] using hbd_g
  have hz1 : |‖z‖| < 1 := by rw [abs_norm]; exact mem_ball_zero_iff.mp hz
  have hlog : HasSum (fun n : ℕ ↦ 2 * M * (‖z‖ ^ (n + 1) / ((n + 1 : ℕ) : ℝ)))
      (-2 * M * Real.log (1 - ‖z‖)) := by
    have h1 := (hasSum_nat_add_iff' 1).mpr (Real.hasSum_pow_div_natCast hz1)
    simp only [Finset.sum_range_one, pow_zero, Nat.cast_zero, div_zero, sub_zero] at h1
    simpa [mul_neg, neg_mul] using h1.mul_left (2 * M)
  have hs_h' : Summable fun n : ℕ ↦ ((n + 2 : ℕ) : ℝ) * ‖holCoeff f (n + 2)‖ * ‖z‖ ^ (n + 1) :=
    hs_h.congr fun n ↦ by rw [holCoeff_def]
  have hs_g' : Summable fun n : ℕ ↦
      ((n + 2 : ℕ) : ℝ) * ‖antiHolCoeff f (n + 2)‖ * ‖z‖ ^ (n + 1) :=
    hs_g.congr fun n ↦ by rw [antiHolCoeff_def]
  have hsum_le :
      (∑' n : ℕ, ((n + 2 : ℕ) : ℝ) * ‖holCoeff f (n + 2)‖ * ‖z‖ ^ (n + 1)) +
        (∑' n : ℕ, ((n + 2 : ℕ) : ℝ) * ‖antiHolCoeff f (n + 2)‖ * ‖z‖ ^ (n + 1)) ≤
        -2 * M * Real.log (1 - ‖z‖) := by
    rw [← hs_h'.tsum_add hs_g', ← hlog.tsum_eq]
    refine (hs_h'.add hs_g').tsum_le_tsum (fun n ↦ ?_) hlog.summable
    have hn2 : ((n + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hcomb := hf.norm_holCoeff_add_norm_antiHolCoeff_le n
    calc ((n + 2 : ℕ) : ℝ) * ‖holCoeff f (n + 2)‖ * ‖z‖ ^ (n + 1) +
          ((n + 2 : ℕ) : ℝ) * ‖antiHolCoeff f (n + 2)‖ * ‖z‖ ^ (n + 1)
        = (((n + 2 : ℕ) : ℝ) * (‖holCoeff f (n + 2)‖ + ‖antiHolCoeff f (n + 2)‖)) *
            ‖z‖ ^ (n + 1) := by ring
      _ ≤ (((n + 2 : ℕ) : ℝ) * (2 * M / (((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ)))) *
            ‖z‖ ^ (n + 1) := by gcongr
      _ = 2 * M * (‖z‖ ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) := by field_simp [hn2, hn1]
  linarith

/-- Sharp derivative-difference lower bound for `f ∈ IsClassPH0 M`: for `z ∈ ball 0 1`,
`1 - 2 * M * Real.log (1 + ‖z‖) ≤ ‖deriv (holPart f) z‖ - ‖deriv (antiHolPart f) z‖`. -/
theorem IsClassPH0.le_norm_deriv_holPart_sub_norm_deriv_antiHolPart {M : ℝ} {f : ℂ → ℂ}
    (hf : IsClassPH0 M f) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    1 - 2 * M * Real.log (1 + ‖z‖) ≤ ‖deriv (holPart f) z‖ - ‖deriv (antiHolPart f) z‖ := by
  by_cases hg0 : deriv (antiHolPart f) z = 0
  · have hre := hf.le_re_deriv_holPart_add_mul hz (ε := 1) norm_one.le
    rw [hg0, mul_zero, add_zero] at hre
    rw [hg0, norm_zero, sub_zero]
    exact hre.trans (Complex.re_le_norm _)
  · let ε : ℂ := -((‖deriv (antiHolPart f) z‖ : ℂ) / deriv (antiHolPart f) z)
    have hε : ‖ε‖ = 1 := by
      rw [norm_neg, norm_div, Complex.norm_of_nonneg (norm_nonneg _),
        div_self (norm_ne_zero_iff.mpr hg0)]
    have hmul : ε * deriv (antiHolPart f) z = -((‖deriv (antiHolPart f) z‖ : ℝ) : ℂ) := by
      dsimp only [ε]; field_simp [hg0]
    have hre := hf.le_re_deriv_holPart_add_mul hz hε.le
    rw [hmul, Complex.add_re, Complex.neg_re, Complex.ofReal_re] at hre
    linarith [Complex.re_le_norm (deriv (holPart f) z)]

/-- Upper growth bound for `f ∈ IsClassPH0 M`: for every `z ∈ ball 0 1`,
`‖f z‖ ≤ ‖z‖ + 2 * M * (‖z‖ + (1 - ‖z‖) * Real.log (1 - ‖z‖))`. -/
theorem IsClassPH0.norm_apply_le {M : ℝ} {f : ℂ → ℂ} (hf : IsClassPH0 M f) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    ‖f z‖ ≤ ‖z‖ + 2 * M * (‖z‖ + (1 - ‖z‖) * Real.log (1 - ‖z‖)) := by
  have hf0 := hf.isClassH0
  have hfH := hf0.isClassH
  have hz_abs : |‖z‖| ≤ 1 := by rw [abs_norm]; exact (mem_ball_zero_iff.mp hz).le
  have hs_norm := hf.summable_norm_holCoeff_add_antiHolCoeff_mul_pow hz_abs
  have hs_h : Summable fun n : ℕ ↦ ‖holCoeff f (n + 2) * z ^ (n + 2)‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ by
      rw [norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (norm_nonneg _)) (by positivity))
      hs_norm
  have hs_g : Summable fun n : ℕ ↦ ‖antiHolCoeff f (n + 2) * z ^ (n + 2)‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ by
      rw [norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (norm_nonneg _)) (by positivity))
      hs_norm
  have hnorm_fz : ‖f z‖ ≤ ‖z‖ + ‖holPart f z - z‖ + ‖antiHolPart f z‖ := by
    rw [hfH.eq_holPart_add_conj_antiHolPart hz,
      show holPart f z + conj (antiHolPart f z) = z + (holPart f z - z) + conj (antiHolPart f z)
        by ring]
    calc ‖z + (holPart f z - z) + conj (antiHolPart f z)‖
        ≤ ‖z + (holPart f z - z)‖ + ‖conj (antiHolPart f z)‖ :=
          norm_add_le (z + (holPart f z - z)) (conj (antiHolPart f z))
      _ ≤ ‖z‖ + ‖holPart f z - z‖ + ‖antiHolPart f z‖ := by
          rw [Complex.norm_conj]
          have := norm_add_le z (holPart f z - z)
          linarith
  have hnorm_h : ‖holPart f z - z‖ ≤ ∑' n : ℕ, ‖holCoeff f (n + 2)‖ * ‖z‖ ^ (n + 2) := by
    rw [← (hf0.hasSum_holPart hz).tsum_eq]
    exact (norm_tsum_le_tsum_norm hs_h).trans_eq (tsum_congr fun n ↦ by rw [norm_mul, norm_pow])
  have hnorm_g : ‖antiHolPart f z‖ ≤ ∑' n : ℕ, ‖antiHolCoeff f (n + 2)‖ * ‖z‖ ^ (n + 2) := by
    rw [← (hf0.hasSum_antiHolPart hz).tsum_eq]
    exact (norm_tsum_le_tsum_norm hs_g).trans_eq (tsum_congr fun n ↦ by rw [norm_mul, norm_pow])
  have hs_h' : Summable fun n : ℕ ↦ ‖holCoeff f (n + 2)‖ * ‖z‖ ^ (n + 2) :=
    hs_h.congr fun n ↦ by rw [norm_mul, norm_pow]
  have hs_g' : Summable fun n : ℕ ↦ ‖antiHolCoeff f (n + 2)‖ * ‖z‖ ^ (n + 2) :=
    hs_g.congr fun n ↦ by rw [norm_mul, norm_pow]
  have hadd_tsum :
      (∑' n : ℕ, ‖holCoeff f (n + 2)‖ * ‖z‖ ^ (n + 2)) +
        (∑' n : ℕ, ‖antiHolCoeff f (n + 2)‖ * ‖z‖ ^ (n + 2)) =
        ∑' n : ℕ, (‖holCoeff f (n + 2)‖ + ‖antiHolCoeff f (n + 2)‖) * ‖z‖ ^ (n + 2) := by
    rw [← hs_h'.tsum_add hs_g']; exact tsum_congr fun n ↦ by ring
  have hmaj := hf.tsum_norm_holCoeff_add_antiHolCoeff_mul_pow_le (norm_nonneg z)
    (mem_ball_zero_iff.mp hz)
  linarith

private lemma segment_harmonic_integral_re_eq {h g : ℂ → ℂ}
    (hh : AnalyticOnNhd ℂ h (ball (0 : ℂ) 1)) (hg : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1))
    {z₁ z₂ : ℂ} (hz₁ : z₁ ∈ ball (0 : ℂ) 1) (hz₂ : z₂ ∈ ball (0 : ℂ) 1) (hne : z₁ ≠ z₂) :
    ‖conj (z₁ - z₂) / (‖z₁ - z₂‖ : ℂ)‖ = 1 ∧ ‖((z₁ - z₂) / (‖z₁ - z₂‖ : ℂ)) ^ 2‖ = 1 ∧
      ((conj (z₁ - z₂) / (‖z₁ - z₂‖ : ℂ)) * ((h z₁ + conj (g z₁)) - (h z₂ + conj (g z₂)))).re =
        ∫ t in (0 : ℝ)..1, ‖z₁ - z₂‖ * (deriv h (z₂ + (t : ℂ) * (z₁ - z₂)) +
          ((z₁ - z₂) / (‖z₁ - z₂‖ : ℂ)) ^ 2 * deriv g (z₂ + (t : ℂ) * (z₁ - z₂))).re := by
  let δ : ℂ := z₁ - z₂
  let α : ℂ := conj δ / (‖δ‖ : ℂ)
  let ε : ℂ := (δ / (‖δ‖ : ℂ)) ^ 2
  have hδ : δ ≠ 0 := sub_ne_zero.mpr hne
  have hδ_pos : 0 < ‖δ‖ := norm_pos_iff.mpr hδ
  have hδ_c : (‖δ‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hδ_pos.ne'
  have hα : ‖α‖ = 1 := by
    rw [norm_div, Complex.norm_conj, Complex.norm_of_nonneg hδ_pos.le, div_self hδ_pos.ne']
  have hε : ‖ε‖ = 1 := by
    rw [norm_pow, norm_div, Complex.norm_of_nonneg hδ_pos.le, div_self hδ_pos.ne', one_pow]
  refine ⟨hα, hε, ?_⟩
  let γ : ℝ → ℂ := fun t ↦ z₂ + (t : ℂ) * δ
  have hseg : MapsTo γ (Icc (0 : ℝ) 1) (ball (0 : ℂ) 1) := fun t ht ↦ by
    have hconv := convex_ball (0 : ℂ) 1 hz₂ hz₁ (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
    have hγeq : (1 - t) • z₂ + t • z₁ = γ t := by
      simp only [γ, δ, Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one]; ring
    rwa [hγeq] at hconv
  have hγ_cont : ContinuousOn γ (Icc (0 : ℝ) 1) := by fun_prop
  have hderiv_seg : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun u : ℝ ↦ h (γ u) + conj (g (γ u)))
        (deriv h (γ t) * δ + conj (deriv g (γ t) * δ)) t := fun t ht ↦ by
    rw [uIcc_of_le zero_le_one] at ht
    have hγt : HasDerivAt γ δ t := by
      simpa [γ] using (((hasDerivAt_id t).ofReal_comp).mul_const δ).const_add z₂
    have hdh : HasDerivAt (fun u : ℝ ↦ h (γ u)) (deriv h (γ t) * δ) t :=
      (((hh _ (hseg ht)).differentiableAt.hasDerivAt).scomp t hγt).congr_deriv
        (by rw [smul_eq_mul, mul_comm])
    have hdg : HasDerivAt (fun u : ℝ ↦ g (γ u)) (deriv g (γ t) * δ) t :=
      (((hg _ (hseg ht)).differentiableAt.hasDerivAt).scomp t hγt).congr_deriv
        (by rw [smul_eq_mul, mul_comm])
    exact hdh.add (Complex.conjCLE.hasFDerivAt.comp_hasDerivAt t hdg)
  have hcont_seg : ContinuousOn
      (fun t : ℝ ↦ deriv h (γ t) * δ + conj (deriv g (γ t) * δ)) (Icc (0 : ℝ) 1) :=
    ((hh.deriv.continuousOn.comp hγ_cont hseg).mul continuousOn_const).add
      (Complex.conjCLE.continuous.comp_continuousOn
        ((hg.deriv.continuousOn.comp hγ_cont hseg).mul continuousOn_const))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_seg
    (hcont_seg.intervalIntegrable_of_Icc (μ := volume) zero_le_one)
  have hγ0 : γ 0 = z₂ := by simp [γ]
  have hγ1 : γ 1 = z₁ := by simp [γ, δ]
  rw [hγ1, hγ0] at hftc
  have hint_α : α * ((h z₁ + conj (g z₁)) - (h z₂ + conj (g z₂))) =
      ∫ t in (0 : ℝ)..1, α * (deriv h (γ t) * δ + conj (deriv g (γ t) * δ)) := by
    rw [← hftc, ← intervalIntegral.integral_const_mul]
  have hre1 := congrArg Complex.re hint_α
  have hcont_α : ContinuousOn
      (fun t : ℝ ↦ α * (deriv h (γ t) * δ + conj (deriv g (γ t) * δ))) (Icc (0 : ℝ) 1) :=
    continuousOn_const.mul hcont_seg
  have hre2 := Complex.reCLM.intervalIntegral_comp_comm
    (hcont_α.intervalIntegrable_of_Icc (μ := volume) zero_le_one)
  simp only [Complex.reCLM_apply] at hre2
  rw [hre1, ← hre2]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  change (α * (deriv h (γ t) * δ + conj (deriv g (γ t) * δ))).re =
    ‖δ‖ * (deriv h (γ t) + ε * deriv g (γ t)).re
  have ha1 : α * (deriv h (γ t) * δ) = (‖δ‖ : ℂ) * deriv h (γ t) := by
    dsimp only [α]
    rw [show conj δ / (‖δ‖ : ℂ) * (deriv h (γ t) * δ) =
        ((conj δ * δ) / (‖δ‖ : ℂ)) * deriv h (γ t) by ring, Complex.conj_mul']
    field_simp [hδ_c]
  have ha2 : (α * conj (deriv g (γ t) * δ)).re = ((‖δ‖ : ℂ) * (ε * deriv g (γ t))).re := by
    rw [← Complex.conj_re (α * conj (deriv g (γ t) * δ)), map_mul, Complex.conj_conj]
    have hconjα : conj α = δ / (‖δ‖ : ℂ) := by simp [α, Complex.conj_ofReal]
    rw [hconjα]; congr 1; dsimp only [ε]; field_simp [hδ_c]
  rw [mul_add, Complex.add_re, ha1, ha2, ← Complex.add_re, ← mul_add, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

/-- Lower growth bound for `f ∈ IsClassPH0 M`: for every `z ∈ ball 0 1`,
`‖z‖ + 2 * M * (‖z‖ - (1 + ‖z‖) * Real.log (1 + ‖z‖)) ≤ ‖f z‖`. -/
theorem IsClassPH0.le_norm_apply {M : ℝ} {f : ℂ → ℂ} (hf : IsClassPH0 M f) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    ‖z‖ + 2 * M * (‖z‖ - (1 + ‖z‖) * Real.log (1 + ‖z‖)) ≤ ‖f z‖ := by
  have hfH := hf.isClassH0.isClassH
  by_cases hz0 : z = 0
  · subst hz0; simp [hfH.apply_zero]
  · have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    have hh := hfH.analyticOnNhd_holPart
    have hg := hfH.analyticOnNhd_antiHolPart
    obtain ⟨hα, hε, hre_int⟩ := segment_harmonic_integral_re_eq hh hg hz
      (mem_ball_self zero_lt_one) hz0
    simp only [sub_zero, hfH.holPart_zero, hfH.antiHolPart_zero, map_zero, add_zero, zero_add,
      ← hfH.eq_holPart_add_conj_antiHolPart hz] at hre_int hα hε
    let α : ℂ := conj z / (‖z‖ : ℂ)
    let ε : ℂ := (z / (‖z‖ : ℂ)) ^ 2
    have hmap : ContinuousOn (fun u : ℝ ↦ (u : ℂ) * z) (Icc (0 : ℝ) 1) := by fun_prop
    have hseg : MapsTo (fun u : ℝ ↦ (u : ℂ) * z) (Icc (0 : ℝ) 1) (ball (0 : ℂ) 1) :=
      fun _ hu ↦ ofReal_mul_mem_unitBall hz hu
    have hcont_rhs : ContinuousOn
        (fun u : ℝ ↦ ‖z‖ * (deriv (holPart f) ((u : ℂ) * z) +
          ε * deriv (antiHolPart f) ((u : ℂ) * z)).re) (Icc (0 : ℝ) 1) :=
      continuousOn_const.mul (Complex.continuous_re.comp_continuousOn
        ((hh.deriv.continuousOn.comp hmap hseg).add
          ((continuousOn_const (c := ε)).mul (hg.deriv.continuousOn.comp hmap hseg))))
    have hcont_lb : ContinuousOn (fun u : ℝ ↦ ‖z‖ * (1 - 2 * M * Real.log (1 + u * ‖z‖)))
        (Icc (0 : ℝ) 1) :=
      continuousOn_const.mul (continuousOn_const.sub (continuousOn_const.mul
        (ContinuousOn.log (continuousOn_const.add (continuousOn_id.mul continuousOn_const))
          fun u hu ↦ by have := hu.1; positivity)))
    have hpt : ∀ u ∈ Icc (0 : ℝ) 1,
        ‖z‖ * (1 - 2 * M * Real.log (1 + u * ‖z‖)) ≤
          ‖z‖ * (deriv (holPart f) ((u : ℂ) * z) + ε * deriv (antiHolPart f) ((u : ℂ) * z)).re :=
      fun u hu ↦ by
        have hre := hf.le_re_deriv_holPart_add_mul (ofReal_mul_mem_unitBall hz hu) hε.le
        rw [norm_mul, Complex.norm_of_nonneg hu.1] at hre
        exact mul_le_mul_of_nonneg_left hre hnorm_pos.le
    have hftc_lb := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u hu ↦ by
        rw [uIcc_of_le zero_le_one] at hu
        exact hasDerivAt_radial_growth_lower M ‖z‖ hu.1 hnorm_pos.le)
      (hcont_lb.intervalIntegrable_of_Icc (μ := volume) zero_le_one)
    simp only [one_mul, zero_mul, add_zero, Real.log_one, mul_zero, sub_zero] at hftc_lb
    have hmono := intervalIntegral.integral_mono_on zero_le_one
      (hcont_lb.intervalIntegrable_of_Icc (μ := volume) zero_le_one)
      (hcont_rhs.intervalIntegrable_of_Icc (μ := volume) zero_le_one) hpt
    dsimp only [ε] at hmono
    rw [hftc_lb, ← hre_int] at hmono
    have hre_norm : (α * f z).re ≤ ‖f z‖ :=
      (Complex.re_le_norm _).trans_eq (by rw [norm_mul, hα, one_mul])
    exact hmono.trans hre_norm

/-- Upper growth bound in series form for `f ∈ IsClassPH0 M` and `z ∈ ball 0 1`. -/
theorem IsClassPH0.norm_apply_le_tsum {M : ℝ} {f : ℂ → ℂ} (hf : IsClassPH0 M f) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    ‖f z‖ ≤ ‖z‖ + 2 * M * ∑' n : ℕ,
      ‖z‖ ^ (n + 2) / (((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ)) := by
  have hz1 : |‖z‖| < 1 := by rw [abs_norm]; exact mem_ball_zero_iff.mp hz
  rw [(hasSum_pow_div_mul_pred hz1).tsum_eq]
  exact hf.norm_apply_le hz

/-- Lower growth bound in series form for `f ∈ IsClassPH0 M` and `z ∈ ball 0 1`. -/
theorem IsClassPH0.tsum_le_norm_apply {M : ℝ} {f : ℂ → ℂ} (hf : IsClassPH0 M f) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    ‖z‖ + 2 * M * ∑' n : ℕ,
      (-1 : ℝ) ^ (n + 1) * ‖z‖ ^ (n + 2) / (((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ)) ≤
      ‖f z‖ := by
  have hz1 : |‖z‖| < 1 := by rw [abs_norm]; exact mem_ball_zero_iff.mp hz
  rw [(hasSum_alternating_pow_div_mul_pred hz1).tsum_eq]
  exact hf.le_norm_apply hz

/-- Real-axis modulus of `extremalHarmonic M` at `(r : ℂ)` (`0 ≤ r < 1`) attaining the upper
growth bound. -/
theorem norm_extremalHarmonic_ofReal_nonneg {M r : ℝ} (hM : 0 < M) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ‖extremalHarmonic M (r : ℂ)‖ = r + 2 * M * (r + (1 - r) * Real.log (1 - r)) := by
  have hr_abs : |r| < 1 := by rwa [abs_of_nonneg hr0]
  have hnonneg : 0 ≤ r + (1 - r) * Real.log (1 - r) := by
    rw [← (hasSum_pow_div_mul_pred hr_abs).tsum_eq]
    exact tsum_nonneg fun n ↦ by positivity
  rw [extremalHarmonic_ofReal hr_abs, Complex.norm_of_nonneg (by positivity)]

end GrowthAndDerivatives

/-! ### Univalence Radius and Boundary Distance Bound -/

section UnivalenceAndBoundaryDistance

/-- Critical univalence radius $r_u(M) = \min(1, e^{1/(2M)} - 1)$ on which every
`f ∈ IsClassPH0 M` is sense-preserving and injective. -/
noncomputable def critRadius (M : ℝ) : ℝ :=
  min 1 (Real.exp (1 / (2 * M)) - 1)

/-- Definitional formula for `critRadius`. -/
lemma critRadius_def (M : ℝ) : critRadius M = min 1 (Real.exp (1 / (2 * M)) - 1) := rfl

/-- Positivity `0 < critRadius M` for `0 < M`. -/
lemma critRadius_pos {M : ℝ} (hM : 0 < M) : 0 < critRadius M := by
  rw [critRadius_def, lt_min_iff]
  exact ⟨zero_lt_one, sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity))⟩

/-- Upper bound `critRadius M ≤ 1`. -/
lemma critRadius_le_one (M : ℝ) : critRadius M ≤ 1 := min_le_left _ _

private lemma log_four_eq : Real.log 4 = 2 * Real.log 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring

private lemma one_div_two_mul_lt_log_two {M : ℝ} (hM : 1 / Real.log 4 < M) :
    1 / (2 * M) < Real.log 2 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [log_four_eq] at hM
  have hMpos : 0 < M := (one_div_pos.mpr (by positivity)).trans hM
  have h1 : 1 < M * (2 * Real.log 2) := (div_lt_iff₀ (by positivity)).mp hM
  exact (div_lt_iff₀ (by positivity)).mpr (by linarith)

/-- When `0 < M ≤ 1 / Real.log 4`, `critRadius M = 1`. -/
lemma critRadius_eq_one_of_le {M : ℝ} (hM0 : 0 < M) (hM : M ≤ 1 / Real.log 4) :
    critRadius M = 1 := by
  rw [critRadius_def, min_eq_left_iff]
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hle : Real.log 2 ≤ 1 / (2 * M) := by
    rw [log_four_eq] at hM
    have h1 : M * (2 * Real.log 2) ≤ 1 := (le_div_iff₀ (by positivity)).mp hM
    rw [le_div_iff₀ (by positivity)]; linarith
  have hexp : 2 ≤ Real.exp (1 / (2 * M)) := by
    simpa [Real.exp_log two_pos] using Real.exp_le_exp.mpr hle
  linarith

private lemma one_sub_two_mul_log_pos_of_mem_ball_critRadius {M : ℝ} (hM : 0 < M) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) (critRadius M)) :
    0 < 1 - 2 * M * Real.log (1 + ‖z‖) := by
  have hz_lt : ‖z‖ < Real.exp (1 / (2 * M)) - 1 :=
    (mem_ball_zero_iff.mp hz).trans_le (min_le_right _ _)
  have h1z_pos : 0 < 1 + ‖z‖ := by positivity
  have hlog : Real.log (1 + ‖z‖) < 1 / (2 * M) :=
    (Real.log_lt_iff_lt_exp h1z_pos).mpr (by linarith)
  have hmul := mul_lt_mul_of_pos_left hlog (by positivity : 0 < 2 * M)
  rw [mul_div_cancel₀ _ (by positivity)] at hmul
  linarith

/-- Strict positivity of `Complex.complexJacobian f` on `ball 0 (critRadius M)` for
`f ∈ IsClassPH0 M`. -/
theorem IsClassPH0.complexJacobian_pos_of_mem_ball_critRadius {M : ℝ} {f : ℂ → ℂ}
    (hf : IsClassPH0 M f) {z : ℂ} (hz : z ∈ ball (0 : ℂ) (critRadius M)) :
    0 < Complex.complexJacobian f z := by
  have hz1 : z ∈ ball (0 : ℂ) 1 := ball_subset_ball (critRadius_le_one M) hz
  have hpos := one_sub_two_mul_log_pos_of_mem_ball_critRadius hf.pos hz
  have hdiff := hf.le_norm_deriv_holPart_sub_norm_deriv_antiHolPart hz1
  have hlt : ‖deriv (antiHolPart f) z‖ < ‖deriv (holPart f) z‖ := by linarith
  rw [hf.isClassH0.isClassH.complexJacobian_eq hz1, sub_pos]
  exact (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hlt

/-- Every `f ∈ IsClassPH0 M` is sense-preserving on `ball 0 (critRadius M)`. -/
theorem IsClassPH0.isSensePreservingOn_critRadius {M : ℝ} {f : ℂ → ℂ} (hf : IsClassPH0 M f) :
    Complex.IsSensePreservingOn f (ball (0 : ℂ) (critRadius M)) :=
  Complex.isSensePreservingOn_iff_complexJacobian_pos.mpr fun _ hz ↦
    hf.complexJacobian_pos_of_mem_ball_critRadius hz

/-- Univalence of `f ∈ IsClassPH0 M` on `ball 0 (critRadius M)`. -/
theorem IsClassPH0.injOn_critRadius {M : ℝ} {f : ℂ → ℂ} (hf : IsClassPH0 M f) :
    Set.InjOn f (ball (0 : ℂ) (critRadius M)) := by
  have hfH := hf.isClassH0.isClassH
  have hh := hfH.analyticOnNhd_holPart
  have hg := hfH.analyticOnNhd_antiHolPart
  intro z₁ hz₁ z₂ hz₂ heq
  by_contra hne
  have hz₁1 : z₁ ∈ ball (0 : ℂ) 1 := ball_subset_ball (critRadius_le_one M) hz₁
  have hz₂1 : z₂ ∈ ball (0 : ℂ) 1 := ball_subset_ball (critRadius_le_one M) hz₂
  obtain ⟨_, hε, hre_int⟩ := segment_harmonic_integral_re_eq hh hg hz₁1 hz₂1 hne
  rw [← hfH.eq_holPart_add_conj_antiHolPart hz₁1, ← hfH.eq_holPart_add_conj_antiHolPart hz₂1,
    heq, sub_self, mul_zero, Complex.zero_re] at hre_int
  let δ : ℂ := z₁ - z₂
  let ε : ℂ := (δ / (‖δ‖ : ℂ)) ^ 2
  let γ : ℝ → ℂ := fun t ↦ z₂ + (t : ℂ) * δ
  have hδ_pos : 0 < ‖δ‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hseg1 : MapsTo γ (Icc (0 : ℝ) 1) (ball (0 : ℂ) 1) := fun t ht ↦ by
    have hconv := convex_ball (0 : ℂ) 1 hz₂1 hz₁1 (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
    have hγeq : (1 - t) • z₂ + t • z₁ = γ t := by
      simp only [γ, δ, Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one]; ring
    rwa [hγeq] at hconv
  let r₀ : ℝ := max ‖z₁‖ ‖z₂‖
  have hr₀_nn : 0 ≤ r₀ := le_max_of_le_left (norm_nonneg z₁)
  have hr₀_mem : (r₀ : ℂ) ∈ ball (0 : ℂ) (critRadius M) := by
    rw [mem_ball_zero_iff, Complex.norm_of_nonneg hr₀_nn]
    exact max_lt (mem_ball_zero_iff.mp hz₁) (mem_ball_zero_iff.mp hz₂)
  let c : ℝ := 1 - 2 * M * Real.log (1 + r₀)
  have hc_pos : 0 < c := by
    have h := one_sub_two_mul_log_pos_of_mem_ball_critRadius hf.pos hr₀_mem
    rwa [Complex.norm_of_nonneg hr₀_nn] at h
  have hγ_cont : ContinuousOn γ (Icc (0 : ℝ) 1) := by fun_prop
  have hcont_rhs : ContinuousOn
      (fun t : ℝ ↦ ‖δ‖ * (deriv (holPart f) (γ t) + ε * deriv (antiHolPart f) (γ t)).re)
      (Icc (0 : ℝ) 1) :=
    continuousOn_const.mul (Complex.continuous_re.comp_continuousOn
      ((hh.deriv.continuousOn.comp hγ_cont hseg1).add
        ((continuousOn_const (c := ε)).mul (hg.deriv.continuousOn.comp hγ_cont hseg1))))
  have hmono := intervalIntegral.integral_mono_on zero_le_one
    intervalIntegrable_const (hcont_rhs.intervalIntegrable_of_Icc (μ := volume) zero_le_one)
    (fun t ht ↦ by
      have hγt_norm : ‖γ t‖ ≤ r₀ := by
        have hconv := convex_closedBall (0 : ℂ) r₀
          (mem_closedBall_zero_iff.mpr (le_max_right _ _))
          (mem_closedBall_zero_iff.mpr (le_max_left _ _))
          (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
        rw [mem_closedBall_zero_iff] at hconv
        have hγeq : (1 - t) • z₂ + t • z₁ = γ t := by
          simp only [γ, δ, Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one]; ring
        rwa [hγeq] at hconv
      have hlog : Real.log (1 + ‖γ t‖) ≤ Real.log (1 + r₀) :=
        Real.log_le_log (by positivity) (by linarith)
      have hre := hf.le_re_deriv_holPart_add_mul (hseg1 ht) hε.le
      have h2M : 2 * M * Real.log (1 + ‖γ t‖) ≤ 2 * M * Real.log (1 + r₀) :=
        mul_le_mul_of_nonneg_left hlog (by linarith [hf.pos])
      exact mul_le_mul_of_nonneg_left (show c ≤ _ by dsimp only [c]; exact by linarith)
        hδ_pos.le)
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul] at hmono
  dsimp only [δ, ε, γ] at hmono
  rw [← hre_int] at hmono
  linarith [mul_pos hδ_pos hc_pos]

/-- Uniform image bound `‖f z‖ ≤ 1 + 2 * M` on `Metric.ball (0 : ℂ) 1` for `f ∈ IsClassPH0 M`. -/
theorem IsClassPH0.norm_apply_le_one_add_two_mul {M : ℝ} {f : ℂ → ℂ} (hf : IsClassPH0 M f)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : ‖f z‖ ≤ 1 + 2 * M := by
  have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hlog : Real.log (1 - ‖z‖) ≤ 0 := Real.log_nonpos (by linarith) (by linarith [norm_nonneg z])
  have hterm : (1 - ‖z‖) * Real.log (1 - ‖z‖) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith) hlog
  have hbd := hf.norm_apply_le hz
  nlinarith [hf.pos]

/-- Nonemptiness of the image frontier `frontier (f '' Metric.ball (0 : ℂ) 1)` for
`f ∈ IsClassPH0 M`. -/
theorem IsClassPH0.nonempty_frontier_image {M : ℝ} {f : ℂ → ℂ} (hf : IsClassPH0 M f) :
    (frontier (f '' ball (0 : ℂ) 1)).Nonempty := by
  by_contra hne
  rw [not_nonempty_iff_eq_empty] at hne
  have hsub : closure (f '' ball (0 : ℂ) 1) ⊆ interior (f '' ball (0 : ℂ) 1) := by
    rwa [← Set.sdiff_eq_empty]
  have heq_cl : closure (f '' ball (0 : ℂ) 1) = f '' ball (0 : ℂ) 1 :=
    subset_antisymm (hsub.trans interior_subset) subset_closure
  have heq_int : interior (f '' ball (0 : ℂ) 1) = f '' ball (0 : ℂ) 1 :=
    subset_antisymm interior_subset (subset_closure.trans hsub)
  have hclopen : IsClopen (f '' ball (0 : ℂ) 1) :=
    ⟨heq_cl ▸ isClosed_closure, heq_int ▸ isOpen_interior⟩
  have huniv : f '' ball (0 : ℂ) 1 = Set.univ :=
    hclopen.eq_univ ⟨f 0, ⟨0, mem_ball_self zero_lt_one, rfl⟩⟩
  obtain ⟨z, hz, hfz⟩ := huniv.symm ▸ mem_univ ((2 + 2 * M : ℝ) : ℂ)
  have hbd := hf.norm_apply_le_one_add_two_mul hz
  rw [hfz, Complex.norm_of_nonneg (by linarith [hf.pos])] at hbd
  linarith

private lemma exp_sub_one_div_gt_boundary {M : ℝ} (hM : 1 / Real.log 4 < M) :
    1 + 2 * M * (1 - 2 * Real.log 2) <
      (Real.exp (1 / (2 * M)) - 1) +
        2 * M * ((Real.exp (1 / (2 * M)) - 1) -
          Real.exp (1 / (2 * M)) * (1 / (2 * M))) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hMpos : 0 < M := (one_div_pos.mpr (by rw [log_four_eq]; positivity)).trans hM
  set t : ℝ := 1 / (2 * M)
  have ht_pos : 0 < t := by positivity
  have ht_lt : t < Real.log 2 := one_div_two_mul_lt_log_two hM
  have hexp_shift := Real.add_one_lt_exp (sub_ne_zero.mpr ht_lt.ne)
  have hexp_t : Real.exp t = 2 * Real.exp (t - Real.log 2) := by
    rw [Real.exp_sub, Real.exp_log two_pos]; ring
  have hmul_lt : t + (1 - 2 * Real.log 2) < Real.exp t - 1 - t := by linarith
  have hLHS : t * (1 + 2 * M * (1 - 2 * Real.log 2)) = t + (1 - 2 * Real.log 2) := by
    dsimp only [t]; field_simp [hMpos.ne']
  have hRHS : t * ((Real.exp t - 1) + 2 * M * ((Real.exp t - 1) - Real.exp t * t)) =
      Real.exp t - 1 - t := by
    dsimp only [t]; field_simp [hMpos.ne']; ring
  exact lt_of_mul_lt_mul_left (by rw [hLHS, hRHS]; exact hmul_lt) ht_pos.le

/-- Sharp boundary distance lower bound for `f ∈ IsClassPH0 M`:
`1 + 2 * M * (1 - 2 * Real.log 2) ≤ Metric.infDist (f 0) (frontier (f '' Metric.ball (0 : ℂ) 1))`.
-/
theorem IsClassPH0.le_infDist_frontier {M : ℝ} {f : ℂ → ℂ} (hf : IsClassPH0 M f) :
    1 + 2 * M * (1 - 2 * Real.log 2) ≤ Metric.infDist (f 0) (frontier (f '' ball (0 : ℂ) 1)) := by
  set R : ℝ := 1 + 2 * M * (1 - 2 * Real.log 2)
  by_cases hR : R ≤ 0
  · exact hR.trans Metric.infDist_nonneg
  push Not at hR
  have hfH := hf.isClassH0.isClassH
  let φ : ℝ → ℝ := fun s ↦ s + 2 * M * (s - (1 + s) * Real.log (1 + s))
  have hcrit_pos : 0 < critRadius M := critRadius_pos hf.pos
  have hR_le_φ : R ≤ φ (critRadius M) := by
    by_cases hM : M ≤ 1 / Real.log 4
    · rw [critRadius_eq_one_of_le hf.pos hM]; dsimp only [φ, R]; norm_num
    · push Not at hM
      have hexp_lt : Real.exp (1 / (2 * M)) - 1 < 1 := by
        have h1 : Real.exp (1 / (2 * M)) < 2 := by
          simpa [Real.exp_log two_pos] using Real.exp_lt_exp.mpr (one_div_two_mul_lt_log_two hM)
        linarith
      rw [critRadius_def, min_eq_right hexp_lt.le]
      dsimp only [φ, R]
      rw [show 1 + (Real.exp (1 / (2 * M)) - 1) = Real.exp (1 / (2 * M)) by ring, Real.log_exp]
      exact (exp_sub_one_div_gt_boundary hM).le
  have hball_sub : ball (f 0) R ⊆ f '' ball (0 : ℂ) (critRadius M) := by
    intro w hw
    rw [hfH.apply_zero, mem_ball_zero_iff] at hw
    have hlt_φ : ‖w‖ < φ (critRadius M) := hw.trans_le hR_le_φ
    have hφ_cont : ContinuousAt φ (critRadius M) := by
      have hpos : 1 + critRadius M ≠ 0 := by linarith
      refine continuousAt_id.add (continuousAt_const.mul (continuousAt_id.sub
        ((continuousAt_const.add continuousAt_id).mul (continuousAt_id.const_add 1 |>.log hpos))))
    have hnear : ∀ᶠ s : ℝ in 𝓝[<] critRadius M, ‖w‖ < φ s :=
      (hφ_cont.tendsto.mono_left nhdsWithin_le_nhds).eventually (isOpen_Ioi.mem_nhds hlt_φ)
    have hpos_ev : ∀ᶠ s : ℝ in 𝓝[<] critRadius M, (0 : ℝ) < s :=
      Filter.Eventually.filter_mono nhdsWithin_le_nhds (Ioi_mem_nhds hcrit_pos)
    obtain ⟨s, hs_φ, hs_pos, hs_lt⟩ := (hnear.and (hpos_ev.and self_mem_nhdsWithin)).exists
    have hs_mem : s ∈ Ioo 0 (critRadius M) := ⟨hs_pos, hs_lt⟩
    have hsub_1 : closedBall (0 : ℂ) s ⊆ ball (0 : ℂ) 1 :=
      closedBall_subset_ball (hs_mem.2.trans_le (critRadius_le_one M))
    have hsub_crit : ball (0 : ℂ) s ⊆ ball (0 : ℂ) (critRadius M) := ball_subset_ball hs_mem.2.le
    have hball_s := Complex.ball_subset_image_ball_of_continuousOn_of_injOn hs_mem.1
      (hfH.continuousOn.mono hsub_1) (hf.injOn_critRadius.mono hsub_crit)
      fun z hz ↦ by
        have hz_norm : ‖z‖ = s := mem_sphere_zero_iff_norm.mp hz
        rw [hfH.apply_zero, sub_zero]
        simpa [φ, hz_norm] using hf.le_norm_apply (hsub_1 (sphere_subset_closedBall hz))
    exact image_mono hsub_crit (hball_s (by rwa [hfH.apply_zero, mem_ball_zero_iff]))
  have hopen_img : IsOpen (f '' ball (0 : ℂ) (critRadius M)) :=
    isOpen_ball.image_of_continuousOn_of_injOn (E := ℂ) (F := ℂ)
      (hfH.continuousOn.mono (ball_subset_ball (critRadius_le_one M))) hf.injOn_critRadius rfl
  have hinterior : ball (f 0) R ⊆ interior (f '' ball (0 : ℂ) 1) :=
    hball_sub.trans
      (interior_maximal (image_mono (ball_subset_ball (critRadius_le_one M))) hopen_img)
  refine (Metric.le_infDist hf.nonempty_frontier_image).mpr fun y hy ↦ ?_
  by_contra hlt
  push Not at hlt
  exact hy.2 (hinterior (by simpa [mem_ball, dist_comm] using hlt))

private lemma extremalHarmonic_conj {M : ℝ} {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    extremalHarmonic M (conj z) = conj (extremalHarmonic M z) := by
  have hslit : 1 - z ∈ Complex.slitPlane := by
    rw [mem_ball_zero_iff] at hz
    refine Or.inl ?_
    have hre := Complex.re_le_norm z
    simp only [Complex.sub_re, Complex.one_re]; linarith
  have harg : (1 - z).arg ≠ Real.pi := Complex.slitPlane_arg_ne_pi hslit
  rw [extremalHarmonic_def, extremalHarmonic_def, map_add, map_mul, map_mul, map_ofNat,
    Complex.conj_ofReal, map_add, map_mul, show (1 : ℂ) - conj z = conj (1 - z) by simp,
    Complex.log_conj _ harg, map_sub, map_one]

/-- Exact boundary distance equality for `extremalHarmonic M` when `0 < M ≤ 1 / Real.log 4`:
`Metric.infDist (extremalHarmonic M 0) (frontier (extremalHarmonic M '' ball 0 1)) =`
`1 + 2 * M * (1 - 2 * Real.log 2)`. -/
theorem infDist_frontier_extremalHarmonic {M : ℝ} (hM0 : 0 < M) (hM : M ≤ 1 / Real.log 4) :
    Metric.infDist (extremalHarmonic M 0) (frontier (extremalHarmonic M '' ball (0 : ℂ) 1)) =
      1 + 2 * M * (1 - 2 * Real.log 2) := by
  set R : ℝ := 1 + 2 * M * (1 - 2 * Real.log 2)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2_lt : Real.log 2 < 1 := by
    rw [Real.log_lt_iff_lt_exp two_pos]
    exact lt_trans (by norm_num) Real.exp_one_gt_d9
  have hM1 : M * (2 * Real.log 2) ≤ 1 := by
    rw [log_four_eq] at hM; exact (le_div_iff₀ (by positivity)).mp hM
  have h2M : 2 * M ≤ 1 / Real.log 2 := (le_div_iff₀ hlog2_pos).mpr (by linarith)
  have hR_pos : 0 < R := by
    have hneg : 1 - 2 * Real.log 2 < 0 := by
      have hexp : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have h1_lt : 1 < Real.log 4 := (Real.lt_log_iff_exp_lt (by norm_num)).mpr hexp
      linarith [log_four_eq]
    have h1 : (1 / Real.log 2) * (1 - 2 * Real.log 2) ≤ 2 * M * (1 - 2 * Real.log 2) :=
      mul_le_mul_of_nonpos_right h2M hneg.le
    have h2 : (1 / Real.log 2) * (1 - 2 * Real.log 2) = 1 / Real.log 2 - 2 := by
      field_simp [hlog2_pos.ne']
    have h3 : 1 < 1 / Real.log 2 := one_lt_one_div hlog2_pos hlog2_lt
    dsimp only [R]; linarith
  refine le_antisymm ?_ (isClassPH0_extremalHarmonic hM0).le_infDist_frontier
  let w₀ : ℂ := -(R : ℂ)
  have hw₀_dist : dist (extremalHarmonic M 0) w₀ = R := by
    rw [extremalHarmonic_zero, dist_zero_left, norm_neg, Complex.norm_of_nonneg hR_pos.le]
  rw [← hw₀_dist]
  refine Metric.infDist_le_dist_of_mem ⟨?_, ?_⟩
  · let φ : ℝ → ℝ := fun s ↦ s + 2 * M * (s - (1 + s) * Real.log (1 + s))
    have hlim_real : Tendsto (fun s : ℝ ↦ -(φ s : ℂ)) (𝓝[<] (1 : ℝ)) (𝓝 w₀) := by
      have hφ_cont : ContinuousAt φ 1 :=
        continuousAt_id.add (continuousAt_const.mul (continuousAt_id.sub
          ((continuousAt_const.add continuousAt_id).mul
            ((continuousAt_id.const_add 1).log (by norm_num)))))
      have hφ1 : φ 1 = R := by dsimp only [φ, R]; norm_num
      have hc : Tendsto (fun s : ℝ ↦ -(φ s : ℂ)) (𝓝[<] (1 : ℝ)) (𝓝 (-(φ 1 : ℂ))) :=
        (Complex.continuous_ofReal.continuousAt.comp hφ_cont).neg.tendsto.mono_left
          (nhdsWithin_le_nhds (s := Iio (1 : ℝ)))
      simpa [w₀, hφ1] using hc
    refine mem_closure_of_tendsto hlim_real ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with s hs
    have hs_abs : |-s| < 1 := by rw [abs_neg, abs_of_nonneg hs.1.le]; exact hs.2
    refine ⟨(-s : ℂ), ?_, ?_⟩
    · rw [mem_ball_zero_iff, norm_neg, Complex.norm_of_nonneg hs.1.le]; exact hs.2
    · rw [show (-s : ℂ) = ((-s : ℝ) : ℂ) by push_cast; rfl, extremalHarmonic_ofReal hs_abs,
        sub_neg_eq_add]
      simp only [φ]; push_cast; ring
  · intro hw₀_int
    obtain ⟨z, hz, hfz⟩ := interior_subset hw₀_int
    have hfz_conj : extremalHarmonic M (conj z) = extremalHarmonic M z := by
      rw [extremalHarmonic_conj hz, hfz]; simp [w₀, Complex.conj_ofReal]
    have hinj := (isClassPH0_extremalHarmonic hM0).injOn_critRadius
    rw [critRadius_eq_one_of_le hM0 hM] at hinj
    have hconj_z : conj z = z := hinj (by simpa [mem_ball_zero_iff] using hz) hz hfz_conj
    have him : z.im = 0 := by
      have h1 := congrArg Complex.im hconj_z; simp only [Complex.conj_im] at h1; linarith
    have hz_eq : z = (z.re : ℂ) := Complex.ext rfl (by simp [him])
    have hx_abs : |z.re| < 1 := by
      have hz1 := mem_ball_zero_iff.mp hz
      rwa [hz_eq, Complex.norm_real, Real.norm_eq_abs] at hz1
    rw [hz_eq, extremalHarmonic_ofReal hx_abs] at hfz
    have hre := congrArg Complex.re hfz
    simp only [Complex.ofReal_re, w₀, Complex.neg_re] at hre
    by_cases hx0 : 0 ≤ z.re
    · have hsum_nn : 0 ≤ z.re + (1 - z.re) * Real.log (1 - z.re) := by
        rw [← (hasSum_pow_div_mul_pred hx_abs).tsum_eq]; exact tsum_nonneg fun n ↦ by positivity
      linarith [mul_nonneg (by positivity : 0 ≤ 2 * M) hsum_nn]
    · push Not at hx0
      let t : ℝ := -z.re
      have ht0 : 0 < t := neg_pos.mpr hx0
      have ht1 : t < 1 := by linarith [(abs_lt.mp hx_abs).1]
      let φ : ℝ → ℝ := fun s ↦ s + 2 * M * (s - (1 + s) * Real.log (1 + s))
      have hφ_mono : StrictMonoOn φ (Icc (0 : ℝ) 1) := by
        refine strictMonoOn_of_deriv_pos (convex_Icc 0 1) ?_ fun s hs ↦ ?_
        · refine continuousOn_id.add (continuousOn_const.mul (continuousOn_id.sub
            ((continuousOn_const.add continuousOn_id).mul
              (ContinuousOn.log (continuousOn_const.add continuousOn_id) fun s hs ↦ by
                dsimp; linarith [hs.1]))))
        · rw [interior_Icc] at hs
          have hpos1 : 0 < 1 + s := by linarith [hs.1]
          have hderiv : HasDerivAt φ (1 - 2 * M * Real.log (1 + s)) s := by
            simpa [φ] using hasDerivAt_radial_growth_lower M 1 hs.1.le zero_le_one
          rw [hderiv.deriv]
          have hlog_lt : Real.log (1 + s) < Real.log 2 :=
            Real.log_lt_log hpos1 (by linarith [hs.2])
          nlinarith [mul_lt_mul_of_pos_left hlog_lt (by positivity : 0 < 2 * M),
            mul_le_mul_of_nonneg_right h2M hlog2_pos.le, inv_mul_cancel₀ hlog2_pos.ne']
      have hre' : -t + 2 * M * (-t + (1 + t) * Real.log (1 + t)) = -R := by
        simpa [t, sub_eq_add_neg] using hre
      have hφt_eq : φ t = R := by dsimp only [φ, R]; linarith
      have hlt_R : φ t < φ 1 := hφ_mono ⟨ht0.le, ht1.le⟩ ⟨zero_le_one, le_rfl⟩ ht1
      have hφ1 : φ 1 = R := by dsimp only [φ, R]; norm_num
      linarith

end UnivalenceAndBoundaryDistance

/-! ### Harmonic Subdisk Area Formula and Pointwise Jacobian Estimate -/

section HarmonicAreaAndJacobian

/-- The signed harmonic subdisk area functional
$S_f(r) = \int_{|z|<r} \big(|h'(z)|^2 - |g'(z)|^2\big)\,\mathrm{d}A(z) =
A_h(r) - A_g(r)$ for a normalized harmonic mapping `f = h + \bar g`. -/
noncomputable def harmonicSubdiskArea (f : ℂ → ℂ) (r : ℝ) : ℝ :=
  Complex.discSubdiskArea (holPart f) r - Complex.discSubdiskArea (antiHolPart f) r

/-- Definitional formula for `harmonicSubdiskArea`. -/
lemma harmonicSubdiskArea_def (f : ℂ → ℂ) (r : ℝ) :
    harmonicSubdiskArea f r =
      Complex.discSubdiskArea (holPart f) r - Complex.discSubdiskArea (antiHolPart f) r := rfl

private lemma det_fderiv_eq_complexJacobian (f : ℂ → ℂ) (z : ℂ) :
    (fderiv ℝ f z).det = Complex.complexJacobian f z := by
  change LinearMap.det ((fderiv ℝ f z : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) = Complex.complexJacobian f z
  rw [LinearMap.det_complex]
  simp only [ContinuousLinearMap.coe_coe,
    Complex.fderiv_apply_eq_planarWirtingerDeriv_add_planarWirtingerDerivBar,
    map_one, mul_one, Complex.conj_I, mul_neg]
  rw [Complex.complexJacobian_apply, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.neg_re, Complex.neg_im,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, add_zero]
  ring

private lemma volume_image_ball_eq_lintegral_complexJacobian {f : ℂ → ℂ} (hf : IsClassH f)
    {r : ℝ} (hr1 : r ≤ 1) (hinj : Set.InjOn f (ball (0 : ℂ) r))
    (hJ : ∀ z ∈ ball (0 : ℂ) r, 0 ≤ Complex.complexJacobian f z) :
    volume (f '' ball (0 : ℂ) r) =
      ∫⁻ z in ball (0 : ℂ) r, ENNReal.ofReal (Complex.complexJacobian f z) := by
  have hderiv : ∀ z ∈ ball (0 : ℂ) r, HasFDerivWithinAt f (fderiv ℝ f z) (ball (0 : ℂ) r) z :=
    fun z hz ↦ by
      have hz1 : z ∈ ball (0 : ℂ) 1 := ball_subset_ball hr1 hz
      have hdiff_sum : DifferentiableAt ℝ (fun w ↦ holPart f w + conj (antiHolPart f w)) z :=
        ((hf.differentiableOn_holPart.differentiableAt
          (isOpen_ball.mem_nhds hz1)).restrictScalars ℝ).add (Complex.conjCLE.differentiableAt.comp
          z ((hf.differentiableOn_antiHolPart.differentiableAt
            (isOpen_ball.mem_nhds hz1)).restrictScalars ℝ))
      have hev : f =ᶠ[𝓝 z] fun w ↦ holPart f w + conj (antiHolPart f w) :=
        eventually_of_mem (isOpen_ball.mem_nhds hz1) fun _ hw ↦
          hf.eq_holPart_add_conj_antiHolPart hw
      exact (hdiff_sum.congr_of_eventuallyEq hev).hasFDerivAt.hasFDerivWithinAt
  rw [← MeasureTheory.lintegral_abs_det_fderiv_eq_addHaar_image₀
    (μ := volume) isOpen_ball.measurableSet.nullMeasurableSet hderiv hinj]
  refine setLIntegral_congr_fun isOpen_ball.measurableSet fun z hz ↦ ?_
  rw [det_fderiv_eq_complexJacobian, abs_of_nonneg (hJ z hz)]

/-- Geometric area equality in terms of `Complex.complexJacobian`: for `f ∈ IsClassH`, `0 ≤ r ≤ 1`,
injective and sense-preserving (nonnegative Jacobian) on `ball 0 r`,
`∫ z in ball 0 r, Complex.complexJacobian f z = (volume (f '' ball 0 r)).toReal`. -/
theorem IsClassH.integral_complexJacobian_eq_toReal_volume_image {f : ℂ → ℂ} (hf : IsClassH f)
    {r : ℝ} (hr1 : r ≤ 1) (hinj : Set.InjOn f (ball (0 : ℂ) r))
    (hJ : ∀ z ∈ ball (0 : ℂ) r, 0 ≤ Complex.complexJacobian f z) :
    ∫ z in ball (0 : ℂ) r, Complex.complexJacobian f z = (volume (f '' ball (0 : ℂ) r)).toReal := by
  rw [volume_image_ball_eq_lintegral_complexJacobian hf hr1 hinj hJ,
    ← MeasureTheory.integral_eq_lintegral_of_nonneg_ae
      ((ae_restrict_mem isOpen_ball.measurableSet).mono hJ)
      (Complex.measurable_complexJacobian f).aestronglyMeasurable]

/-- Geometric area equality for `harmonicSubdiskArea` when both derivative squares are integrable
on `ball 0 r` (`0 ≤ r ≤ 1`). -/
theorem IsClassH.harmonicSubdiskArea_eq_toReal_volume_image_of_integrableOn {f : ℂ → ℂ}
    (hf : IsClassH f) {r : ℝ} (hr1 : r ≤ 1) (hinj : Set.InjOn f (ball (0 : ℂ) r))
    (hJ : ∀ z ∈ ball (0 : ℂ) r, 0 ≤ Complex.complexJacobian f z)
    (hh_int : IntegrableOn (fun z ↦ ‖deriv (holPart f) z‖ ^ 2) (ball (0 : ℂ) r))
    (hg_int : IntegrableOn (fun z ↦ ‖deriv (antiHolPart f) z‖ ^ 2) (ball (0 : ℂ) r)) :
    harmonicSubdiskArea f r = (volume (f '' ball (0 : ℂ) r)).toReal := by
  rw [← hf.integral_complexJacobian_eq_toReal_volume_image hr1 hinj hJ, harmonicSubdiskArea_def,
    Complex.discSubdiskArea_def, Complex.discSubdiskArea_def, ← integral_sub hh_int hg_int]
  exact setIntegral_congr_fun isOpen_ball.measurableSet fun z hz ↦
    (hf.complexJacobian_eq (ball_subset_ball hr1 hz)).symm

/-- Geometric area equality for `f ∈ IsClassH` and `0 ≤ r < 1`: if `f` is injective and has
nonnegative complex Jacobian on `ball 0 r`, then
`harmonicSubdiskArea f r = (MeasureTheory.volume (f '' ball 0 r)).toReal`. -/
theorem IsClassH.harmonicSubdiskArea_eq_toReal_volume_image {f : ℂ → ℂ} (hf : IsClassH f)
    {r : ℝ} (hr1 : r < 1) (hinj : Set.InjOn f (ball (0 : ℂ) r))
    (hJ : ∀ z ∈ ball (0 : ℂ) r, 0 ≤ Complex.complexJacobian f z) :
    harmonicSubdiskArea f r = (volume (f '' ball (0 : ℂ) r)).toReal :=
  hf.harmonicSubdiskArea_eq_toReal_volume_image_of_integrableOn hr1.le hinj hJ
    (Complex.integrableOn_norm_deriv_sq_ball hf.differentiableOn_holPart hr1)
    (Complex.integrableOn_norm_deriv_sq_ball hf.differentiableOn_antiHolPart hr1)

/-- Exact series formula for `harmonicSubdiskArea` (`0 ≤ r < 1`) for `f ∈ IsClassH0`. -/
theorem IsClassH0.harmonicSubdiskArea_div_pi_eq_tsum {f : ℂ → ℂ} (hf : IsClassH0 f) {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) :
    harmonicSubdiskArea f r / Real.pi =
      r ^ 2 + ∑' n : ℕ, ((n + 2 : ℕ) : ℝ) *
        (‖holCoeff f (n + 2)‖ ^ 2 - ‖antiHolCoeff f (n + 2)‖ ^ 2) * r ^ (2 * (n + 2)) := by
  have hfH := hf.isClassH
  have hr_abs : |r| < 1 := by rwa [abs_of_nonneg hr0]
  have hs_h_full := Complex.summable_mul_norm_taylorCoeffAtZero_succ_sq_mul_pow
    hfH.differentiableOn_holPart hr_abs
  have hs_g_full := Complex.summable_mul_norm_taylorCoeffAtZero_succ_sq_mul_pow
    hfH.differentiableOn_antiHolPart hr_abs
  have hh := Complex.discSubdiskArea_div_pi_eq_tsum_succ hfH.differentiableOn_holPart hr0 hr1
  have hg := Complex.discSubdiskArea_div_pi_eq_tsum_succ hfH.differentiableOn_antiHolPart hr0 hr1
  rw [hs_h_full.tsum_eq_zero_add] at hh; rw [hs_g_full.tsum_eq_zero_add] at hg
  simp only [Nat.cast_zero, zero_add, mul_one, ← holCoeff_def, ← antiHolCoeff_def,
    hfH.holCoeff_one, hf.antiHolCoeff_one, norm_one, one_pow, norm_zero, zero_pow two_ne_zero,
    mul_zero, zero_mul] at hh hg
  have hs_h : Summable fun n : ℕ ↦
      ((n + 2 : ℕ) : ℝ) * ‖holCoeff f (n + 2)‖ ^ 2 * r ^ (2 * (n + 2)) :=
    ((summable_nat_add_iff 1).mpr hs_h_full).congr fun n ↦ by push_cast [holCoeff_def]; ring
  have hs_g : Summable fun n : ℕ ↦
      ((n + 2 : ℕ) : ℝ) * ‖antiHolCoeff f (n + 2)‖ ^ 2 * r ^ (2 * (n + 2)) :=
    ((summable_nat_add_iff 1).mpr hs_g_full).congr fun n ↦ by push_cast [antiHolCoeff_def]; ring
  have hh' : Complex.discSubdiskArea (holPart f) r / Real.pi =
      r ^ 2 + ∑' n : ℕ, ((n + 2 : ℕ) : ℝ) * ‖holCoeff f (n + 2)‖ ^ 2 * r ^ (2 * (n + 2)) := by
    rw [hh, one_mul]; exact congrArg (r ^ 2 + ·) (tsum_congr fun n ↦ by push_cast; ring)
  have hg' : Complex.discSubdiskArea (antiHolPart f) r / Real.pi =
      ∑' n : ℕ, ((n + 2 : ℕ) : ℝ) * ‖antiHolCoeff f (n + 2)‖ ^ 2 * r ^ (2 * (n + 2)) := by
    rw [hg]; exact tsum_congr fun n ↦ by push_cast; ring
  rw [harmonicSubdiskArea_def, sub_div, hh', hg', add_sub_assoc, ← hs_h.tsum_sub hs_g]
  exact congrArg (r ^ 2 + ·) (tsum_congr fun n ↦ by ring)

/-- Exact series formula for `harmonicSubdiskArea` (`0 ≤ r < 1`) for `f ∈ IsClassPH0 M`. -/
theorem IsClassPH0.harmonicSubdiskArea_div_pi_eq_tsum {M : ℝ} {f : ℂ → ℂ} (hf : IsClassPH0 M f)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    harmonicSubdiskArea f r / Real.pi =
      r ^ 2 + ∑' n : ℕ, ((n + 2 : ℕ) : ℝ) *
        (‖holCoeff f (n + 2)‖ ^ 2 - ‖antiHolCoeff f (n + 2)‖ ^ 2) * r ^ (2 * (n + 2)) :=
  hf.isClassH0.harmonicSubdiskArea_div_pi_eq_tsum hr0 hr1

/-- Sharp upper bound on `harmonicSubdiskArea f r / Real.pi` for `f ∈ IsClassPH0 M` and
`0 ≤ r < 1`. -/
theorem IsClassPH0.harmonicSubdiskArea_div_pi_le {M : ℝ} {f : ℂ → ℂ} (hf : IsClassPH0 M f)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    harmonicSubdiskArea f r / Real.pi ≤
      r ^ 2 + 4 * M ^ 2 * (r ^ 2 * (TauCeti.Polylog.polylog 2 ((r ^ 2 : ℝ) : ℂ)).re -
        r ^ 2 - (1 - r ^ 2) * Real.log (1 - r ^ 2)) := by
  have hr_abs : |r| < 1 := by rwa [abs_of_nonneg hr0]
  have hfH := hf.isClassH0.isClassH
  have hs_h : Summable fun n : ℕ ↦
      ((n + 2 : ℕ) : ℝ) * ‖holCoeff f (n + 2)‖ ^ 2 * r ^ (2 * (n + 2)) :=
    ((summable_nat_add_iff 1).mpr (Complex.summable_mul_norm_taylorCoeffAtZero_succ_sq_mul_pow
      hfH.differentiableOn_holPart hr_abs)).congr fun n ↦ by push_cast [holCoeff_def]; ring
  have hs_g : Summable fun n : ℕ ↦
      ((n + 2 : ℕ) : ℝ) * ‖antiHolCoeff f (n + 2)‖ ^ 2 * r ^ (2 * (n + 2)) :=
    ((summable_nat_add_iff 1).mpr (Complex.summable_mul_norm_taylorCoeffAtZero_succ_sq_mul_pow
      hfH.differentiableOn_antiHolPart hr_abs)).congr fun n ↦ by push_cast [antiHolCoeff_def]; ring
  have hs_diff : Summable fun n : ℕ ↦ ((n + 2 : ℕ) : ℝ) *
      (‖holCoeff f (n + 2)‖ ^ 2 - ‖antiHolCoeff f (n + 2)‖ ^ 2) * r ^ (2 * (n + 2)) :=
    (hs_h.sub hs_g).congr fun n ↦ by ring
  have hmaj := (hasSum_area_series hr0 hr1).mul_left (4 * M ^ 2)
  rw [hf.harmonicSubdiskArea_div_pi_eq_tsum hr0 hr1, ← hmaj.tsum_eq]
  refine add_le_add_right (hs_diff.tsum_le_tsum (fun n ↦ ?_) hmaj.summable) _
  have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hn2 : ((n + 2 : ℕ) : ℝ) ≠ 0 := by positivity
  have hsq : ‖holCoeff f (n + 2)‖ ^ 2 - ‖antiHolCoeff f (n + 2)‖ ^ 2 ≤
      4 * M ^ 2 / (((n + 2 : ℕ) : ℝ) ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2) := by
    have hprod : (‖holCoeff f (n + 2)‖ + ‖antiHolCoeff f (n + 2)‖) *
        (‖holCoeff f (n + 2)‖ - ‖antiHolCoeff f (n + 2)‖) ≤
        (‖holCoeff f (n + 2)‖ + ‖antiHolCoeff f (n + 2)‖) *
          |‖holCoeff f (n + 2)‖ - ‖antiHolCoeff f (n + 2)‖| :=
      mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)
    have hmul := mul_le_mul (hf.norm_holCoeff_add_norm_antiHolCoeff_le n)
      (hf.abs_norm_holCoeff_sub_norm_antiHolCoeff_le n) (abs_nonneg _)
      (div_nonneg (by linarith [hf.pos]) (by positivity))
    linarith [show ‖holCoeff f (n + 2)‖ ^ 2 - ‖antiHolCoeff f (n + 2)‖ ^ 2 =
      (‖holCoeff f (n + 2)‖ + ‖antiHolCoeff f (n + 2)‖) *
        (‖holCoeff f (n + 2)‖ - ‖antiHolCoeff f (n + 2)‖) by ring,
      show (2 * M / (((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ))) *
        (2 * M / (((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ))) =
        4 * M ^ 2 / (((n + 2 : ℕ) : ℝ) ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2) by ring]
  calc ((n + 2 : ℕ) : ℝ) * (‖holCoeff f (n + 2)‖ ^ 2 - ‖antiHolCoeff f (n + 2)‖ ^ 2) *
        r ^ (2 * (n + 2))
      ≤ ((n + 2 : ℕ) : ℝ) * (4 * M ^ 2 / (((n + 2 : ℕ) : ℝ) ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2)) *
          r ^ (2 * (n + 2)) := by gcongr
    _ = 4 * M ^ 2 * (r ^ (2 * (n + 2)) / (((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) ^ 2)) := by
        field_simp [hn1, hn2]

private lemma integrableOn_norm_deriv_sq_unitBall_of_coeff_bound {u : ℂ → ℂ}
    (hu : AnalyticOnNhd ℂ u (ball (0 : ℂ) 1)) {M : ℝ}
    (hc : ∀ n : ℕ, ‖Complex.taylorCoeffAtZero u (n + 2)‖ ≤
      2 * M / (((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ))) :
    IntegrableOn (fun z ↦ ‖deriv u z‖ ^ 2) (ball (0 : ℂ) 1) := by
  have hs1 : Summable fun n : ℕ ↦ (1 : ℝ) / (((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) ^ 2) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
      hasSum_one_div_mul_pred.summable
    have hn1 : 1 ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
    rw [sq, ← mul_assoc]
    exact div_le_div_of_nonneg_left zero_le_one (by positivity)
      (le_mul_of_one_le_right (by positivity) hn1)
  let C : ℝ := Real.pi * (‖deriv u 0‖ ^ 2 + 4 * M ^ 2 *
    ∑' n : ℕ, (1 : ℝ) / (((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) ^ 2))
  let ρ : ℕ → ℝ := fun k ↦ 1 - 1 / ((k + 2 : ℕ) : ℝ)
  have hρ_mono : Monotone ρ := fun i j hij ↦ by dsimp only [ρ]; gcongr
  have hball_eq : ball (0 : ℂ) 1 = ⋃ k : ℕ, ball (0 : ℂ) (ρ k) := by
    ext z
    simp only [mem_iUnion, mem_ball_zero_iff]
    refine ⟨fun hz ↦ ?_, fun ⟨k, hk⟩ ↦ hk.trans (by
      dsimp only [ρ]; linarith [show (0 : ℝ) < 1 / ((k + 2 : ℕ) : ℝ) by positivity])⟩
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr hz)
    have hle : (1 : ℝ) / ((k + 1 + 2 : ℕ) : ℝ) ≤ 1 / ((k : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by push_cast; linarith)
    exact ⟨k + 1, by dsimp only [ρ]; linarith⟩
  have hlint_le : ∫⁻ z in ball (0 : ℂ) 1, ‖deriv u z‖ₑ ^ 2 ≤ ENNReal.ofReal C := by
    rw [hball_eq, MeasureTheory.setLIntegral_iUnion_of_directed
      (fun z ↦ ‖deriv u z‖ₑ ^ 2) (Monotone.directed_le fun _ _ h ↦ ball_subset_ball (hρ_mono h))]
    refine iSup_le fun k ↦ ?_
    have hρ0 : 0 ≤ ρ k := by
      have h1 : (1 : ℝ) / ((k + 2 : ℕ) : ℝ) ≤ 1 :=
        div_le_one_of_le₀ (by exact_mod_cast (by omega : 1 ≤ k + 2)) (by positivity)
      dsimp only [ρ]; linarith
    have hρ1 : ρ k < 1 := by
      dsimp only [ρ]; linarith [show (0 : ℝ) < 1 / ((k + 2 : ℕ) : ℝ) by positivity]
    have hl_eq : ∫⁻ z in ball (0 : ℂ) (ρ k), ‖deriv u z‖ₑ ^ 2 =
        ENNReal.ofReal (Complex.discSubdiskArea u (ρ k)) := by
      rw [Complex.discSubdiskArea_def, MeasureTheory.ofReal_integral_eq_lintegral_ofReal
        (Complex.integrableOn_norm_deriv_sq_ball hu.differentiableOn hρ1)
        (Eventually.of_forall fun _ ↦ sq_nonneg _)]
      refine setLIntegral_congr_fun isOpen_ball.measurableSet fun z _ ↦ ?_
      rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]
    rw [hl_eq]
    apply ENNReal.ofReal_le_ofReal
    have harea_k : Complex.discSubdiskArea u (ρ k) / Real.pi ≤
        ‖deriv u 0‖ ^ 2 + 4 * M ^ 2 *
          ∑' n : ℕ, (1 : ℝ) / (((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) ^ 2) := by
      have htsum := Complex.discSubdiskArea_div_pi_eq_tsum_succ hu.differentiableOn hρ0 hρ1
      have hs_full := Complex.summable_mul_norm_taylorCoeffAtZero_succ_sq_mul_pow
        hu.differentiableOn (by rwa [abs_of_nonneg hρ0])
      rw [hs_full.tsum_eq_zero_add] at htsum
      simp only [Nat.cast_zero, zero_add, one_mul, mul_one, Complex.taylorCoeffAtZero_one]
        at htsum
      have hs_tail : Summable fun n : ℕ ↦
          ((n + 2 : ℕ) : ℝ) * ‖Complex.taylorCoeffAtZero u (n + 2)‖ ^ 2 *
            (ρ k) ^ (2 * (n + 2)) :=
        ((summable_nat_add_iff 1).mpr hs_full).congr fun n ↦ by push_cast; ring
      have htail_eq :
          (∑' b : ℕ, ((b + 1 : ℕ) + 1 : ℝ) * ‖Complex.taylorCoeffAtZero u (b + 1 + 1)‖ ^ 2 *
            (ρ k) ^ (2 * (b + 1 + 1))) =
            ∑' n : ℕ, ((n + 2 : ℕ) : ℝ) * ‖Complex.taylorCoeffAtZero u (n + 2)‖ ^ 2 *
              (ρ k) ^ (2 * (n + 2)) :=
        tsum_congr fun n ↦ by push_cast; ring
      have htail_le :
          (∑' n : ℕ, ((n + 2 : ℕ) : ℝ) * ‖Complex.taylorCoeffAtZero u (n + 2)‖ ^ 2 *
            (ρ k) ^ (2 * (n + 2))) ≤
            4 * M ^ 2 * ∑' n : ℕ, (1 : ℝ) / (((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) ^ 2) := by
        rw [← tsum_mul_left]
        refine hs_tail.tsum_le_tsum (fun n ↦ ?_) (hs1.mul_left _)
        have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        have hn2 : ((n + 2 : ℕ) : ℝ) ≠ 0 := by positivity
        have hc2 : ‖Complex.taylorCoeffAtZero u (n + 2)‖ ^ 2 ≤
            4 * M ^ 2 / (((n + 2 : ℕ) : ℝ) ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2) := by
          simpa [mul_pow, div_pow, show (2 : ℝ) ^ 2 = 4 by norm_num] using
            pow_le_pow_left₀ (norm_nonneg _) (hc n) 2
        calc ((n + 2 : ℕ) : ℝ) * ‖Complex.taylorCoeffAtZero u (n + 2)‖ ^ 2 *
              (ρ k) ^ (2 * (n + 2))
            ≤ ((n + 2 : ℕ) : ℝ) *
                (4 * M ^ 2 / (((n + 2 : ℕ) : ℝ) ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2)) * 1 :=
              mul_le_mul (mul_le_mul_of_nonneg_left hc2 (by positivity))
                (pow_le_one₀ hρ0 hρ1.le) (by positivity) (by positivity)
          _ = 4 * M ^ 2 * ((1 : ℝ) / (((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) ^ 2)) := by
              field_simp [hn1, hn2]
      have hu0_le : ‖deriv u 0‖ ^ 2 * (ρ k) ^ 2 ≤ ‖deriv u 0‖ ^ 2 :=
        mul_le_of_le_one_right (sq_nonneg _) (by nlinarith)
      rw [htsum, htail_eq]; linarith
    have harea_k' := (div_le_iff₀ Real.pi_pos).mp harea_k
    linarith [show C = (‖deriv u 0‖ ^ 2 + 4 * M ^ 2 *
      ∑' n : ℕ, (1 : ℝ) / (((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) ^ 2)) * Real.pi by
        dsimp only [C]; ring]
  have hmeas : AEStronglyMeasurable (fun z ↦ ‖deriv u z‖ ^ 2)
      (volume.restrict (ball (0 : ℂ) 1)) := by
    refine ((Complex.measurable_planarWirtingerDeriv u).norm.pow_const
      2).aestronglyMeasurable.congr ?_
    filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with z hz
    rw [Complex.planarWirtingerDeriv_of_differentiableAt
      (hu.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hz))]
  refine ⟨hmeas, lt_of_le_of_lt (setLIntegral_congr_fun isOpen_ball.measurableSet fun z _ ↦ ?_).le
    (hlint_le.trans_lt ENNReal.ofReal_lt_top)⟩
  rw [Real.eNorm_of_nonneg (sq_nonneg _), ← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]

/-- Geometric area equality for `f ∈ IsClassPH0 M` valid on the full closed range `0 ≤ r ≤ 1`. -/
theorem IsClassPH0.harmonicSubdiskArea_eq_toReal_volume_image {M : ℝ} {f : ℂ → ℂ}
    (hf : IsClassPH0 M f) {r : ℝ} (hr1 : r ≤ 1) (hinj : Set.InjOn f (ball (0 : ℂ) r))
    (hJ : ∀ z ∈ ball (0 : ℂ) r, 0 ≤ Complex.complexJacobian f z) :
    harmonicSubdiskArea f r = (volume (f '' ball (0 : ℂ) r)).toReal := by
  have hfH := hf.isClassH0.isClassH
  have hh_int1 := integrableOn_norm_deriv_sq_unitBall_of_coeff_bound hfH.analyticOnNhd_holPart
    fun n ↦ by simpa [holCoeff_def] using hf.norm_holCoeff_le n
  have hg_int1 := integrableOn_norm_deriv_sq_unitBall_of_coeff_bound hfH.analyticOnNhd_antiHolPart
    fun n ↦ by simpa [antiHolCoeff_def] using hf.norm_antiHolCoeff_le n
  exact hfH.harmonicSubdiskArea_eq_toReal_volume_image_of_integrableOn hr1 hinj hJ
    (hh_int1.mono_set (ball_subset_ball hr1)) (hg_int1.mono_set (ball_subset_ball hr1))

/-- Exact harmonic subdisk area formula for `extremalHarmonic M` (`0 < M`, `0 ≤ r < 1`). -/
theorem harmonicSubdiskArea_extremalHarmonic_div_pi_eq {M r : ℝ} (hM : 0 < M)
    (hr0 : 0 ≤ r) (hr1 : r < 1) :
    harmonicSubdiskArea (extremalHarmonic M) r / Real.pi =
      r ^ 2 + 4 * M ^ 2 * (r ^ 2 * (TauCeti.Polylog.polylog 2 ((r ^ 2 : ℝ) : ℂ)).re -
        r ^ 2 - (1 - r ^ 2) * Real.log (1 - r ^ 2)) := by
  rw [(isClassPH0_extremalHarmonic hM).harmonicSubdiskArea_div_pi_eq_tsum hr0 hr1,
    ← (hasSum_area_series hr0 hr1).tsum_eq, ← tsum_mul_left]
  congr 1
  refine tsum_congr fun n ↦ ?_
  rw [holCoeff_extremalHarmonic hM n, antiHolCoeff_extremalHarmonic hM (n + 2), norm_zero,
    zero_pow two_ne_zero, sub_zero, norm_div,
    show (2 * M : ℂ) = ((2 * M : ℝ) : ℂ) by push_cast; rfl,
    Complex.norm_of_nonneg (by positivity), Complex.norm_mul, Complex.norm_natCast,
    Complex.norm_natCast]
  have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hn2 : ((n + 2 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp [hn1, hn2]; ring

/-- Pointwise Jacobian upper bound for `f ∈ IsClassPH0 M`: for `z ∈ ball 0 1` with
`‖z‖ ≤ r < 1`, `|Complex.complexJacobian f z| ≤ (1 - 2 * M * Real.log (1 - r)) ^ 2`. -/
theorem IsClassPH0.complexJacobian_le {M : ℝ} {f : ℂ → ℂ} (hf : IsClassPH0 M f)
    {z : ℂ} {r : ℝ} (hz : z ∈ ball (0 : ℂ) 1) (hzr : ‖z‖ ≤ r) (hr1 : r < 1) :
    |Complex.complexJacobian f z| ≤ (1 - 2 * M * Real.log (1 - r)) ^ 2 := by
  rw [hf.isClassH0.isClassH.complexJacobian_eq hz]
  set a : ℝ := ‖deriv (holPart f) z‖
  set b : ℝ := ‖deriv (antiHolPart f) z‖
  have hdiff : |a - b| ≤ a + b := by
    rw [abs_le]
    constructor <;> linarith [show 0 ≤ a from norm_nonneg _, show 0 ≤ b from norm_nonneg _]
  have hab_le : |a ^ 2 - b ^ 2| ≤ (a + b) ^ 2 := by
    rw [show a ^ 2 - b ^ 2 = (a - b) * (a + b) by ring, abs_mul,
      abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)), sq]
    exact mul_le_mul_of_nonneg_right hdiff (add_nonneg (norm_nonneg _) (norm_nonneg _))
  have hlog : Real.log (1 - r) ≤ Real.log (1 - ‖z‖) := Real.log_le_log (by linarith) (by linarith)
  have h2M := mul_le_mul_of_nonneg_left hlog (by linarith [hf.pos] : 0 ≤ 2 * M)
  have hderiv := hf.norm_deriv_holPart_add_norm_deriv_antiHolPart_le hz
  exact hab_le.trans (pow_le_pow_left₀ (add_nonneg (norm_nonneg _) (norm_nonneg _)) (by linarith) 2)

/-- Square-root Jacobian upper bound for `f ∈ IsClassPH0 M`: for `z ∈ ball 0 1` with
`‖z‖ ≤ r < 1`, `Real.sqrt |Complex.complexJacobian f z| ≤ 1 - 2 * M * Real.log (1 - r)`. -/
theorem IsClassPH0.sqrt_abs_complexJacobian_le {M : ℝ} {f : ℂ → ℂ} (hf : IsClassPH0 M f)
    {z : ℂ} {r : ℝ} (hz : z ∈ ball (0 : ℂ) 1) (hzr : ‖z‖ ≤ r) (hr1 : r < 1) :
    Real.sqrt |Complex.complexJacobian f z| ≤ 1 - 2 * M * Real.log (1 - r) := by
  have hr_nonneg : 0 ≤ r := (norm_nonneg z).trans hzr
  have hlog_nonpos : Real.log (1 - r) ≤ 0 := Real.log_nonpos (by linarith) (by linarith)
  have hM := hf.pos
  exact Real.sqrt_le_iff.mpr ⟨by nlinarith, hf.complexJacobian_le hz hzr hr1⟩

/-- Exact complex Jacobian of `extremalHarmonic M` at `(r : ℂ)` (`0 ≤ r < 1`). -/
theorem complexJacobian_extremalHarmonic_ofReal {M r : ℝ} (hM : 0 < M) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Complex.complexJacobian (extremalHarmonic M) (r : ℂ) = (1 - 2 * M * Real.log (1 - r)) ^ 2 := by
  have hz : (r : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_of_nonneg hr0]; exact hr1
  have hf := isClassPH0_extremalHarmonic hM
  have heq := hf.isClassH0.isClassH.eqOn_holPart_and_antiHolPart
    (analyticOnNhd_extremalHarmonic M) analyticOnNhd_const rfl (fun _ _ ↦ by simp)
  have hh_deriv : deriv (holPart (extremalHarmonic M)) (r : ℂ) =
      1 - (2 * M : ℂ) * Complex.log (1 - (r : ℂ)) := by
    rw [Filter.EventuallyEq.deriv_eq (eventually_of_mem (isOpen_ball.mem_nhds hz) heq.1),
      (hasDerivAt_extremalHarmonic M hz).deriv]
  have hg_deriv : deriv (antiHolPart (extremalHarmonic M)) (r : ℂ) = 0 := by
    rw [Filter.EventuallyEq.deriv_eq (eventually_of_mem (isOpen_ball.mem_nhds hz) heq.2)]; simp
  have h1r_pos : 0 < 1 - r := sub_pos.mpr hr1
  have hlog_nonpos : Real.log (1 - r) ≤ 0 := Real.log_nonpos h1r_pos.le (by linarith)
  rw [hf.isClassH0.isClassH.complexJacobian_eq hz, hh_deriv, hg_deriv, norm_zero,
    zero_pow two_ne_zero, sub_zero,
    show 1 - (r : ℂ) = ((1 - r : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_log h1r_pos.le,
    show 1 - (2 * M : ℂ) * (Real.log (1 - r) : ℂ) = ((1 - 2 * M * Real.log (1 - r) : ℝ) : ℂ)
      by push_cast; ring,
    Complex.norm_of_nonneg (by nlinarith)]

end HarmonicAreaAndJacobian

end Papers.arxiv_2104_04509
