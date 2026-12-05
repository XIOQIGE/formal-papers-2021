module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junaid Majeed Bhat, Gaëtan Cane, Cédric
   Bernardin, Abhishek Dhar, "Heat Transport in an Ordered Harmonic Chain in Presence of a
   Uniform Magnetic Field", arXiv:2106.12069, https://arxiv.org/abs/2106.12069, DOI:
   https://doi.org/10.1007/s10955-021-02848-5. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2106_12069.ChebyshevRecurrence
public import PaperLib.Analysis.SpecialFunctions.TrigonometricAveraging

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# Thermodynamic Limit of Transmission Integrals and In-Band Oscillations

Uniform in-band trigonometric rational domination and oscillatory averaging, convergence of
full-line and interval-averaged transmission coefficients to the thermodynamic limit, and
persistent pointwise oscillation inside a bulk dispersion band, under standard Lean axioms.

## Main declarations

- `im_fixedAlpha_mul_conj_fixedBeta`, `im_freeAlpha_mul_conj_freeBeta`,
  `fixed_inBand_integrand_le`, `free_inBand_integrand_le`, `tendsto_inBand_q_subinterval`,
  `tendsto_inBand_full`, `tendsto_inBand_fixed_q_integral`, `tendsto_inBand_free_q_integral`.
- `transmissionCoeff_eq_charDenom_all`, `integrable_transmissionCoeff`,
  `tendsto_integral_transmissionCoeff`, `tendsto_intervalIntegral_transmissionCoeff`,
  `not_tendsto_transmissionCoeff_in_band`.

## Source correspondence

`ordered_JStatPV7.tex` (`arXiv:2106.12069`, Section 4): `\eqref{eq:fund1}`, `\eqref{currth}`,
`\eqref{currthf}`,
in-band averaging, full-line and interval convergence, and persistent oscillation.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2106_12069

private lemma re_im_eq {z : ℂ} {r i : ℝ} (h : z = (r : ℂ) + (i : ℂ) * Complex.I) :
    z.re = r ∧ z.im = i := by rw [h]; simp
private lemma sgn_mul_abs (s : Bool) (x : ℝ) : |(if s then (1 : ℝ) else -1) * x| = |x| := by
  cases s <;> simp
private lemma sq_mul_norm_inv_sq_le {z : ℂ} {a c : ℝ} (hc : 0 < c) (ha : 0 < a)
    (hge : c * a ≤ ‖z‖) : a ^ 2 * ‖z‖⁻¹ ^ 2 ≤ 1 / c ^ 2 := by
  have hcn : 0 < ‖z‖ := lt_of_lt_of_le (mul_pos hc ha) hge
  have hnorm := pow_le_pow_left₀ (by positivity) hge 2
  rw [inv_pow, ← div_eq_mul_inv, div_le_div_iff₀ (sq_pos_of_pos hcn) (sq_pos_of_pos hc)]
  nlinarith [sq_pos_of_pos ha]
private lemma one_div_le_one_add_sq_inv {c ω₀ ω : ℝ} (hc : 0 < c) (hω : |ω| ≤ ω₀) :
    1 / c ≤ ((1 + ω₀ ^ 2) / c) * (1 + ω ^ 2)⁻¹ := by
  rw [← div_eq_mul_inv, div_le_div_iff₀ hc (by positivity), div_mul_cancel₀ _ hc.ne', one_mul]
  nlinarith [show ω ^ 2 ≤ ω₀ ^ 2 by rw [← sq_abs ω]; nlinarith [abs_nonneg ω]]
private lemma measurable_charDenom_inv_sq (C : MagneticChain) (s : Bool) (n : ℕ) :
    Measurable (fun ω : ℝ ↦ ω ^ 2 * ‖C.charDenom ω s n‖⁻¹ ^ 2) :=
  (continuous_pow 2).measurable.mul
    (((continuous_charDenom C s n).norm.measurable.inv).pow_const 2)

/-! ### 3. In-Band Uniform Domination and Trigonometric Rational Averaging -/

private noncomputable def bandAlpha (bc : ChainBoundary) (m k e γ B : ℝ) (s : Bool) (q : ℝ) : ℂ :=
  match bc with | .fixed => fixedAlpha m k e γ B s q | .free => freeAlpha m k e γ B s q
private noncomputable def bandBeta (bc : ChainBoundary) (m k e γ B : ℝ) (s : Bool) (q : ℝ) : ℂ :=
  match bc with | .fixed => fixedBeta m k e γ B s q | .free => freeBeta m k e γ B s q
private lemma continuous_bandAlphaBeta (bc : ChainBoundary) (m k e γ B : ℝ) (s : Bool) :
    Continuous (bandAlpha bc m k e γ B s) ∧ Continuous (bandBeta bc m k e γ B s) := by
  have hc := continuous_bandFreq m k e B s
  cases bc <;> refine ⟨?_, ?_⟩
  · change Continuous fun q ↦ fixedAlpha m k e γ B s q; simp_rw [fixedAlpha_def]; fun_prop
  · change Continuous fun q ↦ fixedBeta m k e γ B s q; simp_rw [fixedBeta_def]; fun_prop
  · change Continuous fun q ↦ freeAlpha m k e γ B s q; simp_rw [freeAlpha_def]; fun_prop
  · change Continuous fun q ↦ freeBeta m k e γ B s q; simp_rw [freeBeta_def]; fun_prop
private lemma uniform_charDenom_bandFreq (bc : ChainBoundary) {N : ℕ} (hN : 2 ≤ N)
    {m k : ℝ} (hm : 0 < m) (hk : 0 < k) (e γ B : ℝ) (s : Bool) {q : ℝ} (hsin : Real.sin q ≠ 0) :
    (MagneticChain.uniform N m k e γ B bc).charDenom (bandFreq m k e B s q) s N =
      (bandAlpha bc m k e γ B s q * Real.sin ((N : ℝ) * q) +
        bandBeta bc m k e γ B s q * Real.cos ((N : ℝ) * q)) / Real.sin q := by
  cases bc
  · exact uniform_fixed_charDenom_bandFreq (by omega) hm hk e γ B s hsin
  · exact uniform_free_charDenom_bandFreq hN hm hk e γ B s hsin
private lemma cos_lt_one_Ioo {q : ℝ} (hq : q ∈ Set.Ioo 0 Real.pi) : Real.cos q < 1 := by
  simpa [Real.cos_zero] using
    Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hq.1.le, hq.2.le⟩ hq.1
private lemma free_denom_eq {m k : ℝ} (hm : 0 < m) (hk : 0 < k) (e γ B : ℝ) (s : Bool) (q : ℝ) :
    bandFreq m k e B s q * (-(if s then (1 : ℝ) else -1) * e * B +
        (γ ^ 2 / k + m) * bandFreq m k e B s q) =
      γ ^ 2 * bandFreq m k e B s q ^ 2 / k + 2 * k * (1 - Real.cos q) := by
  linarith [bandFreq_quadratic hm hk.le e B s q, show (γ ^ 2 / k + m) * bandFreq m k e B s q ^ 2 =
    γ ^ 2 * bandFreq m k e B s q ^ 2 / k + m * bandFreq m k e B s q ^ 2 by ring]
private lemma im_mul_conj (a b : ℂ) :
    (a * starRingEnd ℂ b).im = a.im * b.re - a.re * b.im := by simp [Complex.mul_im]; ring
private lemma norm_sq_eq_re_im (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
private lemma fixedAB_re_im (m k e γ B : ℝ) (s : Bool) (q : ℝ) :
    (fixedAlpha m k e γ B s q).re = (k - γ ^ 2 * bandFreq m k e B s q ^ 2 / k) * Real.cos q ∧
      (fixedAlpha m k e γ B s q).im = 2 * γ * bandFreq m k e B s q ∧
      (fixedBeta m k e γ B s q).re = (k + γ ^ 2 * bandFreq m k e B s q ^ 2 / k) * Real.sin q ∧
      (fixedBeta m k e γ B s q).im = 0 := by
  rw [fixedAlpha_def, fixedBeta_def]; refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [-Complex.ofReal_cos, -Complex.ofReal_sin, ← Complex.ofReal_pow]
private lemma freeAB_re_im (m k e γ B : ℝ) (s : Bool) (q : ℝ) :
    (freeAlpha m k e γ B s q).re =
        2 * k * (Real.cos q - 1) - γ ^ 2 * bandFreq m k e B s q ^ 2 / k * Real.cos q ∧
      (freeAlpha m k e γ B s q).im = 2 * γ * bandFreq m k e B s q * (1 - Real.cos q) ∧
      (freeBeta m k e γ B s q).re = γ ^ 2 * bandFreq m k e B s q ^ 2 / k * Real.sin q ∧
      (freeBeta m k e γ B s q).im = 2 * γ * bandFreq m k e B s q * Real.sin q := by
  rw [freeAlpha_def, freeBeta_def]; refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [-Complex.ofReal_cos, -Complex.ofReal_sin, ← Complex.ofReal_pow]

/-- Imaginary part of `α^s(q) * conj(β^s(q))` for fixed boundary conditions. -/
theorem im_fixedAlpha_mul_conj_fixedBeta (m k e γ B : ℝ) (s : Bool) (q : ℝ) :
    (fixedAlpha m k e γ B s q * starRingEnd ℂ (fixedBeta m k e γ B s q)).im =
      2 * γ * bandFreq m k e B s q * (k + γ ^ 2 * bandFreq m k e B s q ^ 2 / k) * Real.sin q := by
  rcases fixedAB_re_im m k e γ B s q with ⟨h1, h2, h3, h4⟩; rw [im_mul_conj, h1, h2, h3, h4]; ring

/-- Imaginary part of `α^s(q) * conj(β^s(q))` for free boundary conditions. -/
theorem im_freeAlpha_mul_conj_freeBeta {m k : ℝ} (hm : 0 < m) (hk : 0 < k)
    (e γ B : ℝ) (s : Bool) (q : ℝ) :
    (freeAlpha m k e γ B s q * starRingEnd ℂ (freeBeta m k e γ B s q)).im =
      2 * γ * bandFreq m k e B s q ^ 2 * Real.sin q *
        (-(if s then (1 : ℝ) else -1) * e * B + (γ ^ 2 / k + m) * bandFreq m k e B s q) := by
  rcases freeAB_re_im m k e γ B s q with ⟨h1, h2, h3, h4⟩; rw [im_mul_conj, h1, h2, h3, h4]
  rw [show 2 * γ * bandFreq m k e B s q * (1 - Real.cos q) *
        (γ ^ 2 * bandFreq m k e B s q ^ 2 / k * Real.sin q) -
      (2 * k * (Real.cos q - 1) - γ ^ 2 * bandFreq m k e B s q ^ 2 / k * Real.cos q) *
        (2 * γ * bandFreq m k e B s q * Real.sin q) =
      2 * γ * bandFreq m k e B s q * Real.sin q *
        (γ ^ 2 * bandFreq m k e B s q ^ 2 / k + 2 * k * (1 - Real.cos q)) by ring,
    ← free_denom_eq hm hk e γ B s q]; ring

private lemma im_bandAlpha_mul_conj_bandBeta_pos (bc : ChainBoundary) {m k γ : ℝ} (hm : 0 < m)
    (hk : 0 < k) (hγ : 0 < γ) (e B : ℝ) (s : Bool) {q : ℝ} (hq : q ∈ Set.Ioo 0 Real.pi) :
    0 < (bandAlpha bc m k e γ B s q * starRingEnd ℂ (bandBeta bc m k e γ B s q)).im := by
  have hsin := Real.sin_pos_of_pos_of_lt_pi hq.1 hq.2
  have hω := bandFreq_pos hm hk e B s ⟨hq.1, hq.2.le⟩
  cases bc
  · change 0 < (fixedAlpha m k e γ B s q * starRingEnd ℂ (fixedBeta m k e γ B s q)).im
    rw [im_fixedAlpha_mul_conj_fixedBeta]; positivity
  · change 0 < (freeAlpha m k e γ B s q * starRingEnd ℂ (freeBeta m k e γ B s q)).im
    rw [im_freeAlpha_mul_conj_freeBeta hm hk]
    have h2k : 0 < 2 * k * (1 - Real.cos q) :=
      mul_pos (by positivity) (sub_pos.mpr (cos_lt_one_Ioo hq))
    have : 0 < -(if s then (1 : ℝ) else -1) * e * B + (γ ^ 2 / k + m) * bandFreq m k e B s q :=
      (mul_pos_iff_of_pos_left hω).mp <| by rw [free_denom_eq hm hk e γ B s q]; positivity
    positivity
private lemma inBand_from_bilinear {a b : ℂ} {γ ω sinq D : ℝ} (hγ : 0 < γ)
    (him : (a * starRingEnd ℂ b).im = 2 * γ * ω * sinq * D) (hω : 0 < ω) (hsin : 0 < sinq)
    (hD : 0 < D) (hsum : ‖a‖ ^ 2 + ‖b‖ ^ 2 ≤ 2 * D ^ 2) (θ : ℝ) :
    sinq ^ 2 * ω ^ 2 / ‖a * Real.sin θ + b * Real.cos θ‖ ^ 2 ≤ 1 / γ ^ 2 := by
  have hge := Complex.norm_sq_mul_sin_add_mul_cos_ge a b θ
  have him_pos : 0 < (a * starRingEnd ℂ b).im := by rw [him]; positivity
  have hden_pos : 0 < ‖a * Real.sin θ + b * Real.cos θ‖ ^ 2 := by
    by_contra hle0
    have h0 : ‖a * Real.sin θ + b * Real.cos θ‖ ^ 2 = 0 :=
      le_antisymm (not_lt.mp hle0) (sq_nonneg _)
    rw [h0, mul_zero] at hge; nlinarith [sq_pos_of_pos (abs_pos.mpr him_pos.ne')]
  rw [div_le_div_iff₀ hden_pos (sq_pos_of_pos hγ)]
  have h1 : 4 * γ ^ 2 * ω ^ 2 * sinq ^ 2 * D ^ 2 ≤
      (2 * D ^ 2) * ‖a * Real.sin θ + b * Real.cos θ‖ ^ 2 :=
    calc 4 * γ ^ 2 * ω ^ 2 * sinq ^ 2 * D ^ 2 = |(a * starRingEnd ℂ b).im| ^ 2 := by
          rw [him, sq_abs]; ring
      _ ≤ (‖a‖ ^ 2 + ‖b‖ ^ 2) * ‖a * Real.sin θ + b * Real.cos θ‖ ^ 2 := hge
      _ ≤ (2 * D ^ 2) * ‖a * Real.sin θ + b * Real.cos θ‖ ^ 2 := by gcongr
  have : 0 < 2 * D ^ 2 := by positivity
  nlinarith

/-- Uniform in-band upper bound `≤ 1 / γ ^ 2` for fixed boundary conditions on `(0, π)`. -/
theorem fixed_inBand_integrand_le {m k γ : ℝ} (hm : 0 < m) (hk : 0 < k) (hγ : 0 < γ)
    (e B : ℝ) (s : Bool) {q : ℝ} (hq : q ∈ Set.Ioo 0 Real.pi) (N : ℕ) :
    Real.sin q ^ 2 * bandFreq m k e B s q ^ 2 /
        ‖fixedAlpha m k e γ B s q * Real.sin ((N : ℝ) * q) +
          fixedBeta m k e γ B s q * Real.cos ((N : ℝ) * q)‖ ^ 2 ≤ 1 / γ ^ 2 := by
  set ω := bandFreq m k e B s q; set S := k + γ ^ 2 * ω ^ 2 / k
  have him : (fixedAlpha m k e γ B s q * starRingEnd ℂ (fixedBeta m k e γ B s q)).im =
      2 * γ * ω * Real.sin q * S := by rw [im_fixedAlpha_mul_conj_fixedBeta]; ring
  rcases fixedAB_re_im m k e γ B s q with ⟨ha1, ha2, hb1, hb2⟩
  have hle_sum : ‖fixedAlpha m k e γ B s q‖ ^ 2 + ‖fixedBeta m k e γ B s q‖ ^ 2 ≤ 2 * S ^ 2 := by
    rw [norm_sq_eq_re_im, norm_sq_eq_re_im, ha1, ha2, hb1, hb2]
    have hdiff : (k - γ ^ 2 * ω ^ 2 / k) ^ 2 = S ^ 2 - 4 * γ ^ 2 * ω ^ 2 := by
      dsimp [S]; field_simp [hk.ne']; ring
    have hsum : ((k - γ ^ 2 * ω ^ 2 / k) * Real.cos q) ^ 2 + (2 * γ * ω) ^ 2 +
        (((k + γ ^ 2 * ω ^ 2 / k) * Real.sin q) ^ 2 + 0 ^ 2) =
        S ^ 2 + 4 * γ ^ 2 * ω ^ 2 * Real.sin q ^ 2 := by
      have hsc := Real.cos_sq_add_sin_sq q; dsimp only [S] at hdiff ⊢
      linear_combination Real.cos q ^ 2 * hdiff +
        ((k + γ ^ 2 * ω ^ 2 / k) ^ 2 - 4 * γ ^ 2 * ω ^ 2) * hsc
    dsimp only [ω] at hsum; rw [hsum]
    nlinarith [sq_nonneg (k - γ ^ 2 * ω ^ 2 / k), Real.sin_sq_le_one q, sq_nonneg γ, sq_nonneg ω]
  exact inBand_from_bilinear hγ him (bandFreq_pos hm hk e B s ⟨hq.1, hq.2.le⟩)
    (Real.sin_pos_of_pos_of_lt_pi hq.1 hq.2) (by dsimp [S]; positivity) hle_sum ((N : ℝ) * q)

/-- Uniform in-band upper bound `≤ 1 / γ ^ 2` for free boundary conditions on `(0, π)`. -/
theorem free_inBand_integrand_le {m k γ : ℝ} (hm : 0 < m) (hk : 0 < k) (hγ : 0 < γ)
    (e B : ℝ) (s : Bool) {q : ℝ} (hq : q ∈ Set.Ioo 0 Real.pi) (N : ℕ) :
    Real.sin q ^ 2 * bandFreq m k e B s q ^ 2 /
        ‖freeAlpha m k e γ B s q * Real.sin ((N : ℝ) * q) +
          freeBeta m k e γ B s q * Real.cos ((N : ℝ) * q)‖ ^ 2 ≤ 1 / γ ^ 2 := by
  set ω := bandFreq m k e B s q; set X₀ := γ ^ 2 * ω ^ 2 / k; set Y := k * (1 - Real.cos q)
  have hω := bandFreq_pos hm hk e B s ⟨hq.1, hq.2.le⟩
  have hY : 0 < Y := mul_pos hk (sub_pos.mpr (cos_lt_one_Ioo hq))
  have him : (freeAlpha m k e γ B s q * starRingEnd ℂ (freeBeta m k e γ B s q)).im =
      2 * γ * ω * Real.sin q * (X₀ + 2 * Y) := by
    dsimp only [ω, X₀, Y]; rw [im_freeAlpha_mul_conj_freeBeta hm hk]
    have hd := free_denom_eq hm hk e γ B s q
    linear_combination (2 * γ * bandFreq m k e B s q * Real.sin q) * hd
  rcases freeAB_re_im m k e γ B s q with ⟨ha1, ha2, hb1, hb2⟩
  have hle_sum :
      ‖freeAlpha m k e γ B s q‖ ^ 2 + ‖freeBeta m k e γ B s q‖ ^ 2 ≤ 2 * (X₀ + 2 * Y) ^ 2 := by
    have hsum : ‖freeAlpha m k e γ B s q‖ ^ 2 + ‖freeBeta m k e γ B s q‖ ^ 2 =
        4 * Y ^ 2 + 4 * X₀ * Y * Real.cos q + X₀ ^ 2 + 8 * X₀ * Y := by
      rw [norm_sq_eq_re_im, norm_sq_eq_re_im, ha1, ha2, hb1, hb2]
      simp only [mul_pow, Real.sin_sq]; dsimp only [X₀, Y, ω]; field_simp [hk.ne']; ring
    rw [hsum]; have := Real.cos_le_one q; have hX : 0 ≤ X₀ := by dsimp [X₀]; positivity
    nlinarith [mul_nonneg hX hY.le, sq_nonneg (X₀ - 2 * Y)]
  exact inBand_from_bilinear hγ him hω (Real.sin_pos_of_pos_of_lt_pi hq.1 hq.2)
    (by dsimp [X₀]; positivity) hle_sum ((N : ℝ) * q)
private lemma inBand_charDenom_inv_sq_le (bc : ChainBoundary) {m k γ : ℝ} (hm : 0 < m)
    (hk : 0 < k) (hγ : 0 < γ) (e B : ℝ) (s : Bool) {N : ℕ} (hN : 2 ≤ N) {q : ℝ}
    (hq : q ∈ Set.Ioo 0 Real.pi) :
    bandFreq m k e B s q ^ 2 *
        ‖(MagneticChain.uniform N m k e γ B bc).charDenom (bandFreq m k e B s q) s N‖⁻¹ ^ 2 ≤
      1 / γ ^ 2 := by
  have hsin := Real.sin_pos_of_pos_of_lt_pi hq.1 hq.2
  rw [uniform_charDenom_bandFreq bc hN hm hk e γ B s hsin.ne', norm_div, Complex.norm_real,
    Real.norm_of_nonneg hsin.le, inv_div, div_pow, mul_div_assoc',
    mul_comm (bandFreq m k e B s q ^ 2)]
  cases bc
  · exact fixed_inBand_integrand_le hm hk hγ e B s hq N
  · exact free_inBand_integrand_le hm hk hγ e B s hq N
private noncomputable def bandDeriv (m k e B q : ℝ) : ℝ :=
  2 * k * Real.sin q / Real.sqrt ((e * B) ^ 2 + 8 * m * k * (1 - Real.cos q))
private lemma measurable_bandDeriv (m k e B : ℝ) : Measurable (bandDeriv m k e B) :=
  (continuous_const.mul Real.continuous_sin).measurable.div ((continuous_const.add
    (continuous_const.mul (continuous_const.sub Real.continuous_cos))).sqrt).measurable
private lemma bandFreq_deriv_bound {m k : ℝ} (hm : 0 < m) (hk : 0 < k) (e B : ℝ) {q : ℝ}
    (hq : q ∈ Set.Ioo 0 Real.pi) :
    0 ≤ bandDeriv m k e B q ∧ bandDeriv m k e B q ≤ Real.sqrt (k / m) := by
  have hsin := Real.sin_pos_of_pos_of_lt_pi hq.1 hq.2
  have hrad : 0 < (e * B) ^ 2 + 8 * m * k * (1 - Real.cos q) := by
    have : 0 < 8 * m * k * (1 - Real.cos q) :=
      mul_pos (by positivity) (sub_pos.mpr (cos_lt_one_Ioo hq))
    linarith [sq_nonneg (e * B)]
  refine ⟨by dsimp [bandDeriv]; positivity, ?_⟩
  rw [bandDeriv, ← Real.sqrt_sq (by positivity : 0 ≤ 2 * k * Real.sin q /
    Real.sqrt ((e * B) ^ 2 + 8 * m * k * (1 - Real.cos q)))]
  refine Real.sqrt_le_sqrt ?_; rw [div_pow, Real.sq_sqrt hrad.le, div_le_div_iff₀ hrad hm]
  have hsc : Real.sin q ^ 2 ≤ 2 * (1 - Real.cos q) := by
    rw [Real.sin_sq]; nlinarith [Real.cos_le_one q]
  nlinarith [mul_le_mul_of_nonneg_left hsc (mul_nonneg (sq_nonneg k) hm.le),
    mul_nonneg hk.le (sq_nonneg (e * B))]
private lemma inBand_G_integrand_eq (bc : ChainBoundary) {m k γ : ℝ} (hm : 0 < m) (hk : 0 < k)
    (hγ : 0 < γ) (e B : ℝ) (s : Bool) {q : ℝ} (hq : q ∈ Set.Ioo 0 Real.pi) :
    (Real.pi / γ ^ 2) * thermoBandTransmission m k e γ B bc s (bandFreq m k e B s q) =
      Real.sin q ^ 2 * bandFreq m k e B s q ^ 2 /
        |(bandAlpha bc m k e γ B s q * starRingEnd ℂ (bandBeta bc m k e γ B s q)).im| := by
  have hmem :
      bandFreq m k e B s q ∈ Set.Ioo (bandFreq m k e B s 0) (bandFreq m k e B s Real.pi) :=
    ⟨strictMonoOn_bandFreq hm hk e B s ⟨le_rfl, Real.pi_pos.le⟩ ⟨hq.1.le, hq.2.le⟩ hq.1,
      strictMonoOn_bandFreq hm hk e B s ⟨hq.1.le, hq.2.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ hq.2⟩
  have hsin := Real.sin_pos_of_pos_of_lt_pi hq.1 hq.2
  have hω := bandFreq_pos hm hk e B s ⟨hq.1, hq.2.le⟩
  have him := im_bandAlpha_mul_conj_bandBeta_pos bc hm hk hγ e B s hq
  rw [abs_of_pos him]; cases bc
  · change (Real.pi / γ ^ 2) * thermoBandTransmission m k e γ B .fixed s (bandFreq m k e B s q) =
        Real.sin q ^ 2 * bandFreq m k e B s q ^ 2 /
          (fixedAlpha m k e γ B s q * starRingEnd ℂ (fixedBeta m k e γ B s q)).im
    rw [thermoBandTransmission_fixed_of_mem hmem, sin_bandWavenumber_bandFreq hm hk e B s
      ⟨hq.1.le, hq.2.le⟩, im_fixedAlpha_mul_conj_fixedBeta]
    have : k + γ ^ 2 * bandFreq m k e B s q ^ 2 / k ≠ 0 := by positivity
    have : k ^ 2 + γ ^ 2 * bandFreq m k e B s q ^ 2 ≠ 0 := by positivity
    field_simp [Real.pi_ne_zero, hγ.ne', hk.ne', hω.ne', hsin.ne']
  · change (Real.pi / γ ^ 2) * thermoBandTransmission m k e γ B .free s (bandFreq m k e B s q) =
        Real.sin q ^ 2 * bandFreq m k e B s q ^ 2 /
          (freeAlpha m k e γ B s q * starRingEnd ℂ (freeBeta m k e γ B s q)).im
    rw [thermoBandTransmission_free_of_mem hmem, sin_bandWavenumber_bandFreq hm hk e B s
      ⟨hq.1.le, hq.2.le⟩, im_freeAlpha_mul_conj_freeBeta hm hk]
    have hden :
        -(if s then (1 : ℝ) else -1) * e * B + (γ ^ 2 / k + m) * bandFreq m k e B s q ≠ 0 := by
      intro hz; change 0 < (freeAlpha m k e γ B s q * starRingEnd ℂ (freeBeta m k e γ B s q)).im
        at him
      rw [im_freeAlpha_mul_conj_freeBeta hm hk, hz, mul_zero] at him; exact lt_irrefl 0 him
    field_simp [Real.pi_ne_zero, hγ.ne', hω.ne', hsin.ne']
private lemma thermoBandTransmission_q_limit_le {m k γ : ℝ} (hm : 0 < m) (hk : 0 < k)
    (hγ : 0 < γ) (e B : ℝ) (bc : ChainBoundary) (s : Bool) {q : ℝ} (hq : q ∈ Set.Ioo 0 Real.pi) :
    0 ≤ (Real.pi / γ ^ 2) * thermoBandTransmission m k e γ B bc s (bandFreq m k e B s q) ∧
      (Real.pi / γ ^ 2) * thermoBandTransmission m k e γ B bc s (bandFreq m k e B s q) ≤
        1 / γ ^ 2 := by
  rw [inBand_G_integrand_eq bc hm hk hγ e B s hq]
  have him := im_bandAlpha_mul_conj_bandBeta_pos bc hm hk hγ e B s hq
  refine ⟨by positivity, ?_⟩
  rw [abs_of_pos him, div_le_div_iff₀ him (sq_pos_of_pos hγ), one_mul]
  set ω := bandFreq m k e B s q
  have hsin := Real.sin_pos_of_pos_of_lt_pi hq.1 hq.2
  have hω := bandFreq_pos hm hk e B s ⟨hq.1, hq.2.le⟩
  cases bc
  · change _ ≤ (fixedAlpha m k e γ B s q * starRingEnd ℂ (fixedBeta m k e γ B s q)).im
    rw [im_fixedAlpha_mul_conj_fixedBeta]
    have h1 : 2 * γ * ω ≤ k + γ ^ 2 * ω ^ 2 / k := by
      have : 0 ≤ (k - γ * ω) ^ 2 / k := by positivity
      nlinarith [show (k - γ * ω) ^ 2 / k = k + γ ^ 2 * ω ^ 2 / k - 2 * γ * ω by
        field_simp [hk.ne']; ring]
    have hsin1 : Real.sin q ^ 2 ≤ 2 * Real.sin q := by nlinarith [Real.sin_le_one q]
    nlinarith [mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * γ * ω * Real.sin q),
      mul_nonneg (sq_nonneg ω) (sq_nonneg γ)]
  · set X₀ := γ ^ 2 * ω ^ 2 / k; set Y := k * (1 - Real.cos q)
    have h4 : (2 * γ * ω * Real.sin q) ^ 2 ≤ 8 * X₀ * Y := by
      rw [show (2 * γ * ω * Real.sin q) ^ 2 = 4 * γ ^ 2 * ω ^ 2 * Real.sin q ^ 2 by ring,
        show 8 * X₀ * Y = 4 * γ ^ 2 * ω ^ 2 * (2 * (1 - Real.cos q)) by
          dsimp [X₀, Y]; field_simp [hk.ne']; ring]
      gcongr; rw [Real.sin_sq]; nlinarith [Real.cos_le_one q]
    have hden2 : 2 * γ * ω * Real.sin q ≤ X₀ + 2 * Y := by
      nlinarith [sq_nonneg (X₀ - 2 * Y),
        show 0 ≤ X₀ + 2 * Y by dsimp [X₀, Y]; have := Real.cos_le_one q; positivity]
    change _ ≤ (freeAlpha m k e γ B s q * starRingEnd ℂ (freeBeta m k e γ B s q)).im
    rw [im_freeAlpha_mul_conj_freeBeta hm hk]
    have hDeq : ω * (-(if s then (1 : ℝ) else -1) * e * B + (γ ^ 2 / k + m) * ω) =
        X₀ + 2 * Y := by dsimp only [ω, X₀, Y]; rw [free_denom_eq hm hk e γ B s q]; ring
    have hle1 : Real.sin q ^ 2 * ω ^ 2 * γ ^ 2 ≤ (2 * γ * ω * Real.sin q) ^ 2 := by
      nlinarith [sq_nonneg (γ * ω * Real.sin q)]
    have hle2 := mul_le_mul_of_nonneg_left hden2 (by positivity : 0 ≤ 2 * γ * ω * Real.sin q)
    nlinarith [show 2 * γ * ω ^ 2 * Real.sin q *
        (-(if s then (1 : ℝ) else -1) * e * B + (γ ^ 2 / k + m) * ω) =
        2 * γ * ω * Real.sin q * (X₀ + 2 * Y) by
      linear_combination (2 * γ * Real.sin q * ω) * hDeq]
private lemma measurable_thermoBandTransmission (m k e γ B : ℝ) (bc : ChainBoundary) (s : Bool) :
    Measurable (thermoBandTransmission m k e γ B bc s) := by
  have hbw := (continuous_bandWavenumber m k e B s).measurable
  have hcongr : thermoBandTransmission m k e γ B bc s = fun ω ↦
      if ω ∈ Set.Ioo (bandFreq m k e B s 0) (bandFreq m k e B s Real.pi) then
        match bc with
        | .fixed => (γ / (2 * Real.pi)) *
            (k * ω * Real.sin (bandWavenumber m k e B s ω) / (k ^ 2 + γ ^ 2 * ω ^ 2))
        | .free => (γ / (2 * Real.pi)) * (Real.sin (bandWavenumber m k e B s ω) /
            (-(if s then (1 : ℝ) else -1) * e * B + (γ ^ 2 / k + m) * ω))
      else 0 := by ext ω; exact thermoBandTransmission_def m k e γ B bc s ω
  rw [hcongr]; refine Measurable.ite measurableSet_Ioo ?_ measurable_const
  cases bc <;> dsimp only
  · exact measurable_const.mul (((measurable_const.mul measurable_id).mul
      (Real.continuous_sin.measurable.comp hbw)).div
      (measurable_const.add (measurable_const.mul (measurable_id.pow_const 2))))
  · exact measurable_const.mul ((Real.continuous_sin.measurable.comp hbw).div
      (measurable_const.add (measurable_const.mul measurable_id)))
private lemma intervalIntegrable_of_Ioo_bound {q₁ q₂ C : ℝ} {φ : ℝ → ℝ} (hφm : Measurable φ)
    (hφbd : ∀ q ∈ Set.Ioo 0 Real.pi, 0 ≤ φ q ∧ φ q ≤ C) (hq₁ : 0 ≤ q₁) (hq₂ : q₂ ≤ Real.pi)
    {a b : ℝ} (ha : q₁ ≤ a) (hab : a ≤ b) (hb : b ≤ q₂) :
    IntervalIntegrable φ volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  refine Measure.integrableOn_of_bounded (M := C) measure_Ioc_lt_top.ne
    hφm.aestronglyMeasurable ?_
  rw [ae_restrict_iff' measurableSet_Ioc]
  filter_upwards [ae_iff.mpr (show volume {q : ℝ | ¬ q ≠ b} = 0 by simp)] with q hqb hqIoc
  have hbd := hφbd q ⟨hq₁.trans_lt (ha.trans_lt hqIoc.1),
    (lt_of_le_of_ne hqIoc.2 hqb).trans_le (hb.trans hq₂)⟩
  rw [Real.norm_of_nonneg hbd.1]; exact hbd.2

/-- Trigonometric averaging convergence on any subinterval `[q₁, q₂] ⊆ [0, π]`. -/
theorem tendsto_inBand_q_subinterval {m k γ : ℝ} (hm : 0 < m) (hk : 0 < k) (hγ : 0 < γ)
    (e B : ℝ) (bc : ChainBoundary) (s : Bool) {q₁ q₂ : ℝ} (hq₁ : 0 ≤ q₁) (hq₁₂ : q₁ ≤ q₂)
    (hq₂ : q₂ ≤ Real.pi) :
    Tendsto (fun N : ℕ ↦
        ∫ ω in (bandFreq m k e B s q₁)..(bandFreq m k e B s q₂),
          ω ^ 2 * ‖(MagneticChain.uniform N m k e γ B bc).charDenom ω s N‖⁻¹ ^ 2)
      atTop (𝓝 ((Real.pi / γ ^ 2) *
        ∫ ω in (bandFreq m k e B s q₁)..(bandFreq m k e B s q₂),
          thermoBandTransmission m k e γ B bc s ω)) := by
  rcases hq₁₂.eq_or_lt with rfl | hlt; · simp [intervalIntegral.integral_same]
  let ω₀ := bandFreq m k e B s; let derivω := bandDeriv m k e B
  let F : ℕ → ℝ → ℝ := fun N q ↦
    ω₀ q ^ 2 * ‖(MagneticChain.uniform N m k e γ B bc).charDenom (ω₀ q) s N‖⁻¹ ^ 2 * derivω q
  let G : ℝ → ℝ :=
    fun q ↦ (Real.pi / γ ^ 2) * thermoBandTransmission m k e γ B bc s (ω₀ q) * derivω q
  have hqIoo : ∀ {q}, q ∈ Set.uIoo q₁ q₂ → q ∈ Set.Ioo 0 Real.pi := fun hq ↦ by
    rw [Set.uIoo_of_le hlt.le] at hq; exact ⟨hq₁.trans_lt hq.1, hq.2.trans_le hq₂⟩
  have hcov : ∀ φ : ℝ → ℝ, ∫ ω in (ω₀ q₁)..(ω₀ q₂), φ ω = ∫ q in q₁..q₂, φ (ω₀ q) * derivω q :=
    fun φ ↦ (intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
      (continuous_bandFreq m k e B s).continuousOn
      (fun _ h ↦ hasDerivAt_bandFreq hm hk e B s (hqIoo h))
      (fun _ h ↦ (bandFreq_deriv_bound hm hk e B (hqIoo h)).1)).symm
  change Tendsto (fun N : ℕ ↦ ∫ ω in (ω₀ q₁)..(ω₀ q₂),
      ω ^ 2 * ‖(MagneticChain.uniform N m k e γ B bc).charDenom ω s N‖⁻¹ ^ 2)
    atTop (𝓝 ((Real.pi / γ ^ 2) *
      ∫ ω in (ω₀ q₁)..(ω₀ q₂), thermoBandTransmission m k e γ B bc s ω))
  simp_rw [fun N ↦
    hcov (fun ω ↦ ω ^ 2 * ‖(MagneticChain.uniform N m k e γ B bc).charDenom ω s N‖⁻¹ ^ 2)]
  rw [← intervalIntegral.integral_const_mul, hcov]
  set C_bd : ℝ := Real.sqrt (k / m) / γ ^ 2
  have hF_bd : ∀ N ≥ 2, ∀ q ∈ Set.Ioo 0 Real.pi, 0 ≤ F N q ∧ F N q ≤ C_bd := fun N hN q hq ↦
    ⟨mul_nonneg (by positivity) (bandFreq_deriv_bound hm hk e B hq).1,
      (mul_le_mul (inBand_charDenom_inv_sq_le bc hm hk hγ e B s hN hq)
        (bandFreq_deriv_bound hm hk e B hq).2 (bandFreq_deriv_bound hm hk e B hq).1
        (by positivity)).trans (by dsimp [C_bd]; rw [one_div_mul_eq_div])⟩
  have hG_bd : ∀ q ∈ Set.Ioo 0 Real.pi, 0 ≤ G q ∧ G q ≤ C_bd := fun q hq ↦
    ⟨mul_nonneg (thermoBandTransmission_q_limit_le hm hk hγ e B bc s hq).1
        (bandFreq_deriv_bound hm hk e B hq).1,
      (mul_le_mul (thermoBandTransmission_q_limit_le hm hk hγ e B bc s hq).2
        (bandFreq_deriv_bound hm hk e B hq).2 (bandFreq_deriv_bound hm hk e B hq).1
        (by positivity)).trans (by dsimp [C_bd]; rw [one_div_mul_eq_div])⟩
  have hIntF : ∀ N, 2 ≤ N → ∀ {a b}, q₁ ≤ a → a ≤ b → b ≤ q₂ →
      IntervalIntegrable (F N) volume a b := fun N hN {a b} ha hab hb ↦
    intervalIntegrable_of_Ioo_bound
      (((measurable_charDenom_inv_sq (MagneticChain.uniform N m k e γ B bc) s N).comp
        (continuous_bandFreq m k e B s).measurable).mul (measurable_bandDeriv m k e B))
      (hF_bd N hN) hq₁ hq₂ ha hab hb
  have hIntG : ∀ {a b}, q₁ ≤ a → a ≤ b → b ≤ q₂ → IntervalIntegrable G volume a b :=
    fun {a b} ha hab hb ↦ intervalIntegrable_of_Ioo_bound
      ((measurable_const.mul ((measurable_thermoBandTransmission m k e γ B bc s).comp
        (continuous_bandFreq m k e B s).measurable)).mul (measurable_bandDeriv m k e B))
      hG_bd hq₁ hq₂ ha hab hb
  rw [Metric.tendsto_atTop]; intro ε hε
  set δ : ℝ := min ((q₂ - q₁) / 3) (ε / (8 * (C_bd + 1)))
  have hδpos : 0 < δ := lt_min (by linarith) (by positivity)
  set u' : ℝ := q₁ + δ; set v' : ℝ := q₂ - δ
  have hu'v' : u' ≤ v' := by have : δ ≤ (q₂ - q₁) / 3 := min_le_left _ _; dsimp [u', v']; linarith
  have hsubIoo : Set.Icc u' v' ⊆ Set.Ioo 0 Real.pi :=
    fun q hq ↦ ⟨by linarith [hq.1], by linarith [hq.2]⟩
  let hfun : ℝ → ℝ := fun q ↦ derivω q * Real.sin q ^ 2 * ω₀ q ^ 2
  have hF_mid : ∀ N ≥ 2, ∫ q in u'..v', F N q = ∫ q in u'..v', hfun q /
        ‖bandAlpha bc m k e γ B s q * Real.sin ((N : ℝ) * q) +
          bandBeta bc m k e γ B s q * Real.cos ((N : ℝ) * q)‖ ^ 2 := fun N hN ↦
    intervalIntegral.integral_congr_Ioo_of_le hu'v' fun q hq ↦ by
      have hq' := hsubIoo ⟨hq.1.le, hq.2.le⟩
      have hsin := Real.sin_pos_of_pos_of_lt_pi hq'.1 hq'.2
      dsimp only [F, hfun]; rw [uniform_charDenom_bandFreq bc hN hm hk e γ B s hsin.ne', norm_div,
        Complex.norm_real, Real.norm_of_nonneg hsin.le, inv_div, div_pow]; ring
  have hG_mid : ∫ q in u'..v', G q = ∫ q in u'..v', hfun q /
        |(bandAlpha bc m k e γ B s q * starRingEnd ℂ (bandBeta bc m k e γ B s q)).im| :=
    intervalIntegral.integral_congr_Ioo_of_le hu'v' fun q hq ↦ by
      dsimp only [G, hfun, ω₀]
      rw [inBand_G_integrand_eq bc hm hk hγ e B s (hsubIoo ⟨hq.1.le, hq.2.le⟩)]; ring
  have hderiv_cont : ContinuousOn derivω (Set.Icc u' v') := ContinuousOn.div
    (continuous_const.mul Real.continuous_sin).continuousOn
    ((continuous_const.add
      (continuous_const.mul (continuous_const.sub Real.continuous_cos))).sqrt).continuousOn
    fun q hq ↦ (Real.sqrt_pos.mpr (by
      have : 0 < 8 * m * k * (1 - Real.cos q) :=
        mul_pos (by positivity) (sub_pos.mpr (cos_lt_one_Ioo (hsubIoo hq)))
      linarith [sq_nonneg (e * B)])).ne'
  have hmid := Complex.tendsto_integral_div_norm_sq_sin_cos hu'v'
    (continuous_bandAlphaBeta bc m k e γ B s).1.continuousOn
    (continuous_bandAlphaBeta bc m k e γ B s).2.continuousOn
    ((hderiv_cont.mul (Real.continuous_sin.pow 2).continuousOn).mul
      ((continuous_bandFreq m k e B s).pow 2).continuousOn)
    (fun q hq ↦ (im_bandAlpha_mul_conj_bandBeta_pos bc hm hk hγ e B s (hsubIoo hq)).ne')
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hmid (ε / 2) (by positivity)
  refine ⟨max 2 N₀, fun N hN ↦ ?_⟩; have hN2 : 2 ≤ N := le_trans (le_max_left _ _) hN
  have htail : ∀ a b : ℝ, q₁ ≤ a → a ≤ b → b ≤ q₂ → b - a = δ →
      |(∫ q in a..b, F N q) - ∫ q in a..b, G q| ≤ ε / 8 := fun a b ha hab hb hlen ↦ by
    rw [← intervalIntegral.integral_sub (hIntF N hN2 ha hab hb) (hIntG ha hab hb),
      ← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const_ae (C := C_bd) ?_).trans ?_
    · filter_upwards [ae_iff.mpr (show volume {q : ℝ | ¬ q ≠ b} = 0 by simp)] with q hqb hq
      rw [Set.uIoc_of_le hab] at hq
      have hqI : q ∈ Set.Ioo 0 Real.pi := ⟨lt_of_le_of_lt (hq₁.trans ha) hq.1,
        lt_of_lt_of_le (lt_of_le_of_ne hq.2 hqb) (hb.trans hq₂)⟩
      rw [Real.norm_eq_abs, abs_le]; exact ⟨by linarith [hF_bd N hN2 q hqI, hG_bd q hqI],
        by linarith [hF_bd N hN2 q hqI, hG_bd q hqI]⟩
    · rw [abs_of_nonneg (sub_nonneg.mpr hab), hlen]
      exact (mul_le_mul (by linarith : C_bd ≤ C_bd + 1) (min_le_right _ _) hδpos.le
        (by positivity)).trans_eq (by field_simp [(by positivity : C_bd + 1 ≠ 0)])
  have hsplit : ∀ φ : ℝ → ℝ, (∀ a b, q₁ ≤ a → a ≤ b → b ≤ q₂ → IntervalIntegrable φ volume a b) →
      ∫ q in q₁..q₂, φ q = (∫ q in q₁..u', φ q) + (∫ q in u'..v', φ q) + ∫ q in v'..q₂, φ q :=
    fun φ hφ ↦ by
      rw [intervalIntegral.integral_add_adjacent_intervals
          (hφ q₁ u' le_rfl (by linarith) (by linarith))
          (hφ u' v' (by linarith) hu'v' (by linarith)),
        intervalIntegral.integral_add_adjacent_intervals
          (hφ q₁ v' le_rfl (by linarith) (by linarith))
          (hφ v' q₂ (by linarith) (by linarith) le_rfl)]
  have hmid_dist : |(∫ q in u'..v', F N q) - ∫ q in u'..v', G q| < ε / 2 := by
    rw [hF_mid N hN2, hG_mid, ← Real.dist_eq]; exact hN₀ N (le_trans (le_max_right _ _) hN)
  have htail1 := htail q₁ u' le_rfl (by linarith) (by linarith) (by dsimp [u']; ring)
  have htail2 := htail v' q₂ (by linarith) (by linarith) le_rfl (by dsimp [v']; ring)
  rw [Real.dist_eq, show (∫ q in q₁..q₂, F N q) - ∫ q in q₁..q₂, G q =
      ((∫ q in q₁..u', F N q) - ∫ q in q₁..u', G q) +
      ((∫ q in u'..v', F N q) - ∫ q in u'..v', G q) +
      ((∫ q in v'..q₂, F N q) - ∫ q in v'..q₂, G q) by
    rw [hsplit (F N) (fun _ _ ↦ hIntF N hN2), hsplit G (fun _ _ ↦ hIntG)]; ring]
  exact ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans_lt (by linarith)

/-- Full-band trigonometric averaging convergence on `[ω^s(0), ω^s(π)]`. -/
theorem tendsto_inBand_full {m k γ : ℝ} (hm : 0 < m) (hk : 0 < k) (hγ : 0 < γ)
    (e B : ℝ) (bc : ChainBoundary) (s : Bool) :
    Tendsto (fun N : ℕ ↦
        ∫ ω in (bandFreq m k e B s 0)..(bandFreq m k e B s Real.pi),
          ω ^ 2 * ‖(MagneticChain.uniform N m k e γ B bc).charDenom ω s N‖⁻¹ ^ 2)
      atTop (𝓝 ((Real.pi / γ ^ 2) *
        ∫ ω in (bandFreq m k e B s 0)..(bandFreq m k e B s Real.pi),
          thermoBandTransmission m k e γ B bc s ω)) :=
  tendsto_inBand_q_subinterval hm hk hγ e B bc s le_rfl Real.pi_pos.le le_rfl

private lemma tendsto_inBand_q_congr (bc : ChainBoundary) {m k γ : ℝ} (hm : 0 < m) (hk : 0 < k)
    (hγ : 0 < γ) (e B : ℝ) (s : Bool) {f : ℝ → ℝ}
    (hmem : ∀ ω ∈ Set.Ioo (bandFreq m k e B s 0) (bandFreq m k e B s Real.pi),
      thermoBandTransmission m k e γ B bc s ω = (γ / (2 * Real.pi)) * f ω) :
    Tendsto (fun N : ℕ ↦ ∫ q in (0 : ℝ)..Real.pi,
        (2 * k * Real.sin q / Real.sqrt ((e * B) ^ 2 + 8 * m * k * (1 - Real.cos q))) *
          (Real.sin q ^ 2 * bandFreq m k e B s q ^ 2 /
            ‖bandAlpha bc m k e γ B s q * Real.sin ((N : ℝ) * q) +
              bandBeta bc m k e γ B s q * Real.cos ((N : ℝ) * q)‖ ^ 2))
      atTop (𝓝 ((1 / (2 * γ)) *
        ∫ ω in (bandFreq m k e B s 0)..(bandFreq m k e B s Real.pi), f ω)) := by
  have hle := (strictMonoOn_bandFreq hm hk e B s).monotoneOn ⟨le_rfl, Real.pi_pos.le⟩
    ⟨Real.pi_pos.le, le_rfl⟩ Real.pi_pos.le
  have hcong : ∫ ω in (bandFreq m k e B s 0)..(bandFreq m k e B s Real.pi),
      thermoBandTransmission m k e γ B bc s ω = (γ / (2 * Real.pi)) *
      ∫ ω in (bandFreq m k e B s 0)..(bandFreq m k e B s Real.pi), f ω := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr_Ioo_of_le hle hmem
  have hlim := tendsto_inBand_full hm hk hγ e B bc s
  rw [hcong, ← mul_assoc, show (Real.pi / γ ^ 2) * (γ / (2 * Real.pi)) = 1 / (2 * γ) by
    field_simp [Real.pi_ne_zero, hγ.ne']] at hlim
  refine hlim.congr' ?_; filter_upwards [eventually_ge_atTop 2] with N hN
  rw [← intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (continuous_bandFreq m k e B s).continuousOn
    (fun q hq ↦ hasDerivAt_bandFreq hm hk e B s (by simpa [Real.pi_pos.le] using hq))
    (fun q hq ↦ (bandFreq_deriv_bound hm hk e B (by simpa [Real.pi_pos.le] using hq)).1)]
  symm; refine intervalIntegral.integral_congr_Ioo_of_le Real.pi_pos.le fun q hq ↦ ?_
  have hsin := Real.sin_pos_of_pos_of_lt_pi hq.1 hq.2; dsimp only [Function.comp_def]
  rw [uniform_charDenom_bandFreq bc hN hm hk e γ B s hsin.ne', norm_div, Complex.norm_real,
    Real.norm_of_nonneg hsin.le, inv_div, div_pow]; ring

/-- Fixed-BC wavenumber averaging limit (`q ∈ [0, π]`). -/
theorem tendsto_inBand_fixed_q_integral {m k γ : ℝ} (hm : 0 < m) (hk : 0 < k) (hγ : 0 < γ)
    (e B : ℝ) (s : Bool) :
    Tendsto
      (fun N : ℕ ↦ ∫ q in (0 : ℝ)..Real.pi,
          (2 * k * Real.sin q / Real.sqrt ((e * B) ^ 2 + 8 * m * k * (1 - Real.cos q))) *
            (Real.sin q ^ 2 * bandFreq m k e B s q ^ 2 /
              ‖fixedAlpha m k e γ B s q * Real.sin ((N : ℝ) * q) +
                fixedBeta m k e γ B s q * Real.cos ((N : ℝ) * q)‖ ^ 2))
      atTop (𝓝 ((1 / (2 * γ)) *
        ∫ ω in (bandFreq m k e B s 0)..(bandFreq m k e B s Real.pi),
          k * ω * Real.sin (bandWavenumber m k e B s ω) / (k ^ 2 + γ ^ 2 * ω ^ 2))) :=
  tendsto_inBand_q_congr .fixed hm hk hγ e B s fun _ hω ↦ thermoBandTransmission_fixed_of_mem hω

/-- Free-BC wavenumber averaging limit (`q ∈ [0, π]`). -/
theorem tendsto_inBand_free_q_integral {m k γ : ℝ} (hm : 0 < m) (hk : 0 < k) (hγ : 0 < γ)
    (e B : ℝ) (s : Bool) :
    Tendsto
      (fun N : ℕ ↦ ∫ q in (0 : ℝ)..Real.pi,
          (2 * k * Real.sin q / Real.sqrt ((e * B) ^ 2 + 8 * m * k * (1 - Real.cos q))) *
            (Real.sin q ^ 2 * bandFreq m k e B s q ^ 2 /
              ‖freeAlpha m k e γ B s q * Real.sin ((N : ℝ) * q) +
                freeBeta m k e γ B s q * Real.cos ((N : ℝ) * q)‖ ^ 2))
      atTop (𝓝 ((1 / (2 * γ)) *
        ∫ ω in (bandFreq m k e B s 0)..(bandFreq m k e B s Real.pi),
          Real.sin (bandWavenumber m k e B s ω) /
            (-(if s then (1 : ℝ) else -1) * e * B + (γ ^ 2 / k + m) * ω))) :=
  tendsto_inBand_q_congr .free hm hk hγ e B s fun _ hω ↦ thermoBandTransmission_free_of_mem hω

/-! ### 4. Thermodynamic Limit of Transmission Integrals and In-Band Oscillation -/

/-- Exact factorized transmission formula for all `ω : ℝ` (`0 < C.N`, `C.k ≠ 0`, `C.γ ≠ 0`). -/
theorem transmissionCoeff_eq_charDenom_all (C : MagneticChain) (hN : 0 < C.N)
    (hk : C.k ≠ 0) (hγ : C.γ ≠ 0) (ω : ℝ) :
    C.transmissionCoeff ω = (C.γ ^ 2 / Real.pi) * ω ^ 2 *
      (‖C.charDenom ω true C.N‖⁻¹ ^ 2 + ‖C.charDenom ω false C.N‖⁻¹ ^ 2) := by
  by_cases hω : ω = 0
  · subst hω; rw [MagneticChain.transmissionCoeff_of_pos C hN 0]; simp
  · exact transmissionCoeff_eq_charDenom_of_ne_zero C ω hN hk hγ hω

private lemma integrable_of_bound_one_add_sq {C : MagneticChain} {s : Bool} {n : ℕ} (M : ℝ)
    (hbd : ∀ ω, ω ^ 2 * ‖C.charDenom ω s n‖⁻¹ ^ 2 ≤ M * (1 + ω ^ 2)⁻¹) :
    Integrable (fun ω : ℝ ↦ ω ^ 2 * ‖C.charDenom ω s n‖⁻¹ ^ 2) :=
  (integrable_inv_one_add_sq.const_mul M).mono
    (measurable_charDenom_inv_sq C s n).aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ by
      have hM : 0 ≤ M * (1 + ω ^ 2)⁻¹ := (mul_nonneg (sq_nonneg ω) (sq_nonneg _)).trans (hbd ω)
      rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg hM]; exact hbd ω)
private lemma uniform_charDenom_inv_sq_integrable_of_ge_two {m k γ : ℝ} (hm : 0 < m)
    (hk : 0 < k) (hγ : 0 < γ) (e B : ℝ) (bc : ChainBoundary) (s : Bool) {N : ℕ} (hN : 2 ≤ N) :
    Integrable (fun ω : ℝ ↦
      ω ^ 2 * ‖(MagneticChain.uniform N m k e γ B bc).charDenom ω s N‖⁻¹ ^ 2) := by
  obtain ⟨M_out, _, hout⟩ := exists_outOfBand_uniform_bound hm hk hγ e B
  set Ωmax := max (bandFreq m k e B true Real.pi) (bandFreq m k e B false Real.pi)
  set M := max ((1 + Ωmax ^ 2) / γ ^ 2) M_out
  have hbd : ∀ (s' : Bool) {ω : ℝ}, 0 ≤ ω →
      ω ^ 2 * ‖(MagneticChain.uniform N m k e γ B bc).charDenom ω s' N‖⁻¹ ^ 2 ≤
        M * (1 + ω ^ 2)⁻¹ := fun s' {ω} hω ↦ by
    by_cases hmem : ω ∈ Set.Ioo (bandFreq m k e B s' 0) (bandFreq m k e B s' Real.pi)
    · have hin := inBand_charDenom_inv_sq_le bc hm hk hγ e B s' hN
        (bandWavenumber_mem_Ioo hm hk e B s' hmem)
      rw [bandFreq_bandWavenumber hm hk e B s' ⟨hmem.1.le, hmem.2.le⟩] at hin
      have hω_le : ω ≤ Ωmax := by
        cases s' <;> [exact hmem.2.le.trans (le_max_right _ _);
          exact hmem.2.le.trans (le_max_left _ _)]
      exact hin.trans ((one_div_le_one_add_sq_inv (sq_pos_of_pos hγ)
        (by rwa [abs_of_nonneg hω])).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
          (by positivity)))
    · exact (hout bc s' hN hω ((mem_outOfBand_iff hm hk e B s').mp ⟨hω, hmem⟩).2).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  refine integrable_of_bound_one_add_sq M fun ω ↦ ?_
  rcases le_or_gt 0 ω with hω | hω
  · exact hbd s hω
  · have hneg := (MagneticChain.uniform N m k e γ B bc).norm_charDenom_neg (-ω) s N
    rw [neg_neg] at hneg; have h' := hbd (!s) (by linarith : 0 ≤ -ω); rwa [← hneg, neg_sq] at h'
private lemma integrable_uniform_one_charDenom_inv_sq {m k γ : ℝ} (hm : 0 < m) (hk : 0 < k)
    (hγ : 0 < γ) (e B : ℝ) (bc : ChainBoundary) (s : Bool) :
    Integrable (fun ω : ℝ ↦
      ω ^ 2 * ‖(MagneticChain.uniform 1 m k e γ B bc).charDenom ω s 1‖⁻¹ ^ 2) := by
  set C := MagneticChain.uniform 1 m k e γ B bc
  set ω₁ := max 1 (2 * (|e * B| + 2 * k) / m)
  refine integrable_of_bound_one_add_sq (max ((1 + ω₁ ^ 2) / (4 * γ ^ 2)) (8 / m ^ 2)) fun ω ↦ ?_
  have hF : C.charDenom ω s 1 = ((-m * ω ^ 2 + boundaryCoeff bc 1 0 * k +
      (if s then (1 : ℝ) else -1) * e * B * ω : ℝ) : ℂ) + (2 * γ * ω : ℝ) * Complex.I := by
    rw [MagneticChain.charDenom_def]
    simp only [C, MagneticChain.uniform_N, MagneticChain.uniform_k, MagneticChain.uniform_γ,
      Nat.sub_self, MagneticChain.recurF_one, MagneticChain.recurF_zero,
      MagneticChain.recurG_one, MagneticChain.recurG_zero, MagneticChain.aCoeff_lt C ω one_pos,
      MagneticChain.bCoeff_lt C ω one_pos, MagneticChain.uniform_m, MagneticChain.uniform_e,
      MagneticChain.uniform_B, MagneticChain.uniform_bc, show (⟨0, one_pos⟩ : Fin 1) = 0 from rfl]
    push_cast; field_simp [Complex.I_ne_zero, hk.ne']; ring
  rcases eq_or_ne ω 0 with rfl | hω0; · simp only [ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, zero_mul, add_zero, inv_one]; positivity
  have hωa : 0 < |ω| := abs_pos.mpr hω0
  by_cases hω_lt : |ω| < ω₁
  · have him : 2 * γ * |ω| ≤ ‖C.charDenom ω s 1‖ :=
      (by rw [(re_im_eq hF).2, abs_mul, abs_of_pos (by positivity : 0 < 2 * γ)] :
        2 * γ * |ω| = |(C.charDenom ω s 1).im|).symm ▸ Complex.abs_im_le_norm _
    have hsm := sq_mul_norm_inv_sq_le (by positivity : 0 < 2 * γ) hωa him
    rw [sq_abs, show (2 * γ) ^ 2 = 4 * γ ^ 2 by ring] at hsm
    exact hsm.trans ((one_div_le_one_add_sq_inv (by positivity) hω_lt.le).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
  · have hω_ge := le_of_not_gt hω_lt; have hω1 : 1 ≤ |ω| := (le_max_left _ _).trans hω_ge
    have hbc2 : boundaryCoeff bc 1 0 ≤ 2 := by
      cases bc with | fixed => simp | free => rw [boundaryCoeff_free]; simp; norm_num
    have hlin : 2 * (|e * B| + 2 * k) ≤ m * |ω| :=
      by linarith [(div_le_iff₀ hm).mp ((le_max_right _ _).trans hω_ge)]
    have hre_norm : (1 / 2 * m * |ω|) * |ω| ≤ ‖C.charDenom ω s 1‖ := by
      have htri := (abs_add_le (boundaryCoeff bc 1 0 * k)
        ((if s then (1 : ℝ) else -1) * e * B * ω)).trans (add_le_add
          (by rw [abs_mul, abs_of_nonneg (boundaryCoeff_nonneg bc 1 0), abs_of_pos hk])
          (by rw [mul_assoc _ e B, abs_mul, sgn_mul_abs]))
      have hsub := abs_sub_abs_le_abs_sub (m * ω ^ 2)
        (boundaryCoeff bc 1 0 * k + (if s then (1 : ℝ) else -1) * e * B * ω)
      rw [abs_of_nonneg (by positivity : 0 ≤ m * ω ^ 2)] at hsub
      have hre_ge : (1 / 2 * m * |ω|) * |ω| ≤ |(C.charDenom ω s 1).re| := by
        rw [(re_im_eq hF).1, show -m * ω ^ 2 + boundaryCoeff bc 1 0 * k +
          (if s then (1 : ℝ) else -1) * e * B * ω = -(m * ω ^ 2 -
            (boundaryCoeff bc 1 0 * k + (if s then (1 : ℝ) else -1) * e * B * ω)) by ring,
          abs_neg]; nlinarith [sq_abs ω]
      exact hre_ge.trans (Complex.abs_re_le_norm _)
    have hinv := sq_mul_norm_inv_sq_le (by positivity : 0 < 1 / 2 * m * |ω|) hωa hre_norm
    rw [sq_abs, show 1 / (1 / 2 * m * |ω|) ^ 2 = 4 / (m ^ 2 * ω ^ 2) by
      rw [mul_pow, sq_abs]; ring] at hinv
    have h4w : 4 / (m ^ 2 * ω ^ 2) ≤ 8 / m ^ 2 * (1 + ω ^ 2)⁻¹ := by
      rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity),
        ← mul_assoc (8 / m ^ 2), div_mul_cancel₀ _ (sq_pos_of_pos hm).ne']; nlinarith [sq_abs ω]
    exact (hinv.trans h4w).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

/-- Global Lebesgue integrability of `(MagneticChain.uniform N m k e γ B bc).transmissionCoeff`
for every `N : ℕ`, `0 < m`, `0 < k`, `0 < γ`. -/
theorem integrable_transmissionCoeff (N : ℕ) {m k γ : ℝ} (hm : 0 < m) (hk : 0 < k) (hγ : 0 < γ)
    (e B : ℝ) (bc : ChainBoundary) :
    Integrable (MagneticChain.uniform N m k e γ B bc).transmissionCoeff := by
  set C := MagneticChain.uniform N m k e γ B bc
  rcases Nat.eq_zero_or_pos N with rfl | hN_pos
  · rw [show C.transmissionCoeff = 0 by ext ω; simp [C, MagneticChain.transmissionCoeff_def]]
    exact integrable_zero ℝ ℝ volume
  have heq : C.transmissionCoeff = fun ω ↦ (γ ^ 2 / Real.pi) * (ω ^ 2 *
      ‖C.charDenom ω true N‖⁻¹ ^ 2 + ω ^ 2 * ‖C.charDenom ω false N‖⁻¹ ^ 2) := by
    ext ω; rw [transmissionCoeff_eq_charDenom_all C hN_pos hk.ne' hγ.ne' ω]
    simp only [C, MagneticChain.uniform_γ, MagneticChain.uniform_N]; ring
  rw [heq]; rcases eq_or_lt_of_le (Nat.succ_le_of_lt hN_pos) with rfl | hN2
  · exact ((integrable_uniform_one_charDenom_inv_sq hm hk hγ e B bc true).add
      (integrable_uniform_one_charDenom_inv_sq hm hk hγ e B bc false)).const_mul _
  · exact ((uniform_charDenom_inv_sq_integrable_of_ge_two hm hk hγ e B bc true hN2).add
      (uniform_charDenom_inv_sq_integrable_of_ge_two hm hk hγ e B bc false hN2)).const_mul _

private lemma tendsto_integral_Ici_charDenom_inv_sq {m k γ : ℝ} (hm : 0 < m) (hk : 0 < k)
    (hγ : 0 < γ) (e B : ℝ) (bc : ChainBoundary) (s : Bool) :
    Tendsto (fun N : ℕ ↦ ∫ ω in Set.Ici (0 : ℝ),
        ω ^ 2 * ‖(MagneticChain.uniform N m k e γ B bc).charDenom ω s N‖⁻¹ ^ 2)
      atTop (𝓝 ((Real.pi / γ ^ 2) *
        ∫ ω in Set.Ici (0 : ℝ), thermoBandTransmission m k e γ B bc s ω)) := by
  set B_s := Set.Ioo (bandFreq m k e B s 0) (bandFreq m k e B s Real.pi)
  have hB_sub : B_s ⊆ Set.Ici (0 : ℝ) :=
    fun _ hω ↦ (bandFreq_nonneg hm hk.le e B s 0).trans hω.1.le
  have hle := (strictMonoOn_bandFreq hm hk e B s).monotoneOn
    ⟨le_rfl, Real.pi_pos.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ Real.pi_pos.le
  have hsplit : ∀ (φ : ℝ → ℝ), Integrable φ →
      ∫ ω in Set.Ici (0 : ℝ), φ ω = (∫ ω in B_s, φ ω) + ∫ ω in Set.Ici (0 : ℝ) \ B_s, φ ω :=
    fun φ hφ ↦ by
      have hint := hφ.integrableOn (s := Set.Ici (0 : ℝ))
      conv_lhs => rw [← Set.union_sdiff_cancel hB_sub]
      exact setIntegral_union (Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1)
        (measurableSet_Ici.diff measurableSet_Ioo)
        (hint.mono_set (Set.subset_union_left.trans (Set.union_sdiff_cancel hB_sub).le))
        (hint.mono_set (Set.subset_union_right.trans (Set.union_sdiff_cancel hB_sub).le))
  have hsum := (tendsto_inBand_full hm hk hγ e B bc s).add
    (tendsto_integral_outOfBand_charDenom_inv_sq hm hk hγ e B bc s)
  have hG_eq : ∫ ω in (bandFreq m k e B s 0)..(bandFreq m k e B s Real.pi),
      thermoBandTransmission m k e γ B bc s ω =
      ∫ ω in Set.Ici (0 : ℝ), thermoBandTransmission m k e γ B bc s ω := by
    rw [intervalIntegral.integral_of_le hle, integral_Ioc_eq_integral_Ioo,
      hsplit _ (integrable_thermoBandTransmission hm hk hγ.le e B bc s),
      setIntegral_eq_zero_of_forall_eq_zero fun ω (hω : ω ∈ Set.Ici (0 : ℝ) \ B_s) ↦
        thermoBandTransmission_of_notMem hω.2, add_zero]
  rw [add_zero, hG_eq] at hsum; refine hsum.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with N hN
  rw [intervalIntegral.integral_of_le hle, integral_Ioc_eq_integral_Ioo,
    hsplit _ (uniform_charDenom_inv_sq_integrable_of_ge_two hm hk hγ e B bc s hN)]
private lemma integral_eq_two_mul_Ici_of_even {f : ℝ → ℝ} (hf : ∀ ω, f (-ω) = f ω) :
    ∫ ω : ℝ, f ω = 2 * ∫ ω in Set.Ici (0 : ℝ), f ω := by
  have hcomp := integral_comp_abs (f := f)
  have hcongr : ∫ ω : ℝ, f |ω| = ∫ ω : ℝ, f ω := by
    congr 1; ext ω
    rcases le_or_gt 0 ω with h | h <;> [rw [abs_of_nonneg h]; rw [abs_of_neg h, hf]]
  rwa [hcongr, ← integral_Ici_eq_integral_Ioi] at hcomp

/-- Full-line thermodynamic limit of the transmission coefficient integral. -/
theorem tendsto_integral_transmissionCoeff {m k γ : ℝ} (hm : 0 < m) (hk : 0 < k) (hγ : 0 < γ)
    (e B : ℝ) (bc : ChainBoundary) :
    Tendsto (fun N : ℕ ↦ ∫ ω : ℝ, (MagneticChain.uniform N m k e γ B bc).transmissionCoeff ω)
      atTop (𝓝 (∫ ω : ℝ, thermoTransmission m k e γ B bc ω)) := by
  have hsum := ((tendsto_integral_Ici_charDenom_inv_sq hm hk hγ e B bc true).add
    (tendsto_integral_Ici_charDenom_inv_sq hm hk hγ e B bc false)).const_mul (2 * γ ^ 2 / Real.pi)
  have hsplit : ∫ ω in Set.Ici (0 : ℝ), thermoTransmission m k e γ B bc ω =
      (∫ ω in Set.Ici (0 : ℝ), thermoBandTransmission m k e γ B bc true ω) +
      (∫ ω in Set.Ici (0 : ℝ), thermoBandTransmission m k e γ B bc false ω) := by
    rw [setIntegral_congr_fun measurableSet_Ici fun ω hω ↦ by
        rw [thermoTransmission_def, abs_of_nonneg hω],
      integral_add (integrable_thermoBandTransmission hm hk hγ.le e B bc true).integrableOn
        (integrable_thermoBandTransmission hm hk hγ.le e B bc false).integrableOn]
  have hmul : (2 * γ ^ 2 / Real.pi) * (Real.pi / γ ^ 2) = 2 := by
    field_simp [Real.pi_ne_zero, hγ.ne']
  rw [show (2 * γ ^ 2 / Real.pi) * _ = ∫ ω : ℝ, thermoTransmission m k e γ B bc ω by
    rw [integral_eq_two_mul_Ici_of_even (thermoTransmission_neg m k e γ B bc), hsplit, mul_add,
      ← mul_assoc _ (Real.pi / γ ^ 2), ← mul_assoc _ (Real.pi / γ ^ 2), hmul]; ring] at hsum
  refine hsum.congr' ?_; filter_upwards [eventually_ge_atTop 2] with N hN
  set C := MagneticChain.uniform N m k e γ B bc
  rw [integral_eq_two_mul_Ici_of_even fun ω ↦ C.transmissionCoeff_neg hk.ne' hγ.ne' ω,
    ← integral_add
      (uniform_charDenom_inv_sq_integrable_of_ge_two hm hk hγ e B bc true hN).integrableOn
      (uniform_charDenom_inv_sq_integrable_of_ge_two hm hk hγ e B bc false hN).integrableOn,
    ← integral_const_mul, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ici fun ω _ ↦ ?_
  rw [transmissionCoeff_eq_charDenom_all C (by dsimp [C]; omega) hk.ne' hγ.ne' ω]
  simp only [C, MagneticChain.uniform_γ, MagneticChain.uniform_N]; ring

private lemma tendsto_intervalIntegral_charDenom_inv_sq_nonneg {m k γ : ℝ} (hm : 0 < m)
    (hk : 0 < k) (hγ : 0 < γ) (e B : ℝ) (bc : ChainBoundary) (s : Bool)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    Tendsto (fun N : ℕ ↦
        ∫ ω in a..b, ω ^ 2 * ‖(MagneticChain.uniform N m k e γ B bc).charDenom ω s N‖⁻¹ ^ 2)
      atTop (𝓝 ((Real.pi / γ ^ 2) * ∫ ω in a..b, thermoBandTransmission m k e γ B bc s ω)) := by
  let ω₀ := bandFreq m k e B s 0; let ω₁ := bandFreq m k e B s Real.pi
  let O := Set.Ici (0 : ℝ) \ Set.Ioo ω₀ ω₁
  have hO_tail : ∀ {x y : ℝ}, 0 ≤ x → x ≤ y → Set.Ioc x y ⊆ O → Tendsto (fun N : ℕ ↦
      ∫ ω in x..y, ω ^ 2 * ‖(MagneticChain.uniform N m k e γ B bc).charDenom ω s N‖⁻¹ ^ 2)
      atTop (𝓝 0) := fun {x y} hx hxy hsub ↦
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_integral_outOfBand_charDenom_inv_sq hm hk hγ e B bc s)
      (Eventually.of_forall fun _ ↦
        intervalIntegral.integral_nonneg hxy fun _ _ ↦ by positivity)
      (by filter_upwards [eventually_ge_atTop 2] with N hN
          rw [intervalIntegral.integral_of_le hxy]
          exact setIntegral_mono_set
            ((uniform_charDenom_inv_sq_integrable_of_ge_two hm hk hγ e B bc s hN).integrableOn
              (s := O))
            (ae_restrict_of_forall_mem (measurableSet_Ici.diff measurableSet_Ioo)
              fun _ _ ↦ by positivity)
            (Eventually.of_forall fun _ h ↦ hsub h))
  have hG_zero : ∀ {x y : ℝ}, x ≤ y → Set.Ioc x y ⊆ O →
      ∫ ω in x..y, thermoBandTransmission m k e γ B bc s ω = 0 := fun hxy hsub ↦ by
    rw [intervalIntegral.integral_of_le hxy]
    exact setIntegral_eq_zero_of_forall_eq_zero
      fun _ hω ↦ thermoBandTransmission_of_notMem (hsub hω).2
  by_cases hdisj : min b ω₁ ≤ max a ω₀
  · have hsub : Set.Ioc a b ⊆ O := fun _ hω ↦
      ⟨ha.trans hω.1.le, fun hmem ↦ by linarith [max_lt hω.1 hmem.1, le_min hω.2 hmem.2.le]⟩
    rw [hG_zero hab hsub, mul_zero]; exact hO_tail ha hab hsub
  · have hcd : max a ω₀ < min b ω₁ := not_le.mp hdisj
    set c := max a ω₀; set d := min b ω₁
    have hac : a ≤ c := le_max_left _ _; have hdb : d ≤ b := min_le_left _ _
    have hc0 : ω₀ ≤ c := le_max_right _ _; have hd1 : d ≤ ω₁ := min_le_right _ _
    have hsub1 : Set.Ioc a c ⊆ O := fun _ hω ↦ ⟨ha.trans hω.1.le, fun hmem ↦ by
      rcases le_max_iff.mp hω.2 with h | h <;> linarith [hω.1, hmem.1]⟩
    have hsub2 : Set.Ioc d b ⊆ O := fun _ hω ↦
      ⟨(ha.trans (hac.trans hcd.le)).trans hω.1.le, fun hmem ↦ by
        rcases min_lt_iff.mp hω.1 with h | h <;> linarith [hω.2, hmem.2]⟩
    have hq₁₂ : bandWavenumber m k e B s c ≤ bandWavenumber m k e B s d := by
      by_contra hlt
      have hlt_w := strictMonoOn_bandFreq hm hk e B s (bandWavenumber_mem_Icc m k e B s d)
        (bandWavenumber_mem_Icc m k e B s c) (not_le.mp hlt)
      rw [bandFreq_bandWavenumber hm hk e B s ⟨hc0, hcd.le.trans hd1⟩,
        bandFreq_bandWavenumber hm hk e B s ⟨hc0.trans hcd.le, hd1⟩] at hlt_w; linarith
    have h2 := tendsto_inBand_q_subinterval hm hk hγ e B bc s
      (bandWavenumber_mem_Icc m k e B s c).1 hq₁₂ (bandWavenumber_mem_Icc m k e B s d).2
    rw [bandFreq_bandWavenumber hm hk e B s ⟨hc0, hcd.le.trans hd1⟩,
      bandFreq_bandWavenumber hm hk e B s ⟨hc0.trans hcd.le, hd1⟩] at h2
    have hsplit3 : ∀ {φ : ℝ → ℝ}, Integrable φ →
        ∫ ω in a..b, φ ω = (∫ ω in a..c, φ ω) + (∫ ω in c..d, φ ω) + ∫ ω in d..b, φ ω :=
      fun hφ ↦ by
        rw [← intervalIntegral.integral_add_adjacent_intervals
            (hφ.intervalIntegrable (a := a) (b := c)) (hφ.intervalIntegrable (a := c) (b := b)),
          ← intervalIntegral.integral_add_adjacent_intervals
            (hφ.intervalIntegrable (a := c) (b := d)) (hφ.intervalIntegrable (a := d) (b := b)),
          add_assoc]
    have hcomb := ((hO_tail ha hac hsub1).add h2).add
      (hO_tail (ha.trans (hac.trans hcd.le)) hdb hsub2)
    rw [zero_add, add_zero, ← show ∫ ω in a..b, thermoBandTransmission m k e γ B bc s ω =
        ∫ ω in c..d, thermoBandTransmission m k e γ B bc s ω by
      rw [hsplit3 (integrable_thermoBandTransmission hm hk hγ.le e B bc s),
        hG_zero hac hsub1, hG_zero hdb hsub2, zero_add, add_zero]] at hcomb
    refine hcomb.congr' ?_; filter_upwards [eventually_ge_atTop 2] with N hN
    exact (hsplit3 (uniform_charDenom_inv_sq_integrable_of_ge_two hm hk hγ e B bc s hN)).symm

/-- Interval-average convergence of `transmissionCoeff` to `thermoTransmission` on `[u, v]`. -/
theorem tendsto_intervalIntegral_transmissionCoeff {m k γ : ℝ} (hm : 0 < m) (hk : 0 < k)
    (hγ : 0 < γ) (e B : ℝ) (bc : ChainBoundary) {u v : ℝ} (huv : u ≤ v) :
    Tendsto
      (fun N : ℕ ↦ ∫ ω in u..v, (MagneticChain.uniform N m k e γ B bc).transmissionCoeff ω)
      atTop (𝓝 (∫ ω in u..v, thermoTransmission m k e γ B bc ω)) := by
  have heven : ∀ (f : ℝ → ℝ), (∀ ω, f (-ω) = f ω) → ∀ x y,
      ∫ ω in (-y)..(-x), f ω = ∫ ω in x..y, f ω := fun f hf x y ↦ by
    rw [← intervalIntegral.integral_comp_neg]; congr 1; ext ω; exact hf ω
  have hnonneg : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b →
      Tendsto
        (fun N : ℕ ↦ ∫ ω in a..b, (MagneticChain.uniform N m k e γ B bc).transmissionCoeff ω)
        atTop (𝓝 (∫ ω in a..b, thermoTransmission m k e γ B bc ω)) := fun {a b} ha hab ↦ by
    have hsum :=
      ((tendsto_intervalIntegral_charDenom_inv_sq_nonneg hm hk hγ e B bc true ha hab).add
      (tendsto_intervalIntegral_charDenom_inv_sq_nonneg hm hk hγ e B bc false ha
        hab)).const_mul (γ ^ 2 / Real.pi)
    have hmul : (γ ^ 2 / Real.pi) * (Real.pi / γ ^ 2) = 1 := by
      field_simp [Real.pi_ne_zero, hγ.ne']
    rw [show (γ ^ 2 / Real.pi) * _ = ∫ ω in a..b, thermoTransmission m k e γ B bc ω by
      have heq : ∫ ω in a..b, thermoTransmission m k e γ B bc ω =
          (∫ ω in a..b, thermoBandTransmission m k e γ B bc true ω) +
            ∫ ω in a..b, thermoBandTransmission m k e γ B bc false ω := by
        rw [← intervalIntegral.integral_add
          (integrable_thermoBandTransmission hm hk hγ.le e B bc true).intervalIntegrable
          (integrable_thermoBandTransmission hm hk hγ.le e B bc false).intervalIntegrable]
        exact intervalIntegral.integral_congr fun ω hω ↦ by
          rw [Set.uIcc_of_le hab] at hω
          rw [thermoTransmission_def, abs_of_nonneg (ha.trans hω.1)]
      rw [heq, mul_add, ← mul_assoc _ (Real.pi / γ ^ 2), ← mul_assoc _ (Real.pi / γ ^ 2), hmul,
        one_mul, one_mul]] at hsum
    refine hsum.congr' ?_; filter_upwards [eventually_ge_atTop 2] with N hN
    set C := MagneticChain.uniform N m k e γ B bc
    rw [← intervalIntegral.integral_add
      (uniform_charDenom_inv_sq_integrable_of_ge_two hm hk hγ e B bc true hN).intervalIntegrable
      (uniform_charDenom_inv_sq_integrable_of_ge_two hm hk hγ e B bc false hN).intervalIntegrable,
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun ω _ ↦ ?_
    rw [transmissionCoeff_eq_charDenom_all C (by dsimp [C]; omega) hk.ne' hγ.ne' ω]
    simp only [C, MagneticChain.uniform_γ, MagneticChain.uniform_N]; ring
  rcases le_or_gt 0 u with hu | hu; · exact hnonneg hu huv
  rcases le_or_gt v 0 with hv | hv
  · have h := hnonneg (by linarith : 0 ≤ -v) (by linarith : -v ≤ -u)
    rw [heven _ (thermoTransmission_neg m k e γ B bc)] at h
    exact h.congr fun N ↦ heven _
      ((MagneticChain.uniform N m k e γ B bc).transmissionCoeff_neg hk.ne' hγ.ne') u v
  · have hcomb := (hnonneg le_rfl (by linarith : 0 ≤ -u)).add (hnonneg le_rfl hv.le)
    have hint := integrable_thermoTransmission hm hk hγ.le e B bc
    rw [show ∫ ω in (0 : ℝ)..(-u), thermoTransmission m k e γ B bc ω =
          ∫ ω in u..0, thermoTransmission m k e γ B bc ω by
        simpa [neg_zero] using heven _ (thermoTransmission_neg m k e γ B bc) u 0,
      intervalIntegral.integral_add_adjacent_intervals
        (hint.intervalIntegrable (a := u) (b := 0)) (hint.intervalIntegrable (a := 0) (b := v))]
      at hcomb
    refine hcomb.congr fun N ↦ ?_
    have hintN := integrable_transmissionCoeff N hm hk hγ e B bc
    rw [show ∫ ω in (0 : ℝ)..(-u), (MagneticChain.uniform N m k e γ B bc).transmissionCoeff ω =
          ∫ ω in u..0, (MagneticChain.uniform N m k e γ B bc).transmissionCoeff ω by
        simpa [neg_zero] using heven _
          ((MagneticChain.uniform N m k e γ B bc).transmissionCoeff_neg hk.ne' hγ.ne') u 0,
      intervalIntegral.integral_add_adjacent_intervals
        (hintN.intervalIntegrable (a := u) (b := 0))
        (hintN.intervalIntegrable (a := 0) (b := v))]

/-- Persistent in-band oscillation: at `m = k = e = γ = 1, B = 2, bc = .fixed`, the finite-chain
transmission `\mathcal{T}_N(ω^-(π/2))` fails to converge as `N → ∞`. -/
theorem not_tendsto_transmissionCoeff_in_band :
    ¬ ∃ L : ℝ, Tendsto (fun N : ℕ ↦ (MagneticChain.uniform N 1 1 1 1 2 .fixed).transmissionCoeff
      (bandFreq 1 1 1 2 false (Real.pi / 2))) atTop (𝓝 L) := by
  rintro ⟨L, hL⟩
  set ω₀ := bandFreq 1 1 1 2 false (Real.pi / 2)
  have hωpos : 0 < ω₀ :=
    bandFreq_pos one_pos one_pos 1 2 false ⟨by positivity, by linarith [Real.pi_pos]⟩
  have hω_lt1 : ω₀ < 1 := by
    have h12 : Real.sqrt ((1 * 2) ^ 2 + 8 * 1 * 1 * (1 - 0)) = 2 * Real.sqrt 3 := by
      rw [show (1 * 2 : ℝ) ^ 2 + 8 * 1 * 1 * (1 - 0) = 2 ^ 2 * 3 by norm_num,
        Real.sqrt_mul (by positivity), Real.sqrt_sq zero_le_two]
    have : Real.sqrt 3 < 2 := by
      rw [← Real.sqrt_sq zero_le_two]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    dsimp [ω₀]; rw [bandFreq_false, Real.cos_pi_div_two, h12]; linarith
  have hnot_true : ω₀ ∉ Set.Icc (bandFreq 1 1 1 2 true 0) (bandFreq 1 1 1 2 true Real.pi) := by
    intro hmem; rw [(bandFreq_zero_of_nonneg 1 1 (by norm_num : (0 : ℝ) ≤ 1 * 2)).2] at hmem
    linarith [hmem.1]
  have htrue_lim := tendsto_out_of_band_charDenom_inv_sq one_pos one_pos one_pos 1 2 .fixed true
    hωpos hnot_true
  have hchar_false : ∀ N ≥ 1,
      (MagneticChain.uniform N 1 1 1 1 2 .fixed).charDenom ω₀ false N =
        (2 * ω₀ : ℂ) * Complex.I * Real.sin ((N : ℝ) * (Real.pi / 2)) +
          ((1 + ω₀ ^ 2 : ℝ) : ℂ) * Real.cos ((N : ℝ) * (Real.pi / 2)) := fun N hN ↦ by
    have h := uniform_fixed_charDenom_bandFreq hN one_pos one_pos 1 1 2 false
      (q := Real.pi / 2) (by rw [Real.sin_pi_div_two]; exact one_ne_zero)
    rw [fixedAlpha_def, fixedBeta_def] at h; dsimp only [ω₀]
    rw [h, Real.cos_pi_div_two, Real.sin_pi_div_two]; push_cast; ring
  have hsub_lim : ∀ (sub : ℕ → ℕ) (R : ℝ), Tendsto sub atTop atTop → (∀ M, 1 ≤ sub M) →
      (∀ M, ‖(MagneticChain.uniform (sub M) 1 1 1 1 2 .fixed).charDenom ω₀ false (sub M)‖ = R) →
      Tendsto (fun M ↦ (MagneticChain.uniform (sub M) 1 1 1 1 2 .fixed).transmissionCoeff ω₀)
        atTop (𝓝 ((1 / Real.pi) * ω₀ ^ 2 * R⁻¹ ^ 2)) := fun sub R hsub h1 hnorm ↦ by
    have h0 := (((htrue_lim.comp hsub).const_mul (1 / Real.pi)).add
      (tendsto_const_nhds (x := (1 / Real.pi) * ω₀ ^ 2 * R⁻¹ ^ 2)))
    rw [mul_zero, zero_add] at h0; refine h0.congr fun M ↦ ?_
    set C := MagneticChain.uniform (sub M) 1 1 1 1 2 .fixed
    rw [transmissionCoeff_eq_charDenom_all C (h1 M) one_ne_zero one_ne_zero ω₀]
    simp only [C, MagneticChain.uniform_γ, MagneticChain.uniform_N, one_pow, Function.comp_def]
    rw [hnorm M]; ring
  have heven_sub : Tendsto (fun M : ℕ ↦ 2 * M + 2) atTop atTop :=
    tendsto_atTop_atTop.mpr fun n ↦ ⟨n, fun _ hm ↦ by omega⟩
  have hodd_sub : Tendsto (fun M : ℕ ↦ 2 * M + 1) atTop atTop :=
    tendsto_atTop_atTop.mpr fun n ↦ ⟨n, fun _ hm ↦ by omega⟩
  have heven_lim := hsub_lim (fun M ↦ 2 * M + 2) (1 + ω₀ ^ 2) heven_sub
    (fun _ ↦ by omega) fun M ↦ by
    rw [hchar_false _ (by omega),
      show ((2 * M + 2 : ℕ) : ℝ) * (Real.pi / 2) = ((M + 1 : ℕ) : ℝ) * Real.pi by push_cast; ring,
      Real.sin_nat_mul_pi, Real.cos_nat_mul_pi]
    trans ‖((((-1 : ℝ) ^ (M + 1) * (1 + ω₀ ^ 2) : ℝ) : ℂ))‖
    · congr 1; push_cast; ring
    · rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
        one_mul, abs_of_pos (by positivity)]
  have hodd_lim := hsub_lim (fun M ↦ 2 * M + 1) (2 * ω₀) hodd_sub (fun _ ↦ by omega) fun M ↦ by
    rw [hchar_false _ (by omega),
      show ((2 * M + 1 : ℕ) : ℝ) * (Real.pi / 2) = (M : ℝ) * Real.pi + Real.pi / 2 by
        push_cast; ring, Real.sin_add_pi_div_two, Real.cos_add_pi_div_two, Real.sin_nat_mul_pi,
      Real.cos_nat_mul_pi]
    trans ‖Complex.I * ((((-1 : ℝ) ^ M * (2 * ω₀) : ℝ) : ℂ))‖
    · congr 1; push_cast; ring
    · rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
        abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos (by positivity : 0 < 2 * ω₀)]
  have hEq := tendsto_nhds_unique (hL.comp heven_sub) heven_lim
  have hEq' := tendsto_nhds_unique (hL.comp hodd_sub) hodd_lim
  have hsq : (1 + ω₀ ^ 2)⁻¹ ^ 2 < (2 * ω₀)⁻¹ ^ 2 := pow_lt_pow_left₀
    (inv_strictAnti₀ (by positivity) (by nlinarith [sq_pos_of_pos (sub_pos.mpr hω_lt1)]))
    (by positivity) two_ne_zero
  linarith [mul_lt_mul_of_pos_left hsq (by positivity : 0 < (1 / Real.pi) * ω₀ ^ 2)]

end Papers.arxiv_2106_12069
