module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Assyr Abdulle, Lia Gander, and Giacomo Rosilho de Souza, "Optimal explicit stabilized postprocessed
tau-leap method for the simulation of chemical kinetics", arXiv:2106.09339 (v1),
https://arxiv.org/abs/2106.09339. Original paper copyright (c) 2021 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2106_09339.Defs

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema

/-!
# Variance amplification factors and scalar recurrence limits

Formalizes the variance amplification factors, zero-damping identities (Corollary 4.6,
``), and long-time scalar recurrence limits of Section 4 (`src/analysis.tex`) in
`arXiv:2106.09339v1`.

## Main declarations

* `stabB_zero`, `stabB_one`, `stabB_neg_limit`, `stabB_zero_damping`, `continuous_stabB`:
  properties of the noise amplification polynomial `B_s(z)`.
* `varianceAffineD_zero`, `varianceAffineD_neg_limit`, `varianceAffineD_eq_endpoint_interp`,
  `postVarianceAmpCBar_affine_eq_one`, `varianceAmpC_neg_limit`, `varianceAmpC_limit_neg_limit`,
  `varianceAmpC_limit_zero_of_nonneg`, `varianceAmpC_limit_zero`, `varianceAmpC_one`:
  properties of `c_s(z)`, `c̄_s(z)`, and `d_s(z)` (``–``).
* `neg_two_mul_stabB_sq_zero_damping`, `varianceAmpC_zero_damping_of_sq_ne_one`,
  `varianceAmpC_zero_damping`, `postVarianceAmpCBar_zero_damping_of_sq_ne_one`, `corollary_alpha0`,
  `tendsto_varianceAmpC_zero_damping`, `tendsto_postVarianceAmpCBar_zero_damping`,
  `postVarianceAmpCBar_two_zero_damping_neg_four`, `postVarianceAmpCBar_zero_damping_zero`,
  `postVarianceAmpCBar_zero_damping_neg_limit`: Corollary 4.6 (``) undamped
  (`ε = 0`) identities, removable-singularity limits, closed-interval endpoint evaluations
  (`z = 0` and `z = -2 s²`), and the `s = 2, z = -4` sharpness witness.
* `m_recurrence_closed_form`, `tendsto_mean_recurrence`, `bounded_mean_recurrence`,
  `v_recurrence_sum_form`, `v_recurrence_closed_form`, `tendsto_variance_recurrence`,
  `bounded_variance_recurrence`, `tendsto_post_variance_recurrence`,
  `reversibleIsomerization_noise_variance_decomp`, `reversibleIsomerization_scalar_limits`,
  `reversibleIsomerization_mean_square_stable`: exact geometric-series closed forms, boundedness,
  and asymptotic limits (``–``); in particular,
  `reversibleIsomerization_scalar_limits` and `reversibleIsomerization_mean_square_stable` are
  algebraic deterministic scalar-recurrence lemmas on real sequences `(m, v, qVar, vPost : ℕ → ℝ)`.

## Formalization notes

* Corollary 4.6 (``, `arXiv:2106.09339v1`, Section 4, `src/analysis.tex`): for
  `ε = 0` and `s ≥ 2`, `1 - A_s(z)²` vanishes at `s + 1` points `z_k = s² (cos(kπ / s) - 1)` in
  `[-β s², 0]` (`0 ≤ k ≤ s`), including `0`, `-2 s²`, and `s - 1` interior nodes (e.g. `z = -4`
  for `s = 2`, where `c_2(-4)` is `0 / 0` and totalized `c̄_2(-4) = 1 / 2 ≠ 1`, and `z = 0`, where
  `postVarianceAmpCBar_zero_damping_zero` gives `c̄_s(0) = 0 ≠ 1`, while at `z = -2 s²`
  `postVarianceAmpCBar_zero_damping_neg_limit` gives `c̄_s(-2 s²) = 1`). Thus `c̄_s(z) = 1` holds
  pointwise where `|A_s(z)| < 1` (and at `z = -2 s²`), and everywhere via the cleared-denominator
  identity and punctured limit `c̄_s(z) → 1`.
-/

public section

open Filter NumericalAnalysis
open scoped Polynomial Topology

namespace Papers.arxiv_2106_09339

open Polynomial Polynomial.Chebyshev

/-! ### Amplification factors `B_s`, `c_s`, `c̄_s`, and `d_s` (Section 4) -/

/-- At `z = 0`, the noise amplification polynomial satisfies `B_s(0) = 1` for all `ε ≥ 0`. -/
@[simp, grind =]
theorem stabB_zero (s : ℕ) {ε : ℝ} (hε : 0 ≤ ε) : stabB s ε 0 = 1 := by
  rw [stabB_def]
  have hUpos := eval_U_real_pos_of_one_le (s - 1) (one_le_rkcOmegaZero s hε)
  simp [ne_of_gt hUpos]

/-- Single-stage noise amplification polynomial: `B_1(z) = 1 + z / 2` for `ε ≥ 0`. -/
theorem stabB_one {ε : ℝ} (hε : 0 ≤ ε) (z : ℝ) : stabB 1 ε z = 1 + z / 2 := by
  rw [stabB_def, rkcOmegaOne_one]
  have hω0 : rkcOmegaZero 1 ε ≠ 0 := ne_of_gt (rkcOmegaZero_pos 1 hε)
  simp only [Nat.sub_self, Nat.cast_zero, U_zero, eval_one, div_one, one_mul]
  field_simp [hω0]

/-- At the left stability endpoint `z = -ℓ_s^ε`, `B_s(-ℓ_s^ε) = 0` for `s ≥ 1` and `ε ≥ 0`. -/
theorem stabB_neg_limit {s : ℕ} (hs : 1 ≤ s) {ε : ℝ} (hε : 0 ≤ ε) :
    stabB s ε (-rkcStabilityLimit s ε) = 0 := by
  rw [stabB_def, rkcStabilityLimit_def]
  have hω0 : rkcOmegaZero s ε ≠ 0 := ne_of_gt (rkcOmegaZero_pos s hε)
  have hω1 : rkcOmegaOne s ε ≠ 0 := rkcOmegaOne_ne_zero hs hε
  have hfac : 1 + rkcOmegaOne s ε / (2 * rkcOmegaZero s ε) *
      -(2 * rkcOmegaZero s ε / rkcOmegaOne s ε) = 0 := by
    field_simp [hω0, hω1]; ring
  rw [hfac, mul_zero]

/-- Undamped (`ε = 0`) noise amplification polynomial for `s ≥ 1`:
`B_s(z) = (1 / s) * U_{s - 1}(1 + z / s²) * (1 + z / (2 s²))`. -/
theorem stabB_zero_damping {s : ℕ} (hs : 1 ≤ s) (z : ℝ) :
    stabB s 0 z =
      (1 / (s : ℝ)) * (U ℝ (s - 1 : ℕ)).eval (1 + z / (s : ℝ) ^ 2) *
        (1 + z / (2 * (s : ℝ) ^ 2)) := by
  rw [stabB_def, rkcOmegaZero_zero_damping, rkcOmegaOne_zero_damping, U_eval_one]
  simp only [Int.cast_natCast, one_div_mul_eq_div]
  have hcast : ((s - 1 : ℕ) : ℝ) + 1 = (s : ℝ) := by exact_mod_cast Nat.sub_add_cancel hs
  rw [hcast]
  have hs_ne : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hs_ne]

/-- Continuity of `stabB s ε` in `z`. -/
theorem continuous_stabB (s : ℕ) (ε : ℝ) : Continuous (stabB s ε) := by
  have heq : stabB s ε = fun z ↦
      (U ℝ (s - 1 : ℕ)).eval (rkcOmegaZero s ε + rkcOmegaOne s ε * z) /
          (U ℝ (s - 1 : ℕ)).eval (rkcOmegaZero s ε) *
        (1 + rkcOmegaOne s ε / (2 * rkcOmegaZero s ε) * z) := funext fun z ↦ stabB_def s ε z
  rw [heq]
  have hU : Continuous (fun z : ℝ ↦
      (U ℝ (s - 1 : ℕ)).eval (rkcOmegaZero s ε + rkcOmegaOne s ε * z)) :=
    (U ℝ (s - 1 : ℕ)).continuous.comp (continuous_const.add (continuous_const.mul continuous_id))
  exact (hU.div_const _).mul (continuous_const.add (continuous_const.mul continuous_id))

/-- At `z = 0`, `d_s(0) = 1`. -/
@[simp, grind =]
theorem varianceAffineD_zero (s : ℕ) (ε : ℝ) : varianceAffineD s ε 0 = 1 := by
  rw [varianceAffineD_def, mul_zero, add_zero]

/-- At the left stability endpoint `z = -ℓ_s^ε`, `d_s(-ℓ_s^ε) = 0` for `s ≥ 1` and `ε ≥ 0`. -/
theorem varianceAffineD_neg_limit {s : ℕ} (hs : 1 ≤ s) {ε : ℝ} (hε : 0 ≤ ε) :
    varianceAffineD s ε (-rkcStabilityLimit s ε) = 0 := by
  rw [varianceAffineD_def, rkcStabilityLimit_def]
  have hω0 : rkcOmegaZero s ε ≠ 0 := ne_of_gt (rkcOmegaZero_pos s hε)
  have hω1 : rkcOmegaOne s ε ≠ 0 := rkcOmegaOne_ne_zero hs hε
  field_simp [hω0, hω1]; ring

/-- Endpoint form of `d_s`: `d_s(z) = 1 + z / ℓ_s^ε` for `s ≥ 1` and `ε ≥ 0`. -/
theorem varianceAffineD_eq_endpoint_interp {s : ℕ} (hs : 1 ≤ s) {ε : ℝ} (hε : 0 ≤ ε) (z : ℝ) :
    varianceAffineD s ε z = 1 + z / rkcStabilityLimit s ε := by
  rw [varianceAffineD_def, rkcStabilityLimit_def]
  have hω0 : rkcOmegaZero s ε ≠ 0 := ne_of_gt (rkcOmegaZero_pos s hε)
  have hω1 : rkcOmegaOne s ε ≠ 0 := rkcOmegaOne_ne_zero hs hε
  field_simp [hω0, hω1]

/-- Section 4 (`src/analysis.tex`, ``): choosing
`α = pskAlpha s ε = √(ω₁ / ω₀) / 2` cancels the linear term of `d_s(z)`, yielding
`d_s(z) - 2 α² z = 1` for all `z : ℝ` whenever `s ≥ 1` and `ε ≥ 0`. -/
theorem postVarianceAmpCBar_affine_eq_one {s : ℕ} (hs : 1 ≤ s) {ε : ℝ} (hε : 0 ≤ ε) (z : ℝ) :
    varianceAffineD s ε z - 2 * pskAlpha s ε ^ 2 * z = 1 := by
  rw [varianceAffineD_def, pskAlpha_def]
  have hnonneg : 0 ≤ rkcOmegaOne s ε / rkcOmegaZero s ε :=
    div_nonneg (le_of_lt (rkcOmegaOne_pos hs hε)) (le_of_lt (rkcOmegaZero_pos s hε))
  rw [div_pow, Real.sq_sqrt hnonneg]
  ring

/-- At the left stability endpoint `z = -ℓ_s^ε`, `c_s(-ℓ_s^ε) = 0` for `s ≥ 1` and `ε ≥ 0`. -/
theorem varianceAmpC_neg_limit {s : ℕ} (hs : 1 ≤ s) {ε : ℝ} (hε : 0 ≤ ε) :
    varianceAmpC s ε (-rkcStabilityLimit s ε) = 0 := by
  rw [varianceAmpC_def, stabB_neg_limit hs hε]; simp

/-- Punctured limit at the left stability endpoint: `c_s(z) → 0` as `z → -ℓ_s^ε` (`z ≠ -ℓ_s^ε`)
for every `s ≥ 1` and `ε ≥ 0`. -/
theorem varianceAmpC_limit_neg_limit {s : ℕ} (hs : 1 ≤ s) {ε : ℝ} (hε : 0 ≤ ε) :
    Tendsto (varianceAmpC s ε) (𝓝[≠] (-rkcStabilityLimit s ε)) (𝓝 0) := by
  let ℓ : ℝ := rkcStabilityLimit s ε
  have hℓ_ne : ℓ ≠ 0 := ne_of_gt (rkcStabilityLimit_pos hs hε)
  let denQ : ℝ → ℝ := fun z ↦ (1 - rkcStabilityPoly s ε z ^ 2) / (z - (-ℓ))
  have hAsq_deriv : HasDerivAt (fun z ↦ rkcStabilityPoly s ε z ^ 2) (-2) (-ℓ) := by
    convert (hasDerivAt_rkcStabilityPoly_neg_limit hs hε).pow 2 using 1
    rw [rkcStabilityPoly_neg_limit hs hε]
    have hsq : ((-1 : ℝ) ^ s) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    simp only [Nat.reduceSub, pow_one, Nat.cast_ofNat]
    rw [show (2 : ℝ) * (-1 : ℝ) ^ s * -(-1 : ℝ) ^ s = -2 * ((-1 : ℝ) ^ s) ^ 2 by ring, hsq]; ring
  have h1mAsq_deriv : HasDerivAt (fun z ↦ 1 - rkcStabilityPoly s ε z ^ 2) 2 (-ℓ) := by
    simpa only [zero_sub, neg_neg] using (hasDerivAt_const (-ℓ) (1 : ℝ)).fun_sub hAsq_deriv
  have hden_lim : Tendsto denQ (𝓝[≠] (-ℓ)) (𝓝 2) := by
    have hval : 1 - rkcStabilityPoly s ε (-ℓ) ^ 2 = 0 := by
      rw [rkcStabilityPoly_neg_limit hs hε, ← pow_mul, mul_comm, pow_mul]; norm_num
    refine (hasDerivAt_iff_tendsto_slope.mp h1mAsq_deriv).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z _
    simp only [slope_def_field, denQ, hval, sub_zero]
  let numQ : ℝ → ℝ := fun z ↦
    -2 * z * ((U ℝ (s - 1 : ℕ)).eval (rkcOmegaZero s ε + rkcOmegaOne s ε * z) /
      (U ℝ (s - 1 : ℕ)).eval (rkcOmegaZero s ε)) ^ 2 * ((z + ℓ) / ℓ ^ 2)
  have hnum_cont : Continuous numQ := by
    have hU : Continuous (fun z : ℝ ↦
        (U ℝ (s - 1 : ℕ)).eval (rkcOmegaZero s ε + rkcOmegaOne s ε * z)) :=
      (U ℝ (s - 1 : ℕ)).continuous.comp (continuous_const.add (continuous_const.mul continuous_id))
    exact (((continuous_const.mul continuous_id).mul ((hU.div_const _).pow 2))).mul
      ((continuous_id.add continuous_const).div_const _)
  have hnum_lim : Tendsto numQ (𝓝[≠] (-ℓ)) (𝓝 0) := by
    have hzero : numQ (-ℓ) = 0 := by simp [numQ]
    simpa [hzero] using (hnum_cont.tendsto (-ℓ)).mono_left nhdsWithin_le_nhds
  have hdiv_lim : Tendsto (fun z ↦ numQ z / denQ z) (𝓝[≠] (-ℓ)) (𝓝 0) := by
    simpa [Pi.div_def, zero_div] using hnum_lim.div hden_lim (by norm_num : (2 : ℝ) ≠ 0)
  refine hdiv_lim.congr' ?_
  filter_upwards [self_mem_nhdsWithin, hden_lim.eventually_ne (by norm_num : (2 : ℝ) ≠ 0)] with
    z hz hden_nz
  have hzsub : z - -ℓ ≠ 0 := sub_ne_zero.mpr hz
  have hd_fac : 1 + rkcOmegaOne s ε / (2 * rkcOmegaZero s ε) * z = (z + ℓ) / ℓ := by
    rw [show ℓ = 2 * rkcOmegaZero s ε / rkcOmegaOne s ε from rkcStabilityLimit_def s ε]
    have hω0 : rkcOmegaZero s ε ≠ 0 := ne_of_gt (rkcOmegaZero_pos s hε)
    have hω1 : rkcOmegaOne s ε ≠ 0 := rkcOmegaOne_ne_zero hs hε
    field_simp [hω0, hω1]; ring
  have h1mA_nz : 1 - rkcStabilityPoly s ε z ^ 2 ≠ 0 := fun h0 ↦ hden_nz (by simp [denQ, h0])
  rw [varianceAmpC_def, stabA_def, stabB_def, hd_fac]; dsimp only [numQ, denQ]
  field_simp [hzsub, hℓ_ne, h1mA_nz]; ring

/-- Punctured limit at the origin for every `s ≥ 1` and `ε ≥ 0`: `c_s(z) → 1` as `z → 0`
(`z ≠ 0`), justifying `c_s(0) = 1`. -/
theorem varianceAmpC_limit_zero_of_nonneg {s : ℕ} (hs : 1 ≤ s) {ε : ℝ} (hε : 0 ≤ ε) :
    Tendsto (varianceAmpC s ε) (𝓝[≠] 0) (𝓝 1) := by
  let q : ℝ → ℝ := fun z ↦ (1 - rkcStabilityPoly s ε z ^ 2) / (-2 * z)
  have hA_deriv : HasDerivAt (rkcStabilityPoly s ε) 1 0 := hasDerivAt_rkcStabilityPoly_zero hs hε
  have hA0 : rkcStabilityPoly s ε 0 = 1 := rkcStabilityPoly_zero s hε
  have havg_lim : Tendsto (fun z ↦ (1 + rkcStabilityPoly s ε z) / 2) (𝓝[≠] 0) (𝓝 1) := by
    have hlim := ((tendsto_const_nhds (x := (1 : ℝ))).add hA_deriv.continuousAt.tendsto).div_const 2
    rw [hA0] at hlim; norm_num at hlim
    exact hlim.mono_left nhdsWithin_le_nhds
  have hslope_lim : Tendsto (fun z ↦ (rkcStabilityPoly s ε z - 1) / z) (𝓝[≠] 0) (𝓝 1) :=
    (hasDerivAt_iff_tendsto_slope.mp hA_deriv).congr fun z ↦ by simp [slope_def_field, hA0]
  have hq_lim : Tendsto q (𝓝[≠] 0) (𝓝 1) := by
    have hprod := havg_lim.mul hslope_lim
    rw [one_mul] at hprod
    refine hprod.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hz0 : z ≠ 0 := hz
    dsimp only [q]; field_simp [hz0]; ring
  have hBsq_lim : Tendsto (fun z ↦ stabB s ε z ^ 2) (𝓝[≠] 0) (𝓝 1) := by
    have hlim := ((continuous_stabB s ε).tendsto 0).pow 2
    rw [stabB_zero s hε, one_pow] at hlim
    exact hlim.mono_left nhdsWithin_le_nhds
  have hdiv_lim : Tendsto (fun z ↦ stabB s ε z ^ 2 / q z) (𝓝[≠] 0) (𝓝 1) := by
    simpa [Pi.div_def, div_one] using hBsq_lim.div hq_lim one_ne_zero
  refine hdiv_lim.congr' ?_
  filter_upwards [self_mem_nhdsWithin, hq_lim.eventually_ne one_ne_zero] with z hz hqz
  have hz0 : z ≠ 0 := hz
  have hden_nz : 1 - rkcStabilityPoly s ε z ^ 2 ≠ 0 := fun h0 ↦ hqz (by simp [q, h0])
  rw [varianceAmpC_def, stabA_def]; dsimp only [q]; field_simp [hz0, hden_nz]

/-- Punctured limit at the origin under strictly positive damping: `c_s(z) → 1` as `z → 0`
(`z ≠ 0`) for every `s ≥ 1` and `ε > 0`. -/
theorem varianceAmpC_limit_zero {s : ℕ} (hs : 1 ≤ s) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (varianceAmpC s ε) (𝓝[≠] 0) (𝓝 1) :=
  varianceAmpC_limit_zero_of_nonneg hs hε.le

/-- Single-stage variance amplification factor: `c_1(z) = 1 + z / 2` whenever `z ≠ 0` and
`z ≠ -2`, for any `ε ≥ 0`. -/
theorem varianceAmpC_one {ε : ℝ} (hε : 0 ≤ ε) {z : ℝ} (hz0 : z ≠ 0) (hzm2 : z ≠ -2) :
    varianceAmpC 1 ε z = 1 + z / 2 := by
  rw [varianceAmpC_def, stabB_one hε, stabA_def, rkcStabilityPoly_one hε]
  have hden : 1 - (1 + z) ^ 2 ≠ 0 := by
    rw [show 1 - (1 + z) ^ 2 = -z * (2 + z) by ring]
    exact mul_ne_zero (neg_ne_zero.mpr hz0) (fun h ↦ hzm2 (by linarith))
  field_simp [hden]; ring

/-! ### Undamped (`ε = 0`) exact variance identities (Section 4, Corollary 4.6) -/

/-- Cleared-denominator identity at zero damping (`ε = 0`) for `s ≥ 1` and all `z : ℝ`
(Section 4, Corollary 4.6, ``):
`-2 z B_s(z)² = (1 - A_s(z)²) (1 + z / (2 s²))`. -/
theorem neg_two_mul_stabB_sq_zero_damping {s : ℕ} (hs : 1 ≤ s) (z : ℝ) :
    -2 * z * stabB s 0 z ^ 2 =
      (1 - stabA s 0 z ^ 2) * (1 + z / (2 * (s : ℝ) ^ 2)) := by
  rw [stabB_zero_damping hs, stabA_def, rkcStabilityPoly_zero_damping]
  set x : ℝ := 1 + z / (s : ℝ) ^ 2
  have hpell := one_sub_sq_mul_eval_U_sq ℝ s x
  rw [show ((s : ℤ) - 1) = ((s - 1 : ℕ) : ℤ) by omega] at hpell
  rw [← hpell]
  have hx : 1 - x ^ 2 = (-2 * z / (s : ℝ) ^ 2) * (1 + z / (2 * (s : ℝ) ^ 2)) := by
    dsimp only [x]
    have hs_ne : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hs_ne]; ring
  rw [hx]; ring

/-- Zero-damping formula for `c_s(z)`: whenever `1 ≤ s` and `A_s(z)² ≠ 1`,
`c_s(z) = 1 + z / (2 s²)`. -/
theorem varianceAmpC_zero_damping_of_sq_ne_one {s : ℕ} (hs : 1 ≤ s) {z : ℝ}
    (hA : stabA s 0 z ^ 2 ≠ 1) :
    varianceAmpC s 0 z = 1 + z / (2 * (s : ℝ) ^ 2) := by
  rw [varianceAmpC_def, neg_two_mul_stabB_sq_zero_damping hs]
  exact mul_div_cancel_left₀ _ (sub_ne_zero.mpr (Ne.symm hA))

/-- Zero-damping formula for `c_s(z)` expressed in terms of endpoint exclusions `z ≠ 0`,
`z ≠ -2 s²`, and interior Chebyshev node nonvanishing `U_{s - 1}(1 + z / s²) ≠ 0`. -/
theorem varianceAmpC_zero_damping {s : ℕ} (hs : 1 ≤ s) {z : ℝ} (hz_ne0 : z ≠ 0)
    (hz_ne_lim : z ≠ -2 * (s : ℝ) ^ 2)
    (hU : (U ℝ (s - 1 : ℕ)).eval (1 + z / (s : ℝ) ^ 2) ≠ 0) :
    varianceAmpC s 0 z = 1 + z / (2 * (s : ℝ) ^ 2) := by
  refine varianceAmpC_zero_damping_of_sq_ne_one hs fun hsq ↦ ?_
  have h0 : 1 - stabA s 0 z ^ 2 = 0 := by linarith
  rw [stabA_def, rkcStabilityPoly_zero_damping] at h0
  have hpell := one_sub_sq_mul_eval_U_sq ℝ s (1 + z / (s : ℝ) ^ 2)
  rw [show ((s : ℤ) - 1) = ((s - 1 : ℕ) : ℤ) by omega] at hpell
  rw [← hpell] at h0
  have h1mx : 1 - (1 + z / (s : ℝ) ^ 2) ^ 2 ≠ 0 := by
    have hs_ne : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [show 1 - (1 + z / (s : ℝ) ^ 2) ^ 2 =
        (-z / (s : ℝ) ^ 2) * ((z + 2 * (s : ℝ) ^ 2) / (s : ℝ) ^ 2) by field_simp [hs_ne]; ring]
    exact mul_ne_zero (div_ne_zero (neg_ne_zero.mpr hz_ne0) (pow_ne_zero 2 hs_ne))
      (div_ne_zero (fun h ↦ hz_ne_lim (by linarith)) (pow_ne_zero 2 hs_ne))
  exact h1mx ((mul_eq_zero.mp h0).resolve_right (pow_ne_zero 2 hU))

/-- Undamped postprocessed factor at `α = pskAlpha s 0`: for `s ≥ 1` and any `z` with
`A_s(z)² ≠ 1`, `c̄_s(z) = 1`. -/
theorem postVarianceAmpCBar_zero_damping_of_sq_ne_one {s : ℕ} (hs : 1 ≤ s) {z : ℝ}
    (hA : stabA s 0 z ^ 2 ≠ 1) :
    postVarianceAmpCBar s 0 (pskAlpha s 0) z = 1 := by
  rw [postVarianceAmpCBar_def, varianceAmpC_zero_damping_of_sq_ne_one hs hA, pskAlpha_def,
    rkcOmegaZero_zero_damping, rkcOmegaOne_zero_damping, div_one]
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [one_div, Real.sqrt_inv, Real.sqrt_sq hs_pos.le]
  field_simp [ne_of_gt hs_pos]; ring

/-- Section 4, Corollary 4.6 (`src/analysis.tex`, ``): for `ε = 0`, `s ≥ 1`, and
every `z ∈ (-β s², 0)` away from the interior Chebyshev extrema where `U_{s - 1}(1 + z / s²) = 0`,
`c̄_s(z) = 1`. -/
theorem corollary_alpha0 {s : ℕ} (hs : 1 ≤ s) {z : ℝ}
    (hz : z ∈ Set.Ioo (-(rkcBeta 0 * (s : ℝ) ^ 2)) 0)
    (hU : (U ℝ (s - 1 : ℕ)).eval (1 + z / (s : ℝ) ^ 2) ≠ 0) :
    postVarianceAmpCBar s 0 (pskAlpha s 0) z = 1 := by
  have hz_ne0 : z ≠ 0 := ne_of_lt hz.2
  have hz_ne_lim : z ≠ -2 * (s : ℝ) ^ 2 := by
    have hlow := hz.1
    rw [rkcBeta_zero] at hlow
    linarith
  rw [postVarianceAmpCBar_def, varianceAmpC_zero_damping hs hz_ne0 hz_ne_lim hU, pskAlpha_def,
    rkcOmegaZero_zero_damping, rkcOmegaOne_zero_damping, div_one]
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [one_div, Real.sqrt_inv, Real.sqrt_sq hs_pos.le]
  field_simp [ne_of_gt hs_pos]; ring

private lemma eventually_stabA_zero_damping_sq_ne_one {s : ℕ} (hs : 1 ≤ s) (z₀ : ℝ) :
    ∀ᶠ z in 𝓝[≠] z₀, stabA s 0 z ^ 2 ≠ 1 := by
  let P : ℝ[X] := 1 - T ℝ s ^ 2
  have hP_ne : P ≠ 0 := by
    intro h0
    have heval := congr_arg (Polynomial.eval (2 : ℝ)) h0
    have hT2 : 1 < (T ℝ s).eval (2 : ℝ) := one_lt_eval_T_real (by omega) (by norm_num)
    simp only [P, eval_sub, eval_one, eval_pow, eval_zero] at heval
    nlinarith
  let x₀ : ℝ := 1 + z₀ / (s : ℝ) ^ 2
  have hx_open : ((P.roots.toFinset.erase x₀ : Finset ℝ) : Set ℝ)ᶜ ∈ 𝓝 x₀ :=
    IsOpen.mem_nhds (Finset.finite_toSet _).isClosed.isOpen_compl (by simp)
  have hx_ev : ∀ᶠ x in 𝓝[≠] x₀, P.eval x ≠ 0 := by
    filter_upwards [nhdsWithin_le_nhds hx_open, self_mem_nhdsWithin] with x hx_not hx_ne hPx
    have hx_mem : x ∈ P.roots.toFinset := Multiset.mem_toFinset.mpr ((mem_roots hP_ne).mpr hPx)
    exact hx_not (Finset.mem_erase.mpr ⟨hx_ne, hx_mem⟩)
  let g : ℝ → ℝ := fun z ↦ 1 + z / (s : ℝ) ^ 2
  have hs_ne : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hg_cont : Continuous g := continuous_const.add (continuous_id.div_const _)
  have hg_tend : Tendsto g (𝓝[≠] z₀) (𝓝[≠] x₀) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within g
      (hg_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [self_mem_nhdsWithin] with z hz hgz
    apply hz
    have hmem : 1 + z / (s : ℝ) ^ 2 = 1 + z₀ / (s : ℝ) ^ 2 := Set.mem_singleton_iff.mp hgz
    have hdiv : (z - z₀) / (s : ℝ) ^ 2 = 0 := by rw [sub_div]; linarith
    exact sub_eq_zero.mp ((div_eq_zero_iff.mp hdiv).resolve_right (pow_ne_zero 2 hs_ne))
  filter_upwards [hg_tend.eventually hx_ev] with z hz
  simp only [P, eval_sub, eval_one, eval_pow, g] at hz
  rw [stabA_def, rkcStabilityPoly_zero_damping]
  exact fun hsq ↦ hz (by linarith)

/-- Removable-singularity extension of `c_s` at zero damping (Section 4, Corollary 4.6): for every
`s ≥ 1` and `z₀ : ℝ`, `c_s(z) → 1 + z₀ / (2 s²)` as `z → z₀` (`z ≠ z₀`). -/
theorem tendsto_varianceAmpC_zero_damping {s : ℕ} (hs : 1 ≤ s) (z₀ : ℝ) :
    Tendsto (varianceAmpC s 0) (𝓝[≠] z₀) (𝓝 (1 + z₀ / (2 * (s : ℝ) ^ 2))) := by
  have hcont : Continuous (fun z : ℝ ↦ 1 + z / (2 * (s : ℝ) ^ 2)) :=
    continuous_const.add (continuous_id.div_const _)
  refine (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [eventually_stabA_zero_damping_sq_ne_one hs z₀] with z hA
  exact (varianceAmpC_zero_damping_of_sq_ne_one hs hA).symm

/-- Removable-singularity extension of `c̄_s` at zero damping (Section 4, Corollary 4.6,
``): for every `s ≥ 1` and `z₀ : ℝ`, `c̄_s(z) → 1` as `z → z₀` (`z ≠ z₀`). -/
theorem tendsto_postVarianceAmpCBar_zero_damping {s : ℕ} (hs : 1 ≤ s) (z₀ : ℝ) :
    Tendsto (postVarianceAmpCBar s 0 (pskAlpha s 0)) (𝓝[≠] z₀) (𝓝 1) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_stabA_zero_damping_sq_ne_one hs z₀] with z hA
  exact (postVarianceAmpCBar_zero_damping_of_sq_ne_one hs hA).symm

/-- Interior-node sharpness witness for Section 4, Corollary 4.6 (``): for `s = 2`
and `ε = 0`, `-4 ∈ (-β · 2², 0) = (-8, 0)` has `|A_2(-4)| = 1` (`1 - A_2(-4)² = 0`), so
`c_2(-4) = 0` and `c̄_2(-4) = 1 / 2 ≠ 1` under division totalization. -/
theorem postVarianceAmpCBar_two_zero_damping_neg_four :
    (-4 : ℝ) ∈ Set.Ioo (-(rkcBeta 0 * (2 : ℝ) ^ 2)) 0 ∧
      postVarianceAmpCBar 2 0 (pskAlpha 2 0) (-4) = 1 / 2 := by
  refine ⟨by rw [rkcBeta_zero]; constructor <;> norm_num, ?_⟩
  have hAsq : stabA 2 0 (-4) ^ 2 = 1 := by
    rw [stabA_def, ← sq_abs, abs_rkcStabilityPoly_two_zero_damping_eq_one, one_pow]
  rw [postVarianceAmpCBar_def, varianceAmpC_def, hAsq, sub_self, div_zero, zero_sub,
    pskAlpha_def, rkcOmegaZero_zero_damping, rkcOmegaOne_zero_damping, div_one]
  norm_num
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num

/-- Right-endpoint evaluation at `z = 0` for the undamped (`ε = 0`) postprocessed variance
amplification factor: under standard totalized real division (`0 / 0 = 0`), `c_s(0) = 0` and
`c̄_s(0) = 0 ≠ 1`. -/
theorem postVarianceAmpCBar_zero_damping_zero (s : ℕ) :
    postVarianceAmpCBar s 0 (pskAlpha s 0) 0 = 0 := by
  rw [postVarianceAmpCBar_def, varianceAmpC_def]
  simp

/-- Left-endpoint evaluation at `z = -β(0) s² = -2 s²` for the undamped (`ε = 0`) postprocessed
variance amplification factor: for `s ≥ 1`, `-2 s² = -ℓ_s^0`, `c_s(-2 s²) = 0`, and
`-2 α² (-2 s²) = 1`, so `c̄_s(-2 s²) = 1`. -/
theorem postVarianceAmpCBar_zero_damping_neg_limit {s : ℕ} (hs : 1 ≤ s) :
    postVarianceAmpCBar s 0 (pskAlpha s 0) (-2 * (s : ℝ) ^ 2) = 1 := by
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
  have hs_ne : (s : ℝ) ≠ 0 := ne_of_gt hs_pos
  have hlim : rkcStabilityLimit s 0 = 2 * (s : ℝ) ^ 2 := by
    rw [rkcStabilityLimit_def, rkcOmegaZero_zero_damping, rkcOmegaOne_zero_damping]
    field_simp [hs_ne]
  have hc : varianceAmpC s 0 (-2 * (s : ℝ) ^ 2) = 0 := by
    have hneg : (-2 * (s : ℝ) ^ 2) = -rkcStabilityLimit s 0 := by linarith
    rw [hneg]
    exact varianceAmpC_neg_limit hs le_rfl
  rw [postVarianceAmpCBar_def, hc, pskAlpha_def, rkcOmegaZero_zero_damping,
    rkcOmegaOne_zero_damping, div_one, one_div, Real.sqrt_inv, Real.sqrt_sq hs_pos.le]
  field_simp [hs_ne]; ring

/-! ### Scalar mean and variance recurrence limits (Section 4, ``) -/

/-- Closed-form geometric decay for a shifted scalar mean recurrence
`m (n + 1) - mInf = A * (m n - mInf)`: `m n - mInf = A ^ n * (m 0 - mInf)`. -/
theorem m_recurrence_closed_form {A mInf : ℝ} {m : ℕ → ℝ}
    (hm : ∀ n, m (n + 1) - mInf = A * (m n - mInf)) (n : ℕ) :
    m n - mInf = A ^ n * (m 0 - mInf) := by
  induction n with
  | zero => simp
  | succ k ih => rw [hm k, ih, pow_succ']; ring

/-- Convergence of the scalar mean recurrence when `|A| < 1`. -/
theorem tendsto_mean_recurrence {A mInf : ℝ} (hA : |A| < 1) {m : ℕ → ℝ}
    (hm : ∀ n, m (n + 1) - mInf = A * (m n - mInf)) :
    Tendsto m atTop (𝓝 mInf) := by
  have hpow := (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hA).mul_const (m 0 - mInf)
  rw [zero_mul] at hpow
  simpa [sub_add_cancel, zero_add] using
    (hpow.congr fun n ↦ (m_recurrence_closed_form hm n).symm).add_const mInf

/-- Boundedness (absolute stability) of the scalar mean recurrence when `|A| ≤ 1`. -/
theorem bounded_mean_recurrence {A mInf : ℝ} (hA : |A| ≤ 1) {m : ℕ → ℝ}
    (hm : ∀ n, m (n + 1) - mInf = A * (m n - mInf)) :
    ∃ C : ℝ, ∀ n, |m n| ≤ C := by
  refine ⟨|m 0 - mInf| + |mInf|, fun n ↦ ?_⟩
  have hsplit : m n = A ^ n * (m 0 - mInf) + mInf := by linarith [m_recurrence_closed_form hm n]
  calc |m n| ≤ |A ^ n * (m 0 - mInf)| + |mInf| := by rw [hsplit]; exact abs_add_le _ _
    _ = |A| ^ n * |m 0 - mInf| + |mInf| := by rw [abs_mul, abs_pow]
    _ ≤ 1 ^ n * |m 0 - mInf| + |mInf| := by gcongr
    _ = |m 0 - mInf| + |mInf| := by simp

/-- Exact unrolled finite-sum closed form for the forced variance recurrence
`v (n + 1) = A² v n + B² qVar n` with `qVar n = αq A^n mTilde0 + βq`. -/
theorem v_recurrence_sum_form {A B αq βq mTilde0 : ℝ} {v qVar : ℕ → ℝ}
    (hv : ∀ n, v (n + 1) = A ^ 2 * v n + B ^ 2 * qVar n)
    (hq : ∀ n, qVar n = αq * A ^ n * mTilde0 + βq) (n : ℕ) :
    v (n + 1) =
      A ^ (2 * (n + 1)) * v 0 +
        B ^ 2 * αq * mTilde0 * ∑ k ∈ Finset.range (n + 1), A ^ (n + k) +
        B ^ 2 * βq * ∑ k ∈ Finset.range (n + 1), A ^ (2 * k) := by
  induction n with
  | zero => rw [hv 0, hq 0]; simp; ring
  | succ k ih =>
    rw [hv (k + 1), hq (k + 1), ih]
    have hsum1 : ∑ i ∈ Finset.range (k + 2), A ^ (k + 1 + i) =
        A ^ 2 * (∑ i ∈ Finset.range (k + 1), A ^ (k + i)) + A ^ (k + 1) := by
      rw [Finset.sum_range_succ', Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [show k + 1 + (i + 1) = 2 + (k + i) by omega, pow_add]
    have hsum2 : ∑ i ∈ Finset.range (k + 2), A ^ (2 * i) =
        A ^ 2 * (∑ i ∈ Finset.range (k + 1), A ^ (2 * i)) + 1 := by
      rw [Finset.sum_range_succ', Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [show 2 * (i + 1) = 2 + 2 * i by omega, pow_add]
    rw [hsum1, hsum2, show 2 * (k + 1 + 1) = 2 + 2 * (k + 1) by omega, pow_add]
    ring

/-- Exact geometric-ratio closed form (Section 4, ``) for the variance
recurrence when `A ≠ 1` and `A ≠ -1`. -/
theorem v_recurrence_closed_form {A B αq βq mTilde0 : ℝ} (hA1 : A ≠ 1) (hAm1 : A ≠ -1)
    {v qVar : ℕ → ℝ} (hv : ∀ n, v (n + 1) = A ^ 2 * v n + B ^ 2 * qVar n)
    (hq : ∀ n, qVar n = αq * A ^ n * mTilde0 + βq) (n : ℕ) :
    v (n + 1) =
      A ^ (2 * (n + 1)) * v 0 +
        αq * mTilde0 * B ^ 2 * A ^ n * (1 - A ^ (n + 1)) / (1 - A) +
        βq * B ^ 2 * (1 - A ^ (2 * (n + 1))) / (1 - A ^ 2) := by
  rw [v_recurrence_sum_form hv hq n]
  have h1mA : 1 - A ≠ 0 := sub_ne_zero.mpr (Ne.symm hA1)
  have h1mA2 : 1 - A ^ 2 ≠ 0 := by
    rw [show 1 - A ^ 2 = (1 - A) * (1 + A) by ring]
    exact mul_ne_zero h1mA (fun h ↦ hAm1 (by linarith))
  have hs1 : ∑ k ∈ Finset.range (n + 1), A ^ (n + k) =
      A ^ n * (1 - A ^ (n + 1)) / (1 - A) := by
    have hfactor : ∑ k ∈ Finset.range (n + 1), A ^ (n + k) =
        A ^ n * ∑ k ∈ Finset.range (n + 1), A ^ k := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ pow_add A n k
    rw [hfactor, geom_sum_eq hA1]; field_simp [h1mA]; ring
  have hs2 : ∑ k ∈ Finset.range (n + 1), A ^ (2 * k) =
      (1 - A ^ (2 * (n + 1))) / (1 - A ^ 2) := by
    have hA2_ne : A ^ 2 ≠ 1 := fun h ↦ h1mA2 (sub_eq_zero.mpr h.symm)
    have hfactor : ∑ k ∈ Finset.range (n + 1), A ^ (2 * k) =
        ∑ k ∈ Finset.range (n + 1), (A ^ 2) ^ k :=
      Finset.sum_congr rfl fun k _ ↦ pow_mul A 2 k
    rw [hfactor, geom_sum_eq hA2_ne, ← pow_mul]; field_simp [h1mA2]; ring
  rw [hs1, hs2]; field_simp [h1mA, h1mA2]

/-- Convergence of the forced variance recurrence (Section 4, ``) when
`|A| < 1`: `v n → B² βq / (1 - A²)`. -/
theorem tendsto_variance_recurrence {A B αq βq mTilde0 : ℝ} (hA : |A| < 1)
    {v qVar : ℕ → ℝ} (hv : ∀ n, v (n + 1) = A ^ 2 * v n + B ^ 2 * qVar n)
    (hq : ∀ n, qVar n = αq * A ^ n * mTilde0 + βq) :
    Tendsto v atTop (𝓝 (B ^ 2 * βq / (1 - A ^ 2))) := by
  have hA1 : A ≠ 1 := fun h ↦ by simp [h] at hA
  have hAm1 : A ≠ -1 := fun h ↦ by simp [h] at hA
  have hA2_abs : |A ^ 2| < 1 := by rw [abs_pow]; nlinarith [abs_nonneg A]
  have hpow1 : Tendsto (fun n : ℕ ↦ A ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_abs_lt_one hA
  have hpow1_succ : Tendsto (fun n : ℕ ↦ A ^ (n + 1)) atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat 1).mpr hpow1
  have hpow2_succ : Tendsto (fun n : ℕ ↦ A ^ (2 * (n + 1))) atTop (𝓝 0) := by
    simpa [pow_mul] using
      (tendsto_add_atTop_iff_nat 1).mpr (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hA2_abs)
  have hterm1 : Tendsto (fun n : ℕ ↦ A ^ (2 * (n + 1)) * v 0) atTop (𝓝 0) := by
    simpa using hpow2_succ.mul_const (v 0)
  have hterm2 : Tendsto (fun n : ℕ ↦
      αq * mTilde0 * B ^ 2 * A ^ n * (1 - A ^ (n + 1)) / (1 - A)) atTop (𝓝 0) := by
    have hnum := (hpow1.const_mul (αq * mTilde0 * B ^ 2)).mul
      ((tendsto_const_nhds (x := (1 : ℝ))).sub hpow1_succ)
    simpa [mul_zero, zero_div] using hnum.div_const (1 - A)
  have hterm3 : Tendsto (fun n : ℕ ↦ βq * B ^ 2 * (1 - A ^ (2 * (n + 1))) / (1 - A ^ 2))
      atTop (𝓝 (B ^ 2 * βq / (1 - A ^ 2))) := by
    have hnum := ((tendsto_const_nhds (x := (1 : ℝ))).sub hpow2_succ).const_mul (βq * B ^ 2)
    simpa [mul_one, mul_comm] using hnum.div_const (1 - A ^ 2)
  have hsucc : Tendsto (fun n : ℕ ↦ v (n + 1)) atTop (𝓝 (B ^ 2 * βq / (1 - A ^ 2))) := by
    have hsum := (hterm1.add hterm2).add hterm3
    rw [zero_add, zero_add] at hsum
    exact hsum.congr fun n ↦ (v_recurrence_closed_form hA1 hAm1 hv hq n).symm
  exact (tendsto_add_atTop_iff_nat 1).mp hsucc

/-- Boundedness (absolute stability) of the forced variance recurrence when `|A| < 1`. -/
theorem bounded_variance_recurrence {A B αq βq mTilde0 : ℝ} (hA : |A| < 1)
    {v qVar : ℕ → ℝ} (hv : ∀ n, v (n + 1) = A ^ 2 * v n + B ^ 2 * qVar n)
    (hq : ∀ n, qVar n = αq * A ^ n * mTilde0 + βq) :
    ∃ C : ℝ, ∀ n, |v n| ≤ C := by
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp (tendsto_variance_recurrence hA hv hq)) 1 zero_lt_one
  let L : ℝ := B ^ 2 * βq / (1 - A ^ 2)
  let M : ℝ := (Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩
    fun n ↦ |v n|
  refine ⟨max M (|L| + 1), fun n ↦ ?_⟩
  rcases le_or_gt N n with hn | hn
  · have hdist : |v n - L| < 1 := by simpa [Real.dist_eq] using hN n hn
    have hle : |v n| ≤ |L| + 1 :=
      (abs_add_le (v n - L) L).trans' (by ring_nf; rfl) |>.trans (by linarith)
    exact le_trans hle (le_max_right _ _)
  · exact le_trans (Finset.le_sup' (fun k ↦ |v k|) (Finset.mem_range.mpr (Nat.lt_succ_of_lt hn)))
      (le_max_left _ _)

/-- Convergence of the postprocessed variance sequence `vPost n = v n + α² qVar n`
(Section 4, ``, ``) when `|A| < 1`. -/
theorem tendsto_post_variance_recurrence {A B α αq βq mTilde0 : ℝ} (hA : |A| < 1)
    {v qVar vPost : ℕ → ℝ} (hv : ∀ n, v (n + 1) = A ^ 2 * v n + B ^ 2 * qVar n)
    (hq : ∀ n, qVar n = αq * A ^ n * mTilde0 + βq)
    (hpost : ∀ n, vPost n = v n + α ^ 2 * qVar n) :
    Tendsto vPost atTop (𝓝 ((B ^ 2 + α ^ 2 * (1 - A ^ 2)) * βq / (1 - A ^ 2))) := by
  have hv_lim := tendsto_variance_recurrence hA hv hq
  have hq_lim : Tendsto qVar atTop (𝓝 βq) := by
    have h1 : Tendsto (fun n : ℕ ↦ αq * A ^ n * mTilde0) atTop (𝓝 0) := by
      simpa using ((tendsto_pow_atTop_nhds_zero_of_abs_lt_one hA).const_mul αq).mul_const mTilde0
    simpa [zero_add] using (h1.add_const βq).congr fun n ↦ (hq n).symm
  have hcomb := hv_lim.add (hq_lim.const_mul (α ^ 2))
  have h1mA2 : 1 - A ^ 2 ≠ 0 := by
    have hsq : A ^ 2 < 1 := by rw [← sq_abs]; nlinarith [abs_nonneg A]
    linarith
  have hlim_eq : B ^ 2 * βq / (1 - A ^ 2) + α ^ 2 * βq =
      (B ^ 2 + α ^ 2 * (1 - A ^ 2)) * βq / (1 - A ^ 2) := by
    field_simp [h1mA2]
  rw [hlim_eq] at hcomb
  exact hcomb.congr fun n ↦ (hpost n).symm

/-- Noise variance decomposition for the reversible isomerization system
(Section 4, ``): for `0 < c₁ + c₂`,
`c₁ m τ + c₂ (XT - m) τ = (c₁ - c₂) (m - E[X_∞]) τ - 2 (τ λ) Var(X_∞)`. -/
theorem reversibleIsomerization_noise_variance_decomp {c₁ c₂ : ℝ} (hsum : 0 < c₁ + c₂)
    (XT m τ : ℝ) :
    c₁ * m * τ + c₂ * (XT - m) * τ =
      (c₁ - c₂) * (m - stationaryMean c₁ c₂ XT) * τ -
        2 * (τ * reversibleIsomerizationLambda c₁ c₂) * stationaryVariance c₁ c₂ XT := by
  rw [stationaryMean_def, stationaryVariance_def, reversibleIsomerizationLambda_def]
  have habs : |-(c₁ + c₂)| = c₁ + c₂ := by rw [abs_neg, abs_of_pos hsum]
  rw [habs]; field_simp [ne_of_gt hsum]; ring

/-- Combined scalar long-time stability and invariant-measure amplification theorem for the
reversible isomerization recurrence (Section 4, ``,
``) under `τ ρ ≤ β s²`, `τ > 0`, `c₁ + c₂ > 0`, and `ε > 0`. -/
theorem reversibleIsomerization_scalar_limits {s : ℕ} (hs : 1 ≤ s) {ε τ c₁ c₂ XT α : ℝ}
    (hε : 0 < ε) (hτ : 0 < τ) (hsum : 0 < c₁ + c₂)
    (hcfl : τ * |reversibleIsomerizationLambda c₁ c₂| ≤ rkcBeta ε * (s : ℝ) ^ 2)
    {m v qVar vPost : ℕ → ℝ}
    (hm : ∀ n, m (n + 1) - stationaryMean c₁ c₂ XT =
      stabA s ε (τ * reversibleIsomerizationLambda c₁ c₂) * (m n - stationaryMean c₁ c₂ XT))
    (hq : ∀ n, qVar n = c₁ * m n * τ + c₂ * (XT - m n) * τ)
    (hv : ∀ n, v (n + 1) =
      stabA s ε (τ * reversibleIsomerizationLambda c₁ c₂) ^ 2 * v n +
        stabB s ε (τ * reversibleIsomerizationLambda c₁ c₂) ^ 2 * qVar n)
    (hpost : ∀ n, vPost n = v n + α ^ 2 * qVar n) :
    let z : ℝ := τ * reversibleIsomerizationLambda c₁ c₂
    Tendsto m atTop (𝓝 (stationaryMean c₁ c₂ XT)) ∧
      Tendsto v atTop (𝓝 (varianceAmpC s ε z * stationaryVariance c₁ c₂ XT)) ∧
      Tendsto vPost atTop (𝓝 (postVarianceAmpCBar s ε α z * stationaryVariance c₁ c₂ XT)) := by
  dsimp only
  set z : ℝ := τ * reversibleIsomerizationLambda c₁ c₂
  have hz_def : z = τ * reversibleIsomerizationLambda c₁ c₂ := rfl
  have habs_lam : |reversibleIsomerizationLambda c₁ c₂| = c₁ + c₂ := by
    rw [reversibleIsomerizationLambda_def, abs_neg, abs_of_pos hsum]
  have hz_neg : z < 0 := by rw [hz_def, reversibleIsomerizationLambda_def]; nlinarith
  have hz_low : -rkcStabilityLimit s ε < z := by
    have hlt := rkcBeta_mul_sq_lt_rkcStabilityLimit hs hε
    have hz_eq : z = -(τ * |reversibleIsomerizationLambda c₁ c₂|) := by
      rw [habs_lam, hz_def, reversibleIsomerizationLambda_def]; ring
    linarith
  have hA_lt : |stabA s ε z| < 1 := by
    rw [stabA_def]
    exact abs_rkcStabilityPoly_lt_one hs hε ⟨hz_low, hz_neg⟩
  have h1mA2 : 1 - stabA s ε z ^ 2 ≠ 0 := by
    have hsq : stabA s ε z ^ 2 < 1 := by
      rw [← sq_abs]; nlinarith [abs_nonneg (stabA s ε z)]
    linarith
  have hq_form : ∀ n, qVar n =
      ((c₁ - c₂) * τ) * stabA s ε z ^ n * (m 0 - stationaryMean c₁ c₂ XT) +
        (-2 * z * stationaryVariance c₁ c₂ XT) := fun n ↦ by
    rw [hq n, reversibleIsomerization_noise_variance_decomp hsum, m_recurrence_closed_form hm n]
    ring
  refine ⟨tendsto_mean_recurrence hA_lt hm, ?_, ?_⟩
  · have hv_lim := tendsto_variance_recurrence hA_lt hv hq_form
    have heq : stabB s ε z ^ 2 * (-2 * z * stationaryVariance c₁ c₂ XT) /
        (1 - stabA s ε z ^ 2) =
        varianceAmpC s ε z * stationaryVariance c₁ c₂ XT := by
      rw [varianceAmpC_def]; field_simp [h1mA2]
    rwa [heq] at hv_lim
  · have hp_lim := tendsto_post_variance_recurrence hA_lt hv hq_form hpost
    have heq : (stabB s ε z ^ 2 + α ^ 2 * (1 - stabA s ε z ^ 2)) *
        (-2 * z * stationaryVariance c₁ c₂ XT) / (1 - stabA s ε z ^ 2) =
        postVarianceAmpCBar s ε α z * stationaryVariance c₁ c₂ XT := by
      rw [postVarianceAmpCBar_def, varianceAmpC_def]; field_simp [h1mA2]; ring
    rwa [heq] at hp_lim

/-- Irreversible mean-square stability corollary (Section 4, `c₂ = 0`, `c₁ > 0`): under
`τ ρ ≤ β s²`, `τ > 0`, and `ε > 0`, both the mean and the variance converge to `0`. -/
theorem reversibleIsomerization_mean_square_stable {s : ℕ} (hs : 1 ≤ s) {ε τ c₁ XT α : ℝ}
    (hε : 0 < ε) (hτ : 0 < τ) (hc₁ : 0 < c₁)
    (hcfl : τ * |reversibleIsomerizationLambda c₁ 0| ≤ rkcBeta ε * (s : ℝ) ^ 2)
    {m v qVar vPost : ℕ → ℝ}
    (hm : ∀ n, m (n + 1) - stationaryMean c₁ 0 XT =
      stabA s ε (τ * reversibleIsomerizationLambda c₁ 0) * (m n - stationaryMean c₁ 0 XT))
    (hq : ∀ n, qVar n = c₁ * m n * τ + 0 * (XT - m n) * τ)
    (hv : ∀ n, v (n + 1) =
      stabA s ε (τ * reversibleIsomerizationLambda c₁ 0) ^ 2 * v n +
        stabB s ε (τ * reversibleIsomerizationLambda c₁ 0) ^ 2 * qVar n)
    (hpost : ∀ n, vPost n = v n + α ^ 2 * qVar n) :
    Tendsto m atTop (𝓝 0) ∧ Tendsto v atTop (𝓝 0) ∧ Tendsto vPost atTop (𝓝 0) := by
  have hlim := reversibleIsomerization_scalar_limits hs hε hτ (by linarith) hcfl hm hq hv hpost
  have hm0 : stationaryMean c₁ 0 XT = 0 := by simp [stationaryMean_def]
  have hv0 : stationaryVariance c₁ 0 XT = 0 := by simp [stationaryVariance_def]
  simpa [hm0, hv0] using hlim

end Papers.arxiv_2106_09339
