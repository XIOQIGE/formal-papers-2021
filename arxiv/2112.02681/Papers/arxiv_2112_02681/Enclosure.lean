module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Bogoya, S. M. Grudsky, S.
   Serra-Capizzano, C. Tablino-Possio, "Fine spectral estimates with applications to the
   optimally fast solution of large FDE linear systems", arXiv:2112.02681,
   https://arxiv.org/abs/2112.02681. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_02681.LowerBound
public import Papers.arxiv_2112_02681.UpperBound

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Certified Constant Bounds and Two-Sided Eigenvalue Enclosure (`arXiv:2112.02681`)

This module formalizes certified rational quadrature bounds for the upper-bound constants
`SpectralFDE.k1Exact` and `SpectralFDE.k1`, together with the combined two-sided asymptotic
enclosure from Section 2 of M. Bogoya, S. M. Grudsky, S. Serra-Capizzano, and C. Tablino-Possio,
*Fine spectral estimates with applications to the optimally fast solution of large FDE linear
systems* (`FirstEigenvaluePP.tex`, lines 268–274 and 376–378):

1. **Certified quadrature bounds**:
   piecewise rational majorization and tail integration on `(0, ∞)` establish
   `∫ u in Ioi 0, numIntegrand u ≤ 324 / 1000` (`SpectralFDE.integral_numIntegrand_Ioi_le`),
   hence `k1Exact < 9` (`SpectralFDE.k1Exact_lt_nine`); rational minorization on `[0, π]`
   establishes `26 / 1000 ≤ ∫ u in 0..π, denomIntegrand u`
   (`SpectralFDE.integral_denomIntegrand_Icc_ge`), hence `k1 < 12.5` (`SpectralFDE.k1_lt_12_5`)
   and `k1 < 12.9301` (`SpectralFDE.k1_lt_12_9301`).
2. **Numerical separation witness (`SpectralFDE.counterexample_line273_k1_approx`)**:
   jointly witnesses `0 < k1Exact < 9`, `k1 < 12.5 < 12.9301`, and `k1Exact < k1`, quantifying the
   discrepancy with the `12.9301` approximation stated on lines 273 and 377.
3. **Combined two-sided enclosure and `Fin 2` non-vacuity witness**:
   combines `SpectralFDE.th_lbound` with `SpectralFDE.nat_mul_minEigenvalue_anMatrix_le_exact` to
   obtain `k2 - C₂ / n ≤ n * λ_min(A_n) ≤ k1Exact + C₁ / n`
   (`SpectralFDE.two_sided_minEigenvalue_enclosure`), the literal `k1` enclosure
   (`SpectralFDE.two_sided_minEigenvalue_enclosure_literal`), eventual numerical enclosures
   (`2.25 < n * λ_min(A_n) < 9` and `< 12.9301`), and the concrete `2 × 2` witness
   `SpectralFDE.two_sided_minEigenvalue_enclosure_two`.

## Main declarations

- `SpectralFDE.integral_numIntegrand_Ioi_le`, `SpectralFDE.k1Exact_lt_nine`,
  `SpectralFDE.integral_denomIntegrand_Icc_ge`, `SpectralFDE.k1_lt_12_5`,
  `SpectralFDE.k1_lt_12_9301`, `SpectralFDE.counterexample_line273_k1_approx`.
- `SpectralFDE.two_sided_minEigenvalue_enclosure`,
  `SpectralFDE.two_sided_minEigenvalue_enclosure_literal`,
  `SpectralFDE.two_sided_minEigenvalue_enclosure_eventually_lt_nine`,
  `SpectralFDE.two_sided_minEigenvalue_enclosure_eventually`,
  `SpectralFDE.two_sided_minEigenvalue_enclosure_two`.

## Source correspondence

`FirstEigenvaluePP.tex`, Section 2 (`\label{sc:setting-sol}`,
lines 268–274 and 376–378):
- Lines 272–273 (`\label{th:UBound}`): `SpectralFDE.k1Exact_lt_nine`, `SpectralFDE.k1_lt_12_5`,
  `SpectralFDE.k1_lt_12_9301`, `SpectralFDE.counterexample_line273_k1_approx`.
- Lines 376–378: `SpectralFDE.two_sided_minEigenvalue_enclosure`,
  `SpectralFDE.two_sided_minEigenvalue_enclosure_literal`,
  `SpectralFDE.two_sided_minEigenvalue_enclosure_eventually_lt_nine`,
  `SpectralFDE.two_sided_minEigenvalue_enclosure_eventually`,
  `SpectralFDE.two_sided_minEigenvalue_enclosure_two`.

-/

@[expose] public section

open MeasureTheory Set
open scoped Matrix

namespace Papers.arxiv_2112_02681

/-! ### Certified Rational Quadrature Bounds for `k1Exact` and `k1` -/

section CertifiedBounds

private lemma one_sub_sq_div_six_le_sinc (x : ℝ) : 1 - x ^ 2 / 6 ≤ Real.sinc x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · wlog hx_pos : 0 < x generalizing x
    · have hneg :=
        this (-x) (neg_ne_zero.mpr hx) (neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt hx_pos) hx))
      simpa only [neg_sq, Real.sinc_neg] using hneg
    rw [Real.sinc_of_ne_zero hx, le_div_iff₀ hx_pos]
    calc (1 - x ^ 2 / 6) * x = x - x ^ 3 / 6 := by ring
      _ ≤ Real.sin x := Real.sin_ge_sub_cube hx_pos.le

private lemma integral_inv_add_sq {a b c : ℝ} (hc : 0 < c) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∫ u in a..b, ((u + c) ^ 2)⁻¹ = (a + c)⁻¹ - (b + c)⁻¹ := by
  let F : ℝ → ℝ := fun u ↦ -(u + c)⁻¹
  have hderiv : ∀ x ∈ Set.uIcc a b, HasDerivAt F (((x + c) ^ 2)⁻¹) x := by
    intro x hx
    have hxc : x + c ≠ 0 := by
      rcases Set.mem_uIcc.mp hx with h | h <;> linarith
    have hd := ((hasDerivAt_id' x).add_const c).inv hxc
    convert hd.neg using 1
    simp [neg_div, one_div]
  have hcont : ContinuousOn (fun x ↦ ((x + c) ^ 2)⁻¹) (Set.uIcc a b) := by
    refine ContinuousOn.inv₀ (((continuous_id.add continuous_const).pow 2).continuousOn) ?_
    intro x hx
    exact pow_ne_zero 2 (by rcases Set.mem_uIcc.mp hx with h | h <;> linarith)
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable)
  dsimp only [F] at hint
  linarith

private lemma integral_inv_sub_sq_left {a b c : ℝ} (hab : a ≤ b) (hbc : b < c) :
    ∫ u in a..b, ((c - u) ^ 2)⁻¹ = (c - b)⁻¹ - (c - a)⁻¹ := by
  let F : ℝ → ℝ := fun u ↦ (c - u)⁻¹
  have hderiv : ∀ x ∈ Set.uIcc a b, HasDerivAt F (((c - x) ^ 2)⁻¹) x := by
    intro x hx
    rw [Set.uIcc_of_le hab] at hx
    have hcx : c - x ≠ 0 := by linarith [hx.2]
    have hd_sub : HasDerivAt (fun t : ℝ ↦ c - t) (-1) x :=
      (hasDerivAt_id' x).const_sub c
    have hd := hd_sub.inv hcx
    convert hd using 1
    simp [one_div]
  have hcont : ContinuousOn (fun x ↦ ((c - x) ^ 2)⁻¹) (Set.uIcc a b) := by
    rw [Set.uIcc_of_le hab]
    refine ContinuousOn.inv₀ (((continuous_const.sub continuous_id).pow 2).continuousOn) ?_
    intro x hx
    exact pow_ne_zero 2 (by linarith [hx.2])
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable)

private lemma integral_inv_sub_sq_right {a b c : ℝ} (hca : c < a) (hab : a ≤ b) :
    ∫ u in a..b, ((u - c) ^ 2)⁻¹ = (a - c)⁻¹ - (b - c)⁻¹ := by
  let F : ℝ → ℝ := fun u ↦ -(u - c)⁻¹
  have hderiv : ∀ x ∈ Set.uIcc a b, HasDerivAt F (((x - c) ^ 2)⁻¹) x := by
    intro x hx
    rw [Set.uIcc_of_le hab] at hx
    have hxc : x - c ≠ 0 := by linarith [hx.1]
    have hd := ((hasDerivAt_id' x).sub_const c).inv hxc
    convert hd.neg using 1
    simp [neg_div, one_div]
  have hcont : ContinuousOn (fun x ↦ ((x - c) ^ 2)⁻¹) (Set.uIcc a b) := by
    rw [Set.uIcc_of_le hab]
    refine ContinuousOn.inv₀ (((continuous_id.sub continuous_const).pow 2).continuousOn) ?_
    intro x hx
    exact pow_ne_zero 2 (by linarith [hx.1])
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable)
  dsimp only [F] at hint
  linarith

private lemma integral_Ioi_inv_sub_sq {b c : ℝ} (hcb : c < b) :
    ∫ u in Set.Ioi b, ((u - c) ^ 2)⁻¹ = (b - c)⁻¹ := by
  have hint : IntegrableOn (fun u : ℝ ↦ ((u - c) ^ 2)⁻¹) (Set.Ioi b) := by
    have hrpow := integrableOn_add_rpow_Ioi_of_lt (a := (-2 : ℝ)) (c := b) (m := -c)
      (by norm_num) (by linarith)
    have hae : (fun u : ℝ ↦ (u + (-c)) ^ (-2 : ℝ)) =ᵐ[volume.restrict (Set.Ioi b)]
        fun u : ℝ ↦ ((u - c) ^ 2)⁻¹ := by
      refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun u hu ↦ ?_)
      have hu_pos : 0 < u - c := by linarith [Set.mem_Ioi.mp hu]
      have hsq : u + (-c) = u - c := (sub_eq_add_neg u c).symm
      dsimp only
      rw [hsq, Real.rpow_neg hu_pos.le, Real.rpow_two]
    exact MeasureTheory.Integrable.congr hrpow hae
  have hderiv : ∀ x ∈ Set.Ici b, HasDerivAt (fun u ↦ -(u - c)⁻¹) (((x - c) ^ 2)⁻¹) x := by
    intro x hx
    have hxc : x - c ≠ 0 := by linarith [Set.mem_Ici.mp hx]
    have hd := ((hasDerivAt_id' x).sub_const c).inv hxc
    convert hd.neg using 1
    simp [neg_div, one_div]
  have htend : Filter.Tendsto (fun u : ℝ ↦ -(u - c)⁻¹) Filter.atTop (nhds 0) := by
    have hadd : Filter.Tendsto (fun u : ℝ ↦ u - c) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_add_const_right _ (-c) Filter.tendsto_id
    convert hadd.inv_tendsto_atTop.neg using 1
    simp
  have hres := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend
  linarith

private def piLoQ : ℚ := 31415 / 10000
private def piHiQ : ℚ := 31416 / 10000

private def logRatLo (p2 p3 p5 : ℤ) : ℚ :=
  p2 * (if 0 ≤ p2 then 693 / 1000 else 694 / 1000) +
    p3 * (if 0 ≤ p3 then 1098 / 1000 else 1099 / 1000) +
    p5 * (if 0 ≤ p5 then 1609 / 1000 else 1610 / 1000)

private def gRatUB (b : ℚ) (p2 p3 p5 : ℤ) : ℚ :=
  if b ≤ 1 then b else (b ^ 2 - b) / logRatLo p2 p3 p5

private def numSegUB (seg : ℚ × ℚ × ℤ × ℤ × ℤ) : ℚ :=
  let (a, b, p2, p3, p5) := seg
  gRatUB b p2 p3 p5 *
    (if b ≤ 1 then
      (1 / (piLoQ + a) ^ 2) * (1 / (piLoQ - b) - 1 / (piLoQ - a))
    else if a < 5 then
      (1 / 4) * (1 / (a + piLoQ) - 1 / (b + piLoQ))
    else
      (1 / (piLoQ + a) ^ 2) * (1 / (a - piHiQ) - 1 / (b - piHiQ)))

private def numSegs : List (ℚ × ℚ × ℤ × ℤ × ℤ) :=
  [ (0, 1/2, -1, 0, 0), (1/2, 1, 0, 0, 0), (1, 5/4, -2, 0, 1),
    (5/4, 3/2, -1, 1, 0), (3/2, 2, 1, 0, 0), (2, 5/2, -1, 0, 1),
    (5/2, 3, 0, 1, 0), (3, 18/5, 1, 2, -1), (18/5, 4, 2, 0, 0),
    (4, 9/2, -1, 2, 0), (9/2, 5, 0, 0, 1), (5, 6, 1, 1, 0),
    (6, 15/2, -1, 1, 1), (15/2, 9, 0, 2, 0), (9, 10, 1, 0, 1),
    (10, 12, 2, 1, 0), (12, 15, 0, 1, 1), (15, 18, 1, 2, 0),
    (18, 24, 3, 1, 0), (24, 32, 5, 0, 0), (32, 48, 4, 1, 0),
    (48, 64, 6, 0, 0), (64, 96, 5, 1, 0), (96, 128, 7, 0, 0),
    (128, 192, 6, 1, 0) ]

private def numTotalUB : ℚ :=
  (numSegs.map numSegUB).sum + (1 / logRatLo 6 1 0) * (1 / (192 - piHiQ))

private lemma numTotalUB_le : numTotalUB ≤ 324 / 1000 := by
  dsimp only [numTotalUB, numSegs, List.map, List.sum_cons, List.sum_nil,
    numSegUB, gRatUB, logRatLo, piLoQ, piHiQ]
  norm_num

private lemma ratCast_mul_ite (p : ℤ) (a b : ℚ) :
    (((p : ℚ) * if 0 ≤ p then a else b : ℚ) : ℝ) =
      (p : ℝ) * if 0 ≤ p then (a : ℝ) else (b : ℝ) := by
  split_ifs <;> push_cast <;> rfl

private lemma logRatLo_le_log {b : ℚ} {p2 p3 p5 : ℤ} (hb : (2 : ℚ) ^ p2 * 3 ^ p3 * 5 ^ p5 = b) :
    (logRatLo p2 p3 p5 : ℝ) ≤ Real.log (b : ℝ) := by
  have hb_real : (b : ℝ) = (2 : ℝ) ^ p2 * (3 : ℝ) ^ p3 * (5 : ℝ) ^ p5 := by
    rw [← hb]
    push_cast
    rfl
  have hlog_eq : Real.log (b : ℝ) =
      (p2 : ℝ) * Real.log 2 + (p3 : ℝ) * Real.log 3 + (p5 : ℝ) * Real.log 5 := by
    rw [hb_real, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_zpow, Real.log_zpow, Real.log_zpow]
  have h2lo : (693 / 1000 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have h2hi : Real.log 2 ≤ (694 / 1000 : ℝ) := by linarith [Real.log_two_lt_d9]
  have h3lo : (1098 / 1000 : ℝ) ≤ Real.log 3 := by linarith [Real.log_three_gt_d9]
  have h3hi : Real.log 3 ≤ (1099 / 1000 : ℝ) := by linarith [Real.log_three_lt_d9]
  have h5lo : (1609 / 1000 : ℝ) ≤ Real.log 5 := by linarith [Real.log_five_gt_d9]
  have h5hi : Real.log 5 ≤ (1610 / 1000 : ℝ) := by linarith [Real.log_five_lt_d9]
  have hterm : ∀ (p : ℤ) (lo hi val : ℝ), lo ≤ val → val ≤ hi →
      (p : ℝ) * (if 0 ≤ p then lo else hi) ≤ (p : ℝ) * val := by
    intro p lo hi val hlo hhi
    split_ifs with hp
    · exact mul_le_mul_of_nonneg_left hlo (by exact_mod_cast hp)
    · have hp_neg : (p : ℝ) ≤ 0 := by exact_mod_cast (by omega : p ≤ 0)
      exact mul_le_mul_of_nonpos_left hhi hp_neg
  have h_all := add_le_add (add_le_add (hterm p2 _ _ _ h2lo h2hi) (hterm p3 _ _ _ h3lo h3hi))
    (hterm p5 _ _ _ h5lo h5hi)
  rw [← hlog_eq] at h_all
  have hcast : (logRatLo p2 p3 p5 : ℝ) =
      (p2 : ℝ) * (if 0 ≤ p2 then (693 / 1000 : ℝ) else 694 / 1000) +
        (p3 : ℝ) * (if 0 ≤ p3 then (1098 / 1000 : ℝ) else 1099 / 1000) +
        (p5 : ℝ) * (if 0 ≤ p5 then (1609 / 1000 : ℝ) else 1610 / 1000) := by
    dsimp only [logRatLo]
    rw [Rat.cast_add, Rat.cast_add, ratCast_mul_ite, ratCast_mul_ite, ratCast_mul_ite]
    norm_num
  exact hcast.le.trans h_all

private lemma gAux_le_gRatUB {b : ℚ} {p2 p3 p5 : ℤ} (hb0 : 0 ≤ b)
    (hb : b ≤ 1 ∨
      ((2 : ℚ) ^ p2 * 3 ^ p3 * 5 ^ p5 = b ∧ 1 < b ∧ 0 < logRatLo p2 p3 p5)) :
    gAux (b : ℝ) ≤ (gRatUB b p2 p3 p5 : ℝ) := by
  dsimp only [gRatUB]
  split_ifs with hle
  · exact gAux_le_self_of_nonneg_le_one (by exact_mod_cast hb0) (by exact_mod_cast hle)
  · rcases hb with hbad | ⟨hpow, hgt, hlog_pos⟩
    · exact (hle hbad).elim
    · have hlog_le := logRatLo_le_log hpow
      have hlpos : (0 : ℝ) < (logRatLo p2 p3 p5 : ℝ) := by exact_mod_cast hlog_pos
      have hb_real : (1 : ℝ) < (b : ℝ) := by exact_mod_cast hgt
      have hnum_nn : 0 ≤ (b : ℝ) ^ 2 - (b : ℝ) := by nlinarith
      rw [gAux_apply_pos (zero_lt_one.trans hb_real) hb_real.ne']
      push_cast
      exact div_le_div_of_nonneg_left hnum_nn hlpos hlog_le

private lemma interval_num_sinc_ub {a b : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b) :
    ∫ u in a..b, numIntegrand u ≤
      gAux b * ((1 / 4 : ℝ) * (1 / (a + 3.1415) - 1 / (b + 3.1415))) := by
  have hb0 : 0 ≤ b := ha0.trans hab
  have hpi_lo : (3.1415 : ℝ) ≤ Real.pi := Real.pi_gt_d4.le
  rw [intervalIntegral.integral_congr_ae (numIntegrand_ae_eq_uIoc ha0 hb0)]
  have hker_int : IntervalIntegrable
      (fun u ↦ gAux u * (simpleLoopLimitKernel u / (8 * Real.pi ^ 2))) volume a b := by
    have hsub : Set.uIcc a b ⊆ Set.Ici 0 := fun u hu ↦ by
      rcases Set.mem_uIcc.mp hu with h | h <;> exact Set.mem_Ici.mpr (by linarith [ha0, hb0, h.1])
    exact ((continuous_gAux.continuousOn).mul
      ((continuousOn_simpleLoopLimitKernel.mono hsub).div_const _)).intervalIntegrable
  have hbound_int :
      IntervalIntegrable (fun u ↦ gAux b * ((1 / 4 : ℝ) * ((u + 3.1415) ^ 2)⁻¹)) volume a b := by
    have hcont : ContinuousOn (fun u ↦ gAux b * ((1 / 4 : ℝ) * ((u + 3.1415) ^ 2)⁻¹))
        (Set.uIcc a b) := by
      refine continuousOn_const.mul (continuousOn_const.mul (ContinuousOn.inv₀
        (((continuous_id.add continuous_const).pow 2).continuousOn) fun u hu ↦ ?_))
      rw [Set.uIcc_of_le hab] at hu
      exact pow_ne_zero 2 (by linarith [ha0, hu.1])
    exact hcont.intervalIntegrable
  have hmono := intervalIntegral.integral_mono_on hab hker_int hbound_int fun u hu ↦ ?_
  · rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_inv_add_sq (by norm_num) ha0 hb0] at hmono
    simpa only [one_div] using hmono
  · have hg : gAux u ≤ gAux b :=
      monotoneOn_gAux (Set.mem_Ici.mpr (ha0.trans hu.1)) (Set.mem_Ici.mpr hb0) hu.2
    have hsinc : Real.sinc ((u - Real.pi) / 2) ^ 2 ≤ 1 := by
      have h1 := Real.abs_sinc_le_one ((u - Real.pi) / 2)
      nlinarith [abs_nonneg (Real.sinc ((u - Real.pi) / 2)),
        sq_abs (Real.sinc ((u - Real.pi) / 2))]
    have hu_nn : 0 ≤ u := ha0.trans hu.1
    have hker :
        simpleLoopLimitKernel u / (8 * Real.pi ^ 2) ≤ (1 / 4 : ℝ) * ((u + 3.1415) ^ 2)⁻¹ := by
      rw [simpleLoopLimitKernel_def]
      have hpi_ne : 8 * Real.pi ^ 2 ≠ 0 := by positivity [Real.pi_ne_zero]
      have hden_le : (u + 3.1415) ^ 2 ≤ (u + Real.pi) ^ 2 := by
        gcongr
      calc 2 * Real.pi ^ 2 * Real.sinc ((u - Real.pi) / 2) ^ 2 / (u + Real.pi) ^ 2 /
            (8 * Real.pi ^ 2)
          = Real.sinc ((u - Real.pi) / 2) ^ 2 / (4 * (u + Real.pi) ^ 2) := by
            field_simp [hpi_ne]; ring
        _ ≤ 1 / (4 * (u + Real.pi) ^ 2) :=
            div_le_div_of_nonneg_right hsinc (by positivity)
        _ ≤ (1 / 4 : ℝ) * ((u + 3.1415) ^ 2)⁻¹ := by
            have hle_pos : 0 < 4 * (u + 3.1415) ^ 2 := by positivity
            have hle_inv : (4 * (u + Real.pi) ^ 2)⁻¹ ≤ (4 * (u + 3.1415) ^ 2)⁻¹ :=
              inv_anti₀ hle_pos (mul_le_mul_of_nonneg_left hden_le zero_le_four)
            calc 1 / (4 * (u + Real.pi) ^ 2) = (4 * (u + Real.pi) ^ 2)⁻¹ := one_div _
              _ ≤ (4 * (u + 3.1415) ^ 2)⁻¹ := hle_inv
              _ = (1 / 4 : ℝ) * ((u + 3.1415) ^ 2)⁻¹ := by
                  rw [mul_inv, one_div]
    exact mul_le_mul hg hker (div_nonneg (simpleLoopLimitKernel_nonneg u) (by positivity))
      (gAux_nonneg b)

private lemma interval_num_cos_left_ub {a b : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b) (hb : b < 3.1415) :
    ∫ u in a..b, numIntegrand u ≤
      gAux b * ((1 / (3.1415 + a) ^ 2) * (1 / (3.1415 - b) - 1 / (3.1415 - a))) := by
  have hpi_lo : (3.1415 : ℝ) ≤ Real.pi := Real.pi_gt_d4.le
  have hb_pi : b < Real.pi := hb.trans_le hpi_lo
  have hcont_num : ContinuousOn numIntegrand (Set.uIcc a b) := by
    rw [Set.uIcc_of_le hab]
    refine continuous_gAux.continuousOn.mul (ContinuousOn.div
      ((Real.continuous_cos.comp (continuous_id.div_const 2)).pow 2).continuousOn
      (((continuous_pow 2).sub continuous_const).pow 2).continuousOn fun u hu ↦ ?_)
    have hlt : u ^ 2 < Real.pi ^ 2 := by
      have h0 : 0 ≤ u := ha0.trans hu.1
      have hup : u < Real.pi := hu.2.trans_lt hb_pi
      nlinarith
    exact pow_ne_zero 2 (by linarith)
  have hbound_int : IntervalIntegrable
      (fun u ↦ gAux b * ((1 / (3.1415 + a) ^ 2) * ((3.1415 - u) ^ 2)⁻¹)) volume a b := by
    have hcont : ContinuousOn
        (fun u ↦ gAux b * ((1 / (3.1415 + a) ^ 2) * ((3.1415 - u) ^ 2)⁻¹)) (Set.uIcc a b) := by
      rw [Set.uIcc_of_le hab]
      refine continuousOn_const.mul (continuousOn_const.mul (ContinuousOn.inv₀
        (((continuous_const.sub continuous_id).pow 2).continuousOn) fun u hu ↦ ?_))
      exact pow_ne_zero 2 (by linarith [hu.2, hb])
    exact hcont.intervalIntegrable
  have hmono := intervalIntegral.integral_mono_on hab hcont_num.intervalIntegrable hbound_int
    fun u hu ↦ ?_
  · rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_inv_sub_sq_left hab hb] at hmono
    simpa only [one_div] using hmono
  · have hg : gAux u ≤ gAux b :=
      monotoneOn_gAux (Set.mem_Ici.mpr (ha0.trans hu.1)) (Set.mem_Ici.mpr (ha0.trans hab)) hu.2
    have hcos : Real.cos (u / 2) ^ 2 ≤ 1 := Real.cos_sq_le_one _
    have hden_ge : (3.1415 + a) ^ 2 * (3.1415 - u) ^ 2 ≤ (u ^ 2 - Real.pi ^ 2) ^ 2 := by
      have h1 : 3.1415 + a ≤ Real.pi + u := by linarith [hu.1, hpi_lo]
      have h2 : 3.1415 - u ≤ Real.pi - u := by linarith [hpi_lo]
      have h2_nn : 0 ≤ 3.1415 - u := by linarith [hu.2, hb]
      have hprod : (3.1415 + a) * (3.1415 - u) ≤ (Real.pi + u) * (Real.pi - u) :=
        mul_le_mul h1 h2 h2_nn (by linarith [ha0, hpi_lo])
      have hsq := pow_le_pow_left₀ (mul_nonneg (by linarith [ha0]) h2_nn) hprod 2
      rw [mul_pow, mul_pow] at hsq
      have heq : (Real.pi + u) ^ 2 * (Real.pi - u) ^ 2 = (u ^ 2 - Real.pi ^ 2) ^ 2 := by ring
      exact hsq.trans_eq heq
    have hden_pos : 0 < (3.1415 + a) ^ 2 * (3.1415 - u) ^ 2 := by
      have : 0 < 3.1415 - u := by linarith [hu.2, hb]
      have : 0 < 3.1415 + a := by linarith [ha0]
      positivity
    have hden : denomIntegrand u ≤ (1 / (3.1415 + a) ^ 2) * ((3.1415 - u) ^ 2)⁻¹ := by
      rw [denomIntegrand_def]
      calc Real.cos (u / 2) ^ 2 / (u ^ 2 - Real.pi ^ 2) ^ 2
          ≤ 1 / (u ^ 2 - Real.pi ^ 2) ^ 2 :=
            div_le_div_of_nonneg_right hcos (sq_nonneg _)
        _ ≤ 1 / ((3.1415 + a) ^ 2 * (3.1415 - u) ^ 2) :=
            div_le_div_of_nonneg_left zero_le_one hden_pos hden_ge
        _ = (1 / (3.1415 + a) ^ 2) * ((3.1415 - u) ^ 2)⁻¹ := by
            rw [one_div, mul_inv, one_div]
    exact mul_le_mul hg hden (denomIntegrand_nonneg u) (gAux_nonneg b)

private lemma interval_num_cos_right_ub {a b : ℝ} (ha : 3.1416 < a) (hab : a ≤ b) :
    ∫ u in a..b, numIntegrand u ≤
      gAux b * ((1 / (3.1415 + a) ^ 2) * (1 / (a - 3.1416) - 1 / (b - 3.1416))) := by
  have hpi_lo : (3.1415 : ℝ) ≤ Real.pi := Real.pi_gt_d4.le
  have hpi_hi : Real.pi ≤ (3.1416 : ℝ) := Real.pi_lt_d4.le
  have ha0 : 0 ≤ a := by linarith
  have hcont_num : ContinuousOn numIntegrand (Set.uIcc a b) := by
    rw [Set.uIcc_of_le hab]
    refine continuous_gAux.continuousOn.mul (ContinuousOn.div
      ((Real.continuous_cos.comp (continuous_id.div_const 2)).pow 2).continuousOn
      (((continuous_pow 2).sub continuous_const).pow 2).continuousOn fun u hu ↦ ?_)
    have hgt : Real.pi ^ 2 < u ^ 2 := by
      have : Real.pi < u := hpi_hi.trans_lt (ha.trans_le hu.1)
      nlinarith [Real.pi_pos]
    exact pow_ne_zero 2 (by linarith)
  have hbound_int : IntervalIntegrable
      (fun u ↦ gAux b * ((1 / (3.1415 + a) ^ 2) * ((u - 3.1416) ^ 2)⁻¹)) volume a b := by
    have hcont : ContinuousOn
        (fun u ↦ gAux b * ((1 / (3.1415 + a) ^ 2) * ((u - 3.1416) ^ 2)⁻¹)) (Set.uIcc a b) := by
      rw [Set.uIcc_of_le hab]
      refine continuousOn_const.mul (continuousOn_const.mul (ContinuousOn.inv₀
        (((continuous_id.sub continuous_const).pow 2).continuousOn) fun u hu ↦ ?_))
      exact pow_ne_zero 2 (by linarith [ha, hu.1])
    exact hcont.intervalIntegrable
  have hmono := intervalIntegral.integral_mono_on hab hcont_num.intervalIntegrable hbound_int
    fun u hu ↦ ?_
  · rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_inv_sub_sq_right ha hab] at hmono
    simpa only [one_div] using hmono
  · have hg : gAux u ≤ gAux b :=
      monotoneOn_gAux (Set.mem_Ici.mpr (ha0.trans hu.1)) (Set.mem_Ici.mpr (ha0.trans hab)) hu.2
    have hcos : Real.cos (u / 2) ^ 2 ≤ 1 := Real.cos_sq_le_one _
    have hden_ge : (3.1415 + a) ^ 2 * (u - 3.1416) ^ 2 ≤ (u ^ 2 - Real.pi ^ 2) ^ 2 := by
      have h1 : 3.1415 + a ≤ u + Real.pi := by linarith [hu.1, hpi_lo]
      have h2 : u - 3.1416 ≤ u - Real.pi := by linarith [hpi_hi]
      have h2_nn : 0 ≤ u - 3.1416 := by linarith [ha, hu.1]
      have hprod : (3.1415 + a) * (u - 3.1416) ≤ (u + Real.pi) * (u - Real.pi) :=
        mul_le_mul h1 h2 h2_nn (by linarith [ha0, Real.pi_pos])
      have hsq := pow_le_pow_left₀ (mul_nonneg (by linarith [ha0]) h2_nn) hprod 2
      rw [mul_pow, mul_pow] at hsq
      have heq : (u + Real.pi) ^ 2 * (u - Real.pi) ^ 2 = (u ^ 2 - Real.pi ^ 2) ^ 2 := by ring
      exact hsq.trans_eq heq
    have hden_pos : 0 < (3.1415 + a) ^ 2 * (u - 3.1416) ^ 2 := by
      have : 0 < u - 3.1416 := by linarith [ha, hu.1]
      have : 0 < 3.1415 + a := by linarith [ha0]
      positivity
    have hden : denomIntegrand u ≤ (1 / (3.1415 + a) ^ 2) * ((u - 3.1416) ^ 2)⁻¹ := by
      rw [denomIntegrand_def]
      calc Real.cos (u / 2) ^ 2 / (u ^ 2 - Real.pi ^ 2) ^ 2
          ≤ 1 / (u ^ 2 - Real.pi ^ 2) ^ 2 :=
            div_le_div_of_nonneg_right hcos (sq_nonneg _)
        _ ≤ 1 / ((3.1415 + a) ^ 2 * (u - 3.1416) ^ 2) :=
            div_le_div_of_nonneg_left zero_le_one hden_pos hden_ge
        _ = (1 / (3.1415 + a) ^ 2) * ((u - 3.1416) ^ 2)⁻¹ := by
            rw [one_div, mul_inv, one_div]
    exact mul_le_mul hg hden (denomIntegrand_nonneg u) (gAux_nonneg b)

private lemma tail_num_ub :
    ∫ u in Set.Ioi (192 : ℝ), numIntegrand u ≤
      ((1 / (logRatLo 6 1 0 : ℝ)) * (1 / (192 - 3.1416))) := by
  have hlog : (logRatLo 6 1 0 : ℝ) ≤ Real.log 192 := by
    refine logRatLo_le_log (b := 192) ?_
    norm_num
  have hlpos : (0 : ℝ) < (logRatLo 6 1 0 : ℝ) := by
    dsimp only [logRatLo]
    norm_num
  have hbound_int : IntegrableOn
      (fun u : ℝ ↦ (logRatLo 6 1 0 : ℝ)⁻¹ * ((u - 3.1416) ^ 2)⁻¹) (Set.Ioi 192) := by
    have hrpow := integrableOn_add_rpow_Ioi_of_lt (a := (-2 : ℝ)) (c := 192) (m := -3.1416)
      (by norm_num) (by norm_num)
    have hae : (fun u : ℝ ↦ (logRatLo 6 1 0 : ℝ)⁻¹ * (u + (-3.1416 : ℝ)) ^ (-2 : ℝ)) =ᵐ[
        volume.restrict (Set.Ioi 192)]
        fun u : ℝ ↦ (logRatLo 6 1 0 : ℝ)⁻¹ * ((u - 3.1416) ^ 2)⁻¹ := by
      refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun u hu ↦ ?_)
      have hu_pos : 0 < u - 3.1416 := by linarith [Set.mem_Ioi.mp hu]
      have hsq : u + (-3.1416 : ℝ) = u - 3.1416 := (sub_eq_add_neg u 3.1416).symm
      dsimp only
      rw [hsq, Real.rpow_neg hu_pos.le, Real.rpow_two]
    exact MeasureTheory.Integrable.congr (hrpow.const_mul (logRatLo 6 1 0 : ℝ)⁻¹) hae
  have hmono :
      ∫ u in Set.Ioi (192 : ℝ), numIntegrand u ≤
        ∫ u in Set.Ioi (192 : ℝ), (logRatLo 6 1 0 : ℝ)⁻¹ * ((u - 3.1416) ^ 2)⁻¹ := by
    refine MeasureTheory.setIntegral_mono_on
      (integrableOn_numIntegrand_Ioi.mono_set (Set.Ioi_subset_Ioi (by norm_num)))
      hbound_int measurableSet_Ioi fun u hu ↦ ?_
    have hu_gt : 192 < u := Set.mem_Ioi.mp hu
    have hpi_hi : Real.pi ≤ 3.1416 := Real.pi_lt_d4.le
    have h1u : 1 < u := by linarith
    have hg : gAux u ≤ u ^ 2 / (logRatLo 6 1 0 : ℝ) := by
      have hg1 := gAux_le_sq_div_log h1u
      have hlog_u : (logRatLo 6 1 0 : ℝ) ≤ Real.log u :=
        hlog.trans (Real.log_le_log (by norm_num) (by linarith))
      exact hg1.trans (div_le_div_of_nonneg_left (sq_nonneg u) hlpos hlog_u)
    have hcos : Real.cos (u / 2) ^ 2 ≤ 1 := Real.cos_sq_le_one _
    have hden_ge : u ^ 2 * (u - 3.1416) ^ 2 ≤ (u ^ 2 - Real.pi ^ 2) ^ 2 := by
      have h1 : u ≤ u + Real.pi := by linarith [Real.pi_pos]
      have h2 : u - 3.1416 ≤ u - Real.pi := by linarith [hpi_hi]
      have hprod : u * (u - 3.1416) ≤ (u + Real.pi) * (u - Real.pi) :=
        mul_le_mul h1 h2 (by linarith) (by linarith [Real.pi_pos])
      have hsq := pow_le_pow_left₀ (mul_nonneg (by linarith) (by linarith)) hprod 2
      rw [mul_pow] at hsq
      have heq : ((u + Real.pi) * (u - Real.pi)) ^ 2 = (u ^ 2 - Real.pi ^ 2) ^ 2 := by ring
      exact hsq.trans_eq heq
    have hden_pos : 0 < u ^ 2 * (u - 3.1416) ^ 2 := by
      have : 0 < u - 3.1416 := by linarith
      positivity
    rw [numIntegrand_def, denomIntegrand_def]
    calc gAux u * (Real.cos (u / 2) ^ 2 / (u ^ 2 - Real.pi ^ 2) ^ 2)
        ≤ (u ^ 2 / (logRatLo 6 1 0 : ℝ)) * (1 / (u ^ 2 - Real.pi ^ 2) ^ 2) := by
          refine mul_le_mul hg (div_le_div_of_nonneg_right hcos (sq_nonneg _))
            (by positivity) (by positivity)
      _ ≤ (u ^ 2 / (logRatLo 6 1 0 : ℝ)) * (1 / (u ^ 2 * (u - 3.1416) ^ 2)) := by
          refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left zero_le_one hden_pos hden_ge)
            (by positivity)
      _ = (logRatLo 6 1 0 : ℝ)⁻¹ * ((u - 3.1416) ^ 2)⁻¹ := by
          have hu_ne : u ≠ 0 := by linarith
          field_simp [hu_ne]
  rw [MeasureTheory.integral_const_mul, integral_Ioi_inv_sub_sq (by norm_num)] at hmono
  simpa only [one_div] using hmono

private lemma mem_numSegs_valid :
    ∀ seg ∈ numSegs,
      0 ≤ seg.1 ∧ seg.1 < seg.2.1 ∧
        (seg.2.1 ≤ 1 ∨ ((2 : ℚ) ^ seg.2.2.1 * 3 ^ seg.2.2.2.1 * 5 ^ seg.2.2.2.2 = seg.2.1 ∧
          1 < seg.2.1 ∧ 0 < logRatLo seg.2.2.1 seg.2.2.2.1 seg.2.2.2.2)) ∧
        (seg.2.1 ≤ 1 → seg.2.1 < piLoQ) ∧
        (¬ seg.2.1 ≤ 1 → ¬ seg.1 < 5 → piHiQ < seg.1) := by
  intro seg hmem
  simp only [numSegs, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    refine ⟨by norm_num, by norm_num,
      or_iff_not_imp_left.mpr fun h ↦ by norm_num [logRatLo] at *,
      fun h ↦ by norm_num [piLoQ] at *,
      fun h1 h2 ↦ by norm_num [piHiQ] at *⟩

private lemma integral_numIntegrand_list_le :
    ∀ (l : List (ℚ × ℚ × ℤ × ℤ × ℤ)) (a0 b0 : ℚ),
      (∀ seg ∈ l, 0 ≤ seg.1 ∧ seg.1 < seg.2.1 ∧
        (seg.2.1 ≤ 1 ∨ ((2 : ℚ) ^ seg.2.2.1 * 3 ^ seg.2.2.2.1 * 5 ^ seg.2.2.2.2 = seg.2.1 ∧
          1 < seg.2.1 ∧ 0 < logRatLo seg.2.2.1 seg.2.2.2.1 seg.2.2.2.2)) ∧
        (seg.2.1 ≤ 1 → seg.2.1 < piLoQ) ∧
        (¬ seg.2.1 ≤ 1 → ¬ seg.1 < 5 → piHiQ < seg.1)) →
      (l.IsChain (fun x y ↦ x.2.1 = y.1)) →
      (l = [] → a0 = b0) →
      (l.head?.map Prod.fst = some a0 ∨ l = []) →
      ((l.getLast?.map (fun s ↦ s.2.1) = some b0) ∨ l = []) →
      0 ≤ a0 →
      ∫ u in (a0 : ℝ)..(b0 : ℝ), numIntegrand u ≤ ((l.map numSegUB).sum : ℝ) := by
  intro l
  induction l with
  | nil =>
      intro a0 b0 _ _ hnil _ _ _
      simp [hnil rfl]
  | cons s t ih =>
      intro a0 b0 hval hchain _ hhd hlast ha0
      have hs := hval s List.mem_cons_self
      have ha_nn : 0 ≤ s.1 := hs.1
      have h_ab : s.1 < s.2.1 := hs.2.1
      have ha_nn_r : (0 : ℝ) ≤ (s.1 : ℝ) := by exact_mod_cast ha_nn
      have h_ab_r : (s.1 : ℝ) ≤ (s.2.1 : ℝ) := by exact_mod_cast h_ab.le
      have ha_eq : s.1 = a0 := by
        simp only [List.head?_cons, Option.map_some, Option.some.injEq, List.cons_ne_nil,
          or_false] at hhd
        exact hhd
      subst ha_eq
      have hseg_bound : ∫ u in (s.1 : ℝ)..(s.2.1 : ℝ), numIntegrand u ≤ (numSegUB s : ℝ) := by
        have hpiLo_r : (piLoQ : ℝ) = 3.1415 := by dsimp only [piLoQ]; norm_num
        have hpiHi_r : (piHiQ : ℝ) = 3.1416 := by dsimp only [piHiQ]; norm_num
        have hg := gAux_le_gRatUB (ha_nn.trans h_ab.le) hs.2.2.1
        dsimp only [numSegUB]
        split_ifs with hb1 ha5
        · have hb_lt : (s.2.1 : ℝ) < 3.1415 := by
            have hlt_q := hs.2.2.2.1 hb1
            dsimp only [piLoQ] at hlt_q
            have hlt_r : (s.2.1 : ℝ) < ((31415 / 10000 : ℚ) : ℝ) := by exact_mod_cast hlt_q
            norm_num at hlt_r ⊢
            exact hlt_r
          have hint := interval_num_cos_left_ub ha_nn_r h_ab_r hb_lt
          have hfac_nn :
              0 ≤ (1 / ((3.1415 : ℝ) + (s.1 : ℝ)) ^ 2) *
                (1 / (3.1415 - (s.2.1 : ℝ)) - 1 / (3.1415 - (s.1 : ℝ))) := by
            have hsub : 1 / (3.1415 - (s.1 : ℝ)) ≤ 1 / (3.1415 - (s.2.1 : ℝ)) :=
              one_div_le_one_div_of_le (by linarith) (by linarith [h_ab_r])
            exact mul_nonneg (by positivity) (sub_nonneg.mpr hsub)
          have hmul := mul_le_mul_of_nonneg_right hg hfac_nn
          refine hint.trans ?_
          push_cast
          simpa only [hpiLo_r] using hmul
        · have hint := interval_num_sinc_ub ha_nn_r h_ab_r
          have hfac_nn : 0 ≤ (1 / 4 : ℝ) *
              (1 / ((s.1 : ℝ) + 3.1415) - 1 / ((s.2.1 : ℝ) + 3.1415)) := by
            have hden_pos : 0 < (s.1 : ℝ) + 3.1415 := by positivity
            have hsub : 1 / ((s.2.1 : ℝ) + 3.1415) ≤ 1 / ((s.1 : ℝ) + 3.1415) :=
              one_div_le_one_div_of_le hden_pos (by linarith [h_ab_r])
            exact mul_nonneg (by norm_num) (sub_nonneg.mpr hsub)
          have hmul := mul_le_mul_of_nonneg_right hg hfac_nn
          refine hint.trans ?_
          push_cast
          simpa only [hpiLo_r] using hmul
        · have ha_gt : (3.1416 : ℝ) < (s.1 : ℝ) := by
            have hgt_q := hs.2.2.2.2 hb1 ha5
            dsimp only [piHiQ] at hgt_q
            have hgt_r : ((31416 / 10000 : ℚ) : ℝ) < (s.1 : ℝ) := by exact_mod_cast hgt_q
            norm_num at hgt_r ⊢
            exact hgt_r
          have hint := interval_num_cos_right_ub ha_gt h_ab_r
          have hfac_nn :
              0 ≤ (1 / (3.1415 + (s.1 : ℝ)) ^ 2) *
                (1 / ((s.1 : ℝ) - 3.1416) - 1 / ((s.2.1 : ℝ) - 3.1416)) := by
            have hden_pos : 0 < (s.1 : ℝ) - 3.1416 := by linarith
            have hsub : 1 / ((s.2.1 : ℝ) - 3.1416) ≤ 1 / ((s.1 : ℝ) - 3.1416) :=
              one_div_le_one_div_of_le hden_pos (by linarith [h_ab_r])
            exact mul_nonneg (by positivity) (sub_nonneg.mpr hsub)
          have hmul := mul_le_mul_of_nonneg_right hg hfac_nn
          refine hint.trans ?_
          push_cast
          simpa only [hpiLo_r, hpiHi_r] using hmul
      cases t with
      | nil =>
          have hb_eq : s.2.1 = b0 := by
            simp only [List.getLast?_singleton, Option.map_some, Option.some.injEq,
              List.cons_ne_nil, or_false] at hlast
            exact hlast
          rw [hb_eq] at hseg_bound
          simpa using hseg_bound
      | cons s2 t2 =>
          have hchain_t : (s2 :: t2).IsChain (fun x y ↦ x.2.1 = y.1) := hchain.tail
          have hs_s2 : s.2.1 = s2.1 := (List.isChain_cons_cons.mp hchain).1
          have ht_val : ∀ seg ∈ s2 :: t2, _ := fun seg hmem ↦ hval seg (List.mem_cons_of_mem _ hmem)
          have ht_last :
              ((s2 :: t2).getLast?.map (fun x ↦ x.2.1) = some b0) ∨ s2 :: t2 = [] := by
            simp only [List.getLast?_cons_cons, List.cons_ne_nil, or_false] at hlast
            left; exact hlast
          have ht_hd : ((s2 :: t2).head?.map Prod.fst = some s.2.1) ∨ s2 :: t2 = [] := by
            left; simp [hs_s2]
          have hb_s_nn : 0 ≤ s.2.1 := ha_nn.trans h_ab.le
          have hih := ih s.2.1 b0 ht_val hchain_t (by simp) ht_hd ht_last hb_s_nn
          have hb0_nn : 0 ≤ b0 := by
            rcases ht_last with hl | hnil
            · rw [List.getLast?_eq_some_getLast (List.cons_ne_nil _ _), Option.map_some,
                Option.some.injEq] at hl
              have hm := ht_val _ (List.getLast_mem (List.cons_ne_nil _ _))
              linarith [hm.1, hm.2.1, hl]
            · exact absurd hnil (List.cons_ne_nil _ _)
          have hb_s_r : (0 : ℝ) ≤ (s.2.1 : ℝ) := by exact_mod_cast hb_s_nn
          have hb0_r : (0 : ℝ) ≤ (b0 : ℝ) := by exact_mod_cast hb0_nn
          have hi1 := intervalIntegrable_numIntegrand ha_nn_r hb_s_r
          have hi2 := intervalIntegrable_numIntegrand hb_s_r hb0_r
          have hadd := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
          rw [← hadd]
          calc (∫ u in (s.1 : ℝ)..(s.2.1 : ℝ), numIntegrand u) +
                ∫ u in (s.2.1 : ℝ)..(b0 : ℝ), numIntegrand u
              ≤ (numSegUB s : ℝ) + (((s2 :: t2).map numSegUB).sum : ℝ) :=
                add_le_add hseg_bound hih
            _ = (((s :: s2 :: t2).map numSegUB).sum : ℝ) := by
                simp only [List.map_cons, List.sum_cons, Rat.cast_add]

/-- Certified upper bound `∫ u in Set.Ioi 0, numIntegrand u ≤ 324 / 1000`. -/
theorem integral_numIntegrand_Ioi_le :
    ∫ u in Set.Ioi 0, numIntegrand u ≤ 324 / 1000 := by
  have hchain : numSegs.IsChain (fun x y ↦ x.2.1 = y.1) := by
    simp only [numSegs, List.isChain_cons_cons, List.isChain_singleton, and_true]
  have hleft := integral_numIntegrand_list_le numSegs 0 192 mem_numSegs_valid hchain
    (by simp [numSegs]) (by left; simp [numSegs]) (by left; simp [numSegs]) le_rfl
  have hleft_cast :
      ∫ u in (0 : ℝ)..192, numIntegrand u ≤ ((numSegs.map numSegUB).sum : ℝ) := by
    simpa only [Rat.cast_zero, Rat.cast_ofNat] using hleft
  have hright := tail_num_ub
  have hsplit :
      ∫ u in Set.Ioi 0, numIntegrand u =
        (∫ u in (0 : ℝ)..192, numIntegrand u) + ∫ u in Set.Ioi (192 : ℝ), numIntegrand u := by
    rw [intervalIntegral.integral_of_le (by norm_num)]
    have hdisj : Disjoint (Set.Ioc (0 : ℝ) 192) (Set.Ioi 192) := by
      rw [Set.disjoint_iff]
      rintro x ⟨h1, h2⟩
      rw [Set.mem_Ioc] at h1
      rw [Set.mem_Ioi] at h2
      linarith
    have hunion : Set.Ioc (0 : ℝ) 192 ∪ Set.Ioi 192 = Set.Ioi 0 := by
      ext x
      simp only [Set.mem_union, Set.mem_Ioc, Set.mem_Ioi]
      constructor
      · rintro (⟨h0, _⟩ | h192)
        · exact h0
        · linarith
      · intro h0
        rcases le_or_gt x 192 with hle | hgt
        · exact Or.inl ⟨h0, hle⟩
        · exact Or.inr hgt
    rw [← hunion, MeasureTheory.setIntegral_union hdisj measurableSet_Ioi
      (integrableOn_numIntegrand_Ioi.mono_set fun x hx ↦ Set.mem_Ioi.mpr (Set.mem_Ioc.mp hx).1)
      (integrableOn_numIntegrand_Ioi.mono_set fun x hx ↦
        Set.mem_Ioi.mpr (by linarith [Set.mem_Ioi.mp hx]))]
  have hsum_cast :
      ((numSegs.map numSegUB).sum : ℝ) +
          (1 / (logRatLo 6 1 0 : ℝ)) * (1 / (192 - 3.1416)) =
        (numTotalUB : ℝ) := by
    dsimp only [numTotalUB, piHiQ]
    push_cast
    norm_num
  have hnum_le : (numTotalUB : ℝ) ≤ (324 / 1000 : ℝ) := by
    have h : (numTotalUB : ℝ) ≤ ((324 / 1000 : ℚ) : ℝ) := by exact_mod_cast numTotalUB_le
    norm_num at h ⊢
    exact h
  rw [hsplit]
  calc (∫ u in (0 : ℝ)..192, numIntegrand u) + ∫ u in Set.Ioi (192 : ℝ), numIntegrand u
      ≤ ((numSegs.map numSegUB).sum : ℝ) +
          (1 / (logRatLo 6 1 0 : ℝ)) * (1 / (192 - 3.1416)) := add_le_add hleft_cast hright
    _ = (numTotalUB : ℝ) := hsum_cast
    _ ≤ 324 / 1000 := hnum_le

/-- Certified upper bound `k1Exact < 9` (sharp numerical contrast against `12.9301`). -/
theorem k1Exact_lt_nine : k1Exact < 9 := by
  rw [k1Exact_def]
  have hpi := Real.pi_lt_d4
  have hnum := integral_numIntegrand_Ioi_le
  have hint_nn : 0 ≤ ∫ u in Set.Ioi 0, numIntegrand u :=
    MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun u _ ↦ numIntegrand_nonneg u
  calc 8 * Real.pi * ∫ u in Set.Ioi 0, numIntegrand u
      ≤ 8 * 3.1416 * (324 / 1000) := by
        refine mul_le_mul (by linarith) hnum hint_nn (by positivity)
    _ < 9 := by norm_num

private def denSegLB (seg : ℚ × ℚ) : ℚ :=
  let (a, b) := seg
  if b ≤ 3 / 4 then
    ((1 - (b / 2) ^ 2 / 2) ^ 2 / (b + piHiQ) ^ 2) *
      (1 / (piHiQ - b) - 1 / (piHiQ - a))
  else
    ((1 - ((piHiQ - a) / 2) ^ 2 / 6) ^ 2 / 4) *
      (1 / (a + piHiQ) - 1 / (b + piHiQ))

private def denSegs : List (ℚ × ℚ) :=
  [ (0, 1/4), (1/4, 1/2), (1/2, 3/4), (3/4, 1), (1, 5/4), (5/4, 3/2),
    (3/2, 7/4), (7/4, 2), (2, 9/4), (9/4, 5/2), (5/2, 11/4), (11/4, 3),
    (3, 31415/10000) ]

private lemma denSegs_sum_ge : 26 / 1000 ≤ (denSegs.map denSegLB).sum := by
  dsimp only [denSegs, List.map, List.sum_cons, List.sum_nil, denSegLB, piHiQ]
  norm_num

private lemma interval_denom_cos_lb {a b : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b) (hb_pi : b < 3.1415)
    (hcos_nn : 0 ≤ 1 - (b / 2) ^ 2 / 2) :
    ((1 - (b / 2) ^ 2 / 2) ^ 2 / (b + 3.1416) ^ 2) *
        (1 / (3.1416 - b) - 1 / (3.1416 - a)) ≤
      ∫ u in a..b, denomIntegrand u := by
  have hpi_lo : (3.1415 : ℝ) ≤ Real.pi := Real.pi_gt_d4.le
  have hpi_hi : Real.pi ≤ (3.1416 : ℝ) := Real.pi_lt_d4.le
  have hb_lt_pi : b < Real.pi := hb_pi.trans_le hpi_lo
  have hcont_den : ContinuousOn denomIntegrand (Set.uIcc a b) := by
    rw [Set.uIcc_of_le hab]
    refine ContinuousOn.div
      ((Real.continuous_cos.comp (continuous_id.div_const 2)).pow 2).continuousOn
      (((continuous_pow 2).sub continuous_const).pow 2).continuousOn fun u hu ↦ ?_
    have hlt : u ^ 2 < Real.pi ^ 2 := by
      have : 0 ≤ u := ha0.trans hu.1
      have : u < Real.pi := hu.2.trans_lt hb_lt_pi
      nlinarith
    exact pow_ne_zero 2 (by linarith)
  have hbound_int : IntervalIntegrable
      (fun u ↦ ((1 - (b / 2) ^ 2 / 2) ^ 2 / (b + 3.1416) ^ 2) * ((3.1416 - u) ^ 2)⁻¹)
      volume a b := by
    have hcont : ContinuousOn
        (fun u ↦ ((1 - (b / 2) ^ 2 / 2) ^ 2 / (b + 3.1416) ^ 2) * ((3.1416 - u) ^ 2)⁻¹)
        (Set.uIcc a b) := by
      rw [Set.uIcc_of_le hab]
      refine continuousOn_const.mul (ContinuousOn.inv₀
        (((continuous_const.sub continuous_id).pow 2).continuousOn) fun u hu ↦ ?_)
      exact pow_ne_zero 2 (by linarith [hu.2, hb_pi])
    exact hcont.intervalIntegrable
  have hmono := intervalIntegral.integral_mono_on hab hbound_int hcont_den.intervalIntegrable
    fun u hu ↦ ?_
  · rw [intervalIntegral.integral_const_mul,
      integral_inv_sub_sq_left hab (by linarith : b < 3.1416)] at hmono
    simpa only [one_div] using hmono
  · have hcos_u : 1 - (b / 2) ^ 2 / 2 ≤ Real.cos (u / 2) := by
      have h1 := Real.one_sub_sq_div_two_le_cos (x := u / 2)
      have hu2 : (u / 2) ^ 2 ≤ (b / 2) ^ 2 := by
        have : 0 ≤ u / 2 := by linarith [ha0, hu.1]
        have : u / 2 ≤ b / 2 := by linarith [hu.2]
        nlinarith
      linarith
    have hcos_sq : (1 - (b / 2) ^ 2 / 2) ^ 2 ≤ Real.cos (u / 2) ^ 2 :=
      pow_le_pow_left₀ hcos_nn hcos_u 2
    have hden_le : (u ^ 2 - Real.pi ^ 2) ^ 2 ≤ (b + 3.1416) ^ 2 * (3.1416 - u) ^ 2 := by
      have h1 : u + Real.pi ≤ b + 3.1416 := by linarith [hu.2, hpi_hi]
      have h2 : Real.pi - u ≤ 3.1416 - u := by linarith [hpi_hi]
      have h2_nn : 0 ≤ Real.pi - u := by linarith [hu.2, hb_lt_pi]
      have hprod : (u + Real.pi) * (Real.pi - u) ≤ (b + 3.1416) * (3.1416 - u) :=
        mul_le_mul h1 h2 h2_nn (by linarith [ha0, hab])
      have hsq := pow_le_pow_left₀ (mul_nonneg (by linarith [ha0, hu.1, Real.pi_pos]) h2_nn) hprod 2
      rw [mul_pow, mul_pow] at hsq
      have heq : (u ^ 2 - Real.pi ^ 2) ^ 2 = (u + Real.pi) ^ 2 * (Real.pi - u) ^ 2 := by ring
      exact heq ▸ hsq
    have hden_pos : 0 < (u ^ 2 - Real.pi ^ 2) ^ 2 := by
      have hu0 : 0 ≤ u := ha0.trans hu.1
      have hup : u < Real.pi := hu.2.trans_lt hb_lt_pi
      exact sq_pos_iff.mpr (by nlinarith)
    have h1_pos : b + 3.1416 ≠ 0 := by linarith [ha0, hab]
    have h2_pos : 3.1416 - u ≠ 0 := by linarith [hu.2, hb_pi]
    rw [denomIntegrand_def]
    calc ((1 - (b / 2) ^ 2 / 2) ^ 2 / (b + 3.1416) ^ 2) * ((3.1416 - u) ^ 2)⁻¹
        = (1 - (b / 2) ^ 2 / 2) ^ 2 / ((b + 3.1416) ^ 2 * (3.1416 - u) ^ 2) := by
          field_simp [h1_pos, h2_pos]
      _ ≤ (1 - (b / 2) ^ 2 / 2) ^ 2 / (u ^ 2 - Real.pi ^ 2) ^ 2 :=
          div_le_div_of_nonneg_left (sq_nonneg _) hden_pos hden_le
      _ ≤ Real.cos (u / 2) ^ 2 / (u ^ 2 - Real.pi ^ 2) ^ 2 :=
          div_le_div_of_nonneg_right hcos_sq hden_pos.le

private lemma interval_denom_sinc_lb {a b : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b) (hb_pi : b ≤ 3.1415)
    (hsinc_nn : 0 ≤ 1 - ((3.1416 - a) / 2) ^ 2 / 6) :
    ((1 - ((3.1416 - a) / 2) ^ 2 / 6) ^ 2 / 4) * (1 / (a + 3.1416) - 1 / (b + 3.1416)) ≤
      ∫ u in a..b, denomIntegrand u := by
  have hpi_lo : (3.1415 : ℝ) ≤ Real.pi := Real.pi_gt_d4.le
  have hpi_hi : Real.pi ≤ (3.1416 : ℝ) := Real.pi_lt_d4.le
  have hb0 : 0 ≤ b := ha0.trans hab
  rw [intervalIntegral.integral_congr_ae (denomIntegrand_ae_eq_uIoc ha0 hb0)]
  have hbound_int : IntervalIntegrable
      (fun u ↦ ((1 - ((3.1416 - a) / 2) ^ 2 / 6) ^ 2 / 4) * ((u + 3.1416) ^ 2)⁻¹)
      volume a b := by
    have hcont : ContinuousOn
        (fun u ↦ ((1 - ((3.1416 - a) / 2) ^ 2 / 6) ^ 2 / 4) * ((u + 3.1416) ^ 2)⁻¹)
        (Set.uIcc a b) := by
      rw [Set.uIcc_of_le hab]
      refine continuousOn_const.mul (ContinuousOn.inv₀
        (((continuous_id.add continuous_const).pow 2).continuousOn) fun u hu ↦ ?_)
      exact pow_ne_zero 2 (by linarith [ha0, hu.1])
    exact hcont.intervalIntegrable
  have hmono := intervalIntegral.integral_mono_on hab hbound_int
    (intervalIntegrable_limitKernel_div ha0 hb0) fun u hu ↦ ?_
  · rw [intervalIntegral.integral_const_mul, integral_inv_add_sq (by norm_num) ha0 hb0] at hmono
    simpa only [one_div] using hmono
  · have hu_nn : 0 ≤ u := ha0.trans hu.1
    have hsinc_u : 1 - ((3.1416 - a) / 2) ^ 2 / 6 ≤ Real.sinc ((u - Real.pi) / 2) := by
      have h1 := one_sub_sq_div_six_le_sinc ((u - Real.pi) / 2)
      have harg_sq : ((u - Real.pi) / 2) ^ 2 ≤ ((3.1416 - a) / 2) ^ 2 := by
        have hlo : -((3.1416 - a) / 2) ≤ (u - Real.pi) / 2 := by linarith [hu.1, hpi_hi]
        have hhi : (u - Real.pi) / 2 ≤ (3.1416 - a) / 2 := by
          linarith [hu.2, hb_pi, hpi_lo, ha0, hu.1]
        have habs : |(u - Real.pi) / 2| ≤ (3.1416 - a) / 2 := abs_le.mpr ⟨hlo, hhi⟩
        nlinarith [sq_abs ((u - Real.pi) / 2), abs_nonneg ((u - Real.pi) / 2)]
      linarith
    have hsinc_sq : (1 - ((3.1416 - a) / 2) ^ 2 / 6) ^ 2 ≤ Real.sinc ((u - Real.pi) / 2) ^ 2 :=
      pow_le_pow_left₀ hsinc_nn hsinc_u 2
    have hden_le : (u + Real.pi) ^ 2 ≤ (u + 3.1416) ^ 2 := by
      gcongr
    have hpi_ne : 8 * Real.pi ^ 2 ≠ 0 := by positivity [Real.pi_ne_zero]
    have hker_eq :
        simpleLoopLimitKernel u / (8 * Real.pi ^ 2) =
          Real.sinc ((u - Real.pi) / 2) ^ 2 / (4 * (u + Real.pi) ^ 2) := by
      rw [simpleLoopLimitKernel_def]
      field_simp [hpi_ne]
      ring
    rw [hker_eq]
    have hden_u_pi : 0 < 4 * (u + Real.pi) ^ 2 := by positivity [hu_nn, Real.pi_pos]
    calc ((1 - ((3.1416 - a) / 2) ^ 2 / 6) ^ 2 / 4) * ((u + 3.1416) ^ 2)⁻¹
        = (1 - ((3.1416 - a) / 2) ^ 2 / 6) ^ 2 / (4 * (u + 3.1416) ^ 2) := by
          rw [div_eq_mul_inv, mul_assoc, ← mul_inv, ← div_eq_mul_inv]
      _ ≤ Real.sinc ((u - Real.pi) / 2) ^ 2 / (4 * (u + 3.1416) ^ 2) :=
          div_le_div_of_nonneg_right hsinc_sq (by positivity [hu_nn])
      _ ≤ Real.sinc ((u - Real.pi) / 2) ^ 2 / (4 * (u + Real.pi) ^ 2) :=
          div_le_div_of_nonneg_left (sq_nonneg _) hden_u_pi
            (mul_le_mul_of_nonneg_left hden_le zero_le_four)

private lemma mem_denSegs_valid :
    ∀ seg ∈ denSegs,
      0 ≤ seg.1 ∧ seg.1 < seg.2 ∧ seg.2 ≤ piLoQ ∧
        (seg.2 ≤ 3 / 4 → 0 ≤ 1 - (seg.2 / 2) ^ 2 / 2) ∧
        (¬ seg.2 ≤ 3 / 4 → 0 ≤ 1 - ((piHiQ - seg.1) / 2) ^ 2 / 6) := by
  intro seg hmem
  simp only [denSegs, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by norm_num, by norm_num, by dsimp only [piLoQ]; norm_num,
      fun h ↦ by norm_num at *,
      fun _ ↦ by norm_num [piHiQ]⟩

private lemma integral_denomIntegrand_list_ge :
    ∀ (l : List (ℚ × ℚ)) (a0 b0 : ℚ),
      (∀ seg ∈ l, 0 ≤ seg.1 ∧ seg.1 < seg.2 ∧ seg.2 ≤ piLoQ ∧
        (seg.2 ≤ 3 / 4 → 0 ≤ 1 - (seg.2 / 2) ^ 2 / 2) ∧
        (¬ seg.2 ≤ 3 / 4 → 0 ≤ 1 - ((piHiQ - seg.1) / 2) ^ 2 / 6)) →
      (l.IsChain (fun x y ↦ x.2 = y.1)) →
      (l = [] → a0 = b0) →
      (l.head?.map Prod.fst = some a0 ∨ l = []) →
      ((l.getLast?.map Prod.snd = some b0) ∨ l = []) →
      0 ≤ a0 →
      ((l.map denSegLB).sum : ℝ) ≤ ∫ u in (a0 : ℝ)..(b0 : ℝ), denomIntegrand u := by
  intro l
  induction l with
  | nil =>
      intro a0 b0 _ _ hnil _ _ _
      simp [hnil rfl]
  | cons s t ih =>
      intro a0 b0 hval hchain _ hhd hlast ha0
      have hs := hval s List.mem_cons_self
      have ha_nn : 0 ≤ s.1 := hs.1
      have h_ab : s.1 < s.2 := hs.2.1
      have hb_pi : s.2 ≤ piLoQ := hs.2.2.1
      have ha_eq : s.1 = a0 := by
        simp only [List.head?_cons, Option.map_some, Option.some.injEq, List.cons_ne_nil,
          or_false] at hhd
        exact hhd
      subst ha_eq
      have hseg_lb : (denSegLB s : ℝ) ≤ ∫ u in (s.1 : ℝ)..(s.2 : ℝ), denomIntegrand u := by
        have hpiHi_r : (piHiQ : ℝ) = 3.1416 := by dsimp only [piHiQ]; norm_num
        have ha_r : (0 : ℝ) ≤ (s.1 : ℝ) := by exact_mod_cast ha_nn
        have hab_r : (s.1 : ℝ) ≤ (s.2 : ℝ) := by exact_mod_cast h_ab.le
        have hb_real : (s.2 : ℝ) ≤ 3.1415 := by
          dsimp only [piLoQ] at hb_pi
          have hb_r : (s.2 : ℝ) ≤ ((31415 / 10000 : ℚ) : ℝ) := by exact_mod_cast hb_pi
          norm_num at hb_r ⊢
          exact hb_r
        dsimp only [denSegLB]
        split_ifs with hb34
        · have hb_lt : (s.2 : ℝ) < 3.1415 := by
            have hlt_q : s.2 < 31415 / 10000 := by linarith
            have hlt_r : (s.2 : ℝ) < ((31415 / 10000 : ℚ) : ℝ) := by exact_mod_cast hlt_q
            norm_num at hlt_r ⊢
            exact hlt_r
          have hcos_r : (0 : ℝ) ≤ 1 - ((s.2 : ℝ) / 2) ^ 2 / 2 := by
            have h := hs.2.2.2.1 hb34
            exact_mod_cast h
          have hlb := interval_denom_cos_lb ha_r hab_r hb_lt hcos_r
          push_cast
          simpa only [hpiHi_r] using hlb
        · have hsinc_r : (0 : ℝ) ≤ 1 - ((3.1416 - (s.1 : ℝ)) / 2) ^ 2 / 6 := by
            have h := hs.2.2.2.2 hb34
            have h_r : (0 : ℝ) ≤ ((1 - ((piHiQ - s.1) / 2) ^ 2 / 6 : ℚ) : ℝ) := by exact_mod_cast h
            push_cast at h_r
            simpa only [hpiHi_r] using h_r
          have hlb := interval_denom_sinc_lb ha_r hab_r hb_real hsinc_r
          push_cast
          simpa only [hpiHi_r] using hlb
      cases t with
      | nil =>
          have hb_eq : s.2 = b0 := by
            simp only [List.getLast?_singleton, Option.map_some, Option.some.injEq,
              List.cons_ne_nil, or_false] at hlast
            exact hlast
          rw [hb_eq] at hseg_lb
          simpa using hseg_lb
      | cons s2 t2 =>
          have hchain_t : (s2 :: t2).IsChain (fun x y ↦ x.2 = y.1) := hchain.tail
          have hs_s2 : s.2 = s2.1 := (List.isChain_cons_cons.mp hchain).1
          have ht_val : ∀ seg ∈ s2 :: t2, _ := fun seg hmem ↦ hval seg (List.mem_cons_of_mem _ hmem)
          have ht_last : ((s2 :: t2).getLast?.map Prod.snd = some b0) ∨ s2 :: t2 = [] := by
            simp only [List.getLast?_cons_cons, List.cons_ne_nil, or_false] at hlast
            left; exact hlast
          have ht_hd : ((s2 :: t2).head?.map Prod.fst = some s.2) ∨ s2 :: t2 = [] := by
            left; simp [hs_s2]
          have hb_s_nn : 0 ≤ s.2 := ha_nn.trans h_ab.le
          have hih := ih s.2 b0 ht_val hchain_t (by simp) ht_hd ht_last hb_s_nn
          have hb0_nn : 0 ≤ b0 := by
            rcases ht_last with hl | hnil
            · rw [List.getLast?_eq_some_getLast (List.cons_ne_nil _ _), Option.map_some,
                Option.some.injEq] at hl
              have hm := ht_val _ (List.getLast_mem (List.cons_ne_nil _ _))
              linarith [hm.1, hm.2, hl]
            · exact absurd hnil (List.cons_ne_nil _ _)
          have ha_r : (0 : ℝ) ≤ (s.1 : ℝ) := by exact_mod_cast ha_nn
          have hb_s_r : (0 : ℝ) ≤ (s.2 : ℝ) := by exact_mod_cast hb_s_nn
          have hb0_r : (0 : ℝ) ≤ (b0 : ℝ) := by exact_mod_cast hb0_nn
          have hi1 := intervalIntegrable_denomIntegrand ha_r hb_s_r
          have hi2 := intervalIntegrable_denomIntegrand hb_s_r hb0_r
          have hadd := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
          rw [← hadd]
          calc (((s :: s2 :: t2).map denSegLB).sum : ℝ)
              = (denSegLB s : ℝ) + (((s2 :: t2).map denSegLB).sum : ℝ) := by
                simp only [List.map_cons, List.sum_cons, Rat.cast_add]
            _ ≤ (∫ u in (s.1 : ℝ)..(s.2 : ℝ), denomIntegrand u) +
                  ∫ u in (s.2 : ℝ)..(b0 : ℝ), denomIntegrand u := add_le_add hseg_lb hih

/-- Certified lower bound `(26 / 1000 : ℝ) ≤ ∫ u in 0..π, denomIntegrand u`. -/
theorem integral_denomIntegrand_Icc_ge :
    (26 / 1000 : ℝ) ≤ ∫ u in (0 : ℝ)..Real.pi, denomIntegrand u := by
  have hchain : denSegs.IsChain (fun x y ↦ x.2 = y.1) := by
    simp only [denSegs, List.isChain_cons_cons, List.isChain_singleton, and_true]
  have hlist := integral_denomIntegrand_list_ge denSegs 0 (31415 / 10000) mem_denSegs_valid
    hchain (by simp [denSegs]) (by left; simp [denSegs]) (by left; simp [denSegs]) le_rfl
  have hrat : (26 / 1000 : ℝ) ≤ ((denSegs.map denSegLB).sum : ℝ) := by
    have hq : ((26 / 1000 : ℚ) : ℝ) ≤ ((denSegs.map denSegLB).sum : ℝ) := by
      exact_mod_cast denSegs_sum_ge
    norm_num at hq ⊢
    exact hq
  have hsub :
      ∫ u in (0 : ℝ)..3.1415, denomIntegrand u ≤ ∫ u in (0 : ℝ)..Real.pi, denomIntegrand u := by
    rw [intervalIntegral.integral_of_le (by norm_num),
      intervalIntegral.integral_of_le Real.pi_pos.le]
    have hint_ioc : IntegrableOn denomIntegrand (Set.Ioc 0 Real.pi) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le Real.pi_pos.le).mp
        (intervalIntegrable_denomIntegrand le_rfl Real.pi_pos.le)
    refine MeasureTheory.setIntegral_mono_set hint_ioc ?_ ?_
    · exact ae_of_all _ fun u ↦ denomIntegrand_nonneg u
    · refine Filter.Eventually.of_forall fun u hu ↦ ⟨hu.1, hu.2.trans Real.pi_gt_d4.le⟩
  have hcast0 : ((0 : ℚ) : ℝ) = 0 := by norm_num
  have hcast : ((31415 / 10000 : ℚ) : ℝ) = (3.1415 : ℝ) := by norm_num
  rw [hcast0, hcast] at hlist
  exact hrat.trans (hlist.trans hsub)

/-- Certified upper bound `k1 < 12.5`, strictly below line 273/377's approximation
`12.9301`. -/
theorem k1_lt_12_5 : k1 < 12.5 := by
  rw [k1_def]
  have hnum := integral_numIntegrand_Ioi_le
  have hden := integral_denomIntegrand_Icc_ge
  calc (∫ u in Set.Ioi 0, numIntegrand u) / ∫ u in (0 : ℝ)..Real.pi, denomIntegrand u
      ≤ (324 / 1000 : ℝ) / (26 / 1000 : ℝ) :=
        div_le_div₀ (by norm_num) hnum (by norm_num) hden
    _ < 12.5 := by norm_num

/-- Certified upper bound `k1 < 12.9301`. -/
theorem k1_lt_12_9301 : k1 < 12.9301 :=
  k1_lt_12_5.trans (by norm_num)

/-- Joint numerical separation witness for lines 272–273 and 377: `0 < k1Exact < 9`,
`k1 < 12.5 < 12.9301`, and `k1Exact < k1`. -/
theorem counterexample_line273_k1_approx :
    0 < k1Exact ∧ k1Exact < 9 ∧ k1 < 12.5 ∧ k1 < 12.9301 ∧ k1Exact < k1 :=
  ⟨k1Exact_pos, k1Exact_lt_nine, k1_lt_12_5, k1_lt_12_9301, k1Exact_lt_k1⟩

end CertifiedBounds

/-! ### Combined Two-Sided Enclosure and `Fin 2` Witness -/

section TwoSidedEnclosure

/-- Non-asymptotic two-sided eigenvalue enclosure: there exist `C₁ ≥ 0` and `C₂ ≥ 0` such that
`k2 - C₂ / n ≤ n * λ_min(A_n) ≤ k1Exact + C₁ / n` for every `n ≥ 1`. -/
theorem two_sided_minEigenvalue_enclosure :
    ∃ C₁ ≥ 0, ∃ C₂ ≥ 0, ∀ (n : ℕ) [NeZero n],
      k2 - C₂ / (n : ℝ) ≤ (n : ℝ) * (isHermitian_anMatrix n).minEigenvalue ∧
        (n : ℝ) * (isHermitian_anMatrix n).minEigenvalue ≤ k1Exact + C₁ / (n : ℝ) := by
  obtain ⟨C₁, hC₁, hU⟩ := nat_mul_minEigenvalue_anMatrix_le_exact
  obtain ⟨C₂, hC₂, hL⟩ := th_lbound
  exact ⟨C₁, hC₁, C₂, hC₂, fun n _ ↦ ⟨hL n, hU n⟩⟩

/-- Non-asymptotic two-sided eigenvalue enclosure matching `\label{th:UBound}`'s literal `k1`:
`k2 - C₂ / n ≤ n * λ_min(A_n) ≤ k1 + C₁ / n` for every `n ≥ 1`. -/
theorem two_sided_minEigenvalue_enclosure_literal :
    ∃ C₁ ≥ 0, ∃ C₂ ≥ 0, ∀ (n : ℕ) [NeZero n],
      k2 - C₂ / (n : ℝ) ≤ (n : ℝ) * (isHermitian_anMatrix n).minEigenvalue ∧
        (n : ℝ) * (isHermitian_anMatrix n).minEigenvalue ≤ k1 + C₁ / (n : ℝ) := by
  obtain ⟨C₁, hC₁, C₂, hC₂, hEnc⟩ := two_sided_minEigenvalue_enclosure
  refine ⟨C₁, hC₁, C₂, hC₂, fun n _ ↦ ?_⟩
  obtain ⟨hL, hU⟩ := hEnc n
  exact ⟨hL, hU.trans (add_le_add_left k1Exact_lt_k1.le _)⟩

/-- Asymptotic sharp numerical enclosure: eventually `2.25 < n * λ_min(A_n) < 9`. -/
theorem two_sided_minEigenvalue_enclosure_eventually_lt_nine :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ [NeZero n],
      (2.25 : ℝ) < (n : ℝ) * (isHermitian_anMatrix n).minEigenvalue ∧
        (n : ℝ) * (isHermitian_anMatrix n).minEigenvalue < 9 := by
  obtain ⟨C₁, hC₁, C₂, hC₂, hEnc⟩ := two_sided_minEigenvalue_enclosure
  have hk2_lo : (2.25 : ℝ) < k2 := k2_bounds.1
  have hk1_hi : k1Exact < 9 := k1Exact_lt_nine
  let δ1 : ℝ := 9 - k1Exact
  let δ2 : ℝ := k2 - 2.25
  have hδ1 : 0 < δ1 := by dsimp only [δ1]; linarith
  have hδ2 : 0 < δ2 := by dsimp only [δ2]; linarith
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (C₁ / δ1)
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (C₂ / δ2)
  filter_upwards [Filter.eventually_ge_atTop (max (max N₁ N₂) 1)] with n hn
  intro _
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hN1_le : (N₁ : ℝ) ≤ n := by
    exact_mod_cast (le_max_left N₁ N₂).trans ((le_max_left _ _).trans hn)
  have hN2_le : (N₂ : ℝ) ≤ n := by
    exact_mod_cast (le_max_right N₁ N₂).trans ((le_max_left _ _).trans hn)
  have herr1 : C₁ / (n : ℝ) < δ1 := by
    rw [div_lt_iff₀ hn_pos]
    have h1 : C₁ / δ1 < (n : ℝ) := hN₁.trans_le hN1_le
    rw [div_lt_iff₀ hδ1] at h1
    linarith
  have herr2 : C₂ / (n : ℝ) < δ2 := by
    rw [div_lt_iff₀ hn_pos]
    have h2 : C₂ / δ2 < (n : ℝ) := hN₂.trans_le hN2_le
    rw [div_lt_iff₀ hδ2] at h2
    linarith
  obtain ⟨hL, hU⟩ := hEnc n
  exact ⟨by dsimp only [δ2] at herr2; linarith, by dsimp only [δ1] at herr1; linarith⟩

/-- Asymptotic numerical enclosure matching line 377: eventually
`2.25 < n * λ_min(A_n) < 12.9301`. -/
theorem two_sided_minEigenvalue_enclosure_eventually :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ [NeZero n],
      (2.25 : ℝ) < (n : ℝ) * (isHermitian_anMatrix n).minEigenvalue ∧
        (n : ℝ) * (isHermitian_anMatrix n).minEigenvalue < 12.9301 := by
  filter_upwards [two_sided_minEigenvalue_enclosure_eventually_lt_nine] with n hn
  intro _
  obtain ⟨hL, hU⟩ := hn
  exact ⟨hL, hU.trans (by norm_num)⟩

/-- Concrete `Fin 2` non-vacuity witness instantiating the two-sided enclosure and the strict
positivity of `2 * λ_min(A_2)`. -/
theorem two_sided_minEigenvalue_enclosure_two :
    ∃ C₁ ≥ 0, ∃ C₂ ≥ 0,
      0 < (2 : ℝ) * (isHermitian_anMatrix 2).minEigenvalue ∧
        k2 - C₂ / 2 ≤ (2 : ℝ) * (isHermitian_anMatrix 2).minEigenvalue ∧
        (2 : ℝ) * (isHermitian_anMatrix 2).minEigenvalue ≤ k1Exact + C₁ / 2 ∧
        (2 : ℝ) * (isHermitian_anMatrix 2).minEigenvalue ≤ k1 + C₁ / 2 := by
  obtain ⟨C₁, hC₁, C₂, hC₂, hEnc⟩ := two_sided_minEigenvalue_enclosure
  obtain ⟨hL, hU⟩ := hEnc 2
  have hL' : k2 - C₂ / 2 ≤ (2 : ℝ) * (isHermitian_anMatrix 2).minEigenvalue := by simpa using hL
  have hU' : (2 : ℝ) * (isHermitian_anMatrix 2).minEigenvalue ≤ k1Exact + C₁ / 2 := by
    simpa using hU
  have hpos : 0 < (2 : ℝ) * (isHermitian_anMatrix 2).minEigenvalue :=
    mul_pos zero_lt_two (minEigenvalue_anMatrix_pos 2)
  exact ⟨C₁, hC₁, C₂, hC₂, hpos, hL', hU', hU'.trans (by linarith [k1Exact_lt_k1])⟩

end TwoSidedEnclosure

end Papers.arxiv_2112_02681
